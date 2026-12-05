module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Brochard, "Independent sequences
   and freeness criteria", arXiv:2204.07006, https://arxiv.org/abs/2204.07006, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.001. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Artinian.SocleFreeness
public import Papers.arxiv_2204_07006.FreenessCriteria
public import Papers.arxiv_2204_07006.TorsionRatio

import Mathlib.Algebra.Module.MinimalGenerators
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.LocalRing.Module

/-!
# Lower Bounds on the Torsion Ratio and Freeness Criteria over Complete Intersections

Lower bounds on the torsion ratio $t_A(M)$ along local morphisms, tail $M$-independence from
torsion-ratio upper bounds, and freeness criteria along finite local morphisms of Noetherian local
rings (over complete intersections, under non-degenerate linear-part kernels, and over local rings
with $\mathfrak{m}_A^2 = 0$), formalized in Lean under standard Lean axioms following Sections 1
and 4 of Sylvain Brochard, *Independent sequences and freeness criteria* (`arXiv:2204.07006`).

## Main declarations

* `spanFinrank_maximalIdeal_sub_map_le_torsionRatio`,
  `spanFinrank_maximalIdeal_sub_le_torsionRatio_of_isCompleteIntersection`:
  Corollary 4.8 ($t_A(M) \ge \mathrm{edim}(A) - \mu_B(\mathfrak{m}_A B)$ and
  $t_A(M) \ge \mathrm{edim}(A) - \mathrm{edim}(B)$ when $B / \mathfrak{m}_A B$ is a complete
  intersection).
* `isIndependentSeq_drop_of_torsionRatio_le`: Proposition 4.11
  ($M$-independence of $(x_{\delta+1}, \dots, x_n)$ when $t_A(M) \le \delta$ and
  $\mathfrak{m}_A M = (x_{\delta+1}, \dots, x_n) M$).
* `torsionRatio_congr`, `torsionRatio_pi_eq`, `torsionRatio_eq_of_free`: invariance of $t_A(M)$
  under $A$-linear equivalence and equality $t_A(M) = t_A(B)$ for nontrivial finite free
  $B$-modules.
* `free_of_torsionRatio_le_of_maximalIdeal_smul_eq_span_drop`,
  `isCompleteIntersection_and_torsionRatio_eq_of_maximalIdeal_smul_eq_span_drop`,
  `free_and_isCompleteIntersection_of_torsionRatio_le`: Theorem 4.12(1)–(2).
* `free_and_torsionRatio_eq_of_isCompleteIntersection`,
  `free_and_torResidueFinrank_eq_of_isCompleteIntersection`: Theorem 1.4.
* `free_of_presentation_pi_iInf_ker_eq_bot_of_torsionRatio_le`,
  `free_of_iInf_ker_eq_bot_of_torsionRatio_le`: Remark 4.13
  ($\bigcap_{i=1}^\delta \ker \overline{D}_i = 0$ freeness criterion without
  $\mathfrak{m}_A^2 = 0$).
* `free_of_maximalIdeal_sq_eq_bot_of_torsionRatio_le`: Proposition 4.14
  (special-fiber freeness and $t_A(M) \le t_A(B)$ imply $B$-freeness when $\mathfrak{m}_A^2 = 0$).

## Source correspondence

* Corollary 4.8 (, `balanced.tex:915-921`):
  `spanFinrank_maximalIdeal_sub_map_le_torsionRatio`,
  `spanFinrank_maximalIdeal_sub_le_torsionRatio_of_isCompleteIntersection`.
* Proposition 4.11 (, `balanced.tex:948-970`):
  `isIndependentSeq_drop_of_torsionRatio_le`.
* Theorem 4.12 (, `balanced.tex:975-1063`):
  `free_of_torsionRatio_le_of_maximalIdeal_smul_eq_span_drop`,
  `isCompleteIntersection_and_torsionRatio_eq_of_maximalIdeal_smul_eq_span_drop`,
  `free_and_isCompleteIntersection_of_torsionRatio_le`.
* Theorem 1.4 (, `balanced.tex:105-114`, and `balanced.tex:972`):
  `free_and_torResidueFinrank_eq_of_isCompleteIntersection`,
  `free_and_torsionRatio_eq_of_isCompleteIntersection`.
* Remark 4.13 (`balanced.tex:1065-1070`):
  `free_of_presentation_pi_iInf_ker_eq_bot_of_torsionRatio_le`,
  `free_of_iInf_ker_eq_bot_of_torsionRatio_le`.
* Proposition 4.14 (, `balanced.tex:1072-1080`):
  `free_of_maximalIdeal_sq_eq_bot_of_torsionRatio_le`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2204_07006

open IsLocalRing Pointwise TensorProduct
open scoped Matrix Papers.arxiv_2204_07006

universe u

attribute [local instance] torResidueModule quotientMaximalIdealSmulModule

/-- Along a local algebra map `A → B` of commutative local rings, the closed fiber
`B ⧸ (maximalIdeal A).map (algebraMap A B)` is a local ring. -/
scoped instance instIsLocalRingQuotientMapMaximalIdeal (A B : Type*) [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] :
    IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
  IsLocalRing.isLocalRing_quotient_map_maximalIdeal (algebraMap A B)

private theorem torResidueFinrank_zero_pos_of_nontrivial (R N : Type u) [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Nontrivial N] :
    0 < torResidueFinrank R N 0 := by
  rw [torResidueFinrank_zero_eq_finrank_tensor]
  have : Nontrivial (ResidueField R ⊗[R] N) :=
    not_subsingleton_iff_nontrivial.mp
      (mt IsLocalRing.subsingleton_tensorProduct.mp (not_subsingleton N))
  exact Module.finrank_pos

/-! ### 1. Extending closed-fiber generators and Corollary 4.8 -/

section LowerBound

private theorem finrank_cotangentSpace_eq_spanFinrank (A : Type*) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] :
    Module.finrank (ResidueField A) (CotangentSpace A) = (maximalIdeal A).spanFinrank :=
  congrArg Cardinal.toNat (IsLocalRing.rank_cotangentSpace_eq_spanrank_maximalIdeal (R := A))

private theorem exists_generating_from_maximalIdeal {A : Type*} {B : Type u} [CommRing A]
    [IsLocalRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B] :
    ∃ a₀ : Fin (((maximalIdeal A).map (algebraMap A B)).spanFinrank) → maximalIdeal A,
      Ideal.span (Set.range fun i ↦ algebraMap A B (a₀ i).1) =
        (maximalIdeal A).map (algebraMap A B) := by
  let IB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have : Module.Finite B IB := Module.Finite.iff_fg.mpr IB.fg_of_isNoetherianRing
  let K := ResidueField B
  let VB := IB ⧸ (maximalIdeal B • (⊤ : Submodule B IB))
  have : Module.Finite K VB := Module.Finite.equiv (torZeroResidueEquivQuotient B IB)
  let w : maximalIdeal A → VB :=
    fun a ↦ Submodule.Quotient.mk ⟨algebraMap A B a.1, Ideal.mem_map_of_mem _ a.2⟩
  have hw_span : Submodule.span K (Set.range w) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine Submodule.span_induction (p := fun z hz ↦
        (Submodule.Quotient.mk (⟨z, hz⟩ : IB) : VB) ∈ Submodule.span K (Set.range w))
      (fun _ hmem ↦ ?_) ?_ (fun x₁ x₂ hx₁ hx₂ h₁ h₂ ↦ ?_) (fun b x hx h ↦ ?_) y.2
    · obtain ⟨a, ha, rfl⟩ := hmem; exact Submodule.subset_span ⟨⟨a, ha⟩, rfl⟩
    · change (Submodule.Quotient.mk (0 : IB) : VB) ∈ _
      rw [Submodule.Quotient.mk_zero]; exact zero_mem _
    · change (Submodule.Quotient.mk (⟨x₁, hx₁⟩ + ⟨x₂, hx₂⟩ : IB) : VB) ∈ _
      rw [Submodule.Quotient.mk_add]; exact add_mem h₁ h₂
    · change (Submodule.Quotient.mk (b • (⟨x, hx⟩ : IB)) : VB) ∈ _
      rw [Submodule.Quotient.mk_smul, ← residue_smul_quotientMaximalIdeal B IB b]
      exact Submodule.smul_mem _ (residue B b) h
  obtain ⟨κ, idx, _, hspan_idx, hli_idx⟩ := exists_linearIndependent' (K := K) w
  rw [hw_span] at hspan_idx
  let bκ : Module.Basis κ K VB := Module.Basis.mk hli_idx hspan_idx.ge
  have : Fintype κ := FiniteDimensional.fintypeBasisIndex bκ
  have hcard : Fintype.card κ = IB.spanFinrank := by
    rw [← Module.finrank_eq_card_basis bκ, ← (torZeroResidueEquivQuotient B IB).finrank_eq,
      ← torResidueFinrank_def, torResidueFinrank_zero_eq_spanFinrank B IB,
      Submodule.spanFinrank_top]
  let eκ : Fin IB.spanFinrank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let a₀ : Fin IB.spanFinrank → maximalIdeal A := idx ∘ eκ
  refine ⟨a₀, ?_⟩
  let vB : Fin IB.spanFinrank → IB :=
    fun i ↦ ⟨algebraMap A B (a₀ i).1, Ideal.mem_map_of_mem _ (a₀ i).2⟩
  have hspan_vB_quot :
      Submodule.span K (Set.range fun i ↦ (Submodule.Quotient.mk (vB i) : VB)) = ⊤ := by
    have hrange_eq : (Set.range fun i ↦ (Submodule.Quotient.mk (vB i) : VB)) =
        Set.range (w ∘ idx) := by ext t; simp [vB, a₀, w, eκ.surjective.exists]
    rw [hrange_eq, hspan_idx]
  have hvB_sup : (⊤ : Submodule B IB) ≤ Submodule.span B (Set.range vB) ⊔ maximalIdeal B • ⊤ := by
    intro y _
    have hy_mem : (Submodule.Quotient.mk y : VB) ∈
        LinearMap.range (Fintype.linearCombination K fun i ↦
          (Submodule.Quotient.mk (vB i) : VB)) := by
      rw [Fintype.range_linearCombination, hspan_vB_quot]; exact Submodule.mem_top
    obtain ⟨g, hg⟩ := hy_mem
    choose c hc using fun i ↦ residue_surjective (g i)
    have hmk_eq : (Submodule.Quotient.mk (∑ i, c i • vB i) : VB) = Submodule.Quotient.mk y := by
      rw [← hg, Fintype.linearCombination_apply]
      change (maximalIdeal B • (⊤ : Submodule B IB)).mkQ (∑ i, c i • vB i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Submodule.mkQ_apply, ← residue_smul_quotientMaximalIdeal B IB (c i), hc i]
    have hdiff : y - ∑ i, c i • vB i ∈ maximalIdeal B • (⊤ : Submodule B IB) :=
      (Submodule.Quotient.eq _).mp hmk_eq.symm
    have hsum : ∑ i, c i • vB i ∈ Submodule.span B (Set.range vB) :=
      sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    simpa only [add_sub_cancel] using Submodule.add_mem_sup hsum hdiff
  have hvB_top : Submodule.span B (Set.range vB) = ⊤ :=
    top_unique (Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal B).ge hvB_sup)
  have hmap := congrArg (Submodule.map IB.subtype) hvB_top
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap

private theorem exists_prepend_cotangent_basis {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {s : ℕ} (b_tail : Fin s → maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (b_tail i))) :
    ∀ (p : ℕ), p + s ≤ Module.finrank (ResidueField A) (CotangentSpace A) →
      ∃ z : Fin (p + s) → maximalIdeal A,
        LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (z i)) ∧
        ∀ i : Fin s, z ⟨p + i.1, by omega⟩ = b_tail i
  | 0, _ => by
    let e : Fin (0 + s) ≃ Fin s := finCongr (Nat.zero_add s)
    refine ⟨b_tail ∘ e, hli.comp e e.injective, fun i ↦ by simp [e]⟩
  | p + 1, hp => by
    obtain ⟨z', hz'_li, hz'_tail⟩ := exists_prepend_cotangent_basis b_tail hli p (by omega)
    have hlt : p + s < Module.finrank (ResidueField A) (CotangentSpace A) := by omega
    obtain ⟨w, hw_li⟩ := exists_linearIndependent_cons_of_lt_finrank hz'_li hlt
    obtain ⟨a, ha⟩ := Ideal.toCotangent_surjective (maximalIdeal A) w
    let e : Fin (p + 1 + s) ≃ Fin ((p + s) + 1) := finCongr (by omega)
    let z_cons : Fin ((p + s) + 1) → maximalIdeal A := Fin.cons a z'
    let z : Fin (p + 1 + s) → maximalIdeal A := z_cons ∘ e
    refine ⟨z, ?_, fun i ↦ ?_⟩
    · have hcons : (fun j ↦ (maximalIdeal A).toCotangent (z_cons j)) =
          Fin.cons w (fun j ↦ (maximalIdeal A).toCotangent (z' j)) := by
        ext j; exact Fin.cases ha (fun _ ↦ rfl) j
      have hli_cons : LinearIndependent (ResidueField A)
          (fun j ↦ (maximalIdeal A).toCotangent (z_cons j)) := hcons ▸ hw_li
      exact hli_cons.comp e e.injective
    · have he : e ⟨p + 1 + i.1, by omega⟩ = Fin.succ ⟨p + i.1, by omega⟩ := by
        ext; dsimp [e]; omega
      simp only [z, z_cons, Function.comp_apply, he, Fin.cons_succ]
      exact hz'_tail i

private theorem exists_minimal_span_maximalIdeal_map_eq_span_drop
    {A : Type*} {B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] {n δ : ℕ} (hn : (maximalIdeal A).spanFinrank = n)
    (hδ : δ ≤ n) (hmB : ((maximalIdeal A).map (algebraMap A B)).spanFinrank ≤ n - δ) :
    ∃ x : Fin n → A,
      Ideal.span (Set.range x) = maximalIdeal A ∧
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ algebraMap A B (x ⟨δ + j.1, by omega⟩)) =
        (maximalIdeal A).map (algebraMap A B) := by
  let IB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  obtain ⟨a₀, ha₀_span⟩ := exists_generating_from_maximalIdeal (A := A) (B := B)
  change Ideal.span (Set.range fun i ↦ algebraMap A B (a₀ i).1) = IB at ha₀_span
  let u₀ : Fin IB.spanFinrank → CotangentSpace A := fun i ↦ (maximalIdeal A).toCotangent (a₀ i)
  obtain ⟨κ, α, hα_inj, hspan_α, hli_α⟩ := exists_linearIndependent' (K := ResidueField A) u₀
  have : Fintype κ := Fintype.ofInjective α hα_inj
  set s := Fintype.card κ
  have hs_le_m : s ≤ IB.spanFinrank := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective α hα_inj
  have hs_le_nd : s ≤ n - δ := hs_le_m.trans hmB
  have hs_le_n : s ≤ n := hs_le_nd.trans (Nat.sub_le n δ)
  let eκ : Fin s ≃ κ := (Fintype.equivFin κ).symm
  let b_tail : Fin s → maximalIdeal A := a₀ ∘ α ∘ eκ
  have hb_li : LinearIndependent (ResidueField A)
      (fun i ↦ (maximalIdeal A).toCotangent (b_tail i)) := hli_α.comp eκ eκ.injective
  have hfin_cot : Module.finrank (ResidueField A) (CotangentSpace A) = n :=
    (finrank_cotangentSpace_eq_spanFinrank A).trans hn
  obtain ⟨z₀, hz₀_li, hz₀_tail⟩ :=
    exists_prepend_cotangent_basis b_tail hb_li (n - s) (by rw [hfin_cot]; omega)
  let ez : Fin n ≃ Fin (n - s + s) := finCongr (Nat.sub_add_cancel hs_le_n).symm
  let z : Fin n → maximalIdeal A := z₀ ∘ ez
  have hz_li : LinearIndependent (ResidueField A) (fun i ↦ (maximalIdeal A).toCotangent (z i)) :=
    hz₀_li.comp ez ez.injective
  have hz_span_cot :
      Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' Set.range z) = ⊤ := by
    rw [← Set.range_comp]
    apply Submodule.eq_top_of_finrank_eq
    exact (finrank_span_eq_card hz_li).trans (by rw [Fintype.card_fin]; exact hfin_cot.symm)
  have hz_span_max : Submodule.span A (Set.range z) = ⊤ :=
    IsLocalRing.CotangentSpace.span_image_eq_top_iff.mp hz_span_cot
  let x : Fin n → A := fun i ↦ (z i).1
  have hx_span : Ideal.span (Set.range x) = maximalIdeal A := by
    have hmap := congrArg (Submodule.map (maximalIdeal A).subtype) hz_span_max
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap
  let J_tail : Ideal B :=
    Ideal.span (Set.range fun j : Fin (n - δ) ↦ algebraMap A B (x ⟨δ + j.1, by omega⟩))
  have hJ_le_IB : J_tail ≤ IB :=
    Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Ideal.mem_map_of_mem _ (z ⟨δ + j.1, by omega⟩).2
  have hb_in_J (i : Fin s) : algebraMap A B (b_tail i).1 ∈ J_tail := by
    let j : Fin (n - δ) := ⟨n - δ - s + i.1, by omega⟩
    have hxj : x ⟨δ + j.1, by omega⟩ = (b_tail i).1 := by
      change (z₀ (ez ⟨δ + j.1, _⟩)).1 = (b_tail i).1
      have hez : ez ⟨δ + j.1, by omega⟩ = ⟨n - s + i.1, by omega⟩ := by ext; dsimp [ez, j]; omega
      rw [hez, hz₀_tail i]
    exact hxj ▸ Ideal.subset_span ⟨j, rfl⟩
  have ha₀_mem (q : Fin IB.spanFinrank) :
      (a₀ q : A) ∈ Ideal.span (Set.range fun i : Fin s ↦ (b_tail i).1) ⊔ maximalIdeal A ^ 2 := by
    have huq : u₀ q ∈ Submodule.span (ResidueField A) (Set.range fun i : Fin s ↦
        (maximalIdeal A).toCotangent (b_tail i)) := by
      have hrange : (Set.range fun i : Fin s ↦ (maximalIdeal A).toCotangent (b_tail i)) =
          Set.range (u₀ ∘ α) := by ext v; simp [b_tail, u₀, eκ.surjective.exists]
      rw [hrange, hspan_α]; exact Submodule.subset_span ⟨q, rfl⟩
    rw [← Fintype.range_linearCombination] at huq
    obtain ⟨g, hg⟩ := huq
    dsimp only [u₀] at hg
    choose c hc using fun i ↦ residue_surjective (g i)
    have hcot_eq : (maximalIdeal A).toCotangent (∑ i : Fin s, c i • b_tail i) =
        (maximalIdeal A).toCotangent (a₀ q) := by
      rw [map_sum, ← hg, Fintype.linearCombination_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hc i, ← ResidueField.algebraMap_eq, algebraMap_smul, map_smul]
    have hdiff : (a₀ q : A) - ∑ i : Fin s, c i * (b_tail i : A) ∈ maximalIdeal A ^ 2 := by
      simpa [Submodule.coe_sum] using (Ideal.toCotangent_eq (maximalIdeal A)).mp hcot_eq.symm
    have hsum_mem : ∑ i : Fin s, c i * (b_tail i : A) ∈
        Ideal.span (Set.range fun i : Fin s ↦ (b_tail i).1) :=
      sum_mem fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    rw [show (a₀ q : A) = (∑ i : Fin s, c i * (b_tail i : A)) +
      ((a₀ q : A) - ∑ i : Fin s, c i * (b_tail i : A)) by ring]
    exact Submodule.add_mem_sup hsum_mem hdiff
  have hspan_le_sup :
      Ideal.span (Set.range fun i ↦ algebraMap A B (a₀ i).1) ≤ J_tail ⊔ maximalIdeal B • IB := by
    rw [Ideal.span_le]; rintro _ ⟨q, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ha₀_mem q)
    have hmap_u : algebraMap A B u ∈ J_tail :=
      Submodule.span_induction
        (fun _ hmem ↦ by obtain ⟨i, rfl⟩ := hmem; exact hb_in_J i)
        (by rw [map_zero]; exact zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂)
        (fun r _ _ h ↦ by rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_left _ _ h) hu
    have hmap_v : algebraMap A B v ∈ maximalIdeal B • IB := by
      have hv_map : algebraMap A B v ∈ (maximalIdeal A ^ 2).map (algebraMap A B) :=
        Ideal.mem_map_of_mem _ hv
      rw [Ideal.map_pow, pow_two, ← Ideal.smul_eq_mul] at hv_map
      exact Submodule.smul_mono_left (map_maximalIdeal_le (algebraMap A B)) hv_map
    change algebraMap A B (a₀ q : A) ∈ J_tail ⊔ maximalIdeal B • IB
    rw [← huv, map_add]; exact Submodule.add_mem_sup hmap_u hmap_v
  have hIB_le_sup : IB ≤ J_tail ⊔ maximalIdeal B • IB := ha₀_span ▸ hspan_le_sup
  have hIB_le_J : IB ≤ J_tail :=
    Submodule.le_of_le_smul_of_le_jacobson IB.fg_of_isNoetherianRing
      (ringJacobson_eq_maximalIdeal B).ge hIB_le_sup
  exact ⟨x, hx_span, le_antisymm hJ_le_IB hIB_le_J⟩

private theorem smul_top_eq_of_map_algebraMap_eq {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {I J : Ideal A} (hmap : I.map (algebraMap A B) = J.map (algebraMap A B)) :
    I • (⊤ : Submodule A M) = J • (⊤ : Submodule A M) := by
  rw [← Submodule.restrictScalars_top A (R := B) (M := M), ← Ideal.smul_restrictScalars, hmap,
    Ideal.smul_restrictScalars, Submodule.restrictScalars_top]

/-- **Corollary 4.8(1)**: along a local morphism `A → B` of
Noetherian local rings, for every nontrivial `B`-module `M` that is finitely generated over `A`,
`edim(A) - μ_B(𝔪_A B) ≤ t_A(M)`. -/
theorem spanFinrank_maximalIdeal_sub_map_le_torsionRatio
    (A : Type u) (B : Type*) (M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite A M] [Nontrivial M] :
    ((maximalIdeal A).spanFinrank : ℚ) -
      (((maximalIdeal A).map (algebraMap A B)).spanFinrank : ℚ) ≤ torsionRatio A M := by
  set n := (maximalIdeal A).spanFinrank
  set m := ((maximalIdeal A).map (algebraMap A B)).spanFinrank
  by_cases hnm : n ≤ m
  · exact (sub_nonpos.mpr (Nat.cast_le.mpr hnm)).trans (torsionRatio_nonneg A M)
  · have hmn : m < n := not_le.mp hnm
    set δ := n - m
    have hδ : δ ≤ n := Nat.sub_le n m
    obtain ⟨x, hx_span, hx_map⟩ :=
      exists_minimal_span_maximalIdeal_map_eq_span_drop (A := A) (B := B) rfl hδ (by omega)
    let y : Fin (n - δ) → A := fun j ↦ x ⟨δ + j.1, by omega⟩
    have hmap_y : (Ideal.span (Set.range y)).map (algebraMap A B) =
        (maximalIdeal A).map (algebraMap A B) := by
      rw [Ideal.map_span, ← Set.range_comp]; exact hx_map
    have hm_smul : maximalIdeal A • (⊤ : Submodule A M) = Ideal.span (Set.range y) • ⊤ :=
      smul_top_eq_of_map_algebraMap_eq hmap_y.symm
    have hle := le_torsionRatio_of_maximalIdeal_smul_eq_span_drop hx_span rfl hδ hm_smul
    rwa [show (δ : ℚ) = (n : ℚ) - (m : ℚ) from Nat.cast_sub hmn.le] at hle

/-- **Corollary 4.8(2)**: along a local morphism `A → B` of
Noetherian local rings such that `B ⧸ 𝔪_A B` is a complete intersection, for every nontrivial
`B`-module `M` that is finitely generated over `A`, `edim(A) - edim(B) ≤ t_A(M)`. -/
theorem spanFinrank_maximalIdeal_sub_le_torsionRatio_of_isCompleteIntersection
    (A : Type u) (B : Type*) (M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite A M] [Nontrivial M]
    (hCI : IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) ≤
      torsionRatio A M := by
  have hmu : (((maximalIdeal A).map (algebraMap A B)).spanFinrank : ℚ) ≤
      ((maximalIdeal B).spanFinrank : ℚ) :=
    Nat.cast_le.mpr (IsLocalRing.spanFinrank_map_maximalIdeal_le_of_isCompleteIntersection hCI)
  linarith [spanFinrank_maximalIdeal_sub_map_le_torsionRatio A B M]

end LowerBound

/-! ### 2. Tail $M$-independence from torsion-ratio upper bounds (Proposition 4.11) -/

section TailIndependence

private theorem fin_sum_split_drop {β : Type*} [AddCommMonoid β] {n δ : ℕ} (hδ : δ ≤ n)
    (G : Fin n → β) :
    ∑ i : Fin n, G i =
      (∑ i : Fin δ, G ⟨i.1, by omega⟩) + ∑ j : Fin (n - δ), G ⟨δ + j.1, by omega⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < δ) G]
  congr 1
  · refine (Finset.sum_bij (fun (i : Fin δ) _ ↦ (⟨i.1, by omega⟩ : Fin n))
      (fun i _ ↦ by simp [i.2]) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)).symm
  · refine (Finset.sum_bij (fun (j : Fin (n - δ)) _ ↦ (⟨δ + j.1, by omega⟩ : Fin n))
      (fun _ _ ↦ by simp)
      (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun i hi ↦ ?_) (fun _ _ ↦ rfl)).symm
    have hge : δ ≤ i.1 := not_lt.mp (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1 - δ, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩

private theorem mem_ideal_smul_pi_iff_forall {R : Type*} [CommRing R] (I : Ideal R) {r : ℕ}
    (u : Fin r → R) : u ∈ I • (⊤ : Submodule R (Fin r → R)) ↔ ∀ k, u k ∈ I := by
  refine ⟨fun hu k ↦ Submodule.smul_induction_on hu
    (fun a ha v _ ↦ I.mul_mem_right (v k) ha) (fun _ _ hx hy ↦ I.add_mem hx hy), fun h ↦ ?_⟩
  rw [pi_eq_sum_univ u]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem_smul (h k) Submodule.mem_top

/-- **Proposition 4.11**: over a Noetherian
local ring `A`, if `M` is a finitely generated `A`-module, `x : Fin n → A` is a minimal system of
generators of `maximalIdeal A`, `t_A(M) ≤ δ`, and `𝔪_A M = (x_{δ+1}, …, x_n) M`, then the tail
sequence `(x_{δ+1}, …, x_n)` is $M$-independent. -/
theorem isIndependentSeq_drop_of_torsionRatio_le
    {A M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] {n δ : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ : δ ≤ n) (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    IsIndependentSeq M (fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) := by
  let y : Fin (n - δ) → A := fun j ↦ x ⟨δ + j.1, by omega⟩
  rcases subsingleton_or_nontrivial M with _ | _
  · exact IsIndependentSeq.of_subsingleton M y
  have ht_eq : torsionRatio A M = (δ : ℚ) :=
    le_antisymm ht (le_torsionRatio_of_maximalIdeal_smul_eq_span_drop hx hn hδ hm)
  set r := Module.finrank (ResidueField A) (ResidueField A ⊗[A] M)
  obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  have : Module.Finite A (LinearMap.ker π) := Module.IsNoetherian.finite A _
  set t := (LinearMap.ker π).spanFinrank
  obtain ⟨g, hg⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (Module.Finite.fg_top (R := A) (M := LinearMap.ker π)) t).mp
    (by rw [Submodule.spanFinrank_top])
  let D : Matrix (Fin r) (Fin t) A := Matrix.of fun k l ↦ (g l).1 k
  have hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π := by
    have : Matrix.mulVecLin D = (LinearMap.ker π).subtype ∘ₗ Fintype.linearCombination A g := by
      ext l k; simp [D, Matrix.mulVec_single]
    rw [this, LinearMap.range_comp, Fintype.range_linearCombination, hg, Submodule.map_top,
      Submodule.range_subtype]
  obtain ⟨D_part, hD_part⟩ := exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul hx hker hD.le
  have hbij := (torsionRatio_eq_iff_bijective hx hn hδ hπ rfl hD hD_part hm).mp ht_eq
  let L := LinearMap.pi fun i : Fin δ ↦
    Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A))
  have hD_apply (lam : Fin t → A) :
      Matrix.mulVecLin D lam = ∑ i : Fin n, x i • Matrix.mulVec (D_part i) lam := by
    ext k
    simp only [hD_part, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ mul_assoc (x i) (D_part i k l) (lam l)
  rw [isIndependentSeq_iff]; intro m_tail hm_rel j₀
  choose f_tail hf_tail using fun j : Fin (n - δ) ↦ hπ (m_tail j)
  let f : Fin n → (Fin r → A) := fun i ↦
    if hi : i.1 < δ then 0 else f_tail ⟨i.1 - δ, by omega⟩
  have hsum_ker : ∑ i : Fin n, x i • f i ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sum, fin_sum_split_drop hδ]
    have h1 : (∑ i : Fin δ, π (x ⟨i.1, by omega⟩ • f ⟨i.1, by omega⟩)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [f, i.2]
    have h2 : (∑ j : Fin (n - δ), π (x ⟨δ + j.1, by omega⟩ • f ⟨δ + j.1, by omega⟩)) =
        ∑ j : Fin (n - δ), y j • m_tail j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hnot : ¬ (δ + j.1 < δ) := by omega
        simp [f, hnot, hf_tail j, y]
    rw [h1, zero_add, h2, hm_rel]
  rw [← hD] at hsum_ker
  obtain ⟨lam, hlam⟩ := hsum_ker
  have hrel : ∑ i : Fin n, x i • (f i - Matrix.mulVec (D_part i) lam) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← hlam, hD_apply, sub_self]
  have hind (i : Fin n) (k : Fin r) :
      (f i - Matrix.mulVec (D_part i) lam) k ∈ maximalIdeal A := by
    refine TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hx hn
      (c := fun idx ↦ (f idx - Matrix.mulVec (D_part idx) lam) k) ?_ i
    have h0 : ∑ idx : Fin n, (f idx - Matrix.mulVec (D_part idx) lam) k * x idx = 0 := by
      simpa [mul_comm] using congrFun hrel k
    rw [h0]; exact zero_mem _
  have hL_lam : L (fun l ↦ residue A (lam l)) = 0 := by
    ext i k
    have hik := (residue_eq_zero_iff _).mpr (hind ⟨i.1, by omega⟩ k)
    simp only [Pi.sub_apply, f, i.2, ↓reduceDIte, Pi.zero_apply, zero_sub, map_neg,
      neg_eq_zero] at hik
    simpa [L, Matrix.mulVec, dotProduct] using hik
  have hlam_max (l : Fin t) : lam l ∈ maximalIdeal A :=
    (residue_eq_zero_iff _).mp (congrFun (hbij.1 (hL_lam.trans (map_zero L).symm)) l)
  have hfj₀_max : f_tail j₀ ∈ maximalIdeal A • (⊤ : Submodule A (Fin r → A)) := by
    rw [mem_ideal_smul_pi_iff_forall]; intro k
    have hsub_k := hind ⟨δ + j₀.1, by omega⟩ k
    have hnot : ¬ (δ + j₀.1 < δ) := by omega
    have hfk : f ⟨δ + j₀.1, by omega⟩ k = f_tail j₀ k := by
      dsimp [f]; rw [dite_eq_right hnot]; congr 2; omega
    have hDlam_k : Matrix.mulVec (D_part ⟨δ + j₀.1, by omega⟩) lam k ∈ maximalIdeal A := by
      simp only [Matrix.mulVec, dotProduct]
      exact sum_mem fun l _ ↦ Ideal.mul_mem_left _ _ (hlam_max l)
    have hsum := add_mem hsub_k hDlam_k
    rwa [Pi.sub_apply, hfk, sub_add_cancel] at hsum
  rw [← hm, ← hf_tail j₀]
  have hmap := Submodule.mem_map_of_mem (f := π) hfj₀_max
  rw [Submodule.map_smul'', Submodule.map_top] at hmap
  exact Submodule.smul_mono le_rfl le_top hmap

end TailIndependence

/-! ### 3. Special-fiber presentations, matrix invertibility, and torsion-ratio invariance -/

section PresentationAndMatrix

private def piPres {A B : Type*} [CommRing A] [AddCommGroup B] [Module A B]
    (ℓ : ℕ) {r₀ : ℕ} (π₀ : (Fin r₀ → A) →ₗ[A] B) :
    (Fin (ℓ * r₀) → A) →ₗ[A] (Fin ℓ → B) where
  toFun w s := π₀ (fun k ↦ w (finProdFinEquiv (s, k)))
  map_add' w₁ w₂ := by
    ext s; exact π₀.map_add (fun k ↦ w₁ (finProdFinEquiv (s, k)))
      (fun k ↦ w₂ (finProdFinEquiv (s, k)))
  map_smul' a w := by
    ext s; exact π₀.map_smul a (fun k ↦ w (finProdFinEquiv (s, k)))

private theorem piPres_surjective {A B : Type*} [CommRing A] [AddCommGroup B] [Module A B]
    {ℓ r₀ : ℕ} {π₀ : (Fin r₀ → A) →ₗ[A] B} (hπ₀ : Function.Surjective π₀) :
    Function.Surjective (piPres ℓ π₀) := fun y ↦ by
  choose u hu using fun s ↦ hπ₀ (y s)
  refine ⟨fun idx ↦ u (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2, ?_⟩
  ext s
  change π₀ (fun k ↦ u (finProdFinEquiv.symm (finProdFinEquiv (s, k))).1
    (finProdFinEquiv.symm (finProdFinEquiv (s, k))).2) = y s
  simp only [Equiv.symm_apply_apply, hu s]

private theorem mem_ker_piPres_iff {A B : Type*} [CommRing A] [AddCommGroup B] [Module A B]
    {ℓ r₀ : ℕ} {π₀ : (Fin r₀ → A) →ₗ[A] B} (w : Fin (ℓ * r₀) → A) :
    w ∈ LinearMap.ker (piPres ℓ π₀) ↔
      ∀ s : Fin ℓ, (fun k ↦ w (finProdFinEquiv (s, k))) ∈ LinearMap.ker π₀ := by
  simp [LinearMap.mem_ker, funext_iff, piPres]

private theorem ker_piPres_le_maximalIdeal_smul {A B : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup B] [Module A B] {ℓ r₀ : ℕ} {π₀ : (Fin r₀ → A) →ₗ[A] B}
    (hker₀ : LinearMap.ker π₀ ≤ maximalIdeal A • ⊤) :
    LinearMap.ker (piPres ℓ π₀) ≤ maximalIdeal A • ⊤ := fun w hw ↦ by
  rw [mem_ideal_smul_pi_iff_forall]; intro idx
  have hs := (mem_ker_piPres_iff w).mp hw (finProdFinEquiv.symm idx).1
  have hk := (mem_ideal_smul_pi_iff_forall (maximalIdeal A) _).mp (hker₀ hs)
    (finProdFinEquiv.symm idx).2
  simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using hk

private theorem spanFinrank_ker_piPres {A : Type u} {B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup B] [Module A B] (ℓ : ℕ) {r₀ : ℕ}
    (π₀ : (Fin r₀ → A) →ₗ[A] B) :
    (LinearMap.ker (piPres ℓ π₀)).spanFinrank = ℓ * (LinearMap.ker π₀).spanFinrank := by
  let eKer : LinearMap.ker (piPres ℓ π₀) ≃ₗ[A] (Fin ℓ → LinearMap.ker π₀) :=
    { toFun := fun w s ↦ ⟨fun k ↦ w.1 (finProdFinEquiv (s, k)), (mem_ker_piPres_iff w.1).mp w.2 s⟩
      invFun := fun v ↦ ⟨fun idx ↦
          (v (finProdFinEquiv.symm idx).1).1 (finProdFinEquiv.symm idx).2,
        (mem_ker_piPres_iff _).mpr fun s ↦ by
          simp only [Equiv.symm_apply_apply]; exact (v s).2⟩
      left_inv := fun w ↦ by ext idx; dsimp; rw [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun v ↦ by ext s k; simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite A (LinearMap.ker π₀) := Module.IsNoetherian.finite A _
  have : Module.Finite A (LinearMap.ker (piPres ℓ π₀)) := Module.IsNoetherian.finite A _
  have htop : (⊤ : Submodule A (LinearMap.ker (piPres ℓ π₀))).spanFinrank =
      ℓ * (⊤ : Submodule A (LinearMap.ker π₀)).spanFinrank := by
    rw [← torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker (piPres ℓ π₀)),
      ← torResidueFinrank_zero_eq_spanFinrank A (LinearMap.ker π₀),
      torResidueFinrank_zero_eq_finrank_tensor, torResidueFinrank_zero_eq_finrank_tensor]
    let eT₁ : (ResidueField A ⊗[A] LinearMap.ker (piPres ℓ π₀)) ≃ₗ[ResidueField A]
        (ResidueField A ⊗[A] (Fin ℓ → LinearMap.ker π₀)) :=
      (eKer.lTensor (ResidueField A)).extendScalarsOfSurjective residue_surjective
    let eT₂ : (ResidueField A ⊗[A] (Fin ℓ → LinearMap.ker π₀)) ≃ₗ[ResidueField A]
        (Fin ℓ → (ResidueField A ⊗[A] LinearMap.ker π₀)) :=
      TensorProduct.piRight A (ResidueField A) (ResidueField A) (fun _ : Fin ℓ ↦ LinearMap.ker π₀)
    rw [(eT₁.trans eT₂).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  simpa only [Submodule.spanFinrank_top] using htop

/-- Over a Noetherian local ring `A`, `A`-linearly isomorphic finite modules have equal torsion
ratios. -/
theorem torsionRatio_congr {A M N : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : torsionRatio A M = torsionRatio A N := by
  obtain ⟨π, hπ, hker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A M
  let πN := e.toLinearMap ∘ₗ π
  have hker_eq : LinearMap.ker πN = LinearMap.ker π := by ext u; simp [πN]
  rw [(torsionRatio_eq_spanFinrank_ker_div A M π hπ hker).2,
    (torsionRatio_eq_spanFinrank_ker_div A N πN (e.surjective.comp hπ) (hker_eq ▸ hker)).2, hker_eq]

/-- Over a Noetherian local ring `A`, for any finite `A`-module `B` and `0 < ℓ`,
`t_A(B^ℓ) = t_A(B)`. -/
theorem torsionRatio_pi_eq {A B : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [AddCommGroup B] [Module A B] [Module.Finite A B] {ℓ : ℕ} (hℓ : 0 < ℓ) :
    torsionRatio A (Fin ℓ → B) = torsionRatio A B := by
  obtain ⟨π₀, hπ₀, hker₀⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A B
  rw [(torsionRatio_eq_spanFinrank_ker_div A (Fin ℓ → B) (piPres ℓ π₀) (piPres_surjective hπ₀)
      (ker_piPres_le_maximalIdeal_smul hker₀)).2,
    (torsionRatio_eq_spanFinrank_ker_div A B π₀ hπ₀ hker₀).2,
    Submodule.spanFinrank_top, Submodule.spanFinrank_top, spanFinrank_ker_piPres ℓ π₀]
  push_cast
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hℓ.ne')

/-- Along a module-finite `A`-algebra `B` over a Noetherian local ring `A`, every nontrivial
finitely generated free `B`-module `M` satisfies `t_A(M) = t_A(B)`. -/
theorem torsionRatio_eq_of_free (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Module.Free B M] [Nontrivial M] :
    torsionRatio A M = torsionRatio A B := by
  have : Module.Finite A M := Module.Finite.trans B M
  let b := Module.Free.chooseBasis B M
  have : Fintype (Module.Free.ChooseBasisIndex B M) := Module.Free.ChooseBasisIndex.fintype B M
  set ℓ := Fintype.card (Module.Free.ChooseBasisIndex B M)
  have hℓ : 0 < ℓ := by
    by_contra! h0
    have : IsEmpty (Module.Free.ChooseBasisIndex B M) :=
      Fintype.card_eq_zero_iff.mp (Nat.le_zero.mp h0)
    obtain ⟨m₁, m₂, hne⟩ := exists_pair_ne M
    exact hne (b.repr.injective (Subsingleton.elim _ _))
  let eB : M ≃ₗ[B] (Fin ℓ → B) :=
    b.equivFun.trans (LinearEquiv.piCongrLeft' B (fun _ ↦ B) (Fintype.equivFin _))
  exact (torsionRatio_congr (eB.restrictScalars A)).trans (torsionRatio_pi_eq hℓ)

private theorem ker_le_map_maximalIdeal_smul_of_free_quotient
    {A B M : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [AddCommGroup M] [Module B M] [Module.Finite B M]
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M))))
    {ℓ : ℕ} {p : (Fin ℓ → B) →ₗ[B] M} (hp : Function.Surjective p)
    (hp_ker : LinearMap.ker p ≤ maximalIdeal B • ⊤) :
    LinearMap.ker p ≤ ((maximalIdeal A).map (algebraMap A B)) • ⊤ := by
  let IB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hIB_le : IB ≤ maximalIdeal B := map_maximalIdeal_le (algebraMap A B)
  let B₀ := B ⧸ IB
  let M₀ := M ⧸ (IB • (⊤ : Submodule B M))
  have : Module.Finite B M₀ :=
    Module.Finite.of_surjective (IB • (⊤ : Submodule B M)).mkQ (Submodule.mkQ_surjective _)
  have : Module.Finite B₀ M₀ := Module.Finite.of_restrictScalars_finite B B₀ M₀
  have : IsScalarTower B (ResidueField B) (ResidueField B) := IsScalarTower.right
  let κ := ResidueField B
  have hpbar_ker : LinearMap.ker (p.baseChange κ) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    obtain ⟨y, hy⟩ := (lTensor_exact κ (LinearMap.exact_subtype_ker_map p) hp z).mp hz
    change (LinearMap.ker p).subtype.baseChange κ y = z at hy
    rw [← hy, baseChange_ker_subtype_eq_zero_of_ker_le_maximalIdeal_smul p hp_ker]; rfl
  let ep := LinearEquiv.ofBijective (p.baseChange κ)
    ⟨LinearMap.ker_eq_bot.mp hpbar_ker, p.lTensor_surjective κ hp⟩
  let q := (IB • (⊤ : Submodule B M)).mkQ
  have hq_ker : LinearMap.ker q ≤ maximalIdeal B • ⊤ := by
    rw [Submodule.ker_mkQ]; exact Submodule.smul_mono_left hIB_le
  have hqbar_ker : LinearMap.ker (q.baseChange κ) = ⊥ := eq_bot_iff.mpr fun z hz ↦ by
    obtain ⟨y, hy⟩ := (lTensor_exact κ (LinearMap.exact_subtype_ker_map q)
      (Submodule.mkQ_surjective _) z).mp hz
    change (LinearMap.ker q).subtype.baseChange κ y = z at hy
    rw [← hy, baseChange_ker_subtype_eq_zero_of_ker_le_maximalIdeal_smul q hq_ker]; rfl
  let eq := LinearEquiv.ofBijective (q.baseChange κ)
    ⟨LinearMap.ker_eq_bot.mp hqbar_ker, q.lTensor_surjective κ (Submodule.mkQ_surjective _)⟩
  have hspan_M₀_B : (⊤ : Submodule B M₀).spanFinrank = ℓ := by
    rw [← TensorProduct.spanFinrank_top_eq_of_residueField _ Module.Finite.fg_top,
      ← Module.finrank_eq_spanFinrank_of_free,
      (Submodule.topEquiv.baseChange (R := B) κ).finrank_eq,
      ← eq.finrank_eq, ← ep.finrank_eq, Module.finrank_tensorProduct, Module.finrank_self,
      Module.finrank_fin_fun, one_mul]
  have hfin_M₀ : Module.finrank B₀ M₀ = ℓ := by
    rw [Module.finrank_eq_spanFinrank_of_free,
      ← Submodule.spanFinrank_restrictScalars_eq Ideal.Quotient.mk_surjective
        (⊤ : Submodule B₀ M₀)]
    exact hspan_M₀_B
  let b₀ := Module.Free.chooseBasis B₀ M₀
  have : Fintype (Module.Free.ChooseBasisIndex B₀ M₀) :=
    Module.Free.ChooseBasisIndex.fintype B₀ M₀
  have hcard₀ : Fintype.card (Module.Free.ChooseBasisIndex B₀ M₀) = ℓ := by
    rw [← Module.finrank_eq_card_basis b₀, hfin_M₀]
  let eM₀ : M₀ ≃ₗ[B₀] (Fin ℓ → B₀) :=
    b₀.equivFun.trans (LinearEquiv.piCongrLeft' B₀ (fun _ ↦ B₀) (Fintype.equivFinOfCardEq hcard₀))
  let p₀ : (Fin ℓ → B₀) →ₗ[B₀] M₀ :=
    Fintype.linearCombination B₀ fun j ↦ (Submodule.Quotient.mk (p (Pi.single j 1)) : M₀)
  have hp₀_eq (u : Fin ℓ → B) :
      p₀ (fun j ↦ Ideal.Quotient.mk IB (u j)) = Submodule.Quotient.mk (p u) := by
    rw [Fintype.linearCombination_apply]
    have hu : u = ∑ j, u j • Pi.single j (1 : B) := by ext i; simp [Pi.single_apply]
    conv_rhs => rw [hu, map_sum]
    change _ = (IB • (⊤ : Submodule B M)).mkQ (∑ j, p (u j • Pi.single j 1))
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]; rfl
  have hp₀_surj : Function.Surjective p₀ := fun z ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨u, rfl⟩ := hp m
    exact ⟨fun j ↦ Ideal.Quotient.mk IB (u j), hp₀_eq u⟩
  have hendo_bij : Function.Bijective (eM₀.toLinearMap ∘ₗ p₀) :=
    OrzechProperty.bijective_of_surjective_endomorphism (eM₀.toLinearMap ∘ₗ p₀)
      (eM₀.surjective.comp hp₀_surj)
  have hp₀_inj : Function.Injective p₀ := fun u₁ u₂ h ↦ hendo_bij.1 (congrArg eM₀ h)
  intro u hu
  rw [mem_ideal_smul_pi_iff_forall]
  have hzero : p₀ (fun j ↦ Ideal.Quotient.mk IB (u j)) = 0 := by
    rw [hp₀_eq, LinearMap.mem_ker.mp hu, Submodule.Quotient.mk_zero]
  have hubar : (fun j ↦ Ideal.Quotient.mk IB (u j)) = 0 :=
    hp₀_inj (hzero.trans (map_zero p₀).symm)
  exact fun j ↦ Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hubar j)

private theorem ker_comp_le_maximalIdeal_smul
    {A B M : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {ℓ r : ℕ} {p : (Fin ℓ → B) →ₗ[B] M}
    (hp_ker_IB : LinearMap.ker p ≤ ((maximalIdeal A).map (algebraMap A B)) • ⊤)
    {π : (Fin r → A) →ₗ[A] (Fin ℓ → B)} (hπ : Function.Surjective π)
    (hπ_ker : LinearMap.ker π ≤ maximalIdeal A • ⊤) :
    LinearMap.ker ((p.restrictScalars A) ∘ₗ π) ≤ maximalIdeal A • ⊤ := by
  intro v hv
  have hmemA : π v ∈ maximalIdeal A • (⊤ : Submodule A (Fin ℓ → B)) := by
    have h1 := hp_ker_IB hv
    rwa [← Submodule.restrictScalars_mem A, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top] at h1
  have hmap : π v ∈ (maximalIdeal A • (⊤ : Submodule A (Fin r → A))).map π := by
    rwa [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
  obtain ⟨w, hw, hwv⟩ := hmap
  have hvw : v - w ∈ LinearMap.ker π := by rw [LinearMap.mem_ker, map_sub, hwv, sub_self]
  simpa using add_mem (hπ_ker hvw) hw

private theorem bijective_and_free_of_ker_comp_eq {A B M : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    {ℓ r : ℕ} {p : (Fin ℓ → B) →ₗ[B] M} (hp : Function.Surjective p)
    {π : (Fin r → A) →ₗ[A] (Fin ℓ → B)} (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = LinearMap.ker ((p.restrictScalars A) ∘ₗ π)) :
    Function.Bijective p ∧ Module.Free B M := by
  have hp_inj : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro u hu
    obtain ⟨v, rfl⟩ := hπ u
    have hv : v ∈ LinearMap.ker ((p.restrictScalars A) ∘ₗ π) := hu
    rw [← hker] at hv
    exact LinearMap.mem_ker.mp hv
  exact ⟨⟨hp_inj, hp⟩, Module.Free.of_equiv (LinearEquiv.ofBijective p ⟨hp_inj, hp⟩)⟩

private theorem composite_presentation_props_M
    {A : Type u} {B : Type*} {M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite A M] [Module.Finite B M] [Nontrivial M]
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M))))
    {ℓ r : ℕ} {p : (Fin ℓ → B) →ₗ[B] M} (hp : Function.Surjective p)
    (hp_ker : LinearMap.ker p ≤ maximalIdeal B • ⊤)
    {π : (Fin r → A) →ₗ[A] (Fin ℓ → B)} (hπ : Function.Surjective π)
    (hπ_ker : LinearMap.ker π ≤ maximalIdeal A • ⊤) :
    0 < r ∧
      LinearMap.ker π ≤ LinearMap.ker ((p.restrictScalars A) ∘ₗ π) ∧
      LinearMap.ker ((p.restrictScalars A) ∘ₗ π) ≤ maximalIdeal A • ⊤ ∧
      torsionRatio A M =
        ((LinearMap.ker ((p.restrictScalars A) ∘ₗ π)).spanFinrank : ℚ) / (r : ℚ) := by
  have hp_ker_IB := ker_le_map_maximalIdeal_smul_of_free_quotient hfree₀ hp hp_ker
  let pA : (Fin ℓ → B) →ₗ[A] M := p.restrictScalars A
  have hpπ_ker : LinearMap.ker (pA ∘ₗ π) ≤ maximalIdeal A • ⊤ :=
    ker_comp_le_maximalIdeal_smul hp_ker_IB hπ hπ_ker
  have hKK' : LinearMap.ker π ≤ LinearMap.ker (pA ∘ₗ π) := fun v hv ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hv, map_zero]
  obtain ⟨hr0, htM_div⟩ := torsionRatio_eq_spanFinrank_ker_div A M (pA ∘ₗ π) (hp.comp hπ) hpπ_ker
  rw [Submodule.spanFinrank_top] at htM_div
  have hr_pos : 0 < r := hr0 ▸ torResidueFinrank_zero_pos_of_nontrivial A M
  exact ⟨hr_pos, hKK', hpπ_ker, htM_div⟩

private theorem composite_presentation_props
    {A B M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Nontrivial M]
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M))))
    {ℓ r : ℕ} {p : (Fin ℓ → B) →ₗ[B] M} (hp : Function.Surjective p)
    (hp_ker : LinearMap.ker p ≤ maximalIdeal B • ⊤)
    {π : (Fin r → A) →ₗ[A] (Fin ℓ → B)} (hπ : Function.Surjective π)
    (hπ_ker : LinearMap.ker π ≤ maximalIdeal A • ⊤) :
    0 < r ∧
      LinearMap.ker π ≤ LinearMap.ker ((p.restrictScalars A) ∘ₗ π) ∧
      LinearMap.ker ((p.restrictScalars A) ∘ₗ π) ≤ maximalIdeal A • ⊤ ∧
      torsionRatio A M =
        ((LinearMap.ker ((p.restrictScalars A) ∘ₗ π)).spanFinrank : ℚ) / (r : ℚ) ∧
      torsionRatio A B = ((LinearMap.ker π).spanFinrank : ℚ) / (r : ℚ) := by
  have : Module.Finite A M := Module.Finite.trans B M
  have hℓ_pos : 0 < ℓ := by
    rw [← (torsionRatio_eq_spanFinrank_ker_div B M p hp hp_ker).1]
    exact torResidueFinrank_zero_pos_of_nontrivial B M
  obtain ⟨hr_pos, hKK', hpπ_ker, htM_div⟩ :=
    composite_presentation_props_M hfree₀ hp hp_ker hπ hπ_ker
  have htB_div := (torsionRatio_eq_spanFinrank_ker_div A (Fin ℓ → B) π hπ hπ_ker).2
  rw [Submodule.spanFinrank_top, torsionRatio_pi_eq hℓ_pos] at htB_div
  exact ⟨hr_pos, hKK', hpπ_ker, htM_div, htB_div⟩

private theorem range_eq_of_le_of_spanFinrank_le_of_iInf_ker_eq_bot
    {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {n δ r d : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ ≤ n)
    {K' : Submodule A (Fin r → A)} (hK'_max : K' ≤ maximalIdeal A • ⊤)
    (hK'_span : K'.spanFinrank ≤ d)
    {D : Matrix (Fin r) (Fin d) A} (hD_le : LinearMap.range (Matrix.mulVecLin D) ≤ K')
    {D_part : Fin n → Matrix (Fin r) (Fin d) A} (hD_part : D = ∑ i, x i • D_part i)
    (hker_inf : (⨅ i : Fin δ,
      LinearMap.ker (Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A)))) = ⊥) :
    LinearMap.range (Matrix.mulVecLin D) = K' := by
  have : Module.Finite A K' := Module.IsNoetherian.finite A K'
  obtain ⟨g', hg'⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (Module.Finite.fg_top (R := A) (M := K')) d).mp (by rwa [Submodule.spanFinrank_top])
  let D' : Matrix (Fin r) (Fin d) A := Matrix.of fun k l ↦ (g' l).1 k
  have hD' : LinearMap.range (Matrix.mulVecLin D') = K' := by
    have : Matrix.mulVecLin D' = K'.subtype ∘ₗ Fintype.linearCombination A g' := by
      ext l k; simp [D', Matrix.mulVec_single]
    rw [this, LinearMap.range_comp, Fintype.range_linearCombination, hg', Submodule.map_top,
      Submodule.range_subtype]
  let π_quot : (Fin r → A) →ₗ[A] (Fin r → A) ⧸ K' := K'.mkQ
  have hker_quot : LinearMap.ker π_quot = K' := Submodule.ker_mkQ K'
  obtain ⟨D'_part, hD'_part⟩ := exists_matrix_sum_smul_of_ker_le_maximalIdeal_smul hx
    (hker_quot.symm ▸ hK'_max) (hker_quot.symm ▸ hD'.le)
  have hcol_mem (l : Fin d) :
      Matrix.mulVecLin D (Pi.single l 1) ∈ LinearMap.range (Matrix.mulVecLin D') :=
    hD' ▸ hD_le ⟨Pi.single l 1, rfl⟩
  choose colP hcolP using hcol_mem
  let P : Matrix (Fin d) (Fin d) A := Matrix.of fun q l ↦ colP l q
  have hDP : D = D' * P := by
    ext k l
    have hl := congrFun (hcolP l) k
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hl
    simpa only [Matrix.mul_apply, P, Matrix.of_apply] using hl.symm
  have hpart_res (idx : Fin n) :
      (D_part idx).map (residue A) = (D'_part idx).map (residue A) * P.map (residue A) := by
    ext k l
    have hsum_zero : ∑ j : Fin n, (D_part j k l - (D'_part j * P) k l) * x j = 0 := by
      have hentry : D k l = (D' * P) k l := congrFun (congrFun hDP k) l
      rw [hD_part, hD'_part, Matrix.sum_mul] at hentry
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.smul_mul, smul_eq_mul] at hentry
      calc ∑ j : Fin n, (D_part j k l - (D'_part j * P) k l) * x j
        _ = (∑ j : Fin n, x j * D_part j k l) - ∑ j : Fin n, x j * (D'_part j * P) k l := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := sub_eq_zero.mpr hentry
    have hmem := TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hx hn
      (hsum_zero ▸ zero_mem (maximalIdeal A ^ 2)) idx
    have hres0 := (residue_eq_zero_iff _).mpr hmem
    rw [map_sub, sub_eq_zero] at hres0
    simpa [Matrix.mul_apply] using hres0
  let Pbar : Matrix (Fin d) (Fin d) (ResidueField A) := P.map (residue A)
  have hPbar_inj : Function.Injective (Matrix.mulVecLin Pbar) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro v hv
    rw [← hker_inf, Submodule.mem_iInf]; intro i
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hpart_res ⟨i.1, by omega⟩,
      ← Matrix.mulVec_mulVec, show Pbar.mulVec v = 0 from hv, Matrix.mulVec_zero]
  let eP := LinearEquiv.ofBijective (Matrix.mulVecLin Pbar)
    ⟨hPbar_inj, LinearMap.injective_iff_surjective.mp hPbar_inj⟩
  let Qbar : Matrix (Fin d) (Fin d) (ResidueField A) := LinearMap.toMatrix' eP.symm.toLinearMap
  have hPQ : Pbar * Qbar = 1 := by
    have hP_mat : Pbar = LinearMap.toMatrix' eP.toLinearMap :=
      (LinearMap.toMatrix'_toLin' Pbar).symm
    rw [hP_mat, ← LinearMap.toMatrix'_mul,
      show eP.toLinearMap * eP.symm.toLinearMap = 1 from LinearMap.ext eP.apply_symm_apply,
      LinearMap.toMatrix'_one]
  have hunit_bar : IsUnit Pbar.det :=
    IsUnit.of_mul_eq_one Qbar.det (by rw [← Matrix.det_mul, hPQ, Matrix.det_one])
  have hunit_P : IsUnit P.det := by
    dsimp only [Pbar] at hunit_bar
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hunit_bar
    exact isUnit_of_map_unit (residue A) P.det hunit_bar
  have hD'_eq : D' = D * P⁻¹ := by
    rw [hDP, Matrix.mul_assoc, Matrix.mul_nonsing_inv P hunit_P, Matrix.mul_one]
  refine le_antisymm hD_le ?_
  rw [← hD']
  rintro _ ⟨u, rfl⟩
  exact ⟨P⁻¹.mulVec u, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hD'_eq]⟩

end PresentationAndMatrix

/-! ### 4. Freeness criteria over complete intersections (Theorems 4.12 and 1.4) -/

section CompleteIntersectionFreeness

private theorem thm_vp_nontrivial_free
    {A : Type u} {B : Type*} {M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Nontrivial M] {n δ : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ_edim : δ + (maximalIdeal B).spanFinrank ≤ n) (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    Module.Free B M ∧
      IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)) ∧
      ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
      (maximalIdeal B).spanFinrank + δ = (maximalIdeal A).spanFinrank ∧
      torsionRatio A M = (δ : ℚ) ∧
      (δ : ℚ) = ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) := by
  have : Module.Finite A M := Module.Finite.trans B M
  have hδ : δ ≤ n := by omega
  let x_tail : Fin (n - δ) → A := fun j ↦ x ⟨δ + j.1, by omega⟩
  let y : Fin (n - δ) → B := algebraMap A B ∘ x_tail
  let JB : Ideal B := Ideal.span (Set.range y)
  let IB : Ideal B := (maximalIdeal A).map (algebraMap A B)
  have hx_indep_A : IsIndependentSeq (A := A) M x_tail :=
    isIndependentSeq_drop_of_torsionRatio_le hx hn hδ ht hm
  have hy_indep_B : IsIndependentSeq (A := B) M y :=
    (isIndependentSeq_algebraMap_comp_iff (A := A) (B := B) M x_tail).mp hx_indep_A
  have hym : ∀ j, y j ∈ maximalIdeal B := fun j ↦ by
    have hxj : x_tail j ∈ maximalIdeal A := hx ▸ Ideal.subset_span ⟨⟨δ + j.1, by omega⟩, rfl⟩
    exact map_maximalIdeal_le (algebraMap A B) (Ideal.mem_map_of_mem _ hxj)
  have hn_sub : (maximalIdeal B).spanFinrank ≤ n - δ := by omega
  obtain ⟨hedB_eq, -, hCI_JB, hdim_JB, hfree_JB, -, -⟩ :=
    freeness_criterion_of_isIndependentSeq (A := B) (M := M) hym hy_indep_B hn_sub
  have hann_JB : Module.annihilator B (M ⧸ (JB • (⊤ : Submodule B M))) = JB :=
    annihilator_quotient_span_eq_of_isIndependentSeq hym hy_indep_B hn_sub
  have hJB_eq_IB : JB = IB := by
    have hle : JB ≤ IB := by
      dsimp only [JB, y, IB]
      rw [Set.range_comp, ← Ideal.map_span]
      exact Ideal.map_mono (Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦
        hj ▸ hx ▸ Ideal.subset_span ⟨⟨δ + j.1, by omega⟩, rfl⟩)
    refine le_antisymm hle fun b hb ↦ ?_
    rw [← hann_JB, Module.mem_annihilator]; intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hbm : b • m ∈ IB • (⊤ : Submodule B M) := Submodule.smul_mem_smul hb Submodule.mem_top
    have hJB_map : JB = (Ideal.span (Set.range x_tail)).map (algebraMap A B) := by
      dsimp only [JB, y]; rw [Ideal.map_span, Set.range_comp]
    have hIB_smul : IB • (⊤ : Submodule B M) = JB • (⊤ : Submodule B M) := by
      apply Submodule.restrictScalars_injective A
      rw [Ideal.smul_restrictScalars, hJB_map, Ideal.smul_restrictScalars,
        Submodule.restrictScalars_top]
      exact hm
    rwa [hIB_smul] at hbm
  have hCI_IB : IsCompleteIntersection (B ⧸ IB) := by
    have htr : ∀ (I : Ideal B) (_ : I = IB) (inst : IsLocalRing (B ⧸ I)),
        @IsCompleteIntersection (B ⧸ I) _ inst → IsCompleteIntersection (B ⧸ IB) := by
      rintro _ rfl inst h; convert h
    exact htr JB hJB_eq_IB _ hCI_JB
  have hdim_IB : ringKrullDim (B ⧸ IB) = 0 := hJB_eq_IB ▸ hdim_JB
  have hfree_IB : Module.Free (B ⧸ IB) (M ⧸ (IB • (⊤ : Submodule B M))) := hJB_eq_IB ▸ hfree_JB
  have ht_eq : torsionRatio A M = (δ : ℚ) :=
    le_antisymm ht (le_torsionRatio_of_maximalIdeal_smul_eq_span_drop hx hn hδ hm)
  have hedB_add : (maximalIdeal B).spanFinrank + δ = (maximalIdeal A).spanFinrank := by omega
  have hδ_rat : (δ : ℚ) = ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) :=
    by rw [hn, ← hedB_eq, Nat.cast_sub hδ]; ring
  set ℓ := Module.finrank (ResidueField B) (ResidueField B ⊗[B] M)
  obtain ⟨p, hp, hp_ker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B M
  set r := Module.finrank (ResidueField A) (ResidueField A ⊗[A] (Fin ℓ → B))
  obtain ⟨π, hπ, hπ_ker⟩ :=
    TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A (Fin ℓ → B)
  obtain ⟨hr_pos, hKK', hpπ_ker, htM_div⟩ :=
    composite_presentation_props_M hfree_IB hp hp_ker hπ hπ_ker
  let K := LinearMap.ker π
  let K' := LinearMap.ker ((p.restrictScalars A) ∘ₗ π)
  have hK'_span : K'.spanFinrank = δ * r := by
    have hq : (K'.spanFinrank : ℚ) / (r : ℚ) = (δ : ℚ) := htM_div.symm.trans ht_eq
    rw [div_eq_iff (Nat.cast_ne_zero.mpr hr_pos.ne')] at hq
    exact_mod_cast hq
  have hx_in_JB (i : Fin δ) :
      algebraMap A B (x ⟨i.1, by omega⟩) ∈ LinearMap.range (Fintype.linearCombination B y) := by
    rw [Fintype.range_linearCombination, Ideal.submodule_span_eq, show Ideal.span (Set.range y) = JB
      from rfl, hJB_eq_IB]
    exact Ideal.mem_map_of_mem _ (hx ▸ Ideal.subset_span ⟨⟨i.1, by omega⟩, rfl⟩)
  choose b hb using hx_in_JB
  choose β hβ using fun (i : Fin δ) (j : Fin (n - δ)) (k : Fin r) ↦
    hπ (b i j • π (Pi.single k 1))
  let eIdx : Fin δ × Fin r ≃ Fin (δ * r) := finProdFinEquiv
  let g_pair (i : Fin δ) (k : Fin r) : Fin r → A :=
    x ⟨i.1, by omega⟩ • (Pi.single k (1 : A) : Fin r → A) -
      ∑ j : Fin (n - δ), x ⟨δ + j.1, by omega⟩ • β i j k
  have hg_ker (i : Fin δ) (k : Fin r) : g_pair i k ∈ K := by
    rw [LinearMap.mem_ker]; dsimp only [g_pair]
    rw [map_sub, map_smul, map_sum]
    have hsum_eq : (∑ j : Fin (n - δ), π (x ⟨δ + j.1, by omega⟩ • β i j k)) =
        x ⟨i.1, by omega⟩ • π (Pi.single k 1) := by
      calc ∑ j : Fin (n - δ), π (x ⟨δ + j.1, by omega⟩ • β i j k)
        _ = ∑ j : Fin (n - δ), algebraMap A B (x ⟨δ + j.1, by omega⟩) •
              (b i j • π (Pi.single k 1)) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hβ i j k, algebraMap_smul]
        _ = (∑ j : Fin (n - δ), b i j • y j) • π (Pi.single k 1) := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm, ← smul_eq_mul]; rfl
        _ = algebraMap A B (x ⟨i.1, by omega⟩) • π (Pi.single k 1) := by
            rw [← Fintype.linearCombination_apply, hb i]
        _ = x ⟨i.1, by omega⟩ • π (Pi.single k 1) := algebraMap_smul B _ _
    rw [hsum_eq, sub_self]
  let D : Matrix (Fin r) (Fin (δ * r)) A :=
    Matrix.of fun row q ↦ g_pair (eIdx.symm q).1 (eIdx.symm q).2 row
  let D_part (idx : Fin n) : Matrix (Fin r) (Fin (δ * r)) A :=
    Matrix.of fun row q ↦
      if h : idx.1 < δ then
        if (⟨idx.1, h⟩ : Fin δ) = (eIdx.symm q).1 ∧ row = (eIdx.symm q).2 then 1 else 0
      else
        -β (eIdx.symm q).1 ⟨idx.1 - δ, by omega⟩ (eIdx.symm q).2 row
  have hD_part : D = ∑ idx : Fin n, x idx • D_part idx := by
    ext row q; set ik := eIdx.symm q
    simp only [D, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [fin_sum_split_drop hδ]
    have h1 : (∑ i : Fin δ, x ⟨i.1, by omega⟩ * D_part ⟨i.1, by omega⟩ row q) =
        x ⟨ik.1.1, by omega⟩ * ((Pi.single ik.2 (1 : A) : Fin r → A) row) := by
      rw [Finset.sum_eq_single ik.1]
      · dsimp [D_part]; rw [dite_eq_left ik.1.2]
        by_cases hrw : row = ik.2 <;> simp [ik, hrw]
      · intro i _ hi; dsimp [D_part]; rw [dite_eq_left i.2]
        have hne : ¬ ((⟨i.1, i.2⟩ : Fin δ) = ik.1 ∧ row = ik.2) := fun h ↦ hi h.1
        simp only [ik, hne, ↓reduceIte, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ ik.1)).elim
    have h2 : (∑ j : Fin (n - δ), x ⟨δ + j.1, by omega⟩ * D_part ⟨δ + j.1, by omega⟩ row q) =
        -∑ j : Fin (n - δ), x ⟨δ + j.1, by omega⟩ * β ik.1 j ik.2 row := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hnot : ¬ (δ + j.1 < δ) := by omega
      dsimp [D_part]; rw [dite_eq_right hnot, mul_neg]
      have hj : (⟨δ + j.1 - δ, by omega⟩ : Fin (n - δ)) = j := Fin.ext (by dsimp; omega)
      rw [hj]
    rw [h1, h2, ← sub_eq_add_neg]
    dsimp only [g_pair]
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rfl
  have hD_le_K : LinearMap.range (Matrix.mulVecLin D) ≤ K := by
    rintro _ ⟨v, rfl⟩
    have hv_sum : Matrix.mulVecLin D v =
        ∑ q : Fin (δ * r), v q • g_pair (eIdx.symm q).1 (eIdx.symm q).2 := by
      ext row
      simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
    rw [hv_sum]
    exact sum_mem fun q _ ↦ K.smul_mem (v q) (hg_ker _ _)
  have hker_inf : (⨅ i : Fin δ,
      LinearMap.ker (Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A)))) = ⊥ := by
    rw [eq_bot_iff]; intro v hv; ext q
    set ik := eIdx.symm q
    have hvi := (Submodule.mem_iInf _).mp hv ik.1
    have hrow := congrFun hvi ik.2
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Pi.zero_apply] at hrow
    rw [Finset.sum_eq_single q] at hrow
    · dsimp [D_part] at hrow
      rw [dite_eq_left ik.1.2] at hrow
      simp only [ik, and_self, ↓reduceIte, map_one, one_mul] at hrow
      exact hrow
    · intro q' _ hqq'; dsimp [D_part]; rw [dite_eq_left ik.1.2]
      have hne : ¬ ((⟨ik.1.1, ik.1.2⟩ : Fin δ) = (eIdx.symm q').1 ∧ ik.2 = (eIdx.symm q').2) := by
        rintro ⟨h1, h2⟩; exact hqq' (eIdx.symm.injective (Prod.ext h1.symm h2.symm))
      simp only [hne, ↓reduceIte, map_zero, zero_mul]
    · intro hnot; exact (hnot (Finset.mem_univ q)).elim
  have hrange_eq : LinearMap.range (Matrix.mulVecLin D) = K' :=
    range_eq_of_le_of_spanFinrank_le_of_iInf_ker_eq_bot hx hn hδ hpπ_ker hK'_span.le
      (hD_le_K.trans hKK') hD_part hker_inf
  have hK_eq_K' : K = K' := le_antisymm hKK' (by rw [← hrange_eq]; exact hD_le_K)
  have hfreeB : Module.Free B M := (bijective_and_free_of_ker_comp_eq hp hπ hK_eq_K').2
  exact ⟨hfreeB, hCI_IB, hdim_IB, hedB_add, ht_eq, hδ_rat⟩

private theorem thm_vp_nontrivial
    {A B M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Nontrivial M] {n δ : ℕ} {x : Fin n → A}
    (hx : Ideal.span (Set.range x) = maximalIdeal A) (hn : (maximalIdeal A).spanFinrank = n)
    (hδ_edim : δ + (maximalIdeal B).spanFinrank ≤ n) (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    Module.Free B M ∧
      IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)) ∧
      ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
      (maximalIdeal B).spanFinrank + δ = (maximalIdeal A).spanFinrank ∧
      torsionRatio A M = (δ : ℚ) ∧
      (δ : ℚ) = ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) ∧
      torsionRatio A M = torsionRatio A B := by
  have : Module.Finite A M := Module.Finite.trans B M
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := thm_vp_nontrivial_free hx hn hδ_edim ht hm
  exact ⟨h1, h2, h3, h4, h5, h6, torsionRatio_eq_of_free A B M⟩

/-- **Theorem 4.12(1)**: along a finite local morphism `A → B` of Noetherian
local rings, if `M` is a finitely generated `B`-module, `x : Fin n → A` is a minimal system of
generators of `maximalIdeal A`, `δ + edim(B) ≤ edim(A)`, `t_A(M) ≤ δ`, and
`𝔪_A M = (x_{δ+1}, …, x_n) M`, then `M` is free over `B`. -/
theorem free_of_torsionRatio_le_of_maximalIdeal_smul_eq_span_drop
    (A : Type u) (B : Type*) (M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    {n δ : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ + (maximalIdeal B).spanFinrank ≤ n)
    (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    Module.Free B M := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Module.Free.of_subsingleton B M
  · exact (thm_vp_nontrivial_free hx hn hδ ht hm).1

/-- **Theorem 4.12(2)**: under the hypotheses of Theorem 4.12 with `M`
nontrivial, `B ⧸ 𝔪_A B` is a zero-dimensional complete intersection and
`t_A(M) = δ = edim(A) - edim(B) = t_A(B)`. -/
theorem isCompleteIntersection_and_torsionRatio_eq_of_maximalIdeal_smul_eq_span_drop
    (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Nontrivial M]
    {n δ : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ + (maximalIdeal B).spanFinrank ≤ n)
    (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)) ∧
      ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
      (maximalIdeal B).spanFinrank + δ = (maximalIdeal A).spanFinrank ∧
      torsionRatio A M = (δ : ℚ) ∧
      (δ : ℚ) = ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) ∧
      torsionRatio A M = torsionRatio A B :=
  (thm_vp_nontrivial hx hn hδ ht hm).2

/-- **Theorem 4.12** (, combined): along a finite local morphism `A → B` of
Noetherian local rings, if `M` is a finitely generated `B`-module satisfying `t_A(M) ≤ δ ≤
edim(A) - edim(B)` and `𝔪_A M = (x_{δ+1}, …, x_n) M` for some minimal system of generators
`x : Fin n → A` of `maximalIdeal A`, then `M` is free over `B`, and when `M` is nontrivial,
`B ⧸ 𝔪_A B` is a zero-dimensional complete intersection with
`t_A(M) = δ = edim(A) - edim(B) = t_A(B)`. -/
theorem free_and_isCompleteIntersection_of_torsionRatio_le
    (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    {n δ : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ + (maximalIdeal B).spanFinrank ≤ n)
    (ht : torsionRatio A M ≤ (δ : ℚ))
    (hm : maximalIdeal A • (⊤ : Submodule A M) =
      Ideal.span (Set.range fun j : Fin (n - δ) ↦ x ⟨δ + j.1, by omega⟩) • ⊤) :
    Module.Free B M ∧
      (Nontrivial M →
        IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)) ∧
          ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
          (maximalIdeal B).spanFinrank + δ = (maximalIdeal A).spanFinrank ∧
          torsionRatio A M = (δ : ℚ) ∧
          (δ : ℚ) = ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) ∧
          torsionRatio A M = torsionRatio A B) :=
  ⟨free_of_torsionRatio_le_of_maximalIdeal_smul_eq_span_drop A B M hx hn hδ ht hm,
    fun hnt ↦ @isCompleteIntersection_and_torsionRatio_eq_of_maximalIdeal_smul_eq_span_drop
      A B M _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnt _ _ _ hx hn hδ ht hm⟩

private theorem free_and_torsionRatio_eq_of_isCompleteIntersection_aux
    {A : Type u} {B : Type*} {M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite A M] [Nontrivial M]
    (hCI : IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    (ht : torsionRatio A M ≤
      ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ)) :
    Module.Free B M ∧
      ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
      torsionRatio A M =
        ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) := by
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite A B M
  set n := (maximalIdeal A).spanFinrank
  set mB := (maximalIdeal B).spanFinrank
  have hmB_le_n : mB ≤ n := by
    exact_mod_cast sub_nonneg.mp ((torsionRatio_nonneg A M).trans ht)
  set δ := n - mB
  have hδ_cast : (δ : ℚ) = (n : ℚ) - (mB : ℚ) := Nat.cast_sub hmB_le_n
  have hmu_le : ((maximalIdeal A).map (algebraMap A B)).spanFinrank ≤ n - δ := by
    have hci_le := IsLocalRing.spanFinrank_map_maximalIdeal_le_of_isCompleteIntersection hCI
    rwa [show n - δ = mB by omega]
  obtain ⟨x, hx_span, hx_map⟩ :=
    exists_minimal_span_maximalIdeal_map_eq_span_drop (A := A) (B := B) rfl (Nat.sub_le n mB) hmu_le
  let y : Fin (n - δ) → A := fun j ↦ x ⟨δ + j.1, by omega⟩
  have hmap_y : (Ideal.span (Set.range y)).map (algebraMap A B) =
      (maximalIdeal A).map (algebraMap A B) := by
    rw [Ideal.map_span, ← Set.range_comp]; exact hx_map
  have hm_smul : maximalIdeal A • (⊤ : Submodule A M) = Ideal.span (Set.range y) • ⊤ :=
    smul_top_eq_of_map_algebraMap_eq hmap_y.symm
  obtain ⟨hfree, -, hdim, -, htM, -⟩ :=
    thm_vp_nontrivial_free (A := A) (B := B) (M := M) hx_span rfl
      (by dsimp only [δ, mB, n]; omega) (hδ_cast.symm ▸ ht) hm_smul
  exact ⟨hfree, hdim, htM.trans hδ_cast⟩

/-- Torsion-ratio form of Theorem 1.4 (`balanced.tex:972`): if `A → B` is a finite local morphism
of Noetherian local rings with complete intersection closed fiber `B ⧸ 𝔪_A B` and `M` is a
nontrivial `B`-module of finite type over `A` satisfying `t_A(M) ≤ edim(A) - edim(B)`, then `M` is
free over `B`, `ringKrullDim (B ⧸ 𝔪_A B) = 0`, and `t_A(M) = edim(A) - edim(B) = t_A(B)`. -/
theorem free_and_torsionRatio_eq_of_isCompleteIntersection
    (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite A M] [Nontrivial M]
    (hCI : IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    (ht : torsionRatio A M ≤
      ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ)) :
    Module.Free B M ∧
      ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) = 0 ∧
      torsionRatio A M =
        ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) ∧
      torsionRatio A B =
        ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) := by
  have : Module.Finite B M := Module.Finite.of_restrictScalars_finite A B M
  obtain ⟨hfree, hdim, htM⟩ := free_and_torsionRatio_eq_of_isCompleteIntersection_aux hCI ht
  have : Module.Free B M := hfree
  exact ⟨hfree, hdim, htM, (torsionRatio_eq_of_free A B M).symm.trans htM⟩

/-- **Theorem 1.4**: let `A → B` be a finite local morphism of Noetherian
local rings such that `B ⧸ 𝔪_A B` is a complete intersection, and let `M` be a `B`-module of
finite type over `A`. If
`dim_k Tor_1^A(M, k) ≤ (edim(A) - edim(B)) · dim_k Tor_0^A(M, k)`, then `M` is free over `B` and
`dim_k Tor_1^A(M, k) = (edim(A) - edim(B)) · dim_k Tor_0^A(M, k)`. -/
theorem free_and_torResidueFinrank_eq_of_isCompleteIntersection
    (A : Type u) (B : Type*) (M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite A M]
    (hCI : IsCompleteIntersection (B ⧸ (maximalIdeal A).map (algebraMap A B)))
    (htor : (torResidueFinrank A M 1 : ℤ) ≤
      (((maximalIdeal A).spanFinrank : ℤ) - ((maximalIdeal B).spanFinrank : ℤ)) *
        (torResidueFinrank A M 0 : ℤ)) :
    Module.Free B M ∧
      (torResidueFinrank A M 1 : ℤ) =
        (((maximalIdeal A).spanFinrank : ℤ) - ((maximalIdeal B).spanFinrank : ℤ)) *
          (torResidueFinrank A M 0 : ℤ) := by
  rcases subsingleton_or_nontrivial M with _ | _
  · refine ⟨Module.Free.of_subsingleton B M, ?_⟩
    have : Subsingleton (ResidueField A ⊗[A] M) :=
      (IsLocalRing.subsingleton_tensorProduct (R := A) (M := M)).mpr inferInstance
    have h0 : torResidueFinrank A M 0 = 0 := by
      rw [torResidueFinrank_zero_eq_finrank_tensor]; exact Module.finrank_zero_of_subsingleton
    have : Module.Free A M := Module.Free.of_subsingleton A M
    have : Subsingleton (TorResidue A M 1) :=
      (free_iff_subsingleton_torResidue_one (A := A) (M := M)).mp inferInstance
    have h1 : torResidueFinrank A M 1 = 0 := by
      rw [torResidueFinrank_def]; exact Module.finrank_zero_of_subsingleton
    simp [h0, h1]
  · have h0_posQ : (0 : ℚ) < (torResidueFinrank A M 0 : ℚ) :=
      Nat.cast_pos.mpr (torResidueFinrank_zero_pos_of_nontrivial A M)
    have htorQ : (torResidueFinrank A M 1 : ℚ) ≤
        (((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ)) *
          (torResidueFinrank A M 0 : ℚ) := by exact_mod_cast htor
    have ht_le : torsionRatio A M ≤
        ((maximalIdeal A).spanFinrank : ℚ) - ((maximalIdeal B).spanFinrank : ℚ) := by
      rw [torsionRatio_def, div_le_iff₀ h0_posQ]; exact htorQ
    obtain ⟨hfree, -, ht_eq⟩ := free_and_torsionRatio_eq_of_isCompleteIntersection_aux hCI ht_le
    rw [torsionRatio_def, div_eq_iff h0_posQ.ne'] at ht_eq
    exact ⟨hfree, by exact_mod_cast ht_eq⟩

end CompleteIntersectionFreeness

/-! ### 5. Special-fiber freeness criteria (Remark 4.13 and Proposition 4.14) -/

section SpecialFiberFreeness

/-- **Remark 4.13** (`balanced.tex:1068-1070`, presentation form on `B^ℓ`): along a finite local
morphism `A → B` of Noetherian local rings, let `M` be a finitely generated `B`-module such that
`M ⧸ 𝔪_A M` is free over `B ⧸ 𝔪_A B` and `t_A(M) ≤ t_A(B)`. If `p : B^ℓ → M` is a minimal
`B`-presentation, `π : A^r → B^ℓ` is a minimal `A`-presentation, and `D = ∑_{i=1}^n x_i D_i` is a
minimal generating matrix of `ker π` (`d = μ_A(ker π)`) along a minimal generating tuple `x` of
`maximalIdeal A` with `⋂_{i < δ} ker D̄_i = 0` (`δ ≤ n`), then `p` is bijective and `M` is free
over `B`. -/
theorem free_of_presentation_pi_iInf_ker_eq_bot_of_torsionRatio_le
    {A B M : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    {n δ ℓ r d : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ ≤ n)
    {p : (Fin ℓ → B) →ₗ[B] M} (hp : Function.Surjective p)
    (hp_ker : LinearMap.ker p ≤ maximalIdeal B • ⊤)
    {π : (Fin r → A) →ₗ[A] (Fin ℓ → B)} (hπ : Function.Surjective π)
    (hπ_ker : LinearMap.ker π ≤ maximalIdeal A • ⊤)
    {D : Matrix (Fin r) (Fin d) A} (hd : (LinearMap.ker π).spanFinrank = d)
    (hD : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker π)
    {D_part : Fin n → Matrix (Fin r) (Fin d) A} (hD_part : D = ∑ i, x i • D_part i)
    (hker_inf : (⨅ i : Fin δ,
      LinearMap.ker (Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A)))) = ⊥)
    (ht : torsionRatio A M ≤ torsionRatio A B)
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M)))) :
    Function.Bijective p ∧ Module.Free B M := by
  have : Module.Finite A M := Module.Finite.trans B M
  rcases subsingleton_or_nontrivial M with _ | _
  · have hℓ0 : ℓ = 0 := by
      rw [← (torsionRatio_eq_spanFinrank_ker_div B M p hp hp_ker).1,
        torResidueFinrank_zero_eq_finrank_tensor]
      have : Subsingleton (ResidueField B ⊗[B] M) :=
        (IsLocalRing.subsingleton_tensorProduct (R := B) (M := M)).mpr inferInstance
      exact Module.finrank_zero_of_subsingleton
    subst hℓ0
    exact ⟨⟨Function.injective_of_subsingleton p, hp⟩, Module.Free.of_subsingleton B M⟩
  obtain ⟨hr_pos, hKK', hpπ_ker, htM_div, htB_div⟩ :=
    composite_presentation_props hfree₀ hp hp_ker hπ hπ_ker
  let K' := LinearMap.ker ((p.restrictScalars A) ∘ₗ π)
  have hK'_span_le : K'.spanFinrank ≤ d := by
    have hdiv_le : (K'.spanFinrank : ℚ) / (r : ℚ) ≤ (d : ℚ) / (r : ℚ) := by
      rw [← htM_div, ← hd, ← htB_div]; exact ht
    exact_mod_cast (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr_pos)).mp hdiv_le
  have hK_eq_K' : LinearMap.ker π = K' := by
    rw [← hD]
    exact range_eq_of_le_of_spanFinrank_le_of_iInf_ker_eq_bot hx hn hδ hpπ_ker hK'_span_le
      (hD.symm ▸ hKK') hD_part hker_inf
  exact bijective_and_free_of_ker_comp_eq hp hπ hK_eq_K'

/-- **Remark 4.13** (`balanced.tex:1068-1070`, module-independent form on `B`): along a finite
local morphism `A → B` of Noetherian local rings, suppose `π₀ : A^{r₀} → B` is a minimal
`A`-presentation with minimal kernel matrix `D₀ = ∑_{i=1}^n x_i D₀_i` (`d₀ = μ_A(ker π₀)`) along a
minimal generating tuple `x` of `maximalIdeal A` satisfying `⋂_{i < δ} ker D̄₀_i = 0` (`δ ≤ n`).
Then every finitely generated `B`-module `M` with `t_A(M) ≤ t_A(B)` and `M ⧸ 𝔪_A M` free over
`B ⧸ 𝔪_A B` is free over `B`. -/
theorem free_of_iInf_ker_eq_bot_of_torsionRatio_le
    (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    {n δ r₀ d₀ : ℕ} {x : Fin n → A} (hx : Ideal.span (Set.range x) = maximalIdeal A)
    (hn : (maximalIdeal A).spanFinrank = n) (hδ : δ ≤ n)
    {π₀ : (Fin r₀ → A) →ₗ[A] B} (hπ₀ : Function.Surjective π₀)
    (hker₀ : LinearMap.ker π₀ ≤ maximalIdeal A • ⊤)
    {D₀ : Matrix (Fin r₀) (Fin d₀) A} (hd₀ : (LinearMap.ker π₀).spanFinrank = d₀)
    (hD₀ : LinearMap.range (Matrix.mulVecLin D₀) = LinearMap.ker π₀)
    {D₀_part : Fin n → Matrix (Fin r₀) (Fin d₀) A} (hD₀_part : D₀ = ∑ i, x i • D₀_part i)
    (hker_inf₀ : (⨅ i : Fin δ,
      LinearMap.ker (Matrix.mulVecLin ((D₀_part ⟨i.1, by omega⟩).map (residue A)))) = ⊥)
    (ht : torsionRatio A M ≤ torsionRatio A B)
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M)))) :
    Module.Free B M := by
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Module.Free.of_subsingleton B M
  set ℓ := Module.finrank (ResidueField B) (ResidueField B ⊗[B] M)
  obtain ⟨p, hp, hp_ker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B M
  let eRow : Fin ℓ × Fin r₀ ≃ Fin (ℓ * r₀) := finProdFinEquiv
  let eCol : Fin ℓ × Fin d₀ ≃ Fin (ℓ * d₀) := finProdFinEquiv
  let D : Matrix (Fin (ℓ * r₀)) (Fin (ℓ * d₀)) A :=
    Matrix.of fun row col ↦
      if (eRow.symm row).1 = (eCol.symm col).1 then D₀ (eRow.symm row).2 (eCol.symm col).2 else 0
  let D_part (i : Fin n) : Matrix (Fin (ℓ * r₀)) (Fin (ℓ * d₀)) A :=
    Matrix.of fun row col ↦
      if (eRow.symm row).1 = (eCol.symm col).1 then
        D₀_part i (eRow.symm row).2 (eCol.symm col).2
      else 0
  have hD_part : D = ∑ i : Fin n, x i • D_part i := by
    ext row col
    by_cases hs : (eRow.symm row).1 = (eCol.symm col).1
    · have h0 := congrFun (congrFun hD₀_part (eRow.symm row).2) (eCol.symm col).2
      simpa [D, D_part, hs, Matrix.sum_apply] using h0
    · simp [D, D_part, hs, Matrix.sum_apply]
  have hD_mulVec (v : Fin (ℓ * d₀) → A) (s : Fin ℓ) (k : Fin r₀) :
      D.mulVec v (eRow (s, k)) = D₀.mulVec (fun m ↦ v (eCol (s, m))) k := by
    simp only [Matrix.mulVec, dotProduct, D, Matrix.of_apply, eRow.symm_apply_apply]
    rw [← eCol.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp
    · intro s' _ hs'; simp [Ne.symm hs']
    · intro hnot; exact (hnot (Finset.mem_univ s)).elim
  have hD_range : LinearMap.range (Matrix.mulVecLin D) = LinearMap.ker (piPres ℓ π₀) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [mem_ker_piPres_iff]; intro s
      have heq : (fun k ↦ Matrix.mulVecLin D v (eRow (s, k))) =
          Matrix.mulVecLin D₀ (fun m ↦ v (eCol (s, m))) := funext (hD_mulVec v s)
      rw [heq, ← hD₀]; exact ⟨_, rfl⟩
    · intro w hw
      choose u hu using fun s ↦ hD₀.symm ▸ (mem_ker_piPres_iff w).mp hw s
      refine ⟨fun col ↦ u (eCol.symm col).1 (eCol.symm col).2, ?_⟩
      ext row
      have hrow : row = eRow (eRow.symm row) := (eRow.apply_symm_apply row).symm
      rw [hrow, Matrix.mulVecLin_apply, hD_mulVec]
      simp only [eCol.symm_apply_apply]
      exact congrFun (hu (eRow.symm row).1) (eRow.symm row).2
  have hd_piPres : (LinearMap.ker (piPres ℓ π₀)).spanFinrank = ℓ * d₀ := by
    rw [spanFinrank_ker_piPres ℓ π₀, hd₀]
  have hker_inf : (⨅ i : Fin δ,
      LinearMap.ker (Matrix.mulVecLin ((D_part ⟨i.1, by omega⟩).map (residue A)))) = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have hs_zero (s : Fin ℓ) : (fun m : Fin d₀ ↦ v (eCol (s, m))) = 0 := by
      rw [← Submodule.mem_bot (R := ResidueField A), ← hker_inf₀, Submodule.mem_iInf]; intro i
      have hvi := (Submodule.mem_iInf _).mp hv i
      rw [LinearMap.mem_ker]; ext k
      have hrow := congrFun hvi (eRow (s, k))
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, D_part,
        Matrix.of_apply, eRow.symm_apply_apply, Pi.zero_apply] at hrow ⊢
      rw [← eCol.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single s] at hrow
      · simpa using hrow
      · intro s' _ hs'; simp [Ne.symm hs']
      · intro hnot; exact (hnot (Finset.mem_univ s)).elim
    ext col
    rw [show col = eCol (eCol.symm col) from (eCol.apply_symm_apply col).symm]
    exact congrFun (hs_zero (eCol.symm col).1) (eCol.symm col).2
  exact (free_of_presentation_pi_iInf_ker_eq_bot_of_torsionRatio_le hx hn hδ hp hp_ker
    (piPres_surjective hπ₀) (ker_piPres_le_maximalIdeal_smul hker₀) hd_piPres hD_range hD_part
    hker_inf ht hfree₀).2

/-- **Proposition 4.14**: let `A → B` be a
finite local morphism of Noetherian local rings with `𝔪_A^2 = 0`, and let `M` be a finitely
generated `B`-module. If `t_A(M) ≤ t_A(B)` and `M ⧸ 𝔪_A M` is free over `B ⧸ 𝔪_A B`, then `M` is
free over `B`. -/
theorem free_of_maximalIdeal_sq_eq_bot_of_torsionRatio_le
    (A B M : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [Module.Finite A B] [IsLocalHom (algebraMap A B)]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] [Module.Finite B M]
    (hsq : maximalIdeal A ^ 2 = ⊥) (ht : torsionRatio A M ≤ torsionRatio A B)
    (hfree₀ : Module.Free (B ⧸ (maximalIdeal A).map (algebraMap A B))
      (M ⧸ (((maximalIdeal A).map (algebraMap A B)) • (⊤ : Submodule B M)))) :
    Module.Free B M := by
  have : Module.Finite A M := Module.Finite.trans B M
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Module.Free.of_subsingleton B M
  set ℓ := Module.finrank (ResidueField B) (ResidueField B ⊗[B] M)
  obtain ⟨p, hp, hp_ker⟩ := TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul B M
  set r := Module.finrank (ResidueField A) (ResidueField A ⊗[A] (Fin ℓ → B))
  obtain ⟨π, hπ, hπ_ker⟩ :=
    TauCeti.IsLocalRing.exists_surjective_ker_le_maximalIdeal_smul A (Fin ℓ → B)
  obtain ⟨hr_pos, hKK', hpπ_ker, htM_div, htB_div⟩ :=
    composite_presentation_props hfree₀ hp hp_ker hπ hπ_ker
  let K := LinearMap.ker π
  let K' := LinearMap.ker ((p.restrictScalars A) ∘ₗ π)
  have hspan_le : (⊤ : Submodule A K').spanFinrank ≤ (⊤ : Submodule A K).spanFinrank := by
    rw [Submodule.spanFinrank_top, Submodule.spanFinrank_top]
    have hdiv_le : (K'.spanFinrank : ℚ) / (r : ℚ) ≤ (K.spanFinrank : ℚ) / (r : ℚ) := by
      rw [← htM_div, ← htB_div]; exact ht
    exact_mod_cast (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr_pos)).mp hdiv_le
  have hkill_K' : maximalIdeal A • (⊤ : Submodule A K') = ⊥ := eq_bot_iff.mpr fun z hz ↦
    Submodule.smul_induction_on hz
      (fun a ha w _ ↦ by
        ext k; change a * w.1 k = 0
        have hprod : a * w.1 k ∈ maximalIdeal A ^ 2 := by
          rw [pow_two]
          exact Ideal.mul_mem_mul ha ((mem_ideal_smul_pi_iff_forall _ w.1).mp (hpπ_ker w.2) k)
        rwa [hsq, Ideal.mem_bot] at hprod)
      (fun _ _ hx hy ↦ by rw [Submodule.mem_bot] at hx hy ⊢; rw [hx, hy, add_zero])
  let inc : K →ₗ[A] K' := Submodule.inclusion hKK'
  let incQ : (K ⧸ (maximalIdeal A • (⊤ : Submodule A K))) →ₗ[ResidueField A]
      (K' ⧸ (maximalIdeal A • (⊤ : Submodule A K'))) :=
    (Submodule.mapQ _ _ inc (Submodule.smul_top_le_comap_smul_top _ inc)).extendScalarsOfSurjective
      residue_surjective
  have hincQ_inj : Function.Injective incQ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hmem : inc x ∈ maximalIdeal A • (⊤ : Submodule A K') :=
      (Submodule.Quotient.mk_eq_zero _).mp hq
    rw [hkill_K', Submodule.mem_bot] at hmem
    rw [Submodule.inclusion_injective hKK' (hmem.trans (map_zero inc).symm),
      Submodule.Quotient.mk_zero]
    exact zero_mem _
  have : Module.Finite A K := Module.IsNoetherian.finite A K
  have : Module.Finite A K' := Module.IsNoetherian.finite A K'
  have : Module.Finite (ResidueField A) (K ⧸ (maximalIdeal A • (⊤ : Submodule A K))) :=
    Module.Finite.equiv (torZeroResidueEquivQuotient A K)
  have : Module.Finite (ResidueField A) (K' ⧸ (maximalIdeal A • (⊤ : Submodule A K'))) :=
    Module.Finite.equiv (torZeroResidueEquivQuotient A K')
  have hfin_eq : Module.finrank (ResidueField A) (K ⧸ (maximalIdeal A • (⊤ : Submodule A K))) =
      Module.finrank (ResidueField A) (K' ⧸ (maximalIdeal A • (⊤ : Submodule A K'))) := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hincQ_inj) ?_
    rw [← (torZeroResidueEquivQuotient A K').finrank_eq,
      ← (torZeroResidueEquivQuotient A K).finrank_eq, ← torResidueFinrank_def,
      ← torResidueFinrank_def, torResidueFinrank_zero_eq_spanFinrank A K',
      torResidueFinrank_zero_eq_spanFinrank A K]
    exact hspan_le
  have hincQ_surj : Function.Surjective incQ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hincQ_inj
  have hK_eq_K' : K = K' := le_antisymm hKK' fun v hv ↦ by
    obtain ⟨q, hq⟩ := hincQ_surj (Submodule.Quotient.mk ⟨v, hv⟩)
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hdiff : inc w - ⟨v, hv⟩ ∈ maximalIdeal A • (⊤ : Submodule A K') :=
      (Submodule.Quotient.eq _).mp hq
    rw [hkill_K', Submodule.mem_bot, sub_eq_zero] at hdiff
    have hvw : w.1 = v := congrArg Subtype.val hdiff
    exact hvw ▸ w.2
  exact (bijective_and_free_of_ker_comp_eq hp hπ hK_eq_K').2

end SpecialFiberFreeness

end Papers.arxiv_2204_07006
