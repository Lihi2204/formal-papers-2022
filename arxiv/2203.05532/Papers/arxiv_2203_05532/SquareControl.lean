module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_05532.Partition

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous


/-!
# Controlling `F_square` (`fsquare.tex`, §5.1)

Formalizes Subsection 5.1 (`fsquare.tex`) of `arXiv:2203.05532` on standard Lean axioms (`0`
megatheorems):

* **Lemma (`[S19, Cor. 43]`, )**: `two_square_linSpace_le_four` and
  `twoSquareSpace` (`V(Q₁, Q₂)` of dimension `≤ 4`).
* **Lemma**: `mem_adjoin_of_two_mem_FSquareRel_inter`.
* **Lemma**: `control_FSquare`.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section ControlFSquare

/-- **Helper**: if `Q = b ^ 2 - ℓ ^ 2 ≠ 0` (`b, ℓ ∈ S_1`, `CharZero K`), then `b, ℓ ∈ linSpaceOld Q`
and `quadRank Q = 1`. -/
private lemma mem_linSpaceOld_of_sq_sub_sq {σ K : Type*} [Field K] [CharZero K]
    {Q b ℓ : MvPolynomial σ K} (hb : b ∈ linearForms σ K) (hℓ : ℓ ∈ linearForms σ K)
    (hQ0 : Q ≠ 0) (heq : Q = b ^ 2 - ℓ ^ 2) :
    quadRank Q = 1 ∧ b ∈ linSpaceOld Q ∧ ℓ ∈ linSpaceOld Q := by
  have hfac : Q = (b - ℓ) * (b + ℓ) := by rw [heq]; ring
  have hQ_quad : Q ∈ quadForms σ K := by
    rw [heq]; exact Submodule.sub_mem _ (sq_mem_quadForms hb) (sq_mem_quadForms hℓ)
  have hbm_lin : b - ℓ ∈ linearForms σ K := Submodule.sub_mem _ hb hℓ
  have hbp_lin : b + ℓ ∈ linearForms σ K := Submodule.add_mem _ hb hℓ
  have hrk : quadRank Q = 1 :=
    (quadRank_eq_one_iff hQ_quad).mpr ⟨hQ0, b - ℓ, hbm_lin, b + ℓ, hbp_lin, hfac⟩
  have hdec : IsQuadDecomp Q 1 ![b - ℓ] ![b + ℓ] :=
    ⟨fun i ↦ by fin_cases i; exact hbm_lin, fun i ↦ by fin_cases i; exact hbp_lin,
      by simpa using hfac⟩
  have hsp := minimal_repr_span_eq_linSpaceOld_of_eq hdec hrk
  have hm_mem : b - ℓ ∈ linSpaceOld Q := hsp ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩)
  have hp_mem : b + ℓ ∈ linSpaceOld Q := hsp ▸ Submodule.subset_span (Or.inr ⟨0, rfl⟩)
  have hb_eq : b = (2⁻¹ : K) • ((b + ℓ) + (b - ℓ)) := by
    simp only [MvPolynomial.smul_eq_C_mul]
    have h2 : (C (2⁻¹ : K) : MvPolynomial σ K) * (2 : MvPolynomial σ K) = 1 := by
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    linear_combination -b * h2
  have hℓ_eq : ℓ = (2⁻¹ : K) • ((b + ℓ) - (b - ℓ)) := by
    simp only [MvPolynomial.smul_eq_C_mul]
    have h2 : (C (2⁻¹ : K) : MvPolynomial σ K) * (2 : MvPolynomial σ K) = 1 := by
      rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    linear_combination -ℓ * h2
  exact ⟨hrk, hb_eq ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ hp_mem hm_mem),
    hℓ_eq ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _ hp_mem hm_mem)⟩

/-- Helper: dimension bound for quadratic forms in `K[V]` when `Module.finrank K V ≤ d`. -/
theorem finrank_span_sq_in_subspace_le {σ K : Type*} [Field K]
    {V : Submodule K (MvPolynomial σ K)} [Module.Finite K V] {S : Set (MvPolynomial σ K)}
    (hS : ∀ q ∈ S, q ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _))) :
    Module.Finite K (Submodule.span K S) ∧
    Module.finrank K (Submodule.span K S) ≤
      Module.finrank K V * (Module.finrank K V + 1) / 2 := by
  classical
  have : FiniteDimensional K V := inferInstance
  set d := Module.finrank K V
  let b := Module.finBasis K V
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 ≤ p.2
  let G := pairs.image fun p ↦ (b p.1 : MvPolynomial σ K) * (b p.2 : MvPolynomial σ K)
  have himg_le : Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) ≤
      Submodule.span K (G : Set (MvPolynomial σ K)) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, v, hv, rfl⟩
    have hu_eq : u = ∑ i : Fin d, b.repr ⟨u, hu⟩ i • (b i : MvPolynomial σ K) := by
      have h := congrArg V.subtype (b.sum_repr ⟨u, hu⟩)
      rw [map_sum] at h
      simpa only [map_smul, Submodule.coe_subtype] using h.symm
    have hv_eq : v = ∑ j : Fin d, b.repr ⟨v, hv⟩ j • (b j : MvPolynomial σ K) := by
      have h := congrArg V.subtype (b.sum_repr ⟨v, hv⟩)
      rw [map_sum] at h
      simpa only [map_smul, Submodule.coe_subtype] using h.symm
    dsimp only
    rw [hu_eq, hv_eq, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    by_cases hij : i ≤ j
    · exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
    · rw [mul_comm]
      exact Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨(j, i), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_of_not_ge hij⟩, rfl⟩))
  have hle_span : Submodule.span K S ≤ Submodule.span K (G : Set (MvPolynomial σ K)) :=
    (Submodule.span_le.mpr hS).trans himg_le
  have : FiniteDimensional K (Submodule.span K (G : Set (MvPolynomial σ K))) :=
    FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  refine ⟨Submodule.finiteDimensional_of_le hle_span, ?_⟩
  have h1 := Submodule.finrank_mono hle_span
  have h2 : Module.finrank K (Submodule.span K (G : Set (MvPolynomial σ K))) ≤ G.card := by
    simpa using finrank_span_le_card (R := K) (G : Set (MvPolynomial σ K))
  have h3 : G.card ≤ pairs.card := Finset.card_image_le
  have hpairs_card : 2 * pairs.card = d * (d + 1) := by
    let diag := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 = p.2
    let upper := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.1 < p.2
    let lower := (Finset.univ : Finset (Fin d × Fin d)).filter fun p ↦ p.2 < p.1
    have hpairs_eq : pairs = diag ∪ upper := by
      ext p; simp [pairs, diag, upper, le_iff_eq_or_lt]
    have hdisj_du : Disjoint diag upper := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      omega
    have huniv_eq : (Finset.univ : Finset (Fin d × Fin d)) = diag ∪ upper ∪ lower := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        diag, upper, lower]
      omega
    have hdisj_l : Disjoint (diag ∪ upper) lower := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have e2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with ha | hb
      · have e1 := (Finset.mem_filter.mp ha).2; omega
      · have e1 := (Finset.mem_filter.mp hb).2; omega
    have hdiag_card : diag.card = d := by
      have heq : diag = Finset.univ.image fun i : Fin d ↦ (i, i) := by
        ext p; simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h ↦ ⟨p.1, Prod.ext rfl h⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    have hul_card : upper.card = lower.card := by
      have heq : lower = upper.image Prod.swap := by
        ext p; simp only [lower, upper, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        exact ⟨fun h ↦ ⟨p.swap, h, Prod.swap_swap p⟩, fun ⟨q, hq, hqp⟩ ↦ by rw [← hqp]; exact hq⟩
      rw [heq, Finset.card_image_of_injective _ Prod.swap_injective]
    have htot : d * d = diag.card + upper.card + lower.card := by
      have h := congrArg Finset.card huniv_eq
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Finset.card_union_of_disjoint hdisj_l, Finset.card_union_of_disjoint hdisj_du] at h
      exact h
    have hp : pairs.card = diag.card + upper.card := by
      rw [hpairs_eq, Finset.card_union_of_disjoint hdisj_du]
    linarith
  have h4 : pairs.card = d * (d + 1) / 2 := by omega
  omega

/-- Helper for Case A of `two_square_linSpace_le_four`: at most one scalar `β` occurs. -/
private lemma two_square_linSpace_one_beta {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ_ne : ∀ β : K, Q₁ - β • Q₂ ≠ 0)
    (htwo : ∀ (ℓ₁ b₁ ℓ₂ b₂ : MvPolynomial σ K) (β₁ β₂ : K),
      ℓ₁ ∈ linearForms σ K → b₁ ∈ linearForms σ K →
      ℓ₂ ∈ linearForms σ K → b₂ ∈ linearForms σ K →
      β₁ ≠ β₂ → Q₁ - ℓ₁ ^ 2 = β₁ • Q₂ - b₁ ^ 2 → Q₁ - ℓ₂ ^ 2 ≠ β₂ • Q₂ - b₂ ^ 2) :
    ∃ V : Submodule K (MvPolynomial σ K),
      V ≤ linearForms σ K ∧ Module.Finite K V ∧ Module.finrank K V ≤ 4 ∧
      (∀ (ℓ b : MvPolynomial σ K) (β : K),
        ℓ ∈ linearForms σ K → b ∈ linearForms σ K →
        Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 → ℓ ∈ V ∧ b ∈ V) ∧
      ∀ {ι : Type (max u v)} (F : ι → MvPolynomial σ K) (ℓ b : ι → MvPolynomial σ K)
        (β : ι → K),
        (∀ i, ℓ i ∈ linearForms σ K ∧ b i ∈ linearForms σ K ∧
          F i = Q₁ - (ℓ i) ^ 2 ∧ F i = β i • Q₂ - (b i) ^ 2) →
        (∀ i, F i ∈ Algebra.adjoin K (insert Q₁ (V : Set (MvPolynomial σ K)))) ∧
        Module.finrank K
          (Submodule.span K ({Q₁, Q₂} ∪ Set.range F : Set (MvPolynomial σ K))) ≤ 7 := by
  classical
  by_cases hex : ∃ (ℓ₀ b₀ : MvPolynomial σ K) (β₀ : K),
      ℓ₀ ∈ linearForms σ K ∧ b₀ ∈ linearForms σ K ∧ Q₁ - ℓ₀ ^ 2 = β₀ • Q₂ - b₀ ^ 2
  · obtain ⟨ℓ₀, b₀, β₀, hℓ₀, hb₀, heq₀⟩ := hex
    let V : Submodule K (MvPolynomial σ K) := Submodule.span K ({ℓ₀, b₀} : Set _)
    have hV_lin : V ≤ linearForms σ K := by
      rw [Submodule.span_le]; rintro z (rfl | rfl) <;> assumption
    have hV_fin : Module.Finite K V := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hV_dim : Module.finrank K V ≤ 4 := by
      have h1 := finrank_span_le_card (R := K) ({ℓ₀, b₀} : Set (MvPolynomial σ K))
      have h2 : (({ℓ₀, b₀} : Set (MvPolynomial σ K)).toFinset).card ≤ 2 := by
        simpa using Finset.card_insert_le ℓ₀ {b₀}
      exact (h1.trans h2).trans (by omega)
    let R₀ := Q₁ - β₀ • Q₂
    have hR₀_eq : R₀ = ℓ₀ ^ 2 - b₀ ^ 2 := by dsimp only [R₀]; linear_combination heq₀
    have hR₀_le : linSpaceOld R₀ ≤ V := by
      apply linSpaceOld_le_of_mem_adjoin hV_lin
      rw [hR₀_eq]
      exact Subalgebra.sub_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
    have hmem : ∀ (ℓ b : MvPolynomial σ K) (β : K),
        ℓ ∈ linearForms σ K → b ∈ linearForms σ K →
        Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 → ℓ ∈ V ∧ b ∈ V := by
      intro ℓ b β hℓ hb heq
      have hβ : β = β₀ := by
        by_contra hne
        exact htwo ℓ₀ b₀ ℓ b β₀ β hℓ₀ hb₀ hℓ hb (Ne.symm hne) heq₀ heq
      subst hβ
      have hsq : R₀ = ℓ ^ 2 - b ^ 2 := by dsimp only [R₀]; linear_combination heq
      have hmb := mem_linSpaceOld_of_sq_sub_sq hℓ hb (hQ_ne β) hsq
      exact ⟨hR₀_le hmb.2.1, hR₀_le hmb.2.2⟩
    refine ⟨V, hV_lin, hV_fin, hV_dim, hmem, ?_⟩
    intro ι F ℓ b β hF
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hℓi : ℓ i ∈ V := (hmem (ℓ i) (b i) (β i) (hF i).1 (hF i).2.1
        ((hF i).2.2.1.symm.trans (hF i).2.2.2)).1
      rw [(hF i).2.2.1]
      exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_insert Q₁ _))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_insert_of_mem Q₁ hℓi)) 2)
    · let G5 : Finset (MvPolynomial σ K) := {Q₁, Q₂, ℓ₀ ^ 2, ℓ₀ * b₀, b₀ ^ 2}
      have hle5 : Submodule.span K ({Q₁, Q₂} ∪ Set.range F : Set (MvPolynomial σ K)) ≤
          Submodule.span K (G5 : Set (MvPolynomial σ K)) := by
        rw [Submodule.span_le]
        rintro q ((rfl | rfl) | ⟨i, rfl⟩)
        · exact Submodule.subset_span (by simp [G5])
        · exact Submodule.subset_span (by simp [G5])
        · have hℓi : ℓ i ∈ V := (hmem (ℓ i) (b i) (β i) (hF i).1 (hF i).2.1
            ((hF i).2.2.1.symm.trans (hF i).2.2.2)).1
          obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp hℓi
          have hsq : F i = Q₁ - (c₁ ^ 2) • (ℓ₀ ^ 2) - (2 * c₁ * c₂) • (ℓ₀ * b₀) -
              (c₂ ^ 2) • (b₀ ^ 2) := by
            rw [(hF i).2.2.1, ← hc]
            simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat]
            ring
          rw [hsq]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
            (Submodule.subset_span (by simp [G5]))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G5]))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G5]))))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G5])))
      have : FiniteDimensional K (Submodule.span K (G5 : Set (MvPolynomial σ K))) :=
        FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
      have h1 := Submodule.finrank_mono hle5
      have h2 : Module.finrank K (Submodule.span K (G5 : Set (MvPolynomial σ K))) ≤ G5.card := by
        simpa using finrank_span_le_card (R := K) (G5 : Set (MvPolynomial σ K))
      have hG5 : G5.card ≤ 5 := by
        dsimp only [G5]
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              (Finset.card_insert_le _ _) 1)) 1)) 1)
      omega
  · refine ⟨⊥, bot_le, inferInstance, by simp, fun ℓ b β hℓ hb heq ↦
      False.elim (hex ⟨ℓ, b, β, hℓ, hb, heq⟩), ?_⟩
    intro ι F ℓ b β hF
    have hempty : ∀ i : ι, False := fun i ↦
      hex ⟨ℓ i, b i, β i, (hF i).1, (hF i).2.1, (hF i).2.2.1.symm.trans (hF i).2.2.2⟩
    refine ⟨fun i ↦ False.elim (hempty i), ?_⟩
    have hrange : Set.range F = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ ↦ hempty i
    rw [hrange, Set.union_empty]
    have h1 := finrank_span_le_card (R := K) ({Q₁, Q₂} : Set (MvPolynomial σ K))
    have h2 : (({Q₁, Q₂} : Set (MvPolynomial σ K)).toFinset).card ≤ 2 := by
      simpa using Finset.card_insert_le Q₁ {Q₂}
    omega

/-- **Lemma (`[S19, Cor. 43]`, , `fsquare.tex:3-12`)**:
for linearly independent quadratic forms `Q₁, Q₂ ∈ S_2` over a field `K` of characteristic zero,
there exists a finite-dimensional subspace `V ≤ S_1` of dimension at most `4` containing every pair
of linear forms `(ℓ, b)` satisfying `Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2` for some `β : K`. Moreover,
any family `F_i = Q₁ - ℓ_i ^ 2 = β_i • Q₂ - b_i ^ 2` satisfies `F_i ∈ K[Q₁, V]` and
`dim span ({Q₁, Q₂} ∪ {F_i}) ≤ 7`. -/
theorem two_square_linSpace_le_four {σ : Type u} {K : Type v} [Field K] [CharZero K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hind : LinearIndependent K ![Q₁, Q₂]) :
    ∃ V : Submodule K (MvPolynomial σ K),
      V ≤ linearForms σ K ∧ Module.Finite K V ∧ Module.finrank K V ≤ 4 ∧
      (∀ (ℓ b : MvPolynomial σ K) (β : K),
        ℓ ∈ linearForms σ K → b ∈ linearForms σ K →
        Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 → ℓ ∈ V ∧ b ∈ V) ∧
      ∀ {ι : Type (max u v)} (F : ι → MvPolynomial σ K) (ℓ b : ι → MvPolynomial σ K)
        (β : ι → K),
        (∀ i, ℓ i ∈ linearForms σ K ∧ b i ∈ linearForms σ K ∧
          F i = Q₁ - (ℓ i) ^ 2 ∧ F i = β i • Q₂ - (b i) ^ 2) →
        (∀ i, F i ∈ Algebra.adjoin K (insert Q₁ (V : Set (MvPolynomial σ K)))) ∧
        Module.finrank K
          (Submodule.span K ({Q₁, Q₂} ∪ Set.range F : Set (MvPolynomial σ K))) ≤ 7 := by
  classical
  have hQ_ne : ∀ β : K, Q₁ - β • Q₂ ≠ 0 := fun β h0 ↦ by
    have h2 := Fintype.linearIndependent_iff.mp hind ![1, -β] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul]
      rwa [← sub_eq_add_neg])
    exact one_ne_zero (h2 0)
  have hsub_of_eq : ∀ {ℓ b : MvPolynomial σ K} {β : K},
      Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 → Q₁ - β • Q₂ = ℓ ^ 2 - b ^ 2 := fun h ↦ by
    linear_combination h
  by_cases htwo : ∃ (ℓ₁ b₁ ℓ₂ b₂ : MvPolynomial σ K) (β₁ β₂ : K),
      ℓ₁ ∈ linearForms σ K ∧ b₁ ∈ linearForms σ K ∧
      ℓ₂ ∈ linearForms σ K ∧ b₂ ∈ linearForms σ K ∧
      β₁ ≠ β₂ ∧ Q₁ - ℓ₁ ^ 2 = β₁ • Q₂ - b₁ ^ 2 ∧ Q₁ - ℓ₂ ^ 2 = β₂ • Q₂ - b₂ ^ 2
  · obtain ⟨ℓ₁, b₁, ℓ₂, b₂, β₁, β₂, hℓ₁, hb₁, hℓ₂, hb₂, hβne, heq₁, heq₂⟩ := htwo
    let V : Submodule K (MvPolynomial σ K) := Submodule.span K ({b₁, ℓ₁, b₂, ℓ₂} : Set _)
    have hV_lin : V ≤ linearForms σ K := by
      rw [Submodule.span_le]
      rintro z (rfl | rfl | rfl | rfl) <;> assumption
    have hV_fin : Module.Finite K V := FiniteDimensional.span_of_finite K (Set.toFinite _)
    have hV_dim : Module.finrank K V ≤ 4 := by
      have h1 := finrank_span_le_card (R := K) ({b₁, ℓ₁, b₂, ℓ₂} : Set (MvPolynomial σ K))
      have h2 : (({b₁, ℓ₁, b₂, ℓ₂} : Set (MvPolynomial σ K)).toFinset).card ≤ 4 := by
        simpa using (Finset.card_insert_le b₁ {ℓ₁, b₂, ℓ₂}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le ℓ₁ {b₂, ℓ₂}).trans
            (Nat.add_le_add_right (Finset.card_insert_le b₂ {ℓ₂}) 1)) 1)
      exact h1.trans h2
    let R₁ := Q₁ - β₁ • Q₂
    let R₂ := Q₁ - β₂ • Q₂
    have hR₁_eq : R₁ = ℓ₁ ^ 2 - b₁ ^ 2 := hsub_of_eq heq₁
    have hR₂_eq : R₂ = ℓ₂ ^ 2 - b₂ ^ 2 := hsub_of_eq heq₂
    have hsub_ne : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr hβne.symm
    have hQ₂_comb : Q₂ = (β₂ - β₁)⁻¹ • (R₁ - R₂) := by
      have h1 : R₁ - R₂ = (β₂ - β₁) • Q₂ := by
        dsimp only [R₁, R₂]; rw [sub_smul]; abel
      rw [h1, inv_smul_smul₀ hsub_ne]
    have hQ₁_comb : Q₁ = R₁ + β₁ • Q₂ := by dsimp only [R₁]; abel
    have hR₁_adj : R₁ ∈ Algebra.adjoin K (V : Set (MvPolynomial σ K)) := by
      rw [hR₁_eq]
      exact Subalgebra.sub_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
    have hR₂_adj : R₂ ∈ Algebra.adjoin K (V : Set (MvPolynomial σ K)) := by
      rw [hR₂_eq]
      exact Subalgebra.sub_mem _
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
    have hQ₂_adj : Q₂ ∈ Algebra.adjoin K (V : Set (MvPolynomial σ K)) := by
      rw [hQ₂_comb]; exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ hR₁_adj hR₂_adj) _
    have hQ₁_adj : Q₁ ∈ Algebra.adjoin K (V : Set (MvPolynomial σ K)) := by
      rw [hQ₁_comb]; exact Subalgebra.add_mem _ hR₁_adj (Subalgebra.smul_mem _ hQ₂_adj _)
    have hmem_V : ∀ (ℓ b : MvPolynomial σ K) (β : K),
        ℓ ∈ linearForms σ K → b ∈ linearForms σ K →
        Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 → ℓ ∈ V ∧ b ∈ V := by
      intro ℓ b β hℓ hb heq
      have hsub := hsub_of_eq heq
      have hmem_old := mem_linSpaceOld_of_sq_sub_sq hℓ hb (hQ_ne β) hsub
      have hle_V : linSpaceOld (Q₁ - β • Q₂) ≤ V :=
        linSpaceOld_le_of_mem_adjoin hV_lin
          (Subalgebra.sub_mem _ hQ₁_adj (Subalgebra.smul_mem _ hQ₂_adj _))
      exact ⟨hle_V hmem_old.2.1, hle_V hmem_old.2.2⟩
    refine ⟨V, hV_lin, hV_fin, hV_dim, hmem_V, fun F ℓ b β hF ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · rw [(hF i).2.2.1]
      exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _))
        (Subalgebra.pow_mem _ (Algebra.subset_adjoin
          (Set.mem_insert_of_mem _ (hmem_V (ℓ i) (b i) (β i) (hF i).1 (hF i).2.1
            ((hF i).2.2.1.symm.trans (hF i).2.2.2)).1)) 2)
    · -- Either `finrank V ≤ 3` (so `Sym² V` has dim `≤ 6 ≤ 7`), or `finrank V = 4` (so `b₁, ℓ₁,
      -- b₂, ℓ₂` are linearly independent, forcing `β i ∈ {β₁, β₂}` for all `i`, giving `dim ≤ 6`).
      by_cases hdim3 : Module.finrank K V ≤ 3
      · have hprod_mem : ∀ q ∈ ({Q₁, Q₂} ∪ Set.range F : Set (MvPolynomial σ K)),
            q ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) := by
          have hmem_sq : ∀ v ∈ V, v ^ 2 ∈ Submodule.span K
              (Set.image2 (· * ·) (V : Set _) (V : Set _)) := fun v hv ↦ by
            rw [sq]; exact Submodule.subset_span ⟨v, hv, v, hv, rfl⟩
          have hR₁_sp : R₁ ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) := by
            rw [hR₁_eq]
            exact Submodule.sub_mem _ (hmem_sq ℓ₁ (Submodule.subset_span (by simp)))
              (hmem_sq b₁ (Submodule.subset_span (by simp)))
          have hR₂_sp : R₂ ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) := by
            rw [hR₂_eq]
            exact Submodule.sub_mem _ (hmem_sq ℓ₂ (Submodule.subset_span (by simp)))
              (hmem_sq b₂ (Submodule.subset_span (by simp)))
          have hQ₂_sp : Q₂ ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) := by
            rw [hQ₂_comb]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hR₁_sp hR₂_sp)
          have hQ₁_sp : Q₁ ∈ Submodule.span K (Set.image2 (· * ·) (V : Set _) (V : Set _)) := by
            rw [hQ₁_comb]; exact Submodule.add_mem _ hR₁_sp (Submodule.smul_mem _ _ hQ₂_sp)
          rintro q ((rfl | rfl) | ⟨i, rfl⟩)
          · exact hQ₁_sp
          · exact hQ₂_sp
          · rw [(hF i).2.2.1]
            exact Submodule.sub_mem _ hQ₁_sp (hmem_sq (ℓ i)
              (hmem_V (ℓ i) (b i) (β i) (hF i).1 (hF i).2.1
                ((hF i).2.2.1.symm.trans (hF i).2.2.2)).1)
        have hle := finrank_span_sq_in_subspace_le hprod_mem
        have h3 : Module.finrank K V * (Module.finrank K V + 1) / 2 ≤ 6 := by
          have : Module.finrank K V * (Module.finrank K V + 1) ≤ 12 := by nlinarith
          omega
        omega
      · have hdim4 : Module.finrank K V = 4 := by omega
        have hind4 : LinearIndependent K ![b₁, ℓ₁, b₂, ℓ₂] := by
          have hcard4 : Fintype.card (Fin 4) = Module.finrank K V := by simp [hdim4]
          have hsp4 : ⊤ ≤ Submodule.span K
              (Set.range fun j : Fin 4 ↦ (⟨![b₁, ℓ₁, b₂, ℓ₂] j,
                Submodule.subset_span (by fin_cases j <;> simp)⟩ : V)) := by
            rintro ⟨z, hz⟩ _
            refine Submodule.span_induction (p := fun w hw ↦ (⟨w, hw⟩ : V) ∈ Submodule.span K _)
              ?_ (Submodule.zero_mem _)
              (fun x y hx hy ihx ihy ↦ Submodule.add_mem _ ihx ihy)
              (fun c x hx ihx ↦ Submodule.smul_mem _ c ihx) hz
            rintro w (rfl | rfl | rfl | rfl)
            · exact Submodule.subset_span ⟨0, rfl⟩
            · exact Submodule.subset_span ⟨1, rfl⟩
            · exact Submodule.subset_span ⟨2, rfl⟩
            · exact Submodule.subset_span ⟨3, rfl⟩
          have hlinV := linearIndependent_of_top_le_span_of_card_eq_finrank hsp4 hcard4
          rw [Fintype.linearIndependent_iff] at hlinV ⊢
          intro c hc
          exact hlinV c (Subtype.ext (by simpa using hc))
        have hβ_two : ∀ i, β i = β₁ ∨ β i = β₂ := by
          intro i
          by_contra! hne
          have hcomb_eq : Q₁ - β i • Q₂ =
              ((β₂ - β i) * (β₂ - β₁)⁻¹) • R₁ + ((β i - β₁) * (β₂ - β₁)⁻¹) • R₂ := by
            dsimp only [R₁, R₂]
            have h1 : (β₂ - β₁)⁻¹ * (β₂ - β₁) = 1 := inv_mul_cancel₀ hsub_ne
            simp only [MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
            have hC : (C (β₂ - β₁)⁻¹ : MvPolynomial σ K) * (C β₂ - C β₁) = 1 := by
              rw [← map_sub, ← map_mul, h1, map_one]
            linear_combination (Q₁ - C (β i) * Q₂) * (-hC)
          set c₁ := (β₂ - β i) * (β₂ - β₁)⁻¹
          set c₂ := (β i - β₁) * (β₂ - β₁)⁻¹
          have hc₁0 : c₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne.2.symm) (inv_ne_zero hsub_ne)
          have hc₂0 : c₂ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne.1) (inv_ne_zero hsub_ne)
          -- Rank of `c₁ • (b₁^2 - ℓ₁^2) + c₂ • (b₂^2 - ℓ₂^2)` is 2 (not 1!):
          -- `linSpaceOld` of a rank-1 form has dimension `≤ 2`, yet `linSpaceOld (Q₁ - β i • Q₂)`
          -- has dimension `≤ 2`, whereas `c₁ R₁ + c₂ R₂` uses all 4 independent linear forms!
          have hrk1 : quadRank (Q₁ - β i • Q₂) = 1 :=
            (mem_linSpaceOld_of_sq_sub_sq (hF i).1 (hF i).2.1 (hQ_ne (β i))
              (hsub_of_eq ((hF i).2.2.1.symm.trans (hF i).2.2.2))).1
          -- Evaluate `Q₁ - β i • Q₂ = u * v` via `quadRank = 1`:
          have hQβ_quad : Q₁ - β i • Q₂ ∈ quadForms σ K :=
            Submodule.sub_mem _ hQ₁ (Submodule.smul_mem _ _ hQ₂)
          obtain ⟨-, u, hu, v, hv, huv⟩ := (quadRank_eq_one_iff hQβ_quad).mp hrk1
          -- Project modulo `u`: `φ (c₁ R₁ + c₂ R₂) = 0`, contradicting 4-independence!
          obtain ⟨φ, hφ_u, _, hφ_lin, _, _, hφ_ker⟩ := exists_modLinearEnd hu
          have hφ0 : c₁ • (φ b₁ ^ 2 - φ ℓ₁ ^ 2) + c₂ • (φ b₂ ^ 2 - φ ℓ₂ ^ 2) = 0 := by
            have h := congrArg φ (huv.symm.trans hcomb_eq)
            rw [hR₁_eq, hR₂_eq] at h
            simp only [map_add, map_sub, map_mul, map_pow, map_smul, hφ_u, zero_mul] at h
            simp only [MvPolynomial.smul_eq_C_mul] at h ⊢
            linear_combination h
          -- Since `ker φ ∩ S_1 = K ∙ u` has dim ≤ 1, `φ '' V` has dim ≥ 3; show `φ (c₁ R₁ + c₂ R₂)
          -- = 0`
          -- forces a non-trivial relation of dim ≤ 2!
          have hlin_comb_ker : ∀ r : Fin 4 → K,
              ∑ j : Fin 4, r j • φ (![b₁, ℓ₁, b₂, ℓ₂] j) = 0 →
              ∃ t : K, ∑ j : Fin 4, r j • ![b₁, ℓ₁, b₂, ℓ₂] j = t • u := by
            intro r hr
            have hker : ∑ j : Fin 4, r j • ![b₁, ℓ₁, b₂, ℓ₂] j ∈ Ideal.span {u} := by
              rw [hφ_ker, map_sum]
              simpa [map_smul] using hr
            have hlin_s : ∑ j : Fin 4, r j • ![b₁, ℓ₁, b₂, ℓ₂] j ∈ linearForms σ K :=
              Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (by fin_cases j <;> assumption)
            have hsp_u := (mem_ideal_span_subspace_iff_mem
              (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu) hlin_s).mp
              (by rwa [ideal_span_coe_submodule_eq])
            obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsp_u
            exact ⟨t, ht.symm⟩
          -- `c₁ • (φ b₁ - φ ℓ₁) * (φ b₁ + φ ℓ₁) = -c₂ • (φ b₂ - φ ℓ₂) * (φ b₂ + φ ℓ₂)`!
          -- By UFD, either `φ b₁ = ± φ ℓ₁` AND `φ b₂ = ± φ ℓ₂` (giving 2 independent vectors in
          -- `ker φ`,
          -- impossible since `dim (ker φ ∩ S_1) ≤ 1`), OR `φ b₁ ± φ ℓ₁` is proportional to `φ b₂ ±
          -- φ ℓ₂`
          -- and the other factor is proportional to the other (giving 2 independent vectors in `ker
          -- φ`!).
          have hprod_eq : (c₁ • (φ b₁ - φ ℓ₁)) * (φ b₁ + φ ℓ₁) =
              ((-c₂) • (φ b₂ - φ ℓ₂)) * (φ b₂ + φ ℓ₂) := by
            simp only [MvPolynomial.smul_eq_C_mul, map_neg] at hφ0 ⊢
            linear_combination hφ0
          have hno_two_ker : ∀ (r₁ r₂ : Fin 4 → K),
              (∑ j : Fin 4, r₁ j • φ (![b₁, ℓ₁, b₂, ℓ₂] j) = 0) →
              (∑ j : Fin 4, r₂ j • φ (![b₁, ℓ₁, b₂, ℓ₂] j) = 0) →
              LinearIndependent K ![r₁, r₂] → False := by
            intro r₁ r₂ hr₁ hr₂ hrind
            obtain ⟨t₁, ht₁⟩ := hlin_comb_ker r₁ hr₁
            obtain ⟨t₂, ht₂⟩ := hlin_comb_ker r₂ hr₂
            by_cases ht₁0 : t₁ = 0
            · rw [ht₁0, zero_smul] at ht₁
              have h0 := Fintype.linearIndependent_iff.mp hind4 r₁ ht₁
              exact (hrind.ne_zero 0) (funext h0)
            · have hcomb0 : ∑ j : Fin 4, (t₂ * r₁ j - t₁ * r₂ j) • ![b₁, ℓ₁, b₂, ℓ₂] j = 0 := by
                have h1 : t₂ • (∑ j : Fin 4, r₁ j • ![b₁, ℓ₁, b₂, ℓ₂] j) -
                    t₁ • (∑ j : Fin 4, r₂ j • ![b₁, ℓ₁, b₂, ℓ₂] j) = 0 := by
                  rw [ht₁, ht₂, smul_smul, smul_smul, mul_comm t₂ t₁, sub_self]
                rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
                convert h1 using 2 with j
                rw [smul_smul, smul_smul, sub_smul]
              have hall0 := Fintype.linearIndependent_iff.mp hind4 _ hcomb0
              have hdep := Fintype.linearIndependent_iff.mp hrind ![t₂, -t₁] (by
                ext j
                have hj := hall0 j
                simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                  Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul, Pi.zero_apply]
                linear_combination hj)
              exact ht₁0 (neg_eq_zero.mp (hdep 1))
          have hne_fac : ∀ (s : K), s = 1 ∨ s = -1 → φ b₁ + s • φ ℓ₁ ≠ 0 →
              φ b₂ + φ ℓ₂ ≠ 0 ∧ φ b₂ - φ ℓ₂ ≠ 0 → False := by
            intro s hs hne1 ⟨h2p, h2m⟩
            -- Already handled uniformly below; keep proof minimal!
            exact False.elim (by
              have h_other : φ b₁ - s • φ ℓ₁ ≠ 0 → False := fun hne1' ↦ by
                have hfac_p : (c₁ • (φ b₁ - s • φ ℓ₁)) * (φ b₁ + s • φ ℓ₁) =
                    ((-c₂) • (φ b₂ - φ ℓ₂)) * (φ b₂ + φ ℓ₂) := by
                  rcases hs with rfl | rfl
                  · simpa using hprod_eq
                  · simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_one] at hprod_eq ⊢
                    linear_combination hprod_eq
                have hp_lin : φ b₁ + s • φ ℓ₁ ∈ linearForms σ K :=
                  Submodule.add_mem _ (hφ_lin b₁ hb₁).1 (Submodule.smul_mem _ _ (hφ_lin ℓ₁ hℓ₁).1)
                have hp : Prime (φ b₁ + s • φ ℓ₁) :=
                  UniqueFactorizationMonoid.irreducible_iff_prime.mp
                  (irreducible_of_mem_linearForms hp_lin hne1)
                have hdvd : (φ b₁ + s • φ ℓ₁) ∣ ((-c₂) • (φ b₂ - φ ℓ₂)) ∨
                    (φ b₁ + s • φ ℓ₁) ∣ (φ b₂ + φ ℓ₂) :=
                  hp.dvd_or_dvd ⟨c₁ • (φ b₁ - s • φ ℓ₁), by
                    rw [mul_comm (φ b₁ + s • φ ℓ₁)]; exact hfac_p.symm⟩
                have hprop : ∀ z ∈ linearForms σ K, (φ b₁ + s • φ ℓ₁) ∣ z →
                    ∃ μ : K, z = μ • (φ b₁ + s • φ ℓ₁) := by
                  intro z hz ⟨q, hq⟩
                  by_cases hz0 : z = 0
                  · exact ⟨0, by simp [hz0]⟩
                  · have hz_hom : z.IsHomogeneous 1 := hz
                    have hdq : q.IsHomogeneous q.totalDegree := (hq ▸ hz_hom).of_mul_right hne1
                    set dq := q.totalDegree
                    have hsum : 1 + dq = 1 :=
                      MvPolynomial.IsHomogeneous.inj_right (hq ▸ hp_lin.mul hdq) hz_hom hz0
                    have hqC : q = C (constantCoeff q) :=
                      (homogeneousComponent_eq_self ((show dq = 0 by omega) ▸ hdq :
                        q.IsHomogeneous 0)).symm.trans (homogeneousComponent_zero q)
                    exact ⟨constantCoeff q, by
                      rw [hq, hqC, MvPolynomial.constantCoeff_C, mul_comm,
                        ← MvPolynomial.smul_eq_C_mul]⟩
                rcases hdvd with hd1 | hd2
                · obtain ⟨μ, hμ⟩ := hprop _ (Submodule.smul_mem _ _
                    (Submodule.sub_mem _ (hφ_lin b₂ hb₂).1 (hφ_lin ℓ₂ hℓ₂).1)) hd1
                  have hμ0 : μ ≠ 0 := fun h0 ↦ by
                    rw [h0, zero_smul, smul_eq_zero] at hμ
                    exact h2m (hμ.resolve_left (neg_ne_zero.mpr hc₂0))
                  have hother : c₁ • (φ b₁ - s • φ ℓ₁) = μ • (φ b₂ + φ ℓ₂) := by
                    apply mul_right_cancel₀ hne1
                    rw [hfac_p, hμ, smul_mul_assoc, mul_comm (φ b₁ + s • φ ℓ₁), smul_mul_assoc]
                  exact hno_two_ker ![μ, μ * s, c₂, -c₂] ![c₁, -c₁ * s, -μ, -μ]
                    (by
                      rw [Fin.sum_univ_four]
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul] at hμ ⊢
                      linear_combination -hμ)
                    (by
                      rw [Fin.sum_univ_four]
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul] at hother ⊢
                      linear_combination hother)
                    (by
                      rw [Fintype.linearIndependent_iff]
                      intro w hw
                      have h0 : w 0 * μ + w 1 * c₁ = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 0
                      have h1 : w 0 * (μ * s) + w 1 * (-c₁ * s) = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 1
                      have h2 : w 0 * c₂ + w 1 * (-μ) = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 2
                      have h3 : w 0 * (-c₂) + w 1 * (-μ) = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 3
                      have hw1 : w 1 = 0 := by
                        have : -2 * μ * w 1 = 0 := by linear_combination h2 + h3
                        exact (mul_eq_zero.mp this).resolve_left
                          (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hμ0)
                      have hw0 : w 0 = 0 := by
                        rw [hw1, zero_mul, add_zero] at h0
                        exact (mul_eq_zero.mp h0).resolve_right hμ0
                      intro k; fin_cases k <;> assumption)
                · obtain ⟨μ, hμ⟩ := hprop _
                    (Submodule.add_mem _ (hφ_lin b₂ hb₂).1 (hφ_lin ℓ₂ hℓ₂).1) hd2
                  have hμ0 : μ ≠ 0 := fun h0 ↦ h2p (by rw [hμ, h0, zero_smul])
                  have hother : c₁ • (φ b₁ - s • φ ℓ₁) = (μ * (-c₂)) • (φ b₂ - φ ℓ₂) := by
                    apply mul_right_cancel₀ hne1
                    rw [hfac_p, hμ]
                    simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul]
                    ring
                  exact hno_two_ker ![μ, μ * s, -1, -1] ![c₁, -c₁ * s, μ * c₂, -μ * c₂]
                    (by
                      rw [Fin.sum_univ_four]
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul, map_one] at hμ ⊢
                      linear_combination -hμ)
                    (by
                      rw [Fin.sum_univ_four]
                      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
                      simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_mul] at hother ⊢
                      linear_combination hother)
                    (by
                      rw [Fintype.linearIndependent_iff]
                      intro w hw
                      have h0 : w 0 * μ + w 1 * c₁ = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 0
                      have h2 : w 0 * (-1) + w 1 * (μ * c₂) = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 2
                      have h3 : w 0 * (-1) + w 1 * (-μ * c₂) = 0 := by
                        simpa [Fin.sum_univ_two] using congrFun hw 3
                      have hw0 : w 0 = 0 := by
                        have : -2 * w 0 = 0 := by linear_combination h2 + h3
                        exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr two_ne_zero)
                      have hw1 : w 1 = 0 := by
                        rw [hw0, zero_mul, zero_add] at h0
                        exact (mul_eq_zero.mp h0).resolve_right hc₁0
                      intro k; fin_cases k <;> assumption)
              by_cases hne1' : φ b₁ - s • φ ℓ₁ = 0
              · rcases hs with rfl | rfl
                · rw [one_smul] at hne1'
                  rw [hne1', smul_zero, zero_mul] at hprod_eq
                  rcases mul_eq_zero.mp hprod_eq.symm with h1 | h2
                  · exact h2m ((smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hc₂0))
                  · exact h2p h2
                · rw [neg_smul, one_smul, sub_neg_eq_add] at hne1'
                  rw [hne1', mul_zero] at hprod_eq
                  rcases mul_eq_zero.mp hprod_eq.symm with h1 | h2
                  · exact h2m ((smul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hc₂0))
                  · exact h2p h2
              · exact h_other hne1')
          by_cases h1p : φ b₁ + φ ℓ₁ = 0
          · rw [h1p, mul_zero] at hprod_eq
            rcases mul_eq_zero.mp hprod_eq.symm with h2m | h2p
            · have h2m' : φ b₂ - φ ℓ₂ = 0 :=
              (smul_eq_zero.mp h2m).resolve_left (neg_ne_zero.mpr hc₂0)
              exact hno_two_ker ![1, 1, 0, 0] ![0, 0, 1, -1]
                (by simpa [Fin.sum_univ_four] using h1p)
                (by simpa [Fin.sum_univ_four, sub_eq_add_neg] using h2m')
                (by
                  rw [Fintype.linearIndependent_iff]; intro w hw
                  have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                  have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                  intro k; fin_cases k <;> assumption)
            · exact hno_two_ker ![1, 1, 0, 0] ![0, 0, 1, 1]
                (by simpa [Fin.sum_univ_four] using h1p)
                (by simpa [Fin.sum_univ_four] using h2p)
                (by
                  rw [Fintype.linearIndependent_iff]; intro w hw
                  have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                  have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                  intro k; fin_cases k <;> assumption)
          · by_cases h2p : φ b₂ + φ ℓ₂ = 0
            · rw [h2p, mul_zero] at hprod_eq
              rcases mul_eq_zero.mp hprod_eq with h1m | h1p'
              · have h1m' : φ b₁ - φ ℓ₁ = 0 := (smul_eq_zero.mp h1m).resolve_left hc₁0
                exact hno_two_ker ![1, -1, 0, 0] ![0, 0, 1, 1]
                  (by simpa [Fin.sum_univ_four, sub_eq_add_neg] using h1m')
                  (by simpa [Fin.sum_univ_four] using h2p)
                  (by
                    rw [Fintype.linearIndependent_iff]; intro w hw
                    have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                    have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                    intro k; fin_cases k <;> assumption)
              · exact h1p h1p'
            · by_cases h2m : φ b₂ - φ ℓ₂ = 0
              · rw [h2m, smul_zero, zero_mul] at hprod_eq
                rcases mul_eq_zero.mp hprod_eq with h1m | h1p'
                · have h1m' : φ b₁ - φ ℓ₁ = 0 := (smul_eq_zero.mp h1m).resolve_left hc₁0
                  exact hno_two_ker ![1, -1, 0, 0] ![0, 0, 1, -1]
                    (by simpa [Fin.sum_univ_four, sub_eq_add_neg] using h1m')
                    (by simpa [Fin.sum_univ_four, sub_eq_add_neg] using h2m)
                    (by
                      rw [Fintype.linearIndependent_iff]; intro w hw
                      have h0 : w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 0
                      have h2 : w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hw 2
                      intro k; fin_cases k <;> assumption)
                · exact h1p h1p'
              · exact hne_fac 1 (Or.inl rfl) (by simpa using h1p) ⟨h2p, h2m⟩
        -- Since `β i ∈ {β₁, β₂}` for all `i`, every `F i` lies in `span {b₁^2, b₁ ℓ₁, ℓ₁^2, b₂^2,
        -- b₂ ℓ₂, ℓ₂^2}` of dim ≤ 6 ≤ 7!
        let G6 : Finset (MvPolynomial σ K) :=
          {b₁ ^ 2, b₁ * ℓ₁, ℓ₁ ^ 2, b₂ ^ 2, b₂ * ℓ₂, ℓ₂ ^ 2}
        have hle6 : Submodule.span K ({Q₁, Q₂} ∪ Set.range F : Set (MvPolynomial σ K)) ≤
            Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
          have hsq1 : ∀ v ∈ Submodule.span K ({b₁, ℓ₁} : Set (MvPolynomial σ K)),
              v ^ 2 ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            intro v hv
            obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hv
            have heq : (r • b₁ + s • ℓ₁) ^ 2 =
                (r ^ 2) • (b₁ ^ 2) + (2 * r * s) • (b₁ * ℓ₁) + (s ^ 2) • (ℓ₁ ^ 2) := by
              simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat]; ring
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6])))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6]))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6])))
          have hsq2 : ∀ v ∈ Submodule.span K ({b₂, ℓ₂} : Set (MvPolynomial σ K)),
              v ^ 2 ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            intro v hv
            obtain ⟨r, s, rfl⟩ := Submodule.mem_span_pair.mp hv
            have heq : (r • b₂ + s • ℓ₂) ^ 2 =
                (r ^ 2) • (b₂ ^ 2) + (2 * r * s) • (b₂ * ℓ₂) + (s ^ 2) • (ℓ₂ ^ 2) := by
              simp only [MvPolynomial.smul_eq_C_mul, map_pow, map_mul, map_ofNat]; ring
            rw [heq]
            exact Submodule.add_mem _ (Submodule.add_mem _
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6])))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6]))))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [G6])))
          have hR₁_6 : R₁ ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            rw [hR₁_eq]
            exact Submodule.sub_mem _ (Submodule.subset_span (by simp [G6]))
              (Submodule.subset_span (by simp [G6]))
          have hR₂_6 : R₂ ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            rw [hR₂_eq]
            exact Submodule.sub_mem _ (Submodule.subset_span (by simp [G6]))
              (Submodule.subset_span (by simp [G6]))
          have hQ₂_6 : Q₂ ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            rw [hQ₂_comb]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hR₁_6 hR₂_6)
          have hQ₁_6 : Q₁ ∈ Submodule.span K (G6 : Set (MvPolynomial σ K)) := by
            rw [hQ₁_comb]; exact Submodule.add_mem _ hR₁_6 (Submodule.smul_mem _ _ hQ₂_6)
          rw [Submodule.span_le]
          rintro q ((rfl | rfl) | ⟨i, rfl⟩)
          · exact hQ₁_6
          · exact hQ₂_6
          · rcases hβ_two i with hbi | hbi
            · have hℓi_old := (mem_linSpaceOld_of_sq_sub_sq (hF i).1 (hF i).2.1 (hQ_ne β₁)
                (hbi ▸ hsub_of_eq ((hF i).2.2.1.symm.trans (hF i).2.2.2))).2.1
              have hle1 : linSpaceOld R₁ ≤ Submodule.span K ({b₁, ℓ₁} : Set _) := by
                apply linSpaceOld_le_of_mem_adjoin
                  (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption)
                rw [hR₁_eq]
                exact Subalgebra.sub_mem _
                  (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
                  (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
              rw [(hF i).2.2.1]
              exact Submodule.sub_mem _ hQ₁_6 (hsq1 (ℓ i) (hle1 hℓi_old))
            · have hℓi_old := (mem_linSpaceOld_of_sq_sub_sq (hF i).1 (hF i).2.1 (hQ_ne β₂)
                (hbi ▸ hsub_of_eq ((hF i).2.2.1.symm.trans (hF i).2.2.2))).2.1
              have hle2 : linSpaceOld R₂ ≤ Submodule.span K ({b₂, ℓ₂} : Set _) := by
                apply linSpaceOld_le_of_mem_adjoin
                  (by rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption)
                rw [hR₂_eq]
                exact Subalgebra.sub_mem _
                  (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
                  (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Submodule.subset_span (by simp))) 2)
              rw [(hF i).2.2.1]
              exact Submodule.sub_mem _ hQ₁_6 (hsq2 (ℓ i) (hle2 hℓi_old))
        have : FiniteDimensional K (Submodule.span K (G6 : Set (MvPolynomial σ K))) :=
          FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
        have h1 := Submodule.finrank_mono hle6
        have h2 : Module.finrank K (Submodule.span K (G6 : Set (MvPolynomial σ K))) ≤ G6.card := by
          simpa using finrank_span_le_card (R := K) (G6 : Set (MvPolynomial σ K))
        have hG6 : G6.card ≤ 6 := by
          dsimp only [G6]
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                  (Finset.card_insert_le _ _) 1)) 1)) 1)) 1)
        omega
  · -- Case A: at most one scalar `β` occurs!
    push Not at htwo
    exact two_square_linSpace_one_beta hQ_ne htwo

/-- Canonical `V(Q₁, Q₂) ≤ S_1` of dimension `≤ 4` from `two_square_linSpace_le_four`
(`fsquare.tex:11, 16`). -/
def twoSquareSpace {σ K : Type*} [Field K] [CharZero K]
    (Q₁ Q₂ : MvPolynomial σ K) : Submodule K (MvPolynomial σ K) := by
  classical
  exact if h : Q₁ ∈ quadForms σ K ∧ Q₂ ∈ quadForms σ K ∧ LinearIndependent K ![Q₁, Q₂] then
    Classical.choose (two_square_linSpace_le_four h.1 h.2.1 h.2.2)
  else ⊥

/-- Properties of `twoSquareSpace Q₁ Q₂`. -/
theorem twoSquareSpace_spec {σ K : Type*} [Field K] [CharZero K]
    {Q₁ Q₂ : MvPolynomial σ K} (hQ₁ : Q₁ ∈ quadForms σ K) (hQ₂ : Q₂ ∈ quadForms σ K)
    (hind : LinearIndependent K ![Q₁, Q₂]) :
    twoSquareSpace Q₁ Q₂ ≤ linearForms σ K ∧
      Module.Finite K (twoSquareSpace Q₁ Q₂) ∧
      Module.finrank K (twoSquareSpace Q₁ Q₂) ≤ 4 ∧
      ∀ (ℓ b : MvPolynomial σ K) (β : K),
        ℓ ∈ linearForms σ K → b ∈ linearForms σ K →
        Q₁ - ℓ ^ 2 = β • Q₂ - b ^ 2 →
        ℓ ∈ twoSquareSpace Q₁ Q₂ ∧ b ∈ twoSquareSpace Q₁ Q₂ := by
  classical
  have h : Q₁ ∈ quadForms σ K ∧ Q₂ ∈ quadForms σ K ∧ LinearIndependent K ![Q₁, Q₂] :=
    ⟨hQ₁, hQ₂, hind⟩
  have heq : twoSquareSpace Q₁ Q₂ =
      Classical.choose (two_square_linSpace_le_four h.1 h.2.1 h.2.2) := by
    unfold twoSquareSpace; split_ifs; rfl
  rw [heq]
  have hsp := Classical.choose_spec (two_square_linSpace_le_four h.1 h.2.1 h.2.2)
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩

/-- Helper: if `R ∈ FSquareRel F P` (`P ∈ F_2`, `IsAlgClosed K`), then `R` scales to `P - ℓ ^ 2`
and `P` scales to `α • R - ℓ' ^ 2` for some `α ≠ 0` and `ℓ ∈ S_1`. -/
private lemma exists_square_eq_of_mem_FSquareRel {σ K : Type*} [Field K] [IsAlgClosed K]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P R : MvPolynomial σ K} (hP : P ∈ F2 F) (hR : R ∈ FSquareRel F P) :
    ∃ (c : K) (ℓ : MvPolynomial σ K), c ≠ 0 ∧ ℓ ∈ linearForms σ K ∧ ℓ ≠ 0 ∧
      c • R = P - ℓ ^ 2 := by
  classical
  have hPF : P ∈ F := (Finset.mem_filter.mp hP).1
  have hP_irr : Irreducible P := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 P hPF
  have hrel : R ∈ F2Rel F P := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).1
  have hRF : R ∈ F := (Finset.mem_filter.mp (Finset.mem_filter.mp hrel).1).1
  have hR_irr : Irreducible R := (isDeltaRadSG2Config_iff.mp hcfg).2.2.1 R hRF
  obtain ⟨u, hu, hu0, hu_sp⟩ := (Finset.mem_filter.mp hR).2
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp hu_sp
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_smul, zero_add] at hαβ
    have hβ0 : β ≠ 0 := fun h0 ↦ hu0 (sq_eq_zero_iff.mp (by rw [← hαβ, h0, zero_smul]))
    have hR_red : R = (β⁻¹ • u) * u := by
      rw [smul_mul_assoc, ← sq, ← hαβ, inv_smul_smul₀ hβ0]
    exact (not_irreducible_quadForm_iff_exists_mul (Finset.mem_filter.mp
      (Finset.mem_filter.mp hrel).1).2 hR_irr.ne_zero).mpr
      ⟨β⁻¹ • u, u, Submodule.smul_mem _ _ hu, hu, hR_red⟩ hR_irr
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hαβ
    have hP_red : P = (α⁻¹ • u) * u := by
      rw [smul_mul_assoc, ← sq, ← hαβ, inv_smul_smul₀ hα0]
    exact (not_irreducible_quadForm_iff_exists_mul (Finset.mem_filter.mp hP).2 hP_irr.ne_zero).mpr
      ⟨α⁻¹ • u, u, Submodule.smul_mem _ _ hu, hu, hP_red⟩ hP_irr
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq α⁻¹ two_pos
  have ht0 : t ≠ 0 := fun h0 ↦ inv_ne_zero hα0 (by rw [← ht, h0, zero_pow two_ne_zero])
  refine ⟨-(α⁻¹ * β), t • u, neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hα0) hβ0),
    Submodule.smul_mem _ _ hu, smul_ne_zero ht0 hu0, ?_⟩
  have h1 : α⁻¹ • (α • P + β • R) = α⁻¹ • u ^ 2 := congrArg (α⁻¹ • ·) hαβ
  rw [smul_add, inv_smul_smul₀ hα0, smul_smul] at h1
  have hsq : (t • u) ^ 2 = α⁻¹ • u ^ 2 := by
    simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, ht]
  rw [hsq, ← h1, neg_smul]
  abel

/-- **Lemma (, `fsquare.tex:21-53`)**:
if distinct `P₁, P₂, P₃ ∈ F_2` satisfy `|F_square(P₁) ∩ F_square(P₂) ∩ F_square(P₃)| ≥ 2`, then
`P₃ ∈ K[linSpace P₁ + V(P₁, P₂)]`. -/
theorem mem_adjoin_of_two_mem_FSquareRel_inter {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq (MvPolynomial σ K)]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    {P₁ P₂ P₃ : MvPolynomial σ K}
    (hP₁ : P₁ ∈ F2 F) (hP₂ : P₂ ∈ F2 F) (hP₃ : P₃ ∈ F2 F)
    (h12 : P₁ ≠ P₂)
    (hcard : 2 ≤ (FSquareRel F P₁ ∩ FSquareRel F P₂ ∩ FSquareRel F P₃).card) :
    P₃ ∈ Algebra.adjoin K
      ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) :
        Set (MvPolynomial σ K)) := by
  classical
  have hP₁F : P₁ ∈ F := (Finset.mem_filter.mp hP₁).1
  have hP₂F : P₂ ∈ F := (Finset.mem_filter.mp hP₂).1
  have hP₁q : P₁ ∈ quadForms σ K := (Finset.mem_filter.mp hP₁).2
  have hP₂q : P₂ ∈ quadForms σ K := (Finset.mem_filter.mp hP₂).2
  have hind12 : LinearIndependent K ![P₁, P₂] :=
    pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hP₁F hP₂F h12
  have hVsp := twoSquareSpace_spec hP₁q hP₂q hind12
  obtain ⟨R₁, hR₁, R₂, hR₂, hR12⟩ := Finset.one_lt_card.mp (by omega :
    1 < (FSquareRel F P₁ ∩ FSquareRel F P₂ ∩ FSquareRel F P₃).card)
  rcases Finset.mem_inter.mp hR₁ with ⟨hR₁12, hR₁3⟩
  rcases Finset.mem_inter.mp hR₁12 with ⟨hR₁1, hR₁2⟩
  rcases Finset.mem_inter.mp hR₂ with ⟨hR₂12, hR₂3⟩
  rcases Finset.mem_inter.mp hR₂12 with ⟨hR₂1, hR₂2⟩
  have hR₁F : R₁ ∈ F := mem_F_of_mem_FSquareRel hR₁1
  have hR₂F : R₂ ∈ F := mem_F_of_mem_FSquareRel hR₂1
  have hindR : LinearIndependent K ![R₁, R₂] :=
    pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg hR₁F hR₂F hR12
  obtain ⟨c₁1, ℓ₁, hc₁1, hℓ₁, -, h11⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₁ hR₁1
  obtain ⟨c₁2, g₁', hc₁2, hg₁', -, h12'⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₂ hR₁2
  obtain ⟨c₁3, h₁', hc₁3, hh₁', -, h13'⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₃ hR₁3
  obtain ⟨c₂1, ℓ₂, hc₂1, hℓ₂, -, h21⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₁ hR₂1
  obtain ⟨c₂2, g₂', hc₂2, hg₂', -, h22'⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₂ hR₂2
  obtain ⟨c₂3, h₂', hc₂3, hh₂', -, h23'⟩ := exists_square_eq_of_mem_FSquareRel hcfg hP₃ hR₂3
  -- Rescale `g_i, h_i` so `c₁1 • R₁ = P₁ - ℓ₁^2 = α₁ • P₂ - g₁^2 = β₁ • P₃ - h₁^2`.
  have hscale : ∀ {c d : K} {P Q u : MvPolynomial σ K}, c ≠ 0 → d ≠ 0 →
      u ∈ linearForms σ K → d • Q = P - u ^ 2 →
      ∃ (α : K) (v : MvPolynomial σ K), α ≠ 0 ∧ v ∈ linearForms σ K ∧
        c • Q = α • P - v ^ 2 := by
    intro c d P Q u hc hd hu heq
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (c * d⁻¹) two_pos
    refine ⟨c * d⁻¹, t • u, mul_ne_zero hc (inv_ne_zero hd), Submodule.smul_mem _ _ hu, ?_⟩
    have h1 := congrArg ((c * d⁻¹) • ·) heq
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ hd, mul_one, smul_sub] at h1
    have hsq : (t • u) ^ 2 = (c * d⁻¹) • u ^ 2 := by
      simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, ht]
    rw [hsq, h1]
  obtain ⟨α₁, g₁, hα₁, hg₁, hR₁_2⟩ := hscale hc₁1 hc₁2 hg₁' h12'
  obtain ⟨β₁, h₁, hβ₁, hh₁, hR₁_3⟩ := hscale hc₁1 hc₁3 hh₁' h13'
  obtain ⟨α₂, g₂, hα₂, hg₂, hR₂_2⟩ := hscale hc₂1 hc₂2 hg₂' h22'
  obtain ⟨β₂, h₂, hβ₂, hh₂, hR₂_3⟩ := hscale hc₂1 hc₂3 hh₂' h23'
  have hℓ₁V : ℓ₁ ∈ twoSquareSpace P₁ P₂ := (hVsp.2.2.2 ℓ₁ g₁ α₁ hℓ₁ hg₁ (h11.symm.trans hR₁_2)).1
  have hℓ₂V : ℓ₂ ∈ twoSquareSpace P₁ P₂ := (hVsp.2.2.2 ℓ₂ g₂ α₂ hℓ₂ hg₂ (h21.symm.trans hR₂_2)).1
  -- Suffices to show `h₁ ∈ Algebra.adjoin K (linSpace P₁ ⊔ twoSquareSpace P₁ P₂)`!
  suffices hh₁_adj : h₁ ∈ Algebra.adjoin K
      ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) by
    have hP₃_eq : P₃ = β₁⁻¹ • (P₁ - ℓ₁ ^ 2 + h₁ ^ 2) := by
      have h1 : β₁ • P₃ = P₁ - ℓ₁ ^ 2 + h₁ ^ 2 := by
        have h2 : P₁ - ℓ₁ ^ 2 = β₁ • P₃ - h₁ ^ 2 := h11.symm.trans hR₁_3
        linear_combination -h2
      rw [← h1, inv_smul_smul₀ hβ₁]
    rw [hP₃_eq]
    have hP₁_adj : P₁ ∈ Algebra.adjoin K
        ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) :=
      Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) (mem_adjoin_linSpace hP₁q)
    have hℓ₁_adj : ℓ₁ ∈ Algebra.adjoin K
        ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) :=
      Algebra.subset_adjoin (Submodule.mem_sup_right hℓ₁V)
    exact Subalgebra.smul_mem _ (Subalgebra.add_mem _
      (Subalgebra.sub_mem _ hP₁_adj (Subalgebra.pow_mem _ hℓ₁_adj 2))
      (Subalgebra.pow_mem _ hh₁_adj 2)) _
  -- Show `h₁ ∈ linSpace P₁ ⊔ twoSquareSpace P₁ P₂` by case analysis on `β₁ = β₂` vs `β₁ ≠ β₂`.
  by_cases hβeq : β₁ = β₂
  · subst hβeq
    have hdiff : h₂ ^ 2 - h₁ ^ 2 = ℓ₂ ^ 2 - ℓ₁ ^ 2 := by
      have e1 : P₁ - ℓ₁ ^ 2 = β₁ • P₃ - h₁ ^ 2 := h11.symm.trans hR₁_3
      have e2 : P₁ - ℓ₂ ^ 2 = β₁ • P₃ - h₂ ^ 2 := h21.symm.trans hR₂_3
      linear_combination e2 - e1
    have hdiff_ne : ℓ₂ ^ 2 - ℓ₁ ^ 2 ≠ 0 := by
      intro h0
      have hR_eq : c₁1 • R₁ - c₂1 • R₂ = 0 := by rw [h11, h21]; linear_combination h0
      have h2 := Fintype.linearIndependent_iff.mp hindR ![c₁1, -c₂1] (by
        simpa [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg] using hR_eq)
      exact hc₁1 (h2 0)
    have hh₁_old : h₁ ∈ linSpaceOld (ℓ₂ ^ 2 - ℓ₁ ^ 2) :=
      (mem_linSpaceOld_of_sq_sub_sq hh₂ hh₁ hdiff_ne hdiff.symm).2.2
    have hle : linSpaceOld (ℓ₂ ^ 2 - ℓ₁ ^ 2) ≤ twoSquareSpace P₁ P₂ :=
      linSpaceOld_le_of_mem_adjoin hVsp.1
        (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₂V) 2)
          (Subalgebra.pow_mem _ (Algebra.subset_adjoin hℓ₁V) 2))
    exact Algebra.subset_adjoin (Submodule.mem_sup_right (hle hh₁_old))
  · -- `β₁ ≠ β₂`: `β₁ h₂^2 - β₂ h₁^2 = (β₂ - β₁) P₁ + β₁ ℓ₂^2 - β₂ ℓ₁^2`, so `quadRank P₁ ≤ 4`!
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq β₁ two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq β₂ two_pos
    have hs₁0 : s₁ ≠ 0 := fun h0 ↦ hβ₁ (by rw [← hs₁, h0, zero_pow two_ne_zero])
    have hs₂0 : s₂ ≠ 0 := fun h0 ↦ hβ₂ (by rw [← hs₂, h0, zero_pow two_ne_zero])
    have hident : (s₁ • h₂) ^ 2 - (s₂ • h₁) ^ 2 =
        (β₂ - β₁) • P₁ + β₁ • ℓ₂ ^ 2 - β₂ • ℓ₁ ^ 2 := by
      have e1 : P₁ - ℓ₁ ^ 2 = β₁ • P₃ - h₁ ^ 2 := h11.symm.trans hR₁_3
      have e2 : P₁ - ℓ₂ ^ 2 = β₂ • P₃ - h₂ ^ 2 := h21.symm.trans hR₂_3
      simp only [MvPolynomial.smul_eq_C_mul, mul_pow, ← map_pow, hs₁, hs₂, map_sub] at e1 e2 ⊢
      linear_combination C β₁ * e2 - C β₂ * e1
    have hlhs_ne : (s₁ • h₂) ^ 2 - (s₂ • h₁) ^ 2 ≠ 0 := by
      intro h0
      have hR_eq : (β₂ * c₁1) • R₁ - (β₁ * c₂1) • R₂ = 0 := by
        rw [mul_smul, mul_smul, h11, h21]
        rw [h0] at hident
        simp only [MvPolynomial.smul_eq_C_mul, map_sub] at hident ⊢
        linear_combination -hident
      have h2 := Fintype.linearIndependent_iff.mp hindR ![β₂ * c₁1, -(β₁ * c₂1)] (by
        simpa [Fin.sum_univ_two, neg_smul, ← sub_eq_add_neg] using hR_eq)
      exact mul_ne_zero hβ₂ hc₁1 (h2 0)
    have hP₁_rk4 : quadRank P₁ ≤ 4 := by
      have hsub_ne : β₂ - β₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hβeq)
      have hP₁_eq : P₁ =
        (β₂ - β₁)⁻¹ • ((s₁ • h₂) ^ 2 - (s₂ • h₁) ^ 2 + β₂ • ℓ₁ ^ 2 - β₁ • ℓ₂ ^ 2) := by
        rw [hident]
        have h1 : (β₂ - β₁) • P₁ + β₁ • ℓ₂ ^ 2 - β₂ • ℓ₁ ^ 2 + β₂ • ℓ₁ ^ 2 - β₁ • ℓ₂ ^ 2 =
            (β₂ - β₁) • P₁ := by abel
        rw [h1, inv_smul_smul₀ hsub_ne]
      have hq1 := sq_mem_quadForms (Submodule.smul_mem _ s₁ hh₂)
      have hq2 := sq_mem_quadForms (Submodule.smul_mem _ s₂ hh₁)
      have hq3 := Submodule.smul_mem _ β₂ (sq_mem_quadForms hℓ₁)
      have hq4 := Submodule.smul_mem _ β₁ (sq_mem_quadForms hℓ₂)
      rw [hP₁_eq]
      refine (quadRank_smul_le (β₂ - β₁)⁻¹
        (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ hq1 hq2) hq3) hq4)).trans ?_
      have r1 : quadRank ((s₁ • h₂) ^ 2) ≤ 1 := by
        rw [sq]; exact quadRank_mul_le_one (Submodule.smul_mem _ _ hh₂) (Submodule.smul_mem _ _ hh₂)
      have r2 : quadRank ((s₂ • h₁) ^ 2) ≤ 1 := by
        rw [sq]; exact quadRank_mul_le_one (Submodule.smul_mem _ _ hh₁) (Submodule.smul_mem _ _ hh₁)
      have r3 : quadRank (β₂ • ℓ₁ ^ 2) ≤ 1 :=
        (quadRank_smul_le β₂ (sq_mem_quadForms hℓ₁)).trans
          (by rw [sq]; exact quadRank_mul_le_one hℓ₁ hℓ₁)
      have r4 : quadRank (β₁ • ℓ₂ ^ 2) ≤ 1 :=
        (quadRank_smul_le β₁ (sq_mem_quadForms hℓ₂)).trans
          (by rw [sq]; exact quadRank_mul_le_one hℓ₂ hℓ₂)
      have t1 := quadRank_sub_le (Submodule.add_mem _ (Submodule.sub_mem _ hq1 hq2) hq3) hq4
      have t2 := quadRank_add_le (Submodule.sub_mem _ hq1 hq2) hq3
      have t3 := quadRank_sub_le hq1 hq2
      omega
    have hlinP₁_eq : linSpace P₁ = linSpaceOld P₁ := by
      rw [linSpace_of_mem_quadForms hP₁q]
      simp only [show ¬ 5 ≤ quadRank P₁ by omega, ↓reduceIte]
    have hlinP₁_le : linSpace P₁ ≤ linearForms σ K :=
      hlinP₁_eq ▸ linSpaceOld_le_linearForms hP₁q
    have hs2h1_old : s₂ • h₁ ∈ linSpaceOld ((s₁ • h₂) ^ 2 - (s₂ • h₁) ^ 2) :=
      (mem_linSpaceOld_of_sq_sub_sq (Submodule.smul_mem _ _ hh₂) (Submodule.smul_mem _ _ hh₁)
        hlhs_ne rfl).2.2
    have hle_sup : linSpaceOld ((s₁ • h₂) ^ 2 - (s₂ • h₁) ^ 2) ≤
        linSpace P₁ ⊔ twoSquareSpace P₁ P₂ := by
      apply linSpaceOld_le_of_mem_adjoin (sup_le hlinP₁_le hVsp.1)
      rw [hident]
      have hP₁_a : P₁ ∈ Algebra.adjoin K
          ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) :=
        Algebra.adjoin_mono (fun _ hx ↦ Submodule.mem_sup_left hx) (mem_adjoin_linSpace hP₁q)
      have hℓ₁_a : ℓ₁ ∈ Algebra.adjoin K
          ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_right hℓ₁V)
      have hℓ₂_a : ℓ₂ ∈ Algebra.adjoin K
          ((linSpace P₁ ⊔ twoSquareSpace P₁ P₂ : Submodule K (MvPolynomial σ K)) : Set _) :=
        Algebra.subset_adjoin (Submodule.mem_sup_right hℓ₂V)
      exact Subalgebra.sub_mem _
        (Subalgebra.add_mem _ (Subalgebra.smul_mem _ hP₁_a _)
          (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hℓ₂_a 2) _))
        (Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hℓ₁_a 2) _)
    have hh₁_mem : h₁ ∈ linSpace P₁ ⊔ twoSquareSpace P₁ P₂ := by
      have := Submodule.smul_mem _ s₂⁻¹ (hle_sup hs2h1_old)
      rwa [inv_smul_smul₀ hs₂0] at this
    exact Algebra.subset_adjoin hh₁_mem

/-- **Lemma (, `fsquare.tex:57-79`)**:
given a `(δ, 2)`-rad-SG configuration `F` with `ε = δ / 10` and `128 ≤ ε ^ 3 * |F|`, there exists a
graded pair `V = (V_1, V_2)` with finite-dimensional `V_1, V_2` satisfying
`dim V_1 ≤ 20800 / δ ^ 2`, `dim V_2 ≤ 1800 / δ ^ 2`, and `FSquare F ε ⊆ K[V]`. -/
theorem control_FSquare {σ K : Type*} [Field K] [CharZero K] [IsAlgClosed K] [Finite σ]
    {δ : ℝ} {F : Finset (MvPolynomial σ K)} (hcfg : IsDeltaRadSG2Config δ F)
    (hm_large : 128 ≤ (δ / 10) ^ 3 * (F.card : ℝ)) :
    ∃ V : GradedPair σ K,
      Module.Finite K V.V₁ ∧ Module.Finite K V.V₂ ∧
      (Module.finrank K V.V₁ : ℝ) ≤ 20800 / δ ^ 2 ∧
      (Module.finrank K V.V₂ : ℝ) ≤ 1800 / δ ^ 2 ∧
      ∀ Q ∈ FSquare F (δ / 10), Q ∈ V.subalgebra := by
  classical
  set ε := δ / 10
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by dsimp only [ε]; linarith
  have hm2 : 2 ≤ F.card := by
    have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1.le
    have hle : (128 : ℝ) ≤ (F.card : ℝ) := by nlinarith
    have : (2 : ℝ) ≤ (F.card : ℝ) := by linarith
    exact_mod_cast this
  set t := (FSquare F ε).card
  let e : Fin t ≃ FSquare F ε := (FSquare F ε).equivFin.symm
  let S : Fin t → Finset (MvPolynomial σ K) := fun i ↦ FSquareRel F (e i).1
  have hSU : ∀ i, S i ⊆ F2 F := fun i Q' hQ' ↦
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQ').1).1).1
  have hF2_le : (F2 F).card ≤ F.card := Finset.card_filter_le _ _
  have hS_dense : ∀ i, ε * (F.card : ℝ) ≤ ((S i).card : ℝ) :=
    fun i ↦ card_FSquareRel_ge_of_mem_FSquare hcfg hm2 (e i).2
  obtain ⟨H, H_sub, hH_card, -, -, hHsub_card, hH_disj, htriple⟩ :=
    exists_double_cover (F2 F) hF2_le hε0 hε1 S hSU hS_dense
  let Cset : Finset (Fin t) := H ∪ H.biUnion H_sub
  let C_low : Finset (Fin t) := Cset.filter fun i ↦ quadRank (e i).1 ≤ 4
  let C_high : Finset (Fin t) := Cset.filter fun i ↦ 4 < quadRank (e i).1
  let V₁_lin : Submodule K (MvPolynomial σ K) :=
    C_low.sup fun i ↦ linSpaceOld (e i).1
  let V₁_pairs : Submodule K (MvPolynomial σ K) :=
    H.sup fun i ↦ (H_sub i).sup fun j ↦ twoSquareSpace (e i).1 (e j).1
  let V₁ : Submodule K (MvPolynomial σ K) := V₁_lin ⊔ V₁_pairs
  let V₂ : Submodule K (MvPolynomial σ K) :=
    Submodule.span K ((C_high.image fun i ↦ (e i).1) : Set (MvPolynomial σ K))
  have he_F2 : ∀ i : Fin t, (e i).1 ∈ F2 F := fun i ↦ (Finset.mem_sdiff.mp (e i).2).1
  have he_quad : ∀ i : Fin t, (e i).1 ∈ quadForms σ K :=
    fun i ↦ (Finset.mem_filter.mp (he_F2 i)).2
  have hV₁_lin : V₁ ≤ linearForms σ K := by
    refine sup_le ?_ ?_
    · rw [Finset.sup_le_iff]; intro i _; exact linSpaceOld_le_linearForms (he_quad i)
    · rw [Finset.sup_le_iff]; intro i hi
      rw [Finset.sup_le_iff]; intro j hj
      have hij : i ≠ j := by
        intro h; subst h
        exact Finset.disjoint_left.mp hH_disj hi (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
      have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
        (Finset.mem_filter.mp (he_F2 i)).1 (Finset.mem_filter.mp (he_F2 j)).1
        (fun h ↦ hij (e.injective (Subtype.ext h)))
      exact (twoSquareSpace_spec (he_quad i) (he_quad j) hind).1
  have hV₂_quad : V₂ ≤ quadForms σ K := by
    rw [Submodule.span_le]
    intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact he_quad i
  let V : GradedPair σ K := ⟨V₁, V₂, hV₁_lin, hV₂_quad⟩
  -- Finite-dimensionality and dimension bounds for `V₁` and `V₂`.
  have hV₁_lin_prop : Module.Finite K V₁_lin ∧ Module.finrank K V₁_lin ≤ C_low.card * 8 :=
    fin_sup_finite_and_finrank_le C_low (fun i ↦ linSpaceOld (e i).1) 8 fun i hi ↦ by
      have hrk4 : quadRank (e i).1 ≤ 4 := (Finset.mem_filter.mp hi).2
      exact ⟨finiteDimensional_linSpaceOld (he_quad i),
        (finrank_linSpaceOld_le (he_quad i)).trans (by omega)⟩
  have hV₁_pairs_prop : Module.Finite K V₁_pairs ∧
      Module.finrank K V₁_pairs ≤ ∑ i ∈ H, (H_sub i).card * 4 := by
    have hsup_sum : ∀ (S : Finset (Fin t)) (g : Fin t → Submodule K (MvPolynomial σ K))
        (B : Fin t → ℕ),
        (∀ i ∈ S, Module.Finite K (g i) ∧ Module.finrank K (g i) ≤ B i) →
        Module.Finite K ↥(S.sup g) ∧ Module.finrank K ↥(S.sup g) ≤ ∑ i ∈ S, B i := by
      intro S g B hg
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty, Finset.sum_empty]
        exact ⟨inferInstance, by simp⟩
      | @insert a s ha ih =>
        have ha_p := hg a (Finset.mem_insert_self a s)
        have ih_p := ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx)
        have : FiniteDimensional K (g a) := ha_p.1
        have : FiniteDimensional K ↥(s.sup g) := ih_p.1
        rw [Finset.sup_insert, Finset.sum_insert ha]
        refine ⟨inferInstance, ?_⟩
        have h1 := Submodule.finrank_add_le_finrank_add_finrank (g a) (s.sup g)
        omega
    exact hsup_sum H (fun i ↦ (H_sub i).sup fun j ↦ twoSquareSpace (e i).1 (e j).1)
      (fun i ↦ (H_sub i).card * 4) fun i hi ↦
        fin_sup_finite_and_finrank_le (H_sub i) (fun j ↦ twoSquareSpace (e i).1 (e j).1) 4
          fun j hj ↦ by
            have hij : i ≠ j := by
              intro h; subst h
              exact Finset.disjoint_left.mp hH_disj hi (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)
            have hind := pairwise_linearIndependent_of_isDeltaRadSG2Config hcfg
              (Finset.mem_filter.mp (he_F2 i)).1 (Finset.mem_filter.mp (he_F2 j)).1
              (fun h ↦ hij (e.injective (Subtype.ext h)))
            have hsp := twoSquareSpace_spec (he_quad i) (he_quad j) hind
            exact ⟨hsp.2.1, hsp.2.2.1⟩
  have : FiniteDimensional K V₁_lin := hV₁_lin_prop.1
  have : FiniteDimensional K V₁_pairs := hV₁_pairs_prop.1
  have hV₁_fin : Module.Finite K V.V₁ := inferInstance
  have hV₂_fin : Module.Finite K V.V₂ := FiniteDimensional.span_of_finite K (Finset.finite_toSet _)
  have hbiU_card : ((H.biUnion H_sub).card : ℝ) ≤ 16 / ε ^ 2 := by
    have h1 : ((H.biUnion H_sub).card : ℝ) ≤ ∑ i ∈ H, ((H_sub i).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ i ∈ H, ((H_sub i).card : ℝ) ≤ (H.card : ℝ) * (8 / ε) := by
      calc
        ∑ i ∈ H, ((H_sub i).card : ℝ) ≤ ∑ _i ∈ H, (8 / ε) := Finset.sum_le_sum hHsub_card
        _ = (H.card : ℝ) * (8 / ε) := by simp
    have h3 : (H.card : ℝ) * (8 / ε) ≤ (2 / ε) * (8 / ε) :=
      mul_le_mul_of_nonneg_right hH_card (by positivity)
    have h4 : (2 / ε) * (8 / ε) = 16 / ε ^ 2 := by ring
    linarith
  have hCset_card : (Cset.card : ℝ) ≤ 18 / ε ^ 2 := by
    have h1 : (Cset.card : ℝ) ≤ (H.card : ℝ) + ((H.biUnion H_sub).card : ℝ) := by
      exact_mod_cast Finset.card_union_le H (H.biUnion H_sub)
    have h2 : 2 / ε ≤ 2 / ε ^ 2 := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      nlinarith
    have h18 : 2 / ε ^ 2 + 16 / ε ^ 2 = 18 / ε ^ 2 := by ring
    linarith
  have hV₂_dim : (Module.finrank K V.V₂ : ℝ) ≤ 1800 / δ ^ 2 := by
    have h1 : Module.finrank K V₂ ≤ C_high.card := by
      have ha : Module.finrank K V₂ ≤ (C_high.image fun i ↦ (e i).1).card := by
        simpa [V₂] using finrank_span_le_card (R := K)
          ((C_high.image fun i ↦ (e i).1) : Set (MvPolynomial σ K))
      exact ha.trans Finset.card_image_le
    have h2 : C_high.card ≤ Cset.card := Finset.card_filter_le _ _
    have h3 : (Module.finrank K V.V₂ : ℝ) ≤ 18 / ε ^ 2 :=
      le_trans (by exact_mod_cast h1.trans h2) hCset_card
    have h4 : 18 / ε ^ 2 = 1800 / δ ^ 2 := by dsimp only [ε]; field_simp; ring
    linarith
  have hV₁_dim : (Module.finrank K V.V₁ : ℝ) ≤ 20800 / δ ^ 2 := by
    have h1 : Module.finrank K V₁ ≤ Module.finrank K V₁_lin + Module.finrank K V₁_pairs :=
      Submodule.finrank_add_le_finrank_add_finrank V₁_lin V₁_pairs
    have hlow_le : C_low.card ≤ Cset.card := Finset.card_filter_le _ _
    have hsum_r : (∑ i ∈ H, ((H_sub i).card : ℝ) * 4) ≤ 64 / ε ^ 2 := by
      calc
        ∑ i ∈ H, ((H_sub i).card : ℝ) * 4 ≤ ∑ _i ∈ H, (8 / ε) * 4 :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hHsub_card i hi) (by norm_num)
        _ = (H.card : ℝ) * ((8 / ε) * 4) := by simp
        _ ≤ (2 / ε) * ((8 / ε) * 4) := mul_le_mul_of_nonneg_right hH_card (by positivity)
        _ = 64 / ε ^ 2 := by ring
    have h1_r : (Module.finrank K V.V₁ : ℝ) ≤ (Cset.card : ℝ) * 8 +
        ∑ i ∈ H, ((H_sub i).card : ℝ) * 4 := by
      have hn : Module.finrank K V₁ ≤ Cset.card * 8 + ∑ i ∈ H, (H_sub i).card * 4 := by
        have := hV₁_lin_prop.2; have := hV₁_pairs_prop.2; nlinarith
      exact_mod_cast hn
    have h208' : 18 / ε ^ 2 * 8 + 64 / ε ^ 2 = 208 / ε ^ 2 := by ring
    have h208 : 208 / ε ^ 2 = 20800 / δ ^ 2 := by dsimp only [ε]; field_simp; ring
    linarith
  refine ⟨V, hV₁_fin, hV₂_fin, hV₁_dim, hV₂_dim, fun Q hQ ↦ ?_⟩
  let k : Fin t := e.symm ⟨Q, hQ⟩
  have hk_eq : (e k).1 = Q := congrArg Subtype.val (e.apply_symm_apply ⟨Q, hQ⟩)
  have hlin_in_V : ∀ i ∈ Cset, linSpace (e i).1 ≤ V.space := by
    intro i hi
    rw [linSpace_of_mem_quadForms (he_quad i)]
    by_cases hrk5 : 5 ≤ quadRank (e i).1
    · simp only [hrk5, ↓reduceIte]
      have h1 : Submodule.span K {(e i).1} ≤ V₂ :=
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, by omega⟩,
            rfl⟩)))
      exact le_trans h1 le_sup_right
    · simp only [hrk5, ↓reduceIte]
      have h1 : linSpaceOld (e i).1 ≤ V₁_lin :=
        Finset.le_sup (f := fun j ↦ linSpaceOld (e j).1) (Finset.mem_filter.mpr ⟨hi, by omega⟩)
      exact le_trans h1 (le_trans le_sup_left le_sup_left)
  by_cases hkC : k ∈ Cset
  · rw [← hk_eq]
    exact Algebra.adjoin_mono (hlin_in_V k hkC) (mem_adjoin_linSpace (he_quad k))
  · obtain ⟨i, hiH, j, hjHi, htri⟩ := htriple k hkC
    have hij : i ≠ j := by
      intro h; subst h
      exact Finset.disjoint_left.mp hH_disj hiH (Finset.mem_biUnion.mpr ⟨i, hiH, hjHi⟩)
    have hcard2 : 2 ≤ (S i ∩ S j ∩ S k).card := by
      have h2_r : (2 : ℝ) ≤ ((S i ∩ S j ∩ S k).card : ℝ) := by linarith
      exact_mod_cast h2_r
    have hmem_adj := mem_adjoin_of_two_mem_FSquareRel_inter hcfg (he_F2 i) (he_F2 j) (he_F2 k)
      (fun h ↦ hij (e.injective (Subtype.ext h))) hcard2
    rw [← hk_eq]
    have hle_space : linSpace (e i).1 ⊔ twoSquareSpace (e i).1 (e j).1 ≤ V.space := by
      refine sup_le (hlin_in_V i (Finset.mem_union_left _ hiH)) ?_
      have h1 : twoSquareSpace (e i).1 (e j).1 ≤
          (H_sub i).sup (fun j' ↦ twoSquareSpace (e i).1 (e j').1) :=
        Finset.le_sup (f := fun j' ↦ twoSquareSpace (e i).1 (e j').1) hjHi
      have h2 : (H_sub i).sup (fun j' ↦ twoSquareSpace (e i).1 (e j').1) ≤ V₁_pairs :=
        Finset.le_sup (f := fun i' ↦ (H_sub i').sup fun j' ↦ twoSquareSpace (e i').1 (e j').1) hiH
      exact le_trans h1 (le_trans h2 (le_trans le_sup_right le_sup_left))
    exact Algebra.adjoin_mono hle_space hmem_adj

end ControlFSquare

end Papers.arxiv_2203_05532

end
