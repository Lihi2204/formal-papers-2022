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

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2204_07006.Defs

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square

/-!
# Maximal-Ideal Independence from Freeness and Adic Freeness Lifting

Relationships between module freeness over Noetherian local rings and $M$-independence or strong
$M$-independence of ideals, formalized in Lean under standard Lean axioms following Section 2 of
Sylvain Brochard, *Independent sequences and freeness criteria* (`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.relationSubmodule_le_maximalIdeal_smul_of_free`,
  `Papers.arxiv_2204_07006.isStronglyIndependentIdeal_maximalIdeal_of_free`,
  `Papers.arxiv_2204_07006.isIndependentIdeal_maximalIdeal_of_free_quotient_sq`: freeness of $M$
  over $A$ implies $R_I(M) \le \mathfrak{m}_A M$ for all ideals $I$ and strong $M$-independence of
  $\mathfrak{m}_A$, while freeness of $M / \mathfrak{m}_A^2 M$ over $A / \mathfrak{m}_A^2$ implies
  $M$-independence of $\mathfrak{m}_A$.
* `Papers.arxiv_2204_07006.basisQuotientPowOfRelationSubmodulePowLe`,
  `Papers.arxiv_2204_07006.free_quotient_pow_of_relationSubmodule_pow_le`,
  `Papers.arxiv_2204_07006.free_quotient_sq_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.free_of_isStronglyIndependentIdeal`,
  `Papers.arxiv_2204_07006.free_of_isStronglyIndependentIdeal_of_isNilpotent`: inductive lifting
  of freeness from $M / I M$ over $A / I$ to $M / I^{n+1} M$ over $A / I^{n+1}$ for arbitrary $M$,
  and lifting to freeness of $M$ over $A$ when $I \le \mathfrak{m}_A$ is strongly $M$-independent
  and either $M$ is finitely generated or $I$ is nilpotent.
* `Papers.arxiv_2204_07006.not_free_fractionRing_of_isDiscreteValuationRing`,
  `Papers.arxiv_2204_07006.not_free_rat_over_z_loc_two_despite_stronglyIndependent`:
  counterexample showing that lifting freeness along a strongly $M$-independent proper ideal
  $I \le \mathfrak{m}_A$ fails without finite generation of $M$ (`M = ℚ` over `A = ℤ_{(2)}`).

## Source correspondence

* Proposition 2.7 (, `balanced.tex:224-245`):
  `isIndependentIdeal_maximalIdeal_of_free_quotient_sq` (1),
  `relationSubmodule_le_maximalIdeal_smul_of_free` and
  `isStronglyIndependentIdeal_maximalIdeal_of_free` (2).
* Proposition 2.8 (, `balanced.tex:247-266`):
  `free_quotient_pow_of_relationSubmodule_pow_le` (inductive claim),
  `free_quotient_sq_of_isIndependentIdeal` (1), `free_of_isStronglyIndependentIdeal` and
  `free_of_isStronglyIndependentIdeal_of_isNilpotent` (2).

## Formalization Notes

* In Proposition 2.8(2) (, `arXiv:2204.07006`,
  `balanced.tex:249-253, 265`), $M$ is stated as an arbitrary $A$-module without assuming finite
  generation (or $I$-adic separation), and the final step cites `[SGA 1, Exposé IV, Prop. 5.6]`
  (which assumes finite generation / ideal separation). While the inductive step and part (1) hold
  for arbitrary $M$ (`free_quotient_pow_of_relationSubmodule_pow_le`,
  `free_quotient_sq_of_isIndependentIdeal`), part (2) does not hold without finite generation: for
  $A = \mathbb{Z}_{(2)}$, $I = \mathfrak{m}_A = (2)$, and $M = \mathbb{Q}$, $M / I M = 0$ is free
  over $A / I$ and $I$ is strongly $M$-independent ($R_{I^i}(\mathbb{Q}) = 0 \le I \mathbb{Q}$),
  yet $\mathbb{Q}$ is not free over $\mathbb{Z}_{(2)}$
  (`not_free_rat_over_z_loc_two_despite_stronglyIndependent`). Adding `[Module.Finite A M]` (or
  `IsNilpotent I`) restores the statement (`free_of_isStronglyIndependentIdeal`,
  `free_of_isStronglyIndependentIdeal_of_isNilpotent`).
-/

public section

namespace Papers.arxiv_2204_07006

open IsLocalRing Pointwise TensorProduct

/-! ### 1. Freeness implies maximal-ideal independence -/

section FreeImpliesMaximalIdealIndep

private theorem mem_maximalIdeal_of_minimal_span_sum_mul_eq_zero {A : Type*} [CommRing A]
    [IsLocalRing A] {I : Ideal A} {n : ℕ} {y : Fin n → A}
    (hy : Ideal.span (Set.range y) = I) (hn : I.spanFinrank = n)
    {c : Fin n → A} (hc : ∑ j, y j * c j = 0) :
    ∀ j, c j ∈ maximalIdeal A := by
  have hli := (spanFinrank_eq_iff_linearIndependent_tmul hy).mp hn
  let v : Fin n → I := fun j ↦ ⟨y j, hy ▸ Ideal.subset_span ⟨j, rfl⟩⟩
  have htmul : ∑ j, residue A (c j) • ((1 : ResidueField A) ⊗ₜ[A] v j) = 0 := by
    have hstep : ∀ j, residue A (c j) • ((1 : ResidueField A) ⊗ₜ[A] v j) =
        (1 : ResidueField A) ⊗ₜ[A] (c j • v j) := fun j ↦ by
      rw [← ResidueField.algebraMap_eq, algebraMap_smul, tmul_smul]
    simp_rw [hstep, ← tmul_sum]
    have hv0 : ∑ j, c j • v j = 0 := Subtype.ext (by
      simpa [Submodule.coe_sum, v, mul_comm] using hc)
    rw [hv0, tmul_zero]
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp hli _ htmul j)

/-- Over a Noetherian local ring `A`, if `M` is a free `A`-module, then for every ideal `I` of `A`
the relation submodule satisfies `R_I(M) ≤ 𝔪_A • ⊤`. -/
theorem relationSubmodule_le_maximalIdeal_smul_of_free {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Free A M] (I : Ideal A) :
    relationSubmodule I M ≤ maximalIdeal A • (⊤ : Submodule A M) := by
  obtain ⟨y, hy⟩ := exists_minimal_generating_tuple I.fg_of_isNoetherianRing
  rw [relationSubmodule_eq_of_span_eq M hy rfl, relationSubmoduleOfSeq_le_iff]
  intro m hm j
  let b := Module.Free.chooseBasis A M
  have hcoord : ∀ i, b.repr (m j) i ∈ maximalIdeal A := fun i ↦ by
    have hsum_i : ∑ k, y k * b.repr (m k) i = 0 := by
      have h0 : b.coord i (∑ k, y k • m k) = 0 := by rw [hm, map_zero]
      simpa [map_sum, map_smul, Module.Basis.coord_apply, smul_eq_mul] using h0
    exact mem_maximalIdeal_of_minimal_span_sum_mul_eq_zero hy rfl hsum_i j
  rw [← b.linearCombination_repr (m j), Finsupp.linearCombination_apply, Finsupp.sum]
  exact sum_mem fun i _ ↦ Submodule.smul_mem_smul (hcoord i) Submodule.mem_top

/-- Over a Noetherian local ring `A`, if `M` is a free `A`-module, then `maximalIdeal A` is
strongly $M$-independent. -/
theorem isStronglyIndependentIdeal_maximalIdeal_of_free {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Free A M] :
    IsStronglyIndependentIdeal M (maximalIdeal A) :=
  isStronglyIndependentIdeal_iff.mpr fun i _ ↦
    relationSubmodule_le_maximalIdeal_smul_of_free (maximalIdeal A ^ i)

/-- Over a Noetherian local ring `A`, if `M ⧸ 𝔪_A^2 M` is free over `A ⧸ 𝔪_A^2`, then
`maximalIdeal A` is $M$-independent. -/
theorem isIndependentIdeal_maximalIdeal_of_free_quotient_sq {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M]
    (hfree : Module.Free (A ⧸ (maximalIdeal A ^ 2))
      (M ⧸ ((maximalIdeal A ^ 2) • (⊤ : Submodule A M)))) :
    IsIndependentIdeal M (maximalIdeal A) := by
  set A₂ := A ⧸ (maximalIdeal A ^ 2)
  set q : A →+* A₂ := Ideal.Quotient.mk (maximalIdeal A ^ 2)
  set M₂ := M ⧸ ((maximalIdeal A ^ 2) • (⊤ : Submodule A M))
  have _ : Nontrivial A₂ := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (htop ▸ Ideal.pow_le_self two_ne_zero))
  let _ : IsLocalRing A₂ := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  let _ : IsNoetherianRing A₂ := Ideal.Quotient.isNoetherianRing _
  have hmax₂ : maximalIdeal A₂ = (maximalIdeal A).map q :=
    (map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective).symm
  have hindep₂ : IsIndependentIdeal (A := A₂) M₂ (maximalIdeal A₂) :=
    (@isStronglyIndependentIdeal_maximalIdeal_of_free A₂ M₂ _ _ _ _ _ hfree).isIndependentIdeal
  obtain ⟨x, hx⟩ := exists_minimal_generating_tuple (maximalIdeal A).fg_of_isNoetherianRing
  have hx₂_span : Ideal.span (Set.range (q ∘ x)) = maximalIdeal A₂ := by
    rw [Set.range_comp, ← Ideal.map_span, hx, hmax₂]
  have hx₂_min : (maximalIdeal A₂).spanFinrank = (maximalIdeal A).spanFinrank := by
    rw [hmax₂]
    exact TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
      (maximalIdeal A).fg_of_isNoetherianRing le_rfl
  have hseq₂ : IsIndependentSeq (A := A₂) M₂ (q ∘ x) :=
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hx₂_span hx₂_min).mpr hindep₂
  have hseqA_M₂ : IsIndependentSeq (A := A) M₂ x :=
    (isIndependentSeq_algebraMap_comp_iff (A := A) (B := A₂) M₂ x).mpr hseq₂
  refine (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hx rfl).mp ?_
  rw [isIndependentSeq_iff]
  intro m hm i
  have hq_rel : ∑ j, x j • (Submodule.Quotient.mk (m j) : M₂) = 0 := by
    change ∑ j, x j • ((maximalIdeal A ^ 2) • (⊤ : Submodule A M)).mkQ (m j) = 0
    simp_rw [← map_smul, ← map_sum, hm, map_zero]
  have hi := isIndependentSeq_iff.mp hseqA_M₂ _ hq_rel i
  rw [hx] at hi ⊢
  have htop_M₂ : (⊤ : Submodule A M₂) =
      Submodule.map ((maximalIdeal A ^ 2) • (⊤ : Submodule A M)).mkQ ⊤ := by
    rw [Submodule.map_top, Submodule.range_mkQ]
  rw [htop_M₂, ← Submodule.map_smul'', Submodule.mem_map] at hi
  obtain ⟨w, hw, hw_eq⟩ := hi
  have hsub : m i - w ∈ (maximalIdeal A ^ 2) • (⊤ : Submodule A M) :=
    (Submodule.Quotient.eq _).mp hw_eq.symm
  have hsub_m : m i - w ∈ maximalIdeal A • (⊤ : Submodule A M) :=
    Submodule.smul_mono_left (Ideal.pow_le_self two_ne_zero) hsub
  simpa only [add_sub_cancel] using add_mem hw hsub_m

end FreeImpliesMaximalIdealIndep

/-! ### 2. Lifting freeness from M / I M along M-independent and strongly M-independent ideals -/

section IndepImpliesFreeness

private theorem mem_span_range_smul_exists_fun {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} (x : Fin n → A) (N : Submodule A M) {z : M}
    (hz : z ∈ Ideal.span (Set.range x) • N) :
    ∃ b : Fin n → M, (∀ i, b i ∈ N) ∧ ∑ i, x i • b i = z := by
  refine Submodule.smul_induction_on hz (fun r hr y hy ↦ ?_) ?_
  · obtain ⟨c, rfl⟩ : r ∈ LinearMap.range (Fintype.linearCombination A x) := by
      rwa [Fintype.range_linearCombination]
    refine ⟨fun i ↦ c i • y, fun i ↦ N.smul_mem (c i) hy, ?_⟩
    simp only [Fintype.linearCombination_apply, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_eq_mul, mul_comm, ← smul_smul]
  · rintro _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
    exact ⟨b₁ + b₂, fun i ↦ N.add_mem (hb₁ i) (hb₂ i),
      by simp [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩

private theorem top_le_sup_pow_smul_of_top_le_sup_smul {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {I : Ideal A} {S : Submodule A M}
    (hS : (⊤ : Submodule A M) ≤ S ⊔ I • ⊤) :
    ∀ k : ℕ, (⊤ : Submodule A M) ≤ S ⊔ (I ^ k) • (⊤ : Submodule A M)
  | 0 => by simp
  | k + 1 => by
    have ih := top_le_sup_pow_smul_of_top_le_sup_smul hS k
    have hsmul : I • (⊤ : Submodule A M) ≤ S ⊔ (I ^ (k + 1)) • ⊤ := by
      calc I • (⊤ : Submodule A M)
        _ ≤ I • (S ⊔ (I ^ k) • ⊤) := Submodule.smul_mono le_rfl ih
        _ = I • S ⊔ I • ((I ^ k) • ⊤) := Submodule.smul_sup I S ((I ^ k) • ⊤)
        _ ≤ S ⊔ (I ^ (k + 1)) • ⊤ := sup_le_sup
            (Submodule.smul_le.mpr fun r _ s hs ↦ S.smul_mem r hs)
            (by rw [pow_succ', Submodule.mul_smul])
    exact hS.trans (sup_le le_sup_left hsmul)

private theorem top_le_span_range_sup_smul_of_basis {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {I : Ideal A} {ι : Type*} {e : ι → M}
    (b₀ : Module.Basis ι (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (he : ∀ α, Submodule.Quotient.mk (e α) = b₀ α) :
    (⊤ : Submodule A M) ≤ Submodule.span A (Set.range e) ⊔ I • ⊤ := by
  intro m _
  have hm0 : (Submodule.Quotient.mk m : M ⧸ (I • (⊤ : Submodule A M))) ∈
      Submodule.span (A ⧸ I) (Set.range b₀) := by rw [b₀.span_eq]; trivial
  have hexists : ∀ q ∈ Submodule.span (A ⧸ I) (Set.range b₀),
      ∃ s ∈ Submodule.span A (Set.range e),
        (Submodule.Quotient.mk s : M ⧸ (I • (⊤ : Submodule A M))) = q := by
    intro q hq
    refine Submodule.span_induction ?_ ⟨0, zero_mem _, rfl⟩ ?_ ?_ hq
    · rintro _ ⟨α, rfl⟩
      exact ⟨e α, Submodule.subset_span ⟨α, rfl⟩, he α⟩
    · rintro _ _ _ _ ⟨s₁, hs₁, h₁⟩ ⟨s₂, hs₂, h₂⟩
      exact ⟨s₁ + s₂, add_mem hs₁ hs₂, by rw [Submodule.Quotient.mk_add, h₁, h₂]⟩
    · rintro r _ _ ⟨s, hs, h⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨a • s, Submodule.smul_mem _ a hs, by rw [← h]; rfl⟩
  obtain ⟨s, hs, hsm⟩ := hexists _ hm0
  simpa only [add_sub_cancel] using
    Submodule.mem_sup.mpr ⟨s, hs, m - s, (Submodule.Quotient.eq _).mp hsm.symm, rfl⟩

private theorem coeff_mem_pow_of_relationSubmodule_pow_le {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    {ι : Type*} {e : ι → M} (b₀ : Module.Basis ι (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (he : ∀ α, Submodule.Quotient.mk (e α) = b₀ α) :
    ∀ n : ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ n → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M)) →
      ∀ c : ι →₀ A, c.sum (fun α a ↦ a • e α) ∈ (I ^ (n + 1)) • (⊤ : Submodule A M) →
        ∀ α : ι, c α ∈ I ^ (n + 1) := by
  have hbase : ∀ d : ι →₀ A, d.sum (fun α a ↦ a • e α) ∈ I • (⊤ : Submodule A M) →
      ∀ α : ι, d α ∈ I := by
    intro d hd α
    let g : ι →₀ (A ⧸ I) := d.mapRange (Ideal.Quotient.mk I) (map_zero _)
    have hg0 : g.sum (fun β q ↦ q • b₀ β) = 0 := by
      rw [Finsupp.sum_mapRange_index (fun β ↦ zero_smul _ (b₀ β))]
      have hq : ∀ β (a : A), (Ideal.Quotient.mk I a) • b₀ β =
          (I • (⊤ : Submodule A M)).mkQ (a • e β) := fun β a ↦ by
        rw [← he β]; rfl
      simp_rw [hq]
      rw [← map_finsuppSum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hd
    have hli : g = 0 := b₀.linearIndependent
      (by rwa [Finsupp.linearCombination_apply] : Finsupp.linearCombination (A ⧸ I) b₀ g = 0)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [g] using DFunLike.congr_fun hli α)
  intro n
  induction n with
  | zero =>
    intro _ c hc α
    rw [pow_one] at hc ⊢
    exact hbase c hc α
  | succ k ih =>
    intro hrel c hc α₀
    have hc_prev : ∀ α, c α ∈ I ^ (k + 1) := ih
      (fun i h1 hi ↦ hrel i h1 (hi.trans (Nat.le_succ k)))
      c (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))) hc)
    obtain ⟨x, hx⟩ := exists_minimal_generating_tuple (I ^ (k + 1)).fg_of_isNoetherianRing
    have hdecomp : ∀ α : ι, ∃ lam : Fin (I ^ (k + 1)).spanFinrank → A,
        (α ∉ c.support → lam = 0) ∧ ∑ j, x j * lam j = c α := fun α ↦ by
      by_cases hα : α ∈ c.support
      · obtain ⟨lam, hlam⟩ : c α ∈ LinearMap.range (Fintype.linearCombination A x) := by
          rw [Fintype.range_linearCombination, Ideal.submodule_span_eq, hx]
          exact hc_prev α
        refine ⟨lam, fun hnot ↦ absurd hα hnot, ?_⟩
        simpa [Fintype.linearCombination_apply, smul_eq_mul, mul_comm] using hlam
      · exact ⟨0, fun _ ↦ rfl, by simp [Finsupp.notMem_support_iff.mp hα]⟩
    choose lam hlam_zero hlam_sum using hdecomp
    let d : Fin (I ^ (k + 1)).spanFinrank → (ι →₀ A) := fun j ↦
      Finsupp.onFinset c.support (fun α ↦ lam α j) fun α hne ↦ by
        by_contra hnot
        exact hne (congrFun (hlam_zero α hnot) j)
    have hsum_d : c.sum (fun α a ↦ a • e α) =
        ∑ j, x j • (d j).sum (fun α a ↦ a • e α) := by
      have hd_sum : ∀ j, (d j).sum (fun α a ↦ a • e α) =
          ∑ α ∈ c.support, lam α j • e α := fun j ↦ by
        rw [Finsupp.sum_of_support_subset (d j) Finsupp.support_onFinset_subset _
          (fun α _ ↦ zero_smul A (e α))]
        rfl
      simp_rw [hd_sum, Finset.smul_sum]
      rw [Finset.sum_comm, Finsupp.sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      change c α • e α = ∑ j, x j • (lam α j • e α)
      rw [← hlam_sum α, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
    have hc' : c.sum (fun α a ↦ a • e α) ∈
        Ideal.span (Set.range x) • (I • (⊤ : Submodule A M)) := by
      rwa [hx, ← Submodule.mul_smul, ← pow_succ]
    obtain ⟨m, hmI, hm_eq⟩ :=
      mem_span_range_smul_exists_fun x (I • (⊤ : Submodule A M)) hc'
    have hrel_zero : ∑ j, x j • (m j - (d j).sum (fun α a ↦ a • e α)) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, hm_eq, hsum_d, sub_self]
    have hrel_le := hrel (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) le_rfl
    rw [relationSubmodule_eq_of_span_eq M hx rfl, relationSubmoduleOfSeq_le_iff] at hrel_le
    have hd_mem : ∀ j, (d j).sum (fun α a ↦ a • e α) ∈ I • (⊤ : Submodule A M) := fun j ↦ by
      simpa only [sub_sub_cancel] using sub_mem (hmI j) (hrel_le _ hrel_zero j)
    have hd_coeff : ∀ j α, lam α j ∈ I := fun j α ↦ hbase (d j) (hd_mem j) α
    rw [← hlam_sum α₀, pow_succ]
    exact sum_mem fun j _ ↦ Ideal.mul_mem_mul (hx ▸ Ideal.subset_span ⟨j, rfl⟩) (hd_coeff j α₀)

/-- Constructing an `(A ⧸ I^(n+1))`-basis of `M ⧸ I^(n+1) M` by lifting any `(A ⧸ I)`-basis of
`M ⧸ I M` when `R_{I^i}(M) ≤ I • ⊤` for all `1 ≤ i ≤ n`. -/
noncomputable def basisQuotientPowOfRelationSubmodulePowLe {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    {ι : Type*} {e : ι → M} (b₀ : Module.Basis ι (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (he : ∀ α, Submodule.Quotient.mk (e α) = b₀ α) (n : ℕ)
    (hrel : ∀ i : ℕ, 1 ≤ i → i ≤ n → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M)) :
    Module.Basis ι (A ⧸ (I ^ (n + 1))) (M ⧸ ((I ^ (n + 1)) • (⊤ : Submodule A M))) := by
  classical
  set J := I ^ (n + 1)
  let eJ : ι → M ⧸ (J • (⊤ : Submodule A M)) := fun α ↦ Submodule.Quotient.mk (e α)
  have htop_S := top_le_span_range_sup_smul_of_basis b₀ he
  have hspan_J : ⊤ ≤ Submodule.span (A ⧸ J) (Set.range eJ) := by
    intro q _
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s, hs, z, hz, rfl⟩ :=
      Submodule.mem_sup.mp (top_le_sup_pow_smul_of_top_le_sup_smul htop_S (n + 1)
        (Submodule.mem_top (x := m)))
    have hz0 : (Submodule.Quotient.mk z : M ⧸ (J • (⊤ : Submodule A M))) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [Submodule.Quotient.mk_add, hz0, add_zero]
    refine Submodule.span_induction ?_ (by simp) ?_ ?_ hs
    · rintro _ ⟨α, rfl⟩
      exact Submodule.subset_span ⟨α, rfl⟩
    · intro u v _ _ hu hv
      rw [Submodule.Quotient.mk_add]
      exact add_mem hu hv
    · intro a u _ hu
      change (Ideal.Quotient.mk J a) • Submodule.Quotient.mk u ∈ _
      exact Submodule.smul_mem _ _ hu
  have hli_J : LinearIndependent (A ⧸ J) eJ := by
    rw [linearIndependent_iff]
    intro g hg
    let lift0 : (A ⧸ J) → A :=
      fun q ↦ if q = 0 then 0 else (Ideal.Quotient.mk_surjective q).choose
    have hlift0_zero : lift0 0 = 0 := by simp [lift0]
    have hlift0_mk : ∀ q : A ⧸ J, Ideal.Quotient.mk J (lift0 q) = q := fun q ↦ by
      by_cases hq : q = 0
      · simp [lift0, hq]
      · simp only [lift0, ite_eq_right_iff.mpr fun h ↦ absurd h hq]
        exact (Ideal.Quotient.mk_surjective q).choose_spec
    let c : ι →₀ A := g.mapRange lift0 hlift0_zero
    have hcg : c.mapRange (Ideal.Quotient.mk J) (map_zero _) = g := by
      ext α; simp [c, hlift0_mk]
    have hc_mem : c.sum (fun α a ↦ a • e α) ∈ J • (⊤ : Submodule A M) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (J • (⊤ : Submodule A M)).mkQ (c.sum fun α a ↦ a • e α) = 0
      rw [map_finsuppSum]
      have hterm : (c.sum fun α a ↦ (J • (⊤ : Submodule A M)).mkQ (a • e α)) =
          (c.mapRange (Ideal.Quotient.mk J) (map_zero _)).sum (fun α q ↦ q • eJ α) := by
        symm
        exact Finsupp.sum_mapRange_index (fun α ↦ zero_smul _ (eJ α))
      rw [hterm, hcg]
      rwa [Finsupp.linearCombination_apply] at hg
    have hcJ := coeff_mem_pow_of_relationSubmodule_pow_le b₀ he n hrel c hc_mem
    ext α
    rw [← hcg, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hcJ α
  exact Module.Basis.mk hli_J hspan_J

/-- Over a Noetherian local ring `A`, if `M ⧸ I M` is free over `A ⧸ I` and
`R_{I^i}(M) ≤ I • ⊤` for all `1 ≤ i ≤ n`, then `M ⧸ I^(n+1) M` is free over `A ⧸ I^(n+1)` (with no
finiteness assumption on `M`). -/
theorem free_quotient_pow_of_relationSubmodule_pow_le {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    (_hI : I ≤ maximalIdeal A)
    (hfree : Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M)))) (n : ℕ)
    (hrel : ∀ i : ℕ, 1 ≤ i → i ≤ n → relationSubmodule (I ^ i) M ≤ I • (⊤ : Submodule A M)) :
    Module.Free (A ⧸ (I ^ (n + 1))) (M ⧸ ((I ^ (n + 1)) • (⊤ : Submodule A M))) := by
  let b₀ := @Module.Free.chooseBasis (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) _ _ _ hfree
  choose e he using fun α ↦ Submodule.Quotient.mk_surjective _ (b₀ α)
  exact Module.Free.of_basis (basisQuotientPowOfRelationSubmodulePowLe b₀ he n hrel)

/-- Over a Noetherian local ring `A`, if `I ≤ maximalIdeal A` is $M$-independent and `M ⧸ I M` is
free over `A ⧸ I`, then `M ⧸ I^2 M` is free over `A ⧸ I^2` (for arbitrary `M`). -/
theorem free_quotient_sq_of_isIndependentIdeal {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    (hI : I ≤ maximalIdeal A) (hfree : Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (hindep : IsIndependentIdeal M I) :
    Module.Free (A ⧸ (I ^ 2)) (M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) :=
  free_quotient_pow_of_relationSubmodule_pow_le hI hfree 1 fun i h1 hi ↦ by
    obtain rfl : i = 1 := le_antisymm hi h1
    simpa only [pow_one] using isIndependentIdeal_iff.mp hindep

/-- Over a Noetherian local ring `A`, if `M` is finitely generated, `I ≤ maximalIdeal A` is
strongly $M$-independent, and `M ⧸ I M` is free over `A ⧸ I`, then `M` is free over `A`. -/
theorem free_of_isStronglyIndependentIdeal {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] {I : Ideal A}
    (hI : I ≤ maximalIdeal A) (hfree : Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (hstrong : IsStronglyIndependentIdeal M I) :
    Module.Free A M := by
  let b₀ := @Module.Free.chooseBasis (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) _ _ _ hfree
  choose e he using fun α ↦ Submodule.Quotient.mk_surjective _ (b₀ α)
  let Φ := Finsupp.linearCombination A e
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    have hne_top : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top hI
    have hiInf : ⨅ k : ℕ, I ^ k = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing I hne_top
    ext α
    have hmem_all : c α ∈ ⨅ k : ℕ, I ^ k :=
      Ideal.mem_iInf.mpr fun k ↦ by
        cases k with
        | zero => simp
        | succ n =>
          refine coeff_mem_pow_of_relationSubmodule_pow_le b₀ he n
            (fun i h1 _ ↦ isStronglyIndependentIdeal_iff.mp hstrong i h1) c ?_ α
          have h0 : c.sum (fun β a ↦ a • e β) = 0 := by
            rwa [← Finsupp.linearCombination_apply]
          rw [h0]; exact zero_mem _
    exact Ideal.mem_bot.mp (hiInf ▸ hmem_all)
  have htop_le : (⊤ : Submodule A M) ≤ LinearMap.range Φ ⊔ I • ⊤ := by
    rw [Finsupp.range_linearCombination]
    exact top_le_span_range_sup_smul_of_basis b₀ he
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    exact Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (hI.trans (ringJacobson_eq_maximalIdeal A).ge) htop_le
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)

/-- Over a Noetherian local ring `A`, if `I ≤ maximalIdeal A` is nilpotent (`IsNilpotent I`),
strongly $M$-independent, and `M ⧸ I M` is free over `A ⧸ I`, then `M` is free over `A` (with no
finiteness assumption on `M`). -/
theorem free_of_isStronglyIndependentIdeal_of_isNilpotent {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] {I : Ideal A}
    (_hI : I ≤ maximalIdeal A) (hnil : IsNilpotent I)
    (hfree : Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))))
    (hstrong : IsStronglyIndependentIdeal M I) :
    Module.Free A M := by
  obtain ⟨k, hk⟩ := hnil
  have hpow : I ^ (k + 1) = ⊥ := by rw [pow_succ, hk, zero_mul, Ideal.zero_eq_bot]
  let b₀ := @Module.Free.chooseBasis (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) _ _ _ hfree
  choose e he using fun α ↦ Submodule.Quotient.mk_surjective _ (b₀ α)
  let Φ := Finsupp.linearCombination A e
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    have h0 : c.sum (fun β a ↦ a • e β) = 0 := by rwa [← Finsupp.linearCombination_apply]
    have hc_mem := coeff_mem_pow_of_relationSubmodule_pow_le b₀ he k
      (fun i h1 _ ↦ isStronglyIndependentIdeal_iff.mp hstrong i h1) c
      (by rw [h0]; exact zero_mem _)
    ext α
    exact Ideal.mem_bot.mp (hpow ▸ hc_mem α)
  have htop_le : (⊤ : Submodule A M) ≤ LinearMap.range Φ ⊔ I • ⊤ := by
    rw [Finsupp.range_linearCombination]
    exact top_le_span_range_sup_smul_of_basis b₀ he
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    have hpow_le := top_le_sup_pow_smul_of_top_le_sup_smul htop_le (k + 1)
    rwa [hpow, Submodule.bot_smul, sup_bot_eq] at hpow_le
  exact Module.Free.of_equiv (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)

end IndepImpliesFreeness

/-! ### 3. Non-finite-generation counterexample to unguarded freeness lifting -/

section NonFiniteCounterexample

private theorem dvr_field_extension_counterexample {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) :
    Module.Free (A ⧸ maximalIdeal A) (K ⧸ (maximalIdeal A • (⊤ : Submodule A K))) ∧
      IsStronglyIndependentIdeal K (maximalIdeal A) ∧
      ¬ Module.Free A K := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (R := A)
  have hmax : maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖK : algebraMap A K ϖ ≠ 0 := fun h0 ↦
    hϖ.ne_zero (hinj (h0.trans (map_zero (algebraMap A K)).symm))
  have hsmul_top : maximalIdeal A • (⊤ : Submodule A K) = ⊤ := top_unique fun v _ ↦ by
    have hv : v = ϖ • ((algebraMap A K ϖ)⁻¹ * v) := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hϖK, one_mul]
    rw [hv, hmax]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self ϖ) Submodule.mem_top
  have hsub : Subsingleton (K ⧸ (maximalIdeal A • (⊤ : Submodule A K))) :=
    Submodule.Quotient.subsingleton_iff.mpr hsmul_top
  refine ⟨@Module.Free.of_subsingleton (A ⧸ maximalIdeal A) _ _ _ _ hsub, ?_, ?_⟩
  · rw [isStronglyIndependentIdeal_iff]
    intro i _
    have hpow_span : Ideal.span (Set.range fun _ : Fin 1 ↦ ϖ ^ i) = maximalIdeal A ^ i := by
      rw [Set.range_const, hmax, Ideal.span_singleton_pow]
    have hpow_ne : ϖ ^ i ≠ 0 := pow_ne_zero i hϖ.ne_zero
    have hpow_min : (maximalIdeal A ^ i).spanFinrank = 1 := by
      rw [hmax, Ideal.span_singleton_pow, ← Ideal.submodule_span_eq]
      exact Submodule.spanFinrank_singleton hpow_ne
    rw [relationSubmodule_eq_of_span_eq K hpow_span hpow_min, relationSubmoduleOfSeq_le_iff]
    intro m hm j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hm0 : (ϖ ^ i) • m 0 = 0 := by simpa using hm
    rw [Algebra.smul_def, map_pow, mul_eq_zero] at hm0
    rcases hm0 with hpowK | hm_zero
    · exact absurd hpowK (pow_ne_zero i hϖK)
    · rw [hm_zero]; exact zero_mem _
  · intro hfreeK
    let b := @Module.Free.chooseBasis A K _ _ _ hfreeK
    have h1_ne : b.repr (1 : K) ≠ 0 := fun h0 ↦
      one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr h1_ne
    have ha₀_ne : b.repr (1 : K) i₀ ≠ 0 := Finsupp.mem_support_iff.mp hi₀
    have hiInf : ⨅ n : ℕ, maximalIdeal A ^ n = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top
    have hnot_all : ¬ ∀ n : ℕ, b.repr (1 : K) i₀ ∈ maximalIdeal A ^ n := fun hall ↦
      ha₀_ne (Ideal.mem_bot.mp (hiInf ▸ Ideal.mem_iInf.mpr hall))
    push Not at hnot_all
    obtain ⟨n, hn⟩ := hnot_all
    apply hn
    have h1_div : (1 : K) = (ϖ ^ n) • ((algebraMap A K ϖ)⁻¹ ^ n) := by
      rw [Algebra.smul_def, map_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero n hϖK)]
    have hcoord : b.repr (1 : K) i₀ =
        ϖ ^ n * b.repr ((algebraMap A K ϖ)⁻¹ ^ n) i₀ := by
      conv_lhs => rw [h1_div]
      rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [hcoord, hmax, Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self (ϖ ^ n))

/-- Over any discrete valuation ring `A`, its fraction field `FractionRing A` has
`(FractionRing A) ⧸ 𝔪_A (FractionRing A)` free over `A ⧸ 𝔪_A` and `𝔪_A` strongly
`(FractionRing A)`-independent, yet `FractionRing A` is not a free `A`-module. -/
theorem not_free_fractionRing_of_isDiscreteValuationRing (A : Type*) [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] :
    Module.Free (A ⧸ maximalIdeal A)
      (FractionRing A ⧸ (maximalIdeal A • (⊤ : Submodule A (FractionRing A)))) ∧
      IsStronglyIndependentIdeal (FractionRing A) (maximalIdeal A) ∧
      ¬ Module.Free A (FractionRing A) :=
  dvr_field_extension_counterexample (IsFractionRing.injective A (FractionRing A))

/-- Primality of the ideal `(2)` in `ℤ`, scoped to `Papers.arxiv_2204_07006` so that
`Localization.AtPrime (Ideal.span {(2 : ℤ)})` carries its local-ring structure. -/
scoped instance instIsPrimeSpanTwoInt : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two

/-- The canonical ring embedding `ℤ_{(2)} →+* ℚ` induced by `IsLocalization.lift`. -/
noncomputable def zLocTwoToRat :
    Localization.AtPrime (Ideal.span {(2 : ℤ)}) →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(2 : ℤ)}).primeCompl) (g := algebraMap ℤ ℚ)
    fun ⟨y, hy⟩ ↦ isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr fun h0 ↦
      hy (by rw [h0]; exact (Ideal.span {(2 : ℤ)}).zero_mem))

/-- Canonical `ℤ_{(2)}`-algebra structure on `ℚ`, scoped to `Papers.arxiv_2204_07006`. -/
noncomputable scoped instance instAlgebraZLocTwoRat :
    Algebra (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ :=
  zLocTwoToRat.toAlgebra

/-- Canonical `ℤ_{(2)}`-module structure on `ℚ`, scoped to `Papers.arxiv_2204_07006`. -/
noncomputable scoped instance instModuleZLocTwoRat :
    Module (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ :=
  Algebra.toModule

/-- Concrete counterexample on `A = Localization.AtPrime (Ideal.span {(2 : ℤ)})`,
`I = maximalIdeal A`, and `M = ℚ`: `A` is a Noetherian local discrete valuation ring,
`ℚ ⧸ 𝔪_A ℚ` is free over `A ⧸ 𝔪_A`, and `𝔪_A` is strongly `ℚ`-independent, yet `ℚ` is not a
free `A`-module (showing that finite generation of `M` cannot be omitted when lifting freeness
along a strongly $M$-independent ideal). -/
theorem not_free_rat_over_z_loc_two_despite_stronglyIndependent :
    IsLocalRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsNoetherianRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ∧
      Module.Free
        (Localization.AtPrime (Ideal.span {(2 : ℤ)}) ⧸
          maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})))
        (ℚ ⧸ (maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)})) •
          (⊤ : Submodule (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ))) ∧
      IsStronglyIndependentIdeal ℚ
        (maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) ∧
      ¬ Module.Free (Localization.AtPrime (Ideal.span {(2 : ℤ)})) ℚ := by
  set P : Ideal ℤ := Ideal.span {(2 : ℤ)}
  set A := Localization.AtPrime P
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.mem_span_singleton_self (2 : ℤ)
    exact absurd (Ideal.mem_bot.mp h2) (by decide)
  have _ : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hP_ne_bot A
  have hinj : Function.Injective (algebraMap A ℚ) := by
    change Function.Injective zLocTwoToRat
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    change zLocTwoToRat (IsLocalization.mk' A a s) = 0 at hx
    rw [zLocTwoToRat, IsLocalization.lift_mk'_spec] at hx
    have ha0 : a = 0 := by simpa using hx
    simp [ha0]
  obtain ⟨hfree_quot, hstrong, hnot_free⟩ :=
    dvr_field_extension_counterexample (A := A) (K := ℚ) hinj
  exact ⟨inferInstance, inferInstance, inferInstance, hfree_quot, hstrong, hnot_free⟩

end NonFiniteCounterexample

end Papers.arxiv_2204_07006
