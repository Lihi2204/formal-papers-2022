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

public import PaperLib.RingTheory.Gorenstein.WiebeMatrix
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Papers.arxiv_2204_07006.FreenessLifting
public import Papers.arxiv_2204_07006.KoszulLinkage
public import Papers.arxiv_2204_07006.RegularSequences

import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.LocalRing.MaximalIdeal.Square
import TauCeti.RingTheory.Regular.ProjectiveDimension

/-!
# Freeness Criteria from Independent Sequences and de Smit's Conjecture

Freeness and complete-intersection criteria from $M$-independent ideals of maximal minimal
generator count, faithfulness of $M / J_x M$ over $A / J_x$ when $J_u = \mathfrak{m}_A$ together
with a faithful-module counterexample to the general case, characterizations of freeness of $M$ and
of $M / \mathfrak{m}_A^2 M$ via sequences of length $\mathrm{edim}(A)$, a proof of de Smit's
conjecture via strong $M$-independence, and the formal cusp power series example
$k\llbracket x, y \rrbracket / (x^2 - y^3)$, formalized in Lean under standard Lean axioms
following Sections 1 and 3 of Sylvain Brochard, *Independent sequences and freeness criteria*
(`arXiv:2204.07006`).

## Main declarations

* `Papers.arxiv_2204_07006.spanFinrank_eq_maximalIdeal_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.isCompleteIntersection_quotient_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.ringKrullDim_quotient_eq_zero_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.free_quotient_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.free_quotient_sq_of_isIndependentIdeal_of_spanFinrank_ge`,
  `Papers.arxiv_2204_07006.free_of_isStronglyIndependentIdeal_of_spanFinrank_ge`,
  `Papers.arxiv_2204_07006.freeness_criterion_of_isIndependentIdeal`,
  `Papers.arxiv_2204_07006.freeness_criterion_of_isIndependentSeq`: Theorem 3.7(1)–(4).
* `Papers.arxiv_2204_07006.annihilator_quotient_span_eq_of_isIndependentSeq`,
  `Papers.arxiv_2204_07006.annihilator_quotient_span_eq_of_span_eq_maximalIdeal`,
  `Papers.arxiv_2204_07006.DualPairArtinRing`,
  `Papers.arxiv_2204_07006.DualPairFaithfulModule`,
  `Papers.arxiv_2204_07006.faithful_module_not_isIndependentSeq_ring_counterexample`: Remark 3.5.
* `Papers.arxiv_2204_07006.free_quotient_maximalIdeal_sq_iff_exists_isIndependentSeq`,
  `Papers.arxiv_2204_07006.free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq`,
  `Papers.arxiv_2204_07006.free_iff_exists_isStronglyIndependentIdeal`,
  `Papers.arxiv_2204_07006.not_free_despite_isStronglyIndependentSeq_of_nonminimal`: Theorem 1.2
  and non-minimal sequence counterexample.
* `Papers.arxiv_2204_07006.spanFinrank_maximalIdeal_le_of_flat_localAlgebra`,
  `Papers.arxiv_2204_07006.deSmit_free_and_spanFinrank_eq`,
  `Papers.arxiv_2204_07006.deSmit_free_and_spanFinrank_eq_of_ringHom`: Corollary 1.3 (de Smit's
  conjecture).
* `Papers.arxiv_2204_07006.cuspPowerSeriesIdeal`,
  `Papers.arxiv_2204_07006.CuspPowerSeriesQuotient`,
  `Papers.arxiv_2204_07006.CuspQuotientModule`,
  `Papers.arxiv_2204_07006.spanFinrank_maximalIdeal_cuspPowerSeriesQuotient`,
  `Papers.arxiv_2204_07006.projectiveDimension_cuspQuotientModule_eq_one`,
  `Papers.arxiv_2204_07006.length_le_one_of_isIndependentSeq_cuspQuotientModule`,
  `Papers.arxiv_2204_07006.eq_zero_of_isStronglyIndependentSeq_cuspQuotientModule`,
  `Papers.arxiv_2204_07006.cusp_powerSeries_example`: Example 3.8.

## Source correspondence

* Theorem 3.7 (, `balanced.tex:728-747`):
  `freeness_criterion_of_isIndependentIdeal`, `freeness_criterion_of_isIndependentSeq`, and
  component theorems (1)–(4).
* Remark 3.5 (`balanced.tex:688-692`): `annihilator_quotient_span_eq_of_isIndependentSeq`,
  `annihilator_quotient_span_eq_of_span_eq_maximalIdeal`,
  `faithful_module_not_isIndependentSeq_ring_counterexample`.
* Theorem 1.2 (, `balanced.tex:81-88`):
  `free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq` and
  `free_iff_exists_isStronglyIndependentIdeal` (1),
  `free_quotient_maximalIdeal_sq_iff_exists_isIndependentSeq` (2).
* Corollary 1.3 (, `balanced.tex:93-99`):
  `deSmit_free_and_spanFinrank_eq`, `deSmit_free_and_spanFinrank_eq_of_ringHom`.
* Example 3.8 (`balanced.tex:753-755`): `cusp_powerSeries_example` and component theorems.

## Formalization Notes

* In Definition 2.3 (, `arXiv:2204.07006`, `balanced.tex:171-174`),
  a sequence is defined to be strongly $M$-independent solely by the condition that the ideal it
  generates is strongly $M$-independent, without requiring the sequence itself to be
  $M$-independent (or a minimal system of generators of that ideal). Under that literal wording,
  the reverse implication of Theorem 1.2(1) (, `balanced.tex:85`) does
  not hold for non-minimal sequences with repeated entries: over
  $A = \mathbb{Q}\llbracket X_0, X_1 \rrbracket$ ($\mathrm{edim}(A) = 2$) with $M = A / (X_1)$,
  the length-$2$ sequence $(X_0, X_0)$ in $\mathfrak{m}_A$ generates $(X_0)$, which is generated
  by an $M$-regular element and is therefore strongly $M$-independent, yet $M$ is not free over $A$
  (`not_free_despite_isStronglyIndependentSeq_of_nonminimal`). Requiring the sequence to be both
  $M$-independent and strongly $M$-independent (or stating the condition on a strongly
  $M$-independent ideal $I \subseteq \mathfrak{m}_A$ with $\mu_A(I) \ge \mathrm{edim}(A)$ as in
  Theorem 3.7(4)) restores Theorem 1.2(1)
  (`free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq`,
  `free_iff_exists_isStronglyIndependentIdeal`).
-/

public section
namespace Papers.arxiv_2204_07006
open CategoryTheory IsLocalRing Pointwise TensorProduct
open scoped Matrix

/-! ### 1. Freeness and complete-intersection criteria from M-independent ideals -/

section MaximalIdealCriterion

private theorem exists_spanning_tuple_of_spanFinrank_le {A : Type*} [CommRing A]
    [IsNoetherianRing A] (J : Ideal A) {n : ℕ} (hle : J.spanFinrank ≤ n) :
    ∃ u : Fin n → A, Ideal.span (Set.range u) = J := by
  obtain ⟨u₀, hu₀⟩ := exists_minimal_generating_tuple J.fg_of_isNoetherianRing
  let u : Fin n → A := fun i ↦ if hi : (i : ℕ) < J.spanFinrank then u₀ ⟨i, hi⟩ else 0
  refine ⟨u, le_antisymm (Ideal.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨i, rfl⟩; dsimp only [u]; split_ifs with hi
    · exact hu₀.le (Ideal.subset_span (Set.mem_range_self (⟨i, hi⟩ : Fin J.spanFinrank)))
    · exact J.zero_mem
  · rw [← hu₀, Ideal.span_le]; rintro _ ⟨j, rfl⟩; have hj : (j : ℕ) < n := j.2.trans_le hle
    exact (dite_eq_left j.2 : u ⟨j.1, hj⟩ = u₀ j) ▸
      Ideal.subset_span (Set.mem_range_self (⟨j.1, hj⟩ : Fin n))

private theorem exists_vecMul_of_span_le {A : Type*} [CommRing A] {n : ℕ} {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u)) :
    ∃ W : Matrix (Fin n) (Fin n) A, x = u ᵥ* W := by
  choose col hcol using fun j ↦ show x j ∈ LinearMap.range (Fintype.linearCombination A u) by
    rw [Fintype.range_linearCombination, Ideal.submodule_span_eq]
    exact hle (Ideal.subset_span (Set.mem_range_self j))
  refine ⟨Matrix.of fun i j ↦ col j i, funext fun j ↦ ?_⟩
  simpa [Matrix.vecMul, dotProduct, Fintype.linearCombination_apply, mul_comm] using (hcol j).symm

variable {A M : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M]

private theorem wiebe_data_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    ∃ (n : ℕ) (x u : Fin n → A) (W : Matrix (Fin n) (Fin n) A),
      I.spanFinrank = n ∧ (maximalIdeal A).spanFinrank = n ∧ Ideal.span (Set.range x) = I ∧
        Ideal.span (Set.range u) = maximalIdeal A ∧ x = u ᵥ* W ∧ IsIndependentSeq M x ∧
        W.det ∉ Ideal.span (Set.range x) := by
  obtain ⟨x, hx_span⟩ := exists_minimal_generating_tuple I.fg_of_isNoetherianRing
  have hx_indep := (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hx_span rfl).mpr hindep
  obtain ⟨u, hu_span⟩ := exists_spanning_tuple_of_spanFinrank_le (maximalIdeal A) hmu
  have hle_xu : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u) := by rwa [hx_span, hu_span]
  obtain ⟨W, hW⟩ := exists_vecMul_of_span_le hle_xu
  have hjac : Ideal.span (Set.range u) ≤ Ideal.jacobson ⊥ := by
    rw [hu_span, Ideal.jacobson_bot]; exact (ringJacobson_eq_maximalIdeal A).ge
  have hdet := det_notMem_span_of_isIndependentSeq hW hx_indep
    (Or.inr (Or.inl ⟨inferInstance, hjac⟩))
  have hcounts := spanFinrank_eq_of_isIndependentSeq_of_span_le hle_xu hx_indep
    (Or.inr (Or.inl ⟨inferInstance, hjac⟩))
  rw [hu_span] at hcounts
  exact ⟨I.spanFinrank, x, u, W, rfl, hcounts.1, hx_span, hu_span, hW, hx_indep, hdet⟩

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`I.spanFinrank = (maximalIdeal A).spanFinrank`. -/
theorem spanFinrank_eq_maximalIdeal_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    I.spanFinrank = (maximalIdeal A).spanFinrank := by
  obtain ⟨_, _, _, _, hnI, hnm, -⟩ := wiebe_data_of_isIndependentIdeal hI hindep hmu
  exact hnI.trans hnm.symm

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`A ⧸ I` is a complete intersection local ring. -/
theorem isCompleteIntersection_quotient_of_isIndependentIdeal {I : Ideal A}
    (hI : I ≤ maximalIdeal A) [instLoc : IsLocalRing (A ⧸ I)] (hindep : IsIndependentIdeal M I)
    (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    IsCompleteIntersection (A ⧸ I) := by
  obtain ⟨_, x, u, W, _, hnm, hx_span, hu_span, hW, _, hdet⟩ :=
    wiebe_data_of_isIndependentIdeal hI hindep hmu
  have hI_eq : Ideal.span (Set.range (u ᵥ* W)) = I := by rw [← hW, hx_span]
  revert instLoc; rw [← hI_eq]; intro _
  exact IsLocalRing.wiebe_isCompleteIntersection hnm u hu_span W (by rwa [← hW])

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`A ⧸ I` is an Artinian ring. -/
theorem isArtinianRing_quotient_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    IsArtinianRing (A ⧸ I) := by
  obtain ⟨_, x, u, W, _, hnm, hx_span, hu_span, hW, _, hdet⟩ :=
    wiebe_data_of_isIndependentIdeal hI hindep hmu
  have hI_eq : Ideal.span (Set.range (u ᵥ* W)) = I := by rw [← hW, hx_span]
  rw [← hI_eq]; exact IsLocalRing.wiebe_isArtinianRing hnm u hu_span W (by rwa [← hW])

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`ringKrullDim (A ⧸ I) = 0`. -/
theorem ringKrullDim_quotient_eq_zero_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    ringKrullDim (A ⧸ I) = 0 := by
  obtain ⟨_, x, u, W, _, hnm, hx_span, hu_span, hW, _, hdet⟩ :=
    wiebe_data_of_isIndependentIdeal hI hindep hmu
  have hI_eq : Ideal.span (Set.range (u ᵥ* W)) = I := by rw [← hW, hx_span]
  rw [← hI_eq]; exact IsLocalRing.wiebe_ringKrullDim_eq_zero hnm u hu_span W (by rwa [← hW])

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`M ⧸ I M` is free over `A ⧸ I`. -/
theorem free_quotient_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) := by
  obtain ⟨_, x, u, W, _, hnm, hx_span, hu_span, hW, hx_indep, hdet⟩ :=
    wiebe_data_of_isIndependentIdeal hI hindep hmu
  have hI_eq : Ideal.span (Set.range (u ᵥ* W)) = I := by rw [← hW, hx_span]
  have hcol := submoduleColon_smul_sup_det_eq_smul hW hx_indep
  rw [hx_span, hu_span] at hcol
  have instLoc : IsLocalRing (A ⧸ I) := IsLocalRing.isLocalRing_quotient hI
  have instArt : IsArtinianRing (A ⧸ I) :=
    isArtinianRing_quotient_of_isIndependentIdeal hI hindep hmu
  have hsoc : (maximalIdeal (A ⧸ I)).socle (A ⧸ I) =
      Ideal.span {Ideal.Quotient.mk I W.det} := by
    revert instLoc instArt; rw [← hI_eq]; intro _ _
    exact IsLocalRing.wiebe_socle_eq_span_det hnm u hu_span W (by rwa [← hW])
  have _ : Module.Finite A (M ⧸ (I • (⊤ : Submodule A M))) :=
    Module.Finite.of_surjective (I • (⊤ : Submodule A M)).mkQ (Submodule.mkQ_surjective _)
  have _ : Module.Finite (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ I) _
  refine IsLocalRing.free_of_socle_smul_mem hsoc fun q hq ↦ ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hΔm : W.det • m ∈ I • (⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp hq
  have hm_col : m ∈ submoduleColon (I • (⊤ : Submodule A M)) (I ⊔ Ideal.span {W.det}) := by
    rw [mem_submoduleColon_iff]; intro r hr
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr₂; rw [add_smul, mul_smul]
    exact add_mem (Submodule.smul_mem_smul hr₁ Submodule.mem_top) (Submodule.smul_mem _ c hΔm)
  rw [hcol] at hm_col
  have hmax_quot : maximalIdeal (A ⧸ I) = (maximalIdeal A).map (Ideal.Quotient.mk I) :=
    (map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm
  refine Submodule.smul_induction_on hm_col (fun a ha y _ ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by rw [Submodule.Quotient.mk_add]; exact add_mem h₁ h₂)
  change (Ideal.Quotient.mk I a) • Submodule.Quotient.mk y ∈ _
  rw [hmax_quot]; exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) Submodule.mem_top

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is $M$-independent with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then
`M ⧸ I^2 M` is free over `A ⧸ I^2`. -/
theorem free_quotient_sq_of_isIndependentIdeal_of_spanFinrank_ge {I : Ideal A}
    (hI : I ≤ maximalIdeal A) (hindep : IsIndependentIdeal M I)
    (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    Module.Free (A ⧸ (I ^ 2)) (M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) :=
  free_quotient_sq_of_isIndependentIdeal hI
    (free_quotient_of_isIndependentIdeal hI hindep hmu) hindep

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`I ≤ maximalIdeal A` is strongly $M$-independent with
`(maximalIdeal A).spanFinrank ≤ I.spanFinrank`, then `M` is free over `A`. -/
theorem free_of_isStronglyIndependentIdeal_of_spanFinrank_ge {I : Ideal A}
    (hI : I ≤ maximalIdeal A) (hstrong : IsStronglyIndependentIdeal M I)
    (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    Module.Free A M :=
  free_of_isStronglyIndependentIdeal hI
    (free_quotient_of_isIndependentIdeal hI hstrong.isIndependentIdeal hmu) hstrong

/-- Combined freeness and complete-intersection criterion for an $M$-independent ideal
`I ≤ maximalIdeal A` with `(maximalIdeal A).spanFinrank ≤ I.spanFinrank` over a Noetherian local
ring `A` and a nonzero finitely generated `A`-module `M`. -/
theorem freeness_criterion_of_isIndependentIdeal {I : Ideal A} (hI : I ≤ maximalIdeal A)
    (hindep : IsIndependentIdeal M I) (hmu : (maximalIdeal A).spanFinrank ≤ I.spanFinrank) :
    I.spanFinrank = (maximalIdeal A).spanFinrank ∧
      @IsCompleteIntersection (A ⧸ I) _ (IsLocalRing.isLocalRing_quotient hI) ∧
      ringKrullDim (A ⧸ I) = 0 ∧
      Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) ∧
      Module.Free (A ⧸ (I ^ 2)) (M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) ∧
      (IsStronglyIndependentIdeal M I → Module.Free A M) := by
  have _ : IsLocalRing (A ⧸ I) := IsLocalRing.isLocalRing_quotient hI
  exact ⟨spanFinrank_eq_maximalIdeal_of_isIndependentIdeal hI hindep hmu,
    isCompleteIntersection_quotient_of_isIndependentIdeal hI hindep hmu,
    ringKrullDim_quotient_eq_zero_of_isIndependentIdeal hI hindep hmu,
    free_quotient_of_isIndependentIdeal hI hindep hmu,
    free_quotient_sq_of_isIndependentIdeal_of_spanFinrank_ge hI hindep hmu,
    fun hstrong ↦ free_of_isStronglyIndependentIdeal_of_spanFinrank_ge hI hstrong hmu⟩

/-- Sequence form of the freeness and complete-intersection criterion: if `x : Fin n → A` lies in
`maximalIdeal A`, is $M$-independent for a nonzero finitely generated `A`-module `M`, and
`(maximalIdeal A).spanFinrank ≤ n`, then `n = (maximalIdeal A).spanFinrank`, `A ⧸ J_x` is a
zero-dimensional complete intersection, `M ⧸ J_x M` and `M ⧸ J_x^2 M` are free over `A ⧸ J_x` and
`A ⧸ J_x^2`, and strong $M$-independence of `x` implies freeness of `M` over `A`. -/
theorem freeness_criterion_of_isIndependentSeq {n : ℕ} {x : Fin n → A}
    (hxm : ∀ i, x i ∈ maximalIdeal A) (hx : IsIndependentSeq M x)
    (hn : (maximalIdeal A).spanFinrank ≤ n) :
    let I := Ideal.span (Set.range x)
    have hI : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
    n = (maximalIdeal A).spanFinrank ∧ I.spanFinrank = n ∧
      @IsCompleteIntersection (A ⧸ I) _ (IsLocalRing.isLocalRing_quotient hI) ∧
      ringKrullDim (A ⧸ I) = 0 ∧ Module.Free (A ⧸ I) (M ⧸ (I • (⊤ : Submodule A M))) ∧
      Module.Free (A ⧸ (I ^ 2)) (M ⧸ ((I ^ 2) • (⊤ : Submodule A M))) ∧
      (IsStronglyIndependentSeq M x → Module.Free A M) := by
  dsimp only; set I := Ideal.span (Set.range x)
  have hI : I ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
  have hspan_n : I.spanFinrank = n := spanFinrank_eq_of_isIndependentSeq hxm hx
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    freeness_criterion_of_isIndependentIdeal hI (hx.isIndependentIdeal hxm) (hspan_n ▸ hn)
  exact ⟨hspan_n.symm.trans h1, hspan_n, h2, h3, h4, h5,
    fun hstrong ↦ h6 (isStronglyIndependentSeq_iff.mp hstrong)⟩

end MaximalIdealCriterion

/-! ### 2. Faithfulness of M / J_x M when J_u = m_A and faithful-module counterexample -/

section AnnihilatorAndFaithfulCounterexample

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module and
`x : Fin n → A` is $M$-independent in `maximalIdeal A` with `(maximalIdeal A).spanFinrank ≤ n`,
then `Module.annihilator A (M ⧸ J_x M) = J_x`. -/
theorem annihilator_quotient_span_eq_of_isIndependentSeq {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] {n : ℕ} {x : Fin n → A} (hxm : ∀ i, x i ∈ maximalIdeal A)
    (hx : IsIndependentSeq M x) (hn : (maximalIdeal A).spanFinrank ≤ n) :
    Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x) := by
  set Jx := Ideal.span (Set.range x); set M₀ := M ⧸ (Jx • (⊤ : Submodule A M))
  have hJx : Jx ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
  have _ : Module.Free (A ⧸ Jx) M₀ :=
    (freeness_criterion_of_isIndependentSeq hxm hx hn).2.2.2.2.1
  have hne_top : Jx • (⊤ : Submodule A M) ≠ ⊤ := fun htop ↦ by
    have hm_top : maximalIdeal A • (⊤ : Submodule A M) = ⊤ :=
      top_unique (htop.symm.le.trans (Submodule.smul_mono hJx le_rfl))
    exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson (maximalIdeal A)
      (⊤ : Submodule A M) Module.Finite.fg_top hm_top.symm.le (ringJacobson_eq_maximalIdeal A).ge)
  have _ : Nontrivial M₀ := Submodule.Quotient.nontrivial_iff.mpr hne_top
  let b := Module.Free.chooseBasis (A ⧸ Jx) M₀
  obtain ⟨i₀⟩ : Nonempty (Module.Free.ChooseBasisIndex (A ⧸ Jx) M₀) := by
    by_contra! hempty; obtain ⟨m₁, m₂, hm₁₂⟩ := exists_pair_ne M₀
    exact hm₁₂ (b.repr.injective (Subsingleton.elim _ _))
  refine le_antisymm (fun r hr ↦ ?_) fun r hr ↦ Module.mem_annihilator.mpr fun q ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have h0 : (Ideal.Quotient.mk Jx r) • b i₀ = 0 := Module.mem_annihilator.mp hr (b i₀)
  have hq0 : Ideal.Quotient.mk Jx r = 0 := by
    have hc := congrArg (fun w ↦ b.repr w i₀) h0
    rwa [LinearEquiv.map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at hc
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq0

/-- Over a Noetherian local ring `A`, if `M` is a nonzero finitely generated `A`-module,
`J_x ≤ J_u` for `x u : Fin n → A` with `J_u = maximalIdeal A`, and `x` is $M$-independent, then
`Module.annihilator A (M ⧸ J_x M) = J_x`. -/
theorem annihilator_quotient_span_eq_of_span_eq_maximalIdeal {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Nontrivial M] {n : ℕ} {x u : Fin n → A}
    (hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u))
    (hu : Ideal.span (Set.range u) = maximalIdeal A) (hx : IsIndependentSeq M x) :
    Module.annihilator A (M ⧸ (Ideal.span (Set.range x) • (⊤ : Submodule A M))) =
      Ideal.span (Set.range x) := by
  have hxm : ∀ i, x i ∈ maximalIdeal A := fun i ↦
    hu ▸ hle (Ideal.subset_span (Set.mem_range_self i))
  have hn : (maximalIdeal A).spanFinrank ≤ n := by
    rw [← hu, ← Ideal.submodule_span_eq, show Set.range u = u '' Set.univ from Set.image_univ.symm]
    exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)).trans
      ((Set.ncard_image_le (Set.finite_univ (α := Fin n))).trans (by simp))
  exact annihilator_quotient_span_eq_of_isIndependentSeq hxm hx hn

/-- Three-dimensional local Artin `ℚ`-algebra `ℚ ⊕ (ℚ × ℚ)` with square-zero radical `(e₀, e₁)`. -/
abbrev DualPairArtinRing : Type := TrivSqZeroExt ℚ (ℚ × ℚ)

private def dualPairLinearEquiv : DualPairArtinRing ≃ₗ[ℚ] ℚ × (ℚ × ℚ) where
  toFun z := (z.fst, z.snd)
  invFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  left_inv z := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' z₁ z₂ := by ext <;> simp
  map_smul' c z := by ext <;> simp

private local instance instFiniteDualPairArtinRing : Module.Finite ℚ DualPairArtinRing :=
  Module.Finite.equiv dualPairLinearEquiv.symm

/-- `DualPairArtinRing` is an Artinian commutative ring. -/
scoped instance instIsArtinianRingDualPairArtinRing : IsArtinianRing DualPairArtinRing :=
  isArtinian_of_tower ℚ inferInstance

/-- `DualPairArtinRing` is a Noetherian commutative ring. -/
scoped instance instIsNoetherianRingDualPairArtinRing : IsNoetherianRing DualPairArtinRing :=
  inferInstance

/-- `DualPairArtinRing` is a commutative local ring. -/
scoped instance instIsLocalRingDualPairArtinRing : IsLocalRing DualPairArtinRing := by
  have hnil : ∀ z : DualPairArtinRing, z.fst = 0 → IsNilpotent z := fun z hz ↦
    ⟨2, by ext <;> simp [sq, hz]⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun z ↦ ?_
  by_cases hz : z.fst = 0
  · exact Or.inr (hnil z hz).isUnit_one_sub
  · have hu : IsUnit (1 - (1 - TrivSqZeroExt.inl z.fst⁻¹ * z)) :=
      (hnil _ (by simp [hz])).isUnit_one_sub
    rw [sub_sub_cancel] at hu; exact Or.inl (isUnit_of_mul_isUnit_right hu)

/-- First square-zero generator `e₀ = inr (1, 0)` of `DualPairArtinRing`. -/
def dualPairGen0 : DualPairArtinRing := TrivSqZeroExt.inr (1, 0)

/-- Explicit formula for `dualPairGen0`. -/
theorem dualPairGen0_def : dualPairGen0 = TrivSqZeroExt.inr (1, 0) := by rfl

/-- Second square-zero generator `e₁ = inr (0, 1)` of `DualPairArtinRing`. -/
def dualPairGen1 : DualPairArtinRing := TrivSqZeroExt.inr (0, 1)

/-- Explicit formula for `dualPairGen1`. -/
theorem dualPairGen1_def : dualPairGen1 = TrivSqZeroExt.inr (0, 1) := by rfl

/-- Faithful finitely generated `DualPairArtinRing`-module
`M = (A ⧸ Ideal.span {e₀}) × (A ⧸ Ideal.span {e₁})`. -/
abbrev DualPairFaithfulModule : Type :=
  (DualPairArtinRing ⧸ Ideal.span {dualPairGen0}) × (DualPairArtinRing ⧸ Ideal.span {dualPairGen1})

private theorem mem_span_dualPairGen0_iff (z : DualPairArtinRing) :
    z ∈ Ideal.span {dualPairGen0} ↔ z.fst = 0 ∧ z.snd.2 = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp [dualPairGen0],
    fun ⟨hfst, hsnd2⟩ ↦ ⟨TrivSqZeroExt.inl z.snd.1, ?_⟩⟩
  ext <;> simp [dualPairGen0, hfst, hsnd2]

private theorem mem_span_dualPairGen1_iff (z : DualPairArtinRing) :
    z ∈ Ideal.span {dualPairGen1} ↔ z.fst = 0 ∧ z.snd.1 = 0 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp [dualPairGen1],
    fun ⟨hfst, hsnd1⟩ ↦ ⟨TrivSqZeroExt.inl z.snd.2, ?_⟩⟩
  ext <;> simp [dualPairGen1, hfst, hsnd1]

private theorem mem_span_dualPairSum_iff (z : DualPairArtinRing) :
    z ∈ Ideal.span {dualPairGen0 + dualPairGen1} ↔ z.fst = 0 ∧ z.snd.1 = z.snd.2 := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ by subst hc; simp [dualPairGen0, dualPairGen1],
    fun ⟨hfst, heq⟩ ↦ ⟨TrivSqZeroExt.inl z.snd.1, ?_⟩⟩
  ext <;> simp [dualPairGen0, dualPairGen1, hfst, heq]

/-- Over the Noetherian local Artin ring `DualPairArtinRing`, the finitely generated nontrivial
module `DualPairFaithfulModule` is faithful (`Module.annihilator A M = ⊥`) and `x = ![e₀ + e₁]` in
`maximalIdeal A` is $M$-independent (`x = x ᵥ* 1`), yet `x` is not $A$-independent,
`Module.annihilator A (M ⧸ J_x M) ≠ J_x`, and
`(J_x : (J_x + (det W))) ≠ Module.annihilator A (M ⧸ J_x M)`. -/
theorem faithful_module_not_isIndependentSeq_ring_counterexample :
    let A := DualPairArtinRing
    let M := DualPairFaithfulModule
    let x : Fin 1 → A := ![dualPairGen0 + dualPairGen1]
    let W : Matrix (Fin 1) (Fin 1) A := 1
    let Jx := Ideal.span (Set.range x)
    Module.Finite A M ∧ Nontrivial M ∧ Module.annihilator A M = ⊥ ∧
      (∀ i, x i ∈ maximalIdeal A) ∧ x = x ᵥ* W ∧ IsIndependentSeq M x ∧ ¬ IsIndependentSeq A x ∧
      Module.annihilator A (M ⧸ (Jx • (⊤ : Submodule A M))) ≠ Jx ∧
      Jx.colon ((Jx ⊔ Ideal.span {W.det} : Ideal A) : Set A) ≠
        Module.annihilator A (M ⧸ (Jx • (⊤ : Submodule A M))) := by
  dsimp only
  set x : Fin 1 → DualPairArtinRing := ![dualPairGen0 + dualPairGen1]
  set W : Matrix (Fin 1) (Fin 1) DualPairArtinRing := 1
  set Jx : Ideal DualPairArtinRing := Ideal.span (Set.range x)
  have hJx_eq : Jx = Ideal.span {dualPairGen0 + dualPairGen1} := by
    change Ideal.span (Set.range ![dualPairGen0 + dualPairGen1]) = _; congr 1; ext z; simp
  have hNontriv : Nontrivial DualPairFaithfulModule := ⟨⟨(1, 0), (0, 0), fun h ↦
    one_ne_zero (α := ℚ) <| ((mem_span_dualPairGen0_iff 1).mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (Prod.ext_iff.mp h).1)).1⟩⟩
  have hann_bot : Module.annihilator DualPairArtinRing DualPairFaithfulModule = ⊥ :=
    eq_bot_iff.mpr fun r hr ↦ by
      have h0 := Module.mem_annihilator.mp hr (1, 1); rw [Prod.smul_mk] at h0
      have hr0 : r ∈ Ideal.span {dualPairGen0} := by
        have h01 := (Prod.ext_iff.mp h0).1; dsimp only [Prod.fst_zero] at h01
        rwa [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at h01
      have hr1 : r ∈ Ideal.span {dualPairGen1} := by
        have h02 := (Prod.ext_iff.mp h0).2; dsimp only [Prod.snd_zero] at h02
        rwa [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem] at h02
      obtain ⟨hfst, hsnd2⟩ := (mem_span_dualPairGen0_iff r).mp hr0
      obtain ⟨_, hsnd1⟩ := (mem_span_dualPairGen1_iff r).mp hr1
      rw [Ideal.mem_bot]; ext <;> assumption
  have hxm : ∀ i, x i ∈ maximalIdeal DualPairArtinRing := fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [mem_maximalIdeal, mem_nonunits_iff]
    refine IsNilpotent.not_isUnit ⟨2, ?_⟩
    have hx0 : x 0 = TrivSqZeroExt.inr (1, 1) := by ext <;> simp [x, dualPairGen0, dualPairGen1]
    rw [sq, hx0, TrivSqZeroExt.inr_mul_inr]
  have hx_M : IsIndependentSeq DualPairFaithfulModule x := by
    rw [isIndependentSeq_iff]; intro m hm i; obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, x] at hm
    obtain ⟨a₀, ha₀⟩ := Ideal.Quotient.mk_surjective (m 0).1
    obtain ⟨a₁, ha₁⟩ := Ideal.Quotient.mk_surjective (m 0).2
    have hm_pair : m 0 = (Ideal.Quotient.mk _ a₀, Ideal.Quotient.mk _ a₁) :=
      Prod.ext ha₀.symm ha₁.symm
    rw [hm_pair, Prod.smul_mk] at hm; rw [hm_pair]
    have ha₀_fst : a₀.fst = 0 := by
      have hmul0 : (dualPairGen0 + dualPairGen1) * a₀ ∈ Ideal.span {dualPairGen0} := by
        have hm1 := (Prod.ext_iff.mp hm).1; dsimp only [Prod.fst_zero] at hm1
        rwa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem] at hm1
      simpa [dualPairGen0, dualPairGen1] using ((mem_span_dualPairGen0_iff _).mp hmul0).2
    have ha₁_fst : a₁.fst = 0 := by
      have hmul1 : (dualPairGen0 + dualPairGen1) * a₁ ∈ Ideal.span {dualPairGen1} := by
        have hm2 := (Prod.ext_iff.mp hm).2; dsimp only [Prod.snd_zero] at hm2
        rwa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem] at hm2
      simpa [dualPairGen0, dualPairGen1] using ((mem_span_dualPairGen1_iff _).mp hmul1).2
    have hq₀ : Ideal.Quotient.mk (Ideal.span {dualPairGen0}) a₀ = (dualPairGen0 + dualPairGen1) •
        Ideal.Quotient.mk (Ideal.span {dualPairGen0}) (TrivSqZeroExt.inl a₀.snd.2) := by
      symm; rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq,
        mem_span_dualPairGen0_iff]; simp [dualPairGen0, dualPairGen1, ha₀_fst]
    have hq₁ : Ideal.Quotient.mk (Ideal.span {dualPairGen1}) a₁ = (dualPairGen0 + dualPairGen1) •
        Ideal.Quotient.mk (Ideal.span {dualPairGen1}) (TrivSqZeroExt.inl a₁.snd.1) := by
      symm; rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq,
        mem_span_dualPairGen1_iff]; simp [dualPairGen0, dualPairGen1, ha₁_fst]
    rw [hq₀, hq₁, ← Prod.smul_mk]; change _ ∈ Jx • ⊤; rw [hJx_eq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have hnot_A : ¬ IsIndependentSeq DualPairArtinRing x := fun hA ↦ by
    have hrel : ∑ i : Fin 1, x i • (fun _ ↦ dualPairGen0 - dualPairGen1) i = 0 := by
      have hsum : x 0 = TrivSqZeroExt.inr (1, 1) := by ext <;> simp [x, dualPairGen0, dualPairGen1]
      have hdiff : dualPairGen0 - dualPairGen1 = TrivSqZeroExt.inr (1, -1) := by
        ext <;> simp [dualPairGen0, dualPairGen1]
      rw [Fin.sum_univ_one, smul_eq_mul, hsum, hdiff, TrivSqZeroExt.inr_mul_inr]
    have hmem : dualPairGen0 - dualPairGen1 ∈
        Jx • (⊤ : Submodule DualPairArtinRing DualPairArtinRing) :=
      isIndependentSeq_iff.mp hA _ hrel 0
    rw [hJx_eq, Ideal.smul_eq_mul, Ideal.mul_top] at hmem
    have heq := ((mem_span_dualPairSum_iff (dualPairGen0 - dualPairGen1)).mp hmem).2
    simp [dualPairGen0, dualPairGen1] at heq; norm_num at heq
  have he0_ann : dualPairGen0 ∈
      Module.annihilator DualPairArtinRing
        (DualPairFaithfulModule ⧸
          (Jx • (⊤ : Submodule DualPairArtinRing DualPairFaithfulModule))) := by
    rw [Module.mem_annihilator]; intro q
    obtain ⟨⟨q₀, q₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective q₀
    obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJx_eq]
    have heq : dualPairGen0 • (Ideal.Quotient.mk (Ideal.span {dualPairGen0}) a₀,
          Ideal.Quotient.mk (Ideal.span {dualPairGen1}) a₁) =
        (dualPairGen0 + dualPairGen1) • (0, Ideal.Quotient.mk (Ideal.span {dualPairGen1}) a₁) := by
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero]; apply Prod.ext
      · dsimp only
        rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · dsimp only
        rw [Algebra.smul_def, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, ← map_mul,
          Ideal.Quotient.eq, mem_span_dualPairGen1_iff]
        simp [dualPairGen0, dualPairGen1]
    rw [heq]; exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  have hann_ne : Module.annihilator DualPairArtinRing
      (DualPairFaithfulModule ⧸
        (Jx • (⊤ : Submodule DualPairArtinRing DualPairFaithfulModule))) ≠ Jx := fun heq ↦ by
    have hmem : dualPairGen0 ∈ Ideal.span {dualPairGen0 + dualPairGen1} :=
      hJx_eq ▸ heq ▸ he0_ann
    have h := ((mem_span_dualPairSum_iff dualPairGen0).mp hmem).2
    simp [dualPairGen0] at h
  have hcolon_eq :
      Jx.colon ((Jx ⊔ Ideal.span {W.det} : Ideal DualPairArtinRing) : Set DualPairArtinRing) =
        Jx := by
    rw [show W.det = 1 from Matrix.det_one, Ideal.span_singleton_one, sup_top_eq]; ext r; simp
  exact ⟨inferInstance, hNontriv, hann_bot, hxm, (Matrix.vecMul_one x).symm, hx_M, hnot_A,
    hann_ne, fun h ↦ hann_ne (h.symm.trans hcolon_eq)⟩

end AnnihilatorAndFaithfulCounterexample

/-! ### 3. Freeness criteria via sequences of length edim(A) -/

section EmbeddingDimensionCriteria

/-- Over a Noetherian local ring `A`, `M ⧸ 𝔪_A^2 M` is free over `A ⧸ 𝔪_A^2` if and only if
there exists an $M$-independent sequence of length `(maximalIdeal A).spanFinrank` in
`maximalIdeal A`. -/
theorem free_quotient_maximalIdeal_sq_iff_exists_isIndependentSeq {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] :
    Module.Free (A ⧸ (maximalIdeal A ^ 2))
        (M ⧸ ((maximalIdeal A ^ 2) • (⊤ : Submodule A M))) ↔
      ∃ x : Fin (maximalIdeal A).spanFinrank → A,
        (∀ i, x i ∈ maximalIdeal A) ∧ IsIndependentSeq M x := by
  obtain ⟨u, hu⟩ := exists_minimal_generating_tuple (maximalIdeal A).fg_of_isNoetherianRing
  refine ⟨fun hfree ↦ ⟨u, fun i ↦ hu ▸ Ideal.subset_span (Set.mem_range_self i),
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hu rfl).mpr
      (isIndependentIdeal_maximalIdeal_of_free_quotient_sq hfree)⟩, ?_⟩
  rintro ⟨x, hxm, hx⟩
  have hle : Ideal.span (Set.range x) ≤ Ideal.span (Set.range u) := by
    rw [hu]; exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hxm)
  have hm_indep : IsIndependentIdeal M (maximalIdeal A) :=
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hu rfl).mp (hx.of_span_le hle)
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field (maximalIdeal A)
  exact free_quotient_sq_of_isIndependentIdeal le_rfl inferInstance hm_indep

/-- Over a Noetherian local ring `A`, a finitely generated `A`-module `M` is free over `A` if and
only if there exists a strongly $M$-independent ideal `I ≤ maximalIdeal A` with
`(maximalIdeal A).spanFinrank ≤ I.spanFinrank`. -/
theorem free_iff_exists_isStronglyIndependentIdeal {A M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Free A M ↔
      ∃ I : Ideal A, I ≤ maximalIdeal A ∧
        (maximalIdeal A).spanFinrank ≤ I.spanFinrank ∧ IsStronglyIndependentIdeal M I := by
  refine ⟨fun _ ↦ ⟨maximalIdeal A, le_rfl, le_rfl, isStronglyIndependentIdeal_maximalIdeal_of_free⟩,
    ?_⟩
  rintro ⟨I, hI, hmu, hstrong⟩
  rcases subsingleton_or_nontrivial M with _ | _
  · exact Module.Free.of_subsingleton A M
  · exact free_of_isStronglyIndependentIdeal_of_spanFinrank_ge hI hstrong hmu

/-- Over a Noetherian local ring `A`, a finitely generated `A`-module `M` is free over `A` if and
only if there exists a sequence of length `(maximalIdeal A).spanFinrank` in `maximalIdeal A` that
is both $M$-independent and strongly $M$-independent. -/
theorem free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq {A M : Type*} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Free A M ↔
      ∃ x : Fin (maximalIdeal A).spanFinrank → A,
        (∀ i, x i ∈ maximalIdeal A) ∧ IsIndependentSeq M x ∧ IsStronglyIndependentSeq M x := by
  obtain ⟨u, hu⟩ := exists_minimal_generating_tuple (maximalIdeal A).fg_of_isNoetherianRing
  constructor
  · intro _
    have hstrong : IsStronglyIndependentIdeal M (maximalIdeal A) :=
      isStronglyIndependentIdeal_maximalIdeal_of_free
    exact ⟨u, fun i ↦ hu ▸ Ideal.subset_span (Set.mem_range_self i),
      (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hu rfl).mpr
        hstrong.isIndependentIdeal,
      by rw [isStronglyIndependentSeq_iff, hu]; exact hstrong⟩
  · rintro ⟨x, hxm, hx, hstrong⟩
    rcases subsingleton_or_nontrivial M with _ | _
    · exact Module.Free.of_subsingleton A M
    · exact (freeness_criterion_of_isIndependentSeq hxm hx le_rfl).2.2.2.2.2.2 hstrong

/-- Over `A = MvPowerSeries (Fin 2) ℚ` (`(maximalIdeal A).spanFinrank = 2`) with
`M = A ⧸ Ideal.span {X 1}`, the repeated sequence `x = ![X 0, X 0]` in `maximalIdeal A` satisfies
`IsStronglyIndependentSeq M x` without `IsIndependentSeq M x`, and `M` is not free over `A`. -/
theorem not_free_despite_isStronglyIndependentSeq_of_nonminimal :
    let A := MvPowerSeries (Fin 2) ℚ
    let M := A ⧸ Ideal.span {(MvPowerSeries.X 1 : A)}
    let x : Fin 2 → A := ![MvPowerSeries.X 0, MvPowerSeries.X 0]
    (maximalIdeal A).spanFinrank = 2 ∧ Module.Finite A M ∧ Nontrivial M ∧
      (∀ i : Fin 2, x i ∈ maximalIdeal A) ∧ IsStronglyIndependentSeq M x ∧ ¬ Module.Free A M := by
  dsimp only
  let I₁ : Ideal (MvPowerSeries (Fin 2) ℚ) :=
    Ideal.span {(MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}
  have hed : (maximalIdeal (MvPowerSeries (Fin 2) ℚ)).spanFinrank = 2 := by
    have hdim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := MvPowerSeries (Fin 2) ℚ)
    rw [MvPowerSeries.ringKrullDim_fin_of_field ℚ 2] at hdim; exact_mod_cast hdim
  have hI₁_le : I₁ ≤ maximalIdeal (MvPowerSeries (Fin 2) ℚ) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (MvPowerSeries.X_mem_maximalIdeal ℚ 1)
  have _ : Nontrivial (MvPowerSeries (Fin 2) ℚ ⧸ I₁) :=
    IsLocalRing.nontrivial_quotient_of_le_maximalIdeal hI₁_le
  have hxm : ∀ i : Fin 2,
      (![MvPowerSeries.X 0, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) ℚ) i ∈
        maximalIdeal (MvPowerSeries (Fin 2) ℚ) :=
    fun i ↦ by fin_cases i <;> exact MvPowerSeries.X_mem_maximalIdeal ℚ 0
  have hx0_reg : IsSMulRegular (MvPowerSeries (Fin 2) ℚ ⧸ I₁)
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) := by
    intro q₁ q₂ hq
    obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective q₁
    obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective q₂
    have hmem : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * (f₁ - f₂) ∈ I₁ := by
      change Ideal.Quotient.mk I₁ (MvPowerSeries.X 0 * f₁) =
        Ideal.Quotient.mk I₁ (MvPowerSeries.X 0 * f₂) at hq
      rw [mul_sub]; exact Ideal.Quotient.eq.mp hq
    exact Ideal.Quotient.eq.mpr (((MvPowerSeries.isPrime_span_X ℚ 1).mem_or_mem hmem).resolve_left
      (MvPowerSeries.X_notMem_span_X_of_ne (by decide)))
  have hx0_ne_top : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) •
      (⊤ : Submodule (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ ⧸ I₁)) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : MvPowerSeries (Fin 2) ℚ ⧸ I₁) ∈ (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) •
        (⊤ : Submodule (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ ⧸ I₁)) := by
      rw [htop]; exact Submodule.mem_top
    obtain ⟨q, -, hq⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hsub : (1 : MvPowerSeries (Fin 2) ℚ) - MvPowerSeries.X 0 * g ∈ I₁ := by
      change Ideal.Quotient.mk I₁ (MvPowerSeries.X 0 * g) = Ideal.Quotient.mk I₁ 1 at hq
      exact Ideal.Quotient.eq.mp hq.symm
    have h1_mem : (1 : MvPowerSeries (Fin 2) ℚ) ∈ maximalIdeal (MvPowerSeries (Fin 2) ℚ) := by
      rw [show (1 : MvPowerSeries (Fin 2) ℚ) = (1 - MvPowerSeries.X 0 * g) +
        MvPowerSeries.X 0 * g by ring]
      exact add_mem (hI₁_le hsub)
        (Ideal.mul_mem_right g _ (MvPowerSeries.X_mem_maximalIdeal ℚ 0))
    exact (maximalIdeal.isMaximal _).ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
  have hreg_seq : RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) ℚ ⧸ I₁)
      (List.ofFn ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)]) := by
    change RingTheory.Sequence.IsRegular (MvPowerSeries (Fin 2) ℚ ⧸ I₁)
      [(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)]
    rw [RingTheory.Sequence.isRegular_cons_iff]
    have _ : Nontrivial (QuotSMulTop (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)
        (MvPowerSeries (Fin 2) ℚ ⧸ I₁)) :=
      Submodule.Quotient.nontrivial_iff.mpr hx0_ne_top
    exact ⟨hx0_reg, RingTheory.Sequence.IsRegular.nil (MvPowerSeries (Fin 2) ℚ) _⟩
  have hrange_eq : Set.range
      (![MvPowerSeries.X 0, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) ℚ) =
      Set.range ![(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ)] := by
    ext a; simp
  have hstrong_x : IsStronglyIndependentSeq (MvPowerSeries (Fin 2) ℚ ⧸ I₁)
      (![MvPowerSeries.X 0, MvPowerSeries.X 0] : Fin 2 → MvPowerSeries (Fin 2) ℚ) := by
    rw [isStronglyIndependentSeq_iff, hrange_eq, ← isStronglyIndependentSeq_iff]
    exact isStronglyIndependentSeq_of_isRegular hreg_seq
  have hnot_free : ¬ Module.Free (MvPowerSeries (Fin 2) ℚ) (MvPowerSeries (Fin 2) ℚ ⧸ I₁) :=
    fun hfree ↦ by
      let b := @Module.Free.chooseBasis (MvPowerSeries (Fin 2) ℚ)
        (MvPowerSeries (Fin 2) ℚ ⧸ I₁) _ _ _ hfree
      have h1_ne : b.repr (1 : MvPowerSeries (Fin 2) ℚ ⧸ I₁) ≠ 0 := fun h0 ↦
        one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
      obtain ⟨i₀, _⟩ := Finsupp.support_nonempty_iff.mpr h1_ne
      have hann : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) • b i₀ = 0 := by
        obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (b i₀)
        rw [← hg, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
          Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right g I₁ (Ideal.mem_span_singleton_self _)
      have hx1_zero : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) = 0 := by
        simpa [LinearEquiv.map_smul, Module.Basis.repr_self] using
          congrArg (fun w ↦ b.repr w i₀) hann
      exact (MvPowerSeries.prime_X ℚ (1 : Fin 2)).ne_zero hx1_zero
  exact ⟨hed, inferInstance, inferInstance, hxm, hstrong_x, hnot_free⟩

end EmbeddingDimensionCriteria

/-! ### 4. Proof of de Smit's conjecture via strong M-independence -/

section DeSmitConjecture

private theorem isIndependentSeq_of_flat {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    [Module.Flat A N] {n : ℕ} {x : Fin n → A} (hx : IsIndependentSeq A x) :
    IsIndependentSeq N x := by
  rw [isIndependentSeq_iff]; intro m hm i
  obtain ⟨_, a, y, hay, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hm
  rw [hay i]; refine sum_mem fun j _ ↦ Submodule.smul_mem_smul ?_ Submodule.mem_top
  simpa [Ideal.smul_eq_mul, Ideal.mul_top] using
    isIndependentSeq_iff.mp hx (fun r ↦ a r j) (hfa j) i

/-- Along any flat local algebra `A → B` of Noetherian local rings,
`(maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank`. -/
theorem spanFinrank_maximalIdeal_le_of_flat_localAlgebra {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    (maximalIdeal A).spanFinrank ≤ (maximalIdeal B).spanFinrank := by
  obtain ⟨x, hx⟩ := exists_minimal_generating_tuple (maximalIdeal A).fg_of_isNoetherianRing
  have hx_A : IsIndependentSeq A x :=
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hx rfl).mpr
      (isStronglyIndependentIdeal_maximalIdeal_of_free (A := A) (M := A)).isIndependentIdeal
  have hx_B : IsIndependentSeq (A := B) B (algebraMap A B ∘ x) :=
    (isIndependentSeq_algebraMap_comp_iff (A := A) (B := B) B x).mp (isIndependentSeq_of_flat hx_A)
  have hxm_B : ∀ i, (algebraMap A B ∘ x) i ∈ maximalIdeal B := fun i ↦
    map_maximalIdeal_le (algebraMap A B)
      (Ideal.mem_map_of_mem _ (hx.le (Ideal.subset_span (Set.mem_range_self i))))
  by_contra! hlt
  have heq := (freeness_criterion_of_isIndependentSeq (M := B) hxm_B hx_B hlt.le).1; omega

/-- De Smit's freeness theorem (algebra form): for a flat local algebra `A → B` of Noetherian local
rings with `(maximalIdeal B).spanFinrank ≤ (maximalIdeal A).spanFinrank` and a finitely generated
`B`-module `M` that is `A`-free, `M` is `B`-free and
`(maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank`. -/
theorem deSmit_free_and_spanFinrank_eq {A B M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] [AddCommGroup M] [Module A M] [Module B M]
    [IsScalarTower A B M] [Module.Finite B M] [Module.Free A M]
    (hedim : (maximalIdeal B).spanFinrank ≤ (maximalIdeal A).spanFinrank) :
    Module.Free B M ∧ (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank := by
  have hedim_eq : (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank :=
    le_antisymm (spanFinrank_maximalIdeal_le_of_flat_localAlgebra (A := A) (B := B)) hedim
  refine ⟨?_, hedim_eq⟩
  obtain ⟨x, hx⟩ := exists_minimal_generating_tuple (maximalIdeal A).fg_of_isNoetherianRing
  have hstrong_m : IsStronglyIndependentIdeal (A := A) M (maximalIdeal A) :=
    isStronglyIndependentIdeal_maximalIdeal_of_free
  have hx_indep_A : IsIndependentSeq (A := A) M x :=
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hx rfl).mpr
      hstrong_m.isIndependentIdeal
  have hx_strong_A : IsStronglyIndependentSeq (A := A) M x := by
    rw [isStronglyIndependentSeq_iff, hx]; exact hstrong_m
  let e : Fin (maximalIdeal B).spanFinrank ≃ Fin (maximalIdeal A).spanFinrank :=
    finCongr hedim_eq.symm
  let y : Fin (maximalIdeal B).spanFinrank → B := (algebraMap A B ∘ x) ∘ e
  have hym : ∀ j, y j ∈ maximalIdeal B := fun j ↦
    map_maximalIdeal_le (algebraMap A B)
      (Ideal.mem_map_of_mem _ (hx.le (Ideal.subset_span (Set.mem_range_self (e j)))))
  have hy_indep : IsIndependentSeq (A := B) M y :=
    (isIndependentSeq_comp_equiv_iff e _).mpr
      ((isIndependentSeq_algebraMap_comp_iff (A := A) (B := B) M x).mp hx_indep_A)
  have hy_strong : IsStronglyIndependentSeq (A := B) M y := by
    have hrange : Set.range y = Set.range (algebraMap A B ∘ x) := by
      ext b; simp [y, e.surjective.exists]
    rw [isStronglyIndependentSeq_iff, hrange, ← isStronglyIndependentSeq_iff]
    exact (isStronglyIndependentSeq_algebraMap_comp_iff (A := A) (B := B) M x).mp hx_strong_A
  exact free_iff_exists_isIndependentSeq_and_isStronglyIndependentSeq.mpr
    ⟨y, hym, hy_indep, hy_strong⟩

/-- De Smit's freeness theorem (ring-homomorphism form): for a flat local morphism `φ : A →+* B` of
Noetherian local rings with `(maximalIdeal B).spanFinrank ≤ (maximalIdeal A).spanFinrank` and a
finitely generated `B`-module `M` with compatible `A`-action `φ a • m = a • m` that is `A`-free,
`M` is `B`-free and `(maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank`. -/
theorem deSmit_free_and_spanFinrank_eq_of_ringHom {A B M : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [CommRing B] [IsLocalRing B] [IsNoetherianRing B] (φ : A →+* B)
    [IsLocalHom φ] (hflat : φ.Flat) [AddCommGroup M] [Module A M] [Module B M]
    (hsmul : ∀ (a : A) (m : M), φ a • m = a • m) [Module.Finite B M] [Module.Free A M]
    (hedim : (maximalIdeal B).spanFinrank ≤ (maximalIdeal A).spanFinrank) :
    Module.Free B M ∧ (maximalIdeal A).spanFinrank = (maximalIdeal B).spanFinrank := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : Module.Flat A B := hflat
  have _ : IsLocalHom (algebraMap A B) := ‹IsLocalHom φ›
  have _ : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul hsmul
  exact deSmit_free_and_spanFinrank_eq hedim

end DeSmitConjecture

/-! ### 5. Cusp power series quotient k[[x, y]] / (x^2 - y^3) -/

section CuspPowerSeriesExample

/-- The cusp relation ideal `(X₀² - X₁³)` in `MvPowerSeries (Fin 2) k`. -/
noncomputable def cuspPowerSeriesIdeal (k : Type*) [Field k] : Ideal (MvPowerSeries (Fin 2) k) :=
  Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 1 ^ 3}

/-- Explicit formula for `cuspPowerSeriesIdeal`. -/
theorem cuspPowerSeriesIdeal_def (k : Type*) [Field k] :
    cuspPowerSeriesIdeal k =
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 1 ^ 3} := by
  rfl

/-- The formal cusp power series quotient ring `A = k⟦x, y⟧ ⧸ (x² - y³)`. -/
abbrev CuspPowerSeriesQuotient (k : Type*) [Field k] : Type _ :=
  MvPowerSeries (Fin 2) k ⧸ cuspPowerSeriesIdeal k

/-- Residue class `x` of `MvPowerSeries.X 0` in `CuspPowerSeriesQuotient k`. -/
noncomputable def cuspCoordX (k : Type*) [Field k] : CuspPowerSeriesQuotient k :=
  Ideal.Quotient.mk (cuspPowerSeriesIdeal k) (MvPowerSeries.X 0)

/-- Explicit formula for `cuspCoordX`. -/
theorem cuspCoordX_def (k : Type*) [Field k] :
    cuspCoordX k = Ideal.Quotient.mk (cuspPowerSeriesIdeal k) (MvPowerSeries.X 0) := by rfl

/-- Residue class `y` of `MvPowerSeries.X 1` in `CuspPowerSeriesQuotient k`. -/
noncomputable def cuspCoordY (k : Type*) [Field k] : CuspPowerSeriesQuotient k :=
  Ideal.Quotient.mk (cuspPowerSeriesIdeal k) (MvPowerSeries.X 1)

/-- Explicit formula for `cuspCoordY`. -/
theorem cuspCoordY_def (k : Type*) [Field k] :
    cuspCoordY k = Ideal.Quotient.mk (cuspPowerSeriesIdeal k) (MvPowerSeries.X 1) := by rfl

/-- The quotient `CuspPowerSeriesQuotient k`-module `M = A ⧸ Ideal.span {cuspCoordX k}`. -/
abbrev CuspQuotientModule (k : Type*) [Field k] : Type _ :=
  CuspPowerSeriesQuotient k ⧸ Ideal.span {cuspCoordX k}

private theorem cuspPowerSeriesIdeal_le_maximalIdeal_sq (k : Type*) [Field k] :
    cuspPowerSeriesIdeal k ≤ maximalIdeal (MvPowerSeries (Fin 2) k) ^ 2 := by
  rw [cuspPowerSeriesIdeal, Ideal.span_singleton_le_iff_mem]
  refine sub_mem (Ideal.pow_mem_pow (MvPowerSeries.X_mem_maximalIdeal k 0) 2) ?_
  rw [show (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 3 =
    MvPowerSeries.X 1 * MvPowerSeries.X 1 ^ 2 by ring]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (MvPowerSeries.X_mem_maximalIdeal k 1) 2)

/-- `CuspPowerSeriesQuotient k` is a commutative local ring. -/
scoped instance instIsLocalRingCuspPowerSeriesQuotient (k : Type*) [Field k] :
    IsLocalRing (CuspPowerSeriesQuotient k) :=
  IsLocalRing.isLocalRing_quotient
    ((cuspPowerSeriesIdeal_le_maximalIdeal_sq k).trans (Ideal.pow_le_self two_ne_zero))

/-- `CuspPowerSeriesQuotient k` is a Noetherian ring. -/
scoped instance instIsNoetherianRingCuspPowerSeriesQuotient (k : Type*) [Field k] :
    IsNoetherianRing (CuspPowerSeriesQuotient k) := Ideal.Quotient.isNoetherianRing _

private theorem hasSubst_cuspParam (k : Type*) [Field k] :
    MvPowerSeries.HasSubst ![(PowerSeries.X : PowerSeries k) ^ 3, PowerSeries.X ^ 2] := by
  have hX0 : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries k) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff,
      show (0 : Unit →₀ ℕ) = Finsupp.single () 0 by ext; simp,
      PowerSeries.coeff_coeToMvPowerSeries, PowerSeries.coeff_zero_X]
  exact MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by fin_cases i <;> simp [map_pow, hX0]

private noncomputable def cuspParamRingHom (k : Type*) [Field k] :
    MvPowerSeries (Fin 2) k →+* PowerSeries k :=
  (MvPowerSeries.substAlgHom (R := k) (hasSubst_cuspParam k)).toRingHom

private noncomputable def cuspTelescopingQuotient {k : Type*} [Field k]
    (g : MvPowerSeries (Fin 2) k) : MvPowerSeries (Fin 2) k :=
  fun d ↦ ∑ s ∈ Finset.range (d 1 / 3 + 1),
    MvPowerSeries.coeff (Finsupp.single 0 (d 0 + 2 + 2 * s) + Finsupp.single 1 (d 1 - 3 * s)) g

private theorem coeff_sub_cuspRel_mul_telescoping {k : Type*} [Field k]
    (g : MvPowerSeries (Fin 2) k) (d : Fin 2 →₀ ℕ) (hd0 : 2 ≤ d 0) :
    MvPowerSeries.coeff d
      (g - ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 1 ^ 3) *
        cuspTelescopingQuotient g) = 0 := by
  have hle0 : Finsupp.single (0 : Fin 2) 2 ≤ d := Finsupp.single_le_iff.mpr hd0
  let d₀ : Fin 2 →₀ ℕ := d - Finsupp.single 0 2
  have hc1 : MvPowerSeries.coeff d
      ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 * cuspTelescopingQuotient g) =
      ∑ s ∈ Finset.range (d 1 / 3 + 1),
        MvPowerSeries.coeff (Finsupp.single 0 (d 0 + 2 * s) +
          Finsupp.single 1 (d 1 - 3 * s)) g := by
    rw [MvPowerSeries.X_pow_eq 0 2, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle0, one_mul]
    change ∑ s ∈ Finset.range (d₀ 1 / 3 + 1),
      MvPowerSeries.coeff (Finsupp.single 0 (d₀ 0 + 2 + 2 * s) +
        Finsupp.single 1 (d₀ 1 - 3 * s)) g = _
    have hd0_sub : d₀ 0 + 2 = d 0 := by simp [d₀, Nat.sub_add_cancel hd0]
    have hd1_sub : d₀ 1 = d 1 := by simp [d₀]
    simp_rw [hd0_sub, hd1_sub]
  have hself : MvPowerSeries.coeff (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) g =
      MvPowerSeries.coeff d g :=
    congrArg (fun e ↦ MvPowerSeries.coeff e g) (by ext j; fin_cases j <;> simp)
  by_cases hd1 : 3 ≤ d 1
  · have hle1 : Finsupp.single (1 : Fin 2) 3 ≤ d := Finsupp.single_le_iff.mpr hd1
    let d₁ : Fin 2 →₀ ℕ := d - Finsupp.single 1 3
    have hc2 : MvPowerSeries.coeff d
        ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 3 * cuspTelescopingQuotient g) =
        ∑ s ∈ Finset.range ((d 1 - 3) / 3 + 1),
          MvPowerSeries.coeff (Finsupp.single 0 (d 0 + 2 + 2 * s) +
            Finsupp.single 1 (d 1 - 3 - 3 * s)) g := by
      rw [MvPowerSeries.X_pow_eq 1 3, MvPowerSeries.coeff_monomial_mul, ite_eq_left hle1, one_mul]
      change ∑ s ∈ Finset.range (d₁ 1 / 3 + 1),
        MvPowerSeries.coeff (Finsupp.single 0 (d₁ 0 + 2 + 2 * s) +
          Finsupp.single 1 (d₁ 1 - 3 * s)) g = _
      have he0 : d₁ 0 = d 0 := by simp [d₁]
      have he1 : d₁ 1 = d 1 - 3 := by simp [d₁]
      simp_rw [he0, he1]
    rw [map_sub, sub_mul, map_sub, hc1, hc2, show d 1 / 3 = (d 1 - 3) / 3 + 1 by omega,
      Finset.sum_range_succ']
    simp only [mul_zero, add_zero, Nat.sub_zero, hself]
    have htail : (∑ x ∈ Finset.range ((d 1 - 3) / 3 + 1),
          MvPowerSeries.coeff (Finsupp.single 0 (d 0 + 2 * (x + 1)) +
            Finsupp.single 1 (d 1 - 3 * (x + 1))) g) =
        ∑ s ∈ Finset.range ((d 1 - 3) / 3 + 1),
          MvPowerSeries.coeff (Finsupp.single 0 (d 0 + 2 + 2 * s) +
            Finsupp.single 1 (d 1 - 3 - 3 * s)) g :=
      Finset.sum_congr rfl fun s _ ↦ congrArg (fun e ↦ MvPowerSeries.coeff e g) <| by
        ext j; fin_cases j <;> simp <;> omega
    rw [htail]; ring
  · have hnle1 : ¬ (Finsupp.single (1 : Fin 2) 3 ≤ d) := fun h ↦ hd1 (Finsupp.single_le_iff.mp h)
    rw [map_sub, sub_mul, map_sub, hc1, MvPowerSeries.X_pow_eq 1 3,
      MvPowerSeries.coeff_monomial_mul, ite_eq_right hnle1, sub_zero, show d 1 / 3 = 0 by omega,
      Finset.sum_range_one, mul_zero, add_zero, Nat.sub_zero, hself, sub_self]

private theorem cuspParam_prod_eq_X_pow (k : Type*) [Field k] (d : Fin 2 →₀ ℕ) :
    (d.prod fun s e ↦ (![(PowerSeries.X : PowerSeries k) ^ 3, PowerSeries.X ^ 2] s) ^ e) =
      (PowerSeries.X : PowerSeries k) ^ (3 * d 0 + 2 * d 1) := by
  rw [Finsupp.prod_fintype d _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ← pow_mul, ← pow_add]

private theorem ker_cuspParamRingHom (k : Type*) [Field k] :
    RingHom.ker (cuspParamRingHom k) = cuspPowerSeriesIdeal k := by
  let a : Fin 2 → PowerSeries k := ![(PowerSeries.X : PowerSeries k) ^ 3, PowerSeries.X ^ 2]
  have hrel_ker : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 1 ^ 3 ∈
      RingHom.ker (cuspParamRingHom k) := by
    rw [RingHom.mem_ker]
    change MvPowerSeries.substAlgHom (R := k) (hasSubst_cuspParam k) _ = 0
    rw [map_sub, map_pow, map_pow, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine le_antisymm (fun g hg ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr hrel_ker)
  set r := g - ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ^ 2 - MvPowerSeries.X 1 ^ 3) *
    cuspTelescopingQuotient g
  have hr_ker : cuspParamRingHom k r = 0 := by
    rw [map_sub, map_mul, RingHom.mem_ker.mp hg, RingHom.mem_ker.mp hrel_ker, zero_mul, sub_zero]
  have hr_ge2 : ∀ d : Fin 2 →₀ ℕ, 2 ≤ d 0 → MvPowerSeries.coeff d r = 0 :=
    coeff_sub_cuspRel_mul_telescoping g
  have hr_zero : r = 0 := by
    ext d; rw [map_zero]
    by_cases hd0_ge : 2 ≤ d 0
    · exact hr_ge2 d hd0_ge
    · let m : ℕ := 3 * d 0 + 2 * d 1
      have hc : MvPowerSeries.coeff (Finsupp.single () m)
          (MvPowerSeries.subst (R := k) a r) = 0 := by
        have hsubst : MvPowerSeries.subst (R := k) a r = cuspParamRingHom k r := by
          simp [cuspParamRingHom, a]
        rw [hsubst, hr_ker, map_zero]
      rw [MvPowerSeries.coeff_subst (hasSubst_cuspParam k), finsum_eq_single _ d] at hc
      · rw [cuspParam_prod_eq_X_pow, PowerSeries.coeff_coeToMvPowerSeries,
          PowerSeries.coeff_X_pow_self, smul_eq_mul, mul_one] at hc
        exact hc
      · intro e he
        by_cases he2 : 2 ≤ e 0
        · simp [hr_ge2 e he2]
        · rw [cuspParam_prod_eq_X_pow, PowerSeries.coeff_coeToMvPowerSeries,
            PowerSeries.coeff_X_pow,
            ite_eq_right fun hdeg ↦ he (by ext j; fin_cases j <;> simp <;> omega), smul_zero]
  exact Ideal.mem_span_singleton.mpr ⟨cuspTelescopingQuotient g, sub_eq_zero.mp hr_zero⟩

/-- `CuspPowerSeriesQuotient k` is an integral domain (and in particular reduced). -/
scoped instance instIsDomainCuspPowerSeriesQuotient (k : Type*) [Field k] :
    IsDomain (CuspPowerSeriesQuotient k) := by
  have _ : (cuspPowerSeriesIdeal k).IsPrime :=
    ker_cuspParamRingHom k ▸ RingHom.ker_isPrime (cuspParamRingHom k)
  exact Ideal.Quotient.isDomain (cuspPowerSeriesIdeal k)

/-- The formal cusp ring `CuspPowerSeriesQuotient k` has embedding dimension `2`. -/
theorem spanFinrank_maximalIdeal_cuspPowerSeriesQuotient (k : Type*) [Field k] :
    (maximalIdeal (CuspPowerSeriesQuotient k)).spanFinrank = 2 := by
  let R := MvPowerSeries (Fin 2) k
  have hmax : maximalIdeal (CuspPowerSeriesQuotient k) =
      (maximalIdeal R).map (Ideal.Quotient.mk (cuspPowerSeriesIdeal k)) :=
    (map_maximalIdeal_of_surjective (Ideal.Quotient.mk (cuspPowerSeriesIdeal k))
      Ideal.Quotient.mk_surjective).symm
  rw [hmax, TauCeti.IsLocalRing.spanFinrank_map_maximalIdeal_quotient_of_le_sq
    (maximalIdeal R).fg_of_isNoetherianRing (cuspPowerSeriesIdeal_le_maximalIdeal_sq k)]
  have hdim := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [MvPowerSeries.ringKrullDim_fin_of_field k 2] at hdim; exact_mod_cast hdim

/-- `cuspCoordX k` is a nonzerodivisor lying in `maximalIdeal (CuspPowerSeriesQuotient k)`. -/
theorem cuspCoordX_mem_nonZeroDivisors_and_mem_maximalIdeal (k : Type*) [Field k] :
    cuspCoordX k ∈ nonZeroDivisors (CuspPowerSeriesQuotient k) ∧
      cuspCoordX k ∈ maximalIdeal (CuspPowerSeriesQuotient k) := by
  have hx_ne : cuspCoordX k ≠ 0 := fun h0 ↦ by
    have hmem : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k) ∈
        RingHom.ker (cuspParamRingHom k) := by
      rw [ker_cuspParamRingHom]; exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hc : PowerSeries.coeff 3 (cuspParamRingHom k (MvPowerSeries.X 0)) = 0 := by
      rw [RingHom.mem_ker.mp hmem, map_zero]
    change PowerSeries.coeff 3
      (MvPowerSeries.substAlgHom (R := k) (hasSubst_cuspParam k) (MvPowerSeries.X 0)) = 0 at hc
    rw [MvPowerSeries.substAlgHom_X] at hc; simp [PowerSeries.coeff_X_pow] at hc
  refine ⟨mem_nonZeroDivisors_of_ne_zero hx_ne, ?_⟩
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (cuspPowerSeriesIdeal k))
    Ideal.Quotient.mk_surjective]
  exact Ideal.mem_map_of_mem _ (MvPowerSeries.X_mem_maximalIdeal k 0)

/-- `CuspQuotientModule k` (`A ⧸ (x)`) is a commutative local ring. -/
scoped instance instIsLocalRingCuspQuotientModule (k : Type*) [Field k] :
    IsLocalRing (CuspQuotientModule k) :=
  IsLocalRing.isLocalRing_quotient ((Ideal.span_singleton_le_iff_mem _).mpr
    (cuspCoordX_mem_nonZeroDivisors_and_mem_maximalIdeal k).2)

/-- `CuspQuotientModule k` (`A ⧸ (x)`) is a Noetherian ring. -/
scoped instance instIsNoetherianRingCuspQuotientModule (k : Type*) [Field k] :
    IsNoetherianRing (CuspQuotientModule k) := Ideal.Quotient.isNoetherianRing _

/-- `CuspQuotientModule k` has projective dimension `1` over `CuspPowerSeriesQuotient k`. -/
theorem projectiveDimension_cuspQuotientModule_eq_one (k : Type*) [Field k] :
    projectiveDimension (ModuleCat.of (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) = 1 := by
  obtain ⟨hnzd, hmax⟩ := cuspCoordX_mem_nonZeroDivisors_and_mem_maximalIdeal k
  rw [mem_maximalIdeal, mem_nonunits_iff] at hmax
  have hsh := ModuleCat.projectiveDimension_quotient_span_singleton_eq_one hnzd hmax
  exact (CategoryTheory.projectiveDimension_eq_of_iso
    (Shrink.linearEquiv (CuspPowerSeriesQuotient k)
      (CuspQuotientModule k)).symm.toModuleIso).trans hsh

private noncomputable def cuspQuotientModuleRingEquiv (k : Type*) [Field k] :
    CuspQuotientModule k ≃+*
      (MvPowerSeries (Fin 2) k ⧸
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 3}) := by
  let R := MvPowerSeries (Fin 2) k
  have hmap : Ideal.span {cuspCoordX k} =
      (Ideal.span {(MvPowerSeries.X 0 : R)}).map (Ideal.Quotient.mk (cuspPowerSeriesIdeal k)) := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have hsup : cuspPowerSeriesIdeal k ⊔ Ideal.span {(MvPowerSeries.X 0 : R)} =
      Ideal.span {(MvPowerSeries.X 0 : R), MvPowerSeries.X 1 ^ 3} := by
    apply le_antisymm
    · rw [sup_le_iff, cuspPowerSeriesIdeal, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem, Ideal.span_insert]
      exact ⟨sub_mem (Submodule.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.X 0,
        sq _⟩)) (Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)),
        Submodule.mem_sup_left (Ideal.mem_span_singleton_self _)⟩
    · rw [Ideal.span_insert, sup_le_iff, Ideal.span_singleton_le_iff_mem,
        Ideal.span_singleton_le_iff_mem]
      refine ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton_self _), ?_⟩
      rw [show (MvPowerSeries.X 1 : R) ^ 3 =
        MvPowerSeries.X 0 ^ 2 - (MvPowerSeries.X 0 ^ 2 - MvPowerSeries.X 1 ^ 3) by ring]
      exact sub_mem (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨MvPowerSeries.X 0,
        sq _⟩)) (Submodule.mem_sup_left (Ideal.mem_span_singleton_self _))
  exact (Ideal.quotEquivOfEq hmap).trans
    ((DoubleQuot.quotQuotEquivQuotSup (cuspPowerSeriesIdeal k) _).trans
      (Ideal.quotEquivOfEq hsup))

private theorem cuspQuotientModuleRingEquiv_mk (k : Type*) [Field k]
    (f : MvPowerSeries (Fin 2) k) :
    cuspQuotientModuleRingEquiv k
      (Ideal.Quotient.mk (Ideal.span {cuspCoordX k})
        (Ideal.Quotient.mk (cuspPowerSeriesIdeal k) f)) =
      Ideal.Quotient.mk
        (Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 3}) f := rfl

private theorem maximalIdeal_cuspPowerSeriesQuotient_eq_span (k : Type*) [Field k] :
    maximalIdeal (CuspPowerSeriesQuotient k) = Ideal.span {cuspCoordX k, cuspCoordY k} := by
  rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (cuspPowerSeriesIdeal k))
    Ideal.Quotient.mk_surjective, MvPowerSeries.maximalIdeal_eq_span_range_X, Ideal.map_span]
  congr 1; ext q; simp [Fin.exists_fin_two, cuspCoordX, cuspCoordY, eq_comm]

/-- `CuspQuotientModule k` (`A ⧸ (x)`) has embedding dimension `1`. -/
theorem spanFinrank_maximalIdeal_cuspQuotientModule (k : Type*) [Field k] :
    (maximalIdeal (CuspQuotientModule k)).spanFinrank = 1 := by
  set ybar : CuspQuotientModule k :=
    Ideal.Quotient.mk (Ideal.span {cuspCoordX k}) (cuspCoordY k)
  have hmax : maximalIdeal (CuspQuotientModule k) = Ideal.span {ybar} := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {cuspCoordX k}))
      Ideal.Quotient.mk_surjective, maximalIdeal_cuspPowerSeriesQuotient_eq_span k, Ideal.map_span,
      Set.image_pair, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      Ideal.span_insert_zero]
  have hy_ne : ybar ≠ 0 := fun h0 ↦ by
    have hmem : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ∈
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 3} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← cuspQuotientModuleRingEquiv_mk]
      exact (map_eq_zero_iff (cuspQuotientModuleRingEquiv k)
        (cuspQuotientModuleRingEquiv k).injective).mpr h0
    have hc := (MvPowerSeries.mem_span_X_X_pow_iff (by decide : (0 : Fin 2) ≠ 1) 3 _).mp hmem
      (Finsupp.single 1 1) (by simp) (by simp)
    simp [MvPowerSeries.coeff_X] at hc
  have hspan : (Ideal.span {ybar}).spanFinrank =
      (Submodule.span (CuspQuotientModule k) {ybar}).spanFinrank := by
    rw [Ideal.submodule_span_eq]
  rw [hmax, hspan]; exact Submodule.spanFinrank_singleton hy_ne

/-- `CuspQuotientModule k` has depth `0` over `CuspPowerSeriesQuotient k`. -/
theorem depth_cuspQuotientModule_eq_zero (k : Type*) [Field k] :
    IsLocalRing.depth (ModuleCat.of (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) = 0 := by
  rw [IsLocalRing.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes, AssociatedPrimes.mem_iff,
    isAssociatedPrime_iff]
  let m₀ : CuspQuotientModule k :=
    Ideal.Quotient.mk (Ideal.span {cuspCoordX k}) (cuspCoordY k ^ 2)
  have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ by
    have hmem : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) ^ 2 ∈
        Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 3} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← cuspQuotientModuleRingEquiv_mk, map_pow, map_pow]
      exact (map_eq_zero_iff (cuspQuotientModuleRingEquiv k)
        (cuspQuotientModuleRingEquiv k).injective).mpr h0
    have hc := (MvPowerSeries.mem_span_X_X_pow_iff (by decide : (0 : Fin 2) ≠ 1) 3 _).mp hmem
      (Finsupp.single 1 2) (by simp) (by simp)
    rw [MvPowerSeries.X_pow_eq 1 2, MvPowerSeries.coeff_monomial_same] at hc; exact one_ne_zero hc
  refine ⟨(maximalIdeal.isMaximal _).isPrime, m₀, le_antisymm ?_ (fun r hr ↦ ?_)⟩
  · rw [maximalIdeal_cuspPowerSeriesQuotient_eq_span k, Ideal.span_le]
    rintro a (rfl | rfl)
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rw [SetLike.mem_coe, Submodule.mem_colon_singleton, Submodule.mem_bot]
      apply (cuspQuotientModuleRingEquiv k).injective; rw [map_zero]
      change cuspQuotientModuleRingEquiv k (Ideal.Quotient.mk (Ideal.span {cuspCoordX k})
        (Ideal.Quotient.mk (cuspPowerSeriesIdeal k)
          (MvPowerSeries.X 1 * MvPowerSeries.X 1 ^ 2))) = 0
      rw [cuspQuotientModuleRingEquiv_mk, Ideal.Quotient.eq_zero_iff_mem,
        show (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k) * MvPowerSeries.X 1 ^ 2 =
          MvPowerSeries.X 1 ^ 3 by ring, Ideal.span_insert]
      exact Submodule.mem_sup_right (Ideal.mem_span_singleton_self _)
  · by_contra hnot
    exact hm₀_ne ((Submodule.mem_bot _).mp
      ((Submodule.smul_mem_iff_of_isUnit _ (notMem_maximalIdeal.mp hnot)).mp
        (Submodule.mem_colon_singleton.mp hr)))

/-- Every `CuspQuotientModule k`-independent sequence in `maximalIdeal (CuspPowerSeriesQuotient k)`
has length at most `1`. -/
theorem length_le_one_of_isIndependentSeq_cuspQuotientModule {k : Type*} [Field k] {n : ℕ}
    {u : Fin n → CuspPowerSeriesQuotient k}
    (hum : ∀ i, u i ∈ maximalIdeal (CuspPowerSeriesQuotient k))
    (hu : IsIndependentSeq (CuspQuotientModule k) u) : n ≤ 1 := by
  by_cases hn0 : n = 0
  · omega
  · let uB : Fin n → CuspQuotientModule k := Ideal.Quotient.mk (Ideal.span {cuspCoordX k}) ∘ u
    have huB_m : ∀ i, uB i ∈ maximalIdeal (CuspQuotientModule k) := fun i ↦ by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {cuspCoordX k}))
        Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ (hum i)
    have huB_ind : IsIndependentSeq (A := CuspQuotientModule k) (CuspQuotientModule k) uB :=
      (isIndependentSeq_algebraMap_comp_iff (A := CuspPowerSeriesQuotient k)
        (B := CuspQuotientModule k) (CuspQuotientModule k) u).mp hu
    have hedB := spanFinrank_maximalIdeal_cuspQuotientModule k
    have heq := (freeness_criterion_of_isIndependentSeq (A := CuspQuotientModule k)
      (M := CuspQuotientModule k) huB_m huB_ind (by omega)).1
    omega

/-- The singleton sequence `![cuspCoordY k]` is `CuspQuotientModule k`-independent. -/
theorem isIndependentSeq_cuspCoordY (k : Type*) [Field k] :
    IsIndependentSeq (CuspQuotientModule k) ![cuspCoordY k] := by
  rw [isIndependentSeq_iff]; intro m hm i; obtain rfl : i = 0 := Subsingleton.elim i 0
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hm
  obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (m 0)
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q; rw [← hq] at hm ⊢
  have hmem : MvPowerSeries.X 1 * f ∈
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 3} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← cuspQuotientModuleRingEquiv_mk]
    exact (map_eq_zero_iff (cuspQuotientModuleRingEquiv k)
      (cuspQuotientModuleRingEquiv k).injective).mpr
      (by simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, cuspCoordY] using hm)
  have hf_van := (MvPowerSeries.mem_span_X_X_pow_iff (by decide : (0 : Fin 2) ≠ 1) 3 _).mp hmem
  have hf_mem : f ∈
      Ideal.span {(MvPowerSeries.X 0 : MvPowerSeries (Fin 2) k), MvPowerSeries.X 1 ^ 1} := by
    rw [MvPowerSeries.mem_span_X_X_pow_iff (by decide : (0 : Fin 2) ≠ 1) 1]
    intro d hd0 hd1; obtain hd1_0 : d 1 = 0 := by omega
    have hmul_coeff := hf_van (Finsupp.single 1 1 + d) (by simp [hd0]) (by simp [hd1_0])
    rwa [MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul] at hmul_coeff
  rw [pow_one, Ideal.span_insert, Submodule.mem_sup] at hf_mem
  obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := hf_mem
  obtain ⟨a₀, rfl⟩ := Ideal.mem_span_singleton.mp hu₀
  obtain ⟨a₁, rfl⟩ := Ideal.mem_span_singleton.mp hu₁
  have hmk0 : Ideal.Quotient.mk (Ideal.span {cuspCoordX k})
      (Ideal.Quotient.mk (cuspPowerSeriesIdeal k) (MvPowerSeries.X 0 * a₀)) = 0 := by
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [map_add, map_add, hmk0, zero_add, map_mul]
  change cuspCoordY k • Ideal.Quotient.mk (Ideal.span {cuspCoordX k})
    (Ideal.Quotient.mk (cuspPowerSeriesIdeal k) a₁) ∈ _
  exact Submodule.smul_mem_smul (Ideal.subset_span ⟨0, rfl⟩) Submodule.mem_top

/-- Every `u ∈ maximalIdeal (CuspPowerSeriesQuotient k)` such that `![u]` is strongly
`CuspQuotientModule k`-independent satisfies `u = 0`. -/
theorem eq_zero_of_isStronglyIndependentSeq_cuspQuotientModule {k : Type*} [Field k]
    {u : CuspPowerSeriesQuotient k} (hum : u ∈ maximalIdeal (CuspPowerSeriesQuotient k))
    (hstrong : IsStronglyIndependentSeq (CuspQuotientModule k) ![u]) : u = 0 := by
  by_contra hu_ne
  have hspan_vec : ∀ z : CuspPowerSeriesQuotient k,
      Ideal.span (Set.range ![z]) = Ideal.span {z} := fun z ↦ by congr 1; ext a; simp
  rw [isStronglyIndependentSeq_iff, hspan_vec, isStronglyIndependentIdeal_iff] at hstrong
  have hstep : ∀ (i : ℕ), 1 ≤ i → ∀ m' : CuspQuotientModule k,
      (u ^ i) • m' = 0 → ∃ m'' : CuspQuotientModule k, m' = u • m'' := by
    intro i hi m' hm'
    have hfin : (Ideal.span {u ^ i}).spanFinrank = 1 := by
      rw [← Ideal.submodule_span_eq]; exact Submodule.spanFinrank_singleton (pow_ne_zero i hu_ne)
    have hrel_i := hstrong i hi
    rw [Ideal.span_singleton_pow, relationSubmodule_eq_of_span_eq _ (hspan_vec (u ^ i)) hfin,
      relationSubmoduleOfSeq_le_iff] at hrel_i
    have hmem := hrel_i (fun _ ↦ m') (by simpa using hm') 0
    rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hmem
    obtain ⟨m'', -, hm''⟩ := hmem; exact ⟨m'', hm''.symm⟩
  have hreg_u : IsSMulRegular (CuspQuotientModule k) u := by
    intro m₁ m₂ hm₁₂; dsimp only at hm₁₂
    suffices h0 : ∀ m : CuspQuotientModule k, u • m = 0 → m = 0 from
      sub_eq_zero.mp (h0 (m₁ - m₂) (by rw [smul_sub, hm₁₂, sub_self]))
    intro m hm
    have hall_pow : ∀ i : ℕ, ∃ m' : CuspQuotientModule k, m = (u ^ i) • m' := fun i ↦ by
      induction i with
      | zero => exact ⟨m, by simp⟩
      | succ i ih =>
        obtain ⟨m', rfl⟩ := ih
        obtain ⟨m'', rfl⟩ := hstep (i + 1) (Nat.succ_pos i) m' (by rw [pow_succ', mul_smul, hm])
        exact ⟨m'', by rw [← mul_smul, ← pow_succ]⟩
    have hne_top : Ideal.span {u} ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hum)
    have hiInf : ⨅ i : ℕ, (Ideal.span {u} ^ i) •
        (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) = ⊥ :=
      Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (Ideal.span {u}) hne_top
    have hm_iInf : m ∈ ⨅ i : ℕ, (Ideal.span {u} ^ i) •
        (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) :=
      (Submodule.mem_iInf _).mpr fun i ↦ by
        obtain ⟨m', rfl⟩ := hall_pow i; rw [Ideal.span_singleton_pow]
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
    exact (Submodule.mem_bot (CuspPowerSeriesQuotient k)).mp (hiInf ▸ hm_iInf)
  have hu_ne_top : u • (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) ≠ ⊤ :=
    fun htop ↦ by
      have hm_top : maximalIdeal (CuspPowerSeriesQuotient k) •
          (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) = ⊤ :=
        top_unique fun z _ ↦ by
          have hz : z ∈ u • (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) := by
            rw [htop]; exact Submodule.mem_top
          obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
          exact Submodule.smul_mem_smul hum Submodule.mem_top
      exact top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson
        (maximalIdeal (CuspPowerSeriesQuotient k))
        (⊤ : Submodule (CuspPowerSeriesQuotient k) (CuspQuotientModule k)) Module.Finite.fg_top
        hm_top.symm.le (ringJacobson_eq_maximalIdeal _).ge)
  have hreg_seq : RingTheory.Sequence.IsRegular (CuspQuotientModule k) [u] := by
    rw [RingTheory.Sequence.isRegular_cons_iff]
    have _ : Nontrivial (QuotSMulTop u (CuspQuotientModule k)) :=
      Submodule.Quotient.nontrivial_iff.mpr hu_ne_top
    exact ⟨hreg_u, RingTheory.Sequence.IsRegular.nil (CuspPowerSeriesQuotient k) _⟩
  have hdepth := IsLocalRing.depth_add_length_eq_depth_of_isRegular
    (R := CuspPowerSeriesQuotient k) (M := CuspQuotientModule k) [u] hreg_seq
  rw [depth_cuspQuotientModule_eq_zero k, List.length_singleton, Nat.cast_one] at hdepth
  simp at hdepth

/-- Every strongly `CuspQuotientModule k`-independent ideal
`I ≤ maximalIdeal (CuspPowerSeriesQuotient k)` is `⊥`. -/
theorem eq_bot_of_isStronglyIndependentIdeal_cuspQuotientModule {k : Type*} [Field k]
    {I : Ideal (CuspPowerSeriesQuotient k)}
    (hI : I ≤ maximalIdeal (CuspPowerSeriesQuotient k))
    (hstrong : IsStronglyIndependentIdeal (CuspQuotientModule k) I) : I = ⊥ := by
  obtain ⟨v, hv⟩ := exists_minimal_generating_tuple I.fg_of_isNoetherianRing
  have hvm : ∀ i, v i ∈ maximalIdeal (CuspPowerSeriesQuotient k) :=
    fun i ↦ hI (hv.le (Ideal.subset_span (Set.mem_range_self i)))
  have hv_ind : IsIndependentSeq (CuspQuotientModule k) v :=
    (isIndependentSeq_iff_isIndependentIdeal_of_minimal_span hv rfl).mpr hstrong.isIndependentIdeal
  have hle1 : I.spanFinrank ≤ 1 := length_le_one_of_isIndependentSeq_cuspQuotientModule hvm hv_ind
  interval_cases hn : I.spanFinrank
  · exact (Submodule.spanFinrank_eq_zero_iff_eq_bot I.fg_of_isNoetherianRing).mp hn
  · have hv_eq : Set.range v = Set.range ![v 0] := by ext a; simp [eq_comm]
    have hu_strong : IsStronglyIndependentSeq (CuspQuotientModule k) ![v 0] := by
      rw [isStronglyIndependentSeq_iff, ← hv_eq, hv]; exact hstrong
    have hu0 : v 0 = 0 := eq_zero_of_isStronglyIndependentSeq_cuspQuotientModule (hvm 0) hu_strong
    rw [← hv, hv_eq, hu0]; simp

/-- Over the formal cusp ring `A = k⟦x, y⟧ ⧸ (x² - y³)` (`edim(A) = 2`), the quotient module
`M = A ⧸ (x)` satisfies `projectiveDimension M = 1` and `depth M = 0`, admits the length-`1`
$M$-independent sequence `![y]`, has no $M$-independent sequence in `maximalIdeal A` of length
`> 1`, and has maximal strongly $M$-independent sequence length `0 < edim(A) - pd_A(M)`. -/
theorem cusp_powerSeries_example (k : Type*) [Field k] :
    let A := CuspPowerSeriesQuotient k
    let M := CuspQuotientModule k
    (maximalIdeal A).spanFinrank = 2 ∧
      projectiveDimension (ModuleCat.of A M) = 1 ∧
      IsLocalRing.depth (ModuleCat.of A M) = 0 ∧
      IsIndependentSeq M ![cuspCoordY k] ∧
      (∀ (n : ℕ) (u : Fin n → A), (∀ i, u i ∈ maximalIdeal A) → IsIndependentSeq M u → n ≤ 1) ∧
      (∀ u : A, u ∈ maximalIdeal A → IsStronglyIndependentSeq M ![u] → u = 0) ∧
      (∀ (n : ℕ) (u : Fin n → A), (∀ i, u i ∈ maximalIdeal A) →
        IsIndependentSeq M u → IsStronglyIndependentSeq M u → n = 0) := by
  refine ⟨spanFinrank_maximalIdeal_cuspPowerSeriesQuotient k,
    projectiveDimension_cuspQuotientModule_eq_one k,
    depth_cuspQuotientModule_eq_zero k,
    isIndependentSeq_cuspCoordY k,
    fun _ _ hum hu ↦ length_le_one_of_isIndependentSeq_cuspQuotientModule hum hu,
    fun _ hum hstrong ↦ eq_zero_of_isStronglyIndependentSeq_cuspQuotientModule hum hstrong,
    fun n u hum hu hstrong ↦ ?_⟩
  have hI_bot : Ideal.span (Set.range u) = ⊥ :=
    eq_bot_of_isStronglyIndependentIdeal_cuspQuotientModule
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr hum))
      (isStronglyIndependentSeq_iff.mp hstrong)
  have hn := spanFinrank_eq_of_isIndependentSeq hum hu
  rwa [hI_bot, Submodule.spanFinrank_bot, eq_comm] at hn

end CuspPowerSeriesExample

end Papers.arxiv_2204_07006
