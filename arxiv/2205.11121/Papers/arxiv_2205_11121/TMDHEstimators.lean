module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Carette, "A normal approximation for
   joint frequency estimatation under Local Differential Privacy", arXiv:2205.11121 (v2),
   https://arxiv.org/abs/2205.11121. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11121.MatrixInversion
public import Papers.arxiv_2205_11121.SBSAndPMDH
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Truth Multi-Dimensional Histogram Mean and Covariance Estimators

This module formalizes the True Multi-Dimensional Histogram (TMDH) mean and covariance estimators
under Perturbed Multi-Dimensional Histogram (PMDH) randomization, under standard Lean axioms.

## Main definitions and results

* `Papers.arxiv_2205_11121.tmdhMean`, `Papers.arxiv_2205_11121.tmdhMean_empty`,
  `Papers.arxiv_2205_11121.tmdhMean_singleton`, and
  `Papers.arxiv_2205_11121.pmdhInvMatrix_mulVec_sub_eq_tmdhMean`: closed-form TMDH mean
  estimator and its equivalence with `pmdhInvMatrix *ᵥ (C - N • P)`.
* `Papers.arxiv_2205_11121.tmdhEstimator`, `Papers.arxiv_2205_11121.measurable_tmdhEstimator`,
  `Papers.arxiv_2205_11121.memLp_two_tmdhEstimator`, and
  `Papers.arxiv_2205_11121.pmdh_integral_tmdhEstimator`: measurability, square-integrability, and
  unbiasedness of the TMDH mean estimator under `pmdhMeasure`.
* `Papers.arxiv_2205_11121.pmdhPlugInCov`,
  `Papers.arxiv_2205_11121.pmdhPlugInCov_eq_sum_symmDiff`,
  `Papers.arxiv_2205_11121.tmdhCovSandwich`, and
  `Papers.arxiv_2205_11121.tmdhCovSandwich_eq_matrix_mul`: plug-in PMDH covariance and posterior
  sandwich matrix representation.
* `Papers.arxiv_2205_11121.tmdhCov`, `Papers.arxiv_2205_11121.tmdhCovSandwich_eq_tmdhCov`,
  `Papers.arxiv_2205_11121.pmdh_cov_tmdhEstimator_eq_integral_tmdhCov`, and
  `Papers.arxiv_2205_11121.tmdhCov_of_disjoint`: closed-form TMDH covariance theorem, sampling
  covariance unbiasedness under `pmdhMeasure`, and vanishing on disjoint column subsets.
* `Papers.arxiv_2205_11121.tmdhVar_singleton`, `Papers.arxiv_2205_11121.tmdhVar_pair`,
  `Papers.arxiv_2205_11121.tmdhCov_pair_singleton`, and
  `Papers.arxiv_2205_11121.tmdhCov_pair_pair_overlap`: explicit low-order variance and
  covariance formulas.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix ProbabilityTheory

namespace Papers.arxiv_2205_11121

/-! ### Auxiliary Binomial and Subset-Sum Helpers -/

private theorem memLp_two_of_fintype {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    MemLp f 2 μ := by
  let _ := Fintype.ofFinite Ω
  exact MemLp.of_bound hf.aestronglyMeasurable (∑ ω : Ω, ‖f ω‖)
    (.of_forall fun ω ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ ω))

private lemma sum_powerset_mul_pow {ι : Type*} (x y : ℝ) (U : Finset ι) :
    (∑ T ∈ U.powerset, x ^ T.card * y ^ (U.card - T.card)) = (x + y) ^ U.card := by
  classical
  have h := Finset.prod_add (fun _ : ι ↦ x) (fun _ : ι ↦ y) U
  simp only [Finset.prod_const] at h
  rw [h]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hT)]

private lemma sum_powerset_neg_mul_pow {ι : Type*} (p : ℝ) (U : Finset ι) :
    (∑ T ∈ U.powerset, (-p) ^ (U.card - T.card) * p ^ T.card) =
      if U.card = 0 then 1 else 0 := by
  have h : (∑ T ∈ U.powerset, (-p) ^ (U.card - T.card) * p ^ T.card) =
      ∑ T ∈ U.powerset, p ^ T.card * (-p) ^ (U.card - T.card) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h, sum_powerset_mul_pow p (-p) U, add_neg_cancel]
  by_cases hU : U.card = 0
  · simp [hU]
  · rw [ite_eq_right hU, zero_pow hU]

private lemma sum_powerset_neg_mul_pow' {ι : Type*} (p : ℝ) (U : Finset ι) :
    (∑ T ∈ U.powerset, (-p) ^ T.card * p ^ (U.card - T.card)) =
      if U.card = 0 then 1 else 0 := by
  rw [sum_powerset_mul_pow (-p) p U, neg_add_cancel]
  by_cases hU : U.card = 0
  · simp [hU]
  · rw [ite_eq_right hU, zero_pow hU]

private lemma sum_powerset_filter_subset_neg_mul_pow {ι : Type*} [DecidableEq ι]
    (p : ℝ) (I T : Finset ι) (hTI : T ⊆ I) :
    (∑ S ∈ I.powerset.filter (T ⊆ ·), (-p) ^ (I.card - S.card) * p ^ (S.card - T.card)) =
      if T = I then 1 else 0 := by
  have hbij :
      (∑ S ∈ I.powerset.filter (T ⊆ ·), (-p) ^ (I.card - S.card) * p ^ (S.card - T.card)) =
        ∑ U ∈ (I \ T).powerset, (-p) ^ ((I \ T).card - U.card) * p ^ U.card := by
    refine Finset.sum_bij (fun S _ ↦ S \ T) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      exact Finset.mem_powerset.2 (Finset.sdiff_subset_sdiff hS.1 Finset.Subset.rfl)
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h₁ : T ⊆ S₁ := (Finset.mem_filter.1 hS₁).2
      have h₂ : T ⊆ S₂ := (Finset.mem_filter.1 hS₂).2
      rw [← Finset.union_sdiff_of_subset h₁, ← Finset.union_sdiff_of_subset h₂, hEq]
    · intro U hU
      rw [Finset.mem_powerset] at hU
      refine ⟨T ∪ U, Finset.mem_filter.2 ⟨Finset.mem_powerset.2
        (Finset.union_subset hTI (hU.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      refine Finset.union_sdiff_cancel_left ?_
      exact Finset.disjoint_left.2 fun x hxT hxU ↦ (Finset.mem_sdiff.1 (hU hxU)).2 hxT
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hle₁ : T.card ≤ S.card := Finset.card_le_card hS.2
      have hle₂ : S.card ≤ I.card := Finset.card_le_card hS.1
      rw [Finset.card_sdiff_of_subset hS.2, Finset.card_sdiff_of_subset hTI]
      have hsub : I.card - T.card - (S.card - T.card) = I.card - S.card := by omega
      rw [hsub]
  rw [hbij, sum_powerset_neg_mul_pow]
  have hiff : (I \ T).card = 0 ↔ T = I := by
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h ↦ Finset.Subset.antisymm hTI h, fun h ↦ h ▸ Finset.Subset.rfl⟩
  by_cases hEq : T = I
  · simp [hEq]
  · have hne : (I \ T).card ≠ 0 := fun h ↦ hEq (hiff.1 h)
    rw [ite_eq_right hne, ite_eq_right hEq]

private lemma sum_powerset_singleton {ι : Type*} (a : ι) (f : Finset ι → ℝ) :
    ∑ S ∈ ({a} : Finset ι).powerset, f S = f ∅ + f {a} := by
  classical
  change (∑ S ∈ (insert a (∅ : Finset ι)).powerset, f S) = f ∅ + f (insert a ∅)
  rw [Finset.sum_powerset_insert (Finset.notMem_empty a), Finset.powerset_empty]
  simp

private lemma sum_powerset_pair {ι : Type*} [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    (f : Finset ι → ℝ) :
    ∑ S ∈ ({a, b} : Finset ι).powerset, f S = f ∅ + f {b} + f {a} + f {a, b} := by
  rw [Finset.sum_powerset_insert (Finset.notMem_singleton.2 hab),
    sum_powerset_singleton b, sum_powerset_singleton b]
  have h1 : insert a (∅ : Finset ι) = {a} := rfl
  rw [h1]
  ring

private lemma sum_powerset_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : Finset ι → ℝ) :
    ∑ S ∈ ({a, b, c} : Finset ι).powerset, f S =
      f ∅ + f {c} + f {b} + f {b, c} + f {a} + f {a, c} + f {a, b} + f {a, b, c} := by
  rw [Finset.sum_powerset_insert (by simp [hab, hac]),
    sum_powerset_pair hbc, sum_powerset_pair hbc]
  have h1 : insert a (∅ : Finset ι) = {a} := rfl
  rw [h1]
  ring

/-! ### TMDH Mean Estimator and Unbiasedness -/

/-- Closed-form TMDH mean estimator `μ_I(c)` for column subset `I`, given retention probability
`q`, false-positive probability `p`, and observed PMDH counts `c`. -/
@[expose]
def tmdhMean {ι : Type*} (p q : ℝ) (c : Finset ι → ℝ) (I : Finset ι) : ℝ :=
  (q - p)⁻¹ ^ I.card * ∑ S ∈ I.powerset, (-p) ^ (I.card - S.card) * c S

/-- Defining formula for `tmdhMean`. -/
theorem tmdhMean_def {ι : Type*} (p q : ℝ) (c : Finset ι → ℝ) (I : Finset ι) :
    tmdhMean p q c I =
      (q - p)⁻¹ ^ I.card * ∑ S ∈ I.powerset, (-p) ^ (I.card - S.card) * c S :=
  rfl

@[simp]
theorem tmdhMean_empty {ι : Type*} (p q : ℝ) (c : Finset ι → ℝ) :
    tmdhMean p q c ∅ = c ∅ := by
  simp [tmdhMean]

/-- Single-column specialization of `tmdhMean`, recovering the pure LDP frequency estimator
`(q - p)⁻¹ * (c {i} - p * c ∅)`. -/
theorem tmdhMean_singleton {ι : Type*} (p q : ℝ) (c : Finset ι → ℝ) (i : ι) :
    tmdhMean p q c {i} = (q - p)⁻¹ * (c {i} - p * c ∅) := by
  rw [tmdhMean, Finset.card_singleton, pow_one, sum_powerset_singleton]
  simp only [Finset.card_empty, Nat.sub_zero, pow_one, Finset.card_singleton, Nat.sub_self,
    pow_zero, one_mul]
  ring

/-- Matrix-vector bridge for the TMDH mean estimator: when `c ∅ = N`, applying `pmdhInvMatrix`
to `c - N • P` yields `tmdhMean p q c I.1` on every nonempty subset `I`. -/
theorem pmdhInvMatrix_mulVec_sub_eq_tmdhMean {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q N : ℝ) (c : Finset ι → ℝ) (hc0 : c ∅ = N) (I : NonemptySubset ι) :
    (pmdhInvMatrix ι p q *ᵥ (fun S ↦ c S.1 - p ^ S.1.card * N)) I = tmdhMean p q c I.1 := by
  rw [Matrix.mulVec]
  simp_rw [dotProduct, pmdhInvMatrix_apply]
  have hterm : ∀ S : NonemptySubset ι,
      (if S.1 ⊆ I.1 then (q - p)⁻¹ ^ I.1.card * (-p) ^ (I.1.card - S.1.card) else 0) *
        (c S.1 - p ^ S.1.card * N) =
        if S.1 ⊆ I.1 then
          (q - p)⁻¹ ^ I.1.card * ((-p) ^ (I.1.card - S.1.card) * (c S.1 - p ^ S.1.card * N))
        else 0 := by
    intro S
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  have hbij :
      (∑ S ∈ Finset.univ.filter (fun S : NonemptySubset ι ↦ S.1 ⊆ I.1),
        (-p) ^ (I.1.card - S.1.card) * (c S.1 - p ^ S.1.card * N)) =
        ∑ S ∈ I.1.powerset.erase ∅,
          (-p) ^ (I.1.card - S.card) * (c S - p ^ S.card * N) := by
    refine Finset.sum_bij (fun S _ ↦ S.1) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter] at hS
      exact Finset.mem_erase.2 ⟨S.2.ne_empty, Finset.mem_powerset.2 hS.2⟩
    · intro S₁ _ S₂ _ hEq
      exact NonemptySubset.ext hEq
    · intro S hS
      rw [Finset.mem_erase, Finset.mem_powerset] at hS
      refine ⟨⟨S, Finset.nonempty_iff_ne_empty.2 hS.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hS.2⟩, rfl⟩
    · intro _ _
      rfl
  rw [hbij]
  have hempty : (-p) ^ (I.1.card - (∅ : Finset ι).card) * (c ∅ - p ^ (∅ : Finset ι).card * N) =
      0 := by
    rw [Finset.card_empty, pow_zero, one_mul, hc0, sub_self, mul_zero]
  have hpow :
      (∑ S ∈ I.1.powerset.erase ∅, (-p) ^ (I.1.card - S.card) * (c S - p ^ S.card * N)) =
        ∑ S ∈ I.1.powerset, (-p) ^ (I.1.card - S.card) * (c S - p ^ S.card * N) := by
    rw [← Finset.add_sum_erase I.1.powerset _ (Finset.empty_mem_powerset I.1), hempty, zero_add]
  rw [hpow]
  have hsplit :
      (∑ S ∈ I.1.powerset, (-p) ^ (I.1.card - S.card) * (c S - p ^ S.card * N)) =
        (∑ S ∈ I.1.powerset, (-p) ^ (I.1.card - S.card) * c S) -
          N * ∑ S ∈ I.1.powerset, (-p) ^ (I.1.card - S.card) * p ^ S.card := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hsplit, sum_powerset_neg_mul_pow p I.1, ite_eq_right I.card_pos.ne', mul_zero, sub_zero,
    tmdhMean]

/-- Random variable `tmdhEstimator N p q I` mapping a binary dataset `ω` of `N` rows to the
TMDH mean estimate on column subset `I`. -/
@[expose]
def tmdhEstimator (N : ℕ) {ι : Type*} (p q : ℝ) (I : Finset ι)
    (ω : Fin N → ι → Bool) : ℝ :=
  tmdhMean p q (fun S ↦ cooccCount S ω) I

/-- Defining formula for `tmdhEstimator`. -/
theorem tmdhEstimator_def (N : ℕ) {ι : Type*} (p q : ℝ) (I : Finset ι)
    (ω : Fin N → ι → Bool) :
    tmdhEstimator N p q I ω = tmdhMean p q (fun S ↦ cooccCount S ω) I :=
  rfl

@[simp]
theorem tmdhEstimator_empty (N : ℕ) {ι : Type*} (p q : ℝ) (ω : Fin N → ι → Bool) :
    tmdhEstimator N p q ∅ ω = N := by
  simp [tmdhEstimator]

/-- Measurability of the TMDH mean estimator `tmdhEstimator N p q I`. -/
theorem measurable_tmdhEstimator (N : ℕ) {ι : Type*} (p q : ℝ) (I : Finset ι) :
    Measurable (tmdhEstimator N p q I) := by
  unfold tmdhEstimator tmdhMean
  exact (Finset.measurable_sum I.powerset fun S _ ↦
    (measurable_cooccCount S).const_mul _).const_mul _

/-- Square-integrability of `tmdhEstimator N p q I` under any finite measure on
`Fin N → ι → Bool`. -/
theorem memLp_two_tmdhEstimator (N : ℕ) {ι : Type*} [Finite ι]
    (μ : Measure (Fin N → ι → Bool)) [IsFiniteMeasure μ] (p q : ℝ) (I : Finset ι) :
    MemLp (tmdhEstimator N p q I) 2 μ :=
  memLp_two_of_fintype (measurable_tmdhEstimator N p q I)

private lemma tmdhMean_pmdhExp {ι : Type*}
    (p q : ℝ) (hqp : q ≠ p) (t : Finset ι → ℝ) (I : Finset ι) :
    tmdhMean p q
      (fun S ↦ ∑ T ∈ S.powerset, (q - p) ^ T.card * p ^ (S.card - T.card) * t T) I = t I := by
  classical
  rw [tmdhMean]
  have hinner :
      (∑ S ∈ I.powerset,
        (-p) ^ (I.card - S.card) *
          ∑ T ∈ S.powerset, (q - p) ^ T.card * p ^ (S.card - T.card) * t T) =
        ∑ S ∈ I.powerset, ∑ T ∈ I.powerset,
          if T ⊆ S then
            (-p) ^ (I.card - S.card) * ((q - p) ^ T.card * p ^ (S.card - T.card) * t T)
          else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun T _ ↦ rfl
    ext T
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hTS ↦ ⟨hTS.trans hS, hTS⟩, fun ⟨_, hTS⟩ ↦ hTS⟩
  rw [hinner, Finset.sum_comm]
  have hcollapse :
      (∑ T ∈ I.powerset, ∑ S ∈ I.powerset,
        if T ⊆ S then
          (-p) ^ (I.card - S.card) * ((q - p) ^ T.card * p ^ (S.card - T.card) * t T)
        else 0) =
        (q - p) ^ I.card * t I := by
    have hT : ∀ T ∈ I.powerset,
        (∑ S ∈ I.powerset,
          if T ⊆ S then
            (-p) ^ (I.card - S.card) * ((q - p) ^ T.card * p ^ (S.card - T.card) * t T)
          else 0) =
          if T = I then (q - p) ^ I.card * t I else 0 := by
      intro T hTmem
      have hTI : T ⊆ I := Finset.mem_powerset.1 hTmem
      have hterm : ∀ S : Finset ι,
          (if T ⊆ S then
            (-p) ^ (I.card - S.card) * ((q - p) ^ T.card * p ^ (S.card - T.card) * t T)
          else 0) =
            if T ⊆ S then
              ((q - p) ^ T.card * t T) * ((-p) ^ (I.card - S.card) * p ^ (S.card - T.card))
            else 0 := by
        intro S
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum,
        sum_powerset_filter_subset_neg_mul_pow p I T hTI]
      split_ifs with hEq
      · subst hEq
        ring
      · ring
    rw [Finset.sum_congr rfl hT, Finset.sum_ite_eq' I.powerset I,
      ite_eq_left (Finset.mem_powerset.2 Finset.Subset.rfl)]
  rw [hcollapse, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (sub_ne_zero.2 hqp), one_pow, one_mul]

/-- Unbiasedness of `tmdhEstimator` under `pmdhMeasure`: for `q ≠ p`, the expectation of
`tmdhEstimator N p q I` equals the ground-truth co-occurrence count `trueCoocc B I`. -/
theorem pmdh_integral_tmdhEstimator {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (I : Finset ι) (p q : ℝ) (hqp : q ≠ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, tmdhEstimator N p q I ω ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 =
      (trueCoocc B I : ℝ) := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  change ∫ ω, tmdhEstimator N p q I ω ∂μ = _
  simp_rw [tmdhEstimator_def, tmdhMean_def]
  rw [integral_const_mul, integral_finsetSum I.powerset fun S _ ↦
    ((memLp_two_cooccCount μ S).const_mul _).integrable one_le_two]
  have hterm : ∀ S ∈ I.powerset,
      (∫ ω, (-p) ^ (I.card - S.card) * cooccCount S ω ∂μ) =
        (-p) ^ (I.card - S.card) *
          ∑ T ∈ S.powerset, (q - p) ^ T.card * p ^ (S.card - T.card) * (trueCoocc B T : ℝ) := by
    intro S _
    rw [integral_const_mul, pmdh_exp_coocc B S p q hp0 hp1 hq0 hq1]
  rw [Finset.sum_congr rfl hterm]
  exact tmdhMean_pmdhExp p q hqp (fun S ↦ (trueCoocc B S : ℝ)) I

/-! ### Plug-In PMDH Covariance and Posterior Sandwich -/

/-- Plug-in PMDH covariance estimator `V(c_J(μ), c_{J'}(μ))` obtained by substituting the TMDH mean
estimates `tmdhMean p q c S` for ground-truth counts in the PMDH covariance formula. -/
@[expose]
def pmdhPlugInCov {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) : ℝ :=
  ∑ S ∈ (J ∪ J').powerset,
    tmdhMean p q c S * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
      (1 - (q + p) ^ (S ∩ (J ∩ J')).card * p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))

/-- Defining formula for `pmdhPlugInCov`. -/
theorem pmdhPlugInCov_def {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) :
    pmdhPlugInCov p q c J J' =
      ∑ S ∈ (J ∪ J').powerset,
        tmdhMean p q c S * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) :=
  rfl

@[simp]
theorem pmdhPlugInCov_empty_left {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J' : Finset ι) :
    pmdhPlugInCov p q c ∅ J' = 0 := by
  simp [pmdhPlugInCov]

@[simp]
theorem pmdhPlugInCov_empty_right {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J : Finset ι) :
    pmdhPlugInCov p q c J ∅ = 0 := by
  simp [pmdhPlugInCov]

private lemma pmdhPlugInCov_inner_sum {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (J J' S' : Finset ι) (hS'U : S' ⊆ J ∪ J') :
    (∑ S ∈ (J ∪ J').powerset.filter (S' ⊆ ·),
      (-p) ^ (S.card - S'.card) * p ^ ((J ∪ J').card - S.card) *
        (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
          p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))) =
      if symmDiff J J' ⊆ S' then
        p ^ ((J ∪ J').card - S'.card) *
          ((if (J ∩ J') \ S' = ∅ then (1 : ℝ) else 0) -
            (q + p) ^ (S' ∩ (J ∩ J')).card * (-q) ^ ((J ∩ J') \ S').card)
      else 0 := by
  let U := J ∪ J'
  let V := J ∩ J'
  let Δ := symmDiff J J'
  have hΔeq : Δ = U \ V := by
    ext x
    simp only [Δ, U, V, Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hΔU : Δ ⊆ U := hΔeq ▸ Finset.sdiff_subset
  have hVU : V ⊆ U := Finset.inter_subset_union
  have hdisjΔV : Disjoint Δ V := hΔeq ▸ disjoint_sdiff_self_left
  have hbij :
      (∑ S ∈ U.powerset.filter (S' ⊆ ·),
        (-p) ^ (S.card - S'.card) * p ^ (U.card - S.card) *
          (1 - (q + p) ^ (S ∩ V).card * p ^ (V.card - (S ∩ V).card))) =
        ∑ x ∈ (Δ \ S').powerset ×ˢ (V \ S').powerset,
          (-p) ^ ((S' ∪ x.1 ∪ x.2).card - S'.card) * p ^ (U.card - (S' ∪ x.1 ∪ x.2).card) *
            (1 - (q + p) ^ ((S' ∪ x.1 ∪ x.2) ∩ V).card *
              p ^ (V.card - ((S' ∪ x.1 ∪ x.2) ∩ V).card)) := by
    refine Finset.sum_bij (fun S _ ↦ ((S \ S') ∩ Δ, (S \ S') ∩ V)) ?_ ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨fun z hz ↦ by
          simp only [Finset.mem_inter, Finset.mem_sdiff] at hz ⊢
          exact ⟨hz.2, hz.1.2⟩,
        fun z hz ↦ by
          simp only [Finset.mem_inter, Finset.mem_sdiff] at hz ⊢
          exact ⟨hz.2, hz.1.2⟩⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      have h₁ : (S₁ \ S') ∩ Δ = (S₂ \ S') ∩ Δ := congrArg Prod.fst hEq
      have h₂ : (S₁ \ S') ∩ V = (S₂ \ S') ∩ V := congrArg Prod.snd hEq
      ext z
      have hz₁ : z ∈ S₁ ↔ z ∈ S' ∨ ((z ∈ S₁ ∧ z ∉ S') ∧ z ∈ Δ) ∨
          ((z ∈ S₁ ∧ z ∉ S') ∧ z ∈ V) := by
        have hmemU : z ∈ S₁ → z ∈ Δ ∨ z ∈ V := fun hz ↦ by
          have := hS₁.1 hz; rw [hΔeq]; simp only [Finset.mem_sdiff]; tauto
        have hS' : z ∈ S' → z ∈ S₁ := fun hz ↦ hS₁.2 hz
        tauto
      have hz₂ : z ∈ S₂ ↔ z ∈ S' ∨ ((z ∈ S₂ ∧ z ∉ S') ∧ z ∈ Δ) ∨
          ((z ∈ S₂ ∧ z ∉ S') ∧ z ∈ V) := by
        have hmemU : z ∈ S₂ → z ∈ Δ ∨ z ∈ V := fun hz ↦ by
          have := hS₂.1 hz; rw [hΔeq]; simp only [Finset.mem_sdiff]; tauto
        have hS' : z ∈ S' → z ∈ S₂ := fun hz ↦ hS₂.2 hz
        tauto
      have hΔiff : ((z ∈ S₁ ∧ z ∉ S') ∧ z ∈ Δ) ↔ ((z ∈ S₂ ∧ z ∉ S') ∧ z ∈ Δ) := by
        simpa only [Finset.mem_inter, Finset.mem_sdiff] using Finset.ext_iff.1 h₁ z
      have hViff : ((z ∈ S₁ ∧ z ∉ S') ∧ z ∈ V) ↔ ((z ∈ S₂ ∧ z ∉ S') ∧ z ∈ V) := by
        simpa only [Finset.mem_inter, Finset.mem_sdiff] using Finset.ext_iff.1 h₂ z
      rw [hz₁, hz₂, hΔiff, hViff]
    · rintro ⟨T₁, T₂⟩ hx
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
      refine ⟨S' ∪ T₁ ∪ T₂, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, ?_⟩, ?_⟩
      · exact Finset.union_subset
          (Finset.union_subset hS'U (hx.1.trans (Finset.sdiff_subset.trans hΔU)))
          (hx.2.trans (Finset.sdiff_subset.trans hVU))
      · exact Finset.subset_union_left.trans Finset.subset_union_left
      · have hT₁ : ∀ z, z ∈ T₁ → z ∈ Δ ∧ z ∉ S' := fun z hz ↦ Finset.mem_sdiff.1 (hx.1 hz)
        have hT₂ : ∀ z, z ∈ T₂ → z ∈ V ∧ z ∉ S' := fun z hz ↦ Finset.mem_sdiff.1 (hx.2 hz)
        have hdisj : ∀ z, z ∈ Δ → z ∈ V → False :=
          fun z hzΔ hzV ↦ Finset.disjoint_left.1 hdisjΔV hzΔ hzV
        ext z
        · simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨⟨(hz | hz) | hz, hnS'⟩, hzΔ⟩
            · exact absurd hz hnS'
            · exact hz
            · exact absurd hzΔ (fun h ↦ hdisj z h (hT₂ z hz).1)
          · intro hz
            exact ⟨⟨Or.inl (Or.inr hz), (hT₁ z hz).2⟩, (hT₁ z hz).1⟩
        · simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨⟨(hz | hz) | hz, hnS'⟩, hzV⟩
            · exact absurd hz hnS'
            · exact absurd (hT₁ z hz).1 (fun h ↦ hdisj z h hzV)
            · exact hz
          · intro hz
            exact ⟨⟨Or.inr hz, (hT₂ z hz).2⟩, (hT₂ z hz).1⟩
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powerset] at hS
      have hSdecomp : S = S' ∪ ((S \ S') ∩ Δ) ∪ ((S \ S') ∩ V) := by
        ext z
        have hmemU : z ∈ S → z ∈ Δ ∨ z ∈ V := fun hz ↦ by
          have := hS.1 hz; rw [hΔeq]; simp only [Finset.mem_sdiff]; tauto
        have hS' : z ∈ S' → z ∈ S := fun hz ↦ hS.2 hz
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      rw [← hSdecomp]
  rw [hbij]
  have hterm : ∀ x ∈ (Δ \ S').powerset ×ˢ (V \ S').powerset,
      (-p) ^ ((S' ∪ x.1 ∪ x.2).card - S'.card) * p ^ (U.card - (S' ∪ x.1 ∪ x.2).card) *
        (1 - (q + p) ^ ((S' ∪ x.1 ∪ x.2) ∩ V).card *
          p ^ (V.card - ((S' ∪ x.1 ∪ x.2) ∩ V).card)) =
        ((-p) ^ x.1.card * p ^ ((Δ \ S').card - x.1.card)) *
          ((-p) ^ x.2.card * p ^ ((V \ S').card - x.2.card) *
            (1 - (q + p) ^ ((S' ∩ V).card + x.2.card) *
              p ^ ((V \ S').card - x.2.card))) := by
    rintro ⟨T₁, T₂⟩ hx
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hx
    have hdisj₁ : Disjoint S' T₁ :=
      Finset.disjoint_left.2 fun z hzS' hzT₁ ↦ (Finset.mem_sdiff.1 (hx.1 hzT₁)).2 hzS'
    have hdisj₂ : Disjoint (S' ∪ T₁) T₂ := Finset.disjoint_union_left.2
      ⟨Finset.disjoint_left.2 fun z hzS' hzT₂ ↦ (Finset.mem_sdiff.1 (hx.2 hzT₂)).2 hzS',
        hdisjΔV.mono (hx.1.trans Finset.sdiff_subset) (hx.2.trans Finset.sdiff_subset)⟩
    have hcardS : (S' ∪ T₁ ∪ T₂).card = S'.card + T₁.card + T₂.card := by
      rw [Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁]
    have hcardU : U.card = S'.card + (Δ \ S').card + (V \ S').card := by
      have hUeq : U = S' ∪ (Δ \ S') ∪ (V \ S') := by
        ext z
        have hmemU : z ∈ U → z ∈ Δ ∨ z ∈ V := fun hz ↦ by
          rw [hΔeq]; simp only [Finset.mem_sdiff]; tauto
        have hS' : z ∈ S' → z ∈ U := fun hz ↦ hS'U hz
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      have hd₁ : Disjoint S' (Δ \ S') := disjoint_sdiff_self_right
      have hd₂ : Disjoint (S' ∪ (Δ \ S')) (V \ S') := Finset.disjoint_union_left.2
        ⟨disjoint_sdiff_self_right, hdisjΔV.mono Finset.sdiff_subset Finset.sdiff_subset⟩
      rw [hUeq, Finset.card_union_of_disjoint hd₂, Finset.card_union_of_disjoint hd₁]
    have hle₁ : T₁.card ≤ (Δ \ S').card := Finset.card_le_card hx.1
    have hle₂ : T₂.card ≤ (V \ S').card := Finset.card_le_card hx.2
    have hsub₁ : (S' ∪ T₁ ∪ T₂).card - S'.card = T₁.card + T₂.card := by omega
    have hsub₂ : U.card - (S' ∪ T₁ ∪ T₂).card =
        ((Δ \ S').card - T₁.card) + ((V \ S').card - T₂.card) := by omega
    have hinterV : (S' ∪ T₁ ∪ T₂) ∩ V = (S' ∩ V) ∪ T₂ := by
      have hT₁V : ∀ z, z ∈ T₁ → z ∉ V := fun z hzT₁ hzV ↦
        Finset.disjoint_left.1 hdisjΔV (Finset.mem_sdiff.1 (hx.1 hzT₁)).1 hzV
      have hT₂V : ∀ z, z ∈ T₂ → z ∈ V := fun z hzT₂ ↦ (Finset.mem_sdiff.1 (hx.2 hzT₂)).1
      ext z; simp only [Finset.mem_inter, Finset.mem_union]; tauto
    have hdisjSV : Disjoint (S' ∩ V) T₂ := Finset.disjoint_left.2 fun z hzSV hzT₂ ↦
      (Finset.mem_sdiff.1 (hx.2 hzT₂)).2 (Finset.mem_inter.1 hzSV).1
    have hcardSV : ((S' ∪ T₁ ∪ T₂) ∩ V).card = (S' ∩ V).card + T₂.card := by
      rw [hinterV, Finset.card_union_of_disjoint hdisjSV]
    have hcardV : (S' ∩ V).card + (V \ S').card = V.card := by
      have hd : Disjoint (S' ∩ V) (V \ S') := Finset.disjoint_left.2 fun z hz₁ hz₂ ↦
        (Finset.mem_sdiff.1 hz₂).2 (Finset.mem_inter.1 hz₁).1
      rw [← Finset.card_union_of_disjoint hd]
      congr 1
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hsubV : V.card - ((S' ∩ V).card + T₂.card) = (V \ S').card - T₂.card := by omega
    rw [hsub₁, hsub₂, hcardSV, hsubV, pow_add, pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  have hfactor :
      (∑ T₁ ∈ (Δ \ S').powerset, ∑ T₂ ∈ (V \ S').powerset,
        ((-p) ^ T₁.card * p ^ ((Δ \ S').card - T₁.card)) *
          ((-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) *
            (1 - (q + p) ^ ((S' ∩ V).card + T₂.card) *
              p ^ ((V \ S').card - T₂.card)))) =
        (∑ T₁ ∈ (Δ \ S').powerset, (-p) ^ T₁.card * p ^ ((Δ \ S').card - T₁.card)) *
          ∑ T₂ ∈ (V \ S').powerset,
            (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) *
              (1 - (q + p) ^ ((S' ∩ V).card + T₂.card) *
                p ^ ((V \ S').card - T₂.card)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [← Finset.mul_sum]
  rw [hfactor, sum_powerset_neg_mul_pow' p (Δ \ S')]
  by_cases hΔS' : Δ ⊆ S'
  · have hΔempty : (Δ \ S').card = 0 :=
      Finset.card_eq_zero.2 (Finset.sdiff_eq_empty_iff_subset.2 hΔS')
    rw [ite_eq_left hΔS', ite_eq_left hΔempty, one_mul]
    have hUcard : U.card - S'.card = (V \ S').card := by
      have hUeq : U = S' ∪ (V \ S') := by
        ext z
        have hmemU : z ∈ U → z ∈ Δ ∨ z ∈ V := fun hz ↦ by
          rw [hΔeq]; simp only [Finset.mem_sdiff]; tauto
        have hΔ : z ∈ Δ → z ∈ S' := fun hz ↦ hΔS' hz
        have hS' : z ∈ S' → z ∈ U := fun hz ↦ hS'U hz
        simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hUeq, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
      omega
    rw [hUcard]
    have hsubSplit :
        (∑ T₂ ∈ (V \ S').powerset,
          (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) *
            (1 - (q + p) ^ ((S' ∩ V).card + T₂.card) * p ^ ((V \ S').card - T₂.card))) =
          (∑ T₂ ∈ (V \ S').powerset, (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card)) -
            ∑ T₂ ∈ (V \ S').powerset,
              p ^ (V \ S').card * (q + p) ^ (S' ∩ V).card *
                ((-(q + p)) ^ T₂.card * p ^ ((V \ S').card - T₂.card)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
      have hle : T₂.card ≤ (V \ S').card := Finset.card_le_card (Finset.mem_powerset.1 hT₂)
      have hpPow : p ^ T₂.card * p ^ ((V \ S').card - T₂.card) = p ^ (V \ S').card := by
        rw [← pow_add, Nat.add_sub_cancel' hle]
      have hneg1 : (-p) ^ T₂.card = (-1 : ℝ) ^ T₂.card * p ^ T₂.card := by
        rw [neg_eq_neg_one_mul, mul_pow]
      have hneg2 : (-(q + p)) ^ T₂.card = (-1 : ℝ) ^ T₂.card * (q + p) ^ T₂.card := by
        rw [neg_eq_neg_one_mul, mul_pow]
      calc
        (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) *
            (1 - (q + p) ^ ((S' ∩ V).card + T₂.card) * p ^ ((V \ S').card - T₂.card))
            = (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) -
                ((-1 : ℝ) ^ T₂.card * (q + p) ^ T₂.card) *
                  (p ^ T₂.card * p ^ ((V \ S').card - T₂.card)) *
                  (q + p) ^ (S' ∩ V).card * p ^ ((V \ S').card - T₂.card) := by
              rw [hneg1, pow_add]; ring
        _ = (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card) -
                p ^ (V \ S').card * (q + p) ^ (S' ∩ V).card *
                  ((-(q + p)) ^ T₂.card * p ^ ((V \ S').card - T₂.card)) := by
              rw [hpPow, ← hneg2]; ring
    rw [hsubSplit]
    have hsum1 :
        (∑ T₂ ∈ (V \ S').powerset, (-p) ^ T₂.card * p ^ ((V \ S').card - T₂.card)) =
          p ^ (V \ S').card * (if V \ S' = ∅ then (1 : ℝ) else 0) := by
      rw [sum_powerset_neg_mul_pow' p (V \ S')]
      by_cases hV : V \ S' = ∅ <;> simp [hV]
    have hsum2 :
        (∑ T₂ ∈ (V \ S').powerset,
          p ^ (V \ S').card * (q + p) ^ (S' ∩ V).card *
            ((-(q + p)) ^ T₂.card * p ^ ((V \ S').card - T₂.card))) =
          p ^ (V \ S').card * (q + p) ^ (S' ∩ V).card * (-q) ^ (V \ S').card := by
      rw [← Finset.mul_sum, sum_powerset_mul_pow (-(q + p)) p (V \ S')]
      have hqp : -(q + p) + p = -q := by ring
      rw [hqp]
    rw [hsum1, hsum2]
    ring
  · have hΔne : (Δ \ S').card ≠ 0 :=
      fun h ↦ hΔS' (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 h))
    rw [ite_eq_right hΔS', ite_eq_right hΔne, zero_mul]

/-- Appendix identity for `pmdhPlugInCov`: for `q ≠ p`, `pmdhPlugInCov p q c J J'` equals the
sum over `S` with `symmDiff J J' ⊆ S ⊆ J ∪ J'`. -/
theorem pmdhPlugInCov_eq_sum_symmDiff {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) (c : Finset ι → ℝ) (J J' : Finset ι) :
    pmdhPlugInCov p q c J J' =
      ∑ S ∈ (J ∪ J').powerset.filter (symmDiff J J' ⊆ ·),
        c S * p ^ ((J ∪ J').card - S.card) *
          ((if (J ∩ J') \ S = ∅ then (1 : ℝ) else 0) -
            (q + p) ^ (S ∩ (J ∩ J')).card * (-q) ^ ((J ∩ J') \ S).card) := by
  rw [pmdhPlugInCov]
  have hcancel :
      (∑ S ∈ (J ∪ J').powerset,
        tmdhMean p q c S * (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))) =
        ∑ S ∈ (J ∪ J').powerset,
          (∑ S' ∈ S.powerset, (-p) ^ (S.card - S'.card) * c S') *
            p ^ ((J ∪ J').card - S.card) *
            (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
              p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [tmdhMean]
    have hqpInv : (q - p)⁻¹ ^ S.card * (q - p) ^ S.card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (sub_ne_zero.2 hqp), one_pow]
    calc
      (q - p)⁻¹ ^ S.card * (∑ S' ∈ S.powerset, (-p) ^ (S.card - S'.card) * c S') *
          (q - p) ^ S.card * p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))
          = ((q - p)⁻¹ ^ S.card * (q - p) ^ S.card) *
              (∑ S' ∈ S.powerset, (-p) ^ (S.card - S'.card) * c S') *
              p ^ ((J ∪ J').card - S.card) *
              (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
                p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by ring
      _ = (∑ S' ∈ S.powerset, (-p) ^ (S.card - S'.card) * c S') *
              p ^ ((J ∪ J').card - S.card) *
              (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
                p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)) := by rw [hqpInv, one_mul]
  rw [hcancel]
  have hswap :
      (∑ S ∈ (J ∪ J').powerset,
        (∑ S' ∈ S.powerset, (-p) ^ (S.card - S'.card) * c S') *
          p ^ ((J ∪ J').card - S.card) *
          (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
            p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card))) =
        ∑ S ∈ (J ∪ J').powerset, ∑ S' ∈ (J ∪ J').powerset,
          if S' ⊆ S then
            c S' * ((-p) ^ (S.card - S'.card) * p ^ ((J ∪ J').card - S.card) *
              (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
                p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)))
          else 0 := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun S' _ ↦ by ring
    ext S'
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hS' ↦ ⟨hS'.trans hS, hS'⟩, fun ⟨_, hS'⟩ ↦ hS'⟩
  rw [hswap, Finset.sum_comm]
  have hinner :
      (∑ S' ∈ (J ∪ J').powerset, ∑ S ∈ (J ∪ J').powerset,
        if S' ⊆ S then
          c S' * ((-p) ^ (S.card - S'.card) * p ^ ((J ∪ J').card - S.card) *
            (1 - (q + p) ^ (S ∩ (J ∩ J')).card *
              p ^ ((J ∩ J').card - (S ∩ (J ∩ J')).card)))
        else 0) =
        ∑ S' ∈ (J ∪ J').powerset,
          if symmDiff J J' ⊆ S' then
            c S' * p ^ ((J ∪ J').card - S'.card) *
              ((if (J ∩ J') \ S' = ∅ then (1 : ℝ) else 0) -
                (q + p) ^ (S' ∩ (J ∩ J')).card * (-q) ^ ((J ∩ J') \ S').card)
          else 0 := by
    refine Finset.sum_congr rfl fun S' hS' ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum,
      pmdhPlugInCov_inner_sum p q J J' S' (Finset.mem_powerset.1 hS')]
    split_ifs <;> ring
  rw [hinner, ← Finset.sum_filter]

/-- Sandwich covariance estimator `M⁻¹ * Σ̂(c) * (M⁻¹)ᵀ` for column subsets `J` and `J'`. -/
@[expose]
def tmdhCovSandwich {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) : ℝ :=
  (q - p)⁻¹ ^ (J.card + J'.card) *
    ∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
      (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) * pmdhPlugInCov p q c B B'

/-- Defining formula for `tmdhCovSandwich`. -/
theorem tmdhCovSandwich_def {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) :
    tmdhCovSandwich p q c J J' =
      (q - p)⁻¹ ^ (J.card + J'.card) *
        ∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
          (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) * pmdhPlugInCov p q c B B' :=
  rfl

/-- Matrix-sandwich bridge: `(pmdhInvMatrix ι p q * Σ̂ * (pmdhInvMatrix ι p q)ᵀ) J J'` equals
`tmdhCovSandwich p q c J.1 J'.1` on all nonempty subsets `J` and `J'`. -/
theorem tmdhCovSandwich_eq_matrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ℝ) (c : Finset ι → ℝ) (J J' : NonemptySubset ι) :
    (pmdhInvMatrix ι p q *
      (Matrix.of fun A B ↦ pmdhPlugInCov p q c A.1 B.1 :
        Matrix (NonemptySubset ι) (NonemptySubset ι) ℝ) *
      (pmdhInvMatrix ι p q)ᵀ) J J' =
      tmdhCovSandwich p q c J.1 J'.1 := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, pmdhInvMatrix_apply,
    Finset.sum_mul]
  have hterm : ∀ A B : NonemptySubset ι,
      (if B.1 ⊆ J.1 then (q - p)⁻¹ ^ J.1.card * (-p) ^ (J.1.card - B.1.card) else 0) *
          pmdhPlugInCov p q c B.1 A.1 *
        (if A.1 ⊆ J'.1 then (q - p)⁻¹ ^ J'.1.card * (-p) ^ (J'.1.card - A.1.card) else 0) =
        if B.1 ⊆ J.1 then
          if A.1 ⊆ J'.1 then
            (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
              ((-p) ^ (J.1.card - B.1.card) * (-p) ^ (J'.1.card - A.1.card) *
                pmdhPlugInCov p q c B.1 A.1)
          else 0
        else 0 := by
    intro A B
    split_ifs
    · rw [pow_add]
      ring
    · ring
    · ring
    · ring
  rw [Finset.sum_comm]
  have hsum :
      (∑ B : NonemptySubset ι, ∑ A : NonemptySubset ι,
        (if B.1 ⊆ J.1 then (q - p)⁻¹ ^ J.1.card * (-p) ^ (J.1.card - B.1.card) else 0) *
            pmdhPlugInCov p q c B.1 A.1 *
          (if A.1 ⊆ J'.1 then (q - p)⁻¹ ^ J'.1.card * (-p) ^ (J'.1.card - A.1.card) else 0)) =
        (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
          ∑ B ∈ J.1.powerset.erase ∅, ∑ B' ∈ J'.1.powerset.erase ∅,
            (-p) ^ (J.1.card - B.card) * (-p) ^ (J'.1.card - B'.card) *
              pmdhPlugInCov p q c B B' := by
    simp_rw [hterm]
    have houter :
        (∑ B : NonemptySubset ι, ∑ A : NonemptySubset ι,
          if B.1 ⊆ J.1 then
            if A.1 ⊆ J'.1 then
              (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
                ((-p) ^ (J.1.card - B.1.card) * (-p) ^ (J'.1.card - A.1.card) *
                  pmdhPlugInCov p q c B.1 A.1)
            else 0
          else 0) =
          (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
            ∑ B ∈ Finset.univ.filter (fun B : NonemptySubset ι ↦ B.1 ⊆ J.1),
              ∑ A ∈ Finset.univ.filter (fun A : NonemptySubset ι ↦ A.1 ⊆ J'.1),
                (-p) ^ (J.1.card - B.1.card) * (-p) ^ (J'.1.card - A.1.card) *
                  pmdhPlugInCov p q c B.1 A.1 := by
      have h1 : ∀ B : NonemptySubset ι,
          (∑ A : NonemptySubset ι,
            if B.1 ⊆ J.1 then
              if A.1 ⊆ J'.1 then
                (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
                  ((-p) ^ (J.1.card - B.1.card) * (-p) ^ (J'.1.card - A.1.card) *
                    pmdhPlugInCov p q c B.1 A.1)
              else 0
            else 0) =
            if B.1 ⊆ J.1 then
              (q - p)⁻¹ ^ (J.1.card + J'.1.card) *
                ∑ A ∈ Finset.univ.filter (fun A : NonemptySubset ι ↦ A.1 ⊆ J'.1),
                  (-p) ^ (J.1.card - B.1.card) * (-p) ^ (J'.1.card - A.1.card) *
                    pmdhPlugInCov p q c B.1 A.1
            else 0 := by
        intro B
        by_cases hB : B.1 ⊆ J.1
        · simp_rw [ite_eq_left hB, ← Finset.sum_filter, ← Finset.mul_sum]
        · simp [hB]
      simp_rw [h1, ← Finset.sum_filter, ← Finset.mul_sum]
    rw [houter]
    congr 1
    refine Finset.sum_bij (fun B _ ↦ B.1) ?_ ?_ ?_ ?_
    · intro B hB
      rw [Finset.mem_filter] at hB
      exact Finset.mem_erase.2 ⟨B.2.ne_empty, Finset.mem_powerset.2 hB.2⟩
    · intro B₁ _ B₂ _ hEq
      exact NonemptySubset.ext hEq
    · intro B hB
      rw [Finset.mem_erase, Finset.mem_powerset] at hB
      refine ⟨⟨B, Finset.nonempty_iff_ne_empty.2 hB.1⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hB.2⟩, rfl⟩
    · intro B _
      refine Finset.sum_bij (fun B' _ ↦ B'.1) ?_ ?_ ?_ ?_
      · intro B' hB'
        rw [Finset.mem_filter] at hB'
        exact Finset.mem_erase.2 ⟨B'.2.ne_empty, Finset.mem_powerset.2 hB'.2⟩
      · intro B₁' _ B₂' _ hEq
        exact NonemptySubset.ext hEq
      · intro B' hB'
        rw [Finset.mem_erase, Finset.mem_powerset] at hB'
        refine ⟨⟨B', Finset.nonempty_iff_ne_empty.2 hB'.1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hB'.2⟩, rfl⟩
      · intro _ _
        rfl
  rw [hsum, tmdhCovSandwich]
  congr 1
  have hinner : ∀ B : Finset ι,
      (∑ B' ∈ J'.1.powerset.erase ∅,
        (-p) ^ (J.1.card - B.card) * (-p) ^ (J'.1.card - B'.card) * pmdhPlugInCov p q c B B') =
        ∑ B' ∈ J'.1.powerset,
          (-p) ^ (J.1.card - B.card) * (-p) ^ (J'.1.card - B'.card) *
            pmdhPlugInCov p q c B B' := by
    intro B
    rw [← Finset.add_sum_erase J'.1.powerset _ (Finset.empty_mem_powerset J'.1),
      pmdhPlugInCov_empty_right, mul_zero, zero_add]
  simp_rw [hinner]
  rw [← Finset.add_sum_erase J.1.powerset _ (Finset.empty_mem_powerset J.1)]
  have hemptyL :
      (∑ B' ∈ J'.1.powerset,
        (-p) ^ (J.1.card - (∅ : Finset ι).card) * (-p) ^ (J'.1.card - B'.card) *
          pmdhPlugInCov p q c ∅ B') = 0 := by
    refine Finset.sum_eq_zero fun B' _ ↦ ?_
    rw [pmdhPlugInCov_empty_left, mul_zero]
  rw [hemptyL, zero_add]

/-! ### TMDH Covariance Theorem and Sampling Covariance Unbiasedness -/

/-- Closed-form TMDH covariance estimator `V(t_J, t_{J'})` for two arbitrary column subsets
`J` and `J'`. -/
@[expose]
def tmdhCov {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) : ℝ :=
  (q - p)⁻¹ ^ (J.card + J'.card) *
    ∑ S ∈ (J ∪ J').powerset,
      c S * (-p) ^ ((J ∪ J').card - S.card) *
        ((-p) ^ ((J ∩ J') \ S).card * (1 - 2 * p) ^ ((J ∩ J') ∩ S).card -
          (q - p) ^ (J ∩ J').card)

/-- Defining formula for `tmdhCov`. -/
theorem tmdhCov_def {ι : Type*} [DecidableEq ι] (p q : ℝ) (c : Finset ι → ℝ)
    (J J' : Finset ι) :
    tmdhCov p q c J J' =
      (q - p)⁻¹ ^ (J.card + J'.card) *
        ∑ S ∈ (J ∪ J').powerset,
          c S * (-p) ^ ((J ∪ J').card - S.card) *
            ((-p) ^ ((J ∩ J') \ S).card * (1 - 2 * p) ^ ((J ∩ J') ∩ S).card -
              (q - p) ^ (J ∩ J').card) :=
  rfl

/-- Measurability of the TMDH covariance estimator evaluated on empirical PMDH counts. -/
theorem measurable_tmdhCov_coocc (N : ℕ) {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (J J' : Finset ι) :
    Measurable fun ω : Fin N → ι → Bool ↦ tmdhCov p q (fun S ↦ cooccCount S ω) J J' := by
  simp_rw [tmdhCov_def]
  exact (Finset.measurable_sum (J ∪ J').powerset fun S _ ↦
    ((measurable_cooccCount S).mul_const _).mul_const _).const_mul _

private lemma prod_boole_forall {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (if ∀ x : α, P x then (1 : ℝ) else 0) = ∏ x : α, if P x then (1 : ℝ) else 0 := by
  by_cases h : ∀ x : α, P x
  · rw [ite_eq_left h]
    exact (Finset.prod_eq_one fun x _ ↦ ite_eq_left (h x)).symm
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

private lemma pow_card_filter_univ {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (a : ℝ) :
    a ^ (Finset.univ.filter P).card = ∏ x : α, if P x then a else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma card_eq_card_filter_univ {ι : Type*} {U A : Finset ι} (hAU : A ⊆ U)
    (Q : ↥U → Prop) [DecidablePred Q] (hQ : ∀ x : ↥U, x.1 ∈ A ↔ Q x) :
    A.card = (Finset.univ.filter Q).card := by
  symm
  refine Finset.card_bij (fun (x : ↥U) _ ↦ x.1) ?_ ?_ ?_
  · intro x hx
    exact (hQ x).2 (Finset.mem_filter.1 hx).2
  · intro x₁ _ x₂ _ hEq
    exact Subtype.ext hEq
  · intro z hz
    exact ⟨⟨z, hAU hz⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hQ ⟨z, hAU hz⟩).1 hz⟩, rfl⟩

private lemma tmdhCovSandwich_inner_eq {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (J J' S : Finset ι) (hSU : S ⊆ J ∪ J') :
    (∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
      if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
        (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
          p ^ ((B ∪ B').card - S.card) *
            ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
              (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card)
      else 0) =
      (-p) ^ ((J ∪ J').card - S.card) *
        ((-p) ^ ((J ∩ J') \ S).card * (1 - 2 * p) ^ ((J ∩ J') ∩ S).card -
          (q - p) ^ (J ∩ J').card) := by
  let U := J ∪ J'
  let subL : (↥U → Bool × Bool) → Finset ι := fun f ↦
    (Finset.univ.filter fun x : ↥U ↦ (f x).1 = true).map ⟨Subtype.val, Subtype.val_injective⟩
  let subR : (↥U → Bool × Bool) → Finset ι := fun f ↦
    (Finset.univ.filter fun x : ↥U ↦ (f x).2 = true).map ⟨Subtype.val, Subtype.val_injective⟩
  have hmemL : ∀ f (x : ↥U), x.1 ∈ subL f ↔ (f x).1 = true := fun f x ↦ by simp [subL]
  have hmemR : ∀ f (x : ↥U), x.1 ∈ subR f ↔ (f x).2 = true := fun f x ↦ by simp [subR]
  have hsubLU : ∀ f, subL f ⊆ U := fun f z hz ↦ by
    rcases Finset.mem_map.1 hz with ⟨x, _, rfl⟩; exact x.2
  have hsubRU : ∀ f, subR f ⊆ U := fun f z hz ↦ by
    rcases Finset.mem_map.1 hz with ⟨x, _, rfl⟩; exact x.2
  have hbij :
      (∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
        if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
          (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
            p ^ ((B ∪ B').card - S.card) *
              ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card)
        else 0) =
        ∑ f : ↥U → Bool × Bool,
          if (subL f ⊆ J ∧ subR f ⊆ J') ∧ symmDiff (subL f) (subR f) ⊆ S ∧
              S ⊆ subL f ∪ subR f then
            (-p) ^ (J.card - (subL f).card) * (-p) ^ (J'.card - (subR f).card) *
              p ^ ((subL f ∪ subR f).card - S.card) *
                ((if (subL f ∩ subR f) \ S = ∅ then (1 : ℝ) else 0) -
                  (q + p) ^ (S ∩ (subL f ∩ subR f)).card *
                    (-q) ^ ((subL f ∩ subR f) \ S).card)
          else 0 := by
    rw [← Finset.sum_product']
    have hbijF :
        (∑ x ∈ J.powerset ×ˢ J'.powerset,
          if symmDiff x.1 x.2 ⊆ S ∧ S ⊆ x.1 ∪ x.2 then
            (-p) ^ (J.card - x.1.card) * (-p) ^ (J'.card - x.2.card) *
              p ^ ((x.1 ∪ x.2).card - S.card) *
                ((if (x.1 ∩ x.2) \ S = ∅ then (1 : ℝ) else 0) -
                  (q + p) ^ (S ∩ (x.1 ∩ x.2)).card * (-q) ^ ((x.1 ∩ x.2) \ S).card)
          else 0) =
          ∑ f ∈ Finset.univ.filter (fun f : ↥U → Bool × Bool ↦ subL f ⊆ J ∧ subR f ⊆ J'),
            if symmDiff (subL f) (subR f) ⊆ S ∧ S ⊆ subL f ∪ subR f then
              (-p) ^ (J.card - (subL f).card) * (-p) ^ (J'.card - (subR f).card) *
                p ^ ((subL f ∪ subR f).card - S.card) *
                  ((if (subL f ∩ subR f) \ S = ∅ then (1 : ℝ) else 0) -
                    (q + p) ^ (S ∩ (subL f ∩ subR f)).card *
                      (-q) ^ ((subL f ∩ subR f) \ S).card)
            else 0 := by
      symm
      refine Finset.sum_bij (fun f _ ↦ (subL f, subR f)) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
        exact hf.2
      · intro f₁ _ f₂ _ hEq
        ext x
        · have hx := Finset.ext_iff.1 (congrArg Prod.fst hEq) x.1
          rw [hmemL, hmemL] at hx
          exact Bool.eq_iff_iff.2 hx
        · have hx := Finset.ext_iff.1 (congrArg Prod.snd hEq) x.1
          rw [hmemR, hmemR] at hx
          exact Bool.eq_iff_iff.2 hx
      · rintro ⟨B, B'⟩ hBB'
        rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBB'
        let f₀ : ↥U → Bool × Bool := fun x ↦ (decide (x.1 ∈ B), decide (x.1 ∈ B'))
        have hL : subL f₀ = B := by
          ext z
          simp only [subL, f₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            decide_eq_true_eq, true_and, Function.Embedding.coeFn_mk, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun hzB ↦ ⟨Finset.subset_union_left (hBB'.1 hzB), hzB⟩⟩
        have hR : subR f₀ = B' := by
          ext z
          simp only [subR, f₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            decide_eq_true_eq, true_and, Function.Embedding.coeFn_mk, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun hzB' ↦ ⟨Finset.subset_union_right (hBB'.2 hzB'), hzB'⟩⟩
        have hLsub : subL f₀ ⊆ J := by rw [hL]; exact hBB'.1
        have hRsub : subR f₀ ⊆ J' := by rw [hR]; exact hBB'.2
        exact ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hLsub, hRsub⟩, Prod.ext hL hR⟩
      · intro _ _
        rfl
    rw [hbijF, Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h1 : subL f ⊆ J ∧ subR f ⊆ J' <;> by_cases h2 :
        symmDiff (subL f) (subR f) ⊆ S ∧ S ⊆ subL f ∪ subR f <;> simp [h1, h2]
  rw [hbij]
  let Pbase : ↥U → Bool × Bool → Prop := fun x y ↦
    (y.1 = true → x.1 ∈ J) ∧ (y.2 = true → x.1 ∈ J') ∧
      (if x.1 ∈ S then (y.1 = true ∨ y.2 = true) else (y.1 = y.2))
  let g1 : ↥U → Bool × Bool → ℝ := fun x y ↦
    if Pbase x y ∧ ¬ (x.1 ∉ S ∧ y.1 = true ∧ y.2 = true) then
      (if x.1 ∈ J ∧ y.1 = false then -p else 1) *
        (if x.1 ∈ J' ∧ y.2 = false then -p else 1) *
        (if (y.1 = true ∨ y.2 = true) ∧ x.1 ∉ S then p else 1)
    else 0
  let g2 : ↥U → Bool × Bool → ℝ := fun x y ↦
    if Pbase x y then
      (if x.1 ∈ J ∧ y.1 = false then -p else 1) *
        (if x.1 ∈ J' ∧ y.2 = false then -p else 1) *
        (if (y.1 = true ∨ y.2 = true) ∧ x.1 ∉ S then p else 1) *
        (if x.1 ∈ S ∧ y.1 = true ∧ y.2 = true then q + p else 1) *
        (if x.1 ∉ S ∧ y.1 = true ∧ y.2 = true then -q else 1)
    else 0
  have hsplitF :
      (∑ f : ↥U → Bool × Bool,
        if (subL f ⊆ J ∧ subR f ⊆ J') ∧ symmDiff (subL f) (subR f) ⊆ S ∧
            S ⊆ subL f ∪ subR f then
          (-p) ^ (J.card - (subL f).card) * (-p) ^ (J'.card - (subR f).card) *
            p ^ ((subL f ∪ subR f).card - S.card) *
              ((if (subL f ∩ subR f) \ S = ∅ then (1 : ℝ) else 0) -
                (q + p) ^ (S ∩ (subL f ∩ subR f)).card *
                  (-q) ^ ((subL f ∩ subR f) \ S).card)
        else 0) =
        (∑ f : ↥U → Bool × Bool, ∏ x : ↥U, g1 x (f x)) -
          ∑ f : ↥U → Bool × Bool, ∏ x : ↥U, g2 x (f x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have hPbase : ((subL f ⊆ J ∧ subR f ⊆ J') ∧
        symmDiff (subL f) (subR f) ⊆ S ∧ S ⊆ subL f ∪ subR f) ↔
        ∀ x : ↥U, Pbase x (f x) := by
      constructor
      · rintro ⟨⟨hL, hR⟩, hsymm, hS⟩ x
        refine ⟨fun hx1 ↦ hL ((hmemL f x).2 hx1), fun hx2 ↦ hR ((hmemR f x).2 hx2), ?_⟩
        by_cases hxS : x.1 ∈ S
        · rw [ite_eq_left hxS]
          rcases Finset.mem_union.1 (hS hxS) with hx | hx
          · exact Or.inl ((hmemL f x).1 hx)
          · exact Or.inr ((hmemR f x).1 hx)
        · rw [ite_eq_right hxS]
          have hnot : x.1 ∉ symmDiff (subL f) (subR f) := fun h ↦ hxS (hsymm h)
          rw [Finset.mem_symmDiff, not_or, not_and, not_and] at hnot
          exact Bool.eq_iff_iff.2
            ⟨fun h1 ↦ Classical.byContradiction fun h2 ↦ hnot.1 ((hmemL f x).2 h1)
              (fun hR' ↦ h2 ((hmemR f x).1 hR')),
             fun h2 ↦ Classical.byContradiction fun h1 ↦ hnot.2 ((hmemR f x).2 h2)
              (fun hL' ↦ h1 ((hmemL f x).1 hL'))⟩
      · intro h
        have hL : subL f ⊆ J := fun z hz ↦
          (h ⟨z, hsubLU f hz⟩).1 ((hmemL f ⟨z, hsubLU f hz⟩).1 hz)
        have hR : subR f ⊆ J' := fun z hz ↦
          (h ⟨z, hsubRU f hz⟩).2.1 ((hmemR f ⟨z, hsubRU f hz⟩).1 hz)
        refine ⟨⟨hL, hR⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · have hzU : z ∈ U := Finset.union_subset (hsubLU f) (hsubRU f)
            (Finset.symmDiff_subset_union hz)
          by_contra hzS
          have hfx := (h ⟨z, hzU⟩).2.2
          rw [ite_eq_right hzS] at hfx
          have hiff : z ∈ subL f ↔ z ∈ subR f := by
            rw [hmemL f ⟨z, hzU⟩, hmemR f ⟨z, hzU⟩, hfx]
          rw [Finset.mem_symmDiff] at hz
          tauto
        · have hfx := (h ⟨z, hSU hz⟩).2.2
          rw [ite_eq_left hz] at hfx
          rcases hfx with h1 | h2
          · exact Finset.mem_union_left _ ((hmemL f ⟨z, hSU hz⟩).2 h1)
          · exact Finset.mem_union_right _ ((hmemR f ⟨z, hSU hz⟩).2 h2)
    have hdisjEmpty : ((subL f ∩ subR f) \ S = ∅) ↔
        ∀ x : ↥U, ¬ (x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true) := by
      constructor
      · intro h x ⟨hxS, hx1, hx2⟩
        have hxmem : x.1 ∈ (subL f ∩ subR f) \ S :=
          Finset.mem_sdiff.2 ⟨Finset.mem_inter.2 ⟨(hmemL f x).2 hx1, (hmemR f x).2 hx2⟩, hxS⟩
        rw [h] at hxmem
        exact Finset.notMem_empty x.1 hxmem
      · intro h
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [Finset.mem_sdiff, Finset.mem_inter] at hz
        have hzU : z ∈ U := hsubLU f hz.1.1
        exact h ⟨z, hzU⟩ ⟨hz.2, (hmemL f ⟨z, hzU⟩).1 hz.1.1, (hmemR f ⟨z, hzU⟩).1 hz.1.2⟩
    by_cases hcond : (subL f ⊆ J ∧ subR f ⊆ J') ∧
        symmDiff (subL f) (subR f) ⊆ S ∧ S ⊆ subL f ∪ subR f
    · rw [ite_eq_left hcond]
      have hforall := hPbase.1 hcond
      have hJcard : J.card - (subL f).card =
          (Finset.univ.filter fun x : ↥U ↦ x.1 ∈ J ∧ (f x).1 = false).card := by
        rw [← Finset.card_sdiff_of_subset hcond.1.1]
        exact card_eq_card_filter_univ (Finset.sdiff_subset.trans Finset.subset_union_left) _
          fun x ↦ by simp [Finset.mem_sdiff, hmemL f x]
      have hJ'card : J'.card - (subR f).card =
          (Finset.univ.filter fun x : ↥U ↦ x.1 ∈ J' ∧ (f x).2 = false).card := by
        rw [← Finset.card_sdiff_of_subset hcond.1.2]
        exact card_eq_card_filter_univ (Finset.sdiff_subset.trans Finset.subset_union_right) _
          fun x ↦ by simp [Finset.mem_sdiff, hmemR f x]
      have hUcard : (subL f ∪ subR f).card - S.card =
          (Finset.univ.filter fun x : ↥U ↦ ((f x).1 = true ∨ (f x).2 = true) ∧ x.1 ∉ S).card := by
        rw [← Finset.card_sdiff_of_subset hcond.2.2]
        exact card_eq_card_filter_univ
          (Finset.sdiff_subset.trans (Finset.union_subset (hsubLU f) (hsubRU f))) _
          fun x ↦ by simp [Finset.mem_sdiff, Finset.mem_union, hmemL f x, hmemR f x]
      have hSVcard : (S ∩ (subL f ∩ subR f)).card =
          (Finset.univ.filter fun x : ↥U ↦ x.1 ∈ S ∧ (f x).1 = true ∧ (f x).2 = true).card :=
        card_eq_card_filter_univ (Finset.inter_subset_left.trans hSU) _
          fun x ↦ by simp [Finset.mem_inter, hmemL f x, hmemR f x]
      have hVScard : ((subL f ∩ subR f) \ S).card =
          (Finset.univ.filter fun x : ↥U ↦ x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true).card :=
        card_eq_card_filter_univ
          (Finset.sdiff_subset.trans (Finset.inter_subset_left.trans (hsubLU f))) _
          fun x ↦ by simp [Finset.mem_sdiff, Finset.mem_inter, hmemL f x, hmemR f x]; tauto
      have hprod2 : (∏ x : ↥U, g2 x (f x)) =
          (-p) ^ (J.card - (subL f).card) * (-p) ^ (J'.card - (subR f).card) *
            p ^ ((subL f ∪ subR f).card - S.card) *
              ((q + p) ^ (S ∩ (subL f ∩ subR f)).card *
                (-q) ^ ((subL f ∩ subR f) \ S).card) := by
        have hg2 : (∏ x : ↥U, g2 x (f x)) =
            ∏ x : ↥U,
              (if x.1 ∈ J ∧ (f x).1 = false then -p else 1) *
                (if x.1 ∈ J' ∧ (f x).2 = false then -p else 1) *
                (if ((f x).1 = true ∨ (f x).2 = true) ∧ x.1 ∉ S then p else 1) *
                (if x.1 ∈ S ∧ (f x).1 = true ∧ (f x).2 = true then q + p else 1) *
                (if x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true then -q else 1) :=
          Finset.prod_congr rfl fun x _ ↦ ite_eq_left (hforall x)
        rw [hg2]
        simp only [Finset.prod_mul_distrib, ← pow_card_filter_univ,
          ← hJcard, ← hJ'card, ← hUcard, ← hSVcard, ← hVScard]
        ring
      have hprod1 : (∏ x : ↥U, g1 x (f x)) =
          (-p) ^ (J.card - (subL f).card) * (-p) ^ (J'.card - (subR f).card) *
            p ^ ((subL f ∪ subR f).card - S.card) *
              (if (subL f ∩ subR f) \ S = ∅ then (1 : ℝ) else 0) := by
        have hg1 : (∏ x : ↥U, g1 x (f x)) =
            ∏ x : ↥U,
              (if ¬ (x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true) then (1 : ℝ) else 0) *
                ((if x.1 ∈ J ∧ (f x).1 = false then -p else 1) *
                  (if x.1 ∈ J' ∧ (f x).2 = false then -p else 1) *
                  (if ((f x).1 = true ∨ (f x).2 = true) ∧ x.1 ∉ S then p else 1)) := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          dsimp only [g1]
          by_cases hneg : ¬ (x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true)
          · rw [ite_eq_left ⟨hforall x, hneg⟩, ite_eq_left hneg, one_mul]
          · rw [ite_eq_right (fun h ↦ hneg h.2), ite_eq_right hneg, zero_mul]
        have hite :
            (if ∀ x : ↥U, ¬ (x.1 ∉ S ∧ (f x).1 = true ∧ (f x).2 = true) then (1 : ℝ) else 0) =
              if (subL f ∩ subR f) \ S = ∅ then 1 else 0 :=
          ite_congr (propext hdisjEmpty.symm) (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hg1, Finset.prod_mul_distrib, ← prod_boole_forall, hite]
        simp only [Finset.prod_mul_distrib, ← pow_card_filter_univ,
          ← hJcard, ← hJ'card, ← hUcard]
        ring
      rw [hprod1, hprod2]
      ring
    · rw [ite_eq_right hcond]
      have hnot : ¬ ∀ x : ↥U, Pbase x (f x) := fun h ↦ hcond (hPbase.2 h)
      push Not at hnot
      obtain ⟨x₀, hx₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right fun h ↦ hx₀ h.1),
        Finset.prod_eq_zero (Finset.mem_univ x₀) (ite_eq_right hx₀), sub_zero]
  rw [hsplitF, ← Fintype.prod_sum, ← Fintype.prod_sum]
  have hUcard : (J ∪ J').card - S.card = (Finset.univ.filter fun x : ↥U ↦ x.1 ∉ S).card := by
    rw [← Finset.card_sdiff_of_subset hSU]
    exact card_eq_card_filter_univ Finset.sdiff_subset _ fun x ↦ by simp [Finset.mem_sdiff]
  have hVScard : ((J ∩ J') \ S).card =
      (Finset.univ.filter fun x : ↥U ↦ (x.1 ∈ J ∧ x.1 ∈ J') ∧ x.1 ∉ S).card :=
    card_eq_card_filter_univ (Finset.sdiff_subset.trans Finset.inter_subset_union) _
      fun x ↦ by simp [Finset.mem_sdiff, Finset.mem_inter]
  have hVS'card : ((J ∩ J') ∩ S).card =
      (Finset.univ.filter fun x : ↥U ↦ (x.1 ∈ J ∧ x.1 ∈ J') ∧ x.1 ∈ S).card :=
    card_eq_card_filter_univ (Finset.inter_subset_left.trans Finset.inter_subset_union) _
      fun x ↦ by simp [Finset.mem_inter, and_assoc]
  have hVcard : (J ∩ J').card =
      (Finset.univ.filter fun x : ↥U ↦ x.1 ∈ J ∧ x.1 ∈ J').card :=
    card_eq_card_filter_univ Finset.inter_subset_union _ fun x ↦ by simp [Finset.mem_inter]
  have hterm1 :
      (∏ x : ↥U, ∑ y : Bool × Bool, g1 x y) =
        (-p) ^ ((J ∪ J').card - S.card) *
          ((-p) ^ ((J ∩ J') \ S).card * (1 - 2 * p) ^ ((J ∩ J') ∩ S).card) := by
    rw [hUcard, hVScard, hVS'card,
      pow_card_filter_univ (fun x : ↥U ↦ x.1 ∉ S) (-p),
      pow_card_filter_univ (fun x : ↥U ↦ (x.1 ∈ J ∧ x.1 ∈ J') ∧ x.1 ∉ S) (-p),
      pow_card_filter_univ (fun x : ↥U ↦ (x.1 ∈ J ∧ x.1 ∈ J') ∧ x.1 ∈ S) (1 - 2 * p),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, g1, Pbase]
    rcases Finset.mem_union.1 x.2 with hxJ | hxJ'
    · by_cases hxJ' : x.1 ∈ J' <;> by_cases hxS : x.1 ∈ S <;>
        simp [hxJ, hxJ', hxS]
      ring
    · by_cases hxJ : x.1 ∈ J <;> by_cases hxS : x.1 ∈ S <;>
        simp [hxJ, hxJ', hxS]
      ring
  have hterm2 :
      (∏ x : ↥U, ∑ y : Bool × Bool, g2 x y) =
        (-p) ^ ((J ∪ J').card - S.card) * (q - p) ^ (J ∩ J').card := by
    rw [hUcard, hVcard,
      pow_card_filter_univ (fun x : ↥U ↦ x.1 ∉ S) (-p),
      pow_card_filter_univ (fun x : ↥U ↦ x.1 ∈ J ∧ x.1 ∈ J') (q - p),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, g2, Pbase]
    rcases Finset.mem_union.1 x.2 with hxJ | hxJ'
    · (by_cases hxJ' : x.1 ∈ J' <;> by_cases hxS : x.1 ∈ S <;>
        simp [hxJ, hxJ', hxS]) <;> ring
    · (by_cases hxJ : x.1 ∈ J <;> by_cases hxS : x.1 ∈ S <;>
        simp [hxJ, hxJ', hxS]) <;> ring
  rw [hterm1, hterm2]
  ring

/-- TMDH Covariance Theorem: for all `p, q : ℝ` with `q ≠ p`, the sandwich estimator
`tmdhCovSandwich p q c J J'` equals `tmdhCov p q c J J'`. -/
theorem tmdhCovSandwich_eq_tmdhCov {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (hqp : q ≠ p) (c : Finset ι → ℝ) (J J' : Finset ι) :
    tmdhCovSandwich p q c J J' = tmdhCov p q c J J' := by
  rw [tmdhCovSandwich, tmdhCov]
  congr 1
  simp_rw [pmdhPlugInCov_eq_sum_symmDiff p q hqp c]
  have hrewrite :
      (∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
        (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
          ∑ S ∈ (B ∪ B').powerset.filter (symmDiff B B' ⊆ ·),
            c S * p ^ ((B ∪ B').card - S.card) *
              ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card)) =
        ∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset, ∑ S ∈ (J ∪ J').powerset,
          if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
            c S * ((-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
              p ^ ((B ∪ B').card - S.card) *
                ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                  (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card))
          else 0 := by
    refine Finset.sum_congr rfl fun B hB ↦ Finset.sum_congr rfl fun B' hB' ↦ ?_
    have hBJU : B ∪ B' ⊆ J ∪ J' :=
      Finset.union_subset_union (Finset.mem_powerset.1 hB) (Finset.mem_powerset.1 hB')
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun S _ ↦ by ring
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hSBB', hsymm⟩ ↦ ⟨hSBB'.trans hBJU, hsymm, hSBB'⟩,
      fun ⟨_, hsymm, hSBB'⟩ ↦ ⟨hSBB', hsymm⟩⟩
  rw [hrewrite]
  have hswap :
      (∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset, ∑ S ∈ (J ∪ J').powerset,
        if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
          c S * ((-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
            p ^ ((B ∪ B').card - S.card) *
              ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card))
        else 0) =
        ∑ S ∈ (J ∪ J').powerset, ∑ B ∈ J.powerset, ∑ B' ∈ J'.powerset,
          c S *
            (if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
              (-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
                p ^ ((B ∪ B').card - S.card) *
                  ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                    (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card)
            else 0) := by
    rw [Finset.sum_comm]
    have h1 : ∀ B' ∈ J'.powerset,
        (∑ B ∈ J.powerset, ∑ S ∈ (J ∪ J').powerset,
          if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
            c S * ((-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
              p ^ ((B ∪ B').card - S.card) *
                ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                  (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card))
          else 0) =
          ∑ S ∈ (J ∪ J').powerset, ∑ B ∈ J.powerset,
            if symmDiff B B' ⊆ S ∧ S ⊆ B ∪ B' then
              c S * ((-p) ^ (J.card - B.card) * (-p) ^ (J'.card - B'.card) *
                p ^ ((B ∪ B').card - S.card) *
                  ((if (B ∩ B') \ S = ∅ then (1 : ℝ) else 0) -
                    (q + p) ^ (S ∩ (B ∩ B')).card * (-q) ^ ((B ∩ B') \ S).card))
            else 0 := fun _ _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun B' _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  simp_rw [← Finset.mul_sum]
  rw [tmdhCovSandwich_inner_eq p q J J' S (Finset.mem_powerset.1 hS)]
  ring

/-- Unbiasedness of `pmdhPlugInCov` for the PMDH co-occurrence covariance when `q ≠ p`. -/
theorem pmdh_integral_pmdhPlugInCov {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (J J' : Finset ι) (p q : ℝ) (hqp : q ≠ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∫ ω, pmdhPlugInCov p q (fun S ↦ cooccCount S ω) J J'
        ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 =
      cov[cooccCount J, cooccCount J'; pmdhMeasure B p q hp0 hp1 hq0 hq1] := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  change ∫ ω, pmdhPlugInCov p q (fun S ↦ cooccCount S ω) J J' ∂μ = _
  simp_rw [pmdhPlugInCov_def, ← tmdhEstimator_def]
  rw [integral_finsetSum (J ∪ J').powerset fun S _ ↦
    (((memLp_two_tmdhEstimator N μ p q S).mul_const _).mul_const _).mul_const _ |>.integrable
      one_le_two]
  rw [pmdh_cov_coocc B J J' p q hp0 hp1 hq0 hq1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [integral_mul_const, integral_mul_const, integral_mul_const,
    pmdh_integral_tmdhEstimator B S p q hqp hp0 hp1 hq0 hq1]

/-- Unbiasedness of `tmdhCov` for the sampling covariance of `tmdhEstimator` under
`pmdhMeasure` when `q ≠ p`. -/
theorem pmdh_cov_tmdhEstimator_eq_integral_tmdhCov {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Fin N → Finset ι) (J J' : Finset ι) (p q : ℝ) (hqp : q ≠ p)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cov[tmdhEstimator N p q J, tmdhEstimator N p q J'; pmdhMeasure B p q hp0 hp1 hq0 hq1] =
      ∫ ω, tmdhCov p q (fun S ↦ cooccCount S ω) J J' ∂pmdhMeasure B p q hp0 hp1 hq0 hq1 := by
  let μ := pmdhMeasure B p q hp0 hp1 hq0 hq1
  change cov[tmdhEstimator N p q J, tmdhEstimator N p q J'; μ] =
    ∫ ω, tmdhCov p q (fun S ↦ cooccCount S ω) J J' ∂μ
  have hmeasPlug : ∀ A A' : Finset ι,
      Measurable fun ω : Fin N → ι → Bool ↦ pmdhPlugInCov p q (fun S ↦ cooccCount S ω) A A' := by
    intro A A'
    simp_rw [pmdhPlugInCov_def]
    refine Finset.measurable_sum (A ∪ A').powerset fun S _ ↦ ?_
    exact (((measurable_tmdhEstimator N p q S).mul_const _).mul_const _).mul_const _
  have hR :
      (∫ ω, tmdhCov p q (fun S ↦ cooccCount S ω) J J' ∂μ) =
        (q - p)⁻¹ ^ (J.card + J'.card) *
          ∑ A ∈ J.powerset, ∑ A' ∈ J'.powerset,
            (-p) ^ (J.card - A.card) * (-p) ^ (J'.card - A'.card) *
              cov[cooccCount A, cooccCount A'; μ] := by
    simp_rw [← tmdhCovSandwich_eq_tmdhCov p q hqp _ J J', tmdhCovSandwich_def]
    rw [integral_const_mul, integral_finsetSum J.powerset fun A _ ↦
      (memLp_two_of_fintype (Finset.measurable_sum J'.powerset fun A' _ ↦
        (hmeasPlug A A').const_mul _)).integrable one_le_two]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_finsetSum J'.powerset fun A' _ ↦
      (memLp_two_of_fintype ((hmeasPlug A A').const_mul _)).integrable one_le_two]
    refine Finset.sum_congr rfl fun A' _ ↦ ?_
    rw [integral_const_mul, pmdh_integral_pmdhPlugInCov B A A' p q hqp hp0 hp1 hq0 hq1]
  have hL :
      cov[tmdhEstimator N p q J, tmdhEstimator N p q J'; μ] =
        (q - p)⁻¹ ^ (J.card + J'.card) *
          ∑ A ∈ J.powerset, ∑ A' ∈ J'.powerset,
            (-p) ^ (J.card - A.card) * (-p) ^ (J'.card - A'.card) *
              cov[cooccCount A, cooccCount A'; μ] := by
    have hfunJ : tmdhEstimator N p q J =
        fun ω ↦ (q - p)⁻¹ ^ J.card *
          ∑ A ∈ J.powerset, (-p) ^ (J.card - A.card) * cooccCount A ω := by
      ext ω
      rfl
    have hfunJ' : tmdhEstimator N p q J' =
        fun ω ↦ (q - p)⁻¹ ^ J'.card *
          ∑ A' ∈ J'.powerset, (-p) ^ (J'.card - A'.card) * cooccCount A' ω := by
      ext ω
      rfl
    have hcovSum :
        cov[fun ω ↦ ∑ A ∈ J.powerset, (-p) ^ (J.card - A.card) * cooccCount A ω,
            fun ω ↦ ∑ A' ∈ J'.powerset, (-p) ^ (J'.card - A'.card) * cooccCount A' ω; μ] =
          ∑ A ∈ J.powerset, ∑ A' ∈ J'.powerset,
            cov[fun ω ↦ (-p) ^ (J.card - A.card) * cooccCount A ω,
              fun ω ↦ (-p) ^ (J'.card - A'.card) * cooccCount A' ω; μ] :=
      covariance_fun_sum_fun_sum'
        (fun A _ ↦ (memLp_two_cooccCount μ A).const_mul ((-p) ^ (J.card - A.card)))
        (fun A' _ ↦ (memLp_two_cooccCount μ A').const_mul ((-p) ^ (J'.card - A'.card)))
    rw [hfunJ, hfunJ', covariance_const_mul_left, covariance_const_mul_right, hcovSum,
      ← mul_assoc, ← pow_add]
    congr 1
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun A' _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  rw [hL, hR]

/-- Vanishing of `tmdhCov` on disjoint column subsets `J` and `J'`. -/
theorem tmdhCov_of_disjoint {ι : Type*} [DecidableEq ι]
    (p q : ℝ) (c : Finset ι → ℝ) {J J' : Finset ι} (hdisj : Disjoint J J') :
    tmdhCov p q c J J' = 0 := by
  rw [tmdhCov, Finset.disjoint_iff_inter_eq_empty.1 hdisj]
  simp

/-! ### Low-Order Variance and Covariance Specializations -/

/-- Variance of the single-column TMDH estimator `t_i`. -/
theorem tmdhVar_singleton {ι : Type*} [DecidableEq ι]
    (p q N : ℝ) (c : Finset ι → ℝ) (hc0 : c ∅ = N) (i : ι) :
    tmdhCov p q c {i} {i} =
      (q - p)⁻¹ ^ 2 * (q * p * N + (1 - p - q) * c {i}) := by
  rw [tmdhCov, Finset.union_idempotent, Finset.inter_self, Finset.card_singleton,
    sum_powerset_singleton]
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.sdiff_self, Finset.inter_self,
    Finset.card_empty, Finset.card_singleton, hc0]
  ring

/-- Variance of the two-column TMDH estimator `t_{ij}` for `i ≠ j`. -/
theorem tmdhVar_pair {ι : Type*} [DecidableEq ι]
    (p q N : ℝ) (c : Finset ι → ℝ) (hc0 : c ∅ = N) {i j : ι} (hij : i ≠ j) :
    tmdhCov p q c {i, j} {i, j} =
      (q - p)⁻¹ ^ 4 *
        (((1 - 2 * p) ^ 2 - (q - p) ^ 2) * c {i, j} +
          p * (p * (1 - 2 * p) + (p - q) ^ 2) * (c {i} + c {j}) -
          p ^ 2 * q * (q - 2 * p) * N) := by
  rw [tmdhCov, Finset.union_idempotent, Finset.inter_self, Finset.card_pair hij,
    sum_powerset_pair hij]
  have hjsdiff : ({i, j} : Finset ι) \ {j} = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind
  have hjinter : ({i, j} : Finset ι) ∩ {j} = {j} := by ext x; simp
  have hisdiff : ({i, j} : Finset ι) \ {i} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; grind
  have hiinter : ({i, j} : Finset ι) ∩ {i} = {i} := by ext x; simp
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.sdiff_self, Finset.inter_self,
    Finset.card_empty, Finset.card_singleton, hjsdiff, hjinter, hisdiff, hiinter, hc0]
  rw [Finset.card_pair hij]
  ring

/-- Covariance between the two-column TMDH estimator `t_{ij}` and single-column TMDH estimator
`t_i` for `i ≠ j`. -/
theorem tmdhCov_pair_singleton {ι : Type*} [DecidableEq ι]
    (p q N : ℝ) (c : Finset ι → ℝ) (hc0 : c ∅ = N) {i j : ι} (hij : i ≠ j) :
    tmdhCov p q c {i, j} {i} =
      (q - p)⁻¹ ^ 3 *
        ((1 - q - p) * (c {i, j} - p * c {i}) + q * p * (c {j} - p * N)) := by
  rw [tmdhCov]
  have hunion : ({i, j} : Finset ι) ∪ {i} = {i, j} := by ext x; simp
  have hinter : ({i, j} : Finset ι) ∩ {i} = {i} := by ext x; simp
  rw [hunion, hinter, Finset.card_pair hij, Finset.card_singleton, sum_powerset_pair hij]
  have hjsdiff : ({i} : Finset ι) \ {j} = {i} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]; grind
  have hjinter : ({i} : Finset ι) ∩ {j} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij)
  have hij_sdiff : ({i} : Finset ι) \ {i, j} = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; grind
  have hij_inter : ({i} : Finset ι) ∩ {i, j} = {i} := by ext x; simp
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.sdiff_self, Finset.inter_self,
    Finset.card_empty, Finset.card_singleton, hjsdiff, hjinter, hij_sdiff, hij_inter, hc0]
  rw [Finset.card_pair hij]
  ring

/-- Covariance between two overlapping pair TMDH estimators `t_{ij}` and `t_{jk}` for pairwise
distinct `i`, `j`, `k`. -/
theorem tmdhCov_pair_pair_overlap {ι : Type*} [DecidableEq ι]
    (p q N : ℝ) (c : Finset ι → ℝ) (hc0 : c ∅ = N)
    {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    tmdhCov p q c {i, j} {j, k} =
      (q - p)⁻¹ ^ 4 *
        ((1 - p - q) * (c {i, j, k} - p * (c {i, j} + c {j, k}) + p ^ 2 * c {j}) +
          p * q * (c {i, k} - p * (c {i} + c {k}) + p ^ 2 * N)) := by
  rw [tmdhCov]
  have hunion : ({i, j} : Finset ι) ∪ {j, k} = {i, j, k} := by ext x; simp
  have hinter : ({i, j} : Finset ι) ∩ {j, k} = {j} := by ext x; simp; grind
  have hcard3 : ({i, j, k} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
  rw [hunion, hinter, hcard3, Finset.card_singleton, sum_powerset_triple hij hik hjk]
  have hk_sdiff : ({j} : Finset ι) \ {k} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]; grind
  have hk_inter : ({j} : Finset ι) ∩ {k} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hjk)
  have hi_sdiff : ({j} : Finset ι) \ {i} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton]; grind
  have hi_inter : ({j} : Finset ι) ∩ {i} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_singleton.2 hij.symm)
  have hik_sdiff : ({j} : Finset ι) \ {i, k} = {j} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; grind
  have hik_inter : ({j} : Finset ι) ∩ {i, k} = ∅ :=
    Finset.disjoint_iff_inter_eq_empty.1 (by simp [hij.symm, hjk])
  have hjk_sdiff : ({j} : Finset ι) \ {j, k} = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; grind
  have hjk_inter : ({j} : Finset ι) ∩ {j, k} = {j} := by ext x; simp
  have hij_sdiff : ({j} : Finset ι) \ {i, j} = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; grind
  have hij_inter : ({j} : Finset ι) ∩ {i, j} = {j} := by ext x; simp
  have hijk_sdiff : ({j} : Finset ι) \ {i, j, k} = ∅ := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_insert]; grind
  have hijk_inter : ({j} : Finset ι) ∩ {i, j, k} = {j} := by ext x; simp
  simp only [Finset.sdiff_empty, Finset.inter_empty, Finset.sdiff_self, Finset.inter_self,
    Finset.card_empty, Finset.card_singleton, hk_sdiff, hk_inter, hi_sdiff, hi_inter,
    hik_sdiff, hik_inter, hjk_sdiff, hjk_inter, hij_sdiff, hij_inter, hijk_sdiff, hijk_inter, hc0]
  rw [Finset.card_pair hij, Finset.card_pair hik, Finset.card_pair hjk, hcard3]
  ring

end Papers.arxiv_2205_11121
