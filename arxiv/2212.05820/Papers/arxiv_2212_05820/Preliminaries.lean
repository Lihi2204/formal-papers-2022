module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Nishiyama, "Lower Bounds for the
   Total Variation Distance Given Means and Variances of Distributions", arXiv:2212.05820 (v2),
   https://arxiv.org/abs/2212.05820. Original paper copyright (c) 2022 Tomohiro Nishiyama,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.ConvexOrder.Dilation
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Probability.Coupling.GrandCoupling
import PaperLib.Probability.StatisticalMechanics.DobrushinRetraction
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Preliminaries: Total Variation Distance and Moment-Constrained Measure Sets

This module formalizes the foundational definitions and discrete measure families from
`TVDistance_v2.tex` (`arXiv:2212.05820v2`), built on `ProbabilityTheory.probTvDist`,
`ProbabilityTheory.finiteAtomicMeasure`, and `TauCeti.covMatrix`:

1. **Definition 1**: Equivalence of `probTvDist P Q` with both the Radon–Nikodym `L¹` half-distance
   and the supremum over measurable events (`probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac`,
   `probTvDist_eq_half_integral_and_iSup_of_ac`), plus paper-local finite atomic measure helpers
   around `ProbabilityTheory.finiteAtomicMeasure` (including `integral_finiteAtomicMeasure_real`).
2. **Definition 2**: Univariate and multivariate moment-constrained probability measure pair sets
   `momentPairSet` (`𝒫[m_P, σ_P; m_Q, σ_Q]`) and `mvMomentPairSet`
   (`𝒫[m_P, Σ_P; m_Q, Σ_Q]`), together with entrywise outer-product representation
   `covMatrix_eq_integral_sub_mul_sub` and non-vacuity inhabitation theorems.
3. **Section 3.1**: Finite discrete measure pair families `discretePairSet n` (`𝒫_n`),
   `boundedDiscretePairSet n R` (`𝒫_{n,R}`), and `threePointStarSet` (`𝒫_3^*`), with `@[simp]`
   membership characterizations, monotonicity/inclusion lemmas, and injective-support compression
   (`exists_injective_of_mem_boundedDiscretePairSet`).

## Main declarations

- `Papers.arxiv_2212_05820.probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac`
- `Papers.arxiv_2212_05820.probTvDist_eq_half_integral_and_iSup_of_ac`
- `Papers.arxiv_2212_05820.momentPairSet`
- `Papers.arxiv_2212_05820.covMatrix_eq_integral_sub_mul_sub`
- `Papers.arxiv_2212_05820.mvMomentPairSet`
- `Papers.arxiv_2212_05820.discretePairSet`
- `Papers.arxiv_2212_05820.boundedDiscretePairSet`
- `Papers.arxiv_2212_05820.threePointStarSet`
- `Papers.arxiv_2212_05820.exists_injective_of_mem_boundedDiscretePairSet`

## Source correspondence

* `TVDistance_v2.tex` (`arXiv:2212.05820v2`):
  - Section 2.1, Definition 1 (lines 72–80):
    `probTvDist_eq_half_integral_and_iSup_of_ac`.
  - Section 2.1, Definition 2 (lines 82–91):
    `momentPairSet`, `covMatrix_eq_integral_sub_mul_sub`, `mvMomentPairSet`.
  - Section 3.1 (lines 161, 304):
    `discretePairSet`, `boundedDiscretePairSet`, `threePointStarSet`.

## Formalization notes

None in the definitions of Section 2.1 and Section 3.1; see `Papers/arxiv_2212_05820/README.md`
(`## Formalization Notes`) for notes on the proof of Proposition 1 and Lemma 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_05820

open MeasureTheory Filter Finset Set Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Total Variation Distance Representations (Definition 1) -/

/-- **Dominating-measure Radon–Nikodym formula** for probability-normalized total variation:
for probability measures `P, Q` dominated by a `σ`-finite measure `μ`,
`probTvDist P Q = (1 / 2) * ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ`. -/
theorem probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac {α : Type*} [MeasurableSpace α]
    {P Q μ : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    probTvDist P Q =
      (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ := by
  let f : α → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  let g : α → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hf_meas : Measurable f := (P.measurable_rnDeriv μ).ennreal_toReal
  have hg_meas : Measurable g := (Q.measurable_rnDeriv μ).ennreal_toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_int : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hg_int : Integrable g μ := Measure.integrable_toReal_rnDeriv
  have hf1 : ∫ x, f x ∂μ = 1 := by
    dsimp [f]
    rw [Measure.integral_toReal_rnDeriv hP, probReal_univ]
  have hg1 : ∫ x, g x ∂μ = 1 := by
    dsimp [g]
    rw [Measure.integral_toReal_rnDeriv hQ, probReal_univ]
  have hPw : μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) = P := by
    have hae : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[μ] P.rnDeriv μ := by
      filter_upwards [P.rnDeriv_ne_top μ] with x hx
      exact ENNReal.ofReal_toReal hx
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq P μ hP]
  have hQw : μ.withDensity (fun x ↦ ENNReal.ofReal (g x)) = Q := by
    have hae : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[μ] Q.rnDeriv μ := by
      filter_upwards [Q.rnDeriv_ne_top μ] with x hx
      exact ENNReal.ofReal_toReal hx
    rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq Q μ hQ]
  have hid := probTvDist_withDensity_eq_half_integral_abs_sub μ hf_meas hg_meas hf_nn hg_nn
    hf_int hg_int hf1 hg1
  rwa [hPw, hQw] at hid

/-- **Total variation distance representations (Definition 1)**: for probability measures `P, Q`
dominated by a `σ`-finite measure `μ`, `probTvDist P Q` equals both half the `L¹(μ)` distance
between their Radon–Nikodym densities and the supremum of `|P.real F - Q.real F|` over measurable
events `F`. -/
theorem probTvDist_eq_half_integral_and_iSup_of_ac {α : Type*} [MeasurableSpace α]
    {P Q μ : Measure α} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    probTvDist P Q =
        (1 / 2 : ℝ) * ∫ x, |(P.rnDeriv μ x).toReal - (Q.rnDeriv μ x).toReal| ∂μ ∧
      probTvDist P Q = ⨆ (F : Set α) (_ : MeasurableSet F), |P.real F - Q.real F| :=
  ⟨probTvDist_eq_half_integral_abs_sub_rnDeriv_of_ac hP hQ,
    probTvDist_eq_iSup_abs_measureReal_sub P Q⟩

/-! ### Finite Atomic Measure Helpers on `ℝ` -/

/-- Every finite weighted Dirac sum `finiteAtomicMeasure p x` on `ℝ` is a finite measure. -/
lemma isFiniteMeasure_finiteAtomicMeasure {n : ℕ} (p x : Fin n → ℝ) :
    IsFiniteMeasure (finiteAtomicMeasure p x) := by
  refine ⟨?_⟩
  rw [finiteAtomicMeasure_apply p x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- A `finiteAtomicMeasure p x` with nonnegative unit-sum weights is a probability measure. -/
lemma isProbabilityMeasure_finiteAtomicMeasure {n : ℕ} {p : Fin n → ℝ} (x : Fin n → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    IsProbabilityMeasure (finiteAtomicMeasure p x) := by
  refine ⟨?_⟩
  rw [finiteAtomicMeasure_apply p x MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp_nn i), hp_sum, ENNReal.ofReal_one]

/-- Real-valued set mass of `finiteAtomicMeasure p x` when weights `p` are nonnegative. -/
lemma finiteAtomicMeasure_real_apply {n : ℕ} {p : Fin n → ℝ} (x : Fin n → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (s : Set ℝ) :
    (finiteAtomicMeasure p x).real s = ∑ i : Fin n, s.indicator (fun _ ↦ p i) (x i) := by
  rw [measureReal_def, finiteAtomicMeasure_def]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · rw [Measure.dirac_apply_of_mem hxi, mul_one, ENNReal.toReal_ofReal (hp_nn i),
      Set.indicator_of_mem hxi]
  · simp [Measure.dirac_apply, hxi]

/-- Every function `f : ℝ → ℝ` is in `L^q` with respect to `finiteAtomicMeasure p x`. -/
lemma memLp_finiteAtomicMeasure {n : ℕ} (p x : Fin n → ℝ) (f : ℝ → ℝ) (q : ℝ≥0∞) :
    MemLp f q (finiteAtomicMeasure p x) := by
  have hterm : ∀ i : Fin n, MemLp f q (ENNReal.ofReal (p i) • Measure.dirac (x i)) := fun i ↦
    ((memLp_const (f (x i))).ae_eq (ae_eq_dirac f).symm).smul_measure ENNReal.ofReal_ne_top
  rw [finiteAtomicMeasure_def]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty =>
    rw [Finset.sum_empty]
    exact memLp_measure_zero
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hterm a).add_measure ih

/-- Expectation formula for `finiteAtomicMeasure p x` with nonnegative weights `p`. -/
lemma integral_finiteAtomicMeasure_real {n : ℕ} {p : Fin n → ℝ} (x : Fin n → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (f : ℝ → ℝ) :
    ∫ y, f y ∂(finiteAtomicMeasure p x) = ∑ i : Fin n, p i * f (x i) := by
  simpa only [smul_eq_mul] using integral_finiteAtomicMeasure hp_nn x f

/-- Variance formula for a finite atomic probability measure on `ℝ`. -/
lemma variance_finiteAtomicMeasure {n : ℕ} {p : Fin n → ℝ} (x : Fin n → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    Var[id; finiteAtomicMeasure p x] =
      (∑ i : Fin n, p i * x i ^ 2) - (∑ i : Fin n, p i * x i) ^ 2 := by
  have : IsProbabilityMeasure (finiteAtomicMeasure p x) :=
    isProbabilityMeasure_finiteAtomicMeasure x hp_nn hp_sum
  have h2 : MemLp id 2 (finiteAtomicMeasure p x) := memLp_finiteAtomicMeasure p x id 2
  rw [variance_eq_sub h2]
  simp only [Pi.pow_apply, id_eq]
  rw [integral_finiteAtomicMeasure_real x hp_nn (fun t ↦ t ^ 2),
    integral_finiteAtomicMeasure_real x hp_nn (fun t ↦ t)]

/-- Upper bound on total variation distance between two `finiteAtomicMeasure`s sharing
support points `x : Fin n → ℝ`. -/
lemma probTvDist_finiteAtomicMeasure_le {n : ℕ} {p q : Fin n → ℝ} (x : Fin n → ℝ)
    (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i) :
    probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) ≤
      (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| := by
  let μp : Measure (Fin n) := ∑ i : Fin n, ENNReal.ofReal (p i) • Measure.dirac i
  let μq : Measure (Fin n) := ∑ i : Fin n, ENNReal.ofReal (q i) • Measure.dirac i
  have hmap_p : μp.map x = finiteAtomicMeasure p x := by
    rw [finiteAtomicMeasure_def, Measure.map_finset_sum Measurable.of_discrete.aemeasurable]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac]
  have hmap_q : μq.map x = finiteAtomicMeasure q x := by
    rw [finiteAtomicMeasure_def, Measure.map_finset_sum Measurable.of_discrete.aemeasurable]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_smul _ Measurable.of_discrete.aemeasurable, Measure.map_dirac]
  have hle := probTvDist_map_le (Measurable.of_discrete (f := x)) μp μq
  rw [hmap_p, hmap_q] at hle
  have : IsFiniteMeasure μp := ⟨by
    simp only [μp, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure μq := ⟨by
    simp only [μq, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hμp_real (i : Fin n) : μp.real {i} = p i := by
    rw [measureReal_def]
    simp only [μp, sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum
      (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    rw [Finset.sum_eq_single i]
    · simp [ENNReal.toReal_ofReal (hp_nn i)]
    · intro j _ hj
      rw [Measure.dirac_apply' _ (measurableSet_singleton i),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj), mul_zero, ENNReal.toReal_zero]
    · simp
  have hμq_real (i : Fin n) : μq.real {i} = q i := by
    rw [measureReal_def]
    simp only [μq, sum_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_sum
      (fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))]
    rw [Finset.sum_eq_single i]
    · simp [ENNReal.toReal_ofReal (hq_nn i)]
    · intro j _ hj
      rw [Measure.dirac_apply' _ (measurableSet_singleton i),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj), mul_zero, ENNReal.toReal_zero]
    · simp
  have htv : probTvDist μp μq = (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| := by
    rw [probTvDist_eq_half_sum_abs]
    simp only [hμp_real, hμq_real]
  exact hle.trans_eq htv

/-- Exact total variation formula for finite atomic measures on an injective point configuration
`x : Fin n → ℝ` (without requiring `∑ p = ∑ q = 1`). -/
lemma probTvDist_finiteAtomicMeasure_of_injective {n : ℕ} {p q x : Fin n → ℝ}
    (hx : Function.Injective x) (hp_nn : ∀ i, 0 ≤ p i) (hq_nn : ∀ i, 0 ≤ q i) :
    probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) =
      (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| := by
  classical
  refine le_antisymm (probTvDist_finiteAtomicMeasure_le x hp_nn hq_nn) ?_
  have : IsFiniteMeasure (finiteAtomicMeasure p x) := isFiniteMeasure_finiteAtomicMeasure p x
  have : IsFiniteMeasure (finiteAtomicMeasure q x) := isFiniteMeasure_finiteAtomicMeasure q x
  let S1 : Finset (Fin n) := Finset.univ.filter (fun i ↦ q i ≤ p i)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun i ↦ ¬ q i ≤ p i)
  let E1 : Set ℝ := ↑(S1.image x)
  let E2 : Set ℝ := ↑(S2.image x)
  have hE1_meas : MeasurableSet E1 := Finset.measurableSet _
  have hE2_meas : MeasurableSet E2 := Finset.measurableSet _
  have hE1_mem (i : Fin n) : x i ∈ E1 ↔ q i ≤ p i := by simp [E1, S1, hx.eq_iff]
  have hE2_mem (i : Fin n) : x i ∈ E2 ↔ ¬ q i ≤ p i := by simp [E2, S2, hx.eq_iff]
  have hP1 : (finiteAtomicMeasure p x).real E1 = ∑ i : Fin n, if q i ≤ p i then p i else 0 := by
    rw [finiteAtomicMeasure_real_apply x hp_nn E1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : q i ≤ p i
    · simp [Set.indicator_of_mem ((hE1_mem i).mpr h), h]
    · simp [Set.indicator_of_notMem (mt (hE1_mem i).mp h), h]
  have hQ1 : (finiteAtomicMeasure q x).real E1 = ∑ i : Fin n, if q i ≤ p i then q i else 0 := by
    rw [finiteAtomicMeasure_real_apply x hq_nn E1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : q i ≤ p i
    · simp [Set.indicator_of_mem ((hE1_mem i).mpr h), h]
    · simp [Set.indicator_of_notMem (mt (hE1_mem i).mp h), h]
  have hP2 : (finiteAtomicMeasure p x).real E2 =
      ∑ i : Fin n, if ¬ q i ≤ p i then p i else 0 := by
    rw [finiteAtomicMeasure_real_apply x hp_nn E2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : q i ≤ p i
    · simp [Set.indicator_of_notMem (mt (hE2_mem i).mp (not_not.mpr h)), h]
    · simp [Set.indicator_of_mem ((hE2_mem i).mpr h), h]
  have hQ2 : (finiteAtomicMeasure q x).real E2 =
      ∑ i : Fin n, if ¬ q i ≤ p i then q i else 0 := by
    rw [finiteAtomicMeasure_real_apply x hq_nn E2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : q i ≤ p i
    · simp [Set.indicator_of_notMem (mt (hE2_mem i).mp (not_not.mpr h)), h]
    · simp [Set.indicator_of_mem ((hE2_mem i).mpr h), h]
  have hsum_abs : (∑ i : Fin n, |p i - q i|) =
      ((finiteAtomicMeasure p x).real E1 - (finiteAtomicMeasure q x).real E1) +
        ((finiteAtomicMeasure q x).real E2 - (finiteAtomicMeasure p x).real E2) := by
    rw [hP1, hQ1, hP2, hQ2, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : q i ≤ p i
    · simp [h, abs_of_nonneg (sub_nonneg.mpr h)]
    · simp [h, abs_of_neg (sub_neg.mpr (not_le.mp h))]
  have hle_enn : (finiteAtomicMeasure p x E1 - finiteAtomicMeasure q x E1) +
      (finiteAtomicMeasure q x E2 - finiteAtomicMeasure p x E2) ≤
      MeasureTheory.etvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
    rw [MeasureTheory.etvDist_eq_iSup_sub_add_iSup_sub]
    exact add_le_add
      (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦
        finiteAtomicMeasure p x A - finiteAtomicMeasure q x A) E1 hE1_meas)
      (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦
        finiteAtomicMeasure q x A - finiteAtomicMeasure p x A) E2 hE2_meas)
  have hQE1_le : finiteAtomicMeasure q x E1 ≤ finiteAtomicMeasure p x E1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (finiteAtomicMeasure q x) E1),
      ← ENNReal.ofReal_toReal (measure_ne_top (finiteAtomicMeasure p x) E1)]
    refine ENNReal.ofReal_le_ofReal ?_
    change (finiteAtomicMeasure q x).real E1 ≤ (finiteAtomicMeasure p x).real E1
    rw [hQ1, hP1]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h <;> linarith
  have hPE2_le : finiteAtomicMeasure p x E2 ≤ finiteAtomicMeasure q x E2 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (finiteAtomicMeasure p x) E2),
      ← ENNReal.ofReal_toReal (measure_ne_top (finiteAtomicMeasure q x) E2)]
    refine ENNReal.ofReal_le_ofReal ?_
    change (finiteAtomicMeasure p x).real E2 ≤ (finiteAtomicMeasure q x).real E2
    rw [hP2, hQ2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with h <;> linarith
  have hle_real : ((finiteAtomicMeasure p x).real E1 - (finiteAtomicMeasure q x).real E1) +
      ((finiteAtomicMeasure q x).real E2 - (finiteAtomicMeasure p x).real E2) ≤
      MeasureTheory.tvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x) := by
    have hr := ENNReal.toReal_mono
      (MeasureTheory.etvDist_ne_top (finiteAtomicMeasure p x) (finiteAtomicMeasure q x)) hle_enn
    rw [ENNReal.toReal_add (ENNReal.sub_ne_top (measure_ne_top (finiteAtomicMeasure p x) E1))
        (ENNReal.sub_ne_top (measure_ne_top (finiteAtomicMeasure q x) E2)),
      ENNReal.toReal_sub_of_le hQE1_le (measure_ne_top (finiteAtomicMeasure p x) E1),
      ENNReal.toReal_sub_of_le hPE2_le (measure_ne_top (finiteAtomicMeasure q x) E2)] at hr
    exact hr
  change (1 / 2 : ℝ) * ∑ i : Fin n, |p i - q i| ≤
    probTvDist (finiteAtomicMeasure p x) (finiteAtomicMeasure q x)
  rw [hsum_abs, probTvDist_def]
  linarith

/-! ### Univariate and Multivariate Moment-Constrained Measure Sets (Definition 2) -/

/-- Set `𝒫[mP, σP; mQ, σQ]` of pairs `(P, Q)` of square-integrable probability measures on `ℝ`
having means `mP, mQ` and standard deviations `σP, σQ ≥ 0` (so variances `σP ^ 2, σQ ^ 2`). -/
@[nolint defsWithUnderscore]
def momentPairSet (mP σP mQ σQ : ℝ) : Set (Measure ℝ × Measure ℝ) :=
  {PQ | IsProbabilityMeasure PQ.1 ∧ IsProbabilityMeasure PQ.2 ∧
    MemLp id 2 PQ.1 ∧ MemLp id 2 PQ.2 ∧
    (∫ x, x ∂PQ.1) = mP ∧ (∫ y, y ∂PQ.2) = mQ ∧
    0 ≤ σP ∧ 0 ≤ σQ ∧ Var[id; PQ.1] = σP ^ 2 ∧ Var[id; PQ.2] = σQ ^ 2}

/-- Definitional unfolding of `momentPairSet`. -/
lemma momentPairSet_def (mP σP mQ σQ : ℝ) :
    momentPairSet mP σP mQ σQ =
      {PQ | IsProbabilityMeasure PQ.1 ∧ IsProbabilityMeasure PQ.2 ∧
        MemLp id 2 PQ.1 ∧ MemLp id 2 PQ.2 ∧
        (∫ x, x ∂PQ.1) = mP ∧ (∫ y, y ∂PQ.2) = mQ ∧
        0 ≤ σP ∧ 0 ≤ σQ ∧ Var[id; PQ.1] = σP ^ 2 ∧ Var[id; PQ.2] = σQ ^ 2} := by
  rfl

/-- Membership characterization for `momentPairSet`. -/
@[simp, grind =]
lemma mem_momentPairSet_iff {mP σP mQ σQ : ℝ} {P Q : Measure ℝ} :
    (P, Q) ∈ momentPairSet mP σP mQ σQ ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MemLp id 2 P ∧ MemLp id 2 Q ∧
      (∫ x, x ∂P) = mP ∧ (∫ y, y ∂Q) = mQ ∧
      0 ≤ σP ∧ 0 ≤ σQ ∧ Var[id; P] = σP ^ 2 ∧ Var[id; Q] = σQ ^ 2 := by
  exact Iff.rfl

/-- Symmetry of `momentPairSet` under swapping the two distributions and parameter pairs. -/
lemma momentPairSet_swap_iff {mP σP mQ σQ : ℝ} {P Q : Measure ℝ} :
    (P, Q) ∈ momentPairSet mP σP mQ σQ ↔ (Q, P) ∈ momentPairSet mQ σQ mP σP := by
  simp only [mem_momentPairSet_iff]
  tauto

/-- `momentPairSet mP σP mQ σQ` is nonempty whenever `0 ≤ σP` and `0 ≤ σQ`. -/
lemma nonempty_momentPairSet {mP σP mQ σQ : ℝ} (hσP : 0 ≤ σP) (hσQ : 0 ≤ σQ) :
    (momentPairSet mP σP mQ σQ).Nonempty := by
  let xP : Fin 2 → ℝ := ![mP - σP, mP + σP]
  let xQ : Fin 2 → ℝ := ![mQ - σQ, mQ + σQ]
  let w : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hw_nn : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i, w i = 1 := by norm_num [w]
  let P := finiteAtomicMeasure w xP
  let Q := finiteAtomicMeasure w xQ
  have hPp := isProbabilityMeasure_finiteAtomicMeasure xP hw_nn hw_sum
  have hQp := isProbabilityMeasure_finiteAtomicMeasure xQ hw_nn hw_sum
  have hmP : ∫ x, x ∂P = mP := by
    rw [integral_finiteAtomicMeasure_real xP hw_nn]
    simp [xP, w]; ring
  have hmQ : ∫ y, y ∂Q = mQ := by
    rw [integral_finiteAtomicMeasure_real xQ hw_nn]
    simp [xQ, w]; ring
  have hvP : Var[id; P] = σP ^ 2 := by
    rw [variance_finiteAtomicMeasure xP hw_nn hw_sum]
    simp [xP, w]; ring
  have hvQ : Var[id; Q] = σQ ^ 2 := by
    rw [variance_finiteAtomicMeasure xQ hw_nn hw_sum]
    simp [xQ, w]; ring
  exact ⟨(P, Q), hPp, hQp, memLp_finiteAtomicMeasure w xP id 2,
    memLp_finiteAtomicMeasure w xQ id 2, hmP, hmQ, hσP, hσQ, hvP, hvQ⟩

/-- Entrywise outer-product expectation formula `𝔼[(X - m_P)(X - m_P)ᵀ]` for
`TauCeti.covMatrix`. -/
theorem covMatrix_eq_integral_sub_mul_sub {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) (i j : ι) :
    TauCeti.covMatrix P i j =
      ∫ x, (x i - (∫ z, z ∂P) i) * (x j - (∫ z, z ∂P) j) ∂P := by
  rw [TauCeti.covMatrix_apply, covariance]
  have hm (k : ι) : (∫ z, z ∂P) k = ∫ z, z k ∂P :=
    eval_integral_piLp (q := 2) (fun l ↦
      (hP.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj l)).integrable one_le_two) k
  simp_rw [hm]

/-- Set `𝒫[mP, covP; mQ, covQ]` of pairs `(P, Q)` of square-integrable probability measures on
`EuclideanSpace ℝ (Fin d)` having mean vectors `mP, mQ` and covariance matrices `covP, covQ`. -/
@[nolint defsWithUnderscore]
def mvMomentPairSet {d : ℕ}
    (mP : EuclideanSpace ℝ (Fin d)) (covP : Matrix (Fin d) (Fin d) ℝ)
    (mQ : EuclideanSpace ℝ (Fin d)) (covQ : Matrix (Fin d) (Fin d) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) :=
  {PQ | IsProbabilityMeasure PQ.1 ∧ IsProbabilityMeasure PQ.2 ∧
    MemLp id 2 PQ.1 ∧ MemLp id 2 PQ.2 ∧
    (∫ x, x ∂PQ.1) = mP ∧ (∫ y, y ∂PQ.2) = mQ ∧
    TauCeti.covMatrix PQ.1 = covP ∧ TauCeti.covMatrix PQ.2 = covQ}

/-- Definitional unfolding of `mvMomentPairSet`. -/
lemma mvMomentPairSet_def {d : ℕ}
    (mP : EuclideanSpace ℝ (Fin d)) (covP : Matrix (Fin d) (Fin d) ℝ)
    (mQ : EuclideanSpace ℝ (Fin d)) (covQ : Matrix (Fin d) (Fin d) ℝ) :
    mvMomentPairSet mP covP mQ covQ =
      {PQ | IsProbabilityMeasure PQ.1 ∧ IsProbabilityMeasure PQ.2 ∧
        MemLp id 2 PQ.1 ∧ MemLp id 2 PQ.2 ∧
        (∫ x, x ∂PQ.1) = mP ∧ (∫ y, y ∂PQ.2) = mQ ∧
        TauCeti.covMatrix PQ.1 = covP ∧ TauCeti.covMatrix PQ.2 = covQ} := by
  rfl

/-- Membership characterization for `mvMomentPairSet`. -/
@[simp, grind =]
lemma mem_mvMomentPairSet_iff {d : ℕ}
    {mP : EuclideanSpace ℝ (Fin d)} {covP : Matrix (Fin d) (Fin d) ℝ}
    {mQ : EuclideanSpace ℝ (Fin d)} {covQ : Matrix (Fin d) (Fin d) ℝ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} :
    (P, Q) ∈ mvMomentPairSet mP covP mQ covQ ↔
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MemLp id 2 P ∧ MemLp id 2 Q ∧
      (∫ x, x ∂P) = mP ∧ (∫ y, y ∂Q) = mQ ∧
      TauCeti.covMatrix P = covP ∧ TauCeti.covMatrix Q = covQ := by
  exact Iff.rfl

/-- Non-vacuity witness for `mvMomentPairSet` on `EuclideanSpace ℝ (Fin 2)` with a non-diagonal
covariance matrix `covP 0 1 ≠ 0`. -/
lemma exists_mem_mvMomentPairSet_nontrivial :
    ∃ (mP : EuclideanSpace ℝ (Fin 2)) (covP : Matrix (Fin 2) (Fin 2) ℝ)
      (mQ : EuclideanSpace ℝ (Fin 2)) (covQ : Matrix (Fin 2) (Fin 2) ℝ)
      (P Q : Measure (EuclideanSpace ℝ (Fin 2))),
      covP 0 1 ≠ 0 ∧ (P, Q) ∈ mvMomentPairSet mP covP mQ covQ := by
  let u1 : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let u2 : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
  let z0 : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let P : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac u1 + (1 / 2 : ℝ≥0∞) • Measure.dirac u2
  let Q : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac z0
  have hPp : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hQp : IsProbabilityMeasure Q := inferInstance
  have hP_lp : MemLp id 2 P := by
    refine MemLp.add_measure ?_ ?_
    · exact ((memLp_const u1).ae_eq (ae_eq_dirac id).symm).smul_measure (by norm_num)
    · exact ((memLp_const u2).ae_eq (ae_eq_dirac id).symm).smul_measure (by norm_num)
  have hQ_lp : MemLp id 2 Q := (memLp_const z0).ae_eq (ae_eq_dirac id).symm
  have hP_int (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
      ∫ v, f v ∂P = (1 / 2 : ℝ) * f u1 + (1 / 2 : ℝ) * f u2 := by
    have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac u1) :=
      ((integrable_const (f u1)).congr (ae_eq_dirac f).symm).smul_measure (by norm_num)
    have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac u2) :=
      ((integrable_const (f u2)).congr (ae_eq_dirac f).symm).smul_measure (by norm_num)
    rw [integral_add_measure hf1 hf2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]
    simp [ENNReal.toReal_inv]
  have hcovP01 : TauCeti.covMatrix P 0 1 = 1 := by
    rw [TauCeti.covMatrix_apply, covariance]
    simp only [hP_int]
    have h01 : u1 0 = 1 := rfl
    have h02 : u2 0 = -1 := rfl
    have h11 : u1 1 = 1 := rfl
    have h12 : u2 1 = -1 := rfl
    simp only [h01, h02, h11, h12]
    norm_num
  exact ⟨∫ x, x ∂P, TauCeti.covMatrix P, ∫ y, y ∂Q, TauCeti.covMatrix Q, P, Q,
    by rw [hcovP01]; norm_num, hPp, hQp, hP_lp, hQ_lp, rfl, rfl, rfl, rfl⟩

/-! ### Finite Discrete Measure Pair Families (Section 3.1) -/

/-- Set `𝒫_n` of pairs `(P, Q)` of probability measures on `ℝ` supported on a common `n`-point
configuration `{x 0, ..., x (n - 1)}` (`x : Fin n → ℝ`). -/
@[nolint defsWithUnderscore]
def discretePairSet (n : ℕ) : Set (Measure ℝ × Measure ℝ) :=
  {PQ | ∃ (x p q : Fin n → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
    PQ.1 = finiteAtomicMeasure p x ∧ PQ.2 = finiteAtomicMeasure q x}

/-- Definitional unfolding of `discretePairSet`. -/
lemma discretePairSet_def (n : ℕ) :
    discretePairSet n =
      {PQ | ∃ (x p q : Fin n → ℝ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        PQ.1 = finiteAtomicMeasure p x ∧ PQ.2 = finiteAtomicMeasure q x} := by
  rfl

/-- Membership characterization for `discretePairSet`. -/
@[simp, grind =]
lemma mem_discretePairSet_iff {n : ℕ} {P Q : Measure ℝ} :
    (P, Q) ∈ discretePairSet n ↔
      ∃ (x p q : Fin n → ℝ),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        P = finiteAtomicMeasure p x ∧ Q = finiteAtomicMeasure q x := by
  exact Iff.rfl

/-- Monotonicity of `discretePairSet`: every pair in `𝒫_m` lies in `𝒫_n` when `m ≤ n`. -/
lemma discretePairSet_mono {m n : ℕ} (hmn : m ≤ n) :
    discretePairSet m ⊆ discretePairSet n := by
  rintro ⟨P, Q⟩ ⟨x, p, q, hp_nn, hp_sum, hq_nn, hq_sum, hP, hQ⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmz : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hmz
    simp at hp_sum
  let i0 : Fin m := ⟨0, hm_pos⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  let x' : Fin (m + k) → ℝ := Fin.addCases x (fun _ ↦ x i0)
  let p' : Fin (m + k) → ℝ := Fin.addCases p (fun _ ↦ 0)
  let q' : Fin (m + k) → ℝ := Fin.addCases q (fun _ ↦ 0)
  refine ⟨x', p', q', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [p']
    refine Fin.addCases (fun j ↦ ?_) (fun _ ↦ ?_) i <;> simp [hp_nn]
  · rw [Fin.sum_univ_add]
    simp [p', hp_sum]
  · intro i
    dsimp [q']
    refine Fin.addCases (fun j ↦ ?_) (fun _ ↦ ?_) i <;> simp [hq_nn]
  · rw [Fin.sum_univ_add]
    simp [q', hq_sum]
  · rw [hP, finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_add]
    simp [x', p']
  · rw [hQ, finiteAtomicMeasure_def, finiteAtomicMeasure_def, Fin.sum_univ_add]
    simp [x', q']

/-- Any pair `(P, Q) ∈ discretePairSet n` consists of `L²` probability measures supported on a
finite set of cardinality at most `n`. -/
lemma mem_discretePairSet_properties {n : ℕ} {P Q : Measure ℝ}
    (hPQ : (P, Q) ∈ discretePairSet n) :
    IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
      MemLp id 2 P ∧ MemLp id 2 Q ∧
      ∃ S : Finset ℝ, S.card ≤ n ∧ P Sᶜ = 0 ∧ Q Sᶜ = 0 := by
  rcases hPQ with ⟨x, p, q, hp_nn, hp_sum, hq_nn, hq_sum, rfl, rfl⟩
  refine ⟨isProbabilityMeasure_finiteAtomicMeasure x hp_nn hp_sum,
    isProbabilityMeasure_finiteAtomicMeasure x hq_nn hq_sum,
    memLp_finiteAtomicMeasure p x id 2, memLp_finiteAtomicMeasure q x id 2,
    Finset.univ.image x, Finset.card_image_le.trans_eq (Finset.card_fin n), ?_, ?_⟩
  · rw [finiteAtomicMeasure_apply p x (Finset.measurableSet _).compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp
  · rw [finiteAtomicMeasure_apply q x (Finset.measurableSet _).compl]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp

/-- Set `𝒫_{n,R}` of pairs `(P, Q) ∈ 𝒫_n` supported on points `x : Fin n → ℝ` satisfying
`|x i| ≤ R` for all `i`. -/
@[nolint defsWithUnderscore]
def boundedDiscretePairSet (n : ℕ) (R : ℝ) : Set (Measure ℝ × Measure ℝ) :=
  {PQ | ∃ (x p q : Fin n → ℝ), (∀ i, |x i| ≤ R) ∧
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
    PQ.1 = finiteAtomicMeasure p x ∧ PQ.2 = finiteAtomicMeasure q x}

/-- Definitional unfolding of `boundedDiscretePairSet`. -/
lemma boundedDiscretePairSet_def (n : ℕ) (R : ℝ) :
    boundedDiscretePairSet n R =
      {PQ | ∃ (x p q : Fin n → ℝ), (∀ i, |x i| ≤ R) ∧
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        PQ.1 = finiteAtomicMeasure p x ∧ PQ.2 = finiteAtomicMeasure q x} := by
  rfl

/-- Membership characterization for `boundedDiscretePairSet`. -/
@[simp, grind =]
lemma mem_boundedDiscretePairSet_iff {n : ℕ} {R : ℝ} {P Q : Measure ℝ} :
    (P, Q) ∈ boundedDiscretePairSet n R ↔
      ∃ (x p q : Fin n → ℝ), (∀ i, |x i| ≤ R) ∧
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, 0 ≤ q i) ∧ (∑ i, q i = 1) ∧
        P = finiteAtomicMeasure p x ∧ Q = finiteAtomicMeasure q x := by
  exact Iff.rfl

/-- Inclusion `𝒫_{n,R} ⊆ 𝒫_n`. -/
lemma boundedDiscretePairSet_subset_discretePairSet (n : ℕ) (R : ℝ) :
    boundedDiscretePairSet n R ⊆ discretePairSet n :=
  fun _ ⟨x, p, q, _, hp_nn, hp_sum, hq_nn, hq_sum, hP, hQ⟩ ↦
    ⟨x, p, q, hp_nn, hp_sum, hq_nn, hq_sum, hP, hQ⟩

/-- Merging duplicate support points in `(P, Q) ∈ boundedDiscretePairSet n R` yields an injective
configuration `(x', p', q')` of size `m ≤ n` with every weight strictly positive on
`supp(p') ∪ supp(q')` and `|x' j| ≤ R`. -/
lemma exists_injective_of_mem_boundedDiscretePairSet {n : ℕ} {R : ℝ} {P Q : Measure ℝ}
    (hPQ : (P, Q) ∈ boundedDiscretePairSet n R) :
    ∃ (m : ℕ) (x' p' q' : Fin m → ℝ),
      m ≤ n ∧ Function.Injective x' ∧ (∀ j, |x' j| ≤ R) ∧
      (∀ j, 0 ≤ p' j) ∧ (∑ j, p' j = 1) ∧
      (∀ j, 0 ≤ q' j) ∧ (∑ j, q' j = 1) ∧
      (∀ j, 0 < p' j ∨ 0 < q' j) ∧
      P = finiteAtomicMeasure p' x' ∧ Q = finiteAtomicMeasure q' x' := by
  classical
  rcases hPQ with ⟨x, p, q, hxR, hp_nn, hp_sum, hq_nn, hq_sum, hP, hQ⟩
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < p i ∨ 0 < q i
  let S : Finset ℝ := I.image x
  let m : ℕ := S.card
  let e : Fin m ≃ S := (S.equivFin).symm
  let x' : Fin m → ℝ := fun j ↦ (e j : ℝ)
  let p' : Fin m → ℝ := fun j ↦ ∑ i ∈ I with x i = x' j, p i
  let q' : Fin m → ℝ := fun j ↦ ∑ i ∈ I with x i = x' j, q i
  have hm_le : m ≤ n :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans_eq (Finset.card_fin n)
  have hx'_inj : Function.Injective x' := fun j₁ j₂ h ↦ e.injective (Subtype.ext h)
  have hx'_R : ∀ j, |x' j| ≤ R := by
    intro j
    rcases Finset.mem_image.mp (e j).2 with ⟨i, _, hi⟩
    dsimp [x']
    rw [← hi]
    exact hxR i
  have hp'_nn : ∀ j, 0 ≤ p' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hp_nn i
  have hq'_nn : ∀ j, 0 ≤ q' j := fun j ↦ Finset.sum_nonneg fun i _ ↦ hq_nn i
  have hp_zero_out : ∀ i ∉ I, p i = 0 := by
    intro i hi
    have hnot : ¬ (0 < p i ∨ 0 < q i) := by simpa [I] using hi
    exact le_antisymm (not_lt.mp (not_or.mp hnot).1) (hp_nn i)
  have hq_zero_out : ∀ i ∉ I, q i = 0 := by
    intro i hi
    have hnot : ¬ (0 < p i ∨ 0 < q i) := by simpa [I] using hi
    exact le_antisymm (not_lt.mp (not_or.mp hnot).2) (hq_nn i)
  have hpart (w : Fin n → ℝ) (hw_out : ∀ i ∉ I, w i = 0) :
      (∑ j : Fin m, ∑ i ∈ I with x i = x' j, w i) = ∑ i : Fin n, w i := by
    have h1 : (∑ j : Fin m, ∑ i ∈ I with x i = x' j, w i) =
        ∑ y : S, ∑ i ∈ I with x i = (y : ℝ), w i :=
      Fintype.sum_bijective e e.bijective
        (fun j ↦ ∑ i ∈ I with x i = x' j, w i)
        (fun y : S ↦ ∑ i ∈ I with x i = (y : ℝ), w i) (fun _ ↦ rfl)
    rw [h1, Finset.sum_coe_sort S (fun y : ℝ ↦ ∑ i ∈ I with x i = y, w i),
      Finset.sum_fiberwise_of_maps_to (s := I) (t := S) (g := x)
        (fun i hi ↦ Finset.mem_image_of_mem x hi),
      Finset.sum_subset (Finset.subset_univ I) (fun i _ hi ↦ hw_out i hi)]
  have hp'_sum : ∑ j, p' j = 1 := (hpart p hp_zero_out).trans hp_sum
  have hq'_sum : ∑ j, q' j = 1 := (hpart q hq_zero_out).trans hq_sum
  have hpq'_pos : ∀ j, 0 < p' j ∨ 0 < q' j := by
    intro j
    rcases Finset.mem_image.mp (e j).2 with ⟨i₀, hi₀I, hi₀x⟩
    have hi₀_mem : i₀ ∈ I.filter (fun i ↦ x i = x' j) :=
      Finset.mem_filter.mpr ⟨hi₀I, hi₀x⟩
    rcases (Finset.mem_filter.mp hi₀I).2 with hp0 | hq0
    · left
      exact lt_of_lt_of_le hp0 (Finset.single_le_sum (fun i _ ↦ hp_nn i) hi₀_mem)
    · right
      exact lt_of_lt_of_le hq0 (Finset.single_le_sum (fun i _ ↦ hq_nn i) hi₀_mem)
  have hmeas (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_out : ∀ i ∉ I, w i = 0) :
      finiteAtomicMeasure (fun j ↦ ∑ i ∈ I with x i = x' j, w i) x' =
        finiteAtomicMeasure w x := by
    rw [finiteAtomicMeasure_def, finiteAtomicMeasure_def]
    have h1 : (∑ j : Fin m,
        ENNReal.ofReal (∑ i ∈ I with x i = x' j, w i) • Measure.dirac (x' j)) =
        ∑ y : S, ENNReal.ofReal (∑ i ∈ I with x i = (y : ℝ), w i) • Measure.dirac (y : ℝ) :=
      Fintype.sum_bijective e e.bijective
        (fun j ↦ ENNReal.ofReal (∑ i ∈ I with x i = x' j, w i) • Measure.dirac (x' j))
        (fun y : S ↦ ENNReal.ofReal (∑ i ∈ I with x i = (y : ℝ), w i) • Measure.dirac (y : ℝ))
        (fun _ ↦ rfl)
    rw [h1, Finset.sum_coe_sort S
      (fun y : ℝ ↦ ENNReal.ofReal (∑ i ∈ I with x i = y, w i) • Measure.dirac y)]
    have h2 : (∑ y ∈ S, ENNReal.ofReal (∑ i ∈ I with x i = y, w i) • Measure.dirac y) =
        ∑ y ∈ S, ∑ i ∈ I with x i = y, ENNReal.ofReal (w i) • Measure.dirac (x i) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw_nn i), Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h2, Finset.sum_fiberwise_of_maps_to (s := I) (t := S) (g := x)
      (fun i hi ↦ Finset.mem_image_of_mem x hi),
      Finset.sum_subset (Finset.subset_univ I)]
    intro i _ hi
    simp [hw_out i hi]
  exact ⟨m, x', p', q', hm_le, hx'_inj, hx'_R, hp'_nn, hp'_sum, hq'_nn, hq'_sum, hpq'_pos,
    hP.trans (hmeas p hp_nn hp_zero_out).symm, hQ.trans (hmeas q hq_nn hq_zero_out).symm⟩

/-- Set `𝒫_3^* ⊂ 𝒫_3` of pairs `(P, Q)` of the form `P = (1 - p, p, 0)` and
`Q = (1 - p, 0, p)` on `{x 0, x 1, x 2}` for some `p ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def threePointStarSet : Set (Measure ℝ × Measure ℝ) :=
  {PQ | ∃ (x : Fin 3 → ℝ) (p : ℝ), p ∈ Set.Icc 0 1 ∧
    PQ.1 = finiteAtomicMeasure ![1 - p, p, 0] x ∧
    PQ.2 = finiteAtomicMeasure ![1 - p, 0, p] x}

/-- Definitional unfolding of `threePointStarSet`. -/
lemma threePointStarSet_def :
    threePointStarSet =
      {PQ | ∃ (x : Fin 3 → ℝ) (p : ℝ), p ∈ Set.Icc 0 1 ∧
        PQ.1 = finiteAtomicMeasure ![1 - p, p, 0] x ∧
        PQ.2 = finiteAtomicMeasure ![1 - p, 0, p] x} := by
  rfl

/-- Membership characterization for `threePointStarSet`. -/
@[simp, grind =]
lemma mem_threePointStarSet_iff {P Q : Measure ℝ} :
    (P, Q) ∈ threePointStarSet ↔
      ∃ (x : Fin 3 → ℝ) (p : ℝ), p ∈ Set.Icc 0 1 ∧
        P = finiteAtomicMeasure ![1 - p, p, 0] x ∧
        Q = finiteAtomicMeasure ![1 - p, 0, p] x := by
  exact Iff.rfl

/-- Inclusion `𝒫_3^* ⊆ 𝒫_3`. -/
lemma threePointStarSet_subset_discretePairSet :
    threePointStarSet ⊆ discretePairSet 3 := by
  rintro ⟨P, Q⟩ ⟨x, p, ⟨hp0, hp1⟩, hP, hQ⟩
  refine ⟨x, ![1 - p, p, 0], ![1 - p, 0, p], ?_, ?_, ?_, ?_, hP, hQ⟩
  · intro i; fin_cases i <;> simp [sub_nonneg.mpr hp1, hp0]
  · simp [Fin.sum_univ_three]
  · intro i; fin_cases i <;> simp [sub_nonneg.mpr hp1, hp0]
  · simp [Fin.sum_univ_three]

end Papers.arxiv_2212_05820
