module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Bao Liu, Jiao-Jiao Gu, Kang Wang, "The
   expected values and limiting behaviours for the Gutman index, Schultz index, multiplicative
   degree-Kirchhoff index and additive degree-kirchhoff index of a random cyclooctane chain",
   arXiv:2203.12923, https://arxiv.org/abs/2203.12923. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Random-Chain Step Process, Moment Identities, and Asymptotic Normality

This module formalizes under standard Lean axioms the probabilistic model of random 4-way
terminal-octagon attachment in cyclooctane chains together with the universal second-order
random-chain recurrence engine underlying expectations, quintic variances, and Kolmogorov–Smirnov
asymptotic normality across all four topological indices studied in `arXiv:2203.12923v1`.

## Main declarations

* `Papers.arxiv_2203_12923.stepProb`, `Papers.arxiv_2203_12923.choiceIndicator`:
  four-way attachment probabilities `(p₁, p₂, p₃, 1 - p₁ - p₂ - p₃)` and step indicator random
  variables `Z_n^i`.
* `Papers.arxiv_2203_12923.HasStepDist`, `Papers.arxiv_2203_12923.Hypothesis1`,
  `Papers.arxiv_2203_12923.Hypothesis2`: marginal step-distribution predicate, standing
  mutual-independence hypothesis across `n ≥ 2` (and its equivalence with independence of `ξ`),
  and strict interior probability hypothesis `0 < p_i < 1`.
* `Papers.arxiv_2203_12923.canonicalChainMeasure`,
  `Papers.arxiv_2203_12923.canonicalChoice`,
  `Papers.arxiv_2203_12923.hypothesis1_canonicalChainMeasure`: canonical infinite-product
  probability space on `ℕ → Fin 4` witnessing joint consistency of `Hypothesis1` and `Hypothesis2`.
* `Papers.arxiv_2203_12923.stepLinComb`, `Papers.arxiv_2203_12923.fourPointMean`,
  `Papers.arxiv_2203_12923.fourPointVar`, `Papers.arxiv_2203_12923.fourPointCov`,
  `Papers.arxiv_2203_12923.fourPointVar_pos_of_ne`: four-point linear combinations and exact
  first/second-moment formulas.
* `Papers.arxiv_2203_12923.varianceQuintic`,
  `Papers.arxiv_2203_12923.sum_sq_mul_quad_eq_varianceQuintic`,
  `Papers.arxiv_2203_12923.stdNormalCdfIntegral`,
  `Papers.arxiv_2203_12923.stdNormalCdfIntegral_eq_cdf_gaussianReal`: universal quintic variance
  polynomial and standard normal cumulative integral representation.
* `Papers.arxiv_2203_12923.eq_doubleSum_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.integral_aux_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.integral_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.variance_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.variance_pos_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.tendstoInDistribution_of_chainRecurrence`,
  `Papers.arxiv_2203_12923.asymptoticNormality_of_chainRecurrence`: closed-form moments,
  quintic variance, convergence in distribution, and uniform Kolmogorov–Smirnov normal convergence
  for general second-order random-chain recurrences.

## Source correspondence

* `Manuscript.tex`, Section 1 (lines 158–203): four-way attachment
  probabilities, indicator variables `Z_n^1, Z_n^2, Z_n^3, Z_n^4`, Eq. (1.6), Hypothesis 1,
  Hypothesis 2, and uniform normal convergence target.
* `Manuscript.tex`, Sections 2–4 (lines 208–865): common
  second-order stochastic difference equations `X_{n+1} = X_n + R_n + α n + β` and
  `R_n = R_{n-1} + n U_n - V_n`, double-sum telescoping identities Eqs. (3.16), (3.19), (4.23),
  (4.25), quintic variance sum, and weighted central limit argument.

## Formalization Notes

None in the probabilistic model and recurrence engine formalized in this module; concrete index
coefficient discrepancies are documented in `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2203_12923

/-! ### Step Probabilities, Choice Indicators, and Standing Hypotheses -/

/-- Four-way attachment probability vector `(p₁, p₂, p₃, 1 - p₁ - p₂ - p₃)` on `Fin 4` for
attaching a new terminal octagon to a random cyclooctane chain. -/
def stepProb (p₁ p₂ p₃ : ℝ) : Fin 4 → ℝ
  | 0 => p₁
  | 1 => p₂
  | 2 => p₃
  | 3 => 1 - p₁ - p₂ - p₃

/-- Definitional unfolding of `stepProb`. -/
theorem stepProb_def (p₁ p₂ p₃ : ℝ) (i : Fin 4) :
    stepProb p₁ p₂ p₃ i =
      match i with
      | 0 => p₁
      | 1 => p₂
      | 2 => p₃
      | 3 => 1 - p₁ - p₂ - p₃ := by rfl

/-- Evaluation of `stepProb` at `0 : Fin 4`. -/
@[simp, grind =]
theorem stepProb_zero (p₁ p₂ p₃ : ℝ) : stepProb p₁ p₂ p₃ 0 = p₁ := by rfl

/-- Evaluation of `stepProb` at `1 : Fin 4`. -/
@[simp, grind =]
theorem stepProb_one (p₁ p₂ p₃ : ℝ) : stepProb p₁ p₂ p₃ 1 = p₂ := by rfl

/-- Evaluation of `stepProb` at `2 : Fin 4`. -/
@[simp, grind =]
theorem stepProb_two (p₁ p₂ p₃ : ℝ) : stepProb p₁ p₂ p₃ 2 = p₃ := by rfl

/-- Evaluation of `stepProb` at `3 : Fin 4`. -/
@[simp, grind =]
theorem stepProb_three (p₁ p₂ p₃ : ℝ) : stepProb p₁ p₂ p₃ 3 = 1 - p₁ - p₂ - p₃ := by rfl

/-- The four attachment probabilities sum to `1`. -/
theorem sum_stepProb (p₁ p₂ p₃ : ℝ) : ∑ i : Fin 4, stepProb p₁ p₂ p₃ i = 1 := by
  rw [Fin.sum_univ_four]
  simp only [stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
  ring

/-- Step-choice indicator variable `Z_n^i(ω) ∈ {0, 1}` taking value `1` when step `n` selects
attachment type `i : Fin 4` (`ξ n ω = i`) and `0` otherwise. -/
def choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (i : Fin 4) (ω : Ω) : ℝ :=
  if ξ n ω = i then 1 else 0

/-- Definitional unfolding of `choiceIndicator`. -/
theorem choiceIndicator_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (i : Fin 4) (ω : Ω) :
    choiceIndicator ξ n i ω = if ξ n ω = i then 1 else 0 := by rfl

/-- `choiceIndicator` evaluates to `1` on the matching attachment branch `ξ n ω = i`. -/
@[simp, grind =]
theorem choiceIndicator_of_eq {Ω : Type*} {ξ : ℕ → Ω → Fin 4} {n : ℕ} {i : Fin 4} {ω : Ω}
    (h : ξ n ω = i) : choiceIndicator ξ n i ω = 1 := by
  exact ite_eq_left h

/-- `choiceIndicator` evaluates to `0` when `ξ n ω ≠ i`. -/
@[simp, grind =]
theorem choiceIndicator_of_ne {Ω : Type*} {ξ : ℕ → Ω → Fin 4} {n : ℕ} {i : Fin 4} {ω : Ω}
    (h : ξ n ω ≠ i) : choiceIndicator ξ n i ω = 0 := by
  exact ite_eq_right h

/-- Idempotence of `choiceIndicator` under squaring. -/
@[simp, grind =]
theorem choiceIndicator_sq {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (i : Fin 4) (ω : Ω) :
    choiceIndicator ξ n i ω ^ 2 = choiceIndicator ξ n i ω := by
  rw [choiceIndicator_def]; split_ifs <;> norm_num

/-- Orthogonality of distinct step-choice indicators at the same step `n`. -/
@[simp, grind =]
theorem choiceIndicator_mul_of_ne {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) {i j : Fin 4}
    (hij : i ≠ j) (ω : Ω) : choiceIndicator ξ n i ω * choiceIndicator ξ n j ω = 0 := by
  by_cases hi : ξ n ω = i
  · rw [choiceIndicator_of_eq hi, choiceIndicator_of_ne (hi ▸ hij), mul_zero]
  · rw [choiceIndicator_of_ne hi, zero_mul]

/-- Pointwise partition of unity `∑_{i=1}^4 Z_n^i(ω) = 1` across the four attachment types. -/
theorem sum_choiceIndicator {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (n : ℕ) (ω : Ω) :
    ∑ i : Fin 4, choiceIndicator ξ n i ω = 1 := by
  simp [choiceIndicator]

private lemma measurable_choiceIndicator {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → Fin 4}
    {n : ℕ} (hξ : Measurable (ξ n)) (i : Fin 4) : Measurable (choiceIndicator ξ n i) := by
  have hφ : Measurable (fun c : Fin 4 ↦ if c = i then (1 : ℝ) else 0) := measurable_of_finite _
  exact hφ.comp hξ

/-- Marginal distribution condition on a step-choice sequence `ξ : ℕ → Ω → Fin 4`: for every step
`n ≥ 2`, `ξ n` is measurable and each indicator `Z_n^i` takes value `1` with `P.real`-probability
`stepProb p₁ p₂ p₃ i`. -/
def HasStepDist {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → Fin 4)
    (p₁ p₂ p₃ : ℝ) : Prop :=
  (∀ n, 2 ≤ n → Measurable (ξ n)) ∧
    ∀ n, 2 ≤ n → ∀ i : Fin 4, P.real {ω | choiceIndicator ξ n i ω = 1} = stepProb p₁ p₂ p₃ i

/-- Definitional unfolding of `HasStepDist`. -/
theorem hasStepDist_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → Fin 4)
    (p₁ p₂ p₃ : ℝ) :
    HasStepDist P ξ p₁ p₂ p₃ =
      ((∀ n, 2 ≤ n → Measurable (ξ n)) ∧
        ∀ n, 2 ≤ n → ∀ i : Fin 4,
          P.real {ω | choiceIndicator ξ n i ω = 1} = stepProb p₁ p₂ p₃ i) := by rfl

/-- Equivalence characterization of `HasStepDist`. -/
@[simp, grind =]
theorem hasStepDist_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 4}
    {p₁ p₂ p₃ : ℝ} :
    HasStepDist P ξ p₁ p₂ p₃ ↔
      (∀ n, 2 ≤ n → Measurable (ξ n)) ∧
        ∀ n, 2 ≤ n → ∀ i : Fin 4,
          P.real {ω | choiceIndicator ξ n i ω = 1} = stepProb p₁ p₂ p₃ i := by rfl

/-- Measurability of `ξ n` for `2 ≤ n` under `HasStepDist`. -/
theorem HasStepDist.measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n) :
    Measurable (ξ n) :=
  h.1 n hn

/-- Probability `P.real {ω | choiceIndicator ξ n i ω = 1} = stepProb p₁ p₂ p₃ i` for `2 ≤ n`. -/
theorem HasStepDist.prob_choiceIndicator_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin 4) : P.real {ω | choiceIndicator ξ n i ω = 1} = stepProb p₁ p₂ p₃ i :=
  h.2 n hn i

/-- Probability `P.real {ω | ξ n ω = i} = stepProb p₁ p₂ p₃ i` for `2 ≤ n` under `HasStepDist`. -/
theorem HasStepDist.prob_choice_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin 4) : P.real {ω | ξ n ω = i} = stepProb p₁ p₂ p₃ i := by
  have hset : {ω | ξ n ω = i} = {ω | choiceIndicator ξ n i ω = 1} := by
    ext ω; simp [choiceIndicator]
  rw [hset, h.2 n hn i]

/-- Complementary probability `P.real {ω | choiceIndicator ξ n i ω = 0} = 1 - stepProb p₁ p₂ p₃ i`
for `2 ≤ n` on a probability space satisfying `HasStepDist`. -/
theorem HasStepDist.prob_choiceIndicator_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : HasStepDist P ξ p₁ p₂ p₃)
    {n : ℕ} (hn : 2 ≤ n) (i : Fin 4) :
    P.real {ω | choiceIndicator ξ n i ω = 0} = 1 - stepProb p₁ p₂ p₃ i := by
  have hs : MeasurableSet {ω | ξ n ω = i} := (h.measurable hn) (measurableSet_singleton i)
  have hset : {ω | choiceIndicator ξ n i ω = 0} = {ω | ξ n ω = i}ᶜ := by
    ext ω; simp [choiceIndicator]
  have hcompl := measureReal_add_measureReal_compl (μ := P) hs
  rw [probReal_univ] at hcompl
  rw [hset]; linarith [h.prob_choice_eq hn i]

/-- Expectation `∫ ω, choiceIndicator ξ n i ω ∂P = stepProb p₁ p₂ p₃ i` for `2 ≤ n` under
`HasStepDist`. -/
theorem HasStepDist.integral_choiceIndicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : HasStepDist P ξ p₁ p₂ p₃) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin 4) : ∫ ω, choiceIndicator ξ n i ω ∂P = stepProb p₁ p₂ p₃ i := by
  have hs : MeasurableSet {ω | ξ n ω = i} := (h.measurable hn) (measurableSet_singleton i)
  have hind : choiceIndicator ξ n i = {ω | ξ n ω = i}.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; simp [choiceIndicator, Set.indicator_apply]
  rw [hind, integral_indicator_const 1 hs, smul_eq_mul, mul_one, h.prob_choice_eq hn i]

/-- Standing independence and marginal-distribution hypothesis on the random attachment indicators:
the four-tuples `(Z_n^1, Z_n^2, Z_n^3, Z_n^4)` are mutually independent across `n ≥ 2` and satisfy
`HasStepDist P ξ p₁ p₂ p₃`. -/
def Hypothesis1 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → Fin 4)
    (p₁ p₂ p₃ : ℝ) : Prop :=
  iIndepFun (fun (k : {n : ℕ // 2 ≤ n}) ω (i : Fin 4) ↦ choiceIndicator ξ k.1 i ω) P ∧
    HasStepDist P ξ p₁ p₂ p₃

/-- Definitional unfolding of `Hypothesis1`. -/
theorem hypothesis1_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : ℕ → Ω → Fin 4)
    (p₁ p₂ p₃ : ℝ) :
    Hypothesis1 P ξ p₁ p₂ p₃ =
      (iIndepFun (fun (k : {n : ℕ // 2 ≤ n}) ω (i : Fin 4) ↦ choiceIndicator ξ k.1 i ω) P ∧
        HasStepDist P ξ p₁ p₂ p₃) := by rfl

/-- Equivalence characterization of `Hypothesis1`. -/
@[simp, grind =]
theorem hypothesis1_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 4}
    {p₁ p₂ p₃ : ℝ} :
    Hypothesis1 P ξ p₁ p₂ p₃ ↔
      iIndepFun (fun (k : {n : ℕ // 2 ≤ n}) ω (i : Fin 4) ↦ choiceIndicator ξ k.1 i ω) P ∧
        HasStepDist P ξ p₁ p₂ p₃ := by rfl

/-- Marginal step-distribution projection from `Hypothesis1`. -/
theorem Hypothesis1.hasStepDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : Hypothesis1 P ξ p₁ p₂ p₃) :
    HasStepDist P ξ p₁ p₂ p₃ :=
  h.2

private def indicatorVec (c : Fin 4) (i : Fin 4) : ℝ :=
  if c = i then 1 else 0

private noncomputable def decodeIndicatorVec (v : Fin 4 → ℝ) : Fin 4 :=
  if v 0 = 1 then 0 else if v 1 = 1 then 1 else if v 2 = 1 then 2 else 3

private lemma decodeIndicatorVec_indicatorVec (c : Fin 4) :
    decodeIndicatorVec (indicatorVec c) = c := by
  fin_cases c <;> simp [decodeIndicatorVec, indicatorVec]

private lemma measurable_decodeIndicatorVec : Measurable decodeIndicatorVec := by
  have hm (i : Fin 4) : MeasurableSet {v : Fin 4 → ℝ | v i = 1} :=
    (measurable_pi_apply i) (measurableSet_singleton 1)
  exact Measurable.ite (hm 0) measurable_const <|
    Measurable.ite (hm 1) measurable_const <|
      Measurable.ite (hm 2) measurable_const measurable_const

private lemma comap_indicatorVec :
    MeasurableSpace.comap indicatorVec inferInstance = (inferInstance : MeasurableSpace (Fin 4)) :=
  le_antisymm (measurable_of_finite indicatorVec).comap_le fun s hs ↦ by
    have hpre : (decodeIndicatorVec ∘ indicatorVec) ⁻¹' s = s := by
      ext c; simp [decodeIndicatorVec_indicatorVec]
    rw [← hpre, Set.preimage_comp]
    exact ⟨decodeIndicatorVec ⁻¹' s, measurable_decodeIndicatorVec hs, rfl⟩

/-- Mutual independence of the four-dimensional indicator vectors `(Z_n^1, Z_n^2, Z_n^3, Z_n^4)`
for `n ≥ 2` is equivalent to mutual independence of the underlying choices `ξ n` for `n ≥ 2`. -/
theorem hypothesis1_iff_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} :
    Hypothesis1 P ξ p₁ p₂ p₃ ↔
      iIndepFun (fun k : {n : ℕ // 2 ≤ n} ↦ ξ k.1) P ∧ HasStepDist P ξ p₁ p₂ p₃ := by
  rw [hypothesis1_iff]
  refine and_congr_left fun _ ↦ ?_
  simp only [iIndepFun_iff_iIndep]
  have hcomp : ∀ k : {n : ℕ // 2 ≤ n},
      MeasurableSpace.comap (fun ω (i : Fin 4) ↦ choiceIndicator ξ k.1 i ω) inferInstance =
        MeasurableSpace.comap (ξ k.1) inferInstance := fun k ↦ by
    change MeasurableSpace.comap (indicatorVec ∘ ξ k.1) inferInstance = _
    rw [← MeasurableSpace.comap_comp, comap_indicatorVec]
  simp_rw [hcomp]

/-- Mutual independence of `ξ k.1` across `k : {n : ℕ // 2 ≤ n}` under `Hypothesis1`. -/
theorem Hypothesis1.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (h : Hypothesis1 P ξ p₁ p₂ p₃) :
    iIndepFun (fun k : {n : ℕ // 2 ≤ n} ↦ ξ k.1) P :=
  (hypothesis1_iff_iIndepFun.mp h).1

/-- Standing strict interior probability hypothesis `0 < p_i < 1` for all `i ∈ {1, 2, 3, 4}`. -/
def Hypothesis2 (p₁ p₂ p₃ : ℝ) : Prop :=
  ∀ i : Fin 4, 0 < stepProb p₁ p₂ p₃ i ∧ stepProb p₁ p₂ p₃ i < 1

/-- Definitional unfolding of `Hypothesis2`. -/
theorem hypothesis2_def (p₁ p₂ p₃ : ℝ) :
    Hypothesis2 p₁ p₂ p₃ = ∀ i : Fin 4, 0 < stepProb p₁ p₂ p₃ i ∧ stepProb p₁ p₂ p₃ i < 1 := by
  rfl

/-- Simplex characterization of `Hypothesis2`: `0 < p₁`, `0 < p₂`, `0 < p₃`, and
`p₁ + p₂ + p₃ < 1`. -/
@[simp, grind =]
theorem hypothesis2_iff {p₁ p₂ p₃ : ℝ} :
    Hypothesis2 p₁ p₂ p₃ ↔ 0 < p₁ ∧ 0 < p₂ ∧ 0 < p₃ ∧ p₁ + p₂ + p₃ < 1 := by
  rw [hypothesis2_def]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [stepProb_zero, stepProb_one, stepProb_two, stepProb_three] at h0 h1 h2 h3
    exact ⟨h0.1, h1.1, h2.1, by linarith [h3.1]⟩
  · rintro ⟨h1, h2, h3, hsum⟩ i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        stepProb_zero, stepProb_one, stepProb_two, stepProb_three] <;>
      exact ⟨by linarith, by linarith⟩

/-! ### Canonical Infinite-Product Probability Space -/

private noncomputable def canonicalStepPMF (p₁ p₂ p₃ : ℝ) (hp : Hypothesis2 p₁ p₂ p₃) :
    PMF (Fin 4) :=
  PMF.ofFintype (fun i : Fin 4 ↦ ENNReal.ofReal (stepProb p₁ p₂ p₃ i)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hp i).1.le, sum_stepProb, ENNReal.ofReal_one]

/-- Canonical infinite-product probability measure on sample paths `ℕ → Fin 4` with independent
identically distributed step law `stepProb p₁ p₂ p₃` under `Hypothesis2`. -/
noncomputable def canonicalChainMeasure (p₁ p₂ p₃ : ℝ) (hp : Hypothesis2 p₁ p₂ p₃) :
    Measure (ℕ → Fin 4) :=
  Measure.infinitePi fun _ : ℕ ↦ (canonicalStepPMF p₁ p₂ p₃ hp).toMeasure

/-- Coordinate step-choice observable `ω ↦ ω n` on the canonical path space `ℕ → Fin 4`. -/
def canonicalChoice (n : ℕ) (ω : ℕ → Fin 4) : Fin 4 :=
  ω n

/-- Definitional unfolding of `canonicalChoice`. -/
theorem canonicalChoice_def (n : ℕ) (ω : ℕ → Fin 4) : canonicalChoice n ω = ω n := by rfl

/-- Evaluation of `canonicalChoice`. -/
@[simp, grind =]
theorem canonicalChoice_apply (n : ℕ) (ω : ℕ → Fin 4) : canonicalChoice n ω = ω n := by rfl

/-- `canonicalChainMeasure` is a probability measure on `ℕ → Fin 4`. -/
instance instIsProbabilityMeasureCanonicalChainMeasure (p₁ p₂ p₃ : ℝ)
    (hp : Hypothesis2 p₁ p₂ p₃) : IsProbabilityMeasure (canonicalChainMeasure p₁ p₂ p₃ hp) := by
  unfold canonicalChainMeasure; infer_instance

/-- Joint non-vacuity and model consistency: for any `(p₁, p₂, p₃)` satisfying `Hypothesis2`, the
infinite-product measure `canonicalChainMeasure` and coordinate process `canonicalChoice` satisfy
`Hypothesis1`. -/
theorem hypothesis1_canonicalChainMeasure {p₁ p₂ p₃ : ℝ} (hp : Hypothesis2 p₁ p₂ p₃) :
    Hypothesis1 (canonicalChainMeasure p₁ p₂ p₃ hp) canonicalChoice p₁ p₂ p₃ := by
  rw [hypothesis1_iff_iIndepFun]
  refine ⟨?_, fun n _ ↦ measurable_pi_apply n, fun n _ i ↦ ?_⟩
  · have hind : iIndepFun (fun (m : ℕ) (ω : ℕ → Fin 4) ↦ ω m)
        (canonicalChainMeasure p₁ p₂ p₃ hp) :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ (canonicalStepPMF p₁ p₂ p₃ hp).toMeasure)
        (X := fun _ c ↦ c) fun _ ↦ measurable_id
    exact hind.precomp Subtype.val_injective
  · have hset : {ω : ℕ → Fin 4 | choiceIndicator canonicalChoice n i ω = 1} =
        (fun ω : ℕ → Fin 4 ↦ ω n) ⁻¹' ({i} : Set (Fin 4)) := by
      ext ω; simp [choiceIndicator]
    have hmeas : canonicalChainMeasure p₁ p₂ p₃ hp ((fun ω : ℕ → Fin 4 ↦ ω n) ⁻¹' {i}) =
        ENNReal.ofReal (stepProb p₁ p₂ p₃ i) := by
      rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton i),
        canonicalChainMeasure, Measure.infinitePi_map_eval,
        PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), canonicalStepPMF,
        PMF.ofFintype_apply]
    rw [hset, measureReal_def, hmeas, ENNReal.toReal_ofReal (hp i).1.le]

/-! ### Four-Way Step Linear Combinations, Mean, Variance, and Covariance -/

/-- Step linear combination `∑_{i=1}^4 u_i Z_n^i(ω)` of the four attachment indicators at step
`n`. -/
def stepLinComb {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (u : Fin 4 → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin 4, u i * choiceIndicator ξ n i ω

/-- Definitional unfolding of `stepLinComb`. -/
theorem stepLinComb_def {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (u : Fin 4 → ℝ) (n : ℕ) (ω : Ω) :
    stepLinComb ξ u n ω = ∑ i : Fin 4, u i * choiceIndicator ξ n i ω := by rfl

/-- `stepLinComb ξ u n ω` evaluates directly to `u (ξ n ω)`. -/
@[simp, grind =]
theorem stepLinComb_eq_apply {Ω : Type*} (ξ : ℕ → Ω → Fin 4) (u : Fin 4 → ℝ) (n : ℕ) (ω : Ω) :
    stepLinComb ξ u n ω = u (ξ n ω) := by
  simp [stepLinComb, choiceIndicator]

/-- Four-point expectation `∑_{i=1}^4 u_i p_i` with respect to `stepProb p₁ p₂ p₃`. -/
def fourPointMean (p₁ p₂ p₃ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, u i * stepProb p₁ p₂ p₃ i

/-- Definitional unfolding of `fourPointMean`. -/
theorem fourPointMean_def (p₁ p₂ p₃ : ℝ) (u : Fin 4 → ℝ) :
    fourPointMean p₁ p₂ p₃ u = ∑ i : Fin 4, u i * stepProb p₁ p₂ p₃ i := by rfl

/-- Four-point variance `(∑_{i=1}^4 u_i^2 p_i) - (∑_{i=1}^4 u_i p_i)^2` with respect to
`stepProb p₁ p₂ p₃`. -/
def fourPointVar (p₁ p₂ p₃ : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, u i ^ 2 * stepProb p₁ p₂ p₃ i) - (fourPointMean p₁ p₂ p₃ u) ^ 2

/-- Definitional unfolding of `fourPointVar`. -/
theorem fourPointVar_def (p₁ p₂ p₃ : ℝ) (u : Fin 4 → ℝ) :
    fourPointVar p₁ p₂ p₃ u =
      (∑ i : Fin 4, u i ^ 2 * stepProb p₁ p₂ p₃ i) - (fourPointMean p₁ p₂ p₃ u) ^ 2 := by rfl

/-- Four-point covariance `(∑_{i=1}^4 u_i v_i p_i) - (∑ u_i p_i)(∑ v_i p_i)` with respect to
`stepProb p₁ p₂ p₃`. -/
def fourPointCov (p₁ p₂ p₃ : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  (∑ i : Fin 4, u i * v i * stepProb p₁ p₂ p₃ i) -
    fourPointMean p₁ p₂ p₃ u * fourPointMean p₁ p₂ p₃ v

/-- Definitional unfolding of `fourPointCov`. -/
theorem fourPointCov_def (p₁ p₂ p₃ : ℝ) (u v : Fin 4 → ℝ) :
    fourPointCov p₁ p₂ p₃ u v =
      (∑ i : Fin 4, u i * v i * stepProb p₁ p₂ p₃ i) -
        fourPointMean p₁ p₂ p₃ u * fourPointMean p₁ p₂ p₃ v := by rfl

private lemma measurable_stepLinComb {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → Fin 4}
    {n : ℕ} (hξ : Measurable (ξ n)) (u : Fin 4 → ℝ) : Measurable (stepLinComb ξ u n) := by
  have heq : stepLinComb ξ u n = u ∘ ξ n := funext fun ω ↦ stepLinComb_eq_apply ξ u n ω
  rw [heq]; exact (measurable_of_finite u).comp hξ

private lemma memLp_stepLinComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃)
    (u : Fin 4 → ℝ) {n : ℕ} (hn : 2 ≤ n) (q : ℝ≥0∞) : MemLp (stepLinComb ξ u n) q P := by
  refine MemLp.of_bound (measurable_stepLinComb (hstep.measurable hn) u).aestronglyMeasurable
    (∑ i : Fin 4, |u i|) (.of_forall fun ω ↦ ?_)
  rw [stepLinComb_eq_apply, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun i : Fin 4 ↦ |u i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ (ξ n ω))

/-- Expected value of a step linear combination for `2 ≤ n` under `HasStepDist`. -/
theorem integral_stepLinComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) (u : Fin 4 → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, stepLinComb ξ u n ω ∂P = fourPointMean p₁ p₂ p₃ u := by
  simp_rw [stepLinComb_def]
  rw [integral_finsetSum _ fun i _ ↦ ?_]
  · simp_rw [integral_const_mul, hstep.integral_choiceIndicator hn, fourPointMean_def]
  · refine Integrable.const_mul ?_ (u i)
    exact (MemLp.of_bound (measurable_choiceIndicator (hstep.measurable hn) i).aestronglyMeasurable
      1 (.of_forall fun ω ↦ by rw [choiceIndicator_def]; split_ifs <;> norm_num)).integrable
      le_rfl

/-- Covariance of two step linear combinations at the same step `n ≥ 2` under `HasStepDist`. -/
theorem covariance_stepLinComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) (u v : Fin 4 → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    covariance (stepLinComb ξ u n) (stepLinComb ξ v n) P = fourPointCov p₁ p₂ p₃ u v := by
  rw [covariance_eq_sub (memLp_stepLinComb hstep u hn 2) (memLp_stepLinComb hstep v hn 2)]
  have hprod : stepLinComb ξ u n * stepLinComb ξ v n = stepLinComb ξ (fun i ↦ u i * v i) n := by
    ext ω; simp
  rw [hprod, integral_stepLinComb hstep _ hn, integral_stepLinComb hstep u hn,
    integral_stepLinComb hstep v hn, fourPointCov_def, fourPointMean_def]

/-- Variance of a step linear combination at step `n ≥ 2` under `HasStepDist`. -/
theorem variance_stepLinComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) (u : Fin 4 → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    variance (stepLinComb ξ u n) P = fourPointVar p₁ p₂ p₃ u := by
  rw [← covariance_self (measurable_stepLinComb (hstep.measurable hn) u).aemeasurable,
    covariance_stepLinComb hstep u u hn, fourPointCov_def, fourPointVar_def]
  simp_rw [sq]

/-- Under `Hypothesis2`, any non-constant four-point weight vector `u` (`u i ≠ u j`) has strictly
positive four-point variance `0 < fourPointVar p₁ p₂ p₃ u`. -/
theorem fourPointVar_pos_of_ne {p₁ p₂ p₃ : ℝ} (hp : Hypothesis2 p₁ p₂ p₃) {u : Fin 4 → ℝ}
    {i j : Fin 4} (hne : u i ≠ u j) : 0 < fourPointVar p₁ p₂ p₃ u := by
  let μ := fourPointMean p₁ p₂ p₃ u
  have hident : fourPointVar p₁ p₂ p₃ u =
      ∑ k : Fin 4, (u k - μ) ^ 2 * stepProb p₁ p₂ p₃ k := by
    dsimp only [μ, fourPointVar, fourPointMean]
    simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
    ring
  rw [hident]
  have hex : ∃ k : Fin 4, u k ≠ μ := by
    by_cases hi : u i = μ
    · exact ⟨j, fun hj ↦ hne (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨k₀, hk₀⟩ := hex
  exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (hp k).1.le)
    ⟨k₀, Finset.mem_univ k₀, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk₀)) (hp k₀).1⟩

/-! ### Quintic Variance Polynomial and Standard Normal Cumulative Integral -/

/-- Universal quintic variance polynomial `(1 / 30) (σ² n⁵ - 5 r n⁴ + 10 σ̃² n³ + ...)` appearing
across random cyclooctane topological indices. -/
noncomputable def varianceQuintic (σSq σTildeSq r : ℝ) (n : ℕ) : ℝ :=
  (1 / 30 : ℝ) * (σSq * (n : ℝ) ^ 5 - 5 * r * (n : ℝ) ^ 4 + 10 * σTildeSq * (n : ℝ) ^ 3 +
    (65 * r - 30 * σSq - 45 * σTildeSq) * (n : ℝ) ^ 2 +
    (59 * σSq + 65 * σTildeSq - 120 * r) * (n : ℝ) +
    (60 * r - 30 * σSq - 30 * σTildeSq))

/-- Definitional unfolding of `varianceQuintic`. -/
theorem varianceQuintic_def (σSq σTildeSq r : ℝ) (n : ℕ) :
    varianceQuintic σSq σTildeSq r n =
      (1 / 30 : ℝ) * (σSq * (n : ℝ) ^ 5 - 5 * r * (n : ℝ) ^ 4 + 10 * σTildeSq * (n : ℝ) ^ 3 +
        (65 * r - 30 * σSq - 45 * σTildeSq) * (n : ℝ) ^ 2 +
        (59 * σSq + 65 * σTildeSq - 120 * r) * (n : ℝ) +
        (60 * r - 30 * σSq - 30 * σTildeSq)) := by rfl

/-- `varianceQuintic` vanishes at `n = 1`. -/
@[simp, grind =]
theorem varianceQuintic_one (σSq σTildeSq r : ℝ) : varianceQuintic σSq σTildeSq r 1 = 0 := by
  rw [varianceQuintic_def]; norm_num; ring

/-- `varianceQuintic` vanishes at `n = 2`. -/
@[simp, grind =]
theorem varianceQuintic_two (σSq σTildeSq r : ℝ) : varianceQuintic σSq σTildeSq r 2 = 0 := by
  rw [varianceQuintic_def]; norm_num; ring

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ b ∈ Finset.Icc 1 m, f b = ∑ j ∈ Finset.range m, f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, Finset.sum_range_succ, add_comm]

private lemma sum_range_cast_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_sq (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_cube (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) ^ 3 = ((m : ℝ) * ((m : ℝ) - 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_cast_fourth (m : ℕ) :
    ∑ j ∈ Finset.range m, (j : ℝ) ^ 4 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) *
        (3 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 1) / 30 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Closed-form polynomial identity equating the weighted quadratic variance sum over
`b ∈ {1, ..., n - 2}` to `varianceQuintic σSq σTildeSq r n` for all `1 ≤ n`. -/
theorem sum_sq_mul_quad_eq_varianceQuintic {n : ℕ} (hn : 1 ≤ n) (σSq σTildeSq r : ℝ) :
    (∑ b ∈ Finset.Icc 1 (n - 2),
      ((n : ℝ) - (b : ℝ) - 1) ^ 2 *
        (((b : ℝ) + 1) ^ 2 * σSq - 2 * ((b : ℝ) + 1) * r + σTildeSq)) =
      varianceQuintic σSq σTildeSq r n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by lia⟩
    have hm : m + 2 - 2 = m := by lia
    rw [hm, sum_Icc_one_eq_sum_range]
    have hpoly : ∀ j : ℕ,
        (((m + 2 : ℕ) : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) ^ 2 *
            ((((j + 1 : ℕ) : ℝ) + 1) ^ 2 * σSq - 2 * (((j + 1 : ℕ) : ℝ) + 1) * r + σTildeSq) =
          σSq * (j : ℝ) ^ 4 +
            ((4 - 2 * (m : ℝ)) * σSq - 2 * r) * (j : ℝ) ^ 3 +
            (((m : ℝ) ^ 2 - 8 * (m : ℝ) + 4) * σSq + (4 * (m : ℝ) - 4) * r + σTildeSq) *
              (j : ℝ) ^ 2 +
            ((4 * (m : ℝ) ^ 2 - 8 * (m : ℝ)) * σSq + (-2 * (m : ℝ) ^ 2 + 8 * (m : ℝ)) * r -
              2 * (m : ℝ) * σTildeSq) * (j : ℝ) +
            (4 * (m : ℝ) ^ 2 * σSq - 4 * (m : ℝ) ^ 2 * r + (m : ℝ) ^ 2 * σTildeSq) := fun j ↦ by
      push_cast; ring
    simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast_fourth,
      sum_range_cast_cube, sum_range_cast_sq, sum_range_cast_one, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, varianceQuintic_def]
    push_cast; ring

/-- Standard normal cumulative integral `∫_{(-∞, a]} (1 / √(2π)) exp(-t² / 2) dt`. -/
noncomputable def stdNormalCdfIntegral (a : ℝ) : ℝ :=
  ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)

/-- Definitional unfolding of `stdNormalCdfIntegral`. -/
theorem stdNormalCdfIntegral_def (a : ℝ) :
    stdNormalCdfIntegral a =
      ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by rfl

/-- The Gaussian integral `stdNormalCdfIntegral a` coincides with the cumulative distribution
function `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) a`. -/
theorem stdNormalCdfIntegral_eq_cdf_gaussianReal (a : ℝ) :
    stdNormalCdfIntegral a = cdf (gaussianReal 0 1) a := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic a),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun t _ ↦
      gaussianPDFReal_nonneg 0 1 t), stdNormalCdfIntegral_def]
  refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
  rw [gaussianPDFReal_def]
  simp [one_div]

/-! ### Universal Second-Order Random-Chain Recurrence Engine -/

private lemma sum_Icc_one_pred_succ {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n : ℕ}
    (hn : 1 ≤ n) : ∑ b ∈ Finset.Icc 1 n, f b = (∑ b ∈ Finset.Icc 1 (n - 1), f b) + f n := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  have hnot : n ∉ Finset.Icc 1 (n - 1) := by simp; lia
  rw [hIcc, Finset.sum_insert hnot, add_comm]

/-- Pointwise single-sum telescoping formula for the first-difference auxiliary observable `R n ω`
for all `1 ≤ n`. -/
theorem aux_eq_sum_of_chainRecurrence {Ω : Type*} {ξ : ℕ → Ω → Fin 4} {u v : Fin 4 → ℝ}
    {R : ℕ → Ω → ℝ} {r₁ : ℝ} (hR1 : ∀ ω, R 1 ω = r₁)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    R n ω = r₁ + ∑ b ∈ Finset.Icc 1 (n - 1),
      (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω) := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp [hR1 ω]
  · rw [hR_step (m + 1) (by lia) ω, Nat.add_sub_cancel, ih, sum_Icc_one_pred_succ _ hm]
    push_cast; ring

/-- Pointwise telescoping double-sum representation of any observable `X : ℕ → Ω → ℝ` satisfying a
second-order random-chain recurrence with auxiliary process `R : ℕ → Ω → ℝ` (`1 ≤ n`). -/
theorem eq_doubleSum_of_chainRecurrence {Ω : Type*} {ξ : ℕ → Ω → Fin 4} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    X n ω = x₁ + ((n : ℝ) - 1) * r₁ + (∑ a ∈ Finset.Icc 1 (n - 1), (α * (a : ℝ) + β)) +
      ∑ b ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) - (b : ℝ) - 1) *
          (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω) := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp [hX1 ω]
  · rw [hX_step m hm ω, ih, aux_eq_sum_of_chainRecurrence hR1 hR_step hm ω]
    have hdet : ∑ a ∈ Finset.Icc 1 (m + 1 - 1), (α * (a : ℝ) + β) =
        (∑ a ∈ Finset.Icc 1 (m - 1), (α * (a : ℝ) + β)) + (α * (m : ℝ) + β) := by
      rw [Nat.add_sub_cancel, sum_Icc_one_pred_succ _ hm]
    rw [hdet]
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp; ring
    · let Δ : ℕ → ℝ := fun b ↦
        ((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω
      have hm1 : 1 ≤ m - 1 := by lia
      have htop : m + 1 - 2 = m - 1 := by lia
      have hsub : m - 1 - 1 = m - 2 := by lia
      have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub hm
      have hsumR : ∑ b ∈ Finset.Icc 1 (m - 1), Δ b =
          (∑ b ∈ Finset.Icc 1 (m - 2), Δ b) + Δ (m - 1) := by
        simpa only [hsub] using sum_Icc_one_pred_succ Δ hm1
      have hsumX : ∑ b ∈ Finset.Icc 1 (m + 1 - 2), (((m + 1 : ℕ) : ℝ) - (b : ℝ) - 1) * Δ b =
          (∑ b ∈ Finset.Icc 1 (m - 2), (((m + 1 : ℕ) : ℝ) - (b : ℝ) - 1) * Δ b) + Δ (m - 1) := by
        rw [htop, sum_Icc_one_pred_succ _ hm1, hsub]
        congr 1; rw [hcast]; push_cast; ring
      have hcomb : (∑ b ∈ Finset.Icc 1 (m - 2), ((m : ℝ) - (b : ℝ) - 1) * Δ b) +
          (∑ b ∈ Finset.Icc 1 (m - 2), Δ b) =
            ∑ b ∈ Finset.Icc 1 (m - 2), (((m + 1 : ℕ) : ℝ) - (b : ℝ) - 1) * Δ b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        push_cast; ring
      dsimp only [Δ] at hsumR hsumX hcomb
      rw [hsumR, hsumX, ← hcomb]; push_cast; ring

/-- Measurability of `X n` (`1 ≤ n`) under `HasStepDist`. -/
theorem measurable_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ} {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) : Measurable (X n) := by
  have heq : X n = fun ω ↦ x₁ + ((n : ℝ) - 1) * r₁ +
      (∑ a ∈ Finset.Icc 1 (n - 1), (α * (a : ℝ) + β)) +
      ∑ b ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) - (b : ℝ) - 1) *
          (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω) :=
    funext (eq_doubleSum_of_chainRecurrence hX1 hR1 hX_step hR_step hn)
  rw [heq]
  refine measurable_const.add <| Finset.measurable_sum _ fun b hb ↦ ?_
  have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
  exact ((measurable_stepLinComb (hstep.measurable hb2) u).const_mul _ |>.sub
    (measurable_stepLinComb (hstep.measurable hb2) v)).const_mul _

/-- Almost-everywhere measurability of `X n` (`1 ≤ n`) under `HasStepDist`. -/
theorem aemeasurable_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ} {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) : AEMeasurable (X n) P :=
  (measurable_of_chainRecurrence hstep hX1 hR1 hX_step hR_step hn).aemeasurable

/-- Square-integrability `MemLp (X n) 2 P` (`1 ≤ n`) on a finite measure space under
`HasStepDist`. -/
theorem memLp_two_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) : MemLp (X n) 2 P := by
  have heq : X n = (fun _ ↦ x₁ + ((n : ℝ) - 1) * r₁ +
      ∑ a ∈ Finset.Icc 1 (n - 1), (α * (a : ℝ) + β)) +
      fun ω ↦ ∑ b ∈ Finset.Icc 1 (n - 2),
        ((n : ℝ) - (b : ℝ) - 1) *
          (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω) :=
    funext (eq_doubleSum_of_chainRecurrence hX1 hR1 hX_step hR_step hn)
  rw [heq]
  refine (memLp_const _).add <| memLp_finsetSum _ fun b hb ↦ ?_
  have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
  exact (((memLp_stepLinComb hstep u hb2 2).const_mul ((b : ℝ) + 1)).sub
    (memLp_stepLinComb hstep v hb2 2)).const_mul ((n : ℝ) - (b : ℝ) - 1)

private lemma memLp_two_aux_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {R : ℕ → Ω → ℝ} {r₁ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) (hR1 : ∀ ω, R 1 ω = r₁)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) : MemLp (R n) 2 P := by
  have heq : R n = (fun _ ↦ r₁) + fun ω ↦ ∑ b ∈ Finset.Icc 1 (n - 1),
      (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω) :=
    funext (aux_eq_sum_of_chainRecurrence hR1 hR_step hn)
  rw [heq]
  refine (memLp_const _).add <| memLp_finsetSum _ fun b hb ↦ ?_
  have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
  exact ((memLp_stepLinComb hstep u hb2 2).const_mul ((b : ℝ) + 1)).sub
    (memLp_stepLinComb hstep v hb2 2)

/-- Exact quadratic closed form for the expected auxiliary observable `∫ ω, R n ω ∂P` (`1 ≤ n`),
requiring only `[IsProbabilityMeasure P]` and `HasStepDist P ξ p₁ p₂ p₃`. -/
theorem integral_aux_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {R : ℕ → Ω → ℝ} {r₁ : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃) (hR1 : ∀ ω, R 1 ω = r₁)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, R n ω ∂P =
      (fourPointMean p₁ p₂ p₃ u / 2) * (n : ℝ) ^ 2 +
        (fourPointMean p₁ p₂ p₃ u / 2 - fourPointMean p₁ p₂ p₃ v) * (n : ℝ) +
        (r₁ - fourPointMean p₁ p₂ p₃ u + fourPointMean p₁ p₂ p₃ v) := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp_rw [hR1]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  · have hRm : Integrable (R m) P :=
      (memLp_two_aux_of_chainRecurrence hstep hR1 hR_step hm).integrable one_le_two
    have hu_int : Integrable (fun ω ↦ ((m + 1 : ℕ) : ℝ) * stepLinComb ξ u (m + 1) ω) P :=
      ((memLp_stepLinComb hstep u (by lia : 2 ≤ m + 1) 2).integrable one_le_two).const_mul _
    have hv_int : Integrable (stepLinComb ξ v (m + 1)) P :=
      (memLp_stepLinComb hstep v (by lia : 2 ≤ m + 1) 2).integrable one_le_two
    have hsum_int : Integrable (fun ω ↦ R m ω + ((m + 1 : ℕ) : ℝ) * stepLinComb ξ u (m + 1) ω) P :=
      hRm.add hu_int
    have hint_step : ∫ ω, R (m + 1) ω ∂P =
        ∫ ω, (R m ω + ((m + 1 : ℕ) : ℝ) * stepLinComb ξ u (m + 1) ω) -
          stepLinComb ξ v (m + 1) ω ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        simpa [Nat.add_sub_cancel] using hR_step (m + 1) (by lia) ω)
    rw [hint_step, integral_sub hsum_int hv_int, integral_add hRm hu_int,
      integral_const_mul, integral_stepLinComb hstep u (by lia),
      integral_stepLinComb hstep v (by lia), ih]
    push_cast; ring

/-- Exact cubic closed form for the expected observable `∫ ω, X n ω ∂P` (`1 ≤ n`), requiring only
`[IsProbabilityMeasure P]` and `HasStepDist P ξ p₁ p₂ p₃`. -/
theorem integral_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, X n ω ∂P =
      (fourPointMean p₁ p₂ p₃ u / 6) * (n : ℝ) ^ 3 +
        ((α - fourPointMean p₁ p₂ p₃ v) / 2) * (n : ℝ) ^ 2 +
        (r₁ + β - α / 2 - (7 / 6 : ℝ) * fourPointMean p₁ p₂ p₃ u +
          (3 / 2 : ℝ) * fourPointMean p₁ p₂ p₃ v) * (n : ℝ) +
        (x₁ - r₁ - β + fourPointMean p₁ p₂ p₃ u - fourPointMean p₁ p₂ p₃ v) := by
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) n hn
  · simp_rw [hX1]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  · have hXm : Integrable (X m) P :=
      (memLp_two_of_chainRecurrence hstep hX1 hR1 hX_step hR_step hm).integrable one_le_two
    have hRm : Integrable (R m) P :=
      (memLp_two_aux_of_chainRecurrence hstep hR1 hR_step hm).integrable one_le_two
    have hXR_int : Integrable (fun ω ↦ X m ω + R m ω) P := hXm.add hRm
    have hint_step : ∫ ω, X (m + 1) ω ∂P = ∫ ω, (X m ω + R m ω) + (α * (m : ℝ) + β) ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by rw [hX_step m hm ω]; ring)
    rw [hint_step, integral_add hXR_int (integrable_const _), integral_add hXm hRm,
      integral_const, probReal_univ, smul_eq_mul, one_mul, ih,
      integral_aux_of_chainRecurrence hstep hR1 hR_step hm]
    push_cast; ring

/-- Exact quintic variance formula for any second-order random-chain observable `X n` (`1 ≤ n`)
under `Hypothesis1`. -/
theorem variance_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (h1 : Hypothesis1 P ξ p₁ p₂ p₃)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 1 ≤ n) :
    variance (X n) P =
      varianceQuintic (fourPointVar p₁ p₂ p₃ u) (fourPointVar p₁ p₂ p₃ v)
        (fourPointCov p₁ p₂ p₃ u v) n := by
  have hstep := h1.hasStepDist
  let c₀ : ℝ := x₁ + ((n : ℝ) - 1) * r₁ + ∑ a ∈ Finset.Icc 1 (n - 1), (α * (a : ℝ) + β)
  let Y : ℕ → Ω → ℝ := fun b ω ↦
    ((n : ℝ) - (b : ℝ) - 1) *
      (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω - stepLinComb ξ v (b + 1) ω)
  have hX_eq : X n = fun ω ↦ c₀ + (∑ b ∈ Finset.Icc 1 (n - 2), Y b) ω := by
    ext ω; rw [Finset.sum_apply]
    exact eq_doubleSum_of_chainRecurrence hX1 hR1 hX_step hR_step hn ω
  have hY_mem : ∀ b ∈ Finset.Icc 1 (n - 2), MemLp (Y b) 2 P := fun b hb ↦ by
    have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
    exact (((memLp_stepLinComb hstep u hb2 2).const_mul _).sub
      (memLp_stepLinComb hstep v hb2 2)).const_mul _
  have hY_indep : Set.Pairwise (↑(Finset.Icc 1 (n - 2))) fun b₁ b₂ ↦ Y b₁ ⟂ᵢ[P] Y b₂ := by
    intro b₁ hb₁ b₂ hb₂ hne
    have hb₁2 : 2 ≤ b₁ + 1 := by simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁; lia
    have hb₂2 : 2 ≤ b₂ + 1 := by simp only [Finset.mem_coe, Finset.mem_Icc] at hb₂; lia
    have hsub_ne : (⟨b₁ + 1, hb₁2⟩ : {m : ℕ // 2 ≤ m}) ≠ ⟨b₂ + 1, hb₂2⟩ := by
      intro heq; apply hne; injection heq; lia
    have hind_ξ := h1.iIndepFun.indepFun hsub_ne
    let g (b : ℕ) (i : Fin 4) : ℝ := ((n : ℝ) - (b : ℝ) - 1) * (((b : ℝ) + 1) * u i - v i)
    have hYb (b : ℕ) : Y b = g b ∘ ξ (b + 1) := by ext ω; simp [Y, g]
    rw [hYb b₁, hYb b₂]
    exact hind_ξ.comp (measurable_of_finite (g b₁)) (measurable_of_finite (g b₂))
  rw [hX_eq, variance_const_add (memLp_finsetSum' _ hY_mem).aestronglyMeasurable c₀,
    IndepFun.variance_sum hY_mem hY_indep, ← sum_sq_mul_quad_eq_varianceQuintic hn]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
  have hu_mem : MemLp (fun ω ↦ ((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω) 2 P :=
    (memLp_stepLinComb hstep u hb2 2).const_mul _
  have hv_mem : MemLp (stepLinComb ξ v (b + 1)) 2 P := memLp_stepLinComb hstep v hb2 2
  dsimp only [Y]
  rw [variance_const_mul, variance_fun_sub hu_mem hv_mem, variance_const_mul,
    covariance_const_mul_left, variance_stepLinComb hstep u hb2, variance_stepLinComb hstep v hb2,
    covariance_stepLinComb hstep u v hb2]
  ring

/-- Strict positivity of `variance (X n) P` for all `3 ≤ n` under `Hypothesis1`, `Hypothesis2`, and
non-degeneracy of the initial step increment `2 * u - v`. -/
theorem variance_pos_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (h1 : Hypothesis1 P ξ p₁ p₂ p₃)
    (h2 : Hypothesis2 p₁ p₂ p₃) (huv : ∃ i j : Fin 4, 2 * u i - v i ≠ 2 * u j - v j)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {n : ℕ} (hn : 3 ≤ n) : 0 < variance (X n) P := by
  obtain ⟨i, j, hij⟩ := huv
  rw [variance_of_chainRecurrence h1 hX1 hR1 hX_step hR_step (by lia),
    ← sum_sq_mul_quad_eq_varianceQuintic (by lia)]
  have hterm_eq : ∀ b : ℕ,
      ((b : ℝ) + 1) ^ 2 * fourPointVar p₁ p₂ p₃ u -
          2 * ((b : ℝ) + 1) * fourPointCov p₁ p₂ p₃ u v + fourPointVar p₁ p₂ p₃ v =
        fourPointVar p₁ p₂ p₃ (fun k ↦ ((b : ℝ) + 1) * u k - v k) := fun b ↦ by
    simp only [fourPointVar_def, fourPointCov_def, fourPointMean_def, Fin.sum_univ_four]
    ring
  simp_rw [hterm_eq]
  have hnonneg : ∀ b ∈ Finset.Icc 1 (n - 2),
      0 ≤ ((n : ℝ) - (b : ℝ) - 1) ^ 2 *
        fourPointVar p₁ p₂ p₃ (fun k ↦ ((b : ℝ) + 1) * u k - v k) := fun b _ ↦ by
    refine mul_nonneg (sq_nonneg _) ?_
    let μb := fourPointMean p₁ p₂ p₃ (fun k ↦ ((b : ℝ) + 1) * u k - v k)
    have hid : fourPointVar p₁ p₂ p₃ (fun k ↦ ((b : ℝ) + 1) * u k - v k) =
        ∑ k : Fin 4, (((b : ℝ) + 1) * u k - v k - μb) ^ 2 * stepProb p₁ p₂ p₃ k := by
      dsimp only [μb, fourPointVar, fourPointMean]
      simp only [Fin.sum_univ_four, stepProb_zero, stepProb_one, stepProb_two, stepProb_three]
      ring
    rw [hid]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (h2 k).1.le
  refine Finset.sum_pos' hnonneg ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩, ?_⟩
  have hn_gt : (0 : ℝ) < (n : ℝ) - (1 : ℕ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast; linarith
  have h1_two : (fun k : Fin 4 ↦ (((1 : ℕ) : ℝ) + 1) * u k - v k) = fun k ↦ 2 * u k - v k := by
    ext k; norm_num
  rw [h1_two]
  exact mul_pos (sq_pos_of_pos hn_gt) (fourPointVar_pos_of_ne h2 hij)

/-! ### Asymptotic Normality via Weighted Lindeberg–Feller and Pólya–Slutsky -/

private lemma identDistrib_choice_of_hasStepDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ}
    (hstep : HasStepDist P ξ p₁ p₂ p₃) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    IdentDistrib (ξ m) (ξ n) P P where
  aemeasurable_fst := (hstep.measurable hm).aemeasurable
  aemeasurable_snd := (hstep.measurable hn).aemeasurable
  map_eq := by
    classical
    ext s hs
    have hs_eq : s = ⋃ i ∈ Finset.univ.filter (· ∈ s), ({i} : Set (Fin 4)) := by
      ext i; simp
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ.filter (· ∈ s)))
        (fun i : Fin 4 ↦ ({i} : Set (Fin 4))) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hs_eq, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _,
      measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.map_apply (hstep.measurable hm) (measurableSet_singleton i),
      Measure.map_apply (hstep.measurable hn) (measurableSet_singleton i),
      ← ofReal_measureReal, ← ofReal_measureReal]
    change ENNReal.ofReal (P.real {ω | ξ m ω = i}) = ENNReal.ofReal (P.real {ω | ξ n ω = i})
    rw [hstep.prob_choice_eq hm i, hstep.prob_choice_eq hn i]

private lemma tendsto_inv_cast_nat_pow {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ d)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    tendsto_natCast_atTop_atTop
  simpa only [inv_pow, zero_pow hd] using h1.pow d

private lemma tendsto_sqrt_div_sqrt_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul hsqrt

private lemma tendsto_varianceQuintic_div_pow_five {σSq : ℝ} (hσ : 0 < σSq) (σTildeSq r : ℝ) :
    Tendsto (fun n : ℕ ↦ varianceQuintic σSq σTildeSq r n / ((σSq / 30) * (n : ℝ) ^ 5))
      atTop (𝓝 1) := by
  let f : ℕ → ℝ := fun n ↦
    1 - (5 * r / σSq) * ((n : ℝ) ^ 1)⁻¹ +
      (10 * σTildeSq / σSq) * ((n : ℝ) ^ 2)⁻¹ +
      ((65 * r - 30 * σSq - 45 * σTildeSq) / σSq) * ((n : ℝ) ^ 3)⁻¹ +
      ((59 * σSq + 65 * σTildeSq - 120 * r) / σSq) * ((n : ℝ) ^ 4)⁻¹ +
      ((60 * r - 30 * σSq - 30 * σTildeSq) / σSq) * ((n : ℝ) ^ 5)⁻¹
  have hf : Tendsto f atTop (𝓝 1) := by
    dsimp only [f]
    have t1 := (tendsto_inv_cast_nat_pow (d := 1) (by positivity)).const_mul (5 * r / σSq)
    have t2 := (tendsto_inv_cast_nat_pow (d := 2) (by positivity)).const_mul (10 * σTildeSq / σSq)
    have t3 := (tendsto_inv_cast_nat_pow (d := 3) (by positivity)).const_mul
      ((65 * r - 30 * σSq - 45 * σTildeSq) / σSq)
    have t4 := (tendsto_inv_cast_nat_pow (d := 4) (by positivity)).const_mul
      ((59 * σSq + 65 * σTildeSq - 120 * r) / σSq)
    have t5 := (tendsto_inv_cast_nat_pow (d := 5) (by positivity)).const_mul
      ((60 * r - 30 * σSq - 30 * σTildeSq) / σSq)
    simpa using (((((tendsto_const_nhds (x := (1 : ℝ))).sub t1).add t2).add t3).add t4).add t5
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by lia)
  dsimp only [f]; rw [varianceQuintic_def]
  field_simp [hσ.ne', hn_pos.ne']

private lemma tendstoInDistribution_weightedStepSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u : Fin 4 → ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃) (hu : ∃ i j : Fin 4, u i ≠ u j) :
    TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ Finset.range ((n + 1) - 2),
        (Real.sqrt 30 / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          ((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) - (j : ℝ) - 2)) *
          ((stepLinComb ξ u (j + 2) ω - fourPointMean p₁ p₂ p₃ u) /
            Real.sqrt (fourPointVar p₁ p₂ p₃ u)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hstep := h1.hasStepDist
  obtain ⟨i₀, j₀, hij₀⟩ := hu
  let σSq := fourPointVar p₁ p₂ p₃ u
  have hσSq_pos : 0 < σSq := fourPointVar_pos_of_ne h2 hij₀
  let σu := Real.sqrt σSq
  let μu := fourPointMean p₁ p₂ p₃ u
  let W : ℕ → Ω → ℝ := fun j ω ↦ (stepLinComb ξ u (j + 2) ω - μu) / σu
  have hW_indep : iIndepFun W P := by
    have hinj : Function.Injective (fun j : ℕ ↦ (⟨j + 2, by lia⟩ : {m : ℕ // 2 ≤ m})) :=
      fun j₁ j₂ h ↦ by injection h; lia
    have hind_ξ := h1.iIndepFun.precomp hinj
    let g : Fin 4 → ℝ := fun i ↦ (u i - μu) / σu
    have hW_eq : W = fun j ↦ g ∘ ξ (j + 2) := by ext j ω; simp [W, g]
    rw [hW_eq]
    exact hind_ξ.comp (fun _ ↦ g) fun _ ↦ measurable_of_finite g
  have hW_ident : ∀ j, IdentDistrib (W j) (W 0) P P := fun j ↦ by
    let g : Fin 4 → ℝ := fun i ↦ (u i - μu) / σu
    simpa [W, g, Function.comp_def] using
      (identDistrib_choice_of_hasStepDist hstep (m := j + 2) (n := 2) (by lia) le_rfl).comp
        (measurable_of_finite g)
  have hW_mean : ∫ ω, W 0 ω ∂P = 0 := by
    dsimp only [W]
    rw [integral_div, integral_sub ((memLp_stepLinComb hstep u (n := 2) le_rfl 2).integrable
      one_le_two) (integrable_const _), integral_stepLinComb hstep u le_rfl, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, zero_div]
  have hW_sq : ∫ ω, W 0 ω ^ 2 ∂P = 1 := by
    have hrew : (fun ω ↦ W 0 ω ^ 2) =
        fun ω ↦ (stepLinComb ξ u 2 ω - ∫ ω', stepLinComb ξ u 2 ω' ∂P) ^ 2 / σu ^ 2 := by
      ext ω; rw [integral_stepLinComb hstep u le_rfl]; dsimp only [W, μu]; ring
    rw [hrew, integral_div, ← variance_eq_integral
      (measurable_stepLinComb (hstep.measurable le_rfl) u).aemeasurable,
      variance_stepLinComb hstep u le_rfl, Real.sq_sqrt hσSq_pos.le]
    exact div_self hσSq_pos.ne'
  let mN : ℕ → ℕ := fun n ↦ n + 1
  let k : ℕ → ℕ := fun n ↦ mN n - 2
  let c : ℕ → ℕ → ℝ := fun n j ↦
    Real.sqrt 30 / ((mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)) *
      ((j : ℝ) + 2) * ((mN n : ℝ) - (j : ℝ) - 2)
  have hc_sq : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), c n j ^ 2) atTop
      (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hlim : Tendsto (fun N : ℕ ↦ varianceQuintic 1 0 0 N / ((1 / 30 : ℝ) * (N : ℝ) ^ 5))
        atTop (𝓝 1) := tendsto_varianceQuintic_div_pow_five zero_lt_one 0 0
    have hlim_succ : Tendsto
        (fun n : ℕ ↦ varianceQuintic 1 0 0 (mN n) / ((1 / 30 : ℝ) * (mN n : ℝ) ^ 5))
        atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
      simpa [mN] using (tendsto_add_atTop_iff_nat 1).mpr hlim
    refine hlim_succ.congr fun n ↦ ?_
    have hm_pos : (0 : ℝ) < (mN n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hsum_q := sum_sq_mul_quad_eq_varianceQuintic (n := mN n) (Nat.succ_le_succ (Nat.zero_le n))
      1 0 0
    rw [sum_Icc_one_eq_sum_range] at hsum_q
    have hpull : varianceQuintic 1 0 0 (mN n) / ((1 / 30 : ℝ) * (mN n : ℝ) ^ 5) =
        (30 / (mN n : ℝ) ^ 5) * varianceQuintic 1 0 0 (mN n) := by field_simp [hm_pos.ne']
    rw [hpull, ← hsum_q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]
    have hsq_30 : Real.sqrt 30 ^ 2 = (30 : ℝ) := Real.sq_sqrt (by positivity)
    have hsq_m : Real.sqrt (mN n : ℝ) ^ 2 = (mN n : ℝ) := Real.sq_sqrt hm_pos.le
    rw [mul_pow, mul_pow, div_pow, mul_pow, hsq_30, hsq_m]
    push_cast; field_simp [hm_pos.ne']; ring
  have hc_max : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j < k n, |c n j| ≤ ε := fun ε hε ↦ by
    have htend : Tendsto (fun n : ℕ ↦ Real.sqrt 30 / Real.sqrt (mN n : ℝ)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_div_sqrt_nat (Real.sqrt 30))
    filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn j hj
    have hm_pos : (0 : ℝ) < (mN n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hj_lt : j + 2 < mN n := by dsimp only [k] at hj; lia
    have hj1 : 0 ≤ (j : ℝ) + 2 := by positivity
    have hj2 : (j : ℝ) + 2 ≤ (mN n : ℝ) := by exact_mod_cast hj_lt.le
    have hj3 : 0 ≤ (mN n : ℝ) - (j : ℝ) - 2 := by linarith
    have hc_nn : 0 ≤ c n j := by
      dsimp only [c]
      exact mul_nonneg (mul_nonneg (by positivity) hj1) hj3
    rw [abs_of_nonneg hc_nn]; dsimp only [c]
    have hprod_le : ((j : ℝ) + 2) * ((mN n : ℝ) - (j : ℝ) - 2) ≤ (mN n : ℝ) ^ 2 := by nlinarith
    calc Real.sqrt 30 / ((mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)) * ((j : ℝ) + 2) *
            ((mN n : ℝ) - (j : ℝ) - 2)
        = Real.sqrt 30 / ((mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)) *
            (((j : ℝ) + 2) * ((mN n : ℝ) - (j : ℝ) - 2)) := by ring
      _ ≤ Real.sqrt 30 / ((mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)) * (mN n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = Real.sqrt 30 / Real.sqrt (mN n : ℝ) := by
          field_simp [hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      _ ≤ ε := hn.le
  exact tendstoInDistribution_sum_mul_of_identDistrib hW_mean hW_sq hW_indep hW_ident hc_sq hc_max
    HasLaw.id

private lemma tendsto_measure_dist_rescaledChain_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (hstep : HasStepDist P ξ p₁ p₂ p₃)
    (hσSq_pos : 0 < fourPointVar p₁ p₂ p₃ u)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε ≤ dist
      ((X (n + 1) ω - ∫ ω', X (n + 1) ω' ∂P) /
        ((Real.sqrt (fourPointVar p₁ p₂ p₃ u) / Real.sqrt 30) *
          ((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)))
      (∑ j ∈ Finset.range ((n + 1) - 2),
        (Real.sqrt 30 / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
          ((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) - (j : ℝ) - 2)) *
          ((stepLinComb ξ u (j + 2) ω - fourPointMean p₁ p₂ p₃ u) /
            Real.sqrt (fourPointVar p₁ p₂ p₃ u)))}) atTop (𝓝 0) := by
  let σu := Real.sqrt (fourPointVar p₁ p₂ p₃ u)
  have hσu_pos : 0 < σu := Real.sqrt_pos.mpr hσSq_pos
  let μu := fourPointMean p₁ p₂ p₃ u
  let μv := fourPointMean p₁ p₂ p₃ v
  let mN (n : ℕ) : ℕ := n + 1
  let k (n : ℕ) : ℕ := mN n - 2
  let W (j : ℕ) (ω : Ω) : ℝ := (stepLinComb ξ u (j + 2) ω - μu) / σu
  let c (n j : ℕ) : ℝ := Real.sqrt 30 / ((mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)) *
    ((j : ℝ) + 2) * ((mN n : ℝ) - (j : ℝ) - 2)
  let s₀ (n : ℕ) : ℝ := (σu / Real.sqrt 30) * (mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)
  let Y₀ (n : ℕ) (ω : Ω) : ℝ := (X (mN n) ω - ∫ ω', X (mN n) ω' ∂P) / s₀ n
  let Mv : ℝ := (∑ i : Fin 4, |v i|) + |μv|
  have hbnd_tend : Tendsto (fun n : ℕ ↦ (Mv * Real.sqrt 30 / σu) / Real.sqrt (mN n : ℝ))
      atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sqrt_div_sqrt_nat (Mv * Real.sqrt 30 / σu))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_order.mp hbnd_tend).2 ε hε] with n hn
  symm
  rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ dist (Y₀ n ω)
    (∑ j ∈ Finset.range (k n), c n j * W j ω)}) fun ω hge ↦ ?_, measureReal_empty]
  have hm1 : 1 ≤ mN n := Nat.succ_le_succ (Nat.zero_le n)
  have hm_pos : (0 : ℝ) < (mN n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs₀_pos : 0 < s₀ n := by dsimp only [s₀]; positivity
  let det : ℝ := x₁ + ((mN n : ℝ) - 1) * r₁ + ∑ a ∈ Finset.Icc 1 (mN n - 1), (α * (a : ℝ) + β)
  let term (b : ℕ) (ω' : Ω) : ℝ :=
    ((mN n : ℝ) - (b : ℝ) - 1) *
      (((b : ℝ) + 1) * stepLinComb ξ u (b + 1) ω' - stepLinComb ξ v (b + 1) ω')
  have hX_fn : X (mN n) = fun ω' ↦ det + ∑ b ∈ Finset.Icc 1 (k n), term b ω' :=
    funext (eq_doubleSum_of_chainRecurrence hX1 hR1 hX_step hR_step hm1)
  have hterm_int : ∀ b ∈ Finset.Icc 1 (k n), Integrable (term b) P := fun b hb ↦ by
    have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
    exact ((((memLp_stepLinComb hstep u hb2 2).const_mul _).sub
      (memLp_stepLinComb hstep v hb2 2)).const_mul _).integrable one_le_two
  have hint_X : ∫ ω', X (mN n) ω' ∂P =
      det + ∑ b ∈ Finset.Icc 1 (k n), ((mN n : ℝ) - (b : ℝ) - 1) *
        (((b : ℝ) + 1) * μu - μv) := by
    rw [hX_fn, integral_add (integrable_const _) (integrable_finsetSum _ hterm_int),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_finsetSum _ hterm_int]
    congr 1; refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb2 : 2 ≤ b + 1 := by simp only [Finset.mem_Icc] at hb; lia
    dsimp only [term]
    rw [integral_const_mul, integral_sub
      (((memLp_stepLinComb hstep u hb2 2).integrable one_le_two).const_mul _)
      ((memLp_stepLinComb hstep v hb2 2).integrable one_le_two), integral_const_mul,
      integral_stepLinComb hstep u hb2, integral_stepLinComb hstep v hb2]
  have hdiff_eq : Y₀ n ω - (∑ j ∈ Finset.range (k n), c n j * W j ω) =
      -(∑ j ∈ Finset.range (k n),
        ((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)) / s₀ n := by
    have hXω : X (mN n) ω = det + ∑ b ∈ Finset.Icc 1 (k n), term b ω := congrFun hX_fn ω
    dsimp only [Y₀]
    rw [hXω, hint_X, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sum_Icc_one_eq_sum_range]
    have hterm_rw : (∑ j ∈ Finset.range (k n), (term (j + 1) ω -
          ((mN n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) * ((((j + 1 : ℕ) : ℝ) + 1) * μu - μv))) =
        ∑ j ∈ Finset.range (k n),
          (((mN n : ℝ) - (j : ℝ) - 2) * ((j : ℝ) + 2) * (stepLinComb ξ u (j + 2) ω - μu) -
            ((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; push_cast; ring
    rw [hterm_rw, Finset.sum_sub_distrib, sub_div]
    have hSW_eq : (∑ j ∈ Finset.range (k n),
          ((mN n : ℝ) - (j : ℝ) - 2) * ((j : ℝ) + 2) * (stepLinComb ξ u (j + 2) ω - μu)) / s₀ n =
        ∑ j ∈ Finset.range (k n), c n j * W j ω := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, W, s₀]
      field_simp [hσu_pos.ne', hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 30)).ne']
    rw [hSW_eq]; ring
  have hv_le : ∀ j < k n,
      |((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)| ≤
        (mN n : ℝ) * Mv := fun j hj ↦ by
    have hj_lt : j + 2 < mN n := by dsimp only [k] at hj; lia
    have hj1 : 0 ≤ (mN n : ℝ) - (j : ℝ) - 2 := by
      have : (j : ℝ) + 2 ≤ (mN n : ℝ) := by exact_mod_cast hj_lt.le
      linarith
    have hj2 : (mN n : ℝ) - (j : ℝ) - 2 ≤ (mN n : ℝ) := by linarith
    have hv_step : |stepLinComb ξ v (j + 2) ω - μv| ≤ Mv := by
      rw [stepLinComb_eq_apply]
      have hle_sum : |v (ξ (j + 2) ω)| ≤ ∑ i : Fin 4, |v i| :=
        Finset.single_le_sum (f := fun i : Fin 4 ↦ |v i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ _)
      exact (abs_sub _ _).trans (by dsimp only [Mv]; linarith)
    rw [abs_mul, abs_of_nonneg hj1]
    exact mul_le_mul hj2 hv_step (abs_nonneg _) hm_pos.le
  have hsum_le : |∑ j ∈ Finset.range (k n),
        ((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)| ≤
      Mv * (mN n : ℝ) ^ 2 := by
    have hk_le : (k n : ℝ) ≤ (mN n : ℝ) := by exact_mod_cast Nat.sub_le (mN n) 2
    calc |∑ j ∈ Finset.range (k n),
            ((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)|
        ≤ ∑ j ∈ Finset.range (k n),
            |((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range (k n), (mN n : ℝ) * Mv :=
          Finset.sum_le_sum fun j hj ↦ hv_le j (Finset.mem_range.mp hj)
      _ = (k n : ℝ) * ((mN n : ℝ) * Mv) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (mN n : ℝ) * ((mN n : ℝ) * Mv) :=
          mul_le_mul_of_nonneg_right hk_le (mul_nonneg hm_pos.le (by positivity))
      _ = Mv * (mN n : ℝ) ^ 2 := by ring
  have hdist_le : dist (Y₀ n ω) (∑ j ∈ Finset.range (k n), c n j * W j ω) ≤
      (Mv * Real.sqrt 30 / σu) / Real.sqrt (mN n : ℝ) := by
    rw [Real.dist_eq, hdiff_eq, abs_div, abs_neg, abs_of_pos hs₀_pos]
    calc |∑ j ∈ Finset.range (k n),
            ((mN n : ℝ) - (j : ℝ) - 2) * (stepLinComb ξ v (j + 2) ω - μv)| / s₀ n
        ≤ (Mv * (mN n : ℝ) ^ 2) / s₀ n := div_le_div_of_nonneg_right hsum_le hs₀_pos.le
      _ = (Mv * Real.sqrt 30 / σu) / Real.sqrt (mN n : ℝ) := by
          dsimp only [s₀]
          field_simp [hσu_pos.ne', hm_pos.ne', (Real.sqrt_pos.mpr hm_pos).ne',
            (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 30)).ne']
  exact not_lt_of_ge hge (hdist_le.trans_lt hn)

/-- **Convergence in distribution of standardized random-chain observables**: for any sequence
`X : ℕ → Ω → ℝ` satisfying a second-order random-chain recurrence under `Hypothesis1`,
`Hypothesis2`, and non-constant leading step weight `u`, the standardized sequence
`(X (n + 1) - 𝔼[X (n + 1)]) / √(Var[X (n + 1)])` converges in distribution to the standard normal
law `ProbabilityTheory.gaussianReal 0 1`. -/
theorem tendstoInDistribution_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (h1 : Hypothesis1 P ξ p₁ p₂ p₃)
    (h2 : Hypothesis2 p₁ p₂ p₃) (hu : ∃ i j : Fin 4, u i ≠ u j)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω) :
    TendstoInDistribution
      (fun n ω ↦ (X (n + 1) ω - ∫ ω', X (n + 1) ω' ∂P) /
        Real.sqrt (variance (X (n + 1)) P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hstep := h1.hasStepDist
  obtain ⟨i₀, j₀, hij₀⟩ := hu
  let σSq := fourPointVar p₁ p₂ p₃ u
  have hσSq_pos : 0 < σSq := fourPointVar_pos_of_ne h2 hij₀
  let σu := Real.sqrt σSq
  have hσu_pos : 0 < σu := Real.sqrt_pos.mpr hσSq_pos
  have hSW := tendstoInDistribution_weightedStepSum h1 h2 ⟨i₀, j₀, hij₀⟩
  let mN : ℕ → ℕ := fun n ↦ n + 1
  let s₀ : ℕ → ℝ := fun n ↦ (σu / Real.sqrt 30) * (mN n : ℝ) ^ 2 * Real.sqrt (mN n : ℝ)
  let Y₀ : ℕ → Ω → ℝ := fun n ω ↦ (X (mN n) ω - ∫ ω', X (mN n) ω' ∂P) / s₀ n
  have hY₀_aem : ∀ n, AEMeasurable (Y₀ n) P := fun n ↦
    ((aemeasurable_of_chainRecurrence hstep hX1 hR1 hX_step hR_step
      (Nat.succ_le_succ (Nat.zero_le n))).sub_const _).div_const _
  have hY₀_SW : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ dist (Y₀ n ω)
        (∑ j ∈ Finset.range ((n + 1) - 2),
          (Real.sqrt 30 / (((n + 1 : ℕ) : ℝ) ^ 2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) *
            ((j : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) - (j : ℝ) - 2)) *
            ((stepLinComb ξ u (j + 2) ω - fourPointMean p₁ p₂ p₃ u) /
              Real.sqrt (fourPointVar p₁ p₂ p₃ u)))}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measure_dist_rescaledChain_ge hstep hσSq_pos hX1 hR1 hX_step hR_step hε
  have hY₀_dist : TendstoInDistribution Y₀ atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hSW hY₀_aem hY₀_SW
  let s : ℕ → Ω → ℝ := fun n _ ↦ Real.sqrt (variance (X (mN n)) P) / s₀ n
  have hs_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (variance (X (mN n)) P) / s₀ n) atTop (𝓝 1) := by
    have hvar_lim := (tendsto_add_atTop_iff_nat 1).mpr <|
      tendsto_varianceQuintic_div_pow_five hσSq_pos (fourPointVar p₁ p₂ p₃ v)
        (fourPointCov p₁ p₂ p₃ u v)
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt
        (varianceQuintic σSq (fourPointVar p₁ p₂ p₃ v) (fourPointCov p₁ p₂ p₃ u v) (mN n) /
          ((σSq / 30) * (mN n : ℝ) ^ 5))) atTop (𝓝 1) := by
      simpa only [Real.sqrt_one, Function.comp_def, mN] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hvar_lim
    refine hsqrt_lim.congr fun n ↦ ?_
    have hm1 : 1 ≤ mN n := Nat.succ_le_succ (Nat.zero_le n)
    have hm_pos : (0 : ℝ) < (mN n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have hs₀_pos : 0 < s₀ n := by dsimp only [s₀]; positivity
    have hs₀_sq : s₀ n ^ 2 = (σSq / 30) * (mN n : ℝ) ^ 5 := by
      dsimp only [s₀, σu]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hσSq_pos.le, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hm_pos.le]
      ring
    rw [← variance_of_chainRecurrence h1 hX1 hR1 hX_step hR_step hm1, ← hs₀_sq,
      Real.sqrt_div (variance_nonneg _ _), Real.sqrt_sq hs₀_pos.le]
  have hs_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ |s n ω - 1|}) atTop (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hs_lim.eventually (Metric.ball_mem_nhds 1 hε))] with n hn
    symm
    rw [Set.eq_empty_of_forall_notMem (s := {ω | ε ≤ |s n ω - 1|}) fun _ hge ↦ ?_,
      measureReal_empty]
    simp only [Set.mem_ofPred_eq, s] at hge
    change dist (Real.sqrt (variance (X (mN n)) P) / s₀ n) 1 < ε at hn
    rw [Real.dist_eq] at hn
    exact not_lt_of_ge hge hn
  have hZ_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩)
      (gaussianReal 0 1) := by
    have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [hv]; exact HasLaw.id
  have hdiv := tendstoInDistribution_div_gaussianReal_std zero_lt_one hY₀_dist hZ_law HasLaw.id
    (fun _ ↦ aemeasurable_const) hs_prob
  refine hdiv.congr (fun n ↦ .of_forall fun ω ↦ ?_) (.of_forall fun _ ↦ rfl)
  have hm_pos : (0 : ℝ) < (mN n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hs₀_pos : 0 < s₀ n := by dsimp only [s₀]; positivity
  dsimp only [Y₀, s, mN]
  exact div_div_div_cancel_right₀ hs₀_pos.ne' _ _

/-- Variant of `tendstoInDistribution_of_chainRecurrence` indexed directly by `n : ℕ` when `X 0`
is `P`-almost everywhere measurable. -/
theorem tendstoInDistribution_of_chainRecurrence_of_aemeasurable_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4}
    {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ} {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ}
    (h1 : Hypothesis1 P ξ p₁ p₂ p₃) (h2 : Hypothesis2 p₁ p₂ p₃)
    (hu : ∃ i j : Fin 4, u i ≠ u j) (hX0 : AEMeasurable (X 0) P)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω) :
    TendstoInDistribution
      (fun n ω ↦ (X n ω - ∫ ω', X n ω' ∂P) / Real.sqrt (variance (X n) P))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hsucc := tendstoInDistribution_of_chainRecurrence h1 h2 hu hX1 hR1 hX_step hR_step
  refine ⟨fun n ↦ ?_, hsucc.aemeasurable_limit,
    (tendsto_add_atTop_iff_nat 1).mp hsucc.tendsto⟩
  rcases n with _ | m
  · exact (hX0.sub_const _).div_const _
  · exact hsucc.forall_aemeasurable m

/-- **Asymptotic normality in Kolmogorov–Smirnov supremum norm**: for any sequence `X : ℕ → Ω → ℝ`
satisfying a second-order random-chain recurrence under `Hypothesis1`, `Hypothesis2`, and
non-constant leading step weight `u`, the supremum over `a ∈ ℝ` of the absolute cumulative
distribution error against the standard normal integral converges to `0` as `n → ∞`. -/
theorem asymptoticNormality_of_chainRecurrence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → Fin 4} {p₁ p₂ p₃ : ℝ} {u v : Fin 4 → ℝ}
    {X R : ℕ → Ω → ℝ} {x₁ r₁ α β : ℝ} (h1 : Hypothesis1 P ξ p₁ p₂ p₃)
    (h2 : Hypothesis2 p₁ p₂ p₃) (hu : ∃ i j : Fin 4, u i ≠ u j)
    (hX1 : ∀ ω, X 1 ω = x₁) (hR1 : ∀ ω, R 1 ω = r₁)
    (hX_step : ∀ n, 1 ≤ n → ∀ ω, X (n + 1) ω = X n ω + R n ω + α * (n : ℝ) + β)
    (hR_step : ∀ n, 2 ≤ n → ∀ ω,
      R n ω = R (n - 1) ω + (n : ℝ) * stepLinComb ξ u n ω - stepLinComb ξ v n ω) :
    Tendsto
      (fun n : ℕ ↦ sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (X n ω - ∫ ω', X n ω' ∂P) / Real.sqrt (variance (X n) P) ≤ a} -
          ∫ t in Set.Iic a, (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-t ^ 2 / 2)|))
      atTop (𝓝 0) := by
  have hsucc := tendstoInDistribution_of_chainRecurrence h1 h2 hu hX1 hR1 hX_step hR_step
  have hpolya := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (v := 1) one_ne_zero hsucc.forall_aemeasurable HasLaw.id).mp hsucc
  simp_rw [← stdNormalCdfIntegral_eq_cdf_gaussianReal, stdNormalCdfIntegral_def] at hpolya
  exact (tendsto_add_atTop_iff_nat 1).mp hpolya

end Papers.arxiv_2203_12923

end
