module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eduarda T. C. Chagas, Alejandro C. Frery, Juliana Gambini, Magdalena M. Lucini, Heitor S. Ramos,
and Andrea A. Rey, "Statistical Properties of the Entropy from Ordinal Patterns",
arXiv:2209.07650 (v1), https://arxiv.org/abs/2209.07650v1. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2209_07650.AsymptoticEntropy
public import Papers.arxiv_2209_07650.EntropyApproximations
public import Papers.arxiv_2209_07650.ShannonEntropy
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Corrected Normal Model, Benchmark Distributions, and Hypothesis Test Statistics
(`arXiv:2209.07650`, Sections 3.4, 4, and 5)

This module formalizes the bias-corrected Normal approximation at the end of Section 3.4, the
accuracy metrics and four benchmark probability distributions of Section 4, and the two-sample
hypothesis test statistics and Gaussian `p`-value formulas of Section 5 of Chagas, Frery, Gambini,
Lucini, Ramos, and Rey (*"Statistical Properties of the Entropy from Ordinal Patterns"*,
`arXiv:2209.07650v1`):

1. **Corrected asymptotic Normal model (`Sec:Asymptotic`, `Eq:ProposedMeanH`,
   `Eq:ProposedVarianceH`, lines 558–589)**: defines `correctedEntropyMean` (`μ_{n,p}`),
   `correctedEntropyVar` (`σ²_{n,p}`), and `correctedEntropyVarNNReal`, proving
   `√n (μ_{n,p} - H(p)) → 0` and weak convergence `√n (H(p̂ₙ) - μ_{n,p}) → N(0, σ²_p)`.
2. **Error metrics and benchmark distributions (`Sec:Numerical`, lines 404–442)**: defines
   `relativeError` (`RE`) and `logRelativeError` (`LRE`) along with the four benchmark simplices on
   `Fin k`: equiprobable `equiprobableSimplex` (`P_e`), perturbed two-point `perturbedTwoSimplex`
   (`P_2`), repaired half-perturbed `halfPerturbedSimplex` (`P_H`), and linear `linearSimplex`
   (`P_L`), proving vanishing asymptotic variance on `P_e` and strict positivity on `P_2`, `P_H`,
   and `P_L`.
3. **Two-sample entropy hypothesis test statistics and `p`-values (`Sec:Hypothesis`,
   `Eq:TestStatisticW`, `Eq:Epsilon`, lines 591–650)**: defines the empirical entropy difference `W`
   (`ordinalPatternEntropyDiff`), corrected mean difference `μ_W`, pooled variance `σ²_W`, plug-in
   standard error `σ̂_W`, Studentized test statistic `ϵ` (`twoSampleEntropyStatistic`,
   `twoSampleTestStatistic`), exact Gaussian interval probability, and unilateral and repaired
   bilateral `p`-values.

## Main declarations

- `Papers.arxiv_2209_07650.correctedEntropyMean`,
  `Papers.arxiv_2209_07650.correctedEntropyVar`,
  `Papers.arxiv_2209_07650.tendstoInDistribution_shannonEntropy_sub_correctedMean`:
  third-order bias-corrected Normal model and asymptotic normality.
- `Papers.arxiv_2209_07650.relativeError`,
  `Papers.arxiv_2209_07650.logRelativeError`,
  `Papers.arxiv_2209_07650.equiprobableSimplex`,
  `Papers.arxiv_2209_07650.perturbedTwoSimplex`,
  `Papers.arxiv_2209_07650.halfPerturbedSimplex`,
  `Papers.arxiv_2209_07650.linearSimplex`: Section 4 error metrics and benchmark laws.
- `Papers.arxiv_2209_07650.ordinalPatternEntropyDiff`,
  `Papers.arxiv_2209_07650.twoSampleEntropyStatistic`,
  `Papers.arxiv_2209_07650.twoSampleTestStatistic`,
  `Papers.arxiv_2209_07650.twoSampleGaussianIntervalProb`,
  `Papers.arxiv_2209_07650.twoSampleLowerPValue`,
  `Papers.arxiv_2209_07650.twoSampleUpperPValue`,
  `Papers.arxiv_2209_07650.twoSampleBilateralPValue`: two-sample test statistics and
  `p`-values.

## Source correspondence

- `main.tex`:
  - Corrected Normal model `\label{Eq:ProposedMeanH}`, `\label{Eq:ProposedVarianceH}`
    (lines 558–589): `correctedEntropyMean`, `correctedEntropyVar`,
    `tendsto_sqrt_mul_correctedEntropyMean_sub`,
    `tendstoInDistribution_shannonEntropy_sub_correctedMean`.
  - Section 4 error metrics & benchmark distributions (lines 404–442): `relativeError`,
    `logRelativeError`, `equiprobableSimplex`, `perturbedTwoSimplex`, `halfPerturbedSimplex`,
    `linearSimplex`.
  - Section 5 hypothesis test statistics & `p`-values `\label{Sec:Hypothesis}`,
    `\label{Eq:Epsilon}` (lines 591–650):
    `ordinalPatternEntropyDiff`, `twoSampleCorrectedMean`, `twoSampleEntropyVar`,
    `twoSampleStdError`, `twoSampleEntropyStatistic`, `twoSampleTestStatistic`,
    `twoSampleGaussianIntervalProb`, `twoSampleLowerPValue`, `twoSampleUpperPValue`,
    `twoSampleBilateralPValue`.

## Formalization Notes

- In Section 4 (`main.tex:424`), the definition of `\mathscr{P}_{\textrm{H}}` repeats the
  midpoint index `\ell = k/2` in both halves (`\ell = 1, \dots, k/2` and `\ell = k/2, \dots, k`);
  `halfPerturbedSimplex` uses the disjoint partition `l.1 < m` vs `m ≤ l.1` on `Fin (2 * m)`
  (corresponding to `1 ≤ \ell ≤ k/2` vs `k/2 + 1 ≤ \ell ≤ k`).
- In Section 5 (`main.tex:628–630`), the interval probability `\Pr(|W| ≤ \eta)` is printed as
  `2 \Phi((\eta - \mu_W)/\sigma_W) - 1`, which holds only when `\mu_W = 0`;
  `twoSampleGaussianIntervalProb_eq_cdf` proves the general identity
  `\Phi((\eta - \mu_W)/\sigma_W) + \Phi((\eta + \mu_W)/\sigma_W) - 1` and
  `twoSampleGaussianIntervalProb_zero_mean` records the `\mu_W = 0` specialization.
- In Section 5 (`main.tex:633`), the bilateral `p`-value is printed as `2(1 - \Phi(\epsilon))`
  without absolute value on `\epsilon` (exceeding `1` when `\epsilon < 0`);
  `twoSampleBilateralPValue` uses `2(1 - \Phi(|\epsilon|))`.
- In Section 5 (`main.tex:640–641`), the unilateral Normal distributions write the plug-in
  estimate `\widehat{\bm p}` inside the mean parameter `\mu_{n,\widehat{\bm p}}`; the asymptotic
  theorems use the true population parameters `px` and `py`.
-/

@[expose] public section

noncomputable section

open Convexity Filter InformationTheory MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_07650

/-! ### 1. Corrected Asymptotic Normal Model (`Eq:ProposedMeanH`, `Eq:ProposedVarianceH`) -/

section CorrectedModel

variable {ι : Type*}

/-- **Bias-corrected asymptotic mean** (`Eq:ProposedMeanH`, `main.tex:564–569`):
`μ_{n,p} = H(p) - (k - 1) / (2 n) + (1 - ∑_l p_l⁻¹) / (12 n^2) + ∑_l (p_l⁻¹ - p_l⁻²) / (12 n^3)`. -/
def correctedEntropyMean [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) +
    (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2) +
    (∑ l : ι, ((p.weights l : ℝ)⁻¹ - (p.weights l : ℝ)⁻¹ ^ 2)) / (12 * (n : ℝ) ^ 3)

/-- Definitional unfolding of `correctedEntropyMean`. -/
@[grind =]
lemma correctedEntropyMean_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    correctedEntropyMean n p =
      simplexShannonEntropy p - ((Fintype.card ι : ℝ) - 1) / (2 * (n : ℝ)) +
        (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / (12 * (n : ℝ) ^ 2) +
        (∑ l : ι, ((p.weights l : ℝ)⁻¹ - (p.weights l : ℝ)⁻¹ ^ 2)) / (12 * (n : ℝ) ^ 3) :=
  rfl

/-- `correctedEntropyMean` equals `hutchesonThirdOrderMean`. -/
@[simp]
theorem correctedEntropyMean_eq_hutchesonThirdOrderMean [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    correctedEntropyMean n p = hutchesonThirdOrderMean n p := by
  rw [correctedEntropyMean_def, hutchesonThirdOrderMean_def]

/-- **Proposed asymptotic variance formula** (`Eq:ProposedVarianceH`, `main.tex:571–575`):
`σ²_{n,p} = (1/n) ∑_l p_l (1 - p_l) (ln p_l + 1)²`
`  - (2/n) ∑_{j < l} p_j p_l (ln p_j + 1)(ln p_l + 1)`.
-/
def correctedEntropyVar [Fintype ι] [LinearOrder ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ l : ι, (p.weights l : ℝ) * (1 - (p.weights l : ℝ)) *
      (Real.log (p.weights l : ℝ) + 1) ^ 2 -
    (2 / (n : ℝ)) * ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
      (p.weights j : ℝ) * (p.weights l : ℝ) *
        (Real.log (p.weights j : ℝ) + 1) * (Real.log (p.weights l : ℝ) + 1)

/-- Definitional unfolding of `correctedEntropyVar`. -/
@[grind =]
lemma correctedEntropyVar_def [Fintype ι] [LinearOrder ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    correctedEntropyVar n p =
      (n : ℝ)⁻¹ * ∑ l : ι, (p.weights l : ℝ) * (1 - (p.weights l : ℝ)) *
          (Real.log (p.weights l : ℝ) + 1) ^ 2 -
        (2 / (n : ℝ)) * ∑ j : ι, ∑ l ∈ Finset.univ.filter (fun l ↦ j < l),
          (p.weights j : ℝ) * (p.weights l : ℝ) *
            (Real.log (p.weights j : ℝ) + 1) * (Real.log (p.weights l : ℝ) + 1) :=
  rfl

/-- `correctedEntropyVar n p` coincides with `asymptoticEntropyVar n p`. -/
@[simp]
theorem correctedEntropyVar_eq_asymptoticEntropyVar [Fintype ι] [LinearOrder ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    correctedEntropyVar n p = asymptoticEntropyVar n p := by
  rw [correctedEntropyVar_def, asymptoticEntropyVar_eq_sum n p]

/-- `correctedEntropyVar n p` is nonnegative. -/
theorem correctedEntropyVar_nonneg [Fintype ι] [LinearOrder ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    0 ≤ correctedEntropyVar n p := by
  rw [correctedEntropyVar_eq_asymptoticEntropyVar]
  exact asymptoticEntropyVar_nonneg n p

/-- Nonnegative real wrapper for the sample-size asymptotic variance `σ²_{n,p}`. -/
def correctedEntropyVarNNReal [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) : ℝ≥0 :=
  NNReal.mk (asymptoticEntropyVar n p) (asymptoticEntropyVar_nonneg n p)

/-- Definitional unfolding of `correctedEntropyVarNNReal`. -/
lemma correctedEntropyVarNNReal_def [Fintype ι] (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    correctedEntropyVarNNReal n p =
      NNReal.mk (asymptoticEntropyVar n p) (asymptoticEntropyVar_nonneg n p) :=
  rfl

/-- Real coercion of `correctedEntropyVarNNReal`. -/
@[simp, grind =]
theorem coe_correctedEntropyVarNNReal [Fintype ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (correctedEntropyVarNNReal n p : ℝ) = asymptoticEntropyVar n p :=
  rfl

/-- Real coercion of `correctedEntropyVarNNReal` equals `correctedEntropyVar`. -/
theorem coe_correctedEntropyVarNNReal_eq [Fintype ι] [LinearOrder ι]
    (n : ℕ) (p : Convexity.StdSimplex ℝ≥0 ι) :
    (correctedEntropyVarNNReal n p : ℝ) = correctedEntropyVar n p :=
  (correctedEntropyVar_eq_asymptoticEntropyVar n p).symm

/-- The `O(n⁻¹)` third-order bias correction satisfies `√n (μ_{n,p} - H(p)) → 0` as `n → ∞`. -/
theorem tendsto_sqrt_mul_correctedEntropyMean_sub [Fintype ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) :
    Tendsto (fun n : ℕ ↦ √(n : ℝ) * (correctedEntropyMean n p - simplexShannonEntropy p))
      atTop (𝓝 0) := by
  let c₁ : ℝ := -(((Fintype.card ι : ℝ) - 1) / 2)
  let c₂ : ℝ := (1 - ∑ l : ι, (p.weights l : ℝ)⁻¹) / 12
  let c₃ : ℝ := (∑ l : ι, ((p.weights l : ℝ)⁻¹ - (p.weights l : ℝ)⁻¹ ^ 2)) / 12
  have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hnat
  have h1 : Tendsto (fun n : ℕ ↦ c₁ * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrt).const_mul c₁
  have h2 : Tendsto (fun n : ℕ ↦ c₂ * ((n : ℝ) * √(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (hnat.atTop_mul_atTop₀ hsqrt)).const_mul c₂
  have h3 : Tendsto (fun n : ℕ ↦ c₃ * ((n : ℝ) ^ 2 * √(n : ℝ))⁻¹) atTop (𝓝 0) := by
    have hpow2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hnat
    simpa using (tendsto_inv_atTop_zero.comp (hpow2.atTop_mul_atTop₀ hsqrt)).const_mul c₃
  have hsum : Tendsto (fun n : ℕ ↦
      c₁ * (√(n : ℝ))⁻¹ + c₂ * ((n : ℝ) * √(n : ℝ))⁻¹ +
        c₃ * ((n : ℝ) ^ 2 * √(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  rw [correctedEntropyMean_def]
  dsimp only [c₁, c₂, c₃]
  field_simp [hn_pos.ne', hsqrt_pos.ne']
  rw [hsq]
  ring

/-- **Asymptotic normality with third-order bias-corrected mean** (`Sec:Asymptotic` /
`Sec:Hypothesis`, lines 564–605): `√n (H(p̂ₙ) - μ_{n,p}) → N(0, σ²_p)` in distribution
as `n → ∞`. -/
theorem tendstoInDistribution_shannonEntropy_sub_correctedMean [Fintype ι] [DecidableEq ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : Convexity.StdSimplex ℝ≥0 ι)
    {X : ℕ → Ω → ι} (hindep : iIndepFun X P)
    (hX : ∀ m, HasLaw (X m) (categoricalMeasure p) P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) *
        (InformationTheory.finiteShannonEntropy
            (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
          correctedEntropyMean n p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (asymptoticEntropyRateVarNNReal p)) := by
  have hclt := tendstoInDistribution_shannonEntropy_clt p hindep hX
  let X₀ : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
      InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ)))
  let Y₀ : ℕ → Ω → ℝ := fun n ω ↦ √(n : ℝ) *
    (InformationTheory.finiteShannonEntropy
        (multinomialFreq n (fun l ↦ ((Finset.range n).filter fun m ↦ X m ω = l).card)) -
      correctedEntropyMean n p)
  have hH : InformationTheory.finiteShannonEntropy (fun l ↦ (p.weights l : ℝ)) =
      simplexShannonEntropy p := by
    rw [InformationTheory.finiteShannonEntropy_def, simplexShannonEntropy_def]
  have hY_aem : ∀ n, AEMeasurable (Y₀ n) P := by
    intro n
    have hrew : Y₀ n = fun ω ↦
        X₀ n ω - √(n : ℝ) * (correctedEntropyMean n p - simplexShannonEntropy p) := by
      ext ω
      dsimp only [Y₀, X₀]
      rw [hH]
      ring
    rw [hrew]
    exact (hclt.forall_aemeasurable n).sub aemeasurable_const
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hclt hY_aem fun ε hε ↦ ?_
  have hlim := tendsto_sqrt_mul_correctedEntropyMean_sub p
  have hev : ∀ᶠ n : ℕ in atTop,
      |√(n : ℝ) * (correctedEntropyMean n p - simplexShannonEntropy p)| < ε := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hlim ε hε
  refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
  dsimp only
  have hempty : {ω : Ω | ε ≤ dist (Y₀ n ω) (X₀ n ω)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hdist : dist (Y₀ n ω) (X₀ n ω) =
        |√(n : ℝ) * (correctedEntropyMean n p - simplexShannonEntropy p)| := by
      dsimp only [Y₀, X₀]
      rw [Real.dist_eq, hH, ← abs_neg]
      congr 1
      ring
    rwa [hdist]
  rw [hempty, measureReal_empty]

end CorrectedModel

/-! ### 2. Error Metrics and Benchmark Distributions (Section 4) -/

section BenchmarkDistributions

/-- **Relative error** (`RE`, `main.tex:431–437`) comparing an approximation `x` with a certified
value `c`: `|x - c| / |c|` if `c ≠ 0`, and `|x|` otherwise. -/
def relativeError (x c : ℝ) : ℝ :=
  if c ≠ 0 then |x - c| / |c| else |x|

/-- Definitional unfolding of `relativeError`. -/
@[grind =]
lemma relativeError_def (x c : ℝ) :
    relativeError x c = if c ≠ 0 then |x - c| / |c| else |x| := rfl

/-- When `c ≠ 0`, `relativeError x c = |x - c| / |c|`. -/
lemma relativeError_of_ne_zero {x c : ℝ} (hc : c ≠ 0) :
    relativeError x c = |x - c| / |c| :=
  ite_eq_left hc

/-- When `c = 0`, `relativeError x 0 = |x|`. -/
@[simp]
lemma relativeError_zero (x : ℝ) : relativeError x 0 = |x| := by
  simp [relativeError_def]

/-- Nonnegativity of `relativeError`. -/
@[simp]
theorem relativeError_nonneg (x c : ℝ) : 0 ≤ relativeError x c := by
  rw [relativeError_def]
  split_ifs <;> positivity

/-- `relativeError x c = 0` if and only if `x = c`. -/
@[simp]
theorem relativeError_eq_zero_iff (x c : ℝ) : relativeError x c = 0 ↔ x = c := by
  rw [relativeError_def]
  split_ifs with hc
  · rw [div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero, or_iff_left hc]
  · rw [abs_eq_zero, not_ne_iff.mp hc]

/-- `relativeError c c = 0`. -/
@[simp]
theorem relativeError_self (c : ℝ) : relativeError c c = 0 :=
  (relativeError_eq_zero_iff c c).mpr rfl

/-- **Decimal log-relative error** (`LRE`, `main.tex:406–411`):
`-log₁₀ (|x - c| / |c|)` if `c ≠ 0`, and `-log₁₀ |x|` otherwise. -/
def logRelativeError (x c : ℝ) : ℝ :=
  -Real.logb 10 (relativeError x c)

/-- Definitional unfolding of `logRelativeError`. -/
@[grind =]
lemma logRelativeError_def (x c : ℝ) :
    logRelativeError x c = -Real.logb 10 (relativeError x c) := rfl

/-- When `c ≠ 0`, `logRelativeError x c = -Real.logb 10 (|x - c| / |c|)`. -/
lemma logRelativeError_of_ne_zero {x c : ℝ} (hc : c ≠ 0) :
    logRelativeError x c = -Real.logb 10 (|x - c| / |c|) := by
  rw [logRelativeError_def, relativeError_of_ne_zero hc]

/-- When `c = 0`, `logRelativeError x 0 = -Real.logb 10 |x|`. -/
@[simp]
lemma logRelativeError_zero (x : ℝ) :
    logRelativeError x 0 = -Real.logb 10 |x| := by
  rw [logRelativeError_def, relativeError_zero]

/-- Whenever `0 < relativeError x c ≤ 1`, `0 ≤ logRelativeError x c`. -/
theorem logRelativeError_nonneg_of_relativeError_le_one {x c : ℝ}
    (hpos : 0 < relativeError x c) (hle : relativeError x c ≤ 1) :
    0 ≤ logRelativeError x c := by
  rw [logRelativeError_def, Real.logb, ← neg_div, div_nonneg_iff]
  left
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle),
    (Real.log_pos (by norm_num : (1 : ℝ) < 10)).le⟩

/-- **Equiprobable benchmark simplex `P_e`** (`main.tex:422`):
`p_l = 1 / k` on `Fin k` (`0 < k`). -/
def equiprobableSimplex {k : ℕ} (hk : 0 < k) : Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ NNReal.mk (k : ℝ)⁻¹ (by positivity)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hk_ne]

/-- Coordinate evaluation of `equiprobableSimplex`. -/
@[simp]
theorem equiprobableSimplex_apply {k : ℕ} (hk : 0 < k) (l : Fin k) :
    ((equiprobableSimplex hk).weights l : ℝ) = (k : ℝ)⁻¹ := by
  dsimp only [equiprobableSimplex]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rfl

/-- Shannon entropy of `equiprobableSimplex` on `Fin k` is `ln k`. -/
@[simp]
theorem simplexShannonEntropy_equiprobableSimplex {k : ℕ} (hk : 0 < k) :
    simplexShannonEntropy (equiprobableSimplex hk) = Real.log k := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [(simplexShannonEntropy_eq_log_card_iff (equiprobableSimplex hk)).mpr
    (fun _ ↦ by simp [Fintype.card_fin]), Fintype.card_fin]

/-- Asymptotic entropy variance of `equiprobableSimplex` vanishes identically. -/
@[simp]
theorem asymptoticEntropyRateVar_equiprobableSimplex {k : ℕ} (hk : 0 < k) :
    asymptoticEntropyRateVar (equiprobableSimplex hk) = 0 :=
  asymptoticEntropyRateVar_uniform_eq_zero fun _ ↦ by simp [Fintype.card_fin]

/-- **Perturbed equiprobable benchmark simplex `P_2`** (`main.tex:423`, `2 ≤ k`, `0 ≤ ε ≤ 1/k`):
`p_l = 1/k` for `0 ≤ l < k - 2`, `p_{k-2} = 1/k + ε`, and `p_{k-1} = 1/k - ε`. -/
def perturbedTwoSimplex {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ (k : ℝ)⁻¹) :
    Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun l : Fin k ↦
    NNReal.mk ((k : ℝ)⁻¹ + (if l.1 = k - 2 then ε else 0) - (if l.1 = k - 1 then ε else 0))
      (by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hk_inv : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.mpr hk_pos.le
        split_ifs with h1 h2
        · omega
        · linarith
        · linarith
        · simp)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    simp only [NNReal.coe_mk]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum0 : (∑ _ : Fin k, (k : ℝ)⁻¹) = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hk_ne]
    let i₁ : Fin k := ⟨k - 2, by omega⟩
    let i₂ : Fin k := ⟨k - 1, by omega⟩
    have hsum1 : (∑ l : Fin k, if l.1 = k - 2 then ε else 0) = ε := by
      have heq : (∑ l : Fin k, if l.1 = k - 2 then ε else 0) =
          ∑ l : Fin k, if l = i₁ then ε else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hiff : l.1 = k - 2 ↔ l = i₁ := by
          constructor
          · intro h; ext; exact h
          · intro h; rw [h]
        simp [hiff]
      rw [heq, Finset.sum_ite_eq' Finset.univ i₁ (fun _ ↦ ε), ite_eq_left (Finset.mem_univ i₁)]
    have hsum2 : (∑ l : Fin k, if l.1 = k - 1 then ε else 0) = ε := by
      have heq : (∑ l : Fin k, if l.1 = k - 1 then ε else 0) =
          ∑ l : Fin k, if l = i₂ then ε else 0 := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hiff : l.1 = k - 1 ↔ l = i₂ := by
          constructor
          · intro h; ext; exact h
          · intro h; rw [h]
        simp [hiff]
      rw [heq, Finset.sum_ite_eq' Finset.univ i₂ (fun _ ↦ ε), ite_eq_left (Finset.mem_univ i₂)]
    rw [hsum0, hsum1, hsum2, add_sub_cancel_right]

/-- Coordinate evaluation of `perturbedTwoSimplex`. -/
theorem perturbedTwoSimplex_apply {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ (k : ℝ)⁻¹) (l : Fin k) :
    ((perturbedTwoSimplex hk hε_nonneg hε_le).weights l : ℝ) =
      (k : ℝ)⁻¹ + (if l.1 = k - 2 then ε else 0) - (if l.1 = k - 1 then ε else 0) := by
  dsimp only [perturbedTwoSimplex]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rfl

/-- For `0 < ε < 1 / k`, `perturbedTwoSimplex` has strictly positive asymptotic entropy variance. -/
theorem asymptoticEntropyRateVar_pos_perturbedTwoSimplex {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < (k : ℝ)⁻¹) :
    0 < asymptoticEntropyRateVar (perturbedTwoSimplex hk hε_pos.le hε_lt.le) := by
  let i₁ : Fin k := ⟨k - 2, by omega⟩
  let i₂ : Fin k := ⟨k - 1, by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hne12 : k - 2 ≠ k - 1 := by omega
  have hne21 : k - 1 ≠ k - 2 := by omega
  have hw1 : ((perturbedTwoSimplex hk hε_pos.le hε_lt.le).weights i₁ : ℝ) = (k : ℝ)⁻¹ + ε := by
    simp [perturbedTwoSimplex_apply, i₁, hne12]
  have hw2 : ((perturbedTwoSimplex hk hε_pos.le hε_lt.le).weights i₂ : ℝ) = (k : ℝ)⁻¹ - ε := by
    simp [perturbedTwoSimplex_apply, i₂, hne21]
  refine asymptoticEntropyRateVar_pos_of_pos_of_ne (l := i₁) (j := i₂) ?_ ?_ ?_
  · rw [hw1]; positivity
  · rw [hw2]; linarith
  · rw [hw1, hw2]; linarith

/-- **Repaired half-perturbed benchmark simplex `P_H`** (`main.tex:424`, even `k = 2 * m`, `0 < m`):
assigns `1/(2m) - ε` to the lower half (`0 ≤ l < m`, i.e. `1 ≤ l ≤ k/2`) and `1/(2m) + ε` to the
disjoint upper half (`m ≤ l < 2m`, i.e. `k/2 + 1 ≤ l ≤ k`). -/
def halfPerturbedSimplex {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ ((2 * m : ℕ) : ℝ)⁻¹) :
    Convexity.StdSimplex ℝ≥0 (Fin (2 * m)) where
  weights := Finsupp.equivFunOnFinite.symm fun l : Fin (2 * m) ↦
    NNReal.mk (((2 * m : ℕ) : ℝ)⁻¹ + if l.1 < m then -ε else ε) (by
      split_ifs
      · linarith
      · positivity)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    simp only [NNReal.coe_mk]
    rw [Finset.sum_add_distrib]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsum0 : (∑ _ : Fin (2 * m), (2 * (m : ℝ))⁻¹) = 1 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      push_cast
      field_simp [hm_ne]
    let S₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun l : Fin (2 * m) ↦ l.1 < m
    let S₂ : Finset (Fin (2 * m)) := Finset.univ.filter fun l : Fin (2 * m) ↦ ¬ (l.1 < m)
    have hS₁_card : S₁.card = m := by
      refine Finset.card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin (2 * m)))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h)) ?_ |>.symm.trans (Fintype.card_fin m)
      intro l hl
      rw [Finset.mem_filter] at hl
      exact ⟨⟨l.1, hl.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hS₂_card : S₂.card = m := by
      have hpart := Finset.card_filter_add_card_filter_not
        (fun l : Fin (2 * m) ↦ l.1 < m) (s := Finset.univ)
      change S₁.card + S₂.card = (Finset.univ : Finset (Fin (2 * m))).card at hpart
      rw [hS₁_card, Finset.card_fin] at hpart
      omega
    have hsum1 : (∑ l : Fin (2 * m), if l.1 < m then -ε else ε) = 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * m)))
        (fun l : Fin (2 * m) ↦ l.1 < m)]
      have ha : (∑ l ∈ S₁, if l.1 < m then -ε else ε) = ∑ _ ∈ S₁, -ε :=
        Finset.sum_congr rfl fun l hl ↦ ite_eq_left (Finset.mem_filter.mp hl).2
      have hb : (∑ l ∈ S₂, if l.1 < m then -ε else ε) = ∑ _ ∈ S₂, ε :=
        Finset.sum_congr rfl fun l hl ↦ ite_eq_right (Finset.mem_filter.mp hl).2
      change (∑ l ∈ S₁, if l.1 < m then -ε else ε) +
          (∑ l ∈ S₂, if l.1 < m then -ε else ε) = 0
      rw [ha, hb, Finset.sum_const, Finset.sum_const, hS₁_card, hS₂_card, nsmul_eq_mul,
        nsmul_eq_mul]
      ring
    rw [hsum0, hsum1, add_zero]

/-- Coordinate evaluation of `halfPerturbedSimplex`. -/
theorem halfPerturbedSimplex_apply {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε) (hε_le : ε ≤ ((2 * m : ℕ) : ℝ)⁻¹) (l : Fin (2 * m)) :
    ((halfPerturbedSimplex hm hε_nonneg hε_le).weights l : ℝ) =
      ((2 * m : ℕ) : ℝ)⁻¹ + if l.1 < m then -ε else ε := by
  dsimp only [halfPerturbedSimplex]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rfl

/-- For `0 < ε < 1 / (2m)`, `halfPerturbedSimplex` has strictly positive asymptotic entropy
variance. -/
theorem asymptoticEntropyRateVar_pos_halfPerturbedSimplex {m : ℕ} (hm : 0 < m) {ε : ℝ}
    (hε_pos : 0 < ε) (hε_lt : ε < ((2 * m : ℕ) : ℝ)⁻¹) :
    0 < asymptoticEntropyRateVar (halfPerturbedSimplex hm hε_pos.le hε_lt.le) := by
  let i₁ : Fin (2 * m) := ⟨0, by omega⟩
  let i₂ : Fin (2 * m) := ⟨m, by omega⟩
  have hlt1 : i₁.1 < m := hm
  have hnot2 : ¬ (i₂.1 < m) := Nat.lt_irrefl m
  have hw1 : ((halfPerturbedSimplex hm hε_pos.le hε_lt.le).weights i₁ : ℝ) =
      ((2 * m : ℕ) : ℝ)⁻¹ - ε := by
    simp [halfPerturbedSimplex_apply, hlt1, sub_eq_add_neg]
  have hw2 : ((halfPerturbedSimplex hm hε_pos.le hε_lt.le).weights i₂ : ℝ) =
      ((2 * m : ℕ) : ℝ)⁻¹ + ε := by
    simp [halfPerturbedSimplex_apply, hnot2]
  refine asymptoticEntropyRateVar_pos_of_pos_of_ne (l := i₁) (j := i₂) ?_ ?_ ?_
  · rw [hw1]; linarith
  · rw [hw2]; positivity
  · rw [hw1, hw2]; linarith

private lemma two_mul_sum_range_add_one (k : ℕ) :
    2 * ∑ i ∈ Finset.range k, (i + 1) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- **Linear benchmark simplex `P_L`** (`main.tex:425`, `0 < k`):
`p_l = (l + 1) / (k (k + 1) / 2)` for `l : Fin k`. -/
def linearSimplex {k : ℕ} (hk : 0 < k) : Convexity.StdSimplex ℝ≥0 (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm fun l : Fin k ↦
    NNReal.mk (((l.1 + 1 : ℕ) : ℝ) / ((k * (k + 1) / 2 : ℕ) : ℝ)) (by positivity)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    simp only [NNReal.coe_mk]
    rw [← Finset.sum_div]
    have htri : (∑ l : Fin k, (l.1 + 1 : ℕ)) = k * (k + 1) / 2 := by
      have h1 : (∑ l : Fin k, (l.1 + 1 : ℕ)) = ∑ i ∈ Finset.range k, (i + 1) := by
        refine Finset.sum_bij' (fun l _ ↦ l.1) (fun i hi ↦ ⟨i, Finset.mem_range.mp hi⟩)
          (fun l _ ↦ Finset.mem_range.mpr l.2) (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have h2 := two_mul_sum_range_add_one k
      rw [h1, ← h2, Nat.mul_comm 2 _, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have htriR : (∑ l : Fin k, ((l.1 : ℝ) + 1)) = ((k * (k + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast htri
    have hden_pos : (0 : ℝ) < ((k * (k + 1) / 2 : ℕ) : ℝ) := by
      have h2 : 1 ≤ k * (k + 1) / 2 := Nat.div_pos (by nlinarith) (by decide)
      exact Nat.cast_pos.mpr (by omega)
    rw [htriR, div_self hden_pos.ne']

/-- Coordinate evaluation of `linearSimplex`. -/
@[simp]
theorem linearSimplex_apply {k : ℕ} (hk : 0 < k) (l : Fin k) :
    ((linearSimplex hk).weights l : ℝ) =
      ((l.1 + 1 : ℕ) : ℝ) / ((k * (k + 1) / 2 : ℕ) : ℝ) := by
  dsimp only [linearSimplex]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rfl

/-- For `2 ≤ k`, `linearSimplex` has strictly positive asymptotic entropy variance. -/
theorem asymptoticEntropyRateVar_pos_linearSimplex {k : ℕ} (hk : 2 ≤ k) :
    0 < asymptoticEntropyRateVar (linearSimplex (by omega : 0 < k)) := by
  have hk0 : 0 < k := by omega
  let i₀ : Fin k := ⟨0, hk0⟩
  let i₁ : Fin k := ⟨1, hk⟩
  have hden_pos : (0 : ℝ) < ((k * (k + 1) / 2 : ℕ) : ℝ) := by
    have h2 : 1 ≤ k * (k + 1) / 2 := Nat.div_pos (by nlinarith) (by decide)
    exact Nat.cast_pos.mpr (by omega)
  have hw0 : ((linearSimplex hk0).weights i₀ : ℝ) = 1 / ((k * (k + 1) / 2 : ℕ) : ℝ) := by
    simp [i₀]
  have hw1 : ((linearSimplex hk0).weights i₁ : ℝ) = 2 / ((k * (k + 1) / 2 : ℕ) : ℝ) := by
    simp [i₁]
  refine asymptoticEntropyRateVar_pos_of_pos_of_ne (l := i₀) (j := i₁) ?_ ?_ ?_
  · rw [hw0]; positivity
  · rw [hw1]; positivity
  · rw [hw0, hw1, ne_eq, div_eq_div_iff hden_pos.ne' hden_pos.ne']
    nlinarith

end BenchmarkDistributions

/-! ### 3. Two-Sample Entropy Hypothesis Test Statistics and `p`-Values (Section 5) -/

section HypothesisTestDefinitions

variable {ι ιx ιy : Type*}

/-- Canonical probability simplex induced by nonnegative counts `k : ι → ℕ` summing to `n > 0`. -/
def countSimplex [Fintype ι] {n : ℕ} (hn : 0 < n) (k : ι → ℕ) (hk : ∑ l : ι, k l = n) :
    Convexity.StdSimplex ℝ≥0 ι where
  weights := Finsupp.equivFunOnFinite.symm fun l ↦
    NNReal.mk ((k l : ℝ) / (n : ℝ)) (by positivity)
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    push_cast
    rw [Finsupp.coe_equivFunOnFinite_symm]
    simp only [NNReal.coe_mk]
    rw [← Finset.sum_div]
    have hkR : (∑ l : ι, (k l : ℝ)) = (n : ℝ) := by exact_mod_cast hk
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [hkR, div_self hn_ne]

/-- Coordinate evaluation of `countSimplex`. -/
@[simp]
lemma countSimplex_apply [Fintype ι] {n : ℕ} (hn : 0 < n) (k : ι → ℕ) (hk : ∑ l : ι, k l = n)
    (l : ι) :
    ((countSimplex hn k hk).weights l : ℝ) = multinomialFreq n k l := by
  dsimp only [countSimplex]
  rw [Finsupp.coe_equivFunOnFinite_symm]
  rfl

/-- **Two-sample empirical ordinal pattern entropy difference** (`Eq:TestStatisticW`,
`main.tex:619`): `W = H(p̂_x) - H(p̂_y)`. -/
def ordinalPatternEntropyDiff {nx Dx ny Dy : ℕ}
    (hDx : 1 ≤ Dx) (hnx : 0 < nx) (hDy : 1 ≤ Dy) (hny : 0 < ny)
    (x : Fin (nx + Dx - 1) → ℝ) (y : Fin (ny + Dy - 1) → ℝ) : ℝ :=
  ordinalPatternEntropy Dx hDx nx hnx x - ordinalPatternEntropy Dy hDy ny hny y

/-- Definitional unfolding of `ordinalPatternEntropyDiff`. -/
@[grind =]
lemma ordinalPatternEntropyDiff_def {nx Dx ny Dy : ℕ}
    (hDx : 1 ≤ Dx) (hnx : 0 < nx) (hDy : 1 ≤ Dy) (hny : 0 < ny)
    (x : Fin (nx + Dx - 1) → ℝ) (y : Fin (ny + Dy - 1) → ℝ) :
    ordinalPatternEntropyDiff hDx hnx hDy hny x y =
      ordinalPatternEntropy Dx hDx nx hnx x - ordinalPatternEntropy Dy hDy ny hny y := rfl

/-- **Bias-corrected asymptotic mean of `W`** (`main.tex:623`):
`μ_W = μ_{n_x, p_x} - μ_{n_y, p_y}`. -/
def twoSampleCorrectedMean [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) : ℝ :=
  correctedEntropyMean nx px - correctedEntropyMean ny py

/-- Definitional unfolding of `twoSampleCorrectedMean`. -/
@[grind =]
lemma twoSampleCorrectedMean_def [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleCorrectedMean nx px ny py =
      correctedEntropyMean nx px - correctedEntropyMean ny py := rfl

/-- Pooled asymptotic entropy variance rate `σ²_{p_x} + σ²_{p_y}` for equal-length samples. -/
def asymptoticTwoSampleEntropyRateVar [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) : ℝ :=
  asymptoticEntropyRateVar px + asymptoticEntropyRateVar py

/-- Definitional unfolding of `asymptoticTwoSampleEntropyRateVar`. -/
@[grind =]
lemma asymptoticTwoSampleEntropyRateVar_def [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    asymptoticTwoSampleEntropyRateVar px py =
      asymptoticEntropyRateVar px + asymptoticEntropyRateVar py := rfl

/-- Nonnegativity of `asymptoticTwoSampleEntropyRateVar`. -/
@[simp]
theorem asymptoticTwoSampleEntropyRateVar_nonneg [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    0 ≤ asymptoticTwoSampleEntropyRateVar px py :=
  add_nonneg (asymptoticEntropyRateVar_nonneg px) (asymptoticEntropyRateVar_nonneg py)

/-- Nonnegative real wrapper for `σ²_{p_x} + σ²_{p_y}`. -/
def asymptoticTwoSampleEntropyRateVarNNReal [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) : ℝ≥0 :=
  asymptoticEntropyRateVarNNReal px + asymptoticEntropyRateVarNNReal py

/-- Definitional unfolding of `asymptoticTwoSampleEntropyRateVarNNReal`. -/
lemma asymptoticTwoSampleEntropyRateVarNNReal_def [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    asymptoticTwoSampleEntropyRateVarNNReal px py =
      asymptoticEntropyRateVarNNReal px + asymptoticEntropyRateVarNNReal py := rfl

/-- Real coercion of `asymptoticTwoSampleEntropyRateVarNNReal`. -/
@[simp, grind =]
theorem coe_asymptoticTwoSampleEntropyRateVarNNReal [Fintype ιx] [Fintype ιy]
    (px : Convexity.StdSimplex ℝ≥0 ιx) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    (asymptoticTwoSampleEntropyRateVarNNReal px py : ℝ) =
      asymptoticTwoSampleEntropyRateVar px py := rfl

/-- **Asymptotic variance `σ²_W` of the two-sample statistic `W`** (`main.tex:625`):
`σ²_W = σ²_{n_x, p_x} + σ²_{n_y, p_y}`. -/
def twoSampleEntropyVar [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) : ℝ :=
  asymptoticEntropyVar nx px + asymptoticEntropyVar ny py

/-- Definitional unfolding of `twoSampleEntropyVar`. -/
@[grind =]
lemma twoSampleEntropyVar_def [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleEntropyVar nx px ny py =
      asymptoticEntropyVar nx px + asymptoticEntropyVar ny py := rfl

/-- `twoSampleEntropyVar` coincides with the sum of `correctedEntropyVar` expressions. -/
theorem twoSampleEntropyVar_eq_correctedEntropyVar [Fintype ιx] [Fintype ιy]
    [LinearOrder ιx] [LinearOrder ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleEntropyVar nx px ny py =
      correctedEntropyVar nx px + correctedEntropyVar ny py := by
  rw [twoSampleEntropyVar_def, correctedEntropyVar_eq_asymptoticEntropyVar,
    correctedEntropyVar_eq_asymptoticEntropyVar]

/-- Nonnegativity of `twoSampleEntropyVar`. -/
@[simp]
theorem twoSampleEntropyVar_nonneg [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    0 ≤ twoSampleEntropyVar nx px ny py :=
  add_nonneg (asymptoticEntropyVar_nonneg nx px) (asymptoticEntropyVar_nonneg ny py)

/-- Nonnegative real wrapper for `σ²_W`. -/
def twoSampleEntropyVarNNReal [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) : ℝ≥0 :=
  correctedEntropyVarNNReal nx px + correctedEntropyVarNNReal ny py

/-- Definitional unfolding of `twoSampleEntropyVarNNReal`. -/
lemma twoSampleEntropyVarNNReal_def [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleEntropyVarNNReal nx px ny py =
      correctedEntropyVarNNReal nx px + correctedEntropyVarNNReal ny py := rfl

/-- Real coercion of `twoSampleEntropyVarNNReal`. -/
@[simp, grind =]
theorem coe_twoSampleEntropyVarNNReal [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (px : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (py : Convexity.StdSimplex ℝ≥0 ιy) :
    (twoSampleEntropyVarNNReal nx px ny py : ℝ) =
      twoSampleEntropyVar nx px ny py := rfl

/-- **Plug-in standard error `σ̂_W`** (`main.tex:637`):
`σ̂_W = √(σ²_{n_x, p̂_x} + σ²_{n_y, p̂_y})`. -/
def twoSampleStdError [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) : ℝ :=
  √(twoSampleEntropyVar nx pxhat ny pyhat)

/-- Definitional unfolding of `twoSampleStdError`. -/
@[grind =]
lemma twoSampleStdError_def [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleStdError nx pxhat ny pyhat =
      √(twoSampleEntropyVar nx pxhat ny pyhat) := rfl

/-- Nonnegativity of `twoSampleStdError`. -/
@[simp]
theorem twoSampleStdError_nonneg [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) :
    0 ≤ twoSampleStdError nx pxhat ny pyhat :=
  Real.sqrt_nonneg _

/-- Positivity of `twoSampleStdError` when `0 < nx` and `0 < asymptoticEntropyRateVar pxhat`. -/
theorem twoSampleStdError_pos_of_pos_left [Fintype ιx] [Fintype ιy]
    {nx : ℕ} (hnx : 0 < nx) {pxhat : Convexity.StdSimplex ℝ≥0 ιx}
    (hpx : 0 < asymptoticEntropyRateVar pxhat)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) :
    0 < twoSampleStdError nx pxhat ny pyhat := by
  rw [twoSampleStdError_def, twoSampleEntropyVar_def, asymptoticEntropyVar_def]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
    (div_pos hpx (Nat.cast_pos.mpr hnx)) (asymptoticEntropyVar_nonneg ny pyhat))

/-- Positivity of `twoSampleStdError` when `0 < ny` and `0 < asymptoticEntropyRateVar pyhat`. -/
theorem twoSampleStdError_pos_of_pos_right [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    {ny : ℕ} (hny : 0 < ny) {pyhat : Convexity.StdSimplex ℝ≥0 ιy}
    (hpy : 0 < asymptoticEntropyRateVar pyhat) :
    0 < twoSampleStdError nx pxhat ny pyhat := by
  rw [twoSampleStdError_def, twoSampleEntropyVar_def, asymptoticEntropyVar_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (asymptoticEntropyVar_nonneg nx pxhat) (div_pos hpy (Nat.cast_pos.mpr hny)))

/-- **Studentized two-sample entropy test statistic** (`Eq:Epsilon`, `main.tex:635`) on empirical
simplices `pxhat` and `pyhat`:
`ϵ = (H(p̂_x) - H(p̂_y)) / σ̂_W`. -/
def twoSampleEntropyStatistic [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) : ℝ :=
  (simplexShannonEntropy pxhat - simplexShannonEntropy pyhat) /
    twoSampleStdError nx pxhat ny pyhat

/-- Definitional unfolding of `twoSampleEntropyStatistic`. -/
@[grind =]
lemma twoSampleEntropyStatistic_def [Fintype ιx] [Fintype ιy]
    (nx : ℕ) (pxhat : Convexity.StdSimplex ℝ≥0 ιx)
    (ny : ℕ) (pyhat : Convexity.StdSimplex ℝ≥0 ιy) :
    twoSampleEntropyStatistic nx pxhat ny pyhat =
      (simplexShannonEntropy pxhat - simplexShannonEntropy pyhat) /
        twoSampleStdError nx pxhat ny pyhat := rfl

/-- **Studentized two-sample Bandt–Pompe test statistic `ϵ`** (`Eq:Epsilon`, `main.tex:635`) for
two tie-free time series `x` (embedding dimension `Dx`, `nx` windows) and `y` (`Dy`, `ny`). -/
def twoSampleTestStatistic {nx Dx ny Dy : ℕ}
    (hDx : 1 ≤ Dx) (hnx : 0 < nx) (hDy : 1 ≤ Dy) (hny : 0 < ny)
    (x : Fin (nx + Dx - 1) → ℝ) (y : Fin (ny + Dy - 1) → ℝ) : ℝ :=
  twoSampleEntropyStatistic nx (ordinalPatternSimplex hnx hDx x)
    ny (ordinalPatternSimplex hny hDy y)

/-- Definitional unfolding of `twoSampleTestStatistic`. -/
@[grind =]
lemma twoSampleTestStatistic_def {nx Dx ny Dy : ℕ}
    (hDx : 1 ≤ Dx) (hnx : 0 < nx) (hDy : 1 ≤ Dy) (hny : 0 < ny)
    (x : Fin (nx + Dx - 1) → ℝ) (y : Fin (ny + Dy - 1) → ℝ) :
    twoSampleTestStatistic hDx hnx hDy hny x y =
      twoSampleEntropyStatistic nx (ordinalPatternSimplex hnx hDx x)
        ny (ordinalPatternSimplex hny hDy y) := rfl

/-- **Asymptotic Gaussian interval probability** `Pr(|W| ≤ η)` under `W ~ N(μ_W, σ²_W)`
(`main.tex:628`). -/
def twoSampleGaussianIntervalProb (μW : ℝ) (vW : ℝ≥0) (η : ℝ) : ℝ :=
  (gaussianReal μW vW).real (Set.Icc (-η) η)

/-- Definitional unfolding of `twoSampleGaussianIntervalProb`. -/
@[grind =]
lemma twoSampleGaussianIntervalProb_def (μW : ℝ) (vW : ℝ≥0) (η : ℝ) :
    twoSampleGaussianIntervalProb μW vW η =
      (gaussianReal μW vW).real (Set.Icc (-η) η) := rfl

/-- Exact CDF formula for `Pr(|W| ≤ η)` when `W ~ N(μ_W, σ²_W)` with `vW ≠ 0` and `0 ≤ η`:
`Pr(|W| ≤ η) = Φ((η - μ_W)/σ_W) + Φ((η + μ_W)/σ_W) - 1`. -/
theorem twoSampleGaussianIntervalProb_eq_cdf (μW : ℝ) {vW : ℝ≥0} (hv : vW ≠ 0)
    {η : ℝ} (hη : 0 ≤ η) :
    twoSampleGaussianIntervalProb μW vW η =
      ProbabilityTheory.cdf (gaussianReal 0 1) ((η - μW) / √(vW : ℝ)) +
        ProbabilityTheory.cdf (gaussianReal 0 1) ((η + μW) / √(vW : ℝ)) - 1 := by
  rw [twoSampleGaussianIntervalProb_def,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μW hv (by linarith)
      Set.Ioo_subset_Icc_self Set.Subset.rfl]
  have hneg : (-η - μW) / √(vW : ℝ) = -((η + μW) / √(vW : ℝ)) := by ring
  rw [hneg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- When `μ_W = 0`, `Pr(|W| ≤ η)` reduces to the symmetric formula `2 Φ(η / σ_W) - 1`
(`main.tex:629`). -/
theorem twoSampleGaussianIntervalProb_zero_mean {vW : ℝ≥0} (hv : vW ≠ 0)
    {η : ℝ} (hη : 0 ≤ η) :
    twoSampleGaussianIntervalProb 0 vW η =
      2 * ProbabilityTheory.cdf (gaussianReal 0 1) (η / √(vW : ℝ)) - 1 := by
  rw [twoSampleGaussianIntervalProb_eq_cdf 0 hv hη, sub_zero, add_zero]
  ring

/-- **Lower unilateral `p`-value** (`main.tex:649`, Case 1: `H₀ : H(p_x) - H(p_y) ≥ 0` vs
`H₁ : H(p_x) - H(p_y) < 0`): `p = Φ(ϵ)`. -/
def twoSampleLowerPValue (ε : ℝ) : ℝ :=
  ProbabilityTheory.cdf (gaussianReal 0 1) ε

/-- Definitional unfolding of `twoSampleLowerPValue`. -/
@[grind =]
lemma twoSampleLowerPValue_def (ε : ℝ) :
    twoSampleLowerPValue ε = ProbabilityTheory.cdf (gaussianReal 0 1) ε := rfl

/-- Strict positivity `0 < twoSampleLowerPValue ε`. -/
theorem twoSampleLowerPValue_pos (ε : ℝ) : 0 < twoSampleLowerPValue ε :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ε

/-- Strict upper bound `twoSampleLowerPValue ε < 1`. -/
theorem twoSampleLowerPValue_lt_one (ε : ℝ) : twoSampleLowerPValue ε < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ε

/-- **Upper unilateral `p`-value** (`main.tex:649`, Case 2: `H₀ : H(p_x) - H(p_y) ≤ 0` vs
`H₁ : H(p_x) - H(p_y) > 0`): `p = 1 - Φ(ϵ)`. -/
def twoSampleUpperPValue (ε : ℝ) : ℝ :=
  1 - ProbabilityTheory.cdf (gaussianReal 0 1) ε

/-- Definitional unfolding of `twoSampleUpperPValue`. -/
@[grind =]
lemma twoSampleUpperPValue_def (ε : ℝ) :
    twoSampleUpperPValue ε = 1 - ProbabilityTheory.cdf (gaussianReal 0 1) ε := rfl

/-- Strict positivity `0 < twoSampleUpperPValue ε`. -/
theorem twoSampleUpperPValue_pos (ε : ℝ) : 0 < twoSampleUpperPValue ε :=
  sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ε)

/-- Strict upper bound `twoSampleUpperPValue ε < 1`. -/
theorem twoSampleUpperPValue_lt_one (ε : ℝ) : twoSampleUpperPValue ε < 1 :=
  sub_lt_self 1 (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ε)

/-- Upper unilateral `p`-value equals the standard normal upper-tail probability `Pr(Z > ϵ)`. -/
theorem twoSampleUpperPValue_eq_measureReal_Ioi (ε : ℝ) :
    twoSampleUpperPValue ε = (gaussianReal 0 1).real (Set.Ioi ε) := by
  rw [twoSampleUpperPValue_def,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero ε]
  have harg : (0 - ε) / √((1 : ℝ≥0) : ℝ) = -ε := by simp
  rw [harg, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]

/-- **Repaired bilateral `p`-value** (`main.tex:633`, `H₀ : H(p_x) = H(p_y)` vs
`H₁ : H(p_x) ≠ H(p_y)`): `p = 2 (1 - Φ(|ϵ|))`, repairing `2 (1 - Φ(ϵ))` so that `p ∈ (0, 1]` for
all `ϵ ∈ ℝ`. -/
def twoSampleBilateralPValue (ε : ℝ) : ℝ :=
  2 * (1 - ProbabilityTheory.cdf (gaussianReal 0 1) |ε|)

/-- Definitional unfolding of `twoSampleBilateralPValue`. -/
@[grind =]
lemma twoSampleBilateralPValue_def (ε : ℝ) :
    twoSampleBilateralPValue ε = 2 * (1 - ProbabilityTheory.cdf (gaussianReal 0 1) |ε|) := rfl

/-- Evenness of `twoSampleBilateralPValue`. -/
@[simp]
theorem twoSampleBilateralPValue_neg (ε : ℝ) :
    twoSampleBilateralPValue (-ε) = twoSampleBilateralPValue ε := by
  simp [twoSampleBilateralPValue_def]

/-- At `ε = 0`, `twoSampleBilateralPValue 0 = 1`. -/
@[simp]
theorem twoSampleBilateralPValue_zero : twoSampleBilateralPValue 0 = 1 := by
  rw [twoSampleBilateralPValue_def, abs_zero,
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

/-- Strict positivity `0 < twoSampleBilateralPValue ε`. -/
theorem twoSampleBilateralPValue_pos (ε : ℝ) : 0 < twoSampleBilateralPValue ε := by
  rw [twoSampleBilateralPValue_def]
  linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero |ε|]

/-- Unit-interval upper bound `twoSampleBilateralPValue ε ≤ 1` for every `ε : ℝ`. -/
theorem twoSampleBilateralPValue_le_one (ε : ℝ) : twoSampleBilateralPValue ε ≤ 1 := by
  rw [twoSampleBilateralPValue_def]
  have hle : (1 : ℝ) / 2 ≤ ProbabilityTheory.cdf (gaussianReal 0 1) |ε| := by
    have h0 : (1 : ℝ) / 2 = ProbabilityTheory.cdf (gaussianReal 0 1) 0 :=
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero).symm
    rw [h0]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone (abs_nonneg ε)
  linarith

/-- Bilateral `p`-value equals the two-sided standard normal tail probability `Pr(|Z| ≥ |ϵ|)`. -/
theorem twoSampleBilateralPValue_eq_measureReal_abs (ε : ℝ) :
    twoSampleBilateralPValue ε = (gaussianReal 0 1).real {z : ℝ | |ε| ≤ |z|} := by
  have hcompl : {z : ℝ | |ε| ≤ |z|} = (Set.Ioo (-|ε|) |ε|)ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt]
    constructor
    · intro h h1
      rcases le_abs.mp h with hpos | hneg
      · exact hpos
      · linarith
    · intro h
      by_cases h1 : -|ε| < z
      · exact le_abs.mpr (Or.inl (h h1))
      · exact le_abs.mpr (Or.inr (by linarith))
  have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := inferInstance
  rw [twoSampleBilateralPValue_def, hcompl, measureReal_compl measurableSet_Ioo, probReal_univ,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith [abs_nonneg ε]) Set.Subset.rfl Set.Ioo_subset_Icc_self]
  have hneg : (-|ε| - 0) / √((1 : ℝ≥0) : ℝ) = -|ε| := by simp
  have hpos : (|ε| - 0) / √((1 : ℝ≥0) : ℝ) = |ε| := by simp
  rw [hneg, hpos, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  ring

/-- **Asymptotic variance positivity on full-support simplices** (Abstract, `main.tex:87`):
for `2 ≤ k = Fintype.card ι` and a full-support simplex `p` (`∀ l, 0 < p_l`),
`0 < asymptoticEntropyRateVar p` if and only if `0 < H(p) / ln k < 1`. -/
theorem asymptoticEntropyRateVar_pos_iff_normalizedShannonEntropy [Fintype ι]
    (hk : 1 < Fintype.card ι) {p : Convexity.StdSimplex ℝ≥0 ι}
    (hp : ∀ l : ι, 0 < (p.weights l : ℝ)) :
    0 < asymptoticEntropyRateVar p ↔
      0 < normalizedShannonEntropy p ∧ normalizedShannonEntropy p < 1 := by
  have hlog_pos : 0 < Real.log (Fintype.card ι) := Real.log_pos (by exact_mod_cast hk)
  have hne_dirac : ¬ ∃ l₀ : ι, (p.weights l₀ : ℝ) = 1 := by
    classical
    rintro ⟨l₀, hl₀⟩
    have hj_ex : ∃ j : ι, j ≠ l₀ := by
      by_contra! hall
      have hle1 : Fintype.card ι ≤ 1 :=
        Fintype.card_le_one_iff.mpr fun a b ↦ (hall a).trans (hall b).symm
      omega
    obtain ⟨j, hj⟩ := hj_ex
    have hsum1 : ∑ y : ι, (p.weights y : ℝ) = 1 := sum_coe_weights_simplex p
    have hpair : ({l₀, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hpair
      (fun y _ _ ↦ (p.weights y).coe_nonneg)
    rw [Finset.sum_pair hj.symm] at hle
    linarith [hp j]
  have hnorm_pos : 0 < normalizedShannonEntropy p := by
    rw [normalizedShannonEntropy_def]
    refine div_pos ?_ hlog_pos
    exact lt_of_le_of_ne (simplexShannonEntropy_nonneg p)
      (Ne.symm ((simplexShannonEntropy_eq_zero_iff p).not.mpr hne_dirac))
  have hlt1 : normalizedShannonEntropy p < 1 ↔
      ¬ ∀ l : ι, (p.weights l : ℝ) = (Fintype.card ι : ℝ)⁻¹ := by
    rw [normalizedShannonEntropy_def, div_lt_one hlog_pos,
      ← simplexShannonEntropy_eq_log_card_iff p]
    exact lt_iff_le_and_ne.trans (and_iff_right (simplexShannonEntropy_le_log_card p))
  rw [hlt1, and_iff_right hnorm_pos]
  refine ⟨fun hpos hunif ↦ ?_, fun hne ↦ asymptoticEntropyRateVar_pos_of_pos_of_not_uniform hp hne⟩
  rw [asymptoticEntropyRateVar_uniform_eq_zero hunif] at hpos
  exact lt_irrefl 0 hpos

end HypothesisTestDefinitions

end Papers.arxiv_2209_07650

end
