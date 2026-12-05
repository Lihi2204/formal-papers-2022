module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "Generalized Estimators,
   Slope, Efficiency, and Fisher Information Bounds", arXiv:2208.03630,
   https://arxiv.org/abs/2208.03630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03630.BinomialMoments
public import Papers.arxiv_2208_03630.GeneralizedEstimators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Binomial.Complement

/-!
# Bernoulli Family Example

Formalization of Section 7.1 of Paul W. Vos, *Generalized Estimators, Slope, Efficiency, and
Fisher Information Bounds* (Section 7.2, the Normal Location Family, is formalized in
`Papers.arxiv_2208_03630.NormalLocationExample`; the UMVUE uniqueness, full-sample
Lehmann–Scheffé optimality, and sufficiency results for Section 7.1 are formalized in
`Papers.arxiv_2208_03630.BernoulliUMVUE`):

- **Bernoulli Family (Section 7.1)**: model charts `bernoulliPChart` ($p \in (0, 1)$) and
  `bernoulliThetaChart` ($\theta = \log(p / (1 - p))$), log-likelihood `bernoulliLogLikP`,
  standardized scores `bernoulliStdScoreP` and `bernoulliStdScoreTheta`, parameter and
  distributional invariance, membership in $\mathcal{G}$ in both parameterizations, squared
  slopes attaining Fisher information, mean slope $-\sqrt{n / 4}$ at $\theta = 0$, MLE root
  characterizations and chart invariance, interior existence/uniqueness vs. boundary
  non-existence at $y \in \{0, n\}$, extended MLEs `extendedBernoulliMLE` (finite variance
  $p(1 - p) / n$) and `extendedBernoulliThetaMLE` (infinite second moment), the strict UMVUE
  $\Lambda$-efficiency ordering
  $0 < \mathrm{Eff}^\Lambda(u_2) < \mathrm{Eff}^\Lambda(u_3) < \mathrm{Eff}^\Lambda(u_1) = 1$,
  boundary limits, $n = 10$ efficiency loss bound, and label-interchange symmetry/asymmetry.

## Main declarations

- `bernoulliPChart`, `bernoulliThetaChart`, `bernoulliLogLikP`,
  `log_binomialRealMeasure_pmf_eq`, `hasDerivAt_bernoulliLogLikP`, `bernoulliLogLikTheta`,
  `hasDerivAt_bernoulliLogLikTheta`, `bernoulliStdScoreP`, `bernoulliStdScoreTheta`,
  `stdGenEstimator_binomialScoreFun`, `bernoulliStdScoreTheta_logOddsOfP`,
  `map_bernoulliStdScoreP_eq_map_bernoulliStdScoreTheta`, `bernoulliStdScoreP_isGenEstimator`,
  `bernoulliStdScoreTheta_isGenEstimator`, `genEstimatorLambda_bernoulliStdScoreP`,
  `genEstimatorLambdaEff_bernoulliStdScoreP`, `genEstimatorLambda_bernoulliStdScoreTheta`,
  `genEstimatorLambdaEff_bernoulliStdScoreTheta`, `integral_deriv_bernoulliStdScoreTheta_zero`.
- `bernoulliMLE_root_iff`, `bernoulliMLE_chart_coordInv_eq`,
  `bernoulliMLE_existsUnique_of_interior`, `bernoulliThetaMLE_existsUnique_of_interior`,
  `bernoulliMLE_existsUnique_nat`, `bernoulliMLE_not_exists_boundary`, `extendedBernoulliMLE`,
  `integral_extendedBernoulliMLE`, `variance_extendedBernoulliMLE`,
  `pointEstimatorLambdaEff_extendedBernoulliMLE`, `extendedBernoulliThetaMLE`,
  `tendsto_logOddsOfP_div_zero`, `tendsto_logOddsOfP_div_nat`,
  `extendedBernoulliThetaMLE_infinite_secondMoment`, `integral_umvueSq`, `integral_samplePropSq`,
  `stdGenEstimator_pointToGen_u1`, `stdGenEstimator_pointToGen_u1_theta`,
  `pointEstimatorLambdaEff_u1`, `pointEstimatorLambda_u2`, `pointEstimatorLambdaEff_u2`,
  `pointEstimatorLambdaEff_umvueSq_eq_u2`, `pointEstimatorLambda_u3`, `pointEstimatorLambdaEff_u3`,
  `pointEstimatorLambdaEff_samplePropSq_eq_u3`, `bernoulli_umvue_efficiency_ordering`,
  `tendsto_pointEstimatorLambdaEff_u2_zero`, `tendsto_pointEstimatorLambdaEff_u2_one`,
  `bernoulli_n10_efficiency_loss`, `bernoulli_u1_label_symmetry`, `bernoulli_u2_label_asymmetry`.

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630, Section 7.1).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2208_03630

/-! ### Section 7.1: Bernoulli Family — Charts, Log-Likelihood, and Standardized Scores -/

section BernoulliFamily

/-- Global statistical model chart on $M = (0, 1)$ in the probability parameterization
$p(m) = m(1)$ for $n$ Bernoulli trials. -/
@[expose]
noncomputable def bernoulliPChart (n : ℕ) : StatModelChart (Set.Ioo (0 : ℝ) 1) ℝ where
  model m := binomialRealMeasure n m.1
  isProbability m := isProbabilityMeasure_binomialRealMeasure ⟨m.2.1.le, m.2.2.le⟩
  coord m := m.1
  paramSet := Set.Ioo (0 : ℝ) 1
  isOpen_paramSet := isOpen_Ioo
  ordConnected_paramSet := Set.ordConnected_Ioo
  coordInv p :=
    if hp : p ∈ Set.Ioo (0 : ℝ) 1 then ⟨p, hp⟩ else ⟨1 / 2, by norm_num, by norm_num⟩
  left_inv m := by simp [m.2]
  right_inv p hp := by simp [hp]
  mem_paramSet m := m.2

/-- Model evaluation of `bernoulliPChart`. -/
@[simp, grind =] theorem bernoulliPChart_model (n : ℕ) (m : Set.Ioo (0 : ℝ) 1) :
    (bernoulliPChart n).model m = binomialRealMeasure n m.1 := rfl

/-- Coordinate map of `bernoulliPChart`. -/
@[simp, grind =] theorem bernoulliPChart_coord (n : ℕ) (m : Set.Ioo (0 : ℝ) 1) :
    (bernoulliPChart n).coord m = m.1 := rfl

/-- Parameter domain of `bernoulliPChart`. -/
@[simp, grind =] theorem bernoulliPChart_paramSet (n : ℕ) :
    (bernoulliPChart n).paramSet = Set.Ioo (0 : ℝ) 1 := rfl

/-- Parameterized measure of `bernoulliPChart` on $(0, 1)$. -/
theorem bernoulliPChart_paramMeasure (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (bernoulliPChart n).paramMeasure p = binomialRealMeasure n p := by
  rw [StatModelChart.paramMeasure_apply, bernoulliPChart_model]
  change binomialRealMeasure n
    (if hp' : p ∈ Set.Ioo (0 : ℝ) 1 then (⟨p, hp'⟩ : Set.Ioo (0 : ℝ) 1)
      else ⟨1 / 2, by norm_num, by norm_num⟩).1 = binomialRealMeasure n p
  split_ifs
  rfl

/-- Global statistical model chart on $M = (0, 1)$ in the log-odds parameterization
$\theta(m) = \log(m(1) / m(0))$ for $n$ Bernoulli trials. -/
@[expose]
noncomputable def bernoulliThetaChart (n : ℕ) : StatModelChart (Set.Ioo (0 : ℝ) 1) ℝ where
  model m := binomialRealMeasure n m.1
  isProbability m := isProbabilityMeasure_binomialRealMeasure ⟨m.2.1.le, m.2.2.le⟩
  coord m := logOddsOfP m.1
  paramSet := Set.univ
  isOpen_paramSet := isOpen_univ
  ordConnected_paramSet := Set.ordConnected_univ
  coordInv θ := ⟨pOfLogOdds θ, pOfLogOdds_mem_Ioo θ⟩
  left_inv m := Subtype.ext (pOfLogOdds_logOddsOfP m.2)
  right_inv θ _ := logOddsOfP_pOfLogOdds θ
  mem_paramSet _ := Set.mem_univ _

/-- Model evaluation of `bernoulliThetaChart`. -/
@[simp, grind =] theorem bernoulliThetaChart_model (n : ℕ) (m : Set.Ioo (0 : ℝ) 1) :
    (bernoulliThetaChart n).model m = binomialRealMeasure n m.1 := rfl

/-- Coordinate map of `bernoulliThetaChart`. -/
@[simp, grind =] theorem bernoulliThetaChart_coord (n : ℕ) (m : Set.Ioo (0 : ℝ) 1) :
    (bernoulliThetaChart n).coord m = logOddsOfP m.1 := rfl

/-- Parameter domain of `bernoulliThetaChart`. -/
@[simp, grind =] theorem bernoulliThetaChart_paramSet (n : ℕ) :
    (bernoulliThetaChart n).paramSet = Set.univ := rfl

/-- Inverse coordinate map of `bernoulliThetaChart`. -/
@[simp, grind =] theorem bernoulliThetaChart_coordInv (n : ℕ) (θ : ℝ) :
    (bernoulliThetaChart n).coordInv θ = ⟨pOfLogOdds θ, pOfLogOdds_mem_Ioo θ⟩ := rfl

/-- Parameterized measure of `bernoulliThetaChart` on $\mathbb{R}$. -/
theorem bernoulliThetaChart_paramMeasure (n : ℕ) (θ : ℝ) :
    (bernoulliThetaChart n).paramMeasure θ = binomialRealMeasure n (pOfLogOdds θ) := by
  rw [StatModelChart.paramMeasure_apply]; rfl

/-- Binomial log-likelihood $\ell_P(p) = y \log p + (n - y) \log(1 - p)$ (up to the
parameter-free combinatorial term $k(n, y)$). -/
@[expose] noncomputable def bernoulliLogLikP (n : ℕ) (p y : ℝ) : ℝ :=
  y * Real.log p + (n - y) * Real.log (1 - p)

/-- Definitional unfolding of `bernoulliLogLikP`. -/
lemma bernoulliLogLikP_def (n : ℕ) (p y : ℝ) :
    bernoulliLogLikP n p y = y * Real.log p + (n - y) * Real.log (1 - p) := rfl

/-- Pointwise evaluation of `bernoulliLogLikP`. -/
@[simp, grind =] theorem bernoulliLogLikP_apply (n : ℕ) (p y : ℝ) :
    bernoulliLogLikP n p y = y * Real.log p + (n - y) * Real.log (1 - p) := rfl

/-- Exact log-PMF identity for the Binomial distribution on $\{0, 1, \dots, n\}$: for $y \le n$
and $p \in (0, 1)$,
$\log \mathbb{P}_p(Y = y) = y \log p + (n - y) \log(1 - p) + \log \binom{n}{y}$,
identifying the parameter-free combinatorial term $k(n, y) = \log \binom{n}{y}$. -/
theorem log_binomialRealMeasure_pmf_eq {n y : ℕ} (hy : y ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Real.log ((binomialRealMeasure n p {(y : ℝ)}).toReal) =
      bernoulliLogLikP n p y + Real.log (n.choose y : ℝ) := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hch : (0 : ℝ) < n.choose y := Nat.cast_pos.mpr (Nat.choose_pos hy)
  have hpy : 0 < p ^ y := pow_pos hp0 y
  have h1py : 0 < (1 - p) ^ (n - y) := pow_pos h1p (n - y)
  have hnn : 0 ≤ (n.choose y : ℝ) * p ^ y * (1 - p) ^ (n - y) :=
    mul_nonneg (mul_nonneg hch.le hpy.le) h1py.le
  rw [binomialRealMeasure_singleton n y ⟨hp.1.le, hp.2.le⟩, ENNReal.toReal_ofReal hnn,
    Real.log_mul (mul_pos hch hpy).ne' h1py.ne', Real.log_mul hch.ne' hpy.ne',
    Real.log_pow, Real.log_pow, Nat.cast_sub hy, bernoulliLogLikP_apply]
  ring

private lemma hasDerivAt_one_sub (p : ℝ) : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p :=
  ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).congr_deriv (zero_sub 1)

/-- Derivative of the Binomial log-likelihood with respect to $p \in (0, 1)$:
$\ell_P'(p) = (y - np) / (p(1 - p))$. -/
theorem hasDerivAt_bernoulliLogLikP (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (y : ℝ) :
    HasDerivAt (fun q ↦ bernoulliLogLikP n q y) (binomialScoreFun n p y) p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog1 : HasDerivAt (fun q : ℝ ↦ y * Real.log q) (y * p⁻¹) p :=
    (Real.hasDerivAt_log hp0.ne').const_mul y
  have hlog2 : HasDerivAt (fun q : ℝ ↦ ((n : ℝ) - y) * Real.log (1 - q))
      (((n : ℝ) - y) * ((1 - p)⁻¹ * -1)) p :=
    ((Real.hasDerivAt_log h1p.ne').comp p (hasDerivAt_one_sub p)).const_mul ((n : ℝ) - y)
  refine (hlog1.fun_add hlog2).congr_deriv ?_
  rw [binomialScoreFun_apply]
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Binomial log-likelihood in the log-odds parameterization:
$\ell_\Theta(\theta) = \ell_P(p_\Theta(\theta))$. -/
@[expose] noncomputable def bernoulliLogLikTheta (n : ℕ) (θ y : ℝ) : ℝ :=
  bernoulliLogLikP n (pOfLogOdds θ) y

/-- Definitional unfolding of `bernoulliLogLikTheta`. -/
lemma bernoulliLogLikTheta_def (n : ℕ) (θ y : ℝ) :
    bernoulliLogLikTheta n θ y = bernoulliLogLikP n (pOfLogOdds θ) y := rfl

/-- Pointwise evaluation of `bernoulliLogLikTheta`. -/
@[simp, grind =] theorem bernoulliLogLikTheta_apply (n : ℕ) (θ y : ℝ) :
    bernoulliLogLikTheta n θ y = bernoulliLogLikP n (pOfLogOdds θ) y := rfl

/-- Derivative of the Binomial log-likelihood in the log-odds parameterization:
$\ell_\Theta'(\theta) = y - n p_\Theta(\theta)$. -/
theorem hasDerivAt_bernoulliLogLikTheta (n : ℕ) (θ y : ℝ) :
    HasDerivAt (fun s ↦ bernoulliLogLikTheta n s y) (y - n * pOfLogOdds θ) θ := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hden : pOfLogOdds θ * (1 - pOfLogOdds θ) ≠ 0 :=
    (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
  have hcomp : HasDerivAt (fun s ↦ bernoulliLogLikP n (pOfLogOdds s) y)
      (binomialScoreFun n (pOfLogOdds θ) y * (pOfLogOdds θ * (1 - pOfLogOdds θ))) θ :=
    (hasDerivAt_bernoulliLogLikP n hp y).comp θ (hasDerivAt_pOfLogOdds θ)
  refine hcomp.congr_deriv ?_
  rw [binomialScoreFun_apply, div_mul_cancel₀ _ hden]

/-- Standardized Binomial score in the probability parameterization:
$\hat{s}_P(p) = n^{-1/2} \frac{y - np}{\sqrt{p(1 - p)}}$. -/
@[expose] noncomputable def bernoulliStdScoreP (n : ℕ) (p y : ℝ) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((y - n * p) / √(p * (1 - p)))

/-- Definitional unfolding of `bernoulliStdScoreP`. -/
lemma bernoulliStdScoreP_def (n : ℕ) (p y : ℝ) :
    bernoulliStdScoreP n p y =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((y - n * p) / √(p * (1 - p))) := rfl

/-- Pointwise evaluation of `bernoulliStdScoreP`. -/
@[simp, grind =] theorem bernoulliStdScoreP_apply (n : ℕ) (p y : ℝ) :
    bernoulliStdScoreP n p y =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((y - n * p) / √(p * (1 - p))) := rfl

/-- Standardized Binomial score in the log-odds parameterization:
$\hat{s}_\Theta(\theta) = \hat{s}_P(p_\Theta(\theta))$. -/
@[expose] noncomputable def bernoulliStdScoreTheta (n : ℕ) (θ y : ℝ) : ℝ :=
  bernoulliStdScoreP n (pOfLogOdds θ) y

/-- Definitional unfolding of `bernoulliStdScoreTheta`. -/
lemma bernoulliStdScoreTheta_def (n : ℕ) (θ y : ℝ) :
    bernoulliStdScoreTheta n θ y = bernoulliStdScoreP n (pOfLogOdds θ) y := rfl

/-- Pointwise evaluation of `bernoulliStdScoreTheta`. -/
@[simp, grind =] theorem bernoulliStdScoreTheta_apply (n : ℕ) (θ y : ℝ) :
    bernoulliStdScoreTheta n θ y = bernoulliStdScoreP n (pOfLogOdds θ) y := rfl

private lemma natCast_rpow_neg_half {n : ℕ} (hn : 0 < n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) = (√(n : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow]

private lemma variance_binomialScoreFun {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ProbabilityTheory.variance (binomialScoreFun n p) (binomialRealMeasure n p) =
      n / (p * (1 - p)) := by
  have hscore := hasScoreAt_binomialRealMeasure hn hp
  rw [← toReal_fisherInfo_binomialRealMeasure hn hp, hscore.toReal_fisherInfo_eq_variance]
  exact variance_congr (coeFn_binomialScore n p).symm

/-- Variance standardization of `binomialScoreFun n` equals `bernoulliStdScoreP n` for $n > 0$
and $p \in (0, 1)$. -/
theorem stdGenEstimator_binomialScoreFun {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (y : ℝ) :
    stdGenEstimator (binomialRealMeasure n) (binomialScoreFun n) p y =
      bernoulliStdScoreP n p y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  rw [stdGenEstimator_apply, variance_binomialScoreFun hn hp, binomialScoreFun_apply,
    bernoulliStdScoreP_apply, natCast_rpow_neg_half hn,
    Real.sqrt_div hn_pos.le (p * (1 - p))]
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  set s : ℝ := √(p * (1 - p))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt hprod.le
  rw [← hs_sq]
  field_simp [hsn, hs_ne]

/-- Exact parameter invariance of the standardized Binomial score:
$\hat{s}_\Theta(\theta(p); y) = \hat{s}_P(p; y)$ for all $p \in (0, 1)$. -/
theorem bernoulliStdScoreTheta_logOddsOfP (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (y : ℝ) :
    bernoulliStdScoreTheta n (logOddsOfP p) y = bernoulliStdScoreP n p y := by
  rw [bernoulliStdScoreTheta_apply, pOfLogOdds_logOddsOfP hp]

/-- Exact parameter invariance at the midpoint $p = 1 / 2$ ($\theta = 0$):
$\hat{s}_\Theta(0; y) = \hat{s}_P(1 / 2; y)$. -/
theorem bernoulliStdScoreTheta_zero (n : ℕ) (y : ℝ) :
    bernoulliStdScoreTheta n 0 y = bernoulliStdScoreP n (1 / 2) y := by
  have hp0 : pOfLogOdds 0 = 1 / 2 := by rw [pOfLogOdds_def, Real.exp_zero]; norm_num
  rw [bernoulliStdScoreTheta_apply, hp0]

/-- Distributional invariance of the standardized Binomial score between the $p$ and $\theta$
parameterizations for every $p \in (0, 1)$. -/
theorem map_bernoulliStdScoreP_eq_map_bernoulliStdScoreTheta (n : ℕ)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (binomialRealMeasure n p).map (bernoulliStdScoreP n p) =
      (binomialRealMeasure n (pOfLogOdds (logOddsOfP p))).map
        (bernoulliStdScoreTheta n (logOddsOfP p)) := by
  rw [pOfLogOdds_logOddsOfP hp]
  congr 1
  ext y
  exact (bernoulliStdScoreTheta_logOddsOfP n hp y).symm

/-- Distributional invariance at $p = 1 / 2$ and $\theta = 0$. -/
theorem map_bernoulliStdScoreP_half_eq_map_bernoulliStdScoreTheta_zero (n : ℕ) :
    (binomialRealMeasure n (1 / 2)).map (bernoulliStdScoreP n (1 / 2)) =
      (binomialRealMeasure n (pOfLogOdds 0)).map (bernoulliStdScoreTheta n 0) := by
  have hp : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hlog : logOddsOfP (1 / 2 : ℝ) = 0 := by rw [logOddsOfP_def]; norm_num
  simpa only [hlog] using map_bernoulliStdScoreP_eq_map_bernoulliStdScoreTheta n hp

private lemma hasDerivAt_bernoulliStdScoreP (n : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (y : ℝ) :
    HasDerivAt (fun q ↦ bernoulliStdScoreP n q y)
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((2 * p - 1) * y - n * p) / (2 * (p * (1 - p)) * √(p * (1 - p))))) p := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 h1p
  have hnum : HasDerivAt (fun q : ℝ ↦ y - (n : ℝ) * q) (-(n : ℝ)) p :=
    ((hasDerivAt_const p y).fun_sub ((hasDerivAt_id' p).const_mul (n : ℝ))).congr_deriv
      (by simp)
  have hins : HasDerivAt (fun q : ℝ ↦ q * (1 - q)) (1 - 2 * p) p :=
    ((hasDerivAt_id' p).fun_mul (hasDerivAt_one_sub p)).congr_deriv (by ring)
  have hden : HasDerivAt (fun q : ℝ ↦ √(q * (1 - q))) ((1 - 2 * p) / (2 * √(p * (1 - p)))) p :=
    hins.sqrt hprod.ne'
  have hdiv :=
    (hnum.fun_div hden (Real.sqrt_ne_zero'.mpr hprod)).const_mul ((n : ℝ) ^ (-(1 / 2 : ℝ)))
  refine hdiv.congr_deriv ?_
  congr 1
  set s : ℝ := √(p * (1 - p))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  have hs_sq : s ^ 2 = p * (1 - p) := Real.sq_sqrt hprod.le
  calc (-(n : ℝ) * s - (y - (n : ℝ) * p) * ((1 - 2 * p) / (2 * s))) / s ^ 2
      = (-(n : ℝ) * s - (y - (n : ℝ) * p) * ((1 - 2 * p) / (2 * s))) / (p * (1 - p)) := by
          rw [hs_sq]
    _ = ((2 * p - 1) * y - (n : ℝ) * p) / (2 * (p * (1 - p)) * s) := by
        field_simp [hp.1.ne', h1p.ne', hs_ne]
        rw [hs_sq]
        ring

private lemma hasDerivAt_bernoulliStdScoreTheta (n : ℕ) (θ y : ℝ) :
    HasDerivAt (fun s ↦ bernoulliStdScoreTheta n s y)
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
        (((2 * pOfLogOdds θ - 1) * y - n * pOfLogOdds θ) /
          (2 * √(pOfLogOdds θ * (1 - pOfLogOdds θ))))) θ := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hcomp := (hasDerivAt_bernoulliStdScoreP n hp y).comp θ (hasDerivAt_pOfLogOdds θ)
  refine hcomp.congr_deriv ?_
  set p : ℝ := pOfLogOdds θ
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  set s : ℝ := √(p * (1 - p))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp.1 h1p)).ne'
  field_simp [hp.1.ne', h1p.ne', hs_ne]

private lemma integral_deriv_bernoulliStdScoreP {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫ y, deriv (fun s ↦ bernoulliStdScoreP n s y) p ∂(binomialRealMeasure n p) =
      -√((n : ℝ) / (p * (1 - p))) := by
  have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure hp_icc
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 h1p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let c : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ))
  let d : ℝ := 2 * (p * (1 - p)) * √(p * (1 - p))
  have hderiv_pt : ∀ y : ℝ, deriv (fun s ↦ bernoulliStdScoreP n s y) p =
      (c * ((2 * p - 1) / d)) * y - c * ((n : ℝ) * p / d) := fun y ↦ by
    rw [(hasDerivAt_bernoulliStdScoreP n hp y).deriv]; dsimp only [c, d]; ring
  simp_rw [hderiv_pt]
  rw [integral_sub ((integrable_binomialRealMeasure n p _).const_mul _) (integrable_const _),
    integral_const_mul, integral_binomialRealMeasure_id hp_icc, integral_const, probReal_univ,
    one_smul]
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hnsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
  rw [Real.sqrt_div hn_pos.le (p * (1 - p))]
  set s : ℝ := √(p * (1 - p))
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  dsimp only [c, d]
  rw [natCast_rpow_neg_half hn]
  calc (√(n : ℝ))⁻¹ * ((2 * p - 1) / (2 * (p * (1 - p)) * s)) * (n * p) -
        (√(n : ℝ))⁻¹ * (n * p / (2 * (p * (1 - p)) * s))
      = (√(n : ℝ))⁻¹ * (n * p * (p - 1) / ((p * (1 - p)) * s)) := by
          field_simp [hp.1.ne', h1p.ne', hs_ne, hsn]; ring
    _ = (√(n : ℝ))⁻¹ * (√(n : ℝ) ^ 2 * p * (p - 1) / ((p * (1 - p)) * s)) := by rw [← hnsq]
    _ = -(√(n : ℝ) / s) := by field_simp [hp.1.ne', h1p.ne', hs_ne, hsn]; ring

private lemma bernoulliStdScoreP_mul_score_eq (n : ℕ) (p : ℝ) :
    (fun y : ℝ ↦ bernoulliStdScoreP n p y * binomialScoreFun n p y) =
      fun y : ℝ ↦ ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (p * (1 - p))⁻¹ * (√(p * (1 - p)))⁻¹) *
        (y - n * p) ^ 2 := by
  ext y
  rw [bernoulliStdScoreP_apply, binomialScoreFun_apply, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- For $n > 0$, the standardized Binomial score `bernoulliStdScoreP n` belongs to the space
$\mathcal{G}$ of generalized estimators on $(0, 1)$. -/
theorem bernoulliStdScoreP_isGenEstimator {n : ℕ} (hn : 0 < n) :
    IsGenEstimator (binomialRealMeasure n) (Set.Ioo 0 1)
      (binomialScoreFun n) (bernoulliStdScoreP n) := by
  rw [isGenEstimator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p _
    have hcont : Continuous (bernoulliStdScoreP n p) := by
      rw [show bernoulliStdScoreP n p =
          fun y ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((y - n * p) / √(p * (1 - p))) from
        funext (bernoulliStdScoreP_apply n p)]
      fun_prop
    exact hcont.measurable
  · intro p hp
    have : IsProbabilityMeasure (binomialRealMeasure n p) :=
      isProbabilityMeasure_binomialRealMeasure ⟨hp.1.le, hp.2.le⟩
    rw [show bernoulliStdScoreP n p =
        stdGenEstimator (binomialRealMeasure n) (binomialScoreFun n) p from
      funext fun y ↦ (stdGenEstimator_binomialScoreFun hn hp y).symm]
    refine integral_stdGenEstimator ?_
    rw [integral_congr_ae (coeFn_binomialScore n p).symm]
    exact (hasScoreAt_binomialRealMeasure hn hp).integral_eq_zero
  · intro p _
    exact memLp_binomialRealMeasure n p _
  · intro y p hp
    exact (hasDerivAt_bernoulliStdScoreP n hp y).differentiableAt.differentiableWithinAt
  · intro p hp
    have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    have hprod : 0 < p * (1 - p) := mul_pos hp.1 h1p
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [integral_deriv_bernoulliStdScoreP hn hp, neg_neg]
    have hexp_sq : ∫ y, (y - (n : ℝ) * p) ^ 2 ∂(binomialRealMeasure n p) = n * p * (1 - p) := by
      have hveq : ProbabilityTheory.variance (fun y : ℝ ↦ y) (binomialRealMeasure n p) =
          ∫ y, (y - ∫ z, z ∂(binomialRealMeasure n p)) ^ 2 ∂(binomialRealMeasure n p) :=
        variance_eq_integral measurable_id'.aemeasurable
      rw [variance_binomialRealMeasure_id hp_icc, integral_binomialRealMeasure_id hp_icc] at hveq
      exact hveq.symm
    rw [bernoulliStdScoreP_mul_score_eq, integral_const_mul, hexp_sq,
      Real.sqrt_div hn_pos.le (p * (1 - p)), natCast_rpow_neg_half hn]
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hnsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    set s : ℝ := √(p * (1 - p))
    have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
    calc √(n : ℝ) / s
        = (√(n : ℝ))⁻¹ * (p * (1 - p))⁻¹ * s⁻¹ * (√(n : ℝ) ^ 2 * p * (1 - p)) := by
            field_simp [hp.1.ne', h1p.ne', hs_ne, hsn]
      _ = (√(n : ℝ))⁻¹ * (p * (1 - p))⁻¹ * s⁻¹ * (n * p * (1 - p)) := by rw [← hnsq]
  · intro p hp
    have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [bernoulliStdScoreP_mul_score_eq]
    exact integral_nonneg fun y ↦ mul_nonneg
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hn_pos.le _) (inv_nonneg.mpr hprod.le))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) (sq_nonneg _)

/-- For $n > 0$, the standardized Binomial score `bernoulliStdScoreTheta n` belongs to the space
$\mathcal{G}$ of generalized estimators in the canonical log-odds parameterization on
$\mathbb{R}$. -/
theorem bernoulliStdScoreTheta_isGenEstimator {n : ℕ} (hn : 0 < n) :
    IsGenEstimator (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) Set.univ
      (fun s y ↦ y - n * pOfLogOdds s) (bernoulliStdScoreTheta n) := by
  have hP := bernoulliStdScoreP_isGenEstimator hn
  rw [isGenEstimator_iff] at hP
  rw [isGenEstimator_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ _
    exact hP.1 (pOfLogOdds θ) (pOfLogOdds_mem_Ioo θ)
  · intro θ _
    exact hP.2.1 (pOfLogOdds θ) (pOfLogOdds_mem_Ioo θ)
  · intro θ _
    exact memLp_binomialRealMeasure n (pOfLogOdds θ) _
  · intro y θ _
    exact (hasDerivAt_bernoulliStdScoreTheta n θ y).differentiableAt.differentiableWithinAt
  · intro θ _
    have hp : pOfLogOdds θ ∈ Set.Ioo (0 : ℝ) 1 := pOfLogOdds_mem_Ioo θ
    have h1p : 0 < 1 - pOfLogOdds θ := sub_pos.mpr hp.2
    have hprod : 0 < pOfLogOdds θ * (1 - pOfLogOdds θ) := mul_pos hp.1 h1p
    have hs : √(pOfLogOdds θ * (1 - pOfLogOdds θ)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
    have hderiv_pt : ∀ y : ℝ, deriv (fun s ↦ bernoulliStdScoreTheta n s y) θ =
        (pOfLogOdds θ * (1 - pOfLogOdds θ)) *
          deriv (fun q ↦ bernoulliStdScoreP n q y) (pOfLogOdds θ) := fun y ↦ by
      rw [(hasDerivAt_bernoulliStdScoreTheta n θ y).deriv,
        (hasDerivAt_bernoulliStdScoreP n hp y).deriv]
      field_simp [hp.1.ne', h1p.ne', hs]
    have hmul_pt : ∀ y : ℝ, bernoulliStdScoreTheta n θ y * (y - n * pOfLogOdds θ) =
        (pOfLogOdds θ * (1 - pOfLogOdds θ)) *
          (bernoulliStdScoreP n (pOfLogOdds θ) y * binomialScoreFun n (pOfLogOdds θ) y) :=
      fun y ↦ by
        rw [bernoulliStdScoreTheta_apply, binomialScoreFun_apply]
        field_simp [hp.1.ne', h1p.ne']
    simp_rw [hderiv_pt, hmul_pt]
    rw [integral_const_mul, integral_const_mul, ← mul_neg, hP.2.2.2.2.1 (pOfLogOdds θ) hp]
  · intro θ _
    have hp : pOfLogOdds θ ∈ Set.Ioo (0 : ℝ) 1 := pOfLogOdds_mem_Ioo θ
    have h1p : 0 < 1 - pOfLogOdds θ := sub_pos.mpr hp.2
    have hprod : 0 < pOfLogOdds θ * (1 - pOfLogOdds θ) := mul_pos hp.1 h1p
    have hmul_pt : ∀ y : ℝ, bernoulliStdScoreTheta n θ y * (y - n * pOfLogOdds θ) =
        (pOfLogOdds θ * (1 - pOfLogOdds θ)) *
          (bernoulliStdScoreP n (pOfLogOdds θ) y * binomialScoreFun n (pOfLogOdds θ) y) :=
      fun y ↦ by
        rw [bernoulliStdScoreTheta_apply, binomialScoreFun_apply]
        field_simp [hp.1.ne', h1p.ne']
    simp_rw [hmul_pt]
    rw [integral_const_mul]
    exact mul_nonneg hprod.le (hP.2.2.2.2.2 (pOfLogOdds θ) hp)

/-- Squared slope of `bernoulliStdScoreP n` at $p \in (0, 1)$:
$\Lambda(\hat{s}_P)(p) = \frac{n}{p(1 - p)}$. -/
theorem genEstimatorLambda_bernoulliStdScoreP {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.genEstimatorLambda (binomialRealMeasure n) (bernoulliStdScoreP n) p =
      n / (p * (1 - p)) := by
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure ⟨hp.1.le, hp.2.le⟩
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hvar_score :
      0 < ProbabilityTheory.variance (binomialScoreFun n p) (binomialRealMeasure n p) := by
    rw [variance_binomialScoreFun hn hp]
    exact div_pos hn_pos hprod
  have hvar :
      ProbabilityTheory.variance (bernoulliStdScoreP n p) (binomialRealMeasure n p) = 1 := by
    rw [show bernoulliStdScoreP n p =
        stdGenEstimator (binomialRealMeasure n) (binomialScoreFun n) p from
      funext fun y ↦ (stdGenEstimator_binomialScoreFun hn hp y).symm]
    exact variance_stdGenEstimator hvar_score
  rw [InformationTheory.genEstimatorLambda_def, hvar, div_one,
    integral_deriv_bernoulliStdScoreP hn hp, neg_sq,
    Real.sq_sqrt (div_pos hn_pos hprod).le]

/-- Equality of `genEstimatorLambda (binomialRealMeasure n) (bernoulliStdScoreP n) p` with the
Fisher information $I_P(p)$ for $n > 0$ and $p \in (0, 1)$. -/
theorem genEstimatorLambda_bernoulliStdScoreP_eq_fisherInfo {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.genEstimatorLambda (binomialRealMeasure n) (bernoulliStdScoreP n) p =
      (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal := by
  rw [genEstimatorLambda_bernoulliStdScoreP hn hp, toReal_fisherInfo_binomialRealMeasure hn hp]

/-- Unit generalized $\Lambda$-efficiency of `bernoulliStdScoreP n` on $(0, 1)$. -/
theorem genEstimatorLambdaEff_bernoulliStdScoreP {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.genEstimatorLambdaEff
      (binomialRealMeasure n) (bernoulliStdScoreP n) p = 1 := by
  have hfi : (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal ≠ 0 :=
    (fisherInfo_binomialRealMeasure_pos hn hp).ne'
  rw [InformationTheory.genEstimatorLambdaEff_def,
    genEstimatorLambda_bernoulliStdScoreP_eq_fisherInfo hn hp, div_self hfi]

/-- Squared slope of `bernoulliStdScoreTheta n` in the log-odds parameterization:
$\Lambda(\hat{s}_\Theta)(\theta) = n p_\Theta(\theta)(1 - p_\Theta(\theta))$. -/
theorem genEstimatorLambda_bernoulliStdScoreTheta {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    InformationTheory.genEstimatorLambda
      (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (bernoulliStdScoreTheta n) θ =
      n * pOfLogOdds θ * (1 - pOfLogOdds θ) := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hten : InformationTheory.genEstimatorLambda
      (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (bernoulliStdScoreTheta n) θ =
      (pOfLogOdds θ * (1 - pOfLogOdds θ)) ^ 2 *
        InformationTheory.genEstimatorLambda
          (binomialRealMeasure n) (bernoulliStdScoreP n) (pOfLogOdds θ) :=
    genEstimatorLambda_reparam_tensor rfl
      (Eventually.of_forall fun s y ↦ bernoulliStdScoreTheta_apply n s y)
      (hasDerivAt_pOfLogOdds θ)
      (fun y ↦ (hasDerivAt_bernoulliStdScoreP n hp y).differentiableAt)
  rw [hten, genEstimatorLambda_bernoulliStdScoreP hn hp]
  have hden : pOfLogOdds θ * (1 - pOfLogOdds θ) ≠ 0 :=
    (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
  field_simp [hden]

/-- Equality of `genEstimatorLambda` of `bernoulliStdScoreTheta n` with the log-odds Fisher
information $I_\Theta(\theta) = n p_\Theta(\theta)(1 - p_\Theta(\theta))$. -/
theorem genEstimatorLambda_bernoulliStdScoreTheta_eq_fisherInfo {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    InformationTheory.genEstimatorLambda
      (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (bernoulliStdScoreTheta n) θ =
      (InformationTheory.fisherInfo (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ).toReal := by
  rw [genEstimatorLambda_bernoulliStdScoreTheta hn θ, toReal_fisherInfo_binomialLogOddsMeasure hn θ]

/-- Unit generalized $\Lambda$-efficiency of `bernoulliStdScoreTheta n` in the log-odds
parameterization for $n > 0$ and every $\theta \in \mathbb{R}$. -/
theorem genEstimatorLambdaEff_bernoulliStdScoreTheta {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    InformationTheory.genEstimatorLambdaEff
      (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (bernoulliStdScoreTheta n) θ = 1 := by
  have hfi :
      (InformationTheory.fisherInfo
        (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ).toReal ≠ 0 :=
    (fisherInfo_binomialLogOddsMeasure_pos hn θ).ne'
  rw [InformationTheory.genEstimatorLambdaEff_def,
    genEstimatorLambda_bernoulliStdScoreTheta_eq_fisherInfo hn θ, div_self hfi]

/-- At $\theta = 0$ ($p = 1 / 2$), the derivative
$\partial_\theta \hat{s}_\Theta(\theta; y)\big|_{\theta = 0}$ is identically $-\sqrt{n / 4}$ for
every $y \in \mathbb{R}$. -/
theorem deriv_bernoulliStdScoreTheta_zero (n : ℕ) (y : ℝ) :
    deriv (fun s ↦ bernoulliStdScoreTheta n s y) 0 = -√((n : ℝ) / 4) := by
  have hp0 : pOfLogOdds 0 = 1 / 2 := by rw [pOfLogOdds_def, Real.exp_zero]; norm_num
  rw [(hasDerivAt_bernoulliStdScoreTheta n 0 y).deriv, hp0]
  have hden : 2 * √((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hden]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hnsq : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [natCast_rpow_neg_half hn, Real.sqrt_div hn_pos.le 4, h4]
    calc (√(n : ℝ))⁻¹ * (((2 * (1 / 2 : ℝ) - 1) * y - n * (1 / 2)) / 1)
        = (√(n : ℝ))⁻¹ * (-(√(n : ℝ) ^ 2 / 2)) := by rw [← hnsq]; ring
      _ = -(√(n : ℝ) / 2) := by field_simp [hsn]

/-- Mean slope of $\hat{s}_\Theta$ at $\theta = 0$ ($p = 1 / 2$):
$\mathbb{E}_{1/2}[\partial_\theta \hat{s}_\Theta(\theta; Y)\big|_{\theta = 0}] = -\sqrt{n / 4}$,
whose square equals $\Lambda(\hat{s}_\Theta)(0) = n / 4$. -/
theorem integral_deriv_bernoulliStdScoreTheta_zero (n : ℕ) :
    ∫ y, deriv (fun s ↦ bernoulliStdScoreTheta n s y) 0 ∂(binomialRealMeasure n (1 / 2)) =
      -√((n : ℝ) / 4) := by
  have : IsProbabilityMeasure (binomialRealMeasure n (1 / 2)) :=
    isProbabilityMeasure_binomialRealMeasure ⟨by norm_num, by norm_num⟩
  simp_rw [deriv_bernoulliStdScoreTheta_zero n]
  rw [integral_const, probReal_univ, one_smul]

end BernoulliFamily

/-! ### Section 7.1.1 & 7.1.2: Binomial MLE, Extended MLE, and UMVUE $\Lambda$-Efficiencies -/

section BernoulliMLEAndUMVUE

/-- Score root characterization in the probability parameterization: for $n > 0$ and $p \in (0, 1)$,
$\hat{s}_P(p; y) = 0 \iff p = y / n$. -/
theorem bernoulliMLE_root_iff {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (y : ℝ) :
    bernoulliStdScoreP n p y = 0 ↔ p = y / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hc_pos : 0 < (n : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
  have hs_pos : 0 < √(p * (1 - p)) := Real.sqrt_pos.mpr hprod
  rw [bernoulliStdScoreP_apply, mul_eq_zero, or_iff_right hc_pos.ne',
    div_eq_zero_iff, or_iff_left hs_pos.ne', sub_eq_zero]
  constructor
  · intro h; field_simp [hn_pos.ne']; linarith
  · intro h; rw [h]; field_simp [hn_pos.ne']

/-- Score root characterization in the log-odds parameterization: for $n > 0$ and $0 < y < n$,
$\hat{s}_\Theta(\theta; y) = 0 \iff \theta = \log((y / n) / (1 - y / n))$. -/
theorem bernoulliThetaMLE_root_iff {n : ℕ} (hn : 0 < n) (θ : ℝ)
    {y : ℝ} (hy0 : 0 < y) (hyn : y < n) :
    bernoulliStdScoreTheta n θ y = 0 ↔ θ = logOddsOfP (y / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hyp : y / n ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hy0 hn_pos, (div_lt_one hn_pos).mpr hyn⟩
  rw [bernoulliStdScoreTheta_apply, bernoulliMLE_root_iff hn (pOfLogOdds_mem_Ioo θ) y]
  constructor
  · intro h; have hlog := congrArg logOddsOfP h; rwa [logOddsOfP_pOfLogOdds θ] at hlog
  · intro h; rw [h, pOfLogOdds_logOddsOfP hyp]

/-- Existence and uniqueness of the MLE $\hat{p} = y / n$ for interior observations
$0 < y < n$. -/
theorem bernoulliMLE_existsUnique_of_interior {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy0 : 0 < y) (hyn : y < n) :
    ∃! p ∈ Set.Ioo (0 : ℝ) 1,
      IsInducedPointEstimate (Set.Ioo 0 1) (bernoulliStdScoreP n) p y := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hyp : y / n ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hy0 hn_pos, (div_lt_one hn_pos).mpr hyn⟩
  simp only [isInducedPointEstimate_iff]
  refine ⟨y / n, ⟨hyp, hyp, (bernoulliMLE_root_iff hn hyp y).mpr rfl⟩, ?_⟩
  rintro p ⟨hp, _, hroot⟩
  exact (bernoulliMLE_root_iff hn hp y).mp hroot

/-- Existence and uniqueness of the MLE $\hat{\theta} = \theta(y / n)$ in the log-odds chart
for interior observations $0 < y < n$. -/
theorem bernoulliThetaMLE_existsUnique_of_interior {n : ℕ} (hn : 0 < n)
    {y : ℝ} (hy0 : 0 < y) (hyn : y < n) :
    ∃! θ : ℝ, IsInducedPointEstimate Set.univ (bernoulliStdScoreTheta n) θ y := by
  simp only [isInducedPointEstimate_iff]
  refine ⟨logOddsOfP (y / n), ⟨Set.mem_univ _, (bernoulliThetaMLE_root_iff hn _ hy0 hyn).mpr rfl⟩,
    ?_⟩
  rintro θ ⟨_, hroot⟩
  exact (bernoulliThetaMLE_root_iff hn θ hy0 hyn).mp hroot

/-- Chart invariance of the interior Binomial MLE point: for $n > 0$ and $0 < y < n$, the
log-odds MLE $\hat{\theta} = \theta(y / n)$ and the probability MLE $\hat{p} = y / n$ map to
the same model point in $M = (0, 1)$. -/
theorem bernoulliMLE_chart_coordInv_eq {n : ℕ} (hn : 0 < n) {y : ℝ} (hy0 : 0 < y) (hyn : y < n) :
    (bernoulliThetaChart n).coordInv (logOddsOfP (y / n)) =
      (bernoulliPChart n).coordInv (y / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hyp : y / n ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hy0 hn_pos, (div_lt_one hn_pos).mpr hyn⟩
  apply Subtype.ext
  rw [bernoulliThetaChart_coordInv]
  change pOfLogOdds (logOddsOfP (y / n)) =
    (if hp : y / n ∈ Set.Ioo (0 : ℝ) 1 then (⟨y / n, hp⟩ : Set.Ioo (0 : ℝ) 1)
      else ⟨1 / 2, by norm_num, by norm_num⟩).1
  split_ifs
  exact pOfLogOdds_logOddsOfP hyp

/-- Non-existence of interior MLEs at boundary observations $y = 0$ or $y = n$ in both the $p$
and $\theta$ parameterizations, even though the standardized scores $\hat{s}_P(p; y)$ and
$\hat{s}_\Theta(\theta; y)$ exist and are nonzero everywhere. -/
theorem bernoulliMLE_not_exists_boundary {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : y = 0 ∨ y = n) :
    (∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ¬ IsInducedPointEstimate (Set.Ioo 0 1) (bernoulliStdScoreP n) p y) ∧
    ∀ θ : ℝ, bernoulliStdScoreTheta n θ y ≠ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnot_mem : y / n ∉ Set.Ioo (0 : ℝ) 1 := by
    rcases hy with rfl | rfl
    · simp
    · rw [div_self hn_pos.ne']; simp
  simp only [isInducedPointEstimate_iff]
  refine ⟨fun p hp ⟨_, hroot⟩ ↦ ?_, fun θ hroot ↦ ?_⟩
  · exact hnot_mem ((bernoulliMLE_root_iff hn hp y).mp hroot ▸ hp)
  · have hp := pOfLogOdds_mem_Ioo θ
    rw [bernoulliStdScoreTheta_apply, bernoulliMLE_root_iff hn hp y] at hroot
    exact hnot_mem (hroot ▸ hp)

/-- Existence and uniqueness of the MLE in both the $p$-chart ($\hat{p} = k / n$) and the
log-odds chart ($\hat{\theta} = \theta(k / n)$) for interior integer counts $0 < k < n$. -/
theorem bernoulliMLE_existsUnique_nat {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (∃! p ∈ Set.Ioo (0 : ℝ) 1,
      IsInducedPointEstimate (Set.Ioo 0 1) (bernoulliStdScoreP n) p k) ∧
    (∃! θ : ℝ, IsInducedPointEstimate Set.univ (bernoulliStdScoreTheta n) θ k) :=
  ⟨bernoulliMLE_existsUnique_of_interior (by omega) (Nat.cast_pos.mpr hk0) (Nat.cast_lt.mpr hkn),
    bernoulliThetaMLE_existsUnique_of_interior (by omega) (Nat.cast_pos.mpr hk0)
      (Nat.cast_lt.mpr hkn)⟩

/-- Extended log-odds Binomial maximum likelihood estimator $\tilde{\theta}(y)$ taking values
in $[-\infty, +\infty]$ (`EReal`), sending $0 \mapsto -\infty$, $n \mapsto +\infty$ (when
$n > 0$), and $y \mapsto \log((y / n) / (1 - y / n))$ otherwise. -/
@[expose] noncomputable def extendedBernoulliThetaMLE (n : ℕ) (y : ℝ) : EReal :=
  if y = 0 then ⊥ else if y = (n : ℝ) then ⊤ else ((logOddsOfP (y / n) : ℝ) : EReal)

/-- Definitional unfolding of `extendedBernoulliThetaMLE`. -/
lemma extendedBernoulliThetaMLE_def (n : ℕ) (y : ℝ) :
    extendedBernoulliThetaMLE n y =
      if y = 0 then ⊥ else if y = (n : ℝ) then ⊤ else ((logOddsOfP (y / n) : ℝ) : EReal) :=
  rfl

/-- Pointwise evaluation of `extendedBernoulliThetaMLE`. -/
@[simp, grind =] theorem extendedBernoulliThetaMLE_apply (n : ℕ) (y : ℝ) :
    extendedBernoulliThetaMLE n y =
      if y = 0 then ⊥ else if y = (n : ℝ) then ⊤ else ((logOddsOfP (y / n) : ℝ) : EReal) :=
  rfl

private lemma extendedBernoulliThetaMLE_nat {n : ℕ} (hn : 0 < n) :
    extendedBernoulliThetaMLE n (n : ℝ) = ⊤ := by
  rw [extendedBernoulliThetaMLE_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.cast_pos.mpr hn).ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]

/-- Boundary divergence $\lim_{y \to 0^+} \theta(y / n) = -\infty$ for $n > 0$. -/
theorem tendsto_logOddsOfP_div_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (fun y : ℝ ↦ logOddsOfP (y / n)) (𝓝[>] 0) atBot := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun y : ℝ ↦ y / n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_div] using hid.div_const (n : ℝ)
  have hden : Tendsto (fun y : ℝ ↦ 1 - y / n) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Pi.sub_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnum
  have hlim : Tendsto (fun y : ℝ ↦ (y / n) / (1 - y / n)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero
  have hmem : ∀ᶠ (y : ℝ) in 𝓝[>] 0, (y / n) / (1 - y / n) ∈ Set.Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsGT hn_pos] with y hy
    exact div_pos (div_pos hy.1 hn_pos) (sub_pos.mpr ((div_lt_one hn_pos).mpr hy.2))
  simp_rw [logOddsOfP_def]
  exact Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, hmem⟩)

/-- Boundary divergence $\lim_{y \to n^-} \theta(y / n) = +\infty$ for $n > 0$. -/
theorem tendsto_logOddsOfP_div_nat {n : ℕ} (hn : 0 < n) :
    Tendsto (fun y : ℝ ↦ logOddsOfP (y / n)) (𝓝[<] (n : ℝ)) atTop := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hid : Tendsto (fun y : ℝ ↦ y) (𝓝[<] (n : ℝ)) (𝓝 (n : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hnum : Tendsto (fun y : ℝ ↦ y / n) (𝓝[<] (n : ℝ)) (𝓝 1) := by
    simpa only [div_self hn_pos.ne'] using hid.div_const (n : ℝ)
  have hsub_lim : Tendsto (fun y : ℝ ↦ 1 - y / n) (𝓝[<] (n : ℝ)) (𝓝 0) := by
    simpa only [Pi.sub_def, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hnum
  have hsub_mem : ∀ᶠ (y : ℝ) in 𝓝[<] (n : ℝ), 1 - y / n ∈ Set.Ioi 0 := by
    filter_upwards [Ioo_mem_nhdsLT hn_pos] with y hy
    exact sub_pos.mpr ((div_lt_one hn_pos).mpr hy.2)
  have hinv : Tendsto (fun y : ℝ ↦ (1 - y / n)⁻¹) (𝓝[<] (n : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hsub_lim, hsub_mem⟩)
  have hratio : Tendsto (fun y : ℝ ↦ (y / n) / (1 - y / n)) (𝓝[<] (n : ℝ)) atTop := by
    simp_rw [div_eq_mul_inv]
    exact Tendsto.pos_mul_atTop zero_lt_one hnum hinv
  simp_rw [logOddsOfP_def]
  exact Real.tendsto_log_atTop.comp hratio

/-- Squared extended-real magnitude of `extendedBernoulliThetaMLE n y`: it equals $\top$ at
$y \in \{0, n\}$ and `ENNReal.ofReal (logOddsOfP (y / n) ^ 2)` otherwise. -/
theorem extendedBernoulliThetaMLE_abs_sq (n : ℕ) (y : ℝ) :
    (extendedBernoulliThetaMLE n y).abs ^ 2 =
      if y = 0 ∨ y = (n : ℝ) then (⊤ : ℝ≥0∞) else ENNReal.ofReal (logOddsOfP (y / n) ^ 2) := by
  by_cases h0 : y = 0
  · rw [extendedBernoulliThetaMLE_apply, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl h0) h), EReal.abs_bot]
    simp
  · by_cases hn : y = (n : ℝ)
    · rw [extendedBernoulliThetaMLE_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hn) h), EReal.abs_top]
      simp
    · have hnot : ¬(y = 0 ∨ y = (n : ℝ)) := by tauto
      rw [extendedBernoulliThetaMLE_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hn), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
        EReal.abs_def, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Infinite second moment $\mathbb{E}_p[\tilde{\theta}(Y)^2] = +\infty$ of the extended
log-odds MLE for $n > 0$ and every interior parameter $p \in (0, 1)$, because the boundary
points $y \in \{0, n\}$ carry positive probability mass $(1 - p)^n > 0$ and $p^n > 0$. -/
theorem extendedBernoulliThetaMLE_infinite_secondMoment {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫⁻ y, (if y = 0 ∨ y = (n : ℝ) then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (logOddsOfP (y / n) ^ 2)) ∂(binomialRealMeasure n p) = ⊤ := by
  let F : ℝ → ℝ≥0∞ := fun y ↦
    if y = 0 ∨ y = (n : ℝ) then (⊤ : ℝ≥0∞) else ENNReal.ofReal (logOddsOfP (y / n) ^ 2)
  change ∫⁻ y, F y ∂(binomialRealMeasure n p) = ⊤
  have hle : ∫⁻ y in {(n : ℝ)}, F y ∂(binomialRealMeasure n p) ≤
      ∫⁻ y, F y ∂(binomialRealMeasure n p) :=
    setLIntegral_le_lintegral {(n : ℝ)} F
  rw [lintegral_singleton F (n : ℝ)] at hle
  have hFn : F (n : ℝ) = ⊤ := by
    dsimp only [F]
    rw [← extendedBernoulliThetaMLE_abs_sq n (n : ℝ), extendedBernoulliThetaMLE_nat hn,
      EReal.abs_top]
    simp
  have hmass_eq : binomialRealMeasure n p {(n : ℝ)} = ENNReal.ofReal (p ^ n) := by
    rw [binomialRealMeasure_singleton n n ⟨hp.1.le, hp.2.le⟩, Nat.choose_self, Nat.cast_one,
      one_mul, Nat.sub_self, pow_zero, mul_one]
  have hmass_ne : binomialRealMeasure n p {(n : ℝ)} ≠ 0 := by
    rw [hmass_eq]
    exact (ENNReal.ofReal_pos.mpr (pow_pos hp.1 n)).ne'
  have htop : F (n : ℝ) * binomialRealMeasure n p {(n : ℝ)} = ⊤ := by
    rw [hFn]
    exact ENNReal.top_mul hmass_ne
  exact top_unique (htop ▸ hle)

/-- Infinite second moment $\int \lvert \tilde{\theta}(y) \rvert^2 \, d\mathrm{Bin}(n, p)(y) =
\top$ expressed directly via `extendedBernoulliThetaMLE n` for $n > 0$ and $p \in (0, 1)$. -/
theorem lintegral_extendedBernoulliThetaMLE_sq {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    ∫⁻ y, (extendedBernoulliThetaMLE n y).abs ^ 2 ∂(binomialRealMeasure n p) = ⊤ := by
  simp_rw [extendedBernoulliThetaMLE_abs_sq n]
  exact extendedBernoulliThetaMLE_infinite_secondMoment hn hp

/-- Extended Binomial maximum likelihood estimator $\tilde{p}(y) = y / n$ on $\mathbb{R}$. -/
@[expose] noncomputable def extendedBernoulliMLE (n : ℕ) (y : ℝ) : ℝ := y / n

/-- Definitional unfolding of `extendedBernoulliMLE`. -/
lemma extendedBernoulliMLE_def (n : ℕ) (y : ℝ) : extendedBernoulliMLE n y = y / n := rfl

/-- Pointwise evaluation of `extendedBernoulliMLE`. -/
@[simp, grind =] theorem extendedBernoulliMLE_apply (n : ℕ) (y : ℝ) :
    extendedBernoulliMLE n y = y / n := rfl

/-- Unbiasedness of the extended Binomial MLE $\tilde{p} = y / n$ for $n > 0$ and
$p \in [0, 1]$. -/
theorem integral_extendedBernoulliMLE {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, extendedBernoulliMLE n y ∂(binomialRealMeasure n p) = p := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp_rw [extendedBernoulliMLE_apply]
  rw [integral_div, integral_binomialRealMeasure_id hp, mul_div_cancel_left₀ p hn_ne]

/-- Exact finite variance $\mathrm{Var}_p(\tilde{p}) = p(1 - p) / n$ of the extended Binomial MLE
for $n > 0$ and $p \in [0, 1]$. -/
theorem variance_extendedBernoulliMLE {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance (extendedBernoulliMLE n) (binomialRealMeasure n p) =
      p * (1 - p) / n := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [show extendedBernoulliMLE n = fun y : ℝ ↦ (n : ℝ)⁻¹ * y from
      funext fun y ↦ by rw [extendedBernoulliMLE_apply, div_eq_inv_mul],
    variance_const_mul, variance_binomialRealMeasure_id hp]
  field_simp [hn_ne]

/-- Unit $\Lambda$-efficiency of the extended Binomial MLE $\tilde{p} = y / n$ on $(0, 1)$. -/
theorem pointEstimatorLambdaEff_extendedBernoulliMLE {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (extendedBernoulliMLE n) p = 1 := by
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hunb : ∀ᶠ s in 𝓝 p,
      ∫ y, extendedBernoulliMLE n y ∂(binomialRealMeasure n s) = s := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with s hs
    exact integral_extendedBernoulliMLE hn ⟨hs.1.le, hs.2.le⟩
  rw [InformationTheory.pointEstimatorLambdaEff_def,
    InformationTheory.pointEstimatorLambda_of_unbiased hunb,
    variance_extendedBernoulliMLE hn ⟨hp.1.le, hp.2.le⟩,
    toReal_fisherInfo_binomialRealMeasure hn hp, inv_div,
    div_self (div_pos hn_pos hprod).ne']

/-- Unbiasedness of the UMVUE $\tilde{\xi}(y) = \frac{y(y - 1)}{n(n - 1)}$ for $\xi = p^2$
when $n \ge 2$ and $p \in [0, 1]$. -/
theorem integral_umvueSq {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, (y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1))) ∂(binomialRealMeasure n p) = p ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by nlinarith
  rw [integral_div, integral_binomialRealMeasure_fallingTwo hp, mul_div_cancel_left₀ _ hden]

/-- Exact expectation $\mathbb{E}_p[(y / n)^2] = \frac{p(1 - p)}{n} + p^2$ of the squared
sample proportion for $n > 0$ and $p \in [0, 1]$. -/
theorem integral_samplePropSq {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, (y / n) ^ 2 ∂(binomialRealMeasure n p) = p * (1 - p) / n + p ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [show (fun y : ℝ ↦ (y / n) ^ 2) = fun y : ℝ ↦ (n : ℝ)⁻¹ ^ 2 * y ^ 2 from
      funext fun y ↦ by ring,
    integral_const_mul, integral_binomialRealMeasure_sq hp]
  field_simp [hn_ne]
  ring

private lemma deriv_integral_u1 {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ ∫ y : ℝ, y ∂(binomialRealMeasure n t)) p = n := by
  have hev : (fun t ↦ ∫ y : ℝ, y ∂(binomialRealMeasure n t)) =ᶠ[𝓝 p] fun t : ℝ ↦ (n : ℝ) * t := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact integral_binomialRealMeasure_id ⟨ht.1.le, ht.2.le⟩
  rw [hev.deriv_eq]
  exact (((hasDerivAt_id' p).const_mul (n : ℝ)).congr_deriv (mul_one _)).deriv

private lemma deriv_integral_u2 {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ ∫ y : ℝ, y * (y - 1) ∂(binomialRealMeasure n t)) p =
      2 * (n : ℝ) * ((n : ℝ) - 1) * p := by
  have hev : (fun t ↦ ∫ y : ℝ, y * (y - 1) ∂(binomialRealMeasure n t)) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact integral_binomialRealMeasure_fallingTwo ⟨ht.1.le, ht.2.le⟩
  rw [hev.deriv_eq]
  exact (((hasDerivAt_pow 2 p).const_mul ((n : ℝ) * ((n : ℝ) - 1))).congr_deriv (by ring)).deriv

private lemma deriv_integral_u3 {n : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ ∫ y : ℝ, y ^ 2 ∂(binomialRealMeasure n t)) p =
      (n : ℝ) * (1 + 2 * ((n : ℝ) - 1) * p) := by
  have hev : (fun t ↦ ∫ y : ℝ, y ^ 2 ∂(binomialRealMeasure n t)) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * t + (n : ℝ) * ((n : ℝ) - 1) * t ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact integral_binomialRealMeasure_sq ⟨ht.1.le, ht.2.le⟩
  rw [hev.deriv_eq]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) p :=
    ((hasDerivAt_id' p).const_mul (n : ℝ)).congr_deriv (mul_one _)
  have hd2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * t ^ 2)
      (2 * (n : ℝ) * ((n : ℝ) - 1) * p) p :=
    ((hasDerivAt_pow 2 p).const_mul ((n : ℝ) * ((n : ℝ) - 1))).congr_deriv (by ring)
  exact ((hd1.fun_add hd2).congr_deriv (by ring)).deriv

/-- For $u_1(y) = y$, the standardized generalized estimator $\bar{h}_1$ associated with
$h_1(p, y) = y - \mathbb{E}_p[y] = y - n p$ coincides with the standardized Binomial score
$\hat{s}_P(p, y)$ for all $n > 0$ and $p \in (0, 1)$. -/
theorem stdGenEstimator_pointToGen_u1 {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (y : ℝ) :
    stdGenEstimator (binomialRealMeasure n)
      (pointToGen (binomialRealMeasure n) (fun z : ℝ ↦ z)) p y =
      bernoulliStdScoreP n p y := by
  have hp_icc : p ∈ Set.Icc 0 1 := ⟨hp.1.le, hp.2.le⟩
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure hp_icc
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprod : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
  rw [stdGenEstimator_apply, variance_pointToGen measurable_id'.aestronglyMeasurable,
    variance_binomialRealMeasure_id hp_icc, pointToGen_apply, meanFunc_apply,
    integral_binomialRealMeasure_id hp_icc, bernoulliStdScoreP_apply,
    natCast_rpow_neg_half hn, mul_assoc (n : ℝ),
    Real.sqrt_mul hn_pos.le (p * (1 - p))]
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hs_ne : √(p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  field_simp [hsn, hs_ne]

/-- For $u_1(y) = y$ in the log-odds parameterization, the standardized generalized estimator
$\bar{h}_1(\theta, y)$ associated with $h_1(\theta, y) = y - \mathbb{E}_\theta[y]$ coincides
with the standardized Binomial score $\hat{s}_\Theta(\theta, y)$ for all $n > 0$ and
$\theta \in \mathbb{R}$. -/
theorem stdGenEstimator_pointToGen_u1_theta {n : ℕ} (hn : 0 < n) (θ y : ℝ) :
    stdGenEstimator (fun s ↦ binomialRealMeasure n (pOfLogOdds s))
      (pointToGen (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (fun z : ℝ ↦ z)) θ y =
      bernoulliStdScoreTheta n θ y := by
  have hpt :
      pointToGen (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) (fun z : ℝ ↦ z) θ =
        pointToGen (binomialRealMeasure n) (fun z : ℝ ↦ z) (pOfLogOdds θ) := by
    ext z
    simp only [pointToGen_apply, meanFunc_apply]
  rw [stdGenEstimator_apply, hpt, ← stdGenEstimator_apply,
    stdGenEstimator_pointToGen_u1 hn (pOfLogOdds_mem_Ioo θ) y, bernoulliStdScoreTheta_apply]

/-- Squared slope $\Lambda_{u_1}(p) = \frac{n}{p(1 - p)}$ for $u_1(y) = y$. -/
theorem pointEstimatorLambda_u1 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambda (binomialRealMeasure n) (fun y : ℝ ↦ y) p =
      n / (p * (1 - p)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  rw [InformationTheory.pointEstimatorLambda_def, deriv_integral_u1 hp,
    variance_binomialRealMeasure_id ⟨hp.1.le, hp.2.le⟩]
  field_simp [hn0]

/-- Unit $\Lambda$-efficiency of $u_1(y) = y$ for $n \ge 2$ and $p \in (0, 1)$. -/
theorem pointEstimatorLambdaEff_u1 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n) (fun y : ℝ ↦ y) p = 1 := by
  have hn_pos : 0 < n := by omega
  have hfi : (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal ≠ 0 :=
    (fisherInfo_binomialRealMeasure_pos hn_pos hp).ne'
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_u1 hn hp,
    ← toReal_fisherInfo_binomialRealMeasure hn_pos hp, div_self hfi]

/-- Exact squared slope $\Lambda_{u_2}(p) = \frac{2n(n - 1)}{(1 - p)((2n - 3)p + 1)}$ for
$u_2(y) = y(y - 1)$, $n \ge 2$, and $p \in (0, 1)$. -/
theorem pointEstimatorLambda_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambda (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p =
      2 * n * (n - 1) / ((1 - p) * ((2 * n - 3) * p + 1)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : (2 * (n : ℝ) - 3) * p + 1 ≠ 0 := by nlinarith [hp.1]
  rw [InformationTheory.pointEstimatorLambda_def, deriv_integral_u2 hp,
    variance_binomialRealMeasure_fallingTwo ⟨hp.1.le, hp.2.le⟩]
  field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 1 ≠ 0 by linarith,
    hp.1.ne', (sub_pos.mpr hp.2).ne', hlin]

/-- Exact $\Lambda$-efficiency $\mathrm{Eff}^\Lambda_{u_2}(p) = \frac{2(n - 1)p}{(2n - 3)p + 1}$
for $u_2(y) = y(y - 1)$, $n \ge 2$, and $p \in (0, 1)$. -/
theorem pointEstimatorLambdaEff_u2 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p =
      2 * (n - 1) * p / ((2 * n - 3) * p + 1) := by
  have hn_pos : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlin : (2 * (n : ℝ) - 3) * p + 1 ≠ 0 := by nlinarith [hp.1]
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_u2 hn hp,
    toReal_fisherInfo_binomialRealMeasure hn_pos hp]
  field_simp [show (n : ℝ) ≠ 0 by linarith, hp.1.ne', (sub_pos.mpr hp.2).ne', hlin]

/-- Scale invariance of $\Lambda$-efficiency identifying the UMVUE
$\tilde{\xi}(y) = \frac{y(y - 1)}{n(n - 1)}$ with $u_2(y) = y(y - 1)$ for $n \ge 2$ and
$p \in (0, 1)$. -/
theorem pointEstimatorLambdaEff_umvueSq_eq_u2 {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1))) p =
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y * (y - 1)) p := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : ((n : ℝ) * ((n : ℝ) - 1))⁻¹ ≠ 0 := inv_ne_zero (by nlinarith)
  rw [show (fun y : ℝ ↦ y * (y - 1) / ((n : ℝ) * ((n : ℝ) - 1))) =
      fun y : ℝ ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * (y * (y - 1)) + 0 from
    funext fun y ↦ by ring]
  refine InformationTheory.pointEstimatorLambdaEff_affine hden ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact isProbabilityMeasure_binomialRealMeasure ⟨ht.1.le, ht.2.le⟩
  · exact Eventually.of_forall fun t ↦ integrable_binomialRealMeasure n t _

/-- Exact squared slope
$\Lambda_{u_3}(p) = \frac{n(1 + 2(n - 1)p)^2}{p(1 - p)(1 + 6(n - 1)p + 2(n - 1)(2n - 3)p^2)}$
for $u_3(y) = y^2$, $n \ge 2$, and $p \in (0, 1)$. -/
theorem pointEstimatorLambda_u3 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambda (binomialRealMeasure n) (fun y : ℝ ↦ y ^ 2) p =
      n * (1 + 2 * (n - 1) * p) ^ 2 /
        (p * (1 - p) * (1 + 6 * (n - 1) * p + 2 * (n - 1) * (2 * n - 3) * p ^ 2)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : 1 + 6 * ((n : ℝ) - 1) * p +
      2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 ≠ 0 := by
    have h1 : 0 < ((n : ℝ) - 1) * p := by nlinarith [hp.1]
    have h2 : 0 ≤ ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg p)
    linarith
  rw [InformationTheory.pointEstimatorLambda_def, deriv_integral_u3 hp,
    variance_binomialRealMeasure_sq ⟨hp.1.le, hp.2.le⟩]
  field_simp [show (n : ℝ) ≠ 0 by linarith, hp.1.ne', (sub_pos.mpr hp.2).ne', hpoly]

/-- Exact $\Lambda$-efficiency
$\mathrm{Eff}^\Lambda_{u_3}(p) = \frac{(1 + 2(n - 1)p)^2}{1 + 6(n - 1)p + 2(n - 1)(2n - 3)p^2}$
for $u_3(y) = y^2$, $n \ge 2$, and $p \in (0, 1)$. -/
theorem pointEstimatorLambdaEff_u3 {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n) (fun y : ℝ ↦ y ^ 2) p =
      (1 + 2 * (n - 1) * p) ^ 2 /
        (1 + 6 * (n - 1) * p + 2 * (n - 1) * (2 * n - 3) * p ^ 2) := by
  have hn_pos : 0 < n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpoly : 1 + 6 * ((n : ℝ) - 1) * p +
      2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 ≠ 0 := by
    have h1 : 0 < ((n : ℝ) - 1) * p := by nlinarith [hp.1]
    have h2 : 0 ≤ ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg p)
    linarith
  rw [InformationTheory.pointEstimatorLambdaEff_def, pointEstimatorLambda_u3 hn hp,
    toReal_fisherInfo_binomialRealMeasure hn_pos hp]
  field_simp [show (n : ℝ) ≠ 0 by linarith, hp.1.ne', (sub_pos.mpr hp.2).ne', hpoly]

/-- Scale invariance of $\Lambda$-efficiency identifying the squared sample proportion
$(y / n)^2$ with $u_3(y) = y^2$ for $n > 0$ and $p \in (0, 1)$. -/
theorem pointEstimatorLambdaEff_samplePropSq_eq_u3 {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ (y / n) ^ 2) p =
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y ^ 2) p := by
  have hn_ne : (n : ℝ)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero (Nat.cast_pos.mpr hn).ne')
  rw [show (fun y : ℝ ↦ (y / n) ^ 2) = fun y : ℝ ↦ (n : ℝ)⁻¹ ^ 2 * y ^ 2 + 0 from
    funext fun y ↦ by ring]
  refine InformationTheory.pointEstimatorLambdaEff_affine hn_ne ?_ ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    exact isProbabilityMeasure_binomialRealMeasure ⟨ht.1.le, ht.2.le⟩
  · exact Eventually.of_forall fun t ↦ integrable_binomialRealMeasure n t _

/-- Strict finite-sample $\Lambda$-efficiency ordering
$0 < \mathrm{Eff}^\Lambda(u_2) < \mathrm{Eff}^\Lambda(u_3) < \mathrm{Eff}^\Lambda(u_1) = 1$
for all $n \ge 2$ and all $p \in (0, 1)$. -/
theorem bernoulli_umvue_efficiency_ordering {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    let eff₁ := InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y) p
    let eff₂ := InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p
    let eff₃ := InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y ^ 2) p
    0 < eff₂ ∧ eff₂ < eff₃ ∧ eff₃ < eff₁ ∧ eff₁ = 1 := by
  intro eff₁ eff₂ eff₃
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : 0 < (n : ℝ) - 1 := by linarith
  have h2m_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hden2 : 0 < (2 * (n : ℝ) - 3) * p + 1 := add_pos (mul_pos h2m_pos hp.1) zero_lt_one
  have hden3 : 0 < 1 + 6 * ((n : ℝ) - 1) * p +
      2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 :=
    add_pos (add_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hm_pos) hp.1))
      (mul_pos (mul_pos (mul_pos two_pos hm_pos) h2m_pos) (sq_pos_of_pos hp.1))
  have he1 : eff₁ = 1 := pointEstimatorLambdaEff_u1 hn hp
  have he2 : eff₂ = 2 * ((n : ℝ) - 1) * p / ((2 * (n : ℝ) - 3) * p + 1) :=
    pointEstimatorLambdaEff_u2 hn hp
  have he3 : eff₃ = (1 + 2 * ((n : ℝ) - 1) * p) ^ 2 /
      (1 + 6 * ((n : ℝ) - 1) * p + 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2) :=
    pointEstimatorLambdaEff_u3 hn hp
  refine ⟨?_, ?_, ?_, he1⟩
  · rw [he2]; exact div_pos (mul_pos (mul_pos two_pos hm_pos) hp.1) hden2
  · rw [he2, he3, div_lt_div_iff₀ hden2 hden3]
    have hdiff : (1 + 2 * ((n : ℝ) - 1) * p) ^ 2 * ((2 * (n : ℝ) - 3) * p + 1) -
        2 * ((n : ℝ) - 1) * p *
          (1 + 6 * ((n : ℝ) - 1) * p + 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2) =
        (1 - p) * (1 + 4 * ((n : ℝ) - 1) * p) := by ring
    have hpos : 0 < (1 - p) * (1 + 4 * ((n : ℝ) - 1) * p) :=
      mul_pos h1p (add_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hm_pos) hp.1))
    linarith
  · rw [he1, he3, div_lt_one hden3]
    have hdiff : (1 + 6 * ((n : ℝ) - 1) * p + 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2) -
        (1 + 2 * ((n : ℝ) - 1) * p) ^ 2 =
        2 * ((n : ℝ) - 1) * p * (1 - p) := by ring
    have hpos : 0 < 2 * ((n : ℝ) - 1) * p * (1 - p) :=
      mul_pos (mul_pos (mul_pos two_pos hm_pos) hp.1) h1p
    linarith

/-- Right-hand boundary limit $\lim_{p \to 0^+} \mathrm{Eff}^\Lambda_{u_2}(p) = 0$ for
$n \ge 2$. -/
theorem tendsto_pointEstimatorLambdaEff_u2_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p ↦ InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun p ↦ InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p) =ᶠ[𝓝[>] 0]
      fun p ↦ 2 * ((n : ℝ) - 1) * p / ((2 * (n : ℝ) - 3) * p + 1) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    exact pointEstimatorLambdaEff_u2 hn hp
  rw [tendsto_congr' hev]
  have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun p : ℝ ↦ 2 * ((n : ℝ) - 1) * p) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hid.const_mul (2 * ((n : ℝ) - 1))
  have hden : Tendsto (fun p : ℝ ↦ (2 * (n : ℝ) - 3) * p + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Pi.add_def, mul_zero, zero_add] using
      (hid.const_mul (2 * (n : ℝ) - 3)).add tendsto_const_nhds
  simpa only [Pi.div_def, zero_div] using hnum.div hden one_ne_zero

/-- Left-hand boundary limit $\lim_{p \to 1^-} \mathrm{Eff}^\Lambda_{u_2}(p) = 1$ for
$n \ge 2$. -/
theorem tendsto_pointEstimatorLambdaEff_u2_one {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun p ↦ InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p) (𝓝[<] 1) (𝓝 1) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : 2 * ((n : ℝ) - 1) ≠ 0 := by linarith
  have hev : (fun p ↦ InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ y * (y - 1)) p) =ᶠ[𝓝[<] 1]
      fun p ↦ 2 * ((n : ℝ) - 1) * p / ((2 * (n : ℝ) - 3) * p + 1) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with p hp
    exact pointEstimatorLambdaEff_u2 hn hp
  rw [tendsto_congr' hev]
  have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun p : ℝ ↦ 2 * ((n : ℝ) - 1) * p)
      (𝓝[<] 1) (𝓝 (2 * ((n : ℝ) - 1))) := by
    simpa only [mul_one] using hid.const_mul (2 * ((n : ℝ) - 1))
  have hden0 : Tendsto (fun p : ℝ ↦ (2 * (n : ℝ) - 3) * p + 1)
      (𝓝[<] 1) (𝓝 ((2 * (n : ℝ) - 3) * 1 + 1)) := by
    simpa only [Pi.add_def] using (hid.const_mul (2 * (n : ℝ) - 3)).add tendsto_const_nhds
  have hden : Tendsto (fun p : ℝ ↦ (2 * (n : ℝ) - 3) * p + 1)
      (𝓝[<] 1) (𝓝 (2 * ((n : ℝ) - 1))) := by
    convert hden0 using 2
    ring
  simpa only [Pi.div_def, div_self hne] using hnum.div hden hne

/-- Numerical benchmark for $n = 10$: whenever $p \in (0, 0.17)$, using $\tilde{\xi}$ ($u_2$)
rather than $\tilde{p}$ ($u_1$) loses strictly more than $2$ observations of effective sample
size: $2 < 10(1 - \mathrm{Eff}^\Lambda_{u_2}(p))$. -/
theorem bernoulli_n10_efficiency_loss {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (17 / 100)) :
    2 < 10 * (1 - InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure 10)
      (fun y : ℝ ↦ y * (y - 1)) p) := by
  have hp_Ioo : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1, by linarith [hp.2]⟩
  rw [pointEstimatorLambdaEff_u2 (n := 10) (by decide) hp_Ioo]
  have h10 : 2 * (((10 : ℕ) : ℝ) - 1) * p / ((2 * ((10 : ℕ) : ℝ) - 3) * p + 1) =
      18 * p / (1 + p * 17) := by norm_num; ring
  have hden : 0 < 1 + p * 17 := by linarith [hp.1]
  rw [h10, show 10 * (1 - 18 * p / (1 + p * 17)) = 10 * (1 - p) / (1 + p * 17) by
    field_simp [hden.ne']; ring, lt_div_iff₀ hden]
  linarith [hp.2]

/-- Label-interchange symmetry for $u_1$: replacing $y$ with $n - y$ preserves $\Lambda$-efficiency
for all $n \in \mathbb{N}$ and all $p \in \mathbb{R}$. -/
theorem bernoulli_u1_label_symmetry (n : ℕ) (p : ℝ) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ (n : ℝ) - y) p =
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y) p := by
  by_cases hp : p ∈ Set.Ioo 0 1
  · rw [show (fun y : ℝ ↦ (n : ℝ) - y) = fun y : ℝ ↦ (-1 : ℝ) * y + (n : ℝ) from
      funext fun y ↦ by ring]
    refine InformationTheory.pointEstimatorLambdaEff_affine (by norm_num : (-1 : ℝ) ≠ 0) ?_ ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
      exact isProbabilityMeasure_binomialRealMeasure ⟨ht.1.le, ht.2.le⟩
    · exact Eventually.of_forall fun t ↦ integrable_binomialRealMeasure n t _
  · by_cases hp_icc : p ∈ Set.Icc 0 1
    · have : IsProbabilityMeasure (binomialRealMeasure n p) :=
        isProbabilityMeasure_binomialRealMeasure hp_icc
      have hp_bd : p = 0 ∨ p = 1 := by
        rcases eq_or_lt_of_le hp_icc.1 with rfl | hp0
        · exact Or.inl rfl
        · exact Or.inr (le_antisymm hp_icc.2 (not_lt.mp fun hp1 ↦ hp ⟨hp0, hp1⟩))
      have hv1 : ProbabilityTheory.variance (fun y : ℝ ↦ y) (binomialRealMeasure n p) = 0 := by
        rw [variance_binomialRealMeasure_id hp_icc]; rcases hp_bd with rfl | rfl <;> simp
      have hv2 : ProbabilityTheory.variance (fun y : ℝ ↦ (n : ℝ) - y)
          (binomialRealMeasure n p) = 0 := by
        rw [show (fun y : ℝ ↦ (n : ℝ) - y) = fun y : ℝ ↦ (-1 : ℝ) * y + (n : ℝ) from
            funext fun y ↦ by ring,
          variance_add_const ((integrable_binomialRealMeasure n p _).const_mul _
            ).aestronglyMeasurable,
          variance_const_mul, hv1, mul_zero]
      simp only [InformationTheory.pointEstimatorLambdaEff_def,
        InformationTheory.pointEstimatorLambda_def, hv1, hv2, div_zero]
    · have hev : ∀ᶠ t in 𝓝 p, binomialRealMeasure n t = 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hp_icc] with t ht
        exact binomialRealMeasure_of_not_mem_Icc n ht
      have hd1 : deriv (fun t ↦ ∫ y : ℝ, y ∂(binomialRealMeasure n t)) p = 0 := by
        rw [EventuallyEq.deriv_eq
          (hev.mono fun t ht ↦ show (∫ y : ℝ, y ∂(binomialRealMeasure n t)) = 0 by simp [ht]),
          deriv_const]
      have hd2 : deriv (fun t ↦ ∫ y : ℝ, (n : ℝ) - y ∂(binomialRealMeasure n t)) p = 0 := by
        rw [EventuallyEq.deriv_eq
          (hev.mono fun t ht ↦
            show (∫ y : ℝ, (n : ℝ) - y ∂(binomialRealMeasure n t)) = 0 by simp [ht]),
          deriv_const]
      simp only [InformationTheory.pointEstimatorLambdaEff_def,
        InformationTheory.pointEstimatorLambda_def, hd1, hd2, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div]

private lemma map_sub_binomialRealMeasure (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    (binomialRealMeasure n p).map (fun y : ℝ ↦ (n : ℝ) - y) =
      binomialRealMeasure n (1 - p) := by
  have h1p : 1 - p ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hp.2, sub_le_self 1 hp.1⟩
  rw [binomialRealMeasure_of_mem_Icc n hp, binomialRealMeasure_of_mem_Icc n h1p]
  have h := TauCeti.Probability.map_sub_map_cast_binomial (R := ℝ) n ⟨p, hp⟩
  rwa [show unitInterval.symm ⟨p, hp⟩ = ⟨1 - p, h1p⟩ from rfl] at h

/-- Label reflection identity for $u_2$: replacing $y$ with $n - y$ evaluates
$\mathrm{Eff}^\Lambda_{u_2}$ at $1 - p$. -/
theorem pointEstimatorLambdaEff_u2_reflect {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ ((n : ℝ) - y) * ((n : ℝ) - y - 1)) p =
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y * (y - 1)) (1 - p) := by
  have hn_pos : 0 < n := by omega
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  let u₂ : ℝ → ℝ := fun y ↦ y * (y - 1)
  let v₂ : ℝ → ℝ := fun y ↦ ((n : ℝ) - y) * ((n : ℝ) - y - 1)
  have hm_sub : Measurable (fun y : ℝ ↦ (n : ℝ) - y) := by fun_prop
  have hm_u₂ : Measurable u₂ := by fun_prop
  have hint_ev : (fun t ↦ ∫ y, v₂ y ∂(binomialRealMeasure n t)) =ᶠ[𝓝 p]
      fun t : ℝ ↦ (n : ℝ) * ((n : ℝ) - 1) * (1 - t) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with t ht
    have ht_icc : t ∈ Set.Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
    have h1t_icc : 1 - t ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr ht.2.le, sub_le_self 1 ht.1.le⟩
    have hmap := map_sub_binomialRealMeasure n ht_icc
    have hint_eq : ∫ y, u₂ ((n : ℝ) - y) ∂(binomialRealMeasure n t) =
        ∫ z, u₂ z ∂((binomialRealMeasure n t).map (fun y : ℝ ↦ (n : ℝ) - y)) :=
      (integral_map hm_sub.aemeasurable
        (hmap ▸ (integrable_binomialRealMeasure n (1 - t) u₂).aestronglyMeasurable)).symm
    change ∫ y, u₂ ((n : ℝ) - y) ∂(binomialRealMeasure n t) = _
    rw [hint_eq, hmap]
    exact integral_binomialRealMeasure_fallingTwo h1t_icc
  have hderiv : deriv (fun t ↦ ∫ y, v₂ y ∂(binomialRealMeasure n t)) p =
      -2 * (n : ℝ) * ((n : ℝ) - 1) * (1 - p) := by
    rw [hint_ev.deriv_eq]
    exact (((((hasDerivAt_one_sub p).pow 2).const_mul ((n : ℝ) * ((n : ℝ) - 1)))).congr_deriv
      (by ring)).deriv
  have hvar : ProbabilityTheory.variance v₂ (binomialRealMeasure n p) =
      ProbabilityTheory.variance u₂ (binomialRealMeasure n (1 - p)) := by
    have hmap := map_sub_binomialRealMeasure n ⟨hp.1.le, hp.2.le⟩
    change ProbabilityTheory.variance (fun y : ℝ ↦ u₂ ((n : ℝ) - y)) (binomialRealMeasure n p) = _
    rw [← hmap, variance_map (hmap ▸ hm_u₂.aemeasurable) hm_sub.aemeasurable]
    rfl
  have hlam : InformationTheory.pointEstimatorLambda (binomialRealMeasure n) v₂ p =
      InformationTheory.pointEstimatorLambda (binomialRealMeasure n) u₂ (1 - p) := by
    rw [InformationTheory.pointEstimatorLambda_def, InformationTheory.pointEstimatorLambda_def,
      hderiv, deriv_integral_u2 h1p, hvar]
    ring
  have hfi : (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal =
      (InformationTheory.fisherInfo (binomialRealMeasure n) (1 - p)).toReal := by
    rw [toReal_fisherInfo_binomialRealMeasure hn_pos hp,
      toReal_fisherInfo_binomialRealMeasure hn_pos h1p]
    ring
  rw [InformationTheory.pointEstimatorLambdaEff_def, InformationTheory.pointEstimatorLambdaEff_def,
    hlam, hfi]

/-- Label-interchange asymmetry for $u_2(y) = y(y - 1)$: for $n \ge 2$, $p \in (0, 1)$, and
$p \neq 1 / 2$, interchanging success and failure labels yields strictly different
$\Lambda$-efficiency. -/
theorem bernoulli_u2_label_asymmetry {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (hp_half : p ≠ 1 / 2) :
    InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
      (fun y : ℝ ↦ ((n : ℝ) - y) * ((n : ℝ) - y - 1)) p ≠
      InformationTheory.pointEstimatorLambdaEff (binomialRealMeasure n)
        (fun y : ℝ ↦ y * (y - 1)) p := by
  have h1p : 1 - p ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hp.2, sub_lt_self 1 hp.1⟩
  rw [pointEstimatorLambdaEff_u2_reflect hn hp, pointEstimatorLambdaEff_u2 hn hp,
    pointEstimatorLambdaEff_u2 hn h1p]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2m_pos : 0 < 2 * (n : ℝ) - 3 := by linarith
  have hd1 : (2 * (n : ℝ) - 3) * (1 - p) + 1 ≠ 0 := by nlinarith [h1p.1]
  have hd2 : (2 * (n : ℝ) - 3) * p + 1 ≠ 0 := by nlinarith [hp.1]
  intro heq
  rw [div_eq_div_iff hd1 hd2] at heq
  have hdiff : 2 * ((n : ℝ) - 1) * (1 - p) * ((2 * (n : ℝ) - 3) * p + 1) -
      2 * ((n : ℝ) - 1) * p * ((2 * (n : ℝ) - 3) * (1 - p) + 1) =
      2 * ((n : ℝ) - 1) * (1 - 2 * p) := by ring
  have hzero : 2 * ((n : ℝ) - 1) * (1 - 2 * p) = 0 := by linarith
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · exact hp_half (by linarith)

end BernoulliMLEAndUMVUE

end Papers.arxiv_2208_03630
