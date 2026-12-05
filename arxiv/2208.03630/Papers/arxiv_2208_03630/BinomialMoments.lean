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

public import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
public import PaperLib.Statistics.Sufficiency.Factorization
public import PaperLib.Statistics.Sufficiency.GaussianCompleteness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Log-Odds Parameterization, Binomial Moments, and Quadratic-Mean Score

Foundational calculations for the Binomial statistical manifold:

- **Log-odds diffeomorphism**: the inverse logistic map `pOfLogOdds`
  ($p_\Theta(\theta) = e^\theta / (e^\theta + 1)$, bridged to `Real.sigmoid`) and log-odds map
  `logOddsOfP` ($\theta(p) = \log(p / (1 - p))$), mutual inverses between $\mathbb{R}$ and
  $(0, 1)$, and their derivatives $p_\Theta'(\theta) = p_\Theta(\theta)(1 - p_\Theta(\theta))$
  and $\theta'(p) = 1 / (p(1 - p))$.
- **Real-valued Binomial family, factorial moments, and exact variances**: `binomialRealMeasure`,
  general falling-factorial moments $\mathbb{E}[Y^{\underline{k}}] = n^{\underline{k}} p^k$,
  falling-factorial and raw moments through order $4$, exact closed-form variances of $Y$,
  $Y(Y - 1)$, and $Y^2$, and strict positivity of all three variances for $p \in (0, 1)$.
- **Parametric quadratic-mean score and Fisher information**: pushforward identification of
  `binomialRealMeasure n p` with the sum of $n$ independent Bernoulli trials, quadratic-mean
  score `HasScoreAt` and Fisher information $I_P(p) = n / (p(1 - p))$ in the probability
  parameterization, and chain-rule score and Fisher information
  $I_\Theta(\theta) = n p_\Theta(\theta)(1 - p_\Theta(\theta))$ in the log-odds parameterization.
- **Completeness and sufficiency**: almost-sure integer support on $\{0, \dots, n\}$, completeness
  of the Binomial family (`ProbabilityTheory.IsCompleteFamily`), and sufficiency of the sample sum
  and squared sample sum for i.i.d. Bernoulli trials (`ProbabilityTheory.IsSufficientStatistic`).

## Main declarations

- `Papers.arxiv_2208_03630.pOfLogOdds`, `Papers.arxiv_2208_03630.pOfLogOdds_eq_sigmoid`,
  `Papers.arxiv_2208_03630.logOddsOfP`,
  `Papers.arxiv_2208_03630.pOfLogOdds_mem_Ioo`,
  `Papers.arxiv_2208_03630.pOfLogOdds_logOddsOfP`,
  `Papers.arxiv_2208_03630.logOddsOfP_pOfLogOdds`,
  `Papers.arxiv_2208_03630.hasDerivAt_pOfLogOdds`,
  `Papers.arxiv_2208_03630.hasDerivAt_logOddsOfP`.
- `Papers.arxiv_2208_03630.binomialRealMeasure`,
  `Papers.arxiv_2208_03630.isProbabilityMeasure_binomialRealMeasure`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_descFactorial`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_id`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_fallingTwo`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_fallingThree`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_fallingFour`,
  `Papers.arxiv_2208_03630.integral_binomialRealMeasure_sq`,
  `Papers.arxiv_2208_03630.variance_binomialRealMeasure_id`,
  `Papers.arxiv_2208_03630.variance_binomialRealMeasure_fallingTwo`,
  `Papers.arxiv_2208_03630.variance_binomialRealMeasure_sq`.
- `Papers.arxiv_2208_03630.binomialScoreFun`, `Papers.arxiv_2208_03630.binomialScore`,
  `Papers.arxiv_2208_03630.hasScoreAt_binomialRealMeasure`,
  `Papers.arxiv_2208_03630.fisherInfo_binomialRealMeasure`,
  `Papers.arxiv_2208_03630.toReal_fisherInfo_binomialRealMeasure`,
  `Papers.arxiv_2208_03630.hasScoreAt_binomialLogOddsMeasure`,
  `Papers.arxiv_2208_03630.fisherInfo_binomialLogOddsMeasure`,
  `Papers.arxiv_2208_03630.toReal_fisherInfo_binomialLogOddsMeasure`.
- `Papers.arxiv_2208_03630.binomialRealMeasure_complete`,
  `Papers.arxiv_2208_03630.binomialRealMeasure_ae_le_nat`,
  `Papers.arxiv_2208_03630.isCompleteFamily_binomialRealMeasure`,
  `Papers.arxiv_2208_03630.isSufficientStatistic_boolSum_bernoulli`,
  `Papers.arxiv_2208_03630.isSufficientStatistic_boolSum_sq_bernoulli`.

## Source correspondence

- `m2rev1.tex` (arXiv:2208.03630, Section 7.1, Bernoulli Family):
  - Probability and log-odds parameterizations $p_\Theta(\theta) = e^\theta / (e^\theta + 1)$
    and $\theta(p) = \log(p / (1 - p))$: `pOfLogOdds`, `logOddsOfP`,
    `pOfLogOdds_logOddsOfP`, `logOddsOfP_pOfLogOdds`, `hasDerivAt_pOfLogOdds`,
    `hasDerivAt_logOddsOfP`.
  - Binomial sampling distribution on $\{0, 1, \dots, n\}$, moments, and UMVUE variance
    calculations for $u_1 = y$, $u_2 = y(y - 1)$, and $u_3 = y^2$: `binomialRealMeasure`,
    `integral_binomialRealMeasure_descFactorial`, `integral_binomialRealMeasure_id`,
    `integral_binomialRealMeasure_fallingTwo`, `integral_binomialRealMeasure_fallingThree`,
    `integral_binomialRealMeasure_fallingFour`, `integral_binomialRealMeasure_sq`,
    `variance_binomialRealMeasure_id`, `variance_binomialRealMeasure_fallingTwo`,
    `variance_binomialRealMeasure_sq`.
  - Score functions $\ell_P'(p) = (y - np)/(p(1 - p))$ and
    $\ell_\Theta'(\theta) = y - n p_\Theta(\theta)$ and Fisher information:
    `binomialScoreFun`, `binomialScore`, `hasScoreAt_binomialRealMeasure`,
    `toReal_fisherInfo_binomialRealMeasure`, `hasScoreAt_binomialLogOddsMeasure`,
    `toReal_fisherInfo_binomialLogOddsMeasure`.
  - Completeness of the Binomial family and sufficiency of the sample sum $Y$ and squared sum
    $Y^2$: `binomialRealMeasure_complete`, `binomialRealMeasure_ae_le_nat`,
    `isCompleteFamily_binomialRealMeasure`, `isSufficientStatistic_boolSum_bernoulli`,
    `isSufficientStatistic_boolSum_sq_bernoulli`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_03630

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal unitInterval ProbabilityTheory Topology

/-! ### Log-Odds Diffeomorphism -/

section LogOdds

/-- Inverse log-odds (logistic) parameterization $p_\Theta(\theta) = e^\theta / (e^\theta + 1)$
mapping $\mathbb{R}$ onto $(0, 1)$, bridged to `Real.sigmoid`. -/
public noncomputable abbrev pOfLogOdds : ℝ → ℝ := Real.sigmoid

/-- Bridge identifying `pOfLogOdds` with `Real.sigmoid`. -/
theorem pOfLogOdds_eq_sigmoid (θ : ℝ) : pOfLogOdds θ = Real.sigmoid θ := rfl

/-- Definitional unfolding of `pOfLogOdds` as $e^\theta / (e^\theta + 1)$. -/
theorem pOfLogOdds_def (θ : ℝ) : pOfLogOdds θ = Real.exp θ / (Real.exp θ + 1) := by
  rw [pOfLogOdds_eq_sigmoid, Real.sigmoid_def, Real.exp_neg]
  field_simp

/-- Log-odds (logit) parameterization $\theta(p) = \log(p / (1 - p))$ on $(0, 1)$. -/
@[expose]
noncomputable def logOddsOfP (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- Definitional unfolding of `logOddsOfP`. -/
lemma logOddsOfP_def (p : ℝ) : logOddsOfP p = Real.log (p / (1 - p)) := rfl

/-- For every $\theta \in \mathbb{R}$, $p_\Theta(\theta) \in (0, 1)$. -/
theorem pOfLogOdds_mem_Ioo (θ : ℝ) : pOfLogOdds θ ∈ Set.Ioo 0 1 :=
  ⟨Real.sigmoid_pos θ, Real.sigmoid_lt_one θ⟩

/-- Strict positivity of `pOfLogOdds θ` for all $\theta \in \mathbb{R}$. -/
theorem pOfLogOdds_pos (θ : ℝ) : 0 < pOfLogOdds θ := Real.sigmoid_pos θ

/-- Strict upper bound `pOfLogOdds θ < 1` for all $\theta \in \mathbb{R}$. -/
theorem pOfLogOdds_lt_one (θ : ℝ) : pOfLogOdds θ < 1 := Real.sigmoid_lt_one θ

/-- Complement identity $1 - p_\Theta(\theta) = 1 / (e^\theta + 1)$. -/
theorem one_sub_pOfLogOdds (θ : ℝ) : 1 - pOfLogOdds θ = 1 / (Real.exp θ + 1) := by
  rw [pOfLogOdds_eq_sigmoid, ← Real.sigmoid_neg, Real.sigmoid_def, neg_neg, add_comm, one_div]

/-- Odds ratio identity $p_\Theta(\theta) / (1 - p_\Theta(\theta)) = e^\theta$. -/
theorem pOfLogOdds_div_one_sub (θ : ℝ) :
    pOfLogOdds θ / (1 - pOfLogOdds θ) = Real.exp θ := by
  rw [pOfLogOdds_eq_sigmoid, ← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg,
    div_mul_cancel_left₀ (Real.sigmoid_pos θ).ne', Real.exp_neg, inv_inv]

/-- Left inverse identity $\theta(p_\Theta(\theta)) = \theta$ for all $\theta \in \mathbb{R}$. -/
@[simp, grind =]
theorem logOddsOfP_pOfLogOdds (θ : ℝ) : logOddsOfP (pOfLogOdds θ) = θ := by
  rw [logOddsOfP_def, pOfLogOdds_div_one_sub, Real.log_exp]

/-- Right inverse identity $p_\Theta(\theta(p)) = p$ for all $p \in (0, 1)$. -/
@[simp, grind =]
theorem pOfLogOdds_logOddsOfP {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    pOfLogOdds (logOddsOfP p) = p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hratio : 0 < p / (1 - p) := div_pos hp0 h1p
  rw [pOfLogOdds_def, logOddsOfP_def, Real.exp_log hratio]
  field_simp [h1p.ne']
  ring

/-- Derivative of $p_\Theta(\theta) = e^\theta / (e^\theta + 1)$:
$p_\Theta'(\theta) = p_\Theta(\theta)(1 - p_\Theta(\theta))$. -/
theorem hasDerivAt_pOfLogOdds (θ : ℝ) :
    HasDerivAt pOfLogOdds (pOfLogOdds θ * (1 - pOfLogOdds θ)) θ :=
  Real.hasDerivAt_sigmoid θ

/-- Differentiability of `pOfLogOdds` at every $\theta \in \mathbb{R}$. -/
theorem differentiableAt_pOfLogOdds (θ : ℝ) : DifferentiableAt ℝ pOfLogOdds θ :=
  differentiableAt_sigmoid

/-- Pointwise derivative `deriv pOfLogOdds θ = pOfLogOdds θ * (1 - pOfLogOdds θ)`. -/
theorem deriv_pOfLogOdds (θ : ℝ) :
    deriv pOfLogOdds θ = pOfLogOdds θ * (1 - pOfLogOdds θ) :=
  (hasDerivAt_pOfLogOdds θ).deriv

/-- Derivative of $\theta(p) = \log(p / (1 - p))$ on $(0, 1)$:
$\theta'(p) = 1 / (p(1 - p))$. -/
theorem hasDerivAt_logOddsOfP {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    HasDerivAt logOddsOfP (1 / (p * (1 - p))) p := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hnum : HasDerivAt (fun q : ℝ ↦ q) 1 p := hasDerivAt_id p
  have hden : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_id p).const_sub (1 : ℝ)
  have hquot : HasDerivAt (fun q : ℝ ↦ q / (1 - q))
      ((1 * (1 - p) - p * (-1)) / (1 - p) ^ 2) p := hnum.div hden h1p.ne'
  have hlog : HasDerivAt logOddsOfP
      ((p / (1 - p))⁻¹ * ((1 * (1 - p) - p * (-1)) / (1 - p) ^ 2)) p :=
    (Real.hasDerivAt_log (div_pos hp0 h1p).ne').comp p hquot
  convert hlog using 1
  field_simp [hp0.ne', h1p.ne']
  ring

/-- Differentiability of `logOddsOfP` at every $p \in (0, 1)$. -/
theorem differentiableAt_logOddsOfP {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    DifferentiableAt ℝ logOddsOfP p :=
  (hasDerivAt_logOddsOfP hp).differentiableAt

/-- Pointwise derivative `deriv logOddsOfP p = 1 / (p * (1 - p))` for $p \in (0, 1)$. -/
theorem deriv_logOddsOfP {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    deriv logOddsOfP p = 1 / (p * (1 - p)) :=
  (hasDerivAt_logOddsOfP hp).deriv

end LogOdds

/-! ### Real-Valued Binomial Family, Factorial Moments, and Variances -/

section BinomialMoments

/-- Real-valued Binomial distribution $\mathrm{Bin}(n, p)$ on $\mathbb{R}$ for $p \in [0, 1]$,
extended by zero outside $[0, 1]$. -/
@[expose]
noncomputable def binomialRealMeasure (n : ℕ) (p : ℝ) : Measure ℝ :=
  if hp : p ∈ Set.Icc 0 1 then (ProbabilityTheory.binomial n ⟨p, hp⟩).map Nat.cast else 0

/-- Definitional unfolding of `binomialRealMeasure`. -/
lemma binomialRealMeasure_def (n : ℕ) (p : ℝ) :
    binomialRealMeasure n p =
      if hp : p ∈ Set.Icc 0 1 then Bin(ℝ, n, ⟨p, hp⟩) else 0 := rfl

/-- Evaluation of `binomialRealMeasure n p` for $p \in [0, 1]$ as `Bin(ℝ, n, ⟨p, hp⟩)`. -/
@[simp, grind =]
theorem binomialRealMeasure_of_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binomialRealMeasure n p = Bin(ℝ, n, ⟨p, hp⟩) := by
  rw [binomialRealMeasure_def, dite_eq_left_of_eq_true (eq_true hp)]

/-- Evaluation of `binomialRealMeasure n p` outside $[0, 1]$ as the zero measure. -/
@[simp, grind =]
theorem binomialRealMeasure_of_not_mem_Icc (n : ℕ) {p : ℝ} (hp : p ∉ Set.Icc 0 1) :
    binomialRealMeasure n p = 0 := by
  rw [binomialRealMeasure_def, dite_eq_right_of_eq_false (eq_false hp)]

/-- For every $n \in \mathbb{N}$ and $p \in [0, 1]$, `binomialRealMeasure n p` is a probability
measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_binomialRealMeasure {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    IsProbabilityMeasure (binomialRealMeasure n p) := by
  rw [binomialRealMeasure_of_mem_Icc n hp]
  infer_instance

/-- For $p \in [0, 1]$, `binomialRealMeasure 0 p` is the Dirac measure at $0$. -/
theorem binomialRealMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binomialRealMeasure 0 p = Measure.dirac 0 := by
  rw [binomialRealMeasure_of_mem_Icc 0 hp, ProbabilityTheory.map_cast_binomial_zero]

/-- Singleton probability mass $\mathrm{Bin}(n, p)(\{k\}) = \binom{n}{k} p^k (1 - p)^{n - k}$
for $k \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem binomialRealMeasure_singleton (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binomialRealMeasure n p {(k : ℝ)} =
      ENNReal.ofReal ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
  rw [binomialRealMeasure_of_mem_Icc n hp, ProbabilityTheory.map_cast_binomial_singleton]

/-- Every function $f : \mathbb{R} \to E$ into a normed group is integrable against
`binomialRealMeasure n p`. -/
theorem integrable_binomialRealMeasure {E : Type*} [NormedAddCommGroup E]
    (n : ℕ) (p : ℝ) (f : ℝ → E) : Integrable f (binomialRealMeasure n p) := by
  by_cases hp : p ∈ Set.Icc 0 1
  · rw [binomialRealMeasure_of_mem_Icc n hp]
    exact ProbabilityTheory.integrable_map_cast_binomial f
  · rw [binomialRealMeasure_of_not_mem_Icc n hp]
    exact integrable_zero_measure

/-- Every real-valued function $f : \mathbb{R} \to \mathbb{R}$ belongs to
$L^2(\mathrm{binomialRealMeasure}\,n\,p)$. -/
theorem memLp_binomialRealMeasure (n : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    MemLp f 2 (binomialRealMeasure n p) :=
  (memLp_two_iff_integrable_sq (integrable_binomialRealMeasure n p f).aestronglyMeasurable).mpr
    (integrable_binomialRealMeasure n p _)

/-- Expectation formula for any $f : \mathbb{R} \to E$ against `binomialRealMeasure n p`
when $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (f : ℝ → E) :
    ∫ x, f x ∂(binomialRealMeasure n p) =
      ∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) • f k := by
  rw [binomialRealMeasure_of_mem_Icc n hp, ProbabilityTheory.integral_map_cast_binomial]

private lemma prod_range_sub_natCast (m k : ℕ) :
    (∏ i ∈ Finset.range k, ((m : ℝ) - (i : ℝ))) = (m.descFactorial k : ℝ) := by
  by_cases hkm : k ≤ m
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    exact (Nat.cast_sub (le_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hkm))).symm
  · have hmk : m < k := Nat.lt_of_not_ge hkm
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmk, Nat.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr hmk) (sub_self _)

/-- General $k$-th falling-factorial moment of $\mathrm{Bin}(n, p)$:
$\mathbb{E}[Y(Y - 1)\cdots(Y - k + 1)] = n(n - 1)\cdots(n - k + 1) p^k$ for all
$n, k \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_descFactorial (n k : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, (∏ i ∈ Finset.range k, (y - (i : ℝ))) ∂(binomialRealMeasure n p) =
      (∏ i ∈ Finset.range k, ((n : ℝ) - (i : ℝ))) * p ^ k := by
  rw [integral_binomialRealMeasure n hp]
  simp only [smul_eq_mul, prod_range_sub_natCast, ← Nat.range_succ_eq_Iic]
  by_cases hkn : k ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, (Nat.add_sub_cancel' hkn).symm⟩
    have hsplit : k + m + 1 = k + (m + 1) := by ring
    rw [hsplit, Finset.sum_range_add]
    have hhead : ∑ x ∈ Finset.range k,
        ((k + m).choose x : ℝ) * p ^ x * (1 - p) ^ (k + m - x) *
          (x.descFactorial k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx), Nat.cast_zero, mul_zero]
    rw [hhead, zero_add]
    have hterm : ∀ r ∈ Finset.range (m + 1),
        ((k + m).choose (k + r) : ℝ) * p ^ (k + r) * (1 - p) ^ (k + m - (k + r)) *
          ((k + r).descFactorial k : ℝ) =
        ((k + m).descFactorial k : ℝ) * p ^ k *
          ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)) := by
      intro r _
      have hnat : (k + m).choose (k + r) * (k + r).descFactorial k =
          (k + m).descFactorial k * m.choose r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
        have hcm := Nat.choose_mul (n := k + m) (k := k + r) (s := k) (Nat.le_add_right k r)
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hcm
        calc (k + m).choose (k + r) * (Nat.factorial k * (k + r).choose k)
            = Nat.factorial k * ((k + m).choose (k + r) * (k + r).choose k) := by ring
          _ = Nat.factorial k * ((k + m).choose k * m.choose r) := by rw [hcm]
          _ = Nat.factorial k * (k + m).choose k * m.choose r := by ring
      have hcast : ((k + m).choose (k + r) : ℝ) * ((k + r).descFactorial k : ℝ) =
          ((k + m).descFactorial k : ℝ) * (m.choose r : ℝ) := by exact_mod_cast hnat
      have hsub : k + m - (k + r) = m - r := by omega
      rw [hsub, pow_add p k r]
      calc ((k + m).choose (k + r) : ℝ) * (p ^ k * p ^ r) * (1 - p) ^ (m - r) *
            ((k + r).descFactorial k : ℝ)
          = ((k + m).choose (k + r) : ℝ) * ((k + r).descFactorial k : ℝ) *
              (p ^ k * p ^ r * (1 - p) ^ (m - r)) := by ring
        _ = ((k + m).descFactorial k : ℝ) * (m.choose r : ℝ) *
              (p ^ k * p ^ r * (1 - p) ^ (m - r)) := by rw [hcast]
        _ = ((k + m).descFactorial k : ℝ) * p ^ k *
              ((m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hbin : ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r) = 1 := by
      calc ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) * p ^ r * (1 - p) ^ (m - r)
          = ∑ r ∈ Finset.range (m + 1), p ^ r * (1 - p) ^ (m - r) * (m.choose r : ℝ) :=
            Finset.sum_congr rfl fun r _ ↦ by ring
        _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
        _ = 1 := by simp
    rw [hbin, mul_one]
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hnk, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' : x < n + 1 := Finset.mem_range.mp hx
    have hxk : x < k := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hxk, Nat.cast_zero, mul_zero]

/-- First moment (mean) of $\mathrm{Bin}(n, p)$: $\mathbb{E}[Y] = np$ for all
$n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_id {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, y ∂(binomialRealMeasure n p) = n * p := by
  simpa [Finset.prod_range_succ] using integral_binomialRealMeasure_descFactorial n 1 hp

/-- Second falling-factorial moment of $\mathrm{Bin}(n, p)$:
$\mathbb{E}[Y(Y - 1)] = n(n - 1) p^2$ for all $n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_fallingTwo {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, y * (y - 1) ∂(binomialRealMeasure n p) = (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  simpa [Finset.prod_range_succ] using integral_binomialRealMeasure_descFactorial n 2 hp

/-- Third falling-factorial moment of $\mathrm{Bin}(n, p)$:
$\mathbb{E}[Y(Y - 1)(Y - 2)] = n(n - 1)(n - 2) p^3$ for all $n \in \mathbb{N}$ and
$p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_fallingThree {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, y * (y - 1) * (y - 2) ∂(binomialRealMeasure n p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * p ^ 3 := by
  simpa [Finset.prod_range_succ, mul_assoc] using integral_binomialRealMeasure_descFactorial n 3 hp

/-- Fourth falling-factorial moment of $\mathrm{Bin}(n, p)$:
$\mathbb{E}[Y(Y - 1)(Y - 2)(Y - 3)] = n(n - 1)(n - 2)(n - 3) p^4$ for all $n \in \mathbb{N}$
and $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_fallingFour {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, y * (y - 1) * (y - 2) * (y - 3) ∂(binomialRealMeasure n p) =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) * p ^ 4 := by
  simpa [Finset.prod_range_succ, mul_assoc] using integral_binomialRealMeasure_descFactorial n 4 hp

/-- Second raw moment of $\mathrm{Bin}(n, p)$:
$\mathbb{E}[Y^2] = np + n(n - 1) p^2$ for all $n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem integral_binomialRealMeasure_sq {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∫ y, y ^ 2 ∂(binomialRealMeasure n p) = n * p + (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  have hdecomp : (fun y : ℝ ↦ y ^ 2) = fun y : ℝ ↦ y + y * (y - 1) := by ext y; ring
  rw [hdecomp, integral_add (integrable_binomialRealMeasure n p _)
    (integrable_binomialRealMeasure n p _), integral_binomialRealMeasure_id hp,
    integral_binomialRealMeasure_fallingTwo hp]

/-- Exact variance of $Y \sim \mathrm{Bin}(n, p)$:
$\mathrm{Var}(Y) = np(1 - p)$ for all $n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem variance_binomialRealMeasure_id {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance (fun y : ℝ ↦ y) (binomialRealMeasure n p) = n * p * (1 - p) := by
  rw [binomialRealMeasure_of_mem_Icc n hp]
  change ProbabilityTheory.variance id Bin(ℝ, n, ⟨p, hp⟩) = n * p * (1 - p)
  rw [TauCeti.Probability.variance_id_map_cast_binomial n ⟨p, hp⟩]
  ring

/-- Exact variance of $Y(Y - 1)$ under $Y \sim \mathrm{Bin}(n, p)$:
$\mathrm{Var}(Y(Y - 1)) = 2n(n - 1)p^2(1 - p)((2n - 3)p + 1)$ for all $n \in \mathbb{N}$ and
$p \in [0, 1]$. -/
theorem variance_binomialRealMeasure_fallingTwo {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance (fun y : ℝ ↦ y * (y - 1)) (binomialRealMeasure n p) =
      2 * (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 * (1 - p) * ((2 * (n : ℝ) - 3) * p + 1) := by
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure hp
  rw [variance_eq_sub (memLp_binomialRealMeasure n p _)]
  let μ := binomialRealMeasure n p
  let f4 : ℝ → ℝ := fun y ↦ y * (y - 1) * (y - 2) * (y - 3)
  let f3 : ℝ → ℝ := fun y ↦ y * (y - 1) * (y - 2)
  let f2 : ℝ → ℝ := fun y ↦ y * (y - 1)
  have hi4 : Integrable f4 μ := integrable_binomialRealMeasure n p f4
  have hi3 : Integrable f3 μ := integrable_binomialRealMeasure n p f3
  have hi2 : Integrable f2 μ := integrable_binomialRealMeasure n p f2
  have hsq : (fun y : ℝ ↦ f2 y ^ 2) = fun y : ℝ ↦ (f4 y + 4 * f3 y) + 2 * f2 y := by
    ext y; dsimp [f4, f3, f2]; ring
  have hadd1 : (∫ y, (f4 y + 4 * f3 y) + 2 * f2 y ∂μ) =
      (∫ y, f4 y + 4 * f3 y ∂μ) + ∫ y, 2 * f2 y ∂μ :=
    integral_add (hi4.add (hi3.const_mul 4)) (hi2.const_mul 2)
  have hadd2 : (∫ y, f4 y + 4 * f3 y ∂μ) = (∫ y, f4 y ∂μ) + ∫ y, 4 * f3 y ∂μ :=
    integral_add hi4 (hi3.const_mul 4)
  change (∫ y, f2 y ^ 2 ∂μ) - (∫ y, f2 y ∂μ) ^ 2 = _
  rw [hsq, hadd1, hadd2, integral_const_mul, integral_const_mul]
  dsimp only [μ, f4, f3, f2]
  rw [integral_binomialRealMeasure_fallingFour hp, integral_binomialRealMeasure_fallingThree hp,
    integral_binomialRealMeasure_fallingTwo hp]
  ring

/-- Exact variance of $Y^2$ under $Y \sim \mathrm{Bin}(n, p)$:
$\mathrm{Var}(Y^2) = np(1 - p)(1 + 6(n - 1)p + 2(n - 1)(2n - 3)p^2)$ for all
$n \in \mathbb{N}$ and $p \in [0, 1]$. -/
theorem variance_binomialRealMeasure_sq {n : ℕ} {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ProbabilityTheory.variance (fun y : ℝ ↦ y ^ 2) (binomialRealMeasure n p) =
      (n : ℝ) * p * (1 - p) *
        (1 + 6 * ((n : ℝ) - 1) * p + 2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2) := by
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure hp
  rw [variance_eq_sub (memLp_binomialRealMeasure n p _)]
  let μ := binomialRealMeasure n p
  let f4 : ℝ → ℝ := fun y ↦ y * (y - 1) * (y - 2) * (y - 3)
  let f3 : ℝ → ℝ := fun y ↦ y * (y - 1) * (y - 2)
  let f2 : ℝ → ℝ := fun y ↦ y * (y - 1)
  let f1 : ℝ → ℝ := fun y ↦ y
  have hi4 : Integrable f4 μ := integrable_binomialRealMeasure n p f4
  have hi3 : Integrable f3 μ := integrable_binomialRealMeasure n p f3
  have hi2 : Integrable f2 μ := integrable_binomialRealMeasure n p f2
  have hi1 : Integrable f1 μ := integrable_binomialRealMeasure n p f1
  have h4 : (fun y : ℝ ↦ (y ^ 2) ^ 2) = fun y : ℝ ↦ ((f4 y + 6 * f3 y) + 7 * f2 y) + f1 y := by
    ext y; dsimp [f4, f3, f2, f1]; ring
  have hadd1 : (∫ y, ((f4 y + 6 * f3 y) + 7 * f2 y) + f1 y ∂μ) =
      (∫ y, (f4 y + 6 * f3 y) + 7 * f2 y ∂μ) + ∫ y, f1 y ∂μ :=
    integral_add ((hi4.add (hi3.const_mul 6)).add (hi2.const_mul 7)) hi1
  have hadd2 : (∫ y, (f4 y + 6 * f3 y) + 7 * f2 y ∂μ) =
      (∫ y, f4 y + 6 * f3 y ∂μ) + ∫ y, 7 * f2 y ∂μ :=
    integral_add (hi4.add (hi3.const_mul 6)) (hi2.const_mul 7)
  have hadd3 : (∫ y, f4 y + 6 * f3 y ∂μ) = (∫ y, f4 y ∂μ) + ∫ y, 6 * f3 y ∂μ :=
    integral_add hi4 (hi3.const_mul 6)
  change (∫ y, (y ^ 2) ^ 2 ∂μ) - (∫ y, y ^ 2 ∂μ) ^ 2 = _
  rw [h4, hadd1, hadd2, hadd3, integral_const_mul, integral_const_mul]
  dsimp only [μ, f4, f3, f2, f1]
  rw [integral_binomialRealMeasure_fallingFour hp, integral_binomialRealMeasure_fallingThree hp,
    integral_binomialRealMeasure_fallingTwo hp, integral_binomialRealMeasure_id hp,
    integral_binomialRealMeasure_sq hp]
  ring

/-- Strict positivity of $\mathrm{Var}(Y)$ for $0 < n$ and $p \in (0, 1)$. -/
theorem variance_binomialRealMeasure_id_pos {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < ProbabilityTheory.variance (fun y : ℝ ↦ y) (binomialRealMeasure n p) := by
  rw [variance_binomialRealMeasure_id ⟨hp.1.le, hp.2.le⟩]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  exact mul_pos (mul_pos hn' hp.1) h1p

/-- Strict positivity of $\mathrm{Var}(Y(Y - 1))$ for $2 \le n$ and $p \in (0, 1)$. -/
theorem variance_binomialRealMeasure_fallingTwo_pos {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < ProbabilityTheory.variance (fun y : ℝ ↦ y * (y - 1)) (binomialRealMeasure n p) := by
  rw [variance_binomialRealMeasure_fallingTwo ⟨hp.1.le, hp.2.le⟩]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have h2n3 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hlin : 0 < (2 * (n : ℝ) - 3) * p + 1 := add_pos (mul_pos h2n3 hp.1) zero_lt_one
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hn0) hn1)
    (sq_pos_of_pos hp.1)) h1p) hlin

/-- Strict positivity of $\mathrm{Var}(Y^2)$ for $2 \le n$ and $p \in (0, 1)$. -/
theorem variance_binomialRealMeasure_sq_pos {n : ℕ} (hn : 2 ≤ n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < ProbabilityTheory.variance (fun y : ℝ ↦ y ^ 2) (binomialRealMeasure n p) := by
  rw [variance_binomialRealMeasure_sq ⟨hp.1.le, hp.2.le⟩]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have h2n3 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hpoly : 0 < 1 + 6 * ((n : ℝ) - 1) * p +
      2 * ((n : ℝ) - 1) * (2 * (n : ℝ) - 3) * p ^ 2 :=
    add_pos (add_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hn1) hp.1))
      (mul_pos (mul_pos (mul_pos two_pos hn1) h2n3) (sq_pos_of_pos hp.1))
  exact mul_pos (mul_pos (mul_pos hn0 hp.1) h1p) hpoly

end BinomialMoments

/-! ### Parametric Quadratic-Mean Score and Fisher Information -/

section BinomialScore

/-- Pointwise Binomial score function $\ell_P'(p; y) = (y - np) / (p(1 - p))$. -/
@[expose]
noncomputable def binomialScoreFun (n : ℕ) (p y : ℝ) : ℝ := (y - n * p) / (p * (1 - p))

/-- Definitional unfolding of `binomialScoreFun`. -/
lemma binomialScoreFun_def (n : ℕ) (p y : ℝ) :
    binomialScoreFun n p y = (y - n * p) / (p * (1 - p)) := rfl

/-- Evaluation of `binomialScoreFun`. -/
@[simp, grind =]
theorem binomialScoreFun_apply (n : ℕ) (p y : ℝ) :
    binomialScoreFun n p y = (y - n * p) / (p * (1 - p)) := rfl

/-- The $L^2(\mathrm{binomialRealMeasure}\,n\,p)$ score element for the Binomial family. -/
@[expose]
noncomputable def binomialScore (n : ℕ) (p : ℝ) : Lp ℝ 2 (binomialRealMeasure n p) :=
  (memLp_binomialRealMeasure n p (binomialScoreFun n p)).toLp (binomialScoreFun n p)

/-- Definitional unfolding of `binomialScore`. -/
lemma binomialScore_def (n : ℕ) (p : ℝ) :
    binomialScore n p =
      (memLp_binomialRealMeasure n p (binomialScoreFun n p)).toLp (binomialScoreFun n p) := rfl

/-- `binomialScore n p` agrees almost everywhere with `binomialScoreFun n p`. -/
theorem coeFn_binomialScore (n : ℕ) (p : ℝ) :
    (binomialScore n p : ℝ → ℝ) =ᵐ[binomialRealMeasure n p] binomialScoreFun n p :=
  MemLp.coeFn_toLp _

/-- Pointwise evaluation of `binomialScore n p` at integer support points $k \le n$ when
$p \in (0, 1)$. -/
theorem binomialScore_apply_natCast {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    binomialScore n p (k : ℝ) = binomialScoreFun n p k := by
  by_contra hne
  have hle : binomialRealMeasure n p {(k : ℝ)} ≤ 0 :=
    ae_iff.mp (coeFn_binomialScore n p) ▸ measure_mono (Set.singleton_subset_iff.mpr hne)
  rw [binomialRealMeasure_singleton n k ⟨hp.1.le, hp.2.le⟩] at hle
  have hchoose : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hpos : 0 < (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
    mul_pos (mul_pos hchoose (pow_pos hp.1 k)) (pow_pos (sub_pos.mpr hp.2) (n - k))
  exact (ENNReal.ofReal_pos.mpr hpos).not_ge hle

private def boolSumNat (n : ℕ) (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 1 else 0

private def boolSumReal (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i then (1 : ℝ) else 0

private lemma boolSumReal_eq_natCast (n : ℕ) (x : Fin n → Bool) :
    boolSumReal n x = (boolSumNat n x : ℝ) := by
  simp only [boolSumReal, boolSumNat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> simp

private lemma boolSumNat_le (n : ℕ) (x : Fin n → Bool) : boolSumNat n x ≤ n := by
  have hle : ∑ i : Fin n, (if x i then 1 else 0) ≤ ∑ _i : Fin n, 1 :=
    Finset.sum_le_sum fun i _ ↦ by cases x i <;> simp
  simpa [boolSumNat] using hle

private noncomputable def bernoulliPiMeasure (n : ℕ) (t : ℝ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n ↦ bernoulliParamMeasure t

private instance instIsFiniteMeasureBernoulliPiMeasure (n : ℕ) (t : ℝ) :
    IsFiniteMeasure (bernoulliPiMeasure n t) := by
  dsimp [bernoulliPiMeasure]
  infer_instance

private lemma bernoulliPiMeasure_singleton (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (x : Fin n → Bool) :
    bernoulliPiMeasure n t {x} =
      ENNReal.ofReal (t ^ (boolSumNat n x) * (1 - t) ^ (n - boolSumNat n x)) := by
  rw [bernoulliPiMeasure, Measure.pi_singleton]
  have hfac : ∀ i : Fin n,
      bernoulliParamMeasure t {x i} = ENNReal.ofReal (if x i then t else 1 - t) := by
    intro i
    cases x i <;> simp
  simp_rw [hfac]
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ if x i then t else 1 - t := by
    intro i _
    cases x i
    · exact sub_nonneg.mpr ht.2
    · exact ht.1
  rw [← ENNReal.ofReal_prod_of_nonneg hnn]
  congr 1
  rw [Finset.prod_ite]
  have hcard : (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card = boolSumNat n x := by
    simp only [boolSumNat, Finset.card_filter]
  have hcard_not : (Finset.univ.filter (fun i : Fin n ↦ ¬(x i = true))).card =
      n - boolSumNat n x := by
    have hsum := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
      (fun i ↦ x i = true)
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hsum
    omega
  rw [Finset.prod_const, Finset.prod_const, hcard, hcard_not]

private def boolFunEquivFinset (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun i ↦ x i = true)
  invFun s := fun i ↦ decide (i ∈ s)
  left_inv x := by ext i; cases h : x i <;> simp [h]
  right_inv s := by ext i; simp

private lemma boolFunEquivFinset_card (n : ℕ) (x : Fin n → Bool) :
    (boolFunEquivFinset n x).card = boolSumNat n x := by
  change (Finset.univ.filter (fun i : Fin n ↦ x i = true)).card =
    ∑ i : Fin n, if x i then (1 : ℕ) else 0
  simp only [Finset.card_filter]

private lemma card_filter_boolSumNat_eq (n k : ℕ) :
    (Finset.univ.filter (fun x : Fin n → Bool ↦ boolSumNat n x = k)).card = n.choose k := by
  have hbij : (Finset.univ.filter (fun x : Fin n → Bool ↦ boolSumNat n x = k)).card =
      ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun x _ ↦ boolFunEquivFinset n x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (boolFunEquivFinset_card n x).trans (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact (boolFunEquivFinset n).injective hxy
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨(boolFunEquivFinset n).symm s, ?_, (boolFunEquivFinset n).apply_symm_apply s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcard := boolFunEquivFinset_card n ((boolFunEquivFinset n).symm s)
      rw [(boolFunEquivFinset n).apply_symm_apply s, hs.2] at hcard
      exact hcard.symm
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma measure_fintype_eq_sum_bool {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (p : α → Bool) :
    μ {x | p x = true} = ∑ x ∈ Finset.univ.filter (fun x ↦ p x = true), μ {x} := by
  have hunion : (⋃ x ∈ Finset.univ.filter (fun x ↦ p x = true), ({x} : Set α)) =
      {x | p x = true} := by
    ext x; simp
  have hdisj : (Finset.univ.filter (fun x ↦ p x = true) : Set α).PairwiseDisjoint
      (fun x ↦ ({x} : Set α)) :=
    fun _ _ _ _ hxy ↦ Set.disjoint_singleton.mpr hxy
  conv_lhs => rw [← hunion]
  exact measure_biUnion_finset hdisj fun x _ ↦ measurableSet_singleton x

private lemma binomial_eq_map_bernoulliPiMeasure (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    ProbabilityTheory.binomial n ⟨t, ht⟩ = (bernoulliPiMeasure n t).map (boolSumNat n) := by
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [ProbabilityTheory.binomial_singleton n k ⟨t, ht⟩,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
  have hpre : boolSumNat n ⁻¹' {k} = {x : Fin n → Bool | decide (boolSumNat n x = k) = true} := by
    ext x; simp
  rw [hpre, measure_fintype_eq_sum_bool]
  have hfilter : Finset.univ.filter (fun x : Fin n → Bool ↦ decide (boolSumNat n x = k) = true) =
      Finset.univ.filter (fun x : Fin n → Bool ↦ boolSumNat n x = k) := by
    ext x; simp
  rw [hfilter]
  have hsummand : ∀ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ boolSumNat n x = k),
      bernoulliPiMeasure n t {x} = ENNReal.ofReal (t ^ k * (1 - t) ^ (n - k)) := by
    intro x hx
    rw [bernoulliPiMeasure_singleton n ht x, (Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hsummand, Finset.sum_const, card_filter_boolSumNat_eq, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- Pushforward characterization of `binomialRealMeasure n p` for $p \in [0, 1]$ as the law of
the coordinate sum $\sum_{i = 1}^n \mathbf{1}_{X_i = \mathrm{true}}$ under $n$ independent
Bernoulli($p$) trials. -/
theorem binomialRealMeasure_eq_map_pi_bernoulli (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    binomialRealMeasure n p =
      (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p).map
        (fun x : Fin n → Bool ↦ ∑ i : Fin n, if x i then (1 : ℝ) else 0) := by
  rw [binomialRealMeasure_of_mem_Icc n hp, binomial_eq_map_bernoulliPiMeasure n hp,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  ext x
  exact (boolSumReal_eq_natCast n x).symm

private lemma ac_count_nat (μ : Measure ℕ) : μ ≪ Measure.count :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by rw [Measure.count_eq_zero_iff.mp hs]; simp

private lemma ac_count_finBool (n : ℕ) (μ : Measure (Fin n → Bool)) : μ ≪ Measure.count :=
  Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by rw [Measure.count_eq_zero_iff.mp hs]; simp

private lemma rnDeriv_count_self {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure α) (a : α) :
    μ.rnDeriv Measure.count a = μ {a} := by
  rw [Measure.rnDeriv_eq_measure_singleton_div (by simp) (by simp),
    Measure.count_singleton, div_one]

private lemma dqmRemainderSq_congr {α : Type*} [MeasurableSpace α]
    {P₁ P₂ Q₁ Q₂ : Measure α} (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (t : ℝ) (g : Lp ℝ 2 P₁) :
    MeasureTheory.dqmRemainderSq P₁ Q₁ t g =
      MeasureTheory.dqmRemainderSq P₂ Q₂ t (hP ▸ g) := by
  cases hP
  cases hQ
  rfl

private lemma dqmRemainderSq_map_natCast (P Q : Measure ℕ) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ℝ) (g : Lp ℝ 2 (P.map Nat.cast)) (g_nat : Lp ℝ 2 P)
    (hg_ae : (fun k : ℕ ↦ g (k : ℝ)) =ᵐ[P] g_nat) :
    MeasureTheory.dqmRemainderSq (P.map Nat.cast) (Q.map Nat.cast) h g =
      MeasureTheory.dqmRemainderSq P Q h g_nat := by
  let e : MeasurableEmbedding (Nat.cast : ℕ → ℝ) := MeasurableEmbedding.natCast
  let μ : Measure ℕ := P + Q
  have hmap_add : P.map Nat.cast + Q.map Nat.cast = μ.map Nat.cast :=
    (Measure.map_add P Q e.measurable).symm
  have hf_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ (√(((Q.map Nat.cast).rnDeriv (μ.map Nat.cast) y).toReal) -
        √(((P.map Nat.cast).rnDeriv (μ.map Nat.cast) y).toReal) -
          (h / 2) * g y * √(((P.map Nat.cast).rnDeriv (μ.map Nat.cast) y).toReal)) ^ 2)
      (μ.map Nat.cast) :=
    (hmap_add ▸ MeasureTheory.integrable_dqmIntegrand
      (P.map Nat.cast) (Q.map Nat.cast) h g).aestronglyMeasurable
  rw [MeasureTheory.dqmRemainderSq_def, MeasureTheory.dqmRemainderSq_def]
  change (∫ y : ℝ, (√(((Q.map Nat.cast).rnDeriv (P.map Nat.cast + Q.map Nat.cast) y).toReal) -
      √(((P.map Nat.cast).rnDeriv (P.map Nat.cast + Q.map Nat.cast) y).toReal) -
        (h / 2) * g y *
          √(((P.map Nat.cast).rnDeriv (P.map Nat.cast + Q.map Nat.cast) y).toReal)) ^ 2
      ∂(P.map Nat.cast + Q.map Nat.cast)) = _
  rw [hmap_add, integral_map e.measurable.aemeasurable hf_meas]
  refine integral_congr_ae ?_
  filter_upwards [e.rnDeriv_map P μ, e.rnDeriv_map Q μ,
    Measure.ae_rnDeriv_ne_zero_imp_of_ae μ hg_ae] with k hPk hQk hgk
  change (√(((Q.map Nat.cast).rnDeriv (μ.map Nat.cast) (k : ℝ)).toReal) -
      √(((P.map Nat.cast).rnDeriv (μ.map Nat.cast) (k : ℝ)).toReal) -
        (h / 2) * g (k : ℝ) *
          √(((P.map Nat.cast).rnDeriv (μ.map Nat.cast) (k : ℝ)).toReal)) ^ 2 =
    (√((Q.rnDeriv μ k).toReal) - √((P.rnDeriv μ k).toReal) -
      (h / 2) * g_nat k * √((P.rnDeriv μ k).toReal)) ^ 2
  rw [hPk, hQk]
  by_cases h0 : P.rnDeriv μ k = 0
  · simp [h0]
  · rw [hgk h0]

private lemma fiber_cauchy_schwarz_ineq {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (c : ℝ) (hc : 0 ≤ c) :
    (√(∑ x ∈ s, b x) - c * √(∑ x ∈ s, a x)) ^ 2 ≤
      ∑ x ∈ s, (√(b x) - c * √(a x)) ^ 2 := by
  have hsum_a : 0 ≤ ∑ x ∈ s, a x := Finset.sum_nonneg ha
  have hsum_b : 0 ≤ ∑ x ∈ s, b x := Finset.sum_nonneg hb
  have hcs : (∑ x ∈ s, √(a x) * √(b x)) ^ 2 ≤
      (∑ x ∈ s, a x) * (∑ x ∈ s, b x) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ √(a x)) (fun x ↦ √(b x))
    have ha_sq : ∑ x ∈ s, √(a x) ^ 2 = ∑ x ∈ s, a x :=
      Finset.sum_congr rfl fun x hx ↦ Real.sq_sqrt (ha x hx)
    have hb_sq : ∑ x ∈ s, √(b x) ^ 2 = ∑ x ∈ s, b x :=
      Finset.sum_congr rfl fun x hx ↦ Real.sq_sqrt (hb x hx)
    rwa [ha_sq, hb_sq] at hsq
  have hsqrt_le : ∑ x ∈ s, √(a x) * √(b x) ≤ √((∑ x ∈ s, a x) * (∑ x ∈ s, b x)) :=
    Real.le_sqrt_of_sq_le hcs
  rw [Real.sqrt_mul hsum_a] at hsqrt_le
  have hmul_le : 2 * c * (∑ x ∈ s, √(a x) * √(b x)) ≤
      2 * c * (√(∑ x ∈ s, a x) * √(∑ x ∈ s, b x)) :=
    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hlhs : (√(∑ x ∈ s, b x) - c * √(∑ x ∈ s, a x)) ^ 2 =
      (∑ x ∈ s, b x) + c ^ 2 * (∑ x ∈ s, a x) -
        2 * c * (√(∑ x ∈ s, a x) * √(∑ x ∈ s, b x)) := by
    rw [sub_sq, Real.sq_sqrt hsum_b, mul_pow, Real.sq_sqrt hsum_a]
    ring
  have hrhs : ∑ x ∈ s, (√(b x) - c * √(a x)) ^ 2 =
      (∑ x ∈ s, b x) + c ^ 2 * (∑ x ∈ s, a x) -
        2 * c * (∑ x ∈ s, √(a x) * √(b x)) := by
    have hterm : ∀ x ∈ s, (√(b x) - c * √(a x)) ^ 2 =
        b x + c ^ 2 * a x - 2 * c * (√(a x) * √(b x)) := by
      intro x hx
      rw [sub_sq, Real.sq_sqrt (hb x hx), mul_pow, Real.sq_sqrt (ha x hx)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

private lemma dqmRemainderSq_map_boolSumNat_le {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1) {h : ℝ} (hh : |h| ≤ p * (1 - p) / n)
    (u_nat : Lp ℝ 2 ((bernoulliPiMeasure n p).map (boolSumNat n)))
    (U_pi : Lp ℝ 2 (bernoulliPiMeasure n p))
    (hu_nat : ∀ k ≤ n, u_nat k = binomialScoreFun n p k)
    (hU_pi : ∀ x : Fin n → Bool, U_pi x = binomialScoreFun n p (boolSumNat n x)) :
    MeasureTheory.dqmRemainderSq
        ((bernoulliPiMeasure n p).map (boolSumNat n))
        ((bernoulliPiMeasure n (p + h)).map (boolSumNat n)) h u_nat ≤
      MeasureTheory.dqmRemainderSq
        (bernoulliPiMeasure n p) (bernoulliPiMeasure n (p + h)) h U_pi := by
  let Q0 : Measure ℕ := (bernoulliPiMeasure n p).map (boolSumNat n)
  let Q1 : Measure ℕ := (bernoulliPiMeasure n (p + h)).map (boolSumNat n)
  have hQ0_fin : IsFiniteMeasure Q0 := inferInstance
  have hQ1_fin : IsFiniteMeasure Q1 := inferInstance
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (ac_count_nat Q0) (ac_count_nat Q1) h u_nat,
    MeasureTheory.dqmRemainderSq_eq_integral_of_ac
      (ac_count_finBool n _) (ac_count_finBool n _) h U_pi]
  simp_rw [rnDeriv_count_self]
  let F : ℕ → ℝ := fun k ↦
    (√((Q1 {k}).toReal) - √((Q0 {k}).toReal) - (h / 2) * u_nat k * √((Q0 {k}).toReal)) ^ 2
  have hzero_outside : ∀ k ∉ Finset.Iic n, F k = 0 := by
    intro k hk
    have hnk : n < k := Nat.lt_of_not_ge (Finset.mem_Iic.not.mp hk)
    have hempty : boolSumNat n ⁻¹' {k} = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      have hle := boolSumNat_le n x
      omega
    have hq0 : Q0 {k} = 0 := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        hempty, measure_empty]
    have hq1 : Q1 {k} = 0 := by
      rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
        hempty, measure_empty]
    simp [F, hq0, hq1]
  have hind : F = Set.indicator (Finset.Iic n : Set ℕ) F := by
    ext k
    by_cases hk : k ∈ Finset.Iic n
    · exact (Set.indicator_of_mem hk F).symm
    · exact (hzero_outside k hk).trans (Set.indicator_of_notMem hk F).symm
  have hF_int : Integrable F Measure.count := by
    rw [hind, integrable_indicator_iff (Finset.Iic n).measurableSet,
      ← (Finset.Iic n : Set ℕ).biUnion_of_singleton,
      integrableOn_finite_biUnion (Finset.Iic n).finite_toSet]
    exact fun k _ ↦ integrableOn_singleton (by simp)
      (by rw [Measure.count_singleton]; exact ENNReal.one_lt_top)
  change (∫ k, F k ∂Measure.count) ≤ _
  rw [integral_countable hF_int, integral_count]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [tsum_eq_sum hzero_outside]
  have hmaps : ∀ x ∈ (Finset.univ : Finset (Fin n → Bool)), boolSumNat n x ∈ Finset.Iic n :=
    fun x _ ↦ Finset.mem_Iic.mpr (boolSumNat_le n x)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ n := Finset.mem_Iic.mp hk
  let S_k : Finset (Fin n → Bool) := Finset.univ.filter (fun x ↦ boolSumNat n x = k)
  let a : (Fin n → Bool) → ℝ := fun x ↦ (bernoulliPiMeasure n p {x}).toReal
  let b : (Fin n → Bool) → ℝ := fun x ↦ (bernoulliPiMeasure n (p + h) {x}).toReal
  have ha_sum : (Q0 {k}).toReal = ∑ x ∈ S_k, a x := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    have hpre : boolSumNat n ⁻¹' {k} =
        {x : Fin n → Bool | decide (boolSumNat n x = k) = true} := by
      ext x; simp
    rw [hpre, measure_fintype_eq_sum_bool]
    have hfilt : Finset.univ.filter (fun x : Fin n → Bool ↦ decide (boolSumNat n x = k) = true) =
        S_k := by
      ext x; simp [S_k]
    rw [hfilt, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
  have hb_sum : (Q1 {k}).toReal = ∑ x ∈ S_k, b x := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k)]
    have hpre : boolSumNat n ⁻¹' {k} =
        {x : Fin n → Bool | decide (boolSumNat n x = k) = true} := by
      ext x; simp
    rw [hpre, measure_fintype_eq_sum_bool]
    have hfilt : Finset.univ.filter (fun x : Fin n → Bool ↦ decide (boolSumNat n x = k) = true) =
        S_k := by
      ext x; simp [S_k]
    rw [hfilt, ENNReal.toReal_sum (fun x _ ↦ measure_ne_top _ _)]
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hden : 0 < p * (1 - p) := mul_pos hp.1 h1p
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hscore_bd : |binomialScoreFun n p k| ≤ (n : ℝ) / (p * (1 - p)) := by
    rw [binomialScoreFun_apply, abs_div, abs_of_pos hden]
    refine div_le_div_of_nonneg_right ?_ hden.le
    rw [abs_sub_le_iff]
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk_le
    constructor <;> nlinarith [hp.1, hp.2]
  have hc_nonneg : 0 ≤ 1 + (h / 2) * binomialScoreFun n p k := by
    have habs : |(h / 2) * binomialScoreFun n p k| ≤ 1 := by
      rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      calc (|h| / 2) * |binomialScoreFun n p k|
          ≤ ((p * (1 - p) / n) / 2) * ((n : ℝ) / (p * (1 - p))) :=
            mul_le_mul (div_le_div_of_nonneg_right hh two_pos.le) hscore_bd
              (abs_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hn_pos.ne', hp.1.ne', h1p.ne']
        _ ≤ 1 := by norm_num
    linarith [(abs_le.mp habs).1]
  have hineq := fiber_cauchy_schwarz_ineq S_k a b
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ _ ↦ ENNReal.toReal_nonneg)
    (1 + (h / 2) * binomialScoreFun n p k) hc_nonneg
  rw [← ha_sum, ← hb_sum] at hineq
  have hlhs_eq : F k =
      (√((Q1 {k}).toReal) - (1 + (h / 2) * binomialScoreFun n p k) * √((Q0 {k}).toReal)) ^ 2 := by
    dsimp only [F]
    rw [hu_nat k hk_le]
    ring
  have hrhs_eq : ∑ x ∈ S_k, (√(b x) - (1 + (h / 2) * binomialScoreFun n p k) * √(a x)) ^ 2 =
      ∑ x ∈ S_k, (√((bernoulliPiMeasure n (p + h) {x}).toReal) -
        √((bernoulliPiMeasure n p {x}).toReal) -
        (h / 2) * U_pi x * √((bernoulliPiMeasure n p {x}).toReal)) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : boolSumNat n x = k := (Finset.mem_filter.mp hx).2
    rw [hU_pi x, hxk]
    dsimp only [a, b]
    ring
  rw [hlhs_eq, ← hrhs_eq]
  exact hineq

private lemma bernoulliScoreFun_eq_sub_div {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (b : Bool) :
    bernoulliScoreFun p b = ((if b then (1 : ℝ) else 0) - p) / (p * (1 - p)) := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  cases b <;> simp <;> field_simp [hp0, h1p]

private lemma bernoulliScore_eq_of_mem_Ioo {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (b : Bool) :
    bernoulliScore p b = bernoulliScoreFun p b := by
  by_contra hne
  have hle : bernoulliParamMeasure p {b} ≤ 0 :=
    ae_iff.mp (coeFn_bernoulliScore p) ▸ measure_mono (Set.singleton_subset_iff.mpr hne)
  cases b with
  | true =>
      exact (ENNReal.ofReal_pos.mpr hp.1).not_ge (bernoulliParamMeasure_singleton_true p ▸ hle)
  | false =>
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp.2)).not_ge
        (bernoulliParamMeasure_singleton_false p ▸ hle)

/-- For every $n > 0$ and $p \in (0, 1)$, the real-valued Binomial family `binomialRealMeasure n`
is differentiable in quadratic mean at $p$ with score `binomialScore n p` (representing
$y \mapsto (y - np)/(p(1 - p))$). -/
theorem hasScoreAt_binomialRealMeasure {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.HasScoreAt (binomialRealMeasure n) p (binomialScore n p) := by
  have hP0 : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure ⟨hp.1.le, hp.2.le⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let δ : ℝ := min (min p (1 - p)) (p * (1 - p) / n)
  have hδ : 0 < δ := lt_min (lt_min hp.1 h1p) (div_pos (mul_pos hp.1 h1p) hn_pos)
  have hball : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < δ := by
    have hcont : Continuous (fun h : ℝ ↦ |h|) := continuous_abs
    have h0 : |((0 : ℝ))| < δ := by simpa using hδ
    exact hcont.continuousAt.eventually_lt tendsto_const_nhds h0
  have hnhds_Ioo : ∀ᶠ h in 𝓝 (0 : ℝ), p + h ∈ Set.Ioo 0 1 := by
    refine hball.mono fun h hh ↦ ?_
    have h1 : |h| < p := lt_of_lt_of_le hh (min_le_of_left_le (min_le_left _ _))
    have h2 : |h| < 1 - p := lt_of_lt_of_le hh (min_le_of_left_le (min_le_right _ _))
    rw [abs_lt] at h1 h2
    exact ⟨by linarith, by linarith⟩
  refine hasScoreAt_iff.mpr ⟨hP0, hnhds_Ioo.mono fun _ hh ↦
    isProbabilityMeasure_binomialRealMeasure ⟨hh.1.le, hh.2.le⟩, ?_⟩
  have hB : HasScoreAt bernoulliParamMeasure p (bernoulliScore p) :=
    hasScoreAt_bernoulliParamMeasure hp
  let U_pi : Lp ℝ 2 (bernoulliPiMeasure n p) :=
    (hB.memLp_pi_sum (Fin n)).toLp (fun x : Fin n → Bool ↦ ∑ i : Fin n, bernoulliScore p (x i))
  have hpi : HasScoreAt (bernoulliPiMeasure n) p U_pi := hB.pi (ι := Fin n)
  have hU_pi_eq : ∀ x : Fin n → Bool,
      U_pi x = binomialScoreFun n p (boolSumNat n x) := by
    intro x
    have hx_ae : U_pi x = ∑ i : Fin n, bernoulliScore p (x i) := by
      by_contra hne
      have hle : bernoulliPiMeasure n p {x} ≤ 0 :=
        ae_iff.mp (MemLp.coeFn_toLp (hB.memLp_pi_sum (Fin n))) ▸
          measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [bernoulliPiMeasure_singleton n ⟨hp.1.le, hp.2.le⟩ x] at hle
      have hpos : 0 < p ^ (boolSumNat n x) * (1 - p) ^ (n - boolSumNat n x) :=
        mul_pos (pow_pos hp.1 _) (pow_pos h1p _)
      exact (ENNReal.ofReal_pos.mpr hpos).not_ge hle
    rw [hx_ae]
    have hterm : ∀ i : Fin n,
        bernoulliScore p (x i) = ((if x i then (1 : ℝ) else 0) - p) / (p * (1 - p)) := by
      intro i
      rw [bernoulliScore_eq_of_mem_Ioo hp (x i), bernoulliScoreFun_eq_sub_div hp (x i)]
    simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← boolSumReal_eq_natCast, binomialScoreFun_apply]
    rfl
  let Q0 : Measure ℕ := (bernoulliPiMeasure n p).map (boolSumNat n)
  have hQ0_eq : Q0 = ProbabilityTheory.binomial n ⟨p, ⟨hp.1.le, hp.2.le⟩⟩ :=
    (binomial_eq_map_bernoulliPiMeasure n ⟨hp.1.le, hp.2.le⟩).symm
  have hmem_nat : MemLp (fun k : ℕ ↦ binomialScoreFun n p k) 2 Q0 := by
    rw [hQ0_eq]
    refine (memLp_two_iff_integrable_sq StronglyMeasurable.of_discrete.aestronglyMeasurable).mpr ?_
    exact ProbabilityTheory.integrable_binomial _
  let u_nat : Lp ℝ 2 Q0 := hmem_nat.toLp (fun k : ℕ ↦ binomialScoreFun n p k)
  have hu_nat_eq : ∀ k ≤ n, u_nat k = binomialScoreFun n p k := by
    intro k hk
    by_contra hne
    have hle : Q0 {k} ≤ 0 :=
      ae_iff.mp (MemLp.coeFn_toLp hmem_nat) ▸ measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [hQ0_eq, ProbabilityTheory.binomial_singleton] at hle
    have hchoose : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hpos : 0 < (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) :=
      mul_pos (mul_pos hchoose (pow_pos hp.1 k)) (pow_pos h1p (n - k))
    exact (ENNReal.ofReal_pos.mpr hpos).not_ge hle
  have hbin_map_eq : ∀ t ∈ Set.Ioo 0 1,
      binomialRealMeasure n t = ((bernoulliPiMeasure n t).map (boolSumNat n)).map Nat.cast := by
    intro t ht
    rw [binomialRealMeasure_of_mem_Icc n ⟨ht.1.le, ht.2.le⟩,
      binomial_eq_map_bernoulliPiMeasure n ⟨ht.1.le, ht.2.le⟩]
  have hscore_ae : (fun k : ℕ ↦ (hbin_map_eq p hp ▸ binomialScore n p) (k : ℝ)) =ᵐ[Q0] u_nat := by
    have hle_ae : ∀ᵐ k ∂Q0, k ≤ n := by
      rw [hQ0_eq]
      exact ProbabilityTheory.ae_le_of_hasLaw_binomial
        (HasLaw.id (μ := Bin(n, ⟨p, ⟨hp.1.le, hp.2.le⟩⟩)))
    filter_upwards [hle_ae] with k hk
    have hcast_eq : ∀ (μ₁ μ₂ : Measure ℝ) (heq : μ₁ = μ₂) (g : Lp ℝ 2 μ₁) (y : ℝ),
        (heq ▸ g) y = g y := by
      intro μ₁ μ₂ heq g y
      cases heq
      rfl
    rw [hcast_eq _ _ (hbin_map_eq p hp) (binomialScore n p) (k : ℝ),
      binomialScore_apply_natCast hk hp, hu_nat_eq k hk]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpi.tendsto_dqmRemainderSq
    (Eventually.of_forall fun h ↦
      mul_nonneg (sq_nonneg _) (MeasureTheory.dqmRemainderSq_nonneg _ _ _ _)) ?_
  filter_upwards [nhdsWithin_le_nhds hball, nhdsWithin_le_nhds hnhds_Ioo] with h hh_ball hh_Ioo
  have hh_bd : |h| ≤ p * (1 - p) / n := le_of_lt (lt_of_lt_of_le hh_ball (min_le_right _ _))
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h⁻¹)
  rw [dqmRemainderSq_congr (hbin_map_eq p hp) (hbin_map_eq (p + h) hh_Ioo) h (binomialScore n p),
    dqmRemainderSq_map_natCast Q0 ((bernoulliPiMeasure n (p + h)).map (boolSumNat n))
      h (hbin_map_eq p hp ▸ binomialScore n p) u_nat hscore_ae]
  exact dqmRemainderSq_map_boolSumNat_le hn hp hh_bd u_nat U_pi hu_nat_eq hU_pi_eq

/-- Exact extended-real Fisher information of `binomialRealMeasure n` at $p \in (0, 1)$:
$I_P(p) = \frac{n}{p(1 - p)}$. -/
theorem fisherInfo_binomialRealMeasure {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    InformationTheory.fisherInfo (binomialRealMeasure n) p =
      ENNReal.ofReal (n / (p * (1 - p))) := by
  have : IsProbabilityMeasure (binomialRealMeasure n p) :=
    isProbabilityMeasure_binomialRealMeasure ⟨hp.1.le, hp.2.le⟩
  have hscore := hasScoreAt_binomialRealMeasure hn hp
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hden : p * (1 - p) ≠ 0 := (mul_pos hp.1 h1p).ne'
  rw [hscore.fisherInfo_eq]
  congr 1
  rw [← hscore.toReal_fisherInfo, hscore.toReal_fisherInfo_eq_variance,
    variance_congr (coeFn_binomialScore n p)]
  have hfn : binomialScoreFun n p =
      fun y : ℝ ↦ (1 / (p * (1 - p))) * y + (-(n * p) / (p * (1 - p))) := by
    ext y
    rw [binomialScoreFun_apply]
    ring
  rw [hfn, variance_add_const
    ((integrable_binomialRealMeasure n p _).const_mul _).aestronglyMeasurable,
    variance_const_mul, variance_binomialRealMeasure_id ⟨hp.1.le, hp.2.le⟩]
  field_simp [hden]

/-- Exact real-valued Fisher information of `binomialRealMeasure n` at $p \in (0, 1)$:
$I_P(p) = \frac{n}{p(1 - p)}$. -/
theorem toReal_fisherInfo_binomialRealMeasure {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal = n / (p * (1 - p)) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hnn : 0 ≤ (n : ℝ) / (p * (1 - p)) :=
    div_nonneg (Nat.cast_nonneg n) (mul_pos hp.1 h1p).le
  rw [fisherInfo_binomialRealMeasure hn hp, ENNReal.toReal_ofReal hnn]

/-- Strict positivity of `(fisherInfo (binomialRealMeasure n) p).toReal` for $0 < n$ and
$p \in (0, 1)$. -/
theorem fisherInfo_binomialRealMeasure_pos {n : ℕ} (hn : 0 < n)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < (InformationTheory.fisherInfo (binomialRealMeasure n) p).toReal := by
  rw [toReal_fisherInfo_binomialRealMeasure hn hp]
  exact div_pos (Nat.cast_pos.mpr hn) (mul_pos hp.1 (sub_pos.mpr hp.2))

/-- Quadratic-mean score of the log-odds Binomial family
$\theta \mapsto \mathrm{Bin}(n, p_\Theta(\theta))$ at every $\theta \in \mathbb{R}$. -/
theorem hasScoreAt_binomialLogOddsMeasure {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    InformationTheory.HasScoreAt (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ
      ((pOfLogOdds θ * (1 - pOfLogOdds θ)) • binomialScore n (pOfLogOdds θ)) :=
  (hasScoreAt_binomialRealMeasure hn (pOfLogOdds_mem_Ioo θ)).comp_hasDerivAt
    (hasDerivAt_pOfLogOdds θ)

/-- Almost-everywhere evaluation of the log-odds Binomial score as
$y \mapsto y - n p_\Theta(\theta)$. -/
theorem coeFn_binomialLogOddsScore (n : ℕ) (θ : ℝ) :
    (((pOfLogOdds θ * (1 - pOfLogOdds θ)) • binomialScore n (pOfLogOdds θ) :
      Lp ℝ 2 (binomialRealMeasure n (pOfLogOdds θ))) : ℝ → ℝ) =ᵐ[
        binomialRealMeasure n (pOfLogOdds θ)]
      fun y ↦ y - n * pOfLogOdds θ := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hden : pOfLogOdds θ * (1 - pOfLogOdds θ) ≠ 0 :=
    (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
  filter_upwards [Lp.coeFn_smul (pOfLogOdds θ * (1 - pOfLogOdds θ))
    (binomialScore n (pOfLogOdds θ)), coeFn_binomialScore n (pOfLogOdds θ)] with y hsmul hscore
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hscore, binomialScoreFun_apply, mul_div_cancel₀ _ hden]

/-- Extended-real Fisher information of the log-odds Binomial family at $\theta \in \mathbb{R}$:
$I_\Theta(\theta) = n p_\Theta(\theta)(1 - p_\Theta(\theta))$. -/
theorem fisherInfo_binomialLogOddsMeasure {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    InformationTheory.fisherInfo (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ =
      ENNReal.ofReal (n * pOfLogOdds θ * (1 - pOfLogOdds θ)) := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hp0 : pOfLogOdds θ ≠ 0 := hp.1.ne'
  have h1p0 : 1 - pOfLogOdds θ ≠ 0 := (sub_pos.mpr hp.2).ne'
  rw [(hasScoreAt_binomialRealMeasure hn hp).fisherInfo_comp_hasDerivAt
    (hasDerivAt_pOfLogOdds θ), fisherInfo_binomialRealMeasure hn hp,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hp0, h1p0]

/-- Real-valued Fisher information of the log-odds Binomial family at $\theta \in \mathbb{R}$:
$I_\Theta(\theta) = n p_\Theta(\theta)(1 - p_\Theta(\theta))$. -/
theorem toReal_fisherInfo_binomialLogOddsMeasure {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    (InformationTheory.fisherInfo (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ).toReal =
      n * pOfLogOdds θ * (1 - pOfLogOdds θ) := by
  have hp := pOfLogOdds_mem_Ioo θ
  have hnn : 0 ≤ (n : ℝ) * pOfLogOdds θ * (1 - pOfLogOdds θ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hp.1.le) (sub_nonneg.mpr hp.2.le)
  rw [fisherInfo_binomialLogOddsMeasure hn θ, ENNReal.toReal_ofReal hnn]

/-- Strict positivity of `(fisherInfo (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ).toReal`
for $0 < n$ and $\theta \in \mathbb{R}$. -/
theorem fisherInfo_binomialLogOddsMeasure_pos {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    0 < (InformationTheory.fisherInfo (fun s ↦ binomialRealMeasure n (pOfLogOdds s)) θ).toReal := by
  have hp := pOfLogOdds_mem_Ioo θ
  rw [toReal_fisherInfo_binomialLogOddsMeasure hn θ]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hn) hp.1) (sub_pos.mpr hp.2)

end BinomialScore

/-- Completeness of the Binomial family `{Bin(n, p) : p ∈ (0, 1)}` on `{0, 1, ..., n}`:
any function `f : ℝ → ℝ` with zero expectation under `binomialRealMeasure n p` for all
`p ∈ (0, 1)` vanishes at every `k ∈ {0, 1, ..., n}`. -/
theorem binomialRealMeasure_complete {n : ℕ} {f : ℝ → ℝ}
    (hzero : ∀ p ∈ Set.Ioo (0 : ℝ) 1, ∫ y, f y ∂(binomialRealMeasure n p) = 0) :
    ∀ k ≤ n, f (k : ℝ) = 0 := by
  let P : Polynomial ℝ :=
    ∑ k ∈ Finset.Iic n, Polynomial.C (f (k : ℝ) * (n.choose k : ℝ)) * Polynomial.X ^ k
  have hroot : ∀ t ∈ Set.Ioi (0 : ℝ), P.IsRoot t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have h1t : 0 < 1 + t := by positivity
    let p : ℝ := t / (1 + t)
    have hp : p ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos ht_pos h1t, (div_lt_one h1t).mpr (lt_one_add t)⟩
    have h1p : 1 - p = 1 / (1 + t) := by
      dsimp [p]
      field_simp [h1t.ne']
      ring
    have hint := hzero p hp
    rw [integral_binomialRealMeasure n ⟨hp.1.le, hp.2.le⟩ f] at hint
    rw [Polynomial.IsRoot, ← Polynomial.coe_evalRingHom, map_sum]
    simp_rw [Polynomial.coe_evalRingHom]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hmul : (1 + t) ^ n *
        (∑ k ∈ Finset.Iic n, ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) • f k) =
        ∑ k ∈ Finset.Iic n, f (k : ℝ) * (n.choose k : ℝ) * t ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Finset.mem_Iic.mp hk
      have hpow : (1 + t) ^ n = (1 + t) ^ k * (1 + t) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hk_le]
      rw [smul_eq_mul, h1p, hpow]
      dsimp [p]
      rw [div_pow, div_pow, one_pow]
      have hk_ne : (1 + t) ^ k ≠ 0 := pow_ne_zero k h1t.ne'
      have hnk_ne : (1 + t) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) h1t.ne'
      field_simp [hk_ne, hnk_ne]
    rw [← hmul, hint, mul_zero]
  have hinf : Set.Infinite {t : ℝ | P.IsRoot t} :=
    (Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ hroot t ht
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P hinf
  intro k hk
  have hcoeff0 : P.coeff k = 0 := by rw [hP0, Polynomial.coeff_zero]
  have hcoeff_eq : P.coeff k = f (k : ℝ) * (n.choose k : ℝ) := by
    dsimp [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [Finset.mem_Iic.mpr hk]
  rw [hcoeff_eq] at hcoeff0
  have hchoose_ne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  exact (mul_eq_zero.mp hcoeff0).resolve_right hchoose_ne

/-- Almost every point under `binomialRealMeasure n p` (for $p \in [0, 1]$) is a natural number
$k \le n$. -/
theorem binomialRealMeasure_ae_le_nat (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    ∀ᵐ y ∂(binomialRealMeasure n p), ∃ k ≤ n, y = (k : ℝ) := by
  rw [binomialRealMeasure_of_mem_Icc n hp]
  have hset : {y : ℝ | ∃ k ≤ n, y = (k : ℝ)} =
      (((Finset.Iic n).image (Nat.cast : ℕ → ℝ)) : Set ℝ) := by
    ext y
    simp [eq_comm]
  have hmeas : MeasurableSet {y : ℝ | ∃ k ≤ n, y = (k : ℝ)} := by
    rw [hset]
    exact Finset.measurableSet _
  rw [ae_map_iff Measurable.of_discrete.aemeasurable hmeas]
  have hle : ∀ᵐ k ∂(ProbabilityTheory.binomial n ⟨p, hp⟩), k ≤ n :=
    ProbabilityTheory.ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(n, ⟨p, hp⟩)))
  filter_upwards [hle] with k hk
  exact ⟨k, hk, rfl⟩

/-- The real-valued Binomial family $\{\mathrm{Bin}(n, p) : p \in (0, 1)\}$ is complete in the
canonical sense `ProbabilityTheory.IsCompleteFamily`. -/
theorem isCompleteFamily_binomialRealMeasure (n : ℕ) :
    ProbabilityTheory.IsCompleteFamily
      (fun p : Set.Ioo (0 : ℝ) 1 ↦ binomialRealMeasure n p.1) := by
  rw [ProbabilityTheory.isCompleteFamily_iff]
  intro g _ hzero p
  have hg : ∀ k ≤ n, g (k : ℝ) = 0 :=
    binomialRealMeasure_complete fun q hq ↦ hzero ⟨q, hq⟩
  filter_upwards [binomialRealMeasure_ae_le_nat n ⟨p.2.1.le, p.2.2.le⟩] with y hy
  rcases hy with ⟨k, hk, rfl⟩
  exact hg k hk

/-- The sample sum $x \mapsto \sum_{i = 1}^n \mathbf{1}_{x_i = \mathrm{true}}$ is a sufficient
statistic for $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials ($p \in (0, 1)$). -/
theorem isSufficientStatistic_boolSum_bernoulli (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Set.Ioo (0 : ℝ) 1 ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p.1)
      (fun x : Fin n → Bool ↦ ∑ i : Fin n, if x i then (1 : ℝ) else 0) := by
  have : ∀ p : Set.Ioo (0 : ℝ) 1,
      IsProbabilityMeasure
        (Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p.1) := by
    intro p
    have : IsProbabilityMeasure (InformationTheory.bernoulliParamMeasure p.1) :=
      InformationTheory.isProbabilityMeasure_bernoulliParamMeasure ⟨p.2.1.le, p.2.2.le⟩
    infer_instance
  refine ProbabilityTheory.isSufficientStatistic_of_factorization Measurable.of_discrete ?_
  refine ⟨fun _ ↦ 1,
    fun p t ↦ ENNReal.ofReal (p.1 ^ (Nat.floor t) * (1 - p.1) ^ (n - Nat.floor t)),
    fun _ ↦ ENNReal.one_ne_top, fun p x ↦ ?_⟩
  rw [one_mul]
  change bernoulliPiMeasure n p.1 {x} =
    ENNReal.ofReal (p.1 ^ (Nat.floor (boolSumReal n x)) *
      (1 - p.1) ^ (n - Nat.floor (boolSumReal n x)))
  rw [bernoulliPiMeasure_singleton n ⟨p.2.1.le, p.2.2.le⟩ x, boolSumReal_eq_natCast,
    Nat.floor_natCast]

/-- The squared sample sum $x \mapsto (\sum_{i = 1}^n \mathbf{1}_{x_i = \mathrm{true}})^2$ is a
sufficient statistic for $n$ i.i.d. $\mathrm{Bernoulli}(p)$ trials ($p \in (0, 1)$). -/
theorem isSufficientStatistic_boolSum_sq_bernoulli (n : ℕ) :
    ProbabilityTheory.IsSufficientStatistic
      (fun p : Set.Ioo (0 : ℝ) 1 ↦
        Measure.pi fun _ : Fin n ↦ InformationTheory.bernoulliParamMeasure p.1)
      (fun x : Fin n → Bool ↦ (∑ i : Fin n, if x i then (1 : ℝ) else 0) ^ 2) := by
  have hs : (Nat.cast '' (Set.Iic n : Set ℕ) : Set ℝ).Countable :=
    (Set.finite_Iic n).countable.image Nat.cast
  have hs_ne : (Nat.cast '' (Set.Iic n : Set ℕ) : Set ℝ).Nonempty :=
    ⟨0, 0, Set.mem_Iic.mpr (Nat.zero_le n), Nat.cast_zero⟩
  have hTs : ∀ x : Fin n → Bool,
      (∑ i : Fin n, if x i then (1 : ℝ) else 0) ∈ (Nat.cast '' (Set.Iic n : Set ℕ) : Set ℝ) :=
    fun x ↦ ⟨boolSumNat n x, Set.mem_Iic.mpr (boolSumNat_le n x), (boolSumReal_eq_natCast n x).symm⟩
  have hsq_inj : Set.InjOn (fun y : ℝ ↦ y ^ 2) (Nat.cast '' (Set.Iic n : Set ℕ) : Set ℝ) := by
    rintro _ ⟨a, _, rfl⟩ _ ⟨b, _, rfl⟩ hab
    exact (sq_eq_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg b)).mp hab
  have hcomp := (isSufficientStatistic_boolSum_bernoulli n).comp_of_injectiveOn
    (hT_meas := Measurable.of_discrete) (s := Nat.cast '' (Set.Iic n : Set ℕ))
    hs hs_ne hTs (f := fun y : ℝ ↦ y ^ 2) (continuous_pow 2).measurable hsq_inj
  exact hcomp

end Papers.arxiv_2208_03630
