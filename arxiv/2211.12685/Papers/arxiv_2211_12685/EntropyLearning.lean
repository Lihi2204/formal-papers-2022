module

public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# MSE Minimization as Conditional Differential Entropy Learning

Formalization of Section 2 (`\label{MSEasDifferentialEntropyLn}`) of
Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao Liu, Wei Shao, Yusen He, and Yaohua Wang,
*Mutual Information Learned Regressor: an Information-theoretic Viewpoint of Training Regression
Systems* (`arXiv:2211.12685v1`), reusing `InformationTheory.densityRelEntropy` from
`PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic`.

## Main declarations

- `Papers.arxiv_2211_12685.gaussianCondDensity`,
  `Papers.arxiv_2211_12685.gaussianCondDensity_eq_gaussianPDFReal`,
  `Papers.arxiv_2211_12685.empiricalMSE`,
  `Papers.arxiv_2211_12685.empiricalGaussianNLL`,
  `Papers.arxiv_2211_12685.neg_avg_log_prod_gaussianCondDensity_eq_empiricalGaussianNLL`,
  `Papers.arxiv_2211_12685.empiricalGaussianNLL_eq_const_add_half_mse`,
  `Papers.arxiv_2211_12685.empiricalGaussianNLL_le_iff_empiricalMSE_le`:
  equivalence of empirical mean squared error minimization and unit-variance Gaussian conditional
  negative log-likelihood minimization.
- `Papers.arxiv_2211_12685.condDiffEntropyDensity`,
  `Papers.arxiv_2211_12685.condCrossDiffEntropyDensity`,
  `Papers.arxiv_2211_12685.condDiffEntropy_le_condCrossDiffEntropy`,
  `Papers.arxiv_2211_12685.condDiffEntropy_eq_condCrossDiffEntropy_iff`,
  `Papers.arxiv_2211_12685.condDiffEntropy_le_empirical_condCrossDiffEntropy`,
  `Papers.arxiv_2211_12685.condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff`,
  `Papers.arxiv_2211_12685.condDiffEntropy_le_iInf_empirical_condCrossDiffEntropy`:
  conditional differential entropy learning via conditional cross-entropy minimization.
- `Papers.arxiv_2211_12685.diffEntropyDensity`,
  `Papers.arxiv_2211_12685.crossDiffEntropyDensity`,
  `Papers.arxiv_2211_12685.diffEntropy_le_crossDiffEntropy`,
  `Papers.arxiv_2211_12685.diffEntropy_eq_crossDiffEntropy_iff`,
  `Papers.arxiv_2211_12685.diffEntropy_le_empirical_crossDiffEntropy`,
  `Papers.arxiv_2211_12685.diffEntropy_eq_empirical_crossDiffEntropy_iff`,
  `Papers.arxiv_2211_12685.diffEntropy_le_iInf_empirical_crossDiffEntropy`:
  differential entropy learning via cross-entropy minimization.

## Source correspondence

- `\label{Eq:RegressionL2}`, `\label{Eq:LblEtrpLn}`, `\label{Eq:MSE_eqvlt}`:
  `gaussianCondDensity`, `gaussianCondDensity_eq_gaussianPDFReal`, `prod_gaussianCondDensity`,
  `empiricalMSE`, `empiricalGaussianNLL`,
  `neg_avg_log_prod_gaussianCondDensity_eq_empiricalGaussianNLL`,
  `empiricalGaussianNLL_eq_const_add_half_mse`, `empiricalGaussianNLL_le_iff_empiricalMSE_le`.
- `\label{Thm:CndtDiffEtrpLnViaCrsDiffEtrpMin}`, `\label{Eq:CndtCrsDiffEntrp}`,
  `\label{Eq:CndtCrsDiffEntrp_Emprc}`: `condDiffEntropyDensity`, `condCrossDiffEntropyDensity`,
  `condCrossDiffEntropyDensity_eq_add_condKlDiv`, `condDiffEntropy_le_condCrossDiffEntropy`,
  `condDiffEntropy_eq_condCrossDiffEntropy_iff`, `condDiffEntropy_le_iInf_condCrossDiffEntropy`,
  `condCrossDiffEntropyDensity_empirical_eq`, `condDiffEntropy_le_empirical_condCrossDiffEntropy`,
  `condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff`,
  `condDiffEntropy_le_iInf_empirical_condCrossDiffEntropy`.
- `\label{Thm:DiffEtrpLnViaCrsEtrpMin}`: `diffEntropyDensity`, `crossDiffEntropyDensity`,
  `crossDiffEntropyDensity_eq_add_klDiv`, `diffEntropy_le_crossDiffEntropy`,
  `diffEntropy_eq_crossDiffEntropy_iff`, `diffEntropy_le_iInf_crossDiffEntropy`,
  `crossDiffEntropyDensity_empirical_eq`, `diffEntropy_le_empirical_crossDiffEntropy`,
  `diffEntropy_eq_empirical_crossDiffEntropy_iff`,
  `diffEntropy_le_iInf_empirical_crossDiffEntropy`.

## Formalization notes

In `\label{Thm:CndtDiffEtrpLnViaCrsDiffEtrpMin}` and `\label{Thm:DiffEtrpLnViaCrsEtrpMin}`, the
reweighted empirical densities used in the appendix proofs are `p^g_X = R_X \hat{p}_X = p_X`,
`p^g_{Y|X} = R_{Y|X} \hat{p}_{Y|X} = p_{Y|X}`, `q^g_{Y|X} = q_{Y|X} / R_{Y|X}` and
`p^g_Y = R_Y \hat{p}_Y = p_Y`, `q^g_Y = q_Y / R_Y`, with conditional equality characterization
`p_{Y|X} = \hat{p}_{Y|X} = q_{Y|X}` almost everywhere. See `Papers/arxiv_2211_12685/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2211_12685

/-! ### 1. Equivalence of MSE and Unit-Variance Gaussian Conditional NLL -/

section MSEAndGaussianNLL

/-- Unit-variance Gaussian conditional density `(2π)^(-1/2) exp(-1/2 (y - μ)^2)`. -/
def gaussianCondDensity (μ y : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (y - μ) ^ 2)

lemma gaussianCondDensity_def (μ y : ℝ) :
    gaussianCondDensity μ y =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (y - μ) ^ 2) := by
  unfold gaussianCondDensity; rfl

lemma gaussianCondDensity_pos (μ y : ℝ) : 0 < gaussianCondDensity μ y := by
  rw [gaussianCondDensity_def]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)

/-- For unit variance, `gaussianCondDensity μ y` coincides with Mathlib's
`ProbabilityTheory.gaussianPDFReal μ 1 y` (`\label{Eq:LblEtrpLn}`). -/
theorem gaussianCondDensity_eq_gaussianPDFReal (μ y : ℝ) :
    gaussianCondDensity μ y = ProbabilityTheory.gaussianPDFReal μ 1 y := by
  rw [gaussianCondDensity_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one]
  congr 2
  ring

/-- Negative log-density `-log q_{Y|X}(y | x)` for the unit-variance Gaussian model equals
`1/2 log(2π) + 1/2 (y - μ)^2`. -/
theorem neg_log_gaussianCondDensity (μ y : ℝ) :
    -Real.log (gaussianCondDensity μ y) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * (y - μ) ^ 2 := by
  rw [gaussianCondDensity_def, Real.log_mul
    (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Joint conditional likelihood across `N` independent Gaussian observations. -/
theorem prod_gaussianCondDensity {N : ℕ} (μ y : Fin N → ℝ) :
    ∏ i : Fin N, gaussianCondDensity (μ i) (y i) =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ N *
        Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin N, (y i - μ i) ^ 2) := by
  simp only [gaussianCondDensity_def, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum]

/-- Empirical mean squared error `(1 / N) ∑_{i=1}^N (f(x_i) - y_i)^2`. -/
def empiricalMSE {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - y i) ^ 2

lemma empiricalMSE_def {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    empiricalMSE f x y = (N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - y i) ^ 2 := by
  unfold empiricalMSE; rfl

/-- Empirical average negative log-likelihood under the unit-variance Gaussian model. -/
def empiricalGaussianNLL {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gaussianCondDensity (f (x i)) (y i))

lemma empiricalGaussianNLL_def {α : Type*} {N : ℕ} (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    empiricalGaussianNLL f x y =
      -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gaussianCondDensity (f (x i)) (y i)) := by
  unfold empiricalGaussianNLL; rfl

/-- Average negative log-likelihood of the joint Gaussian product equals `empiricalGaussianNLL`. -/
theorem neg_avg_log_prod_gaussianCondDensity_eq_empiricalGaussianNLL {α : Type*} {N : ℕ}
    (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    -(N : ℝ)⁻¹ * Real.log (∏ i : Fin N, gaussianCondDensity (f (x i)) (y i)) =
      empiricalGaussianNLL f x y := by
  rw [empiricalGaussianNLL_def, Real.log_prod fun i _ ↦ (gaussianCondDensity_pos _ _).ne']

/-- Exact affine identity connecting empirical Gaussian NLL and empirical MSE (`N > 0`). -/
theorem empiricalGaussianNLL_eq_const_add_half_mse {α : Type*} {N : ℕ} (hN : 0 < N)
    (f : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    empiricalGaussianNLL f x y =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi) + (1 / 2 : ℝ) * empiricalMSE f x y := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [empiricalGaussianNLL_def, empiricalMSE_def]
  have hsum : -∑ i : Fin N, Real.log (gaussianCondDensity (f (x i)) (y i)) =
      (N : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
        (1 / 2 : ℝ) * ∑ i : Fin N, (f (x i) - y i) ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [neg_log_gaussianCondDensity, sub_sq_comm (y _) (f (x _))]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  calc -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (gaussianCondDensity (f (x i)) (y i))
      = (N : ℝ)⁻¹ * (-∑ i : Fin N, Real.log (gaussianCondDensity (f (x i)) (y i))) := by ring
    _ = (N : ℝ)⁻¹ * ((N : ℝ) * ((1 / 2 : ℝ) * Real.log (2 * Real.pi)) +
          (1 / 2 : ℝ) * ∑ i : Fin N, (f (x i) - y i) ^ 2) := by rw [hsum]
    _ = (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
          (1 / 2 : ℝ) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f (x i) - y i) ^ 2) := by
        field_simp [hN0]

/-- Order equivalence of empirical Gaussian NLL and empirical MSE objectives (`N > 0`). -/
theorem empiricalGaussianNLL_le_iff_empiricalMSE_le {α : Type*} {N : ℕ} (hN : 0 < N)
    (f₁ f₂ : α → ℝ) (x : Fin N → α) (y : Fin N → ℝ) :
    empiricalGaussianNLL f₁ x y ≤ empiricalGaussianNLL f₂ x y ↔
      empiricalMSE f₁ x y ≤ empiricalMSE f₂ x y := by
  rw [empiricalGaussianNLL_eq_const_add_half_mse hN, empiricalGaussianNLL_eq_const_add_half_mse hN]
  constructor <;> intro h <;> linarith

end MSEAndGaussianNLL

/-! ### 2. Pointwise and Integral Gibbs Inequality -/

section GibbsDensity

private lemma mul_log_div_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp; linarith
  · have hlog : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg hlog) ha_pos.le
    have hba : a * (b / a) = b := mul_div_cancel₀ b ha_pos.ne'
    linarith

private lemma mul_log_div_eq_sub_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) = a - b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; simp [div_self hb.ne']⟩
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp at heq; linarith
  · by_contra hne
    have hdiv_ne : b / a ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq ha_pos.ne').mp h1).symm
    have hlt : Real.log (b / a) < b / a - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hb ha_pos) hdiv_ne
    have hinv : Real.log (a / b) = -Real.log (b / a) := by
      rw [← Real.log_inv, inv_div]
    have hmul := mul_lt_mul_of_pos_left hlt ha_pos
    rw [mul_sub, mul_div_cancel₀ b ha_pos.ne', mul_one] at hmul
    rw [hinv] at heq
    linarith

/-- Differential entropy `h(p) = -∫ p(x) log p(x) dμ(x)` of a density `p` with respect to `μ`. -/
def diffEntropyDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) : ℝ :=
  -∫ x, p x * Real.log (p x) ∂μ

lemma diffEntropyDensity_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p : α → ℝ) :
    diffEntropyDensity μ p = -∫ x, p x * Real.log (p x) ∂μ := by
  unfold diffEntropyDensity; rfl

/-- Cross differential entropy `H(p, q) = ∫ p(x) log(1 / q(x)) dμ(x)`. -/
def crossDiffEntropyDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) : ℝ :=
  ∫ x, p x * Real.log (1 / q x) ∂μ

lemma crossDiffEntropyDensity_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    crossDiffEntropyDensity μ p q = ∫ x, p x * Real.log (1 / q x) ∂μ := by
  unfold crossDiffEntropyDensity; rfl

/-- Kullback–Leibler divergence `D_{KL}(p ‖ q) = ∫ p(x) log(p(x) / q(x)) dμ(x)`,
reusing `InformationTheory.densityRelEntropy`. -/
abbrev klDivDensity {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) : ℝ :=
  InformationTheory.densityRelEntropy μ p q

lemma klDivDensity_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (p q : α → ℝ) :
    klDivDensity μ p q = ∫ x, p x * Real.log (p x / q x) ∂μ :=
  InformationTheory.densityRelEntropy_def μ p q

/-- Nonnegativity of `D_{KL}(p ‖ q)` for normalized densities (`∫ p = 1`, `∫ q = 1`, `q > 0`). -/
theorem klDivDensity_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ x, p x ∂μ = 1) (hq_one : ∫ x, q x ∂μ = 1)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    0 ≤ klDivDensity μ p q := by
  rw [klDivDensity_def]
  have hae : ∀ᵐ x ∂μ, p x - q x ≤ p x * Real.log (p x / q x) := by
    filter_upwards [hp_nonneg, hq_pos] with x hpx hqx
    exact mul_log_div_ge_sub hpx hqx
  have hint_le := integral_mono_ae (hp_int.sub hq_int) hkl_int hae
  change ∫ x, (p x - q x) ∂μ ≤ _ at hint_le
  rw [integral_sub hp_int hq_int, hp_one, hq_one, sub_self] at hint_le
  exact hint_le

/-- Equality `D_{KL}(p ‖ q) = 0` holds if and only if `p = q` almost everywhere. -/
theorem klDivDensity_eq_zero_iff {α : Type*} [MeasurableSpace α] {μ : Measure α} {p q : α → ℝ}
    (hp_nonneg : ∀ᵐ x ∂μ, 0 ≤ p x) (hq_pos : ∀ᵐ x ∂μ, 0 < q x)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ x, p x ∂μ = 1) (hq_one : ∫ x, q x ∂μ = 1)
    (hkl_int : Integrable (fun x ↦ p x * Real.log (p x / q x)) μ) :
    klDivDensity μ p q = 0 ↔ p =ᵐ[μ] q := by
  refine ⟨fun hzero ↦ ?_, fun hae ↦ ?_⟩
  · have hdiff_nonneg : ∀ᵐ x ∂μ, 0 ≤ p x * Real.log (p x / q x) - (p x - q x) := by
      filter_upwards [hp_nonneg, hq_pos] with x hpx hqx
      exact sub_nonneg.mpr (mul_log_div_ge_sub hpx hqx)
    have hdiff_zero : ∫ x, (p x * Real.log (p x / q x) - (p x - q x)) ∂μ = 0 := by
      have hsub := integral_sub hkl_int (hp_int.sub hq_int)
      have hsub2 := integral_sub hp_int hq_int
      change ∫ x, (p x * Real.log (p x / q x) - (p x - q x)) ∂μ =
        ∫ x, p x * Real.log (p x / q x) ∂μ - ∫ x, (p x - q x) ∂μ at hsub
      rw [hsub, hsub2, hp_one, hq_one, sub_self, sub_zero]
      rwa [klDivDensity_def] at hzero
    have hae_eq :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg (hkl_int.sub (hp_int.sub hq_int))).mp
        hdiff_zero
    filter_upwards [hp_nonneg, hq_pos, hae_eq] with x hpx hqx hx
    have hx0 : p x * Real.log (p x / q x) - (p x - q x) = 0 := hx
    exact (mul_log_div_eq_sub_iff hpx hqx).mp (sub_eq_zero.mp hx0)
  · rw [klDivDensity_def]
    have hae_zero : (fun x ↦ p x * Real.log (p x / q x)) =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hq_pos, hae] with x hqx hxeq
      simp [hxeq, div_self hqx.ne']
    rw [integral_congr_ae hae_zero, integral_zero]

end GibbsDensity

/-! ### 3. Marginal Differential Entropy Learning (Theorem 2.2) -/

section MarginalEntropyLearning

variable {α : Type*} [MeasurableSpace α]

/-- Decomposition `H(p_Y, q_Y) = h(Y) + D_{KL}(p_Y ‖ q_Y)`. -/
theorem crossDiffEntropyDensity_eq_add_klDiv {μ : Measure α} {p q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hkl_int : Integrable (fun y ↦ p y * Real.log (p y / q y)) μ) :
    crossDiffEntropyDensity μ p q = diffEntropyDensity μ p + klDivDensity μ p q := by
  have hh_neg : Integrable (fun y ↦ -(p y * Real.log (p y))) μ := hh_int.neg
  rw [crossDiffEntropyDensity_def, diffEntropyDensity_def, klDivDensity_def,
    ← integral_neg (f := fun y ↦ p y * Real.log (p y)), ← integral_add hh_neg hkl_int]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hq_pos] with y hpy hqy
  rw [one_div, Real.log_inv, Real.log_div hpy.ne' hqy.ne']
  ring

/-- Upper bound `h(Y) ≤ H(p_Y, q_Y)` via cross-entropy (`\label{Thm:DiffEtrpLnViaCrsEtrpMin}`). -/
theorem diffEntropy_le_crossDiffEntropy {μ : Measure α} {p q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hq_one : ∫ y, q y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hkl_int : Integrable (fun y ↦ p y * Real.log (p y / q y)) μ) :
    diffEntropyDensity μ p ≤ crossDiffEntropyDensity μ p q := by
  rw [crossDiffEntropyDensity_eq_add_klDiv hp_pos hq_pos hh_int hkl_int]
  exact le_add_of_nonneg_right
    (klDivDensity_nonneg (hp_pos.mono fun _ h ↦ h.le) hq_pos hp_int hq_int hp_one hq_one hkl_int)

/-- Equality `h(Y) = H(p_Y, q_Y)` holds if and only if `p_Y = q_Y` almost everywhere. -/
theorem diffEntropy_eq_crossDiffEntropy_iff {μ : Measure α} {p q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hp_int : Integrable p μ) (hq_int : Integrable q μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hq_one : ∫ y, q y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hkl_int : Integrable (fun y ↦ p y * Real.log (p y / q y)) μ) :
    diffEntropyDensity μ p = crossDiffEntropyDensity μ p q ↔ p =ᵐ[μ] q := by
  rw [crossDiffEntropyDensity_eq_add_klDiv hp_pos hq_pos hh_int hkl_int]
  have hiff := klDivDensity_eq_zero_iff (hp_pos.mono fun _ h ↦ h.le) hq_pos
    hp_int hq_int hp_one hq_one hkl_int
  constructor
  · intro h; exact hiff.mp (by linarith)
  · intro h; rw [hiff.mpr h, add_zero]

/-- Infimum bound `h(Y) ≤ ⨅ q ∈ Q, H(p_Y, q)` over any nonempty family `Q` of densities. -/
theorem diffEntropy_le_iInf_crossDiffEntropy {μ : Measure α} {p : α → ℝ} {Q : Set (α → ℝ)}
    (hQ_ne : Q.Nonempty)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hp_int : Integrable p μ) (hp_one : ∫ y, p y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hQ_valid : ∀ q ∈ Q, (∀ᵐ y ∂μ, 0 < q y) ∧ Integrable q μ ∧ (∫ y, q y ∂μ = 1) ∧
      Integrable (fun y ↦ p y * Real.log (p y / q y)) μ) :
    diffEntropyDensity μ p ≤ ⨅ q : Q, crossDiffEntropyDensity μ p q := by
  have : Nonempty Q := hQ_ne.to_subtype
  refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_one, hkl_int⟩ := hQ_valid q hq
  exact diffEntropy_le_crossDiffEntropy hp_pos hq_pos hp_int hq_int hp_one hq_one hh_int hkl_int

/-- Likelihood-ratio reweighted cross-entropy `H(p^g_Y, q^g_Y)` where `R_Y = p_Y / p̂_Y`,
`p^g_Y = R_Y * p̂_Y`, and `q^g_Y = q_Y / R_Y`. -/
def empiricalReweightedCrossDiffEntropy (μ : Measure α) (p pHat q : α → ℝ) : ℝ :=
  let rY : α → ℝ := fun y ↦ p y / pHat y
  crossDiffEntropyDensity μ (fun y ↦ rY y * pHat y) (fun y ↦ q y / rY y)

/-- Identity `H(p^g_Y, q^g_Y) = H(p_Y, q_Y) + D_{KL}(p_Y ‖ p̂_Y)`. -/
theorem crossDiffEntropyDensity_empirical_eq {μ : Measure α} {p pHat q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hpHat_pos : ∀ᵐ y ∂μ, 0 < pHat y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hce_int : Integrable (fun y ↦ p y * Real.log (1 / q y)) μ)
    (hkl_hat_int : Integrable (fun y ↦ p y * Real.log (p y / pHat y)) μ) :
    empiricalReweightedCrossDiffEntropy μ p pHat q =
      crossDiffEntropyDensity μ p q + klDivDensity μ p pHat := by
  rw [empiricalReweightedCrossDiffEntropy, crossDiffEntropyDensity_def,
    crossDiffEntropyDensity_def, klDivDensity_def, ← integral_add hce_int hkl_hat_int]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hpHat_pos, hq_pos] with y hpy hpHaty hqy
  have hr_pos : 0 < p y / pHat y := div_pos hpy hpHaty
  have hr_mul : p y / pHat y * pHat y = p y := div_mul_cancel₀ (p y) hpHaty.ne'
  rw [hr_mul, one_div_div, div_eq_mul_inv (p y / pHat y) (q y),
    Real.log_mul hr_pos.ne' (inv_ne_zero hqy.ne'), ← one_div]
  ring

/-- Empirical cross-entropy upper bound `h(Y) ≤ H(p^g_Y, q^g_Y)`. -/
theorem diffEntropy_le_empirical_crossDiffEntropy {μ : Measure α} {p pHat q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hpHat_pos : ∀ᵐ y ∂μ, 0 < pHat y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hp_int : Integrable p μ) (hpHat_int : Integrable pHat μ) (hq_int : Integrable q μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hpHat_one : ∫ y, pHat y ∂μ = 1) (hq_one : ∫ y, q y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hce_int : Integrable (fun y ↦ p y * Real.log (1 / q y)) μ)
    (hkl_q_int : Integrable (fun y ↦ p y * Real.log (p y / q y)) μ)
    (hkl_hat_int : Integrable (fun y ↦ p y * Real.log (p y / pHat y)) μ) :
    diffEntropyDensity μ p ≤ empiricalReweightedCrossDiffEntropy μ p pHat q := by
  rw [crossDiffEntropyDensity_empirical_eq hp_pos hpHat_pos hq_pos hce_int hkl_hat_int]
  have h1 := diffEntropy_le_crossDiffEntropy hp_pos hq_pos hp_int hq_int
    hp_one hq_one hh_int hkl_q_int
  have h2 := klDivDensity_nonneg (hp_pos.mono fun _ h ↦ h.le) hpHat_pos
    hp_int hpHat_int hp_one hpHat_one hkl_hat_int
  linarith

/-- Equality `h(Y) = H(p^g_Y, q^g_Y)` holds if and only if `p_Y = p̂_Y = q_Y` almost everywhere. -/
theorem diffEntropy_eq_empirical_crossDiffEntropy_iff {μ : Measure α} {p pHat q : α → ℝ}
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hpHat_pos : ∀ᵐ y ∂μ, 0 < pHat y) (hq_pos : ∀ᵐ y ∂μ, 0 < q y)
    (hp_int : Integrable p μ) (hpHat_int : Integrable pHat μ) (hq_int : Integrable q μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hpHat_one : ∫ y, pHat y ∂μ = 1) (hq_one : ∫ y, q y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hce_int : Integrable (fun y ↦ p y * Real.log (1 / q y)) μ)
    (hkl_q_int : Integrable (fun y ↦ p y * Real.log (p y / q y)) μ)
    (hkl_hat_int : Integrable (fun y ↦ p y * Real.log (p y / pHat y)) μ) :
    diffEntropyDensity μ p = empiricalReweightedCrossDiffEntropy μ p pHat q ↔
      (p =ᵐ[μ] pHat ∧ p =ᵐ[μ] q) := by
  rw [crossDiffEntropyDensity_empirical_eq hp_pos hpHat_pos hq_pos hce_int hkl_hat_int,
    crossDiffEntropyDensity_eq_add_klDiv hp_pos hq_pos hh_int hkl_q_int, add_assoc]
  have hkl1 := klDivDensity_nonneg (hp_pos.mono fun _ h ↦ h.le) hq_pos
    hp_int hq_int hp_one hq_one hkl_q_int
  have hkl2 := klDivDensity_nonneg (hp_pos.mono fun _ h ↦ h.le) hpHat_pos
    hp_int hpHat_int hp_one hpHat_one hkl_hat_int
  constructor
  · intro hsum
    have hq0 : klDivDensity μ p q = 0 := by linarith
    have hhat0 : klDivDensity μ p pHat = 0 := by linarith
    exact ⟨(klDivDensity_eq_zero_iff (hp_pos.mono fun _ h ↦ h.le) hpHat_pos
      hp_int hpHat_int hp_one hpHat_one hkl_hat_int).mp hhat0,
      (klDivDensity_eq_zero_iff (hp_pos.mono fun _ h ↦ h.le) hq_pos
      hp_int hq_int hp_one hq_one hkl_q_int).mp hq0⟩
  · rintro ⟨hhat, hq⟩
    rw [(klDivDensity_eq_zero_iff (hp_pos.mono fun _ h ↦ h.le) hq_pos
      hp_int hq_int hp_one hq_one hkl_q_int).mpr hq,
      (klDivDensity_eq_zero_iff (hp_pos.mono fun _ h ↦ h.le) hpHat_pos
      hp_int hpHat_int hp_one hpHat_one hkl_hat_int).mpr hhat, add_zero, add_zero]

/-- Empirical infimum bound `h(Y) ≤ ⨅ q ∈ Q, H(p^g_Y, q^g_Y)` over a nonempty family `Q`. -/
theorem diffEntropy_le_iInf_empirical_crossDiffEntropy {μ : Measure α} {p pHat : α → ℝ}
    {Q : Set (α → ℝ)} (hQ_ne : Q.Nonempty)
    (hp_pos : ∀ᵐ y ∂μ, 0 < p y) (hpHat_pos : ∀ᵐ y ∂μ, 0 < pHat y)
    (hp_int : Integrable p μ) (hpHat_int : Integrable pHat μ)
    (hp_one : ∫ y, p y ∂μ = 1) (hpHat_one : ∫ y, pHat y ∂μ = 1)
    (hh_int : Integrable (fun y ↦ p y * Real.log (p y)) μ)
    (hkl_hat_int : Integrable (fun y ↦ p y * Real.log (p y / pHat y)) μ)
    (hQ_valid : ∀ q ∈ Q, (∀ᵐ y ∂μ, 0 < q y) ∧ Integrable q μ ∧ (∫ y, q y ∂μ = 1) ∧
      Integrable (fun y ↦ p y * Real.log (1 / q y)) μ ∧
      Integrable (fun y ↦ p y * Real.log (p y / q y)) μ) :
    diffEntropyDensity μ p ≤ ⨅ q : Q, empiricalReweightedCrossDiffEntropy μ p pHat q := by
  have : Nonempty Q := hQ_ne.to_subtype
  refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_one, hce_int, hkl_q_int⟩ := hQ_valid q hq
  exact diffEntropy_le_empirical_crossDiffEntropy hp_pos hpHat_pos hq_pos hp_int hpHat_int
    hq_int hp_one hpHat_one hq_one hh_int hce_int hkl_q_int hkl_hat_int

end MarginalEntropyLearning

/-! ### 4. Conditional Differential Entropy Learning (Theorem 2.1) -/

section ConditionalEntropyLearning

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Conditional differential entropy `h(Y | X)` of `p_{Y|X}` under `p_{X,Y}`. -/
def condDiffEntropyDensity (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (pYGivenX : α → β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (1 / pYGivenX z.1 z.2) ∂(μX.prod μY)

lemma condDiffEntropyDensity_def (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (pYGivenX : α → β → ℝ) :
    condDiffEntropyDensity μX μY pXY pYGivenX =
      ∫ z, pXY z * Real.log (1 / pYGivenX z.1 z.2) ∂(μX.prod μY) := by
  unfold condDiffEntropyDensity; rfl

/-- Conditional cross differential entropy (`\label{Eq:CndtCrsDiffEntrp}`). -/
def condCrossDiffEntropyDensity (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (qYGivenX : α → β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (1 / qYGivenX z.1 z.2) ∂(μX.prod μY)

lemma condCrossDiffEntropyDensity_def (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (qYGivenX : α → β → ℝ) :
    condCrossDiffEntropyDensity μX μY pXY qYGivenX =
      ∫ z, pXY z * Real.log (1 / qYGivenX z.1 z.2) ∂(μX.prod μY) := by
  unfold condCrossDiffEntropyDensity; rfl

/-- Expected conditional Kullback–Leibler divergence `D_{KL}(p_{Y|X} ‖ q_{Y|X})`. -/
def condKlDivDensity (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (pYGivenX qYGivenX : α → β → ℝ) : ℝ :=
  ∫ z, pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) ∂(μX.prod μY)

lemma condKlDivDensity_def (μX : Measure α) (μY : Measure β)
    (pXY : α × β → ℝ) (pYGivenX qYGivenX : α → β → ℝ) :
    condKlDivDensity μX μY pXY pYGivenX qYGivenX =
      ∫ z, pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) ∂(μX.prod μY) := by
  unfold condKlDivDensity; rfl

/-- Nonnegativity of `D_{KL}(p_{Y|X} ‖ q_{Y|X})` when `p_{X,Y}(x,y) = p_X(x) p_{Y|X}(y|x)` and
both `p_{Y|X}(·|x)` and `q_{Y|X}(·|x)` integrate to `1` for every `x`. -/
theorem condKlDivDensity_nonneg {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hkl_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY)) :
    0 ≤ condKlDivDensity μX μY pXY pYGivenX qYGivenX := by
  have hpX_prod : ∀ᵐ z ∂(μX.prod μY), 0 ≤ pX z.1 :=
    (Measure.quasiMeasurePreserving_fst).ae hpX_nonneg
  have hae : ∀ᵐ z ∂(μX.prod μY),
      pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2 ≤
        pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) := by
    filter_upwards [hfac, hpX_prod, hp_pos, hq_pos] with z hfz hx hp hq
    rw [hfz, mul_assoc, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (mul_log_div_ge_sub hp.le hq) hx
  have hint_le := integral_mono_ae (hp_int.sub hq_int) hkl_int hae
  have hp_eq_hq :
      ∫ z : α × β, pX z.1 * pYGivenX z.1 z.2 ∂(μX.prod μY) =
        ∫ z : α × β, pX z.1 * qYGivenX z.1 z.2 ∂(μX.prod μY) := by
    rw [integral_prod _ hp_int, integral_prod _ hq_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [integral_const_mul, integral_const_mul, hp_cond_one x, hq_cond_one x]
  change ∫ z, (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2) ∂(μX.prod μY) ≤ _
    at hint_le
  rw [integral_sub hp_int hq_int, hp_eq_hq, sub_self] at hint_le
  exact hint_le

/-- Equality `D_{KL}(p_{Y|X} ‖ q_{Y|X}) = 0` holds iff `p_{Y|X} = q_{Y|X}` a.e. under `p_{X,Y}`. -/
theorem condKlDivDensity_eq_zero_iff {μX : Measure α} {μY : Measure β} [SFinite μX] [SFinite μY]
    {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_pos : ∀ᵐ x ∂μX, 0 < pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hkl_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY)) :
    condKlDivDensity μX μY pXY pYGivenX qYGivenX = 0 ↔
      ∀ᵐ z ∂(μX.prod μY), pYGivenX z.1 z.2 = qYGivenX z.1 z.2 := by
  refine ⟨fun hzero ↦ ?_, fun hae ↦ ?_⟩
  · have hpX_prod : ∀ᵐ z ∂(μX.prod μY), 0 < pX z.1 :=
      (Measure.quasiMeasurePreserving_fst).ae hpX_pos
    have hdiff_nonneg : ∀ᵐ z ∂(μX.prod μY),
        0 ≤ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) -
          (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2) := by
      filter_upwards [hfac, hpX_prod, hp_pos, hq_pos] with z hfz hx hp hq
      rw [hfz, mul_assoc, ← mul_sub, sub_nonneg]
      exact mul_le_mul_of_nonneg_left (mul_log_div_ge_sub hp.le hq) hx.le
    have hp_eq_hq :
        ∫ z : α × β, pX z.1 * pYGivenX z.1 z.2 ∂(μX.prod μY) =
          ∫ z : α × β, pX z.1 * qYGivenX z.1 z.2 ∂(μX.prod μY) := by
      rw [integral_prod _ hp_int, integral_prod _ hq_int]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [integral_const_mul, integral_const_mul, hp_cond_one x, hq_cond_one x]
    have hdiff_zero :
        ∫ z, (pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) -
          (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2)) ∂(μX.prod μY) = 0 := by
      have hsub := integral_sub hkl_int (hp_int.sub hq_int)
      have hsub2 := integral_sub hp_int hq_int
      change ∫ z, (pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) -
        (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2)) ∂(μX.prod μY) =
        ∫ z, pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) ∂(μX.prod μY) -
        ∫ z, (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2) ∂(μX.prod μY) at hsub
      rw [hsub, hsub2, hp_eq_hq, sub_self, sub_zero]
      exact hzero
    have hae_eq :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
        (hkl_int.sub (hp_int.sub hq_int))).mp hdiff_zero
    filter_upwards [hfac, hpX_prod, hp_pos, hq_pos, hae_eq] with z hfz hx hp hq hz
    have hz0 : pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) -
        (pX z.1 * pYGivenX z.1 z.2 - pX z.1 * qYGivenX z.1 z.2) = 0 := hz
    have hmul0 : pX z.1 * (pYGivenX z.1 z.2 * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2) -
        (pYGivenX z.1 z.2 - qYGivenX z.1 z.2)) = 0 := by
      rw [hfz] at hz0; linarith
    have h0 := (mul_eq_zero.mp hmul0).resolve_left hx.ne'
    exact (mul_log_div_eq_sub_iff hp.le hq).mp (sub_eq_zero.mp h0)
  · rw [condKlDivDensity_def]
    have hae_zero :
        (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2)) =ᵐ[μX.prod μY]
          fun _ ↦ (0 : ℝ) := by
      filter_upwards [hq_pos, hae] with z hq hzeq
      simp [hzeq, div_self hq.ne']
    rw [integral_congr_ae hae_zero, integral_zero]

/-- Decomposition `H(p_{Y|X}, q_{Y|X}) = h(Y | X) + D_{KL}(p_{Y|X} ‖ q_{Y|X})`. -/
theorem condCrossDiffEntropyDensity_eq_add_condKlDiv {μX : Measure α} {μY : Measure β}
    {pXY : α × β → ℝ} {pYGivenX qYGivenX : α → β → ℝ}
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY)) :
    condCrossDiffEntropyDensity μX μY pXY qYGivenX =
      condDiffEntropyDensity μX μY pXY pYGivenX +
        condKlDivDensity μX μY pXY pYGivenX qYGivenX := by
  rw [condCrossDiffEntropyDensity_def, condDiffEntropyDensity_def, condKlDivDensity_def,
    ← integral_add hh_int hkl_int]
  refine integral_congr_ae ?_
  filter_upwards [hp_pos, hq_pos] with z hp hq
  rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_div hp.ne' hq.ne']
  ring

/-- Upper bound `h(Y | X) ≤ H(p_{Y|X}, q_{Y|X})` (`\label{Thm:CndtDiffEtrpLnViaCrsDiffEtrpMin}`). -/
theorem condDiffEntropy_le_condCrossDiffEntropy {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX ≤
      condCrossDiffEntropyDensity μX μY pXY qYGivenX := by
  rw [condCrossDiffEntropyDensity_eq_add_condKlDiv hp_pos hq_pos hh_int hkl_int]
  exact le_add_of_nonneg_right (condKlDivDensity_nonneg hfac hpX_nonneg hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hkl_int)

/-- Equality `h(Y | X) = H(p_{Y|X}, q_{Y|X})` holds iff `p_{Y|X} = q_{Y|X}` almost everywhere. -/
theorem condDiffEntropy_eq_condCrossDiffEntropy_iff {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_pos : ∀ᵐ x ∂μX, 0 < pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX =
      condCrossDiffEntropyDensity μX μY pXY qYGivenX ↔
        ∀ᵐ z ∂(μX.prod μY), pYGivenX z.1 z.2 = qYGivenX z.1 z.2 := by
  rw [condCrossDiffEntropyDensity_eq_add_condKlDiv hp_pos hq_pos hh_int hkl_int]
  have hiff := condKlDivDensity_eq_zero_iff hfac hpX_pos hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hkl_int
  constructor
  · intro h; exact hiff.mp (by linarith)
  · intro h; rw [hiff.mpr h, add_zero]

/-- Infimum bound `h(Y | X) ≤ ⨅ q ∈ Q, H(p_{Y|X}, q)` over any nonempty family `Q`. -/
theorem condDiffEntropy_le_iInf_condCrossDiffEntropy {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX : α → β → ℝ}
    {Q : Set (α → β → ℝ)} (hQ_ne : Q.Nonempty)
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hQ_valid : ∀ q ∈ Q, (∀ᵐ z ∂(μX.prod μY), 0 < q z.1 z.2) ∧
      Integrable (fun z : α × β ↦ pX z.1 * q z.1 z.2) (μX.prod μY) ∧
      (∀ x, ∫ y, q x y ∂μY = 1) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / q z.1 z.2)) (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX ≤
      ⨅ q : Q, condCrossDiffEntropyDensity μX μY pXY q := by
  have : Nonempty Q := hQ_ne.to_subtype
  refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_cond_one, hkl_int⟩ := hQ_valid q hq
  exact condDiffEntropy_le_condCrossDiffEntropy hfac hpX_nonneg hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hh_int hkl_int

/-- Likelihood-ratio reweighted conditional cross-entropy `H(p^g_{Y|X}, q^g_{Y|X})` where
`R_X = p_X / p̂_X`, `R_{Y|X} = p_{Y|X} / p̂_{Y|X}`, `p^g_{X,Y} = (R_X p̂_X)(R_{Y|X} p̂_{Y|X})`,
and `q^g_{Y|X} = q_{Y|X} / R_{Y|X}` (`\label{Eq:CndtCrsDiffEntrp_Emprc}`). -/
def empiricalReweightedCondCrossDiffEntropy (μX : Measure α) (μY : Measure β)
    (pX pHatX : α → ℝ) (pYGivenX pHatYGivenX qYGivenX : α → β → ℝ) : ℝ :=
  let rX : α → ℝ := fun x ↦ pX x / pHatX x
  let rYGivenX : α → β → ℝ := fun x y ↦ pYGivenX x y / pHatYGivenX x y
  condCrossDiffEntropyDensity μX μY
    (fun z ↦ (rX z.1 * pHatX z.1) * (rYGivenX z.1 z.2 * pHatYGivenX z.1 z.2))
    (fun x y ↦ qYGivenX x y / rYGivenX x y)

/-- Identity `H(p^g_{Y|X}, q^g_{Y|X}) = H(p_{Y|X}, q_{Y|X}) + D_{KL}(p_{Y|X} ‖ p̂_{Y|X})`. -/
theorem condCrossDiffEntropyDensity_empirical_eq {μX : Measure α} {μY : Measure β}
    {pX pHatX : α → ℝ} {pXY : α × β → ℝ} {pYGivenX pHatYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpHatX_pos : ∀ᵐ x ∂μX, 0 < pHatX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpHat_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pHatYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hce_int : Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_hat_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
      (μX.prod μY)) :
    empiricalReweightedCondCrossDiffEntropy μX μY pX pHatX pYGivenX pHatYGivenX qYGivenX =
      condCrossDiffEntropyDensity μX μY pXY qYGivenX +
        condKlDivDensity μX μY pXY pYGivenX pHatYGivenX := by
  have hpHatX_prod : ∀ᵐ z ∂(μX.prod μY), 0 < pHatX z.1 :=
    (Measure.quasiMeasurePreserving_fst).ae hpHatX_pos
  rw [empiricalReweightedCondCrossDiffEntropy, condCrossDiffEntropyDensity_def,
    condCrossDiffEntropyDensity_def, condKlDivDensity_def, ← integral_add hce_int hkl_hat_int]
  refine integral_congr_ae ?_
  filter_upwards [hfac, hpHatX_prod, hp_pos, hpHat_pos, hq_pos]
    with z hfz hx hp hpHat hq
  have hr_pos : 0 < pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2 := div_pos hp hpHat
  rw [div_mul_cancel₀ _ hx.ne', div_mul_cancel₀ _ hpHat.ne', ← hfz, one_div_div,
    div_eq_mul_inv (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2) (qYGivenX z.1 z.2),
    Real.log_mul hr_pos.ne' (inv_ne_zero hq.ne'), ← one_div]
  ring

/-- Empirical conditional cross-entropy upper bound `h(Y | X) ≤ H(p^g_{Y|X}, q^g_{Y|X})`. -/
theorem condDiffEntropy_le_empirical_condCrossDiffEntropy {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX pHatX : α → ℝ} {pXY : α × β → ℝ}
    {pYGivenX pHatYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x)
    (hpHatX_pos : ∀ᵐ x ∂μX, 0 < pHatX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpHat_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pHatYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hpHat_int : Integrable (fun z : α × β ↦ pX z.1 * pHatYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hpHat_cond_one : ∀ x, ∫ y, pHatYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hce_int : Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_q_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY))
    (hkl_hat_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
      (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX ≤
      empiricalReweightedCondCrossDiffEntropy μX μY pX pHatX pYGivenX pHatYGivenX qYGivenX := by
  rw [condCrossDiffEntropyDensity_empirical_eq hfac hpHatX_pos hp_pos hpHat_pos hq_pos
    hce_int hkl_hat_int]
  have h1 := condDiffEntropy_le_condCrossDiffEntropy hfac hpX_nonneg hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hh_int hkl_q_int
  have h2 := condKlDivDensity_nonneg hfac hpX_nonneg hp_pos hpHat_pos
    hp_int hpHat_int hp_cond_one hpHat_cond_one hkl_hat_int
  linarith

/-- Equality `h(Y | X) = H(p^g_{Y|X}, q^g_{Y|X})` holds iff `p_{Y|X} = p̂_{Y|X} = q_{Y|X}` a.e. -/
theorem condDiffEntropy_eq_empirical_condCrossDiffEntropy_iff {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX pHatX : α → ℝ} {pXY : α × β → ℝ}
    {pYGivenX pHatYGivenX qYGivenX : α → β → ℝ}
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_pos : ∀ᵐ x ∂μX, 0 < pX x)
    (hpHatX_pos : ∀ᵐ x ∂μX, 0 < pHatX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpHat_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pHatYGivenX z.1 z.2)
    (hq_pos : ∀ᵐ z ∂(μX.prod μY), 0 < qYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hpHat_int : Integrable (fun z : α × β ↦ pX z.1 * pHatYGivenX z.1 z.2) (μX.prod μY))
    (hq_int : Integrable (fun z : α × β ↦ pX z.1 * qYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hpHat_cond_one : ∀ x, ∫ y, pHatYGivenX x y ∂μY = 1)
    (hq_cond_one : ∀ x, ∫ y, qYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hce_int : Integrable (fun z ↦ pXY z * Real.log (1 / qYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_q_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / qYGivenX z.1 z.2))
      (μX.prod μY))
    (hkl_hat_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
      (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX =
      empiricalReweightedCondCrossDiffEntropy μX μY pX pHatX pYGivenX pHatYGivenX qYGivenX ↔
        ((∀ᵐ z ∂(μX.prod μY), pYGivenX z.1 z.2 = pHatYGivenX z.1 z.2) ∧
          (∀ᵐ z ∂(μX.prod μY), pYGivenX z.1 z.2 = qYGivenX z.1 z.2)) := by
  rw [condCrossDiffEntropyDensity_empirical_eq hfac hpHatX_pos hp_pos hpHat_pos hq_pos
    hce_int hkl_hat_int,
    condCrossDiffEntropyDensity_eq_add_condKlDiv hp_pos hq_pos hh_int hkl_q_int,
    add_assoc]
  have hkl1 := condKlDivDensity_nonneg hfac (hpX_pos.mono fun _ h ↦ h.le) hp_pos hq_pos
    hp_int hq_int hp_cond_one hq_cond_one hkl_q_int
  have hkl2 := condKlDivDensity_nonneg hfac (hpX_pos.mono fun _ h ↦ h.le) hp_pos hpHat_pos
    hp_int hpHat_int hp_cond_one hpHat_cond_one hkl_hat_int
  constructor
  · intro hsum
    have hq0 : condKlDivDensity μX μY pXY pYGivenX qYGivenX = 0 := by linarith
    have hhat0 : condKlDivDensity μX μY pXY pYGivenX pHatYGivenX = 0 := by linarith
    exact ⟨(condKlDivDensity_eq_zero_iff hfac hpX_pos hp_pos hpHat_pos
      hp_int hpHat_int hp_cond_one hpHat_cond_one hkl_hat_int).mp hhat0,
      (condKlDivDensity_eq_zero_iff hfac hpX_pos hp_pos hq_pos
      hp_int hq_int hp_cond_one hq_cond_one hkl_q_int).mp hq0⟩
  · rintro ⟨hhat, hq⟩
    rw [(condKlDivDensity_eq_zero_iff hfac hpX_pos hp_pos hq_pos
      hp_int hq_int hp_cond_one hq_cond_one hkl_q_int).mpr hq,
      (condKlDivDensity_eq_zero_iff hfac hpX_pos hp_pos hpHat_pos
      hp_int hpHat_int hp_cond_one hpHat_cond_one hkl_hat_int).mpr hhat, add_zero, add_zero]

/-- Empirical conditional infimum bound (`\label{Eq:CndtCrsDiffEntrp_Emprc}`). -/
theorem condDiffEntropy_le_iInf_empirical_condCrossDiffEntropy {μX : Measure α} {μY : Measure β}
    [SFinite μX] [SFinite μY] {pX pHatX : α → ℝ} {pXY : α × β → ℝ}
    {pYGivenX pHatYGivenX : α → β → ℝ} {Q : Set (α → β → ℝ)} (hQ_ne : Q.Nonempty)
    (hfac : ∀ᵐ z ∂(μX.prod μY), pXY z = pX z.1 * pYGivenX z.1 z.2)
    (hpX_nonneg : ∀ᵐ x ∂μX, 0 ≤ pX x) (hpHatX_pos : ∀ᵐ x ∂μX, 0 < pHatX x)
    (hp_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pYGivenX z.1 z.2)
    (hpHat_pos : ∀ᵐ z ∂(μX.prod μY), 0 < pHatYGivenX z.1 z.2)
    (hp_int : Integrable (fun z : α × β ↦ pX z.1 * pYGivenX z.1 z.2) (μX.prod μY))
    (hpHat_int : Integrable (fun z : α × β ↦ pX z.1 * pHatYGivenX z.1 z.2) (μX.prod μY))
    (hp_cond_one : ∀ x, ∫ y, pYGivenX x y ∂μY = 1)
    (hpHat_cond_one : ∀ x, ∫ y, pHatYGivenX x y ∂μY = 1)
    (hh_int : Integrable (fun z ↦ pXY z * Real.log (1 / pYGivenX z.1 z.2)) (μX.prod μY))
    (hkl_hat_int : Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / pHatYGivenX z.1 z.2))
      (μX.prod μY))
    (hQ_valid : ∀ q ∈ Q, (∀ᵐ z ∂(μX.prod μY), 0 < q z.1 z.2) ∧
      Integrable (fun z : α × β ↦ pX z.1 * q z.1 z.2) (μX.prod μY) ∧
      (∀ x, ∫ y, q x y ∂μY = 1) ∧
      Integrable (fun z ↦ pXY z * Real.log (1 / q z.1 z.2)) (μX.prod μY) ∧
      Integrable (fun z ↦ pXY z * Real.log (pYGivenX z.1 z.2 / q z.1 z.2)) (μX.prod μY)) :
    condDiffEntropyDensity μX μY pXY pYGivenX ≤
      ⨅ q : Q, empiricalReweightedCondCrossDiffEntropy μX μY pX pHatX pYGivenX pHatYGivenX q := by
  have : Nonempty Q := hQ_ne.to_subtype
  refine le_ciInf fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨hq_pos, hq_int, hq_cond_one, hce_int, hkl_q_int⟩ := hQ_valid q hq
  exact condDiffEntropy_le_empirical_condCrossDiffEntropy hfac hpX_nonneg hpHatX_pos hp_pos
    hpHat_pos hq_pos hp_int hpHat_int hq_int hp_cond_one hpHat_cond_one hq_cond_one hh_int
    hce_int hkl_q_int hkl_hat_int

end ConditionalEntropyLearning

end Papers.arxiv_2211_12685
