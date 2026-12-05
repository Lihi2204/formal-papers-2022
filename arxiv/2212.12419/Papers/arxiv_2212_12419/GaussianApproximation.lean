module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.MeasurementError
public import TauCeti.Probability.Distributions.Gaussian.Smooth

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gaussian Approximations, Regularity, and Submodularity Failure (Section 4.1)

This module formalizes the Gaussian derivative formulas, density positivity, unit normalization,
CDF validity, envelope regularity, and credal submodularity failure for Section 4.1
(`\label{sec:num1}`, `main.tex` lines 306–353) of Jurečková, Kalina, and Večeř
(`arXiv:2212.12419v1`). Tail bounds, unconditional Expected Shortfall bounds (equations (4.10)
and (4.13)), exact `(Δ, K)` maximizers, and Table 1 appear in
`Papers.arxiv_2212_12419.GaussianBounds`.

* **Gaussian derivatives and closed-form approximations** (equations (4.11) `\label{4a}`, (4.12),
  (4.14), and (4.15)): `deriv_gaussianPDFReal_zero`, `iteratedDeriv_two_gaussianPDFReal_zero`,
  `iteratedDeriv_three_gaussianPDFReal_zero`, `iteratedDeriv_four_gaussianPDFReal_zero`,
  `deriv_gaussianPDFReal_zero_one`, `iteratedDeriv_two_gaussianPDFReal_zero_one`,
  `iteratedDeriv_three_gaussianPDFReal_zero_one`, `iteratedDeriv_four_gaussianPDFReal_zero_one`,
  `approxCdf_gaussianReal_zero_one`, `approxDensity_gaussianPDFReal_zero_one`,
  `approxCdf_gaussianReal_zero`, and `approxDensity_gaussianPDFReal_zero`.
* **Positivity, normalization, CDF validity, and symmetry**:
  `approxDensity_gaussianPDFReal_zero_pos`, `integrable_pow_mul_gaussianPDFReal_zero`,
  `integrable_approxDensity_gaussianPDFReal_zero`, `integral_approxDensity_gaussianPDFReal_zero`,
  `isCdf_approxCdf_gaussianReal_zero`, and `approxCdf_gaussianReal_zero_neg`.
* **Upper envelope regularity and submodularity failure** (equation (4.8) `\label{32}`):
  `continuous_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero`,
  `isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero`,
  `upperProb_approxDensityFamily_not_isPseudoCapacity`, and
  `upperProb_approxDensityFamilyIcc_not_isPseudoCapacity`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2212_12419

section Section4_1

/-! ### Gaussian derivatives and closed-form fourth-order expansions ((4.11)–(4.15)) -/

private lemma gaussianPDFReal_zero_eq (v : ℝ≥0) (z : ℝ) :
    gaussianPDFReal 0 v z =
      (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) := by
  rw [ProbabilityTheory.gaussianPDFReal_def]; dsimp only; rw [sub_zero, neg_div]

private lemma deriv_mul_gaussianPDFReal_zero (v : ℝ≥0) {p : ℝ → ℝ} {d x : ℝ}
    (hp : HasDerivAt p d x) :
    HasDerivAt (fun t ↦ p t * gaussianPDFReal 0 v t)
      ((d - p x * (x / (v : ℝ))) * gaussianPDFReal 0 v x) x := by
  have hpdf : HasDerivAt (gaussianPDFReal 0 v)
      ((-x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
    simpa [sub_zero, neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v x
  exact (hp.mul hpdf).congr_deriv (by ring)

/-- First derivative of the centered Gaussian density `gaussianPDFReal 0 v` (equation (4.15)). -/
theorem deriv_gaussianPDFReal_zero (v : ℝ≥0) (z : ℝ) :
    deriv (gaussianPDFReal 0 v) z = (-z / (v : ℝ)) * gaussianPDFReal 0 v z := by
  have hpdf : HasDerivAt (gaussianPDFReal 0 v)
      ((-z / (v : ℝ)) * gaussianPDFReal 0 v z) z := by
    simpa [sub_zero, neg_div] using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z
  exact hpdf.deriv

/-- Second derivative of the centered Gaussian density `gaussianPDFReal 0 v`. -/
theorem iteratedDeriv_two_gaussianPDFReal_zero (v : ℝ≥0) (z : ℝ) :
    iteratedDeriv 2 (gaussianPDFReal 0 v) z =
      ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) * gaussianPDFReal 0 v z := by
  have hd1 : deriv (gaussianPDFReal 0 v) = fun t ↦ (-t / (v : ℝ)) * gaussianPDFReal 0 v t :=
    funext (deriv_gaussianPDFReal_zero v)
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hd1]
  have hp : HasDerivAt (fun t : ℝ ↦ -t / (v : ℝ)) (-1 / (v : ℝ)) z := by
    simpa using ((hasDerivAt_id z).neg.div_const (v : ℝ))
  rw [(deriv_mul_gaussianPDFReal_zero v hp).deriv]
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp [hv]; ring

/-- Third derivative of the centered Gaussian density `gaussianPDFReal 0 v` (equation (4.15)). -/
theorem iteratedDeriv_three_gaussianPDFReal_zero (v : ℝ≥0) (z : ℝ) :
    iteratedDeriv 3 (gaussianPDFReal 0 v) z =
      ((3 * z * (v : ℝ) - z ^ 3) / (v : ℝ) ^ 3) * gaussianPDFReal 0 v z := by
  have hd2 : iteratedDeriv 2 (gaussianPDFReal 0 v) =
      fun t ↦ ((t ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) * gaussianPDFReal 0 v t :=
    funext (iteratedDeriv_two_gaussianPDFReal_zero v)
  rw [iteratedDeriv_succ (n := 2), hd2]
  have hp : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2)
      ((2 * z) / (v : ℝ) ^ 2) z :=
    (((hasDerivAt_pow 2 z).sub_const (v : ℝ)).div_const ((v : ℝ) ^ 2)).congr_deriv (by norm_num)
  rw [(deriv_mul_gaussianPDFReal_zero v hp).deriv]
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp [hv]; ring

/-- Fourth derivative of the centered Gaussian density `gaussianPDFReal 0 v`. -/
theorem iteratedDeriv_four_gaussianPDFReal_zero (v : ℝ≥0) (z : ℝ) :
    iteratedDeriv 4 (gaussianPDFReal 0 v) z =
      ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4) *
        gaussianPDFReal 0 v z := by
  have hd3 : iteratedDeriv 3 (gaussianPDFReal 0 v) =
      fun t ↦ ((3 * t * (v : ℝ) - t ^ 3) / (v : ℝ) ^ 3) * gaussianPDFReal 0 v t :=
    funext (iteratedDeriv_three_gaussianPDFReal_zero v)
  rw [iteratedDeriv_succ (n := 3), hd3]
  have hp : HasDerivAt (fun t : ℝ ↦ (3 * t * (v : ℝ) - t ^ 3) / (v : ℝ) ^ 3)
      ((3 * (v : ℝ) - 3 * z ^ 2) / (v : ℝ) ^ 3) z :=
    ((((hasDerivAt_id z).const_mul (3 : ℝ)).mul_const (v : ℝ)).sub
      (hasDerivAt_pow 3 z)).div_const ((v : ℝ) ^ 3) |>.congr_deriv (by norm_num)
  rw [(deriv_mul_gaussianPDFReal_zero v hp).deriv]
  by_cases hv : (v : ℝ) = 0
  · simp [hv]
  · field_simp [hv]; ring

/-- First derivative of the standard normal density `gaussianPDFReal 0 1` (equation (4.12)). -/
theorem deriv_gaussianPDFReal_zero_one (z : ℝ) :
    deriv (gaussianPDFReal 0 1) z = -z * gaussianPDFReal 0 1 z := by
  simpa using deriv_gaussianPDFReal_zero 1 z

/-- Second derivative of the standard normal density `gaussianPDFReal 0 1`. -/
theorem iteratedDeriv_two_gaussianPDFReal_zero_one (z : ℝ) :
    iteratedDeriv 2 (gaussianPDFReal 0 1) z = (z ^ 2 - 1) * gaussianPDFReal 0 1 z := by
  simpa using iteratedDeriv_two_gaussianPDFReal_zero 1 z

/-- Third derivative of the standard normal density `gaussianPDFReal 0 1` (equation (4.12)). -/
theorem iteratedDeriv_three_gaussianPDFReal_zero_one (z : ℝ) :
    iteratedDeriv 3 (gaussianPDFReal 0 1) z = (-z ^ 3 + 3 * z) * gaussianPDFReal 0 1 z := by
  rw [iteratedDeriv_three_gaussianPDFReal_zero 1 z]
  simp only [NNReal.coe_one, mul_one, one_pow, div_one]; ring

/-- Fourth derivative of the standard normal density `gaussianPDFReal 0 1`. -/
theorem iteratedDeriv_four_gaussianPDFReal_zero_one (z : ℝ) :
    iteratedDeriv 4 (gaussianPDFReal 0 1) z =
      (z ^ 4 - 6 * z ^ 2 + 3) * gaussianPDFReal 0 1 z := by
  simpa using iteratedDeriv_four_gaussianPDFReal_zero 1 z

/-- **Equation (4.14)** (`N(0, σ²)` fourth-order approximated CDF): closed-form expansion of
`approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z`. -/
theorem approxCdf_gaussianReal_zero (v : ℝ≥0) (δ κ z : ℝ) :
    approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z =
      cdf (gaussianReal 0 v) z + (δ / 2) * ((-z / (v : ℝ)) * gaussianPDFReal 0 v z) +
        κ * (δ ^ 2 / 24) * (((3 * z * (v : ℝ) - z ^ 3) / (v : ℝ) ^ 3) *
          gaussianPDFReal 0 v z) := by
  rw [approxCdf_def, deriv_gaussianPDFReal_zero, iteratedDeriv_three_gaussianPDFReal_zero]

/-- Closed-form expansion of `approxDensity (gaussianPDFReal 0 v) δ κ z` for centered Gaussian
laws `N(0, v)`. -/
theorem approxDensity_gaussianPDFReal_zero (v : ℝ≥0) (δ κ z : ℝ) :
    approxDensity (gaussianPDFReal 0 v) δ κ z =
      (1 + (δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) +
        κ * (δ ^ 2 / 24) * ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4)) *
        gaussianPDFReal 0 v z := by
  rw [approxDensity_def, iteratedDeriv_two_gaussianPDFReal_zero,
    iteratedDeriv_four_gaussianPDFReal_zero]
  ring

/-- **Equation (4.11)** (standard normal `N(0, 1)` fourth-order approximated CDF). -/
theorem approxCdf_gaussianReal_zero_one (δ κ z : ℝ) :
    approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ z =
      cdf (gaussianReal 0 1) z + (δ / 2) * (-z * gaussianPDFReal 0 1 z) +
        κ * (δ ^ 2 / 24) * ((-z ^ 3 + 3 * z) * gaussianPDFReal 0 1 z) := by
  rw [approxCdf_def, deriv_gaussianPDFReal_zero_one, iteratedDeriv_three_gaussianPDFReal_zero_one]

/-- Closed-form expansion of `approxDensity (gaussianPDFReal 0 1) δ κ z`. -/
theorem approxDensity_gaussianPDFReal_zero_one (δ κ z : ℝ) :
    approxDensity (gaussianPDFReal 0 1) δ κ z =
      (1 + (δ / 2) * (z ^ 2 - 1) + κ * (δ ^ 2 / 24) * (z ^ 4 - 6 * z ^ 2 + 3)) *
        gaussianPDFReal 0 1 z := by
  rw [approxDensity_def, iteratedDeriv_two_gaussianPDFReal_zero_one,
    iteratedDeriv_four_gaussianPDFReal_zero_one]
  ring

/-- The derivative of `approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ` is
`approxDensity (gaussianPDFReal 0 v) δ κ` for every nonzero variance `v ≠ 0`. -/
theorem hasDerivAt_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : v ≠ 0) (δ κ z : ℝ) :
    HasDerivAt (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ)
      (approxDensity (gaussianPDFReal 0 v) δ κ z) z :=
  hasDerivAt_approxCdf (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv z)
    (TauCeti.Probability.contDiff_gaussianPDFReal 0 v) δ κ

/-! ### Positivity, integrability, normalization, CDF validity, and symmetry -/

/-- **Positivity of the approximated Gaussian density**: whenever `0 < v`, `0 ≤ δ < 2 * v`, `0 ≤ κ`,
and `κ * δ ≤ 2 * v`, `approxDensity (gaussianPDFReal 0 v) δ κ z > 0` for every `z ∈ ℝ`. -/
theorem approxDensity_gaussianPDFReal_zero_pos {v : ℝ≥0} (hv : 0 < v) {δ κ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * (v : ℝ)) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2 * (v : ℝ)) (z : ℝ) :
    0 < approxDensity (gaussianPDFReal 0 v) δ κ z := by
  rw [approxDensity_gaussianPDFReal_zero]
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hpdf_pos : 0 < gaussianPDFReal 0 v z := gaussianPDFReal_pos 0 v z hv.ne'
  set r : ℝ := δ / (v : ℝ)
  set u : ℝ := z / √(v : ℝ)
  have hr0 : 0 ≤ r := div_nonneg hδ0 hv_pos.le
  have hr2 : r < 2 := (div_lt_iff₀ hv_pos).mpr (by linarith)
  have hκr : κ * r ≤ 2 := by
    dsimp [r]; rw [← mul_div_assoc, div_le_iff₀ hv_pos]; exact hκδ
  have hu2 : u ^ 2 = z ^ 2 / (v : ℝ) := by
    dsimp [u]; rw [div_pow, Real.sq_sqrt hv_pos.le]
  have hpoly : 24 * (1 + (δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) +
      κ * (δ ^ 2 / 24) * ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4)) =
      κ * r ^ 2 * u ^ 4 + 6 * r * (2 - κ * r) * u ^ 2 + 12 * (2 - r) + 3 * κ * r ^ 2 := by
    dsimp [r]; rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; field_simp [hv_pos.ne']; ring
  have hpos24 : 0 < 24 * (1 + (δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) +
      κ * (δ ^ 2 / 24) * ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4)) := by
    rw [hpoly]
    have t1 : 0 ≤ κ * r ^ 2 * u ^ 4 := by positivity
    have t2 : 0 ≤ 6 * r * (2 - κ * r) * u ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg u)
    have t3 : 0 < 12 * (2 - r) := by linarith
    have t4 : 0 ≤ 3 * κ * r ^ 2 := by positivity
    linarith
  exact mul_pos (by linarith) hpdf_pos

private lemma abs_pow_mul_exp_neg_sq_div_le {v : ℝ} (hv : 0 < v) (k : ℕ) (z : ℝ) :
    |z ^ k * Real.exp (-(z ^ 2 / (2 * v)))| ≤
      (1 + (k.factorial : ℝ) / (1 / (4 * v)) ^ k) * Real.exp (-(1 / (4 * v)) * z ^ 2) := by
  set c : ℝ := 1 / (4 * v)
  have hc : 0 < c := by positivity
  have hcz_nn : 0 ≤ c * z ^ 2 := by positivity
  have hpow : (c * z ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (c * z ^ 2) :=
    Real.pow_div_factorial_le_exp _ hcz_nn k
  have hz_bound : |z| ^ k ≤ 1 + (z ^ 2) ^ k := by
    rcases le_or_gt |z| 1 with hz1 | hz1
    · linarith [pow_le_one₀ (n := k) (abs_nonneg z) hz1, (by positivity : 0 ≤ (z ^ 2) ^ k)]
    · have h1 : |z| ^ k ≤ |z| ^ (2 * k) := pow_le_pow_right₀ hz1.le (by omega)
      have h2 : |z| ^ (2 * k) = (z ^ 2) ^ k := by rw [pow_mul, sq_abs]
      linarith
  have hzk_exp : (z ^ 2) ^ k * Real.exp (-(c * z ^ 2)) ≤ (k.factorial : ℝ) / c ^ k := by
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    have h1 : (z ^ 2) ^ k ≤ (k.factorial : ℝ) / c ^ k * Real.exp (c * z ^ 2) := by
      rw [mul_pow] at hpow; rw [div_le_iff₀ hfac] at hpow
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hc k)]; linarith
    calc (z ^ 2) ^ k * Real.exp (-(c * z ^ 2)) ≤
          ((k.factorial : ℝ) / c ^ k * Real.exp (c * z ^ 2)) * Real.exp (-(c * z ^ 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (k.factorial : ℝ) / c ^ k := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_split : Real.exp (-(z ^ 2 / (2 * v))) =
      Real.exp (-(c * z ^ 2)) * Real.exp (-(1 / (4 * v)) * z ^ 2) := by
    rw [← Real.exp_add]; congr 1; dsimp [c]; ring
  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), hexp_split, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc |z| ^ k * Real.exp (-(c * z ^ 2)) ≤ (1 + (z ^ 2) ^ k) * Real.exp (-(c * z ^ 2)) :=
        mul_le_mul_of_nonneg_right hz_bound (Real.exp_pos _).le
    _ = Real.exp (-(c * z ^ 2)) + (z ^ 2) ^ k * Real.exp (-(c * z ^ 2)) := by ring
    _ ≤ 1 + (k.factorial : ℝ) / c ^ k :=
        add_le_add (Real.exp_le_one_iff.mpr (by linarith)) hzk_exp

/-- Every polynomial moment `z ↦ z ^ k * gaussianPDFReal 0 v z` (`v > 0`) is Lebesgue integrable
on `ℝ`. -/
theorem integrable_pow_mul_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 v z) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hc : (0 : ℝ) < 1 / (4 * (v : ℝ)) := by positivity
  set C : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
    (1 + (k.factorial : ℝ) / (1 / (4 * (v : ℝ))) ^ k)
  refine ((integrable_exp_neg_mul_sq hc).const_mul C).mono'
    (((continuous_pow k).mul
      (TauCeti.Probability.contDiff_gaussianPDFReal 0 v (n := 0)).continuous).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, gaussianPDFReal_zero_eq,
    show z ^ k * ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) =
      (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (z ^ k * Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_div_le hv_pos k z)
    (by positivity)).trans_eq (by dsimp [C]; ring)

/-- Every polynomial-weighted centered Gaussian density `z ↦ z ^ k * gaussianPDFReal 0 v z`
(`v > 0`) vanishes along `cocompact ℝ`. -/
theorem tendsto_pow_mul_gaussianPDFReal_zero_cocompact {v : ℝ≥0} (hv : 0 < v) (k : ℕ) :
    Tendsto (fun z : ℝ ↦ z ^ k * gaussianPDFReal 0 v z) (cocompact ℝ) (𝓝 0) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hc : (0 : ℝ) < 1 / (4 * (v : ℝ)) := by positivity
  have hsq : Tendsto (fun z : ℝ ↦ z ^ 2) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    refine ⟨Filter.tendsto_atTop.mpr fun b ↦ eventually_atBot.mpr ⟨-√(max b 0), fun z hz ↦ ?_⟩,
      Filter.tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨√(max b 0), fun z hz ↦ ?_⟩⟩
    · have h2 : max b 0 ≤ (-z) ^ 2 := by
        simpa [Real.sq_sqrt (le_max_right b 0)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith : √(max b 0) ≤ -z) 2
      linarith [le_max_left b 0, show (-z) ^ 2 = z ^ 2 by ring]
    · have h2 : max b 0 ≤ z ^ 2 := by
        simpa [Real.sq_sqrt (le_max_right b 0)] using
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
      linarith [le_max_left b 0]
  have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-(1 / (4 * (v : ℝ))) * z ^ 2))
      (cocompact ℝ) (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    simpa [Function.comp_def, neg_mul] using
      Filter.tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop hc)
  set C : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
    (1 + (k.factorial : ℝ) / (1 / (4 * (v : ℝ))) ^ k)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) (by simpa using hexp.const_mul C)
  rw [Real.norm_eq_abs, gaussianPDFReal_zero_eq,
    show z ^ k * ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) =
      (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * (z ^ k * Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_pow_mul_exp_neg_sq_div_le hv_pos k z)
    (by positivity)).trans_eq (by dsimp [C]; ring)

/-- Every approximated Gaussian density `approxDensity (gaussianPDFReal 0 v) δ κ` (`v > 0`) is
Lebesgue integrable on `ℝ`. -/
theorem integrable_approxDensity_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    Integrable (approxDensity (gaussianPDFReal 0 v) δ κ) := by
  have heq : approxDensity (gaussianPDFReal 0 v) δ κ = fun z ↦
      (1 - δ / (2 * (v : ℝ)) + κ * δ ^ 2 / (8 * (v : ℝ) ^ 2)) * (z ^ 0 * gaussianPDFReal 0 v z) +
      (δ / (2 * (v : ℝ) ^ 2) - κ * δ ^ 2 / (4 * (v : ℝ) ^ 3)) * (z ^ 2 * gaussianPDFReal 0 v z) +
      (κ * δ ^ 2 / (24 * (v : ℝ) ^ 4)) * (z ^ 4 * gaussianPDFReal 0 v z) := by
    ext z; rw [approxDensity_gaussianPDFReal_zero]; simp only [pow_zero, one_mul]
    field_simp [hv.ne']; ring
  rw [heq]
  exact (((integrable_pow_mul_gaussianPDFReal_zero hv 0).const_mul _).add
    ((integrable_pow_mul_gaussianPDFReal_zero hv 2).const_mul _)).add
    ((integrable_pow_mul_gaussianPDFReal_zero hv 4).const_mul _)

/-- **Unit integral normalization**: `∫ z, approxDensity (gaussianPDFReal 0 v) δ κ z = 1` for
all `v > 0` and all real parameters `δ, κ`. -/
theorem integral_approxDensity_gaussianPDFReal_zero {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    ∫ z, approxDensity (gaussianPDFReal 0 v) δ κ z = 1 := by
  let g : ℝ → ℝ := fun z ↦ approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z -
    cdf (gaussianReal 0 v) z
  let g' : ℝ → ℝ := fun z ↦ approxDensity (gaussianPDFReal 0 v) δ κ z - gaussianPDFReal 0 v z
  have hg_deriv : ∀ z, HasDerivAt g (g' z) z := fun z ↦
    (hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).sub
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv.ne' z)
  have hg_int : Integrable g := by
    have heq : g = fun z ↦
        (-δ / (2 * (v : ℝ)) + κ * δ ^ 2 / (8 * (v : ℝ) ^ 2)) * (z ^ 1 * gaussianPDFReal 0 v z) +
        (-κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (z ^ 3 * gaussianPDFReal 0 v z) := by
      ext z; dsimp [g]; rw [approxCdf_gaussianReal_zero]; field_simp [hv.ne']; ring
    rw [heq]
    exact ((integrable_pow_mul_gaussianPDFReal_zero hv 1).const_mul _).add
      ((integrable_pow_mul_gaussianPDFReal_zero hv 3).const_mul _)
  have hg'_int : Integrable g' :=
    (integrable_approxDensity_gaussianPDFReal_zero hv δ κ).sub (integrable_gaussianPDFReal 0 v)
  have hzero : ∫ z, g' z = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hg_deriv hg'_int hg_int
  have hsplit : approxDensity (gaussianPDFReal 0 v) δ κ = fun z ↦ g' z + gaussianPDFReal 0 v z := by
    ext z; dsimp [g']; ring
  rw [hsplit, integral_add hg'_int (integrable_gaussianPDFReal 0 v), hzero, zero_add,
    integral_gaussianPDFReal_eq_one 0 hv.ne']

/-- Monotonicity of `approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ`. -/
theorem monotone_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v) {δ κ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * (v : ℝ)) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2 * (v : ℝ)) :
    Monotone (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) := by
  refine monotone_of_deriv_nonneg (fun z ↦
    (hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).differentiableAt) fun z ↦ ?_
  rw [(hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).deriv]
  exact (approxDensity_gaussianPDFReal_zero_pos hv hδ0 hδ hκ0 hκδ z).le

/-- Strict monotonicity of `approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ`. -/
theorem strictMono_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v) {δ κ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * (v : ℝ)) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2 * (v : ℝ)) :
    StrictMono (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) := by
  refine strictMono_of_deriv_pos fun z ↦ ?_
  rw [(hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).deriv]
  exact approxDensity_gaussianPDFReal_zero_pos hv hδ0 hδ hκ0 hκδ z

/-- Continuity of `approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ`. -/
theorem continuous_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    Continuous (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).continuousAt

private lemma tendsto_approxCdf_gaussianReal_zero_sub_cdf {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    Tendsto (fun z ↦ approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z -
      cdf (gaussianReal 0 v) z) (cocompact ℝ) (𝓝 0) := by
  have heq : (fun z ↦ approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z -
      cdf (gaussianReal 0 v) z) = fun z ↦
        (-δ / (2 * (v : ℝ)) + κ * δ ^ 2 / (8 * (v : ℝ) ^ 2)) *
          (z ^ 1 * gaussianPDFReal 0 v z) +
        (-(κ * δ ^ 2) / (24 * (v : ℝ) ^ 3)) * (z ^ 3 * gaussianPDFReal 0 v z) := by
    ext z; rw [approxCdf_gaussianReal_zero]; field_simp [hv.ne']; ring
  rw [heq]
  simpa only [mul_zero, add_zero] using
    ((tendsto_pow_mul_gaussianPDFReal_zero_cocompact hv 1).const_mul _).add
      ((tendsto_pow_mul_gaussianPDFReal_zero_cocompact hv 3).const_mul _)

/-- Tail limit `F_{δ,κ}(z) → 0` as `z → -∞`. -/
theorem tendsto_approxCdf_gaussianReal_zero_atBot {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    Tendsto (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) atBot (𝓝 0) := by
  simpa only [add_sub_cancel, add_zero] using (isCdf_cdf (gaussianReal 0 v)).tendsto_atBot.add
    ((tendsto_approxCdf_gaussianReal_zero_sub_cdf hv δ κ).mono_left atBot_le_cocompact)

/-- Tail limit `F_{δ,κ}(z) → 1` as `z → +∞`. -/
theorem tendsto_approxCdf_gaussianReal_zero_atTop {v : ℝ≥0} (hv : 0 < v) (δ κ : ℝ) :
    Tendsto (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) atTop (𝓝 1) := by
  simpa only [add_sub_cancel, add_zero] using (isCdf_cdf (gaussianReal 0 v)).tendsto_atTop.add
    ((tendsto_approxCdf_gaussianReal_zero_sub_cdf hv δ κ).mono_left atTop_le_cocompact)

/-- **`IsCdf` validity of `approxCdf`**: whenever `0 < v`, `0 ≤ δ < 2 * v`, `0 ≤ κ`, and
`κ * δ ≤ 2 * v`, `approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ` is a genuine
cumulative distribution function (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_approxCdf_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v) {δ κ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 2 * (v : ℝ)) (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2 * (v : ℝ)) :
    IsCdf (approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ) where
  monotone := monotone_approxCdf_gaussianReal_zero hv hδ0 hδ hκ0 hκδ
  continuousWithinAt_Ici _ := (continuous_approxCdf_gaussianReal_zero hv δ κ).continuousWithinAt
  tendsto_atBot := tendsto_approxCdf_gaussianReal_zero_atBot hv δ κ
  tendsto_atTop := tendsto_approxCdf_gaussianReal_zero_atTop hv δ κ

/-- Symmetry of the centered Gaussian fourth-order approximated CDF:
`approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ (-z) = 1 - approxCdf ... z`. -/
theorem approxCdf_gaussianReal_zero_neg {v : ℝ≥0} (hv : 0 < v) (δ κ z : ℝ) :
    approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ (-z) =
      1 - approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ z := by
  have hcdf_neg : cdf (gaussianReal 0 v) (-z) = 1 - cdf (gaussianReal 0 v) z := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv.ne',
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv.ne',
      sub_zero, sub_zero, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  rw [approxCdf_gaussianReal_zero, approxCdf_gaussianReal_zero, hcdf_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg]
  ring

/-! ### Uniform Lipschitz envelope continuity and `IsCdf` -/

private lemma exists_approxDensity_gaussianPDFReal_zero_le_uniform {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hK0 : 0 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ δ ∈ Set.Icc (0 : ℝ) Δ, ∀ κ ∈ Set.Icc (1 : ℝ) K, ∀ z : ℝ,
      |approxDensity (gaussianPDFReal 0 v) δ κ z| ≤ M := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have hu_exp : ∀ (k : ℕ) (z : ℝ),
      (z ^ 2 / (v : ℝ)) ^ k * Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) ≤
        (k.factorial : ℝ) * 2 ^ k := fun k z ↦ by
    set t : ℝ := z ^ 2 / (2 * (v : ℝ))
    have ht0 : 0 ≤ t := by positivity
    have hpow := Real.pow_div_factorial_le_exp _ ht0 k
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    rw [div_le_iff₀ hfac] at hpow
    have h1 : t ^ k * Real.exp (-t) ≤ k.factorial := by
      calc t ^ k * Real.exp (-t) ≤ (Real.exp t * k.factorial) * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
        _ = k.factorial := by
          rw [mul_comm (Real.exp t), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
            mul_one]
    rw [show z ^ 2 / (v : ℝ) = 2 * t by dsimp [t]; ring, mul_pow, mul_assoc]
    calc (2 : ℝ) ^ k * (t ^ k * Real.exp (-t)) ≤ (2 : ℝ) ^ k * k.factorial :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (k.factorial : ℝ) * 2 ^ k := by ring
  set C₀ : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹
  have hC₀ : 0 < C₀ := by positivity
  set M : ℝ := C₀ * (1 + Δ / (2 * (v : ℝ)) * 3 + K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) * 23)
  refine ⟨M, mul_pos hC₀ (by positivity), fun δ hδ κ hκ z ↦ ?_⟩
  rw [approxDensity_gaussianPDFReal_zero, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 v z)]
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.1
  have hb1 : |(δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2)| ≤
      (Δ / (2 * (v : ℝ))) * (z ^ 2 / (v : ℝ) + 1) := by
    rw [abs_mul, abs_of_nonneg (by linarith [hδ.1]), abs_div, abs_of_pos (sq_pos_of_pos hv_pos)]
    have hnum : |z ^ 2 - (v : ℝ)| ≤ z ^ 2 + (v : ℝ) :=
      abs_le.mpr ⟨by linarith [sq_nonneg z, hv_pos], by linarith [sq_nonneg z, hv_pos]⟩
    calc (δ / 2) * (|z ^ 2 - (v : ℝ)| / (v : ℝ) ^ 2) ≤
          (Δ / 2) * ((z ^ 2 + (v : ℝ)) / (v : ℝ) ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hδ.2 (by norm_num))
          (div_le_div_of_nonneg_right hnum (sq_nonneg _)) (by positivity) (by positivity)
      _ = (Δ / (2 * (v : ℝ))) * (z ^ 2 / (v : ℝ) + 1) := by field_simp [hv_pos.ne']
  have hb2 : |κ * (δ ^ 2 / 24) *
      ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4)| ≤
      K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) * ((z ^ 2 / (v : ℝ)) ^ 2 + 6 * (z ^ 2 / (v : ℝ)) + 3) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * (δ ^ 2 / 24)), abs_div,
      abs_of_pos (pow_pos hv_pos 4)]
    have h3 : |z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2| ≤
        z ^ 4 + 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2 :=
      abs_le.mpr ⟨by nlinarith [sq_nonneg z, sq_nonneg (v : ℝ)],
        by nlinarith [sq_nonneg z, sq_nonneg (v : ℝ)]⟩
    have hκδ2 : κ * (δ ^ 2 / 24) ≤ K * (Δ ^ 2 / 24) :=
      mul_le_mul hκ.2 (div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ.1 hδ.2 2) (by norm_num))
        (by positivity) hK0
    calc κ * (δ ^ 2 / 24) * (|z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2| / (v : ℝ) ^ 4) ≤
          K * (Δ ^ 2 / 24) * ((z ^ 4 + 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4) :=
        mul_le_mul hκδ2 (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
          (by positivity)
      _ = K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) *
            ((z ^ 2 / (v : ℝ)) ^ 2 + 6 * (z ^ 2 / (v : ℝ)) + 3) := by field_simp [hv_pos.ne']
  have htri : |1 + (δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2) +
      κ * (δ ^ 2 / 24) * ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4)| ≤
      1 + (Δ / (2 * (v : ℝ))) * (z ^ 2 / (v : ℝ) + 1) +
        K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) *
          ((z ^ 2 / (v : ℝ)) ^ 2 + 6 * (z ^ 2 / (v : ℝ)) + 3) := by
    have ha1 := abs_add_le (1 + (δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2))
      (κ * (δ ^ 2 / 24) * ((z ^ 4 - 6 * (v : ℝ) * z ^ 2 + 3 * (v : ℝ) ^ 2) / (v : ℝ) ^ 4))
    have ha2 := abs_add_le (1 : ℝ) ((δ / 2) * ((z ^ 2 - (v : ℝ)) / (v : ℝ) ^ 2))
    rw [abs_one] at ha2; linarith
  have hu0 : Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg z) (by positivity)))
  have hu2 := hu_exp 1 z; have hu4 := hu_exp 2 z; norm_num at hu2 hu4
  rw [gaussianPDFReal_zero_eq]
  calc _ ≤ (1 + (Δ / (2 * (v : ℝ))) * (z ^ 2 / (v : ℝ) + 1) +
            K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) *
              ((z ^ 2 / (v : ℝ)) ^ 2 + 6 * (z ^ 2 / (v : ℝ)) + 3)) *
          (C₀ * Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) :=
        mul_le_mul_of_nonneg_right htri (mul_nonneg hC₀.le (Real.exp_pos _).le)
    _ = C₀ * (Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) +
          (Δ / (2 * (v : ℝ))) * (z ^ 2 / (v : ℝ) * Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) +
            Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) +
          K * (Δ ^ 2 / (24 * (v : ℝ) ^ 2)) * ((z ^ 2 / (v : ℝ)) ^ 2 *
            Real.exp (-(z ^ 2 / (2 * (v : ℝ)))) + 6 * (z ^ 2 / (v : ℝ) *
            Real.exp (-(z ^ 2 / (2 * (v : ℝ))))) + 3 * Real.exp (-(z ^ 2 / (2 * (v : ℝ)))))) := by
        ring
    _ ≤ M := by
        dsimp [M]; refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add hu0 ?_) ?_) hC₀.le <;>
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Global continuity of the upper CDF envelope `upperCdfEnvelope` for the centered Gaussian
fourth-order approximation family `approxCdfFamily`. -/
theorem continuous_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ)) :
    Continuous (upperCdfEnvelope
      (approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K)) := by
  set 𝓗 := approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K
  set W := upperCdfEnvelope 𝓗
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨M, hM_pos, hM⟩ := exists_approxDensity_gaussianPDFReal_zero_le_uniform hv hΔ0 hK0
  have hF_lip : ∀ F ∈ 𝓗, ∀ x y : ℝ, |F x - F y| ≤ M * |x - y| := fun F hF x y ↦ by
    rw [mem_approxCdfFamily_iff] at hF
    rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hasDerivAt_approxCdf_gaussianReal_zero hv.ne' δ κ z).hasDerivWithinAt)
      (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hM δ hδ κ hκ z)
      convex_univ (mem_univ y) (mem_univ x)
  have hne : ∀ x : ℝ, ((fun F : ℝ → ℝ ↦ F x) '' 𝓗).Nonempty := fun x ↦
    ⟨cdf (gaussianReal 0 v) x, approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) 0 1,
      mem_approxCdfFamily_iff.mpr ⟨0, ⟨le_rfl, hΔ0⟩, 1, ⟨le_rfl, hK⟩, rfl⟩,
      approxCdf_zero_left _ _ 1 x⟩
  have hbdd : ∀ x : ℝ, BddAbove ((fun F : ℝ → ℝ ↦ F x) '' 𝓗) := fun x ↦ ⟨1, by
    rintro _ ⟨F, hF, rfl⟩
    rw [mem_approxCdfFamily_iff] at hF; rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
    exact (isCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ)
      (zero_le_one.trans hκ.1) ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)).le_one x⟩
  have hW_lip : ∀ x y : ℝ, |W x - W y| ≤ M * |x - y| := fun x y ↦ by
    have hle : ∀ a b : ℝ, W a - W b ≤ M * |a - b| := fun a b ↦ by
      rw [sub_le_iff_le_add]; dsimp [W]; rw [upperCdfEnvelope_def]
      refine csSup_le (hne a) ?_
      rintro _ ⟨F, hF, rfl⟩
      have h1 : F a ≤ M * |a - b| + F b := by linarith [le_abs_self (F a - F b), hF_lip F hF a b]
      have h2 : M * |a - b| + F b ≤ M * |a - b| + upperCdfEnvelope 𝓗 b := by
        gcongr; rw [upperCdfEnvelope_def]; exact le_csSup (hbdd b) ⟨F, hF, rfl⟩
      exact h1.trans h2
    exact abs_le.mpr ⟨by have := hle y x; rw [abs_sub_comm] at this; linarith, hle x y⟩
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hM_pos.le⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hW_lip x y).continuous

/-- **CDF validity of the upper envelope (`IsCdf`)**: under `0 < v`, `0 ≤ Δ < 2 * v`, `1 ≤ K`,
and `K * Δ ≤ 2 * v`, `upperCdfEnvelope (approxCdfFamily ...)` is a genuine cumulative distribution
function (`ProbabilityTheory.IsCdf`). -/
theorem isCdf_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero {v : ℝ≥0} (hv : 0 < v)
    {Δ K : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ < 2 * (v : ℝ)) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2 * (v : ℝ)) :
    IsCdf (upperCdfEnvelope
      (approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  set 𝓗 := approxCdfFamily (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) Δ K
  set W := upperCdfEnvelope 𝓗
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hF_cdf : ∀ F ∈ 𝓗, IsCdf F := fun F hF ↦ by
    rw [mem_approxCdfFamily_iff] at hF; rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
    exact isCdf_approxCdf_gaussianReal_zero hv hδ.1 (hδ.2.trans_lt hΔ) (zero_le_one.trans hκ.1)
      ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)
  have hF₀_mem : (cdf (gaussianReal 0 v) : ℝ → ℝ) ∈ 𝓗 :=
    mem_approxCdfFamily_iff.mpr ⟨0, ⟨le_rfl, hΔ0⟩, 1, ⟨le_rfl, hK⟩,
      (funext (approxCdf_zero_left _ _ 1)).symm⟩
  have hne : ∀ x : ℝ, ((fun F : ℝ → ℝ ↦ F x) '' 𝓗).Nonempty := fun x ↦
    ⟨cdf (gaussianReal 0 v) x, (cdf (gaussianReal 0 v) : ℝ → ℝ), hF₀_mem, rfl⟩
  have hbdd : ∀ x : ℝ, BddAbove ((fun F : ℝ → ℝ ↦ F x) '' 𝓗) := fun x ↦
    ⟨1, by rintro _ ⟨F, hF, rfl⟩; exact (hF_cdf F hF).le_one x⟩
  let err : ℝ → ℝ := fun x ↦
    (Δ / (2 * (v : ℝ)) + 3 * K * Δ ^ 2 / (24 * (v : ℝ) ^ 2)) * |x ^ 1 * gaussianPDFReal 0 v x| +
      (K * Δ ^ 2 / (24 * (v : ℝ) ^ 3)) * |x ^ 3 * gaussianPDFReal 0 v x|
  have herr_ge : ∀ F ∈ 𝓗, ∀ x : ℝ, |F x - cdf (gaussianReal 0 v) x| ≤ err x := by
    intro F hF x; rw [mem_approxCdfFamily_iff] at hF; rcases hF with ⟨δ, hδ, κ, hκ, rfl⟩
    have hδ0 : 0 ≤ δ := hδ.1
    have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.1
    have h1 : |δ / (2 * (v : ℝ))| ≤ Δ / (2 * (v : ℝ)) := by
      rw [abs_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_right hδ.2 (by positivity)
    have h2 : |κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)| ≤ K * Δ ^ 2 / (24 * (v : ℝ) ^ 3) := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hκ.2 (pow_le_pow_left₀ hδ0 hδ.2 2) (by positivity) hK0) (by positivity)
    have hsplit : approxCdf (cdf (gaussianReal 0 v)) (gaussianPDFReal 0 v) δ κ x -
        cdf (gaussianReal 0 v) x =
        (-(δ / (2 * (v : ℝ))) + 3 * (κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (v : ℝ)) *
          (x ^ 1 * gaussianPDFReal 0 v x) -
        (κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (x ^ 3 * gaussianPDFReal 0 v x) := by
      rw [approxCdf_gaussianReal_zero]; field_simp [hv_pos.ne']; ring
    have hcoeff : |-(δ / (2 * (v : ℝ))) + 3 * (κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (v : ℝ)| ≤
        Δ / (2 * (v : ℝ)) + 3 * K * Δ ^ 2 / (24 * (v : ℝ) ^ 2) := by
      calc _ ≤ |-(δ / (2 * (v : ℝ)))| + |3 * (κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (v : ℝ)| :=
            abs_add_le _ _
        _ = |δ / (2 * (v : ℝ))| + 3 * (v : ℝ) * |κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)| := by
            rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
              abs_of_pos hv_pos]; ring
        _ ≤ Δ / (2 * (v : ℝ)) + 3 * (v : ℝ) * (K * Δ ^ 2 / (24 * (v : ℝ) ^ 3)) := by gcongr
        _ = Δ / (2 * (v : ℝ)) + 3 * K * Δ ^ 2 / (24 * (v : ℝ) ^ 2) := by
            field_simp [hv_pos.ne']
    rw [hsplit]
    calc _ ≤ |(-(δ / (2 * (v : ℝ))) + 3 * (κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (v : ℝ)) *
              (x ^ 1 * gaussianPDFReal 0 v x)| +
            |(κ * δ ^ 2 / (24 * (v : ℝ) ^ 3)) * (x ^ 3 * gaussianPDFReal 0 v x)| := abs_sub _ _
      _ ≤ err x := by
          rw [abs_mul _ (x ^ 1 * gaussianPDFReal 0 v x),
            abs_mul _ (x ^ 3 * gaussianPDFReal 0 v x)]
          exact add_le_add (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have herr_tend : Tendsto err (cocompact ℝ) (𝓝 0) := by
    have h1 := tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_pow_mul_gaussianPDFReal_zero_cocompact hv 1)
    have h3 := tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_pow_mul_gaussianPDFReal_zero_cocompact hv 3)
    simpa only [err, Real.norm_eq_abs, mul_zero, add_zero] using
      (h1.const_mul _).add (h3.const_mul _)
  have hW_bounds : ∀ x : ℝ, cdf (gaussianReal 0 v) x ≤ W x ∧
      W x ≤ cdf (gaussianReal 0 v) x + err x := fun x ↦ by
    refine ⟨le_upperCdfEnvelope hF₀_mem (hbdd x), ?_⟩
    dsimp [W]; rw [upperCdfEnvelope_def]
    refine csSup_le (hne x) ?_
    rintro _ ⟨F, hF, rfl⟩
    linarith [le_abs_self (F x - cdf (gaussianReal 0 v) x), herr_ge F hF x]
  have hbot : Tendsto (fun x : ℝ ↦ (cdf (gaussianReal 0 v) x : ℝ)) atBot (𝓝 0) :=
    (isCdf_cdf (gaussianReal 0 v)).tendsto_atBot
  have htop : Tendsto (fun x : ℝ ↦ (cdf (gaussianReal 0 v) x : ℝ)) atTop (𝓝 1) :=
    (isCdf_cdf (gaussianReal 0 v)).tendsto_atTop
  refine ⟨fun x y hxy ↦ ?_,
    fun _ ↦ (continuous_upperCdfEnvelope_approxCdfFamily_gaussianReal_zero hv hΔ0 hΔ hK hKΔ
      ).continuousWithinAt, ?_, ?_⟩
  · dsimp [W]; rw [upperCdfEnvelope_def]; refine csSup_le (hne x) ?_
    rintro _ ⟨F, hF, rfl⟩
    exact ((hF_cdf F hF).monotone hxy).trans (le_upperCdfEnvelope hF (hbdd y))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hbot
      (by simpa only [add_zero] using hbot.add (herr_tend.mono_left atBot_le_cocompact))
      (fun x ↦ (hW_bounds x).1) (fun x ↦ (hW_bounds x).2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le htop
      (by simpa only [add_zero] using htop.add (herr_tend.mono_left atTop_le_cocompact))
      (fun x ↦ (hW_bounds x).1) (fun x ↦ (hW_bounds x).2)

/-! ### Submodularity failure for approximated Gaussian density families ((4.8) `\label{32}`) -/

private lemma withDensity_approxDensity_stdNormal_measureReal {δ κ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 2)
    (hκ0 : 0 ≤ κ) (hκδ : κ * δ ≤ 2) :
    let f := approxDensity (gaussianPDFReal 0 1) δ κ
    let F := approxCdf (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1) δ κ
    let P := volume.withDensity (fun z ↦ ENNReal.ofReal (f z))
    IsProbabilityMeasure P ∧ (∀ a : ℝ, P.real (Set.Iio a) = F a) ∧
    (∀ b : ℝ, P.real (Set.Ioi b) = 1 - F b) ∧
    (∀ a b : ℝ, a ≤ b → P.real (Set.Ioo a b) = F b - F a) := by
  intro f F P
  have hf_pos : ∀ z, 0 < f z := approxDensity_gaussianPDFReal_zero_pos zero_lt_one hδ0
    (by simpa using hδ) hκ0 (by simpa using hκδ)
  have hf_nn : ∀ z, 0 ≤ f z := fun z ↦ (hf_pos z).le
  have hf_int : Integrable f := integrable_approxDensity_gaussianPDFReal_zero one_pos δ κ
  have hF_deriv : ∀ z, HasDerivAt F (f z) z :=
    hasDerivAt_approxCdf_gaussianReal_zero one_ne_zero δ κ
  have hprob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (Eventually.of_forall hf_nn),
      integral_approxDensity_gaussianPDFReal_zero one_pos δ κ, ENNReal.ofReal_one]⟩
  have hreal : ∀ {s : Set ℝ}, MeasurableSet s → P.real s = ∫ z in s, f z := fun {s} hs ↦ by
    rw [Measure.real, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Eventually.of_forall fun _ ↦ hf_nn _),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ hf_nn z)]
  have hIic : ∀ a : ℝ, P.real (Set.Iic a) = F a := fun a ↦ by
    rw [hreal measurableSet_Iic]
    have ht1 : Tendsto (fun t : ℝ ↦ ∫ z in t..a, f z) atBot (𝓝 (∫ z in Set.Iic a, f z)) :=
      intervalIntegral_tendsto_integral_Iic a hf_int.integrableOn tendsto_id
    have heq : (fun t : ℝ ↦ ∫ z in t..a, f z) = fun t ↦ F a - F t := funext fun t ↦
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF_deriv z)
        hf_int.intervalIntegrable
    have ht2 : Tendsto (fun t : ℝ ↦ ∫ z in t..a, f z) atBot (𝓝 (F a)) := by
      rw [heq]; simpa only [sub_zero] using (tendsto_const_nhds (x := F a)).sub
        (tendsto_approxCdf_gaussianReal_zero_atBot one_pos δ κ)
    exact tendsto_nhds_unique ht1 ht2
  refine ⟨hprob, fun a ↦ ?_, fun b ↦ ?_, fun a b hab ↦ ?_⟩
  · rw [hreal measurableSet_Iio, ← integral_Iic_eq_integral_Iio, ← hreal measurableSet_Iic, hIic a]
  · rw [show Set.Ioi b = (Set.Iic b)ᶜ from Set.compl_Iic.symm,
      probReal_compl_eq_one_sub₀ measurableSet_Iic.nullMeasurableSet, hIic b]
  · rw [hreal measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hF_deriv z)
      hf_int.intervalIntegrable

private lemma approxDensity_family_not_isPseudoCapacity
    {Δ K : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < 2) (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2)
    (𝓗 : Set (Measure ℝ))
    (hsub : ∀ P ∈ 𝓗, ∃ δ ∈ Set.Icc (0 : ℝ) Δ, ∃ κ ∈ Set.Icc (1 : ℝ) K, P = volume.withDensity
      (fun z ↦ ENNReal.ofReal (approxDensity (gaussianPDFReal 0 1) δ κ z)))
    (hmem_pos : ∀ δ ∈ Set.Ioc (0 : ℝ) Δ, volume.withDensity
      (fun z ↦ ENNReal.ofReal (approxDensity (gaussianPDFReal 0 1) δ 1 z)) ∈ 𝓗) :
    ¬ IsPseudoCapacity (upperProb 𝓗) := by
  intro hw
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  set P₀ : Measure ℝ := gaussianReal 0 1
  set E₁ : Set ℝ := Set.Iio (-1)
  set E₂ : Set ℝ := Set.Ioo (-1 / 2) (1 / 2)
  set E₃ : Set ℝ := Set.Ioi 1
  set A : Set ℝ := E₁ ∪ E₂
  set B : Set ℝ := E₂ ∪ E₃
  have hdisj12 : Disjoint E₁ E₂ := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    by linarith [mem_Iio.mp h₁, (mem_Ioo.mp h₂).1]
  have hdisj23 : Disjoint E₂ E₃ := Set.disjoint_left.mpr fun _ h₂ h₃ ↦
    by linarith [(mem_Ioo.mp h₂).2, mem_Ioi.mp h₃]
  have hdisj13 : Disjoint E₁ E₃ := Set.disjoint_left.mpr fun _ h₁ h₃ ↦
    by linarith [mem_Iio.mp h₁, mem_Ioi.mp h₃]
  have hAB_inter : A ∩ B = E₂ := by
    ext x; simp only [A, B, mem_inter_iff, mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Or.inl hx⟩⟩
    rintro ⟨hx₁ | hx₂, hx₂' | hx₃⟩ <;>
      first | exact hx₂' | exact hx₂ | exact False.elim (hdisj13.notMem_of_mem_left hx₁ hx₃)
  have hprob : ∀ P ∈ 𝓗, IsProbabilityMeasure P := fun P hP ↦ by
    obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hsub P hP
    exact (withDensity_approxDensity_stdNormal_measureReal hδ.1 (hδ.2.trans_lt hΔ)
      (zero_le_one.trans hκ.1) ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)).1
  have hPΔ_mem := hmem_pos Δ ⟨hΔ0, le_rfl⟩
  have hne : 𝓗.Nonempty := ⟨_, hPΔ_mem⟩
  have hP₀_events : P₀.real E₁ = cdf P₀ (-1) ∧ P₀.real E₃ = 1 - cdf P₀ 1 ∧
      P₀.real E₂ = cdf P₀ (1 / 2) - cdf P₀ (-1 / 2) := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · rw [show E₁ = Set.Iio (-1) from rfl,
        measureReal_congr (Iio_ae_eq_Iic' (measure_singleton _)), ← cdf_eq_real]
    · rw [show E₃ = Set.Ioi 1 from rfl, show Set.Ioi (1 : ℝ) = (Set.Iic 1)ᶜ from Set.compl_Iic.symm,
        probReal_compl_eq_one_sub₀ measurableSet_Iic.nullMeasurableSet, ← cdf_eq_real]
    · rw [show E₂ = Set.Ioo (-1 / 2) (1 / 2) from rfl,
        TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          (l := -1 / 2) (r := 1 / 2) (by norm_num) subset_rfl Ioo_subset_Icc_self]
      simp [P₀]
  have hdiff : ∀ {δ κ : ℝ}, δ ∈ Set.Icc (0 : ℝ) Δ → κ ∈ Set.Icc (1 : ℝ) K →
      let P := volume.withDensity
        (fun z ↦ ENNReal.ofReal (approxDensity (gaussianPDFReal 0 1) δ κ z))
      P.real E₁ - P₀.real E₁ = (δ / 2 - κ * δ ^ 2 / 12) * gaussianPDFReal 0 1 1 ∧
      P.real E₃ - P₀.real E₃ = (δ / 2 - κ * δ ^ 2 / 12) * gaussianPDFReal 0 1 1 ∧
      P₀.real E₂ - P.real E₂ = (δ / 2 - 11 * κ * δ ^ 2 / 96) * gaussianPDFReal 0 1 (1 / 2) := by
    intro δ κ hδ hκ P
    obtain ⟨_, hIio, hIoi, hIoo⟩ := withDensity_approxDensity_stdNormal_measureReal hδ.1
      (hδ.2.trans_lt hΔ) (zero_le_one.trans hκ.1)
      ((mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ)
    have hψ_neg := TauCeti.Probability.gaussianPDFReal_zero_neg 1
    have hψ_neg2 : gaussianPDFReal 0 1 (-1 / 2) = gaussianPDFReal 0 1 (1 / 2) := by
      rw [neg_div]; exact hψ_neg (1 / 2)
    refine ⟨?_, ?_, ?_⟩
    · rw [show E₁ = Set.Iio (-1) from rfl, hIio (-1), hP₀_events.1,
        approxCdf_gaussianReal_zero_one, hψ_neg 1]; norm_num; ring
    · rw [show E₃ = Set.Ioi 1 from rfl, hIoi 1, hP₀_events.2.1, approxCdf_gaussianReal_zero_one]
      norm_num; ring
    · rw [show E₂ = Set.Ioo (-1 / 2) (1 / 2) from rfl, hIoo (-1 / 2) (1 / 2) (by norm_num),
        hP₀_events.2.2, approxCdf_gaussianReal_zero_one, approxCdf_gaussianReal_zero_one,
        hψ_neg2]; ring
  have hψ1_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  have hψhalf_pos : 0 < gaussianPDFReal 0 1 (1 / 2) := gaussianPDFReal_pos 0 1 (1 / 2) one_ne_zero
  have hpdf_ratio : gaussianPDFReal 0 1 (1 / 2) = Real.exp (3 / 8 : ℝ) * gaussianPDFReal 0 1 1 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one,
      show Real.exp (-((1 / 2 : ℝ) ^ 2 / 2)) = Real.exp (3 / 8 : ℝ) * Real.exp (-((1 : ℝ) ^ 2 / 2))
        from by rw [← Real.exp_add]; congr 1; norm_num]
    ring
  have hratio_lb : (11 / 8 : ℝ) * gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 (1 / 2) := by
    rw [hpdf_ratio]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (3 / 8 : ℝ)]) hψ1_pos.le
  have hratio_ub : gaussianPDFReal 0 1 (1 / 2) < 2 * gaussianPDFReal 0 1 1 := by
    have hexp : Real.exp (3 / 8 : ℝ) < 2 := by
      refine lt_of_pow_lt_pow_left₀ 8 (by norm_num) ?_
      rw [← Real.exp_nat_mul, show (8 : ℕ) * (3 / 8 : ℝ) = (3 : ℕ) * 1 by norm_num,
        Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).trans
        (by norm_num)
    rw [hpdf_ratio]; exact mul_lt_mul_of_pos_right hexp hψ1_pos
  have hdiff_bound : ∀ {δ κ : ℝ}, δ ∈ Set.Icc (0 : ℝ) Δ → κ ∈ Set.Icc (1 : ℝ) K →
      (δ / 2 - κ * δ ^ 2 / 12) * gaussianPDFReal 0 1 1 ≤
        (δ / 2 - 11 * κ * δ ^ 2 / 96) * gaussianPDFReal 0 1 (1 / 2) := fun {δ κ} hδ hκ ↦ by
    have hκδ2 : κ * δ ^ 2 ≤ 2 * δ := by
      have hκδ : κ * δ ≤ 2 := (mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ
      nlinarith [mul_le_mul_of_nonneg_right hκδ hδ.1]
    have hnn_half : 0 ≤ δ / 2 - 11 * κ * δ ^ 2 / 96 := by linarith [hδ.1, hκδ2]
    have hcoef : δ / 2 - κ * δ ^ 2 / 12 ≤ (δ / 2 - 11 * κ * δ ^ 2 / 96) * (11 / 8) := by
      linarith [hδ.1, hκδ2]
    calc (δ / 2 - κ * δ ^ 2 / 12) * gaussianPDFReal 0 1 1 ≤
          ((δ / 2 - 11 * κ * δ ^ 2 / 96) * (11 / 8)) * gaussianPDFReal 0 1 1 :=
        mul_le_mul_of_nonneg_right hcoef hψ1_pos.le
      _ = (δ / 2 - 11 * κ * δ ^ 2 / 96) * ((11 / 8) * gaussianPDFReal 0 1 1) := by ring
      _ ≤ (δ / 2 - 11 * κ * δ ^ 2 / 96) * gaussianPDFReal 0 1 (1 / 2) :=
        mul_le_mul_of_nonneg_left hratio_lb hnn_half
  have hA_le : ∀ P ∈ 𝓗, P.real A ≤ P₀.real A := fun P hP ↦ by
    have := hprob P hP; obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hsub P hP
    obtain ⟨h1, _, h2⟩ := hdiff hδ hκ; have hle := hdiff_bound hδ hκ
    rw [show A = E₁ ∪ E₂ from rfl, measureReal_union hdisj12 measurableSet_Ioo,
      measureReal_union hdisj12 measurableSet_Ioo]; linarith
  have hB_le : ∀ P ∈ 𝓗, P.real B ≤ P₀.real B := fun P hP ↦ by
    have := hprob P hP; obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hsub P hP
    obtain ⟨_, h3, h2⟩ := hdiff hδ hκ; have hle := hdiff_bound hδ hκ
    rw [show B = E₂ ∪ E₃ from rfl, measureReal_union hdisj23 measurableSet_Ioi,
      measureReal_union hdisj23 measurableSet_Ioi]; linarith
  have hE₂_le : ∀ P ∈ 𝓗, P.real E₂ ≤ P₀.real E₂ := fun P hP ↦ by
    obtain ⟨δ, hδ, κ, hκ, rfl⟩ := hsub P hP; obtain ⟨_, _, h2⟩ := hdiff hδ hκ
    have hκδ2 : κ * δ ^ 2 ≤ 2 * δ := by
      have hκδ : κ * δ ≤ 2 := (mul_le_mul hκ.2 hδ.2 hδ.1 hK0).trans hKΔ
      nlinarith [mul_le_mul_of_nonneg_right hκδ hδ.1]
    linarith [mul_nonneg (by linarith [hδ.1, hκδ2] : 0 ≤ δ / 2 - 11 * κ * δ ^ 2 / 96)
      hψhalf_pos.le]
  have hsup_eq : ∀ {S : Set ℝ}, (∀ P ∈ 𝓗, P.real S ≤ P₀.real S) →
      (∀ δ ∈ Set.Ioc (0 : ℝ) Δ, P₀.real S - (volume.withDensity (fun z ↦ ENNReal.ofReal
        (approxDensity (gaussianPDFReal 0 1) δ 1 z))).real S ≤ δ * gaussianPDFReal 0 1 (1 / 2)) →
      upperProb 𝓗 S = P₀.real S := fun {S} hle hgap ↦ by
    refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    · rw [upperProb_apply]; exact csSup_le (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hle P hP)
    · set δ : ℝ := min Δ (ε / (2 * gaussianPDFReal 0 1 (1 / 2)))
      have hδ_mem : δ ∈ Set.Ioc (0 : ℝ) Δ :=
        ⟨lt_min hΔ0 (by positivity), min_le_left _ _⟩
      have hδ_bound : δ * gaussianPDFReal 0 1 (1 / 2) ≤ ε / 2 := calc
        δ * gaussianPDFReal 0 1 (1 / 2) ≤
            (ε / (2 * gaussianPDFReal 0 1 (1 / 2))) * gaussianPDFReal 0 1 (1 / 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hψhalf_pos.le
        _ = ε / 2 := by field_simp [hψhalf_pos.ne']
      linarith [hgap δ hδ_mem, le_upperProb_of_mem hprob (hmem_pos δ hδ_mem) S]
  have hδ_gap : ∀ {δ : ℝ}, δ ∈ Set.Ioc (0 : ℝ) Δ →
      0 ≤ (δ / 2 - 1 * δ ^ 2 / 12) * gaussianPDFReal 0 1 1 ∧
      (δ / 2 - 11 * 1 * δ ^ 2 / 96) * gaussianPDFReal 0 1 (1 / 2) ≤
        δ * gaussianPDFReal 0 1 (1 / 2) := fun {δ} hδ ↦ by
    have hδ2 : δ < 2 := hδ.2.trans_lt hΔ
    exact ⟨mul_nonneg (by nlinarith [hδ.1, hδ2]) hψ1_pos.le,
      mul_le_mul_of_nonneg_right (by nlinarith [hδ.1, sq_nonneg δ]) hψhalf_pos.le⟩
  have hA_eq : upperProb 𝓗 A = P₀.real A := hsup_eq hA_le fun δ hδ ↦ by
    have := (withDensity_approxDensity_stdNormal_measureReal hδ.1.le (hδ.2.trans_lt hΔ)
      zero_le_one (by linarith [hδ.2.trans_lt hΔ])).1
    obtain ⟨h1, _, h2⟩ := hdiff ⟨hδ.1.le, hδ.2⟩ ⟨le_rfl, hK⟩; obtain ⟨hc1, hc2⟩ := hδ_gap hδ
    rw [show A = E₁ ∪ E₂ from rfl, measureReal_union hdisj12 measurableSet_Ioo,
      measureReal_union hdisj12 measurableSet_Ioo]; linarith
  have hB_eq : upperProb 𝓗 B = P₀.real B := hsup_eq hB_le fun δ hδ ↦ by
    have := (withDensity_approxDensity_stdNormal_measureReal hδ.1.le (hδ.2.trans_lt hΔ)
      zero_le_one (by linarith [hδ.2.trans_lt hΔ])).1
    obtain ⟨_, h3, h2⟩ := hdiff ⟨hδ.1.le, hδ.2⟩ ⟨le_rfl, hK⟩; obtain ⟨hc1, hc2⟩ := hδ_gap hδ
    rw [show B = E₂ ∪ E₃ from rfl, measureReal_union hdisj23 measurableSet_Ioi,
      measureReal_union hdisj23 measurableSet_Ioi]; linarith
  have hE₂_eq : upperProb 𝓗 E₂ = P₀.real E₂ := hsup_eq hE₂_le fun δ hδ ↦ by
    obtain ⟨_, _, h2⟩ := hdiff ⟨hδ.1.le, hδ.2⟩ ⟨le_rfl, hK⟩
    obtain ⟨_, hc2⟩ := hδ_gap hδ; linarith
  set Pstar := volume.withDensity
    (fun z ↦ ENNReal.ofReal (approxDensity (gaussianPDFReal 0 1) Δ 1 z))
  have hPstar_prob : IsProbabilityMeasure Pstar := hprob Pstar hPΔ_mem
  have hPstar_gt : P₀.real (A ∪ B) < Pstar.real (A ∪ B) := by
    obtain ⟨h1, h3, h2⟩ := hdiff ⟨hΔ0.le, le_rfl⟩ ⟨le_rfl, hK⟩
    have hunion_split : ∀ P : Measure ℝ, IsProbabilityMeasure P →
        P.real (A ∪ B) = P.real E₁ + P.real E₂ + P.real E₃ := fun P _ ↦ by
      rw [show A ∪ B = (E₁ ∪ E₂) ∪ E₃ from by ext x; simp only [A, B, mem_union]; tauto,
        measureReal_union (Disjoint.union_left hdisj13 hdisj23) measurableSet_Ioi,
        measureReal_union hdisj12 measurableSet_Ioo]
    rw [hunion_split P₀ inferInstance, hunion_split Pstar hPstar_prob]
    have hpos_half : 0 < Δ / 2 - 11 * 1 * Δ ^ 2 / 96 := by nlinarith [hΔ0, hΔ]
    have hlt_ratio : (Δ / 2 - 11 * 1 * Δ ^ 2 / 96) * gaussianPDFReal 0 1 (1 / 2) <
        (Δ / 2 - 11 * 1 * Δ ^ 2 / 96) * (2 * gaussianPDFReal 0 1 1) :=
      mul_lt_mul_of_pos_left hratio_ub hpos_half
    have hle_two : (Δ / 2 - 11 * 1 * Δ ^ 2 / 96) * (2 * gaussianPDFReal 0 1 1) ≤
        2 * (Δ / 2 - 1 * Δ ^ 2 / 12) * gaussianPDFReal 0 1 1 := by
      have hcoef : 2 * (Δ / 2 - 11 * 1 * Δ ^ 2 / 96) ≤ 2 * (Δ / 2 - 1 * Δ ^ 2 / 12) := by
        nlinarith [sq_nonneg Δ]
      have hmul := mul_le_mul_of_nonneg_right hcoef hψ1_pos.le
      linarith
    linarith
  have hA_meas : MeasurableSet A := measurableSet_Iio.union measurableSet_Ioo
  have hB_meas : MeasurableSet B := measurableSet_Ioo.union measurableSet_Ioi
  have hsubmod := hw.union_add_inter_le hA_meas hB_meas
  have hP₀_eq := measureReal_union_add_inter hB_meas (measure_ne_top P₀ A) (measure_ne_top P₀ B)
  have hup_AB := hPstar_gt.trans_le (le_upperProb_of_mem hprob hPΔ_mem (A ∪ B))
  rw [hAB_inter, hA_eq, hB_eq, hE₂_eq] at hsubmod; rw [hAB_inter] at hP₀_eq; linarith

/-- **Submodularity failure for equation (4.8)**: for every valid parameter pair
`(Δ, K)` (`0 < Δ < 2`, `1 ≤ K`, `K * Δ ≤ 2`), the credal upper probability over the probability
measures induced by `approxDensityFamily (gaussianPDFReal 0 1) Δ K` violates the 2-alternating
axiom (2.1)(e) on `A = (-∞, -1) ∪ (-1/2, 1/2)` and `B = (-1/2, 1/2) ∪ (1, ∞)`. -/
theorem upperProb_approxDensityFamily_not_isPseudoCapacity {Δ K : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < 2)
    (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2) :
    ¬ IsPseudoCapacity (upperProb
      {P : Measure ℝ | ∃ f ∈ approxDensityFamily (gaussianPDFReal 0 1) Δ K,
        P = volume.withDensity (fun z ↦ ENNReal.ofReal (f z))}) := by
  refine approxDensity_family_not_isPseudoCapacity hΔ0 hΔ hK hKΔ _ ?_ fun δ hδ ↦
    ⟨approxDensity (gaussianPDFReal 0 1) δ 1,
      mem_approxDensityFamily_iff.mpr ⟨δ, hδ, 1, ⟨le_rfl, hK⟩, rfl⟩, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_approxDensityFamily_iff] at hf; rcases hf with ⟨δ, hδ, κ, hκ, rfl⟩
  exact ⟨δ, ⟨hδ.1.le, hδ.2⟩, κ, hκ, rfl⟩

/-- `approxDensityFamilyIcc` version of `upperProb_approxDensityFamily_not_isPseudoCapacity`. -/
theorem upperProb_approxDensityFamilyIcc_not_isPseudoCapacity {Δ K : ℝ} (hΔ0 : 0 < Δ) (hΔ : Δ < 2)
    (hK : 1 ≤ K) (hKΔ : K * Δ ≤ 2) :
    ¬ IsPseudoCapacity (upperProb
      {P : Measure ℝ | ∃ f ∈ approxDensityFamilyIcc (gaussianPDFReal 0 1) Δ K,
        P = volume.withDensity (fun z ↦ ENNReal.ofReal (f z))}) := by
  refine approxDensity_family_not_isPseudoCapacity hΔ0 hΔ hK hKΔ _ ?_ fun δ hδ ↦
    ⟨approxDensity (gaussianPDFReal 0 1) δ 1,
      mem_approxDensityFamilyIcc_iff.mpr ⟨δ, ⟨hδ.1.le, hδ.2⟩, 1, ⟨le_rfl, hK⟩, rfl⟩, rfl⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_approxDensityFamilyIcc_iff] at hf; rcases hf with ⟨δ, hδ, κ, hκ, rfl⟩
  exact ⟨δ, hδ, κ, hκ, rfl⟩

end Section4_1

end Papers.arxiv_2212_12419
