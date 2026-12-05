module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ludwig Baringhaus and Rudolf Grübel, "Discrete mixture representations of parametric distribution
families: geometry and statistics", arXiv:2206.11094 (v1), https://arxiv.org/abs/2206.11094.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Fisher Information and Cramér–Rao MSE Bounds for Noncentral Chi-Squared Mixtures

Formalization of Section 5.2 (`\label{subsec:FI}`), Section 5.3 (`\label{subsec:MSE}`, chi-squared
part), and the Appendix proof of Proposition 12 (`\label{prop:suffchi}`) from Ludwig Baringhaus and
Rudolf Grübel, "Discrete mixture representations of parametric distribution families: geometry and
statistics" (`arXiv:2206.11094v1`).

## Main declarations

- `besselI_neg_half`, `besselI_half`, `noncentralChiSquaredPDFReal_one_eq_cosh`,
  `noncentralChiSquaredPDFReal_three_eq_sinh`, `hasDerivAt_noncentralChiSquaredPDFReal_one`,
  `hasDerivAt_log_noncentralChiSquaredPDFReal_one`, `noncentralChiSqFisherInfo`,
  `noncentralChiSqFisherInfo_def`, `poissonFisherInfo`, `poissonFisherInfo_def`,
  `poissonFisherInfo_eq`, `memLp_poissonScore`, `poissonScore`, `poissonScore_def`,
  `poissonScore_ae_eq`, `hasScoreAt_poissonMeasure`, `fisherInfo_poissonMeasure`,
  `memLp_noncentralChiSqScore`, `noncentralChiSqScore`, `noncentralChiSqScore_def`,
  `noncentralChiSqScore_ae_eq`, `hasScoreAt_noncentralChiSquaredMeasure_one`,
  `fisherInfo_noncentralChiSquaredMeasure_one`, `noncentralChiSqFisherInfo_eq_integral`,
  `noncentralChiSqFisherRatio`, `noncentralChiSqFisherRatio_def`,
  `tendsto_noncentralChiSqFisherRatio_zero`, `tendsto_noncentralChiSqFisherRatio_atTop`,
  `strictMonoOn_noncentralChiSqFisherRatio`, `noncentralChiSqFisherInfo_lt_half_poisson`,
  `noncentralChiSqFisherInfo_le_half_poisson`, `momentEstimator_chiSq_unbiased`,
  `variance_momentEstimator_chiSq`, `variance_poisson_lt_momentEstimator_chiSq`,
  `noncentralChiSqFisherRatio_bounds`

## Source correspondence

- `BaringhausGruebelEJSfinal.tex` (`arXiv:2206.11094v1`):
  - Appendix (`\label{prop:suffchi}`, lines 1604–1653): `besselI_neg_half`, `besselI_half`,
    `noncentralChiSquaredPDFReal_one_eq_cosh`, `noncentralChiSquaredPDFReal_three_eq_sinh`,
    `hasDerivAt_noncentralChiSquaredPDFReal_one`,
    `hasDerivAt_log_noncentralChiSquaredPDFReal_one`, `poissonFisherInfo_eq`.
  - Section 5.2 (`\label{subsec:FI}`, Eq. `(19)` `\label{eq:classical}`, Prop. 12
    `\label{prop:suffchi}`, Eqs. `(20)`–`(22)` `\label{eq:FIintegral}`, `\label{eq:prop_r}`,
    `\label{eq:FIinequ}`, Appendix Eq. `(33)` `\label{eq:monoton}`, lines 974–1008, 1654–1723):
    `noncentralChiSqFisherInfo`, `poissonFisherInfo`, `poissonScore`, `hasScoreAt_poissonMeasure`,
    `fisherInfo_poissonMeasure`, `noncentralChiSqScore`,
    `hasScoreAt_noncentralChiSquaredMeasure_one`, `fisherInfo_noncentralChiSquaredMeasure_one`,
    `noncentralChiSqFisherInfo_eq_integral`, `noncentralChiSqFisherRatio`,
    `tendsto_noncentralChiSqFisherRatio_zero`, `tendsto_noncentralChiSqFisherRatio_atTop`,
    `strictMonoOn_noncentralChiSqFisherRatio`, `noncentralChiSqFisherInfo_lt_half_poisson`,
    `noncentralChiSqFisherInfo_le_half_poisson`.
  - Section 5.3 (`\label{subsec:MSE}`, chi-squared part, Eq. `(23)` `\label{eq:FIbounds}`, lines
    1018–1046): `momentEstimator_chiSq_unbiased`, `variance_momentEstimator_chiSq`,
    `variance_poisson_lt_momentEstimator_chiSq`, `noncentralChiSqFisherRatio_bounds`.

-/

public section

noncomputable section

namespace Papers.arxiv_2206_11094

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Nat Topology ProbabilityTheory

/-! ### Half-order Bessel identities and closed-form noncentral chi-squared densities -/

private lemma factorial_mul_gamma_add_half (j : ℕ) :
    (j ! : ℝ) * Gamma ((j : ℝ) + 1 / 2) = ((2 * j)! : ℝ) / (2 : ℝ) ^ (2 * j) * √π := by
  induction j with
  | zero => rw [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.cast_zero, zero_add,
      Gamma_one_half_eq]; simp
  | succ j ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        show ((j : ℝ) + 1 + 1 / 2) = ((j : ℝ) + 1 / 2) + 1 by ring, Gamma_add_one (by positivity)]
      calc (((j : ℝ) + 1) * (j ! : ℝ)) * (((j : ℝ) + 1 / 2) * Gamma ((j : ℝ) + 1 / 2))
          = ((j : ℝ) + 1) * ((j : ℝ) + 1 / 2) * ((j ! : ℝ) * Gamma ((j : ℝ) + 1 / 2)) := by ring
        _ = ((j : ℝ) + 1) * ((j : ℝ) + 1 / 2) *
            (((2 * j)! : ℝ) / (2 : ℝ) ^ (2 * j) * √π) := by rw [ih]
        _ = ((2 * (j + 1))! : ℝ) / (2 : ℝ) ^ (2 * (j + 1)) * √π := by
            rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
            push_cast; rw [pow_add, pow_add]; ring

private lemma rpow_neg_half_half_div {u : ℝ} (hu : 0 < u) :
    (u / 2) ^ (-(1 / 2 : ℝ)) / √π = √(2 / (π * u)) := by
  rw [rpow_neg (by positivity : 0 ≤ u / 2), ← sqrt_eq_rpow, ← sqrt_inv, inv_div,
    ← sqrt_div (by positivity), div_div, mul_comm u π]

/-- Half-order modified Bessel identity of order $-1/2$:
$I_{-1/2}(u) = \sqrt{2 / (\pi u)} \cosh u$ for $u > 0$. -/
theorem besselI_neg_half (u : ℝ) (hu : 0 < u) :
    besselI (-(1 / 2 : ℝ)) u = √(2 / (π * u)) * cosh u := by
  refine (hasSum_besselI (-(1 / 2 : ℝ)) u).unique ?_
  convert (hasSum_cosh u).mul_left (√(2 / (π * u))) using 2 with j
  rw [show 2 * (j : ℝ) + -(1 / 2 : ℝ) = -(1 / 2 : ℝ) + ((2 * j : ℕ) : ℝ) by push_cast; ring,
    rpow_add (by positivity : 0 < u / 2), rpow_natCast,
    show (j : ℝ) + -(1 / 2 : ℝ) + 1 = (j : ℝ) + 1 / 2 by ring,
    factorial_mul_gamma_add_half j, div_pow, ← rpow_neg_half_half_div hu]
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hfac : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpi, hfac]

/-- Half-order modified Bessel identity of order $1/2$:
$I_{1/2}(u) = \sqrt{2 / (\pi u)} \sinh u$ for $u > 0$. -/
theorem besselI_half (u : ℝ) (hu : 0 < u) :
    besselI (1 / 2 : ℝ) u = √(2 / (π * u)) * sinh u := by
  refine (hasSum_besselI (1 / 2 : ℝ) u).unique ?_
  convert (hasSum_sinh u).mul_left (√(2 / (π * u))) using 2 with j
  rw [show 2 * (j : ℝ) + (1 / 2 : ℝ) = -(1 / 2 : ℝ) + ((2 * j + 1 : ℕ) : ℝ) by
      push_cast; ring,
    rpow_add (by positivity : 0 < u / 2), rpow_natCast,
    show (j : ℝ) + (1 / 2 : ℝ) + 1 = ((j : ℝ) + 1 / 2) + 1 by ring,
    Gamma_add_one (by positivity), ← mul_assoc, mul_comm (j ! : ℝ) ((j : ℝ) + 1 / 2),
    mul_assoc ((j : ℝ) + 1 / 2), factorial_mul_gamma_add_half j, div_pow,
    ← rpow_neg_half_half_div hu, Nat.factorial_succ, pow_succ]
  push_cast
  have hpi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have h2j : ((2 * j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hpi, h2j]; ring

private lemma coeff_one_eq_rpow {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    (1 / 2 : ℝ) * (x / (2 * θ)) ^ (-(1 / 4 : ℝ)) * √(2 / (π * √(2 * θ * x))) =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) := by
  have hsq : √(2 * θ * x) ^ 2 = 2 * θ * x := sq_sqrt (by positivity)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, ← rpow_two ((x / (2 * θ)) ^ _), ← rpow_mul (by positivity),
    show -(1 / 4 : ℝ) * 2 = -(1 / 2 : ℝ) by norm_num, sq_sqrt (by positivity),
    ← rpow_two ((2 * π * x) ^ _), ← rpow_mul (by positivity),
    show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, ← rpow_two ((x / (2 * θ)) ^ _), ← rpow_mul (by positivity),
    show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one]
  simp only [div_pow, mul_pow, inv_pow, one_pow, hsq]
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp [hpi, hθ.ne', hx.ne']

private lemma coeff_three_eq_rpow {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    (1 / 2 : ℝ) * (x / (2 * θ)) ^ (1 / 4 : ℝ) * √(2 / (π * √(2 * θ * x))) =
      (4 * π * θ) ^ (-(1 / 2 : ℝ)) := by
  have hsq : √(2 * θ * x) ^ 2 = 2 * θ * x := sq_sqrt (by positivity)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, ← rpow_two ((x / (2 * θ)) ^ _), ← rpow_mul (by positivity),
    show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num, sq_sqrt (by positivity),
    ← rpow_two ((4 * π * θ) ^ _), ← rpow_mul (by positivity),
    show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, ← rpow_two ((x / (2 * θ)) ^ _), ← rpow_mul (by positivity),
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, rpow_one]
  simp only [div_pow, mul_pow, inv_pow, one_pow, hsq]
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp [hpi, hθ.ne', hx.ne']; ring

private lemma sqrt_div_mul_rpow_eq {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    √(x / (2 * θ)) * (2 * π * x) ^ (-(1 / 2 : ℝ)) = (4 * π * θ) ^ (-(1 / 2 : ℝ)) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, sq_sqrt (by positivity), ← rpow_two ((2 * π * x) ^ _),
    ← rpow_two ((4 * π * θ) ^ _), ← rpow_mul (by positivity), ← rpow_mul (by positivity),
    show -(1 / 2 : ℝ) * 2 = -1 by norm_num, rpow_neg_one, rpow_neg_one]
  have hpi : π ≠ 0 := pi_pos.ne'
  field_simp [hpi, hθ.ne', hx.ne']; ring

/-- Closed-form continuous density of $\chi^2_1(2\theta)$ on $(0, \infty)$ for $\theta > 0$:
$g_{1,\theta}(x) = (2 \pi x)^{-1/2} \exp(-\theta - x/2) \cosh(\sqrt{2\theta x})$. -/
theorem noncentralChiSquaredPDFReal_one_eq_cosh {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    noncentralChiSquaredPDFReal 1 (NNReal.mk (2 * θ) (by positivity)) x =
      (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * cosh (√(2 * θ * x)) := by
  have hl : (0 : ℝ≥0) < NNReal.mk (2 * θ) (by positivity) :=
    NNReal.coe_pos.mp (by change (0 : ℝ) < 2 * θ; positivity)
  rw [noncentralChiSquaredPDFReal_eq_besselI zero_le_one hl hx]
  simp only [NNReal.coe_mk]
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring, show (1 : ℝ) / 4 - 1 / 2 = -(1 / 4 : ℝ) by ring,
    besselI_neg_half _ (sqrt_pos.mpr (by positivity)), show -(x + 2 * θ) / 2 = -θ - x / 2 by ring]
  calc (1 / 2 : ℝ) * exp (-θ - x / 2) * (x / (2 * θ)) ^ (-(1 / 4 : ℝ)) *
        (√(2 / (π * √(2 * θ * x))) * cosh (√(2 * θ * x)))
      = ((1 / 2 : ℝ) * (x / (2 * θ)) ^ (-(1 / 4 : ℝ)) * √(2 / (π * √(2 * θ * x)))) *
          exp (-θ - x / 2) * cosh (√(2 * θ * x)) := by ring
    _ = _ := by rw [coeff_one_eq_rpow hθ hx]

/-- Closed-form continuous density of $\chi^2_3(2\theta)$ on $(0, \infty)$ for $\theta > 0$:
$g_{3,\theta}(x) = (4 \pi \theta)^{-1/2} \exp(-\theta - x/2) \sinh(\sqrt{2\theta x})$. -/
theorem noncentralChiSquaredPDFReal_three_eq_sinh {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    noncentralChiSquaredPDFReal 3 (NNReal.mk (2 * θ) (by positivity)) x =
      (4 * π * θ) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * sinh (√(2 * θ * x)) := by
  have hl : (0 : ℝ≥0) < NNReal.mk (2 * θ) (by positivity) :=
    NNReal.coe_pos.mp (by change (0 : ℝ) < 2 * θ; positivity)
  rw [noncentralChiSquaredPDFReal_eq_besselI (by norm_num) hl hx]
  simp only [NNReal.coe_mk]
  rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by ring, show (3 : ℝ) / 4 - 1 / 2 = 1 / 4 by ring,
    besselI_half _ (sqrt_pos.mpr (by positivity)), show -(x + 2 * θ) / 2 = -θ - x / 2 by ring]
  calc (1 / 2 : ℝ) * exp (-θ - x / 2) * (x / (2 * θ)) ^ (1 / 4 : ℝ) *
        (√(2 / (π * √(2 * θ * x))) * sinh (√(2 * θ * x)))
      = ((1 / 2 : ℝ) * (x / (2 * θ)) ^ (1 / 4 : ℝ) * √(2 / (π * √(2 * θ * x)))) *
          exp (-θ - x / 2) * sinh (√(2 * θ * x)) := by ring
    _ = _ := by rw [coeff_three_eq_rpow hθ hx]

/-- Derivative of the $\chi^2_1(2\theta)$ density with respect to $\theta$:
$\frac{\mathrm{d}}{\mathrm{d}\theta} g_{1,\theta}(x) = g_{3,\theta}(x) - g_{1,\theta}(x)$
for $\theta > 0$ and $x > 0$. -/
theorem hasDerivAt_noncentralChiSquaredPDFReal_one {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (fun t ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)
      (noncentralChiSquaredPDFReal 3 (toNNReal (2 * θ)) x -
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x) θ := by
  let f : ℝ → ℝ := fun t ↦ (2 * π * x) ^ (-(1 / 2 : ℝ)) * (exp (-t - x / 2) * cosh (√(2 * t * x)))
  have hf_eq : (fun t ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x) =ᶠ[𝓝 θ] f := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    rw [toNNReal_of_nonneg (by linarith [mem_Ioi.mp ht] : 0 ≤ 2 * t)]
    exact (noncentralChiSquaredPDFReal_one_eq_cosh (mem_Ioi.mp ht) hx).trans (mul_assoc _ _ _)
  have hd_exp : HasDerivAt (fun t ↦ exp (-t - x / 2)) (-exp (-θ - x / 2)) θ := by
    simpa only [mul_neg, mul_one] using ((hasDerivAt_neg θ).sub_const (x / 2)).exp
  have hd_sqrt : HasDerivAt (fun t ↦ √(2 * t * x)) (x / √(2 * θ * x)) θ := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * t * x) (2 * x) θ := by
      simpa only [mul_comm (2 : ℝ), one_mul] using ((hasDerivAt_id' θ).const_mul 2).mul_const x
    refine (HasDerivAt.sqrt hlin (by positivity : 2 * θ * x ≠ 0)).congr_deriv ?_; field_simp
  have hd_f : HasDerivAt f ((2 * π * x) ^ (-(1 / 2 : ℝ)) *
        ((-exp (-θ - x / 2)) * cosh (√(2 * θ * x)) +
          exp (-θ - x / 2) * (sinh (√(2 * θ * x)) * (x / √(2 * θ * x))))) θ :=
    (hd_exp.mul hd_sqrt.cosh).const_mul ((2 * π * x) ^ (-(1 / 2 : ℝ)))
  refine (hd_f.congr_of_eventuallyEq hf_eq).congr_deriv ?_
  rw [toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ),
    noncentralChiSquaredPDFReal_one_eq_cosh hθ hx, noncentralChiSquaredPDFReal_three_eq_sinh hθ hx]
  have h1 : x / √(2 * θ * x) = √(x / (2 * θ)) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; field_simp [hθ.ne', hx.ne']
  have hcoeff : (2 * π * x) ^ (-(1 / 2 : ℝ)) * (x / √(2 * θ * x)) = (4 * π * θ) ^ (-(1 / 2 : ℝ)) :=
    by rw [h1, mul_comm, sqrt_div_mul_rpow_eq hθ hx]
  calc (2 * π * x) ^ (-(1 / 2 : ℝ)) * ((-exp (-θ - x / 2)) * cosh (√(2 * θ * x)) +
          exp (-θ - x / 2) * (sinh (√(2 * θ * x)) * (x / √(2 * θ * x))))
      = ((2 * π * x) ^ (-(1 / 2 : ℝ)) * (x / √(2 * θ * x))) * exp (-θ - x / 2) *
          sinh (√(2 * θ * x)) -
          (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * cosh (√(2 * θ * x)) := by ring
    _ = _ := by rw [hcoeff]

/-- Log-density score of $\chi^2_1(2\theta)$ with respect to $\theta$:
$\frac{\mathrm{d}}{\mathrm{d}\theta} \log g_{1,\theta}(x) =
\sqrt{x / (2\theta)} \tanh(\sqrt{2\theta x}) - 1$ for $\theta > 0$ and $x > 0$. -/
theorem hasDerivAt_log_noncentralChiSquaredPDFReal_one {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (fun t ↦ log (noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x))
      (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) θ := by
  have hg1_pos : noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x ≠ 0 :=
    (noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero) hx).ne'
  refine ((hasDerivAt_noncentralChiSquaredPDFReal_one hθ hx).log hg1_pos).congr_deriv ?_
  rw [toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ),
    noncentralChiSquaredPDFReal_one_eq_cosh hθ hx, noncentralChiSquaredPDFReal_three_eq_sinh hθ hx,
    sub_div, div_self (by positivity), tanh_eq_sinh_div_cosh]
  have hcosh_ne : cosh (√(2 * θ * x)) ≠ 0 := (cosh_pos _).ne'
  have hexp_ne : exp (-θ - x / 2) ≠ 0 := (exp_pos _).ne'
  have h42 : (4 * π * θ) ^ (-(1 / 2 : ℝ)) / (2 * π * x) ^ (-(1 / 2 : ℝ)) = √(x / (2 * θ)) := by
    rw [div_eq_iff (by positivity : (2 * π * x) ^ (-(1 / 2 : ℝ)) ≠ 0), sqrt_div_mul_rpow_eq hθ hx]
  calc ((4 * π * θ) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * sinh (√(2 * θ * x))) /
        ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * cosh (√(2 * θ * x))) - 1
      = ((4 * π * θ) ^ (-(1 / 2 : ℝ)) / (2 * π * x) ^ (-(1 / 2 : ℝ))) *
          (sinh (√(2 * θ * x)) / cosh (√(2 * θ * x))) - 1 := by field_simp [hexp_ne, hcosh_ne]
    _ = _ := by rw [h42]

/-! ### Fisher information comparison and monotonicity -/

/-- Fisher information $i_{\mathfrak{F}}(\theta)$ of the noncentral chi-squared family
$\chi^2_1(2\theta)$ defined via the log-density score integral on $(0, \infty)$. -/
@[expose] def noncentralChiSqFisherInfo (θ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (deriv (fun t ↦ log (noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) θ) ^ 2 *
    noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x

/-- Definitional unfolding of `noncentralChiSqFisherInfo`. -/
lemma noncentralChiSqFisherInfo_def (θ : ℝ) :
    noncentralChiSqFisherInfo θ =
      ∫ x in Set.Ioi (0 : ℝ),
        (deriv (fun t ↦ log (noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) θ) ^ 2 *
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x := rfl

/-- Fisher information $i_{\mathfrak{E}}(\theta)$ of the Poisson family $\mathrm{Po}(\theta)$
defined via the log-PMF score series on $\mathbb{N}$. -/
@[expose] def poissonFisherInfo (θ : ℝ) : ℝ :=
  ∑' k : ℕ, (deriv (fun t ↦ log ((poissonMeasure (toNNReal t)).real {k})) θ) ^ 2 *
    (poissonMeasure (toNNReal θ)).real {k}

/-- Definitional unfolding of `poissonFisherInfo`. -/
lemma poissonFisherInfo_def (θ : ℝ) :
    poissonFisherInfo θ =
      ∑' k : ℕ, (deriv (fun t ↦ log ((poissonMeasure (toNNReal t)).real {k})) θ) ^ 2 *
        (poissonMeasure (toNNReal θ)).real {k} := rfl

private lemma hasDerivAt_log_poissonMeasure_singleton {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    HasDerivAt (fun t ↦ log ((poissonMeasure (toNNReal t)).real {k})) ((k : ℝ) / θ - 1) θ := by
  let f : ℝ → ℝ := fun t ↦ -t + (k : ℝ) * log t - log (k !)
  have hf_eq : (fun t ↦ log ((poissonMeasure (toNNReal t)).real {k})) =ᶠ[𝓝 θ] f := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    rw [toNNReal_of_nonneg ht_pos.le, poissonMeasure_real_singleton]
    simp only [NNReal.coe_mk]
    rw [log_div (by positivity) (by positivity),
      log_mul (exp_pos _).ne' (pow_ne_zero k ht_pos.ne'), log_exp, log_pow]
  exact (((((hasDerivAt_neg θ).add ((hasDerivAt_log hθ.ne').const_mul (k : ℝ))).sub_const
    (log (k !))).congr_deriv (by ring)).congr_of_eventuallyEq hf_eq)

/-- Exact evaluation of the Poisson Fisher information: $i_{\mathfrak{E}}(\theta) = 1 / \theta$
for $\theta > 0$. -/
theorem poissonFisherInfo_eq {θ : ℝ} (hθ : 0 < θ) : poissonFisherInfo θ = 1 / θ := by
  rw [poissonFisherInfo_def]
  have hterm : ∀ k : ℕ,
      (deriv (fun t ↦ log ((poissonMeasure (toNNReal t)).real {k})) θ) ^ 2 *
        (poissonMeasure (toNNReal θ)).real {k} =
      (1 / θ ^ 2) * (exp (-θ) * θ ^ k / k ! * ((k : ℝ) - θ) ^ 2) := fun k ↦ by
    rw [(hasDerivAt_log_poissonMeasure_singleton hθ k).deriv,
      toNNReal_of_nonneg hθ.le, poissonMeasure_real_singleton]
    simp only [NNReal.coe_mk]; field_simp [hθ.ne']
  simp_rw [hterm, tsum_mul_left]
  have hvar : ∑' k : ℕ, exp (-θ) * θ ^ k / k ! * ((k : ℝ) - θ) ^ 2 = θ := by
    have hmean : ∫ k : ℕ, (k : ℝ) ∂(poissonMeasure (NNReal.mk θ hθ.le)) = θ := by
      simp [NNReal.coe_mk]
    have hv := variance_eq_integral (X := fun k : ℕ ↦ (k : ℝ))
      (μ := poissonMeasure (NNReal.mk θ hθ.le)) Measurable.of_discrete.aemeasurable
    rw [hmean, variance_natCast_poissonMeasure (NNReal.mk θ hθ.le)] at hv
    have hcoe : ((NNReal.mk θ hθ.le : ℝ≥0) : ℝ) = θ := rfl
    rw [hcoe, integral_poissonMeasure] at hv
    simpa only [NNReal.coe_mk, smul_eq_mul] using hv.symm
  rw [hvar]; field_simp [hθ.ne']

/-! #### Connection to `InformationTheory.HasScoreAt` and `InformationTheory.fisherInfo` -/

private lemma mgf_natCast_poissonMeasure (r : ℝ≥0) (t : ℝ) :
    mgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) t = exp ((r : ℝ) * (exp t - 1)) := by
  rw [mgf, integral_poissonMeasure]
  have h := (hasSum_pow_poissonMeasure r (exp t)).tsum_eq
  rw [mul_comm (exp t - 1) _] at h; rw [← h]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, mul_comm t (k : ℝ), exp_nat_mul]

private lemma poissonMeasure_eq_tilted {r : ℝ} (hr : 0 < r) :
    poissonMeasure (toNNReal r) = (poissonMeasure 1).tilted (fun k : ℕ ↦ log r * (k : ℝ)) := by
  apply Measure.ext_of_singleton; intro k
  rw [tilted_mul_apply_eq_ofReal_integral_mgf, integral_singleton, poissonMeasure_real_singleton,
    mgf_natCast_poissonMeasure 1 (log r), toNNReal_of_nonneg hr.le, poissonMeasure_singleton]
  simp only [NNReal.coe_mk, NNReal.coe_one, one_pow, exp_log hr, smul_eq_mul]
  congr 1; rw [exp_mul, exp_log hr, rpow_natCast]
  field_simp [(exp_pos _).ne']; rw [← exp_add]; congr 1; ring

/-- Square-integrability of the Poisson score function under $\mathrm{Po}(\theta)$ for
$\theta > 0$. -/
theorem memLp_poissonScore {θ : ℝ} (hθ : 0 < θ) :
    MemLp (fun k : ℕ ↦ ((k : ℝ) - θ) / θ) 2 (poissonMeasure (toNNReal θ)) := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
  have h1 : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (poissonMeasure (toNNReal θ)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (by
      simpa only [← rpow_two] using
        integrable_natCast_rpow_poissonMeasure (toNNReal θ) (by norm_num))
  exact (((h1.sub (memLp_const θ)).const_mul θ⁻¹).ae_eq (ae_of_all _ fun k ↦ by
    dsimp only [Pi.sub_apply]; field_simp [hθ.ne'])).integrable_sq

/-- Parametric score of the Poisson family $t \mapsto \mathrm{Po}(t)$ at $\theta > 0$ in
$L^2(\mathrm{Po}(\theta))$, representing $k \mapsto (k - \theta) / \theta$. -/
@[expose] def poissonScore {θ : ℝ} (hθ : 0 < θ) : Lp ℝ 2 (poissonMeasure (toNNReal θ)) :=
  (memLp_poissonScore hθ).toLp (fun k : ℕ ↦ ((k : ℝ) - θ) / θ)

/-- Definitional unfolding of `poissonScore`. -/
lemma poissonScore_def {θ : ℝ} (hθ : 0 < θ) :
    poissonScore hθ = (memLp_poissonScore hθ).toLp (fun k : ℕ ↦ ((k : ℝ) - θ) / θ) := rfl

/-- Almost-everywhere evaluation of `poissonScore hθ`. -/
theorem poissonScore_ae_eq {θ : ℝ} (hθ : 0 < θ) :
    (poissonScore hθ : ℕ → ℝ) =ᵐ[poissonMeasure (toNNReal θ)] fun k : ℕ ↦ ((k : ℝ) - θ) / θ :=
  MemLp.coeFn_toLp (memLp_poissonScore hθ)

/-- The Poisson family $t \mapsto \mathrm{Po}(t)$ is differentiable in quadratic mean at every
$\theta > 0$ with score `poissonScore hθ`. -/
theorem hasScoreAt_poissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.HasScoreAt (fun t ↦ poissonMeasure (toNNReal t)) θ (poissonScore hθ) := by
  have hdom : log θ ∈ interior (integrableExpSet (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1)) := by
    have hset : integrableExpSet (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) = Set.univ := by
      ext t; simpa [integrableExpSet, Function.comp_def] using
        (integrable_exp_mul_id_map_cast_poissonMeasure 1 t).comp_measurable
          (by fun_prop : Measurable (Nat.cast : ℕ → ℝ))
    simp [hset]
  have hcomp := (InformationTheory.hasScoreAt_tilted_mul (μ := poissonMeasure 1)
    (X := fun k : ℕ ↦ (k : ℝ)) hdom).comp_hasDerivAt (hasDerivAt_log hθ.ne')
  have hfam : (fun t ↦ (poissonMeasure 1).tilted (fun k : ℕ ↦ log t * (k : ℝ))) =ᶠ[𝓝 θ]
      fun t ↦ poissonMeasure (toNNReal t) :=
    eventually_of_mem (Ioi_mem_nhds hθ) fun t ht ↦ (poissonMeasure_eq_tilted (mem_Ioi.mp ht)).symm
  refine hcomp.congr_nhds hfam ?_
  have hderiv_cgf : deriv (cgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1)) (log θ) = θ := by
    have hcgf_eq : cgf (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) = fun t ↦ exp t - 1 := by
      ext t; rw [cgf, mgf_natCast_poissonMeasure]; simp
    rw [hcgf_eq, ((hasDerivAt_exp (log θ)).sub_const 1).deriv, exp_log hθ]
  have hsmul_ae : ((θ⁻¹ • InformationTheory.tiltedScore (fun k : ℕ ↦ (k : ℝ))
      (poissonMeasure 1) hdom :
        Lp ℝ 2 ((poissonMeasure 1).tilted (fun k : ℕ ↦ log θ * (k : ℝ)))) : ℕ → ℝ) =ᵐ[
      (poissonMeasure 1).tilted (fun k : ℕ ↦ log θ * (k : ℝ))] fun k : ℕ ↦ ((k : ℝ) - θ) / θ := by
    filter_upwards [Lp.coeFn_smul θ⁻¹
      (InformationTheory.tiltedScore (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure 1) hdom),
      InformationTheory.tiltedScore_ae_eq hdom] with k hk1 hk2
    rw [hk1, Pi.smul_apply, smul_eq_mul, hk2, hderiv_cgf]; ring
  have hps : (fun k : ℕ ↦ ((k : ℝ) - θ) / θ) =ᵐ[(poissonMeasure 1).tilted
      (fun k : ℕ ↦ log θ * (k : ℝ))] (poissonScore hθ : ℕ → ℝ) := by
    rw [← poissonMeasure_eq_tilted hθ]; exact (poissonScore_ae_eq hθ).symm
  exact hsmul_ae.trans hps

/-- Agreement of `InformationTheory.fisherInfo` for the Poisson family with
`poissonFisherInfo θ = 1 / θ`. -/
theorem fisherInfo_poissonMeasure {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.fisherInfo (fun t ↦ poissonMeasure (toNNReal t)) θ =
      ENNReal.ofReal (poissonFisherInfo θ) := by
  have hs := hasScoreAt_poissonMeasure hθ
  have hreal : (InformationTheory.fisherInfo (fun t ↦ poissonMeasure (toNNReal t)) θ).toReal =
      poissonFisherInfo θ := by
    rw [hs.toReal_fisherInfo_eq_variance, poissonFisherInfo_eq hθ,
      variance_congr (poissonScore_ae_eq hθ)]
    have hfun : (fun k : ℕ ↦ ((k : ℝ) - θ) / θ) = fun k : ℕ ↦ (k : ℝ) * θ⁻¹ + (-1) := by
      ext k; field_simp [hθ.ne']; ring
    rw [hfun, variance_add_const (by fun_prop), variance_mul_const,
      variance_natCast_poissonMeasure, toNNReal_of_nonneg hθ.le]
    simp only [NNReal.coe_mk]; field_simp [hθ.ne']
  rw [← hreal, ENNReal.ofReal_toReal hs.fisherInfo_ne_top]

private lemma measurable_tanh : Measurable tanh := by
  have h : tanh = fun x ↦ sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [h]; exact (continuous_sinh.div continuous_cosh (fun x ↦ (cosh_pos x).ne')).measurable

private lemma score_sq_le {θ t x : ℝ} (hθ : 0 < θ) (ht : θ / 2 ≤ t) (hx : 0 < x) :
    (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) ^ 2 ≤ 2 * (x / θ) + 2 := by
  have h_abs : |√(x / (2 * t)) * tanh (√(2 * t * x)) - 1| ≤ √(x / θ) + 1 := by
    have hle_t : √(x / (2 * t)) ≤ √(x / θ) :=
      sqrt_le_sqrt (div_le_div_of_nonneg_left hx.le hθ (by linarith))
    calc |√(x / (2 * t)) * tanh (√(2 * t * x)) - 1|
        ≤ |√(x / (2 * t)) * tanh (√(2 * t * x))| + |1| := abs_sub _ _
      _ ≤ √(x / (2 * t)) * 1 + 1 := by
          rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_one]
          gcongr; exact (abs_tanh_lt_one _).le
      _ ≤ √(x / θ) + 1 := by linarith
  have hsq1 : (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) ^ 2 ≤ (√(x / θ) + 1) ^ 2 := by
    rw [← sq_abs (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
  have hsq2 : (√(x / θ) + 1) ^ 2 ≤ 2 * (√(x / θ)) ^ 2 + 2 := by nlinarith [sq_nonneg (√(x / θ) - 1)]
  rw [sq_sqrt (by positivity)] at hsq2; linarith

/-- Square-integrability of the $\chi^2_1(2\theta)$ score function under $\chi^2_1(2\theta)$
for $\theta > 0$. -/
theorem memLp_noncentralChiSqScore {θ : ℝ} (hθ : 0 < θ) :
    MemLp (fun x : ℝ ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0) 2
      (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))) := by
  let μ := noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))
  let f : ℝ → ℝ := fun x ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  have hf_meas : Measurable f := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((measurable_id.div_const (2 * θ)).sqrt.mul
      (measurable_tanh.comp (measurable_const.mul measurable_id).sqrt)).sub measurable_const)
    measurable_const
  refine (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2 ?_
  refine (((integrable_id_noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))).const_mul
    (2 * θ⁻¹)).add (integrable_const 2)).mono' (hf_meas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))] with x _
  rw [Real.norm_of_nonneg (sq_nonneg _)]; dsimp only [f, Pi.add_apply, id_eq]
  split_ifs with hx
  · have hs := score_sq_le hθ (by linarith : θ / 2 ≤ θ) hx
    have hcalc : 2 * (x / θ) + 2 = 2 * θ⁻¹ * x + 2 := by field_simp [hθ.ne']
    linarith
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; positivity

/-- Candidate score in $L^2(\chi^2_1(2\theta))$ for $\theta > 0$, given on $(0, \infty)$ by
$x \mapsto \sqrt{x / (2\theta)} \tanh(\sqrt{2\theta x}) - 1$. -/
@[expose] def noncentralChiSqScore {θ : ℝ} (hθ : 0 < θ) :
    Lp ℝ 2 (noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))) :=
  (memLp_noncentralChiSqScore hθ).toLp
    (fun x : ℝ ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0)

/-- Definitional unfolding of `noncentralChiSqScore`. -/
lemma noncentralChiSqScore_def {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqScore hθ = (memLp_noncentralChiSqScore hθ).toLp
      (fun x : ℝ ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0) := rfl

/-- Almost-everywhere evaluation of `noncentralChiSqScore hθ`. -/
theorem noncentralChiSqScore_ae_eq {θ : ℝ} (hθ : 0 < θ) :
    (noncentralChiSqScore hθ : ℝ → ℝ) =ᵐ[noncentralChiSquaredMeasure 1 (toNNReal (2 * θ))]
      fun x : ℝ ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0 :=
  MemLp.coeFn_toLp (memLp_noncentralChiSqScore hθ)

private lemma noncentralChiSqScore_ae_vol {θ : ℝ} (hθ : 0 < θ) :
    ∀ᵐ x ∂volume, 0 < x →
      (noncentralChiSqScore hθ) x = √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 := by
  have hcoe : ∀ᵐ x ∂(volume.withDensity (noncentralChiSquaredPDF 1 (toNNReal (2 * θ)))),
      (noncentralChiSqScore hθ) x =
        if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0 :=
    ae_mono (noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _).symm.le
      (noncentralChiSqScore_ae_eq hθ)
  rw [ae_withDensity_iff (measurable_noncentralChiSquaredPDF 1 _)] at hcoe
  filter_upwards [hcoe] with x hx_imp hx_pos
  have hpos := noncentralChiSquaredPDF_pos (l := toNNReal (2 * θ)) zero_le_one (Or.inl one_ne_zero)
    hx_pos
  rw [hx_imp hpos.ne', ite_eq_left hx_pos]

private lemma noncentralChiSquaredPDFReal_uniform_bound {θ c x : ℝ} (hθ : 0 < θ)
    (hc1 : θ / 2 ≤ c) (hc2 : c ≤ 3 * θ / 2) (hx : 0 < x) :
    noncentralChiSquaredPDFReal 1 (toNNReal (2 * c)) x ≤
      exp (5 * θ / 2) * (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-x / 4) := by
  rw [toNNReal_of_nonneg (by linarith : 0 ≤ 2 * c),
    noncentralChiSquaredPDFReal_one_eq_cosh (by linarith) hx]
  have hcosh_le : cosh (√(2 * c * x)) ≤ exp (√(3 * θ * x)) := by
    have h1 : cosh (√(2 * c * x)) ≤ exp (√(2 * c * x)) := by
      have hneg : -√(2 * c * x) ≤ √(2 * c * x) := by linarith [sqrt_nonneg (2 * c * x)]
      rw [cosh_eq]; linarith [exp_le_exp.mpr hneg]
    exact h1.trans (exp_le_exp.mpr (sqrt_le_sqrt (by nlinarith)))
  have hsqrt_le : √(3 * θ * x) ≤ x / 4 + 3 * θ := by
    have hsq : 0 ≤ (√x / 2 - √(3 * θ)) ^ 2 := sq_nonneg _
    have hprod : √(3 * θ * x) = √(3 * θ) * √x := sqrt_mul (by positivity) x
    nlinarith [sq_sqrt hx.le, sq_sqrt (by positivity : 0 ≤ 3 * θ)]
  calc (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-c - x / 2) * cosh (√(2 * c * x))
      ≤ (2 * π * x) ^ (-(1 / 2 : ℝ)) * (exp (-c - x / 2) * exp (√(3 * θ * x))) := by
        rw [mul_assoc]; gcongr
    _ = (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-c - x / 2 + √(3 * θ * x)) := by rw [← exp_add]
    _ ≤ (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (5 * θ / 2 + (-x / 4)) :=
        mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [exp_add]; ring

private lemma hasDerivAt_sqrt_noncentralChiSquaredPDFReal_one {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s ↦ √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * s)) x))
      ((1 / 2 : ℝ) * (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) *
        √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) t := by
  have hg_pos : 0 < noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x :=
    noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero) hx
  have hd_g := hasDerivAt_noncentralChiSquaredPDFReal_one ht hx
  have hd_g_eq : noncentralChiSquaredPDFReal 3 (toNNReal (2 * t)) x -
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x =
      (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) *
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x :=
    ((eq_div_iff hg_pos.ne').mp ((hasDerivAt_log_noncentralChiSquaredPDFReal_one ht hx).unique
      (hd_g.log hg_pos.ne'))).symm
  refine (HasDerivAt.sqrt hd_g hg_pos.ne').congr_deriv ?_
  have hsq : noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x =
      √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x) *
        √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x) := (mul_self_sqrt hg_pos.le).symm
  rw [hd_g_eq]; nth_rw 1 [hsq]; field_simp [(sqrt_pos.mpr hg_pos).ne']

private lemma dqm_chiSq_slope_quad_bound {θ t x : ℝ} (hθ : 0 < θ)
    (ht1 : θ / 2 ≤ t) (ht2 : t ≤ 3 * θ / 2) (hx : 0 < x) :
    ((1 / 2 : ℝ) * (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) *
      √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) ^ 2 ≤
    (1 / 4 : ℝ) * exp (5 * θ / 2) * (2 * π) ^ (-(1 / 2 : ℝ)) *
      (2 / θ * (x ^ (1 / 2 : ℝ) * exp (-(1 / 4 : ℝ) * x)) +
        2 * (x ^ (-(1 / 2 : ℝ)) * exp (-(1 / 4 : ℝ) * x))) := by
  have hx_half : x / θ * x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) / θ := by
    rw [div_mul_eq_mul_div, show x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) by
      nth_rw 1 [← rpow_one x]; rw [← rpow_add hx]; norm_num]
  calc ((1 / 2 : ℝ) * (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) *
          √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) ^ 2
      = (1 / 4 : ℝ) * (√(x / (2 * t)) * tanh (√(2 * t * x)) - 1) ^ 2 *
          √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x) ^ 2 := by ring
    _ ≤ (1 / 4 : ℝ) * (2 * (x / θ) + 2) *
          (exp (5 * θ / 2) * (2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-x / 4)) := by
        rw [sq_sqrt (noncentralChiSquaredPDFReal_nonneg _ _ _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (score_sq_le hθ ht1 hx) (by norm_num))
          (noncentralChiSquaredPDFReal_uniform_bound hθ ht1 ht2 hx)
          (noncentralChiSquaredPDFReal_nonneg _ _ _) (by positivity)
    _ = (1 / 4 : ℝ) * exp (5 * θ / 2) * (2 * π) ^ (-(1 / 2 : ℝ)) *
          (2 * (x / θ * x ^ (-(1 / 2 : ℝ))) * exp (-x / 4) +
            2 * (x ^ (-(1 / 2 : ℝ)) * exp (-x / 4))) := by
        rw [mul_rpow (by positivity) hx.le]; ring
    _ = _ := by rw [hx_half, show -(1 / 4 : ℝ) * x = -x / 4 by ring]; ring

private lemma dqm_chiSq_mvt_slope {θ h x : ℝ} (hθ : 0 < θ) (hh_le : |h| ≤ θ / 2) (hh_ne : h ≠ 0)
    (hx : 0 < x) :
    ∃ c ∈ Icc (θ / 2) (3 * θ / 2),
      (√(noncentralChiSquaredPDFReal 1 (toNNReal (2 * (θ + h))) x) -
          √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x)) / h =
        (1 / 2 : ℝ) * (√(x / (2 * c)) * tanh (√(2 * c * x)) - 1) *
          √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * c)) x) := by
  have hh_bounds := abs_le.mp hh_le
  have hcont : ∀ s ∈ Icc (θ / 2) (3 * θ / 2),
      ContinuousAt (fun t ↦ √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) s :=
    fun s hs ↦
      (hasDerivAt_sqrt_noncentralChiSquaredPDFReal_one (by linarith [hs.1]) hx).continuousAt
  rcases lt_or_gt_of_ne hh_ne with hh_lt | hh_gt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * s)) x)) _
      (by linarith : θ + h < θ)
      (fun s hs ↦ (hcont s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousWithinAt)
      (fun s hs ↦ hasDerivAt_sqrt_noncentralChiSquaredPDFReal_one (by linarith [hs.1]) hx)
    refine ⟨c, ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩, ?_⟩
    rw [hc_eq, sub_add_cancel_left, div_neg, ← neg_div, neg_sub]
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun s ↦ √(noncentralChiSquaredPDFReal 1 (toNNReal (2 * s)) x)) _
      (by linarith : θ < θ + h)
      (fun s hs ↦ (hcont s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousWithinAt)
      (fun s hs ↦ hasDerivAt_sqrt_noncentralChiSquaredPDFReal_one (by linarith [hs.1]) hx)
    exact ⟨c, ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩, by rw [hc_eq, add_sub_cancel_left]⟩

/-- **Quadratic-mean score regularity for $\chi^2_1(2\theta)$**: for every $\theta > 0$,
$t \mapsto \chi^2_1(2t)$ admits `noncentralChiSqScore hθ` as its parametric score at $\theta$. -/
theorem hasScoreAt_noncentralChiSquaredMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.HasScoreAt
      (fun t ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * t))) θ (noncentralChiSqScore hθ) := by
  let P : ℝ → Measure ℝ := fun t ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * t))
  let g : ℝ → ℝ → ℝ := fun t x ↦ noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x
  let u_fn : ℝ → ℝ := fun x ↦ if 0 < x then √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 else 0
  have hP_prob : ∀ t, IsProbabilityMeasure (P t) :=
    fun t ↦ isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one _
  refine ⟨hP_prob θ, Eventually.of_forall fun h ↦ hP_prob (θ + h), ?_⟩
  have hrem_eq : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P θ) (P (θ + h)) h (noncentralChiSqScore hθ) =
        ∫ x in Ioi (0 : ℝ),
          ((√(g (θ + h) x) - √(g θ x)) / h - (1 / 2) * u_fn x * √(g θ x)) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with h hh_ne
    have _ := hP_prob θ; have _ := hP_prob (θ + h)
    have h_ac : ∀ t, P t ≪ volume := fun t ↦ by
      rw [show P t = volume.withDensity (noncentralChiSquaredPDF 1 (toNNReal (2 * t))) from
        noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _]
      exact withDensity_absolutelyContinuous _ _
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac (h_ac θ) (h_ac (θ + h))]
    have hrn : ∀ t, (fun x ↦ ((P t).rnDeriv volume x).toReal) =ᵐ[volume] g t := fun t ↦ by
      filter_upwards [rnDeriv_noncentralChiSquaredMeasure 1 (toNNReal (2 * t))] with x hx
      rw [hx, noncentralChiSquaredPDF_eq_ofReal,
        ENNReal.toReal_ofReal (noncentralChiSquaredPDFReal_nonneg _ _ _)]
    have hcongr : (fun x ↦ h⁻¹ ^ 2 * (√(((P (θ + h)).rnDeriv volume x).toReal) -
          √(((P θ).rnDeriv volume x).toReal) - (h / 2) * (noncentralChiSqScore hθ) x *
          √(((P θ).rnDeriv volume x).toReal)) ^ 2) =ᵐ[volume]
        fun x ↦ if 0 < x then
          ((√(g (θ + h) x) - √(g θ x)) / h - (1 / 2) * u_fn x * √(g θ x)) ^ 2 else 0 := by
      filter_upwards [hrn θ, hrn (θ + h), noncentralChiSqScore_ae_vol hθ] with x hxθ hxh hxu
      rw [hxθ, hxh]; by_cases hx_pos : 0 < x
      · dsimp only [u_fn]; rw [ite_eq_left hx_pos, hxu hx_pos, ite_eq_left hx_pos, ← mul_pow]
        congr 1
        have h_cancel : h⁻¹ * (h / 2 * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) * √(g θ x)) =
            (1 / 2) * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) * √(g θ x) := by
          rw [← mul_assoc, ← mul_assoc, div_eq_mul_inv, ← mul_assoc h⁻¹, mul_comm h⁻¹ h,
            mul_inv_cancel₀ hh_ne, one_mul]; ring
        rw [mul_sub, mul_sub, ← div_eq_inv_mul, ← div_eq_inv_mul, ← sub_div, h_cancel]
      · dsimp only [g]; rw [ite_eq_right hx_pos,
          noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx_pos),
          noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx_pos)]; simp
    rw [← integral_const_mul, integral_congr_ae hcongr, ← integral_indicator measurableSet_Ioi]; rfl
  let F : ℝ → ℝ → ℝ := fun h x ↦
    ((√(g (θ + h) x) - √(g θ x)) / h - (1 / 2) * u_fn x * √(g θ x)) ^ 2
  let bound : ℝ → ℝ := fun x ↦ exp (5 * θ / 2) * (2 * π) ^ (-(1 / 2 : ℝ)) *
      (2 / θ * (x ^ (1 / 2 : ℝ) * exp (-(1 / 4 : ℝ) * x)) +
        2 * (x ^ (-(1 / 2 : ℝ)) * exp (-(1 / 4 : ℝ) * x)))
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    have hi1 : IntegrableOn (fun x : ℝ ↦ x ^ (1 / 2 : ℝ) * exp (-(1 / 4 : ℝ) * x)) (Ioi 0) := by
      simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := 1 / 2) (b := 1 / 4) (by norm_num) one_pos (by norm_num)
    have hi2 : IntegrableOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * exp (-(1 / 4 : ℝ) * x)) (Ioi 0) := by
      simpa only [rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := -(1 / 2)) (b := 1 / 4) (by norm_num) one_pos (by norm_num)
    exact ((hi1.const_mul (2 / θ)).add (hi2.const_mul 2)).const_mul _
  have hF_meas : ∀ᶠ h in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (F h) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun h ↦ ?_
    have hm1 := measurable_noncentralChiSquaredPDFReal 1 (toNNReal (2 * (θ + h)))
    have hm2 := measurable_noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ))
    have hm_u : Measurable u_fn := Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (((measurable_id.div_const (2 * θ)).sqrt.mul
        (measurable_tanh.comp (measurable_const.mul measurable_id).sqrt)).sub measurable_const)
      measurable_const
    exact ((((hm1.sqrt.sub hm2.sqrt).div_const h).sub
      ((measurable_const.mul hm_u).mul hm2.sqrt)).pow_const 2).aestronglyMeasurable
  have hF_bound : ∀ᶠ h in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖F h x‖ ≤ bound x := by
    have hball : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| ≤ θ / 2 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < θ / 2))]
        with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh; exact hh.le
    filter_upwards [hball, self_mem_nhdsWithin] with h hh_le hh_ne
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hx_pos : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    obtain ⟨c, ⟨hc1, hc2⟩, hc_eq⟩ := dqm_chiSq_mvt_slope hθ hh_le hh_ne hx_pos
    have ha := dqm_chiSq_slope_quad_bound hθ hc1 hc2 hx_pos
    have hb := dqm_chiSq_slope_quad_bound hθ (by linarith : θ / 2 ≤ θ) (by linarith : θ ≤ 3 * θ / 2)
      hx_pos
    have hu_eq : u_fn x = √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 := ite_eq_left hx_pos
    have hab : ((√(g (θ + h) x) - √(g θ x)) / h - (1 / 2) * u_fn x * √(g θ x)) ^ 2 ≤
        2 * ((1 / 2 : ℝ) * (√(x / (2 * c)) * tanh (√(2 * c * x)) - 1) * √(g c x)) ^ 2 +
          2 * ((1 / 2 : ℝ) * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) * √(g θ x)) ^ 2 := by
      dsimp only [g] at hc_eq ⊢; rw [hc_eq, hu_eq]
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * (√(x / (2 * c)) * tanh (√(2 * c * x)) - 1) * √(g c x) +
        (1 / 2 : ℝ) * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) * √(g θ x))]
    dsimp only [F, bound]; linarith
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)), Tendsto (fun h ↦ F h x) (𝓝[≠] 0) (𝓝 0) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hu_eq : u_fn x = √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1 := ite_eq_left hx_pos
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (√(g (θ + t) x) - √(g θ x))) (𝓝[≠] 0)
        (𝓝 ((1 / 2 : ℝ) * u_fn x * √(g θ x))) := by
      rw [hu_eq]; simpa only [smul_eq_mul] using
        (hasDerivAt_sqrt_noncentralChiSquaredPDFReal_one hθ hx_pos).tendsto_slope_zero
    have hsq : Tendsto
        (fun t ↦ (t⁻¹ * (√(g (θ + t) x) - √(g θ x)) - (1 / 2) * u_fn x * √(g θ x)) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self, zero_pow two_ne_zero] using
        (hslope.sub (tendsto_const_nhds (x := (1 / 2 : ℝ) * u_fn x * √(g θ x)))).pow 2
    refine hsq.congr' (Eventually.of_forall fun h ↦ ?_); dsimp only [F]; ring
  have hdct := tendsto_integral_filter_of_dominated_convergence bound hF_meas hF_bound hbound_int
    hF_lim
  simp only [integral_zero] at hdct; exact hdct.congr' (hrem_eq.mono fun h hh ↦ hh.symm)

/-- Agreement of `InformationTheory.fisherInfo` for the noncentral chi-squared family
$t \mapsto \chi^2_1(2t)$ at $\theta > 0$ with `noncentralChiSqFisherInfo θ`. -/
theorem fisherInfo_noncentralChiSquaredMeasure_one {θ : ℝ} (hθ : 0 < θ) :
    InformationTheory.fisherInfo (fun t ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * t))) θ =
      ENNReal.ofReal (noncentralChiSqFisherInfo θ) := by
  have hs := hasScoreAt_noncentralChiSquaredMeasure_one hθ
  have hreal : (InformationTheory.fisherInfo
      (fun t ↦ noncentralChiSquaredMeasure 1 (toNNReal (2 * t))) θ).toReal =
      noncentralChiSqFisherInfo θ := by
    rw [hs.toReal_fisherInfo_eq_integral_sq]
    have hdens :
        (∫ x, (noncentralChiSqScore hθ) x ^ 2 ∂(noncentralChiSquaredMeasure 1 (toNNReal (2 * θ)))) =
        ∫ x, (noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x).toReal •
          (noncentralChiSqScore hθ) x ^ 2 := by
      rw [← integral_withDensity_eq_integral_toReal_smul (measurable_noncentralChiSquaredPDF 1 _)
        (ae_of_all _ fun _ ↦ by
          rw [noncentralChiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
        ← noncentralChiSquaredMeasure_eq_withDensity zero_lt_one _]
    rw [hdens]
    have hcongr : (fun x ↦ (noncentralChiSquaredPDF 1 (toNNReal (2 * θ)) x).toReal •
          (noncentralChiSqScore hθ) x ^ 2) =ᵐ[volume]
        (Set.Ioi (0 : ℝ)).indicator (fun x ↦
          (deriv (fun t ↦ log (noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) θ) ^ 2 *
          noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x) := by
      filter_upwards [noncentralChiSqScore_ae_vol hθ] with x hx_imp
      rw [noncentralChiSquaredPDF_eq_ofReal,
        ENNReal.toReal_ofReal (noncentralChiSquaredPDFReal_nonneg _ _ _), smul_eq_mul]
      by_cases hx_pos : 0 < x
      · rw [Set.indicator_of_mem (mem_Ioi.mpr hx_pos), hx_imp hx_pos,
          (hasDerivAt_log_noncentralChiSquaredPDFReal_one hθ hx_pos).deriv, mul_comm]
      · rw [Set.indicator_of_notMem (by simp [hx_pos]),
          noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx_pos), zero_mul]
    rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioi,
      noncentralChiSqFisherInfo_def]
  rw [← hreal, ENNReal.ofReal_toReal hs.fisherInfo_ne_top]

private lemma integrableOn_id_mul_noncentralChiSquaredPDFReal {k : ℝ} (hk : 0 < k) (l : ℝ≥0) :
    IntegrableOn (fun x ↦ x * noncentralChiSquaredPDFReal k l x) (Set.Ioi 0) := by
  have hint := integrable_id_noncentralChiSquaredMeasure k l
  rw [noncentralChiSquaredMeasure_eq_withDensity hk, integrable_withDensity_iff_integrable_smul₀'
    (measurable_noncentralChiSquaredPDF k l).aemeasurable
    (ae_of_all _ fun _ ↦ by
      rw [noncentralChiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hint
  refine hint.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  simp_rw [noncentralChiSquaredPDF_eq_ofReal]
  rw [ENNReal.toReal_ofReal (noncentralChiSquaredPDFReal_nonneg _ _ _),
    smul_eq_mul, id_eq, mul_comm]

private lemma integral_id_mul_noncentralChiSquaredPDFReal {k : ℝ} (hk : 0 < k) (l : ℝ≥0) :
    ∫ x in Set.Ioi (0 : ℝ), x * noncentralChiSquaredPDFReal k l x = k + l := by
  have hmean := integral_id_noncentralChiSquaredMeasure hk.le l
  rw [noncentralChiSquaredMeasure_eq_withDensity hk, integral_withDensity_eq_integral_toReal_smul
    (measurable_noncentralChiSquaredPDF k l)
    (ae_of_all _ fun _ ↦ by
      rw [noncentralChiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hmean
  rw [← hmean, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp_rw [noncentralChiSquaredPDF_eq_ofReal]
  rw [ENNReal.toReal_ofReal (noncentralChiSquaredPDFReal_nonneg _ _ _), smul_eq_mul]
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (mem_Ioi.mpr hx), mul_comm]
  · rw [Set.indicator_of_notMem (by simp [hx]),
      noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx), zero_mul]

private lemma integral_noncentralChiSquaredPDFReal_Ioi {k : ℝ} (hk : 0 < k) (l : ℝ≥0) :
    ∫ x in Set.Ioi (0 : ℝ), noncentralChiSquaredPDFReal k l x = 1 := by
  rw [← integral_noncentralChiSquaredPDFReal_eq_one hk l, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < x
  · rw [Set.indicator_of_mem (mem_Ioi.mpr hx)]
  · rw [Set.indicator_of_notMem (by simp [hx]),
      noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx)]

private lemma score_mul_g1_eq_g3 {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    √(x / (2 * θ)) * tanh (√(2 * θ * x)) * noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x =
      noncentralChiSquaredPDFReal 3 (toNNReal (2 * θ)) x := by
  rw [toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ),
    noncentralChiSquaredPDFReal_one_eq_cosh hθ hx, noncentralChiSquaredPDFReal_three_eq_sinh hθ hx,
    tanh_eq_sinh_div_cosh]
  have hcosh_ne : cosh (√(2 * θ * x)) ≠ 0 := (cosh_pos _).ne'
  calc √(x / (2 * θ)) * (sinh (√(2 * θ * x)) / cosh (√(2 * θ * x))) *
        ((2 * π * x) ^ (-(1 / 2 : ℝ)) * exp (-θ - x / 2) * cosh (√(2 * θ * x)))
      = (√(x / (2 * θ)) * (2 * π * x) ^ (-(1 / 2 : ℝ))) *
          exp (-θ - x / 2) * sinh (√(2 * θ * x)) := by field_simp [hcosh_ne]
    _ = _ := by rw [sqrt_div_mul_rpow_eq hθ hx]

/-- Integral representation of the noncentral chi-squared Fisher information: for $\theta > 0$,
$i_{\mathfrak{F}}(\theta) = \frac{1}{2\theta} \int_0^\infty x \tanh^2(\sqrt{2\theta x})
g_{1,\theta}(x)\,\mathrm{d}x - 1$. -/
theorem noncentralChiSqFisherInfo_eq_integral {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqFisherInfo θ = (1 / (2 * θ)) *
      (∫ x in Set.Ioi (0 : ℝ), x * (tanh (√(2 * θ * x))) ^ 2 *
        noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ)) x) - 1 := by
  let g₁ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ))
  let g₃ := noncentralChiSquaredPDFReal 3 (toNNReal (2 * θ))
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    (integrable_noncentralChiSquaredPDFReal 1 _).integrableOn
  have hg₃_int : IntegrableOn g₃ (Ioi 0) :=
    (integrable_noncentralChiSquaredPDFReal 3 _).integrableOn
  have hxg₁_int : IntegrableOn (fun x ↦ x * g₁ x) (Ioi 0) :=
    integrableOn_id_mul_noncentralChiSquaredPDFReal one_pos _
  have hm_tanh : Measurable fun x ↦ x * (tanh (√(2 * θ * x))) ^ 2 * g₁ x :=
    (measurable_id.mul ((measurable_tanh.comp (measurable_const.mul measurable_id).sqrt).pow_const
      2)).mul (measurable_noncentralChiSquaredPDFReal 1 _)
  have h_tanh_int : IntegrableOn (fun x ↦ x * (tanh (√(2 * θ * x))) ^ 2 * g₁ x) (Ioi 0) := by
    refine hxg₁_int.mono' hm_tanh.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hg₁_nn : 0 ≤ g₁ x := noncentralChiSquaredPDFReal_nonneg _ _ _
    rw [Real.norm_of_nonneg (by positivity)]
    calc x * tanh (√(2 * θ * x)) ^ 2 * g₁ x ≤ x * 1 * g₁ x := by
          gcongr; exact (tanh_sq_lt_one _).le
      _ = x * g₁ x := by ring
  have hcongr1 :
      (fun x ↦ (deriv (fun t ↦ log (noncentralChiSquaredPDFReal 1 (toNNReal (2 * t)) x)) θ) ^ 2 *
        g₁ x) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ (1 / (2 * θ)) * (x * (tanh (√(2 * θ * x))) ^ 2 * g₁ x) - 2 * g₃ x + g₁ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    rw [(hasDerivAt_log_noncentralChiSquaredPDFReal_one hθ hx_pos).deriv]
    have hsq_r : (√(x / (2 * θ))) ^ 2 = x / (2 * θ) := sq_sqrt (by positivity)
    calc (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) ^ 2 * g₁ x
        = (√(x / (2 * θ))) ^ 2 * tanh (√(2 * θ * x)) ^ 2 * g₁ x -
            2 * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) * g₁ x) + g₁ x := by ring
      _ = (1 / (2 * θ)) * (x * tanh (√(2 * θ * x)) ^ 2 * g₁ x) - 2 * g₃ x + g₁ x := by
          rw [hsq_r, score_mul_g1_eq_g3 hθ hx_pos]; ring
  let f₁ : ℝ → ℝ := fun x ↦ (1 / (2 * θ)) * (x * (tanh (√(2 * θ * x))) ^ 2 * g₁ x)
  let f₂ : ℝ → ℝ := fun x ↦ 2 * g₃ x
  have hf_eq : ∫ x in Ioi (0 : ℝ), (f₁ x - f₂ x + g₁ x) =
      (∫ x in Ioi (0 : ℝ), f₁ x) - (∫ x in Ioi (0 : ℝ), f₂ x) + ∫ x in Ioi (0 : ℝ), g₁ x := by
    have hsub_int : IntegrableOn (fun x ↦ f₁ x - f₂ x) (Ioi 0) :=
      (h_tanh_int.const_mul (1 / (2 * θ))).sub (hg₃_int.const_mul 2)
    change ∫ x in Ioi (0 : ℝ), ((fun x ↦ f₁ x - f₂ x) x + g₁ x) = _
    rw [integral_add hsub_int hg₁_int, integral_sub (h_tanh_int.const_mul _) (hg₃_int.const_mul _)]
  rw [noncentralChiSqFisherInfo_def, integral_congr_ae hcongr1]
  change ∫ x in Ioi (0 : ℝ), (f₁ x - f₂ x + g₁ x) = _; rw [hf_eq]; dsimp only [f₁, f₂]
  rw [integral_const_mul, integral_const_mul,
    integral_noncentralChiSquaredPDFReal_Ioi (by norm_num : (0 : ℝ) < 3) _,
    integral_noncentralChiSquaredPDFReal_Ioi (by norm_num : (0 : ℝ) < 1) _]; ring

/-- Normalized Fisher information ratio $r(\theta) := \theta \, i_{\mathfrak{F}}(\theta)$. -/
@[expose] def noncentralChiSqFisherRatio (θ : ℝ) : ℝ := θ * noncentralChiSqFisherInfo θ

/-- Definitional unfolding of `noncentralChiSqFisherRatio`. -/
lemma noncentralChiSqFisherRatio_def (θ : ℝ) :
    noncentralChiSqFisherRatio θ = θ * noncentralChiSqFisherInfo θ := rfl

private def sDefect (θ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))

private lemma chiSquaredPDFReal_three_eq {x : ℝ} (hx : 0 < x) :
    chiSquaredPDFReal 3 x = (2 * π) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) * exp (-x / 2) := by
  rw [chiSquaredPDFReal_of_nonneg hx.le]
  have hg32 : Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √π := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by ring,
      Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Gamma_one_half_eq]
  have hden : (2 : ℝ) ^ ((3 : ℝ) / 2) * ((1 / 2 : ℝ) * √π) = (2 * π) ^ (1 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, mul_rpow two_pos.le pi_pos.le,
      show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by ring, rpow_add two_pos, rpow_one]; ring
  rw [hg32, show (3 : ℝ) / 2 - 1 = 1 / 2 by ring, hden, div_eq_mul_inv,
    ← rpow_neg (by positivity)]; ring

private lemma sDefect_integrand_eq {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    x * (1 - tanh (√(2 * θ * x)) ^ 2) *
      noncentralChiSquaredPDFReal 1 (NNReal.mk (2 * θ) (by positivity)) x =
    exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x)) := by
  have hcosh_pos : 0 < cosh (√(2 * θ * x)) := cosh_pos _
  have h1mt : 1 - tanh (√(2 * θ * x)) ^ 2 = (cosh (√(2 * θ * x)) ^ 2)⁻¹ := by
    rw [tanh_eq_sinh_div_cosh, div_pow, one_sub_div (pow_ne_zero 2 hcosh_pos.ne'),
      cosh_sq_sub_sinh_sq, one_div]
  have hxp : x * (2 * π * x) ^ (-(1 / 2 : ℝ)) = (2 * π) ^ (-(1 / 2 : ℝ)) * x ^ (1 / 2 : ℝ) := by
    rw [mul_rpow (by positivity) hx.le]
    have hx12 : x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← rpow_one x]; rw [← rpow_add hx]; norm_num
    rw [← mul_assoc, mul_comm x _, mul_assoc, hx12, mul_comm]
  rw [h1mt, noncentralChiSquaredPDFReal_one_eq_cosh hθ hx, chiSquaredPDFReal_three_eq hx,
    show -θ - x / 2 = -θ + -(x / 2) by ring, exp_add, neg_div]
  calc x * (cosh (√(2 * θ * x)) ^ 2)⁻¹ *
        ((2 * π * x) ^ (-(1 / 2 : ℝ)) * (exp (-θ) * exp (-(x / 2))) * cosh (√(2 * θ * x)))
      = exp (-θ) * ((x * (2 * π * x) ^ (-(1 / 2 : ℝ))) * exp (-(x / 2))) /
          cosh (√(2 * θ * x)) := by field_simp [hcosh_pos.ne']
    _ = _ := by rw [hxp]

private lemma noncentralChiSqFisherRatio_eq_half_one_sub_sDefect {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqFisherRatio θ = (1 / 2 : ℝ) * (1 - sDefect θ) := by
  rw [noncentralChiSqFisherRatio_def, noncentralChiSqFisherInfo_eq_integral hθ]
  let g₁ := noncentralChiSquaredPDFReal 1 (toNNReal (2 * θ))
  have hxg₁_int : IntegrableOn (fun x ↦ x * g₁ x) (Ioi 0) :=
    integrableOn_id_mul_noncentralChiSquaredPDFReal one_pos _
  have hxg₁_val : ∫ x in Ioi (0 : ℝ), x * g₁ x = 1 + 2 * θ := by
    have h := integral_id_mul_noncentralChiSquaredPDFReal one_pos (toNNReal (2 * θ))
    rwa [coe_toNNReal _ (by positivity)] at h
  have hm_s : Measurable fun x ↦ x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x :=
    (measurable_id.mul (measurable_const.sub
      ((measurable_tanh.comp (measurable_const.mul measurable_id).sqrt).pow_const 2))).mul
      (measurable_noncentralChiSquaredPDFReal 1 _)
  have hs_int : IntegrableOn (fun x ↦ x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x) (Ioi 0) := by
    refine hxg₁_int.mono' hm_s.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hg₁_nn : 0 ≤ g₁ x := noncentralChiSquaredPDFReal_nonneg _ _ _
    have h1mt_nn : 0 ≤ 1 - tanh (√(2 * θ * x)) ^ 2 := sub_nonneg.mpr (tanh_sq_lt_one _).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hx_pos.le h1mt_nn) hg₁_nn)]
    calc x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x ≤ x * 1 * g₁ x := by
          gcongr; linarith [sq_nonneg (tanh (√(2 * θ * x)))]
      _ = x * g₁ x := by ring
  have hs_eq : sDefect θ = ∫ x in Ioi (0 : ℝ), x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [g₁]; rw [toNNReal_of_nonneg (by positivity : 0 ≤ 2 * θ)]
    exact (sDefect_integrand_eq hθ (mem_Ioi.mp hx)).symm
  have hsplit : ∫ x in Ioi (0 : ℝ), x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x =
      (∫ x in Ioi (0 : ℝ), x * g₁ x) - ∫ x in Ioi (0 : ℝ), x * tanh (√(2 * θ * x)) ^ 2 * g₁ x := by
    have ht_int : IntegrableOn (fun x ↦ x * tanh (√(2 * θ * x)) ^ 2 * g₁ x) (Ioi 0) := by
      have heq : (fun x ↦ x * tanh (√(2 * θ * x)) ^ 2 * g₁ x) =
          fun x ↦ x * g₁ x - x * (1 - tanh (√(2 * θ * x)) ^ 2) * g₁ x := by ext x; ring
      rw [heq]; exact hxg₁_int.sub hs_int
    rw [← integral_sub hxg₁_int ht_int]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  have hfinal : (1 / 2 : ℝ) *
      (1 - (1 + 2 * θ - ∫ x in Ioi (0 : ℝ), x * tanh (√(2 * θ * x)) ^ 2 * g₁ x)) =
      θ * ((1 / (2 * θ)) * (∫ x in Ioi (0 : ℝ), x * tanh (√(2 * θ * x)) ^ 2 * g₁ x) - 1) := by
    field_simp [hθ.ne']; ring
  rw [hs_eq, hsplit, hxg₁_val]; exact hfinal.symm

private lemma chiSquaredPDFReal_three_integrableOn :
    IntegrableOn (chiSquaredPDFReal 3) (Ioi 0) := by
  refine ((integrable_noncentralChiSquaredPDFReal 3 0).congr (ae_of_all _ fun x ↦ ?_)).integrableOn
  rw [noncentralChiSquaredPDFReal_zero_noncentrality]; split_ifs with hx
  · rfl
  · rcases lt_or_eq_of_le (not_lt.mp (not_and.mp hx (by norm_num))) with hx' | rfl
    · rw [chiSquaredPDFReal_of_neg hx']
    · rw [chiSquaredPDFReal_of_nonneg le_rfl]; norm_num

private lemma integral_chiSquaredPDFReal_three_Ioi :
    ∫ x in Set.Ioi (0 : ℝ), chiSquaredPDFReal 3 x = 1 := by
  have h1 := integral_noncentralChiSquaredPDFReal_eq_one (by norm_num : (0 : ℝ) < 3) 0
  rw [← h1, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [noncentralChiSquaredPDFReal_zero_noncentrality]; by_cases hx : 0 < x <;> simp [hx]

private lemma integrableOn_sDefect (θ : ℝ) :
    IntegrableOn (fun x ↦ exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))) (Ioi 0) := by
  refine (chiSquaredPDFReal_three_integrableOn.const_mul (exp (-θ))).mono'
    (by fun_prop : Measurable fun x ↦
      exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  have hf_nn : 0 ≤ chiSquaredPDFReal 3 x := chiSquaredPDFReal_nonneg (by norm_num) x
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le hf_nn) (cosh_pos _).le)]
  exact div_le_self (mul_nonneg (exp_pos _).le hf_nn) (one_le_cosh _)

private lemma sDefect_pos {θ : ℝ} : 0 < sDefect θ := by
  rw [sDefect, setIntegral_pos_iff_support_of_nonneg_ae ?_ (integrableOn_sDefect θ)]
  · have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun x ↦
        exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))) := fun x hx ↦ by
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hf_pos : 0 < chiSquaredPDFReal 3 x := by
        rw [chiSquaredPDFReal_three_eq hx_pos]; positivity
      exact (div_pos (mul_pos (exp_pos _) hf_pos) (cosh_pos _)).ne'
    rw [Set.inter_eq_right.mpr hsup]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    exact div_nonneg (mul_nonneg (exp_pos _).le (chiSquaredPDFReal_nonneg (by norm_num) x))
      (cosh_pos _).le

/-- Lower limit of the normalized noncentral chi-squared Fisher information ratio:
$\lim_{\theta \to 0^+} \theta i_{\mathfrak{F}}(\theta) = 0$. -/
theorem tendsto_noncentralChiSqFisherRatio_zero :
    Tendsto noncentralChiSqFisherRatio (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℝ → ℝ := fun θ x ↦ exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))
  have hF_meas : ∀ᶠ θ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F θ) (volume.restrict (Ioi 0)) :=
    Eventually.of_forall fun θ ↦ (by fun_prop : Measurable (F θ)).aestronglyMeasurable
  have hF_bound : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x ∂(volume.restrict (Ioi 0)), ‖F θ x‖ ≤ chiSquaredPDFReal 3 x := by
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθ_pos : 0 < θ := mem_Ioi.mp hθ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hf_nn : 0 ≤ chiSquaredPDFReal 3 x := chiSquaredPDFReal_nonneg (by norm_num) x
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (exp_pos _).le hf_nn) (cosh_pos _).le)]
    calc F θ x ≤ exp (-θ) * chiSquaredPDFReal 3 x :=
          div_le_self (mul_nonneg (exp_pos _).le hf_nn) (one_le_cosh _)
      _ ≤ 1 * chiSquaredPDFReal 3 x := by gcongr; exact exp_le_one_iff.mpr (by linarith)
      _ = chiSquaredPDFReal 3 x := one_mul _
  have hF_lim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun θ ↦ F θ x) (𝓝[>] 0) (𝓝 (chiSquaredPDFReal 3 x)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hcont : Continuous (fun θ : ℝ ↦ exp (-θ) * chiSquaredPDFReal 3 x / cosh (√(2 * θ * x))) :=
      by fun_prop (disch := exact fun _ ↦ (cosh_pos _).ne')
    have h0 : F 0 x = chiSquaredPDFReal 3 x := by simp [F]
    exact h0 ▸ hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hs_lim : Tendsto sDefect (𝓝[>] 0) (𝓝 1) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence (chiSquaredPDFReal 3) hF_meas
      hF_bound chiSquaredPDFReal_three_integrableOn hF_lim
    rwa [integral_chiSquaredPDFReal_three_Ioi] at hdct
  have hr_lim : Tendsto (fun θ ↦ (1 / 2 : ℝ) * (1 - sDefect θ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).const_mul (1 / 2 : ℝ)
  refine hr_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (noncentralChiSqFisherRatio_eq_half_one_sub_sDefect (mem_Ioi.mp hθ)).symm

/-- Upper limit of the normalized noncentral chi-squared Fisher information ratio:
$\lim_{\theta \to \infty} \theta i_{\mathfrak{F}}(\theta) = 1 / 2$. -/
theorem tendsto_noncentralChiSqFisherRatio_atTop :
    Tendsto noncentralChiSqFisherRatio atTop (𝓝 (1 / 2)) := by
  have hs_le : ∀ᶠ θ in atTop, 0 ≤ sDefect θ ∧ sDefect θ ≤ exp (-θ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ _
    refine ⟨sDefect_pos.le, ?_⟩
    calc sDefect θ
        ≤ ∫ x in Ioi (0 : ℝ), exp (-θ) * chiSquaredPDFReal 3 x := by
          refine setIntegral_mono_on (integrableOn_sDefect θ)
            (chiSquaredPDFReal_three_integrableOn.const_mul _) measurableSet_Ioi fun x _ ↦ ?_
          exact div_le_self (mul_nonneg (exp_pos _).le (chiSquaredPDFReal_nonneg (by norm_num) x))
            (one_le_cosh _)
      _ = exp (-θ) := by rw [integral_const_mul, integral_chiSquaredPDFReal_three_Ioi, mul_one]
  have hs_lim : Tendsto sDefect atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      (hs_le.mono fun _ h ↦ h.1) (hs_le.mono fun _ h ↦ h.2)
  have hr_lim : Tendsto (fun θ ↦ (1 / 2 : ℝ) * (1 - sDefect θ)) atTop (𝓝 (1 / 2)) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hs_lim).const_mul (1 / 2 : ℝ)
  refine hr_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  exact (noncentralChiSqFisherRatio_eq_half_one_sub_sDefect hθ).symm

/-- Strict monotonicity of the normalized Fisher information ratio:
$\theta \mapsto \theta i_{\mathfrak{F}}(\theta)$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_noncentralChiSqFisherRatio :
    StrictMonoOn noncentralChiSqFisherRatio (Set.Ioi 0) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hθ₁_pos : 0 < θ₁ := mem_Ioi.mp hθ₁
  have hθ₂_pos : 0 < θ₂ := mem_Ioi.mp hθ₂
  rw [noncentralChiSqFisherRatio_eq_half_one_sub_sDefect hθ₁_pos,
    noncentralChiSqFisherRatio_eq_half_one_sub_sDefect hθ₂_pos]
  suffices h : sDefect θ₂ < sDefect θ₁ by linarith
  let f₁ : ℝ → ℝ := fun x ↦ exp (-θ₁) * chiSquaredPDFReal 3 x / cosh (√(2 * θ₁ * x))
  let f₂ : ℝ → ℝ := fun x ↦ exp (-θ₂) * chiSquaredPDFReal 3 x / cosh (√(2 * θ₂ * x))
  have hdiff_pos : 0 < ∫ x in Ioi (0 : ℝ), (f₁ x - f₂ x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (f := fun x ↦ f₁ x - f₂ x) ?_
      ((integrableOn_sDefect θ₁).sub (integrableOn_sDefect θ₂))]
    · have hsup : Ioi (0 : ℝ) ⊆ Function.support (fun x ↦ f₁ x - f₂ x) := fun x hx ↦ by
        have hx_pos : 0 < x := mem_Ioi.mp hx
        have hg_pos : 0 < chiSquaredPDFReal 3 x := by
          rw [chiSquaredPDFReal_three_eq hx_pos]; positivity
        have hcosh_lt : cosh (√(2 * θ₁ * x)) < cosh (√(2 * θ₂ * x)) :=
          cosh_strictMonoOn (sqrt_nonneg _) (sqrt_nonneg _)
            (sqrt_lt_sqrt (by positivity) (by nlinarith))
        have hlt1 : f₂ x < exp (-θ₁) * chiSquaredPDFReal 3 x / cosh (√(2 * θ₂ * x)) := by
          dsimp only [f₂]; exact div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) hg_pos) (cosh_pos _)
        have hlt2 : exp (-θ₁) * chiSquaredPDFReal 3 x / cosh (√(2 * θ₂ * x)) < f₁ x :=
          div_lt_div_of_pos_left (mul_pos (exp_pos _) hg_pos) (cosh_pos _) hcosh_lt
        exact (sub_pos.mpr (hlt1.trans hlt2)).ne'
      rw [Set.inter_eq_right.mpr hsup]; simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := mem_Ioi.mp hx
      have hf_nn : 0 ≤ chiSquaredPDFReal 3 x := chiSquaredPDFReal_nonneg (by norm_num) x
      have hcosh_le : cosh (√(2 * θ₁ * x)) ≤ cosh (√(2 * θ₂ * x)) :=
        cosh_strictMonoOn.monotoneOn (sqrt_nonneg _) (sqrt_nonneg _)
          (sqrt_le_sqrt (by nlinarith))
      exact sub_nonneg.mpr ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hf_nn)
        (cosh_pos _).le).trans (div_le_div_of_nonneg_left
        (mul_nonneg (exp_pos _).le hf_nn) (cosh_pos _) hcosh_le))
  rw [integral_sub (integrableOn_sDefect θ₁) (integrableOn_sDefect θ₂)] at hdiff_pos
  exact sub_pos.mp hdiff_pos

/-- Strict Fisher information comparison: for all $\theta > 0$,
$i_{\mathfrak{F}}(\theta) < \frac{1}{2} i_{\mathfrak{E}}(\theta)$. -/
theorem noncentralChiSqFisherInfo_lt_half_poisson {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqFisherInfo θ < (1 / 2) * poissonFisherInfo θ := by
  have hr : θ * noncentralChiSqFisherInfo θ < 1 / 2 := by
    rw [← noncentralChiSqFisherRatio_def, noncentralChiSqFisherRatio_eq_half_one_sub_sDefect hθ]
    linarith [sDefect_pos (θ := θ)]
  rw [poissonFisherInfo_eq hθ, mul_one_div]
  exact (lt_div_iff₀' hθ).mpr hr

/-- Fisher information comparison: for all $\theta > 0$,
$i_{\mathfrak{F}}(\theta) \le \frac{1}{2} i_{\mathfrak{E}}(\theta)$. -/
theorem noncentralChiSqFisherInfo_le_half_poisson {θ : ℝ} (hθ : 0 < θ) :
    noncentralChiSqFisherInfo θ ≤ (1 / 2) * poissonFisherInfo θ :=
  (noncentralChiSqFisherInfo_lt_half_poisson hθ).le

/-! ### MSE comparison and strict Cramér–Rao bounds -/

/-- Unbiasedness of the moment estimator $\hat{\theta}(X) = (X - 1)/2$ under
$\chi^2_1(2\theta)$ for $\theta > 0$. -/
theorem momentEstimator_chiSq_unbiased {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, (x - 1) / 2 ∂(noncentralChiSquaredMeasure 1
      (NNReal.mk (2 * θ) (mul_nonneg zero_le_two hθ.le))) = θ := by
  let l : ℝ≥0 := NNReal.mk (2 * θ) (mul_nonneg zero_le_two hθ.le)
  let μ := noncentralChiSquaredMeasure 1 l
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l
  have hint : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x) μ :=
    (integrable_id_noncentralChiSquaredMeasure 1 l).const_mul (1 / 2 : ℝ)
  have hfun : (fun x : ℝ ↦ (x - 1) / 2) = fun x : ℝ ↦ (1 / 2 : ℝ) * x - (1 / 2 : ℝ) := by
    ext x; ring
  rw [hfun, integral_sub hint (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_id_noncentralChiSquaredMeasure zero_le_one l]
  have hcoe : (l : ℝ) = 2 * θ := rfl
  rw [hcoe]; ring

/-- Variance (MSE) of the moment estimator $\hat{\theta}(X) = (X - 1)/2$ under
$\chi^2_1(2\theta)$ for $\theta > 0$:
$\mathrm{Var}_\theta(\hat{\theta}) = \frac{1}{2} + 2\theta$. -/
theorem variance_momentEstimator_chiSq {θ : ℝ} (hθ : 0 < θ) :
    variance (fun x ↦ (x - 1) / 2)
      (noncentralChiSquaredMeasure 1 (NNReal.mk (2 * θ) (mul_nonneg zero_le_two hθ.le))) =
        1 / 2 + 2 * θ := by
  let l : ℝ≥0 := NNReal.mk (2 * θ) (mul_nonneg zero_le_two hθ.le)
  let μ := noncentralChiSquaredMeasure 1 l
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l
  have hfun : (fun x ↦ (x - 1) / 2) = fun x ↦ (1 / 2 : ℝ) * id x + (-1 / 2 : ℝ) := by
    ext x; simp [id_eq]; ring
  rw [hfun, variance_add_const (by fun_prop), variance_const_mul,
    variance_id_noncentralChiSquaredMeasure zero_le_one l]
  have hcoe : (l : ℝ) = 2 * θ := rfl
  rw [hcoe]; ring

/-- Rao–Blackwell MSE reduction in the chi-squared case: the conditioned sufficient-statistic
estimator $\tilde{\theta} = T \sim \mathrm{Po}(\theta)$ has variance $\theta$, strictly smaller
than the moment estimator variance $\frac{1}{2} + 2\theta$. -/
theorem variance_poisson_lt_momentEstimator_chiSq {θ : ℝ} (hθ : 0 < θ) :
    variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure (NNReal.mk θ hθ.le)) = θ ∧
      variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure (NNReal.mk θ hθ.le)) <
        variance (fun x ↦ (x - 1) / 2)
          (noncentralChiSquaredMeasure 1 (NNReal.mk (2 * θ) (by positivity))) := by
  let r : ℝ≥0 := NNReal.mk θ hθ.le
  have hv : variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) = θ := by
    have h := variance_natCast_poissonMeasure r
    have hcoe : (r : ℝ) = θ := rfl
    rwa [hcoe] at h
  refine ⟨hv, ?_⟩
  rw [hv, variance_momentEstimator_chiSq hθ]; linarith

/-- Strict Cramér–Rao bounds on the normalized Fisher information:
$\frac{1}{2 + 1 / (2\theta)} < \theta \, i_{\mathfrak{F}}(\theta) < \frac{1}{2}$
for $\theta > 0$. -/
theorem noncentralChiSqFisherRatio_bounds {θ : ℝ} (hθ : 0 < θ) :
    1 / (2 + 1 / (2 * θ)) < θ * noncentralChiSqFisherInfo θ ∧
      θ * noncentralChiSqFisherInfo θ < 1 / 2 := by
  have hupper : θ * noncentralChiSqFisherInfo θ < 1 / 2 := by
    have hlt := noncentralChiSqFisherInfo_lt_half_poisson hθ
    rw [poissonFisherInfo_eq hθ, mul_one_div] at hlt; exact (lt_div_iff₀' hθ).mp hlt
  refine ⟨?_, hupper⟩
  let l : ℝ≥0 := NNReal.mk (2 * θ) (by positivity)
  let μ := noncentralChiSquaredMeasure 1 l
  let g₁ := noncentralChiSquaredPDFReal 1 l
  let g₃ := noncentralChiSquaredPDFReal 3 l
  let f : ℝ → ℝ := fun x ↦ (x - 1) / 2 - θ
  let u : ℝ → ℝ := fun x ↦ √(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1
  have hl_eq : l = toNNReal (2 * θ) := (toNNReal_of_nonneg (by positivity)).symm
  have hl_coe : (l : ℝ) = 2 * θ := rfl
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_noncentralChiSquaredMeasure zero_le_one l
  have hg₁_nn : ∀ x, 0 ≤ g₁ x := noncentralChiSquaredPDFReal_nonneg _ _
  have hg₁_int : IntegrableOn g₁ (Ioi 0) :=
    (integrable_noncentralChiSquaredPDFReal 1 l).integrableOn
  have hg₃_int : IntegrableOn g₃ (Ioi 0) :=
    (integrable_noncentralChiSquaredPDFReal 3 l).integrableOn
  have hxg₁_int : IntegrableOn (fun x ↦ x * g₁ x) (Ioi 0) :=
    integrableOn_id_mul_noncentralChiSquaredPDFReal one_pos l
  have hxg₃_int : IntegrableOn (fun x ↦ x * g₃ x) (Ioi 0) :=
    integrableOn_id_mul_noncentralChiSquaredPDFReal (by norm_num) l
  have h_u_meas : Measurable u := ((measurable_id.div_const (2 * θ)).sqrt.mul
    (measurable_tanh.comp (measurable_const.mul measurable_id).sqrt)).sub measurable_const
  have h_u2_int : IntegrableOn (fun x ↦ u x ^ 2 * g₁ x) (Ioi 0) := by
    refine ((hxg₁_int.const_mul (2 * θ⁻¹)).add (hg₁_int.const_mul 2)).mono'
      ((h_u_meas.pow_const 2).mul (measurable_noncentralChiSquaredPDFReal 1 l)).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg₁_nn x))]
    have hu2 : u x ^ 2 ≤ 2 * θ⁻¹ * x + 2 := by
      have hs := score_sq_le hθ (by linarith : θ / 2 ≤ θ) (mem_Ioi.mp hx)
      have hcalc : 2 * (x / θ) + 2 = 2 * θ⁻¹ * x + 2 := by field_simp [hθ.ne']
      dsimp only [u]; linarith
    dsimp only [Pi.add_apply]; nlinarith [hg₁_nn x]
  have hfi_eq : noncentralChiSqFisherInfo θ = ∫ x in Ioi (0 : ℝ), u x ^ 2 * g₁ x := by
    rw [noncentralChiSqFisherInfo_def]; refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    dsimp only [u, g₁]
    rw [(hasDerivAt_log_noncentralChiSquaredPDFReal_one hθ (mem_Ioi.mp hx)).deriv, ← hl_eq]
  have hf2_int : IntegrableOn (fun x ↦ f x ^ 2 * g₁ x) (Ioi 0) := by
    have hf_lp : MemLp f 2 μ := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).2 ?_
      have hf2 : (fun x : ℝ ↦ f x ^ 2) = fun x : ℝ ↦
          (1 / 4 : ℝ) * x ^ 2 - (1 / 2 + θ) * id x + (1 / 2 + θ) ^ 2 := by ext x; dsimp [f]; ring
      rw [hf2]; exact (((integrable_pow_noncentralChiSquaredMeasure 1 l 2).const_mul _).sub
        ((integrable_id_noncentralChiSquaredMeasure 1 l).const_mul _)).add (integrable_const _)
    have hf2_μ := hf_lp.integrable_sq; dsimp only [μ] at hf2_μ
    rw [noncentralChiSquaredMeasure_eq_withDensity zero_lt_one,
      integrable_withDensity_iff_integrable_smul₀'
        (measurable_noncentralChiSquaredPDF 1 l).aemeasurable
        (ae_of_all _ fun _ ↦ by
          rw [noncentralChiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top)] at hf2_μ
    refine hf2_μ.integrableOn.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [g₁]
    rw [noncentralChiSquaredPDF_eq_ofReal, ENNReal.toReal_ofReal (hg₁_nn x), smul_eq_mul, mul_comm]
  have hf2_val : ∫ x in Ioi (0 : ℝ), f x ^ 2 * g₁ x = 1 / 2 + 2 * θ := by
    have hvar := variance_momentEstimator_chiSq hθ
    rw [variance_eq_integral (by fun_prop : AEMeasurable (fun x : ℝ ↦ (x - 1) / 2) μ),
      momentEstimator_chiSq_unbiased hθ] at hvar
    have hdens : ∫ x, f x ^ 2 ∂μ = ∫ x, (noncentralChiSquaredPDF 1 l x).toReal • f x ^ 2 := by
      rw [← integral_withDensity_eq_integral_toReal_smul (measurable_noncentralChiSquaredPDF 1 l)
        (ae_of_all _ fun _ ↦ by
          rw [noncentralChiSquaredPDF_eq_ofReal]; exact ENNReal.ofReal_lt_top),
        ← noncentralChiSquaredMeasure_eq_withDensity zero_lt_one]
    rw [← hvar, hdens, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [g₁]
    rw [noncentralChiSquaredPDF_eq_ofReal, ENNReal.toReal_ofReal (hg₁_nn x), smul_eq_mul]
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (mem_Ioi.mpr hx), mul_comm]
    · rw [Set.indicator_of_notMem (by simp [hx])]
      dsimp only [g₁]; rw [noncentralChiSquaredPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
  let a_fn : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x * g₃ x) - (1 / 2 + θ) * g₃ x
  let b_fn : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (x * g₁ x) - (1 / 2 + θ) * g₁ x
  have ha_int : IntegrableOn a_fn (Ioi 0) := (hxg₃_int.const_mul _).sub (hg₃_int.const_mul _)
  have hb_int : IntegrableOn b_fn (Ioi 0) := (hxg₁_int.const_mul _).sub (hg₁_int.const_mul _)
  have hfu_eq : ∀ x ∈ Ioi (0 : ℝ), f x * u x * g₁ x = a_fn x - b_fn x := fun x hx ↦ by
    have hscore := score_mul_g1_eq_g3 hθ (mem_Ioi.mp hx)
    dsimp only [f, u, g₁, g₃, a_fn, b_fn] at hscore ⊢; rw [← hl_eq] at hscore
    calc ((x - 1) / 2 - θ) * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1) * g₁ x
        = ((x - 1) / 2 - θ) * (√(x / (2 * θ)) * tanh (√(2 * θ * x)) * g₁ x) -
            ((x - 1) / 2 - θ) * g₁ x := by ring
      _ = ((x - 1) / 2 - θ) * g₃ x - ((x - 1) / 2 - θ) * g₁ x := by rw [hscore]
      _ = _ := by ring
  have hfu_int : IntegrableOn (fun x ↦ f x * u x * g₁ x) (Ioi 0) :=
    IntegrableOn.congr_fun (ha_int.sub hb_int) (fun x hx ↦ (hfu_eq x hx).symm) measurableSet_Ioi
  have hfu_val : ∫ x in Ioi (0 : ℝ), f x * u x * g₁ x = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi hfu_eq, integral_sub ha_int hb_int]
    dsimp only [a_fn, b_fn]
    rw [integral_sub (hxg₃_int.const_mul _) (hg₃_int.const_mul _),
      integral_sub (hxg₁_int.const_mul _) (hg₁_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_id_mul_noncentralChiSquaredPDFReal (by norm_num : (0 : ℝ) < 3) l,
      integral_id_mul_noncentralChiSquaredPDFReal one_pos l,
      integral_noncentralChiSquaredPDFReal_Ioi (by norm_num : (0 : ℝ) < 3) l,
      integral_noncentralChiSquaredPDFReal_Ioi one_pos l, hl_coe]; ring
  have hfi_pos : 0 < noncentralChiSqFisherInfo θ := by
    have hnn : 0 ≤ noncentralChiSqFisherInfo θ :=
      hfi_eq ▸ setIntegral_nonneg measurableSet_Ioi fun x _ ↦ mul_nonneg (sq_nonneg _) (hg₁_nn x)
    refine lt_of_le_of_ne hnn fun h0 ↦ ?_
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦
      mul_nonneg (sq_nonneg _) (hg₁_nn x)) h_u2_int).mp (by rw [← hfi_eq, ← h0])
    have hfu_zero : ∫ x in Ioi (0 : ℝ), f x * u x * g₁ x = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with x hx_zero hx_pos
      have hg1_pos : 0 < g₁ x := noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero)
        (mem_Ioi.mp hx_pos)
      simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp hx_zero).resolve_right hg1_pos.ne')]
    linarith
  set c : ℝ := 1 / noncentralChiSqFisherInfo θ
  let M : ℝ := max 1 ((2 * (|c| / √(2 * θ) + 1) + 2 * θ + 2 * |c| + 2) ^ 2)
  have hquad_int : IntegrableOn (fun x ↦ (f x - c * u x) ^ 2 * g₁ x) (Ioi 0) := by
    have heq : (fun x ↦ (f x - c * u x) ^ 2 * g₁ x) =
        fun x ↦ f x ^ 2 * g₁ x - 2 * c * (f x * u x * g₁ x) + c ^ 2 * (u x ^ 2 * g₁ x) := by
      ext x; ring
    rw [heq]; exact ((hf2_int.sub (hfu_int.const_mul _)).add (h_u2_int.const_mul _))
  have hquad_pos : 0 < ∫ x in Ioi (0 : ℝ), (f x - c * u x) ^ 2 * g₁ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x ↦
      mul_nonneg (sq_nonneg _) (hg₁_nn x)) hquad_int]
    have hsub : Ioi M ⊆ Function.support (fun x ↦ (f x - c * u x) ^ 2 * g₁ x) ∩ Ioi 0 := by
      intro x hxM
      have hx_gt : M < x := mem_Ioi.mp hxM
      have hx_pos : 0 < x := lt_of_le_of_lt (le_trans zero_le_one (le_max_left _ _)) hx_gt
      have hy_gt : 2 * (|c| / √(2 * θ) + 1) + 2 * θ + 2 * |c| + 2 < √x := by
        rw [← sqrt_sq (by positivity : 0 ≤ 2 * (|c| / √(2 * θ) + 1) + 2 * θ + 2 * |c| + 2)]
        exact sqrt_lt_sqrt (by positivity) (lt_of_le_of_lt (le_max_right _ _) hx_gt)
      have hsqrt_ge1 : 1 ≤ √x :=
        sqrt_one ▸ sqrt_le_sqrt (lt_of_le_of_lt (le_max_left _ _) hx_gt).le
      have hcu_le : c * u x ≤ |c| * (√x / √(2 * θ) + 1) := by
        calc c * u x ≤ |c * u x| := le_abs_self _
          _ = |c| * |√(x / (2 * θ)) * tanh (√(2 * θ * x)) - 1| := abs_mul _ _
          _ ≤ |c| * (|√(x / (2 * θ)) * tanh (√(2 * θ * x))| + |1|) := by gcongr; exact abs_sub _ _
          _ ≤ |c| * (√(x / (2 * θ)) * 1 + 1) := by
              rw [abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_one]
              gcongr; exact (abs_tanh_lt_one _).le
          _ = |c| * (√x / √(2 * θ) + 1) := by rw [sqrt_div hx_pos.le, mul_one]
      have hquad_gt : |c| * (√x / √(2 * θ) + 1) < f x := by
        have hx_sq : √x * √x = x := mul_self_sqrt hx_pos.le
        have h_mul : (2 * (|c| / √(2 * θ) + 1) + 2 * θ + 2 * |c| + 2) * √x < √x * √x :=
          mul_lt_mul_of_pos_right hy_gt (sqrt_pos.mpr hx_pos)
        have h_pos_bc : 0 ≤ 2 * θ + 2 * |c| + 1 := by positivity
        dsimp only [f]
        nlinarith [hx_sq, h_mul, mul_le_mul_of_nonneg_left hsqrt_ge1 h_pos_bc,
          show |c| * (√x / √(2 * θ) + 1) = (|c| / √(2 * θ)) * √x + |c| by ring]
      have hg1_pos : 0 < g₁ x := noncentralChiSquaredPDFReal_pos zero_le_one (Or.inl one_ne_zero)
        hx_pos
      exact ⟨(mul_pos (pow_pos (by linarith) 2) hg1_pos).ne', mem_Ioi.mpr hx_pos⟩
    exact (by simp : 0 < volume (Ioi M)).trans_le (measure_mono hsub)
  have hexpand : ∫ x in Ioi (0 : ℝ), (f x - c * u x) ^ 2 * g₁ x =
      (1 / 2 + 2 * θ) - 1 / noncentralChiSqFisherInfo θ := by
    have h12 : Integrable (fun x ↦ f x ^ 2 * g₁ x - 2 * c * (f x * u x * g₁ x))
        (volume.restrict (Ioi 0)) := hf2_int.sub (hfu_int.const_mul _)
    calc ∫ x in Ioi (0 : ℝ), (f x - c * u x) ^ 2 * g₁ x
        = ∫ x in Ioi (0 : ℝ),
            (f x ^ 2 * g₁ x - 2 * c * (f x * u x * g₁ x) + c ^ 2 * (u x ^ 2 * g₁ x)) :=
          setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
      _ = (∫ x in Ioi (0 : ℝ), f x ^ 2 * g₁ x) - 2 * c * (∫ x in Ioi (0 : ℝ), f x * u x * g₁ x) +
            c ^ 2 * (∫ x in Ioi (0 : ℝ), u x ^ 2 * g₁ x) := by
          rw [integral_add h12 (h_u2_int.const_mul _),
            integral_sub hf2_int (hfu_int.const_mul _), integral_const_mul, integral_const_mul]
      _ = (1 / 2 + 2 * θ) - 1 / noncentralChiSqFisherInfo θ := by
          rw [hf2_val, hfu_val, ← hfi_eq]; dsimp only [c]; field_simp [hfi_pos.ne']; ring
  rw [hexpand] at hquad_pos
  have hdiv : 1 / (1 / 2 + 2 * θ) < noncentralChiSqFisherInfo θ := by
    rw [div_lt_iff₀ (by positivity : 0 < 1 / 2 + 2 * θ)]
    exact (div_lt_iff₀' hfi_pos).mp (sub_pos.mp hquad_pos)
  have hmul := mul_lt_mul_of_pos_left hdiv hθ
  have h_id : θ * (1 / (1 / 2 + 2 * θ)) = 1 / (2 + 1 / (2 * θ)) := by field_simp [hθ.ne']; ring
  rwa [h_id] at hmul

end Papers.arxiv_2206_11094
