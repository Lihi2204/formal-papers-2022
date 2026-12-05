module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongliang Jing, Yongzhao Li, Andrew W.
   Eckford, "An Extended Kalman Filter for Distance Estimation and Power Control in Mobile
   Molecular Communication", arXiv:2205.09596 (v1), https://arxiv.org/abs/2205.09596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Binary Hypothesis Testing, Optimal Detection Threshold, and BER Analysis

This module formalizes Sections V.C, V.D, and Appendix B of Jing, Li, and Eckford
(`arXiv:2205.09596v1`):
- False-alarm probability `falseAlarmProb`, detection probability `detectionProb`, and
  equiprobable binary OOK detection error probability `detectionErrorProb` in terms of the
  Gaussian tail function `ProbabilityTheory.gaussianQ`.
- Algebraic equivalence with the `TauCeti.Real.erf` representation and exact derivative
  `hasDerivAt_detectionErrorProb`.
- Equivalence between the stationarity condition `deriv P_e = 0` and the quadratic
  likelihood-ratio equation, closed-form optimal threshold `optimalThreshold`, and proof of
  strict global minimization of `detectionErrorProb` on `ℝ` (together with the equal-variance
  midpoint theorem `equalVarOptimalThreshold_isStrictGlobalMin`).
- Exact `2 ^ k`-sequence bit-error probability decomposition over `Fin k → Bool` and the
  slot-averaged Gaussian bit-error-rate approximation `slotAvgGaussianBER`.

## Main declarations
- `falseAlarmProb`, `detectionProb`, `detectionErrorProb`
- `detectionErrorProb_eq_erf`, `hasDerivAt_detectionErrorProb`
- `thresholdConstC`, `optimalThreshold`, `optimalThreshold_isStrictGlobalMin`
- `equalVarOptimalThreshold`, `equalVarOptimalThreshold_isStrictGlobalMin`
- `seqErrorProb_split_last`, `slotAvgGaussianBER`

## Source correspondence
- Section V.C (`kalman_filter.tex`, lines 627–674): Equations (43)–(46).
- Section V.D (`kalman_filter.tex`, lines 677–743): Equations (47)–(52).
- Appendix B (`kalman_filter.tex`, lines 978–1038): Equations (65)–(78).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_09596

open ProbabilityTheory

/-- False-alarm probability `P_F = Q((N_th - μ₀) / σ₀)` under null hypothesis `H₀`
(Section V.C, Equation 41). -/
def falseAlarmProb (μ₀ σ₀ nth : ℝ) : ℝ :=
  gaussianQ ((nth - μ₀) / σ₀)

lemma falseAlarmProb_def (μ₀ σ₀ nth : ℝ) :
    falseAlarmProb μ₀ σ₀ nth = gaussianQ ((nth - μ₀) / σ₀) := by
  unfold falseAlarmProb; rfl

/-- Detection probability `P_D = Q((N_th - μ₁) / σ₁)` under alternative hypothesis `H₁`
(Section V.C, Equation 42). -/
def detectionProb (μ₁ σ₁ nth : ℝ) : ℝ :=
  gaussianQ ((nth - μ₁) / σ₁)

lemma detectionProb_def (μ₁ σ₁ nth : ℝ) :
    detectionProb μ₁ σ₁ nth = gaussianQ ((nth - μ₁) / σ₁) := by
  unfold detectionProb; rfl

/-- Equiprobable binary OOK detection error probability
`P_e(N_th) = (1 / 2) * P_F + (1 / 2) * (1 - P_D)` (Section V.C, Equation 43). -/
def detectionErrorProb (μ₀ σ₀ μ₁ σ₁ nth : ℝ) : ℝ :=
  (1 / 2) * falseAlarmProb μ₀ σ₀ nth + (1 / 2) * (1 - detectionProb μ₁ σ₁ nth)

lemma detectionErrorProb_def (μ₀ σ₀ μ₁ σ₁ nth : ℝ) :
    detectionErrorProb μ₀ σ₀ μ₁ σ₁ nth =
      (1 / 2) * gaussianQ ((nth - μ₀) / σ₀) + (1 / 2) * (1 - gaussianQ ((nth - μ₁) / σ₁)) := by
  unfold detectionErrorProb falseAlarmProb detectionProb; rfl

/-- Equivalence between the `gaussianQ` form and the `TauCeti.Real.erf` form of `detectionErrorProb`
(Appendix B, Equation 66). -/
theorem detectionErrorProb_eq_erf (μ₀ σ₀ μ₁ σ₁ nth : ℝ) :
    detectionErrorProb μ₀ σ₀ μ₁ σ₁ nth =
      1 / 2 - (1 / 4) *
        (TauCeti.Real.erf ((nth - μ₀) / (Real.sqrt 2 * σ₀)) -
          TauCeti.Real.erf ((nth - μ₁) / (Real.sqrt 2 * σ₁))) := by
  simp only [detectionErrorProb_def, gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def,
    div_div, mul_comm σ₀, mul_comm σ₁]
  ring

/-- Derivative of `detectionErrorProb` with respect to the threshold `N_th`
(Appendix B, Equation 68, with corrected Gaussian exponent signs). -/
theorem hasDerivAt_detectionErrorProb (μ₀ σ₀ μ₁ σ₁ nth : ℝ) :
    HasDerivAt (detectionErrorProb μ₀ σ₀ μ₁ σ₁)
      ((1 / (2 * Real.sqrt (2 * Real.pi))) *
        ((1 / σ₁) * Real.exp (-((nth - μ₁) ^ 2 / (2 * σ₁ ^ 2))) -
          (1 / σ₀) * Real.exp (-((nth - μ₀) ^ 2 / (2 * σ₀ ^ 2))))) nth := by
  unfold detectionErrorProb falseAlarmProb detectionProb
  have hlin (μ σ : ℝ) :
      HasDerivAt (fun x : ℝ ↦ (x - μ) / σ) (1 / σ) nth := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id nth).sub_const μ).mul_const σ⁻¹
  have hq0 :
      HasDerivAt (fun x : ℝ ↦ gaussianQ ((x - μ₀) / σ₀))
        (-gaussianPDFReal 0 1 ((nth - μ₀) / σ₀) * (1 / σ₀)) nth :=
    (hasDerivAt_gaussianQ ((nth - μ₀) / σ₀)).comp nth (hlin μ₀ σ₀)
  have hq1 :
      HasDerivAt (fun x : ℝ ↦ gaussianQ ((x - μ₁) / σ₁))
        (-gaussianPDFReal 0 1 ((nth - μ₁) / σ₁) * (1 / σ₁)) nth :=
    (hasDerivAt_gaussianQ ((nth - μ₁) / σ₁)).comp nth (hlin μ₁ σ₁)
  have hcomb := (hq0.const_mul (1 / 2 : ℝ)).add (((hq1.const_sub (1 : ℝ))).const_mul (1 / 2 : ℝ))
  convert hcomb using 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, div_pow, div_div, neg_div]
  ring

/-- `detectionErrorProb` is everywhere differentiable on `ℝ`. -/
theorem differentiable_detectionErrorProb (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    Differentiable ℝ (detectionErrorProb μ₀ σ₀ μ₁ σ₁) :=
  fun x ↦ (hasDerivAt_detectionErrorProb μ₀ σ₀ μ₁ σ₁ x).differentiableAt

/-- `detectionErrorProb` is everywhere continuous on `ℝ`. -/
theorem continuous_detectionErrorProb (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    Continuous (detectionErrorProb μ₀ σ₀ μ₁ σ₁) :=
  (differentiable_detectionErrorProb μ₀ σ₀ μ₁ σ₁).continuous

/-- Leading quadratic coefficient `A = σ₁² - σ₀²` of the log-likelihood threshold equation. -/
def thresholdQuadCoeffA (σ₀ σ₁ : ℝ) : ℝ :=
  σ₁ ^ 2 - σ₀ ^ 2

/-- Linear half-coefficient `B = μ₀ σ₁² - μ₁ σ₀²` of the log-likelihood threshold equation. -/
def thresholdQuadCoeffB (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  μ₀ * σ₁ ^ 2 - μ₁ * σ₀ ^ 2

/-- Constant term `C = (μ₀² σ₁² - μ₁² σ₀²) + 2 σ₀² σ₁² ln(σ₀ / σ₁)` of the log-likelihood
threshold equation (Section V.C, Equation 46; Appendix B, Equation 78, corrected sign). -/
def thresholdConstC (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  (μ₀ ^ 2 * σ₁ ^ 2 - μ₁ ^ 2 * σ₀ ^ 2) + 2 * σ₀ ^ 2 * σ₁ ^ 2 * Real.log (σ₀ / σ₁)

/-- Quadratic polynomial `q(x) = A x² - 2 B x + C` governing the sign of `deriv P_e(x)`. -/
def thresholdQuadPoly (μ₀ σ₀ μ₁ σ₁ x : ℝ) : ℝ :=
  thresholdQuadCoeffA σ₀ σ₁ * x ^ 2 - 2 * thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁ * x +
    thresholdConstC μ₀ σ₀ μ₁ σ₁

@[simp]
lemma thresholdQuadCoeffA_apply (σ₀ σ₁ : ℝ) :
    thresholdQuadCoeffA σ₀ σ₁ = σ₁ ^ 2 - σ₀ ^ 2 := by
  unfold thresholdQuadCoeffA; rfl

@[simp]
lemma thresholdQuadCoeffB_apply (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁ = μ₀ * σ₁ ^ 2 - μ₁ * σ₀ ^ 2 := by
  unfold thresholdQuadCoeffB; rfl

@[simp]
lemma thresholdConstC_apply (μ₀ σ₀ μ₁ σ₁ : ℝ) :
    thresholdConstC μ₀ σ₀ μ₁ σ₁ =
      (μ₀ ^ 2 * σ₁ ^ 2 - μ₁ ^ 2 * σ₀ ^ 2) + 2 * σ₀ ^ 2 * σ₁ ^ 2 * Real.log (σ₀ / σ₁) := by
  unfold thresholdConstC; rfl

@[simp]
lemma thresholdQuadPoly_apply (μ₀ σ₀ μ₁ σ₁ x : ℝ) :
    thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x =
      thresholdQuadCoeffA σ₀ σ₁ * x ^ 2 - 2 * thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁ * x +
        thresholdConstC μ₀ σ₀ μ₁ σ₁ := by
  unfold thresholdQuadPoly; rfl

private lemma thresholdQuadPoly_eq_log_ratio {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (μ₀ μ₁ x : ℝ) :
    thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x =
      2 * σ₀ ^ 2 * σ₁ ^ 2 *
        ((x - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) + Real.log (σ₀ / σ₁)) := by
  have h0 : σ₀ ≠ 0 := hσ₀.ne'
  have h1 : σ₁ ≠ 0 := hσ₁.ne'
  simp only [thresholdQuadPoly, thresholdQuadCoeffA, thresholdQuadCoeffB, thresholdConstC]
  field_simp [h0, h1]
  ring

private lemma log_density_ratio_eq {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (μ₀ μ₁ x : ℝ) :
    Real.log ((1 / σ₁) * Real.exp (-((x - μ₁) ^ 2 / (2 * σ₁ ^ 2)))) -
      Real.log ((1 / σ₀) * Real.exp (-((x - μ₀) ^ 2 / (2 * σ₀ ^ 2)))) =
      (x - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) + Real.log (σ₀ / σ₁) := by
  have h0 : σ₀ ≠ 0 := hσ₀.ne'
  have h1 : σ₁ ≠ 0 := hσ₁.ne'
  rw [Real.log_mul (one_div_ne_zero h1) (Real.exp_ne_zero _),
    Real.log_mul (one_div_ne_zero h0) (Real.exp_ne_zero _),
    Real.log_exp, Real.log_exp, Real.log_div one_ne_zero h1, Real.log_div one_ne_zero h0,
    Real.log_div h0 h1, Real.log_one]
  ring

/-- Sign and zero equivalence between `deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) x` and the
likelihood-ratio quadratic `thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x` (Appendix B, Equation 76). -/
theorem deriv_detectionErrorProb_pos_iff {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (μ₀ μ₁ x : ℝ) :
    0 < deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) x ↔ 0 < thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x := by
  rw [(hasDerivAt_detectionErrorProb μ₀ σ₀ μ₁ σ₁ x).deriv, thresholdQuadPoly_eq_log_ratio hσ₀ hσ₁]
  have hc : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  have hv : 0 < 2 * σ₀ ^ 2 * σ₁ ^ 2 := by positivity
  rw [mul_pos_iff_of_pos_left hc, sub_pos, mul_pos_iff_of_pos_left hv]
  have hd0 : 0 < (1 / σ₀) * Real.exp (-((x - μ₀) ^ 2 / (2 * σ₀ ^ 2))) := by positivity
  have hd1 : 0 < (1 / σ₁) * Real.exp (-((x - μ₁) ^ 2 / (2 * σ₁ ^ 2))) := by positivity
  rw [← Real.log_lt_log_iff hd0 hd1, ← sub_pos, log_density_ratio_eq hσ₀ hσ₁]

theorem deriv_detectionErrorProb_neg_iff {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (μ₀ μ₁ x : ℝ) :
    deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) x < 0 ↔ thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x < 0 := by
  rw [(hasDerivAt_detectionErrorProb μ₀ σ₀ μ₁ σ₁ x).deriv, thresholdQuadPoly_eq_log_ratio hσ₀ hσ₁]
  have hc : 0 < 1 / (2 * Real.sqrt (2 * Real.pi)) := by positivity
  have hv : 0 < 2 * σ₀ ^ 2 * σ₁ ^ 2 := by positivity
  have hd0 : 0 < (1 / σ₀) * Real.exp (-((x - μ₀) ^ 2 / (2 * σ₀ ^ 2))) := by positivity
  have hd1 : 0 < (1 / σ₁) * Real.exp (-((x - μ₁) ^ 2 / (2 * σ₁ ^ 2))) := by positivity
  have h1 :
      1 / (2 * Real.sqrt (2 * Real.pi)) *
        ((1 / σ₁) * Real.exp (-((x - μ₁) ^ 2 / (2 * σ₁ ^ 2))) -
          (1 / σ₀) * Real.exp (-((x - μ₀) ^ 2 / (2 * σ₀ ^ 2)))) < 0 ↔
      (1 / σ₁) * Real.exp (-((x - μ₁) ^ 2 / (2 * σ₁ ^ 2))) <
        (1 / σ₀) * Real.exp (-((x - μ₀) ^ 2 / (2 * σ₀ ^ 2))) := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  have h2 :
      2 * σ₀ ^ 2 * σ₁ ^ 2 *
        ((x - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) + Real.log (σ₀ / σ₁)) < 0 ↔
      (x - μ₀) ^ 2 / (2 * σ₀ ^ 2) - (x - μ₁) ^ 2 / (2 * σ₁ ^ 2) + Real.log (σ₀ / σ₁) < 0 := by
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  rw [h1, h2, ← Real.log_lt_log_iff hd1 hd0, ← sub_neg, log_density_ratio_eq hσ₀ hσ₁]

theorem deriv_detectionErrorProb_eq_zero_iff {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (μ₀ μ₁ x : ℝ) :
    deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) x = 0 ↔ thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x = 0 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_trichotomy (thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x) 0 with hlt | heq | hgt
    · exact ((deriv_detectionErrorProb_neg_iff hσ₀ hσ₁ μ₀ μ₁ x).2 hlt).ne h
    · exact hne heq
    · exact ((deriv_detectionErrorProb_pos_iff hσ₀ hσ₁ μ₀ μ₁ x).2 hgt).ne' h
  · intro h
    by_contra hne
    rcases lt_trichotomy (deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) x) 0 with hlt | heq | hgt
    · exact ((deriv_detectionErrorProb_neg_iff hσ₀ hσ₁ μ₀ μ₁ x).1 hlt).ne h
    · exact hne heq
    · exact ((deriv_detectionErrorProb_pos_iff hσ₀ hσ₁ μ₀ μ₁ x).1 hgt).ne' h

/-- Discriminant `Δ = B² - A C` of the threshold quadratic equation. -/
def thresholdDiscriminant (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  (thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁) ^ 2 -
    thresholdQuadCoeffA σ₀ σ₁ * thresholdConstC μ₀ σ₀ μ₁ σ₁

/-- Factored form `Δ = σ₀² σ₁² [(μ₁ - μ₀)² + 2 (σ₁² - σ₀²) ln(σ₁ / σ₀)]`. -/
theorem thresholdDiscriminant_eq {σ₀ σ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁) (μ₀ μ₁ : ℝ) :
    thresholdDiscriminant μ₀ σ₀ μ₁ σ₁ =
      σ₀ ^ 2 * σ₁ ^ 2 *
        ((μ₁ - μ₀) ^ 2 + 2 * (σ₁ ^ 2 - σ₀ ^ 2) * Real.log (σ₁ / σ₀)) := by
  simp only [thresholdDiscriminant, thresholdQuadCoeffA, thresholdQuadCoeffB, thresholdConstC]
  rw [Real.log_div hσ₀.ne' hσ₁.ne', Real.log_div hσ₁.ne' hσ₀.ne']
  ring

/-- Strict positivity of `thresholdDiscriminant` when `0 < σ₀ < σ₁` and `μ₀ < μ₁`. -/
theorem thresholdDiscriminant_pos {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁)
    (hμ : μ₀ < μ₁) :
    0 < thresholdDiscriminant μ₀ σ₀ μ₁ σ₁ := by
  rw [thresholdDiscriminant_eq hσ₀ (hσ₀.trans hσ)]
  have hratio : 1 < σ₁ / σ₀ := (one_lt_div hσ₀).2 hσ
  have hlog : 0 < Real.log (σ₁ / σ₀) := Real.log_pos hratio
  have hsq : 0 < σ₁ ^ 2 - σ₀ ^ 2 := by nlinarith
  have hμsq : 0 < (μ₁ - μ₀) ^ 2 := sq_pos_of_pos (sub_pos.2 hμ)
  have hσ₀sq : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ₀
  have hσ₁sq : 0 < σ₁ ^ 2 := sq_pos_of_pos (hσ₀.trans hσ)
  positivity

/-- Closed-form optimal detection threshold `N_{th,opt}` minimizing `detectionErrorProb`
(Section V.C, Equation 45; Appendix B, Equation 77). -/
def optimalThreshold (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  (thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁ + Real.sqrt (thresholdDiscriminant μ₀ σ₀ μ₁ σ₁)) /
    thresholdQuadCoeffA σ₀ σ₁

/-- Lower root `r₋` of the threshold quadratic equation. -/
def lowerThresholdRoot (μ₀ σ₀ μ₁ σ₁ : ℝ) : ℝ :=
  (thresholdQuadCoeffB μ₀ σ₀ μ₁ σ₁ - Real.sqrt (thresholdDiscriminant μ₀ σ₀ μ₁ σ₁)) /
    thresholdQuadCoeffA σ₀ σ₁

private lemma thresholdQuadPoly_factor {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁)
    (hμ : μ₀ < μ₁) (x : ℝ) :
    thresholdQuadPoly μ₀ σ₀ μ₁ σ₁ x =
      thresholdQuadCoeffA σ₀ σ₁ *
        (x - lowerThresholdRoot μ₀ σ₀ μ₁ σ₁) * (x - optimalThreshold μ₀ σ₀ μ₁ σ₁) := by
  have hA : thresholdQuadCoeffA σ₀ σ₁ ≠ 0 := by
    simp only [thresholdQuadCoeffA]
    nlinarith
  have hdisc : 0 ≤ thresholdDiscriminant μ₀ σ₀ μ₁ σ₁ :=
    (thresholdDiscriminant_pos hσ₀ hσ hμ).le
  have hsq : (Real.sqrt (thresholdDiscriminant μ₀ σ₀ μ₁ σ₁)) ^ 2 =
      thresholdDiscriminant μ₀ σ₀ μ₁ σ₁ := Real.sq_sqrt hdisc
  simp only [thresholdQuadPoly, lowerThresholdRoot, optimalThreshold, thresholdDiscriminant] at *
  field_simp [hA]
  ring_nf at hsq ⊢
  rw [hsq]
  ring

/-- `optimalThreshold` is an exact root of `thresholdQuadPoly` and stationary point of `P_e`. -/
theorem optimalThreshold_isStationary {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁)
    (hμ : μ₀ < μ₁) :
    deriv (detectionErrorProb μ₀ σ₀ μ₁ σ₁) (optimalThreshold μ₀ σ₀ μ₁ σ₁) = 0 := by
  rw [deriv_detectionErrorProb_eq_zero_iff hσ₀ (hσ₀.trans hσ),
    thresholdQuadPoly_factor hσ₀ hσ hμ]
  ring

/-- At the midpoint `(μ₀ + μ₁) / 2`, the equiprobable error probability is strictly less than
`1 / 2` whenever `μ₀ < μ₁` and `σ₀, σ₁ > 0`. -/
theorem detectionErrorProb_midpoint_lt_half {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 0 < σ₁)
    (hμ : μ₀ < μ₁) :
    detectionErrorProb μ₀ σ₀ μ₁ σ₁ ((μ₀ + μ₁) / 2) < 1 / 2 := by
  simp only [detectionErrorProb_def]
  have ha : 0 < (((μ₀ + μ₁) / 2 - μ₀) / σ₀) := by
    have : 0 < (μ₀ + μ₁) / 2 - μ₀ := by linarith
    exact div_pos this hσ₀
  have hb : (((μ₀ + μ₁) / 2 - μ₁) / σ₁) < 0 := by
    have : (μ₀ + μ₁) / 2 - μ₁ < 0 := by linarith
    exact div_neg_of_neg_of_pos this hσ₁
  have hq0 : gaussianQ (((μ₀ + μ₁) / 2 - μ₀) / σ₀) < 1 / 2 := by
    simpa [gaussianQ_zero] using strictAnti_gaussianQ ha
  have hq1 : 1 / 2 < gaussianQ (((μ₀ + μ₁) / 2 - μ₁) / σ₁) := by
    simpa [gaussianQ_zero] using strictAnti_gaussianQ hb
  linarith

/-- Global strict optimality theorem (Section V.C & Appendix B): when `0 < σ₀ < σ₁` and
`μ₀ < μ₁`, `optimalThreshold μ₀ σ₀ μ₁ σ₁` is the unique strict global minimizer of
`detectionErrorProb μ₀ σ₀ μ₁ σ₁` across all `nth ∈ ℝ`. -/
theorem optimalThreshold_isStrictGlobalMin {σ₀ σ₁ μ₀ μ₁ : ℝ} (hσ₀ : 0 < σ₀) (hσ : σ₀ < σ₁)
    (hμ : μ₀ < μ₁) {nth : ℝ} (hne : nth ≠ optimalThreshold μ₀ σ₀ μ₁ σ₁) :
    detectionErrorProb μ₀ σ₀ μ₁ σ₁ (optimalThreshold μ₀ σ₀ μ₁ σ₁) <
      detectionErrorProb μ₀ σ₀ μ₁ σ₁ nth := by
  set r₁ := lowerThresholdRoot μ₀ σ₀ μ₁ σ₁
  set r₂ := optimalThreshold μ₀ σ₀ μ₁ σ₁
  have hσ₁ : 0 < σ₁ := hσ₀.trans hσ
  have hA : 0 < thresholdQuadCoeffA σ₀ σ₁ := by
    simp only [thresholdQuadCoeffA]
    nlinarith
  have hr12 : r₁ < r₂ := by
    have hdisc : 0 < Real.sqrt (thresholdDiscriminant μ₀ σ₀ μ₁ σ₁) :=
      Real.sqrt_pos.2 (thresholdDiscriminant_pos hσ₀ hσ hμ)
    simp only [r₁, r₂, lowerThresholdRoot, optimalThreshold]
    exact div_lt_div_of_pos_right (by linarith) hA
  have hdiff : Differentiable ℝ (detectionErrorProb μ₀ σ₀ μ₁ σ₁) :=
    differentiable_detectionErrorProb μ₀ σ₀ μ₁ σ₁
  have hinc_right : StrictMonoOn (detectionErrorProb μ₀ σ₀ μ₁ σ₁) (Set.Ici r₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici r₂) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [deriv_detectionErrorProb_pos_iff hσ₀ hσ₁, thresholdQuadPoly_factor hσ₀ hσ hμ]
    exact mul_pos (mul_pos hA (sub_pos.2 (hr12.trans hx))) (sub_pos.2 hx)
  have hdec_mid : StrictAntiOn (detectionErrorProb μ₀ σ₀ μ₁ σ₁) (Set.Icc r₁ r₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₁ r₂) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [deriv_detectionErrorProb_neg_iff hσ₀ hσ₁, thresholdQuadPoly_factor hσ₀ hσ hμ]
    exact mul_neg_of_pos_of_neg (mul_pos hA (sub_pos.2 hx.1)) (sub_neg.2 hx.2)
  have hinc_left : StrictMonoOn (detectionErrorProb μ₀ σ₀ μ₁ σ₁) (Set.Iic r₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic r₁) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Iic] at hx
    rw [deriv_detectionErrorProb_pos_iff hσ₀ hσ₁, thresholdQuadPoly_factor hσ₀ hσ hμ]
    have h1 : x - r₁ < 0 := sub_neg.2 hx
    have h2 : x - r₂ < 0 := sub_neg.2 (hx.trans hr12)
    have hprod : 0 < (x - r₁) * (x - r₂) := mul_pos_of_neg_of_neg h1 h2
    calc
      0 < thresholdQuadCoeffA σ₀ σ₁ * ((x - r₁) * (x - r₂)) := mul_pos hA hprod
      _ = thresholdQuadCoeffA σ₀ σ₁ * (x - r₁) * (x - r₂) := by ring
  rcases lt_trichotomy nth r₂ with hlt | heq | hgt
  · by_cases hge : r₁ ≤ nth
    · exact hdec_mid ⟨hge, hlt.le⟩ ⟨hr12.le, le_rfl⟩ hlt
    · push Not at hge
      have htop_lim :
          Filter.Tendsto (detectionErrorProb μ₀ σ₀ μ₁ σ₁) Filter.atTop (nhds (1 / 2)) := by
        have ht0 : Filter.Tendsto (fun x : ℝ ↦ (x - μ₀) / σ₀) Filter.atTop Filter.atTop := by
          simpa [sub_eq_add_neg, div_eq_mul_inv] using
            (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -μ₀))).atTop_mul_const
              (inv_pos.2 hσ₀)
        have ht1 : Filter.Tendsto (fun x : ℝ ↦ (x - μ₁) / σ₁) Filter.atTop Filter.atTop := by
          simpa [sub_eq_add_neg, div_eq_mul_inv] using
            (Filter.tendsto_id.atTop_add (tendsto_const_nhds (x := -μ₁))).atTop_mul_const
              (inv_pos.2 hσ₁)
        have hq0 : Filter.Tendsto (falseAlarmProb μ₀ σ₀) Filter.atTop (nhds 0) :=
          tendsto_gaussianQ_atTop.comp ht0
        have hq1 : Filter.Tendsto (detectionProb μ₁ σ₁) Filter.atTop (nhds 0) :=
          tendsto_gaussianQ_atTop.comp ht1
        unfold detectionErrorProb
        have htot := (hq0.const_mul (1 / 2 : ℝ)).add ((hq1.const_sub (1 : ℝ)).const_mul (1 / 2 : ℝ))
        convert htot using 1
        norm_num
      have hmid_lt : detectionErrorProb μ₀ σ₀ μ₁ σ₁ r₂ < 1 / 2 := by
        have hr2_1 : r₂ < r₂ + 1 := lt_add_one r₂
        have hr2_lt1 : detectionErrorProb μ₀ σ₀ μ₁ σ₁ r₂ <
            detectionErrorProb μ₀ σ₀ μ₁ σ₁ (r₂ + 1) :=
          hinc_right le_rfl hr2_1.le hr2_1
        have hle_half : detectionErrorProb μ₀ σ₀ μ₁ σ₁ (r₂ + 1) ≤ 1 / 2 := by
          refine ge_of_tendsto htop_lim ?_
          filter_upwards [Filter.eventually_ge_atTop (r₂ + 1)] with y hy
          exact hinc_right.monotoneOn hr2_1.le (hr2_1.le.trans hy) hy
        exact hr2_lt1.trans_le hle_half
      have hlim : Filter.Tendsto (detectionErrorProb μ₀ σ₀ μ₁ σ₁) Filter.atBot (nhds (1 / 2)) := by
        have ht0 : Filter.Tendsto (fun x : ℝ ↦ (x - μ₀) / σ₀) Filter.atBot Filter.atBot := by
          simpa [sub_eq_add_neg, div_eq_mul_inv] using
            (Filter.tendsto_id.atBot_add (tendsto_const_nhds (x := -μ₀))).atBot_mul_const
              (inv_pos.2 hσ₀)
        have ht1 : Filter.Tendsto (fun x : ℝ ↦ (x - μ₁) / σ₁) Filter.atBot Filter.atBot := by
          simpa [sub_eq_add_neg, div_eq_mul_inv] using
            (Filter.tendsto_id.atBot_add (tendsto_const_nhds (x := -μ₁))).atBot_mul_const
              (inv_pos.2 hσ₁)
        have hq0 : Filter.Tendsto (falseAlarmProb μ₀ σ₀) Filter.atBot (nhds 1) :=
          tendsto_gaussianQ_atBot.comp ht0
        have hq1 : Filter.Tendsto (detectionProb μ₁ σ₁) Filter.atBot (nhds 1) :=
          tendsto_gaussianQ_atBot.comp ht1
        unfold detectionErrorProb
        have htot := (hq0.const_mul (1 / 2 : ℝ)).add ((hq1.const_sub (1 : ℝ)).const_mul (1 / 2 : ℝ))
        convert htot using 1
        norm_num
      have hhalf_le : 1 / 2 ≤ detectionErrorProb μ₀ σ₀ μ₁ σ₁ nth := by
        refine le_of_tendsto hlim ?_
        filter_upwards [Filter.eventually_le_atBot nth] with y hy
        exact hinc_left.monotoneOn (hy.trans hge.le) hge.le hy
      exact hmid_lt.trans_le hhalf_le
  · exact absurd heq hne
  · exact hinc_right le_rfl hgt.le hgt

/-- Equal-variance optimal threshold `N_{th,opt} = (μ₀ + μ₁) / 2` when `σ₀ = σ₁ = σ`. -/
def equalVarOptimalThreshold (μ₀ μ₁ : ℝ) : ℝ :=
  (μ₀ + μ₁) / 2

/-- In the equal-variance regime `σ₀ = σ₁ = σ > 0` with `μ₀ < μ₁`, the midpoint
`(μ₀ + μ₁) / 2` is the unique strict global minimizer of `detectionErrorProb` on `ℝ`. -/
theorem equalVarOptimalThreshold_isStrictGlobalMin {σ μ₀ μ₁ : ℝ} (hσ : 0 < σ) (hμ : μ₀ < μ₁)
    {nth : ℝ} (hne : nth ≠ equalVarOptimalThreshold μ₀ μ₁) :
    detectionErrorProb μ₀ σ μ₁ σ (equalVarOptimalThreshold μ₀ μ₁) <
      detectionErrorProb μ₀ σ μ₁ σ nth := by
  set m := equalVarOptimalThreshold μ₀ μ₁
  have hdiff : Differentiable ℝ (detectionErrorProb μ₀ σ μ₁ σ) :=
    differentiable_detectionErrorProb μ₀ σ μ₁ σ
  have hq : ∀ x, thresholdQuadPoly μ₀ σ μ₁ σ x = 2 * σ ^ 2 * (μ₁ - μ₀) * (x - m) := by
    intro x
    simp only [m, equalVarOptimalThreshold, thresholdQuadPoly, thresholdQuadCoeffA,
      thresholdQuadCoeffB, thresholdConstC, div_self hσ.ne', Real.log_one]
    ring
  have hpos_c : 0 < 2 * σ ^ 2 * (μ₁ - μ₀) := by
    have : 0 < μ₁ - μ₀ := sub_pos.2 hμ
    positivity
  have hinc : StrictMonoOn (detectionErrorProb μ₀ σ μ₁ σ) (Set.Ici m) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici m) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [deriv_detectionErrorProb_pos_iff hσ hσ, hq]
    exact mul_pos hpos_c (sub_pos.2 hx)
  have hdec : StrictAntiOn (detectionErrorProb μ₀ σ μ₁ σ) (Set.Iic m) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic m) hdiff.continuous.continuousOn ?_
    intro x hx
    rw [interior_Iic] at hx
    rw [deriv_detectionErrorProb_neg_iff hσ hσ, hq]
    exact mul_neg_of_pos_of_neg hpos_c (sub_neg.2 hx)
  rcases lt_trichotomy nth m with hlt | heq | hgt
  · exact hdec hlt.le le_rfl hlt
  · exact absurd heq hne
  · exact hinc le_rfl hgt.le hgt

/-- Exact bit-sequence average error probability over all `2 ^ k` transmitted OOK sequences
`b : Fin k → Bool` (Section V.D, Equation 47). -/
def seqErrorProb {k : ℕ} (seqProb : (Fin k → Bool) → ℝ)
    (condErrProb : (Fin k → Bool) → ℝ) : ℝ :=
  ∑ b : Fin k → Bool, seqProb b * condErrProb b

/-- Exact decomposition of `seqErrorProb` for `k + 1` time slots by conditioning on the final
transmitted bit `b_k ∈ {true, false}` (Section V.D, Equation 48). -/
theorem seqErrorProb_split_last {k : ℕ} (seqProb : (Fin (k + 1) → Bool) → ℝ)
    (condErrProb : (Fin (k + 1) → Bool) → ℝ) :
    seqErrorProb seqProb condErrProb =
      ∑ b' : Fin k → Bool,
        seqProb (Fin.snoc b' true) * condErrProb (Fin.snoc b' true) +
      ∑ b' : Fin k → Bool,
        seqProb (Fin.snoc b' false) * condErrProb (Fin.snoc b' false) := by
  classical
  unfold seqErrorProb
  rw [← Finset.sum_add_distrib]
  have hbij :
      (∑ p ∈ (Finset.univ : Finset ((Fin k → Bool) × Bool)),
        seqProb (Fin.snoc p.1 p.2) * condErrProb (Fin.snoc p.1 p.2)) =
      ∑ b ∈ (Finset.univ : Finset (Fin (k + 1) → Bool)), seqProb b * condErrProb b := by
    refine Finset.sum_bij (fun (p : (Fin k → Bool) × Bool) _ ↦ Fin.snoc p.1 p.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro p₁ _ p₂ _ h
      refine Prod.ext ?_ ?_
      · ext j
        simpa using congr_fun h (Fin.castSucc j)
      · simpa using congr_fun h (Fin.last k)
    · intro b _
      exact ⟨(Fin.init b, b (Fin.last k)), Finset.mem_univ _, Fin.snoc_init_self b⟩
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  simp

/-- Slot-averaged Gaussian bit-error-rate approximation over `k` time slots for equiprobable
OOK bits (Section V.D, Equations 50–52). -/
def slotAvgGaussianBER (μ₀ σ₀ μ₁ σ₁ : ℕ → ℝ) (nth : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) *
    ∑ i ∈ Finset.range k,
      ((1 / 2) * (1 - gaussianQ ((nth - μ₁ i) / σ₁ i)) +
        (1 / 2) * gaussianQ ((nth - μ₀ i) / σ₀ i))

/-- For `k ≥ 1`, the slot-averaged Gaussian BER strictly lies in `(0, 1)`. -/
theorem slotAvgGaussianBER_mem_Ioo (μ₀ σ₀ μ₁ σ₁ : ℕ → ℝ) (nth : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < slotAvgGaussianBER μ₀ σ₀ μ₁ σ₁ nth k ∧ slotAvgGaussianBER μ₀ σ₀ μ₁ σ₁ nth k < 1 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.1 hk)
  have hne : (Finset.range k).Nonempty := Finset.nonempty_range_iff.2 (by omega)
  have hterm_pos : ∀ i ∈ Finset.range k,
      0 < (1 / 2) * (1 - gaussianQ ((nth - μ₁ i) / σ₁ i)) +
        (1 / 2) * gaussianQ ((nth - μ₀ i) / σ₀ i) := by
    intro i _
    have h1 := gaussianQ_lt_one ((nth - μ₁ i) / σ₁ i)
    have h0 := gaussianQ_pos ((nth - μ₀ i) / σ₀ i)
    linarith
  have hterm_lt : ∀ i ∈ Finset.range k,
      (1 / 2) * (1 - gaussianQ ((nth - μ₁ i) / σ₁ i)) +
        (1 / 2) * gaussianQ ((nth - μ₀ i) / σ₀ i) < 1 := by
    intro i _
    have h1 := gaussianQ_pos ((nth - μ₁ i) / σ₁ i)
    have h0 := gaussianQ_lt_one ((nth - μ₀ i) / σ₀ i)
    linarith
  refine ⟨?_, ?_⟩
  · unfold slotAvgGaussianBER
    exact mul_pos (one_div_pos.2 hk_pos) (Finset.sum_pos hterm_pos hne)
  · unfold slotAvgGaussianBER
    have hsum_lt : ∑ i ∈ Finset.range k,
        ((1 / 2) * (1 - gaussianQ ((nth - μ₁ i) / σ₁ i)) +
          (1 / 2) * gaussianQ ((nth - μ₀ i) / σ₀ i)) < (k : ℝ) := by
      simpa using Finset.sum_lt_sum_of_nonempty hne hterm_lt
    rw [one_div_mul_eq_div, div_lt_one hk_pos]
    exact hsum_lt

end Papers.arxiv_2205_09596
