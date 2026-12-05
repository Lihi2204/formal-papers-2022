module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Jie, Michael C. Fu, "Using Importance
   Sampling in Estimating Weak Derivative", arXiv:2209.13184 (v3),
   https://arxiv.org/abs/2209.13184. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Papers.arxiv_2209_13184.Defs

/-!
# Weak Derivative Decompositions for Gaussian, Gamma, and Exponential Distributions

Formalizes Section 2.2 ("Motivational Examples") of Cheng Jie and Michael C. Fu,
*Using Importance Sampling in Estimating Weak Derivative* (`arXiv:2209.13184v3`):
1. **Gaussian distribution** $\mathcal{N}(\theta, \sigma^2)$: weak derivative decomposition
   with respect to the mean $\theta$ into shifted Weibull distributions
   $X^+ \sim \theta + \mathrm{Wei}(2, \sqrt{2}\sigma)$ and
   $X^- \sim \theta - \mathrm{Wei}(2, \sqrt{2}\sigma)$ with normalizing coefficient
   $c(\theta) = (\sqrt{2\pi}\sigma)^{-1}$, CDF formula, and likelihood ratios.
2. **Gamma distribution** $\mathrm{Gamma}(\alpha, \theta)$ (shape $\alpha > 0$, scale $\theta > 0$,
   rate $\theta^{-1}$): weak derivative decomposition with respect to $\theta$ into
   $X^+ \sim \mathrm{Gamma}(\alpha + 1, \theta)$ and $X^- \sim \mathrm{Gamma}(\alpha, \theta)$
   with coefficient $c(\theta) = \alpha / \theta$, unit normalizations, and likelihood ratios
   $f^+(x)/f(x) = x / (\alpha\theta)$ and $f^-(x)/f(x) = 1$ on $(0, \infty)$.
3. **Exponential distribution** $\mathrm{Exp}(\theta)$ (mean $\theta > 0$, rate $\theta^{-1}$):
   special case $\alpha = 1$ decomposing into $\mathrm{Erlang}(2, \theta)$ and
   $\mathrm{Exp}(\theta)$ with coefficient $c(\theta) = 1 / \theta$, unit normalizations,
   and likelihood ratios $f^+(x)/f(x) = x / \theta$ and $f^-(x)/f(x) = 1$ on $(0, \infty)$.

## Main declarations

- `Papers.arxiv_2209_13184.gaussianWeakCoeff`, `gaussianPosDensity`, `gaussianNegDensity`,
  `hasDerivAt_gaussianPDFReal`, `integral_gaussianPosDensity`, `integral_gaussianNegDensity`,
  `cdf_gaussian_weibull_eq`, `map_add_weibullMeasure_eq_withDensity`,
  `map_sub_weibullMeasure_eq_withDensity`, `gaussian_likelihoodRatio_pos`,
  `gaussian_likelihoodRatio_neg`: Gaussian weak derivative decomposition and likelihood ratios.
- `Papers.arxiv_2209_13184.gammaWeakCoeff`, `gammaPosDensity`, `gammaNegDensity`,
  `integral_gammaPosDensity`, `integral_gammaNegDensity`, `hasDerivAt_gammaPDFReal`,
  `gamma_likelihoodRatio_pos`, `gamma_likelihoodRatio_neg`:
  Gamma weak derivative decomposition and likelihood ratios.
- `Papers.arxiv_2209_13184.expWeakCoeff`, `expPosDensity`, `expNegDensity`,
  `integral_expPosDensity`, `integral_expNegDensity`, `hasDerivAt_exponentialPDFReal`,
  `exp_likelihoodRatio_pos`, `exp_likelihoodRatio_neg`:
  Exponential weak derivative decomposition and likelihood ratios.
- `Papers.arxiv_2209_13184.unnormalizedGaussianFormula_integral`,
  `Papers.arxiv_2209_13184.unnormalizedGaussianFormula_integral_ne_one_of_ne_one`,
  `Papers.arxiv_2209_13184.unnormalizedGaussianFormula_integral_ne_one`: verification that the
  typographical prefactor $(\sqrt{2\pi}\sigma^2)^{-1}$ printed in `main.tex:302` integrates to
  $\sigma^{-1}$ and fails to integrate to $1$ whenever $\sigma > 0$ and $\sigma \ne 1$.

## Formalization notes

In `main.tex:302`, the density of $\mathcal{N}(\theta, \sigma^2)$ is printed with
$\sqrt{2\pi}\sigma^2$ in the denominator instead of $\sqrt{2\pi}\sigma$. Using the canonical
$\mathcal{N}(\theta, \sigma^2)$ density
`ProbabilityTheory.gaussianPDFReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x`
gives unit integral and the exact Weibull weak derivative decomposition on lines 305–307.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real

namespace Papers.arxiv_2209_13184

section GaussianExample

/-- Normalizing coefficient $c(\theta) = (\sqrt{2\pi}\sigma)^{-1}$ for the weak derivative
decomposition of $\mathcal{N}(\theta, \sigma^2)$ with respect to $\theta$. -/
noncomputable def gaussianWeakCoeff (σ : ℝ) : ℝ :=
  (√(2 * Real.pi) * σ)⁻¹

lemma gaussianWeakCoeff_def : gaussianWeakCoeff = fun σ ↦ (√(2 * Real.pi) * σ)⁻¹ := rfl

@[simp]
lemma gaussianWeakCoeff_apply (σ : ℝ) : gaussianWeakCoeff σ = (√(2 * Real.pi) * σ)⁻¹ := rfl

/-- Positive-part density $f^+(x; \theta) = \mathrm{weibullPDFReal}(2, \sqrt{2}\sigma, x - \theta)$
corresponding to $X^+ \sim \theta + \mathrm{Wei}(2, 1/(2\sigma^2))$ in rate parameterization. -/
noncomputable def gaussianPosDensity (θ σ x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (x - θ)

lemma gaussianPosDensity_def :
    gaussianPosDensity = fun θ σ x ↦ TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (x - θ) := rfl

@[simp]
lemma gaussianPosDensity_apply (θ σ x : ℝ) :
    gaussianPosDensity θ σ x = TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (x - θ) := rfl

/-- Negative-part density $f^-(x; \theta) = \mathrm{weibullPDFReal}(2, \sqrt{2}\sigma, \theta - x)$
corresponding to $X^- \sim \theta - \mathrm{Wei}(2, 1/(2\sigma^2))$ in rate parameterization. -/
noncomputable def gaussianNegDensity (θ σ x : ℝ) : ℝ :=
  TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (θ - x)

lemma gaussianNegDensity_def :
    gaussianNegDensity = fun θ σ x ↦ TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (θ - x) := rfl

@[simp]
lemma gaussianNegDensity_apply (θ σ x : ℝ) :
    gaussianNegDensity θ σ x = TauCeti.Probability.weibullPDFReal 2 (√2 * σ) (θ - x) := rfl

/-- Nonnegativity of `gaussianPosDensity`. -/
theorem gaussianPosDensity_nonneg (θ σ x : ℝ) :
    0 ≤ gaussianPosDensity θ σ x :=
  TauCeti.Probability.weibullPDFReal_nonneg 2 (√2 * σ) (x - θ)

/-- Nonnegativity of `gaussianNegDensity`. -/
theorem gaussianNegDensity_nonneg (θ σ x : ℝ) :
    0 ≤ gaussianNegDensity θ σ x :=
  TauCeti.Probability.weibullPDFReal_nonneg 2 (√2 * σ) (θ - x)

/-- Measurability of `gaussianPosDensity θ σ`. -/
theorem measurable_gaussianPosDensity (θ σ : ℝ) :
    Measurable (gaussianPosDensity θ σ) := by
  rw [gaussianPosDensity_def]
  exact (TauCeti.Probability.measurable_weibullPDFReal 2 (√2 * σ)).comp (measurable_id.sub_const θ)

/-- Measurability of `gaussianNegDensity θ σ`. -/
theorem measurable_gaussianNegDensity (θ σ : ℝ) :
    Measurable (gaussianNegDensity θ σ) := by
  rw [gaussianNegDensity_def]
  exact (TauCeti.Probability.measurable_weibullPDFReal 2 (√2 * σ)).comp
    (measurable_const.sub measurable_id)

/-- Integrability of `gaussianPosDensity θ σ` on `ℝ`. -/
theorem integrable_gaussianPosDensity (θ σ : ℝ) :
    Integrable (gaussianPosDensity θ σ) := by
  have h := (TauCeti.Probability.integrable_weibullPDFReal 2 (√2 * σ)).comp_add_right (-θ)
  convert h using 1
  ext x
  simp [gaussianPosDensity_apply, sub_eq_add_neg]

/-- Integrability of `gaussianNegDensity θ σ` on `ℝ`. -/
theorem integrable_gaussianNegDensity (θ σ : ℝ) :
    Integrable (gaussianNegDensity θ σ) :=
  (TauCeti.Probability.integrable_weibullPDFReal 2 (√2 * σ)).comp_sub_left θ

/-- Total integral of `gaussianPosDensity θ σ` equals $1$ for $\sigma > 0$. -/
theorem integral_gaussianPosDensity (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, gaussianPosDensity θ σ x = 1 := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hshift : ∫ x, gaussianPosDensity θ σ x =
      ∫ x, TauCeti.Probability.weibullPDFReal 2 (√2 * σ) x := by
    have h := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (TauCeti.Probability.weibullPDFReal 2 (√2 * σ)) (-θ)
    convert h using 1
    congr 1 with x
  rw [hshift]
  have h1 : ∫⁻ x, TauCeti.Probability.weibullPDF 2 (√2 * σ) x = 1 :=
    TauCeti.Probability.lintegral_weibullPDF_eq_one (by norm_num) hlam
  have hint := TauCeti.Probability.integrable_weibullPDFReal 2 (√2 * σ)
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (TauCeti.Probability.weibullPDFReal_nonneg 2 (√2 * σ)))
  simp only [← TauCeti.Probability.weibullPDF_eq_ofReal, h1] at hof
  exact (ENNReal.ofReal_eq_one).mp hof

/-- Total integral of `gaussianNegDensity θ σ` equals $1$ for $\sigma > 0$. -/
theorem integral_gaussianNegDensity (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, gaussianNegDensity θ σ x = 1 := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hrefl : ∫ x, gaussianNegDensity θ σ x =
      ∫ x, TauCeti.Probability.weibullPDFReal 2 (√2 * σ) x :=
    MeasureTheory.integral_sub_left_eq_self
      (μ := volume) (TauCeti.Probability.weibullPDFReal 2 (√2 * σ)) θ
  rw [hrefl]
  have h1 : ∫⁻ x, TauCeti.Probability.weibullPDF 2 (√2 * σ) x = 1 :=
    TauCeti.Probability.lintegral_weibullPDF_eq_one (by norm_num) hlam
  have hint := TauCeti.Probability.integrable_weibullPDFReal 2 (√2 * σ)
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (TauCeti.Probability.weibullPDFReal_nonneg 2 (√2 * σ)))
  simp only [← TauCeti.Probability.weibullPDF_eq_ofReal, h1] at hof
  exact (ENNReal.ofReal_eq_one).mp hof

/-- Cumulative distribution function of $\mathrm{Wei}(2, \sqrt{2}\sigma)$:
$F(x) = 1 - \exp(-x^2 / (2\sigma^2))$ for $x > 0$ and $0$ for $x \le 0$. -/
theorem cdf_gaussian_weibull_eq (σ : ℝ) (hσ : 0 < σ) (x : ℝ) :
    cdf (TauCeti.Probability.weibullMeasure 2 (√2 * σ)) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-(1 / (2 * σ ^ 2)) * x ^ 2) := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  rw [TauCeti.Probability.cdf_weibullMeasure_eq (by norm_num) hlam x]
  split_ifs with hx
  · rfl
  · have hsq_lam : (√2 * σ) ^ 2 = 2 * σ ^ 2 := by
      calc (√2 * σ) ^ 2 = (√2) ^ 2 * σ ^ 2 := by ring
        _ = 2 * σ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    congr 2
    rw [Real.rpow_two, div_pow, hsq_lam]
    ring

private lemma weibullPDF_eq_ofReal_of_pos {k lam : ℝ} (hk : 0 < k) (hlam : 0 < lam) (x : ℝ) :
    TauCeti.Probability.weibullPDF k lam x =
      ENNReal.ofReal (TauCeti.Probability.weibullPDFReal k lam x) := by
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.weibullPDF_of_nonpos hx,
      TauCeti.Probability.weibullPDFReal_of_nonpos hx, ENNReal.ofReal_zero]
  · rw [TauCeti.Probability.weibullPDF_of_pos hk hlam hx,
      TauCeti.Probability.weibullPDFReal_of_pos hk hlam hx]

/-- Pushforward of $\mathrm{Wei}(2, \sqrt{2}\sigma)$ under $w \mapsto \theta + w$ equals the
Lebesgue measure with density `gaussianPosDensity θ σ`. -/
theorem map_add_weibullMeasure_eq_withDensity (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.weibullMeasure 2 (√2 * σ)).map (fun w ↦ θ + w) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPosDensity θ σ x)) := by
  ext s hs
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hadd : Measurable (fun w : ℝ ↦ θ + w) := measurable_const.add measurable_id
  rw [Measure.map_apply hadd hs, TauCeti.Probability.weibullMeasure_def,
    withDensity_apply _ (hadd hs), withDensity_apply _ hs,
    ← lintegral_indicator (hadd hs), ← lintegral_indicator hs,
    ← MeasureTheory.lintegral_add_left_eq_self (μ := volume)
      (s.indicator (fun x ↦ ENNReal.ofReal (gaussianPosDensity θ σ x))) θ]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : θ + w ∈ s
  · rw [Set.indicator_of_mem (s := (fun w ↦ θ + w) ⁻¹' s) hw,
      Set.indicator_of_mem (s := s) hw, gaussianPosDensity_apply,
      add_sub_cancel_left, weibullPDF_eq_ofReal_of_pos (by norm_num) hlam]
  · rw [Set.indicator_of_notMem (s := (fun w ↦ θ + w) ⁻¹' s) hw,
      Set.indicator_of_notMem (s := s) hw]

/-- Pushforward of $\mathrm{Wei}(2, \sqrt{2}\sigma)$ under $w \mapsto \theta - w$ equals the
Lebesgue measure with density `gaussianNegDensity θ σ`. -/
theorem map_sub_weibullMeasure_eq_withDensity (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (TauCeti.Probability.weibullMeasure 2 (√2 * σ)).map (fun w ↦ θ - w) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianNegDensity θ σ x)) := by
  ext s hs
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hsub : Measurable (fun w : ℝ ↦ θ - w) := measurable_const.sub measurable_id
  rw [Measure.map_apply hsub hs, TauCeti.Probability.weibullMeasure_def,
    withDensity_apply _ (hsub hs), withDensity_apply _ hs,
    ← lintegral_indicator (hsub hs), ← lintegral_indicator hs,
    ← MeasureTheory.lintegral_sub_left_eq_self (μ := volume)
      (s.indicator (fun x ↦ ENNReal.ofReal (gaussianNegDensity θ σ x))) θ]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : θ - w ∈ s
  · rw [Set.indicator_of_mem (s := (fun w ↦ θ - w) ⁻¹' s) hw,
      Set.indicator_of_mem (s := s) hw, gaussianNegDensity_apply,
      sub_sub_cancel, weibullPDF_eq_ofReal_of_pos (by norm_num) hlam]
  · rw [Set.indicator_of_notMem (s := (fun w ↦ θ - w) ⁻¹' s) hw,
      Set.indicator_of_notMem (s := s) hw]

private lemma weibull_two_term {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) :
    TauCeti.Probability.weibullPDFReal 2 (√2 * σ) d =
      (d / σ ^ 2) * Real.exp (-d ^ 2 / (2 * σ ^ 2)) := by
  have hlam : 0 < √2 * σ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hσ
  have hsq : (√2 * σ) ^ 2 = 2 * σ ^ 2 := by
    calc (√2 * σ) ^ 2 = (√2) ^ 2 * σ ^ 2 := by ring
      _ = 2 * σ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  rw [TauCeti.Probability.weibullPDFReal_of_pos (by norm_num) hlam hd,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, div_pow, hsq]
  have h1 : (2 / (√2 * σ)) * (d / (√2 * σ)) = d / σ ^ 2 := by
    calc (2 / (√2 * σ)) * (d / (√2 * σ)) = 2 * d / (√2 * σ) ^ 2 := by ring
      _ = 2 * d / (2 * σ ^ 2) := by rw [hsq]
      _ = d / σ ^ 2 := by field_simp [ne_of_gt hσ]
  rw [h1, show -(d ^ 2 / (2 * σ ^ 2)) = -d ^ 2 / (2 * σ ^ 2) by ring]

/-- Explicit formula for
`gaussianWeakCoeff σ * (gaussianPosDensity θ σ x - gaussianNegDensity θ σ x)` for $\sigma > 0$. -/
theorem gaussianWeakCoeff_mul_sub (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianWeakCoeff σ * (gaussianPosDensity θ σ x - gaussianNegDensity θ σ x) =
      (√(2 * Real.pi * σ ^ 2))⁻¹ *
        (((x - θ) / σ ^ 2) * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) := by
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  rcases lt_trichotomy x θ with hlt | rfl | hgt
  · have hpos0 : gaussianPosDensity θ σ x = 0 :=
      TauCeti.Probability.weibullPDFReal_of_nonpos (sub_nonpos.mpr (le_of_lt hlt)) _ _
    rw [hpos0, gaussianNegDensity_apply, weibull_two_term hσ (sub_pos.mpr hlt),
      hsqrt, gaussianWeakCoeff_apply, show -(θ - x) ^ 2 = -(x - θ) ^ 2 by ring]
    ring
  · simp
  · have hneg0 : gaussianNegDensity θ σ x = 0 :=
      TauCeti.Probability.weibullPDFReal_of_nonpos (sub_nonpos.mpr (le_of_lt hgt)) _ _
    rw [hneg0, gaussianPosDensity_apply, weibull_two_term hσ (sub_pos.mpr hgt),
      hsqrt, gaussianWeakCoeff_apply]
    ring

/-- **Gaussian Weak Derivative Identity** (`main.tex`, Section 2.2, lines 292–308):
For $\sigma > 0$ and all $x \in \mathbb{R}$,
$\frac{\partial}{\partial \theta} \phi_{\theta,\sigma}(x) =
\frac{1}{\sqrt{2\pi}\sigma}\bigl(f^+(x; \theta) - f^-(x; \theta)\bigr)$. -/
theorem hasDerivAt_gaussianPDFReal (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    HasDerivAt (fun t ↦ gaussianPDFReal t (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x)
      (gaussianWeakCoeff σ * (gaussianPosDensity θ σ x - gaussianNegDensity θ σ x)) θ := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hσ)
  have hinner : HasDerivAt (fun t ↦ -(x - t) ^ 2 / (2 * σ ^ 2)) ((x - θ) / σ ^ 2) θ := by
    have hd1 : HasDerivAt (fun t ↦ x - t) (-1) θ := (hasDerivAt_id θ).const_sub x
    have hd2 : HasDerivAt (fun t ↦ (x - t) ^ 2) (2 * (x - θ) ^ 1 * (-1)) θ := hd1.pow 2
    have hd3 : HasDerivAt (fun t ↦ -(x - t) ^ 2 / (2 * σ ^ 2))
        (-(2 * (x - θ) ^ 1 * (-1)) / (2 * σ ^ 2)) θ := hd2.neg.div_const (2 * σ ^ 2)
    convert hd3 using 1
    field_simp [hσ2]
  have hexp : HasDerivAt (fun t ↦ Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)))
      (Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) * ((x - θ) / σ ^ 2)) θ := hinner.exp
  have hfull := hexp.const_mul (√(2 * Real.pi * σ ^ 2))⁻¹
  rw [gaussianWeakCoeff_mul_sub θ hσ x]
  have hfun : (fun t ↦ gaussianPDFReal t (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x) =
      fun t ↦ (√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - t) ^ 2 / (2 * σ ^ 2)) := by
    ext t
    exact congr_fun (gaussianPDFReal_def t (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) x
  rw [hfun]
  convert hfull using 1
  ring

/-- Gaussian positive-part likelihood ratio on $(\theta, \infty)$:
$f^+(x; \theta) / \phi_{\theta,\sigma}(x) = \sqrt{2\pi}(x - \theta) / \sigma$. -/
theorem gaussian_likelihoodRatio_pos (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : θ < x) :
    gaussianPosDensity θ σ x / gaussianPDFReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x =
      √(2 * Real.pi) * (x - θ) / σ := by
  rw [gaussianPosDensity_apply, weibull_two_term hσ (sub_pos.mpr hx),
    congr_fun (gaussianPDFReal_def θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) x]
  change ((x - θ) / σ ^ 2 * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) /
    ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  have hexp : Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hpi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hexp, hpi, ne_of_gt hσ]

/-- Gaussian negative-part likelihood ratio on $(-\infty, \theta)$:
$f^-(x; \theta) / \phi_{\theta,\sigma}(x) = \sqrt{2\pi}(\theta - x) / \sigma$. -/
theorem gaussian_likelihoodRatio_neg (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : x < θ) :
    gaussianNegDensity θ σ x / gaussianPDFReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x =
      √(2 * Real.pi) * (θ - x) / σ := by
  rw [gaussianNegDensity_apply, weibull_two_term hσ (sub_pos.mpr hx),
    congr_fun (gaussianPDFReal_def θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) x]
  change ((θ - x) / σ ^ 2 * Real.exp (-(θ - x) ^ 2 / (2 * σ ^ 2))) /
    ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) = _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ),
    show -(θ - x) ^ 2 = -(x - θ) ^ 2 by ring]
  have hexp : Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) ≠ 0 := Real.exp_ne_zero _
  have hpi : √(2 * Real.pi) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp [hexp, hpi, ne_of_gt hσ]

/-- Integral of the unnormalized Gaussian formula
$(\sqrt{2\pi}\sigma^2)^{-1} \exp(-(x - \theta)^2 / (2\sigma^2))$ equals $\sigma^{-1}$
for any $\theta \in \mathbb{R}$ and $\sigma > 0$. -/
theorem unnormalizedGaussianFormula_integral (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ x : ℝ, (√(2 * Real.pi) * σ ^ 2)⁻¹ *
      Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) = σ⁻¹ := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) ≠ 0 := fun h ↦
    pow_ne_zero 2 (ne_of_gt hσ) (congr_arg Subtype.val h)
  have h1 : ∫ x : ℝ, gaussianPDFReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x = 1 :=
    integral_gaussianPDFReal_eq_one θ hv
  have hsqrt : √(2 * Real.pi * σ ^ 2) = √(2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  have heq : (fun x : ℝ ↦ (√(2 * Real.pi) * σ ^ 2)⁻¹ *
      Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) =
      fun x : ℝ ↦ σ⁻¹ * gaussianPDFReal θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal) x := by
    ext x
    rw [congr_fun (gaussianPDFReal_def θ (⟨σ ^ 2, sq_nonneg σ⟩ : NNReal)) x]
    change (√(2 * Real.pi) * σ ^ 2)⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)) =
      σ⁻¹ * ((√(2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2)))
    rw [hsqrt, mul_inv, mul_inv, ← inv_pow]
    ring
  rw [heq, integral_const_mul, h1, mul_one]

/-- Counterexample backing `README.md` (`## Formalization Notes`): for any
$\theta \in \mathbb{R}$ and $\sigma > 0$ with $\sigma \ne 1$, the expression
$(\sqrt{2\pi}\sigma^2)^{-1} \exp(-(x - \theta)^2 / (2\sigma^2))$ fails to integrate to $1$. -/
theorem unnormalizedGaussianFormula_integral_ne_one_of_ne_one (θ : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) :
    (∫ x : ℝ, (√(2 * Real.pi) * σ ^ 2)⁻¹ *
      Real.exp (-(x - θ) ^ 2 / (2 * σ ^ 2))) ≠ 1 := by
  rw [unnormalizedGaussianFormula_integral θ hσ]
  exact inv_ne_one.mpr hσ1

/-- Specialized counterexample at $\theta = 0, \sigma = 2$ (yielding integral $1/2 \ne 1$). -/
theorem unnormalizedGaussianFormula_integral_ne_one :
    (∫ x : ℝ, (√(2 * Real.pi) * (2 : ℝ) ^ 2)⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * (2 : ℝ) ^ 2))) ≠ 1 :=
  unnormalizedGaussianFormula_integral_ne_one_of_ne_one 0 (by norm_num) (by norm_num)

end GaussianExample

section GammaAndExponentialExamples

/-- Normalizing coefficient $c(\theta) = \alpha / \theta$ for the weak derivative decomposition
of $\mathrm{Gamma}(\alpha, \theta)$ with respect to the scale parameter $\theta > 0$. -/
noncomputable def gammaWeakCoeff (α θ : ℝ) : ℝ :=
  α / θ

lemma gammaWeakCoeff_def : gammaWeakCoeff = fun α θ ↦ α / θ := rfl

@[simp]
lemma gammaWeakCoeff_apply (α θ : ℝ) : gammaWeakCoeff α θ = α / θ := rfl

/-- Positive-part density $f^+(x; \theta) = \mathrm{gammaPDFReal}(\alpha + 1, \theta^{-1}, x)$
corresponding to $X^+ \sim \mathrm{Gamma}(\alpha + 1, \theta)$. -/
noncomputable def gammaPosDensity (α θ x : ℝ) : ℝ :=
  gammaPDFReal (α + 1) θ⁻¹ x

lemma gammaPosDensity_def :
    gammaPosDensity = fun α θ x ↦ gammaPDFReal (α + 1) θ⁻¹ x := rfl

@[simp]
lemma gammaPosDensity_apply (α θ x : ℝ) :
    gammaPosDensity α θ x = gammaPDFReal (α + 1) θ⁻¹ x := rfl

/-- Negative-part density $f^-(x; \theta) = \mathrm{gammaPDFReal}(\alpha, \theta^{-1}, x)$
corresponding to $X^- \sim \mathrm{Gamma}(\alpha, \theta)$. -/
noncomputable def gammaNegDensity (α θ x : ℝ) : ℝ :=
  gammaPDFReal α θ⁻¹ x

lemma gammaNegDensity_def :
    gammaNegDensity = fun α θ x ↦ gammaPDFReal α θ⁻¹ x := rfl

@[simp]
lemma gammaNegDensity_apply (α θ x : ℝ) :
    gammaNegDensity α θ x = gammaPDFReal α θ⁻¹ x := rfl

/-- Nonnegativity of `gammaPosDensity`. -/
theorem gammaPosDensity_nonneg {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ gammaPosDensity α θ x :=
  gammaPDFReal_nonneg (by linarith) (inv_pos.mpr hθ) x

/-- Nonnegativity of `gammaNegDensity`. -/
theorem gammaNegDensity_nonneg {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ gammaNegDensity α θ x :=
  gammaPDFReal_nonneg hα (inv_pos.mpr hθ) x

private lemma gammaPDFReal_of_pos {a r x : ℝ} (hx : 0 < x) :
    gammaPDFReal a r x = r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-(r * x)) := by
  rw [gammaPDFReal]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (le_of_lt hx))

private lemma gammaPDFReal_of_neg {a r x : ℝ} (hx : x < 0) :
    gammaPDFReal a r x = 0 := by
  rw [gammaPDFReal]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hx h)

private lemma integral_gammaPDFReal_eq_one {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫ x, gammaPDFReal a r x = 1 := by
  have h1 : ∫⁻ x, gammaPDF a r x = 1 := lintegral_gammaPDF_eq_one ha hr
  have hnonneg : ∀ x, 0 ≤ gammaPDFReal a r x := gammaPDFReal_nonneg ha hr
  have hof_eq : ∀ x, gammaPDF a r x = ENNReal.ofReal (gammaPDFReal a r x) := fun x ↦ by
    rw [gammaPDF_eq, gammaPDFReal]
  have hint : Integrable (gammaPDFReal a r) := by
    refine ⟨(stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable, ?_⟩
    simp only [hasFiniteIntegral_iff_eNorm, Real.eNorm_eq_ofReal_abs]
    have habs : (fun x ↦ ENNReal.ofReal |gammaPDFReal a r x|) = gammaPDF a r := by
      ext x
      rw [abs_of_nonneg (hnonneg x), hof_eq x]
    rw [habs, h1]
    exact ENNReal.one_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnonneg)
  simp only [← hof_eq, h1] at hof
  exact ENNReal.ofReal_eq_one.mp hof

/-- Total integral of `gammaPosDensity α θ` equals $1$ for $\alpha, \theta > 0$. -/
theorem integral_gammaPosDensity {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ x, gammaPosDensity α θ x = 1 := by
  simp only [gammaPosDensity_apply]
  exact integral_gammaPDFReal_eq_one (by linarith) (inv_pos.mpr hθ)

/-- Total integral of `gammaNegDensity α θ` equals $1$ for $\alpha, \theta > 0$. -/
theorem integral_gammaNegDensity {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) :
    ∫ x, gammaNegDensity α θ x = 1 := by
  simp only [gammaNegDensity_apply]
  exact integral_gammaPDFReal_eq_one hα (inv_pos.mpr hθ)

/-- **Gamma Weak Derivative Identity** (`main.tex`, Section 2.2, lines 309–335):
For shape $\alpha > 0$, scale $\theta > 0$, and $x \ne 0$,
$\frac{\partial}{\partial \theta} f_{\theta,\alpha}(x) =
\frac{\alpha}{\theta}\bigl(f_{\theta,\alpha+1}(x) - f_{\theta,\alpha}(x)\bigr)$. -/
theorem hasDerivAt_gammaPDFReal {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ gammaPDFReal α t⁻¹ x)
      (gammaWeakCoeff α θ * (gammaPosDensity α θ x - gammaNegDensity α θ x)) θ := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hfun : (fun t ↦ gammaPDFReal α t⁻¹ x) = fun _ ↦ 0 :=
    funext fun _ ↦ gammaPDFReal_of_neg hneg
    rw [hfun, gammaPosDensity_apply, gammaNegDensity_apply,
      gammaPDFReal_of_neg hneg, gammaPDFReal_of_neg hneg, sub_self, mul_zero]
    exact hasDerivAt_const θ 0
  · have hθ_ne : θ ≠ 0 := ne_of_gt hθ
    have hΓ : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
    have hΓ1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one (ne_of_gt hα)
    have hd_rpow : HasDerivAt (fun t ↦ t⁻¹ ^ α) (-α * θ⁻¹ ^ (α + 1)) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ_ne
      have h2 := h1.rpow_const (p := α) (Or.inl (inv_ne_zero hθ_ne))
      convert h2 using 1
      have hpow : θ⁻¹ ^ (α + 1) = θ⁻¹ ^ α * θ⁻¹ := Real.rpow_add_one (inv_ne_zero hθ_ne) α
      have hpow2 : θ⁻¹ ^ α = θ⁻¹ ^ (α - 1) * θ⁻¹ := by
        simpa using Real.rpow_add_one (inv_ne_zero hθ_ne) (α - 1)
      rw [hpow, hpow2]
      field_simp [hθ_ne]
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (-(t⁻¹ * x)))
        (Real.exp (-(θ⁻¹ * x)) * (x * (θ ^ 2)⁻¹)) θ := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(θ ^ 2)⁻¹) θ := hasDerivAt_inv hθ_ne
      have h2 : HasDerivAt (fun t : ℝ ↦ -(t⁻¹ * x)) (x * (θ ^ 2)⁻¹) θ := by
        convert (h1.mul_const x).neg using 1
        ring
      exact h2.exp
    have hprod := (hd_rpow.div_const (Real.Gamma α) |>.mul_const (x ^ (α - 1))).mul hd_exp
    have hfun_eq : (fun t ↦ gammaPDFReal α t⁻¹ x) =
        fun t ↦ t⁻¹ ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(t⁻¹ * x)) :=
      funext fun _ ↦ gammaPDFReal_of_pos hpos
    rw [hfun_eq]
    convert hprod using 1
    rw [gammaWeakCoeff_apply, gammaPosDensity_apply, gammaNegDensity_apply,
      gammaPDFReal_of_pos hpos, gammaPDFReal_of_pos hpos, hΓ1, add_sub_cancel_right]
    have hpow_θ : θ⁻¹ ^ (α + 1) = θ⁻¹ ^ α * θ⁻¹ := Real.rpow_add_one (inv_ne_zero hθ_ne) α
    have hpow_x : x ^ α = x ^ (α - 1) * x := by
      simpa using Real.rpow_add_one (ne_of_gt hpos) (α - 1)
    rw [hpow_θ, hpow_x]
    field_simp [hθ_ne, hΓ, ne_of_gt hα]
    ring

/-- Gamma positive-part likelihood ratio on $(0, \infty)$:
$f^+(x; \theta) / f(x; \theta) = x / (\alpha \theta)$. -/
theorem gamma_likelihoodRatio_pos {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hx : 0 < x) :
    gammaPosDensity α θ x / gammaPDFReal α θ⁻¹ x = x / (α * θ) := by
  have hθ_ne : θ ≠ 0 := ne_of_gt hθ
  have hΓ : Real.Gamma α ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have hΓ1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one (ne_of_gt hα)
  have hpow_θ : θ⁻¹ ^ (α + 1) = θ⁻¹ ^ α * θ⁻¹ := Real.rpow_add_one (inv_ne_zero hθ_ne) α
  have hpow_x : x ^ α = x ^ (α - 1) * x := by
    simpa using Real.rpow_add_one (ne_of_gt hx) (α - 1)
  rw [gammaPosDensity_apply, gammaPDFReal_of_pos hx, gammaPDFReal_of_pos hx,
    hΓ1, add_sub_cancel_right, hpow_θ, hpow_x]
  have hf_ne : θ⁻¹ ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(θ⁻¹ * x)) ≠ 0 := by positivity
  field_simp [hf_ne, hθ_ne, hΓ, ne_of_gt hα]

/-- Gamma negative-part likelihood ratio on $(0, \infty)$:
$f^-(x; \theta) / f(x; \theta) = 1$. -/
theorem gamma_likelihoodRatio_neg {α θ x : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hx : 0 < x) :
    gammaNegDensity α θ x / gammaPDFReal α θ⁻¹ x = 1 := by
  have hf_pos : 0 < gammaPDFReal α θ⁻¹ x := gammaPDFReal_pos hα (inv_pos.mpr hθ) hx
  rw [gammaNegDensity_apply, div_self (ne_of_gt hf_pos)]

/-- Normalizing coefficient $c(\theta) = \theta^{-1}$ for the weak derivative decomposition
of $\mathrm{Exp}(\theta)$ with respect to the mean $\theta > 0$. -/
noncomputable def expWeakCoeff (θ : ℝ) : ℝ :=
  θ⁻¹

lemma expWeakCoeff_def : expWeakCoeff = fun θ ↦ θ⁻¹ := rfl

@[simp]
lemma expWeakCoeff_apply (θ : ℝ) : expWeakCoeff θ = θ⁻¹ := rfl

/-- Positive-part density $f^+(x; \theta) = \mathrm{gammaPDFReal}(2, \theta^{-1}, x)$
corresponding to $X^+ \sim \mathrm{Erlang}(2, \theta)$. -/
noncomputable def expPosDensity (θ x : ℝ) : ℝ :=
  gammaPDFReal 2 θ⁻¹ x

lemma expPosDensity_def : expPosDensity = fun θ x ↦ gammaPDFReal 2 θ⁻¹ x := rfl

@[simp]
lemma expPosDensity_apply (θ x : ℝ) : expPosDensity θ x = gammaPDFReal 2 θ⁻¹ x := rfl

/-- Negative-part density $f^-(x; \theta) = \mathrm{exponentialPDFReal}(\theta^{-1}, x)$
corresponding to $X^- \sim \mathrm{Exp}(\theta)$. -/
noncomputable def expNegDensity (θ x : ℝ) : ℝ :=
  exponentialPDFReal θ⁻¹ x

lemma expNegDensity_def : expNegDensity = fun θ x ↦ exponentialPDFReal θ⁻¹ x := rfl

@[simp]
lemma expNegDensity_apply (θ x : ℝ) : expNegDensity θ x = exponentialPDFReal θ⁻¹ x := rfl

private lemma exponentialPDFReal_eq_gammaPDFReal_one (θ x : ℝ) :
    exponentialPDFReal θ⁻¹ x = gammaPDFReal 1 θ⁻¹ x := by
  rw [exponentialPDFReal, gammaPDFReal]

/-- Total integral of `expPosDensity θ` equals $1$ for $\theta > 0$. -/
theorem integral_expPosDensity {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, expPosDensity θ x = 1 := by
  simp only [expPosDensity_apply]
  exact integral_gammaPDFReal_eq_one (by norm_num) (inv_pos.mpr hθ)

/-- Total integral of `expNegDensity θ` equals $1$ for $\theta > 0$. -/
theorem integral_expNegDensity {θ : ℝ} (hθ : 0 < θ) :
    ∫ x, expNegDensity θ x = 1 := by
  have heq : expNegDensity θ = gammaPDFReal 1 θ⁻¹ := by
    ext x
    rw [expNegDensity_apply, exponentialPDFReal_eq_gammaPDFReal_one]
  rw [heq]
  exact integral_gammaPDFReal_eq_one zero_lt_one (inv_pos.mpr hθ)

/-- **Exponential Weak Derivative Identity** (`main.tex`, Section 2.2, lines 336–358):
For mean $\theta > 0$ and $x \ne 0$,
$\frac{\partial}{\partial \theta} f_\theta(x) =
\frac{1}{\theta}\bigl(f_{\mathrm{Erlang}(2,\theta)}(x) - f_\theta(x)\bigr)$. -/
theorem hasDerivAt_exponentialPDFReal {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t ↦ exponentialPDFReal t⁻¹ x)
      (expWeakCoeff θ * (expPosDensity θ x - expNegDensity θ x)) θ := by
  have h := hasDerivAt_gammaPDFReal zero_lt_one hθ hx
  have hfun : (fun t ↦ gammaPDFReal 1 t⁻¹ x) = (fun t ↦ exponentialPDFReal t⁻¹ x) := by
    ext t
    exact (exponentialPDFReal_eq_gammaPDFReal_one t x).symm
  rw [hfun] at h
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  simpa [expWeakCoeff_apply, expPosDensity_apply, expNegDensity_apply, gammaWeakCoeff_apply,
    gammaPosDensity_apply, gammaNegDensity_apply, exponentialPDFReal_eq_gammaPDFReal_one,
    h2] using h

/-- Exponential positive-part likelihood ratio on $(0, \infty)$:
$f^+(x; \theta) / f(x; \theta) = x / \theta$. -/
theorem exp_likelihoodRatio_pos {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    expPosDensity θ x / exponentialPDFReal θ⁻¹ x = x / θ := by
  rw [exponentialPDFReal_eq_gammaPDFReal_one]
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  simpa [expPosDensity_apply, gammaPosDensity_apply, h2] using
    gamma_likelihoodRatio_pos zero_lt_one hθ hx

/-- Exponential negative-part likelihood ratio on $(0, \infty)$:
$f^-(x; \theta) / f(x; \theta) = 1$. -/
theorem exp_likelihoodRatio_neg {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    expNegDensity θ x / exponentialPDFReal θ⁻¹ x = 1 := by
  have hf_pos : 0 < exponentialPDFReal θ⁻¹ x := exponentialPDFReal_pos (inv_pos.mpr hθ) hx
  rw [expNegDensity_apply, div_self (ne_of_gt hf_pos)]

end GammaAndExponentialExamples

end Papers.arxiv_2209_13184
