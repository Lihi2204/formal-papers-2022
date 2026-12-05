module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayanne A. Luke, Anthony J. Kearsley, Paul
   N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic
   settings with more than two classes", arXiv:2210.02366 (v1),
   https://arxiv.org/abs/2210.02366v1, DOI: https://doi.org/10.1016/j.mbs.2023.108982. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Burr
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2210_02366.Defs
public import TauCeti.Probability.Distributions.Gumbel.PDF
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Parametric Probability Models, Transformations, and Data Censoring

Formalization of the measurement transformations, one- and two-dimensional parametric probability
density and characteristic-function models, left/right data censoring likelihoods and Dirac-mixture
probability measures, and a concrete three-class diagnostic instantiation from Sections 3 and 3.1
and Appendices B, C, and D of Luke, Kearsley, and Patrone (`arXiv:2210.02366`).

## Main declarations

- `logScaleTransform`, `invLogScaleTransform`, `strictMonoOn_logScaleTransform`,
  `leftInvOn_invLogScaleTransform`, `rightInvOn_invLogScaleTransform`, `logScaleTransform_zero`:
  base-2 logarithmic measurement scale transformation and its inverse.
- `mfiToLog10NgMl`, `strictMono_mfiToLog10NgMl`, `continuous_mfiToLog10NgMl`: piecewise-linear MFI
  to `\log_{10}(\mathrm{ng/mL})` conversion formula.
- `burrXIIPDF`, `burrXIIPDF_eq_formula`, `burrXIIPDF_of_nonpos`, `burrXIIPDF_nonneg`,
  `measurable_burrXIIPDF`, `integral_burrXIIPDF_eq_one`, `integrable_burrXIIPDF`:
  three-parameter Burr Type XII probability density wired to `ProbabilityTheory.burrPDFReal`.
- `stableCharFun`, `stableCharFun_zero`, `norm_stableCharFun`, `stableCharFun_neg`:
  characteristic function of the stable distribution, its modulus, and Hermitian symmetry.
- `extremeValuePDF`, `extremeValuePDF_eq_formula`, `extremeValuePDF_pos`, `extremeValuePDF_nonneg`,
  `measurable_extremeValuePDF`, `integral_extremeValuePDF_eq_one`, `integrable_extremeValuePDF`:
  extreme-value probability density wired to `TauCeti.Probability.gumbelPDFReal`.
- `tailProbUpper`, `tailProbLower`, `censoredLikelihood`, `censoredMeasure`,
  `censoredMeasure_univ_eq_one`, `isProbabilityMeasure_censoredMeasure`,
  `censoredMeasure_eq_map_clamp`: censored tail probabilities, likelihood, mixed continuous-Dirac
  probability measure, and pushforward equivalence under interval clamping.
- `diagCoordZ`, `diagCoordW`, `diagCoordZeta`, `diagCoord_norm_sq`, `hybridGammaNormalPDF`,
  `hybridGammaNormalPDF_eq_gamma_mul_gaussian`, `integrableOn_hybridGammaNormalPDF`,
  `integral_hybridGammaNormalPDF_eq_one`, `hybridBetaNormalPDF`,
  `hybridBetaNormalPDF_eq_beta_mul_gaussian`, `integrableOn_hybridBetaNormalPDF`,
  `integral_hybridBetaNormalPDF_eq_one`, `hybridWeibullNormalPDF`,
  `hybridWeibullNormalPDF_eq_weibull_mul_gaussian`, `integrableOn_hybridWeibullNormalPDF`,
  `integral_hybridWeibullNormalPDF_eq_one`: 2D diagonal coordinate transformations, hybrid
  parametric factorizations, Bochner integrability, and exact unit-integral normalizations.
- `sarsCov2SamplePrevalence` and `threeClassExtremeValueFamily`: non-vacuous three-class
  diagnostic instantiation satisfying `IsPrevalence` and `IsClassDensityFamily`.

## Source correspondence

- `Multiclass_paper_arXiv.tex`, Section 3 (lines 323–328),
  Section 3.1 (lines 352–371), Table 1 (lines 405–407), Appendix B (lines 766–770),
  Appendix C (lines 778–796), and Appendix D (lines 807–833).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_02366

open MeasureTheory NNReal ENNReal

section Transformations

/-- Base-2 logarithmic measurement scale transformation `r = \log_2(\tilde{r} + 2) - 1`. -/
noncomputable def logScaleTransform (rTilde : ℝ) : ℝ :=
  Real.logb 2 (rTilde + 2) - 1

lemma logScaleTransform_def :
    logScaleTransform = fun rTilde ↦ Real.logb 2 (rTilde + 2) - 1 :=
  rfl

@[simp]
lemma logScaleTransform_apply (rTilde : ℝ) :
    logScaleTransform rTilde = Real.logb 2 (rTilde + 2) - 1 :=
  rfl

/-- Inverse logarithmic scale transformation `\tilde{r} = 2^{r + 1} - 2`. -/
noncomputable def invLogScaleTransform (r : ℝ) : ℝ :=
  (2 : ℝ) ^ (r + 1) - 2

lemma invLogScaleTransform_def :
    invLogScaleTransform = fun r ↦ (2 : ℝ) ^ (r + 1) - 2 :=
  rfl

@[simp]
lemma invLogScaleTransform_apply (r : ℝ) :
    invLogScaleTransform r = (2 : ℝ) ^ (r + 1) - 2 :=
  rfl

theorem logScaleTransform_zero : logScaleTransform 0 = 0 := by
  simp only [logScaleTransform_apply, zero_add]
  have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  linarith

theorem strictMonoOn_logScaleTransform :
    StrictMonoOn logScaleTransform (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [logScaleTransform_apply, sub_lt_sub_iff_right]
  exact Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < x + 2 by linarith [Set.mem_Ici.mp hx])
    (show (0 : ℝ) < y + 2 by linarith [Set.mem_Ici.mp hy])
    (by linarith)

theorem leftInvOn_invLogScaleTransform :
    Set.LeftInvOn invLogScaleTransform logScaleTransform (Set.Ici (0 : ℝ)) := by
  intro rTilde hr
  have hpos : 0 < rTilde + 2 := by linarith [Set.mem_Ici.mp hr]
  simp only [invLogScaleTransform_apply, logScaleTransform_apply, sub_add_cancel]
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hpos]
  ring

theorem rightInvOn_invLogScaleTransform :
    Set.RightInvOn invLogScaleTransform logScaleTransform (Set.Ici (0 : ℝ)) := by
  intro r _
  simp only [logScaleTransform_apply, invLogScaleTransform_apply, sub_add_cancel]
  rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  ring

/-- Piecewise-linear conversion from median fluorescence intensity (MFI) `f` to
`\log_{10}(m)` in `\mathrm{ng/mL}`: `A + B f + C \mathbb{I}_{f > D}(f - D)`. -/
noncomputable def mfiToLog10NgMl (f : ℝ) : ℝ :=
  0.221738 + 1.751889e-7 * f +
    (Set.Ioi (9.19031e6 : ℝ)).indicator (fun x ↦ 5.416675e-7 * (x - 9.19031e6)) f

lemma mfiToLog10NgMl_def :
    mfiToLog10NgMl = fun f ↦
      0.221738 + 1.751889e-7 * f +
        (Set.Ioi (9.19031e6 : ℝ)).indicator (fun x ↦ 5.416675e-7 * (x - 9.19031e6)) f :=
  rfl

@[simp]
lemma mfiToLog10NgMl_apply (f : ℝ) :
    mfiToLog10NgMl f = 0.221738 + 1.751889e-7 * f +
      (Set.Ioi (9.19031e6 : ℝ)).indicator (fun x ↦ 5.416675e-7 * (x - 9.19031e6)) f :=
  rfl

private lemma mfiToLog10NgMl_eq_max (f : ℝ) :
    mfiToLog10NgMl f =
      0.221738 + 1.751889e-7 * f + 5.416675e-7 * max 0 (f - 9.19031e6) := by
  rw [mfiToLog10NgMl_apply]
  by_cases hf : 9.19031e6 < f
  · have hmem : f ∈ Set.Ioi (9.19031e6 : ℝ) := hf
    rw [Set.indicator_of_mem hmem, max_eq_right (by linarith)]
  · have hnmem : f ∉ Set.Ioi (9.19031e6 : ℝ) := hf
    rw [Set.indicator_of_notMem hnmem, max_eq_left (by linarith), mul_zero]

theorem continuous_mfiToLog10NgMl : Continuous mfiToLog10NgMl := by
  have hfn : mfiToLog10NgMl = fun f ↦
      0.221738 + 1.751889e-7 * f + 5.416675e-7 * max 0 (f - 9.19031e6) :=
    funext mfiToLog10NgMl_eq_max
  rw [hfn]
  fun_prop

theorem strictMono_mfiToLog10NgMl : StrictMono mfiToLog10NgMl := by
  intro f₁ f₂ hf
  rw [mfiToLog10NgMl_eq_max, mfiToLog10NgMl_eq_max]
  have hmax : max (0 : ℝ) (f₁ - 9.19031e6) ≤ max 0 (f₂ - 9.19031e6) :=
    max_le_max_left 0 (by linarith)
  linarith

end Transformations

section OneDimensionalModels

/-- Three-parameter Burr Type XII probability density function
`N(r) = (c k / \lambda) (r / \lambda)^{c - 1} [1 + (r / \lambda)^c]^{-k - 1}` for `r > 0`,
wired to `ProbabilityTheory.burrPDFReal k c lam r`. -/
noncomputable def burrXIIPDF (c k lam r : ℝ) : ℝ :=
  ProbabilityTheory.burrPDFReal k c lam r

lemma burrXIIPDF_def (c k lam : ℝ) :
    burrXIIPDF c k lam = fun r ↦ ProbabilityTheory.burrPDFReal k c lam r :=
  rfl

@[simp]
lemma burrXIIPDF_apply (c k lam r : ℝ) :
    burrXIIPDF c k lam r = ProbabilityTheory.burrPDFReal k c lam r :=
  rfl

theorem burrXIIPDF_eq_formula {c k lam r : ℝ} (hc : 0 < c) (hk : 0 < k) (hlam : 0 < lam)
    (hr : 0 < r) :
    burrXIIPDF c k lam r =
      (c * k / lam) * (r / lam) ^ (c - 1) * (1 + (r / lam) ^ c) ^ (-k - 1) := by
  rw [burrXIIPDF_apply, ProbabilityTheory.burrPDFReal_of_pos hk hc hlam hr]
  have h1 : k * c = c * k := mul_comm k c
  have h2 : -(k + 1) = -k - 1 := by ring
  rw [h1, h2]

theorem burrXIIPDF_of_nonpos {r : ℝ} (hr : r ≤ 0) (c k lam : ℝ) :
    burrXIIPDF c k lam r = 0 :=
  ProbabilityTheory.burrPDFReal_of_nonpos hr k c lam

theorem burrXIIPDF_nonneg {c k lam : ℝ} (hc : 0 < c) (hk : 0 < k) (hlam : 0 < lam) (r : ℝ) :
    0 ≤ burrXIIPDF c k lam r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [burrXIIPDF_of_nonpos hr]
  · rw [burrXIIPDF_eq_formula hc hk hlam hr]
    have h1 : 0 ≤ (r / lam) ^ (c - 1) := Real.rpow_nonneg (div_nonneg hr.le hlam.le) _
    have h2 : 0 ≤ (1 + (r / lam) ^ c) ^ (-k - 1) := Real.rpow_nonneg (by positivity) _
    positivity

theorem measurable_burrXIIPDF (c k lam : ℝ) : Measurable (burrXIIPDF c k lam) :=
  ProbabilityTheory.measurable_burrPDFReal k c lam

theorem integral_burrXIIPDF_eq_one {c k lam : ℝ} (hc : 0 < c) (hk : 0 < k) (hlam : 0 < lam) :
    ∫ r, burrXIIPDF c k lam r = 1 :=
  ProbabilityTheory.integral_burrPDFReal hk hc hlam

theorem integrable_burrXIIPDF {c k lam : ℝ} (hc : 0 < c) (hk : 0 < k) (hlam : 0 < lam) :
    Integrable (burrXIIPDF c k lam) volume :=
  Integrable.of_integral_ne_zero
    (by rw [integral_burrXIIPDF_eq_one hc hk hlam]; exact one_ne_zero)

/-- Characteristic function `\phi(r)` of the stable distribution modeling the previously
infected class. -/
noncomputable def stableCharFun (alpha beta gamma delta r : ℝ) : ℂ :=
  Complex.exp
    (Complex.I * (r * delta : ℝ) -
      ((|gamma * r| ^ alpha : ℝ) : ℂ) *
        (1 + (2 * Complex.I / Real.pi) * (beta * Real.sign r * Real.log (gamma * r) : ℝ)))

lemma stableCharFun_def (alpha beta gamma delta : ℝ) :
    stableCharFun alpha beta gamma delta = fun r ↦
      Complex.exp
        (Complex.I * (r * delta : ℝ) -
          ((|gamma * r| ^ alpha : ℝ) : ℂ) *
            (1 + (2 * Complex.I / Real.pi) * (beta * Real.sign r * Real.log (gamma * r) : ℝ))) :=
  rfl

@[simp]
lemma stableCharFun_apply (alpha beta gamma delta r : ℝ) :
    stableCharFun alpha beta gamma delta r =
      Complex.exp
        (Complex.I * (r * delta : ℝ) -
          ((|gamma * r| ^ alpha : ℝ) : ℂ) *
            (1 + (2 * Complex.I / Real.pi) * (beta * Real.sign r * Real.log (gamma * r) : ℝ))) :=
  rfl

theorem stableCharFun_zero {alpha : ℝ} (halpha : 0 < alpha) (beta gamma delta : ℝ) :
    stableCharFun alpha beta gamma delta 0 = 1 := by
  simp [stableCharFun_apply, Real.zero_rpow halpha.ne']

theorem norm_stableCharFun (alpha beta gamma delta r : ℝ) :
    ‖stableCharFun alpha beta gamma delta r‖ = Real.exp (-|gamma * r| ^ alpha) := by
  rw [stableCharFun_apply, Complex.norm_exp]
  congr 1
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, zero_sub, Complex.add_re,
    Complex.one_re, Complex.div_ofReal_re, Complex.re_ofNat, Complex.im_ofNat]
  ring

theorem stableCharFun_neg (alpha beta gamma delta r : ℝ) :
    stableCharFun alpha beta gamma delta (-r) =
      star (stableCharFun alpha beta gamma delta r) := by
  rw [stableCharFun_apply, stableCharFun_apply]
  change Complex.exp _ = starRingEnd ℂ (Complex.exp _)
  rw [← Complex.exp_conj]
  congr 1
  have habs : |gamma * -r| = |gamma * r| := by rw [mul_neg, abs_neg]
  have hlog : Real.log (gamma * -r) = Real.log (gamma * r) := by
    rw [mul_neg, Real.log_neg_eq_log]
  rw [habs, hlog, Real.sign_neg]
  simp only [map_sub, map_mul, map_add, map_one, map_div₀, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal]
  push_cast
  ring

/-- Extreme-value probability density function
`V(r) = \sigma^{-1} \exp((r - \mu)/\sigma) \exp(-\exp((r - \mu)/\sigma))`,
wired to `TauCeti.Probability.gumbelPDFReal (-mu) sigma (-r)`. -/
noncomputable def extremeValuePDF (mu sigma r : ℝ) : ℝ :=
  TauCeti.Probability.gumbelPDFReal (-mu) sigma (-r)

lemma extremeValuePDF_def (mu sigma : ℝ) :
    extremeValuePDF mu sigma = fun r ↦ TauCeti.Probability.gumbelPDFReal (-mu) sigma (-r) :=
  rfl

@[simp]
lemma extremeValuePDF_apply (mu sigma r : ℝ) :
    extremeValuePDF mu sigma r = TauCeti.Probability.gumbelPDFReal (-mu) sigma (-r) :=
  rfl

theorem extremeValuePDF_eq_formula {mu sigma : ℝ} (hsigma : 0 < sigma) (r : ℝ) :
    extremeValuePDF mu sigma r =
      (1 / sigma) * Real.exp ((r - mu) / sigma) * Real.exp (-Real.exp ((r - mu) / sigma)) := by
  rw [extremeValuePDF_apply, TauCeti.Probability.gumbelPDFReal_of_pos hsigma]
  have harg : -((-r - -mu) / sigma) = (r - mu) / sigma := by ring
  rw [harg]
  ring

theorem extremeValuePDF_pos {mu sigma : ℝ} (hsigma : 0 < sigma) (r : ℝ) :
    0 < extremeValuePDF mu sigma r :=
  TauCeti.Probability.gumbelPDFReal_pos hsigma (-mu) (-r)

theorem extremeValuePDF_nonneg {mu sigma : ℝ} (hsigma : 0 < sigma) (r : ℝ) :
    0 ≤ extremeValuePDF mu sigma r :=
  (extremeValuePDF_pos hsigma r).le

theorem measurable_extremeValuePDF (mu sigma : ℝ) : Measurable (extremeValuePDF mu sigma) :=
  (TauCeti.Probability.measurable_gumbelPDFReal (-mu) sigma).comp measurable_neg

theorem integral_extremeValuePDF_eq_one (mu : ℝ) {sigma : ℝ} (hsigma : 0 < sigma) :
    ∫ r, extremeValuePDF mu sigma r = 1 := by
  have h := Measure.integral_comp_mul_left
    (TauCeti.Probability.gumbelPDFReal (-mu) sigma) (-1 : ℝ)
  simpa [extremeValuePDF_def,
    TauCeti.Probability.integral_gumbelPDFReal_eq_one hsigma (-mu)] using h

theorem integrable_extremeValuePDF (mu : ℝ) {sigma : ℝ} (hsigma : 0 < sigma) :
    Integrable (extremeValuePDF mu sigma) volume :=
  Integrable.of_integral_ne_zero
    (by rw [integral_extremeValuePDF_eq_one mu hsigma]; exact one_ne_zero)

end OneDimensionalModels

section DataCensoring

/-- Upper tail censoring probability `p_{\max} = \int_{x_{\max}}^{\infty} f(x)\,dx`. -/
noncomputable def tailProbUpper (f : ℝ → ℝ) (xmax : ℝ) : ℝ :=
  ∫ x in Set.Ioi xmax, f x

lemma tailProbUpper_def (f : ℝ → ℝ) (xmax : ℝ) :
    tailProbUpper f xmax = ∫ x in Set.Ioi xmax, f x :=
  rfl

@[simp]
lemma tailProbUpper_apply (f : ℝ → ℝ) (xmax : ℝ) :
    tailProbUpper f xmax = ∫ x in Set.Ioi xmax, f x :=
  rfl

/-- Lower tail censoring probability `p_{\min} = \int_{-\infty}^{x_{\min}} f(x)\,dx`. -/
noncomputable def tailProbLower (f : ℝ → ℝ) (xmin : ℝ) : ℝ :=
  ∫ x in Set.Iic xmin, f x

lemma tailProbLower_def (f : ℝ → ℝ) (xmin : ℝ) :
    tailProbLower f xmin = ∫ x in Set.Iic xmin, f x :=
  rfl

@[simp]
lemma tailProbLower_apply (f : ℝ → ℝ) (xmin : ℝ) :
    tailProbLower f xmin = ∫ x in Set.Iic xmin, f x :=
  rfl

/-- Censored likelihood function `L(x)` with point masses `p_{\min}` at `x_{\min}`,
`p_{\max}` at `x_{\max}`, density `f(x)` on `(x_{\min}, x_{\max})`, and `0` outside. -/
noncomputable def censoredLikelihood (f : ℝ → ℝ) (xmin xmax x : ℝ) : ℝ :=
  if x = xmin then tailProbLower f xmin
  else if x = xmax then tailProbUpper f xmax
  else if xmin < x ∧ x < xmax then f x
  else 0

lemma censoredLikelihood_def (f : ℝ → ℝ) (xmin xmax : ℝ) :
    censoredLikelihood f xmin xmax = fun x ↦
      if x = xmin then tailProbLower f xmin
      else if x = xmax then tailProbUpper f xmax
      else if xmin < x ∧ x < xmax then f x
      else 0 :=
  rfl

@[simp]
lemma censoredLikelihood_apply (f : ℝ → ℝ) (xmin xmax x : ℝ) :
    censoredLikelihood f xmin xmax x =
      if x = xmin then tailProbLower f xmin
      else if x = xmax then tailProbUpper f xmax
      else if xmin < x ∧ x < xmax then f x
      else 0 :=
  rfl

/-- Censored measurement distribution `\hat{f}(x)\,dx` modeled as the continuous density `f`
restricted to `(x_{\min}, x_{\max})` plus point masses `p_{\min} \delta_{x_{\min}}` and
`p_{\max} \delta_{x_{\max}}`. -/
noncomputable def censoredMeasure (f : ℝ → ℝ) (xmin xmax : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo xmin xmax)).withDensity (fun x ↦ ENNReal.ofReal (f x)) +
    ENNReal.ofReal (tailProbLower f xmin) • Measure.dirac xmin +
    ENNReal.ofReal (tailProbUpper f xmax) • Measure.dirac xmax

lemma censoredMeasure_def (f : ℝ → ℝ) (xmin xmax : ℝ) :
    censoredMeasure f xmin xmax =
      (volume.restrict (Set.Ioo xmin xmax)).withDensity (fun x ↦ ENNReal.ofReal (f x)) +
        ENNReal.ofReal (tailProbLower f xmin) • Measure.dirac xmin +
        ENNReal.ofReal (tailProbUpper f xmax) • Measure.dirac xmax :=
  rfl

theorem censoredMeasure_univ_eq_one {f : ℝ → ℝ} {xmin xmax : ℝ} (hxmin : xmin < xmax)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    censoredMeasure f xmin xmax Set.univ = 1 := by
  rw [censoredMeasure_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, mul_one]
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
    (Filter.Eventually.of_forall hf_nonneg)]
  have h1 : 0 ≤ ∫ x in Set.Ioo xmin xmax, f x :=
    MeasureTheory.integral_nonneg hf_nonneg
  have h2 : 0 ≤ tailProbLower f xmin :=
    MeasureTheory.integral_nonneg hf_nonneg
  have h3 : 0 ≤ tailProbUpper f xmax :=
    MeasureTheory.integral_nonneg hf_nonneg
  rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3]
  have hunion₁ : Set.Iic xmin ∪ Set.Ioo xmin xmax = Set.Iio xmax := by
    ext x
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro (hx | ⟨_, hx⟩) <;> linarith
    · intro hx
      rcases le_or_gt x xmin with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hx⟩
  have hdisj₁ : Disjoint (Set.Iic xmin) (Set.Ioo xmin xmax) := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Set.mem_Iic, Set.mem_Ioo] at hx1 hx2
    linarith
  have hint₁ :
      (∫ x in Set.Iic xmin, f x) + (∫ x in Set.Ioo xmin xmax, f x) =
      ∫ x in Set.Iio xmax, f x := by
    rw [← MeasureTheory.setIntegral_union hdisj₁ measurableSet_Ioo
      hf_int.integrableOn hf_int.integrableOn, hunion₁]
  have hunion₂ : Set.Iio xmax ∪ Set.Ioi xmax = ({xmax} : Set ℝ)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact ne_iff_lt_or_gt.symm
  have hdisj₂ : Disjoint (Set.Iio xmax) (Set.Ioi xmax) := by
    refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [Set.mem_Iio, Set.mem_Ioi] at hx1 hx2
    linarith
  have hint₂ :
      (∫ x in Set.Iio xmax, f x) + (∫ x in Set.Ioi xmax, f x) =
      ∫ x in ({xmax} : Set ℝ)ᶜ, f x := by
    rw [← MeasureTheory.setIntegral_union hdisj₂ measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, hunion₂]
  have hae : (({xmax} : Set ℝ)ᶜ : Set ℝ) =ᵐ[volume] Set.univ := by
    rw [ae_eq_univ]
    simp
  have hint₃ : ∫ x in ({xmax} : Set ℝ)ᶜ, f x = 1 := by
    rw [MeasureTheory.setIntegral_congr_set hae, MeasureTheory.setIntegral_univ, hf_one]
  have hsum :
      (∫ x in Set.Ioo xmin xmax, f x) + tailProbLower f xmin + tailProbUpper f xmax = 1 := by
    simp only [tailProbLower_apply, tailProbUpper_apply]
    linarith
  rw [hsum, ENNReal.ofReal_one]

theorem isProbabilityMeasure_censoredMeasure {f : ℝ → ℝ} {xmin xmax : ℝ} (hxmin : xmin < xmax)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) (hf_one : ∫ x, f x = 1) :
    IsProbabilityMeasure (censoredMeasure f xmin xmax) :=
  ⟨censoredMeasure_univ_eq_one hxmin hf_nonneg hf_int hf_one⟩

theorem censoredMeasure_eq_map_clamp {f : ℝ → ℝ} {xmin xmax : ℝ} (hxmin : xmin < xmax)
    (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume) :
    censoredMeasure f xmin xmax =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (f x))).map
        (fun x ↦ max xmin (min xmax x)) := by
  let μ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let g : ℝ → ℝ := fun x ↦ max xmin (min xmax x)
  have hg : Measurable g :=
    (continuous_const.max (continuous_const.min continuous_id)).measurable
  ext s hs
  rw [censoredMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hmap :
      (μ.map g) s = ∫⁻ x, ENNReal.ofReal (f x) * s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (g x) := by
    rw [← one_mul ((μ.map g) s), ← setLIntegral_const, ← lintegral_indicator hs,
      lintegral_map (measurable_const.indicator hs) hg]
    dsimp only [μ]
    exact lintegral_withDensity_eq_lintegral_mul volume hf_meas.ennreal_ofReal
      ((measurable_const.indicator hs).comp hg)
  let c : ℝ → ℝ≥0∞ := fun y ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y
  let h₁ : ℝ → ℝ≥0∞ := (Set.Ioo xmin xmax).indicator (fun x ↦ ENNReal.ofReal (f x) * c x)
  let h₂ : ℝ → ℝ≥0∞ := (Set.Iic xmin).indicator (fun x ↦ ENNReal.ofReal (f x) * c xmin)
  let h₃ : ℝ → ℝ≥0∞ := (Set.Ici xmax).indicator (fun x ↦ ENNReal.ofReal (f x) * c xmax)
  have hh₁ : Measurable h₁ :=
    (hf_meas.ennreal_ofReal.mul (measurable_const.indicator hs)).indicator measurableSet_Ioo
  have hh₂ : Measurable h₂ :=
    (hf_meas.ennreal_ofReal.mul measurable_const).indicator measurableSet_Iic
  have h_pt : (fun x ↦ ENNReal.ofReal (f x) * c (g x)) = fun x ↦ h₁ x + h₂ x + h₃ x := by
    ext x
    rcases le_or_gt x xmin with hle | hgt
    · have hgx : g x = xmin := by
        dsimp only [g]; rw [min_eq_right (hle.trans hxmin.le), max_eq_left hle]
      simp [h₁, h₂, h₃, hgx, hle, hle.not_gt, (hle.trans_lt hxmin).not_ge]
    · rcases lt_or_ge x xmax with hlt | hge
      · have hgx : g x = x := by
          dsimp only [g]; rw [min_eq_right hlt.le, max_eq_right hgt.le]
        simp [h₁, h₂, h₃, hgx, hgt, hlt, hgt.not_ge, hlt.not_ge]
      · have hgx : g x = xmax := by
          dsimp only [g]; rw [min_eq_left hge, max_eq_right hxmin.le]
        simp [h₁, h₂, h₃, hgx, hge, hge.not_gt, (hxmin.trans_le hge).not_ge]
  have hint_tail : ∀ (A : Set ℝ), MeasurableSet A → ∀ (k : ℝ≥0∞),
      ∫⁻ x, A.indicator (fun x ↦ ENNReal.ofReal (f x) * k) x =
        (∫⁻ x in A, ENNReal.ofReal (f x)) * k := by
    intro A hA k
    rw [lintegral_indicator hA]
    simp_rw [mul_comm (ENNReal.ofReal (f _)) k]
    rw [lintegral_const_mul k hf_meas.ennreal_ofReal, mul_comm]
  have h_sum : ∫⁻ x, h₁ x + h₂ x + h₃ x = (∫⁻ x, h₁ x) + (∫⁻ x, h₂ x) + ∫⁻ x, h₃ x := by
    rw [show (fun x ↦ h₁ x + h₂ x + h₃ x) = fun x ↦ (h₁ + h₂) x + h₃ x from rfl,
      lintegral_add_left (hh₁.add hh₂) h₃]
    congr 1
    exact lintegral_add_left hh₁ h₂
  rw [hmap, h_pt, h_sum]
  have hint1 :
      ∫⁻ x, h₁ x =
        ((volume.restrict (Set.Ioo xmin xmax)).withDensity (fun x ↦ ENNReal.ofReal (f x))) s := by
    rw [lintegral_indicator measurableSet_Ioo, withDensity_apply _ hs, ← lintegral_indicator hs]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [c, hx]
  have hint2 : ∫⁻ x, h₂ x = ENNReal.ofReal (tailProbLower f xmin) * Measure.dirac xmin s := by
    rw [hint_tail _ measurableSet_Iic, tailProbLower_apply,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nonneg),
      Measure.dirac_apply' xmin hs]
    rfl
  have hint3 : ∫⁻ x, h₃ x = ENNReal.ofReal (tailProbUpper f xmax) * Measure.dirac xmax s := by
    rw [hint_tail _ measurableSet_Ici, ← MeasureTheory.restrict_Ioi_eq_restrict_Ici,
      tailProbUpper_apply, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
        (Filter.Eventually.of_forall hf_nonneg),
      Measure.dirac_apply' xmax hs]
    rfl
  rw [hint1, hint2, hint3]

end DataCensoring

section TwoDimensionalModels

/-- Diagonal coordinate `z = (x + y) / \sqrt{2}` along the `(1, 1)` axis. -/
noncomputable def diagCoordZ (x y : ℝ) : ℝ :=
  (x + y) / Real.sqrt 2

lemma diagCoordZ_def : diagCoordZ = fun x y ↦ (x + y) / Real.sqrt 2 :=
  rfl

@[simp]
lemma diagCoordZ_apply (x y : ℝ) : diagCoordZ x y = (x + y) / Real.sqrt 2 :=
  rfl

/-- Perpendicular diagonal coordinate `w = (x - y) / \sqrt{2}` along the `(1, -1)` axis. -/
noncomputable def diagCoordW (x y : ℝ) : ℝ :=
  (x - y) / Real.sqrt 2

lemma diagCoordW_def : diagCoordW = fun x y ↦ (x - y) / Real.sqrt 2 :=
  rfl

@[simp]
lemma diagCoordW_apply (x y : ℝ) : diagCoordW x y = (x - y) / Real.sqrt 2 :=
  rfl

/-- Rescaled diagonal coordinate `\zeta = (x + y) / (9 \sqrt{2})` mapping onto `[0, 1]`. -/
noncomputable def diagCoordZeta (x y : ℝ) : ℝ :=
  (x + y) / (9 * Real.sqrt 2)

lemma diagCoordZeta_def : diagCoordZeta = fun x y ↦ (x + y) / (9 * Real.sqrt 2) :=
  rfl

@[simp]
lemma diagCoordZeta_apply (x y : ℝ) : diagCoordZeta x y = (x + y) / (9 * Real.sqrt 2) :=
  rfl

theorem diagCoord_norm_sq (x y : ℝ) :
    (diagCoordZ x y) ^ 2 + (diagCoordW x y) ^ 2 = x ^ 2 + y ^ 2 := by
  simp only [diagCoordZ_apply, diagCoordW_apply, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Two-dimensional hybrid gamma-normal probability density function `N(z, w; k, \alpha, \theta,
\beta, \mu)` for the naïve class. -/
noncomputable def hybridGammaNormalPDF (k alpha theta beta mu z w : ℝ) : ℝ :=
  (z ^ (k - 1) / (Real.sqrt (2 * Real.pi) * alpha * Real.Gamma k * theta ^ k)) *
    Real.exp (-z / theta - z / beta - (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta)))

lemma hybridGammaNormalPDF_def (k alpha theta beta mu : ℝ) :
    hybridGammaNormalPDF k alpha theta beta mu = fun z w ↦
      (z ^ (k - 1) / (Real.sqrt (2 * Real.pi) * alpha * Real.Gamma k * theta ^ k)) *
        Real.exp
          (-z / theta - z / beta - (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
  rfl

@[simp]
lemma hybridGammaNormalPDF_apply (k alpha theta beta mu z w : ℝ) :
    hybridGammaNormalPDF k alpha theta beta mu z w =
      (z ^ (k - 1) / (Real.sqrt (2 * Real.pi) * alpha * Real.Gamma k * theta ^ k)) *
        Real.exp
          (-z / theta - z / beta - (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
  rfl

theorem hybridGammaNormalPDF_nonneg {k alpha theta : ℝ} (hk : 0 < k) (halpha : 0 < alpha)
    (htheta : 0 < theta) (beta mu : ℝ) {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    0 ≤ hybridGammaNormalPDF k alpha theta beta mu z w := by
  rw [hybridGammaNormalPDF_apply]
  have hgamma : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hpow : 0 ≤ z ^ (k - 1) := Real.rpow_nonneg hz _
  have htheta_pow : 0 < theta ^ k := Real.rpow_pos_of_pos htheta k
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp : 0 ≤ Real.exp
      (-z / theta - z / beta - (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
    Real.exp_nonneg _
  positivity

/-- Two-dimensional hybrid beta-normal probability density function `P(\zeta, w; \alpha, \beta,
\theta, \mu)` for the previously infected class. -/
noncomputable def hybridBetaNormalPDF (alpha beta theta mu zeta w : ℝ) : ℝ :=
  (Real.Gamma (alpha + beta) /
      (theta * Real.sqrt (2 * Real.pi * zeta) * Real.Gamma alpha * Real.Gamma beta)) *
    zeta ^ (alpha - 1) * (1 - zeta) ^ (beta - 1) *
    Real.exp (-(w - mu) ^ 2 / (2 * theta ^ 2 * zeta))

lemma hybridBetaNormalPDF_def (alpha beta theta mu : ℝ) :
    hybridBetaNormalPDF alpha beta theta mu = fun zeta w ↦
      (Real.Gamma (alpha + beta) /
          (theta * Real.sqrt (2 * Real.pi * zeta) * Real.Gamma alpha * Real.Gamma beta)) *
        zeta ^ (alpha - 1) * (1 - zeta) ^ (beta - 1) *
        Real.exp (-(w - mu) ^ 2 / (2 * theta ^ 2 * zeta)) :=
  rfl

@[simp]
lemma hybridBetaNormalPDF_apply (alpha beta theta mu zeta w : ℝ) :
    hybridBetaNormalPDF alpha beta theta mu zeta w =
      (Real.Gamma (alpha + beta) /
          (theta * Real.sqrt (2 * Real.pi * zeta) * Real.Gamma alpha * Real.Gamma beta)) *
        zeta ^ (alpha - 1) * (1 - zeta) ^ (beta - 1) *
        Real.exp (-(w - mu) ^ 2 / (2 * theta ^ 2 * zeta)) :=
  rfl

theorem hybridBetaNormalPDF_nonneg {alpha beta theta : ℝ} (halpha : 0 < alpha) (hbeta : 0 < beta)
    (htheta : 0 < theta) (mu : ℝ) {zeta : ℝ} (hzeta0 : 0 ≤ zeta) (hzeta1 : zeta ≤ 1) (w : ℝ) :
    0 ≤ hybridBetaNormalPDF alpha beta theta mu zeta w := by
  rw [hybridBetaNormalPDF_apply]
  have hgab : 0 < Real.Gamma (alpha + beta) := Real.Gamma_pos_of_pos (by linarith)
  have hga : 0 < Real.Gamma alpha := Real.Gamma_pos_of_pos halpha
  have hgb : 0 < Real.Gamma beta := Real.Gamma_pos_of_pos hbeta
  have hsqrt : 0 ≤ Real.sqrt (2 * Real.pi * zeta) := Real.sqrt_nonneg _
  have hz1 : 0 ≤ zeta ^ (alpha - 1) := Real.rpow_nonneg hzeta0 _
  have hz2 : 0 ≤ (1 - zeta) ^ (beta - 1) := Real.rpow_nonneg (by linarith) _
  have hexp : 0 ≤ Real.exp (-(w - mu) ^ 2 / (2 * theta ^ 2 * zeta)) := Real.exp_nonneg _
  positivity

/-- Two-dimensional hybrid Weibull-normal probability density function `V(z, w; \alpha, \beta,
\delta, \lambda, \mu)` for the vaccinated class. -/
noncomputable def hybridWeibullNormalPDF (alpha beta delta lam mu z w : ℝ) : ℝ :=
  (delta / (lam * alpha * Real.sqrt (2 * Real.pi))) * (z / lam) ^ (delta - 1) *
    Real.exp
      (-(z / lam) ^ delta - z / beta -
        (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta)))

lemma hybridWeibullNormalPDF_def (alpha beta delta lam mu : ℝ) :
    hybridWeibullNormalPDF alpha beta delta lam mu = fun z w ↦
      (delta / (lam * alpha * Real.sqrt (2 * Real.pi))) * (z / lam) ^ (delta - 1) *
        Real.exp
          (-(z / lam) ^ delta - z / beta -
            (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
  rfl

@[simp]
lemma hybridWeibullNormalPDF_apply (alpha beta delta lam mu z w : ℝ) :
    hybridWeibullNormalPDF alpha beta delta lam mu z w =
      (delta / (lam * alpha * Real.sqrt (2 * Real.pi))) * (z / lam) ^ (delta - 1) *
        Real.exp
          (-(z / lam) ^ delta - z / beta -
            (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
  rfl

theorem hybridWeibullNormalPDF_nonneg {alpha delta lam : ℝ} (halpha : 0 < alpha)
    (hdelta : 0 < delta) (hlam : 0 < lam) (beta mu : ℝ) {z : ℝ} (hz : 0 ≤ z) (w : ℝ) :
    0 ≤ hybridWeibullNormalPDF alpha beta delta lam mu z w := by
  rw [hybridWeibullNormalPDF_apply]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hpow : 0 ≤ (z / lam) ^ (delta - 1) := Real.rpow_nonneg (div_nonneg hz hlam.le) _
  have hexp : 0 ≤ Real.exp
      (-(z / lam) ^ delta - z / beta -
        (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) :=
    Real.exp_nonneg _
  positivity

private lemma gaussianPDFReal_exp_eq {alpha : ℝ} (halpha : 0 < alpha) (beta mu z w : ℝ) :
    ProbabilityTheory.gaussianPDFReal mu ⟨(alpha * Real.exp (z / beta)) ^ 2, sq_nonneg _⟩ w =
      (Real.sqrt (2 * Real.pi) * alpha)⁻¹ * Real.exp (-z / beta) *
        Real.exp (-(w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) := by
  have hgauss :
      ProbabilityTheory.gaussianPDFReal mu ⟨(alpha * Real.exp (z / beta)) ^ 2, sq_nonneg _⟩ w =
        (Real.sqrt (2 * Real.pi * (alpha * Real.exp (z / beta)) ^ 2))⁻¹ *
          Real.exp (-(w - mu) ^ 2 / (2 * (alpha * Real.exp (z / beta)) ^ 2)) := rfl
  rw [hgauss, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (mul_pos halpha (Real.exp_pos _)).le, mul_pow, ← Real.exp_nat_mul]
  have hexp : (Real.exp (z / beta))⁻¹ = Real.exp (-z / beta) := by rw [← Real.exp_neg]; ring_nf
  simp only [mul_inv_rev, hexp]
  ring

theorem hybridGammaNormalPDF_eq_gamma_mul_gaussian {k alpha theta : ℝ} (hk : 0 < k)
    (halpha : 0 < alpha) (htheta : 0 < theta) (beta mu : ℝ) {z : ℝ} (hz : 0 < z) (w : ℝ) :
    hybridGammaNormalPDF k alpha theta beta mu z w =
      ProbabilityTheory.gammaPDFReal k theta⁻¹ z *
        ProbabilityTheory.gaussianPDFReal mu ⟨(alpha * Real.exp (z / beta)) ^ 2,
          sq_nonneg _⟩ w := by
  rw [hybridGammaNormalPDF_apply, ProbabilityTheory.gammaPDFReal, ite_eq_left hz.le,
    gaussianPDFReal_exp_eq halpha, Real.inv_rpow htheta.le k]
  have hgamma : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  rw [show Real.exp
      (-z / theta - z / beta - (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) =
      Real.exp (-(theta⁻¹ * z)) * Real.exp (-z / beta) *
        Real.exp (-(w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
  field_simp

theorem hybridBetaNormalPDF_eq_beta_mul_gaussian {alpha beta theta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) (htheta : 0 < theta) (mu : ℝ) {zeta : ℝ} (hzeta0 : 0 < zeta)
    (hzeta1 : zeta < 1) (w : ℝ) :
    hybridBetaNormalPDF alpha beta theta mu zeta w =
      ProbabilityTheory.betaPDFReal alpha beta zeta *
        ProbabilityTheory.gaussianPDFReal mu ⟨(theta * Real.sqrt zeta) ^ 2, sq_nonneg _⟩ w := by
  have hgauss :
      ProbabilityTheory.gaussianPDFReal mu ⟨(theta * Real.sqrt zeta) ^ 2, sq_nonneg _⟩ w =
        (Real.sqrt (2 * Real.pi * (theta * Real.sqrt zeta) ^ 2))⁻¹ *
          Real.exp (-(w - mu) ^ 2 / (2 * (theta * Real.sqrt zeta) ^ 2)) := rfl
  rw [hybridBetaNormalPDF_apply, ProbabilityTheory.betaPDFReal, ite_eq_left ⟨hzeta0, hzeta1⟩,
    ProbabilityTheory.beta, hgauss]
  have hsq : (theta * Real.sqrt zeta) ^ 2 = theta ^ 2 * zeta := by
    rw [mul_pow, Real.sq_sqrt hzeta0.le]
  have hsqrt :
      Real.sqrt (2 * Real.pi * (theta * Real.sqrt zeta) ^ 2) =
        theta * Real.sqrt (2 * Real.pi * zeta) := by
    rw [hsq, show 2 * Real.pi * (theta ^ 2 * zeta) = theta ^ 2 * (2 * Real.pi * zeta) by ring,
      Real.sqrt_mul (sq_nonneg theta), Real.sqrt_sq htheta.le]
  have hga : Real.Gamma alpha ≠ 0 := (Real.Gamma_pos_of_pos halpha).ne'
  have hgb : Real.Gamma beta ≠ 0 := (Real.Gamma_pos_of_pos hbeta).ne'
  rw [hsqrt, hsq]
  field_simp

theorem hybridWeibullNormalPDF_eq_weibull_mul_gaussian {alpha delta lam : ℝ} (halpha : 0 < alpha)
    (hdelta : 0 < delta) (hlam : 0 < lam) (beta mu : ℝ) {z : ℝ} (hz : 0 < z) (w : ℝ) :
    hybridWeibullNormalPDF alpha beta delta lam mu z w =
      TauCeti.Probability.weibullPDFReal delta lam z *
        ProbabilityTheory.gaussianPDFReal mu ⟨(alpha * Real.exp (z / beta)) ^ 2,
          sq_nonneg _⟩ w := by
  rw [hybridWeibullNormalPDF_apply, TauCeti.Probability.weibullPDFReal_of_pos hdelta hlam hz,
    gaussianPDFReal_exp_eq halpha, show Real.exp
      (-(z / lam) ^ delta - z / beta -
        (w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) =
      Real.exp (-(z / lam) ^ delta) * Real.exp (-z / beta) *
        Real.exp (-(w - mu) ^ 2 / (2 * alpha ^ 2 * Real.exp (2 * z / beta))) by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
  ring

private lemma integrableOn_and_integral_eq_one_of_lintegral_prod
    {S : Set ℝ} (hS : MeasurableSet S) {F : ℝ × ℝ → ℝ} (hF_meas : Measurable F)
    (hF_nonneg : ∀ z ∈ S, ∀ w, 0 ≤ F (z, w)) {f₁ : ℝ → ℝ} (hf₁_nonneg : ∀ z ∈ S, 0 ≤ f₁ z)
    {v : ℝ → ℝ≥0} (hv_ne : ∀ z ∈ S, v z ≠ 0) (mu : ℝ)
    (hF_eq : ∀ z ∈ S, ∀ w, F (z, w) = f₁ z * ProbabilityTheory.gaussianPDFReal mu (v z) w)
    (hf₁_lint : ∫⁻ z in S, ENNReal.ofReal (f₁ z) = 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ F p) (S ×ˢ Set.univ) ∧
      ∫ p : ℝ × ℝ in S ×ˢ Set.univ, F p = 1 := by
  let U : Set (ℝ × ℝ) := S ×ˢ Set.univ
  have hU : MeasurableSet U := hS.prod MeasurableSet.univ
  have h_lint : ∫⁻ p in U, ENNReal.ofReal (F p) = 1 := by
    rw [show (volume : Measure (ℝ × ℝ)).restrict U = (volume.restrict S).prod volume by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ],
      MeasureTheory.lintegral_prod _ hF_meas.ennreal_ofReal.aemeasurable]
    refine (lintegral_congr_ae ((ae_restrict_iff' hS).mpr (ae_of_all _ fun z hz ↦ ?_))).trans
      hf₁_lint
    rw [show (fun w ↦ ENNReal.ofReal (F (z, w))) = fun w ↦
        ENNReal.ofReal (f₁ z) * ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal mu (v z) w) from
      funext fun w ↦ by rw [hF_eq z hz w, ENNReal.ofReal_mul (hf₁_nonneg z hz)]]
    rw [lintegral_const_mul _
        (ProbabilityTheory.measurable_gaussianPDFReal mu (v z)).ennreal_ofReal,
      ProbabilityTheory.lintegral_gaussianPDFReal_eq_one mu (hv_ne z hz), mul_one]
  have h_int : IntegrableOn (fun p : ℝ × ℝ ↦ F p) U := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    change (∫⁻ p in U, ‖F p‖ₑ) < ⊤
    rw [lintegral_congr_ae ((ae_restrict_iff' hU).mpr
      (ae_of_all _ fun p hp ↦ Real.eNorm_of_nonneg (hF_nonneg p.1 hp.1 p.2))), h_lint]
    exact ENNReal.one_lt_top
  have h_ae_nonneg : ∀ᵐ p ∂(volume.restrict U), 0 ≤ F p :=
    (ae_restrict_iff' hU).mpr (ae_of_all _ fun p hp ↦ hF_nonneg p.1 hp.1 p.2)
  have h_ofReal := MeasureTheory.ofReal_integral_eq_lintegral_ofReal h_int h_ae_nonneg
  rw [h_lint, ← ENNReal.ofReal_one] at h_ofReal
  exact ⟨h_int, (ENNReal.ofReal_eq_ofReal_iff (MeasureTheory.integral_nonneg_of_ae h_ae_nonneg)
    zero_le_one).mp h_ofReal⟩

private lemma setLIntegral_Ioi_of_neg_eq_zero {g : ℝ → ℝ≥0∞}
    (h_all : ∫⁻ z, g z = 1) (h_neg : ∀ z < 0, g z = 0) :
    ∫⁻ z in Set.Ioi (0 : ℝ), g z = 1 := by
  have h_split := lintegral_add_compl (μ := volume) g (measurableSet_Ici (a := (0 : ℝ)))
  rw [Set.compl_Ici, setLIntegral_eq_zero measurableSet_Iio h_neg, add_zero, h_all,
    ← MeasureTheory.restrict_Ioi_eq_restrict_Ici] at h_split
  exact h_split

private lemma hybridGammaNormalPDF_prod_spec {k alpha theta : ℝ} (hk : 0 < k)
    (halpha : 0 < alpha) (htheta : 0 < theta) (beta mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridGammaNormalPDF k alpha theta beta mu p.1 p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        hybridGammaNormalPDF k alpha theta beta mu p.1 p.2 = 1 :=
  integrableOn_and_integral_eq_one_of_lintegral_prod measurableSet_Ioi
    (by simp only [hybridGammaNormalPDF_apply]; fun_prop)
    (fun z hz w ↦ hybridGammaNormalPDF_nonneg hk halpha htheta beta mu hz.le w)
    (fun z _ ↦ ProbabilityTheory.gammaPDFReal_nonneg hk (inv_pos.mpr htheta) z)
    (fun z _ ↦ Subtype.ext_iff.ne.mpr (by positivity)) mu
    (fun z hz w ↦ hybridGammaNormalPDF_eq_gamma_mul_gaussian hk halpha htheta beta mu hz w)
    (setLIntegral_Ioi_of_neg_eq_zero
      (ProbabilityTheory.lintegral_gammaPDF_eq_one hk (inv_pos.mpr htheta))
      fun _ hz ↦ ProbabilityTheory.gammaPDF_of_neg hz)

theorem integrableOn_hybridGammaNormalPDF {k alpha theta : ℝ} (hk : 0 < k)
    (halpha : 0 < alpha) (htheta : 0 < theta) (beta mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridGammaNormalPDF k alpha theta beta mu p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  (hybridGammaNormalPDF_prod_spec hk halpha htheta beta mu).1

theorem integral_hybridGammaNormalPDF_eq_one {k alpha theta : ℝ} (hk : 0 < k)
    (halpha : 0 < alpha) (htheta : 0 < theta) (beta mu : ℝ) :
    ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      hybridGammaNormalPDF k alpha theta beta mu p.1 p.2 = 1 :=
  (hybridGammaNormalPDF_prod_spec hk halpha htheta beta mu).2

private lemma hybridBetaNormalPDF_prod_spec {alpha beta theta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) (htheta : 0 < theta) (mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridBetaNormalPDF alpha beta theta mu p.1 p.2)
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) ∧
      ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ,
        hybridBetaNormalPDF alpha beta theta mu p.1 p.2 = 1 :=
  integrableOn_and_integral_eq_one_of_lintegral_prod measurableSet_Ioo
    (by simp only [hybridBetaNormalPDF_apply]; fun_prop)
    (fun zeta hzeta w ↦ hybridBetaNormalPDF_nonneg halpha hbeta htheta mu hzeta.1.le hzeta.2.le w)
    (fun zeta hzeta ↦ (ProbabilityTheory.betaPDFReal_pos hzeta.1 hzeta.2 halpha hbeta).le)
    (fun zeta hzeta ↦ Subtype.ext_iff.ne.mpr (by have := hzeta.1; positivity)) mu
    (fun zeta hzeta w ↦
      hybridBetaNormalPDF_eq_beta_mul_gaussian halpha hbeta htheta mu hzeta.1 hzeta.2 w)
    (by
      have h_all := ProbabilityTheory.lintegral_betaPDF_eq_one halpha hbeta
      rw [ProbabilityTheory.lintegral_betaPDF] at h_all
      refine (setLIntegral_congr_fun measurableSet_Ioo fun zeta hzeta ↦ ?_).trans h_all
      rw [ProbabilityTheory.betaPDFReal, ite_eq_left (Set.mem_Ioo.mp hzeta)])

theorem integrableOn_hybridBetaNormalPDF {alpha beta theta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) (htheta : 0 < theta) (mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridBetaNormalPDF alpha beta theta mu p.1 p.2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) :=
  (hybridBetaNormalPDF_prod_spec halpha hbeta htheta mu).1

theorem integral_hybridBetaNormalPDF_eq_one {alpha beta theta : ℝ} (halpha : 0 < alpha)
    (hbeta : 0 < beta) (htheta : 0 < theta) (mu : ℝ) :
    ∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ,
      hybridBetaNormalPDF alpha beta theta mu p.1 p.2 = 1 :=
  (hybridBetaNormalPDF_prod_spec halpha hbeta htheta mu).2

private lemma hybridWeibullNormalPDF_prod_spec {alpha delta lam : ℝ} (halpha : 0 < alpha)
    (hdelta : 0 < delta) (hlam : 0 < lam) (beta mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridWeibullNormalPDF alpha beta delta lam mu p.1 p.2)
        (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ∧
      ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
        hybridWeibullNormalPDF alpha beta delta lam mu p.1 p.2 = 1 := by
  have hF_meas :
      Measurable (fun p : ℝ × ℝ ↦ hybridWeibullNormalPDF alpha beta delta lam mu p.1 p.2) := by
    simp only [hybridWeibullNormalPDF_apply]; fun_prop
  exact integrableOn_and_integral_eq_one_of_lintegral_prod measurableSet_Ioi hF_meas
    (fun z hz w ↦ hybridWeibullNormalPDF_nonneg halpha hdelta hlam beta mu hz.le w)
    (fun z _ ↦ TauCeti.Probability.weibullPDFReal_nonneg delta lam z)
    (fun z _ ↦ Subtype.ext_iff.ne.mpr (by positivity)) mu
    (fun z hz w ↦ hybridWeibullNormalPDF_eq_weibull_mul_gaussian halpha hdelta hlam beta mu hz w)
    (by
      simpa only [TauCeti.Probability.weibullPDF_eq_ofReal] using
        setLIntegral_Ioi_of_neg_eq_zero
          (TauCeti.Probability.lintegral_weibullPDF_eq_one hdelta hlam)
          fun _ hz ↦ TauCeti.Probability.weibullPDF_of_nonpos hz.le delta lam)

theorem integrableOn_hybridWeibullNormalPDF {alpha delta lam : ℝ} (halpha : 0 < alpha)
    (hdelta : 0 < delta) (hlam : 0 < lam) (beta mu : ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ hybridWeibullNormalPDF alpha beta delta lam mu p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
  (hybridWeibullNormalPDF_prod_spec halpha hdelta hlam beta mu).1

theorem integral_hybridWeibullNormalPDF_eq_one {alpha delta lam : ℝ} (halpha : 0 < alpha)
    (hdelta : 0 < delta) (hlam : 0 < lam) (beta mu : ℝ) :
    ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.univ,
      hybridWeibullNormalPDF alpha beta delta lam mu p.1 p.2 = 1 :=
  (hybridWeibullNormalPDF_prod_spec halpha hdelta hlam beta mu).2

end TwoDimensionalModels

section ThreeClassInstantiation

/-- Empirical three-class SARS-CoV-2 test-set true generalized prevalence vector
`(q_N, q_P, q_V) = (0.521, 0.286, 0.193)` for the Vaccine A cohort (Table 1). -/
def sarsCov2SamplePrevalence : Fin 3 → ℝ :=
  ![0.521, 0.286, 0.193]

lemma sarsCov2SamplePrevalence_def :
    sarsCov2SamplePrevalence = ![0.521, 0.286, 0.193] :=
  rfl

theorem isPrevalence_sarsCov2SamplePrevalence : IsPrevalence sarsCov2SamplePrevalence := by
  rw [isPrevalence_def]
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num [sarsCov2SamplePrevalence]
  · simp [sarsCov2SamplePrevalence, Fin.sum_univ_three]
    norm_num

/-- Concrete non-degenerate three-class family of continuous probability densities on `ℝ`
given by extreme-value densities with distinct class locations `0, 1, 2` and scale `1`. -/
noncomputable def threeClassExtremeValueFamily : Fin 3 → ℝ → ℝ :=
  fun (j : Fin 3) (r : ℝ) ↦ extremeValuePDF (j : ℝ) 1 r

lemma threeClassExtremeValueFamily_def :
    threeClassExtremeValueFamily = fun (j : Fin 3) (r : ℝ) ↦ extremeValuePDF (j : ℝ) 1 r :=
  rfl

@[simp]
lemma threeClassExtremeValueFamily_apply (j : Fin 3) (r : ℝ) :
    threeClassExtremeValueFamily j r = extremeValuePDF (j : ℝ) 1 r :=
  rfl

theorem isClassDensityFamily_threeClassExtremeValueFamily :
    IsClassDensityFamily volume threeClassExtremeValueFamily := by
  rw [isClassDensityFamily_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    exact measurable_extremeValuePDF (j : ℝ) 1
  · intro j r
    exact extremeValuePDF_nonneg zero_lt_one r
  · intro j
    exact integrable_extremeValuePDF (j : ℝ) zero_lt_one
  · intro j
    exact integral_extremeValuePDF_eq_one (j : ℝ) zero_lt_one

end ThreeClassInstantiation

end Papers.arxiv_2210_02366
