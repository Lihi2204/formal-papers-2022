module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Joint Envelope and Coherent Detection", arXiv:2203.00909 (v1),
   https://arxiv.org/abs/2203.00909. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_00909.EnvelopeEntropy1D

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Rayleigh-Plus-Vanishing-Noise Differential Entropy Bound and Scaling

This module formalizes the noisy standard Rayleigh density `rayleighNoisyPDF`, its differential
entropy `rayleighNoisyEntropy`, the exact variance-scaling reductions of `envCondDensity1D` and
`envCondEntropy1D` at $\rho = 0, r = 0$, and the asymptotic small-noise entropy bound
`eventually_rayleighNoisyEntropy_lt` (Appendix B, Eq. (B.2)) of Yanyan Wang, Wanchun Liu, and
Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"*
(`arXiv:2203.00909v1`).

All results are proved under standard Lean axioms.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Local Helpers -/

private noncomputable def stdProd2D (v : ℝ) (e : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 (v / 2).toNNReal e.1 * gaussianPDFReal 0 (v / 2).toNNReal e.2

private theorem stdProd2D_nonneg (v : ℝ) (e : ℝ × ℝ) : 0 ≤ stdProd2D v e :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private theorem integrable_stdProd2D (v : ℝ) : Integrable (stdProd2D v) volume :=
  (integrable_gaussianPDFReal 0 _).mul_prod (integrable_gaussianPDFReal 0 _)

private theorem gaussianPDFReal_le_peak (μ : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal μ v.toNNReal y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  simp only [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]
  have h1 : Real.exp (-(y - μ) ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by linarith))
  simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹)

private theorem abs_le_quad_of_bounds {a b c x y : ℝ} (hlo : a - c * y ^ 2 ≤ x) (hhi : x ≤ b) :
    |x| ≤ (max (max |a| |b|) c + 1) * (1 + y ^ 2) := by
  set M := max (max |a| |b|) c + 1
  have ha : |a| ≤ M := by linarith [le_max_left |a| |b|, le_max_left (max |a| |b|) c]
  have hb : |b| ≤ M := by linarith [le_max_right |a| |b|, le_max_left (max |a| |b|) c]
  have hcM : c ≤ M := by linarith [le_max_right (max |a| |b|) c]
  have hM : 0 ≤ M := by linarith [abs_nonneg a]
  rw [abs_le]
  exact ⟨by have := neg_le_of_abs_le ha; nlinarith [sq_nonneg y],
    by have := le_of_abs_le hb; nlinarith [sq_nonneg y]⟩

private theorem neg_mul_log_le_gibbs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(a * Real.log a) ≤ b - a - a * Real.log b := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  linarith

private theorem integral_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, y ^ 2 * gaussianPDFReal μ v.toNNReal y = v + μ ^ 2 := by
  have h1 := TauCeti.Probability.integral_sq_gaussianReal μ v.toNNReal
  rw [gaussianReal_of_var_ne_zero μ (Real.toNNReal_pos.mpr hv).ne',
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF μ v.toNNReal)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
    Real.coe_toNNReal v hv.le] at h1
  simpa [mul_comm] using h1

private theorem integrable_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal μ v.toNNReal y) volume := by
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v.toNNReal) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := μ) (v := v.toNNReal) 2).integrable_sq
  simpa [smul_eq_mul, mul_comm] using
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ) (v := v.toNNReal) (Real.toNNReal_pos.mpr hv).ne' (g := fun y : ℝ ↦ y ^ 2)).mp hsq

private theorem integrable_one_add_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-c * y ^ 2)) volume := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-c * y ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (2 / c)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (show c / 2 * y ^ 2 ≤ Real.exp (c / 2 * y ^ 2) by
        linarith [Real.add_one_le_exp (c / 2 * y ^ 2)]) (Real.exp_nonneg (-c * y ^ 2))
    rw [← Real.exp_add, show c / 2 * y ^ 2 + -c * y ^ 2 = -(c / 2) * y ^ 2 by ring] at hmul
    calc y ^ 2 * Real.exp (-c * y ^ 2)
        = (2 / c) * (c / 2 * y ^ 2 * Real.exp (-c * y ^ 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  exact ((integrable_exp_neg_mul_sq hc).add h2).congr
    (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-! ### 2. Noisy Standard Rayleigh Density, Entropy, and Scaling Identities -/

/-- Density of the noisy standard Rayleigh random variable $\|Z\| + \sqrt{\varepsilon}\,U$,
where $Z \sim \mathcal{CN}(0, 1)$ and $U \sim \mathcal{N}(0, 1)$ are independent. -/
noncomputable def rayleighNoisyPDF (ε y : ℝ) : ℝ :=
  ∫ z : ℂ, complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y

/-- Definitional unfolding of `rayleighNoisyPDF`. -/
theorem rayleighNoisyPDF_def (ε y : ℝ) :
    rayleighNoisyPDF ε y =
      ∫ z : ℂ, complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y := by rfl

/-- Differential entropy (in nats) of `rayleighNoisyPDF ε`. -/
noncomputable def rayleighNoisyEntropy (ε : ℝ) : ℝ :=
  -∫ y : ℝ, rayleighNoisyPDF ε y * Real.log (rayleighNoisyPDF ε y)

/-- Definitional unfolding of `rayleighNoisyEntropy`. -/
theorem rayleighNoisyEntropy_def (ε : ℝ) :
    rayleighNoisyEntropy ε =
      -∫ y : ℝ, rayleighNoisyPDF ε y * Real.log (rayleighNoisyPDF ε y) := by rfl

/-- Equality between `rayleighNoisyPDF ε y` and `envCondDensity1D 0 1 ε 0 y`. -/
theorem rayleighNoisyPDF_eq_envCondDensity1D (ε y : ℝ) :
    rayleighNoisyPDF ε y = envCondDensity1D 0 1 ε 0 y := by
  rw [rayleighNoisyPDF_def, envCondDensity1D_def,
    ← Complex.volume_preserving_equiv_real_prod.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [complexGaussianPDF_eq_mul_gaussianPDFReal 0 zero_lt_one z]
  simp only [Complex.zero_re, Complex.zero_im, Complex.measurableEquivRealProd_apply,
    sub_zero, Real.sqrt_one, one_mul, envShift_def, zero_add]
  rw [show ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) by
    rw [Complex.norm_def, Complex.normSq_apply, sq, sq]]

private theorem gaussianPDFReal_scale {s v : ℝ} (hs : 0 < s) (hv : 0 < v) (μ y : ℝ) :
    gaussianPDFReal (s * μ) (s ^ 2 * v).toNNReal (s * y) =
      s⁻¹ * gaussianPDFReal μ v.toNNReal y := by
  simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (by positivity : 0 ≤ s ^ 2 * v),
    Real.coe_toNNReal _ hv.le]
  have hsqrt : Real.sqrt (2 * Real.pi * (s ^ 2 * v)) = s * Real.sqrt (2 * Real.pi * v) := by
    rw [show 2 * Real.pi * (s ^ 2 * v) = s ^ 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hexp : -(s * y - s * μ) ^ 2 / (2 * (s ^ 2 * v)) = -(y - μ) ^ 2 / (2 * v) := by
    have hs_ne : s ≠ 0 := hs.ne'; have hv_ne : v ≠ 0 := hv.ne'; field_simp
  rw [hsqrt, mul_inv, hexp, mul_assoc]

private theorem integrable_envCondZeroIntegrand {v v_r : ℝ} (hvr : 0 < v_r) (y : ℝ) :
    Integrable (fun e : ℝ × ℝ ↦ stdProd2D v e *
      gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 e.1 e.2) v_r.toNNReal y) volume := by
  have hcont : Continuous (fun e : ℝ × ℝ ↦ stdProd2D v e *
      gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 e.1 e.2) v_r.toNNReal y) := by
    simp only [stdProd2D, gaussianPDFReal_def, envShift_def]; fun_prop
  refine ((integrable_stdProd2D v).mul_const (Real.sqrt (2 * Real.pi * v_r))⁻¹).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun e ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
    (gaussianPDFReal_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _)

/-- **Density scaling identity at $\rho = 0, r = 0$**: for $v > 0$ and $v_r > 0$,
`envCondDensity1D 0 v v_r 0 y = (√v)⁻¹ * rayleighNoisyPDF (v_r / v) (y / √v)`. -/
theorem envCondDensity1D_zero_eq_rayleighNoisyPDF {v v_r : ℝ} (hv : 0 < v) (hvr : 0 < v_r)
    (y : ℝ) :
    envCondDensity1D 0 v v_r 0 y =
      (Real.sqrt v)⁻¹ * rayleighNoisyPDF (v_r / v) (y / Real.sqrt v) := by
  set s := Real.sqrt v; have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hs_ne : s ≠ 0 := hs.ne'; have hs_sq : s ^ 2 = v := Real.sq_sqrt hv.le
  have hvr_v : 0 < v_r / v := div_pos hvr hv
  rw [rayleighNoisyPDF_eq_envCondDensity1D, envCondDensity1D_def, envCondDensity1D_def]
  set Fv : ℝ × ℝ → ℝ := fun e ↦ stdProd2D v e *
    gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 e.1 e.2) v_r.toNNReal y
  set F1 : ℝ × ℝ → ℝ := fun u ↦ stdProd2D 1 u *
    gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 u.1 u.2) (v_r / v).toNNReal (y / s)
  change ∫ e : ℝ × ℝ, Fv e = s⁻¹ * ∫ u : ℝ × ℝ, F1 u
  have hpt : ∀ u : ℝ × ℝ, Fv (s * u.1, s * u.2) = s⁻¹ ^ 3 * F1 u := fun u ↦ by
    dsimp only [Fv, F1, stdProd2D]
    have hcoord : ∀ x : ℝ, gaussianPDFReal 0 (v / 2).toNNReal (s * x) =
        s⁻¹ * gaussianPDFReal 0 (1 / 2 : ℝ).toNNReal x := fun x ↦ by
      have hsc := gaussianPDFReal_scale hs (by norm_num : (0 : ℝ) < 1 / 2) 0 x
      rwa [mul_zero, show s ^ 2 * (1 / 2 : ℝ) = v / 2 by rw [hs_sq]; ring] at hsc
    have hmean : Real.sqrt (1 - 0) * envShift 0 (s * u.1) (s * u.2) =
        s * (Real.sqrt (1 - 0) * envShift 0 u.1 u.2) := by
      simp only [sub_zero, Real.sqrt_one, one_mul, envShift_def, zero_add]
      rw [show (s * u.1) ^ 2 + (s * u.2) ^ 2 = s ^ 2 * (u.1 ^ 2 + u.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    have h3 : gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 (s * u.1) (s * u.2)) v_r.toNNReal y =
        s⁻¹ * gaussianPDFReal (Real.sqrt (1 - 0) * envShift 0 u.1 u.2)
          (v_r / v).toNNReal (y / s) := by
      have hsc := gaussianPDFReal_scale hs hvr_v (Real.sqrt (1 - 0) * envShift 0 u.1 u.2) (y / s)
      rwa [← hmean, show s ^ 2 * (v_r / v) = v_r by rw [hs_sq]; field_simp,
        mul_div_cancel₀ y hs_ne] at hsc
    rw [hcoord u.1, hcoord u.2, h3]; ring
  have hint_su : Integrable (fun u : ℝ × ℝ ↦ Fv (s * u.1, s * u.2)) (volume.prod volume) :=
    ((integrable_envCondZeroIntegrand hvr_v (y / s)).const_mul (s⁻¹ ^ 3)).congr
      (Eventually.of_forall fun u ↦ (hpt u).symm)
  have hcov : ∫ u : ℝ × ℝ, Fv (s * u.1, s * u.2) = s⁻¹ ^ 2 * ∫ e : ℝ × ℝ, Fv e := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      integral_prod _ hint_su, integral_prod _ (integrable_envCondZeroIntegrand hvr y)]
    have h_in : ∀ u₁ : ℝ, ∫ u₂ : ℝ, Fv (s * u₁, s * u₂) = s⁻¹ * ∫ e₂ : ℝ, Fv (s * u₁, e₂) :=
      fun u₁ ↦ by rw [Measure.integral_comp_mul_left (g := fun e₂ ↦ Fv (s * u₁, e₂)) s,
        smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]
    simp_rw [h_in, integral_const_mul,
      Measure.integral_comp_mul_left (g := fun e₁ ↦ ∫ e₂ : ℝ, Fv (e₁, e₂)) s,
      smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]; ring
  have hF1 : ∫ u : ℝ × ℝ, Fv (s * u.1, s * u.2) = s⁻¹ ^ 3 * ∫ u : ℝ × ℝ, F1 u := by
    simp_rw [hpt]; exact integral_const_mul _ _
  have h2_ne : (s⁻¹ : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hs_ne)
  calc ∫ e : ℝ × ℝ, Fv e = (s⁻¹ ^ 2)⁻¹ * (s⁻¹ ^ 2 * ∫ e : ℝ × ℝ, Fv e) := by field_simp
    _ = (s⁻¹ ^ 2)⁻¹ * (s⁻¹ ^ 3 * ∫ u : ℝ × ℝ, F1 u) := by rw [← hcov, hF1]
    _ = s⁻¹ * ∫ u : ℝ × ℝ, F1 u := by field_simp

/-- **Differential entropy scaling identity at $\rho = 0, r = 0$**: for $v > 0$ and $v_r > 0$,
`envCondEntropy1D 0 v v_r 0 = 2⁻¹ * Real.log v + rayleighNoisyEntropy (v_r / v)`. -/
theorem envCondEntropy1D_zero_eq_rayleighNoisyEntropy {v v_r : ℝ} (hv : 0 < v) (hvr : 0 < v_r) :
    envCondEntropy1D 0 v v_r 0 = 2⁻¹ * Real.log v + rayleighNoisyEntropy (v_r / v) := by
  set s := Real.sqrt v; have hs : 0 < s := Real.sqrt_pos.mpr hv
  have hs_ne : s ≠ 0 := hs.ne'; have hvr_v : 0 < v_r / v := div_pos hvr hv
  set q : ℝ → ℝ := rayleighNoisyPDF (v_r / v)
  have hq_eq : q = envCondDensity1D 0 1 (v_r / v) 0 :=
    funext (rayleighNoisyPDF_eq_envCondDensity1D (v_r / v))
  have hq_pos : ∀ t : ℝ, 0 < q t := fun t ↦ by
    rw [hq_eq]; exact envCondDensity1D_pos zero_lt_one hvr_v 0 t
  have hq_int : Integrable q volume := by rw [hq_eq]; exact integrable_envCondDensity1D hvr_v 0
  have hq_one : ∫ t : ℝ, q t = 1 := by
    rw [hq_eq]; exact integral_envCondDensity1D_eq_one zero_lt_one hvr_v 0
  have hqlog_int : Integrable (fun t : ℝ ↦ q t * Real.log (q t)) volume := by
    rw [hq_eq]
    exact integrable_envCondDensity1D_mul_log ⟨le_rfl, zero_le_one⟩ zero_lt_one hvr_v le_rfl
  set g : ℝ → ℝ := fun y ↦ envCondDensity1D 0 v v_r 0 y * Real.log (envCondDensity1D 0 v v_r 0 y)
  have hy_eq : ∫ y : ℝ, g y = ∫ t : ℝ, s * g (s * t) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left (g := g) s, smul_eq_mul,
      abs_of_pos (inv_pos.mpr hs), ← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul]
  have hpt : ∀ t : ℝ, s * g (s * t) = (-Real.log s) * q t + q t * Real.log (q t) := fun t ↦ by
    dsimp only [g, q]
    rw [envCondDensity1D_zero_eq_rayleighNoisyPDF hv hvr (s * t), mul_div_cancel_left₀ t hs_ne,
      Real.log_mul (inv_ne_zero hs_ne) (hq_pos t).ne', Real.log_inv]; field_simp; ring
  have hint_eq : ∫ y : ℝ, g y = -Real.log s + ∫ t : ℝ, q t * Real.log (q t) := by
    rw [hy_eq]; simp_rw [hpt]
    rw [integral_add (hq_int.const_mul _) hqlog_int, integral_const_mul, hq_one, mul_one]
  rw [envCondEntropy1D_def, rayleighNoisyEntropy_def]
  change -(∫ y : ℝ, g y) = 2⁻¹ * Real.log v + -(∫ t : ℝ, q t * Real.log (q t))
  rw [hint_eq, show Real.log s = 2⁻¹ * Real.log v by rw [Real.log_sqrt hv.le]; ring]; ring

/-! ### 3. Rayleigh-Plus-Vanishing-Noise Entropy Bound (Appendix B, Eq. (B.2)) -/

private noncomputable def rayleighRefPDF (y : ℝ) : ℝ := max (2 * y * Real.exp (-y ^ 2)) 0

private noncomputable def rayleighMixRefPDF (y : ℝ) : ℝ :=
  (999 / 1000 : ℝ) * rayleighRefPDF y + (1 / 1000 : ℝ) * gaussianPDFReal 0 1 y

private theorem hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) (-(2 * x) * Real.exp (-x ^ 2)) x := by
  simpa [mul_comm] using (hasDerivAt_pow 2 x).fun_neg.exp

private theorem hasDerivAt_neg_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-t ^ 2)) (2 * x * Real.exp (-x ^ 2)) x := by
  simpa using (hasDerivAt_exp_neg_sq x).fun_neg

private theorem tendsto_neg_exp_neg_sq :
    Tendsto (fun t : ℝ ↦ -Real.exp (-t ^ 2)) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))).neg

private theorem continuous_rayleighMixRefPDF : Continuous rayleighMixRefPDF := by
  unfold rayleighMixRefPDF rayleighRefPDF
  have hg : Continuous (gaussianPDFReal 0 1) := by simp only [gaussianPDFReal_def]; fun_prop
  exact (continuous_const.mul (by fun_prop)).add (continuous_const.mul hg)

private theorem rayleighMixRefPDF_pos (y : ℝ) : 0 < rayleighMixRefPDF y := by
  unfold rayleighMixRefPDF rayleighRefPDF
  have h1 : 0 ≤ max (2 * y * Real.exp (-y ^ 2)) 0 := le_max_right _ _
  have h2 : 0 < gaussianPDFReal 0 1 y := gaussianPDFReal_pos 0 1 y one_ne_zero
  positivity

private theorem integrable_and_integral_rayleighMixRefPDF :
    Integrable rayleighMixRefPDF volume ∧ ∫ y : ℝ, rayleighMixRefPDF y = 1 := by
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ 2 * x * Real.exp (-x ^ 2)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
      (fun x hx ↦ by have : 0 < x := hx; positivity) tendsto_neg_exp_neg_sq
  have hval_Ioi : ∫ x in Ioi (0 : ℝ), 2 * x * Real.exp (-x ^ 2) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
      (fun x hx ↦ by have : 0 < x := hx; positivity) tendsto_neg_exp_neg_sq]; norm_num
  have hind : rayleighRefPDF = (Ioi (0 : ℝ)).indicator (fun x ↦ 2 * x * Real.exp (-x ^ 2)) := by
    ext x; by_cases hx : 0 < x
    · simp only [rayleighRefPDF, Set.indicator, mem_Ioi, hx, ↓reduceIte,
      max_eq_left_iff]; positivity
    · simp only [rayleighRefPDF, Set.indicator, mem_Ioi, hx, ↓reduceIte, max_eq_right_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hint_ref : Integrable rayleighRefPDF volume := by
    rw [hind]; exact (integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi
  refine ⟨(hint_ref.const_mul _).add ((integrable_gaussianPDFReal 0 1).const_mul _), ?_⟩
  unfold rayleighMixRefPDF
  rw [integral_add (hint_ref.const_mul _) ((integrable_gaussianPDFReal 0 1).const_mul _),
    integral_const_mul, integral_const_mul, hind, integral_indicator measurableSet_Ioi, hval_Ioi,
    integral_gaussianPDFReal_eq_one 0 one_ne_zero]; norm_num

private theorem exists_abs_log_rayleighMixRefPDF_le :
    ∃ C_q > 0, ∀ y : ℝ, |Real.log (rayleighMixRefPDF y)| ≤ C_q * (1 + y ^ 2) := by
  set c_lo := (1 / 1000 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹; have hc_lo : 0 < c_lo := by positivity
  refine ⟨max (max |Real.log c_lo| |Real.log 3|) (1 / 2) + 1, by positivity, fun y ↦ ?_⟩
  have hup : rayleighMixRefPDF y ≤ 3 := by
    unfold rayleighMixRefPDF rayleighRefPDF
    have h1 : max (2 * y * Real.exp (-y ^ 2)) 0 ≤ 2 := by
      refine max_le ?_ (by norm_num)
      by_cases hy : 0 < y
      · have hye : y ≤ Real.exp (y ^ 2) := by
          linarith [sq_nonneg (y - 1 / 2), Real.add_one_le_exp (y ^ 2)]
        have hmul := mul_le_mul_of_nonneg_right hye (Real.exp_nonneg (-y ^ 2))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)).trans (by norm_num)
    have h2 : gaussianPDFReal 0 1 y ≤ 1 := by
      have hsq : 1 ≤ Real.sqrt (2 * Real.pi * 1) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.two_le_pi])
      simpa using (gaussianPDFReal_le_peak 0 zero_lt_one y).trans (inv_le_one_of_one_le₀ hsq)
    linarith
  have hlo : c_lo * Real.exp (-y ^ 2 / 2) ≤ rayleighMixRefPDF y := by
    unfold rayleighMixRefPDF rayleighRefPDF
    have h1 : 0 ≤ max (2 * y * Real.exp (-y ^ 2)) 0 := le_max_right _ _
    have h2 : c_lo * Real.exp (-y ^ 2 / 2) = (1 / 1000 : ℝ) * gaussianPDFReal 0 1 y := by
      dsimp only [c_lo]; simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]; ring
    linarith
  have hlog_lo : Real.log c_lo - (1 / 2) * y ^ 2 ≤ Real.log (rayleighMixRefPDF y) := by
    have h1 := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul hc_lo.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith [show -y ^ 2 / 2 = -((1 / 2) * y ^ 2) by ring]
  exact abs_le_quad_of_bounds hlog_lo (Real.log_le_log (rayleighMixRefPDF_pos y) hup)

private theorem integrable_complexGaussianPDF_one_add_norm_sq :
    Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z * (1 + ‖z‖ ^ 2)) volume := by
  have hv2 : (0 : ℝ) < 1 / 2 := by norm_num
  set g := gaussianPDFReal 0 (1 / 2 : ℝ).toNNReal
  have ha1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2) * g x) volume :=
    ((integrable_gaussianPDFReal 0 _).add (integrable_sq_mul_gaussianPDFReal 0 hv2)).congr
      (Eventually.of_forall fun x ↦ by dsimp only [Pi.add_apply]; ring)
  have ha : Integrable (fun e : ℝ × ℝ ↦ ((1 + e.1 ^ 2) * g e.1) * g e.2) volume :=
    ha1.mul_prod (integrable_gaussianPDFReal 0 _)
  have hb : Integrable (fun e : ℝ × ℝ ↦ g e.1 * (e.2 ^ 2 * g e.2)) volume :=
    (integrable_gaussianPDFReal 0 _).mul_prod (integrable_sq_mul_gaussianPDFReal 0 hv2)
  have hprod : Integrable (fun e : ℝ × ℝ ↦ stdProd2D 1 e * (1 + (e.1 ^ 2 + e.2 ^ 2))) volume :=
    (ha.add hb).congr (Eventually.of_forall fun e ↦ by
      dsimp only [Pi.add_apply, stdProd2D, g]; ring)
  refine ((Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hprod).congr
      (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply, stdProd2D]
  rw [complexGaussianPDF_eq_mul_gaussianPDFReal 0 zero_lt_one z]
  simp only [Complex.zero_re, Complex.zero_im, Complex.measurableEquivRealProd_apply]
  rw [show ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]]

private theorem exp_neg_le_one_sub_add_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u))
      (-1 + t + Real.exp (-t)) t := fun t ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have hb : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
      simpa using (hasDerivAt_pow 2 t).div_const 2
    have hc : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    simpa [sub_eq_add_neg, add_assoc] using (ha.fun_add hb).fun_sub hc
  have hmono : MonotoneOn (fun u : ℝ ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)) (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hderiv t).deriv]; linarith [Real.add_one_le_exp (-t)])
  have h0 := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) hx hx
  simp only [sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero,
    sub_self] at h0
  linarith

private theorem continuous_pow_mul_log {k : ℕ} (hk : 1 ≤ k) :
    Continuous (fun r : ℝ ↦ r ^ k * Real.log r) :=
  ((continuous_pow (k - 1)).mul Real.continuous_negMulLog.neg).congr fun r ↦ by
    dsimp only [Pi.mul_apply, Pi.neg_apply, Real.negMulLog_def]
    rw [neg_mul, neg_neg, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]

private theorem setIntegral_Ioc_pow_mul_log {k : ℕ} (hk : 1 ≤ k) :
    ∫ r in Ioc (0 : ℝ) 1, r ^ k * Real.log r = -((k + 1 : ℝ) ^ 2)⁻¹ := by
  set m : ℝ := k + 1; have hm : 0 < m := by positivity
  set F : ℝ → ℝ := fun r ↦ r ^ (k + 1) / m * (Real.log r - m⁻¹)
  have hderiv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt F (r ^ k * Real.log r) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (k + 1) / m) (r ^ k) r := by
      convert (hasDerivAt_pow (k + 1) r).div_const m using 1
      have hm_ne : m ≠ 0 := hm.ne'
      simp only [m, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log t - m⁻¹) r⁻¹ r := by
      simpa using (Real.hasDerivAt_log hr.1.ne').fun_sub (hasDerivAt_const r m⁻¹)
    convert h1.fun_mul h2 using 1
    have hr_ne : r ≠ 0 := hr.1.ne'; have hm_ne : m ≠ 0 := hm.ne'; rw [pow_succ]; field_simp; ring
  have hlim0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ r ^ k / m * (-Real.negMulLog r)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ k / m * (-Real.negMulLog r)) :=
        ((continuous_pow k).div_const m).mul Real.continuous_negMulLog.neg
      simpa [Real.negMulLog_zero] using
        hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 : Tendsto (fun r : ℝ ↦ r ^ (k + 1) / m * m⁻¹) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ r ^ (k + 1) / m * m⁻¹) := by fun_prop
      simpa [zero_pow (Nat.succ_ne_zero k)] using
        hc.continuousAt (x := (0 : ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [show F = fun r : ℝ ↦ r ^ k / m * (-Real.negMulLog r) - r ^ (k + 1) / m * m⁻¹ by
      ext r; dsimp only [F]; rw [Real.negMulLog_def, pow_succ]; ring]
    simpa using h1.sub h2
  have hlim1 : Tendsto F (𝓝[<] 1) (𝓝 (-m⁻¹ / m)) := by
    have hcont : ContinuousAt F 1 := by dsimp only [F]; fun_prop (disch := norm_num)
    rw [show -m⁻¹ / m = F 1 by simp [F]; ring]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      ((continuous_pow_mul_log hk).intervalIntegrable 0 1) hlim0 hlim1]
  simp only [sub_zero]; field_simp

private theorem neg_integral_rayleigh_mul_log_ref_lt :
    -(∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r)) <
      1 - 2⁻¹ * Real.log 2 := by
  have hderiv3 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ -(t ^ 2 + 1) * Real.exp (-t ^ 2))
      (2 * x ^ 3 * Real.exp (-x ^ 2)) x := fun x _ ↦ by
    convert (((hasDerivAt_pow 2 x).fun_add (hasDerivAt_const x (1 : ℝ))).fun_neg).fun_mul
      (hasDerivAt_exp_neg_sq x) using 1; ring
  have hlim3 : Tendsto (fun t : ℝ ↦ -(t ^ 2 + 1) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun u : ℝ ↦ -(u + 1) * Real.exp (-u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      simpa using (h1.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)).neg.congr
        fun u ↦ by dsimp; ring
    exact hu.comp (tendsto_pow_atTop two_ne_zero)
  have hint3 : IntegrableOn (fun r : ℝ ↦ 2 * r ^ 3 * Real.exp (-r ^ 2)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv3 (fun r hr ↦ by have : 0 < r := hr; positivity) hlim3
  have hval3 : ∫ r in Ioi (0 : ℝ), 2 * r ^ 3 * Real.exp (-r ^ 2) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv3
      (fun r hr ↦ by have : 0 < r := hr; positivity) hlim3]; norm_num
  have hint1 : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2)) (Ioi 0) volume :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
      (fun r hr ↦ by have : 0 < r := hr; positivity) tendsto_neg_exp_neg_sq
  have hval1 : ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
      (fun r hr ↦ by have : 0 < r := hr; positivity) tendsto_neg_exp_neg_sq]; norm_num
  have hcont_exp : Continuous (fun r : ℝ ↦ Real.exp (-r ^ 2)) := by fun_prop
  have hcont_rlog : Continuous (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log r) :=
    (((continuous_const (y := (2 : ℝ))).mul hcont_exp).mul Real.continuous_negMulLog.neg).congr
      fun r ↦ by dsimp only [Pi.mul_apply, Pi.neg_apply, Real.negMulLog_def]; ring
  have hint_log_01 : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log r)
      (Ioc 0 1) volume := hcont_rlog.integrableOn_Ioc
  have hint_log_1inf : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log r)
      (Ioi 1) volume := by
    refine (hint3.mono_set (Ioi_subset_Ioi zero_le_one)).mono' hcont_rlog.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_))
    have hr_pos : 0 < r := lt_trans zero_lt_one hr
    have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr.le
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (show Real.log r ≤ r ^ 2 by
      linarith [Real.log_le_sub_one_of_pos hr_pos, sq_nonneg (r - 1)])
      (by positivity : 0 ≤ 2 * r * Real.exp (-r ^ 2))
    linarith [show 2 * r * Real.exp (-r ^ 2) * r ^ 2 = 2 * r ^ 3 * Real.exp (-r ^ 2) by ring]
  have hint_log : IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log r)
      (Ioi 0) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact hint_log_01.union hint_log_1inf
  have hp_int : ∀ k : ℕ, 1 ≤ k → IntegrableOn (fun r : ℝ ↦ r ^ k * Real.log r) (Ioc 0 1) volume :=
    fun _ hk ↦ (continuous_pow_mul_log hk).integrableOn_Ioc
  have hI01 : -(29 / 72 : ℝ) ≤ ∫ r in Ioc (0 : ℝ) 1, 2 * r * Real.exp (-r ^ 2) * Real.log r := by
    have h12 : IntegrableOn (fun r : ℝ ↦ 2 * (r ^ 1 * Real.log r) - 2 * (r ^ 3 * Real.log r))
        (Ioc 0 1) volume :=
      ((hp_int 1 le_rfl).const_mul 2).sub ((hp_int 3 (by norm_num)).const_mul 2)
    have hpoly_val : ∫ r in Ioc (0 : ℝ) 1,
        ((2 * (r ^ 1 * Real.log r) - 2 * (r ^ 3 * Real.log r)) + r ^ 5 * Real.log r) =
        -(29 / 72 : ℝ) := by
      rw [integral_add h12 (hp_int 5 (by norm_num)),
        integral_sub ((hp_int 1 le_rfl).const_mul 2) ((hp_int 3 (by norm_num)).const_mul 2),
        integral_const_mul, integral_const_mul, setIntegral_Ioc_pow_mul_log (k := 1) le_rfl,
        setIntegral_Ioc_pow_mul_log (k := 3) (by norm_num),
        setIntegral_Ioc_pow_mul_log (k := 5) (by norm_num)]; norm_num
    rw [← hpoly_val]
    refine setIntegral_mono_on (h12.add (hp_int 5 (by norm_num))) hint_log_01 measurableSet_Ioc
      fun r hr ↦ ?_
    have hmul := mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left (exp_neg_le_one_sub_add_sq (sq_nonneg r))
        (by linarith [hr.1] : 0 ≤ 2 * r)) (Real.log_nonpos hr.1.le hr.2)
    linarith [show 2 * (r ^ 1 * Real.log r) - 2 * (r ^ 3 * Real.log r) + r ^ 5 * Real.log r =
      2 * r * (1 - r ^ 2 + (r ^ 2) ^ 2 / 2) * Real.log r by ring]
  have hs2_gt : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hI1_a : (Real.exp (-1) - 2 * Real.exp (-2)) / 4 ≤
      ∫ r in Ioc (1 : ℝ) (Real.sqrt 2), 2 * r * Real.exp (-r ^ 2) * Real.log r := by
    have hval_a : ∫ r in Ioc (1 : ℝ) (Real.sqrt 2),
        2 * r * Real.exp (-r ^ 2) * ((r ^ 2 - 1) / 4) =
        (Real.exp (-1) - 2 * Real.exp (-2)) / 4 := by
      rw [← intervalIntegral.integral_of_le hs2_gt.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ by
          convert ((hasDerivAt_pow 2 x).fun_neg.fun_mul (hasDerivAt_exp_neg_sq x)).div_const 4
            using 1; ring) (Continuous.intervalIntegrable (by fun_prop) _ _),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [← hval_a]
    refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
      (hint_log_1inf.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun r hr ↦ ?_
    have hr_pos : 0 < r := lt_trans zero_lt_one hr.1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hu2 : r ^ 2 ≤ 2 := by
      have := pow_le_pow_left₀ hr_pos.le hr.2 2
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < r ^ 2))
    rw [Real.log_inv, Real.log_pow] at hlog_inv
    have hfrac : (r ^ 2 - 1) / 2 ≤ 1 - (r ^ 2)⁻¹ := by
      rw [show 1 - (r ^ 2)⁻¹ = (r ^ 2 - 1) / r ^ 2 by field_simp]
      exact div_le_div_of_nonneg_left (by nlinarith [hr.1]) (by positivity) hu2
    linarith
  have hI1_b : Real.exp (-2) * (2⁻¹ * Real.log 2) ≤
      ∫ r in Ioi (Real.sqrt 2), 2 * r * Real.exp (-r ^ 2) * Real.log r := by
    have hval_b : ∫ r in Ioi (Real.sqrt 2), 2 * r * Real.exp (-r ^ 2) = Real.exp (-2) := by
      rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_neg_exp_neg_sq x)
        (fun x hx ↦ by have : 0 < x := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hx; positivity)
        tendsto_neg_exp_neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [← hval_b, ← integral_mul_const]
    refine setIntegral_mono_on ((hint1.mono_set (Ioi_subset_Ioi (by positivity))).mul_const _)
      (hint_log_1inf.mono_set (Ioi_subset_Ioi hs2_gt.le)) measurableSet_Ioi fun r hr ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (by
      have : 0 < r := lt_trans (Real.sqrt_pos.mpr zero_lt_two) hr; positivity)
    have hle := Real.log_le_log (Real.sqrt_pos.mpr zero_lt_two) (le_of_lt hr)
    rw [Real.log_sqrt zero_le_two] at hle; linarith
  have hI_log_low : -(29 / 72 : ℝ) + (Real.exp (-1) - 2 * Real.exp (-2)) / 4 +
      Real.exp (-2) * (2⁻¹ * Real.log 2) ≤
      ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log r := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_log_01 hint_log_1inf,
      ← Ioc_union_Ioi_eq_Ioi hs2_gt.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_log_1inf.mono_set Ioc_subset_Ioi_self)
        (hint_log_1inf.mono_set (Ioi_subset_Ioi hs2_gt.le))]
    linarith
  obtain ⟨C_q, hC_q, hlog_q⟩ := exists_abs_log_rayleighMixRefPDF_le
  have hint_q : IntegrableOn
      (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r)) (Ioi 0) volume := by
    refine ((hint1.add hint3).const_mul C_q).mono'
      (((continuous_const.mul continuous_id).mul hcont_exp).mul
        (continuous_rayleighMixRefPDF.log fun y ↦ (rayleighMixRefPDF_pos y).ne')
        ).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun r hr ↦ ?_))
    have hr_pos : 0 < r := hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left (hlog_q r) (by positivity : 0 ≤
      2 * r * Real.exp (-r ^ 2))
    have hrew : C_q * ((2 * r * Real.exp (-r ^ 2)) + 2 * r ^ 3 * Real.exp (-r ^ 2)) =
        2 * r * Real.exp (-r ^ 2) * (C_q * (1 + r ^ 2)) := by ring
    simpa only [Pi.add_apply, hrew] using hmul
  have hlow_q : (Real.log (999 / 1000) + Real.log 2) +
      (∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log r) - 1 ≤
      ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r) := by
    have h1c := hint1.const_mul (Real.log (999 / 1000) + Real.log 2)
    have h12 := h1c.add hint_log
    have hfun_val : ∫ r in Ioi (0 : ℝ),
        (((Real.log (999 / 1000) + Real.log 2) * (2 * r * Real.exp (-r ^ 2)) +
        2 * r * Real.exp (-r ^ 2) * Real.log r) - 2 * r ^ 3 * Real.exp (-r ^ 2)) =
        (Real.log (999 / 1000) + Real.log 2) +
        (∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log r) - 1 := by
      rw [integral_sub
          (f := fun r : ℝ ↦ (Real.log (999 / 1000) + Real.log 2) * (2 * r * Real.exp (-r ^ 2)) +
            2 * r * Real.exp (-r ^ 2) * Real.log r)
          (g := fun r : ℝ ↦ 2 * r ^ 3 * Real.exp (-r ^ 2)) h12 hint3,
        integral_add
          (f := fun r : ℝ ↦ (Real.log (999 / 1000) + Real.log 2) * (2 * r * Real.exp (-r ^ 2)))
          (g := fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2) * Real.log r) h1c hint_log,
        integral_const_mul, hval1, hval3, mul_one]
    rw [← hfun_val]
    refine setIntegral_mono_on (h12.sub hint3) hint_q measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hq_ge : (999 / 1000 : ℝ) * (2 * r * Real.exp (-r ^ 2)) ≤ rayleighMixRefPDF r := by
      unfold rayleighMixRefPDF rayleighRefPDF; rw [max_eq_left (by positivity)]
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000) (gaussianPDFReal_nonneg 0 1 r)]
    have hlog_ge : Real.log (999 / 1000) + Real.log 2 + Real.log r - r ^ 2 ≤
        Real.log (rayleighMixRefPDF r) := by
      have h1 := Real.log_le_log (by positivity) hq_ge
      rw [Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul (by norm_num) hr_pos.ne', Real.log_exp] at h1; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * r * Real.exp (-r ^ 2))
    linarith [show 2 * r * Real.exp (-r ^ 2) *
        (Real.log (999 / 1000) + Real.log 2 + Real.log r - r ^ 2) =
      (Real.log (999 / 1000) + Real.log 2) * (2 * r * Real.exp (-r ^ 2)) +
        2 * r * Real.exp (-r ^ 2) * Real.log r - 2 * r ^ 3 * Real.exp (-r ^ 2) by ring]
  have hlog999 : -(1 / 999 : ℝ) ≤ Real.log (999 / 1000) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000 / 999)
    rw [show (1000 / 999 : ℝ) = (999 / 1000)⁻¹ by norm_num, Real.log_inv] at h1; linarith
  set e := Real.exp 1
  have he_gt : (2.718 : ℝ) < e := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : e < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he_pos : 0 < e := Real.exp_pos 1
  have hl_gt : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have he2 : Real.exp (-2) = (e ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
  have hnum : (1 / 999 : ℝ) + 29 / 72 - (Real.exp (-1) - 2 * Real.exp (-2)) / 4 -
      Real.exp (-2) * (2⁻¹ * Real.log 2) < 2⁻¹ * Real.log 2 := by
    rw [Real.exp_neg 1, he2]
    refine lt_of_mul_lt_mul_right ?_ (by positivity : (0 : ℝ) ≤ 4 * e ^ 2)
    rw [show ((1 / 999 : ℝ) + 29 / 72 - (e⁻¹ - 2 * (e ^ 2)⁻¹) / 4 -
        (e ^ 2)⁻¹ * (2⁻¹ * Real.log 2)) * (4 * e ^ 2) =
        (1 / 999 + 29 / 72) * 4 * e ^ 2 - e + 2 - 2 * Real.log 2 by field_simp; ring]
    nlinarith
  linarith

private theorem integral_gaussianPDFReal_mul {μ v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    ∫ y : ℝ, gaussianPDFReal μ v.toNNReal y * f y =
      ∫ u : ℝ, gaussianPDFReal 0 1 u * f (μ + Real.sqrt v * u) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have h1 : ∫ u : ℝ, gaussianPDFReal 0 1 u * f (μ + Real.sqrt v * u) =
      ∫ u : ℝ, Real.sqrt v * (gaussianPDFReal μ v.toNNReal (μ + Real.sqrt v * u) *
        f (μ + Real.sqrt v * u)) := integral_congr_ae (Eventually.of_forall fun u ↦ by
    dsimp only
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one μ v.toNNReal
      (μ + Real.sqrt v * u), Real.coe_toNNReal v hv.le]
    have hs_ne : Real.sqrt v ≠ 0 := hs.ne'
    rw [show (μ + Real.sqrt v * u - μ) / Real.sqrt v = u by field_simp; ring]; field_simp)
  rw [h1, integral_const_mul, Measure.integral_comp_mul_left (g := fun t : ℝ ↦
      gaussianPDFReal μ v.toNNReal (μ + t) * f (μ + t)),
    integral_add_left_eq_self (fun y : ℝ ↦ gaussianPDFReal μ v.toNNReal y * f y) μ,
    smul_eq_mul, abs_inv, abs_of_pos hs, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

private noncomputable def rayleighCompBound (C_q : ℝ) (p : ℂ × ℝ) : ℝ :=
  C_q * (complexGaussianPDF 0 1 p.1 * (1 + 2 * ‖p.1‖ ^ 2) * gaussianPDFReal 0 1 p.2 +
    complexGaussianPDF 0 1 p.1 * (2 * p.2 ^ 2 * gaussianPDFReal 0 1 p.2))

private theorem integrable_rayleighCompBound (C_q : ℝ) :
    Integrable (rayleighCompBound C_q) (volume.prod volume) := by
  have ha : Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z * (1 + 2 * ‖z‖ ^ 2)) volume :=
    (integrable_complexGaussianPDF_one_add_norm_sq.const_mul 2).mono'
      (by simp only [complexGaussianPDF_def]; fun_prop) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z) (by positivity))]
        nlinarith [complexGaussianPDF_nonneg 0 zero_le_one z, sq_nonneg ‖z‖])
  have hb : Integrable (fun z : ℂ ↦ complexGaussianPDF 0 1 z) volume :=
    ((Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding).mpr (integrable_stdProd2D 1)).congr
      (Eventually.of_forall fun z ↦ by
        simp [stdProd2D, complexGaussianPDF_eq_mul_gaussianPDFReal 0 zero_lt_one z])
  have hc : Integrable (fun u : ℝ ↦ 2 * u ^ 2 * gaussianPDFReal 0 1 u) volume := by
    simpa [mul_assoc] using (integrable_sq_mul_gaussianPDFReal 0 zero_lt_one).const_mul 2
  exact ((ha.mul_prod (integrable_gaussianPDFReal 0 1)).add (hb.mul_prod hc)).const_mul C_q

private theorem norm_rayleighCompIntegrand_le {C_q : ℝ} (hC_q : 0 < C_q)
    (hlog_q : ∀ y : ℝ, |Real.log (rayleighMixRefPDF y)| ≤ C_q * (1 + y ^ 2))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (p : ℂ × ℝ) :
    ‖complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
      Real.log (rayleighMixRefPDF (‖p.1‖ + Real.sqrt ε * p.2))‖ ≤ rayleighCompBound C_q p := by
  have hnn : 0 ≤ complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 :=
    mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one p.1) (gaussianPDFReal_nonneg 0 1 p.2)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  have hsq : (‖p.1‖ + Real.sqrt ε * p.2) ^ 2 ≤ 2 * ‖p.1‖ ^ 2 + 2 * p.2 ^ 2 := by
    have hε2 : (Real.sqrt ε * p.2) ^ 2 ≤ p.2 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.1.le]; nlinarith [hε.2, sq_nonneg p.2]
    nlinarith [sq_nonneg (‖p.1‖ - Real.sqrt ε * p.2)]
  have hlog_le : |Real.log (rayleighMixRefPDF (‖p.1‖ + Real.sqrt ε * p.2))| ≤
      C_q * (1 + 2 * ‖p.1‖ ^ 2 + 2 * p.2 ^ 2) :=
    (hlog_q _).trans (mul_le_mul_of_nonneg_left (by linarith) hC_q.le)
  calc _ ≤ complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
          (C_q * (1 + 2 * ‖p.1‖ ^ 2 + 2 * p.2 ^ 2)) := mul_le_mul_of_nonneg_left hlog_le hnn
    _ = rayleighCompBound C_q p := by dsimp only [rayleighCompBound]; ring

private theorem rayleighNoisyEntropy_le_neg_integral_comp {C_q : ℝ} (hC_q : 0 < C_q)
    (hlog_q : ∀ y : ℝ, |Real.log (rayleighMixRefPDF y)| ≤ C_q * (1 + y ^ 2))
    (hq_int : Integrable rayleighMixRefPDF volume) (hq_one : ∫ y : ℝ, rayleighMixRefPDF y = 1)
    (hlogq_cont : Continuous (fun y : ℝ ↦ Real.log (rayleighMixRefPDF y)))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    rayleighNoisyEntropy ε ≤
      -∫ p : ℂ × ℝ, complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
        Real.log (rayleighMixRefPDF (‖p.1‖ + Real.sqrt ε * p.2)) := by
  have hε_pos : 0 < ε := hε.1
  have hε_ne : ε.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hε_pos).ne'
  have hp_eq : rayleighNoisyPDF ε = envCondDensity1D 0 1 ε 0 :=
    funext (rayleighNoisyPDF_eq_envCondDensity1D ε)
  have hp_int : Integrable (rayleighNoisyPDF ε) volume :=
    hp_eq ▸ integrable_envCondDensity1D hε_pos 0
  have hp_one : ∫ y : ℝ, rayleighNoisyPDF ε y = 1 :=
    hp_eq ▸ integral_envCondDensity1D_eq_one zero_lt_one hε_pos 0
  have hp_logp : Integrable (fun y : ℝ ↦
      rayleighNoisyPDF ε y * Real.log (rayleighNoisyPDF ε y)) volume :=
    hp_eq ▸ integrable_envCondDensity1D_mul_log ⟨le_rfl, zero_le_one⟩ zero_lt_one hε_pos le_rfl
  obtain ⟨C₁, _, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp zero_lt_one hε_pos
  have hp_logq : Integrable (fun y : ℝ ↦
      rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y)) volume := by
    have hcont : Continuous (fun y : ℝ ↦ rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y)) :=
      hp_eq ▸ (continuous_envCondDensity1D 0 1 hε_pos 0).mul hlogq_cont
    refine ((integrable_one_add_sq_mul_exp_neg_mul_sq hc₁).const_mul (C₁ * C_q)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, hp_eq,
      abs_of_pos (envCondDensity1D_pos zero_lt_one hε_pos 0 y)]
    calc _ ≤ (C₁ * Real.exp (-c₁ * y ^ 2)) * (C_q * (1 + y ^ 2)) :=
          mul_le_mul (htail 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_lt_one, le_rfl⟩ 0 le_rfl y)
            (hlog_q y) (abs_nonneg _) (by positivity)
      _ = C₁ * C_q * ((1 + y ^ 2) * Real.exp (-c₁ * y ^ 2)) := by ring
  have hgibbs_le : rayleighNoisyEntropy ε ≤
      -∫ y : ℝ, rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y) := by
    have hqp_int := hq_int.sub hp_int
    rw [rayleighNoisyEntropy_def, ← integral_neg]
    calc _ ≤ ∫ y : ℝ, ((rayleighMixRefPDF y - rayleighNoisyPDF ε y) -
            rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y)) :=
          integral_mono hp_logp.neg (hqp_int.sub hp_logq) fun y ↦ neg_mul_log_le_gibbs
            (hp_eq ▸ envCondDensity1D_pos zero_lt_one hε_pos 0 y) (rayleighMixRefPDF_pos y)
      _ = -∫ y, rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y) := by
          rw [integral_sub (f := fun y : ℝ ↦ rayleighMixRefPDF y - rayleighNoisyPDF ε y)
              (g := fun y : ℝ ↦ rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y))
              hqp_int hp_logq,
            integral_sub (f := rayleighMixRefPDF) (g := rayleighNoisyPDF ε) hq_int hp_int,
            hq_one, hp_one]; ring
  have hcont_zy : Continuous (fun p : ℂ × ℝ ↦
      complexGaussianPDF 0 1 p.1 * gaussianPDFReal ‖p.1‖ ε.toNNReal p.2 *
        Real.log (rayleighMixRefPDF p.2)) := by
    simp only [complexGaussianPDF_def, gaussianPDFReal_def]
    exact (Continuous.mul (by fun_prop) (by fun_prop)).mul (hlogq_cont.comp continuous_snd)
  have hpt_zy : ∀ z : ℂ, ∀ y : ℝ, ‖complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y *
        Real.log (rayleighMixRefPDF y)‖ ≤ complexGaussianPDF 0 1 z * C_q *
        (gaussianPDFReal ‖z‖ ε.toNNReal y + y ^ 2 * gaussianPDFReal ‖z‖ ε.toNNReal y) :=
    fun z y ↦ by
      have hnn := mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z)
        (gaussianPDFReal_nonneg ‖z‖ ε.toNNReal y)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
      calc _ ≤ complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y * (C_q * (1 + y ^ 2)) :=
            mul_le_mul_of_nonneg_left (hlog_q y) hnn
        _ = _ := by ring
  have hint_zy : Integrable (fun p : ℂ × ℝ ↦ complexGaussianPDF 0 1 p.1 *
      gaussianPDFReal ‖p.1‖ ε.toNNReal p.2 * Real.log (rayleighMixRefPDF p.2))
      (volume.prod volume) := by
    have hbound_y : ∀ z : ℂ, Integrable (fun y : ℝ ↦ complexGaussianPDF 0 1 z * C_q *
        (gaussianPDFReal ‖z‖ ε.toNNReal y + y ^ 2 * gaussianPDFReal ‖z‖ ε.toNNReal y)) volume :=
      fun z ↦ ((integrable_gaussianPDFReal ‖z‖ ε.toNNReal).add
        (integrable_sq_mul_gaussianPDFReal ‖z‖ hε_pos)).const_mul _
    rw [integrable_prod_iff hcont_zy.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun z ↦ (hbound_y z).mono'
      (hcont_zy.comp ((continuous_const (y := z)).prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ hpt_zy z y),
      (integrable_complexGaussianPDF_one_add_norm_sq.const_mul (C_q * (1 + ε))).mono'
        hcont_zy.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (Eventually.of_forall fun z ↦ ?_)⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have hint_y : Integrable (fun y : ℝ ↦ ‖complexGaussianPDF 0 1 z *
        gaussianPDFReal ‖z‖ ε.toNNReal y * Real.log (rayleighMixRefPDF y)‖) volume :=
      (hbound_y z).mono'
        ((hcont_zy.comp ((continuous_const (y := z)).prodMk continuous_id)).norm
          ).aestronglyMeasurable (Eventually.of_forall fun y ↦ by rw [norm_norm]; exact hpt_zy z y)
    calc _ ≤ ∫ y : ℝ, complexGaussianPDF 0 1 z * C_q *
            (gaussianPDFReal ‖z‖ ε.toNNReal y + y ^ 2 * gaussianPDFReal ‖z‖ ε.toNNReal y) :=
          integral_mono hint_y (hbound_y z) (hpt_zy z)
      _ = complexGaussianPDF 0 1 z * C_q * (1 + (ε + ‖z‖ ^ 2)) := by
          rw [integral_const_mul, integral_add (integrable_gaussianPDFReal ‖z‖ ε.toNNReal)
              (integrable_sq_mul_gaussianPDFReal ‖z‖ hε_pos),
            integral_gaussianPDFReal_eq_one ‖z‖ hε_ne, integral_sq_mul_gaussianPDFReal ‖z‖ hε_pos]
      _ ≤ C_q * (1 + ε) * (complexGaussianPDF 0 1 z * (1 + ‖z‖ ^ 2)) := by
          have h1 : 1 + (ε + ‖z‖ ^ 2) ≤ (1 + ε) * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg ‖z‖]
          linarith [mul_le_mul_of_nonneg_left h1
            (mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one z) hC_q.le)]
  have hint_zu : Integrable (fun p : ℂ × ℝ ↦ complexGaussianPDF 0 1 p.1 *
      gaussianPDFReal 0 1 p.2 * Real.log (rayleighMixRefPDF (‖p.1‖ + Real.sqrt ε * p.2)))
      (volume.prod volume) :=
    (integrable_rayleighCompBound C_q).mono' (by
      simp only [complexGaussianPDF_def, gaussianPDFReal_def]
      exact ((Continuous.mul (by fun_prop) (by fun_prop)).mul
        (hlogq_cont.comp (by fun_prop))).aestronglyMeasurable)
      (Eventually.of_forall (norm_rayleighCompIntegrand_le hC_q hlog_q hε))
  refine hgibbs_le.trans_eq ?_; congr 1
  calc ∫ y : ℝ, rayleighNoisyPDF ε y * Real.log (rayleighMixRefPDF y)
      = ∫ y : ℝ, ∫ z : ℂ, complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y *
          Real.log (rayleighMixRefPDF y) := integral_congr_ae (Eventually.of_forall fun y ↦ by
            dsimp only; rw [rayleighNoisyPDF_def, ← integral_mul_const])
    _ = ∫ z : ℂ, ∫ y : ℝ, complexGaussianPDF 0 1 z * gaussianPDFReal ‖z‖ ε.toNNReal y *
          Real.log (rayleighMixRefPDF y) := (integral_integral_swap hint_zy).symm
    _ = ∫ z : ℂ, ∫ u : ℝ, complexGaussianPDF 0 1 z * gaussianPDFReal 0 1 u *
          Real.log (rayleighMixRefPDF (‖z‖ + Real.sqrt ε * u)) :=
        integral_congr_ae (Eventually.of_forall fun z ↦ by
          dsimp only; simp_rw [mul_assoc]
          rw [integral_const_mul, integral_gaussianPDFReal_mul hε_pos
            (fun y ↦ Real.log (rayleighMixRefPDF y)), ← integral_const_mul])
    _ = _ := (integral_prod _ hint_zu).symm

/-- **Rayleigh-plus-vanishing-noise differential entropy upper bound** (Appendix B, Eq. (B.2)):
as $\varepsilon \to 0^+$, `rayleighNoisyEntropy ε` is eventually strictly less than
$1 - \frac{1}{2}\ln 2$. -/
theorem eventually_rayleighNoisyEntropy_lt :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, rayleighNoisyEntropy ε < 1 - 2⁻¹ * Real.log 2 := by
  obtain ⟨hq_int, hq_one⟩ := integrable_and_integral_rayleighMixRefPDF
  obtain ⟨C_q, hC_q, hlog_q⟩ := exists_abs_log_rayleighMixRefPDF_le
  have hlogq_cont : Continuous (fun y : ℝ ↦ Real.log (rayleighMixRefPDF y)) :=
    continuous_rayleighMixRefPDF.log fun y ↦ (rayleighMixRefPDF_pos y).ne'
  have hpolar : ∫ z : ℂ, complexGaussianPDF 0 1 z * Real.log (rayleighMixRefPDF ‖z‖) =
      ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r) := by
    rw [← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi from Complex.polarCoord_target]
    have hcongr : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • (complexGaussianPDF 0 1 (Complex.polarCoord.symm p) *
          Real.log (rayleighMixRefPDF ‖Complex.polarCoord.symm p‖)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          (p.1 * (Real.pi⁻¹ * Real.exp (-p.1 ^ 2) * Real.log (rayleighMixRefPDF p.1))) *
            (1 : ℝ) := by
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
      have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
        rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
      have hns : Complex.normSq (Complex.polarCoord.symm p) = p.1 ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hnorm]
      simp only [smul_eq_mul, mul_one, complexGaussianPDF_def, sub_zero, div_one, hnorm, hns]
    rw [hcongr, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      setIntegral_prod_mul (f := fun r ↦ r * (Real.pi⁻¹ * Real.exp (-r ^ 2) *
        Real.log (rayleighMixRefPDF r))) (g := fun _ : ℝ ↦ (1 : ℝ)),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]),
      show Real.pi - -Real.pi = 2 * Real.pi by ring, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'; field_simp
  set F : ℝ → ℂ × ℝ → ℝ := fun ε p ↦ complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
    Real.log (rayleighMixRefPDF (‖p.1‖ + Real.sqrt ε * p.2))
  have hlim_F : Tendsto (fun ε : ℝ ↦ ∫ p : ℂ × ℝ, F ε p) (𝓝[>] 0)
      (𝓝 (∫ p : ℂ × ℝ, complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
        Real.log (rayleighMixRefPDF ‖p.1‖))) :=
    tendsto_integral_filter_of_dominated_convergence (rayleighCompBound C_q)
      (Eventually.of_forall fun ε ↦ by
        dsimp only [F]; simp only [complexGaussianPDF_def, gaussianPDFReal_def]
        exact ((Continuous.mul (by fun_prop) (by fun_prop)).mul
          (hlogq_cont.comp (by fun_prop))).aestronglyMeasurable)
      (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
          exact Eventually.of_forall (norm_rayleighCompIntegrand_le hC_q hlog_q hε))
      (integrable_rayleighCompBound C_q)
      (Eventually.of_forall fun p ↦ by
        have hcont : Continuous (fun ε : ℝ ↦ F ε p) :=
          continuous_const.mul (hlogq_cont.comp
            (continuous_const.add (Real.continuous_sqrt.mul continuous_const)))
        simpa [F] using hcont.continuousAt (x := (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds)
  have hlim_val : ∫ p : ℂ × ℝ, complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
      Real.log (rayleighMixRefPDF ‖p.1‖) =
      ∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r) := by
    rw [show (fun p : ℂ × ℝ ↦ complexGaussianPDF 0 1 p.1 * gaussianPDFReal 0 1 p.2 *
        Real.log (rayleighMixRefPDF ‖p.1‖)) = fun p : ℂ × ℝ ↦
        (complexGaussianPDF 0 1 p.1 * Real.log (rayleighMixRefPDF ‖p.1‖)) *
          gaussianPDFReal 0 1 p.2 by ext p; ring,
      show (volume : Measure (ℂ × ℝ)) = volume.prod volume from rfl,
      integral_prod_mul (f := fun z : ℂ ↦ complexGaussianPDF 0 1 z *
        Real.log (rayleighMixRefPDF ‖z‖)) (g := gaussianPDFReal 0 1),
      integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one, hpolar]
  have hlim_neg : Tendsto (fun ε : ℝ ↦ -∫ p : ℂ × ℝ, F ε p) (𝓝[>] 0)
      (𝓝 (-(∫ r in Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2) * Real.log (rayleighMixRefPDF r)))) := by
    have hneg := hlim_F.neg; rwa [hlim_val] at hneg
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hlim_neg.eventually (gt_mem_nhds neg_integral_rayleigh_mul_log_ref_lt)] with ε hε hlt
  exact lt_of_le_of_lt
    (rayleighNoisyEntropy_le_neg_integral_comp hC_q hlog_q hq_int hq_one hlogq_cont hε) hlt

end Papers.arxiv_2203_00909
