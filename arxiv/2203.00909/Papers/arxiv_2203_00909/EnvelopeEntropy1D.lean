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

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_00909.SignalModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# One-Dimensional Shifted-Envelope-Plus-Gaussian Differential Entropy Limits

This module proves the one-dimensional shifted-envelope-plus-Gaussian differential entropy
estimates needed for the high-SNR asymptotic analysis of the splitting receiver in Yanyan Wang,
Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and Coherent Detection"*
(`arXiv:2203.00909v1`):

- **Shifted planar envelope perturbation (`envShift`)**: planar triangle inequality, uniform linear
  perturbation bound, second-order linearization bound, and pointwise linearization limit as
  $r \to \infty$.
- **Shifted-envelope-plus-Gaussian conditional density and entropy (`envCondDensity1D`,
  `envCondEntropy1D`, `limEnvCondEntropy1D`)**: for radial baseline $r \ge 0$, splitting ratio
  $\rho \in [0, 1]$, posterior complex variance $v_{\mathrm{post}} > 0$, and rectifier noise
  variance $v_r > 0$, we establish continuity, strict positivity, uniform peak and Gaussian tail
  bounds, uniform quadratic log bounds, integrability, normalization, a universal Gaussian
  maximum-entropy upper bound, the centered 1D Gaussian entropy identity, and the uniform high-$r$
  limit
  $\mathrm{envCondEntropy1D}(\rho, v_{\mathrm{post}}, v_r, r) \to
  \frac{1}{2}\ln\bigl(2\pi e((1-\rho)\frac{v_{\mathrm{post}}}{2} + v_r)\bigr)$.

All results are proved under standard Lean axioms.
-/

public section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Elementary Bounds for the Shifted Envelope `envShift` -/

/-- Shifted planar envelope perturbation
$\sqrt{(r + e_1)^2 + e_2^2} - r$ around radial baseline $r$. -/
noncomputable def envShift (r e₁ e₂ : ℝ) : ℝ :=
  Real.sqrt ((r + e₁) ^ 2 + e₂ ^ 2) - r

/-- Definitional unfolding of `envShift`. -/
theorem envShift_def (r e₁ e₂ : ℝ) :
    envShift r e₁ e₂ = Real.sqrt ((r + e₁) ^ 2 + e₂ ^ 2) - r := by rfl

/-- Planar triangle inequality: $|\sqrt{(r + e_1)^2 + e_2^2} - r| \le \sqrt{e_1^2 + e_2^2}$
for every $r \ge 0$. -/
theorem abs_envShift_le {r : ℝ} (hr : 0 ≤ r) (e₁ e₂ : ℝ) :
    |envShift r e₁ e₂| ≤ Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
  rw [envShift_def, abs_le]
  set s := Real.sqrt (e₁ ^ 2 + e₂ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = e₁ ^ 2 + e₂ ^ 2 := Real.sq_sqrt (by positivity)
  have he₁_le : |e₁| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have ⟨h1, h2⟩ := abs_le.mp he₁_le
  refine ⟨?_, by linarith [Real.sqrt_le_iff.mpr (show 0 ≤ r + s ∧ (r + e₁) ^ 2 + e₂ ^ 2 ≤
    (r + s) ^ 2 from ⟨by linarith, by nlinarith⟩)]⟩
  by_cases hsr : r - s ≤ 0
  · linarith [Real.sqrt_nonneg ((r + e₁) ^ 2 + e₂ ^ 2)]
  · push Not at hsr
    linarith [Real.le_sqrt_of_sq_le (show (r - s) ^ 2 ≤ (r + e₁) ^ 2 + e₂ ^ 2 by nlinarith)]

/-- Uniform bound $|\mathrm{envShift}(r, e_1, e_2) - e_1| \le 2\sqrt{e_1^2 + e_2^2}$
for $r \ge 0$. -/
theorem abs_envShift_sub_le {r : ℝ} (hr : 0 ≤ r) (e₁ e₂ : ℝ) :
    |envShift r e₁ e₂ - e₁| ≤ 2 * Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
  have he₁ : |e₁| ≤ Real.sqrt (e₁ ^ 2 + e₂ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  linarith [abs_sub (envShift r e₁ e₂) e₁, abs_envShift_le hr e₁ e₂]

/-- Second-order linearization bound: when $r + e_1 > 0$,
$|\mathrm{envShift}(r, e_1, e_2) - e_1| \le \frac{e_2^2}{2(r + e_1)}$. -/
theorem abs_envShift_sub_le_div (r e₁ e₂ : ℝ) (hre : 0 < r + e₁) :
    |envShift r e₁ e₂ - e₁| ≤ e₂ ^ 2 / (2 * (r + e₁)) := by
  rw [envShift_def]
  set a := r + e₁; set b := Real.sqrt (a ^ 2 + e₂ ^ 2)
  have hba : a ≤ b := by rw [← Real.sqrt_sq hre.le]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [show b - r - e₁ = b - a by ring, abs_of_nonneg (sub_nonneg.mpr hba)]
  have hprod : (b - a) * (b + a) = e₂ ^ 2 := by
    have : b ^ 2 = a ^ 2 + e₂ ^ 2 := Real.sq_sqrt (by positivity); nlinarith
  rw [(eq_div_iff (by linarith : b + a ≠ 0)).mpr hprod]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)

/-- Pointwise linearization limit: $\mathrm{envShift}(r, e_1, e_2) \to e_1$ as $r \to \infty$. -/
theorem tendsto_envShift (e₁ e₂ : ℝ) :
    Tendsto (fun r ↦ envShift r e₁ e₂) atTop (𝓝 e₁) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun r : ℝ ↦ e₂ ^ 2 / (2 * (r + e₁))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop zero_lt_two (tendsto_id.atTop_add tendsto_const_nhds))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop (-e₁)] with r hr
  rw [Real.norm_eq_abs]; exact abs_envShift_sub_le_div r e₁ e₂ (by linarith)

private theorem abs_envShift_sub_le_inv_mul_sq {r : ℝ} (hr : 0 < r) (e₁ e₂ : ℝ) :
    |envShift r e₁ e₂ - e₁| ≤ (8 / r) * (e₁ ^ 2 + e₂ ^ 2) := by
  by_cases h : -(r / 2) ≤ e₁
  · have h1 := (abs_envShift_sub_le_div r e₁ e₂ (by linarith)).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) hr (by linarith))
    rw [div_eq_mul_inv] at h1 ⊢
    nlinarith [inv_nonneg.mpr hr.le, sq_nonneg e₁, sq_nonneg e₂]
  · push Not at h
    have he₁_abs : r / 2 ≤ |e₁| := by linarith [neg_le_abs e₁]
    have hsqrt : Real.sqrt (e₁ ^ 2 + e₂ ^ 2) ≤ |e₁| + |e₂| :=
      Real.sqrt_le_iff.mpr ⟨by positivity,
        by nlinarith [sq_abs e₁, sq_abs e₂, abs_nonneg e₁, abs_nonneg e₂]⟩
    have h1 : 1 ≤ 2 * |e₁| / r := (le_div_iff₀ hr).mpr (by linarith)
    have hmul : |e₁| * (|e₁| + |e₂|) ≤ 2 * (e₁ ^ 2 + e₂ ^ 2) := by
      nlinarith [sq_abs e₁, sq_abs e₂, sq_nonneg (|e₁| - |e₂|)]
    calc
      |envShift r e₁ e₂ - e₁| ≤ 2 * (|e₁| + |e₂|) := by linarith [abs_envShift_sub_le hr.le e₁ e₂]
      _ ≤ (2 * |e₁| / r) * (2 * (|e₁| + |e₂|)) := by
          simpa using mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (|e₁| + |e₂|))
      _ = (4 / r) * (|e₁| * (|e₁| + |e₂|)) := by ring
      _ ≤ (4 / r) * (2 * (e₁ ^ 2 + e₂ ^ 2)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (8 / r) * (e₁ ^ 2 + e₂ ^ 2) := by ring

/-! ### 2. Shifted-Envelope-Plus-Gaussian Density and Basic Properties -/

/-- One-dimensional conditional density of the shifted envelope plus Gaussian noise. -/
noncomputable def envCondDensity1D (ρ v_post v_r r y : ℝ) : ℝ :=
  ∫ e : ℝ × ℝ,
    gaussianPDFReal 0 (v_post / 2).toNNReal e.1 *
      gaussianPDFReal 0 (v_post / 2).toNNReal e.2 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y

/-- Definitional unfolding of `envCondDensity1D`. -/
theorem envCondDensity1D_def (ρ v_post v_r r y : ℝ) :
    envCondDensity1D ρ v_post v_r r y =
      ∫ e : ℝ × ℝ,
        gaussianPDFReal 0 (v_post / 2).toNNReal e.1 *
          gaussianPDFReal 0 (v_post / 2).toNNReal e.2 *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y := by rfl

/-- One-dimensional differential entropy (in nats) of `envCondDensity1D`. -/
noncomputable def envCondEntropy1D (ρ v_post v_r r : ℝ) : ℝ :=
  -∫ y : ℝ, envCondDensity1D ρ v_post v_r r y * Real.log (envCondDensity1D ρ v_post v_r r y)

/-- Definitional unfolding of `envCondEntropy1D`. -/
theorem envCondEntropy1D_def (ρ v_post v_r r : ℝ) :
    envCondEntropy1D ρ v_post v_r r =
      -∫ y : ℝ, envCondDensity1D ρ v_post v_r r y *
        Real.log (envCondDensity1D ρ v_post v_r r y) := by rfl

/-- Limiting Gaussian differential entropy (in nats) as $r \to \infty$:
$\frac{1}{2}\ln\bigl(2\pi e\,((1 - \rho)\frac{v_{\mathrm{post}}}{2} + v_r)\bigr)$. -/
noncomputable def limEnvCondEntropy1D (ρ v_post v_r : ℝ) : ℝ :=
  2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (v_post / 2) + v_r))

/-- Definitional unfolding of `limEnvCondEntropy1D`. -/
theorem limEnvCondEntropy1D_def (ρ v_post v_r : ℝ) :
    limEnvCondEntropy1D ρ v_post v_r =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * (v_post / 2) + v_r)) := by rfl

private noncomputable def stdProd2D (v : ℝ) (e : ℝ × ℝ) : ℝ :=
  gaussianPDFReal 0 (v / 2).toNNReal e.1 * gaussianPDFReal 0 (v / 2).toNNReal e.2

private theorem stdProd2D_nonneg (v : ℝ) (e : ℝ × ℝ) : 0 ≤ stdProd2D v e :=
  mul_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)

private theorem gaussianPDFReal_le_peak (μ : ℝ) {v : ℝ} (hv : 0 < v) (y : ℝ) :
    gaussianPDFReal μ v.toNNReal y ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  simp only [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]
  have h1 : Real.exp (-(y - μ) ^ 2 / (2 * v)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by linarith))
  simpa using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹)

private theorem log_gaussianPDFReal_zero {v : ℝ} (hv : 0 < v) (y : ℝ) :
    Real.log (gaussianPDFReal 0 v.toNNReal y) =
      -(2⁻¹ * Real.log (2 * Real.pi * v)) - (2 * v)⁻¹ * y ^ 2 := by
  simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal v hv.le]
  rw [Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
    (Real.exp_pos _).ne', Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
  ring

private theorem abs_le_quad_of_bounds {a b c x y : ℝ}
    (hlo : a - c * y ^ 2 ≤ x) (hhi : x ≤ b) :
    |x| ≤ (max (max |a| |b|) c + 1) * (1 + y ^ 2) := by
  set M := max (max |a| |b|) c + 1
  have ha : |a| ≤ M := by linarith [le_max_left |a| |b|, le_max_left (max |a| |b|) c]
  have hb : |b| ≤ M := by linarith [le_max_right |a| |b|, le_max_left (max |a| |b|) c]
  have hcM : c ≤ M := by linarith [le_max_right (max |a| |b|) c]
  have hM : 0 ≤ M := by linarith [abs_nonneg a]
  rw [abs_le]
  exact ⟨by have := neg_le_of_abs_le ha; nlinarith [sq_nonneg y],
    by have := le_of_abs_le hb; nlinarith [sq_nonneg y]⟩

private theorem integrable_stdProd2D (v : ℝ) : Integrable (stdProd2D v) volume :=
  (integrable_gaussianPDFReal 0 (v / 2).toNNReal).mul_prod
    (integrable_gaussianPDFReal 0 (v / 2).toNNReal)

private theorem integral_stdProd2D {v : ℝ} (hv : 0 < v) : ∫ e : ℝ × ℝ, stdProd2D v e = 1 := by
  have hne : (v / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (half_pos hv)).ne'
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  change ∫ e : ℝ × ℝ, gaussianPDFReal 0 (v / 2).toNNReal e.1 *
    gaussianPDFReal 0 (v / 2).toNNReal e.2 ∂(volume.prod volume) = 1
  rw [integral_prod_mul (f := gaussianPDFReal 0 (v / 2).toNNReal)
    (g := gaussianPDFReal 0 (v / 2).toNNReal), integral_gaussianPDFReal_eq_one 0 hne, mul_one]

private theorem integral_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, y ^ 2 * gaussianPDFReal μ v.toNNReal y = v + μ ^ 2 := by
  have hne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have h1 := TauCeti.Probability.integral_sq_gaussianReal μ v.toNNReal
  rw [gaussianReal_of_var_ne_zero μ hne,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF μ v.toNNReal)
      (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1
  simp only [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul,
    Real.coe_toNNReal v hv.le] at h1
  simpa [mul_comm] using h1

private theorem integrable_sq_mul_gaussianPDFReal (μ : ℝ) {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal μ v.toNNReal y) volume := by
  have hne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal μ v.toNNReal) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_id_gaussianReal (μ := μ) (v := v.toNNReal) 2).integrable_sq
  simpa [smul_eq_mul, mul_comm] using
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ) (v := v.toNNReal) hne (g := fun y : ℝ ↦ y ^ 2)).mp hsq

private theorem integrable_and_integral_stdProd2D_sq {v : ℝ} (hv : 0 < v) :
    Integrable (fun e : ℝ × ℝ ↦ stdProd2D v e * (e.1 ^ 2 + e.2 ^ 2)) volume ∧
    ∫ e : ℝ × ℝ, stdProd2D v e * (e.1 ^ 2 + e.2 ^ 2) = v := by
  have hv2 : 0 < v / 2 := half_pos hv
  have hv_ne : (v / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv2).ne'
  set g := gaussianPDFReal 0 (v / 2).toNNReal
  have h1 : Integrable (fun e : ℝ × ℝ ↦ (e.1 ^ 2 * g e.1) * g e.2) volume :=
    (integrable_sq_mul_gaussianPDFReal 0 hv2).mul_prod
      (integrable_gaussianPDFReal 0 (v / 2).toNNReal)
  have h2 : Integrable (fun e : ℝ × ℝ ↦ g e.1 * (e.2 ^ 2 * g e.2)) volume :=
    (integrable_gaussianPDFReal 0 (v / 2).toNNReal).mul_prod
      (integrable_sq_mul_gaussianPDFReal 0 hv2)
  have hrew : (fun e : ℝ × ℝ ↦ stdProd2D v e * (e.1 ^ 2 + e.2 ^ 2)) =
      fun e : ℝ × ℝ ↦ (e.1 ^ 2 * g e.1) * g e.2 + g e.1 * (e.2 ^ 2 * g e.2) := by
    ext e; dsimp only [stdProd2D, g]; ring
  rw [hrew]
  refine ⟨h1.add h2, ?_⟩
  rw [integral_add h1 h2, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (f := fun x ↦ x ^ 2 * g x) (g := g),
    integral_prod_mul (f := g) (g := fun x ↦ x ^ 2 * g x),
    integral_sq_mul_gaussianPDFReal 0 hv2, integral_gaussianPDFReal_eq_one 0 hv_ne]
  ring

private theorem continuous_and_integrable_envCondIntegrand_e (ρ v_post : ℝ) {v_r : ℝ}
    (hvr : 0 < v_r) (r y : ℝ) :
    Continuous (fun e : ℝ × ℝ ↦ stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) ∧
    Integrable (fun e : ℝ × ℝ ↦ stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) volume := by
  have hcont : Continuous (fun e : ℝ × ℝ ↦ stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) := by
    simp only [stdProd2D, gaussianPDFReal_def, envShift_def]; fun_prop
  refine ⟨hcont, ((integrable_stdProd2D v_post).mul_const
    (Real.sqrt (2 * Real.pi * v_r))⁻¹).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun e ↦ ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
    (gaussianPDFReal_nonneg _ _ _))]
  exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _)

/-- Continuity of `envCondDensity1D ρ v_post v_r r` for $v_r > 0$. -/
theorem continuous_envCondDensity1D (ρ v_post : ℝ) {v_r : ℝ} (hvr : 0 < v_r) (r : ℝ) :
    Continuous (envCondDensity1D ρ v_post v_r r) := by
  rw [show envCondDensity1D ρ v_post v_r r = fun y ↦ ∫ e : ℝ × ℝ, stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y from
      funext (envCondDensity1D_def ρ v_post v_r r)]
  refine continuous_of_dominated
    (bound := fun e : ℝ × ℝ ↦ stdProd2D v_post e * (Real.sqrt (2 * Real.pi * v_r))⁻¹)
    (fun y ↦ (continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y).1.aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun e ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
        (gaussianPDFReal_nonneg _ _ _))]
      exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _))
    ((integrable_stdProd2D v_post).mul_const _)
    (Eventually.of_forall fun e ↦ by simp only [gaussianPDFReal_def]; fun_prop)

/-- Strict positivity of `envCondDensity1D` for $v_{\mathrm{post}} > 0$ and $v_r > 0$. -/
theorem envCondDensity1D_pos {ρ v_post v_r : ℝ} (hvpost : 0 < v_post) (hvr : 0 < v_r) (r y : ℝ) :
    0 < envCondDensity1D ρ v_post v_r r y := by
  rw [envCondDensity1D_def]
  change 0 < ∫ e : ℝ × ℝ, stdProd2D v_post e *
    gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y
  have hvp_ne : (v_post / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (half_pos hvpost)).ne'
  have hvr_ne : v_r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvr).ne'
  obtain ⟨hcont, hint⟩ := continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y
  refine integral_pos_of_integrable_nonneg_ne_zero (x := (0, 0)) hcont hint
    (fun e ↦ mul_nonneg (stdProd2D_nonneg _ _) (gaussianPDFReal_nonneg _ _ _)) ?_
  exact (mul_pos (mul_pos (gaussianPDFReal_pos _ _ _ hvp_ne) (gaussianPDFReal_pos _ _ _ hvp_ne))
    (gaussianPDFReal_pos _ _ _ hvr_ne)).ne'

/-- Uniform pointwise peak bound `envCondDensity1D ρ v_post v_r r y ≤ (√(2π v_r))⁻¹`. -/
theorem envCondDensity1D_le {ρ v_post v_r : ℝ} (hvpost : 0 < v_post) (hvr : 0 < v_r) (r y : ℝ) :
    envCondDensity1D ρ v_post v_r r y ≤ (Real.sqrt (2 * Real.pi * v_r))⁻¹ := by
  rw [envCondDensity1D_def]
  obtain ⟨_, hint⟩ := continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y
  calc
    ∫ e : ℝ × ℝ, stdProd2D v_post e *
        gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y
      ≤ ∫ e : ℝ × ℝ, stdProd2D v_post e * (Real.sqrt (2 * Real.pi * v_r))⁻¹ :=
        integral_mono hint ((integrable_stdProd2D v_post).mul_const _) fun e ↦
          mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _)
    _ = (Real.sqrt (2 * Real.pi * v_r))⁻¹ := by
        rw [integral_mul_const, integral_stdProd2D hvpost, one_mul]

private theorem integrable_envCondIntegrand_prod (ρ : ℝ) {v_post v_r : ℝ}
    (hvr : 0 < v_r) (r : ℝ) :
    Integrable (fun p : (ℝ × ℝ) × ℝ ↦ stdProd2D v_post p.1 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r p.1.1 p.1.2) v_r.toNNReal p.2)
      (volume.prod volume) := by
  have hvr_ne : v_r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvr).ne'
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ stdProd2D v_post p.1 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r p.1.1 p.1.2) v_r.toNNReal p.2) := by
    simp only [stdProd2D, gaussianPDFReal_def, envShift_def]; fun_prop
  rw [integrable_prod_iff hcont.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun e ↦ by
    simpa only [Prod.fst, Prod.snd] using (integrable_gaussianPDFReal _ v_r.toNNReal).const_mul
      (stdProd2D v_post e),
    (integrable_stdProd2D v_post).congr (Eventually.of_forall fun e ↦ by
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
        (gaussianPDFReal_nonneg _ _ _))]
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hvr_ne, mul_one])⟩

/-- Integrability of `envCondDensity1D ρ v_post v_r r` on $\mathbb{R}$. -/
theorem integrable_envCondDensity1D {ρ v_post v_r : ℝ} (hvr : 0 < v_r) (r : ℝ) :
    Integrable (envCondDensity1D ρ v_post v_r r) volume := by
  rw [show envCondDensity1D ρ v_post v_r r = fun y ↦ ∫ e : ℝ × ℝ, stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y from
      funext (envCondDensity1D_def ρ v_post v_r r)]
  exact (integrable_envCondIntegrand_prod ρ hvr r).integral_prod_right

/-- `envCondDensity1D` is a probability density: its integral over $\mathbb{R}$ equals $1$. -/
theorem integral_envCondDensity1D_eq_one {ρ v_post v_r : ℝ} (hvpost : 0 < v_post) (hvr : 0 < v_r)
    (r : ℝ) :
    ∫ y : ℝ, envCondDensity1D ρ v_post v_r r y = 1 := by
  have hvr_ne : v_r.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvr).ne'
  have hint := integrable_envCondIntegrand_prod ρ (v_post := v_post) hvr r
  calc
    ∫ y : ℝ, envCondDensity1D ρ v_post v_r r y
      = ∫ y : ℝ, ∫ e : ℝ × ℝ, stdProd2D v_post e *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y := by
        simp_rw [envCondDensity1D_def, stdProd2D]
    _ = ∫ e : ℝ × ℝ, ∫ y : ℝ, stdProd2D v_post e *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y :=
        (integral_integral_swap hint).symm
    _ = ∫ e : ℝ × ℝ, stdProd2D v_post e := integral_congr_ae (Eventually.of_forall fun e ↦ by
        dsimp only; rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hvr_ne, mul_one])
    _ = 1 := integral_stdProd2D hvpost

/-! ### 3. Uniform Tail Bounds, Log Bounds, Integrability, and Max-Entropy Upper Bound -/

private theorem stdProd2D_eq_exp_mul_double {v : ℝ} (hv : 0 < v) (e : ℝ × ℝ) :
    stdProd2D v e = 2 * Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v)) * stdProd2D (2 * v) e := by
  simp only [stdProd2D, gaussianPDFReal_def, sub_zero,
    Real.coe_toNNReal (v / 2) (half_pos hv).le, show 2 * v / 2 = v by ring,
    Real.coe_toNNReal v hv.le]
  have hsq1 : (Real.sqrt (2 * Real.pi * (v / 2)))⁻¹ *
      (Real.sqrt (2 * Real.pi * (v / 2)))⁻¹ = (Real.pi * v)⁻¹ := by
    rw [show 2 * Real.pi * (v / 2) = Real.pi * v by ring, ← mul_inv,
      Real.mul_self_sqrt (by positivity)]
  have hsq2 : (Real.sqrt (2 * Real.pi * v))⁻¹ *
      (Real.sqrt (2 * Real.pi * v))⁻¹ = (2 * Real.pi * v)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hexp : Real.exp (-e.1 ^ 2 / (2 * (v / 2))) * Real.exp (-e.2 ^ 2 / (2 * (v / 2))) =
      Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v)) *
        (Real.exp (-e.1 ^ 2 / (2 * v)) * Real.exp (-e.2 ^ 2 / (2 * v))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hpi : Real.pi * v ≠ 0 := by positivity
  calc
    _ = ((Real.sqrt (2 * Real.pi * (v / 2)))⁻¹ * (Real.sqrt (2 * Real.pi * (v / 2)))⁻¹) *
        (Real.exp (-e.1 ^ 2 / (2 * (v / 2))) * Real.exp (-e.2 ^ 2 / (2 * (v / 2)))) := by ring
    _ = (Real.pi * v)⁻¹ * (Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v)) *
        (Real.exp (-e.1 ^ 2 / (2 * v)) * Real.exp (-e.2 ^ 2 / (2 * v)))) := by rw [hsq1, hexp]
    _ = 2 * Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v)) * ((2 * Real.pi * v)⁻¹ *
        (Real.exp (-e.1 ^ 2 / (2 * v)) * Real.exp (-e.2 ^ 2 / (2 * v)))) := by field_simp
    _ = _ := by rw [← hsq2]; ring

/-- **Uniform Gaussian tail upper bound** on `envCondDensity1D` over $\rho \in [0, 1]$,
$v_{\mathrm{post}} \in (0, v_{\max}]$, and $r \ge 0$. -/
theorem exists_envCondDensity1D_le_exp {v_max v_r : ℝ} (hvmax : 0 < v_max) (hvr : 0 < v_r) :
    ∃ C₁ > 0, ∃ c₁ > 0,
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ v_post ∈ Ioc (0 : ℝ) v_max, ∀ r ≥ 0, ∀ y : ℝ,
        envCondDensity1D ρ v_post v_r r y ≤ C₁ * Real.exp (-c₁ * y ^ 2) := by
  set C_vr := (Real.sqrt (2 * Real.pi * v_r))⁻¹
  have hC_vr : 0 < C_vr := by positivity
  set c₁ := min (1 / (8 * v_r)) (1 / (8 * v_max))
  refine ⟨3 * C_vr, by positivity, c₁, lt_min (by positivity) (by positivity), ?_⟩
  intro ρ hρ v_post hvpost r hr y
  have hvp_pos : 0 < v_post := hvpost.1; have hvp_le : v_post ≤ v_max := hvpost.2
  have hsqrt1ρ : Real.sqrt (1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
  have hdom_pt : ∀ e : ℝ × ℝ, stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y ≤
      C_vr * Real.exp (-(y ^ 2) / (8 * v_r)) * stdProd2D v_post e +
      2 * C_vr * Real.exp (-(y ^ 2) / (8 * v_max)) * stdProd2D (2 * v_post) e := fun e ↦ by
    by_cases he : e.1 ^ 2 + e.2 ^ 2 ≤ y ^ 2 / 4
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (stdProd2D_nonneg _ _))
      have hμ : |Real.sqrt (1 - ρ) * envShift r e.1 e.2| ≤ |y| / 2 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc
          _ ≤ 1 * Real.sqrt (e.1 ^ 2 + e.2 ^ 2) :=
              mul_le_mul hsqrt1ρ (abs_envShift_le hr e.1 e.2) (abs_nonneg _) zero_le_one
          _ ≤ Real.sqrt (y ^ 2 / 4) := by rw [one_mul]; exact Real.sqrt_le_sqrt he
          _ = |y| / 2 := by
              rw [Real.sqrt_div (sq_nonneg y), Real.sqrt_sq_eq_abs,
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : y ^ 2 / 4 ≤ (y - Real.sqrt (1 - ρ) * envShift r e.1 e.2) ^ 2 := by
        have hdiff : |y| / 2 ≤ |y - Real.sqrt (1 - ρ) * envShift r e.1 e.2| := by
          linarith [abs_sub_abs_le_abs_sub y (Real.sqrt (1 - ρ) * envShift r e.1 e.2)]
        have := pow_le_pow_left₀ (by positivity) hdiff 2
        rw [div_pow, sq_abs, sq_abs] at this; linarith
      have hG : gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y ≤
          C_vr * Real.exp (-(y ^ 2) / (8 * v_r)) := by
        simp only [gaussianPDFReal_def, Real.coe_toNNReal v_r hvr.le]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_vr.le
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      linarith [mul_le_mul_of_nonneg_left hG (stdProd2D_nonneg v_post e)]
    · push Not at he
      refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (stdProd2D_nonneg _ _)) ?_
      have hexp_le : Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v_post)) ≤
          Real.exp (-(y ^ 2) / (8 * v_max)) := Real.exp_le_exp.mpr <| by
        calc
          -(e.1 ^ 2 + e.2 ^ 2) / (2 * v_post) ≤ -(y ^ 2 / 4) / (2 * v_post) :=
            div_le_div_of_nonneg_right (by linarith) (by linarith)
          _ = -(y ^ 2) / (8 * v_post) := by ring
          _ ≤ -(y ^ 2) / (8 * v_max) := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      calc
        _ ≤ stdProd2D v_post e * C_vr :=
            mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _)
        _ = 2 * C_vr * Real.exp (-(e.1 ^ 2 + e.2 ^ 2) / (2 * v_post)) *
              stdProd2D (2 * v_post) e := by rw [stdProd2D_eq_exp_mul_double hvp_pos]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (stdProd2D_nonneg _ _)
  have hint1 := (integrable_stdProd2D v_post).const_mul (C_vr * Real.exp (-(y ^ 2) / (8 * v_r)))
  have hint2 := (integrable_stdProd2D (2 * v_post)).const_mul
    (2 * C_vr * Real.exp (-(y ^ 2) / (8 * v_max)))
  have hmin1 : -(y ^ 2) / (8 * v_r) ≤ -c₁ * y ^ 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / (8 * v_r)) (1 / (8 * v_max))) (sq_nonneg y)
    rw [neg_div]; linarith [show (1 / (8 * v_r)) * y ^ 2 = y ^ 2 / (8 * v_r) by ring]
  have hmin2 : -(y ^ 2) / (8 * v_max) ≤ -c₁ * y ^ 2 := by
    have := mul_le_mul_of_nonneg_right
      (min_le_right (1 / (8 * v_r)) (1 / (8 * v_max))) (sq_nonneg y)
    rw [neg_div]; linarith [show (1 / (8 * v_max)) * y ^ 2 = y ^ 2 / (8 * v_max) by ring]
  rw [envCondDensity1D_def]
  calc
    _ ≤ ∫ e : ℝ × ℝ, (C_vr * Real.exp (-(y ^ 2) / (8 * v_r)) * stdProd2D v_post e +
          2 * C_vr * Real.exp (-(y ^ 2) / (8 * v_max)) * stdProd2D (2 * v_post) e) :=
        integral_mono (continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y).2
          (hint1.add hint2) hdom_pt
    _ = C_vr * Real.exp (-(y ^ 2) / (8 * v_r)) + 2 * C_vr * Real.exp (-(y ^ 2) / (8 * v_max)) := by
        rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
          integral_stdProd2D hvp_pos, integral_stdProd2D (by linarith), mul_one, mul_one]
    _ ≤ C_vr * Real.exp (-c₁ * y ^ 2) + 2 * C_vr * Real.exp (-c₁ * y ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmin1) hC_vr.le)
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmin2) (by positivity))
    _ = 3 * C_vr * Real.exp (-c₁ * y ^ 2) := by ring

/-- **Uniform quadratic log bound** on `envCondDensity1D` over $\rho \in [0, 1]$,
$v_{\mathrm{post}} \in (0, v_{\max}]$, and $r \ge 0$. -/
theorem exists_abs_log_envCondDensity1D_le {v_max v_r : ℝ} (hvmax : 0 < v_max) (hvr : 0 < v_r) :
    ∃ C₂ > 0,
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ v_post ∈ Ioc (0 : ℝ) v_max, ∀ r ≥ 0, ∀ y : ℝ,
        |Real.log (envCondDensity1D ρ v_post v_r r y)| ≤ C₂ * (1 + y ^ 2) := by
  set C_vr := (Real.sqrt (2 * Real.pi * v_r))⁻¹
  have hC_vr : 0 < C_vr := by positivity
  set p₀ := (2 / Real.sqrt (Real.pi * v_max) * Real.exp (-(1 / v_max))) ^ 2
  set c_low := p₀ * C_vr * Real.exp (-(2 / v_r))
  have hc_low : 0 < c_low := by positivity
  refine ⟨max (max |Real.log c_low| |Real.log C_vr|) (1 / v_r) + 1, by positivity, ?_⟩
  intro ρ hρ v_post hvpost r hr y
  have hvp_pos : 0 < v_post := hvpost.1; have hvp_le : v_post ≤ v_max := hvpost.2
  have hlog_upper : Real.log (envCondDensity1D ρ v_post v_r r y) ≤ Real.log C_vr :=
    Real.log_le_log (envCondDensity1D_pos hvp_pos hvr r y) (envCondDensity1D_le hvp_pos hvr r y)
  set a := Real.sqrt (v_post / v_max)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hvp_pos hvmax)
  have ha_le : a ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hvmax).mpr hvp_le)
  have ha_sq : a ^ 2 = v_post / v_max := Real.sq_sqrt (div_nonneg hvp_pos.le hvmax.le)
  set S : Set (ℝ × ℝ) := Icc (-a) a ×ˢ Icc (-a) a
  have hsqrt1ρ : Real.sqrt (1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
  have hG_low : ∀ e ∈ S, C_vr * Real.exp (-(2 / v_r)) * Real.exp (-(y ^ 2) / v_r) ≤
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y := fun e he ↦ by
    have he1 : e.1 ^ 2 ≤ 1 := by
      have : |e.1| ≤ 1 := abs_le.mpr ⟨by linarith [he.1.1], by linarith [he.1.2]⟩
      nlinarith [sq_abs e.1, abs_nonneg e.1]
    have he2 : e.2 ^ 2 ≤ 1 := by
      have : |e.2| ≤ 1 := abs_le.mpr ⟨by linarith [he.2.1], by linarith [he.2.2]⟩
      nlinarith [sq_abs e.2, abs_nonneg e.2]
    have hμ_sq : (Real.sqrt (1 - ρ) * envShift r e.1 e.2) ^ 2 ≤ 2 := by
      have habs : |Real.sqrt (1 - ρ) * envShift r e.1 e.2| ≤ Real.sqrt 2 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc
          _ ≤ 1 * Real.sqrt (e.1 ^ 2 + e.2 ^ 2) :=
              mul_le_mul hsqrt1ρ (abs_envShift_le hr e.1 e.2) (abs_nonneg _) zero_le_one
          _ ≤ Real.sqrt 2 := by rw [one_mul]; exact Real.sqrt_le_sqrt (by linarith)
      have := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rwa [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hdiff_sq : (y - Real.sqrt (1 - ρ) * envShift r e.1 e.2) ^ 2 ≤ 2 * y ^ 2 + 4 := by
      nlinarith [sq_nonneg (y + Real.sqrt (1 - ρ) * envShift r e.1 e.2)]
    simp only [gaussianPDFReal_def, Real.coe_toNNReal v_r hvr.le]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_vr.le
    rw [show -(2 / v_r) + -(y ^ 2) / v_r = -(2 * y ^ 2 + 4) / (2 * v_r) by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have hint_g1 : 2 / Real.sqrt (Real.pi * v_max) * Real.exp (-(1 / v_max)) ≤
      ∫ x in Icc (-a) a, gaussianPDFReal 0 (v_post / 2).toNNReal x := by
    have hcalc : (2 * a) * ((Real.sqrt (Real.pi * v_post))⁻¹ * Real.exp (-(1 / v_max))) =
        2 / Real.sqrt (Real.pi * v_max) * Real.exp (-(1 / v_max)) := by
      have hsqrt_div : a / Real.sqrt (Real.pi * v_post) = (Real.sqrt (Real.pi * v_max))⁻¹ := by
        rw [div_eq_iff (Real.sqrt_ne_zero'.mpr (by positivity)),
          show a = Real.sqrt v_post / Real.sqrt v_max from Real.sqrt_div hvp_pos.le v_max,
          Real.sqrt_mul Real.pi_nonneg v_post, Real.sqrt_mul Real.pi_nonneg v_max]
        have h1 : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        have h2 : Real.sqrt v_max ≠ 0 := Real.sqrt_ne_zero'.mpr hvmax
        have h3 : Real.sqrt v_post ≠ 0 := Real.sqrt_ne_zero'.mpr hvp_pos
        field_simp
      calc
        _ = 2 * (a / Real.sqrt (Real.pi * v_post)) * Real.exp (-(1 / v_max)) := by ring
        _ = _ := by rw [hsqrt_div]; ring
    rw [← hcalc]
    calc
      _ = ∫ _x in Icc (-a) a, (Real.sqrt (Real.pi * v_post))⁻¹ * Real.exp (-(1 / v_max)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith)]; ring
      _ ≤ ∫ x in Icc (-a) a, gaussianPDFReal 0 (v_post / 2).toNNReal x := by
          refine setIntegral_mono_on (integrableOn_const (by simp))
            (integrable_gaussianPDFReal 0 (v_post / 2).toNNReal).integrableOn measurableSet_Icc
            fun x hx ↦ ?_
          simp only [gaussianPDFReal_def, sub_zero,
            Real.coe_toNNReal (v_post / 2) (half_pos hvp_pos).le,
            show 2 * Real.pi * (v_post / 2) = Real.pi * v_post by ring,
            show 2 * (v_post / 2) = v_post by ring]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hx_sq : x ^ 2 ≤ v_post / v_max := by
            have := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
            rwa [sq_abs, ha_sq] at this
          have : x ^ 2 / v_post ≤ 1 / v_max :=
            (div_le_div_iff₀ hvp_pos hvmax).mpr (by linarith [(le_div_iff₀ hvmax).mp hx_sq])
          linarith [show -x ^ 2 / v_post = -(x ^ 2 / v_post) by ring]
  obtain ⟨_, hint_full⟩ := continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y
  have hp_low : c_low * Real.exp (-(y ^ 2) / v_r) ≤ envCondDensity1D ρ v_post v_r r y := by
    rw [envCondDensity1D_def]
    calc
      c_low * Real.exp (-(y ^ 2) / v_r)
        = p₀ * (C_vr * Real.exp (-(2 / v_r)) * Real.exp (-(y ^ 2) / v_r)) := by
          dsimp only [c_low]; ring
      _ ≤ (∫ x in Icc (-a) a, gaussianPDFReal 0 (v_post / 2).toNNReal x) ^ 2 *
            (C_vr * Real.exp (-(2 / v_r)) * Real.exp (-(y ^ 2) / v_r)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hint_g1 2) (by positivity)
      _ = ∫ e in S, stdProd2D v_post e *
            (C_vr * Real.exp (-(2 / v_r)) * Real.exp (-(y ^ 2) / v_r)) := by
          rw [integral_mul_const, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
          change (∫ x in Icc (-a) a, gaussianPDFReal 0 (v_post / 2).toNNReal x) ^ 2 * _ =
            (∫ e in S, gaussianPDFReal 0 (v_post / 2).toNNReal e.1 *
              gaussianPDFReal 0 (v_post / 2).toNNReal e.2 ∂(volume.prod volume)) * _
          rw [setIntegral_prod_mul (f := gaussianPDFReal 0 (v_post / 2).toNNReal)
            (g := gaussianPDFReal 0 (v_post / 2).toNNReal), sq]
      _ ≤ ∫ e in S, stdProd2D v_post e *
            gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y :=
          setIntegral_mono_on ((integrable_stdProd2D v_post).mul_const _).integrableOn
            hint_full.integrableOn (measurableSet_Icc.prod measurableSet_Icc) fun e he ↦
              mul_le_mul_of_nonneg_left (hG_low e he) (stdProd2D_nonneg _ _)
      _ ≤ _ := setIntegral_le_integral hint_full (Eventually.of_forall fun e ↦
            mul_nonneg (stdProd2D_nonneg _ _) (gaussianPDFReal_nonneg _ _ _))
  have hlog_lower : Real.log c_low - (1 / v_r) * y ^ 2 ≤
      Real.log (envCondDensity1D ρ v_post v_r r y) := by
    have h1 := Real.log_le_log (by positivity) hp_low
    rw [Real.log_mul hc_low.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith [show -(y ^ 2) / v_r = -((1 / v_r) * y ^ 2) by ring]
  exact abs_le_quad_of_bounds hlog_lower hlog_upper

private theorem integrable_one_add_sq_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-c * y ^ 2)) volume := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-c * y ^ 2)) volume := by
    refine ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul (2 / c)).mono' (by fun_prop)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right
      (show c / 2 * y ^ 2 ≤ Real.exp (c / 2 * y ^ 2) by
        linarith [Real.add_one_le_exp (c / 2 * y ^ 2)])
      (Real.exp_nonneg (-c * y ^ 2))
    rw [← Real.exp_add, show c / 2 * y ^ 2 + -c * y ^ 2 = -(c / 2) * y ^ 2 by ring] at hmul
    calc
      y ^ 2 * Real.exp (-c * y ^ 2) = (2 / c) * (c / 2 * y ^ 2 * Real.exp (-c * y ^ 2)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hmul (by positivity)
  exact ((integrable_exp_neg_mul_sq hc).add h2).congr
    (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-- Integrability of `y ↦ p(y) log p(y)` for `p = envCondDensity1D ρ v_post v_r r`. -/
theorem integrable_envCondDensity1D_mul_log {ρ v_post v_r r : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hvpost : 0 < v_post) (hvr : 0 < v_r) (hr : 0 ≤ r) :
    Integrable (fun y ↦
      envCondDensity1D ρ v_post v_r r y * Real.log (envCondDensity1D ρ v_post v_r r y)) volume := by
  obtain ⟨C₁, hC₁, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp hvpost hvr
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_envCondDensity1D_le hvpost hvr
  have hcont : Continuous (fun y ↦
      envCondDensity1D ρ v_post v_r r y * Real.log (envCondDensity1D ρ v_post v_r r y)) :=
    ((Real.continuous_negMulLog.comp (continuous_envCondDensity1D ρ v_post hvr r)).neg).congr
      fun y ↦ by simp [Real.negMulLog_def]
  refine ((integrable_one_add_sq_mul_exp_neg_mul_sq hc₁).const_mul (C₁ * C₂)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (envCondDensity1D_pos hvpost hvr r y)]
  calc
    _ ≤ (C₁ * Real.exp (-c₁ * y ^ 2)) * (C₂ * (1 + y ^ 2)) :=
        mul_le_mul (htail ρ hρ v_post ⟨hvpost, le_rfl⟩ r hr y)
          (hlog ρ hρ v_post ⟨hvpost, le_rfl⟩ r hr y) (abs_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + y ^ 2) * Real.exp (-c₁ * y ^ 2)) := by ring

/-- **Uniform bound** on `|envCondEntropy1D ρ v_post v_r r|` over $\rho \in [0, 1]$,
$v_{\mathrm{post}} \in (0, v_{\max}]$, and $r \ge 0$. -/
theorem exists_abs_envCondEntropy1D_le {v_max v_r : ℝ} (hvmax : 0 < v_max) (hvr : 0 < v_r) :
    ∃ B > 0,
      ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ v_post ∈ Ioc (0 : ℝ) v_max, ∀ r ≥ 0,
        |envCondEntropy1D ρ v_post v_r r| ≤ B := by
  obtain ⟨C₁, hC₁, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp hvmax hvr
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_envCondDensity1D_le hvmax hvr
  set H : ℝ → ℝ := fun y ↦ C₁ * C₂ * ((1 + y ^ 2) * Real.exp (-c₁ * y ^ 2))
  have hH_int : Integrable H volume :=
    (integrable_one_add_sq_mul_exp_neg_mul_sq hc₁).const_mul (C₁ * C₂)
  have hHint_nn : 0 ≤ ∫ y : ℝ, H y := integral_nonneg fun y ↦ by dsimp only [H]; positivity
  refine ⟨(∫ y, H y) + 1, by linarith, fun ρ hρ v_post hvpost r hr ↦ ?_⟩
  rw [envCondEntropy1D_def, abs_neg]
  calc
    _ ≤ ∫ y : ℝ, |envCondDensity1D ρ v_post v_r r y *
          Real.log (envCondDensity1D ρ v_post v_r r y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y : ℝ, H y := integral_mono (integrable_envCondDensity1D_mul_log hρ hvpost.1 hvr hr).abs
        hH_int fun y ↦ by
        rw [abs_mul, abs_of_pos (envCondDensity1D_pos hvpost.1 hvr r y)]
        calc
          _ ≤ (C₁ * Real.exp (-c₁ * y ^ 2)) * (C₂ * (1 + y ^ 2)) :=
              mul_le_mul (htail ρ hρ v_post hvpost r hr y) (hlog ρ hρ v_post hvpost r hr y)
                (abs_nonneg _) (by positivity)
          _ = H y := by dsimp only [H]; ring
    _ ≤ (∫ y, H y) + 1 := by linarith

private theorem neg_mul_log_le_gibbs {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(a * Real.log a) ≤ b - a - a * Real.log b := by
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 ha.le
  have h3 : a * (b / a - 1) = b - a := by field_simp
  linarith

private theorem integral_sq_mul_envCondDensity1D_le {ρ v_post v_r r : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hvpost : 0 < v_post) (hvr : 0 < v_r) (hr : 0 ≤ r) :
    Integrable (fun y : ℝ ↦ y ^ 2 * envCondDensity1D ρ v_post v_r r y) volume ∧
      ∫ y : ℝ, y ^ 2 * envCondDensity1D ρ v_post v_r r y ≤ (1 - ρ) * v_post + v_r := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hcont : Continuous (fun p : (ℝ × ℝ) × ℝ ↦ stdProd2D v_post p.1 * (p.2 ^ 2 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r p.1.1 p.1.2) v_r.toNNReal p.2)) := by
    simp only [stdProd2D, gaussianPDFReal_def, envShift_def]; fun_prop
  obtain ⟨hsq_prod_int, hsq_prod_val⟩ := integrable_and_integral_stdProd2D_sq hvpost
  have hdom_e : Integrable (fun e : ℝ × ℝ ↦
      stdProd2D v_post e * (v_r + (1 - ρ) * (e.1 ^ 2 + e.2 ^ 2))) volume :=
    (((integrable_stdProd2D v_post).mul_const v_r).add
      (hsq_prod_int.const_mul (1 - ρ))).congr (Eventually.of_forall fun e ↦ by
        dsimp only [Pi.add_apply]; ring)
  have hdom_val : ∫ e : ℝ × ℝ, stdProd2D v_post e * (v_r + (1 - ρ) * (e.1 ^ 2 + e.2 ^ 2)) =
      (1 - ρ) * v_post + v_r := by
    rw [show (fun e : ℝ × ℝ ↦ stdProd2D v_post e * (v_r + (1 - ρ) * (e.1 ^ 2 + e.2 ^ 2))) =
        fun e : ℝ × ℝ ↦ stdProd2D v_post e * v_r +
          (1 - ρ) * (stdProd2D v_post e * (e.1 ^ 2 + e.2 ^ 2)) by ext e; ring,
      integral_add ((integrable_stdProd2D v_post).mul_const v_r) (hsq_prod_int.const_mul (1 - ρ)),
      integral_mul_const, integral_const_mul, integral_stdProd2D hvpost, hsq_prod_val]; ring
  have hsh_le : ∀ e : ℝ × ℝ, (envShift r e.1 e.2) ^ 2 ≤ e.1 ^ 2 + e.2 ^ 2 := fun e ↦ by
    simpa [sq_abs, Real.sq_sqrt (by positivity : 0 ≤ e.1 ^ 2 + e.2 ^ 2)] using
      pow_le_pow_left₀ (abs_nonneg _) (abs_envShift_le hr e.1 e.2) 2
  have hint_prod : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ stdProd2D v_post p.1 * (p.2 ^ 2 *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r p.1.1 p.1.2) v_r.toNNReal p.2))
      (volume.prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun e ↦ by
      simpa only [Prod.fst, Prod.snd] using (integrable_sq_mul_gaussianPDFReal
        (Real.sqrt (1 - ρ) * envShift r e.1 e.2) hvr).const_mul (stdProd2D v_post e), ?_⟩
    have heq : (fun e : ℝ × ℝ ↦ ∫ y : ℝ, ‖stdProd2D v_post e * (y ^ 2 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y)‖) =
        fun e : ℝ × ℝ ↦ stdProd2D v_post e * (v_r + (1 - ρ) * (envShift r e.1 e.2) ^ 2) := by
      ext e
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
        (mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg _ _ _)))]
      rw [integral_const_mul, integral_sq_mul_gaussianPDFReal _ hvr, mul_pow, Real.sq_sqrt h1ρ]
    rw [heq]
    have hcont_e : Continuous (fun e : ℝ × ℝ ↦
        stdProd2D v_post e * (v_r + (1 - ρ) * (envShift r e.1 e.2) ^ 2)) := by
      simp only [stdProd2D, gaussianPDFReal_def, envShift_def]; fun_prop
    refine hdom_e.mono' hcont_e.aestronglyMeasurable (Eventually.of_forall fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _) (by positivity))]
    exact mul_le_mul_of_nonneg_left (by nlinarith [hsh_le e]) (stdProd2D_nonneg _ _)
  have hy_eq : ∀ y : ℝ, y ^ 2 * envCondDensity1D ρ v_post v_r r y =
      ∫ e : ℝ × ℝ, stdProd2D v_post e * (y ^ 2 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) := fun y ↦ by
    rw [envCondDensity1D_def, ← integral_const_mul]
    congr 1; ext e; dsimp only [stdProd2D]; ring
  refine ⟨hint_prod.integral_prod_right.congr (Eventually.of_forall fun y ↦ (hy_eq y).symm), ?_⟩
  calc
    ∫ y : ℝ, y ^ 2 * envCondDensity1D ρ v_post v_r r y
      = ∫ y : ℝ, ∫ e : ℝ × ℝ, stdProd2D v_post e * (y ^ 2 *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) :=
        integral_congr_ae (Eventually.of_forall hy_eq)
    _ = ∫ e : ℝ × ℝ, ∫ y : ℝ, stdProd2D v_post e * (y ^ 2 *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) :=
        (integral_integral_swap hint_prod).symm
    _ = ∫ e : ℝ × ℝ, stdProd2D v_post e * (v_r + (1 - ρ) * (envShift r e.1 e.2) ^ 2) :=
        integral_congr_ae (Eventually.of_forall fun e ↦ by
          dsimp only; rw [integral_const_mul, integral_sq_mul_gaussianPDFReal _ hvr, mul_pow,
            Real.sq_sqrt h1ρ])
    _ ≤ ∫ e : ℝ × ℝ, stdProd2D v_post e * (v_r + (1 - ρ) * (e.1 ^ 2 + e.2 ^ 2)) :=
        integral_mono (hint_prod.integral_prod_left.congr (Eventually.of_forall fun e ↦ by
          dsimp only; rw [integral_const_mul, integral_sq_mul_gaussianPDFReal _ hvr, mul_pow,
            Real.sq_sqrt h1ρ])) hdom_e fun e ↦
          mul_le_mul_of_nonneg_left (by nlinarith [hsh_le e]) (stdProd2D_nonneg _ _)
    _ = (1 - ρ) * v_post + v_r := hdom_val

/-- **Universal Gaussian maximum-entropy upper bound** on `envCondEntropy1D`:
for all $\rho \in [0, 1]$, $v_{\mathrm{post}} > 0$, $v_r > 0$, and $r \ge 0$,
$\mathrm{envCondEntropy1D}(\rho, v_{\mathrm{post}}, v_r, r) \le
\frac{1}{2}\ln\bigl(2\pi e((1 - \rho)v_{\mathrm{post}} + v_r)\bigr)$. -/
theorem envCondEntropy1D_le_gaussian_upper {ρ v_post v_r r : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hvpost : 0 < v_post) (hvr : 0 < v_r) (hr : 0 ≤ r) :
    envCondEntropy1D ρ v_post v_r r ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * ((1 - ρ) * v_post + v_r)) := by
  set σsq := (1 - ρ) * v_post + v_r
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2
  have hσsq : 0 < σsq := by positivity
  have hσsq_ne : σsq.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hσsq).ne'
  set p := envCondDensity1D ρ v_post v_r r
  set q := gaussianPDFReal 0 σsq.toNNReal
  have hp_int := integrable_envCondDensity1D (ρ := ρ) (v_post := v_post) hvr r
  have hq_int := integrable_gaussianPDFReal 0 σsq.toNNReal
  have hplogp_int := integrable_envCondDensity1D_mul_log hρ hvpost hvr hr
  obtain ⟨hsq_int, hsq_le⟩ := integral_sq_mul_envCondDensity1D_le hρ hvpost hvr hr
  have h1_int : Integrable (fun y ↦ q y - p y) volume := hq_int.sub hp_int
  have h2_int : Integrable (fun y ↦ (q y - p y) + (2⁻¹ * Real.log (2 * Real.pi * σsq)) * p y)
      volume := h1_int.add (hp_int.const_mul _)
  have hrhs_int : Integrable (fun y ↦ ((q y - p y) + (2⁻¹ * Real.log (2 * Real.pi * σsq)) * p y) +
      (2 * σsq)⁻¹ * (y ^ 2 * p y)) volume := h2_int.add (hsq_int.const_mul _)
  rw [envCondEntropy1D_def, ← integral_neg]
  calc
    ∫ y : ℝ, -(p y * Real.log (p y))
      ≤ ∫ y : ℝ, ((q y - p y) + (2⁻¹ * Real.log (2 * Real.pi * σsq)) * p y +
          (2 * σsq)⁻¹ * (y ^ 2 * p y)) :=
        integral_mono hplogp_int.neg hrhs_int fun y ↦ by
          have hg := neg_mul_log_le_gibbs (envCondDensity1D_pos (ρ := ρ) hvpost hvr r y)
            (gaussianPDFReal_pos 0 σsq.toNNReal y hσsq_ne)
          have hlogq := log_gaussianPDFReal_zero hσsq y
          change -(p y * Real.log (p y)) ≤ _
          have : p y * Real.log (q y) =
              -(2⁻¹ * Real.log (2 * Real.pi * σsq)) * p y - (2 * σsq)⁻¹ * (y ^ 2 * p y) := by
            dsimp only [q]; rw [hlogq]; ring
          linarith
    _ = 2⁻¹ * Real.log (2 * Real.pi * σsq) + (2 * σsq)⁻¹ * (∫ y, y ^ 2 * p y) := by
        rw [integral_add h2_int (hsq_int.const_mul _),
          integral_add h1_int (hp_int.const_mul _), integral_sub hq_int hp_int,
          integral_const_mul, integral_const_mul,
          integral_gaussianPDFReal_eq_one 0 hσsq_ne,
          integral_envCondDensity1D_eq_one hvpost hvr r]; ring
    _ ≤ 2⁻¹ * Real.log (2 * Real.pi * σsq) + (2 * σsq)⁻¹ * σsq := by gcongr
    _ = 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σsq) := by
        rw [show (2 * σsq)⁻¹ * σsq = 2⁻¹ by field_simp,
          show 2 * Real.pi * Real.exp 1 * σsq = (2 * Real.pi * σsq) * Real.exp 1 by ring,
          Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring

/-! ### 4. Gaussian Differential Entropy Identity and Uniform High-$r$ Limit -/

/-- Exact differential entropy integral of a centered 1D Gaussian density:
$\int_{\mathbb{R}} \phi_{0, v}(y)\,\ln \phi_{0, v}(y)\,\mathrm{d}y =
-\frac{1}{2}\ln(2\pi e v)$ for $v > 0$. -/
theorem integral_gaussianPDFReal_mul_log {v : ℝ} (hv : 0 < v) :
    ∫ y : ℝ, gaussianPDFReal 0 v.toNNReal y * Real.log (gaussianPDFReal 0 v.toNNReal y) =
      -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v)) := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  simp_rw [show ∀ y : ℝ, gaussianPDFReal 0 v.toNNReal y *
      Real.log (gaussianPDFReal 0 v.toNNReal y) =
      (-(2⁻¹ * Real.log (2 * Real.pi * v))) * gaussianPDFReal 0 v.toNNReal y +
      (-(2 * v)⁻¹) * (y ^ 2 * gaussianPDFReal 0 v.toNNReal y) from
      fun y ↦ by rw [log_gaussianPDFReal_zero hv y]; ring]
  rw [integral_add ((integrable_gaussianPDFReal 0 v.toNNReal).const_mul _)
      ((integrable_sq_mul_gaussianPDFReal 0 hv).const_mul _),
    integral_const_mul, integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv_ne,
    integral_sq_mul_gaussianPDFReal 0 hv]
  have h1 : -(2 * v)⁻¹ * (v + 0 ^ 2) = -(2⁻¹ : ℝ) := by
    rw [zero_pow two_ne_zero, add_zero]; field_simp
  rw [h1, mul_one,
    show 2 * Real.pi * Real.exp 1 * v = (2 * Real.pi * v) * Real.exp 1 by ring,
    Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring

private theorem integral_gaussianPDFReal_mul_linear (a y : ℝ) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ x : ℝ, gaussianPDFReal 0 v₁.toNNReal x * gaussianPDFReal (a * x) v₂.toNNReal y =
      gaussianPDFReal 0 (a ^ 2 * v₁ + v₂).toNNReal y := by
  set V := a ^ 2 * v₁ + v₂; have hV : 0 < V := by positivity
  set v_cond := v₁ * v₂ / V; have hv_cond : 0 < v_cond := by positivity
  have hv_cond_ne : v_cond.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_cond).ne'
  set μ_cond := a * v₁ * y / V
  have hpt : ∀ x : ℝ, gaussianPDFReal 0 v₁.toNNReal x * gaussianPDFReal (a * x) v₂.toNNReal y =
      gaussianPDFReal 0 V.toNNReal y * gaussianPDFReal μ_cond v_cond.toNNReal x := fun x ↦ by
    simp only [gaussianPDFReal_def, sub_zero, Real.coe_toNNReal v₁ hv₁.le,
      Real.coe_toNNReal v₂ hv₂.le, Real.coe_toNNReal V hV.le, Real.coe_toNNReal v_cond hv_cond.le]
    have hpre : (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
        (Real.sqrt (2 * Real.pi * V))⁻¹ * (Real.sqrt (2 * Real.pi * v_cond))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 2; dsimp only [v_cond]; field_simp
    have hexp : -x ^ 2 / (2 * v₁) + -(y - a * x) ^ 2 / (2 * v₂) =
        -y ^ 2 / (2 * V) + -(x - μ_cond) ^ 2 / (2 * v_cond) := by
      dsimp only [v_cond, μ_cond, V]; have hV' : a ^ 2 * v₁ + v₂ ≠ 0 := hV.ne'; field_simp; ring
    calc
      _ = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
            Real.exp (-x ^ 2 / (2 * v₁) + -(y - a * x) ^ 2 / (2 * v₂)) := by
          rw [Real.exp_add]; ring
      _ = ((Real.sqrt (2 * Real.pi * V))⁻¹ * (Real.sqrt (2 * Real.pi * v_cond))⁻¹) *
            Real.exp (-y ^ 2 / (2 * V) + -(x - μ_cond) ^ 2 / (2 * v_cond)) := by rw [hpre, hexp]
      _ = _ := by rw [Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one μ_cond hv_cond_ne, mul_one]

private theorem integral_prod_gaussianPDFReal_linear {ρ v_post v_r : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hvpost : 0 < v_post) (hvr : 0 < v_r) (y : ℝ) :
    ∫ e : ℝ × ℝ, stdProd2D v_post e *
        gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y =
      gaussianPDFReal 0 ((1 - ρ) * (v_post / 2) + v_r).toNNReal y := by
  have hvp2 : 0 < v_post / 2 := half_pos hvpost
  have hvp_ne : (v_post / 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hvp2).ne'
  rw [show (fun e : ℝ × ℝ ↦ stdProd2D v_post e *
        gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y) =
      fun e : ℝ × ℝ ↦ (gaussianPDFReal 0 (v_post / 2).toNNReal e.1 *
        gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y) *
        gaussianPDFReal 0 (v_post / 2).toNNReal e.2 by ext e; dsimp only [stdProd2D]; ring,
    show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (f := fun x ↦ gaussianPDFReal 0 (v_post / 2).toNNReal x *
      gaussianPDFReal (Real.sqrt (1 - ρ) * x) v_r.toNNReal y)
      (g := gaussianPDFReal 0 (v_post / 2).toNNReal),
    integral_gaussianPDFReal_eq_one 0 hvp_ne, mul_one,
    integral_gaussianPDFReal_mul_linear (Real.sqrt (1 - ρ)) y hvp2 hvr,
    Real.sq_sqrt (sub_nonneg.mpr hρ.2)]

private theorem abs_gaussianPDFReal_sub_le {v_r : ℝ} (hvr : 0 < v_r) (μ₁ μ₂ y : ℝ) :
    |gaussianPDFReal μ₁ v_r.toNNReal y - gaussianPDFReal μ₂ v_r.toNNReal y| ≤
      (v_r * Real.sqrt (2 * Real.pi))⁻¹ * |μ₁ - μ₂| := by
  have hsym : ∀ μ, gaussianPDFReal μ v_r.toNNReal y = gaussianPDFReal y v_r.toNNReal μ := fun μ ↦ by
    simp only [gaussianPDFReal_def]; congr 2; ring
  rw [hsym μ₁, hsym μ₂]
  set L : ℝ≥0 := NNReal.mk (v_r * Real.sqrt (2 * Real.pi))⁻¹ (by positivity)
  have hL_coe : (L : ℝ) = (v_r * Real.sqrt (2 * Real.pi))⁻¹ := NNReal.coe_mk _ _
  have hderiv : ∀ x : ℝ, HasDerivAt (gaussianPDFReal y v_r.toNNReal)
      (-(x - y) / v_r * gaussianPDFReal y v_r.toNNReal x) x := fun x ↦ by
    simpa [Real.coe_toNNReal v_r hvr.le] using
      TauCeti.Probability.hasDerivAt_gaussianPDFReal y v_r.toNNReal x
  have hlip : LipschitzWith L (gaussianPDFReal y v_r.toNNReal) :=
    lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (hderiv x).differentiableAt) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, (hderiv x).deriv, Real.norm_eq_abs, abs_mul, abs_div,
        abs_neg, abs_of_pos hvr, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        gaussianPDFReal_def, Real.coe_toNNReal v_r hvr.le]
      dsimp only
      set t := |x - y| / Real.sqrt v_r
      have ht_exp : t * Real.exp (-(t ^ 2 / 2)) ≤ 1 := by
        have h1 : t ≤ Real.exp (t ^ 2 / 2) := by
          linarith [sq_nonneg (t - 1), Real.add_one_le_exp (t ^ 2 / 2)]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-(t ^ 2 / 2)))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
      have htsq : -(x - y) ^ 2 / (2 * v_r) = -(t ^ 2 / 2) := by
        dsimp only [t]; rw [div_pow, sq_abs, Real.sq_sqrt hvr.le]; ring
      have hcoeff : |x - y| / v_r * (Real.sqrt (2 * Real.pi * v_r))⁻¹ = (L : ℝ) * t := by
        rw [hL_coe]; dsimp only [t]
        rw [Real.sqrt_mul (by positivity) v_r]
        have h1 : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
        have h2 : Real.sqrt v_r ≠ 0 := Real.sqrt_ne_zero'.mpr hvr
        field_simp
      rw [htsq, ← mul_assoc, hcoeff, mul_assoc]
      simpa using mul_le_mul_of_nonneg_left ht_exp L.coe_nonneg
  simpa [Real.dist_eq, hL_coe] using hlip.dist_le_mul μ₁ μ₂

private theorem abs_envCondDensity1D_sub_lim_le {v_max v_r r ρ v_post : ℝ}
    (hvr : 0 < v_r) (hr : 0 < r) (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hvpost : v_post ∈ Ioc (0 : ℝ) v_max) (y : ℝ) :
    |envCondDensity1D ρ v_post v_r r y -
        gaussianPDFReal 0 ((1 - ρ) * (v_post / 2) + v_r).toNNReal y| ≤
      8 * (v_r * Real.sqrt (2 * Real.pi))⁻¹ * v_max / r := by
  have hvp_pos : 0 < v_post := hvpost.1
  set L := (v_r * Real.sqrt (2 * Real.pi))⁻¹
  have hL : 0 ≤ L := by positivity
  have hsqrt1ρ : Real.sqrt (1 - ρ) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [hρ.1])
  rw [envCondDensity1D_def, ← integral_prod_gaussianPDFReal_linear hρ hvp_pos hvr y]
  change |(∫ e : ℝ × ℝ, stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y) -
    ∫ e : ℝ × ℝ, stdProd2D v_post e *
      gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y| ≤ _
  obtain ⟨_, hint1⟩ := continuous_and_integrable_envCondIntegrand_e ρ v_post hvr r y
  have hint2 : Integrable (fun e : ℝ × ℝ ↦
      stdProd2D v_post e * gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y) volume := by
    have hcont2 : Continuous (fun e : ℝ × ℝ ↦
        stdProd2D v_post e * gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y) := by
      simp only [stdProd2D, gaussianPDFReal_def]; fun_prop
    refine ((integrable_stdProd2D v_post).mul_const
      (Real.sqrt (2 * Real.pi * v_r))⁻¹).mono' hcont2.aestronglyMeasurable
      (Eventually.of_forall fun e ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stdProd2D_nonneg _ _)
          (gaussianPDFReal_nonneg _ _ _))]
        exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_peak _ hvr y) (stdProd2D_nonneg _ _))
  obtain ⟨hsq_int, hsq_val⟩ := integrable_and_integral_stdProd2D_sq hvp_pos
  rw [← integral_sub hint1 hint2]
  calc
    _ ≤ ∫ e : ℝ × ℝ, |stdProd2D v_post e *
          gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y -
        stdProd2D v_post e * gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ e : ℝ × ℝ, (8 * L / r) * (stdProd2D v_post e * (e.1 ^ 2 + e.2 ^ 2)) :=
        integral_mono (hint1.sub hint2).abs (hsq_int.const_mul _) fun e ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg (stdProd2D_nonneg _ _)]
          have hlip := abs_gaussianPDFReal_sub_le hvr
            (Real.sqrt (1 - ρ) * envShift r e.1 e.2) (Real.sqrt (1 - ρ) * e.1) y
          rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hlip
          have hlip2 : |gaussianPDFReal (Real.sqrt (1 - ρ) * envShift r e.1 e.2) v_r.toNNReal y -
              gaussianPDFReal (Real.sqrt (1 - ρ) * e.1) v_r.toNNReal y| ≤
              (8 * L / r) * (e.1 ^ 2 + e.2 ^ 2) := calc
            _ ≤ L * (Real.sqrt (1 - ρ) * |envShift r e.1 e.2 - e.1|) := hlip
            _ ≤ L * (1 * ((8 / r) * (e.1 ^ 2 + e.2 ^ 2))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hsqrt1ρ
                  (abs_envShift_sub_le_inv_mul_sq hr e.1 e.2) (abs_nonneg _) zero_le_one) hL
            _ = (8 * L / r) * (e.1 ^ 2 + e.2 ^ 2) := by ring
          linarith [mul_le_mul_of_nonneg_left hlip2 (stdProd2D_nonneg v_post e)]
    _ = 8 * L * v_post / r := by rw [integral_const_mul, hsq_val]; ring
    _ ≤ 8 * L * v_max / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hvpost.2 (by positivity)) hr.le

/-- **Uniform high-$r$ limit of `envCondEntropy1D`**: as $r \to \infty$,
`envCondEntropy1D ρ v_post v_r r` converges uniformly over $\rho \in [0, 1]$ and
$v_{\mathrm{post}} \in [v_{\min}, v_{\max}]$ to `limEnvCondEntropy1D ρ v_post v_r`. -/
theorem uniform_tendsto_envCondEntropy1D {v_min v_max v_r : ℝ} (hvmin : 0 < v_min)
    (hvle : v_min ≤ v_max) (hvr : 0 < v_r) :
    ∀ ε > 0, ∃ R₀ : ℝ, 0 ≤ R₀ ∧
      ∀ r ≥ R₀, ∀ ρ ∈ Icc (0 : ℝ) 1, ∀ v_post ∈ Icc v_min v_max,
        |envCondEntropy1D ρ v_post v_r r - limEnvCondEntropy1D ρ v_post v_r| < ε := by
  have hvmax : 0 < v_max := lt_of_lt_of_le hvmin hvle
  intro ε hε
  obtain ⟨C₁, hC₁, c₁, hc₁, htail⟩ := exists_envCondDensity1D_le_exp hvmax hvr
  obtain ⟨C₂, hC₂, hlog⟩ := exists_abs_log_envCondDensity1D_le hvmax hvr
  set C_vr := (Real.sqrt (2 * Real.pi * v_r))⁻¹; have hC_vr : 0 < C_vr := by positivity
  set V_hi := v_max / 2 + v_r; have hV_hi : 0 < V_hi := by positivity
  set M_log := max |2⁻¹ * Real.log (2 * Real.pi * v_r)| |2⁻¹ * Real.log (2 * Real.pi * V_hi)|
  set C_lim := M_log + (2 * v_r)⁻¹; have hC_lim : 0 ≤ C_lim := by positivity
  set c_maj := min c₁ (2 * V_hi)⁻¹; have hc_maj : 0 < c_maj := lt_min hc₁ (by positivity)
  set C_maj := C₁ * C₂ + C_vr * C_lim; have hC_maj : 0 < C_maj := by positivity
  set H : ℝ → ℝ := fun y ↦ C_maj * ((1 + y ^ 2) * Real.exp (-c_maj * y ^ 2))
  have hH_int : Integrable H volume :=
    (integrable_one_add_sq_mul_exp_neg_mul_sq hc_maj).const_mul C_maj
  have hH_nn : ∀ y, 0 ≤ H y := fun y ↦ by dsimp only [H]; positivity
  have htail_lim : Tendsto (fun n : ℕ ↦ ∫ y in (Icc (-(n : ℝ)) (n : ℝ))ᶜ, H y) atTop (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_Icc.compl]
    rw [show (0 : ℝ) = ∫ _y : ℝ, (0 : ℝ) from (integral_zero _ _).symm]
    refine tendsto_integral_of_dominated_convergence H
      (fun _ ↦ hH_int.aestronglyMeasurable.indicator measurableSet_Icc.compl) hH_int
      (fun n ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ ↦ hH_nn _) _)]
        exact indicator_le_self' (fun _ _ ↦ hH_nn _) y)
      (Eventually.of_forall fun y ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt |y|
        exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦
          indicator_of_notMem (by simp [abs_le.mp (le_trans hN.le (Nat.cast_le.mpr hn))]) _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail_lim (ε / 4) (by linarith)
  set M : ℝ := max (N : ℝ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_M : ∫ y in (Icc (-M) M)ᶜ, H y < ε / 4 := by
    have hsub : (Icc (-M) M)ᶜ ⊆ (Icc (-(N : ℝ)) (N : ℝ))ᶜ := fun y hy ↦ by
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at hy ⊢
      have hMN : (N : ℝ) ≤ M := le_max_left _ _
      exact hy.elim (fun h ↦ Or.inl (by linarith)) (fun h ↦ Or.inr (by linarith))
    have hle := setIntegral_mono_set hH_int.integrableOn (Eventually.of_forall hH_nn)
      (Eventually.of_forall hsub)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl fun y _ ↦ hH_nn y)] at hN'
    linarith
  set φ : ℝ → ℝ := fun t ↦ t * Real.log t
  have hφ_cont : Continuous φ :=
    Real.continuous_negMulLog.neg.congr fun t ↦ by simp [φ, Real.negMulLog_def]
  obtain ⟨δ, hδ, hφ_δ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn (s := Icc 0 C_vr))
    (ε / (8 * M)) (by positivity)
  set L := (v_r * Real.sqrt (2 * Real.pi))⁻¹
  set R₀ := max (8 * L * v_max / δ + 1) 1
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨R₀, hR₀_pos.le, fun r hr ρ hρ v_post hvpost ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le hR₀_pos hr
  have hvp_pos : 0 < v_post := lt_of_lt_of_le hvmin hvpost.1
  set v_lim := (1 - ρ) * (v_post / 2) + v_r
  have hv_lo : v_r ≤ v_lim := by dsimp only [v_lim]; nlinarith [sub_nonneg.mpr hρ.2]
  have hv_hi : v_lim ≤ V_hi := by
    dsimp only [v_lim, V_hi]
    linarith [mul_le_mul (show 1 - ρ ≤ 1 by linarith [hρ.1])
      (show v_post / 2 ≤ v_max / 2 by linarith [hvpost.2]) (by linarith) zero_le_one]
  have hv_lim_pos : 0 < v_lim := lt_of_lt_of_le hvr hv_lo
  set p := envCondDensity1D ρ v_post v_r r; set p_lim := gaussianPDFReal 0 v_lim.toNNReal
  have hp_int : Integrable (fun y ↦ φ (p y)) volume :=
    integrable_envCondDensity1D_mul_log hρ hvp_pos hvr hr_pos.le
  have hplim_int : Integrable (fun y ↦ φ (p_lim y)) volume := by
    simp_rw [show ∀ y : ℝ, φ (p_lim y) = (-(2⁻¹ * Real.log (2 * Real.pi * v_lim))) * p_lim y +
      (-(2 * v_lim)⁻¹) * (y ^ 2 * p_lim y) from fun y ↦ by
        dsimp only [φ, p_lim]; rw [log_gaussianPDFReal_zero hv_lim_pos y]; ring]
    exact ((integrable_gaussianPDFReal 0 v_lim.toNNReal).const_mul _).add
      ((integrable_sq_mul_gaussianPDFReal 0 hv_lim_pos).const_mul _)
  have hdiff_int : Integrable (fun y ↦ φ (p y) - φ (p_lim y)) volume := hp_int.sub hplim_int
  have hent_eq : envCondEntropy1D ρ v_post v_r r - limEnvCondEntropy1D ρ v_post v_r =
      -(∫ y : ℝ, (φ (p y) - φ (p_lim y))) := by
    rw [envCondEntropy1D_def, limEnvCondEntropy1D_def, integral_sub hp_int hplim_int,
      show ∫ y, φ (p_lim y) = -(2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v_lim)) from
        integral_gaussianPDFReal_mul_log hv_lim_pos]; ring
  rw [hent_eq, abs_neg, ← integral_add_compl (s := Icc (-M) M) measurableSet_Icc hdiff_int]
  have hp_maj : ∀ y : ℝ, |φ (p y)| ≤ H y := fun y ↦ by
    dsimp only [φ, H]; rw [abs_mul, abs_of_pos (envCondDensity1D_pos hvp_pos hvr r y)]
    have hexp : Real.exp (-c₁ * y ^ 2) ≤ Real.exp (-c_maj * y ^ 2) := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_right (min_le_left c₁ (2 * V_hi)⁻¹) (sq_nonneg y); linarith
    calc
      _ ≤ (C₁ * Real.exp (-c₁ * y ^ 2)) * (C₂ * (1 + y ^ 2)) :=
          mul_le_mul (htail ρ hρ v_post ⟨hvp_pos, hvpost.2⟩ r hr_pos.le y)
            (hlog ρ hρ v_post ⟨hvp_pos, hvpost.2⟩ r hr_pos.le y) (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * ((1 + y ^ 2) * Real.exp (-c₁ * y ^ 2)) := by ring
      _ ≤ _ := mul_le_mul (by dsimp only [C_maj]; linarith [mul_nonneg hC_vr.le hC_lim])
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (by positivity) hC_maj.le
  have hplim_maj : ∀ y : ℝ, |φ (p_lim y)| ≤ H y := fun y ↦ by
    have hplim_le : p_lim y ≤ C_vr * Real.exp (-c_maj * y ^ 2) := by
      simp only [p_lim, gaussianPDFReal_def, sub_zero, Real.coe_toNNReal v_lim hv_lim_pos.le]
      refine mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])))
        (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) hC_vr.le
      have h2 : c_maj ≤ (2 * v_lim)⁻¹ :=
        (min_le_right c₁ (2 * V_hi)⁻¹).trans (inv_anti₀ (by positivity) (by linarith))
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg y)
      linarith [show -y ^ 2 / (2 * v_lim) = -((2 * v_lim)⁻¹ * y ^ 2) by ring]
    have hlog_le : |Real.log (p_lim y)| ≤ C_lim * (1 + y ^ 2) := by
      rw [show Real.log (p_lim y) = -(2⁻¹ * Real.log (2 * Real.pi * v_lim)) -
          (2 * v_lim)⁻¹ * y ^ 2 from log_gaussianPDFReal_zero hv_lim_pos y]
      have hlog_v : |2⁻¹ * Real.log (2 * Real.pi * v_lim)| ≤ M_log := by
        have h1 : 2⁻¹ * Real.log (2 * Real.pi * v_r) ≤ 2⁻¹ * Real.log (2 * Real.pi * v_lim) := by
          gcongr
        have h2 : 2⁻¹ * Real.log (2 * Real.pi * v_lim) ≤ 2⁻¹ * Real.log (2 * Real.pi * V_hi) := by
          gcongr
        rw [abs_le]; dsimp only [M_log]
        exact ⟨by linarith [neg_le_of_abs_le (le_max_left |2⁻¹ * Real.log (2 * Real.pi * v_r)|
            |2⁻¹ * Real.log (2 * Real.pi * V_hi)|)],
          by linarith [le_of_abs_le (le_max_right |2⁻¹ * Real.log (2 * Real.pi * v_r)|
            |2⁻¹ * Real.log (2 * Real.pi * V_hi)|)]⟩
      have hM_nn : 0 ≤ M_log := by positivity
      have hvr_nn : 0 ≤ (2 * v_r)⁻¹ := by positivity
      calc
        _ ≤ |-(2⁻¹ * Real.log (2 * Real.pi * v_lim))| + |(2 * v_lim)⁻¹ * y ^ 2| := abs_sub _ _
        _ = |2⁻¹ * Real.log (2 * Real.pi * v_lim)| + (2 * v_lim)⁻¹ * y ^ 2 := by
            rw [abs_neg, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (by positivity)) (sq_nonneg y))]
        _ ≤ M_log + (2 * v_r)⁻¹ * y ^ 2 :=
            add_le_add hlog_v (mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (by linarith)) (sq_nonneg y))
        _ ≤ C_lim * (1 + y ^ 2) := by dsimp only [C_lim]; nlinarith [sq_nonneg y]
    dsimp only [φ, H]; rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    calc
      _ ≤ (C_vr * Real.exp (-c_maj * y ^ 2)) * (C_lim * (1 + y ^ 2)) :=
          mul_le_mul hplim_le hlog_le (abs_nonneg _) (by positivity)
      _ = C_vr * C_lim * ((1 + y ^ 2) * Real.exp (-c_maj * y ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C_maj]; linarith [mul_pos hC₁ hC₂])
          (by positivity)
  have hinner : |∫ y in Icc (-M) M, (φ (p y) - φ (p_lim y))| ≤ ε / 4 := calc
    _ ≤ ∫ y in Icc (-M) M, |φ (p y) - φ (p_lim y)| := abs_integral_le_integral_abs
    _ ≤ ∫ _y in Icc (-M) M, ε / (8 * M) :=
        setIntegral_mono_on hdiff_int.abs.integrableOn (integrableOn_const (by simp))
          measurableSet_Icc fun y _ ↦ by
            have hdist : dist (p y) (p_lim y) < δ := by
              rw [Real.dist_eq]
              have h1 := abs_envCondDensity1D_sub_lim_le hvr hr_pos hρ ⟨hvp_pos, hvpost.2⟩ y
              have h2 : 8 * L * v_max / δ < r := by
                linarith [le_max_left (8 * L * v_max / δ + 1) 1]
              exact lt_of_le_of_lt h1 ((div_lt_iff₀ hr_pos).mpr (by
                linarith [(div_lt_iff₀ hδ).mp h2]))
            exact (hφ_δ (p y) ⟨(envCondDensity1D_pos hvp_pos hvr r y).le,
                envCondDensity1D_le hvp_pos hvr r y⟩
              (p_lim y) ⟨gaussianPDFReal_nonneg _ _ _,
                (gaussianPDFReal_le_peak 0 hv_lim_pos y).trans
                (inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])))⟩ hdist).le
    _ = ε / 4 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]; field_simp; ring
  have houter : |∫ y in (Icc (-M) M)ᶜ, (φ (p y) - φ (p_lim y))| < ε / 2 := calc
    _ ≤ ∫ y in (Icc (-M) M)ᶜ, |φ (p y) - φ (p_lim y)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in (Icc (-M) M)ᶜ, (2 * H y) :=
        setIntegral_mono_on hdiff_int.abs.integrableOn (hH_int.const_mul 2).integrableOn
          measurableSet_Icc.compl fun y _ ↦ by
            linarith [abs_sub (φ (p y)) (φ (p_lim y)), hp_maj y, hplim_maj y]
    _ = 2 * ∫ y in (Icc (-M) M)ᶜ, H y := integral_const_mul 2 _
    _ < ε / 2 := by linarith
  linarith [abs_add_le (∫ y in Icc (-M) M, (φ (p y) - φ (p_lim y)))
    (∫ y in (Icc (-M) M)ᶜ, (φ (p y) - φ (p_lim y)))]

end Papers.arxiv_2203_00909
