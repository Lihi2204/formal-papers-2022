module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Tilted

/-!
# Reflected Lognormal Kernel and Absorbing-Barrier PDE

This module develops the method-of-images (reflection principle) solution operator for the
absorbing-barrier Black-Scholes PDE on `(B, ∞)` used in Sections 2.2 and 3 of Hyong-Chol O,
Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing of 2 Factor Structural PDE model for a
Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

## Main declarations

* `Papers.«arxiv-2203.05719».stdNormCDF`: standard normal cumulative distribution function `N(x)`.
* `Papers.«arxiv-2203.05719».normDist`: normalized log-moneyness `d(x, t, T)`.
* `Papers.«arxiv-2203.05719».lognormalSpot`: risk-neutral zero-rate lognormal spot
  `x * exp (-τ / 2 + √τ * z)`.
* `Papers.«arxiv-2203.05719».reflectedLognormalExpectation`: reflected lognormal kernel integral
  solving the absorbing-barrier PDE `f_s + (1 / 2) x^2 f_xx = 0`, `f(B, s) = 0`.
* `Papers.«arxiv-2203.05719».reflectedLognormalExpectation_pde`: `C^2` spatial smoothness and
  exact satisfaction of `∂_τ f = (1 / 2) x^2 ∂_x^2 f`.
* `Papers.«arxiv-2203.05719».tendsto_reflectedLognormalExpectation_zero`: terminal/initial
  convergence to bounded measurable payoffs continuous on `(B, ∞)`.

## Source correspondence

* Equations `(2.17)`–`(2.18)` (`main.tex`, lines 206–214) and
  equations `(3.4)`–`(3.13)` (`main.tex`, lines 274–324): `stdNormCDF`, `normDist`, and
  `reflectedLognormalExpectation`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open MeasureTheory Metric ProbabilityTheory Real Set Filter Topology
open scoped Convolution NNReal

/-- Standard normal cumulative distribution function `N(x) = Φ(x)` from equation `(2.17)` of
`arXiv:2203.05719v1`. -/
noncomputable def stdNormCDF (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Definitional equation for `stdNormCDF`. -/
theorem stdNormCDF_def (x : ℝ) :
    stdNormCDF x = cdf (gaussianReal 0 1) x :=
  rfl

/-- Reflection symmetry `N(-x) = 1 - N(x)`. -/
theorem stdNormCDF_neg (x : ℝ) :
    stdNormCDF (-x) = 1 - stdNormCDF x :=
  TauCeti.Probability.cdf_gaussianReal_zero_one_neg x

/-- Strict positivity `0 < N(x)`. -/
theorem stdNormCDF_pos (x : ℝ) : 0 < stdNormCDF x :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

/-- Strict upper bound `N(x) < 1`. -/
theorem stdNormCDF_lt_one (x : ℝ) : stdNormCDF x < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

/-- Strict monotonicity of `stdNormCDF`. -/
theorem strictMono_stdNormCDF : StrictMono stdNormCDF :=
  TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero

/-- Derivative `N'(x) = φ(x) = gaussianPDFReal 0 1 x`. -/
theorem hasDerivAt_stdNormCDF (x : ℝ) :
    HasDerivAt stdNormCDF (gaussianPDFReal 0 1 x) x :=
  TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

/-- Normalized log-distance `d_τ(x) = (log x - τ / 2) / √τ` parameterized by integrated variance
`τ = ∫_t^T σ_x^2(u; T) du`, from equations `(2.18)` and `(3.13)` of `arXiv:2203.05719v1`. -/
noncomputable def normDist (x τ : ℝ) : ℝ :=
  (log x - τ / 2) / √τ

/-- Definitional equation for `normDist`. -/
theorem normDist_def (x τ : ℝ) :
    normDist x τ = (log x - τ / 2) / √τ :=
  rfl

/-- At `x = 1`, `normDist 1 τ = -(τ / 2) / √τ`. -/
@[simp]
theorem normDist_one (τ : ℝ) :
    normDist 1 τ = -(τ / 2) / √τ := by
  simp [normDist_def]

/-- Reciprocal identity `normDist x⁻¹ τ = -normDist x τ - √τ` for `τ > 0`. -/
theorem normDist_inv (x : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    normDist x⁻¹ τ = -normDist x τ - √τ := by
  rw [normDist_def, normDist_def, log_inv]
  have hsq : √τ ≠ 0 := (sqrt_pos.mpr hτ).ne'
  have hsq2 : √τ ^ 2 = τ := sq_sqrt hτ.le
  field_simp [hsq]
  linarith

/-- Lognormal spot `x * exp (-τ / 2 + √τ * z)` under standard normal shock `z`. -/
noncomputable def lognormalSpot (x τ z : ℝ) : ℝ :=
  x * exp (-τ / 2 + √τ * z)

/-- Definitional equation for `lognormalSpot`. -/
theorem lognormalSpot_def (x τ z : ℝ) :
    lognormalSpot x τ z = x * exp (-τ / 2 + √τ * z) :=
  rfl

/-- Positivity of `lognormalSpot` for `x > 0`. -/
theorem lognormalSpot_pos {x : ℝ} (hx : 0 < x) (τ z : ℝ) :
    0 < lognormalSpot x τ z :=
  mul_pos hx (exp_pos _)

/-- Threshold equivalence `a < lognormalSpot w τ z ↔ -normDist (w / a) τ < z` for `w, a, τ > 0`. -/
theorem lt_lognormalSpot_iff {w a τ : ℝ} (hw : 0 < w) (ha : 0 < a) (hτ : 0 < τ) (z : ℝ) :
    a < lognormalSpot w τ z ↔ -normDist (w / a) τ < z := by
  rw [lognormalSpot_def, normDist_def, ← div_lt_iff₀' hw,
    ← log_lt_log_iff (div_pos ha hw) (exp_pos _), log_div ha.ne' hw.ne', log_div hw.ne' ha.ne',
    log_exp]
  have hsq : 0 < √τ := sqrt_pos.mpr hτ
  have hmul : -((log w - log a - τ / 2) / √τ) < z ↔ -(log w - log a - τ / 2) < z * √τ := by
    rw [← neg_div, div_lt_iff₀ hsq]
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Upper-bound equivalence `lognormalSpot w τ z < a ↔ z < -normDist (w / a) τ`
for `w, a, τ > 0`. -/
theorem lognormalSpot_lt_iff {w a τ : ℝ} (hw : 0 < w) (ha : 0 < a) (hτ : 0 < τ) (z : ℝ) :
    lognormalSpot w τ z < a ↔ z < -normDist (w / a) τ := by
  rw [lognormalSpot_def, normDist_def, ← lt_div_iff₀' hw,
    ← log_lt_log_iff (exp_pos _) (div_pos ha hw), log_div ha.ne' hw.ne', log_div hw.ne' ha.ne',
    log_exp]
  have hsq : 0 < √τ := sqrt_pos.mpr hτ
  have hmul : z < -((log w - log a - τ / 2) / √τ) ↔ z * √τ < -(log w - log a - τ / 2) := by
    rw [← neg_div, lt_div_iff₀ hsq]
  rw [hmul]
  constructor <;> intro h <;> linarith

/-- Reflected lognormal expectation operator on `(B, ∞)` solving the absorbing-barrier PDE
`f_s + (1 / 2) x^2 f_xx = 0`, `f(B, s) = 0` from equations `(3.8)`–`(3.10)` of
`arXiv:2203.05719v1`. -/
noncomputable def reflectedLognormalExpectation (ψ : ℝ → ℝ) (B x τ : ℝ) : ℝ :=
  (∫ z, ψ (lognormalSpot x τ z) ∂gaussianReal 0 1) -
    (x / B) * ∫ z, ψ (lognormalSpot (B ^ 2 / x) τ z) ∂gaussianReal 0 1

/-- Definitional equation for `reflectedLognormalExpectation`. -/
theorem reflectedLognormalExpectation_def (ψ : ℝ → ℝ) (B x τ : ℝ) :
    reflectedLognormalExpectation ψ B x τ =
      (∫ z, ψ (lognormalSpot x τ z) ∂gaussianReal 0 1) -
        (x / B) * ∫ z, ψ (lognormalSpot (B ^ 2 / x) τ z) ∂gaussianReal 0 1 :=
  rfl

/-- Absorbing barrier condition: `reflectedLognormalExpectation ψ B B τ = 0` for `B ≠ 0`. -/
@[simp]
theorem reflectedLognormalExpectation_barrier (ψ : ℝ → ℝ) {B : ℝ} (hB : B ≠ 0) (τ : ℝ) :
    reflectedLognormalExpectation ψ B B τ = 0 := by
  rw [reflectedLognormalExpectation_def]
  have h1 : B ^ 2 / B = B := by field_simp [hB]
  have h2 : B / B = 1 := div_self hB
  rw [h1, h2]
  ring

/-- Standard Gaussian integral of `h(a + √(2s) * z)` equals `(heatKernel s ⋆ h)(a)` on `ℝ`. -/
theorem gaussianReal_integral_eq_heatKernel_convolution {h : ℝ → ℝ} {a s : ℝ} (hs : 0 < s) :
    (∫ z : ℝ, h (a + √(2 * s) * z) ∂gaussianReal 0 1) = (TauCeti.heatKernel s ⋆ h) a := by
  have hneg : (∫ z : ℝ, h (a + √(2 * s) * z) ∂gaussianReal 0 1) =
      ∫ z : ℝ, h (a - √(2 * s) * z) ∂gaussianReal 0 1 := by
    have hmap : (gaussianReal (0 : ℝ) 1).map Neg.neg = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    conv_lhs => rw [← hmap]
    have heq := integral_map_equiv (Homeomorph.neg ℝ).toMeasurableEquiv
      (fun z : ℝ ↦ h (a + √(2 * s) * z)) (μ := gaussianReal 0 1)
    change ∫ z : ℝ, h (a + √(2 * s) * z) ∂(gaussianReal 0 1).map
      (Homeomorph.neg ℝ).toMeasurableEquiv = _
    rw [heq]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    change h (a + √(2 * s) * -z) = h (a - √(2 * s) * z)
    ring_nf
  rw [hneg, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hst : 0 < √(2 * s) := sqrt_pos.mpr (by positivity)
  have hcomp := Measure.integral_comp_mul_left
    (g := fun y : ℝ ↦ gaussianPDFReal 0 1 ((√(2 * s))⁻¹ * y) * h (a - y)) (√(2 * s))
  simp only [abs_of_pos (inv_pos.mpr hst), smul_eq_mul] at hcomp
  have h1 : (∫ z : ℝ, gaussianPDFReal 0 1 z • h (a - √(2 * s) * z)) =
      (√(2 * s))⁻¹ * ∫ y : ℝ, gaussianPDFReal 0 1 ((√(2 * s))⁻¹ * y) * h (a - y) := by
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [smul_eq_mul]
    rw [inv_mul_cancel_left₀ hst.ne']
  rw [h1, ← integral_const_mul, MeasureTheory.convolution_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, gaussianPDFReal_def,
    TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hpi : 0 < 4 * π * s := by positivity
  have hpow : (4 * π * s) ^ (-(1 : ℝ) / 2) = (√(2 * s))⁻¹ * (√(2 * π))⁻¹ := by
    have h4 : 4 * π * s = (2 * s) * (2 * π) := by ring
    have hrpow : (4 * π * s) ^ (-(1 : ℝ) / 2) = (√(4 * π * s))⁻¹ := by
      rw [sqrt_eq_rpow, ← rpow_neg hpi.le]
      ring_nf
    rw [hrpow, h4, sqrt_mul (by positivity), mul_inv]
  rw [hpow]
  simp only [NNReal.coe_one, sub_zero, mul_one]
  have hexp : -(((√(2 * s))⁻¹ * y) ^ 2) / 2 = -(y ^ 2) / (4 * s) := by
    rw [mul_pow, inv_pow, sq_sqrt (by positivity)]
    field_simp [hs.ne']
    ring
  rw [hexp]
  ring

/-- Representation of the unreflected lognormal expectation via 1D heat-kernel convolution
`(heatKernel (τ / 2) ⋆ (ψ ∘ exp)) (log x - τ / 2)`. -/
theorem unreflected_eq_heatKernel_convolution {ψ : ℝ → ℝ} {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    (∫ z : ℝ, ψ (lognormalSpot x τ z) ∂gaussianReal 0 1) =
      (TauCeti.heatKernel (τ / 2) ⋆ (fun u : ℝ ↦ ψ (exp u))) (log x - τ / 2) := by
  have hs : 0 < τ / 2 := half_pos hτ
  have h2s : 2 * (τ / 2) = τ := by ring
  have hconv := gaussianReal_integral_eq_heatKernel_convolution
    (h := fun u : ℝ ↦ ψ (exp u)) (a := log x - τ / 2) hs
  rw [h2s] at hconv
  rw [← hconv]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  congr 1
  rw [lognormalSpot_def]
  conv_lhs => rw [← exp_log hx, ← exp_add]
  congr 1
  ring

private lemma hasDerivAt_heatKernel_real (s₀ y : ℝ) :
    HasDerivAt (TauCeti.heatKernel s₀ : ℝ → ℝ)
      (-(y / (2 * s₀)) * TauCeti.heatKernel s₀ y) y := by
  have hK_eq : (TauCeti.heatKernel s₀ : ℝ → ℝ) =
      fun z ↦ (4 * π * s₀) ^ (-(1 : ℝ) / 2) * exp (-z ^ 2 / (4 * s₀)) := by
    ext z
    rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  rw [hK_eq]
  have hd : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (4 * s₀)) (-(2 * y) / (4 * s₀)) y := by
    simpa using ((hasDerivAt_pow 2 y).neg).div_const (4 * s₀)
  convert (hd.exp).const_mul ((4 * π * s₀) ^ (-(1 : ℝ) / 2)) using 1
  dsimp only
  ring

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (deriv f) x := by
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hclm : ContDiffAt ℝ 1 (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (fderiv ℝ f x) :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt
  exact (hclm.comp x hf1).differentiableAt (by norm_num)

private lemma exp_comp_aestronglyMeasurable_bound {ψ : ℝ → ℝ} {M : ℝ}
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M) :
    AEStronglyMeasurable (fun u : ℝ ↦ ψ (exp u)) volume ∧
      ∀ᵐ u : ℝ, ‖ψ (exp u)‖ ≤ M :=
  ⟨(hmeas.comp measurable_exp).aestronglyMeasurable,
    ae_of_all _ fun u ↦ by simpa [Real.norm_eq_abs] using hbdd (exp u) (exp_pos u)⟩

/-- Smoothness and PDE satisfaction for the unreflected lognormal expectation
`U(x, τ) = ∫ z, ψ (lognormalSpot x τ z) ∂gaussianReal 0 1` when `ψ` is measurable and
bounded on `(0, ∞)`: `∂_τ U = (1 / 2) x^2 ∂_x^2 U` for `x > 0, τ > 0`. -/
theorem unreflected_lognormal_pde {ψ : ℝ → ℝ} {M : ℝ}
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M) {x τ : ℝ} (hx : 0 < x) (hτ : 0 < τ) :
    ContDiffAt ℝ 2 (fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1) x ∧
      DifferentiableAt ℝ (fun u ↦ ∫ z, ψ (lognormalSpot x u z) ∂gaussianReal 0 1) τ ∧
      deriv (fun u ↦ ∫ z, ψ (lognormalSpot x u z) ∂gaussianReal 0 1) τ =
        1 / 2 * x ^ 2 *
          deriv (deriv (fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1)) x := by
  let g : ℝ → ℝ := fun u ↦ ψ (exp u)
  obtain ⟨hg_meas, hg_bdd⟩ := exp_comp_aestronglyMeasurable_bound hmeas hbdd
  have hs : 0 < τ / 2 := half_pos hτ
  let H : ℝ → ℝ → ℝ := fun s a ↦ (TauCeti.heatKernel s ⋆ g) a
  have hH_smooth : ∀ {s : ℝ}, 0 < s → ContDiff ℝ (⊤ : ℕ∞) (H s) :=
    fun hs' ↦ TauCeti.contDiff_heatKernel_convolution hs' hg_bdd
  have hev_x : (fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1) =ᶠ[𝓝 x]
      fun y ↦ H (τ / 2) (log y - τ / 2) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact unreflected_eq_heatKernel_convolution hy hτ
  have hcd_x : ContDiffAt ℝ 2 (fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1) x := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev_x
    have hH2 : ContDiff ℝ (2 : ℕ∞) (H (τ / 2)) := (hH_smooth hs).of_le (by simp)
    exact (hH2.contDiffAt).comp x ((contDiffAt_log.mpr hx.ne').sub contDiffAt_const)
  set a₀ : ℝ := log x - τ / 2
  have hderiv1_ev : (deriv fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1) =ᶠ[𝓝 x]
      fun y ↦ deriv (H (τ / 2)) (log y - τ / 2) * y⁻¹ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hev_y : (fun w ↦ ∫ z, ψ (lognormalSpot w τ z) ∂gaussianReal 0 1) =ᶠ[𝓝 y]
        fun w ↦ H (τ / 2) (log w - τ / 2) := by
      filter_upwards [Ioi_mem_nhds hy] with w hw
      exact unreflected_eq_heatKernel_convolution hw hτ
    rw [hev_y.deriv_eq]
    have hdH := ((hH_smooth hs).differentiable (by simp) (log y - τ / 2)).hasDerivAt
    have hdlog := (hasDerivAt_log hy.ne').sub_const (τ / 2)
    exact (hdH.comp y hdlog).deriv
  have hderiv2 : deriv (deriv fun y ↦ ∫ z, ψ (lognormalSpot y τ z) ∂gaussianReal 0 1) x =
      (deriv (deriv (H (τ / 2))) a₀ - deriv (H (τ / 2)) a₀) / x ^ 2 := by
    rw [hderiv1_ev.deriv_eq]
    have hH2 : ContDiff ℝ (2 : ℕ∞) (H (τ / 2)) := (hH_smooth hs).of_le (by simp)
    have hdH2 : HasDerivAt (deriv (H (τ / 2))) (deriv (deriv (H (τ / 2))) a₀) a₀ :=
      (hH2.differentiable_deriv_two a₀).hasDerivAt
    have hdlog := (hasDerivAt_log hx.ne').sub_const (τ / 2)
    have hcomp := (hdH2.comp x hdlog).mul (hasDerivAt_inv hx.ne')
    change deriv ((deriv (H (τ / 2)) ∘ fun x ↦ log x - τ / 2) * fun y ↦ y⁻¹) x = _
    rw [hcomp.deriv]
    dsimp only [Function.comp_apply, a₀]
    field_simp [hx.ne']
    ring
  have hconv_swap : ∀ (s : ℝ) (a : ℝ),
      H s a = ∫ w : ℝ, TauCeti.heatKernel s (a - w) * g w := fun s a ↦ by
    simp only [H, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hinv := MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ TauCeti.heatKernel s y * g (a - y)) volume a
    simpa [sub_sub_cancel] using hinv.symm
  have hrep_y : ∀ s,
      H s (log x - s) = ∫ y : ℝ, TauCeti.heatKernel s (y - (s - τ / 2)) * g (a₀ - y) := by
    intro s
    rw [hconv_swap s]
    have hshift := MeasureTheory.integral_sub_left_eq_self
      (fun y : ℝ ↦ TauCeti.heatKernel s (y - (s - τ / 2)) * g (a₀ - y)) volume a₀
    rw [← hshift]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsub : log x - s - y = a₀ - y - (s - τ / 2) := by dsimp [a₀]; ring
    dsimp only
    rw [hsub, sub_sub_cancel]
  have hK_deriv : ∀ {s : ℝ} (_ : 0 < s) (y : ℝ),
      HasDerivAt (fun s' ↦ TauCeti.heatKernel s' (y - (s' - τ / 2)))
        (TauCeti.heatKernel s (y - (s - τ / 2)) *
          ((y - (s - τ / 2)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) +
            (y - (s - τ / 2)) / (2 * s))) s := by
    intro s hs' y
    let u : ℝ → ℝ := fun s' ↦ y - (s' - τ / 2)
    have hu : HasDerivAt u (-1) s := by
      simpa using ((hasDerivAt_const s y).fun_sub ((hasDerivAt_id s).sub_const (τ / 2)))
    have hpi : 0 < 4 * π * s := by positivity
    have hpref : HasDerivAt (fun s' ↦ (4 * π * s') ^ (-(1 : ℝ) / 2))
        ((4 * π) * (-(1 : ℝ) / 2) * (4 * π * s) ^ (-(1 : ℝ) / 2 - 1)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (4 * π)).rpow_const (p := -(1 : ℝ) / 2)
        (Or.inl hpi.ne')
      simpa [mul_comm, mul_assoc] using h1
    have hexp_arg : HasDerivAt (fun s' ↦ -(u s') ^ 2 / (4 * s'))
        ((-(2 * u s * (-1)) * (4 * s) - (-(u s) ^ 2) * 4) / (4 * s) ^ 2) s := by
      have h1 : HasDerivAt (fun s' ↦ -(u s') ^ 2) (-(2 * u s * (-1))) s := by
        convert (hu.pow 2).neg using 1
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      have h2 : HasDerivAt (fun s' ↦ 4 * s') 4 s := by
        simpa using (hasDerivAt_id s).const_mul 4
      exact h1.div h2 (mul_pos (by norm_num) hs').ne'
    have hexp : HasDerivAt (fun s' ↦ exp (-(u s') ^ 2 / (4 * s')))
        (exp (-(u s) ^ 2 / (4 * s)) *
          ((-(2 * u s * (-1)) * (4 * s) - (-(u s) ^ 2) * 4) / (4 * s) ^ 2)) s :=
      hexp_arg.exp
    have htot := hpref.fun_mul hexp
    have hKeq : (fun s' ↦ TauCeti.heatKernel s' (u s')) =
        fun s' ↦ (4 * π * s') ^ (-(1 : ℝ) / 2) * exp (-(u s') ^ 2 / (4 * s')) := by
      ext s'
      rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
    rw [hKeq]
    convert htot using 1
    rw [TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
    have hpow : (4 * π * s) ^ (-(1 : ℝ) / 2 - 1) =
        (4 * π * s) ^ (-(1 : ℝ) / 2) * (4 * π * s)⁻¹ := by
      rw [rpow_sub hpi, rpow_one, div_eq_mul_inv]
    rw [hpow]
    have hu_eq : u s = y - (s - τ / 2) := rfl
    rw [hu_eq]
    field_simp [hs'.ne', pi_pos.ne']
    ring
  set s₀ : ℝ := τ / 2
  have hs₀_pos : 0 < s₀ := hs
  have hball_bounds : ∀ s ∈ ball s₀ (s₀ / 2), s₀ / 2 < s ∧ s < 2 * s₀ ∧ |s - s₀| ≤ s₀ / 2 := by
    intro s hmem
    rw [mem_ball, Real.dist_eq, abs_lt] at hmem
    exact ⟨by linarith, by linarith, abs_lt.mpr hmem |>.le⟩
  obtain ⟨C₂, _, hC₂⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (t := 4 * s₀) (by positivity) 2
  set C_t : ℝ := (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
    (2 ^ ((1 : ℝ) / 2) * exp ((s₀ / 2) ^ 2 / (4 * (2 * s₀))))
  set C_p : ℝ := (1 / (s₀ / 2) ^ 2 + 1 / (2 * (s₀ / 2)) + 1 / (2 * (s₀ / 2))) *
    (1 + s₀ / 2) ^ 2
  set bound : ℝ → ℝ := fun y ↦ C_t * C_p * C₂ * TauCeti.heatKernel (2 * (4 * s₀)) y * max M 0
  have hbound_int : Integrable bound volume :=
    ((TauCeti.integrable_heatKernel (E := ℝ) (t := 2 * (4 * s₀)) (by positivity)).const_mul
      (C_t * C_p * C₂)).mul_const (max M 0)
  have hdom : ∀ᵐ y ∂volume, ∀ s ∈ ball s₀ (s₀ / 2),
      ‖(TauCeti.heatKernel s (y - (s - s₀)) *
        ((y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) +
          (y - (s - s₀)) / (2 * s))) * g (a₀ - y)‖ ≤ bound y := by
    refine ae_of_all _ fun y s hs_mem ↦ ?_
    obtain ⟨hs_low, hs_high, hh⟩ := hball_bounds s hs_mem
    have hs_pos : 0 < s := by linarith
    set h := -(s - s₀)
    have hh_abs : |h| ≤ s₀ / 2 := by
      dsimp [h]
      rw [abs_neg]
      exact hh
    have hK1 : TauCeti.heatKernel s (y + h) ≤
        (2 * s₀ / s) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (2 * s₀) (y + h) := by
      simpa [Module.finrank_self] using
        TauCeti.heatKernel_le_mul_heatKernel hs_pos hs_high.le (y + h)
    have hK2 : TauCeti.heatKernel (2 * s₀) (y + h) ≤
        2 ^ ((1 : ℝ) / 2) * exp (h ^ 2 / (4 * (2 * s₀))) * TauCeti.heatKernel (2 * (2 * s₀)) y := by
      simpa [Module.finrank_self, Real.norm_eq_abs, sq_abs] using
        TauCeti.heatKernel_add_le (by positivity : 0 < 2 * s₀) y h
    have hK3 : (2 * s₀ / s) ^ ((1 : ℝ) / 2) ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) := by
      apply rpow_le_rpow (by positivity) _ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hs_low.le
    have hKh : exp (h ^ 2 / (4 * (2 * s₀))) ≤ exp ((s₀ / 2) ^ 2 / (4 * (2 * s₀))) := by
      apply exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (by rw [← sq_abs h]; nlinarith [abs_nonneg h])
        (by positivity)
    have hK_le : TauCeti.heatKernel s (y - (s - s₀)) ≤ C_t * TauCeti.heatKernel (4 * s₀) y := by
      have heq : y - (s - s₀) = y + h := by simp [h]; ring
      rw [heq]
      have hK4 : 0 ≤ TauCeti.heatKernel (4 * s₀) y :=
        (TauCeti.heatKernel_pos (by positivity) y).le
      calc TauCeti.heatKernel s (y + h)
          ≤ (2 * s₀ / s) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (2 * s₀) (y + h) := hK1
        _ ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
              (2 ^ ((1 : ℝ) / 2) * exp (h ^ 2 / (4 * (2 * s₀))) *
                TauCeti.heatKernel (2 * (2 * s₀)) y) :=
            mul_le_mul hK3 hK2 (TauCeti.heatKernel_pos (by positivity) (y + h)).le (by positivity)
        _ ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
              (2 ^ ((1 : ℝ) / 2) * exp ((s₀ / 2) ^ 2 / (4 * (2 * s₀))) *
                TauCeti.heatKernel (4 * s₀) y) := by
            have h4 : 2 * (2 * s₀) = 4 * s₀ := by ring
            rw [h4]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKh (by positivity)) hK4)
              (by positivity)
        _ = C_t * TauCeti.heatKernel (4 * s₀) y := by ring
    have hz_abs : |y - (s - s₀)| ≤ |y| + s₀ / 2 := by
      calc |y - (s - s₀)| ≤ |y| + |s - s₀| := abs_sub _ _
        _ ≤ |y| + s₀ / 2 := by linarith
    have hz_le1 : |y - (s - s₀)| ≤ (1 + s₀ / 2) * (1 + |y|) := by
      nlinarith [abs_nonneg y, hs₀_pos]
    have hpoly : |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) +
        (y - (s - s₀)) / (2 * s)| ≤ C_p * (1 + |y|) ^ 2 := by
      have h1 : (y - (s - s₀)) ^ 2 / (4 * s ^ 2) ≤
          ((1 + s₀ / 2) * (1 + |y|)) ^ 2 / (s₀ / 2) ^ 2 := by
        have hsq : (y - (s - s₀)) ^ 2 ≤ ((1 + s₀ / 2) * (1 + |y|)) ^ 2 := by
          rw [← sq_abs (y - (s - s₀))]
          exact sq_le_sq' (by linarith [abs_nonneg (y - (s - s₀)), abs_nonneg y]) hz_le1
        have h4s : (s₀ / 2) ^ 2 ≤ 4 * s ^ 2 := by nlinarith
        exact div_le_div₀ (by positivity) hsq (by positivity) h4s
      have h2 : 1 / (2 * s) ≤ 1 / (2 * (s₀ / 2)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have h3 : |y - (s - s₀)| / (2 * s) ≤ ((1 + s₀ / 2) * (1 + |y|)) / (2 * (s₀ / 2)) :=
        div_le_div₀ (by positivity) hz_le1 (by positivity) (by linarith)
      have hy1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
      have hy2 : 1 ≤ (1 + |y|) ^ 2 := one_le_pow₀ hy1
      have h1s : 1 ≤ 1 + s₀ / 2 := by linarith
      have h1s2 : 1 ≤ (1 + s₀ / 2) ^ 2 := one_le_pow₀ h1s
      calc |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) + (y - (s - s₀)) / (2 * s)|
          ≤ |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s)| +
              |(y - (s - s₀)) / (2 * s)| := abs_add_le _ _
        _ ≤ (|(y - (s - s₀)) ^ 2 / (4 * s ^ 2)| + |1 / (2 * s)|) +
              |(y - (s - s₀)) / (2 * s)| := by gcongr; exact abs_sub _ _
        _ = (y - (s - s₀)) ^ 2 / (4 * s ^ 2) + 1 / (2 * s) + |y - (s - s₀)| / (2 * s) := by
            rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), abs_div,
              abs_of_pos (by positivity : 0 < 2 * s)]
        _ ≤ ((1 + s₀ / 2) * (1 + |y|)) ^ 2 / (s₀ / 2) ^ 2 + 1 / (2 * (s₀ / 2)) +
              ((1 + s₀ / 2) * (1 + |y|)) / (2 * (s₀ / 2)) := add_le_add (add_le_add h1 h2) h3
        _ ≤ (1 / (s₀ / 2) ^ 2) * ((1 + s₀ / 2) ^ 2 * (1 + |y|) ^ 2) +
              (1 / (2 * (s₀ / 2))) * ((1 + s₀ / 2) ^ 2 * (1 + |y|) ^ 2) +
              (1 / (2 * (s₀ / 2))) * ((1 + s₀ / 2) ^ 2 * (1 + |y|) ^ 2) := by
            refine add_le_add (add_le_add (le_of_eq (by ring)) ?_) ?_
            · conv_lhs => rw [← mul_one (1 / (2 * (s₀ / 2)))]
              have hprod : (1 : ℝ) ≤ (1 + s₀ / 2) ^ 2 * (1 + |y|) ^ 2 :=
                one_le_mul_of_one_le_of_one_le h1s2 hy2
              exact mul_le_mul_of_nonneg_left hprod (by positivity)
            · have hle : (1 + s₀ / 2) * (1 + |y|) ≤ (1 + s₀ / 2) ^ 2 * (1 + |y|) ^ 2 :=
                mul_le_mul (by nlinarith) (by nlinarith) (by linarith) (by positivity)
              have hdiv : ((1 + s₀ / 2) * (1 + |y|)) / (2 * (s₀ / 2)) =
                  (1 / (2 * (s₀ / 2))) * ((1 + s₀ / 2) * (1 + |y|)) := by ring
              rw [hdiv]
              exact mul_le_mul_of_nonneg_left hle (by positivity)
        _ = C_p * (1 + |y|) ^ 2 := by dsimp [C_p]; ring
    have hg_le : |g (a₀ - y)| ≤ max M 0 :=
      (hbdd (exp (a₀ - y)) (exp_pos _)).trans (le_max_left M 0)
    have hK_pos : 0 ≤ TauCeti.heatKernel s (y - (s - s₀)) :=
      (TauCeti.heatKernel_pos hs_pos _).le
    have hC2_y := hC₂ y
    rw [Real.norm_eq_abs] at hC2_y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hK_pos]
    have hK4_nonneg : 0 ≤ TauCeti.heatKernel (4 * s₀) y :=
      (TauCeti.heatKernel_pos (by positivity) y).le
    have hstep1 : TauCeti.heatKernel s (y - (s - s₀)) *
          |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) + (y - (s - s₀)) / (2 * s)| ≤
        (C_t * TauCeti.heatKernel (4 * s₀) y) * (C_p * (1 + |y|) ^ 2) :=
      mul_le_mul hK_le hpoly (abs_nonneg _) (mul_nonneg (by positivity) hK4_nonneg)
    have hstep2 : TauCeti.heatKernel s (y - (s - s₀)) *
          |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) + (y - (s - s₀)) / (2 * s)| *
          |g (a₀ - y)| ≤
        (C_t * TauCeti.heatKernel (4 * s₀) y) * (C_p * (1 + |y|) ^ 2) * max M 0 :=
      mul_le_mul hstep1 hg_le (abs_nonneg _) (mul_nonneg (mul_nonneg (by positivity) hK4_nonneg)
        (by positivity))
    calc TauCeti.heatKernel s (y - (s - s₀)) *
          |(y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) + (y - (s - s₀)) / (2 * s)| *
          |g (a₀ - y)|
        ≤ (C_t * TauCeti.heatKernel (4 * s₀) y) * (C_p * (1 + |y|) ^ 2) * max M 0 := hstep2
      _ = C_t * C_p * ((1 + |y|) ^ 2 * TauCeti.heatKernel (4 * s₀) y) * max M 0 := by ring
      _ ≤ C_t * C_p * (C₂ * TauCeti.heatKernel (2 * (4 * s₀)) y) * max M 0 := by
          gcongr
      _ = bound y := by dsimp [bound]; ring
  have hmeas_s : ∀ s ∈ ball s₀ (s₀ / 2),
      AEStronglyMeasurable (fun y ↦ TauCeti.heatKernel s (y - (s - s₀)) * g (a₀ - y)) volume := by
    intro s _
    exact (((TauCeti.contDiff_heatKernel (E := ℝ) s (k := 0)).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable).mul
      (hg_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume a₀))
  have hint_s0 :
      Integrable (fun y ↦ TauCeti.heatKernel s₀ (y - (s₀ - s₀)) * g (a₀ - y)) volume := by
    refine ((TauCeti.integrable_heatKernel (E := ℝ) hs₀_pos).const_mul (max M 0)).mono'
      (hmeas_s s₀ (mem_ball_self (half_pos hs₀_pos))) (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sub_self, sub_zero,
      abs_of_nonneg (TauCeti.heatKernel_pos hs₀_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hbdd _ (exp_pos _)).trans (le_max_left M 0))
      (TauCeti.heatKernel_pos hs₀_pos _).le
  have hmeas_deriv : AEStronglyMeasurable
      (fun y ↦ (TauCeti.heatKernel s₀ (y - (s₀ - s₀)) *
        ((y - (s₀ - s₀)) ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀) +
          (y - (s₀ - s₀)) / (2 * s₀))) * g (a₀ - y)) volume := by
    have hc : Continuous (fun y : ℝ ↦ TauCeti.heatKernel s₀ (y - (s₀ - s₀)) *
        ((y - (s₀ - s₀)) ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀) +
          (y - (s₀ - s₀)) / (2 * s₀))) :=
      ((TauCeti.contDiff_heatKernel (E := ℝ) s₀ (k := 0)).continuous.comp
        (continuous_id.sub continuous_const)).mul (by fun_prop)
    exact hc.aestronglyMeasurable.mul
      (hg_meas.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_left_of_right_invariant volume a₀))
  have hdiff_F := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds s₀ (half_pos hs₀_pos))
    (F := fun s y ↦ TauCeti.heatKernel s (y - (s - s₀)) * g (a₀ - y))
    (F' := fun s y ↦ (TauCeti.heatKernel s (y - (s - s₀)) *
      ((y - (s - s₀)) ^ 2 / (4 * s ^ 2) - 1 / (2 * s) +
        (y - (s - s₀)) / (2 * s))) * g (a₀ - y))
    (bound := bound)
    (eventually_of_mem (ball_mem_nhds s₀ (half_pos hs₀_pos)) hmeas_s)
    hint_s0 hmeas_deriv hdom hbound_int
    (Filter.Eventually.of_forall fun y s hs_mem ↦
      (hK_deriv (s := s) (by have hb := (hball_bounds s hs_mem).1; linarith) y).mul_const
        (g (a₀ - y)))
  have hderiv_H_eq : deriv (H s₀) a₀ =
      ∫ y : ℝ, (-(y / (2 * s₀)) * TauCeti.heatKernel s₀ y) * g (a₀ - y) := by
    have hiter :=
      TauCeti.iteratedFDeriv_heatKernel_convolution (E := ℝ) hs₀_pos hg_meas hg_bdd 1 a₀
    have h1 := congrArg (fun L ↦ L ![1]) hiter
    simp only [iteratedFDeriv_one_apply, Matrix.cons_val_zero] at h1
    have hfderiv_H : fderiv ℝ (H s₀) a₀ 1 = deriv (H s₀) a₀ := rfl
    have hint_f1 : Integrable (fun y : ℝ ↦
        (iteratedFDeriv ℝ 1 (TauCeti.heatKernel s₀ : ℝ → ℝ) y).smulRight (g (a₀ - y))) volume := by
      have := TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hs₀_pos 1
      exact MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
        (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ ℝ) ℝ) this hg_meas hg_bdd a₀
    rw [ContinuousMultilinearMap.integral_apply hint_f1] at h1
    rw [← hfderiv_H, h1]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply,
      Matrix.cons_val_zero, smul_eq_mul]
    have hfy : fderiv ℝ (TauCeti.heatKernel s₀ : ℝ → ℝ) y 1 =
        deriv (TauCeti.heatKernel s₀ : ℝ → ℝ) y := rfl
    rw [hfy, (hasDerivAt_heatKernel_real s₀ y).deriv]
  have hlap_H_eq : deriv (deriv (H s₀)) a₀ =
      ∫ y : ℝ, ((y ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀)) * TauCeti.heatKernel s₀ y) *
        g (a₀ - y) := by
    have hlap := TauCeti.laplacian_heatKernel_convolution (E := ℝ) hs₀_pos hg_meas hg_bdd a₀
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
      iteratedDeriv_one] at hlap
    rw [hlap, MeasureTheory.convolution_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [TauCeti.laplacian_heatKernel (E := ℝ) s₀ y, Module.finrank_self, Nat.cast_one,
      Real.norm_eq_abs, sq_abs]
  have hint_lap_part : Integrable (fun y : ℝ ↦
      ((y ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀)) * TauCeti.heatKernel s₀ y) * g (a₀ - y)) volume := by
    have hΔ := TauCeti.laplacian_heatKernel (E := ℝ) s₀
    have h1 : (fun y : ℝ ↦ ((y ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀)) *
        TauCeti.heatKernel s₀ y) * g (a₀ - y)) =
        fun y : ℝ ↦
          (Laplacian.laplacian (TauCeti.heatKernel s₀ : ℝ → ℝ) y) * g (a₀ - y) := by
      ext y
      rw [hΔ y, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
    rw [h1]
    have hint_Δ : Integrable (Laplacian.laplacian (TauCeti.heatKernel s₀ : ℝ → ℝ)) volume := by
      obtain ⟨C₃, _, hC₃⟩ :=
        TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) hs₀_pos 2
      refine ((TauCeti.integrable_heatKernel (E := ℝ) (t := 2 * s₀) (by positivity)).const_mul
        ((1 / (4 * s₀ ^ 2) + 1 / (2 * s₀)) * C₃)).mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact (((TauCeti.contDiff_heatKernel (E := ℝ) s₀
          (k := 2)).laplacian (m := 0) le_rfl).continuous).aestronglyMeasurable
      · rw [Real.norm_eq_abs, hΔ y, Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs,
          abs_mul, abs_of_pos (TauCeti.heatKernel_pos hs₀_pos y)]
        have hy2 : y ^ 2 ≤ (1 + |y|) ^ 2 := by
          rw [← sq_abs y]
          nlinarith [abs_nonneg y]
        have h1y : (1 : ℝ) ≤ (1 + |y|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg y])
        have hcoef : |y ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀)| ≤
            (1 / (4 * s₀ ^ 2) + 1 / (2 * s₀)) * (1 + |y|) ^ 2 := by
          refine (abs_sub _ _).trans ?_
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity : 0 < 1 / (2 * s₀))]
          have ht1 : y ^ 2 / (4 * s₀ ^ 2) ≤ 1 / (4 * s₀ ^ 2) * (1 + |y|) ^ 2 := by
            rw [one_div_mul_eq_div]
            exact div_le_div_of_nonneg_right hy2 (by positivity)
          have ht2 : 1 / (2 * s₀) ≤ 1 / (2 * s₀) * (1 + |y|) ^ 2 :=
            le_mul_of_one_le_right (by positivity) h1y
          linarith
        have hC3y := hC₃ y
        rw [Real.norm_eq_abs] at hC3y
        calc |y ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀)| * TauCeti.heatKernel s₀ y
            ≤ (1 / (4 * s₀ ^ 2) + 1 / (2 * s₀)) *
                ((1 + |y|) ^ 2 * TauCeti.heatKernel s₀ y) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoef (TauCeti.heatKernel_pos hs₀_pos y).le
          _ ≤ (1 / (4 * s₀ ^ 2) + 1 / (2 * s₀)) * (C₃ * TauCeti.heatKernel (2 * s₀) y) :=
              mul_le_mul_of_nonneg_left hC3y (by positivity)
          _ = (1 / (4 * s₀ ^ 2) + 1 / (2 * s₀)) * C₃ * TauCeti.heatKernel (2 * s₀) y := by ring
    exact MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
      (ContinuousLinearMap.lsmul ℝ ℝ) hint_Δ hg_meas hg_bdd a₀
  have hint_deriv_part : Integrable (fun y : ℝ ↦
      (-(y / (2 * s₀)) * TauCeti.heatKernel s₀ y) * g (a₀ - y)) volume := by
    have h1 : (fun y : ℝ ↦ (-(y / (2 * s₀)) * TauCeti.heatKernel s₀ y) * g (a₀ - y)) =
        fun y : ℝ ↦ (iteratedFDeriv ℝ 1 (TauCeti.heatKernel s₀ : ℝ → ℝ) y).smulRight (g (a₀ - y))
          ![1] := by
      ext y
      simp only [ContinuousMultilinearMap.smulRight_apply, iteratedFDeriv_one_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      have hfy : fderiv ℝ (TauCeti.heatKernel s₀ : ℝ → ℝ) y 1 =
          deriv (TauCeti.heatKernel s₀ : ℝ → ℝ) y := rfl
      rw [hfy, (hasDerivAt_heatKernel_real s₀ y).deriv]
    rw [h1]
    have hint_f1 := MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le
      (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin 1 ↦ ℝ) ℝ)
      (TauCeti.integrable_iteratedFDeriv_heatKernel (E := ℝ) hs₀_pos 1) hg_meas hg_bdd a₀
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ ℝ) ℝ ![1]).integrable_comp hint_f1
  have hint_eq : (∫ y : ℝ, (TauCeti.heatKernel s₀ (y - (s₀ - s₀)) *
        ((y - (s₀ - s₀)) ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀) +
          (y - (s₀ - s₀)) / (2 * s₀))) * g (a₀ - y)) =
      deriv (deriv (H s₀)) a₀ - deriv (H s₀) a₀ := by
    rw [hlap_H_eq, hderiv_H_eq, ← integral_sub hint_lap_part hint_deriv_part]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [sub_self, sub_zero]
    ring
  have hs₀_deriv : HasDerivAt (fun s ↦ H s (log x - s))
      (deriv (deriv (H s₀)) a₀ - deriv (H s₀) a₀) s₀ := by
    rw [← hint_eq]
    have hev_F : (fun s ↦ ∫ y : ℝ, TauCeti.heatKernel s (y - (s - s₀)) * g (a₀ - y)) =ᶠ[𝓝 s₀]
        fun s ↦ H s (log x - s) :=
      Filter.Eventually.of_forall fun s ↦ (hrep_y s).symm
    exact hdiff_F.2.congr_of_eventuallyEq hev_F.symm
  have hU_deriv_t : HasDerivAt (fun u ↦ ∫ z, ψ (lognormalSpot x u z) ∂gaussianReal 0 1)
      ((deriv (deriv (H s₀)) a₀ - deriv (H s₀) a₀) * (1 / 2)) τ := by
    have hev_U : (fun u ↦ H (u / 2) (log x - u / 2)) =ᶠ[𝓝 τ]
        fun u ↦ ∫ z, ψ (lognormalSpot x u z) ∂gaussianReal 0 1 := by
      filter_upwards [Ioi_mem_nhds hτ] with u hu'
      exact (unreflected_eq_heatKernel_convolution hx hu').symm
    have hhalf : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2) τ := by
      simpa using (hasDerivAt_id τ).div_const 2
    have hcomp : HasDerivAt (fun u ↦ H (u / 2) (log x - u / 2))
        ((deriv (deriv (H s₀)) a₀ - deriv (H s₀) a₀) * (1 / 2)) τ := by
      simpa [Function.comp_def] using hs₀_deriv.comp τ hhalf
    exact hcomp.congr_of_eventuallyEq hev_U.symm
  refine ⟨hcd_x, hU_deriv_t.differentiableAt, ?_⟩
  rw [hU_deriv_t.deriv, hderiv2]
  field_simp [hx.ne']

/-- Regularity and PDE satisfaction for `reflectedLognormalExpectation ψ B`:
for measurable payoffs `ψ` bounded on `(0, ∞)`, `f(x, τ) = reflectedLognormalExpectation ψ B x τ`
satisfies `∂_τ f = (1 / 2) x^2 ∂_x^2 f` on `x > 0, τ > 0`. -/
theorem reflectedLognormalExpectation_pde {ψ : ℝ → ℝ} {M : ℝ} (hmeas : Measurable ψ)
    (hbdd : ∀ y > 0, |ψ y| ≤ M) {B x τ : ℝ} (hB : 0 < B) (hx : 0 < x) (hτ : 0 < τ) :
    ContDiffAt ℝ 2 (fun y ↦ reflectedLognormalExpectation ψ B y τ) x ∧
      DifferentiableAt ℝ (fun u ↦ reflectedLognormalExpectation ψ B x u) τ ∧
      deriv (fun u ↦ reflectedLognormalExpectation ψ B x u) τ =
        1 / 2 * x ^ 2 *
          deriv (deriv (fun y ↦ reflectedLognormalExpectation ψ B y τ)) x := by
  let U : ℝ → ℝ → ℝ := fun w u ↦ ∫ z, ψ (lognormalSpot w u z) ∂gaussianReal 0 1
  set w₀ : ℝ := B ^ 2 / x
  have hw₀ : 0 < w₀ := div_pos (sq_pos_of_pos hB) hx
  obtain ⟨hU1_cd, hU1_diff, hU1_pde⟩ := unreflected_lognormal_pde hmeas hbdd hx hτ
  obtain ⟨hU2_cd, hU2_diff, hU2_pde⟩ := unreflected_lognormal_pde hmeas hbdd hw₀ hτ
  have hinv_cd : ContDiffAt ℝ 2 (fun y : ℝ ↦ B ^ 2 / y) x :=
    contDiffAt_const.div contDiffAt_id hx.ne'
  have hV_cd : ContDiffAt ℝ 2 (fun y ↦ (y / B) * U (B ^ 2 / y) τ) x := by
    have hcomp : ContDiffAt ℝ 2 (fun y ↦ U (B ^ 2 / y) τ) x :=
      ContDiffAt.comp (f := fun y : ℝ ↦ B ^ 2 / y) (g := fun w : ℝ ↦ U w τ) x hU2_cd hinv_cd
    exact (contDiffAt_id.div_const B).mul hcomp
  refine ⟨?_, ?_, ?_⟩
  · change ContDiffAt ℝ 2 (fun y ↦ U y τ - (y / B) * U (B ^ 2 / y) τ) x
    exact hU1_cd.sub hV_cd
  · change DifferentiableAt ℝ (fun u ↦ U x u - (x / B) * U w₀ u) τ
    exact hU1_diff.sub (hU2_diff.const_mul (x / B))
  · have hV_deriv1_ev : (deriv fun y ↦ (y / B) * U (B ^ 2 / y) τ) =ᶠ[𝓝 x]
        fun y ↦ (1 / B) * U (B ^ 2 / y) τ - (B / y) * deriv (fun w ↦ U w τ) (B ^ 2 / y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hUy := (unreflected_lognormal_pde hmeas hbdd (div_pos (sq_pos_of_pos hB) hy) hτ).1
      have hUy_diff : DifferentiableAt ℝ (fun w ↦ U w τ) (B ^ 2 / y) :=
        hUy.differentiableAt (by norm_num)
      have hdiv_d : HasDerivAt (fun z : ℝ ↦ B ^ 2 / z) (-(B ^ 2) / y ^ 2) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ B ^ 2 * z⁻¹) (B ^ 2 * (-(y ^ 2)⁻¹)) y :=
          (hasDerivAt_inv hy.ne').const_mul (B ^ 2)
        convert h1 using 1
        · ext z; rw [div_eq_mul_inv]
        · ring
      have hUcomp : HasDerivAt (fun z ↦ U (B ^ 2 / z) τ)
          (deriv (fun w ↦ U w τ) (B ^ 2 / y) * (-(B ^ 2) / y ^ 2)) y :=
        hUy_diff.hasDerivAt.comp y hdiv_d
      have hmul : HasDerivAt (fun z ↦ (z / B) * U (B ^ 2 / z) τ)
          ((1 / B) * U (B ^ 2 / y) τ +
            (y / B) * (deriv (fun w ↦ U w τ) (B ^ 2 / y) * (-(B ^ 2) / y ^ 2))) y := by
        simpa using ((hasDerivAt_id y).div_const B).fun_mul hUcomp
      rw [hmul.deriv]
      field_simp [hB.ne', hy.ne']
      ring
    have hV_deriv2 : deriv (deriv fun y ↦ (y / B) * U (B ^ 2 / y) τ) x =
        (B ^ 3 / x ^ 3) * deriv (deriv fun w ↦ U w τ) w₀ := by
      rw [hV_deriv1_ev.deriv_eq]
      have hU2_diff : DifferentiableAt ℝ (fun w ↦ U w τ) w₀ :=
        hU2_cd.differentiableAt (by norm_num)
      have hdiv_d : HasDerivAt (fun z : ℝ ↦ B ^ 2 / z) (-(B ^ 2) / x ^ 2) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ B ^ 2 * z⁻¹) (B ^ 2 * (-(x ^ 2)⁻¹)) x :=
          (hasDerivAt_inv hx.ne').const_mul (B ^ 2)
        convert h1 using 1
        · ext z; rw [div_eq_mul_inv]
        · ring
      have hterm1 : HasDerivAt (fun z ↦ (1 / B) * U (B ^ 2 / z) τ)
          ((1 / B) * (deriv (fun w ↦ U w τ) w₀ * (-(B ^ 2) / x ^ 2))) x :=
        (hU2_diff.hasDerivAt.comp x hdiv_d).const_mul (1 / B)
      have hBdiv : HasDerivAt (fun z ↦ B / z) (-B / x ^ 2) x := by
        have h1 : HasDerivAt (fun z : ℝ ↦ B * z⁻¹) (B * (-(x ^ 2)⁻¹)) x :=
          (hasDerivAt_inv hx.ne').const_mul B
        convert h1 using 1
        · ext z; rw [div_eq_mul_inv]
        · ring
      have hU2'_comp : HasDerivAt (fun z ↦ deriv (fun w ↦ U w τ) (B ^ 2 / z))
          (deriv (deriv fun w ↦ U w τ) w₀ * (-(B ^ 2) / x ^ 2)) x := by
        simpa [Function.comp_def] using
          (differentiableAt_deriv_of_contDiffAt_two hU2_cd).hasDerivAt.comp x hdiv_d
      have hterm2 : HasDerivAt (fun z ↦ (B / z) * deriv (fun w ↦ U w τ) (B ^ 2 / z))
          ((-B / x ^ 2) * deriv (fun w ↦ U w τ) w₀ +
            (B / x) * (deriv (deriv fun w ↦ U w τ) w₀ * (-(B ^ 2) / x ^ 2))) x :=
        hBdiv.fun_mul hU2'_comp
      rw [(hterm1.fun_sub hterm2).deriv]
      field_simp [hB.ne', hx.ne']
      ring
    have hderiv_sub1 : (deriv fun y ↦ U y τ - (y / B) * U (B ^ 2 / y) τ) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun z ↦ U z τ) y - deriv (fun z ↦ (z / B) * U (B ^ 2 / z) τ) y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have h1 := ((unreflected_lognormal_pde hmeas hbdd hy hτ).1).differentiableAt (by norm_num)
      have h2Uy := (unreflected_lognormal_pde hmeas hbdd (div_pos (sq_pos_of_pos hB) hy) hτ).1
      have h2Ucomp : ContDiffAt ℝ 2 (fun z ↦ U (B ^ 2 / z) τ) y :=
        ContDiffAt.comp (f := fun z : ℝ ↦ B ^ 2 / z) (g := fun w : ℝ ↦ U w τ) y
          h2Uy (contDiffAt_const.div contDiffAt_id hy.ne')
      have h2 : DifferentiableAt ℝ (fun z ↦ (z / B) * U (B ^ 2 / z) τ) y :=
        ((contDiffAt_id.div_const B).mul h2Ucomp).differentiableAt (by norm_num)
      exact deriv_fun_sub h1 h2
    have hderiv_sub2 : deriv (deriv fun y ↦ reflectedLognormalExpectation ψ B y τ) x =
        deriv (deriv fun y ↦ U y τ) x - deriv (deriv fun y ↦ (y / B) * U (B ^ 2 / y) τ) x := by
      have hf' : (fun y ↦ reflectedLognormalExpectation ψ B y τ) =
          fun y ↦ U y τ - (y / B) * U (B ^ 2 / y) τ := by
        ext y
        exact reflectedLognormalExpectation_def ψ B y τ
      rw [hf', hderiv_sub1.deriv_eq]
      exact deriv_fun_sub (differentiableAt_deriv_of_contDiffAt_two hU1_cd)
        (differentiableAt_deriv_of_contDiffAt_two hV_cd)
    have hderiv_t : deriv (fun u ↦ reflectedLognormalExpectation ψ B x u) τ =
        deriv (fun u ↦ U x u) τ - (x / B) * deriv (fun u ↦ U w₀ u) τ := by
      have hf' : (fun u ↦ reflectedLognormalExpectation ψ B x u) =
          fun u ↦ U x u - (x / B) * U w₀ u := by
        ext u
        exact reflectedLognormalExpectation_def ψ B x u
      rw [hf', deriv_fun_sub hU1_diff (hU2_diff.const_mul (x / B)), deriv_const_mul _ hU2_diff]
    rw [hderiv_t, hderiv_sub2, hU1_pde, hU2_pde, hV_deriv2]
    dsimp [w₀]
    field_simp [hB.ne', hx.ne']
    ring

/-- Initial limit as `τ → 0⁺` for bounded measurable payoffs continuous at `x > B` and
supported on `(B, ∞)`: `reflectedLognormalExpectation ψ B p.1 p.2 → ψ x` as
`(p.1, p.2) → (x, 0⁺)`. -/
theorem tendsto_reflectedLognormalExpectation_zero {ψ : ℝ → ℝ} {M B x : ℝ}
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M)
    (hsupp : ∀ y ∈ Ioc 0 B, ψ y = 0) (hcont : ContinuousAt ψ x) (hB : 0 < B) (hx : B < x) :
    Tendsto (fun p : ℝ × ℝ ↦ reflectedLognormalExpectation ψ B p.1 p.2)
      (𝓝 x ×ˢ 𝓝[>] 0) (𝓝 (ψ x)) := by
  let g : ℝ → ℝ := fun u ↦ ψ (exp u)
  obtain ⟨hg_meas, hg_bdd⟩ := exp_comp_aestronglyMeasurable_bound hmeas hbdd
  have hx_pos : 0 < x := hB.trans hx
  have hcont_g1 : ContinuousAt g (log x) := by
    change ContinuousAt (ψ ∘ exp) (log x)
    have hcont' : ContinuousAt ψ (exp (log x)) := by rwa [exp_log hx_pos]
    exact ContinuousAt.comp hcont' continuous_exp.continuousAt
  have hw₀ : B ^ 2 / x < B := by
    rw [div_lt_iff₀ hx_pos]
    nlinarith
  have hw₀_pos : 0 < B ^ 2 / x := div_pos (sq_pos_of_pos hB) hx_pos
  have hg_zero_nbhd : ∀ᶠ u in 𝓝 (log (B ^ 2 / x)), g u = 0 := by
    have hlt_B : ∀ᶠ u in 𝓝 (log (B ^ 2 / x)), exp u < B := by
      have hcont_exp : ContinuousAt exp (log (B ^ 2 / x)) := continuous_exp.continuousAt
      have hev := hcont_exp.tendsto (Iio_mem_nhds (by rw [exp_log hw₀_pos]; exact hw₀))
      exact hev
    filter_upwards [hlt_B] with u hu
    exact hsupp (exp u) ⟨exp_pos u, hu.le⟩
  have hcont_g2 : ContinuousAt g (log (B ^ 2 / x)) :=
    (continuousAt_const (y := (0 : ℝ))).congr (hg_zero_nbhd.mono fun _ h ↦ h.symm)
  have hg_zero : g (log (B ^ 2 / x)) = 0 := hsupp (exp (log (B ^ 2 / x)))
    ⟨exp_pos _, by rw [exp_log hw₀_pos]; exact hw₀.le⟩
  have hconv1 : Tendsto (fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (log x)) (𝓝 (g (log x))) :=
    TauCeti.tendsto_heatKernel_convolution hg_meas hg_bdd hcont_g1
  have hconv2 : Tendsto (fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2)
      (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (log (B ^ 2 / x))) (𝓝 (0 : ℝ)) := by
    have h2 : Tendsto (fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2)
        (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (log (B ^ 2 / x))) (𝓝 (g (log (B ^ 2 / x)))) :=
      TauCeti.tendsto_heatKernel_convolution hg_meas hg_bdd hcont_g2
    rwa [hg_zero] at h2
  have hsnd : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hmap1 : Tendsto (fun p : ℝ × ℝ ↦ (p.2 / 2, log p.1 - p.2 / 2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (log x)) := by
    refine Tendsto.prodMk ?_ ?_
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using hsnd.div_const 2
      · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
        exact half_pos hp.2
    · have h0 : log x = log x - 0 / 2 := by ring
      rw [h0]
      exact ((continuousAt_log hx_pos.ne').tendsto.comp tendsto_fst).sub (hsnd.div_const 2)
  have hmap2 : Tendsto (fun p : ℝ × ℝ ↦ (p.2 / 2, log (B ^ 2 / p.1) - p.2 / 2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (log (B ^ 2 / x))) := by
    refine Tendsto.prodMk ?_ ?_
    · refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using hsnd.div_const 2
      · filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with p hp
        exact half_pos hp.2
    · have h0 : log (B ^ 2 / x) = log (B ^ 2 / x) - 0 / 2 := by ring
      rw [h0]
      have hlog_cont : ContinuousAt (fun y : ℝ ↦ log (B ^ 2 / y)) x :=
        (continuousAt_log hw₀_pos.ne').comp (continuousAt_const.div continuousAt_id hx_pos.ne')
      exact (hlog_cont.tendsto.comp tendsto_fst).sub (hsnd.div_const 2)
  have hU1 : Tendsto (fun p : ℝ × ℝ ↦ ∫ z, ψ (lognormalSpot p.1 p.2 z) ∂gaussianReal 0 1)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (ψ x)) := by
    have heq : g (log x) = ψ x := by dsimp [g]; rw [exp_log hx_pos]
    rw [← heq]
    refine (hconv1.comp hmap1).congr' ?_
    filter_upwards [prod_mem_prod (Ioi_mem_nhds hx_pos) self_mem_nhdsWithin] with p hp
    exact (unreflected_eq_heatKernel_convolution hp.1 hp.2).symm
  have hU2 : Tendsto (fun p : ℝ × ℝ ↦
      (p.1 / B) * ∫ z, ψ (lognormalSpot (B ^ 2 / p.1) p.2 z) ∂gaussianReal 0 1)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h0 : (x / B) * (0 : ℝ) = 0 := by ring
    have hmul : Tendsto (fun p : ℝ × ℝ ↦
        (p.1 / B) * ((TauCeti.heatKernel (p.2 / 2) ⋆ g) (log (B ^ 2 / p.1) - p.2 / 2)))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((x / B) * (0 : ℝ))) :=
      (tendsto_fst.div_const B).mul (hconv2.comp hmap2)
    rw [h0] at hmul
    refine hmul.congr' ?_
    filter_upwards [prod_mem_prod (Ioi_mem_nhds hx_pos) self_mem_nhdsWithin] with p hp
    exact congrArg ((p.1 / B) * ·)
      (unreflected_eq_heatKernel_convolution (div_pos (sq_pos_of_pos hB) hp.1) hp.2).symm
  have hsub := hU1.sub hU2
  rw [sub_zero] at hsub
  refine hsub.congr' (Eventually.of_forall fun p ↦ ?_)
  exact (reflectedLognormalExpectation_def ψ B p.1 p.2).symm

/-- Joint differentiability of `(x, τ) ↦ reflectedLognormalExpectation ψ B x τ` on
`(0, ∞) × (0, ∞)` for measurable payoffs `ψ` bounded on `(0, ∞)`. -/
theorem differentiableAt_uncurry_reflectedLognormalExpectation {ψ : ℝ → ℝ} {M B x τ : ℝ}
    (hmeas : Measurable ψ) (hbdd : ∀ y > 0, |ψ y| ≤ M)
    (hB : 0 < B) (hx : 0 < x) (hτ : 0 < τ) :
    DifferentiableAt ℝ (Function.uncurry (reflectedLognormalExpectation ψ B)) (x, τ) := by
  let g : ℝ → ℝ := fun u ↦ ψ (exp u)
  obtain ⟨hg_meas, hg_bdd⟩ := exp_comp_aestronglyMeasurable_bound hmeas hbdd
  have hconv_diff : ∀ {s₀ a₀ : ℝ}, 0 < s₀ →
      DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2) (s₀, a₀) := by
    intro s₀ a₀ hs₀
    let r₀ : ℝ := min (s₀ / 2) 1
    have hr₀ : 0 < r₀ := lt_min (half_pos hs₀) zero_lt_one
    have hball : ∀ q ∈ ball (s₀, a₀) r₀,
        s₀ / 2 < q.1 ∧ q.1 < 2 * s₀ ∧ |q.2 - a₀| ≤ 1 := by
      intro q hq
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hq
      have hr1 : r₀ ≤ s₀ / 2 := min_le_left _ _
      have hr2 : r₀ ≤ 1 := min_le_right _ _
      exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    let K : ℝ × ℝ → ℝ → ℝ := fun q y ↦ TauCeti.heatKernel q.1 (q.2 - y)
    have hK_diff : ∀ (y : ℝ) (q : ℝ × ℝ), 0 < q.1 → DifferentiableAt ℝ (fun p ↦ K p y) q := by
      intro y q hq1
      have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) q := differentiableAt_fst (𝕜 := ℝ)
      have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) q := differentiableAt_snd (𝕜 := ℝ)
      have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (4 * π * p.1) ^ (-(1 : ℝ) / 2)) q :=
        ((hfst.const_mul (4 * π)).hasFDerivAt.rpow_const (Or.inl (by positivity))).differentiableAt
      have hnum : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ -(p.2 - y) ^ 2) q :=
        ((hsnd.sub_const y).fun_pow 2).fun_neg
      have hden : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ 4 * p.1) q :=
        hfst.const_mul (4 : ℝ)
      have h2' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ exp (-(p.2 - y) ^ 2 * (4 * p.1)⁻¹)) q :=
        (hnum.mul (hden.inv (by positivity : 0 < 4 * q.1).ne')).exp
      have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ exp (-(p.2 - y) ^ 2 / (4 * p.1))) q := by
        convert h2' using 3
        ring
      have heq : (fun p ↦ K p y) =
          fun p ↦ (4 * π * p.1) ^ (-(1 : ℝ) / 2) * exp (-(p.2 - y) ^ 2 / (4 * p.1)) := by
        ext p
        simp only [K, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
          Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact h1.mul h2
    have hK_fderiv : ∀ (y : ℝ) (q : ℝ × ℝ), 0 < q.1 →
        fderiv ℝ (fun p ↦ K p y) q =
          (K q y * ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1))) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (K q y * (-(q.2 - y) / (2 * q.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      intro y q hq1
      have hfd := (hK_diff y q hq1).hasFDerivAt
      have hs_der : HasDerivAt (fun s ↦ K (s, q.2) y)
          (K q y * ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1))) q.1 := by
        have hpi : 0 < 4 * π * q.1 := by positivity
        have h1 : HasDerivAt (fun s : ℝ ↦ (4 * π * s) ^ (-(1 : ℝ) / 2))
            ((4 * π) * (-(1 : ℝ) / 2) * (4 * π * q.1) ^ (-(1 : ℝ) / 2 - 1)) q.1 := by
          simpa [mul_comm, mul_assoc] using
            ((hasDerivAt_id q.1).const_mul (4 * π)).rpow_const (p := -(1 : ℝ) / 2)
              (Or.inl hpi.ne')
        have h2 : HasDerivAt (fun s : ℝ ↦ exp (-(q.2 - y) ^ 2 / (4 * s)))
            (exp (-(q.2 - y) ^ 2 / (4 * q.1)) * (-(-(q.2 - y) ^ 2) * 4 / (4 * q.1) ^ 2)) q.1 := by
          have hd := (hasDerivAt_const q.1 (-(q.2 - y) ^ 2)).div
            ((hasDerivAt_id q.1).const_mul 4) (mul_pos (by norm_num) hq1).ne'
          simpa using hd.exp
        have heq : (fun s ↦ K (s, q.2) y) =
            fun s ↦ (4 * π * s) ^ (-(1 : ℝ) / 2) * exp (-(q.2 - y) ^ 2 / (4 * s)) := by
          ext s
          simp only [K, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
            Real.norm_eq_abs, sq_abs]
        rw [heq]
        convert h1.fun_mul h2 using 1
        simp only [K, TauCeti.heatKernel_apply, Module.finrank_self, Nat.cast_one,
          Real.norm_eq_abs, sq_abs]
        have hpow : (4 * π * q.1) ^ (-(1 : ℝ) / 2 - 1) =
            (4 * π * q.1) ^ (-(1 : ℝ) / 2) * (4 * π * q.1)⁻¹ := by
          rw [rpow_sub hpi, rpow_one, div_eq_mul_inv]
        rw [hpow]
        field_simp [hq1.ne', pi_pos.ne']
        ring
      have ha_der : HasDerivAt (fun a ↦ K (q.1, a) y)
          (K q y * (-(q.2 - y) / (2 * q.1))) q.2 := by
        have hsub : HasDerivAt (fun a : ℝ ↦ a - y) 1 q.2 := by
          simpa using (hasDerivAt_id q.2).sub_const y
        have hcomp := (hasDerivAt_heatKernel_real q.1 (q.2 - y)).comp q.2 hsub
        convert hcomp using 1
        · funext a; dsimp [K, Function.comp]
        · dsimp [K]; ring
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
      calc fderiv ℝ (fun p ↦ K p y) q v
          = fderiv ℝ (fun p ↦ K p y) q (v.1 • (1, 0) + v.2 • (0, 1)) := by rw [← hv]
        _ = v.1 * fderiv ℝ (fun p ↦ K p y) q (1, 0) +
              v.2 * fderiv ℝ (fun p ↦ K p y) q (0, 1) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = v.1 * deriv (fun s ↦ K (s, q.2) y) q.1 +
              v.2 * deriv (fun a ↦ K (q.1, a) y) q.2 := by
            have hc1 : HasDerivAt ((fun p ↦ K p y) ∘ fun s ↦ (s, q.2))
                (fderiv ℝ (fun p ↦ K p y) q (1, 0)) q.1 :=
              hfd.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
            have hc2 : HasDerivAt ((fun p ↦ K p y) ∘ fun a ↦ (q.1, a))
                (fderiv ℝ (fun p ↦ K p y) q (0, 1)) q.2 :=
              hfd.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
            rw [← hc1.deriv, ← hc2.deriv]
            rfl
        _ = _ := by
            rw [hs_der.deriv, ha_der.deriv]
            simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
              ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
            ring
    obtain ⟨C₂, _, hC₂⟩ :=
      TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := ℝ) (t := 4 * s₀) (by positivity) 2
    set C_t : ℝ := (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
      (2 ^ ((1 : ℝ) / 2) * exp ((1 : ℝ) ^ 2 / (4 * (2 * s₀))))
    set C_p : ℝ := (1 / (s₀ / 2) ^ 2 + 1 / (2 * (s₀ / 2)) + 1 / (2 * (s₀ / 2))) * 4
    set bound : ℝ → ℝ := fun y ↦
      C_t * C_p * C₂ * TauCeti.heatKernel (2 * (4 * s₀)) (a₀ - y) * max M 0
    have hbound_int : Integrable bound volume := by
      have hbase := (TauCeti.integrable_heatKernel (E := ℝ) (t := 2 * (4 * s₀))
        (by positivity)).comp_sub_left a₀
      exact (hbase.const_mul (C_t * C_p * C₂)).mul_const (max M 0)
    let F : ℝ × ℝ → ℝ → ℝ := fun q y ↦ K q y * g y
    let F' : ℝ × ℝ → ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun q y ↦ (g y) • fderiv ℝ (fun p ↦ K p y) q
    have hF_meas : ∀ᶠ q in 𝓝 (s₀, a₀), AEStronglyMeasurable (F q) volume := by
      refine Filter.Eventually.of_forall fun q ↦ ?_
      have hc : Continuous (fun y ↦ K q y) :=
        (TauCeti.contDiff_heatKernel (E := ℝ) q.1 (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)
      exact hc.aestronglyMeasurable.mul hg_meas
    have hF_int : Integrable (F (s₀, a₀)) volume := by
      have hK_int : Integrable (fun y ↦ K (s₀, a₀) y) volume :=
        (TauCeti.integrable_heatKernel (E := ℝ) hs₀).comp_sub_left a₀
      simpa [F, mul_comm] using hK_int.bdd_mul hg_meas hg_bdd
    have hF'_meas : AEStronglyMeasurable (F' (s₀, a₀)) volume := by
      have hc : Continuous (fun y ↦ fderiv ℝ (fun p ↦ K p y) (s₀, a₀)) := by
        have heq : (fun y ↦ fderiv ℝ (fun p ↦ K p y) (s₀, a₀)) = fun y ↦
            (K (s₀, a₀) y * ((a₀ - y) ^ 2 / (4 * s₀ ^ 2) - 1 / (2 * s₀))) •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            (K (s₀, a₀) y * (-(a₀ - y) / (2 * s₀))) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
          funext y
          exact hK_fderiv y (s₀, a₀) hs₀
        rw [heq]
        have hKc : Continuous (fun y ↦ K (s₀, a₀) y) :=
          (TauCeti.contDiff_heatKernel (E := ℝ) s₀ (k := 0)).continuous.comp
            (continuous_const.sub continuous_id)
        fun_prop
      exact hg_meas.smul hc.aestronglyMeasurable
    have h_bound : ∀ᵐ y ∂volume, ∀ q ∈ ball (s₀, a₀) r₀, ‖F' q y‖ ≤ bound y := by
      refine ae_of_all _ fun y q hq ↦ ?_
      obtain ⟨hq1_lo, hq1_hi, hq2⟩ := hball q hq
      have hq1 : 0 < q.1 := by linarith
      set z := a₀ - y
      set h := q.2 - a₀
      have hh : |h| ≤ 1 := hq2
      have hqz : q.2 - y = z + h := by dsimp [z, h]; ring
      have hK1 : K q y ≤ (2 * s₀ / q.1) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (2 * s₀) (z + h) := by
        simpa [K, hqz, Module.finrank_self] using
          TauCeti.heatKernel_le_mul_heatKernel hq1 hq1_hi.le (z + h)
      have hK2 : TauCeti.heatKernel (2 * s₀) (z + h) ≤
          2 ^ ((1 : ℝ) / 2) * exp (h ^ 2 / (4 * (2 * s₀))) *
            TauCeti.heatKernel (2 * (2 * s₀)) z := by
        simpa [Module.finrank_self, Real.norm_eq_abs, sq_abs] using
          TauCeti.heatKernel_add_le (by positivity : 0 < 2 * s₀) z h
      have hK3 : (2 * s₀ / q.1) ^ ((1 : ℝ) / 2) ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) :=
        rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hq1_lo.le) (by positivity)
      have hKh : exp (h ^ 2 / (4 * (2 * s₀))) ≤ exp ((1 : ℝ) ^ 2 / (4 * (2 * s₀))) :=
        exp_le_exp.mpr (div_le_div_of_nonneg_right
          (by rw [← sq_abs h]; nlinarith [abs_nonneg h]) (by positivity))
      have hK4 : 0 ≤ TauCeti.heatKernel (4 * s₀) z := (TauCeti.heatKernel_pos (by positivity) z).le
      have hK_le : K q y ≤ C_t * TauCeti.heatKernel (4 * s₀) z := by
        calc K q y ≤ (2 * s₀ / q.1) ^ ((1 : ℝ) / 2) * TauCeti.heatKernel (2 * s₀) (z + h) := hK1
          _ ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
                (2 ^ ((1 : ℝ) / 2) * exp (h ^ 2 / (4 * (2 * s₀))) *
                  TauCeti.heatKernel (2 * (2 * s₀)) z) :=
              mul_le_mul hK3 hK2 (TauCeti.heatKernel_pos (by positivity) (z + h)).le (by positivity)
          _ ≤ (2 * s₀ / (s₀ / 2)) ^ ((1 : ℝ) / 2) *
                (2 ^ ((1 : ℝ) / 2) * exp ((1 : ℝ) ^ 2 / (4 * (2 * s₀))) *
                  TauCeti.heatKernel (4 * s₀) z) := by
              have h4 : 2 * (2 * s₀) = 4 * s₀ := by ring
              rw [h4]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKh (by positivity)) hK4)
                (by positivity)
          _ = C_t * TauCeti.heatKernel (4 * s₀) z := by ring
      have hz_abs : |q.2 - y| ≤ 2 * (1 + |z|) := by
        rw [hqz]
        calc |z + h| ≤ |z| + |h| := abs_add_le z h
          _ ≤ |z| + 1 := by linarith
          _ ≤ 2 * (1 + |z|) := by linarith [abs_nonneg z]
      have hpoly : |(q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)| +
          |-(q.2 - y) / (2 * q.1)| ≤ C_p * (1 + |z|) ^ 2 := by
        have h1 : (q.2 - y) ^ 2 / (4 * q.1 ^ 2) ≤ (2 * (1 + |z|)) ^ 2 / (s₀ / 2) ^ 2 := by
          have hsq : (q.2 - y) ^ 2 ≤ (2 * (1 + |z|)) ^ 2 := by
            rw [← sq_abs (q.2 - y)]
            exact sq_le_sq' (by linarith [abs_nonneg (q.2 - y), abs_nonneg z]) hz_abs
          exact div_le_div₀ (by positivity) hsq (by positivity) (by nlinarith)
        have h2 : 1 / (2 * q.1) ≤ 1 / (2 * (s₀ / 2)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
        have h3 : |-(q.2 - y) / (2 * q.1)| ≤ 2 * (1 + |z|) / (2 * (s₀ / 2)) := by
          rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * q.1)]
          exact div_le_div₀ (by positivity) hz_abs (by positivity) (by linarith)
        have hz1 : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
        have hz2 : 1 ≤ (1 + |z|) ^ 2 := one_le_pow₀ hz1
        have hpoly1 : 1 ≤ 4 * (1 + |z|) ^ 2 := by linarith
        have hpoly2 : 2 * (1 + |z|) ≤ 4 * (1 + |z|) ^ 2 := by nlinarith
        calc |(q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)| + |-(q.2 - y) / (2 * q.1)|
            ≤ ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) + 1 / (2 * q.1)) + |-(q.2 - y) / (2 * q.1)| := by
              gcongr
              refine (abs_sub _ _).trans_eq ?_
              rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity : 0 < 1 / (2 * q.1))]
          _ ≤ ((2 * (1 + |z|)) ^ 2 / (s₀ / 2) ^ 2 + 1 / (2 * (s₀ / 2))) +
                2 * (1 + |z|) / (2 * (s₀ / 2)) := add_le_add (add_le_add h1 h2) h3
          _ ≤ (1 / (s₀ / 2) ^ 2) * (4 * (1 + |z|) ^ 2) +
                (1 / (2 * (s₀ / 2))) * (4 * (1 + |z|) ^ 2) +
                (1 / (2 * (s₀ / 2))) * (4 * (1 + |z|) ^ 2) := by
              refine add_le_add (add_le_add (le_of_eq (by ring)) ?_) ?_
              · calc 1 / (2 * (s₀ / 2)) = (1 / (2 * (s₀ / 2))) * 1 := by ring
                  _ ≤ (1 / (2 * (s₀ / 2))) * (4 * (1 + |z|) ^ 2) :=
                      mul_le_mul_of_nonneg_left hpoly1 (by positivity)
              · calc 2 * (1 + |z|) / (2 * (s₀ / 2)) =
                    (1 / (2 * (s₀ / 2))) * (2 * (1 + |z|)) := by ring
                  _ ≤ (1 / (2 * (s₀ / 2))) * (4 * (1 + |z|) ^ 2) :=
                      mul_le_mul_of_nonneg_left hpoly2 (by positivity)
          _ = C_p * (1 + |z|) ^ 2 := by dsimp [C_p]; ring
      have hK_pos : 0 ≤ K q y := (TauCeti.heatKernel_pos hq1 _).le
      have hfst_norm : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [ContinuousLinearMap.coe_fst', one_mul, Prod.norm_def]
          exact le_max_left ‖p.1‖ ‖p.2‖
      have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
          rw [ContinuousLinearMap.coe_snd', one_mul, Prod.norm_def]
          exact le_max_right ‖p.1‖ ‖p.2‖
      have hnorm_fd : ‖fderiv ℝ (fun p ↦ K p y) q‖ ≤
          K q y * (|(q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)| + |-(q.2 - y) / (2 * q.1)|) := by
        rw [hK_fderiv y q hq1]
        calc ‖(K q y * ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1))) •
                ContinuousLinearMap.fst ℝ ℝ ℝ +
              (K q y * (-(q.2 - y) / (2 * q.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ ‖(K q y * ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1))) •
                ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
              ‖(K q y * (-(q.2 - y) / (2 * q.1))) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
              norm_add_le _ _
          _ ≤ |K q y * ((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1))| * 1 +
              |K q y * (-(q.2 - y) / (2 * q.1))| * 1 := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              gcongr
          _ = K q y * (|(q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)| +
                |-(q.2 - y) / (2 * q.1)|) := by
              rw [abs_mul, abs_mul, abs_of_nonneg hK_pos]
              ring
      have hg_le : |g y| ≤ max M 0 := (hbdd (exp y) (exp_pos y)).trans (le_max_left M 0)
      have hC2z := hC₂ z
      rw [Real.norm_eq_abs] at hC2z
      dsimp [F']
      rw [norm_smul, Real.norm_eq_abs]
      calc |g y| * ‖fderiv ℝ (fun p ↦ K p y) q‖
          ≤ max M 0 * (K q y * (|(q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)| +
              |-(q.2 - y) / (2 * q.1)|)) :=
            mul_le_mul hg_le hnorm_fd (norm_nonneg _) (by positivity)
        _ ≤ max M 0 * ((C_t * TauCeti.heatKernel (4 * s₀) z) * (C_p * (1 + |z|) ^ 2)) := by
            gcongr
        _ = C_t * C_p * ((1 + |z|) ^ 2 * TauCeti.heatKernel (4 * s₀) z) * max M 0 := by ring
        _ ≤ C_t * C_p * (C₂ * TauCeti.heatKernel (2 * (4 * s₀)) z) * max M 0 := by gcongr
        _ = bound y := by dsimp [bound, z]; ring
    have h_diff : ∀ᵐ y ∂volume, ∀ q ∈ ball (s₀, a₀) r₀, HasFDerivAt (F · y) (F' q y) q := by
      refine ae_of_all _ fun y q hq ↦ ?_
      have hq1 : 0 < q.1 := by linarith [(hball q hq).1]
      simpa [F, F', smul_eq_mul, mul_comm] using
        ((hK_diff y q hq1).hasFDerivAt.mul_const (g y))
    have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds (s₀, a₀) hr₀)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff
    have heq_conv : (fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2) =
        fun q : ℝ × ℝ ↦ ∫ y : ℝ, F q y := by
      ext q
      simp only [F, K, MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hinv := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ ↦ TauCeti.heatKernel q.1 y * g (q.2 - y)) volume q.2
      simpa [sub_sub_cancel] using hinv.symm
    rw [heq_conv]
    exact hfd.differentiableAt
  let U : ℝ × ℝ → ℝ := fun p ↦ ∫ z, ψ (lognormalSpot p.1 p.2 z) ∂gaussianReal 0 1
  have hU_diff : ∀ {y u : ℝ}, 0 < y → 0 < u → DifferentiableAt ℝ U (y, u) := by
    intro y u hy hu
    have hev : U =ᶠ[𝓝 (y, u)]
        fun p : ℝ × ℝ ↦ (TauCeti.heatKernel (p.2 / 2) ⋆ g) (log p.1 - p.2 / 2) := by
      rw [nhds_prod_eq]
      filter_upwards [prod_mem_prod (Ioi_mem_nhds hy) (Ioi_mem_nhds hu)] with p hp
      exact unreflected_eq_heatKernel_convolution hp.1 hp.2
    have hfst : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (y, u) := differentiableAt_fst (𝕜 := ℝ)
    have hsnd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (y, u) := differentiableAt_snd (𝕜 := ℝ)
    have hsnd_half : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 / 2) (y, u) := by
      simp only [div_eq_mul_inv]
      exact hsnd.mul_const (2⁻¹ : ℝ)
    have hlog : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ log p.1) (y, u) :=
      DifferentiableAt.comp (y, u) (differentiableAt_log hy.ne') hfst
    have hmap : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.2 / 2, log p.1 - p.2 / 2)) (y, u) :=
      hsnd_half.prodMk (hlog.fun_sub hsnd_half)
    have hcomp : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
        (TauCeti.heatKernel (p.2 / 2) ⋆ g) (log p.1 - p.2 / 2)) (y, u) :=
      DifferentiableAt.comp (g := fun q : ℝ × ℝ ↦ (TauCeti.heatKernel q.1 ⋆ g) q.2)
        (y, u) (hconv_diff (half_pos hu)) hmap
    exact hcomp.congr_of_eventuallyEq hev
  have hfst₀ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1) (x, τ) := differentiableAt_fst (𝕜 := ℝ)
  have hsnd₀ : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2) (x, τ) := differentiableAt_snd (𝕜 := ℝ)
  have hconstB : DifferentiableAt ℝ (fun _ : ℝ × ℝ ↦ B ^ 2) (x, τ) :=
    differentiableAt_const (B ^ 2)
  have hinv : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (B ^ 2 / p.1, p.2)) (x, τ) := by
    simpa only [div_eq_mul_inv, Pi.mul_apply, Pi.inv_apply] using
      (hconstB.mul (hfst₀.inv hx.ne')).prodMk hsnd₀
  have hU2 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ U (B ^ 2 / p.1, p.2)) (x, τ) :=
    DifferentiableAt.comp (g := U) (x, τ) (hU_diff (div_pos (sq_pos_of_pos hB) hx) hτ) hinv
  have heq_ref : Function.uncurry (reflectedLognormalExpectation ψ B) =
      fun p : ℝ × ℝ ↦ U p - (p.1 / B) * U (B ^ 2 / p.1, p.2) := by
    ext p
    exact reflectedLognormalExpectation_def ψ B p.1 p.2
  rw [heq_ref]
  have hdivB : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 / B) (x, τ) := by
    simp only [div_eq_mul_inv]
    exact hfst₀.mul_const B⁻¹
  exact (hU_diff hx hτ).fun_sub (hdivB.mul hU2)

end Papers.arxiv_2203_05719
