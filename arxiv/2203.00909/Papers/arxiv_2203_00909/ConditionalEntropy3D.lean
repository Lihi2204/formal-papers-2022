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

public import Papers.arxiv_2203_00909.ChannelLaw
public import Papers.arxiv_2203_00909.EnvelopeEntropy1D
public import Papers.arxiv_2203_00909.EnvelopeEntropy3D

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Exact 3D Conditional Differential Entropy Reduction

This module establishes the exact phase-rotation and coordinate-shift reduction of the conditional
output density `condJointPDFGivenX` to `jointCondDensity3D`, the exact integral representation of
the conditional differential entropy $\mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X})$, the
$\rho = 0$ decomposition `jointCondEntropy3D_zero`, and shared Gaussian/integrability helpers
for Yanyan Wang, Wanchun Liu, and Xiangyun Zhou, *"Splitting Receiver with Joint Envelope and
Coherent Detection"* (`arXiv:2203.00909v1`):

- `condJointPDFGivenX_pos` and `condJointPDFGivenX_eq_jointCondDensity3D`: phase de-rotation by
  `phaseFactor (-Complex.arg x)` and coordinate shifts reduce `condJointPDFGivenX` to
  `jointCondDensity3D` at signal radius $r = \sqrt{P}\|\tilde{h}\|\|\tilde{x}\|$.
- `condOutputDiffEntropyBits_eq_integral_jointCondEntropy3D`: exact reduction of
  $\mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X})$ to the Gaussian expectation of
  `jointCondEntropy3D`.
- `jointCondEntropy3D_zero`: exact decomposition at $\rho = 0$ into the 2D Gaussian CD noise
  entropy plus `envCondEntropy1D`.
-/

public section

open Complex Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_00909

/-! ### 1. Phase-Rotation, Gaussian, and Measure-Theory Helpers -/

private noncomputable def unitMulLinearIsometry (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := u * z
  invFun z := star u * z
  left_inv z := by
    dsimp only
    have hsu : star u * u = 1 := by
      change (starRingEnd ℂ) u * u = 1
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    rw [← mul_assoc, hsu, one_mul]
  right_inv z := by
    dsimp only
    have hus : u * star u = 1 := by
      change u * (starRingEnd ℂ) u = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]
    rw [← mul_assoc, hus, one_mul]
  map_add' := mul_add u
  map_smul' c z := by
    simp only [RingHom.id_apply, Complex.real_smul]
    ring
  norm_map' z := by
    change ‖u * z‖ = ‖z‖
    rw [norm_mul, hu, one_mul]

private noncomputable def unitMulMeasurableEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵐ ℂ :=
  (unitMulLinearIsometry u hu).toHomeomorph.toMeasurableEquiv

private lemma measurePreserving_unitMul (u : ℂ) (hu : ‖u‖ = 1) :
    MeasurePreserving (unitMulMeasurableEquiv u hu) volume volume :=
  (unitMulLinearIsometry u hu).measurePreserving

lemma integral_unitMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℂ) (hu : ‖u‖ = 1) (g : ℂ → E) :
    ∫ z : ℂ, g (u * z) = ∫ z : ℂ, g z :=
  (measurePreserving_unitMul u hu).integral_comp' g

lemma norm_mul_phaseFactor_arg (x : ℂ) :
    (‖x‖ : ℂ) * phaseFactor (Complex.arg x) = x := by
  rw [phaseFactor_def]
  exact Complex.norm_mul_exp_arg_mul_I x

private lemma normSq_sub_phaseFactor_mul (φ : ℝ) (a b : ℂ) :
    Complex.normSq (a - phaseFactor φ * b) =
      Complex.normSq (phaseFactor (-φ) * a - b) := by
  have heq : a - phaseFactor φ * b = phaseFactor φ * (phaseFactor (-φ) * a - b) := by
    rw [mul_sub, ← mul_assoc, phaseFactor_mul_neg_self, one_mul]
  have hns : Complex.normSq (phaseFactor φ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_phaseFactor, one_pow]
  rw [heq, Complex.normSq_mul, hns, one_mul]

lemma toNNReal_pos_ne_zero {v : ℝ} (hv : 0 < v) : v.toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr hv).ne'

private lemma toNNReal_half_pos_ne_zero {v : ℝ} (hv : 0 < v) : (v / 2).toNNReal ≠ 0 :=
  toNNReal_pos_ne_zero (half_pos hv)

private lemma gaussianPDFReal_apply_pos (μ : ℝ) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal μ v.toNNReal x =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - μ) ^ 2 / (2 * v)) := by
  rw [gaussianPDFReal_def, Real.coe_toNNReal v hv.le]

lemma gaussianPDFReal_add_mean (μ c : ℝ) (v : ℝ≥0) (y : ℝ) :
    gaussianPDFReal (μ + c) v y = gaussianPDFReal μ v (y - c) := by
  simp only [gaussianPDFReal_def]
  congr 2
  ring

lemma continuous_complexGaussianPDF (μ : ℂ) (v : ℝ) :
    Continuous (complexGaussianPDF μ v) := by
  have hfun :
      complexGaussianPDF μ v =
        fun z ↦ (Real.pi * v)⁻¹ * Real.exp (-Complex.normSq (z - μ) / v) :=
    funext (complexGaussianPDF_def μ v)
  rw [hfun]
  fun_prop

lemma continuous_gaussianPDFReal_comp' {X : Type*} [TopologicalSpace X] {v : ℝ}
    (hv : 0 < v) {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ gaussianPDFReal (f x) v.toNNReal (g x)) := by
  have hfun :
      (fun x ↦ gaussianPDFReal (f x) v.toNNReal (g x)) =
        fun x ↦ (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(g x - f x) ^ 2 / (2 * v)) := by
    ext x
    exact gaussianPDFReal_apply_pos (f x) hv (g x)
  rw [hfun]
  fun_prop

lemma condCDPDF_mul_condEDPDF_le (ρ P : ℝ) (h : ℂ)
    {σ_cov_sq σ_rec_sq : ℝ} (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (x w y₁ : ℂ) (y₂ : ℝ) :
    condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ ≤
      (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹ := by
  have h1 : condCDPDF ρ P h σ_cov_sq x w y₁ ≤ (Real.pi * σ_cov_sq)⁻¹ := by
    rw [condCDPDF_def, complexGaussianPDF_def]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (mul_pos Real.pi_pos hcov).le)
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) hcov.le))
  have h2 : condEDPDF ρ P h σ_rec_sq x w y₂ ≤ (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹ := by
    rw [condEDPDF_def, gaussianPDFReal_apply_pos _ hrec y₂]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  exact mul_le_mul h1 h2 (gaussianPDFReal_nonneg _ _ _) (by positivity)

private lemma integrable_gaussianPDFReal_mul_log_zero {v : ℝ} (hv : 0 < v) :
    Integrable (fun y : ℝ ↦
      gaussianPDFReal 0 v.toNNReal y * Real.log (gaussianPDFReal 0 v.toNNReal y)) := by
  have hv_ne : v.toNNReal ≠ 0 := toNNReal_pos_ne_zero hv
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDFReal 0 v.toNNReal y) volume := by
    have h2 : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal 0 v.toNNReal) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 2).integrable_sq
    simpa [smul_eq_mul, mul_comm] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := v.toNNReal) hv_ne (g := fun y : ℝ ↦ y ^ 2)).mp h2
  have hrew :
      (fun y : ℝ ↦
        gaussianPDFReal 0 v.toNNReal y * Real.log (gaussianPDFReal 0 v.toNNReal y)) =
      fun y : ℝ ↦
        (-(2⁻¹ * Real.log (2 * Real.pi * v))) * gaussianPDFReal 0 v.toNNReal y +
        (-(2 * v)⁻¹) * (y ^ 2 * gaussianPDFReal 0 v.toNNReal y) := by
    ext y
    rw [gaussianPDFReal_apply_pos 0 hv y, sub_zero,
      Real.log_mul (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity)))
        (Real.exp_pos _).ne',
      Real.log_inv, Real.log_sqrt (by positivity), Real.log_exp]
    ring
  rw [hrew]
  exact ((integrable_gaussianPDFReal 0 v.toNNReal).const_mul _).add (hsq.const_mul _)

lemma integrable_and_integral_complexGaussianPDF_mul_log {v : ℝ} (hv : 0 < v) :
    Integrable (fun z : ℂ ↦ complexGaussianPDF 0 v z * Real.log (complexGaussianPDF 0 v z)) ∧
      ∫ z : ℂ, complexGaussianPDF 0 v z * Real.log (complexGaussianPDF 0 v z) =
        -Real.log (Real.pi * Real.exp 1 * v) := by
  have hv2 : 0 < v / 2 := half_pos hv
  have hv_ne : (v / 2).toNNReal ≠ 0 := toNNReal_half_pos_ne_zero hv
  let g : ℝ → ℝ := gaussianPDFReal 0 (v / 2).toNNReal
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 0 (v / 2).toNNReal x hv_ne
  have hg_int : Integrable g := integrable_gaussianPDFReal 0 (v / 2).toNNReal
  have hg_log : Integrable (fun x ↦ g x * Real.log (g x)) :=
    integrable_gaussianPDFReal_mul_log_zero hv2
  have h1 : Integrable (fun p : ℝ × ℝ ↦ (g p.1 * Real.log (g p.1)) * g p.2) := by
    rw [Measure.volume_eq_prod]
    exact hg_log.mul_prod hg_int
  have h2 : Integrable (fun p : ℝ × ℝ ↦ g p.1 * (g p.2 * Real.log (g p.2))) := by
    rw [Measure.volume_eq_prod]
    exact hg_int.mul_prod hg_log
  have hdecomp :
      (fun p : ℝ × ℝ ↦ (g p.1 * g p.2) * Real.log (g p.1 * g p.2)) =
      fun p : ℝ × ℝ ↦
        (g p.1 * Real.log (g p.1)) * g p.2 + g p.1 * (g p.2 * Real.log (g p.2)) := by
    ext p
    rw [Real.log_mul (hg_pos p.1).ne' (hg_pos p.2).ne']
    ring
  have hint_prod :
      Integrable (fun p : ℝ × ℝ ↦ (g p.1 * g p.2) * Real.log (g p.1 * g p.2)) := by
    rw [hdecomp]
    exact h1.add h2
  have hcomp_eq :
      (fun z : ℂ ↦ complexGaussianPDF 0 v z * Real.log (complexGaussianPDF 0 v z)) =
      fun z : ℂ ↦
        (fun p : ℝ × ℝ ↦ (g p.1 * g p.2) * Real.log (g p.1 * g p.2))
          (Complex.measurableEquivRealProd z) := by
    ext z
    simp only [Complex.measurableEquivRealProd_apply]
    have hfac : complexGaussianPDF 0 v z = g z.re * g z.im := by
      simpa [g] using complexGaussianPDF_eq_mul_gaussianPDFReal 0 hv z
    rw [hfac]
  refine ⟨?_, ?_⟩
  · rw [hcomp_eq]
    exact Complex.volume_preserving_equiv_real_prod.integrable_comp_of_integrable hint_prod
  · rw [hcomp_eq, Complex.volume_preserving_equiv_real_prod.integral_comp'
      (fun p : ℝ × ℝ ↦ (g p.1 * g p.2) * Real.log (g p.1 * g p.2)),
      hdecomp, integral_add h1 h2, Measure.volume_eq_prod,
      integral_prod_mul (f := fun x ↦ g x * Real.log (g x)) (g := g),
      integral_prod_mul (f := g) (g := fun x ↦ g x * Real.log (g x)),
      integral_gaussianPDFReal_eq_one 0 hv_ne,
      integral_gaussianPDFReal_mul_log hv2]
    rw [show 2 * Real.pi * Real.exp 1 * (v / 2) = Real.pi * Real.exp 1 * v by ring]
    ring

private lemma gaussianPDFReal_mul_linear_eq {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (a x y : ℝ) :
    let V := a ^ 2 * v₁ + v₂
    let v_cond := v₁ * v₂ / V
    let μ_cond := a * v₁ * y / V
    gaussianPDFReal 0 v₁.toNNReal x * gaussianPDFReal (a * x) v₂.toNNReal y =
      gaussianPDFReal 0 V.toNNReal y * gaussianPDFReal μ_cond v_cond.toNNReal x := by
  intro V v_cond μ_cond
  have hV : 0 < V := by positivity
  have hv_cond : 0 < v_cond := by positivity
  rw [gaussianPDFReal_apply_pos 0 hv₁ x, gaussianPDFReal_apply_pos (a * x) hv₂ y,
    gaussianPDFReal_apply_pos 0 hV y, gaussianPDFReal_apply_pos μ_cond hv_cond x,
    sub_zero, sub_zero]
  have hpre :
      (Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹ =
        (Real.sqrt (2 * Real.pi * V))⁻¹ * (Real.sqrt (2 * Real.pi * v_cond))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2
    dsimp only [v_cond]
    field_simp
  have hexp :
      -x ^ 2 / (2 * v₁) + -(y - a * x) ^ 2 / (2 * v₂) =
        -y ^ 2 / (2 * V) + -(x - μ_cond) ^ 2 / (2 * v_cond) := by
    have hV' : a ^ 2 * v₁ + v₂ ≠ 0 := hV.ne'
    dsimp only [v_cond, μ_cond, V]
    field_simp
    ring
  calc
    (Real.sqrt (2 * Real.pi * v₁))⁻¹ * Real.exp (-x ^ 2 / (2 * v₁)) *
        ((Real.sqrt (2 * Real.pi * v₂))⁻¹ * Real.exp (-(y - a * x) ^ 2 / (2 * v₂)))
      = ((Real.sqrt (2 * Real.pi * v₁))⁻¹ * (Real.sqrt (2 * Real.pi * v₂))⁻¹) *
          Real.exp (-x ^ 2 / (2 * v₁) + -(y - a * x) ^ 2 / (2 * v₂)) := by
        rw [Real.exp_add]
        ring
    _ = ((Real.sqrt (2 * Real.pi * V))⁻¹ * (Real.sqrt (2 * Real.pi * v_cond))⁻¹) *
          Real.exp (-y ^ 2 / (2 * V) + -(x - μ_cond) ^ 2 / (2 * v_cond)) := by
        rw [hpre, hexp]
    _ = _ := by
        rw [Real.exp_add]
        ring

private lemma integral_gaussianPDFReal_mul_linear' (a y : ℝ) {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    ∫ x : ℝ, gaussianPDFReal 0 v₁.toNNReal x * gaussianPDFReal (a * x) v₂.toNNReal y =
      gaussianPDFReal 0 (a ^ 2 * v₁ + v₂).toNNReal y := by
  set V := a ^ 2 * v₁ + v₂
  have hV : 0 < V := by positivity
  set v_cond := v₁ * v₂ / V
  have hv_cond : 0 < v_cond := by positivity
  have hv_cond_ne : v_cond.toNNReal ≠ 0 := toNNReal_pos_ne_zero hv_cond
  set μ_cond := a * v₁ * y / V
  simp_rw [gaussianPDFReal_mul_linear_eq hv₁ hv₂ a _ y]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one μ_cond hv_cond_ne, mul_one]

lemma integral_complexGaussianPDF_convolution {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (a : ℝ) (v : ℂ) :
    ∫ x : ℂ, complexGaussianPDF 0 v₁ x * complexGaussianPDF 0 v₂ (v - (a : ℂ) * x) =
      complexGaussianPDF 0 (a ^ 2 * v₁ + v₂) v := by
  have hV : 0 < a ^ 2 * v₁ + v₂ := by positivity
  have hrew :
      (fun x : ℂ ↦ complexGaussianPDF 0 v₁ x * complexGaussianPDF 0 v₂ (v - (a : ℂ) * x)) =
      fun x : ℂ ↦
        (fun p : ℝ × ℝ ↦
          (gaussianPDFReal 0 (v₁ / 2).toNNReal p.1 *
            gaussianPDFReal (a * p.1) (v₂ / 2).toNNReal v.re) *
          (gaussianPDFReal 0 (v₁ / 2).toNNReal p.2 *
            gaussianPDFReal (a * p.2) (v₂ / 2).toNNReal v.im))
          (Complex.measurableEquivRealProd x) := by
    ext x
    simp only [Complex.measurableEquivRealProd_apply]
    have hx := complexGaussianPDF_eq_mul_gaussianPDFReal 0 hv₁ x
    have hvx := complexGaussianPDF_eq_mul_gaussianPDFReal 0 hv₂ (v - (a : ℂ) * x)
    simp only [Complex.zero_re, Complex.zero_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, add_zero] at hx hvx
    have hs1 : gaussianPDFReal 0 (v₂ / 2).toNNReal (v.re - a * x.re) =
        gaussianPDFReal (a * x.re) (v₂ / 2).toNNReal v.re := by
      simp only [gaussianPDFReal_def, sub_zero]
    have hs2 : gaussianPDFReal 0 (v₂ / 2).toNNReal (v.im - a * x.im) =
        gaussianPDFReal (a * x.im) (v₂ / 2).toNNReal v.im := by
      simp only [gaussianPDFReal_def, sub_zero]
    rw [hx, hvx, hs1, hs2]
    ring
  rw [hrew, Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ ↦
      (gaussianPDFReal 0 (v₁ / 2).toNNReal p.1 *
        gaussianPDFReal (a * p.1) (v₂ / 2).toNNReal v.re) *
      (gaussianPDFReal 0 (v₁ / 2).toNNReal p.2 *
        gaussianPDFReal (a * p.2) (v₂ / 2).toNNReal v.im)),
    Measure.volume_eq_prod,
    integral_prod_mul
      (f := fun t ↦ gaussianPDFReal 0 (v₁ / 2).toNNReal t *
        gaussianPDFReal (a * t) (v₂ / 2).toNNReal v.re)
      (g := fun t ↦ gaussianPDFReal 0 (v₁ / 2).toNNReal t *
        gaussianPDFReal (a * t) (v₂ / 2).toNNReal v.im),
    integral_gaussianPDFReal_mul_linear' a v.re (half_pos hv₁) (half_pos hv₂),
    integral_gaussianPDFReal_mul_linear' a v.im (half_pos hv₁) (half_pos hv₂),
    show a ^ 2 * (v₁ / 2) + v₂ / 2 = (a ^ 2 * v₁ + v₂) / 2 by ring]
  simpa using (complexGaussianPDF_eq_mul_gaussianPDFReal 0 hV v).symm

lemma complexGaussianPDF_mul_linear_eq {v₁ v₂ : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (a : ℝ) (v y₁ : ℂ) :
    let V := a ^ 2 * v₁ + v₂
    let vPost := v₁ * v₂ / V
    let μ := ((a * v₁ / V : ℝ) : ℂ) * y₁
    complexGaussianPDF 0 v₁ v * complexGaussianPDF ((a : ℂ) * v) v₂ y₁ =
      complexGaussianPDF 0 V y₁ * complexGaussianPDF μ vPost v := by
  intro V vPost μ
  have hV : 0 < V := by positivity
  have hvPost : 0 < vPost := by positivity
  have hhalf_ne : a ^ 2 * (v₁ / 2) + v₂ / 2 ≠ 0 := by positivity
  have hv1 := complexGaussianPDF_eq_mul_gaussianPDFReal 0 hv₁ v
  have hv2 := complexGaussianPDF_eq_mul_gaussianPDFReal ((a : ℂ) * v) hv₂ y₁
  have hy1 := complexGaussianPDF_eq_mul_gaussianPDFReal 0 hV y₁
  have hvp := complexGaussianPDF_eq_mul_gaussianPDFReal μ hvPost v
  simp only [Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im, add_zero] at hv1 hv2 hy1 hvp
  have hre := gaussianPDFReal_mul_linear_eq (half_pos hv₁) (half_pos hv₂) a v.re y₁.re
  have him := gaussianPDFReal_mul_linear_eq (half_pos hv₁) (half_pos hv₂) a v.im y₁.im
  dsimp only at hre him
  have hV2 : a ^ 2 * (v₁ / 2) + v₂ / 2 = V / 2 := by dsimp only [V]; ring
  have hvp2 : (v₁ / 2) * (v₂ / 2) / (a ^ 2 * (v₁ / 2) + v₂ / 2) = vPost / 2 := by
    dsimp only [V, vPost]
    field_simp [hhalf_ne, hV.ne']
  have hμre : a * (v₁ / 2) * y₁.re / (a ^ 2 * (v₁ / 2) + v₂ / 2) = μ.re := by
    dsimp only [V, μ]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [hhalf_ne, hV.ne']
  have hμim : a * (v₁ / 2) * y₁.im / (a ^ 2 * (v₁ / 2) + v₂ / 2) = μ.im := by
    dsimp only [V, μ]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    field_simp [hhalf_ne, hV.ne']
  rw [hvp2, hμre, hV2] at hre
  rw [hvp2, hμim, hV2] at him
  rw [hv1, hv2, hy1, hvp]
  calc
    (gaussianPDFReal 0 (v₁ / 2).toNNReal v.re * gaussianPDFReal 0 (v₁ / 2).toNNReal v.im) *
        (gaussianPDFReal (a * v.re) (v₂ / 2).toNNReal y₁.re *
          gaussianPDFReal (a * v.im) (v₂ / 2).toNNReal y₁.im)
      = (gaussianPDFReal 0 (v₁ / 2).toNNReal v.re *
          gaussianPDFReal (a * v.re) (v₂ / 2).toNNReal y₁.re) *
        (gaussianPDFReal 0 (v₁ / 2).toNNReal v.im *
          gaussianPDFReal (a * v.im) (v₂ / 2).toNNReal y₁.im) := by ring
    _ = (gaussianPDFReal 0 (V / 2).toNNReal y₁.re *
          gaussianPDFReal μ.re (vPost / 2).toNNReal v.re) *
        (gaussianPDFReal 0 (V / 2).toNNReal y₁.im *
          gaussianPDFReal μ.im (vPost / 2).toNNReal v.im) := by rw [hre, him]
    _ = _ := by ring

lemma integrable_poly_mul_exp_3d' {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : ℝ × ℝ × ℝ ↦
      (1 + u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2) *
        Real.exp (-c * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2))) := by
  have he : Integrable (fun x : ℝ ↦ Real.exp (-c * x ^ 2)) := integrable_exp_neg_mul_sq hc
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x ^ 2)) := by
    refine (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.rpow_two]
  have hprod : ∀ (f g h : ℝ → ℝ), Integrable f → Integrable g → Integrable h →
      Integrable (fun u : ℝ × ℝ × ℝ ↦ f u.1 * (g u.2.1 * h u.2.2)) := fun f g h hf hg hh ↦ by
    have h23 : Integrable (fun v : ℝ × ℝ ↦ g v.1 * h v.2) := by
      rw [Measure.volume_eq_prod]
      exact hg.mul_prod hh
    rw [Measure.volume_eq_prod]
    exact hf.mul_prod h23
  refine (((hprod _ _ _ he he he).add (hprod _ _ _ hsq he he)).add
    (hprod _ _ _ he hsq he)).add (hprod _ _ _ he he hsq) |>.congr (ae_of_all _ fun u ↦ ?_)
  dsimp only [Pi.add_apply]
  have hexp : Real.exp (-c * (u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2)) =
      Real.exp (-c * u.1 ^ 2) * (Real.exp (-c * u.2.1 ^ 2) * Real.exp (-c * u.2.2 ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

lemma integrable_one_add_sq_mul_exp_neg_mul_sq' {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) * Real.exp (-c * y ^ 2)) volume := by
  have h2 : Integrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-c * y ^ 2)) volume := by
    refine (integrable_rpow_mul_exp_neg_mul_sq hc (s := 2) (by norm_num)).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [Real.rpow_two]
  exact ((integrable_exp_neg_mul_sq hc).add h2).congr
    (Eventually.of_forall fun y ↦ by dsimp only [Pi.add_apply]; ring)

/-! ### 2. Part (A): Exact 3D Conditional Entropy Reduction -/

lemma continuous_and_integrable_condJointGivenX_integrand
    (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (x y₁ : ℂ) (y₂ : ℝ) :
    Continuous (fun w : ℂ ↦
      condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ *
        complexGaussianPDF 0 σ_A_sq w) ∧
    Integrable (fun w : ℂ ↦
      condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ *
        complexGaussianPDF 0 σ_A_sq w) volume := by
  have hcont_cd : Continuous (fun w : ℂ ↦ condCDPDF ρ P h σ_cov_sq x w y₁) := by
    simp only [condCDPDF_def, complexGaussianPDF_def]
    fun_prop
  have hcont_ed : Continuous (fun w : ℂ ↦ condEDPDF ρ P h σ_rec_sq x w y₂) := by
    simp only [condEDPDF_def]
    exact continuous_gaussianPDFReal_comp' hrec
      (continuous_const.mul ((continuous_const.add continuous_id).norm)) continuous_const
  have hcont : Continuous (fun w : ℂ ↦
      condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ *
        complexGaussianPDF 0 σ_A_sq w) :=
    (hcont_cd.mul hcont_ed).mul (continuous_complexGaussianPDF 0 σ_A_sq)
  set C := (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹
  refine ⟨hcont, ((integrable_complexGaussianPDF 0 hA).const_mul C).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)⟩
  have hA_nn : 0 ≤ complexGaussianPDF 0 σ_A_sq w := complexGaussianPDF_nonneg 0 hA.le w
  have hcd_nn : 0 ≤ condCDPDF ρ P h σ_cov_sq x w y₁ := by
    rw [condCDPDF_def]
    exact complexGaussianPDF_nonneg _ hcov.le y₁
  have hed_nn : 0 ≤ condEDPDF ρ P h σ_rec_sq x w y₂ := by
    rw [condEDPDF_def]
    exact gaussianPDFReal_nonneg _ _ y₂
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hcd_nn hed_nn) hA_nn)]
  exact mul_le_mul_of_nonneg_right
    (condCDPDF_mul_condEDPDF_le ρ P h hcov hrec x w y₁ y₂) hA_nn

/-- For positive noise variances, `condJointPDFGivenX` is strictly positive everywhere. -/
theorem condJointPDFGivenX_pos (ρ P : ℝ) (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (x y₁ : ℂ) (y₂ : ℝ) :
    0 < condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ := by
  rw [condJointPDFGivenX_def, integral_pos_iff_support_of_nonneg]
  · have hsupp : Function.support (fun w : ℂ ↦
        condCDPDF ρ P h σ_cov_sq x w y₁ * condEDPDF ρ P h σ_rec_sq x w y₂ *
          complexGaussianPDF 0 σ_A_sq w) = Set.univ := by
      ext w
      simp only [Function.mem_support, Set.mem_univ, iff_true, condCDPDF_def, condEDPDF_def]
      exact (mul_pos (mul_pos (complexGaussianPDF_pos _ hcov y₁)
        (gaussianPDFReal_pos _ _ y₂ (toNNReal_pos_ne_zero hrec)))
        (complexGaussianPDF_pos 0 hA w)).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  · intro w
    have hcd_nn : 0 ≤ condCDPDF ρ P h σ_cov_sq x w y₁ := by
      rw [condCDPDF_def]
      exact complexGaussianPDF_nonneg _ hcov.le y₁
    have hed_nn : 0 ≤ condEDPDF ρ P h σ_rec_sq x w y₂ := by
      rw [condEDPDF_def]
      exact gaussianPDFReal_nonneg _ _ y₂
    exact mul_nonneg (mul_nonneg hcd_nn hed_nn) (complexGaussianPDF_nonneg 0 hA.le w)
  · exact (continuous_and_integrable_condJointGivenX_integrand ρ P h hA hcov hrec x y₁ y₂).2

/-- **Exact 3D conditional density reduction**: rotating by the unit phase of `x` and shifting
`y₁` and `y₂` reduces `condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂` to
`jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)`. -/
theorem condJointPDFGivenX_eq_jointCondDensity3D
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq)
    (x y₁ : ℂ) (y₂ : ℝ) :
    let r := Real.sqrt P * ‖h‖ * ‖x‖
    let z₁ := phaseFactor (-Complex.arg x) * y₁
    condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ =
      jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r
        (z₁.re - Real.sqrt ρ * r, z₁.im, y₂ - Real.sqrt (1 - ρ) * r) := by
  intro r z₁
  let φ := Complex.arg x
  let uₓ := phaseFactor φ
  have huₓ : ‖uₓ‖ = 1 := norm_phaseFactor φ
  have hx_eq : (‖x‖ : ℂ) * uₓ = x := norm_mul_phaseFactor_arg x
  have hsig : (Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + uₓ * (0 : ℂ) = uₓ * (r : ℂ) := by
    rw [mul_zero, add_zero, ← hx_eq]
    dsimp only [r]
    push_cast
    ring
  rw [condJointPDFGivenX_def, ← integral_unitMul uₓ huₓ]
  have hpt :
      (fun w : ℂ ↦
        condCDPDF ρ P h σ_cov_sq x (uₓ * w) y₁ *
          condEDPDF ρ P h σ_rec_sq x (uₓ * w) y₂ *
          complexGaussianPDF 0 σ_A_sq (uₓ * w)) =
      fun w : ℂ ↦
        (fun w' : ℝ × ℝ ↦
          gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w'.1 *
            gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w'.2 *
            (gaussianPDFReal (Real.sqrt ρ * w'.1) (σ_cov_sq / 2).toNNReal
                (z₁.re - Real.sqrt ρ * r) *
              gaussianPDFReal (Real.sqrt ρ * w'.2) (σ_cov_sq / 2).toNNReal z₁.im *
              gaussianPDFReal
                (Real.sqrt (1 - ρ) * (Real.sqrt ((r + w'.1) ^ 2 + w'.2 ^ 2) - r))
                σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r)))
          (Complex.measurableEquivRealProd w) := by
    ext w
    simp only [Complex.measurableEquivRealProd_apply]
    have hsum : (Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + uₓ * w = uₓ * ((r : ℂ) + w) := by
      calc
        (Real.sqrt P : ℂ) * (‖h‖ : ℂ) * x + uₓ * w
          = uₓ * (r : ℂ) + uₓ * w := by simpa using congrArg (· + uₓ * w) hsig
        _ = uₓ * ((r : ℂ) + w) := by ring
    have hcd :
        condCDPDF ρ P h σ_cov_sq x (uₓ * w) y₁ =
          gaussianPDFReal (Real.sqrt ρ * w.re) (σ_cov_sq / 2).toNNReal
              (z₁.re - Real.sqrt ρ * r) *
            gaussianPDFReal (Real.sqrt ρ * w.im) (σ_cov_sq / 2).toNNReal z₁.im := by
      rw [condCDPDF_def, hsum]
      have harg :
          (Real.sqrt ρ : ℂ) * (uₓ * ((r : ℂ) + w)) =
            uₓ * ((Real.sqrt ρ : ℂ) * ((r : ℂ) + w)) := by ring
      have hns :
          Complex.normSq (y₁ - uₓ * ((Real.sqrt ρ : ℂ) * ((r : ℂ) + w))) =
            Complex.normSq ((z₁ - ((Real.sqrt ρ * r : ℝ) : ℂ)) - (Real.sqrt ρ : ℂ) * w) := by
        dsimp only [uₓ, z₁]
        rw [normSq_sub_phaseFactor_mul φ y₁ ((Real.sqrt ρ : ℂ) * ((r : ℂ) + w))]
        congr 1
        push_cast
        ring
      have hpdf :
          complexGaussianPDF (uₓ * ((Real.sqrt ρ : ℂ) * ((r : ℂ) + w))) σ_cov_sq y₁ =
            complexGaussianPDF ((Real.sqrt ρ : ℂ) * w) σ_cov_sq
              (z₁ - ((Real.sqrt ρ * r : ℝ) : ℂ)) := by
        simp only [complexGaussianPDF_def, hns]
      rw [harg, hpdf, complexGaussianPDF_eq_mul_gaussianPDFReal _ hcov]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero,
        Complex.mul_re, zero_mul, Complex.mul_im, add_zero]
    have hed :
        condEDPDF ρ P h σ_rec_sq x (uₓ * w) y₂ =
          gaussianPDFReal
            (Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.re) ^ 2 + w.im ^ 2) - r))
            σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r) := by
      rw [condEDPDF_def, hsum, norm_mul, huₓ, one_mul]
      have hnorm : ‖(r : ℂ) + w‖ = Real.sqrt ((r + w.re) ^ 2 + w.im ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
          sq]
      have hmean :
          Real.sqrt (1 - ρ) * Real.sqrt ((r + w.re) ^ 2 + w.im ^ 2) =
            Real.sqrt (1 - ρ) * (Real.sqrt ((r + w.re) ^ 2 + w.im ^ 2) - r) +
              Real.sqrt (1 - ρ) * r := by ring
      rw [hnorm, hmean, gaussianPDFReal_add_mean]
    have hA_eq :
        complexGaussianPDF 0 σ_A_sq (uₓ * w) =
          gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w.re *
            gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w.im := by
      rw [complexGaussianPDF_zero_phaseRotate]
      simpa using complexGaussianPDF_eq_mul_gaussianPDFReal 0 hA w
    rw [hcd, hed, hA_eq]
    ring
  rw [hpt, Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun w' : ℝ × ℝ ↦
      gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w'.1 *
        gaussianPDFReal 0 (σ_A_sq / 2).toNNReal w'.2 *
        (gaussianPDFReal (Real.sqrt ρ * w'.1) (σ_cov_sq / 2).toNNReal
            (z₁.re - Real.sqrt ρ * r) *
          gaussianPDFReal (Real.sqrt ρ * w'.2) (σ_cov_sq / 2).toNNReal z₁.im *
          gaussianPDFReal
            (Real.sqrt (1 - ρ) * (Real.sqrt ((r + w'.1) ^ 2 + w'.2 ^ 2) - r))
            σ_rec_sq.toNNReal (y₂ - Real.sqrt (1 - ρ) * r))),
    jointCondDensity3D_def]

/-- Measurable equivalence transforming `(ℂ × ℝ)` via phase de-rotation and signal-mean shift
into shifted 3D coordinates `(ℝ × ℝ × ℝ)`. -/
noncomputable def condTransform3D (ρ r : ℝ) (x : ℂ) : ℂ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
  (((unitMulMeasurableEquiv (phaseFactor (-Complex.arg x)) (norm_phaseFactor _)).trans
    Complex.measurableEquivRealProd).trans
    ((MeasurableEquiv.subRight (Real.sqrt ρ * r)).prodCongr (MeasurableEquiv.refl ℝ))).prodCongr
    (MeasurableEquiv.subRight (Real.sqrt (1 - ρ) * r))
  |>.trans MeasurableEquiv.prodAssoc

lemma measurePreserving_condTransform3D (ρ r : ℝ) (x : ℂ) :
    MeasurePreserving (condTransform3D ρ r x) volume volume := by
  have h1 : MeasurePreserving
      ((unitMulMeasurableEquiv (phaseFactor (-Complex.arg x)) (norm_phaseFactor _)).trans
        Complex.measurableEquivRealProd) volume volume :=
    Complex.volume_preserving_equiv_real_prod.comp
      (measurePreserving_unitMul (phaseFactor (-Complex.arg x)) (norm_phaseFactor _))
  have h2 : MeasurePreserving
      ((MeasurableEquiv.subRight (Real.sqrt ρ * r)).prodCongr (MeasurableEquiv.refl ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume (Real.sqrt ρ * r)).prod (MeasurePreserving.id volume)
  have h3 : MeasurePreserving (MeasurableEquiv.subRight (Real.sqrt (1 - ρ) * r))
      volume volume :=
    measurePreserving_sub_right volume (Real.sqrt (1 - ρ) * r)
  have h123 : MeasurePreserving
      ((((unitMulMeasurableEquiv (phaseFactor (-Complex.arg x)) (norm_phaseFactor _)).trans
        Complex.measurableEquivRealProd).trans
        ((MeasurableEquiv.subRight (Real.sqrt ρ * r)).prodCongr (MeasurableEquiv.refl ℝ))).prodCongr
        (MeasurableEquiv.subRight (Real.sqrt (1 - ρ) * r)))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (h2.comp h1).prod h3
  have hassoc : MeasurePreserving (⇑(MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ)) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact measurePreserving_prodAssoc volume volume volume
  exact hassoc.comp h123

lemma condTransform3D_apply (ρ r : ℝ) (x y₁ : ℂ) (y₂ : ℝ) :
    condTransform3D ρ r x (y₁, y₂) =
      ((phaseFactor (-Complex.arg x) * y₁).re - Real.sqrt ρ * r,
        (phaseFactor (-Complex.arg x) * y₁).im,
        y₂ - Real.sqrt (1 - ρ) * r) := by rfl

lemma integrable_and_integral_condJointPDFGivenX_mul_log
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) (x : ℂ) :
    Integrable (fun p : ℂ × ℝ ↦
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2 *
        Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2)) volume ∧
    ∫ p : ℂ × ℝ,
      condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2 *
        Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2) =
      -jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖) := by
  set r := Real.sqrt P * ‖h‖ * ‖x‖
  have hr0 : 0 ≤ r := by positivity
  have hint3D := integrable_jointCondDensity3D_mul_log hρ.1 hρ.2 hA hcov hrec hr0
  have hcomp :
      (fun p : ℂ × ℝ ↦
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2 *
          Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2)) =
      fun p : ℂ × ℝ ↦
        (fun u : ℝ × ℝ × ℝ ↦
          jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
            Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u))
          (condTransform3D ρ r x p) := by
    ext ⟨y₁, y₂⟩
    simp only [condTransform3D_apply]
    rw [condJointPDFGivenX_eq_jointCondDensity3D h hA hcov x y₁ y₂]
  have hmp := measurePreserving_condTransform3D ρ r x
  refine ⟨?_, ?_⟩
  · have hcomp' :
        (fun p : ℂ × ℝ ↦
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2 *
            Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2)) =
        (fun u : ℝ × ℝ × ℝ ↦
          jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
            Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u)) ∘
        condTransform3D ρ r x := hcomp
    rw [hcomp']
    exact hmp.integrable_comp_of_integrable hint3D
  · rw [hcomp, hmp.integral_comp'
      (fun u : ℝ × ℝ × ℝ ↦
        jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u *
          Real.log (jointCondDensity3D ρ σ_A_sq σ_cov_sq σ_rec_sq r u)),
      jointCondEntropy3D_def, neg_neg]

/-- **Exact 3D conditional differential entropy reduction**:
$\mathcal{H}(\tilde{Y}_1, Y_2 \mid \tilde{X}) =
\frac{1}{\ln 2}\int_{\mathbb{C}} f_{\mathcal{CN}(0, 1)}(x)\,
\mathrm{jointCondEntropy3D}(\rho, \sigma_{\mathrm{A}}^2, \sigma_{\mathrm{cov}}^2,
\sigma_{\mathrm{rec}}^2, \sqrt{P}\|\tilde{h}\|\|x\|)\,\mathrm{d}x$. -/
theorem condOutputDiffEntropyBits_eq_integral_jointCondEntropy3D
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1)
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq) :
    condOutputDiffEntropyBits standardComplexGaussianInputPDF ρ P h σ_A_sq σ_cov_sq σ_rec_sq =
      (∫ x : ℂ, complexGaussianPDF 0 1 x *
        jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) /
        Real.log 2 := by
  rw [condOutputDiffEntropyBits_def]
  have hinner : ∀ x : ℂ,
      (∫ y₁ : ℂ, ∫ y₂ : ℝ,
        standardComplexGaussianInputPDF x *
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
          Real.logb 2 (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂)) =
      -(complexGaussianPDF 0 1 x *
        jointCondEntropy3D ρ σ_A_sq σ_cov_sq σ_rec_sq (Real.sqrt P * ‖h‖ * ‖x‖)) /
        Real.log 2 := by
    intro x
    obtain ⟨hint, hval⟩ :=
      integrable_and_integral_condJointPDFGivenX_mul_log h hρ hA hcov hrec x
    have hrew : ∀ (y₁ : ℂ) (y₂ : ℝ),
        standardComplexGaussianInputPDF x *
          condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
          Real.logb 2 (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂) =
        (standardComplexGaussianInputPDF x / Real.log 2) *
          (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂ *
            Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x y₁ y₂)) := by
      intro y₁ y₂
      simp only [Real.logb]
      ring
    simp_rw [hrew]
    simp only [integral_const_mul]
    have hint' : Integrable (fun p : ℂ × ℝ ↦
        condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2 *
          Real.log (condJointPDFGivenX ρ P h σ_A_sq σ_cov_sq σ_rec_sq x p.1 p.2))
        (volume.prod volume) := by
      rwa [← Measure.volume_eq_prod]
    rw [← integral_prod _ hint', ← Measure.volume_eq_prod, hval,
      standardComplexGaussianInputPDF_def]
    ring
  simp_rw [hinner]
  simp only [integral_div, integral_neg, neg_div, neg_neg]

/-- **Exact decomposition of `jointCondEntropy3D` at $\rho = 0$**:
for $\rho = 0$, the CD branch carries independent complex Gaussian noise of variance $v_c$, so
`jointCondEntropy3D 0 v_A v_c v_r r = Real.log (Real.pi * Real.exp 1 * v_c) +
envCondEntropy1D 0 v_A v_r r`. -/
theorem jointCondEntropy3D_zero {v_A v_c v_r r : ℝ}
    (hA : 0 < v_A) (hc : 0 < v_c) (hr : 0 < v_r) (hr0 : 0 ≤ r) :
    jointCondEntropy3D 0 v_A v_c v_r r =
      Real.log (Real.pi * Real.exp 1 * v_c) + envCondEntropy1D 0 v_A v_r r := by
  have hc2 : 0 < v_c / 2 := half_pos hc
  have hc_ne : (v_c / 2).toNNReal ≠ 0 := toNNReal_half_pos_ne_zero hc
  let g : ℝ → ℝ := gaussianPDFReal 0 (v_c / 2).toNNReal
  let p : ℝ → ℝ := envCondDensity1D 0 v_A v_r r
  have hg_pos : ∀ x, 0 < g x := fun x ↦ gaussianPDFReal_pos 0 (v_c / 2).toNNReal x hc_ne
  have hp_pos : ∀ y, 0 < p y := fun y ↦ envCondDensity1D_pos hA hr r y
  have hfac : ∀ u : ℝ × ℝ × ℝ,
      jointCondDensity3D 0 v_A v_c v_r r u = g u.1 * g u.2.1 * p u.2.2 := by
    intro u
    dsimp only [g, p]
    rw [jointCondDensity3D_def, envCondDensity1D_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
    dsimp only
    simp only [Real.sqrt_zero, zero_mul, sub_zero, Real.sqrt_one, one_mul, envShift_def]
    ring
  have hg_int : Integrable g := integrable_gaussianPDFReal 0 (v_c / 2).toNNReal
  have hg_log : Integrable (fun x ↦ g x * Real.log (g x)) :=
    integrable_gaussianPDFReal_mul_log_zero hc2
  have hp_int : Integrable p := integrable_envCondDensity1D hr r
  have hp_log : Integrable (fun y ↦ p y * Real.log (p y)) :=
    integrable_envCondDensity1D_mul_log ⟨le_rfl, zero_le_one⟩ hA hr hr0
  have hprod : ∀ (a b c : ℝ → ℝ), Integrable a → Integrable b → Integrable c →
      Integrable (fun u : ℝ × ℝ × ℝ ↦ a u.1 * (b u.2.1 * c u.2.2)) := fun a b c ha hb hc' ↦ by
    have h23 : Integrable (fun v : ℝ × ℝ ↦ b v.1 * c v.2) := by
      rw [Measure.volume_eq_prod]
      exact hb.mul_prod hc'
    rw [Measure.volume_eq_prod]
    exact ha.mul_prod h23
  have hI1 := hprod _ _ _ hg_log hg_int hp_int
  have hI2 := hprod _ _ _ hg_int hg_log hp_int
  have hI3 := hprod _ _ _ hg_int hg_int hp_log
  have hdecomp :
      (fun u : ℝ × ℝ × ℝ ↦
        jointCondDensity3D 0 v_A v_c v_r r u *
          Real.log (jointCondDensity3D 0 v_A v_c v_r r u)) =
      fun u : ℝ × ℝ × ℝ ↦
        (g u.1 * Real.log (g u.1)) * (g u.2.1 * p u.2.2) +
        g u.1 * ((g u.2.1 * Real.log (g u.2.1)) * p u.2.2) +
        g u.1 * (g u.2.1 * (p u.2.2 * Real.log (p u.2.2))) := by
    ext u
    rw [hfac u, Real.log_mul (mul_pos (hg_pos u.1) (hg_pos u.2.1)).ne' (hp_pos u.2.2).ne',
      Real.log_mul (hg_pos u.1).ne' (hg_pos u.2.1).ne']
    ring
  have heval : ∀ (a b c : ℝ → ℝ), Integrable a → Integrable b → Integrable c →
      ∫ u : ℝ × ℝ × ℝ, a u.1 * (b u.2.1 * c u.2.2) =
        (∫ x, a x) * ((∫ y, b y) * (∫ z, c z)) := fun a b c ha hb hc' ↦ by
    have h23 : Integrable (fun v : ℝ × ℝ ↦ b v.1 * c v.2) := by
      rw [Measure.volume_eq_prod]
      exact hb.mul_prod hc'
    rw [Measure.volume_eq_prod, integral_prod_mul (f := a) (g := fun v : ℝ × ℝ ↦ b v.1 * c v.2),
      Measure.volume_eq_prod, integral_prod_mul (f := b) (g := c)]
  rw [jointCondEntropy3D_def, hdecomp,
    integral_add
      (f := fun u : ℝ × ℝ × ℝ ↦
        (g u.1 * Real.log (g u.1)) * (g u.2.1 * p u.2.2) +
          g u.1 * ((g u.2.1 * Real.log (g u.2.1)) * p u.2.2))
      (g := fun u : ℝ × ℝ × ℝ ↦ g u.1 * (g u.2.1 * (p u.2.2 * Real.log (p u.2.2))))
      (hI1.add hI2) hI3,
    integral_add
      (f := fun u : ℝ × ℝ × ℝ ↦ (g u.1 * Real.log (g u.1)) * (g u.2.1 * p u.2.2))
      (g := fun u : ℝ × ℝ × ℝ ↦ g u.1 * ((g u.2.1 * Real.log (g u.2.1)) * p u.2.2))
      hI1 hI2,
    heval _ _ _ hg_log hg_int hp_int,
    heval _ _ _ hg_int hg_log hp_int,
    heval _ _ _ hg_int hg_int hp_log,
    integral_gaussianPDFReal_eq_one 0 hc_ne,
    integral_envCondDensity1D_eq_one hA hr r,
    integral_gaussianPDFReal_mul_log hc2,
    envCondEntropy1D_def]
  dsimp only [p]
  rw [show 2 * Real.pi * Real.exp 1 * (v_c / 2) = Real.pi * Real.exp 1 * v_c by ring]
  ring

/-! ### 3. Fubini Integrability Helper for `jointOutputPDF` -/

lemma integrable_jointOutputPDF_inner_pair
    {ρ P : ℝ} (h : ℂ) {σ_A_sq σ_cov_sq σ_rec_sq : ℝ}
    (hA : 0 < σ_A_sq) (hcov : 0 < σ_cov_sq) (hrec : 0 < σ_rec_sq)
    (y₁ : ℂ) (y₂ : ℝ) :
    let a₀ := Real.sqrt P * ‖h‖
    Integrable (fun q : ℂ × ℂ ↦
      complexGaussianPDF ((Real.sqrt ρ : ℂ) * q.2) σ_cov_sq y₁ *
        gaussianPDFReal (Real.sqrt (1 - ρ) * ‖q.2‖) σ_rec_sq.toNNReal y₂ *
        complexGaussianPDF 0 1 q.1 *
        complexGaussianPDF 0 σ_A_sq (q.2 - (a₀ : ℂ) * q.1)) volume := by
  intro a₀
  let F : ℂ × ℂ → ℝ := fun q ↦
    complexGaussianPDF ((Real.sqrt ρ : ℂ) * q.2) σ_cov_sq y₁ *
      gaussianPDFReal (Real.sqrt (1 - ρ) * ‖q.2‖) σ_rec_sq.toNNReal y₂ *
      complexGaussianPDF 0 1 q.1 *
      complexGaussianPDF 0 σ_A_sq (q.2 - (a₀ : ℂ) * q.1)
  have hcont : Continuous F := by
    simp only [F, complexGaussianPDF_def, gaussianPDFReal_def]
    fun_prop
  set C := (Real.pi * σ_cov_sq)⁻¹ * (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹
  have hC : 0 ≤ C := by positivity
  have hdom : Integrable (fun q : ℂ × ℂ ↦
      C * (complexGaussianPDF 0 1 q.1 * complexGaussianPDF 0 σ_A_sq (q.2 - (a₀ : ℂ) * q.1)))
      volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff]
    · refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
      · exact ((integrable_complexGaussianPDF 0 hA).comp_sub_right
          ((a₀ : ℂ) * x)).const_mul (C * complexGaussianPDF 0 1 x) |>.congr
          (ae_of_all _ fun v ↦ by dsimp only; ring)
      · have hnorm :
            (fun x : ℂ ↦ ∫ v : ℂ,
              ‖C * (complexGaussianPDF 0 1 x *
                complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x))‖) =
            fun x : ℂ ↦ C * complexGaussianPDF 0 1 x := by
          ext x
          have hnn : ∀ v : ℂ,
              0 ≤ C * (complexGaussianPDF 0 1 x *
                complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) := fun v ↦
            mul_nonneg hC (mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)
              (complexGaussianPDF_nonneg 0 hA.le _))
          simp_rw [Real.norm_of_nonneg (hnn _),
            show ∀ v : ℂ, C * (complexGaussianPDF 0 1 x *
              complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) =
              (C * complexGaussianPDF 0 1 x) * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)
              from fun v ↦ by ring,
            integral_const_mul, integral_sub_right_eq_self (complexGaussianPDF 0 σ_A_sq),
            integral_complexGaussianPDF_eq_one 0 hA, mul_one]
        rw [hnorm]
        exact (integrable_complexGaussianPDF 0 zero_lt_one).const_mul C
    · have hcont_dom : Continuous (fun q : ℂ × ℂ ↦
          C * (complexGaussianPDF 0 1 q.1 *
            complexGaussianPDF 0 σ_A_sq (q.2 - (a₀ : ℂ) * q.1))) := by
        simp only [complexGaussianPDF_def]
        fun_prop
      exact hcont_dom.aestronglyMeasurable
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ⟨x, v⟩ ↦ ?_)
  have h1 : complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ ≤ (Real.pi * σ_cov_sq)⁻¹ := by
    rw [complexGaussianPDF_def]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (mul_pos Real.pi_pos hcov).le)
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Complex.normSq_nonneg _)) hcov.le))
  have h2 : gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ ≤
      (Real.sqrt (2 * Real.pi * σ_rec_sq))⁻¹ := by
    rw [gaussianPDFReal_apply_pos _ hrec y₂]
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
  have hnn : 0 ≤ F (x, v) :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (complexGaussianPDF_nonneg _ hcov.le y₁) (gaussianPDFReal_nonneg _ _ y₂))
        (complexGaussianPDF_nonneg 0 zero_le_one x))
      (complexGaussianPDF_nonneg 0 hA.le _)
  rw [Real.norm_of_nonneg hnn]
  dsimp only [F]
  calc
    complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
        gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ *
        complexGaussianPDF 0 1 x *
        complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)
      ≤ C * (complexGaussianPDF 0 1 x * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) := by
        have h12 :
            complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
              gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂ ≤ C :=
          mul_le_mul h1 h2 (gaussianPDFReal_nonneg _ _ _) (by positivity)
        have hxA : 0 ≤ complexGaussianPDF 0 1 x * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x) :=
          mul_nonneg (complexGaussianPDF_nonneg 0 zero_le_one x)
            (complexGaussianPDF_nonneg 0 hA.le _)
        calc
          _ = (complexGaussianPDF ((Real.sqrt ρ : ℂ) * v) σ_cov_sq y₁ *
                gaussianPDFReal (Real.sqrt (1 - ρ) * ‖v‖) σ_rec_sq.toNNReal y₂) *
              (complexGaussianPDF 0 1 x * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) := by
            ring
          _ ≤ C * (complexGaussianPDF 0 1 x * complexGaussianPDF 0 σ_A_sq (v - (a₀ : ℂ) * x)) :=
            mul_le_mul_of_nonneg_right h12 hxA

end Papers.arxiv_2203_00909
