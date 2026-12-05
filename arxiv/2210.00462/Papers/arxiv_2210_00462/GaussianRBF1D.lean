module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.GaussianWitnesses

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2210_00462.PopulationCalculus
import Papers.arxiv_2210_00462.RKHSBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Closed-Form 1D Gaussian and Gaussian RBF Identities

Explicit 1D Gaussian calculus, quadratic potential $V(x) = x_0^2 / 2$, Gaussian RBF kernel
(`t = 1 / 2`) closed forms, Assumption 5 bounds, global $C_3$ score-divergence bounds, and
truncation-gap properties for *Improved Stein Variational Gradient Descent with Importance Weights*
(`arXiv:2210.00462v1`, Lukang Sun and Peter Richtárik), proved under standard Lean axioms.

## Main declarations

* `potentialQuad1D`, `lineToEuc1D`: 1D quadratic potential and coordinate embedding.
* `integral_euc1_eq`, `integrable_euc1_iff`: 1D Haar integral transfer on
  `EuclideanSpace ℝ (Fin 1)`.
* `isPotentialLSmooth_potentialQuad1D`, `hasTruncatedWeightGradBound_gaussian1D`,
  `isKernelBoundedDeriv_rbf_half`, `global_C3_bound_gaussian1D`: closed-form Assumption 1, 2, 5,
  and $C_3$ estimates on 1D Gaussians.
* `steinFisherInfo_gaussian1D`, `truncated_stein_integral_eq`, `truncation_gap_1d_properties`:
  exact Stein Fisher information, truncated integral formula, and truncation-gap witness lemma.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private noncomputable def e₀ : E1 := EuclideanSpace.basisFun (Fin 1) ℝ 0

/-- 1D quadratic potential $V(x) = x_0^2 / 2$ corresponding to `stdGaussian1D`. -/
noncomputable def potentialQuad1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 2 / 2

/-- Definitional unfolding of `potentialQuad1D`. -/
theorem potentialQuad1D_def :
    potentialQuad1D = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 2 / 2 := (rfl)

/-- Coordinate formula for `potentialQuad1D`. -/
@[simp] theorem potentialQuad1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    potentialQuad1D x = (x 0) ^ 2 / 2 := by rw [potentialQuad1D_def]

/-- Canonical embedding of `ℝ` into `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def lineToEuc1D (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

/-- Definitional unfolding of `lineToEuc1D`. -/
theorem lineToEuc1D_def :
    lineToEuc1D = fun t : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) :
      EuclideanSpace ℝ (Fin 1)) := (rfl)

/-- Coordinate evaluation of `lineToEuc1D`. -/
@[simp] theorem lineToEuc1D_apply (t : ℝ) (i : Fin 1) : lineToEuc1D t i = t := by
  rw [lineToEuc1D_def]

private lemma norm_e₀ : ‖e₀‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0

private lemma inner_e₀_self : ⟪e₀, e₀⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_e₀, one_pow]

private lemma euc1_eq_smul_e₀ (x : E1) : x = x 0 • e₀ := by
  ext i; fin_cases i; simp [e₀, EuclideanSpace.basisFun_apply]

private lemma continuous_lineToEuc1D : Continuous lineToEuc1D := by
  rw [lineToEuc1D_def]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private noncomputable def euc1MeasEquiv : E1 ≃ᵐ ℝ where
  toFun x := x 0
  invFun := lineToEuc1D
  left_inv x := by ext i; fin_cases i; simp
  right_inv _ := by simp
  measurable_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  measurable_invFun := continuous_lineToEuc1D.measurable

private lemma measurePreserving_euc1 : MeasurePreserving euc1MeasEquiv volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1)

/-- Volume integral transfer between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
theorem integral_euc1_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ x : EuclideanSpace ℝ (Fin 1), f x = ∫ t : ℝ, f (lineToEuc1D t) :=
  (measurePreserving_euc1.symm.integral_comp' f).symm

/-- Integrability transfer between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
theorem integrable_euc1_iff {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin 1) → F) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 1))) ↔
      Integrable (fun t : ℝ ↦ f (lineToEuc1D t)) volume := by
  change Integrable f volume ↔ Integrable (fun t ↦ f (euc1MeasEquiv.symm t)) volume
  simpa [Function.comp_def] using
    (measurePreserving_euc1.symm.integrable_comp_emb euc1MeasEquiv.symm.measurableEmbedding
      (g := f)).symm

/-- `stdGaussian1D` expressed in potential form `(1 / √(2π)) * exp (-potentialQuad1D x)`. -/
theorem stdGaussian1D_eq_potential (x : EuclideanSpace ℝ (Fin 1)) :
    stdGaussian1D x = (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-potentialQuad1D x) := by
  rw [stdGaussian1D_def, gaussian1D_eq]
  simp only [sub_zero, mul_one, potentialQuad1D_apply]
  congr 2; ring

private lemma hasGradientAt_comp_proj_zero {g : ℝ → ℝ} {g' : ℝ} {x : E1}
    (hg : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun y : E1 ↦ g (y 0)) (g' • e₀) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg.hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, e₀, EuclideanSpace.basisFun_apply,
    mul_comm]

/-- Gradient of `potentialQuad1D` equals the identity map on `EuclideanSpace ℝ (Fin 1)`. -/
theorem gradient_potentialQuad1D (x : EuclideanSpace ℝ (Fin 1)) :
    gradient potentialQuad1D x = x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (x 0) (x 0) :=
    ((hasDerivAt_pow 2 (x 0)).div_const 2).congr_deriv (by ring)
  have hg : HasGradientAt potentialQuad1D ((x 0) • e₀) x := hasGradientAt_comp_proj_zero hd
  simpa [← euc1_eq_smul_e₀ x] using hg.gradient

/-- `potentialQuad1D` is $1$-smooth (`IsPotentialLSmooth potentialQuad1D 1`). -/
theorem isPotentialLSmooth_potentialQuad1D : IsPotentialLSmooth potentialQuad1D 1 := by
  rw [isPotentialLSmooth_def]
  have hp0 : ContDiff ℝ 2 (fun y : E1 ↦ y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  refine ⟨zero_le_one, (hp0.pow 2).div_const 2, fun x ↦ ?_⟩
  have hhess : hessianMatrix potentialQuad1D x = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    rw [hessianMatrix_def, jacobianMatrix_apply,
      show gradient potentialQuad1D = (fun y ↦ y) from funext gradient_potentialQuad1D,
      fderiv_fun_id]
    simp [EuclideanSpace.basisFun_apply]
  rw [hhess]
  refine (l2OpNorm_le_frobeniusNorm _).trans_eq ?_
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  simp

/-- Closed-form likelihood ratio `gaussian1D m 1 x / stdGaussian1D x`. -/
theorem gaussian1D_div_stdGaussian1D (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussian1D m 1 one_pos x / stdGaussian1D x = Real.exp (m * x 0 - m ^ 2 / 2) := by
  rw [gaussian1D_eq, stdGaussian1D_def, gaussian1D_eq]
  have hs : 0 < 1 / Real.sqrt (2 * Real.pi * 1) := by positivity
  rw [mul_div_mul_left _ _ hs.ne', ← Real.exp_sub]
  congr 1; ring

/-- Closed-form inverse likelihood ratio `stdGaussian1D x / gaussian1D m 1 x`. -/
theorem stdGaussian1D_div_gaussian1D (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    stdGaussian1D x / gaussian1D m 1 one_pos x = Real.exp (m ^ 2 / 2 - m * x 0) := by
  rw [← inv_div, gaussian1D_div_stdGaussian1D, ← Real.exp_neg]
  congr 1; ring

/-- Closed-form score difference `logRatioGrad (gaussian1D m 1) stdGaussian1D x`. -/
theorem logRatioGrad_gaussian1D (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D x =
      m • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  rw [logRatioGrad_def, show (fun y : E1 ↦ Real.log (gaussian1D m 1 one_pos y / stdGaussian1D y)) =
      fun y ↦ m * y 0 - m ^ 2 / 2 from funext fun y ↦ by
        rw [gaussian1D_div_stdGaussian1D, Real.log_exp]]
  have hd : HasDerivAt (fun t : ℝ ↦ m * t - m ^ 2 / 2) m (x 0) :=
    (((hasDerivAt_id (x 0)).const_mul m).sub_const (m ^ 2 / 2)).congr_deriv (by ring)
  exact (hasGradientAt_comp_proj_zero hd).gradient

/-- Integrability of `logRatioGrad (gaussian1D m 1) stdGaussian1D` against
`densityMeasure (gaussian1D m 1)`. -/
theorem integrable_logRatioGrad_gaussian1D (m : ℝ) :
    Integrable (logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D)
      (densityMeasure (gaussian1D m 1 one_pos)) := by
  have := (isSmoothProbDensity_gaussian1D m 1 one_pos).isProbabilityMeasure
  rw [show logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D =
      fun _ ↦ m • EuclideanSpace.basisFun (Fin 1) ℝ 0 from funext (logRatioGrad_gaussian1D m)]
  exact integrable_const _

private lemma rpow_ratio_mul_gaussian1D_eq (m β : ℝ) (x : E1) :
    (gaussian1D m 1 one_pos x / stdGaussian1D x) ^ β * gaussian1D m 1 one_pos x =
      Real.exp (β * (β + 1) * m ^ 2 / 2) * gaussian1D ((β + 1) * m) 1 one_pos x := by
  rw [gaussian1D_div_stdGaussian1D, ← Real.exp_mul, mul_comm _ β, gaussian1D_eq, gaussian1D_eq]
  have he : Real.exp (β * (m * x 0 - m ^ 2 / 2)) * Real.exp (-(x 0 - m) ^ 2 / (2 * 1)) =
      Real.exp (β * (β + 1) * m ^ 2 / 2) * Real.exp (-((x 0 - (β + 1) * m) ^ 2) / (2 * 1)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  calc Real.exp (β * (m * x 0 - m ^ 2 / 2)) *
        (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x 0 - m) ^ 2 / (2 * 1)))
      = 1 / Real.sqrt (2 * Real.pi * 1) *
          (Real.exp (β * (m * x 0 - m ^ 2 / 2)) * Real.exp (-(x 0 - m) ^ 2 / (2 * 1))) := by ring
    _ = 1 / Real.sqrt (2 * Real.pi * 1) *
          (Real.exp (β * (β + 1) * m ^ 2 / 2) *
            Real.exp (-((x 0 - (β + 1) * m) ^ 2) / (2 * 1))) := by rw [he]
    _ = Real.exp (β * (β + 1) * m ^ 2 / 2) *
          (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-((x 0 - (β + 1) * m) ^ 2) / (2 * 1))) := by
        ring

/-- Lebesgue integrability of `(gaussian1D m 1 x / stdGaussian1D x) ^ β * gaussian1D m 1 x`. -/
theorem integrable_rpow_ratio_mul_gaussian1D (m β : ℝ) :
    Integrable (fun x ↦ (gaussian1D m 1 one_pos x / stdGaussian1D x) ^ β *
      gaussian1D m 1 one_pos x) := by
  simp_rw [rpow_ratio_mul_gaussian1D_eq]
  exact (isSmoothProbDensity_gaussian1D ((β + 1) * m) 1 one_pos).integrable.const_mul _

/-- Lebesgue integrability of `(ρ x / π x) ^ β * ρ x * ‖gradient potentialQuad1D x‖` for 1D
unit-variance Gaussians. -/
theorem integrable_rpow_ratio_mul_norm_grad_potentialQuad1D (m β : ℝ) :
    Integrable (fun x ↦ (gaussian1D m 1 one_pos x / stdGaussian1D x) ^ β *
      gaussian1D m 1 one_pos x * ‖gradient potentialQuad1D x‖) := by
  simp_rw [rpow_ratio_mul_gaussian1D_eq, gradient_potentialQuad1D, mul_assoc]
  refine Integrable.const_mul ?_ _
  rw [integrable_euc1_iff]
  have hint_abs : Integrable (fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal ((β + 1) * m) 1 t *
      |t|) := by
    simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        one_ne_zero).1 (TauCeti.Probability.integrable_abs_gaussianReal ((β + 1) * m) 1)
  refine hint_abs.congr (ae_of_all _ fun t ↦ ?_)
  have hn : ‖lineToEuc1D t‖ = |t| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hv : (⟨1, one_pos.le⟩ : ℝ≥0) = 1 := by ext; norm_num
  dsimp only
  rw [gaussian1D_def, lineToEuc1D_apply, hn, hv]; rfl

/-- Assumption 5 witness for `gaussian1D m 1` against `stdGaussian1D` with `C5 = |β| * |m| * M`. -/
theorem hasTruncatedWeightGradBound_gaussian1D (m β M : ℝ) (hM : 0 < M) :
    HasTruncatedWeightGradBound (gaussian1D m 1 one_pos) stdGaussian1D β M (|β| * |m| * M) := by
  rw [hasTruncatedWeightGradBound_def]
  refine ⟨by positivity, fun x hx ↦ ?_⟩
  have hfn : (fun z : E1 ↦ (stdGaussian1D z / gaussian1D m 1 one_pos z) ^ β) =
      fun z ↦ Real.exp (β * (m ^ 2 / 2 - m * z 0)) := funext fun z ↦ by
    rw [stdGaussian1D_div_gaussian1D, ← Real.exp_mul, mul_comm _ β]
  have hexp_grad : HasGradientAt (fun z : E1 ↦ Real.exp (β * (m ^ 2 / 2 - m * z 0)))
      ((Real.exp (β * (m ^ 2 / 2 - m * x 0)) * (β * (-m))) • e₀) x := by
    have hd_arg : HasDerivAt (fun t : ℝ ↦ β * (m ^ 2 / 2 - m * t)) (β * (-m)) (x 0) :=
      ((((hasDerivAt_id (x 0)).const_mul m).const_sub (m ^ 2 / 2)).const_mul β).congr_deriv
        (by ring)
    exact hasGradientAt_comp_proj_zero ((Real.hasDerivAt_exp _).comp (x 0) hd_arg)
  rw [hfn, hexp_grad.gradient, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]
  have hpow_eq : Real.exp (β * (m ^ 2 / 2 - m * x 0)) =
      (stdGaussian1D x / gaussian1D m 1 one_pos x) ^ β := by
    rw [stdGaussian1D_div_gaussian1D, ← Real.exp_mul, mul_comm _ β]
  rw [hpow_eq, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.rpow_pos_of_pos
    (div_pos (stdGaussian1D_pos x) (gaussian1D_pos m 1 one_pos x)) _)]
  calc (stdGaussian1D x / gaussian1D m 1 one_pos x) ^ β * (|β| * |m|)
      ≤ M * (|β| * |m|) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = |β| * |m| * M := by ring

private lemma rbf_half_eq (x y : E1) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := E1) (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace E1 ℝ := hk.rkhs
    rkhsKernel hk.KolmogorovSpace x y = Real.exp (-(x 0 - y 0) ^ 2 / 2) := by
  intro hk _
  rw [rkhsKernel_def, hk.rkhs_kernel_one, RadialBasis.gaussianKernel_def]
  have hsq : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  rw [hsq]
  congr 1; ring

/-- Assumption 2 witness for the 1D Gaussian RBF kernel (`t = 1 / 2`) with `B = 1`. -/
theorem isKernelBoundedDeriv_rbf_half :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    IsKernelBoundedDeriv hk.KolmogorovSpace 1 := by
  intro hk _
  have h := isKernelBoundedDeriv_gaussianKernel 1 (by norm_num : (0 : ℝ) < 1 / 2)
  dsimp only at h
  rwa [show max (1 : ℝ) (Real.sqrt (2 * (1 / 2) * (1 : ℕ))) = 1 by norm_num] at h

private lemma integral_exp_neg_sub_sq (c : ℝ) :
    ∫ s : ℝ, Real.exp (-(s - c) ^ 2) = Real.sqrt Real.pi := by
  rw [integral_sub_right_eq_self (fun s ↦ Real.exp (-s ^ 2)) c]
  simpa using integral_gaussian 1

/-- Convolution of `gaussian1D m 1` with the 1D Gaussian RBF kernel (`t = 1 / 2`). -/
theorem integral_gaussRBF_mul_gaussian1D (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    ∫ y : EuclideanSpace ℝ (Fin 1),
        gaussian1D m 1 one_pos y * rkhsKernel hk.KolmogorovSpace x y =
      (1 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) := by
  intro hk _
  rw [integral_euc1_eq]
  have hpt : ∀ s : ℝ,
      gaussian1D m 1 one_pos (lineToEuc1D s) * rkhsKernel hk.KolmogorovSpace x (lineToEuc1D s) =
        ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(x 0 - m) ^ 2 / 4)) *
          Real.exp (-(s - (x 0 + m) / 2) ^ 2) := fun s ↦ by
    rw [gaussian1D_eq, rbf_half_eq, lineToEuc1D_apply]
    have hexp : Real.exp (-((s - m) ^ 2) / (2 * 1)) * Real.exp (-(x 0 - s) ^ 2 / 2) =
        Real.exp (-(x 0 - m) ^ 2 / 4) * Real.exp (-(s - (x 0 + m) / 2) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc 1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-((s - m) ^ 2) / (2 * 1)) *
          Real.exp (-(x 0 - s) ^ 2 / 2)
        = (1 / Real.sqrt (2 * Real.pi)) *
            (Real.exp (-((s - m) ^ 2) / (2 * 1)) * Real.exp (-(x 0 - s) ^ 2 / 2)) := by
          rw [mul_one, mul_assoc]
      _ = _ := by rw [hexp]; ring
  simp_rw [hpt, integral_const_mul, integral_exp_neg_sub_sq]
  have hsq : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hsq]
  field_simp [hpi_ne]

/-- Closed-form kernelized Wasserstein gradient for `gaussian1D m 1` against `stdGaussian1D`. -/
theorem kernelizedWassersteinGrad_gaussian1D (m : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    kernelizedWassersteinGrad (rkhsKernel hk.KolmogorovSpace)
        (gaussian1D m 1 one_pos) stdGaussian1D x =
      ((m / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4)) •
        EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  intro hk _
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  rw [kernelizedWassersteinGrad_def, integral_densityMeasure hρ.measurable (fun y ↦ (hρ.pos y).le)]
  have hpt : ∀ y : E1,
      gaussian1D m 1 one_pos y • (rkhsKernel hk.KolmogorovSpace x y •
          logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D y) =
        (gaussian1D m 1 one_pos y * rkhsKernel hk.KolmogorovSpace x y) • (m • e₀) := fun y ↦ by
    rw [logRatioGrad_gaussian1D, smul_smul]; rfl
  simp_rw [hpt, integral_smul_const, integral_gaussRBF_mul_gaussian1D, smul_smul]
  congr 1; ring

/-- Closed-form Stein Fisher information `I_Stein(gaussian1D m 1 | stdGaussian1D) = m^2 / √3`. -/
theorem steinFisherInfo_gaussian1D (m : ℝ) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    steinFisherInfo (rkhsKernel hk.KolmogorovSpace) (gaussian1D m 1 one_pos) stdGaussian1D =
      m ^ 2 / Real.sqrt 3 := by
  intro hk _
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  rw [steinFisherInfo_def, integral_densityMeasure hρ.measurable (fun x ↦ (hρ.pos x).le)]
  have hinner : ∀ x : E1,
      gaussian1D m 1 one_pos x • ∫ y, rkhsKernel hk.KolmogorovSpace x y *
          ⟪logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D x,
            logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D y⟫_ℝ
          ∂(densityMeasure (gaussian1D m 1 one_pos)) =
        (m ^ 2 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
          Real.exp (-(3 / 4 : ℝ) * (x 0 - m) ^ 2) := fun x ↦ by
    rw [smul_eq_mul, integral_densityMeasure hρ.measurable (fun y ↦ (hρ.pos y).le)]
    have hpt : ∀ y : E1,
        gaussian1D m 1 one_pos y • (rkhsKernel hk.KolmogorovSpace x y *
            ⟪logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D x,
              logRatioGrad (gaussian1D m 1 one_pos) stdGaussian1D y⟫_ℝ) =
          m ^ 2 * (gaussian1D m 1 one_pos y * rkhsKernel hk.KolmogorovSpace x y) := fun y ↦ by
      rw [logRatioGrad_gaussian1D, logRatioGrad_gaussian1D, real_inner_smul_left,
        real_inner_smul_right, show ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
          EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ = 1 from inner_e₀_self, smul_eq_mul]
      ring
    simp_rw [hpt, integral_const_mul, integral_gaussRBF_mul_gaussian1D, gaussian1D_eq, mul_one]
    have hfac : 1 / Real.sqrt (2 * Real.pi) * Real.exp (-((x 0 - m) ^ 2) / 2) *
          (m ^ 2 * (1 / Real.sqrt 2 * Real.exp (-(x 0 - m) ^ 2 / 4))) =
        (m ^ 2 / (Real.sqrt 2 * Real.sqrt (2 * Real.pi))) *
          (Real.exp (-((x 0 - m) ^ 2) / 2) * Real.exp (-(x 0 - m) ^ 2 / 4)) := by ring
    rw [hfac, ← Real.exp_add]
    congr 2; ring
  simp_rw [hinner, integral_const_mul, integral_euc1_eq, lineToEuc1D_apply]
  rw [integral_sub_right_eq_self (fun s ↦ Real.exp (-(3 / 4 : ℝ) * s ^ 2)) m,
    integral_gaussian (3 / 4 : ℝ)]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have h34 : Real.sqrt (Real.pi / (3 / 4 : ℝ)) = 2 * Real.sqrt Real.pi / Real.sqrt 3 := by
    rw [show Real.pi / (3 / 4 : ℝ) = (4 * Real.pi) / 3 by ring, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2pi, h34]
  have h2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hpi_ne, h2_ne, h3_ne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma abs_mul_exp_neg_sq_div_four_le (u : ℝ) : |u| * Real.exp (-u ^ 2 / 4) ≤ 1 := by
  have hsq : 0 ≤ (|u| - 2) ^ 2 := sq_nonneg _
  have hpoly : |u| ≤ 1 + u ^ 2 / 4 := by
    have : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
    nlinarith
  have hexp : 1 + u ^ 2 / 4 ≤ Real.exp (u ^ 2 / 4) := by
    linarith [Real.add_one_le_exp (u ^ 2 / 4)]
  have hmul := mul_le_mul_of_nonneg_right (hpoly.trans hexp) (Real.exp_pos (-u ^ 2 / 4)).le
  rw [← Real.exp_add, show u ^ 2 / 4 + (-u ^ 2 / 4) = 0 by ring, Real.exp_zero] at hmul
  exact hmul

/-- Uniform score-divergence bound `|-\langle \nabla V(x), g(x) \rangle + \mathrm{div}(g)(x)| \le
C_3` for `gaussian1D m 1` against `stdGaussian1D` with the Gaussian RBF kernel (`t = 1 / 2`). -/
theorem global_C3_bound_gaussian1D (m β M : ℝ) (hM : 0 < M) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D m 1 one_pos
    let g := popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D β M
    let C5 := |β| * |m| * M
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D
    let C3 := M * (|m| / Real.sqrt 2) * (1 + |m|) + (C5 + M) * 1 * Real.sqrt I_S
    ∀ x : EuclideanSpace ℝ (Fin 1), |-⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x| ≤ C3 := by
  intro hk _ ρ g C5 I_S C3 x
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hH := isKernelBoundedDeriv_rbf_half
  have hlog := integrable_logRatioGrad_gaussian1D m
  have hw := hasTruncatedWeightGradBound_gaussian1D m β M hM
  have hlip := lipschitzWith_popLimitVecField hρ hπ hH hlog hw hM
  let Lg : ℝ := (C5 + M) * 1 * Real.sqrt I_S
  have hLg_nn : 0 ≤ Lg := by positivity
  have hdiv_bd : |eucDiv g x| ≤ Lg := by
    by_cases hdiff : DifferentiableAt ℝ g x
    · have hfd : ‖fderiv ℝ g x‖ ≤ Lg :=
        (norm_fderiv_le_of_lipschitz ℝ hlip).trans_eq (Real.coe_toNNReal Lg hLg_nn)
      have heq : eucDiv g x = fderiv ℝ g x e₀ 0 := by
        rw [← trace_jacobianMatrix, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
          jacobianMatrix_apply]; rfl
      rw [heq]
      calc |fderiv ℝ g x e₀ 0|
          ≤ ‖fderiv ℝ g x e₀‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (fderiv ℝ g x e₀) 0
        _ ≤ ‖fderiv ℝ g x‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Lg * 1 := mul_le_mul hfd (le_of_eq norm_e₀) (norm_nonneg _) hLg_nn
        _ = Lg := mul_one _
    · have h0 : fderiv ℝ g x = 0 := fderiv_zero_of_not_differentiableAt hdiff
      have heq : eucDiv g x = 0 := by simp [eucDiv_def, h0]
      rw [heq, abs_zero]
      exact hLg_nn
  have hV_bd :
      |⟪gradient potentialQuad1D x, g x⟫_ℝ| ≤ M * (|m| / Real.sqrt 2) * (1 + |m|) := by
    have hs := kernelizedWassersteinGrad_gaussian1D m x
    have hg_eq : g x = (min ((stdGaussian1D x / ρ x) ^ β) M *
        ((m / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4))) • e₀ := by
      change popLimitVecField (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D β M x = _
      rw [popLimitVecField_def]; dsimp only; rw [hs, smul_smul]; rfl
    have hgx : gradient potentialQuad1D x = x 0 • e₀ :=
      (gradient_potentialQuad1D x).trans (euc1_eq_smul_e₀ x)
    rw [hgx, hg_eq, real_inner_smul_left, real_inner_smul_right, inner_e₀_self, mul_one,
      abs_mul, abs_mul]
    have hm_nn : 0 ≤ min ((stdGaussian1D x / ρ x) ^ β) M :=
      le_min (Real.rpow_nonneg (div_pos (hπ.pos x) (hρ.pos x)).le _) hM.le
    have hm_le : |min ((stdGaussian1D x / ρ x) ^ β) M| ≤ M :=
      (abs_of_nonneg hm_nn).trans_le (min_le_right _ _)
    have hx_bd : |x 0| * Real.exp (-(x 0 - m) ^ 2 / 4) ≤ 1 + |m| := by
      have htri : |x 0| ≤ |x 0 - m| + |m| := by simpa using abs_add_le (x 0 - m) m
      calc |x 0| * Real.exp (-(x 0 - m) ^ 2 / 4)
          ≤ (|x 0 - m| + |m|) * Real.exp (-(x 0 - m) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
        _ = |x 0 - m| * Real.exp (-(x 0 - m) ^ 2 / 4) +
              |m| * Real.exp (-(x 0 - m) ^ 2 / 4) := by ring
        _ ≤ 1 + |m| * 1 := add_le_add (abs_mul_exp_neg_sq_div_four_le _)
            (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2 (by
              have : 0 ≤ (x 0 - m) ^ 2 / 4 := by positivity
              linarith)) (abs_nonneg _))
        _ = 1 + |m| := by ring
    have hcoeff : |x 0| * (|(m / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4)|) ≤
        (|m| / Real.sqrt 2) * (1 + |m|) := by
      rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.2 zero_lt_two),
        abs_of_pos (Real.exp_pos _)]
      calc |x 0| * (|m| / Real.sqrt 2 * Real.exp (-(x 0 - m) ^ 2 / 4))
          = (|m| / Real.sqrt 2) * (|x 0| * Real.exp (-(x 0 - m) ^ 2 / 4)) := by ring
        _ ≤ (|m| / Real.sqrt 2) * (1 + |m|) :=
            mul_le_mul_of_nonneg_left hx_bd (by positivity)
    calc |x 0| * (|min ((stdGaussian1D x / ρ x) ^ β) M| *
          |(m / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4)|)
        = |min ((stdGaussian1D x / ρ x) ^ β) M| *
            (|x 0| * |(m / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4)|) := by ring
      _ ≤ M * ((|m| / Real.sqrt 2) * (1 + |m|)) :=
          mul_le_mul hm_le hcoeff (by positivity) hM.le
      _ = M * (|m| / Real.sqrt 2) * (1 + |m|) := by ring
  calc |-⟪gradient potentialQuad1D x, g x⟫_ℝ + eucDiv g x|
      ≤ |-⟪gradient potentialQuad1D x, g x⟫_ℝ| + |eucDiv g x| := abs_add_le _ _
    _ = |⟪gradient potentialQuad1D x, g x⟫_ℝ| + |eucDiv g x| := by rw [abs_neg]
    _ ≤ M * (|m| / Real.sqrt 2) * (1 + |m|) + Lg := add_le_add hV_bd hdiv_bd

/-- Explicit 1D Lebesgue integral formula for the truncated Stein Fisher integral of
`gaussian1D m 1` against `stdGaussian1D`. -/
theorem truncated_stein_integral_eq (m β M : ℝ) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D m 1 one_pos
    ∫ x, ∫ y, (ρ x / stdGaussian1D x) ^ β * min ((stdGaussian1D x / ρ x) ^ β) M *
        steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D x y
        ∂(densityMeasure ρ) ∂(densityMeasure ρ) =
      ∫ x, min 1 (M * (ρ x / stdGaussian1D x) ^ β) *
        ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by
  intro hk _ ρ
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  have hρ' : IsSmoothProbDensity ρ := hρ
  have hπ := isSmoothProbDensity_stdGaussian1D
  rw [integral_densityMeasure hρ'.measurable (fun x ↦ (hρ'.pos x).le)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only []
  rw [smul_eq_mul, integral_densityMeasure hρ'.measurable (fun y ↦ (hρ'.pos y).le)]
  have hpt : ∀ y : E1,
      ρ y • ((ρ x / stdGaussian1D x) ^ β * min ((stdGaussian1D x / ρ x) ^ β) M *
          steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ stdGaussian1D x y) =
        ((ρ x / stdGaussian1D x) ^ β * min ((stdGaussian1D x / ρ x) ^ β) M * m ^ 2) *
          (gaussian1D m 1 one_pos y * rkhsKernel hk.KolmogorovSpace x y) := fun y ↦ by
    rw [smul_eq_mul, steinIntegrand_def, logRatioGrad_gaussian1D, logRatioGrad_gaussian1D,
      real_inner_smul_left, real_inner_smul_right, show ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
        EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ = 1 from inner_e₀_self]
    dsimp only [ρ]; ring
  simp_rw [hpt, integral_const_mul, integral_gaussRBF_mul_gaussian1D]
  have hrp : 0 < (ρ x / stdGaussian1D x) ^ β :=
    Real.rpow_pos_of_pos (div_pos (hρ.pos x) (hπ.pos x)) _
  have hinv : (ρ x / stdGaussian1D x) ^ β * (stdGaussian1D x / ρ x) ^ β = 1 := by
    rw [← Real.mul_rpow (div_pos (hρ.pos x) (hπ.pos x)).le
      (div_pos (hπ.pos x) (hρ.pos x)).le,
      div_mul_div_cancel₀ (hπ.pos x).ne', div_self (hρ.pos x).ne', Real.one_rpow]
  have hmin : (ρ x / stdGaussian1D x) ^ β * min ((stdGaussian1D x / ρ x) ^ β) M =
      min 1 (M * (ρ x / stdGaussian1D x) ^ β) := by
    rw [mul_min_of_nonneg _ _ hrp.le, hinv, mul_comm ((ρ x / stdGaussian1D x) ^ β) M]
  rw [mul_comm (ρ x), ← mul_assoc, hmin]; ring

/-- Lebesgue integrability of the truncation-gap integrand for `gaussian1D m 1`. -/
theorem gap_integrable_gaussian1D (m β M : ℝ) (hM : 0 ≤ M) :
    let ρ := gaussian1D m 1 one_pos
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      max 0 (1 - M * (ρ x / stdGaussian1D x) ^ β) *
        ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x)) := by
  intro ρ
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hmeas_ρ : Measurable ρ := hρ.measurable
  have hmeas_π : Measurable stdGaussian1D := hπ.measurable
  have hmeas_proj : Measurable (fun x : E1 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hmeas : Measurable (fun x : E1 ↦ max 0 (1 - M * (ρ x / stdGaussian1D x) ^ β) *
      ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x)) := by
    fun_prop
  refine (hρ.integrable.const_mul (m ^ 2 / Real.sqrt 2)).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hmax_nn : 0 ≤ max 0 (1 - M * (ρ x / stdGaussian1D x) ^ β) := le_max_left _ _
  have hmax_le : max 0 (1 - M * (ρ x / stdGaussian1D x) ^ β) ≤ 1 := by
    refine max_le zero_le_one ?_
    have : 0 ≤ M * (ρ x / stdGaussian1D x) ^ β :=
      mul_nonneg hM (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _)
    linarith
  have hsq_nn : 0 ≤ (x 0 - m) ^ 2 / 4 := by positivity
  have hexp_le : Real.exp (-(x 0 - m) ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hρx : 0 ≤ ρ x := (hρ.pos x).le
  rw [Real.norm_of_nonneg (mul_nonneg hmax_nn (mul_nonneg (mul_nonneg (by positivity)
    (Real.exp_pos _).le) hρx))]
  calc max 0 (1 - M * (ρ x / stdGaussian1D x) ^ β) *
        (m ^ 2 / Real.sqrt 2 * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x)
      ≤ 1 * (m ^ 2 / Real.sqrt 2 * 1 * ρ x) := by gcongr
    _ = m ^ 2 / Real.sqrt 2 * ρ x := by ring

/-- Exact integral form and strict positivity of the Assumption 4 truncation error `I_S - I_M`
for `gaussian1D m 1` against `stdGaussian1D` whenever `m ≠ 0` and the weight falls strictly
below `1` at some point `lineToEuc1D t₀`. -/
theorem truncation_gap_1d_properties (m β M : ℝ) (hM : 0 < M) (hm : m ≠ 0) (t₀ : ℝ)
    (ht₀ : M * (gaussian1D m 1 one_pos (lineToEuc1D t₀) /
      stdGaussian1D (lineToEuc1D t₀)) ^ β < 1) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin 1))
      (by norm_num : (0 : ℝ) < 1 / 2)
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin 1)) ℝ := hk.rkhs
    let ρ := gaussian1D m 1 one_pos
    let π := stdGaussian1D
    let I_S := steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π
    let I_M := ∫ x, ∫ y, (ρ x / π x) ^ β * min ((π x / ρ x) ^ β) M *
      steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y
      ∂(densityMeasure ρ) ∂(densityMeasure ρ)
    0 ≤ I_M ∧ I_M ≤ I_S ∧ 0 < I_S - I_M ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) ∧
      I_S - I_M = ∫ x, max 0 (1 - M * (ρ x / π x) ^ β) *
        ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) ∧
      HasTruncationApprox (rkhsKernel hk.KolmogorovSpace) ρ π β (I_S - I_M) M := by
  intro hk _ ρ π I_S I_M
  have hρ := isSmoothProbDensity_gaussian1D m 1 one_pos
  have hπ := isSmoothProbDensity_stdGaussian1D
  have hmeas_ρ : Measurable ρ := hρ.measurable
  have hmeas_π : Measurable π := hπ.measurable
  have hmeas_proj : Measurable (fun x : E1 ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hIS_int : Integrable (fun x : E1 ↦
      (m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by
    have hmeas : Measurable (fun x : E1 ↦
        (m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by fun_prop
    refine (hρ.integrable.const_mul (m ^ 2 / Real.sqrt 2)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    have hρx : 0 ≤ ρ x := (hρ.pos x).le
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hρx)]
    have hsq_nn : 0 ≤ (x 0 - m) ^ 2 / 4 := by positivity
    have hexp : Real.exp (-(x 0 - m) ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc m ^ 2 / Real.sqrt 2 * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x
        ≤ m ^ 2 / Real.sqrt 2 * 1 * ρ x := by gcongr
      _ = m ^ 2 / Real.sqrt 2 * ρ x := by ring
  have hIM_eq : I_M = ∫ x, min 1 (M * (ρ x / π x) ^ β) *
      ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by
    simpa only [I_M, ρ, π] using truncated_stein_integral_eq m β M
  have hIS_eq : I_S =
      ∫ x, ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by
    have hρ' : IsSmoothProbDensity ρ := hρ
    have h1 := integral_densityMeasure hρ'.measurable (fun x ↦ (hρ'.pos x).le)
      (fun x ↦ ∫ y, steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y ∂(densityMeasure ρ))
    have hpt : ∀ x : E1,
        ρ x • ∫ y, steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y ∂(densityMeasure ρ) =
          (m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x := fun x ↦ by
      rw [smul_eq_mul, integral_densityMeasure hρ'.measurable (fun y ↦ (hρ'.pos y).le)]
      have hsub : ∀ y : E1, ρ y • steinIntegrand (rkhsKernel hk.KolmogorovSpace) ρ π x y =
          m ^ 2 * (gaussian1D m 1 one_pos y * rkhsKernel hk.KolmogorovSpace x y) := fun y ↦ by
        rw [smul_eq_mul, steinIntegrand_def, logRatioGrad_gaussian1D, logRatioGrad_gaussian1D,
          real_inner_smul_left, real_inner_smul_right, show ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0,
            EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ = 1 from inner_e₀_self]
        dsimp only [ρ]; ring
      simp_rw [hsub, integral_const_mul, integral_gaussRBF_mul_gaussian1D]; ring
    change steinFisherInfo (rkhsKernel hk.KolmogorovSpace) ρ π = _
    rw [steinFisherInfo_def]
    simp_rw [← steinIntegrand_def]
    rw [h1]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hIM_int : Integrable (fun x : E1 ↦ min 1 (M * (ρ x / π x) ^ β) *
      ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x)) := by
    have hmeas : Measurable (fun x : E1 ↦ min 1 (M * (ρ x / π x) ^ β) *
        ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x)) := by fun_prop
    refine hIS_int.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hm_nn : 0 ≤ min 1 (M * (ρ x / π x) ^ β) :=
      le_min zero_le_one (mul_nonneg hM.le
        (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _))
    rw [Real.norm_of_nonneg (mul_nonneg hm_nn (mul_nonneg (mul_nonneg (by positivity)
      (Real.exp_pos _).le) (hρ.pos x).le))]
    exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by positivity)
      (Real.exp_pos _).le) (hρ.pos x).le) (min_le_left _ _)
  have hIM_nn : 0 ≤ I_M := by
    rw [hIM_eq]
    refine integral_nonneg fun x ↦ mul_nonneg (le_min zero_le_one (mul_nonneg hM.le
      (Real.rpow_nonneg (div_pos (hρ.pos x) (hπ.pos x)).le _)))
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hρ.pos x).le)
  have hgap_int := gap_integrable_gaussian1D m β M hM.le
  have hgap_eq : I_S - I_M = ∫ x, max 0 (1 - M * (ρ x / π x) ^ β) *
      ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) := by
    rw [hIS_eq, hIM_eq, ← integral_sub hIS_int hIM_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have heq : 1 - min (1 : ℝ) (M * (ρ x / π x) ^ β) = max 0 (1 - M * (ρ x / π x) ^ β) := by
      rcases le_total 1 (M * (ρ x / π x) ^ β) with h | h
      · rw [min_eq_left h, sub_self, max_eq_left (by linarith)]
      · rw [min_eq_right h, max_eq_right (by linarith)]
    linear_combination ((m ^ 2 / Real.sqrt 2) * Real.exp (-(x 0 - m) ^ 2 / 4) * ρ x) * heq
  have hgap_pos : 0 < I_S - I_M := by
    rw [hgap_eq, integral_euc1_eq]
    let g1d : ℝ → ℝ := fun t ↦ max 0 (1 - M * (ρ (lineToEuc1D t) / π (lineToEuc1D t)) ^ β) *
      ((m ^ 2 / Real.sqrt 2) * Real.exp (-(t - m) ^ 2 / 4) * ρ (lineToEuc1D t))
    have hg1d_int : Integrable g1d := (integrable_euc1_iff _).1 (by
      simpa only [lineToEuc1D_apply] using hgap_int)
    have hg1d_nn : ∀ t, 0 ≤ g1d t := fun t ↦ mul_nonneg (le_max_left _ _)
      (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) (hρ.pos _).le)
    have hg1d_cont : Continuous g1d := by
      have hrc : Continuous (fun t : ℝ ↦ ρ (lineToEuc1D t)) :=
        hρ.continuous.comp continuous_lineToEuc1D
      have hpc : Continuous (fun t : ℝ ↦ π (lineToEuc1D t)) :=
        hπ.continuous.comp continuous_lineToEuc1D
      exact (continuous_const.max (continuous_const.sub (continuous_const.mul
        ((hrc.div hpc fun t ↦ (hπ.pos _).ne').rpow_const fun t ↦ Or.inl
          (div_pos (hρ.pos _) (hπ.pos _)).ne')))).mul
        ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul hrc)
    have ht₀_pos : 0 < g1d t₀ := by
      have hm_sq : 0 < m ^ 2 := sq_pos_iff.2 hm
      exact mul_pos (lt_max_of_lt_right (sub_pos.2 ht₀))
        (mul_pos (mul_pos (by positivity) (Real.exp_pos _)) (hρ.pos _))
    have hi_pos : 0 < ∫ t in t₀..(t₀ + 1), g1d t :=
      intervalIntegral.integral_pos (by linarith) hg1d_cont.continuousOn
        (fun t _ ↦ hg1d_nn t) ⟨t₀, left_mem_Icc.2 (by linarith), ht₀_pos⟩
    have hi_le : ∫ t in t₀..(t₀ + 1), g1d t ≤ ∫ t, g1d t := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_le_integral hg1d_int (ae_of_all _ hg1d_nn)
    simpa only [g1d, lineToEuc1D_apply] using hi_pos.trans_le hi_le
  have htrunc : HasTruncationApprox (rkhsKernel hk.KolmogorovSpace) ρ π β (I_S - I_M) M := by
    rw [hasTruncationApprox_def]
    refine ⟨hM, ?_⟩
    change |I_S - I_M| ≤ I_S - I_M
    rw [abs_of_nonneg hgap_pos.le]
  exact ⟨hIM_nn, by linarith, hgap_pos, hIS_int, hgap_eq, htrunc⟩

end Papers.arxiv_2210_00462
