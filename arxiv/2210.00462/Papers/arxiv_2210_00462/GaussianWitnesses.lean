module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v3),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Papers.arxiv_2210_00462.Defs

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Gaussian Witnesses for Assumption 2 and 1D Stein Functional Inequalities

Concrete non-vacuity witnesses for the assumptions in *Improved Stein Variational Gradient Descent
with Importance Weights* (`arXiv:2210.00462v3`, Lukang Sun and Peter Richtárik):

1. **1D Gaussian densities** on `EuclideanSpace ℝ (Fin 1)` (`gaussian1D`, `stdGaussian1D`,
   `stdGaussianCDF1D`), verifying `IsSmoothProbDensity`, `TauCeti.HasFiniteMoment 2`, and exact
   score gradients.
2. **Gaussian RBF RKHS witness** for Assumption 2 (`IsKernelBoundedDeriv`): the Kolmogorov
   feature map `hk.kolmogorovFeature` of `RadialBasis.gaussianKernel t` (`0 < t`) on
   `EuclideanSpace ℝ (Fin d)` is $C^1$ with constant partial-derivative norm squared `2 * t`,
   yielding `IsKernelBoundedDeriv hk.KolmogorovSpace (max 1 (Real.sqrt (2 * t * d)))`.
3. **1D Stein-Poincaré / Stein-LSI witness**: the inverse-Mills-type kernel
   `steinPoincareKernel1D` satisfies both `SteinPoincare steinPoincareKernel1D stdGaussian1D 1`
   and `SteinLogSobolev steinPoincareKernel1D stdGaussian1D (1 / 2)`.

## Source correspondence

* `iclr2023_conference.tex:204-216`, `283-290`, `390-396`: Assumption 2 for RBF kernels and
  concrete verification of Stein-LSI (Definition 3 / Eq. (11)) and Stein Poincaré (Definition 5 /
  Eq. (16)) in 1D.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### 1D Measure Equivalence and Calculus Helpers -/

section Helpers1D

private noncomputable def lineToEuc (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ t)

@[simp] private lemma lineToEuc_apply (t : ℝ) (i : Fin 1) : lineToEuc t i = t := by
  simp [lineToEuc]

@[simp] private lemma lineToEuc_proj_zero (x : EuclideanSpace ℝ (Fin 1)) :
    lineToEuc (x 0) = x := by ext i; fin_cases i; simp [lineToEuc]

private lemma continuous_lineToEuc : Continuous lineToEuc :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦ continuous_id)

private lemma contDiff_lineToEuc (n : WithTop ℕ∞) : ContDiff ℝ n lineToEuc :=
  ({ toFun := lineToEuc, map_add' := fun _ _ ↦ by ext; simp [lineToEuc],
     map_smul' := fun _ _ ↦ by ext; simp [lineToEuc],
     cont := continuous_lineToEuc } : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).contDiff

private noncomputable def euc1MeasEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ where
  toFun x := x 0
  invFun := lineToEuc
  left_inv := lineToEuc_proj_zero
  right_inv _ := rfl
  measurable_toFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  measurable_invFun := continuous_lineToEuc.measurable

private lemma measurePreserving_euc1MeasEquiv :
    MeasurePreserving euc1MeasEquiv volume volume :=
  TauCeti.volume_preserving_euclideanSpace_proj (ι := Fin 1) (0 : Fin 1)

private lemma integral_euc1_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin 1) → F) :
    ∫ x : EuclideanSpace ℝ (Fin 1), f x = ∫ t : ℝ, f (lineToEuc t) :=
  (measurePreserving_euc1MeasEquiv.symm.integral_comp' f).symm

private lemma integrable_euc1_iff {F : Type*} [NormedAddCommGroup F]
    (f : EuclideanSpace ℝ (Fin 1) → F) :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 1))) ↔
      Integrable (fun t : ℝ ↦ f (lineToEuc t)) volume := by
  change Integrable f volume ↔ Integrable (fun t ↦ f (euc1MeasEquiv.symm t)) volume
  simpa [Function.comp_def] using (measurePreserving_euc1MeasEquiv.symm.integrable_comp_emb
    euc1MeasEquiv.symm.measurableEmbedding (g := f)).symm

private lemma hasGradientAt_comp_proj_zero {g : ℝ → ℝ} {g' : ℝ}
    {x : EuclideanSpace ℝ (Fin 1)} (hg : HasDerivAt g g' (x 0)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ g (y 0))
      (g' • EuclideanSpace.basisFun (Fin 1) ℝ 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hg.hasFDerivAt.comp x
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, EuclideanSpace.basisFun_apply,
    mul_comm]

private lemma gradient_lineToEuc {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Differentiable ℝ f) (t : ℝ) :
    gradient f (lineToEuc t) =
      deriv (fun s ↦ f (lineToEuc s)) t • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  have hd : DifferentiableAt ℝ (fun s ↦ f (lineToEuc s)) t :=
    (hf (lineToEuc t)).comp t ((contDiff_lineToEuc 1).differentiable one_ne_zero t)
  have hdg : HasDerivAt (fun s ↦ f (lineToEuc s))
      (deriv (fun s ↦ f (lineToEuc s)) t) (lineToEuc t 0) := by
    rw [lineToEuc_apply]; exact hd.hasDerivAt
  have hfg : (fun y : EuclideanSpace ℝ (Fin 1) ↦ f (lineToEuc (y 0))) = f := by ext y; simp
  simpa [hfg] using (hasGradientAt_comp_proj_zero hdg).gradient

private lemma inner_gradient_lineToEuc {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : Differentiable ℝ f) (s t : ℝ) :
    ⟪gradient f (lineToEuc s), gradient f (lineToEuc t)⟫_ℝ =
      deriv (fun u ↦ f (lineToEuc u)) s * deriv (fun u ↦ f (lineToEuc u)) t := by
  have he0 :
      ⟪EuclideanSpace.basisFun (Fin 1) ℝ 0, EuclideanSpace.basisFun (Fin 1) ℝ 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.norm_eq_one 0, one_pow]
  rw [gradient_lineToEuc hf s, gradient_lineToEuc hf t,
    real_inner_smul_left, real_inner_smul_right, he0, mul_one]

end Helpers1D

/-! ### 1D Gaussian Densities on `EuclideanSpace ℝ (Fin 1)` -/

section Gaussian1D

/-- The 1D Gaussian probability density with mean `m` and variance `v > 0` on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def gaussian1D (m v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ProbabilityTheory.gaussianPDFReal m (⟨v, hv.le⟩ : ℝ≥0) (x 0)

/-- Definitional unfolding of `gaussian1D`. -/
theorem gaussian1D_def (m v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussian1D m v hv x =
      ProbabilityTheory.gaussianPDFReal m (⟨v, hv.le⟩ : ℝ≥0) (x 0) := by rfl

/-- Strict positivity of `gaussian1D`. -/
theorem gaussian1D_pos (m v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    0 < gaussian1D m v hv x :=
  ProbabilityTheory.gaussianPDFReal_pos m ⟨v, hv.le⟩ (x 0) (NNReal.coe_ne_zero.mp hv.ne')

/-- Explicit exponential formula for `gaussian1D`. -/
theorem gaussian1D_eq (m v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    gaussian1D m v hv x =
      (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x 0 - m) ^ 2) / (2 * v)) := by
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  rw [gaussian1D_def]
  change ProbabilityTheory.gaussianPDFReal m v₀ (x 0) = _
  rw [ProbabilityTheory.gaussianPDFReal_def]; simp only [one_div]; rfl

/-- Every 1D Gaussian density with positive variance is a smooth probability density
(`IsSmoothProbDensity`). -/
theorem isSmoothProbDensity_gaussian1D (m v : ℝ) (hv : 0 < v) :
    IsSmoothProbDensity (gaussian1D m v hv) := by
  rw [isSmoothProbDensity_def]
  refine ⟨?_, gaussian1D_pos m v hv, ?_⟩
  · rw [show gaussian1D m v hv = fun x : EuclideanSpace ℝ (Fin 1) ↦
        (1 / Real.sqrt (2 * Real.pi * v)) * Real.exp (-((x 0 - m) ^ 2) / (2 * v))
      from funext (gaussian1D_eq m v hv)]
    have hproj : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact contDiff_const.mul
      (Real.contDiff_exp.comp ((((hproj.sub contDiff_const).pow 2).neg).div_const (2 * v)))
  · rw [integral_euc1_eq]
    simpa [gaussian1D_def] using ProbabilityTheory.integral_gaussianPDFReal_eq_one m
      (NNReal.coe_ne_zero.mp hv.ne' : (⟨v, hv.le⟩ : ℝ≥0) ≠ 0)

/-- Every 1D Gaussian density with positive variance has finite second moment. -/
theorem hasFiniteMoment_two_gaussian1D (m v : ℝ) (hv : 0 < v) :
    TauCeti.HasFiniteMoment 2 (densityMeasure (gaussian1D m v hv)) := by
  have hsm := isSmoothProbDensity_gaussian1D m v hv
  have : IsProbabilityMeasure (densityMeasure (gaussian1D m v hv)) := hsm.isProbabilityMeasure
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  have hv0 : v₀ ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  have hint_sq_real : Integrable (fun t : ℝ ↦ t ^ 2) (ProbabilityTheory.gaussianReal m v₀) := by
    by_contra hnot; have h0 := integral_undef hnot
    rw [TauCeti.Probability.integral_sq_gaussianReal m v₀] at h0
    linarith [show (0 : ℝ) < v₀ + m ^ 2 by positivity]
  have hint_sq_pdf : Integrable (fun t : ℝ ↦ ProbabilityTheory.gaussianPDFReal m v₀ t * t ^ 2) :=
    by simpa [smul_eq_mul] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv0).1
        hint_sq_real
  have hint_dm : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2)
      (densityMeasure (gaussian1D m v hv)) :=
    (integrable_densityMeasure_iff hsm.measurable (fun x ↦ (hsm.pos x).le)).2 <| by
      simpa [smul_eq_mul] using (integrable_euc1_iff _).2 (hint_sq_pdf.congr
        (ae_of_all _ fun t ↦ by
          have hn : ‖lineToEuc t‖ ^ 2 = t ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]; simp [lineToEuc]
          simp [gaussian1D_def, v₀, hn]))
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top (by norm_num) (by norm_num) 0]
  have heq : (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ₑ ^ (2 : ℝ)) =
      fun x ↦ ENNReal.ofReal (‖x‖ ^ 2) := by
    ext x; rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg x)]
  have hlt :
      ∫⁻ x : EuclideanSpace ℝ (Fin 1), ‖x‖ₑ ^ (2 : ℝ) ∂(densityMeasure (gaussian1D m v hv)) ≠
        ∞ := by
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint_dm (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  simpa [edist_zero_left, ENNReal.toReal_ofNat, eNorm_eq_nnNorm] using hlt

/-- Gradient of `log (gaussian1D m v hv)`. -/
theorem gradient_log_gaussian1D (m v : ℝ) (hv : 0 < v) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y ↦ Real.log (gaussian1D m v hv y)) x =
      (-(x 0 - m) / v) • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
  let v₀ : ℝ≥0 := ⟨v, hv.le⟩
  have hgp : ∀ t : ℝ, HasDerivAt
      (fun s ↦ Real.log (ProbabilityTheory.gaussianPDFReal m v₀ s)) (-(t - m) / v) t := fun t ↦ by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal m v₀ t
    have hpos := ProbabilityTheory.gaussianPDFReal_pos m v₀ t (NNReal.coe_ne_zero.mp hv.ne')
    convert hd.log hpos.ne' using 1
    exact (by rw [mul_div_cancel_right₀ _ hpos.ne']; rfl :
      (-(t - m) / (v₀ : ℝ) * ProbabilityTheory.gaussianPDFReal m v₀ t) /
        ProbabilityTheory.gaussianPDFReal m v₀ t = -(t - m) / v).symm
  rw [show (fun y ↦ Real.log (gaussian1D m v hv y)) =
      fun y ↦ Real.log (ProbabilityTheory.gaussianPDFReal m v₀ (y 0)) by
    ext y; rw [gaussian1D_def]]
  exact (hasGradientAt_comp_proj_zero (hgp (x 0))).gradient

/-- The standard 1D Gaussian probability density on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def stdGaussian1D : EuclideanSpace ℝ (Fin 1) → ℝ := gaussian1D 0 1 one_pos

/-- Definitional unfolding of `stdGaussian1D`. -/
theorem stdGaussian1D_def : stdGaussian1D = gaussian1D 0 1 one_pos := by rfl

/-- Coordinate formula for `stdGaussian1D`. -/
@[simp] theorem stdGaussian1D_apply (x : EuclideanSpace ℝ (Fin 1)) :
    stdGaussian1D x = ProbabilityTheory.gaussianPDFReal 0 1 (x 0) := by
  rw [stdGaussian1D_def, gaussian1D_def]; rfl

/-- Strict positivity of `stdGaussian1D`. -/
theorem stdGaussian1D_pos (x : EuclideanSpace ℝ (Fin 1)) : 0 < stdGaussian1D x := by
  rw [stdGaussian1D_def]; exact gaussian1D_pos 0 1 one_pos x

/-- `stdGaussian1D` is a smooth probability density (`IsSmoothProbDensity`). -/
theorem isSmoothProbDensity_stdGaussian1D : IsSmoothProbDensity stdGaussian1D := by
  rw [stdGaussian1D_def]; exact isSmoothProbDensity_gaussian1D 0 1 one_pos

/-- `stdGaussian1D` has finite second moment. -/
theorem hasFiniteMoment_two_stdGaussian1D :
    TauCeti.HasFiniteMoment 2 (densityMeasure stdGaussian1D) := by
  rw [stdGaussian1D_def]; exact hasFiniteMoment_two_gaussian1D 0 1 one_pos

/-- Gradient of `log stdGaussian1D`. -/
theorem gradient_log_stdGaussian1D (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y ↦ Real.log (stdGaussian1D y)) x = -x := by
  rw [stdGaussian1D_def, gradient_log_gaussian1D]
  ext i; fin_cases i; simp [EuclideanSpace.basisFun_apply]

/-- The standard 1D Gaussian cumulative distribution function `Φ(x)`. -/
noncomputable def stdGaussianCDF1D (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `stdGaussianCDF1D`. -/
theorem stdGaussianCDF1D_def (x : ℝ) :
    stdGaussianCDF1D x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x := by rfl

/-- Derivative of `stdGaussianCDF1D` equals the standard Gaussian density. -/
theorem hasDerivAt_stdGaussianCDF1D (x : ℝ) :
    HasDerivAt stdGaussianCDF1D (ProbabilityTheory.gaussianPDFReal 0 1 x) x := by
  rw [show stdGaussianCDF1D = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
    from funext stdGaussianCDF1D_def]
  exact TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x

end Gaussian1D

/-! ### Gaussian RBF RKHS Assumption 2 Witness (`IsKernelBoundedDeriv`) -/

section GaussianRBFWitness

private lemma gaussHK (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Matrix.PosSemidef (RadialBasis.gaussianKernel t (E := EuclideanSpace ℝ (Fin d))) :=
  RadialBasis.posSemidef_gaussianKernel ht

private noncomputable def gaussDiffQuot {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u : EuclideanSpace ℝ (Fin d)) (h : ℝ) : (gaussHK d ht).KolmogorovSpace :=
  h⁻¹ • ((gaussHK d ht).kolmogorovFeature (x + h • u) - (gaussHK d ht).kolmogorovFeature x)

private noncomputable def gaussianKernelQuad {d : ℕ}
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) : ℝ :=
  ‖x - y‖ ^ 2 + 2 * ⟪x - y, u⟫_ℝ * s - 2 * ⟪x - y, w⟫_ℝ * r +
    ‖u‖ ^ 2 * s ^ 2 - 2 * ⟪u, w⟫_ℝ * s * r + ‖w‖ ^ 2 * r ^ 2

private lemma norm_sub_add_smul_sq {d : ℕ}
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) :
    ‖(x + s • u) - (y + r • w)‖ ^ 2 = gaussianKernelQuad x y u w s r := by
  rw [show (x + s • u) - (y + r • w) = (x - y) + (s • u - r • w) by abel,
    norm_add_sq_real, norm_sub_sq_real (s • u) (r • w)]
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, gaussianKernelQuad]; ring

private noncomputable def gaussianKernG {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) : ℝ :=
  Real.exp (-t * gaussianKernelQuad x y u w s r)

private noncomputable def gaussianKernG1 {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) : ℝ :=
  -2 * t * (⟪x - y, u⟫_ℝ + ‖u‖ ^ 2 * s - ⟪u, w⟫_ℝ * r) * gaussianKernG t x y u w s r

private noncomputable def gaussianKernG21 {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) : ℝ :=
  (2 * t * ⟪u, w⟫_ℝ - 4 * t ^ 2 * (⟪x - y, u⟫_ℝ + ‖u‖ ^ 2 * s - ⟪u, w⟫_ℝ * r) *
    (⟪x - y, w⟫_ℝ + ⟪u, w⟫_ℝ * s - ‖w‖ ^ 2 * r)) * gaussianKernG t x y u w s r

private lemma hasDerivAt_gaussianKernG {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) :
    HasDerivAt (fun a ↦ gaussianKernG t x y u w a r) (gaussianKernG1 t x y u w s r) s := by
  have hQ : HasDerivAt (fun a ↦ gaussianKernelQuad x y u w a r)
      (2 * (⟪x - y, u⟫_ℝ + ‖u‖ ^ 2 * s - ⟪u, w⟫_ℝ * r)) s := by
    rw [show (fun a ↦ gaussianKernelQuad x y u w a r) = fun a ↦
        (‖x - y‖ ^ 2 - 2 * ⟪x - y, w⟫_ℝ * r + ‖w‖ ^ 2 * r ^ 2) +
          (2 * ⟪x - y, u⟫_ℝ - 2 * ⟪u, w⟫_ℝ * r) * a + ‖u‖ ^ 2 * a ^ 2
      by ext a; simp only [gaussianKernelQuad]; ring]
    refine (((hasDerivAt_const s _).add ((hasDerivAt_id s).const_mul _)).add
      (((hasDerivAt_id s).pow 2).const_mul _)).congr_deriv ?_
    simp only [id_eq]; ring
  refine (hQ.const_mul (-t)).exp.congr_deriv ?_; simp only [gaussianKernG1, gaussianKernG]; ring

private lemma hasDerivAt_gaussianKernG1 {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) (s r : ℝ) :
    HasDerivAt (fun b ↦ gaussianKernG1 t x y u w s b) (gaussianKernG21 t x y u w s r) r := by
  have hQ : HasDerivAt (fun b ↦ gaussianKernelQuad x y u w s b)
      (-2 * (⟪x - y, w⟫_ℝ + ⟪u, w⟫_ℝ * s - ‖w‖ ^ 2 * r)) r := by
    rw [show (fun b ↦ gaussianKernelQuad x y u w s b) = fun b ↦
        (‖x - y‖ ^ 2 + 2 * ⟪x - y, u⟫_ℝ * s + ‖u‖ ^ 2 * s ^ 2) +
          (-2 * ⟪x - y, w⟫_ℝ - 2 * ⟪u, w⟫_ℝ * s) * b + ‖w‖ ^ 2 * b ^ 2
      by ext b; simp only [gaussianKernelQuad]; ring]
    refine (((hasDerivAt_const r _).add ((hasDerivAt_id r).const_mul _)).add
      (((hasDerivAt_id r).pow 2).const_mul _)).congr_deriv ?_
    simp only [id_eq]; ring
  have hG : HasDerivAt (fun b ↦ gaussianKernG t x y u w s b)
      (2 * t * (⟪x - y, w⟫_ℝ + ⟪u, w⟫_ℝ * s - ‖w‖ ^ 2 * r) * gaussianKernG t x y u w s r) r :=
    (hQ.const_mul (-t)).exp.congr_deriv (by simp only [gaussianKernG]; ring)
  have hlin : HasDerivAt (fun b ↦ -2 * t * (⟪x - y, u⟫_ℝ + ‖u‖ ^ 2 * s - ⟪u, w⟫_ℝ * b))
      (2 * t * ⟪u, w⟫_ℝ) r :=
    (((hasDerivAt_const r _).sub ((hasDerivAt_id r).const_mul _)).const_mul _).congr_deriv
      (by ring)
  refine (hlin.mul hG).congr_deriv ?_; simp only [gaussianKernG21]; ring

private lemma continuous_gaussianKernG21 {d : ℕ} (t : ℝ)
    (x y u w : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun p : ℝ × ℝ ↦ gaussianKernG21 t x y u w p.1 p.2) := by
  unfold gaussianKernG21 gaussianKernG gaussianKernelQuad; fun_prop

private lemma gaussianDiffQuot_inner_eq {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y u w : EuclideanSpace ℝ (Fin d)) (h₁ h₂ : ℝ) :
    ⟪gaussDiffQuot ht x u h₁, gaussDiffQuot ht y w h₂⟫_ℝ =
      (h₁ * h₂)⁻¹ * ∫ s in (0 : ℝ)..h₁, ∫ r in (0 : ℝ)..h₂, gaussianKernG21 t x y u w s r := by
  have hinner : ∀ a b : ℝ,
      ⟪(gaussHK d ht).kolmogorovFeature (x + a • u),
        (gaussHK d ht).kolmogorovFeature (y + b • w)⟫_ℝ = gaussianKernG t x y u w a b :=
    fun a b ↦ by
      rw [(gaussHK d ht).inner_kolmogorovFeature, RadialBasis.gaussianKernel_def,
        norm_sub_add_smul_sq]; rfl
  rw [show ⟪gaussDiffQuot ht x u h₁, gaussDiffQuot ht y w h₂⟫_ℝ = (h₁ * h₂)⁻¹ *
      ((gaussianKernG t x y u w h₁ h₂ - gaussianKernG t x y u w h₁ 0) -
        (gaussianKernG t x y u w 0 h₂ - gaussianKernG t x y u w 0 0)) by
    simp only [gaussDiffQuot, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right]
    have h0y := hinner 0 h₂; have hx0 := hinner h₁ 0; have h00 := hinner 0 0
    simp only [zero_smul, add_zero] at h0y hx0 h00
    rw [hinner h₁ h₂, h0y, hx0, h00]; ring]
  congr 1
  simp_rw [fun s : ℝ ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_gaussianKernG1 t x y u w s r)
    (((continuous_gaussianKernG21 t x y u w).comp (continuous_const.prodMk continuous_id :
      Continuous fun r : ℝ ↦ (s, r))).intervalIntegrable 0 h₂)]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ (hasDerivAt_gaussianKernG t x y u w s h₂).sub
      (hasDerivAt_gaussianKernG t x y u w s 0))
    ((by unfold gaussianKernG1 gaussianKernG gaussianKernelQuad; fun_prop :
      Continuous fun s ↦ gaussianKernG1 t x y u w s h₂ -
        gaussianKernG1 t x y u w s 0).intervalIntegrable 0 h₁)).symm

private lemma abs_inv_mul_doubleIntegral_sub_le (F : ℝ → ℝ → ℝ)
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) {h₁ h₂ c M : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hM : ∀ s ∈ uIcc 0 h₁, ∀ r ∈ uIcc 0 h₂, |F s r - c| ≤ M) :
    |(h₁ * h₂)⁻¹ * (∫ s in (0 : ℝ)..h₁, ∫ r in (0 : ℝ)..h₂, F s r) - c| ≤ M := by
  have hi1 : ∀ s, IntervalIntegrable (fun r ↦ F s r) volume 0 h₂ := fun s ↦
    (hF.comp (continuous_const.prodMk continuous_id : Continuous fun r : ℝ ↦ (s, r)))
      |>.intervalIntegrable 0 h₂
  have hi2 : IntervalIntegrable (fun s ↦ ∫ r in (0 : ℝ)..h₂, F s r) volume 0 h₁ :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 h₂)
      |>.intervalIntegrable 0 h₁
  have hsub : (h₁ * h₂)⁻¹ * (∫ s in (0 : ℝ)..h₁, ∫ r in (0 : ℝ)..h₂, F s r) - c =
      (h₁ * h₂)⁻¹ * ∫ s in (0 : ℝ)..h₁, ∫ r in (0 : ℝ)..h₂, (F s r - c) := by
    simp_rw [fun s ↦ show ∫ r in (0 : ℝ)..h₂, (F s r - c) = (∫ r in (0 : ℝ)..h₂, F s r) - h₂ * c
      by rw [intervalIntegral.integral_sub (hi1 s) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul],
      intervalIntegral.integral_sub hi2 intervalIntegrable_const, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
    field_simp [hh₁, hh₂]
  rw [hsub, abs_mul, abs_inv, abs_mul]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h₁)
    (f := fun s ↦ ∫ r in (0 : ℝ)..h₂, (F s r - c)) fun s hs ↦ by
      simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h₂)
        (f := fun r ↦ F s r - c) fun r hr ↦ by
          simpa [Real.norm_eq_abs] using hM s (uIoc_subset_uIcc hs) r (uIoc_subset_uIcc hr)
  rw [Real.norm_eq_abs, sub_zero] at h2
  have hp1 : 0 < |h₁| := abs_pos.mpr hh₁; have hp2 : 0 < |h₂| := abs_pos.mpr hh₂
  calc (|h₁| * |h₂|)⁻¹ * |∫ s in (0 : ℝ)..h₁, ∫ r in (0 : ℝ)..h₂, (F s r - c)|
      ≤ (|h₁| * |h₂|)⁻¹ * (M * |h₂| * |h₁|) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M := by field_simp [hp1.ne', hp2.ne']

private lemma gaussianDiffQuot_cauchy_bound {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u : EuclideanSpace ℝ (Fin d)) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0) :
    |⟪gaussDiffQuot ht x u h₁, gaussDiffQuot ht x u h₂⟫_ℝ - 2 * t * ‖u‖ ^ 2| ≤
      6 * t ^ 2 * ‖u‖ ^ 4 * (|h₁| + |h₂|) ^ 2 := by
  rw [gaussianDiffQuot_inner_eq ht x x u u h₁ h₂]
  refine abs_inv_mul_doubleIntegral_sub_le _ (continuous_gaussianKernG21 t x x u u) hh₁ hh₂
    fun s hs r hr ↦ ?_
  have habs : ∀ {a z : ℝ}, z ∈ uIcc 0 a → |z| ≤ |a| := fun {a z} hz ↦ by
    rcases Set.mem_uIcc.mp hz with ⟨h0, ha⟩ | ⟨ha, h0⟩
    · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans ha)]; exact ha
    · rw [abs_of_nonpos h0, abs_of_nonpos (ha.trans h0)]; linarith
  have hdiag : gaussianKernG21 t x x u u s r - 2 * t * ‖u‖ ^ 2 =
      2 * t * ‖u‖ ^ 2 * ((1 - 2 * (t * ‖u‖ ^ 2 * (s - r) ^ 2)) *
        Real.exp (-(t * ‖u‖ ^ 2 * (s - r) ^ 2)) - 1) := by
    simp only [gaussianKernG21, gaussianKernG, gaussianKernelQuad, sub_self, norm_zero,
      inner_zero_left, real_inner_self_eq_norm_sq]; ring_nf
  have hexp : |(1 - 2 * (t * ‖u‖ ^ 2 * (s - r) ^ 2)) *
      Real.exp (-(t * ‖u‖ ^ 2 * (s - r) ^ 2)) - 1| ≤ 3 * (t * ‖u‖ ^ 2 * (s - r) ^ 2) := by
    let z := t * ‖u‖ ^ 2 * (s - r) ^ 2
    have hz : 0 ≤ z := by positivity
    have hexp_le : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h1 : |Real.exp (-z) - 1| ≤ z :=
      abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-z)], by linarith⟩
    have h2 : |2 * z * Real.exp (-z)| ≤ 2 * z := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]; nlinarith
    rw [show (1 - 2 * z) * Real.exp (-z) - 1 = (Real.exp (-z) - 1) - 2 * z * Real.exp (-z)
      by ring]
    exact (abs_sub _ _).trans (by linarith)
  have hsr : (s - r) ^ 2 ≤ (|h₁| + |h₂|) ^ 2 := by
    rw [← sq_abs (s - r)]
    exact sq_le_sq' (by linarith [abs_nonneg (s - r), abs_nonneg h₁, abs_nonneg h₂])
      ((abs_sub s r).trans (add_le_add (habs hs) (habs hr)))
  rw [hdiag, abs_mul, abs_of_nonneg (by positivity)]
  calc 2 * t * ‖u‖ ^ 2 * |(1 - 2 * (t * ‖u‖ ^ 2 * (s - r) ^ 2)) *
        Real.exp (-(t * ‖u‖ ^ 2 * (s - r) ^ 2)) - 1|
      ≤ 2 * t * ‖u‖ ^ 2 * (3 * (t * ‖u‖ ^ 2 * (s - r) ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 6 * t ^ 2 * ‖u‖ ^ 4 * (s - r) ^ 2 := by ring
    _ ≤ 6 * t ^ 2 * ‖u‖ ^ 4 * (|h₁| + |h₂|) ^ 2 := mul_le_mul_of_nonneg_left hsr (by positivity)

private lemma exists_gaussianDiffQuot_limit {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u : EuclideanSpace ℝ (Fin d)) :
    ∃ D : (gaussHK d ht).KolmogorovSpace,
      Tendsto (fun n : ℕ ↦ gaussDiffQuot ht x u (n + 1 : ℝ)⁻¹) atTop (𝓝 D) := by
  let h : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  let C : ℝ := 6 * t ^ 2 * ‖u‖ ^ 4
  have h1 : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend : Tendsto (fun N : ℕ ↦ 40 * C * (N + 1 : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (h1.pow 2).const_mul (40 * C)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hne : ∀ k, h k ≠ 0 := fun k ↦ inv_ne_zero (by positivity)
  have ha1 : ⟪gaussDiffQuot ht x u (h m), gaussDiffQuot ht x u (h m)⟫_ℝ - 2 * t * ‖u‖ ^ 2 ≤
      C * (|h m| + |h m|) ^ 2 :=
    (abs_le.mp (gaussianDiffQuot_cauchy_bound ht x u (hne m) (hne m))).2
  have ha2 : -(C * (|h m| + |h n|) ^ 2) ≤
      ⟪gaussDiffQuot ht x u (h m), gaussDiffQuot ht x u (h n)⟫_ℝ - 2 * t * ‖u‖ ^ 2 :=
    (abs_le.mp (gaussianDiffQuot_cauchy_bound ht x u (hne m) (hne n))).1
  have ha3 : ⟪gaussDiffQuot ht x u (h n), gaussDiffQuot ht x u (h n)⟫_ℝ - 2 * t * ‖u‖ ^ 2 ≤
      C * (|h n| + |h n|) ^ 2 :=
    (abs_le.mp (gaussianDiffQuot_cauchy_bound ht x u (hne n) (hne n))).2
  have hnorm_sq : ‖gaussDiffQuot ht x u (h m) - gaussDiffQuot ht x u (h n)‖ ^ 2 =
      (⟪gaussDiffQuot ht x u (h m), gaussDiffQuot ht x u (h m)⟫_ℝ - 2 * t * ‖u‖ ^ 2) -
      2 * (⟪gaussDiffQuot ht x u (h m), gaussDiffQuot ht x u (h n)⟫_ℝ - 2 * t * ‖u‖ ^ 2) +
      (⟪gaussDiffQuot ht x u (h n), gaussDiffQuot ht x u (h n)⟫_ℝ - 2 * t * ‖u‖ ^ 2) := by
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
  have hm_le : |h m| ≤ (N + 1 : ℝ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hn_le : |h n| ≤ (N + 1 : ℝ)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (by positivity))]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have h12 : (|h m| + |h m|) ^ 2 ≤ 4 * (|h m| + |h n|) ^ 2 := by
    nlinarith [abs_nonneg (h m), abs_nonneg (h n)]
  have h32 : (|h n| + |h n|) ^ 2 ≤ 4 * (|h m| + |h n|) ^ 2 := by
    nlinarith [abs_nonneg (h m), abs_nonneg (h n)]
  have hsq_le : ‖gaussDiffQuot ht x u (h m) - gaussDiffQuot ht x u (h n)‖ ^ 2 ≤
      40 * C * (N + 1 : ℝ)⁻¹ ^ 2 := calc
    ‖gaussDiffQuot ht x u (h m) - gaussDiffQuot ht x u (h n)‖ ^ 2
        ≤ C * (|h m| + |h m|) ^ 2 + 2 * (C * (|h m| + |h n|) ^ 2) + C * (|h n| + |h n|) ^ 2 := by
          linarith [hnorm_sq]
      _ ≤ 10 * C * (|h m| + |h n|) ^ 2 := by nlinarith [show (0 : ℝ) ≤ C by positivity]
      _ ≤ 10 * C * (2 * (N + 1 : ℝ)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _))
            ((add_le_add hm_le hn_le).trans_eq (two_mul _).symm) 2) (by positivity)
      _ = 40 * C * (N + 1 : ℝ)⁻¹ ^ 2 := by ring
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]; exact hsq_le.trans_lt hN

private noncomputable def gaussD {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u : EuclideanSpace ℝ (Fin d)) : (gaussHK d ht).KolmogorovSpace :=
  Classical.choose (exists_gaussianDiffQuot_limit ht x u)

private lemma tendsto_gaussD {d : ℕ} {t : ℝ} (ht : 0 < t) (x u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ gaussDiffQuot ht x u (n + 1 : ℝ)⁻¹) atTop (𝓝 (gaussD ht x u)) :=
  Classical.choose_spec (exists_gaussianDiffQuot_limit ht x u)

private lemma inner_gaussD {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y u w : EuclideanSpace ℝ (Fin d)) :
    ⟪gaussD ht x u, gaussD ht y w⟫_ℝ =
      (2 * t * ⟪u, w⟫_ℝ - 4 * t ^ 2 * ⟪x - y, u⟫_ℝ * ⟪x - y, w⟫_ℝ) *
        Real.exp (-t * ‖x - y‖ ^ 2) := by
  have hinner_t := (tendsto_gaussD ht x u).inner (𝕜 := ℝ) (tendsto_gaussD ht y w)
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (((n + 1 : ℝ)⁻¹) * ((n + 1 : ℝ)⁻¹))⁻¹ *
        ∫ s in (0 : ℝ)..((n + 1 : ℝ)⁻¹), ∫ r in (0 : ℝ)..((n + 1 : ℝ)⁻¹),
          gaussianKernG21 t x y u w s r)
      atTop (𝓝 (gaussianKernG21 t x y u w 0 0)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      ((continuous_gaussianKernG21 t x y u w).continuousAt (x := (0, 0))) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    have hn_lt : (n + 1 : ℝ)⁻¹ < δ :=
      (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1 :
        (N + 1 : ℝ) ≤ n + 1)).trans_lt (by simpa [one_div] using hN)
    have hM : ∀ s ∈ uIcc (0 : ℝ) (n + 1 : ℝ)⁻¹, ∀ r ∈ uIcc (0 : ℝ) (n + 1 : ℝ)⁻¹,
        |gaussianKernG21 t x y u w s r - gaussianKernG21 t x y u w 0 0| ≤ ε / 2 :=
      fun s hs r hr ↦ by
        have habs : ∀ {z : ℝ}, z ∈ uIcc (0 : ℝ) (n + 1 : ℝ)⁻¹ → |z| < δ := fun {z} hz ↦ by
          rw [Set.uIcc_of_le hn_pos.le, Set.mem_Icc] at hz
          rw [abs_of_nonneg hz.1]; exact hz.2.trans_lt hn_lt
        simpa [Real.dist_eq] using (hball (x := (s, r)) (by
          rw [Prod.dist_eq, dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
          exact max_lt (habs hs) (habs hr))).le
    rw [Real.dist_eq]
    exact (abs_inv_mul_doubleIntegral_sub_le (gaussianKernG21 t x y u w)
      (continuous_gaussianKernG21 t x y u w) hn_pos.ne' hn_pos.ne' hM).trans_lt
        (half_lt_self hε)
  simp_rw [gaussianDiffQuot_inner_eq ht x y u w _ _] at hinner_t
  simpa [gaussianKernG21, gaussianKernG, gaussianKernelQuad] using
    tendsto_nhds_unique hinner_t hlim_rhs

private lemma norm_sq_gaussD {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x u : EuclideanSpace ℝ (Fin d)) : ‖gaussD ht x u‖ ^ 2 = 2 * t * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gaussD]; simp

private lemma inner_feature_gaussD {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x y v : EuclideanSpace ℝ (Fin d)) :
    ⟪(gaussHK d ht).kolmogorovFeature y, gaussD ht x v⟫_ℝ =
      2 * t * ⟪y - x, v⟫_ℝ * Real.exp (-t * ‖y - x‖ ^ 2) := by
  have h1 := (tendsto_const_nhds (x := (gaussHK d ht).kolmogorovFeature y)).inner (𝕜 := ℝ)
    (tendsto_gaussD ht x v)
  let f : ℝ → ℝ := fun s ↦ Real.exp (-t * ‖y - (x + s • v)‖ ^ 2)
  have hq : HasDerivAt (fun s : ℝ ↦ ‖y - (x + s • v)‖ ^ 2) (-2 * ⟪y - x, v⟫_ℝ) 0 := by
    rw [show (fun s : ℝ ↦ ‖y - (x + s • v)‖ ^ 2) = fun s ↦
        ‖y - x‖ ^ 2 + (-2 * ⟪y - x, v⟫_ℝ) * s + ‖v‖ ^ 2 * s ^ 2 by
      ext s; rw [show y - (x + s • v) = (y - x) - s • v by abel, norm_sub_sq_real]
      simp only [real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring]
    refine (((hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul _)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul _)).congr_deriv (by simp only [id_eq]; ring)
  have hf : HasDerivAt f (2 * t * ⟪y - x, v⟫_ℝ * Real.exp (-t * ‖y - x‖ ^ 2)) 0 :=
    (hq.const_mul (-t)).exp.congr_deriv (by simp only [zero_smul, add_zero]; ring)
  have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
       Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
  have hcongr : (fun n : ℕ ↦ ⟪(gaussHK d ht).kolmogorovFeature y,
      gaussDiffQuot ht x v (n + 1 : ℝ)⁻¹⟫_ℝ) =
      (fun r : ℝ ↦ r⁻¹ • (f (0 + r) - f 0)) ∘ (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) := by
    ext n; simp only [Function.comp_apply, smul_eq_mul, gaussDiffQuot, real_inner_smul_right,
      inner_sub_right, (gaussHK d ht).inner_kolmogorovFeature, RadialBasis.gaussianKernel_def,
      zero_smul, add_zero, zero_add, f]
  rw [hcongr] at h1; exact tendsto_nhds_unique h1 (hf.tendsto_slope_zero.comp hinv)

private noncomputable def gaussDL {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (gaussHK d ht).KolmogorovSpace :=
  have hadd : ∀ u w, gaussD ht x (u + w) = gaussD ht x u + gaussD ht x w := fun u w ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, norm_add_sq_real,
      inner_add_right, norm_sq_gaussD, norm_sq_gaussD, norm_sq_gaussD,
      inner_gaussD, inner_gaussD, inner_gaussD]
    simp only [sub_self, inner_zero_left, mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
      Real.exp_zero, mul_one, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq]
    rw [norm_add_sq_real u w, real_inner_comm w u]; ring
  have hsmul : ∀ (c : ℝ) u, gaussD ht x (c • u) = c • gaussD ht x u := fun c u ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_gaussD, norm_sq_gaussD,
      inner_gaussD ht x x (c • u) u]
    simp only [sub_self, inner_zero_left, mul_zero, sub_zero, norm_zero, zero_pow two_ne_zero,
      Real.exp_zero, mul_one, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  LinearMap.mkContinuous { toFun := gaussD ht x, map_add' := hadd, map_smul' := hsmul }
    (Real.sqrt (2 * t)) fun u ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (by positivity)]
      exact (norm_sq_gaussD ht x u).le

private lemma hasFDerivAt_gaussFeature {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun z ↦ (gaussHK d ht).kolmogorovFeature z) (gaussDL ht x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hbd : ∀ v : EuclideanSpace ℝ (Fin d),
      ‖(gaussHK d ht).kolmogorovFeature (x + v) - (gaussHK d ht).kolmogorovFeature x -
        gaussDL ht x v‖ ≤ 2 * t * ‖v‖ ^ 2 := fun v ↦ by
    have hfd : ⟪(gaussHK d ht).kolmogorovFeature (x + v), gaussD ht x v⟫_ℝ =
        2 * t * ‖v‖ ^ 2 * Real.exp (-t * ‖v‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using inner_feature_gaussD ht x (x + v) v
    have hfx : ⟪(gaussHK d ht).kolmogorovFeature x, gaussD ht x v⟫_ℝ = 0 := by
      simpa using inner_feature_gaussD ht x x v
    have hsq : ‖(gaussHK d ht).kolmogorovFeature (x + v) - (gaussHK d ht).kolmogorovFeature x -
        gaussD ht x v‖ ^ 2 =
        2 * (1 + t * ‖v‖ ^ 2 - (1 + 2 * (t * ‖v‖ ^ 2)) * Real.exp (-t * ‖v‖ ^ 2)) := by
      have hxv : x + v - x = v := by abel
      rw [norm_sub_sq_real, norm_sub_sq_real, (gaussHK d ht).norm_kolmogorovFeature_sq,
        (gaussHK d ht).norm_kolmogorovFeature_sq, (gaussHK d ht).inner_kolmogorovFeature]
      simp only [RadialBasis.gaussianKernel_self, RadialBasis.gaussianKernel_def, hxv,
        inner_sub_left, hfd, hfx, norm_sq_gaussD ht x v, RCLike.re_to_real]; ring
    have hexp := Real.add_one_le_exp (-t * ‖v‖ ^ 2)
    have hmul : (1 + 2 * (t * ‖v‖ ^ 2)) * (1 - t * ‖v‖ ^ 2) ≤
        (1 + 2 * (t * ‖v‖ ^ 2)) * Real.exp (-t * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    change ‖(gaussHK d ht).kolmogorovFeature (x + v) - (gaussHK d ht).kolmogorovFeature x -
      gaussD ht x v‖ ^ 2 ≤ (2 * t * ‖v‖ ^ 2) ^ 2
    rw [hsq]; nlinarith
  have hlim : Tendsto (fun v : EuclideanSpace ℝ (Fin d) ↦ 2 * t * ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa using
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ 2 * t * ‖v‖).tendsto 0
  exact Asymptotics.isLittleO_iff.mpr fun ε hε ↦
    (hlim.eventually (Metric.ball_mem_nhds 0 hε)).mono fun v hv ↦ by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hv
      exact (hbd v).trans (calc 2 * t * ‖v‖ ^ 2 = (2 * t * ‖v‖) * ‖v‖ := by ring
        _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg v))

/-- The canonical Kolmogorov feature map of `RadialBasis.gaussianKernel t` (`0 < t`) on
`EuclideanSpace ℝ (Fin d)` is continuously differentiable (`ContDiff ℝ 1`). -/
theorem contDiff_gaussianKernelFeature (d : ℕ) {t : ℝ} (ht : 0 < t) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ hk.kolmogorovFeature x) := by
  change ContDiff ℝ 1 (fun x ↦ (gaussHK d ht).kolmogorovFeature x)
  have hcont : Continuous (gaussDL ht (d := d)) := by
    rw [Metric.continuous_iff]; intro x ε hε
    let C := Real.sqrt 12 * t
    have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr (by norm_num)) ht
    refine ⟨ε / (C + 1), by positivity, fun y hy ↦ ?_⟩
    have hnorm : ‖gaussDL ht y - gaussDL ht x‖ ≤ C * ‖y - x‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
      rw [sub_apply]
      have hsq : ‖gaussD ht y u - gaussD ht x u‖ ^ 2 =
          4 * t * ‖u‖ ^ 2 * (1 - Real.exp (-t * ‖y - x‖ ^ 2)) +
            8 * t ^ 2 * ⟪y - x, u⟫_ℝ ^ 2 * Real.exp (-t * ‖y - x‖ ^ 2) := by
        rw [norm_sub_sq_real, norm_sq_gaussD, norm_sq_gaussD, inner_gaussD ht y x u u]
        simp only [real_inner_self_eq_norm_sq]; ring
      have hexp1 : 1 - Real.exp (-t * ‖y - x‖ ^ 2) ≤ t * ‖y - x‖ ^ 2 := by
        linarith [Real.add_one_le_exp (-t * ‖y - x‖ ^ 2)]
      have hexp2 : Real.exp (-t * ‖y - x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
          (sq_nonneg _))
      have hcs : ⟪y - x, u⟫_ℝ ^ 2 ≤ ‖y - x‖ ^ 2 * ‖u‖ ^ 2 := by
        simpa [mul_pow] using (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _)
          (norm_nonneg _))).mpr (abs_real_inner_le_norm (y - x) u)
      have h12 : C ^ 2 = 12 * t ^ 2 := by
        simp only [C, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
      have hp1 := mul_le_mul_of_nonneg_left hexp1 (by positivity : 0 ≤ 4 * t * ‖u‖ ^ 2)
      have hp2 : 8 * t ^ 2 * ⟪y - x, u⟫_ℝ ^ 2 * Real.exp (-t * ‖y - x‖ ^ 2) ≤
          8 * t ^ 2 * ‖y - x‖ ^ 2 * ‖u‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans <| by
          rw [mul_one]; exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        change ‖gaussD ht y u - gaussD ht x u‖ ^ 2 ≤ _
        rw [hsq, mul_pow, mul_pow, h12]; linarith)
    rw [dist_eq_norm] at hy ⊢
    calc ‖gaussDL ht y - gaussDL ht x‖ ≤ C * ‖y - x‖ := hnorm
      _ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hy hC_pos
      _ ≤ ε := (show C * (ε / (C + 1)) = (C / (C + 1)) * ε by ring) ▸
          mul_le_of_le_one_left hε.le ((div_le_one (by linarith)).mpr (by linarith))
  rw [contDiff_one_iff_fderiv, show fderiv ℝ (fun z ↦ (gaussHK d ht).kolmogorovFeature z) =
    gaussDL ht from funext fun x ↦ (hasFDerivAt_gaussFeature ht x).fderiv]
  exact ⟨fun x ↦ (hasFDerivAt_gaussFeature ht x).differentiableAt, hcont⟩

/-- The partial derivatives of the Gaussian RBF Kolmogorov feature map satisfy
`‖∂_{x_i} Φ(x)‖^2 = 2 * t` identically. -/
theorem norm_fderiv_gaussianKernelFeature_basisFun (d : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    ‖fderiv ℝ (fun z ↦ hk.kolmogorovFeature z) x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 =
      2 * t := by
  change ‖fderiv ℝ (fun z ↦ (gaussHK d ht).kolmogorovFeature z) x
    (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 = 2 * t
  rw [(hasFDerivAt_gaussFeature ht x).fderiv]
  change ‖gaussD ht x (EuclideanSpace.basisFun (Fin d) ℝ i)‖ ^ 2 = 2 * t
  rw [← real_inner_self_eq_norm_sq, inner_gaussD]; simp

/-- **Assumption 2 witness**: the Gaussian RBF kernel `RadialBasis.gaussianKernel t` (`0 < t`) on
`EuclideanSpace ℝ (Fin d)` satisfies `IsKernelBoundedDeriv` with bound
`max 1 (Real.sqrt (2 * t * d))`. -/
theorem isKernelBoundedDeriv_gaussianKernel (d : ℕ) {t : ℝ} (ht : 0 < t) :
    let hk := RadialBasis.posSemidef_gaussianKernel (V := EuclideanSpace ℝ (Fin d)) ht
    let _ : RKHS ℝ hk.KolmogorovSpace (EuclideanSpace ℝ (Fin d)) ℝ := hk.rkhs
    IsKernelBoundedDeriv hk.KolmogorovSpace (max 1 (Real.sqrt (2 * t * d))) := by
  intro hk _
  rw [isKernelBoundedDeriv_def]
  have hker : (fun x : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun hk.KolmogorovSpace x 1) =
      fun x ↦ hk.kolmogorovFeature x := funext hk.rkhs_kerFun_one
  refine ⟨lt_of_lt_of_le one_pos (le_max_left _ _),
    by rw [hker]; exact contDiff_gaussianKernelFeature d ht, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hk.rkhs_kerFun_one]
    have hsq : ‖hk.kolmogorovFeature x‖ ^ 2 = 1 := by
      rw [hk.norm_kolmogorovFeature_sq, RCLike.re_to_real, RadialBasis.gaussianKernel_self]
    exact (le_of_eq (by nlinarith [norm_nonneg (hk.kolmogorovFeature x)] :
      ‖hk.kolmogorovFeature x‖ = 1)).trans (le_max_left _ _)
  · simp_rw [hker, norm_fderiv_gaussianKernelFeature_basisFun d ht x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (d : ℝ) * (2 * t) = Real.sqrt (2 * t * d) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ max 1 (Real.sqrt (2 * t * d)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2

end GaussianRBFWitness

/-! ### 1D Stein-Poincaré and Stein-LSI Witness (`steinPoincareKernel1D`) -/

section Stein1DWitness

/-- The 1D inverse-Mills-type Stein-Poincaré / Stein-LSI kernel for `stdGaussian1D`:
`k(x, y) = Φ(min (x 0) (y 0)) * (1 - Φ(max (x 0) (y 0))) / (π(x) * π(y))`. -/
noncomputable def steinPoincareKernel1D (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (stdGaussianCDF1D (min (x 0) (y 0)) * (1 - stdGaussianCDF1D (max (x 0) (y 0)))) /
    (stdGaussian1D x * stdGaussian1D y)

/-- Definitional unfolding of `steinPoincareKernel1D`. -/
theorem steinPoincareKernel1D_def (x y : EuclideanSpace ℝ (Fin 1)) :
    steinPoincareKernel1D x y =
      (stdGaussianCDF1D (min (x 0) (y 0)) * (1 - stdGaussianCDF1D (max (x 0) (y 0)))) /
        (stdGaussian1D x * stdGaussian1D y) := by rfl

private noncomputable def stdGaussKernel1D (z w : ℝ) : ℝ :=
  stdGaussianCDF1D (min z w) * (1 - stdGaussianCDF1D (max z w))

private noncomputable def stdGaussBridge1D (x z : ℝ) : ℝ :=
  stdGaussianCDF1D z - if x < z then 1 else 0

private lemma stdGaussianCDF1D_pos (x : ℝ) : 0 < stdGaussianCDF1D x := by
  rw [stdGaussianCDF1D_def]; exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero x

private lemma stdGaussianCDF1D_lt_one (x : ℝ) : stdGaussianCDF1D x < 1 := by
  rw [stdGaussianCDF1D_def]; exact TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x

private lemma continuous_stdGaussianCDF1D : Continuous stdGaussianCDF1D :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_stdGaussianCDF1D x).continuousAt

private lemma continuous_gaussianPDF01 : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t).continuousAt

private lemma stdGaussKernel1D_pos (z w : ℝ) : 0 < stdGaussKernel1D z w :=
  mul_pos (stdGaussianCDF1D_pos _) (sub_pos.mpr (stdGaussianCDF1D_lt_one _))

private lemma stdGaussKernel1D_symm (z w : ℝ) : stdGaussKernel1D z w = stdGaussKernel1D w z := by
  simp only [stdGaussKernel1D, min_comm, max_comm]

private lemma measurable_stdGaussBridge1D :
    Measurable (fun p : ℝ × ℝ ↦ stdGaussBridge1D p.1 p.2) :=
  (continuous_stdGaussianCDF1D.comp continuous_snd).measurable.sub
    (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const)

private lemma integrable_mul_of_integrable_abs {h : ℝ → ℝ}
    (hh : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|))
    (hc : Continuous h) : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * h t) :=
  hh.mono (continuous_gaussianPDF01.measurable.mul hc.measurable).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t), abs_abs])

private lemma boundary_limit_atBot_eq_zero {h : ℝ → ℝ} {L : ℝ}
    (hint : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|))
    (hlim : Tendsto (fun a ↦ stdGaussianCDF1D a * h a) atBot (𝓝 L)) : L = 0 := by
  by_contra hL
  let c : ℝ := |L| / 2; have hc : 0 < c := by positivity
  obtain ⟨A, hA⟩ := eventually_atBot.mp <|
    (hlim.eventually (Metric.closedBall_mem_nhds L hc)).mono fun a ha ↦ by
      rw [Real.dist_eq] at ha
      have htri := abs_sub_abs_le_abs_sub L (stdGaussianCDF1D a * h a)
      rw [abs_sub_comm] at htri
      have hc2 : |L| = 2 * c := by dsimp [c]; ring
      have hpos : c ≤ |stdGaussianCDF1D a * h a| := by linarith
      simpa [abs_mul, abs_of_pos (stdGaussianCDF1D_pos a)] using hpos
  let I : ℝ := ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|
  have hlog_bot : Tendsto (fun x ↦ Real.log (stdGaussianCDF1D x)) atBot atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [funext stdGaussianCDF1D_def] using ProbabilityTheory.tendsto_cdf_atBot _,
       Eventually.of_forall stdGaussianCDF1D_pos⟩)
  obtain ⟨R₀, hR₀⟩ := eventually_atBot.mp
    (hlog_bot.eventually (eventually_lt_atBot (Real.log (stdGaussianCDF1D A) - I / c)))
  let R := min R₀ (A - 1)
  have hRA : R < A := (min_le_right R₀ (A - 1)).trans_lt (by linarith)
  have hcont : Continuous
      (fun s ↦ ProbabilityTheory.gaussianPDFReal 0 1 s / stdGaussianCDF1D s) :=
    continuous_gaussianPDF01.div continuous_stdGaussianCDF1D fun s ↦ (stdGaussianCDF1D_pos s).ne'
  have hint_log : ∫ t in R..A, ProbabilityTheory.gaussianPDFReal 0 1 t / stdGaussianCDF1D t =
      Real.log (stdGaussianCDF1D A) - Real.log (stdGaussianCDF1D R) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hasDerivAt_stdGaussianCDF1D t).log (stdGaussianCDF1D_pos t).ne')
      (hcont.intervalIntegrable R A)
  have hlt1 :
      I < c * ∫ t in R..A, ProbabilityTheory.gaussianPDFReal 0 1 t / stdGaussianCDF1D t := by
    rw [hint_log]; exact (div_lt_iff₀' hc).mp (by linarith [hR₀ R (min_le_left R₀ (A - 1))])
  have hle2 : c * ∫ t in R..A, ProbabilityTheory.gaussianPDFReal 0 1 t / stdGaussianCDF1D t ≤
      ∫ t in R..A, ProbabilityTheory.gaussianPDFReal 0 1 t * |h t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hRA.le ((hcont.intervalIntegrable R A).const_mul c)
      hint.intervalIntegrable fun t ht ↦ ?_
    calc c * (ProbabilityTheory.gaussianPDFReal 0 1 t / stdGaussianCDF1D t)
        = ProbabilityTheory.gaussianPDFReal 0 1 t * (c / stdGaussianCDF1D t) := by ring
      _ ≤ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t| := mul_le_mul_of_nonneg_left
          ((div_le_iff₀' (stdGaussianCDF1D_pos t)).mpr (hA t ht.2))
          (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t)
  have hle3 : ∫ t in R..A, ProbabilityTheory.gaussianPDFReal 0 1 t * |h t| ≤ I := by
    rw [intervalIntegral.integral_of_le hRA.le]
    exact setIntegral_le_integral hint (ae_of_all _ fun t ↦
      mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t) (abs_nonneg _))
  linarith

private lemma boundary_limit_atTop_eq_zero {h : ℝ → ℝ} {L : ℝ}
    (hint : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|))
    (hlim : Tendsto (fun b ↦ (1 - stdGaussianCDF1D b) * h b) atTop (𝓝 L)) : L = 0 :=
  boundary_limit_atBot_eq_zero (h := fun t ↦ h (-t))
    (hint.comp_neg.congr (ae_of_all _ fun t ↦ by
      simp [TauCeti.Probability.gaussianPDFReal_zero_neg]))
    ((hlim.comp tendsto_neg_atBot_atTop).congr fun a ↦ by
      simp [stdGaussianCDF1D_def, TauCeti.Probability.cdf_gaussianReal_zero_one_neg])

private lemma integral_piecewise_gaussianPDF {z w : ℝ} (hzw : z ≤ w) (ψ : ℝ → ℝ) (c₁ c₂ c₃ : ℝ)
    (h₁ : ∀ x ∈ Iio z, ψ x = c₁ * ProbabilityTheory.gaussianPDFReal 0 1 x)
    (h₂ : ∀ x ∈ Ico z w, ψ x = c₂ * ProbabilityTheory.gaussianPDFReal 0 1 x)
    (h₃ : ∀ x ∈ Ici w, ψ x = c₃ * ProbabilityTheory.gaussianPDFReal 0 1 x) :
    Integrable ψ ∧ ∫ x, ψ x = c₁ * stdGaussianCDF1D z +
      c₂ * (stdGaussianCDF1D w - stdGaussianCDF1D z) + c₃ * (1 - stdGaussianCDF1D w) := by
  have hint_phi := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hi₁ : IntegrableOn ψ (Iio z) :=
    (hint_phi.const_mul c₁).integrableOn.congr_fun (fun x hx ↦ (h₁ x hx).symm) measurableSet_Iio
  have hi₂ : IntegrableOn ψ (Ico z w) :=
    (hint_phi.const_mul c₂).integrableOn.congr_fun (fun x hx ↦ (h₂ x hx).symm) measurableSet_Ico
  have hi₃ : IntegrableOn ψ (Ici w) :=
    (hint_phi.const_mul c₃).integrableOn.congr_fun (fun x hx ↦ (h₃ x hx).symm) measurableSet_Ici
  have huniv : Iio z ∪ Ico z w ∪ Ici w = univ := by
    ext x; simp only [mem_union, mem_Iio, mem_Ico, mem_Ici, mem_univ, iff_true]
    rcases lt_or_ge x z with h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_or_ge x w with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr h'
  refine ⟨by rw [← integrableOn_univ, ← huniv]; exact (hi₁.union hi₂).union hi₃, ?_⟩
  have hIio : ∫ x in Iio z, ProbabilityTheory.gaussianPDFReal 0 1 x = stdGaussianCDF1D z := by
    rw [← integral_Iic_eq_integral_Iio,
      TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero z]
    simpa [stdGaussianCDF1D_def] using (TauCeti.Probability.cdf_gaussianReal_zero_one z).symm
  have hIco : ∫ x in Ico z w, ProbabilityTheory.gaussianPDFReal 0 1 x =
      stdGaussianCDF1D w - stdGaussianCDF1D z := by
    rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le hzw]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_stdGaussianCDF1D t) (continuous_gaussianPDF01.intervalIntegrable z w)
  have hIci : ∫ x in Ici w, ProbabilityTheory.gaussianPDFReal 0 1 x = 1 - stdGaussianCDF1D w := by
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
      TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w]
    simpa [stdGaussianCDF1D_def] using TauCeti.Probability.cdf_gaussianReal_zero_one_neg w
  have hd12 : Disjoint (Iio z) (Ico z w) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_le_of_gt h1 h2.1
  have hd123 : Disjoint (Iio z ∪ Ico z w) (Ici w) := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases h1 with h1 | h1
    · exact not_le_of_gt (lt_of_lt_of_le h1 hzw) h2
    · exact not_le_of_gt h1.2 h2
  rw [← setIntegral_univ, ← huniv, setIntegral_union hd123 measurableSet_Ici (hi₁.union hi₂) hi₃,
    setIntegral_union hd12 measurableSet_Ico hi₁ hi₂, setIntegral_congr_fun measurableSet_Iio h₁,
    integral_const_mul, hIio, setIntegral_congr_fun measurableSet_Ico h₂, integral_const_mul,
    hIco, setIntegral_congr_fun measurableSet_Ici h₃, integral_const_mul, hIci]

private lemma integral_gaussianPDF_abs_bridge_le (z w : ℝ) :
    Integrable (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x *
      |stdGaussBridge1D x z| * |stdGaussBridge1D x w|) ∧
    ∫ x, ProbabilityTheory.gaussianPDFReal 0 1 x *
      |stdGaussBridge1D x z| * |stdGaussBridge1D x w| ≤ 3 * stdGaussKernel1D z w := by
  wlog hzw : z ≤ w generalizing z w
  · have h := this w z (le_of_not_ge hzw)
    exact ⟨h.1.congr (ae_of_all _ fun x ↦ by ring),
      by simpa [stdGaussKernel1D_symm z w, mul_comm, mul_left_comm, mul_assoc] using h.2⟩
  have hp : ∀ a : ℝ, |stdGaussianCDF1D a| = stdGaussianCDF1D a := fun a ↦
    abs_of_pos (stdGaussianCDF1D_pos a)
  have hq : ∀ a : ℝ, |stdGaussianCDF1D a - 1| = 1 - stdGaussianCDF1D a := fun a ↦ by
    rw [abs_of_neg (sub_neg.mpr (stdGaussianCDF1D_lt_one a))]; ring
  have ⟨hi, heq⟩ := integral_piecewise_gaussianPDF hzw
    (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x *
      |stdGaussBridge1D x z| * |stdGaussBridge1D x w|)
    ((1 - stdGaussianCDF1D z) * (1 - stdGaussianCDF1D w))
    (stdGaussianCDF1D z * (1 - stdGaussianCDF1D w)) (stdGaussianCDF1D z * stdGaussianCDF1D w)
    (fun x hx ↦ by
      have hxz : x < z := hx
      simp [stdGaussBridge1D, hxz, hxz.trans_le hzw, hq]; ring)
    (fun x hx ↦ by
      have hzx : z ≤ x := hx.1; have hxw : x < w := hx.2
      simp [stdGaussBridge1D, not_lt.mpr hzx, hxw, hp, hq]; ring)
    (fun x hx ↦ by
      have hwx : w ≤ x := hx
      simp [stdGaussBridge1D, not_lt.mpr (hzw.trans hwx), not_lt.mpr hwx, hp]; ring)
  refine ⟨hi, ?_⟩
  rw [heq, show stdGaussKernel1D z w = stdGaussianCDF1D z * (1 - stdGaussianCDF1D w) by
    simp [stdGaussKernel1D, min_eq_left hzw, max_eq_right hzw]]
  have hKz := stdGaussianCDF1D_pos z; have hKw := sub_pos.mpr (stdGaussianCDF1D_lt_one w)
  have h1 : 1 - stdGaussianCDF1D z ≤ 1 := by linarith [stdGaussianCDF1D_pos z]
  have h2 : stdGaussianCDF1D w - stdGaussianCDF1D z ≤ 1 := by
    linarith [stdGaussianCDF1D_lt_one w, stdGaussianCDF1D_pos z]
  have h3 : stdGaussianCDF1D w ≤ 1 := (stdGaussianCDF1D_lt_one w).le
  nlinarith [mul_pos hKz hKw]

private lemma integral_gaussianPDF_bridge_eq (z w : ℝ) :
    ∫ x, ProbabilityTheory.gaussianPDFReal 0 1 x *
      stdGaussBridge1D x z * stdGaussBridge1D x w = stdGaussKernel1D z w := by
  wlog hzw : z ≤ w generalizing z w
  · simpa [stdGaussKernel1D_symm z w, mul_comm, mul_left_comm, mul_assoc] using
      this w z (le_of_not_ge hzw)
  have ⟨_, heq⟩ := integral_piecewise_gaussianPDF hzw
    (fun x ↦ ProbabilityTheory.gaussianPDFReal 0 1 x *
      stdGaussBridge1D x z * stdGaussBridge1D x w)
    ((stdGaussianCDF1D z - 1) * (stdGaussianCDF1D w - 1))
    (stdGaussianCDF1D z * (stdGaussianCDF1D w - 1)) (stdGaussianCDF1D z * stdGaussianCDF1D w)
    (fun x hx ↦ by
      have hxz : x < z := hx
      simp [stdGaussBridge1D, hxz, hxz.trans_le hzw]; ring)
    (fun x hx ↦ by
      have hzx : z ≤ x := hx.1; have hxw : x < w := hx.2
      simp [stdGaussBridge1D, not_lt.mpr hzx, hxw]; ring)
    (fun x hx ↦ by
      have hwx : w ≤ x := hx
      simp [stdGaussBridge1D, not_lt.mpr (hzw.trans hwx), not_lt.mpr hwx]; ring)
  rw [heq]; simp only [stdGaussKernel1D, min_eq_left hzw, max_eq_right hzw]; ring

private lemma integrable_stdGaussBridge_mul_deriv {h : ℝ → ℝ} (hcont_d : Continuous (deriv h))
    {w₀ : ℝ} (hw₀_int : Integrable (fun z ↦ stdGaussKernel1D z w₀ * deriv h z)) (x : ℝ) :
    Integrable (fun z ↦ stdGaussBridge1D x z * deriv h z) := by
  let a := min x w₀; let b := max x w₀
  let M := max (1 - stdGaussianCDF1D w₀)⁻¹ (stdGaussianCDF1D w₀)⁻¹
  have hM : 0 ≤ M := le_max_of_le_right (inv_nonneg.mpr (stdGaussianCDF1D_pos w₀).le)
  have hdom : Integrable (fun z ↦ M * |stdGaussKernel1D z w₀ * deriv h z| +
      (Icc a b).indicator (fun z ↦ |deriv h z|) z) :=
    (hw₀_int.abs.const_mul M).add
      (hcont_d.abs.integrableOn_Icc.integrable_indicator measurableSet_Icc)
  refine hdom.mono ((measurable_stdGaussBridge1D.comp
    (measurable_const.prodMk measurable_id)).mul hcont_d.measurable).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hBd : |stdGaussBridge1D x z| ≤
      M * stdGaussKernel1D z w₀ + (Icc a b).indicator (fun _ ↦ (1 : ℝ)) z := by
    have hind_nn := Set.indicator_nonneg (s := Icc a b) (fun _ _ ↦ (zero_le_one : (0 : ℝ) ≤ 1)) z
    rcases lt_or_ge z a with hza | hza
    · have hzx := hza.trans_le (min_le_left x w₀); have hzw := hza.trans_le (min_le_right x w₀)
      have h1m : 0 < 1 - stdGaussianCDF1D w₀ := sub_pos.mpr (stdGaussianCDF1D_lt_one w₀)
      have hle : stdGaussianCDF1D z ≤ M * stdGaussKernel1D z w₀ := by
        rw [show stdGaussKernel1D z w₀ = stdGaussianCDF1D z * (1 - stdGaussianCDF1D w₀) by
          simp [stdGaussKernel1D, min_eq_left hzw.le, max_eq_right hzw.le]]
        calc stdGaussianCDF1D z = (1 - stdGaussianCDF1D w₀)⁻¹ *
              (stdGaussianCDF1D z * (1 - stdGaussianCDF1D w₀)) := by field_simp [h1m.ne']
          _ ≤ M * _ := mul_le_mul_of_nonneg_right (le_max_left _ _)
              (mul_nonneg (stdGaussianCDF1D_pos z).le h1m.le)
      rw [show |stdGaussBridge1D x z| = stdGaussianCDF1D z by
        simp [stdGaussBridge1D, hzx.not_gt, abs_of_pos (stdGaussianCDF1D_pos z)]]; linarith
    · rcases lt_or_ge b z with hbz | hzb
      · have hxz := (le_max_left x w₀).trans_lt hbz; have hwz := (le_max_right x w₀).trans_lt hbz
        have hΦ := stdGaussianCDF1D_pos w₀
        have hle : 1 - stdGaussianCDF1D z ≤ M * stdGaussKernel1D z w₀ := by
          rw [show stdGaussKernel1D z w₀ = stdGaussianCDF1D w₀ * (1 - stdGaussianCDF1D z) by
            simp [stdGaussKernel1D, min_eq_right hwz.le, max_eq_left hwz.le]]
          calc 1 - stdGaussianCDF1D z = (stdGaussianCDF1D w₀)⁻¹ *
                (stdGaussianCDF1D w₀ * (1 - stdGaussianCDF1D z)) := by field_simp [hΦ.ne']
            _ ≤ M * _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
                (mul_nonneg hΦ.le (sub_nonneg.mpr (stdGaussianCDF1D_lt_one z).le))
        rw [show |stdGaussBridge1D x z| = 1 - stdGaussianCDF1D z by
          simp only [stdGaussBridge1D, hxz, ↓reduceIte]
          rw [abs_of_neg (sub_neg.mpr (stdGaussianCDF1D_lt_one z))]; ring]; linarith
      · have hB1 : |stdGaussBridge1D x z| ≤ 1 := by
          simp only [stdGaussBridge1D]; split_ifs
          · rw [abs_le]
            constructor <;> linarith [stdGaussianCDF1D_pos z, stdGaussianCDF1D_lt_one z]
          · simpa [sub_zero, abs_of_pos (stdGaussianCDF1D_pos z)] using
              (stdGaussianCDF1D_lt_one z).le
        calc |stdGaussBridge1D x z| ≤ 1 := hB1
          _ ≤ M * stdGaussKernel1D z w₀ + 1 := by
              linarith [mul_nonneg hM (stdGaussKernel1D_pos z w₀).le]
          _ = M * stdGaussKernel1D z w₀ + (Icc a b).indicator (fun _ ↦ (1 : ℝ)) z := by
              simp [show z ∈ Icc a b from ⟨hza, hzb⟩]
  rw [Real.norm_eq_abs, abs_mul]
  refine ((mul_le_mul_of_nonneg_right hBd (abs_nonneg (deriv h z))).trans_eq ?_)
  have hnn : 0 ≤ M * |stdGaussKernel1D z w₀ * deriv h z| +
      (Icc a b).indicator (fun z ↦ |deriv h z|) z := add_nonneg (mul_nonneg hM (abs_nonneg _))
    (Set.indicator_nonneg (s := Icc a b) (fun _ _ ↦ abs_nonneg (deriv h _)) z)
  rw [add_mul, mul_assoc, Real.norm_of_nonneg hnn, abs_mul,
    abs_of_pos (stdGaussKernel1D_pos z w₀)]
  by_cases hz : z ∈ Icc a b <;> simp [hz]

private lemma integral_sq_mul_gaussianPDF_eq_stein1D {h : ℝ → ℝ}
    (hh_diff : ContDiff ℝ 1 h)
    (hh_abs_int : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|))
    (hh_mean : ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t * h t = 0)
    (hh_prod_int : Integrable (fun p : ℝ × ℝ ↦ stdGaussKernel1D p.1 p.2 *
      deriv h p.1 * deriv h p.2)) :
    Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * h t ^ 2) ∧
    ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t * h t ^ 2 =
      ∫ z, ∫ w, stdGaussKernel1D z w * deriv h z * deriv h w := by
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  have hint_phih := integrable_mul_of_integrable_abs hh_abs_int hh_diff.continuous
  by_cases hzero : ∀ w : ℝ, deriv h w = 0
  · have hconst : ∀ t : ℝ, h t = h 0 := fun t ↦
      is_const_of_deriv_eq_zero (hh_diff.differentiable one_ne_zero) hzero t 0
    have h0 : h 0 = 0 := by
      have hm := hh_mean; simp_rw [hconst, integral_mul_const] at hm
      have hphi1 : ∫ t, φ t = 1 := by
        simpa [φ] using (integral_euc1_eq stdGaussian1D).symm.trans
          isSmoothProbDensity_stdGaussian1D.integral_eq_one
      rw [hphi1, one_mul] at hm; exact hm
    simp [fun t ↦ (hconst t).trans h0, hzero]
  · push Not at hzero; obtain ⟨w₁, hw₁⟩ := hzero
    have hcont_d : Continuous (deriv h) := hh_diff.continuous_deriv le_rfl
    have hpos_vol : 0 < volume {w : ℝ | deriv h w ≠ 0} :=
      (isOpen_ne.preimage hcont_d).measure_pos volume ⟨w₁, hw₁⟩
    have hae_w := ((MeasureTheory.integrable_prod_iff' hh_prod_int.aestronglyMeasurable).1
      hh_prod_int).1
    dsimp only at hae_w
    have hex_w₀ : ∃ w₀ : ℝ, deriv h w₀ ≠ 0 ∧
        Integrable (fun z ↦ stdGaussKernel1D z w₀ * deriv h z * deriv h w₀) := by
      by_contra hnone; push Not at hnone; rw [ae_iff] at hae_w
      exact hpos_vol.ne' (measure_mono_null (fun w hw ↦ hnone w hw) hae_w)
    obtain ⟨w₀, hw₀_ne, hw₀_int⟩ := hex_w₀
    have hbridge_int := integrable_stdGaussBridge_mul_deriv hcont_d
      (by simpa [mul_div_cancel_right₀ _ hw₀_ne] using hw₀_int.div_const (deriv h w₀))
    have hrep : ∀ x : ℝ, h x = ∫ z, stdGaussBridge1D x z * deriv h z := fun x ↦ by
      have hibp1 : ∀ a ≤ x, ∫ z in a..x, stdGaussianCDF1D z * deriv h z =
          stdGaussianCDF1D x * h x - stdGaussianCDF1D a * h a - ∫ z in a..x, φ z * h z :=
        fun a _ ↦ intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun z _ ↦ hasDerivAt_stdGaussianCDF1D z)
          (fun z _ ↦ (hh_diff.differentiable one_ne_zero z).hasDerivAt)
          (continuous_gaussianPDF01.intervalIntegrable a x) (hcont_d.intervalIntegrable a x)
      have hibp2 : ∀ b, x ≤ b → ∫ z in x..b, (stdGaussianCDF1D z - 1) * deriv h z =
          (stdGaussianCDF1D b - 1) * h b - (stdGaussianCDF1D x - 1) * h x -
            ∫ z in x..b, φ z * h z :=
        fun b _ ↦ intervalIntegral.integral_mul_deriv_eq_deriv_mul
          (fun z _ ↦ (hasDerivAt_stdGaussianCDF1D z).sub_const 1)
          (fun z _ ↦ (hh_diff.differentiable one_ne_zero z).hasDerivAt)
          (continuous_gaussianPDF01.intervalIntegrable x b) (hcont_d.intervalIntegrable x b)
      have hleft_lim : Tendsto (fun a : ℝ ↦ stdGaussianCDF1D a * h a) atBot
          (𝓝 (stdGaussianCDF1D x * h x - (∫ z in Iic x, stdGaussBridge1D x z * deriv h z) -
            ∫ z in Iic x, φ z * h z)) := by
        refine Tendsto.congr' (eventually_atBot.mpr ⟨x, fun a hax ↦ ?_⟩)
          (((tendsto_const_nhds (x := stdGaussianCDF1D x * h x)).sub
            (intervalIntegral_tendsto_integral_Iic x (hbridge_int x).integrableOn tendsto_id)).sub
            (intervalIntegral_tendsto_integral_Iic x hint_phih.integrableOn tendsto_id))
        dsimp only; simp only [id_eq]
        rw [show ∫ z in a..x, stdGaussBridge1D x z * deriv h z =
            ∫ z in a..x, stdGaussianCDF1D z * deriv h z by
          rw [intervalIntegral.integral_of_le hax, intervalIntegral.integral_of_le hax]
          exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
            simp [stdGaussBridge1D, not_lt.mpr hz.2]]
        rw [hibp1 a hax]; ring
      have hright_lim : Tendsto (fun b : ℝ ↦ (1 - stdGaussianCDF1D b) * h b) atTop
          (𝓝 ((1 - stdGaussianCDF1D x) * h x - (∫ z in Ioi x, stdGaussBridge1D x z * deriv h z) -
            ∫ z in Ioi x, φ z * h z)) := by
        refine Tendsto.congr' (eventually_atTop.mpr ⟨x, fun b hxb ↦ ?_⟩)
          (((tendsto_const_nhds (x := (1 - stdGaussianCDF1D x) * h x)).sub
            (intervalIntegral_tendsto_integral_Ioi x (hbridge_int x).integrableOn tendsto_id)).sub
            (intervalIntegral_tendsto_integral_Ioi x hint_phih.integrableOn tendsto_id))
        dsimp only; simp only [id_eq]
        rw [show ∫ z in x..b, stdGaussBridge1D x z * deriv h z =
            ∫ z in x..b, (stdGaussianCDF1D z - 1) * deriv h z by
          rw [intervalIntegral.integral_of_le hxb, intervalIntegral.integral_of_le hxb]
          exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦
            by simp [stdGaussBridge1D, hz.1]]
        rw [hibp2 b hxb]; ring
      have hL1 := boundary_limit_atBot_eq_zero hh_abs_int hleft_lim
      have hL2 := boundary_limit_atTop_eq_zero hh_abs_int hright_lim
      have hsplit_b : (∫ z in Iic x, stdGaussBridge1D x z * deriv h z) +
          ∫ z in Ioi x, stdGaussBridge1D x z * deriv h z =
          ∫ z, stdGaussBridge1D x z * deriv h z := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hbridge_int x).integrableOn (hbridge_int x).integrableOn,
          Iic_union_Ioi, setIntegral_univ]
      have hsplit_p : (∫ z in Iic x, φ z * h z) + ∫ z in Ioi x, φ z * h z = ∫ z, φ z * h z := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hint_phih.integrableOn hint_phih.integrableOn, Iic_union_Ioi, setIntegral_univ]
      change ∫ t, φ t * h t = 0 at hh_mean
      linear_combination hL1 + hL2 + hsplit_b + hsplit_p + hh_mean
    let F : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
      φ q.1 * stdGaussBridge1D q.1 q.2.1 * stdGaussBridge1D q.1 q.2.2 *
        deriv h q.2.1 * deriv h q.2.2
    have hF_meas : Measurable F :=
      (((((continuous_gaussianPDF01.measurable.comp measurable_fst).mul
        (measurable_stdGaussBridge1D.comp (measurable_fst.prodMk
          (measurable_fst.comp measurable_snd)))).mul
        (measurable_stdGaussBridge1D.comp (measurable_fst.prodMk
          (measurable_snd.comp measurable_snd)))).mul
        (hcont_d.measurable.comp (measurable_fst.comp measurable_snd))).mul
        (hcont_d.measurable.comp (measurable_snd.comp measurable_snd)))
    have hF_int : Integrable F (volume.prod (volume.prod volume)) := by
      refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
      change ∫⁻ q : ℝ × (ℝ × ℝ), ‖F q‖ₑ ∂(volume.prod (volume.prod volume)) < ⊤
      rw [lintegral_prod_symm (fun q ↦ ‖F q‖ₑ) hF_meas.eNorm.aemeasurable]
      have hinner_le : ∀ p : ℝ × ℝ, ∫⁻ x : ℝ, ‖F (x, p)‖ₑ ≤
          ENNReal.ofReal 3 * ‖stdGaussKernel1D p.1 p.2 * deriv h p.1 * deriv h p.2‖ₑ := fun p ↦ by
        have hm_x : Measurable (fun x : ℝ ↦ ENNReal.ofReal
            (φ x * |stdGaussBridge1D x p.1| * |stdGaussBridge1D x p.2|)) :=
          ((continuous_gaussianPDF01.measurable.mul (continuous_abs.measurable.comp
            (measurable_stdGaussBridge1D.comp (measurable_id.prodMk measurable_const)))).mul
            (continuous_abs.measurable.comp (measurable_stdGaussBridge1D.comp
              (measurable_id.prodMk measurable_const)))).ennreal_ofReal
        have hbd := integral_gaussianPDF_abs_bridge_le p.1 p.2
        rw [show (fun x : ℝ ↦ ‖F (x, p)‖ₑ) = fun x ↦
            ENNReal.ofReal (φ x * |stdGaussBridge1D x p.1| * |stdGaussBridge1D x p.2|) *
              ENNReal.ofReal (|deriv h p.1| * |deriv h p.2|) by
          ext x; have hnn := ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
          rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [F]
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hnn]; ring,
          lintegral_mul_const _ hm_x, (ofReal_integral_eq_lintegral_ofReal hbd.1
            (ae_of_all _ fun x ↦ mul_nonneg (mul_nonneg
              (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x) (abs_nonneg _))
              (abs_nonneg _))).symm]
        calc ENNReal.ofReal (∫ x, φ x * |stdGaussBridge1D x p.1| * |stdGaussBridge1D x p.2|) *
              ENNReal.ofReal (|deriv h p.1| * |deriv h p.2|)
            ≤ ENNReal.ofReal (3 * stdGaussKernel1D p.1 p.2) *
                ENNReal.ofReal (|deriv h p.1| * |deriv h p.2|) :=
                mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hbd.2) zero_le
          _ = ENNReal.ofReal 3 * ‖stdGaussKernel1D p.1 p.2 * deriv h p.1 * deriv h p.2‖ₑ := by
              rw [← ENNReal.ofReal_mul (mul_pos (by norm_num) (stdGaussKernel1D_pos p.1 p.2)).le,
                ← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by norm_num),
                abs_mul, abs_mul, abs_of_pos (stdGaussKernel1D_pos p.1 p.2)]
              congr 1; ring
      calc ∫⁻ p : ℝ × ℝ, ∫⁻ x : ℝ, ‖F (x, p)‖ₑ
          ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal 3 *
              ‖stdGaussKernel1D p.1 p.2 * deriv h p.1 * deriv h p.2‖ₑ := lintegral_mono hinner_le
        _ = ENNReal.ofReal 3 * ∫⁻ p : ℝ × ℝ,
              ‖stdGaussKernel1D p.1 p.2 * deriv h p.1 * deriv h p.2‖ₑ :=
            lintegral_const_mul' (ENNReal.ofReal 3) _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_prod_int.hasFiniteIntegral
    have hF_slice : ∀ x : ℝ, ∫ p : ℝ × ℝ, F (x, p) = φ x * h x ^ 2 := fun x ↦ by
      rw [show (fun p : ℝ × ℝ ↦ F (x, p)) = fun p ↦ φ x *
          ((stdGaussBridge1D x p.1 * deriv h p.1) * (stdGaussBridge1D x p.2 * deriv h p.2)) by
          ext p; simp only [F]; ring,
        integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
        integral_prod_mul (fun z ↦ stdGaussBridge1D x z * deriv h z)
          (fun z ↦ stdGaussBridge1D x z * deriv h z),
        ← hrep x, sq]
    refine ⟨hF_int.integral_prod_left.congr (ae_of_all _ hF_slice), ?_⟩
    calc ∫ x : ℝ, φ x * h x ^ 2 = ∫ x : ℝ, ∫ p : ℝ × ℝ, F (x, p) := by simp_rw [hF_slice]
      _ = ∫ q : ℝ × (ℝ × ℝ), F q ∂(volume.prod (volume.prod volume)) :=
          (integral_prod F hF_int).symm
      _ = ∫ p : ℝ × ℝ, ∫ x : ℝ, F (x, p) := integral_prod_symm F hF_int
      _ = ∫ p : ℝ × ℝ, stdGaussKernel1D p.1 p.2 * deriv h p.1 * deriv h p.2 :=
          integral_congr_ae (ae_of_all _ fun p ↦ by
            dsimp only
            rw [show (fun x ↦ F (x, p)) = fun x ↦ (φ x * stdGaussBridge1D x p.1 *
              stdGaussBridge1D x p.2) * (deriv h p.1 * deriv h p.2) by ext x; simp only [F]; ring,
              integral_mul_const, integral_gaussianPDF_bridge_eq]; ring)
      _ = ∫ z, ∫ w, stdGaussKernel1D z w * deriv h z * deriv h w := integral_prod _ hh_prod_int

private lemma lintegral_densityMeasure_euc1 {q : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hq : Measurable q) (f : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂(densityMeasure q) =
      ∫⁻ t : ℝ, ENNReal.ofReal (q (lineToEuc t)) * f (lineToEuc t) := by
  rw [densityMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ hq.ennreal_ofReal.aemeasurable hf.aemeasurable]
  have h : ∫⁻ x, ((fun x ↦ ENNReal.ofReal (q x)) * f) x ∂volume =
      ∫⁻ t : ℝ, ENNReal.ofReal (q (euc1MeasEquiv.symm t)) * f (euc1MeasEquiv.symm t) := by
    simp only [Pi.mul_apply]
    exact (measurePreserving_euc1MeasEquiv.symm.lintegral_comp (hq.ennreal_ofReal.mul hf)).symm
  exact h

private lemma integrable_prod_densityMeasure_euc1_to_real
    {q : EuclideanSpace ℝ (Fin 1) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hF_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ F p.1 p.2))
    (hF_int : Integrable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ F p.1 p.2)
      ((densityMeasure q).prod (densityMeasure q))) :
    Integrable (fun p : ℝ × ℝ ↦
      q (lineToEuc p.1) * q (lineToEuc p.2) * F (lineToEuc p.1) (lineToEuc p.2))
      (volume.prod volume) := by
  have : SigmaFinite (densityMeasure q) := sigmaFinite_densityMeasure q
  let G : ℝ × ℝ → ℝ := fun p ↦
    q (lineToEuc p.1) * q (lineToEuc p.2) * F (lineToEuc p.1) (lineToEuc p.2)
  have hG_meas : Measurable G :=
    (((hq_meas.comp continuous_lineToEuc.measurable).comp measurable_fst).mul
      ((hq_meas.comp continuous_lineToEuc.measurable).comp measurable_snd)).mul
      (hF_meas.comp (continuous_lineToEuc.measurable.prodMap continuous_lineToEuc.measurable))
  refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
  change ∫⁻ p : ℝ × ℝ, ‖G p‖ₑ ∂(volume.prod volume) < ⊤
  rw [lintegral_prod _ hG_meas.eNorm.aemeasurable]
  have hinner : ∀ s : ℝ, ∫⁻ t : ℝ, ‖G (s, t)‖ₑ =
      ENNReal.ofReal (q (lineToEuc s)) *
        ∫⁻ y : EuclideanSpace ℝ (Fin 1), ‖F (lineToEuc s) y‖ₑ ∂(densityMeasure q) := fun s ↦ by
    have heq : (fun t : ℝ ↦ ‖G (s, t)‖ₑ) = fun t ↦ ENNReal.ofReal (q (lineToEuc s)) *
        (ENNReal.ofReal (q (lineToEuc t)) * ‖F (lineToEuc s) (lineToEuc t)‖ₑ) := by
      ext t
      simp only [G, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hq_nn _), mul_assoc]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_densityMeasure_euc1 hq_meas
      (fun y ↦ ‖F (lineToEuc s) y‖ₑ)
      (hF_meas.comp (measurable_const.prodMk measurable_id)).eNorm]
  simp_rw [hinner]
  rw [← lintegral_densityMeasure_euc1 hq_meas
      (fun x ↦ ∫⁻ y : EuclideanSpace ℝ (Fin 1), ‖F x y‖ₑ ∂(densityMeasure q))
      (Measurable.lintegral_prod_right' hF_meas.eNorm),
    ← lintegral_prod _ hF_int.aestronglyMeasurable.eNorm]
  exact hF_int.hasFiniteIntegral

private lemma integral_integral_densityMeasure_euc1
    {q : EuclideanSpace ℝ (Fin 1) → ℝ} (hq_meas : Measurable q) (hq_nn : ∀ x, 0 ≤ q x)
    (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ x, ∫ y, F x y ∂(densityMeasure q) ∂(densityMeasure q) =
      ∫ s : ℝ, ∫ t : ℝ, q (lineToEuc s) * q (lineToEuc t) * F (lineToEuc s) (lineToEuc t) := by
  rw [integral_densityMeasure hq_meas hq_nn, integral_euc1_eq]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_); dsimp only
  rw [smul_eq_mul, integral_densityMeasure hq_meas hq_nn, integral_euc1_eq, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [smul_eq_mul, mul_assoc])

private lemma continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) := by
  rw [show gradient f = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f from
    funext fun x ↦ (InnerProductSpace.toDual ℝ E).injective (by simp [toDual_gradient])]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma continuous_steinPoincareKernel1D :
    Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      steinPoincareKernel1D p.1 p.2) := by
  unfold steinPoincareKernel1D
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  exact ((continuous_stdGaussianCDF1D.comp ((hp0.comp continuous_fst).min
    (hp0.comp continuous_snd))).mul (continuous_const.sub (continuous_stdGaussianCDF1D.comp
    ((hp0.comp continuous_fst).max (hp0.comp continuous_snd))))).div
    ((isSmoothProbDensity_stdGaussian1D.continuous.comp continuous_fst).mul
      (isSmoothProbDensity_stdGaussian1D.continuous.comp continuous_snd))
    fun p ↦ (mul_pos (stdGaussian1D_pos p.1) (stdGaussian1D_pos p.2)).ne'

/-- **1D Stein-Poincaré witness**: `stdGaussian1D` satisfies `SteinPoincare` with constant `1`
for `steinPoincareKernel1D`. -/
theorem steinPoincare_stdGaussian1D :
    SteinPoincare steinPoincareKernel1D stdGaussian1D 1 := by
  rw [steinPoincare_def]
  refine ⟨one_pos, fun g hg ↦ ?_⟩
  rw [isSteinPoincareTest_def] at hg; rcases hg with ⟨hg_diff, hg_sq, hg_mean, hg_prod⟩
  have hpi := isSmoothProbDensity_stdGaussian1D
  have : IsProbabilityMeasure (densityMeasure stdGaussian1D) := hpi.isProbabilityMeasure
  let h : ℝ → ℝ := fun t ↦ g (lineToEuc t)
  have hh_diff : ContDiff ℝ 1 h := hg_diff.comp (contDiff_lineToEuc 1)
  have hg_l1 : Integrable g (densityMeasure stdGaussian1D) :=
    ((memLp_two_iff_integrable_sq hg_diff.continuous.aestronglyMeasurable).mpr hg_sq).integrable
      one_le_two
  have hh_abs_int : Integrable (fun t ↦ ProbabilityTheory.gaussianPDFReal 0 1 t * |h t|) := by
    have h1 := ((integrable_densityMeasure_iff hpi.measurable
      (fun x ↦ (hpi.pos x).le)).1 hg_l1).abs
    rw [integrable_euc1_iff] at h1
    exact h1.congr (ae_of_all _ fun t ↦ by
      simp [smul_eq_mul, abs_mul,
        abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 t), h])
  have hh_mean : ∫ t, ProbabilityTheory.gaussianPDFReal 0 1 t * h t = 0 := by
    rw [integral_densityMeasure hpi.measurable (fun x ↦ (hpi.pos x).le),
      integral_euc1_eq] at hg_mean
    simpa [smul_eq_mul, h] using hg_mean
  have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      steinPoincareKernel1D p.1 p.2 * ⟪gradient g p.1, gradient g p.2⟫_ℝ) :=
    continuous_steinPoincareKernel1D.measurable.mul
      ((continuous_gradient_of_contDiff hg_diff).comp continuous_fst |>.inner
        ((continuous_gradient_of_contDiff hg_diff).comp continuous_snd)).measurable
  have hprod_1d := integrable_prod_densityMeasure_euc1_to_real hpi.measurable
    (fun x ↦ (hpi.pos x).le)
    (fun x y ↦ steinPoincareKernel1D x y * ⟪gradient g x, gradient g y⟫_ℝ) hF_meas hg_prod
  have heq_integrand : ∀ s t : ℝ,
      stdGaussian1D (lineToEuc s) * stdGaussian1D (lineToEuc t) *
        (steinPoincareKernel1D (lineToEuc s) (lineToEuc t) *
          ⟪gradient g (lineToEuc s), gradient g (lineToEuc t)⟫_ℝ) =
      stdGaussKernel1D s t * deriv h s * deriv h t := fun s t ↦ by
    have hsp := stdGaussian1D_pos (lineToEuc s); have htp := stdGaussian1D_pos (lineToEuc t)
    rw [inner_gradient_lineToEuc (hg_diff.differentiable one_ne_zero) s t,
      steinPoincareKernel1D_def]
    simp only [lineToEuc_apply, stdGaussKernel1D, h]; field_simp [hsp.ne', htp.ne']
  have hcore := (integral_sq_mul_gaussianPDF_eq_stein1D hh_diff hh_abs_int hh_mean
    (hprod_1d.congr (ae_of_all _ fun p ↦ heq_integrand p.1 p.2))).2
  rw [integral_densityMeasure hpi.measurable (fun x ↦ (hpi.pos x).le), integral_euc1_eq]
  rw [integral_integral_densityMeasure_euc1 hpi.measurable (fun x ↦ (hpi.pos x).le)]
  simp_rw [heq_integrand]
  simpa [smul_eq_mul, h, one_div, inv_one, one_mul] using hcore.le

/-- **1D Stein-LSI witness**: `stdGaussian1D` satisfies `SteinLogSobolev` with constant `1 / 2`
for `steinPoincareKernel1D`. -/
theorem steinLogSobolev_stdGaussian1D :
    SteinLogSobolev steinPoincareKernel1D stdGaussian1D (1 / 2) := by
  rw [steinLogSobolev_def]
  refine ⟨by norm_num, fun ρ hreg ↦ ?_⟩
  rw [isSteinRegular_def] at hreg; rcases hreg with ⟨hρ, -, hlogInt, hprodInt⟩
  have hpi := isSmoothProbDensity_stdGaussian1D
  have : IsProbabilityMeasure (densityMeasure ρ) := hρ.isProbabilityMeasure
  let φ : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  let ρ₁ : ℝ → ℝ := fun t ↦ ρ (lineToEuc t); let h : ℝ → ℝ := fun t ↦ ρ₁ t / φ t - 1
  have hφ_pos : ∀ t : ℝ, 0 < φ t := fun t ↦ by simpa [φ] using stdGaussian1D_pos (lineToEuc t)
  have hφ_c1 : ContDiff ℝ 1 φ := by
    rw [show φ = fun t ↦ stdGaussian1D (lineToEuc t) by ext t; simp [φ]]
    exact hpi.contDiff.comp (contDiff_lineToEuc 1)
  have hh_diff : ContDiff ℝ 1 h :=
    ((hρ.contDiff.comp (contDiff_lineToEuc 1)).div hφ_c1 fun t ↦ (hφ_pos t).ne').sub
      contDiff_const
  have hint_ρ₁ : Integrable ρ₁ := by simpa [ρ₁] using (integrable_euc1_iff ρ).mp hρ.integrable
  have hint_φ : Integrable φ := ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hh_abs_int : Integrable (fun t ↦ φ t * |h t|) :=
    (hint_ρ₁.add hint_φ).mono (continuous_gaussianPDF01.measurable.mul
      (continuous_abs.measurable.comp hh_diff.continuous.measurable)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hφ_pos t).le (abs_nonneg _)),
          ← abs_of_pos (hφ_pos t), ← abs_mul,
          show φ t * h t = ρ₁ t - φ t by simp only [h]; field_simp [(hφ_pos t).ne']]
        exact (abs_sub _ _).trans_eq (by rw [abs_of_pos (hρ.pos (lineToEuc t)),
          abs_of_pos (hφ_pos t), Real.norm_eq_abs, Pi.add_apply,
          abs_of_pos (add_pos (hρ.pos (lineToEuc t)) (hφ_pos t))]))
  have hh_int := integrable_mul_of_integrable_abs hh_abs_int hh_diff.continuous
  have hh_mean : ∫ t, φ t * h t = 0 := by
    rw [show (fun t ↦ φ t * h t) = fun t ↦ ρ₁ t - φ t by
        ext t; simp only [h]; field_simp [(hφ_pos t).ne'],
      integral_sub hint_ρ₁ hint_φ, (integral_euc1_eq ρ).symm.trans hρ.integral_eq_one,
      ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero, sub_self]
  have hratio_c1 : ContDiff ℝ 1 (fun y ↦ Real.log (ρ y / stdGaussian1D y)) :=
    (hρ.contDiff.div hpi.contDiff fun y ↦ (stdGaussian1D_pos y).ne').log
      fun y ↦ (div_pos (hρ.pos y) (stdGaussian1D_pos y)).ne'
  have hF_meas : Measurable (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
      steinPoincareKernel1D p.1 p.2 * ⟪logRatioGrad ρ stdGaussian1D p.1,
        logRatioGrad ρ stdGaussian1D p.2⟫_ℝ) := by
    rw [show logRatioGrad ρ stdGaussian1D = gradient (fun y ↦ Real.log (ρ y / stdGaussian1D y))
      from funext (logRatioGrad_def ρ stdGaussian1D)]
    exact continuous_steinPoincareKernel1D.measurable.mul
      (((continuous_gradient_of_contDiff hratio_c1).comp continuous_fst).inner
        ((continuous_gradient_of_contDiff hratio_c1).comp continuous_snd)).measurable
  have hprod_1d := integrable_prod_densityMeasure_euc1_to_real hρ.measurable
    (fun x ↦ (hρ.pos x).le)
    (fun x y ↦ steinPoincareKernel1D x y * ⟪logRatioGrad ρ stdGaussian1D x,
      logRatioGrad ρ stdGaussian1D y⟫_ℝ) hF_meas hprodInt
  have hlog_deriv : ∀ t : ℝ,
      deriv (fun s ↦ Real.log (ρ (lineToEuc s) / stdGaussian1D (lineToEuc s))) t =
        (φ t / ρ₁ t) * deriv h t := fun t ↦ by
    have hpos_h1 : 0 < h t + 1 := by
      rw [show h t + 1 = ρ₁ t / φ t by simp [h]]; exact div_pos (hρ.pos (lineToEuc t)) (hφ_pos t)
    have hd := ((hh_diff.differentiable one_ne_zero t).hasDerivAt.add_const 1).log hpos_h1.ne'
    rw [show (fun s ↦ Real.log (ρ (lineToEuc s) / stdGaussian1D (lineToEuc s))) =
      fun s ↦ Real.log (h s + 1) by ext s; simp [h, ρ₁, φ, stdGaussian1D_apply], hd.deriv,
      show h t + 1 = ρ₁ t / φ t by simp [h]]
    field_simp [(hφ_pos t).ne', (hρ.pos (lineToEuc t)).ne']
  have heq_integrand : ∀ s t : ℝ,
      ρ (lineToEuc s) * ρ (lineToEuc t) *
        (steinPoincareKernel1D (lineToEuc s) (lineToEuc t) *
          ⟪logRatioGrad ρ stdGaussian1D (lineToEuc s),
            logRatioGrad ρ stdGaussian1D (lineToEuc t)⟫_ℝ) =
      stdGaussKernel1D s t * deriv h s * deriv h t := fun s t ↦ by
    have hsp : ρ₁ s ≠ 0 := (hρ.pos (lineToEuc s)).ne'
    have htp : ρ₁ t ≠ 0 := (hρ.pos (lineToEuc t)).ne'
    have hfps := (hφ_pos s).ne'; have hfpt := (hφ_pos t).ne'
    simp only [logRatioGrad_def, steinPoincareKernel1D_def, lineToEuc_apply, stdGaussKernel1D]
    rw [inner_gradient_lineToEuc (hratio_c1.differentiable one_ne_zero) s t, hlog_deriv s,
      hlog_deriv t]
    change ρ₁ s * ρ₁ t * ((stdGaussianCDF1D (min s t) * (1 - stdGaussianCDF1D (max s t))) /
      (φ s * φ t) * ((φ s / ρ₁ s * deriv h s) * (φ t / ρ₁ t * deriv h t))) = _
    field_simp [hsp, htp, hfps, hfpt]
  have hcore := integral_sq_mul_gaussianPDF_eq_stein1D hh_diff hh_abs_int hh_mean
    (hprod_1d.congr (ae_of_all _ fun p ↦ heq_integrand p.1 p.2))
  have hstein_eq :
      steinFisherInfo steinPoincareKernel1D ρ stdGaussian1D = ∫ t, φ t * h t ^ 2 := by
    rw [steinFisherInfo_def, integral_integral_densityMeasure_euc1 hρ.measurable
      (fun x ↦ (hρ.pos x).le)]
    simp_rw [heq_integrand]; exact hcore.2.symm
  have hkl_ne_top :
      InformationTheory.klDiv (densityMeasure ρ) (densityMeasure stdGaussian1D) ≠ ⊤ := by
    refine InformationTheory.klDiv_ne_top
      (densityMeasure_ac_of_pos hpi.measurable stdGaussian1D_pos)
      (by rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
          refine hlogInt.congr ?_
          filter_upwards
            [llr_densityMeasure hρ.measurable hpi.measurable hρ.pos stdGaussian1D_pos]
            with x hx; simp [hx, smul_eq_mul, mul_comm])
  have hkl_le :
      (InformationTheory.klDiv (densityMeasure ρ) (densityMeasure stdGaussian1D)).toReal ≤
      steinFisherInfo steinPoincareKernel1D ρ stdGaussian1D := by
    rw [klDiv_densityMeasure_eq hρ hpi, integral_euc1_eq, hstein_eq]
    have hpt_le : ∀ t : ℝ, Real.log (ρ₁ t / φ t) * ρ₁ t ≤ φ t * h t ^ 2 + φ t * h t := fun t ↦ by
      have hlog_le : Real.log (ρ₁ t / φ t) ≤ h t := by
        simpa [h] using Real.log_le_sub_one_of_pos (div_pos (hρ.pos (lineToEuc t)) (hφ_pos t))
      have hρ_eq : ρ₁ t = φ t * (h t + 1) := by simp [h]; field_simp [(hφ_pos t).ne']
      calc Real.log (ρ₁ t / φ t) * ρ₁ t ≤ h t * ρ₁ t :=
            mul_le_mul_of_nonneg_right hlog_le (hρ.pos (lineToEuc t)).le
        _ = φ t * h t ^ 2 + φ t * h t := by rw [hρ_eq]; ring
    calc ∫ t, Real.log (ρ₁ t / φ t) * ρ₁ t ≤ ∫ t, (φ t * h t ^ 2 + φ t * h t) :=
          integral_mono ((integrable_euc1_iff _).mp hlogInt) (hcore.1.add hh_int) hpt_le
      _ = (∫ t, φ t * h t ^ 2) + ∫ t, φ t * h t := integral_add hcore.1 hh_int
      _ = ∫ t, φ t * h t ^ 2 := by rw [hh_mean, add_zero]
  rw [← ENNReal.ofReal_toReal hkl_ne_top, show (1 / (2 * (1 / 2 : ℝ))) = 1 by norm_num, one_mul]
  exact ENNReal.ofReal_le_ofReal hkl_le

end Stein1DWitness

end Papers.arxiv_2210_00462
