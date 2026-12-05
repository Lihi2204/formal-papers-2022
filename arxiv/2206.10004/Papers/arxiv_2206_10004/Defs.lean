module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.PDE.HeatKernel.Derivatives

/-!
# Gaussian Kernels, Heat Equation Identities, and Hypergraph Configuration Spaces

This module provides the analytical kernel machinery and product-of-simplices geometric setup used
to analyze multilinear counting forms in subsets of the unit cube.

## Main declarations

- **Unit Gaussian, rescaling, partial derivatives, and Laplacian**:
  `unitGaussian`, `rescaledKernel`, `unitGaussianPartial`, `unitGaussianLaplacian`,
  `unitGaussian_pos`, `unitGaussian_neg`, `unitGaussian_eq_prod`, `integrable_unitGaussian`,
  `integral_unitGaussian`, `rescaledKernel_nonneg`, `rescaledKernel_mul`,
  `integrable_rescaledKernel`, `integral_rescaledKernel`,
  `integral_rescaledKernel_unitGaussian`, `unitGaussianPartial_neg`,
  `integrable_unitGaussianPartial`, `unitGaussianLaplacian_neg`,
  `integrable_unitGaussianLaplacian`.
- **Product-space Gaussian factorization and the heat equation**:
  `prodRescaledGaussian`, `prodRescaledGaussianLaplacian`,
  `hasDerivAt_rescaledKernel_unitGaussian`, `hasDerivAt_prodRescaledGaussian`.
- **Fourier transforms and convolution identities**:
  `fourier_unitGaussian`, `fourier_unitGaussianPartial`, `fourier_unitGaussianLaplacian`,
  `fourier_rescaledKernel_real`, `rescaledKernel_unitGaussianLaplacian_eq_sum_conv`,
  `neg_half_rescaledKernel_unitGaussianLaplacian_eq_sum_conv`.
- **Gaussian superposition and convolution decay bounds**:
  `rpow_neg_add_one_le_integral_rescaledKernel`,
  `abs_integral_rescaledKernel_conv_le_superposition`,
  `exists_bound_abs_unitGaussianPartial_mul_rpow`,
  `exists_bound_abs_unitGaussian_mul_rpow`.
- **Hypergraph and unit cube configuration spaces**:
  `TargetSpace`, `unitCubeProd`, `ConfigSpace`, `HypergraphIndex`, `simplexProj`, `totalDim`,
  `kappaCount`, `varrhoSum`.

## Source correspondence

- `main.tex`:
  `HypergraphIndex`, `TargetSpace`, `ConfigSpace`, `simplexProj`, `unitGaussian`,
  `rescaledKernel`, `totalDim`, `kappaCount`, `varrhoSum`.
- `\label{laplaciansplit}`: `prodRescaledGaussian`, `prodRescaledGaussianLaplacian`.
- `\label{heateqn}`: `hasDerivAt_rescaledKernel_unitGaussian`,
  `hasDerivAt_prodRescaledGaussian`.
- `\label{gkh}`: `rescaledKernel_unitGaussianLaplacian_eq_sum_conv`.
- `\label{estmeasure}`, `\label{guassianineq}`:
  `rpow_neg_add_one_le_integral_rescaledKernel`,
  `abs_integral_rescaledKernel_conv_le_superposition`.
- `\label{khhconv}`: `neg_half_rescaledKernel_unitGaussianLaplacian_eq_sum_conv`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set
open scoped FourierTransform RealInnerProductSpace Convolution ContDiff

/-! ### Unit Gaussian, Rescaled Kernel, Partial Derivatives, and Laplacian -/

section GaussianKernel

/-- The standard `L¹`-normalized Gaussian `x ↦ exp (-π ‖x‖²)` on `ℝᵈ`. -/
def unitGaussian (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-Real.pi * ‖x‖ ^ 2)

/-- Definitional unfolding of `MeasureTheory.unitGaussian`. -/
lemma unitGaussian_def (d : ℕ) :
    unitGaussian d = fun x ↦ Real.exp (-Real.pi * ‖x‖ ^ 2) := rfl

/-- Evaluation formula for `MeasureTheory.unitGaussian`. -/
@[grind =]
lemma unitGaussian_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussian d x = Real.exp (-Real.pi * ‖x‖ ^ 2) := rfl

/-- The `L¹`-normalized rescaling `x ↦ t ^ (-d) * φ (t⁻¹ • x)` of a function `φ` on `ℝᵈ`. -/
def rescaledKernel (d : ℕ) (t : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  t ^ (-(d : ℝ)) * φ (t⁻¹ • x)

/-- Definitional unfolding of `MeasureTheory.rescaledKernel`. -/
lemma rescaledKernel_def (d : ℕ) (t : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    rescaledKernel d t φ = fun x ↦ t ^ (-(d : ℝ)) * φ (t⁻¹ • x) := rfl

/-- Evaluation formula for `MeasureTheory.rescaledKernel`. -/
@[grind =]
lemma rescaledKernel_apply {d : ℕ} (t : ℝ) (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel d t φ x = t ^ (-(d : ℝ)) * φ (t⁻¹ • x) := rfl

/-- The `m`-th partial derivative `x ↦ -2π x_m exp (-π ‖x‖²)` of `unitGaussian d`. -/
def unitGaussianPartial (d : ℕ) (m : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -2 * Real.pi * x m * unitGaussian d x

/-- Definitional unfolding of `MeasureTheory.unitGaussianPartial`. -/
lemma unitGaussianPartial_def (d : ℕ) (m : Fin d) :
    unitGaussianPartial d m = fun x ↦ -2 * Real.pi * x m * unitGaussian d x := rfl

/-- Evaluation formula for `MeasureTheory.unitGaussianPartial`. -/
@[grind =]
lemma unitGaussianPartial_apply {d : ℕ} (m : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussianPartial d m x = -2 * Real.pi * x m * unitGaussian d x := rfl

/-- The Laplacian `x ↦ (-2π d + 4π² ‖x‖²) exp (-π ‖x‖²)` of `unitGaussian d`. -/
def unitGaussianLaplacian (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (-2 * Real.pi * (d : ℝ) + 4 * Real.pi ^ 2 * ‖x‖ ^ 2) * unitGaussian d x

/-- Definitional unfolding of `MeasureTheory.unitGaussianLaplacian`. -/
lemma unitGaussianLaplacian_def (d : ℕ) :
    unitGaussianLaplacian d =
      fun x ↦ (-2 * Real.pi * (d : ℝ) + 4 * Real.pi ^ 2 * ‖x‖ ^ 2) * unitGaussian d x := rfl

/-- Evaluation formula for `MeasureTheory.unitGaussianLaplacian`. -/
@[grind =]
lemma unitGaussianLaplacian_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussianLaplacian d x =
      (-2 * Real.pi * (d : ℝ) + 4 * Real.pi ^ 2 * ‖x‖ ^ 2) * unitGaussian d x := rfl

private lemma unitGaussian_eq_heatKernel (d : ℕ) :
    unitGaussian d = (TauCeti.heatKernel (4 * Real.pi)⁻¹ : EuclideanSpace ℝ (Fin d) → ℝ) := by
  ext x
  rw [unitGaussian_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have h1 : 4 * Real.pi * (4 * Real.pi)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have h2 : -‖x‖ ^ 2 / (4 * (4 * Real.pi)⁻¹) = -Real.pi * ‖x‖ ^ 2 := by field_simp
  rw [h1, h2, Real.one_rpow, one_mul]

private lemma exists_one_add_norm_pow_mul_unitGaussian_le (d k : ℕ) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), (1 + ‖x‖) ^ k * unitGaussian d x ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (t := (4 * Real.pi)⁻¹) (by positivity) k
  let B : ℝ := (4 * Real.pi * (2 * (4 * Real.pi)⁻¹)) ^ (-(d : ℝ) / 2)
  refine ⟨C * B, by positivity, fun x ↦ ?_⟩
  have hle := TauCeti.heatKernel_le (E := EuclideanSpace ℝ (Fin d))
    (t := 2 * (4 * Real.pi)⁻¹) (by positivity) x
  rw [finrank_euclideanSpace_fin] at hle
  rw [unitGaussian_eq_heatKernel]
  exact (hC x).trans (mul_le_mul_of_nonneg_left hle hC0.le)

/-- The unit Gaussian is strictly positive everywhere. -/
theorem unitGaussian_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 < unitGaussian d x := by
  rw [unitGaussian_apply]
  exact Real.exp_pos _

/-- The unit Gaussian is nonnegative everywhere. -/
theorem unitGaussian_nonneg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ unitGaussian d x :=
  (unitGaussian_pos x).le

/-- The unit Gaussian is bounded above by `1`. -/
theorem unitGaussian_le_one {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : unitGaussian d x ≤ 1 := by
  rw [unitGaussian_apply, Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, sq_nonneg ‖x‖]

/-- The unit Gaussian is an even function. -/
@[simp]
theorem unitGaussian_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussian d (-x) = unitGaussian d x := by
  simp [unitGaussian_apply]

/-- The unit Gaussian factors as a product of one-dimensional Gaussians over coordinates. -/
theorem unitGaussian_eq_prod {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussian d x = ∏ j : Fin d, Real.exp (-Real.pi * (x j) ^ 2) := by
  rw [unitGaussian_apply, EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, Finset.mul_sum, ← Real.exp_sum]

/-- The unit Gaussian is continuous. -/
theorem continuous_unitGaussian (d : ℕ) : Continuous (unitGaussian d) := by
  rw [unitGaussian_def]
  fun_prop

/-- The unit Gaussian is smooth. -/
theorem contDiff_unitGaussian (d : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (unitGaussian d) := by
  rw [unitGaussian_eq_heatKernel]
  exact TauCeti.contDiff_heatKernel (4 * Real.pi)⁻¹

/-- The unit Gaussian is integrable on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_unitGaussian (d : ℕ) : Integrable (unitGaussian d) := by
  rw [unitGaussian_eq_heatKernel]
  exact TauCeti.integrable_heatKernel (by positivity)

/-- The unit Gaussian has total integral `1` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem integral_unitGaussian (d : ℕ) : ∫ x : EuclideanSpace ℝ (Fin d), unitGaussian d x = 1 := by
  rw [unitGaussian_eq_heatKernel]
  exact TauCeti.integral_heatKernel (by positivity)

/-- Rescaling at scale `1` leaves any function unchanged. -/
@[simp]
theorem rescaledKernel_one {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : rescaledKernel d 1 φ x = φ x := by
  simp [rescaledKernel_apply]

/-- Rescaling preserves nonnegativity when the scale parameter is nonnegative. -/
theorem rescaledKernel_nonneg {d : ℕ} {t : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ht : 0 ≤ t) (hφ : ∀ y, 0 ≤ φ y) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ rescaledKernel d t φ x := by
  rw [rescaledKernel_apply]
  exact mul_nonneg (Real.rpow_nonneg ht _) (hφ _)

/-- Rescaling preserves strict positivity when the scale parameter is strictly positive. -/
theorem rescaledKernel_pos {d : ℕ} {t : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (ht : 0 < t) (hφ : ∀ y, 0 < φ y) (x : EuclideanSpace ℝ (Fin d)) :
    0 < rescaledKernel d t φ x := by
  rw [rescaledKernel_apply]
  exact mul_pos (Real.rpow_pos_of_pos ht _) (hφ _)

/-- Nested rescaling composes by multiplication of nonnegative scale factors. -/
theorem rescaledKernel_mul {d : ℕ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel d (s * t) φ x = rescaledKernel d s (rescaledKernel d t φ) x := by
  simp [rescaledKernel_apply, Real.mul_rpow hs ht, mul_assoc, smul_smul, mul_inv_rev,
    mul_comm t⁻¹ s⁻¹]

/-- Rescaling preserves integrability for every scale parameter `t`. -/
theorem integrable_rescaledKernel {d : ℕ} (t : ℝ) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Integrable φ) : Integrable (rescaledKernel d t φ) := by
  rw [rescaledKernel_def]
  rcases eq_or_ne t 0 with rfl | ht
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_mul, inv_zero, zero_smul]
      have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
        rw [volume_euclideanSpace_eq_dirac]
        infer_instance
      exact integrable_const _
    · have h0 : (0 : ℝ) ^ (-(d : ℝ)) = 0 :=
        Real.zero_rpow (neg_ne_zero.2 (Nat.cast_ne_zero.2 hd.ne'))
      simp [h0]
  · exact (hφ.comp_smul (inv_ne_zero ht)).const_mul _

/-- For `0 < t`, the `L¹`-normalized rescaling preserves the total integral. -/
theorem integral_rescaledKernel {d : ℕ} {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, rescaledKernel d t φ x = ∫ x, φ x := by
  simp_rw [rescaledKernel_apply, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg _ _ ht.le, finrank_euclideanSpace_fin]
  rw [smul_eq_mul, ← mul_assoc, ← Real.rpow_natCast, Real.rpow_neg ht.le,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos ht _).ne', one_mul]

/-- For `0 < t`, the rescaled unit Gaussian has total integral `1`. -/
@[simp]
theorem integral_rescaledKernel_unitGaussian {d : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), rescaledKernel d t (unitGaussian d) x = 1 := by
  rw [integral_rescaledKernel ht, integral_unitGaussian]

/-- Each partial derivative of the unit Gaussian is an odd function. -/
@[simp]
theorem unitGaussianPartial_neg {d : ℕ} (m : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussianPartial d m (-x) = -unitGaussianPartial d m x := by
  simp only [unitGaussianPartial_apply, PiLp.neg_apply, unitGaussian_neg]
  ring

/-- The Laplacian of the unit Gaussian is an even function. -/
@[simp]
theorem unitGaussianLaplacian_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    unitGaussianLaplacian d (-x) = unitGaussianLaplacian d x := by
  simp [unitGaussianLaplacian_apply]

/-- Each partial derivative of the unit Gaussian is continuous. -/
theorem continuous_unitGaussianPartial (d : ℕ) (m : Fin d) :
    Continuous (unitGaussianPartial d m) := by
  rw [unitGaussianPartial_def]
  exact (continuous_const.mul (PiLp.continuous_apply 2 _ m)).mul (continuous_unitGaussian d)

/-- The Laplacian of the unit Gaussian is continuous. -/
theorem continuous_unitGaussianLaplacian (d : ℕ) :
    Continuous (unitGaussianLaplacian d) := by
  rw [unitGaussianLaplacian_def]
  exact (continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).mul
    (continuous_unitGaussian d)

/-- Each partial derivative of the unit Gaussian is integrable. -/
theorem integrable_unitGaussianPartial (d : ℕ) (m : Fin d) :
    Integrable (unitGaussianPartial d m) := by
  obtain ⟨C, -, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (t := (4 * Real.pi)⁻¹) (by positivity) 1
  refine ((TauCeti.integrable_heatKernel (t := 2 * (4 * Real.pi)⁻¹)
      (by positivity)).const_mul (2 * Real.pi * C)).mono'
    (continuous_unitGaussianPartial d m).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [unitGaussianPartial_apply, Real.norm_eq_abs, abs_mul, abs_mul,
    show |-2 * Real.pi| = 2 * Real.pi by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring,
    abs_of_pos (unitGaussian_pos x), unitGaussian_eq_heatKernel]
  have hxm : |x m| ≤ (1 + ‖x‖) ^ 1 := by
    rw [pow_one]
    exact (PiLp.norm_apply_le x m).trans (by linarith)
  calc 2 * Real.pi * |x m| * TauCeti.heatKernel (4 * Real.pi)⁻¹ x
      ≤ 2 * Real.pi * ((1 + ‖x‖) ^ 1 * TauCeti.heatKernel (4 * Real.pi)⁻¹ x) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hxm (TauCeti.heatKernel_pos (by positivity) x).le)
          (by positivity)
    _ ≤ 2 * Real.pi * (C * TauCeti.heatKernel (2 * (4 * Real.pi)⁻¹) x) :=
        mul_le_mul_of_nonneg_left (hC x) (by positivity)
    _ = 2 * Real.pi * C * TauCeti.heatKernel (2 * (4 * Real.pi)⁻¹) x := by ring

private lemma integrable_unitGaussian_coord_sq (d : ℕ) (m : Fin d) :
    Integrable fun x : EuclideanSpace ℝ (Fin d) ↦ (x m) ^ 2 * unitGaussian d x := by
  obtain ⟨C, -, hC⟩ :=
    TauCeti.exists_one_add_norm_pow_mul_heatKernel_le (E := EuclideanSpace ℝ (Fin d))
      (t := (4 * Real.pi)⁻¹) (by positivity) 2
  refine ((TauCeti.integrable_heatKernel (t := 2 * (4 * Real.pi)⁻¹) (by positivity)).const_mul
    C).mono' (((PiLp.continuous_apply 2 _ m).pow 2 |>.mul (continuous_unitGaussian d))
      |>.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hxm : (x m) ^ 2 ≤ (1 + ‖x‖) ^ 2 := by
    have h1 := PiLp.norm_apply_le x m
    rw [Real.norm_eq_abs] at h1
    calc (x m) ^ 2 = |x m| ^ 2 := (sq_abs _).symm
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (unitGaussian_pos x),
    unitGaussian_eq_heatKernel]
  have hpos : 0 ≤ TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) (4 * Real.pi)⁻¹ x :=
    (TauCeti.heatKernel_pos (t := (4 * Real.pi)⁻¹) (by positivity) x).le
  exact (mul_le_mul_of_nonneg_right hxm hpos).trans (hC x)

/-- The Laplacian of the unit Gaussian is integrable. -/
theorem integrable_unitGaussianLaplacian (d : ℕ) :
    Integrable (unitGaussianLaplacian d) := by
  have h1 := (integrable_unitGaussian d).const_mul (-2 * Real.pi * (d : ℝ))
  have h2 := (integrable_finsetSum Finset.univ fun (m : Fin d) _ ↦
    integrable_unitGaussian_coord_sq d m).const_mul (4 * Real.pi ^ 2)
  refine (h1.add h2).congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply, unitGaussianLaplacian_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
    sq_abs, ← Finset.sum_mul]
  ring

end GaussianKernel

/-! ### Product-Space Gaussian Factorization and the Heat Equation -/

section ProductHeatEquation

/-- Product of `l` rescaled unit Gaussians on `(Fin l → EuclideanSpace ℝ (Fin d))`, with scale
parameters `s * α r`. -/
def prodRescaledGaussian (d l : ℕ) (α : Fin l → ℝ) (s : ℝ)
    (x : Fin l → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ r : Fin l, rescaledKernel d (s * α r) (unitGaussian d) (x r)

/-- Definitional unfolding of `MeasureTheory.prodRescaledGaussian`. -/
lemma prodRescaledGaussian_def (d l : ℕ) (α : Fin l → ℝ) (s : ℝ) :
    prodRescaledGaussian d l α s =
      fun x ↦ ∏ r : Fin l, rescaledKernel d (s * α r) (unitGaussian d) (x r) := rfl

/-- Evaluation formula for `MeasureTheory.prodRescaledGaussian`. -/
@[grind =]
lemma prodRescaledGaussian_apply (d l : ℕ) (α : Fin l → ℝ) (s : ℝ)
    (x : Fin l → EuclideanSpace ℝ (Fin d)) :
    prodRescaledGaussian d l α s x =
      ∏ r : Fin l, rescaledKernel d (s * α r) (unitGaussian d) (x r) := rfl

/-- Product-rule Laplacian expansion matching the `s`-derivative of `prodRescaledGaussian`. -/
def prodRescaledGaussianLaplacian (d l : ℕ) (α : Fin l → ℝ) (s : ℝ)
    (x : Fin l → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ w : Fin l,
    rescaledKernel d (s * α w) (unitGaussianLaplacian d) (x w) *
      ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * α r) (unitGaussian d) (x r)

/-- Definitional unfolding of `MeasureTheory.prodRescaledGaussianLaplacian`. -/
lemma prodRescaledGaussianLaplacian_def (d l : ℕ) (α : Fin l → ℝ) (s : ℝ) :
    prodRescaledGaussianLaplacian d l α s = fun x ↦
      ∑ w : Fin l,
        rescaledKernel d (s * α w) (unitGaussianLaplacian d) (x w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * α r) (unitGaussian d) (x r) := rfl

/-- Evaluation formula for `MeasureTheory.prodRescaledGaussianLaplacian`. -/
@[grind =]
lemma prodRescaledGaussianLaplacian_apply (d l : ℕ) (α : Fin l → ℝ) (s : ℝ)
    (x : Fin l → EuclideanSpace ℝ (Fin d)) :
    prodRescaledGaussianLaplacian d l α s x =
      ∑ w : Fin l,
        rescaledKernel d (s * α w) (unitGaussianLaplacian d) (x w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * α r) (unitGaussian d) (x r) := rfl

/-- Nonnegativity of `prodRescaledGaussian` when `0 ≤ s` and `∀ r, 0 ≤ α r`. -/
theorem prodRescaledGaussian_nonneg {d l : ℕ} {α : Fin l → ℝ} (hα : ∀ r, 0 ≤ α r)
    {s : ℝ} (hs : 0 ≤ s) (x : Fin l → EuclideanSpace ℝ (Fin d)) :
    0 ≤ prodRescaledGaussian d l α s x := by
  rw [prodRescaledGaussian_apply]
  exact Finset.prod_nonneg fun r _ ↦
    rescaledKernel_nonneg (mul_nonneg hs (hα r)) unitGaussian_nonneg (x r)

/-- Positivity of `prodRescaledGaussian` when `0 < s` and `∀ r, 0 < α r`. -/
theorem prodRescaledGaussian_pos {d l : ℕ} {α : Fin l → ℝ} (hα : ∀ r, 0 < α r)
    {s : ℝ} (hs : 0 < s) (x : Fin l → EuclideanSpace ℝ (Fin d)) :
    0 < prodRescaledGaussian d l α s x := by
  rw [prodRescaledGaussian_apply]
  exact Finset.prod_pos fun r _ ↦
    rescaledKernel_pos (mul_pos hs (hα r)) unitGaussian_pos (x r)

/-- The product Gaussian `prodRescaledGaussian` is integrable for all `α` and `s`. -/
theorem integrable_prodRescaledGaussian (d l : ℕ) (α : Fin l → ℝ) (s : ℝ) :
    Integrable (prodRescaledGaussian d l α s) := by
  rw [prodRescaledGaussian_def]
  exact Integrable.fintype_prod fun r ↦
    integrable_rescaledKernel (s * α r) (integrable_unitGaussian d)

/-- For `0 < s` and positive weights `α`, `prodRescaledGaussian` has total integral `1`. -/
theorem integral_prodRescaledGaussian {d l : ℕ} {α : Fin l → ℝ} (hα : ∀ r, 0 < α r)
    {s : ℝ} (hs : 0 < s) :
    ∫ x : Fin l → EuclideanSpace ℝ (Fin d), prodRescaledGaussian d l α s x = 1 := by
  rw [prodRescaledGaussian_def, integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_one fun r _ ↦ integral_rescaledKernel_unitGaussian (mul_pos hs (hα r))

/-- The product Gaussian Laplacian `prodRescaledGaussianLaplacian` is integrable. -/
theorem integrable_prodRescaledGaussianLaplacian (d l : ℕ) (α : Fin l → ℝ) (s : ℝ) :
    Integrable (prodRescaledGaussianLaplacian d l α s) := by
  rw [prodRescaledGaussianLaplacian_def]
  refine integrable_finsetSum Finset.univ fun w _ ↦ ?_
  let g : Fin l → EuclideanSpace ℝ (Fin d) → ℝ := fun r y ↦
    if r = w then rescaledKernel d (s * α w) (unitGaussianLaplacian d) y
    else rescaledKernel d (s * α r) (unitGaussian d) y
  have hprod :
      (fun x : Fin l → EuclideanSpace ℝ (Fin d) ↦
        rescaledKernel d (s * α w) (unitGaussianLaplacian d) (x w) *
          ∏ r ∈ Finset.univ.erase w, rescaledKernel d (s * α r) (unitGaussian d) (x r)) =
      fun x ↦ ∏ r : Fin l, g r (x r) := by
    ext x
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ g r (x r)) (Finset.mem_univ w)]
    simp only [g, ↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    simp [Finset.ne_of_mem_erase hr]
  rw [hprod, volume_pi]
  refine Integrable.fintype_prod fun r ↦ ?_
  by_cases hr : r = w
  · simpa only [g, hr, ↓reduceIte] using
      integrable_rescaledKernel (s * α w) (integrable_unitGaussianLaplacian d)
  · simpa only [g, hr, ↓reduceIte] using
      integrable_rescaledKernel (s * α r) (integrable_unitGaussian d)

/-- **The heat equation for the rescaled unit Gaussian.** For `0 < lam`, `0 < t`, and any
`x : EuclideanSpace ℝ (Fin d)`, differentiating `τ ↦ rescaledKernel d (τ * lam) (unitGaussian d) x`
at `t` yields `(2 * π * t)⁻¹ * rescaledKernel d (t * lam) (unitGaussianLaplacian d) x`. -/
theorem hasDerivAt_rescaledKernel_unitGaussian {d : ℕ} {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ rescaledKernel d (τ * lam) (unitGaussian d) x)
      ((2 * Real.pi * t)⁻¹ * rescaledKernel d (t * lam) (unitGaussianLaplacian d) x) t := by
  have htlam : 0 < t * lam := mul_pos ht hlam
  have hlin : HasDerivAt (fun τ : ℝ ↦ τ * lam) lam t := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id t).mul_const lam
  have hpow : HasDerivAt (fun τ : ℝ ↦ (τ * lam) ^ (-(d : ℝ)))
      (-(d : ℝ) * (t * lam) ^ (-(d : ℝ) - 1) * lam) t :=
    (hlin.rpow_const (Or.inl htlam.ne')).congr_deriv (by ring)
  have hinv : HasDerivAt (fun τ : ℝ ↦ (τ * lam)⁻¹) (-lam / (t * lam) ^ 2) t :=
    hlin.inv htlam.ne'
  have hsq : HasDerivAt (fun τ : ℝ ↦ ((τ * lam)⁻¹) ^ 2)
      (2 * (t * lam)⁻¹ * (-lam / (t * lam) ^ 2)) t :=
    (hinv.pow 2).congr_deriv (by simp)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-Real.pi * ‖x‖ ^ 2 * ((τ * lam)⁻¹) ^ 2))
      (Real.exp (-Real.pi * ‖x‖ ^ 2 * ((t * lam)⁻¹) ^ 2) *
        (-Real.pi * ‖x‖ ^ 2 * (2 * (t * lam)⁻¹ * (-lam / (t * lam) ^ 2)))) t :=
    (hsq.const_mul (-Real.pi * ‖x‖ ^ 2)).exp
  have hfun : (fun τ ↦ rescaledKernel d (τ * lam) (unitGaussian d) x) =ᶠ[nhds t]
      fun τ ↦ (τ * lam) ^ (-(d : ℝ)) * Real.exp (-Real.pi * ‖x‖ ^ 2 * ((τ * lam)⁻¹) ^ 2) := by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    have hτlam : 0 < τ * lam := mul_pos hτ hlam
    rw [rescaledKernel_apply, unitGaussian_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hτlam), mul_pow]
    ring_nf
  refine ((hpow.mul hexp).congr_of_eventuallyEq hfun).congr_deriv ?_
  have hnorm : ‖(t * lam)⁻¹ • x‖ ^ 2 = ((t * lam)⁻¹) ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 htlam), mul_pow]
  rw [rescaledKernel_apply, unitGaussianLaplacian_apply, unitGaussian_apply, hnorm,
    Real.rpow_sub htlam, Real.rpow_one]
  have hpow0 : (t * lam) ^ (-(d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos htlam _).ne'
  field_simp [Real.pi_ne_zero, ht.ne', hlam.ne', hpow0]
  ring

/-- **Product-rule heat equation for `prodRescaledGaussian`.** For `0 < s` and positive weights
`α r > 0`, differentiating `τ ↦ prodRescaledGaussian d l α τ x` at `s` yields
`(2 * π * s)⁻¹ * prodRescaledGaussianLaplacian d l α s x`. -/
theorem hasDerivAt_prodRescaledGaussian {d l : ℕ} {α : Fin l → ℝ} (hα : ∀ r, 0 < α r)
    {s : ℝ} (hs : 0 < s) (x : Fin l → EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun τ ↦ prodRescaledGaussian d l α τ x)
      ((2 * Real.pi * s)⁻¹ * prodRescaledGaussianLaplacian d l α s x) s := by
  have hprod := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (f := fun r τ ↦ rescaledKernel d (τ * α r) (unitGaussian d) (x r))
    (fun r _ ↦ hasDerivAt_rescaledKernel_unitGaussian (hα r) hs (x r))
  refine hprod.congr_deriv ?_
  rw [prodRescaledGaussianLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [smul_eq_mul]
  ring

end ProductHeatEquation

/-! ### Fourier Transforms and Convolution Identities -/

section FourierIdentities

/-- The unit Gaussian `x ↦ exp (-π ‖x‖²)` is its own Fourier transform. -/
theorem fourier_unitGaussian {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ)) ξ =
      (unitGaussian d ξ : ℂ) := by
  have h : (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ)) =
      fun x ↦ (TauCeti.heatKernel (4 * Real.pi)⁻¹ x : ℂ) := by
    ext x
    rw [unitGaussian_eq_heatKernel]
  rw [h, TauCeti.fourier_heatKernel (by positivity), unitGaussian_apply]
  congr 2
  field_simp

private lemma hasFDerivAt_unitGaussian {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (unitGaussian d)
      ((-Real.pi * unitGaussian d x) • (2 • innerSL ℝ x)) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -Real.pi * ‖y‖ ^ 2)
      ((-Real.pi) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-Real.pi)
  simpa [unitGaussian_def, smul_smul, mul_comm] using hnorm.exp

private lemma hasFDerivAt_unitGaussianPartial {d : ℕ} (m : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (unitGaussianPartial d m)
      ((-2 * Real.pi * x m) • ((-Real.pi * unitGaussian d x) • (2 • innerSL ℝ x)) +
        unitGaussian d x • ((-2 * Real.pi) • innerSL ℝ (EuclideanSpace.single m (1 : ℝ)))) x := by
  let e := EuclideanSpace.single m (1 : ℝ)
  have hfn : unitGaussianPartial d m =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -2 * Real.pi * innerSL ℝ e y) * unitGaussian d := by
    ext y
    simp [unitGaussianPartial_apply, e, EuclideanSpace.inner_single_left]
  rw [hfn]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ -2 * Real.pi * innerSL ℝ e y)
      ((-2 * Real.pi) • innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt.const_mul (-2 * Real.pi)
  simpa [e, EuclideanSpace.inner_single_left] using h1.mul (hasFDerivAt_unitGaussian x)

private lemma integrable_fderiv_unitGaussian_complex (d : ℕ) :
    Integrable (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ))) := by
  have hint : Integrable (iteratedFDeriv ℝ 1 (unitGaussian d)) := by
    rw [unitGaussian_eq_heatKernel]
    exact TauCeti.integrable_iteratedFDeriv_heatKernel (by positivity) 1
  have hcont : Continuous
      (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ))) :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_unitGaussian d (k := 2))).fderiv_right (m := 1)
      (by norm_num)).continuous
  refine hint.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ (unitGaussian d) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      ((contDiff_unitGaussian d (k := 1)).differentiable one_ne_zero x).hasFDerivAt).fderiv
  rw [hfderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The Fourier transform of `unitGaussianPartial d m` at frequency `ξ` is
`2π i ξ_m unitGaussian d ξ`. -/
theorem fourier_unitGaussianPartial {d : ℕ} (m : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) ξ =
      2 * Real.pi * Complex.I * (ξ m : ℂ) * (unitGaussian d ξ : ℂ) := by
  let e := EuclideanSpace.single m (1 : ℝ)
  have hf : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ)) :=
    (integrable_unitGaussian d).ofReal
  have h'f : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d x : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp
      ((contDiff_unitGaussian d (k := 1)).differentiable one_ne_zero)
  have hf' := integrable_fderiv_unitGaussian_complex d
  have hpart : (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) =
      fun x ↦ fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d y : ℂ)) x e := by
    ext x
    have hfx : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussian d y : ℂ)) x =
        Complex.ofRealCLM.comp ((-Real.pi * unitGaussian d x) • (2 • innerSL ℝ x)) :=
      (Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_unitGaussian x)).fderiv
    rw [hfx]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, e, EuclideanSpace.inner_single_right, conj_trivial,
      unitGaussianPartial_apply]
    push_cast
    ring
  rw [hpart, TauCeti.fourier_fderiv_apply hf h'f hf' e ξ, fourier_unitGaussian,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]

private lemma integrable_fderiv_unitGaussianPartial_complex (d : ℕ) (m : Fin d) :
    Integrable (fderiv ℝ fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) := by
  let e := EuclideanSpace.single m (1 : ℝ)
  have hint : Integrable (iteratedFDeriv ℝ 2 (unitGaussian d)) := by
    rw [unitGaussian_eq_heatKernel]
    exact TauCeti.integrable_iteratedFDeriv_heatKernel (by positivity) 2
  have hsm : ContDiff ℝ 2 (unitGaussianPartial d m) := by
    have hfn : unitGaussianPartial d m =
        fun x ↦ (-2 * Real.pi * innerSL ℝ e x) * unitGaussian d x := by
      ext x
      simp [unitGaussianPartial_apply, e, EuclideanSpace.inner_single_left]
    rw [hfn]
    exact (contDiff_const.mul (innerSL ℝ e).contDiff).mul (contDiff_unitGaussian d)
  have hcont : Continuous
      (fderiv ℝ fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) :=
    ((Complex.ofRealCLM.contDiff.comp hsm).fderiv_right (m := 1) (by norm_num)).continuous
  refine hint.norm.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hpart : unitGaussianPartial d m = fun y ↦ fderiv ℝ (unitGaussian d) y e := by
    ext y
    rw [(hasFDerivAt_unitGaussian y).fderiv]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, e, EuclideanSpace.inner_single_right,
      conj_trivial, unitGaussianPartial_apply]
    ring
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m y : ℂ)) x =
      Complex.ofRealCLM.comp (fderiv ℝ (unitGaussianPartial d m) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (hsm.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (unitGaussianPartial d m) x =
      (fderiv ℝ (fderiv ℝ (unitGaussian d)) x).flip e := by
    have hd : DifferentiableAt ℝ (fderiv ℝ (unitGaussian d)) x :=
      ((contDiff_unitGaussian d (k := 2)).fderiv_right (m := 1) (by norm_num)
        |>.differentiable one_ne_zero) x
    ext v
    rw [hpart, fderiv_clm_apply hd (differentiableAt_const e)]
    simp
  rw [hfderiv, h2]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖Complex.ofRealCLM‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp
  have he : ‖e‖ ≤ 1 := by simp [e, PiLp.norm_single]
  calc ‖Complex.ofRealCLM‖ * ‖(fderiv ℝ (fderiv ℝ (unitGaussian d)) x).flip e‖
      ≤ 1 * (‖(fderiv ℝ (fderiv ℝ (unitGaussian d)) x).flip‖ * ‖e‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ e
    _ ≤ 1 * (‖fderiv ℝ (fderiv ℝ (unitGaussian d)) x‖ * 1) := by
        rw [ContinuousLinearMap.opNorm_flip]
        gcongr
    _ = ‖iteratedFDeriv ℝ 2 (unitGaussian d) x‖ := by
        rw [mul_one, one_mul, ← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

/-- The Fourier transform of `unitGaussianLaplacian d` at frequency `ξ` is
`-4π² ‖ξ‖² unitGaussian d ξ`. -/
theorem fourier_unitGaussianLaplacian {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianLaplacian d x : ℂ)) ξ =
      -4 * Real.pi ^ 2 * (‖ξ‖ ^ 2 : ℂ) * (unitGaussian d ξ : ℂ) := by
  have hterm : ∀ m : Fin d,
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (((-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x : ℝ) : ℂ)) ξ =
      (-4 * Real.pi ^ 2 * (ξ m : ℂ) ^ 2) * (unitGaussian d ξ : ℂ) := by
    intro m
    let e := EuclideanSpace.single m (1 : ℝ)
    have hf : Integrable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) :=
      (integrable_unitGaussianPartial d m).ofReal
    have h'f : Differentiable ℝ
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m x : ℂ)) :=
      Complex.ofRealCLM.differentiable.comp fun x ↦
        (hasFDerivAt_unitGaussianPartial m x).differentiableAt
    have hf' := integrable_fderiv_unitGaussianPartial_complex d m
    have hderiv :
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          (((-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x : ℝ) : ℂ)) =
        fun x ↦ fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m y : ℂ)) x e := by
      ext x
      have hfx : fderiv ℝ
          (fun y : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianPartial d m y : ℂ)) x =
          Complex.ofRealCLM.comp
            ((-2 * Real.pi * x m) • ((-Real.pi * unitGaussian d x) • (2 • innerSL ℝ x)) +
              unitGaussian d x • ((-2 * Real.pi) • innerSL ℝ e)) :=
        (Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_unitGaussianPartial m x)).fderiv
      rw [hfx]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, add_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, e, EuclideanSpace.inner_single_right,
        PiLp.single_apply, ↓reduceIte, conj_trivial, one_mul]
      push_cast
      ring
    rw [hderiv, TauCeti.fourier_fderiv_apply hf h'f hf' e ξ, fourier_unitGaussianPartial,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul]
    calc (2 * Real.pi * Complex.I * (ξ m : ℂ)) *
          (2 * Real.pi * Complex.I * (ξ m : ℂ) * (unitGaussian d ξ : ℂ))
        = (4 * Real.pi ^ 2 * (Complex.I ^ 2) * (ξ m : ℂ) ^ 2) * (unitGaussian d ξ : ℂ) := by ring
      _ = (-4 * Real.pi ^ 2 * (ξ m : ℂ) ^ 2) * (unitGaussian d ξ : ℂ) := by
          rw [Complex.I_sq]
          ring
  have hsum_fn :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianLaplacian d x : ℂ)) =
      ∑ m : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦
        (((-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x : ℝ) : ℂ) := by
    ext x
    simp only [Finset.sum_apply, ← Complex.ofReal_sum]
    congr 1
    rw [unitGaussianLaplacian_apply, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hint_m : ∀ m : Fin d, Integrable fun x : EuclideanSpace ℝ (Fin d) ↦
      (((-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x : ℝ) : ℂ) := by
    intro m
    have h1 := (integrable_unitGaussian d).const_mul (-2 * Real.pi)
    have h2 := (integrable_unitGaussian_coord_sq d m).const_mul (4 * Real.pi ^ 2)
    have hg : Integrable fun x : EuclideanSpace ℝ (Fin d) ↦
        (-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x :=
      (h1.add h2).congr (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)
    exact hg.ofReal
  have hfourier_sum :
      𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦ (unitGaussianLaplacian d x : ℂ)) ξ =
      ∑ m : Fin d, 𝓕 (fun x : EuclideanSpace ℝ (Fin d) ↦
        (((-2 * Real.pi + 4 * Real.pi ^ 2 * (x m) ^ 2) * unitGaussian d x : ℝ) : ℂ)) ξ := by
    rw [hsum_fn]
    simp_rw [Real.fourier_eq, Finset.sum_apply, Finset.smul_sum]
    exact integral_finsetSum Finset.univ fun m _ ↦
      (Real.fourierIntegral_convergent_iff ξ).2 (hint_m m)
  rw [hfourier_sum]
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [Real.norm_eq_abs, sq_abs]

/-- The Fourier transform of a rescaled real function `rescaledKernel d t φ` at `ξ` equals the
Fourier transform of `φ` at `t • ξ` for `0 < t`. -/
theorem fourier_rescaledKernel_real {d : ℕ} {t : ℝ} (ht : 0 < t)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x ↦ (rescaledKernel d t φ x : ℂ)) ξ = 𝓕 (fun x ↦ (φ x : ℂ)) (t • ξ) := by
  have hfun : (fun x ↦ (rescaledKernel d t φ x : ℂ)) =
      ((t ^ (-(d : ℝ)) : ℝ) : ℂ) • fun x ↦ (φ (t⁻¹ • x) : ℂ) := by
    ext x
    simp [rescaledKernel_apply]
  rw [hfun, Real.fourier_eq]
  simp_rw [Pi.smul_apply, smul_comm _ ((t ^ (-(d : ℝ)) : ℝ) : ℂ), integral_smul,
    ← Real.fourier_eq, TauCeti.fourier_comp_smul (fun x ↦ (φ x : ℂ)) t⁻¹ ξ,
    finrank_euclideanSpace_fin, inv_inv, abs_of_pos (pow_pos (inv_pos.2 ht) d),
    inv_pow, inv_inv, smul_eq_mul, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
  rw [← Real.rpow_natCast, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero,
    Complex.ofReal_one, one_mul]

private lemma integrable_rescaledKernel_complex {d : ℕ} (t : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Integrable φ) :
    Integrable fun x ↦ (rescaledKernel d t φ x : ℂ) :=
  (integrable_rescaledKernel t hφ).ofReal

private lemma bounded_unitGaussianPartial (d : ℕ) (m : Fin d) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ ‖unitGaussianPartial d m x‖) := by
  obtain ⟨C, -, hC⟩ := exists_one_add_norm_pow_mul_unitGaussian_le d 1
  refine ⟨2 * Real.pi * C, ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  rw [Real.norm_eq_abs, unitGaussianPartial_apply, abs_mul, abs_mul,
    show |-2 * Real.pi| = 2 * Real.pi by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring,
    abs_of_pos (unitGaussian_pos x)]
  have hxm : |x m| ≤ (1 + ‖x‖) ^ 1 := by
    rw [pow_one]
    exact (PiLp.norm_apply_le x m).trans (by linarith)
  calc 2 * Real.pi * |x m| * unitGaussian d x
      ≤ 2 * Real.pi * ((1 + ‖x‖) ^ 1 * unitGaussian d x) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hxm (unitGaussian_nonneg x)) (by positivity)
    _ ≤ 2 * Real.pi * C := mul_le_mul_of_nonneg_left (hC x) (by positivity)

/-- **Gaussian Laplacian convolution identity.** For `0 < r, s, t` with `r² + s² = t²`, the
rescaled Laplacian `(Δ g)_t` equals `(t² / (r s)) ∑_m (∂_m g)_r * (∂_m g)_s`. -/
theorem rescaledKernel_unitGaussianLaplacian_eq_sum_conv {d : ℕ} {r s t : ℝ} (hr : 0 < r)
    (hs : 0 < s) (ht : 0 < t) (hrst : r ^ 2 + s ^ 2 = t ^ 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledKernel d t (unitGaussianLaplacian d) x =
      (t ^ 2 / (r * s)) * ∑ m : Fin d,
        ∫ q, rescaledKernel d r (unitGaussianPartial d m) (x - q) *
          rescaledKernel d s (unitGaussianPartial d m) q := by
  let L : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    (rescaledKernel d t (unitGaussianLaplacian d) y : ℂ)
  let f₁ : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun m y ↦
    (rescaledKernel d r (unitGaussianPartial d m) y : ℂ)
  let f₂ : Fin d → EuclideanSpace ℝ (Fin d) → ℂ := fun m y ↦
    (rescaledKernel d s (unitGaussianPartial d m) y : ℂ)
  let R : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦
    ((t ^ 2 / (r * s) : ℝ) : ℂ) * ∑ m : Fin d,
      (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) y
  have hL_cont : Continuous L := Complex.continuous_ofReal.comp
    (((continuous_unitGaussianLaplacian d).comp (continuous_const_smul _)).const_mul _)
  have hL_int : Integrable L :=
    integrable_rescaledKernel_complex t (integrable_unitGaussianLaplacian d)
  have hf₁_int : ∀ m, Integrable (f₁ m) := fun m ↦
    integrable_rescaledKernel_complex r (integrable_unitGaussianPartial d m)
  have hf₂_int : ∀ m, Integrable (f₂ m) := fun m ↦
    integrable_rescaledKernel_complex s (integrable_unitGaussianPartial d m)
  have hconv_int : ∀ m, Integrable (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) := fun m ↦
    (hf₁_int m).integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) (hf₂_int m)
  have hconv_cont : ∀ m, Continuous (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) := by
    intro m
    obtain ⟨B, hB⟩ := bounded_unitGaussianPartial d m
    have hbdd : BddAbove (Set.range fun y ↦ ‖f₂ m y‖) := by
      refine ⟨s ^ (-(d : ℝ)) * B, ?_⟩
      rintro _ ⟨y, rfl⟩
      simp only [f₂, Complex.norm_real, Real.norm_eq_abs, rescaledKernel_apply, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hs _)]
      exact mul_le_mul_of_nonneg_left (hB ⟨s⁻¹ • y, rfl⟩) (Real.rpow_pos_of_pos hs _).le
    have hf₂_cont : Continuous (f₂ m) := Complex.continuous_ofReal.comp
      (((continuous_unitGaussianPartial d m).comp (continuous_const_smul _)).const_mul _)
    exact hbdd.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ)
      (hf₁_int m) hf₂_cont
  have hR_cont : Continuous R :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun m _ ↦ hconv_cont m)
  have hR_int : Integrable R :=
    (integrable_finsetSum Finset.univ fun m _ ↦ hconv_int m).const_mul _
  have hfourier : 𝓕 (L - R) = 0 := by
    ext ξ
    have hsub : 𝓕 (L - R) ξ = 𝓕 L ξ - 𝓕 R ξ := by
      simp only [Real.fourier_eq, Pi.sub_apply, smul_sub]
      exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hL_int)
        ((Real.fourierIntegral_convergent_iff ξ).2 hR_int)
    have hFL : 𝓕 L ξ =
        -4 * Real.pi ^ 2 * (t : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ) *
          (Real.exp (-Real.pi * t ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
      change 𝓕 (fun y ↦ (rescaledKernel d t (unitGaussianLaplacian d) y : ℂ)) ξ = _
      rw [fourier_rescaledKernel_real ht, fourier_unitGaussianLaplacian, unitGaussian_apply,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow,
        show -Real.pi * (t ^ 2 * ‖ξ‖ ^ 2) = -Real.pi * t ^ 2 * ‖ξ‖ ^ 2 by ring]
      push_cast
      ring
    have hFR_sum : 𝓕 (fun y ↦ ∑ m : Fin d, (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) y) ξ =
        ∑ m : Fin d, 𝓕 (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) ξ := by
      simp_rw [Real.fourier_eq, Finset.smul_sum]
      exact integral_finsetSum Finset.univ fun m _ ↦
        (Real.fourierIntegral_convergent_iff ξ).2 (hconv_int m)
    have hFR_term : ∀ m : Fin d,
        𝓕 (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) ξ =
        -4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ) * (ξ m : ℂ) ^ 2 *
          (Real.exp (-Real.pi * t ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
      intro m
      rw [Real.fourier_mul_convolution_eq (hf₁_int m) (hf₂_int m)]
      change 𝓕 (fun y ↦ (rescaledKernel d r (unitGaussianPartial d m) y : ℂ)) ξ *
          𝓕 (fun y ↦ (rescaledKernel d s (unitGaussianPartial d m) y : ℂ)) ξ = _
      rw [fourier_rescaledKernel_real hr, fourier_rescaledKernel_real hs,
        fourier_unitGaussianPartial, fourier_unitGaussianPartial, unitGaussian_apply,
        unitGaussian_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs]
      have hexp :
          (Real.exp (-Real.pi * (r * ‖ξ‖) ^ 2) : ℂ) *
            (Real.exp (-Real.pi * (s * ‖ξ‖) ^ 2) : ℂ) =
          (Real.exp (-Real.pi * t ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        congr 2
        linear_combination -Real.pi * ‖ξ‖ ^ 2 * hrst
      calc (2 * Real.pi * Complex.I * ((r * ξ m : ℝ) : ℂ) *
              (Real.exp (-Real.pi * (r * ‖ξ‖) ^ 2) : ℂ)) *
            (2 * Real.pi * Complex.I * ((s * ξ m : ℝ) : ℂ) *
              (Real.exp (-Real.pi * (s * ‖ξ‖) ^ 2) : ℂ))
          = 4 * Real.pi ^ 2 * Complex.I ^ 2 * (r : ℂ) * (s : ℂ) * (ξ m : ℂ) ^ 2 *
              ((Real.exp (-Real.pi * (r * ‖ξ‖) ^ 2) : ℂ) *
                (Real.exp (-Real.pi * (s * ‖ξ‖) ^ 2) : ℂ)) := by
            push_cast
            ring
        _ = -4 * Real.pi ^ 2 * (r : ℂ) * (s : ℂ) * (ξ m : ℂ) ^ 2 *
              (Real.exp (-Real.pi * t ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
            rw [hexp, Complex.I_sq]
            ring
    have hFR : 𝓕 R ξ =
        -4 * Real.pi ^ 2 * (t : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ) *
          (Real.exp (-Real.pi * t ^ 2 * ‖ξ‖ ^ 2) : ℂ) := by
      have hRfun : R = ((t ^ 2 / (r * s) : ℝ) : ℂ) •
          fun y ↦ ∑ m : Fin d, (f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) y := rfl
      rw [hRfun, Real.fourier_eq]
      simp_rw [Pi.smul_apply, smul_comm _ ((t ^ 2 / (r * s) : ℝ) : ℂ), integral_smul,
        ← Real.fourier_eq, hFR_sum, smul_eq_mul, hFR_term, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      push_cast
      field_simp [hr0, hs0]
    rw [hsub, hFL, hFR, sub_self, Pi.zero_apply]
  have hzero := (hL_cont.sub hR_cont).eq_zero_of_fourier_eq_zero (hL_int.sub hR_int) hfourier
  have hx := congrArg Complex.re (sub_eq_zero.1 (congrFun hzero x))
  have hre : ∀ m : Fin d,
      ((f₁ m ⋆[ContinuousLinearMap.mul ℂ ℂ] f₂ m) x).re =
      ∫ q, rescaledKernel d r (unitGaussianPartial d m) (x - q) *
        rescaledKernel d s (unitGaussianPartial d m) q := by
    intro m
    rw [convolution_mul_swap]
    simp only [f₁, f₂, ← Complex.ofReal_mul]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM]
    · simp
    · obtain ⟨B, hB⟩ := bounded_unitGaussianPartial d m
      refine (integrable_rescaledKernel s (integrable_unitGaussianPartial d m)).bdd_mul
        (c := r ^ (-(d : ℝ)) * B) ?_ (ae_of_all _ fun q ↦ ?_)
      · exact (((continuous_unitGaussianPartial d m).comp
          ((continuous_const_smul _).comp (continuous_const.sub continuous_id))).const_mul
          _).aestronglyMeasurable
      · rw [Real.norm_eq_abs, rescaledKernel_apply, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hr _)]
        exact mul_le_mul_of_nonneg_left (hB ⟨r⁻¹ • (x - q), rfl⟩)
          (Real.rpow_pos_of_pos hr _).le
  have hLHS : (L x).re = rescaledKernel d t (unitGaussianLaplacian d) x := rfl
  have hRHS : (R x).re = (t ^ 2 / (r * s)) * ∑ m : Fin d,
      ∫ q, rescaledKernel d r (unitGaussianPartial d m) (x - q) *
        rescaledKernel d s (unitGaussianPartial d m) q := by
    simp only [R, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, hre]
  linarith [hx, hLHS, hRHS]

/-- **Symmetric Laplacian-to-gradient convolution identity.** For `0 < s` and
`x, y : EuclideanSpace ℝ (Fin d)`,
`-(1 / 2) * (Δ g)_{√2 s}(x - y) = ∑_m ∫ (∂_m g)_s(x - q) * (∂_m g)_s(y - q) dq`. -/
theorem neg_half_rescaledKernel_unitGaussianLaplacian_eq_sum_conv {d : ℕ} {s : ℝ} (hs : 0 < s)
    (x y : EuclideanSpace ℝ (Fin d)) :
    -(1 / 2 : ℝ) * rescaledKernel d (Real.sqrt 2 * s) (unitGaussianLaplacian d) (x - y) =
      ∑ m : Fin d,
        ∫ q, rescaledKernel d s (unitGaussianPartial d m) (x - q) *
          rescaledKernel d s (unitGaussianPartial d m) (y - q) := by
  have hst : s ^ 2 + s ^ 2 = (Real.sqrt 2 * s) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have h := rescaledKernel_unitGaussianLaplacian_eq_sum_conv hs hs (by positivity) hst (x - y)
  have hc : (Real.sqrt 2 * s) ^ 2 / (s * s) = 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    field_simp [hs.ne']
  rw [hc] at h
  have hterm : ∀ m : Fin d,
      ∫ q, rescaledKernel d s (unitGaussianPartial d m) (x - y - q) *
        rescaledKernel d s (unitGaussianPartial d m) q =
      -∫ q, rescaledKernel d s (unitGaussianPartial d m) (x - q) *
        rescaledKernel d s (unitGaussianPartial d m) (y - q) := by
    intro m
    rw [← integral_sub_right_eq_self _ y]
    simp_rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    dsimp only
    have h1 : x - y - (q - y) = x - q := by abel
    have h2 : q - y = -(y - q) := by abel
    have hneg : rescaledKernel d s (unitGaussianPartial d m) (-(y - q)) =
        -rescaledKernel d s (unitGaussianPartial d m) (y - q) := by
      simp only [rescaledKernel_apply, smul_neg, unitGaussianPartial_neg]
      ring
    rw [h1, h2, hneg]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib] at h
  linarith

end FourierIdentities

/-! ### Gaussian Superposition and Convolution Decay Bounds -/

section GaussianSuperposition

/-- **Polynomial tail bound by Gaussian superposition.** For every dimension `d : ℕ`, there is a
constant `C > 0` such that `(1 + ‖y‖) ^ (-(d + 1)) ≤ C * ∫ β in Ioi 1, g_β(y) β⁻² dβ`. -/
theorem rpow_neg_add_one_le_integral_rescaledKernel (d : ℕ) :
    ∃ C > 0, ∀ y : EuclideanSpace ℝ (Fin d),
      (1 + ‖y‖) ^ (-((d : ℝ) + 1)) ≤
        C * ∫ β in Set.Ioi (1 : ℝ),
          rescaledKernel d β (unitGaussian d) y * β ^ (-2 : ℝ) := by
  refine ⟨Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2), by positivity, fun y ↦ ?_⟩
  set B : ℝ := 1 + ‖y‖
  have hB1 : 1 ≤ B := by simp [B, norm_nonneg]
  have hB0 : 0 < B := by linarith
  let f : ℝ → ℝ := fun β ↦ rescaledKernel d β (unitGaussian d) y * β ^ (-2 : ℝ)
  have hf_int : IntegrableOn f (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun β : ℝ ↦ β ^ (-((d : ℝ) + 2))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hf_cont : ContinuousOn f (Set.Ioi (1 : ℝ)) := by
      intro β hβ
      have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ).ne'
      refine ((ContinuousAt.mul (continuousAt_id.rpow_const (Or.inl hβ0))
        ((continuous_unitGaussian d).continuousAt.comp
          ((continuousAt_id.inv₀ hβ0).smul continuousAt_const))).mul
        (continuousAt_id.rpow_const (Or.inl hβ0))).continuousWithinAt
    refine hdom.mono' (hf_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with β (hβ : 1 < β)
    have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hfnn : 0 ≤ f β :=
      mul_nonneg (rescaledKernel_nonneg hβ0.le unitGaussian_nonneg y) (Real.rpow_nonneg hβ0.le _)
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    simp only [f, rescaledKernel_apply]
    calc β ^ (-(d : ℝ)) * unitGaussian d (β⁻¹ • y) * β ^ (-2 : ℝ)
        ≤ β ^ (-(d : ℝ)) * 1 * β ^ (-2 : ℝ) := by gcongr; exact unitGaussian_le_one _
      _ = β ^ (-((d : ℝ) + 2)) := by
          rw [mul_one, ← Real.rpow_add hβ0]
          ring_nf
  have hsub : Set.Ioc B (2 * B) ⊆ Set.Ioi (1 : ℝ) := fun β hβ ↦ hB1.trans_lt hβ.1
  have hmono_set : ∫ β in Set.Ioc B (2 * B), f β ≤ ∫ β in Set.Ioi (1 : ℝ), f β :=
    setIntegral_mono_set hf_int (ae_restrict_of_forall_mem measurableSet_Ioi fun β hβ ↦
      mul_nonneg (rescaledKernel_nonneg (zero_lt_one.trans hβ).le unitGaussian_nonneg y)
        (Real.rpow_nonneg (zero_lt_one.trans hβ).le _))
      hsub.eventuallySubset
  let c_lo : ℝ := (2 * B) ^ (-((d : ℝ) + 2)) * Real.exp (-Real.pi)
  have hlow : ∀ β ∈ Set.Ioc B (2 * B), c_lo ≤ f β := by
    intro β hβ
    have hβ0 : 0 < β := hB0.trans hβ.1
    have hnorm : ‖β⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hβ0), inv_mul_le_iff₀ hβ0, mul_one]
      linarith [show ‖y‖ ≤ B by simp [B], hβ.1]
    have hnorm_sq : ‖β⁻¹ • y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (β⁻¹ • y)]
    have hexp : Real.exp (-Real.pi) ≤ unitGaussian d (β⁻¹ • y) := by
      rw [unitGaussian_apply, Real.exp_le_exp]
      nlinarith [Real.pi_pos]
    have hpow : (2 * B) ^ (-((d : ℝ) + 2)) ≤ β ^ (-(d : ℝ)) * β ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hβ0, show -(d : ℝ) + (-2 : ℝ) = -((d : ℝ) + 2) by ring]
      exact Real.rpow_le_rpow_of_nonpos hβ0 hβ.2 (by linarith)
    calc c_lo = (2 * B) ^ (-((d : ℝ) + 2)) * Real.exp (-Real.pi) := rfl
      _ ≤ (β ^ (-(d : ℝ)) * β ^ (-2 : ℝ)) * unitGaussian d (β⁻¹ • y) :=
          mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
      _ = f β := by simp [f, rescaledKernel_apply]; ring
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c_lo) (Set.Ioc B (2 * B)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hmono_on : ∫ _ in Set.Ioc B (2 * B), c_lo ≤ ∫ β in Set.Ioc B (2 * B), f β :=
    setIntegral_mono_on hconst_int (hf_int.mono_set hsub) measurableSet_Ioc hlow
  have hcalc : ∫ _ in Set.Ioc B (2 * B), c_lo =
      (Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2))⁻¹ * B ^ (-((d : ℝ) + 1)) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith),
      show 2 * B - B = B by ring]
    simp only [c_lo]
    rw [Real.mul_rpow (by norm_num) hB0.le, Real.rpow_neg (by norm_num), Real.exp_neg]
    have hBpow : B * B ^ (-((d : ℝ) + 2)) = B ^ (-((d : ℝ) + 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one B]
      rw [← Real.rpow_add hB0]
      ring_nf
    calc B * ((2 ^ ((d : ℝ) + 2))⁻¹ * B ^ (-((d : ℝ) + 2)) * (Real.exp Real.pi)⁻¹)
        = ((Real.exp Real.pi)⁻¹ * (2 ^ ((d : ℝ) + 2))⁻¹) * (B * B ^ (-((d : ℝ) + 2))) := by ring
      _ = (Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2))⁻¹ * B ^ (-((d : ℝ) + 1)) := by
          rw [hBpow, mul_inv]
  have hle : (Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2))⁻¹ * B ^ (-((d : ℝ) + 1)) ≤
      ∫ β in Set.Ioi (1 : ℝ), f β :=
    hcalc.symm.trans_le (hmono_on.trans hmono_set)
  calc B ^ (-((d : ℝ) + 1))
      = (Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2)) *
          ((Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2))⁻¹ * B ^ (-((d : ℝ) + 1))) := by
        field_simp
    _ ≤ (Real.exp Real.pi * (2 : ℝ) ^ ((d : ℝ) + 2)) * ∫ β in Set.Ioi (1 : ℝ), f β := by
        gcongr

/-- **Rapidly decaying convolution estimate against Gaussian superpositions.** For any dimension
`d`, radius `R ≥ 0`, bound `M ≥ 0`, drift `c_lam ≥ 0`, and scale bounds `0 < c_lo ≤ c_hi`, there
exists `C > 0` such that for any probability measure `μ` supported a.e. in `{u | ‖u‖ ≤ R}`, any
measurable `φ` with `|φ x| ≤ M (1 + ‖x‖)^(-(d+1))`, and scales `0 < eps ≤ 1`, `0 < s`,
`c_lo * s ≤ r ≤ c_hi * s`, `0 ≤ lam ≤ c_lam * eps⁻¹ * s`, the integral
`|∫ u, rescaledKernel d r φ (y - lam • u) ∂μ|` is bounded by
`C * M * eps ^ (-(d + 1)) * ∫ β in Set.Ioi 1, rescaledKernel d (β * s) (unitGaussian d) y * β⁻²`.
-/
theorem abs_integral_rescaledKernel_conv_le_superposition (d : ℕ) {R M c_lam c_lo c_hi : ℝ}
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hc_lam : 0 ≤ c_lam) (hc_lo : 0 < c_lo) (hc_hi : c_lo ≤ c_hi) :
    ∃ C > 0, ∀ {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
      {φ : EuclideanSpace ℝ (Fin d) → ℝ} {eps s r lam : ℝ},
      (∀ᵐ u ∂μ, ‖u‖ ≤ R) → Measurable φ →
      (∀ x, |φ x| ≤ M * (1 + ‖x‖) ^ (-((d : ℝ) + 1))) →
      0 < eps → eps ≤ 1 → 0 < s → c_lo * s ≤ r → r ≤ c_hi * s →
      0 ≤ lam → lam ≤ c_lam * eps⁻¹ * s → ∀ y : EuclideanSpace ℝ (Fin d),
        |∫ u, rescaledKernel d r φ (y - lam • u) ∂μ| ≤
          C * M * eps ^ (-((d : ℝ) + 1)) *
            ∫ β in Set.Ioi (1 : ℝ),
              rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) := by
  obtain ⟨C₀, hC₀, hsup⟩ := rpow_neg_add_one_le_integral_rescaledKernel d
  let K : ℝ := 1 + c_hi + c_lam * R
  have hc_hi_nn : 0 ≤ c_hi := (hc_lo.trans_le hc_hi).le
  have hK : 1 ≤ K := by
    have : 0 ≤ c_lam * R := mul_nonneg hc_lam hR
    linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  refine ⟨c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * C₀, by positivity, ?_⟩
  intro μ _ φ eps s r lam hμ hφm hφ heps0 heps1 hs hrlo hrhi hlam0 hlam1 y
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos hc_lo hs) hrlo
  have hpt : ∀ᵐ u ∂μ, ‖rescaledKernel d r φ (y - lam • u)‖ ≤
      c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * M * eps ^ (-((d : ℝ) + 1)) *
        (s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))) := by
    filter_upwards [hμ] with u hu
    rw [Real.norm_eq_abs, rescaledKernel_apply, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _)]
    have hr_pow : r ^ (-(d : ℝ)) ≤ c_lo ^ (-(d : ℝ)) * s ^ (-(d : ℝ)) := by
      rw [← Real.mul_rpow hc_lo.le hs.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hc_lo hs) hrlo (by simp)
    have hdecomp : s⁻¹ • y = (r / s) • (r⁻¹ • (y - lam • u)) + (lam / s) • u := by
      have h1 : (r / s) • (r⁻¹ • (y - lam • u)) = s⁻¹ • (y - lam • u) := by
        rw [smul_smul]
        congr 1
        field_simp [hr0.ne']
      rw [h1, smul_sub, smul_smul, show lam / s = s⁻¹ * lam by ring]
      abel
    have hnorm_le : 1 + ‖s⁻¹ • y‖ ≤
        (K * eps⁻¹) * (1 + ‖r⁻¹ • (y - lam • u)‖) := by
      have h1 : ‖s⁻¹ • y‖ ≤ (r / s) * ‖r⁻¹ • (y - lam • u)‖ + (lam / s) * ‖u‖ := by
        calc ‖s⁻¹ • y‖
            = ‖(r / s) • (r⁻¹ • (y - lam • u)) + (lam / s) • u‖ := by rw [hdecomp]
          _ ≤ ‖(r / s) • (r⁻¹ • (y - lam • u))‖ + ‖(lam / s) • u‖ := norm_add_le _ _
          _ = (r / s) * ‖r⁻¹ • (y - lam • u)‖ + (lam / s) * ‖u‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 hs)]
              congr 1
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlam0 hs.le)]
      have h2 : r / s ≤ c_hi := (div_le_iff₀ hs).2 hrhi
      have h3 : (lam / s) * ‖u‖ ≤ c_lam * R * eps⁻¹ := by
        have hlam_s : lam / s ≤ c_lam * eps⁻¹ := (div_le_iff₀ hs).2 hlam1
        calc (lam / s) * ‖u‖ ≤ (c_lam * eps⁻¹) * R :=
              mul_le_mul hlam_s hu (norm_nonneg u) (by positivity)
          _ = c_lam * R * eps⁻¹ := by ring
      have heps_ge : 1 ≤ eps⁻¹ := (one_le_inv₀ heps0).2 heps1
      have h4 : c_hi * ‖r⁻¹ • (y - lam • u)‖ ≤
          c_hi * eps⁻¹ * ‖r⁻¹ • (y - lam • u)‖ := by
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc_hi_nn heps_ge) (norm_nonneg _)
      have ha : 0 ≤ c_hi * eps⁻¹ := mul_nonneg hc_hi_nn (inv_nonneg.2 heps0.le)
      have hb : 0 ≤ (1 + c_lam * R) * eps⁻¹ * ‖r⁻¹ • (y - lam • u)‖ := by positivity
      calc 1 + ‖s⁻¹ • y‖
          ≤ 1 + c_hi * ‖r⁻¹ • (y - lam • u)‖ + c_lam * R * eps⁻¹ := by
            linarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (r⁻¹ • (y - lam • u)))]
        _ ≤ eps⁻¹ + c_hi * eps⁻¹ * ‖r⁻¹ • (y - lam • u)‖ + c_lam * R * eps⁻¹ := by linarith
        _ ≤ (1 + c_hi + c_lam * R) * eps⁻¹ +
              (1 + c_hi + c_lam * R) * eps⁻¹ * ‖r⁻¹ • (y - lam • u)‖ := by linarith
        _ = (K * eps⁻¹) * (1 + ‖r⁻¹ • (y - lam • u)‖) := by simp only [K]; ring
    have hrpow_le : (1 + ‖r⁻¹ • (y - lam • u)‖) ^ (-((d : ℝ) + 1)) ≤
        K ^ ((d : ℝ) + 1) * eps ^ (-((d : ℝ) + 1)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1)) := by
      have hpos1 : 0 < 1 + ‖r⁻¹ • (y - lam • u)‖ := by linarith [norm_nonneg (r⁻¹ • (y - lam • u))]
      have hpos2 : 0 < K * eps⁻¹ := mul_pos hK0 (inv_pos.2 heps0)
      have hmono := Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_le
        (show -((d : ℝ) + 1) ≤ 0 by linarith)
      rw [Real.mul_rpow hpos2.le hpos1.le, Real.mul_rpow hK0.le (inv_pos.2 heps0).le,
        Real.inv_rpow heps0.le, Real.rpow_neg heps0.le, inv_inv, Real.rpow_neg hK0.le] at hmono
      have hle' := mul_le_mul_of_nonneg_left hmono (Real.rpow_pos_of_pos hK0 ((d : ℝ) + 1)).le
      have hle'' := mul_le_mul_of_nonneg_left hle'
        (Real.rpow_pos_of_pos heps0 (-((d : ℝ) + 1))).le
      have hK_cancel : K ^ ((d : ℝ) + 1) * (K ^ ((d : ℝ) + 1))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hK0 _).ne'
      have heps_cancel : eps ^ (-((d : ℝ) + 1)) * eps ^ ((d : ℝ) + 1) = 1 := by
        rw [Real.rpow_neg heps0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos heps0 _).ne']
      calc (1 + ‖r⁻¹ • (y - lam • u)‖) ^ (-((d : ℝ) + 1))
          = (eps ^ (-((d : ℝ) + 1)) * eps ^ ((d : ℝ) + 1)) *
              (K ^ ((d : ℝ) + 1) * (K ^ ((d : ℝ) + 1))⁻¹) *
                (1 + ‖r⁻¹ • (y - lam • u)‖) ^ (-((d : ℝ) + 1)) := by
            rw [heps_cancel, hK_cancel, mul_one, one_mul]
        _ = eps ^ (-((d : ℝ) + 1)) * (K ^ ((d : ℝ) + 1) *
              ((K ^ ((d : ℝ) + 1))⁻¹ * eps ^ ((d : ℝ) + 1) *
                (1 + ‖r⁻¹ • (y - lam • u)‖) ^ (-((d : ℝ) + 1)))) := by ring
        _ ≤ eps ^ (-((d : ℝ) + 1)) *
              (K ^ ((d : ℝ) + 1) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))) := hle''
        _ = K ^ ((d : ℝ) + 1) * eps ^ (-((d : ℝ) + 1)) *
              (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1)) := by ring
    calc r ^ (-(d : ℝ)) * |φ (r⁻¹ • (y - lam • u))|
        ≤ (c_lo ^ (-(d : ℝ)) * s ^ (-(d : ℝ))) *
            (M * (1 + ‖r⁻¹ • (y - lam • u)‖) ^ (-((d : ℝ) + 1))) :=
          mul_le_mul hr_pow (hφ _) (abs_nonneg _) (by positivity)
      _ ≤ (c_lo ^ (-(d : ℝ)) * s ^ (-(d : ℝ))) *
            (M * (K ^ ((d : ℝ) + 1) * eps ^ (-((d : ℝ) + 1)) *
              (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1)))) := by
          gcongr
      _ = c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * M * eps ^ (-((d : ℝ) + 1)) *
            (s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))) := by ring
  have hint_bound : |∫ u, rescaledKernel d r φ (y - lam • u) ∂μ| ≤
      c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * M * eps ^ (-((d : ℝ) + 1)) *
        (s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))) := by
    have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun u ↦ rescaledKernel d r φ (y - lam • u)) hpt
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
      mul_one] using hnorm
  have hsup_s : s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1)) ≤
      C₀ * ∫ β in Set.Ioi (1 : ℝ),
        rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) := by
    have hscale : ∀ β ∈ Set.Ioi (1 : ℝ),
        s ^ (-(d : ℝ)) * (rescaledKernel d β (unitGaussian d) (s⁻¹ • y) * β ^ (-2 : ℝ)) =
          rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) := by
      intro β (hβ : 1 < β)
      rw [mul_comm β s, rescaledKernel_mul hs.le (zero_lt_one.trans hβ).le]
      rw [rescaledKernel_apply (t := s)]
      ring
    calc s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))
        ≤ s ^ (-(d : ℝ)) * (C₀ * ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel d β (unitGaussian d) (s⁻¹ • y) * β ^ (-2 : ℝ)) := by
          gcongr
          exact hsup (s⁻¹ • y)
      _ = C₀ * ∫ β in Set.Ioi (1 : ℝ),
            s ^ (-(d : ℝ)) *
              (rescaledKernel d β (unitGaussian d) (s⁻¹ • y) * β ^ (-2 : ℝ)) := by
          rw [integral_const_mul]
          ring
      _ = C₀ * ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) := by
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioi hscale
  calc |∫ u, rescaledKernel d r φ (y - lam • u) ∂μ|
      ≤ c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * M * eps ^ (-((d : ℝ) + 1)) *
          (s ^ (-(d : ℝ)) * (1 + ‖s⁻¹ • y‖) ^ (-((d : ℝ) + 1))) := hint_bound
    _ ≤ c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * M * eps ^ (-((d : ℝ) + 1)) *
          (C₀ * ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ)) := by gcongr
    _ = (c_lo ^ (-(d : ℝ)) * K ^ ((d : ℝ) + 1) * C₀) * M * eps ^ (-((d : ℝ) + 1)) *
          ∫ β in Set.Ioi (1 : ℝ),
            rescaledKernel d (β * s) (unitGaussian d) y * β ^ (-2 : ℝ) := by ring

/-- Pointwise polynomial decay bound `|unitGaussian d x| ≤ M * (1 + ‖x‖) ^ (-(d + 1))`. -/
theorem exists_bound_abs_unitGaussian_mul_rpow (d : ℕ) :
    ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |unitGaussian d x| ≤ M * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  obtain ⟨M, hM0, hM⟩ := exists_one_add_norm_pow_mul_unitGaussian_le d (d + 1)
  refine ⟨M, hM0, fun x ↦ ?_⟩
  have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpow_eq : ((1 + ‖x‖) ^ (d + 1) : ℝ) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) = 1 := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
  calc |unitGaussian d x|
      = ((1 + ‖x‖) ^ (d + 1) * unitGaussian d x) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
        rw [abs_of_pos (unitGaussian_pos x), mul_comm, ← mul_assoc,
          mul_comm ((1 + ‖x‖) ^ (-((d : ℝ) + 1))), hpow_eq, one_mul]
    _ ≤ M * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by gcongr; exact hM x

/-- Pointwise polynomial decay bound `|unitGaussianPartial d m x| ≤ M * (1 + ‖x‖) ^ (-(d + 1))`. -/
theorem exists_bound_abs_unitGaussianPartial_mul_rpow (d : ℕ) (m : Fin d) :
    ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin d),
      |unitGaussianPartial d m x| ≤ M * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
  obtain ⟨C, hC0, hC⟩ := exists_one_add_norm_pow_mul_unitGaussian_le d (d + 2)
  refine ⟨2 * Real.pi * C, by positivity, fun x ↦ ?_⟩
  have hpos : 0 < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpow_eq : ((1 + ‖x‖) ^ (d + 1) : ℝ) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) = 1 := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one, Real.rpow_neg hpos.le,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos hpos _).ne']
  have h1 : (1 + ‖x‖) ^ (d + 1) * |unitGaussianPartial d m x| ≤ 2 * Real.pi * C := by
    rw [unitGaussianPartial_apply, abs_mul, abs_mul,
      show |-2 * Real.pi| = 2 * Real.pi by rw [abs_of_neg (by linarith [Real.pi_pos])]; ring,
      abs_of_pos (unitGaussian_pos x)]
    have hxm : |x m| ≤ 1 + ‖x‖ := (PiLp.norm_apply_le x m).trans (by linarith)
    calc (1 + ‖x‖) ^ (d + 1) * (2 * Real.pi * |x m| * unitGaussian d x)
        ≤ (1 + ‖x‖) ^ (d + 1) * (2 * Real.pi * (1 + ‖x‖) * unitGaussian d x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxm (by positivity)) (unitGaussian_nonneg x))
            (by positivity)
      _ = 2 * Real.pi * ((1 + ‖x‖) ^ (d + 2) * unitGaussian d x) := by
          rw [pow_succ _ (d + 1)]
          ring
      _ ≤ 2 * Real.pi * C := mul_le_mul_of_nonneg_left (hC x) (by positivity)
  calc |unitGaussianPartial d m x|
      = ((1 + ‖x‖) ^ (d + 1) * |unitGaussianPartial d m x|) *
          (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by
        rw [mul_comm, ← mul_assoc, mul_comm ((1 + ‖x‖) ^ (-((d : ℝ) + 1))), hpow_eq, one_mul]
    _ ≤ (2 * Real.pi * C) * (1 + ‖x‖) ^ (-((d : ℝ) + 1)) := by gcongr

end GaussianSuperposition

/-! ### Hypergraph and Unit Cube Configuration Spaces -/

section ConfigurationSpaces

/-- Every point of `EuclideanSpace.unitCube d` has squared Euclidean norm at most `d`. -/
theorem mem_unitCube_norm_sq_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ EuclideanSpace.unitCube d) : ‖x‖ ^ 2 ≤ d := by
  rw [EuclideanSpace.norm_sq_eq]
  have hle : ∀ j : Fin d, ‖x j‖ ^ 2 ≤ 1 := fun j ↦ by
    have hj := (EuclideanSpace.mem_unitCube_iff.1 hx) j
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [hj.1, hj.2]
  calc ∑ j : Fin d, ‖x j‖ ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hle j
    _ = d := by simp

/-- Every point of `EuclideanSpace.unitCube d` has Euclidean norm at most `√d`. -/
theorem mem_unitCube_norm_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ EuclideanSpace.unitCube d) : ‖x‖ ≤ Real.sqrt d :=
  Real.le_sqrt_of_sq_le (mem_unitCube_norm_sq_le hx)

/-- The product ambient Euclidean space `∏_{i=1}^n ℝ^{kᵢ + 1}` for a tuple of simplex dimensions
`k : Fin n → ℕ`. -/
abbrev TargetSpace {n : ℕ} (k : Fin n → ℕ) : Type :=
  (i : Fin n) → EuclideanSpace ℝ (Fin (k i + 1))

/-- Definitional unfolding of `TargetSpace`. -/
lemma TargetSpace_def {n : ℕ} (k : Fin n → ℕ) :
    TargetSpace k = ((i : Fin n) → EuclideanSpace ℝ (Fin (k i + 1))) := rfl

/-- The product unit cube `∏_{i=1}^n [0, 1]^{kᵢ + 1}` inside `TargetSpace k`. -/
def unitCubeProd {n : ℕ} (k : Fin n → ℕ) : Set (TargetSpace k) :=
  Set.pi Set.univ fun i ↦ EuclideanSpace.unitCube (k i + 1)

/-- Definitional unfolding of `unitCubeProd`. -/
lemma unitCubeProd_def {n : ℕ} (k : Fin n → ℕ) :
    unitCubeProd k = Set.pi Set.univ fun i ↦ EuclideanSpace.unitCube (k i + 1) := rfl

/-- Membership characterization for `unitCubeProd`. -/
@[simp, grind =]
lemma mem_unitCubeProd_iff {n : ℕ} {k : Fin n → ℕ} {x : TargetSpace k} :
    x ∈ unitCubeProd k ↔ ∀ i : Fin n, x i ∈ EuclideanSpace.unitCube (k i + 1) := by
  simp [unitCubeProd_def]

/-- The product unit cube `unitCubeProd k` is measurable. -/
theorem measurableSet_unitCubeProd {n : ℕ} (k : Fin n → ℕ) : MeasurableSet (unitCubeProd k) :=
  MeasurableSet.univ_pi fun i ↦ EuclideanSpace.measurableSet_unitCube (k i + 1)

/-- The product unit cube `unitCubeProd k` has Lebesgue measure `1`. -/
theorem volume_unitCubeProd {n : ℕ} (k : Fin n → ℕ) : volume (unitCubeProd k) = 1 := by
  rw [unitCubeProd_def, volume_pi_pi]
  simp [EuclideanSpace.volume_unitCube]

/-- The product unit cube `unitCubeProd k` has real Lebesgue measure `1`. -/
theorem volume_real_unitCubeProd {n : ℕ} (k : Fin n → ℕ) : volume.real (unitCubeProd k) = 1 := by
  rw [measureReal_def, volume_unitCubeProd, ENNReal.toReal_one]

/-- The ambient configuration space `∏_{i=1}^n (ℝ^{kᵢ + 1})^{lᵢ + 1}` of `n`-tuples of
`(lᵢ + 1)`-point configurations. -/
abbrev ConfigSpace {n : ℕ} (k l : Fin n → ℕ) : Type :=
  (i : Fin n) → (Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))

/-- Definitional unfolding of `ConfigSpace`. -/
lemma ConfigSpace_def {n : ℕ} (k l : Fin n → ℕ) :
    ConfigSpace k l =
      ((i : Fin n) → (Fin (l i + 1) → EuclideanSpace ℝ (Fin (k i + 1)))) := rfl

/-- The set `ℋ_L` of hypergraph edges `h : (i : Fin n) → Fin (l i + 1)` picking one vertex
index from each of the `n` partition classes. -/
abbrev HypergraphIndex {n : ℕ} (l : Fin n → ℕ) : Type :=
  (i : Fin n) → Fin (l i + 1)

/-- Definitional unfolding of `HypergraphIndex`. -/
lemma HypergraphIndex_def {n : ℕ} (l : Fin n → ℕ) :
    HypergraphIndex l = ((i : Fin n) → Fin (l i + 1)) := rfl

/-- The hypergraph coordinate projection `Π_h x = (x₁^{h(1)}, ..., xₙ^{h(n)})` sending a
configuration `x : ConfigSpace k l` to `TargetSpace k`. -/
def simplexProj {n : ℕ} {k l : Fin n → ℕ} (h : HypergraphIndex l)
    (x : ConfigSpace k l) : TargetSpace k :=
  fun i ↦ x i (h i)

/-- Definitional unfolding of `simplexProj`. -/
lemma simplexProj_def {n : ℕ} {k l : Fin n → ℕ} (h : HypergraphIndex l)
    (x : ConfigSpace k l) : simplexProj h x = fun i ↦ x i (h i) := rfl

/-- Evaluation formula for `simplexProj`. -/
@[simp, grind =]
lemma simplexProj_apply {n : ℕ} {k l : Fin n → ℕ} (h : HypergraphIndex l)
    (x : ConfigSpace k l) (i : Fin n) : simplexProj h x i = x i (h i) := rfl

/-- The projection `simplexProj h` is continuous. -/
theorem continuous_simplexProj {n : ℕ} {k l : Fin n → ℕ} (h : HypergraphIndex l) :
    Continuous (simplexProj (k := k) (l := l) h) := by
  rw [show simplexProj (k := k) (l := l) h = fun x i ↦ x i (h i) from rfl]
  exact continuous_pi fun i ↦ (continuous_apply (h i)).comp (continuous_apply i)

/-- The projection `simplexProj h` is measurable. -/
theorem measurable_simplexProj {n : ℕ} {k l : Fin n → ℕ} (h : HypergraphIndex l) :
    Measurable (simplexProj (k := k) (l := l) h) :=
  (continuous_simplexProj h).measurable

/-- The total ambient dimension `∑_{i=1}^n (kᵢ + 1)` of `TargetSpace k`. -/
def totalDim {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (k i + 1)

/-- Definitional unfolding of `totalDim`. -/
lemma totalDim_def {n : ℕ} (k : Fin n → ℕ) :
    totalDim k = ∑ i : Fin n, (k i + 1) := rfl

/-- When `n = 0`, `totalDim k = 0`. -/
@[simp]
lemma totalDim_zero (k : Fin 0 → ℕ) : totalDim k = 0 := by
  simp [totalDim_def]

/-- When `0 < n`, `0 < totalDim k`. -/
lemma totalDim_pos {n : ℕ} (hn : 0 < n) (k : Fin n → ℕ) : 0 < totalDim k := by
  rw [totalDim_def]
  exact Finset.sum_pos (fun i _ ↦ Nat.succ_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The hypergraph edge count `κ = ∏_{i=1}^n (kᵢ + 1)`. -/
def kappaCount {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∏ i : Fin n, (k i + 1)

/-- Definitional unfolding of `kappaCount`. -/
lemma kappaCount_def {n : ℕ} (k : Fin n → ℕ) :
    kappaCount k = ∏ i : Fin n, (k i + 1) := rfl

/-- When `n = 0`, `kappaCount k = 1`. -/
@[simp]
lemma kappaCount_zero (k : Fin 0 → ℕ) : kappaCount k = 1 := by
  simp [kappaCount_def]

/-- The edge count `kappaCount k` is always strictly positive. -/
lemma kappaCount_pos {n : ℕ} (k : Fin n → ℕ) : 0 < kappaCount k := by
  rw [kappaCount_def]
  exact Finset.prod_pos fun i _ ↦ Nat.succ_pos _

/-- The cardinality of `HypergraphIndex k` equals `kappaCount k`. -/
lemma card_hypergraphIndex {n : ℕ} (k : Fin n → ℕ) :
    Fintype.card (HypergraphIndex k) = kappaCount k := by
  simp [kappaCount_def]

/-- The error-bound exponent sum `ϱ = ∑_{i=1}^n kᵢ (kᵢ + 2)`. -/
def varrhoSum {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, k i * (k i + 2)

/-- Definitional unfolding of `varrhoSum`. -/
lemma varrhoSum_def {n : ℕ} (k : Fin n → ℕ) :
    varrhoSum k = ∑ i : Fin n, k i * (k i + 2) := rfl

/-- When `n = 0`, `varrhoSum k = 0`. -/
@[simp]
lemma varrhoSum_zero (k : Fin 0 → ℕ) : varrhoSum k = 0 := by
  simp [varrhoSum_def]

end ConfigurationSpaces

end Papers.arxiv_2206_10004

end
end
