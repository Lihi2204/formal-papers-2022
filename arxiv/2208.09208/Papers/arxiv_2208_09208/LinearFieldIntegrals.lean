/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208 (v3),
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BoxFourier
public import PaperLib.Analysis.Fourier.BoxMomentLimits
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2208_09208.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Linear Electromagnetic Fields: Exact τ-Integrals, 2D Box-Fourier Moments, and Erratum 1

This module formalizes the exact `τ` and `(τ, η)` line-integral evaluations (Eq. (21),
Eq. (22)), reusable 2D box-Fourier coordinate-moment reductions on `Fourier.centeredBox`,
and Erratum 1 (Eq. (20) and Appendix A Eq. (A1)) of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v3`, Phys. Rev. A 106, 052213
(2022)) on canonical `Mathlib`, `PaperLib.Analysis.Fourier.BoxFourier`,
`PaperLib.Analysis.Fourier.BoxMomentLimits`, and `Papers.arxiv_2208_09208.Defs` carriers
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_09208.linearElectricField3D`,
  `Papers.arxiv_2208_09208.tauIntegral_linearElectric_eq`,
  `Papers.arxiv_2208_09208.tauIntegral_linearElectricField3D_eq`,
  `Papers.arxiv_2208_09208.tauIntegral_linearMagnetic_first_eq`,
  `Papers.arxiv_2208_09208.tauIntegral_linearMagnetic_second_eq`,
  `Papers.arxiv_2208_09208.tauEtaIntegral_linearMagnetic_quad_eq`: analytical `τ` and `(τ, η)`
  line-integral evaluations for Eq. (21) and Eq. (22).
* `Papers.arxiv_2208_09208.integrableOn_centeredBox2D_of_continuous`,
  `Papers.arxiv_2208_09208.boxIntegral2D_tsum_eq_sum_boxFourierCoeff`,
  `Papers.arxiv_2208_09208.boxIntegral2D_tsum_eq_tsum_boxFourierCoeff`,
  `Papers.arxiv_2208_09208.boxFourierCoeff2D_coord0_one`,
  `Papers.arxiv_2208_09208.boxFourierCoeff2D_coord1_one`,
  `Papers.arxiv_2208_09208.boxFourierCoeff2D_coord1_sq`,
  `Papers.arxiv_2208_09208.boxFourierCoeff2D_coord0_mul_coord1`,
  `Papers.arxiv_2208_09208.shifted_support_finite2D`,
  `Papers.arxiv_2208_09208.summable_shifted_mode2`,
  `Papers.arxiv_2208_09208.sum_mode2_axis0_eq_tsum`,
  `Papers.arxiv_2208_09208.sum_mode2_axis1_eq_tsum`,
  `Papers.arxiv_2208_09208.tsum_mode2_axis0_eq_tsum`,
  `Papers.arxiv_2208_09208.tsum_mode2_axis1_eq_tsum`: 2D box-Fourier evaluation lemmas shared
  with `Papers.arxiv_2208_09208.LinearFields`.
* `Papers.arxiv_2208_09208.mathcalTLinear`, `Papers.arxiv_2208_09208.mathcalTLinearPrinted`,
  `Papers.arxiv_2208_09208.tauendRepairedRHS`, `Papers.arxiv_2208_09208.tauendPrintedRHS`,
  `Papers.arxiv_2208_09208.mathcalTLinear_eq_tauendRepaired`,
  `Papers.arxiv_2208_09208.mathcalTLinearPrinted_eq_tauendPrinted`,
  `Papers.arxiv_2208_09208.erratum1_taulin_tauend_sign_counterexample`: Erratum 1 sign repair
  for Eq. (20) and Eq. (A1) and explicit counterexample.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v3`):
* Section III.A, Eq. (20), Eq. (21), Eq. (22):
  `mathcalTLinear`, `tauIntegral_linearElectric_eq`, `tauIntegral_linearMagnetic_first_eq`,
  `tauIntegral_linearMagnetic_second_eq`, `tauEtaIntegral_linearMagnetic_quad_eq`.
* Appendix A, Eq. (A1): `tauendRepairedRHS`, `tauendPrintedRHS`,
  `mathcalTLinear_eq_tauendRepaired`, `mathcalTLinearPrinted_eq_tauendPrinted`,
  `erratum1_taulin_tauend_sign_counterexample`.

## Formalization Notes

* **Erratum 1 (Eq. (20) line 638 and Eq. (A1) lines 1122, 1129)**: substituting
  Eq. (16) into Eq. (15) gives `+ e / (2 i ℏ)` in `{\cal T}` (not `- e / (2 i ℏ)` as
  printed in Eq. (20)) and `+ e E_x x`, `+ e E_y y` in Eq. (A1) (consistent with
  the `- e E_x x` and `- e E_y y` signs on the right-hand side of Eq. (18) and
  Eq. (23)).
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2208_09208

/-! ### Section 1: Exact 2D Linear-EM `τ` and `(τ, η)` Integrals -/

section LinearEMTauIntegrals

/-- Three-dimensional embedding `E(x, y, z) = (E_x x, E_y y, 0)` of the planar linear electric
field `linearElectricField2D`. -/
def linearElectricField3D (Ex Ey : ℝ) (x : Vec3) : Vec3 :=
  ![Ex * x 0, Ey * x 1, 0]

/-- Coordinate evaluation of `linearElectricField3D`. -/
@[simp] theorem linearElectricField3D_apply (Ex Ey : ℝ) (x : Vec3) :
    linearElectricField3D Ex Ey x = ![Ex * x 0, Ey * x 1, 0] := by
  rw [linearElectricField3D]

private lemma intervalIntegral_linear_symm (a b : ℝ) :
    ∫ τ in (-1 : ℝ)..1, (a + b * τ) = 2 * a := by
  have hint_a : IntervalIntegrable (fun _ : ℝ ↦ a) volume (-1) 1 := intervalIntegrable_const
  have hint_b : IntervalIntegrable (fun τ : ℝ ↦ b * τ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add hint_a hint_b, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id]
  norm_num

private lemma intervalIntegral_tau_linear_symm (a b : ℝ) :
    ∫ τ in (-1 : ℝ)..1, (τ / 2) * (a + b * τ) = b / 3 := by
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (a / 2) * τ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable (fun τ : ℝ ↦ (b / 2) * τ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (-1) 1
  have heq : (fun τ : ℝ ↦ (τ / 2) * (a + b * τ)) =
      fun τ ↦ (a / 2) * τ + (b / 2) * τ ^ 2 := funext fun τ ↦ by ring
  rw [heq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num; ring

/-- Exact `τ`-integral for the 2D linear electric field (Eq. (21)): the `τ`-linear term
integrates to `0` on `[-1, 1]`. -/
theorem tauIntegral_linearElectric_eq (Ex Ey : ℝ) (x s : Vec2) :
    ∫ τ in (-1 : ℝ)..1,
      (s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2))) =
      2 * (Ex * x 0 * s 0 + Ey * x 1 * s 1) := by
  have heq : (fun τ : ℝ ↦
      s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2))) =
      fun τ ↦ (Ex * x 0 * s 0 + Ey * x 1 * s 1) +
        ((Ex * s 0 ^ 2 + Ey * s 1 ^ 2) / 2) * τ := funext fun τ ↦ by ring
  rw [heq, intervalIntegral_linear_symm]

/-- 3D embedded dot-product form of `tauIntegral_linearElectric_eq` using
`linearElectricField3D`. -/
theorem tauIntegral_linearElectricField3D_eq (Ex Ey : ℝ) (x s : Vec2) :
    ∫ τ in (-1 : ℝ)..1,
      (![s 0, s 1, 0] ⬝ᵥ
        linearElectricField3D Ex Ey ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0]) =
      2 * (Ex * x 0 * s 0 + Ey * x 1 * s 1) := by
  have heq : (fun τ : ℝ ↦
      (![s 0, s 1, 0] ⬝ᵥ
        linearElectricField3D Ex Ey ![x 0 + s 0 * τ / 2, x 1 + s 1 * τ / 2, 0])) =
      fun τ ↦ s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2)) := by
    ext τ
    simp [linearElectricField3D_apply, dotProduct, Fin.sum_univ_three]
  rw [heq, tauIntegral_linearElectric_eq]

private lemma cross_linearMagnetic_dot (B₀ B₁ y u v : ℝ) (s' : Vec3) :
    (s' ⨯₃ ![0, 0, linearMagneticScalar B₀ B₁ y]) ⬝ᵥ ![u, v, 0] =
      linearMagneticScalar B₀ B₁ y * (u * s' 1 - v * s' 0) := by
  simp only [dotProduct, cross_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.isValue]
  dsimp
  ring

/-- Exact `τ`-integral for the first magnetic term (Eq. (22), line 682):
`∫_{-1}^1 (s' × B(x + s' τ / 2)) · (P / m) dτ = 2 B(y) (P_x s'_y - P_y s'_x) / m`. -/
theorem tauIntegral_linearMagnetic_first_eq (B₀ B₁ m : ℝ) (x' P : Vec2) (s' : Vec3) :
    ∫ τ in (-1 : ℝ)..1,
      (s' ⨯₃ linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0]) ⬝ᵥ
        ![P 0 / m, P 1 / m, 0] =
      2 * linearMagneticScalar B₀ B₁ (x' 1) * (P 0 * s' 1 - P 1 * s' 0) / m := by
  have heq : (fun τ : ℝ ↦
      (s' ⨯₃ linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0]) ⬝ᵥ
        ![P 0 / m, P 1 / m, 0]) =
      fun τ ↦ linearMagneticScalar B₀ B₁ (x' 1) * (P 0 / m * s' 1 - P 1 / m * s' 0) +
        (B₁ * s' 1 / 2 * (P 0 / m * s' 1 - P 1 / m * s' 0)) * τ := by
    ext τ
    have hx1 : (![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0] : Vec3) 1 =
        x' 1 + s' 1 * τ / 2 := rfl
    rw [linearMagneticField3D_apply, hx1, cross_linearMagnetic_dot,
      linearMagneticScalar_def B₀ B₁ (x' 1 + s' 1 * τ / 2), linearMagneticScalar_def B₀ B₁ (x' 1)]
    ring
  rw [heq, intervalIntegral_linear_symm]
  ring

/-- Exact `τ`-integral for the second magnetic gradient term (Eq. (22), lines 689–695):
`-(e / (2 m)) ∫_{-1}^1 (τ / 2) (s' × B(x + s' τ / 2)) · (g_x, g_y, 0) dτ =`
`-(B₁ e / (12 m)) (s'_y² g_x - s'_y s'_x g_y)`. -/
theorem tauIntegral_linearMagnetic_second_eq (B₀ B₁ e m gx gy : ℝ) (x' : Vec2) (s' : Vec3) :
    -(e / (2 * m)) * ∫ τ in (-1 : ℝ)..1,
      (τ / 2) *
        ((s' ⨯₃ linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0]) ⬝ᵥ
          ![gx, gy, 0]) =
      -(B₁ * e / (12 * m)) * (s' 1 ^ 2 * gx - s' 1 * s' 0 * gy) := by
  have heq : (fun τ : ℝ ↦ (τ / 2) *
      ((s' ⨯₃ linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0]) ⬝ᵥ
        ![gx, gy, 0])) =
      fun τ ↦ (τ / 2) *
        (linearMagneticScalar B₀ B₁ (x' 1) * (gx * s' 1 - gy * s' 0) +
          (B₁ * s' 1 / 2 * (gx * s' 1 - gy * s' 0)) * τ) := by
    ext τ
    have hx1 : (![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0] : Vec3) 1 =
        x' 1 + s' 1 * τ / 2 := rfl
    rw [linearMagneticField3D_apply, hx1, cross_linearMagnetic_dot,
      linearMagneticScalar_def B₀ B₁ (x' 1 + s' 1 * τ / 2), linearMagneticScalar_def B₀ B₁ (x' 1)]
    ring
  rw [heq, intervalIntegral_tau_linear_symm]
  ring

/-- Exact `(τ, η)` double integral for the quadratic magnetic term (Eq. (22), lines
698–702):
`(e² / (4 m i ℏ)) ∫_{-1}^1 ∫_{-1}^1 (τ / 2) (s × B(x + s η / 2)) · (s × B(x + s τ / 2)) dη dτ =`
`(e² B₁ B(y) / (12 m i ℏ)) (s_y³ + s_x² s_y)`. -/
theorem tauEtaIntegral_linearMagnetic_quad_eq (B₀ B₁ e m ℏ : ℝ) (x' s' : Vec2) :
    (((e ^ 2 : ℝ) : ℂ) / (4 * (m : ℂ) * Complex.I * (ℏ : ℂ))) *
      ∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1,
        (((τ / 2) *
          ((![s' 0, s' 1, 0] ⨯₃
            linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * η / 2, x' 1 + s' 1 * η / 2, 0]) ⬝ᵥ
            (![s' 0, s' 1, 0] ⨯₃
              linearMagneticField3D B₀ B₁
                ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0])) : ℝ) : ℂ) =
      ((e ^ 2 * B₁ * linearMagneticScalar B₀ B₁ (x' 1) : ℝ) : ℂ) /
        (12 * (m : ℂ) * Complex.I * (ℏ : ℂ)) *
        ((s' 1 : ℂ) ^ 3 + (s' 0 : ℂ) ^ 2 * (s' 1 : ℂ)) := by
  let Q : ℝ → ℝ → ℝ := fun τ η ↦ (τ / 2) *
    ((![s' 0, s' 1, 0] ⨯₃
      linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * η / 2, x' 1 + s' 1 * η / 2, 0]) ⬝ᵥ
      (![s' 0, s' 1, 0] ⨯₃
        linearMagneticField3D B₀ B₁ ![x' 0 + s' 0 * τ / 2, x' 1 + s' 1 * τ / 2, 0]))
  have hQ (τ η : ℝ) : Q τ η = (τ / 2) *
      (linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * η / 2) *
        linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2)) := by
    dsimp [Q]
    simp only [linearMagneticField3D_apply, dotProduct, cross_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.isValue]
    dsimp
    ring
  have hreal_inner (τ : ℝ) : (∫ η in (-1 : ℝ)..1, Q τ η) =
      2 * (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
        linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2) := by
    have heq : (fun η ↦ Q τ η) = fun η ↦
        (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
          linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2) +
        ((τ / 2) * (B₁ * s' 1 / 2) *
          linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2)) * η := by
      ext η
      rw [hQ, linearMagneticScalar_def B₀ B₁ (x' 1 + s' 1 * η / 2),
        linearMagneticScalar_def B₀ B₁ (x' 1)]
      ring
    rw [heq, intervalIntegral_linear_symm]
    ring
  have hreal_outer :
      (∫ τ in (-1 : ℝ)..1, 2 * (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
        linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2)) =
      (B₁ * linearMagneticScalar B₀ B₁ (x' 1) / 3) * (s' 1 ^ 3 + s' 0 ^ 2 * s' 1) := by
    have heq : (fun τ : ℝ ↦ 2 * (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
          linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2)) =
        fun τ ↦ (τ / 2) *
          (2 * linearMagneticScalar B₀ B₁ (x' 1) ^ 2 * (s' 1 ^ 2 + s' 0 ^ 2) +
            (B₁ * linearMagneticScalar B₀ B₁ (x' 1) * s' 1 * (s' 1 ^ 2 + s' 0 ^ 2)) * τ) := by
      ext τ
      rw [linearMagneticScalar_def B₀ B₁ (x' 1 + s' 1 * τ / 2),
        linearMagneticScalar_def B₀ B₁ (x' 1)]
      ring
    rw [heq, intervalIntegral_tau_linear_symm]
    ring
  have hinner_c (τ : ℝ) : (∫ η in (-1 : ℝ)..1, (Q τ η : ℂ)) =
      ((2 * (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
        linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2) : ℝ) : ℂ) := by
    have hcont : Continuous fun η ↦ Q τ η := by
      have hpol : (fun η ↦ Q τ η) = fun η ↦ (τ / 2) *
          (linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * η / 2) *
            linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2)) :=
        funext fun η ↦ hQ τ η
      rw [hpol]; simp only [linearMagneticScalar_def]; fun_prop
    rw [← Complex.ofRealCLM_apply]
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) (-1) 1)
    simpa only [Complex.ofRealCLM_apply, hreal_inner τ] using hcomm
  have hint_c : (∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (Q τ η : ℂ)) =
      ((B₁ * linearMagneticScalar B₀ B₁ (x' 1) / 3 *
        (s' 1 ^ 3 + s' 0 ^ 2 * s' 1) : ℝ) : ℂ) := by
    simp_rw [hinner_c]
    have hcont_outer : Continuous fun τ : ℝ ↦
        2 * (τ / 2) * linearMagneticScalar B₀ B₁ (x' 1) *
          linearMagneticScalar B₀ B₁ (x' 1 + s' 1 * τ / 2) * (s' 1 ^ 2 + s' 0 ^ 2) := by
      simp only [linearMagneticScalar_def]; fun_prop
    have hcomm := Complex.ofRealCLM.intervalIntegral_comp_comm
      (hcont_outer.intervalIntegrable (μ := volume) (-1) 1)
    simpa only [Complex.ofRealCLM_apply, hreal_outer] using hcomm
  change (((e ^ 2 : ℝ) : ℂ) / (4 * (m : ℂ) * Complex.I * (ℏ : ℂ))) *
    ∫ τ in (-1 : ℝ)..1, ∫ η in (-1 : ℝ)..1, (Q τ η : ℂ) = _
  rw [hint_c]
  push_cast
  have h12 : (4 * (m : ℂ) * Complex.I * (ℏ : ℂ)) * 3 =
      12 * (m : ℂ) * Complex.I * (ℏ : ℂ) := by ring
  rw [← h12]
  by_cases hzero : 4 * (m : ℂ) * Complex.I * (ℏ : ℂ) = 0
  · simp [hzero]
  · field_simp [hzero]

end LinearEMTauIntegrals

/-! ### Section 2: 2D Box-Fourier Evaluation Helpers & Erratum 1 (Eq. (20)/Eq. (A1))
-/

section BoxFourierAndErratum1

/-- Every continuous function `f : Vec2 → ℂ` is integrable on `Fourier.centeredBox L`. -/
theorem integrableOn_centeredBox2D_of_continuous {L : Vec2} {f : Vec2 → ℂ}
    (hf : Continuous f) : IntegrableOn f (Fourier.centeredBox L) := by
  let boxIcc : Set Vec2 := Set.univ.pi fun i ↦ Set.Icc (-(L i / 2)) (L i / 2)
  have hcompact : IsCompact boxIcc := isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact hcompact).mono_set
    fun s hs _ _ ↦ Set.Ioo_subset_Icc_self (Fourier.mem_centeredBox.1 hs _)

private lemma exp_neg_momentum_eq_star_boxFourierMode {ℏ : ℝ} (hℏ : ℏ ≠ 0) (L : Vec2)
    (k : Mode2) (s : Vec2) :
    Complex.exp (-Complex.I *
      ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
        (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) =
      star (Fourier.boxFourierMode L k s) := by
  rw [Fourier.star_boxFourierMode, Fourier.boxFourierMode_apply]
  congr 1
  simp only [discreteMomentumStep2D_def, Fourier.boxWaveVector_apply, Fin.sum_univ_two,
    Pi.neg_apply, Int.cast_neg]
  push_cast
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  field_simp [hℏC]
  ring

private lemma boxVolume_vec2_eq (L : Vec2) : Fourier.boxVolume L = L 0 * L 1 := by
  rw [Fourier.boxVolume_def, Fin.prod_univ_two]

/-- A finitely supported 2D Fourier expansion weighted by a continuous `g : Vec2 → ℂ` integrates
over `Fourier.centeredBox L` to the corresponding finite sum of `Fourier.boxFourierCoeff`s. -/
theorem boxIntegral2D_tsum_eq_sum_boxFourierCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    {g : Vec2 → ℂ} (hg : Continuous g) {c : Mode2 → ℂ} {S : Finset Mode2}
    (hS : ∀ k ∉ S, c k = 0) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        ∑' k : Mode2,
          Complex.exp (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
            g s * c k =
      ∑ k ∈ S, Fourier.boxFourierCoeff L g k * c k := by
  have hsum_eq (s : Vec2) :
      (∑' k : Mode2,
        Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          g s * c k) =
        ∑ k ∈ S, (star (Fourier.boxFourierMode L k s) * g s) * c k := by
    rw [tsum_eq_sum (s := S) (fun k hk ↦ by simp [hS k hk])]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [exp_neg_momentum_eq_star_boxFourierMode hℏ]
  simp_rw [hsum_eq]
  have hint (k : Mode2) (_ : k ∈ S) :
      IntegrableOn (fun s : Vec2 ↦ (star (Fourier.boxFourierMode L k s) * g s) * c k)
        (Fourier.centeredBox L) := by
    refine integrableOn_centeredBox2D_of_continuous ?_
    have hcont_m : Continuous (fun s : Vec2 ↦ star (Fourier.boxFourierMode L k s)) :=
      continuous_star.comp (Fourier.continuous_boxFourierMode L k)
    exact (hcont_m.mul hg).mul continuous_const
  rw [MeasureTheory.integral_finsetSum S hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, Fourier.boxFourierCoeff_def, real_smul,
    Complex.ofReal_inv, boxVolume_vec2_eq]
  simp_rw [smul_eq_mul]
  ring

/-- Integrability of a finitely supported 2D exponential series weighted by a continuous function
`g` on `Fourier.centeredBox L`. -/
theorem integrableOn_centeredBox2D_tsum_mul (ℏ : ℝ) {L : Vec2} {g : Vec2 → ℂ} (hg : Continuous g)
    {c : Mode2 → ℂ} {S : Finset Mode2} (hc : ∀ k ∉ S, c k = 0) (α : ℂ) :
    IntegrableOn (fun s : Vec2 ↦ α * ∑' k : Mode2,
      Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        g s * c k) (Fourier.centeredBox L) := by
  have hrew (s : Vec2) :
      (∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) * g s * c k) =
      ∑ k ∈ S, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) * g s * c k :=
    tsum_eq_sum (s := S) (fun k hk ↦ by simp [hc k hk])
  simp_rw [hrew]
  refine integrableOn_centeredBox2D_of_continuous ?_
  have hsum_c : Continuous fun s : Vec2 ↦ ∑ k ∈ S, Complex.exp (-Complex.I *
      ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
        (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) * g s * c k := by
    fun_prop
  exact continuous_const.mul hsum_c

private lemma boxFourierCoeff2D_coord_one {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2} (hL : ∀ j, 0 < L j)
    (i : Fin 2) (k : Mode2) :
    Fourier.boxFourierCoeff L (fun s : Vec2 ↦ (s i : ℂ)) k =
      if ∀ j : Fin 2, j ≠ i → k j = 0 then
        (if k i = 0 then 0 else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k i) /
            ((k i : ℂ) * (discreteMomentumStep2D ℏ L i : ℂ)))
      else 0 := by
  have hbm : ((L i : ℂ)⁻¹ * ∫ t in (-(L i / 2))..(L i / 2),
        Complex.exp (-Complex.I * (Fourier.boxWaveVector L k i * t : ℝ)) * (t : ℂ)) =
      Fourier.boxMoment (L i) 1 (k i) := by
    simpa only [Fourier.boxWaveVector_apply, pow_one] using
      Fourier.boxMoment_eq_waveVector_integral (L i) 1 (k i)
  have hLi : (L i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL i).ne'
  rw [Fourier.boxFourierCoeff_coord_apply (L := L) hL i (fun t : ℝ ↦ (t : ℂ)) k,
    hbm, Fourier.boxMoment_one (hL i) (k i)]
  by_cases hcond : ∀ j : Fin 2, j ≠ i → k j = 0 <;> by_cases hki : k i = 0
  · split_ifs; rfl
  · split_ifs
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hkiC : (k i : ℂ) ≠ 0 := Int.cast_ne_zero.2 hki
    simp only [discreteMomentumStep2D_def]; push_cast; field_simp [hLi, hℏC, hpi, hkiC]
  · split_ifs; rfl
  · split_ifs; rfl

/-- Normalized 2D box Fourier coefficient of `s ↦ (s 0 : ℂ)`. -/
theorem boxFourierCoeff2D_coord0_one {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2} (hL : ∀ i, 0 < L i)
    (k : Mode2) :
    Fourier.boxFourierCoeff L (fun s : Vec2 ↦ (s 0 : ℂ)) k =
      if k 1 = 0 then
        (if k 0 = 0 then 0 else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 0) /
            ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ)))
      else 0 := by
  have hcond : (∀ j : Fin 2, j ≠ 0 → k j = 0) ↔ k 1 = 0 :=
    ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩
  rw [boxFourierCoeff2D_coord_one hℏ hL 0 k]
  by_cases hk1 : k 1 = 0 <;> simp [hcond, hk1]

/-- Normalized 2D box Fourier coefficient of `s ↦ (s 1 : ℂ)`. -/
theorem boxFourierCoeff2D_coord1_one {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2} (hL : ∀ i, 0 < L i)
    (k : Mode2) :
    Fourier.boxFourierCoeff L (fun s : Vec2 ↦ (s 1 : ℂ)) k =
      if k 0 = 0 then
        (if k 1 = 0 then 0 else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 1) /
            ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))
      else 0 := by
  have hcond : (∀ j : Fin 2, j ≠ 1 → k j = 0) ↔ k 0 = 0 :=
    ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩
  rw [boxFourierCoeff2D_coord_one hℏ hL 1 k]
  by_cases hk0 : k 0 = 0 <;> simp [hcond, hk0]

/-- Normalized 2D box Fourier coefficient of `s ↦ (s 1 : ℂ) ^ 2`. -/
theorem boxFourierCoeff2D_coord1_sq {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2} (hL : ∀ i, 0 < L i)
    (k : Mode2) :
    Fourier.boxFourierCoeff L (fun s : Vec2 ↦ (s 1 : ℂ) ^ 2) k =
      if k 0 = 0 then
        (if k 1 = 0 then (L 1 : ℂ) ^ 2 / 12 else
          2 * (ℏ : ℂ) ^ 2 * (-1 : ℂ) ^ (k 1) /
            ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)) ^ 2)
      else 0 := by
  have hcond : (∀ j : Fin 2, j ≠ 1 → k j = 0) ↔ k 0 = 0 :=
    ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ by fin_cases j <;> simp_all⟩
  have hbm : ((L 1 : ℂ)⁻¹ * ∫ t in (-(L 1 / 2))..(L 1 / 2),
        Complex.exp (-Complex.I * (Fourier.boxWaveVector L k 1 * t : ℝ)) * (t : ℂ) ^ 2) =
      Fourier.boxMoment (L 1) 2 (k 1) := by
    simpa only [Fourier.boxWaveVector_apply] using
      Fourier.boxMoment_eq_waveVector_integral (L 1) 2 (k 1)
  have hL1 : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 1).ne'
  rw [Fourier.boxFourierCoeff_coord_apply (L := L) hL 1 (fun t : ℝ ↦ (t : ℂ) ^ 2) k,
    hbm, Fourier.boxMoment_two (hL 1) (k 1)]
  by_cases hk0 : k 0 = 0 <;> by_cases hk1 : k 1 = 0
  · have hfa : ∀ j : Fin 2, j ≠ 1 → k j = 0 := hcond.2 hk0
    split_ifs; rfl
  · have hfa : ∀ j : Fin 2, j ≠ 1 → k j = 0 := hcond.2 hk0
    split_ifs
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hk1C : (k 1 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk1
    simp only [discreteMomentumStep2D_def]; push_cast; field_simp [hL1, hℏC, hpi, hk1C]
  · have hnfa : ¬ ∀ j : Fin 2, j ≠ 1 → k j = 0 := mt hcond.1 hk0
    split_ifs; rfl
  · have hnfa : ¬ ∀ j : Fin 2, j ≠ 1 → k j = 0 := mt hcond.1 hk0
    split_ifs; rfl

/-- Normalized 2D box Fourier coefficient of `s ↦ (s 0 : ℂ) * (s 1 : ℂ)`. -/
theorem boxFourierCoeff2D_coord0_mul_coord1 {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    (hL : ∀ i, 0 < L i) (k : Mode2) :
    Fourier.boxFourierCoeff L (fun s : Vec2 ↦ (s 0 : ℂ) * (s 1 : ℂ)) k =
      if k 0 = 0 ∨ k 1 = 0 then 0 else
        -((ℏ : ℂ) ^ 2) *
          (((-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
            ((-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))) := by
  have h1 := Fourier.boxFourierCoeff_coord_mul_apply (L := L) hL (i := (0 : Fin 2))
    (j := (1 : Fin 2)) (by decide) (fun t : ℝ ↦ (t : ℂ)) (fun t : ℝ ↦ (t : ℂ)) k
  have hcond : ∀ m : Fin 2, m ≠ 0 → m ≠ 1 → k m = 0 := fun m hm0 hm1 ↦ by
    fin_cases m <;> simp_all
  have hbm0 : ((L 0 : ℂ)⁻¹ * ∫ t in (-(L 0 / 2))..(L 0 / 2),
        Complex.exp (-Complex.I * (Fourier.boxWaveVector L k 0 * t : ℝ)) * (t : ℂ)) =
      Fourier.boxMoment (L 0) 1 (k 0) := by
    simpa only [Fourier.boxWaveVector_apply, pow_one] using
      Fourier.boxMoment_eq_waveVector_integral (L 0) 1 (k 0)
  have hbm1 : ((L 1 : ℂ)⁻¹ * ∫ t in (-(L 1 / 2))..(L 1 / 2),
        Complex.exp (-Complex.I * (Fourier.boxWaveVector L k 1 * t : ℝ)) * (t : ℂ)) =
      Fourier.boxMoment (L 1) 1 (k 1) := by
    simpa only [Fourier.boxWaveVector_apply, pow_one] using
      Fourier.boxMoment_eq_waveVector_integral (L 1) 1 (k 1)
  have hL0 : (L 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 0).ne'
  have hL1 : (L 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hL 1).ne'
  rw [h1, hbm0, hbm1, Fourier.boxMoment_one (hL 0) (k 0), Fourier.boxMoment_one (hL 1) (k 1)]
  by_cases hk0 : k 0 = 0 <;> by_cases hk1 : k 1 = 0
  · have hc01 : k 0 = 0 ∨ k 1 = 0 := Or.inl hk0
    split_ifs; simp_all
  · have hc01 : k 0 = 0 ∨ k 1 = 0 := Or.inl hk0
    split_ifs; simp_all
  · have hc01 : k 0 = 0 ∨ k 1 = 0 := Or.inr hk1
    split_ifs; simp_all
  · have hk01 : ¬ (k 0 = 0 ∨ k 1 = 0) := fun h ↦ h.elim hk0 hk1
    split_ifs
    have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hk0C : (k 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk0
    have hk1C : (k 1 : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk1
    simp only [discreteMomentumStep2D_def]; push_cast
    field_simp [hL0, hL1, hℏC, hpi, hk0C, hk1C]
    rw [Complex.I_sq]

/-- Finiteness of the shifted mode support `k ↦ g (M - k) x` from finite support of `g · x`. -/
theorem shifted_support_finite2D {M : Mode2} {x : Vec2} {g : Mode2 → Vec2 → ℂ}
    (hg : (Function.support fun K : Mode2 ↦ g K x).Finite) :
    (Function.support fun k : Mode2 ↦ g (M - k) x).Finite :=
  hg.preimage (fun _ _ _ _ h ↦ sub_right_inj.1 h)

/-- Summability of the shifted mode family `k ↦ g (M - k) x` from summability of `g · x`. -/
theorem summable_shifted_mode2 {M : Mode2} {x : Vec2} {g : Mode2 → Vec2 → ℂ}
    (hg : Summable fun K : Mode2 ↦ g K x) :
    Summable fun k : Mode2 ↦ g (M - k) x :=
  (Equiv.subLeft M).summable_iff.2 hg

/-- Summable 2D Fourier expansion weighted by a continuous `g : Vec2 → ℂ` integrates over
`Fourier.centeredBox L` to the corresponding infinite sum of `Fourier.boxFourierCoeff`s. -/
theorem boxIntegral2D_tsum_eq_tsum_boxFourierCoeff {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    {g : Vec2 → ℂ} (hg : Continuous g) {c : Mode2 → ℂ} (hc : Summable c) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ * ∫ s in Fourier.centeredBox L,
        ∑' k : Mode2,
          Complex.exp (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
            g s * c k =
      ∑' k : Mode2, Fourier.boxFourierCoeff L g k * c k := by
  let boxIcc : Set Vec2 := Set.univ.pi fun i ↦ Set.Icc (-(L i / 2)) (L i / 2)
  have hcompact : IsCompact boxIcc := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M_g0, hMg0_bd⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  let M_g : ℝ := max M_g0 0
  have hMg : ∀ s ∈ boxIcc, ‖g s‖ ≤ M_g := fun s hs ↦ (hMg0_bd s hs).trans (le_max_left _ _)
  have hMg0 : 0 ≤ M_g := le_max_right _ _
  have hcnorm : Summable fun k : Mode2 ↦ ‖c k‖ := summable_norm_iff.mpr hc
  let F : Mode2 → Vec2 → ℂ := fun k s ↦ star (Fourier.boxFourierMode L k s) * g s * c k
  have hF_eq : ∀ k s,
      Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) * g s * c k = F k s :=
    fun k s ↦ by rw [exp_neg_momentum_eq_star_boxFourierMode hℏ]
  simp_rw [hF_eq]
  have hF_cont (k : Mode2) : Continuous (F k) :=
    ((continuous_star.comp (Fourier.continuous_boxFourierMode L k)).mul hg).mul continuous_const
  have hF_meas (k : Mode2) :
      AEStronglyMeasurable (F k) (volume.restrict (Fourier.centeredBox L)) :=
    (hF_cont k).aestronglyMeasurable
  have hF_bound (k : Mode2) (s : Vec2) (hs : s ∈ Fourier.centeredBox L) :
      ‖F k s‖ ≤ M_g * ‖c k‖ := by
    have hs_icc : s ∈ boxIcc := fun i _ ↦ Set.Ioo_subset_Icc_self (Fourier.mem_centeredBox.1 hs i)
    calc ‖F k s‖
        = ‖star (Fourier.boxFourierMode L k s)‖ * ‖g s‖ * ‖c k‖ := by
          simp only [F, norm_mul]
      _ = 1 * ‖g s‖ * ‖c k‖ := by rw [norm_star, Fourier.norm_boxFourierMode]
      _ ≤ M_g * ‖c k‖ := by rw [one_mul]; gcongr; exact hMg s hs_icc
  have hsub_box : Fourier.centeredBox L ⊆ boxIcc :=
    fun s hs i _ ↦ Set.Ioo_subset_Icc_self (Fourier.mem_centeredBox.1 hs i)
  have hvol_lt : volume (Fourier.centeredBox L) < ⊤ :=
    lt_of_le_of_lt (measure_mono hsub_box) hcompact.measure_lt_top
  have hsum_enorm : (∑' k : Mode2, ∫⁻ s in Fourier.centeredBox L, ‖F k s‖ₑ) ≠ ⊤ := by
    have hnorm_sum : Summable fun k : Mode2 ↦ M_g * ‖c k‖ := hcnorm.mul_left M_g
    have hle_tsum :
        (∑' k : Mode2, ∫⁻ s in Fourier.centeredBox L, ‖F k s‖ₑ) ≤
          volume (Fourier.centeredBox L) * ENNReal.ofReal (∑' k : Mode2, M_g * ‖c k‖) := by
      calc (∑' k : Mode2, ∫⁻ s in Fourier.centeredBox L, ‖F k s‖ₑ)
          ≤ ∑' k : Mode2, volume (Fourier.centeredBox L) * ENNReal.ofReal (M_g * ‖c k‖) := by
            refine tsum_le_tsum fun k ↦ ?_
            calc ∫⁻ s in Fourier.centeredBox L, ‖F k s‖ₑ
                ≤ ∫⁻ _ in Fourier.centeredBox L, ENNReal.ofReal (M_g * ‖c k‖) := by
                  refine setLIntegral_mono_ae' (Fourier.measurableSet_centeredBox L)
                    (ae_of_all _ fun s hs ↦ ?_)
                  rw [← ofReal_norm]
                  exact ENNReal.ofReal_le_ofReal (hF_bound k s hs)
              _ = ENNReal.ofReal (M_g * ‖c k‖) * volume (Fourier.centeredBox L) := by
                  rw [setLIntegral_const]
              _ = volume (Fourier.centeredBox L) * ENNReal.ofReal (M_g * ‖c k‖) := mul_comm _ _
        _ = volume (Fourier.centeredBox L) * ∑' k : Mode2, ENNReal.ofReal (M_g * ‖c k‖) :=
            ENNReal.tsum_mul_left
        _ = volume (Fourier.centeredBox L) * ENNReal.ofReal (∑' k : Mode2, M_g * ‖c k‖) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg hMg0 (norm_nonneg _)) hnorm_sum]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hvol_lt.ne ENNReal.ofReal_ne_top) hle_tsum
  rw [MeasureTheory.integral_tsum hF_meas hsum_enorm, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  rw [MeasureTheory.integral_mul_const, Fourier.boxFourierCoeff_def, real_smul,
    Complex.ofReal_inv, boxVolume_vec2_eq]
  simp_rw [smul_eq_mul]
  ring

/-- Integrability of a summable 2D exponential series weighted by a continuous function `g` on
`Fourier.centeredBox L`. -/
theorem integrableOn_centeredBox2D_tsum_mul_of_summable (ℏ : ℝ) {L : Vec2} {g : Vec2 → ℂ}
    (hg : Continuous g) {c : Mode2 → ℂ} (hc : Summable c) (α : ℂ) :
    IntegrableOn (fun s : Vec2 ↦ α * ∑' k : Mode2,
      Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        g s * c k) (Fourier.centeredBox L) := by
  let boxIcc : Set Vec2 := Set.univ.pi fun i ↦ Set.Icc (-(L i / 2)) (L i / 2)
  have hcompact : IsCompact boxIcc := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M_g0, hMg0⟩ := hcompact.exists_bound_of_continuousOn hg.continuousOn
  let M_g : ℝ := max M_g0 0
  have hMg : ∀ s ∈ boxIcc, ‖g s‖ ≤ M_g := fun s hs ↦ (hMg0 s hs).trans (le_max_left _ _)
  have hcnorm : Summable fun k : Mode2 ↦ ‖c k‖ := summable_norm_iff.mpr hc
  have hcont_sum : ContinuousOn (fun s : Vec2 ↦ ∑' k : Mode2,
      Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) * g s * c k)
      boxIcc := by
    refine continuousOn_tsum (u := fun k ↦ M_g * ‖c k‖) (fun k ↦ ?_) (hcnorm.mul_left M_g) ?_
    · fun_prop
    · intro k s hs
      have hnorm_exp :
          ‖Complex.exp (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ))‖ = 1 := by
        rw [show (-Complex.I *
              ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
                (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) =
            ((-(((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
                (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ) : ℝ) : ℂ) * Complex.I by
              push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, norm_mul, hnorm_exp, one_mul]
      exact mul_le_mul_of_nonneg_right (hMg s hs) (norm_nonneg _)
  exact ((continuousOn_const.mul hcont_sum).integrableOn_compact hcompact).mono_set
    fun s hs i _ ↦ Set.Ioo_subset_Icc_self (Fourier.mem_centeredBox.1 hs i)

/-- Reduction of a `Mode2` sum supported on `k 1 = 0` to a `tsum` over `mx : ℤ`. -/
theorem tsum_mode2_axis0_eq_tsum (F : ℤ → ℂ) :
    (∑' k : Mode2, if k 1 = 0 then F (k 0) else 0) = ∑' mx : ℤ, F mx := by
  let e : ℤ → Mode2 := fun mx ↦ ![mx, 0]
  have he : Function.Injective e := fun a b h ↦ congrFun h 0
  have hsupp : (Function.support fun k : Mode2 ↦ if k 1 = 0 then F (k 0) else 0) ⊆ Set.range e := by
    intro k hk
    by_contra hnot
    apply hk
    dsimp only
    split_ifs with hk1
    · exfalso
      apply hnot
      refine ⟨k 0, ?_⟩
      ext i; fin_cases i <;> [rfl; exact hk1.symm]
    · rfl
  simpa [e] using (he.tsum_eq hsupp).symm

/-- Reduction of a `Mode2` sum supported on `k 0 = 0` to a `tsum` over `my : ℤ`. -/
theorem tsum_mode2_axis1_eq_tsum (F : ℤ → ℂ) :
    (∑' k : Mode2, if k 0 = 0 then F (k 1) else 0) = ∑' my : ℤ, F my := by
  let e : ℤ → Mode2 := fun my ↦ ![0, my]
  have he : Function.Injective e := fun a b h ↦ congrFun h 1
  have hsupp : (Function.support fun k : Mode2 ↦ if k 0 = 0 then F (k 1) else 0) ⊆ Set.range e := by
    intro k hk
    by_contra hnot
    apply hk
    dsimp only
    split_ifs with hk0
    · exfalso
      apply hnot
      refine ⟨k 1, ?_⟩
      ext i; fin_cases i <;> [exact hk0.symm; rfl]
    · rfl
  simpa [e] using (he.tsum_eq hsupp).symm

/-- Reduction of a finite 2D sum restricted to `k 1 = 0` to a `tsum` over `mx : ℤ`. -/
theorem sum_mode2_axis0_eq_tsum {F : ℤ → ℂ} {S : Finset Mode2}
    (hS : ∀ k ∉ S, k 1 = 0 → F (k 0) = 0) :
    (∑ k ∈ S, if k 1 = 0 then F (k 0) else 0) = ∑' mx : ℤ, F mx := by
  let S0 : Finset ℤ := (S.filter (fun k ↦ k 1 = 0)).image (fun k ↦ k 0)
  have hvan : ∀ mx ∉ S0, F mx = 0 := fun mx hmx ↦
    hS ![mx, 0] (fun hmem ↦ hmx (Finset.mem_image.2
      ⟨![mx, 0], Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩)) rfl
  rw [tsum_eq_sum hvan, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ ↦ k 0) (fun mx _ ↦ ![mx, 0])
    (fun k hk ↦ Finset.mem_image.2 ⟨k, hk, rfl⟩)
    (fun mx hmx ↦ by
      obtain ⟨k, hk, hk0⟩ := Finset.mem_image.1 hmx
      obtain ⟨hkS, hk1⟩ := Finset.mem_filter.1 hk
      have hkeq : k = ![mx, 0] := by ext i; fin_cases i <;> [exact hk0; exact hk1]
      rwa [← hkeq])
    (fun k hk ↦ by ext i; fin_cases i <;> [rfl; exact (Finset.mem_filter.1 hk).2.symm])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Reduction of a finite 2D sum restricted to `k 0 = 0` to a `tsum` over `my : ℤ`. -/
theorem sum_mode2_axis1_eq_tsum {F : ℤ → ℂ} {S : Finset Mode2}
    (hS : ∀ k ∉ S, k 0 = 0 → F (k 1) = 0) :
    (∑ k ∈ S, if k 0 = 0 then F (k 1) else 0) = ∑' my : ℤ, F my := by
  let S1 : Finset ℤ := (S.filter (fun k ↦ k 0 = 0)).image (fun k ↦ k 1)
  have hvan : ∀ my ∉ S1, F my = 0 := fun my hmy ↦
    hS ![0, my] (fun hmem ↦ hmy (Finset.mem_image.2
      ⟨![0, my], Finset.mem_filter.2 ⟨hmem, rfl⟩, rfl⟩)) rfl
  rw [tsum_eq_sum hvan, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun k _ ↦ k 1) (fun my _ ↦ ![0, my])
    (fun k hk ↦ Finset.mem_image.2 ⟨k, hk, rfl⟩)
    (fun my hmy ↦ by
      obtain ⟨k, hk, hk1⟩ := Finset.mem_image.1 hmy
      obtain ⟨hkS, hk0⟩ := Finset.mem_filter.1 hk
      have hkeq : k = ![0, my] := by ext i; fin_cases i <;> [exact hk0; exact hk1]
      rwa [← hkeq])
    (fun k hk ↦ by ext i; fin_cases i <;> [exact (Finset.mem_filter.1 hk).2.symm; rfl])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Normalized 2D box integral of a summable Fourier series weighted by `(s 0 : ℂ)` reduces to a
1D alternating momentum-shift series along axis `0`. -/
theorem boxIntegral2D_tsum_coord0_eq_tsum_of_summable {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    (hL : ∀ i, 0 < L i) {c : Mode2 → ℂ} (hc : Summable c) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 0 : ℂ) * c k) =
      Complex.I * (ℏ : ℂ) *
        ∑' mx : ℤ,
          (if mx = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
            c ![mx, 0] := by
  rw [boxIntegral2D_tsum_eq_tsum_boxFourierCoeff hℏ (g := fun s : Vec2 ↦ (s 0 : ℂ))
    (continuous_ofReal.comp (continuous_apply 0)) hc]
  simp_rw [boxFourierCoeff2D_coord0_one hℏ hL]
  have h1 : ∀ k : Mode2,
      (if k 1 = 0 then
        (if k 0 = 0 then (0 : ℂ) else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 0) /
            ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ)))
      else 0) * c k =
      if k 1 = 0 then
        Complex.I * (ℏ : ℂ) * ((if k 0 = 0 then (0 : ℂ) else
          (-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
          c ![k 0, 0])
      else 0 := fun k ↦ by
    split_ifs with hk1 hk0 <;> try simp only [zero_mul, mul_zero]
    · have hkeq : k = ![k 0, 0] := by ext i; fin_cases i <;> [rfl; exact hk1]
      rw [← hkeq]; ring
  simp_rw [h1]
  rw [tsum_mode2_axis0_eq_tsum (F := fun mx ↦ Complex.I * (ℏ : ℂ) *
      ((if mx = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) * c ![mx, 0])),
    tsum_mul_left]

/-- Normalized 2D box integral of a summable Fourier series weighted by `(s 1 : ℂ)` reduces to a
1D alternating momentum-shift series along axis `1`. -/
theorem boxIntegral2D_tsum_coord1_eq_tsum_of_summable {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    (hL : ∀ i, 0 < L i) {c : Mode2 → ℂ} (hc : Summable c) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) * c k) =
      Complex.I * (ℏ : ℂ) *
        ∑' my : ℤ,
          (if my = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
            c ![0, my] := by
  rw [boxIntegral2D_tsum_eq_tsum_boxFourierCoeff hℏ (g := fun s : Vec2 ↦ (s 1 : ℂ))
    (continuous_ofReal.comp (continuous_apply 1)) hc]
  simp_rw [boxFourierCoeff2D_coord1_one hℏ hL]
  have h1 : ∀ k : Mode2,
      (if k 0 = 0 then
        (if k 1 = 0 then (0 : ℂ) else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 1) /
            ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))
      else 0) * c k =
      if k 0 = 0 then
        Complex.I * (ℏ : ℂ) * ((if k 1 = 0 then (0 : ℂ) else
          (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
          c ![0, k 1])
      else 0 := fun k ↦ by
    split_ifs with hk0 hk1 <;> try simp only [zero_mul, mul_zero]
    · have hkeq : k = ![0, k 1] := by ext i; fin_cases i <;> [exact hk0; rfl]
      rw [← hkeq]; ring
  simp_rw [h1]
  rw [tsum_mode2_axis1_eq_tsum (F := fun my ↦ Complex.I * (ℏ : ℂ) *
      ((if my = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) * c ![0, my])),
    tsum_mul_left]

/-- Normalized 2D box integral of a finitely supported Fourier series weighted by `(s 0 : ℂ)`
reduces to a 1D alternating momentum-shift series along axis `0`. -/
theorem boxIntegral2D_tsum_coord0_eq_tsum {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    (hL : ∀ i, 0 < L i) {c : Mode2 → ℂ} {S : Finset Mode2} (hS : ∀ k ∉ S, c k = 0) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 0 : ℂ) * c k) =
      Complex.I * (ℏ : ℂ) *
        ∑' mx : ℤ,
          (if mx = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
            c ![mx, 0] := by
  rw [boxIntegral2D_tsum_eq_sum_boxFourierCoeff hℏ (g := fun s : Vec2 ↦ (s 0 : ℂ))
    (continuous_ofReal.comp (continuous_apply 0)) hS]
  simp_rw [boxFourierCoeff2D_coord0_one hℏ hL]
  have h1 : (∑ k ∈ S,
      (if k 1 = 0 then
        (if k 0 = 0 then (0 : ℂ) else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 0) /
            ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ)))
      else 0) * c k) =
      ∑ k ∈ S, if k 1 = 0 then
        Complex.I * (ℏ : ℂ) * ((if k 0 = 0 then (0 : ℂ) else
          (-1 : ℂ) ^ (k 0) / ((k 0 : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
          c ![k 0, 0])
      else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk1 hk0 <;> try simp only [zero_mul, mul_zero]
    · have hkeq : k = ![k 0, 0] := by ext i; fin_cases i <;> [rfl; exact hk1]
      rw [← hkeq]; ring
  rw [h1, sum_mode2_axis0_eq_tsum (F := fun mx ↦ Complex.I * (ℏ : ℂ) *
      ((if mx = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) * c ![mx, 0]))
    (fun k hk hk1 ↦ by
      have hkeq : k = ![k 0, 0] := by ext i; fin_cases i <;> [rfl; exact hk1]
      rw [← hkeq, hS k hk, mul_zero, mul_zero]), tsum_mul_left]

/-- Normalized 2D box integral of a finitely supported Fourier series weighted by `(s 1 : ℂ)`
reduces to a 1D alternating momentum-shift series along axis `1`. -/
theorem boxIntegral2D_tsum_coord1_eq_tsum {ℏ : ℝ} (hℏ : ℏ ≠ 0) {L : Vec2}
    (hL : ∀ i, 0 < L i) {c : Mode2 → ℂ} {S : Finset Mode2} (hS : ∀ k ∉ S, c k = 0) :
    ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L, ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) * c k) =
      Complex.I * (ℏ : ℂ) *
        ∑' my : ℤ,
          (if my = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
            c ![0, my] := by
  rw [boxIntegral2D_tsum_eq_sum_boxFourierCoeff hℏ (g := fun s : Vec2 ↦ (s 1 : ℂ))
    (continuous_ofReal.comp (continuous_apply 1)) hS]
  simp_rw [boxFourierCoeff2D_coord1_one hℏ hL]
  have h1 : (∑ k ∈ S,
      (if k 0 = 0 then
        (if k 1 = 0 then (0 : ℂ) else
          Complex.I * (ℏ : ℂ) * (-1 : ℂ) ^ (k 1) /
            ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ)))
      else 0) * c k) =
      ∑ k ∈ S, if k 0 = 0 then
        Complex.I * (ℏ : ℂ) * ((if k 1 = 0 then (0 : ℂ) else
          (-1 : ℂ) ^ (k 1) / ((k 1 : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
          c ![0, k 1])
      else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk0 hk1 <;> try simp only [zero_mul, mul_zero]
    · have hkeq : k = ![0, k 1] := by ext i; fin_cases i <;> [exact hk0; rfl]
      rw [← hkeq]; ring
  rw [h1, sum_mode2_axis1_eq_tsum (F := fun my ↦ Complex.I * (ℏ : ℂ) *
      ((if my = 0 then (0 : ℂ) else
        (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) * c ![0, my]))
    (fun k hk hk0 ↦ by
      have hkeq : k = ![0, k 1] := by ext i; fin_cases i <;> [exact hk0; rfl]
      rw [← hkeq, hS k hk, mul_zero, mul_zero]), tsum_mul_left]

/-- Repaired linear-electric time-derivative operator `{\cal T}` (Eq. (20) with the true
`+ e / (2 i ℏ)` sign dictated by Eq. (15) and Eq. (16)). -/
def mathcalTLinear (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) : ℂ :=
  dt_fw + ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
    ∫ s in Fourier.centeredBox L,
      ∑' k : Mode2,
        (((∫ τ in (-1 : ℝ)..1,
          (s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        fw (M - k) x

/-- Defining formula for `mathcalTLinear`. -/
theorem mathcalTLinear_def (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) :
    mathcalTLinear ℏ e Ex Ey L x fw M dt_fw =
      dt_fw + ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        ∫ s in Fourier.centeredBox L,
          ∑' k : Mode2,
            (((∫ τ in (-1 : ℝ)..1,
              (s 0 * (Ex * (x 0 + s 0 * τ / 2)) +
                s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
                (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
            fw (M - k) x := by
  rw [mathcalTLinear]

/-- Printed Eq. (20) expression (line 638 of `main.tex`), carrying the erroneous
`- e / (2 i ℏ)` sign. -/
def mathcalTLinearPrinted (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) : ℂ :=
  dt_fw - ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
    ∫ s in Fourier.centeredBox L,
      ∑' k : Mode2,
        (((∫ τ in (-1 : ℝ)..1,
          (s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        fw (M - k) x

/-- Defining formula for `mathcalTLinearPrinted`. -/
theorem mathcalTLinearPrinted_def (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) :
    mathcalTLinearPrinted ℏ e Ex Ey L x fw M dt_fw =
      dt_fw - ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        ∫ s in Fourier.centeredBox L,
          ∑' k : Mode2,
            (((∫ τ in (-1 : ℝ)..1,
              (s 0 * (Ex * (x 0 + s 0 * τ / 2)) +
                s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
            Complex.exp (-Complex.I *
              ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
                (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
            fw (M - k) x := by
  rw [mathcalTLinearPrinted]

/-- Repaired Appendix A Eq. (A1) formula with `+ e E_x x` and `+ e E_y y`. -/
def tauendRepairedRHS (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) : ℂ :=
  let ΔP0 := discreteMomentumStep2D ℏ L 0
  let ΔP1 := discreteMomentumStep2D ℏ L 1
  dt_fw +
    ((e * Ex * x 0 : ℝ) : ℂ) *
      ∑' mx : ℤ,
        (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx / ((mx : ℂ) * (ΔP0 : ℂ))) *
          fw (M - ![mx, 0]) x +
    ((e * Ey * x 1 : ℝ) : ℂ) *
      ∑' my : ℤ,
        (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ))) *
          fw (M - ![0, my]) x

/-- Defining formula for `tauendRepairedRHS`. -/
theorem tauendRepairedRHS_def (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) :
    tauendRepairedRHS ℏ e Ex Ey L x fw M dt_fw =
      dt_fw +
        ((e * Ex * x 0 : ℝ) : ℂ) *
          ∑' mx : ℤ,
            (if mx = 0 then (0 : ℂ)
             else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
              fw (M - ![mx, 0]) x +
        ((e * Ey * x 1 : ℝ) : ℂ) *
          ∑' my : ℤ,
            (if my = 0 then (0 : ℂ)
             else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
              fw (M - ![0, my]) x := by
  rw [tauendRepairedRHS]

/-- Printed Appendix A Eq. (A1) formula (lines 1122, 1129 of `main.tex`), carrying the
erroneous `- e E_x x` and `- e E_y y` signs. -/
def tauendPrintedRHS (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) : ℂ :=
  let ΔP0 := discreteMomentumStep2D ℏ L 0
  let ΔP1 := discreteMomentumStep2D ℏ L 1
  dt_fw -
    ((e * Ex * x 0 : ℝ) : ℂ) *
      ∑' mx : ℤ,
        (if mx = 0 then (0 : ℂ) else (-1 : ℂ) ^ mx / ((mx : ℂ) * (ΔP0 : ℂ))) *
          fw (M - ![mx, 0]) x -
    ((e * Ey * x 1 : ℝ) : ℂ) *
      ∑' my : ℤ,
        (if my = 0 then (0 : ℂ) else (-1 : ℂ) ^ my / ((my : ℂ) * (ΔP1 : ℂ))) *
          fw (M - ![0, my]) x

/-- Defining formula for `tauendPrintedRHS`. -/
theorem tauendPrintedRHS_def (ℏ e Ex Ey : ℝ) (L x : Vec2) (fw : Mode2 → Vec2 → ℂ)
    (M : Mode2) (dt_fw : ℂ) :
    tauendPrintedRHS ℏ e Ex Ey L x fw M dt_fw =
      dt_fw -
        ((e * Ex * x 0 : ℝ) : ℂ) *
          ∑' mx : ℤ,
            (if mx = 0 then (0 : ℂ)
             else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
              fw (M - ![mx, 0]) x -
        ((e * Ey * x 1 : ℝ) : ℂ) *
          ∑' my : ℤ,
            (if my = 0 then (0 : ℂ)
             else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
              fw (M - ![0, my]) x := by
  rw [tauendPrintedRHS]

private lemma boxIntegral_linearElectric_eval {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e Ex Ey : ℝ) {L : Vec2}
    (hL : ∀ i, 0 < L i) (x : Vec2) {fw : Mode2 → Vec2 → ℂ} (M : Mode2)
    (hfw : Summable fun K : Mode2 ↦ fw K x) :
    ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
      (∫ s in Fourier.centeredBox L,
        ∑' k : Mode2,
          (((∫ τ in (-1 : ℝ)..1,
            (s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          fw (M - k) x) =
      ((e * Ex * x 0 : ℝ) : ℂ) *
        ∑' mx : ℤ,
          (if mx = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
            fw (M - ![mx, 0]) x +
      ((e * Ey * x 1 : ℝ) : ℂ) *
        ∑' my : ℤ,
          (if my = 0 then (0 : ℂ)
           else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
            fw (M - ![0, my]) x := by
  have hsum : Summable fun k : Mode2 ↦ fw (M - k) x := summable_shifted_mode2 hfw
  have hsum_norm : Summable fun k : Mode2 ↦ ‖fw (M - k) x‖ := summable_norm_iff.mpr hsum
  have htau (s : Vec2) :
      (∑' k : Mode2,
        (((∫ τ in (-1 : ℝ)..1,
          (s 0 * (Ex * (x 0 + s 0 * τ / 2)) + s 1 * (Ey * (x 1 + s 1 * τ / 2)))) : ℝ) : ℂ) *
        Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        fw (M - k) x) =
      (2 * ((Ex * x 0 : ℝ) : ℂ) * ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 0 : ℂ) * fw (M - k) x) +
      (2 * ((Ey * x 1 : ℝ) : ℂ) * ∑' k : Mode2, Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) * fw (M - k) x) := by
    simp_rw [tauIntegral_linearElectric_eq Ex Ey x s]
    have hnorm_exp (k : Mode2) :
        ‖Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ))‖ = 1 := by
      rw [show (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) =
          ((-(((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hs0 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 0 : ℂ) * fw (M - k) x := by
      refine Summable.of_norm_bounded (hsum_norm.mul_left ‖(s 0 : ℂ)‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hs1 : Summable fun k : Mode2 ↦ Complex.exp (-Complex.I *
        ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
          (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
        (s 1 : ℂ) * fw (M - k) x := by
      refine Summable.of_norm_bounded (hsum_norm.mul_left ‖(s 1 : ℂ)‖) fun k ↦ ?_
      rw [norm_mul, norm_mul, hnorm_exp k, one_mul]
    have hsplit_term : ∀ k : Mode2,
        (((2 * (Ex * x 0 * s 0 + Ey * x 1 * s 1) : ℝ) : ℂ) *
          Complex.exp (-Complex.I *
            ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
              (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          fw (M - k) x) =
        (2 * ((Ex * x 0 : ℝ) : ℂ) * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 0 : ℂ) * fw (M - k) x)) +
        (2 * ((Ey * x 1 : ℝ) : ℂ) * (Complex.exp (-Complex.I *
          ((((k 0 : ℝ) * discreteMomentumStep2D ℏ L 0 * s 0 +
            (k 1 : ℝ) * discreteMomentumStep2D ℏ L 1 * s 1) / ℏ : ℝ) : ℂ)) *
          (s 1 : ℂ) * fw (M - k) x)) := fun k ↦ by
      push_cast; ring
    simp_rw [hsplit_term]
    rw [Summable.tsum_add (hs0.mul_left _) (hs1.mul_left _), tsum_mul_left, tsum_mul_left]
  simp_rw [htau]
  have hint_x := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 0 : ℂ)) (continuous_ofReal.comp (continuous_apply 0)) hsum
    (2 * ((Ex * x 0 : ℝ) : ℂ))
  have hint_y := integrableOn_centeredBox2D_tsum_mul_of_summable ℏ (L := L)
    (g := fun s : Vec2 ↦ (s 1 : ℂ)) (continuous_ofReal.comp (continuous_apply 1)) hsum
    (2 * ((Ey * x 1 : ℝ) : ℂ))
  rw [MeasureTheory.integral_add hint_x hint_y, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul]
  have hbx := boxIntegral2D_tsum_coord0_eq_tsum_of_summable hℏ hL hsum
  have hby := boxIntegral2D_tsum_coord1_eq_tsum_of_summable hℏ hL hsum
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  have hmul (A B I₁ I₂ : ℂ) :
      ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * ((L 0 * L 1 : ℝ) : ℂ)⁻¹ *
        (2 * A * I₁ + 2 * B * I₂) =
      ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) *
        (2 * A * (((L 0 * L 1 : ℝ) : ℂ)⁻¹ * I₁) +
         2 * B * (((L 0 * L 1 : ℝ) : ℂ)⁻¹ * I₂)) := by ring
  have hcoeff (a : ℝ) (T : ℂ) :
      ((e : ℂ) / (2 * Complex.I * (ℏ : ℂ))) * (2 * (a : ℂ) * (Complex.I * (ℏ : ℂ) * T)) =
      ((e * a : ℝ) : ℂ) * T := by
    push_cast; field_simp [hℏC, Complex.I_ne_zero]
  rw [hmul, hbx, hby, mul_add, hcoeff, hcoeff, mul_assoc, mul_assoc]

/-- Exact evaluation of the repaired Eq. (20) operator to `tauendRepairedRHS`
(Eq. (A1) with `+ e E_x x` and `+ e E_y y`) for any `ℓ¹`-summable momentum slice
`K ↦ fw K x`. -/
theorem mathcalTLinear_eq_tauendRepaired {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e Ex Ey : ℝ) {L : Vec2}
    (hL : ∀ i, 0 < L i) (x : Vec2) {fw : Mode2 → Vec2 → ℂ} (M : Mode2) (dt_fw : ℂ)
    (hfw : Summable fun K : Mode2 ↦ fw K x) :
    mathcalTLinear ℏ e Ex Ey L x fw M dt_fw = tauendRepairedRHS ℏ e Ex Ey L x fw M dt_fw := by
  rw [mathcalTLinear_def, tauendRepairedRHS_def,
    boxIntegral_linearElectric_eval hℏ e Ex Ey hL x M hfw]
  ring

/-- Exact evaluation of the printed Eq. (20) operator (`- e / (2 i ℏ)`) to the printed
Eq. (A1) formula (`- e E_x x` and `- e E_y y`) for any `ℓ¹`-summable momentum slice
`K ↦ fw K x`. -/
theorem mathcalTLinearPrinted_eq_tauendPrinted {ℏ : ℝ} (hℏ : ℏ ≠ 0) (e Ex Ey : ℝ) {L : Vec2}
    (hL : ∀ i, 0 < L i) (x : Vec2) {fw : Mode2 → Vec2 → ℂ} (M : Mode2) (dt_fw : ℂ)
    (hfw : Summable fun K : Mode2 ↦ fw K x) :
    mathcalTLinearPrinted ℏ e Ex Ey L x fw M dt_fw = tauendPrintedRHS ℏ e Ex Ey L x fw M dt_fw := by
  have hev := boxIntegral_linearElectric_eval hℏ e Ex Ey hL x M hfw
  rw [mathcalTLinearPrinted_def, tauendPrintedRHS_def]
  linear_combination -hev

/-- Erratum 1 counterexample (Eq. (20) line 638 and Eq. (A1) lines 1122, 1129):
for any nonzero `ℏ, e, Ex, L, x 0` and any mode `M`, there exists a smooth compactly supported (in
`x`) and finitely supported (in `M`) phase-space function `fw` separating the repaired and printed
formulas for both Eq. (20) and Eq. (A1). -/
theorem erratum1_taulin_tauend_sign_counterexample {ℏ e Ex : ℝ} (hℏ : ℏ ≠ 0) (he : e ≠ 0)
    (hEx : Ex ≠ 0) (Ey : ℝ) {L x : Vec2} (hL : ∀ i, 0 < L i) (hx0 : x 0 ≠ 0)
    (M : Mode2) (dt_fw : ℂ) :
    let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    let fw : Mode2 → Vec2 → ℂ := fun K y ↦
      if K = M - ![1, 0] then ((b (y 0 - x 0) * b (y 1 - x 1) : ℝ) : ℂ) else 0
    mathcalTLinear ℏ e Ex Ey L x fw M dt_fw ≠ mathcalTLinearPrinted ℏ e Ex Ey L x fw M dt_fw ∧
      tauendRepairedRHS ℏ e Ex Ey L x fw M dt_fw ≠ tauendPrintedRHS ℏ e Ex Ey L x fw M dt_fw := by
  intro b fw
  have hfw_supp : (Function.support fun K : Mode2 ↦ fw K x).Finite :=
    (Set.finite_singleton (M - ![1, 0])).subset fun K hK ↦ by
      by_contra hne
      exact hK (by dsimp [fw]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne)
  have hfw_sum : Summable fun K : Mode2 ↦ fw K x :=
    summable_of_ne_finset_zero (s := hfw_supp.toFinset) fun K hK ↦ by
      by_contra hne
      exact hK (hfw_supp.mem_toFinset.mpr hne)
  have hfw_at (k : Mode2) : fw (M - k) x = if k = ![1, 0] then 1 else 0 := by
    dsimp [fw]
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    by_cases hk : k = ![1, 0]
    · subst hk; simp [sub_self, hb0]
    · have hne : M - k ≠ M - ![1, 0] := fun h ↦ hk (sub_right_inj.1 h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
  have hsum_x :
      (∑' mx : ℤ,
        (if mx = 0 then (0 : ℂ)
         else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
          fw (M - ![mx, 0]) x) =
        -(1 : ℂ) / (discreteMomentumStep2D ℏ L 0 : ℂ) := by
    have hterm (mx : ℤ) :
        (if mx = 0 then (0 : ℂ)
         else (-1 : ℂ) ^ mx / ((mx : ℂ) * (discreteMomentumStep2D ℏ L 0 : ℂ))) *
          fw (M - ![mx, 0]) x =
          if mx = 1 then -(1 : ℂ) / (discreteMomentumStep2D ℏ L 0 : ℂ) else 0 := by
      rw [hfw_at (![mx, 0])]
      by_cases hmx : mx = 1
      · subst hmx; simp
      · have hne : ![mx, (0 : ℤ)] ≠ ![1, 0] := fun h ↦ hmx (congrFun h 0)
        simp [hmx, hne]
    simp_rw [hterm, tsum_ite_eq]
  have hsum_y :
      (∑' my : ℤ,
        (if my = 0 then (0 : ℂ)
         else (-1 : ℂ) ^ my / ((my : ℂ) * (discreteMomentumStep2D ℏ L 1 : ℂ))) *
          fw (M - ![0, my]) x) = 0 := by
    have hzero (my : ℤ) : fw (M - ![0, my]) x = 0 := by
      rw [hfw_at]
      exact ite_eq_right_iff.mpr fun h ↦ by have := congrFun h 0; simp at this
    simp_rw [hzero, mul_zero, tsum_zero]
  have hΔP0 : (discreteMomentumStep2D ℏ L 0 : ℂ) ≠ 0 := by
    rw [discreteMomentumStep2D_def]
    exact Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      Real.pi_ne_zero) hℏ) (hL 0).ne')
  have hdiff : tauendRepairedRHS ℏ e Ex Ey L x fw M dt_fw -
      tauendPrintedRHS ℏ e Ex Ey L x fw M dt_fw ≠ 0 := by
    rw [tauendRepairedRHS_def, tauendPrintedRHS_def, hsum_x, hsum_y]
    have hne : (2 : ℂ) * ((e * Ex * x 0 : ℝ) : ℂ) *
        (-(1 : ℂ) / (discreteMomentumStep2D ℏ L 0 : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (div_ne_zero (neg_ne_zero.2 one_ne_zero) hΔP0)
      exact Complex.ofReal_ne_zero.2 (mul_ne_zero (mul_ne_zero he hEx) hx0)
    convert hne using 1
    ring
  have hrhs : tauendRepairedRHS ℏ e Ex Ey L x fw M dt_fw ≠
      tauendPrintedRHS ℏ e Ex Ey L x fw M dt_fw :=
    sub_ne_zero.1 hdiff
  rw [mathcalTLinear_eq_tauendRepaired hℏ e Ex Ey hL x M dt_fw hfw_sum,
    mathcalTLinearPrinted_eq_tauendPrinted hℏ e Ex Ey hL x M dt_fw hfw_sum]
  exact ⟨hrhs, hrhs⟩

end BoxFourierAndErratum1

end Papers.arxiv_2208_09208
