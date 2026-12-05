module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Papers.arxiv_2208_04574.EnergyCoercivity
public import Papers.arxiv_2208_04574.ShellGeometry

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat Plate Reduction of the $O(h^5)$ Linear Isotropic Cosserat Shell Model

Specialization of the $O(h^5)$ linear isotropic Cosserat shell model to a flat reference
configuration (`ParametricSurface.flatPlaneParam`), strain/curvature decompositions, expanded flat
plate energy identity, and pointwise/integral refutation of the coefficient discrepancy in
`\eqref{e89lplate}` (`linear-models.tex`, Section 4,
lines 1018–1128).

## Main declarations

- **Flat reference geometry bridge**: `gradSurfaceMat_flatPlaneParam`,
  `normalCross_flatPlaneParam`, `unitNormalVec_flatPlaneParam`, `gradTheta0_flatPlaneParam`,
  `det_gradTheta0_flatPlaneParam`, `tensorA_flatPlaneParam`, `weingartenMap_flatPlaneParam`,
  `gaussCurv_flatPlaneParam`, `meanCurv_flatPlaneParam`, `tensorB_flatPlaneParam`,
  `tensorC_flatPlaneParam`.
- **Flat plate strain and curvature measures**: `linStrainPlate`, `linCurvPlate`,
  `linMetricChangePlate`, `linTransverseShearPlate`, `linBendingStrainPlate`,
  `linDrillingBendingPlate`, specialization bridges (`linStrainMat_flatPlaneParam`,
  `linCurvMat_flatPlaneParam`, `linMetricChange_flatPlaneParam`,
  `linTransverseShear_flatPlaneParam`, `linBendingStrain_flatPlaneParam`), block forms
  `\eqref{eq5plate}`, decomposition `\eqref{descK0}`, `\eqref{ec11}` on the flat plate, and
  Koiter relation `infinitesimalStrain_linMetricChange_flatPlaneParam`.
- **Flat plate energy reduction and erratum in `\eqref{e89lplate}`**: `plateEnergyExpanded`,
  `plateEnergyPaperClaimed`, `shellEnergyH5_flatPlaneParam`, `shellEnergyH3_flatPlaneParam`,
  `plateEnergyExpanded_eq`, `shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded`,
  `erratum_e89lplate_pointwise`, and `erratum_e89lplate_integral`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  Section 4 (`The linear model for the Cosserat flat shell: a consistency check`, lines 1018–1128):
  `\eqref{eq5plate}`, `\eqref{descK0}`, `\eqref{e5d0}`, and `\eqref{e89lplate}`.

## Formalization Notes

- `\eqref{e89lplate}` (line 1117): the coefficient of
  $\lVert \mathrm{skew}\,\mathcal{R}^{\rm lin,plate} \rVert^2$ in the $O(h)$ curvature term is
  stated as $8 b_3 + b_1 / 3$, whereas the exact expansion equals $2 b_3 + b_1 / 3$
  (`plateEnergyExpanded_eq`, `erratum_e89lplate_pointwise`, `erratum_e89lplate_integral`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma matrix_inv_one {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)

private lemma norm_euclideanSingle {m : Type*} [Fintype m] [DecidableEq m] (i : m) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single i (1 : ℝ))]

/-! ### 1. Flat Reference Geometry Bridge (`ParametricSurface.flatPlaneParam`) -/

section FlatReferenceGeometry

private lemma fderiv_flatPlaneParam_eq (x : ℝ²) :
    fderiv ℝ ParametricSurface.flatPlaneParam x =
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0).smulRight
          (EuclideanSpace.single (0 : Fin 3) 1) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1).smulRight
          (EuclideanSpace.single (1 : Fin 3) 1) := by
  let P0 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 0
  let P1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hfun : ParametricSurface.flatPlaneParam = fun p ↦
      P0 p • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        P1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext p; ext k; fin_cases k <;> simp [ParametricSurface.flatPlaneParam_def, P0, P1]
  have h0 := (P0.hasFDerivAt (x := x)).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := (P1.hasFDerivAt (x := x)).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  rw [hfun, (h0.fun_add h1).fderiv]

private lemma paramTangent_flatPlaneParam_eq (x : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent ParametricSurface.flatPlaneParam x α =
      if α = 0 then EuclideanSpace.single (0 : Fin 3) 1
      else EuclideanSpace.single (1 : Fin 3) 1 := by
  rw [ParametricSurface.paramTangent_def, fderiv_flatPlaneParam_eq]
  fin_cases α <;> ext k <;> simp

private lemma paramSecondDeriv_flatPlaneParam_eq (x : ℝ²) (α β : Fin 2) :
    ParametricSurface.paramSecondDeriv ParametricSurface.flatPlaneParam x α β = 0 := by
  rw [ParametricSurface.paramSecondDeriv_def]
  have hconst : (fun q ↦ ParametricSurface.paramTangent ParametricSurface.flatPlaneParam q β) =
      fun _ ↦ if β = 0 then EuclideanSpace.single (0 : Fin 3) 1
        else EuclideanSpace.single (1 : Fin 3) 1 :=
    funext fun q ↦ paramTangent_flatPlaneParam_eq q β
  rw [hconst, fderiv_const_apply]; rfl

/-- On `flatPlaneParam`, the surface gradient equals `(e₁ | e₂)`. -/
@[simp] theorem gradSurfaceMat_flatPlaneParam (x : ℝ²) :
    gradSurfaceMat ParametricSurface.flatPlaneParam x = Matrix.of ![![1, 0], ![0, 1], ![0, 0]] := by
  ext i α; rw [gradSurfaceMat_apply, paramTangent_flatPlaneParam_eq]
  fin_cases i <;> fin_cases α <;> simp

/-- On `flatPlaneParam`, the unnormalized cross-product normal equals `e₃`. -/
@[simp] theorem normalCross_flatPlaneParam (x : ℝ²) :
    ParametricSurface.normalCross ParametricSurface.flatPlaneParam x =
      EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [ParametricSurface.normalCross_def, paramTangent_flatPlaneParam_eq,
    paramTangent_flatPlaneParam_eq]
  ext k; fin_cases k <;> simp [cross_apply]

/-- `flatPlaneParam` is regular everywhere (`normalCross ≠ 0`). -/
theorem normalCross_flatPlaneParam_ne_zero (x : ℝ²) :
    ParametricSurface.normalCross ParametricSurface.flatPlaneParam x ≠ 0 := by
  rw [normalCross_flatPlaneParam]; intro h
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h; simp at h2

/-- On `flatPlaneParam`, the Euclidean unit normal equals `e₃`. -/
@[simp] theorem unitNormal_flatPlaneParam (x : ℝ²) :
    ParametricSurface.unitNormal ParametricSurface.flatPlaneParam x =
      EuclideanSpace.single (2 : Fin 3) 1 := by
  rw [ParametricSurface.unitNormal_def, normalCross_flatPlaneParam, norm_euclideanSingle]; simp

/-- On `flatPlaneParam`, `unitNormalVec` equals `Pi.single 2 1`. -/
@[simp] theorem unitNormalVec_flatPlaneParam (x : ℝ²) :
    unitNormalVec ParametricSurface.flatPlaneParam x = Pi.single 2 1 := by
  rw [unitNormalVec_def, unitNormal_flatPlaneParam]; ext i; fin_cases i <;> simp

/-- On `flatPlaneParam`, the first fundamental form is the `2 × 2` identity matrix. -/
@[simp] theorem firstFundForm_flatPlaneParam (x : ℝ²) :
    ParametricSurface.firstFundForm ParametricSurface.flatPlaneParam x = 1 := by
  ext α β; rw [ParametricSurface.firstFundForm_apply, paramTangent_flatPlaneParam_eq,
    paramTangent_flatPlaneParam_eq]
  fin_cases α <;> fin_cases β <;> simp [EuclideanSpace.inner_single_left, EuclideanSpace.single]

/-- On `flatPlaneParam`, the inverse first fundamental form is the `2 × 2` identity matrix. -/
@[simp] theorem invFirstFundForm_flatPlaneParam (x : ℝ²) :
    ParametricSurface.invFirstFundForm ParametricSurface.flatPlaneParam x = 1 := by
  rw [ParametricSurface.invFirstFundForm_def, firstFundForm_flatPlaneParam, matrix_inv_one]

/-- On `flatPlaneParam`, the second fundamental form vanishes identically. -/
@[simp] theorem secondFundFormMat_flatPlaneParam (x : ℝ²) :
    ParametricSurface.secondFundFormMat ParametricSurface.flatPlaneParam x = 0 := by
  ext α β; rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_flatPlaneParam_eq,
    inner_zero_left]; rfl

/-- On `flatPlaneParam`, `gradTheta0 = 1`. -/
@[simp] theorem gradTheta0_flatPlaneParam (x : ℝ²) :
    gradTheta0 ParametricSurface.flatPlaneParam x = 1 := by
  rw [gradTheta0_def, gradSurfaceMat_flatPlaneParam, unitNormalVec_flatPlaneParam]
  ext i j; fin_cases i <;> fin_cases j <;> simp [appendCol_apply]

/-- On `flatPlaneParam`, `det (gradTheta0) = 1`. -/
theorem det_gradTheta0_flatPlaneParam (x : ℝ²) :
    (gradTheta0 ParametricSurface.flatPlaneParam x).det = 1 := by
  rw [gradTheta0_flatPlaneParam, Matrix.det_one]

/-- On `flatPlaneParam`, the shell projection tensor equals `liftFlat 1`. -/
@[simp] theorem tensorA_flatPlaneParam (x : ℝ²) :
    tensorA ParametricSurface.flatPlaneParam x = liftFlat 1 := by
  rw [tensorA_def, gradTheta0_flatPlaneParam, matrix_inv_one, Matrix.mul_one,
    gradSurfaceMat_flatPlaneParam]
  ext i j; fin_cases i <;> fin_cases j <;> simp [appendZero_apply, liftFlat_apply]

/-- On `flatPlaneParam`, the Weingarten map vanishes. -/
@[simp] theorem weingartenMap_flatPlaneParam (x : ℝ²) :
    weingartenMap ParametricSurface.flatPlaneParam x = 0 := by
  rw [weingartenMap_def, firstFundForm_flatPlaneParam, secondFundFormMat_flatPlaneParam,
    matrix_inv_one, Matrix.mul_zero]

/-- On `flatPlaneParam`, the Gaussian curvature vanishes. -/
@[simp] theorem gaussCurv_flatPlaneParam (x : ℝ²) :
    gaussCurv ParametricSurface.flatPlaneParam x = 0 := by
  rw [gaussCurv_eq_det_weingartenMap, weingartenMap_flatPlaneParam, Matrix.det_zero]

/-- On `flatPlaneParam`, the mean curvature vanishes. -/
@[simp] theorem meanCurv_flatPlaneParam (x : ℝ²) :
    meanCurv ParametricSurface.flatPlaneParam x = 0 := by
  have h := two_mul_meanCurv_eq_trace_weingartenMap ParametricSurface.flatPlaneParam x
  rw [weingartenMap_flatPlaneParam, Matrix.trace_zero] at h; linarith

/-- On `flatPlaneParam`, the normal gradient `gradN0` vanishes. -/
@[simp] theorem gradN0_flatPlaneParam (x : ℝ²) :
    gradN0 ParametricSurface.flatPlaneParam x = 0 := by
  rw [gradN0_def]
  have hconst : unitNormalVec ParametricSurface.flatPlaneParam = fun _ ↦ Pi.single 2 1 :=
    funext unitNormalVec_flatPlaneParam
  ext i α; simp [hconst, fderiv_const_apply]

/-- On `flatPlaneParam`, the curvature tensor `tensorB` vanishes. -/
@[simp] theorem tensorB_flatPlaneParam (x : ℝ²) :
    tensorB ParametricSurface.flatPlaneParam x = 0 := by
  rw [tensorB_def, gradN0_flatPlaneParam, appendZero_zero, Matrix.zero_mul, neg_zero]

/-- On `flatPlaneParam`, the planar alternator equals `alternator2`. -/
@[simp] theorem tensorC2Mat_flatPlaneParam (x : ℝ²) :
    tensorC2Mat ParametricSurface.flatPlaneParam x = alternator2 := by
  rw [tensorC2Mat_def, ParametricSurface.areaElement_flatPlaneParam, one_smul]

/-- On `flatPlaneParam`, the surface alternator equals `alternator2Flat`. -/
@[simp] theorem tensorC_flatPlaneParam (x : ℝ²) :
    tensorC ParametricSurface.flatPlaneParam x = alternator2Flat := by
  rw [tensorC_def, det_gradTheta0_flatPlaneParam, gradTheta0_flatPlaneParam, matrix_inv_one,
    transpose_one, Matrix.one_mul, Matrix.mul_one, one_smul]

end FlatReferenceGeometry

/-! ### 2. Flat Plate Linear Strain and Curvature Measures -/

section PlateMeasures

lemma liftFlat_one_eq_appendZero_flatGrad :
    liftFlat (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      appendZero (Matrix.of ![![1, 0], ![0, 1], ![0, 0]]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [liftFlat_apply, appendZero_apply]

/-- Linearized elastic plate strain tensor `\mathcal{E}_{m,s}^{\mathrm{lin,plate}}`
(`(\nabla v | 0) - \overline{A}_\vartheta (e_1 | e_2 | 0)`). -/
def linStrainPlate (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  appendZero vGrad - anti ϑ * liftFlat 1

theorem linStrainPlate_def (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainPlate vGrad ϑ = appendZero vGrad - anti ϑ * liftFlat 1 := by rfl

@[simp, grind =]
theorem linStrainPlate_apply (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (i j : Fin 3) :
    linStrainPlate vGrad ϑ i j = (appendZero vGrad - anti ϑ * liftFlat 1) i j := by rfl

/-- Linearized plate bending-curvature tensor `\mathcal{K}_{e,s}^{\mathrm{lin,plate}} =
(\nabla\vartheta | 0)`. -/
def linCurvPlate (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  appendZero ϑGrad

theorem linCurvPlate_def (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linCurvPlate ϑGrad = appendZero ϑGrad := by rfl

@[simp, grind =]
theorem linCurvPlate_apply (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 3) :
    linCurvPlate ϑGrad i j = appendZero ϑGrad i j := by rfl

/-- Linearized plate change-of-metric tensor `\mathcal{G}^{\mathrm{lin,plate}}`
(`\eqref{eq5plate}`). -/
def linMetricChangePlate (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => vGrad 0 0 | 0, 1 => vGrad 0 1 + ϑ 2
    | 1, 0 => vGrad 1 0 - ϑ 2 | 1, 1 => vGrad 1 1

theorem linMetricChangePlate_def (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linMetricChangePlate vGrad ϑ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => vGrad 0 0 | 0, 1 => vGrad 0 1 + ϑ 2
      | 1, 0 => vGrad 1 0 - ϑ 2 | 1, 1 => vGrad 1 1 := by rfl

@[simp, grind =]
theorem linMetricChangePlate_apply (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ)
    (i j : Fin 2) : linMetricChangePlate vGrad ϑ i j = match i, j with
      | 0, 0 => vGrad 0 0 | 0, 1 => vGrad 0 1 + ϑ 2
      | 1, 0 => vGrad 1 0 - ϑ 2 | 1, 1 => vGrad 1 1 := by rfl

/-- Linearized plate transverse shear row vector `\mathcal{T}^{\mathrm{lin,plate}}`
(`\eqref{eq5plate}`). -/
def linTransverseShearPlate (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) : Fin 2 → ℝ :=
  fun α ↦ match α with | 0 => vGrad 2 0 + ϑ 1 | 1 => vGrad 2 1 - ϑ 0

theorem linTransverseShearPlate_def (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linTransverseShearPlate vGrad ϑ =
      fun α ↦ match α with | 0 => vGrad 2 0 + ϑ 1 | 1 => vGrad 2 1 - ϑ 0 := by rfl

@[simp, grind =]
theorem linTransverseShearPlate_apply (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ)
    (α : Fin 2) : linTransverseShearPlate vGrad ϑ α =
      match α with | 0 => vGrad 2 0 + ϑ 1 | 1 => vGrad 2 1 - ϑ 0 := by rfl

/-- Linearized plate bending strain tensor `\mathcal{R}^{\mathrm{lin,plate}}`
(`\eqref{eq5plate}`). -/
def linBendingStrainPlate (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -ϑGrad 1 0 | 0, 1 => -ϑGrad 1 1
    | 1, 0 => ϑGrad 0 0 | 1, 1 => ϑGrad 0 1

theorem linBendingStrainPlate_def (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linBendingStrainPlate ϑGrad = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -ϑGrad 1 0 | 0, 1 => -ϑGrad 1 1
      | 1, 0 => ϑGrad 0 0 | 1, 1 => ϑGrad 0 1 := by rfl

@[simp, grind =]
theorem linBendingStrainPlate_apply (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) (i j : Fin 2) :
    linBendingStrainPlate ϑGrad i j = match i, j with
      | 0, 0 => -ϑGrad 1 0 | 0, 1 => -ϑGrad 1 1
      | 1, 0 => ϑGrad 0 0 | 1, 1 => ϑGrad 0 1 := by rfl

/-- Linearized plate drilling bending row vector
`\mathcal{N}^{\mathrm{lin,plate}} = e_3^T \nabla\vartheta` (`\eqref{e5d0}`). -/
def linDrillingBendingPlate (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) : Fin 2 → ℝ :=
  fun α ↦ ϑGrad 2 α

theorem linDrillingBendingPlate_def (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linDrillingBendingPlate ϑGrad = fun α ↦ ϑGrad 2 α := by rfl

@[simp, grind =]
theorem linDrillingBendingPlate_apply (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) (α : Fin 2) :
    linDrillingBendingPlate ϑGrad α = ϑGrad 2 α := by rfl

/-- Specialization of `linStrainMat` to `flatPlaneParam` recovers `linStrainPlate`. -/
theorem linStrainMat_flatPlaneParam (x : ℝ²) (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
        (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ vGrad ϑ =
      linStrainPlate vGrad ϑ := by
  rw [linStrainMat_def, gradTheta0_flatPlaneParam, matrix_inv_one, Matrix.mul_one,
    gradSurfaceMat_flatPlaneParam, appendZero_sub, ← mul_appendZero,
    ← liftFlat_one_eq_appendZero_flatGrad, linStrainPlate_def]

/-- Specialization of `linCurvMat` to `flatPlaneParam` recovers `linCurvPlate`. -/
theorem linCurvMat_flatPlaneParam (x : ℝ²) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ ϑGrad = linCurvPlate ϑGrad := by
  rw [linCurvMat_def, gradTheta0_flatPlaneParam, matrix_inv_one, Matrix.mul_one, linCurvPlate_def]

/-- Specialization of `linMetricChange` to `flatPlaneParam` recovers `linMetricChangePlate`. -/
theorem linMetricChange_flatPlaneParam (x : ℝ²) (vGrad : Matrix (Fin 3) (Fin 2) ℝ)
    (ϑ : Fin 3 → ℝ) :
    linMetricChange (gradSurfaceMat ParametricSurface.flatPlaneParam x) vGrad ϑ =
      linMetricChangePlate vGrad ϑ := by
  rw [linMetricChange_def, gradSurfaceMat_flatPlaneParam]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, anti_apply, Fin.sum_univ_three]

/-- Specialization of `linTransverseShear` to `flatPlaneParam` recovers
`linTransverseShearPlate`. -/
theorem linTransverseShear_flatPlaneParam (x : ℝ²) (vGrad : Matrix (Fin 3) (Fin 2) ℝ)
    (ϑ : Fin 3 → ℝ) :
    linTransverseShear (gradSurfaceMat ParametricSurface.flatPlaneParam x)
        (unitNormalVec ParametricSurface.flatPlaneParam x) vGrad ϑ =
      linTransverseShearPlate vGrad ϑ := by
  rw [linTransverseShear_def, gradSurfaceMat_flatPlaneParam, unitNormalVec_flatPlaneParam]
  ext α; fin_cases α <;>
    simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, anti_apply, Fin.sum_univ_three]

/-- Specialization of `linBendingStrain` to `flatPlaneParam` recovers `linBendingStrainPlate`. -/
theorem linBendingStrain_flatPlaneParam (x : ℝ²) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linBendingStrain (gradSurfaceMat ParametricSurface.flatPlaneParam x)
        (unitNormalVec ParametricSurface.flatPlaneParam x) ϑGrad =
      linBendingStrainPlate ϑGrad := by
  rw [linBendingStrain_def, gradSurfaceMat_flatPlaneParam, unitNormalVec_flatPlaneParam,
    vecCrossMat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, anti_apply, Fin.sum_univ_three]

/-- Explicit `2 × 2` matrix expression for `\mathcal{G}^{\mathrm{lin,plate}}`
(`\eqref{eq5plate}`). -/
theorem linMetricChangePlate_eq_vecCons (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linMetricChangePlate vGrad ϑ =
      Matrix.of ![![vGrad 0 0, vGrad 0 1 + ϑ 2], ![vGrad 1 0 - ϑ 2, vGrad 1 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit row-vector expression for `\mathcal{T}^{\mathrm{lin,plate}}` (`\eqref{eq5plate}`). -/
theorem linTransverseShearPlate_eq_vecCons (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linTransverseShearPlate vGrad ϑ = ![vGrad 2 0 + ϑ 1, vGrad 2 1 - ϑ 0] := by
  ext α; fin_cases α <;> simp

/-- Explicit `2 × 2` matrix expression for `\mathcal{R}^{\mathrm{lin,plate}}`
(`\eqref{eq5plate}`). -/
theorem linBendingStrainPlate_eq_vecCons (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linBendingStrainPlate ϑGrad = Matrix.of ![![-ϑGrad 1 0, -ϑGrad 1 1], ![ϑGrad 0 0, ϑGrad 0 1]] :=
  by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Drilling bending row vector `\mathcal{N}^{\mathrm{lin,plate}} = e_3^T \nabla\vartheta`
(`\eqref{e5d0}`). -/
theorem linDrillingBendingPlate_eq_vecMul (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linDrillingBendingPlate ϑGrad = Pi.single 2 1 ᵥ* ϑGrad ∧
      linDrillingBendingPlate ϑGrad = ![ϑGrad 2 0, ϑGrad 2 1] := by
  refine ⟨?_, ?_⟩ <;> ext α <;> fin_cases α <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Alternative expressions for `\mathcal{E}_{m,s}^{\mathrm{lin,plate}}` (Section 4):
`(\nabla v | 0) - (\overline{A}_\vartheta e_1 | \overline{A}_\vartheta e_2 | 0) =
(\nabla v | \overline{A}_\vartheta e_3) - \overline{A}_\vartheta =
(\nabla v | 0) - \vartheta \times (e_1 | e_2 | 0)`. -/
theorem linStrainPlate_eq_forms (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainPlate vGrad ϑ =
        appendZero vGrad - appendZero (Matrix.of fun i α ↦ (anti ϑ *ᵥ Pi.single α.castSucc 1) i) ∧
      linStrainPlate vGrad ϑ = appendCol vGrad (anti ϑ *ᵥ Pi.single 2 1) - anti ϑ ∧
      linStrainPlate vGrad ϑ = appendZero vGrad - vecCrossMat ϑ (liftFlat 1) ∧
      linStrainPlate vGrad ϑ =
        appendZero (Matrix.of fun i α ↦ vGrad i α - (ϑ ⨯₃ Pi.single α.castSucc 1) i) := by
  have h1 : linStrainPlate vGrad ϑ =
      appendZero vGrad - appendZero (Matrix.of fun i α ↦ (anti ϑ *ᵥ Pi.single α.castSucc 1) i) := by
    rw [linStrainPlate_def]; congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, appendZero_apply, liftFlat_apply,
        anti_apply, Fin.sum_univ_three]
  have h2 : linStrainPlate vGrad ϑ = appendCol vGrad (anti ϑ *ᵥ Pi.single 2 1) - anti ϑ := by
    rw [linStrainPlate_def]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, appendZero_apply, appendCol_apply, liftFlat_apply, anti_apply,
        Fin.sum_univ_three]
  have h4 : linStrainPlate vGrad ϑ =
      appendZero (Matrix.of fun i α ↦ vGrad i α - (ϑ ⨯₃ Pi.single α.castSucc 1) i) := by
    rw [h1]; ext i j; fin_cases i <;> fin_cases j <;> simp [appendZero_apply, cross_apply]
  exact ⟨h1, h2, by rw [linStrainPlate_def, vecCrossMat_def], h4⟩

/-- Axial-matrix representation of `\mathcal{K}_{e,s}^{\mathrm{lin,plate}}` (Section 4). -/
theorem linCurvPlate_eq_axl_anti (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linCurvPlate ϑGrad = appendZero (Matrix.of fun i α ↦ axl (anti (fun k ↦ ϑGrad k α)) i) := by
  rw [linCurvPlate_def]; congr 1; ext i α; fin_cases i <;> simp

/-- Block representation of `\mathcal{E}_{m,s}^{\mathrm{lin,plate}}` (`\eqref{eq5plate}`). -/
theorem linStrainPlate_eq_block (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainPlate vGrad ϑ =
      appendZero (blockMat (linMetricChangePlate vGrad ϑ) (linTransverseShearPlate vGrad ϑ)) := by
  have h := linStrainMat_eq_block (normalCross_flatPlaneParam_ne_zero 0) vGrad ϑ
  rwa [linStrainMat_flatPlaneParam, gradTheta0_flatPlaneParam, matrix_inv_one, transpose_one,
    Matrix.one_mul, Matrix.mul_one, linMetricChange_flatPlaneParam,
    linTransverseShear_flatPlaneParam] at h

/-- Flat-plate specialization of `\eqref{ec11}`:
`C_{y_0} \mathcal{K}_{e,s}^{\mathrm{lin,plate}} = -e_3 \times (\nabla\vartheta | 0)`. -/
theorem tensorC_flatPlaneParam_mul_linCurvPlate (x : ℝ²) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    tensorC ParametricSurface.flatPlaneParam x * linCurvPlate ϑGrad =
      -vecCrossMat (Pi.single 2 1) (appendZero ϑGrad) := by
  have h := tensorC_mul_linCurvMat (normalCross_flatPlaneParam_ne_zero x) ϑGrad
  rwa [linCurvMat_flatPlaneParam, gradTheta0_flatPlaneParam, matrix_inv_one, Matrix.mul_one,
    unitNormalVec_flatPlaneParam] at h

/-- Second block identity of `\eqref{eq5plate}`:
`\mathrm{C}_{\rm id}\,\mathcal{K}_{e,s}^{\mathrm{lin,plate}} =
-(\mathcal{R}^{\mathrm{lin,plate}})^\flat`. -/
theorem tensorC_flatPlaneParam_mul_linCurvPlate_eq_block (x : ℝ²)
    (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    tensorC ParametricSurface.flatPlaneParam x * linCurvPlate ϑGrad =
      -liftFlat (linBendingStrainPlate ϑGrad) := by
  rw [tensorC_flatPlaneParam_mul_linCurvPlate, vecCrossMat_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, anti_apply, appendZero_apply, liftFlat_apply, Fin.sum_univ_three]

/-- Flat-plate decomposition `\eqref{descK0}` of `\mathcal{K}_{e,s}^{\mathrm{lin,plate}}` into
bending strain and drilling bending parts. -/
theorem linCurvPlate_decomp (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linCurvPlate ϑGrad =
        alternator2Flat * (-(alternator2Flat * linCurvPlate ϑGrad)) +
          appendCol 0 (Pi.single 2 1) * (appendCol 0 ((linCurvPlate ϑGrad)ᵀ *ᵥ Pi.single 2 1))ᵀ ∧
      linCurvPlate ϑGrad =
        alternator2Flat * liftFlat (linBendingStrainPlate ϑGrad) +
          appendCol 0 (Pi.single 2 1) *
            (appendCol 0 (Fin.snoc (linDrillingBendingPlate ϑGrad) 0))ᵀ := by
  have h2 : linCurvPlate ϑGrad =
      alternator2Flat * liftFlat (linBendingStrainPlate ϑGrad) +
        appendCol 0 (Pi.single 2 1) *
          (appendCol 0 (Fin.snoc (linDrillingBendingPlate ϑGrad) 0))ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [linCurvPlate_apply, appendZero_apply, alternator2Flat_apply, liftFlat_apply,
        alternator2_apply, appendCol_apply, linBendingStrainPlate_apply,
        linDrillingBendingPlate_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.snoc]
  have h1 : linCurvPlate ϑGrad =
      alternator2Flat * (-(alternator2Flat * linCurvPlate ϑGrad)) +
        appendCol 0 (Pi.single 2 1) * (appendCol 0 ((linCurvPlate ϑGrad)ᵀ *ᵥ Pi.single 2 1))ᵀ := by
    have hC := tensorC_flatPlaneParam_mul_linCurvPlate_eq_block 0 ϑGrad
    rw [tensorC_flatPlaneParam] at hC
    have hN : (linCurvPlate ϑGrad)ᵀ *ᵥ Pi.single 2 1 =
        Fin.snoc (linDrillingBendingPlate ϑGrad) 0 := by
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, linCurvPlate_apply, appendZero_apply,
          linDrillingBendingPlate_apply, Fin.sum_univ_three, Fin.snoc]
    rw [hC, neg_neg, hN]; exact h2
  exact ⟨h1, h2⟩

/-- On `flatPlaneParam`, the symmetric part of `\mathcal{G}^{\mathrm{lin,plate}}` equals the
linearized Koiter metric change tensor `\mathcal{G}_{\mathrm{Koiter}}^{\mathrm{lin}}`. -/
theorem infinitesimalStrain_linMetricChange_flatPlaneParam (x : ℝ²)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    Matrix.infinitesimalStrain (linMetricChangePlate vGrad ϑ) =
      linKoiterMetricChange (gradSurfaceMat ParametricSurface.flatPlaneParam x) vGrad := by
  rw [← linMetricChange_flatPlaneParam x vGrad ϑ, infinitesimalStrain_linMetricChange]

/-- Drilling derivatives `ϑGrad 2 _` drop out of `linBendingStrainPlate`, surviving after
linearization only in the curvature energy through `linDrillingBendingPlate` (Section 4). -/
theorem linBendingStrainPlate_eq_of_rows_zero_one {ϑGrad₁ ϑGrad₂ : Matrix (Fin 3) (Fin 2) ℝ}
    (h0 : ∀ α, ϑGrad₁ 0 α = ϑGrad₂ 0 α) (h1 : ∀ α, ϑGrad₁ 1 α = ϑGrad₂ 1 α) :
    linBendingStrainPlate ϑGrad₁ = linBendingStrainPlate ϑGrad₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]

end PlateMeasures

/-! ### 3. Flat Plate Energy Identity (`\eqref{e89lplate}`) and Discrepancy Analysis -/

section PlateEnergy

/-- Exact expanded flat plate energy density (`\eqref{e89lplate}` with the corrected
$O(h)$ skewness coefficient `2 * b₃ + b₁ / 3`). -/
noncomputable def plateEnergyExpanded (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  let G := linMetricChangePlate vGrad ϑ; let T := linTransverseShearPlate vGrad ϑ
  let R := linBendingStrainPlate ϑGrad; let N := linDrillingBendingPlate ϑGrad
  h * (μ * ‖Matrix.infinitesimalStrain G‖ ^ 2 +
      μc * ‖Matrix.infinitesimalRotation G‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * G.trace ^ 2) +
    h * ((μ + μc) / 2) * ∑ α : Fin 2, T α ^ 2 +
    (h ^ 3 / 12) * (μ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
      μc * ‖Matrix.infinitesimalRotation R‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * R.trace ^ 2) +
    h * μ * Lc ^ 2 * (b₁ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
      (2 * b₃ + b₁ / 3) * ‖Matrix.infinitesimalRotation R‖ ^ 2 + ((b₂ - b₁) / 2) * R.trace ^ 2) +
    h * μ * Lc ^ 2 * ((b₁ + b₂) / 2) * ∑ α : Fin 2, N α ^ 2

theorem plateEnergyExpanded_def (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad =
      let G := linMetricChangePlate vGrad ϑ; let T := linTransverseShearPlate vGrad ϑ
      let R := linBendingStrainPlate ϑGrad; let N := linDrillingBendingPlate ϑGrad
      h * (μ * ‖Matrix.infinitesimalStrain G‖ ^ 2 +
          μc * ‖Matrix.infinitesimalRotation G‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * G.trace ^ 2) +
        h * ((μ + μc) / 2) * ∑ α : Fin 2, T α ^ 2 +
        (h ^ 3 / 12) * (μ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
          μc * ‖Matrix.infinitesimalRotation R‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * R.trace ^ 2) +
        h * μ * Lc ^ 2 * (b₁ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
          (2 * b₃ + b₁ / 3) * ‖Matrix.infinitesimalRotation R‖ ^ 2 +
          ((b₂ - b₁) / 2) * R.trace ^ 2) +
        h * μ * Lc ^ 2 * ((b₁ + b₂) / 2) * ∑ α : Fin 2, N α ^ 2 := by rfl

/-- The expanded flat plate energy expression written in `\eqref{e89lplate}` (line 1117), which
carries `(8 * b₃ + b₁ / 3)` instead of `(2 * b₃ + b₁ / 3)`. -/
noncomputable def plateEnergyPaperClaimed (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) : ℝ :=
  plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad +
    6 * h * μ * Lc ^ 2 * b₃ * ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2

theorem plateEnergyPaperClaimed_def (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad =
      let G := linMetricChangePlate vGrad ϑ; let T := linTransverseShearPlate vGrad ϑ
      let R := linBendingStrainPlate ϑGrad; let N := linDrillingBendingPlate ϑGrad
      h * (μ * ‖Matrix.infinitesimalStrain G‖ ^ 2 +
          μc * ‖Matrix.infinitesimalRotation G‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * G.trace ^ 2) +
        h * ((μ + μc) / 2) * ∑ α : Fin 2, T α ^ 2 +
        (h ^ 3 / 12) * (μ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
          μc * ‖Matrix.infinitesimalRotation R‖ ^ 2 + (lam * μ / (lam + 2 * μ)) * R.trace ^ 2) +
        h * μ * Lc ^ 2 * (b₁ * ‖Matrix.infinitesimalStrain R‖ ^ 2 +
          (8 * b₃ + b₁ / 3) * ‖Matrix.infinitesimalRotation R‖ ^ 2 +
          ((b₂ - b₁) / 2) * R.trace ^ 2) +
        h * μ * Lc ^ 2 * ((b₁ + b₂) / 2) * ∑ α : Fin 2, N α ^ 2 := by
  change plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad +
      6 * h * μ * Lc ^ 2 * b₃ * ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2 = _
  rw [plateEnergyExpanded_def]; ring

/-- Specialization of `shellEnergyH5` to `flatPlaneParam`, showing automatic absence of
$O(h^5)$ terms and exact agreement with the flat plate variational integrand
(`\eqref{e89lplate}`). -/
theorem shellEnergyH5_flatPlaneParam (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (x : ℝ²)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
        (gaussCurv ParametricSurface.flatPlaneParam x)
        (meanCurv ParametricSurface.flatPlaneParam x)
        (tensorB ParametricSurface.flatPlaneParam x)
        (tensorC ParametricSurface.flatPlaneParam x)
        (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
          (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ vGrad ϑ)
        (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ ϑGrad) =
      h * shellEnergy μ lam μc (linStrainPlate vGrad ϑ) +
        (h ^ 3 / 12) *
          shellEnergy μ lam μc (tensorC ParametricSurface.flatPlaneParam x * linCurvPlate ϑGrad) +
        h * curvEnergy μ Lc b₁ b₂ b₃ (linCurvPlate ϑGrad) := by
  rw [shellEnergyH5_def, shellMembEnergy_def, shellMembBendEnergy_def, shellBendCurvEnergy_def,
    gaussCurv_flatPlaneParam, meanCurv_flatPlaneParam, tensorB_flatPlaneParam,
    linStrainMat_flatPlaneParam, linCurvMat_flatPlaneParam]
  simp only [zero_mul, zero_div, add_zero, sub_zero, Matrix.mul_zero, zero_add, pow_two,
    shellEnergyBilin_zero_right, mpEnergy_zero, curvEnergy_zero]; ring

/-- On `flatPlaneParam`, the truncated $O(h^3)$ and full $O(h^5)$ energy densities agree. -/
theorem shellEnergyH3_flatPlaneParam (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (x : ℝ²)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h
        (gaussCurv ParametricSurface.flatPlaneParam x)
        (meanCurv ParametricSurface.flatPlaneParam x)
        (tensorB ParametricSurface.flatPlaneParam x)
        (tensorC ParametricSurface.flatPlaneParam x)
        (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
          (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ vGrad ϑ)
        (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ ϑGrad) =
      shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
        (gaussCurv ParametricSurface.flatPlaneParam x)
        (meanCurv ParametricSurface.flatPlaneParam x)
        (tensorB ParametricSurface.flatPlaneParam x)
        (tensorC ParametricSurface.flatPlaneParam x)
        (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
          (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ vGrad ϑ)
        (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ ϑGrad) := by
  rw [shellEnergyH5_flatPlaneParam, shellEnergyH3_def, gaussCurv_flatPlaneParam,
    meanCurv_flatPlaneParam, tensorB_flatPlaneParam, linStrainMat_flatPlaneParam,
    linCurvMat_flatPlaneParam]
  simp only [zero_mul, zero_div, add_zero, sub_zero, Matrix.mul_zero, zero_add,
    shellEnergyBilin_zero_right, curvEnergy_zero]; ring

private lemma frobenius_norm_sq_fin2_sym (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.infinitesimalStrain M‖ ^ 2 =
      M 0 0 ^ 2 + M 1 1 ^ 2 + (1 / 2 : ℝ) * (M 0 1 + M 1 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Matrix.infinitesimalStrain_apply]; ring

private lemma frobenius_norm_sq_fin2_skew (M : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖Matrix.infinitesimalRotation M‖ ^ 2 = (1 / 2 : ℝ) * (M 0 1 - M 1 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Matrix.infinitesimalRotation_apply]; ring

private lemma shellEnergy_appendZero_blockMat (μ lam μc : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ)
    (T : Fin 2 → ℝ) :
    shellEnergy μ lam μc (appendZero (blockMat G T)) =
      (μ * ‖Matrix.infinitesimalStrain G‖ ^ 2 + μc * ‖Matrix.infinitesimalRotation G‖ ^ 2 +
        (lam * μ / (lam + 2 * μ)) * G.trace ^ 2) +
      ((μ + μc) / 2) * ∑ α : Fin 2, T α ^ 2 := by
  have hsym : ‖Matrix.infinitesimalStrain (appendZero (blockMat G T))‖ ^ 2 =
      ‖Matrix.infinitesimalStrain G‖ ^ 2 + (1 / 2 : ℝ) * ∑ α : Fin 2, T α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, frobenius_norm_sq_fin2_sym]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.infinitesimalStrain_apply,
      appendZero_apply, blockMat_apply]; norm_num; ring
  have hskew : ‖Matrix.infinitesimalRotation (appendZero (blockMat G T))‖ ^ 2 =
      ‖Matrix.infinitesimalRotation G‖ ^ 2 + (1 / 2 : ℝ) * ∑ α : Fin 2, T α ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul, frobenius_norm_sq_fin2_skew]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.infinitesimalRotation_apply,
      appendZero_apply, blockMat_apply]; norm_num; ring
  have htr : (appendZero (blockMat G T)).trace = G.trace := by
    simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two, appendZero_apply, blockMat_apply]
  rw [shellEnergy_def, hsym, hskew, htr]; ring

private lemma shellEnergy_neg_liftFlat (μ lam μc : ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) :
    shellEnergy μ lam μc (-liftFlat R) =
      μ * ‖Matrix.infinitesimalStrain R‖ ^ 2 + μc * ‖Matrix.infinitesimalRotation R‖ ^ 2 +
        (lam * μ / (lam + 2 * μ)) * R.trace ^ 2 := by
  have hneg : -liftFlat R = (-1 : ℝ) • liftFlat R := by simp
  have hlift : liftFlat R = appendZero (blockMat R 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [liftFlat_apply, appendZero_apply, blockMat_apply]
  rw [hneg, shellEnergy_smul, hlift, shellEnergy_appendZero_blockMat]; simp

private lemma curvEnergy_appendZero (μ Lc b₁ b₂ b₃ : ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    curvEnergy μ Lc b₁ b₂ b₃ (appendZero ϑGrad) =
      μ * Lc ^ 2 * (b₁ * ‖Matrix.infinitesimalStrain (linBendingStrainPlate ϑGrad)‖ ^ 2 +
        (2 * b₃ + b₁ / 3) * ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2 +
        ((b₂ - b₁) / 2) * (linBendingStrainPlate ϑGrad).trace ^ 2 +
        ((b₁ + b₂) / 2) * ∑ α : Fin 2, linDrillingBendingPlate ϑGrad α ^ 2) := by
  set K := appendZero ϑGrad; set R := linBendingStrainPlate ϑGrad
  set N := linDrillingBendingPlate ϑGrad
  have htrK : K.trace = ϑGrad 0 0 + ϑGrad 1 1 := by
    simp [K, Matrix.trace, Fin.sum_univ_three, appendZero_apply]
  have hdev : ‖Elasticity.deviatoric (Matrix.infinitesimalStrain K)‖ ^ 2 =
      ‖Matrix.infinitesimalStrain K‖ ^ 2 - (1 / 3 : ℝ) * K.trace ^ 2 := by
    have hp := Elasticity.frobenius_norm_sq_eq_trace_add_deviatoric (Matrix.infinitesimalStrain K)
    rw [Matrix.trace_infinitesimalStrain] at hp; norm_num [Fintype.card_fin] at hp; linarith [hp]
  have hsymK : ‖Matrix.infinitesimalStrain K‖ ^ 2 =
      ϑGrad 0 0 ^ 2 + ϑGrad 1 1 ^ 2 + (1 / 2 : ℝ) * (ϑGrad 0 1 + ϑGrad 1 0) ^ 2 +
        (1 / 2 : ℝ) * (ϑGrad 2 0 ^ 2 + ϑGrad 2 1 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [K, Fin.sum_univ_three, Matrix.infinitesimalStrain_apply, appendZero_apply]
    norm_num; ring
  have hskewK : ‖Matrix.infinitesimalRotation K‖ ^ 2 =
      (1 / 2 : ℝ) * (ϑGrad 0 1 - ϑGrad 1 0) ^ 2 +
        (1 / 2 : ℝ) * (ϑGrad 2 0 ^ 2 + ϑGrad 2 1 ^ 2) := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp only [K, Fin.sum_univ_three, Matrix.infinitesimalRotation_apply, appendZero_apply]
    norm_num; ring
  have hsymR : ‖Matrix.infinitesimalStrain R‖ ^ 2 =
      (-ϑGrad 1 0) ^ 2 + (ϑGrad 0 1) ^ 2 + (1 / 2 : ℝ) * (-ϑGrad 1 1 + ϑGrad 0 0) ^ 2 := by
    rw [frobenius_norm_sq_fin2_sym]; simp [R]
  have hskewR : ‖Matrix.infinitesimalRotation R‖ ^ 2 =
      (1 / 2 : ℝ) * (-ϑGrad 1 1 - ϑGrad 0 0) ^ 2 := by
    rw [frobenius_norm_sq_fin2_skew]; simp [R]
  have htrR : R.trace = -ϑGrad 1 0 + ϑGrad 0 1 := by simp [R, Matrix.trace, Fin.sum_univ_two]
  have hN : ∑ α : Fin 2, N α ^ 2 = ϑGrad 2 0 ^ 2 + ϑGrad 2 1 ^ 2 := by simp [N, Fin.sum_univ_two]
  rw [curvEnergy_def, hdev, hsymK, hskewK, htrK, hsymR, hskewR, htrR, hN]; ring

/-- Exact expanded flat plate energy identity (`\eqref{e89lplate}` with the corrected
$O(h)$ skewness coefficient `2 * b₃ + b₁ / 3`). -/
theorem plateEnergyExpanded_eq (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    h * shellEnergy μ lam μc (linStrainPlate vGrad ϑ) +
      (h ^ 3 / 12) * shellEnergy μ lam μc (alternator2Flat * linCurvPlate ϑGrad) +
      h * curvEnergy μ Lc b₁ b₂ b₃ (linCurvPlate ϑGrad) =
      plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad := by
  have hC : alternator2Flat * linCurvPlate ϑGrad = -liftFlat (linBendingStrainPlate ϑGrad) := by
    simpa [tensorC_flatPlaneParam] using tensorC_flatPlaneParam_mul_linCurvPlate_eq_block 0 ϑGrad
  rw [linStrainPlate_eq_block, shellEnergy_appendZero_blockMat, hC, shellEnergy_neg_liftFlat,
    linCurvPlate_def, curvEnergy_appendZero, plateEnergyExpanded_def]; ring

/-- Full bridge from `shellEnergyH5` on `flatPlaneParam` to `plateEnergyExpanded`. -/
theorem shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (x : ℝ²)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
        (gaussCurv ParametricSurface.flatPlaneParam x)
        (meanCurv ParametricSurface.flatPlaneParam x)
        (tensorB ParametricSurface.flatPlaneParam x)
        (tensorC ParametricSurface.flatPlaneParam x)
        (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
          (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ vGrad ϑ)
        (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹ ϑGrad) =
      plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad := by
  rw [shellEnergyH5_flatPlaneParam, tensorC_flatPlaneParam, plateEnergyExpanded_eq]

/-- Pointwise discrepancy between the expression claimed in `\eqref{e89lplate}` (line 1117) and
the exact flat plate energy density `plateEnergyExpanded`. -/
theorem plateEnergyPaperClaimed_sub_plateEnergyExpanded (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad -
      plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad =
      6 * h * μ * Lc ^ 2 * b₃ *
        ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2 := by
  change plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad + _ - _ = _; ring

/-- Pointwise counterexample to the coefficient `8 * b₃ + b₁ / 3` in `\eqref{e89lplate}`
(line 1117): for every admissible `(μ, lam, μc, Lc, b₁, b₂, b₃, h)` and every `ϑGrad` with
nonvanishing `skew (linBendingStrainPlate ϑGrad)`, the claimed expression strictly exceeds the
true shell energy; exhibited concretely at `vGrad = 0`, `ϑ = 0`,
`ϑGrad = ![![1, 0], ![0, 0], ![0, 0]]`. -/
theorem erratum_e89lplate_pointwise {μ lam μc Lc b₁ b₂ b₃ h : ℝ}
    (hμ : 0 < μ) (hLc : 0 < Lc) (hb₃ : 0 < b₃) (hh : 0 < h) :
    (∀ (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ),
      Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad) ≠ 0 →
      shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
          (gaussCurv ParametricSurface.flatPlaneParam 0)
          (meanCurv ParametricSurface.flatPlaneParam 0)
          (tensorB ParametricSurface.flatPlaneParam 0)
          (tensorC ParametricSurface.flatPlaneParam 0)
          (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam 0)
            (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ vGrad ϑ)
          (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ ϑGrad) <
        plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad) ∧
    (let ϑGrad : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 0], ![0, 0]]
     shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
         (gaussCurv ParametricSurface.flatPlaneParam 0)
         (meanCurv ParametricSurface.flatPlaneParam 0)
         (tensorB ParametricSurface.flatPlaneParam 0)
         (tensorC ParametricSurface.flatPlaneParam 0)
         (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam 0)
           (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ 0 0)
         (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ ϑGrad) <
       plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h 0 0 ϑGrad) := by
  have hgen : ∀ (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ)
      (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ),
      Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad) ≠ 0 →
      shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
          (gaussCurv ParametricSurface.flatPlaneParam 0)
          (meanCurv ParametricSurface.flatPlaneParam 0)
          (tensorB ParametricSurface.flatPlaneParam 0)
          (tensorC ParametricSurface.flatPlaneParam 0)
          (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam 0)
            (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ vGrad ϑ)
          (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam 0)⁻¹ ϑGrad) <
        plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h vGrad ϑ ϑGrad := by
    intro vGrad ϑ ϑGrad hne
    rw [shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded]
    have hdiff := plateEnergyPaperClaimed_sub_plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
      vGrad ϑ ϑGrad
    have hnorm : 0 < ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpos : 0 < 6 * h * μ * Lc ^ 2 * b₃ *
        ‖Matrix.infinitesimalRotation (linBendingStrainPlate ϑGrad)‖ ^ 2 := by positivity
    linarith only [hdiff, hpos]
  refine ⟨hgen, hgen 0 0 (Matrix.of ![![1, 0], ![0, 0], ![0, 0]]) fun h0 ↦ ?_⟩
  have h10 := congrFun (congrFun h0 1) 0
  simp only [Matrix.infinitesimalRotation_apply, linBendingStrainPlate_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply] at h10
  norm_num at h10

private lemma deriv_partial_zero_ne_zero_of_compact_support {f : ℝ² → ℝ} {x₀ : ℝ²}
    (hf_cd : ContDiff ℝ 2 f) (hf_comp : HasCompactSupport f) (hx0 : f x₀ = 1) :
    ∃ x₁ : ℝ², fderiv ℝ f x₁ (EuclideanSpace.single 0 1) ≠ 0 := by
  by_contra hall; push Not at hall
  let e0 : ℝ² := EuclideanSpace.single 0 1; let φ : ℝ → ℝ := fun t ↦ f (x₀ + t • e0)
  have hderiv : ∀ t : ℝ, deriv φ t = 0 := fun t ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x₀ + s • e0) e0 t := by
      simpa using ((hasDerivAt_id t).smul_const e0).const_add x₀
    have hcomp := (hf_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      t hγ
    rw [hall (x₀ + t • e0)] at hcomp; exact hcomp.deriv
  have hconst : ∀ t : ℝ, φ t = φ 0 := fun t ↦ is_const_of_deriv_eq_zero
    ((hf_cd.differentiable (by norm_num)).comp
      ((differentiable_const x₀).add (differentiable_id.smul_const e0))) hderiv t 0
  obtain ⟨R, hR⟩ := hf_comp.isCompact.isBounded.subset_ball 0
  let t : ℝ := max 0 R + ‖x₀‖ + 1
  have hnorm_pt : R < ‖x₀ + t • e0‖ := by
    have htri := norm_sub_le (x₀ + t • e0) x₀
    have hte : ‖x₀ + t • e0 - x₀‖ = t := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        norm_euclideanSingle, mul_one]
    linarith only [htri, hte, le_max_right 0 R]
  have hout : x₀ + t • e0 ∉ tsupport f := fun hmem ↦ by
    have hball := hR hmem; rw [mem_ball_zero_iff] at hball; linarith only [hball, hnorm_pt]
  have hf0 : f (x₀ + t • e0) = 0 := image_eq_zero_of_notMem_tsupport hout
  have ht1 := hconst t; change f (x₀ + t • e0) = f (x₀ + (0 : ℝ) • e0) at ht1
  simp only [zero_smul, add_zero, hx0, hf0] at ht1; norm_num at ht1

/-- Integral counterexample to `\eqref{e89lplate}` (line 1117) on ANY nonempty open set
`Ω ⊆ ℝ²`: there exists a smooth compactly supported pair `(v, ϑ)` with `v = 0` and
`tsupport ϑ ⊆ Ω` for which the true integrated $O(h^5)$ plate energy on `Ω` is strictly smaller
than the integral of `plateEnergyPaperClaimed` whenever `μ, Lc, b₃, h > 0`. -/
theorem erratum_e89lplate_integral {Ω : Set ℝ²} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    {μ lam μc Lc b₁ b₂ b₃ h : ℝ} (hμ : 0 < μ) (hLc : 0 < Lc) (hb₃ : 0 < b₃) (hh : 0 < h) :
    ∃ (v ϑ : ℝ² → ℝ³), v = 0 ∧ ContDiff ℝ (2 : ℕ) ϑ ∧ HasCompactSupport ϑ ∧
      tsupport ϑ ⊆ Ω ∧
      IntegrableOn (fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) Ω volume ∧
      IntegrableOn (fun x ↦ plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) Ω volume ∧
      (∫ x in Ω, shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
          (gaussCurv ParametricSurface.flatPlaneParam x)
          (meanCurv ParametricSurface.flatPlaneParam x)
          (tensorB ParametricSurface.flatPlaneParam x)
          (tensorC ParametricSurface.flatPlaneParam x)
          (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
            (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹
            (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)))
          (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹
            (gradSurfaceMat ϑ x)) *
          (gradTheta0 ParametricSurface.flatPlaneParam x).det ∂volume) <
        (∫ x in Ω, plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h
          (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x) ∂volume) := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  obtain ⟨f, hf_tsupp, hf_comp, hf_cd, _, hf_x0⟩ :=
    exists_contDiff_tsupport_subset (n := (2 : ℕ)) (hΩ_open.mem_nhds hx₀)
  let e30 : ℝ³ := EuclideanSpace.single 0 1; let e20 : ℝ² := EuclideanSpace.single 0 1
  let e21 : ℝ² := EuclideanSpace.single 1 1; let v : ℝ² → ℝ³ := 0
  let ϑ : ℝ² → ℝ³ := fun x ↦ f x • e30
  have hgrad_v : ∀ x, gradSurfaceMat v x = 0 := fun x ↦ by
    ext i α; simp [gradSurfaceMat_apply, ParametricSurface.paramTangent_def, v]
  have hgrad_ϑ : ∀ x, gradSurfaceMat ϑ x = Matrix.of fun i α ↦
      if i = 0 then fderiv ℝ f x (EuclideanSpace.single α 1) else 0 := fun x ↦ by
    have hfd : fderiv ℝ ϑ x = (fderiv ℝ f x).smulRight e30 :=
      (((hf_cd.differentiable (by norm_num)).differentiableAt).hasFDerivAt.smul_const e30).fderiv
    ext i α; rw [gradSurfaceMat_apply, ParametricSurface.paramTangent_def, hfd]
    fin_cases i <;> simp [e30]
  have hR_skew_sq : ∀ x, ‖Matrix.infinitesimalRotation (linBendingStrainPlate
      (gradSurfaceMat ϑ x))‖ ^ 2 = (1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2 := fun x ↦ by
    rw [frobenius_norm_sq_fin2_skew, linBendingStrainPlate_apply, linBendingStrainPlate_apply,
      hgrad_ϑ]; simp [e20]
  have hvanish : ∀ {x : ℝ²}, x ∉ tsupport f → f x = 0 ∧ fderiv ℝ f x = 0 := fun {x} hnot ↦ by
    have hev : f =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono ((isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hnot)
        fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy
    exact ⟨image_eq_zero_of_notMem_tsupport hnot, by rw [hev.fderiv_eq]; simp⟩
  let g : ℝ² → ℝ := fun x ↦ (fderiv ℝ f x e20) ^ 2
  have hfd_cont : Continuous (fun x ↦ fderiv ℝ f x) := hf_cd.continuous_fderiv (by norm_num)
  have hg_cont : Continuous g := (hfd_cont.clm_apply continuous_const).pow 2
  have hg_supp_sub : Function.support g ⊆ tsupport f := fun x hx ↦ by
    by_contra hnot; exact hx (by simp [g, (hvanish hnot).2])
  have hg_int : Integrable g volume := hg_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hf_comp.isCompact hg_supp_sub)
  obtain ⟨x₁, hx₁⟩ := deriv_partial_zero_ne_zero_of_compact_support hf_cd hf_comp hf_x0
  have hpos_int : 0 < ∫ x in Ω, g x ∂volume := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      hg_int.integrableOn]
    exact (hg_cont.isOpen_support.inter hΩ_open).measure_pos volume
      ⟨x₁, by simpa [g, e20] using hx₁, hf_tsupp (hg_supp_sub (by simpa [g, e20] using hx₁))⟩
  have hE_eq : (fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) = fun x ↦
      h * ((μ + μc) / 2) * (f x) ^ 2 +
        (h ^ 3 / 12) * (μ * ((fderiv ℝ f x e21) ^ 2 + (1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2) +
          μc * ((1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2) +
          (lam * μ / (lam + 2 * μ)) * (fderiv ℝ f x e21) ^ 2) +
        h * μ * Lc ^ 2 * (b₁ * ((fderiv ℝ f x e21) ^ 2 + (1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2) +
          (2 * b₃ + b₁ / 3) * ((1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2) +
          ((b₂ - b₁) / 2) * (fderiv ℝ f x e21) ^ 2) := by
    funext x; rw [plateEnergyExpanded_def]
    have hG : linMetricChangePlate (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hgrad_v, ϑ, e30]
    have hT : ∑ α : Fin 2, linTransverseShearPlate (gradSurfaceMat v x)
        (WithLp.ofLp (ϑ x)) α ^ 2 = (f x) ^ 2 := by
      simp [Fin.sum_univ_two, hgrad_v, ϑ, e30]
    have hR_sym : ‖Matrix.infinitesimalStrain (linBendingStrainPlate
        (gradSurfaceMat ϑ x))‖ ^ 2 =
        (fderiv ℝ f x e21) ^ 2 + (1 / 2 : ℝ) * (fderiv ℝ f x e20) ^ 2 := by
      rw [frobenius_norm_sq_fin2_sym]; simp [hgrad_ϑ, e20, e21]
    have hR_tr : (linBendingStrainPlate (gradSurfaceMat ϑ x)).trace = fderiv ℝ f x e21 := by
      simp [Matrix.trace, Fin.sum_univ_two, hgrad_ϑ, e21]
    have hN : ∑ α : Fin 2, linDrillingBendingPlate (gradSurfaceMat ϑ x) α ^ 2 = 0 := by
      simp [hgrad_ϑ]
    dsimp only; rw [hG, hT, hR_sym, hR_skew_sq, hR_tr, hN]; simp [e20]
  have hE_cont : Continuous (fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
      (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) := by
    have hc0 := hf_cd.continuous
    have hc1 := hfd_cont.clm_apply (continuous_const : Continuous fun _ : ℝ² ↦ e20)
    have hc2 := hfd_cont.clm_apply (continuous_const : Continuous fun _ : ℝ² ↦ e21)
    rw [hE_eq]; fun_prop
  have hE_supp : Function.support (fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
      (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) ⊆ tsupport f := fun x hx ↦ by
    by_contra hnot; obtain ⟨hf0, hfd0⟩ := hvanish hnot
    apply hx; rw [hE_eq]; dsimp only; rw [hf0, hfd0]; simp
  have hE_int : IntegrableOn (fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
      (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) Ω volume :=
    (hE_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hf_comp.isCompact hE_supp)).integrableOn
  have hdiff_fn : (fun x ↦ plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) =
      fun x ↦ plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x) +
        (3 * h * μ * Lc ^ 2 * b₃) * g x := by
    funext x
    have hd := plateEnergyPaperClaimed_sub_plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
      (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)
    rw [hR_skew_sq] at hd
    change _ = _ + (3 * h * μ * Lc ^ 2 * b₃) * (fderiv ℝ f x e20) ^ 2; linarith only [hd]
  have hC_int : IntegrableOn (fun x ↦ plateEnergyPaperClaimed μ lam μc Lc b₁ b₂ b₃ h
      (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x)) Ω volume :=
    hdiff_fn ▸ hE_int.add (hg_int.integrableOn.const_mul _)
  have hϑ_comp : HasCompactSupport ϑ :=
    HasCompactSupport.comp_left (f := f) (g := fun c : ℝ ↦ c • e30) hf_comp (zero_smul ℝ e30)
  refine ⟨v, ϑ, rfl, hf_cd.smul contDiff_const, hϑ_comp,
    (tsupport_smul_subset_left f (fun _ ↦ e30)).trans hf_tsupp, hE_int, hC_int, ?_⟩
  have hlhs : (∫ x in Ω, shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h
        (gaussCurv ParametricSurface.flatPlaneParam x)
        (meanCurv ParametricSurface.flatPlaneParam x)
        (tensorB ParametricSurface.flatPlaneParam x)
        (tensorC ParametricSurface.flatPlaneParam x)
        (linStrainMat (gradSurfaceMat ParametricSurface.flatPlaneParam x)
          (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹
          (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)))
        (linCurvMat (gradTheta0 ParametricSurface.flatPlaneParam x)⁻¹
          (gradSurfaceMat ϑ x)) *
        (gradTheta0 ParametricSurface.flatPlaneParam x).det ∂volume) =
      ∫ x in Ω, plateEnergyExpanded μ lam μc Lc b₁ b₂ b₃ h
        (gradSurfaceMat v x) (WithLp.ofLp (ϑ x)) (gradSurfaceMat ϑ x) ∂volume := by
    refine setIntegral_congr_fun hΩ_open.measurableSet fun x _ ↦ ?_
    rw [det_gradTheta0_flatPlaneParam, mul_one, shellEnergyH5_flatPlaneParam_eq_plateEnergyExpanded]
  rw [hlhs, hdiff_fn, integral_add hE_int (hg_int.integrableOn.const_mul _), integral_const_mul]
  have hpos_term : 0 < (3 * h * μ * Lc ^ 2 * b₃) * ∫ x in Ω, g x ∂volume :=
    mul_pos (by positivity) hpos_int
  linarith only [hpos_term]

end PlateEnergy

end Papers.arxiv_2208_04574

end
