module

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Papers.arxiv_2208_04574.MatrixAlgebra

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cosserat Shell Geometry, Nonlinear and Linearized Strain Measures, and Spectral Bounds

Pointwise differential geometry of $y_0 : \mathbb{R}^2 \to \mathbb{R}^3$, shell tensors
$\mathrm{A}_{y_0}, \mathrm{B}_{y_0}, \mathrm{C}_{y_0}$, nonlinear and linearized Cosserat shell
strain/bending measures, and pointwise Korn/coercivity bounds
(`linear-models.tex`, Sections 2.2, 2.4, 3.1, and 3.2.1).

## Main declarations

- **Reference frame**: `gradSurfaceMat`, `unitNormalVec`, `gradTheta0`, `contraVec`,
  `det_gradTheta0_eq_norm_normalCross`, `transpose_gradTheta0_mul_gradTheta0`,
  `contraVec_dot_tangent`, `contraVec_two_eq_unitNormal`,
  `unitNormalVec_cross_paramTangent_zero`, `paramTangent_one_cross_unitNormalVec`.
- **Curvatures & shell tensors**: `weingartenMap`, `gaussCurv`, `meanCurv`, `principalCurv1`,
  `principalCurv2`, `principalCurvMaxAbs`, `gradN0`, `tensorA`, `tensorB`, `tensorC`, `liftedI`,
  `liftedII`, Remark `propAB` (i–iii), Remark `\eqref{ec5}` (`\eqref{defC2}`, `\eqref{ec7}`),
  `meanCurv_sq_sub_gaussCurv_nonneg`, `principalCurv1_add_principalCurv2`,
  `principalCurv1_mul_principalCurv2`, `frobenius_norm_mul_tensorB_le`,
  `frobenius_norm_mul_tensorB_sub_le`, `frobenius_norm_tensorC_mul_le`.
- **Nonlinear & linearized measures**: `nonlinStrain`, `nonlinCurv`, `nonlinMetricChange`,
  `nonlinTransverseShear`, `nonlinBendingStrain`, `nonlinBending_normal_deriv`,
  `nonlinStrain_mul_tensorA`, `tensorC_mul_nonlinCurv_mul_tensorA`, `nonlinStrain_eq_block`,
  `tensorC_mul_nonlinCurv_eq_block`, `nonlinCurvChange_eq_block`, `linStrainMat`, `linCurvMat`,
  `linMetricChange`, `linTransverseShear`, `linBendingStrain`, `linKoiterMetricChange`,
  `linStrainMat_mul_tensorA`, `linCurvMat_mul_tensorA`, `frobenius_norm_sq_appendZero_mul_inv_ge`,
  `frobenius_norm_sq_appendZero_mul_inv_gradTheta0_ge`.

## Formalization Notes

- `\eqref{eq5}` (line 505): bottom-left block writes `+\mathcal{T}\,\mathrm{L}_{y_0}^2` inside
  `-[\nabla\Theta]^{-T}(\cdots)[\nabla\Theta]^{-1}` instead of `-\mathcal{T}\,\mathrm{L}_{y_0}^2`
  (`nonlinCurvChange_eq_block`). Line 739 (`\eqref{equ3}`) writes `u` for `v`; line 746 has `]`.
-/

public section
noncomputable section
namespace Papers.arxiv_2208_04574

open Matrix
open scoped ContDiff Matrix Matrix.Norms.Frobenius InnerProductSpace Topology
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Reference-Surface Geometry, `gradTheta0`, and Contravariant Frame -/

section ReferenceGeometry
section RefDefs
variable (y₀ : ℝ² → ℝ³) (x : ℝ²)
/-- Surface gradient matrix `∇y₀(x) ∈ ℝ^{3 × 2}` with columns `paramTangent y₀ x 0, 1`. -/
def gradSurfaceMat : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i α ↦ WithLp.ofLp (ParametricSurface.paramTangent y₀ x α) i
theorem gradSurfaceMat_def : gradSurfaceMat y₀ x =
    Matrix.of fun i α ↦ WithLp.ofLp (ParametricSurface.paramTangent y₀ x α) i := by rfl
@[simp, grind =] theorem gradSurfaceMat_apply (i : Fin 3) (α : Fin 2) :
    gradSurfaceMat y₀ x i α = WithLp.ofLp (ParametricSurface.paramTangent y₀ x α) i := by rfl
/-- Gram identity `(gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat y₀ x = firstFundForm y₀ x`. -/
theorem transpose_gradSurfaceMat_mul_gradSurfaceMat :
    (gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat y₀ x = ParametricSurface.firstFundForm y₀ x := by
  ext α β; simp [Matrix.mul_apply, ParametricSurface.firstFundForm_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
/-- Unit normal vector `n₀(x) ∈ Fin 3 → ℝ`. -/
def unitNormalVec : Fin 3 → ℝ := WithLp.ofLp (ParametricSurface.unitNormal y₀ x)
theorem unitNormalVec_def : unitNormalVec y₀ x = WithLp.ofLp (ParametricSurface.unitNormal y₀ x) :=
  by rfl
@[simp, grind =] theorem unitNormalVec_apply (i : Fin 3) :
    unitNormalVec y₀ x i = WithLp.ofLp (ParametricSurface.unitNormal y₀ x) i := by rfl
/-- `unitNormalVec y₀ x` is orthogonal to both columns of `gradSurfaceMat y₀ x`. -/
theorem transpose_gradSurfaceMat_mulVec_unitNormalVec :
    (gradSurfaceMat y₀ x)ᵀ *ᵥ unitNormalVec y₀ x = 0 := by
  ext α; simpa [Matrix.mulVec, dotProduct, mul_comm, unitNormalVec_def,
    EuclideanSpace.inner_eq_star_dotProduct] using
    ParametricSurface.inner_paramTangent_unitNormal y₀ x α
/-- Reference midsurface gradient `∇Θ(x, 0) = (∇y₀(x) | n₀(x)) ∈ ℝ^{3 × 3}`. -/
def gradTheta0 : Matrix (Fin 3) (Fin 3) ℝ := appendCol (gradSurfaceMat y₀ x) (unitNormalVec y₀ x)
theorem gradTheta0_def :
    gradTheta0 y₀ x = appendCol (gradSurfaceMat y₀ x) (unitNormalVec y₀ x) := by rfl
@[simp, grind =] theorem gradTheta0_apply (i j : Fin 3) :
    gradTheta0 y₀ x i j = appendCol (gradSurfaceMat y₀ x) (unitNormalVec y₀ x) i j := by rfl
/-- Evaluating `gradTheta0 y₀ x` on `e₃` yields `unitNormalVec y₀ x`. -/
theorem gradTheta0_mulVec_single_two : gradTheta0 y₀ x *ᵥ Pi.single 2 1 = unitNormalVec y₀ x := by
  ext i; simp [gradTheta0_def, Matrix.mulVec_single]
private lemma det_appendCol (M : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    (appendCol M v).det = v ⬝ᵥ ((fun i ↦ M i 0) ⨯₃ (fun i ↦ M i 1)) := by
  rw [Matrix.det_fin_three, vec3_dotProduct, cross_apply]
  simp only [appendCol_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring
/-- Determinant identity `det (gradTheta0 y₀ x) = ‖normalCross y₀ x‖`. -/
theorem det_gradTheta0_eq_norm_normalCross :
    (gradTheta0 y₀ x).det = ‖ParametricSurface.normalCross y₀ x‖ := by
  rw [gradTheta0_def, det_appendCol]
  have hc : (fun i ↦ gradSurfaceMat y₀ x i 0) ⨯₃ (fun i ↦ gradSurfaceMat y₀ x i 1) =
      WithLp.ofLp (ParametricSurface.normalCross y₀ x) := by
    rw [ParametricSurface.normalCross_def]; rfl
  have hd : WithLp.ofLp (ParametricSurface.normalCross y₀ x) ⬝ᵥ
      WithLp.ofLp (ParametricSurface.normalCross y₀ x) = ‖ParametricSurface.normalCross y₀ x‖ ^ 2 :=
    by rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hc, unitNormalVec_def, ParametricSurface.unitNormal_def, WithLp.ofLp_smul,
    smul_dotProduct, smul_eq_mul, hd]
  by_cases h : ‖ParametricSurface.normalCross y₀ x‖ = 0
  · simp [h]
  · field_simp [h]
/-- Determinant identity `det (gradTheta0 y₀ x) = areaElement y₀ x`. -/
theorem det_gradTheta0_eq_areaElement :
    (gradTheta0 y₀ x).det = ParametricSurface.areaElement y₀ x := by
  rw [det_gradTheta0_eq_norm_normalCross, ParametricSurface.areaElement_eq_norm_normalCross]
/-- Contravariant basis vector `a^j` (`j : Fin 3`), row `j` of `[∇Θ]⁻¹`. -/
def contraVec (j : Fin 3) : Fin 3 → ℝ := (gradTheta0 y₀ x)⁻¹ j
theorem contraVec_def (j : Fin 3) : contraVec y₀ x j = (gradTheta0 y₀ x)⁻¹ j := by rfl
@[simp, grind =] theorem contraVec_apply (j i : Fin 3) :
    contraVec y₀ x j i = (gradTheta0 y₀ x)⁻¹ j i := by rfl
end RefDefs

section RefRegular
variable {y₀ : ℝ² → ℝ³} {x : ℝ²}
/-- At a regular point (`normalCross y₀ x ≠ 0`), `n₀ ⬝ᵥ n₀ = 1`. -/
theorem dotProduct_unitNormalVec_self (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    unitNormalVec y₀ x ⬝ᵥ unitNormalVec y₀ x = 1 := by
  rw [unitNormalVec_def, ← star_trivial (WithLp.ofLp (ParametricSurface.unitNormal y₀ x)),
    ← EuclideanSpace.inner_eq_star_dotProduct]
  exact ParametricSurface.inner_self_unitNormal_of_ne_zero hnc
/-- At a regular point (`normalCross y₀ x ≠ 0`), `(gradTheta0 y₀ x).det` is a unit. -/
theorem isUnit_det_gradTheta0 (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    IsUnit (gradTheta0 y₀ x).det := by
  rw [det_gradTheta0_eq_norm_normalCross]; exact (norm_ne_zero_iff.mpr hnc).isUnit
/-- Metric factorization `(∇Θ)ᵀ * ∇Θ = liftHat I_{y₀}` at a regular point. -/
theorem transpose_gradTheta0_mul_gradTheta0 (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (gradTheta0 y₀ x)ᵀ * gradTheta0 y₀ x = liftHat (ParametricSurface.firstFundForm y₀ x) := by
  rw [gradTheta0_def, transpose_appendCol_mul_appendCol_self_of_orth
    (transpose_gradSurfaceMat_mulVec_unitNormalVec y₀ x) (dotProduct_unitNormalVec_self hnc),
    transpose_gradSurfaceMat_mul_gradSurfaceMat]
/-- Inverse metric identity `[∇Θ]⁻¹ * [∇Θ]⁻ᵀ = liftHat (I_{y₀}⁻¹)` at a regular point. -/
theorem inv_gradTheta0_mul_inv_transpose (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (gradTheta0 y₀ x)⁻¹ * ((gradTheta0 y₀ x)⁻¹)ᵀ =
      liftHat (ParametricSurface.invFirstFundForm y₀ x) := by
  have hG := isUnit_det_gradTheta0 hnc
  have hprod : ((gradTheta0 y₀ x)⁻¹ * ((gradTheta0 y₀ x)⁻¹)ᵀ) *
      liftHat (ParametricSurface.firstFundForm y₀ x) = 1 := by
    rw [← transpose_gradTheta0_mul_gradTheta0 hnc, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ, Matrix.transpose_nonsing_inv,
      Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hG]
  rw [← Matrix.mul_one ((gradTheta0 y₀ x)⁻¹ * ((gradTheta0 y₀ x)⁻¹)ᵀ), ← liftHat_one,
    ← ParametricSurface.firstFundForm_mul_invFirstFundForm hnc, ← liftHat_mul_liftHat,
    ← Matrix.mul_assoc, hprod, Matrix.one_mul]
/-- Full `3 × 3` biorthogonality between contravariant rows and covariant columns. -/
theorem contraVec_dot_col (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (j k : Fin 3) :
    contraVec y₀ x j ⬝ᵥ (gradTheta0 y₀ x)ᵀ k = if j = k then 1 else 0 := by
  simpa [contraVec_def, Matrix.mul_apply, dotProduct, Matrix.one_apply] using
    congrFun (congrFun (Matrix.nonsing_inv_mul (gradTheta0 y₀ x) (isUnit_det_gradTheta0 hnc)) j) k
/-- Biorthogonality `⟨a^α, a_β⟩ = δ^α_β` on tangent vectors. -/
theorem contraVec_dot_tangent (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (α β : Fin 2) :
    contraVec y₀ x α.castSucc ⬝ᵥ WithLp.ofLp (ParametricSurface.paramTangent y₀ x β) =
      if α = β then 1 else 0 := by
  have hcol : (gradTheta0 y₀ x)ᵀ β.castSucc =
      WithLp.ofLp (ParametricSurface.paramTangent y₀ x β) := by
    ext i; rw [Matrix.transpose_apply, gradTheta0_apply, appendCol_castSucc, gradSurfaceMat_apply]
  have h := contraVec_dot_col hnc α.castSucc β.castSucc; rw [hcol] at h; simpa [Fin.ext_iff] using h
private lemma inv_gradTheta0_eq_cross_rows (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    let J := ParametricSurface.areaElement y₀ x
    let a₀ := WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0)
    let a₁ := WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1)
    let n₀ := unitNormalVec y₀ x
    (gradTheta0 y₀ x)⁻¹ = Matrix.of ![J⁻¹ • (a₁ ⨯₃ n₀), J⁻¹ • (n₀ ⨯₃ a₀), n₀] := by
  intro J a₀ a₁ n₀
  have hJ : J ≠ 0 := (ParametricSurface.areaElement_ne_zero_iff y₀ x).mpr hnc
  have htr : n₀ ⬝ᵥ (a₀ ⨯₃ a₁) = J := by
    change n₀ ⬝ᵥ (a₀ ⨯₃ a₁) = ParametricSurface.areaElement y₀ x
    rw [← det_gradTheta0_eq_areaElement y₀ x, gradTheta0_def, det_appendCol]; rfl
  have hn (α : Fin 2) : n₀ ⬝ᵥ WithLp.ofLp (ParametricSurface.paramTangent y₀ x α) = 0 := by
    simpa [n₀, unitNormalVec_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      ParametricSurface.inner_unitNormal_paramTangent y₀ x α
  refine Matrix.inv_eq_left_inv ?_; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hcol (c : Fin 3) : (fun k ↦ gradTheta0 y₀ x k c) = ![a₀, a₁, n₀] c := by
    ext k; fin_cases c <;>
      simp [gradTheta0_apply, appendCol_apply, gradSurfaceMat_apply, a₀, a₁, n₀]
  change (fun k ↦ (Matrix.of ![J⁻¹ • (a₁ ⨯₃ n₀), J⁻¹ • (n₀ ⨯₃ a₀), n₀]) i k) ⬝ᵥ
      (fun k ↦ gradTheta0 y₀ x k j) = if i = j then 1 else 0
  rw [show (fun k ↦ (Matrix.of ![J⁻¹ • (a₁ ⨯₃ n₀), J⁻¹ • (n₀ ⨯₃ a₀), n₀]) i k) =
      ![J⁻¹ • (a₁ ⨯₃ n₀), J⁻¹ • (n₀ ⨯₃ a₀), n₀] i from rfl, hcol j]
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [smul_dotProduct, dotProduct_comm, triple_product_permutation, triple_product_permutation,
      htr, smul_eq_mul, inv_mul_cancel₀ hJ]
  · rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  · rw [smul_dotProduct, dotProduct_comm, triple_product_permutation, htr, smul_eq_mul,
      inv_mul_cancel₀ hJ]
  · rw [smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  · exact hn 0
  · exact hn 1
  · exact dotProduct_unitNormalVec_self hnc
/-- At a regular point (`normalCross y₀ x ≠ 0`), `a^2 = n₀`. -/
theorem contraVec_two_eq_unitNormal (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    contraVec y₀ x 2 = unitNormalVec y₀ x := by
  ext i; rw [contraVec_apply, inv_gradTheta0_eq_cross_rows hnc]; rfl
end RefRegular
/-- Ciarlet identity `n₀ × a₀ = areaElement • a¹` (`a₃ × a₁ = √(det I_{y₀}) a²`). -/
theorem unitNormalVec_cross_paramTangent_zero (y₀ : ℝ² → ℝ³) (x : ℝ²) :
    unitNormalVec y₀ x ⨯₃ WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0) =
      ParametricSurface.areaElement y₀ x • contraVec y₀ x 1 := by
  by_cases hnc : ParametricSurface.normalCross y₀ x = 0
  · simp [unitNormalVec_def, ParametricSurface.areaElement_eq_norm_normalCross, hnc]
  · have hc : contraVec y₀ x 1 = (ParametricSurface.areaElement y₀ x)⁻¹ •
        (unitNormalVec y₀ x ⨯₃ WithLp.ofLp (ParametricSurface.paramTangent y₀ x 0)) := by
      ext i; rw [contraVec_apply, inv_gradTheta0_eq_cross_rows hnc]; rfl
    rw [hc, smul_smul, mul_inv_cancel₀ ((ParametricSurface.areaElement_ne_zero_iff y₀ x).mpr hnc),
      one_smul]
/-- Ciarlet identity `a₁ × n₀ = areaElement • a⁰` (`a₂ × a₃ = √(det I_{y₀}) a¹`). -/
theorem paramTangent_one_cross_unitNormalVec (y₀ : ℝ² → ℝ³) (x : ℝ²) :
    WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1) ⨯₃ unitNormalVec y₀ x =
      ParametricSurface.areaElement y₀ x • contraVec y₀ x 0 := by
  by_cases hnc : ParametricSurface.normalCross y₀ x = 0
  · simp [unitNormalVec_def, ParametricSurface.areaElement_eq_norm_normalCross, hnc]
  · have hc : contraVec y₀ x 0 = (ParametricSurface.areaElement y₀ x)⁻¹ •
        (WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1) ⨯₃ unitNormalVec y₀ x) := by
      ext i; rw [contraVec_apply, inv_gradTheta0_eq_cross_rows hnc]; rfl
    rw [hc, smul_smul, mul_inv_cancel₀ ((ParametricSurface.areaElement_ne_zero_iff y₀ x).mpr hnc),
      one_smul]
end ReferenceGeometry

/-! ### Shell Curvatures, Tensors `A`, `B`, `C`, and Lifted Fundamental Forms -/

section ShellTensors
variable (y₀ : ℝ² → ℝ³) (x : ℝ²)
/-- Weingarten map (shape operator matrix) `L_{y₀} = I_{y₀}⁻¹ II_{y₀}`. -/
def weingartenMap : Matrix (Fin 2) (Fin 2) ℝ :=
  (ParametricSurface.firstFundForm y₀ x)⁻¹ * ParametricSurface.secondFundFormMat y₀ x
theorem weingartenMap_def : weingartenMap y₀ x =
    (ParametricSurface.firstFundForm y₀ x)⁻¹ * ParametricSurface.secondFundFormMat y₀ x := by rfl
theorem weingartenMap_eq_neg_weingartenMatrix :
    weingartenMap y₀ x = -ParametricSurface.weingartenMatrix y₀ x := by
  rw [weingartenMap_def, ParametricSurface.weingartenMatrix_def, Matrix.neg_mul, neg_neg]
/-- Gaussian curvature `K = det L_{y₀}`. -/
def gaussCurv : ℝ := ParametricSurface.gaussCurvature y₀ x
theorem gaussCurv_def : gaussCurv y₀ x = ParametricSurface.gaussCurvature y₀ x := by rfl
theorem gaussCurv_eq_det_weingartenMap : gaussCurv y₀ x = (weingartenMap y₀ x).det := by
  rw [gaussCurv_def, ParametricSurface.gaussCurvature_def, weingartenMap_eq_neg_weingartenMatrix,
    Matrix.det_neg, Fintype.card_fin, neg_one_pow_two, one_mul]
/-- Mean curvature `H` satisfying `2 * H = tr L_{y₀}`. -/
def meanCurv : ℝ := ParametricSurface.meanCurvature y₀ x
theorem meanCurv_def : meanCurv y₀ x = ParametricSurface.meanCurvature y₀ x := by rfl
theorem two_mul_meanCurv_eq_trace_weingartenMap : 2 * meanCurv y₀ x = (weingartenMap y₀ x).trace :=
  by rw [meanCurv_def, ParametricSurface.meanCurvature_def, weingartenMap_eq_neg_weingartenMatrix,
    Matrix.trace_neg]; ring
/-- Larger principal curvature `κ₁ = H + √(max (H^2 - K) 0)`. -/
def principalCurv1 : ℝ := meanCurv y₀ x + √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0)
theorem principalCurv1_def :
    principalCurv1 y₀ x = meanCurv y₀ x + √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0) := by rfl
/-- Smaller principal curvature `κ₂ = H - √(max (H^2 - K) 0)`. -/
def principalCurv2 : ℝ := meanCurv y₀ x - √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0)
theorem principalCurv2_def :
    principalCurv2 y₀ x = meanCurv y₀ x - √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0) := by rfl
/-- Maximum absolute principal curvature `max |κ₁| |κ₂|`. -/
def principalCurvMaxAbs : ℝ := max |principalCurv1 y₀ x| |principalCurv2 y₀ x|
theorem principalCurvMaxAbs_def :
    principalCurvMaxAbs y₀ x = max |principalCurv1 y₀ x| |principalCurv2 y₀ x| := by rfl
theorem principalCurvMaxAbs_nonneg : 0 ≤ principalCurvMaxAbs y₀ x := by
  rw [principalCurvMaxAbs_def]; exact le_max_of_le_left (abs_nonneg _)
/-- Gradient matrix `∇n₀(x) ∈ ℝ^{3 × 2}` of `unitNormalVec y₀`. -/
def gradN0 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i α ↦ fderiv ℝ (unitNormalVec y₀) x (EuclideanSpace.single α 1) i
theorem gradN0_def : gradN0 y₀ x =
    Matrix.of fun i α ↦ fderiv ℝ (unitNormalVec y₀) x (EuclideanSpace.single α 1) i := by rfl
@[simp, grind =] theorem gradN0_apply (i : Fin 3) (α : Fin 2) :
    gradN0 y₀ x i α = fderiv ℝ (unitNormalVec y₀) x (EuclideanSpace.single α 1) i := by rfl
/-- `gradN0 y₀ x = gradSurfaceMat (ParametricSurface.unitNormal y₀) x`. -/
theorem gradN0_eq_gradSurfaceMat_unitNormal :
    gradN0 y₀ x = gradSurfaceMat (ParametricSurface.unitNormal y₀) x := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hfun : unitNormalVec y₀ = e.toContinuousLinearMap ∘ ParametricSurface.unitNormal y₀ := rfl
  ext i α; rw [gradN0_apply, gradSurfaceMat_apply, ParametricSurface.paramTangent_def, hfun]
  by_cases h : DifferentiableAt ℝ (ParametricSurface.unitNormal y₀) x
  · rw [(e.toContinuousLinearMap.hasFDerivAt.comp x h.hasFDerivAt).fderiv]; rfl
  · have h' : ¬ DifferentiableAt ℝ
        (e.toContinuousLinearMap ∘ ParametricSurface.unitNormal y₀) x := fun hd ↦ by
      have hb : ParametricSurface.unitNormal y₀ = e.symm.toContinuousLinearMap ∘
          (e.toContinuousLinearMap ∘ ParametricSurface.unitNormal y₀) := funext fun q ↦ by simp
      exact h (hb ▸ e.symm.toContinuousLinearMap.differentiableAt.comp x hd)
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h']; simp
/-- Canonical `2 × 2` skew-symmetric unit matrix `[[0, 1], [-1, 0]]`. -/
def alternator2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
theorem alternator2_def : alternator2 =
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl
@[simp, grind =] theorem alternator2_apply (i j : Fin 2) :
    alternator2 i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 := by rfl
theorem alternator2_isSkew : alternator2ᵀ = -alternator2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Lifted `3 × 3` alternator core `liftFlat alternator2`. -/
def alternator2Flat : Matrix (Fin 3) (Fin 3) ℝ := liftFlat alternator2
theorem alternator2Flat_def : alternator2Flat = liftFlat alternator2 := by rfl
@[simp, grind =] theorem alternator2Flat_apply (i j : Fin 3) :
    alternator2Flat i j = liftFlat alternator2 i j := by rfl
theorem alternator2Flat_isSkew : alternator2Flatᵀ = -alternator2Flat := by
  rw [alternator2Flat_def, transpose_liftFlat, alternator2_isSkew, liftFlat_neg]
/-- Shell projection tensor `A_{y₀} = (∇y₀ | 0) [∇Θ]⁻¹`. -/
def tensorA : Matrix (Fin 3) (Fin 3) ℝ := appendZero (gradSurfaceMat y₀ x) * (gradTheta0 y₀ x)⁻¹
theorem tensorA_def :
    tensorA y₀ x = appendZero (gradSurfaceMat y₀ x) * (gradTheta0 y₀ x)⁻¹ := by rfl
/-- Shell curvature tensor `B_{y₀} = -(∇n₀ | 0) [∇Θ]⁻¹`. -/
def tensorB : Matrix (Fin 3) (Fin 3) ℝ := -(appendZero (gradN0 y₀ x) * (gradTheta0 y₀ x)⁻¹)
theorem tensorB_def :
    tensorB y₀ x = -(appendZero (gradN0 y₀ x) * (gradTheta0 y₀ x)⁻¹) := by rfl
/-- Planar alternator `C = √(det I_{y₀}) [[0, 1], [-1, 0]]` (`\eqref{defC2}`, `\eqref{equ3}`). -/
def tensorC2Mat : Matrix (Fin 2) (Fin 2) ℝ := ParametricSurface.areaElement y₀ x • alternator2
theorem tensorC2Mat_def :
    tensorC2Mat y₀ x = ParametricSurface.areaElement y₀ x • alternator2 := by rfl
@[simp, grind =] theorem tensorC2Mat_apply (i j : Fin 2) :
    tensorC2Mat y₀ x i j = ParametricSurface.areaElement y₀ x * alternator2 i j := by rfl
theorem tensorC2Mat_isSkew : (tensorC2Mat y₀ x)ᵀ = -tensorC2Mat y₀ x := by
  rw [tensorC2Mat_def, transpose_smul, alternator2_isSkew, smul_neg]
/-- Surface alternator tensor `C_{y₀} = det(∇Θ) [∇Θ]⁻ᵀ alternator2Flat [∇Θ]⁻¹`. -/
def tensorC : Matrix (Fin 3) (Fin 3) ℝ :=
  (gradTheta0 y₀ x).det • (((gradTheta0 y₀ x)⁻¹)ᵀ * alternator2Flat * (gradTheta0 y₀ x)⁻¹)
theorem tensorC_def : tensorC y₀ x = (gradTheta0 y₀ x).det •
    (((gradTheta0 y₀ x)⁻¹)ᵀ * alternator2Flat * (gradTheta0 y₀ x)⁻¹) := by rfl
/-- Lifted first fundamental form `Î_{y₀} = liftHat I_{y₀}`. -/
def liftedI : Matrix (Fin 3) (Fin 3) ℝ := liftHat (ParametricSurface.firstFundForm y₀ x)
theorem liftedI_def : liftedI y₀ x = liftHat (ParametricSurface.firstFundForm y₀ x) := by rfl
/-- Lifted second fundamental form `IÎ_{y₀} = II_{y₀}^♭ - 0̂₃`. -/
def liftedII : Matrix (Fin 3) (Fin 3) ℝ :=
  liftFlat (ParametricSurface.secondFundFormMat y₀ x) - liftHat 0
theorem liftedII_def :
    liftedII y₀ x = liftFlat (ParametricSurface.secondFundFormMat y₀ x) - liftHat 0 := by rfl
/-- `liftedI y₀ x = (∇Θ)ᵀ * ∇Θ = I_{y₀}^♭ + 0̂₃` at a regular point. -/
theorem liftedI_eq {y₀ : ℝ² → ℝ³} {x : ℝ²} (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    liftedI y₀ x = (gradTheta0 y₀ x)ᵀ * gradTheta0 y₀ x ∧
      liftedI y₀ x = liftFlat (ParametricSurface.firstFundForm y₀ x) + liftHat 0 :=
  ⟨(transpose_gradTheta0_mul_gradTheta0 hnc).symm, by rw [liftedI_def, liftHat_eq_liftFlat_add]⟩
end ShellTensors

/-! ### Normal Derivative Calculus, Remark `propAB` (i–iii), and Remark `\eqref{ec5}` -/

section ShellTensorIdentities
variable {y₀ : ℝ² → ℝ³} {x : ℝ²}

private lemma differentiableAt_paramTangent_pt (hy0 : ContDiffAt ℝ 2 y₀ x) (α : Fin 2) :
    DifferentiableAt ℝ (fun q ↦ ParametricSurface.paramTangent y₀ q α) x := by
  have h : (fun q ↦ ParametricSurface.paramTangent y₀ q α) =
      fun q ↦ fderiv ℝ y₀ q (EuclideanSpace.single α 1) :=
    funext fun q ↦ ParametricSurface.paramTangent_def y₀ q α
  rw [h]; exact (hy0.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single α 1)).differentiableAt

private lemma differentiableAt_normalCross_pt (hy0 : ContDiffAt ℝ 2 y₀ x) :
    DifferentiableAt ℝ (ParametricSurface.normalCross y₀) x := by
  let P := fun k : Fin 3 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) k
  have hc : ∀ α k, DifferentiableAt ℝ (fun q ↦ P k (ParametricSurface.paramTangent y₀ q α)) x :=
    fun α k ↦ (P k).differentiableAt.comp x (differentiableAt_paramTangent_pt hy0 α)
  have hpi : DifferentiableAt ℝ (fun q ↦ WithLp.ofLp (ParametricSurface.normalCross y₀ q)) x := by
    rw [differentiableAt_pi]; intro k
    let t := fun α i q ↦ P i (ParametricSurface.paramTangent y₀ q α)
    have hfun : (fun q ↦ WithLp.ofLp (ParametricSurface.normalCross y₀ q) k) = fun q ↦
        ![t 0 1 q * t 1 2 q - t 0 2 q * t 1 1 q, t 0 2 q * t 1 0 q - t 0 0 q * t 1 2 q,
          t 0 0 q * t 1 1 q - t 0 1 q * t 1 0 q] k := by
      funext q; rw [ParametricSurface.normalCross_def, WithLp.ofLp_toLp, cross_apply]; rfl
    rw [hfun]; fin_cases k <;> exact ((hc 0 _).mul (hc 1 _)).sub ((hc 0 _).mul (hc 1 _))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.differentiableAt.comp x hpi

/-- At a `C²` regular point, `ParametricSurface.unitNormal y₀` is Fréchet differentiable at `x`. -/
theorem differentiableAt_unitNormal (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    DifferentiableAt ℝ (ParametricSurface.unitNormal y₀) x := by
  have hnc_d := differentiableAt_normalCross_pt hy0
  have hne : inner ℝ (ParametricSurface.normalCross y₀ x) (ParametricSurface.normalCross y₀ x) ≠
      0 := by rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hnc)
  have hnorm_d : DifferentiableAt ℝ (fun q ↦ ‖ParametricSurface.normalCross y₀ q‖) x := by
    have hfun : (fun q ↦ ‖ParametricSurface.normalCross y₀ q‖) = fun q ↦
        √(inner ℝ (ParametricSurface.normalCross y₀ q) (ParametricSurface.normalCross y₀ q)) :=
      funext fun q ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hfun]; exact ((Real.hasDerivAt_sqrt hne).comp_hasFDerivAt x
      (hnc_d.inner ℝ hnc_d).hasFDerivAt).differentiableAt
  have hfun : ParametricSurface.unitNormal y₀ =
      fun q ↦ ‖ParametricSurface.normalCross y₀ q‖⁻¹ • ParametricSurface.normalCross y₀ q := rfl
  rw [hfun]; exact (hnorm_d.fun_inv (norm_ne_zero_iff.mpr hnc)).smul hnc_d

/-- At a `C²` regular point, `unitNormalVec y₀` is Fréchet differentiable at `x`. -/
theorem differentiableAt_unitNormalVec (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) : DifferentiableAt ℝ (unitNormalVec y₀) x :=
  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.differentiableAt.comp x
    (differentiableAt_unitNormal hy0 hnc)

private lemma fderiv_unitNormal_single (y₀ : ℝ² → ℝ³) (x : ℝ²) (β : Fin 2) :
    fderiv ℝ (ParametricSurface.unitNormal y₀) x (EuclideanSpace.single β 1) =
      WithLp.toLp 2 (fun i ↦ gradN0 y₀ x i β) := by
  rw [gradN0_eq_gradSurfaceMat_unitNormal]
  ext i; simp [gradSurfaceMat_apply, ParametricSurface.paramTangent_def]

/-- Weingarten relation `-(∇y₀)ᵀ ∇n₀ = II_{y₀}` at a `C²` regular point. -/
theorem transpose_gradSurfaceMat_mul_gradN0 (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    -((gradSurfaceMat y₀ x)ᵀ * gradN0 y₀ x) = ParametricSurface.secondFundFormMat y₀ x := by
  have hN := differentiableAt_unitNormal hy0 hnc; ext α β
  have ht := differentiableAt_paramTangent_pt hy0 α
  have hd := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun q ↦ ParametricSurface.inner_paramTangent_unitNormal y₀ q α)).unique
    (ht.hasFDerivAt.inner ℝ hN.hasFDerivAt)
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single β 1)) hd
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hval
  have hsecond : fderiv ℝ (fun q ↦ ParametricSurface.paramTangent y₀ q α) x
      (EuclideanSpace.single β 1) = ParametricSurface.paramSecondDeriv y₀ x α β := by
    rw [← ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramSecondDeriv_comm hy0 β α]
  have hdot : inner ℝ (ParametricSurface.paramTangent y₀ x α)
      (WithLp.toLp 2 (fun i ↦ gradN0 y₀ x i β)) = ((gradSurfaceMat y₀ x)ᵀ * gradN0 y₀ x) α β := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mul_apply, mul_comm]
  rw [hsecond, fderiv_unitNormal_single, hdot, ← ParametricSurface.secondFundFormMat_apply] at hval
  simp only [Matrix.neg_apply]; linarith

/-- Normal derivative orthogonality `(∇n₀)ᵀ n₀ = 0` at a `C²` regular point. -/
theorem transpose_gradN0_mulVec_unitNormalVec (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (gradN0 y₀ x)ᵀ *ᵥ unitNormalVec y₀ x = 0 := by
  have hN := differentiableAt_unitNormal hy0 hnc
  have hev_one : (fun q ↦ inner ℝ (ParametricSurface.unitNormal y₀ q)
      (ParametricSurface.unitNormal y₀ q)) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
    ((differentiableAt_normalCross_pt hy0).continuousAt.eventually_ne hnc).mono fun q hq ↦
      ParametricSurface.inner_self_unitNormal_of_ne_zero hq
  have hf := ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hev_one).unique
    (hN.hasFDerivAt.inner ℝ hN.hasFDerivAt)
  ext α; have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1)) hf
  simp only [zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hval
  have hdot : inner ℝ (ParametricSurface.unitNormal y₀ x)
      (WithLp.toLp 2 (fun i ↦ gradN0 y₀ x i α)) = ((gradN0 y₀ x)ᵀ *ᵥ unitNormalVec y₀ x) α := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, mul_comm]
  have hdot' : inner ℝ (WithLp.toLp 2 (fun i ↦ gradN0 y₀ x i α))
      (ParametricSurface.unitNormal y₀ x) = ((gradN0 y₀ x)ᵀ *ᵥ unitNormalVec y₀ x) α := by
    rw [real_inner_comm, hdot]
  rw [fderiv_unitNormal_single, hdot, hdot'] at hval; simp only [Pi.zero_apply]; linarith

/-- Lifted second fundamental form identity `IÎ_{y₀} = -(∇Θ)ᵀ (∇n₀ | n₀)`. -/
theorem liftedII_eq (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    liftedII y₀ x = -((gradTheta0 y₀ x)ᵀ * appendCol (gradN0 y₀ x) (unitNormalVec y₀ x)) := by
  rw [gradTheta0_def, transpose_appendCol_mul_appendCol_of_orth
    (transpose_gradSurfaceMat_mulVec_unitNormalVec y₀ x)
    (transpose_gradN0_mulVec_unitNormalVec hy0 hnc),
    dotProduct_unitNormalVec_self hnc, one_smul, neg_add, ← liftFlat_neg,
    transpose_gradSurfaceMat_mul_gradN0 hy0 hnc, liftedII_def, sub_eq_add_neg]

/-- `A_{y₀} = [∇Θ]⁻ᵀ I_{y₀}^♭ [∇Θ]⁻¹` at a regular point (Remark `propAB` i). -/
theorem tensorA_eq_inv_mul_liftFlat (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x = ((gradTheta0 y₀ x)⁻¹)ᵀ *
      liftFlat (ParametricSurface.firstFundForm y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  have hG := isUnit_det_gradTheta0 hnc
  have hprod : (gradTheta0 y₀ x)ᵀ * appendZero (gradSurfaceMat y₀ x) =
      liftFlat (ParametricSurface.firstFundForm y₀ x) := by
    rw [gradTheta0_def, appendZero_def, transpose_appendCol_mul_appendCol_of_orth
      (by simp) (transpose_gradSurfaceMat_mulVec_unitNormalVec y₀ x),
      dotProduct_zero, zero_smul, add_zero, transpose_gradSurfaceMat_mul_gradSurfaceMat]
  calc tensorA y₀ x = (((gradTheta0 y₀ x)⁻¹)ᵀ * (gradTheta0 y₀ x)ᵀ) *
        appendZero (gradSurfaceMat y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
          rw [Matrix.transpose_nonsing_inv,
            Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG),
            Matrix.one_mul, tensorA_def]
    _ = _ := by rw [Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ, hprod]

/-- `A_{y₀} = id₃ - (0 | 0 | n₀)[∇Θ]⁻¹` at a regular point (Remark `propAB` i). -/
theorem tensorA_eq_one_sub_appendCol (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x = 1 - appendCol 0 (unitNormalVec y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  have hsum : appendZero (gradSurfaceMat y₀ x) + appendCol 0 (unitNormalVec y₀ x) =
      gradTheta0 y₀ x := by
    ext i j; fin_cases j <;> simp [gradTheta0_apply, appendZero_apply, appendCol_apply]
  have hmul : (appendZero (gradSurfaceMat y₀ x) + appendCol 0 (unitNormalVec y₀ x)) *
      (gradTheta0 y₀ x)⁻¹ = 1 := by rw [hsum, Matrix.mul_nonsing_inv _ (isUnit_det_gradTheta0 hnc)]
  rw [Matrix.add_mul, ← tensorA_def] at hmul; exact eq_sub_of_add_eq hmul

/-- `A_{y₀} = id₃ - n₀ ⊗ n₀` at a regular point (Remark `propAB` i). -/
theorem tensorA_eq_one_sub_outer (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x = 1 - Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) := by
  rw [tensorA_eq_one_sub_appendCol hnc]; congr 1; ext i j
  have h2 : (gradTheta0 y₀ x)⁻¹ 2 j = unitNormalVec y₀ x j :=
    congrFun (contraVec_two_eq_unitNormal hnc) j
  simp [Matrix.mul_apply, appendCol_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three, h2]

/-- `A_{y₀}` is symmetric at a regular point. -/
theorem tensorA_isSymm (hnc : ParametricSurface.normalCross y₀ x ≠ 0) : (tensorA y₀ x).IsSymm := by
  rw [tensorA_eq_one_sub_outer hnc, Matrix.IsSymm, transpose_sub, transpose_one,
    transpose_vecMulVec]

/-- `A_{y₀} *ᵥ n₀ = 0` at a regular point. -/
theorem tensorA_mulVec_unitNormal (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x *ᵥ unitNormalVec y₀ x = 0 := by
  rw [tensorA_eq_one_sub_outer hnc, Matrix.sub_mulVec, Matrix.one_mulVec]
  ext i; simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  have hsum : (Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x) *ᵥ
      unitNormalVec y₀ x) i =
      unitNormalVec y₀ x i * (unitNormalVec y₀ x ⬝ᵥ unitNormalVec y₀ x) := by
    simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsum, dotProduct_unitNormalVec_self hnc, mul_one]

/-- `[∇Θ]⁻¹ A_{y₀} = liftFlat 1 * [∇Θ]⁻¹` at a regular point. -/
theorem inv_gradTheta0_mul_tensorA (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (gradTheta0 y₀ x)⁻¹ * tensorA y₀ x = liftFlat 1 * (gradTheta0 y₀ x)⁻¹ := by
  rw [tensorA_eq_inv_mul_liftFlat hnc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    inv_gradTheta0_mul_inv_transpose hnc, liftHat_mul_liftFlat,
    ParametricSurface.invFirstFundForm_mul_firstFundForm hnc]

/-- `tr A_{y₀} = 2` at a regular point (Remark `propAB` i). -/
@[simp, grind =] theorem trace_tensorA_eq_two (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (tensorA y₀ x).trace = 2 := by
  rw [tensorA_eq_one_sub_outer hnc, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_vecMulVec, dotProduct_unitNormalVec_self hnc]; norm_num

/-- `det A_{y₀} = 0` (Remark `propAB` i). -/
@[simp, grind =] theorem det_tensorA_eq_zero (y₀ : ℝ² → ℝ³) (x : ℝ²) : (tensorA y₀ x).det = 0 := by
  rw [tensorA_def, Matrix.det_mul, appendZero_def, det_appendCol, dotProduct_comm, dotProduct_zero,
    zero_mul]

/-- `A_{y₀}^2 = A_{y₀}` at a regular point (Remark `propAB` iii). -/
theorem tensorA_sq (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x * tensorA y₀ x = tensorA y₀ x := by
  conv_lhs => arg 1; rw [tensorA_def]
  rw [Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc, ← Matrix.mul_assoc,
    appendZero_mul_liftFlat, Matrix.mul_one, ← tensorA_def]

/-- `B_{y₀} = [∇Θ]⁻ᵀ II_{y₀}^♭ [∇Θ]⁻¹` at a `C²` regular point (Remark `propAB` i). -/
theorem tensorB_eq_inv_mul_liftFlat (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x = ((gradTheta0 y₀ x)⁻¹)ᵀ *
      liftFlat (ParametricSurface.secondFundFormMat y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  have hG := isUnit_det_gradTheta0 hnc
  have hprod : -((gradTheta0 y₀ x)ᵀ * appendZero (gradN0 y₀ x)) =
      liftFlat (ParametricSurface.secondFundFormMat y₀ x) := by
    rw [gradTheta0_def, appendZero_def, transpose_appendCol_mul_appendCol_of_orth
      (by simp) (transpose_gradN0_mulVec_unitNormalVec hy0 hnc),
      dotProduct_zero, zero_smul, add_zero, ← liftFlat_neg,
      transpose_gradSurfaceMat_mul_gradN0 hy0 hnc]
  calc tensorB y₀ x
      = -(((gradTheta0 y₀ x)⁻¹)ᵀ * (gradTheta0 y₀ x)ᵀ * appendZero (gradN0 y₀ x) *
          (gradTheta0 y₀ x)⁻¹) := by
        rw [Matrix.transpose_nonsing_inv,
          Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mul, tensorB_def]
    _ = ((gradTheta0 y₀ x)⁻¹)ᵀ * (-((gradTheta0 y₀ x)ᵀ * appendZero (gradN0 y₀ x))) *
          (gradTheta0 y₀ x)⁻¹ := by simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
    _ = _ := by rw [hprod]

/-- `B_{y₀}` is symmetric at a `C²` regular point. -/
theorem tensorB_isSymm (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (tensorB y₀ x).IsSymm := by
  rw [tensorB_eq_inv_mul_liftFlat hy0 hnc, Matrix.IsSymm, transpose_mul, transpose_mul,
    transpose_transpose, transpose_liftFlat, (ParametricSurface.secondFundFormMat_isSymm hy0).eq,
    Matrix.mul_assoc]

/-- `B_{y₀} *ᵥ n₀ = 0` at a regular point. -/
theorem tensorB_mulVec_unitNormal (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x *ᵥ unitNormalVec y₀ x = 0 := by
  have hinv : (gradTheta0 y₀ x)⁻¹ *ᵥ unitNormalVec y₀ x = Pi.single 2 1 := by
    rw [← gradTheta0_mulVec_single_two y₀ x, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc), Matrix.one_mulVec]
  rw [tensorB_def, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hinv, appendZero_mulVec]
  ext i; simp [Matrix.mulVec, dotProduct]

/-- `[∇Θ]⁻¹ B_{y₀} = liftFlat L_{y₀} * [∇Θ]⁻¹` at a `C²` regular point. -/
theorem inv_gradTheta0_mul_tensorB (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (gradTheta0 y₀ x)⁻¹ * tensorB y₀ x = liftFlat (weingartenMap y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  rw [tensorB_eq_inv_mul_liftFlat hy0 hnc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    inv_gradTheta0_mul_inv_transpose hnc, liftHat_mul_liftFlat,
    ParametricSurface.invFirstFundForm_def, weingartenMap_def]

/-- Conjugation formula `B_{y₀} = ∇Θ * liftFlat L_{y₀} * [∇Θ]⁻¹` at a `C²` regular point. -/
theorem tensorB_eq_gradTheta0_mul_liftFlat_mul_inv (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x = gradTheta0 y₀ x * liftFlat (weingartenMap y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  rw [Matrix.mul_assoc, ← inv_gradTheta0_mul_tensorB hy0 hnc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_det_gradTheta0 hnc), Matrix.one_mul]

/-- `tr B_{y₀} = 2 H` at a `C²` regular point (Remark `propAB` i). -/
@[simp, grind =] theorem trace_tensorB_eq_two_mul_meanCurv (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) : (tensorB y₀ x).trace = 2 * meanCurv y₀ x := by
  rw [tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hy0 hnc, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc), Matrix.one_mul, trace_liftFlat,
    two_mul_meanCurv_eq_trace_weingartenMap]

/-- `det B_{y₀} = 0` (Remark `propAB` i). -/
@[simp, grind =] theorem det_tensorB_eq_zero (y₀ : ℝ² → ℝ³) (x : ℝ²) : (tensorB y₀ x).det = 0 := by
  rw [tensorB_def, Matrix.det_neg, Fintype.card_fin, Matrix.det_mul, appendZero_def, det_appendCol,
    dotProduct_comm, dotProduct_zero, zero_mul, mul_zero]

private lemma cayley_hamilton_fin_two (L : Matrix (Fin 2) (Fin 2) ℝ) :
    L * L - L.trace • L + L.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

/-- Cayley–Hamilton identity `B_{y₀}^2 - 2 H B_{y₀} + K A_{y₀} = 0` (Remark `propAB` ii). -/
theorem tensorB_sq_sub_two_meanCurv_add_gaussCurv_eq_zero (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x * tensorB y₀ x - (2 * meanCurv y₀ x) • tensorB y₀ x +
      gaussCurv y₀ x • tensorA y₀ x = 0 := by
  have hCH := congrArg liftFlat (cayley_hamilton_fin_two (weingartenMap y₀ x))
  rw [liftFlat_add, liftFlat_sub, liftFlat_smul, liftFlat_smul, ← liftFlat_mul_liftFlat,
    ← two_mul_meanCurv_eq_trace_weingartenMap, ← gaussCurv_eq_det_weingartenMap,
    liftFlat_zero] at hCH
  have hA : tensorA y₀ x = gradTheta0 y₀ x * liftFlat 1 * (gradTheta0 y₀ x)⁻¹ := by
    rw [tensorA_def, gradTheta0_def, appendCol_mul_liftFlat, Matrix.mul_one]
  have hB := tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hy0 hnc
  have hBsq : tensorB y₀ x * tensorB y₀ x = gradTheta0 y₀ x *
      (liftFlat (weingartenMap y₀ x) * liftFlat (weingartenMap y₀ x)) * (gradTheta0 y₀ x)⁻¹ := by
    rw [hB]; simp only [Matrix.mul_assoc]; congr 2; rw [← Matrix.mul_assoc (gradTheta0 y₀ x)⁻¹,
      Matrix.nonsing_inv_mul _ (isUnit_det_gradTheta0 hnc), Matrix.one_mul]
  have hconj := congrArg (fun M ↦ gradTheta0 y₀ x * M * (gradTheta0 y₀ x)⁻¹) hCH
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at hconj
  rw [hBsq, hB, hA]; simp only [Matrix.mul_assoc]; exact hconj

/-- `A_{y₀} B_{y₀} = B_{y₀}` at a `C²` regular point (Remark `propAB` iii). -/
theorem tensorA_mul_tensorB (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorA y₀ x * tensorB y₀ x = tensorB y₀ x := by
  have hA : tensorA y₀ x = gradTheta0 y₀ x * liftFlat 1 * (gradTheta0 y₀ x)⁻¹ := by
    rw [tensorA_def, gradTheta0_def, appendCol_mul_liftFlat, Matrix.mul_one]
  rw [hA, Matrix.mul_assoc, Matrix.mul_assoc, inv_gradTheta0_mul_tensorB hy0 hnc,
    ← Matrix.mul_assoc (liftFlat 1), liftFlat_mul_liftFlat, Matrix.one_mul,
    ← Matrix.mul_assoc, ← tensorB_eq_gradTheta0_mul_liftFlat_mul_inv hy0 hnc]

/-- `B_{y₀} A_{y₀} = B_{y₀}` at a regular point (Remark `propAB` iii). -/
theorem tensorB_mul_tensorA (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorB y₀ x * tensorA y₀ x = tensorB y₀ x := by
  rw [tensorB_def, Matrix.neg_mul, Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc,
    ← Matrix.mul_assoc, appendZero_mul_liftFlat, Matrix.mul_one]

/-- `C_{y₀} = [∇Θ]⁻ᵀ C^♭ [∇Θ]⁻¹` (`\eqref{defC2}`). -/
theorem tensorC_eq_inv_mul_liftFlat (y₀ : ℝ² → ℝ³) (x : ℝ²) :
    tensorC y₀ x =
      ((gradTheta0 y₀ x)⁻¹)ᵀ * liftFlat (tensorC2Mat y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
  rw [tensorC_def, det_gradTheta0_eq_areaElement, alternator2Flat_def, tensorC2Mat_def,
    liftFlat_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Identity `\eqref{ec7}`: `[∇Θ]⁻ᵀ C^♭ = -n₀ × ∇Θ`. -/
theorem transpose_inv_gradTheta0_mul_liftFlat_eq_neg_vecCrossMat :
    ((gradTheta0 y₀ x)⁻¹)ᵀ * liftFlat (tensorC2Mat y₀ x) =
      -vecCrossMat (unitNormalVec y₀ x) (gradTheta0 y₀ x) := by
  ext i j; fin_cases j
  · have hcol := congrFun (unitNormalVec_cross_paramTangent_zero y₀ x) i
    simp only [Pi.smul_apply, smul_eq_mul, contraVec_apply] at hcol
    simp only [Matrix.mul_apply, Matrix.transpose_apply, liftFlat_apply, tensorC2Mat_apply,
      alternator2_apply, Fin.sum_univ_three, Matrix.neg_apply, vecCrossMat_apply,
      gradTheta0_apply, appendCol_apply, gradSurfaceMat_apply]
    simpa [mul_comm] using hcol.symm
  · have hcol := congrFun (paramTangent_one_cross_unitNormalVec y₀ x) i
    have hcol' : -((ParametricSurface.areaElement y₀ x • contraVec y₀ x 0) i) =
        (unitNormalVec y₀ x ⨯₃ WithLp.ofLp (ParametricSurface.paramTangent y₀ x 1)) i := by
      rw [← hcol, ← Pi.neg_apply, cross_anticomm]
    simp only [Pi.smul_apply, smul_eq_mul, contraVec_apply] at hcol'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, liftFlat_apply, tensorC2Mat_apply,
      alternator2_apply, Fin.sum_univ_three, Matrix.neg_apply, vecCrossMat_apply,
      gradTheta0_apply, appendCol_apply, gradSurfaceMat_apply]
    have hcol'' := congrArg Neg.neg hcol'; rw [neg_neg] at hcol''; simpa [mul_comm] using hcol''
  · simp [Matrix.mul_apply, liftFlat_apply, vecCrossMat_apply, gradTheta0_apply, unitNormalVec_def]

/-- Remark `\eqref{ec5}`: `C_{y₀} = -n₀ × id₃`. -/
theorem tensorC_eq_neg_vecCrossMat_unitNormal (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorC y₀ x = -vecCrossMat (unitNormalVec y₀ x) 1 := by
  rw [tensorC_eq_inv_mul_liftFlat, transpose_inv_gradTheta0_mul_liftFlat_eq_neg_vecCrossMat,
    Matrix.neg_mul, vecCrossMat_mul, Matrix.mul_nonsing_inv _ (isUnit_det_gradTheta0 hnc)]

/-- `C_{y₀} = -anti n₀` at a regular point. -/
theorem tensorC_eq_neg_anti_unitNormal (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorC y₀ x = -anti (unitNormalVec y₀ x) := by
  rw [tensorC_eq_neg_vecCrossMat_unitNormal hnc, vecCrossMat_one]

/-- Remark `\eqref{ec5}`: `C_{y₀} = -n₀ × A_{y₀}`. -/
theorem tensorC_eq_neg_vecCrossMat_tensorA (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorC y₀ x = -vecCrossMat (unitNormalVec y₀ x) (tensorA y₀ x) := by
  rw [tensorC_eq_neg_vecCrossMat_unitNormal hnc, tensorA_eq_one_sub_outer hnc,
    vecCrossMat_sub_right]
  have hzero : vecCrossMat (unitNormalVec y₀ x)
      (Matrix.vecMulVec (unitNormalVec y₀ x) (unitNormalVec y₀ x)) = 0 := by
    ext i j
    have hmul := congrFun (anti_mulVec_self (unitNormalVec y₀ x)) i
    have hsum : ∑ k : Fin 3, anti (unitNormalVec y₀ x) i k *
        (unitNormalVec y₀ x k * unitNormalVec y₀ x j) =
        (∑ k : Fin 3, anti (unitNormalVec y₀ x) i k * unitNormalVec y₀ x k) *
          unitNormalVec y₀ x j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [vecCrossMat_def, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    rw [hsum]; simpa [Matrix.mulVec, dotProduct] using congrArg (· * unitNormalVec y₀ x j) hmul
  rw [hzero, sub_zero]

/-- `C_{y₀} ∈ so(3)` (skew-symmetric, Remark `propAB` iii). -/
theorem tensorC_isSkew (y₀ : ℝ² → ℝ³) (x : ℝ²) : (tensorC y₀ x)ᵀ = -tensorC y₀ x := by
  simp only [tensorC_def, transpose_smul, transpose_mul, transpose_transpose,
    alternator2Flat_isSkew, Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]

/-- `C_{y₀}^2 = -A_{y₀}` at a regular point (Remark `propAB` iii). -/
theorem tensorC_sq (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorC y₀ x * tensorC y₀ x = -tensorA y₀ x := by
  rw [tensorC_eq_neg_anti_unitNormal hnc, neg_mul_neg, anti_mul_anti,
    dotProduct_unitNormalVec_self hnc, one_smul, tensorA_eq_one_sub_outer hnc, neg_sub]

/-- `‖C_{y₀}‖² = 2` at a regular point (Remark `propAB` iii). -/
theorem frobenius_norm_sq_tensorC_eq_two (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    ‖tensorC y₀ x‖ ^ 2 = 2 := by
  rw [tensorC_eq_neg_anti_unitNormal hnc, norm_neg, frobenius_norm_sq_anti]
  have h := dotProduct_unitNormalVec_self hnc
  simp only [dotProduct, Fin.sum_univ_three] at h; simp only [Fin.sum_univ_three, sq]; linarith
end ShellTensorIdentities

/-! ### Principal Curvature Spectral Bounds and Operator Inequalities -/

section SpectralBounds
private lemma symmetric_zero_kernel_spectral_bound {M : Matrix (Fin 3) (Fin 3) ℝ}
    {n₀ : Fin 3 → ℝ} {h K : ℝ} (hMsym : M.IsSymm) (hn0 : n₀ ⬝ᵥ n₀ = 1) (hMn : M *ᵥ n₀ = 0)
    (hMtr : M.trace = 2 * h) (hMtrSq : (M * M).trace = 4 * h ^ 2 - 2 * K) :
    0 ≤ h ^ 2 - K ∧ ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      ‖X * M‖ ≤ max |h + √(max (h ^ 2 - K) 0)| |h - √(max (h ^ 2 - K) 0)| * ‖X‖ := by
  have hM : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMsym
  let lam := hM.eigenvalues; let u := hM.eigenvectorBasis
  have hker (k : Fin 3) : lam k * inner ℝ (u k) (WithLp.toLp 2 n₀) = 0 := by
    have hzero : inner ℝ (u k) (WithLp.toLp 2 (M *ᵥ n₀)) = 0 := by rw [hMn]; simp
    have hdot : inner ℝ (u k) (WithLp.toLp 2 (M *ᵥ n₀)) =
        lam k * inner ℝ (u k) (WithLp.toLp 2 n₀) := by
      have heig : M *ᵥ ⇑(u k) = lam k • ⇑(u k) := hM.mulVec_eigenvectorBasis k
      calc inner ℝ (u k) (WithLp.toLp 2 (M *ᵥ n₀))
          = ⇑(u k) ⬝ᵥ (M *ᵥ n₀) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        _ = (M *ᵥ ⇑(u k)) ⬝ᵥ n₀ := by rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hMsym.eq]
        _ = lam k * inner ℝ (u k) (WithLp.toLp 2 n₀) := by
            rw [heig, smul_dotProduct, smul_eq_mul]
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    linarith
  have hsum_n : ∑ k : Fin 3, inner ℝ (u k) (WithLp.toLp 2 n₀) ^ 2 = 1 := by
    have hp := u.sum_sq_inner_right (WithLp.toLp 2 n₀)
    have hn_norm : ‖WithLp.toLp 2 n₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simpa using hn0
    rw [hn_norm] at hp; simpa [real_inner_comm] using hp
  have hex : ∃ i₀ : Fin 3, lam i₀ = 0 := by
    by_contra hnone; push Not at hnone
    have hcz (k) : inner ℝ (u k) (WithLp.toLp 2 n₀) = 0 :=
      (mul_eq_zero.mp (hker k)).resolve_left (hnone k)
    simp [hcz] at hsum_n
  have htr : ∑ k : Fin 3, lam k = 2 * h := by
    simpa [lam] using (hM.trace_eq_sum_eigenvalues).symm.trans hMtr
  have htrSq : ∑ k : Fin 3, lam k ^ 2 = 4 * h ^ 2 - 2 * K := by
    let U := (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
    have hU : U * Uᵀ = 1 := by
      simpa [U, star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
    have hd := hM.conjStarAlgAut_star_eigenvectorUnitary
    simp only [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_real_eq_id] at hd
    rw [show (star hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) = Uᵀ from rfl] at hd
    have hconj : Uᵀ * (M * M) * U = diagonal (fun k ↦ lam k ^ 2) := by
      calc Uᵀ * (M * M) * U = (Uᵀ * M * U) * (Uᵀ * M * U) := by
            simp only [Matrix.mul_assoc]; congr 2; rw [← Matrix.mul_assoc U, hU, Matrix.one_mul]
        _ = diagonal lam * diagonal lam := by
            rw [hd]; exact congrArg (fun d ↦ d * d) (by rfl : diagonal (id ∘ lam) = diagonal lam)
        _ = diagonal (fun k ↦ lam k ^ 2) := by rw [diagonal_mul_diagonal]; congr 1; ext k; ring
    have htr' : (M * M).trace = (diagonal (fun k ↦ lam k ^ 2)).trace := by
      rw [← hconj, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
    rw [Matrix.trace_diagonal] at htr'; linarith
  let C := max |h + √(max (h ^ 2 - K) 0)| |h - √(max (h ^ 2 - K) 0)|
  have hC0 : 0 ≤ C := le_max_of_le_left (abs_nonneg _)
  have hpair (a b : ℝ) (hab : a + b = 2 * h) (hsq : a ^ 2 + b ^ 2 = 4 * h ^ 2 - 2 * K) :
      0 ≤ h ^ 2 - K ∧ |a| ≤ C ∧ |b| ≤ C := by
    have hdiff : (a - b) ^ 2 = 4 * (h ^ 2 - K) := by
      calc (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) - (a + b) ^ 2 := by ring
        _ = 4 * (h ^ 2 - K) := by rw [hsq, hab]; ring
    have hnn : 0 ≤ h ^ 2 - K := by linarith [sq_nonneg (a - b)]
    have hmax : max (h ^ 2 - K) 0 = h ^ 2 - K := max_eq_left hnn
    have ha_sq : (a - h) ^ 2 = (√(h ^ 2 - K)) ^ 2 := by
      rw [Real.sq_sqrt hnn]
      calc (a - h) ^ 2 = ((2 * a - (a + b)) / 2) ^ 2 := by rw [hab]; ring
        _ = h ^ 2 - K := by
          rw [show ((2 * a - (a + b)) / 2) ^ 2 = (a - b) ^ 2 / 4 by ring, hdiff]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha_sq with ha | ha
    · exact ⟨hnn,
        by rw [show a = h + √(max (h ^ 2 - K) 0) by rw [hmax]; linarith]; exact le_max_left _ _,
        by rw [show b = h - √(max (h ^ 2 - K) 0) by rw [hmax]; linarith]; exact le_max_right _ _⟩
    · exact ⟨hnn,
        by rw [show a = h - √(max (h ^ 2 - K) 0) by rw [hmax]; linarith]; exact le_max_right _ _,
        by rw [show b = h + √(max (h ^ 2 - K) 0) by rw [hmax]; linarith]; exact le_max_left _ _⟩
  obtain ⟨i₀, hi₀⟩ := hex; simp only [Fin.sum_univ_three] at htr htrSq
  have hmain : 0 ≤ h ^ 2 - K ∧ ∀ k : Fin 3, |lam k| ≤ C := by
    fin_cases i₀ <;> dsimp at hi₀
    · obtain ⟨hnn, h1, h2⟩ := hpair (lam 1) (lam 2) (by linarith) (by nlinarith [sq_nonneg (lam 0)])
      exact ⟨hnn, fun k ↦ by fin_cases k <;> [simpa [hi₀] using hC0; exact h1; exact h2]⟩
    · obtain ⟨hnn, h0, h2⟩ := hpair (lam 0) (lam 2) (by linarith) (by nlinarith [sq_nonneg (lam 1)])
      exact ⟨hnn, fun k ↦ by fin_cases k <;> [exact h0; simpa [hi₀] using hC0; exact h2]⟩
    · obtain ⟨hnn, h0, h1⟩ := hpair (lam 0) (lam 1) (by linarith) (by nlinarith [sq_nonneg (lam 2)])
      exact ⟨hnn, fun k ↦ by fin_cases k <;> [exact h0; exact h1; simpa [hi₀] using hC0]⟩
  refine ⟨hmain.1, fun X ↦ ?_⟩
  have hspec := hM.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
  have hnorm_diag (Y : Matrix (Fin 3) (Fin 3) ℝ) : ‖Y * diagonal lam‖ ≤ C * ‖Y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg Y))).mp ?_
    rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; simp only [Matrix.mul_diagonal]
    have hlamj : lam j ^ 2 ≤ C ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmain.2 j) 2
    nlinarith [sq_nonneg (Y i j)]
  calc ‖X * M‖
      = ‖(X * (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) * diagonal lam) *
          ((star hM.eigenvectorUnitary : unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)‖ := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc, Unitary.coe_star]; rfl
    _ = ‖(X * (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)) * diagonal lam‖ :=
        Matrix.frobenius_norm_mul_unitary _ _
    _ ≤ C * ‖X * (hM.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)‖ := hnorm_diag _
    _ = C * ‖X‖ := by rw [Matrix.frobenius_norm_mul_unitary]
private lemma trace_tensorB_sq {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    (tensorB y₀ x * tensorB y₀ x).trace = 4 * meanCurv y₀ x ^ 2 - 2 * gaussCurv y₀ x := by
  have hsq : tensorB y₀ x * tensorB y₀ x =
      (2 * meanCurv y₀ x) • tensorB y₀ x - gaussCurv y₀ x • tensorA y₀ x := by
    rw [← sub_eq_zero, ← tensorB_sq_sub_two_meanCurv_add_gaussCurv_eq_zero hy0 hnc]; abel
  rw [hsq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    trace_tensorB_eq_two_mul_meanCurv hy0 hnc, trace_tensorA_eq_two hnc]; ring
/-- Discriminant nonnegativity `H^2 - K ≥ 0` at a `C²` regular point. -/
theorem meanCurv_sq_sub_gaussCurv_nonneg {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    0 ≤ meanCurv y₀ x ^ 2 - gaussCurv y₀ x :=
  (symmetric_zero_kernel_spectral_bound (tensorB_isSymm hy0 hnc) (dotProduct_unitNormalVec_self hnc)
    (tensorB_mulVec_unitNormal hnc) (trace_tensorB_eq_two_mul_meanCurv hy0 hnc)
    (trace_tensorB_sq hy0 hnc)).1
/-- Sum of principal curvatures: `κ₁ + κ₂ = 2 H`. -/
theorem principalCurv1_add_principalCurv2 (y₀ : ℝ² → ℝ³) (x : ℝ²) :
    principalCurv1 y₀ x + principalCurv2 y₀ x = 2 * meanCurv y₀ x := by
  rw [principalCurv1_def, principalCurv2_def]; ring
/-- Product of principal curvatures: `κ₁ κ₂ = K` at a `C²` regular point. -/
theorem principalCurv1_mul_principalCurv2 {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    principalCurv1 y₀ x * principalCurv2 y₀ x = gaussCurv y₀ x := by
  have hnn := meanCurv_sq_sub_gaussCurv_nonneg hy0 hnc
  rw [principalCurv1_def, principalCurv2_def, max_eq_left hnn]; nlinarith [Real.sq_sqrt hnn]
/-- Frobenius bound `‖X B_{y₀}‖ ≤ max(|κ₁|, |κ₂|) ‖X‖` at a `C²` regular point. -/
theorem frobenius_norm_mul_tensorB_le {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) : ‖X * tensorB y₀ x‖ ≤ principalCurvMaxAbs y₀ x * ‖X‖ :=
  (symmetric_zero_kernel_spectral_bound (tensorB_isSymm hy0 hnc) (dotProduct_unitNormalVec_self hnc)
    (tensorB_mulVec_unitNormal hnc) (trace_tensorB_eq_two_mul_meanCurv hy0 hnc)
    (trace_tensorB_sq hy0 hnc)).2 X
/-- Frobenius bound `‖X (B_{y₀} - 2 H A_{y₀})‖ ≤ max(|κ₁|, |κ₂|) ‖X‖` at a `C²` regular point. -/
theorem frobenius_norm_mul_tensorB_sub_le {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖X * (tensorB y₀ x - (2 * meanCurv y₀ x) • tensorA y₀ x)‖ ≤
      principalCurvMaxAbs y₀ x * ‖X‖ := by
  let M := tensorB y₀ x - (2 * meanCurv y₀ x) • tensorA y₀ x
  have hMsym : M.IsSymm := (tensorB_isSymm hy0 hnc).sub ((tensorA_isSymm hnc).smul _)
  have hMn : M *ᵥ unitNormalVec y₀ x = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, tensorB_mulVec_unitNormal hnc,
      tensorA_mulVec_unitNormal hnc, smul_zero, sub_zero]
  have hMtr : M.trace = 2 * (-meanCurv y₀ x) := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      trace_tensorB_eq_two_mul_meanCurv hy0 hnc, trace_tensorA_eq_two hnc]; ring
  have hMsq : M * M = -(2 * meanCurv y₀ x) • M - gaussCurv y₀ x • tensorA y₀ x := by
    have hsq : tensorB y₀ x * tensorB y₀ x =
        (2 * meanCurv y₀ x) • tensorB y₀ x - gaussCurv y₀ x • tensorA y₀ x := by
      rw [← sub_eq_zero, ← tensorB_sq_sub_two_meanCurv_add_gaussCurv_eq_zero hy0 hnc]; abel
    have hcalc : M * M = tensorB y₀ x * tensorB y₀ x -
        (2 * meanCurv y₀ x) • (tensorB y₀ x * tensorA y₀ x) -
        (2 * meanCurv y₀ x) • (tensorA y₀ x * tensorB y₀ x) +
        ((2 * meanCurv y₀ x) * (2 * meanCurv y₀ x)) • (tensorA y₀ x * tensorA y₀ x) := by
      calc M * M
          = tensorB y₀ x * tensorB y₀ x - tensorB y₀ x * ((2 * meanCurv y₀ x) • tensorA y₀ x) -
              ((2 * meanCurv y₀ x) • tensorA y₀ x) * tensorB y₀ x +
              ((2 * meanCurv y₀ x) • tensorA y₀ x) * ((2 * meanCurv y₀ x) • tensorA y₀ x) := by
            simp only [M, Matrix.sub_mul, Matrix.mul_sub]; abel
        _ = _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [hcalc, hsq, tensorB_mul_tensorA hnc, tensorA_mul_tensorB hy0 hnc, tensorA_sq hnc]
    ext i j; simp only [M, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hMtrSq : (M * M).trace = 4 * (-meanCurv y₀ x) ^ 2 - 2 * gaussCurv y₀ x := by
    rw [hMsq, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hMtr, trace_tensorA_eq_two hnc]; ring
  have hC : max |(-meanCurv y₀ x) + √(max ((-meanCurv y₀ x) ^ 2 - gaussCurv y₀ x) 0)|
      |(-meanCurv y₀ x) - √(max ((-meanCurv y₀ x) ^ 2 - gaussCurv y₀ x) 0)| =
      principalCurvMaxAbs y₀ x := by
    have h1 : |(-meanCurv y₀ x) + √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0)| =
        |principalCurv2 y₀ x| := by rw [principalCurv2_def, ← abs_neg]; congr 1; ring
    have h2 : |(-meanCurv y₀ x) - √(max (meanCurv y₀ x ^ 2 - gaussCurv y₀ x) 0)| =
        |principalCurv1 y₀ x| := by rw [principalCurv1_def, ← abs_neg]; congr 1; ring
    rw [neg_sq, h1, h2, max_comm, principalCurvMaxAbs_def]
  simpa only [hC] using (symmetric_zero_kernel_spectral_bound hMsym
    (dotProduct_unitNormalVec_self hnc) hMn hMtr hMtrSq).2 X
/-- Frobenius bound `‖C_{y₀} X‖ ≤ ‖X‖` at a regular point (`C_{y₀} = -n₀ × id₃`, `‖n₀‖ = 1`). -/
theorem frobenius_norm_tensorC_mul_le {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖tensorC y₀ x * X‖ ≤ ‖X‖ := by
  rw [tensorC_eq_neg_anti_unitNormal hnc, Matrix.neg_mul, norm_neg]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcol : (fun i ↦ (anti (unitNormalVec y₀ x) * X) i j) =
      unitNormalVec y₀ x ⨯₃ fun i ↦ X i j := by ext i; rw [← vecCrossMat_def, vecCrossMat_apply]
  have hsq : ∑ i : Fin 3, (anti (unitNormalVec y₀ x) * X) i j *
      (anti (unitNormalVec y₀ x) * X) i j =
      (unitNormalVec y₀ x ⨯₃ fun i ↦ X i j) ⬝ᵥ (unitNormalVec y₀ x ⨯₃ fun i ↦ X i j) := by
    simp only [dotProduct, ← hcol]
  rw [hsq, cross_dot_cross, dotProduct_unitNormalVec_self hnc, one_mul,
    dotProduct_comm (fun i ↦ X i j) (unitNormalVec y₀ x), ← sq]
  have hdot : ∑ i : Fin 3, X i j * X i j = (fun i ↦ X i j) ⬝ᵥ (fun i ↦ X i j) := rfl
  rw [hdot]; linarith [sq_nonneg (unitNormalVec y₀ x ⬝ᵥ fun i ↦ X i j)]
end SpectralBounds

/-! ### Block Matrix Helper and Nonlinear Shell Strain / Bending Measures -/

section NonlinearMeasures

/-- Assembles a `3 × 2` matrix from a `2 × 2` top block `G` and a length-`2` bottom row `T`. -/
def blockMat (G : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if hi : i.val < 2 then G ⟨i.val, hi⟩ j else T j
theorem blockMat_def (G : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) : blockMat G T =
    Matrix.of fun i j ↦ if hi : i.val < 2 then G ⟨i.val, hi⟩ j else T j := by rfl
@[simp, grind =] theorem blockMat_apply (G : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ)
    (i : Fin 3) (j : Fin 2) :
    blockMat G T i j = if hi : i.val < 2 then G ⟨i.val, hi⟩ j else T j := by rfl
/-- Product `(M | v)ᵀ * N = blockMat (Mᵀ * N) (v ᵥ* N)`. -/
theorem transpose_appendCol_mul (M N : Matrix (Fin 3) (Fin 2) ℝ) (v : Fin 3 → ℝ) :
    (appendCol M v)ᵀ * N = blockMat (Mᵀ * N) (v ᵥ* N) := by
  ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
/-- Product `(blockMat G T | 0) * liftFlat L = (blockMat (G * L) (T ᵥ* L) | 0)`. -/
theorem appendZero_blockMat_mul_liftFlat (G L : Matrix (Fin 2) (Fin 2) ℝ) (T : Fin 2 → ℝ) :
    appendZero (blockMat G T) * liftFlat L = appendZero (blockMat (G * L) (T ᵥ* L)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]

section NonlinDefs
variable (y₀ m : ℝ² → ℝ³) (Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ) (x : ℝ²)
/-- Nonlinear elastic shell strain tensor `\mathcal{E}_{m,s}` (`\eqref{e55}`). -/
def nonlinStrain : Matrix (Fin 3) (Fin 3) ℝ :=
  (Qbar x)ᵀ * appendCol (gradSurfaceMat m x) (Qbar x *ᵥ unitNormalVec y₀ x) *
    (gradTheta0 y₀ x)⁻¹ - 1
theorem nonlinStrain_def : nonlinStrain y₀ m Qbar x =
    (Qbar x)ᵀ * appendCol (gradSurfaceMat m x) (Qbar x *ᵥ unitNormalVec y₀ x) *
      (gradTheta0 y₀ x)⁻¹ - 1 := by rfl
/-- Nonlinear elastic shell bending-curvature tensor `\mathcal{K}_{e,s}` (`\eqref{e55}`). -/
def nonlinCurv : Matrix (Fin 3) (Fin 3) ℝ :=
  appendZero (Matrix.of fun i α ↦ axl ((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1)) i) *
    (gradTheta0 y₀ x)⁻¹
theorem nonlinCurv_def : nonlinCurv y₀ Qbar x =
    appendZero (Matrix.of fun i α ↦
      axl ((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1)) i) *
    (gradTheta0 y₀ x)⁻¹ := by rfl
/-- Nonlinear change-of-metric tensor `\mathcal{G}` (`\eqref{eq41}`). -/
def nonlinMetricChange : Matrix (Fin 2) (Fin 2) ℝ :=
  (Qbar x * gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat m x - ParametricSurface.firstFundForm y₀ x
theorem nonlinMetricChange_def : nonlinMetricChange y₀ m Qbar x =
    (Qbar x * gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat m x -
      ParametricSurface.firstFundForm y₀ x := by rfl
/-- Nonlinear transverse shear row vector `\mathcal{T}` (`\eqref{eq41}`). -/
def nonlinTransverseShear : Fin 2 → ℝ := (Qbar x *ᵥ unitNormalVec y₀ x) ᵥ* gradSurfaceMat m x
theorem nonlinTransverseShear_def :
    nonlinTransverseShear y₀ m Qbar x = (Qbar x *ᵥ unitNormalVec y₀ x) ᵥ* gradSurfaceMat m x := by
  rfl
/-- Nonlinear bending strain tensor `\mathcal{R}` (`\eqref{eq41}`). -/
def nonlinBendingStrain : Matrix (Fin 2) (Fin 2) ℝ :=
  -((Qbar x * gradSurfaceMat y₀ x)ᵀ *
      gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x) -
    ParametricSurface.secondFundFormMat y₀ x
theorem nonlinBendingStrain_def : nonlinBendingStrain y₀ Qbar x =
    -((Qbar x * gradSurfaceMat y₀ x)ᵀ *
        gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x) -
      ParametricSurface.secondFundFormMat y₀ x := by rfl
end NonlinDefs

private def matrixEntryCLM (i k : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change ‖M i k‖ ≤ 1 * ‖M‖; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i k)

private lemma matrixEntryCLM_apply (i k : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixEntryCLM i k M = M i k := rfl

private lemma hasFDerivAt_entry {Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hQ : DifferentiableAt ℝ Qbar x) (i k : Fin 3) :
    HasFDerivAt (fun q ↦ Qbar q i k) ((matrixEntryCLM i k).comp (fderiv ℝ Qbar x)) x :=
  (matrixEntryCLM i k).hasFDerivAt.comp x hQ.hasFDerivAt

private lemma hasFDerivAt_vecEntry {f : ℝ² → Fin 3 → ℝ} {x : ℝ²}
    (hf : DifferentiableAt ℝ f x) (k : Fin 3) : HasFDerivAt (fun q ↦ f q k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).comp (fderiv ℝ f x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp x
    hf.hasFDerivAt

private lemma transpose_mul_fderiv_isSkew {Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hQ_diff : DifferentiableAt ℝ Qbar x)
    (hQ_so : ∀ᶠ q in 𝓝 x, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (α : Fin 2) :
    ((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1))ᵀ =
      -((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1)) := by
  ext i j
  have hconst : (fun q ↦ ∑ k : Fin 3, Qbar q k i * Qbar q k j) =ᶠ[𝓝 x]
      fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := hQ_so.mono fun q hq ↦ by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hq.1) i) j
    simpa [Matrix.mul_apply] using h
  let df (k : Fin 3) : ℝ² →L[ℝ] ℝ :=
    Qbar x k i • ((matrixEntryCLM k j).comp (fderiv ℝ Qbar x)) +
      Qbar x k j • ((matrixEntryCLM k i).comp (fderiv ℝ Qbar x))
  have hd : HasFDerivAt (fun q ↦ ∑ k : Fin 3, Qbar q k i * Qbar q k j)
      ((df 0 + df 1) + df 2) x := by
    have hsum : (fun q ↦ ∑ k : Fin 3, Qbar q k i * Qbar q k j) = fun q ↦
        (Qbar q 0 i * Qbar q 0 j + Qbar q 1 i * Qbar q 1 j) + Qbar q 2 i * Qbar q 2 j := by
      funext q; simp [Fin.sum_univ_three, add_assoc]
    rw [hsum]
    exact (((hasFDerivAt_entry hQ_diff 0 i).fun_mul (hasFDerivAt_entry hQ_diff 0 j)).fun_add
      ((hasFDerivAt_entry hQ_diff 1 i).fun_mul (hasFDerivAt_entry hQ_diff 1 j))).fun_add
      ((hasFDerivAt_entry hQ_diff 2 i).fun_mul (hasFDerivAt_entry hQ_diff 2 j))
  have hzero := ((hasFDerivAt_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j) x).congr_of_eventuallyEq
    hconst).unique hd
  have hval := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α 1)) hzero
  simp only [df, zero_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    matrixEntryCLM_apply] at hval
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three]
  linarith

private lemma fderiv_Qbar_mulVec_unitNormal {y₀ : ℝ² → ℝ³}
    {Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}
    (hy0 : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (hQ_diff : DifferentiableAt ℝ Qbar x) (α : Fin 2) :
    WithLp.ofLp (fderiv ℝ (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x
      (EuclideanSpace.single α 1)) =
      fderiv ℝ Qbar x (EuclideanSpace.single α 1) *ᵥ unitNormalVec y₀ x +
        Qbar x *ᵥ (fun i ↦ gradN0 y₀ x i α) := by
  have hN := differentiableAt_unitNormalVec hy0 hnc
  let proj (k : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k
  let df (i k : Fin 3) : ℝ² →L[ℝ] ℝ :=
    Qbar x i k • ((proj k).comp (fderiv ℝ (unitNormalVec y₀) x)) +
      unitNormalVec y₀ x k • ((matrixEntryCLM i k).comp (fderiv ℝ Qbar x))
  have hpi : HasFDerivAt (fun q ↦ Qbar q *ᵥ unitNormalVec y₀ q)
      (ContinuousLinearMap.pi fun i ↦ (df i 0 + df i 1) + df i 2) x := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    have hsum : (fun q ↦ (Qbar q *ᵥ unitNormalVec y₀ q) i) = fun q ↦
        (Qbar q i 0 * unitNormalVec y₀ q 0 + Qbar q i 1 * unitNormalVec y₀ q 1) +
          Qbar q i 2 * unitNormalVec y₀ q 2 := by
      funext q; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]
    rw [hsum]
    exact (((hasFDerivAt_entry hQ_diff i 0).fun_mul (hasFDerivAt_vecEntry hN 0)).fun_add
      ((hasFDerivAt_entry hQ_diff i 1).fun_mul (hasFDerivAt_vecEntry hN 1))).fun_add
      ((hasFDerivAt_entry hQ_diff i 2).fun_mul (hasFDerivAt_vecEntry hN 2))
  have hLp_fn : (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘
        (fun q ↦ Qbar q *ᵥ unitNormalVec y₀ q) := funext fun _ ↦ rfl
  have hLp : fderiv ℝ (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (fderiv ℝ (fun q ↦ Qbar q *ᵥ unitNormalVec y₀ q) x) := by
    rw [hLp_fn]
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x
      hpi.differentiableAt.hasFDerivAt).fderiv
  rw [hLp, ContinuousLinearMap.comp_apply, hpi.fderiv]
  ext i; change ((ContinuousLinearMap.pi _) (EuclideanSpace.single α 1)) i = _
  simp only [df, proj, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, matrixEntryCLM_apply,
    smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, gradN0_apply]
  ring

section NonlinTheorems
variable {y₀ m : ℝ² → ℝ³} {Qbar : ℝ² → Matrix (Fin 3) (Fin 3) ℝ} {x : ℝ²}

/-- Remark `propAB` (iv):
`Q̄^T (\nabla [Q̄ n_0] | 0) [\nabla\Theta]^{-1} = C_{y_0} \mathcal{K}_{e,s} - B_{y_0}`. -/
theorem nonlinBending_normal_deriv (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (hQ_diff : DifferentiableAt ℝ Qbar x)
    (hQ_so : ∀ᶠ q in 𝓝 x, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Qbar x)ᵀ *
        appendZero (gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x) *
        (gradTheta0 y₀ x)⁻¹ =
      tensorC y₀ x * nonlinCurv y₀ Qbar x - tensorB y₀ x := by
  have hQ_orth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp (hQ_so.self_of_nhds).1
  have hcol : ∀ α : Fin 2, (Qbar x)ᵀ *ᵥ (fun i ↦
        gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x i α) =
        tensorC y₀ x *ᵥ axl ((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1)) +
          fun i ↦ gradN0 y₀ x i α := by
    intro α
    have hgrad : (fun i ↦
        gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x i α) =
        WithLp.ofLp (fderiv ℝ (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x
          (EuclideanSpace.single α 1)) := by
      ext i; simp [gradSurfaceMat_apply, ParametricSurface.paramTangent_def]
    rw [hgrad, fderiv_Qbar_mulVec_unitNormal hy0 hnc hQ_diff α, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec]
    congr 1
    conv_lhs => rw [← anti_axl (transpose_mul_fderiv_isSkew hQ_diff hQ_so α)]
    rw [anti_mulVec_eq_cross, ← cross_anticomm, tensorC_eq_neg_anti_unitNormal hnc,
      Matrix.neg_mulVec, anti_mulVec_eq_cross]
  have hmat : (Qbar x)ᵀ *
      appendZero (gradSurfaceMat (fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)) x) =
      tensorC y₀ x * appendZero (Matrix.of fun i α ↦
        axl ((Qbar x)ᵀ * fderiv ℝ Qbar x (EuclideanSpace.single α 1)) i) +
      appendZero (gradN0 y₀ x) := by
    rw [mul_appendZero, mul_appendZero]; ext i j; fin_cases j
    · simpa [appendZero_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (hcol 0) i
    · simpa [appendZero_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (hcol 1) i
    · simp [appendZero_apply]
  rw [hmat, Matrix.add_mul, Matrix.mul_assoc, ← nonlinCurv_def, tensorB_def, sub_neg_eq_add]

private lemma nonlinStrain_eq_appendZero (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (hQ : Qbar x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    nonlinStrain y₀ m Qbar x =
      appendZero ((Qbar x)ᵀ * gradSurfaceMat m x - gradSurfaceMat y₀ x) *
        (gradTheta0 y₀ x)⁻¹ := by
  have hQ_orth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ.1
  have h1 : (Qbar x)ᵀ * appendCol (gradSurfaceMat m x) (Qbar x *ᵥ unitNormalVec y₀ x) -
      gradTheta0 y₀ x =
      appendZero ((Qbar x)ᵀ * gradSurfaceMat m x - gradSurfaceMat y₀ x) := by
    rw [mul_appendCol, Matrix.mulVec_mulVec, hQ_orth, Matrix.one_mulVec, gradTheta0_def]
    ext i j; fin_cases j <;> simp [appendCol_apply, appendZero_apply]
  rw [nonlinStrain_def, ← h1, Matrix.sub_mul, Matrix.mul_nonsing_inv _ (isUnit_det_gradTheta0 hnc)]

/-- Remark `propAB` (v): `\mathcal{E}_{m,s} A_{y_0} = \mathcal{E}_{m,s}`. -/
theorem nonlinStrain_mul_tensorA (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (hQ : Qbar x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    nonlinStrain y₀ m Qbar x * tensorA y₀ x = nonlinStrain y₀ m Qbar x := by
  rw [nonlinStrain_eq_appendZero hnc hQ, Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc,
    ← Matrix.mul_assoc, appendZero_mul_liftFlat, Matrix.mul_one]

/-- Remark `propAB` (v): `C_{y_0} \mathcal{K}_{e,s} A_{y_0} = C_{y_0} \mathcal{K}_{e,s}`. -/
theorem tensorC_mul_nonlinCurv_mul_tensorA (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    tensorC y₀ x * nonlinCurv y₀ Qbar x * tensorA y₀ x = tensorC y₀ x * nonlinCurv y₀ Qbar x := by
  rw [Matrix.mul_assoc, nonlinCurv_def, Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc,
    ← Matrix.mul_assoc _ (liftFlat 1), appendZero_mul_liftFlat, Matrix.mul_one]

/-- First identity of `\eqref{eq5}`: block representation of `\mathcal{E}_{m,s}`. -/
theorem nonlinStrain_eq_block (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (hQ : Qbar x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    nonlinStrain y₀ m Qbar x =
      ((gradTheta0 y₀ x)⁻¹)ᵀ *
        appendZero (blockMat (nonlinMetricChange y₀ m Qbar x)
          (nonlinTransverseShear y₀ m Qbar x)) *
        (gradTheta0 y₀ x)⁻¹ := by
  have hG := isUnit_det_gradTheta0 hnc
  have hzero : unitNormalVec y₀ x ᵥ* gradSurfaceMat y₀ x = 0 := by
    rw [← Matrix.mulVec_transpose, transpose_gradSurfaceMat_mulVec_unitNormalVec]
  have hprod : (gradTheta0 y₀ x)ᵀ *
      appendZero ((Qbar x)ᵀ * gradSurfaceMat m x - gradSurfaceMat y₀ x) =
      appendZero (blockMat (nonlinMetricChange y₀ m Qbar x)
        (nonlinTransverseShear y₀ m Qbar x)) := by
    rw [mul_appendZero]; congr 1; rw [gradTheta0_def, transpose_appendCol_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc, ← transpose_mul, transpose_gradSurfaceMat_mul_gradSurfaceMat,
      nonlinMetricChange_def, Matrix.vecMul_sub, ← Matrix.vecMul_vecMul, Matrix.vecMul_transpose,
      ← nonlinTransverseShear_def, hzero, sub_zero]
  calc nonlinStrain y₀ m Qbar x
      = ((gradTheta0 y₀ x)⁻¹)ᵀ * (gradTheta0 y₀ x)ᵀ *
          appendZero ((Qbar x)ᵀ * gradSurfaceMat m x - gradSurfaceMat y₀ x) *
          (gradTheta0 y₀ x)⁻¹ := by rw [Matrix.transpose_nonsing_inv,
          Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mul,
          nonlinStrain_eq_appendZero hnc hQ]
    _ = _ := by rw [Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ, hprod]

/-- Second identity of `\eqref{eq5}`: block representation of `C_{y_0} \mathcal{K}_{e,s}`. -/
theorem tensorC_mul_nonlinCurv_eq_block (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (hQ_diff : DifferentiableAt ℝ Qbar x)
    (hQ_so : ∀ᶠ q in 𝓝 x, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    tensorC y₀ x * nonlinCurv y₀ Qbar x =
      -(((gradTheta0 y₀ x)⁻¹)ᵀ * liftFlat (nonlinBendingStrain y₀ Qbar x) *
        (gradTheta0 y₀ x)⁻¹) := by
  have hG := isUnit_det_gradTheta0 hnc
  let nQ : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 (Qbar q *ᵥ unitNormalVec y₀ q)
  have hCK : tensorC y₀ x * nonlinCurv y₀ Qbar x =
      (Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x) * (gradTheta0 y₀ x)⁻¹ + tensorB y₀ x :=
    eq_add_of_sub_eq (nonlinBending_normal_deriv hy0 hnc hQ_diff hQ_so).symm
  have hrow2 : (unitNormalVec y₀ x) ᵥ* ((Qbar x)ᵀ * gradSurfaceMat nQ x) = 0 := by
    have h1 : unitNormalVec y₀ x ᵥ* (tensorC y₀ x * nonlinCurv y₀ Qbar x) = 0 := by
      rw [← Matrix.vecMul_vecMul, tensorC_eq_neg_anti_unitNormal hnc, Matrix.vecMul_neg,
        vecMul_anti_self, neg_zero, Matrix.zero_vecMul]
    have h2 : unitNormalVec y₀ x ᵥ* tensorB y₀ x = 0 := by
      rw [← Matrix.mulVec_transpose, (tensorB_isSymm hy0 hnc).eq, tensorB_mulVec_unitNormal hnc]
    have hmul := congrArg (unitNormalVec y₀ x ᵥ* ·) hCK
    rw [h1, Matrix.vecMul_add, h2, add_zero] at hmul
    have h4 := congrArg (· ᵥ* gradTheta0 y₀ x) hmul.symm
    rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul,
      Matrix.mul_assoc ((Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x)),
      Matrix.nonsing_inv_mul _ hG, Matrix.mul_one] at h4
    ext α; have hα := congrFun h4 α.castSucc
    simpa [Matrix.vecMul, dotProduct, appendZero_apply, α.isLt, Matrix.mul_apply] using hα
  have hprod : (gradTheta0 y₀ x)ᵀ * ((Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x)) =
      liftFlat ((Qbar x * gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat nQ x) := by
    rw [mul_appendZero, gradTheta0_def, appendZero_def, transpose_appendCol_mul_appendCol_of_orth
      (by simp) (by rwa [Matrix.mulVec_transpose]), dotProduct_zero, zero_smul, add_zero,
      transpose_mul, Matrix.mul_assoc]
  have hfirst : (Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x) * (gradTheta0 y₀ x)⁻¹ =
      ((gradTheta0 y₀ x)⁻¹)ᵀ * liftFlat ((Qbar x * gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat nQ x) *
        (gradTheta0 y₀ x)⁻¹ := by
    calc (Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x) * (gradTheta0 y₀ x)⁻¹
        = ((gradTheta0 y₀ x)⁻¹)ᵀ * ((gradTheta0 y₀ x)ᵀ *
            ((Qbar x)ᵀ * appendZero (gradSurfaceMat nQ x))) * (gradTheta0 y₀ x)⁻¹ := by
          rw [← Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ, Matrix.transpose_nonsing_inv,
            Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mul]
      _ = _ := by rw [hprod]
  have hneg : (Qbar x * gradSurfaceMat y₀ x)ᵀ * gradSurfaceMat nQ x +
      ParametricSurface.secondFundFormMat y₀ x = -nonlinBendingStrain y₀ Qbar x := by
    rw [nonlinBendingStrain_def]; abel
  rw [hCK, hfirst, tensorB_eq_inv_mul_liftFlat hy0 hnc, ← Matrix.add_mul, ← Matrix.mul_add,
    ← liftFlat_add, hneg, liftFlat_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- Corrected third identity of `\eqref{eq5}` for
`\mathcal{E}_{m,s} B_{y_0}^2 + C_{y_0} \mathcal{K}_{e,s} B_{y_0}`. -/
theorem nonlinCurvChange_eq_block (hy0 : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (hQ_diff : DifferentiableAt ℝ Qbar x)
    (hQ_so : ∀ᶠ q in 𝓝 x, Qbar q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    nonlinStrain y₀ m Qbar x * (tensorB y₀ x * tensorB y₀ x) +
        tensorC y₀ x * nonlinCurv y₀ Qbar x * tensorB y₀ x =
      -(((gradTheta0 y₀ x)⁻¹)ᵀ *
        appendZero (blockMat
          ((nonlinBendingStrain y₀ Qbar x -
              nonlinMetricChange y₀ m Qbar x * weingartenMap y₀ x) * weingartenMap y₀ x)
          (-(nonlinTransverseShear y₀ m Qbar x ᵥ*
              (weingartenMap y₀ x * weingartenMap y₀ x)))) *
        (gradTheta0 y₀ x)⁻¹) := by
  have hE := nonlinStrain_eq_block (m := m) hnc hQ_so.self_of_nhds
  have hCK := tensorC_mul_nonlinCurv_eq_block hy0 hnc hQ_diff hQ_so
  have hB := inv_gradTheta0_mul_tensorB hy0 hnc
  let L := weingartenMap y₀ x; let G := nonlinMetricChange y₀ m Qbar x
  let T := nonlinTransverseShear y₀ m Qbar x; let R := nonlinBendingStrain y₀ Qbar x
  have hinvB2 : (gradTheta0 y₀ x)⁻¹ * (tensorB y₀ x * tensorB y₀ x) =
      liftFlat (L * L) * (gradTheta0 y₀ x)⁻¹ := by
    rw [← Matrix.mul_assoc, hB, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, liftFlat_mul_liftFlat]
  have hEB2 : nonlinStrain y₀ m Qbar x * (tensorB y₀ x * tensorB y₀ x) =
      ((gradTheta0 y₀ x)⁻¹)ᵀ * appendZero (blockMat (G * (L * L)) (T ᵥ* (L * L))) *
        (gradTheta0 y₀ x)⁻¹ := by
    rw [hE, Matrix.mul_assoc, hinvB2, ← Matrix.mul_assoc, Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ,
      appendZero_blockMat_mul_liftFlat, ← Matrix.mul_assoc]
  have hCKB : tensorC y₀ x * nonlinCurv y₀ Qbar x * tensorB y₀ x =
      -(((gradTheta0 y₀ x)⁻¹)ᵀ * liftFlat (R * L) * (gradTheta0 y₀ x)⁻¹) := by
    dsimp only [L, R]; rw [hCK, Matrix.neg_mul]
    simp only [Matrix.mul_assoc, hB, ← liftFlat_mul_liftFlat]
  have htop : ∀ i j, (G * (L * L)) i j - (R * L) i j = -(((R - G * L) * L) i j) := by
    have hm : G * (L * L) - R * L = -((R - G * L) * L) := by
      rw [Matrix.sub_mul, Matrix.mul_assoc]; abel
    intro i j; simpa [Matrix.sub_apply, Matrix.neg_apply] using congrFun (congrFun hm i) j
  have hblk : appendZero (blockMat (G * (L * L)) (T ᵥ* (L * L))) - liftFlat (R * L) =
      -appendZero (blockMat ((R - G * L) * L) (-(T ᵥ* (L * L)))) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [appendZero_apply, blockMat_apply, liftFlat_apply, htop]
  rw [hEB2, hCKB, ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, hblk,
    Matrix.mul_neg, Matrix.neg_mul]
end NonlinTheorems
end NonlinearMeasures

/-! ### Pointwise Linearized Cosserat Shell Strain and Curvature Measures -/

section LinearizedMeasures
section LinDefs
variable (gradY0 : Matrix (Fin 3) (Fin 2) ℝ) (gradThetaInv : Matrix (Fin 3) (Fin 3) ℝ)
  (n0 : Fin 3 → ℝ) (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ)
  (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ)
/-- Linearized shell strain `\mathcal{E}_{m,s}^{\mathrm{lin}}` (`\eqref{equ2}`). -/
def linStrainMat : Matrix (Fin 3) (Fin 3) ℝ := appendZero (vGrad - anti ϑ * gradY0) * gradThetaInv
theorem linStrainMat_def : linStrainMat gradY0 gradThetaInv vGrad ϑ =
    appendZero (vGrad - anti ϑ * gradY0) * gradThetaInv := by rfl
/-- Linearized bending-curvature `\mathcal{K}_{e,s}^{\mathrm{lin}}` (`\eqref{equ7}`). -/
def linCurvMat : Matrix (Fin 3) (Fin 3) ℝ := appendZero ϑGrad * gradThetaInv
theorem linCurvMat_def :
    linCurvMat gradThetaInv ϑGrad = appendZero ϑGrad * gradThetaInv := by rfl
/-- Linearized change of metric `\mathcal{G}^{\mathrm{lin}}` (`\eqref{ec12}`). -/
def linMetricChange : Matrix (Fin 2) (Fin 2) ℝ := gradY0ᵀ * (vGrad - anti ϑ * gradY0)
theorem linMetricChange_def :
    linMetricChange gradY0 vGrad ϑ = gradY0ᵀ * (vGrad - anti ϑ * gradY0) := by rfl
/-- Linearized transverse shear row vector `\mathcal{T}^{\mathrm{lin}}` (`\eqref{ec13}`). -/
def linTransverseShear : Fin 2 → ℝ := n0 ᵥ* (vGrad - anti ϑ * gradY0)
theorem linTransverseShear_def :
    linTransverseShear gradY0 n0 vGrad ϑ = n0 ᵥ* (vGrad - anti ϑ * gradY0) := by rfl
/-- Linearized bending strain `\mathcal{R}^{\mathrm{lin}}` (`\eqref{ec15}`). -/
def linBendingStrain : Matrix (Fin 2) (Fin 2) ℝ := gradY0ᵀ * vecCrossMat n0 ϑGrad
theorem linBendingStrain_def :
    linBendingStrain gradY0 n0 ϑGrad = gradY0ᵀ * vecCrossMat n0 ϑGrad := by rfl
/-- Linearized Koiter metric change `sym((∇y₀)ᵀ ∇v)` (`\eqref{equ12,5}`). -/
def linKoiterMetricChange : Matrix (Fin 2) (Fin 2) ℝ := Matrix.infinitesimalStrain (gradY0ᵀ * vGrad)
theorem linKoiterMetricChange_def :
    linKoiterMetricChange gradY0 vGrad = Matrix.infinitesimalStrain (gradY0ᵀ * vGrad) := by rfl
end LinDefs

section LinAlgebras
variable (gradY0 : Matrix (Fin 3) (Fin 2) ℝ) (gradThetaInv : Matrix (Fin 3) (Fin 3) ℝ)
  (n0 : Fin 3 → ℝ) (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ)
  (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ)
/-- Columnwise form `\eqref{equ2}` of `linStrainMat`. -/
theorem linStrainMat_eq_cols : linStrainMat gradY0 gradThetaInv vGrad ϑ =
    appendZero (Matrix.of fun i α ↦ vGrad i α - (ϑ ⨯₃ fun k ↦ gradY0 k α) i) *
      gradThetaInv := by
  rw [linStrainMat_def]; congr 2; ext i α
  rw [Matrix.sub_apply, Matrix.of_apply, ← vecCrossMat_def, vecCrossMat_apply]
/-- First form `\eqref{ec10}`: `(∇v - ϑ × ∇y₀ | 0) [∇Θ]⁻¹`. -/
theorem linStrainMat_eq_vecCrossMat : linStrainMat gradY0 gradThetaInv vGrad ϑ =
    appendZero (vGrad - vecCrossMat ϑ gradY0) * gradThetaInv := by
  rw [linStrainMat_def, vecCrossMat_def]
/-- Second form `\eqref{ec10}`: `[(∇v | 0) - ϑ × (∇y₀ | 0)] [∇Θ]⁻¹`. -/
theorem linStrainMat_eq_appendZero_sub : linStrainMat gradY0 gradThetaInv vGrad ϑ =
    (appendZero vGrad - vecCrossMat ϑ (appendZero gradY0)) * gradThetaInv := by
  rw [linStrainMat_eq_vecCrossMat, appendZero_sub, vecCrossMat_appendZero]
/-- Axial form `\eqref{equ7}` of `linCurvMat`. -/
theorem linCurvMat_eq_axl_anti : linCurvMat gradThetaInv ϑGrad =
    appendZero (Matrix.of fun i α ↦ axl (anti (fun k ↦ ϑGrad k α)) i) * gradThetaInv := by
  rw [linCurvMat_def]; congr 2; ext i α; rw [Matrix.of_apply, axl_anti]
/-- First form `\eqref{ec12}` of `linMetricChange`. -/
theorem linMetricChange_eq_vecCrossMat :
    linMetricChange gradY0 vGrad ϑ = gradY0ᵀ * (vGrad - vecCrossMat ϑ gradY0) := by
  rw [linMetricChange_def, vecCrossMat_def]
/-- Second form `\eqref{ec12}`: `(∇y₀)ᵀ ∇v + (ϑ × ∇y₀)ᵀ ∇y₀`. -/
theorem linMetricChange_eq_add_transpose_vecCrossMat :
    linMetricChange gradY0 vGrad ϑ = gradY0ᵀ * vGrad + (vecCrossMat ϑ gradY0)ᵀ * gradY0 := by
  rw [linMetricChange_eq_vecCrossMat, Matrix.mul_sub, sub_eq_add_neg,
    transpose_mul_vecCrossMat, Matrix.neg_mul, neg_neg]
/-- First form `\eqref{ec13}` of `linTransverseShear`. -/
theorem linTransverseShear_eq_vecCrossMat :
    linTransverseShear gradY0 n0 vGrad ϑ = n0 ᵥ* (vGrad - vecCrossMat ϑ gradY0) := by
  rw [linTransverseShear_def, vecCrossMat_def]
/-- Second form `\eqref{ec13}`: `n₀ᵀ ∇v + ϑᵀ (n₀ × ∇y₀)`. -/
theorem linTransverseShear_eq_add_vecMul_vecCrossMat :
    linTransverseShear gradY0 n0 vGrad ϑ = n0 ᵥ* vGrad + ϑ ᵥ* vecCrossMat n0 gradY0 := by
  rw [linTransverseShear_eq_vecCrossMat, Matrix.vecMul_sub, sub_eq_add_neg,
    vecMul_vecCrossMat_eq_neg, neg_neg]
/-- Third form `\eqref{ec13}`: `n₀ᵀ ∇v + (ϑ × n₀)ᵀ ∇y₀`. -/
theorem linTransverseShear_eq_add_cross_vecMul :
    linTransverseShear gradY0 n0 vGrad ϑ = n0 ᵥ* vGrad + (ϑ ⨯₃ n0) ᵥ* gradY0 := by
  rw [linTransverseShear_eq_add_vecMul_vecCrossMat, vecMul_vecCrossMat]
/-- Block assembly `\eqref{ec14}` for `linMetricChange` and `linTransverseShear`. -/
theorem blockMat_linMetricChange_linTransverseShear_eq :
    blockMat (linMetricChange gradY0 vGrad ϑ) (linTransverseShear gradY0 n0 vGrad ϑ) =
      (appendCol gradY0 n0)ᵀ * vGrad +
        (vecCrossMat ϑ (appendCol gradY0 n0))ᵀ * gradY0 ∧
      (appendCol gradY0 n0)ᵀ * vGrad +
        (vecCrossMat ϑ (appendCol gradY0 n0))ᵀ * gradY0 =
      (appendCol gradY0 n0)ᵀ * (vGrad - vecCrossMat ϑ gradY0) := by
  have h1 : (appendCol gradY0 n0)ᵀ * (vGrad - vecCrossMat ϑ gradY0) =
      blockMat (linMetricChange gradY0 vGrad ϑ) (linTransverseShear gradY0 n0 vGrad ϑ) := by
    rw [transpose_appendCol_mul, linMetricChange_eq_vecCrossMat, linTransverseShear_eq_vecCrossMat]
  have h2 : (appendCol gradY0 n0)ᵀ * vGrad +
      (vecCrossMat ϑ (appendCol gradY0 n0))ᵀ * gradY0 =
      (appendCol gradY0 n0)ᵀ * (vGrad - vecCrossMat ϑ gradY0) := by
    rw [Matrix.mul_sub, sub_eq_add_neg, transpose_mul_vecCrossMat, Matrix.neg_mul, neg_neg]
  exact ⟨h1.symm.trans h2.symm, h2⟩
/-- Cross-column form of `linBendingStrain` (line 726). -/
theorem linBendingStrain_eq_neg_cross_right : linBendingStrain gradY0 n0 ϑGrad =
    -(gradY0ᵀ * Matrix.of fun i α ↦ ((fun k ↦ ϑGrad k α) ⨯₃ n0) i) := by
  rw [linBendingStrain_def, ← Matrix.mul_neg]; congr 1; ext i α
  rw [Matrix.neg_apply, Matrix.of_apply, vecCrossMat_apply, ← cross_anticomm]; rfl
/-- Alternative form `\eqref{ec15}`: `-(n₀ × ∇y₀)ᵀ ∇ϑ`. -/
theorem linBendingStrain_eq_neg_transpose_vecCrossMat :
    linBendingStrain gradY0 n0 ϑGrad = -(vecCrossMat n0 gradY0)ᵀ * ϑGrad := by
  rw [linBendingStrain_def, transpose_mul_vecCrossMat]
/-- Algebraic form `\eqref{equ3}`: `G^{lin} = (∇y₀)ᵀ ∇v + ⟨ϑ, a₀ × a₁⟩ • alternator2`. -/
theorem linMetricChange_eq_add_cross_alternator2 : linMetricChange gradY0 vGrad ϑ =
    gradY0ᵀ * vGrad +
      (ϑ ⬝ᵥ ((fun i ↦ gradY0 i 0) ⨯₃ (fun i ↦ gradY0 i 1))) • alternator2 := by
  rw [linMetricChange_eq_add_transpose_vecCrossMat]; congr 1; ext α β
  have h1 : ((vecCrossMat ϑ gradY0)ᵀ * gradY0) α β =
      (ϑ ⨯₃ fun i ↦ gradY0 i α) ⬝ᵥ fun i ↦ gradY0 i β := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, vecCrossMat_apply, dotProduct]
  have h2 : (ϑ ⨯₃ fun i ↦ gradY0 i α) ⬝ᵥ (fun i ↦ gradY0 i β) =
      ϑ ⬝ᵥ ((fun i ↦ gradY0 i α) ⨯₃ (fun i ↦ gradY0 i β)) := by
    rw [dotProduct_comm, triple_product_permutation]
  have hanti : (fun i ↦ gradY0 i 1) ⨯₃ (fun i ↦ gradY0 i 0) =
      -((fun i ↦ gradY0 i 0) ⨯₃ fun i ↦ gradY0 i 1) := (cross_anticomm _ _).symm
  rw [h1, h2]; fin_cases α <;> fin_cases β <;> dsimp
  · simp [cross_self]
  · simp [alternator2_apply]
  · rw [hanti, dotProduct_neg]; simp [alternator2_apply]
  · simp [cross_self]
/-- Identity `\eqref{equ12,5}`: `sym(G^{lin}) = G_{Koiter}^{lin}`. -/
theorem infinitesimalStrain_linMetricChange :
    Matrix.infinitesimalStrain (linMetricChange gradY0 vGrad ϑ) =
      linKoiterMetricChange gradY0 vGrad := by
  have hzero : Matrix.infinitesimalStrain
      ((ϑ ⬝ᵥ ((fun i ↦ gradY0 i 0) ⨯₃ (fun i ↦ gradY0 i 1))) • alternator2) = 0 :=
    Matrix.infinitesimalStrain_eq_zero_of_transpose_eq_neg
      (by rw [transpose_smul, alternator2_isSkew, smul_neg])
  rw [linMetricChange_eq_add_cross_alternator2, Matrix.infinitesimalStrain_add, hzero, add_zero,
    linKoiterMetricChange_def]
end LinAlgebras

/-- Identity `\eqref{ec11}`: `C_{y₀} K_{e,s}^{lin} = -n₀ × (∇ϑ | 0) [∇Θ]⁻¹`. -/
theorem tensorC_mul_linCurvMat {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    tensorC y₀ x * linCurvMat (gradTheta0 y₀ x)⁻¹ ϑGrad =
      -vecCrossMat (unitNormalVec y₀ x) (appendZero ϑGrad) * (gradTheta0 y₀ x)⁻¹ := by
  rw [tensorC_eq_neg_vecCrossMat_unitNormal hnc, linCurvMat_def, Matrix.neg_mul,
    ← Matrix.mul_assoc, vecCrossMat_mul, Matrix.one_mul, Matrix.neg_mul]
/-- Geometric form `\eqref{equ3}`: `G^{lin} = (∇y₀)ᵀ ∇v + ⟨ϑ, n₀⟩ C`. -/
theorem linMetricChange_gradSurfaceMat_eq (y₀ : ℝ² → ℝ³) (x : ℝ²)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linMetricChange (gradSurfaceMat y₀ x) vGrad ϑ =
      (gradSurfaceMat y₀ x)ᵀ * vGrad + (ϑ ⬝ᵥ unitNormalVec y₀ x) • tensorC2Mat y₀ x := by
  rw [linMetricChange_eq_add_cross_alternator2]
  have hcross : (fun i ↦ gradSurfaceMat y₀ x i 0) ⨯₃ (fun i ↦ gradSurfaceMat y₀ x i 1) =
      ParametricSurface.areaElement y₀ x • unitNormalVec y₀ x := by
    have hnc_eq : (fun i ↦ gradSurfaceMat y₀ x i 0) ⨯₃ (fun i ↦ gradSurfaceMat y₀ x i 1) =
        WithLp.ofLp (ParametricSurface.normalCross y₀ x) := by
      rw [ParametricSurface.normalCross_def]; rfl
    rw [hnc_eq, unitNormalVec_def, ParametricSurface.unitNormal_def, WithLp.ofLp_smul,
      smul_smul, ParametricSurface.areaElement_eq_norm_normalCross]
    by_cases h : ‖ParametricSurface.normalCross y₀ x‖ = 0
    · have h0 : ParametricSurface.normalCross y₀ x = 0 := norm_eq_zero.mp h; simp [h0]
    · rw [mul_inv_cancel₀ h, one_smul]
  rw [hcross, dotProduct_smul, smul_eq_mul, tensorC2Mat_def, smul_smul, mul_comm]
/-- `E_{m,s}^{lin} A_{y₀} = E_{m,s}^{lin}`. -/
theorem linStrainMat_mul_tensorA {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (gradY0 vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainMat gradY0 (gradTheta0 y₀ x)⁻¹ vGrad ϑ * tensorA y₀ x =
      linStrainMat gradY0 (gradTheta0 y₀ x)⁻¹ vGrad ϑ := by
  rw [linStrainMat_def, Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc, ← Matrix.mul_assoc,
    appendZero_mul_liftFlat, Matrix.mul_one]
/-- `K_{e,s}^{lin} A_{y₀} = K_{e,s}^{lin}`. -/
theorem linCurvMat_mul_tensorA {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (ϑGrad : Matrix (Fin 3) (Fin 2) ℝ) :
    linCurvMat (gradTheta0 y₀ x)⁻¹ ϑGrad * tensorA y₀ x =
      linCurvMat (gradTheta0 y₀ x)⁻¹ ϑGrad := by
  rw [linCurvMat_def, Matrix.mul_assoc, inv_gradTheta0_mul_tensorA hnc, ← Matrix.mul_assoc,
    appendZero_mul_liftFlat, Matrix.mul_one]
/-- Block representation of `linStrainMat` matching `\eqref{eq5}` and `\eqref{ec14}`. -/
theorem linStrainMat_eq_block {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (vGrad : Matrix (Fin 3) (Fin 2) ℝ) (ϑ : Fin 3 → ℝ) :
    linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹ vGrad ϑ =
      ((gradTheta0 y₀ x)⁻¹)ᵀ *
        appendZero (blockMat (linMetricChange (gradSurfaceMat y₀ x) vGrad ϑ)
          (linTransverseShear (gradSurfaceMat y₀ x) (unitNormalVec y₀ x) vGrad ϑ)) *
        (gradTheta0 y₀ x)⁻¹ := by
  have hG := isUnit_det_gradTheta0 hnc
  have hprod : (gradTheta0 y₀ x)ᵀ * appendZero (vGrad - anti ϑ * gradSurfaceMat y₀ x) =
      appendZero (blockMat (linMetricChange (gradSurfaceMat y₀ x) vGrad ϑ)
        (linTransverseShear (gradSurfaceMat y₀ x) (unitNormalVec y₀ x) vGrad ϑ)) := by
    rw [mul_appendZero]; congr 1
    rw [gradTheta0_def, transpose_appendCol_mul, linMetricChange_def, linTransverseShear_def]
  calc linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹ vGrad ϑ
      = ((gradTheta0 y₀ x)⁻¹)ᵀ * (gradTheta0 y₀ x)ᵀ *
          appendZero (vGrad - anti ϑ * gradSurfaceMat y₀ x) * (gradTheta0 y₀ x)⁻¹ := by
        rw [Matrix.transpose_nonsing_inv,
          Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose _ hG), Matrix.one_mul,
          linStrainMat_def]
    _ = _ := by rw [Matrix.mul_assoc ((gradTheta0 y₀ x)⁻¹)ᵀ, hprod]
end LinearizedMeasures

/-! ### Pointwise Frobenius Lower Bound for the Korn Inequality -/

section PointwiseKornBound
/-- Pointwise Frobenius lower bound (`\eqref{estE}`, `\eqref{auxine1}`): for any `3 × 2` matrix
`U` and invertible `3 × 3` matrix `T`, `‖U‖² ≤ ‖T‖² * ‖(U | 0) T⁻¹‖²`. -/
theorem frobenius_norm_sq_appendZero_mul_inv_ge (U : Matrix (Fin 3) (Fin 2) ℝ)
    {T : Matrix (Fin 3) (Fin 3) ℝ} (hT : IsUnit T.det) :
    ‖U‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖appendZero U * T⁻¹‖ ^ 2 := by
  have hrec : appendZero U = (appendZero U * T⁻¹) * T := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hT, Matrix.mul_one]
  have hnorm : ‖appendZero U‖ = ‖(appendZero U * T⁻¹) * T‖ := congrArg norm hrec
  have hle : ‖U‖ ≤ ‖appendZero U * T⁻¹‖ * ‖T‖ := by
    calc ‖U‖ = ‖appendZero U‖ := (frobenius_norm_appendZero U).symm
      _ = ‖(appendZero U * T⁻¹) * T‖ := hnorm
      _ ≤ ‖appendZero U * T⁻¹‖ * ‖T‖ := Matrix.frobenius_norm_mul (appendZero U * T⁻¹) T
  linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]
/-- Squared Frobenius norm of `gradTheta0 y₀ x` at a regular point: `‖∇Θ‖² = tr(I_{y₀}) + 1`. -/
theorem frobenius_norm_sq_gradTheta0 {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    ‖gradTheta0 y₀ x‖ ^ 2 = (ParametricSurface.firstFundForm y₀ x).trace + 1 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, transpose_gradTheta0_mul_gradTheta0 hnc, trace_liftHat]
/-- Reference-surface specialization: `‖U‖² ≤ (tr(I_{y₀}) + 1) * ‖(U | 0) [∇Θ]⁻¹‖²`. -/
theorem frobenius_norm_sq_appendZero_mul_inv_gradTheta0_ge {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (U : Matrix (Fin 3) (Fin 2) ℝ) :
    ‖U‖ ^ 2 ≤
      ((ParametricSurface.firstFundForm y₀ x).trace + 1) *
        ‖appendZero U * (gradTheta0 y₀ x)⁻¹‖ ^ 2 := by
  rw [← frobenius_norm_sq_gradTheta0 hnc]
  exact frobenius_norm_sq_appendZero_mul_inv_ge U (isUnit_det_gradTheta0 hnc)
/-- Quadratic inner-product form (`\eqref{estE}` line 886):
`‖(U | 0) T⁻¹‖² = ⟪(T⁻¹ T⁻ᵀ) (U | 0)ᵀ, (U | 0)ᵀ⟫`. -/
theorem frobenius_norm_sq_appendZero_mul_inv_eq_inner (U : Matrix (Fin 3) (Fin 2) ℝ)
    (T : Matrix (Fin 3) (Fin 3) ℝ) :
    ‖appendZero U * T⁻¹‖ ^ 2 =
      ⟪(T⁻¹ * (T⁻¹)ᵀ) * (appendZero U)ᵀ, (appendZero U)ᵀ⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  calc ((T⁻¹)ᵀ * (appendZero U)ᵀ * (appendZero U * T⁻¹)).trace
      = ((appendZero U * T⁻¹) * ((T⁻¹)ᵀ * (appendZero U)ᵀ)).trace := by rw [Matrix.trace_mul_comm]
    _ = ((appendZero U * (T⁻¹ * (T⁻¹)ᵀ)) * (appendZero U)ᵀ).trace := by simp only [Matrix.mul_assoc]
end PointwiseKornBound

end Papers.arxiv_2208_04574

end
