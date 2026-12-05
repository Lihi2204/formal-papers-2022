module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Friedberg, "Rodrigues, Olinde: "Des
   lois g\'{e}om\'{e}triques qui r\'{e}gissent les d\'{e}placements d'un syst\`{e}me solide...",
   translation and commentary", arXiv:2211.07787 (v1), https://arxiv.org/abs/2211.07787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Geometry.Euclidean.RigidMotion
public import PaperLib.Geometry.Euclidean.Rodrigues
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Geometry.Euclidean.Projection

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Core Carriers and Rigid-Motion Operations for Rodrigues (1840)

This module establishes the shared three-dimensional Euclidean carriers, cross-product algebra,
orientation-preserving affine isometries (`E3 ≃ᵃⁱ[ℝ] E3`), matrix bridges to
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, axis rotations via the Rodrigues exponential formula,
and Rodrigues's rational matrix parametrization `(M)` used throughout the formalization of
Olinde Rodrigues's 1840 memoir as translated and annotated by Richard Friedberg
(`arXiv:2211.07787v1`).

## Main declarations

* `E3`, `toE3`, `ofE3`, `crossE`: Euclidean 3-space `EuclideanSpace ℝ (Fin 3)`, coordinate
  isometry with `Fin 3 → ℝ`, and the Euclidean cross product with full algebraic API.
* `IsProperRigidMotion`: orientation-preserving affine isometry predicate
  `LinearMap.det f.linear.toLinearMap = 1` on `E3 ≃ᵃⁱ[ℝ] E3`.
* `linearToMatrix`, `matrixToLinear`, `rigidOfMatrix`: canonical bridges between
  `E3 ≃ₗᵢ[ℝ] E3` / `E3 ≃ᵃⁱ[ℝ] E3` and `Matrix.orthogonalGroup (Fin 3) ℝ` /
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
* `translation`, `rotMatrix`, `rotLinear`, `axisRotation`: canonical translations and axis
  rotations in `E3 ≃ᵃⁱ[ℝ] E3`, built on `NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u)`.
* `rodriguesRationalMatrix`: Rodrigues's three-parameter rational rotation matrix `(M)` (Sec. 18.2),
  its `SO(3)` membership, vector action, Cayley-transform identification, trace formula, and
  trigonometric reduction to `rotMatrix`.
* `displacement`, `dispMidpoint`, `IsCentralAxisPoint`: point displacement `f x - x`, chord
  midpoint `midpoint ℝ x (f x)`, and central-axis point predicate.

## Source correspondence

From `RF.tex` (`arXiv:2211.07787v1`):
* Sections 1, 2, 4, 15, 18.2 (`\eqref{qdeforig}`, `\eqref{rtorpr}`, `\eqref{RRot}`): core objects
  and canonical operations shared across all subsequent section modules.

## Formalization Notes

None in this core definitions module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2211_07787

/-! ### 1. Euclidean 3-space and cross product -/

/-- Three-dimensional Euclidean space `EuclideanSpace ℝ (Fin 3)`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Continuous linear equivalence from coordinate triples `Fin 3 → ℝ` to `E3`. -/
noncomputable def toE3 : (Fin 3 → ℝ) ≃L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm

/-- Continuous linear equivalence from `E3` to coordinate triples `Fin 3 → ℝ`. -/
noncomputable def ofE3 : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

/-- Definitional unfolding of `toE3`. -/
theorem toE3_def : toE3 = (EuclideanSpace.equiv (Fin 3) ℝ).symm := rfl

/-- Definitional unfolding of `ofE3`. -/
theorem ofE3_def : ofE3 = EuclideanSpace.equiv (Fin 3) ℝ := rfl

@[simp]
theorem ofE3_toE3 (v : Fin 3 → ℝ) : ofE3 (toE3 v) = v := rfl

@[simp]
theorem toE3_ofE3 (x : E3) : toE3 (ofE3 x) = x := rfl

@[simp]
theorem toE3_apply (v : Fin 3 → ℝ) (i : Fin 3) : (toE3 v) i = v i := rfl

@[simp]
theorem ofE3_apply (x : E3) (i : Fin 3) : ofE3 x i = x i := rfl

/-- Coordinate dot product equals the Euclidean inner product on `E3`. -/
theorem inner_eq_dotProduct (x y : E3) : ⟪x, y⟫_ℝ = ofE3 x ⬝ᵥ ofE3 y := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, ofE3_apply, mul_comm]

/-- Coordinate dot product on `toE3` equals the Euclidean inner product. -/
theorem inner_toE3 (u v : Fin 3 → ℝ) : ⟪toE3 u, toE3 v⟫_ℝ = u ⬝ᵥ v := by
  rw [inner_eq_dotProduct, ofE3_toE3, ofE3_toE3]

/-- Squared Euclidean norm equals coordinate self dot product. -/
theorem norm_sq_eq_dotProduct_self (x : E3) : ‖x‖ ^ 2 = ofE3 x ⬝ᵥ ofE3 x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct]

/-- Unit-norm characterization in coordinate dot product form. -/
theorem norm_eq_one_iff_dotProduct_self {x : E3} : ‖x‖ = 1 ↔ ofE3 x ⬝ᵥ ofE3 x = 1 := by
  rw [← norm_sq_eq_dotProduct_self]
  constructor
  · intro h; rw [h, one_pow]
  · intro h
    have hnonneg : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

/-- Euclidean cross product on `E3`, transported from `crossProduct` on `Fin 3 → ℝ`. -/
noncomputable def crossE (u v : E3) : E3 := toE3 (ofE3 u ⨯₃ ofE3 v)

/-- Definitional unfolding of `crossE`. -/
theorem crossE_def (u v : E3) : crossE u v = toE3 (ofE3 u ⨯₃ ofE3 v) := rfl

@[simp]
theorem ofE3_crossE (u v : E3) : ofE3 (crossE u v) = ofE3 u ⨯₃ ofE3 v := rfl

@[simp]
theorem crossE_self (u : E3) : crossE u u = 0 := by
  apply ofE3.injective
  simp [cross_self]

@[simp]
theorem crossE_zero_left (v : E3) : crossE 0 v = 0 := by
  apply ofE3.injective
  simp

@[simp]
theorem crossE_zero_right (u : E3) : crossE u 0 = 0 := by
  apply ofE3.injective
  simp

/-- Anticommutativity of the Euclidean cross product. -/
theorem crossE_anticomm (u v : E3) : crossE u v = -crossE v u := by
  apply ofE3.injective
  simp [cross_anticomm]

theorem crossE_add_left (u₁ u₂ v : E3) : crossE (u₁ + u₂) v = crossE u₁ v + crossE u₂ v := by
  apply ofE3.injective
  simp [map_add]

theorem crossE_add_right (u v₁ v₂ : E3) : crossE u (v₁ + v₂) = crossE u v₁ + crossE u v₂ := by
  apply ofE3.injective
  simp [map_add]

theorem crossE_sub_left (u₁ u₂ v : E3) : crossE (u₁ - u₂) v = crossE u₁ v - crossE u₂ v := by
  apply ofE3.injective
  simp [map_sub]

theorem crossE_sub_right (u v₁ v₂ : E3) : crossE u (v₁ - v₂) = crossE u v₁ - crossE u v₂ := by
  apply ofE3.injective
  simp [map_sub]

theorem crossE_smul_left (c : ℝ) (u v : E3) : crossE (c • u) v = c • crossE u v := by
  apply ofE3.injective
  simp [map_smul]

theorem crossE_smul_right (c : ℝ) (u v : E3) : crossE u (c • v) = c • crossE u v := by
  apply ofE3.injective
  simp [map_smul]

theorem crossE_neg_left (u v : E3) : crossE (-u) v = -crossE u v := by
  apply ofE3.injective
  simp

theorem crossE_neg_right (u v : E3) : crossE u (-v) = -crossE u v := by
  apply ofE3.injective
  simp

@[simp]
theorem inner_self_crossE (u v : E3) : ⟪u, crossE u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofE3_crossE, dot_self_cross]

@[simp]
theorem inner_crossE_self (u v : E3) : ⟪v, crossE u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct, ofE3_crossE, dot_cross_self]

@[simp]
theorem inner_crossE_left (u v : E3) : ⟪crossE u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_crossE]

@[simp]
theorem inner_crossE_right (u v : E3) : ⟪crossE u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossE_self]

/-- Scalar triple product cyclic invariance on `E3`. -/
theorem triple_product_crossE (u v w : E3) : ⟪u, crossE v w⟫_ℝ = ⟪v, crossE w u⟫_ℝ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, ofE3_crossE, ofE3_crossE,
    triple_product_permutation]

/-- BAC-CAB vector triple product identity `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem crossE_crossE (u v w : E3) :
    crossE u (crossE v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  apply ofE3.injective
  rw [ofE3_crossE, ofE3_crossE, cross_cross_eq_smul_sub_smul',
    inner_eq_dotProduct, inner_eq_dotProduct, dotProduct_comm (ofE3 v) (ofE3 u)]
  simp

/-- Vector triple product identity `(u × v) × w = ⟪u, w⟫ • v - ⟪v, w⟫ • u`. -/
theorem crossE_crossE_left (u v w : E3) :
    crossE (crossE u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  apply ofE3.injective
  rw [ofE3_crossE, ofE3_crossE, cross_cross_eq_smul_sub_smul,
    inner_eq_dotProduct, inner_eq_dotProduct]
  simp

/-- Binet–Cauchy / Lagrange identity for cross products on `E3`. -/
theorem inner_crossE_crossE (u v w x : E3) :
    ⟪crossE u v, crossE w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dotProduct, ofE3_crossE, cross_dot_cross]

/-- Squared norm of a cross product `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem norm_crossE_sq (u v : E3) :
    ‖crossE u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_crossE_crossE, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm v u]
  ring

/-- Jacobi identity for `crossE`. -/
theorem jacobi_crossE (u v w : E3) :
    crossE u (crossE v w) + crossE v (crossE w u) + crossE w (crossE u v) = 0 := by
  apply ofE3.injective
  simp [jacobi_cross]

/-- Cross product vanishes if and only if the two vectors are linearly dependent over `ℝ`. -/
theorem crossE_ne_zero_iff_linearIndependent {u v : E3} :
    crossE u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  have h1 : crossE u v ≠ 0 ↔ ofE3 u ⨯₃ ofE3 v ≠ 0 := by
    constructor <;> intro h h0
    · exact h (ofE3.injective (by simpa [ofE3_crossE] using h0))
    · exact h (by simpa [ofE3_crossE] using congrArg ofE3 h0)
  rw [h1, crossProduct_ne_zero_iff_linearIndependent]
  have heq : ![ofE3 u, ofE3 v] = ofE3.toLinearEquiv ∘ ![u, v] := by
    ext i j; fin_cases i <;> rfl
  rw [heq]
  exact LinearMap.linearIndependent_iff ofE3.toLinearEquiv.toLinearMap
    ofE3.toLinearEquiv.ker

/-! ### 2. Proper rigid motions and matrix bridges to `SO(3)` -/

/-- An affine isometry equivalence of `E3` is a proper (orientation-preserving) rigid motion
when its linear part has determinant `1`. -/
def IsProperRigidMotion (f : E3 ≃ᵃⁱ[ℝ] E3) : Prop :=
  LinearMap.det f.linear.toLinearMap = 1

/-- Definitional unfolding of `IsProperRigidMotion`. -/
theorem isProperRigidMotion_def (f : E3 ≃ᵃⁱ[ℝ] E3) :
    IsProperRigidMotion f = (LinearMap.det f.linear.toLinearMap = 1) := rfl

/-- Equivalence unfolding of `IsProperRigidMotion`. -/
@[simp]
theorem isProperRigidMotion_iff {f : E3 ≃ᵃⁱ[ℝ] E3} :
    IsProperRigidMotion f ↔ LinearMap.det f.linear.toLinearMap = 1 := Iff.rfl

theorem isProperRigidMotion_one : IsProperRigidMotion (1 : E3 ≃ᵃⁱ[ℝ] E3) := by
  change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
  exact LinearMap.det_id

theorem IsProperRigidMotion.mul {f g : E3 ≃ᵃⁱ[ℝ] E3}
    (hf : IsProperRigidMotion f) (hg : IsProperRigidMotion g) :
    IsProperRigidMotion (f * g) := by
  rw [isProperRigidMotion_iff] at hf hg ⊢
  have hlin : (f * g).linear.toLinearMap = f.linear.toLinearMap.comp g.linear.toLinearMap := by
    apply LinearMap.ext; intro x; rfl
  rw [hlin, LinearMap.det_comp, hf, hg, mul_one]

theorem IsProperRigidMotion.inv {f : E3 ≃ᵃⁱ[ℝ] E3} (hf : IsProperRigidMotion f) :
    IsProperRigidMotion f⁻¹ := by
  rw [isProperRigidMotion_iff] at hf ⊢
  have hcomp : f.linear.toLinearMap.comp f⁻¹.linear.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro x
    change f.linear (f.symm.linear x) = x
    simp
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, hf, one_mul] at hdet
  exact hdet

/-- Standard coordinate matrix of a linear isometry equivalence of `E3`. -/
noncomputable def linearToMatrix (L : E3 ≃ₗᵢ[ℝ] E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    L.toLinearMap

/-- Definitional unfolding of `linearToMatrix`. -/
theorem linearToMatrix_def (L : E3 ≃ₗᵢ[ℝ] E3) :
    linearToMatrix L = LinearMap.toMatrix
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      L.toLinearMap := rfl

/-- Action of a linear isometry in coordinates is matrix-vector multiplication by
`linearToMatrix L`. -/
theorem ofE3_linear_apply (L : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    ofE3 (L x) = linearToMatrix L *ᵥ ofE3 x := by
  have h := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    L.toLinearMap x
  have hrepr : ∀ y : E3, ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.repr y) = ofE3 y := by
    intro y; ext i
    simp [EuclideanSpace.basisFun_repr]
  rw [← hrepr (L x), ← hrepr x]
  exact h.symm

/-- Determinant of `linearToMatrix L` equals `LinearMap.det L.toLinearMap`. -/
theorem det_linearToMatrix (L : E3 ≃ₗᵢ[ℝ] E3) :
    (linearToMatrix L).det = LinearMap.det L.toLinearMap := by
  rw [linearToMatrix_def, LinearMap.det_toMatrix]

/-- `linearToMatrix` maps every linear isometry of `E3` into `Matrix.orthogonalGroup (Fin 3) ℝ`. -/
theorem linearToMatrix_mem_orthogonalGroup (L : E3 ≃ₗᵢ[ℝ] E3) :
    linearToMatrix L ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have hinner : ⟪L (toE3 (Pi.single i 1)), L (toE3 (Pi.single j 1))⟫_ℝ =
      ⟪toE3 (Pi.single i 1), toE3 (Pi.single j 1)⟫_ℝ := L.inner_map_map _ _
  rw [inner_eq_dotProduct, inner_eq_dotProduct, ofE3_linear_apply, ofE3_linear_apply,
    ofE3_toE3, ofE3_toE3] at hinner
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, Matrix.one_apply, eq_comm] using hinner

/-- `linearToMatrix L` lies in `SO(3)` if and only if `LinearMap.det L.toLinearMap = 1`. -/
theorem linearToMatrix_mem_specialOrthogonalGroup_iff (L : E3 ≃ₗᵢ[ℝ] E3) :
    linearToMatrix L ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ↔
      LinearMap.det L.toLinearMap = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, det_linearToMatrix]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨linearToMatrix_mem_orthogonalGroup L, h⟩⟩

theorem linearToMatrix_one : linearToMatrix (LinearIsometryEquiv.refl ℝ E3) = 1 := by
  rw [linearToMatrix_def]
  exact LinearMap.toMatrix_id (v₁ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)

theorem linearToMatrix_trans (L₁ L₂ : E3 ≃ₗᵢ[ℝ] E3) :
    linearToMatrix (L₁.trans L₂) = linearToMatrix L₂ * linearToMatrix L₁ := by
  rw [linearToMatrix_def, linearToMatrix_def, linearToMatrix_def]
  exact LinearMap.toMatrix_comp _ _ _ L₂.toLinearMap L₁.toLinearMap

theorem linearToMatrix_symm (L : E3 ≃ₗᵢ[ℝ] E3) :
    linearToMatrix L.symm = (linearToMatrix L)ᵀ := by
  have hO : linearToMatrix L * (linearToMatrix L)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (linearToMatrix_mem_orthogonalGroup L)
  have hmul : linearToMatrix L.symm * linearToMatrix L = 1 := by
    rw [← linearToMatrix_trans]
    have h1 : L.trans L.symm = LinearIsometryEquiv.refl ℝ E3 :=
      LinearIsometryEquiv.ext fun x ↦ by simp
    rw [h1, linearToMatrix_one]
  calc
    linearToMatrix L.symm = linearToMatrix L.symm * 1 := (Matrix.mul_one _).symm
    _ = linearToMatrix L.symm * (linearToMatrix L * (linearToMatrix L)ᵀ) := by rw [hO]
    _ = (linearToMatrix L.symm * linearToMatrix L) * (linearToMatrix L)ᵀ :=
          (Matrix.mul_assoc _ _ _).symm
    _ = (linearToMatrix L)ᵀ := by rw [hmul, Matrix.one_mul]

/-- An orientation-preserving linear isometry of `E3` preserves `crossE`. -/
theorem linearIsometryEquiv_crossE {L : E3 ≃ₗᵢ[ℝ] E3}
    (hL : LinearMap.det L.toLinearMap = 1) (u v : E3) :
    L (crossE u v) = crossE (L u) (L v) := by
  apply ofE3.injective
  rw [ofE3_linear_apply, ofE3_crossE, ofE3_crossE, ofE3_linear_apply, ofE3_linear_apply]
  have hSO := (linearToMatrix_mem_specialOrthogonalGroup_iff L).mpr hL
  exact (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hSO (ofE3 u) (ofE3 v)).symm

/-- Linear isometry equivalence of `E3` induced by an orthogonal $3 \times 3$ matrix. -/
noncomputable def matrixToLinear (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (toE3.toLinearMap.comp ((Matrix.mulVecLin R).comp ofE3.toLinearMap))
    (toE3.toLinearMap.comp ((Matrix.mulVecLin Rᵀ).comp ofE3.toLinearMap))
    (by
      apply LinearMap.ext; intro x
      have hmul : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR
      apply ofE3.injective
      change R *ᵥ (Rᵀ *ᵥ ofE3 x) = ofE3 x
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])
    (by
      apply LinearMap.ext; intro x
      have hmul : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
      apply ofE3.injective
      change Rᵀ *ᵥ (R *ᵥ ofE3 x) = ofE3 x
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec])
  norm_map' x := by
    have hmul : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
    have hsq : ‖toE3 (R *ᵥ ofE3 x)‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_dotProduct_self, norm_sq_eq_dotProduct_self, ofE3_toE3,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hmul, Matrix.one_mulVec]
    have h1 : 0 ≤ ‖toE3 (R *ᵥ ofE3 x)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    change ‖toE3 (R *ᵥ ofE3 x)‖ = ‖x‖
    nlinarith

@[simp]
theorem ofE3_matrixToLinear (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : E3) :
    ofE3 (matrixToLinear R hR x) = R *ᵥ ofE3 x := rfl

@[simp]
theorem matrixToLinear_apply (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x : E3) :
    matrixToLinear R hR x = toE3 (R *ᵥ ofE3 x) := rfl

@[simp]
theorem linearToMatrix_matrixToLinear (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    linearToMatrix (matrixToLinear R hR) = R := by
  ext i j
  have h := congrFun (ofE3_linear_apply (matrixToLinear R hR) (toE3 (Pi.single j 1))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h.symm

theorem matrixToLinear_linearToMatrix (L : E3 ≃ₗᵢ[ℝ] E3) :
    matrixToLinear (linearToMatrix L) (linearToMatrix_mem_orthogonalGroup L) = L := by
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  rw [ofE3_matrixToLinear, ofE3_linear_apply]

theorem det_matrixToLinear (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    LinearMap.det (matrixToLinear R hR).toLinearMap = R.det := by
  rw [← det_linearToMatrix, linearToMatrix_matrixToLinear]

/-- Affine isometry `x ↦ matrixToLinear R x + δ` built from an orthogonal matrix and translation. -/
noncomputable def rigidOfMatrix (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (δ : E3) : E3 ≃ᵃⁱ[ℝ] E3 :=
  (matrixToLinear R hR).toAffineIsometryEquiv.trans (AffineIsometryEquiv.constVAdd ℝ E3 δ)

@[simp]
theorem rigidOfMatrix_apply (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (δ x : E3) :
    rigidOfMatrix R hR δ x = toE3 (R *ᵥ ofE3 x) + δ := by
  simp [rigidOfMatrix, add_comm]

theorem rigidOfMatrix_linear (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (δ : E3) :
    (rigidOfMatrix R hR δ).linearIsometryEquiv = matrixToLinear R hR := by
  apply LinearIsometryEquiv.ext; intro x
  have h : (rigidOfMatrix R hR δ) x - (rigidOfMatrix R hR δ) 0 =
      (rigidOfMatrix R hR δ).linearIsometryEquiv x := by
    have h0 := (rigidOfMatrix R hR δ).map_vsub x 0
    simpa [vsub_eq_sub] using h0.symm
  rw [← h, rigidOfMatrix_apply, rigidOfMatrix_apply, map_zero, Matrix.mulVec_zero, map_zero,
    zero_add, add_sub_cancel_right, matrixToLinear_apply]

theorem isProperRigidMotion_rigidOfMatrix (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (δ : E3) :
    IsProperRigidMotion (rigidOfMatrix R hR.1 δ) := by
  rw [isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry,
    rigidOfMatrix_linear]
  exact (det_matrixToLinear R hR.1).trans hR.2

/-- Every affine isometry of `E3` equals `rigidOfMatrix` of its linear matrix and `f 0`. -/
theorem eq_rigidOfMatrix (f : E3 ≃ᵃⁱ[ℝ] E3) :
    f = rigidOfMatrix (linearToMatrix f.linearIsometryEquiv)
      (linearToMatrix_mem_orthogonalGroup f.linearIsometryEquiv) (f 0) := by
  apply AffineIsometryEquiv.ext; intro x
  have hf : f x = f.linearIsometryEquiv x + f 0 := by
    have h := f.map_vadd (0 : E3) x
    simpa using h
  rw [hf, rigidOfMatrix_apply, ← ofE3_linear_apply, toE3_ofE3]

/-! ### 3. Translations and axis rotations -/

/-- Pure translation `x ↦ x + v` as an affine isometry equivalence of `E3`. -/
noncomputable def translation (v : E3) : E3 ≃ᵃⁱ[ℝ] E3 :=
  AffineIsometryEquiv.constVAdd ℝ E3 v

/-- Definitional unfolding of `translation`. -/
theorem translation_def (v : E3) : translation v = AffineIsometryEquiv.constVAdd ℝ E3 v := rfl

@[simp]
theorem translation_apply (v x : E3) : translation v x = x + v := by
  simp [translation_def, add_comm]

@[simp]
theorem translation_zero : translation 0 = 1 := by
  apply AffineIsometryEquiv.ext; intro x; simp

theorem translation_add (v₁ v₂ : E3) : translation (v₁ + v₂) = translation v₁ * translation v₂ := by
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, translation_apply]
  abel

theorem translation_comm (v₁ v₂ : E3) :
    translation v₁ * translation v₂ = translation v₂ * translation v₁ := by
  rw [← translation_add, add_comm, translation_add]

theorem translation_neg (v : E3) : translation (-v) = (translation v)⁻¹ := by
  apply AffineIsometryEquiv.ext; intro x
  have h : (translation v)⁻¹ x = x - v := by
    apply (translation v).injective
    simp
  rw [h, translation_apply, sub_eq_add_neg]

theorem isProperRigidMotion_translation (v : E3) : IsProperRigidMotion (translation v) := by
  rw [isProperRigidMotion_iff]
  have h : (translation v).linear.toLinearMap = LinearMap.id := by
    apply LinearMap.ext; intro x
    have h0 := (translation v).map_vsub x 0
    simpa [vsub_eq_sub, translation_apply] using h0
  rw [h, LinearMap.det_id]

/-- Rotation matrix `exp (θ • [u]×)` about axis `u` by angle `θ`. -/
noncomputable def rotMatrix (u : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u)

/-- Definitional unfolding of `rotMatrix`. -/
theorem rotMatrix_def (u : Fin 3 → ℝ) (θ : ℝ) :
    rotMatrix u θ = NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ u) := rfl

theorem rotMatrix_mem_SO3 (u : Fin 3 → ℝ) (θ : ℝ) :
    rotMatrix u θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup θ u

theorem rotMatrix_zero (u : Fin 3 → ℝ) : rotMatrix u 0 = 1 := by
  simp [rotMatrix_def]

theorem rotMatrix_add (u : Fin 3 → ℝ) (θ₁ θ₂ : ℝ) :
    rotMatrix u (θ₁ + θ₂) = rotMatrix u θ₁ * rotMatrix u θ₂ := by
  rw [rotMatrix_def, rotMatrix_def, rotMatrix_def, add_smul]
  have hcomm : Commute (θ₁ • TauCeti.crossProductMatrix ℝ u)
      (θ₂ • TauCeti.crossProductMatrix ℝ u) := by
    rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_comm]
  exact Matrix.exp_add_of_commute _ _ hcomm

theorem rotMatrix_neg (u : Fin 3 → ℝ) (θ : ℝ) : rotMatrix u (-θ) = (rotMatrix u θ)ᵀ := by
  have hO : rotMatrix u θ * (rotMatrix u θ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 (rotMatrix_mem_SO3 u θ).1
  have hmul : rotMatrix u (-θ) * rotMatrix u θ = 1 := by
    rw [← rotMatrix_add, neg_add_cancel, rotMatrix_zero]
  calc
    rotMatrix u (-θ) = rotMatrix u (-θ) * 1 := (Matrix.mul_one _).symm
    _ = rotMatrix u (-θ) * (rotMatrix u θ * (rotMatrix u θ)ᵀ) := by rw [hO]
    _ = (rotMatrix u (-θ) * rotMatrix u θ) * (rotMatrix u θ)ᵀ := (Matrix.mul_assoc _ _ _).symm
    _ = (rotMatrix u θ)ᵀ := by rw [hmul, Matrix.one_mul]

theorem rotMatrix_neg_axis (u : Fin 3 → ℝ) (θ : ℝ) : rotMatrix (-u) θ = rotMatrix u (-θ) := by
  simp [rotMatrix_def, map_neg, smul_neg, neg_smul]

/-- Rodrigues's rotation formula for `rotMatrix u θ *ᵥ v` when `u` is a unit vector. -/
theorem rotMatrix_mulVec_of_unit {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) (v : Fin 3 → ℝ) :
    rotMatrix u θ *ᵥ v =
      Real.cos θ • v + Real.sin θ • (u ⨯₃ v) + ((1 - Real.cos θ) * (u ⬝ᵥ v)) • u :=
  Matrix.exp_smul_crossProductMatrix_mulVec_of_unit hu θ v

theorem rotMatrix_add_two_pi {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    rotMatrix u (θ + 2 * Real.pi) = rotMatrix u θ := by
  rw [rotMatrix_def, rotMatrix_def,
    Matrix.exp_smul_crossProductMatrix_of_unit hu (θ + 2 * Real.pi),
    Matrix.exp_smul_crossProductMatrix_of_unit hu θ,
    Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem rotMatrix_two_pi_sub {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (θ : ℝ) :
    rotMatrix (-u) (2 * Real.pi - θ) = rotMatrix u θ := by
  rw [rotMatrix_neg_axis, neg_sub]
  have heq : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
  calc
    rotMatrix u (θ - 2 * Real.pi) = rotMatrix u (θ - 2 * Real.pi + 2 * Real.pi) :=
      (rotMatrix_add_two_pi hu (θ - 2 * Real.pi)).symm
    _ = rotMatrix u θ := by rw [heq]

/-- Linear rotation about axis `u` by angle `θ` as a linear isometry equivalence of `E3`. -/
noncomputable def rotLinear (u : E3) (θ : ℝ) : E3 ≃ₗᵢ[ℝ] E3 :=
  matrixToLinear (rotMatrix (ofE3 u) θ) (rotMatrix_mem_SO3 (ofE3 u) θ).1

/-- Definitional unfolding of `rotLinear`. -/
theorem rotLinear_def (u : E3) (θ : ℝ) :
    rotLinear u θ = matrixToLinear (rotMatrix (ofE3 u) θ) (rotMatrix_mem_SO3 (ofE3 u) θ).1 := rfl

theorem linearToMatrix_rotLinear (u : E3) (θ : ℝ) :
    linearToMatrix (rotLinear u θ) = rotMatrix (ofE3 u) θ :=
  linearToMatrix_matrixToLinear _ _

theorem det_rotLinear (u : E3) (θ : ℝ) : LinearMap.det (rotLinear u θ).toLinearMap = 1 := by
  rw [rotLinear_def, det_matrixToLinear]
  exact (rotMatrix_mem_SO3 (ofE3 u) θ).2

/-- Rodrigues's rotation formula on `E3` for unit axis `u`. -/
theorem rotLinear_apply {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) (x : E3) :
    rotLinear u θ x =
      Real.cos θ • x + Real.sin θ • crossE u x + ((1 - Real.cos θ) * ⟪u, x⟫_ℝ) • u := by
  apply ofE3.injective
  have hu' : ofE3 u ⬝ᵥ ofE3 u = 1 := norm_eq_one_iff_dotProduct_self.mp hu
  rw [rotLinear_def, ofE3_matrixToLinear, rotMatrix_mulVec_of_unit hu' θ (ofE3 x),
    inner_eq_dotProduct]
  simp [ofE3_crossE]

theorem rotLinear_zero (u : E3) : rotLinear u 0 = LinearIsometryEquiv.refl ℝ E3 := by
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  simp [rotLinear_def, rotMatrix_zero]

theorem rotLinear_add (u : E3) (θ₁ θ₂ : ℝ) :
    rotLinear u (θ₁ + θ₂) = (rotLinear u θ₂).trans (rotLinear u θ₁) := by
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  simp [rotLinear_def, rotMatrix_add, Matrix.mulVec_mulVec]

theorem rotLinear_neg_axis (u : E3) (θ : ℝ) : rotLinear (-u) θ = rotLinear u (-θ) := by
  apply LinearIsometryEquiv.ext; intro x
  apply ofE3.injective
  have h : ofE3 (-u) = -ofE3 u := map_neg ofE3 u
  simp [rotLinear_def, h, rotMatrix_neg_axis]

theorem rotLinear_self {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) : rotLinear u θ u = u := by
  rw [rotLinear_apply hu θ u, crossE_self, smul_zero, add_zero,
    real_inner_self_eq_norm_sq, hu]
  simp [sub_smul]

theorem rotLinear_inner_axis {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) (x : E3) :
    ⟪rotLinear u θ x, u⟫_ℝ = ⟪x, u⟫_ℝ := by
  have h := (rotLinear u θ).inner_map_map x u
  rw [rotLinear_self hu θ] at h
  exact h

/-- Affine rotation about the axis through `p₀` in direction `u` by angle `θ`. -/
noncomputable def axisRotation (p₀ u : E3) (θ : ℝ) : E3 ≃ᵃⁱ[ℝ] E3 :=
  (translation (-p₀)).trans ((rotLinear u θ).toAffineIsometryEquiv.trans (translation p₀))

/-- Definitional unfolding of `axisRotation`. -/
theorem axisRotation_def (p₀ u : E3) (θ : ℝ) :
    axisRotation p₀ u θ =
      (translation (-p₀)).trans ((rotLinear u θ).toAffineIsometryEquiv.trans (translation p₀)) :=
  rfl

@[simp]
theorem axisRotation_apply (p₀ u : E3) (θ : ℝ) (x : E3) :
    axisRotation p₀ u θ x = rotLinear u θ (x - p₀) + p₀ := by
  simp [axisRotation_def, sub_eq_add_neg]

theorem axisRotation_linear (p₀ u : E3) (θ : ℝ) :
    (axisRotation p₀ u θ).linearIsometryEquiv = rotLinear u θ := by
  apply LinearIsometryEquiv.ext; intro x
  have h := (axisRotation p₀ u θ).map_vsub x 0
  simp only [vsub_eq_sub, sub_zero, axisRotation_apply, zero_sub, map_sub, map_neg] at h
  rw [h]
  abel

theorem isProperRigidMotion_axisRotation (p₀ u : E3) (θ : ℝ) :
    IsProperRigidMotion (axisRotation p₀ u θ) := by
  rw [isProperRigidMotion_iff, AffineIsometryEquiv.linear_eq_linear_isometry, axisRotation_linear]
  exact det_rotLinear u θ

theorem axisRotation_zero (p₀ u : E3) : axisRotation p₀ u 0 = 1 := by
  apply AffineIsometryEquiv.ext; intro x
  simp [rotLinear_zero]

theorem axisRotation_add (p₀ u : E3) (θ₁ θ₂ : ℝ) :
    axisRotation p₀ u θ₁ * axisRotation p₀ u θ₂ = axisRotation p₀ u (θ₁ + θ₂) := by
  apply AffineIsometryEquiv.ext; intro x
  simp only [AffineIsometryEquiv.coe_mul, Function.comp_apply, axisRotation_apply,
    add_sub_cancel_right]
  rw [rotLinear_add]
  rfl

theorem axisRotation_neg_axis (p₀ u : E3) (θ : ℝ) :
    axisRotation p₀ (-u) θ = axisRotation p₀ u (-θ) := by
  apply AffineIsometryEquiv.ext; intro x
  simp [rotLinear_neg_axis]

theorem axisRotation_add_two_pi (p₀ : E3) {u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    axisRotation p₀ u (θ + 2 * Real.pi) = axisRotation p₀ u θ := by
  apply AffineIsometryEquiv.ext; intro x
  have hu' : ofE3 u ⬝ᵥ ofE3 u = 1 := norm_eq_one_iff_dotProduct_self.mp hu
  simp only [axisRotation_apply, rotLinear_def, matrixToLinear_apply,
    rotMatrix_add_two_pi hu' θ]

theorem axisRotation_fixes_line (p₀ : E3) {u : E3} (hu : ‖u‖ = 1) (θ s : ℝ) :
    axisRotation p₀ u θ (p₀ + s • u) = p₀ + s • u := by
  rw [axisRotation_apply, add_sub_cancel_left, map_smul, rotLinear_self hu θ, add_comm]

theorem axisRotation_shift_origin (p₀ : E3) {u : E3} (hu : ‖u‖ = 1) (θ s : ℝ) :
    axisRotation (p₀ + s • u) u θ = axisRotation p₀ u θ := by
  apply AffineIsometryEquiv.ext; intro x
  simp only [axisRotation_apply]
  have hsub : x - (p₀ + s • u) = (x - p₀) - s • u := by abel
  rw [hsub, map_sub, map_smul, rotLinear_self hu θ]
  abel

/-! ### 4. Rodrigues's rational rotation matrix `(M)` (Section 18.2) -/

/-- Rodrigues's three-parameter rational rotation matrix `(M)` in terms of `q = (m, n, p)`
(Section 18.2 of `RF.tex`):
`(1 + q²/4)⁻¹ ((1 - q²/4) I + (1/2) q qᵀ + [q]×)`. -/
noncomputable def rodriguesRationalMatrix (q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 + (q ⬝ᵥ q) / 4)⁻¹ •
    ((1 - (q ⬝ᵥ q) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (1 / 2 : ℝ) • Matrix.vecMulVec q q +
      TauCeti.crossProductMatrix ℝ q)

/-- Definitional unfolding of `rodriguesRationalMatrix`. -/
theorem rodriguesRationalMatrix_def (q : Fin 3 → ℝ) :
    rodriguesRationalMatrix q =
      (1 + (q ⬝ᵥ q) / 4)⁻¹ •
        ((1 - (q ⬝ᵥ q) / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (1 / 2 : ℝ) • Matrix.vecMulVec q q +
          TauCeti.crossProductMatrix ℝ q) := rfl

/-- Positivity of the Rodrigues denominator `1 + (q ⬝ᵥ q) / 4`. -/
theorem one_add_dotProduct_div_four_pos (q : Fin 3 → ℝ) : 0 < 1 + (q ⬝ᵥ q) / 4 := by
  have hnn : 0 ≤ q ⬝ᵥ q := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)]
  linarith

/-- Vector action of Rodrigues's rational matrix (`\eqref{rtorpr}` in Section 18.2). -/
theorem rodriguesRationalMatrix_mulVec (q r : Fin 3 → ℝ) :
    rodriguesRationalMatrix q *ᵥ r =
      (1 + (q ⬝ᵥ q) / 4)⁻¹ •
        ((1 - (q ⬝ᵥ q) / 4) • r + ((1 / 2 : ℝ) * (q ⬝ᵥ r)) • q + q ⨯₃ r) := by
  rw [rodriguesRationalMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    TauCeti.crossProductMatrix_mulVec]
  congr 2
  ext i
  simp [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Rodrigues's rational matrix equals the orthogonal Cayley transform of `-(1/2)[q]×`. -/
theorem rodriguesRationalMatrix_eq_orthCayley (q : Fin 3 → ℝ) :
    rodriguesRationalMatrix q =
      Matrix.orthCayley (-(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q) := by
  set A : Matrix (Fin 3) (Fin 3) ℝ := -(1 / 2 : ℝ) • TauCeti.crossProductMatrix ℝ q
  have hAskew : A ∈ skewAdjoint (Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.mem_skewAdjoint_matrix_iff]
    simp [A, Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix]
  have hU : IsUnit (1 + A) := Matrix.isUnit_one_add_of_mem_skewAdjoint hAskew
  have hmul : rodriguesRationalMatrix q * (1 + A) = 1 - A := by
    have hden : 1 + (q ⬝ᵥ q) / 4 ≠ 0 := ne_of_gt (one_add_dotProduct_div_four_pos q)
    ext i j
    simp only [rodriguesRationalMatrix_def, A, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      TauCeti.crossProductMatrix_apply, dotProduct, Fin.sum_univ_three, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hden] <;> ring
  rw [Matrix.orthCayley_def]
  calc
    rodriguesRationalMatrix q = rodriguesRationalMatrix q * ((1 + A) * (1 + A)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hU), Matrix.mul_one]
    _ = (rodriguesRationalMatrix q * (1 + A)) * (1 + A)⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = (1 - A) * (1 + A)⁻¹ := by rw [hmul]

/-- Rodrigues's rational matrix lies in `SO(3)` for every `q : Fin 3 → ℝ`. -/
theorem rodriguesRationalMatrix_mem_SO3 (q : Fin 3 → ℝ) :
    rodriguesRationalMatrix q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [rodriguesRationalMatrix_eq_orthCayley]
  apply Matrix.orthCayley_mem_specialOrthogonalGroup
  rw [Matrix.mem_skewAdjoint_matrix_iff]
  simp [Matrix.transpose_smul, TauCeti.transpose_crossProductMatrix]

/-- Trace of Rodrigues's rational matrix. -/
theorem rodriguesRationalMatrix_trace (q : Fin 3 → ℝ) :
    (rodriguesRationalMatrix q).trace = (3 - (q ⬝ᵥ q) / 4) / (1 + (q ⬝ᵥ q) / 4) := by
  have hden : 1 + (q ⬝ᵥ q) / 4 ≠ 0 := ne_of_gt (one_add_dotProduct_div_four_pos q)
  have htr_vv : (Matrix.vecMulVec q q).trace = q ⬝ᵥ q := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct]
  rw [rodriguesRationalMatrix_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_one, Matrix.trace_smul, htr_vv,
    Matrix.trace_crossProductMatrix]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, add_zero]
  field_simp [hden]
  ring

/-- Setting `q = (2 tan(θ/2)) • u` turns Rodrigues's rational matrix into `rotMatrix u θ`
(Section 18.2 `\eqref{trig1}`–`\eqref{RRot}`). -/
theorem rodriguesRationalMatrix_two_tan_half {u : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) {θ : ℝ}
    (hcos : Real.cos (θ / 2) ≠ 0) :
    rodriguesRationalMatrix ((2 * Real.tan (θ / 2)) • u) = rotMatrix u θ := by
  have hqdot : ((2 * Real.tan (θ / 2)) • u) ⬝ᵥ ((2 * Real.tan (θ / 2)) • u) =
      4 * Real.tan (θ / 2) ^ 2 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin 3, (2 * Real.tan (θ / 2) * u i) * (2 * Real.tan (θ / 2) * u i) =
        (4 * Real.tan (θ / 2) ^ 2) * (u ⬝ᵥ u) := by
      simp only [dotProduct, Fin.sum_univ_three]; ring
    rw [hsum, hu, mul_one]
  have hsec : 1 + Real.tan (θ / 2) ^ 2 = (Real.cos (θ / 2) ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    field_simp [hcos]
    linarith
  have hcos_eq : (1 - Real.tan (θ / 2) ^ 2) / (1 + Real.tan (θ / 2) ^ 2) = Real.cos θ := by
    rw [hsec, Real.tan_eq_sin_div_cos, div_pow]
    have h2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have htmp := Real.cos_two_mul' (θ / 2)
      rwa [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)] at htmp
    rw [h2]
    field_simp [hcos]
  have hsin_eq : 2 * Real.tan (θ / 2) / (1 + Real.tan (θ / 2) ^ 2) = Real.sin θ := by
    rw [hsec, Real.tan_eq_sin_div_cos]
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have htmp := Real.sin_two_mul (θ / 2)
      rwa [mul_div_cancel₀ θ (by norm_num : (2 : ℝ) ≠ 0)] at htmp
    rw [h2]
    field_simp [hcos]
  rw [rotMatrix_def, Matrix.exp_smul_crossProductMatrix_of_unit hu θ, Matrix.crossProductMatrix_sq,
    hu, one_smul, rodriguesRationalMatrix_def, hqdot]
  have h4 : 4 * Real.tan (θ / 2) ^ 2 / 4 = Real.tan (θ / 2) ^ 2 := by ring
  rw [h4]
  ext i j
  have hden : 1 + Real.tan (θ / 2) ^ 2 ≠ 0 := by positivity
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, map_smul, ← hcos_eq, ← hsin_eq]
  field_simp [hden]
  ring

/-! ### 5. Displacement, chord midpoint, and central axis -/

/-- Straight-line displacement vector `Δ(x) = f(x) - x` of a rigid motion. -/
def displacement (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : E3 := f x - x

/-- Definitional unfolding of `displacement`. -/
theorem displacement_def (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : displacement f x = f x - x := rfl

@[simp]
theorem displacement_apply (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : displacement f x = f x - x := rfl

/-- Midpoint `ω(x) = midpoint ℝ x (f x) = x + (1/2) • Δ(x)` of a point and its image. -/
noncomputable def dispMidpoint (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) : E3 := midpoint ℝ x (f x)

/-- Definitional unfolding of `dispMidpoint`. -/
theorem dispMidpoint_def (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) :
    dispMidpoint f x = midpoint ℝ x (f x) := rfl

theorem dispMidpoint_eq_add_half (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) :
    dispMidpoint f x = x + (1 / 2 : ℝ) • displacement f x := by
  rw [dispMidpoint_def, midpoint_eq_smul_add, displacement_apply, invOf_eq_inv]
  module

theorem image_eq_dispMidpoint_add_half (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) :
    f x = dispMidpoint f x + (1 / 2 : ℝ) • displacement f x := by
  rw [dispMidpoint_eq_add_half, displacement_apply]
  module

theorem self_eq_dispMidpoint_sub_half (f : E3 ≃ᵃⁱ[ℝ] E3) (x : E3) :
    x = dispMidpoint f x - (1 / 2 : ℝ) • displacement f x := by
  rw [dispMidpoint_eq_add_half, displacement_apply]
  module

/-- Point `x` lies on the central axis of `f` (direction `u`, absolute translation `t`) when
its displacement is purely `t • u`. -/
def IsCentralAxisPoint (f : E3 ≃ᵃⁱ[ℝ] E3) (u : E3) (t : ℝ) (x : E3) : Prop :=
  displacement f x = t • u

/-- Definitional unfolding of `IsCentralAxisPoint`. -/
theorem isCentralAxisPoint_def (f : E3 ≃ᵃⁱ[ℝ] E3) (u : E3) (t : ℝ) (x : E3) :
    IsCentralAxisPoint f u t x = (displacement f x = t • u) := rfl

@[simp]
theorem isCentralAxisPoint_iff {f : E3 ≃ᵃⁱ[ℝ] E3} {u : E3} {t : ℝ} {x : E3} :
    IsCentralAxisPoint f u t x ↔ displacement f x = t • u := Iff.rfl

end Papers.arxiv_2211_07787
