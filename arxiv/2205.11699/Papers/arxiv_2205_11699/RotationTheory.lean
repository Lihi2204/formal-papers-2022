module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jagadish Bapanapally and Ruben Gamboa, "A Free Group of Rotations of Rank 2", arXiv:2205.11699
(EPTCS 359, 2022, pp. 76-82; DOI: 10.4204/EPTCS.359.8), https://arxiv.org/abs/2205.11699.
Original paper copyright (c) 2022 J. Bapanapally and R. Gamboa, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2205_11699.RotationMatrices
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Three-Dimensional Rotation Matrix Theory

This module formalizes Section 4 of Bapanapally and Gamboa, *A Free Group of Rotations of Rank 2*
(`arXiv:2205.11699`, EPTCS 359, 2022, pp. 76–82), establishing the general `3 × 3` real matrix
algebra identities, the rotation matrix predicate `r3-rotationp`
(`Papers.arxiv_2205_11699.IsRotationMatrix`), its equivalence with membership in
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, base-case rotation matrices, closure under
multiplication, inversion, and transposition, preservation of dot products and Euclidean distances,
and the canonical linear isometric action `Papers.arxiv_2205_11699.so3LinearIsometryEquiv` on
`EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `Papers.arxiv_2205_11699.mul_inv_of_det_ne_zero`,
  `Papers.arxiv_2205_11699.inv_mul_of_det_ne_zero`,
  `Papers.arxiv_2205_11699.mul_inv_rev_of_det_ne_zero`: general `3 × 3` real matrix inverse
  identities for matrices with nonzero determinant (complementing Mathlib's `Matrix.transpose_mul`,
  `Matrix.det_mul`, `Matrix.mul_one`, and `Matrix.one_mul`).
* `Papers.arxiv_2205_11699.IsRotationMatrix`: the source characterization `M⁻¹ = Mᵀ ∧ M.det = 1`
  (`r3-rotationp`) of `3 × 3` real rotation matrices, with projections (`det_eq_one`,
  `inv_eq_transpose`, `det_ne_zero`, `isUnit_det`, `mul_inv`, `inv_mul`, `mul_transpose`,
  `transpose_mul_self`, `mul_inv_rev`).
* `Papers.arxiv_2205_11699.isRotationMatrix_iff_mem_specialOrthogonalGroup`: equivalence between
  `IsRotationMatrix M` and `M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ`.
* `Papers.arxiv_2205_11699.isRotationMatrix_one`,
  `Papers.arxiv_2205_11699.isRotationMatrix_rotA`,
  `Papers.arxiv_2205_11699.isRotationMatrix_rotAInv`,
  `Papers.arxiv_2205_11699.isRotationMatrix_rotB`,
  `Papers.arxiv_2205_11699.isRotationMatrix_rotBInv`,
  `Papers.arxiv_2205_11699.isRotationMatrix_letterMatrix`,
  `Papers.arxiv_2205_11699.isRotationMatrix_coe_so3`: base-case rotation matrices.
* `Papers.arxiv_2205_11699.IsRotationMatrix.mul`,
  `Papers.arxiv_2205_11699.IsRotationMatrix.inv`,
  `Papers.arxiv_2205_11699.IsRotationMatrix.transpose`: closure under multiplication, inversion,
  and transposition.
* `Papers.arxiv_2205_11699.IsRotationMatrix.dotProduct_mulVec_self`,
  `Papers.arxiv_2205_11699.IsRotationMatrix.dotProduct_mulVec`,
  `Papers.arxiv_2205_11699.IsRotationMatrix.sum_sq_mulVec`,
  `Papers.arxiv_2205_11699.IsRotationMatrix.sum_sq_sub_mulVec`: preservation of dot products,
  squared norms, and squared Euclidean distances in `ℝ³`.
* `Papers.arxiv_2205_11699.so3LinearIsometryEquiv`: canonical action of
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ` on `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Transpose of a product `(A × B)^T = B^T × A^T` (Section 4, line 347): `Matrix.transpose_mul`.
* Rotation predicate `r3-rotationp` (Section 4, lines 353–361): `IsRotationMatrix`,
  `isRotationMatrix_iff_mem_specialOrthogonalGroup`.
* Base-case rotation matrices `I, A⁺, A⁻, B⁺, B⁻` (Section 4, line 369):
  `isRotationMatrix_one`, `isRotationMatrix_rotA`, `isRotationMatrix_rotAInv`,
  `isRotationMatrix_rotB`, `isRotationMatrix_rotBInv`, `isRotationMatrix_letterMatrix`.
* General `3 × 3` matrix algebra bullets (Section 4, lines 376–396): closure of `Matrix (Fin 3)
  (Fin 3) ℝ` under multiplication, `Matrix.det_mul`, `Matrix.mul_one` / `Matrix.one_mul`,
  `mul_inv_of_det_ne_zero`, `inv_mul_of_det_ne_zero`, `mul_inv_rev_of_det_ne_zero`.
* Rotation closure bullets (Section 4, lines 397–403): `IsRotationMatrix.mul`,
  `IsRotationMatrix.inv`, `IsRotationMatrix.transpose`.
* Norm and distance preservation (Section 4, lines 404–416):
  `IsRotationMatrix.dotProduct_mulVec_self`, `IsRotationMatrix.dotProduct_mulVec`,
  `IsRotationMatrix.sum_sq_mulVec`, `IsRotationMatrix.sum_sq_sub_mulVec`,
  `so3LinearIsometryEquiv`, `norm_so3LinearIsometryEquiv`, `dist_so3LinearIsometryEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11699

open Matrix

/-! ### General `3 × 3` real matrix algebra lemmas -/

/-- Right inverse identity `M * M⁻¹ = 1` for a `3 × 3` real matrix with nonzero determinant. -/
theorem mul_inv_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) :
    M * M⁻¹ = 1 :=
  mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)

/-- Left inverse identity `M⁻¹ * M = 1` for a `3 × 3` real matrix with nonzero determinant. -/
theorem inv_mul_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0) :
    M⁻¹ * M = 1 :=
  nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)

/-- Reverse-order inverse `(M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹` for `3 × 3` real matrices with nonzero
determinants. -/
theorem mul_inv_rev_of_det_ne_zero {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (h₁ : M₁.det ≠ 0) (h₂ : M₂.det ≠ 0) :
    (M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹ :=
  inv_eq_right_inv <| by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₂, mul_inv_of_det_ne_zero h₂, Matrix.one_mul,
      mul_inv_of_det_ne_zero h₁]

/-! ### Characterization and properties of `3 × 3` rotation matrices -/

/-- A `3 × 3` real matrix `M` is a rotation matrix (`r3-rotationp` in the source paper) if its
matrix inverse equals its transpose (`M⁻¹ = Mᵀ`) and its determinant equals `1` (`M.det = 1`). -/
def IsRotationMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M⁻¹ = Mᵀ ∧ M.det = 1

theorem isRotationMatrix_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    IsRotationMatrix M = (M⁻¹ = Mᵀ ∧ M.det = 1) := by
  rfl

@[simp, grind =]
theorem isRotationMatrix_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsRotationMatrix M ↔ M⁻¹ = Mᵀ ∧ M.det = 1 := by
  rfl

/-- Every rotation matrix has determinant `1`. -/
theorem IsRotationMatrix.det_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    M.det = 1 :=
  (isRotationMatrix_iff.mp hM).2

/-- Every rotation matrix has nonsingular inverse equal to its transpose. -/
theorem IsRotationMatrix.inv_eq_transpose {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRotationMatrix M) : M⁻¹ = Mᵀ :=
  (isRotationMatrix_iff.mp hM).1

/-- Every rotation matrix has nonzero determinant. -/
theorem IsRotationMatrix.det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    M.det ≠ 0 := by
  rw [hM.det_eq_one]
  exact one_ne_zero

/-- Every rotation matrix has unit determinant. -/
theorem IsRotationMatrix.isUnit_det {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    IsUnit M.det := by
  rw [hM.det_eq_one]
  exact isUnit_one

/-- Right inverse identity `M * M⁻¹ = 1` for a rotation matrix `M`. -/
theorem IsRotationMatrix.mul_inv {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    M * M⁻¹ = 1 :=
  mul_inv_of_det_ne_zero hM.det_ne_zero

/-- Left inverse identity `M⁻¹ * M = 1` for a rotation matrix `M`. -/
theorem IsRotationMatrix.inv_mul {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    M⁻¹ * M = 1 :=
  inv_mul_of_det_ne_zero hM.det_ne_zero

/-- Right orthogonality identity `M * Mᵀ = 1` for a rotation matrix `M`. -/
theorem IsRotationMatrix.mul_transpose {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    M * Mᵀ = 1 := by
  rw [← hM.inv_eq_transpose]
  exact hM.mul_inv

/-- Left orthogonality identity `Mᵀ * M = 1` for a rotation matrix `M`. -/
theorem IsRotationMatrix.transpose_mul_self {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRotationMatrix M) : Mᵀ * M = 1 := by
  rw [← hM.inv_eq_transpose]
  exact hM.inv_mul

/-- Reverse-order inverse `(M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹` for rotation matrices `M₁` and `M₂`. -/
theorem IsRotationMatrix.mul_inv_rev {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsRotationMatrix M₁) (hM₂ : IsRotationMatrix M₂) :
    (M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹ :=
  mul_inv_rev_of_det_ne_zero hM₁.det_ne_zero hM₂.det_ne_zero

/-- Equivalence between `IsRotationMatrix M` (`M⁻¹ = Mᵀ ∧ M.det = 1`) and membership in
Mathlib's `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem isRotationMatrix_iff_mem_specialOrthogonalGroup {M : Matrix (Fin 3) (Fin 3) ℝ} :
    IsRotationMatrix M ↔ M ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [isRotationMatrix_iff, mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨fun ⟨hinv, hdet⟩ ↦ ⟨?_, hdet⟩, fun ⟨horth, hdet⟩ ↦ ⟨inv_eq_right_inv horth, hdet⟩⟩
  have hu : IsUnit M.det := hdet ▸ isUnit_one
  rw [← hinv]
  exact mul_nonsing_inv M hu

/-! ### Base cases and closure properties -/

/-- The `3 × 3` identity matrix is a rotation matrix. -/
theorem isRotationMatrix_one : IsRotationMatrix 1 := by
  rw [isRotationMatrix_iff_mem_specialOrthogonalGroup]
  exact Submonoid.one_mem _

/-- The generator matrix `rotA` (`A⁺`) is a rotation matrix. -/
theorem isRotationMatrix_rotA : IsRotationMatrix rotA :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr rotA_mem_specialOrthogonalGroup

/-- The generator matrix `rotAInv` (`A⁻`) is a rotation matrix. -/
theorem isRotationMatrix_rotAInv : IsRotationMatrix rotAInv :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr rotAInv_mem_specialOrthogonalGroup

/-- The generator matrix `rotB` (`B⁺`) is a rotation matrix. -/
theorem isRotationMatrix_rotB : IsRotationMatrix rotB :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr rotB_mem_specialOrthogonalGroup

/-- The generator matrix `rotBInv` (`B⁻`) is a rotation matrix. -/
theorem isRotationMatrix_rotBInv : IsRotationMatrix rotBInv :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr rotBInv_mem_specialOrthogonalGroup

/-- Every signed generator matrix `letterMatrix c` is a rotation matrix. -/
theorem isRotationMatrix_letterMatrix (c : Fin 2 × Bool) :
    IsRotationMatrix (letterMatrix c) :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr (letterMatrix_mem_specialOrthogonalGroup c)

/-- Every matrix in `Matrix.specialOrthogonalGroup (Fin 3) ℝ` satisfies `IsRotationMatrix`. -/
theorem isRotationMatrix_coe_so3 (R : specialOrthogonalGroup (Fin 3) ℝ) :
    IsRotationMatrix (R : Matrix (Fin 3) (Fin 3) ℝ) :=
  isRotationMatrix_iff_mem_specialOrthogonalGroup.mpr R.2

/-- The product of two `3 × 3` rotation matrices is a rotation matrix:
`(M₁ * M₂)⁻¹ = M₂⁻¹ * M₁⁻¹ = M₂ᵀ * M₁ᵀ = (M₁ * M₂)ᵀ` and `(M₁ * M₂).det = 1`. -/
theorem IsRotationMatrix.mul {M₁ M₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hM₁ : IsRotationMatrix M₁) (hM₂ : IsRotationMatrix M₂) :
    IsRotationMatrix (M₁ * M₂) := by
  rw [isRotationMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [hM₁.mul_inv_rev hM₂, hM₁.inv_eq_transpose, hM₂.inv_eq_transpose, Matrix.transpose_mul]
  · rw [det_mul, hM₁.det_eq_one, hM₂.det_eq_one, mul_one]

/-- The matrix inverse of a `3 × 3` rotation matrix is a rotation matrix. -/
theorem IsRotationMatrix.inv {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    IsRotationMatrix M⁻¹ := by
  rw [isRotationMatrix_iff]
  refine ⟨?_, ?_⟩
  · rw [nonsing_inv_nonsing_inv M hM.isUnit_det, hM.inv_eq_transpose, transpose_transpose]
  · rw [hM.inv_eq_transpose, det_transpose, hM.det_eq_one]

/-- The transpose of a `3 × 3` rotation matrix is a rotation matrix. -/
theorem IsRotationMatrix.transpose {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : IsRotationMatrix M) :
    IsRotationMatrix Mᵀ := by
  rw [← hM.inv_eq_transpose]
  exact hM.inv

/-! ### Preservation of dot products, squared coordinate sums, and Euclidean distances -/

/-- A `3 × 3` rotation matrix `R` preserves the self dot product `(R *ᵥ p) ⬝ᵥ (R *ᵥ p) = p ⬝ᵥ p`,
derived via the transpose-inverse chain
`p ⬝ᵥ p = p ⬝ᵥ ((R⁻¹ * R) *ᵥ p) = p ⬝ᵥ ((Rᵀ * R) *ᵥ p) = (R *ᵥ p) ⬝ᵥ (R *ᵥ p)`. -/
theorem IsRotationMatrix.dotProduct_mulVec_self {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsRotationMatrix R) (p : Fin 3 → ℝ) :
    (R *ᵥ p) ⬝ᵥ (R *ᵥ p) = p ⬝ᵥ p := by
  symm
  calc
    p ⬝ᵥ p = p ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ p) := by rw [one_mulVec]
    _ = p ⬝ᵥ ((R⁻¹ * R) *ᵥ p) := by rw [hR.inv_mul]
    _ = p ⬝ᵥ ((Rᵀ * R) *ᵥ p) := by rw [hR.inv_eq_transpose]
    _ = p ⬝ᵥ (Rᵀ *ᵥ (R *ᵥ p)) := by rw [mulVec_mulVec]
    _ = (p ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ p) := by rw [dotProduct_mulVec]
    _ = (R *ᵥ p) ⬝ᵥ (R *ᵥ p) := by rw [vecMul_transpose]

/-- A `3 × 3` rotation matrix `R` preserves the dot product of any two vectors in `ℝ³`. -/
theorem IsRotationMatrix.dotProduct_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsRotationMatrix R) (p q : Fin 3 → ℝ) :
    (R *ᵥ p) ⬝ᵥ (R *ᵥ q) = p ⬝ᵥ q := by
  have horth : R ∈ orthogonalGroup (Fin 3) ℝ :=
    (mem_specialOrthogonalGroup_iff.mp
      (isRotationMatrix_iff_mem_specialOrthogonalGroup.mp hR)).1
  exact (mem_orthogonalGroup_iff_dotProduct_mulVec.mp horth) p q

/-- A `3 × 3` rotation matrix `R` preserves the sum of squared coordinates:
`(R *ᵥ p) 0 ^ 2 + (R *ᵥ p) 1 ^ 2 + (R *ᵥ p) 2 ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2`. -/
theorem IsRotationMatrix.sum_sq_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsRotationMatrix R) (p : Fin 3 → ℝ) :
    (R *ᵥ p) 0 ^ 2 + (R *ᵥ p) 1 ^ 2 + (R *ᵥ p) 2 ^ 2 =
      p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  have hdot := hR.dotProduct_mulVec_self p
  simpa only [dotProduct, Fin.sum_univ_three, sq, add_assoc] using hdot

/-- A `3 × 3` rotation matrix `R` preserves squared Euclidean distances between points in `ℝ³`:
`((R *ᵥ p) 0 - (R *ᵥ q) 0) ^ 2 + ... = (p 0 - q 0) ^ 2 + ...`. -/
theorem IsRotationMatrix.sum_sq_sub_mulVec {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : IsRotationMatrix R) (p q : Fin 3 → ℝ) :
    ((R *ᵥ p) 0 - (R *ᵥ q) 0) ^ 2 + ((R *ᵥ p) 1 - (R *ᵥ q) 1) ^ 2 +
        ((R *ᵥ p) 2 - (R *ᵥ q) 2) ^ 2 =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 := by
  have hdiff := hR.sum_sq_mulVec (p - q)
  simpa only [Matrix.mulVec_sub, Pi.sub_apply] using hdiff

/-! ### Canonical linear isometric action of `SO(3)` on `EuclideanSpace ℝ (Fin 3)` -/

/-- Every element `R : Matrix.specialOrthogonalGroup (Fin 3) ℝ` acts on
`EuclideanSpace ℝ (Fin 3)` as a linear isometric equivalence `v ↦ toLp 2 (R.1 *ᵥ v.ofLp)`. -/
noncomputable def so3LinearIsometryEquiv (R : specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toLinearEquiv :=
    { toFun := fun v ↦ WithLp.toLp 2 (R.1 *ᵥ v.ofLp)
      map_add' := fun x y ↦ by
        ext i
        simp [mulVec_add]
      map_smul' := fun c x ↦ by
        ext i
        simp [mulVec_smul]
      invFun := fun v ↦ WithLp.toLp 2 ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ v.ofLp)
      left_inv := fun v ↦ by
        ext i
        change (((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ (R.1 *ᵥ v.ofLp)) i) = v.ofLp i
        rw [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]
      right_inv := fun v ↦ by
        ext i
        change ((R.1 *ᵥ ((R⁻¹ : specialOrthogonalGroup (Fin 3) ℝ).1 *ᵥ v.ofLp)) i) = v.ofLp i
        rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec] }
  norm_map' v := by
    have hR : IsRotationMatrix R.1 := isRotationMatrix_coe_so3 R
    have hsq : ‖WithLp.toLp 2 (R.1 *ᵥ v.ofLp)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three]
      simpa only [add_assoc] using hR.sum_sq_mulVec v.ofLp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem so3LinearIsometryEquiv_def (R : specialOrthogonalGroup (Fin 3) ℝ) :
    (so3LinearIsometryEquiv R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
      fun v ↦ WithLp.toLp 2 (R.1 *ᵥ v.ofLp) := by
  rfl

@[simp, grind =]
theorem ofLp_so3LinearIsometryEquiv_apply (R : specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (so3LinearIsometryEquiv R v).ofLp = R.1 *ᵥ v.ofLp := by
  rfl

@[simp, grind =]
theorem so3LinearIsometryEquiv_apply (R : specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    so3LinearIsometryEquiv R v i = (R.1 *ᵥ v.ofLp) i := by
  rfl

theorem so3LinearIsometryEquiv_toLp (R : specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    so3LinearIsometryEquiv R (WithLp.toLp 2 p) = WithLp.toLp 2 (R.1 *ᵥ p) := by
  rfl

@[simp, grind =]
theorem so3LinearIsometryEquiv_symm (R : specialOrthogonalGroup (Fin 3) ℝ) :
    (so3LinearIsometryEquiv R).symm = so3LinearIsometryEquiv R⁻¹ := by
  rfl

/-- The `SO(3)` action on `EuclideanSpace ℝ (Fin 3)` preserves norms. -/
theorem norm_so3LinearIsometryEquiv (R : specialOrthogonalGroup (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖so3LinearIsometryEquiv R v‖ = ‖v‖ :=
  (so3LinearIsometryEquiv R).norm_map v

/-- The `SO(3)` action on `EuclideanSpace ℝ (Fin 3)` preserves Euclidean distances. -/
theorem dist_so3LinearIsometryEquiv (R : specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (so3LinearIsometryEquiv R x) (so3LinearIsometryEquiv R y) = dist x y :=
  (so3LinearIsometryEquiv R).isometry.dist_eq x y

/-- The identity element of `SO(3)` acts as the identity `LinearIsometryEquiv` on
`EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem so3LinearIsometryEquiv_one :
    so3LinearIsometryEquiv 1 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v i
  simp

/-- Multiplication in `SO(3)` corresponds to composition (`*`, i.e., `e₂.trans e₁`) of
`LinearIsometryEquiv`s on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem so3LinearIsometryEquiv_mul (R₁ R₂ : specialOrthogonalGroup (Fin 3) ℝ) :
    so3LinearIsometryEquiv (R₁ * R₂) =
      so3LinearIsometryEquiv R₁ * so3LinearIsometryEquiv R₂ := by
  ext v i
  have hrhs :
      (so3LinearIsometryEquiv R₁ * so3LinearIsometryEquiv R₂) v =
        so3LinearIsometryEquiv R₁ (so3LinearIsometryEquiv R₂ v) :=
    rfl
  rw [hrhs, so3LinearIsometryEquiv_apply, so3LinearIsometryEquiv_apply,
    ofLp_so3LinearIsometryEquiv_apply, Submonoid.coe_mul, mulVec_mulVec]

end Papers.arxiv_2205_11699
