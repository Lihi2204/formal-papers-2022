module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jagadish Bapanapally and Ruben Gamboa, "A Free Group of Rotations of Rank 2", arXiv:2205.11699
(EPTCS 359, 2022, pp. 76-82; DOI: 10.4204/EPTCS.359.8), https://arxiv.org/abs/2205.11699.
Original paper copyright (c) 2022 J. Bapanapally and R. Gamboa, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt

/-!
# Three-Dimensional Rotation Generator Matrices

This module formalizes the four three-dimensional rotation generator matrices `A⁺`, `A⁻`, `B⁺`,
`B⁻` from Bapanapally and Gamboa, *A Free Group of Rotations of Rank
2* (`arXiv:2205.11699`, EPTCS 359, 2022, pp. 76–82).

We define the explicit `3 × 3` real matrices `Papers.arxiv_2205_11699.rotA`,
`Papers.arxiv_2205_11699.rotAInv`, `Papers.arxiv_2205_11699.rotB`, and
`Papers.arxiv_2205_11699.rotBInv`, assemble them into the signed generator assignment
`Papers.arxiv_2205_11699.letterMatrix` on `Fin 2 × Bool`, verify their entrywise evaluation,
transpose, inverse-product, determinant, matrix-inverse, and non-identity properties, and bundle
them as elements `Papers.arxiv_2205_11699.rotASO3`, `Papers.arxiv_2205_11699.rotAInvSO3`,
`Papers.arxiv_2205_11699.rotBSO3`, `Papers.arxiv_2205_11699.rotBInvSO3`, and
`Papers.arxiv_2205_11699.letterSO3` in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. The Section 4
`3 × 3` rotation matrix theory (`IsRotationMatrix` and `so3LinearIsometryEquiv`) is formalized in
the sibling module `Papers.arxiv_2205_11699.RotationTheory`.

## Main declarations

* `Papers.arxiv_2205_11699.rotA`, `Papers.arxiv_2205_11699.rotAInv`,
  `Papers.arxiv_2205_11699.rotB`, `Papers.arxiv_2205_11699.rotBInv`: the four `3 × 3` real
  generator matrices `A⁺`, `A⁻`, `B⁺`, `B⁻`, with `_def`, `_apply`, entrywise evaluation lemmas,
  and non-identity witnesses `rotA_ne_one`, `rotB_ne_one`.
* `Papers.arxiv_2205_11699.letterMatrix`: assignment mapping signed generators `Fin 2 × Bool`
  to `rotA`, `rotAInv`, `rotB`, `rotBInv`.
* `Papers.arxiv_2205_11699.rotA_transpose`, `Papers.arxiv_2205_11699.rotA_mul_rotAInv`,
  `Papers.arxiv_2205_11699.det_rotA`, `Papers.arxiv_2205_11699.rotA_inv` (and counterparts for
  `rotAInv`, `rotB`, `rotBInv`, and `letterMatrix`): transpose, inverse-product, determinant, and
  matrix-inverse identities.
* `Papers.arxiv_2205_11699.rotASO3`, `Papers.arxiv_2205_11699.rotAInvSO3`,
  `Papers.arxiv_2205_11699.rotBSO3`, `Papers.arxiv_2205_11699.rotBInvSO3`,
  `Papers.arxiv_2205_11699.letterSO3`: bundled elements in
  `Matrix.specialOrthogonalGroup (Fin 3) ℝ` and their group inverse identities.

## Source correspondence

* Generator matrices `A⁺, A⁻, B⁺, B⁻` and letter assignment (`\label{section:free-group}`,
  lines 269–282): `Papers.arxiv_2205_11699.rotA`, `Papers.arxiv_2205_11699.rotAInv`,
  `Papers.arxiv_2205_11699.rotB`, `Papers.arxiv_2205_11699.rotBInv`,
  `Papers.arxiv_2205_11699.letterMatrix`, `Papers.arxiv_2205_11699.rotASO3`,
  `Papers.arxiv_2205_11699.rotAInvSO3`, `Papers.arxiv_2205_11699.rotBSO3`,
  `Papers.arxiv_2205_11699.rotBInvSO3`, `Papers.arxiv_2205_11699.letterSO3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_11699

open Matrix

/-! ### Three-dimensional generator matrices `A⁺`, `A⁻`, `B⁺`, `B⁻` -/

/-- The `3 × 3` real rotation matrix `A⁺` around the first coordinate axis with cosine `1 / 3` and
sine `2 * √2 / 3`:
`[[1, 0, 0], [0, 1/3, -2√2/3], [0, 2√2/3, 1/3]]`. -/
noncomputable def rotA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => -(2 * Real.sqrt 2 / 3)
    | 2, 0 => 0 | 2, 1 => 2 * Real.sqrt 2 / 3 | 2, 2 => 1 / 3

theorem rotA_def : rotA = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => -(2 * Real.sqrt 2 / 3)
    | 2, 0 => 0 | 2, 1 => 2 * Real.sqrt 2 / 3 | 2, 2 => 1 / 3 := by
  rfl

/-- The `3 × 3` real rotation matrix `A⁻` inverse to `rotA`:
`[[1, 0, 0], [0, 1/3, 2√2/3], [0, -2√2/3, 1/3]]`. -/
noncomputable def rotAInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 * Real.sqrt 2 / 3
    | 2, 0 => 0 | 2, 1 => -(2 * Real.sqrt 2 / 3) | 2, 2 => 1 / 3

theorem rotAInv_def : rotAInv = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 * Real.sqrt 2 / 3
    | 2, 0 => 0 | 2, 1 => -(2 * Real.sqrt 2 / 3) | 2, 2 => 1 / 3 := by
  rfl

/-- The `3 × 3` real rotation matrix `B⁺` around the third coordinate axis with cosine `1 / 3` and
sine `2 * √2 / 3`:
`[[1/3, -2√2/3, 0], [2√2/3, 1/3, 0], [0, 0, 1]]`. -/
noncomputable def rotB : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => -(2 * Real.sqrt 2 / 3) | 0, 2 => 0
    | 1, 0 => 2 * Real.sqrt 2 / 3 | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

theorem rotB_def : rotB = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => -(2 * Real.sqrt 2 / 3) | 0, 2 => 0
    | 1, 0 => 2 * Real.sqrt 2 / 3 | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

/-- The `3 × 3` real rotation matrix `B⁻` inverse to `rotB`:
`[[1/3, 2√2/3, 0], [-2√2/3, 1/3, 0], [0, 0, 1]]`. -/
noncomputable def rotBInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => 2 * Real.sqrt 2 / 3 | 0, 2 => 0
    | 1, 0 => -(2 * Real.sqrt 2 / 3) | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1

theorem rotBInv_def : rotBInv = Matrix.of fun (i j : Fin 3) ↦ match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => 2 * Real.sqrt 2 / 3 | 0, 2 => 0
    | 1, 0 => -(2 * Real.sqrt 2 / 3) | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

/-- The generator matrix `rotA` (`A⁺`) is not the `3 × 3` identity matrix. -/
theorem rotA_ne_one : rotA ≠ 1 := by
  intro h
  have h11 : rotA 1 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 1 := congrFun (congrFun h 1) 1
  norm_num [rotA] at h11

/-- The generator matrix `rotB` (`B⁺`) is not the `3 × 3` identity matrix. -/
theorem rotB_ne_one : rotB ≠ 1 := by
  intro h
  have h00 : rotB 0 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 0 := congrFun (congrFun h 0) 0
  norm_num [rotB] at h00

/-! ### Entrywise evaluation lemmas -/

@[simp, grind =] theorem rotA_apply_0_0 : rotA 0 0 = 1 := by rfl
@[simp, grind =] theorem rotA_apply_0_1 : rotA 0 1 = 0 := by rfl
@[simp, grind =] theorem rotA_apply_0_2 : rotA 0 2 = 0 := by rfl
@[simp, grind =] theorem rotA_apply_1_0 : rotA 1 0 = 0 := by rfl
@[simp, grind =] theorem rotA_apply_1_1 : rotA 1 1 = 1 / 3 := by rfl
@[simp, grind =] theorem rotA_apply_1_2 : rotA 1 2 = -(2 * Real.sqrt 2 / 3) := by rfl
@[simp, grind =] theorem rotA_apply_2_0 : rotA 2 0 = 0 := by rfl
@[simp, grind =] theorem rotA_apply_2_1 : rotA 2 1 = 2 * Real.sqrt 2 / 3 := by rfl
@[simp, grind =] theorem rotA_apply_2_2 : rotA 2 2 = 1 / 3 := by rfl

theorem rotA_apply (i j : Fin 3) : rotA i j = match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => -(2 * Real.sqrt 2 / 3)
    | 2, 0 => 0 | 2, 1 => 2 * Real.sqrt 2 / 3 | 2, 2 => 1 / 3 := by
  rfl

@[simp, grind =] theorem rotAInv_apply_0_0 : rotAInv 0 0 = 1 := by rfl
@[simp, grind =] theorem rotAInv_apply_0_1 : rotAInv 0 1 = 0 := by rfl
@[simp, grind =] theorem rotAInv_apply_0_2 : rotAInv 0 2 = 0 := by rfl
@[simp, grind =] theorem rotAInv_apply_1_0 : rotAInv 1 0 = 0 := by rfl
@[simp, grind =] theorem rotAInv_apply_1_1 : rotAInv 1 1 = 1 / 3 := by rfl
@[simp, grind =] theorem rotAInv_apply_1_2 : rotAInv 1 2 = 2 * Real.sqrt 2 / 3 := by rfl
@[simp, grind =] theorem rotAInv_apply_2_0 : rotAInv 2 0 = 0 := by rfl
@[simp, grind =] theorem rotAInv_apply_2_1 : rotAInv 2 1 = -(2 * Real.sqrt 2 / 3) := by rfl
@[simp, grind =] theorem rotAInv_apply_2_2 : rotAInv 2 2 = 1 / 3 := by rfl

theorem rotAInv_apply (i j : Fin 3) : rotAInv i j = match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 / 3 | 1, 2 => 2 * Real.sqrt 2 / 3
    | 2, 0 => 0 | 2, 1 => -(2 * Real.sqrt 2 / 3) | 2, 2 => 1 / 3 := by
  rfl

@[simp, grind =] theorem rotB_apply_0_0 : rotB 0 0 = 1 / 3 := by rfl
@[simp, grind =] theorem rotB_apply_0_1 : rotB 0 1 = -(2 * Real.sqrt 2 / 3) := by rfl
@[simp, grind =] theorem rotB_apply_0_2 : rotB 0 2 = 0 := by rfl
@[simp, grind =] theorem rotB_apply_1_0 : rotB 1 0 = 2 * Real.sqrt 2 / 3 := by rfl
@[simp, grind =] theorem rotB_apply_1_1 : rotB 1 1 = 1 / 3 := by rfl
@[simp, grind =] theorem rotB_apply_1_2 : rotB 1 2 = 0 := by rfl
@[simp, grind =] theorem rotB_apply_2_0 : rotB 2 0 = 0 := by rfl
@[simp, grind =] theorem rotB_apply_2_1 : rotB 2 1 = 0 := by rfl
@[simp, grind =] theorem rotB_apply_2_2 : rotB 2 2 = 1 := by rfl

theorem rotB_apply (i j : Fin 3) : rotB i j = match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => -(2 * Real.sqrt 2 / 3) | 0, 2 => 0
    | 1, 0 => 2 * Real.sqrt 2 / 3 | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

@[simp, grind =] theorem rotBInv_apply_0_0 : rotBInv 0 0 = 1 / 3 := by rfl
@[simp, grind =] theorem rotBInv_apply_0_1 : rotBInv 0 1 = 2 * Real.sqrt 2 / 3 := by rfl
@[simp, grind =] theorem rotBInv_apply_0_2 : rotBInv 0 2 = 0 := by rfl
@[simp, grind =] theorem rotBInv_apply_1_0 : rotBInv 1 0 = -(2 * Real.sqrt 2 / 3) := by rfl
@[simp, grind =] theorem rotBInv_apply_1_1 : rotBInv 1 1 = 1 / 3 := by rfl
@[simp, grind =] theorem rotBInv_apply_1_2 : rotBInv 1 2 = 0 := by rfl
@[simp, grind =] theorem rotBInv_apply_2_0 : rotBInv 2 0 = 0 := by rfl
@[simp, grind =] theorem rotBInv_apply_2_1 : rotBInv 2 1 = 0 := by rfl
@[simp, grind =] theorem rotBInv_apply_2_2 : rotBInv 2 2 = 1 := by rfl

theorem rotBInv_apply (i j : Fin 3) : rotBInv i j = match i, j with
    | 0, 0 => 1 / 3 | 0, 1 => 2 * Real.sqrt 2 / 3 | 0, 2 => 0
    | 1, 0 => -(2 * Real.sqrt 2 / 3) | 1, 1 => 1 / 3 | 1, 2 => 0
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => 1 := by
  rfl

/-- The matrix associated to a signed generator `(g, b) : Fin 2 × Bool` of the rank-2 free
group, mapping `(0, true) ↦ rotA`, `(0, false) ↦ rotAInv`, `(1, true) ↦ rotB`, and
`(1, false) ↦ rotBInv`. -/
noncomputable def letterMatrix (c : Fin 2 × Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  match c with
  | (0, true) => rotA
  | (0, false) => rotAInv
  | (1, true) => rotB
  | (1, false) => rotBInv

theorem letterMatrix_def (c : Fin 2 × Bool) :
    letterMatrix c =
      match c with
      | (0, true) => rotA
      | (0, false) => rotAInv
      | (1, true) => rotB
      | (1, false) => rotBInv := by
  rfl

@[simp, grind =] theorem letterMatrix_zero_true : letterMatrix (0, true) = rotA := by rfl
@[simp, grind =] theorem letterMatrix_zero_false : letterMatrix (0, false) = rotAInv := by rfl
@[simp, grind =] theorem letterMatrix_one_true : letterMatrix (1, true) = rotB := by rfl
@[simp, grind =] theorem letterMatrix_one_false : letterMatrix (1, false) = rotBInv := by rfl

/-! ### Transposes, products, determinants, and inverses of the generator matrices -/

private lemma sq_cos_add_sq_sin_rot :
    (1 / 3 : ℝ) ^ 2 + (2 * Real.sqrt 2 / 3) ^ 2 = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (1 / 3 : ℝ) ^ 2 + (2 * Real.sqrt 2 / 3) ^ 2
      = 1 / 9 + 4 * (Real.sqrt 2 ^ 2) / 9 := by ring
    _ = 1 := by rw [h2]; norm_num

/-- The transpose of `rotA` is `rotAInv`. -/
@[simp, grind =]
theorem rotA_transpose : rotAᵀ = rotAInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The transpose of `rotAInv` is `rotA`. -/
@[simp, grind =]
theorem rotAInv_transpose : rotAInvᵀ = rotA := by
  rw [← rotA_transpose, transpose_transpose]

/-- The transpose of `rotB` is `rotBInv`. -/
@[simp, grind =]
theorem rotB_transpose : rotBᵀ = rotBInv := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The transpose of `rotBInv` is `rotB`. -/
@[simp, grind =]
theorem rotBInv_transpose : rotBInvᵀ = rotB := by
  rw [← rotB_transpose, transpose_transpose]

/-- The transpose of `letterMatrix (g, b)` is `letterMatrix (g, !b)`. -/
@[simp, grind =]
theorem letterMatrix_transpose (g : Fin 2) (b : Bool) :
    (letterMatrix (g, b))ᵀ = letterMatrix (g, !b) := by
  fin_cases g <;> cases b <;> simp

/-- Multiplying `rotA` on the right by `rotAInv` yields the `3 × 3` identity matrix. -/
@[simp, grind =]
theorem rotA_mul_rotAInv : rotA * rotAInv = 1 := by
  have h := sq_cos_add_sq_sin_rot
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- Multiplying `rotAInv` on the right by `rotA` yields the `3 × 3` identity matrix. -/
@[simp, grind =]
theorem rotAInv_mul_rotA : rotAInv * rotA = 1 := by
  have h := sq_cos_add_sq_sin_rot
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- Multiplying `rotB` on the right by `rotBInv` yields the `3 × 3` identity matrix. -/
@[simp, grind =]
theorem rotB_mul_rotBInv : rotB * rotBInv = 1 := by
  have h := sq_cos_add_sq_sin_rot
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- Multiplying `rotBInv` on the right by `rotB` yields the `3 × 3` identity matrix. -/
@[simp, grind =]
theorem rotBInv_mul_rotB : rotBInv * rotB = 1 := by
  have h := sq_cos_add_sq_sin_rot
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> nlinarith

/-- Multiplying `letterMatrix (g, b)` and `letterMatrix (g, !b)` yields the identity matrix. -/
@[simp, grind =]
theorem letterMatrix_mul_letterMatrix_not (g : Fin 2) (b : Bool) :
    letterMatrix (g, b) * letterMatrix (g, !b) = 1 := by
  fin_cases g <;> cases b <;> simp

/-- The determinant of `rotA` is `1`. -/
@[simp, grind =]
theorem det_rotA : rotA.det = 1 := by
  have h := sq_cos_add_sq_sin_rot
  rw [det_fin_three]
  simp only [Fin.isValue, rotA_apply_0_0, rotA_apply_0_1, rotA_apply_0_2, rotA_apply_1_0,
    rotA_apply_1_1, rotA_apply_1_2, rotA_apply_2_0, rotA_apply_2_1, rotA_apply_2_2]
  nlinarith

/-- The determinant of `rotAInv` is `1`. -/
@[simp, grind =]
theorem det_rotAInv : rotAInv.det = 1 := by
  rw [← rotA_transpose, det_transpose, det_rotA]

/-- The determinant of `rotB` is `1`. -/
@[simp, grind =]
theorem det_rotB : rotB.det = 1 := by
  have h := sq_cos_add_sq_sin_rot
  rw [det_fin_three]
  simp only [Fin.isValue, rotB_apply_0_0, rotB_apply_0_1, rotB_apply_0_2, rotB_apply_1_0,
    rotB_apply_1_1, rotB_apply_1_2, rotB_apply_2_0, rotB_apply_2_1, rotB_apply_2_2]
  nlinarith

/-- The determinant of `rotBInv` is `1`. -/
@[simp, grind =]
theorem det_rotBInv : rotBInv.det = 1 := by
  rw [← rotB_transpose, det_transpose, det_rotB]

/-- Every generator matrix `letterMatrix c` has determinant `1`. -/
@[simp, grind =]
theorem det_letterMatrix (c : Fin 2 × Bool) : (letterMatrix c).det = 1 := by
  rcases c with ⟨g, b⟩
  fin_cases g <;> cases b <;> simp

/-- The nonsingular matrix inverse of `rotA` is `rotAInv`. -/
@[simp, grind =]
theorem rotA_inv : rotA⁻¹ = rotAInv :=
  inv_eq_right_inv rotA_mul_rotAInv

/-- The nonsingular matrix inverse of `rotAInv` is `rotA`. -/
@[simp, grind =]
theorem rotAInv_inv : rotAInv⁻¹ = rotA :=
  inv_eq_right_inv rotAInv_mul_rotA

/-- The nonsingular matrix inverse of `rotB` is `rotBInv`. -/
@[simp, grind =]
theorem rotB_inv : rotB⁻¹ = rotBInv :=
  inv_eq_right_inv rotB_mul_rotBInv

/-- The nonsingular matrix inverse of `rotBInv` is `rotB`. -/
@[simp, grind =]
theorem rotBInv_inv : rotBInv⁻¹ = rotB :=
  inv_eq_right_inv rotBInv_mul_rotB

/-- The nonsingular matrix inverse of `letterMatrix (g, b)` is `letterMatrix (g, !b)`. -/
@[simp, grind =]
theorem letterMatrix_inv (g : Fin 2) (b : Bool) :
    (letterMatrix (g, b))⁻¹ = letterMatrix (g, !b) := by
  fin_cases g <;> cases b <;> simp

/-! ### Membership in `SO(3)` and bundled `SO(3)` generators -/

/-- The generator matrix `rotA` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotA_mem_specialOrthogonalGroup : rotA ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by simp, det_rotA⟩

/-- The generator matrix `rotAInv` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotAInv_mem_specialOrthogonalGroup : rotAInv ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by simp, det_rotAInv⟩

/-- The generator matrix `rotB` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotB_mem_specialOrthogonalGroup : rotB ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by simp, det_rotB⟩

/-- The generator matrix `rotBInv` belongs to `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem rotBInv_mem_specialOrthogonalGroup : rotBInv ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  exact ⟨by simp, det_rotBInv⟩

/-- Every generator matrix `letterMatrix c` belongs to
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem letterMatrix_mem_specialOrthogonalGroup (c : Fin 2 × Bool) :
    letterMatrix c ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rcases c with ⟨g, b⟩
  fin_cases g <;> cases b
  · exact rotAInv_mem_specialOrthogonalGroup
  · exact rotA_mem_specialOrthogonalGroup
  · exact rotBInv_mem_specialOrthogonalGroup
  · exact rotB_mem_specialOrthogonalGroup

/-- The generator `A⁺` bundled as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def rotASO3 : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotA, rotA_mem_specialOrthogonalGroup⟩

theorem rotASO3_def :
    rotASO3 = ⟨rotA, rotA_mem_specialOrthogonalGroup⟩ := by
  rfl

@[simp, grind =]
theorem coe_rotASO3 : (rotASO3 : Matrix (Fin 3) (Fin 3) ℝ) = rotA := by
  rfl

/-- The generator `A⁻` bundled as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def rotAInvSO3 : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotAInv, rotAInv_mem_specialOrthogonalGroup⟩

theorem rotAInvSO3_def :
    rotAInvSO3 = ⟨rotAInv, rotAInv_mem_specialOrthogonalGroup⟩ := by
  rfl

@[simp, grind =]
theorem coe_rotAInvSO3 : (rotAInvSO3 : Matrix (Fin 3) (Fin 3) ℝ) = rotAInv := by
  rfl

/-- The generator `B⁺` bundled as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def rotBSO3 : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotB, rotB_mem_specialOrthogonalGroup⟩

theorem rotBSO3_def :
    rotBSO3 = ⟨rotB, rotB_mem_specialOrthogonalGroup⟩ := by
  rfl

@[simp, grind =]
theorem coe_rotBSO3 : (rotBSO3 : Matrix (Fin 3) (Fin 3) ℝ) = rotB := by
  rfl

/-- The generator `B⁻` bundled as an element of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
noncomputable def rotBInvSO3 : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨rotBInv, rotBInv_mem_specialOrthogonalGroup⟩

theorem rotBInvSO3_def :
    rotBInvSO3 = ⟨rotBInv, rotBInv_mem_specialOrthogonalGroup⟩ := by
  rfl

@[simp, grind =]
theorem coe_rotBInvSO3 : (rotBInvSO3 : Matrix (Fin 3) (Fin 3) ℝ) = rotBInv := by
  rfl

/-- The signed generator assignment `Fin 2 × Bool → Matrix.specialOrthogonalGroup (Fin 3) ℝ`
mapping `(0, true) ↦ rotASO3`, `(0, false) ↦ rotAInvSO3`, `(1, true) ↦ rotBSO3`, and
`(1, false) ↦ rotBInvSO3`. -/
noncomputable def letterSO3 (c : Fin 2 × Bool) : specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨letterMatrix c, letterMatrix_mem_specialOrthogonalGroup c⟩

theorem letterSO3_def (c : Fin 2 × Bool) :
    letterSO3 c = ⟨letterMatrix c, letterMatrix_mem_specialOrthogonalGroup c⟩ := by
  rfl

@[simp, grind =]
theorem coe_letterSO3 (c : Fin 2 × Bool) :
    (letterSO3 c : Matrix (Fin 3) (Fin 3) ℝ) = letterMatrix c := by
  rfl

@[simp, grind =] theorem letterSO3_zero_true : letterSO3 (0, true) = rotASO3 := by rfl
@[simp, grind =] theorem letterSO3_zero_false : letterSO3 (0, false) = rotAInvSO3 := by rfl
@[simp, grind =] theorem letterSO3_one_true : letterSO3 (1, true) = rotBSO3 := by rfl
@[simp, grind =] theorem letterSO3_one_false : letterSO3 (1, false) = rotBInvSO3 := by rfl

/-- In `SO(3)`, `rotAInvSO3` is the group inverse of `rotASO3`. -/
theorem rotAInvSO3_eq_inv_rotASO3 : rotAInvSO3 = rotASO3⁻¹ := by
  ext i j
  change rotAInv i j = rotAᵀ i j
  rw [rotA_transpose]

@[simp, grind =]
theorem inv_rotASO3 : rotASO3⁻¹ = rotAInvSO3 :=
  rotAInvSO3_eq_inv_rotASO3.symm

@[simp, grind =]
theorem inv_rotAInvSO3 : rotAInvSO3⁻¹ = rotASO3 := by
  rw [rotAInvSO3_eq_inv_rotASO3, inv_inv]

/-- In `SO(3)`, `rotBInvSO3` is the group inverse of `rotBSO3`. -/
theorem rotBInvSO3_eq_inv_rotBSO3 : rotBInvSO3 = rotBSO3⁻¹ := by
  ext i j
  change rotBInv i j = rotBᵀ i j
  rw [rotB_transpose]

@[simp, grind =]
theorem inv_rotBSO3 : rotBSO3⁻¹ = rotBInvSO3 :=
  rotBInvSO3_eq_inv_rotBSO3.symm

@[simp, grind =]
theorem inv_rotBInvSO3 : rotBInvSO3⁻¹ = rotBSO3 := by
  rw [rotBInvSO3_eq_inv_rotBSO3, inv_inv]

/-- Negating the sign bit in `letterSO3 (g, !b)` yields the group inverse
`(letterSO3 (g, b))⁻¹`. -/
@[simp, grind =]
theorem letterSO3_not (g : Fin 2) (b : Bool) :
    letterSO3 (g, !b) = (letterSO3 (g, b))⁻¹ := by
  fin_cases g <;> cases b <;> simp

end Papers.arxiv_2205_11699
