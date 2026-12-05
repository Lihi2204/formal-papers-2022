module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alden Bradford, "An even more
   straightforward proof of Descartes's circle theorem", arXiv:2211.05539 (v1),
   https://arxiv.org/abs/2211.05539v1, DOI: https://doi.org/10.1007/s00283-022-10234-6. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Matrix Congruence and Schur Complement for Tangent-Sphere Cayley–Menger Matrices

This module formalizes the matrix congruence reduction and Schur complement determinant
computation from Alden Bradford's paper *"An even more straightforward proof of Descartes's
circle theorem"* (Sections 3 and 4).

## Main Definitions

* `Papers.arxiv_2211_05539.tangentCayleyMengerMatrix`: the `(n + 3) × (n + 3)` Cayley–Menger
  matrix `D` of `n + 2` mutually tangent spheres of signed radii `r : Fin (n + 2) → ℝ`, with
  squared center distances `(r i + r j) ^ 2` for `i ≠ j`.
* `Papers.arxiv_2211_05539.eliminatingShearMatrix`: the upper unitriangular shear matrix `P`
  eliminating the repeated `r i ^ 2` terms in `Pᵀ * D * P`.
* `Papers.arxiv_2211_05539.radiusScaleMatrix`: the diagonal scaling matrix
  `Q = diag(1, r₀⁻¹, …, r_{n+1}⁻¹)`.
* `Papers.arxiv_2211_05539.soddyCoreMatrix` and `Papers.arxiv_2211_05539.soddyCoreInvMatrix`:
  the `(n + 2) × (n + 2)` matrix `S = 2 J - 4 I` and its inverse
  `S⁻¹ = (1 / (4 n)) J - (1 / 4) I`.
* `Papers.arxiv_2211_05539.radiusInvCol`: the column vector `R` of inverse radii `(r i)⁻¹`.

## Main Theorems

* `Papers.arxiv_2211_05539.det_eliminatingShearMatrix`: `det P = 1`.
* `Papers.arxiv_2211_05539.det_radiusScaleMatrix`: `det Q = ∏ i, (r i)⁻¹`.
* `Papers.arxiv_2211_05539.det_soddyCoreMatrix`:
  `det S = (-1) ^ (n + 1) * 2 ^ (2 * n + 3) * n` for `1 ≤ n`.
* `Papers.arxiv_2211_05539.congruence_eq_fromBlocks`:
  block reduction of `Qᵀ * Pᵀ * D * P * Q` to `fromBlocks 0 Rᵀ R S`.
* `Papers.arxiv_2211_05539.det_fromBlocks_soddyCore` and
  `Papers.arxiv_2211_05539.det_tangentCayleyMengerMatrix`: Schur complement determinant
  evaluation for general `1 ≤ n` and specialization `det_tangentCayleyMengerMatrix_two` at `n = 2`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2211_05539

open scoped BigOperators Matrix

/-! ### Tangent-Sphere Cayley–Menger Matrix -/

/-- The `(n + 3) × (n + 3)` Cayley–Menger matrix `D` associated with `n + 2` mutually tangent
spheres of signed radii `r : Fin (n + 2) → ℝ`. Row and column `0` are the border entries (`0` at
`(0, 0)` and `1` elsewhere), and entry `(i.succ, j.succ)` is `0` for `i = j` and `(r i + r j) ^ 2`
for `i ≠ j`. -/
def tangentCayleyMengerMatrix (n : ℕ) (r : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun a b ↦
    Fin.cases (Fin.cases 0 (fun _ ↦ 1) b)
      (fun i ↦ Fin.cases 1 (fun j ↦ if i = j then 0 else (r i + r j) ^ 2) b) a

/-- Definitional unfolding of `tangentCayleyMengerMatrix`. -/
theorem tangentCayleyMengerMatrix_def (n : ℕ) (r : Fin (n + 2) → ℝ) :
    tangentCayleyMengerMatrix n r =
      Matrix.of fun a b ↦
        Fin.cases (Fin.cases 0 (fun _ ↦ 1) b)
          (fun i ↦ Fin.cases 1 (fun j ↦ if i = j then 0 else (r i + r j) ^ 2) b) a :=
  rfl

@[simp]
theorem tangentCayleyMengerMatrix_zero_zero (n : ℕ) (r : Fin (n + 2) → ℝ) :
    tangentCayleyMengerMatrix n r 0 0 = 0 :=
  rfl

@[simp]
theorem tangentCayleyMengerMatrix_zero_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    tangentCayleyMengerMatrix n r 0 j.succ = 1 :=
  rfl

@[simp]
theorem tangentCayleyMengerMatrix_succ_zero (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    tangentCayleyMengerMatrix n r i.succ 0 = 1 :=
  rfl

@[simp]
theorem tangentCayleyMengerMatrix_succ_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    tangentCayleyMengerMatrix n r i.succ j.succ = if i = j then 0 else (r i + r j) ^ 2 :=
  rfl

/-- Diagonal vertex entries `(i.succ, i.succ)` of `tangentCayleyMengerMatrix n r` vanish. -/
theorem tangentCayleyMengerMatrix_succ_self (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    tangentCayleyMengerMatrix n r i.succ i.succ = 0 := by
  simp

/-- Off-diagonal vertex entry `(i.succ, j.succ)` of `tangentCayleyMengerMatrix n r` is
`(r i + r j) ^ 2`. -/
theorem tangentCayleyMengerMatrix_succ_succ_of_ne {n : ℕ} (r : Fin (n + 2) → ℝ)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    tangentCayleyMengerMatrix n r i.succ j.succ = (r i + r j) ^ 2 := by
  simp [hij]

/-! ### Eliminating Shear Matrix `P` -/

/-- Bradford's upper unitriangular shear matrix `P` of size `(n + 3) × (n + 3)`, with `1` on the
diagonal, `-(r j) ^ 2` at `(0, j.succ)`, and `0` elsewhere. -/
def eliminatingShearMatrix (n : ℕ) (r : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 1
    else Fin.cases (Fin.cases 0 (fun j ↦ -(r j) ^ 2) b) (fun _ ↦ 0) a

/-- Definitional unfolding of `eliminatingShearMatrix`. -/
theorem eliminatingShearMatrix_def (n : ℕ) (r : Fin (n + 2) → ℝ) :
    eliminatingShearMatrix n r =
      Matrix.of fun a b ↦
        if a = b then 1
        else Fin.cases (Fin.cases 0 (fun j ↦ -(r j) ^ 2) b) (fun _ ↦ 0) a :=
  rfl

@[simp]
theorem eliminatingShearMatrix_diag (n : ℕ) (r : Fin (n + 2) → ℝ) (a : Fin (n + 3)) :
    eliminatingShearMatrix n r a a = 1 := by
  simp [eliminatingShearMatrix_def]

@[simp]
theorem eliminatingShearMatrix_zero_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    eliminatingShearMatrix n r 0 j.succ = -(r j) ^ 2 := by
  have hne : (0 : Fin (n + 3)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [eliminatingShearMatrix_def, hne]

@[simp]
theorem eliminatingShearMatrix_succ_zero (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    eliminatingShearMatrix n r i.succ 0 = 0 := by
  simp [eliminatingShearMatrix_def]

@[simp]
theorem eliminatingShearMatrix_succ_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    eliminatingShearMatrix n r i.succ j.succ = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : (i.succ : Fin (n + 3)) ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    simp [eliminatingShearMatrix_def, hij, hne]

/-- The shear matrix `eliminatingShearMatrix n r` is upper triangular. -/
theorem eliminatingShearMatrix_isUpperTriangular (n : ℕ) (r : Fin (n + 2) → ℝ) :
    (eliminatingShearMatrix n r).IsUpperTriangular := by
  intro a b hba
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr (ne_of_gt (lt_of_le_of_lt (Fin.zero_le b) hba))
  have hne : (i.succ : Fin (n + 3)) ≠ b := ne_of_gt hba
  simp [eliminatingShearMatrix_def, hne]

/-- The shear matrix `eliminatingShearMatrix n r` has determinant `1`. -/
theorem det_eliminatingShearMatrix (n : ℕ) (r : Fin (n + 2) → ℝ) :
    (eliminatingShearMatrix n r).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (eliminatingShearMatrix_isUpperTriangular n r)]
  simp

/-! ### Diagonal Radius-Scaling Matrix `Q` -/

/-- Bradford's diagonal scaling matrix `Q = diag(1, r₀⁻¹, …, r_{n+1}⁻¹)`. -/
noncomputable def radiusScaleMatrix (n : ℕ) (r : Fin (n + 2) → ℝ) :
    Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ :=
  Matrix.diagonal (Fin.cases 1 (fun i ↦ (r i)⁻¹))

/-- Definitional unfolding of `radiusScaleMatrix`. -/
theorem radiusScaleMatrix_def (n : ℕ) (r : Fin (n + 2) → ℝ) :
    radiusScaleMatrix n r = Matrix.diagonal (Fin.cases 1 (fun i ↦ (r i)⁻¹)) :=
  rfl

@[simp]
theorem radiusScaleMatrix_zero_zero (n : ℕ) (r : Fin (n + 2) → ℝ) :
    radiusScaleMatrix n r 0 0 = 1 := by
  simp [radiusScaleMatrix_def]

@[simp]
theorem radiusScaleMatrix_zero_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    radiusScaleMatrix n r 0 j.succ = 0 := by
  rw [radiusScaleMatrix_def, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]

@[simp]
theorem radiusScaleMatrix_succ_zero (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    radiusScaleMatrix n r i.succ 0 = 0 := by
  rw [radiusScaleMatrix_def, Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i)]

@[simp]
theorem radiusScaleMatrix_succ_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    radiusScaleMatrix n r i.succ j.succ = if i = j then (r i)⁻¹ else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [radiusScaleMatrix_def]
  · have hne : (i.succ : Fin (n + 3)) ≠ j.succ := fun h ↦ hij (Fin.succ_inj.mp h)
    simp [radiusScaleMatrix_def, hij, hne]

/-- The determinant of `radiusScaleMatrix n r` is `∏ i, (r i)⁻¹`. -/
theorem det_radiusScaleMatrix (n : ℕ) (r : Fin (n + 2) → ℝ) :
    (radiusScaleMatrix n r).det = ∏ i, (r i)⁻¹ := by
  rw [radiusScaleMatrix_def, Matrix.det_diagonal, Fin.prod_univ_succ]
  simp

/-! ### The Soddy Core Matrix `S = 2 J - 4 I` -/

/-- The `m × m` all-ones matrix `J = 𝟏 𝟏ᵀ`. -/
def allOnesMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem allOnesMatrix_apply (m : ℕ) (i j : Fin m) :
    allOnesMatrix m i j = 1 :=
  rfl

/-- Squaring the `m × m` all-ones matrix multiplies it by `m`. -/
theorem allOnesMatrix_mul_self (m : ℕ) :
    allOnesMatrix m * allOnesMatrix m = (m : ℝ) • allOnesMatrix m := by
  ext i j
  simp [Matrix.mul_apply]

/-- Bradford's `(n + 2) × (n + 2)` core matrix `S = 2 𝟏 𝟏ᵀ - 4 I`. -/
def soddyCoreMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (2 : ℝ) • allOnesMatrix (n + 2) - (4 : ℝ) • 1

/-- Definitional unfolding of `soddyCoreMatrix`. -/
theorem soddyCoreMatrix_def (n : ℕ) :
    soddyCoreMatrix n = (2 : ℝ) • allOnesMatrix (n + 2) - (4 : ℝ) • 1 :=
  rfl

@[simp]
theorem soddyCoreMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    soddyCoreMatrix n i j = 2 - if i = j then 4 else 0 := by
  simp [soddyCoreMatrix_def, Matrix.one_apply]

/-- Explicit inverse `S⁻¹ = (1 / (4 n)) 𝟏 𝟏ᵀ - (1 / 4) I` of `soddyCoreMatrix n` for `1 ≤ n`. -/
noncomputable def soddyCoreInvMatrix (n : ℕ) : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ :=
  (1 / (4 * (n : ℝ))) • allOnesMatrix (n + 2) - (1 / 4 : ℝ) • 1

/-- Definitional unfolding of `soddyCoreInvMatrix`. -/
theorem soddyCoreInvMatrix_def (n : ℕ) :
    soddyCoreInvMatrix n = (1 / (4 * (n : ℝ))) • allOnesMatrix (n + 2) - (1 / 4 : ℝ) • 1 :=
  rfl

@[simp]
theorem soddyCoreInvMatrix_apply (n : ℕ) (i j : Fin (n + 2)) :
    soddyCoreInvMatrix n i j = 1 / (4 * (n : ℝ)) - if i = j then 1 / 4 else 0 := by
  simp [soddyCoreInvMatrix_def, Matrix.one_apply]

/-- Right inverse identity `S * S⁻¹ = I` for `1 ≤ n`. -/
theorem soddyCoreMatrix_mul_soddyCoreInvMatrix {n : ℕ} (hn : 1 ≤ n) :
    soddyCoreMatrix n * soddyCoreInvMatrix n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [soddyCoreMatrix_def, soddyCoreInvMatrix_def, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, allOnesMatrix_mul_self, Matrix.sub_apply, Matrix.smul_apply,
    allOnesMatrix_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  split_ifs <;> · field_simp; ring

/-- Left inverse identity `S⁻¹ * S = I` for `1 ≤ n`. -/
theorem soddyCoreInvMatrix_mul_soddyCoreMatrix {n : ℕ} (hn : 1 ≤ n) :
    soddyCoreInvMatrix n * soddyCoreMatrix n = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i j
  simp only [soddyCoreMatrix_def, soddyCoreInvMatrix_def, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, allOnesMatrix_mul_self, Matrix.sub_apply, Matrix.smul_apply,
    allOnesMatrix_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
  split_ifs <;> · field_simp; ring

/-- Invertibility witness for `soddyCoreMatrix n` when `1 ≤ n`. -/
@[instance_reducible]
noncomputable def invertibleSoddyCoreMatrix {n : ℕ} (hn : 1 ≤ n) :
    Invertible (soddyCoreMatrix n) where
  invOf := soddyCoreInvMatrix n
  invOf_mul_self := soddyCoreInvMatrix_mul_soddyCoreMatrix hn
  mul_invOf_self := soddyCoreMatrix_mul_soddyCoreInvMatrix hn

/-- Determinant of `soddyCoreMatrix n` via Sylvester's determinant identity:
`det S = (-1) ^ (n + 1) * 2 ^ (2 * n + 3) * n`. -/
theorem det_soddyCoreMatrix (n : ℕ) :
    (soddyCoreMatrix n).det = (-1 : ℝ) ^ (n + 1) * 2 ^ (2 * n + 3) * (n : ℝ) := by
  let u : Matrix (Fin (n + 2)) Unit ℝ := Matrix.of fun _ _ ↦ (-1 / 2 : ℝ)
  let v : Matrix Unit (Fin (n + 2)) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hS : soddyCoreMatrix n = (-4 : ℝ) • (1 + u * v) := by
    ext i j
    simp only [soddyCoreMatrix_apply, u, v, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hS, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm u v,
    Matrix.det_unique (1 + v * u)]
  have hvu : ((1 : Matrix Unit Unit ℝ) + v * u) () () = -(n : ℝ) / 2 := by
    simp only [u, v, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.of_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat, ↓reduceIte]
    ring
  rw [hvu]
  have h4 : (-4 : ℝ) ^ (n + 2) = (-1 : ℝ) ^ (n + 2) * (2 : ℝ) ^ (2 * n + 4) := by
    have h4' : (-4 : ℝ) = (-1 : ℝ) * (2 : ℝ) ^ 2 := by norm_num
    rw [h4', mul_pow, ← pow_mul]
    ring_nf
  rw [h4, pow_succ (-1 : ℝ) (n + 1), pow_succ (2 : ℝ) (2 * n + 3)]
  ring

/-- In dimension `n = 2`, Bradford's `4 × 4` matrix `S` satisfies `S ^ 2 = 16 I`. -/
theorem soddyCoreMatrix_two_sq :
    soddyCoreMatrix 2 ^ 2 = (16 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [sq]
  ext i j
  simp only [soddyCoreMatrix_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
    mul_one, allOnesMatrix_mul_self, Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply,
    Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

/-- In dimension `n = 2`, `S⁻¹ = (1 / 16) S`. -/
theorem soddyCoreInvMatrix_two :
    soddyCoreInvMatrix 2 = (1 / 16 : ℝ) • soddyCoreMatrix 2 := by
  ext i j
  simp only [soddyCoreInvMatrix_apply, soddyCoreMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Nat.cast_ofNat]
  split_ifs <;> norm_num

/-- In dimension `n = 2`, `det S = -256`. -/
theorem det_soddyCoreMatrix_two :
    (soddyCoreMatrix 2).det = -256 := by
  rw [det_soddyCoreMatrix 2]
  norm_num

/-! ### Block Decomposition and Matrix Congruence -/

/-- Column matrix `R` of inverse radii `(r i)⁻¹`. -/
noncomputable def radiusInvCol (n : ℕ) (r : Fin (n + 2) → ℝ) : Matrix (Fin (n + 2)) Unit ℝ :=
  Matrix.of fun i _ ↦ (r i)⁻¹

@[simp]
theorem radiusInvCol_apply (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) (u : Unit) :
    radiusInvCol n r i u = (r i)⁻¹ :=
  rfl

/-- Equivalence identifying `Unit ⊕ Fin (n + 2)` with `Fin (n + 3)` via `finSumFinEquiv`,
sending `Sum.inl () ↦ 0` and `Sum.inr i ↦ i.succ`. -/
def blockIndexEquiv (n : ℕ) : Unit ⊕ Fin (n + 2) ≃ Fin (n + 3) :=
  ((Equiv.equivPUnit (Fin 1)).symm.sumCongr (Equiv.refl (Fin (n + 2)))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

@[simp]
theorem blockIndexEquiv_inl (n : ℕ) (u : Unit) :
    blockIndexEquiv n (Sum.inl u) = 0 := by
  ext
  simp [blockIndexEquiv, finSumFinEquiv_apply_left]

@[simp]
theorem blockIndexEquiv_inr (n : ℕ) (i : Fin (n + 2)) :
    blockIndexEquiv n (Sum.inr i) = i.succ := by
  ext
  simp [blockIndexEquiv, finSumFinEquiv_apply_right]

private theorem mul_eliminatingShearMatrix_zero (n : ℕ) (r : Fin (n + 2) → ℝ)
    (a : Fin (n + 3)) :
    (tangentCayleyMengerMatrix n r * eliminatingShearMatrix n r) a 0 =
      Fin.cases 0 (fun _ ↦ 1) a := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [eliminatingShearMatrix_diag, mul_one, eliminatingShearMatrix_succ_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  refine Fin.cases ?_ ?_ a <;> simp

private theorem mul_eliminatingShearMatrix_succ (n : ℕ) (r : Fin (n + 2) → ℝ)
    (a : Fin (n + 3)) (j : Fin (n + 2)) :
    (tangentCayleyMengerMatrix n r * eliminatingShearMatrix n r) a j.succ =
      Fin.cases 1 (fun i ↦ if i = j then -(r i) ^ 2 else (r i) ^ 2 + 2 * r i * r j) a := by
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [eliminatingShearMatrix_zero_succ, eliminatingShearMatrix_succ_succ, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Fin.cases ?_ ?_ a
  · simp
  · intro i
    simp only [tangentCayleyMengerMatrix_succ_zero, tangentCayleyMengerMatrix_succ_succ,
      Fin.cases_succ]
    split_ifs with hij
    · subst hij
      ring
    · ring

private theorem shear_congruence_zero_zero (n : ℕ) (r : Fin (n + 2) → ℝ) :
    ((eliminatingShearMatrix n r)ᵀ * tangentCayleyMengerMatrix n r *
      eliminatingShearMatrix n r) 0 0 = 0 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [mul_eliminatingShearMatrix_zero]

private theorem shear_congruence_zero_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    ((eliminatingShearMatrix n r)ᵀ * tangentCayleyMengerMatrix n r *
      eliminatingShearMatrix n r) 0 j.succ = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [mul_eliminatingShearMatrix_succ]

private theorem shear_congruence_succ_zero (n : ℕ) (r : Fin (n + 2) → ℝ) (i : Fin (n + 2)) :
    ((eliminatingShearMatrix n r)ᵀ * tangentCayleyMengerMatrix n r *
      eliminatingShearMatrix n r) i.succ 0 = 1 := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
  simp [mul_eliminatingShearMatrix_zero]

private theorem shear_congruence_succ_succ (n : ℕ) (r : Fin (n + 2) → ℝ) (i j : Fin (n + 2)) :
    ((eliminatingShearMatrix n r)ᵀ * tangentCayleyMengerMatrix n r *
      eliminatingShearMatrix n r) i.succ j.succ =
      if i = j then -2 * (r i) ^ 2 else 2 * r i * r j := by
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_succ]
  simp only [Matrix.transpose_apply, eliminatingShearMatrix_zero_succ,
    eliminatingShearMatrix_succ_succ, mul_eliminatingShearMatrix_succ, Fin.cases_zero,
    Fin.cases_succ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hij
  · subst hij
    ring
  · ring

/-- Congruence reduction of `Qᵀ * Pᵀ * D * P * Q` to Bradford's `2 × 2` block matrix
`fromBlocks 0 Rᵀ R S` (Sections 3 and 4). -/
theorem congruence_eq_fromBlocks {n : ℕ} {r : Fin (n + 2) → ℝ} (hr : ∀ i, r i ≠ 0) :
    ((radiusScaleMatrix n r)ᵀ * (eliminatingShearMatrix n r)ᵀ *
        tangentCayleyMengerMatrix n r * eliminatingShearMatrix n r *
        radiusScaleMatrix n r).submatrix (blockIndexEquiv n) (blockIndexEquiv n) =
      Matrix.fromBlocks 0 (radiusInvCol n r)ᵀ (radiusInvCol n r) (soddyCoreMatrix n) := by
  have hQ : (radiusScaleMatrix n r)ᵀ = radiusScaleMatrix n r := by
    simp [radiusScaleMatrix_def]
  have hassoc :
      (radiusScaleMatrix n r)ᵀ * (eliminatingShearMatrix n r)ᵀ *
          tangentCayleyMengerMatrix n r * eliminatingShearMatrix n r *
          radiusScaleMatrix n r =
        radiusScaleMatrix n r * ((eliminatingShearMatrix n r)ᵀ *
          tangentCayleyMengerMatrix n r * eliminatingShearMatrix n r) *
          radiusScaleMatrix n r := by
    rw [hQ]
    simp only [Matrix.mul_assoc]
  rw [hassoc]
  ext x y
  rcases x with u | i <;> rcases y with v | j
  · simp [radiusScaleMatrix_def, shear_congruence_zero_zero]
  · simp [radiusScaleMatrix_def, shear_congruence_zero_succ]
  · simp [radiusScaleMatrix_def, shear_congruence_succ_zero]
  · have hri : r i ≠ 0 := hr i
    have hrj : r j ≠ 0 := hr j
    simp only [Matrix.submatrix_apply, blockIndexEquiv_inr, Matrix.fromBlocks_apply₂₂,
      soddyCoreMatrix_apply, radiusScaleMatrix_def, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Fin.cases_succ, shear_congruence_succ_succ]
    split_ifs with hij
    · subst hij
      field_simp
      ring
    · field_simp
      ring

/-! ### Schur Complement and Cayley–Menger Determinant -/

/-- Schur complement evaluation of the block matrix `fromBlocks 0 Rᵀ R S` for `1 ≤ n`. -/
theorem det_fromBlocks_soddyCore {n : ℕ} (hn : 1 ≤ n) (r : Fin (n + 2) → ℝ) :
    (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) (radiusInvCol n r)ᵀ
        (radiusInvCol n r) (soddyCoreMatrix n)).det =
      (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) *
        ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let : Invertible (soddyCoreMatrix n) := invertibleSoddyCoreMatrix hn
  have hinv : ⅟(soddyCoreMatrix n) = soddyCoreInvMatrix n :=
    invOf_eq_right_inv (soddyCoreMatrix_mul_soddyCoreInvMatrix hn)
  rw [Matrix.det_fromBlocks₂₂, hinv,
    Matrix.det_unique (0 - (radiusInvCol n r)ᵀ * soddyCoreInvMatrix n * radiusInvCol n r)]
  have hschur :
      ((0 : Matrix Unit Unit ℝ) -
        (radiusInvCol n r)ᵀ * soddyCoreInvMatrix n * radiusInvCol n r) () () =
        -(1 / (4 * (n : ℝ))) *
          ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
    simp only [Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.transpose_apply,
      radiusInvCol_apply, soddyCoreInvMatrix_apply, mul_sub, mul_ite, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul]
    simp only [Finset.sum_mul]
    have hsum1 :
        ∑ j : Fin (n + 2), ∑ i : Fin (n + 2),
          (r i)⁻¹ * (1 / (4 * (n : ℝ))) * (r j)⁻¹ =
          (1 / (4 * (n : ℝ))) * (∑ i, (r i)⁻¹) ^ 2 := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum2 :
        ∑ j : Fin (n + 2), (r j)⁻¹ * (1 / 4 : ℝ) * (r j)⁻¹ =
          (1 / 4 : ℝ) * ∑ i, ((r i)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum1, hsum2, zero_sub]
    field_simp
    ring
  rw [hschur, det_soddyCoreMatrix n]
  have hpow1 : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) = (-1 : ℝ) ^ n := by
    rw [pow_succ, mul_assoc]
    norm_num
  have hpow2 : (2 : ℝ) ^ (2 * n + 3) = (2 : ℝ) ^ (2 * n + 1) * 4 := by
    rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]
    norm_num
  rw [hpow2]
  calc
    (-1 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ (2 * n + 1) * 4) * (n : ℝ) *
        (-(1 / (4 * (n : ℝ))) * ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2)) =
      ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ)) * (2 : ℝ) ^ (2 * n + 1) *
        (4 * (n : ℝ) * (1 / (4 * (n : ℝ)))) *
        ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by ring
    _ = (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) *
        ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
      rw [hpow1]
      field_simp

/-- Main determinant formula (Sections 3 and 4): for `1 ≤ n` and nonzero signed radii `r`,
`det D = (-1) ^ n * 2 ^ (2 * n + 1) * (∏ i, r i) ^ 2 * ((∑ i, (r i)⁻¹) ^ 2 - n * ∑ i, (r i)⁻¹ ^ 2)`.
-/
theorem det_tangentCayleyMengerMatrix {n : ℕ} (hn : 1 ≤ n) {r : Fin (n + 2) → ℝ}
    (hr : ∀ i, r i ≠ 0) :
    (tangentCayleyMengerMatrix n r).det =
      (-1 : ℝ) ^ n * 2 ^ (2 * n + 1) * (∏ i, r i) ^ 2 *
        ((∑ i, (r i)⁻¹) ^ 2 - (n : ℝ) * ∑ i, ((r i)⁻¹) ^ 2) := by
  have hcong := congrArg Matrix.det (congruence_eq_fromBlocks hr)
  rw [Matrix.det_submatrix_equiv_self, det_fromBlocks_soddyCore hn r] at hcong
  simp only [Matrix.det_mul, Matrix.det_transpose, det_radiusScaleMatrix,
    det_eliminatingShearMatrix, mul_one] at hcong
  have hprod_inv : (∏ i, r i) * (∏ i, (r i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hr i)
  have hdet :
      (tangentCayleyMengerMatrix n r).det =
        (∏ i, r i) ^ 2 *
          ((∏ i, (r i)⁻¹) * (tangentCayleyMengerMatrix n r).det * (∏ i, (r i)⁻¹)) := by
    calc
      (tangentCayleyMengerMatrix n r).det =
          ((∏ i, r i) * (∏ i, (r i)⁻¹)) * (tangentCayleyMengerMatrix n r).det *
            ((∏ i, r i) * (∏ i, (r i)⁻¹)) := by rw [hprod_inv, one_mul, mul_one]
      _ = (∏ i, r i) ^ 2 *
            ((∏ i, (r i)⁻¹) * (tangentCayleyMengerMatrix n r).det * (∏ i, (r i)⁻¹)) := by ring
  rw [hdet, hcong]
  ring

/-- Specialization of `det_tangentCayleyMengerMatrix` to dimension `n = 2` (Section 3):
`det D = 32 * (r 0 * r 1 * r 2 * r 3) ^ 2 * ((∑ i, (r i)⁻¹) ^ 2 - 2 * ∑ i, (r i)⁻¹ ^ 2)`. -/
theorem det_tangentCayleyMengerMatrix_two {r : Fin 4 → ℝ} (hr : ∀ i, r i ≠ 0) :
    (tangentCayleyMengerMatrix 2 r).det =
      32 * (r 0 * r 1 * r 2 * r 3) ^ 2 *
        ((∑ i : Fin 4, (r i)⁻¹) ^ 2 - 2 * ∑ i : Fin 4, ((r i)⁻¹) ^ 2) := by
  rw [det_tangentCayleyMengerMatrix (by omega) hr, Fin.prod_univ_four]
  norm_num

end Papers.arxiv_2211_05539
