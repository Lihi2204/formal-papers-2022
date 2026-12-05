module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Awnon Bhowmik, "Matrix Based Adaptive Short
   Block Cipher", arXiv:2212.12300, https://arxiv.org/abs/2212.12300. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix Algebra, Rotations, Determinants, and Key Generation (`arXiv:2212.12300`, §§3, 9–12)

This module formalizes the linear-algebraic foundations of Awnon Bhowmik,
*Matrix Based Adaptive Short Block Cipher* (`arXiv:2212.12300`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), reusing canonical `Mathlib`, `TauCeti`, and
`PaperLib` declarations:

* **Section 3** (`main.tex:83-115`): Hill-style invertible matrix cipher round-trip
  (`hill_decrypt_encrypt`, `hill_decrypt_encrypt_right`).
* **Section 9 building blocks** (`main.tex:242-253, 261-264`): the Fibonacci `Q`-matrix `fibQ`,
  its exact power formula `fibQ_pow`, Cassini's determinant identity `det_fibQ_pow`, and its
  explicit unimodular inverse `fibQPowInv`; the 2D rotation matrix `rotMatrix` linked to
  `TauCeti`'s `Matrix.SpecialLinearGroup.rotation`, its membership in
  `Matrix.specialOrthogonalGroup`, its integer quarter-turn realization `quarterTurnMatrix`, and
  the exact integer-entry characterization `rotMatrix_int_entries_iff_quarter_turn`.
* **Section 10** (`main.tex:271-276`): determinant properties recalled from Mathlib
  (`det_transpose_eq`, `det_smul_eq`).
* **Section 11** (`main.tex:278-298`): orthogonality characterization and `R⁻¹ = Rᵀ`
  (`orthogonalGroup_inv_eq_transpose`), rectangular Gram-matrix symmetry
  (`isSymm_transpose_mul_self_order` for `Mᵀ * M` of order `n × n` and
  `isSymm_mul_transpose_self_order` for `M * Mᵀ` of order `m × m`) together with the `m < n`
  singularity obstruction and full-column-rank invertibility criterion over `ℝ`, and odd-order
  skew-symmetric singularity derived via Section 10's determinant properties.
* **Section 12** (`main.tex:299-317`): automated `2 × 2` key matrix non-singularity via column
  linear independence (`colIndep2x2_iff_linearSystem`, `colIndep2x2_iff_det_ne_zero`,
  `colIndep2x2_iff_isUnit`, `isUnit_map_real_of_colIndep2x2_int`).
-/

public section

namespace Papers.arxiv_2212_12300

open scoped Matrix

/-! ### Section 3: Invertible Matrix Cipher Overview (`main.tex:83-115`) -/

/-- Left-multiplication invertible matrix cipher round-trip (`main.tex:85-115`): multiplying the
ciphertext `K * P` on the left by `K⁻¹` recovers `P` whenever `IsUnit K.det`. -/
theorem hill_decrypt_encrypt {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    {K : Matrix m m R} (hK : IsUnit K.det) (P : Matrix m n R) :
    K⁻¹ * (K * P) = P := by
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul K hK, Matrix.one_mul]

/-- Right-multiplication invertible matrix cipher round-trip (`main.tex:98, 111-113`):
multiplying `P * K` on the right by `K⁻¹` recovers `P` whenever `IsUnit K.det`. -/
theorem hill_decrypt_encrypt_right {m n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {K : Matrix n n R} (hK : IsUnit K.det) (P : Matrix m n R) :
    (P * K) * K⁻¹ = P := by
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv K hK, Matrix.mul_one]

/-! ### Section 10: Properties of Determinants (`main.tex:271-276`) -/

/-- Determinant property 1 (`main.tex:274`): `det(A) = det(Aᵀ)` for any square matrix `A`. -/
theorem det_transpose_eq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) : A.det = Aᵀ.det :=
  (Matrix.det_transpose A).symm

/-- Determinant property 2 (`main.tex:275`): `det(c • A) = c ^ |n| * det(A)` for any square
matrix `A` and scalar `c`. -/
theorem det_smul_eq {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (c : R) : (c • A).det = c ^ Fintype.card n * A.det :=
  Matrix.det_smul A c

/-! ### Section 9.1: Fibonacci `Q`-Matrix (`main.tex:242-244, 264`) -/

/-- The `2 × 2` Fibonacci generator matrix `Q = [[1, 1], [1, 0]]` over `ℤ` (`main.tex:242-244`). -/
def fibQ : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, 1], ![1, 0]]

/-- The `2 × 2` Fibonacci generator matrix cast to any commutative ring `R`. -/
def fibQRing (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  fibQ.map Int.cast

/-- Exact formula for powers of the Fibonacci `Q`-matrix (`main.tex:242-244`): for all `n ≥ 1`,
`Q ^ n = [[F_{n+1}, F_n], [F_n, F_{n-1}]]`. -/
theorem fibQ_pow (n : ℕ) (hn : 1 ≤ n) :
    fibQ ^ n =
      Matrix.of ![![(Nat.fib (n + 1) : ℤ), (Nat.fib n : ℤ)],
                  ![(Nat.fib n : ℤ), (Nat.fib (n - 1) : ℤ)]] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fibQ, Nat.fib_two]
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [fibQ, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

/-- Determinant of the Fibonacci generator matrix: `det(Q) = -1`. -/
theorem det_fibQ : fibQ.det = -1 := by
  rw [Matrix.det_fin_two]
  simp [fibQ]

/-- Determinant of `Q ^ n` equals `(-1) ^ n` (unimodularity over `ℤ`). -/
theorem det_fibQ_pow (n : ℕ) : (fibQ ^ n).det = (-1 : ℤ) ^ n := by
  rw [Matrix.det_pow, det_fibQ]

/-- Cassini's identity derived from `det(Q ^ n) = (-1) ^ n`:
`F_{n+1} F_{n-1} - F_n² = (-1) ^ n` for all `n ≥ 1`. -/
theorem cassini_identity (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  have h := det_fibQ_pow n
  rw [fibQ_pow n hn, Matrix.det_fin_two] at h
  simpa [sq] using h

/-- `det(Q ^ n)` is a unit in `ℤ` for every `n : ℕ`. -/
theorem isUnit_det_fibQ_pow (n : ℕ) : IsUnit (fibQ ^ n).det := by
  rw [det_fibQ_pow]
  exact isUnit_neg_one.pow n

/-- Explicit integer inverse `(Q ^ n)⁻¹` of the Fibonacci matrix power `Q ^ n`
(`main.tex:264`). -/
def fibQPowInv (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if n = 0 then 1
  else
    ((-1 : ℤ) ^ n) •
      Matrix.of ![![(Nat.fib (n - 1) : ℤ), -(Nat.fib n : ℤ)],
                  ![-(Nat.fib n : ℤ), (Nat.fib (n + 1) : ℤ)]]

/-- Right inverse law over `ℤ`: `Q ^ n * fibQPowInv n = 1`. -/
theorem fibQ_pow_mul_inv (n : ℕ) : fibQ ^ n * fibQPowInv n = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fibQPowInv]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hcas := cassini_identity n hn1
    have hsq : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
      rw [← mul_pow]
      norm_num
    rw [fibQ_pow n hn1]
    unfold fibQPowInv
    simp only [hn, ↓reduceIte]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        smul_eq_mul]
      calc
        _ = (-1) ^ n * ((Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2) := by
          ring
        _ = (-1) ^ n * (-1) ^ n := by rw [hcas]
        _ = 1 := hsq
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      change _ = (0 : ℤ)
      ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      change _ = (0 : ℤ)
      ring
    · simp only [Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
        smul_eq_mul]
      calc
        _ = (-1) ^ n * ((Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2) := by
          ring
        _ = (-1) ^ n * (-1) ^ n := by rw [hcas]
        _ = 1 := hsq

/-- Left inverse law over `ℤ`: `fibQPowInv n * Q ^ n = 1`. -/
theorem fibQPowInv_mul_pow (n : ℕ) : fibQPowInv n * fibQ ^ n = 1 := by
  have hunit : IsUnit (fibQ ^ n) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_fibQ_pow n)
  have hright := fibQ_pow_mul_inv n
  have hinv : (fibQ ^ n)⁻¹ = fibQPowInv n := Matrix.inv_eq_right_inv hright
  rw [← hinv]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_fibQ_pow n)

/-- Compatibility of powers of `fibQRing R` with integer cast mapping:
`(fibQRing R) ^ n = (fibQ ^ n).map (Int.castRingHom R)`. -/
theorem fibQRing_pow_eq_map (R : Type*) [CommRing R] (n : ℕ) :
    (fibQRing R) ^ n = (fibQ ^ n).map (Int.castRingHom R) := by
  unfold fibQRing
  simpa using (RingHom.map_pow ((Int.castRingHom R).mapMatrix) fibQ n).symm

/-- Right inverse law over any commutative ring `R` (`ℚ`, `ℝ`, etc.):
`(fibQRing R) ^ n * (fibQPowInv n).map Int.cast = 1`. -/
theorem fibQRing_pow_mul_inv (R : Type*) [CommRing R] (n : ℕ) :
    (fibQRing R) ^ n * (fibQPowInv n).map Int.cast = 1 := by
  let f : ℤ →+* R := Int.castRingHom R
  rw [fibQRing_pow_eq_map R n]
  have hmul : (fibQ ^ n).map f * (fibQPowInv n).map f = (fibQ ^ n * fibQPowInv n).map f :=
    (Matrix.map_mul (f := f)).symm
  change (fibQ ^ n).map f * (fibQPowInv n).map f = 1
  rw [hmul, fibQ_pow_mul_inv n]
  exact Matrix.map_one f (map_zero f) (map_one f)

/-- `det((fibQRing R) ^ n)` is a unit in any commutative ring `R`. -/
theorem isUnit_det_fibQRing_pow (R : Type*) [CommRing R] (n : ℕ) :
    IsUnit ((fibQRing R) ^ n).det := by
  have h := fibQRing_pow_mul_inv R n
  have hdet : ((fibQRing R) ^ n).det * ((fibQPowInv n).map (Int.cast : ℤ → R)).det = 1 := by
    rw [← Matrix.det_mul, h, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩

/-- Explicit inverse formula in any commutative ring `R`:
`((fibQRing R) ^ n)⁻¹ = (fibQPowInv n).map Int.cast`. -/
theorem fibQRing_pow_inv (R : Type*) [CommRing R] (n : ℕ) :
    ((fibQRing R) ^ n)⁻¹ = (fibQPowInv n).map Int.cast :=
  Matrix.inv_eq_right_inv (fibQRing_pow_mul_inv R n)

/-! ### Sections 9 & 11: 2D Rotation Matrix and Orthogonal Matrices (`main.tex:246-252, 278-284`) -/

/-- The 2D counterclockwise rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`
(`main.tex:246-248, 279-281`). -/
noncomputable def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Bridge to `TauCeti`'s `Matrix.SpecialLinearGroup.rotation`: the paper's counterclockwise
rotation `rotMatrix θ` coincides with `Matrix.SpecialLinearGroup.rotation (-θ)`. -/
theorem rotMatrix_eq_tauCeti_rotation_neg (θ : ℝ) :
    rotMatrix θ = (Matrix.SpecialLinearGroup.rotation (-θ) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.SpecialLinearGroup.coe_rotation, Real.cos_neg, Real.sin_neg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix]

/-- Determinant of the 2D rotation matrix is `1` (`main.tex:281, 283`). -/
theorem det_rotMatrix (θ : ℝ) : (rotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h := Real.cos_sq_add_sin_sq θ
  linarith

/-- Non-singularity of the 2D rotation matrix: `det(R(θ)) ≠ 0` for all `θ ∈ ℝ`
(`main.tex:281`). -/
theorem det_rotMatrix_ne_zero (θ : ℝ) : (rotMatrix θ).det ≠ 0 := by
  rw [det_rotMatrix]
  norm_num

/-- `rotMatrix θ` lies in the special orthogonal group `SO(2, ℝ)` (`main.tex:283`). -/
theorem rotMatrix_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMatrix θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  refine ⟨rfl, ?_, ?_⟩
  · simp [rotMatrix]
  · simp only [rotMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
    exact Real.cos_sq_add_sin_sq θ

/-- `rotMatrix θ` lies in the orthogonal group `O(2, ℝ)` (`main.tex:283`). -/
theorem rotMatrix_mem_orthogonalGroup (θ : ℝ) :
    rotMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  (Matrix.mem_specialOrthogonalGroup_iff.mp (rotMatrix_mem_specialOrthogonalGroup θ)).1

/-- Orthogonal matrix characterization (`main.tex:283`): a matrix `A` is orthogonal iff
`Aᵀ * A = 1 ∧ A * Aᵀ = 1`. -/
theorem mem_orthogonalGroup_iff_transpose_mul {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (A : Matrix n n R) :
    A ∈ Matrix.orthogonalGroup n R ↔ Aᵀ * A = 1 ∧ A * Aᵀ = 1 := by
  constructor
  · intro h
    exact ⟨(Matrix.mem_orthogonalGroup_iff' n R).mp h, (Matrix.mem_orthogonalGroup_iff n R).mp h⟩
  · intro h
    exact (Matrix.mem_orthogonalGroup_iff n R).mpr h.2

/-- For any orthogonal matrix `A`, `A⁻¹ = Aᵀ` (`main.tex:283-284`). -/
theorem orthogonalGroup_inv_eq_transpose {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {A : Matrix n n R} (hA : A ∈ Matrix.orthogonalGroup n R) : A⁻¹ = Aᵀ :=
  Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff n R).mp hA)

/-- Orthogonality of `rotMatrix θ`: `R(θ) * R(θ)ᵀ = 1` (`main.tex:283`). -/
theorem rotMatrix_mul_transpose (θ : ℝ) : rotMatrix θ * (rotMatrix θ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (rotMatrix_mem_orthogonalGroup θ)

/-- Orthogonality of `rotMatrix θ`: `R(θ)ᵀ * R(θ) = 1` (`main.tex:283`). -/
theorem transpose_mul_rotMatrix (θ : ℝ) : (rotMatrix θ)ᵀ * rotMatrix θ = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (rotMatrix_mem_orthogonalGroup θ)

/-- Inverse of a rotation matrix equals its transpose: `R(θ)⁻¹ = R(θ)ᵀ` (`main.tex:283-284`). -/
theorem rotMatrix_inv_eq_transpose (θ : ℝ) : (rotMatrix θ)⁻¹ = (rotMatrix θ)ᵀ :=
  orthogonalGroup_inv_eq_transpose (rotMatrix_mem_orthogonalGroup θ)

/-- Transpose of `R(θ)` equals `R(-θ)`. -/
theorem rotMatrix_transpose_eq_neg (θ : ℝ) : (rotMatrix θ)ᵀ = rotMatrix (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMatrix]

/-- Integer quarter-turn rotation matrix for `θ = m * π / 2` (`main.tex:246, 281`). -/
def quarterTurnMatrix (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  match m % 4 with
  | 0 => Matrix.of ![![1, 0], ![0, 1]]
  | 1 => Matrix.of ![![0, -1], ![1, 0]]
  | 2 => Matrix.of ![![-1, 0], ![0, -1]]
  | _ => Matrix.of ![![0, 1], ![-1, 0]]

/-- Every quarter-turn matrix `quarterTurnMatrix m` is orthogonal over `ℤ`:
`R * Rᵀ = 1`. -/
theorem quarterTurnMatrix_mul_transpose (m : ℤ) :
    quarterTurnMatrix m * (quarterTurnMatrix m)ᵀ = 1 := by
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h | h | h | h <;>
    (unfold quarterTurnMatrix; rw [h]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- Every quarter-turn matrix `quarterTurnMatrix m` realizes `rotMatrix (m * π / 2)`
(`main.tex:246, 281`). -/
theorem quarterTurnMatrix_cast_eq_rotMatrix (m : ℤ) :
    (quarterTurnMatrix m).map (Int.cast : ℤ → ℝ) = rotMatrix ((m : ℝ) * Real.pi / 2) := by
  have hdiv : m = 4 * (m / 4) + m % 4 := by omega
  have hang : (m : ℝ) * Real.pi / 2 =
      ((m % 4 : ℤ) : ℝ) * Real.pi / 2 + ((m / 4 : ℤ) : ℝ) * (2 * Real.pi) := by
    have hcast : (m : ℝ) = 4 * ((m / 4 : ℤ) : ℝ) + ((m % 4 : ℤ) : ℝ) := by exact_mod_cast hdiv
    rw [hcast]
    ring
  have hcos : Real.cos ((m : ℝ) * Real.pi / 2) = Real.cos (((m % 4 : ℤ) : ℝ) * Real.pi / 2) := by
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hsin : Real.sin ((m : ℝ) * Real.pi / 2) = Real.sin (((m % 4 : ℤ) : ℝ) * Real.pi / 2) := by
    rw [hang, Real.sin_add_int_mul_two_pi]
  have hmod : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · unfold quarterTurnMatrix
    rw [h] at hcos hsin ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, hcos, hsin]
  · unfold quarterTurnMatrix
    rw [h] at hcos hsin ⊢
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, hcos, hsin]
  · unfold quarterTurnMatrix
    rw [h] at hcos hsin ⊢
    have h2 : (2 : ℝ) * Real.pi / 2 = Real.pi := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, hcos, hsin, h2]
  · unfold quarterTurnMatrix
    rw [h] at hcos hsin ⊢
    have h3 : (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMatrix, hcos, hsin, h3, Real.cos_add, Real.sin_add]

/-- Integral values of `cos θ` and `sin θ` lie strictly in `{-1, 0, 1}` (`main.tex:281`). -/
theorem int_cos_sin_mem_negOne_zero_one (θ : ℝ) :
    (∀ a : ℤ, Real.cos θ = a → a = -1 ∨ a = 0 ∨ a = 1) ∧
    (∀ b : ℤ, Real.sin θ = b → b = -1 ∨ b = 0 ∨ b = 1) := by
  constructor
  · intro a ha
    have hlo : (-1 : ℝ) ≤ (a : ℝ) := ha ▸ Real.neg_one_le_cos θ
    have hhi : (a : ℝ) ≤ 1 := ha ▸ Real.cos_le_one θ
    have hlo' : (-1 : ℤ) ≤ a := by exact_mod_cast hlo
    have hhi' : a ≤ 1 := by exact_mod_cast hhi
    omega
  · intro b hb
    have hlo : (-1 : ℝ) ≤ (b : ℝ) := hb ▸ Real.neg_one_le_sin θ
    have hhi : (b : ℝ) ≤ 1 := hb ▸ Real.sin_le_one θ
    have hlo' : (-1 : ℤ) ≤ b := by exact_mod_cast hlo
    have hhi' : b ≤ 1 := by exact_mod_cast hhi
    omega

/-- Exact characterization of integer-valued 2D rotation matrices (`main.tex:246, 281`):
`rotMatrix θ` has integer entries if and only if `θ = m * π / 2` for some integer `m`. -/
theorem rotMatrix_int_entries_iff_quarter_turn (θ : ℝ) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.map (Int.cast : ℤ → ℝ) = rotMatrix θ) ↔
      ∃ m : ℤ, θ = (m : ℝ) * Real.pi / 2 := by
  constructor
  · rintro ⟨A, hA⟩
    have hcos : Real.cos θ = (A 0 0 : ℝ) := by
      have h00 := congr_fun (congr_fun hA 0) 0
      simpa [rotMatrix] using h00.symm
    have hsin : Real.sin θ = (A 1 0 : ℝ) := by
      have h10 := congr_fun (congr_fun hA 1) 0
      simpa [rotMatrix] using h10.symm
    have hsq : (A 0 0 : ℝ) ^ 2 + (A 1 0 : ℝ) ^ 2 = 1 := by
      rw [← hcos, ← hsin]
      exact Real.cos_sq_add_sin_sq θ
    have hsqZ : A 0 0 ^ 2 + A 1 0 ^ 2 = 1 := by exact_mod_cast hsq
    have ha := (int_cos_sin_mem_negOne_zero_one θ).1 (A 0 0) hcos
    have hb := (int_cos_sin_mem_negOne_zero_one θ).2 (A 1 0) hsin
    rcases ha with ha | ha | ha
    · have hb0 : A 1 0 = 0 := by nlinarith
      have hsin0 : Real.sin θ = 0 := by rw [hsin, hb0]; simp
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      refine ⟨2 * k, ?_⟩
      push_cast
      linarith
    · have hcos0 : Real.cos θ = 0 := by rw [hcos, ha]; simp
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      refine ⟨2 * k + 1, ?_⟩
      push_cast
      linarith
    · have hb0 : A 1 0 = 0 := by nlinarith
      have hsin0 : Real.sin θ = 0 := by rw [hsin, hb0]; simp
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin0
      refine ⟨2 * k, ?_⟩
      push_cast
      linarith
  · rintro ⟨m, rfl⟩
    exact ⟨quarterTurnMatrix m, quarterTurnMatrix_cast_eq_rotMatrix m⟩

/-! ### Section 11: Gram Matrices & Odd-Order Skew-Symmetric Matrices (`main.tex:285-297`) -/

/-- For an `m × n` matrix `M`, the Gram product `Mᵀ * M` is a symmetric matrix of order `n × n`
(correcting the `m × m` dimension typo in `main.tex:285`; see `README.md`
`## Formalization Notes`). -/
theorem isSymm_transpose_mul_self_order {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) R) : (Mᵀ * M).IsSymm :=
  Matrix.isSymm_transpose_mul_self M

/-- For an `m × n` matrix `M`, the outer product `M * Mᵀ` is a symmetric matrix of order `m × m`
(`main.tex:285`). -/
theorem isSymm_mul_transpose_self_order {m n : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin m) (Fin n) R) : (M * Mᵀ).IsSymm :=
  Matrix.isSymm_mul_transpose_self M

/-- Sharp invertibility criterion for `Mᵀ * M` over `ℝ`: for an `m × n` real matrix `M`,
the `n × n` symmetric product `Mᵀ * M` is invertible iff `M` has full column rank
(`Function.Injective M.mulVec`, equivalently `LinearIndependent ℝ M.col`). -/
theorem isUnit_transpose_mul_self_iff_injective {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    IsUnit (Mᵀ * M) ↔ Function.Injective M.mulVec := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  constructor
  · intro hinj v₁ v₂ h
    apply hinj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]
  · intro hinj
    rw [show (Mᵀ * M).mulVec = (Mᵀ * M).toLin' from rfl]
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdot : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
      calc
        (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = (M *ᵥ v) ᵥ* M ⬝ᵥ v := Matrix.dotProduct_mulVec (M *ᵥ v) M v
        _ = (Mᵀ *ᵥ (M *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = v ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ v)) := dotProduct_comm _ _
        _ = v ⬝ᵥ ((Mᵀ * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = v ⬝ᵥ 0 := by rw [show (Mᵀ * M) *ᵥ v = 0 from hv]
        _ = 0 := dotProduct_zero v
    have hMv : M *ᵥ v = 0 := by
      ext i
      have hsum : ∑ j : Fin m, (M *ᵥ v) j ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hsq0 : (M *ᵥ v) i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hsq0
    exact hinj (by rw [hMv, Matrix.mulVec_zero])

/-- Singularity obstruction for rectangular key generation (`main.tex:285`): whenever `m < n`,
the `n × n` symmetric matrix `Mᵀ * M` is singular (`det(Mᵀ * M) = 0`) and cannot serve as an
invertible key matrix `K`. -/
theorem det_transpose_mul_self_eq_zero_of_lt {m n : ℕ} (hmn : m < n)
    (M : Matrix (Fin m) (Fin n) ℝ) : (Mᵀ * M).det = 0 := by
  by_contra hne
  have hunit : IsUnit (Mᵀ * M) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  have hinj : Function.Injective M.toLin' :=
    (isUnit_transpose_mul_self_iff_injective M).mp hunit
  have hle : Module.finrank ℝ (Fin n → ℝ) ≤ Module.finrank ℝ (Fin m → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

/-- Concrete non-degenerate `1 × 2` witness illustrating the `m < n` singularity obstruction
for `main.tex:285`: `M = [[1, 2]]` is nonzero, `Mᵀ * M` is a symmetric `2 × 2` matrix, yet
`det(Mᵀ * M) = 0`. -/
theorem transpose_mul_self_singular_1x2_witness :
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    M ≠ 0 ∧ (Mᵀ * M).IsSymm ∧ (Mᵀ * M).det = 0 := by
  intro M
  refine ⟨?_, Matrix.isSymm_transpose_mul_self M,
    det_transpose_mul_self_eq_zero_of_lt (by decide : 1 < 2) M⟩
  intro h0
  have h := congr_fun (congr_fun h0 0) 0
  simp [M] at h

/-- Odd-order skew-symmetric matrix singularity (`main.tex:287-297`): every skew-symmetric matrix
(`Mᵀ = -M`) of odd order over a commutative ring with `2` regular has determinant `0`, proved
directly via Section 10's determinant properties `det_transpose_eq` and `det_smul_eq`. -/
theorem det_eq_zero_of_odd_skewSymm {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (h2 : IsSMulRegular R (2 : R)) (hn : Odd (Fintype.card n)) {M : Matrix n n R}
    (hM : Mᵀ = -M) : M.det = 0 := by
  have hdet : M.det = -M.det := by
    calc
      M.det = Mᵀ.det := det_transpose_eq M
      _ = (-M).det := by rw [hM]
      _ = ((-1 : R) • M).det := by rw [neg_one_smul]
      _ = (-1 : R) ^ Fintype.card n * M.det := det_smul_eq M (-1)
      _ = (-1 : R) * M.det := by rw [hn.neg_one_pow]
      _ = -M.det := by ring
  have h2det : (2 : R) • M.det = (2 : R) • (0 : R) := by
    simp only [smul_eq_mul, mul_zero]
    have hadd : M.det + M.det = 0 := by
      calc
        M.det + M.det = M.det + (-M.det) := by nth_rw 2 [hdet]
        _ = 0 := add_neg_cancel M.det
    simpa [two_mul] using hadd
  exact h2 h2det

/-- Characteristic-zero specialization of odd-order skew-symmetric singularity
(`main.tex:287-297`), covering `ℤ`, `ℚ`, and `ℝ`. -/
theorem det_eq_zero_of_odd_skewSymm_charZero {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [NoZeroDivisors R] [CharZero R] (hn : Odd (Fintype.card n))
    {M : Matrix n n R} (hM : Mᵀ = -M) : M.det = 0 := by
  refine det_eq_zero_of_odd_skewSymm ?_ hn hM
  intro a b hab
  simp only [smul_eq_mul] at hab
  exact mul_left_cancel₀ (by norm_num : (2 : R) ≠ 0) hab

/-! ### Section 12: Automated Key Matrix Generation via Column Independence (`main.tex:299-317`) -/

/-- The column-independence linear system of Section 12 (`main.tex:304-316`): for a `2 × 2` matrix
`K`, `k₁ • col 0 + k₂ • col 1 = 0` holds iff `k₁ K₀₀ + k₂ K₀₁ = 0 ∧ k₁ K₁₀ + k₂ K₁₁ = 0`. -/
theorem col_linearComb_eq_zero_iff {R : Type*} [CommRing R] (K : Matrix (Fin 2) (Fin 2) R)
    (k₁ k₂ : R) :
    K *ᵥ ![k₁, k₂] = 0 ↔ k₁ * K 0 0 + k₂ * K 0 1 = 0 ∧ k₁ * K 1 0 + k₂ * K 1 1 = 0 := by
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    exact ⟨by linear_combination h0, by linear_combination h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      linear_combination h0
    · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      linear_combination h1

/-- Column independence of a `2 × 2` matrix over any commutative ring `R` is equivalent to the
trivial-solution criterion of Section 12 (`main.tex:307-316`). -/
theorem colIndep2x2_iff_linearSystem {R : Type*} [CommRing R] (K : Matrix (Fin 2) (Fin 2) R) :
    LinearIndependent R K.col ↔
      ∀ k₁ k₂ : R, k₁ * K 0 0 + k₂ * K 0 1 = 0 → k₁ * K 1 0 + k₂ * K 1 1 = 0 →
        k₁ = 0 ∧ k₂ = 0 := by
  rw [← Matrix.mulVec_injective_iff]
  constructor
  · intro hinj k₁ k₂ h0 h1
    have hvec : K *ᵥ ![k₁, k₂] = K *ᵥ 0 := by
      rw [Matrix.mulVec_zero, (col_linearComb_eq_zero_iff K k₁ k₂).mpr ⟨h0, h1⟩]
    have heq := hinj hvec
    exact ⟨congr_fun heq 0, congr_fun heq 1⟩
  · intro h v₁ v₂ hv
    have hsub : K *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hpair : v₁ - v₂ = ![v₁ 0 - v₂ 0, v₁ 1 - v₂ 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hpair, col_linearComb_eq_zero_iff] at hsub
    obtain ⟨h0, h1⟩ := h (v₁ 0 - v₂ 0) (v₁ 1 - v₂ 1) hsub.1 hsub.2
    ext i
    fin_cases i
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1

/-- Section 12 main criterion (`main.tex:300-316`): over any integral domain `R` (in particular
`ℤ`, `ℚ`, and `ℝ`), a `2 × 2` matrix `K` has linearly independent columns if and only if
`det(K) ≠ 0` (non-singularity). -/
theorem colIndep2x2_iff_det_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (K : Matrix (Fin 2) (Fin 2) R) :
    LinearIndependent R K.col ↔ K.det ≠ 0 := by
  rw [colIndep2x2_iff_linearSystem, Matrix.det_fin_two]
  constructor
  · intro hind hdet
    by_cases h01 : K 0 1 = 0
    · by_cases h11 : K 1 1 = 0
      · have h0 := hind 0 1 (by rw [h01]; ring) (by rw [h11]; ring)
        exact one_ne_zero h0.2
      · have h1 := hind (K 1 1) (-K 1 0) (by rw [h01] at hdet ⊢; linear_combination hdet) (by ring)
        exact h11 h1.1
    · have h1 := hind (K 0 1) (-K 0 0) (by ring) (by linear_combination -hdet)
      exact h01 h1.1
  · intro hdet k₁ k₂ h0 h1
    have hk1 : k₁ * (K 0 0 * K 1 1 - K 0 1 * K 1 0) = 0 := by
      linear_combination K 1 1 * h0 - K 0 1 * h1
    have hk2 : k₂ * (K 0 0 * K 1 1 - K 0 1 * K 1 0) = 0 := by
      linear_combination -K 1 0 * h0 + K 0 0 * h1
    exact ⟨(mul_eq_zero.mp hk1).resolve_right hdet, (mul_eq_zero.mp hk2).resolve_right hdet⟩

/-- Over any field `F` (`ℚ`, `ℝ`), column independence of a `2 × 2` key matrix `K` is equivalent
to invertibility (`IsUnit K`, `main.tex:300-316`). -/
theorem colIndep2x2_iff_isUnit {F : Type*} [Field F] (K : Matrix (Fin 2) (Fin 2) F) :
    LinearIndependent F K.col ↔ IsUnit K := by
  rw [colIndep2x2_iff_det_ne_zero, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Bridge from integer key generation to real decryption (`main.tex:300-316`): if an integer
`2 × 2` key matrix `K` has linearly independent columns over `ℤ`, then its real cast is
invertible (`det ≠ 0`) and usable in decryption. -/
theorem isUnit_map_real_of_colIndep2x2_int {K : Matrix (Fin 2) (Fin 2) ℤ}
    (hK : LinearIndependent ℤ K.col) :
    IsUnit (K.map (Int.cast : ℤ → ℝ)).det := by
  have hdetZ : K.det ≠ 0 := (colIndep2x2_iff_det_ne_zero K).mp hK
  have hdetR : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) := by
    exact (RingHom.map_det (Int.castRingHom ℝ) K).symm
  rw [hdetR, isUnit_iff_ne_zero]
  exact_mod_cast hdetZ

end Papers.arxiv_2212_12300
