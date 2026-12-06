module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Joshua Miller,
   Jean-Baptiste Jeannin, "Formalization of Asymptotic Convergence for Stationary Iterative
   Methods", arXiv:2202.05587v3, https://arxiv.org/abs/2202.05587v3. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix

import PaperLib.Analysis.Matrix.OperatorNormFrobenius

/-!
# Preliminaries: Complex Modulus, Conjugates, and Vector/Matrix Norms

This module formalizes the foundational complex number, complex matrix, vector norm, and
matrix norm definitions and lemmas from Sections 4.1--4.2 (Tables 1--4) of Tekriwal, Miller,
and Jeannin (`arXiv:2202.05587v3`), bridged to Mathlib's `Norm ℂ`, `EuclideanSpace`,
`Matrix.Norms.L2Operator`, and `Matrix.Norms.Frobenius`.

## Main declarations

- **Complex modulus (Table 1)**: `cMod`, `cMod_def`, `cMod_eq_norm`, `cMod_zero`, `cMod_nonneg`,
  `cMod_pos_of_ne_zero`, `cMod_eq_zero_iff`, `cMod_mul`, `cMod_div`, `cMod_ne_zero`, `cMod_one`,
  `cMod_pow`, `cMod_add_le`, `cMod_inv`, `cMod_mul_sq`, `cMod_neg`, `cMod_sum_le`, `cMod_ofReal`.
- **Complex conjugates and matrices (Table 2)**: `conjc`, `conjc_def`, `conjc_eq_star`,
  `conjc_zero`, `conjc_one`, `conjc_neg`, `conjc_sub`, `conjc_ofReal`, `conjc_mul`, `conjc_add`,
  `cMod_conjc`, `conjc_conjc`, `conjc_mul_self`, `mul_conjc_self`, `re_add_re_conjc`,
  `conjc_sum`, `transposeC`, `transposeC_def`, `transposeC_apply`, `transposeC_eq_transpose`,
  `conjugateMat`, `conjugateMat_def`, `conjugateMat_apply`, `conjugateMat_eq_map`,
  `conjugateTransposeC`, `conjugateTransposeC_def`, `conjugateTransposeC_apply`,
  `conjugateTransposeC_eq_conjTranspose`, `conjugateTransposeC_zero`, `conjugateTransposeC_one`,
  `conjugateTransposeC_add`, `conjugateTransposeC_sub`, `conjugateTransposeC_neg`, `scalMatC`,
  `scalMatC_def`, `scalMatC_apply`, `scalMatC_eq_smul`, `conj_scal_mat_mul`, `conj_matrix_mul`,
  `conj_of_conj`, `conjugateTransposeC_replicateCol_mul_mulVec`.
- **Real-to-complex coercions and coordinate basis**: `RtoCMat`, `RtoCMat_def`, `RtoCMat_apply`,
  `RtoCMat_zero`, `RtoCMat_one`, `RtoCMat_add`, `RtoCMat_neg`, `RtoCMat_sub`, `RtoCMat_smul`,
  `RtoCMat_mul`, `RtoCMat_pow`, `RtoCMat_transpose`, `RtoCMat_conjTranspose`,
  `RtoCMat_isHermitian_iff`, `RtoCMat_isHermitian`, `RtoCMat_inj`, `RtoCMat_eq_zero_iff`,
  `RtoCMat_det`, `RtoCMat_isUnit_iff`, `RtoCMat_inv`, `RtoCVec`, `RtoCVec_def`, `RtoCVec_apply`,
  `RtoCVec_zero`, `RtoCVec_add`, `RtoCVec_sub`, `RtoCVec_neg`, `RtoCVec_smul`, `RtoCVec_mulVec`,
  `RtoCVec_inj`, `RtoCVec_eq_zero_iff`, `eVec`, `eVec_def`, `eVec_apply`, `eVec_apply_self`,
  `eVec_apply_ne`, `eVec_eq_single`, `eVec_ne_zero`, `norm_eVec`, `vec_eq_sum_smul_eVec`.
- **Vector 2-norms (Table 3)**: `vecNorm`, `vecNorm_def`, `vecNorm_eq_norm`,
  `vecNorm_eq_vecNormC`, `vecNorm_nonneg`, `vecNorm_zero`, `vecNorm_eq_zero_iff`, `vecNorm_smul`,
  `vecNorm_add_le`, `abs_apply_le_vecNorm`, `vecNormC`, `vecNormC_def`, `vecNormC_eq_norm`,
  `vecNormC_zero`, `vecNormC_nonneg`, `vecNormC_smul`, `vecNormC_add_le`,
  `vecNormC_ne_zero_of_ne_zero`, `vecNormC_eq_zero_iff`, `vecNormC_pos_of_ne_zero`,
  `vecNormC_eVec`, `vecNormC_sum_le`, `abs_apply_le_vecNormC`.
- **Matrix 2-norm and Frobenius norm (Table 4)**: `matrixNorm`, `matrixNorm_def`, `matFrobNorm`,
  `matFrobNorm_def`, `matFrobNorm_nonneg`, `matFrobNorm_sq`, `matFrobNorm_eq_frobeniusNorm`,
  `cMod_apply_le_matFrobNorm`, `matrixNorm_isFinite`, `matrixNorm_eq_l2OpNorm`,
  `matrixNorm_nonneg`, `matrixNorm_compat`, `matrixNorm_mulVec_le`, `matrixNorm_mul_le`,
  `matrixNorm_le_matFrobNorm`, `matrixNorm_le_matFrobNorm'`, `matrixNorm_zero`, `matrixNorm_one`,
  `matrixNorm_smul`, `matrixNorm_add_le`, `matrixNorm_pow_le`, `matrixNorm_eq_zero_iff`,
  `matFrobNorm_zero`, `matFrobNorm_one`, `matFrobNorm_smul`, `matFrobNorm_mul_le`,
  `matFrobNorm_le_sqrt_mul_matrixNorm`.

## Source correspondence

- `arXiv:2202.05587v3`, Sections 4.1--4.2 (`samplepaper.tex:293-585`):
  - Table 1 (`samplepaper.tex:306-392`): `cMod_zero`, `cMod_nonneg`, `cMod_mul`, `cMod_div`,
    `cMod_ne_zero`, `cMod_one`, `cMod_pow`, `cMod_add_le`, `cMod_inv`, `cMod_mul_sq`, `cMod_neg`,
    `cMod_sum_le`.
  - Table 2 (`samplepaper.tex:396-447`): `conjc_mul`, `conjc_add`, `cMod_conjc`, `conjc_conjc`,
    `conjc_mul_self`, `re_add_re_conjc`, `conjc_sum`.
  - Complex matrix operations (`samplepaper.tex:395`): `conj_scal_mat_mul`, `conj_matrix_mul`,
    `conj_of_conj`, `RtoCMat`, `RtoCVec`, `eVec`.
  - Table 3 (`samplepaper.tex:491-529`): `vecNormC_nonneg`, `vecNormC_smul`, `vecNormC_add_le`,
    `vecNormC_ne_zero_of_ne_zero`.
  - Table 4 (`samplepaper.tex:531-572`) and `matrix_norm_is_finite` (`samplepaper.tex:575`):
    `matrixNorm_nonneg`, `matrixNorm_compat`, `matrixNorm_mul_le`, `matrixNorm_le_matFrobNorm`,
    `matrixNorm_isFinite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_05587

open scoped Matrix

/-! ### 1. Complex Modulus (Table 1) -/

section ComplexModulus

/-- The modulus `√(x.re ^ 2 + x.im ^ 2)` of a complex number `x : ℂ`. -/
noncomputable def cMod (x : ℂ) : ℝ := Real.sqrt (x.re ^ 2 + x.im ^ 2)

/-- Definitional formula for `cMod`. -/
theorem cMod_def (x : ℂ) : cMod x = Real.sqrt (x.re ^ 2 + x.im ^ 2) := by rfl

/-- Bridge equating `cMod x` with Mathlib's norm `‖x‖` on `ℂ`. -/
@[simp, grind =]
theorem cMod_eq_norm (x : ℂ) : cMod x = ‖x‖ := by
  have hsq : x.re ^ 2 + x.im ^ 2 = ‖x‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [cMod_def, hsq, Real.sqrt_sq (norm_nonneg x)]

/-- The modulus of `0 : ℂ` is `0`. -/
theorem cMod_zero : cMod 0 = 0 := by simp

/-- The modulus of any complex number is nonnegative. -/
theorem cMod_nonneg (x : ℂ) : 0 ≤ cMod x := by
  rw [cMod_eq_norm]
  exact norm_nonneg x

/-- If `x ≠ 0`, then `0 < cMod x`. -/
theorem cMod_pos_of_ne_zero {x : ℂ} (hx : x ≠ 0) : 0 < cMod x := by
  rw [cMod_eq_norm]
  exact norm_pos_iff.mpr hx

/-- `cMod x = 0` if and only if `x = 0`. -/
theorem cMod_eq_zero_iff (x : ℂ) : cMod x = 0 ↔ x = 0 := by
  rw [cMod_eq_norm, norm_eq_zero]

/-- Multiplicativity of `cMod`: `cMod (x * y) = cMod x * cMod y`. -/
theorem cMod_mul (x y : ℂ) : cMod (x * y) = cMod x * cMod y := by
  simp only [cMod_eq_norm, norm_mul]

/-- The modulus of `1 : ℂ` is `1`. -/
theorem cMod_one : cMod 1 = 1 := by simp

/-- For nonzero `x : ℂ`, `cMod x⁻¹ = (cMod x)⁻¹`. -/
theorem cMod_inv {x : ℂ} (hx : x ≠ 0) : cMod x⁻¹ = (cMod x)⁻¹ := by
  have hmul : cMod x * cMod x⁻¹ = 1 := by
    rw [← cMod_mul, mul_inv_cancel₀ hx, cMod_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- For `x : ℂ` and nonzero `y : ℂ`, `cMod (x / y) = cMod x / cMod y`. -/
theorem cMod_div (x : ℂ) {y : ℂ} (hy : y ≠ 0) : cMod (x / y) = cMod x / cMod y := by
  rw [div_eq_mul_inv, cMod_mul, cMod_inv hy, div_eq_mul_inv]

/-- If `x ≠ 0`, then `cMod x ≠ 0`. -/
theorem cMod_ne_zero {x : ℂ} (hx : x ≠ 0) : cMod x ≠ 0 :=
  (cMod_pos_of_ne_zero hx).ne'

/-- Power compatibility of `cMod`: `cMod (x ^ n) = cMod x ^ n`. -/
theorem cMod_pow (x : ℂ) (n : ℕ) : cMod (x ^ n) = cMod x ^ n := by
  simp only [cMod_eq_norm, norm_pow]

/-- Triangle inequality for `cMod`: `cMod (a + b) ≤ cMod a + cMod b`. -/
theorem cMod_add_le (a b : ℂ) : cMod (a + b) ≤ cMod a + cMod b := by
  simp only [cMod_eq_norm]
  exact norm_add_le a b

/-- Squared multiplicativity for `cMod`: `cMod (x * y) ^ 2 = cMod x ^ 2 * cMod y ^ 2`. -/
theorem cMod_mul_sq (x y : ℂ) : cMod (x * y) ^ 2 = cMod x ^ 2 * cMod y ^ 2 := by
  rw [cMod_mul, mul_pow]

/-- Negation invariance for `cMod`: `cMod (-x) = cMod x`. -/
theorem cMod_neg (x : ℂ) : cMod (-x) = cMod x := by simp

/-- Finite-sum triangle inequality for `cMod` over `Fin (n + 1)`. -/
theorem cMod_sum_le {n : ℕ} (u : Fin (n + 1) → ℂ) :
    cMod (∑ j : Fin (n + 1), u j) ≤ ∑ j : Fin (n + 1), cMod (u j) := by
  simp only [cMod_eq_norm]
  exact norm_sum_le Finset.univ u

/-- Modulus of a coerced real scalar: `cMod (r : ℂ) = |r|`. -/
theorem cMod_ofReal (r : ℝ) : cMod (r : ℂ) = |r| := by
  rw [cMod_eq_norm, Complex.norm_real, Real.norm_eq_abs]

end ComplexModulus

/-! ### 2. Complex Conjugates and Complex Matrix Operations (Table 2) -/

section ComplexConjugate

/-- Complex conjugation `starRingEnd ℂ x`. -/
def conjc (x : ℂ) : ℂ := starRingEnd ℂ x

/-- Definitional formula for `conjc`. -/
theorem conjc_def (x : ℂ) : conjc x = starRingEnd ℂ x := by rfl

/-- Bridge equating `conjc x` with `star x`. -/
@[simp, grind =]
theorem conjc_eq_star (x : ℂ) : conjc x = star x := by rfl

/-- Conjugate of `0 : ℂ`. -/
theorem conjc_zero : conjc 0 = 0 := by simp

/-- Conjugate of `1 : ℂ`. -/
theorem conjc_one : conjc 1 = 1 := by simp

/-- Conjugate of `-x`. -/
theorem conjc_neg (x : ℂ) : conjc (-x) = -conjc x := by simp

/-- Conjugate of `x - y`. -/
theorem conjc_sub (x y : ℂ) : conjc (x - y) = conjc x - conjc y := by simp

/-- Conjugate of a real scalar `(r : ℂ)`. -/
theorem conjc_ofReal (r : ℝ) : conjc (r : ℂ) = (r : ℂ) := by
  rw [conjc_def, Complex.conj_ofReal]

/-- Multiplicativity of `conjc`: `conjc (x * y) = conjc x * conjc y`. -/
theorem conjc_mul (x y : ℂ) : conjc (x * y) = conjc x * conjc y := by
  simp only [conjc_def, map_mul]

/-- Additivity of `conjc`: `conjc (x + y) = conjc x + conjc y`. -/
theorem conjc_add (x y : ℂ) : conjc (x + y) = conjc x + conjc y := by
  simp only [conjc_def, map_add]

/-- Conjugate invariance of `cMod`: `cMod a = cMod (conjc a)`. -/
theorem cMod_conjc (a : ℂ) : cMod a = cMod (conjc a) := by
  simp only [cMod_eq_norm, conjc_eq_star, norm_star]

/-- Involution of `conjc`: `conjc (conjc x) = x`. -/
theorem conjc_conjc (x : ℂ) : conjc (conjc x) = x := by
  simp only [conjc_eq_star, star_star]

/-- Product with conjugate equals squared modulus: `conjc x * x = ((cMod x ^ 2 : ℝ) : ℂ)`. -/
theorem conjc_mul_self (x : ℂ) : conjc x * x = ((cMod x ^ 2 : ℝ) : ℂ) := by
  rw [conjc_def, Complex.conj_mul', cMod_eq_norm, Complex.ofReal_pow]

/-- Commuted product with conjugate: `x * conjc x = ((cMod x ^ 2 : ℝ) : ℂ)`. -/
theorem mul_conjc_self (x : ℂ) : x * conjc x = ((cMod x ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, conjc_mul_self]

/-- Sum of real parts of `x` and `conjc x`: `x.re + (conjc x).re = 2 * x.re`. -/
theorem re_add_re_conjc (x : ℂ) : x.re + (conjc x).re = 2 * x.re := by
  rw [conjc_def, Complex.conj_re]
  ring

/-- Finite-sum compatibility of `conjc`. -/
theorem conjc_sum {p : ℕ} (x : Fin p → ℂ) :
    conjc (∑ j : Fin p, x j) = ∑ j : Fin p, conjc (x j) := by
  rw [conjc_def, map_sum]
  rfl

/-- Transpose of a complex matrix `A : Matrix (Fin m) (Fin n) ℂ`. -/
def transposeC {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j ↦ A j i

/-- Definitional formula for `transposeC`. -/
theorem transposeC_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    transposeC A = Matrix.of fun i j ↦ A j i := by rfl

/-- Entrywise formula for `transposeC`. -/
@[simp, grind =]
theorem transposeC_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin n) (j : Fin m) :
    transposeC A i j = A j i := by rfl

/-- Bridge equating `transposeC A` with Mathlib's `Aᵀ`. -/
theorem transposeC_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    transposeC A = Aᵀ := by
  ext i j
  rfl

/-- Entrywise complex conjugate of a matrix `A : Matrix (Fin m) (Fin n) ℂ`. -/
def conjugateMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ conjc (A i j)

/-- Definitional formula for `conjugateMat`. -/
theorem conjugateMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateMat A = Matrix.of fun i j ↦ conjc (A i j) := by rfl

/-- Entrywise formula for `conjugateMat`. -/
@[simp, grind =]
theorem conjugateMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (i : Fin m) (j : Fin n) :
    conjugateMat A i j = star (A i j) := by rfl

/-- Bridge equating `conjugateMat A` with `A.map (starRingEnd ℂ)`. -/
theorem conjugateMat_eq_map {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateMat A = A.map (starRingEnd ℂ) := by
  ext i j
  simp [conjugateMat_apply]

/-- Conjugate transpose of a complex matrix `A : Matrix (Fin m) (Fin n) ℂ`. -/
def conjugateTransposeC {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  transposeC (conjugateMat A)

/-- Definitional formula for `conjugateTransposeC`. -/
theorem conjugateTransposeC_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC A = transposeC (conjugateMat A) := by rfl

/-- Entrywise formula for `conjugateTransposeC`. -/
@[simp, grind =]
theorem conjugateTransposeC_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin n) (j : Fin m) : conjugateTransposeC A i j = star (A j i) := by
  rw [conjugateTransposeC_def, transposeC_apply, conjugateMat_apply]

/-- Bridge equating `conjugateTransposeC A` with Mathlib's `Aᴴ`. -/
theorem conjugateTransposeC_eq_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC A = Aᴴ := by
  ext i j
  simp [conjugateTransposeC_apply]

/-- Conjugate transpose of `0`. -/
theorem conjugateTransposeC_zero {m n : ℕ} :
    conjugateTransposeC (0 : Matrix (Fin m) (Fin n) ℂ) = 0 := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_zero]

/-- Conjugate transpose of `1`. -/
theorem conjugateTransposeC_one {n : ℕ} :
    conjugateTransposeC (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_one]

/-- Additivity of `conjugateTransposeC`. -/
theorem conjugateTransposeC_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC (A + B) = conjugateTransposeC A + conjugateTransposeC B := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_add]

/-- Negation compatibility of `conjugateTransposeC`. -/
theorem conjugateTransposeC_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC (-A) = -conjugateTransposeC A := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_neg]

/-- Subtraction compatibility of `conjugateTransposeC`. -/
theorem conjugateTransposeC_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC (A - B) = conjugateTransposeC A - conjugateTransposeC B := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_sub]

/-- Scalar multiplication on complex matrices `l • A`. -/
def scalMatC {m n : ℕ} (l : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun i j ↦ l * A i j

/-- Definitional formula for `scalMatC`. -/
theorem scalMatC_def {m n : ℕ} (l : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    scalMatC l A = Matrix.of fun i j ↦ l * A i j := by rfl

/-- Entrywise formula for `scalMatC`. -/
@[simp, grind =]
theorem scalMatC_apply {m n : ℕ} (l : ℂ) (A : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : scalMatC l A i j = l * A i j := by rfl

/-- Bridge equating `scalMatC l A` with `l • A`. -/
theorem scalMatC_eq_smul {m n : ℕ} (l : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    scalMatC l A = l • A := by
  ext i j
  simp [scalMatC_apply]

/-- Scalar compatibility of `conjugateTransposeC`: `(lA)ᴴ = l̄ Aᴴ`. -/
theorem conj_scal_mat_mul {m n : ℕ} (l : ℂ) (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC (scalMatC l A) = scalMatC (conjc l) (conjugateTransposeC A) := by
  rw [conjugateTransposeC_eq_conjTranspose, scalMatC_eq_smul, scalMatC_eq_smul,
    conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_smul, conjc_eq_star]

/-- Product reversal of `conjugateTransposeC`: `(A * B)ᴴ = Bᴴ * Aᴴ`. -/
theorem conj_matrix_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin p) ℂ)
    (B : Matrix (Fin p) (Fin n) ℂ) :
    conjugateTransposeC (A * B) = conjugateTransposeC B * conjugateTransposeC A := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_mul]

/-- Involution of `conjugateTransposeC`: `(Aᴴ)ᴴ = A`. -/
theorem conj_of_conj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    conjugateTransposeC (conjugateTransposeC A) = A := by
  simp only [conjugateTransposeC_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Bridge between the `1 × 1` matrix quadratic form `(xᴴ * (M * x)) 0 0` on a column matrix
`Matrix.replicateCol (Fin 1) v` and the vector dot product `star v ⬝ᵥ (M *ᵥ v)`. -/
theorem conjugateTransposeC_replicateCol_mul_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) :
    (conjugateTransposeC (Matrix.replicateCol (Fin 1) u) *
      (M * Matrix.replicateCol (Fin 1) v)) 0 0 =
      star u ⬝ᵥ (M *ᵥ v) := by
  rw [conjugateTransposeC_eq_conjTranspose, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.replicateCol_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Pi.star_apply]

end ComplexConjugate

/-! ### 3. Real-to-Complex Coercions and Coordinate Basis Vectors -/

section RealToComplexAndBasis

/-- Coercion of a real matrix `Matrix (Fin m) (Fin n) ℝ` to `Matrix (Fin m) (Fin n) ℂ`. -/
def RtoCMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map Complex.ofRealHom

/-- Definitional formula for `RtoCMat`. -/
theorem RtoCMat_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat A = A.map Complex.ofRealHom := by rfl

/-- Entrywise formula for `RtoCMat`. -/
@[simp, grind =]
theorem RtoCMat_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    RtoCMat A i j = (A i j : ℂ) := by rfl

/-- `RtoCMat` sends `0` to `0`. -/
@[simp, grind =]
theorem RtoCMat_zero {m n : ℕ} : RtoCMat (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  ext i j
  simp

/-- `RtoCMat` sends `1` to `1`. -/
@[simp, grind =]
theorem RtoCMat_one {n : ℕ} : RtoCMat (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [RtoCMat_def, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]

/-- `RtoCMat` preserves addition. -/
@[simp, grind =]
theorem RtoCMat_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat (A + B) = RtoCMat A + RtoCMat B := by
  ext i j
  simp

/-- `RtoCMat` preserves negation. -/
@[simp, grind =]
theorem RtoCMat_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat (-A) = -RtoCMat A := by
  ext i j
  simp

/-- `RtoCMat` preserves subtraction. -/
@[simp, grind =]
theorem RtoCMat_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat (A - B) = RtoCMat A - RtoCMat B := by
  ext i j
  simp

/-- `RtoCMat` preserves real scalar multiplication. -/
@[simp, grind =]
theorem RtoCMat_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat (r • A) = (r : ℂ) • RtoCMat A := by
  ext i j
  simp

/-- `RtoCMat` preserves matrix multiplication. -/
@[simp, grind =]
theorem RtoCMat_mul {m p n : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) :
    RtoCMat (A * B) = RtoCMat A * RtoCMat B := by
  rw [RtoCMat_def, RtoCMat_def, RtoCMat_def, Matrix.map_mul]

/-- `RtoCMat` preserves matrix powers. -/
@[simp, grind =]
theorem RtoCMat_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    RtoCMat (A ^ k) = RtoCMat A ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, RtoCMat_mul, ih, pow_succ]

/-- `RtoCMat` commutes with transpose. -/
theorem RtoCMat_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    RtoCMat Aᵀ = (RtoCMat A)ᵀ := by
  ext i j
  rfl

/-- The conjugate transpose of `RtoCMat A` is `RtoCMat Aᵀ`. -/
theorem RtoCMat_conjTranspose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (RtoCMat A)ᴴ = RtoCMat Aᵀ := by
  ext i j
  simp

/-- `RtoCMat A` is Hermitian if and only if `A` is symmetric. -/
theorem RtoCMat_isHermitian_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (RtoCMat A).IsHermitian ↔ A.IsSymm := by
  rw [Matrix.IsHermitian, RtoCMat_conjTranspose, Matrix.IsSymm]
  constructor
  · intro h
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) h
    simp only [RtoCMat_apply, Complex.ofReal_inj] at hij
    exact hij
  · intro h
    rw [h]

/-- A real symmetric matrix coerces under `RtoCMat` to a Hermitian complex matrix. -/
theorem RtoCMat_isHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (RtoCMat A).IsHermitian :=
  (RtoCMat_isHermitian_iff A).mpr hA

/-- Injectivity of `RtoCMat`. -/
theorem RtoCMat_inj {m n : ℕ} : Function.Injective (RtoCMat (m := m) (n := n)) := by
  intro A B h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M i j) h
  simpa only [RtoCMat_apply, Complex.ofReal_inj] using hij

/-- `RtoCMat A = 0` if and only if `A = 0`. -/
@[simp, grind =]
theorem RtoCMat_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : RtoCMat A = 0 ↔ A = 0 := by
  rw [← RtoCMat_zero (m := m) (n := n)]
  exact RtoCMat_inj.eq_iff

/-- Determinant compatibility of `RtoCMat`: `(RtoCMat A).det = (A.det : ℂ)`. -/
theorem RtoCMat_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (RtoCMat A).det = (A.det : ℂ) := by
  rw [RtoCMat_def]
  exact (Complex.ofRealHom.map_det A).symm

/-- Invertibility compatibility of `RtoCMat`: `IsUnit (RtoCMat A) ↔ IsUnit A`. -/
theorem RtoCMat_isUnit_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (RtoCMat A) ↔ IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, RtoCMat_det,
    isUnit_iff_ne_zero, isUnit_iff_ne_zero, ne_eq, ne_eq, Complex.ofReal_eq_zero]

/-- Matrix inverse compatibility of `RtoCMat`: `RtoCMat A⁻¹ = (RtoCMat A)⁻¹`. -/
theorem RtoCMat_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    RtoCMat A⁻¹ = (RtoCMat A)⁻¹ := by
  by_cases hA : IsUnit A
  · have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
    have hmul : RtoCMat A * RtoCMat A⁻¹ = 1 := by
      rw [← RtoCMat_mul, Matrix.mul_nonsing_inv A hdet, RtoCMat_one]
    exact (Matrix.inv_eq_right_inv hmul).symm
  · have hnotA : ¬ IsUnit A.det := mt A.isUnit_iff_isUnit_det.mpr hA
    have hnotC : ¬ IsUnit (RtoCMat A).det := by
      rwa [← Matrix.isUnit_iff_isUnit_det, RtoCMat_isUnit_iff, Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.nonsing_inv_apply_not_isUnit A hnotA,
      Matrix.nonsing_inv_apply_not_isUnit (RtoCMat A) hnotC, RtoCMat_zero]

/-- Coercion of a real vector `Fin n → ℝ` to `Fin n → ℂ`. -/
def RtoCVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (v i : ℂ)

/-- Definitional formula for `RtoCVec`. -/
theorem RtoCVec_def {n : ℕ} (v : Fin n → ℝ) : RtoCVec v = fun i ↦ (v i : ℂ) := by rfl

/-- Entrywise formula for `RtoCVec`. -/
@[simp, grind =]
theorem RtoCVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : RtoCVec v i = (v i : ℂ) := by rfl

/-- `RtoCVec` sends `0` to `0`. -/
@[simp, grind =]
theorem RtoCVec_zero {n : ℕ} : RtoCVec (0 : Fin n → ℝ) = 0 := by
  ext i
  simp

/-- `RtoCVec` preserves vector addition. -/
@[simp, grind =]
theorem RtoCVec_add {n : ℕ} (u v : Fin n → ℝ) : RtoCVec (u + v) = RtoCVec u + RtoCVec v := by
  ext i
  simp

/-- `RtoCVec` preserves vector subtraction. -/
@[simp, grind =]
theorem RtoCVec_sub {n : ℕ} (u v : Fin n → ℝ) : RtoCVec (u - v) = RtoCVec u - RtoCVec v := by
  ext i
  simp

/-- `RtoCVec` preserves vector negation. -/
@[simp, grind =]
theorem RtoCVec_neg {n : ℕ} (v : Fin n → ℝ) : RtoCVec (-v) = -RtoCVec v := by
  ext i
  simp

/-- `RtoCVec` preserves real scalar multiplication. -/
@[simp, grind =]
theorem RtoCVec_smul {n : ℕ} (r : ℝ) (v : Fin n → ℝ) :
    RtoCVec (r • v) = (r : ℂ) • RtoCVec v := by
  ext i
  simp

/-- Compatibility of `RtoCVec` and `RtoCMat` with matrix-vector multiplication. -/
theorem RtoCVec_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    RtoCVec (A *ᵥ v) = RtoCMat A *ᵥ RtoCVec v := by
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Injectivity of `RtoCVec`. -/
theorem RtoCVec_inj {n : ℕ} : Function.Injective (RtoCVec (n := n)) := by
  intro u v h
  ext i
  have hi := congr_fun h i
  simpa only [RtoCVec_apply, Complex.ofReal_inj] using hi

/-- `RtoCVec v = 0` if and only if `v = 0`. -/
@[simp, grind =]
theorem RtoCVec_eq_zero_iff {n : ℕ} (v : Fin n → ℝ) : RtoCVec v = 0 ↔ v = 0 := by
  rw [← RtoCVec_zero (n := n)]
  exact RtoCVec_inj.eq_iff

/-- The `i`-th standard coordinate unit vector `e_i` in `Fin n → ℂ`. -/
def eVec {n : ℕ} (i : Fin n) : Fin n → ℂ := Pi.single i (1 : ℂ)

/-- Definitional formula for `eVec`. -/
theorem eVec_def {n : ℕ} (i : Fin n) : eVec i = Pi.single i (1 : ℂ) := by rfl

/-- Bridge equating `eVec i` with `Pi.single i 1`. -/
theorem eVec_eq_single {n : ℕ} (i : Fin n) : eVec i = Pi.single i (1 : ℂ) := by rfl

/-- Entrywise formula for `eVec`. -/
@[simp, grind =]
theorem eVec_apply {n : ℕ} (i j : Fin n) : eVec i j = if j = i then (1 : ℂ) else 0 := by
  rw [eVec_def, Pi.single_apply]

/-- Diagonal entry of `eVec`: `eVec i i = 1`. -/
theorem eVec_apply_self {n : ℕ} (i : Fin n) : eVec i i = 1 := by simp

/-- Off-diagonal entry of `eVec`: `eVec i j = 0` for `j ≠ i`. -/
theorem eVec_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : eVec i j = 0 := by simp [h]

/-- Every standard basis vector `eVec i` is nonzero. -/
theorem eVec_ne_zero {n : ℕ} (i : Fin n) : eVec i ≠ 0 := by
  intro h0
  have h1 : eVec i i = 0 := by rw [h0]; rfl
  rw [eVec_apply_self] at h1
  exact one_ne_zero h1

/-- In `EuclideanSpace ℂ (Fin n)`, `‖WithLp.toLp 2 (eVec i)‖ = 1`. -/
theorem norm_eVec {n : ℕ} (i : Fin n) :
    ‖(WithLp.toLp 2 (eVec i) : EuclideanSpace ℂ (Fin n))‖ = 1 := by
  have heq : (WithLp.toLp 2 (eVec i) : EuclideanSpace ℂ (Fin n)) = PiLp.single 2 i (1 : ℂ) := by
    apply WithLp.ofLp_injective 2
    ext j
    simp [eVec_apply]
  rw [heq, PiLp.norm_single, norm_one]

/-- Coordinate basis expansion: every `x : Fin n → ℂ` is `∑ i, x i • eVec i`. -/
theorem vec_eq_sum_smul_eVec {n : ℕ} (x : Fin n → ℂ) :
    x = ∑ i : Fin n, x i • eVec i := by
  ext j
  simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eVec_apply]

end RealToComplexAndBasis

/-! ### 4. Real and Complex Vector 2-Norms (Table 3) -/

section VectorNorms

/-- Real Euclidean 2-norm `√(∑ i, (x i) ^ 2)` on `Fin (n + 1) → ℝ`. -/
noncomputable def vecNorm {n : ℕ} (x : Fin (n + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (n + 1), (x i) ^ 2)

/-- Definitional formula for `vecNorm`. -/
theorem vecNorm_def {n : ℕ} (x : Fin (n + 1) → ℝ) :
    vecNorm x = Real.sqrt (∑ i : Fin (n + 1), (x i) ^ 2) := by rfl

/-- Complex Euclidean 2-norm `√(∑ i, cMod (x i) ^ 2)` on `Fin (n + 1) → ℂ`. -/
noncomputable def vecNormC {n : ℕ} (x : Fin (n + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin (n + 1), (cMod (x i)) ^ 2)

/-- Definitional formula for `vecNormC`. -/
theorem vecNormC_def {n : ℕ} (x : Fin (n + 1) → ℂ) :
    vecNormC x = Real.sqrt (∑ i : Fin (n + 1), (cMod (x i)) ^ 2) := by rfl

/-- Bridge equating `vecNorm x` with the norm on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem vecNorm_eq_norm {n : ℕ} (x : Fin (n + 1) → ℝ) :
    vecNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n + 1)))‖ := by
  rw [vecNorm_def, EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Bridge equating `vecNormC x` with the norm on `EuclideanSpace ℂ (Fin (n + 1))`. -/
theorem vecNormC_eq_norm {n : ℕ} (x : Fin (n + 1) → ℂ) :
    vecNormC x = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin (n + 1)))‖ := by
  rw [vecNormC_def, EuclideanSpace.norm_eq]
  simp only [cMod_eq_norm]

/-- Compatibility between real and complex vector 2-norms under `RtoCVec`. -/
theorem vecNorm_eq_vecNormC {n : ℕ} (x : Fin (n + 1) → ℝ) :
    vecNorm x = vecNormC (RtoCVec x) := by
  rw [vecNorm_def, vecNormC_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RtoCVec_apply, cMod_ofReal, sq_abs]

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg {n : ℕ} (x : Fin (n + 1) → ℝ) : 0 ≤ vecNorm x := by
  rw [vecNorm_eq_norm]
  exact norm_nonneg _

/-- The `vecNorm` of `0` is `0`. -/
theorem vecNorm_zero {n : ℕ} : vecNorm (0 : Fin (n + 1) → ℝ) = 0 := by
  rw [vecNorm_eq_norm]
  exact norm_zero

/-- `vecNorm x = 0` if and only if `x = 0`. -/
theorem vecNorm_eq_zero_iff {n : ℕ} (x : Fin (n + 1) → ℝ) : vecNorm x = 0 ↔ x = 0 := by
  rw [vecNorm_eq_norm, norm_eq_zero]
  exact (WithLp.toLp_injective 2).eq_iff' (by rfl)

/-- Absolute homogeneity of `vecNorm`. -/
theorem vecNorm_smul {n : ℕ} (r : ℝ) (x : Fin (n + 1) → ℝ) :
    vecNorm (r • x) = |r| * vecNorm x := by
  rw [vecNorm_eq_norm, vecNorm_eq_norm]
  change ‖r • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n + 1)))‖ = _
  rw [norm_smul, Real.norm_eq_abs]

/-- Triangle inequality for `vecNorm`. -/
theorem vecNorm_add_le {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  rw [vecNorm_eq_norm, vecNorm_eq_norm, vecNorm_eq_norm]
  exact norm_add_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)

/-- Coordinate bound `|x j| ≤ vecNorm x`. -/
theorem abs_apply_le_vecNorm {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    |x j| ≤ vecNorm x := by
  rw [vecNorm_eq_norm, ← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (n + 1))) j

/-- Nonnegativity of `vecNormC`. -/
theorem vecNormC_nonneg {n : ℕ} (v : Fin (n + 1) → ℂ) : 0 ≤ vecNormC v := by
  rw [vecNormC_eq_norm]
  exact norm_nonneg _

/-- The `vecNormC` of `0` is `0`. -/
theorem vecNormC_zero {n : ℕ} : vecNormC (0 : Fin (n + 1) → ℂ) = 0 := by
  rw [vecNormC_eq_norm]
  exact norm_zero

/-- Absolute homogeneity of `vecNormC`: `vecNormC (c • v) = cMod c * vecNormC v`. -/
theorem vecNormC_smul {n : ℕ} (c : ℂ) (v : Fin (n + 1) → ℂ) :
    vecNormC (c • v) = cMod c * vecNormC v := by
  rw [vecNormC_eq_norm, vecNormC_eq_norm, cMod_eq_norm]
  change ‖c • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ = _
  rw [norm_smul]

/-- Triangle inequality for `vecNormC`. -/
theorem vecNormC_add_le {n : ℕ} (v₁ v₂ : Fin (n + 1) → ℂ) :
    vecNormC (v₁ + v₂) ≤ vecNormC v₁ + vecNormC v₂ := by
  rw [vecNormC_eq_norm, vecNormC_eq_norm, vecNormC_eq_norm]
  exact norm_add_le (WithLp.toLp 2 v₁) (WithLp.toLp 2 v₂)

/-- `vecNormC v = 0` if and only if `v = 0`. -/
theorem vecNormC_eq_zero_iff {n : ℕ} (v : Fin (n + 1) → ℂ) : vecNormC v = 0 ↔ v = 0 := by
  rw [vecNormC_eq_norm, norm_eq_zero]
  exact (WithLp.toLp_injective 2).eq_iff' (by rfl)

/-- If `v ≠ 0`, then `vecNormC v ≠ 0`. -/
theorem vecNormC_ne_zero_of_ne_zero {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    vecNormC v ≠ 0 := by
  rwa [ne_eq, vecNormC_eq_zero_iff]

/-- If `v ≠ 0`, then `0 < vecNormC v`. -/
theorem vecNormC_pos_of_ne_zero {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    0 < vecNormC v :=
  lt_of_le_of_ne (vecNormC_nonneg v) (vecNormC_ne_zero_of_ne_zero hv).symm

/-- Every standard coordinate unit vector `eVec i` has `vecNormC (eVec i) = 1`. -/
theorem vecNormC_eVec {n : ℕ} (i : Fin (n + 1)) : vecNormC (eVec i) = 1 := by
  rw [vecNormC_eq_norm, norm_eVec]

/-- Finite-sum triangle inequality for `vecNormC`. -/
theorem vecNormC_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin (n + 1) → ℂ) :
    vecNormC (∑ k ∈ s, f k) ≤ ∑ k ∈ s, vecNormC (f k) := by
  have heq : (WithLp.toLp 2 (∑ k ∈ s, f k) : EuclideanSpace ℂ (Fin (n + 1))) =
      ∑ k ∈ s, (WithLp.toLp 2 (f k) : EuclideanSpace ℂ (Fin (n + 1))) := by
    apply WithLp.ofLp_injective 2
    ext j
    simp [Finset.sum_apply]
  rw [vecNormC_eq_norm, heq]
  refine (norm_sum_le s fun k ↦ (WithLp.toLp 2 (f k) : EuclideanSpace ℂ (Fin (n + 1)))).trans_eq ?_
  refine Finset.sum_congr rfl fun k _ ↦ (vecNormC_eq_norm (f k)).symm

/-- Coordinate bound `cMod (v j) ≤ vecNormC v`. -/
theorem abs_apply_le_vecNormC {n : ℕ} (v : Fin (n + 1) → ℂ) (j : Fin (n + 1)) :
    cMod (v j) ≤ vecNormC v := by
  rw [vecNormC_eq_norm, cMod_eq_norm]
  exact PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1))) j

end VectorNorms

/-! ### 5. Matrix 2-Norm and Frobenius Norm (Table 4) -/

section MatrixNorms

/-- Induced 2-norm `sSup { r | ∃ v ≠ 0, r = vecNormC (A *ᵥ v) / vecNormC v }` of a complex
matrix `A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`. -/
noncomputable def matrixNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v }

/-- Definitional formula for `matrixNorm`. -/
theorem matrixNorm_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm A =
      sSup { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v } := by
  rfl

/-- Frobenius norm `√(∑ i, ∑ j, cMod (A i j) ^ 2)` of a complex matrix
`A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ`. -/
noncomputable def matFrobNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (cMod (A i j)) ^ 2)

/-- Definitional formula for `matFrobNorm`. -/
theorem matFrobNorm_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm A = Real.sqrt (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), (cMod (A i j)) ^ 2) := by
  rfl

/-- Nonnegativity of `matFrobNorm`. -/
theorem matFrobNorm_nonneg {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ matFrobNorm A := by
  rw [matFrobNorm_def]
  exact Real.sqrt_nonneg _

/-- Squared Frobenius norm equals the sum of squared entry moduli. -/
theorem matFrobNorm_sq {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm A ^ 2 = ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), cMod (A i j) ^ 2 := by
  rw [matFrobNorm_def]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Bridge equating `matFrobNorm A` with Mathlib's `Matrix.Norms.Frobenius` norm. -/
theorem matFrobNorm_eq_frobeniusNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm A =
      @Norm.norm (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  open scoped Matrix.Norms.Frobenius in
  change matFrobNorm A = ‖A‖
  open scoped Matrix.Norms.Frobenius in
  rw [matFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cMod_eq_norm, Real.rpow_two]

/-- Entrywise bound by the Frobenius norm: `cMod (A i j) ≤ matFrobNorm A`. -/
theorem cMod_apply_le_matFrobNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i j : Fin (n + 1)) : cMod (A i j) ≤ matFrobNorm A := by
  rw [matFrobNorm_eq_frobeniusNorm, cMod_eq_norm]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.norm_apply_le_frobenius_norm A i j

section L2OpBridge

open scoped Matrix.Norms.L2Operator

private lemma rayleigh_nonempty {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v }.Nonempty :=
  ⟨vecNormC (A *ᵥ eVec 0) / vecNormC (eVec 0), eVec 0, eVec_ne_zero 0, rfl⟩

private lemma rayleigh_bddAbove {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    BddAbove { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v } := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hle := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  have h1 : ‖(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm (A *ᵥ v)‖ = vecNormC (A *ᵥ v) :=
    (vecNormC_eq_norm (A *ᵥ v)).symm
  have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ = vecNormC v :=
    (vecNormC_eq_norm v).symm
  rw [h1, h2] at hle
  exact (div_le_iff₀ (vecNormC_pos_of_ne_zero hv)).mpr hle

/-- Finiteness of the matrix 2-norm Rayleigh-quotient supremum: the defining set is nonempty and
bounded above. -/
theorem matrixNorm_isFinite {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v }.Nonempty ∧
      BddAbove { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v } :=
  ⟨rayleigh_nonempty A, rayleigh_bddAbove A⟩

/-- Nonnegativity of `matrixNorm`: `0 ≤ matrixNorm A`. -/
theorem matrixNorm_nonneg {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ matrixNorm A := by
  rw [matrixNorm_def]
  have hmem : vecNormC (A *ᵥ eVec 0) / vecNormC (eVec 0) ∈
      { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v } :=
    ⟨eVec 0, eVec_ne_zero 0, rfl⟩
  exact le_trans (div_nonneg (vecNormC_nonneg _) (vecNormC_nonneg _))
    (le_csSup (rayleigh_bddAbove A) hmem)

/-- Bridge equating `matrixNorm A` with Mathlib's `Matrix.Norms.L2Operator` norm. -/
theorem matrixNorm_eq_l2OpNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm A =
      @Norm.norm (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
        Matrix.instL2OpNormedAddCommGroup.toNorm A := by
  change matrixNorm A = ‖A‖
  refine le_antisymm ?_ ?_
  · rw [matrixNorm_def]
    exact csSup_le (rayleigh_nonempty A) fun r ⟨v, hv, hr⟩ ↦ by
      subst hr
      have hle := A.l2_opNorm_mulVec (WithLp.toLp 2 v)
      have h1 : ‖(EuclideanSpace.equiv (Fin (n + 1)) ℂ).symm (A *ᵥ v)‖ = vecNormC (A *ᵥ v) :=
        (vecNormC_eq_norm (A *ᵥ v)).symm
      have h2 : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin (n + 1)))‖ = vecNormC v :=
        (vecNormC_eq_norm v).symm
      rw [h1, h2] at hle
      exact (div_le_iff₀ (vecNormC_pos_of_ne_zero hv)).mpr hle
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (matrixNorm_nonneg A) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hv : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
      have hmem : vecNormC (A *ᵥ x.ofLp) / vecNormC x.ofLp ∈
          { r : ℝ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ r = vecNormC (A *ᵥ v) / vecNormC v } :=
        ⟨x.ofLp, hv, rfl⟩
      have hle : vecNormC (A *ᵥ x.ofLp) / vecNormC x.ofLp ≤ matrixNorm A := by
        rw [matrixNorm_def]
        exact le_csSup (rayleigh_bddAbove A) hmem
      have hmul := (div_le_iff₀ (vecNormC_pos_of_ne_zero hv)).mp hle
      have h1 : ‖(Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x‖ =
          vecNormC (A *ᵥ x.ofLp) := by
        rw [vecNormC_eq_norm]
        rfl
      have h2 : ‖x‖ = vecNormC x.ofLp := (vecNormC_eq_norm x.ofLp).symm
      rwa [h1, h2]

end L2OpBridge

/-- Compatibility of `matrixNorm` with `vecNormC` for nonzero vectors:
`vecNormC (A *ᵥ v) ≤ matrixNorm A * vecNormC v`. -/
theorem matrixNorm_compat {n : ℕ} (v : Fin (n + 1) → ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hv : v ≠ 0) :
    vecNormC (A *ᵥ v) ≤ matrixNorm A * vecNormC v := by
  have hmem : vecNormC (A *ᵥ v) / vecNormC v ∈
      { r : ℝ | ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ r = vecNormC (A *ᵥ w) / vecNormC w } :=
    ⟨v, hv, rfl⟩
  have hsup : vecNormC (A *ᵥ v) / vecNormC v ≤ matrixNorm A := by
    rw [matrixNorm_def]
    exact le_csSup (matrixNorm_isFinite A).2 hmem
  exact (div_le_iff₀ (vecNormC_pos_of_ne_zero hv)).mp hsup

/-- Unconditional compatibility of `matrixNorm` with `vecNormC`:
`vecNormC (A *ᵥ v) ≤ matrixNorm A * vecNormC v`. -/
theorem matrixNorm_mulVec_le {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (v : Fin (n + 1) → ℂ) : vecNormC (A *ᵥ v) ≤ matrixNorm A * vecNormC v := by
  by_cases hv : v = 0
  · subst hv
    simp [Matrix.mulVec_zero, vecNormC_zero]
  · exact matrixNorm_compat v A hv

/-- Submultiplicativity of `matrixNorm`: `matrixNorm (A * B) ≤ matrixNorm A * matrixNorm B`. -/
theorem matrixNorm_mul_le {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm (A * B) ≤ matrixNorm A * matrixNorm B := by
  rw [matrixNorm_eq_l2OpNorm, matrixNorm_eq_l2OpNorm, matrixNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  exact Matrix.l2_opNorm_mul A B

/-- Upper bound of `matrixNorm` by `matFrobNorm`: `matrixNorm A ≤ matFrobNorm A`. -/
theorem matrixNorm_le_matFrobNorm' {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm A ≤ matFrobNorm A := by
  rw [matrixNorm_def]
  refine csSup_le (matrixNorm_isFinite A).1 ?_
  rintro r ⟨v, hv, rfl⟩
  refine (div_le_iff₀ (vecNormC_pos_of_ne_zero hv)).mpr ?_
  refine (sq_le_sq₀ (vecNormC_nonneg _)
    (mul_nonneg (matFrobNorm_nonneg A) (vecNormC_nonneg v))).mp ?_
  rw [mul_pow, matFrobNorm_sq, vecNormC_def, vecNormC_def,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  calc
    ∑ i : Fin (n + 1), cMod ((A *ᵥ v) i) ^ 2
        = ∑ i : Fin (n + 1), cMod (∑ j : Fin (n + 1), A i j * v j) ^ 2 := by
          simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin (n + 1), (∑ j : Fin (n + 1), cMod (A i j) * cMod (v j)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine pow_le_pow_left₀ (cMod_nonneg _) ?_ 2
          calc
            cMod (∑ j : Fin (n + 1), A i j * v j)
                ≤ ∑ j : Fin (n + 1), cMod (A i j * v j) := cMod_sum_le _
            _ = ∑ j : Fin (n + 1), cMod (A i j) * cMod (v j) := by
                  simp only [cMod_mul]
    _ ≤ ∑ i : Fin (n + 1),
          (∑ j : Fin (n + 1), cMod (A i j) ^ 2) * (∑ j : Fin (n + 1), cMod (v j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ cMod (A i j))
            (fun j ↦ cMod (v j))
    _ = (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), cMod (A i j) ^ 2) *
          ∑ j : Fin (n + 1), cMod (v j) ^ 2 := by
          rw [← Finset.sum_mul]

/-- Two-sided compatibility between `matrixNorm` and `matFrobNorm`:
`0 ≤ matrixNorm A ∧ matrixNorm A ≤ matFrobNorm A`. -/
theorem matrixNorm_le_matFrobNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    0 ≤ matrixNorm A ∧ matrixNorm A ≤ matFrobNorm A :=
  ⟨matrixNorm_nonneg A, matrixNorm_le_matFrobNorm' A⟩

/-- The `matrixNorm` of `0` is `0`. -/
theorem matrixNorm_zero {n : ℕ} :
    matrixNorm (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [matrixNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  exact norm_zero

/-- The `matrixNorm` of `1` is `1`. -/
theorem matrixNorm_one {n : ℕ} :
    matrixNorm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 1 := by
  rw [matrixNorm_eq_l2OpNorm]
  exact Matrix.l2_opNorm_one

/-- Scalar homogeneity of `matrixNorm`: `matrixNorm (c • A) = cMod c * matrixNorm A`. -/
theorem matrixNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm (c • A) = cMod c * matrixNorm A := by
  rw [matrixNorm_eq_l2OpNorm, matrixNorm_eq_l2OpNorm, cMod_eq_norm]
  open scoped Matrix.Norms.L2Operator in
  exact norm_smul c A

/-- Triangle inequality for `matrixNorm`. -/
theorem matrixNorm_add_le {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm (A + B) ≤ matrixNorm A + matrixNorm B := by
  rw [matrixNorm_eq_l2OpNorm, matrixNorm_eq_l2OpNorm, matrixNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  exact norm_add_le A B

/-- Power submultiplicativity of `matrixNorm`: `matrixNorm (A ^ k) ≤ matrixNorm A ^ k`. -/
theorem matrixNorm_pow_le {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (k : ℕ) :
    matrixNorm (A ^ k) ≤ matrixNorm A ^ k := by
  induction k with
  | zero => simp [matrixNorm_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (matrixNorm_mul_le (A ^ k) A).trans
      (mul_le_mul_of_nonneg_right ih (matrixNorm_nonneg A))

/-- `matrixNorm A = 0` if and only if `A = 0`. -/
theorem matrixNorm_eq_zero_iff {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matrixNorm A = 0 ↔ A = 0 := by
  rw [matrixNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  exact norm_eq_zero

/-- The `matFrobNorm` of `0` is `0`. -/
theorem matFrobNorm_zero {n : ℕ} :
    matFrobNorm (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  rw [matFrobNorm_eq_frobeniusNorm]
  open scoped Matrix.Norms.Frobenius in
  exact norm_zero

/-- The `matFrobNorm` of `1` is `√(n + 1)`. -/
theorem matFrobNorm_one {n : ℕ} :
    matFrobNorm (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = Real.sqrt (n + 1 : ℝ) := by
  rw [matFrobNorm_eq_frobeniusNorm, Matrix.frobenius_norm_one, Fintype.card_fin]
  simp

/-- Scalar homogeneity of `matFrobNorm`: `matFrobNorm (c • A) = cMod c * matFrobNorm A`. -/
theorem matFrobNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm (c • A) = cMod c * matFrobNorm A := by
  rw [matFrobNorm_eq_frobeniusNorm, matFrobNorm_eq_frobeniusNorm, cMod_eq_norm]
  open scoped Matrix.Norms.Frobenius in
  exact norm_smul c A

/-- Submultiplicativity of `matFrobNorm`. -/
theorem matFrobNorm_mul_le {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B := by
  rw [matFrobNorm_eq_frobeniusNorm, matFrobNorm_eq_frobeniusNorm, matFrobNorm_eq_frobeniusNorm]
  open scoped Matrix.Norms.Frobenius in
  exact Matrix.frobenius_norm_mul A B

/-- Upper bound of `matFrobNorm` by `√(n + 1) * matrixNorm A`. -/
theorem matFrobNorm_le_sqrt_mul_matrixNorm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matFrobNorm A ≤ Real.sqrt (n + 1 : ℝ) * matrixNorm A := by
  rw [matFrobNorm_eq_frobeniusNorm, matrixNorm_eq_l2OpNorm]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    Matrix.frobenius_norm_le_sqrt_card_mul_l2_opNorm A

end MatrixNorms

end Papers.arxiv_2202_05587
