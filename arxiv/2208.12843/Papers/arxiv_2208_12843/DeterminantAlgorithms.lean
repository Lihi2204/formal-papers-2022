module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moawwad El-Mikkawy, Abdelrahman Karawia, "A
   Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices",
   arXiv:2208.12843 (v1), https://arxiv.org/abs/2208.12843. Original paper copyright (c) 2022
   Moawwad El-Mikkawy, Abdelrahman Karawia, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0
   Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.TridiagonalPivot
public import PaperLib.LinearAlgebra.Matrix.Centrosymmetric
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tridiagonal Determinant Recurrences, Pivot Criteria, and Breakdown-Free Evaluation Algorithms

This module formalizes Sections 1 and 2 of Moawwad El-Mikkawy and Abdelrahman Karawia,
*A Breakdown Free Numerical Algorithm for Inverting General Tridiagonal Matrices*
(`arXiv:2208.12843v1`), in Lean with standard axioms:

1. **General tridiagonal matrices and band structure**: `tridMat b d a n` parameterizing the `n × n`
   tridiagonal matrix, equivalence between `Matrix.IsTridiagonal` and `|i - j| > 1` vanishing,
   parameter existence for arbitrary tridiagonal matrices, and `negSuperdiag` / `negSubdiag`.
2. **Reversal matrix, matrix rotation, and centrosymmetry**: anti-diagonal characterization,
   determinant `±1`, symmetry, and self-inversion of `Matrix.reversal`, plus `matrixRotate`,
   centrosymmetry characterization, determinant invariance, and action on `tridMat`.
3. **Forward/backward pivot vectors and principal minors**: `forwardPivot` (`c_i`), `backwardPivot`
   (`e_i`), `leadingMinor` (`f_i`), and `trailingMinor` (`g_i`), including rotation dualities,
   three-term linear recurrences, and guarded pivot-product identities.
4. **Nonsingularity and positive-definiteness criteria with rational counterexamples**: sufficient
   pivot criteria for nonsingularity, nonsingular `3 × 3` matrices `section2MatA` (`det = -4`,
   `c_2 = 0`) and `section2MatB` (`det = 2`, `e_2 = 0`), and `PosDef` pivot-positivity criteria for
   symmetric tridiagonal matrices over linearly ordered fields.
5. **Breakdown-free determinant algorithms (`DETGTRIF` and `DETGTRIG`)**: hybrid pivot-product /
   three-term-recurrence algorithms `detgtriF` and `detgtriG`, with breakdown-freedom and
   unconditional exactness proofs over any field.

## Main declarations

* `tridMat`, `negSuperdiag`, `negSubdiag`, `isTridiagonal_iff_natAbs_sub_gt_one`,
  `isTridiagonal_iff_exists_tridMat`, `det_reversal_eq_one_or_neg_one`,
  `reversal_transpose_and_inv`, `matrixRotate`, `matrixRotate_tridMat`
* `forwardPivot`, `backwardPivot`, `leadingMinor`, `trailingIndex`, `trailingMinor`,
  `leadingMinor_add_two`, `trailingMinor_rec`, `leadingMinor_eq_prod_forwardPivot`,
  `trailingMinor_eq_prod_backwardPivot`
* `det_tridMat_ne_zero_of_forwardPivot_ne_zero`, `det_tridMat_ne_zero_of_backwardPivot_ne_zero`,
  `section2MatA`, `section2MatB`, `posDef_tridMat_symm_iff_forwardPivot_pos`,
  `posDef_tridMat_symm_iff_backwardPivot_pos`
* `detgtriFStop`, `detgtriFVec`, `detgtriF`, `detgtriFStop_forwardPivot_ne_zero`, `detgtriF_eq_det`,
  `detgtriGStop`, `detgtriGVec`, `detgtriG`, `detgtriGStop_backwardPivot_ne_zero`, `detgtriG_eq_det`

## Source correspondence

* Section 1 (`mybibfile.tex`, lines 69–90, 196):
  - Definition 1 and Eq. (1) -> `tridMat`, `isTridiagonal_iff_natAbs_sub_gt_one`,
    `tridMat_apply_eq_zero_of_natAbs_sub_gt_one`, `isTridiagonal_iff_exists_tridMat`
  - Off-diagonal sign conventions `p_i = -a_i`, `q_i = -b_i` -> `negSuperdiag`, `negSubdiag`
* Section 2 (`mybibfile.tex`, lines 91–231):
  - Fact (1), Eq. (2) -> `reversal_apply_iff_add_add_one_eq`, `det_reversal_eq_one_or_neg_one`,
    `reversal_inv`, `reversal_transpose_and_inv`
  - Fact (2) -> `matrixRotate`, `isCentrosymmetric_iff_eq_matrixRotate`, `det_matrixRotate`,
    `matrixRotate_tridMat`
  - Eq. (3) and Eq. (4) -> `forwardPivot`, `backwardPivot`, `backwardPivot_eq_forwardPivot_rotate`
  - Eq. (5), Eq. (6), Eq. (9), Eq. (10), Eq. (11), and submatrix formulas -> `leadingMinor`,
    `trailingIndex`, `trailingMinor`, `leadingMinor_last_eq_det_and_trailingMinor_zero`,
    `leadingMinor_add_two`, `trailingMinor_rec`
  - Eq. (7) and Eq. (8) -> `leadingMinor_eq_prod_forwardPivot`,
    `leadingMinor_succ_eq_forwardPivot_mul`, `trailingMinor_eq_prod_backwardPivot`,
    `trailingMinor_castSucc_eq_backwardPivot_mul`
  - Nonsingularity criteria (i)–(ii) and matrices `A`, `B` ->
    `det_tridMat_ne_zero_of_forwardPivot_ne_zero`, `isUnit_tridMat_of_forwardPivot_ne_zero`,
    `det_tridMat_ne_zero_of_backwardPivot_ne_zero`, `isUnit_tridMat_of_backwardPivot_ne_zero`,
    `section2MatA`, `section2MatB`, `section2MatA_counterexample`, `section2MatB_counterexample`
  - Positive-definiteness criteria (i)–(ii) -> `posDef_tridMat_symm_iff_forwardPivot_pos`,
    `posDef_tridMat_symm_iff_backwardPivot_pos`
  - Algorithm 1 (`DETGTRIF`) and Algorithm 2 (`DETGTRIG`) -> `detgtriFStop`, `detgtriFVec`,
    `detgtriF`, `detgtriFStop_forwardPivot_ne_zero`, `detgtriFVec_eq_leadingMinor`,
    `detgtriF_eq_det`, `detgtriGStop`, `detgtriGVec`, `detgtriG`,
    `detgtriGStop_backwardPivot_ne_zero`, `detgtriGVec_eq_trailingMinor`, `detgtriG_eq_det`
-/

@[expose] public section

namespace Papers.arxiv_2208_12843

open Finset Matrix

/-! ### 1. General tridiagonal matrices, band condition, and negated off-diagonals -/

section TridiagonalMatrix

variable {R : Type*}

/-- The `n × n` tridiagonal matrix `trid(b_i, d_i, a_i)` with subdiagonal `b`, main diagonal `d`,
and superdiagonal `a`. -/
def tridMat [Zero R] (b d a : ℕ → R) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.tridiagonalMatrix b d a n
/-- Definitional equation for `tridMat` in terms of `Matrix.tridiagonalMatrix`. -/
theorem tridMat_def [Zero R] (b d a : ℕ → R) (n : ℕ) :
    tridMat b d a n = Matrix.tridiagonalMatrix b d a n := rfl
/-- Entrywise evaluation of `tridMat b d a n`. -/
@[simp, grind =]
theorem tridMat_apply [Zero R] (b d a : ℕ → R) {n : ℕ} (i j : Fin n) :
    tridMat b d a n i j =
      if (i : ℕ) = j then d i else if (i : ℕ) + 1 = j then a i
      else if (i : ℕ) = (j : ℕ) + 1 then b j else 0 := by
  rw [tridMat_def, Matrix.tridiagonalMatrix_apply]
/-- Every `tridMat b d a n` satisfies `Matrix.IsTridiagonal`. -/
@[simp]
theorem isTridiagonal_tridMat [Zero R] (b d a : ℕ → R) (n : ℕ) : (tridMat b d a n).IsTridiagonal :=
  by rw [tridMat_def]; exact Matrix.isTridiagonal_tridiagonalMatrix b d a n
/-- Transposing `tridMat b d a n` swaps the subdiagonal `b` and superdiagonal `a`. -/
@[simp, grind =]
theorem tridMat_transpose [Zero R] (b d a : ℕ → R) (n : ℕ) :
    (tridMat b d a n)ᵀ = tridMat a d b n := by
  rw [tridMat_def, tridMat_def, Matrix.tridiagonalMatrix_transpose]
/-- Leading `k × k` principal submatrix stability for `tridMat`. -/
@[simp, grind =]
theorem submatrix_castLE_tridMat [Zero R] (b d a : ℕ → R) {k n : ℕ} (h : k ≤ n) :
    (tridMat b d a n).submatrix (Fin.castLE h) (Fin.castLE h) = tridMat b d a k := by
  rw [tridMat_def, tridMat_def, Matrix.submatrix_castLE_tridiagonalMatrix]
/-- Semiring-homomorphism naturality of `tridMat` under `Matrix.map`. -/
@[simp, grind =]
theorem map_tridMat {S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (b d a : ℕ → R) (n : ℕ) :
    (tridMat b d a n).map f =
      tridMat (fun j ↦ f (b j)) (fun i ↦ f (d i)) (fun i ↦ f (a i)) n := by
  rw [tridMat_def, tridMat_def, Matrix.map_tridiagonalMatrix]

/-- Characterization of symmetry for `tridMat b d a n` by agreement of `b` and `a` on indices
`i` with `i + 1 < n`. -/
theorem isSymm_tridMat_iff [Zero R] (b d a : ℕ → R) (n : ℕ) :
    (tridMat b d a n).IsSymm ↔ ∀ i, i + 1 < n → b i = a i := by
  rw [Matrix.IsSymm, tridMat_transpose]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · have hij := congrFun (congrFun h ⟨i + 1, hi⟩) ⟨i, by omega⟩
    rw [tridMat_apply, tridMat_apply] at hij; simp only at hij
    split_ifs at hij <;> first | exact hij.symm | omega
  · ext i j; rw [tridMat_apply, tridMat_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact h i (h2 ▸ j.isLt)
    · exact (h j (h3 ▸ i.isLt)).symm
    · rfl
/-- If `b i = a i` for all `i + 1 < n`, then `tridMat b d a n` is symmetric. -/
@[simp]
theorem isSymm_tridMat_of_eq [Zero R] {b d a : ℕ → R} {n : ℕ}
    (h : ∀ i, i + 1 < n → b i = a i) : (tridMat b d a n).IsSymm :=
  (isSymm_tridMat_iff b d a n).mpr h

/-- Band characterization of `Matrix.IsTridiagonal`: a square matrix on `Fin n` is tridiagonal iff
`M i j = 0` whenever `|i - j| > 1`. -/
theorem isTridiagonal_iff_natAbs_sub_gt_one [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.IsTridiagonal ↔ ∀ i j : Fin n, 1 < ((i : ℤ) - (j : ℤ)).natAbs → M i j = 0 := by
  rw [Matrix.isTridiagonal_iff]
  exact ⟨fun h i j hij ↦ h i j (by omega),
    fun h i j hij ↦ h i j (by rcases hij with hij | hij <;> omega)⟩
/-- Every entry of `tridMat b d a n` outside the tridiagonal band (`|i - j| > 1`) vanishes. -/
theorem tridMat_apply_eq_zero_of_natAbs_sub_gt_one [Zero R] (b d a : ℕ → R) {n : ℕ}
    (i j : Fin n) (h : 1 < ((i : ℤ) - (j : ℤ)).natAbs) : tridMat b d a n i j = 0 :=
  (isTridiagonal_iff_natAbs_sub_gt_one (tridMat b d a n)).mp (isTridiagonal_tridMat b d a n) i j h

/-- An `n × n` matrix is tridiagonal iff it is of the form `tridMat b d a n` for some sequences
`b, d, a : ℕ → R`. -/
theorem isTridiagonal_iff_exists_tridMat [Zero R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.IsTridiagonal ↔ ∃ b d a : ℕ → R, M = tridMat b d a n := by
  refine ⟨fun hM ↦ ⟨fun k ↦ if hk : k + 1 < n then M ⟨k + 1, hk⟩ ⟨k, by omega⟩ else 0,
      fun k ↦ if hk : k < n then M ⟨k, hk⟩ ⟨k, hk⟩ else 0,
      fun k ↦ if hk : k + 1 < n then M ⟨k, by omega⟩ ⟨k + 1, hk⟩ else 0, ?_⟩, ?_⟩
  · ext i j
    have hi := i.isLt; have hj := j.isLt
    rw [tridMat_apply]
    by_cases h1 : (i : ℕ) = j
    · have hij : i = j := Fin.ext h1; subst hij; simp [hi]
    · by_cases h2 : (i : ℕ) + 1 = j
      · have hj' : (i : ℕ) + 1 < n := by omega
        have hj_eq : j = ⟨(i : ℕ) + 1, hj'⟩ := Fin.ext h2.symm
        subst hj_eq; simp [hj']
      · by_cases h3 : (i : ℕ) = (j : ℕ) + 1
        · have hi' : (j : ℕ) + 1 < n := by omega
          have hi_eq : i = ⟨(j : ℕ) + 1, hi'⟩ := Fin.ext h3
          subst hi_eq
          have hne2 : (j : ℕ) + 1 + 1 ≠ j := by omega
          simp [hne2, hi']
        · simp only [h1, h2, h3, ↓reduceIte]
          exact Matrix.isTridiagonal_iff.mp hM i j (by omega)
  · rintro ⟨b, d, a, rfl⟩; exact isTridiagonal_tridMat b d a n

/-- Negated superdiagonal sequence `p_i = -a_i`. -/
def negSuperdiag [Neg R] (a : ℕ → R) (i : ℕ) : R := -a i
/-- Definitional equation for `negSuperdiag`. -/
theorem negSuperdiag_def [Neg R] (a : ℕ → R) : negSuperdiag a = fun i ↦ -a i := rfl
/-- Evaluation of `negSuperdiag a` at `i`. -/
@[simp, grind =]
theorem negSuperdiag_apply [Neg R] (a : ℕ → R) (i : ℕ) : negSuperdiag a i = -a i := rfl
/-- Negated subdiagonal sequence `q_i = -b_i`. -/
def negSubdiag [Neg R] (b : ℕ → R) (i : ℕ) : R := -b i
/-- Definitional equation for `negSubdiag`. -/
theorem negSubdiag_def [Neg R] (b : ℕ → R) : negSubdiag b = fun i ↦ -b i := rfl
/-- Evaluation of `negSubdiag b` at `i`. -/
@[simp, grind =]
theorem negSubdiag_apply [Neg R] (b : ℕ → R) (i : ℕ) : negSubdiag b i = -b i := rfl

end TridiagonalMatrix

/-! ### 2. Reversal matrix properties and matrix rotation -/

section ReversalAndRotate

variable {R : Type*}

private theorem rev_eq_iff_add_add_one_eq {n : ℕ} (i j : Fin n) :
    i.rev = j ↔ (i : ℕ) + (j : ℕ) + 1 = n := by
  rw [Fin.ext_iff, Fin.val_rev]; have := i.isLt; have := j.isLt; omega

/-- The `n × n` reversal (anti-identity) matrix `J_n` with `1` on the anti-diagonal and `0`
elsewhere. -/
def reversal (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

/-- Anti-diagonal characterization of `reversal n R`: its `(i, j)`-entry is `1` when
`(i : ℕ) + (j : ℕ) + 1 = n` and `0` otherwise. -/
theorem reversal_apply_iff_add_add_one_eq {n : ℕ} [Zero R] [One R] (i j : Fin n) :
    reversal n R i j = if (i : ℕ) + (j : ℕ) + 1 = n then 1 else 0 := by
  simp [reversal, rev_eq_iff_add_add_one_eq]

private theorem reversal_eq_one_submatrix_revPerm [Zero R] [One R] (n : ℕ) :
    reversal n R = (1 : Matrix (Fin n) (Fin n) R).submatrix Fin.revPerm id := by
  ext i j
  simp [reversal, Fin.revPerm_apply, Matrix.one_apply]
/-- Over any commutative ring `R`, the determinant of the `n × n` reversal matrix is `1` or `-1`. -/
theorem det_reversal_eq_one_or_neg_one [CommRing R] (n : ℕ) :
    (reversal n R).det = 1 ∨ (reversal n R).det = -1 := by
  rw [reversal_eq_one_submatrix_revPerm, Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n))) with h | h <;>
    simp [h]

private theorem reversal_mul_self [Semiring R] (n : ℕ) :
    reversal n R * reversal n R = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single i.rev]
  · simp [reversal, Fin.rev_rev]
  · intro k _ hk; simp [reversal, hk.symm]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ i.rev))

private theorem reversal_transpose [Zero R] [One R] (n : ℕ) :
    (reversal n R)ᵀ = reversal n R := by
  ext i j
  simp [reversal, rev_eq_iff_add_add_one_eq, add_comm]

/-- Over any commutative ring `R`, the inverse of `reversal n R` is itself. -/
theorem reversal_inv [CommRing R] (n : ℕ) : (reversal n R)⁻¹ = reversal n R :=
  Matrix.inv_eq_right_inv (reversal_mul_self n)
/-- Both the transpose and the inverse of `reversal n R` equal `reversal n R`. -/
theorem reversal_transpose_and_inv [CommRing R] (n : ℕ) :
    (reversal n R)ᵀ = reversal n R ∧ (reversal n R)⁻¹ = reversal n R :=
  ⟨reversal_transpose n, reversal_inv n⟩

/-- The rotate `M^R = J_n M J_n` of an `n × n` matrix `M`, obtained by conjugating `M` by the
reversal matrix `reversal n R`. -/
def matrixRotate [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  reversal n R * M * reversal n R
/-- Definitional equation for `matrixRotate`. -/
theorem matrixRotate_def [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    matrixRotate M = reversal n R * M * reversal n R := rfl
/-- Entrywise evaluation of `matrixRotate`: `(M^R)_{i,j} = M_{rev(i), rev(j)}`. -/
@[simp, grind =]
theorem matrixRotate_apply [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    matrixRotate M i j = M i.rev j.rev := by
  rw [matrixRotate_def, Matrix.mul_apply]
  have hleft : ∀ k : Fin n, (reversal n R * M) i k = M i.rev k := fun k ↦ by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [reversal]
    · intro r _ hr; simp [reversal, hr.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i.rev))
  simp_rw [hleft]
  rw [Finset.sum_eq_single j.rev]
  · simp [reversal, Fin.rev_rev]
  · intro k _ hk
    have hrev : k.rev ≠ j := fun h ↦ hk (by rw [← h, Fin.rev_rev])
    simp [reversal, hrev]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ j.rev))
/-- `matrixRotate` equals simultaneous row-and-column reindexing by `Fin.revPerm`. -/
theorem matrixRotate_eq_submatrix_revPerm [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    matrixRotate M = M.submatrix Fin.revPerm Fin.revPerm := by ext i j; simp
/-- Rotating a square matrix twice recovers the original matrix. -/
@[simp]
theorem matrixRotate_involutive [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    matrixRotate (matrixRotate M) = M := by ext i j; simp
/-- A square matrix `M` over a semiring is centrosymmetric iff `M = matrixRotate M`. -/
theorem isCentrosymmetric_iff_eq_matrixRotate [Semiring R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    M.IsCentrosymmetric ↔ M = matrixRotate M := by
  dsimp only [Matrix.IsCentrosymmetric]
  constructor
  · intro h
    ext i j
    rw [matrixRotate_apply]
    exact h i j
  · intro h
    have h' : ∀ i j, M i j = M i.rev j.rev := fun i j ↦ by
      simpa [matrixRotate_apply] using congrFun (congrFun h i) j
    exact h'
/-- Matrix rotation preserves determinants over any commutative ring. -/
@[simp]
theorem det_matrixRotate [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (matrixRotate M).det = M.det := by
  rw [matrixRotate_eq_submatrix_revPerm, Matrix.det_submatrix_equiv_self Fin.revPerm M]
/-- Rotating `tridMat b d a n` reverses the main diagonal `d` and exchanges-and-reverses the
subdiagonal `b` and superdiagonal `a`. -/
@[simp, grind =]
theorem matrixRotate_tridMat [Semiring R] (b d a : ℕ → R) (n : ℕ) :
    matrixRotate (tridMat b d a n) =
      tridMat (fun k ↦ a (n - 2 - k)) (fun k ↦ d (n - 1 - k)) (fun k ↦ b (n - 2 - k)) n := by
  ext i j; rw [matrixRotate_apply, tridMat_apply, tridMat_apply]
  have := i.isLt; have := j.isLt; simp only [Fin.val_rev]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)

end ReversalAndRotate

/-! ### 3. Forward/backward pivot vectors, principal minors, and recurrences -/

section PivotsAndMinors

/-- Forward diagonal-pivot sequence `c_i` for `tridMat b d a n` (`0`-indexed: `c_1 = d_1` at `0`,
`c_{i+2} = d_{i+2} - a_{i+1} b_{i+1} / c_{i+1}` at `i + 1`). -/
def forwardPivot {K : Type*} [Field K] (b d a : ℕ → K) : ℕ → K
  | 0 => d 0
  | i + 1 => d (i + 1) - a i * b i / forwardPivot b d a i
/-- Initial value `forwardPivot b d a 0 = d 0`. -/
@[simp, grind =]
theorem forwardPivot_zero {K : Type*} [Field K] (b d a : ℕ → K) : forwardPivot b d a 0 = d 0 := rfl
/-- Step recurrence `forwardPivot b d a (i + 1) = d (i + 1) - a i * b i / forwardPivot b d a i`. -/
@[simp, grind =]
theorem forwardPivot_succ {K : Type*} [Field K] (b d a : ℕ → K) (i : ℕ) :
    forwardPivot b d a (i + 1) = d (i + 1) - a i * b i / forwardPivot b d a i := rfl
/-- Identification of `forwardPivot b d a` with `Matrix.tridiagonalPivot b d a`. -/
theorem forwardPivot_eq_tridiagonalPivot {K : Type*} [Field K] (b d a : ℕ → K) :
    forwardPivot b d a = Matrix.tridiagonalPivot b d a := by
  ext i; induction i with
  | zero => simp
  | succ k ih => rw [forwardPivot_succ, Matrix.tridiagonalPivot_succ, ih]; ring
/-- Pointwise identification of `forwardPivot b d a i` with `Matrix.tridiagonalPivot b d a i`. -/
theorem forwardPivot_apply_eq_tridiagonalPivot {K : Type*} [Field K] (b d a : ℕ → K) (i : ℕ) :
    forwardPivot b d a i = Matrix.tridiagonalPivot b d a i :=
  congrFun (forwardPivot_eq_tridiagonalPivot b d a) i

/-- Backward diagonal-pivot sequence `e_i` for `tridMat b d a n` (`0`-indexed on `0, …, n - 1`:
`e_{n-1} = d_{n-1}` and `e_i = d_i - a_i b_i / e_{i+1}` for `i + 1 < n`). -/
def backwardPivot {K : Type*} [Field K] (b d a : ℕ → K) (n i : ℕ) : K :=
  if i + 1 < n then d i - a i * b i / backwardPivot b d a n (i + 1) else d i
termination_by n - i
/-- Definitional equation for `backwardPivot`. -/
theorem backwardPivot_def {K : Type*} [Field K] (b d a : ℕ → K) (n i : ℕ) :
    backwardPivot b d a n i =
      if i + 1 < n then d i - a i * b i / backwardPivot b d a n (i + 1) else d i := by
  rw [backwardPivot]
/-- Terminal / out-of-range base value `backwardPivot b d a n i = d i` when `n ≤ i + 1`. -/
theorem backwardPivot_of_ge {K : Type*} [Field K] (b d a : ℕ → K) {n i : ℕ} (hi : n ≤ i + 1) :
    backwardPivot b d a n i = d i := by
  rw [backwardPivot_def]; have hnot : ¬ i + 1 < n := by omega
  simp [hnot]
/-- Terminal value `backwardPivot b d a (m + 1) m = d m`. -/
@[simp, grind =]
theorem backwardPivot_succ_self {K : Type*} [Field K] (b d a : ℕ → K) (m : ℕ) :
    backwardPivot b d a (m + 1) m = d m := backwardPivot_of_ge b d a le_rfl
/-- Terminal value `backwardPivot b d a n (n - 1) = d (n - 1)` when `1 ≤ n`. -/
theorem backwardPivot_last {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    backwardPivot b d a n (n - 1) = d (n - 1) := backwardPivot_of_ge b d a (by omega)
/-- Downward recurrence `backwardPivot b d a n i = d i - a i * b i / backwardPivot b d a n (i + 1)`
for `i + 1 < n`. -/
theorem backwardPivot_step {K : Type*} [Field K] (b d a : ℕ → K) {n i : ℕ} (hi : i + 1 < n) :
    backwardPivot b d a n i = d i - a i * b i / backwardPivot b d a n (i + 1) := by
  rw [backwardPivot_def]; simp [hi]

/-- Rotation duality between `backwardPivot` and `forwardPivot`: for `i < n`, `e_i` equals the
`(n - 1 - i)`-th forward pivot of the rotated tridiagonal matrix. -/
theorem backwardPivot_eq_forwardPivot_rotate {K : Type*} [Field K] (b d a : ℕ → K) {n i : ℕ}
    (hi : i < n) :
    backwardPivot b d a n i =
      forwardPivot (fun k ↦ a (n - 2 - k)) (fun k ↦ d (n - 1 - k)) (fun k ↦ b (n - 2 - k))
        (n - 1 - i) := by
  have haux : ∀ k i, i < n → n - 1 - i = k →
      backwardPivot b d a n i =
        forwardPivot (fun r ↦ a (n - 2 - r)) (fun r ↦ d (n - 1 - r)) (fun r ↦ b (n - 2 - r)) k := by
    intro k; induction k with
    | zero =>
      intro j hj hjk; rw [backwardPivot_of_ge b d a (by omega), forwardPivot_zero]; congr 1; omega
    | succ m ih =>
      intro j hj hjk; have hj1 : j + 1 < n := by omega
      have hd_idx : n - 1 - (m + 1) = j := by omega
      have hab_idx : n - 2 - m = j := by omega
      rw [backwardPivot_step b d a hj1, ih (j + 1) hj1 (by omega), forwardPivot_succ, hd_idx,
        hab_idx, mul_comm (b j) (a j)]
  exact haux (n - 1 - i) i hi rfl

/-- Leading principal minor vector `f_0, f_1, …, f_n` (`i : Fin (n + 1)`) of `tridMat b d a n`,
defined as the determinant of its top-left `i × i` principal submatrix. -/
def leadingMinor {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) (i : Fin (n + 1)) : R :=
  ((tridMat b d a n).submatrix (Fin.castLE (Nat.le_of_lt_succ i.isLt))
    (Fin.castLE (Nat.le_of_lt_succ i.isLt))).det
/-- Definitional equation for `leadingMinor`. -/
theorem leadingMinor_def {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) (i : Fin (n + 1)) :
    leadingMinor b d a n i =
      ((tridMat b d a n).submatrix (Fin.castLE (Nat.le_of_lt_succ i.isLt))
        (Fin.castLE (Nat.le_of_lt_succ i.isLt))).det := rfl
/-- Identification of `leadingMinor b d a n i` with `(tridMat b d a i).det`. -/
theorem leadingMinor_eq_det_tridMat {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) : leadingMinor b d a n i = (tridMat b d a i).det := by
  rw [leadingMinor_def, submatrix_castLE_tridMat]
/-- Empty leading minor normalization `f_0 = 1`. -/
@[simp, grind =]
theorem leadingMinor_zero {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) :
    leadingMinor b d a n 0 = 1 := by
  rw [leadingMinor_eq_det_tridMat, Fin.val_zero, tridMat_def, Matrix.det_tridiagonalMatrix_zero]
/-- First leading minor `f_1 = d_1` (`d 0` in `0`-indexed coordinates) when `1 ≤ n`. -/
theorem leadingMinor_one {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    leadingMinor b d a n ⟨1, by omega⟩ = d 0 := by
  rw [leadingMinor_eq_det_tridMat, tridMat_def, Matrix.det_tridiagonalMatrix_one]
/-- Full leading minor `f_n = det(A_n)`. -/
@[simp, grind =]
theorem leadingMinor_last {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) :
    leadingMinor b d a n (Fin.last n) = (tridMat b d a n).det := by
  rw [leadingMinor_eq_det_tridMat, Fin.val_last]

/-- Second-order linear difference equation for leading principal minors:
`f_{k+2} = d_{k+1} f_{k+1} - a_k b_k f_k` for `k + 2 ≤ n`. -/
theorem leadingMinor_add_two {R : Type*} [CommRing R] (b d a : ℕ → R) {n k : ℕ} (hk : k + 2 ≤ n) :
    leadingMinor b d a n ⟨k + 2, by omega⟩ =
      d (k + 1) * leadingMinor b d a n ⟨k + 1, by omega⟩ -
        a k * b k * leadingMinor b d a n ⟨k, by omega⟩ := by
  simp only [leadingMinor_eq_det_tridMat, tridMat_def]
  rw [Matrix.det_tridiagonalMatrix_add_two, mul_comm (b k) (a k)]
/-- Unified recurrence for `leadingMinor b d a n k.succ` across all `k : Fin n`. -/
theorem leadingMinor_succ {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (k : Fin n) :
    leadingMinor b d a n k.succ =
      d k * leadingMinor b d a n k.castSucc -
        if h : 0 < (k : ℕ) then a (k - 1) * b (k - 1) * leadingMinor b d a n ⟨k - 1, by omega⟩
        else 0 := by
  rcases k with ⟨_ | m, hm⟩
  · simp [leadingMinor_one b d a (by omega : 1 ≤ n)]
  · simp only [Fin.succ_mk, Fin.castSucc_mk, Nat.succ_pos m, ↓reduceDIte, Nat.add_sub_cancel]
    exact leadingMinor_add_two b d a (by omega)

/-- Trailing block index embedding `u ↦ i + u` (`Fin (n - i) → Fin n`) extracting rows/columns
`i .. n - 1`. -/
def trailingIndex {n : ℕ} (i : Fin (n + 1)) (u : Fin (n - i)) : Fin n := ⟨(i : ℕ) + u, by omega⟩
/-- Underlying natural-number value of `trailingIndex i u`. -/
@[simp, grind =]
theorem trailingIndex_val {n : ℕ} (i : Fin (n + 1)) (u : Fin (n - i)) :
    (trailingIndex i u : ℕ) = (i : ℕ) + u := rfl
/-- Trailing principal minor vector `g_1, …, g_n, g_{n+1}` (`i : Fin (n + 1)` corresponding to
1-indexed `g_{i+1}`) of `tridMat b d a n`, defined as the determinant of its bottom-right
`(n - i) × (n - i)` principal submatrix. -/
def trailingMinor {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) (i : Fin (n + 1)) : R :=
  ((tridMat b d a n).submatrix (trailingIndex i) (trailingIndex i)).det
/-- Definitional equation for `trailingMinor`. -/
theorem trailingMinor_def {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) (i : Fin (n + 1)) :
    trailingMinor b d a n i =
      ((tridMat b d a n).submatrix (trailingIndex i) (trailingIndex i)).det := rfl
/-- Restricting `tridMat b d a n` along `trailingIndex i` shifts the parameter sequences by `i`. -/
@[simp, grind =]
theorem submatrix_trailingIndex_tridMat {R : Type*} [Zero R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) :
    (tridMat b d a n).submatrix (trailingIndex i) (trailingIndex i) =
      tridMat (fun k ↦ b (i + k)) (fun k ↦ d (i + k)) (fun k ↦ a (i + k)) (n - i) := by
  ext u v
  rw [Matrix.submatrix_apply, tridMat_apply, tridMat_apply, trailingIndex_val, trailingIndex_val]
  split_ifs <;> first | rfl | (exfalso; omega)
/-- Identification of `trailingMinor b d a n i` with the determinant of the shifted `(n - i) ×
(n - i)` tridiagonal matrix. -/
theorem trailingMinor_eq_det_shifted_tridMat {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) :
    trailingMinor b d a n i =
      (tridMat (fun k ↦ b (i + k)) (fun k ↦ d (i + k)) (fun k ↦ a (i + k)) (n - i)).det := by
  rw [trailingMinor_def, submatrix_trailingIndex_tridMat]

/-- Rotation duality between `trailingMinor` and `leadingMinor`: `trailingMinor b d a n i` equals
the `i.rev`-th leading minor of `matrixRotate (tridMat b d a n)`. -/
theorem trailingMinor_eq_leadingMinor_rotate {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ)
    (i : Fin (n + 1)) :
    trailingMinor b d a n i =
      leadingMinor (fun k ↦ a (n - 2 - k)) (fun k ↦ d (n - 1 - k)) (fun k ↦ b (n - 2 - k))
        n i.rev := by
  have hrev : (i.rev : ℕ) = n - (i : ℕ) := by rw [Fin.val_rev]; have := i.isLt; omega
  let ψ : Fin (i.rev : ℕ) ≃ Fin (n - (i : ℕ)) := (finCongr hrev).trans Fin.revPerm
  have hsub :
      ((tridMat b d a n).submatrix (trailingIndex i) (trailingIndex i)).submatrix ψ ψ =
        (matrixRotate (tridMat b d a n)).submatrix (Fin.castLE (Nat.le_of_lt_succ i.rev.isLt))
          (Fin.castLE (Nat.le_of_lt_succ i.rev.isLt)) := by
    ext u v; simp only [Matrix.submatrix_apply, matrixRotate_apply]
    have hidx : ∀ w : Fin (i.rev : ℕ),
        trailingIndex i (ψ w) = (Fin.castLE (Nat.le_of_lt_succ i.rev.isLt) w).rev := fun w ↦ by
      ext; have := w.isLt
      simp only [trailingIndex_val, ψ, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply,
        Fin.val_rev, Fin.val_castLE, Fin.val_cast]
      omega
    rw [hidx u, hidx v]
  have hdet := Matrix.det_submatrix_equiv_self ψ
    ((tridMat b d a n).submatrix (trailingIndex i) (trailingIndex i))
  rw [trailingMinor_def, ← hdet, hsub, matrixRotate_tridMat, leadingMinor_def]
/-- Empty trailing minor normalization `g_{n+1} = 1` (`Fin.last n` in `0`-indexed coordinates). -/
@[simp, grind =]
theorem trailingMinor_last {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) :
    trailingMinor b d a n (Fin.last n) = 1 := by
  rw [trailingMinor_eq_leadingMinor_rotate, Fin.rev_last, leadingMinor_zero]
/-- Penultimate trailing minor `g_n = d_n` (`d (n - 1)` at index `n - 1`) when `1 ≤ n`. -/
theorem trailingMinor_pred_last {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (hn : 1 ≤ n) :
    trailingMinor b d a n ⟨n - 1, by omega⟩ = d (n - 1) := by
  rw [trailingMinor_eq_leadingMinor_rotate]
  have hrev : (⟨n - 1, by omega⟩ : Fin (n + 1)).rev = ⟨1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hrev, leadingMinor_one _ _ _ hn]; simp
/-- Full trailing minor `g_1 = det(A_n)` (index `0` in `0`-indexed coordinates). -/
@[simp, grind =]
theorem trailingMinor_zero {R : Type*} [CommRing R] (b d a : ℕ → R) (n : ℕ) :
    trailingMinor b d a n 0 = (tridMat b d a n).det := by
  rw [trailingMinor_eq_leadingMinor_rotate, Fin.rev_zero, leadingMinor_last,
    ← matrixRotate_tridMat, det_matrixRotate]
/-- Combined terminal minor identity `f_n = det(A_n) ∧ det(A_n) = g_1`. -/
theorem leadingMinor_last_eq_det_and_trailingMinor_zero {R : Type*} [CommRing R]
    (b d a : ℕ → R) (n : ℕ) :
    leadingMinor b d a n (Fin.last n) = (tridMat b d a n).det ∧
      (tridMat b d a n).det = trailingMinor b d a n 0 :=
  ⟨leadingMinor_last b d a n, (trailingMinor_zero b d a n).symm⟩

/-- Second-order linear difference equation for trailing principal minors:
`g_k = d_k g_{k+1} - a_k b_k g_{k+2}` for `k + 2 ≤ n`. -/
theorem trailingMinor_rec {R : Type*} [CommRing R] (b d a : ℕ → R) {n k : ℕ} (hk : k + 2 ≤ n) :
    trailingMinor b d a n ⟨k, by omega⟩ =
      d k * trailingMinor b d a n ⟨k + 1, by omega⟩ -
        a k * b k * trailingMinor b d a n ⟨k + 2, by omega⟩ := by
  let b' : ℕ → R := fun r ↦ a (n - 2 - r)
  let d' : ℕ → R := fun r ↦ d (n - 1 - r)
  let a' : ℕ → R := fun r ↦ b (n - 2 - r)
  let m : ℕ := n - 2 - k
  have hr0 : (⟨k, by omega⟩ : Fin (n + 1)).rev = ⟨m + 2, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hr1 : (⟨k + 1, by omega⟩ : Fin (n + 1)).rev = ⟨m + 1, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hr2 : (⟨k + 2, by omega⟩ : Fin (n + 1)).rev = ⟨m, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [trailingMinor_eq_leadingMinor_rotate, trailingMinor_eq_leadingMinor_rotate,
    trailingMinor_eq_leadingMinor_rotate, hr0, hr1, hr2]
  change leadingMinor b' d' a' n ⟨m + 2, by omega⟩ =
    d k * leadingMinor b' d' a' n ⟨m + 1, by omega⟩ -
      a k * b k * leadingMinor b' d' a' n ⟨m, by omega⟩
  rw [leadingMinor_add_two b' d' a' (by omega)]
  have hd_eq : d' (m + 1) = d k := by dsimp [d', m]; congr 1; omega
  have ha_eq : a' m = b k := by dsimp [a', m]; congr 1; omega
  have hb_eq : b' m = a k := by dsimp [b', m]; congr 1; omega
  rw [hd_eq, ha_eq, hb_eq, mul_comm (b k) (a k)]
/-- Unified downward recurrence for `trailingMinor b d a n k.castSucc` across all `k : Fin n`. -/
theorem trailingMinor_castSucc {R : Type*} [CommRing R] (b d a : ℕ → R) {n : ℕ} (k : Fin n) :
    trailingMinor b d a n k.castSucc =
      d k * trailingMinor b d a n k.succ -
        if h : (k : ℕ) + 1 < n then a k * b k * trailingMinor b d a n ⟨(k : ℕ) + 2, by omega⟩
        else 0 := by
  by_cases hk : (k : ℕ) + 1 < n
  · simp only [hk, ↓reduceDIte]; exact trailingMinor_rec b d a (by omega)
  · have hkn : (k : ℕ) = n - 1 := by have := k.isLt; omega
    have hn1 : 1 ≤ n := by have := k.isLt; omega
    have hcs : k.castSucc = ⟨n - 1, by omega⟩ := Fin.ext (by simp [hkn])
    have hsu : k.succ = Fin.last n := Fin.ext (by simp; omega)
    simp only [hk, ↓reduceDIte, sub_zero, hcs, hsu, trailingMinor_last, mul_one]
    rw [hkn, trailingMinor_pred_last b d a hn1]
/-- For a centrosymmetric tridiagonal matrix, trailing and reversed leading principal minors
coincide: `g_{n + 1 - i} = f_i` (`trailingMinor b d a n i.rev = leadingMinor b d a n i`). -/
theorem trailingMinor_rev_eq_leadingMinor_of_isCentrosymmetric {R : Type*} [CommRing R]
    {b d a : ℕ → R} {n : ℕ} (hcs : (tridMat b d a n).IsCentrosymmetric) (i : Fin (n + 1)) :
    trailingMinor b d a n i.rev = leadingMinor b d a n i := by
  rw [trailingMinor_eq_leadingMinor_rotate, Fin.rev_rev, leadingMinor_def, leadingMinor_def,
    ← matrixRotate_tridMat, ← (isCentrosymmetric_iff_eq_matrixRotate (tridMat b d a n)).mp hcs]

/-- Guarded forward pivot-product formula: if `forwardPivot b d a r ≠ 0` for all `r + 1 < i`,
then `leadingMinor b d a n i = ∏ r ∈ range i, forwardPivot b d a r`. -/
theorem leadingMinor_eq_prod_forwardPivot {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ)
    (i : Fin (n + 1)) (hc : ∀ r, r + 1 < (i : ℕ) → forwardPivot b d a r ≠ 0) :
    leadingMinor b d a n i = ∏ r ∈ Finset.range i, forwardPivot b d a r := by
  rw [leadingMinor_eq_det_tridMat, tridMat_def, forwardPivot_eq_tridiagonalPivot]
  exact Matrix.det_tridiagonalMatrix_eq_prod_range_tridiagonalPivot b d a fun r hr ↦ by
    simpa [← forwardPivot_apply_eq_tridiagonalPivot] using hc r hr
/-- Guarded one-step forward pivot factorization `f_{k+1} = c_{k+1} f_k` (`k : Fin n`) when
`forwardPivot b d a r ≠ 0` for all `r < k`. -/
theorem leadingMinor_succ_eq_forwardPivot_mul {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (k : Fin n) (hc : ∀ r < (k : ℕ), forwardPivot b d a r ≠ 0) :
    leadingMinor b d a n k.succ = forwardPivot b d a k * leadingMinor b d a n k.castSucc := by
  rw [leadingMinor_eq_prod_forwardPivot b d a n k.succ (fun r hr ↦ hc r (by simpa using hr)),
    leadingMinor_eq_prod_forwardPivot b d a n k.castSucc
      (fun r hr ↦ hc r (by simp at hr; omega)),
    Fin.val_succ, Fin.val_castSucc, Finset.prod_range_succ, mul_comm]
/-- If `forwardPivot b d a r ≠ 0` for all `r < i`, then `leadingMinor b d a n i ≠ 0`. -/
theorem leadingMinor_ne_zero_of_forwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K)
    (n : ℕ) (i : Fin (n + 1)) (hc : ∀ r < (i : ℕ), forwardPivot b d a r ≠ 0) :
    leadingMinor b d a n i ≠ 0 := by
  rw [leadingMinor_eq_prod_forwardPivot b d a n i (fun r hr ↦ hc r (by omega))]
  exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ hc r (Finset.mem_range.mp hr)

/-- Guarded backward pivot-product formula: if `backwardPivot b d a n r ≠ 0` for all `i < r < n`,
then `trailingMinor b d a n i = ∏ r ∈ Ico i n, backwardPivot b d a n r`. -/
theorem trailingMinor_eq_prod_backwardPivot {K : Type*} [Field K] (b d a : ℕ → K) (n : ℕ)
    (i : Fin (n + 1)) (he : ∀ r, (i : ℕ) < r → r < n → backwardPivot b d a n r ≠ 0) :
    trailingMinor b d a n i = ∏ r ∈ Finset.Ico (i : ℕ) n, backwardPivot b d a n r := by
  rw [trailingMinor_eq_leadingMinor_rotate]
  have hrev : (i.rev : ℕ) = n - (i : ℕ) := by rw [Fin.val_rev]; have := i.isLt; omega
  rw [leadingMinor_eq_prod_forwardPivot _ _ _ n i.rev]
  · rw [hrev]
    refine Finset.prod_bij (fun s _ ↦ n - 1 - s) ?_ ?_ ?_ ?_
    · intro s hs; have := Finset.mem_range.mp hs; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s₁ hs₁ s₂ hs₂ h
      have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂; omega
    · intro r hr; have := Finset.mem_Ico.mp hr
      exact ⟨n - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
    · intro s hs; have := Finset.mem_range.mp hs
      have hinv : n - 1 - (n - 1 - s) = s := by omega
      rw [backwardPivot_eq_forwardPivot_rotate b d a (by omega), hinv]
  · intro s hs; rw [hrev] at hs
    have hlt : n - 1 - s < n := by omega
    have hinv : n - 1 - (n - 1 - s) = s := by omega
    rw [← hinv, ← backwardPivot_eq_forwardPivot_rotate b d a hlt]
    exact he (n - 1 - s) (by omega) hlt
/-- Guarded one-step backward pivot factorization `g_k = e_k g_{k+1}` (`k : Fin n`) when
`backwardPivot b d a n r ≠ 0` for all `k < r < n`. -/
theorem trailingMinor_castSucc_eq_backwardPivot_mul {K : Type*} [Field K] (b d a : ℕ → K)
    {n : ℕ} (k : Fin n) (he : ∀ r, (k : ℕ) < r → r < n → backwardPivot b d a n r ≠ 0) :
    trailingMinor b d a n k.castSucc =
      backwardPivot b d a n k * trailingMinor b d a n k.succ := by
  rw [trailingMinor_eq_prod_backwardPivot b d a n k.castSucc
      (fun r hr1 hr2 ↦ he r (by simpa using hr1) hr2),
    trailingMinor_eq_prod_backwardPivot b d a n k.succ
      (fun r hr1 hr2 ↦ he r (by simp at hr1; omega) hr2), Fin.val_castSucc, Fin.val_succ]
  have hins : insert (k : ℕ) (Finset.Ico ((k : ℕ) + 1) n) = Finset.Ico (k : ℕ) n := by
    ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; have := k.isLt; omega
  rw [← hins, Finset.prod_insert (by simp)]
/-- If `backwardPivot b d a n r ≠ 0` for all `i ≤ r < n`, then `trailingMinor b d a n i ≠ 0`. -/
theorem trailingMinor_ne_zero_of_backwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K)
    (n : ℕ) (i : Fin (n + 1)) (he : ∀ r, (i : ℕ) ≤ r → r < n → backwardPivot b d a n r ≠ 0) :
    trailingMinor b d a n i ≠ 0 := by
  rw [trailingMinor_eq_prod_backwardPivot b d a n i (fun r hr1 hr2 ↦ he r (by omega) hr2)]
  exact Finset.prod_ne_zero_iff.mpr fun r hr ↦
    he r (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2

end PivotsAndMinors

/-! ### 4. Nonsingularity criteria, rational counterexamples, and positive definiteness -/

section NonsingularityAndPosDef

/-- Sufficient forward-pivot criterion for nonsingularity: if `forwardPivot b d a i ≠ 0` for all
`i < n`, then `(tridMat b d a n).det ≠ 0`. -/
theorem det_tridMat_ne_zero_of_forwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hc : ∀ i < n, forwardPivot b d a i ≠ 0) : (tridMat b d a n).det ≠ 0 := by
  rw [← leadingMinor_last]; exact leadingMinor_ne_zero_of_forwardPivot_ne_zero b d a n (.last n) hc
/-- Sufficient forward-pivot criterion for invertibility (`IsUnit`) of `tridMat b d a n`. -/
theorem isUnit_tridMat_of_forwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (hc : ∀ i < n, forwardPivot b d a i ≠ 0) : IsUnit (tridMat b d a n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (det_tridMat_ne_zero_of_forwardPivot_ne_zero b d a hc).isUnit
/-- Sufficient backward-pivot criterion for nonsingularity: if `backwardPivot b d a n i ≠ 0` for
all `i < n`, then `(tridMat b d a n).det ≠ 0`. -/
theorem det_tridMat_ne_zero_of_backwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (he : ∀ i < n, backwardPivot b d a n i ≠ 0) : (tridMat b d a n).det ≠ 0 := by
  rw [← trailingMinor_zero]
  exact trailingMinor_ne_zero_of_backwardPivot_ne_zero b d a n 0 fun r _ hr ↦ he r hr
/-- Sufficient backward-pivot criterion for invertibility (`IsUnit`) of `tridMat b d a n`. -/
theorem isUnit_tridMat_of_backwardPivot_ne_zero {K : Type*} [Field K] (b d a : ℕ → K) {n : ℕ}
    (he : ∀ i < n, backwardPivot b d a n i ≠ 0) : IsUnit (tridMat b d a n) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (det_tridMat_ne_zero_of_backwardPivot_ne_zero b d a he).isUnit

/-- Off-diagonal sequence `[1, 2]` (`0`-indexed) for the `3 × 3` symmetric example matrix `A`. -/
def section2SeqAA : ℕ → ℚ | 0 => 1 | 1 => 2 | _ => 0
/-- Entry equation for `section2SeqAA`. -/
theorem section2SeqAA_apply (k : ℕ) :
    section2SeqAA k = match k with | 0 => 1 | 1 => 2 | _ => 0 := rfl
/-- Main diagonal sequence `[1, 1, 3]` (`0`-indexed) for the `3 × 3` example matrix `A`. -/
def section2SeqAD : ℕ → ℚ | 0 => 1 | 1 => 1 | 2 => 3 | _ => 0
/-- Entry equation for `section2SeqAD`. -/
theorem section2SeqAD_apply (k : ℕ) :
    section2SeqAD k = match k with | 0 => 1 | 1 => 1 | 2 => 3 | _ => 0 := rfl
/-- The `3 × 3` symmetric tridiagonal matrix `A = trid([1, 2], [1, 1, 3], [1, 2])` over `ℚ`. -/
def section2MatA : Matrix (Fin 3) (Fin 3) ℚ := tridMat section2SeqAA section2SeqAD section2SeqAA 3
/-- Definitional unfolding of `section2MatA`. -/
theorem section2MatA_def :
    section2MatA = tridMat section2SeqAA section2SeqAD section2SeqAA 3 := rfl
/-- Subdiagonal sequence `[-1, 1]` (`0`-indexed) for the `3 × 3` example matrix `B`. -/
def section2SeqBB : ℕ → ℚ | 0 => -1 | 1 => 1 | _ => 0
/-- Main diagonal sequence `[3, 1, 1]` (`0`-indexed) for the `3 × 3` example matrix `B`. -/
def section2SeqBD : ℕ → ℚ | 0 => 3 | 1 => 1 | 2 => 1 | _ => 0
/-- Superdiagonal sequence `[2, 1]` (`0`-indexed) for the `3 × 3` example matrix `B`. -/
def section2SeqBA : ℕ → ℚ | 0 => 2 | 1 => 1 | _ => 0
/-- The `3 × 3` tridiagonal matrix `B = trid([-1, 1], [3, 1, 1], [2, 1])` over `ℚ`. -/
def section2MatB : Matrix (Fin 3) (Fin 3) ℚ := tridMat section2SeqBB section2SeqBD section2SeqBA 3
/-- Exact determinant `det(A) = -4` of `section2MatA`. -/
theorem det_section2MatA : section2MatA.det = -4 := by
  rw [section2MatA, tridMat_def, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
    Matrix.det_tridiagonalMatrix_zero]
  norm_num [section2SeqAA, section2SeqAD]
/-- Exact determinant `det(B) = 2` of `section2MatB`. -/
theorem det_section2MatB : section2MatB.det = 2 := by
  rw [section2MatB, tridMat_def, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
    Matrix.det_tridiagonalMatrix_zero]
  norm_num [section2SeqBB, section2SeqBD, section2SeqBA]

/-- Counterexample witness on `section2MatA`: `A` is nonsingular (`det(A) = -4 ≠ 0`), yet its
second forward pivot `c_2 = forwardPivot ... 1 = 0` vanishes (`c_1 = 1`, `e_3 = 3`,
`e_2 = -1/3`). -/
theorem section2MatA_counterexample :
    section2MatA.det = -4 ∧ IsUnit section2MatA ∧
      forwardPivot section2SeqAA section2SeqAD section2SeqAA 0 = 1 ∧
      forwardPivot section2SeqAA section2SeqAD section2SeqAA 1 = 0 ∧
      backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 2 = 3 ∧
      backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 1 = -1 / 3 := by
  have hdet := det_section2MatA
  have hu : IsUnit section2MatA := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; norm_num)
  have hc0 : forwardPivot section2SeqAA section2SeqAD section2SeqAA 0 = 1 := rfl
  have hc1 : forwardPivot section2SeqAA section2SeqAD section2SeqAA 1 = 0 := by
    norm_num [forwardPivot_succ, hc0, section2SeqAA, section2SeqAD]
  have he2 : backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 2 = 3 := by
    rw [backwardPivot_succ_self]; rfl
  have he1 : backwardPivot section2SeqAA section2SeqAD section2SeqAA 3 1 = -1 / 3 := by
    rw [backwardPivot_step _ _ _ (by omega : 1 + 1 < 3), he2]
    norm_num [section2SeqAA, section2SeqAD]
  exact ⟨hdet, hu, hc0, hc1, he2, he1⟩
/-- Counterexample witness on `section2MatB`: `B` is nonsingular (`det(B) = 2 ≠ 0`), yet its
second backward pivot `e_2 = backwardPivot ... 3 1 = 0` vanishes (`e_3 = 1`, `c_1 = 3`,
`c_2 = 5/3`). -/
theorem section2MatB_counterexample :
    section2MatB.det = 2 ∧ IsUnit section2MatB ∧
      backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 2 = 1 ∧
      backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 1 = 0 ∧
      forwardPivot section2SeqBB section2SeqBD section2SeqBA 0 = 3 ∧
      forwardPivot section2SeqBB section2SeqBD section2SeqBA 1 = 5 / 3 := by
  have hdet := det_section2MatB
  have hu : IsUnit section2MatB := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; norm_num)
  have he2 : backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 2 = 1 := by
    rw [backwardPivot_succ_self]; rfl
  have he1 : backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 1 = 0 := by
    rw [backwardPivot_step _ _ _ (by omega : 1 + 1 < 3), he2]
    norm_num [section2SeqBB, section2SeqBD, section2SeqBA]
  have hc0 : forwardPivot section2SeqBB section2SeqBD section2SeqBA 0 = 3 := rfl
  have hc1 : forwardPivot section2SeqBB section2SeqBD section2SeqBA 1 = 5 / 3 := by
    norm_num [forwardPivot_succ, hc0, section2SeqBB, section2SeqBD, section2SeqBA]
  exact ⟨hdet, hu, he2, he1, hc0, hc1⟩
/-- Non-totalization witness on `section2MatA`: regardless of what value `γ : ℚ` is assigned to
the ill-defined third forward pivot `c_3`, the unguarded product `c_1 * c_2 * γ` equals `0 ≠ -4 =
det(A)`. -/
theorem section2MatA_pivot_prod_ne_det (γ : ℚ) :
    forwardPivot section2SeqAA section2SeqAD section2SeqAA 0 *
        forwardPivot section2SeqAA section2SeqAD section2SeqAA 1 * γ = 0 ∧
      forwardPivot section2SeqAA section2SeqAD section2SeqAA 0 *
        forwardPivot section2SeqAA section2SeqAD section2SeqAA 1 * γ ≠ section2MatA.det := by
  obtain ⟨hdet, -, -, hc1, -, -⟩ := section2MatA_counterexample
  rw [hc1, hdet, mul_zero, zero_mul]; exact ⟨rfl, by norm_num⟩
/-- Non-totalization witness on `section2MatB`: regardless of what value `γ : ℚ` is assigned to
the ill-defined first backward pivot `e_1`, the unguarded product `γ * e_2 * e_3` equals `0 ≠ 2 =
det(B)`. -/
theorem section2MatB_pivot_prod_ne_det (γ : ℚ) :
    γ * backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 1 *
        backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 2 = 0 ∧
      γ * backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 1 *
        backwardPivot section2SeqBB section2SeqBD section2SeqBA 3 2 ≠ section2MatB.det := by
  obtain ⟨hdet, -, -, he1, -, -⟩ := section2MatB_counterexample
  rw [he1, hdet, mul_zero, zero_mul]; exact ⟨rfl, by norm_num⟩

private theorem forwardPivot_schur_shift {K : Type*} [Field K] (a d : ℕ → K) (k : ℕ) :
    forwardPivot (fun r ↦ a (r + 1)) (fun r ↦ if r = 0 then d 1 - a 0 * a 0 / d 0 else d (r + 1))
        (fun r ↦ a (r + 1)) k = forwardPivot a d a (k + 1) := by
  induction k with | zero => simp | succ r ih => simp [ih]

private theorem quadForm_tridMat_add_two {K : Type*} [Field K] (a d : ℕ → K) {m : ℕ}
    (hd0 : d 0 ≠ 0) (x : Fin (m + 2) → K) :
    let a' : ℕ → K := fun r ↦ a (r + 1)
    let d' : ℕ → K := fun r ↦ if r = 0 then d 1 - a 0 * a 0 / d 0 else d (r + 1)
    let y : Fin (m + 1) → K := fun i ↦ x i.succ
    x ⬝ᵥ (tridMat a d a (m + 2) *ᵥ x) =
      d 0 * (x 0 + (a 0 / d 0) * y 0) ^ 2 + y ⬝ᵥ (tridMat a' d' a' (m + 1) *ᵥ y) := by
  intro a' d' y
  have hrow0 : (tridMat a d a (m + 2) *ᵥ x) 0 = d 0 * x 0 + a 0 * y 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hrest : (∑ k : Fin m, tridMat a d a (m + 2) 0 k.succ.succ * x k.succ.succ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have h0 : tridMat a d a (m + 2) 0 k.succ.succ = 0 := by
          rw [tridMat_apply]
          have hz : ((0 : Fin (m + 2)) : ℕ) = 0 := rfl
          have hk2 : ((k.succ.succ : Fin (m + 2)) : ℕ) = (k : ℕ) + 2 := rfl
          rw [hz, hk2]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [h0, zero_mul]
    rw [hrest, add_zero, tridMat_apply, tridMat_apply]; simp [y]
  have hrows : ∀ i : Fin (m + 1), (tridMat a d a (m + 2) *ᵥ x) i.succ =
      (if i = 0 then a 0 * x 0 + (a 0 * a 0 / d 0) * y 0 else 0) +
        (tridMat a' d' a' (m + 1) *ᵥ y) i := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hj0 : tridMat a d a (m + 2) i.succ 0 * x 0 = if i = 0 then a 0 * x 0 else 0 := by
      by_cases hi0 : i = 0
      · subst hi0; simp [tridMat_apply]
      · have hval : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        have h0 : tridMat a d a (m + 2) i.succ 0 = 0 := by
          rw [tridMat_apply]; have hz : ((0 : Fin (m + 2)) : ℕ) = 0 := rfl
          rw [Fin.val_succ, hz]; split_ifs <;> first | rfl | (exfalso; omega)
        rw [h0, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
    have hsucc : ∀ l : Fin (m + 1), tridMat a d a (m + 2) i.succ l.succ * x l.succ =
        (if i = 0 ∧ l = 0 then (a 0 * a 0 / d 0) * y 0 else 0) +
          tridMat a' d' a' (m + 1) i l * y l := fun l ↦ by
      change tridMat a d a (m + 2) i.succ l.succ * y l = _; rw [tridMat_apply, tridMat_apply]
      by_cases hil : i = 0 ∧ l = 0
      · rcases hil with ⟨rfl, rfl⟩; simp [d']; ring
      · have hil_val : ¬ ((i : ℕ) = 0 ∧ (l : ℕ) = 0) :=
          fun ⟨h1, h2⟩ ↦ hil ⟨Fin.ext h1, Fin.ext h2⟩
        simp only [hil, ↓reduceIte, zero_add]; congr 1; simp only [Fin.val_succ, a', d']
        split_ifs <;> first | rfl | omega
    rw [hj0, Finset.sum_congr rfl fun l _ ↦ hsucc l, Finset.sum_add_distrib]
    have hdelta : (∑ l : Fin (m + 1), if i = 0 ∧ l = 0 then (a 0 * a 0 / d 0) * y 0 else 0) =
        if i = 0 then (a 0 * a 0 / d 0) * y 0 else 0 := by
      by_cases hi0 : i = 0; · subst hi0; simp
      · simp [hi0]
    rw [hdelta, ← add_assoc]
    change (if i = 0 then a 0 * x 0 else 0) + (if i = 0 then (a 0 * a 0 / d 0) * y 0 else 0) +
      (tridMat a' d' a' (m + 1) *ᵥ y) i = _
    by_cases hi0 : i = 0 <;> simp [hi0]
  rw [dotProduct, Fin.sum_univ_succ, hrow0,
    Finset.sum_congr rfl fun i _ ↦ by change y i * _ = _; rw [hrows i, mul_add],
    Finset.sum_add_distrib]
  have hsum0 : (∑ i : Fin (m + 1), y i * if i = 0 then a 0 * x 0 + a 0 * a 0 / d 0 * y 0 else 0) =
      y 0 * (a 0 * x 0 + a 0 * a 0 / d 0 * y 0) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi0; simp [hi0]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ 0))
  rw [hsum0]
  change x 0 * (d 0 * x 0 + a 0 * y 0) +
    (y 0 * (a 0 * x 0 + a 0 * a 0 / d 0 * y 0) + y ⬝ᵥ (tridMat a' d' a' (m + 1) *ᵥ y)) = _
  rw [← add_assoc]; congr 1; field_simp [hd0]

/-- Necessary and sufficient forward-pivot criterion for positive definiteness of a symmetric
tridiagonal matrix over any linearly ordered field: `(tridMat a d a n).PosDef` holds iff
`0 < forwardPivot a d a i` for all `i < n`. -/
theorem posDef_tridMat_symm_iff_forwardPivot_pos {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (a d : ℕ → K) (n : ℕ) :
    (tridMat a d a n).PosDef ↔ ∀ i < n, 0 < forwardPivot a d a i := by
  induction n generalizing a d with
  | zero =>
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨fun _ i hi ↦ by omega, fun _ ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (by simp), ?_⟩⟩
    intro x hx; exact False.elim (hx (Subsingleton.elim x 0))
  | succ k ih =>
    cases k with
    | zero =>
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨fun h i hi ↦ ?_,
        fun h ↦ ⟨Matrix.isHermitian_iff_isSymm.mpr (by simp), fun x hx ↦ ?_⟩⟩
      · have hi0 : i = 0 := by omega
        subst hi0
        simpa [dotProduct, Matrix.mulVec, tridMat_apply] using
          h.2 (x := fun _ ↦ 1) (fun h0 ↦ one_ne_zero (congrFun h0 0))
      · have hd0 : 0 < d 0 := by simpa using h 0 (by omega)
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
        have hq : star x ⬝ᵥ (tridMat a d a 1 *ᵥ x) = d 0 * (x 0) ^ 2 := by
          simp [dotProduct, Matrix.mulVec, tridMat_apply, sq]; ring
        rw [hq]; exact mul_pos hd0 (sq_pos_of_ne_zero hx0)
    | succ m =>
      let a' : ℕ → K := fun r ↦ a (r + 1)
      let d' : ℕ → K := fun r ↦ if r = 0 then d 1 - a 0 * a 0 / d 0 else d (r + 1)
      have hherm : (tridMat a d a (m + 2)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (by simp)
      have hherm' : (tridMat a' d' a' (m + 1)).IsHermitian :=
        Matrix.isHermitian_iff_isSymm.mpr (by simp)
      refine ⟨fun hPD ↦ ?_, fun hpiv ↦ ?_⟩
      · have hd0_pos : 0 < d 0 := by
          simpa [tridMat_apply] using hPD.diag_pos (i := (0 : Fin (m + 2)))
        have hPD' : (tridMat a' d' a' (m + 1)).PosDef := by
          rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hherm', fun y hy ↦ ?_⟩
          let x : Fin (m + 2) → K := Fin.cons (-(a 0 / d 0) * y 0) y
          have hx_ne : x ≠ 0 := fun hx0 ↦ hy (funext fun i ↦ by simpa [x] using congrFun hx0 i.succ)
          have hpos := hPD.dotProduct_mulVec_pos hx_ne
          rw [star_trivial, quadForm_tridMat_add_two a d hd0_pos.ne' x] at hpos
          have hcancel : x 0 + a 0 / d 0 * x (0 : Fin (m + 1)).succ = 0 := by simp [x]
          simpa [star_trivial, x, hcancel] using hpos
        have hpiv' := (ih a' d').mp hPD'
        rintro (_ | r) hi
        · simpa using hd0_pos
        · rw [← forwardPivot_schur_shift a d r]; exact hpiv' r (by omega)
      · have hd0_pos : 0 < d 0 := by simpa using hpiv 0 (by omega)
        have hPD' : (tridMat a' d' a' (m + 1)).PosDef :=
          (ih a' d').mpr fun r hr ↦ by rw [forwardPivot_schur_shift]; exact hpiv (r + 1) (by omega)
        rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hherm, fun x hx ↦ ?_⟩
        rw [star_trivial, quadForm_tridMat_add_two a d hd0_pos.ne' x]
        let y : Fin (m + 1) → K := fun i ↦ x i.succ
        by_cases hy : y = 0
        · have hy0 : y 0 = 0 := congrFun hy 0
          have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun j ↦ Fin.cases h0 (congrFun hy) j)
          have hrem : y ⬝ᵥ (tridMat a' d' a' (m + 1) *ᵥ y) = 0 := by simp [hy]
          change 0 < d 0 * (x 0 + a 0 / d 0 * y 0) ^ 2 + y ⬝ᵥ (tridMat a' d' a' (m + 1) *ᵥ y)
          rw [hy0, hrem, mul_zero, add_zero, add_zero]
          exact mul_pos hd0_pos (sq_pos_of_ne_zero hx0)
        · have hy_pos := hPD'.dotProduct_mulVec_pos hy; rw [star_trivial] at hy_pos
          exact add_pos_of_nonneg_of_pos (mul_nonneg hd0_pos.le (sq_nonneg _)) hy_pos
/-- Necessary and sufficient backward-pivot criterion for positive definiteness of a symmetric
tridiagonal matrix over any linearly ordered field: `(tridMat a d a n).PosDef` holds iff
`0 < backwardPivot a d a n i` for all `i < n`. -/
theorem posDef_tridMat_symm_iff_backwardPivot_pos {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (a d : ℕ → K) (n : ℕ) :
    (tridMat a d a n).PosDef ↔ ∀ i < n, 0 < backwardPivot a d a n i := by
  have hrot_pd : (tridMat a d a n).PosDef ↔ (matrixRotate (tridMat a d a n)).PosDef := by
    rw [matrixRotate_eq_submatrix_revPerm]
    refine ⟨fun h ↦ h.submatrix Fin.revPerm.injective, fun h ↦ ?_⟩
    have hid : (Fin.revPerm : Equiv.Perm (Fin n)) ∘ Fin.revPerm = id := funext fun x ↦ by simp
    simpa [Matrix.submatrix_submatrix, hid] using h.submatrix Fin.revPerm.injective
  rw [hrot_pd, matrixRotate_tridMat, posDef_tridMat_symm_iff_forwardPivot_pos]
  refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
  · rw [backwardPivot_eq_forwardPivot_rotate a d a hi]; exact h (n - 1 - i) (by omega)
  · have hlt : n - 1 - j < n := by omega
    have hinv : n - 1 - (n - 1 - j) = j := by omega
    rw [← hinv, ← backwardPivot_eq_forwardPivot_rotate a d a hlt]; exact h (n - 1 - j) hlt

end NonsingularityAndPosDef

/-! ### 5. Breakdown-free determinant algorithms (`DETGTRIF` and `DETGTRIG`) -/

section DeterminantAlgorithms

variable {K : Type*} [Field K]

/-- Tail-recursive forward pivot loop of `DETGTRIF`, advancing `m` while `m + 1 ≤ n` and
`forwardPivot b d a (m - 1) ≠ 0`. -/
noncomputable def detgtriFLoop (b d a : ℕ → K) (n m : ℕ) : ℕ := by
  classical
  exact if m + 1 ≤ n ∧ forwardPivot b d a (m - 1) ≠ 0 then detgtriFLoop b d a n (m + 1) else m
termination_by n - m

private theorem detgtriFLoop_spec (b d a : ℕ → K) {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) (hprev : ∀ r, r + 1 < m → forwardPivot b d a r ≠ 0) :
    m ≤ detgtriFLoop b d a n m ∧ detgtriFLoop b d a n m ≤ n ∧
      (∀ r, r + 1 < detgtriFLoop b d a n m → forwardPivot b d a r ≠ 0) ∧
      (detgtriFLoop b d a n m = n ∨ forwardPivot b d a (detgtriFLoop b d a n m - 1) = 0) := by
  classical
  have haux : ∀ s m, s = n - m → 1 ≤ m → m ≤ n → (∀ r, r + 1 < m → forwardPivot b d a r ≠ 0) →
      m ≤ detgtriFLoop b d a n m ∧ detgtriFLoop b d a n m ≤ n ∧
        (∀ r, r + 1 < detgtriFLoop b d a n m → forwardPivot b d a r ≠ 0) ∧
        (detgtriFLoop b d a n m = n ∨ forwardPivot b d a (detgtriFLoop b d a n m - 1) = 0) := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro m hs hm1 hmn hprev; rw [detgtriFLoop]; split_ifs with h
      · have hnext := ih (n - (m + 1)) (by omega) (m + 1) rfl (by omega) h.1 fun r hr ↦ by
          rcases (by omega : r + 1 < m ∨ r = m - 1) with hlt | rfl
          · exact hprev r hlt
          · exact h.2
        exact ⟨by omega, hnext.2.1, hnext.2.2.1, hnext.2.2.2⟩
      · refine ⟨le_rfl, hmn, hprev, ?_⟩
        by_cases heq : m = n; · exact Or.inl heq
        · refine Or.inr ?_; by_contra hne; exact h ⟨by omega, hne⟩
  exact haux (n - m) m rfl hm1 hmn hprev

/-- Stopping index `m` of the pivot loop in `DETGTRIF` (`0` when `n = 0`, and in `1 .. n` when
`1 ≤ n`). -/
noncomputable def detgtriFStop (b d a : ℕ → K) (n : ℕ) : ℕ :=
  if n = 0 then 0 else detgtriFLoop b d a n 1
/-- Definitional equation for `detgtriFStop` at `n = 0`. -/
@[simp, grind =]
theorem detgtriFStop_zero (b d a : ℕ → K) : detgtriFStop b d a 0 = 0 := rfl
/-- Bounds and stopping characterization of `detgtriFStop`: for `1 ≤ n`, `1 ≤ detgtriFStop b d a n
≤ n` and either `detgtriFStop b d a n = n` or `forwardPivot b d a (detgtriFStop b d a n - 1) = 0`.
-/
theorem detgtriFStop_spec (b d a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ detgtriFStop b d a n ∧ detgtriFStop b d a n ≤ n ∧
      (detgtriFStop b d a n = n ∨ forwardPivot b d a (detgtriFStop b d a n - 1) = 0) := by
  have hn0 : n ≠ 0 := by omega
  simp only [detgtriFStop, hn0, ↓reduceIte]
  have h := detgtriFLoop_spec b d a le_rfl hn fun _ hr ↦ by omega
  exact ⟨h.1, h.2.1, h.2.2.2⟩
/-- **Breakdown-freedom of `DETGTRIF`**: every forward pivot divisor `forwardPivot b d a r`
(`r + 1 < detgtriFStop b d a n`) encountered during the pivot loop is strictly nonzero. -/
theorem detgtriFStop_forwardPivot_ne_zero (b d a : ℕ → K) (n : ℕ) {r : ℕ}
    (hr : r + 1 < detgtriFStop b d a n) : forwardPivot b d a r ≠ 0 := by
  by_cases hn : n = 0; · subst hn; simp at hr
  · simp only [detgtriFStop, hn, ↓reduceIte] at hr
    exact (detgtriFLoop_spec b d a le_rfl (by omega) fun _ h ↦ by omega).2.2.1 r hr

/-- Auxiliary recursive sequence computing `f_0, f_1, …` in `DETGTRIF` using the pivot product up
to `detgtriFStop b d a n` and the three-term recurrence thereafter. -/
noncomputable def detgtriFSeq (b d a : ℕ → K) (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => d 0
  | k + 2 =>
    if k + 2 ≤ detgtriFStop b d a n then forwardPivot b d a (k + 1) * detgtriFSeq b d a n (k + 1)
    else d (k + 1) * detgtriFSeq b d a n (k + 1) - a k * b k * detgtriFSeq b d a n k
/-- Leading principal minor vector `(f_0, f_1, …, f_n)` computed by `DETGTRIF`. -/
noncomputable def detgtriFVec (b d a : ℕ → K) (n : ℕ) (i : Fin (n + 1)) : K :=
  detgtriFSeq b d a n i
/-- Determinant output `f_n` returned by `DETGTRIF`. -/
noncomputable def detgtriF (b d a : ℕ → K) (n : ℕ) : K := detgtriFVec b d a n (Fin.last n)
/-- Definitional equation for `detgtriF`. -/
theorem detgtriF_def (b d a : ℕ → K) (n : ℕ) : detgtriF b d a n = detgtriFVec b d a n (.last n) :=
  rfl
/-- **Exactness of `DETGTRIF` minor vector**: `detgtriFVec b d a n` coincides with `leadingMinor b d
a n` on every tridiagonal matrix over any field `K`. -/
@[simp, grind =]
theorem detgtriFVec_eq_leadingMinor (b d a : ℕ → K) (n : ℕ) :
    detgtriFVec b d a n = leadingMinor b d a n := by
  have hseq : ∀ j (hj : j ≤ n), detgtriFSeq b d a n j = leadingMinor b d a n ⟨j, by omega⟩ := by
    intro j; induction j using Nat.twoStepInduction with
    | zero => intro _; simp [detgtriFSeq]
    | one => intro hj; simp [detgtriFSeq, leadingMinor_one b d a hj]
    | more k ih0 ih1 =>
      intro hk; rw [detgtriFSeq]; split_ifs with hstop
      · rw [ih1 (by omega)]; symm
        exact leadingMinor_succ_eq_forwardPivot_mul b d a ⟨k + 1, by omega⟩ fun r hr ↦
          detgtriFStop_forwardPivot_ne_zero b d a n (by simp at hr; omega)
      · rw [ih1 (by omega), ih0 (by omega), leadingMinor_add_two b d a hk]
  ext ⟨i, hi⟩; exact hseq i (Nat.le_of_lt_succ hi)
/-- **Exactness of `DETGTRIF`**: `detgtriF b d a n = (tridMat b d a n).det` unconditionally over any
field `K`. -/
@[simp, grind =]
theorem detgtriF_eq_det (b d a : ℕ → K) (n : ℕ) : detgtriF b d a n = (tridMat b d a n).det := by
  rw [detgtriF_def, detgtriFVec_eq_leadingMinor, leadingMinor_last]

/-- Tail-recursive downward pivot loop of `DETGTRIG`, decrementing `m` while `2 ≤ m` and
`backwardPivot b d a n (m - 1) ≠ 0`. -/
noncomputable def detgtriGLoop (b d a : ℕ → K) (n m : ℕ) : ℕ := by
  classical
  exact if 2 ≤ m ∧ backwardPivot b d a n (m - 1) ≠ 0 then detgtriGLoop b d a n (m - 1) else m
termination_by m

private theorem detgtriGLoop_spec (b d a : ℕ → K) {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hprev : ∀ r, m ≤ r → r < n → backwardPivot b d a n r ≠ 0) :
    1 ≤ detgtriGLoop b d a n m ∧ detgtriGLoop b d a n m ≤ m ∧
      (∀ r, detgtriGLoop b d a n m ≤ r → r < n → backwardPivot b d a n r ≠ 0) ∧
      (detgtriGLoop b d a n m = 1 ∨ backwardPivot b d a n (detgtriGLoop b d a n m - 1) = 0) := by
  classical
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [detgtriGLoop]; split_ifs with h
    · have hnext := ih (m - 1) (by omega) (by omega) (by omega) fun r hr1 hr2 ↦ by
        rcases (by omega : m ≤ r ∨ r = m - 1) with hge | rfl
        · exact hprev r hge hr2
        · exact h.2
      exact ⟨hnext.1, by omega, hnext.2.2.1, hnext.2.2.2⟩
    · refine ⟨hm1, le_rfl, hprev, ?_⟩
      by_cases hm_eq : m = 1; · exact Or.inl hm_eq
      · refine Or.inr ?_; by_contra hne; exact h ⟨by omega, hne⟩

/-- Stopping 1-indexed position `m` of the downward pivot loop in `DETGTRIG` (`0` when `n = 0`, and
in `1 .. n` when `1 ≤ n`). -/
noncomputable def detgtriGStop (b d a : ℕ → K) (n : ℕ) : ℕ := detgtriGLoop b d a n n
/-- Definitional value `detgtriGStop b d a 0 = 0`. -/
@[simp, grind =]
theorem detgtriGStop_zero (b d a : ℕ → K) : detgtriGStop b d a 0 = 0 := by
  rw [detgtriGStop, detgtriGLoop]; simp
/-- Bounds and stopping characterization of `detgtriGStop`: for `1 ≤ n`, `1 ≤ detgtriGStop b d a n
≤ n` and either `detgtriGStop b d a n = 1` or `backwardPivot b d a n (detgtriGStop b d a n - 1) =
0`. -/
theorem detgtriGStop_spec (b d a : ℕ → K) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ detgtriGStop b d a n ∧ detgtriGStop b d a n ≤ n ∧
      (detgtriGStop b d a n = 1 ∨ backwardPivot b d a n (detgtriGStop b d a n - 1) = 0) := by
  have h := detgtriGLoop_spec b d a hn le_rfl fun _ hr1 hr2 ↦ by omega
  exact ⟨h.1, h.2.1, h.2.2.2⟩
/-- **Breakdown-freedom of `DETGTRIG`**: every backward pivot divisor `backwardPivot b d a n r`
(`detgtriGStop b d a n ≤ r < n`) encountered during the downward pivot loop is strictly nonzero. -/
theorem detgtriGStop_backwardPivot_ne_zero (b d a : ℕ → K) (n : ℕ) {r : ℕ}
    (hr1 : detgtriGStop b d a n ≤ r) (hr2 : r < n) : backwardPivot b d a n r ≠ 0 :=
  (detgtriGLoop_spec b d a (by omega) le_rfl fun _ h1 h2 ↦ by omega).2.2.1 r hr1 hr2

/-- Auxiliary downward-step sequence computing `g_{n+1}, g_n, …, g_1` in `DETGTRIG`. -/
noncomputable def detgtriGSeq (b d a : ℕ → K) (n : ℕ) : ℕ → K
  | 0 => 1
  | 1 => d (n - 1)
  | k + 2 =>
    let idx := n - (k + 2)
    if detgtriGStop b d a n ≤ idx + 1 then backwardPivot b d a n idx * detgtriGSeq b d a n (k + 1)
    else d idx * detgtriGSeq b d a n (k + 1) - a idx * b idx * detgtriGSeq b d a n k
/-- Trailing principal minor vector `(g_1, …, g_n, g_{n+1})` (`i : Fin (n + 1)` corresponding to
1-indexed `g_{i+1}`) computed by `DETGTRIG`. -/
noncomputable def detgtriGVec (b d a : ℕ → K) (n : ℕ) (i : Fin (n + 1)) : K :=
  detgtriGSeq b d a n (n - i)
/-- Determinant output `g_1` (`detgtriGVec b d a n 0`) returned by `DETGTRIG`. -/
noncomputable def detgtriG (b d a : ℕ → K) (n : ℕ) : K := detgtriGVec b d a n 0
/-- Definitional equation for `detgtriG`. -/
theorem detgtriG_def (b d a : ℕ → K) (n : ℕ) : detgtriG b d a n = detgtriGVec b d a n 0 := rfl
/-- **Exactness of `DETGTRIG` minor vector**: `detgtriGVec b d a n` coincides with `trailingMinor b
d a n` on every tridiagonal matrix over any field `K`. -/
@[simp, grind =]
theorem detgtriGVec_eq_trailingMinor (b d a : ℕ → K) (n : ℕ) :
    detgtriGVec b d a n = trailingMinor b d a n := by
  have hseq : ∀ s (hs : s ≤ n),
      detgtriGSeq b d a n s = trailingMinor b d a n ⟨n - s, by omega⟩ := by
    intro s; induction s using Nat.twoStepInduction with
    | zero =>
      intro _
      have hlast : (⟨n - 0, by omega⟩ : Fin (n + 1)) = .last n := Fin.ext (by simp)
      rw [hlast, trailingMinor_last]; rfl
    | one => intro hs; simpa [detgtriGSeq] using (trailingMinor_pred_last b d a hs).symm
    | more k ih0 ih1 =>
      intro hk; let idx := n - (k + 2)
      have h1 : n - (k + 1) = idx + 1 := by omega
      have h0 : n - k = idx + 2 := by omega
      rw [detgtriGSeq]; split_ifs with hstop
      · rw [ih1 (by omega)]
        have heq := trailingMinor_castSucc_eq_backwardPivot_mul b d a ⟨idx, by omega⟩
          fun r hr1 hr2 ↦ detgtriGStop_backwardPivot_ne_zero b d a n
            (by simp at hr1; omega) hr2
        simpa [Fin.castSucc_mk, Fin.succ_mk, idx, h1] using heq.symm
      · rw [ih1 (by omega), ih0 (by omega)]
        simpa [idx, h1, h0] using (trailingMinor_rec b d a (n := n) (k := idx) (by omega)).symm
  ext ⟨i, hi⟩
  have hsub : n - (n - i) = i := by omega
  simpa [detgtriGVec, hsub] using hseq (n - i) (Nat.sub_le n i)
/-- **Exactness of `DETGTRIG`**: `detgtriG b d a n = (tridMat b d a n).det` unconditionally over any
field `K`. -/
@[simp, grind =]
theorem detgtriG_eq_det (b d a : ℕ → K) (n : ℕ) : detgtriG b d a n = (tridMat b d a n).det := by
  rw [detgtriG_def, detgtriGVec_eq_trailingMinor, trailingMinor_zero]

end DeterminantAlgorithms

end Papers.arxiv_2208_12843
