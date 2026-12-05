module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flank D. M. Bezerra, Lucas A. Santos, "An
   extended version of the Cayley-Hamilton-Ziebur Theorem", arXiv:2210.01976,
   https://arxiv.org/abs/2210.01976. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.Exact
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Newton–Girard Hessenberg Determinants, Exterior-Power Traces, and Faà di Bruno's Formula

This module formalizes the algebraic and analytic combinatorial identities accompanying the main
semilinear Cayley–Hamilton–Ziebur theorem in Flank D. M. Bezerra and Lucas A. Santos,
*An extended version of the Cayley-Hamilton-Ziebur Theorem* (`arXiv:2210.01976v2`), proved under
standard Lean axioms:

1. **Newton–Girard Hessenberg determinants and exterior-power trace expansion**:
   - `newtonGirardMatrix A k`: the `k × k` lower-Hessenberg matrix with power-sum traces
     `tr(A ^ (r - c + 1))` on and below the diagonal (`c ≤ r`), descending integers
     `k - 1, k - 2, …, 1` on the superdiagonal (`c = r + 1`), and `0` strictly above the
     superdiagonal.
   - `det_newtonGirardMatrix`: over any commutative ring `R`,
     `(newtonGirardMatrix A k).det = (-1) ^ k * k! * A.charpolyRev.coeff k`, together with explicit
     `@[simp]` evaluations at `k = 0, 1, 2, 3` and the `2 × 2` and `3 × 3` trace formulas for
     `det A`.
   - `factorial_mul_exteriorPower_trace_eq_newtonGirardMatrix_det`,
     `exteriorPower_trace_eq_newtonGirardMatrix_det`, and `charpoly_eq_sum_newtonGirardMatrix_det`:
     expressing `tr(⋀^k A)` as `(1 / k!) * det(newtonGirardMatrix A k)` for every `k : ℕ` and
     expanding the characteristic polynomial of `A` accordingly.
2. **Faà di Bruno's formula in Bell-tuple and vector-partition forms**:
   - `faaDiBrunoTuples k`: the finite set of tuples `i : Fin k → ℕ` satisfying
     `∑ j : Fin k, (j.1 + 1) * i j = k`, with explicit characterizations for `k = 0, 1, 2, 3`.
   - `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_real` and
     `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`: the Bell-tuple higher chain rule for
     real compositions `F ∘ X : ℝ → ℝ` and complex-valued curves composed with holomorphic maps
     `F ∘ X : ℝ → ℂ`, plus explicit first-, second-, and third-order specializations.
   - `iteratedDeriv_comp_vec_eq_sum_orderedFinpartition`: the vector-valued ordered-partition
     Faà di Bruno expansion for `X : ℝ → (Fin n → ℂ)` and `F : (Fin n → ℂ) → (Fin n → ℂ)`.
   - Non-degenerate `3 × 3` matrix and cubic holomorphic composition benchmark witnesses.

## Main declarations

* `Papers.arxiv_2210_01976.newtonGirardMatrix`,
  `Papers.arxiv_2210_01976.det_newtonGirardMatrix`,
  `Papers.arxiv_2210_01976.det_newtonGirardMatrix_zero`,
  `Papers.arxiv_2210_01976.det_newtonGirardMatrix_one`,
  `Papers.arxiv_2210_01976.det_newtonGirardMatrix_two`,
  `Papers.arxiv_2210_01976.det_newtonGirardMatrix_three`
* `Papers.arxiv_2210_01976.factorial_mul_exteriorPower_trace_eq_newtonGirardMatrix_det`,
  `Papers.arxiv_2210_01976.exteriorPower_trace_eq_newtonGirardMatrix_det`,
  `Papers.arxiv_2210_01976.charpoly_eq_sum_newtonGirardMatrix_det`
* `Papers.arxiv_2210_01976.faaDiBrunoTuples`,
  `Papers.arxiv_2210_01976.mem_faaDiBrunoTuples_iff`,
  `Papers.arxiv_2210_01976.iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_real`,
  `Papers.arxiv_2210_01976.iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`,
  `Papers.arxiv_2210_01976.iteratedDeriv_comp_vec_eq_sum_orderedFinpartition`

## Source correspondence

* Section 1 (`n = 2` and `n = 3` trace-determinant identities):
  `det_fin_two_eq_half_trace_sq_sub`, `det_fin_three_eq_sixth_trace_cube_sub`.
* Section 2, Remark 2.3:
  `newtonGirardMatrix`, `det_newtonGirardMatrix`, `exteriorPower_trace_eq_newtonGirardMatrix_det`,
  `charpoly_eq_sum_newtonGirardMatrix_det`.
* Section 2, Remark 2.4:
  `faaDiBrunoTuples`, `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_real`,
  `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`,
  `iteratedDeriv_comp_vec_eq_sum_orderedFinpartition`.
-/

public section

open Polynomial
open scoped ContDiff Matrix

namespace Papers.arxiv_2210_01976

/-! ### Newton–Girard Hessenberg Matrix and Universal Determinant Identity -/

section NewtonGirard

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The `k × k` lower-Hessenberg Newton–Girard matrix associated to an `n × n` matrix `A`, with
power-sum traces `tr(A ^ (r - c + 1))` on and below the main diagonal (`c ≤ r`), descending
superdiagonal entries `k - 1 - r` when `c = r + 1`, and `0` strictly above the superdiagonal. -/
def newtonGirardMatrix (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c ↦
    if c.1 ≤ r.1 then (A ^ (r.1 - c.1 + 1)).trace
    else if c.1 = r.1 + 1 then ((k - 1 - r.1 : ℕ) : R)
    else 0

/-- Unfolding identity for `newtonGirardMatrix`. -/
theorem newtonGirardMatrix_def (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    newtonGirardMatrix A k = Matrix.of fun r c : Fin k ↦
      if c.1 ≤ r.1 then (A ^ (r.1 - c.1 + 1)).trace
      else if c.1 = r.1 + 1 then ((k - 1 - r.1 : ℕ) : R)
      else 0 := by
  rfl

/-- Pointwise formula for `(r, c)`-entries of `newtonGirardMatrix A k`. -/
theorem newtonGirardMatrix_apply (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (r c : Fin k) :
    newtonGirardMatrix A k r c =
      if c.1 ≤ r.1 then (A ^ (r.1 - c.1 + 1)).trace
      else if c.1 = r.1 + 1 then ((k - 1 - r.1 : ℕ) : R)
      else 0 := by
  rfl

/-- On and below the main diagonal (`c ≤ r`), `newtonGirardMatrix A k r c` is
`tr(A ^ (r - c + 1))`. -/
@[simp, grind =]
theorem newtonGirardMatrix_apply_of_le (A : Matrix (Fin n) (Fin n) R) {k : ℕ} {r c : Fin k}
    (h : c.1 ≤ r.1) :
    newtonGirardMatrix A k r c = (A ^ (r.1 - c.1 + 1)).trace := by
  rw [newtonGirardMatrix_apply]
  split_ifs; rfl

/-- On the superdiagonal (`c = r + 1`), `newtonGirardMatrix A k r c` equals `k - 1 - r`. -/
@[simp, grind =]
theorem newtonGirardMatrix_apply_superdiag (A : Matrix (Fin n) (Fin n) R) {k : ℕ} {r c : Fin k}
    (h : c.1 = r.1 + 1) :
    newtonGirardMatrix A k r c = ((k - 1 - r.1 : ℕ) : R) := by
  rw [newtonGirardMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Strictly above the superdiagonal (`r + 1 < c`), `newtonGirardMatrix A k r c` vanishes. -/
@[simp, grind =]
theorem newtonGirardMatrix_apply_of_gt (A : Matrix (Fin n) (Fin n) R) {k : ℕ} {r c : Fin k}
    (h : r.1 + 1 < c.1) :
    newtonGirardMatrix A k r c = 0 := by
  rw [newtonGirardMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Companion lower-Hessenberg matrix with ascending superdiagonal `1, 2, …, k - 1`, whose
top-left `j × j` principal submatrices are independent of the ambient size `k`. -/
private def newtonAscMatrix (A : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r c ↦
    if c.1 ≤ r.1 then (A ^ (r.1 - c.1 + 1)).trace
    else if c.1 = r.1 + 1 then ((r.1 + 1 : ℕ) : R)
    else 0

/-- Anti-transposition (transposing and reversing row and column indices via `Fin.revPerm`) sends
`newtonAscMatrix A k` to `newtonGirardMatrix A k`. -/
private lemma newtonGirardMatrix_eq_submatrix_transpose_newtonAscMatrix
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    newtonGirardMatrix A k = (newtonAscMatrix A k)ᵀ.submatrix Fin.revPerm Fin.revPerm := by
  ext r c
  simp only [newtonGirardMatrix, newtonAscMatrix, Matrix.submatrix_apply, Matrix.transpose_apply,
    Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
  have hr : r.1 < k := r.2
  have hc : c.1 < k := c.2
  split_ifs with h1 h2 h3 h4 h5
  · have hsub : k - (c.1 + 1) - (k - (r.1 + 1)) + 1 = r.1 - c.1 + 1 := by omega
    rw [hsub]
  · omega
  · omega
  · omega
  · have hval : k - (c.1 + 1) + 1 = k - 1 - r.1 := by omega
    rw [hval]
  · omega
  · omega
  · omega
  · rfl

private lemma det_newtonGirardMatrix_eq_det_newtonAscMatrix
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (newtonGirardMatrix A k).det = (newtonAscMatrix A k).det := by
  rw [newtonGirardMatrix_eq_submatrix_transpose_newtonAscMatrix,
    Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

private lemma factorial_mul_prod_shift (j d : ℕ) :
    j.factorial * ∏ r : Fin d, (j + r.1 + 1) = (j + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ (j + d), mul_comm]

private lemma det_submatrix_newtonAscMatrix_succ
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) (j : Fin (k + 1)) :
    ((newtonAscMatrix A (k + 1)).submatrix Fin.castSucc j.succAbove).det =
      (newtonAscMatrix A j.1).det *
        ∏ r : Fin (k - j.1), ((j.1 + r.1 + 1 : ℕ) : R) := by
  have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
  let e : Fin j.1 ⊕ Fin (k - j.1) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hj))
  set N := (newtonAscMatrix A (k + 1)).submatrix Fin.castSucc j.succAbove
  rw [← Matrix.det_submatrix_equiv_self e N]
  let B₂₁ : Matrix (Fin (k - j.1)) (Fin j.1) R := fun r c ↦ N (e (Sum.inr r)) (e (Sum.inl c))
  let B₂₂ : Matrix (Fin (k - j.1)) (Fin (k - j.1)) R :=
    fun r c ↦ N (e (Sum.inr r)) (e (Sum.inr c))
  have hblocks : N.submatrix e e = Matrix.fromBlocks (newtonAscMatrix A j.1) 0 B₂₁ B₂₂ := by
    ext (r | r) (c | c)
    · simp only [N, e, Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
        finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁]
      have hcj : (Fin.cast (Nat.add_sub_of_le hj) (Fin.castAdd (k - j.1) c)).castSucc < j := by
        simp [Fin.lt_def]
      rw [Fin.succAbove_of_castSucc_lt _ _ hcj]
      simp only [newtonAscMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]
    · simp only [N, e, Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      have hge : j ≤ (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j.1 c)).castSucc := by
        simp [Fin.le_def]
      rw [Fin.succAbove_of_le_castSucc _ _ hge]
      simp only [newtonAscMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_cast,
        Fin.val_castAdd, Fin.val_succ, Fin.val_natAdd]
      have hrlt : r.1 < j.1 := r.2
      split_ifs <;> first | rfl | omega
    · rfl
    · rfl
  rw [hblocks, Matrix.det_fromBlocks_zero₁₂]
  congr 1
  have htri : B₂₂.IsLowerTriangular := by
    intro r c hrc
    simp only [B₂₂, N, e, Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
      finSumFinEquiv_apply_right]
    have hge : j ≤ (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j.1 c)).castSucc := by
      simp [Fin.le_def]
    rw [Fin.succAbove_of_le_castSucc _ _ hge]
    simp only [newtonAscMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd,
      Fin.val_succ]
    have hlt : r.1 < c.1 := hrc
    split_ifs <;> first | rfl | omega
  rw [Matrix.det_of_isLowerTriangular B₂₂ htri]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  simp only [B₂₂, N, e, Matrix.submatrix_apply, Equiv.trans_apply, finCongr_apply,
    finSumFinEquiv_apply_right]
  have hge : j ≤ (Fin.cast (Nat.add_sub_of_le hj) (Fin.natAdd j.1 r)).castSucc := by
    simp [Fin.le_def]
  rw [Fin.succAbove_of_le_castSucc _ _ hge]
  simp only [newtonAscMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd,
    Fin.val_succ]
  split_ifs <;> first | rfl | omega

private lemma det_newtonAscMatrix (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (newtonAscMatrix A k).det = (-1 : R) ^ k * (k.factorial : R) * A.charpolyRev.coeff k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · simp
    · rw [Matrix.det_succ_row _ (Fin.last k)]
      simp only [Fin.val_last, Fin.succAbove_last]
      have hterm : ∀ j : Fin (k + 1),
          (-1 : R) ^ (k + j.1) * newtonAscMatrix A (k + 1) (Fin.last k) j *
              ((newtonAscMatrix A (k + 1)).submatrix Fin.castSucc j.succAbove).det =
            (-1 : R) ^ k * (k.factorial : R) *
              (A.charpolyRev.coeff j.1 * (A ^ (k - j.1 + 1)).trace) := by
        intro j
        have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
        have hentry : newtonAscMatrix A (k + 1) (Fin.last k) j = (A ^ (k - j.1 + 1)).trace := by
          simp only [newtonAscMatrix, Matrix.of_apply, Fin.val_last]
          split_ifs; rfl
        rw [hentry, det_submatrix_newtonAscMatrix_succ, ih j.1 j.2]
        have hfact : (j.1.factorial : R) * ∏ r : Fin (k - j.1), ((j.1 + r.1 + 1 : ℕ) : R) =
            (k.factorial : R) := by
          have hnat := congrArg (Nat.cast (R := R)) (factorial_mul_prod_shift j.1 (k - j.1))
          rw [Nat.add_sub_of_le hj, Nat.cast_mul, Nat.cast_prod] at hnat
          simpa [Nat.cast_add, add_assoc] using hnat
        have hsign : (-1 : R) ^ (k + j.1) * (-1 : R) ^ j.1 = (-1 : R) ^ k := by
          rw [pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
        calc
          (-1 : R) ^ (k + j.1) * (A ^ (k - j.1 + 1)).trace *
              ((-1 : R) ^ j.1 * (j.1.factorial : R) * A.charpolyRev.coeff j.1 *
                ∏ r : Fin (k - j.1), ((j.1 + r.1 + 1 : ℕ) : R))
            = ((-1 : R) ^ (k + j.1) * (-1 : R) ^ j.1) *
                ((j.1.factorial : R) * ∏ r : Fin (k - j.1), ((j.1 + r.1 + 1 : ℕ) : R)) *
                (A.charpolyRev.coeff j.1 * (A ^ (k - j.1 + 1)).trace) := by ring
          _ = (-1 : R) ^ k * (k.factorial : R) *
                (A.charpolyRev.coeff j.1 * (A ^ (k - j.1 + 1)).trace) := by rw [hsign, hfact]
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ A.charpolyRev.coeff m * (A ^ (k - m + 1)).trace) (k + 1),
        ← Finset.sum_range_reflect]
      have hsum_eq :
          (∑ j ∈ Finset.range (k + 1),
              A.charpolyRev.coeff (k + 1 - 1 - j) * (A ^ (k - (k + 1 - 1 - j) + 1)).trace) =
            ∑ j ∈ Finset.range (k + 1),
              A.charpolyRev.coeff (k + 1 - (j + 1)) * (A ^ (j + 1)).trace := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt : j < k + 1 := Finset.mem_range.mp hj
        have h1 : k + 1 - 1 - j = k + 1 - (j + 1) := by omega
        have h2 : k - (k + 1 - (j + 1)) + 1 = j + 1 := by omega
        rw [h1, h2]
      rw [hsum_eq]
      have hnewton := Matrix.mul_coeff_charpolyRev_eq_neg_sum A (k + 1)
      have hsum_neg :
          (∑ j ∈ Finset.range (k + 1),
              A.charpolyRev.coeff (k + 1 - (j + 1)) * (A ^ (j + 1)).trace) =
            -(((k + 1 : ℕ) : R) * A.charpolyRev.coeff (k + 1)) := by
        linear_combination hnewton
      rw [hsum_neg, Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring

/-- **Universal Newton–Girard Hessenberg determinant identity**: over any commutative ring `R`,
the determinant of the `k × k` Newton–Girard Hessenberg matrix of `A` equals
`(-1) ^ k * k! * A.charpolyRev.coeff k`. -/
theorem det_newtonGirardMatrix (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (newtonGirardMatrix A k).det = (-1 : R) ^ k * (k.factorial : R) * A.charpolyRev.coeff k := by
  rw [det_newtonGirardMatrix_eq_det_newtonAscMatrix, det_newtonAscMatrix]

/-- Determinant of the `0 × 0` Newton–Girard matrix. -/
@[grind =]
theorem det_newtonGirardMatrix_zero (A : Matrix (Fin n) (Fin n) R) :
    (newtonGirardMatrix A 0).det = 1 := by
  simp

/-- Determinant of the `1 × 1` Newton–Girard matrix: `det [tr(A)] = tr(A)`. -/
@[grind =]
theorem det_newtonGirardMatrix_one (A : Matrix (Fin n) (Fin n) R) :
    (newtonGirardMatrix A 1).det = A.trace := by
  simp

/-- Determinant of the `2 × 2` Newton–Girard matrix: `tr(A) ^ 2 - tr(A ^ 2)`. -/
@[simp, grind =]
theorem det_newtonGirardMatrix_two (A : Matrix (Fin n) (Fin n) R) :
    (newtonGirardMatrix A 2).det = A.trace ^ 2 - (A ^ 2).trace := by
  rw [Matrix.det_fin_two]
  simp [sq]

/-- Determinant of the `3 × 3` Newton–Girard matrix:
`tr(A) ^ 3 - 3 * tr(A) * tr(A ^ 2) + 2 * tr(A ^ 3)`. -/
@[simp, grind =]
theorem det_newtonGirardMatrix_three (A : Matrix (Fin n) (Fin n) R) :
    (newtonGirardMatrix A 3).det =
      A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace := by
  rw [Matrix.det_fin_three]
  simp
  ring

/-- Trace formula for the determinant of a `2 × 2` matrix over a characteristic-zero field:
`det(A) = (1 / 2) * (tr(A) ^ 2 - tr(A ^ 2))`. -/
theorem det_fin_two_eq_half_trace_sq_sub {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 2) (Fin 2) K) :
    A.det = (1 / 2 : K) * (A.trace ^ 2 - (A ^ 2).trace) := by
  have hdet := det_newtonGirardMatrix A 2
  have hcard : A.charpolyRev.coeff 2 = (-1 : K) ^ 2 * A.det := by
    simpa using Matrix.coeff_charpolyRev_card A
  rw [det_newtonGirardMatrix_two, hcard] at hdet
  norm_num at hdet
  field_simp
  linear_combination -hdet

/-- Trace formula for the determinant of a `3 × 3` matrix over a characteristic-zero field:
`det(A) = (1 / 6) * (tr(A) ^ 3 - 3 * tr(A) * tr(A ^ 2) + 2 * tr(A ^ 3))`. -/
theorem det_fin_three_eq_sixth_trace_cube_sub {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Fin 3) (Fin 3) K) :
    A.det = (1 / 6 : K) * (A.trace ^ 3 - 3 * A.trace * (A ^ 2).trace + 2 * (A ^ 3).trace) := by
  have hdet := det_newtonGirardMatrix A 3
  have hcard : A.charpolyRev.coeff 3 = (-1 : K) ^ 3 * A.det := by
    simpa using Matrix.coeff_charpolyRev_card A
  rw [det_newtonGirardMatrix_three, hcard] at hdet
  norm_num at hdet
  field_simp
  linear_combination -hdet

end NewtonGirard

/-! ### Exterior-Power Trace and Characteristic Polynomial Formula -/

section ExteriorPowerCharpoly

variable {n : ℕ}

/-- Over any commutative ring `R`, the `k`-th coefficient of `A.charpolyRev` equals `(-1) ^ k`
times the trace of `⋀^k A.toLin'` on `⋀[R]^k (Fin n → R)`. -/
theorem coeff_charpolyRev_eq_sign_exteriorPower_trace {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    A.charpolyRev.coeff k =
      (-1 : R) ^ k *
        LinearMap.trace R (⋀[R]^k (Fin n → R)) (_root_.exteriorPower.map k A.toLin') := by
  have h := LinearMap.coeff_projectiveCharpolyRev_eq_sign_projectiveTrace_exteriorPower
    (R := R) (M := Fin n → R) A.toLin' k
  rw [LinearMap.projectiveCharpolyRev_eq_reverse_charpoly, Matrix.charpoly_toLin',
    Matrix.reverse_charpoly, LinearMap.projectiveTrace_eq_trace] at h
  exact h

/-- Division-free exterior-power trace formula over any commutative ring `R`:
`k! * tr(⋀^k A.toLin') = det(newtonGirardMatrix A k)` for every `k : ℕ`. -/
theorem factorial_mul_exteriorPower_trace_eq_newtonGirardMatrix_det {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (k.factorial : R) *
        LinearMap.trace R (⋀[R]^k (Fin n → R)) (_root_.exteriorPower.map k A.toLin') =
      (newtonGirardMatrix A k).det := by
  rw [det_newtonGirardMatrix, coeff_charpolyRev_eq_sign_exteriorPower_trace]
  have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc
    (k.factorial : R) *
        LinearMap.trace R (⋀[R]^k (Fin n → R)) (_root_.exteriorPower.map k A.toLin')
      = ((-1 : R) ^ k * (-1 : R) ^ k) * (k.factorial : R) *
          LinearMap.trace R (⋀[R]^k (Fin n → R)) (_root_.exteriorPower.map k A.toLin') := by
        rw [hsign, one_mul]
    _ = (-1 : R) ^ k * (k.factorial : R) *
          ((-1 : R) ^ k *
            LinearMap.trace R (⋀[R]^k (Fin n → R)) (_root_.exteriorPower.map k A.toLin')) := by
        ring

/-- **Exterior-power trace as normalized Hessenberg determinant**: for every `n × n` complex matrix
`A` and every degree `k : ℕ` (including `k > n`, where both sides vanish),
`tr(⋀^k A.toLin') = (1 / k!) * det(newtonGirardMatrix A k)`. -/
theorem exteriorPower_trace_eq_newtonGirardMatrix_det
    (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    LinearMap.trace ℂ (⋀[ℂ]^k (Fin n → ℂ)) (_root_.exteriorPower.map k A.toLin') =
      (1 / (k.factorial : ℂ)) * (newtonGirardMatrix A k).det := by
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← factorial_mul_exteriorPower_trace_eq_newtonGirardMatrix_det A k]
  field_simp [hfac]

/-- Coefficient formula for `A.charpoly` in terms of `det(newtonGirardMatrix A k)` for `k ≤ n`. -/
theorem coeff_charpoly_sub_eq_newtonGirardMatrix_det
    (A : Matrix (Fin n) (Fin n) ℂ) {k : ℕ} (hk : k ≤ n) :
    A.charpoly.coeff (n - k) =
      (-1 : ℂ) ^ k * ((1 / (k.factorial : ℂ)) * (newtonGirardMatrix A k).det) := by
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have hk' : k ≤ Module.finrank ℂ (Fin n → ℂ) := hfin.symm ▸ hk
  have hc := LinearMap.coeff_charpoly_sub_eq_sign_trace_exteriorPower A.toLin' hk'
  rw [Matrix.charpoly_toLin', hfin, exteriorPower_trace_eq_newtonGirardMatrix_det] at hc
  exact hc

/-- **Characteristic polynomial expansion via Newton–Girard Hessenberg determinants**:
`A.charpoly = ∑_{k=0}^n X ^ (n - k) * C ((-1) ^ k * (1 / k!) * det(newtonGirardMatrix A k))`. -/
theorem charpoly_eq_sum_newtonGirardMatrix_det (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.X ^ (n - k) *
          Polynomial.C
            ((-1 : ℂ) ^ k * ((1 / (k.factorial : ℂ)) * (newtonGirardMatrix A k).det)) := by
  have hcp := LinearMap.charpoly_eq_sum_trace_exteriorPower A.toLin'
  rw [Matrix.charpoly_toLin', Module.finrank_fin_fun ℂ] at hcp
  rw [hcp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [exteriorPower_trace_eq_newtonGirardMatrix_det, mul_comm]

end ExteriorPowerCharpoly

/-! ### Bell-Tuple Index Set (`faaDiBrunoTuples`) -/

section FaaDiBrunoTuples

/-- The finite set of nonnegative integer `k`-tuples `i = (i₁, …, iₖ)` indexed by `Fin k` satisfying
the weighted partition relation `∑_{j=0}^{k-1} (j + 1) * i_j = k`. -/
def faaDiBrunoTuples (k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
    fun i ↦ ∑ j : Fin k, (j.1 + 1) * i j = k

/-- Unfolding identity for `faaDiBrunoTuples`. -/
theorem faaDiBrunoTuples_def (k : ℕ) :
    faaDiBrunoTuples k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (k + 1)).filter
        fun i ↦ ∑ j : Fin k, (j.1 + 1) * i j = k := by
  rfl

/-- Membership characterization: `i ∈ faaDiBrunoTuples k` if and only if
`∑ j : Fin k, (j.1 + 1) * i j = k`. -/
@[simp, grind =]
theorem mem_faaDiBrunoTuples_iff {k : ℕ} {i : Fin k → ℕ} :
    i ∈ faaDiBrunoTuples k ↔ ∑ j : Fin k, (j.1 + 1) * i j = k := by
  rw [faaDiBrunoTuples, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  rw [Finset.mem_range]
  have hle1 : i j ≤ (j.1 + 1) * i j := Nat.le_mul_of_pos_left (i j) (Nat.succ_pos j.1)
  have hle2 : (j.1 + 1) * i j ≤ ∑ r : Fin k, (r.1 + 1) * i r :=
    Finset.single_le_sum (f := fun r : Fin k ↦ (r.1 + 1) * i r)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Every tuple `i ∈ faaDiBrunoTuples k` has total part count `∑ j, i j ≤ k`. -/
theorem sum_le_of_mem_faaDiBrunoTuples {k : ℕ} {i : Fin k → ℕ} (hi : i ∈ faaDiBrunoTuples k) :
    ∑ j : Fin k, i j ≤ k := by
  rw [mem_faaDiBrunoTuples_iff] at hi
  calc
    ∑ j : Fin k, i j ≤ ∑ j : Fin k, (j.1 + 1) * i j :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_left (i j) (Nat.succ_pos j.1)
    _ = k := hi

/-- At order `0`, `faaDiBrunoTuples 0` consists solely of the empty tuple `0`. -/
@[simp]
theorem faaDiBrunoTuples_zero : faaDiBrunoTuples 0 = {0} := by
  ext i
  simp [Subsingleton.elim i 0]

/-- At order `1`, `faaDiBrunoTuples 1` consists solely of `![1]`. -/
theorem faaDiBrunoTuples_one : faaDiBrunoTuples 1 = {![1]} := by
  ext i
  rw [mem_faaDiBrunoTuples_iff, Finset.mem_singleton, Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, one_mul]
  constructor
  · intro h
    ext j
    fin_cases j
    simpa using h
  · rintro rfl
    rfl

/-- At order `2`, `faaDiBrunoTuples 2 = {![2, 0], ![0, 1]}`. -/
theorem faaDiBrunoTuples_two : faaDiBrunoTuples 2 = {![2, 0], ![0, 1]} := by
  ext i
  rw [mem_faaDiBrunoTuples_iff, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one]
  constructor
  · intro h
    have hcases : i 0 = 2 ∧ i 1 = 0 ∨ i 0 = 0 ∧ i 1 = 1 := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext j
      fin_cases j <;> simp [h0, h1]
    · right
      ext j
      fin_cases j <;> simp [h0, h1]
  · rintro (rfl | rfl) <;> simp

/-- At order `3`, `faaDiBrunoTuples 3 = {![3, 0, 0], ![1, 1, 0], ![0, 0, 1]}`. -/
theorem faaDiBrunoTuples_three : faaDiBrunoTuples 3 = {![3, 0, 0], ![1, 1, 0], ![0, 0, 1]} := by
  ext i
  rw [mem_faaDiBrunoTuples_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
    Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  constructor
  · intro h
    have hcases :
        i 0 = 3 ∧ i 1 = 0 ∧ i 2 = 0 ∨
          i 0 = 1 ∧ i 1 = 1 ∧ i 2 = 0 ∨
          i 0 = 0 ∧ i 1 = 0 ∧ i 2 = 1 := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · left
      ext j
      fin_cases j <;> simp [h0, h1, h2]
    · right
      left
      ext j
      fin_cases j <;> simp [h0, h1, h2]
    · right
      right
      ext j
      fin_cases j <;> simp [h0, h1, h2]
  · rintro (rfl | rfl | rfl) <;> simp

end FaaDiBrunoTuples

/-! ### Scalar and Vector Faà di Bruno Formulas -/

section FaaDiBrunoCalculus

private lemma prod_pow_mul_pow {𝕜 : Type*} [CommSemiring 𝕜] {k : ℕ}
    (c : Fin k → 𝕜) (h : 𝕜) (i : Fin k → ℕ) :
    (∏ j : Fin k, (c j * h ^ (j.1 + 1)) ^ i j) =
      (∏ j : Fin k, c j ^ i j) * h ^ (∑ j : Fin k, (j.1 + 1) * i j) := by
  simp_rw [mul_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Algebraic bridge equating the `OrderedFinpartition k` sum with the Bell-tuple sum over
`faaDiBrunoTuples k` for arbitrary jet sequences `a, b : ℕ → 𝕜` over any nontrivially normed field
of characteristic zero, proved by comparing both expressions with `iteratedDeriv k (Q ∘ P) 0` on
degree-`k` Taylor polynomials `P` and `Q`. -/
private lemma sum_orderedFinpartition_eq_sum_faaDiBrunoTuples
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (k : ℕ) (a b : ℕ → 𝕜) :
    (∑ c : OrderedFinpartition k,
        a c.length * ∏ r : Fin c.length, b (c.partSize r)) =
      ∑ i ∈ faaDiBrunoTuples k,
        ((k.factorial : 𝕜) / ∏ j : Fin k, ((i j).factorial : 𝕜)) *
          a (∑ j : Fin k, i j) *
          ∏ j : Fin k, (b (j.1 + 1) / ((j.1 + 1).factorial : 𝕜)) ^ i j := by
  let cCoef : Fin k → 𝕜 := fun j ↦ b (j.1 + 1) / ((j.1 + 1).factorial : 𝕜)
  let P : 𝕜 → 𝕜 := fun h ↦ ∑ j : Fin k, cCoef j * h ^ (j.1 + 1)
  let Q : 𝕜 → 𝕜 := fun y ↦ ∑ m ∈ Finset.range (k + 1), (a m / (m.factorial : 𝕜)) * y ^ m
  have hP0 : P 0 = 0 := by
    simp [P]
  have hP_cont : ContDiff 𝕜 (k : ℕ∞ω) P := by
    unfold P
    fun_prop
  have hQ_cont : ContDiff 𝕜 (k : ℕ∞ω) Q := by
    unfold Q
    fun_prop
  have hP_jet : ∀ r : ℕ, 0 < r → r ≤ k → iteratedDeriv r P 0 = b r := by
    intro r hr0 hrk
    unfold P
    rw [iteratedDeriv_fun_sum fun j _ ↦ by fun_prop]
    simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    let j₀ : Fin k := ⟨r - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hj₀ : j₀.1 + 1 = r := by simp [j₀]; omega
      simp only [hj₀, ↓reduceIte, cCoef]
      have hfac : (r.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      exact div_mul_cancel₀ (b r) hfac
    · intro j _ hjne
      have hne : r ≠ j.1 + 1 := by
        intro heq
        apply hjne
        ext
        simp [j₀]
        omega
      simp [hne]
    · simp
  have hQ_jet : ∀ m : ℕ, m ≤ k → iteratedDeriv m Q 0 = a m := by
    intro m hmk
    have hQ_smooth : ∀ d ∈ Finset.range (k + 1),
        ContDiffAt 𝕜 (m : ℕ∞ω) (fun y : 𝕜 ↦ (a d / (d.factorial : 𝕜)) * y ^ d) 0 :=
      fun _ _ ↦ by fun_prop
    unfold Q
    rw [iteratedDeriv_fun_sum hQ_smooth]
    simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single m]
    · simp only [↓reduceIte]
      have hfac : (m.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      exact div_mul_cancel₀ (a m) hfac
    · intro d _ hdm
      simp [hdm.symm]
    · intro hm_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk)) hm_not
  -- First compute `iteratedDeriv k (Q ∘ P) 0` via `OrderedFinpartition k`.
  have hlhs : iteratedDeriv k (Q ∘ P) 0 =
      ∑ c : OrderedFinpartition k, a c.length * ∏ r : Fin c.length, b (c.partSize r) := by
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition
      (hQ_cont.contDiffAt) (hP_cont.contDiffAt) le_rfl, hP0]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hQ_jet c.length c.length_le]
    congr 1
    exact Finset.prod_congr rfl fun r _ ↦ hP_jet (c.partSize r) (c.partSize_pos r) (c.partSize_le r)
  -- Next expand `(Q ∘ P) h` algebraically via the multinomial theorem and differentiate at `0`.
  have hQP_expand : (Q ∘ P) = fun h : 𝕜 ↦
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.piAntidiag Finset.univ m,
        ((a m / (m.factorial : 𝕜)) * (Nat.multinomial Finset.univ i : 𝕜) *
          ∏ j : Fin k, cCoef j ^ i j) * h ^ (∑ j : Fin k, (j.1 + 1) * i j) := by
    ext h
    simp only [Function.comp_apply, Q, P]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [prod_pow_mul_pow]
    ring
  have hrhs : iteratedDeriv k (Q ∘ P) 0 =
      ∑ i ∈ faaDiBrunoTuples k,
        ((k.factorial : 𝕜) / ∏ j : Fin k, ((i j).factorial : 𝕜)) *
          a (∑ j : Fin k, i j) * ∏ j : Fin k, cCoef j ^ i j := by
    rw [hQP_expand]
    rw [iteratedDeriv_fun_sum fun m _ ↦ by fun_prop]
    have hinner : ∀ m ∈ Finset.range (k + 1),
        iteratedDeriv k (fun h : 𝕜 ↦ ∑ i ∈ Finset.piAntidiag Finset.univ m,
          ((a m / (m.factorial : 𝕜)) * (Nat.multinomial Finset.univ i : 𝕜) *
            ∏ j : Fin k, cCoef j ^ i j) * h ^ (∑ j : Fin k, (j.1 + 1) * i j)) 0 =
        ∑ i ∈ (faaDiBrunoTuples k).filter (fun i ↦ ∑ j : Fin k, i j = m),
          ((k.factorial : 𝕜) / ∏ j : Fin k, ((i j).factorial : 𝕜)) *
            a (∑ j : Fin k, i j) * ∏ j : Fin k, cCoef j ^ i j := by
      intro m _
      rw [iteratedDeriv_fun_sum fun i _ ↦ by fun_prop]
      simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero,
        Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ i) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_piAntidiag] at hi
        rw [Finset.mem_filter, mem_faaDiBrunoTuples_iff]
        exact ⟨hi.2.symm, hi.1.1⟩
      · intro i hi
        rw [Finset.mem_filter, mem_faaDiBrunoTuples_iff] at hi
        refine ⟨i, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_piAntidiag]
        exact ⟨⟨hi.2, fun _ _ ↦ Finset.mem_univ _⟩, hi.1.symm⟩
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_piAntidiag] at hi
        obtain ⟨⟨him, _⟩, hik⟩ := hi
        rw [← hik]
        subst him
        have hmult : ((∏ j : Fin k, ((i j).factorial : 𝕜)) *
            (Nat.multinomial Finset.univ i : 𝕜)) = ((∑ j : Fin k, i j).factorial : 𝕜) := by
          have hnat := congrArg (Nat.cast (R := 𝕜)) (Nat.multinomial_spec Finset.univ i)
          simpa [Nat.cast_mul, Nat.cast_prod] using hnat
        have hprod_ne : (∏ j : Fin k, ((i j).factorial : 𝕜)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hmn_ne : (Nat.multinomial Finset.univ i : 𝕜) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ i).ne'
        rw [← hmult]
        field_simp [hprod_ne, hmn_ne]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ?_⟩
      exact ⟨∑ j : Fin k, i j, Nat.lt_succ_of_le (sum_le_of_mem_faaDiBrunoTuples hi), hi, rfl⟩
    · intro m₁ _ m₂ _ hne s hs₁ hs₂ x hx
      have h1 := (Finset.mem_filter.mp (hs₁ hx)).2
      have h2 := (Finset.mem_filter.mp (hs₂ hx)).2
      exact False.elim (hne (h1.symm.trans h2))
  exact hlhs.symm.trans hrhs

/-- **Scalar Faà di Bruno formula over `ℝ`**: for `C^k` functions `X : ℝ → ℝ` at `t` and
`F : ℝ → ℝ` at `X t`, the `k`-th derivative of `s ↦ F (X s)` at `t` expands over
`faaDiBrunoTuples k`. -/
theorem iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_real
    {k : ℕ} {F X : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ k F (X t)) (hX : ContDiffAt ℝ k X t) :
    iteratedDeriv k (fun s ↦ F (X s)) t =
      ∑ i ∈ faaDiBrunoTuples k,
        ((k.factorial : ℝ) / ∏ j : Fin k, ((i j).factorial : ℝ)) *
          iteratedDeriv (∑ j : Fin k, i j) F (X t) *
          ∏ j : Fin k, (iteratedDeriv (j.1 + 1) X t / ((j.1 + 1).factorial : ℝ)) ^ i j := by
  change iteratedDeriv k (F ∘ X) t = _
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hF hX le_rfl]
  exact sum_orderedFinpartition_eq_sum_faaDiBrunoTuples k
    (fun m ↦ iteratedDeriv m F (X t)) (fun r ↦ iteratedDeriv r X t)

/-- **Complex scalar Faà di Bruno formula along a real parameter**: for `X : ℝ → ℂ` of class `C^k`
at `t` and `F : ℂ → ℂ` complex `C^k` at `X t`, the `k`-th real derivative of `s ↦ F (X s)` at `t`
expands over `faaDiBrunoTuples k` in terms of the complex derivatives `iteratedDeriv m F (X t)` and
real parameter derivatives `iteratedDeriv j X t`. -/
theorem iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex
    {k : ℕ} {F : ℂ → ℂ} {X : ℝ → ℂ} {t : ℝ}
    (hF : ContDiffAt ℂ k F (X t)) (hX : ContDiffAt ℝ k X t) :
    iteratedDeriv k (fun s ↦ F (X s)) t =
      ∑ i ∈ faaDiBrunoTuples k,
        ((k.factorial : ℂ) / ∏ j : Fin k, ((i j).factorial : ℂ)) *
          iteratedDeriv (∑ j : Fin k, i j) F (X t) *
          ∏ j : Fin k, (iteratedDeriv (j.1 + 1) X t / ((j.1 + 1).factorial : ℂ)) ^ i j := by
  change iteratedDeriv k (F ∘ X) t = _
  rw [iteratedDeriv_vcomp_eq_sum_orderedFinpartition (hF.restrict_scalars ℝ) hX le_rfl]
  have hrestrict :
      (∑ c : OrderedFinpartition k,
          iteratedFDeriv ℝ c.length F (X t) fun j ↦ iteratedDeriv (c.partSize j) X t) =
        ∑ c : OrderedFinpartition k,
          iteratedDeriv c.length F (X t) *
            ∏ j : Fin c.length, iteratedDeriv (c.partSize j) X t := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hFc : ContDiffAt ℂ (c.length : ℕ∞ω) F (X t) :=
      hF.of_le (Nat.cast_le.mpr c.length_le)
    rw [← hFc.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    simp only [Function.comp_apply, ContinuousMultilinearMap.coe_restrictScalars,
      ← iteratedFDerivWithin_univ, ← iteratedDerivWithin_univ,
      iteratedFDerivWithin_apply_eq_iteratedDerivWithin_mul_prod, smul_eq_mul, mul_comm]
  rw [hrestrict]
  exact sum_orderedFinpartition_eq_sum_faaDiBrunoTuples k
    (fun m ↦ iteratedDeriv m F (X t)) (fun r ↦ iteratedDeriv r X t)

/-- **Vector composition Faà di Bruno formula**: for `X : ℝ → (Fin n → ℂ)` of class `C^k` at `t`
and `F : (Fin n → ℂ) → (Fin n → ℂ)` of class `C^k` over `ℝ` at `X t`, the `k`-th derivative of
`s ↦ F (X s)` at `t` equals the sum over `c : OrderedFinpartition k` of the `c.length`-th Fréchet
derivative of `F` at `X t` evaluated on `(iteratedDeriv (c.partSize j) X t)_j`. -/
theorem iteratedDeriv_comp_vec_eq_sum_orderedFinpartition
    {n k : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)} {X : ℝ → (Fin n → ℂ)} {t : ℝ}
    (hF : ContDiffAt ℝ k F (X t)) (hX : ContDiffAt ℝ k X t) :
    iteratedDeriv k (fun s ↦ F (X s)) t =
      ∑ c : OrderedFinpartition k,
        iteratedFDeriv ℝ c.length F (X t) fun j ↦ iteratedDeriv (c.partSize j) X t :=
  iteratedDeriv_vcomp_eq_sum_orderedFinpartition hF hX le_rfl

/-- First-order specialization (`k = 1`) of `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`,
recovering the complex-along-real chain rule `deriv (F ∘ X) t = deriv F (X t) * deriv X t`. -/
theorem iteratedDeriv_comp_one_complex {F : ℂ → ℂ} {X : ℝ → ℂ} {t : ℝ}
    (hF : ContDiffAt ℂ 1 F (X t)) (hX : ContDiffAt ℝ 1 X t) :
    iteratedDeriv 1 (fun s ↦ F (X s)) t = deriv F (X t) * deriv X t := by
  have hF' : ContDiffAt ℂ (1 : ℕ) F (X t) := hF
  have hX' : ContDiffAt ℝ (1 : ℕ) X t := hX
  rw [iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex hF' hX', faaDiBrunoTuples_one]
  simp

/-- Second-order specialization (`k = 2`) of `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`,
recovering `F''(X(t)) * X'(t) ^ 2 + F'(X(t)) * X''(t)`. -/
theorem iteratedDeriv_comp_two_complex {F : ℂ → ℂ} {X : ℝ → ℂ} {t : ℝ}
    (hF : ContDiffAt ℂ 2 F (X t)) (hX : ContDiffAt ℝ 2 X t) :
    iteratedDeriv 2 (fun s ↦ F (X s)) t =
      iteratedDeriv 2 F (X t) * deriv X t ^ 2 + deriv F (X t) * iteratedDeriv 2 X t := by
  have hF' : ContDiffAt ℂ (2 : ℕ) F (X t) := hF
  have hX' : ContDiffAt ℝ (2 : ℕ) X t := hX
  rw [iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex hF' hX', faaDiBrunoTuples_two]
  have hne : (![2, 0] : Fin 2 → ℕ) ≠ ![0, 1] := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  rw [Finset.sum_pair hne]
  simp only [Fin.sum_univ_two, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceAdd,
    Nat.factorial, Nat.cast_one, pow_zero, pow_one, mul_one, one_mul,
    iteratedDeriv_one]
  ring

/-- Third-order specialization (`k = 3`) of `iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex`,
recovering `F'''(X(t)) * X'(t) ^ 3 + 3 * F''(X(t)) * X'(t) * X''(t) + F'(X(t)) * X'''(t)`. -/
theorem iteratedDeriv_comp_three_complex {F : ℂ → ℂ} {X : ℝ → ℂ} {t : ℝ}
    (hF : ContDiffAt ℂ 3 F (X t)) (hX : ContDiffAt ℝ 3 X t) :
    iteratedDeriv 3 (fun s ↦ F (X s)) t =
      iteratedDeriv 3 F (X t) * deriv X t ^ 3 +
        3 * iteratedDeriv 2 F (X t) * deriv X t * iteratedDeriv 2 X t +
        deriv F (X t) * iteratedDeriv 3 X t := by
  have hF' : ContDiffAt ℂ (3 : ℕ) F (X t) := hF
  have hX' : ContDiffAt ℝ (3 : ℕ) X t := hX
  rw [iteratedDeriv_comp_eq_sum_faaDiBrunoTuples_complex hF' hX', faaDiBrunoTuples_three]
  have hne12 : (![3, 0, 0] : Fin 3 → ℕ) ≠ ![1, 1, 0] := by
    intro h; have := congrFun h 0; simp at this
  have hne13 : (![3, 0, 0] : Fin 3 → ℕ) ≠ ![0, 0, 1] := by
    intro h; have := congrFun h 0; simp at this
  have hne23 : (![1, 1, 0] : Fin 3 → ℕ) ≠ ![0, 0, 1] := by
    intro h; have := congrFun h 0; simp at this
  rw [Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
  simp only [Fin.sum_univ_three, Fin.prod_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.reduceAdd, Nat.factorial, Nat.cast_one, pow_zero,
    pow_one, mul_one, one_mul, iteratedDeriv_one]
  ring

end FaaDiBrunoCalculus

/-! ### Concrete Non-Degenerate Benchmark Witnesses -/

section Benchmarks

/-- Non-triangular `3 × 3` complex matrix benchmark verifying `newtonGirardMatrix` determinants,
exterior-power traces in degrees `0, 1, 2, 3, 4`, and the characteristic polynomial expansion
`X ^ 3 - 2 * X ^ 2 + X + 1`. -/
theorem newtonGirard_exteriorPower_fin_three_witness :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![-1, 0, 0]]
    (newtonGirardMatrix A 1).det = 2 ∧
      (newtonGirardMatrix A 2).det = 2 ∧
      (newtonGirardMatrix A 3).det = -6 ∧
      (newtonGirardMatrix A 4).det = 0 ∧
      LinearMap.trace ℂ (⋀[ℂ]^2 (Fin 3 → ℂ)) (_root_.exteriorPower.map 2 A.toLin') = 1 ∧
      LinearMap.trace ℂ (⋀[ℂ]^3 (Fin 3 → ℂ)) (_root_.exteriorPower.map 3 A.toLin') = -1 ∧
      LinearMap.trace ℂ (⋀[ℂ]^4 (Fin 3 → ℂ)) (_root_.exteriorPower.map 4 A.toLin') = 0 ∧
      A.charpoly = X ^ 3 - 2 * X ^ 2 + X + 1 := by
  intro A
  have htr1 : A.trace = 2 := by
    simp [Matrix.trace, Fin.sum_univ_three, A]
    norm_num
  have htr2 : (A ^ 2).trace = 2 := by
    simp [sq, Matrix.trace, Fin.sum_univ_three, A]
    norm_num
  have htr3 : (A ^ 3).trace = -1 := by
    simp [pow_three, Matrix.trace, Fin.sum_univ_three, A]
  have hd1 : (newtonGirardMatrix A 1).det = 2 := by rw [det_newtonGirardMatrix_one, htr1]
  have hd2 : (newtonGirardMatrix A 2).det = 2 := by
    rw [det_newtonGirardMatrix_two, htr1, htr2]
    norm_num
  have hd3 : (newtonGirardMatrix A 3).det = -6 := by
    rw [det_newtonGirardMatrix_three, htr1, htr2, htr3]
    norm_num
  have hd4 : (newtonGirardMatrix A 4).det = 0 := by
    rw [det_newtonGirardMatrix, Matrix.coeff_charpolyRev_eq_zero A (by simp), mul_zero]
  have he2 :
      LinearMap.trace ℂ (⋀[ℂ]^2 (Fin 3 → ℂ)) (_root_.exteriorPower.map 2 A.toLin') = 1 := by
    rw [exteriorPower_trace_eq_newtonGirardMatrix_det, hd2]
    norm_num
  have he3 :
      LinearMap.trace ℂ (⋀[ℂ]^3 (Fin 3 → ℂ)) (_root_.exteriorPower.map 3 A.toLin') = -1 := by
    rw [exteriorPower_trace_eq_newtonGirardMatrix_det, hd3]
    norm_num
  have he4 :
      LinearMap.trace ℂ (⋀[ℂ]^4 (Fin 3 → ℂ)) (_root_.exteriorPower.map 4 A.toLin') = 0 := by
    rw [exteriorPower_trace_eq_newtonGirardMatrix_det, hd4, mul_zero]
  have hcp : A.charpoly = X ^ 3 - 2 * X ^ 2 + X + 1 := by
    rw [charpoly_eq_sum_newtonGirardMatrix_det, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    rw [det_newtonGirardMatrix_zero, hd1, hd2, hd3]
    simp [Nat.factorial, map_ofNat]
    ring
  exact ⟨hd1, hd2, hd3, hd4, he2, he3, he4, hcp⟩

/-- Concrete third-order Bell-tuple Faà di Bruno benchmark for `F(z) = z ^ 3` composed with
`γ(t) = (t : ℂ) ^ 2 + I * t` at `t = 1`, where `(F ∘ γ)(t) = (t ^ 2 + I * t) ^ 3` has third
derivative `48 + 174 * I` at `t = 1`. -/
theorem faaDiBruno_cubic_complex_witness :
    let F : ℂ → ℂ := fun z ↦ z ^ 3
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ 2 + Complex.I * (t : ℂ)
    iteratedDeriv 3 (fun s ↦ F (γ s)) 1 = 48 + 174 * Complex.I := by
  intro F γ
  have hF : ContDiffAt ℂ 3 F (γ 1) := by dsimp [F]; fun_prop
  have hγ : ContDiffAt ℝ 3 γ 1 :=
    ((Complex.ofRealCLM.contDiff.pow 2).add
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contDiffAt
  rw [iteratedDeriv_comp_three_complex hF hγ]
  have hγ1 : γ 1 = 1 + Complex.I := by simp [γ]
  have hdF1 : deriv F (γ 1) = 3 * (1 + Complex.I) ^ 2 := by
    rw [← iteratedDeriv_one, hγ1]
    simp [F, Nat.descFactorial]
  have hdF2 : iteratedDeriv 2 F (γ 1) = 6 * (1 + Complex.I) := by
    rw [hγ1]
    simp [F, Nat.descFactorial]
  have hdF3 : iteratedDeriv 3 F (γ 1) = 6 := by
    simp [F, Nat.descFactorial]
  have hγ_jet : ∀ m : ℕ, iteratedDeriv m γ 1 =
      (iteratedDeriv m (· ^ 2) (1 : ℝ)) • (1 : ℂ) +
        (iteratedDeriv m (fun s : ℝ ↦ s) (1 : ℝ)) • Complex.I := fun m ↦ by
    have hγ_eq : γ = fun s : ℝ ↦ (s ^ 2) • (1 : ℂ) + s • Complex.I := by
      ext s
      simp [γ, Complex.real_smul, mul_comm]
    rw [hγ_eq, iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_smul_const (by fun_prop), iteratedDeriv_smul_const (by fun_prop)]
  have hdγ1 : deriv γ 1 = 2 + Complex.I := by
    rw [← iteratedDeriv_one, hγ_jet 1]
    simp [iteratedDeriv_fun_id, Nat.descFactorial, Complex.real_smul]
  have hdγ2 : iteratedDeriv 2 γ 1 = 2 := by
    rw [hγ_jet 2]
    simp [iteratedDeriv_fun_id, Nat.descFactorial, Complex.real_smul]
  have hdγ3 : iteratedDeriv 3 γ 1 = 0 := by
    rw [hγ_jet 3]
    simp [iteratedDeriv_fun_id, Nat.descFactorial]
  rw [hdF1, hdF2, hdF3, hdγ1, hdγ2, hdγ3]
  calc
    6 * (2 + Complex.I) ^ 3 + 3 * (6 * (1 + Complex.I)) * (2 + Complex.I) * 2 +
        3 * (1 + Complex.I) ^ 2 * 0
      = (48 + 174 * Complex.I) + (72 + 6 * Complex.I) * (Complex.I ^ 2 + 1) := by ring
    _ = 48 + 174 * Complex.I := by simp [Complex.I_sq]

end Benchmarks

end Papers.arxiv_2210_01976
