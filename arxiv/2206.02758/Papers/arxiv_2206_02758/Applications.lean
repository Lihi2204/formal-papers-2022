module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Teimoori Faal, "On
   Vertically-Recurrent Matrices and Their Algebraic Properties", arXiv:2206.02758,
   https://arxiv.org/abs/2206.02758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.List.Intervals
public import Papers.arxiv_2206_02758.VerticallyRecurrent

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# Admissible Matrices, Electrical Ladder Networks, and Modified Numerical Triangles

This module formalizes Sections 4 and 5 of Hossein Teimoori Faal, *On Vertically-Recurrent Matrices
and Their Algebraic Properties* (`arXiv:2206.02758`), covering Aigner's admissible infinite
lower-triangular matrices and their tridiagonal Stieltjes-type recurrence characterization, the
Motzkin and Catalan ballot examples, the exact constant-sequence criterion characterizing when an
admissible matrix is vertically recurrent, Kirchhoff current-balance equations for electrical ladder
networks, Trzaska's ladder transfer polynomials and modified numerical triangle `MNT`, the second
modified numerical triangle `MNT_2`, their exact binomial convolution identities, and repaired
closed-form and Toeplitz-block factorizations accompanied by concrete integer counterexamples where
source formulas contain typographical discrepancies.

## Main declarations

- **Admissible infinite matrices and Aigner's tridiagonal characterization**:
  `Papers.arxiv_2206_02758.IsAdmissibleMatrix`, `isAdmissibleMatrix_iff_sum_range`,
  `not_isAdmissibleMatrix_one`, `prop_4_2_row_zero_literal_counterexample`,
  `Papers.arxiv_2206_02758.admissibleEntry`, `Papers.arxiv_2206_02758.admissibleFromSeq`,
  `admissibleFromSeq_subdiag`, `isAdmissibleMatrix_admissibleFromSeq`,
  `exists_isAdmissibleMatrix`, `Papers.arxiv_2206_02758.admissibleSeq`,
  `eq_of_isAdmissibleMatrix_of_subdiag_eq`, `eq_admissibleFromSeq_of_isAdmissibleMatrix`,
  `isAdmissibleMatrix_recurrence`, `isAdmissibleMatrix_of_recurrence`.
- **Motzkin and Catalan ballot examples and vertical-recurrence criterion**:
  `admissibleFromSeq_const_one_leadPrincipal_four`,
  `admissibleFromSeq_one_two_leadPrincipal_four`,
  `section_4_second_example_not_vertRecurrent`,
  `admissibleFromSeq_leadPrincipal_eq_vertRecurrentMatrix_iff`,
  `admissibleFromSeq_const_one_leadPrincipal_eq_vertRecurrentMatrix`.
- **Electrical ladder networks and transfer polynomials**:
  `Papers.arxiv_2206_02758.IsLadderKCL`, `isLadderKCL_iff_recurrence`,
  `Papers.arxiv_2206_02758.ladderSignal`, `isLadderKCL_iff_eq_ladderSignal`,
  `Papers.arxiv_2206_02758.ladderTransferPoly`, `ladderSignal_eq_eval_mul`,
  `ladderSignal_div_eq_eval`, `ladderTransferPoly_zero`, `ladderTransferPoly_one`,
  `ladderTransferPoly_two`, `ladderTransferPoly_three`, `ladderTransferPoly_four`,
  `ladderTransferPoly_five`, `coeff_ladderTransferPoly`, `natDegree_ladderTransferPoly`.
- **Modified numerical triangles `MNT` and `MNT_2` and binomial identities**:
  `Papers.arxiv_2206_02758.modifiedNumericalTriangle`, `eq_5_2_literal_counterexample`,
  `modifiedNumericalTriangle_apply_choose`, `binomial_identity_5_3`,
  `modifiedNumericalTriangle_vert_recurrence`, `mnt_ne_vertRecurrentMatrix_succ`,
  `vertRecurrentEntry_succ_seq`, `vertRecurrentMatrix_succ_seq_apply`,
  `modifiedNumericalTriangle_succ_eq_mul_oneDirectSum`,
  `modifiedNumericalTriangle_eq_mul_toeplitzBlockMatrix`,
  `modifiedNumericalTriangle_three_factorization`, `modifiedNumericalTriangle_three_int`,
  `Papers.arxiv_2206_02758.modifiedNumericalTriangle2`, `combinatorial_identity_5_5`,
  `modifiedNumericalTriangle2_vert_recurrence`, `mnt2_ne_vertRecurrentMatrix`,
  `vertRecurrentEntry_choose_two`, `vertRecurrentMatrix_choose_two_apply`,
  `applications_intended_domain_witness_int`.

## Source correspondence

Sections 4 and 5 of `VertRecuMatricesJune2022.tex`
(`arXiv:2206.02758v1`):
- Definition 4.1 (lines 557–573): `IsAdmissibleMatrix`, `isAdmissibleMatrix_iff_sum_range`.
- Proposition 4.2 and Equation `\label{keyadmis1}` (lines 583–596):
  `prop_4_2_row_zero_literal_counterexample`, `admissibleEntry`, `admissibleFromSeq`,
  `isAdmissibleMatrix_admissibleFromSeq`, `admissibleSeq`,
  `eq_admissibleFromSeq_of_isAdmissibleMatrix`, `isAdmissibleMatrix_recurrence`,
  `isAdmissibleMatrix_of_recurrence`.
- Section 4 examples and vertical-recurrence discussion (lines 601–623):
  `admissibleFromSeq_const_one_leadPrincipal_four`,
  `admissibleFromSeq_one_two_leadPrincipal_four`,
  `section_4_second_example_not_vertRecurrent`,
  `admissibleFromSeq_leadPrincipal_eq_vertRecurrentMatrix_iff`,
  `admissibleFromSeq_const_one_leadPrincipal_eq_vertRecurrentMatrix`.
- Section 5 ladder network recurrence, Figure 3, and transfer polynomials (lines 627–720):
  `IsLadderKCL`, `isLadderKCL_iff_recurrence`, `ladderSignal`, `isLadderKCL_iff_eq_ladderSignal`,
  `ladderTransferPoly`, `ladderSignal_eq_eval_mul`, `ladderSignal_div_eq_eval`,
  `ladderTransferPoly_zero` through `ladderTransferPoly_five`, `natDegree_ladderTransferPoly`.
- Modified numerical triangle `MNT`, Equations (5.2)–(5.3), and example factorization
  (lines 721–770): `modifiedNumericalTriangle`, `eq_5_2_literal_counterexample`,
  `coeff_ladderTransferPoly`, `modifiedNumericalTriangle_apply_choose`, `binomial_identity_5_3`,
  `modifiedNumericalTriangle_vert_recurrence`, `mnt_ne_vertRecurrentMatrix_succ`,
  `vertRecurrentEntry_succ_seq`, `modifiedNumericalTriangle_eq_mul_toeplitzBlockMatrix`,
  `modifiedNumericalTriangle_three_factorization`, `modifiedNumericalTriangle_three_int`.
- Second modified numerical triangle `MNT_2` and Equations (5.4)–(5.5) (lines 772–801):
  `modifiedNumericalTriangle2`, `combinatorial_identity_5_5`,
  `modifiedNumericalTriangle2_vert_recurrence`, `mnt2_ne_vertRecurrentMatrix`,
  `vertRecurrentEntry_choose_two`, `vertRecurrentMatrix_choose_two_apply`,
  `applications_intended_domain_witness_int`.

## Formalization Notes

1. In Proposition 4.2 (Equation `\label{keyadmis1}`, line 589), the row-`0` boundary condition is
   printed as `a_{0,k} = 1` for `k > 0`, whereas Definition 4.1(1) requires `a_{n,k} = 0` whenever
   `n < k` (and the `5 × 5` matrices on lines 605–618 have row `0` equal to `[1, 0, 0, 0, 0]`). We
   record this in `prop_4_2_row_zero_literal_counterexample` and prove the repaired characterization
   with `a_{0,k} = 0` for `k > 0` in `isAdmissibleMatrix_admissibleFromSeq` and
   `eq_admissibleFromSeq_of_isAdmissibleMatrix`.
2. On lines 620–623, the second admissible matrix (`s = {1, 2, 2, ...}`) is stated to be vertically
   recurrent with associated sequence `Λ = {1, 1, 2, 5, 14, ...}`. In fact entry `(2, 1)` of that
   matrix is `3` whereas any vertically-recurrent matrix matching `(0, 0)` and `(1, 0)` has entry
   `(2, 1)` equal to `2` (`section_4_second_example_not_vertRecurrent`). Over any commutative ring,
   `admissibleFromSeq s` has vertically-recurrent leading principal submatrices associated with its
   first column if and only if `s` is constant
   (`admissibleFromSeq_leadPrincipal_eq_vertRecurrentMatrix_iff`).
3. In Equation (5.2) (line 735), the coefficient formula for `T_n(x)` is printed as
   `p_{n,k} = (n + k).choose (2k + 1)`, which evaluates to `0` along the main diagonal `n = k`
   whereas `T_n` is monic of degree `n` (`eq_5_2_literal_counterexample`). The exact coefficient
   formula is `p_{n,k} = (n + k).choose (2k)` (`coeff_ladderTransferPoly`,
   `modifiedNumericalTriangle_apply_choose`).
4. On lines 739–770, `MNT` satisfies the vertical recurrence with `Λ_m = m + 1` in all columns
   `k ≥ 1` (`modifiedNumericalTriangle_vert_recurrence`), while column `0` of `MNT` is `1` rather
   than `m + 1` and the `4 × 4` product displayed on lines 757–769 evaluates to entry `2` rather
   than `3` at `(2, 1)` (`mnt_ne_vertRecurrentMatrix_succ`). We prove the exact closed form of
   `vertRecurrentMatrix N (fun m ↦ m + 1)` (`vertRecurrentEntry_succ_seq`) and the sharp
   Toeplitz-block factorization of `MNT` (`modifiedNumericalTriangle_eq_mul_toeplitzBlockMatrix`,
   `modifiedNumericalTriangle_three_factorization`).
5. On lines 785–801, Equation (5.5) (`combinatorial_identity_5_5`) establishes the vertical
   recurrence of `MNT_2` with `Λ_m = (m + 2).choose 2` in columns `k ≥ 1`
   (`modifiedNumericalTriangle2_vert_recurrence`), while column `0` of `MNT_2` is `i` rather than
   `(i + 2).choose 2` (`mnt2_ne_vertRecurrentMatrix`, `vertRecurrentMatrix_choose_two_apply`).
-/

public section

namespace Papers.arxiv_2206_02758

/-! ### 1. Admissible Infinite Matrices and Aigner's Tridiagonal Characterization -/

section AdmissibleDef

/-- An `ℕ × ℕ` matrix `A` over a commutative semiring `R` is *admissible* in the sense of Aigner if
it is unit lower triangular (`A n k = 0` for `n < k` and `A n n = 1` for all `n`) and the inner
product `∑ᶠ k, A m k * A n k` of rows `m` and `n` equals `A (m + n) 0` for all `m, n : ℕ`. -/
def IsAdmissibleMatrix {R : Type*} [CommSemiring R] (A : Matrix ℕ ℕ R) : Prop :=
  (∀ n k, n < k → A n k = 0) ∧ (∀ n, A n n = 1) ∧
    ∀ m n, (∑ᶠ k : ℕ, A m k * A n k) = A (m + n) 0

/-- Unfolding formula for `IsAdmissibleMatrix`. -/
theorem isAdmissibleMatrix_def {R : Type*} [CommSemiring R] (A : Matrix ℕ ℕ R) :
    IsAdmissibleMatrix A ↔
      (∀ n k, n < k → A n k = 0) ∧ (∀ n, A n n = 1) ∧
        ∀ m n, (∑ᶠ k : ℕ, A m k * A n k) = A (m + n) 0 := by rfl

/-- Entries strictly above the main diagonal of an admissible matrix vanish. -/
theorem IsAdmissibleMatrix.eq_zero_of_lt {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) {n k : ℕ} (hnk : n < k) : A n k = 0 := hA.1 n k hnk

/-- Every admissible matrix is lower triangular. -/
theorem IsAdmissibleMatrix.isLowerTriangular {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) : A.IsLowerTriangular :=
  fun n k hnk ↦ hA.1 n k (OrderDual.toDual_lt_toDual.mp hnk)

/-- Every main-diagonal entry of an admissible matrix equals `1`. -/
theorem IsAdmissibleMatrix.diag {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) (n : ℕ) : A n n = 1 := hA.2.1 n

/-- Row inner-product identity for an admissible matrix expressed via `finsum`. -/
theorem IsAdmissibleMatrix.finsum_mul {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) (m n : ℕ) : (∑ᶠ k : ℕ, A m k * A n k) = A (m + n) 0 :=
  hA.2.2 m n

private lemma finsum_mul_eq_sum_range_of_upper_zero {R : Type*} [CommSemiring R]
    {A : Matrix ℕ ℕ R} (hzero : ∀ n k, n < k → A n k = 0) (m n : ℕ) :
    (∑ᶠ k : ℕ, A m k * A n k) = ∑ k ∈ Finset.range (m + 1), A m k * A n k := by
  refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
  simp only [Function.mem_support, ne_eq] at hk
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  exact hk (by rw [hzero m k (by omega), zero_mul])

/-- Finite-sum characterization of `IsAdmissibleMatrix`: because `A m k = 0` for `m < k`, the row
inner product `∑ᶠ k, A m k * A n k` reduces to `∑ k ∈ Finset.range (m + 1), A m k * A n k`. -/
theorem isAdmissibleMatrix_iff_sum_range {R : Type*} [CommSemiring R] (A : Matrix ℕ ℕ R) :
    IsAdmissibleMatrix A ↔
      (∀ n k, n < k → A n k = 0) ∧ (∀ n, A n n = 1) ∧
        ∀ m n, ∑ k ∈ Finset.range (m + 1), A m k * A n k = A (m + n) 0 := by
  rw [isAdmissibleMatrix_def]
  refine and_congr_right fun hzero ↦ and_congr_right fun _ ↦ forall_congr' fun m ↦
    forall_congr' fun n ↦ ?_
  rw [finsum_mul_eq_sum_range_of_upper_zero hzero]

/-- Finite-range inner-product identity for an admissible matrix:
`∑ k ∈ Finset.range (m + 1), A m k * A n k = A (m + n) 0`. -/
theorem IsAdmissibleMatrix.sum_range_mul {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) (m n : ℕ) :
    ∑ k ∈ Finset.range (m + 1), A m k * A n k = A (m + n) 0 :=
  ((isAdmissibleMatrix_iff_sum_range A).mp hA).2.2 m n

/-- Over any nontrivial commutative semiring, the `ℕ × ℕ` identity matrix is not admissible because
the inner product of row `1` with itself is `1` while entry `(2, 0)` is `0`. -/
theorem not_isAdmissibleMatrix_one {R : Type*} [CommSemiring R] [Nontrivial R] :
    ¬ IsAdmissibleMatrix (1 : Matrix ℕ ℕ R) := by
  intro h1; have h := h1.sum_range_mul 1 1; simp [Finset.sum_range_succ] at h

/-- For every admissible matrix `A : Matrix ℕ ℕ ℤ`, entry `A 0 1` vanishes rather than equaling `1`,
refuting the printed row-`0` boundary condition `a_{0,k} = 1` for `k > 0`. -/
theorem prop_4_2_row_zero_literal_counterexample {A : Matrix ℕ ℕ ℤ} (hA : IsAdmissibleMatrix A) :
    A 0 1 = 0 ∧ (0 : ℤ) ≠ 1 :=
  ⟨hA.eq_zero_of_lt Nat.zero_lt_one, by decide⟩

end AdmissibleDef

section AdmissibleConstruction

/-- Tridiagonal recursive entries associated with a diagonal-multiplier sequence `s : ℕ → R`:
row `0` is `(1, 0, 0, ...)`, column `0` evolves via `s 0 * a_{n,0} + a_{n,1}`, and positive columns
evolve via `a_{n,k} + s (k + 1) * a_{n,k+1} + a_{n,k+2}`. -/
def admissibleEntry {R : Type*} [Semiring R] (s : ℕ → R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => s 0 * admissibleEntry s n 0 + admissibleEntry s n 1
  | n + 1, k + 1 =>
      admissibleEntry s n k + s (k + 1) * admissibleEntry s n (k + 1) +
        admissibleEntry s n (k + 2)

/-- Unfolding formula for `admissibleEntry`. -/
theorem admissibleEntry_def {R : Type*} [Semiring R] (s : ℕ → R) (n k : ℕ) :
    admissibleEntry s n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => s 0 * admissibleEntry s n 0 + admissibleEntry s n 1
      | n + 1, k + 1 =>
          admissibleEntry s n k + s (k + 1) * admissibleEntry s n (k + 1) +
            admissibleEntry s n (k + 2) := by
  cases n <;> cases k <;> rfl

@[simp, grind =]
theorem admissibleEntry_zero_zero {R : Type*} [Semiring R] (s : ℕ → R) :
    admissibleEntry s 0 0 = 1 := by rfl

@[simp, grind =]
theorem admissibleEntry_zero_succ {R : Type*} [Semiring R] (s : ℕ → R) (k : ℕ) :
    admissibleEntry s 0 (k + 1) = 0 := by rfl

@[simp, grind =]
theorem admissibleEntry_succ_zero {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    admissibleEntry s (n + 1) 0 = s 0 * admissibleEntry s n 0 + admissibleEntry s n 1 := by rfl

@[simp, grind =]
theorem admissibleEntry_succ_succ {R : Type*} [Semiring R] (s : ℕ → R) (n k : ℕ) :
    admissibleEntry s (n + 1) (k + 1) =
      admissibleEntry s n k + s (k + 1) * admissibleEntry s n (k + 1) +
        admissibleEntry s n (k + 2) := by rfl

/-- Infinite matrix `admissibleFromSeq s` generated from a sequence `s : ℕ → R` by Aigner's
tridiagonal recurrence. -/
def admissibleFromSeq {R : Type*} [Semiring R] (s : ℕ → R) : Matrix ℕ ℕ R :=
  Matrix.of (admissibleEntry s)

/-- Unfolding formula for `admissibleFromSeq`. -/
theorem admissibleFromSeq_def {R : Type*} [Semiring R] (s : ℕ → R) :
    admissibleFromSeq s = Matrix.of (admissibleEntry s) := by rfl

@[simp, grind =]
theorem admissibleFromSeq_apply {R : Type*} [Semiring R] (s : ℕ → R) (n k : ℕ) :
    admissibleFromSeq s n k = admissibleEntry s n k := by rfl

/-- Entries of `admissibleEntry s` strictly above the main diagonal vanish. -/
theorem admissibleEntry_eq_zero_of_lt {R : Type*} [Semiring R] (s : ℕ → R) {n k : ℕ}
    (hnk : n < k) : admissibleEntry s n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); rfl
  | succ n ih =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [admissibleEntry_succ_succ, ih (by omega), ih (by omega), ih (by omega)]; simp

/-- Entries of `admissibleFromSeq s` strictly above the main diagonal vanish. -/
theorem admissibleFromSeq_eq_zero_of_lt {R : Type*} [Semiring R] (s : ℕ → R) {n k : ℕ}
    (hnk : n < k) : admissibleFromSeq s n k = 0 := admissibleEntry_eq_zero_of_lt s hnk

/-- Main-diagonal entries of `admissibleEntry s` equal `1`. -/
theorem admissibleEntry_diag {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    admissibleEntry s n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [admissibleEntry_succ_succ, ih, admissibleEntry_eq_zero_of_lt s (by omega),
      admissibleEntry_eq_zero_of_lt s (by omega)]; simp

/-- Main-diagonal entries of `admissibleFromSeq s` equal `1`. -/
theorem admissibleFromSeq_diag {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    admissibleFromSeq s n n = 1 := admissibleEntry_diag s n

/-- First-subdiagonal identity for `admissibleEntry s`:
`admissibleEntry s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i`. -/
theorem admissibleEntry_subdiag {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    admissibleEntry s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [admissibleEntry_succ_succ, ih, admissibleEntry_diag,
      admissibleEntry_eq_zero_of_lt s (by omega), mul_one, add_zero, ← Finset.sum_range_succ]

/-- First-subdiagonal identity for `admissibleFromSeq s`:
`admissibleFromSeq s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i`. -/
theorem admissibleFromSeq_subdiag {R : Type*} [Semiring R] (s : ℕ → R) (n : ℕ) :
    admissibleFromSeq s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i := admissibleEntry_subdiag s n

private lemma sum_range_admissibleEntry_eq_of_le {R : Type*} [Semiring R] (s : ℕ → R)
    {m N : ℕ} (hmN : m ≤ N) (n : ℕ) :
    ∑ k ∈ Finset.range (N + 1), admissibleEntry s m k * admissibleEntry s n k =
      ∑ k ∈ Finset.range (m + 1), admissibleEntry s m k * admissibleEntry s n k := by
  symm
  refine Finset.sum_subset (fun k hk ↦ ?_) fun k _ hk2 ↦ ?_
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmN))
  · simp only [Finset.mem_range, not_lt] at hk2
    rw [admissibleEntry_eq_zero_of_lt s (by omega : m < k), zero_mul]

private lemma sum_range_admissibleEntry_succ {R : Type*} [CommSemiring R] (s : ℕ → R)
    {m N : ℕ} (hmN : m + 1 ≤ N) (n : ℕ) :
    ∑ k ∈ Finset.range (N + 1), admissibleEntry s (m + 1) k * admissibleEntry s n k =
      (∑ j ∈ Finset.range (N + 1), admissibleEntry s m j * admissibleEntry s n (j + 1)) +
        (∑ k ∈ Finset.range (N + 1), s k * admissibleEntry s m k * admissibleEntry s n k) +
        (∑ k ∈ Finset.range (N + 1), admissibleEntry s m (k + 1) * admissibleEntry s n k) := by
  rw [Finset.sum_range_succ']
  simp only [admissibleEntry_succ_succ, admissibleEntry_succ_zero, add_mul,
    Finset.sum_add_distrib, mul_assoc]
  have hA :
      ∑ j ∈ Finset.range (N + 1), admissibleEntry s m j * admissibleEntry s n (j + 1) =
        ∑ j ∈ Finset.range N, admissibleEntry s m j * admissibleEntry s n (j + 1) := by
    rw [Finset.sum_range_succ, admissibleEntry_eq_zero_of_lt s (by omega : m < N), zero_mul,
      add_zero]
  have hB :=
    Finset.sum_range_succ' (fun k ↦ s k * (admissibleEntry s m k * admissibleEntry s n k)) N
  have hC :
      ∑ k ∈ Finset.range (N + 1), admissibleEntry s m (k + 1) * admissibleEntry s n k =
        (∑ j ∈ Finset.range N, admissibleEntry s m (j + 2) * admissibleEntry s n (j + 1)) +
          admissibleEntry s m 1 * admissibleEntry s n 0 :=
    Finset.sum_range_succ' (fun k ↦ admissibleEntry s m (k + 1) * admissibleEntry s n k) N
  rw [hA, hB, hC]; ring

private lemma sum_range_admissibleEntry_shift {R : Type*} [CommSemiring R] (s : ℕ → R)
    (m n : ℕ) :
    ∑ k ∈ Finset.range (m + 2), admissibleEntry s (m + 1) k * admissibleEntry s n k =
      ∑ k ∈ Finset.range (m + 1), admissibleEntry s m k * admissibleEntry s (n + 1) k := by
  let N := m + n + 2
  rw [← sum_range_admissibleEntry_eq_of_le s (by omega : m + 1 ≤ N) n,
    ← sum_range_admissibleEntry_eq_of_le s (by omega : m ≤ N) (n + 1)]
  have hcomm :
      ∑ k ∈ Finset.range (N + 1), admissibleEntry s m k * admissibleEntry s (n + 1) k =
        ∑ k ∈ Finset.range (N + 1), admissibleEntry s (n + 1) k * admissibleEntry s m k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hcomm, sum_range_admissibleEntry_succ s (by omega : m + 1 ≤ N) n,
    sum_range_admissibleEntry_succ s (by omega : n + 1 ≤ N) m]
  have h1 :
      ∑ j ∈ Finset.range (N + 1), admissibleEntry s m j * admissibleEntry s n (j + 1) =
        ∑ k ∈ Finset.range (N + 1), admissibleEntry s n (k + 1) * admissibleEntry s m k :=
    Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have h2 :
      ∑ k ∈ Finset.range (N + 1), s k * admissibleEntry s m k * admissibleEntry s n k =
        ∑ k ∈ Finset.range (N + 1), s k * admissibleEntry s n k * admissibleEntry s m k :=
    Finset.sum_congr rfl fun k _ ↦ by ac_rfl
  have h3 :
      ∑ k ∈ Finset.range (N + 1), admissibleEntry s m (k + 1) * admissibleEntry s n k =
        ∑ j ∈ Finset.range (N + 1), admissibleEntry s n j * admissibleEntry s m (j + 1) :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [h1, h2, h3]; ac_rfl

/-- Converse half of Aigner's characterization: for every sequence `s : ℕ → R` over a commutative
semiring, `admissibleFromSeq s` is an admissible matrix whose first subdiagonal satisfies
`admissibleFromSeq s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i`. -/
theorem isAdmissibleMatrix_admissibleFromSeq {R : Type*} [CommSemiring R] (s : ℕ → R) :
    IsAdmissibleMatrix (admissibleFromSeq s) ∧
      ∀ n, admissibleFromSeq s (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i := by
  refine ⟨(isAdmissibleMatrix_iff_sum_range _).mpr ⟨fun n k ↦ admissibleEntry_eq_zero_of_lt s,
    admissibleEntry_diag s, fun m n ↦ ?_⟩, admissibleFromSeq_subdiag s⟩
  simp only [admissibleFromSeq_apply]
  induction n generalizing m with
  | zero => rw [Finset.sum_range_succ']; simp
  | succ n ih =>
    rw [← sum_range_admissibleEntry_shift s m n, ih (m + 1), show m + 1 + n = m + (n + 1) by omega]

/-- Canonical non-vacuity witness: over every commutative semiring `R`, `IsAdmissibleMatrix` is
inhabited (for instance by `admissibleFromSeq (fun _ ↦ 0)`, the aerated Catalan matrix). -/
theorem exists_isAdmissibleMatrix (R : Type*) [CommSemiring R] :
    ∃ A : Matrix ℕ ℕ R, IsAdmissibleMatrix A :=
  ⟨admissibleFromSeq (fun _ ↦ 0), (isAdmissibleMatrix_admissibleFromSeq (fun _ ↦ 0)).1⟩

end AdmissibleConstruction

section AdmissibleUniquenessAndForward

/-- Subdiagonal-difference sequence `admissibleSeq A` associated with an `ℕ × ℕ` matrix `A`:
`s 0 = A 1 0` and `s (n + 1) = A (n + 2) (n + 1) - A (n + 1) n`. -/
def admissibleSeq {R : Type*} [Sub R] (A : Matrix ℕ ℕ R) : ℕ → R
  | 0 => A 1 0
  | n + 1 => A (n + 2) (n + 1) - A (n + 1) n

/-- Unfolding formula for `admissibleSeq`. -/
theorem admissibleSeq_def {R : Type*} [Sub R] (A : Matrix ℕ ℕ R) (n : ℕ) :
    admissibleSeq A n =
      match n with
      | 0 => A 1 0
      | n + 1 => A (n + 2) (n + 1) - A (n + 1) n := by cases n <;> rfl

@[simp, grind =]
theorem admissibleSeq_zero {R : Type*} [Sub R] (A : Matrix ℕ ℕ R) :
    admissibleSeq A 0 = A 1 0 := by rfl

@[simp, grind =]
theorem admissibleSeq_succ {R : Type*} [Sub R] (A : Matrix ℕ ℕ R) (n : ℕ) :
    admissibleSeq A (n + 1) = A (n + 2) (n + 1) - A (n + 1) n := by rfl

/-- Telescoping sum of `admissibleSeq A` recovers the first subdiagonal of `A`:
`∑ i ∈ Finset.range (n + 1), admissibleSeq A i = A (n + 1) n`. -/
theorem sum_range_admissibleSeq {R : Type*} [AddCommGroup R] (A : Matrix ℕ ℕ R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), admissibleSeq A i = A (n + 1) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, admissibleSeq_succ, add_sub_cancel]

/-- Two admissible matrices over a commutative ring are equal as soon as their first subdiagonals
`n ↦ A (n + 1) n` coincide. -/
theorem eq_of_isAdmissibleMatrix_of_subdiag_eq {R : Type*} [CommRing R] {A B : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) (hB : IsAdmissibleMatrix B)
    (hsub : ∀ n, A (n + 1) n = B (n + 1) n) : A = B := by
  suffices hrow : ∀ n k, A n k = B n k by ext n k; exact hrow n k
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [hA.diag 0, hB.diag 0]
      · rw [hA.eq_zero_of_lt (by omega), hB.eq_zero_of_lt (by omega)]
    rcases eq_or_ne n 1 with rfl | hn1
    · intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hsub 0
      rcases eq_or_ne k 1 with rfl | hk1
      · rw [hA.diag 1, hB.diag 1]
      · rw [hA.eq_zero_of_lt (by omega), hB.eq_zero_of_lt (by omega)]
    have hcol0 : ∀ M, M ≤ 2 * n - 2 → A M 0 = B M 0 := fun M hM ↦ by
      let q := M / 2
      let r := M - q
      rw [show M = q + r by omega, ← hA.sum_range_mul q r, ← hB.sum_range_mul q r]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [ih q (by omega) j, ih r (by omega) j]
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      by_cases hnk : n < k
      · rw [hA.eq_zero_of_lt hnk, hB.eq_zero_of_lt hnk]
      by_cases hkn_eq : k = n
      · subst hkn_eq; rw [hA.diag k, hB.diag k]
      by_cases hkn1 : k + 1 = n
      · subst hkn1; exact hsub k
      have hkn : k < n := by omega
      have hsumA := hA.sum_range_mul k n
      have hsumB := hB.sum_range_mul k n
      rw [Finset.sum_range_succ, hA.diag k, one_mul] at hsumA
      rw [Finset.sum_range_succ, hB.diag k, one_mul] at hsumB
      have hcol : A (k + n) 0 = B (k + n) 0 := hcol0 (k + n) (by omega)
      have hprev :
          ∑ j ∈ Finset.range k, A k j * A n j = ∑ j ∈ Finset.range k, B k j * B n j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [ih k hkn j, ihk j (Finset.mem_range.mp hj)]
      rw [← hsumA, ← hsumB, hprev] at hcol
      exact add_left_cancel hcol

/-- Forward half of Aigner's characterization: every admissible matrix `A` over a commutative ring
equals `admissibleFromSeq (admissibleSeq A)`. -/
theorem eq_admissibleFromSeq_of_isAdmissibleMatrix {R : Type*} [CommRing R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) : A = admissibleFromSeq (admissibleSeq A) := by
  have hB := isAdmissibleMatrix_admissibleFromSeq (admissibleSeq A)
  refine eq_of_isAdmissibleMatrix_of_subdiag_eq hA hB.1 fun n ↦ ?_
  rw [hB.2 n, sum_range_admissibleSeq]

/-- Repaired recurrence theorem for admissible matrices: every admissible matrix `A` over a
commutative ring satisfies `A 0 0 = 1`, `A 0 k = 0` for `0 < k`,
`A (n + 1) 0 = s 0 * A n 0 + A n 1`, and
`A (n + 1) (k + 1) = A n k + s (k + 1) * A n (k + 1) + A n (k + 2)` with `s = admissibleSeq A`. -/
theorem isAdmissibleMatrix_recurrence {R : Type*} [CommRing R] {A : Matrix ℕ ℕ R}
    (hA : IsAdmissibleMatrix A) :
    A 0 0 = 1 ∧ (∀ k, 0 < k → A 0 k = 0) ∧
      (∀ n, A (n + 1) 0 = admissibleSeq A 0 * A n 0 + A n 1) ∧
      ∀ n k,
        A (n + 1) (k + 1) =
          A n k + admissibleSeq A (k + 1) * A n (k + 1) + A n (k + 2) := by
  refine ⟨hA.diag 0, fun k hk ↦ hA.eq_zero_of_lt hk, fun n ↦ ?_, fun n k ↦ ?_⟩
  · conv_lhs => rw [eq_admissibleFromSeq_of_isAdmissibleMatrix hA]
    rw [admissibleFromSeq_apply, admissibleEntry_succ_zero, ← admissibleFromSeq_apply,
      ← admissibleFromSeq_apply, ← eq_admissibleFromSeq_of_isAdmissibleMatrix hA]
  · conv_lhs => rw [eq_admissibleFromSeq_of_isAdmissibleMatrix hA]
    rw [admissibleFromSeq_apply, admissibleEntry_succ_succ, ← admissibleFromSeq_apply,
      ← admissibleFromSeq_apply, ← admissibleFromSeq_apply,
      ← eq_admissibleFromSeq_of_isAdmissibleMatrix hA]

/-- Converse recurrence theorem for admissible matrices: any `ℕ × ℕ` matrix `A` over a commutative
semiring satisfying `A 0 0 = 1`, `A 0 k = 0` for `0 < k`, `A (n + 1) 0 = s 0 * A n 0 + A n 1`, and
`A (n + 1) (k + 1) = A n k + s (k + 1) * A n (k + 1) + A n (k + 2)` equals `admissibleFromSeq s`,
is admissible, and has first subdiagonal `A (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i`. -/
theorem isAdmissibleMatrix_of_recurrence {R : Type*} [CommSemiring R] {A : Matrix ℕ ℕ R}
    {s : ℕ → R} (h00 : A 0 0 = 1) (h0k : ∀ k, 0 < k → A 0 k = 0)
    (hcol0 : ∀ n, A (n + 1) 0 = s 0 * A n 0 + A n 1)
    (hstep : ∀ n k, A (n + 1) (k + 1) = A n k + s (k + 1) * A n (k + 1) + A n (k + 2)) :
    A = admissibleFromSeq s ∧ IsAdmissibleMatrix A ∧
      ∀ n, A (n + 1) n = ∑ i ∈ Finset.range (n + 1), s i := by
  have hEq : A = admissibleFromSeq s := by
    ext n k
    induction n generalizing k with
    | zero =>
      cases k with
      | zero => exact h00
      | succ k => exact h0k (k + 1) (Nat.succ_pos k)
    | succ n ih =>
      cases k with
      | zero => rw [hcol0, ih 0, ih 1]; rfl
      | succ k => rw [hstep, ih k, ih (k + 1), ih (k + 2)]; rfl
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact isAdmissibleMatrix_admissibleFromSeq s

end AdmissibleUniquenessAndForward

/-! ### 2. Motzkin and Catalan Ballot Examples and Vertical-Recurrence Characterization -/

section AdmissibleExamplesAndVertRecurrence

/-- Concrete `5 × 5` leading principal submatrix of the Motzkin admissible matrix generated by the
constant sequence `s = fun _ ↦ (1 : ℤ)`. -/
theorem admissibleFromSeq_const_one_leadPrincipal_four :
    (admissibleFromSeq (fun _ ↦ (1 : ℤ))).leadPrincipal 4 =
      Matrix.of ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![2, 2, 1, 0, 0], ![4, 5, 3, 1, 0],
        ![9, 12, 9, 4, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Concrete `5 × 5` leading principal submatrix of the Catalan ballot admissible matrix generated
by `s 0 = 1` and `s k = 2` for `k ≥ 1` over `ℤ`. -/
theorem admissibleFromSeq_one_two_leadPrincipal_four :
    (admissibleFromSeq (fun k ↦ if k = 0 then (1 : ℤ) else 2)).leadPrincipal 4 =
      Matrix.of ![![1, 0, 0, 0, 0], ![1, 1, 0, 0, 0], ![2, 3, 1, 0, 0], ![5, 9, 5, 1, 0],
        ![14, 28, 20, 7, 1]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Counterexample refuting the claim that the admissible matrix for `s = {1, 2, 2, ...}` is
vertically recurrent: for every `n ≥ 2` and every `Λ : ℕ → ℤ`, its `(n + 1) × (n + 1)` leading
principal submatrix differs from `vertRecurrentMatrix n Λ` because entries `(0, 0)` and `(1, 0)`
force `Λ 0 = 1` and `Λ 1 = 1`, which gives `2` rather than `3` at `(2, 1)`. -/
theorem section_4_second_example_not_vertRecurrent (n : ℕ) (hn : 2 ≤ n) (Λ : ℕ → ℤ) :
    (admissibleFromSeq (fun k ↦ if k = 0 then (1 : ℤ) else 2)).leadPrincipal n ≠
      vertRecurrentMatrix n Λ := by
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ ↦ M ⟨0, by omega⟩ ⟨0, by omega⟩) h
  have h10 := congrArg
    (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ ↦ M ⟨1, by omega⟩ ⟨0, by omega⟩) h
  have h21 := congrArg
    (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ ↦ M ⟨2, by omega⟩ ⟨1, by omega⟩) h
  simp only [Matrix.leadPrincipal_apply, admissibleFromSeq_apply, vertRecurrentMatrix_apply,
    vertRecurrentEntry_zero_right] at h00 h10 h21
  have hΛ0 : Λ 0 = 1 := h00.symm
  have hΛ1 : Λ 1 = 1 := (by simpa using h10 : (1 : ℤ) = Λ 1).symm
  have hvr21 : vertRecurrentEntry Λ 2 1 = 2 := by
    rw [vertRecurrentEntry_succ_succ, show Finset.Icc 0 1 = ({0, 1} : Finset ℕ) by decide]
    simp [hΛ0, hΛ1]
  have hadm21 : admissibleEntry (fun k ↦ if k = 0 then (1 : ℤ) else 2) 2 1 = 3 := by decide
  omega

private lemma vertRecurrentEntry_subdiag_of_zero_eq_one {R : Type*} [Semiring R] {Λ : ℕ → R}
    (hΛ0 : Λ 0 = 1) (k : ℕ) :
    vertRecurrentEntry Λ (k + 1) k = ((k + 1 : ℕ) : R) * Λ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [vertRecurrentEntry_succ_succ, Finset.sum_Icc_succ_top (Nat.le_succ k), Finset.Icc_self,
      Finset.sum_singleton, show k + 1 - k = 1 by omega, Nat.sub_self,
      vertRecurrentEntry_diag_of_zero_eq_one hΛ0 k, mul_one, hΛ0, one_mul, ih]
    push_cast
    conv_rhs => rw [add_mul, one_mul]
    rw [add_comm (Λ 1)]

private def motzkinScaledSeq {R : Type*} [Semiring R] (c : R) : ℕ → R
  | 0 => 1
  | 1 => c
  | d + 2 =>
      c * motzkinScaledSeq c (d + 1) +
        ∑ t : Fin (d + 1), motzkinScaledSeq c (d - t.1) * motzkinScaledSeq c t.1

private lemma motzkinScaledSeq_add_two {R : Type*} [Semiring R] (c : R) (d : ℕ) :
    motzkinScaledSeq c (d + 2) =
      c * motzkinScaledSeq c (d + 1) +
        ∑ t ∈ Finset.range (d + 1), motzkinScaledSeq c (d - t) * motzkinScaledSeq c t := by
  rw [motzkinScaledSeq]
  exact congrArg (c * motzkinScaledSeq c (d + 1) + ·)
    (Fin.sum_univ_eq_sum_range (fun t ↦ motzkinScaledSeq c (d - t) * motzkinScaledSeq c t) (d + 1))

private lemma vertRecurrentEntry_motzkinScaledSeq_succ_zero {R : Type*} [Semiring R] (c : R)
    (n : ℕ) :
    vertRecurrentEntry (motzkinScaledSeq c) (n + 1) 0 =
      c * vertRecurrentEntry (motzkinScaledSeq c) n 0 +
        vertRecurrentEntry (motzkinScaledSeq c) n 1 := by
  rcases n with _ | d
  · simp [motzkinScaledSeq]
  · rw [vertRecurrentEntry_zero_right, vertRecurrentEntry_zero_right, vertRecurrentEntry_succ_succ,
      motzkinScaledSeq_add_two]
    congr 1
    have hIcc : Finset.Icc 0 d = Finset.range (d + 1) := by ext x; simp
    rw [hIcc]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [vertRecurrentEntry_zero_right]

private lemma vertRecurrentEntry_motzkinScaledSeq_succ_succ {R : Type*} [CommRing R] (c : R)
    (n k : ℕ) :
    vertRecurrentEntry (motzkinScaledSeq c) (n + 1) (k + 1) =
      vertRecurrentEntry (motzkinScaledSeq c) n k +
        c * vertRecurrentEntry (motzkinScaledSeq c) n (k + 1) +
        vertRecurrentEntry (motzkinScaledSeq c) n (k + 2) := by
  let μ := motzkinScaledSeq c
  have hμ0 : μ 0 = 1 := by simp [μ, motzkinScaledSeq]
  have hμ1 : μ 1 = c := by simp [μ, motzkinScaledSeq]
  rcases n with _ | m
  · rcases k with _ | k'
    · simp [μ, hμ0]
    · rw [vertRecurrentEntry_zero_left_succ, vertRecurrentEntry_zero_left_succ,
        vertRecurrentEntry_zero_left_succ,
        vertRecurrentEntry_eq_zero_of_lt μ (by omega : 1 < k' + 2)]
      ring
  · by_cases hmk : m < k
    · by_cases hmk1 : m + 1 = k
      · subst hmk1
        rw [vertRecurrentEntry_diag_of_zero_eq_one hμ0, vertRecurrentEntry_diag_of_zero_eq_one hμ0,
          vertRecurrentEntry_eq_zero_of_lt μ (by omega),
          vertRecurrentEntry_eq_zero_of_lt μ (by omega)]
        ring
      · rw [vertRecurrentEntry_eq_zero_of_lt μ (by omega),
          vertRecurrentEntry_eq_zero_of_lt μ (by omega),
          vertRecurrentEntry_eq_zero_of_lt μ (by omega),
          vertRecurrentEntry_eq_zero_of_lt μ (by omega)]
        ring
    · rcases eq_or_lt_of_le (not_lt.mp hmk) with rfl | hkm
      · rw [vertRecurrentEntry_eq_zero_of_lt μ (by omega : k + 1 < k + 2),
          vertRecurrentEntry_diag_of_zero_eq_one hμ0 (k + 1),
          vertRecurrentEntry_succ_succ, Finset.sum_Icc_succ_top (Nat.le_succ k), Finset.Icc_self,
          Finset.sum_singleton, show k + 1 - k = 1 by omega, Nat.sub_self,
          vertRecurrentEntry_diag_of_zero_eq_one hμ0 k]
        change μ 1 * 1 + μ 0 * vertRecurrentEntry μ (k + 1) k =
          vertRecurrentEntry μ (k + 1) k + c * 1 + 0
        rw [hμ0, hμ1]; ring
      · have hdouble :
            vertRecurrentEntry μ (m + 1) (k + 2) =
              ∑ r ∈ Finset.Icc k (m - 1),
                (μ (m + 1 - r) - c * μ (m - r)) * vertRecurrentEntry μ r k := by
          rw [vertRecurrentEntry_succ_succ]
          have hexp :
              ∑ l ∈ Finset.Icc (k + 1) m, μ (m - l) * vertRecurrentEntry μ l (k + 1) =
                ∑ l ∈ Finset.Icc (k + 1) m, ∑ r ∈ Finset.Icc k (l - 1),
                  μ (m - l) * (μ (l - 1 - r) * vertRecurrentEntry μ r k) :=
            Finset.sum_congr rfl fun l hl ↦ by
              rw [vertRecurrentEntry_eq_sum_Icc μ (by omega) (Finset.mem_Icc.mp hl).1,
                Nat.add_sub_cancel, Finset.mul_sum]
          rw [hexp, Finset.sum_sigma']
          symm
          have hconv :
              ∑ r ∈ Finset.Icc k (m - 1),
                  (μ (m + 1 - r) - c * μ (m - r)) * vertRecurrentEntry μ r k =
                ∑ r ∈ Finset.Icc k (m - 1), ∑ t ∈ Finset.range (m - r),
                  μ t * (μ (m - 1 - r - t) * vertRecurrentEntry μ r k) := by
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrm : r ≤ m - 1 := (Finset.mem_Icc.mp hr).2
            have hrec := motzkinScaledSeq_add_two c (m - 1 - r)
            rw [show m - 1 - r + 2 = m + 1 - r by omega,
              show m - 1 - r + 1 = m - r by omega] at hrec
            have hsub :
                μ (m + 1 - r) - c * μ (m - r) =
                  ∑ t ∈ Finset.range (m - r), μ (m - 1 - r - t) * μ t := by
              change motzkinScaledSeq c (m + 1 - r) - c * motzkinScaledSeq c (m - r) = _
              rw [hrec]; ring
            rw [hsub, Finset.sum_mul]
            exact Finset.sum_congr rfl fun t _ ↦ by ring
          rw [hconv, Finset.sum_sigma']
          refine Finset.sum_bij (fun p _ ↦ ⟨m - p.2, p.1⟩) ?_ ?_ ?_ ?_
          · rintro ⟨r, t⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp ⊢; omega
          · rintro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
            simp only [Sigma.mk.injEq] at heq
            have hr : r₁ = r₂ := eq_of_heq heq.2
            subst hr
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp₁ hp₂
            have ht : m - t₁ = m - t₂ := heq.1
            have ht' : t₁ = t₂ := by omega
            subst ht'; rfl
          · rintro ⟨l, r⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
            refine ⟨⟨r, m - l⟩, ?_, ?_⟩
            · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]; omega
            · simp only [Sigma.mk.injEq]; exact ⟨by omega, HEq.rfl⟩
          · rintro ⟨r, t⟩ hp
            simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
            dsimp
            rw [show m - (m - t) = t by omega, show m - t - 1 - r = m - 1 - r - t by omega]
        have hsplit1 :
            vertRecurrentEntry μ (m + 1) (k + 1) =
              (∑ r ∈ Finset.Icc k (m - 1), μ (m - r) * vertRecurrentEntry μ r k) +
                vertRecurrentEntry μ m k := by
          rw [vertRecurrentEntry_succ_succ, show m = (m - 1) + 1 by omega,
            Finset.sum_Icc_succ_top (by omega : k ≤ (m - 1) + 1)]
          simp only [show m - 1 + 1 = m by omega, Nat.sub_self]
          change _ + μ 0 * vertRecurrentEntry μ m k = _
          rw [hμ0, one_mul]
        have hsplit2 :
            vertRecurrentEntry μ (m + 2) (k + 1) =
              (∑ r ∈ Finset.Icc k (m - 1), μ (m + 1 - r) * vertRecurrentEntry μ r k) +
                c * vertRecurrentEntry μ m k + vertRecurrentEntry μ (m + 1) k := by
          rw [vertRecurrentEntry_succ_succ, Finset.sum_Icc_succ_top (by omega : k ≤ m + 1),
            show m = (m - 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega : k ≤ (m - 1) + 1)]
          simp only [show m - 1 + 1 = m by omega, show m + 1 - m = 1 by omega, Nat.sub_self]
          change _ + μ 1 * vertRecurrentEntry μ m k + μ 0 * vertRecurrentEntry μ (m + 1) k = _
          rw [hμ0, hμ1, one_mul]
        have hsub_sum :
            ∑ r ∈ Finset.Icc k (m - 1),
                (μ (m + 1 - r) - c * μ (m - r)) * vertRecurrentEntry μ r k =
              (∑ r ∈ Finset.Icc k (m - 1), μ (m + 1 - r) * vertRecurrentEntry μ r k) -
                c * ∑ r ∈ Finset.Icc k (m - 1), μ (m - r) * vertRecurrentEntry μ r k := by
          simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]
        rw [hdouble, hsub_sum, hsplit1, hsplit2]; ring

private lemma vertRecurrentEntry_motzkinScaledSeq_eq_admissibleEntry {R : Type*} [CommRing R]
    (c : R) (n k : ℕ) :
    vertRecurrentEntry (motzkinScaledSeq c) n k = admissibleEntry (fun _ ↦ c) n k := by
  induction n generalizing k with
  | zero =>
    rcases k with _ | _
    · simp [motzkinScaledSeq]
    · simp
  | succ n ih =>
    rcases k with _ | _
    · rw [vertRecurrentEntry_motzkinScaledSeq_succ_zero, admissibleEntry_succ_zero, ih, ih]
    · rw [vertRecurrentEntry_motzkinScaledSeq_succ_succ, admissibleEntry_succ_succ, ih, ih, ih]

/-- Over any commutative ring `R`, the leading principal submatrices of `admissibleFromSeq s`
equal the vertically-recurrent matrices associated with column `0` of `admissibleFromSeq s` for all
orders `n` if and only if the sequence `s` is constant (`∀ k, s k = s 0`). -/
theorem admissibleFromSeq_leadPrincipal_eq_vertRecurrentMatrix_iff {R : Type*} [CommRing R]
    (s : ℕ → R) :
    (∀ n, (admissibleFromSeq s).leadPrincipal n =
      vertRecurrentMatrix n (fun i ↦ admissibleFromSeq s i 0)) ↔ ∀ k, s k = s 0 := by
  constructor
  · intro h
    let Λ : ℕ → R := fun i ↦ admissibleFromSeq s i 0
    have hΛ0 : Λ 0 = 1 := rfl
    have hΛ1 : Λ 1 = s 0 := by simp [Λ]
    have hsum : ∀ k, ∑ i ∈ Finset.range (k + 1), s i = ((k + 1 : ℕ) : R) * s 0 := fun k ↦ by
      have hk := congrArg
        (fun M : Matrix (Fin (k + 2)) (Fin (k + 2)) R ↦ M ⟨k + 1, by omega⟩ ⟨k, by omega⟩)
        (h (k + 1))
      simp only [Matrix.leadPrincipal_apply, vertRecurrentMatrix_apply] at hk
      rwa [admissibleFromSeq_subdiag, vertRecurrentEntry_subdiag_of_zero_eq_one hΛ0 k, hΛ1] at hk
    intro k
    rcases k with _ | k'
    · rfl
    · have h2 := hsum (k' + 1)
      rw [Finset.sum_range_succ, hsum k',
        show (((k' + 1 + 1 : ℕ) : R) * s 0) = ((k' + 1 : ℕ) : R) * s 0 + s 0 by push_cast; ring]
        at h2
      exact add_left_cancel h2
  · intro hs n
    rw [funext hs]
    have hcol : (fun i ↦ admissibleFromSeq (fun _ ↦ s 0) i 0) = motzkinScaledSeq (s 0) := by
      funext i
      rw [admissibleFromSeq_apply, ← vertRecurrentEntry_motzkinScaledSeq_eq_admissibleEntry,
        vertRecurrentEntry_zero_right]
    rw [hcol]
    ext i j; simp [vertRecurrentEntry_motzkinScaledSeq_eq_admissibleEntry]

/-- Every leading principal submatrix of the Motzkin admissible matrix generated by the constant
sequence `fun _ ↦ 1` equals the vertically-recurrent matrix associated with its first column. -/
theorem admissibleFromSeq_const_one_leadPrincipal_eq_vertRecurrentMatrix {R : Type*}
    [CommRing R] (n : ℕ) :
    (admissibleFromSeq (fun _ ↦ (1 : R))).leadPrincipal n =
      vertRecurrentMatrix n (fun i ↦ admissibleFromSeq (fun _ ↦ (1 : R)) i 0) :=
  (admissibleFromSeq_leadPrincipal_eq_vertRecurrentMatrix_iff (fun _ ↦ (1 : R))).mpr
    (fun _ ↦ rfl) n

end AdmissibleExamplesAndVertRecurrence

/-! ### 3. Electrical Ladder Networks and Transfer Polynomials -/

section LadderNetwork

/-- Kirchhoff current-balance equations for an infinite electrical ladder network with series
branch impedance `Z`, shunt branch admittance `Y`, and port node signals `V : ℕ → R`: across cell
`0`, `V 1 - V 0 = Z * Y * V 0`, and at every interior port `k + 1`,
`V (k + 2) - V (k + 1) = Z * Y * V (k + 1) + (V (k + 1) - V k)`. -/
def IsLadderKCL {R : Type*} [CommRing R] (Z Y : R) (V : ℕ → R) : Prop :=
  V 1 - V 0 = Z * Y * V 0 ∧
    ∀ k, V (k + 2) - V (k + 1) = Z * Y * V (k + 1) + (V (k + 1) - V k)

/-- Unfolding formula for `IsLadderKCL`. -/
theorem isLadderKCL_def {R : Type*} [CommRing R] (Z Y : R) (V : ℕ → R) :
    IsLadderKCL Z Y V ↔
      V 1 - V 0 = Z * Y * V 0 ∧
        ∀ k, V (k + 2) - V (k + 1) = Z * Y * V (k + 1) + (V (k + 1) - V k) := by rfl

/-- Equivalence between Kirchhoff current balance in the electrical ladder cell and the second-order
homogeneous difference equation `V 1 = (1 + Z * Y) * V 0` and
`V (k + 2) - (2 + Z * Y) * V (k + 1) + V k = 0`. -/
theorem isLadderKCL_iff_recurrence {R : Type*} [CommRing R] (Z Y : R) (V : ℕ → R) :
    IsLadderKCL Z Y V ↔
      V 1 = (1 + Z * Y) * V 0 ∧ ∀ k, V (k + 2) - (2 + Z * Y) * V (k + 1) + V k = 0 := by
  rw [isLadderKCL_def]
  refine and_congr ?_ (forall_congr' fun k ↦ ?_) <;>
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

/-- Port signal sequence `ladderSignal x a₀` along the electrical ladder network with branch
parameter `x` and reference port signal `a₀`. -/
def ladderSignal {R : Type*} [Ring R] (x a₀ : R) : ℕ → R
  | 0 => a₀
  | 1 => (1 + x) * a₀
  | k + 2 => (2 + x) * ladderSignal x a₀ (k + 1) - ladderSignal x a₀ k

/-- Unfolding formula for `ladderSignal`. -/
theorem ladderSignal_def {R : Type*} [Ring R] (x a₀ : R) (k : ℕ) :
    ladderSignal x a₀ k =
      match k with
      | 0 => a₀
      | 1 => (1 + x) * a₀
      | k + 2 => (2 + x) * ladderSignal x a₀ (k + 1) - ladderSignal x a₀ k := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem ladderSignal_zero {R : Type*} [Ring R] (x a₀ : R) :
    ladderSignal x a₀ 0 = a₀ := by rfl

@[simp, grind =]
theorem ladderSignal_one {R : Type*} [Ring R] (x a₀ : R) :
    ladderSignal x a₀ 1 = (1 + x) * a₀ := by rfl

@[simp, grind =]
theorem ladderSignal_add_two {R : Type*} [Ring R] (x a₀ : R) (k : ℕ) :
    ladderSignal x a₀ (k + 2) =
      (2 + x) * ladderSignal x a₀ (k + 1) - ladderSignal x a₀ k := by rfl

/-- Exact solution characterization for `IsLadderKCL`: a node-voltage sequence `V` satisfies
Kirchhoff current balance with parameters `(Z, Y)` if and only if `V = ladderSignal (Z * Y) (V 0)`.
-/
theorem isLadderKCL_iff_eq_ladderSignal {R : Type*} [CommRing R] (Z Y : R) (V : ℕ → R) :
    IsLadderKCL Z Y V ↔ V = ladderSignal (Z * Y) (V 0) := by
  rw [isLadderKCL_iff_recurrence]
  constructor
  · rintro ⟨h1, hstep⟩
    funext k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | m
      · rfl
      · exact h1
      · rw [ladderSignal_add_two, ← ih (m + 1) (by omega), ← ih m (by omega)]
        linear_combination hstep m
  · intro hV
    refine ⟨?_, fun k ↦ ?_⟩
    · (conv_lhs => rw [hV]); rfl
    · (conv_lhs => rw [hV]); simp only [ladderSignal_add_two]; ring

/-- Trzaska's ladder transfer polynomial `ladderTransferPoly k` in `Polynomial R`, defined by
`T_0 = 1`, `T_1 = 1 + X`, and `T_{k+2} = (2 + X) * T_{k+1} - T_k`. -/
noncomputable def ladderTransferPoly {R : Type*} [CommRing R] : ℕ → Polynomial R
  | 0 => 1
  | 1 => 1 + Polynomial.X
  | k + 2 => (2 + Polynomial.X) * ladderTransferPoly (k + 1) - ladderTransferPoly k

/-- Unfolding formula for `ladderTransferPoly`. -/
theorem ladderTransferPoly_def {R : Type*} [CommRing R] (k : ℕ) :
    (ladderTransferPoly k : Polynomial R) =
      match k with
      | 0 => 1
      | 1 => 1 + Polynomial.X
      | k + 2 => (2 + Polynomial.X) * ladderTransferPoly (k + 1) - ladderTransferPoly k := by
  cases k with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Explicit formula for `ladderTransferPoly 0`. -/
@[simp, grind =]
theorem ladderTransferPoly_zero {R : Type*} [CommRing R] :
    (ladderTransferPoly 0 : Polynomial R) = 1 := by rfl

/-- Explicit formula for `ladderTransferPoly 1`. -/
@[simp, grind =]
theorem ladderTransferPoly_one {R : Type*} [CommRing R] :
    (ladderTransferPoly 1 : Polynomial R) = 1 + Polynomial.X := by rfl

@[simp, grind =]
theorem ladderTransferPoly_add_two {R : Type*} [CommRing R] (k : ℕ) :
    (ladderTransferPoly (k + 2) : Polynomial R) =
      (2 + Polynomial.X) * ladderTransferPoly (k + 1) - ladderTransferPoly k := by rfl

/-- Explicit polynomial expansion `ladderTransferPoly 2 = 1 + 3 * X + X ^ 2`. -/
theorem ladderTransferPoly_two {R : Type*} [CommRing R] :
    (ladderTransferPoly 2 : Polynomial R) = 1 + 3 * Polynomial.X + Polynomial.X ^ 2 := by
  change (ladderTransferPoly (0 + 2) : Polynomial R) = _
  rw [ladderTransferPoly_add_two, Nat.zero_add, ladderTransferPoly_one, ladderTransferPoly_zero]
  ring

/-- Explicit polynomial expansion `ladderTransferPoly 3 = 1 + 6 * X + 5 * X ^ 2 + X ^ 3`. -/
theorem ladderTransferPoly_three {R : Type*} [CommRing R] :
    (ladderTransferPoly 3 : Polynomial R) =
      1 + 6 * Polynomial.X + 5 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  change (ladderTransferPoly (1 + 2) : Polynomial R) = _
  rw [ladderTransferPoly_add_two, ladderTransferPoly_two, ladderTransferPoly_one]; ring

/-- Explicit polynomial expansion
`ladderTransferPoly 4 = 1 + 10 * X + 15 * X ^ 2 + 7 * X ^ 3 + X ^ 4`. -/
theorem ladderTransferPoly_four {R : Type*} [CommRing R] :
    (ladderTransferPoly 4 : Polynomial R) =
      1 + 10 * Polynomial.X + 15 * Polynomial.X ^ 2 + 7 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4 := by
  change (ladderTransferPoly (2 + 2) : Polynomial R) = _
  rw [ladderTransferPoly_add_two, ladderTransferPoly_three, ladderTransferPoly_two]; ring

/-- Explicit polynomial expansion
`ladderTransferPoly 5 = 1 + 15 * X + 35 * X ^ 2 + 28 * X ^ 3 + 9 * X ^ 4 + X ^ 5`. -/
theorem ladderTransferPoly_five {R : Type*} [CommRing R] :
    (ladderTransferPoly 5 : Polynomial R) =
      1 + 15 * Polynomial.X + 35 * Polynomial.X ^ 2 + 28 * Polynomial.X ^ 3 +
        9 * Polynomial.X ^ 4 + Polynomial.X ^ 5 := by
  change (ladderTransferPoly (3 + 2) : Polynomial R) = _
  rw [ladderTransferPoly_add_two, ladderTransferPoly_four, ladderTransferPoly_three]; ring

/-- Evaluation of `ladderTransferPoly k` determines `ladderSignal x a₀ k`:
`ladderSignal x a₀ k = (ladderTransferPoly k).eval x * a₀`. -/
theorem ladderSignal_eq_eval_mul {R : Type*} [CommRing R] (x a₀ : R) (k : ℕ) :
    ladderSignal x a₀ k = (ladderTransferPoly k).eval x * a₀ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · simp
    · rw [ladderSignal_add_two, ladderTransferPoly_add_two, ih (m + 1) (by omega), ih m (by omega)]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      ring

/-- Transfer-ratio formula over a field: for `a₀ ≠ 0`,
`ladderSignal x a₀ k / a₀ = (ladderTransferPoly k).eval x`. -/
theorem ladderSignal_div_eq_eval {K : Type*} [Field K] (x a₀ : K) (ha₀ : a₀ ≠ 0) (k : ℕ) :
    ladderSignal x a₀ k / a₀ = (ladderTransferPoly k).eval x := by
  rw [ladderSignal_eq_eval_mul, mul_div_cancel_right₀ _ ha₀]

private lemma choose_two_step_recurrence (A B : ℕ) :
    (A + 2).choose (B + 2) + A.choose (B + 2) =
      2 * (A + 1).choose (B + 2) + A.choose B := by
  have h1 : (A + 2).choose (B + 2) = (A + 1).choose (B + 1) + (A + 1).choose (B + 2) :=
    Nat.choose_succ_succ (A + 1) (B + 1)
  have h2 : (A + 1).choose (B + 1) = A.choose B + A.choose (B + 1) := Nat.choose_succ_succ A B
  have h3 : (A + 1).choose (B + 2) = A.choose (B + 1) + A.choose (B + 2) :=
    Nat.choose_succ_succ A (B + 1)
  omega

/-- Closed-form binomial formula for every coefficient of `ladderTransferPoly n`:
`(ladderTransferPoly n).coeff k = if k ≤ n then ((n + k).choose (2 * k) : R) else 0`. -/
theorem coeff_ladderTransferPoly {R : Type*} [CommRing R] (n k : ℕ) :
    (ladderTransferPoly n : Polynomial R).coeff k =
      if k ≤ n then ((n + k).choose (2 * k) : R) else 0 := by
  have hraw : (ladderTransferPoly n : Polynomial R).coeff k = ((n + k).choose (2 * k) : R) := by
    induction n using Nat.strong_induction_on generalizing k with
    | ind n ih =>
      rcases n with _ | _ | m
      · rcases k with _ | k'
        · simp
        · simp [Polynomial.coeff_one, Nat.choose_eq_zero_of_lt (by omega : k' + 1 < 2 * (k' + 1))]
      · rcases k with _ | _ | k'
        · simp
        · simp [Polynomial.coeff_one]
        · have hX : (Polynomial.X : Polynomial R).coeff (k' + 2) = 0 := by
            rw [Polynomial.coeff_X, ite_eq_right (by omega)]
          have h1 : (1 : Polynomial R).coeff (k' + 2) = 0 := by
            rw [Polynomial.coeff_one, ite_eq_right (by omega)]
          rw [show (0 + 1 : ℕ) = 1 from rfl, ladderTransferPoly_one, Polynomial.coeff_add, h1, hX,
            add_zero, Nat.choose_eq_zero_of_lt (by omega : 1 + (k' + 2) < 2 * (k' + 2)),
            Nat.cast_zero]
      · change (ladderTransferPoly (m + 2) : Polynomial R).coeff k =
          (((m + 2) + k).choose (2 * k) : R)
        have hexp :
            (ladderTransferPoly (m + 2) : Polynomial R) =
              2 * ladderTransferPoly (m + 1) + Polynomial.X * ladderTransferPoly (m + 1) -
                ladderTransferPoly m := by rw [ladderTransferPoly_add_two]; ring
        rw [hexp]
        rcases k with _ | k'
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
            Polynomial.coeff_X_mul_zero, ih (m + 1) (by omega) 0, ih m (by omega) 0, add_zero,
            mul_zero, Nat.choose_zero_right, Nat.cast_one]
          ring
        · simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_ofNat_mul,
            Polynomial.coeff_X_mul, ih (m + 1) (by omega) (k' + 1), ih (m + 1) (by omega) k',
            ih m (by omega) (k' + 1)]
          have hstep :=
            congrArg (Nat.cast (R := R)) (choose_two_step_recurrence (m + k' + 1) (2 * k'))
          push_cast at hstep
          rw [show m + k' + 1 + 2 = (m + 2) + (k' + 1) by omega,
            show 2 * k' + 2 = 2 * (k' + 1) by omega,
            show m + k' + 1 + 1 = m + 1 + (k' + 1) by omega] at hstep
          rw [show m + 1 + k' = m + k' + 1 by omega, show m + (k' + 1) = m + k' + 1 by omega]
          linear_combination -hstep
  rw [hraw]
  split_ifs with hkn
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : n + k < 2 * k), Nat.cast_zero]

/-- Over a nontrivial commutative ring, `ladderTransferPoly k` has exact degree `k`. -/
theorem natDegree_ladderTransferPoly {R : Type*} [CommRing R] [Nontrivial R] (k : ℕ) :
    (ladderTransferPoly k : Polynomial R).natDegree = k := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_) ?_
  · rw [coeff_ladderTransferPoly, ite_eq_right (not_le.mpr hm)]
  · rw [coeff_ladderTransferPoly, ite_eq_left le_rfl, show k + k = 2 * k by omega,
      Nat.choose_self, Nat.cast_one]
    exact one_ne_zero

end LadderNetwork

/-! ### 4. Modified Numerical Triangle `MNT`, Binomial Identity, and Toeplitz Factorization -/

section ModifiedNumericalTriangle

/-- Trzaska's `(N + 1) × (N + 1)` modified numerical triangle `MNT` over a commutative ring `R`,
whose `(i, j)`-entry is `(ladderTransferPoly i).coeff j` for `j ≤ i` and `0` for `i < j`. -/
noncomputable def modifiedNumericalTriangle (N : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then (ladderTransferPoly i.1 : Polynomial R).coeff j.1 else 0

/-- Unfolding formula for `modifiedNumericalTriangle`. -/
theorem modifiedNumericalTriangle_def (N : ℕ) (R : Type*) [CommRing R] :
    modifiedNumericalTriangle N R =
      Matrix.of fun i j ↦
        if j ≤ i then (ladderTransferPoly i.1 : Polynomial R).coeff j.1 else 0 := by rfl

@[simp, grind =]
theorem modifiedNumericalTriangle_apply {R : Type*} [CommRing R] (N : ℕ)
    (i j : Fin (N + 1)) :
    modifiedNumericalTriangle N R i j =
      if j ≤ i then (ladderTransferPoly i.1 : Polynomial R).coeff j.1 else 0 := by rfl

/-- Counterexample refuting the printed coefficient formula `(n + k).choose (2 * k + 1)` along the
entire main diagonal `n = k`: `(ladderTransferPoly k : Polynomial ℤ).coeff k = 1` whereas
`((k + k).choose (2 * k + 1) : ℤ) = 0`. -/
theorem eq_5_2_literal_counterexample :
    ((ladderTransferPoly 0 : Polynomial ℤ).coeff 0 = 1 ∧
        ((0 + 0).choose (2 * 0 + 1) : ℤ) = 0) ∧
      ∀ k : ℕ,
        (ladderTransferPoly k : Polynomial ℤ).coeff k = 1 ∧
          ((k + k).choose (2 * k + 1) : ℤ) = 0 := by
  refine ⟨⟨by simp, by decide⟩, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [coeff_ladderTransferPoly, ite_eq_left le_rfl, show k + k = 2 * k by omega,
      Nat.choose_self, Int.ofNat_one]
  · rw [Nat.choose_eq_zero_of_lt (by omega : k + k < 2 * k + 1), Int.ofNat_zero]

/-- Sharp binomial entry evaluation for `modifiedNumericalTriangle`:
`modifiedNumericalTriangle N R i j = if j ≤ i then ((i.1 + j.1).choose (2 * j.1) : R) else 0`. -/
theorem modifiedNumericalTriangle_apply_choose {R : Type*} [CommRing R] (N : ℕ)
    (i j : Fin (N + 1)) :
    modifiedNumericalTriangle N R i j =
      if j ≤ i then ((i.1 + j.1).choose (2 * j.1) : R) else 0 := by
  rw [modifiedNumericalTriangle_apply, coeff_ladderTransferPoly]
  simp only [Fin.le_def]
  split_ifs <;> rfl

private lemma sum_Icc_choose_add_mul_choose (d a b s B : ℕ) (hasB : a + s ≤ B) :
    ∑ l ∈ Finset.Icc a b, (b - l + d).choose d * (l + s).choose B =
      if a ≤ b then (b + s + d + 1).choose (B + d + 1) else 0 := by
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab, ← sum_choose_add_mul_choose d (b + s) B]
    refine Finset.sum_bij_ne_zero (fun l _ _ ↦ l + s) ?_ ?_ ?_ ?_
    · intro l hl _; simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
    · intro l₁ hl₁ _ l₂ hl₂ _ heq; simp only [Finset.mem_Icc] at hl₁ hl₂; omega
    · intro r hr hne
      simp only [Finset.mem_range] at hr
      have hrge : B ≤ r := by
        by_contra hlt
        rw [Nat.choose_eq_zero_of_lt (by omega : r < B), mul_zero] at hne; exact hne rfl
      refine ⟨r - s, by simp only [Finset.mem_Icc]; omega, ?_, by omega⟩
      simpa [show b - (r - s) + d = b + s - r + d by omega,
        show r - s + s = r by omega] using hne
    · intro l hl _; simp only [Finset.mem_Icc] at hl; congr 2; omega
  · rw [ite_eq_right hab, Finset.Icc_eq_empty hab, Finset.sum_empty]

/-- Exact binomial convolution identity: for `1 ≤ k ≤ n`,
`(n + k).choose (2 * k + 1) =
  ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l).choose 1 * (l + k - 1).choose (2 * k - 1)`. -/
theorem binomial_identity_5_3 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n + k).choose (2 * k + 1) =
      ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l).choose 1 * (l + k - 1).choose (2 * k - 1) := by
  have h := sum_Icc_choose_add_mul_choose 1 (k - 1) (n - 1) (k - 1) (2 * k - 1) (by omega)
  rw [ite_eq_left (by omega : k - 1 ≤ n - 1), show n - 1 + (k - 1) + 1 + 1 = n + k by omega,
    show 2 * k - 1 + 1 + 1 = 2 * k + 1 by omega] at h
  rw [← h]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_Icc] at hl
  rw [show n - 1 - l + 1 = n - l by omega, show l + (k - 1) = l + k - 1 by omega]

/-- Vertical recurrence of `modifiedNumericalTriangle` in positive columns `1 ≤ j ≤ i` with
multiplier sequence `Λ m = m + 1`, together with the underlying natural-number binomial identity
`(n + k).choose (2 * k) = ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l) *
  (l + k - 1).choose (2 * (k - 1))`. -/
theorem modifiedNumericalTriangle_vert_recurrence :
    (∀ n k : ℕ, 1 ≤ k → k ≤ n →
      (n + k).choose (2 * k) =
        ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l) * (l + k - 1).choose (2 * (k - 1))) ∧
    ∀ {R : Type*} [CommRing R] (N : ℕ) (i j : Fin (N + 1)), 1 ≤ j.1 → j ≤ i →
      modifiedNumericalTriangle N R i j =
        ∑ l ∈ Finset.Icc (j.1 - 1) (i.1 - 1),
          ((i.1 - 1 - l + 1 : ℕ) : R) *
            if hl : l < N + 1 then
              modifiedNumericalTriangle N R ⟨l, hl⟩ ⟨j.1 - 1, by omega⟩
            else 0 := by
  have hnat : ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      (n + k).choose (2 * k) =
        ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l) * (l + k - 1).choose (2 * (k - 1)) := by
    intro n k hk hkn
    have h := sum_Icc_choose_add_mul_choose 1 (k - 1) (n - 1) (k - 1) (2 * (k - 1)) (by omega)
    rw [ite_eq_left (by omega : k - 1 ≤ n - 1), show n - 1 + (k - 1) + 1 + 1 = n + k by omega,
      show 2 * (k - 1) + 1 + 1 = 2 * k by omega] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Icc] at hl
    rw [Nat.choose_one_right, show n - 1 - l + 1 = n - l by omega,
      show l + (k - 1) = l + k - 1 by omega]
  refine ⟨hnat, fun {R} _ N i j hj1 hji ↦ ?_⟩
  rw [modifiedNumericalTriangle_apply_choose, ite_eq_left hji, hnat i.1 j.1 hj1 hji, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlj : j.1 - 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hli : l ≤ i.1 - 1 := (Finset.mem_Icc.mp hl).2
  have hlt : l < N + 1 := lt_of_le_of_lt (by omega : l ≤ i.1) i.isLt
  rw [dite_eq_left hlt, modifiedNumericalTriangle_apply_choose]
  simp only [Fin.le_def]
  rw [ite_eq_left hlj, Nat.cast_mul, show i.1 - 1 - l + 1 = i.1 - l by omega,
    show l + (j.1 - 1) = l + j.1 - 1 by omega]

/-- Closed-form binomial evaluation of `vertRecurrentEntry (fun m ↦ (m + 1 : R))`:
for `j ≤ i`, entry `(i, j)` equals `((i + j + 1).choose (2 * j + 1) : R)`, and `0` for `i < j`. -/
theorem vertRecurrentEntry_succ_seq {R : Type*} [Semiring R] (i j : ℕ) :
    vertRecurrentEntry (fun m ↦ ((m + 1 : ℕ) : R)) i j =
      if j ≤ i then ((i + j + 1).choose (2 * j + 1) : R) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hki : k + 1 ≤ i
    · rw [ite_eq_left hki, vertRecurrentEntry_eq_sum_Icc _ (by omega) hki]
      simp only [Nat.add_sub_cancel]
      have h := sum_Icc_choose_add_mul_choose 1 k (i - 1) (k + 1) (2 * k + 1) (by omega)
      rw [ite_eq_left (by omega : k ≤ i - 1),
        show i - 1 + (k + 1) + 1 + 1 = i + (k + 1) + 1 by omega,
        show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega] at h
      rw [← h, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ih l, ite_eq_left (Finset.mem_Icc.mp hl).1, Nat.choose_one_right, Nat.cast_mul,
        Nat.add_assoc]
    · rw [ite_eq_right hki, vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

/-- Entry evaluation of `vertRecurrentMatrix N (fun m ↦ ((m + 1 : ℕ) : R))`. -/
theorem vertRecurrentMatrix_succ_seq_apply {R : Type*} [Semiring R] (N : ℕ)
    (i j : Fin (N + 1)) :
    vertRecurrentMatrix N (fun m ↦ ((m + 1 : ℕ) : R)) i j =
      if j ≤ i then ((i.1 + j.1 + 1).choose (2 * j.1 + 1) : R) else 0 := by
  rw [vertRecurrentMatrix_apply, vertRecurrentEntry_succ_seq]
  simp only [Fin.le_def]

/-- Counterexample over `ℤ` at `N = 3` showing that `modifiedNumericalTriangle 3 ℤ` differs from
`vertRecurrentMatrix 3 (fun m ↦ m + 1)` (at `(1, 0)`, `1 ≠ 2`) and also differs from the `4 × 4`
matrix product `pascalMatrix 3 ℤ * toeplitzBlockMatrix 3 2 (fun m ↦ m + 1) * 1` (at `(2, 1)`,
`3 ≠ 2`). -/
theorem mnt_ne_vertRecurrentMatrix_succ :
    modifiedNumericalTriangle 3 ℤ ≠ vertRecurrentMatrix 3 (fun m ↦ (m + 1 : ℤ)) ∧
      pascalMatrix 3 ℤ * toeplitzBlockMatrix 3 2 (fun m ↦ (m + 1 : ℤ)) *
          (1 : Matrix (Fin 4) (Fin 4) ℤ) ≠
        modifiedNumericalTriangle 3 ℤ := by
  constructor <;> intro h
  · have h10 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M 1 0) h
    rw [modifiedNumericalTriangle_apply_choose] at h10; simp at h10
  · have h21 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ ↦ M 2 1) h
    rw [Matrix.mul_one, modifiedNumericalTriangle_apply_choose] at h21
    simp [Matrix.mul_apply, pascalMatrix_apply, toeplitzBlockMatrix_apply, Matrix.one_apply] at h21

/-- Recursive direct-sum factorization of `modifiedNumericalTriangle (n + 1) R`:
multiplying the all-ones lower-triangular Toeplitz matrix on the right by
`oneDirectSum (vertRecurrentMatrix n (fun m ↦ m + 1))` produces
`modifiedNumericalTriangle (n + 1) R`. -/
theorem modifiedNumericalTriangle_succ_eq_mul_oneDirectSum {R : Type*} [CommRing R] (n : ℕ) :
    modifiedNumericalTriangle (n + 1) R =
      lowerToeplitzMatrix (n + 1) (fun _ ↦ (1 : R)) *
        oneDirectSum (vertRecurrentMatrix n (fun m ↦ (m + 1 : R))) := by
  have hcast : (fun m : ℕ ↦ (m + 1 : R)) = fun m : ℕ ↦ ((m + 1 : ℕ) : R) := by funext m; simp
  rw [hcast]
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · rw [modifiedNumericalTriangle_apply_choose, Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp
    · intro l hl; obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero hl; simp
  · rw [modifiedNumericalTriangle_apply_choose, ite_eq_right (not_le.mpr (Fin.succ_pos j')),
      Matrix.mul_apply]
    symm
    refine Finset.sum_eq_zero fun l _ ↦ Fin.cases (by simp) (fun l' ↦ ?_) l
    rw [lowerToeplitzMatrix_apply, ite_eq_right (not_le.mpr (Fin.succ_pos l')), zero_mul]
  · rw [modifiedNumericalTriangle_apply_choose, Matrix.mul_apply, Fintype.sum_eq_single 0]
    · simp
    · intro l hl; obtain ⟨l', rfl⟩ := Fin.eq_succ_of_ne_zero hl; simp
  · rw [modifiedNumericalTriangle_apply_choose, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [oneDirectSum_zero_succ, mul_zero, zero_add, oneDirectSum_succ_succ,
      vertRecurrentMatrix_succ_seq_apply, lowerToeplitzMatrix_apply, Fin.succ_le_succ_iff]
    by_cases hji : j' ≤ i'
    · rw [ite_eq_left hji, Finset.sum_fin_eq_sum_range]
      have hsum :
          ∑ l ∈ Finset.range (n + 1),
              (if h : l < n + 1 then
                (if ⟨l, h⟩ ≤ i' then (1 : R) else 0) *
                  if j' ≤ ⟨l, h⟩ then ((l + j'.1 + 1).choose (2 * j'.1 + 1) : R) else 0
              else 0) =
            ∑ l ∈ Finset.Icc j'.1 i'.1, ((l + j'.1 + 1).choose (2 * j'.1 + 1) : R) := by
        symm
        refine Finset.sum_bij_ne_zero (fun l _ _ ↦ l) ?_ (fun _ _ _ _ _ _ h ↦ h) ?_ ?_
        · intro l hl _
          exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 i'.isLt)
        · intro l hl hne
          have hlt : l < n + 1 := Finset.mem_range.mp hl
          rw [dite_eq_left hlt] at hne
          simp only [Fin.le_def] at hne
          have hli : l ≤ i'.1 := by
            by_contra h; rw [ite_eq_right h, zero_mul] at hne; exact hne rfl
          have hjl : j'.1 ≤ l := by
            by_contra h; rw [ite_eq_right h, mul_zero] at hne; exact hne rfl
          refine ⟨l, Finset.mem_Icc.mpr ⟨hjl, hli⟩, ?_, rfl⟩
          rwa [ite_eq_left hli, ite_eq_left hjl, one_mul] at hne
        · intro l hl _
          have hlt : l < n + 1 := lt_of_le_of_lt (Finset.mem_Icc.mp hl).2 i'.isLt
          rw [dite_eq_left hlt]
          simp only [Fin.le_def]
          rw [ite_eq_left (Finset.mem_Icc.mp hl).2, ite_eq_left (Finset.mem_Icc.mp hl).1, one_mul]
      rw [hsum, ← Nat.cast_sum]
      congr 1
      simp only [Fin.val_succ]
      have hhockey := sum_Icc_choose_add_mul_choose 0 j'.1 i'.1 (j'.1 + 1) (2 * j'.1 + 1) (by omega)
      rw [ite_eq_left (Fin.le_def.mp hji),
        show i'.1 + (j'.1 + 1) + 0 + 1 = i'.1 + 1 + (j'.1 + 1) by omega,
        show 2 * j'.1 + 1 + 0 + 1 = 2 * (j'.1 + 1) by omega] at hhockey
      rw [← hhockey]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [Nat.add_assoc]
    · rw [ite_eq_right hji]
      symm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs with hli hjl
      · exact absurd (le_trans hjl hli) hji
      · exact mul_zero _
      · exact zero_mul _
      · exact zero_mul _

/-- Sharp Toeplitz-block product factorization of `modifiedNumericalTriangle N R`:
`modifiedNumericalTriangle N R = lowerToeplitzMatrix N (fun _ ↦ 1) *
  ((List.Ico 1 N).map fun k ↦ toeplitzBlockMatrix N k (fun m ↦ m + 1)).prod`. -/
theorem modifiedNumericalTriangle_eq_mul_toeplitzBlockMatrix {R : Type*} [CommRing R] (N : ℕ) :
    modifiedNumericalTriangle N R =
      lowerToeplitzMatrix N (fun _ ↦ (1 : R)) *
        ((List.Ico 1 N).map fun k ↦ toeplitzBlockMatrix N k (fun m ↦ (m + 1 : R))).prod := by
  rcases N with _ | n
  · ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, List.Ico.eq_nil_of_le (by omega : 0 ≤ 1)]
    simp
  · rw [modifiedNumericalTriangle_succ_eq_mul_oneDirectSum,
      vertRecurrentMatrix_eq_prod_toeplitzBlockMatrix n (by simp : ((0 : ℕ) + 1 : R) = 1),
      oneDirectSum_list_prod, List.map_map]
    congr 2
    have hIco : List.Ico 1 (n + 1) = (List.range n).map (1 + ·) := by
      rw [← List.Ico.zero_bot n, List.Ico.map_add, Nat.zero_add]
    rw [hIco, List.map_map]
    congr 1; funext k
    dsimp [Function.comp]
    rw [Nat.add_comm 1 k]
    exact (toeplitzBlockMatrix_succ_eq_oneDirectSum n k (fun m ↦ (m + 1 : R))).symm

/-- Concrete repaired `4 × 4` Toeplitz-block factorization of `modifiedNumericalTriangle 3 R`. -/
theorem modifiedNumericalTriangle_three_factorization {R : Type*} [CommRing R] :
    modifiedNumericalTriangle 3 R =
      lowerToeplitzMatrix 3 (fun _ ↦ (1 : R)) *
        toeplitzBlockMatrix 3 1 (fun m ↦ (m + 1 : R)) *
        toeplitzBlockMatrix 3 2 (fun m ↦ (m + 1 : R)) *
        toeplitzBlockMatrix 3 3 (fun m ↦ (m + 1 : R)) := by
  rw [modifiedNumericalTriangle_eq_mul_toeplitzBlockMatrix 3,
    show List.Ico 1 3 = [1, 2] by decide, List.map_cons, List.map_singleton, List.prod_cons,
    List.prod_singleton, toeplitzBlockMatrix_self_of_zero_eq_one 3 (by simp), Matrix.mul_one,
    Matrix.mul_assoc]

/-- Explicit `4 × 4` integer matrix evaluation of `modifiedNumericalTriangle 3 ℤ`. -/
theorem modifiedNumericalTriangle_three_int :
    modifiedNumericalTriangle 3 ℤ =
      Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![1, 3, 1, 0], ![1, 6, 5, 1]] := by
  ext i j; rw [modifiedNumericalTriangle_apply_choose]
  fin_cases i <;> fin_cases j <;> decide

end ModifiedNumericalTriangle

/-! ### 5. Second Modified Numerical Triangle `MNT_2` and Combinatorial Identity -/

section SecondModifiedNumericalTriangle

/-- The `(N + 1) × (N + 1)` second modified numerical triangle `MNT_2` over a semiring `R`, with
`(i, j)`-entry `((i.1 + 2 * j.1).choose (3 * j.1 + 1) : R)` for `j ≤ i` and `0` for `i < j`. -/
def modifiedNumericalTriangle2 (N : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (N + 1)) (Fin (N + 1)) R :=
  Matrix.of fun i j ↦ if j ≤ i then ((i.1 + 2 * j.1).choose (3 * j.1 + 1) : R) else 0

/-- Unfolding formula for `modifiedNumericalTriangle2`. -/
theorem modifiedNumericalTriangle2_def (N : ℕ) (R : Type*) [Semiring R] :
    modifiedNumericalTriangle2 N R =
      Matrix.of fun i j ↦
        if j ≤ i then ((i.1 + 2 * j.1).choose (3 * j.1 + 1) : R) else 0 := by rfl

@[simp, grind =]
theorem modifiedNumericalTriangle2_apply {R : Type*} [Semiring R] (N : ℕ)
    (i j : Fin (N + 1)) :
    modifiedNumericalTriangle2 N R i j =
      if j ≤ i then ((i.1 + 2 * j.1).choose (3 * j.1 + 1) : R) else 0 := by rfl

/-- Every main-diagonal entry of `modifiedNumericalTriangle2 N R` vanishes because
`3 * j < 3 * j + 1`. -/
theorem modifiedNumericalTriangle2_diag {R : Type*} [Semiring R] (N : ℕ) (j : Fin (N + 1)) :
    modifiedNumericalTriangle2 N R j j = 0 := by
  rw [modifiedNumericalTriangle2_apply, ite_eq_left le_rfl,
    Nat.choose_eq_zero_of_lt (by omega : j.1 + 2 * j.1 < 3 * j.1 + 1), Nat.cast_zero]

/-- Exact binomial convolution identity underlying the vertical recurrence of `MNT_2`:
for `1 ≤ k ≤ n`, `(n + 2 * k).choose (3 * k + 1) =
  ∑ l ∈ Finset.Icc (k - 1) (n - 1), (n - l + 1).choose 2 * (l + 2 * k - 2).choose (3 * k - 2)`. -/
theorem combinatorial_identity_5_5 (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n + 2 * k).choose (3 * k + 1) =
      ∑ l ∈ Finset.Icc (k - 1) (n - 1),
        (n - l + 1).choose 2 * (l + 2 * k - 2).choose (3 * k - 2) := by
  by_cases h11 : n = 1 ∧ k = 1
  · rcases h11 with ⟨rfl, rfl⟩; decide
  · have h := sum_Icc_choose_add_mul_choose 2 (k - 1) (n - 1) (2 * k - 2) (3 * k - 2) (by omega)
    rw [ite_eq_left (by omega : k - 1 ≤ n - 1),
      show n - 1 + (2 * k - 2) + 2 + 1 = n + 2 * k by omega,
      show 3 * k - 2 + 2 + 1 = 3 * k + 1 by omega] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_Icc] at hl
    rw [show n - 1 - l + 2 = n - l + 1 by omega, show l + (2 * k - 2) = l + 2 * k - 2 by omega]

/-- Vertical recurrence of `modifiedNumericalTriangle2` in positive columns `1 ≤ j ≤ i` with
multiplier sequence `Λ m = (m + 2).choose 2`. -/
theorem modifiedNumericalTriangle2_vert_recurrence {R : Type*} [Semiring R] (N : ℕ)
    (i j : Fin (N + 1)) (hj1 : 1 ≤ j.1) (hji : j ≤ i) :
    modifiedNumericalTriangle2 N R i j =
      ∑ l ∈ Finset.Icc (j.1 - 1) (i.1 - 1),
        (((i.1 - 1 - l + 2).choose 2 : ℕ) : R) *
          if hl : l < N + 1 then
            modifiedNumericalTriangle2 N R ⟨l, hl⟩ ⟨j.1 - 1, by omega⟩
          else 0 := by
  rw [modifiedNumericalTriangle2_apply, ite_eq_left hji,
    combinatorial_identity_5_5 i.1 j.1 hj1 hji, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlj : j.1 - 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hli : l ≤ i.1 - 1 := (Finset.mem_Icc.mp hl).2
  have hlt : l < N + 1 := lt_of_le_of_lt (by omega : l ≤ i.1) i.isLt
  rw [dite_eq_left hlt, modifiedNumericalTriangle2_apply]
  simp only [Fin.le_def]
  rw [ite_eq_left hlj, Nat.cast_mul, show i.1 - 1 - l + 2 = i.1 - l + 1 by omega,
    show l + 2 * (j.1 - 1) = l + 2 * j.1 - 2 by omega,
    show 3 * (j.1 - 1) + 1 = 3 * j.1 - 2 by omega]

/-- Counterexample over `ℤ` showing that `modifiedNumericalTriangle2 1 ℤ` does not equal
`vertRecurrentMatrix 1 (fun m ↦ ((m + 2).choose 2 : ℤ))` because entry `(0, 0)` of `MNT_2` is `0`
whereas entry `(0, 0)` of `vertRecurrentMatrix` is `1`. -/
theorem mnt2_ne_vertRecurrentMatrix :
    modifiedNumericalTriangle2 1 ℤ ≠ vertRecurrentMatrix 1 (fun m ↦ ((m + 2).choose 2 : ℤ)) := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
  simp at h00

/-- Closed-form binomial evaluation of `vertRecurrentEntry (fun m ↦ ((m + 2).choose 2 : R))`:
for `j ≤ i`, entry `(i, j)` equals `((i + 2 * j + 2).choose (3 * j + 2) : R)`, and `0` for
`i < j`. -/
theorem vertRecurrentEntry_choose_two {R : Type*} [Semiring R] (i j : ℕ) :
    vertRecurrentEntry (fun m ↦ (((m + 2).choose 2 : ℕ) : R)) i j =
      if j ≤ i then ((i + 2 * j + 2).choose (3 * j + 2) : R) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ k ih =>
    by_cases hki : k + 1 ≤ i
    · rw [ite_eq_left hki, vertRecurrentEntry_eq_sum_Icc _ (by omega) hki]
      simp only [Nat.add_sub_cancel]
      have h := sum_Icc_choose_add_mul_choose 2 k (i - 1) (2 * k + 2) (3 * k + 2) (by omega)
      rw [ite_eq_left (by omega : k ≤ i - 1),
        show i - 1 + (2 * k + 2) + 2 + 1 = i + 2 * (k + 1) + 2 by omega,
        show 3 * k + 2 + 2 + 1 = 3 * (k + 1) + 2 by omega] at h
      rw [← h, Nat.cast_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [ih l, ite_eq_left (Finset.mem_Icc.mp hl).1, Nat.cast_mul, Nat.add_assoc]
    · rw [ite_eq_right hki, vertRecurrentEntry_eq_zero_of_lt _ (by omega)]

/-- Entry evaluation of `vertRecurrentMatrix N (fun m ↦ ((m + 2).choose 2 : R))`. -/
theorem vertRecurrentMatrix_choose_two_apply {R : Type*} [Semiring R] (N : ℕ)
    (i j : Fin (N + 1)) :
    vertRecurrentMatrix N (fun m ↦ (((m + 2).choose 2 : ℕ) : R)) i j =
      if j ≤ i then ((i.1 + 2 * j.1 + 2).choose (3 * j.1 + 2) : R) else 0 := by
  rw [vertRecurrentMatrix_apply, vertRecurrentEntry_choose_two]
  simp only [Fin.le_def]

/-- Joint integer non-vacuity and intended-domain witness combining an admissible matrix, an
electrical ladder Kirchhoff solution, and a concrete entry of `modifiedNumericalTriangle 3 ℤ`. -/
theorem applications_intended_domain_witness_int :
    (IsAdmissibleMatrix (admissibleFromSeq (fun _ ↦ (1 : ℤ))) ∧
        admissibleFromSeq (fun _ ↦ (1 : ℤ)) 4 1 = 12) ∧
      (IsLadderKCL (2 : ℤ) 3 (ladderSignal (2 * 3) 5) ∧
        ladderSignal (2 * 3 : ℤ) 5 2 = 275) ∧
      modifiedNumericalTriangle 3 ℤ 3 2 = 5 := by
  refine ⟨⟨(isAdmissibleMatrix_admissibleFromSeq (fun _ ↦ (1 : ℤ))).1, by decide⟩,
    ⟨(isLadderKCL_iff_eq_ladderSignal (2 : ℤ) 3 (ladderSignal (2 * 3) 5)).mpr rfl, by decide⟩, ?_⟩
  rw [modifiedNumericalTriangle_apply_choose]
  decide

end SecondModifiedNumericalTriangle

end Papers.arxiv_2206_02758
