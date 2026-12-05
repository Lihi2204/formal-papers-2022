module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Milan Janjić, "Cassini, d'Ocagne, and Vajda
identities for n-step Fibonacci numbers", arXiv:2201.06269 (v1), https://arxiv.org/abs/2201.06269.
Original paper copyright (c) 2022 Milan Janjić, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Recurrence Coefficient Matrices, Minors, and Generalized d'Ocagne Identities

This module formalizes Section 1 (together with the head-row submatrix determinant and sign from
Section 2) of Milan Janjić, *Cassini, d'Ocagne, and Vajda identities for $n$-step Fibonacci
numbers* (`arXiv:2201.06269v1`), under standard Lean axioms.

Given positive integers $n$ and $r$, let $P$ (`Matrix.recurrenceCoefMatrix`) be the
$(n + r - 1) \times r$ banded matrix over a commutative ring $R$ whose $c$-th column consists of
$n$ consecutive entries equal to $1$ starting at row $c$, followed immediately by $-1$ at row
$c + n$, and $0$ elsewhere. Given an $n \times n$ matrix $A$, the $n \times (n + r)$ extended
recurrence block matrix $A_{n+r}$ (`Matrix.recurrenceBlockMatrix`) begins with the $n$ columns of
$A$ and forms each subsequent column as the sum of the preceding $n$ columns. Deleting $r$ columns
$j_1 < \dots < j_r < n + r$ from $A_{n+r}$ yields an order-$n$ minor factoring into the sign
$\mathrm{sgn}(M)$ (`Matrix.minorSign`), the determinant of the $r \times r$ row submatrix
$Q_r(j_1, \dots, j_r)$ (`Matrix.recurrenceSubmatrix`) of $P$, and $\det A$. Specializing to the
last $r$ rows of $P$ defines the determinant $n$-step Fibonacci sequence $F_r^{(n)}$
(`Matrix.janjicDetFib`), establishes its initial powers of two and $n$-step linear recurrence, and
yields the generalized d'Ocagne identity and minor-to-determinant ratio invariance.

## Main declarations

- `Matrix.recurrenceCoefMatrix`, `Matrix.card_ones_col_recurrenceCoefMatrix`: the
  $(n + r - 1) \times r$ recurrence coefficient matrix $P$ and the count of $n$ ones per column.
- `Matrix.recurrenceBlockMatrix`, `Matrix.recurrenceBlockMatrix_apply_add`,
  `Matrix.recurrenceBlockMatrix_eq_mul_one`: the $n \times (n + r)$ extended recurrence matrix
  $A_{n+r}$, its $n$-step column recurrence, and left-multiplicativity $A_{n+r} = A \cdot I_{n+r}$.
- `Matrix.recurrenceSubmatrix`, `Matrix.recurrenceMinor`, `Matrix.complCols`,
  `Matrix.retainedCols`, `Matrix.recurrenceDeletedMinor`, `Matrix.minorSign`,
  `Matrix.minorSign_eq_compl`: row submatrices $Q_r$, order-$n$ minors $M$, complementary column
  embeddings, and equivalence of the deleted-column and retained-column sign formulas.
- `Matrix.recurrenceMinor_retainedCols_eq`, `Matrix.recurrenceDeletedMinor_eq`,
  `Matrix.recurrenceMinor_of_disjoint_eq`: factorization of every order-$n$ recurrence minor
  retaining the final column into $\mathrm{sgn}(M) \cdot \det Q_r \cdot \det A$.
- `Matrix.tailRowEmb`, `Matrix.janjicDetFib`, `Matrix.janjicDetFib_eq_two_pow`,
  `Matrix.janjicDetFib_recurrence`, `Matrix.headRowEmb`,
  `Matrix.det_recurrenceSubmatrix_headRowEmb`, `Matrix.minorSign_headRowEmb`: the $n$-step
  Fibonacci determinant sequence $F_r^{(n)}$ and the lower-triangular head submatrix
  $Q_r(1, \dots, r)$.
- `Matrix.docagneCols`, `Matrix.docagnePaperCols`, `Matrix.generalized_docagne_identity`,
  `Matrix.not_generalized_docagne_paper_col`, `Matrix.recurrenceMinor_div_det_eq`,
  `Matrix.recurrenceMinor_paperCol_div_det_eq`: the generalized d'Ocagne identity, the $n = r = 2$
  counterexample at literal column $r + n - 1$, and invariance of $M / \det A$.

## Source correspondence

- Section 1, matrix $P$ and column-ones remark (lines 29--42 of `arXiv:2201.06269v1`):
  `Matrix.recurrenceCoefMatrix`, `Matrix.card_ones_col_recurrenceCoefMatrix`.
- Section 1, extended block matrix $A_{n+r}$ and equation `\label{r1}` (lines 43--50):
  `Matrix.recurrenceBlockMatrix`, `Matrix.recurrenceBlockMatrix_apply_add`,
  `Matrix.recurrenceBlockMatrix_eq_mul_one`.
- Section 1, minors $M$, submatrices $Q_r$, complementary indices, and $\mathrm{sgn}(M)$
  (lines 51--66): `Matrix.recurrenceSubmatrix`, `Matrix.recurrenceMinor`, `Matrix.complCols`,
  `Matrix.retainedCols`, `Matrix.recurrenceDeletedMinor`, `Matrix.minorSign`,
  `Matrix.minorSign_eq_compl`.
- Section 1, Proposition 1 (`\label{th1}`, equation `\label{ttt}`, lines 67--71):
  `Matrix.recurrenceMinor_retainedCols_eq`, `Matrix.recurrenceDeletedMinor_eq`,
  `Matrix.recurrenceMinor_of_disjoint_eq`.
- Section 1, determinant $n$-step Fibonacci numbers $F_r^{(n)}$ (lines 72--94):
  `Matrix.tailRowEmb`, `Matrix.janjicDetFib`, `Matrix.minorSign_tailRowEmb`,
  `Matrix.janjicDetFib_zero`, `Matrix.janjicDetFib_one`, `Matrix.janjicDetFib_eq_two_pow`,
  `Matrix.janjicDetFib_recurrence`.
- Section 2, head submatrix $Q_r(1, \dots, r)$ determinant and sign (lines 120--123):
  `Matrix.headRowEmb`, `Matrix.det_recurrenceSubmatrix_headRowEmb`, `Matrix.minorSign_headRowEmb`.
- Section 1, Proposition 2 (`\label{pp1}`, lines 95--97) and Proposition 3 (lines 98--104):
  `Matrix.docagneCols`, `Matrix.docagnePaperCols`, `Matrix.generalized_docagne_identity`,
  `Matrix.not_generalized_docagne_paper_col`, `Matrix.recurrenceMinor_div_det_eq`,
  `Matrix.recurrenceMinor_paperCol_div_det_eq`.
-/

public section

namespace Papers.arxiv_2201_06269

namespace Matrix

/-! ### 1. Recurrence coefficient matrix $P$ -/

/-- The $(n + r - 1) \times r$ recurrence coefficient matrix $P$ over `R`, whose $c$-th column has
$1$ in rows $c, c + 1, \dots, c + n - 1$, $-1$ in row $c + n$, and $0$ elsewhere. -/
def recurrenceCoefMatrix (n r : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n + r - 1)) (Fin r) R :=
  Matrix.of fun i c ↦
    if c.1 ≤ i.1 ∧ i.1 < c.1 + n then 1
    else if i.1 = c.1 + n then -1
    else 0

theorem recurrenceCoefMatrix_def (n r : ℕ) (R : Type*) [CommRing R] :
    recurrenceCoefMatrix n r R = Matrix.of fun i c ↦
      if c.1 ≤ i.1 ∧ i.1 < c.1 + n then 1
      else if i.1 = c.1 + n then -1
      else 0 := by
  rfl

@[simp, grind =]
theorem recurrenceCoefMatrix_apply (n r : ℕ) (R : Type*) [CommRing R]
    (i : Fin (n + r - 1)) (c : Fin r) :
    recurrenceCoefMatrix n r R i c =
      if c.1 ≤ i.1 ∧ i.1 < c.1 + n then 1
      else if i.1 = c.1 + n then -1
      else 0 := by
  rfl

theorem recurrenceCoefMatrix_apply_of_mem {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r - 1)} {c : Fin r} (h1 : c.1 ≤ i.1) (h2 : i.1 < c.1 + n) :
    recurrenceCoefMatrix n r R i c = 1 := by
  simp [h1, h2]

theorem recurrenceCoefMatrix_apply_of_eq {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r - 1)} {c : Fin r} (h : i.1 = c.1 + n) :
    recurrenceCoefMatrix n r R i c = -1 := by
  simp [h]

theorem recurrenceCoefMatrix_apply_of_lt {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r - 1)} {c : Fin r} (h : i.1 < c.1) :
    recurrenceCoefMatrix n r R i c = 0 := by
  have h1 : ¬ c.1 ≤ i.1 := not_le_of_gt h
  have h2 : i.1 ≠ c.1 + n := by omega
  simp [h1, h2]

theorem recurrenceCoefMatrix_apply_of_gt {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r - 1)} {c : Fin r} (h : c.1 + n < i.1) :
    recurrenceCoefMatrix n r R i c = 0 := by
  have h1 : ¬ i.1 < c.1 + n := not_lt_of_gt h
  have h2 : i.1 ≠ c.1 + n := ne_of_gt h
  simp [h1, h2]

/-- Mapping `recurrenceCoefMatrix` along any ring homomorphism yields `recurrenceCoefMatrix` over
the target ring. -/
@[simp]
theorem recurrenceCoefMatrix_map (n r : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (recurrenceCoefMatrix n r R).map f = recurrenceCoefMatrix n r S := by
  ext i c
  simp only [Matrix.map_apply, recurrenceCoefMatrix_apply]
  split_ifs <;> simp

/-- Every column of `recurrenceCoefMatrix n r ℤ` (for $n > 0$) contains exactly $n$ entries equal
to $1$. -/
theorem card_ones_col_recurrenceCoefMatrix {n r : ℕ} (hn : 0 < n) (c : Fin r) :
    (Finset.univ.filter fun i : Fin (n + r - 1) ↦
      recurrenceCoefMatrix n r ℤ i c = 1).card = n := by
  rcases n with _ | n'
  · cases hn
  · have hbij :
        (Finset.univ.filter fun i : Fin (n' + 1 + r - 1) ↦
          recurrenceCoefMatrix (n' + 1) r ℤ i c = 1).card =
          (Finset.univ : Finset (Fin (n' + 1))).card := by
      symm
      refine Finset.card_bij
        (fun (m : Fin (n' + 1)) _ ↦ (⟨c.1 + m.1, by omega⟩ : Fin (n' + 1 + r - 1)))
        (fun m _ ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun i hi ↦ ?_)
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, recurrenceCoefMatrix_apply_of_mem ℤ (Nat.le_add_right _ _)
          (Nat.add_lt_add_left m.2 c.1)⟩
      · ext
        have hval : c.1 + m₁.1 = c.1 + m₂.1 := congrArg Fin.val h
        omega
      · rw [Finset.mem_filter, recurrenceCoefMatrix_apply] at hi
        rcases hi with ⟨-, hi⟩
        split_ifs at hi with hmem
        · refine ⟨⟨i.1 - c.1, by omega⟩, Finset.mem_univ _, ?_⟩
          ext; change c.1 + (i.1 - c.1) = i.1; omega
        · norm_num at hi
    rw [hbij, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Extended recurrence block matrix $A_{n+r}$ -/

/-- The $n \times (n + r)$ extended recurrence matrix $A_{n+r}$ whose first $n$ columns agree with
$A$ and whose $(n + j)$-th column is the sum of the preceding $n$ columns $j, \dots, j + n - 1$. -/
def recurrenceBlockMatrix {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin (n + r)) R :=
  match r with
  | 0 => Matrix.of fun row k ↦ A row ⟨k.1, k.2⟩
  | r + 1 =>
    Matrix.of fun row k ↦
      if hk : k.1 < n + r then
        recurrenceBlockMatrix r A row ⟨k.1, hk⟩
      else
        ∑ m : Fin n, recurrenceBlockMatrix r A row ⟨r + m.1, by omega⟩

theorem recurrenceBlockMatrix_def {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    recurrenceBlockMatrix r A =
      match r with
      | 0 => Matrix.of fun row k ↦ A row ⟨k.1, k.2⟩
      | r + 1 =>
        Matrix.of fun row k ↦
          if hk : k.1 < n + r then
            recurrenceBlockMatrix r A row ⟨k.1, hk⟩
          else
            ∑ m : Fin n, recurrenceBlockMatrix r A row ⟨r + m.1, by omega⟩ := by
  cases r <;> rfl

private lemma recurrenceBlockMatrix_prefix {n r₁ r₂ : ℕ} (hle : r₁ ≤ r₂)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (row : Fin n) (k : ℕ) (hk₁ : k < n + r₁) (hk₂ : k < n + r₂) :
    recurrenceBlockMatrix r₂ A row ⟨k, hk₂⟩ = recurrenceBlockMatrix r₁ A row ⟨k, hk₁⟩ := by
  induction r₂ with
  | zero =>
    obtain rfl : r₁ = 0 := Nat.eq_zero_of_le_zero hle
    rfl
  | succ r₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hk_lt : k < n + r₂ := by omega
      calc
        recurrenceBlockMatrix (r₂ + 1) A row ⟨k, hk₂⟩
            = recurrenceBlockMatrix r₂ A row ⟨k, hk_lt⟩ := by
              simp [recurrenceBlockMatrix, hk_lt]
        _ = recurrenceBlockMatrix r₁ A row ⟨k, hk₁⟩ := ih (Nat.lt_succ_iff.mp hlt) hk_lt

@[simp, grind =]
theorem recurrenceBlockMatrix_apply_of_lt {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (row : Fin n) (k : Fin (n + r)) (hk : k.1 < n) :
    recurrenceBlockMatrix r A row k = A row ⟨k.1, hk⟩ :=
  recurrenceBlockMatrix_prefix (Nat.zero_le r) A row k.1 (by omega) k.2

/-- Each extended column $n + j$ of `recurrenceBlockMatrix r A` equals the sum of the $n$ preceding
columns $j, j + 1, \dots, j + n - 1$. -/
theorem recurrenceBlockMatrix_apply_add {n r : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (row : Fin n) (j : Fin r) :
    recurrenceBlockMatrix r A row ⟨n + j.1, by omega⟩ =
      ∑ m : Fin n, recurrenceBlockMatrix r A row ⟨j.1 + m.1, by omega⟩ := by
  rcases n with _ | n'
  · cases hn
  · rw [recurrenceBlockMatrix_prefix j.2 A row (n' + 1 + j.1) (by omega) (by omega)]
    have hstep :
        recurrenceBlockMatrix (j.1 + 1) A row ⟨n' + 1 + j.1, by omega⟩ =
          ∑ m : Fin (n' + 1), recurrenceBlockMatrix j.1 A row ⟨j.1 + m.1, by omega⟩ := by
      simp [recurrenceBlockMatrix]
    rw [hstep]
    exact Finset.sum_congr rfl fun m _ ↦
      (recurrenceBlockMatrix_prefix (le_of_lt j.2) A row (j.1 + m.1) (by omega) (by omega)).symm

/-- Left-multiplication factorization $A_{n+r} = A \cdot I_{n+r}$ of the extended recurrence block
matrix. -/
theorem recurrenceBlockMatrix_eq_mul_one {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) :
    recurrenceBlockMatrix r A = A * recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) := by
  induction r with
  | zero =>
    ext row k
    simp [recurrenceBlockMatrix, Matrix.mul_apply, Matrix.one_apply]
  | succ r ih =>
    ext row k
    by_cases hk : k.1 < n + r
    · have hA :
          recurrenceBlockMatrix (r + 1) A row k = recurrenceBlockMatrix r A row ⟨k.1, hk⟩ := by
        simp [recurrenceBlockMatrix, hk]
      have h1 : ∀ l : Fin n,
          recurrenceBlockMatrix (r + 1) (1 : Matrix (Fin n) (Fin n) R) l k =
            recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) l ⟨k.1, hk⟩ := fun l ↦ by
        simp [recurrenceBlockMatrix, hk]
      rw [hA, ih]
      simp [Matrix.mul_apply, h1]
    · have hA :
          recurrenceBlockMatrix (r + 1) A row k =
            ∑ m : Fin n, recurrenceBlockMatrix r A row ⟨r + m.1, by omega⟩ := by
        simp [recurrenceBlockMatrix, hk]
      rw [hA]
      simp_rw [ih, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      simp [recurrenceBlockMatrix, hk]

/-- Mapping `recurrenceBlockMatrix` along a ring homomorphism commutes with the recurrence
extension. -/
@[simp]
theorem recurrenceBlockMatrix_map {n : ℕ} (r : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (recurrenceBlockMatrix r A).map f = recurrenceBlockMatrix r (A.map f) := by
  induction r with
  | zero =>
    ext row k
    simp [recurrenceBlockMatrix]
  | succ r ih =>
    ext row k
    by_cases hk : k.1 < n + r
    · have h1 :
          recurrenceBlockMatrix (r + 1) A row k = recurrenceBlockMatrix r A row ⟨k.1, hk⟩ := by
        simp [recurrenceBlockMatrix, hk]
      have h2 :
          recurrenceBlockMatrix (r + 1) (A.map f) row k =
            recurrenceBlockMatrix r (A.map f) row ⟨k.1, hk⟩ := by
        simp [recurrenceBlockMatrix, hk]
      simp [Matrix.map_apply, h1, h2, ← ih]
    · have h1 :
          recurrenceBlockMatrix (r + 1) A row k =
            ∑ m : Fin n, recurrenceBlockMatrix r A row ⟨r + m.1, by omega⟩ := by
        simp [recurrenceBlockMatrix, hk]
      have h2 :
          recurrenceBlockMatrix (r + 1) (A.map f) row k =
            ∑ m : Fin n, recurrenceBlockMatrix r (A.map f) row ⟨r + m.1, by omega⟩ := by
        simp [recurrenceBlockMatrix, hk]
      simp [Matrix.map_apply, h1, h2, map_sum, ← ih]

/-! ### 3. Submatrices $Q_r$, minors $M$, complementary columns, and $\mathrm{sgn}(M)$ -/

/-- The $r \times r$ submatrix $Q_r(j_1, \dots, j_r)$ of $P$ lying in rows `j` of
`recurrenceCoefMatrix n r R`. -/
def recurrenceSubmatrix (n r : ℕ) (R : Type*) [CommRing R]
    (j : Fin r → Fin (n + r - 1)) : Matrix (Fin r) (Fin r) R :=
  (recurrenceCoefMatrix n r R).submatrix j id

theorem recurrenceSubmatrix_def (n r : ℕ) (R : Type*) [CommRing R]
    (j : Fin r → Fin (n + r - 1)) :
    recurrenceSubmatrix n r R j = (recurrenceCoefMatrix n r R).submatrix j id := by
  rfl

@[simp, grind =]
theorem recurrenceSubmatrix_apply (n r : ℕ) (R : Type*) [CommRing R]
    (j : Fin r → Fin (n + r - 1)) (a c : Fin r) :
    recurrenceSubmatrix n r R j a c = recurrenceCoefMatrix n r R (j a) c := by
  rfl

/-- Mapping `recurrenceSubmatrix` along a ring homomorphism yields `recurrenceSubmatrix` over the
target ring. -/
@[simp]
theorem recurrenceSubmatrix_map (n r : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (j : Fin r → Fin (n + r - 1)) :
    (recurrenceSubmatrix n r R j).map f = recurrenceSubmatrix n r S j := by
  ext a c
  simpa [recurrenceSubmatrix_apply] using
    congrFun (congrFun (recurrenceCoefMatrix_map n r f) (j a)) c

/-- The order-$n$ minor $M(\text{cols})$ of $A_{n+r}$ formed by the selected columns `cols`. -/
def recurrenceMinor {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (cols : Fin n → Fin (n + r)) : R :=
  ((recurrenceBlockMatrix r A).submatrix id cols).det

theorem recurrenceMinor_def {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (cols : Fin n → Fin (n + r)) :
    recurrenceMinor r A cols = ((recurrenceBlockMatrix r A).submatrix id cols).det := by
  rfl

/-- Factoring `A` out of any order-$n$ minor of `recurrenceBlockMatrix r A`. -/
theorem recurrenceMinor_eq_mul_det {n : ℕ} (r : ℕ) {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (cols : Fin n → Fin (n + r)) :
    recurrenceMinor r A cols =
      recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) cols * A.det := by
  rw [recurrenceMinor_def, recurrenceMinor_def, recurrenceBlockMatrix_eq_mul_one]
  have hsub :
      (A * recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R)).submatrix id cols =
        A * (recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R)).submatrix id cols := by
    ext row c
    simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul, mul_comm]

/-- Mapping an order-$n$ recurrence minor along a ring homomorphism. -/
theorem recurrenceMinor_map {n : ℕ} (r : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) (cols : Fin n → Fin (n + r)) :
    f (recurrenceMinor r A cols) = recurrenceMinor r (A.map f) cols := by
  rw [recurrenceMinor_def, recurrenceMinor_def, f.map_det, RingHom.mapMatrix_apply]
  congr 1
  ext row c
  simpa using congrFun (congrFun (recurrenceBlockMatrix_map r f A) row) (cols c)

/-- The strictly increasing enumeration $(i_1, \dots, i_{n-1})$ of the complement of the image of
`j` inside `Fin (n + r - 1)`. -/
noncomputable def complCols {n r : ℕ} (hn : 0 < n) (j : Fin r ↪o Fin (n + r - 1)) :
    Fin (n - 1) ↪o Fin (n + r - 1) :=
  (Finset.univ \ Finset.univ.map j.toEmbedding).orderEmbOfFin
    (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map, Finset.card_univ,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega)

theorem complCols_def {n r : ℕ} (hn : 0 < n) (j : Fin r ↪o Fin (n + r - 1)) :
    complCols hn j =
      (Finset.univ \ Finset.univ.map j.toEmbedding).orderEmbOfFin
        (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map,
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega) := by
  rfl

/-- An index in `Fin (n + r - 1)` belongs to the range of `complCols hn j` if and only if it does
not belong to the range of `j`. -/
@[grind =]
theorem mem_range_complCols_iff {n r : ℕ} (hn : 0 < n) (j : Fin r ↪o Fin (n + r - 1))
    (x : Fin (n + r - 1)) :
    x ∈ Set.range (complCols hn j) ↔ x ∉ Set.range j := by
  rw [complCols_def, Finset.range_orderEmbOfFin]
  simp [Set.mem_range]

/-- Every value of `complCols hn j` lies outside `Set.range j`. -/
theorem complCols_notMem_range {n r : ℕ} (hn : 0 < n) (j : Fin r ↪o Fin (n + r - 1))
    (k : Fin (n - 1)) : complCols hn j k ∉ Set.range j :=
  (mem_range_complCols_iff hn j _).mp ⟨k, rfl⟩

/-- Uniqueness of `complCols`: any strictly increasing embedding
`i : Fin (n - 1) ↪o Fin (n + r - 1)` whose range is disjoint from `Set.range j` coincides with
`complCols hn j`. -/
theorem complCols_eq_of_disjoint {n r : ℕ} (hn : 0 < n) (j : Fin r ↪o Fin (n + r - 1))
    {i : Fin (n - 1) ↪o Fin (n + r - 1)} (hij : Disjoint (Set.range i) (Set.range j)) :
    complCols hn j = i := by
  symm
  rw [complCols_def]
  refine Finset.orderEmbOfFin_unique' _ fun k ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    true_and]
  intro hmem
  rcases hmem with ⟨c, hcj⟩
  exact Set.disjoint_left.mp hij ⟨k, rfl⟩ ⟨c, hcj⟩

/-- The strictly increasing tuple $(i_1, \dots, i_{n-1}, n + r)$ of $n$ retained columns obtained
after deleting the $r$ columns `j` from the first $n + r - 1$ columns of $A_{n+r}$ and keeping the
final column $n + r$. -/
noncomputable def retainedCols {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) : Fin n ↪o Fin (n + r) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦
      if hk : k.1 < n - 1 then
        ⟨(complCols hn j ⟨k.1, hk⟩).1,
          lt_of_lt_of_le (complCols hn j ⟨k.1, hk⟩).2 (Nat.sub_le (n + r) 1)⟩
      else
        ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_right n hr) Nat.one_pos⟩)
    (fun a b hab ↦ by
      have ha : a.1 < n - 1 := by omega
      simp only [ha, ↓reduceDIte]
      split_ifs with hb
      · rw [Fin.lt_def]
        exact (complCols hn j).strictMono hab
      · rw [Fin.lt_def]
        exact (complCols hn j ⟨a.1, ha⟩).2)

theorem retainedCols_def {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) (k : Fin n) :
    retainedCols hn hr j k =
      if hk : k.1 < n - 1 then
        ⟨(complCols hn j ⟨k.1, hk⟩).1,
          lt_of_lt_of_le (complCols hn j ⟨k.1, hk⟩).2 (Nat.sub_le (n + r) 1)⟩
      else
        ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_right n hr) Nat.one_pos⟩ := by
  rfl

@[simp, grind =]
theorem retainedCols_apply_of_lt {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) {k : Fin n} (hk : k.1 < n - 1) :
    retainedCols hn hr j k =
      ⟨(complCols hn j ⟨k.1, hk⟩).1,
        lt_of_lt_of_le (complCols hn j ⟨k.1, hk⟩).2 (Nat.sub_le (n + r) 1)⟩ := by
  simp [retainedCols_def, hk]

@[simp, grind =]
theorem retainedCols_apply_of_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) {k : Fin n} (hk : k.1 = n - 1) :
    retainedCols hn hr j k = ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_right n hr) Nat.one_pos⟩ := by
  have hnot : ¬ k.1 < n - 1 := by omega
  simp [retainedCols_def, hnot]

/-- The final coordinate of `retainedCols` selects the last column `n + r - 1` of `A_{n+r}`. -/
theorem retainedCols_last {n r : ℕ} (hr : 0 < r) (j : Fin r ↪o Fin (n + 1 + r - 1)) :
    retainedCols (Nat.succ_pos n) hr j (Fin.last n) =
      ⟨n + 1 + r - 1, Nat.sub_lt (Nat.add_pos_right (n + 1) hr) Nat.one_pos⟩ :=
  retainedCols_apply_of_eq (Nat.succ_pos n) hr j rfl

/-- The order-$n$ minor $M(\widehat{j_1}, \dots, \widehat{j_r})$ of $A_{n+r}$ obtained by deleting
the $r$ columns `j` and retaining `(complCols hn j, n + r)`. -/
noncomputable def recurrenceDeletedMinor {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j : Fin r ↪o Fin (n + r - 1)) : R :=
  recurrenceMinor r A (retainedCols hn hr j)

theorem recurrenceDeletedMinor_def {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j : Fin r ↪o Fin (n + r - 1)) :
    recurrenceDeletedMinor hn hr A j = recurrenceMinor r A (retainedCols hn hr j) := by
  rfl

/-- The sign $\mathrm{sgn}(M) = (-1)^{nr + \sum_{k=1}^r j_k + (r-1)r/2}$ associated with the
deleted 1-based column indices `j_k = (j k).1 + 1`. -/
def minorSign (n r : ℕ) (j : Fin r ↪o Fin (n + r - 1)) : ℤ :=
  (-1 : ℤ) ^ (n * r + (∑ k : Fin r, ((j k).1 + 1)) + (r - 1) * r / 2)

theorem minorSign_def (n r : ℕ) (j : Fin r ↪o Fin (n + r - 1)) :
    minorSign n r j = (-1 : ℤ) ^ (n * r + (∑ k : Fin r, ((j k).1 + 1)) + (r - 1) * r / 2) := by
  rfl

private lemma neg_one_pow_eq_of_even_add {a b : ℕ} (h : Even (a + b)) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  obtain ⟨m, hm⟩ := h
  have hprod : (-1 : ℤ) ^ a * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add, hm, ← two_mul, pow_mul]; norm_num
  have hsq : (-1 : ℤ) ^ b * (-1 : ℤ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ a * ((-1 : ℤ) ^ b * (-1 : ℤ) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : ℤ) ^ a * (-1 : ℤ) ^ b) * (-1 : ℤ) ^ b := by ring
    _ = (-1 : ℤ) ^ b := by rw [hprod, one_mul]

private lemma sum_fin_val_add_one (m : ℕ) :
    (∑ k : Fin m, (k.1 + 1)) = m * (m - 1) / 2 + m := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun x ↦ x) m, Finset.sum_range_id]
  simp

private lemma sum_fin_succ_val_add_one (m : ℕ) :
    (∑ k : Fin m, (k.1 + 1)) = m * (m + 1) / 2 := by
  rw [sum_fin_val_add_one]
  rcases m with _ | m'
  · simp
  · have hsub : m' + 1 - 1 = m' := Nat.add_sub_cancel m' 1
    rw [hsub]
    have hev1 : 2 ∣ (m' + 1) * m' := by
      rw [← even_iff_two_dvd, mul_comm]; exact Nat.even_mul_succ_self m'
    have hev2 : 2 ∣ (m' + 1) * (m' + 2) := by
      rw [show m' + 2 = (m' + 1) + 1 by omega, ← even_iff_two_dvd]
      exact Nat.even_mul_succ_self (m' + 1)
    refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2) ?_
    rw [Nat.add_mul, Nat.div_mul_cancel hev1, Nat.div_mul_cancel hev2]
    ring

private lemma tri_add_tri_eq (n r : ℕ) (hn : 0 < n) (hr : 0 < r) :
    (n + r - 1) * (n + r) / 2 = n * (n - 1) / 2 + (r - 1) * r / 2 + n * r := by
  rcases n with _ | n'
  · cases hn
  · rcases r with _ | r'
    · cases hr
    · have h1 : n' + 1 + (r' + 1) - 1 = n' + r' + 1 := by omega
      have h2 : n' + 1 + (r' + 1) = (n' + r' + 1) + 1 := by omega
      have h3 : n' + 1 - 1 = n' := rfl
      have h4 : r' + 1 - 1 = r' := rfl
      rw [h1, h2, h3, h4]
      have hev1 : 2 ∣ (n' + r' + 1) * ((n' + r' + 1) + 1) :=
        even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
      have hev2 : 2 ∣ (n' + 1) * n' := by
        rw [mul_comm]; exact even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
      have hev3 : 2 ∣ r' * (r' + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self _)
      refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2) ?_
      rw [Nat.div_mul_cancel hev1]
      conv_rhs =>
        rw [Nat.add_mul, Nat.add_mul, Nat.div_mul_cancel hev2, Nat.div_mul_cancel hev3]
      ring

/-- Equivalence between the deleted-column formula for `minorSign` and the complementary
retained-column formula $(-1)^{n(n-1)/2 + \sum_{k=1}^{n-1} i_k}$. -/
theorem minorSign_eq_compl {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) :
    minorSign n r j =
      (-1 : ℤ) ^ (n * (n - 1) / 2 + ∑ k : Fin (n - 1), ((complCols hn j k).1 + 1)) := by
  rw [minorSign_def]
  have hpart :
      (Finset.univ.map (complCols hn j).toEmbedding) ∪ (Finset.univ.map j.toEmbedding) =
        (Finset.univ : Finset (Fin (n + r - 1))) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true,
      RelEmbedding.coe_toEmbedding]
    exact Decidable.or_iff_not_imp_right.mpr ((mem_range_complCols_iff hn j x).mpr)
  have hdisj :
      Disjoint (Finset.univ.map (complCols hn j).toEmbedding) (Finset.univ.map j.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding] at hx₁ hx₂
    exact ((mem_range_complCols_iff hn j x).mp hx₁) hx₂
  have hsum_all :
      (∑ k : Fin (n - 1), ((complCols hn j k).1 + 1)) + (∑ c : Fin r, ((j c).1 + 1)) =
        (n + r - 1) * (n + r) / 2 := by
    calc
      (∑ k : Fin (n - 1), ((complCols hn j k).1 + 1)) + (∑ c : Fin r, ((j c).1 + 1))
          = (∑ x ∈ Finset.univ.map (complCols hn j).toEmbedding, (x.1 + 1)) +
              (∑ x ∈ Finset.univ.map j.toEmbedding, (x.1 + 1)) := by
            rw [Finset.sum_map, Finset.sum_map]; rfl
      _ = ∑ x : Fin (n + r - 1), (x.1 + 1) := by rw [← Finset.sum_union hdisj, hpart]
      _ = (n + r - 1) * (n + r - 1 + 1) / 2 := sum_fin_succ_val_add_one (n + r - 1)
      _ = (n + r - 1) * (n + r) / 2 := by rw [Nat.sub_add_cancel (by omega)]
  rw [tri_add_tri_eq n r hn hr] at hsum_all
  exact neg_one_pow_eq_of_even_add ⟨n * r + (r - 1) * r / 2 + n * (n - 1) / 2, by omega⟩

/-! ### 4. Factorization of order-$n$ recurrence minors -/

private def extCoefMatrix (n r : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin (n + r)) (Fin r) R :=
  Matrix.of fun i c ↦
    if c.1 ≤ i.1 ∧ i.1 < c.1 + n then 1
    else if i.1 = c.1 + n then -1
    else 0

private lemma extCoefMatrix_of_mem {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r)} {c : Fin r} (h1 : c.1 ≤ i.1) (h2 : i.1 < c.1 + n) :
    extCoefMatrix n r R i c = 1 := by
  simp [extCoefMatrix, h1, h2]

private lemma extCoefMatrix_of_eq {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r)} {c : Fin r} (h : i.1 = c.1 + n) :
    extCoefMatrix n r R i c = -1 := by
  simp [extCoefMatrix, h]

private lemma extCoefMatrix_of_other {n r : ℕ} (R : Type*) [CommRing R]
    {i : Fin (n + r)} {c : Fin r} (h1 : ¬ (c.1 ≤ i.1 ∧ i.1 < c.1 + n)) (h2 : i.1 ≠ c.1 + n) :
    extCoefMatrix n r R i c = 0 := by
  simp [extCoefMatrix, h1, h2]

private lemma recurrenceBlockMatrix_one_mul_extCoefMatrix {n r : ℕ} (hn : 0 < n)
    (R : Type*) [CommRing R] :
    recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) * extCoefMatrix n r R = 0 := by
  ext row c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  have hc := c.2
  let fEmb : Fin n → Fin (n + r) := fun m ↦ ⟨c.1 + m.1, by omega⟩
  have hfInj : Function.Injective fEmb := fun m₁ m₂ h ↦ by
    ext
    have hv := congrArg Fin.val h
    dsimp [fEmb] at hv
    omega
  let emb : Fin n ↪ Fin (n + r) := ⟨fEmb, hfInj⟩
  let x0 : Fin (n + r) := ⟨n + c.1, by omega⟩
  let s : Finset (Fin (n + r)) := insert x0 (Finset.univ.map emb)
  have hzero : ∀ i : Fin (n + r), i ∉ s →
      recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row i *
        extCoefMatrix n r R i c = 0 := by
    intro i hi
    have hne0 : i.1 ≠ c.1 + n := fun heq ↦ hi <| Finset.mem_insert.mpr <| Or.inl <| by
      ext; dsimp [x0]; omega
    have hnotmem : ¬ (c.1 ≤ i.1 ∧ i.1 < c.1 + n) := fun ⟨h1, h2⟩ ↦
      hi <| Finset.mem_insert.mpr <| Or.inr <| Finset.mem_map.mpr
        ⟨⟨i.1 - c.1, by omega⟩, Finset.mem_univ _, by ext; change c.1 + (i.1 - c.1) = i.1; omega⟩
    rw [extCoefMatrix_of_other R hnotmem hne0, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hzero i hi)]
  have hx0_notMem : x0 ∉ Finset.univ.map emb := by
    rw [Finset.mem_map]
    rintro ⟨m, -, hm⟩
    have hm_lt := m.2
    have hv : c.1 + m.1 = n + c.1 := congrArg Fin.val hm
    omega
  rw [Finset.sum_insert hx0_notMem, Finset.sum_map]
  have hx0_val : extCoefMatrix n r R x0 c = -1 := extCoefMatrix_of_eq R (Nat.add_comm n c.1)
  have hemb_val : ∀ m : Fin n, extCoefMatrix n r R (emb m) c = 1 := fun m ↦
    extCoefMatrix_of_mem R (Nat.le_add_right _ _) (Nat.add_lt_add_left m.2 c.1)
  simp_rw [hx0_val, hemb_val, mul_one, mul_neg, mul_one]
  change -recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row ⟨n + c.1, by omega⟩ +
      ∑ m : Fin n, recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row
        ⟨c.1 + m.1, by omega⟩ = 0
  rw [recurrenceBlockMatrix_apply_add hn (1 : Matrix (Fin n) (Fin n) R) row c]
  exact neg_add_cancel _

private lemma det_extCoefMatrix_bottom (n r : ℕ) (R : Type*) [CommRing R] :
    ((extCoefMatrix n r R).submatrix (Fin.natAdd n) id).det = (-1 : R) ^ r := by
  let B : Matrix (Fin r) (Fin r) R := (extCoefMatrix n r R).submatrix (Fin.natAdd n) id
  have htri : B.IsUpperTriangular := fun a c hca ↦ by
    have hlt : c.1 < a.1 := hca
    exact extCoefMatrix_of_other R (by change ¬ (c.1 ≤ n + a.1 ∧ n + a.1 < c.1 + n); omega)
      (by change n + a.1 ≠ c.1 + n; omega)
  rw [Matrix.det_of_isUpperTriangular htri]
  have hdiag : ∀ c : Fin r, B c c = -1 := fun c ↦ extCoefMatrix_of_eq R (Nat.add_comm n c.1)
  simp [hdiag]

private noncomputable def rowShuffleFun {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) : Fin n ⊕ Fin r → Fin (n + r)
  | Sum.inl k => retainedCols hn hr j k
  | Sum.inr c => ⟨(j c).1, by have := (j c).2; omega⟩

private noncomputable def rowShuffleSumEquiv {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) : Fin n ⊕ Fin r ≃ Fin (n + r) := by
  refine Equiv.ofBijective (rowShuffleFun hn hr j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩)
  rintro (k₁ | c₁) (k₂ | c₂) h
  · exact congrArg Sum.inl ((retainedCols hn hr j).injective h)
  · exfalso
    dsimp [rowShuffleFun] at h
    by_cases hk₁ : k₁.1 < n - 1
    · rw [retainedCols_apply_of_lt hn hr j hk₁] at h
      exact complCols_notMem_range hn j ⟨k₁.1, hk₁⟩ ⟨c₂, Fin.ext (Fin.mk.inj h).symm⟩
    · rw [retainedCols_apply_of_eq hn hr j (by omega)] at h
      have hv := Fin.mk.inj h
      exact absurd (j c₂).2 (by omega)
  · exfalso
    dsimp [rowShuffleFun] at h
    by_cases hk₂ : k₂.1 < n - 1
    · rw [retainedCols_apply_of_lt hn hr j hk₂] at h
      exact complCols_notMem_range hn j ⟨k₂.1, hk₂⟩ ⟨c₁, Fin.ext (Fin.mk.inj h)⟩
    · rw [retainedCols_apply_of_eq hn hr j (by omega)] at h
      have hv := Fin.mk.inj h
      exact absurd (j c₁).2 (by omega)
  · dsimp [rowShuffleFun] at h
    exact congrArg Sum.inr (j.injective (Fin.ext (Fin.mk.inj h)))

private noncomputable def rowShufflePerm {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) : Equiv.Perm (Fin (n + r)) :=
  finSumFinEquiv.symm.trans (rowShuffleSumEquiv hn hr j)

private lemma rowShufflePerm_castAdd {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) (k : Fin n) :
    rowShufflePerm hn hr j (Fin.castAdd r k) = retainedCols hn hr j k := by
  change rowShuffleSumEquiv hn hr j (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl k))) = _
  simp [rowShuffleSumEquiv, rowShuffleFun]

private lemma rowShufflePerm_natAdd {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) (c : Fin r) :
    rowShufflePerm hn hr j (Fin.natAdd n c) = ⟨(j c).1, by have := (j c).2; omega⟩ := by
  change rowShuffleSumEquiv hn hr j (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr c))) = _
  simp [rowShuffleSumEquiv, rowShuffleFun]

private lemma card_complCols_ge_add_val {n' r : ℕ} (j : Fin r ↪o Fin (n' + 1 + r - 1))
    (c : Fin r) :
    (Finset.univ.filter fun a : Fin n' ↦ ¬ complCols (Nat.succ_pos n') j a < j c).card +
      (j c).1 = n' + c.1 := by
  let iEmb := complCols (Nat.succ_pos n') j
  let sLt := Finset.univ.filter fun a : Fin n' ↦ iEmb a < j c
  let sGe := Finset.univ.filter fun a : Fin n' ↦ ¬ iEmb a < j c
  have hsum : sLt.card + sGe.card = n' := by
    simpa [sLt, sGe] using
      Finset.card_filter_add_card_filter_not (fun a : Fin n' ↦ iEmb a < j c) (s := Finset.univ)
  have hIio :
      (sLt.map iEmb.toEmbedding) ∪ ((Finset.Iio c).map j.toEmbedding) = Finset.Iio (j c) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Iio, RelEmbedding.coe_toEmbedding, sLt]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨c', hc', rfl⟩)
      · exact ha
      · exact j.strictMono hc'
    · intro hx
      by_cases hxj : x ∈ Set.range j
      · rcases hxj with ⟨c', rfl⟩
        exact Or.inr ⟨c', j.lt_iff_lt.mp hx, rfl⟩
      · obtain ⟨a, rfl⟩ := (mem_range_complCols_iff (Nat.succ_pos n') j x).mpr hxj
        exact Or.inl ⟨a, hx, rfl⟩
  have hdisj : Disjoint (sLt.map iEmb.toEmbedding) ((Finset.Iio c).map j.toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding] at hx₁ hx₂
    rcases hx₁ with ⟨a, -, rfl⟩
    rcases hx₂ with ⟨c', -, hxc⟩
    exact complCols_notMem_range (Nat.succ_pos n') j a ⟨c', hxc⟩
  have hcard_lt : sLt.card + c.1 = (j c).1 := by
    have hc := congrArg Finset.card hIio
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map, Fin.card_Iio,
      Fin.card_Iio] at hc
    exact hc
  change sGe.card + (j c).1 = n' + c.1
  omega

private lemma neg_one_pow_mul_sign_rowShufflePerm {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (j : Fin r ↪o Fin (n + r - 1)) :
    (-1 : ℤ) ^ r * ((Equiv.Perm.sign (rowShufflePerm hn hr j) : ℤˣ) : ℤ) = minorSign n r j := by
  rcases n with _ | n'
  · cases hn
  · have hn' : 0 < n' + 1 := by omega
    let σ := rowShufflePerm hn' hr j
    have hsign :
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
          ∏ y : Fin (n' + 1 + r), ∏ x ∈ Finset.Iio y, (if σ x < σ y then (1 : ℤ) else -1) := by
      rw [Equiv.Perm.sign_eq_prod_prod_Iio]
      push_cast
      refine Finset.prod_congr rfl fun y _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      split_ifs <;> rfl
    rw [hsign, ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
    have hleft :
        (∏ a : Fin (n' + 1),
          ∏ x ∈ Finset.Iio (finSumFinEquiv (Sum.inl a)),
            (if σ x < σ (finSumFinEquiv (Sum.inl a)) then (1 : ℤ) else -1)) = 1 := by
      refine Finset.prod_eq_one fun a _ ↦ Finset.prod_eq_one fun x hx ↦ ?_
      rw [finSumFinEquiv_apply_left] at hx ⊢
      rw [Finset.mem_Iio, Fin.lt_def] at hx
      have hx_lt : x.1 < n' + 1 := lt_trans hx a.2
      have hx_eq : x = Fin.castAdd r ⟨x.1, hx_lt⟩ := by ext; rfl
      rw [hx_eq]
      have hlt : σ (Fin.castAdd r ⟨x.1, hx_lt⟩) < σ (Fin.castAdd r a) := by
        rw [rowShufflePerm_castAdd, rowShufflePerm_castAdd]
        exact (retainedCols hn' hr j).strictMono hx
      split_ifs; rfl
    rw [hleft, one_mul]
    let invCount : Fin r → ℕ := fun c ↦
      (Finset.univ.filter fun a : Fin n' ↦ ¬ complCols hn' j a < j c).card
    have hright_term : ∀ c : Fin r,
        (∏ x ∈ Finset.Iio (finSumFinEquiv (Sum.inr c)),
          (if σ x < σ (finSumFinEquiv (Sum.inr c)) then (1 : ℤ) else -1)) =
          (-1 : ℤ) ^ (1 + invCount c) := by
      intro c
      rw [finSumFinEquiv_apply_right]
      let sL : Finset (Fin (n' + 1 + r)) := Finset.univ.map (Fin.castAddEmb r)
      let sR : Finset (Fin (n' + 1 + r)) := (Finset.Iio c).map (Fin.natAddEmb (n' + 1))
      have hunion : sL ∪ sR = Finset.Iio (Fin.natAdd (n' + 1) c) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Iio,
          Fin.castAddEmb_apply, Fin.natAddEmb_apply, sL, sR]
        constructor
        · rintro (⟨a, rfl⟩ | ⟨c', hc', rfl⟩)
          · exact Fin.lt_def.mpr (lt_of_lt_of_le a.2 (Nat.le_add_right _ _))
          · exact Fin.lt_def.mpr (Nat.add_lt_add_left hc' _)
        · intro hx
          rw [Fin.lt_def] at hx; dsimp at hx
          by_cases hxn : x.1 < n' + 1
          · exact Or.inl ⟨⟨x.1, hxn⟩, by ext; rfl⟩
          · exact Or.inr ⟨⟨x.1 - (n' + 1), by omega⟩, Fin.lt_def.mpr (by dsimp; omega),
              by ext; dsimp; omega⟩
      have hdisj : Disjoint sL sR := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply,
          Fin.natAddEmb_apply, sL, sR] at hx₁ hx₂
        rcases hx₁ with ⟨a, rfl⟩
        rcases hx₂ with ⟨c', -, hxc⟩
        have hv : c'.1 + (n' + 1) = a.1 := by have h := congrArg Fin.val hxc; dsimp at h; omega
        exact absurd a.2 (by omega)
      rw [← hunion, Finset.prod_union hdisj]
      have hprodR :
          (∏ x ∈ sR, (if σ x < σ (Fin.natAdd (n' + 1) c) then (1 : ℤ) else -1)) = 1 := by
        rw [Finset.prod_map]
        refine Finset.prod_eq_one fun c' hc' ↦ ?_
        simp only [Fin.natAddEmb_apply]
        have hlt : σ (Fin.natAdd (n' + 1) c') < σ (Fin.natAdd (n' + 1) c) := by
          rw [rowShufflePerm_natAdd, rowShufflePerm_natAdd, Fin.lt_def]
          exact j.strictMono (Finset.mem_Iio.mp hc')
        split_ifs; rfl
      rw [hprodR, mul_one, Finset.prod_map, Fin.prod_univ_castSucc]
      have hlast :
          (if σ (Fin.castAddEmb r (Fin.last n')) < σ (Fin.natAdd (n' + 1) c)
            then (1 : ℤ) else -1) = -1 := by
        have hnot : ¬ σ (Fin.castAddEmb r (Fin.last n')) < σ (Fin.natAdd (n' + 1) c) := by
          rw [Fin.castAddEmb_apply, rowShufflePerm_castAdd, rowShufflePerm_natAdd,
            retainedCols_apply_of_eq hn' hr j rfl, Fin.lt_def]
          have hjc := (j c).2; dsimp; omega
        split_ifs; rfl
      have hinit :
          (∏ a : Fin n',
            (if σ (Fin.castAddEmb r a.castSucc) < σ (Fin.natAdd (n' + 1) c)
              then (1 : ℤ) else -1)) = (-1 : ℤ) ^ invCount c := by
        have hcongr : ∀ a : Fin n',
            (if σ (Fin.castAddEmb r a.castSucc) < σ (Fin.natAdd (n' + 1) c)
              then (1 : ℤ) else -1) =
              (if complCols hn' j a < j c then (1 : ℤ) else -1) := by
          intro a
          have ha : a.castSucc.1 < n' + 1 - 1 := a.2
          have hiff :
              σ (Fin.castAddEmb r a.castSucc) < σ (Fin.natAdd (n' + 1) c) ↔
                complCols hn' j a < j c := by
            rw [Fin.castAddEmb_apply, rowShufflePerm_castAdd, rowShufflePerm_natAdd,
              retainedCols_apply_of_lt hn' hr j ha, Fin.lt_def, Fin.lt_def]
            rfl
          exact if_ctx_congr hiff (fun _ ↦ rfl) (fun _ ↦ rfl)
        simp_rw [hcongr]
        rw [Finset.prod_ite]
        simp [invCount]
      rw [hinit, hlast, pow_add, pow_one, mul_comm]
    simp_rw [hright_term]
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, minorSign_def]
    refine neg_one_pow_eq_of_even_add ?_
    have hsum_eq :
        (∑ c : Fin r, (1 + invCount c)) + (∑ c : Fin r, ((j c).1 + 1)) =
          (n' + 1) * r + r + (r - 1) * r / 2 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ c : Fin r, (1 + invCount c) + ((j c).1 + 1) = (n' + 1) + (c.1 + 1) := by
        intro c
        have hc := card_complCols_ge_add_val j c
        dsimp [invCount]
        omega
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, sum_fin_val_add_one r, mul_comm r (r - 1), mul_comm r (n' + 1)]
      omega
    exact ⟨(n' + 1) * r + r + (r - 1) * r / 2, by omega⟩

/-- Every order-$n$ minor of `recurrenceBlockMatrix r A` obtained by deleting the $r$ columns `j`
from the first $n + r - 1$ columns (and retaining the final column $n + r$) equals
$\mathrm{sgn}(M) \cdot \det Q_r(j_1, \dots, j_r) \cdot \det A$. -/
theorem recurrenceMinor_retainedCols_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j : Fin r ↪o Fin (n + r - 1)) :
    recurrenceMinor r A (retainedCols hn hr j) =
      (minorSign n r j : R) * (recurrenceSubmatrix n r R j).det * A.det := by
  rw [recurrenceMinor_eq_mul_det]
  congr 1
  let e := (finSumFinEquiv : Fin n ⊕ Fin r ≃ Fin (n + r))
  let L : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) R :=
    Matrix.fromBlocks 1
      ((recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R)).submatrix id (Fin.natAdd n)) 0 1
  let K : Matrix (Fin (n + r)) (Fin n ⊕ Fin r) R :=
    Matrix.of fun z y ↦
      match y with
      | Sum.inl k => if z = retainedCols hn hr j k then 1 else 0
      | Sum.inr c => extCoefMatrix n r R z c
  let K' : Matrix (Fin n ⊕ Fin r) (Fin n ⊕ Fin r) R := K.submatrix e id
  have hL_det : L.det = 1 := by simp [L, Matrix.det_fromBlocks_zero₂₁]
  have hL_top : ∀ (row : Fin n) (y : Fin n ⊕ Fin r),
      L (Sum.inl row) y = recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row (e y) := by
    intro row y
    rcases y with a | b
    · simp only [L, e, Matrix.fromBlocks_apply₁₁, finSumFinEquiv_apply_left]
      exact (recurrenceBlockMatrix_apply_of_lt r (1 : Matrix (Fin n) (Fin n) R) row
        (Fin.castAdd r a) a.2).symm
    · simp [L, e]
  have hLK' :
      L * K' =
        Matrix.fromBlocks
          ((recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R)).submatrix id
            (retainedCols hn hr j))
          0
          ((L * K').submatrix Sum.inr Sum.inl)
          ((extCoefMatrix n r R).submatrix (Fin.natAdd n) id) := by
    ext x y
    rcases x with row | b <;> rcases y with k | c
    · simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      simp_rw [hL_top row]
      rw [Fintype.sum_equiv e
        (fun y ↦ recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row (e y) *
          K' y (Sum.inl k))
        (fun z ↦ recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row z *
          (if z = retainedCols hn hr j k then 1 else 0))
        (fun y ↦ rfl)]
      simp
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.mul_apply]
      simp_rw [hL_top row]
      rw [Fintype.sum_equiv e
        (fun y ↦ recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row (e y) *
          K' y (Sum.inr c))
        (fun z ↦ recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R) row z *
          extCoefMatrix n r R z c)
        (fun y ↦ rfl)]
      exact congrFun (congrFun (recurrenceBlockMatrix_one_mul_extCoefMatrix hn R) row) c
    · simp
    · simp only [Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, id_eq, Matrix.mul_apply]
      rw [Fintype.sum_sum_type]
      simp [L, K', K, e, Matrix.one_apply]
  have hdet_LK' :
      K'.det = recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) (retainedCols hn hr j) *
        (-1 : R) ^ r := by
    calc
      K'.det = L.det * K'.det := by rw [hL_det, one_mul]
      _ = (L * K').det := (Matrix.det_mul L K').symm
      _ = ((recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) R)).submatrix id
            (retainedCols hn hr j)).det *
            ((extCoefMatrix n r R).submatrix (Fin.natAdd n) id).det := by
            rw [hLK', Matrix.det_fromBlocks_zero₁₂]
      _ = recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) (retainedCols hn hr j) *
            (-1 : R) ^ r := by rw [det_extCoefMatrix_bottom, recurrenceMinor_def]
  let τ := rowShuffleSumEquiv hn hr j
  let σ := rowShufflePerm hn hr j
  have hperm_sub : K'.submatrix (e.symm.permCongr σ) id = K.submatrix τ id := by
    ext x y
    change K (e (e.symm (σ (e x)))) y = K (τ x) y
    have hτ : σ (e x) = τ x := by simp [σ, τ, rowShufflePerm, e]
    rw [e.apply_symm_apply, hτ]
  have htau_blocks :
      K.submatrix τ id =
        Matrix.fromBlocks 1 ((K.submatrix τ id).submatrix Sum.inl Sum.inr)
          0 (recurrenceSubmatrix n r R j) := by
    ext x y
    rcases x with k₁ | c₁ <;> rcases y with k₂ | c₂
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      change (if retainedCols hn hr j k₁ = retainedCols hn hr j k₂ then (1 : R) else 0) = _
      simp [(retainedCols hn hr j).injective.eq_iff]
    · simp
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change (if τ (Sum.inr c₁) = retainedCols hn hr j k₂ then (1 : R) else 0) = 0
      have hne : τ (Sum.inr c₁) ≠ retainedCols hn hr j k₂ := by
        change τ (Sum.inr c₁) ≠ τ (Sum.inl k₂)
        exact fun h ↦ Sum.inr_ne_inl (τ.injective h)
      simp [hne]
    · simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂,
        recurrenceSubmatrix_apply]
      change extCoefMatrix n r R ⟨(j c₁).1, _⟩ c₂ = recurrenceCoefMatrix n r R (j c₁) c₂
      rfl
  have hdet_tau : (K.submatrix τ id).det = (recurrenceSubmatrix n r R j).det := by
    rw [htau_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have hdet_K'_perm :
      K'.det = (Equiv.Perm.sign σ : R) * (recurrenceSubmatrix n r R j).det := by
    have hp := Matrix.det_permute (e.symm.permCongr σ) K'
    rw [hperm_sub, hdet_tau, Equiv.Perm.sign_permCongr] at hp
    have hsq : (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R) = 1 := by norm_cast; simp
    calc
      K'.det = ((Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R)) * K'.det := by
        rw [hsq, one_mul]
      _ = (Equiv.Perm.sign σ : R) * ((Equiv.Perm.sign σ : R) * K'.det) := by ring
      _ = (Equiv.Perm.sign σ : R) * (recurrenceSubmatrix n r R j).det := by rw [← hp]
  have hneg_sq : (-1 : R) ^ r * (-1 : R) ^ r = 1 := by rw [← mul_pow]; simp
  have hsign_R : (-1 : R) ^ r * (Equiv.Perm.sign σ : R) = (minorSign n r j : R) := by
    simpa using congrArg (Int.cast (R := R)) (neg_one_pow_mul_sign_rowShufflePerm hn hr j)
  calc
    recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) (retainedCols hn hr j)
        = recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) (retainedCols hn hr j) *
            ((-1 : R) ^ r * (-1 : R) ^ r) := by rw [hneg_sq, mul_one]
    _ = (recurrenceMinor r (1 : Matrix (Fin n) (Fin n) R) (retainedCols hn hr j) *
            (-1 : R) ^ r) * (-1 : R) ^ r := by ring
    _ = K'.det * (-1 : R) ^ r := by rw [← hdet_LK']
    _ = ((-1 : R) ^ r * (Equiv.Perm.sign σ : R)) * (recurrenceSubmatrix n r R j).det := by
          rw [hdet_K'_perm]; ring
    _ = (minorSign n r j : R) * (recurrenceSubmatrix n r R j).det := by rw [hsign_R]

/-- Factorization of the deleted-column minor `recurrenceDeletedMinor hn hr A j` into
$\mathrm{sgn}(M) \cdot \det Q_r(j_1, \dots, j_r) \cdot \det A$. -/
theorem recurrenceDeletedMinor_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (j : Fin r ↪o Fin (n + r - 1)) :
    recurrenceDeletedMinor hn hr A j =
      (minorSign n r j : R) * (recurrenceSubmatrix n r R j).det * A.det :=
  recurrenceMinor_retainedCols_eq hn hr A j

/-- Explicit-complement form of the recurrence minor factorization: when `i` and `j` are strictly
increasing embeddings with disjoint ranges in `Fin (n + r - 1)` and `cols` lists `i` followed by
the final column `n + r - 1`, the minor `recurrenceMinor r A cols` equals
$\mathrm{sgn}(M) \cdot \det Q_r(j) \cdot \det A$. -/
theorem recurrenceMinor_of_disjoint_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R)
    (i : Fin (n - 1) ↪o Fin (n + r - 1)) (j : Fin r ↪o Fin (n + r - 1))
    (hij : Disjoint (Set.range i) (Set.range j))
    (cols : Fin n → Fin (n + r))
    (hcols_lt : ∀ (k : Fin n) (hk : k.1 < n - 1), (cols k).1 = (i ⟨k.1, hk⟩).1)
    (hcols_last : (cols ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).1 = n + r - 1) :
    recurrenceMinor r A cols =
      (minorSign n r j : R) * (recurrenceSubmatrix n r R j).det * A.det := by
  have hi : complCols hn j = i := complCols_eq_of_disjoint hn j hij
  have hcols : cols = retainedCols hn hr j := by
    funext k
    ext
    by_cases hk : k.1 < n - 1
    · rw [retainedCols_apply_of_lt hn hr j hk, hcols_lt k hk, hi]
    · have hk_eq : k = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
        ext; change k.1 = n - 1; omega
      rw [hk_eq, hcols_last, retainedCols_apply_of_eq hn hr j rfl]
  rw [hcols, recurrenceMinor_retainedCols_eq]

/-! ### 5. Determinant $n$-step Fibonacci sequence $F_r^{(n)}$ and head submatrices -/

/-- Order embedding selecting the last $r$ rows $n - 1, n, \dots, n + r - 2$ (1-based rows
$n, \dots, n + r - 1$) of `recurrenceCoefMatrix n r R`. -/
def tailRowEmb {n r : ℕ} (hn : 0 < n) : Fin r ↪o Fin (n + r - 1) :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨n - 1 + k.1, by omega⟩)
    (fun a b hab ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hab _))

theorem tailRowEmb_def {n r : ℕ} (hn : 0 < n) (k : Fin r) :
    tailRowEmb hn k = ⟨n - 1 + k.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem tailRowEmb_apply_val {n r : ℕ} (hn : 0 < n) (k : Fin r) :
    (tailRowEmb hn k).1 = n - 1 + k.1 := by
  rfl

/-- The determinant $n$-step Fibonacci sequence $F_r^{(n)} = \det Q_r(n, \dots, n + r - 1)$ for
$n > 0$ (and $0$ when $n = 0$). -/
def janjicDetFib (n r : ℕ) : ℤ :=
  if hn : 0 < n then (recurrenceSubmatrix n r ℤ (tailRowEmb hn)).det else 0

theorem janjicDetFib_def (n r : ℕ) :
    janjicDetFib n r =
      if hn : 0 < n then (recurrenceSubmatrix n r ℤ (tailRowEmb hn)).det else 0 := by
  rfl

/-- For $n > 0$, `janjicDetFib n r` equals $\det Q_r(n, \dots, n + r - 1)$. -/
theorem janjicDetFib_of_pos {n : ℕ} (hn : 0 < n) (r : ℕ) :
    janjicDetFib n r = (recurrenceSubmatrix n r ℤ (tailRowEmb hn)).det := by
  simp [janjicDetFib_def, hn]

private lemma complCols_tailRowEmb {n : ℕ} (r : ℕ) (hn : 0 < n) (k : Fin (n - 1)) :
    (complCols hn (tailRowEmb (r := r) hn) k).1 = k.1 := by
  let iInit : Fin (n - 1) ↪o Fin (n + r - 1) :=
    OrderEmbedding.ofStrictMono (fun a ↦ ⟨a.1, by omega⟩) (fun _ _ hab ↦ hab)
  have hdisj : Disjoint (Set.range iInit) (Set.range (tailRowEmb (r := r) hn)) := by
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨c, hxc⟩
    have hv : n - 1 + c.1 = a.1 := congrArg Fin.val hxc
    exact absurd a.2 (by omega)
  rw [complCols_eq_of_disjoint hn (tailRowEmb (r := r) hn) hdisj]
  rfl

/-- Deleting the tail rows `tailRowEmb hn` has positive unit minor sign $\mathrm{sgn}(M) = 1$. -/
theorem minorSign_tailRowEmb {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    minorSign n r (tailRowEmb hn) = 1 := by
  rw [minorSign_eq_compl hn hr (tailRowEmb hn)]
  simp_rw [complCols_tailRowEmb r hn]
  have hsum : (∑ k : Fin (n - 1), (k.1 + 1)) = n * (n - 1) / 2 := by
    rw [sum_fin_succ_val_add_one (n - 1), Nat.sub_add_cancel hn, mul_comm]
  rw [hsum, ← two_mul, pow_mul]
  norm_num

/-- For $n > 0$, the $0$-th determinant $n$-step Fibonacci term equals $1$. -/
@[simp]
theorem janjicDetFib_zero {n : ℕ} (hn : 0 < n) : janjicDetFib n 0 = 1 := by
  rw [janjicDetFib_of_pos hn]; simp

private lemma janjicDetFib_eq_last_entry {n : ℕ} (hn : 0 < n) (r : ℕ) :
    janjicDetFib n r =
      recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) ℤ)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_left hn r) Nat.one_pos⟩ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [janjicDetFib_zero hn]
    have hlt : n + 0 - 1 < n := Nat.sub_lt hn Nat.one_pos
    rw [recurrenceBlockMatrix_apply_of_lt 0 (1 : Matrix (Fin n) (Fin n) ℤ) _ _ hlt]
    have heq : (⟨n + 0 - 1, hlt⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext; change n + 0 - 1 = n - 1; omega
    rw [heq, Matrix.one_apply_eq]
  · have hprop := recurrenceMinor_retainedCols_eq hn hr (1 : Matrix (Fin n) (Fin n) ℤ)
      (tailRowEmb hn)
    rw [minorSign_tailRowEmb hn hr, Matrix.det_one, Int.cast_one, one_mul, mul_one,
      ← janjicDetFib_of_pos hn] at hprop
    rw [← hprop, recurrenceMinor_def]
    let M : Matrix (Fin n) (Fin n) ℤ :=
      (recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) ℤ)).submatrix id
        (retainedCols hn hr (tailRowEmb hn))
    have htri : M.IsUpperTriangular := by
      intro a c hca
      have hc_lt : c.1 < n - 1 := by have ha := a.2; have h : c.1 < a.1 := hca; omega
      have hcol : retainedCols hn hr (tailRowEmb hn) c = ⟨c.1, by omega⟩ := by
        ext
        rw [retainedCols_apply_of_lt hn hr (tailRowEmb hn) hc_lt, complCols_tailRowEmb r hn]
      change recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) ℤ) a
        (retainedCols hn hr (tailRowEmb hn) c) = 0
      rw [hcol, recurrenceBlockMatrix_apply_of_lt r (1 : Matrix (Fin n) (Fin n) ℤ) a _ c.2]
      exact Matrix.one_apply_ne (ne_of_gt hca)
    change M.det = _
    rw [Matrix.det_of_isUpperTriangular htri]
    rcases n with _ | n'
    · cases hn
    · rw [Fin.prod_univ_castSucc]
      have hinit : (∏ a : Fin n', M a.castSucc a.castSucc) = 1 := by
        refine Finset.prod_eq_one fun a _ ↦ ?_
        have ha_lt : a.castSucc.1 < n' + 1 - 1 := a.2
        have hcol :
            retainedCols (Nat.succ_pos n') hr (tailRowEmb (Nat.succ_pos n')) a.castSucc =
              ⟨a.1, by omega⟩ := by
          ext
          rw [retainedCols_apply_of_lt (Nat.succ_pos n') hr (tailRowEmb (Nat.succ_pos n')) ha_lt,
            complCols_tailRowEmb r (Nat.succ_pos n')]
          rfl
        change recurrenceBlockMatrix r (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ)
          a.castSucc
          (retainedCols (Nat.succ_pos n') hr (tailRowEmb (Nat.succ_pos n')) a.castSucc) = 1
        have ha_lt' : (⟨a.1, by omega⟩ : Fin (n' + 1 + r)).1 < n' + 1 :=
          a.2.trans (Nat.lt_succ_self _)
        rw [hcol, recurrenceBlockMatrix_apply_of_lt r _ _ _ ha_lt']
        have heq_a : (⟨a.1, ha_lt'⟩ : Fin (n' + 1)) = a.castSucc := by ext; rfl
        rw [heq_a, Matrix.one_apply_eq]
      rw [hinit, one_mul]
      change recurrenceBlockMatrix r (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ)
        (Fin.last n') (retainedCols (Nat.succ_pos n') hr (tailRowEmb (Nat.succ_pos n'))
          (Fin.last n')) = _
      rw [retainedCols_last hr]
      rfl

/-- For $n > 0$, the first determinant $n$-step Fibonacci number equals $F_1^{(n)} = 1$. -/
@[simp]
theorem janjicDetFib_one {n : ℕ} (hn : 0 < n) : janjicDetFib n 1 = 1 := by
  rw [janjicDetFib_eq_last_entry hn 1]
  rcases n with _ | n'
  · cases hn
  · have hn' : 0 < n' + 1 := by omega
    let rowLast : Fin (n' + 1) := ⟨n' + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hcol :
        (⟨n' + 1 + 1 - 1, Nat.sub_lt (Nat.add_pos_left hn 1) Nat.one_pos⟩ : Fin (n' + 1 + 1)) =
          ⟨n' + 1 + (⟨0, Nat.one_pos⟩ : Fin 1).1, by omega⟩ := by
      ext; rfl
    rw [hcol, recurrenceBlockMatrix_apply_add hn'
      (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ) rowLast ⟨0, Nat.one_pos⟩,
      Fin.sum_univ_castSucc]
    have hinit :
        (∑ m : Fin n',
          recurrenceBlockMatrix 1 (1 : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℤ)
            rowLast ⟨(⟨0, Nat.one_pos⟩ : Fin 1).1 + m.castSucc.1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hm_lt :
          (⟨(⟨0, Nat.one_pos⟩ : Fin 1).1 + m.castSucc.1, by omega⟩ : Fin (n' + 1 + 1)).1 <
            n' + 1 := by
        change 0 + m.1 < n' + 1; omega
      rw [recurrenceBlockMatrix_apply_of_lt 1 _ _ _ hm_lt]
      refine Matrix.one_apply_ne fun h ↦ ?_
      have hv : n' = 0 + m.1 := congrArg Fin.val h
      exact absurd m.2 (by omega)
    have hlast_lt :
        (⟨(⟨0, Nat.one_pos⟩ : Fin 1).1 + (Fin.last n').1, by omega⟩ : Fin (n' + 1 + 1)).1 <
          n' + 1 := by
      change 0 + n' < n' + 1; omega
    rw [hinit, zero_add, recurrenceBlockMatrix_apply_of_lt 1 _ _ _ hlast_lt]
    have heq_last :
        (⟨(⟨(⟨0, Nat.one_pos⟩ : Fin 1).1 + (Fin.last n').1, by omega⟩ : Fin (n' + 1 + 1)).1,
          hlast_lt⟩ : Fin (n' + 1)) = rowLast := by
      ext; change 0 + n' = n' + 1 - 1; omega
    rw [heq_last, Matrix.one_apply_eq]

private lemma one_add_sum_two_pow (d : ℕ) :
    (1 : ℤ) + ∑ s ∈ Finset.range d, (2 : ℤ) ^ s = 2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ]; ring

/-- For $1 \le r \le n$ with $n > 0$, the determinant $n$-step Fibonacci number equals
$F_r^{(n)} = 2^{r - 1}$. -/
theorem janjicDetFib_eq_two_pow {n r : ℕ} (hn : 0 < n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    janjicDetFib n r = 2 ^ (r - 1) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases eq_or_lt_of_le hr1 with rfl | hr_gt1
    · simp [janjicDetFib_one hn]
    · rw [janjicDetFib_eq_last_entry hn r]
      have hcol :
          (⟨n + r - 1, Nat.sub_lt (Nat.add_pos_left hn r) Nat.one_pos⟩ : Fin (n + r)) =
            ⟨n + (⟨r - 1, by omega⟩ : Fin r).1, by omega⟩ := by
        ext; change n + r - 1 = n + (r - 1); omega
      rw [hcol, recurrenceBlockMatrix_apply_add hn (1 : Matrix (Fin n) (Fin n) ℤ)
        ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨r - 1, by omega⟩]
      have hterm : ∀ m : Fin n,
          recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) ℤ)
            ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
            ⟨(⟨r - 1, by omega⟩ : Fin r).1 + m.1, by omega⟩ =
            if m.1 < n - r then 0
            else if m.1 = n - r then 1
            else 2 ^ (r - 1 + m.1 - n) := by
        intro m
        have hm_bound := m.2
        split_ifs with hlt heq
        · have hlt_n :
              (⟨(⟨r - 1, by omega⟩ : Fin r).1 + m.1, by omega⟩ : Fin (n + r)).1 < n := by
            change r - 1 + m.1 < n; omega
          rw [recurrenceBlockMatrix_apply_of_lt r _ _ _ hlt_n]
          refine Matrix.one_apply_ne fun h ↦ ?_
          have hv : n - 1 = r - 1 + m.1 := congrArg Fin.val h
          omega
        · have hlt_n :
              (⟨(⟨r - 1, by omega⟩ : Fin r).1 + m.1, by omega⟩ : Fin (n + r)).1 < n := by
            change r - 1 + m.1 < n; omega
          rw [recurrenceBlockMatrix_apply_of_lt r _ _ _ hlt_n]
          have heqf :
              (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n) = ⟨r - 1 + m.1, hlt_n⟩ := by
            ext; change n - 1 = r - 1 + m.1; omega
          rw [← heqf, Matrix.one_apply_eq]
        · let s := r + m.1 - n
          have hs_lt : s < r := by omega
          have hs1 : 1 ≤ s := by omega
          have hsn : s ≤ n := le_trans (le_of_lt hs_lt) hrn
          have hpre :
              recurrenceBlockMatrix r (1 : Matrix (Fin n) (Fin n) ℤ)
                ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
                ⟨(⟨r - 1, by omega⟩ : Fin r).1 + m.1, by omega⟩ =
                recurrenceBlockMatrix s (1 : Matrix (Fin n) (Fin n) ℤ)
                  ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n + s - 1, by omega⟩ := by
            refine (recurrenceBlockMatrix_prefix (le_of_lt hs_lt) _ _ (r - 1 + m.1)
              (by omega) (by omega)).trans ?_
            congr 1; ext; change r - 1 + m.1 = n + s - 1; omega
          rw [hpre, ← janjicDetFib_eq_last_entry hn s, ih s hs_lt hs1 hsn]
          congr 1; omega
      simp_rw [hterm]
      rw [Fin.sum_univ_eq_sum_range
        (fun m ↦ if m < n - r then (0 : ℤ) else if m = n - r then 1 else 2 ^ (r - 1 + m - n)) n]
      nth_rw 1 [show n = (n - r) + r by omega]
      rw [Finset.sum_range_add]
      have hzero :
          (∑ x ∈ Finset.range (n - r),
            (if x < n - r then (0 : ℤ) else if x = n - r then 1 else 2 ^ (r - 1 + x - n))) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hx' : x < n - r := Finset.mem_range.mp hx
        simp [hx']
      rw [hzero, zero_add]
      nth_rw 1 [show r = 1 + (r - 1) by omega]
      rw [Finset.sum_range_add]
      simp only [Finset.range_one, Finset.sum_singleton, add_zero, lt_self_iff_false, ↓reduceIte]
      have htail :
          (∑ x ∈ Finset.range (r - 1),
            (if n - r + (1 + x) < n - r then (0 : ℤ)
              else if n - r + (1 + x) = n - r then 1
              else 2 ^ (r - 1 + (n - r + (1 + x)) - n))) =
            ∑ x ∈ Finset.range (r - 1), (2 : ℤ) ^ x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have h1 : ¬ n - r + (1 + x) < n - r := by omega
        have h3 : r - 1 + (n - r + (1 + x)) - n = x := by omega
        simp [h1, h3]
      rw [htail, one_add_sum_two_pow (r - 1)]

/-- For $r > n > 0$, the determinant $n$-step Fibonacci sequence satisfies the $n$-step linear
recurrence $F_r^{(n)} = \sum_{k=0}^{n-1} F_{r - 1 - k}^{(n)}$. -/
theorem janjicDetFib_recurrence {n r : ℕ} (hn : 0 < n) (hr : n < r) :
    janjicDetFib n r = ∑ k : Fin n, janjicDetFib n (r - 1 - k.1) := by
  rw [janjicDetFib_eq_last_entry hn r]
  have hcol :
      (⟨n + r - 1, Nat.sub_lt (Nat.add_pos_left hn r) Nat.one_pos⟩ : Fin (n + r)) =
        ⟨n + (⟨r - 1, by omega⟩ : Fin r).1, by omega⟩ := by
    ext; change n + r - 1 = n + (r - 1); omega
  rw [hcol, recurrenceBlockMatrix_apply_add hn (1 : Matrix (Fin n) (Fin n) ℤ)
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨r - 1, by omega⟩, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let s := r - 1 - k.1
  have hk_lt := k.2
  have hs_le : s ≤ r := by omega
  have hidx : r - 1 + (Fin.revPerm k).1 = n + s - 1 := by
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  rw [janjicDetFib_eq_last_entry hn s]
  refine Eq.trans ?_ (recurrenceBlockMatrix_prefix hs_le (1 : Matrix (Fin n) (Fin n) ℤ)
    ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (n + s - 1) (by omega) (by omega))
  congr 1; ext; exact hidx

/-- Order embedding selecting the first $r$ rows $0, 1, \dots, r - 1$ (1-based rows $1, \dots, r$)
of `recurrenceCoefMatrix n r R`. -/
def headRowEmb {n r : ℕ} (hn : 0 < n) : Fin r ↪o Fin (n + r - 1) :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨k.1, by omega⟩) (fun _ _ hab ↦ hab)

theorem headRowEmb_def {n r : ℕ} (hn : 0 < n) (k : Fin r) :
    headRowEmb hn k = ⟨k.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem headRowEmb_apply_val {n r : ℕ} (hn : 0 < n) (k : Fin r) :
    (headRowEmb hn k).1 = k.1 := by
  rfl

/-- The submatrix $Q_r(1, \dots, r)$ formed by the first $r$ rows of $P$ is lower triangular with
$1$ on the main diagonal, so its determinant equals $1$. -/
theorem det_recurrenceSubmatrix_headRowEmb {n r : ℕ} (hn : 0 < n) (R : Type*) [CommRing R] :
    (recurrenceSubmatrix n r R (headRowEmb hn)).det = 1 := by
  let Q := recurrenceSubmatrix n r R (headRowEmb hn)
  have hlow : Q.IsLowerTriangular := fun a c hac ↦ recurrenceCoefMatrix_apply_of_lt R hac
  rw [Matrix.det_of_isLowerTriangular Q hlow]
  exact Finset.prod_eq_one fun c _ ↦ recurrenceCoefMatrix_apply_of_mem R le_rfl (by simp [hn])

/-- Deleting the first $r$ columns `headRowEmb hn` yields minor sign
$\mathrm{sgn}(M) = (-1)^{(n - 1)r}$. -/
theorem minorSign_headRowEmb {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    minorSign n r (headRowEmb hn) = (-1 : ℤ) ^ ((n - 1) * r) := by
  rcases n with _ | n'
  · cases hn
  · rcases r with _ | r'
    · cases hr
    · rw [minorSign_def]
      simp only [headRowEmb_apply_val, sum_fin_val_add_one]
      have hsub1 : n' + 1 - 1 = n' := rfl
      have hsub2 : r' + 1 - 1 = r' := rfl
      rw [hsub1, hsub2, mul_comm (r' + 1) r']
      exact neg_one_pow_eq_of_even_add ⟨n' * (r' + 1) + (r' + 1) + r' * (r' + 1) / 2, by ring⟩

/-! ### 6. Generalized d'Ocagne identity, counterexample, and determinant-ratio invariance -/

/-- The $n$-tuple of retained columns $(1, \dots, n - 1, r + n)$ (in 0-based indices,
$(0, \dots, n - 2, n + r - 1)$) for the generalized d'Ocagne identity. -/
def docagneCols (n r : ℕ) (hn : 0 < n) (hr : 0 < r) : Fin n → Fin (n + r) :=
  fun k ↦
    if k.1 < n - 1 then
      ⟨k.1, lt_trans k.2 (Nat.lt_add_of_pos_right hr)⟩
    else
      ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_left hn r) Nat.one_pos⟩

theorem docagneCols_def (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (k : Fin n) :
    docagneCols n r hn hr k =
      if k.1 < n - 1 then
        ⟨k.1, lt_trans k.2 (Nat.lt_add_of_pos_right hr)⟩
      else
        ⟨n + r - 1, Nat.sub_lt (Nat.add_pos_left hn r) Nat.one_pos⟩ := by
  rfl

@[simp, grind =]
theorem docagneCols_apply_val (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (k : Fin n) :
    (docagneCols n r hn hr k).1 = if k.1 < n - 1 then k.1 else n + r - 1 := by
  rw [docagneCols_def]
  split_ifs <;> rfl

/-- The $n$-tuple of columns $(0, \dots, n - 2, n + r - 2)$ (in 1-based indexing,
$(1, \dots, n - 1, r + n - 1)$), selecting the penultimate column of $A_{n+r}$ in place of the
final column $r + n$. -/
def docagnePaperCols (n r : ℕ) (hn : 0 < n) (hr : 0 < r) : Fin n → Fin (n + r) :=
  fun k ↦
    if k.1 < n - 1 then
      ⟨k.1, lt_trans k.2 (Nat.lt_add_of_pos_right hr)⟩
    else
      ⟨n + r - 2, Nat.sub_lt (Nat.add_pos_left hn r) (by decide)⟩

theorem docagnePaperCols_def (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (k : Fin n) :
    docagnePaperCols n r hn hr k =
      if k.1 < n - 1 then
        ⟨k.1, lt_trans k.2 (Nat.lt_add_of_pos_right hr)⟩
      else
        ⟨n + r - 2, Nat.sub_lt (Nat.add_pos_left hn r) (by decide)⟩ := by
  rfl

@[simp, grind =]
theorem docagnePaperCols_apply_val (n r : ℕ) (hn : 0 < n) (hr : 0 < r) (k : Fin n) :
    (docagnePaperCols n r hn hr k).1 = if k.1 < n - 1 then k.1 else n + r - 2 := by
  rw [docagnePaperCols_def]
  split_ifs <;> rfl

/-- Generalized d'Ocagne identity: for $n > 0$ and $r > 0$, the order-$n$ minor of $A_{n+r}$ on
columns `docagneCols n r hn hr` (1-based columns $1, \dots, n - 1, r + n$) equals
$F_r^{(n)} \cdot \det A$. -/
theorem generalized_docagne_identity {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) :
    recurrenceMinor r A (docagneCols n r hn hr) = (janjicDetFib n r : R) * A.det := by
  have hcols : docagneCols n r hn hr = retainedCols hn hr (tailRowEmb hn) := by
    funext k
    ext
    by_cases hk : k.1 < n - 1
    · rw [docagneCols_apply_val, retainedCols_apply_of_lt hn hr (tailRowEmb hn) hk,
        complCols_tailRowEmb r hn]
      simp [hk]
    · have hk_eq : k.1 = n - 1 := by omega
      rw [docagneCols_apply_val, retainedCols_apply_of_eq hn hr (tailRowEmb hn) hk_eq]
      simp [hk]
  rw [hcols, recurrenceMinor_retainedCols_eq hn hr A (tailRowEmb hn), minorSign_tailRowEmb hn hr,
    Int.cast_one, one_mul]
  congr 1
  rw [janjicDetFib_of_pos hn]
  change (recurrenceSubmatrix n r R (tailRowEmb hn)).det =
    (Int.castRingHom R) (recurrenceSubmatrix n r ℤ (tailRowEmb hn)).det
  rw [(Int.castRingHom R).map_det, RingHom.mapMatrix_apply, recurrenceSubmatrix_map]

/-- Counterexample showing that at $n = 2$, $r = 2$, and $A = I_2$, the literal 1-based column
selection $(1, \dots, n - 1, r + n - 1)$ (`docagnePaperCols`) gives $1$ rather than
$F_2^{(2)} \cdot \det I_2 = 2$. -/
theorem not_generalized_docagne_paper_col :
    recurrenceMinor 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) (docagnePaperCols 2 2 (by omega) (by omega)) ≠
      janjicDetFib 2 2 * (1 : Matrix (Fin 2) (Fin 2) ℤ).det := by
  have hrhs : janjicDetFib 2 2 * (1 : Matrix (Fin 2) (Fin 2) ℤ).det = 2 := by
    rw [janjicDetFib_eq_two_pow (by omega) (by omega) (by omega), Matrix.det_one]
    norm_num
  have hlhs :
      recurrenceMinor 2 (1 : Matrix (Fin 2) (Fin 2) ℤ)
        (docagnePaperCols 2 2 (by omega) (by omega)) = 1 := by
    rw [recurrenceMinor_def, Matrix.det_fin_two]
    have hcol0 : docagnePaperCols 2 2 (by omega) (by omega) 0 = 0 := by decide
    have hcol1 : docagnePaperCols 2 2 (by omega) (by omega) 1 = ⟨2 + 0, by omega⟩ := by decide
    simp only [Matrix.submatrix_apply, id_eq, hcol0, hcol1]
    have h00 : recurrenceBlockMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
      rw [recurrenceBlockMatrix_apply_of_lt 2 _ 0 0 (by decide)]; rfl
    have h10 : recurrenceBlockMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [recurrenceBlockMatrix_apply_of_lt 2 _ 1 0 (by decide)]; rfl
    have h12 :
        recurrenceBlockMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 ⟨2 + 0, by omega⟩ = 1 := by
      have hadd := recurrenceBlockMatrix_apply_add (r := 2) (by omega)
        (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 ⟨0, by omega⟩
      rw [Fin.sum_univ_two] at hadd
      have he0 :
          recurrenceBlockMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) 1
            ⟨(⟨0, by omega⟩ : Fin 2).1 + (0 : Fin 2).1, by omega⟩ = 0 := by
        rw [recurrenceBlockMatrix_apply_of_lt 2 _ 1 _ (by decide)]; rfl
      have he1 :
          recurrenceBlockMatrix 2 (1 : Matrix (Fin 2) (Fin 2) ℤ) 1
            ⟨(⟨0, by omega⟩ : Fin 2).1 + (1 : Fin 2).1, by omega⟩ = 1 := by
        rw [recurrenceBlockMatrix_apply_of_lt 2 _ 1 _ (by decide)]; rfl
      rw [he0, he1] at hadd
      simpa using hadd
    rw [h00, h10, h12]
    ring
  rw [hlhs, hrhs]
  omega

/-- Ratio invariance for invertible matrices $A, B$ over a field $K$: the ratio
`recurrenceMinor r A (docagneCols n r hn hr) / A.det` is independent of $A$. -/
theorem recurrenceMinor_div_det_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    recurrenceMinor r A (docagneCols n r hn hr) / A.det =
      recurrenceMinor r B (docagneCols n r hn hr) / B.det := by
  rw [recurrenceMinor_eq_mul_det r A, recurrenceMinor_eq_mul_det r B,
    mul_div_cancel_right₀ _ hA, mul_div_cancel_right₀ _ hB]

/-- Ratio invariance for invertible matrices $A, B$ over a field $K$ at the literal printed column
tuple `docagnePaperCols n r hn hr`. -/
theorem recurrenceMinor_paperCol_div_det_eq {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    {K : Type*} [Field K] (A B : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    recurrenceMinor r A (docagnePaperCols n r hn hr) / A.det =
      recurrenceMinor r B (docagnePaperCols n r hn hr) / B.det := by
  rw [recurrenceMinor_eq_mul_det r A, recurrenceMinor_eq_mul_det r B,
    mul_div_cancel_right₀ _ hA, mul_div_cancel_right₀ _ hB]

end Matrix

end Papers.arxiv_2201_06269

end
