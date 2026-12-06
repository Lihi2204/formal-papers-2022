module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cian O'Brien, "Weighted Projections of
   Alternating Sign Matrices: Latin-Like Squares and the ASM Polytope", arXiv:2212.11676v2,
   https://arxiv.org/abs/2212.11676, DOI: https://doi.org/10.37236/11741. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.AlternatingSignMatrix.MonotoneTriangle
public import PaperLib.Combinatorics.GaleRyser.Basic
public import PaperLib.Combinatorics.LatinSquare.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Weighted Projections of ASMs and ASHLs

This module formalizes the foundational objects from Sections 1 and 2 of Cian O'Brien,
*Weighted projections of alternating sign matrices: Latin-like squares and the ASM polytope*
(`arXiv:2212.11676v2`):

* `n × n × n` hypermatrices, their row, column, and vertical lines, horizontal planes `P_k(A)`,
  **alternating sign hypermatrices (ASHMs)**, and **alternating sign hypermatrix Latin-like
  squares (ASHLs)** `L(A) = ∑_{k=1}^n k P_k(A)`, together with the decomposition of any `n × n`
  Latin square on `{1, ..., n}` into mutually orthogonal permutation matrices.
* The staircase weight vector `z_n = (n, n - 1, ..., 2, 1)` (`staircaseVec`), the **weighted
  projection** `v(A) = z_n^T A` (`weightedProjection`, `asmWeightedProjection`), the **partial sum
  matrix** `p(A)` (`partialSumMatrix`), and the identity equating `v(A)_j` with both the `j`-th
  column sum of `p(A)` and the number of occurrences of `j + 1` in the monotone triangle of `A`.
* **Row-increasing triangles** (`RowIncreasingTriangle`), their entry-occurrence counts, and their
  canonical bijection with `(0, 1)`-matrices having row-sum vector `(1, 2, ..., n)`.
* Brualdi and Dahl's majorization bound (`asmWeightedProjection_natMajorizedBy`): the weighted
  projection of every `n × n` alternating sign matrix has positive entries and is majorized by
  `z_n = (n, n - 1, ..., 2, 1)`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11676.latinPermMatrix`, `Papers.arxiv_2212_11676.latinSquare_eq_sum_perm`,
  `Papers.arxiv_2212_11676.exampleLatin3_decomp`:
  decomposition `L = ∑_{k=1}^n k P_k` of a Latin square into mutually orthogonal permutation
  matrices and the Section 1 `3 × 3` worked example (Section 1, lines 87–110).
* `Papers.arxiv_2212_11676.IsASHM`, `Papers.arxiv_2212_11676.ASHM`,
  `Papers.arxiv_2212_11676.ashlOfASHM`, `Papers.arxiv_2212_11676.IsASHL`: alternating sign
  hypermatrices and their Latin-like squares `L(A)` (Section 1, lines 113–219).
* `Papers.arxiv_2212_11676.staircaseVec`, `Papers.arxiv_2212_11676.weightedProjection`,
  `Papers.arxiv_2212_11676.asmWeightedProjection`, `Papers.arxiv_2212_11676.partialSumMatrix`:
  weighted projection `v(A) = z_n^T A` and `{0, 1}` partial sum matrix `p(A)` (Section 2,
  Definition at line 233 and lines 248–274).
* `Papers.arxiv_2212_11676.MonotoneTriangleHasEntriesInOneToN`,
  `Papers.arxiv_2212_11676.MonotoneTriangleStd`,
  `Papers.arxiv_2212_11676.monotoneEntryCount`, `Papers.arxiv_2212_11676.RowIncreasingTriangle`,
  `Papers.arxiv_2212_11676.rowIncreasingEquivZeroOne`: standard `{1, ..., n}`-valued monotone
  triangles, entry-occurrence counts, and row-increasing triangles (Section 2, Definition at line
  246 and lines 286–317).
* `Papers.arxiv_2212_11676.asmWeightedProjection_natMajorizedBy`: Brualdi–Dahl majorization bound
  `v(A) ⪯ z_n` for `n × n` alternating sign matrices (Section 2, line 473).

## Source correspondence

* Section 1 (`main.tex`, lines 85–219): Latin square permutation
  decomposition, `exampleLatin3`, `exampleLatin3_decomp`, `IsASHM`, `ASHM`, `ashlOfASHM`, `IsASHL`.
* Section 2, Definition at line 233 (`main.tex`, lines 233–244): `staircaseVec`,
  `weightedProjection`, `asmWeightedProjection`, `ashl_row_eq_weightedProjection`,
  `ashl_col_eq_weightedProjection`.
* Section 2, Definition at line 246 and lines 248–274 (`main.tex`): `MonotoneTriangleStd`,
  `partialSumMatrix`, `weightedProjection_eq_colSum_partialSumMatrix`,
  `asmWeightedProjection_eq_monotoneEntryCount`.
* Section 2, Definition at lines 277–279 and lines 286–317 (`main.tex`): majorization bridges to
  `Matrix.NatMajorizedBy` and `TauCeti.MajorizedBy`, `RowIncreasingTriangle`,
  `rowIncreasingEquivZeroOne`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Sections 2, 3, and 4 notes).
-/

public section

namespace Papers.arxiv_2212_11676

open Finset Matrix

/-! ### 1. Latin Squares and Mutually Orthogonal Permutation Matrices -/

/-- Given a Latin square `L : LatinSquare (Fin n)` (representing `1`-indexed symbols
`(L i j : ℤ) + 1 ∈ {1, ..., n}`), its `k`-th indicator matrix `P_k` has `(i, j)`-entry `1` if
`L i j = k` and `0` otherwise. -/
def latinPermMatrix {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if L i j = k then 1 else 0

lemma latinPermMatrix_def {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    latinPermMatrix L k = Matrix.of fun i j ↦ if L i j = k then 1 else 0 := by rfl

@[simp]
lemma latinPermMatrix_apply {n : ℕ} (L : LatinSquare (Fin n)) (k i j : Fin n) :
    latinPermMatrix L k i j = if L i j = k then 1 else 0 := by rfl

/-- The permutation `σ_k : Equiv.Perm (Fin n)` sending row `i` to the unique column `j` where
`L i j = k`. -/
noncomputable def latinPerm {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) : Equiv.Perm (Fin n) where
  toFun i := L.ldiv i k
  invFun j := L.rdiv k j
  left_inv i := L.rdiv_eq_iff.mpr (L.apply_ldiv i k)
  right_inv j := L.ldiv_eq_iff.mpr (L.apply_rdiv k j)

@[simp]
lemma latinPerm_apply {n : ℕ} (L : LatinSquare (Fin n)) (k i : Fin n) :
    latinPerm L k i = L.ldiv i k := by rfl

/-- Each slice `P_k` of a `LatinSquare (Fin n)` is the permutation matrix
`(latinPerm L k).permMatrix ℤ`. -/
theorem latinPermMatrix_eq_permMatrix {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    latinPermMatrix L k = (latinPerm L k).permMatrix ℤ := by
  ext i j
  rw [latinPermMatrix_apply]
  change (if L i j = k then (1 : ℤ) else 0) = (latinPerm L k).toPEquiv.toMatrix i j
  rw [PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, latinPerm_apply]
  by_cases h : L.ldiv i k = j
  · subst h
    simp [L.apply_ldiv]
  · have hne : L i j ≠ k := fun heq ↦ h ((L.ldiv_eq_iff).mpr heq)
    have hji : j ≠ L.ldiv i k := Ne.symm h
    simp [hne, hji]

/-- Every slice `P_k` of a Latin square is an alternating sign matrix. -/
theorem isAlternatingSign_latinPermMatrix {n : ℕ} (L : LatinSquare (Fin n)) (k : Fin n) :
    (latinPermMatrix L k).IsAlternatingSign := by
  rw [latinPermMatrix_eq_permMatrix]
  exact Matrix.isAlternatingSign_permMatrix _

/-- Two distinct permutation-matrix slices `P_{k₁}` and `P_{k₂}` (`k₁ ≠ k₂`) of a Latin square have
disjoint supports (`P_{k₁} i j * P_{k₂} i j = 0` at every position `(i, j)`). -/
theorem latinPermMatrix_disjoint {n : ℕ} (L : LatinSquare (Fin n)) {k₁ k₂ : Fin n}
    (hne : k₁ ≠ k₂) (i j : Fin n) :
    latinPermMatrix L k₁ i j * latinPermMatrix L k₂ i j = 0 := by
  simp only [latinPermMatrix_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hne
  · simp
  · simp
  · simp

/-- Decomposition of an `n × n` Latin square with `{1, ..., n}`-valued matrix
`i, j ↦ (L i j : ℤ) + 1` as `∑_{k : Fin n} (k + 1) • P_k`. -/
theorem latinSquare_eq_sum_perm {n : ℕ} (L : LatinSquare (Fin n)) :
    (Matrix.of fun i j : Fin n ↦ (L i j : ℤ) + 1) =
      ∑ k : Fin n, ((k : ℤ) + 1) • latinPermMatrix L k := by
  ext i j
  rw [Matrix.of_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, latinPermMatrix_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Section 1 `3 × 3` Latin square example `[[1, 2, 3], [2, 3, 1], [3, 1, 2]]`
(`main.tex`, lines 93–109). -/
def exampleLatin3 : LatinSquare (Fin 3) :=
  LatinSquare.add (Fin 3)

lemma exampleLatin3_def : exampleLatin3 = LatinSquare.add (Fin 3) := by rfl

/-- Explicit permutation-matrix decomposition `L = 1 P_1 + 2 P_2 + 3 P_3` for `exampleLatin3`
(`main.tex`, lines 93–109). -/
theorem exampleLatin3_decomp :
    (Matrix.of fun i j : Fin 3 ↦ (exampleLatin3 i j : ℤ) + 1) =
      Matrix.of ![![1, 2, 3], ![2, 3, 1], ![3, 1, 2]] ∧
    latinPermMatrix exampleLatin3 0 = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] ∧
    latinPermMatrix exampleLatin3 1 = Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]] ∧
    latinPermMatrix exampleLatin3 2 = Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] ∧
    Matrix.of ![![1, 2, 3], ![2, 3, 1], ![3, 1, 2]] =
      (1 : ℤ) • latinPermMatrix exampleLatin3 0 +
      (2 : ℤ) • latinPermMatrix exampleLatin3 1 +
      (3 : ℤ) • latinPermMatrix exampleLatin3 2 := by
  have hm : (Matrix.of fun i j : Fin 3 ↦ (exampleLatin3 i j : ℤ) + 1) =
      Matrix.of ![![1, 2, 3], ![2, 3, 1], ![3, 1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨hm, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · ext i j; fin_cases i <;> fin_cases j <;> decide
  · rw [← hm, latinSquare_eq_sum_perm exampleLatin3, Fin.sum_univ_three]
    rfl

/-! ### 2. Alternating Sign Hypermatrices (ASHMs) and Latin-Like Squares (ASHLs) -/

/-- Row line `A_{*jk} : Fin n → R` of an `n × n × n` hypermatrix `A : Fin n → Fin n → Fin n → R`. -/
def hyperRowLine {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (j k : Fin n) : Fin n → R :=
  fun i ↦ A i j k

/-- Column line `A_{i*k} : Fin n → R` of an `n × n × n` hypermatrix. -/
def hyperColLine {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (i k : Fin n) : Fin n → R :=
  fun j ↦ A i j k

/-- Vertical line `A_{ij*} : Fin n → R` of an `n × n × n` hypermatrix. -/
def hyperVertLine {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (i j : Fin n) : Fin n → R :=
  fun k ↦ A i j k

/-- Horizontal `k`-th plane `P_k(A) = A_{**k}` of an `n × n × n` hypermatrix, as an `n × n`
matrix. -/
def hyperPlane {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (k : Fin n) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ A i j k

@[simp]
lemma hyperRowLine_apply {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    hyperRowLine A j k i = A i j k := by rfl

@[simp]
lemma hyperColLine_apply {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    hyperColLine A i k j = A i j k := by rfl

@[simp]
lemma hyperVertLine_apply {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (i j k : Fin n) :
    hyperVertLine A i j k = A i j k := by rfl

@[simp]
lemma hyperPlane_apply {n : ℕ} {R : Type*} (A : Fin n → Fin n → Fin n → R) (k i j : Fin n) :
    hyperPlane A k i j = A i j k := by rfl

/-- An `n × n × n` integer hypermatrix `A` is an **alternating sign hypermatrix (ASHM)** if all its
entries lie in `{-1, 0, 1}` and the non-zero entries along every row line, column line, and vertical
line alternate in sign starting and ending with `+1` (`List.IsAlternatingOneList`). -/
def IsASHM {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ) : Prop :=
  (∀ i j k : Fin n, A i j k = -1 ∨ A i j k = 0 ∨ A i j k = 1) ∧
  (∀ j k : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperRowLine A j k))) ∧
  (∀ i k : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperColLine A i k))) ∧
  (∀ i j : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperVertLine A i j)))

lemma isASHM_def {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ) :
    IsASHM A ↔
      (∀ i j k : Fin n, A i j k = -1 ∨ A i j k = 0 ∨ A i j k = 1) ∧
      (∀ j k : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperRowLine A j k))) ∧
      (∀ i k : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperColLine A i k))) ∧
      (∀ i j : Fin n, List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperVertLine A i j))) :=
  by rfl

/-- Characterization of an ASHM in terms of horizontal planes and vertical lines (Section 1,
lines 184–189): `A` is an ASHM if and only if each horizontal plane `P_k(A)` is an alternating sign
matrix and each vertical line `A_{ij*}` has non-zero entries alternating in sign starting and
ending with `+1`. -/
theorem isASHM_iff_planes_and_vertLines {n : ℕ} (A : Fin n → Fin n → Fin n → ℤ) :
    IsASHM A ↔
      (∀ k : Fin n, (hyperPlane A k).IsAlternatingSign) ∧
      (∀ i j : Fin n,
        List.IsAlternatingOneList (Matrix.nonzeroVecEntries (hyperVertLine A i j))) := by
  rw [isASHM_def]
  refine ⟨fun ⟨hent, hrow, hcol, hvert⟩ ↦ ⟨fun k ↦ ?_, hvert⟩,
    fun ⟨hplane, hvert⟩ ↦ ⟨?_, ?_, ?_, hvert⟩⟩
  · rw [Matrix.isAlternatingSign_iff_nonzero_lists]
    exact ⟨fun i j ↦ hent i j k, fun i ↦ hcol i k, fun j ↦ hrow j k⟩
  · intro i j k
    exact (hplane k).entry_mem i j
  · intro j k
    exact ((Matrix.isAlternatingSign_iff_nonzero_lists (hyperPlane A k)).mp (hplane k)).2.2 j
  · intro i k
    exact ((Matrix.isAlternatingSign_iff_nonzero_lists (hyperPlane A k)).mp (hplane k)).2.1 i

/-- Bundled `n × n × n` **alternating sign hypermatrix (ASHM)**. -/
@[ext]
structure ASHM (n : ℕ) where
  /-- Underlying `n × n × n` array of integers in `{-1, 0, 1}`. -/
  val : Fin n → Fin n → Fin n → ℤ
  /-- Alternating-sign condition along all row, column, and vertical lines. -/
  isASHM' : IsASHM val

namespace ASHM

instance instCoeFun {n : ℕ} : CoeFun (ASHM n) (fun _ ↦ Fin n → Fin n → Fin n → ℤ) where
  coe := val

theorem isASHM {n : ℕ} (A : ASHM n) : IsASHM A.val := A.isASHM'

/-- The `k`-th horizontal plane `P_k(A)` of an `ASHM n` as an `AlternatingSignMatrix n`. -/
def planeASM {n : ℕ} (A : ASHM n) (k : Fin n) : AlternatingSignMatrix n :=
  ⟨hyperPlane A.val k, ((isASHM_iff_planes_and_vertLines A.val).mp A.isASHM).1 k⟩

@[simp]
lemma planeASM_apply {n : ℕ} (A : ASHM n) (k i j : Fin n) : A.planeASM k i j = A i j k := by rfl

lemma planeASM_toMatrix_apply {n : ℕ} (A : ASHM n) (k i j : Fin n) :
    (A.planeASM k).toMatrix i j = A i j k := by rfl

/-- The `j`-th vertical slice `(k, i) ↦ A i j k` of an `ASHM n` is an `AlternatingSignMatrix n`. -/
def colSliceASM {n : ℕ} (A : ASHM n) (j : Fin n) : AlternatingSignMatrix n :=
  ⟨Matrix.of fun k i ↦ A i j k, by
    rw [Matrix.isAlternatingSign_iff_nonzero_lists]
    refine ⟨fun k i ↦ A.isASHM.1 i j k, fun k ↦ A.isASHM.2.1 j k, fun i ↦ A.isASHM.2.2.2 i j⟩⟩

@[simp]
lemma colSliceASM_apply {n : ℕ} (A : ASHM n) (j k i : Fin n) :
    A.colSliceASM j k i = A i j k := by rfl

/-- The `i`-th horizontal-depth slice `(k, j) ↦ A i j k` of an `ASHM n` is an
`AlternatingSignMatrix n`. -/
def rowSliceASM {n : ℕ} (A : ASHM n) (i : Fin n) : AlternatingSignMatrix n :=
  ⟨Matrix.of fun k j ↦ A i j k, by
    rw [Matrix.isAlternatingSign_iff_nonzero_lists]
    refine ⟨fun k j ↦ A.isASHM.1 i j k, fun k ↦ A.isASHM.2.2.1 i k, fun j ↦ A.isASHM.2.2.2 i j⟩⟩

@[simp]
lemma rowSliceASM_apply {n : ℕ} (A : ASHM n) (i k j : Fin n) :
    A.rowSliceASM i k j = A i j k := by rfl

/-- Along any vertical line `(i, j)` of an `ASHM n`, all prefix sums lie in `{0, 1}`. -/
theorem vertLine_partialSum_zero_or_one {n : ℕ} (A : ASHM n) (i j k : Fin n) :
    (∑ k' : Fin n with k' ≤ k, A i j k') = 0 ∨ (∑ k' : Fin n with k' ≤ k, A i j k') = 1 :=
  (A.rowSliceASM i).partialColSum_eq_zero_or_one k j

theorem vertLine_sum_eq_one {n : ℕ} (A : ASHM n) (i j : Fin n) :
    ∑ k : Fin n, A i j k = 1 :=
  (A.rowSliceASM i).colSum_eq_one j

private lemma filter_map_single_one {n : ℕ} (c : Fin n) :
    ∀ l : List (Fin n), l.Nodup → c ∈ l →
      (l.map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) = [1] := by
  intro l hnd hmem
  induction l with
  | nil => cases hmem
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.mem_cons] at hmem
    rcases hmem with ha | htl
    · subst a
      have hzero : (tl.map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) =
          [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨b, hb, rfl⟩
        have hbc : b ≠ c := fun h ↦ hnd.1 (h ▸ hb)
        simp [hbc]
      have hcons : ((c :: tl).map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) =
          1 :: (tl.map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) := by
        simp
      rw [hcons, hzero]
    · have hne : a ≠ c := fun h ↦ hnd.1 (h ▸ htl)
      have hcons : ((a :: tl).map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) =
          (tl.map (fun k : Fin n ↦ if k = c then (1 : ℤ) else 0)).filter (· ≠ 0) := by
        simp [hne]
      rw [hcons]
      exact ih hnd.2 htl

/-- Canonical construction of an `ASHM n` from a `LatinSquare (Fin n)` via its permutation-matrix
slices. -/
def ofLatinSquare {n : ℕ} (L : LatinSquare (Fin n)) : ASHM n where
  val i j k := latinPermMatrix L k i j
  isASHM' := by
    rw [isASHM_iff_planes_and_vertLines]
    refine ⟨fun k ↦ isAlternatingSign_latinPermMatrix L k, fun i j ↦ ?_⟩
    have hsingle : Matrix.nonzeroVecEntries (hyperVertLine (fun i' j' k' ↦
        latinPermMatrix L k' i' j') i j) = [1] := by
      rw [Matrix.nonzeroVecEntries_def]
      have hfn : List.ofFn (hyperVertLine (fun i' j' k' ↦ latinPermMatrix L k' i' j') i j) =
          (List.finRange n).map (fun k : Fin n ↦ if k = L i j then (1 : ℤ) else 0) := by
        rw [List.ofFn_eq_map]
        congr 1; ext k; simp [eq_comm]
      rw [hfn]
      exact filter_map_single_one (L i j) (List.finRange n) (List.nodup_finRange n)
        (List.mem_finRange (L i j))
    rw [hsingle, List.isAlternatingOneList_iff_explicit]
    exact ⟨by decide, by simp, rfl, rfl, List.isChain_singleton 1⟩

end ASHM

/-- The **alternating sign hypermatrix Latin-like square (ASHL)** `L(A) = ∑_{k=1}^n k P_k(A)`
constructed from an `n × n × n` ASHM `A` (Section 1, line 142). -/
def ashlOfASHM {n : ℕ} (A : ASHM n) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ k : Fin n, ((k : ℤ) + 1) • (A.planeASM k).toMatrix

lemma ashlOfASHM_def {n : ℕ} (A : ASHM n) :
    ashlOfASHM A = ∑ k : Fin n, ((k : ℤ) + 1) • (A.planeASM k).toMatrix := by rfl

@[simp]
lemma ashlOfASHM_apply {n : ℕ} (A : ASHM n) (i j : Fin n) :
    ashlOfASHM A i j = ∑ k : Fin n, ((k : ℤ) + 1) * A i j k := by
  rw [ashlOfASHM_def A, Matrix.sum_apply]
  simp [Matrix.smul_apply]

/-- An `n × n` integer matrix `L` is an **ASHL** if `L = L(A)` for some `A : ASHM n`. -/
def IsASHL {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ A : ASHM n, ashlOfASHM A = L

@[simp]
lemma isASHL_iff {n : ℕ} (L : Matrix (Fin n) (Fin n) ℤ) :
    IsASHL L ↔ ∃ A : ASHM n, ashlOfASHM A = L := by rfl

/-- Every Latin square on `{1, ..., n}` is an ASHL. -/
theorem isASHL_of_latinSquare {n : ℕ} (L : LatinSquare (Fin n)) :
    IsASHL (Matrix.of fun i j : Fin n ↦ (L i j : ℤ) + 1) := by
  refine ⟨ASHM.ofLatinSquare L, ?_⟩
  ext i j
  rw [ashlOfASHM_apply, latinSquare_eq_sum_perm, Matrix.sum_apply]
  simp [ASHM.ofLatinSquare, Matrix.smul_apply]

/-! ### 3. Staircase Vector, Weighted Projection, and Partial Sum Matrix -/

/-- The staircase vector `z_n = (n, n - 1, ..., 2, 1)` in `ℕ^n`, indexed on `Fin n` by
`z_n(i) = n - i`. -/
def staircaseNat (n : ℕ) (i : Fin n) : ℕ :=
  n - i.1

lemma staircaseNat_def (n : ℕ) : staircaseNat n = fun i : Fin n ↦ n - i.1 := by rfl

@[simp]
lemma staircaseNat_apply (n : ℕ) (i : Fin n) : staircaseNat n i = n - i.1 := by rfl

/-- The staircase vector `z_n = (n, n - 1, ..., 2, 1)` over a type `R` with `NatCast`. -/
def staircaseVec (R : Type*) [NatCast R] (n : ℕ) (i : Fin n) : R :=
  ((n - i.1 : ℕ) : R)

lemma staircaseVec_def (R : Type*) [NatCast R] (n : ℕ) :
    staircaseVec R n = fun i : Fin n ↦ ((n - i.1 : ℕ) : R) := by rfl

@[simp]
lemma staircaseVec_apply (R : Type*) [NatCast R] (n : ℕ) (i : Fin n) :
    staircaseVec R n i = ((n - i.1 : ℕ) : R) := by rfl

theorem antitone_staircaseNat (n : ℕ) : Antitone (staircaseNat n) := by
  intro i j hij
  simp only [staircaseNat_apply]
  have := Fin.le_def.mp hij
  omega

theorem staircaseNat_pos {n : ℕ} (i : Fin n) : 0 < staircaseNat n i := by
  simp only [staircaseNat_apply]
  have := i.2
  omega

theorem staircaseNat_le (n : ℕ) (i : Fin n) : staircaseNat n i ≤ n := by
  simp only [staircaseNat_apply]
  omega

/-- Reversing `z_n = (n, n - 1, ..., 1)` produces `(1, 2, ..., n)`. -/
theorem staircaseNat_rev {n : ℕ} (i : Fin n) : staircaseNat n i.rev = i.1 + 1 := by
  simp only [staircaseNat_apply, Fin.val_rev]
  have := i.2
  omega

/-- The staircase vector `z_n = (n, n - 1, ..., 2, 1)` is self-conjugate:
`z_n^* = z_n` (used in the proof of Lemma `row-increasing` at line 323). -/
theorem conjugateTuple_staircaseNat (n : ℕ) :
    Matrix.conjugateTuple n (staircaseNat n) = staircaseNat n := by
  ext i
  rw [Matrix.conjugateTuple_apply, staircaseNat_apply]
  have hfilter : (Finset.univ.filter fun j : Fin n ↦ i.1 < staircaseNat n j) =
      Finset.univ.filter (fun j : Fin n ↦ j.1 < n - i.1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, staircaseNat_apply]
    have hj := j.2
    have hi := i.2
    omega
  rw [hfilter]
  have hbij : (Finset.univ.filter fun j : Fin n ↦ j.1 < n - i.1).card =
      (Finset.range (n - i.1)).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro m hm
      rw [Finset.mem_range] at hm
      have hmn : m < n := by omega
      exact ⟨⟨m, hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
  rw [hbij, Finset.card_range]

private lemma mul_two_sum_fin_add_one : ∀ m : ℕ, 2 * (∑ i : Fin m, (i.1 + 1)) = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_two_sum_fin_add_one m]
    ring

/-- Sum of entries of `z_n`: `∑_{i=0}^{n-1} (n - i) = n * (n + 1) / 2`. -/
theorem sum_staircaseNat (n : ℕ) :
    ∑ i : Fin n, staircaseNat n i = n * (n + 1) / 2 := by
  have hrev : ∑ i : Fin n, staircaseNat n i = ∑ i : Fin n, (i.1 + 1) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact staircaseNat_rev i
  rw [hrev, ← mul_two_sum_fin_add_one n, Nat.mul_div_right _ (by decide)]

/-- The **weighted projection** `v(M) = z_n^T M` of an `n × n` matrix `M` over a semiring `R`
(Section 2, Definition at line 233): `v(M)_j = ∑_{i=0}^{n-1} (n - i) * M_{i, j}`. -/
def weightedProjection {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    Fin n → R :=
  staircaseVec R n ᵥ* M

lemma weightedProjection_def {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    weightedProjection M = staircaseVec R n ᵥ* M := by rfl

@[simp]
lemma weightedProjection_apply {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    (j : Fin n) :
    weightedProjection M j = ∑ i : Fin n, ((n - i.1 : ℕ) : R) * M i j := by
  simp [weightedProjection, vecMul, dotProduct]

/-- Linearity of `weightedProjection` (`M ↦ z_n^T M`) as an `R`-linear map
`(Matrix (Fin n) (Fin n) R →ₗ[R] (Fin n → R))`. -/
def weightedProjectionLinearMap (R : Type*) [CommSemiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →ₗ[R] (Fin n → R) where
  toFun := weightedProjection
  map_add' A B := by
    ext j
    simp [weightedProjection_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    ext j
    simp [weightedProjection_apply, mul_left_comm, Finset.mul_sum]

@[simp]
lemma weightedProjection_zero {n : ℕ} {R : Type*} [Semiring R] :
    weightedProjection (0 : Matrix (Fin n) (Fin n) R) = 0 := by
  ext j; simp

@[simp]
lemma weightedProjection_add {n : ℕ} {R : Type*} [Semiring R] (A B : Matrix (Fin n) (Fin n) R) :
    weightedProjection (A + B) = weightedProjection A + weightedProjection B := by
  ext j; simp [weightedProjection_apply, mul_add, Finset.sum_add_distrib]

@[simp]
lemma weightedProjection_sub {n : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin n) R) :
    weightedProjection (A - B) = weightedProjection A - weightedProjection B := by
  ext j; simp [weightedProjection_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma weightedProjection_smul {n : ℕ} {R : Type*} [CommSemiring R] (c : R)
    (A : Matrix (Fin n) (Fin n) R) :
    weightedProjection (c • A) = c • weightedProjection A := by
  ext j; simp [weightedProjection_apply, mul_left_comm, Finset.mul_sum]

/-- Weighted projection `v(A) = z_n^T A : Fin n → ℤ` of an `n × n` alternating sign matrix `A`. -/
def asmWeightedProjection {n : ℕ} (A : AlternatingSignMatrix n) : Fin n → ℤ :=
  weightedProjection A.toMatrix

lemma asmWeightedProjection_def {n : ℕ} (A : AlternatingSignMatrix n) :
    asmWeightedProjection A = weightedProjection A.toMatrix := by rfl

@[simp]
lemma asmWeightedProjection_apply {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    asmWeightedProjection A j = ∑ i : Fin n, ((n - i.1 : ℕ) : ℤ) * A i j := by
  rw [asmWeightedProjection_def, weightedProjection_apply]

/-- Reversing the rows of an ASHM `A` exchanges `(k + 1)` weights with `(n - k)` weights, showing
every row and column of an ASHL `L(A)` is the weighted projection of an ASM
(Section 2, line 244). -/
theorem ashl_row_eq_weightedProjection {n : ℕ} (A : ASHM n) (i : Fin n) :
    ashlOfASHM A i = asmWeightedProjection (A.rowSliceASM i).reflectRows := by
  ext j
  rw [ashlOfASHM_apply, asmWeightedProjection_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (((Fin.revPerm k : Fin n) : ℤ) + 1) = ((n - k.1 : ℕ) : ℤ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := k.2; omega
  have h2 : A i j (Fin.revPerm k) = (A.rowSliceASM i).reflectRows k j := by
    rw [AlternatingSignMatrix.reflectRows_apply, ASHM.rowSliceASM_apply, Fin.revPerm_apply]
  rw [h1, h2]

theorem ashl_col_eq_weightedProjection {n : ℕ} (A : ASHM n) (j : Fin n) :
    (fun i ↦ ashlOfASHM A i j) = asmWeightedProjection (A.colSliceASM j).reflectRows := by
  ext i
  rw [ashlOfASHM_apply, asmWeightedProjection_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (((Fin.revPerm k : Fin n) : ℤ) + 1) = ((n - k.1 : ℕ) : ℤ) := by
    simp only [Fin.revPerm_apply, Fin.val_rev]
    have := k.2; omega
  have h2 : A i j (Fin.revPerm k) = (A.colSliceASM j).reflectRows k i := by
    rw [AlternatingSignMatrix.reflectRows_apply, ASHM.colSliceASM_apply, Fin.revPerm_apply]
  rw [h1, h2]

/-- The **partial sum matrix** `p(A)` of an `n × n` matrix `M` has `(i, j)`-entry equal to the sum
of entries in column `j` above and including `(i, j)`: `p(M)_{i, j} = ∑_{i' ≤ i} M_{i', j}`
(Section 2, line 271). -/
def partialSumMatrix {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ∑ i' : Fin n with i' ≤ i, M i' j

lemma partialSumMatrix_def {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R) :
    partialSumMatrix M = Matrix.of fun i j ↦ ∑ i' : Fin n with i' ≤ i, M i' j := by rfl

@[simp]
lemma partialSumMatrix_apply {n : ℕ} {R : Type*} [AddCommMonoid R] (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    partialSumMatrix M i j = ∑ i' : Fin n with i' ≤ i, M i' j := by rfl

/-- Summation by parts (Abel identity): for any `n × n` matrix `M`, the `j`-th entry of the weighted
projection `v(M) = z_n^T M` equals the `j`-th column sum of the partial sum matrix `p(M)`:
`∑_i (n - i) * M_{i, j} = ∑_i ∑_{i' ≤ i} M_{i, j}` (Section 2, line 273). -/
theorem weightedProjection_eq_colSum_partialSumMatrix {n : ℕ} {R : Type*} [Semiring R]
    (M : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    weightedProjection M j = ∑ i : Fin n, partialSumMatrix M i j := by
  simp only [weightedProjection_apply, partialSumMatrix_apply]
  have hswap : (∑ i : Fin n, ∑ i' : Fin n with i' ≤ i, M i' j) =
      ∑ i' : Fin n, ∑ i : Fin n with i' ≤ i, M i' j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin n ↦ i' ≤ i).card = n - i'.1 := by
    have hset : (Finset.univ.filter fun i : Fin n ↦ i' ≤ i) = Finset.Ici i' := by ext; simp
    rw [hset, Fin.card_Ici]
  rw [hcard]

/-- For an `AlternatingSignMatrix n`, `p(A)` is a `{0, 1}`-valued matrix (Section 2, line 271). -/
theorem partialSumMatrix_asm_zero_or_one {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    partialSumMatrix A.toMatrix i j = 0 ∨ partialSumMatrix A.toMatrix i j = 1 :=
  A.partialColSum_eq_zero_or_one i j

/-- Natural-number `{0, 1}` partial sum matrix `p_ℕ(A)` of an `AlternatingSignMatrix n`. -/
def asmNatPartialSumMatrix {n : ℕ} (A : AlternatingSignMatrix n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦ if A.partialColSum i j = 1 then 1 else 0

@[simp]
lemma asmNatPartialSumMatrix_apply {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    asmNatPartialSumMatrix A i j = if A.partialColSum i j = 1 then 1 else 0 := by rfl

theorem isZeroOneValued_asmNatPartialSumMatrix {n : ℕ} (A : AlternatingSignMatrix n) :
    (asmNatPartialSumMatrix A).IsZeroOneValued := by
  rw [Matrix.isZeroOneValued_nat_iff_le_one]
  intro i j
  rw [asmNatPartialSumMatrix_apply]
  split_ifs <;> omega

theorem cast_asmNatPartialSumMatrix {n : ℕ} (A : AlternatingSignMatrix n) (i j : Fin n) :
    ((asmNatPartialSumMatrix A i j : ℕ) : ℤ) = partialSumMatrix A.toMatrix i j := by
  rw [asmNatPartialSumMatrix_apply, partialSumMatrix_apply, ← A.partialColSum_def]
  rcases A.partialColSum_def i j ▸ A.partialColSum_eq_zero_or_one i j with h0 | h1
  · simp only [h0]; norm_num
  · simp only [h1]; norm_num

/-- Row `i` of `p_ℕ(A)` sums to `i + 1`. -/
@[simp]
theorem rowSum_asmNatPartialSumMatrix {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n) :
    (asmNatPartialSumMatrix A).rowSum i = i.1 + 1 := by
  rw [Matrix.rowSum_apply]
  simp_rw [asmNatPartialSumMatrix_apply]
  rw [Finset.sum_boole, Nat.cast_id, ← AlternatingSignMatrix.colOnesFinset_def,
    A.card_colOnesFinset]

/-- Column `j` of `p_ℕ(A)` sums to `v(A)_j` (as a positive integer). -/
theorem colSum_asmNatPartialSumMatrix {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    (((asmNatPartialSumMatrix A).colSum j : ℕ) : ℤ) = asmWeightedProjection A j := by
  rw [Matrix.colSum_apply, Nat.cast_sum]
  simp_rw [cast_asmNatPartialSumMatrix]
  rw [asmWeightedProjection_def]
  exact (weightedProjection_eq_colSum_partialSumMatrix A.toMatrix j).symm

/-- Every entry of the weighted projection `v(A)` of an `n × n` ASM satisfies `1 ≤ v(A)_j ≤ n`. -/
theorem one_le_and_le_asmWeightedProjection {n : ℕ} (A : AlternatingSignMatrix n) (j : Fin n) :
    1 ≤ asmWeightedProjection A j ∧ asmWeightedProjection A j ≤ n := by
  rw [← colSum_asmNatPartialSumMatrix]
  have hle : (asmNatPartialSumMatrix A).colSum j ≤ n := by
    simpa using (isZeroOneValued_asmNatPartialSumMatrix A).colSum_le_card j
  let r : Fin n := ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
  have hbot : asmNatPartialSumMatrix A r j = 1 := by
    rw [asmNatPartialSumMatrix_apply]
    have hp : A.partialColSum r j = 1 := by
      rw [AlternatingSignMatrix.partialColSum_def]
      have hall : (Finset.univ.filter fun i' : Fin n ↦ i' ≤ r) = Finset.univ := by
        ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_def, r]
        have := i'.2; omega
      rw [hall, A.colSum_eq_one]
    simp only [hp, ↓reduceIte]
  have hge : 1 ≤ (asmNatPartialSumMatrix A).colSum j := by
    rw [Matrix.colSum_apply]
    have hmem : r ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ r
    have := Finset.single_le_sum (fun i _ ↦ Nat.zero_le (asmNatPartialSumMatrix A i j)) hmem
    omega
  omega

/-- Brualdi and Dahl's theorem (Theorem 19 in Brualdi–Dahl 2018, cited at line 473): the weighted
projection `v(A)` (as a `ℕ`-vector `(asmNatPartialSumMatrix A).colSum`) of every `n × n` ASM is
majorized by `z_n = (n, n - 1, ..., 2, 1)`. -/
theorem asmWeightedProjection_natMajorizedBy {n : ℕ} (A : AlternatingSignMatrix n) :
    Matrix.NatMajorizedBy (asmNatPartialSumMatrix A).colSum (staircaseNat n) := by
  let B : Matrix (Fin n) (Fin n) ℕ := ((asmNatPartialSumMatrix A).submatrix Fin.revPerm id)ᵀ
  have hB01 : B.IsZeroOneValued := by
    rw [Matrix.isZeroOneValued_nat_iff_le_one]
    intro j i
    exact (Matrix.isZeroOneValued_nat_iff_le_one _).mp
      (isZeroOneValued_asmNatPartialSumMatrix A) (Fin.revPerm i) j
  have hBrow : B.rowSum = (asmNatPartialSumMatrix A).colSum := by
    ext j
    rw [Matrix.rowSum_transpose]
    exact Matrix.colSum_submatrix_equiv (asmNatPartialSumMatrix A) Fin.revPerm id j
  have hBcol : B.colSum = staircaseNat n := by
    ext i
    rw [Matrix.colSum_transpose]
    change (asmNatPartialSumMatrix A).rowSum (Fin.revPerm i) = staircaseNat n i
    rw [rowSum_asmNatPartialSumMatrix, Fin.revPerm_apply, Fin.val_rev, staircaseNat_apply]
    have := i.2; omega
  have hmaj := hB01.natMajorizedBy_conjugateTuple
  rw [hBrow, hBcol, conjugateTuple_staircaseNat] at hmaj
  exact hmaj

/-! ### 4. Standard Monotone Triangles, Row-Increasing Triangles, and Entry Counts -/

private theorem strictMono_fin_bounded_eq_std {n : ℕ} (f : Fin n → ℤ) (hsm : StrictMono f)
    (hbnd : ∀ k : Fin n, 1 ≤ f k ∧ f k ≤ n) (j : Fin n) :
    f j = (j.1 : ℤ) + 1 := by
  have hlo : ∀ m : ℕ, ∀ hm : m < n, (m : ℤ) + 1 ≤ f ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; simpa using (hbnd ⟨0, hm⟩).1
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      have := ih hk'
      omega
  have hhi : ∀ d : ℕ, ∀ r : ℕ, ∀ hr : r < n, n - 1 - r = d → f ⟨r, hr⟩ ≤ (r : ℤ) + 1 := by
    intro d
    induction d with
    | zero =>
      intro r hr hd
      have hreq : r = n - 1 := by omega
      have hbn := (hbnd ⟨r, hr⟩).2
      omega
    | succ d ih =>
      intro r hr hd
      have hr1 : r + 1 < n := by omega
      have hlt : f ⟨r, hr⟩ < f ⟨r + 1, hr1⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self r))
      have hih := ih (r + 1) hr1 (by omega)
      omega
  exact le_antisymm (hhi (n - 1 - j.1) j.1 j.2 rfl) (hlo j.1 j.2)

/-- A **monotone triangle of order `n` with entries in `{1, 2, ..., n}`** (Section 2, Definition at
line 246). -/
def MonotoneTriangleHasEntriesInOneToN {n : ℕ} (M : MonotoneTriangle n) : Prop :=
  ∀ (i : Fin n) (j : Fin (i.1 + 1)), 1 ≤ M i j ∧ M i j ≤ n

@[simp]
lemma monotoneTriangleHasEntriesInOneToN_iff {n : ℕ} (M : MonotoneTriangle n) :
    MonotoneTriangleHasEntriesInOneToN M ↔
      ∀ (i : Fin n) (j : Fin (i.1 + 1)), 1 ≤ M i j ∧ M i j ≤ n := by rfl

/-- Because the bottom row has `n` strictly increasing entries in `{1, ..., n}`, a monotone triangle
has entries in `{1, ..., n}` if and only if its bottom row is `(1, 2, ..., n)`. -/
theorem monotoneTriangleHasEntriesInOneToN_iff_bottomRow_std {n : ℕ} (M : MonotoneTriangle n) :
    MonotoneTriangleHasEntriesInOneToN M ↔ ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1 := by
  refine ⟨fun hent j ↦ ?_, fun hbot ↦ M.one_le_and_le_of_bottomRow_std hbot⟩
  exact strictMono_fin_bounded_eq_std M.bottomRow M.bottomRow_strictMono
    (fun k ↦ hent ⟨n - 1, Nat.sub_lt (Fin.pos k) Nat.one_pos⟩
      ⟨k.1, lt_of_lt_of_eq k.2 (Nat.sub_add_cancel (Fin.pos k)).symm⟩) j

/-- Type of monotone triangles of order `n` with entries from `{1, 2, ..., n}` (Definition at line
246). -/
def MonotoneTriangleStd (n : ℕ) : Type :=
  {M : MonotoneTriangle n // ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1}

/-- Number of occurrences of an integer `x : ℤ` across all `n(n + 1)/2` positions of a triangular
array `val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ`. -/
def triangleEntryCount {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (x : ℤ) : ℕ :=
  ∑ i : Fin n, (Finset.univ.filter fun j : Fin (i.1 + 1) ↦ val i j = x).card

lemma triangleEntryCount_def {n : ℕ} (val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ) (x : ℤ) :
    triangleEntryCount val x =
      ∑ i : Fin n, (Finset.univ.filter fun j : Fin (i.1 + 1) ↦ val i j = x).card := by rfl

/-- Number of occurrences of `(c : ℤ) + 1 ∈ {1, ..., n}` in a monotone triangle `M`. -/
def monotoneEntryCount {n : ℕ} (M : MonotoneTriangle n) (c : Fin n) : ℕ :=
  triangleEntryCount M.val ((c : ℤ) + 1)

lemma monotoneEntryCount_def {n : ℕ} (M : MonotoneTriangle n) (c : Fin n) :
    monotoneEntryCount M c = triangleEntryCount M.val ((c : ℤ) + 1) := by rfl

/-- For an alternating sign matrix `A`, the `(c + 1)`-occurrence count in `A.toMonotoneTriangle`
equals the `c`-th column sum of `p_ℕ(A)` and hence `v(A)_c` (Section 2, lines 273–274). -/
theorem monotoneEntryCount_toMonotoneTriangle {n : ℕ} (A : AlternatingSignMatrix n) (c : Fin n) :
    monotoneEntryCount A.toMonotoneTriangle c = (asmNatPartialSumMatrix A).colSum c := by
  rw [monotoneEntryCount_def, triangleEntryCount_def, Matrix.colSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [asmNatPartialSumMatrix_apply]
  have hmem_iff : c ∈ A.colOnesFinset i ↔ A.partialColSum i c = 1 := by
    rw [AlternatingSignMatrix.colOnesFinset_def, Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ c, h⟩⟩
  by_cases hc : c ∈ A.colOnesFinset i
  · have hpc : A.partialColSum i c = 1 := hmem_iff.mp hc
    simp only [hpc, ↓reduceIte]
    obtain ⟨j₀, rfl⟩ : c ∈ Set.range ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i)) :=
      by rw [Finset.range_orderEmbOfFin]; exact hc
    have hset : (Finset.univ.filter fun j : Fin (i.1 + 1) ↦
        A.toMonotoneTriangle.val i j =
          ((((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j₀ : Fin n) : ℤ) + 1)) =
        {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
      have hval : ((((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : Fin n) : ℤ) +
          1) = ((((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j₀ : Fin n) : ℤ) +
          1) := h
      have hfin : (A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j =
          (A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j₀ := by
        apply Fin.ext; omega
      exact ((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i)).injective hfin
    rw [hset, Finset.card_singleton]
  · have hnpc : A.partialColSum i c ≠ 1 := fun h1 ↦ hc (hmem_iff.mpr h1)
    simp only [hnpc, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have hval : ((((A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j : Fin n) : ℤ) + 1) =
        (c : ℤ) + 1 := hj
    have hfin : (A.colOnesFinset i).orderEmbOfFin (A.card_colOnesFinset i) j = c := by
      apply Fin.ext; omega
    exact hc (hfin ▸ Finset.orderEmbOfFin_mem (A.colOnesFinset i) (A.card_colOnesFinset i) j)

theorem asmWeightedProjection_eq_monotoneEntryCount {n : ℕ} (A : AlternatingSignMatrix n)
    (c : Fin n) :
    asmWeightedProjection A c = (monotoneEntryCount A.toMonotoneTriangle c : ℤ) := by
  rw [monotoneEntryCount_toMonotoneTriangle, colSum_asmNatPartialSumMatrix]

/-- Inverse direction: for `M : MonotoneTriangle n` with standard bottom row `hbot`, the ASM
`M.toAlternatingSignMatrix hbot` has weighted projection equal to `monotoneEntryCount M`. -/
theorem asmWeightedProjection_toAlternatingSignMatrix {n : ℕ} (M : MonotoneTriangle n)
    (hbot : ∀ j : Fin n, M.bottomRow j = (j : ℤ) + 1) (c : Fin n) :
    asmWeightedProjection (M.toAlternatingSignMatrix hbot) c = (monotoneEntryCount M c : ℤ) := by
  rw [asmWeightedProjection_eq_monotoneEntryCount]
  have h1 : AlternatingSignMatrix.equivMonotoneTriangle n
      ((AlternatingSignMatrix.equivMonotoneTriangle n).symm ⟨M, hbot⟩) = ⟨M, hbot⟩ :=
    (AlternatingSignMatrix.equivMonotoneTriangle n).apply_symm_apply ⟨M, hbot⟩
  rw [AlternatingSignMatrix.equivMonotoneTriangle_symm_apply, Subtype.ext_iff,
    AlternatingSignMatrix.equivMonotoneTriangle_apply] at h1
  rw [h1]

/-- A **row-increasing triangle** of order `n` (Section 2, lines 286–287) is a triangular array of
`n` rows with entries from `{1, 2, ..., n}` (`1 ≤ val i j ≤ n` in `ℤ`) such that the entries in each
row are strictly increasing. -/
@[ext]
structure RowIncreasingTriangle (n : ℕ) where
  /-- Entry `T i j : ℤ` at `0`-indexed row `i : Fin n` and column `j : Fin (i.1 + 1)`. -/
  val : ∀ i : Fin n, Fin (i.1 + 1) → ℤ
  /-- Entries belong to `{1, 2, ..., n}` (`1 ≤ val i j ≤ n`). -/
  entry_bounds' : ∀ (i : Fin n) (j : Fin (i.1 + 1)), 1 ≤ val i j ∧ val i j ≤ n
  /-- Strict increase along every row: `val i j.castSucc < val i j.succ`. -/
  row_strict' : ∀ (i : Fin n) (j : Fin i.1), val i j.castSucc < val i j.succ

namespace RowIncreasingTriangle

instance instCoeFun {n : ℕ} :
    CoeFun (RowIncreasingTriangle n) (fun _ ↦ ∀ i : Fin n, Fin (i.1 + 1) → ℤ) where
  coe := val

instance instDecidableEq {n : ℕ} : DecidableEq (RowIncreasingTriangle n) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.val = T₂.val) RowIncreasingTriangle.ext_iff.symm

theorem ext_apply {n : ℕ} {T₁ T₂ : RowIncreasingTriangle n}
    (h : ∀ (i : Fin n) (j : Fin (i.1 + 1)), T₁ i j = T₂ i j) : T₁ = T₂ :=
  RowIncreasingTriangle.ext (funext fun i ↦ funext (h i))

theorem entry_bounds {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) (j : Fin (i.1 + 1)) :
    1 ≤ T i j ∧ T i j ≤ n := T.entry_bounds' i j

theorem row_strict {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) (j : Fin i.1) :
    T i j.castSucc < T i j.succ := T.row_strict' i j

theorem strictMono_row {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) : StrictMono (T i) :=
  Fin.strictMono_iff_lt_succ.mpr (T.row_strict i)

/-- Number of occurrences of `(c : ℤ) + 1 ∈ {1, ..., n}` in `T : RowIncreasingTriangle n`. -/
def entryCount {n : ℕ} (T : RowIncreasingTriangle n) (c : Fin n) : ℕ :=
  triangleEntryCount T.val ((c : ℤ) + 1)

lemma entryCount_def {n : ℕ} (T : RowIncreasingTriangle n) (c : Fin n) :
    T.entryCount c = triangleEntryCount T.val ((c : ℤ) + 1) := by rfl

/-- The bottom row of any `RowIncreasingTriangle n` is `(1, 2, ..., n)` because it has `n` strictly
increasing entries in `{1, ..., n}`. -/
theorem bottomRow_eq_std {n : ℕ} (T : RowIncreasingTriangle n) (j : Fin n) :
    T ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
      ⟨j.1, lt_of_lt_of_eq j.2 (Nat.sub_add_cancel (Fin.pos j)).symm⟩ = (j : ℤ) + 1 := by
  let r : Fin n := ⟨n - 1, Nat.sub_lt (Fin.pos j) Nat.one_pos⟩
  let f : Fin n → ℤ := fun k ↦
    T r ⟨k.1, lt_of_lt_of_eq k.2 (Nat.sub_add_cancel (Fin.pos j)).symm⟩
  exact strictMono_fin_bounded_eq_std f
    (fun a b hab ↦ T.strictMono_row r (Fin.mk_lt_mk.mpr hab))
    (fun k ↦ T.entry_bounds r _) j

/-- Row `i` of a `RowIncreasingTriangle n` as a `0`-indexed `OrderEmbedding`
`Fin (i.1 + 1) ↪o Fin n`. -/
def rowOrderEmb {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) : Fin (i.1 + 1) ↪o Fin n :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨(T i j - 1).toNat, by obtain ⟨h1, h2⟩ := T.entry_bounds i j; omega⟩)
    (fun j₁ j₂ hlt ↦ by
      simp only [Fin.lt_def]
      have hm := T.strictMono_row i hlt
      obtain ⟨h1, _⟩ := T.entry_bounds i j₁
      obtain ⟨h2, _⟩ := T.entry_bounds i j₂
      omega)

/-- The `Finset (Fin n)` of `0`-indexed values appearing in row `i` of `T`. -/
def rowFinset {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.map (T.rowOrderEmb i).toEmbedding

@[simp]
theorem card_rowFinset {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) :
    (T.rowFinset i).card = i.1 + 1 := by
  change (Finset.univ.map (T.rowOrderEmb i).toEmbedding).card = i.1 + 1
  simp

@[simp]
theorem mem_rowFinset_iff {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) (c : Fin n) :
    c ∈ T.rowFinset i ↔ ∃ j : Fin (i.1 + 1), T i j = (c : ℤ) + 1 := by
  simp only [rowFinset, Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hj⟩ ↦ ⟨j, ?_⟩⟩
  · have hv : (T i j - 1).toNat = c.1 := congrArg Fin.val hj
    obtain ⟨h1, _⟩ := T.entry_bounds i j
    omega
  · apply Fin.ext
    change (T i j - 1).toNat = c.1
    omega

/-- The `(0, 1)`-matrix corresponding to `T : RowIncreasingTriangle n`, with row sum
`(1, 2, ..., n)` and column sum `T.entryCount` (Section 2, lines 286–296). -/
def toZeroOneMatrix {n : ℕ} (T : RowIncreasingTriangle n) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i c ↦ if c ∈ T.rowFinset i then 1 else 0

@[simp]
lemma toZeroOneMatrix_apply {n : ℕ} (T : RowIncreasingTriangle n) (i c : Fin n) :
    T.toZeroOneMatrix i c = if c ∈ T.rowFinset i then 1 else 0 := by rfl

theorem isZeroOneValued_toZeroOneMatrix {n : ℕ} (T : RowIncreasingTriangle n) :
    T.toZeroOneMatrix.IsZeroOneValued := by
  rw [Matrix.isZeroOneValued_nat_iff_le_one]
  intro i c; rw [T.toZeroOneMatrix_apply]; split_ifs <;> omega

@[simp]
theorem rowSum_toZeroOneMatrix {n : ℕ} (T : RowIncreasingTriangle n) (i : Fin n) :
    T.toZeroOneMatrix.rowSum i = i.1 + 1 := by
  rw [Matrix.rowSum_apply]
  simp_rw [toZeroOneMatrix_apply]
  rw [Finset.sum_boole, Nat.cast_id]
  have hset : (Finset.univ.filter fun x ↦ x ∈ T.rowFinset i) = T.rowFinset i := by ext; simp
  rw [hset, T.card_rowFinset]

@[simp]
theorem colSum_toZeroOneMatrix {n : ℕ} (T : RowIncreasingTriangle n) (c : Fin n) :
    T.toZeroOneMatrix.colSum c = T.entryCount c := by
  rw [Matrix.colSum_apply, entryCount_def, triangleEntryCount_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toZeroOneMatrix_apply]
  by_cases hc : c ∈ T.rowFinset i
  · simp only [hc, ↓reduceIte]
    obtain ⟨j₀, hj₀⟩ := (T.mem_rowFinset_iff i c).mp hc
    have hset : (Finset.univ.filter fun j : Fin (i.1 + 1) ↦ T.val i j = (c : ℤ) + 1) = {j₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ (T.strictMono_row i).injective (h.trans hj₀.symm), fun h ↦ h ▸ hj₀⟩
    rw [hset, Finset.card_singleton]
  · simp only [hc, ↓reduceIte]
    rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    exact hc ((T.mem_rowFinset_iff i c).mpr ⟨j, hj⟩)

end RowIncreasingTriangle

private lemma card_ones_of_zeroOne_rowSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h01 : M.IsZeroOneValued) (hrow : ∀ i : Fin n, M.rowSum i = i.1 + 1) (i : Fin n) :
    (Finset.univ.filter fun c : Fin n ↦ M i c = 1).card = i.1 + 1 := by
  have hboole : ∀ c : Fin n, M i c = if M i c = 1 then 1 else 0 := fun c ↦ by
    have hle := (Matrix.isZeroOneValued_nat_iff_le_one M).mp h01 i c
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum : M.rowSum i = (Finset.univ.filter fun c : Fin n ↦ M i c = 1).card := by
    rw [Matrix.rowSum_apply]
    calc ∑ c : Fin n, M i c = ∑ c : Fin n, if M i c = 1 then 1 else 0 :=
          Finset.sum_congr rfl fun c _ ↦ hboole c
      _ = (Finset.univ.filter fun c : Fin n ↦ M i c = 1).card := by
          rw [Finset.sum_boole, Nat.cast_id]
  exact hsum.symm.trans (hrow i)

/-- Construct the unique `RowIncreasingTriangle n` corresponding to an `n × n` `(0, 1)`-matrix `M`
with row-sum vector `(1, 2, ..., n)` (`M.rowSum i = i + 1`). -/
def rowIncreasingOfZeroOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h01 : M.IsZeroOneValued) (hrow : ∀ i : Fin n, M.rowSum i = i.1 + 1) :
    RowIncreasingTriangle n :=
  let S : Fin n → Finset (Fin n) := fun i ↦ Finset.univ.filter (fun c ↦ M i c = 1)
  have hcard : ∀ i : Fin n, (S i).card = i.1 + 1 := card_ones_of_zeroOne_rowSum M h01 hrow
  { val := fun i j ↦ ((((S i).orderEmbOfFin (hcard i) j : Fin n) : ℕ) : ℤ) + 1
    entry_bounds' := fun i j ↦ by
      have hlt := ((S i).orderEmbOfFin (hcard i) j).2
      omega
    row_strict' := fun i j ↦ by
      have hlt : (((S i).orderEmbOfFin (hcard i) j.castSucc : Fin n) : ℕ) <
          (((S i).orderEmbOfFin (hcard i) j.succ : Fin n) : ℕ) :=
        ((S i).orderEmbOfFin (hcard i)).strictMono Fin.castSucc_lt_succ
      omega }

/-- Explicit bijection between `RowIncreasingTriangle n` and `n × n` `(0, 1)`-matrices with row-sum
vector `(1, 2, ..., n)` (Section 2, lines 286–288). -/
def rowIncreasingEquivZeroOne (n : ℕ) :
    RowIncreasingTriangle n ≃
      {M : Matrix (Fin n) (Fin n) ℕ // M.IsZeroOneValued ∧ ∀ i : Fin n, M.rowSum i = i.1 + 1} where
  toFun T := ⟨T.toZeroOneMatrix, T.isZeroOneValued_toZeroOneMatrix, T.rowSum_toZeroOneMatrix⟩
  invFun M := rowIncreasingOfZeroOne M.1 M.2.1 M.2.2
  left_inv T := by
    apply RowIncreasingTriangle.ext_apply
    intro i j
    have hset : (Finset.univ.filter fun c : Fin n ↦ T.toZeroOneMatrix i c = 1) =
        T.rowFinset i := by
      ext c; simp
    have hcard : (Finset.univ.filter fun c : Fin n ↦ T.toZeroOneMatrix i c = 1).card =
        i.1 + 1 := by rw [hset, T.card_rowFinset]
    have hemb : (Finset.univ.filter fun c : Fin n ↦ T.toZeroOneMatrix i c = 1).orderEmbOfFin
        hcard = T.rowOrderEmb i :=
      (Finset.orderEmbOfFin_unique' hcard fun x ↦ by
        rw [hset]; simp [RowIncreasingTriangle.rowFinset]).symm
    change (((((Finset.univ.filter fun c : Fin n ↦ T.toZeroOneMatrix i c = 1).orderEmbOfFin
        hcard j : Fin n) : ℕ) : ℤ) + 1) = T i j
    rw [hemb]
    change (((T i j - 1).toNat : ℤ) + 1) = T i j
    obtain ⟨h1, _⟩ := T.entry_bounds i j
    omega
  right_inv M := by
    apply Subtype.ext
    ext i c
    let T := rowIncreasingOfZeroOne M.1 M.2.1 M.2.2
    change T.toZeroOneMatrix i c = M.1 i c
    rw [RowIncreasingTriangle.toZeroOneMatrix_apply]
    have hle := (Matrix.isZeroOneValued_nat_iff_le_one M.1).mp M.2.1 i c
    have hmem : c ∈ T.rowFinset i ↔ M.1 i c = 1 := by
      rw [RowIncreasingTriangle.mem_rowFinset_iff]
      let S : Finset (Fin n) := Finset.univ.filter (fun c' ↦ M.1 i c' = 1)
      have hcard : S.card = i.1 + 1 := card_ones_of_zeroOne_rowSum M.1 M.2.1 M.2.2 i
      refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun h1 ↦ ?_⟩
      · have hval : ((((S.orderEmbOfFin hcard j : Fin n) : ℕ) : ℤ) + 1) = (c : ℤ) + 1 := hj
        have hfin : S.orderEmbOfFin hcard j = c := by apply Fin.ext; omega
        have hm := Finset.orderEmbOfFin_mem S hcard j
        rw [hfin] at hm
        exact (Finset.mem_filter.mp hm).2
      · have hm : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
        obtain ⟨j, rfl⟩ : c ∈ Set.range (S.orderEmbOfFin hcard) := by
          rw [Finset.range_orderEmbOfFin]; exact hm
        exact ⟨j, rfl⟩
    split_ifs with hc
    · exact (hmem.mp hc).symm
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact h0.symm
      · exact absurd (hmem.mpr h1) hc

theorem entryCount_rowIncreasingOfZeroOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h01 : M.IsZeroOneValued) (hrow : ∀ i : Fin n, M.rowSum i = i.1 + 1) (c : Fin n) :
    (rowIncreasingOfZeroOne M h01 hrow).entryCount c = M.colSum c := by
  have h := (rowIncreasingEquivZeroOne n).right_inv ⟨M, h01, hrow⟩
  have hM : (rowIncreasingOfZeroOne M h01 hrow).toZeroOneMatrix = M := congrArg Subtype.val h
  rw [← RowIncreasingTriangle.colSum_toZeroOneMatrix, hM]

@[simp]
theorem toZeroOneMatrix_rowIncreasingOfZeroOne {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (h01 : M.IsZeroOneValued) (hrow : ∀ i : Fin n, M.rowSum i = i.1 + 1) :
    (rowIncreasingOfZeroOne M h01 hrow).toZeroOneMatrix = M :=
  congrArg Subtype.val ((rowIncreasingEquivZeroOne n).right_inv ⟨M, h01, hrow⟩)

theorem RowIncreasingTriangle.toZeroOneMatrix_injective {n : ℕ} :
    Function.Injective (RowIncreasingTriangle.toZeroOneMatrix (n := n)) := by
  intro T₁ T₂ h
  exact (rowIncreasingEquivZeroOne n).injective (Subtype.ext h)

end Papers.arxiv_2212_11676
