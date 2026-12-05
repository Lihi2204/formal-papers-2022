module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Barcucci, Antonio Bernini, Stefano
   Bilotta, Renzo Pinzani, "A Construction for Variable Dimension Strong Non-Overlapping
   Matrices", arXiv:2204.09365, https://arxiv.org/abs/2204.09365, DOI:
   https://doi.org/10.4204/EPTCS.386.4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic

/-!
# Block Partitions, Frames, Matrix Overlap, and Row-Word Representations

Core definitions and foundational APIs for variable-dimension strong non-overlapping matrices
(`arXiv:2204.09365`, Sections 2–3):

1. **Borders and block partitions (`FrameSide`, `BlockPartition`)**:
   partitions of an `m × n` matrix into `rowBlocks × colBlocks` nonempty contiguous rectangular
   submatrices, partial-sum starting indices `rowStart` and `colStart`, `1 × 1` trivial partitions,
   `≤ 3 × ≤ 3` window-induced partitions `ofWindow`, block extraction `block`, and border frames
   `frame`.
2. **Overlapping and strong non-overlapping matrices (`EqualBlock`, `IsOverlapping`,
   `IsSelfOverlapping`, `IsStrongNonOverlapping`, `IsStrongNonOverlappingSet`)**:
   dimension-heterogeneous block equality, pairwise matrix overlap via full-frame matching blocks,
   nontrivial shifted self-overlap, and strong non-overlapping matrix pairs and variable-dimension
   sets.
3. **Row-word bridges (`rowWord`, `ofRowWords`)**:
   canonical bijection between `m × s` matrices over `α` and tuples of `m` finite words `List α`
   of length `s`, together with contiguous subword slice extraction `take_drop_rowWord`.

## Main declarations

- `Papers.arxiv_2204_09365.FrameSide`, `Papers.arxiv_2204_09365.FrameSide.univ_eq`.
- `Papers.arxiv_2204_09365.BlockPartition`, `BlockPartition.rowStart`,
  `BlockPartition.colStart`, `BlockPartition.trivial`, `BlockPartition.ofWindow`,
  `BlockPartition.block`, `BlockPartition.frame`.
- `Papers.arxiv_2204_09365.EqualBlock`, `Papers.arxiv_2204_09365.IsOverlapping`,
  `Papers.arxiv_2204_09365.IsSelfOverlapping`,
  `Papers.arxiv_2204_09365.IsStrongNonOverlapping`,
  `Papers.arxiv_2204_09365.IsStrongNonOverlappingSet`.
- `Papers.arxiv_2204_09365.rowWord`, `Papers.arxiv_2204_09365.take_drop_rowWord`,
  `Papers.arxiv_2204_09365.ofRowWords`.

## Source correspondence

Corresponds to `Revision_for_AFL_2023.tex` (`arXiv:2204.09365`):
- Eq.  (lines 81–88): `BlockPartition`, `BlockPartition.block`.
- Def.  (lines 92–106): `FrameSide`, `BlockPartition.frame`,
  `BlockPartition.mem_frame_iff`, boundary membership equivalences.
- Def.  (lines 132–148): `EqualBlock`, `IsOverlapping`,
  `IsSelfOverlapping`.
- Strong non-overlapping pairs and sets (lines 297–346): `IsStrongNonOverlapping`,
  `IsStrongNonOverlappingSet`.
- Row-word matrices (lines 382–407): `rowWord`, `ofRowWords`, `take_drop_rowWord`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09365

/-- The four borders of a matrix along which a block may lie. -/
inductive FrameSide | top | bottom | left | right
  deriving DecidableEq, Repr

/-- Finite enumeration of the four `FrameSide` borders. -/
instance instFintypeFrameSide : Fintype FrameSide where
  elems := {.top, .bottom, .left, .right}
  complete s := by cases s <;> simp

/-- The finite set of all four frame sides equals `{.top, .bottom, .left, .right}`. -/
theorem FrameSide.univ_eq :
    (Finset.univ : Finset FrameSide) = {.top, .bottom, .left, .right} := rfl

/-- A block partition of an `m × n` matrix into `rowBlocks × colBlocks` nonempty contiguous
rectangular blocks of heights `rowHeights` summing to `m` and widths `colWidths` summing to `n`. -/
@[ext]
structure BlockPartition (m n : ℕ) where
  /-- Number of horizontal block strips. -/
  rowBlocks : ℕ
  /-- Number of vertical block strips. -/
  colBlocks : ℕ
  /-- Height (number of rows) of each horizontal block strip. -/
  rowHeights : Fin rowBlocks → ℕ
  /-- Width (number of columns) of each vertical block strip. -/
  colWidths : Fin colBlocks → ℕ
  /-- Every block row has positive height. -/
  rowHeights_pos : ∀ i, 0 < rowHeights i
  /-- Every block column has positive width. -/
  colWidths_pos : ∀ j, 0 < colWidths j
  /-- The block heights sum to the row count `m`. -/
  sum_rowHeights : ∑ i, rowHeights i = m
  /-- The block widths sum to the column count `n`. -/
  sum_colWidths : ∑ j, colWidths j = n

namespace BlockPartition

section PartialSumHelpers

private lemma sum_Iio_add_self {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (∑ x ∈ Finset.Iio i, f x) + f i = ∑ x ∈ insert i (Finset.Iio i), f x := by
  rw [Finset.sum_insert (by simp), add_comm]

private lemma partialSum_add_le {k total : ℕ} (f : Fin k → ℕ) (hsum : ∑ x, f x = total)
    (i : Fin k) : (∑ x ∈ Finset.Iio i, f x) + f i ≤ total :=
  (sum_Iio_add_self f i).trans_le
    ((Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_eq hsum)

private lemma blocks_pos_of_pos {k total : ℕ} (f : Fin k → ℕ) (hsum : ∑ x, f x = total)
    (htot : 0 < total) : 0 < k := by
  by_contra h
  have hk : k = 0 := Nat.eq_zero_of_not_pos h
  have hzero : ∑ x : Fin k, f x = 0 := Finset.sum_eq_zero fun x _ ↦ absurd x.2 (by omega)
  omega

private lemma partialSum_eq_zero_iff {k : ℕ} (f : Fin k → ℕ) (hpos : ∀ x, 0 < f x)
    (i : Fin k) : (∑ x ∈ Finset.Iio i, f x) = 0 ↔ i.1 = 0 := by
  constructor
  · intro h
    by_contra hi
    have h0 : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ : Fin k) ∈ Finset.Iio i := by
      simp [Finset.mem_Iio, Fin.lt_def]; omega
    have := Nat.lt_of_lt_of_le (hpos _) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)
    omega
  · intro hi
    have hIio : Finset.Iio i = ∅ := by ext x; simp [Finset.mem_Iio, Fin.lt_def, hi]
    simp [hIio]

private lemma partialSum_add_eq_iff {k total : ℕ} (f : Fin k → ℕ) (hpos : ∀ x, 0 < f x)
    (hsum : ∑ x, f x = total) (i : Fin k) :
    (∑ x ∈ Finset.Iio i, f x) + f i = total ↔ i.1 + 1 = k := by
  have hIic : insert i (Finset.Iio i) = Finset.Iic i := by
    ext x; simp [Finset.mem_Iic, le_iff_lt_or_eq, eq_comm]
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioi i) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Iic, Finset.mem_Ioi] at h1 h2
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl i)
  have hsplit : ((∑ x ∈ Finset.Iio i, f x) + f i) + ∑ x ∈ Finset.Ioi i, f x = total := by
    have hu : Finset.Iic i ∪ Finset.Ioi i = Finset.univ := by ext x; simp [le_or_gt]
    rw [sum_Iio_add_self, hIic, ← Finset.sum_union hdisj, hu, hsum]
  constructor
  · intro h
    by_contra hlast
    have hm : (⟨i.1 + 1, Nat.lt_of_le_of_ne i.2 hlast⟩ : Fin k) ∈ Finset.Ioi i := by
      simp [Finset.mem_Ioi, Fin.lt_def]
    have := Nat.lt_of_lt_of_le (hpos _) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hm)
    omega
  · intro hlast
    have hIoi : Finset.Ioi i = ∅ := by
      ext x; simp only [Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false, not_lt]; omega
    rw [hIoi, Finset.sum_empty, add_zero] at hsplit
    exact hsplit

private lemma partialSum_add_le_of_lt {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i < j) :
    (∑ x ∈ Finset.Iio i, f x) + f i ≤ ∑ x ∈ Finset.Iio j, f x := by
  have hsub : insert i (Finset.Iio i) ⊆ Finset.Iio j := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_Iio] at hx ⊢
    rcases hx with rfl | hxi <;> [exact hij; exact lt_trans hxi hij]
  exact (sum_Iio_add_self f i).trans_le (Finset.sum_le_sum_of_subset hsub)

end PartialSumHelpers

section Basic
variable {m n : ℕ}

/-- Starting row index of block row `i` in `P`. -/
def rowStart (P : BlockPartition m n) (i : Fin P.rowBlocks) : ℕ :=
  ∑ k ∈ Finset.Iio i, P.rowHeights k

lemma rowStart_def (P : BlockPartition m n) (i : Fin P.rowBlocks) :
    P.rowStart i = ∑ k ∈ Finset.Iio i, P.rowHeights k := rfl

/-- Starting column index of block column `j` in `P`. -/
def colStart (P : BlockPartition m n) (j : Fin P.colBlocks) : ℕ :=
  ∑ k ∈ Finset.Iio j, P.colWidths k

lemma colStart_def (P : BlockPartition m n) (j : Fin P.colBlocks) :
    P.colStart j = ∑ k ∈ Finset.Iio j, P.colWidths k := rfl

/-- The ending row index `P.rowStart i + P.rowHeights i` does not exceed `m`. -/
theorem rowStart_add_rowHeights_le (P : BlockPartition m n) (i : Fin P.rowBlocks) :
    P.rowStart i + P.rowHeights i ≤ m :=
  partialSum_add_le P.rowHeights P.sum_rowHeights i

/-- The ending column index `P.colStart j + P.colWidths j` does not exceed `n`. -/
theorem colStart_add_colWidths_le (P : BlockPartition m n) (j : Fin P.colBlocks) :
    P.colStart j + P.colWidths j ≤ n :=
  partialSum_add_le P.colWidths P.sum_colWidths j

/-- Every block starting row index is strictly less than `m`. -/
theorem rowStart_lt (P : BlockPartition m n) (i : Fin P.rowBlocks) : P.rowStart i < m :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (P.rowHeights_pos i))
    (P.rowStart_add_rowHeights_le i)

/-- Every block starting column index is strictly less than `n`. -/
theorem colStart_lt (P : BlockPartition m n) (j : Fin P.colBlocks) : P.colStart j < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (P.colWidths_pos j))
    (P.colStart_add_colWidths_le j)

/-- If `m > 0`, any block partition of an `m × n` matrix has at least one row block. -/
theorem rowBlocks_pos_of_pos (P : BlockPartition m n) (hm : 0 < m) : 0 < P.rowBlocks :=
  blocks_pos_of_pos P.rowHeights P.sum_rowHeights hm

/-- If `n > 0`, any block partition of an `m × n` matrix has at least one column block. -/
theorem colBlocks_pos_of_pos (P : BlockPartition m n) (hn : 0 < n) : 0 < P.colBlocks :=
  blocks_pos_of_pos P.colWidths P.sum_colWidths hn

/-- Starting row index is `0` if and only if the block row index is `0`. -/
theorem rowStart_eq_zero_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) :
    P.rowStart i = 0 ↔ i.1 = 0 :=
  partialSum_eq_zero_iff P.rowHeights P.rowHeights_pos i

/-- Starting column index is `0` if and only if the block column index is `0`. -/
theorem colStart_eq_zero_iff (P : BlockPartition m n) (j : Fin P.colBlocks) :
    P.colStart j = 0 ↔ j.1 = 0 :=
  partialSum_eq_zero_iff P.colWidths P.colWidths_pos j

/-- Ending row index reaches `m` if and only if `i` is the last block row. -/
theorem rowStart_add_rowHeights_eq_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) :
    P.rowStart i + P.rowHeights i = m ↔ i.1 + 1 = P.rowBlocks :=
  partialSum_add_eq_iff P.rowHeights P.rowHeights_pos P.sum_rowHeights i

/-- Ending column index reaches `n` if and only if `j` is the last block column. -/
theorem colStart_add_colWidths_eq_iff (P : BlockPartition m n) (j : Fin P.colBlocks) :
    P.colStart j + P.colWidths j = n ↔ j.1 + 1 = P.colBlocks :=
  partialSum_add_eq_iff P.colWidths P.colWidths_pos P.sum_colWidths j

/-- Block rows are ordered monotonically: if `i < k`, then block `i` ends by `P.rowStart k`. -/
theorem rowStart_add_le_of_lt (P : BlockPartition m n) {i k : Fin P.rowBlocks} (hik : i < k) :
    P.rowStart i + P.rowHeights i ≤ P.rowStart k :=
  partialSum_add_le_of_lt P.rowHeights hik

/-- Block columns are ordered monotonically: if `j < l`, then block `j` ends by `P.colStart l`. -/
theorem colStart_add_le_of_lt (P : BlockPartition m n) {j l : Fin P.colBlocks} (hjl : j < l) :
    P.colStart j + P.colWidths j ≤ P.colStart l :=
  partialSum_add_le_of_lt P.colWidths hjl

/-- The trivial `1 × 1` block partition of an `m × n` matrix with `0 < m` and `0 < n`. -/
def trivial {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : BlockPartition m n :=
  ⟨1, 1, fun _ ↦ m, fun _ ↦ n, fun _ ↦ hm, fun _ ↦ hn, by simp, by simp⟩

@[simp, grind =] lemma trivial_rowBlocks (hm : 0 < m) (hn : 0 < n) :
    (trivial hm hn).rowBlocks = 1 := rfl

@[simp, grind =] lemma trivial_colBlocks (hm : 0 < m) (hn : 0 < n) :
    (trivial hm hn).colBlocks = 1 := rfl

@[simp, grind =] lemma trivial_rowHeights (hm : 0 < m) (hn : 0 < n)
    (i : Fin (trivial hm hn).rowBlocks) : (trivial hm hn).rowHeights i = m := rfl

@[simp, grind =] lemma trivial_colWidths (hm : 0 < m) (hn : 0 < n)
    (j : Fin (trivial hm hn).colBlocks) : (trivial hm hn).colWidths j = n := rfl

@[simp, grind =] lemma trivial_rowStart (hm : 0 < m) (hn : 0 < n)
    (i : Fin (trivial hm hn).rowBlocks) : (trivial hm hn).rowStart i = 0 := by
  rw [rowStart_eq_zero_iff]; have hi : i.1 < 1 := i.2; omega

@[simp, grind =] lemma trivial_colStart (hm : 0 < m) (hn : 0 < n)
    (j : Fin (trivial hm hn).colBlocks) : (trivial hm hn).colStart j = 0 := by
  rw [colStart_eq_zero_iff]; have hj : j.1 < 1 := j.2; omega

end Basic

section WindowPartition

/-- Number of contiguous segments (at most `3`) induced on `[0, len)` by `[a, b)`. -/
def windowBlockCount (a b len : ℕ) : ℕ :=
  (if 0 < a then 1 else 0) + 1 + (if b < len then 1 else 0)

/-- Length of the `k`-th segment induced on `[0, len)` by `[a, b)`. -/
def windowBlockSize (a b len k : ℕ) : ℕ :=
  if 0 < a then (if k = 0 then a else if k = 1 then b - a else len - b)
  else (if k = 0 then b - a else len - b)

/-- Index of the target window `[a, b)` inside `Fin (windowBlockCount a b len)`. -/
def windowBlockIdx (a b len : ℕ) : Fin (windowBlockCount a b len) :=
  ⟨if 0 < a then 1 else 0, by dsimp [windowBlockCount]; split_ifs <;> omega⟩

/-- Each induced segment has positive length when `a < b ≤ len`. -/
theorem windowBlockSize_pos {a b len : ℕ} (hab : a < b) (hbl : b ≤ len)
    {k : ℕ} (hk : k < windowBlockCount a b len) : 0 < windowBlockSize a b len k := by
  dsimp [windowBlockCount, windowBlockSize] at *; split_ifs at * <;> omega

/-- The induced segment lengths sum to `len` when `a < b ≤ len`. -/
theorem sum_windowBlockSize {a b len : ℕ} (hab : a < b) (hbl : b ≤ len) :
    ∑ i : Fin (windowBlockCount a b len), windowBlockSize a b len i.1 = len := by
  rw [Fin.sum_univ_eq_sum_range]; dsimp [windowBlockCount, windowBlockSize]
  by_cases h0 : 0 < a <;> by_cases h1 : b < len <;>
    simp [h0, h1, Finset.sum_range_succ] <;> omega

private lemma windowBlockCount_le_three (a b len : ℕ) : windowBlockCount a b len ≤ 3 := by
  dsimp [windowBlockCount]; split_ifs <;> omega

private lemma windowBlockSize_idx (a b len : ℕ) :
    windowBlockSize a b len (windowBlockIdx a b len).1 = b - a := by
  by_cases h0 : 0 < a <;> simp [windowBlockSize, windowBlockIdx, h0]

private lemma sum_Iio_windowBlockSize_idx (a b len : ℕ) :
    ∑ k ∈ Finset.Iio (windowBlockIdx a b len), windowBlockSize a b len k.1 = a := by
  by_cases h0 : 0 < a
  · have hIio : Finset.Iio (windowBlockIdx a b len) =
        {⟨0, by dsimp [windowBlockCount]; split_ifs <;> omega⟩} := by
      ext k; simp only [Finset.mem_Iio, Fin.lt_def, windowBlockIdx, h0, ↓reduceIte,
        Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hIio, Finset.sum_singleton]; simp [windowBlockSize, h0]
  · have hIio : Finset.Iio (windowBlockIdx a b len) = ∅ := by
      ext k; simp [Finset.mem_Iio, Fin.lt_def, windowBlockIdx, h0]
    rw [hIio, Finset.sum_empty]; omega

section OfWindow
variable {m n r₀ r₁ c₀ c₁ : ℕ} (hr₀ : r₀ < r₁) (hr₁ : r₁ ≤ m) (hc₀ : c₀ < c₁) (hc₁ : c₁ ≤ n)

/-- Canonical `≤ 3 × ≤ 3` block partition induced by `[r₀, r₁) × [c₀, c₁)` in `m × n`. -/
def ofWindow : BlockPartition m n :=
  ⟨windowBlockCount r₀ r₁ m, windowBlockCount c₀ c₁ n,
    fun i ↦ windowBlockSize r₀ r₁ m i.1, fun j ↦ windowBlockSize c₀ c₁ n j.1,
    fun i ↦ windowBlockSize_pos hr₀ hr₁ i.2, fun j ↦ windowBlockSize_pos hc₀ hc₁ j.2,
    sum_windowBlockSize hr₀ hr₁, sum_windowBlockSize hc₀ hc₁⟩

/-- Block row index of the window `[r₀, r₁) × [c₀, c₁)` in `ofWindow`. -/
def ofWindowRowIdx : Fin (ofWindow hr₀ hr₁ hc₀ hc₁).rowBlocks := windowBlockIdx r₀ r₁ m

/-- Block column index of the window `[r₀, r₁) × [c₀, c₁)` in `ofWindow`. -/
def ofWindowColIdx : Fin (ofWindow hr₀ hr₁ hc₀ hc₁).colBlocks := windowBlockIdx c₀ c₁ n

/-- `ofWindow` has at most `3` row blocks. -/
theorem ofWindow_rowBlocks_le : (ofWindow hr₀ hr₁ hc₀ hc₁).rowBlocks ≤ 3 :=
  windowBlockCount_le_three r₀ r₁ m

/-- `ofWindow` has at most `3` column blocks. -/
theorem ofWindow_colBlocks_le : (ofWindow hr₀ hr₁ hc₀ hc₁).colBlocks ≤ 3 :=
  windowBlockCount_le_three c₀ c₁ n

/-- Starting row index of the target window block in `ofWindow` equals `r₀`. -/
theorem ofWindow_rowStart_rowIdx :
    (ofWindow hr₀ hr₁ hc₀ hc₁).rowStart (ofWindowRowIdx hr₀ hr₁ hc₀ hc₁) = r₀ :=
  sum_Iio_windowBlockSize_idx r₀ r₁ m

/-- Starting column index of the target window block in `ofWindow` equals `c₀`. -/
theorem ofWindow_colStart_colIdx :
    (ofWindow hr₀ hr₁ hc₀ hc₁).colStart (ofWindowColIdx hr₀ hr₁ hc₀ hc₁) = c₀ :=
  sum_Iio_windowBlockSize_idx c₀ c₁ n

/-- Height of the target window block in `ofWindow` equals `r₁ - r₀`. -/
theorem ofWindow_rowHeights_rowIdx :
    (ofWindow hr₀ hr₁ hc₀ hc₁).rowHeights (ofWindowRowIdx hr₀ hr₁ hc₀ hc₁) = r₁ - r₀ :=
  windowBlockSize_idx r₀ r₁ m

/-- Width of the target window block in `ofWindow` equals `c₁ - c₀`. -/
theorem ofWindow_colWidths_colIdx :
    (ofWindow hr₀ hr₁ hc₀ hc₁).colWidths (ofWindowColIdx hr₀ hr₁ hc₀ hc₁) = c₁ - c₀ :=
  windowBlockSize_idx c₀ c₁ n

end OfWindow
end WindowPartition

section BlocksAndFrames
variable {m n : ℕ} {α : Type*}

/-- The `(i, j)`-th submatrix block of `A : Matrix (Fin m) (Fin n) α` induced by `P`. -/
def block (P : BlockPartition m n) (A : Matrix (Fin m) (Fin n) α)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    Matrix (Fin (P.rowHeights i)) (Fin (P.colWidths j)) α :=
  A.submatrix
    (fun r ↦ ⟨P.rowStart i + r.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (P.rowStart_add_rowHeights_le i)⟩)
    (fun c ↦ ⟨P.colStart j + c.1,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) (P.colStart_add_colWidths_le j)⟩)

lemma block_def (P : BlockPartition m n) (A : Matrix (Fin m) (Fin n) α)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    P.block A i j = A.submatrix
      (fun r ↦ ⟨P.rowStart i + r.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (P.rowStart_add_rowHeights_le i)⟩)
      (fun c ↦ ⟨P.colStart j + c.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) (P.colStart_add_colWidths_le j)⟩) := rfl

@[simp, grind =] theorem block_apply (P : BlockPartition m n) (A : Matrix (Fin m) (Fin n) α)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks)
    (r : Fin (P.rowHeights i)) (c : Fin (P.colWidths j)) :
    P.block A i j r c =
      A ⟨P.rowStart i + r.1,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) (P.rowStart_add_rowHeights_le i)⟩
        ⟨P.colStart j + c.1,
          Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) (P.colStart_add_colWidths_le j)⟩ := rfl

/-- Any block of `BlockPartition.trivial` coincides entrywise with `A`. -/
theorem trivial_block (A : Matrix (Fin m) (Fin n) α) (hm : 0 < m) (hn : 0 < n)
    (i : Fin (trivial hm hn).rowBlocks) (j : Fin (trivial hm hn).colBlocks)
    (r : Fin ((trivial hm hn).rowHeights i)) (c : Fin ((trivial hm hn).colWidths j)) :
    (trivial hm hn).block A i j r c = A r c := by
  simp [block_apply]; rfl

/-- Frame `fr(A_{i,j}) ⊆ {top, bottom, left, right}` of block `(i, j)` in `P`. -/
def frame (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    Finset FrameSide :=
  Finset.univ.filter fun s ↦ (s = .top ∧ i.1 = 0) ∨ (s = .bottom ∧ i.1 + 1 = P.rowBlocks) ∨
    (s = .left ∧ j.1 = 0) ∨ (s = .right ∧ j.1 + 1 = P.colBlocks)

lemma frame_def (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    P.frame i j = Finset.univ.filter fun s ↦ (s = .top ∧ i.1 = 0) ∨
      (s = .bottom ∧ i.1 + 1 = P.rowBlocks) ∨ (s = .left ∧ j.1 = 0) ∨
      (s = .right ∧ j.1 + 1 = P.colBlocks) := rfl

@[simp, grind =] theorem mem_frame_iff (P : BlockPartition m n) (i : Fin P.rowBlocks)
    (j : Fin P.colBlocks) (s : FrameSide) :
    s ∈ P.frame i j ↔ (s = .top ∧ i.1 = 0) ∨ (s = .bottom ∧ i.1 + 1 = P.rowBlocks) ∨
      (s = .left ∧ j.1 = 0) ∨ (s = .right ∧ j.1 + 1 = P.colBlocks) := by
  simp [frame]

/-- Membership of `.top` in `P.frame i j` characterizes the top block row `i.1 = 0`. -/
theorem top_mem_frame_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    .top ∈ P.frame i j ↔ i.1 = 0 := by simp

/-- Membership of `.bottom` in `P.frame i j` characterizes the bottom block row. -/
theorem bottom_mem_frame_iff (P : BlockPartition m n) (i : Fin P.rowBlocks)
    (j : Fin P.colBlocks) : .bottom ∈ P.frame i j ↔ i.1 + 1 = P.rowBlocks := by simp

/-- Membership of `.left` in `P.frame i j` characterizes the leftmost block column `j.1 = 0`. -/
theorem left_mem_frame_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    .left ∈ P.frame i j ↔ j.1 = 0 := by simp

/-- Membership of `.right` in `P.frame i j` characterizes the rightmost block column. -/
theorem right_mem_frame_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    .right ∈ P.frame i j ↔ j.1 + 1 = P.colBlocks := by simp

/-- `.top ∈ P.frame i j` if and only if block `(i, j)` starts at row `0`. -/
theorem top_mem_frame_iff_rowStart_eq_zero (P : BlockPartition m n)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) : .top ∈ P.frame i j ↔ P.rowStart i = 0 := by
  rw [top_mem_frame_iff, P.rowStart_eq_zero_iff]

/-- `.bottom ∈ P.frame i j` if and only if block `(i, j)` ends at row `m`. -/
theorem bottom_mem_frame_iff_rowStart_add_eq (P : BlockPartition m n)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    .bottom ∈ P.frame i j ↔ P.rowStart i + P.rowHeights i = m := by
  rw [bottom_mem_frame_iff, P.rowStart_add_rowHeights_eq_iff]

/-- `.left ∈ P.frame i j` if and only if block `(i, j)` starts at column `0`. -/
theorem left_mem_frame_iff_colStart_eq_zero (P : BlockPartition m n)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) : .left ∈ P.frame i j ↔ P.colStart j = 0 := by
  rw [left_mem_frame_iff, P.colStart_eq_zero_iff]

/-- `.right ∈ P.frame i j` if and only if block `(i, j)` ends at column `n`. -/
theorem right_mem_frame_iff_colStart_add_eq (P : BlockPartition m n)
    (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    .right ∈ P.frame i j ↔ P.colStart j + P.colWidths j = n := by
  rw [right_mem_frame_iff, P.colStart_add_colWidths_eq_iff]

/-- A block's frame covers all four sides if and only if the partition is `1 × 1`. -/
theorem frame_eq_univ_iff (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks) :
    P.frame i j = Finset.univ ↔ P.rowBlocks = 1 ∧ P.colBlocks = 1 := by
  constructor
  · intro h
    have ht : i.1 = 0 := (P.top_mem_frame_iff i j).mp (h ▸ Finset.mem_univ _)
    have hb : i.1 + 1 = P.rowBlocks := (P.bottom_mem_frame_iff i j).mp (h ▸ Finset.mem_univ _)
    have hl : j.1 = 0 := (P.left_mem_frame_iff i j).mp (h ▸ Finset.mem_univ _)
    have hr : j.1 + 1 = P.colBlocks := (P.right_mem_frame_iff i j).mp (h ▸ Finset.mem_univ _)
    omega
  · rintro ⟨hr, hc⟩; ext s
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 0 := by omega
    cases s <;> simp [hi, hj, hr, hc]

/-- Any block of `BlockPartition.trivial` has full frame `Finset.univ`. -/
@[simp, grind =] theorem trivial_frame (hm : 0 < m) (hn : 0 < n)
    (i : Fin (trivial hm hn).rowBlocks) (j : Fin (trivial hm hn).colBlocks) :
    (trivial hm hn).frame i j = Finset.univ := by
  rw [frame_eq_univ_iff]; exact ⟨rfl, rfl⟩

end BlocksAndFrames
end BlockPartition

section OverlappingDefs
variable {m n m' n' m'' n'' : ℕ} {α : Type*}

/-- Dimension-heterogeneous equality of two finite matrices `M` (`m × n`) and `N` (`m' × n'`). -/
def EqualBlock (M : Matrix (Fin m) (Fin n) α) (N : Matrix (Fin m') (Fin n') α) : Prop :=
  ∃ (hm : m = m') (hn : n = n'), ∀ (r : Fin m) (c : Fin n), M r c = N (r.cast hm) (c.cast hn)

lemma equalBlock_def (M : Matrix (Fin m) (Fin n) α) (N : Matrix (Fin m') (Fin n') α) :
    EqualBlock M N ↔ ∃ (hm : m = m') (hn : n = n'),
      ∀ (r : Fin m) (c : Fin n), M r c = N (r.cast hm) (c.cast hn) := Iff.rfl

/-- `EqualBlock` agrees with equality in the variable-dimension sigma type. -/
theorem equalBlock_iff_sigma (M : Matrix (Fin m) (Fin n) α) (N : Matrix (Fin m') (Fin n') α) :
    EqualBlock M N ↔
      (⟨(m, n), M⟩ : Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α) = ⟨(m', n'), N⟩ := by
  constructor
  · rintro ⟨rfl, rfl, h⟩; congr 1; ext r c; exact h r c
  · intro h; cases h; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩

/-- On matrices of identical static dimensions, `EqualBlock` reduces to equality. -/
@[simp, grind =] theorem equalBlock_self_iff (M N : Matrix (Fin m) (Fin n) α) :
    EqualBlock M N ↔ M = N := by
  constructor
  · rintro ⟨_, _, h⟩; ext r c; exact h r c
  · intro h; subst h; exact ⟨rfl, rfl, fun _ _ ↦ rfl⟩

/-- Reflexivity of `EqualBlock`. -/
theorem EqualBlock.refl (M : Matrix (Fin m) (Fin n) α) : EqualBlock M M :=
  ⟨rfl, rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of `EqualBlock`. -/
theorem EqualBlock.symm {M : Matrix (Fin m) (Fin n) α} {N : Matrix (Fin m') (Fin n') α}
    (h : EqualBlock M N) : EqualBlock N M := by
  rcases h with ⟨rfl, rfl, h⟩; exact ⟨rfl, rfl, fun r c ↦ (h r c).symm⟩

/-- Transitivity of `EqualBlock`. -/
theorem EqualBlock.trans {M : Matrix (Fin m) (Fin n) α} {N : Matrix (Fin m') (Fin n') α}
    {K : Matrix (Fin m'') (Fin n'') α}
    (h₁ : EqualBlock M N) (h₂ : EqualBlock N K) : EqualBlock M K := by
  rcases h₁ with ⟨rfl, rfl, h₁⟩; rcases h₂ with ⟨rfl, rfl, h₂⟩
  exact ⟨rfl, rfl, fun r c ↦ (h₁ r c).trans (h₂ r c)⟩

/-- Decidability of `EqualBlock` when entries have decidable equality. -/
instance instDecidableEqualBlock [DecidableEq α]
    (M : Matrix (Fin m) (Fin n) α) (N : Matrix (Fin m') (Fin n') α) : Decidable (EqualBlock M N) :=
  if hm : m = m' then
    if hn : n = n' then by
      subst hm; subst hn; exact decidable_of_iff (M = N) (equalBlock_self_iff M N).symm
    else isFalse fun ⟨_, hn', _⟩ ↦ hn hn'
  else isFalse fun ⟨hm', _, _⟩ ↦ hm hm'

/-- Two matrices `A` and `B` overlap if they have equal blocks whose frames cover all four sides. -/
def IsOverlapping (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) : Prop :=
  ∃ (P₁ : BlockPartition m n) (P₂ : BlockPartition m' n') (i : Fin P₁.rowBlocks)
    (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
    EqualBlock (P₁.block A i j) (P₂.block B i' j') ∧ P₁.frame i j ∪ P₂.frame i' j' = Finset.univ

lemma isOverlapping_def (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) :
    IsOverlapping A B ↔ ∃ (P₁ : BlockPartition m n) (P₂ : BlockPartition m' n')
      (i : Fin P₁.rowBlocks) (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks)
      (j' : Fin P₂.colBlocks), EqualBlock (P₁.block A i j) (P₂.block B i' j') ∧
        P₁.frame i j ∪ P₂.frame i' j' = Finset.univ := Iff.rfl

/-- Overlap of matrices is symmetric. -/
theorem IsOverlapping.symm {A : Matrix (Fin m) (Fin n) α} {B : Matrix (Fin m') (Fin n') α}
    (h : IsOverlapping A B) : IsOverlapping B A := by
  rcases h with ⟨P₁, P₂, i, j, i', j', heq, hfr⟩
  exact ⟨P₂, P₁, i', j', i, j, heq.symm, by rw [Finset.union_comm]; exact hfr⟩

/-- Symmetry equivalence for `IsOverlapping`. -/
theorem isOverlapping_comm (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) :
    IsOverlapping A B ↔ IsOverlapping B A :=
  ⟨IsOverlapping.symm, IsOverlapping.symm⟩

/-- A matrix `A` is self-overlapping if it admits a non-trivial overlap with itself having distinct
block starting coordinates `(P₁.rowStart i, P₁.colStart j) ≠ (P₂.rowStart i', P₂.colStart j')`. -/
def IsSelfOverlapping (A : Matrix (Fin m) (Fin n) α) : Prop :=
  ∃ (P₁ P₂ : BlockPartition m n) (i : Fin P₁.rowBlocks) (j : Fin P₁.colBlocks)
    (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
    EqualBlock (P₁.block A i j) (P₂.block A i' j') ∧
    P₁.frame i j ∪ P₂.frame i' j' = Finset.univ ∧
    (P₁.rowStart i, P₁.colStart j) ≠ (P₂.rowStart i', P₂.colStart j')

lemma isSelfOverlapping_def (A : Matrix (Fin m) (Fin n) α) :
    IsSelfOverlapping A ↔ ∃ (P₁ P₂ : BlockPartition m n) (i : Fin P₁.rowBlocks)
      (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
      EqualBlock (P₁.block A i j) (P₂.block A i' j') ∧
      P₁.frame i j ∪ P₂.frame i' j' = Finset.univ ∧
      (P₁.rowStart i, P₁.colStart j) ≠ (P₂.rowStart i', P₂.colStart j') := Iff.rfl

/-- Every self-overlapping matrix overlaps with itself. -/
theorem IsSelfOverlapping.isOverlapping {A : Matrix (Fin m) (Fin n) α}
    (h : IsSelfOverlapping A) : IsOverlapping A A := by
  rcases h with ⟨P₁, P₂, i, j, i', j', heq, hfr, _⟩
  exact ⟨P₁, P₂, i, j, i', j', heq, hfr⟩

/-- Two matrices `A` and `B` are strong non-overlapping if they are not overlapping. -/
def IsStrongNonOverlapping (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) :
    Prop := ¬ IsOverlapping A B

lemma isStrongNonOverlapping_def (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) : IsStrongNonOverlapping A B ↔ ¬ IsOverlapping A B := Iff.rfl

@[simp, grind =] theorem isStrongNonOverlapping_iff (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) : IsStrongNonOverlapping A B ↔ ¬ IsOverlapping A B := Iff.rfl

/-- Universal quantifier formulation of `IsStrongNonOverlapping`. -/
theorem isStrongNonOverlapping_iff_forall (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) :
    IsStrongNonOverlapping A B ↔
      ∀ (P₁ : BlockPartition m n) (P₂ : BlockPartition m' n') (i : Fin P₁.rowBlocks)
        (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
        EqualBlock (P₁.block A i j) (P₂.block B i' j') →
          P₁.frame i j ∪ P₂.frame i' j' ≠ Finset.univ := by
  rw [isStrongNonOverlapping_iff, isOverlapping_def]; push Not; rfl

/-- Strong non-overlappingness of matrix pairs is symmetric. -/
theorem IsStrongNonOverlapping.symm {A : Matrix (Fin m) (Fin n) α}
    {B : Matrix (Fin m') (Fin n') α} (h : IsStrongNonOverlapping A B) :
    IsStrongNonOverlapping B A := mt IsOverlapping.symm h

/-- Symmetry equivalence for `IsStrongNonOverlapping`. -/
theorem isStrongNonOverlapping_comm (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) : IsStrongNonOverlapping A B ↔ IsStrongNonOverlapping B A :=
  ⟨IsStrongNonOverlapping.symm, IsStrongNonOverlapping.symm⟩

/-- A set `S` of variable-dimension matrices is strong non-overlapping if no member is
self-overlapping and every pair of distinct members is strong non-overlapping. -/
def IsStrongNonOverlappingSet (S : Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α)) : Prop :=
  (∀ x ∈ S, ¬ IsSelfOverlapping x.2) ∧ (∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsStrongNonOverlapping x.2 y.2)

lemma isStrongNonOverlappingSet_def (S : Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α)) :
    IsStrongNonOverlappingSet S ↔ (∀ x ∈ S, ¬ IsSelfOverlapping x.2) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsStrongNonOverlapping x.2 y.2) := Iff.rfl

@[simp, grind =] theorem isStrongNonOverlappingSet_iff
    (S : Set (Σ d : ℕ × ℕ, Matrix (Fin d.1) (Fin d.2) α)) :
    IsStrongNonOverlappingSet S ↔ (∀ x ∈ S, ¬ IsSelfOverlapping x.2) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsStrongNonOverlapping x.2 y.2) := Iff.rfl

end OverlappingDefs

section RowWords
variable {m h s : ℕ} {α : Type*}

/-- The `r`-th row of an `m × s` matrix `M` viewed as a finite word `List α` of length `s`. -/
def rowWord (M : Matrix (Fin m) (Fin s) α) (r : Fin m) : List α :=
  List.ofFn (M r)

lemma rowWord_def (M : Matrix (Fin m) (Fin s) α) (r : Fin m) :
    rowWord M r = List.ofFn (M r) := rfl

@[simp, grind =] theorem length_rowWord (M : Matrix (Fin m) (Fin s) α) (r : Fin m) :
    (rowWord M r).length = s := by
  simp [rowWord]

/-- Sending an `m × s` matrix to its row-word function `Fin m → List α` is injective. -/
theorem rowWord_injective :
    Function.Injective (rowWord (m := m) (s := s) (α := α)) := by
  intro M N hMN
  ext r c
  have hr := congr_fun hMN r
  simp only [rowWord, List.ofFn_inj] at hr
  exact congr_fun hr c

/-- Two `m × s` matrices are equal if all of their row words coincide. -/
theorem eq_of_forall_rowWord_eq {M N : Matrix (Fin m) (Fin s) α}
    (h : ∀ r : Fin m, rowWord M r = rowWord N r) : M = N :=
  rowWord_injective (funext h)

/-- When `c₁ ≤ s`, the contiguous subword `((rowWord M r).drop c₀).take (c₁ - c₀)` agrees with the
word of entries `M r (c₀ + k)` for `k : Fin (c₁ - c₀)`. -/
theorem take_drop_rowWord (M : Matrix (Fin m) (Fin s) α) (r : Fin m) {c₀ c₁ : ℕ} (hc₁ : c₁ ≤ s) :
    ((rowWord M r).drop c₀).take (c₁ - c₀) =
      List.ofFn (fun k : Fin (c₁ - c₀) ↦
        M r ⟨c₀ + k.1, Nat.lt_of_lt_of_le (by omega) hc₁⟩) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, length_rowWord, List.length_ofFn]
    exact Nat.min_eq_left (Nat.sub_le_sub_right hc₁ c₀)
  · intro k hk₁ hk₂
    simp [rowWord]

/-- Construct an `h × s` matrix whose `i`-th row is the length-`s` word `rows i`. -/
def ofRowWords (rows : Fin h → List α) (hlen : ∀ i, (rows i).length = s) :
    Matrix (Fin h) (Fin s) α :=
  Matrix.of fun i j ↦ (rows i)[j.1]'(by rw [hlen i]; exact j.2)

lemma ofRowWords_def (rows : Fin h → List α) (hlen : ∀ i, (rows i).length = s) :
    ofRowWords rows hlen =
      Matrix.of fun i j ↦ (rows i)[j.1]'(by rw [hlen i]; exact j.2) := rfl

@[simp, grind =] theorem ofRowWords_apply (rows : Fin h → List α)
    (hlen : ∀ i, (rows i).length = s) (i : Fin h) (j : Fin s) :
    ofRowWords rows hlen i j = (rows i)[j.1]'(by rw [hlen i]; exact j.2) := rfl

@[simp, grind =] theorem rowWord_ofRowWords (rows : Fin h → List α)
    (hlen : ∀ i, (rows i).length = s) (i : Fin h) :
    rowWord (ofRowWords rows hlen) i = rows i := by
  apply List.ext_getElem
  · simp [hlen i]
  · intro k hk₁ hk₂
    simp [rowWord]

@[simp, grind =] theorem ofRowWords_rowWord (M : Matrix (Fin h) (Fin s) α)
    (hlen : ∀ i, (rowWord M i).length = s) :
    ofRowWords (rowWord M) hlen = M := by
  apply eq_of_forall_rowWord_eq
  intro i
  simp

end RowWords

end Papers.arxiv_2204_09365
