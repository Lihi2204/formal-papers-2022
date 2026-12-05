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

public import Papers.arxiv_2204_09365.Defs

/-!
# Window Characterizations, Three-by-Three Reduction, Decidability, and Overlap Examples

Structural characterizations, decidability instances, and concrete matrix examples for overlapping,
self-overlapping, and strong non-overlapping matrices (`arXiv:2204.09365`, Section 2):

1. **Coordinate-window characterization and `≤ 3 × ≤ 3` reduction (`WindowOverlaps`,
   `isOverlapping_iff_exists_window`, `isOverlapping_iff_exists_threeByThree`)**:
   equivalence between block-partition overlap and matching rectangular coordinate windows touching
   all four matrix borders, showing every overlap is witnessed by partitions with at most `3` row
   blocks and at most `3` column blocks, together with row-slice extraction
   `WindowOverlaps.take_drop_rowWord_eq`.
2. **Self-overlap and submatrix containment (`isSelfOverlapping_iff_proper_block`,
   `isSelfOverlapping_iff_exists_window`, `isOverlapping_of_contained`,
   `isOverlapping_of_submatrix`)**:
   equivalence between shifted self-overlap and full-frame equal-block self-overlap where at least
   one partition is not `1 × 1`, and proof that complete submatrix containment forces matrix
   overlap.
3. **Computable decidability (`instDecidableIsOverlapping`, `instDecidableIsSelfOverlapping`,
   `instDecidableIsStrongNonOverlapping`)**:
   bounded rectangular window search over finite dimensions when entries have decidable equality.
4. **Concrete frame and matrix examples**:
   exact frame evaluations on `1 × 3` and `3 × 3` partitions and verification of all five
   quaternary matrix overlap/non-overlap examples and self-overlap witnesses.

## Main declarations

- `Papers.arxiv_2204_09365.WindowOverlaps`,
  `Papers.arxiv_2204_09365.WindowOverlaps.take_drop_rowWord_eq`.
- `Papers.arxiv_2204_09365.isOverlapping_iff_exists_window`,
  `Papers.arxiv_2204_09365.isOverlapping_iff_exists_threeByThree`.
- `Papers.arxiv_2204_09365.isSelfOverlapping_iff_proper_block`,
  `Papers.arxiv_2204_09365.isSelfOverlapping_iff_exists_window`,
  `Papers.arxiv_2204_09365.isOverlapping_of_contained`,
  `Papers.arxiv_2204_09365.isOverlapping_of_submatrix`.
- `Papers.arxiv_2204_09365.instDecidableIsOverlapping`,
  `Papers.arxiv_2204_09365.instDecidableIsSelfOverlapping`,
  `Papers.arxiv_2204_09365.instDecidableIsStrongNonOverlapping`.
- `Papers.arxiv_2204_09365.BlockPartition.frame_one_by_three`,
  `Papers.arxiv_2204_09365.BlockPartition.frame_three_by_three`,
  `Papers.arxiv_2204_09365.exampleA`, `Papers.arxiv_2204_09365.exampleB₁`–`exampleB₅`,
  `Papers.arxiv_2204_09365.isOverlapping_exampleA_exampleB₁`,
  `Papers.arxiv_2204_09365.isOverlapping_exampleA_exampleB₂`,
  `Papers.arxiv_2204_09365.isOverlapping_exampleA_exampleB₃`,
  `Papers.arxiv_2204_09365.isOverlapping_exampleA₄_exampleB₄`,
  `Papers.arxiv_2204_09365.isStrongNonOverlapping_exampleA_exampleB₅`.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, lines 109–346) of
`Revision_for_AFL_2023.tex` (`arXiv:2204.09365`):
- Frame examples for `1 × 3` and `3 × 3` partitions (lines 109–129):
  `BlockPartition.frame_one_by_three`, `BlockPartition.frame_three_by_three`.
- Self-overlap proper-partition equivalence (lines 146–148): `isSelfOverlapping_iff_proper_block`,
  `isSelfOverlapping_iff_exists_window`.
- Five overlap and non-overlap examples over `{0, 1, 2, 3}` (lines 153–272): `exampleA`,
  `exampleB₁`–`exampleB₅`, `exampleA₄`, `example₁_witness`, `isOverlapping_exampleA_exampleB₁`,
  `example₂_witness`, `isOverlapping_exampleA_exampleB₂`, `example₃_first_partition_fails`,
  `example₃_second_partition_succeeds`, `isOverlapping_exampleA_exampleB₃`,
  `isOverlapping_of_threeByThree_center`, `isOverlapping_exampleA₄_exampleB₄`,
  `example₅_first_block_fails`, `isStrongNonOverlapping_exampleA_exampleB₅`.
- Least fine block partition and `≤ 3 × ≤ 3` reduction (, lines 274–283):
  `WindowOverlaps`, `isOverlapping_iff_exists_window`, `isOverlapping_iff_exists_threeByThree`.
- Complete containment implies overlap (lines 289–295): `isOverlapping_of_contained`,
  `isOverlapping_of_submatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_09365

section WindowAndStructural
variable {m n m' n' : ℕ} {α : Type*}

/-- Nonempty matching rectangular submatrices `[r₀, r₁) × [c₀, c₁)` of `A` and
`[r₀', r₁') × [c₀', c₁')` of `B` whose combined borders cover all four matrix sides. -/
def WindowOverlaps (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α)
    (r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ) : Prop :=
  r₀ < r₁ ∧ r₁ ≤ m ∧ c₀ < c₁ ∧ c₁ ≤ n ∧ r₀' < r₁' ∧ r₁' ≤ m' ∧ c₀' < c₁' ∧ c₁' ≤ n' ∧
  r₁ - r₀ = r₁' - r₀' ∧ c₁ - c₀ = c₁' - c₀' ∧ (r₀ = 0 ∨ r₀' = 0) ∧ (r₁ = m ∨ r₁' = m') ∧
  (c₀ = 0 ∨ c₀' = 0) ∧ (c₁ = n ∨ c₁' = n') ∧
  ∀ (dr dc : ℕ) (hdr : r₀ + dr < m) (hdc : c₀ + dc < n) (hdr' : r₀' + dr < m')
    (hdc' : c₀' + dc < n'), dr < r₁ - r₀ → dc < c₁ - c₀ →
      A ⟨r₀ + dr, hdr⟩ ⟨c₀ + dc, hdc⟩ = B ⟨r₀' + dr, hdr'⟩ ⟨c₀' + dc, hdc'⟩

lemma windowOverlaps_def (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α)
    (r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ) :
    WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' ↔
      r₀ < r₁ ∧ r₁ ≤ m ∧ c₀ < c₁ ∧ c₁ ≤ n ∧ r₀' < r₁' ∧ r₁' ≤ m' ∧ c₀' < c₁' ∧ c₁' ≤ n' ∧
      r₁ - r₀ = r₁' - r₀' ∧ c₁ - c₀ = c₁' - c₀' ∧ (r₀ = 0 ∨ r₀' = 0) ∧ (r₁ = m ∨ r₁' = m') ∧
      (c₀ = 0 ∨ c₀' = 0) ∧ (c₁ = n ∨ c₁' = n') ∧
      ∀ (dr dc : ℕ) (hdr : r₀ + dr < m) (hdc : c₀ + dc < n) (hdr' : r₀' + dr < m')
        (hdc' : c₀' + dc < n'), dr < r₁ - r₀ → dc < c₁ - c₀ →
          A ⟨r₀ + dr, hdr⟩ ⟨c₀ + dc, hdc⟩ = B ⟨r₀' + dr, hdr'⟩ ⟨c₀' + dc, hdc'⟩ := Iff.rfl

/-- Symmetry of `WindowOverlaps`. -/
theorem WindowOverlaps.symm {A : Matrix (Fin m) (Fin n) α} {B : Matrix (Fin m') (Fin n') α}
    {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ} (h : WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁') :
    WindowOverlaps B A r₀' r₁' c₀' c₁' r₀ r₁ c₀ c₁ := by
  rcases h with ⟨hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', heqh, heqw, ht, hb, hl, hr, hent⟩
  exact ⟨hr₀', hr₁', hc₀', hc₁', hr₀, hr₁, hc₀, hc₁, heqh.symm, heqw.symm, ht.symm, hb.symm,
    hl.symm, hr.symm, fun dr dc hdr' hdc' hdr hdc hdr_lt hdc_lt ↦
      (hent dr dc hdr hdc hdr' hdc' (heqh ▸ hdr_lt) (heqw ▸ hdc_lt)).symm⟩

/-- Under `WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁'`, every overlapping row offset
`dr < r₁ - r₀` induces equal contiguous slices on `rowWord A` and `rowWord B`. -/
theorem WindowOverlaps.take_drop_rowWord_eq {A : Matrix (Fin m) (Fin n) α}
    {B : Matrix (Fin m') (Fin n') α} {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ}
    (hw : WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁')
    {dr : ℕ} (hdr_lt : dr < r₁ - r₀) (hdr : r₀ + dr < m) (hdr' : r₀' + dr < m') :
    ((rowWord A ⟨r₀ + dr, hdr⟩).drop c₀).take (c₁ - c₀) =
      ((rowWord B ⟨r₀' + dr, hdr'⟩).drop c₀').take (c₁' - c₀') := by
  rcases hw with ⟨_, _, _, hc₁, _, _, _, hc₁', _, heqw, _, _, _, _, hent⟩
  rw [take_drop_rowWord A ⟨r₀ + dr, hdr⟩ hc₁, take_drop_rowWord B ⟨r₀' + dr, hdr'⟩ hc₁']
  apply List.ext_getElem
  · simp [heqw]
  · intro dc hdc₁ hdc₂
    simp only [List.getElem_ofFn]
    have hdc_lt : dc < c₁ - c₀ := by simpa using hdc₁
    exact hent dr dc hdr (by omega) hdr' (by omega) hdr_lt hdc_lt

private lemma mem_union_of_eq_univ {s₁ s₂ : Finset FrameSide}
    (h : s₁ ∪ s₂ = Finset.univ) (x : FrameSide) : x ∈ s₁ ∪ s₂ := h ▸ Finset.mem_univ x

private lemma windowOverlaps_of_blocks {A : Matrix (Fin m) (Fin n) α}
    {B : Matrix (Fin m') (Fin n') α} {P₁ : BlockPartition m n} {P₂ : BlockPartition m' n'}
    {i : Fin P₁.rowBlocks} {j : Fin P₁.colBlocks} {i' : Fin P₂.rowBlocks} {j' : Fin P₂.colBlocks}
    (heq : EqualBlock (P₁.block A i j) (P₂.block B i' j'))
    (hfr : P₁.frame i j ∪ P₂.frame i' j' = Finset.univ) :
    WindowOverlaps A B (P₁.rowStart i) (P₁.rowStart i + P₁.rowHeights i)
      (P₁.colStart j) (P₁.colStart j + P₁.colWidths j)
      (P₂.rowStart i') (P₂.rowStart i' + P₂.rowHeights i')
      (P₂.colStart j') (P₂.colStart j' + P₂.colWidths j') := by
  rcases heq with ⟨hm, hn, heq⟩
  refine ⟨Nat.lt_add_of_pos_right (P₁.rowHeights_pos i), P₁.rowStart_add_rowHeights_le i,
    Nat.lt_add_of_pos_right (P₁.colWidths_pos j), P₁.colStart_add_colWidths_le j,
    Nat.lt_add_of_pos_right (P₂.rowHeights_pos i'), P₂.rowStart_add_rowHeights_le i',
    Nat.lt_add_of_pos_right (P₂.colWidths_pos j'), P₂.colStart_add_colWidths_le j',
    by omega, by omega, ?_, ?_, ?_, ?_, fun dr dc _ _ _ _ _ _ ↦ by
      simpa [BlockPartition.block_apply] using heq ⟨dr, by omega⟩ ⟨dc, by omega⟩⟩
  · simpa [P₁.top_mem_frame_iff_rowStart_eq_zero, P₂.top_mem_frame_iff_rowStart_eq_zero] using
      mem_union_of_eq_univ hfr .top
  · simpa [P₁.bottom_mem_frame_iff_rowStart_add_eq,
      P₂.bottom_mem_frame_iff_rowStart_add_eq] using mem_union_of_eq_univ hfr .bottom
  · simpa [P₁.left_mem_frame_iff_colStart_eq_zero, P₂.left_mem_frame_iff_colStart_eq_zero] using
      mem_union_of_eq_univ hfr .left
  · simpa [P₁.right_mem_frame_iff_colStart_add_eq,
      P₂.right_mem_frame_iff_colStart_add_eq] using mem_union_of_eq_univ hfr .right

open BlockPartition in
private lemma threeByThree_of_window {A : Matrix (Fin m) (Fin n) α}
    {B : Matrix (Fin m') (Fin n') α} {r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' : ℕ}
    (hw : WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁') :
    ∃ (P₁ : BlockPartition m n) (P₂ : BlockPartition m' n') (i : Fin P₁.rowBlocks)
      (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
      P₁.rowBlocks ≤ 3 ∧ P₁.colBlocks ≤ 3 ∧ P₂.rowBlocks ≤ 3 ∧ P₂.colBlocks ≤ 3 ∧
      EqualBlock (P₁.block A i j) (P₂.block B i' j') ∧
      P₁.frame i j ∪ P₂.frame i' j' = Finset.univ ∧
      P₁.rowStart i = r₀ ∧ P₁.colStart j = c₀ ∧ P₂.rowStart i' = r₀' ∧ P₂.colStart j' = c₀' := by
  rcases hw with ⟨hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', heqh, heqw, ht, hb, hl, hr, hent⟩
  let P₁ := ofWindow hr₀ hr₁ hc₀ hc₁
  let P₂ := ofWindow hr₀' hr₁' hc₀' hc₁'
  let i := ofWindowRowIdx hr₀ hr₁ hc₀ hc₁
  let j := ofWindowColIdx hr₀ hr₁ hc₀ hc₁
  let i' := ofWindowRowIdx hr₀' hr₁' hc₀' hc₁'
  let j' := ofWindowColIdx hr₀' hr₁' hc₀' hc₁'
  have hrs₁ := ofWindow_rowStart_rowIdx hr₀ hr₁ hc₀ hc₁
  have hcs₁ := ofWindow_colStart_colIdx hr₀ hr₁ hc₀ hc₁
  have hrh₁ := ofWindow_rowHeights_rowIdx hr₀ hr₁ hc₀ hc₁
  have hcw₁ := ofWindow_colWidths_colIdx hr₀ hr₁ hc₀ hc₁
  have hrs₂ := ofWindow_rowStart_rowIdx hr₀' hr₁' hc₀' hc₁'
  have hcs₂ := ofWindow_colStart_colIdx hr₀' hr₁' hc₀' hc₁'
  have hrh₂ := ofWindow_rowHeights_rowIdx hr₀' hr₁' hc₀' hc₁'
  have hcw₂ := ofWindow_colWidths_colIdx hr₀' hr₁' hc₀' hc₁'
  refine ⟨P₁, P₂, i, j, i', j', ofWindow_rowBlocks_le hr₀ hr₁ hc₀ hc₁,
    ofWindow_colBlocks_le hr₀ hr₁ hc₀ hc₁, ofWindow_rowBlocks_le hr₀' hr₁' hc₀' hc₁',
    ofWindow_colBlocks_le hr₀' hr₁' hc₀' hc₁',
    ⟨hrh₁.trans (heqh.trans hrh₂.symm), hcw₁.trans (heqw.trans hcw₂.symm), fun r c ↦ ?_⟩,
    ?_, hrs₁, hcs₁, hrs₂, hcs₂⟩
  · have hdr_lt : r.1 < r₁ - r₀ := by rw [← hrh₁]; exact r.2
    have hdc_lt : c.1 < c₁ - c₀ := by rw [← hcw₁]; exact c.2
    rw [block_apply, block_apply]
    convert hent r.1 c.1 (by omega) (by omega) (by omega) (by omega) hdr_lt hdc_lt using 2 <;>
      exact Fin.ext (by simp [P₁, P₂, i, j, i', j', hrs₁, hcs₁, hrs₂, hcs₂])
  · rw [Finset.eq_univ_iff_forall]
    intro s
    cases s
    · rw [Finset.mem_union, P₁.top_mem_frame_iff_rowStart_eq_zero,
        P₂.top_mem_frame_iff_rowStart_eq_zero, hrs₁, hrs₂]
      exact ht
    · rw [Finset.mem_union, P₁.bottom_mem_frame_iff_rowStart_add_eq,
        P₂.bottom_mem_frame_iff_rowStart_add_eq, hrs₁, hrh₁, hrs₂, hrh₂]
      omega
    · rw [Finset.mem_union, P₁.left_mem_frame_iff_colStart_eq_zero,
        P₂.left_mem_frame_iff_colStart_eq_zero, hcs₁, hcs₂]
      exact hl
    · rw [Finset.mem_union, P₁.right_mem_frame_iff_colStart_add_eq,
        P₂.right_mem_frame_iff_colStart_add_eq, hcs₁, hcw₁, hcs₂, hcw₂]
      omega

/-- Matrices `A` and `B` overlap if and only if they admit a `WindowOverlaps` witness. -/
theorem isOverlapping_iff_exists_window (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) :
    IsOverlapping A B ↔
      ∃ r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁', WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' := by
  constructor
  · rintro ⟨P₁, P₂, i, j, i', j', heq, hfr⟩
    exact ⟨_, _, _, _, _, _, _, _, windowOverlaps_of_blocks heq hfr⟩
  · rintro ⟨r₀, r₁, c₀, c₁, r₀', r₁', c₀', c₁', hw⟩
    rcases threeByThree_of_window hw with ⟨P₁, P₂, i, j, i', j', _, _, _, _, heq, hfr, _⟩
    exact ⟨P₁, P₂, i, j, i', j', heq, hfr⟩

/-- Matrices `A` and `B` overlap if and only if they overlap via block partitions having at most
`3` row blocks and at most `3` column blocks. -/
theorem isOverlapping_iff_exists_threeByThree (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) :
    IsOverlapping A B ↔
      ∃ (P₁ : BlockPartition m n) (P₂ : BlockPartition m' n') (i : Fin P₁.rowBlocks)
        (j : Fin P₁.colBlocks) (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
        P₁.rowBlocks ≤ 3 ∧ P₁.colBlocks ≤ 3 ∧ P₂.rowBlocks ≤ 3 ∧ P₂.colBlocks ≤ 3 ∧
        EqualBlock (P₁.block A i j) (P₂.block B i' j') ∧
        P₁.frame i j ∪ P₂.frame i' j' = Finset.univ := by
  constructor
  · intro h
    rcases (isOverlapping_iff_exists_window A B).mp h with ⟨_, _, _, _, _, _, _, _, hw⟩
    rcases threeByThree_of_window hw with ⟨P₁, P₂, i, j, i', j', h1, h2, h3, h4, heq, hfr, _⟩
    exact ⟨P₁, P₂, i, j, i', j', h1, h2, h3, h4, heq, hfr⟩
  · rintro ⟨P₁, P₂, i, j, i', j', _, _, _, _, heq, hfr⟩
    exact ⟨P₁, P₂, i, j, i', j', heq, hfr⟩

private lemma axis_start_eq_iff_blocks_eq_one {total k₁ : ℕ} {s₁ s₂ l₁ l₂ : ℕ} {idx₁ : Fin k₁}
    (hs₁ : s₁ = 0 ↔ idx₁.1 = 0) (he₁ : s₁ + l₁ = total ↔ idx₁.1 + 1 = k₁)
    (hle₂ : s₂ + l₂ ≤ total) (hl : l₁ = l₂)
    (h0 : s₁ = 0 ∨ s₂ = 0) (hm : s₁ + l₁ = total ∨ s₂ + l₂ = total) : s₁ = s₂ ↔ k₁ = 1 := by
  constructor
  · intro heq
    have h1 := hs₁.mp (by omega)
    have h2 := he₁.mp (by omega)
    omega
  · intro hk
    have h1 := hs₁.mpr (by omega)
    have h2 := he₁.mpr (by omega)
    omega

/-- Under a full-frame equal-height self-overlap, `P₁.rowStart i = P₂.rowStart i'` holds if and
only if `P₁.rowBlocks = 1`. -/
theorem BlockPartition.rowStart_eq_iff_rowBlocks_eq_one {P₁ P₂ : BlockPartition m n}
    {i : Fin P₁.rowBlocks} {j : Fin P₁.colBlocks} {i' : Fin P₂.rowBlocks} {j' : Fin P₂.colBlocks}
    (hh : P₁.rowHeights i = P₂.rowHeights i')
    (hfr : P₁.frame i j ∪ P₂.frame i' j' = Finset.univ) :
    P₁.rowStart i = P₂.rowStart i' ↔ P₁.rowBlocks = 1 :=
  axis_start_eq_iff_blocks_eq_one (P₁.rowStart_eq_zero_iff i)
    (P₁.rowStart_add_rowHeights_eq_iff i) (P₂.rowStart_add_rowHeights_le i') hh
    (by simpa [P₁.top_mem_frame_iff_rowStart_eq_zero, P₂.top_mem_frame_iff_rowStart_eq_zero] using
      mem_union_of_eq_univ hfr .top)
    (by simpa [P₁.bottom_mem_frame_iff_rowStart_add_eq,
      P₂.bottom_mem_frame_iff_rowStart_add_eq] using mem_union_of_eq_univ hfr .bottom)

/-- Under a full-frame equal-width self-overlap, `P₁.colStart j = P₂.colStart j'` holds if and
only if `P₁.colBlocks = 1`. -/
theorem BlockPartition.colStart_eq_iff_colBlocks_eq_one {P₁ P₂ : BlockPartition m n}
    {i : Fin P₁.rowBlocks} {j : Fin P₁.colBlocks} {i' : Fin P₂.rowBlocks} {j' : Fin P₂.colBlocks}
    (hw : P₁.colWidths j = P₂.colWidths j')
    (hfr : P₁.frame i j ∪ P₂.frame i' j' = Finset.univ) :
    P₁.colStart j = P₂.colStart j' ↔ P₁.colBlocks = 1 :=
  axis_start_eq_iff_blocks_eq_one (P₁.colStart_eq_zero_iff j)
    (P₁.colStart_add_colWidths_eq_iff j) (P₂.colStart_add_colWidths_le j') hw
    (by simpa [P₁.left_mem_frame_iff_colStart_eq_zero, P₂.left_mem_frame_iff_colStart_eq_zero] using
      mem_union_of_eq_univ hfr .left)
    (by simpa [P₁.right_mem_frame_iff_colStart_add_eq,
      P₂.right_mem_frame_iff_colStart_add_eq] using mem_union_of_eq_univ hfr .right)

/-- Under a full-frame equal-size self-overlap, the two blocks have distinct starting coordinates
if and only if `1 < P₁.rowBlocks ∨ 1 < P₁.colBlocks`. -/
theorem BlockPartition.start_ne_iff_one_lt_blocks {P₁ P₂ : BlockPartition m n}
    {i : Fin P₁.rowBlocks} {j : Fin P₁.colBlocks} {i' : Fin P₂.rowBlocks} {j' : Fin P₂.colBlocks}
    (hh : P₁.rowHeights i = P₂.rowHeights i') (hw : P₁.colWidths j = P₂.colWidths j')
    (hfr : P₁.frame i j ∪ P₂.frame i' j' = Finset.univ) :
    (P₁.rowStart i, P₁.colStart j) ≠ (P₂.rowStart i', P₂.colStart j') ↔
      1 < P₁.rowBlocks ∨ 1 < P₁.colBlocks := by
  have hrb := i.2
  have hcb := j.2
  rw [ne_eq, Prod.mk.injEq, not_and_or,
    P₁.rowStart_eq_iff_rowBlocks_eq_one hh hfr, P₁.colStart_eq_iff_colBlocks_eq_one hw hfr]
  omega

/-- Under a full-frame equal-size self-overlap, the two blocks have distinct starting coordinates
if and only if `P₁.frame i j ≠ Finset.univ`. -/
theorem BlockPartition.start_ne_iff_frame_ne_univ {P₁ P₂ : BlockPartition m n}
    {i : Fin P₁.rowBlocks} {j : Fin P₁.colBlocks} {i' : Fin P₂.rowBlocks} {j' : Fin P₂.colBlocks}
    (hh : P₁.rowHeights i = P₂.rowHeights i') (hw : P₁.colWidths j = P₂.colWidths j')
    (hfr : P₁.frame i j ∪ P₂.frame i' j' = Finset.univ) :
    (P₁.rowStart i, P₁.colStart j) ≠ (P₂.rowStart i', P₂.colStart j') ↔
      P₁.frame i j ≠ Finset.univ := by
  have hrb := i.2
  have hcb := j.2
  rw [BlockPartition.start_ne_iff_one_lt_blocks hh hw hfr, ne_eq, P₁.frame_eq_univ_iff]
  omega

/-- `A` is self-overlapping if and only if it admits equal blocks with full frame union where at
least one of the two partitions is not the trivial `1 × 1` partition. -/
theorem isSelfOverlapping_iff_proper_block (A : Matrix (Fin m) (Fin n) α) :
    IsSelfOverlapping A ↔
      ∃ (P₁ P₂ : BlockPartition m n) (i : Fin P₁.rowBlocks) (j : Fin P₁.colBlocks)
        (i' : Fin P₂.rowBlocks) (j' : Fin P₂.colBlocks),
        EqualBlock (P₁.block A i j) (P₂.block A i' j') ∧
        P₁.frame i j ∪ P₂.frame i' j' = Finset.univ ∧
        (P₁.rowBlocks ≠ 1 ∨ P₁.colBlocks ≠ 1 ∨ P₂.rowBlocks ≠ 1 ∨ P₂.colBlocks ≠ 1) := by
  rw [isSelfOverlapping_def]
  constructor
  · rintro ⟨P₁, P₂, i, j, i', j', heq, hfr, hne⟩
    have ⟨hh, hw, _⟩ := heq
    have hlt := (BlockPartition.start_ne_iff_one_lt_blocks hh hw hfr).mp hne
    refine ⟨P₁, P₂, i, j, i', j', heq, hfr, ?_⟩
    rcases hlt with h | h <;> omega
  · rintro ⟨P₁, P₂, i, j, i', j', heq, hfr, hproper⟩
    have ⟨hh, hw, _⟩ := heq
    have hir : 0 < P₁.rowBlocks := Nat.zero_lt_of_lt i.2
    have hjc : 0 < P₁.colBlocks := Nat.zero_lt_of_lt j.2
    have hi'r : 0 < P₂.rowBlocks := Nat.zero_lt_of_lt i'.2
    have hj'c : 0 < P₂.colBlocks := Nat.zero_lt_of_lt j'.2
    rcases hproper with h | h | h | h
    · exact ⟨P₁, P₂, i, j, i', j', heq, hfr,
        (BlockPartition.start_ne_iff_one_lt_blocks hh hw hfr).mpr (Or.inl (by omega))⟩
    · exact ⟨P₁, P₂, i, j, i', j', heq, hfr,
        (BlockPartition.start_ne_iff_one_lt_blocks hh hw hfr).mpr (Or.inr (by omega))⟩
    · have hfr' : P₂.frame i' j' ∪ P₁.frame i j = Finset.univ := by
        rw [Finset.union_comm]; exact hfr
      exact ⟨P₂, P₁, i', j', i, j, heq.symm, hfr',
        (BlockPartition.start_ne_iff_one_lt_blocks hh.symm hw.symm hfr').mpr (Or.inl (by omega))⟩
    · have hfr' : P₂.frame i' j' ∪ P₁.frame i j = Finset.univ := by
        rw [Finset.union_comm]; exact hfr
      exact ⟨P₂, P₁, i', j', i, j, heq.symm, hfr',
        (BlockPartition.start_ne_iff_one_lt_blocks hh.symm hw.symm hfr').mpr (Or.inr (by omega))⟩

/-- `A` is self-overlapping if and only if it admits a shifted `WindowOverlaps A A` witness. -/
theorem isSelfOverlapping_iff_exists_window (A : Matrix (Fin m) (Fin n) α) :
    IsSelfOverlapping A ↔
      ∃ r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁',
        WindowOverlaps A A r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' ∧ (r₀, c₀) ≠ (r₀', c₀') := by
  rw [isSelfOverlapping_def]
  constructor
  · rintro ⟨P₁, P₂, i, j, i', j', heq, hfr, hshift⟩
    exact ⟨_, _, _, _, _, _, _, _, windowOverlaps_of_blocks heq hfr, hshift⟩
  · rintro ⟨_, _, _, _, _, _, _, _, hw, hshift⟩
    rcases threeByThree_of_window hw with
      ⟨P₁, P₂, i, j, i', j', _, _, _, _, heq, hfr, hrs₁, hcs₁, hrs₂, hcs₂⟩
    exact ⟨P₁, P₂, i, j, i', j', heq, hfr, by rwa [hrs₁, hcs₁, hrs₂, hcs₂]⟩

/-- If `B` occurs as a block `(P.block A i j)` of `A`, then `A` and `B` are overlapping. -/
theorem isOverlapping_of_contained {A : Matrix (Fin m) (Fin n) α} {B : Matrix (Fin m') (Fin n') α}
    (P : BlockPartition m n) (i : Fin P.rowBlocks) (j : Fin P.colBlocks)
    (heq : EqualBlock (P.block A i j) B) : IsOverlapping A B := by
  rcases heq with ⟨hm, hn, heq⟩
  have hm' : 0 < m' := hm ▸ P.rowHeights_pos i
  have hn' : 0 < n' := hn ▸ P.colWidths_pos j
  let Q := BlockPartition.trivial hm' hn'
  let i₀ : Fin Q.rowBlocks := ⟨0, by simp [Q]⟩
  let j₀ : Fin Q.colBlocks := ⟨0, by simp [Q]⟩
  refine ⟨P, Q, i, j, i₀, j₀, ⟨hm, hn, fun r c ↦
    (heq r c).trans (BlockPartition.trivial_block B hm' hn' i₀ j₀ (r.cast hm) (c.cast hn)).symm⟩,
    ?_⟩
  rw [BlockPartition.trivial_frame hm' hn' i₀ j₀]
  ext s
  simp

/-- If a nonempty matrix `B` appears as a contiguous submatrix of `A`, then `A` and `B` overlap. -/
theorem isOverlapping_of_submatrix {A : Matrix (Fin m) (Fin n) α} {B : Matrix (Fin m') (Fin n') α}
    (hm' : 0 < m') (hn' : 0 < n') {r₀ c₀ : ℕ} (hr : r₀ + m' ≤ m) (hc : c₀ + n' ≤ n)
    (heq : ∀ (r : Fin m') (c : Fin n'),
      A ⟨r₀ + r.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left r.2 _) hr⟩
        ⟨c₀ + c.1, Nat.lt_of_lt_of_le (Nat.add_lt_add_left c.2 _) hc⟩ = B r c) :
    IsOverlapping A B := by
  rw [isOverlapping_iff_exists_window]
  exact ⟨r₀, r₀ + m', c₀, c₀ + n', 0, m', 0, n', Nat.lt_add_of_pos_right hm', hr,
    Nat.lt_add_of_pos_right hn', hc, hm', le_rfl, hn', le_rfl, by omega, by omega,
    Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl, fun dr dc _ _ _ _ _ _ ↦ by
      simpa using heq ⟨dr, by omega⟩ ⟨dc, by omega⟩⟩

/-- Every nonempty matrix overlaps with itself. -/
theorem isOverlapping_self (A : Matrix (Fin m) (Fin n) α) (hm : 0 < m) (hn : 0 < n) :
    IsOverlapping A A := by
  let P := BlockPartition.trivial hm hn
  let i₀ : Fin P.rowBlocks := ⟨0, by simp [P]⟩
  let j₀ : Fin P.colBlocks := ⟨0, by simp [P]⟩
  refine ⟨P, P, i₀, j₀, i₀, j₀, EqualBlock.refl _, ?_⟩
  rw [BlockPartition.trivial_frame hm hn i₀ j₀]
  ext s
  simp

/-- No nonempty matrix is strong non-overlapping with itself. -/
theorem not_isStrongNonOverlapping_self (A : Matrix (Fin m) (Fin n) α)
    (hm : 0 < m) (hn : 0 < n) : ¬ IsStrongNonOverlapping A A := by
  rw [isStrongNonOverlapping_iff]
  exact not_not.mpr (isOverlapping_self A hm hn)

/-- Matrices with at least one zero dimension cannot overlap any matrix. -/
theorem not_isOverlapping_of_eq_zero (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) (hzero : m = 0 ∨ n = 0 ∨ m' = 0 ∨ n' = 0) :
    ¬ IsOverlapping A B := by
  rw [isOverlapping_iff_exists_window]
  rintro ⟨_, _, _, _, _, _, _, _, hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', _⟩
  omega

/-- Executable boolean search over bounded overlapping windows, optionally requiring a shift. -/
@[expose]
def decideWindowOverlaps [DecidableEq α] (requireShift : Bool)
    (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) : Bool :=
  (List.range m).any fun r₀ ↦ (List.range (m - r₀)).any fun dr₁ ↦
    let h := dr₁ + 1
    let r₁ := r₀ + h
    (List.range m').any fun r₀' ↦
      let r₁' := r₀' + h
      (decide (r₁' ≤ m') && decide (r₀ = 0 ∨ r₀' = 0) && decide (r₁ = m ∨ r₁' = m')) &&
      (List.range n).any fun c₀ ↦ (List.range (n - c₀)).any fun dc₁ ↦
        let w := dc₁ + 1
        let c₁ := c₀ + w
        (List.range n').any fun c₀' ↦
          let c₁' := c₀' + w
          (decide (c₁' ≤ n') && decide (c₀ = 0 ∨ c₀' = 0) && decide (c₁ = n ∨ c₁' = n') &&
            (!requireShift || decide (r₀ ≠ r₀' ∨ c₀ ≠ c₀'))) &&
          (List.range h).all fun dr ↦ (List.range w).all fun dc ↦
            if hdr : r₀ + dr < m then if hdc : c₀ + dc < n then
              if hdr' : r₀' + dr < m' then if hdc' : c₀' + dc < n' then
                decide (A ⟨r₀ + dr, hdr⟩ ⟨c₀ + dc, hdc⟩ = B ⟨r₀' + dr, hdr'⟩ ⟨c₀' + dc, hdc'⟩)
              else false else false else false else false

private lemma decideWindowOverlaps_eq_true_iff [DecidableEq α] (requireShift : Bool)
    (A : Matrix (Fin m) (Fin n) α) (B : Matrix (Fin m') (Fin n') α) :
    decideWindowOverlaps requireShift A B = true ↔
      ∃ r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁', WindowOverlaps A B r₀ r₁ c₀ c₁ r₀' r₁' c₀' c₁' ∧
        (requireShift = true → (r₀, c₀) ≠ (r₀', c₀')) := by
  unfold decideWindowOverlaps
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨r₀, _, dr₁, _, r₀', _, ⟨⟨hr₁', ht⟩, hb⟩,
      ⟨c₀, _, dc₁, _, c₀', _, ⟨⟨⟨hc₁', hl⟩, hr⟩, hsh⟩, hent⟩⟩
    exact ⟨r₀, r₀ + (dr₁ + 1), c₀, c₀ + (dc₁ + 1), r₀', r₀' + (dr₁ + 1), c₀', c₀' + (dc₁ + 1),
      ⟨by omega, by omega, by omega, by omega, by omega, hr₁', by omega, hc₁', by omega, by omega,
        ht, hb, hl, hr, fun dr dc hdr hdc hdr' hdc' _ _ ↦ by
          have hres := hent dr (by omega) dc (by omega)
          simpa only [hdr, ↓reduceDIte, hdc, hdr', hdc', decide_eq_true_eq] using hres⟩,
      fun hreq ↦ by
        rcases hsh with hfalse | hne
        · simp [hreq] at hfalse
        · rwa [ne_eq, Prod.mk.injEq, not_and_or]⟩
  · rintro ⟨r₀, r₁, c₀, c₁, r₀', r₁', c₀', c₁',
      ⟨hr₀, hr₁, hc₀, hc₁, hr₀', hr₁', hc₀', hc₁', heqh, heqw, ht, hb, hl, hr, hent⟩, hsh⟩
    refine ⟨r₀, by omega, r₁ - r₀ - 1, by omega, r₀', by omega, ⟨⟨by omega, ht⟩, by omega⟩,
      ⟨c₀, by omega, c₁ - c₀ - 1, by omega, c₀', by omega, ⟨⟨⟨by omega, hl⟩, by omega⟩, ?_⟩,
        fun dr hdr dc hdc ↦ ?_⟩⟩
    · by_cases hreq : requireShift = true
      · right
        have hne := hsh hreq
        rwa [ne_eq, Prod.mk.injEq, not_and_or] at hne
      · left
        cases requireShift <;> simp_all
    · have hm₁ : r₀ + dr < m := by omega
      have hn₁ : c₀ + dc < n := by omega
      have hm₂ : r₀' + dr < m' := by omega
      have hn₂ : c₀' + dc < n' := by omega
      simp only [hm₁, ↓reduceDIte, hn₁, hm₂, hn₂, decide_eq_true_eq]
      exact hent dr dc hm₁ hn₁ hm₂ hn₂ (by omega) (by omega)

/-- Computable decidability of `IsOverlapping` via bounded window search. -/
instance instDecidableIsOverlapping [DecidableEq α] (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) : Decidable (IsOverlapping A B) :=
  decidable_of_iff (decideWindowOverlaps false A B = true)
    (by rw [decideWindowOverlaps_eq_true_iff, isOverlapping_iff_exists_window]; simp)

/-- Computable decidability of `IsSelfOverlapping` via shifted bounded window search. -/
instance instDecidableIsSelfOverlapping [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) :
    Decidable (IsSelfOverlapping A) :=
  decidable_of_iff (decideWindowOverlaps true A A = true)
    (by rw [decideWindowOverlaps_eq_true_iff, isSelfOverlapping_iff_exists_window]; simp)

/-- Computable decidability of `IsStrongNonOverlapping`. -/
instance instDecidableIsStrongNonOverlapping [DecidableEq α] (A : Matrix (Fin m) (Fin n) α)
    (B : Matrix (Fin m') (Fin n') α) : Decidable (IsStrongNonOverlapping A B) :=
  decidable_of_iff (¬ IsOverlapping A B) (isStrongNonOverlapping_iff A B).symm

end WindowAndStructural

section Examples

/-- Frame evaluation for any `1 × 3` block partition (`rowBlocks = 1`, `colBlocks = 3`). -/
theorem BlockPartition.frame_one_by_three {m n : ℕ} (P : BlockPartition m n)
    (hr : P.rowBlocks = 1) (hc : P.colBlocks = 3) :
    P.frame ⟨0, by omega⟩ ⟨0, by omega⟩ = {.top, .bottom, .left} ∧
    P.frame ⟨0, by omega⟩ ⟨1, by omega⟩ = {.top, .bottom} ∧
    P.frame ⟨0, by omega⟩ ⟨2, by omega⟩ = {.top, .bottom, .right} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext s <;> cases s <;> simp [hr, hc]

/-- Frame evaluation for any `3 × 3` block partition (`rowBlocks = 3`, `colBlocks = 3`), including
the interior block `P.frame 1 1 = ∅`. -/
theorem BlockPartition.frame_three_by_three {m n : ℕ} (P : BlockPartition m n)
    (hr : P.rowBlocks = 3) (hc : P.colBlocks = 3) :
    P.frame ⟨0, by omega⟩ ⟨0, by omega⟩ = {.top, .left} ∧
    P.frame ⟨0, by omega⟩ ⟨1, by omega⟩ = {.top} ∧
    P.frame ⟨0, by omega⟩ ⟨2, by omega⟩ = {.top, .right} ∧
    P.frame ⟨1, by omega⟩ ⟨1, by omega⟩ = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext s <;> cases s <;> simp [hr, hc]

/-- Reference `4 × 5` quaternary matrix `A` used in the overlap examples. -/
def exampleA : Matrix (Fin 4) (Fin 5) (Fin 4) :=
  Matrix.of ![![1, 2, 1, 1, 2], ![0, 1, 0, 3, 0], ![3, 2, 1, 0, 2], ![0, 1, 3, 1, 3]]

/-- Quaternary `3 × 2` matrix `B₁` overlapping `exampleA` along top-middle and bottom blocks. -/
def exampleB₁ : Matrix (Fin 3) (Fin 2) (Fin 4) := Matrix.of ![![2, 1], ![1, 1], ![0, 3]]

/-- Quaternary `2 × 3` matrix `B₂` overlapping `exampleA` along top-left and right blocks. -/
def exampleB₂ : Matrix (Fin 2) (Fin 3) (Fin 4) := Matrix.of ![![3, 1, 2], ![2, 0, 1]]

/-- Quaternary `2 × 3` matrix `B₃` overlapping `exampleA` via `[1, 3] × [2, 3]` and
`[1, 1] × [1, 2]` partitions despite failing on `[2, 2] × [2, 2, 1]` and `[2] × [2, 1]`. -/
def exampleB₃ : Matrix (Fin 2) (Fin 3) (Fin 4) := Matrix.of ![![1, 2, 3], ![0, 1, 2]]

/-- Quaternary `2 × 2` matrix `A₄` contained as the central interior block of `exampleB₄`. -/
def exampleA₄ : Matrix (Fin 2) (Fin 2) (Fin 4) := Matrix.of ![![1, 0], ![2, 1]]

/-- Quaternary `4 × 5` ambient matrix `B₄` containing `exampleA₄` as its central `(1, 1)` block. -/
def exampleB₄ : Matrix (Fin 4) (Fin 5) (Fin 4) := exampleA

/-- Quaternary `3 × 3` matrix `B₅` that shares a `2 × 2` top-left block with `exampleA` yet is
strong non-overlapping with `exampleA`. -/
def exampleB₅ : Matrix (Fin 3) (Fin 3) (Fin 4) := Matrix.of ![![1, 2, 3], ![0, 1, 1], ![1, 0, 3]]

/-- Block partition `[2, 2] × [2, 2, 1]` of `exampleA`. -/
def examplePartA₁ : BlockPartition 4 5 :=
  ⟨2, 3, fun _ ↦ 2, ![2, 2, 1], by decide, by decide, by decide, by decide⟩

/-- Block partition `[1, 2] × [2]` of `exampleB₁`. -/
def examplePartB₁ : BlockPartition 3 2 :=
  ⟨2, 1, ![1, 2], fun _ ↦ 2, by decide, by decide, by decide, by decide⟩

/-- Block partition `[2] × [1, 2]` of `exampleB₂`. -/
def examplePartB₂ : BlockPartition 2 3 :=
  ⟨1, 2, fun _ ↦ 2, ![1, 2], by decide, by decide, by decide, by decide⟩

/-- Block partition `[2] × [2, 1]` of `exampleB₃` whose `(0, 0)` frame union with `examplePartA₁`
omits `.right`. -/
def examplePartB₃Fails : BlockPartition 2 3 :=
  ⟨1, 2, fun _ ↦ 2, ![2, 1], by decide, by decide, by decide, by decide⟩

/-- Refined block partition `[1, 3] × [2, 3]` of `exampleA` witnessing overlap with `exampleB₃`. -/
def examplePartA₃ : BlockPartition 4 5 :=
  ⟨2, 2, ![1, 3], ![2, 3], by decide, by decide, by decide, by decide⟩

/-- Refined block partition `[1, 1] × [1, 2]` of `exampleB₃` witnessing overlap with `exampleA`. -/
def examplePartB₃ : BlockPartition 2 3 :=
  ⟨2, 2, fun _ ↦ 1, ![1, 2], by decide, by decide, by decide, by decide⟩

/-- `3 × 3` block partition `[1, 2, 1] × [1, 2, 2]` of `exampleB₄` isolating `exampleA₄`. -/
def examplePartB₄ : BlockPartition 4 5 :=
  ⟨3, 3, ![1, 2, 1], ![1, 2, 2], by decide, by decide, by decide, by decide⟩

/-- Block partition `[2, 1] × [2, 1]` of `exampleB₅`. -/
def examplePartB₅ : BlockPartition 3 3 :=
  ⟨2, 2, ![2, 1], ![2, 1], by decide, by decide, by decide, by decide⟩

/-- Block `(0, 1)` of `exampleA` under `examplePartA₁` equals block `(1, 0)` of `exampleB₁` under
`examplePartB₁`, with frames `{.top}` and `{.left, .bottom, .right}` covering `Finset.univ`. -/
theorem example₁_witness :
    EqualBlock (examplePartA₁.block exampleA ⟨0, by decide⟩ ⟨1, by decide⟩)
      (examplePartB₁.block exampleB₁ ⟨1, by decide⟩ ⟨0, by decide⟩) ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨1, by decide⟩ = {.top} ∧
    examplePartB₁.frame ⟨1, by decide⟩ ⟨0, by decide⟩ = {.left, .bottom, .right} ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨1, by decide⟩ ∪
      examplePartB₁.frame ⟨1, by decide⟩ ⟨0, by decide⟩ = Finset.univ := by decide

/-- `exampleA` and `exampleB₁` are overlapping matrices. -/
theorem isOverlapping_exampleA_exampleB₁ : IsOverlapping exampleA exampleB₁ :=
  ⟨examplePartA₁, examplePartB₁, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩,
    example₁_witness.1, example₁_witness.2.2.2⟩

/-- Block `(0, 0)` of `exampleA` under `examplePartA₁` equals block `(0, 1)` of `exampleB₂` under
`examplePartB₂`, with frames `{.top, .left}` and `{.top, .bottom, .right}` covering
`Finset.univ`. -/
theorem example₂_witness :
    EqualBlock (examplePartA₁.block exampleA ⟨0, by decide⟩ ⟨0, by decide⟩)
      (examplePartB₂.block exampleB₂ ⟨0, by decide⟩ ⟨1, by decide⟩) ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ = {.top, .left} ∧
    examplePartB₂.frame ⟨0, by decide⟩ ⟨1, by decide⟩ = {.top, .bottom, .right} ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₂.frame ⟨0, by decide⟩ ⟨1, by decide⟩ = Finset.univ := by decide

/-- `exampleA` and `exampleB₂` are overlapping matrices. -/
theorem isOverlapping_exampleA_exampleB₂ : IsOverlapping exampleA exampleB₂ :=
  ⟨examplePartA₁, examplePartB₂, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    example₂_witness.1, example₂_witness.2.2.2⟩

/-- Under `examplePartA₁` and `examplePartB₃Fails`, blocks `(0, 0)` coincide entrywise, but their
frame union equals `{.top, .bottom, .left} ≠ Finset.univ`. -/
theorem example₃_first_partition_fails :
    EqualBlock (examplePartA₁.block exampleA ⟨0, by decide⟩ ⟨0, by decide⟩)
      (examplePartB₃Fails.block exampleB₃ ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₃Fails.frame ⟨0, by decide⟩ ⟨0, by decide⟩ = {.top, .bottom, .left} ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₃Fails.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ Finset.univ := by decide

/-- Under `examplePartA₃` and `examplePartB₃`, block `(0, 0)` of `exampleA` equals block `(1, 1)`
of `exampleB₃` with full frame union `Finset.univ`. -/
theorem example₃_second_partition_succeeds :
    EqualBlock (examplePartA₃.block exampleA ⟨0, by decide⟩ ⟨0, by decide⟩)
      (examplePartB₃.block exampleB₃ ⟨1, by decide⟩ ⟨1, by decide⟩) ∧
    examplePartA₃.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₃.frame ⟨1, by decide⟩ ⟨1, by decide⟩ = Finset.univ := by decide

/-- `exampleA` and `exampleB₃` are overlapping matrices. -/
theorem isOverlapping_exampleA_exampleB₃ : IsOverlapping exampleA exampleB₃ :=
  ⟨examplePartA₃, examplePartB₃, ⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩,
    example₃_second_partition_succeeds.1, example₃_second_partition_succeeds.2⟩

/-- Whenever `A` coincides with the central `(1, 1)` block of a `3 × 3` partition `P` of `B`,
that central block has empty frame and `A` and `B` are overlapping. -/
theorem isOverlapping_of_threeByThree_center {m n m' n' : ℕ} {α : Type*}
    {A : Matrix (Fin m) (Fin n) α} {B : Matrix (Fin m') (Fin n') α}
    (P : BlockPartition m' n') (hr : P.rowBlocks = 3) (hc : P.colBlocks = 3)
    (heq : EqualBlock (P.block B ⟨1, by omega⟩ ⟨1, by omega⟩) A) :
    P.frame ⟨1, by omega⟩ ⟨1, by omega⟩ = ∅ ∧ IsOverlapping A B :=
  ⟨(P.frame_three_by_three hr hc).2.2.2, (isOverlapping_of_contained P _ _ heq).symm⟩

/-- `exampleA₄` coincides with the empty-frame central `(1, 1)` block of `exampleB₄` under
`examplePartB₄`, so `exampleA₄` and `exampleB₄` overlap. -/
theorem isOverlapping_exampleA₄_exampleB₄ :
    EqualBlock (examplePartB₄.block exampleB₄ ⟨1, by decide⟩ ⟨1, by decide⟩) exampleA₄ ∧
    examplePartB₄.frame ⟨1, by decide⟩ ⟨1, by decide⟩ = ∅ ∧
    IsOverlapping exampleA₄ exampleB₄ := by
  have heq : EqualBlock (examplePartB₄.block exampleB₄ ⟨1, by decide⟩ ⟨1, by decide⟩) exampleA₄ :=
    by decide
  have hctr := isOverlapping_of_threeByThree_center examplePartB₄ rfl rfl heq
  exact ⟨heq, hctr.1, hctr.2⟩

/-- Under `examplePartA₁` and `examplePartB₅`, the top-left `(0, 0)` blocks match entrywise, but
their frame union is `{.top, .left} ≠ Finset.univ`. -/
theorem example₅_first_block_fails :
    EqualBlock (examplePartA₁.block exampleA ⟨0, by decide⟩ ⟨0, by decide⟩)
      (examplePartB₅.block exampleB₅ ⟨0, by decide⟩ ⟨0, by decide⟩) ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₅.frame ⟨0, by decide⟩ ⟨0, by decide⟩ = {.top, .left} ∧
    examplePartA₁.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ∪
      examplePartB₅.frame ⟨0, by decide⟩ ⟨0, by decide⟩ ≠ Finset.univ := by decide

/-- `exampleA` and `exampleB₅` are strong non-overlapping under all block partitions. -/
theorem isStrongNonOverlapping_exampleA_exampleB₅ :
    IsStrongNonOverlapping exampleA exampleB₅ := by decide

/-- Binary `2 × 2` matrix with two identical rows `[0, 1]`, witnessing `IsSelfOverlapping`. -/
def selfOverlapPosWitness : Matrix (Fin 2) (Fin 2) (Fin 2) := Matrix.of ![![0, 1], ![0, 1]]

/-- `selfOverlapPosWitness` is self-overlapping. -/
theorem isSelfOverlapping_selfOverlapPosWitness : IsSelfOverlapping selfOverlapPosWitness := by
  decide

/-- Quaternary `2 × 3` matrix `![![1, 1, 0], ![3, 2, 0]]`, witnessing non-self-overlap. -/
def selfOverlapNegWitness : Matrix (Fin 2) (Fin 3) (Fin 4) := Matrix.of ![![1, 1, 0], ![3, 2, 0]]

/-- `selfOverlapNegWitness` is not self-overlapping. -/
theorem not_isSelfOverlapping_selfOverlapNegWitness :
    ¬ IsSelfOverlapping selfOverlapNegWitness := by decide

end Examples

end Papers.arxiv_2204_09365
