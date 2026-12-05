module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05114.CountingRankTwo

/-!
# Square Rank-Three MDS-Constructible Ferrers Diagrams

This module formalizes the square `d = 2 → d = 3` MDS-constructibility chain for `3 ≤ n` (together
with the `n = 2` boundary counterexample and non-square / higher-distance failure witnesses) and
the exact Catalan enumeration of square MDS-constructible Ferrers diagrams at minimum rank `d = 3`
from Gruica and Ravagnani's study on the rook theory of the Etzion–Silberstein conjecture. All
results are proved under standard Lean axioms:

1. **Square `d = 2 → d = 3` chain, `n = 2` boundary counterexample, and failure witnesses**:
   disproof at `n = 2` on `[1, 2]`, proof of `IsMDSConstructible B 2 → IsMDSConstructible B 3` for
   proper `n × n` boards (`3 ≤ n`), and non-square (`[1, 1, 3, 3]`) and higher-rank
   (`[1, 1, 3, 3, 5]`) failure witnesses.
2. **Enumeration of square MDS-constructible diagrams at `d = 3`**: exact count `catalan (n - 2)`
   for `3 ≤ n` with `D_{n + 1} ∩ B = {(n - 1, n - 2)}` and empty higher diagonals, count
   `2 * catalan (n - 2)` for `d = 3` not `d = 2`, and total `catalan (n - 1) + 2 * catalan (n - 2)`.

## Main declarations

- `Papers.«arxiv-2209.05114».squareTwoStaircaseBoard`,
  `Papers.«arxiv-2209.05114».not_isMDSConstructible_three_squareTwoStaircaseBoard`,
  `Papers.«arxiv-2209.05114».not_forall_isMDSConstructible_three_of_two`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_three_of_two`,
  `Papers.«arxiv-2209.05114».nonSquareThreeFourBoard`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_two_not_three_nonSquareThreeFourBoard`,
  `Papers.«arxiv-2209.05114».squareFiveStepBoard`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_three_not_four_squareFiveStepBoard`.
- `Papers.«arxiv-2209.05114».card_ferrersDiagram_diagCells_succ_singleton`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_three_not_two`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_three_square`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_three_square_choose`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_three_square_rat`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:5}`):

- `\label{cor:mdsconstrchain}` (`main.tex:1575–1577`): `squareTwoStaircaseBoard`,
  `not_isMDSConstructible_three_squareTwoStaircaseBoard`,
  `not_forall_isMDSConstructible_three_of_two`, `isMDSConstructible_three_of_two`.
- `\label{rem:failures}` (`main.tex:1580–1585`): `nonSquareThreeFourBoard`,
  `isMDSConstructible_two_not_three_nonSquareThreeFourBoard`, `squareFiveStepBoard`,
  `isMDSConstructible_three_not_four_squareFiveStepBoard`.
- `\label{cor:mds3}` and `\label{cl:B}` (`main.tex:1590–1620`):
  `card_ferrersDiagram_diagCells_succ_singleton`, `card_mdsConstructible_three_not_two`,
  `card_mdsConstructible_three_square`, `card_mdsConstructible_three_square_choose`,
  `card_mdsConstructible_three_square_rat`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics

/-! ### Square `d = 2 → d = 3` chain, `n = 2` boundary counterexample, and failure witnesses -/

section SquareRankThreeChain

/-- The `2 × 2` proper staircase Ferrers diagram `[1, 2]`, witnessing that `IsMDSConstructible B 2`
does not imply `IsMDSConstructible B 3` at `n = 2`. -/
def squareTwoStaircaseBoard : FerrersBoard 2 2 :=
  FerrersBoard.ofColHeights ![1, 2] (by decide) (by decide)

/-- Definitional unfolding of `squareTwoStaircaseBoard`. -/
theorem squareTwoStaircaseBoard_def :
    squareTwoStaircaseBoard = FerrersBoard.ofColHeights ![1, 2] (by decide) (by decide) := by rfl

/-- `squareTwoStaircaseBoard` is a proper `2 × 2` Ferrers diagram. -/
instance instIsProperSquareTwoStaircaseBoard : squareTwoStaircaseBoard.IsProper := by decide

/-- Boundary counterexample at `n = 2`: on `squareTwoStaircaseBoard` (`[1, 2]`), `(B, 2)` is
MDS-constructible while `(B, 3)` is not. -/
theorem not_isMDSConstructible_three_squareTwoStaircaseBoard :
    IsMDSConstructible squareTwoStaircaseBoard 2 ∧
      ¬ IsMDSConstructible squareTwoStaircaseBoard 3 := by
  rw [isMDSConstructible_iff, isMDSConstructible_iff]; decide

/-- Negation of the unguarded universal square implication from `d = 2` to `d = 3` over all
`n : ℕ`. -/
theorem not_forall_isMDSConstructible_three_of_two :
    ¬ ∀ (n : ℕ) (B : FerrersBoard n n) [B.IsProper],
      IsMDSConstructible B 2 → IsMDSConstructible B 3 := fun h ↦
  not_isMDSConstructible_three_squareTwoStaircaseBoard.2
    (h 2 squareTwoStaircaseBoard not_isMDSConstructible_three_squareTwoStaircaseBoard.1)

/-- On a proper `n × n` Ferrers board `B` with `2 ≤ n`, every diagonal `D_i` with `2 ≤ i ≤ n`
contains at least the two distinct cells `(0, n - i)` and `(i - 1, n - 1)`, so
`2 ≤ diagCard B i`. -/
theorem two_le_diagCard_of_mem_Icc {n : ℕ} (B : FerrersBoard n n) [h : B.IsProper]
    {i : ℕ} (hi2 : 2 ≤ i) (hin : i ≤ n) : 2 ≤ diagCard B i := by
  let p₁ : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - i, by omega⟩)
  let p₂ : Fin n × Fin n := (⟨i - 1, by omega⟩, ⟨n - 1, by omega⟩)
  have hp₁ : p₁ ∈ diagCells B i :=
    mem_diagCells.mpr ⟨mem_boardDiag.mpr (by dsimp [p₁]; omega), h.top_row_mem ⟨n - i, by omega⟩⟩
  have hp₂ : p₂ ∈ diagCells B i :=
    mem_diagCells.mpr ⟨mem_boardDiag.mpr (by dsimp [p₂]; omega), h.last_col_mem ⟨i - 1, by omega⟩⟩
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have hfst : (0 : ℕ) = i - 1 := congrArg (fun p : Fin n × Fin n ↦ p.1.1) heq; omega
  have hsub : ({p₁, p₂} : Finset (Fin n × Fin n)) ⊆ diagCells B i := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp₁
    · exact (Finset.mem_singleton.mp hx') ▸ hp₂
  rw [diagCard_def]
  exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)

/-- Exact identity relating the `d = 3` main-diagonal rook sum on a proper `n × n` Ferrers board
(`2 ≤ n`), its total cell count, and its subdiagonal cell count. -/
theorem sum_diagCard_sub_two_add_subdiag {n : ℕ} (B : FerrersBoard n n) [B.IsProper]
    (hn : 2 ≤ n) :
    (∑ i ∈ Finset.Icc 1 n, (diagCard B i - 2)) + (2 * n - 1) +
        (B.cells.filter fun p ↦ p.2.1 < p.1.1).card = B.cells.card := by
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + n - 1)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + n - 1) = Finset.Icc 1 (n + n - 1) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hpart : (∑ i ∈ Finset.Icc 1 n, diagCard B i) +
      (B.cells.filter fun p ↦ p.2.1 < p.1.1).card = B.cells.card := by
    rw [← sum_diagCard_gt_col_eq_card_subdiag B, ← Finset.sum_union hdisj, hunion,
      sum_diagCard_eq_card_cells B]
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotMem : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  have hsum1 : ∑ i ∈ Finset.Icc 1 n, (diagCard B i - 2) =
      ∑ i ∈ Finset.Icc 2 n, (diagCard B i - 2) := by
    rw [hsplit, Finset.sum_insert hnotMem, diagCard_one_of_isProper B]; simp
  have hsum2 : (∑ i ∈ Finset.Icc 2 n, (diagCard B i - 2)) + 2 * (n - 1) =
      ∑ i ∈ Finset.Icc 2 n, diagCard B i := by
    have hcard : 2 * (n - 1) = ∑ _i ∈ Finset.Icc 2 n, 2 := by
      simp [Finset.sum_const, Nat.card_Icc]; omega
    conv_lhs => rhs; rw [hcard]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
    have := two_le_diagCard_of_mem_Icc B hi2 hin; omega
  have hsum_all : ∑ i ∈ Finset.Icc 1 n, diagCard B i =
      1 + ∑ i ∈ Finset.Icc 2 n, diagCard B i := by
    rw [hsplit, Finset.sum_insert hnotMem, diagCard_one_of_isProper B]
  omega

/-- On a proper `n × n` Ferrers board `B` with `2 ≤ n`, deleting the rightmost two columns
(`j = 0` at `d = 3`) satisfies `B.kappaAt 3 0 + B.colHeight ⟨n - 2, _⟩ + n = B.cells.card`. -/
theorem kappaAt_three_zero_add {n : ℕ} (B : FerrersBoard n n) [h : B.IsProper] (hn : 2 ≤ n) :
    B.kappaAt 3 0 + B.colHeight ⟨n - 2, by omega⟩ + n = B.cells.card := by
  let c₂ : Fin n := ⟨n - 2, by omega⟩
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  have hcne : c₂ ≠ c₁ := fun heq ↦ by have hv : n - 2 = n - 1 := congrArg Fin.val heq; omega
  have hfilter : (Finset.univ.filter fun t : Fin n ↦ t.1 + 3 < n + 1 + 0) =
      (Finset.univ.erase c₁).erase c₂ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff]
    change t.1 + 3 < n + 1 + 0 ↔ ¬ t.1 = n - 2 ∧ ¬ t.1 = n - 1; have := t.2; omega
  rw [FerrersBoard.kappaAt_def, hfilter]; simp only [Nat.sub_zero]
  have h1 := Finset.sum_erase_add (s := Finset.univ.erase c₁) (f := B.colHeight)
    (Finset.mem_erase.mpr ⟨hcne, Finset.mem_univ c₂⟩)
  have h2 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n))) (f := B.colHeight)
    (Finset.mem_univ c₁)
  rw [← B.card_cells_eq_sum_colHeight, h.colHeight_last] at h2
  change ∑ x ∈ (Finset.univ.erase c₁).erase c₂, B.colHeight x + B.colHeight c₂ + n = B.cells.card
  omega

/-- On a proper `n × n` Ferrers board `B`, deleting the top row and rightmost column (`j = 1` at
`d = 3`) satisfies `B.kappaAt 3 1 + (2 * n - 1) = B.cells.card`. -/
theorem kappaAt_three_one_add {n : ℕ} (B : FerrersBoard n n) [h : B.IsProper] :
    B.kappaAt 3 1 + (2 * n - 1) = B.cells.card := by
  let c₁ : Fin n := ⟨n - 1, Nat.sub_lt B.row_pos Nat.one_pos⟩
  have hfilter : (Finset.univ.filter fun t : Fin n ↦ t.1 + 3 < n + 1 + 1) =
      Finset.univ.erase c₁ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff]
    change t.1 + 3 < n + 1 + 1 ↔ ¬ t.1 = n - 1; have := t.2; omega
  rw [FerrersBoard.kappaAt_def, hfilter]
  have h1 := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
    (f := fun t : Fin n ↦ B.colHeight t - 1) (Finset.mem_univ c₁)
  have hlast : B.colHeight c₁ - 1 = n - 1 := by rw [h.colHeight_last]
  have htot : ∑ t : Fin n, (B.colHeight t - 1) + n = B.cells.card := by
    have h21 := kappaAt_two_one_add_col B
    rwa [FerrersBoard.kappaAt_def,
      Finset.filter_true_of_mem fun (t : Fin n) _ ↦ by have := t.2; omega] at h21
  omega

/-- On a proper `n × n` Ferrers board `B` with `2 ≤ n`, deleting the top two rows (`j = 2` at
`d = 3`) satisfies `B.kappaAt 3 2 + B.transpose.colHeight ⟨n - 2, _⟩ + n = B.cells.card`. -/
theorem kappaAt_three_two_add {n : ℕ} (B : FerrersBoard n n) [B.IsProper] (hn : 2 ≤ n) :
    B.kappaAt 3 2 + B.transpose.colHeight ⟨n - 2, by omega⟩ + n = B.cells.card := by
  have hsym : B.kappaAt 3 2 = B.transpose.kappaAt 3 0 := by
    simpa using B.transpose.kappaAt_transpose_sub (d := 3) (j := 0) (by omega)
  rw [hsym, ← B.card_cells_transpose]
  exact kappaAt_three_zero_add B.transpose hn

private theorem colHeight_transpose_penult_eq_iff {n : ℕ} (B : FerrersBoard n n) (hn : 3 ≤ n) :
    B.transpose.colHeight ⟨n - 2, by omega⟩ = n ↔ (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ B := by
  have hmem : (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩) ∈ B.transpose ↔
      (⟨1, by omega⟩, ⟨0, by omega⟩) ∈ B := by
    rw [FerrersBoard.mem_transpose]; dsimp only
    have h1 : (⟨n - 2, by omega⟩ : Fin n).rev = ⟨1, by omega⟩ := by ext; simp [Fin.val_rev]; omega
    have h2 : (⟨n - 1, by omega⟩ : Fin n).rev = ⟨0, by omega⟩ := by ext; simp [Fin.val_rev]; omega
    rw [h1, h2]
  rw [← hmem, FerrersBoard.mem_iff_lt_colHeight]; dsimp only
  have := B.transpose.colHeight_le ⟨n - 2, by omega⟩; omega

private theorem etzionSilbersteinBound_three_of_penult_le {n : ℕ} (B : FerrersBoard n n)
    [B.IsProper] (hn : 3 ≤ n) (hle1 : B.colHeight ⟨n - 2, by omega⟩ ≤ n - 1)
    (hle2 : B.transpose.colHeight ⟨n - 2, by omega⟩ ≤ n - 1) :
    B.etzionSilbersteinBound 3 = B.cells.card - (2 * n - 1) := by
  have hk0 := kappaAt_three_zero_add B (by omega)
  have hk1 := kappaAt_three_one_add B
  have hk2 := kappaAt_three_two_add B (by omega)
  refine le_antisymm ((B.etzionSilbersteinBound_le_kappaAt (by omega : 1 < 3)).trans (by omega)) ?_
  rw [B.le_etzionSilbersteinBound_iff (by omega)]
  intro j hj; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

/-- On any square proper `n × n` Ferrers board `B` with `3 ≤ n`, if `(B, 2)` is MDS-constructible
then `(B, 3)` is also MDS-constructible. -/
theorem isMDSConstructible_three_of_two {n : ℕ} (B : FerrersBoard n n) [B.IsProper] (hn : 3 ≤ n)
    (h2 : IsMDSConstructible B 2) : IsMDSConstructible B 3 := by
  have hcol : ∀ j : Fin n, B.colHeight j ≤ j.1 + 1 :=
    (isMDSConstructible_two_iff_colHeight_le B (by omega) le_rfl).mp h2
  have hsub_empty : (B.cells.filter fun p ↦ p.2.1 < p.1.1).card = 0 := by
    rw [← sum_diagCard_gt_col_eq_card_subdiag B, Finset.sum_eq_zero_iff]
    exact (isMDSConstructible_two_iff_diagCard_eq_zero B (by omega) le_rfl).mp h2
  have hc_penult : B.colHeight ⟨n - 2, by omega⟩ ≤ n - 1 := by
    have h := hcol ⟨n - 2, by omega⟩; change B.colHeight ⟨n - 2, by omega⟩ ≤ (n - 2) + 1 at h; omega
  have htr_penult : B.transpose.colHeight ⟨n - 2, by omega⟩ ≤ n - 1 := by
    by_contra hgt
    have hle := B.transpose.colHeight_le ⟨n - 2, by omega⟩
    have hmem := (colHeight_transpose_penult_eq_iff B hn).mp (by omega)
    rw [FerrersBoard.mem_iff_lt_colHeight] at hmem
    have hc0 := hcol ⟨0, by omega⟩; dsimp only at hmem hc0; omega
  have hbound := etzionSilbersteinBound_three_of_penult_le B hn hc_penult htr_penult
  rw [isMDSConstructible_iff, ← etzionSilbersteinBound_eq_sum_Icc_col_iff_all B le_rfl (by omega)]
  refine ⟨by omega, le_min hn hn, ?_⟩
  have hdiag := sum_diagCard_sub_two_add_subdiag B (by omega); rw [hsub_empty] at hdiag
  change B.etzionSilbersteinBound 3 = ∑ i ∈ Finset.Icc 1 n, (diagCard B i - 2); omega

/-- The `3 × 4` proper Ferrers diagram `[1, 1, 3, 3]`, demonstrating that
`IsMDSConstructible B 2 → IsMDSConstructible B 3` fails for non-square boards. -/
def nonSquareThreeFourBoard : FerrersBoard 3 4 :=
  FerrersBoard.ofColHeights ![1, 1, 3, 3] (by decide) (by decide)

/-- Definitional unfolding of `nonSquareThreeFourBoard`. -/
theorem nonSquareThreeFourBoard_def :
    nonSquareThreeFourBoard =
      FerrersBoard.ofColHeights ![1, 1, 3, 3] (by decide) (by decide) := by rfl

/-- `nonSquareThreeFourBoard` is a proper `3 × 4` Ferrers diagram. -/
instance instIsProperNonSquareThreeFourBoard : nonSquareThreeFourBoard.IsProper := by decide

/-- Non-square failure witness: on the `3 × 4` Ferrers diagram `[1, 1, 3, 3]`, `(B, 2)` is
MDS-constructible (`κ(B, 2) = 4`), whereas `(B, 3)` is not (`κ(B, 3) = 2 ≠ 1`). -/
theorem isMDSConstructible_two_not_three_nonSquareThreeFourBoard :
    IsMDSConstructible nonSquareThreeFourBoard 2 ∧
      ¬ IsMDSConstructible nonSquareThreeFourBoard 3 := by
  rw [isMDSConstructible_iff, isMDSConstructible_iff]; decide

/-- The `5 × 5` proper Ferrers diagram `[1, 1, 3, 3, 5]`, demonstrating that the square chain
implication does not extend from `d = 3` to `d = 4`. -/
def squareFiveStepBoard : FerrersBoard 5 5 :=
  FerrersBoard.ofColHeights ![1, 1, 3, 3, 5] (by decide) (by decide)

/-- Definitional unfolding of `squareFiveStepBoard`. -/
theorem squareFiveStepBoard_def :
    squareFiveStepBoard =
      FerrersBoard.ofColHeights ![1, 1, 3, 3, 5] (by decide) (by decide) := by rfl

/-- `squareFiveStepBoard` is a proper `5 × 5` Ferrers diagram. -/
instance instIsProperSquareFiveStepBoard : squareFiveStepBoard.IsProper := by decide

/-- Higher-distance failure witness: on the `5 × 5` Ferrers diagram `[1, 1, 3, 3, 5]`, `(B, 3)` is
MDS-constructible, whereas `(B, 4)` is not (`κ(B, 4) = 2 ≠ 1`). -/
theorem isMDSConstructible_three_not_four_squareFiveStepBoard :
    IsMDSConstructible squareFiveStepBoard 3 ∧ ¬ IsMDSConstructible squareFiveStepBoard 4 := by
  rw [isMDSConstructible_iff, isMDSConstructible_iff]; decide

end SquareRankThreeChain

/-! ### Enumeration of square MDS-constructible diagrams at `d = 3` -/

section CountSquareRankThree

private theorem two_mul_add_one_le_card_cells_of_penult {n : ℕ} (B : FerrersBoard n n)
    [h : B.IsProper] (hn : 3 ≤ n) (hc : B.colHeight ⟨n - 2, by omega⟩ = n) :
    2 * n + 1 ≤ B.cells.card := by
  let c₀ : Fin n := ⟨0, by omega⟩
  let c₂ : Fin n := ⟨n - 2, by omega⟩
  let c₁ : Fin n := ⟨n - 1, by omega⟩
  have hle := Finset.sum_le_sum_of_subset (f := B.colHeight)
    (Finset.subset_univ ({c₀, c₂, c₁} : Finset (Fin n)))
  rw [← B.card_cells_eq_sum_colHeight] at hle
  have h02 : c₀ ∉ ({c₂, c₁} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, c₀, c₂, c₁]; omega
  have h21 : c₂ ≠ c₁ := fun heq ↦ by have hv : n - 2 = n - 1 := congrArg Fin.val heq; omega
  rw [Finset.sum_insert h02, Finset.sum_pair h21] at hle
  have hc0 : 1 ≤ B.colHeight c₀ := h.colHeight_pos c₀
  have hc1 : B.colHeight c₁ = n := h.colHeight_last
  have hc2 : B.colHeight c₂ = n := hc; omega

private theorem etzionSilbersteinBound_three_of_penult {n : ℕ} (B : FerrersBoard n n) [B.IsProper]
    (hn : 3 ≤ n)
    (hcase : B.colHeight ⟨n - 2, by omega⟩ = n ∨ B.transpose.colHeight ⟨n - 2, by omega⟩ = n) :
    2 * n + 1 ≤ B.cells.card ∧ B.etzionSilbersteinBound 3 = B.cells.card - 2 * n := by
  have hcard : 2 * n + 1 ≤ B.cells.card := by
    rcases hcase with hc | htr
    · exact two_mul_add_one_le_card_cells_of_penult B hn hc
    · rw [← B.card_cells_transpose]
      exact two_mul_add_one_le_card_cells_of_penult B.transpose hn htr
  refine ⟨hcard, le_antisymm ?_ ?_⟩
  · rcases hcase with hc | htr
    · have hk0 := kappaAt_three_zero_add B (by omega)
      exact (B.etzionSilbersteinBound_le_kappaAt (j := 0) (by omega)).trans_eq (by omega)
    · have hk2 := kappaAt_three_two_add B (by omega)
      exact (B.etzionSilbersteinBound_le_kappaAt (j := 2) (by omega)).trans_eq (by omega)
  · rw [B.le_etzionSilbersteinBound_iff (by omega)]; intro j hj
    have hk0 := kappaAt_three_zero_add B (by omega)
    have hk1 := kappaAt_three_one_add B
    have hk2 := kappaAt_three_two_add B (by omega)
    have hle0 := B.colHeight_le ⟨n - 2, by omega⟩
    have hle2 := B.transpose.colHeight_le ⟨n - 2, by omega⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> omega

private theorem isMDSConstructible_three_and_not_two_iff_subdiag {n : ℕ} (B : FerrersBoard n n)
    [B.IsProper] (hn : 3 ≤ n) :
    (IsMDSConstructible B 3 ∧ ¬ IsMDSConstructible B 2) ↔
      (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)} ∨
        (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {(⟨1, by omega⟩, ⟨0, by omega⟩)} := by
  let S := B.cells.filter fun p ↦ p.2.1 < p.1.1
  let pA : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let pB : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hmds2_iff : IsMDSConstructible B 2 ↔ S.card = 0 := by
    rw [isMDSConstructible_two_iff_diagCard_eq_zero B (by omega) le_rfl,
      ← Finset.sum_eq_zero_iff, sum_diagCard_gt_col_eq_card_subdiag B]
  have hmds3_iff : IsMDSConstructible B 3 ↔
      B.etzionSilbersteinBound 3 = ∑ i ∈ Finset.Icc 1 n, (diagCard B i - 2) := by
    rw [isMDSConstructible_iff, ← etzionSilbersteinBound_eq_sum_Icc_col_iff_all B le_rfl (by omega),
      and_iff_right (by omega : 1 ≤ 3), and_iff_right (le_min hn hn)]
  have hdiag : (∑ i ∈ Finset.Icc 1 n, (diagCard B i - 2)) + (2 * n - 1) + S.card = B.cells.card :=
    sum_diagCard_sub_two_add_subdiag B (by omega)
  change (IsMDSConstructible B 3 ∧ ¬ IsMDSConstructible B 2) ↔ S = {pA} ∨ S = {pB}
  constructor
  · rintro ⟨h3, hnot2⟩
    rw [hmds2_iff] at hnot2; rw [hmds3_iff] at h3
    have hcase : B.colHeight ⟨n - 2, by omega⟩ = n ∨
        B.transpose.colHeight ⟨n - 2, by omega⟩ = n := by
      by_contra hneither; push Not at hneither; rcases hneither with ⟨hne1, hne2⟩
      have hle1 : B.colHeight ⟨n - 2, by omega⟩ ≤ n - 1 := by
        have := B.colHeight_le ⟨n - 2, by omega⟩; omega
      have hle2 : B.transpose.colHeight ⟨n - 2, by omega⟩ ≤ n - 1 := by
        have := B.transpose.colHeight_le ⟨n - 2, by omega⟩; omega
      rw [etzionSilbersteinBound_three_of_penult_le B hn hle1 hle2] at h3; omega
    obtain ⟨hcard_le, hbound⟩ := etzionSilbersteinBound_three_of_penult B hn hcase
    rw [hbound] at h3
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    rcases hcase with hc | htr
    · left
      have hpA_mem : pA ∈ S := Finset.mem_filter.mpr
        ⟨FerrersBoard.mem_cells.mpr (FerrersBoard.mem_iff_lt_colHeight.mpr (by dsimp [pA]; omega)),
          by dsimp [pA]; omega⟩
      rw [hz] at hpA_mem ⊢; rw [Finset.mem_singleton.mp hpA_mem]
    · right
      have hpB_mem : pB ∈ S := Finset.mem_filter.mpr
        ⟨FerrersBoard.mem_cells.mpr ((colHeight_transpose_penult_eq_iff B hn).mp htr),
          by dsimp [pB]; omega⟩
      rw [hz] at hpB_mem ⊢; rw [Finset.mem_singleton.mp hpB_mem]
  · intro hor
    have hScard : S.card = 1 := by rcases hor with hA | hB <;> [simp [hA]; simp [hB]]
    have hcase : B.colHeight ⟨n - 2, by omega⟩ = n ∨
        B.transpose.colHeight ⟨n - 2, by omega⟩ = n := by
      rcases hor with hA | hB
      · left
        have hpA : pA ∈ S := hA ▸ Finset.mem_singleton_self pA
        have hlt := FerrersBoard.mem_iff_lt_colHeight.mp
          (FerrersBoard.mem_cells.mp (Finset.mem_filter.mp hpA).1)
        have hle := B.colHeight_le ⟨n - 2, by omega⟩; dsimp [pA] at hlt; omega
      · right
        have hpB : pB ∈ S := hB ▸ Finset.mem_singleton_self pB
        exact (colHeight_transpose_penult_eq_iff B hn).mpr
          (FerrersBoard.mem_cells.mp (Finset.mem_filter.mp hpB).1)
    obtain ⟨hcard_le, hbound⟩ := etzionSilbersteinBound_three_of_penult B hn hcase
    rw [hmds3_iff, hmds2_iff, hbound, hScard]; rw [hScard] at hdiag; omega

private theorem subdiag_eq_singleton_penult_iff_colHeight {n : ℕ} (B : FerrersBoard n n)
    (hn : 3 ≤ n) :
    (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)} ↔
      B.colHeight ⟨n - 2, by omega⟩ = n ∧
        ∀ j : Fin (n - 2), B.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1 := by
  let pA : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  change (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA} ↔ _
  constructor
  · intro hS
    refine ⟨?_, fun j ↦ ?_⟩
    · have hpA : pA ∈ B.cells.filter fun p ↦ p.2.1 < p.1.1 := hS ▸ Finset.mem_singleton_self pA
      have hlt := FerrersBoard.mem_iff_lt_colHeight.mp
        (FerrersBoard.mem_cells.mp (Finset.mem_filter.mp hpA).1)
      have hle := B.colHeight_le ⟨n - 2, by omega⟩; dsimp [pA] at hlt; omega
    · by_contra hgt
      let q : Fin n × Fin n := (⟨j.1 + 1, by omega⟩, ⟨j.1, by omega⟩)
      have hqB : q ∈ B := FerrersBoard.mem_iff_lt_colHeight.mpr (by dsimp [q]; omega)
      have hqS : q ∈ B.cells.filter fun p ↦ p.2.1 < p.1.1 :=
        Finset.mem_filter.mpr ⟨FerrersBoard.mem_cells.mpr hqB, Nat.lt_succ_self j.1⟩
      rw [hS, Finset.mem_singleton] at hqS
      have hv : j.1 = n - 2 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) hqS
      have := j.2; omega
  · rintro ⟨hc, hcol⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, FerrersBoard.mem_cells, FerrersBoard.mem_iff_lt_colHeight,
      Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, pA]
    constructor
    · rintro ⟨hab, hba⟩
      by_cases hb : b.1 < n - 2
      · have hcb : B.colHeight b ≤ b.1 + 1 := by simpa only [Fin.eta] using hcol ⟨b.1, hb⟩
        omega
      · have := a.2; have := b.2; omega
    · rintro ⟨ha, hb⟩; have hb_eq : b = ⟨n - 2, by omega⟩ := Fin.ext hb; rw [hb_eq, hc]; omega

private theorem subdiag_eq_singleton_penult_iff_diagCells {n : ℕ} (B : FerrersBoard n n)
    (hn : 3 ≤ n) :
    (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)} ↔
      diagCells B (n + 1) = {(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)} ∧
        ∀ i ∈ Finset.Icc (n + 2) (n + n - 1), diagCard B i = 0 := by
  let pA : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  have hpA_diag : pA ∈ boardDiag n n (n + 1) := by rw [mem_boardDiag]; dsimp [pA]; omega
  change (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA} ↔ diagCells B (n + 1) = {pA} ∧ _
  constructor
  · intro hS
    refine ⟨?_, fun i hi ↦ ?_⟩
    · ext p; rw [mem_diagCells, Finset.mem_singleton]
      constructor
      · rintro ⟨hpD, hpB⟩
        have heq := mem_boardDiag.mp hpD
        have hpS : p ∈ B.cells.filter fun q ↦ q.2.1 < q.1.1 :=
          Finset.mem_filter.mpr ⟨FerrersBoard.mem_cells.mpr hpB, by omega⟩
        exact Finset.mem_singleton.mp (hS ▸ hpS)
      · rintro rfl
        have hpA_S : pA ∈ B.cells.filter fun q ↦ q.2.1 < q.1.1 := hS ▸ Finset.mem_singleton_self pA
        exact ⟨hpA_diag, FerrersBoard.mem_cells.mp (Finset.mem_filter.mp hpA_S).1⟩
    · rw [diagCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rcases mem_diagCells.mp hp with ⟨hpD, hpB⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
      have heq := mem_boardDiag.mp hpD
      have hpS : p ∈ B.cells.filter fun q ↦ q.2.1 < q.1.1 :=
        Finset.mem_filter.mpr ⟨FerrersBoard.mem_cells.mpr hpB, by omega⟩
      have hp_eq : p = pA := Finset.mem_singleton.mp (hS ▸ hpS)
      subst hp_eq; dsimp [pA] at heq; omega
  · rintro ⟨hd1, hd_tail⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, FerrersBoard.mem_cells, Finset.mem_singleton]
    constructor
    · rintro ⟨habB, hlt⟩
      let i := n + a.1 - b.1
      have habD : (a, b) ∈ diagCells B i := by
        rw [mem_diagCells, mem_boardDiag]; exact ⟨by dsimp [i]; have := b.2; omega, habB⟩
      by_cases hi : i = n + 1
      · rw [hi, hd1, Finset.mem_singleton] at habD; exact habD
      · have hi_mem : i ∈ Finset.Icc (n + 2) (n + n - 1) := by
          rw [Finset.mem_Icc]; have := a.2; omega
        have h0 := hd_tail i hi_mem
        rw [diagCard_def, Finset.card_eq_zero] at h0
        rw [h0] at habD; exact False.elim (Finset.notMem_empty _ habD)
    · intro hab_eq
      rcases Prod.mk.inj hab_eq with ⟨rfl, rfl⟩
      have hpA_D : pA ∈ diagCells B (n + 1) := hd1 ▸ Finset.mem_singleton_self pA
      exact ⟨(mem_diagCells.mp hpA_D).2, by change n - 2 < n - 1; omega⟩

private theorem subdiag_transpose_eq_singleton_iff {n : ℕ} (B : FerrersBoard n n) (hn : 3 ≤ n) :
    (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {(⟨1, by omega⟩, ⟨0, by omega⟩)} ↔
      (B.transpose.cells.filter fun p ↦ p.2.1 < p.1.1) =
        {(⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)} := by
  let pA : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let pB : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  change (B.cells.filter fun p ↦ p.2.1 < p.1.1) = {pB} ↔
    (B.transpose.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA}
  have hmem : ∀ q : Fin n × Fin n,
      q ∈ (B.transpose.cells.filter fun p ↦ p.2.1 < p.1.1) ↔
        (q.2.rev, q.1.rev) ∈ (B.cells.filter fun p ↦ p.2.1 < p.1.1) := fun ⟨a, b⟩ ↦ by
    simp only [Finset.mem_filter, FerrersBoard.mem_cells, FerrersBoard.mem_transpose, Fin.val_rev]
    have := a.2; have := b.2
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩
  have hrevA : (pA.2.rev, pA.1.rev) = pB := by ext <;> simp [pA, pB, Fin.val_rev] <;> omega
  have hrevB : (pB.2.rev, pB.1.rev) = pA := by ext <;> simp [pA, pB, Fin.val_rev]
  constructor
  · intro hB; ext q; rw [hmem q, hB, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun hq ↦ by simpa [hrevB] using congrArg (fun p : Fin n × Fin n ↦ (p.2.rev, p.1.rev)) hq,
      fun hq ↦ hq ▸ hrevA⟩
  · intro hA; ext p
    have hp := hmem (p.2.rev, p.1.rev); simp only [Fin.rev_rev] at hp
    rw [← hp, hA, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨fun hp' ↦
        by simpa [hrevA] using congrArg (fun q : Fin n × Fin n ↦ (q.2.rev, q.1.rev)) hp',
      fun hp' ↦ hp' ▸ hrevB⟩

private def shrinkPenultCol {n : ℕ} (hn : 3 ≤ n) (B : FerrersBoard n n) (k : Fin (n - 1)) : ℕ :=
  if hk : k.1 < n - 2 then B.colHeight ⟨k.1, by omega⟩ else n - 1

private theorem shrinkPenultCol_mono {n : ℕ} (hn : 3 ≤ n) (F : FerrersDiagram n n)
    (hcol : ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1) :
    Monotone (shrinkPenultCol hn F.1) := by
  intro k₁ k₂ hk; have hk' : k₁.1 ≤ k₂.1 := hk; dsimp only [shrinkPenultCol]
  split_ifs with h1 h2 h2
  · exact F.1.colHeight_mono (Fin.le_def.mpr hk')
  · have hc1 := hcol ⟨k₁.1, h1⟩; dsimp only at hc1; omega
  · omega
  · exact le_rfl

private theorem shrinkPenultCol_le {n : ℕ} (hn : 3 ≤ n) (F : FerrersDiagram n n)
    (hcol : ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1) (k : Fin (n - 1)) :
    shrinkPenultCol hn F.1 k ≤ n - 1 := by
  dsimp only [shrinkPenultCol]; split_ifs with hk
  · have hc := hcol ⟨k.1, hk⟩; dsimp only at hc; omega
  · exact le_rfl

private def shrinkPenultDiagram {n : ℕ} (hn : 3 ≤ n) (F : FerrersDiagram n n)
    (hcol : ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1) :
    FerrersDiagram (n - 1) (n - 1) :=
  ⟨FerrersBoard.ofColHeights (shrinkPenultCol hn F.1)
      (shrinkPenultCol_mono hn F hcol) (shrinkPenultCol_le hn F hcol), by
    rw [FerrersBoard.isProper_ofColHeights_iff]
    refine ⟨by omega, ?_, ?_⟩ <;> dsimp only [shrinkPenultCol] <;> split_ifs with h0
    · exact F.2.colHeight_pos ⟨0, by omega⟩
    · omega
    · omega
    · rfl⟩

private theorem colHeight_shrinkPenultDiagram {n : ℕ} (hn : 3 ≤ n) (F : FerrersDiagram n n)
    (hcol : ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1) (k : Fin (n - 1)) :
    (shrinkPenultDiagram hn F hcol).1.colHeight k = shrinkPenultCol hn F.1 k :=
  FerrersBoard.colHeight_ofColHeights (shrinkPenultCol hn F.1)
    (shrinkPenultCol_mono hn F hcol) (shrinkPenultCol_le hn F hcol) k

private def expandPenultCol {n : ℕ} (hn : 3 ≤ n) (B : FerrersBoard (n - 1) (n - 1))
    (j : Fin n) : ℕ :=
  if hj : j.1 < n - 2 then B.colHeight ⟨j.1, by omega⟩ else n

private theorem expandPenultCol_mono {n : ℕ} (hn : 3 ≤ n) (G : FerrersDiagram (n - 1) (n - 1)) :
    Monotone (expandPenultCol hn G.1) := by
  intro j₁ j₂ hj; have hj' : j₁.1 ≤ j₂.1 := hj; dsimp only [expandPenultCol]
  split_ifs with h1 h2 h2
  · exact G.1.colHeight_mono (Fin.le_def.mpr hj')
  · exact (G.1.colHeight_le ⟨j₁.1, by omega⟩).trans (by omega)
  · omega
  · exact le_rfl

private theorem expandPenultCol_le {n : ℕ} (hn : 3 ≤ n) (G : FerrersDiagram (n - 1) (n - 1))
    (j : Fin n) : expandPenultCol hn G.1 j ≤ n := by
  dsimp only [expandPenultCol]; split_ifs with hj
  · exact (G.1.colHeight_le ⟨j.1, by omega⟩).trans (by omega)
  · exact le_rfl

private def expandPenultDiagram {n : ℕ} (hn : 3 ≤ n) (G : FerrersDiagram (n - 1) (n - 1)) :
    FerrersDiagram n n :=
  ⟨FerrersBoard.ofColHeights (expandPenultCol hn G.1)
      (expandPenultCol_mono hn G) (expandPenultCol_le hn G), by
    rw [FerrersBoard.isProper_ofColHeights_iff]
    refine ⟨by omega, ?_, ?_⟩ <;> dsimp only [expandPenultCol] <;> split_ifs with h0
    · exact G.2.colHeight_pos ⟨0, by omega⟩
    · omega
    · omega
    · rfl⟩

private theorem colHeight_expandPenultDiagram {n : ℕ} (hn : 3 ≤ n)
    (G : FerrersDiagram (n - 1) (n - 1)) (j : Fin n) :
    (expandPenultDiagram hn G).1.colHeight j = expandPenultCol hn G.1 j :=
  FerrersBoard.colHeight_ofColHeights (expandPenultCol hn G.1)
    (expandPenultCol_mono hn G) (expandPenultCol_le hn G) j

private theorem card_filter_penult_colHeight_eq_catalan {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun F : FerrersDiagram n n ↦
        F.1.colHeight ⟨n - 2, by omega⟩ = n ∧
          ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1).card =
      catalan (n - 2) := by
  have hcat := card_mdsConstructible_two_square (n := n - 1) (by omega)
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub] at hcat; rw [← hcat]
  refine Finset.card_bij
    (fun F hF ↦ shrinkPenultDiagram hn F (Finset.mem_filter.mp hF).2.2) ?_ ?_ ?_
  · intro F hF
    let G := shrinkPenultDiagram hn F (Finset.mem_filter.mp hF).2.2; have := G.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isMDSConstructible_two_iff_colHeight_le G.1 (by omega) le_rfl]
    intro k; rw [colHeight_shrinkPenultDiagram]; dsimp only [shrinkPenultCol]
    split_ifs with hk
    · exact (Finset.mem_filter.mp hF).2.2 ⟨k.1, hk⟩
    · have := k.2; omega
  · intro F₁ hF₁ F₂ hF₂ heq
    have := F₁.2; have := F₂.2
    rcases (Finset.mem_filter.mp hF₁).2 with ⟨hc₁, _⟩
    rcases (Finset.mem_filter.mp hF₂).2 with ⟨hc₂, _⟩
    refine Subtype.ext (FerrersBoard.ext_colHeight fun j ↦ ?_)
    by_cases hj : j.1 < n - 2
    · have hcol_eq := congrArg (fun G : FerrersDiagram (n - 1) (n - 1) ↦
        G.1.colHeight ⟨j.1, by omega⟩) heq
      rw [colHeight_shrinkPenultDiagram, colHeight_shrinkPenultDiagram] at hcol_eq
      dsimp only [shrinkPenultCol] at hcol_eq; simpa only [hj, ↓reduceDIte] using hcol_eq
    · by_cases hj2 : j.1 = n - 2
      · have hjeq : j = ⟨n - 2, by omega⟩ := Fin.ext hj2
        rw [hjeq, hc₁, hc₂]
      · have hjeq : j = ⟨n - 1, Nat.sub_lt F₁.1.col_pos Nat.one_pos⟩ :=
          Fin.ext (by change j.1 = n - 1; have := j.2; omega)
        rw [hjeq, F₁.2.colHeight_last, F₂.2.colHeight_last]
  · intro G hG
    have := G.2
    have hG_col : ∀ k : Fin (n - 1), G.1.colHeight k ≤ k.1 + 1 :=
      (isMDSConstructible_two_iff_colHeight_le G.1 (by omega) le_rfl).mp
        (Finset.mem_filter.mp hG).2
    let F := expandPenultDiagram hn G
    have hF_mem : F ∈ Finset.univ.filter fun F : FerrersDiagram n n ↦
        F.1.colHeight ⟨n - 2, by omega⟩ = n ∧
          ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun j ↦ ?_⟩
      · rw [colHeight_expandPenultDiagram]; dsimp only [expandPenultCol]
        split_ifs with hlt <;> [omega; rfl]
      · rw [colHeight_expandPenultDiagram]; dsimp only [expandPenultCol]
        simpa only [j.2, ↓reduceDIte] using hG_col ⟨j.1, by omega⟩
    refine ⟨F, hF_mem, Subtype.ext (FerrersBoard.ext_colHeight fun k ↦ ?_)⟩
    rw [colHeight_shrinkPenultDiagram]; dsimp only [shrinkPenultCol]
    split_ifs with hk
    · rw [colHeight_expandPenultDiagram]; dsimp only [expandPenultCol]
      simp only [hk, ↓reduceDIte, Fin.eta]
    · have hkeq : k = ⟨n - 1 - 1, Nat.sub_lt G.1.col_pos Nat.one_pos⟩ :=
        Fin.ext (by change k.1 = n - 1 - 1; have := k.2; omega)
      rw [hkeq, G.2.colHeight_last]

/-- For `3 ≤ n`, the number of `n × n` Ferrers diagrams `F` whose `(n + 1)`-th diagonal
intersection is `{(n - 1, n - 2)}` and whose higher diagonals `i ≥ n + 2` are empty equals
`catalan (n - 2)`. -/
theorem card_ferrersDiagram_diagCells_succ_singleton {n : ℕ} (hn : 3 ≤ n) :
    Nat.card {F : FerrersDiagram n n //
        diagCells F.1 (n + 1) =
            {((⟨n - 1, by omega⟩ : Fin n), (⟨n - 2, by omega⟩ : Fin n))} ∧
          ∀ i ∈ Finset.Icc (n + 2) (n + n - 1), diagCard F.1 i = 0} =
      catalan (n - 2) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← card_filter_penult_colHeight_eq_catalan hn]
  refine Finset.card_bij (fun F _ ↦ F) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro F hF
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ F,
      (subdiag_eq_singleton_penult_iff_colHeight F.1 hn).mp
        ((subdiag_eq_singleton_penult_iff_diagCells F.1 hn).mpr (Finset.mem_filter.mp hF).2)⟩
  · intro F hF
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ F,
      (subdiag_eq_singleton_penult_iff_diagCells F.1 hn).mp
        ((subdiag_eq_singleton_penult_iff_colHeight F.1 hn).mpr (Finset.mem_filter.mp hF).2)⟩, rfl⟩

/-- For `3 ≤ n`, the number of `n × n` Ferrers diagrams `F` such that `(F, 3)` is
MDS-constructible and `(F, 2)` is not MDS-constructible equals `2 * catalan (n - 2)`. -/
theorem card_mdsConstructible_three_not_two {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun F : FerrersDiagram n n ↦
        IsMDSConstructible F.1 3 ∧ ¬ IsMDSConstructible F.1 2).card =
      2 * catalan (n - 2) := by
  let S₃₂ := Finset.univ.filter fun F : FerrersDiagram n n ↦
    IsMDSConstructible F.1 3 ∧ ¬ IsMDSConstructible F.1 2
  let pA : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩)
  let pB : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  have hpAB_ne : ({pA} : Finset (Fin n × Fin n)) ≠ {pB} := fun heq ↦ by
    have hmem : pA ∈ ({pB} : Finset (Fin n × Fin n)) := heq ▸ Finset.mem_singleton_self pA
    have hv : n - 1 = 1 :=
      congrArg (fun p : Fin n × Fin n ↦ p.1.1) (Finset.mem_singleton.mp hmem); omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := S₃₂)
    (p := fun F : FerrersDiagram n n ↦ (F.1.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA})
  have hleft_eq : (S₃₂.filter fun F ↦ (F.1.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA}) =
      Finset.univ.filter fun F : FerrersDiagram n n ↦
        F.1.colHeight ⟨n - 2, by omega⟩ = n ∧
          ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1 := by
    ext F; have := F.2
    simp only [S₃₂, Finset.mem_filter, Finset.mem_univ, true_and,
      isMDSConstructible_three_and_not_two_iff_subdiag F.1 hn,
      ← subdiag_eq_singleton_penult_iff_colHeight F.1 hn]
    exact ⟨fun ⟨_, hA⟩ ↦ hA, fun hA ↦ ⟨Or.inl hA, hA⟩⟩
  have hright_eq : (S₃₂.filter fun F ↦ ¬ (F.1.cells.filter fun p ↦ p.2.1 < p.1.1) = {pA}) =
      Finset.univ.filter fun F : FerrersDiagram n n ↦
        (F.1.cells.filter fun p ↦ p.2.1 < p.1.1) = {pB} := by
    ext F; have := F.2
    simp only [S₃₂, Finset.mem_filter, Finset.mem_univ, true_and,
      isMDSConstructible_three_and_not_two_iff_subdiag F.1 hn]
    exact ⟨fun ⟨hor, hnotA⟩ ↦ hor.resolve_left hnotA,
      fun hB ↦ ⟨Or.inr hB, fun hA ↦ hpAB_ne (hA.symm.trans hB)⟩⟩
  have hsym_card :
      (Finset.univ.filter fun F : FerrersDiagram n n ↦
          (F.1.cells.filter fun p ↦ p.2.1 < p.1.1) = {pB}).card =
        (Finset.univ.filter fun F : FerrersDiagram n n ↦
          F.1.colHeight ⟨n - 2, by omega⟩ = n ∧
            ∀ j : Fin (n - 2), F.1.colHeight ⟨j.1, by omega⟩ ≤ j.1 + 1).card := by
    refine Finset.card_bij (fun F _ ↦ ferrersDiagramTransposeEquiv n n F) ?_
      (fun _ _ _ _ h ↦ (ferrersDiagramTransposeEquiv n n).injective h) ?_
    · intro F hF
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [coe_ferrersDiagramTransposeEquiv_apply]
      exact (subdiag_eq_singleton_penult_iff_colHeight F.1.transpose hn).mp
        ((subdiag_transpose_eq_singleton_iff F.1 hn).mp (Finset.mem_filter.mp hF).2)
    · intro G hG
      have hA := (subdiag_eq_singleton_penult_iff_colHeight G.1 hn).mpr (Finset.mem_filter.mp hG).2
      refine ⟨ferrersDiagramTransposeEquiv n n G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ferrersDiagramTransposeEquiv_self G⟩
      rwa [coe_ferrersDiagramTransposeEquiv_apply,
        subdiag_transpose_eq_singleton_iff G.1.transpose hn, G.1.transpose_transpose]
  change S₃₂.card = 2 * catalan (n - 2)
  rw [← hsplit, hleft_eq, hright_eq, hsym_card, card_filter_penult_colHeight_eq_catalan hn]; ring

/-- For `3 ≤ n`, the number of square `n × n` Ferrers diagrams `F` for which `(F, 3)` is
MDS-constructible equals `catalan (n - 1) + 2 * catalan (n - 2)`. -/
theorem card_mdsConstructible_three_square {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 3).card =
      catalan (n - 1) + 2 * catalan (n - 2) := by
  let S₃ := Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 3
  have hsplit := Finset.card_filter_add_card_filter_not (s := S₃)
    (p := fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 2)
  have hleft : (S₃.filter fun F ↦ IsMDSConstructible F.1 2) =
      Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 2 := by
    ext F; have := F.2; simp only [S₃, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h2 ↦ ⟨isMDSConstructible_three_of_two F.1 hn h2, h2⟩⟩
  have hright : (S₃.filter fun F ↦ ¬ IsMDSConstructible F.1 2) =
      Finset.univ.filter fun F : FerrersDiagram n n ↦
        IsMDSConstructible F.1 3 ∧ ¬ IsMDSConstructible F.1 2 := by ext F; simp [S₃]
  change S₃.card = _
  rw [← hsplit, hleft, hright, card_mdsConstructible_two_square (by omega),
    card_mdsConstructible_three_not_two hn]

private theorem mul_catalan_pred_eq_choose {m : ℕ} (hm : 1 ≤ m) :
    m * catalan (m - 1) = (2 * m - 2).choose (m - 1) := by
  have hmul := mul_card_generalizedDyckPaths hm le_rfl
  rw [card_generalizedDyckPaths_diag_eq_catalan hm] at hmul
  rwa [show m + 1 - m = 1 by omega, one_mul, show m + m - 2 = 2 * m - 2 by omega] at hmul

/-- Binomial-coefficient form of the number of square `n × n` Ferrers diagrams MDS-constructible
at `d = 3` for `3 ≤ n`. -/
theorem card_mdsConstructible_three_square_choose {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 3).card =
      (2 * n - 2).choose (n - 1) / n + 2 * (2 * n - 4).choose (n - 2) / (n - 1) := by
  rw [card_mdsConstructible_three_square hn]
  have hc1 := mul_catalan_pred_eq_choose (m := n) (by omega)
  have hc2 := mul_catalan_pred_eq_choose (m := n - 1) (by omega)
  rw [show 2 * (n - 1) - 2 = 2 * n - 4 by omega, show n - 1 - 1 = n - 2 by omega] at hc2
  have hterm1 : (2 * n - 2).choose (n - 1) / n = catalan (n - 1) := by
    rw [← hc1, Nat.mul_div_right _ (by omega : 0 < n)]
  have hterm2 : 2 * (2 * n - 4).choose (n - 2) / (n - 1) = 2 * catalan (n - 2) := by
    rw [show 2 * (2 * n - 4).choose (n - 2) = (n - 1) * (2 * catalan (n - 2)) by rw [← hc2]; ring,
      Nat.mul_div_right _ (by omega : 0 < n - 1)]
  rw [hterm1, hterm2]

/-- Exact `ℚ`-valued formula for the number of square `n × n` Ferrers diagrams MDS-constructible
at `d = 3` for `3 ≤ n`. -/
theorem card_mdsConstructible_three_square_rat {n : ℕ} (hn : 3 ≤ n) :
    ((Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 3).card : ℚ) =
      (1 / (n : ℚ)) * ((2 * n - 2).choose (n - 1) : ℚ) +
        (2 / ((n : ℚ) - 1)) * ((2 * n - 4).choose (n - 2) : ℚ) := by
  rw [card_mdsConstructible_three_square hn]; push_cast
  have hc1 : (n : ℚ) * (catalan (n - 1) : ℚ) = ((2 * n - 2).choose (n - 1) : ℚ) := by
    exact_mod_cast mul_catalan_pred_eq_choose (m := n) (by omega)
  have hc2_nat := mul_catalan_pred_eq_choose (m := n - 1) (by omega)
  rw [show 2 * (n - 1) - 2 = 2 * n - 4 by omega, show n - 1 - 1 = n - 2 by omega] at hc2_nat
  have hc2 : (((n - 1 : ℕ) : ℚ)) * (catalan (n - 2) : ℚ) = ((2 * n - 4).choose (n - 2) : ℚ) := by
    exact_mod_cast hc2_nat
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hc2
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ (n : ℚ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have ht1 : (catalan (n - 1) : ℚ) = (1 / (n : ℚ)) * ((2 * n - 2).choose (n - 1) : ℚ) := by
    rw [← hc1, one_div, inv_mul_cancel_left₀ hn0]
  have ht2 : 2 * (catalan (n - 2) : ℚ) =
      (2 / ((n : ℚ) - 1)) * ((2 * n - 4).choose (n - 2) : ℚ) := by
    rw [← hc2, div_eq_mul_inv]; field_simp [hn1]
  rw [ht1, ht2]

end CountSquareRankThree

end Papers.arxiv_2209_05114
