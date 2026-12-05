module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QRook
public import PaperLib.Combinatorics.Enumerative.HaglundRank
public import PaperLib.InformationTheory.Coding.FerrersRank
public import Papers.arxiv_2209_05114.Basic

/-!
# Row-Shrunk Column Deletion and Diagonal Defect Propagation on Ferrers Diagrams

This module formalizes row-shrunk rightmost-column deletion on Ferrers boards together with the
diagonal structure, truncation, and step-propagation lemmas from Gruica and Ravagnani's paper on
the rook theory of the Etzion–Silberstein conjecture (`arXiv:2209.05114`):

1. **Row-shrunk rightmost-column deletion (`dropLastColProper`,
   `nonAttackingRooksDropLastColProperEquiv`, `qRookPoly_dropLastColProper`,
   `haglundRankPoly_dropLastColProper`, `etzionSilbersteinBound_dropLastColProper`)**: deleting
   the rightmost column of an `n × m` Ferrers board (`2 ≤ m`) while shrinking the ambient row
   height to `B.colHeight ⟨m - 2, _⟩`, preserving properness, cell count, `rookInv`, `qRookPoly`,
   `haglundRankPoly`, and `etzionSilbersteinBound`, together with the diagonal shift identities
   relating `diagCard B i` to `diagCard (dropLastColProper B hm) (i - 1)`.
2. **Diagonal structure and defect propagation (`diagCard_eq_of_one_le_etzionSilbersteinBound`,
   `sum_min_diagCard_eq_sum_max`, `diagCard_succ_le_of_lt_min`, `diagCard_le_pred_of_min_lt`,
   `diagCard_le_pred_of_lt_card_filter_min`)**: exact evaluation `diagCard B i = i` for
   `1 ≤ i ≤ r` when `1 ≤ B.etzionSilbersteinBound r`, sharp vanishing and truncation bounds on
   diagonal sums, strict-defect propagation across diagonals, and tail upper bounds
   `diagCard B i ≤ r - 1`, together with counterexamples for two internal boundary cases
   (`sum_min_diagCard_ne_colHeight_trunc_board15`, `not_diagCard_succ_le_full_three_at_one`).

## Main declarations

- `dropLastColProper`, `instIsProperDropLastColProper`,
  `etzionSilbersteinBound_dropLastColProper`, `diagCard_eq_succ_dropLastColProper`,
  `diagCard_eq_dropLastColProper_of_gt`.
- `nonAttackingRooksDropLastColProperEquiv`, `qRookPoly_dropLastColProper`,
  `haglundRankPoly_dropLastColProper`.
- `diagCard_eq_of_one_le_etzionSilbersteinBound`, `sum_min_diagCard_eq_sum_max`,
  `diagCard_succ_le_of_lt_min`, `diagCard_le_pred_of_min_lt`,
  `diagCard_le_pred_of_lt_card_filter_min`.
- `sum_min_diagCard_ne_colHeight_trunc_board15`, `not_diagCard_succ_le_full_three_at_one`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{sec:2}`):

- Rightmost-column deletion in `\label{lem:techn}` (`main.tex:753–767`, `924–935`):
  `dropLastColProper`, `diagCard_eq_succ_dropLastColProper`, `diagCard_eq_dropLastColProper_of_gt`,
  `nonAttackingRooksDropLastColProperEquiv`, `qRookPoly_dropLastColProper`,
  `haglundRankPoly_dropLastColProper`, `etzionSilbersteinBound_dropLastColProper`.
- `\label{cl:1}` (`main.tex:768–777`): `diagCard_eq_of_one_le_etzionSilbersteinBound`.
- `\label{cl:2}` (`main.tex:782–792`): `board15`, `sum_min_diagCard_ne_colHeight_trunc_board15`,
  `diagCard_eq_zero_of_max_lt`, `sum_min_diagCard_eq_sum_max`,
  `sum_min_diagCard_eq_sum_colHeight_of_le`, `diagCard_dropLastColProper_eq_zero_of_gt`.
- `\label{cl:4}` (`main.tex:830–854`): `not_diagCard_succ_le_full_three_at_one`,
  `diagCard_succ_le_of_min_le`, `diagCard_anti_of_min_le`, `diagCard_succ_le_of_lt_min`,
  `diagCard_succ_le_of_lt_min_of_le`, `diagCard_min_succ_lt`, `diagCard_le_pred_of_min_lt`.
- `\label{cl:3}` (`main.tex:858–893`): `diagCard_le_pred_of_lt_card_filter_min`.

## Formalization notes

1. **Internal proof step `\label{cl:2}` upper index (`main.tex:782–792`)**: Inside the proof of
   `\label{lem:techn}`, `\label{cl:2}` asserts `|D_i ∩ F| = 0` for `i ≥ c_{m - 1} + m`, hence
   `∑_{i = 1}^{m + n - 1} min(r, |D_i ∩ F|) = ∑_{i = 1}^{c_{m - 1} + m - 1} min(r, |D_i ∩ F|)`.
   When `n ≥ c_{m - 1} + m`, cells in the rightmost column `b = m` with `c_{m - 1} + m ≤ a ≤ n`
   still belong to `F`; on the proper `5 × 2` diagram `F = [1, 5]` (`board15`) at `r = 1`, the
   full sum is `5` whereas the truncated sum up to `c_1 + 2 - 1 = 2` is `2`
   (`sum_min_diagCard_ne_colHeight_trunc_board15`). The sharp vanishing threshold on `F` is
   `max n (c_{m - 1} + m - 1)` (`sum_min_diagCard_eq_sum_max`), while on the shrunk board `F'`
   diagonals vanish unconditionally above `c_{m - 1} + m - 2`
   (`diagCard_dropLastColProper_eq_zero_of_gt`), so `\label{lem:techn}` itself holds
   unconditionally as stated without restricting `n`.
2. **Internal proof step `\label{cl:4}` boundary `i = r` (`main.tex:830–846`)**: The first part of
   `\label{cl:4}` writes `r ≤ i < min{n, m}` rather than `r < i < min{n, m}` (`|D_i \ F| ≥ 1`
   fails at `i = r` where `|D_r ∩ F| = r`); on `FerrersBoard.full 3 3` at `r = 1, i = 1`,
   `|D_1 ∩ F| = 1 ≤ 1` whereas `|D_2 ∩ F| = 2 > 1` (`not_diagCard_succ_le_full_three_at_one`).
   Using the strict inequality `r < i < min{n, m}` (`diagCard_succ_le_of_lt_min_of_le`) matches
   its sole invocation at `i = i_s > r` in `\label{cl:3}`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics
open scoped Polynomial

/-! ### Row-shrunk rightmost-column deletion board `dropLastColProper` -/

/-- Delete the rightmost column of an `n × m` Ferrers board `B` (`2 ≤ m`) and shrink the ambient
row count to `B.colHeight ⟨m - 2, _⟩`, producing a `B.colHeight ⟨m - 2, _⟩ × (m - 1)` Ferrers
board. -/
def dropLastColProper {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m) :
    FerrersBoard (B.colHeight ⟨m - 2, by omega⟩) (m - 1) where
  cells := Finset.univ.filter fun p ↦
    (⟨p.1.1, lt_of_lt_of_le p.1.2 (B.colHeight_le _)⟩,
      ⟨p.2.1, lt_of_lt_of_le p.2.2 (Nat.sub_le m 1)⟩) ∈ B.cells
  up_mem {i i' j} hi hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact B.up_mem (Fin.le_def.mpr (Fin.le_def.mp hi)) hp
  right_mem {i j j'} hj hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact B.right_mem (Fin.le_def.mpr (Fin.le_def.mp hj)) hp

/-- Definitional unfolding of `dropLastColProper`. -/
theorem dropLastColProper_def {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m) :
    (dropLastColProper B hm).cells =
      Finset.univ.filter fun p ↦
        (⟨p.1.1, lt_of_lt_of_le p.1.2 (B.colHeight_le _)⟩,
          ⟨p.2.1, lt_of_lt_of_le p.2.2 (Nat.sub_le m 1)⟩) ∈ B.cells := by rfl

@[simp, grind =]
theorem mem_dropLastColProper {n m : ℕ} {B : FerrersBoard n m} {hm : 2 ≤ m}
    {p : Fin (B.colHeight ⟨m - 2, by omega⟩) × Fin (m - 1)} :
    p ∈ dropLastColProper B hm ↔
      (⟨p.1.1, lt_of_lt_of_le p.1.2 (B.colHeight_le _)⟩, ⟨p.2.1, by omega⟩) ∈ B := by
  simp [← FerrersBoard.mem_cells, dropLastColProper_def]

@[simp]
theorem colHeight_dropLastColProper {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m)
    (j : Fin (m - 1)) :
    (dropLastColProper B hm).colHeight j = B.colHeight ⟨j.1, by omega⟩ := by
  change (Finset.univ.filter fun i ↦ (i, j) ∈ dropLastColProper B hm).card =
    (Finset.univ.filter fun i : Fin n ↦ (i, ⟨j.1, by omega⟩) ∈ B).card
  refine Finset.card_bij (fun i _ ↦ (⟨i.1, lt_of_lt_of_le i.2 (B.colHeight_le _)⟩ : Fin n))
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_dropLastColProper] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h; rw [Fin.ext_iff] at h; exact Fin.ext h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hic : i.1 < B.colHeight ⟨m - 2, by omega⟩ :=
      lt_of_lt_of_le (FerrersBoard.mem_iff_lt_colHeight.mp hi)
        (B.colHeight_mono (Fin.le_def.mpr (by dsimp only; have := j.2; omega)))
    exact ⟨⟨i.1, hic⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_dropLastColProper.mpr hi⟩,
      rfl⟩

/-- Deleting the rightmost column of a proper `n × m` Ferrers board (`2 ≤ m`) and shrinking the
row height to `B.colHeight ⟨m - 2, _⟩` yields a proper Ferrers board. -/
instance instIsProperDropLastColProper {n m : ℕ} (B : FerrersBoard n m) [h : B.IsProper]
    (hm : 2 ≤ m) : (dropLastColProper B hm).IsProper := by
  rw [FerrersBoard.isProper_iff_colHeight]
  refine ⟨h.colHeight_pos _, by omega, fun j ↦ ?_, ?_⟩
  · rw [colHeight_dropLastColProper]; exact h.colHeight_pos _
  · rw [colHeight_dropLastColProper]; congr 1

/-- Shrinking the ambient row count after deleting the rightmost column preserves the total cell
count. -/
theorem card_cells_dropLastColProper_eq {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1) :
    (dropLastColProper B hm).cells.card = B.dropLastCol.cells.card := by
  rw [(dropLastColProper B hm).card_cells_eq_sum_colHeight,
    B.dropLastCol.card_cells_eq_sum_colHeight]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colHeight_dropLastColProper, FerrersBoard.colHeight_dropLastCol]; rfl

/-- Shrinking the ambient row count after deleting the rightmost column preserves every
column-height deletion sum `kappaAt`. -/
theorem kappaAt_dropLastColProper {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1)
    (d j : ℕ) :
    (dropLastColProper B hm).kappaAt d j = B.dropLastCol.kappaAt d j := by
  rw [FerrersBoard.kappaAt_def, FerrersBoard.kappaAt_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [colHeight_dropLastColProper, FerrersBoard.colHeight_dropLastCol]; rfl

/-- Shrinking the ambient row count after deleting the rightmost column preserves the
Etzion–Silberstein bound. -/
theorem etzionSilbersteinBound_dropLastColProper {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (d : ℕ) :
    (dropLastColProper B hm).etzionSilbersteinBound d =
      B.dropLastCol.etzionSilbersteinBound d := by
  rw [FerrersBoard.etzionSilbersteinBound_def, FerrersBoard.etzionSilbersteinBound_def]
  split_ifs with hd
  · congr 1; funext j; exact kappaAt_dropLastColProper B hm d j
  · exact card_cells_dropLastColProper_eq B hm

private theorem card_diagCells_filter_lt_eq_dropLastColProper {n m : ℕ} (B : FerrersBoard n m)
    (hm : 2 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) :
    ((diagCells B i).filter fun p ↦ p.2.1 < m - 1).card =
      diagCard (dropLastColProper B hm) (i - 1) := by
  symm
  rw [diagCard_def]
  refine Finset.card_bij
    (fun p _ ↦
      ((⟨p.1.1, lt_of_lt_of_le p.1.2 (B.colHeight_le _)⟩ : Fin n), (⟨p.2.1, by omega⟩ : Fin m)))
    ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    rcases mem_diagCells.mp hp with ⟨hpD, hpB⟩
    have heq := mem_boardDiag.mp hpD; dsimp only at heq
    refine Finset.mem_filter.mpr ⟨mem_diagCells.mpr ⟨?_, mem_dropLastColProper.mp hpB⟩, b.2⟩
    rw [mem_boardDiag]; dsimp only; omega
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [Fin.ext_iff] at h1 h2; exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro ⟨a, b⟩ hq
    rcases Finset.mem_filter.mp hq with ⟨hqD, hblt⟩
    rcases mem_diagCells.mp hqD with ⟨hqDiag, hqB⟩
    have heq := mem_boardDiag.mp hqDiag; dsimp only at heq hblt
    have hac : a.1 < B.colHeight ⟨m - 2, by omega⟩ :=
      lt_of_lt_of_le (FerrersBoard.mem_iff_lt_colHeight.mp hqB)
        (B.colHeight_mono (Fin.le_def.mpr (by dsimp only; omega)))
    refine ⟨(⟨a.1, hac⟩, ⟨b.1, hblt⟩), mem_diagCells.mpr ⟨?_, mem_dropLastColProper.mpr hqB⟩, rfl⟩
    rw [mem_boardDiag]; dsimp only; omega

/-- For any proper `n × m` Ferrers board `B` with `2 ≤ m` and diagonal index `1 ≤ i ≤ n`, deleting
the rightmost column removes exactly one cell `(i - 1, m - 1)` from `D_i ∩ B`, so
`diagCard B i = diagCard (dropLastColProper B hm) (i - 1) + 1`. -/
theorem diagCard_eq_succ_dropLastColProper {n m : ℕ} (B : FerrersBoard n m) [h : B.IsProper]
    (hm : 2 ≤ m) {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    diagCard B i = diagCard (dropLastColProper B hm) (i - 1) + 1 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := diagCells B i)
    (fun p ↦ p.2.1 < m - 1)).symm
  rw [← diagCard_def, card_diagCells_filter_lt_eq_dropLastColProper B hm hi1] at hpart
  have hlast :
      ((diagCells B i).filter fun p ↦ ¬ p.2.1 < m - 1) =
        {((⟨i - 1, by omega⟩ : Fin n), (⟨m - 1, by omega⟩ : Fin m))} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_diagCells, mem_boardDiag, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff]
    constructor
    · rintro ⟨⟨heq, _⟩, hb⟩; have hb2 := b.2; omega
    · rintro ⟨ha, hb⟩
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have hmem : (a, ⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩) ∈ B := h.last_col_mem a
      have hbeq : (⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩ : Fin m) = b := Fin.ext hb.symm
      exact hbeq ▸ hmem
  rw [hlast, Finset.card_singleton] at hpart; exact hpart

/-- For any `n × m` Ferrers board `B` with `2 ≤ m` and diagonal index `n + 1 ≤ i`, the rightmost
column does not meet `D_i`, so `diagCard B i = diagCard (dropLastColProper B hm) (i - 1)`. -/
theorem diagCard_eq_dropLastColProper_of_gt {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m)
    {i : ℕ} (hi : n + 1 ≤ i) :
    diagCard B i = diagCard (dropLastColProper B hm) (i - 1) := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := diagCells B i)
    (fun p ↦ p.2.1 < m - 1)).symm
  rw [← diagCard_def, card_diagCells_filter_lt_eq_dropLastColProper B hm (by omega)] at hpart
  have hemp : ((diagCells B i).filter fun p ↦ ¬ p.2.1 < m - 1) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpD, hb⟩
    have heq := mem_boardDiag.mp (mem_diagCells.mp hpD).1
    have ha := a.2; have hb2 := b.2; dsimp only at heq hb; omega
  rw [hemp, Finset.card_empty, add_zero] at hpart; exact hpart

/-- Every diagonal of `dropLastColProper B hm` of index strictly greater than
`B.colHeight ⟨m - 2, _⟩ + m - 2` is empty. -/
theorem diagCard_dropLastColProper_eq_zero_of_gt {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m)
    {j : ℕ} (hj : B.colHeight ⟨m - 2, by omega⟩ + m - 2 < j) :
    diagCard (dropLastColProper B hm) j = 0 :=
  diagCard_eq_zero_of_gt (dropLastColProper B hm) (by omega)

/-- Row-inclusion cell embedding from `Fin (B.colHeight ⟨m + 1 - 2, _⟩) × Fin m` into
`Fin n × Fin m`. -/
def dropLastColProperEmb {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1) :
    Fin (B.colHeight ⟨m + 1 - 2, by omega⟩) × Fin m ↪ Fin n × Fin m where
  toFun p := (Fin.castLE (B.colHeight_le _) p.1, p.2)
  inj' p₁ p₂ h :=
    Prod.ext (Fin.ext (by simpa using congrArg (fun q : Fin n × Fin m ↦ q.1.1) h))
      (Prod.mk.inj h).2

@[simp]
theorem dropLastColProperEmb_apply {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1)
    (p : Fin (B.colHeight ⟨m + 1 - 2, by omega⟩) × Fin m) :
    dropLastColProperEmb B hm p = (Fin.castLE (B.colHeight_le _) p.1, p.2) := by rfl

/-! ### Non-attacking rook equivalence and invariance of `qRookPoly` and `haglundRankPoly` -/

private theorem dropLastColProperEmb_mem_dropLastCol {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (p) :
    dropLastColProperEmb B hm p ∈ B.dropLastCol ↔ p ∈ dropLastColProper B hm := by
  rw [FerrersBoard.mem_dropLastCol, mem_dropLastColProper, dropLastColProperEmb_apply]
  have hp_eq :
      (Fin.castLE (B.colHeight_le _) p.1, p.2.castSucc) =
        (⟨p.1.1, lt_of_lt_of_le p.1.2 (B.colHeight_le _)⟩, ⟨p.2.1, by omega⟩) :=
    Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  rw [hp_eq]

private theorem isNonAttacking_map_dropLastColProperEmb {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (C : Finset (Fin (B.colHeight ⟨m + 1 - 2, by omega⟩) × Fin m)) :
    IsNonAttacking (C.map (dropLastColProperEmb B hm)) ↔ IsNonAttacking C := by
  simp only [isNonAttacking_iff, Finset.mem_map]
  constructor
  · intro h p hp q hq hpq
    have hne : dropLastColProperEmb B hm p ≠ dropLastColProperEmb B hm q :=
      fun heq ↦ hpq ((dropLastColProperEmb B hm).injective heq)
    have h1 := h (dropLastColProperEmb B hm p) ⟨p, hp, rfl⟩
      (dropLastColProperEmb B hm q) ⟨q, hq, rfl⟩ hne
    refine ⟨fun hr ↦ h1.1 ?_, fun hcol ↦ h1.2 hcol⟩
    simp only [dropLastColProperEmb_apply, hr]
  · rintro h _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    have hpq : p ≠ q := fun heq ↦ hne (congrArg (dropLastColProperEmb B hm) heq)
    have h1 := h p hp q hq hpq
    refine ⟨fun hr ↦ h1.1 ?_, h1.2⟩
    have hv : p.1.1 = q.1.1 := by
      simpa only [dropLastColProperEmb_apply, Fin.val_castLE] using congrArg Fin.val hr
    exact Fin.ext hv

private theorem map_filter_dropLastColProperEmb_eq {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) {C' : Finset (Fin n × Fin m)} (hsub : C' ⊆ B.dropLastCol.cells) :
    ((dropLastColProper B hm).cells.filter
        fun p ↦ dropLastColProperEmb B hm p ∈ C').map (dropLastColProperEmb B hm) =
      C' := by
  ext ⟨i, j⟩
  simp only [Finset.mem_map, Finset.mem_filter, FerrersBoard.mem_cells]
  constructor
  · rintro ⟨p, ⟨_, hpC'⟩, hpq⟩; rwa [← hpq]
  · intro hqC'
    have hqB : (i, j.castSucc) ∈ B :=
      FerrersBoard.mem_dropLastCol.mp (FerrersBoard.mem_cells.mp (hsub hqC'))
    have hic : i.1 < B.colHeight ⟨m + 1 - 2, by omega⟩ :=
      lt_of_lt_of_le (FerrersBoard.mem_iff_lt_colHeight.mp hqB)
        (B.colHeight_mono (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; have := j.2; omega)))
    refine ⟨(⟨i.1, hic⟩, j), ⟨mem_dropLastColProper.mpr hqB, hqC'⟩, rfl⟩

private theorem filter_dropLastColProperEmb_mem_nonAttackingRooks {n m r : ℕ}
    (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1) (C' : nonAttackingRooks B.dropLastCol r) :
    ((dropLastColProper B hm).cells.filter fun p ↦ dropLastColProperEmb B hm p ∈ C'.1) ∈
      nonAttackingRooks (dropLastColProper B hm) r := by
  obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp C'.2
  let S := (dropLastColProper B hm).cells.filter fun p ↦ dropLastColProperEmb B hm p ∈ C'.1
  have hmap : S.map (dropLastColProperEmb B hm) = C'.1 :=
    map_filter_dropLastColProperEmb_eq B hm hsub
  refine mem_nonAttackingRooks.mpr ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · calc S.card = (S.map (dropLastColProperEmb B hm)).card := (Finset.card_map _).symm
      _ = r := hmap.symm ▸ hcard
  · exact (isNonAttacking_map_dropLastColProperEmb B hm S).mp (hmap.symm ▸ hna)

/-- Row-inclusion equivalence between `r`-rook placements on `dropLastColProper B hm` and `r`-rook
placements on `B.dropLastCol`. -/
def nonAttackingRooksDropLastColProperEquiv {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (r : ℕ) :
    nonAttackingRooks (dropLastColProper B hm) r ≃ nonAttackingRooks B.dropLastCol r where
  toFun C :=
    ⟨C.1.map (dropLastColProperEmb B hm), by
      obtain ⟨hsub, hcard, hna⟩ := mem_nonAttackingRooks.mp C.2
      refine mem_nonAttackingRooks.mpr ⟨?_, (Finset.card_map _).trans hcard,
        (isNonAttacking_map_dropLastColProperEmb B hm C.1).mpr hna⟩
      intro q hq; obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      exact FerrersBoard.mem_cells.mpr
        ((dropLastColProperEmb_mem_dropLastCol B hm p).mpr (FerrersBoard.mem_cells.mp (hsub hp)))⟩
  invFun C' :=
    ⟨(dropLastColProper B hm).cells.filter fun p ↦ dropLastColProperEmb B hm p ∈ C'.1,
      filter_dropLastColProperEmb_mem_nonAttackingRooks B hm C'⟩
  left_inv C := by
    obtain ⟨hsub, _, _⟩ := mem_nonAttackingRooks.mp C.2
    apply Subtype.ext; ext p
    simp only [Finset.mem_filter, Finset.mem_map' (dropLastColProperEmb B hm)]
    exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hsub hp, hp⟩⟩
  right_inv C' := Subtype.ext (map_filter_dropLastColProperEmb_eq B hm
    (mem_nonAttackingRooks.mp C'.2).1)

/-- Forward evaluation of `nonAttackingRooksDropLastColProperEquiv`. -/
theorem nonAttackingRooksDropLastColProperEquiv_apply {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (r : ℕ) (C : nonAttackingRooks (dropLastColProper B hm) r) :
    (nonAttackingRooksDropLastColProperEquiv B hm r C).1 =
      C.1.map (dropLastColProperEmb B hm) := by rfl

/-- Inverse evaluation of `nonAttackingRooksDropLastColProperEquiv`. -/
theorem nonAttackingRooksDropLastColProperEquiv_symm_apply {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (r : ℕ) (C' : nonAttackingRooks B.dropLastCol r) :
    ((nonAttackingRooksDropLastColProperEquiv B hm r).symm C').1 =
      (dropLastColProper B hm).cells.filter fun p ↦ dropLastColProperEmb B hm p ∈ C'.1 := by rfl

/-- `nonAttackingRooksDropLastColProperEquiv` preserves the Garsia–Remmel inversion statistic
`rookInv`. -/
theorem rookInv_nonAttackingRooksDropLastColProperEquiv {n m : ℕ} (B : FerrersBoard n (m + 1))
    (hm : 2 ≤ m + 1) (r : ℕ) (C : nonAttackingRooks (dropLastColProper B hm) r) :
    rookInv B.dropLastCol (nonAttackingRooksDropLastColProperEquiv B hm r C).1 =
      rookInv (dropLastColProper B hm) C.1 := by
  rw [rookInv_def, rookInv_def]
  have heq : rookUncrossed B.dropLastCol (nonAttackingRooksDropLastColProperEquiv B hm r C).1 =
      (rookUncrossed (dropLastColProper B hm) C.1).map (dropLastColProperEmb B hm) := by
    ext x
    simp only [mem_rookUncrossed, Finset.mem_map, nonAttackingRooksDropLastColProperEquiv_apply]
    constructor
    · rintro ⟨hqB, hnc⟩; rcases x with ⟨i, j⟩
      have hB : (i, j.castSucc) ∈ B := FerrersBoard.mem_dropLastCol.mp hqB
      have hic : i.1 < B.colHeight ⟨m + 1 - 2, by omega⟩ :=
        lt_of_lt_of_le (FerrersBoard.mem_iff_lt_colHeight.mp hB)
          (B.colHeight_mono (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; have := j.2; omega)))
      refine ⟨(⟨i.1, hic⟩, j), ⟨mem_dropLastColProper.mpr hB, fun q hq ↦ ?_⟩, rfl⟩
      have h1 := hnc (dropLastColProperEmb B hm q) ⟨q, hq, rfl⟩
      simp only [dropLastColProperEmb_apply] at h1; dsimp only
      exact ⟨fun ⟨ha, hb⟩ ↦ h1.1 ⟨Fin.le_def.mpr (Fin.le_def.mp ha), hb⟩,
        fun ⟨ha, hb⟩ ↦ h1.2 ⟨by rw [Fin.ext_iff] at ha; exact Fin.ext ha, hb⟩⟩
    · rintro ⟨p, ⟨hpB, hnc⟩, rfl⟩
      refine ⟨(dropLastColProperEmb_mem_dropLastCol B hm p).mpr hpB, ?_⟩
      rintro _ ⟨q, hq, rfl⟩; have h1 := hnc q hq; simp only [dropLastColProperEmb_apply]
      exact ⟨fun ⟨ha, hb⟩ ↦ h1.1 ⟨Fin.le_def.mpr (Fin.le_def.mp ha), hb⟩,
        fun ⟨ha, hb⟩ ↦ h1.2 ⟨by rw [Fin.ext_iff] at ha; exact Fin.ext ha, hb⟩⟩
  rw [heq, Finset.card_map]

/-- Shrinking the ambient row count via `dropLastColProper` preserves `qRookPoly`. -/
@[simp]
theorem qRookPoly_dropLastColProper {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1)
    (r : ℕ) :
    qRookPoly (dropLastColProper B hm) r = qRookPoly B.dropLastCol r := by
  rw [qRookPoly_def, qRookPoly_def, ← Finset.sum_coe_sort (nonAttackingRooks _ r),
    ← Finset.sum_coe_sort (nonAttackingRooks B.dropLastCol r),
    ← Equiv.sum_comp (nonAttackingRooksDropLastColProperEquiv B hm r)
      (fun C' ↦ (Polynomial.X : ℤ[X]) ^ rookInv B.dropLastCol C'.1)]
  exact Finset.sum_congr rfl fun C _ ↦ by rw [rookInv_nonAttackingRooksDropLastColProperEquiv]

/-- Shrinking the ambient row count via `dropLastColProper` preserves `haglundRankPoly`. -/
@[simp]
theorem haglundRankPoly_dropLastColProper {n m : ℕ} (B : FerrersBoard n (m + 1)) (hm : 2 ≤ m + 1)
    (r : ℕ) :
    haglundRankPoly (dropLastColProper B hm) r = haglundRankPoly B.dropLastCol r := by
  rw [haglundRankPoly_eq_mul_reflect, haglundRankPoly_eq_mul_reflect,
    card_cells_dropLastColProper_eq B hm, qRookPoly_dropLastColProper]

/-! ### Diagonal structure, truncation bounds, and defect propagation -/

/-- Whenever `1 ≤ r` and `1 ≤ B.etzionSilbersteinBound r`, each of the first `r` diagonals `D_i`
(`1 ≤ i ≤ r`) is completely contained in `B`, so `diagCard B i = i`. -/
theorem diagCard_eq_of_one_le_etzionSilbersteinBound {n m r i : ℕ} (B : FerrersBoard n m)
    (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r) (hi : i ∈ Finset.Icc 1 r) :
    diagCard B i = i := by
  rcases Finset.mem_Icc.mp hi with ⟨_, hir⟩
  have hr_min : r ≤ min n m := B.le_min_of_etzionSilbersteinBound_pos hr1 hκ
  have hi_min : i ≤ min n m := hir.trans hr_min
  have hsub : boardDiag n m i ⊆ B.cells := by
    intro ⟨a, b⟩ hp
    rw [FerrersBoard.mem_cells]
    by_contra hnot
    have heq := mem_boardDiag.mp hp; have hb2 := b.2; dsimp only at heq
    have ha_lt : a.1 < r := by omega
    have hkappa0 : B.kappaAt r a.1 = 0 := by
      rw [FerrersBoard.kappaAt_def]
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht_lt : t.1 + r < m + 1 + a.1 := (Finset.mem_filter.mp ht).2
      have htb : t ≤ b := Fin.le_def.mpr (by omega)
      have hch : B.colHeight t ≤ a.1 :=
        (B.colHeight_mono htb).trans
          (Nat.le_of_not_lt (mt FerrersBoard.mem_iff_lt_colHeight.mpr hnot))
      omega
    have hle := B.etzionSilbersteinBound_le_kappaAt ha_lt; omega
  rw [diagCard_def, diagCells_def, Finset.inter_eq_left.mpr hsub, card_boardDiag_of_le_min hi_min]

/-- For any `n × m` Ferrers board `B` with `2 ≤ m`, every diagonal `D_i` of index strictly greater
than `max n (B.colHeight ⟨m - 2, _⟩ + m - 1)` has empty intersection with `B`. -/
theorem diagCard_eq_zero_of_max_lt {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m) {i : ℕ}
    (hi : max n (B.colHeight ⟨m - 2, by omega⟩ + m - 1) < i) :
    diagCard B i = 0 := by
  rw [diagCard_eq_dropLastColProper_of_gt B hm (by omega)]
  exact diagCard_dropLastColProper_eq_zero_of_gt B hm (by omega)

/-- Sharp truncation of `∑ min r (diagCard B i)` on an `n × m` Ferrers board (`2 ≤ m`): the sum up
to `m + n - 1` equals the sum up to `max n (B.colHeight ⟨m - 2, _⟩ + m - 1)`. -/
theorem sum_min_diagCard_eq_sum_max {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m) (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) =
      ∑ i ∈ Finset.Icc 1 (max n (B.colHeight ⟨m - 2, by omega⟩ + m - 1)), min r (diagCard B i) := by
  set M := max n (B.colHeight ⟨m - 2, by omega⟩ + m - 1)
  have hM_le : M ≤ m + n - 1 := by have hc := B.colHeight_le ⟨m - 2, by omega⟩; omega
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 (m + n - 1) := Finset.Icc_subset_Icc_right hM_le
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ i ∈ Finset.Icc 1 (m + n - 1) \ Finset.Icc 1 M, min r (diagCard B i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Finset.mem_sdiff.mp hi with ⟨hi1, hi2⟩
    rw [Finset.mem_Icc] at hi1 hi2
    rw [diagCard_eq_zero_of_max_lt B hm (by omega), min_zero]
  rw [hzero, zero_add]

/-- When `n ≤ B.colHeight ⟨m - 2, _⟩ + m - 1` (in particular whenever `n ≤ m` on a proper board),
`∑_{i = 1}^{m + n - 1} min r (diagCard B i)` truncates to `B.colHeight ⟨m - 2, _⟩ + m - 1`. -/
theorem sum_min_diagCard_eq_sum_colHeight_of_le {n m : ℕ} (B : FerrersBoard n m) (hm : 2 ≤ m)
    (hn : n ≤ B.colHeight ⟨m - 2, by omega⟩ + m - 1) (r : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + n - 1), min r (diagCard B i) =
      ∑ i ∈ Finset.Icc 1 (B.colHeight ⟨m - 2, by omega⟩ + m - 1), min r (diagCard B i) := by
  rw [sum_min_diagCard_eq_sum_max B hm, max_eq_right hn]

/-- Beyond `min n m`, diagonal cardinalities of any Ferrers board are weakly decreasing:
`diagCard B (i + 1) ≤ diagCard B i` for `min n m ≤ i`. -/
theorem diagCard_succ_le_of_min_le {n m i : ℕ} (B : FerrersBoard n m) (hi : min n m ≤ i) :
    diagCard B (i + 1) ≤ diagCard B i := by
  rw [diagCard_def, diagCard_def]
  by_cases hmi : m ≤ i
  · let f : diagCells B (i + 1) → diagCells B i := fun ⟨⟨a, b⟩, hx⟩ ↦
      ⟨(⟨a.1 - 1, by omega⟩, b), by
        rcases mem_diagCells.mp hx with ⟨hpD, hpB⟩
        have heq := mem_boardDiag.mp hpD; dsimp only at heq
        exact mem_diagCells.mpr ⟨mem_boardDiag.mpr (by dsimp only; omega),
          B.up_mem (Fin.le_def.mpr (by dsimp only; omega)) hpB⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨⟨a₁, b₁⟩, hx₁⟩ ⟨⟨a₂, b₂⟩, hx₂⟩ h; dsimp only [f] at h
      have heq₁ := mem_boardDiag.mp (mem_diagCells.mp hx₁).1
      have heq₂ := mem_boardDiag.mp (mem_diagCells.mp hx₂).1
      dsimp only at heq₁ heq₂
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
      rw [Fin.ext_iff] at h1; dsimp only at h1
      have ha_eq : a₁ = a₂ := Fin.ext (by omega)
      exact Subtype.ext (Prod.ext ha_eq h2)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj
  · have hni : n ≤ i := by omega
    let f : diagCells B (i + 1) → diagCells B i := fun ⟨⟨a, b⟩, hx⟩ ↦
      ⟨(a, ⟨b.1 + 1, by
          have heq := mem_boardDiag.mp (mem_diagCells.mp hx).1; have ha := a.2
          dsimp only at heq; omega⟩), by
        rcases mem_diagCells.mp hx with ⟨hpD, hpB⟩
        have heq := mem_boardDiag.mp hpD; dsimp only at heq
        exact mem_diagCells.mpr ⟨mem_boardDiag.mpr (by dsimp only; omega),
          B.right_mem (Fin.le_def.mpr (by dsimp only; omega)) hpB⟩⟩
    have hinj : Function.Injective f := by
      rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h; dsimp only [f] at h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
      rw [Fin.ext_iff] at h2; dsimp only at h2
      have hb_eq : b₁ = b₂ := Fin.ext (by omega)
      exact Subtype.ext (Prod.ext h1 hb_eq)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- Antitonicity of `diagCard B` across all diagonal indices `min n m ≤ i ≤ j`. -/
theorem diagCard_anti_of_min_le {n m i j : ℕ} (B : FerrersBoard n m) (hi : min n m ≤ i)
    (hij : i ≤ j) :
    diagCard B j ≤ diagCard B i := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0; rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact (diagCard_succ_le_of_min_le B (by omega)).trans (ih (by omega))

private theorem card_sdiff_succ_ge_of_shifts {n m i : ℕ} {B : FerrersBoard n m}
    (hne : (boardDiag n m i \ B.cells).Nonempty)
    (hrow : ∀ p ∈ boardDiag n m i \ B.cells, p.1.1 + 1 < n)
    (hcol : ∀ p ∈ boardDiag n m i \ B.cells, 1 ≤ p.2.1) :
    (boardDiag n m i \ B.cells).card + 1 ≤ (boardDiag n m (i + 1) \ B.cells).card := by
  let S := boardDiag n m i \ B.cells
  let T := boardDiag n m (i + 1) \ B.cells
  let A := S.image fun p : Fin n × Fin m ↦ p.1.1
  have hA_card : A.card = S.card := by
    refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ h ↦ ?_
    have hna := isNonAttacking_boardDiag n m i
    by_contra hne'
    exact (hna p₁ (Finset.mem_sdiff.mp hp₁).1 p₂ (Finset.mem_sdiff.mp hp₂).1 hne').1 (Fin.ext h)
  have hT_card : (T.image fun p : Fin n × Fin m ↦ p.1.1).card ≤ T.card := Finset.card_image_le
  let x := A.max' (hne.image _)
  have hx_mem : x ∈ A := Finset.max'_mem A (hne.image _)
  have hx_notMem : x + 1 ∉ A := fun hmem ↦ by have := Finset.le_max' A (x + 1) hmem; omega
  have hsub : insert (x + 1) A ⊆ T.image fun p : Fin n × Fin m ↦ p.1.1 := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyA
    · obtain ⟨⟨a, b⟩, hpS, hab⟩ := Finset.mem_image.mp hx_mem; dsimp only at hab
      rcases Finset.mem_sdiff.mp hpS with ⟨hpD, hpB⟩
      have heq := mem_boardDiag.mp hpD; dsimp only at heq
      refine Finset.mem_image.mpr ⟨(⟨a.1 + 1, hrow (a, b) hpS⟩, b), Finset.mem_sdiff.mpr ⟨?_, ?_⟩,
        by dsimp only; omega⟩
      · rw [mem_boardDiag]; dsimp only; omega
      · rw [FerrersBoard.mem_cells] at hpB ⊢
        exact fun hmem ↦ hpB (B.up_mem (Fin.le_def.mpr (by dsimp only; omega)) hmem)
    · obtain ⟨⟨a, b⟩, hpS, hab⟩ := Finset.mem_image.mp hyA; dsimp only at hab
      rcases Finset.mem_sdiff.mp hpS with ⟨hpD, hpB⟩
      have heq := mem_boardDiag.mp hpD; dsimp only at heq
      have hb' : 1 ≤ b.1 := hcol (a, b) hpS
      refine Finset.mem_image.mpr
        ⟨(a, ⟨b.1 - 1, by have := b.2; omega⟩), Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hab⟩
      · rw [mem_boardDiag]; dsimp only; omega
      · rw [FerrersBoard.mem_cells] at hpB ⊢
        exact fun hmem ↦ hpB (B.right_mem (Fin.le_def.mpr (by dsimp only; omega)) hmem)
  calc S.card + 1 = A.card + 1 := by rw [hA_card]
    _ = (insert (x + 1) A).card := (Finset.card_insert_of_notMem hx_notMem).symm
    _ ≤ (T.image fun p : Fin n × Fin m ↦ p.1.1).card := Finset.card_le_card hsub
    _ ≤ T.card := hT_card

/-- Whenever `i < min n m` and `D_i` is not completely contained in `B` (`diagCard B i < i`),
the next diagonal satisfies `diagCard B (i + 1) ≤ diagCard B i`. -/
theorem diagCard_succ_le_of_lt_min {n m i : ℕ} (B : FerrersBoard n m) (hi : i < min n m)
    (hcard : diagCard B i < i) :
    diagCard B (i + 1) ≤ diagCard B i := by
  have hi_le : i ≤ min n m := hi.le
  have hi1_le : i + 1 ≤ min n m := by omega
  have hpart_i : (boardDiag n m i \ B.cells).card + diagCard B i = i := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter,
      card_boardDiag_of_le_min hi_le]
  have hpart_i1 : (boardDiag n m (i + 1) \ B.cells).card + diagCard B (i + 1) = i + 1 := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter,
      card_boardDiag_of_le_min hi1_le]
  have hne : (boardDiag n m i \ B.cells).Nonempty := Finset.card_pos.mp (by omega)
  have hshift := card_sdiff_succ_ge_of_shifts hne
    (fun ⟨a, b⟩ hp ↦ by
      have heq := mem_boardDiag.mp (Finset.mem_sdiff.mp hp).1; have hb := b.2
      dsimp only at heq ⊢; omega)
    (fun ⟨a, b⟩ hp ↦ by
      have heq := mem_boardDiag.mp (Finset.mem_sdiff.mp hp).1; dsimp only at heq ⊢; omega)
  omega

/-- Strict-index step bound: if `r < i < min n m` and `diagCard B i ≤ r`, then
`diagCard B (i + 1) ≤ r`. -/
theorem diagCard_succ_le_of_lt_min_of_le {n m r i : ℕ} (B : FerrersBoard n m) (hri : r < i)
    (hi : i < min n m) (hcard : diagCard B i ≤ r) :
    diagCard B (i + 1) ≤ r :=
  (diagCard_succ_le_of_lt_min B hi (lt_of_le_of_lt hcard hri)).trans hcard

/-- On any proper `n × m` Ferrers board `B` with `m ≤ n`, the `(n + 1)`-st diagonal strictly
decreases relative to the `n`-th diagonal: `diagCard B (n + 1) + 1 ≤ diagCard B n`. -/
theorem diagCard_row_succ_lt_of_col_le {n m : ℕ} (B : FerrersBoard n m) [h : B.IsProper]
    (hmn : m ≤ n) :
    diagCard B (n + 1) + 1 ≤ diagCard B n := by
  have hm_pos : 1 ≤ m := h.col_pos
  have hcard_n : (boardDiag n m n).card = m := by
    refine (Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans
      (Finset.card_fin m)
    · intro p₁ hp₁ p₂ hp₂ heq
      have hna := isNonAttacking_boardDiag n m n
      by_contra hne; exact (hna p₁ hp₁ p₂ hp₂ hne).2 heq
    · intro b _
      refine ⟨(⟨b.1 + (n - m), by omega⟩, b), ?_, rfl⟩
      rw [mem_boardDiag]; dsimp only; omega
  have hcard_n1 : (boardDiag n m (n + 1)).card = m - 1 := by
    refine (Finset.card_bij
      (fun p hp ↦ (⟨p.2.1, by have heq := mem_boardDiag.mp hp; have ha := p.1.2; omega⟩ :
        Fin (m - 1)))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin (m - 1))
    · intro p₁ hp₁ p₂ hp₂ heq
      have hna := isNonAttacking_boardDiag n m (n + 1)
      rw [Fin.ext_iff] at heq
      by_contra hne; exact (hna p₁ hp₁ p₂ hp₂ hne).2 (Fin.ext heq)
    · intro b _
      refine ⟨(⟨b.1 + (n + 1 - m), by omega⟩, ⟨b.1, by omega⟩), ?_, ?_⟩
      · rw [mem_boardDiag]; dsimp only; omega
      · ext; rfl
  have hsdiff_le :
      (boardDiag n m n \ B.cells).card ≤ (boardDiag n m (n + 1) \ B.cells).card := by
    let S₁ := boardDiag n m n \ B.cells
    let S₂ := boardDiag n m (n + 1) \ B.cells
    let shiftDown : S₁ → S₂ := fun ⟨⟨a, b⟩, hx⟩ ↦
      ⟨(⟨a.1 + 1, by
          rcases Finset.mem_sdiff.mp hx with ⟨hpD, hpB⟩
          have heq := mem_boardDiag.mp hpD; dsimp only at heq
          have hb_ne : b.1 ≠ m - 1 := fun hlast ↦ hpB <| FerrersBoard.mem_cells.mpr <| by
            have hb_eq : b = ⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩ := Fin.ext hlast
            exact hb_eq ▸ h.last_col_mem a
          have hb2 := b.2; omega⟩, b), by
        rcases Finset.mem_sdiff.mp hx with ⟨hpD, hpB⟩
        have heq := mem_boardDiag.mp hpD; dsimp only at heq
        exact Finset.mem_sdiff.mpr ⟨mem_boardDiag.mpr (by dsimp only; omega),
          fun hmem ↦ hpB (FerrersBoard.mem_cells.mpr
            (B.up_mem (Fin.le_def.mpr (by dsimp only; omega)) (FerrersBoard.mem_cells.mp hmem)))⟩⟩
    have hinj : Function.Injective shiftDown := by
      rintro ⟨⟨a₁, b₁⟩, hx₁⟩ ⟨⟨a₂, b₂⟩, hx₂⟩ heq
      have hna := isNonAttacking_boardDiag n m n
      by_contra hne
      have hne' : (a₁, b₁) ≠ (a₂, b₂) := fun h1 ↦ hne (Subtype.ext h1)
      exact (hna (a₁, b₁) (Finset.mem_sdiff.mp hx₁).1 (a₂, b₂) (Finset.mem_sdiff.mp hx₂).1 hne').2
        (Prod.mk.inj (congrArg Subtype.val heq)).2
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective shiftDown hinj
  have hpart_n : (boardDiag n m n \ B.cells).card + diagCard B n = m := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter, hcard_n]
  have hpart_n1 : (boardDiag n m (n + 1) \ B.cells).card + diagCard B (n + 1) = m - 1 := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter, hcard_n1]
  omega

private theorem diagCard_col_succ_lt_of_col_lt {n m : ℕ} (B : FerrersBoard n m) [h : B.IsProper]
    (hmn : m < n) (hcard : diagCard B m < m) :
    diagCard B (m + 1) + 1 ≤ diagCard B m := by
  have hm_min : m ≤ min n m := le_min hmn.le le_rfl
  have hpart_m : (boardDiag n m m \ B.cells).card + diagCard B m = m := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter,
      card_boardDiag_of_le_min hm_min]
  have hpart_m1 : (boardDiag n m (m + 1) \ B.cells).card + diagCard B (m + 1) ≤ m := by
    rw [diagCard_def, diagCells_def, Finset.card_sdiff_add_card_inter]
    exact (card_boardDiag_le_min n m (m + 1)).trans_eq (min_eq_right hmn.le)
  have hne : (boardDiag n m m \ B.cells).Nonempty := Finset.card_pos.mp (by omega)
  have hshift := card_sdiff_succ_ge_of_shifts hne
    (fun ⟨a, b⟩ hp ↦ by
      have heq := mem_boardDiag.mp (Finset.mem_sdiff.mp hp).1; have hb := b.2
      dsimp only at heq ⊢; omega)
    (fun ⟨a, b⟩ hp ↦ by
      rcases Finset.mem_sdiff.mp hp with ⟨hpD, hpB⟩
      have heq := mem_boardDiag.mp hpD; dsimp only at heq ⊢
      by_contra hb0
      have ha0 : a = ⟨0, h.row_pos⟩ := Fin.ext (by dsimp only; omega)
      have hb0' : b = ⟨0, h.col_pos⟩ := Fin.ext (by dsimp only; omega)
      exact hpB (FerrersBoard.mem_cells.mpr (ha0 ▸ hb0' ▸ h.top_left_mem)))
  omega

/-- On any proper `n × m` Ferrers board `B`, if `diagCard B (min n m) < min n m`, then
`diagCard B (min n m + 1) + 1 ≤ diagCard B (min n m)`. -/
theorem diagCard_min_succ_lt {n m : ℕ} (B : FerrersBoard n m) [B.IsProper]
    (hcard : diagCard B (min n m) < min n m) :
    diagCard B (min n m + 1) + 1 ≤ diagCard B (min n m) := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [min_eq_right hmn.le] at hcard ⊢
    exact diagCard_col_succ_lt_of_col_lt B hmn hcard
  · rw [min_self]
    exact diagCard_row_succ_lt_of_col_le B le_rfl
  · rw [min_eq_left hnm.le] at hcard ⊢
    rw [← diagCard_transpose B, ← diagCard_transpose B n]
    exact diagCard_col_succ_lt_of_col_lt B.transpose hnm (by rwa [diagCard_transpose])

/-- Tail diagonal bound above `min n m`: on a proper `n × m` Ferrers board `B`, if `r < min n m`
and `diagCard B (min n m) ≤ r`, then `diagCard B i ≤ r - 1` for every `min n m + 1 ≤ i`. -/
theorem diagCard_le_pred_of_min_lt {n m r i : ℕ} (B : FerrersBoard n m) [B.IsProper]
    (hr : r < min n m) (hmin : diagCard B (min n m) ≤ r) (hi : min n m + 1 ≤ i) :
    diagCard B i ≤ r - 1 := by
  have h1 := diagCard_min_succ_lt B (lt_of_le_of_lt hmin hr)
  have h2 := diagCard_anti_of_min_le B (show min n m ≤ min n m + 1 by omega) hi
  omega

/-- Monotone propagation of `diagCard B ≤ r` from `i > r` up to `min n m`. -/
theorem diagCard_le_of_lt_le_lt_min {n m r i j : ℕ} (B : FerrersBoard n m)
    (hri : r < i) (hij : i ≤ j) (hj : j ≤ min n m) (hcard : diagCard B i ≤ r) :
    diagCard B j ≤ r := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hcard
    · exact diagCard_succ_le_of_lt_min_of_le B (by omega) (by omega) (ih (by omega) (by omega))

/-- Cardinality threshold tail bound: on a proper `n × m` Ferrers board `B` with `1 ≤ r` and
`1 ≤ B.etzionSilbersteinBound r`, if strictly more than `r` indices in `1, …, min n m` satisfy
`diagCard B k ≤ r`, then `diagCard B i ≤ r - 1` for all `min n m + 1 ≤ i ≤ m + n - 1`. -/
theorem diagCard_le_pred_of_lt_card_filter_min {n m r i : ℕ} (B : FerrersBoard n m) [B.IsProper]
    (hr1 : 1 ≤ r) (hκ : 1 ≤ B.etzionSilbersteinBound r)
    (hI : r < ((Finset.Icc 1 (min n m)).filter fun k ↦ diagCard B k ≤ r).card)
    (hi : i ∈ Finset.Icc (min n m + 1) (m + n - 1)) :
    diagCard B i ≤ r - 1 := by
  set I := (Finset.Icc 1 (min n m)).filter fun k ↦ diagCard B k ≤ r
  have hI_le : I.card ≤ min n m := (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hr_lt_min : r < min n m := lt_of_lt_of_le hI hI_le
  have hsub : Finset.Icc 1 r ⊆ I := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkr.trans hr_lt_min.le⟩,
      (diagCard_eq_of_one_le_etzionSilbersteinBound B hr1 hκ hk).trans_le hkr⟩
  have hcard_r : (Finset.Icc 1 r).card = r := by simp [Nat.card_Icc]
  have hsdiff_pos : 0 < (I \ Finset.Icc 1 r).card := by
    have hpart := Finset.card_sdiff_add_card_eq_card hsub; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hsdiff_pos
  rcases Finset.mem_sdiff.mp hi₀ with ⟨hi₀I, hi₀Not⟩
  rcases Finset.mem_filter.mp hi₀I with ⟨hi₀Icc, hi₀le⟩
  rw [Finset.mem_Icc] at hi₀Icc hi₀Not
  have hmin_le : diagCard B (min n m) ≤ r :=
    diagCard_le_of_lt_le_lt_min B (by omega) hi₀Icc.2 le_rfl hi₀le
  exact diagCard_le_pred_of_min_lt B hr_lt_min hmin_le (Finset.mem_Icc.mp hi).1

/-! ### Boundary counterexamples for diagonal truncation and step propagation -/

/-- The proper `5 × 2` Ferrers diagram with column heights `[1, 5]`. -/
def board15 : FerrersBoard 5 2 := FerrersBoard.ofColHeights ![1, 5] (by decide) (by decide)

/-- Definitional unfolding of `board15`. -/
theorem board15_def : board15 = FerrersBoard.ofColHeights ![1, 5] (by decide) (by decide) := by rfl

/-- `board15 = [1, 5]` is a proper `5 × 2` Ferrers diagram. -/
instance instIsProperBoard15 : board15.IsProper := by decide

/-- Boundary counterexample to unguarded diagonal sum truncation at `c_{m - 1} + m - 1`: on the
proper `5 × 2` diagram `board15 = [1, 5]` at `r = 1`, `1 ≤ board15.etzionSilbersteinBound 1`, yet
summing `min 1 (diagCard board15 i)` up to `m + n - 1 = 6` gives `5` while truncating at
`c_1 + m - 1 = 2` gives `2`. -/
theorem sum_min_diagCard_ne_colHeight_trunc_board15 :
    board15.IsProper ∧ 2 ≤ 2 ∧ 1 ≤ 1 ∧ 1 ≤ min 5 2 ∧
      1 ≤ board15.etzionSilbersteinBound 1 ∧
      ∑ i ∈ Finset.Icc 1 (2 + 5 - 1), min 1 (diagCard board15 i) = 5 ∧
      ∑ i ∈ Finset.Icc 1 (board15.colHeight ⟨2 - 2, by omega⟩ + 2 - 1),
          min 1 (diagCard board15 i) = 2 ∧
      ∑ i ∈ Finset.Icc 1 (2 + 5 - 1), min 1 (diagCard board15 i) ≠
        ∑ i ∈ Finset.Icc 1 (board15.colHeight ⟨2 - 2, by omega⟩ + 2 - 1),
          min 1 (diagCard board15 i) := by
  have hc : board15.colHeight ⟨0, by omega⟩ = 1 := by simp [board15_def]
  refine ⟨inferInstance, le_rfl, le_rfl, by decide, ?_, by decide, by rw [hc]; decide,
    by rw [hc]; decide⟩
  rw [FerrersBoard.etzionSilbersteinBound_one]; decide

/-- Boundary counterexample at `i = r` in diagonal step propagation: on the proper `3 × 3` full
board `FerrersBoard.full 3 3` at `r = 1` and `i = 1`, `1 < min 3 3` and
`diagCard (full 3 3) 1 ≤ 1`, yet `diagCard (full 3 3) 2 = 2 > 1`. -/
theorem not_diagCard_succ_le_full_three_at_one :
    (FerrersBoard.full 3 3).IsProper ∧ 1 < min 3 3 ∧
      1 ≤ (FerrersBoard.full 3 3).etzionSilbersteinBound 1 ∧
      1 ≤ 1 ∧ 1 < min 3 3 ∧
      diagCard (FerrersBoard.full 3 3) 1 ≤ 1 ∧
      ¬ diagCard (FerrersBoard.full 3 3) (1 + 1) ≤ 1 := by
  refine ⟨inferInstance, by decide, ?_, le_rfl, by decide, by decide, by decide⟩
  rw [FerrersBoard.etzionSilbersteinBound_one]; decide

end Papers.arxiv_2209_05114
