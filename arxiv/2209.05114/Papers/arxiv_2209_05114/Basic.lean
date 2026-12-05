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

public import PaperLib.InformationTheory.Coding.FerrersRank

/-!
# Matrix Support, Ferrers Diagram Benchmarks, and Matrix-Board Diagonals

This module formalizes the foundational support definitions, concrete benchmark diagrams, statement
discrepancies, and matrix-board diagonal combinatorics from `arXiv:2209.05114` (`main.tex`,
`\label{sec:1}` and `\label{sec:2}`):

1. **Finite matrix support and preliminary benchmarks (`supportFinset`,
   `mem_supportedMatrices_iff_supportFinset_subset`, `figOneBoard`, `figOneRepairedBoard`)**:
   - Finite index support `supportFinset M` of a matrix and equivalence between membership in
     `B.supportedMatrices R` and `supportFinset M ⊆ B.cells`.
   - Verification of the column-height identity (`c_m = n` rather than `c_m = m`) and of the
     Etzion–Silberstein bound on `[1, 3, 3, 4, 5, 5]` at `d = 4` (`κ = 5` attained at `j = 3`
     rather than `7` at `j = 1`), proved over every field `F` together with the `6 × 6` diagram
     `[1, 3, 3, 4, 6, 6]` achieving `κ = 7` at `j = 1`.
2. **Matrix-board diagonals (`boardDiag`, `diagCells`, `diagCard`, `exampleDiagBoard`)**:
   - The `r`-th diagonal `D_r` (`1 ≤ r ≤ m + n - 1`) of `Fin n × Fin m` defined by
     `(j : ℤ) - (i : ℤ) = (m : ℤ) - (r : ℤ)`, out-of-range vanishing, pairwise disjointness,
     non-attacking rook property, exact cardinality `r` for `r ≤ min n m`, upper bound `min n m`,
     cell-partition identity `∑ r ∈ Icc 1 (m + n - 1), diagCard B r = B.cells.card`, anti-diagonal
     transpose symmetry `diagCard B.transpose r = diagCard B r`, corner evaluation
     `diagCard B 1 = 1` for proper boards, line-deletion intersection bound
     `diagCard B i - (d - 1) ≤ (boardDiag n m i ∩ B.kappaCells d j).card`, and verification of
     `[1, 3, 3, 4, 6, 6, 6]`.

## Main declarations

- `Papers.«arxiv-2209.05114».supportFinset`,
  `Papers.«arxiv-2209.05114».mem_supportedMatrices_iff_supportFinset_subset`.
- `Papers.«arxiv-2209.05114».figOneBoard`,
  `Papers.«arxiv-2209.05114».figOneBoard_colHeight_last_eq_row`,
  `Papers.«arxiv-2209.05114».figOneBoard_colHeight_last_ne_col`,
  `Papers.«arxiv-2209.05114».figOneBoard_kappaAt_four_one`,
  `Papers.«arxiv-2209.05114».figOneBoard_kappaAt_four_three`,
  `Papers.«arxiv-2209.05114».figOneBoard_etzionSilbersteinBound_four`,
  `Papers.«arxiv-2209.05114».not_exists_isFerrersRankSpace_figOneBoard_finrank_seven`,
  `Papers.«arxiv-2209.05114».figOneRepairedBoard`,
  `Papers.«arxiv-2209.05114».figOneRepairedBoard_kappaAt_four_one`,
  `Papers.«arxiv-2209.05114».figOneRepairedBoard_etzionSilbersteinBound_four`.
- `Papers.«arxiv-2209.05114».boardDiag`,
  `Papers.«arxiv-2209.05114».pairwiseDisjoint_boardDiag`,
  `Papers.«arxiv-2209.05114».isNonAttacking_boardDiag`,
  `Papers.«arxiv-2209.05114».card_boardDiag_of_le_min`,
  `Papers.«arxiv-2209.05114».card_boardDiag_le_min`,
  `Papers.«arxiv-2209.05114».sum_card_inter_boardDiag_eq`.
- `Papers.«arxiv-2209.05114».diagCells`, `Papers.«arxiv-2209.05114».diagCard`,
  `Papers.«arxiv-2209.05114».sum_diagCard_eq_card_cells`,
  `Papers.«arxiv-2209.05114».diagCard_transpose`,
  `Papers.«arxiv-2209.05114».diagCard_one_of_isProper`,
  `Papers.«arxiv-2209.05114».diagCard_sub_le_card_inter_kappaCells`,
  `Papers.«arxiv-2209.05114».exampleDiagBoard`,
  `Papers.«arxiv-2209.05114».exampleDiagBoard_diagCard`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.05114`, `\label{sec:1}` and
`\label{sec:2}`):

- Ferrers diagram convention (`main.tex:300–309`), Figure `\label{F-F133466}` (`main.tex:314–353`),
  `\label{defsupp}` (`main.tex:360–368`), `\label{not:kappa}` (`main.tex:388–394`),
  `\label{thm:dimbound}` (`main.tex:402–407`), example at `main.tex:420–424`, and
  `\label{conj:ES}` (`main.tex:433–436`): `supportFinset`,
  `mem_supportedMatrices_iff_supportFinset_subset`, `figOneBoard`,
  `figOneBoard_colHeight_last_ne_col`, `figOneBoard_etzionSilbersteinBound_four`,
  `not_exists_isFerrersRankSpace_figOneBoard_finrank_seven`, `figOneRepairedBoard`,
  `figOneRepairedBoard_etzionSilbersteinBound_four` (building on
  `Combinatorics.FerrersBoard.IsProper`, `Combinatorics.FerrersBoard.etzionSilbersteinBound`,
  `RankMetric.IsFerrersRankSpace`, `RankMetric.finrank_le_etzionSilbersteinBound`, and
  `RankMetric.EtzionSilbersteinBoardConjecture` from
  `PaperLib.InformationTheory.Coding.FerrersRank`).
- `\label{not:diag}` (`main.tex:464–470`) and example at `main.tex:476–553` (`\label{fig:diag}`):
  `boardDiag`, `diagCells`, `diagCard`, `exampleDiagBoard`, `exampleDiagBoard_diagCard`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

/-! ### Finite matrix support and preliminary benchmarks -/

section SupportFinset

variable {m n R : Type*} [Fintype m] [Fintype n] [Zero R] [DecidableEq R]

/-- The finite support of a matrix `M : Matrix m n R`, consisting of all index pairs `(i, j)`
with `M i j ≠ 0`. -/
def supportFinset (M : Matrix m n R) : Finset (m × n) :=
  Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0

/-- Definitional unfolding of `supportFinset`. -/
theorem supportFinset_def (M : Matrix m n R) :
    supportFinset M = Finset.univ.filter fun p ↦ M p.1 p.2 ≠ 0 := rfl

@[simp, grind =]
theorem mem_supportFinset {M : Matrix m n R} {p : m × n} :
    p ∈ supportFinset M ↔ M p.1 p.2 ≠ 0 := by
  simp [supportFinset_def]

@[simp]
theorem supportFinset_zero : supportFinset (0 : Matrix m n R) = ∅ := by
  ext p
  simp

end SupportFinset

/-- A matrix `M` over a semiring `R` belongs to `B.supportedMatrices R` if and only if its finite
support `supportFinset M` is contained in `B.cells`. -/
theorem mem_supportedMatrices_iff_supportFinset_subset {n m : ℕ} {R : Type*} [Semiring R]
    [DecidableEq R] {B : FerrersBoard n m} {M : Matrix (Fin n) (Fin m) R} :
    M ∈ B.supportedMatrices R ↔ supportFinset M ⊆ B.cells := by
  rw [FerrersBoard.mem_supportedMatrices, Finset.subset_iff]
  constructor
  · intro h ⟨i, j⟩ hp
    rw [FerrersBoard.mem_cells]
    by_contra hnot
    exact mem_supportFinset.mp hp (h i j hnot)
  · intro h i j hnot
    by_contra hne
    exact hnot (FerrersBoard.mem_cells.mp (h (mem_supportFinset.mpr hne)))

section PreliminaryBenchmarks

/-- The `5 × 6` Ferrers diagram with column heights `[1, 3, 3, 4, 5, 5]`. -/
def figOneBoard : FerrersBoard 5 6 :=
  FerrersBoard.ofColHeights ![1, 3, 3, 4, 5, 5] (by decide) (by decide)

/-- Definitional unfolding of `figOneBoard`. -/
theorem figOneBoard_def :
    figOneBoard = FerrersBoard.ofColHeights ![1, 3, 3, 4, 5, 5] (by decide) (by decide) := rfl

/-- `figOneBoard` is a proper `5 × 6` Ferrers diagram. -/
instance instIsProperFigOneBoard : figOneBoard.IsProper := by decide

/-- On `figOneBoard`, the rightmost column has height `5` (the row count `n = 5`). -/
theorem figOneBoard_colHeight_last_eq_row : figOneBoard.colHeight ⟨5, by omega⟩ = 5 :=
  FerrersBoard.IsProper.colHeight_last (B := figOneBoard)

/-- On the `5 × 6` proper Ferrers diagram `figOneBoard`, the rightmost column height is `5 ≠ 6`. -/
theorem figOneBoard_colHeight_last_ne_col : figOneBoard.colHeight ⟨5, by omega⟩ ≠ 6 := by
  rw [figOneBoard_colHeight_last_eq_row]
  omega

/-- Deleting the top row (`j = 1`) and the two rightmost columns (`d - 1 - j = 2`) of
`figOneBoard` at `d = 4` leaves `7` cells. -/
theorem figOneBoard_kappaAt_four_one : figOneBoard.kappaAt 4 1 = 7 := by decide

/-- Deleting the top `3` rows (`j = 3`) and `0` rightmost columns of `figOneBoard` at `d = 4`
leaves only `5` cells. -/
theorem figOneBoard_kappaAt_four_three : figOneBoard.kappaAt 4 3 = 5 := by decide

/-- The Etzion–Silberstein bound of `figOneBoard` at minimum rank `d = 4` equals `5`. -/
theorem figOneBoard_etzionSilbersteinBound_four : figOneBoard.etzionSilbersteinBound 4 = 5 := by
  decide

/-- Over any field `F`, no `[figOneBoard, 4]`-space can have `F`-dimension `7`, since every such
subspace has dimension at most `figOneBoard.etzionSilbersteinBound 4 = 5`. -/
theorem not_exists_isFerrersRankSpace_figOneBoard_finrank_seven (F : Type*) [Field F] :
    ¬ ∃ C : Submodule F (Matrix (Fin 5) (Fin 6) F),
      IsFerrersRankSpace F figOneBoard 4 C ∧ Module.finrank F C = 7 := by
  rintro ⟨C, hC, hdim⟩
  have hle := finrank_le_etzionSilbersteinBound (by omega : 1 ≤ 4) hC
  rw [figOneBoard_etzionSilbersteinBound_four, hdim] at hle
  omega

/-- The `6 × 6` Ferrers diagram with column heights `[1, 3, 3, 4, 6, 6]`. -/
def figOneRepairedBoard : FerrersBoard 6 6 :=
  FerrersBoard.ofColHeights ![1, 3, 3, 4, 6, 6] (by decide) (by decide)

/-- Definitional unfolding of `figOneRepairedBoard`. -/
theorem figOneRepairedBoard_def :
    figOneRepairedBoard =
      FerrersBoard.ofColHeights ![1, 3, 3, 4, 6, 6] (by decide) (by decide) := rfl

/-- `figOneRepairedBoard` is a proper `6 × 6` Ferrers diagram. -/
instance instIsProperFigOneRepairedBoard : figOneRepairedBoard.IsProper := by decide

/-- On `figOneRepairedBoard`, the `j = 1` deletion count at `d = 4` equals `7`. -/
theorem figOneRepairedBoard_kappaAt_four_one : figOneRepairedBoard.kappaAt 4 1 = 7 := by decide

/-- On `figOneRepairedBoard`, the Etzion–Silberstein bound at `d = 4` equals `7` and is attained
at `j = 1`. -/
theorem figOneRepairedBoard_etzionSilbersteinBound_four :
    figOneRepairedBoard.etzionSilbersteinBound 4 = 7 := by decide

end PreliminaryBenchmarks

/-! ### Matrix-board diagonals $D_r$ and Ferrers diagonal counts -/

section BoardDiagonals

/-- The `r`-th diagonal `D_r` (`1 ≤ r ≤ m + n - 1`) of the `n × m` matrix board `Fin n × Fin m`,
consisting of all cells `(i, j)` satisfying `(j : ℤ) - (i : ℤ) = (m : ℤ) - (r : ℤ)`. -/
def boardDiag (n m r : ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun p ↦ (p.2.1 : ℤ) - (p.1.1 : ℤ) = (m : ℤ) - (r : ℤ)

/-- Definitional unfolding of `boardDiag`. -/
theorem boardDiag_def (n m r : ℕ) :
    boardDiag n m r =
      Finset.univ.filter fun p ↦ (p.2.1 : ℤ) - (p.1.1 : ℤ) = (m : ℤ) - (r : ℤ) := rfl

@[simp, grind =]
theorem mem_boardDiag {n m r : ℕ} {p : Fin n × Fin m} :
    p ∈ boardDiag n m r ↔ (p.2.1 : ℤ) - (p.1.1 : ℤ) = (m : ℤ) - (r : ℤ) := by
  simp [boardDiag_def]

@[simp]
theorem boardDiag_zero (n m : ℕ) : boardDiag n m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨i, j⟩ hp
  have heq := mem_boardDiag.mp hp
  have hj := j.2
  omega

/-- At index `r = 0`, `boardDiag n m r` is empty. -/
theorem boardDiag_eq_empty_of_eq_zero {n m r : ℕ} (hr : r = 0) : boardDiag n m r = ∅ :=
  hr ▸ boardDiag_zero n m

/-- For `m + n - 1 < r`, `boardDiag n m r` is empty. -/
theorem boardDiag_eq_empty_of_gt {n m r : ℕ} (hr : m + n - 1 < r) :
    boardDiag n m r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ⟨i, j⟩ hp
  have heq := mem_boardDiag.mp hp
  have hi := i.2
  have hj := j.2
  omega

/-- Distinct diagonal indices `r₁ ≠ r₂` cut out disjoint subsets `boardDiag n m r₁` and
`boardDiag n m r₂`. -/
theorem pairwiseDisjoint_boardDiag (n m : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (boardDiag n m) := by
  intro r₁ _ r₂ _ hne
  refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
  have h₁ := mem_boardDiag.mp hp₁
  have h₂ := mem_boardDiag.mp hp₂
  omega

/-- Every matrix-board diagonal `boardDiag n m r` is a non-attacking rook placement. -/
theorem isNonAttacking_boardDiag (n m r : ℕ) : IsNonAttacking (boardDiag n m r) := by
  rw [isNonAttacking_iff]
  intro p₁ hp₁ p₂ hp₂ hne
  have h₁ := mem_boardDiag.mp hp₁
  have h₂ := mem_boardDiag.mp hp₂
  refine ⟨fun hi ↦ hne ?_, fun hj ↦ hne ?_⟩
  · have hi' : p₁.1.1 = p₂.1.1 := congrArg Fin.val hi
    exact Prod.ext hi (Fin.ext (by omega))
  · have hj' : p₁.2.1 = p₂.2.1 := congrArg Fin.val hj
    exact Prod.ext (Fin.ext (by omega)) hj

/-- Every subset of a single diagonal `boardDiag n m r` is a non-attacking rook placement. -/
theorem isNonAttacking_of_subset_boardDiag {n m r : ℕ} {C : Finset (Fin n × Fin m)}
    (hC : C ⊆ boardDiag n m r) :
    IsNonAttacking C :=
  (isNonAttacking_boardDiag n m r).subset hC

/-- Whenever `r ≤ min n m`, the `r`-th diagonal `boardDiag n m r` has cardinality `r`. -/
theorem card_boardDiag_of_le_min {n m r : ℕ} (hr : r ≤ min n m) :
    (boardDiag n m r).card = r := by
  have hrn : r ≤ n := hr.trans (min_le_left n m)
  have hrm : r ≤ m := hr.trans (min_le_right n m)
  refine (Finset.card_bij
    (fun p hp ↦ (⟨p.1.1, by
      have heq := mem_boardDiag.mp hp
      have hj := p.2.2
      omega⟩ : Fin r))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin r)
  · intro p₁ hp₁ p₂ hp₂ h
    have h₁ := mem_boardDiag.mp hp₁
    have h₂ := mem_boardDiag.mp hp₂
    have hi : p₁.1.1 = p₂.1.1 := congrArg (Fin.val (n := r)) h
    exact Prod.ext (Fin.ext hi) (Fin.ext (by omega))
  · intro k _
    refine ⟨(⟨k.1, k.2.trans_le hrn⟩, ⟨m - r + k.1, by omega⟩), ?_, ?_⟩
    · simp only [mem_boardDiag]
      omega
    · ext
      rfl

/-- Every matrix-board diagonal `boardDiag n m r` has cardinality at most `min n m`. -/
theorem card_boardDiag_le_min (n m r : ℕ) : (boardDiag n m r).card ≤ min n m :=
  le_min (isNonAttacking_boardDiag n m r).card_le_left
    (isNonAttacking_boardDiag n m r).card_le_right

private theorem biUnion_inter_boardDiag_eq {n m : ℕ} (K : Finset (Fin n × Fin m)) :
    (Finset.Icc 1 (m + n - 1)).biUnion (fun r ↦ boardDiag n m r ∩ K) = K := by
  ext ⟨i, j⟩
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_inter, mem_boardDiag]
  constructor
  · rintro ⟨_, _, _, hpK⟩
    exact hpK
  · intro hpK
    refine ⟨m + i.1 - j.1, ⟨?_, ?_⟩, ?_, hpK⟩
    · have hj := j.2; omega
    · have hi := i.2; omega
    · have hj := j.2; omega

/-- Every finite subset `K ⊆ Fin n × Fin m` has cardinality equal to the sum of its diagonal
intersection sizes `(boardDiag n m r ∩ K).card` over `1 ≤ r ≤ m + n - 1`. -/
theorem sum_card_inter_boardDiag_eq {n m : ℕ} (K : Finset (Fin n × Fin m)) :
    ∑ r ∈ Finset.Icc 1 (m + n - 1), (boardDiag n m r ∩ K).card = K.card := by
  have hdisj :
      (Finset.Icc 1 (m + n - 1) : Set ℕ).PairwiseDisjoint (fun r ↦ boardDiag n m r ∩ K) := by
    intro r₁ _ r₂ _ hne
    exact (pairwiseDisjoint_boardDiag n m (Set.mem_univ r₁) (Set.mem_univ r₂) hne).mono
      Finset.inter_subset_left Finset.inter_subset_left
  rw [← Finset.card_biUnion hdisj, biUnion_inter_boardDiag_eq]

end BoardDiagonals

section Diagonals

variable {n m : ℕ}

/-- The cells of a Ferrers board `B` lying on the `r`-th matrix-board diagonal `D_r`. -/
def diagCells (B : FerrersBoard n m) (r : ℕ) : Finset (Fin n × Fin m) :=
  boardDiag n m r ∩ B.cells

/-- Definitional unfolding of `diagCells`. -/
theorem diagCells_def (B : FerrersBoard n m) (r : ℕ) :
    diagCells B r = boardDiag n m r ∩ B.cells := rfl

@[simp, grind =]
theorem mem_diagCells {B : FerrersBoard n m} {r : ℕ} {p : Fin n × Fin m} :
    p ∈ diagCells B r ↔ p ∈ boardDiag n m r ∧ p ∈ B := by
  simp [diagCells_def]

/-- The number of cells `|D_r ∩ B|` of a Ferrers board `B` on the `r`-th diagonal `D_r`. -/
def diagCard (B : FerrersBoard n m) (r : ℕ) : ℕ :=
  (diagCells B r).card

/-- Definitional unfolding of `diagCard`. -/
theorem diagCard_def (B : FerrersBoard n m) (r : ℕ) :
    diagCard B r = (diagCells B r).card := rfl

/-- `diagCard B r` is bounded above by the ambient diagonal size `(boardDiag n m r).card`. -/
theorem diagCard_le_card_boardDiag (B : FerrersBoard n m) (r : ℕ) :
    diagCard B r ≤ (boardDiag n m r).card :=
  Finset.card_le_card Finset.inter_subset_left

/-- `diagCard B r` never exceeds `min n m`. -/
theorem diagCard_le_min (B : FerrersBoard n m) (r : ℕ) :
    diagCard B r ≤ min n m :=
  (diagCard_le_card_boardDiag B r).trans (card_boardDiag_le_min n m r)

@[simp]
theorem diagCard_zero (B : FerrersBoard n m) : diagCard B 0 = 0 := by
  simp [diagCard_def, diagCells_def]

/-- At index `r = 0`, `diagCard B r = 0`. -/
theorem diagCard_eq_zero_of_eq_zero (B : FerrersBoard n m) {r : ℕ} (hr : r = 0) :
    diagCard B r = 0 :=
  hr ▸ diagCard_zero B

/-- For `m + n - 1 < r`, `diagCard B r = 0`. -/
theorem diagCard_eq_zero_of_gt (B : FerrersBoard n m) {r : ℕ} (hr : m + n - 1 < r) :
    diagCard B r = 0 := by
  simp [diagCard_def, diagCells_def, boardDiag_eq_empty_of_gt hr]

/-- Summing `diagCard B r` across all `m + n - 1` diagonals recovers the total cell count
`B.cells.card`. -/
theorem sum_diagCard_eq_card_cells (B : FerrersBoard n m) :
    ∑ r ∈ Finset.Icc 1 (m + n - 1), diagCard B r = B.cells.card :=
  sum_card_inter_boardDiag_eq B.cells

/-- Anti-diagonal transposition preserves every diagonal cardinality `diagCard B r`. -/
@[simp]
theorem diagCard_transpose (B : FerrersBoard n m) (r : ℕ) :
    diagCard B.transpose r = diagCard B r := by
  rw [diagCard_def, diagCard_def]
  refine Finset.card_nbij' (fun q ↦ (q.2.rev, q.1.rev)) (fun p ↦ (p.2.rev, p.1.rev))
    ?_ ?_ ?_ ?_
  · intro ⟨i', j'⟩ hq
    rcases mem_diagCells.mp (Finset.mem_coe.mp hq) with ⟨hqD, hqB⟩
    have heq := mem_boardDiag.mp hqD
    dsimp only at heq
    rw [Finset.mem_coe, mem_diagCells, mem_boardDiag]
    refine ⟨?_, FerrersBoard.mem_transpose.mp hqB⟩
    dsimp only
    simp only [Fin.val_rev]
    have hi' := i'.2
    have hj' := j'.2
    omega
  · intro ⟨i, j⟩ hp
    rcases mem_diagCells.mp (Finset.mem_coe.mp hp) with ⟨hpD, hpB⟩
    have heq := mem_boardDiag.mp hpD
    dsimp only at heq
    rw [Finset.mem_coe, mem_diagCells, mem_boardDiag, FerrersBoard.mem_transpose,
      Fin.rev_rev, Fin.rev_rev]
    refine ⟨?_, hpB⟩
    dsimp only
    simp only [Fin.val_rev]
    have hi := i.2
    have hj := j.2
    omega
  · intro ⟨_, _⟩ _; simp
  · intro ⟨_, _⟩ _; simp

/-- On any proper Ferrers board `B`, the first diagonal `D_1` meets `B` in the unique top-right
corner cell `(0, m - 1)`, so `diagCard B 1 = 1`. -/
theorem diagCard_one_of_isProper (B : FerrersBoard n m) [h : B.IsProper] :
    diagCard B 1 = 1 := by
  let p₀ : Fin n × Fin m := (⟨0, h.row_pos⟩, ⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩)
  have heq : diagCells B 1 = {p₀} := by
    ext ⟨i, j⟩
    simp only [mem_diagCells, mem_boardDiag, Finset.mem_singleton, Prod.ext_iff, Fin.ext_iff, p₀]
    constructor
    · rintro ⟨hd, _⟩
      have hj := j.2
      omega
    · rintro ⟨hi, hj⟩
      refine ⟨?_, ?_⟩
      · have hm := h.col_pos
        omega
      · have hp₀ : p₀ ∈ B := h.top_row_mem ⟨m - 1, Nat.sub_lt h.col_pos Nat.one_pos⟩
        have hp_eq : (i, j) = p₀ := Prod.ext (Fin.ext hi) (Fin.ext hj)
        exact hp_eq ▸ hp₀
  rw [diagCard_def, heq, Finset.card_singleton]

/-- For `1 ≤ d`, the truncated diagonal count `diagCard B i - (d - 1)` casts to `ℤ` as
`max 0 (diagCard B i - d + 1)`. -/
theorem cast_diagCard_sub_pred_eq_max (B : FerrersBoard n m) (i : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((diagCard B i - (d - 1) : ℕ) : ℤ) = max 0 ((diagCard B i : ℤ) - (d : ℤ) + 1) := by
  omega

private theorem card_boardDiag_filter_row_lt (i j : ℕ) :
    ((boardDiag n m i).filter fun p ↦ p.1.1 < j).card ≤ j := by
  let S := (boardDiag n m i).filter fun p ↦ p.1.1 < j
  have hinj : Function.Injective
      (fun x : S ↦ (⟨x.1.1.1, (Finset.mem_filter.mp x.2).2⟩ : Fin j)) := by
    intro x₁ x₂ h
    have hv : x₁.1.1 = x₂.1.1 := Fin.ext (congrArg (Fin.val (n := j)) h)
    have hna := isNonAttacking_boardDiag n m i
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun he ↦ hne (Subtype.ext he)
    exact (hna x₁.1 (Finset.mem_filter.mp x₁.2).1 x₂.1 (Finset.mem_filter.mp x₂.2).1 hne').1 hv
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- On any diagonal `D_i`, at most `d - 1 - j` cells lie in the rightmost `d - 1 - j` columns
`m + 1 + j ≤ col + d`. -/
theorem card_boardDiag_filter_col_ge (i d j : ℕ) :
    ((boardDiag n m i).filter fun p ↦ m + 1 + j ≤ p.2.1 + d).card ≤ d - 1 - j := by
  let S := (boardDiag n m i).filter fun p ↦ m + 1 + j ≤ p.2.1 + d
  have hinj : Function.Injective
      (fun x : S ↦
        (⟨m - 1 - x.1.2.1, by
          have h1 := x.1.2.2
          have h2 := (Finset.mem_filter.mp x.2).2
          omega⟩ : Fin (d - 1 - j))) := by
    intro x₁ x₂ h
    have hv : m - 1 - x₁.1.2.1 = m - 1 - x₂.1.2.1 := congrArg Fin.val h
    have h1 := x₁.1.2.2
    have h2 := x₂.1.2.2
    have hcol : x₁.1.2 = x₂.1.2 := Fin.ext (by omega)
    have hna := isNonAttacking_boardDiag n m i
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun he ↦ hne (Subtype.ext he)
    exact (hna x₁.1 (Finset.mem_filter.mp x₁.2).1 x₂.1 (Finset.mem_filter.mp x₂.2).1 hne').2 hcol
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj

/-- Every cell of `diagCells B i` outside `B.kappaCells d j` lies either in the top `j` rows or
in the rightmost `d - 1 - j` columns of `boardDiag n m i`. -/
theorem sdiff_inter_kappaCells_subset (B : FerrersBoard n m) (i d j : ℕ) :
    diagCells B i \ (boardDiag n m i ∩ B.kappaCells d j) ⊆
      ((boardDiag n m i).filter fun p ↦ p.1.1 < j) ∪
        ((boardDiag n m i).filter fun p ↦ m + 1 + j ≤ p.2.1 + d) := by
  intro p hp
  rcases Finset.mem_sdiff.mp hp with ⟨hpD, hnot⟩
  rcases mem_diagCells.mp hpD with ⟨hpDiag, hpB⟩
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨h1, h2⟩
  exact hnot (Finset.mem_inter.mpr
    ⟨hpDiag, FerrersBoard.mem_kappaCells.mpr ⟨hpB, h1 hpDiag, h2 hpDiag⟩⟩)

/-- For every `j < d` and diagonal index `i`, removing the top `j` rows and rightmost `d - 1 - j`
columns deletes at most `d - 1` cells from `diagCells B i`, so
`diagCard B i - (d - 1) ≤ (boardDiag n m i ∩ B.kappaCells d j).card`. -/
theorem diagCard_sub_le_card_inter_kappaCells (B : FerrersBoard n m) (i : ℕ) {d j : ℕ}
    (hj : j < d) :
    diagCard B i - (d - 1) ≤ (boardDiag n m i ∩ B.kappaCells d j).card := by
  have hsub : boardDiag n m i ∩ B.kappaCells d j ⊆ diagCells B i := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpD, hpK⟩
    exact mem_diagCells.mpr ⟨hpD, (FerrersBoard.mem_kappaCells.mp hpK).1⟩
  have hsdiff_card : (diagCells B i \ (boardDiag n m i ∩ B.kappaCells d j)).card ≤ d - 1 := by
    calc (diagCells B i \ (boardDiag n m i ∩ B.kappaCells d j)).card
        ≤ (((boardDiag n m i).filter fun p ↦ p.1.1 < j) ∪
            ((boardDiag n m i).filter fun p ↦ m + 1 + j ≤ p.2.1 + d)).card :=
          Finset.card_le_card (sdiff_inter_kappaCells_subset B i d j)
      _ ≤ ((boardDiag n m i).filter fun p ↦ p.1.1 < j).card +
            ((boardDiag n m i).filter fun p ↦ m + 1 + j ≤ p.2.1 + d).card :=
          Finset.card_union_le _ _
      _ ≤ j + (d - 1 - j) :=
          Nat.add_le_add (card_boardDiag_filter_row_lt i j) (card_boardDiag_filter_col_ge i d j)
      _ = d - 1 := by omega
  have hpart := Finset.card_sdiff_add_card_eq_card hsub
  rw [← diagCard_def] at hpart
  omega

end Diagonals

section ExampleDiagBoard

/-- The `6 × 7` Ferrers diagram with column heights `[1, 3, 3, 4, 6, 6, 6]`. -/
def exampleDiagBoard : FerrersBoard 6 7 :=
  FerrersBoard.ofColHeights ![1, 3, 3, 4, 6, 6, 6] (by decide) (by decide)

/-- Definitional unfolding of `exampleDiagBoard`. -/
theorem exampleDiagBoard_def :
    exampleDiagBoard =
      FerrersBoard.ofColHeights ![1, 3, 3, 4, 6, 6, 6] (by decide) (by decide) := rfl

/-- `exampleDiagBoard` is a proper `6 × 7` Ferrers diagram. -/
instance instIsProperExampleDiagBoard : exampleDiagBoard.IsProper := by decide

/-- Exact diagonal cardinalities `|D_i ∩ B|` across all `12` diagonals of `exampleDiagBoard`. -/
theorem exampleDiagBoard_diagCard :
    (∀ i ∈ Finset.Icc 1 6, diagCard exampleDiagBoard i = i) ∧
      diagCard exampleDiagBoard 7 = 6 ∧
      diagCard exampleDiagBoard 8 = 2 ∧
      ∀ i ∈ Finset.Icc 9 12, diagCard exampleDiagBoard i = 0 := by
  decide

end ExampleDiagBoard

end Papers.arxiv_2209_05114
