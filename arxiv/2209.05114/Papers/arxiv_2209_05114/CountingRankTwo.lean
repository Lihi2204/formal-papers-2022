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

public import Papers.arxiv_2209_05114.GeneralizedDyckPaths
public import Papers.arxiv_2209_05114.MDSConstructible

/-!
# Enumeration of Ferrers Diagrams and Rank-Two MDS-Constructible Pairs

This module enumerates proper `n × m` Ferrers diagrams, establishes anti-diagonal transposition
symmetry of MDS-constructible pairs, and characterizes and counts MDS-constructible pairs `(F, 2)`
at minimum rank `d = 2` for all `2 ≤ n ≤ m` from Gruica and Ravagnani's study on the rook theory of
the Etzion–Silberstein conjecture. All results are proved under standard Lean axioms:

1. **Enumeration of `n × m` Ferrers diagrams (`mem_properFerrersBoards_iff_isProper`,
   `ferrersDiagramEquivProperFerrersBoards`, `ferrersDiagramEquivGridPaths`,
   `card_ferrersDiagram`, `natCard_ferrersDiagram`)**:
   - Equivalence between membership in `properFerrersBoards n m` and `FerrersBoard.IsProper`,
     bundled equivalences `FerrersDiagram n m ≃ properFerrersBoards n m` and
     `FerrersDiagram n m ≃ gridPaths n m`, and the binomial count `(m + n - 2).choose (n - 1)` for
     `1 ≤ n` and `1 ≤ m`.
2. **Transposition symmetry of MDS-constructible diagrams (`ferrersDiagramTransposeEquiv`,
   `mdsConstructibleTransposeEquiv`, `card_mdsConstructible_swap`)**:
   - Anti-diagonal transposition `ferrersDiagramTransposeEquiv n m :
     FerrersDiagram n m ≃ FerrersDiagram m n`, the induced bijection on MDS-constructible pairs at
     any minimum rank `d`, and equality of their counts.
3. **Characterizations and ballot/Catalan count at `d = 2`
   (`etzionSilbersteinBound_two_of_le`, `isMDSConstructible_two_iff_diagCard_eq_zero`,
   `isMDSConstructible_two_iff_colHeight_le`, `card_mdsConstructible_two`,
   `card_mdsConstructible_two_square`)**:
   - Evaluation `κ(B, 2) = |B| - m` for proper `n × m` boards with `n ≤ m`, equivalence between
     `IsMDSConstructible B 2`, vanishing of `diagCard B i` for `i > m`, the subdiagonal
     column-height bound `c_j ≤ j + 1`, and membership of `boardToGridPath B` in
     `generalizedDyckPaths n m`.
   - Exact count `(m + 1 - n) * (m + n - 2).choose (n - 1) / m` (along with multiplicative and `ℚ`
     forms) for `2 ≤ n ≤ m`, specializing on `n × n` square diagrams (`2 ≤ n`) to `catalan (n - 1)`.

## Main declarations

- `Papers.«arxiv-2209.05114».mem_properFerrersBoards_iff_isProper`,
  `Papers.«arxiv-2209.05114».ferrersDiagramEquivProperFerrersBoards`,
  `Papers.«arxiv-2209.05114».ferrersDiagramEquivGridPaths`,
  `Papers.«arxiv-2209.05114».card_ferrersDiagram`,
  `Papers.«arxiv-2209.05114».natCard_ferrersDiagram`.
- `Papers.«arxiv-2209.05114».instDecidableIsMDSConstructible`,
  `Papers.«arxiv-2209.05114».instDecidableIsMDSConstructibleOrig`,
  `Papers.«arxiv-2209.05114».ferrersDiagramTransposeEquiv`,
  `Papers.«arxiv-2209.05114».mdsConstructibleTransposeEquiv`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_swap`,
  `Papers.«arxiv-2209.05114».card_filter_mdsConstructible_swap`.
- `Papers.«arxiv-2209.05114».kappaAt_two_zero`,
  `Papers.«arxiv-2209.05114».kappaAt_two_one`,
  `Papers.«arxiv-2209.05114».etzionSilbersteinBound_two_of_le`,
  `Papers.«arxiv-2209.05114».sum_diagCard_gt_col_eq_card_subdiag`,
  `Papers.«arxiv-2209.05114».diagCard_eq_zero_gt_col_iff_colHeight_le`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_two_iff_diagCard_eq_zero`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_two_iff_colHeight_le`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_two_iff_mem_generalizedDyckPaths`.
- `Papers.«arxiv-2209.05114».card_mdsConstructible_two`,
  `Papers.«arxiv-2209.05114».mul_card_mdsConstructible_two`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_two_rat`,
  `Papers.«arxiv-2209.05114».card_mdsConstructible_two_square`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:5}`):

- `\label{prop:countfs}` (`main.tex:1449–1457`): `mem_properFerrersBoards_iff_isProper`,
  `ferrersDiagramEquivProperFerrersBoards`, `ferrersDiagramEquivGridPaths`, `card_ferrersDiagram`,
  `natCard_ferrersDiagram`.
- `\label{rem:wlog}` (`main.tex:1516–1529`): `ferrersDiagramTransposeEquiv`,
  `mdsConstructibleTransposeEquiv`, `card_mdsConstructible_swap`,
  `card_filter_mdsConstructible_swap`.
- `\label{lem:charmds2}` (`main.tex:1546–1553`): `etzionSilbersteinBound_two_of_le`,
  `diagCard_eq_zero_gt_col_iff_colHeight_le`, `isMDSConstructible_two_iff_diagCard_eq_zero`,
  `isMDSConstructible_two_iff_colHeight_le`,
  `isMDSConstructible_two_iff_mem_generalizedDyckPaths`.
- `\label{thm:countmds2}` (`main.tex:1555–1563`): `card_mdsConstructible_two`,
  `mul_card_mdsConstructible_two`, `card_mdsConstructible_two_rat`,
  `card_mdsConstructible_two_square`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics

/-! ### Enumeration of `n × m` Ferrers diagrams -/

section CountFerrersDiagrams

/-- A top-right-aligned Ferrers board `B` belongs to `properFerrersBoards n m` if and only if
`B.IsProper` holds. -/
theorem mem_properFerrersBoards_iff_isProper {n m : ℕ} {B : FerrersBoard n m} :
    B ∈ properFerrersBoards n m ↔ B.IsProper := by
  rw [mem_properFerrersBoards, FerrersBoard.isProper_iff_colHeight]
  exact ⟨fun ⟨hn, hm, hpos, hlast⟩ ↦ ⟨hn, hm, hpos, hlast hm⟩,
    fun ⟨hn, hm, hpos, hlast⟩ ↦ ⟨hn, hm, hpos, fun _ ↦ hlast⟩⟩

/-- Canonical equivalence between the bundled proper-diagram type `FerrersDiagram n m` and the
subtype of `properFerrersBoards n m`. -/
def ferrersDiagramEquivProperFerrersBoards (n m : ℕ) :
    FerrersDiagram n m ≃ properFerrersBoards n m where
  toFun F := ⟨F.1, mem_properFerrersBoards_iff_isProper.mpr F.2⟩
  invFun B := ⟨B.1, mem_properFerrersBoards_iff_isProper.mp B.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `ferrersDiagramEquivProperFerrersBoards`. -/
theorem ferrersDiagramEquivProperFerrersBoards_def (n m : ℕ) :
    ferrersDiagramEquivProperFerrersBoards n m =
      { toFun := fun F ↦ ⟨F.1, mem_properFerrersBoards_iff_isProper.mpr F.2⟩
        invFun := fun B ↦ ⟨B.1, mem_properFerrersBoards_iff_isProper.mp B.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := by rfl

@[simp]
theorem ferrersDiagramEquivProperFerrersBoards_apply_coe {n m : ℕ} (F : FerrersDiagram n m) :
    (ferrersDiagramEquivProperFerrersBoards n m F).1 = F.1 := by rfl

@[simp]
theorem ferrersDiagramEquivProperFerrersBoards_symm_apply_coe {n m : ℕ}
    (B : properFerrersBoards n m) :
    ((ferrersDiagramEquivProperFerrersBoards n m).symm B).1 = B.1 := by rfl

/-- Explicit bijection between `n × m` Ferrers diagrams and down-and-right grid paths in
`gridPaths n m` for `1 ≤ n` and `1 ≤ m`. -/
noncomputable def ferrersDiagramEquivGridPaths {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    FerrersDiagram n m ≃ gridPaths n m :=
  (ferrersDiagramEquivProperFerrersBoards n m).trans (properFerrersBoardsEquivGridPaths hn hm)

/-- Definitional unfolding of `ferrersDiagramEquivGridPaths`. -/
theorem ferrersDiagramEquivGridPaths_def {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ferrersDiagramEquivGridPaths hn hm =
      (ferrersDiagramEquivProperFerrersBoards n m).trans
        (properFerrersBoardsEquivGridPaths hn hm) := by rfl

@[simp]
theorem ferrersDiagramEquivGridPaths_apply_coe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (F : FerrersDiagram n m) :
    (ferrersDiagramEquivGridPaths hn hm F).1 = boardToGridPath F.1 := by
  simp [ferrersDiagramEquivGridPaths_def]

@[simp]
theorem ferrersDiagramEquivGridPaths_symm_apply_coe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : gridPaths n m) :
    ((ferrersDiagramEquivGridPaths hn hm).symm s).1 = gridPathToBoard s.1 := by
  simp [ferrersDiagramEquivGridPaths_def]

/-- For `1 ≤ n` and `1 ≤ m`, the number of `n × m` Ferrers diagrams is
`(m + n - 2).choose (n - 1)`. -/
theorem card_ferrersDiagram {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Fintype.card (FerrersDiagram n m) = (m + n - 2).choose (n - 1) := by
  rw [Fintype.card_congr (ferrersDiagramEquivGridPaths hn hm), Fintype.card_coe,
    card_gridPaths hn hm]

/-- `Nat.card` formulation of the enumeration of `n × m` Ferrers diagrams for `1 ≤ n` and
`1 ≤ m`. -/
theorem natCard_ferrersDiagram {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Nat.card (FerrersDiagram n m) = (m + n - 2).choose (n - 1) := by
  rw [Nat.card_eq_fintype_card, card_ferrersDiagram hn hm]

end CountFerrersDiagrams

/-! ### Anti-diagonal transposition symmetry of MDS-constructible diagrams -/

section TransposeSymmetry

/-- Computable decidability of `IsMDSConstructible`. -/
instance instDecidableIsMDSConstructible {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    Decidable (IsMDSConstructible B d) :=
  decidable_of_iff _ isMDSConstructible_iff.symm

/-- Computable decidability of `IsMDSConstructibleOrig`. -/
instance instDecidableIsMDSConstructibleOrig {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    Decidable (IsMDSConstructibleOrig B d) :=
  decidable_of_iff _ isMDSConstructibleOrig_iff.symm

/-- Anti-diagonal transposition equivalence `T_{n, m}` between `n × m` Ferrers diagrams and `m × n`
Ferrers diagrams, sending `⟨B, hB⟩` to `⟨B.transpose, inferInstance⟩`. -/
def ferrersDiagramTransposeEquiv (n m : ℕ) : FerrersDiagram n m ≃ FerrersDiagram m n where
  toFun F := ⟨F.1.transpose, by have := F.2; infer_instance⟩
  invFun F := ⟨F.1.transpose, by have := F.2; infer_instance⟩
  left_inv F := Subtype.ext F.1.transpose_transpose
  right_inv F := Subtype.ext F.1.transpose_transpose

/-- Definitional unfolding of `ferrersDiagramTransposeEquiv`. -/
theorem ferrersDiagramTransposeEquiv_def (n m : ℕ) :
    ferrersDiagramTransposeEquiv n m =
      { toFun := fun F ↦ ⟨F.1.transpose, by have := F.2; infer_instance⟩
        invFun := fun F ↦ ⟨F.1.transpose, by have := F.2; infer_instance⟩
        left_inv := fun F ↦ Subtype.ext F.1.transpose_transpose
        right_inv := fun F ↦ Subtype.ext F.1.transpose_transpose } := by rfl

@[simp, grind =]
theorem coe_ferrersDiagramTransposeEquiv_apply {n m : ℕ} (F : FerrersDiagram n m) :
    (ferrersDiagramTransposeEquiv n m F).1 = F.1.transpose := by rfl

@[simp]
theorem ferrersDiagramTransposeEquiv_symm (n m : ℕ) :
    (ferrersDiagramTransposeEquiv n m).symm = ferrersDiagramTransposeEquiv m n := by rfl

/-- Applying `ferrersDiagramTransposeEquiv` twice recovers the original diagram. -/
@[simp]
theorem ferrersDiagramTransposeEquiv_self {n m : ℕ} (F : FerrersDiagram n m) :
    ferrersDiagramTransposeEquiv m n (ferrersDiagramTransposeEquiv n m F) = F :=
  (ferrersDiagramTransposeEquiv n m).left_inv F

/-- Anti-diagonal transposition induces a bijection between MDS-constructible `n × m` Ferrers
diagrams and MDS-constructible `m × n` Ferrers diagrams at any minimum rank `d`. -/
def mdsConstructibleTransposeEquiv (n m d : ℕ) :
    {F : FerrersDiagram n m // IsMDSConstructible F.1 d} ≃
      {F : FerrersDiagram m n // IsMDSConstructible F.1 d} where
  toFun x := ⟨ferrersDiagramTransposeEquiv n m x.1, by
    rw [coe_ferrersDiagramTransposeEquiv_apply]
    exact isMDSConstructible_transpose_iff.mpr x.2⟩
  invFun y := ⟨ferrersDiagramTransposeEquiv m n y.1, by
    rw [coe_ferrersDiagramTransposeEquiv_apply]
    exact isMDSConstructible_transpose_iff.mpr y.2⟩
  left_inv x := Subtype.ext (ferrersDiagramTransposeEquiv_self x.1)
  right_inv y := Subtype.ext (ferrersDiagramTransposeEquiv_self y.1)

/-- Definitional unfolding of `mdsConstructibleTransposeEquiv`. -/
theorem mdsConstructibleTransposeEquiv_def (n m d : ℕ) :
    mdsConstructibleTransposeEquiv n m d =
      { toFun := fun x ↦ ⟨ferrersDiagramTransposeEquiv n m x.1, by
          rw [coe_ferrersDiagramTransposeEquiv_apply]
          exact isMDSConstructible_transpose_iff.mpr x.2⟩
        invFun := fun y ↦ ⟨ferrersDiagramTransposeEquiv m n y.1, by
          rw [coe_ferrersDiagramTransposeEquiv_apply]
          exact isMDSConstructible_transpose_iff.mpr y.2⟩
        left_inv := fun x ↦ Subtype.ext (ferrersDiagramTransposeEquiv_self x.1)
        right_inv := fun y ↦ Subtype.ext (ferrersDiagramTransposeEquiv_self y.1) } := by rfl

@[simp]
theorem coe_mdsConstructibleTransposeEquiv_apply {n m d : ℕ}
    (x : {F : FerrersDiagram n m // IsMDSConstructible F.1 d}) :
    (mdsConstructibleTransposeEquiv n m d x).1 = ferrersDiagramTransposeEquiv n m x.1 := by rfl

@[simp]
theorem mdsConstructibleTransposeEquiv_symm (n m d : ℕ) :
    (mdsConstructibleTransposeEquiv n m d).symm = mdsConstructibleTransposeEquiv m n d := by rfl

/-- The number of `n × m` Ferrers diagrams MDS-constructible at minimum rank `d` equals the number
of `m × n` Ferrers diagrams MDS-constructible at minimum rank `d`. -/
theorem card_mdsConstructible_swap (n m d : ℕ) :
    Fintype.card {F : FerrersDiagram n m // IsMDSConstructible F.1 d} =
      Fintype.card {F : FerrersDiagram m n // IsMDSConstructible F.1 d} :=
  Fintype.card_congr (mdsConstructibleTransposeEquiv n m d)

/-- `Finset.filter` cardinality form of anti-diagonal transpose symmetry for MDS-constructible
diagrams. -/
theorem card_filter_mdsConstructible_swap (n m d : ℕ) :
    (Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 d).card =
      (Finset.univ.filter fun F : FerrersDiagram m n ↦ IsMDSConstructible F.1 d).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact card_mdsConstructible_swap n m d

end TransposeSymmetry

/-! ### Characterization of MDS-constructible pairs at `d = 2` -/

section RankTwoHelpers

variable {n m : ℕ}

/-- On a proper `n × m` Ferrers board `B`, deleting the rightmost column (`j = 0` at `d = 2`)
leaves `B.cells.card - n` cells. -/
theorem kappaAt_two_zero (B : FerrersBoard n m) [h : B.IsProper] :
    B.kappaAt 2 0 = B.cells.card - n := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt B.col_pos Nat.one_pos⟩
  have hfilter :
      (Finset.univ.filter fun t : Fin m ↦ t.1 + 2 < m + 1 + 0) = Finset.univ.erase last := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq,
      Fin.ext_iff]
    change t.1 + 2 < m + 1 + 0 ↔ ¬ t.1 = m - 1
    have ht := t.2
    omega
  rw [FerrersBoard.kappaAt_def, hfilter]
  simp only [Nat.sub_zero]
  have hsum := Finset.sum_erase_add (s := (Finset.univ : Finset (Fin m)))
    (f := B.colHeight) (Finset.mem_univ last)
  rw [← B.card_cells_eq_sum_colHeight, h.colHeight_last] at hsum
  omega

/-- On a proper `n × m` Ferrers board `B`, deleting the top row (`j = 1` at `d = 2`) satisfies
`B.kappaAt 2 1 + m = B.cells.card`. -/
theorem kappaAt_two_one_add_col (B : FerrersBoard n m) [h : B.IsProper] :
    B.kappaAt 2 1 + m = B.cells.card := by
  have hfilter : (Finset.univ.filter fun t : Fin m ↦ t.1 + 2 < m + 1 + 1) = Finset.univ :=
    Finset.filter_true_of_mem fun t _ ↦ by have := t.2; omega
  rw [FerrersBoard.kappaAt_def, hfilter, B.card_cells_eq_sum_colHeight]
  have hm_sum : (m : ℕ) = ∑ _t : Fin m, 1 := by simp [Finset.sum_const]
  conv_lhs => rhs; rw [hm_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hpos := h.colHeight_pos t
  omega

/-- On a proper `n × m` Ferrers board `B`, `B.kappaAt 2 1 = B.cells.card - m`. -/
theorem kappaAt_two_one (B : FerrersBoard n m) [B.IsProper] :
    B.kappaAt 2 1 = B.cells.card - m := by
  have h := kappaAt_two_one_add_col B
  omega

/-- On any proper `n × m` Ferrers board `B` with `n ≤ m`, the Etzion–Silberstein bound at `d = 2`
is attained by deleting the top row: `B.etzionSilbersteinBound 2 = B.cells.card - m`. -/
theorem etzionSilbersteinBound_two_of_le (B : FerrersBoard n m) [B.IsProper] (hmn : n ≤ m) :
    B.etzionSilbersteinBound 2 = B.cells.card - m := by
  apply le_antisymm
  · exact (B.etzionSilbersteinBound_le_kappaAt (by omega : 1 < 2)).trans (kappaAt_two_one B).le
  · rw [B.le_etzionSilbersteinBound_iff (by omega : 1 ≤ 2)]
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [kappaAt_two_zero B]; omega
    · rw [kappaAt_two_one B]

/-- On a proper `n × m` Ferrers board `B`, every diagonal `D_i` with `1 ≤ i ≤ m` meets `B` in at
least the top-row cell `(0, m - i)`, so `1 ≤ diagCard B i`. -/
theorem diagCard_pos_of_le_col (B : FerrersBoard n m) [h : B.IsProper] {i : ℕ}
    (hi1 : 1 ≤ i) (him : i ≤ m) :
    1 ≤ diagCard B i := by
  rw [diagCard_def, Finset.one_le_card]
  refine ⟨(⟨0, B.row_pos⟩, ⟨m - i, by omega⟩), ?_⟩
  rw [mem_diagCells, mem_boardDiag]
  refine ⟨?_, h.top_row_mem ⟨m - i, by omega⟩⟩
  dsimp only
  omega

/-- Partition of the subdiagonal cells `{(a, b) ∈ B | b.1 < a.1}` across the diagonals `D_i` with
`m + 1 ≤ i ≤ m + n - 1`. -/
theorem sum_diagCard_gt_col_eq_card_subdiag (B : FerrersBoard n m) :
    ∑ i ∈ Finset.Icc (m + 1) (m + n - 1), diagCard B i =
      (B.cells.filter fun p ↦ p.2.1 < p.1.1).card := by
  have hdisj :
      (Finset.Icc (m + 1) (m + n - 1) : Set ℕ).PairwiseDisjoint (diagCells B) := by
    intro r₁ _ r₂ _ hne
    exact (pairwiseDisjoint_boardDiag n m (Set.mem_univ r₁) (Set.mem_univ r₂) hne).mono
      (fun _ hp ↦ (mem_diagCells.mp hp).1) (fun _ hp ↦ (mem_diagCells.mp hp).1)
  have hbi :
      (Finset.Icc (m + 1) (m + n - 1)).biUnion (diagCells B) =
        B.cells.filter fun p ↦ p.2.1 < p.1.1 := by
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_diagCells, mem_boardDiag,
      Finset.mem_filter, FerrersBoard.mem_cells]
    constructor
    · rintro ⟨i, ⟨hi1, _⟩, hdiag, habB⟩
      exact ⟨habB, by omega⟩
    · rintro ⟨habB, hlt⟩
      have ha := a.2; have hb := b.2
      exact ⟨m + a.1 - b.1, ⟨by omega, by omega⟩, by omega, habB⟩
  simpa only [diagCard_def, ← Finset.card_biUnion hdisj] using congrArg Finset.card hbi

/-- Equivalence between vanishing of all subdiagonal counts `diagCard B i = 0` for
`m + 1 ≤ i ≤ m + n - 1` and the column-height bound `∀ j : Fin m, B.colHeight j ≤ j.1 + 1`. -/
theorem diagCard_eq_zero_gt_col_iff_colHeight_le (B : FerrersBoard n m) :
    (∀ i ∈ Finset.Icc (m + 1) (m + n - 1), diagCard B i = 0) ↔
      ∀ j : Fin m, B.colHeight j ≤ j.1 + 1 := by
  rw [← Finset.sum_eq_zero_iff, sum_diagCard_gt_col_eq_card_subdiag B, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hemp j
    by_contra hgt
    have hc_le : B.colHeight j ≤ n := B.colHeight_le j
    let a : Fin n := ⟨j.1 + 1, by omega⟩
    have haB : (a, j) ∈ B := FerrersBoard.mem_iff_lt_colHeight.mpr (by dsimp [a]; omega)
    exact hemp (a, j) (Finset.mem_filter.mpr ⟨FerrersBoard.mem_cells.mpr haB, Nat.lt_succ_self j.1⟩)
  · intro hcol ⟨a, b⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpB, hlt⟩
    have hab : a.1 < B.colHeight b :=
      FerrersBoard.mem_iff_lt_colHeight.mp (FerrersBoard.mem_cells.mp hpB)
    have hcb : B.colHeight b ≤ b.1 + 1 := hcol b
    dsimp only at hlt
    omega

end RankTwoHelpers

section RankTwoCharacterization

private theorem Icc_one_col_union_gt_col {n m : ℕ} (hn : 1 ≤ n) :
    Finset.Icc 1 m ∪ Finset.Icc (m + 1) (m + n - 1) = Finset.Icc 1 (m + n - 1) := by
  ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private theorem disjoint_Icc_one_col_gt_col (n m : ℕ) :
    Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (m + n - 1)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [Finset.mem_Icc] at hx1 hx2
  omega

/-- Diagonal characterization of MDS-constructibility at `d = 2`: for a proper `n × m` Ferrers
board `B` with `2 ≤ n` and `n ≤ m`, `IsMDSConstructible B 2` holds if and only if
`diagCard B i = 0` for every diagonal `i` with `m + 1 ≤ i ≤ m + n - 1`. -/
theorem isMDSConstructible_two_iff_diagCard_eq_zero {n m : ℕ} (B : FerrersBoard n m) [B.IsProper]
    (hn : 2 ≤ n) (hmn : n ≤ m) :
    IsMDSConstructible B 2 ↔ ∀ i ∈ Finset.Icc (m + 1) (m + n - 1), diagCard B i = 0 := by
  rw [isMDSConstructible_iff, ← etzionSilbersteinBound_eq_sum_Icc_col_iff_all B hmn le_rfl,
    and_iff_right (by omega : 1 ≤ 2), and_iff_right (le_min hn (hn.trans hmn)),
    etzionSilbersteinBound_two_of_le B hmn]
  have hsum_part :
      (∑ i ∈ Finset.Icc 1 m, diagCard B i) +
        (∑ i ∈ Finset.Icc (m + 1) (m + n - 1), diagCard B i) = B.cells.card := by
    rw [← Finset.sum_union (disjoint_Icc_one_col_gt_col n m),
      Icc_one_col_union_gt_col (by omega), sum_diagCard_eq_card_cells B]
  have hsum_sub :
      (∑ i ∈ Finset.Icc 1 m, (diagCard B i - 1)) + m = ∑ i ∈ Finset.Icc 1 m, diagCard B i := by
    have hm_card : m = ∑ _i ∈ Finset.Icc 1 m, 1 := by simp [Finset.sum_const, Nat.card_Icc]
    conv_lhs => rhs; rw [hm_card]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, him⟩
    have hpos := diagCard_pos_of_le_col B hi1 him
    omega
  rw [← Finset.sum_eq_zero_iff]
  change B.cells.card - m = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - 1) ↔
    ∑ i ∈ Finset.Icc (m + 1) (m + n - 1), diagCard B i = 0
  omega

/-- Column-height characterization of MDS-constructibility at `d = 2`: for a proper `n × m`
Ferrers board `B` with `2 ≤ n` and `n ≤ m`, `IsMDSConstructible B 2` holds if and only if
`B.colHeight j ≤ j.1 + 1` for every column `j : Fin m`. -/
theorem isMDSConstructible_two_iff_colHeight_le {n m : ℕ} (B : FerrersBoard n m) [B.IsProper]
    (hn : 2 ≤ n) (hmn : n ≤ m) :
    IsMDSConstructible B 2 ↔ ∀ j : Fin m, B.colHeight j ≤ j.1 + 1 :=
  (isMDSConstructible_two_iff_diagCard_eq_zero B hn hmn).trans
    (diagCard_eq_zero_gt_col_iff_colHeight_le B)

/-- Generalized Dyck path characterization of MDS-constructibility at `d = 2`: for a proper
`n × m` Ferrers board `B` with `2 ≤ n` and `n ≤ m`, `IsMDSConstructible B 2` holds if and only if
its boundary path `boardToGridPath B` belongs to `generalizedDyckPaths n m`. -/
theorem isMDSConstructible_two_iff_mem_generalizedDyckPaths {n m : ℕ} (B : FerrersBoard n m)
    [B.IsProper] (hn : 2 ≤ n) (hmn : n ≤ m) :
    IsMDSConstructible B 2 ↔ boardToGridPath B ∈ generalizedDyckPaths n m := by
  rw [isMDSConstructible_two_iff_colHeight_le B hn hmn,
    boardToGridPath_mem_generalizedDyckPaths_iff (by omega) hmn]

end RankTwoCharacterization

/-! ### Enumeration of MDS-constructible pairs at `d = 2` -/

section CountRankTwo

private theorem card_filter_mdsConstructible_two_eq {n m : ℕ} (hn : 2 ≤ n) (hmn : n ≤ m) :
    (Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 2).card =
      ((properFerrersBoards n m).filter fun B ↦ ∀ j : Fin m, B.colHeight j ≤ j.1 + 1).card := by
  refine Finset.card_bij (fun F _ ↦ F.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro F hF
    have := F.2
    have hmds := (Finset.mem_filter.mp hF).2
    exact Finset.mem_filter.mpr ⟨mem_properFerrersBoards_iff_isProper.mpr F.2,
      (isMDSConstructible_two_iff_colHeight_le F.1 hn hmn).mp hmds⟩
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hprop, hcol⟩
    have hB' : B.IsProper := mem_properFerrersBoards_iff_isProper.mp hprop
    exact ⟨⟨B, hB'⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isMDSConstructible_two_iff_colHeight_le B hn hmn).mpr hcol⟩, rfl⟩

/-- For `2 ≤ n` and `n ≤ m`, the number of `n × m` Ferrers diagrams `F` for which `(F, 2)` is
MDS-constructible is `(m + 1 - n) * (m + n - 2).choose (n - 1) / m`. -/
theorem card_mdsConstructible_two {n m : ℕ} (hn : 2 ≤ n) (hmn : n ≤ m) :
    (Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 2).card =
      (m + 1 - n) * (m + n - 2).choose (n - 1) / m := by
  rw [card_filter_mdsConstructible_two_eq hn hmn,
    card_properFerrersBoards_filter_colHeight_le (by omega) hmn]

/-- Division-free multiplicative form of the count of `n × m` Ferrers diagrams MDS-constructible at
`d = 2` for `2 ≤ n` and `n ≤ m`. -/
theorem mul_card_mdsConstructible_two {n m : ℕ} (hn : 2 ≤ n) (hmn : n ≤ m) :
    m * (Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 2).card =
      (m + 1 - n) * (m + n - 2).choose (n - 1) := by
  rw [card_mdsConstructible_two hn hmn]
  exact Nat.mul_div_cancel' (dvd_mul_choose_generalizedDyckPaths (by omega) hmn)

/-- Exact `ℚ`-valued formula for the number of `n × m` Ferrers diagrams MDS-constructible at
`d = 2` for `2 ≤ n` and `n ≤ m`: `(((m : ℚ) - n + 1) / m) * (m + n - 2).choose (n - 1)`. -/
theorem card_mdsConstructible_two_rat {n m : ℕ} (hn : 2 ≤ n) (hmn : n ≤ m) :
    ((Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 2).card : ℚ) =
      (((m : ℚ) - n + 1) / m) * ((m + n - 2).choose (n - 1) : ℚ) := by
  have hmul :
      (m : ℚ) *
        ((Finset.univ.filter fun F : FerrersDiagram n m ↦ IsMDSConstructible F.1 2).card : ℚ) =
        ((m + 1 - n : ℕ) : ℚ) * ((m + n - 2).choose (n - 1) : ℚ) := by
    exact_mod_cast mul_card_mdsConstructible_two hn hmn
  have hsub : ((m + 1 - n : ℕ) : ℚ) = (m : ℚ) - n + 1 := by
    rw [Nat.cast_sub (by omega : n ≤ m + 1), Nat.cast_add, Nat.cast_one]
    ring
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsub] at hmul
  rw [div_mul_eq_mul_div, eq_div_iff hm0]
  linarith

/-- For `2 ≤ n`, the number of square `n × n` Ferrers diagrams `F` for which `(F, 2)` is
MDS-constructible equals the `(n - 1)`-th Catalan number `catalan (n - 1)`. -/
theorem card_mdsConstructible_two_square {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun F : FerrersDiagram n n ↦ IsMDSConstructible F.1 2).card =
      catalan (n - 1) := by
  rw [card_filter_mdsConstructible_two_eq hn le_rfl,
    card_properFerrersBoards_filter_colHeight_le_diag (by omega)]

end CountRankTwo

end Papers.arxiv_2209_05114
