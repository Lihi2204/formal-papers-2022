module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.TreeLikeTableauDefs

import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Tree-Like Tableaux and Boundary-Path Coordinates

This module formalizes the semi-perimeter identity relating the shape dimensions of a tree-like
tableau to its size, the `Fintype` instance on `TreeLikeTableau n`, the boundary-path coordinate
system (`rowPos` and `colPos`), and concrete examples inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.TreeLikeTableau.size_pos`, `numRows_pos`, `numCols_pos`,
  `mem_shape_fst_lt`, `mem_shape_snd_lt`, `rowLen_pos`, `colLen_pos`, `exists_point_in_row`,
  `exists_point_in_col`: shape bounds for tree-like tableaux.
- `Papers.arxiv_2210_11117.TreeLikeTableau.numRows_add_numCols`: the semi-perimeter identity
  `T.numRows + T.numCols = n + 1`.
- `Papers.arxiv_2210_11117.TreeLikeTableau.instFinite`, `instFintype`: finiteness of
  `TreeLikeTableau n`.
- `Papers.arxiv_2210_11117.TreeLikeTableau.rowPos`, `colPos`,
  `mem_shape_iff_rowPos_add_colPos_lt`, `isCorner_iff_rowPos_add_colPos_eq`,
  `rowPos_rev_disjoint_colPos`, `exists_rowPos_rev_or_colPos`: boundary-path coordinates and their
  incidence and partition properties.
- `Papers.arxiv_2210_11117.TreeLikeTableau.one`, `sizeThreeNoCorners`: concrete examples with
  `@[simp]` `_shape` and `_points` API lemmas.

## Source correspondence

- Semi-perimeter identity and boundary-path coordinate characterization of cells and corners for
  the inverse of Theorem 4.15: Daniel Chen and Sebastian Ohlig, *Associated Permutations of
  Complete Non-Ambiguous Trees*, `arXiv:2210.11117v2`, Section 4.1.2.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace TreeLikeTableau

section Basic

variable {n : ℕ}

/-- The size `n` of any tree-like tableau is positive. -/
theorem size_pos (T : TreeLikeTableau n) : 0 < n := by
  have hpos : 0 < T.points.card := Finset.card_pos.mpr ⟨(0, 0), T.root_mem⟩
  have hcard := T.card_points
  omega

/-- Every tree-like tableau has at least one row. -/
theorem numRows_pos (T : TreeLikeTableau n) : 0 < T.numRows := by
  rw [numRows_def, ← YoungDiagram.mem_iff_lt_colLen]
  exact T.points_subset (0, 0) T.root_mem

/-- Every tree-like tableau has at least one column. -/
theorem numCols_pos (T : TreeLikeTableau n) : 0 < T.numCols := by
  rw [numCols_def, ← YoungDiagram.mem_iff_lt_rowLen]
  exact T.points_subset (0, 0) T.root_mem

/-- The row coordinate of any cell in `T.shape` is strictly less than `T.numRows`. -/
theorem mem_shape_fst_lt (T : TreeLikeTableau n) {c : ℕ × ℕ} (hc : c ∈ T.shape) :
    c.1 < T.numRows := by
  rw [numRows_def, ← YoungDiagram.mem_iff_lt_colLen]
  exact T.shape.up_left_mem le_rfl (Nat.zero_le c.2) hc

/-- The column coordinate of any cell in `T.shape` is strictly less than `T.numCols`. -/
theorem mem_shape_snd_lt (T : TreeLikeTableau n) {c : ℕ × ℕ} (hc : c ∈ T.shape) :
    c.2 < T.numCols := by
  rw [numCols_def, ← YoungDiagram.mem_iff_lt_rowLen]
  exact T.shape.up_left_mem (Nat.zero_le c.1) le_rfl hc

/-- Every row `i < T.numRows` of `T.shape` has positive length. -/
theorem rowLen_pos (T : TreeLikeTableau n) {i : ℕ} (hi : i < T.numRows) :
    0 < T.shape.rowLen i := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_colLen, ← T.numRows_def]
  exact hi

/-- Every column `j < T.numCols` of `T.shape` has positive length. -/
theorem colLen_pos (T : TreeLikeTableau n) {j : ℕ} (hj : j < T.numCols) :
    0 < T.shape.colLen j := by
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, ← T.numCols_def]
  exact hj

/-- Every row `i < T.numRows` of `T` contains at least one pointed cell. -/
theorem exists_point_in_row (T : TreeLikeTableau n) {i : ℕ} (hi : i < T.numRows) :
    ∃ p ∈ T.points, p.1 = i := by
  have hc : (i, 0) ∈ T.shape := YoungDiagram.mem_iff_lt_colLen.mpr (numRows_def T ▸ hi)
  exact T.row_minimal (i, 0) hc

/-- Every column `j < T.numCols` of `T` contains at least one pointed cell. -/
theorem exists_point_in_col (T : TreeLikeTableau n) {j : ℕ} (hj : j < T.numCols) :
    ∃ p ∈ T.points, p.2 = j := by
  have hc : (0, j) ∈ T.shape := YoungDiagram.mem_iff_lt_rowLen.mpr (numCols_def T ▸ hj)
  exact T.col_minimal (0, j) hc

end Basic

section SemiPerimeter

variable {n : ℕ}

private theorem hasLeft_of_not_leftmost (T : TreeLikeTableau n) {p : ℕ × ℕ}
    (hp : p ∈ T.points) (h : ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2) :
    p ≠ (0, 0) ∧ ¬ ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1 := by
  obtain ⟨r, hr, hr1, hr2⟩ := h
  have hne : p ≠ (0, 0) := by
    intro hp0
    rw [hp0] at hr2
    exact Nat.not_lt_zero _ hr2
  refine ⟨hne, ?_⟩
  rcases T.nonAmbiguous p hp hne with ⟨_, hno⟩ | ⟨_, hno⟩
  · exact hno
  · exact absurd ⟨r, hr, hr1, hr2⟩ hno

private theorem hasUp_of_not_topmost (T : TreeLikeTableau n) {p : ℕ × ℕ}
    (hp : p ∈ T.points) (h : ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1) :
    p ≠ (0, 0) ∧ ¬ ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2 := by
  obtain ⟨r, hr, hr2, hr1⟩ := h
  have hne : p ≠ (0, 0) := by
    intro hp0
    rw [hp0] at hr1
    exact Nat.not_lt_zero _ hr1
  refine ⟨hne, ?_⟩
  rcases T.nonAmbiguous p hp hne with ⟨_, hno⟩ | ⟨_, hno⟩
  · exact absurd ⟨r, hr, hr2, hr1⟩ hno
  · exact hno

/-- The semi-perimeter identity for a tree-like tableau of size `n`: the sum of the number of rows
and the number of columns equals `n + 1`. -/
theorem numRows_add_numCols (T : TreeLikeTableau n) : T.numRows + T.numCols = n + 1 := by
  classical
  let nonRoot := T.points.erase (0, 0)
  let upPts := nonRoot.filter (fun p ↦ ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1)
  let leftPts := nonRoot.filter (fun p ↦ ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2)
  have hdisj : Disjoint upPts leftPts := by
    rw [Finset.disjoint_filter]
    intro p hp hup hleft
    have hp' := Finset.mem_of_mem_erase hp
    exact (hasLeft_of_not_leftmost T hp' hleft).2 hup
  have hunion : upPts ∪ leftPts = nonRoot := by
    ext p
    simp only [upPts, leftPts, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hne : p ≠ (0, 0) := (Finset.mem_erase.mp hp).1
      have hp' : p ∈ T.points := Finset.mem_of_mem_erase hp
      rcases T.nonAmbiguous p hp' hne with ⟨hleft, _⟩ | ⟨hup, _⟩
      · exact Or.inr ⟨hp, hleft⟩
      · exact Or.inl ⟨hp, hup⟩
  have hup_card : upPts.card = T.numRows - 1 := by
    have hrange_card : (Finset.Ico 1 T.numRows).card = T.numRows - 1 := by
      simp [Nat.card_Ico]
    rw [← hrange_card]
    refine Finset.card_bij'
      (fun p _ ↦ p.1)
      (fun i hi ↦
        have hi' : i < T.numRows := (Finset.mem_Ico.mp hi).2
        have hne : (T.points.filter (fun p ↦ p.1 = i)).Nonempty := by
          obtain ⟨p, hp, hp1⟩ := T.exists_point_in_row hi'
          exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
        (Finset.exists_min_image _ Prod.snd hne).choose)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [upPts, nonRoot, Finset.mem_filter, Finset.mem_erase] at hp
      obtain ⟨⟨hne, hpT⟩, ⟨r, hr, hr2, hr1⟩⟩ := hp
      rw [Finset.mem_Ico]
      refine ⟨?_, T.mem_shape_fst_lt (T.points_subset p hpT)⟩
      omega
    · intro i hi
      have h1i : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hi' : i < T.numRows := (Finset.mem_Ico.mp hi).2
      have hne : (T.points.filter (fun p ↦ p.1 = i)).Nonempty := by
        obtain ⟨p, hp, hp1⟩ := T.exists_point_in_row hi'
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.1 = i)) Prod.snd hne).choose_spec
      set p :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.1 = i)) Prod.snd hne).choose
      have hpT : p ∈ T.points := (Finset.mem_filter.mp hspec.1).1
      have hp1 : p.1 = i := (Finset.mem_filter.mp hspec.1).2
      have hpne : p ≠ (0, 0) := by
        intro h0
        rw [h0] at hp1
        omega
      have hnoleft : ¬ ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2 := by
        rintro ⟨r, hrT, hr1, hr2⟩
        have hle := hspec.2 r (Finset.mem_filter.mpr ⟨hrT, hr1.trans hp1⟩)
        omega
      have hup : ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1 := by
        rcases T.nonAmbiguous p hpT hpne with ⟨hleft, _⟩ | ⟨hup, _⟩
        · exact absurd hleft hnoleft
        · exact hup
      simp only [upPts, nonRoot, Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hpne, hpT⟩, hup⟩
    · intro p hp
      simp only [upPts, nonRoot, Finset.mem_filter, Finset.mem_erase] at hp
      obtain ⟨⟨hne, hpT⟩, hup⟩ := hp
      have hi' : p.1 < T.numRows := T.mem_shape_fst_lt (T.points_subset p hpT)
      have hne_row : (T.points.filter (fun q ↦ q.1 = p.1)).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨hpT, rfl⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun q ↦ q.1 = p.1)) Prod.snd hne_row).choose_spec
      set q :=
        (Finset.exists_min_image (T.points.filter (fun q ↦ q.1 = p.1)) Prod.snd hne_row).choose
      have hqT : q ∈ T.points := (Finset.mem_filter.mp hspec.1).1
      have hq1 : q.1 = p.1 := (Finset.mem_filter.mp hspec.1).2
      have hqle : q.2 ≤ p.2 := hspec.2 p (Finset.mem_filter.mpr ⟨hpT, rfl⟩)
      have hnoleft : ¬ ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2 :=
        (hasUp_of_not_topmost T hpT hup).2
      have hq2 : q.2 = p.2 := by
        rcases hqle.eq_or_lt with h | h
        · exact h
        · exact absurd ⟨q, hqT, hq1, h⟩ hnoleft
      exact Prod.ext hq1 hq2
    · intro i hi
      have hi' : i < T.numRows := (Finset.mem_Ico.mp hi).2
      have hne : (T.points.filter (fun p ↦ p.1 = i)).Nonempty := by
        obtain ⟨p, hp, hp1⟩ := T.exists_point_in_row hi'
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.1 = i)) Prod.snd hne).choose_spec
      exact (Finset.mem_filter.mp hspec.1).2
  have hleft_card : leftPts.card = T.numCols - 1 := by
    have hrange_card : (Finset.Ico 1 T.numCols).card = T.numCols - 1 := by
      simp [Nat.card_Ico]
    rw [← hrange_card]
    refine Finset.card_bij'
      (fun p _ ↦ p.2)
      (fun j hj ↦
        have hj' : j < T.numCols := (Finset.mem_Ico.mp hj).2
        have hne : (T.points.filter (fun p ↦ p.2 = j)).Nonempty := by
          obtain ⟨p, hp, hp2⟩ := T.exists_point_in_col hj'
          exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
        (Finset.exists_min_image _ Prod.fst hne).choose)
      ?_ ?_ ?_ ?_
    · intro p hp
      simp only [leftPts, nonRoot, Finset.mem_filter, Finset.mem_erase] at hp
      obtain ⟨⟨hne, hpT⟩, ⟨r, hr, hr1, hr2⟩⟩ := hp
      rw [Finset.mem_Ico]
      refine ⟨?_, T.mem_shape_snd_lt (T.points_subset p hpT)⟩
      omega
    · intro j hj
      have h1j : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj' : j < T.numCols := (Finset.mem_Ico.mp hj).2
      have hne : (T.points.filter (fun p ↦ p.2 = j)).Nonempty := by
        obtain ⟨p, hp, hp2⟩ := T.exists_point_in_col hj'
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.2 = j)) Prod.fst hne).choose_spec
      set p :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.2 = j)) Prod.fst hne).choose
      have hpT : p ∈ T.points := (Finset.mem_filter.mp hspec.1).1
      have hp2 : p.2 = j := (Finset.mem_filter.mp hspec.1).2
      have hpne : p ≠ (0, 0) := by
        intro h0
        rw [h0] at hp2
        omega
      have hnoup : ¬ ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1 := by
        rintro ⟨r, hrT, hr2, hr1⟩
        have hle := hspec.2 r (Finset.mem_filter.mpr ⟨hrT, hr2.trans hp2⟩)
        omega
      have hleft : ∃ r ∈ T.points, r.1 = p.1 ∧ r.2 < p.2 := by
        rcases T.nonAmbiguous p hpT hpne with ⟨hleft, _⟩ | ⟨hup, _⟩
        · exact hleft
        · exact absurd hup hnoup
      simp only [leftPts, nonRoot, Finset.mem_filter, Finset.mem_erase]
      exact ⟨⟨hpne, hpT⟩, hleft⟩
    · intro p hp
      simp only [leftPts, nonRoot, Finset.mem_filter, Finset.mem_erase] at hp
      obtain ⟨⟨hne, hpT⟩, hleft⟩ := hp
      have hne_col : (T.points.filter (fun q ↦ q.2 = p.2)).Nonempty :=
        ⟨p, Finset.mem_filter.mpr ⟨hpT, rfl⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun q ↦ q.2 = p.2)) Prod.fst hne_col).choose_spec
      set q :=
        (Finset.exists_min_image (T.points.filter (fun q ↦ q.2 = p.2)) Prod.fst hne_col).choose
      have hqT : q ∈ T.points := (Finset.mem_filter.mp hspec.1).1
      have hq2 : q.2 = p.2 := (Finset.mem_filter.mp hspec.1).2
      have hqle : q.1 ≤ p.1 := hspec.2 p (Finset.mem_filter.mpr ⟨hpT, rfl⟩)
      have hnoup : ¬ ∃ r ∈ T.points, r.2 = p.2 ∧ r.1 < p.1 :=
        (hasLeft_of_not_leftmost T hpT hleft).2
      have hq1 : q.1 = p.1 := by
        rcases hqle.eq_or_lt with h | h
        · exact h
        · exact absurd ⟨q, hqT, hq2, h⟩ hnoup
      exact Prod.ext hq1 hq2
    · intro j hj
      have hj' : j < T.numCols := (Finset.mem_Ico.mp hj).2
      have hne : (T.points.filter (fun p ↦ p.2 = j)).Nonempty := by
        obtain ⟨p, hp, hp2⟩ := T.exists_point_in_col hj'
        exact ⟨p, Finset.mem_filter.mpr ⟨hp, hp2⟩⟩
      let hspec :=
        (Finset.exists_min_image (T.points.filter (fun p ↦ p.2 = j)) Prod.fst hne).choose_spec
      exact (Finset.mem_filter.mp hspec.1).2
  have hnonRoot_card : nonRoot.card = n - 1 := by
    rw [Finset.card_erase_of_mem T.root_mem, T.card_points]
  have hsum : upPts.card + leftPts.card = nonRoot.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hR := T.numRows_pos
  have hC := T.numCols_pos
  have hn := T.size_pos
  omega

/-- Every cell of `T.shape` lies inside the bounding box `Finset.range n ×ˢ Finset.range n`. -/
private theorem cells_subset_box (T : TreeLikeTableau n) :
    T.shape.cells ⊆ Finset.range n ×ˢ Finset.range n := by
  intro c hc
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  have h1 := T.mem_shape_fst_lt hc
  have h2 := T.mem_shape_snd_lt hc
  have hR := T.numRows_pos
  have hC := T.numCols_pos
  have hsp := T.numRows_add_numCols
  omega

/-- The type of tree-like tableaux of a fixed size `n` is finite. -/
instance instFinite : Finite (TreeLikeTableau n) := by
  classical
  let box : Finset (ℕ × ℕ) := Finset.range n ×ˢ Finset.range n
  let f : TreeLikeTableau n → box.powerset × box.powerset :=
    fun T ↦
      (⟨T.shape.cells, Finset.mem_powerset.mpr (cells_subset_box T)⟩,
       ⟨T.points, Finset.mem_powerset.mpr (fun p hp ↦ cells_subset_box T (T.points_subset p hp))⟩)
  exact Finite.of_injective f fun T₁ T₂ h ↦
    TreeLikeTableau.ext
      (YoungDiagram.ext (congrArg (fun x ↦ x.1.1) h))
      (congrArg (fun x ↦ x.2.1) h)

/-- The set of tree-like tableaux of a fixed size `n` has a `Fintype` instance. -/
noncomputable instance instFintype {n : ℕ} : Fintype (TreeLikeTableau n) :=
  Fintype.ofFinite (TreeLikeTableau n)

end SemiPerimeter

section BoundaryPath

variable {n : ℕ}

private theorem rowLen_le_numCols (T : TreeLikeTableau n) (i : ℕ) :
    T.shape.rowLen i ≤ T.numCols := by
  rw [numCols_def]
  exact T.shape.rowLen_anti 0 i (Nat.zero_le i)

private theorem colLen_le_numRows (T : TreeLikeTableau n) (j : ℕ) :
    T.shape.colLen j ≤ T.numRows := by
  rw [numRows_def]
  exact T.shape.colLen_anti 0 j (Nat.zero_le j)

/-- The boundary-path row coordinate `rowPos T i = i + numCols - rowLen i` in `Fin (n + 1)`. -/
def rowPos (T : TreeLikeTableau n) (i : Fin T.numRows) : Fin (n + 1) :=
  ⟨i.val + T.numCols - T.shape.rowLen i.val, by
    have hpos := T.rowLen_pos i.isLt
    have hsp := T.numRows_add_numCols
    omega⟩

theorem rowPos_val (T : TreeLikeTableau n) (i : Fin T.numRows) :
    (T.rowPos i).val = i.val + T.numCols - T.shape.rowLen i.val := by
  let _ := T.shape; rw [rowPos]

/-- The boundary-path column coordinate `colPos T j = j + numRows - colLen j` in `Fin (n + 1)`. -/
def colPos (T : TreeLikeTableau n) (j : Fin T.numCols) : Fin (n + 1) :=
  ⟨j.val + T.numRows - T.shape.colLen j.val, by
    have hpos := T.colLen_pos j.isLt
    have hsp := T.numRows_add_numCols
    omega⟩

theorem colPos_val (T : TreeLikeTableau n) (j : Fin T.numCols) :
    (T.colPos j).val = j.val + T.numRows - T.shape.colLen j.val := by
  let _ := T.shape; rw [colPos]

/-- The boundary-path row coordinates `T.rowPos` are strictly increasing. -/
theorem rowPos_strictMono (T : TreeLikeTableau n) : StrictMono T.rowPos := by
  intro i₁ i₂ h
  rw [Fin.lt_def, rowPos_val, rowPos_val]
  have hanti : T.shape.rowLen i₂.val ≤ T.shape.rowLen i₁.val :=
    T.shape.rowLen_anti i₁.val i₂.val (le_of_lt h)
  have hle1 : T.shape.rowLen i₁.val ≤ T.numCols := rowLen_le_numCols T i₁.val
  have hle2 : T.shape.rowLen i₂.val ≤ T.numCols := rowLen_le_numCols T i₂.val
  have hlt : i₁.val < i₂.val := h
  omega

/-- The boundary-path column coordinates `T.colPos` are strictly increasing. -/
theorem colPos_strictMono (T : TreeLikeTableau n) : StrictMono T.colPos := by
  intro j₁ j₂ h
  rw [Fin.lt_def, colPos_val, colPos_val]
  have hanti : T.shape.colLen j₂.val ≤ T.shape.colLen j₁.val :=
    T.shape.colLen_anti j₁.val j₂.val (le_of_lt h)
  have hle1 : T.shape.colLen j₁.val ≤ T.numRows := colLen_le_numRows T j₁.val
  have hle2 : T.shape.colLen j₂.val ≤ T.numRows := colLen_le_numRows T j₂.val
  have hlt : j₁.val < j₂.val := h
  omega

@[simp]
theorem rowPos_zero (T : TreeLikeTableau n) :
    (T.rowPos ⟨0, T.numRows_pos⟩).val = 0 := by
  rw [T.rowPos_val, T.numCols_def]
  simp

@[simp]
theorem colPos_zero (T : TreeLikeTableau n) :
    (T.colPos ⟨0, T.numCols_pos⟩).val = 0 := by
  rw [T.colPos_val, T.numRows_def]
  simp

/-- Every boundary-path row coordinate is strictly less than `n`. -/
theorem rowPos_lt_n (T : TreeLikeTableau n) (i : Fin T.numRows) : (T.rowPos i).val < n := by
  rw [rowPos_val]
  have hpos := T.rowLen_pos i.isLt
  have hsp := T.numRows_add_numCols
  have hi := i.isLt
  have hn := T.size_pos
  omega

/-- Every boundary-path column coordinate is strictly less than `n`. -/
theorem colPos_lt_n (T : TreeLikeTableau n) (j : Fin T.numCols) : (T.colPos j).val < n := by
  rw [colPos_val]
  have hpos := T.colLen_pos j.isLt
  have hsp := T.numRows_add_numCols
  have hj := j.isLt
  have hn := T.size_pos
  omega

/-- A cell `(i, j)` belongs to `T.shape` if and only if `rowPos T i + colPos T j < n`. -/
theorem mem_shape_iff_rowPos_add_colPos_lt (T : TreeLikeTableau n)
    (i : Fin T.numRows) (j : Fin T.numCols) :
    (i.val, j.val) ∈ T.shape ↔ (T.rowPos i).val + (T.colPos j).val < n := by
  rw [rowPos_val, colPos_val]
  have hleR : T.shape.rowLen i.val ≤ T.numCols := rowLen_le_numCols T i.val
  have hleC : T.shape.colLen j.val ≤ T.numRows := colLen_le_numRows T j.val
  have hsp := T.numRows_add_numCols
  constructor
  · intro hij
    have h1 : j.val < T.shape.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have h2 : i.val < T.shape.colLen j.val := YoungDiagram.mem_iff_lt_colLen.mp hij
    omega
  · intro hlt
    by_contra hnot
    have h1 : T.shape.rowLen i.val ≤ j.val := by
      have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot
      omega
    have h2 : T.shape.colLen j.val ≤ i.val := by
      have := mt YoungDiagram.mem_iff_lt_colLen.mpr hnot
      omega
    omega

/-- A cell `(i, j)` does not belong to `T.shape` if and only if `n < rowPos T i + colPos T j`. -/
theorem not_mem_shape_iff_rowPos_add_colPos_gt (T : TreeLikeTableau n)
    (i : Fin T.numRows) (j : Fin T.numCols) :
    (i.val, j.val) ∉ T.shape ↔ n < (T.rowPos i).val + (T.colPos j).val := by
  rw [rowPos_val, colPos_val]
  have hleR : T.shape.rowLen i.val ≤ T.numCols := rowLen_le_numCols T i.val
  have hleC : T.shape.colLen j.val ≤ T.numRows := colLen_le_numRows T j.val
  have hsp := T.numRows_add_numCols
  constructor
  · intro hnot
    have h1 : T.shape.rowLen i.val ≤ j.val := by
      have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnot
      omega
    have h2 : T.shape.colLen j.val ≤ i.val := by
      have := mt YoungDiagram.mem_iff_lt_colLen.mpr hnot
      omega
    omega
  · intro hgt hij
    have h1 : j.val < T.shape.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have h2 : i.val < T.shape.colLen j.val := YoungDiagram.mem_iff_lt_colLen.mp hij
    omega

/-- The sum `rowPos T i + colPos T j` is never equal to `n`. -/
theorem rowPos_add_colPos_ne (T : TreeLikeTableau n)
    (i : Fin T.numRows) (j : Fin T.numCols) :
    (T.rowPos i).val + (T.colPos j).val ≠ n := by
  by_cases hij : (i.val, j.val) ∈ T.shape
  · exact ne_of_lt ((T.mem_shape_iff_rowPos_add_colPos_lt i j).mp hij)
  · exact ne_of_gt ((T.not_mem_shape_iff_rowPos_add_colPos_gt i j).mp hij)

/-- A cell `(i, j)` is a corner of `T` if and only if `rowPos T i + colPos T j + 1 = n`. -/
theorem isCorner_iff_rowPos_add_colPos_eq (T : TreeLikeTableau n)
    (i : Fin T.numRows) (j : Fin T.numCols) :
    T.IsCorner (i.val, j.val) ↔ (T.rowPos i).val + (T.colPos j).val + 1 = n := by
  rw [isCorner_def]
  dsimp only
  have hleR : T.shape.rowLen i.val ≤ T.numCols := rowLen_le_numCols T i.val
  have hleC : T.shape.colLen j.val ≤ T.numRows := colLen_le_numRows T j.val
  have hsp := T.numRows_add_numCols
  constructor
  · rintro ⟨hij, hbelow, hright⟩
    rw [rowPos_val, colPos_val]
    have h1 : j.val < T.shape.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have h2 : i.val < T.shape.colLen j.val := YoungDiagram.mem_iff_lt_colLen.mp hij
    have h3 : T.shape.colLen j.val ≤ i.val + 1 := by
      have := mt YoungDiagram.mem_iff_lt_colLen.mpr hbelow
      omega
    have h4 : T.shape.rowLen i.val ≤ j.val + 1 := by
      have := mt YoungDiagram.mem_iff_lt_rowLen.mpr hright
      omega
    omega
  · intro heq
    have hij : (i.val, j.val) ∈ T.shape := by
      rw [T.mem_shape_iff_rowPos_add_colPos_lt i j]
      omega
    rw [rowPos_val, colPos_val] at heq
    have h1 : j.val < T.shape.rowLen i.val := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have h2 : i.val < T.shape.colLen j.val := YoungDiagram.mem_iff_lt_colLen.mp hij
    have hbelow : (i.val + 1, j.val) ∉ T.shape := by
      rw [YoungDiagram.mem_iff_lt_colLen]
      omega
    have hright : (i.val, j.val + 1) ∉ T.shape := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    exact ⟨hij, hbelow, hright⟩

/-- The reversed row boundary coordinates and column boundary coordinates are disjoint in
`Fin (n + 1)`. -/
theorem rowPos_rev_disjoint_colPos (T : TreeLikeTableau n) :
    ∀ (i : Fin T.numRows) (j : Fin T.numCols), (T.rowPos i).rev ≠ T.colPos j := by
  intro i j h
  have hv : ((T.rowPos i).rev).val = (T.colPos j).val := congrArg Fin.val h
  rw [Fin.val_rev] at hv
  have hlt : (T.rowPos i).val < n + 1 := (T.rowPos i).isLt
  have hne := T.rowPos_add_colPos_ne i j
  omega

/-- Every element of `Fin (n + 1)` is either a reversed row boundary coordinate or a column
boundary coordinate. -/
theorem exists_rowPos_rev_or_colPos (T : TreeLikeTableau n) (s : Fin (n + 1)) :
    (∃ i : Fin T.numRows, (T.rowPos i).rev = s) ∨ (∃ j : Fin T.numCols, T.colPos j = s) := by
  classical
  let R : Finset (Fin (n + 1)) := Finset.univ.image (fun i : Fin T.numRows ↦ (T.rowPos i).rev)
  let C : Finset (Fin (n + 1)) := Finset.univ.image T.colPos
  have hdisj : Disjoint R C := by
    rw [Finset.disjoint_left]
    intro x hxR hxC
    rcases Finset.mem_image.mp hxR with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxC with ⟨j, _, hj⟩
    exact T.rowPos_rev_disjoint_colPos i j hj.symm
  have hR_card : R.card = T.numRows := by
    have hinj : Function.Injective (fun i : Fin T.numRows ↦ (T.rowPos i).rev) :=
      Fin.rev_injective.comp T.rowPos_strictMono.injective
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hC_card : C.card = T.numCols := by
    rw [Finset.card_image_of_injective _ T.colPos_strictMono.injective]
    simp
  have hunion_card : (R ∪ C).card = (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_union_of_disjoint hdisj, hR_card, hC_card, T.numRows_add_numCols]
    simp
  have hunion_eq : R ∪ C = Finset.univ :=
    Finset.eq_univ_of_card _ hunion_card
  have hs : s ∈ R ∪ C := by
    rw [hunion_eq]
    exact Finset.mem_univ s
  rcases Finset.mem_union.mp hs with hsR | hsC
  · rcases Finset.mem_image.mp hsR with ⟨i, _, hi⟩
    exact Or.inl ⟨i, hi⟩
  · rcases Finset.mem_image.mp hsC with ⟨j, _, hj⟩
    exact Or.inr ⟨j, hj⟩

end BoundaryPath

section Examples

/-- The unique tree-like tableau of size `1`, consisting of a single pointed cell at `(0, 0)`. -/
def one : TreeLikeTableau 1 where
  shape := YoungDiagram.ofRowLens [1] (by decide)
  points := {(0, 0)}
  points_subset := by
    intro p hp
    simp only [Finset.mem_singleton] at hp
    subst hp
    rw [YoungDiagram.mem_ofRowLens]
    exact ⟨by decide, by decide⟩
  card_points := rfl
  root_mem := Finset.mem_singleton_self (0, 0)
  nonAmbiguous := fun p hp hne ↦ absurd (Finset.mem_singleton.mp hp) hne
  row_minimal := by
    intro c hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    obtain ⟨h1, _⟩ := hc
    refine ⟨(0, 0), Finset.mem_singleton_self _, ?_⟩
    simp only [List.length_cons, List.length_nil] at h1
    omega
  col_minimal := by
    intro c hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    obtain ⟨h1, h2⟩ := hc
    refine ⟨(0, 0), Finset.mem_singleton_self _, ?_⟩
    simp only [List.length_cons, List.length_nil] at h1
    have h0 : c.1 = 0 := by omega
    simp only [h0, List.getElem_cons_zero] at h2
    omega

@[simp]
theorem one_shape : one.shape = YoungDiagram.ofRowLens [1] (by decide) := by
  rw [one]

@[simp]
theorem one_points : one.points = {(0, 0)} := by
  rw [one]

/-- The unique tree-like tableau of size `1` has `(0, 0)` as its sole occupied corner. -/
theorem one_occupiedCorners : one.occupiedCorners = {(0, 0)} := by
  ext c
  simp only [mem_occupiedCorners, isOccupiedCorner_iff, isCorner_def, one_shape, one_points,
    Finset.mem_singleton]
  constructor
  · rintro ⟨_, hc⟩
    exact hc
  · rintro rfl
    refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
    · rw [YoungDiagram.mem_ofRowLens]
      exact ⟨by decide, by decide⟩
    · rw [YoungDiagram.mem_ofRowLens]
      rintro ⟨h1, _⟩
      simp at h1
    · rw [YoungDiagram.mem_ofRowLens]
      rintro ⟨_, h2⟩
      simp at h2

/-- A tree-like tableau of size `3` on the `2 × 2` square with points `{(0, 0), (0, 1), (1, 0)}`,
which has no occupied corners. -/
def sizeThreeNoCorners : TreeLikeTableau 3 where
  shape := YoungDiagram.ofRowLens [2, 2] (by decide)
  points := {(0, 0), (0, 1), (1, 0)}
  points_subset := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> rw [YoungDiagram.mem_ofRowLens] <;>
      exact ⟨by decide, by decide⟩
  card_points := by decide
  root_mem := by simp
  nonAmbiguous := by
    intro p hp hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact absurd rfl hne
    · left
      refine ⟨⟨(0, 0), by simp, rfl, by decide⟩, ?_⟩
      rintro ⟨r, _, _, hr1⟩
      exact Nat.not_lt_zero _ hr1
    · right
      refine ⟨⟨(0, 0), by simp, rfl, by decide⟩, ?_⟩
      rintro ⟨r, _, _, hr2⟩
      exact Nat.not_lt_zero _ hr2
  row_minimal := by
    intro c hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    obtain ⟨h1, _⟩ := hc
    simp only [List.length_cons, List.length_nil] at h1
    have hcases : c.1 = 0 ∨ c.1 = 1 := by omega
    rcases hcases with h0 | h1'
    · exact ⟨(0, 0), by simp, h0.symm⟩
    · exact ⟨(1, 0), by simp, h1'.symm⟩
  col_minimal := by
    intro c hc
    rw [YoungDiagram.mem_ofRowLens] at hc
    obtain ⟨h1, h2⟩ := hc
    simp only [List.length_cons, List.length_nil] at h1
    have hrow : c.1 = 0 ∨ c.1 = 1 := by omega
    have hcol : c.2 < 2 := by
      rcases hrow with h0 | h1'
      · simpa [h0] using h2
      · simpa [h1'] using h2
    have hcases : c.2 = 0 ∨ c.2 = 1 := by omega
    rcases hcases with h0 | h1'
    · exact ⟨(0, 0), by simp, h0.symm⟩
    · exact ⟨(0, 1), by simp, h1'.symm⟩

@[simp]
theorem sizeThreeNoCorners_shape :
    sizeThreeNoCorners.shape = YoungDiagram.ofRowLens [2, 2] (by decide) := by
  rw [sizeThreeNoCorners]

@[simp]
theorem sizeThreeNoCorners_points :
    sizeThreeNoCorners.points = {(0, 0), (0, 1), (1, 0)} := by
  rw [sizeThreeNoCorners]

/-- The `2 × 2` tree-like tableau `sizeThreeNoCorners` has no occupied corners. -/
theorem sizeThreeNoCorners_hasNoOccupiedCorners :
    sizeThreeNoCorners.HasNoOccupiedCorners := by
  rw [hasNoOccupiedCorners_iff]
  intro c hc
  rw [isOccupiedCorner_iff] at hc
  rcases hc with ⟨hc, hp⟩
  have h22 : ∀ i j, i < 2 → j < 2 → (i, j) ∈ sizeThreeNoCorners.shape := by
    intro i j hi hj
    rw [sizeThreeNoCorners_shape, YoungDiagram.mem_ofRowLens]
    refine ⟨by simpa using hi, ?_⟩
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl <;> simpa using hj
  rw [isCorner_def] at hc
  simp only [sizeThreeNoCorners_points, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hc.2.1 (h22 1 0 (by decide) (by decide))
  · exact hc.2.1 (h22 1 1 (by decide) (by decide))
  · exact hc.2.2 (h22 1 1 (by decide) (by decide))

end Examples

end TreeLikeTableau

end

end Papers.arxiv_2210_11117
