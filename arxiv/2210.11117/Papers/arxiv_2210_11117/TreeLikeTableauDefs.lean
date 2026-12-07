module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Data.Fintype.Defs

/-!
# Tree-Like Tableaux: Core Definitions

This module defines tree-like tableaux (`TreeLikeTableau`), their shape dimensions (`numRows` and
`numCols`), corners, and occupied corners inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.TreeLikeTableau`: a tree-like tableau of size `n` on a `YoungDiagram`
  shape, with `DecidableEq` and `IsEmpty (TreeLikeTableau 0)`.
- `Papers.arxiv_2210_11117.TreeLikeTableau.numRows`, `numCols`: row and column counts of the
  underlying Young diagram.
- `Papers.arxiv_2210_11117.TreeLikeTableau.IsCorner`, `IsOccupiedCorner`, `occupiedCorners`,
  `HasNoOccupiedCorners`: corners and occupied corners together with decidability and `@[simp]`
  characterizations.

## Source correspondence

- Definition of tree-like tableaux, corners, and occupied corners: Daniel Chen and Sebastian
  Ohlig, *Associated Permutations of Complete Non-Ambiguous Trees*, `arXiv:2210.11117v6`,
  Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

/-- A tree-like tableau of size `n`: a Young diagram `shape` together with a set of `n` pointed
cells `points ⊆ shape` containing the root `(0, 0)`, such that every non-root pointed cell has
another pointed cell either strictly to its left in the same row or strictly above it in the same
column (but not both), and every row and column of `shape` contains at least one pointed cell. -/
@[ext]
structure TreeLikeTableau (n : ℕ) where
  /-- The underlying Young diagram shape. -/
  shape : YoungDiagram
  /-- The finite set of pointed cells. -/
  points : Finset (ℕ × ℕ)
  /-- Every pointed cell belongs to the underlying Young diagram. -/
  points_subset : ∀ p ∈ points, p ∈ shape
  /-- There are exactly `n` pointed cells. -/
  card_points : points.card = n
  /-- The top-left cell `(0, 0)` is pointed (the root). -/
  root_mem : (0, 0) ∈ points
  /-- Non-ambiguity: every non-root pointed cell has a pointed cell either strictly to its left
  in the same row or strictly above it in the same column, but not both. -/
  nonAmbiguous : ∀ p ∈ points, p ≠ (0, 0) →
    Xor (∃ r ∈ points, r.1 = p.1 ∧ r.2 < p.2) (∃ r ∈ points, r.2 = p.2 ∧ r.1 < p.1)
  /-- Row minimality: every row of the shape contains at least one pointed cell. -/
  row_minimal : ∀ c ∈ shape, ∃ p ∈ points, p.1 = c.1
  /-- Column minimality: every column of the shape contains at least one pointed cell. -/
  col_minimal : ∀ c ∈ shape, ∃ p ∈ points, p.2 = c.2

namespace TreeLikeTableau

section Basic

variable {n : ℕ}

/-- Decidable equality on `TreeLikeTableau n`, inherited from equality of shapes and point sets. -/
instance instDecidableEq : DecidableEq (TreeLikeTableau n) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.shape.cells = T₂.shape.cells ∧ T₁.points = T₂.points) <| by
    constructor
    · rintro ⟨h1, h2⟩
      exact TreeLikeTableau.ext (YoungDiagram.ext h1) h2
    · rintro rfl
      exact ⟨rfl, rfl⟩

/-- There are no tree-like tableaux of size `0`, since every tableau contains the root `(0, 0)`. -/
instance instIsEmptyZero : IsEmpty (TreeLikeTableau 0) where
  false T := by
    have hpos : 0 < T.points.card := Finset.card_pos.mpr ⟨(0, 0), T.root_mem⟩
    have hcard := T.card_points
    omega

/-- The number of rows of the underlying Young diagram of a tree-like tableau. -/
def numRows (T : TreeLikeTableau n) : ℕ := T.shape.colLen 0

theorem numRows_def (T : TreeLikeTableau n) : T.numRows = T.shape.colLen 0 := by
  let _ := T.shape; rw [numRows]

/-- The number of columns of the underlying Young diagram of a tree-like tableau. -/
def numCols (T : TreeLikeTableau n) : ℕ := T.shape.rowLen 0

theorem numCols_def (T : TreeLikeTableau n) : T.numCols = T.shape.rowLen 0 := by
  let _ := T.shape; rw [numCols]

end Basic

section Corners

variable {n : ℕ}

/-- A cell `c` of a tree-like tableau `T` is a corner if it belongs to `T.shape` and neither the
cell immediately below it nor the cell immediately to its right belongs to `T.shape`. -/
def IsCorner (T : TreeLikeTableau n) (c : ℕ × ℕ) : Prop :=
  c ∈ T.shape ∧ (c.1 + 1, c.2) ∉ T.shape ∧ (c.1, c.2 + 1) ∉ T.shape

theorem isCorner_def (T : TreeLikeTableau n) (c : ℕ × ℕ) :
    T.IsCorner c ↔ c ∈ T.shape ∧ (c.1 + 1, c.2) ∉ T.shape ∧ (c.1, c.2 + 1) ∉ T.shape := by
  let _ := T.shape; rw [IsCorner]

/-- Decidability of `TreeLikeTableau.IsCorner`. -/
instance instDecidableIsCorner (T : TreeLikeTableau n) (c : ℕ × ℕ) :
    Decidable (T.IsCorner c) := by
  rw [isCorner_def]
  infer_instance

/-- A cell `c` is an occupied corner of `T` if it is a corner of `T` and contains a point. -/
def IsOccupiedCorner (T : TreeLikeTableau n) (c : ℕ × ℕ) : Prop :=
  T.IsCorner c ∧ c ∈ T.points

theorem isOccupiedCorner_def (T : TreeLikeTableau n) (c : ℕ × ℕ) :
    T.IsOccupiedCorner c ↔ T.IsCorner c ∧ c ∈ T.points := by
  let _ := T.points; rw [IsOccupiedCorner]

@[simp]
theorem isOccupiedCorner_iff (T : TreeLikeTableau n) (c : ℕ × ℕ) :
    T.IsOccupiedCorner c ↔ T.IsCorner c ∧ c ∈ T.points := by
  let _ := T.points; rw [IsOccupiedCorner]

/-- Decidability of `TreeLikeTableau.IsOccupiedCorner`. -/
instance instDecidableIsOccupiedCorner (T : TreeLikeTableau n) (c : ℕ × ℕ) :
    Decidable (T.IsOccupiedCorner c) := by
  rw [isOccupiedCorner_def]
  infer_instance

/-- The finite set of occupied corners of a tree-like tableau. -/
def occupiedCorners (T : TreeLikeTableau n) : Finset (ℕ × ℕ) :=
  T.points.filter (fun c ↦ T.IsCorner c)

theorem occupiedCorners_def (T : TreeLikeTableau n) :
    T.occupiedCorners = T.points.filter (fun c ↦ T.IsCorner c) := by
  let _ := T.points; rw [occupiedCorners]

@[simp]
theorem mem_occupiedCorners (T : TreeLikeTableau n) {c : ℕ × ℕ} :
    c ∈ T.occupiedCorners ↔ T.IsOccupiedCorner c := by
  simp [T.occupiedCorners_def, IsOccupiedCorner, and_comm]

/-- A tree-like tableau has no occupied corners if its set of occupied corners is empty. -/
def HasNoOccupiedCorners (T : TreeLikeTableau n) : Prop :=
  T.occupiedCorners = ∅

theorem hasNoOccupiedCorners_def (T : TreeLikeTableau n) :
    T.HasNoOccupiedCorners ↔ T.occupiedCorners = ∅ := by
  let _ := T.points; rw [HasNoOccupiedCorners]

/-- Decidability of `TreeLikeTableau.HasNoOccupiedCorners`. -/
instance instDecidableHasNoOccupiedCorners (T : TreeLikeTableau n) :
    Decidable T.HasNoOccupiedCorners := by
  rw [hasNoOccupiedCorners_def]
  infer_instance

theorem hasNoOccupiedCorners_iff (T : TreeLikeTableau n) :
    T.HasNoOccupiedCorners ↔ ∀ c, ¬ T.IsOccupiedCorner c := by
  simp [T.hasNoOccupiedCorners_def, Finset.eq_empty_iff_forall_notMem]

end Corners

end TreeLikeTableau

end

end Papers.arxiv_2210_11117
