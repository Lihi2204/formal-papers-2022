module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emma Miller, Mitchel O'Connor, Nathan
   Shank, "Clumsy Packing of Polyominoes in Finite Space", arXiv:2203.06675,
   https://arxiv.org/abs/2203.06675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Finset.Powerset

/-!
# Clumsy Packing of Polyominoes: Boards, Symmetries, and Packing Numbers

This module formalizes the foundational definitions and structural lemmas from Section 2 of
Emma Miller, Mitchel O'Connor, and Nathan Shank, *"Clumsy Packing of Polyominoes in Finite Space"*
(`arXiv:2203.06675`). Building on `Combinatorics.Chessboard.squareBoard` and
`Combinatorics.Grid.gridGraphZ2`, it develops:

- **Finite square boards, columns, and rows**: `squareBoardFinset`, `boardCol`, and `boardRow`,
  together with membership, subset, disjointness, and cardinality lemmas.
- **Shifts and $90^\circ$ clockwise rotations**: `shiftPolyomino`, `rotate90Cell`,
  `rotatePolyominoOnce`, and `rotatePolyomino`, as well as the board-centered $90^\circ$ clockwise
  rotation `boardRotate90` / `boardRotate90Poly` preserving `squareBoardFinset n`.
- **Fixed and free equivalence, valid arrangements, and packings**: `FixedEquiv`, `FreeEquiv`,
  `IsValidArrangement`, `IsFixedPolyominoSet`, `IsFreePolyominoSet`, `IsFixedPacking`, and
  `IsFreePacking`, including the board-rotation symmetry lemma allowing WLOG reduction to an
  unrotated polyomino in a free packing.
- **Clumsy packing numbers and attainability**: `cpFixedOn`, `cpFreeOn`, `cpFixed`, `cpFree`,
  `IsClumsyFixedPacking`, and `IsClumsyFreePacking`, with finite-board existence and attainability
  via `Nat.sInf_mem`, bounding APIs, equality under $90^\circ$-rotational invariance, and the
  trivial-fit lower bound $1 \le cp$.

## Main declarations

- `Papers.arxiv_2203_06675.squareBoardFinset`, `Papers.arxiv_2203_06675.boardCol`,
  `Papers.arxiv_2203_06675.boardRow`
- `Papers.arxiv_2203_06675.shiftPolyomino`, `Papers.arxiv_2203_06675.rotate90Cell`,
  `Papers.arxiv_2203_06675.rotatePolyominoOnce`, `Papers.arxiv_2203_06675.rotatePolyomino`,
  `Papers.arxiv_2203_06675.boardRotate90`, `Papers.arxiv_2203_06675.boardRotate90Poly`
- `Papers.arxiv_2203_06675.FixedEquiv`, `Papers.arxiv_2203_06675.FreeEquiv`,
  `Papers.arxiv_2203_06675.IsValidArrangement`, `Papers.arxiv_2203_06675.IsFixedPacking`,
  `Papers.arxiv_2203_06675.IsFreePacking`,
  `Papers.arxiv_2203_06675.exists_unrotated_freePacking_of_mem`
- `Papers.arxiv_2203_06675.cpFixedOn`, `Papers.arxiv_2203_06675.cpFreeOn`,
  `Papers.arxiv_2203_06675.cpFixed`, `Papers.arxiv_2203_06675.cpFree`,
  `Papers.arxiv_2203_06675.exists_isFixedPacking`,
  `Papers.arxiv_2203_06675.exists_isFreePacking`,
  `Papers.arxiv_2203_06675.exists_isClumsyFixedPacking`,
  `Papers.arxiv_2203_06675.exists_isClumsyFreePacking`

## Source correspondence

- `PolyPaperMarch2022.tex` (Section 2, *Background and Definitions*):
  - Section 2.1 (*The Board*): `squareBoardFinset`, `boardCol`, `boardRow`
  - Section 2.2 (*General Polyominoes*): `shiftPolyomino`, `rotatePolyomino`, `FixedEquiv`,
    `FreeEquiv`, `IsValidArrangement`, `IsFreePolyominoSet`, `IsFreePacking`, `cpFree`,
    `IsClumsyFreePacking`, and their fixed counterparts `IsFixedPolyominoSet`, `IsFixedPacking`,
    `cpFixed`, `IsClumsyFixedPacking`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2203_06675

open Combinatorics.Grid Combinatorics.Chessboard

/-! ### Boards, columns, and rows -/

section Board

/-- The $n \times n$ square board $\{1, \ldots, n\} \times \{1, \ldots, n\}$ as a `Finset` on
$\mathbb{Z} \times \mathbb{Z}$, with column coordinate $i$ ($1 \le i \le n$) and row coordinate $j$
($1 \le j \le n$). -/
def squareBoardFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ)

/-- Definitional unfolding of `squareBoardFinset`. -/
lemma squareBoardFinset_def (n : ℕ) :
    squareBoardFinset n = Finset.Icc 1 (n : ℤ) ×ˢ Finset.Icc 1 (n : ℤ) := rfl

/-- Membership characterization for `squareBoardFinset`. -/
@[simp, grind =] lemma mem_squareBoardFinset {n : ℕ} {v : ℤ × ℤ} :
    v ∈ squareBoardFinset n ↔ 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ 1 ≤ v.2 ∧ v.2 ≤ (n : ℤ) := by
  simp only [squareBoardFinset_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

/-- Coercing `squareBoardFinset n` to `Set (ℤ × ℤ)` recovers
`Combinatorics.Chessboard.squareBoard n`. -/
lemma squareBoardFinset_coe (n : ℕ) :
    (squareBoardFinset n : Set (ℤ × ℤ)) = squareBoard n := by
  ext v
  simp only [Finset.mem_coe, mem_squareBoardFinset, mem_squareBoard_iff]

/-- The cardinality of `squareBoardFinset n` is $n^2$. -/
@[simp, grind =] lemma card_squareBoardFinset (n : ℕ) :
    (squareBoardFinset n).card = n ^ 2 := by
  rw [squareBoardFinset_def, Finset.card_product]
  have h : (Finset.Icc (1 : ℤ) n).card = n := by
    rw [Int.card_Icc]
    omega
  rw [h, sq]

/-- Column $X_i = \{C_{i, j} : 1 \le j \le n\}$ of the $n \times n$ board. -/
def boardCol (n : ℕ) (i : ℤ) : Finset (ℤ × ℤ) :=
  {i} ×ˢ Finset.Icc 1 (n : ℤ)

/-- Definitional unfolding of `boardCol`. -/
lemma boardCol_def (n : ℕ) (i : ℤ) :
    boardCol n i = {i} ×ˢ Finset.Icc 1 (n : ℤ) := rfl

/-- Row $Y_j = \{C_{i, j} : 1 \le i \le n\}$ of the $n \times n$ board. -/
def boardRow (n : ℕ) (j : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc 1 (n : ℤ) ×ˢ {j}

/-- Definitional unfolding of `boardRow`. -/
lemma boardRow_def (n : ℕ) (j : ℤ) :
    boardRow n j = Finset.Icc 1 (n : ℤ) ×ˢ {j} := rfl

/-- Membership characterization for `boardCol`. -/
@[simp, grind =] lemma mem_boardCol {n : ℕ} {i : ℤ} {v : ℤ × ℤ} :
    v ∈ boardCol n i ↔ v.1 = i ∧ 1 ≤ v.2 ∧ v.2 ≤ (n : ℤ) := by
  simp only [boardCol_def, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]

/-- Membership characterization for `boardRow`. -/
@[simp, grind =] lemma mem_boardRow {n : ℕ} {j : ℤ} {v : ℤ × ℤ} :
    v ∈ boardRow n j ↔ 1 ≤ v.1 ∧ v.1 ≤ (n : ℤ) ∧ v.2 = j := by
  simp only [boardRow_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, and_assoc]

/-- Column $X_i$ lies inside `squareBoardFinset n` whenever $1 \le i \le n$. -/
lemma boardCol_subset_squareBoardFinset {n : ℕ} {i : ℤ} (hi1 : 1 ≤ i) (hin : i ≤ (n : ℤ)) :
    boardCol n i ⊆ squareBoardFinset n := by
  intro v hv
  rw [mem_boardCol] at hv
  rw [mem_squareBoardFinset]
  exact ⟨hv.1 ▸ hi1, hv.1 ▸ hin, hv.2.1, hv.2.2⟩

/-- Row $Y_j$ lies inside `squareBoardFinset n` whenever $1 \le j \le n$. -/
lemma boardRow_subset_squareBoardFinset {n : ℕ} {j : ℤ} (hj1 : 1 ≤ j) (hjn : j ≤ (n : ℤ)) :
    boardRow n j ⊆ squareBoardFinset n := by
  intro v hv
  rw [mem_boardRow] at hv
  rw [mem_squareBoardFinset]
  exact ⟨hv.1, hv.2.1, hv.2.2 ▸ hj1, hv.2.2 ▸ hjn⟩

/-- Distinct columns of the $n \times n$ board are disjoint. -/
lemma disjoint_boardCol {n : ℕ} {i₁ i₂ : ℤ} (hne : i₁ ≠ i₂) :
    Disjoint (boardCol n i₁) (boardCol n i₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_boardCol] at hv₁ hv₂
  exact hne (hv₁.1.symm.trans hv₂.1)

/-- Distinct rows of the $n \times n$ board are disjoint. -/
lemma disjoint_boardRow {n : ℕ} {j₁ j₂ : ℤ} (hne : j₁ ≠ j₂) :
    Disjoint (boardRow n j₁) (boardRow n j₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [mem_boardRow] at hv₁ hv₂
  exact hne (hv₁.2.2.symm.trans hv₂.2.2)

/-- Each column `boardCol n i` has cardinality $n$. -/
@[simp, grind =] lemma card_boardCol (n : ℕ) (i : ℤ) : (boardCol n i).card = n := by
  rw [boardCol_def, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
  omega

/-- Each row `boardRow n j` has cardinality $n$. -/
@[simp, grind =] lemma card_boardRow (n : ℕ) (j : ℤ) : (boardRow n j).card = n := by
  rw [boardRow_def, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
  omega

end Board

/-! ### Shifts and 90-degree clockwise rotations -/

section ShiftAndRotation

/-- Shifting a cell configuration $P$ by $(c, d) \in \mathbb{Z} \times \mathbb{Z}$, denoted
$P + (c, d) = \{C_{x+c, y+d} : C_{x, y} \in P\}$. -/
def shiftPolyomino (P : Finset (ℤ × ℤ)) (c d : ℤ) : Finset (ℤ × ℤ) :=
  P.map (gridTranslateIso (c, d)).toEquiv.toEmbedding

/-- Definitional unfolding of `shiftPolyomino`. -/
lemma shiftPolyomino_def (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    shiftPolyomino P c d = P.map (gridTranslateIso (c, d)).toEquiv.toEmbedding := rfl

/-- Membership characterization for `shiftPolyomino`. -/
@[simp, grind =] lemma mem_shiftPolyomino {P : Finset (ℤ × ℤ)} {c d : ℤ} {v : ℤ × ℤ} :
    v ∈ shiftPolyomino P c d ↔ (v.1 - c, v.2 - d) ∈ P := by
  simp only [shiftPolyomino_def, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, gridTranslateIso_apply]
  constructor
  · rintro ⟨u, hu, huv⟩
    have h1 : u.1 + c = v.1 := congrArg Prod.fst huv
    have h2 : u.2 + d = v.2 := congrArg Prod.snd huv
    have hu_eq : (v.1 - c, v.2 - d) = u := Prod.ext (by omega) (by omega)
    rwa [hu_eq]
  · intro hv
    refine ⟨(v.1 - c, v.2 - d), hv, Prod.ext ?_ ?_⟩ <;> dsimp <;> omega

/-- Forward membership characterization for `shiftPolyomino`. -/
lemma add_mem_shiftPolyomino {P : Finset (ℤ × ℤ)} {c d : ℤ} {u : ℤ × ℤ} :
    (u.1 + c, u.2 + d) ∈ shiftPolyomino P c d ↔ u ∈ P := by
  simp [mem_shiftPolyomino]

/-- Shifting preserves cardinality. -/
@[simp, grind =] lemma card_shiftPolyomino (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    (shiftPolyomino P c d).card = P.card :=
  Finset.card_map _

/-- Shifting by $(0, 0)$ leaves $P$ unchanged. -/
@[simp, grind =] lemma shiftPolyomino_zero (P : Finset (ℤ × ℤ)) :
    shiftPolyomino P 0 0 = P := by
  ext v
  simp [mem_shiftPolyomino]

/-- Composition of shifts adds the shift vectors. -/
@[simp, grind =] lemma shiftPolyomino_add (P : Finset (ℤ × ℤ)) (c₁ d₁ c₂ d₂ : ℤ) :
    shiftPolyomino (shiftPolyomino P c₁ d₁) c₂ d₂ = shiftPolyomino P (c₁ + c₂) (d₁ + d₂) := by
  ext v
  simp only [mem_shiftPolyomino]
  have h : (v.1 - c₂ - c₁, v.2 - d₂ - d₁) = (v.1 - (c₁ + c₂), v.2 - (d₁ + d₂)) := by
    ext <;> omega
  rw [h]

/-- Shifting preserves nonemptiness. -/
@[simp, grind =] lemma shiftPolyomino_nonempty {P : Finset (ℤ × ℤ)} {c d : ℤ} :
    (shiftPolyomino P c d).Nonempty ↔ P.Nonempty :=
  Finset.map_nonempty

/-- Shifting the empty set gives the empty set. -/
@[simp, grind =] lemma shiftPolyomino_empty (c d : ℤ) :
    shiftPolyomino ∅ c d = ∅ := by
  ext v
  simp

/-- Shifting preserves disjointness. -/
lemma disjoint_shiftPolyomino {P Q : Finset (ℤ × ℤ)} {c d : ℤ} :
    Disjoint (shiftPolyomino P c d) (shiftPolyomino Q c d) ↔ Disjoint P Q := by
  simp only [Finset.disjoint_left, mem_shiftPolyomino]
  constructor
  · intro h v hvP hvQ
    exact h (a := (v.1 + c, v.2 + d)) (by simpa using hvP) (by simpa using hvQ)
  · intro h v hvP hvQ
    exact h hvP hvQ

/-- Shifting preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma isPolyomino_shiftPolyomino {P : Finset (ℤ × ℤ)} {c d : ℤ} :
    IsPolyomino (shiftPolyomino P c d) ↔ IsPolyomino P :=
  isPolyomino_map_iff (gridTranslateIso (c, d)) P

/-- Shifting preserves `Combinatorics.Grid.IsNOmino`. -/
lemma isNOmino_shiftPolyomino {k : ℕ} {P : Finset (ℤ × ℤ)} {c d : ℤ} :
    IsNOmino k (shiftPolyomino P c d) ↔ IsNOmino k P :=
  isNOmino_map_iff (gridTranslateIso (c, d)) k P

/-- Single $90^\circ$ clockwise rotation of a cell $(i, j)$ in matrix/board coordinates ($X_1$
leftmost, $Y_1$ top), given by $(i, j) \mapsto (-j, i)$, matching
`Combinatorics.Grid.gridRotate90Iso`. -/
def rotate90Cell (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1)

/-- Definitional unfolding of `rotate90Cell`. -/
lemma rotate90Cell_def (v : ℤ × ℤ) : rotate90Cell v = (-v.2, v.1) := rfl

/-- Single $90^\circ$ clockwise rotation of a polyomino via `Combinatorics.Grid.gridRotate90Iso`. -/
def rotatePolyominoOnce (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  P.map gridRotate90Iso.toEquiv.toEmbedding

/-- Definitional unfolding of `rotatePolyominoOnce`. -/
lemma rotatePolyominoOnce_def (P : Finset (ℤ × ℤ)) :
    rotatePolyominoOnce P = P.map gridRotate90Iso.toEquiv.toEmbedding := rfl

/-- Membership characterization for `rotatePolyominoOnce`. -/
@[simp, grind =] lemma mem_rotatePolyominoOnce {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ rotatePolyominoOnce P ↔ (v.2, -v.1) ∈ P := by
  simp only [rotatePolyominoOnce_def, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, gridRotate90Iso_apply]
  constructor
  · rintro ⟨u, hu, huv⟩
    have h1 : -u.2 = v.1 := congrArg Prod.fst huv
    have h2 : u.1 = v.2 := congrArg Prod.snd huv
    have hu_eq : (v.2, -v.1) = u := Prod.ext (by omega) (by omega)
    rwa [hu_eq]
  · intro hv
    refine ⟨(v.2, -v.1), hv, Prod.ext ?_ ?_⟩
    · dsimp; omega
    · rfl

/-- Single $90^\circ$ clockwise rotation preserves cardinality. -/
@[simp, grind =] lemma card_rotatePolyominoOnce (P : Finset (ℤ × ℤ)) :
    (rotatePolyominoOnce P).card = P.card :=
  Finset.card_map _

/-- Single $90^\circ$ clockwise rotation preserves nonemptiness. -/
@[simp, grind =] lemma rotatePolyominoOnce_nonempty {P : Finset (ℤ × ℤ)} :
    (rotatePolyominoOnce P).Nonempty ↔ P.Nonempty :=
  Finset.map_nonempty

/-- Single $90^\circ$ clockwise rotation of the empty set is empty. -/
@[simp, grind =] lemma rotatePolyominoOnce_empty :
    rotatePolyominoOnce ∅ = ∅ := by
  ext v
  simp

/-- Single $90^\circ$ clockwise rotation preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma isPolyomino_rotatePolyominoOnce {P : Finset (ℤ × ℤ)} :
    IsPolyomino (rotatePolyominoOnce P) ↔ IsPolyomino P :=
  isPolyomino_map_iff gridRotate90Iso P

/-- Single $90^\circ$ clockwise rotation preserves `Combinatorics.Grid.IsNOmino`. -/
lemma isNOmino_rotatePolyominoOnce {k : ℕ} {P : Finset (ℤ × ℤ)} :
    IsNOmino k (rotatePolyominoOnce P) ↔ IsNOmino k P :=
  isNOmino_map_iff gridRotate90Iso k P

/-- Rotation of a polyomino $P$ by $(m \cdot 90)^\circ$ clockwise, denoted $P R^m$. -/
def rotatePolyomino (P : Finset (ℤ × ℤ)) (m : ℕ) : Finset (ℤ × ℤ) :=
  Nat.iterate rotatePolyominoOnce m P

/-- Definitional unfolding of `rotatePolyomino`. -/
lemma rotatePolyomino_def (P : Finset (ℤ × ℤ)) (m : ℕ) :
    rotatePolyomino P m = rotatePolyominoOnce^[m] P := rfl

/-- Zero rotations leave $P$ unchanged. -/
@[simp, grind =] lemma rotatePolyomino_zero (P : Finset (ℤ × ℤ)) :
    rotatePolyomino P 0 = P := rfl

/-- Rotating $m + 1$ times is rotating once after rotating $m$ times. -/
@[simp] lemma rotatePolyomino_succ (P : Finset (ℤ × ℤ)) (m : ℕ) :
    rotatePolyomino P (m + 1) = rotatePolyominoOnce (rotatePolyomino P m) :=
  Function.iterate_succ_apply' rotatePolyominoOnce m P

/-- Rotating $m + 1$ times is rotating $m$ times after rotating once. -/
lemma rotatePolyomino_succ_inner (P : Finset (ℤ × ℤ)) (m : ℕ) :
    rotatePolyomino P (m + 1) = rotatePolyomino (rotatePolyominoOnce P) m :=
  Function.iterate_succ_apply rotatePolyominoOnce m P

/-- Rotating $m$ times then $k$ times equals rotating $k + m$ times. -/
lemma rotatePolyomino_add (P : Finset (ℤ × ℤ)) (m k : ℕ) :
    rotatePolyomino (rotatePolyomino P m) k = rotatePolyomino P (k + m) :=
  (Function.iterate_add_apply rotatePolyominoOnce k m P).symm

/-- Rotating once equals `rotatePolyominoOnce`. -/
lemma rotatePolyomino_one (P : Finset (ℤ × ℤ)) :
    rotatePolyomino P 1 = rotatePolyominoOnce P := rfl

/-- Rotating twice applies `rotatePolyominoOnce` twice. -/
lemma rotatePolyomino_two (P : Finset (ℤ × ℤ)) :
    rotatePolyomino P 2 = rotatePolyominoOnce (rotatePolyominoOnce P) := rfl

/-- Rotating three times applies `rotatePolyominoOnce` three times. -/
lemma rotatePolyomino_three (P : Finset (ℤ × ℤ)) :
    rotatePolyomino P 3 = rotatePolyominoOnce (rotatePolyominoOnce (rotatePolyominoOnce P)) := rfl

/-- Membership characterization for $90^\circ$ clockwise rotation. -/
lemma mem_rotatePolyomino_one {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ rotatePolyomino P 1 ↔ (v.2, -v.1) ∈ P :=
  mem_rotatePolyominoOnce

/-- Membership characterization for $180^\circ$ clockwise rotation. -/
lemma mem_rotatePolyomino_two {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ rotatePolyomino P 2 ↔ (-v.1, -v.2) ∈ P := by
  rw [rotatePolyomino_two]
  simp [mem_rotatePolyominoOnce]

/-- Membership characterization for $270^\circ$ clockwise rotation. -/
lemma mem_rotatePolyomino_three {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ rotatePolyomino P 3 ↔ (-v.2, v.1) ∈ P := by
  rw [rotatePolyomino_three]
  simp [mem_rotatePolyominoOnce]

/-- Four $90^\circ$ clockwise rotations return $P$ to itself. -/
lemma rotatePolyomino_four (P : Finset (ℤ × ℤ)) :
    rotatePolyomino P 4 = P := by
  ext v
  simp [rotatePolyomino_def, mem_rotatePolyominoOnce]

/-- Adding $4$ to the rotation count leaves `rotatePolyomino` unchanged. -/
lemma rotatePolyomino_add_four (P : Finset (ℤ × ℤ)) (m : ℕ) :
    rotatePolyomino P (m + 4) = rotatePolyomino P m := by
  rw [add_comm, ← rotatePolyomino_add, rotatePolyomino_four]

/-- Reducing the rotation count modulo $4$ leaves `rotatePolyomino` unchanged. -/
lemma rotatePolyomino_mod_four (P : Finset (ℤ × ℤ)) (m : ℕ) :
    rotatePolyomino P (m % 4) = rotatePolyomino P m := by
  have hdiv : 4 * (m / 4) + m % 4 = m := Nat.div_add_mod m 4
  conv_rhs => rw [← hdiv]
  clear hdiv
  induction (m / 4) with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_assoc, add_comm 4 (m % 4), ← add_assoc, add_comm (4 * q) (m % 4),
      rotatePolyomino_add_four, add_comm (m % 4) (4 * q), ih]

/-- Rotation preserves cardinality. -/
@[simp, grind =] lemma card_rotatePolyomino (P : Finset (ℤ × ℤ)) (m : ℕ) :
    (rotatePolyomino P m).card = P.card := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Rotation preserves nonemptiness. -/
@[simp, grind =] lemma rotatePolyomino_nonempty {P : Finset (ℤ × ℤ)} {m : ℕ} :
    (rotatePolyomino P m).Nonempty ↔ P.Nonempty := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Rotating the empty set yields the empty set. -/
@[simp, grind =] lemma rotatePolyomino_empty (m : ℕ) :
    rotatePolyomino ∅ m = ∅ := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Rotation preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma isPolyomino_rotatePolyomino {P : Finset (ℤ × ℤ)} {m : ℕ} :
    IsPolyomino (rotatePolyomino P m) ↔ IsPolyomino P := by
  induction m with
  | zero => rw [rotatePolyomino_zero]
  | succ m ih => rw [rotatePolyomino_succ, isPolyomino_rotatePolyominoOnce, ih]

/-- Rotation preserves `Combinatorics.Grid.IsNOmino`. -/
lemma isNOmino_rotatePolyomino {k : ℕ} {P : Finset (ℤ × ℤ)} {m : ℕ} :
    IsNOmino k (rotatePolyomino P m) ↔ IsNOmino k P := by
  induction m with
  | zero => rw [rotatePolyomino_zero]
  | succ m ih => rw [rotatePolyomino_succ, isNOmino_rotatePolyominoOnce, ih]

/-- Single $90^\circ$ clockwise rotation commutes with shifts via $(c, d) \mapsto (-d, c)$. -/
lemma rotatePolyominoOnce_shiftPolyomino (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    rotatePolyominoOnce (shiftPolyomino P c d) =
      shiftPolyomino (rotatePolyominoOnce P) (-d) c := by
  ext v
  simp only [mem_rotatePolyominoOnce, mem_shiftPolyomino]
  have h : (v.2 - c, -v.1 - d) = (v.2 - c, -(v.1 - -d)) := by ext <;> omega
  rw [h]

/-- Rotation by $90^\circ$ clockwise commutes with shifts: rotating $P + (c, d)$ once yields
$P R^1 + (-d, c)$. -/
lemma rotatePolyomino_shiftPolyomino (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    rotatePolyomino (shiftPolyomino P c d) 1 =
      shiftPolyomino (rotatePolyomino P 1) (-d) c :=
  rotatePolyominoOnce_shiftPolyomino P c d

/-- Shifting a rotated polyomino equals rotating a shifted polyomino. -/
lemma shiftPolyomino_rotatePolyominoOnce (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    shiftPolyomino (rotatePolyominoOnce P) c d =
      rotatePolyominoOnce (shiftPolyomino P d (-c)) := by
  rw [rotatePolyominoOnce_shiftPolyomino, neg_neg]

/-- Any $m$-fold rotation of a shifted polyomino is a shift of the $m$-fold rotation. -/
lemma exists_shift_rotatePolyomino_shiftPolyomino (P : Finset (ℤ × ℤ)) (m : ℕ) (c d : ℤ) :
    ∃ c' d' : ℤ, rotatePolyomino (shiftPolyomino P c d) m =
      shiftPolyomino (rotatePolyomino P m) c' d' := by
  induction m generalizing c d with
  | zero => exact ⟨c, d, by simp⟩
  | succ m ih =>
    obtain ⟨c', d', hc'⟩ := ih c d
    refine ⟨-d', c', ?_⟩
    rw [rotatePolyomino_succ, hc', rotatePolyominoOnce_shiftPolyomino, rotatePolyomino_succ]

end ShiftAndRotation

/-! ### Board-centered 90-degree clockwise rotation -/

section BoardRotationSymmetry

/-- Board-centered $90^\circ$ clockwise rotation on the $n \times n$ grid:
$C_{i, j} \mapsto C_{n + 1 - j, i}$. -/
def boardRotate90 (n : ℕ) (v : ℤ × ℤ) : ℤ × ℤ := (n + 1 - v.2, v.1)

/-- Definitional unfolding of `boardRotate90`. -/
lemma boardRotate90_def (n : ℕ) (v : ℤ × ℤ) :
    boardRotate90 n v = (n + 1 - v.2, v.1) := rfl

/-- Board-centered $90^\circ$ clockwise rotation as an equivalence on $\mathbb{Z} \times
\mathbb{Z}$. -/
def boardRotate90Equiv (n : ℕ) : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun := boardRotate90 n
  invFun v := (v.2, (n : ℤ) + 1 - v.1)
  left_inv v := Prod.ext rfl (by dsimp [boardRotate90]; omega)
  right_inv v := Prod.ext (by dsimp [boardRotate90]; omega) rfl

@[simp, grind =] lemma boardRotate90Equiv_apply (n : ℕ) (v : ℤ × ℤ) :
    boardRotate90Equiv n v = boardRotate90 n v := rfl

@[simp, grind =] lemma boardRotate90Equiv_symm_apply (n : ℕ) (v : ℤ × ℤ) :
    (boardRotate90Equiv n).symm v = (v.2, (n : ℤ) + 1 - v.1) := rfl

/-- Board-centered $90^\circ$ clockwise rotation of a cell set $P$ on an $n \times n$ board:
$P R^1 + (n + 1, 0)$. -/
def boardRotate90Poly (n : ℕ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  shiftPolyomino (rotatePolyomino P 1) (n + 1) 0

/-- Definitional unfolding of `boardRotate90Poly`. -/
lemma boardRotate90Poly_def (n : ℕ) (P : Finset (ℤ × ℤ)) :
    boardRotate90Poly n P = shiftPolyomino (rotatePolyomino P 1) (n + 1) 0 := rfl

/-- Membership characterization for `boardRotate90Poly`. -/
@[simp, grind =] lemma mem_boardRotate90Poly {n : ℕ} {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ boardRotate90Poly n P ↔ (v.2, (n : ℤ) + 1 - v.1) ∈ P := by
  simp only [boardRotate90Poly_def, mem_shiftPolyomino, mem_rotatePolyomino_one]
  have h : (v.2 - 0, -(v.1 - (n + 1))) = (v.2, (n : ℤ) + 1 - v.1) := by ext <;> omega
  rw [h]

/-- Forward membership characterization for `boardRotate90Poly`. -/
lemma boardRotate90_mem_boardRotate90Poly {n : ℕ} {P : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    boardRotate90 n v ∈ boardRotate90Poly n P ↔ v ∈ P := by
  rw [mem_boardRotate90Poly]
  have h : ((boardRotate90 n v).2, (n : ℤ) + 1 - (boardRotate90 n v).1) = v := by
    ext
    · rfl
    · dsimp [boardRotate90]; omega
  rw [h]

/-- `boardRotate90Poly n P` equals `P.map (boardRotate90Equiv n).toEmbedding`. -/
lemma boardRotate90Poly_eq_map (n : ℕ) (P : Finset (ℤ × ℤ)) :
    boardRotate90Poly n P = P.map (boardRotate90Equiv n).toEmbedding := by
  ext v
  simp only [mem_boardRotate90Poly, Finset.mem_map, Equiv.toEmbedding_apply,
    boardRotate90Equiv_apply, boardRotate90_def]
  constructor
  · intro hv
    exact ⟨(v.2, (n : ℤ) + 1 - v.1), hv, Prod.ext (by omega) rfl⟩
  · rintro ⟨u, hu, huv⟩
    have h1 : (n : ℤ) + 1 - u.2 = v.1 := congrArg Prod.fst huv
    have h2 : u.1 = v.2 := congrArg Prod.snd huv
    have hu_eq : (v.2, (n : ℤ) + 1 - v.1) = u := Prod.ext (by omega) (by omega)
    rwa [hu_eq]

/-- `boardRotate90Poly` preserves cardinality. -/
@[simp, grind =] lemma card_boardRotate90Poly (n : ℕ) (P : Finset (ℤ × ℤ)) :
    (boardRotate90Poly n P).card = P.card := by
  rw [boardRotate90Poly_eq_map, Finset.card_map]

/-- `boardRotate90Poly n` is injective on `Finset (ℤ × ℤ)`. -/
lemma boardRotate90Poly_injective (n : ℕ) : Function.Injective (boardRotate90Poly n) := by
  intro P Q hPQ
  ext v
  rw [← boardRotate90_mem_boardRotate90Poly (n := n) (P := P), hPQ,
    boardRotate90_mem_boardRotate90Poly]

/-- Applying `boardRotate90Poly n` four times returns $P$ to itself. -/
@[simp] lemma boardRotate90Poly_four (n : ℕ) (P : Finset (ℤ × ℤ)) :
    (boardRotate90Poly n)^[4] P = P := by
  ext v
  simp [mem_boardRotate90Poly]

/-- `boardRotate90 n` maps `squareBoardFinset n` bijectively onto itself. -/
lemma boardRotate90_mem_squareBoardFinset {n : ℕ} {v : ℤ × ℤ} :
    boardRotate90 n v ∈ squareBoardFinset n ↔ v ∈ squareBoardFinset n := by
  simp only [mem_squareBoardFinset, boardRotate90_def]
  omega

/-- `boardRotate90Poly n P` lies on the $n \times n$ board iff $P$ does. -/
@[simp] lemma boardRotate90Poly_subset_squareBoardFinset {n : ℕ} {P : Finset (ℤ × ℤ)} :
    boardRotate90Poly n P ⊆ squareBoardFinset n ↔ P ⊆ squareBoardFinset n := by
  constructor
  · intro h v hv
    rw [← boardRotate90_mem_squareBoardFinset]
    exact h (boardRotate90_mem_boardRotate90Poly.mpr hv)
  · intro h v hv
    rw [mem_boardRotate90Poly] at hv
    have hv' := h hv
    simp only [mem_squareBoardFinset] at hv' ⊢
    omega

/-- `boardRotate90Poly n` preserves disjointness. -/
@[simp] lemma boardRotate90Poly_disjoint {n : ℕ} {P Q : Finset (ℤ × ℤ)} :
    Disjoint (boardRotate90Poly n P) (boardRotate90Poly n Q) ↔ Disjoint P Q := by
  simp only [Finset.disjoint_left, mem_boardRotate90Poly]
  constructor
  · intro h v hvP hvQ
    exact h (a := boardRotate90 n v) (by simpa [boardRotate90] using hvP)
      (by simpa [boardRotate90] using hvQ)
  · intro h v hvP hvQ
    exact h hvP hvQ

/-- Effect of `boardRotate90Poly n` on a shifted polyomino. -/
lemma boardRotate90Poly_shiftPolyomino (n : ℕ) (P : Finset (ℤ × ℤ)) (c d : ℤ) :
    boardRotate90Poly n (shiftPolyomino P c d) =
      shiftPolyomino (rotatePolyomino P 1) ((n : ℤ) + 1 - d) c := by
  rw [boardRotate90Poly_def, rotatePolyomino_shiftPolyomino, shiftPolyomino_add]
  congr 1 <;> omega

/-- Effect of `boardRotate90Poly n` on a rotated polyomino. -/
lemma boardRotate90Poly_rotatePolyomino (n : ℕ) (P : Finset (ℤ × ℤ)) (m : ℕ) :
    boardRotate90Poly n (rotatePolyomino P m) =
      shiftPolyomino (rotatePolyomino P (m + 1)) (n + 1) 0 := by
  rw [boardRotate90Poly_def, rotatePolyomino_add, add_comm 1 m]

/-- Iterating `boardRotate90Poly n` $k$ times on a shifted-and-rotated copy of $P$ yields a
shifted copy of `rotatePolyomino P (m + k)`. -/
lemma iterate_boardRotate90Poly_shift_rotate (n : ℕ) (P : Finset (ℤ × ℤ)) (m k : ℕ) (c d : ℤ) :
    ∃ c' d' : ℤ,
      (boardRotate90Poly n)^[k] (shiftPolyomino (rotatePolyomino P m) c d) =
        shiftPolyomino (rotatePolyomino P (m + k)) c' d' := by
  induction k generalizing m c d with
  | zero => exact ⟨c, d, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply, boardRotate90Poly_shiftPolyomino, rotatePolyomino_add,
      add_comm 1 m]
    obtain ⟨c', d', h⟩ := ih (m + 1) ((n : ℤ) + 1 - d) c
    refine ⟨c', d', ?_⟩
    rwa [add_assoc, add_comm 1 k] at h

end BoardRotationSymmetry

/-! ### Equivalence relations, valid arrangements, and packings -/

section EquivalenceAndPackings

/-- Two polyominoes $P_1, P_2$ are *fixed equivalent* ($P_1 \approx P_2$) if $P_2 = P_1 + (c, d)$
for some integer shift $(c, d)$. -/
def FixedEquiv (P₁ P₂ : Finset (ℤ × ℤ)) : Prop :=
  ∃ c d : ℤ, P₂ = shiftPolyomino P₁ c d

/-- Definitional unfolding of `FixedEquiv`. -/
lemma fixedEquiv_def (P₁ P₂ : Finset (ℤ × ℤ)) :
    FixedEquiv P₁ P₂ ↔ ∃ c d : ℤ, P₂ = shiftPolyomino P₁ c d := Iff.rfl

/-- Two polyominoes $P_1, P_2$ are *free equivalent* ($P_1 \sim P_2$) if
$P_2 = P_1 R^m + (c, d)$ for some $m \in \mathbb{N}$ and $(c, d) \in \mathbb{Z}^2$. -/
def FreeEquiv (P₁ P₂ : Finset (ℤ × ℤ)) : Prop :=
  ∃ (m : ℕ) (c d : ℤ), P₂ = shiftPolyomino (rotatePolyomino P₁ m) c d

/-- Definitional unfolding of `FreeEquiv`. -/
lemma freeEquiv_def (P₁ P₂ : Finset (ℤ × ℤ)) :
    FreeEquiv P₁ P₂ ↔ ∃ (m : ℕ) (c d : ℤ), P₂ = shiftPolyomino (rotatePolyomino P₁ m) c d := Iff.rfl

/-- Fixed equivalence is reflexive. -/
lemma FixedEquiv.refl (P : Finset (ℤ × ℤ)) : FixedEquiv P P :=
  ⟨0, 0, (shiftPolyomino_zero P).symm⟩

/-- Fixed equivalence is symmetric. -/
lemma FixedEquiv.symm {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) : FixedEquiv P₂ P₁ := by
  obtain ⟨c, d, rfl⟩ := h
  refine ⟨-c, -d, ?_⟩
  rw [shiftPolyomino_add, add_neg_cancel, add_neg_cancel, shiftPolyomino_zero]

/-- Fixed equivalence is transitive. -/
lemma FixedEquiv.trans {P₁ P₂ P₃ : Finset (ℤ × ℤ)}
    (h₁₂ : FixedEquiv P₁ P₂) (h₂₃ : FixedEquiv P₂ P₃) : FixedEquiv P₁ P₃ := by
  obtain ⟨c₁, d₁, rfl⟩ := h₁₂
  obtain ⟨c₂, d₂, rfl⟩ := h₂₃
  exact ⟨c₁ + c₂, d₁ + d₂, shiftPolyomino_add P₁ c₁ d₁ c₂ d₂⟩

/-- `FixedEquiv` is an equivalence relation on `Finset (ℤ × ℤ)`. -/
lemma equivalence_fixedEquiv : Equivalence FixedEquiv where
  refl := FixedEquiv.refl
  symm := FixedEquiv.symm
  trans := FixedEquiv.trans

/-- Fixed equivalence preserves cardinality. -/
lemma FixedEquiv.card_eq {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) :
    P₂.card = P₁.card := by
  obtain ⟨c, d, rfl⟩ := h
  exact card_shiftPolyomino P₁ c d

/-- Fixed equivalence preserves nonemptiness. -/
lemma FixedEquiv.nonempty_iff {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) :
    P₂.Nonempty ↔ P₁.Nonempty := by
  obtain ⟨c, d, rfl⟩ := h
  exact shiftPolyomino_nonempty

/-- Fixed equivalence preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma FixedEquiv.isPolyomino_iff {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) :
    IsPolyomino P₂ ↔ IsPolyomino P₁ := by
  obtain ⟨c, d, rfl⟩ := h
  exact isPolyomino_shiftPolyomino

/-- Fixed equivalence preserves `Combinatorics.Grid.IsNOmino`. -/
lemma FixedEquiv.isNOmino_iff {k : ℕ} {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) :
    IsNOmino k P₂ ↔ IsNOmino k P₁ := by
  obtain ⟨c, d, rfl⟩ := h
  exact isNOmino_shiftPolyomino

/-- Free equivalence is reflexive. -/
lemma FreeEquiv.refl (P : Finset (ℤ × ℤ)) : FreeEquiv P P :=
  ⟨0, 0, 0, by simp⟩

/-- Free equivalence reduces rotation counts to $m < 4$. -/
lemma freeEquiv_iff_exists_fin_four {P₁ P₂ : Finset (ℤ × ℤ)} :
    FreeEquiv P₁ P₂ ↔
      ∃ (m : ℕ), m < 4 ∧ ∃ (c d : ℤ), P₂ = shiftPolyomino (rotatePolyomino P₁ m) c d := by
  constructor
  · rintro ⟨m, c, d, rfl⟩
    exact ⟨m % 4, Nat.mod_lt m (by decide), c, d, by rw [rotatePolyomino_mod_four]⟩
  · rintro ⟨m, _, c, d, rfl⟩
    exact ⟨m, c, d, rfl⟩

/-- Free equivalence is symmetric. -/
lemma FreeEquiv.symm {P₁ P₂ : Finset (ℤ × ℤ)} (h : FreeEquiv P₁ P₂) : FreeEquiv P₂ P₁ := by
  obtain ⟨m, hm, c, d, rfl⟩ := freeEquiv_iff_exists_fin_four.mp h
  obtain ⟨c', d', hc'⟩ :=
    exists_shift_rotatePolyomino_shiftPolyomino (rotatePolyomino P₁ m) (4 - m) c d
  rw [rotatePolyomino_add, Nat.sub_add_cancel (Nat.le_of_lt hm), rotatePolyomino_four] at hc'
  refine ⟨4 - m, -c', -d', ?_⟩
  rw [hc', shiftPolyomino_add, add_neg_cancel, add_neg_cancel, shiftPolyomino_zero]

/-- Free equivalence is transitive. -/
lemma FreeEquiv.trans {P₁ P₂ P₃ : Finset (ℤ × ℤ)}
    (h₁₂ : FreeEquiv P₁ P₂) (h₂₃ : FreeEquiv P₂ P₃) : FreeEquiv P₁ P₃ := by
  obtain ⟨m₁, c₁, d₁, rfl⟩ := h₁₂
  obtain ⟨m₂, c₂, d₂, rfl⟩ := h₂₃
  obtain ⟨c', d', hc'⟩ :=
    exists_shift_rotatePolyomino_shiftPolyomino (rotatePolyomino P₁ m₁) m₂ c₁ d₁
  refine ⟨m₂ + m₁, c' + c₂, d' + d₂, ?_⟩
  rw [hc', shiftPolyomino_add, rotatePolyomino_add]

/-- `FreeEquiv` is an equivalence relation on `Finset (ℤ × ℤ)`. -/
lemma equivalence_freeEquiv : Equivalence FreeEquiv where
  refl := FreeEquiv.refl
  symm := FreeEquiv.symm
  trans := FreeEquiv.trans

/-- Every fixed-equivalent pair is free-equivalent. -/
lemma FixedEquiv.freeEquiv {P₁ P₂ : Finset (ℤ × ℤ)} (h : FixedEquiv P₁ P₂) : FreeEquiv P₁ P₂ := by
  obtain ⟨c, d, rfl⟩ := h
  exact ⟨0, c, d, by simp⟩

/-- Free equivalence preserves cardinality. -/
lemma FreeEquiv.card_eq {P₁ P₂ : Finset (ℤ × ℤ)} (h : FreeEquiv P₁ P₂) : P₂.card = P₁.card := by
  obtain ⟨m, c, d, rfl⟩ := h
  simp

/-- Free equivalence preserves nonemptiness. -/
lemma FreeEquiv.nonempty_iff {P₁ P₂ : Finset (ℤ × ℤ)} (h : FreeEquiv P₁ P₂) :
    P₂.Nonempty ↔ P₁.Nonempty := by
  obtain ⟨m, c, d, rfl⟩ := h
  simp

/-- Free equivalence preserves `Combinatorics.Grid.IsPolyomino`. -/
lemma FreeEquiv.isPolyomino_iff {P₁ P₂ : Finset (ℤ × ℤ)} (h : FreeEquiv P₁ P₂) :
    IsPolyomino P₂ ↔ IsPolyomino P₁ := by
  obtain ⟨m, c, d, rfl⟩ := h
  rw [isPolyomino_shiftPolyomino, isPolyomino_rotatePolyomino]

/-- Free equivalence preserves `Combinatorics.Grid.IsNOmino`. -/
lemma FreeEquiv.isNOmino_iff {k : ℕ} {P₁ P₂ : Finset (ℤ × ℤ)} (h : FreeEquiv P₁ P₂) :
    IsNOmino k P₂ ↔ IsNOmino k P₁ := by
  obtain ⟨m, c, d, rfl⟩ := h
  rw [isNOmino_shiftPolyomino, isNOmino_rotatePolyomino]

/-- Board-centered $90^\circ$ rotation preserves `FreeEquiv`. -/
@[simp] lemma boardRotate90Poly_freeEquiv {n : ℕ} {P Q : Finset (ℤ × ℤ)} :
    FreeEquiv P (boardRotate90Poly n Q) ↔ FreeEquiv P Q := by
  have hstep : ∀ R : Finset (ℤ × ℤ), FreeEquiv R (boardRotate90Poly n R) := fun R ↦
    ⟨1, (n : ℤ) + 1, 0, rfl⟩
  constructor
  · intro h
    have h4 : FreeEquiv (boardRotate90Poly n Q) Q := by
      have h1 := hstep (boardRotate90Poly n Q)
      have h2 := hstep ((boardRotate90Poly n)^[2] Q)
      have h3 := hstep ((boardRotate90Poly n)^[3] Q)
      have h4' : (boardRotate90Poly n)^[4] Q = Q := boardRotate90Poly_four n Q
      change FreeEquiv (boardRotate90Poly n Q) ((boardRotate90Poly n)^[2] Q) at h1
      change FreeEquiv ((boardRotate90Poly n)^[2] Q) ((boardRotate90Poly n)^[3] Q) at h2
      change FreeEquiv ((boardRotate90Poly n)^[3] Q) ((boardRotate90Poly n)^[4] Q) at h3
      rw [h4'] at h3
      exact h1.trans (h2.trans h3)
    exact h.trans h4
  · intro h
    exact h.trans (hstep Q)

/-- A finite collection $\mathbb{P}$ of cell sets is a *valid arrangement* on board $B$ if every
piece lies in $B$ and the pieces are pairwise disjoint. -/
def IsValidArrangement (B : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  (∀ Q ∈ ℙ, Q ⊆ B) ∧ (ℙ : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id

/-- Definitional unfolding of `IsValidArrangement`. -/
lemma isValidArrangement_def (B : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsValidArrangement B ℙ ↔
      (∀ Q ∈ ℙ, Q ⊆ B) ∧ (ℙ : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := Iff.rfl

/-- The empty collection is a valid arrangement on any board. -/
@[simp] lemma isValidArrangement_empty (B : Finset (ℤ × ℤ)) :
    IsValidArrangement B ∅ := by
  simp [isValidArrangement_def]

/-- A singleton $\{Q\}$ is a valid arrangement on $B$ iff $Q \subseteq B$. -/
@[simp] lemma isValidArrangement_singleton (B Q : Finset (ℤ × ℤ)) :
    IsValidArrangement B {Q} ↔ Q ⊆ B := by
  simp [isValidArrangement_def]

/-- Valid arrangements are downward-closed under subsets. -/
lemma IsValidArrangement.subset {B : Finset (ℤ × ℤ)} {ℙ₁ ℙ₂ : Finset (Finset (ℤ × ℤ))}
    (h : IsValidArrangement B ℙ₂) (hsub : ℙ₁ ⊆ ℙ₂) : IsValidArrangement B ℙ₁ :=
  ⟨fun Q hQ ↦ h.1 Q (hsub hQ), h.2.subset hsub⟩

/-- Inserting a new piece $Q \notin \mathbb{P}$ into a valid arrangement preserves validity iff
$Q \subseteq B$ and $Q$ is disjoint from every piece in $\mathbb{P}$. -/
lemma isValidArrangement_insert_of_notMem {B : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} {Q : Finset (ℤ × ℤ)} (hQ : Q ∉ ℙ) :
    IsValidArrangement B (insert Q ℙ) ↔
      IsValidArrangement B ℙ ∧ Q ⊆ B ∧ ∀ R ∈ ℙ, Disjoint Q R := by
  simp only [isValidArrangement_def, Finset.mem_insert, forall_eq_or_imp, Finset.coe_insert,
    Set.pairwiseDisjoint_insert, id_eq]
  constructor
  · rintro ⟨⟨hQB, hℙB⟩, hdisj, hQdisj⟩
    exact ⟨⟨hℙB, hdisj⟩, hQB, fun R hR ↦ hQdisj R hR (fun hRQ ↦ hQ (hRQ ▸ hR))⟩
  · rintro ⟨⟨hℙB, hdisj⟩, hQB, hQdisj⟩
    exact ⟨⟨hQB, hℙB⟩, hdisj, fun R hR _ ↦ hQdisj R hR⟩

/-- A *fixed polyomino set of $P$* is a collection $\mathbb{P}$ whose elements are all fixed
equivalent to $P$. -/
def IsFixedPolyominoSet (P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  ∀ Q ∈ ℙ, FixedEquiv P Q

/-- Definitional unfolding of `IsFixedPolyominoSet`. -/
lemma isFixedPolyominoSet_def (P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFixedPolyominoSet P ℙ ↔ ∀ Q ∈ ℙ, FixedEquiv P Q := Iff.rfl

/-- A *free polyomino set of $P$* is a collection $\mathbb{P}$ whose elements are all free
equivalent to $P$. -/
def IsFreePolyominoSet (P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  ∀ Q ∈ ℙ, FreeEquiv P Q

/-- Definitional unfolding of `IsFreePolyominoSet`. -/
lemma isFreePolyominoSet_def (P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFreePolyominoSet P ℙ ↔ ∀ Q ∈ ℙ, FreeEquiv P Q := Iff.rfl

/-- A *fixed packing of $P$ on $B$* is a maximal valid arrangement of polyominoes fixed equivalent
to $P$. -/
def IsFixedPacking (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  IsFixedPolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
    ∀ Q, FixedEquiv P Q → Q ∉ ℙ → ¬ IsValidArrangement B (insert Q ℙ)

/-- Definitional unfolding of `IsFixedPacking`. -/
lemma isFixedPacking_def (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFixedPacking B P ℙ ↔
      IsFixedPolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
        ∀ Q, FixedEquiv P Q → Q ∉ ℙ → ¬ IsValidArrangement B (insert Q ℙ) := Iff.rfl

/-- A *free packing of $P$ on $B$* is a maximal valid arrangement of polyominoes free equivalent
to $P$. -/
def IsFreePacking (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  IsFreePolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
    ∀ Q, FreeEquiv P Q → Q ∉ ℙ → ¬ IsValidArrangement B (insert Q ℙ)

/-- Definitional unfolding of `IsFreePacking`. -/
lemma isFreePacking_def (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFreePacking B P ℙ ↔
      IsFreePolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
        ∀ Q, FreeEquiv P Q → Q ∉ ℙ → ¬ IsValidArrangement B (insert Q ℙ) := Iff.rfl

/-- For nonempty $P$, `IsFixedPacking B P ℙ` is equivalent to every fixed-equivalent copy on $B$
overlapping some piece in $\mathbb{P}$. -/
lemma isFixedPacking_iff_of_nonempty {B P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFixedPacking B P ℙ ↔
      IsFixedPolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
        ∀ Q, FixedEquiv P Q → Q ⊆ B → ∃ R ∈ ℙ, ¬ Disjoint Q R := by
  refine and_congr_right fun _ ↦ and_congr_right fun hval ↦ ?_
  constructor
  · intro hmax Q hPQ hQB
    by_cases hQ : Q ∈ ℙ
    · refine ⟨Q, hQ, ?_⟩
      rw [Finset.disjoint_self_iff_empty]
      exact (hPQ.nonempty_iff.mpr hP).ne_empty
    · have hnot := hmax Q hPQ hQ
      rw [isValidArrangement_insert_of_notMem hQ] at hnot
      push Not at hnot
      exact hnot hval hQB
  · intro hcov Q hPQ hQ hins
    rw [isValidArrangement_insert_of_notMem hQ] at hins
    obtain ⟨R, hR, hnot⟩ := hcov Q hPQ hins.2.1
    exact hnot (hins.2.2 R hR)

/-- For nonempty $P$, `IsFreePacking B P ℙ` is equivalent to every free-equivalent copy on $B$
overlapping some piece in $\mathbb{P}$. -/
lemma isFreePacking_iff_of_nonempty {B P : Finset (ℤ × ℤ)} (hP : P.Nonempty)
    (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsFreePacking B P ℙ ↔
      IsFreePolyominoSet P ℙ ∧ IsValidArrangement B ℙ ∧
        ∀ Q, FreeEquiv P Q → Q ⊆ B → ∃ R ∈ ℙ, ¬ Disjoint Q R := by
  refine and_congr_right fun _ ↦ and_congr_right fun hval ↦ ?_
  constructor
  · intro hmax Q hPQ hQB
    by_cases hQ : Q ∈ ℙ
    · refine ⟨Q, hQ, ?_⟩
      rw [Finset.disjoint_self_iff_empty]
      exact (hPQ.nonempty_iff.mpr hP).ne_empty
    · have hnot := hmax Q hPQ hQ
      rw [isValidArrangement_insert_of_notMem hQ] at hnot
      push Not at hnot
      exact hnot hval hQB
  · intro hcov Q hPQ hQ hins
    rw [isValidArrangement_insert_of_notMem hQ] at hins
    obtain ⟨R, hR, hnot⟩ := hcov Q hPQ hins.2.1
    exact hnot (hins.2.2 R hR)

/-- Board-centered $90^\circ$ rotation preserves valid arrangements on `squareBoardFinset n`. -/
@[simp] lemma boardRotate90Poly_isValidArrangement {n : ℕ} {ℙ : Finset (Finset (ℤ × ℤ))} :
    IsValidArrangement (squareBoardFinset n) (ℙ.image (boardRotate90Poly n)) ↔
      IsValidArrangement (squareBoardFinset n) ℙ := by
  classical
  simp only [isValidArrangement_def, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, boardRotate90Poly_subset_squareBoardFinset]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h Q₁ hQ₁ Q₂ hQ₂ hne
    have hne' : boardRotate90Poly n Q₁ ≠ boardRotate90Poly n Q₂ :=
      fun heq ↦ hne (boardRotate90Poly_injective n heq)
    have hdisj := h (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hQ₁))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hQ₂)) hne'
    change Disjoint (boardRotate90Poly n Q₁) (boardRotate90Poly n Q₂) at hdisj
    exact boardRotate90Poly_disjoint.mp hdisj
  · intro h R₁ hR₁ R₂ hR₂ hne
    obtain ⟨Q₁, hQ₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hR₁)
    obtain ⟨Q₂, hQ₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hR₂)
    have hne' : Q₁ ≠ Q₂ := fun heq ↦ hne (congrArg (boardRotate90Poly n) heq)
    have hdisj := h hQ₁ hQ₂ hne'
    change Disjoint Q₁ Q₂ at hdisj
    exact boardRotate90Poly_disjoint.mpr hdisj

/-- Board-centered $90^\circ$ rotation preserves `IsFreePolyominoSet`. -/
@[simp] lemma boardRotate90Poly_isFreePolyominoSet {n : ℕ} {P : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} :
    IsFreePolyominoSet P (ℙ.image (boardRotate90Poly n)) ↔ IsFreePolyominoSet P ℙ := by
  simp [isFreePolyominoSet_def]

/-- Board-centered $90^\circ$ rotation preserves `IsFreePacking` on `squareBoardFinset n`. -/
lemma boardRotate90Poly_isFreePacking {n : ℕ} {P : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} (h : IsFreePacking (squareBoardFinset n) P ℙ) :
    IsFreePacking (squareBoardFinset n) P (ℙ.image (boardRotate90Poly n)) := by
  classical
  refine ⟨boardRotate90Poly_isFreePolyominoSet.mpr h.1,
    boardRotate90Poly_isValidArrangement.mpr h.2.1, ?_⟩
  intro Q hPQ hQ hins
  let Q' := (boardRotate90Poly n)^[3] Q
  have hrot : boardRotate90Poly n Q' = Q := by
    have h4 : boardRotate90Poly n ((boardRotate90Poly n)^[3] Q) = (boardRotate90Poly n)^[4] Q :=
      (Function.iterate_succ_apply' (boardRotate90Poly n) 3 Q).symm
    rw [h4, boardRotate90Poly_four]
  have hQ'mem : Q' ∉ ℙ := fun hmem ↦ hQ (Finset.mem_image.mpr ⟨Q', hmem, hrot⟩)
  have hPQ' : FreeEquiv P Q' := by
    have hstep : FreeEquiv P (boardRotate90Poly n Q') := hrot ▸ hPQ
    exact boardRotate90Poly_freeEquiv.mp hstep
  have himg : (insert Q' ℙ).image (boardRotate90Poly n) =
      insert Q (ℙ.image (boardRotate90Poly n)) := by
    rw [Finset.image_insert, hrot]
  have hins' : IsValidArrangement (squareBoardFinset n) (insert Q' ℙ) := by
    rw [← boardRotate90Poly_isValidArrangement (n := n), himg]
    exact hins
  exact h.2.2 Q' hPQ' hQ'mem hins'

/-- Iterating board-centered $90^\circ$ rotation preserves `IsFreePacking` and cardinality. -/
lemma iterate_image_boardRotate90Poly_isFreePacking {n : ℕ} {P : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} (h : IsFreePacking (squareBoardFinset n) P ℙ) (k : ℕ) :
    IsFreePacking (squareBoardFinset n) P ((Finset.image (boardRotate90Poly n))^[k] ℙ) ∧
      ((Finset.image (boardRotate90Poly n))^[k] ℙ).card = ℙ.card := by
  classical
  induction k with
  | zero => exact ⟨h, rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨boardRotate90Poly_isFreePacking ih.1,
      (Finset.card_image_of_injective _ (boardRotate90Poly_injective n)).trans ih.2⟩

/-- **WLOG Unrotated Symmetry Lemma**: given a free packing $\mathbb{P}$ of $P$ on the $n \times n$
board and any $Q \in \mathbb{P}$, rotating the entire board $k$ times produces a free packing
$\mathbb{P}'$ of the same cardinality in which the image of $Q$ is an unrotated shift of $P$. -/
theorem exists_unrotated_freePacking_of_mem {n : ℕ} {P Q : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} (hℙ : IsFreePacking (squareBoardFinset n) P ℙ)
    (hQ : Q ∈ ℙ) :
    ∃ ℙ' : Finset (Finset (ℤ × ℤ)),
      IsFreePacking (squareBoardFinset n) P ℙ' ∧ ℙ'.card = ℙ.card ∧
        ∃ c d : ℤ, shiftPolyomino P c d ∈ ℙ' := by
  classical
  obtain ⟨m, hm, c₀, d₀, rfl⟩ := freeEquiv_iff_exists_fin_four.mp (hℙ.1 Q hQ)
  let k := 4 - m
  obtain ⟨hpack, hcard⟩ := iterate_image_boardRotate90Poly_isFreePacking hℙ k
  obtain ⟨c, d, hrot⟩ :=
    iterate_boardRotate90Poly_shift_rotate n P m k c₀ d₀
  have h4 : m + k = 4 := by omega
  rw [h4, rotatePolyomino_four] at hrot
  refine ⟨(Finset.image (boardRotate90Poly n))^[k] ℙ, hpack, hcard, c, d, ?_⟩
  rw [← hrot]
  clear hpack hcard hrot h4
  induction k with
  | zero => exact hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Finset.mem_image_of_mem (boardRotate90Poly n) ih

/-- If a free packing $\mathbb{P}$ on the $n \times n$ board is nonempty, there is a free packing
of the same cardinality containing an unrotated shift of $P$. -/
theorem exists_unrotated_freePacking_of_nonempty {n : ℕ} {P : Finset (ℤ × ℤ)}
    {ℙ : Finset (Finset (ℤ × ℤ))} (hℙ : IsFreePacking (squareBoardFinset n) P ℙ)
    (hne : ℙ.Nonempty) :
    ∃ ℙ' : Finset (Finset (ℤ × ℤ)),
      IsFreePacking (squareBoardFinset n) P ℙ' ∧ ℙ'.card = ℙ.card ∧
        ∃ c d : ℤ, shiftPolyomino P c d ∈ ℙ' :=
  exists_unrotated_freePacking_of_mem hℙ hne.choose_spec

end EquivalenceAndPackings

/-! ### Clumsy packing numbers and attainability -/

section ClumsyPackingNumbers

/-- The clumsy fixed packing number of $P$ on an arbitrary finite board $B$: the minimum cardinality
of a fixed packing of $P$ on $B$. -/
noncomputable def cpFixedOn (B P : Finset (ℤ × ℤ)) : ℕ :=
  sInf { k : ℕ | ∃ ℙ, IsFixedPacking B P ℙ ∧ ℙ.card = k }

/-- Definitional unfolding of `cpFixedOn`. -/
lemma cpFixedOn_def (B P : Finset (ℤ × ℤ)) :
    cpFixedOn B P = sInf { k : ℕ | ∃ ℙ, IsFixedPacking B P ℙ ∧ ℙ.card = k } := rfl

/-- The clumsy free packing number of $P$ on an arbitrary finite board $B$: the minimum cardinality
of a free packing of $P$ on $B$. -/
noncomputable def cpFreeOn (B P : Finset (ℤ × ℤ)) : ℕ :=
  sInf { k : ℕ | ∃ ℙ, IsFreePacking B P ℙ ∧ ℙ.card = k }

/-- Definitional unfolding of `cpFreeOn`. -/
lemma cpFreeOn_def (B P : Finset (ℤ × ℤ)) :
    cpFreeOn B P = sInf { k : ℕ | ∃ ℙ, IsFreePacking B P ℙ ∧ ℙ.card = k } := rfl

/-- The clumsy fixed packing number $cp^{fix}(P)$ of $P$ on the $|P| \times |P|$ square board. -/
noncomputable def cpFixed (P : Finset (ℤ × ℤ)) : ℕ :=
  cpFixedOn (squareBoardFinset P.card) P

/-- Definitional unfolding of `cpFixed`. -/
lemma cpFixed_def (P : Finset (ℤ × ℤ)) :
    cpFixed P = cpFixedOn (squareBoardFinset P.card) P := rfl

/-- The clumsy free packing number $cp^{free}(P)$ of $P$ on the $|P| \times |P|$ square board. -/
noncomputable def cpFree (P : Finset (ℤ × ℤ)) : ℕ :=
  cpFreeOn (squareBoardFinset P.card) P

/-- Definitional unfolding of `cpFree`. -/
lemma cpFree_def (P : Finset (ℤ × ℤ)) :
    cpFree P = cpFreeOn (squareBoardFinset P.card) P := rfl

/-- A *clumsy fixed packing* of $P$ on $B$ is a fixed packing attaining `cpFixedOn B P`. -/
def IsClumsyFixedPacking (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  IsFixedPacking B P ℙ ∧ ℙ.card = cpFixedOn B P

/-- Definitional unfolding of `IsClumsyFixedPacking`. -/
lemma isClumsyFixedPacking_def (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsClumsyFixedPacking B P ℙ ↔ IsFixedPacking B P ℙ ∧ ℙ.card = cpFixedOn B P := Iff.rfl

/-- A *clumsy free packing* of $P$ on $B$ is a free packing attaining `cpFreeOn B P`. -/
def IsClumsyFreePacking (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) : Prop :=
  IsFreePacking B P ℙ ∧ ℙ.card = cpFreeOn B P

/-- Definitional unfolding of `IsClumsyFreePacking`. -/
lemma isClumsyFreePacking_def (B P : Finset (ℤ × ℤ)) (ℙ : Finset (Finset (ℤ × ℤ))) :
    IsClumsyFreePacking B P ℙ ↔ IsFreePacking B P ℙ ∧ ℙ.card = cpFreeOn B P := Iff.rfl

private lemma exists_maximal_valid_aux (B : Finset (ℤ × ℤ))
    (Pred : Finset (ℤ × ℤ) → Prop) :
    ∀ (m : ℕ) (ℙ : Finset (Finset (ℤ × ℤ))),
      (∀ Q ∈ ℙ, Pred Q) →
      IsValidArrangement B ℙ →
      B.powerset.card - ℙ.card = m →
      ∃ ℙ', (∀ Q ∈ ℙ', Pred Q) ∧ IsValidArrangement B ℙ' ∧
        ∀ Q, Pred Q → Q ∉ ℙ' → ¬ IsValidArrangement B (insert Q ℙ') := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro ℙ hPred hval hm
    by_cases hmax : ∀ Q, Pred Q → Q ∉ ℙ → ¬ IsValidArrangement B (insert Q ℙ)
    · exact ⟨ℙ, hPred, hval, hmax⟩
    · push Not at hmax
      obtain ⟨Q, hQP, hQmem, hQval⟩ := hmax
      have hsub : insert Q ℙ ⊆ B.powerset := by
        intro R hR
        exact Finset.mem_powerset.mpr (hQval.1 R hR)
      have hcard_le : (insert Q ℙ).card ≤ B.powerset.card := Finset.card_le_card hsub
      have hcard_ℙ_le : ℙ.card ≤ B.powerset.card :=
        Finset.card_le_card (fun R hR ↦ Finset.mem_powerset.mpr (hval.1 R hR))
      have hlt : B.powerset.card - (insert Q ℙ).card < m := by
        rw [Finset.card_insert_of_notMem hQmem] at hcard_le ⊢
        omega
      refine ih (B.powerset.card - (insert Q ℙ).card) hlt (insert Q ℙ) ?_ hQval rfl
      intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hRℙ
      · exact hQP
      · exact hPred R hRℙ

/-- Every finite board $B$ admits a fixed packing of $P$. -/
theorem exists_isFixedPacking (B P : Finset (ℤ × ℤ)) :
    ∃ ℙ, IsFixedPacking B P ℙ := by
  have h := exists_maximal_valid_aux B (FixedEquiv P) B.powerset.card ∅
    (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim)
    (isValidArrangement_empty B) (by simp)
  exact h

/-- Every finite board $B$ admits a free packing of $P$. -/
theorem exists_isFreePacking (B P : Finset (ℤ × ℤ)) :
    ∃ ℙ, IsFreePacking B P ℙ := by
  have h := exists_maximal_valid_aux B (FreeEquiv P) B.powerset.card ∅
    (fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim)
    (isValidArrangement_empty B) (by simp)
  exact h

/-- Every finite board $B$ admits a clumsy fixed packing attaining `cpFixedOn B P`. -/
theorem exists_isClumsyFixedPacking (B P : Finset (ℤ × ℤ)) :
    ∃ ℙ, IsClumsyFixedPacking B P ℙ := by
  obtain ⟨ℙ₀, hℙ₀⟩ := exists_isFixedPacking B P
  have hne : { k : ℕ | ∃ ℙ, IsFixedPacking B P ℙ ∧ ℙ.card = k }.Nonempty :=
    ⟨ℙ₀.card, ℙ₀, hℙ₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every finite board $B$ admits a clumsy free packing attaining `cpFreeOn B P`. -/
theorem exists_isClumsyFreePacking (B P : Finset (ℤ × ℤ)) :
    ∃ ℙ, IsClumsyFreePacking B P ℙ := by
  obtain ⟨ℙ₀, hℙ₀⟩ := exists_isFreePacking B P
  have hne : { k : ℕ | ∃ ℙ, IsFreePacking B P ℙ ∧ ℙ.card = k }.Nonempty :=
    ⟨ℙ₀.card, ℙ₀, hℙ₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Upper bound: any fixed packing of $P$ on $B$ bounds `cpFixedOn B P` from above. -/
lemma cpFixedOn_le_of_isFixedPacking {B P : Finset (ℤ × ℤ)} {ℙ : Finset (Finset (ℤ × ℤ))}
    (h : IsFixedPacking B P ℙ) : cpFixedOn B P ≤ ℙ.card :=
  Nat.sInf_le ⟨ℙ, h, rfl⟩

/-- Lower bound: if every fixed packing of $P$ on $B$ has size at least $k$, then
$k \le \mathrm{cpFixedOn}\ B\ P$. -/
lemma le_cpFixedOn_of_forall {B P : Finset (ℤ × ℤ)} {k : ℕ}
    (h : ∀ ℙ, IsFixedPacking B P ℙ → k ≤ ℙ.card) : k ≤ cpFixedOn B P := by
  obtain ⟨ℙ, hℙ, hcard⟩ := exists_isClumsyFixedPacking B P
  rw [← hcard]
  exact h ℙ hℙ

/-- Upper bound: any free packing of $P$ on $B$ bounds `cpFreeOn B P` from above. -/
lemma cpFreeOn_le_of_isFreePacking {B P : Finset (ℤ × ℤ)} {ℙ : Finset (Finset (ℤ × ℤ))}
    (h : IsFreePacking B P ℙ) : cpFreeOn B P ≤ ℙ.card :=
  Nat.sInf_le ⟨ℙ, h, rfl⟩

/-- Lower bound: if every free packing of $P$ on $B$ has size at least $k$, then
$k \le \mathrm{cpFreeOn}\ B\ P$. -/
lemma le_cpFreeOn_of_forall {B P : Finset (ℤ × ℤ)} {k : ℕ}
    (h : ∀ ℙ, IsFreePacking B P ℙ → k ≤ ℙ.card) : k ≤ cpFreeOn B P := by
  obtain ⟨ℙ, hℙ, hcard⟩ := exists_isClumsyFreePacking B P
  rw [← hcard]
  exact h ℙ hℙ

/-- Upper bound for `cpFixed`: any fixed packing on `squareBoardFinset P.card` bounds `cpFixed P`
from above. -/
lemma cpFixed_le_of_isFixedPacking {P : Finset (ℤ × ℤ)} {ℙ : Finset (Finset (ℤ × ℤ))}
    (h : IsFixedPacking (squareBoardFinset P.card) P ℙ) : cpFixed P ≤ ℙ.card :=
  cpFixedOn_le_of_isFixedPacking h

/-- Lower bound for `cpFixed`: if every fixed packing on `squareBoardFinset P.card` has size at
least $k$, then $k \le cp^{fix}(P)$. -/
lemma le_cpFixed_of_forall {P : Finset (ℤ × ℤ)} {k : ℕ}
    (h : ∀ ℙ, IsFixedPacking (squareBoardFinset P.card) P ℙ → k ≤ ℙ.card) : k ≤ cpFixed P :=
  le_cpFixedOn_of_forall h

/-- Upper bound for `cpFree`: any free packing on `squareBoardFinset P.card` bounds `cpFree P`
from above. -/
lemma cpFree_le_of_isFreePacking {P : Finset (ℤ × ℤ)} {ℙ : Finset (Finset (ℤ × ℤ))}
    (h : IsFreePacking (squareBoardFinset P.card) P ℙ) : cpFree P ≤ ℙ.card :=
  cpFreeOn_le_of_isFreePacking h

/-- Lower bound for `cpFree`: if every free packing on `squareBoardFinset P.card` has size at
least $k$, then $k \le cp^{free}(P)$. -/
lemma le_cpFree_of_forall {P : Finset (ℤ × ℤ)} {k : ℕ}
    (h : ∀ ℙ, IsFreePacking (squareBoardFinset P.card) P ℙ → k ≤ ℙ.card) : k ≤ cpFree P :=
  le_cpFreeOn_of_forall h

/-- If a $90^\circ$ rotation of $P$ is fixed equivalent to $P$, then free equivalence and fixed
equivalence to $P$ coincide. -/
lemma freeEquiv_iff_fixedEquiv_of_rotate {P Q : Finset (ℤ × ℤ)}
    (hrot : FixedEquiv (rotatePolyomino P 1) P) : FreeEquiv P Q ↔ FixedEquiv P Q := by
  constructor
  · intro hfree
    obtain ⟨m, c, d, rfl⟩ := hfree
    have hrot_m : ∀ k : ℕ, FixedEquiv P (rotatePolyomino P k) := by
      intro k
      induction k with
      | zero => exact FixedEquiv.refl P
      | succ k ih =>
        obtain ⟨cₖ, dₖ, hk⟩ := ih
        obtain ⟨c₀, d₀, h0⟩ := hrot.symm
        refine ⟨c₀ - dₖ, d₀ + cₖ, ?_⟩
        rw [rotatePolyomino_succ, hk, rotatePolyominoOnce_shiftPolyomino, ← rotatePolyomino_one,
          h0, shiftPolyomino_add]
        have h1 : d₀ + cₖ = cₖ + d₀ := by omega
        have h2 : c₀ - dₖ = c₀ + -dₖ := by omega
        rw [h1, h2]
    exact (hrot_m m).trans ⟨c, d, rfl⟩
  · exact FixedEquiv.freeEquiv

/-- If a $90^\circ$ rotation of $P$ is fixed equivalent to $P$, then the clumsy free and fixed
packing numbers of $P$ on any board $B$ coincide. -/
theorem cpFreeOn_eq_cpFixedOn_of_rotate {B P : Finset (ℤ × ℤ)}
    (hrot : FixedEquiv (rotatePolyomino P 1) P) : cpFreeOn B P = cpFixedOn B P := by
  have hiff : ∀ ℙ, IsFreePacking B P ℙ ↔ IsFixedPacking B P ℙ := by
    intro ℙ
    have hset : IsFreePolyominoSet P ℙ ↔ IsFixedPolyominoSet P ℙ := by
      simp only [isFreePolyominoSet_def, isFixedPolyominoSet_def,
        freeEquiv_iff_fixedEquiv_of_rotate hrot]
    simp only [isFreePacking_def, isFixedPacking_def, hset,
      freeEquiv_iff_fixedEquiv_of_rotate hrot]
  simp only [cpFreeOn_def, cpFixedOn_def, hiff]

/-- If a $90^\circ$ rotation of $P$ is fixed equivalent to $P$, then
$cp^{free}(P) = cp^{fix}(P)$. -/
theorem cpFree_eq_cpFixed_of_rotate {P : Finset (ℤ × ℤ)}
    (hrot : FixedEquiv (rotatePolyomino P 1) P) : cpFree P = cpFixed P :=
  cpFreeOn_eq_cpFixedOn_of_rotate hrot

/-- If $P \subseteq B$, every fixed packing of $P$ on $B$ is nonempty, so
$1 \le \mathrm{cpFixedOn}\ B\ P$. -/
lemma one_le_cpFixedOn_of_subset {B P : Finset (ℤ × ℤ)} (hfit : P ⊆ B) :
    1 ≤ cpFixedOn B P := by
  refine le_cpFixedOn_of_forall fun ℙ hℙ ↦ ?_
  by_contra! hlt
  have h0 : ℙ = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
  subst h0
  exact hℙ.2.2 P (FixedEquiv.refl P) (Finset.notMem_empty P)
    ((isValidArrangement_singleton B P).mpr hfit)

/-- If $P \subseteq B$, every free packing of $P$ on $B$ is nonempty, so
$1 \le \mathrm{cpFreeOn}\ B\ P$. -/
lemma one_le_cpFreeOn_of_subset {B P : Finset (ℤ × ℤ)} (hfit : P ⊆ B) :
    1 ≤ cpFreeOn B P := by
  refine le_cpFreeOn_of_forall fun ℙ hℙ ↦ ?_
  by_contra! hlt
  have h0 : ℙ = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt)
  subst h0
  exact hℙ.2.2 P (FreeEquiv.refl P) (Finset.notMem_empty P)
    ((isValidArrangement_singleton B P).mpr hfit)

/-- If $P$ fits on `squareBoardFinset P.card`, then $1 \le cp^{fix}(P)$. -/
lemma one_le_cpFixed_of_fits {P : Finset (ℤ × ℤ)} (hfit : P ⊆ squareBoardFinset P.card) :
    1 ≤ cpFixed P :=
  one_le_cpFixedOn_of_subset hfit

/-- If $P$ fits on `squareBoardFinset P.card`, then $1 \le cp^{free}(P)$. -/
lemma one_le_cpFree_of_fits {P : Finset (ℤ × ℤ)} (hfit : P ⊆ squareBoardFinset P.card) :
    1 ≤ cpFree P :=
  one_le_cpFreeOn_of_subset hfit

end ClumsyPackingNumbers

end Papers.arxiv_2203_06675
