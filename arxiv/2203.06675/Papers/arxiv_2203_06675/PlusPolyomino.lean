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

public import Papers.arxiv_2203_06675.Basic

/-!
# Clumsy Packing of Plus Polyominoes

This module formalizes Section 3.4 (*Plus Polyominoes*) of Emma Miller, Mitchel O'Connor, and
Nathan Shank, *"Clumsy Packing of Polyominoes in Finite Space"* (`arXiv:2203.06675`). Building on
`Papers.arxiv_2203_06675.Basic`, all results are proved unconditionally in Lean with standard
Lean axioms for every $a \in \mathbb{N}$ (and in particular for the standing positive-integer case
$a \ge 1$).

## Main declarations

- `Papers.arxiv_2203_06675.plusPoly`, `Papers.arxiv_2203_06675.plusPolyAt`: the canonical
  plus polyomino $P_a$ of size $4a + 1$ anchored at $(a + 1, a + 1)$ and its anchored shifts.
- `Papers.arxiv_2203_06675.card_plusPoly`, `Papers.arxiv_2203_06675.isPolyomino_plusPoly`,
  `Papers.arxiv_2203_06675.isNOmino_plusPoly`,
  `Papers.arxiv_2203_06675.plusPoly_subset_squareBoardFinset`,
  `Papers.arxiv_2203_06675.plusPolyAt_subset_squareBoardFinset_iff`,
  `Papers.arxiv_2203_06675.fixedEquiv_plusPoly_iff`: structural properties, board containment,
  and shift classification for $P_a$.
- `Papers.arxiv_2203_06675.rotatePolyominoOnce_plusPoly`,
  `Papers.arxiv_2203_06675.fixedEquiv_rotatePolyomino_plusPoly`,
  `Papers.arxiv_2203_06675.freeEquiv_plusPoly_iff`,
  `Papers.arxiv_2203_06675.cpFree_plusPoly_eq_cpFixed`: $90^\circ$ rotational symmetry of $P_a$
  and equality of its clumsy free and fixed packing numbers.
- `Papers.arxiv_2203_06675.plusPolyAt_center_blocks_vertical_run`,
  `Papers.arxiv_2203_06675.plusPolyAt_center_not_disjoint`,
  `Papers.arxiv_2203_06675.isFixedPacking_plusPoly`,
  `Papers.arxiv_2203_06675.isFreePacking_plusPoly`,
  `Papers.arxiv_2203_06675.cpFixed_plusPoly`, `Papers.arxiv_2203_06675.cpFree_plusPoly`:
  single-piece clumsy packing centered at $(2a + 1, 2a + 1)$ on the $(4a + 1) \times (4a + 1)$
  board, giving $cp^{fix}(P_a) = cp^{free}(P_a) = 1$.

## Source correspondence

- `PolyPaperMarch2022.tex` (Section 3.4, *Plus Polyominoes*):
  - Definition (`def:plus polyomino`): `plusPoly`, `plusPolyAt`, `card_plusPoly`,
    `isPolyomino_plusPoly`, `isNOmino_plusPoly`, `plusPoly_subset_squareBoardFinset`,
    `plusPolyAt_subset_squareBoardFinset_iff`, `fixedEquiv_plusPoly_iff`.
  - Rotational symmetry (`cpFree = cpFixed`): `rotatePolyominoOnce_plusPoly`,
    `fixedEquiv_rotatePolyomino_plusPoly`, `freeEquiv_plusPoly_iff`,
    `cpFree_plusPoly_eq_cpFixed`.
  - Main theorem (`thm:cp of plus polyomino is 1`): `plusPolyAt_center_blocks_vertical_run`,
    `plusPolyAt_center_not_disjoint`, `isFixedPacking_plusPoly`, `isFreePacking_plusPoly`,
    `cpFixed_plusPoly`, `cpFree_plusPoly`.

## Formalization Notes

None for Section 3.4.
-/

@[expose] public section

namespace Papers.arxiv_2203_06675

open Combinatorics.Grid

/-! ### Definition and basic properties of plus polyominoes -/

section PlusDef

/-- The canonical plus polyomino
$P_a = \{C_{i, a + 1} : 1 \le i \le 2a + 1\} \cup \{C_{a + 1, j} : 1 \le j \le 2a + 1\}$,
having size $4a + 1$ and anchor $C_{a + 1, a + 1}$. -/
def plusPoly (a : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {(a : ℤ) + 1}) ∪
    ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1))

/-- Definitional unfolding of `plusPoly`. -/
lemma plusPoly_def (a : ℕ) :
    plusPoly a =
      (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {(a : ℤ) + 1}) ∪
        ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)) := rfl

/-- Membership characterization for `plusPoly`. -/
@[simp, grind =] lemma mem_plusPoly {a : ℕ} {v : ℤ × ℤ} :
    v ∈ plusPoly a ↔
      (1 ≤ v.1 ∧ v.1 ≤ 2 * (a : ℤ) + 1 ∧ v.2 = (a : ℤ) + 1) ∨
        (v.1 = (a : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ 2 * (a : ℤ) + 1) := by
  simp only [plusPoly_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- The anchor $(a + 1, a + 1)$ always belongs to `plusPoly a`. -/
lemma anchor_mem_plusPoly (a : ℕ) : ((a : ℤ) + 1, (a : ℤ) + 1) ∈ plusPoly a := by
  rw [mem_plusPoly]
  exact Or.inl ⟨by omega, by omega, rfl⟩

/-- Every `plusPoly a` is nonempty. -/
@[simp] lemma plusPoly_nonempty (a : ℕ) : (plusPoly a).Nonempty :=
  ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩

/-- The cardinality of `plusPoly a` is $4a + 1$. -/
@[simp, grind =] lemma card_plusPoly (a : ℕ) : (plusPoly a).card = 4 * a + 1 := by
  let H : Finset (ℤ × ℤ) := Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {(a : ℤ) + 1}
  let V : Finset (ℤ × ℤ) := {(a : ℤ) + 1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)
  have hinter : H ∩ V = {((a : ℤ) + 1, (a : ℤ) + 1)} := by
    ext v
    simp only [H, V, Finset.mem_inter, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton,
      Prod.ext_iff]
    omega
  have hH : H.card = 2 * a + 1 := by
    simp only [H, Finset.card_product, Finset.card_singleton, mul_one, Int.card_Icc]
    omega
  have hV : V.card = 2 * a + 1 := by
    simp only [V, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
    omega
  have hcard := Finset.card_union_add_card_inter H V
  have hunion : H ∪ V = plusPoly a := rfl
  rw [hunion, hinter, Finset.card_singleton, hH, hV] at hcard
  omega

private lemma plusPoly_reachable_left (a : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (plusPoly a)).Reachable
      ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩
      ⟨((a : ℤ) + 1 - d, (a : ℤ) + 1), mem_plusPoly.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => by
    refine (plusPoly_reachable_left a d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]
    dsimp
    omega

private lemma plusPoly_reachable_right (a : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (plusPoly a)).Reachable
      ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩
      ⟨((a : ℤ) + 1 + d, (a : ℤ) + 1), mem_plusPoly.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => by
    refine (plusPoly_reachable_right a d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]
    dsimp
    omega

private lemma plusPoly_reachable_up (a : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (plusPoly a)).Reachable
      ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩
      ⟨((a : ℤ) + 1, (a : ℤ) + 1 - d), mem_plusPoly.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => by
    refine (plusPoly_reachable_up a d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]
    dsimp
    omega

private lemma plusPoly_reachable_down (a : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (plusPoly a)).Reachable
      ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩
      ⟨((a : ℤ) + 1, (a : ℤ) + 1 + d), mem_plusPoly.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => by
    refine (plusPoly_reachable_down a d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable ?_)
    rw [polyominoGraph_adj, gridGraphZ2_adj]
    dsimp
    omega

/-- Every `plusPoly a` is a connected polyomino. -/
lemma isPolyomino_plusPoly (a : ℕ) : IsPolyomino (plusPoly a) := by
  refine ⟨plusPoly_nonempty a,
    { preconnected := fun u v ↦ ?_,
      nonempty := ⟨⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩⟩ }⟩
  have hroot : ∀ w : plusPoly a,
      (polyominoGraph (plusPoly a)).Reachable
        ⟨((a : ℤ) + 1, (a : ℤ) + 1), anchor_mem_plusPoly a⟩ w := by
    rintro ⟨⟨i, j⟩, hw⟩
    rcases mem_plusPoly.mp hw with ⟨hi1, hi2, rfl⟩ | ⟨rfl, hj1, hj2⟩
    · by_cases hle : i ≤ (a : ℤ) + 1
      · have h := plusPoly_reachable_left a ((a : ℤ) + 1 - i).toNat (by omega)
        convert h using 2
        ext <;> omega
      · have h := plusPoly_reachable_right a (i - ((a : ℤ) + 1)).toNat (by omega)
        convert h using 2
        ext <;> omega
    · by_cases hle : j ≤ (a : ℤ) + 1
      · have h := plusPoly_reachable_up a ((a : ℤ) + 1 - j).toNat (by omega)
        convert h using 2
        ext <;> omega
      · have h := plusPoly_reachable_down a (j - ((a : ℤ) + 1)).toNat (by omega)
        convert h using 2
        ext <;> omega
  exact (hroot u).symm.trans (hroot v)

/-- Every `plusPoly a` is a $(4a + 1)$-omino. -/
lemma isNOmino_plusPoly (a : ℕ) : IsNOmino (4 * a + 1) (plusPoly a) :=
  ⟨isPolyomino_plusPoly a, card_plusPoly a⟩

/-- `plusPoly a` fits inside any $n \times n$ board with $2a + 1 \le n$. -/
lemma plusPoly_subset_squareBoardFinset_of_le {a n : ℕ} (hn : 2 * a + 1 ≤ n) :
    plusPoly a ⊆ squareBoardFinset n := by
  intro v hv
  rw [mem_plusPoly] at hv
  rw [mem_squareBoardFinset]
  omega

/-- `plusPoly a` fits inside the $(4a + 1) \times (4a + 1)$ square board. -/
lemma plusPoly_subset_squareBoardFinset_size (a : ℕ) :
    plusPoly a ⊆ squareBoardFinset (4 * a + 1) :=
  plusPoly_subset_squareBoardFinset_of_le (by omega)

/-- `plusPoly a` fits inside `squareBoardFinset (plusPoly a).card`. -/
lemma plusPoly_subset_squareBoardFinset (a : ℕ) :
    plusPoly a ⊆ squareBoardFinset (plusPoly a).card := by
  rw [card_plusPoly]
  exact plusPoly_subset_squareBoardFinset_size a

/-- Every plus polyomino has clumsy fixed packing number at least $1$. -/
lemma one_le_cpFixed_plusPoly (a : ℕ) : 1 ≤ cpFixed (plusPoly a) :=
  one_le_cpFixed_of_fits (plusPoly_subset_squareBoardFinset a)

/-- Every plus polyomino has clumsy free packing number at least $1$. -/
lemma one_le_cpFree_plusPoly (a : ℕ) : 1 ≤ cpFree (plusPoly a) :=
  one_le_cpFree_of_fits (plusPoly_subset_squareBoardFinset a)

/-- The shifted copy of `plusPoly a` whose anchor lies at cell $(x, y)$. -/
def plusPolyAt (a : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (plusPoly a) (x - ((a : ℤ) + 1)) (y - ((a : ℤ) + 1))

/-- Definitional unfolding of `plusPolyAt`. -/
lemma plusPolyAt_def (a : ℕ) (x y : ℤ) :
    plusPolyAt a x y =
      shiftPolyomino (plusPoly a) (x - ((a : ℤ) + 1)) (y - ((a : ℤ) + 1)) := rfl

/-- Membership characterization for `plusPolyAt`. -/
@[simp, grind =] lemma mem_plusPolyAt {a : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ plusPolyAt a x y ↔
      (x - (a : ℤ) ≤ v.1 ∧ v.1 ≤ x + (a : ℤ) ∧ v.2 = y) ∨
        (v.1 = x ∧ y - (a : ℤ) ≤ v.2 ∧ v.2 ≤ y + (a : ℤ)) := by
  simp only [plusPolyAt_def, mem_shiftPolyomino, mem_plusPoly]
  omega

/-- Every `plusPolyAt a x y` has cardinality $4a + 1$. -/
@[simp, grind =] lemma card_plusPolyAt (a : ℕ) (x y : ℤ) :
    (plusPolyAt a x y).card = 4 * a + 1 := by
  rw [plusPolyAt_def, card_shiftPolyomino, card_plusPoly]

/-- The anchor $(x, y)$ belongs to `plusPolyAt a x y`. -/
lemma anchor_mem_plusPolyAt (a : ℕ) (x y : ℤ) : (x, y) ∈ plusPolyAt a x y := by
  rw [mem_plusPolyAt]
  exact Or.inl ⟨by omega, by omega, rfl⟩

/-- Every `plusPolyAt a x y` is nonempty. -/
@[simp] lemma plusPolyAt_nonempty (a : ℕ) (x y : ℤ) : (plusPolyAt a x y).Nonempty :=
  ⟨(x, y), anchor_mem_plusPolyAt a x y⟩

/-- Every anchored copy `plusPolyAt a x y` is a connected polyomino. -/
lemma isPolyomino_plusPolyAt (a : ℕ) (x y : ℤ) : IsPolyomino (plusPolyAt a x y) :=
  isPolyomino_shiftPolyomino.mpr (isPolyomino_plusPoly a)

/-- Every anchored copy `plusPolyAt a x y` is a $(4a + 1)$-omino. -/
lemma isNOmino_plusPolyAt (a : ℕ) (x y : ℤ) : IsNOmino (4 * a + 1) (plusPolyAt a x y) :=
  isNOmino_shiftPolyomino.mpr (isNOmino_plusPoly a)

/-- Anchoring `plusPoly a` at $(a + 1, a + 1)$ recovers `plusPoly a`. -/
lemma plusPolyAt_base (a : ℕ) :
    plusPolyAt a ((a : ℤ) + 1) ((a : ℤ) + 1) = plusPoly a := by
  ext v
  simp only [mem_plusPolyAt, mem_plusPoly]
  omega

/-- Shifting `plusPolyAt a x y` by $(c, d)$ shifts its anchor to $(x + c, y + d)$. -/
lemma shiftPolyomino_plusPolyAt (a : ℕ) (x y c d : ℤ) :
    shiftPolyomino (plusPolyAt a x y) c d = plusPolyAt a (x + c) (y + d) := by
  rw [plusPolyAt_def, plusPolyAt_def, shiftPolyomino_add]
  congr 1 <;> omega

/-- Every `plusPolyAt a x y` is fixed equivalent to `plusPoly a`. -/
lemma fixedEquiv_plusPoly_plusPolyAt (a : ℕ) (x y : ℤ) :
    FixedEquiv (plusPoly a) (plusPolyAt a x y) :=
  ⟨x - ((a : ℤ) + 1), y - ((a : ℤ) + 1), rfl⟩

/-- Exact characterization of fixed-equivalent copies of `plusPoly a` via `plusPolyAt`. -/
lemma fixedEquiv_plusPoly_iff {a : ℕ} {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (plusPoly a) Q ↔ ∃ x y : ℤ, Q = plusPolyAt a x y := by
  constructor
  · rintro ⟨c, d, rfl⟩
    refine ⟨c + (a : ℤ) + 1, d + (a : ℤ) + 1, ?_⟩
    rw [plusPolyAt_def]
    congr 1 <;> omega
  · rintro ⟨x, y, rfl⟩
    exact fixedEquiv_plusPoly_plusPolyAt a x y

/-- The anchor $(x, y)$ uniquely determines `plusPolyAt a x y`. -/
lemma plusPolyAt_eq_iff {a : ℕ} {x₁ y₁ x₂ y₂ : ℤ} :
    plusPolyAt a x₁ y₁ = plusPolyAt a x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro heq
    have hL1 : (x₁ - (a : ℤ), y₁) ∈ plusPolyAt a x₂ y₂ :=
      heq ▸ mem_plusPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)
    have hR1 : (x₁ + (a : ℤ), y₁) ∈ plusPolyAt a x₂ y₂ :=
      heq ▸ mem_plusPolyAt.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)
    have hD1 : (x₁, y₁ - (a : ℤ)) ∈ plusPolyAt a x₂ y₂ :=
      heq ▸ mem_plusPolyAt.mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)
    have hU1 : (x₁, y₁ + (a : ℤ)) ∈ plusPolyAt a x₂ y₂ :=
      heq ▸ mem_plusPolyAt.mpr (Or.inr ⟨rfl, by omega, le_rfl⟩)
    rw [mem_plusPolyAt] at hL1 hR1 hD1 hU1
    rcases hL1 with ⟨_, _, hy1⟩ | ⟨hx1, _, _⟩ <;>
      rcases hR1 with ⟨_, _, hy2⟩ | ⟨hx2, _, _⟩ <;>
      rcases hD1 with ⟨_, _, hy3⟩ | ⟨hx3, _, _⟩ <;>
      rcases hU1 with ⟨_, _, hy4⟩ | ⟨hx4, _, _⟩ <;>
      omega
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Board-containment characterization for `plusPolyAt a x y` on an arbitrary $n \times n$
board. -/
lemma plusPolyAt_subset_squareBoardFinset_on_iff {a n : ℕ} {x y : ℤ} :
    plusPolyAt a x y ⊆ squareBoardFinset n ↔
      (a : ℤ) + 1 ≤ x ∧ x + (a : ℤ) ≤ (n : ℤ) ∧ (a : ℤ) + 1 ≤ y ∧ y + (a : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro hsub
    have hL := mem_squareBoardFinset.mp
      (@hsub (x - (a : ℤ), y) (mem_plusPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have hR := mem_squareBoardFinset.mp
      (@hsub (x + (a : ℤ), y) (mem_plusPolyAt.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    have hU := mem_squareBoardFinset.mp
      (@hsub (x, y - (a : ℤ)) (mem_plusPolyAt.mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)))
    have hD := mem_squareBoardFinset.mp
      (@hsub (x, y + (a : ℤ)) (mem_plusPolyAt.mpr (Or.inr ⟨rfl, by omega, le_rfl⟩)))
    omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨i, j⟩ hv
    rw [mem_squareBoardFinset]
    rcases mem_plusPolyAt.mp hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Board-containment characterization for `plusPolyAt a x y` on the $(4a + 1) \times (4a + 1)$
board. -/
lemma plusPolyAt_subset_squareBoardFinset_iff {a : ℕ} {x y : ℤ} :
    plusPolyAt a x y ⊆ squareBoardFinset (plusPoly a).card ↔
      (a : ℤ) + 1 ≤ x ∧ x ≤ 3 * (a : ℤ) + 1 ∧ (a : ℤ) + 1 ≤ y ∧ y ≤ 3 * (a : ℤ) + 1 := by
  rw [card_plusPoly, plusPolyAt_subset_squareBoardFinset_on_iff]
  omega

end PlusDef

/-! ### 90-degree rotational invariance (`cpFree = cpFixed`) -/

section PlusSymmetry

/-- Rotating `plusPoly a` clockwise by $90^\circ$ shifts `plusPoly a` by $(-2a - 2, 0)$. -/
lemma rotatePolyominoOnce_plusPoly (a : ℕ) :
    rotatePolyominoOnce (plusPoly a) = shiftPolyomino (plusPoly a) (-2 * (a : ℤ) - 2) 0 := by
  ext v
  simp only [mem_rotatePolyominoOnce, mem_shiftPolyomino, mem_plusPoly]
  omega

/-- Rotating `plusPoly a` once via `rotatePolyomino` shifts `plusPoly a` by $(-2a - 2, 0)$. -/
lemma rotatePolyomino_one_plusPoly (a : ℕ) :
    rotatePolyomino (plusPoly a) 1 = shiftPolyomino (plusPoly a) (-2 * (a : ℤ) - 2) 0 :=
  rotatePolyominoOnce_plusPoly a

/-- Rotating `plusPoly a` twice via `rotatePolyomino` shifts `plusPoly a` by
$(-2a - 2, -2a - 2)$. -/
lemma rotatePolyomino_two_plusPoly (a : ℕ) :
    rotatePolyomino (plusPoly a) 2 =
      shiftPolyomino (plusPoly a) (-2 * (a : ℤ) - 2) (-2 * (a : ℤ) - 2) := by
  ext v
  simp only [mem_rotatePolyomino_two, mem_shiftPolyomino, mem_plusPoly]
  omega

/-- Rotating `plusPoly a` three times via `rotatePolyomino` shifts `plusPoly a` by
$(0, -2a - 2)$. -/
lemma rotatePolyomino_three_plusPoly (a : ℕ) :
    rotatePolyomino (plusPoly a) 3 = shiftPolyomino (plusPoly a) 0 (-2 * (a : ℤ) - 2) := by
  ext v
  simp only [mem_rotatePolyomino_three, mem_shiftPolyomino, mem_plusPoly]
  omega

/-- A $90^\circ$ clockwise rotation of `plusPoly a` is fixed equivalent to `plusPoly a`. -/
lemma fixedEquiv_rotatePolyomino_plusPoly (a : ℕ) :
    FixedEquiv (rotatePolyomino (plusPoly a) 1) (plusPoly a) := by
  refine ⟨2 * (a : ℤ) + 2, 0, ?_⟩
  rw [rotatePolyomino_one_plusPoly, shiftPolyomino_add]
  have h1 : (-2 * (a : ℤ) - 2) + (2 * (a : ℤ) + 2) = 0 := by omega
  have h2 : (0 : ℤ) + 0 = 0 := rfl
  rw [h1, h2, shiftPolyomino_zero]

/-- `plusPoly a` is invariant under $90^\circ$ clockwise rotation on its $(2a + 1) \times
(2a + 1)$ bounding box. -/
lemma boardRotate90Poly_plusPoly (a : ℕ) :
    boardRotate90Poly (2 * a + 1) (plusPoly a) = plusPoly a := by
  ext v
  simp only [mem_boardRotate90Poly, mem_plusPoly]
  omega

/-- Board-centered $90^\circ$ rotation on an $n \times n$ board sends `plusPolyAt a x y` to
`plusPolyAt a (n + 1 - y) x`. -/
lemma boardRotate90Poly_plusPolyAt (a n : ℕ) (x y : ℤ) :
    boardRotate90Poly n (plusPolyAt a x y) = plusPolyAt a ((n : ℤ) + 1 - y) x := by
  ext v
  simp only [mem_boardRotate90Poly, mem_plusPolyAt]
  omega

/-- Free equivalence and fixed equivalence to `plusPoly a` coincide. -/
lemma freeEquiv_plusPoly_iff {a : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (plusPoly a) Q ↔ FixedEquiv (plusPoly a) Q :=
  freeEquiv_iff_fixedEquiv_of_rotate (fixedEquiv_rotatePolyomino_plusPoly a)

/-- Exact classification of free-equivalent copies of `plusPoly a` via `plusPolyAt`. -/
lemma freeEquiv_plusPoly_iff_exists {a : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (plusPoly a) Q ↔ ∃ x y : ℤ, Q = plusPolyAt a x y :=
  freeEquiv_plusPoly_iff.trans fixedEquiv_plusPoly_iff

/-- Every $90^\circ$-multiple rotation of `plusPoly a` is fixed equivalent to `plusPoly a`. -/
lemma fixedEquiv_plusPoly_rotatePolyomino (a m : ℕ) :
    FixedEquiv (plusPoly a) (rotatePolyomino (plusPoly a) m) :=
  freeEquiv_plusPoly_iff.mp ⟨m, 0, 0, by simp⟩

/-- The clumsy free and fixed packing numbers of `plusPoly a` coincide on every board $B$. -/
theorem cpFreeOn_plusPoly_eq_cpFixedOn (B : Finset (ℤ × ℤ)) (a : ℕ) :
    cpFreeOn B (plusPoly a) = cpFixedOn B (plusPoly a) :=
  cpFreeOn_eq_cpFixedOn_of_rotate (fixedEquiv_rotatePolyomino_plusPoly a)

/-- The clumsy free and fixed packing numbers of `plusPoly a` coincide on the
$(4a + 1) \times (4a + 1)$ board. -/
theorem cpFree_plusPoly_eq_cpFixed (a : ℕ) :
    cpFree (plusPoly a) = cpFixed (plusPoly a) :=
  cpFree_eq_cpFixed_of_rotate (fixedEquiv_rotatePolyomino_plusPoly a)

end PlusSymmetry

/-! ### Clumsy packing number of plus polyominoes (`cp = 1`) -/

section PlusPacking

/-- No board-fitting copy `plusPolyAt a x y` on the $(4a + 1) \times (4a + 1)$ board can place
its anchor in the leftmost $a$ columns, rightmost $a$ columns, top $a$ rows, or bottom $a$
rows. -/
lemma plusPolyAt_anchor_bounds_of_subset {a : ℕ} {x y : ℤ}
    (hsub : plusPolyAt a x y ⊆ squareBoardFinset (plusPoly a).card) :
    (a : ℤ) + 1 ≤ x ∧ x ≤ 3 * (a : ℤ) + 1 ∧ (a : ℤ) + 1 ≤ y ∧ y ≤ 3 * (a : ℤ) + 1 :=
  plusPolyAt_subset_squareBoardFinset_iff.mp hsub

/-- The centered copy `plusPolyAt a (2a + 1) (2a + 1)` fits on the $(4a + 1) \times (4a + 1)$
board. -/
lemma plusPolyAt_center_subset_board (a : ℕ) :
    plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1) ⊆ squareBoardFinset (plusPoly a).card := by
  rw [plusPolyAt_subset_squareBoardFinset_iff]
  omega

/-- On the $(4a + 1) \times (4a + 1)$ board with `plusPolyAt a (2a + 1) (2a + 1)` placed, any
vertical run of $2a + 1$ empty cells in column $i$ can occur only in the leftmost $a$ columns or
rightmost $a$ columns. -/
lemma plusPolyAt_center_blocks_vertical_run {a : ℕ} {i j₁ j₂ : ℤ}
    (hj1 : 1 ≤ j₁) (hj2 : j₂ ≤ 4 * (a : ℤ) + 1) (hlen : 2 * (a : ℤ) ≤ j₂ - j₁)
    (hempty : ∀ j : ℤ, j₁ ≤ j → j ≤ j₂ →
      (i, j) ∉ plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)) :
    i ≤ (a : ℤ) ∨ 3 * (a : ℤ) + 2 ≤ i := by
  have hmid : (i, 2 * (a : ℤ) + 1) ∉ plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1) :=
    hempty (2 * (a : ℤ) + 1) (by omega) (by omega)
  rw [mem_plusPolyAt] at hmid
  push Not at hmid
  rcases hmid with ⟨hhor, _⟩
  by_contra! hband
  exact (hhor (by omega) (by omega)) rfl

/-- Every board-fitting copy `plusPolyAt a x y` on the $(4a + 1) \times (4a + 1)$ board meets
the centered copy `plusPolyAt a (2a + 1) (2a + 1)` (in particular at $(2a + 1, y)$ and at
$(x, 2a + 1)$). -/
lemma plusPolyAt_center_not_disjoint {a : ℕ} {x y : ℤ}
    (hsub : plusPolyAt a x y ⊆ squareBoardFinset (plusPoly a).card) :
    ¬ Disjoint (plusPolyAt a x y) (plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)) := by
  obtain ⟨hx1, hx2, hy1, hy2⟩ := plusPolyAt_anchor_bounds_of_subset hsub
  intro hdisj
  have hempty : ∀ j : ℤ, y - (a : ℤ) ≤ j → j ≤ y + (a : ℤ) →
      (x, j) ∉ plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1) := fun j hj1 hj2 ↦
    Finset.disjoint_left.mp hdisj (mem_plusPolyAt.mpr (Or.inr ⟨rfl, hj1, hj2⟩))
  have hcol := plusPolyAt_center_blocks_vertical_run (by omega) (by omega) (by omega) hempty
  omega

/-- The singleton `{plusPolyAt a (2a + 1) (2a + 1)}` is a fixed packing of `plusPoly a` on the
$(4a + 1) \times (4a + 1)$ board. -/
theorem isFixedPacking_plusPoly (a : ℕ) :
    IsFixedPacking (squareBoardFinset (plusPoly a).card) (plusPoly a)
      {plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)} := by
  rw [isFixedPacking_iff_of_nonempty (plusPoly_nonempty a)]
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ
    rw [Finset.mem_singleton.mp hQ]
    exact fixedEquiv_plusPoly_plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)
  · exact (isValidArrangement_singleton _ _).mpr (plusPolyAt_center_subset_board a)
  · intro Q hPQ hQB
    obtain ⟨x, y, rfl⟩ := fixedEquiv_plusPoly_iff.mp hPQ
    exact ⟨plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1), Finset.mem_singleton_self _,
      plusPolyAt_center_not_disjoint hQB⟩

/-- The singleton `{plusPolyAt a (2a + 1) (2a + 1)}` is a free packing of `plusPoly a` on the
$(4a + 1) \times (4a + 1)$ board. -/
theorem isFreePacking_plusPoly (a : ℕ) :
    IsFreePacking (squareBoardFinset (plusPoly a).card) (plusPoly a)
      {plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)} := by
  have hfix := isFixedPacking_plusPoly a
  rw [isFixedPacking_iff_of_nonempty (plusPoly_nonempty a)] at hfix
  rw [isFreePacking_iff_of_nonempty (plusPoly_nonempty a)]
  refine ⟨?_, hfix.2.1, ?_⟩
  · intro Q hQ
    exact (hfix.1 Q hQ).freeEquiv
  · intro Q hPQ hQB
    exact hfix.2.2 Q (freeEquiv_plusPoly_iff.mp hPQ) hQB

/-- For every plus polyomino $P_a$, the clumsy fixed packing number is $1$. -/
theorem cpFixed_plusPoly (a : ℕ) : cpFixed (plusPoly a) = 1 := by
  have hle : cpFixed (plusPoly a) ≤ 1 := by
    simpa [Finset.card_singleton] using
      cpFixed_le_of_isFixedPacking (isFixedPacking_plusPoly a)
  have hge : 1 ≤ cpFixed (plusPoly a) := one_le_cpFixed_plusPoly a
  omega

/-- For every plus polyomino $P_a$, the clumsy free packing number is $1$. -/
theorem cpFree_plusPoly (a : ℕ) : cpFree (plusPoly a) = 1 := by
  rw [cpFree_plusPoly_eq_cpFixed, cpFixed_plusPoly]

/-- The singleton `{plusPolyAt a (2a + 1) (2a + 1)}` is a clumsy fixed packing of `plusPoly a`
on the $(4a + 1) \times (4a + 1)$ board. -/
theorem isClumsyFixedPacking_plusPoly (a : ℕ) :
    IsClumsyFixedPacking (squareBoardFinset (plusPoly a).card) (plusPoly a)
      {plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)} := by
  refine ⟨isFixedPacking_plusPoly a, ?_⟩
  rw [Finset.card_singleton]
  exact (cpFixed_plusPoly a).symm

/-- The singleton `{plusPolyAt a (2a + 1) (2a + 1)}` is a clumsy free packing of `plusPoly a`
on the $(4a + 1) \times (4a + 1)$ board. -/
theorem isClumsyFreePacking_plusPoly (a : ℕ) :
    IsClumsyFreePacking (squareBoardFinset (plusPoly a).card) (plusPoly a)
      {plusPolyAt a (2 * (a : ℤ) + 1) (2 * (a : ℤ) + 1)} := by
  refine ⟨isFreePacking_plusPoly a, ?_⟩
  rw [Finset.card_singleton]
  exact (cpFree_plusPoly a).symm

end PlusPacking

end Papers.arxiv_2203_06675
