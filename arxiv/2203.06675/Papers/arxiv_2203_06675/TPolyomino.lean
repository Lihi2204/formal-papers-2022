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
# Clumsy Packing of T Polyominoes

This module formalizes Section 3.3 (*$T$ Polyominoes*) of Emma Miller, Mitchel O'Connor, and
Nathan Shank, *"Clumsy Packing of Polyominoes in Finite Space"* (`arXiv:2203.06675`). Building on
`Papers.arxiv_2203_06675.Basic`, it develops:

- **Canonical $T$ polyominoes and their $90^\circ$ rotations**: `tPoly`, `tPolyAt`, `tRot1`,
  `tRot2`, `tRot3`, and the anchored forms `tRot1At`, `tRot2At`, `tRot3At`, together with
  cardinality, `IsPolyomino` / `IsNOmino` verification, board-containment characterizations,
  board-rotation orbits, and complete inverse characterizations of `FixedEquiv` and `FreeEquiv`.
- **Fixed clumsy packing numbers**:
  - `cpFixed_tPoly_le`: for $1 \le a$, $1 \le b$, and $b \le 2a$,
    $cp^{fix}(T_{a,b}) = \lceil (2a + 1) / (2b + 1) \rceil_+ = (2a + 1 + 2b) / (2b + 1)$.
  - `cpFixed_tPoly_gt`: for $1 \le a$ and $2a < b$,
    $cp^{fix}(T_{a,b}) = \lceil (b + 1) / (2a + 1) \rceil_+ = (b + 1 + 2a) / (2a + 1)$.
- **Free clumsy packing numbers**:
  - `cpFree_tPoly_diag`: for $1 \le a$, $cp^{free}(T_{a,a}) = 2$.
  - `cpFree_tPoly_bounds`: for $1 \le a$ and $1 \le b$,
    $2 \le cp^{free}(T_{a,b}) \le 4$.
  - `isFreePacking_t43FreePackingSet` and `cpFree_tPoly_four_three_le`: the explicit
    three-piece free packing of $T_{4,3}$ on the $12 \times 12$ board, giving
    $cp^{free}(T_{4,3}) \le 3$.

## Main declarations

- `Papers.arxiv_2203_06675.tPoly`, `Papers.arxiv_2203_06675.tPolyAt`
- `Papers.arxiv_2203_06675.tRot1`, `Papers.arxiv_2203_06675.tRot2`,
  `Papers.arxiv_2203_06675.tRot3`
- `Papers.arxiv_2203_06675.tRot1At`, `Papers.arxiv_2203_06675.tRot2At`,
  `Papers.arxiv_2203_06675.tRot3At`
- `Papers.arxiv_2203_06675.freeEquiv_tPoly_iff`
- `Papers.arxiv_2203_06675.cpFixed_tPoly_le`, `Papers.arxiv_2203_06675.cpFixed_tPoly_le_nat`
- `Papers.arxiv_2203_06675.cpFixed_tPoly_gt`, `Papers.arxiv_2203_06675.cpFixed_tPoly_gt_nat`
- `Papers.arxiv_2203_06675.cpFree_tPoly_diag`, `Papers.arxiv_2203_06675.cpFree_tPoly_bounds`
- `Papers.arxiv_2203_06675.t43FreePackingSet`,
  `Papers.arxiv_2203_06675.isFreePacking_t43FreePackingSet`,
  `Papers.arxiv_2203_06675.cpFree_tPoly_four_three_le`
- `Papers.arxiv_2203_06675.tPolyAt_clamp_sub_one_overlap`,
  `Papers.arxiv_2203_06675.tPolyAt_diag_anchor_overlap_tRot1At`

## Source correspondence

- `PolyPaperMarch2022.tex` (Section 3.3, *$T$ Polyominoes*):
  - `\label{def:T polyomino}` and lines 450–455: `tPoly`, `tPolyAt`, `tRot1`, `tRot2`, `tRot3`,
    `tRot1At`, `tRot2At`, `tRot3At`, `freeEquiv_tPoly_iff`
  - `\label{thm:fixed T polyomino b leq 2a}`: `cpFixed_tPoly_le`, `cpFixed_tPoly_le_nat`
  - `\label{thm:fixed T polyomino b > 2a}`: `cpFixed_tPoly_gt`, `cpFixed_tPoly_gt_nat`
  - `\label{thm:free T polyomino a=b}`: `cpFree_tPoly_diag`
  - `\label{thm:free T polyomino bounds}`: `cpFree_tPoly_bounds`
  - Line 566 ($T_{4,3}$ example): `t43FreePackingSet`, `isFreePacking_t43FreePackingSet`,
    `cpFree_tPoly_four_three_le`

## Formalization Notes

Two proof-step slips occur in Section 3.3 of `arXiv:2203.06675` (neither affects the theorem
statements themselves, which are all true and proved unconditionally here):

1. **Proof of `\label{thm:fixed T polyomino b leq 2a}` (line 482)**: When adding a final copy of
   $T_{a,b}$ on an $n \times n$ board ($n = 2a + b + 1$) under $n \bmod (2b + 1) \ge b + 1$, the
   proof places its anchor at $C_{\lfloor b/2\rfloor + a + 1, n - (b + 1)}$. Whenever
   $n \equiv b + 1 \pmod{2b + 1}$ (for instance $a = 3, b = 1, n = 8$ or $a = 5, b = 2, n = 13$),
   the preceding piece in the arithmetic progression has anchor row $n - (2b + 1)$ and stem
   reaching row $n - (b + 1)$, so the added piece overlaps it at
   $C_{\lfloor b/2\rfloor + a + 1, n - (b + 1)}$ (`tPolyAt_clamp_sub_one_overlap`). Clamping the
   final anchor row to $n - b = 2a + 1$ instead yields a valid disjoint maximal packing.
2. **Proof of `\label{thm:free T polyomino a=b}` (line 524)**: On the $n \times n$ board
   ($n = 3a + 1$) with a single unrotated $T_{a,a}$ leaving column $n$ empty, the proof asserts
   that the anchor must lie in the first $a + 1$ rows and places $TR_{a,a}$ at $C_{n, 2a + 1}$.
   In fact valid anchor rows reach $2a + 1$: for example when $a = 1$ ($n = 4$), `tPolyAt 1 1 2 3`
   leaves column $4$ empty, has anchor row $3 > a + 1 = 2$, and intersects `tRot1At 1 1 4 3` at
   $C_{3, 3}$ (`tPolyAt_diag_anchor_overlap_tRot1At`). Placing $TR_{a,a}$ at $C_{n, a + 1}$
   whenever $y > a + 1$ repairs the step.
-/

@[expose] public section

namespace Papers.arxiv_2203_06675

open Combinatorics.Grid

/-! ### Canonical T polyominoes and anchored shifts -/

section TDefinition

/-- The canonical $T_{a,b}$ polyomino: a horizontal bar of length $2a + 1$ in row $1$ together
with a vertical stem of length $b$ in column $a + 1$, having anchor $(a + 1, 1)$. -/
def tPoly (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {1}) ∪ ({(a : ℤ) + 1} ×ˢ Finset.Icc 2 ((b : ℤ) + 1))

/-- Definitional unfolding of `tPoly`. -/
lemma tPoly_def (a b : ℕ) : tPoly a b =
    (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {1}) ∪
      ({(a : ℤ) + 1} ×ˢ Finset.Icc 2 ((b : ℤ) + 1)) := rfl

/-- Membership characterization for `tPoly`. -/
@[simp, grind =] lemma mem_tPoly {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ tPoly a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ 2 * (a : ℤ) + 1 ∧ v.2 = 1) ∨
        (v.1 = (a : ℤ) + 1 ∧ 2 ≤ v.2 ∧ v.2 ≤ (b : ℤ) + 1) := by
  simp only [tPoly_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- The cardinality of `tPoly a b` is $2a + b + 1$. -/
@[simp, grind =] lemma card_tPoly (a b : ℕ) : (tPoly a b).card = 2 * a + b + 1 := by
  rw [tPoly_def, Finset.card_union_of_disjoint]
  · rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_singleton,
      mul_one, one_mul, Int.card_Icc, Int.card_Icc]; omega
  · rw [Finset.disjoint_left]; intro v hv₁ hv₂
    simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton] at hv₁ hv₂; omega

/-- The anchor $(a + 1, 1)$ always belongs to `tPoly a b`. -/
lemma anchor_mem_tPoly (a b : ℕ) : ((a : ℤ) + 1, 1) ∈ tPoly a b := by rw [mem_tPoly]; left; omega

/-- Every `tPoly a b` is nonempty. -/
@[simp] lemma tPoly_nonempty (a b : ℕ) : (tPoly a b).Nonempty :=
  ⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩

private lemma tPoly_reachable_left (a b : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (tPoly a b)).Reachable ⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩
      ⟨((a : ℤ) + 1 - d, 1), mem_tPoly.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => (tPoly_reachable_left a b d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega))

private lemma tPoly_reachable_right (a b : ℕ) : ∀ (d : ℕ) (_ : d ≤ a),
    (polyominoGraph (tPoly a b)).Reachable ⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩
      ⟨((a : ℤ) + 1 + d, 1), mem_tPoly.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => (tPoly_reachable_right a b d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega))

private lemma tPoly_reachable_down (a b : ℕ) : ∀ (d : ℕ) (_ : d ≤ b),
    (polyominoGraph (tPoly a b)).Reachable ⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩
      ⟨((a : ℤ) + 1, 1 + d), by
        rw [mem_tPoly]; rcases eq_or_ne d 0 with rfl | _ <;> [left; right] <;> omega⟩
  | 0, _ => SimpleGraph.Reachable.refl _
  | d + 1, hd => (tPoly_reachable_down a b d (Nat.le_of_succ_le hd)).trans
      (SimpleGraph.Adj.reachable (by rw [polyominoGraph_adj, gridGraphZ2_adj]; dsimp; omega))

/-- Every `tPoly a b` is a valid connected polyomino. -/
lemma isPolyomino_tPoly (a b : ℕ) : IsPolyomino (tPoly a b) := by
  refine ⟨tPoly_nonempty a b,
    { preconnected := fun u v ↦ ?_, nonempty := ⟨⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩⟩ }⟩
  have hroot : ∀ w : tPoly a b,
      (polyominoGraph (tPoly a b)).Reachable ⟨((a : ℤ) + 1, 1), anchor_mem_tPoly a b⟩ w := by
    rintro ⟨⟨i, j⟩, hw⟩
    rcases mem_tPoly.mp hw with ⟨hi1, hi2, rfl⟩ | ⟨rfl, hj1, hj2⟩
    · by_cases hle : i ≤ (a : ℤ) + 1
      · have h := tPoly_reachable_left a b ((a : ℤ) + 1 - i).toNat (by omega)
        convert h using 2; exact Prod.ext (by omega) rfl
      · have h := tPoly_reachable_right a b (i - ((a : ℤ) + 1)).toNat (by omega)
        convert h using 2; exact Prod.ext (by omega) rfl
    · have h := tPoly_reachable_down a b (j - 1).toNat (by omega)
      convert h using 2; exact Prod.ext rfl (by omega)
  exact (hroot u).symm.trans (hroot v)

/-- Every `tPoly a b` is a $(2a + b + 1)$-omino. -/
lemma isNOmino_tPoly (a b : ℕ) : IsNOmino (2 * a + b + 1) (tPoly a b) :=
  ⟨isPolyomino_tPoly a b, card_tPoly a b⟩

/-- The shifted copy of `tPoly a b` whose anchor lies at $(x, y)$. -/
def tPolyAt (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (tPoly a b) (x - ((a : ℤ) + 1)) (y - 1)

/-- Definitional unfolding of `tPolyAt`. -/
lemma tPolyAt_def (a b : ℕ) (x y : ℤ) :
    tPolyAt a b x y = shiftPolyomino (tPoly a b) (x - ((a : ℤ) + 1)) (y - 1) := rfl

/-- Membership characterization for `tPolyAt`. -/
@[simp, grind =] lemma mem_tPolyAt {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ tPolyAt a b x y ↔
      (x - (a : ℤ) ≤ v.1 ∧ v.1 ≤ x + (a : ℤ) ∧ v.2 = y) ∨
        (v.1 = x ∧ y + 1 ≤ v.2 ∧ v.2 ≤ y + (b : ℤ)) := by
  simp only [tPolyAt_def, mem_shiftPolyomino, mem_tPoly]; omega

/-- Every `tPolyAt a b x y` has cardinality $2a + b + 1$. -/
@[simp, grind =] lemma card_tPolyAt (a b : ℕ) (x y : ℤ) :
    (tPolyAt a b x y).card = 2 * a + b + 1 := by
  rw [tPolyAt_def, card_shiftPolyomino, card_tPoly]

/-- The anchor $(x, y)$ belongs to `tPolyAt a b x y`. -/
lemma anchor_mem_tPolyAt (a b : ℕ) (x y : ℤ) : (x, y) ∈ tPolyAt a b x y := by
  rw [mem_tPolyAt]; left; omega

/-- Every `tPolyAt a b x y` is nonempty. -/
@[simp] lemma tPolyAt_nonempty (a b : ℕ) (x y : ℤ) : (tPolyAt a b x y).Nonempty :=
  ⟨(x, y), anchor_mem_tPolyAt a b x y⟩

/-- Every `tPolyAt a b x y` is fixed equivalent to `tPoly a b`. -/
lemma fixedEquiv_tPoly_tPolyAt (a b : ℕ) (x y : ℤ) :
    FixedEquiv (tPoly a b) (tPolyAt a b x y) := ⟨x - ((a : ℤ) + 1), y - 1, rfl⟩

/-- `tPolyAt a b ((a : ℤ) + 1) 1` recovers `tPoly a b`. -/
lemma tPolyAt_base (a b : ℕ) : tPolyAt a b ((a : ℤ) + 1) 1 = tPoly a b := by
  ext v; simp only [mem_tPolyAt, mem_tPoly]; omega

/-- Exact characterization of fixed-equivalent copies of `tPoly a b` in terms of `tPolyAt`. -/
lemma fixedEquiv_tPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FixedEquiv (tPoly a b) Q ↔ ∃ x y : ℤ, Q = tPolyAt a b x y := by
  constructor
  · rintro ⟨c, d, rfl⟩; refine ⟨c + (a : ℤ) + 1, d + 1, ?_⟩
    rw [tPolyAt_def]; congr 1 <;> omega
  · rintro ⟨x, y, rfl⟩; exact fixedEquiv_tPoly_tPolyAt a b x y

/-- Board-containment characterization for `tPolyAt a b x y` on an $n \times n$ board. -/
lemma tPolyAt_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    tPolyAt a b x y ⊆ squareBoardFinset n ↔
      (a : ℤ) + 1 ≤ x ∧ x + (a : ℤ) ≤ (n : ℤ) ∧ 1 ≤ y ∧ y + (b : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro hsub
    have hL := mem_squareBoardFinset.mp
      (@hsub (x - a, y) (mem_tPolyAt.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have hR := mem_squareBoardFinset.mp
      (@hsub (x + a, y) (mem_tPolyAt.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    rcases eq_or_ne b 0 with rfl | _
    · omega
    · have hB := mem_squareBoardFinset.mp
        (@hsub (x, y + b) (mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, le_rfl⟩)))
      omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨i, j⟩ hv
    rw [mem_squareBoardFinset]; rcases mem_tPolyAt.mp hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Board-containment characterization for `tPolyAt a b x y` on the $(2a + b + 1) \times
(2a + b + 1)$ board. -/
lemma tPolyAt_subset_board_iff {a b : ℕ} {x y : ℤ} :
    tPolyAt a b x y ⊆ squareBoardFinset (tPoly a b).card ↔
      (a : ℤ) + 1 ≤ x ∧ x ≤ (a : ℤ) + (b : ℤ) + 1 ∧ 1 ≤ y ∧ y ≤ 2 * (a : ℤ) + 1 := by
  rw [tPolyAt_subset_squareBoardFinset_iff, card_tPoly]; omega

/-- The canonical polyomino `tPoly a b` always fits on `squareBoardFinset (tPoly a b).card`. -/
lemma tPoly_subset_board (a b : ℕ) : tPoly a b ⊆ squareBoardFinset (tPoly a b).card := by
  conv_lhs => rw [← tPolyAt_base a b]
  rw [tPolyAt_subset_board_iff]; omega

end TDefinition

/-! ### Explicit 90-degree rotations and free-equivalence classification -/

section TRotations

/-- The $90^\circ$ clockwise rotation $TR_{a,b}$ of `tPoly a b`, with anchor $(b + 1, a + 1)$. -/
def tRot1 (a b : ℕ) : Finset (ℤ × ℤ) :=
  ({(b : ℤ) + 1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)) ∪ (Finset.Icc 1 (b : ℤ) ×ˢ {(a : ℤ) + 1})

/-- Definitional unfolding of `tRot1`. -/
lemma tRot1_def (a b : ℕ) : tRot1 a b =
    ({(b : ℤ) + 1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)) ∪
      (Finset.Icc 1 (b : ℤ) ×ˢ {(a : ℤ) + 1}) := rfl

/-- Membership characterization for `tRot1`. -/
@[simp, grind =] lemma mem_tRot1 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ tRot1 a b ↔
      (v.1 = (b : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ 2 * (a : ℤ) + 1) ∨
        (1 ≤ v.1 ∧ v.1 ≤ (b : ℤ) ∧ v.2 = (a : ℤ) + 1) := by
  simp only [tRot1_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- `tRot1 a b` is a shift of `rotatePolyomino (tPoly a b) 1`. -/
lemma tRot1_eq_shift_rotate (a b : ℕ) :
    tRot1 a b = shiftPolyomino (rotatePolyomino (tPoly a b) 1) ((b : ℤ) + 2) 0 := by
  ext v; simp only [mem_tRot1, mem_shiftPolyomino, mem_rotatePolyomino_one, mem_tPoly]; omega

/-- `tRot1 a b` is fixed equivalent to `rotatePolyomino (tPoly a b) 1`. -/
lemma fixedEquiv_rotate_one_tRot1 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (tPoly a b) 1) (tRot1 a b) :=
  ⟨(b : ℤ) + 2, 0, tRot1_eq_shift_rotate a b⟩

/-- The $180^\circ$ clockwise rotation $TR^2_{a,b}$ of `tPoly a b`, with anchor
$(a + 1, b + 1)$. -/
def tRot2 (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {(b : ℤ) + 1}) ∪ ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 (b : ℤ))

/-- Definitional unfolding of `tRot2`. -/
lemma tRot2_def (a b : ℕ) : tRot2 a b =
    (Finset.Icc 1 (2 * (a : ℤ) + 1) ×ˢ {(b : ℤ) + 1}) ∪
      ({(a : ℤ) + 1} ×ˢ Finset.Icc 1 (b : ℤ)) := rfl

/-- Membership characterization for `tRot2`. -/
@[simp, grind =] lemma mem_tRot2 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ tRot2 a b ↔
      (1 ≤ v.1 ∧ v.1 ≤ 2 * (a : ℤ) + 1 ∧ v.2 = (b : ℤ) + 1) ∨
        (v.1 = (a : ℤ) + 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ (b : ℤ)) := by
  simp only [tRot2_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- `tRot2 a b` is a shift of `rotatePolyomino (tPoly a b) 2`. -/
lemma tRot2_eq_shift_rotate (a b : ℕ) :
    tRot2 a b =
      shiftPolyomino (rotatePolyomino (tPoly a b) 2) (2 * (a : ℤ) + 2) ((b : ℤ) + 2) := by
  ext v; simp only [mem_tRot2, mem_shiftPolyomino, mem_rotatePolyomino_two, mem_tPoly]; omega

/-- `tRot2 a b` is fixed equivalent to `rotatePolyomino (tPoly a b) 2`. -/
lemma fixedEquiv_rotate_two_tRot2 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (tPoly a b) 2) (tRot2 a b) :=
  ⟨2 * (a : ℤ) + 2, (b : ℤ) + 2, tRot2_eq_shift_rotate a b⟩

/-- The $270^\circ$ clockwise rotation $TR^3_{a,b}$ of `tPoly a b`, with anchor $(1, a + 1)$. -/
def tRot3 (a b : ℕ) : Finset (ℤ × ℤ) :=
  ({1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)) ∪ (Finset.Icc 2 ((b : ℤ) + 1) ×ˢ {(a : ℤ) + 1})

/-- Definitional unfolding of `tRot3`. -/
lemma tRot3_def (a b : ℕ) : tRot3 a b =
    ({1} ×ˢ Finset.Icc 1 (2 * (a : ℤ) + 1)) ∪ (Finset.Icc 2 ((b : ℤ) + 1) ×ˢ {(a : ℤ) + 1}) := rfl

/-- Membership characterization for `tRot3`. -/
@[simp, grind =] lemma mem_tRot3 {a b : ℕ} {v : ℤ × ℤ} :
    v ∈ tRot3 a b ↔
      (v.1 = 1 ∧ 1 ≤ v.2 ∧ v.2 ≤ 2 * (a : ℤ) + 1) ∨
        (2 ≤ v.1 ∧ v.1 ≤ (b : ℤ) + 1 ∧ v.2 = (a : ℤ) + 1) := by
  simp only [tRot3_def, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_singleton, and_assoc]

/-- `tRot3 a b` is a shift of `rotatePolyomino (tPoly a b) 3`. -/
lemma tRot3_eq_shift_rotate (a b : ℕ) :
    tRot3 a b = shiftPolyomino (rotatePolyomino (tPoly a b) 3) 0 (2 * (a : ℤ) + 2) := by
  ext v; simp only [mem_tRot3, mem_shiftPolyomino, mem_rotatePolyomino_three, mem_tPoly]; omega

/-- `tRot3 a b` is fixed equivalent to `rotatePolyomino (tPoly a b) 3`. -/
lemma fixedEquiv_rotate_three_tRot3 (a b : ℕ) :
    FixedEquiv (rotatePolyomino (tPoly a b) 3) (tRot3 a b) :=
  ⟨0, 2 * (a : ℤ) + 2, tRot3_eq_shift_rotate a b⟩

/-- The shifted copy of $TR_{a,b}$ whose anchor lies at $(x, y)$. -/
def tRot1At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (tRot1 a b) (x - ((b : ℤ) + 1)) (y - ((a : ℤ) + 1))

/-- Definitional unfolding of `tRot1At`. -/
lemma tRot1At_def (a b : ℕ) (x y : ℤ) :
    tRot1At a b x y = shiftPolyomino (tRot1 a b) (x - ((b : ℤ) + 1)) (y - ((a : ℤ) + 1)) := rfl

/-- Membership characterization for `tRot1At`. -/
@[simp, grind =] lemma mem_tRot1At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ tRot1At a b x y ↔
      (v.1 = x ∧ y - (a : ℤ) ≤ v.2 ∧ v.2 ≤ y + (a : ℤ)) ∨
        (x - (b : ℤ) ≤ v.1 ∧ v.1 ≤ x - 1 ∧ v.2 = y) := by
  simp only [tRot1At_def, mem_shiftPolyomino, mem_tRot1]; omega

/-- Every `tRot1At a b x y` is nonempty. -/
@[simp] lemma tRot1At_nonempty (a b : ℕ) (x y : ℤ) : (tRot1At a b x y).Nonempty :=
  ⟨(x, y), mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩

/-- Board-containment characterization for `tRot1At a b x y` on an $n \times n$ board. -/
lemma tRot1At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    tRot1At a b x y ⊆ squareBoardFinset n ↔
      (b : ℤ) + 1 ≤ x ∧ x ≤ (n : ℤ) ∧ (a : ℤ) + 1 ≤ y ∧ y + (a : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro hsub
    have hT := mem_squareBoardFinset.mp
      (@hsub (x, y - a) (mem_tRot1At.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩)))
    have hB := mem_squareBoardFinset.mp
      (@hsub (x, y + a) (mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, le_rfl⟩)))
    rcases eq_or_ne b 0 with rfl | _
    · omega
    · have hL := mem_squareBoardFinset.mp
        (@hsub (x - b, y) (mem_tRot1At.mpr (Or.inr ⟨le_rfl, by omega, rfl⟩)))
      omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨i, j⟩ hv
    rw [mem_squareBoardFinset]; rcases mem_tRot1At.mp hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Board-containment characterization for `tRot1At a b x y` on the $(2a + b + 1) \times
(2a + b + 1)$ board. -/
lemma tRot1At_subset_board_iff {a b : ℕ} {x y : ℤ} :
    tRot1At a b x y ⊆ squareBoardFinset (tPoly a b).card ↔
      (b : ℤ) + 1 ≤ x ∧ x ≤ 2 * (a : ℤ) + (b : ℤ) + 1 ∧
        (a : ℤ) + 1 ≤ y ∧ y ≤ (a : ℤ) + (b : ℤ) + 1 := by
  rw [tRot1At_subset_squareBoardFinset_iff, card_tPoly]; omega

/-- The shifted copy of $TR^2_{a,b}$ whose anchor lies at $(x, y)$. -/
def tRot2At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (tRot2 a b) (x - ((a : ℤ) + 1)) (y - ((b : ℤ) + 1))

/-- Definitional unfolding of `tRot2At`. -/
lemma tRot2At_def (a b : ℕ) (x y : ℤ) :
    tRot2At a b x y = shiftPolyomino (tRot2 a b) (x - ((a : ℤ) + 1)) (y - ((b : ℤ) + 1)) := rfl

/-- Membership characterization for `tRot2At`. -/
@[simp, grind =] lemma mem_tRot2At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ tRot2At a b x y ↔
      (x - (a : ℤ) ≤ v.1 ∧ v.1 ≤ x + (a : ℤ) ∧ v.2 = y) ∨
        (v.1 = x ∧ y - (b : ℤ) ≤ v.2 ∧ v.2 ≤ y - 1) := by
  simp only [tRot2At_def, mem_shiftPolyomino, mem_tRot2]; omega

/-- Every `tRot2At a b x y` is nonempty. -/
@[simp] lemma tRot2At_nonempty (a b : ℕ) (x y : ℤ) : (tRot2At a b x y).Nonempty :=
  ⟨(x, y), mem_tRot2At.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩

/-- Board-containment characterization for `tRot2At a b x y` on an $n \times n$ board. -/
lemma tRot2At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    tRot2At a b x y ⊆ squareBoardFinset n ↔
      (a : ℤ) + 1 ≤ x ∧ x + (a : ℤ) ≤ (n : ℤ) ∧ (b : ℤ) + 1 ≤ y ∧ y ≤ (n : ℤ) := by
  constructor
  · intro hsub
    have hL := mem_squareBoardFinset.mp
      (@hsub (x - a, y) (mem_tRot2At.mpr (Or.inl ⟨le_rfl, by omega, rfl⟩)))
    have hR := mem_squareBoardFinset.mp
      (@hsub (x + a, y) (mem_tRot2At.mpr (Or.inl ⟨by omega, le_rfl, rfl⟩)))
    rcases eq_or_ne b 0 with rfl | _
    · omega
    · have hT := mem_squareBoardFinset.mp
        (@hsub (x, y - b) (mem_tRot2At.mpr (Or.inr ⟨rfl, le_rfl, by omega⟩)))
      omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨i, j⟩ hv
    rw [mem_squareBoardFinset]; rcases mem_tRot2At.mp hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Board-containment characterization for `tRot2At a b x y` on the $(2a + b + 1) \times
(2a + b + 1)$ board. -/
lemma tRot2At_subset_board_iff {a b : ℕ} {x y : ℤ} :
    tRot2At a b x y ⊆ squareBoardFinset (tPoly a b).card ↔
      (a : ℤ) + 1 ≤ x ∧ x ≤ (a : ℤ) + (b : ℤ) + 1 ∧
        (b : ℤ) + 1 ≤ y ∧ y ≤ 2 * (a : ℤ) + (b : ℤ) + 1 := by
  rw [tRot2At_subset_squareBoardFinset_iff, card_tPoly]; omega

/-- The shifted copy of $TR^3_{a,b}$ whose anchor lies at $(x, y)$. -/
def tRot3At (a b : ℕ) (x y : ℤ) : Finset (ℤ × ℤ) :=
  shiftPolyomino (tRot3 a b) (x - 1) (y - ((a : ℤ) + 1))

/-- Definitional unfolding of `tRot3At`. -/
lemma tRot3At_def (a b : ℕ) (x y : ℤ) :
    tRot3At a b x y = shiftPolyomino (tRot3 a b) (x - 1) (y - ((a : ℤ) + 1)) := rfl

/-- Membership characterization for `tRot3At`. -/
@[simp, grind =] lemma mem_tRot3At {a b : ℕ} {x y : ℤ} {v : ℤ × ℤ} :
    v ∈ tRot3At a b x y ↔
      (v.1 = x ∧ y - (a : ℤ) ≤ v.2 ∧ v.2 ≤ y + (a : ℤ)) ∨
        (x + 1 ≤ v.1 ∧ v.1 ≤ x + (b : ℤ) ∧ v.2 = y) := by
  simp only [tRot3At_def, mem_shiftPolyomino, mem_tRot3]; omega

/-- Every `tRot3At a b x y` is nonempty. -/
@[simp] lemma tRot3At_nonempty (a b : ℕ) (x y : ℤ) : (tRot3At a b x y).Nonempty :=
  ⟨(x, y), mem_tRot3At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩

/-- Board-containment characterization for `tRot3At a b x y` on an $n \times n$ board. -/
lemma tRot3At_subset_squareBoardFinset_iff {a b n : ℕ} {x y : ℤ} :
    tRot3At a b x y ⊆ squareBoardFinset n ↔
      1 ≤ x ∧ x + (b : ℤ) ≤ (n : ℤ) ∧ (a : ℤ) + 1 ≤ y ∧ y + (a : ℤ) ≤ (n : ℤ) := by
  constructor
  · intro hsub
    have hT := mem_squareBoardFinset.mp
      (@hsub (x, y - a) (mem_tRot3At.mpr (Or.inl ⟨rfl, le_rfl, by omega⟩)))
    have hB := mem_squareBoardFinset.mp
      (@hsub (x, y + a) (mem_tRot3At.mpr (Or.inl ⟨rfl, by omega, le_rfl⟩)))
    rcases eq_or_ne b 0 with rfl | _
    · omega
    · have hR := mem_squareBoardFinset.mp
        (@hsub (x + b, y) (mem_tRot3At.mpr (Or.inr ⟨by omega, le_rfl, rfl⟩)))
      omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩ ⟨i, j⟩ hv
    rw [mem_squareBoardFinset]; rcases mem_tRot3At.mp hv with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega

/-- Board-containment characterization for `tRot3At a b x y` on the $(2a + b + 1) \times
(2a + b + 1)$ board. -/
lemma tRot3At_subset_board_iff {a b : ℕ} {x y : ℤ} :
    tRot3At a b x y ⊆ squareBoardFinset (tPoly a b).card ↔
      1 ≤ x ∧ x ≤ 2 * (a : ℤ) + 1 ∧ (a : ℤ) + 1 ≤ y ∧ y ≤ (a : ℤ) + (b : ℤ) + 1 := by
  rw [tRot3At_subset_squareBoardFinset_iff, card_tPoly]; omega

/-- Every `tPolyAt a b x y` is free equivalent to `tPoly a b`. -/
lemma freeEquiv_tPoly_tPolyAt (a b : ℕ) (x y : ℤ) :
    FreeEquiv (tPoly a b) (tPolyAt a b x y) := (fixedEquiv_tPoly_tPolyAt a b x y).freeEquiv

/-- Every `tRot1At a b x y` is free equivalent to `tPoly a b`. -/
lemma freeEquiv_tPoly_tRot1At (a b : ℕ) (x y : ℤ) : FreeEquiv (tPoly a b) (tRot1At a b x y) := by
  refine ⟨1, x + 1, y - ((a : ℤ) + 1), ?_⟩
  rw [tRot1At_def, tRot1_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega

/-- Every `tRot2At a b x y` is free equivalent to `tPoly a b`. -/
lemma freeEquiv_tPoly_tRot2At (a b : ℕ) (x y : ℤ) : FreeEquiv (tPoly a b) (tRot2At a b x y) := by
  refine ⟨2, x + (a : ℤ) + 1, y + 1, ?_⟩
  rw [tRot2At_def, tRot2_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega

/-- Every `tRot3At a b x y` is free equivalent to `tPoly a b`. -/
lemma freeEquiv_tPoly_tRot3At (a b : ℕ) (x y : ℤ) : FreeEquiv (tPoly a b) (tRot3At a b x y) := by
  refine ⟨3, x - 1, y + (a : ℤ) + 1, ?_⟩
  rw [tRot3At_def, tRot3_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega

/-- Complete classification of polyominoes free equivalent to `tPoly a b`. -/
theorem freeEquiv_tPoly_iff {a b : ℕ} {Q : Finset (ℤ × ℤ)} :
    FreeEquiv (tPoly a b) Q ↔
      (∃ x y : ℤ, Q = tPolyAt a b x y) ∨ (∃ x y : ℤ, Q = tRot1At a b x y) ∨
        (∃ x y : ℤ, Q = tRot2At a b x y) ∨ (∃ x y : ℤ, Q = tRot3At a b x y) := by
  constructor
  · intro h; obtain ⟨m, hm, c, d, rfl⟩ := freeEquiv_iff_exists_fin_four.mp h
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl
    · left; rw [rotatePolyomino_zero]; exact fixedEquiv_tPoly_iff.mp ⟨c, d, rfl⟩
    · right; left; refine ⟨c - 1, d + (a : ℤ) + 1, ?_⟩
      rw [tRot1At_def, tRot1_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega
    · right; right; left; refine ⟨c - ((a : ℤ) + 1), d - 1, ?_⟩
      rw [tRot2At_def, tRot2_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega
    · right; right; right; refine ⟨c + 1, d - ((a : ℤ) + 1), ?_⟩
      rw [tRot3At_def, tRot3_eq_shift_rotate, shiftPolyomino_add]; congr 1 <;> omega
  · rintro (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
    · exact freeEquiv_tPoly_tPolyAt a b x y
    · exact freeEquiv_tPoly_tRot1At a b x y
    · exact freeEquiv_tPoly_tRot2At a b x y
    · exact freeEquiv_tPoly_tRot3At a b x y

/-- Board-centered $90^\circ$ clockwise rotation sends `tPolyAt` to `tRot1At`. -/
lemma boardRotate90Poly_tPolyAt (n a b : ℕ) (x y : ℤ) :
    boardRotate90Poly n (tPolyAt a b x y) = tRot1At a b ((n : ℤ) + 1 - y) x := by
  ext v; simp only [mem_boardRotate90Poly, mem_tPolyAt, mem_tRot1At]; omega

/-- Board-centered $90^\circ$ clockwise rotation sends `tRot1At` to `tRot2At`. -/
lemma boardRotate90Poly_tRot1At (n a b : ℕ) (x y : ℤ) :
    boardRotate90Poly n (tRot1At a b x y) = tRot2At a b ((n : ℤ) + 1 - y) x := by
  ext v; simp only [mem_boardRotate90Poly, mem_tRot1At, mem_tRot2At]; omega

/-- Board-centered $90^\circ$ clockwise rotation sends `tRot2At` to `tRot3At`. -/
lemma boardRotate90Poly_tRot2At (n a b : ℕ) (x y : ℤ) :
    boardRotate90Poly n (tRot2At a b x y) = tRot3At a b ((n : ℤ) + 1 - y) x := by
  ext v; simp only [mem_boardRotate90Poly, mem_tRot2At, mem_tRot3At]; omega

/-- Board-centered $90^\circ$ clockwise rotation sends `tRot3At` to `tPolyAt`. -/
lemma boardRotate90Poly_tRot3At (n a b : ℕ) (x y : ℤ) :
    boardRotate90Poly n (tRot3At a b x y) = tPolyAt a b ((n : ℤ) + 1 - y) x := by
  ext v; simp only [mem_boardRotate90Poly, mem_tRot3At, mem_tPolyAt]; omega

end TRotations

/-! ### Ceiling-division and geometric helpers -/

section Helpers

private lemma ceil_div_nat_bounds (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    1 ≤ (m + d - 1) / d ∧ ((m + d - 1) / d - 1) * d < m ∧ m ≤ ((m + d - 1) / d) * d := by
  set k : ℕ := (m + d - 1) / d
  have hmul : k * d ≤ m + d - 1 := Nat.div_mul_le_self (m + d - 1) d
  have hlt : m + d - 1 < k * d + d := Nat.lt_div_mul_add hd
  have hk1 : 1 ≤ k := by
    rw [Nat.one_le_iff_ne_zero]; intro hk0; rw [hk0, zero_mul, zero_add] at hlt; omega
  have hsub : (k - 1) * d + d = k * d := by
    calc (k - 1) * d + d = (k - 1 + 1) * d := by rw [Nat.add_mul, one_mul]
      _ = k * d := by rw [Nat.sub_add_cancel hk1]
  exact ⟨hk1, by omega, by omega⟩

/-- For any positive integer $d$, $\lceil m / d \rceil_+ = (m + d - 1) / d$. -/
lemma ceil_natCast_div_eq (m d : ℕ) (hd : 0 < d) :
    ⌈(m : ℝ) / (d : ℝ)⌉₊ = (m + d - 1) / d := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hdiv : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [Nat.cast_zero, zero_div, Nat.ceil_zero, hdiv]
  · obtain ⟨_, hlow_nat, hhigh_nat⟩ := ceil_div_nat_bounds m d (Nat.pos_of_ne_zero hm0) hd
    set k : ℕ := (m + d - 1) / d; have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hge : k ≤ ⌈(m : ℝ) / (d : ℝ)⌉₊ := by
      have hlow_real : ((k - 1 : ℕ) : ℝ) < (m : ℝ) / (d : ℝ) := by
        rw [lt_div_iff₀ hd_pos]; exact_mod_cast hlow_nat
      have hlt : k - 1 < ⌈(m : ℝ) / (d : ℝ)⌉₊ := Nat.lt_ceil.mpr hlow_real; omega
    exact le_antisymm (Nat.ceil_le.mpr (by rw [div_le_iff₀ hd_pos]; exact_mod_cast hhigh_nat)) hge

/-- For any natural numbers $m$ and $b$,
$\lceil m / (2b + 1) \rceil_+ = (m + 2b) / (2b + 1)$. -/
lemma ceil_div_two_mul_add_one (m b : ℕ) :
    ⌈(m : ℝ) / (2 * (b : ℝ) + 1)⌉₊ = (m + 2 * b) / (2 * b + 1) := by
  have h := ceil_natCast_div_eq m (2 * b + 1) (Nat.succ_pos _)
  have hcast : ((2 * b + 1 : ℕ) : ℝ) = 2 * (b : ℝ) + 1 := by push_cast; ring
  rw [hcast] at h; rw [h]; congr 1

/-- Floor–ceiling identity $\lfloor (m - 1) / d \rfloor_+ + 1 = \lceil m / d \rceil_+$ for
positive integers $m, d$. -/
lemma floor_sub_one_div_add_one_eq_ceil_div (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    ⌊((m : ℝ) - 1) / (d : ℝ)⌋₊ + 1 = ⌈(m : ℝ) / (d : ℝ)⌉₊ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hfl : ⌊((m : ℝ) - 1) / (d : ℝ)⌋₊ = (m - 1) / d := by
    rw [Nat.floor_eq_iff (div_nonneg (by linarith) hd_pos.le)]
    have h1 : ((m - 1) / d) * d ≤ m - 1 := Nat.div_mul_le_self (m - 1) d
    have h2 : m - 1 < ((m - 1) / d + 1) * d := by
      rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hd
    constructor
    · rw [le_div_iff₀ hd_pos]
      have h1' : (((m - 1) / d : ℕ) : ℝ) * (d : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hm, Nat.cast_one] at h1'
    · rw [div_lt_iff₀ hd_pos]
      have h2' : ((m - 1 : ℕ) : ℝ) < (((m - 1) / d + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_sub hm, Nat.cast_one, Nat.cast_add, Nat.cast_one] at h2'; exact h2'
  rw [hfl, ceil_natCast_div_eq m d hd]
  have heq : m + d - 1 = (m - 1) + 1 * d := by omega
  rw [heq, Nat.add_mul_div_right _ _ hd]

private lemma exists_interval_cover {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℤ) (w t : ℤ)
    (h0 : f 0 - w ≤ t) (hlast : t ≤ f (k - 1) + w)
    (hstep : ∀ r, r + 1 < k → f (r + 1) ≤ f r + (2 * w + 1)) :
    ∃ r < k, f r - w ≤ t ∧ t ≤ f r + w := by
  classical
  let S : Finset ℕ := (Finset.range k).filter fun r ↦ t ≤ f r + w
  have hS : S.Nonempty := ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlast⟩⟩
  let r := S.min' hS
  have hr_mem := Finset.mem_filter.mp (S.min'_mem hS)
  have hrk : r < k := Finset.mem_range.mp hr_mem.1
  refine ⟨r, hrk, ?_, hr_mem.2⟩
  by_cases hr0 : r = 0
  · rw [hr0]; exact h0
  · obtain ⟨r', hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    have hr'lt : r' < k := by omega
    have hr'not : r' ∉ S := fun hm ↦ by have hle' : r ≤ r' := S.min'_le r' hm; omega
    rw [Finset.mem_filter, Finset.mem_range] at hr'not; push Not at hr'not
    have hprev : f r' + w < t := hr'not hr'lt
    have hs : f r ≤ f r' + (2 * w + 1) := by rw [hr_eq]; exact hstep r' (by omega)
    omega

private lemma tPolyAt_disjoint_of_y_lt {a b : ℕ} {x₁ x₂ y₁ y₂ : ℤ} (h : y₁ + (b : ℤ) < y₂) :
    Disjoint (tPolyAt a b x₁ y₁) (tPolyAt a b x₂ y₂) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv₁ hv₂; rw [mem_tPolyAt] at hv₁ hv₂
  rcases hv₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma tPolyAt_disjoint_of_x_lt {a b : ℕ} {x₁ x₂ y₁ y₂ : ℤ}
    (h : x₁ + (a : ℤ) < x₂ - (a : ℤ)) :
    Disjoint (tPolyAt a b x₁ y₁) (tPolyAt a b x₂ y₂) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv₁ hv₂; rw [mem_tPolyAt] at hv₁ hv₂
  rcases hv₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma image_fst_tPolyAt (a b : ℕ) (x y : ℤ) :
    (tPolyAt a b x y).image Prod.fst = Finset.Icc (x - a) (x + a) := by
  ext i; simp only [Finset.mem_image, Finset.mem_Icc, mem_tPolyAt, Prod.exists]
  exact ⟨by rintro ⟨i', j', hi'j', rfl⟩; rcases hi'j' with ⟨h1, h2, _⟩ | ⟨rfl, _, _⟩ <;> omega,
    fun hi ↦ ⟨i, y, Or.inl ⟨hi.1, hi.2, rfl⟩, rfl⟩⟩

private lemma image_snd_tPolyAt (a b : ℕ) (x y : ℤ) :
    (tPolyAt a b x y).image Prod.snd = Finset.Icc y (y + b) := by
  ext j; simp only [Finset.mem_image, Finset.mem_Icc, mem_tPolyAt, Prod.exists]
  exact ⟨by rintro ⟨i', j', hi'j', rfl⟩; rcases hi'j' with ⟨_, _, h⟩ | ⟨_, h1, h2⟩ <;> omega,
    fun hj ↦ if heq : j = y then ⟨x, j, Or.inl ⟨by omega, by omega, heq⟩, rfl⟩
      else ⟨x, j, Or.inr ⟨rfl, by omega, hj.2⟩, rfl⟩⟩

private def tAnchorX (a : ℕ) (R : Finset (ℤ × ℤ)) : ℤ :=
  if h : (R.image Prod.fst).Nonempty then (R.image Prod.fst).min' h + (a : ℤ) else 0

private def tAnchorY (R : Finset (ℤ × ℤ)) : ℤ :=
  if h : (R.image Prod.snd).Nonempty then (R.image Prod.snd).min' h else 0

private lemma tAnchor_eq (a b : ℕ) (x y : ℤ) :
    tAnchorX a (tPolyAt a b x y) = x ∧ tAnchorY (tPolyAt a b x y) = y := by
  have hmin_icc : ∀ (lo hi : ℤ) (hle : lo ≤ hi) (hne : (Finset.Icc lo hi).Nonempty),
      (Finset.Icc lo hi).min' hne = lo := fun lo hi hle _ ↦
    le_antisymm (Finset.min'_le _ _ (Finset.left_mem_Icc.mpr hle))
      (Finset.le_min' _ _ _ fun z hz ↦ (Finset.mem_Icc.mp hz).1)
  refine ⟨?_, ?_⟩
  · dsimp [tAnchorX]; simp_rw [image_fst_tPolyAt]; split_ifs with h
    · rw [hmin_icc (x - a) (x + a) (by omega) h]; omega
    · exact (h ⟨x, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩).elim
  · dsimp [tAnchorY]; simp_rw [image_snd_tPolyAt]; split_ifs with h
    · exact hmin_icc y (y + b) (by omega) h
    · exact (h ⟨y, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩).elim

private lemma card_image_fst_tPolyAt (a b : ℕ) (x y : ℤ) :
    ((tPolyAt a b x y).image Prod.fst).card = 2 * a + 1 := by
  rw [image_fst_tPolyAt, Int.card_Icc]; omega

private lemma pairwiseDisjoint_pair {A B : Finset (ℤ × ℤ)} (h : Disjoint A B) :
    (({A, B} : Finset (Finset (ℤ × ℤ))) : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
  classical
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
    Set.pairwiseDisjoint_singleton, id_eq, Set.mem_singleton_iff, forall_eq, true_and]
  exact fun _ ↦ h

private lemma pairwiseDisjoint_triple {A B C : Finset (ℤ × ℤ)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (({A, B, C} : Finset (Finset (ℤ × ℤ))) : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
  classical
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
    Set.pairwiseDisjoint_singleton, id_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, true_and]
  exact ⟨fun _ ↦ hBC, ⟨fun _ ↦ hAB, fun _ ↦ hAC⟩⟩

private lemma pairwiseDisjoint_quad {A B C D : Finset (ℤ × ℤ)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (({A, B, C, D} : Finset (Finset (ℤ × ℤ))) : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
  classical
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.pairwiseDisjoint_insert,
    Set.pairwiseDisjoint_singleton, id_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, true_and]
  exact ⟨⟨fun _ ↦ hCD, ⟨fun _ ↦ hBC, fun _ ↦ hBD⟩⟩, ⟨fun _ ↦ hAB, fun _ ↦ hAC, fun _ ↦ hAD⟩⟩

end Helpers

/-! ### Fixed clumsy packing numbers for T polyominoes -/

section FixedTPolyomino

/-- Pure natural-number formula for `cpFixed (tPoly a b)` when $1 \le a$, $1 \le b$, and
$b \le 2a$. -/
theorem cpFixed_tPoly_le_nat {a b : ℕ} (_ha : 1 ≤ a) (hb : 1 ≤ b) (hle : b ≤ 2 * a) :
    cpFixed (tPoly a b) = (2 * a + 1 + 2 * b) / (2 * b + 1) := by
  set k : ℕ := (2 * a + 1 + 2 * b) / (2 * b + 1)
  have hbnd := ceil_div_nat_bounds (2 * a + 1) (2 * b + 1) (Nat.succ_pos _) (Nat.succ_pos _)
  have heq : 2 * a + 1 + (2 * b + 1) - 1 = 2 * a + 1 + 2 * b := by omega
  rw [heq] at hbnd
  have hk1 : 1 ≤ k := hbnd.1; have hk_mul_le : (k - 1) * (2 * b + 1) < 2 * a + 1 := hbnd.2.1
  have hk_le_mul : 2 * a + 1 ≤ k * (2 * b + 1) := hbnd.2.2
  apply le_antisymm
  · let x0 : ℤ := (a : ℤ) + ((b / 2 : ℕ) : ℤ) + 1
    let y : ℕ → ℤ := fun r ↦ min ((b : ℤ) + 1 + (r : ℤ) * (2 * (b : ℤ) + 1)) (2 * (a : ℤ) + 1)
    let piece : ℕ → Finset (ℤ × ℤ) := fun r ↦ tPolyAt a b x0 (y r)
    let ℙ : Finset (Finset (ℤ × ℤ)) := (Finset.range k).image piece
    have hx0_bounds : (a : ℤ) + 1 ≤ x0 ∧ x0 ≤ (a : ℤ) + (b : ℤ) + 1 := by
      have hb2 : (b / 2 : ℕ) ≤ b := Nat.div_le_self b 2; dsimp [x0]; omega
    have hy_bounds : ∀ r : ℕ, 1 ≤ y r ∧ y r ≤ 2 * (a : ℤ) + 1 := fun r ↦ by
      have h0 : (0 : ℤ) ≤ (r : ℤ) * (2 * (b : ℤ) + 1) := by positivity
      dsimp [y]; omega
    have hy_sep : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ < k → y r₁ + (b : ℤ) < y r₂ := by
      intro r₁ r₂ hr₁₂ hr₂k
      have h3 : (r₁ + 1) * (2 * b + 1) ≤ (k - 1) * (2 * b + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have h4 : ((r₁ + 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) ≤ 2 * (a : ℤ) := by
        exact_mod_cast Nat.le_of_lt_succ (h3.trans_lt hk_mul_le)
      have h5 : (b : ℤ) + 1 + (r₁ : ℤ) * (2 * (b : ℤ) + 1) + (b : ℤ) =
          ((r₁ + 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) := by push_cast; ring
      have hle_left : y r₁ ≤ (b : ℤ) + 1 + (r₁ : ℤ) * (2 * (b : ℤ) + 1) := min_le_left _ _
      have hmul : ((r₁ + 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) ≤ (r₂ : ℤ) * (2 * (b : ℤ) + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hr₁₂) (by omega)
      dsimp [y] at hle_left ⊢; exact lt_min (by linarith) (by linarith)
    have hdisj : ∀ {r₁ r₂ : ℕ}, r₁ < k → r₂ < k → r₁ ≠ r₂ → Disjoint (piece r₁) (piece r₂) := by
      intro r₁ r₂ hr₁ hr₂ hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact tPolyAt_disjoint_of_y_lt (hy_sep hlt hr₂)
      · exact (tPolyAt_disjoint_of_y_lt (hy_sep hgt hr₁)).symm
    have hinj : Set.InjOn piece (Finset.range k : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq' ↦ by
      by_contra hne
      have hd12 := hdisj (Finset.mem_range.mp (Finset.mem_coe.mp hr₁))
        (Finset.mem_range.mp (Finset.mem_coe.mp hr₂)) hne
      rw [heq', Finset.disjoint_self_iff_empty] at hd12
      exact (tPolyAt_nonempty a b x0 (y r₂)).ne_empty hd12
    have hpack : IsFixedPacking (squareBoardFinset (tPoly a b).card) (tPoly a b) ℙ := by
      rw [isFixedPacking_iff_of_nonempty (tPoly_nonempty a b)]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · intro Q hQ; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hQ
        exact fixedEquiv_tPoly_tPolyAt a b x0 (y r)
      · intro Q hQ; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hQ
        rw [tPolyAt_subset_board_iff]
        exact ⟨hx0_bounds.1, hx0_bounds.2, (hy_bounds r).1, (hy_bounds r).2⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
        exact hdisj (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂)
          fun h ↦ hne (congrArg piece h)
      · intro Q hPQ hQB
        obtain ⟨x, y', rfl⟩ := fixedEquiv_tPoly_iff.mp hPQ
        rw [tPolyAt_subset_board_iff] at hQB
        have hx_near : x0 - (a : ℤ) ≤ x ∧ x ≤ x0 + (a : ℤ) := by
          have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
          have hb2' : (b : ℤ) ≤ 2 * ((b / 2 : ℕ) : ℤ) + 1 := by omega
          dsimp [x0]; omega
        have htop : 2 * (a : ℤ) + 1 ≤ y (k - 1) + (b : ℤ) := by
          have hlast : 2 * (a : ℤ) + 1 ≤
              (b : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) + (b : ℤ) := by
            have hk_cast : 2 * (a : ℤ) + 1 ≤ (k : ℤ) * (2 * (b : ℤ) + 1) := by
              exact_mod_cast hk_le_mul
            have hk1_cast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by
              exact_mod_cast Nat.sub_add_cancel hk1
            nlinarith
          dsimp [y]
          by_cases hc : (b : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) ≤ 2 * (a : ℤ) + 1
          · rw [min_eq_left hc]; exact hlast
          · rw [min_eq_right (le_of_not_ge hc)]; omega
        have hy0 : y 0 - (b : ℤ) ≤ y' := by
          have h0 : y 0 = (b : ℤ) + 1 := by
            dsimp [y]; simp only [zero_mul, add_zero]; exact min_eq_left (by omega)
          rw [h0]; omega
        have hstep : ∀ r, r + 1 < k → y (r + 1) ≤ y r + (2 * (b : ℤ) + 1) := by
          intro r hr
          have hle1 : (r + 1) * (2 * b + 1) ≤ (k - 1) * (2 * b + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          have hle2 : ((r + 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) ≤ 2 * (a : ℤ) := by
            exact_mod_cast Nat.le_of_lt_succ (hle1.trans_lt hk_mul_le)
          have hcast : ((r + 1 : ℕ) : ℤ) * (2 * (b : ℤ) + 1) =
              (r : ℤ) * (2 * (b : ℤ) + 1) + (2 * (b : ℤ) + 1) := by push_cast; ring
          have hyr : y r = (b : ℤ) + 1 + (r : ℤ) * (2 * (b : ℤ) + 1) := by
            dsimp [y]; exact min_eq_left (by omega)
          rw [hyr]; dsimp [y]; refine (min_le_left _ _).trans ?_; linarith
        obtain ⟨r, hrk, _, hrhi⟩ :=
          exists_interval_cover hk1 y (b : ℤ) y' hy0 (hQB.2.2.2.trans htop) hstep
        refine ⟨piece r, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hrk),
          Finset.not_disjoint_iff.mpr ?_⟩
        by_cases hcmp : y' ≤ y r
        · refine ⟨(x, y r), mem_tPolyAt.mpr ?_,
            mem_tPolyAt.mpr (Or.inl ⟨hx_near.1, hx_near.2, rfl⟩)⟩
          by_cases heq' : y' = y r
          · left; exact ⟨by omega, by omega, heq'.symm⟩
          · right; exact ⟨rfl, by omega, by omega⟩
        · refine ⟨(x0, y'), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
            mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, hrhi⟩)⟩
    calc cpFixed (tPoly a b) ≤ ℙ.card := cpFixed_le_of_isFixedPacking hpack
      _ = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · refine le_cpFixed_of_forall fun ℙ hℙ ↦ ?_
    rw [isFixedPacking_iff_of_nonempty (tPoly_nonempty a b)] at hℙ
    let test : ℕ → Finset (ℤ × ℤ) :=
      fun r ↦ tPolyAt a b ((a : ℤ) + 1) (1 + (r : ℤ) * (2 * (b : ℤ) + 1))
    have htest_cov : ∀ r ∈ Finset.range k, ∃ R ∈ ℙ, ¬ Disjoint (test r) R := by
      intro r hr; have hrk : r < k := Finset.mem_range.mp hr
      have hr_le : r * (2 * b + 1) ≤ (k - 1) * (2 * b + 1) := Nat.mul_le_mul_right _ (by omega)
      have hr_bound : (r : ℤ) * (2 * (b : ℤ) + 1) ≤ 2 * (a : ℤ) := by
        exact_mod_cast Nat.le_of_lt_succ (hr_le.trans_lt hk_mul_le)
      refine hℙ.2.2 (test r) (fixedEquiv_tPoly_tPolyAt _ _ _ _) ?_
      rw [tPolyAt_subset_board_iff]
      have h0 : (0 : ℤ) ≤ (r : ℤ) * (2 * (b : ℤ) + 1) := by positivity
      exact ⟨le_rfl, by omega, by omega, by omega⟩
    choose R_of hR_mem hR_ndisj using htest_cov
    have hR_inj : Set.InjOn (fun r ↦ if h : r ∈ Finset.range k then R_of r h else ∅)
        (Finset.range k : Set ℕ) := by
      intro r₁ hr₁ r₂ hr₂ heq'
      have hr₁' : r₁ ∈ Finset.range k := Finset.mem_coe.mp hr₁
      have hr₂' : r₂ ∈ Finset.range k := Finset.mem_coe.mp hr₂
      dsimp only at heq'; split_ifs at heq'
      set R := R_of r₁ hr₁'
      obtain ⟨xR, yR, hReq⟩ := fixedEquiv_tPoly_iff.mp (hℙ.1 R (hR_mem r₁ hr₁'))
      have hnd₁ : ¬ Disjoint (test r₁) R := hR_ndisj r₁ hr₁'
      have hnd₂ : ¬ Disjoint (test r₂) R := heq' ▸ hR_ndisj r₂ hr₂'
      rw [Finset.not_disjoint_iff] at hnd₁ hnd₂
      obtain ⟨v₁, hv₁T, hv₁R⟩ := hnd₁; obtain ⟨v₂, hv₂T, hv₂R⟩ := hnd₂
      have hbound : ∀ r v, v ∈ test r → v ∈ R →
          1 + (r : ℤ) * (2 * (b : ℤ) + 1) ≤ yR + (b : ℤ) ∧
            yR ≤ 1 + (r : ℤ) * (2 * (b : ℤ) + 1) + (b : ℤ) := by
        intro r v hvT hvR
        dsimp [test] at hvT; rw [mem_tPolyAt] at hvT; rw [hReq, mem_tPolyAt] at hvR
        rcases hvT with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hvR with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      obtain ⟨h1lo, h1hi⟩ := hbound r₁ v₁ hv₁T hv₁R
      obtain ⟨h2lo, h2hi⟩ := hbound r₂ v₂ hv₂T hv₂R
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (1 : ℤ) ≤ (r₂ : ℤ) - (r₁ : ℤ) := by omega
        nlinarith
      · have h2 : (1 : ℤ) ≤ (r₁ : ℤ) - (r₂ : ℤ) := by omega
        nlinarith
    have hcard_le : (Finset.range k).card ≤ ℙ.card := by
      refine Finset.card_le_card_of_injOn
        (fun r ↦ if h : r ∈ Finset.range k then R_of r h else ∅) ?_ hR_inj
      intro r hr; dsimp only; split_ifs with h
      · exact hR_mem r h
      · exact (h (Finset.mem_coe.mp hr)).elim
    simpa using hcard_le

/-- Clumsy fixed packing number of `tPoly a b` when $1 \le a$, $1 \le b$, and $b \le 2a$. -/
theorem cpFixed_tPoly_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hle : b ≤ 2 * a) :
    cpFixed (tPoly a b) = ⌈(2 * (a : ℝ) + 1) / (2 * (b : ℝ) + 1)⌉₊ := by
  rw [cpFixed_tPoly_le_nat ha hb hle, ← ceil_div_two_mul_add_one (2 * a + 1) b]; push_cast; rfl

/-- Pure natural-number formula for `cpFixed (tPoly a b)` when $1 \le a$ and $2a < b$. -/
theorem cpFixed_tPoly_gt_nat {a b : ℕ} (ha : 1 ≤ a) (hlt : 2 * a < b) :
    cpFixed (tPoly a b) = (b + 1 + 2 * a) / (2 * a + 1) := by
  set k : ℕ := (b + 1 + 2 * a) / (2 * a + 1)
  have hbnd := ceil_div_nat_bounds (b + 1) (2 * a + 1) (Nat.succ_pos _) (Nat.succ_pos _)
  have heq : b + 1 + (2 * a + 1) - 1 = b + 1 + 2 * a := by omega
  rw [heq] at hbnd
  have hk1 : 1 ≤ k := hbnd.1; have hk_mul_lt : (k - 1) * (2 * a + 1) < b + 1 := hbnd.2.1
  have hk_le_mul : b + 1 ≤ k * (2 * a + 1) := hbnd.2.2
  have hk_mul_le : (k - 1) * (2 * a + 1) ≤ b := Nat.le_of_lt_succ hk_mul_lt
  have hk2 : 2 ≤ k := by
    by_contra hk1'
    have hle' : k * (2 * a + 1) ≤ 1 * (2 * a + 1) := Nat.mul_le_mul_right _ (by omega); omega
  apply le_antisymm
  · let x : ℕ → ℤ := fun r ↦ min (2 * (a : ℤ) + 1 + (r : ℤ) * (2 * (a : ℤ) + 1))
      ((a : ℤ) + (b : ℤ) + 1)
    let y : ℕ → ℤ := fun r ↦ if r + 1 < k then 1 else 2 * (a : ℤ) + 1
    let piece : ℕ → Finset (ℤ × ℤ) := fun r ↦ tPolyAt a b (x r) (y r)
    let ℙ : Finset (Finset (ℤ × ℤ)) := (Finset.range k).image piece
    have hx_bounds : ∀ r : ℕ, (a : ℤ) + 1 ≤ x r ∧ x r ≤ (a : ℤ) + (b : ℤ) + 1 := fun r ↦ by
      have h0 : (0 : ℤ) ≤ (r : ℤ) * (2 * (a : ℤ) + 1) := by positivity
      dsimp [x]; omega
    have hy_bounds : ∀ r : ℕ, 1 ≤ y r ∧ y r ≤ 2 * (a : ℤ) + 1 := fun r ↦ by
      dsimp [y]; split_ifs <;> omega
    have hx_unclamped : ∀ r : ℕ, r + 1 < k →
        x r = 2 * (a : ℤ) + 1 + (r : ℤ) * (2 * (a : ℤ) + 1) ∧ x r ≤ (b : ℤ) := by
      intro r hr
      have hmul : (r + 1) * (2 * a + 1) ≤ (k - 1) * (2 * a + 1) := Nat.mul_le_mul_right _ (by omega)
      have hle_b : ((r + 1 : ℕ) : ℤ) * (2 * (a : ℤ) + 1) ≤ (b : ℤ) := by
        exact_mod_cast hmul.trans hk_mul_le
      have hcast : ((r + 1 : ℕ) : ℤ) * (2 * (a : ℤ) + 1) =
          2 * (a : ℤ) + 1 + (r : ℤ) * (2 * (a : ℤ) + 1) := by push_cast; ring
      rw [hcast] at hle_b
      have hxeq : x r = 2 * (a : ℤ) + 1 + (r : ℤ) * (2 * (a : ℤ) + 1) := min_eq_left (by omega)
      exact ⟨hxeq, hxeq ▸ hle_b⟩
    have hdisj : ∀ {r₁ r₂ : ℕ}, r₁ < k → r₂ < k → r₁ ≠ r₂ → Disjoint (piece r₁) (piece r₂) := by
      have hdisj_lt : ∀ {r₁ r₂ : ℕ}, r₁ < r₂ → r₂ < k → Disjoint (piece r₁) (piece r₂) := by
        intro r₁ r₂ hr₁₂ hr₂k; obtain ⟨hx₁, hx₁b⟩ := hx_unclamped r₁ (by omega)
        by_cases hr₂last : r₂ + 1 < k
        · obtain ⟨hx₂, _⟩ := hx_unclamped r₂ hr₂last
          have h1 : (r₁ : ℤ) + 1 ≤ (r₂ : ℤ) := by exact_mod_cast hr₁₂
          exact tPolyAt_disjoint_of_x_lt (by rw [hx₁, hx₂]; nlinarith)
        · have hy₁ : y r₁ = 1 := ite_eq_left_iff.mpr fun hc ↦ (hc (by omega)).elim
          have hy₂ : y r₂ = 2 * (a : ℤ) + 1 := ite_eq_right_iff.mpr fun hc ↦ (hr₂last hc).elim
          have hgap : x r₁ + (a : ℤ) + 1 ≤ x r₂ := by
            have h1 : (r₁ : ℤ) + 1 ≤ (r₂ : ℤ) := by exact_mod_cast hr₁₂
            have hgap' : x r₁ + (a : ℤ) + 1 ≤ 2 * (a : ℤ) + 1 + (r₂ : ℤ) * (2 * (a : ℤ) + 1) := by
              rw [hx₁]; nlinarith
            dsimp [x]; exact le_min hgap' (by omega)
          rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv₁ hv₂
          dsimp [piece] at hv₁ hv₂; rw [mem_tPolyAt, hy₁] at hv₁; rw [mem_tPolyAt, hy₂] at hv₂
          rcases hv₁ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv₂ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
      intro r₁ r₂ hr₁ hr₂ hne; rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
      · exact hdisj_lt hlt' hr₂
      · exact (hdisj_lt hgt' hr₁).symm
    have hinj : Set.InjOn piece (Finset.range k : Set ℕ) := fun r₁ hr₁ r₂ hr₂ heq' ↦ by
      by_contra hne
      have hd12 := hdisj (Finset.mem_range.mp (Finset.mem_coe.mp hr₁))
        (Finset.mem_range.mp (Finset.mem_coe.mp hr₂)) hne
      rw [heq', Finset.disjoint_self_iff_empty] at hd12
      exact (tPolyAt_nonempty a b (x r₂) (y r₂)).ne_empty hd12
    have hpack : IsFixedPacking (squareBoardFinset (tPoly a b).card) (tPoly a b) ℙ := by
      rw [isFixedPacking_iff_of_nonempty (tPoly_nonempty a b)]
      refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
      · intro Q hQ; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hQ
        exact fixedEquiv_tPoly_tPolyAt a b (x r) (y r)
      · intro Q hQ; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hQ
        rw [tPolyAt_subset_board_iff]
        exact ⟨(hx_bounds r).1, (hx_bounds r).2, (hy_bounds r).1, (hy_bounds r).2⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ hne
        obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₁)
        obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hQ₂)
        exact hdisj (Finset.mem_range.mp hr₁) (Finset.mem_range.mp hr₂)
          fun h ↦ hne (congrArg piece h)
      · intro Q hPQ hQB
        obtain ⟨x', y', rfl⟩ := fixedEquiv_tPoly_iff.mp hPQ
        rw [tPolyAt_subset_board_iff] at hQB
        have hright : (a : ℤ) + (b : ℤ) + 1 ≤ x (k - 1) + (a : ℤ) := by
          have hk_cast : (b : ℤ) + 1 ≤ (k : ℤ) * (2 * (a : ℤ) + 1) := by exact_mod_cast hk_le_mul
          have hk1_cast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by
            exact_mod_cast Nat.sub_add_cancel hk1
          dsimp [x]
          by_cases hc : 2 * (a : ℤ) + 1 + ((k - 1 : ℕ) : ℤ) * (2 * (a : ℤ) + 1) ≤
              (a : ℤ) + (b : ℤ) + 1
          · rw [min_eq_left hc]; nlinarith
          · rw [min_eq_right (le_of_not_ge hc)]; omega
        have hx0 : x 0 - (a : ℤ) ≤ x' := by
          have h0 : x 0 = 2 * (a : ℤ) + 1 := by simpa using (hx_unclamped 0 (by omega)).1
          rw [h0]; omega
        have hstep : ∀ r, r + 1 < k → x (r + 1) ≤ x r + (2 * (a : ℤ) + 1) := by
          intro r hr; rw [(hx_unclamped r hr).1]
          dsimp [x]; refine (min_le_left _ _).trans ?_; linarith
        obtain ⟨r, hrk, hlo, hhi⟩ :=
          exists_interval_cover hk1 x (a : ℤ) x' hx0 (hQB.2.1.trans hright) hstep
        refine ⟨piece r, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hrk),
          Finset.not_disjoint_iff.mpr ?_⟩
        by_cases hcmp : y' ≤ y r
        · by_cases heq' : y' = y r
          · exact ⟨(x', y r), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, heq'.symm⟩),
              mem_tPolyAt.mpr (Or.inl ⟨hlo, hhi, rfl⟩)⟩
          · have hyr_not : ¬ (r + 1 < k) := fun hc ↦ by
              have hyr1 : y r = 1 := ite_eq_left_iff.mpr fun h ↦ (h hc).elim; omega
            have hyr_val : y r = 2 * (a : ℤ) + 1 :=
              ite_eq_right_iff.mpr fun hc ↦ (hyr_not hc).elim
            exact ⟨(x', y r), mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩),
              mem_tPolyAt.mpr (Or.inl ⟨hlo, hhi, rfl⟩)⟩
        · have hyr_lt : r + 1 < k := by
            by_contra hc
            have hyr_val : y r = 2 * (a : ℤ) + 1 := ite_eq_right_iff.mpr fun h ↦ (hc h).elim
            omega
          have hyr1 : y r = 1 := ite_eq_left_iff.mpr fun h ↦ (h hyr_lt).elim
          exact ⟨(x r, y'), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
            mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
    calc cpFixed (tPoly a b) ≤ ℙ.card := cpFixed_le_of_isFixedPacking hpack
      _ = k := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · refine le_cpFixed_of_forall fun ℙ hℙ ↦ ?_
    classical
    by_contra! hlt'
    have hmul : ℙ.card * (2 * a + 1) ≤ (k - 1) * (2 * a + 1) := Nat.mul_le_mul_right _ (by omega)
    have hlt_b1 : ℙ.card * (2 * a + 1) < b + 1 := hmul.trans_lt hk_mul_lt
    rw [isFixedPacking_iff_of_nonempty (tPoly_nonempty a b)] at hℙ
    let coveredCols : Finset ℤ := ℙ.biUnion (Finset.image Prod.fst)
    have hcov_card : coveredCols.card ≤ ℙ.card * (2 * a + 1) := by
      calc coveredCols.card ≤ ∑ R ∈ ℙ, (R.image Prod.fst).card := Finset.card_biUnion_le
        _ ≤ ∑ _R ∈ ℙ, (2 * a + 1) := Finset.sum_le_sum fun R hR ↦ by
          obtain ⟨xR, yR, rfl⟩ := fixedEquiv_tPoly_iff.mp (hℙ.1 R hR)
          exact (card_image_fst_tPolyAt a b xR yR).le
        _ = ℙ.card * (2 * a + 1) := by rw [Finset.sum_const, smul_eq_mul]
    let validCols : Finset ℤ := Finset.Icc ((a : ℤ) + 1) ((a : ℤ) + (b : ℤ) + 1)
    have hvalid_card : validCols.card = b + 1 := by dsimp [validCols]; rw [Int.card_Icc]; omega
    obtain ⟨x, hx_valid, hx_ncov⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (hcov_card.trans_lt (hlt_b1.trans_eq hvalid_card.symm))
    have hx_bounds : (a : ℤ) + 1 ≤ x ∧ x ≤ (a : ℤ) + (b : ℤ) + 1 := Finset.mem_Icc.mp hx_valid
    have hx_away : ∀ R ∈ ℙ, ∀ xR yR : ℤ, R = tPolyAt a b xR yR →
        x < xR - (a : ℤ) ∨ xR + (a : ℤ) < x := by
      intro R hR xR yR hReq; by_contra hmid
      have hmem : (x, yR) ∈ R := by rw [hReq, mem_tPolyAt]; left; omega
      exact hx_ncov (Finset.mem_biUnion.mpr ⟨R, hR, Finset.mem_image_of_mem _ hmem⟩)
    let ℙL := ℙ.filter fun R ↦ x - 2 * (a : ℤ) ≤ tAnchorX a R ∧ tAnchorX a R ≤ x - (a : ℤ) - 1
    let ℙR := ℙ.filter fun R ↦ x + (a : ℤ) + 1 ≤ tAnchorX a R ∧ tAnchorX a R ≤ x + 2 * (a : ℤ)
    have hside_unique : ∀ (lo hi : ℤ), hi - lo ≤ (a : ℤ) → ∀ R₁ ∈ ℙ, ∀ R₂ ∈ ℙ,
        lo ≤ tAnchorX a R₁ → tAnchorX a R₁ ≤ hi →
        lo ≤ tAnchorX a R₂ → tAnchorX a R₂ ≤ hi → R₁ = R₂ := by
      intro lo hi _ R₁ hR₁ R₂ hR₂ h1lo h1hi h2lo h2hi; by_contra hne
      have hdisj := hℙ.2.1.2 (Finset.mem_coe.mpr hR₁) (Finset.mem_coe.mpr hR₂) hne
      change Disjoint R₁ R₂ at hdisj
      obtain ⟨x₁, y₁, hR₁eq⟩ := fixedEquiv_tPoly_iff.mp (hℙ.1 R₁ hR₁)
      obtain ⟨x₂, y₂, hR₂eq⟩ := fixedEquiv_tPoly_iff.mp (hℙ.1 R₂ hR₂)
      obtain ⟨hx₁a, _⟩ := tAnchor_eq a b x₁ y₁; obtain ⟨hx₂a, _⟩ := tAnchor_eq a b x₂ y₂
      rw [← hR₁eq] at hx₁a; rw [← hR₂eq] at hx₂a
      have hR₁sub : tPolyAt a b x₁ y₁ ⊆ squareBoardFinset (tPoly a b).card := by
        rw [← hR₁eq]; exact hℙ.2.1.1 R₁ hR₁
      have hR₂sub : tPolyAt a b x₂ y₂ ⊆ squareBoardFinset (tPoly a b).card := by
        rw [← hR₂eq]; exact hℙ.2.1.1 R₂ hR₂
      rw [tPolyAt_subset_board_iff] at hR₁sub hR₂sub
      rw [hR₁eq, hR₂eq, Finset.disjoint_left] at hdisj
      by_cases hy : y₁ ≤ y₂
      · by_cases heqy : y₁ = y₂
        · exact @hdisj (x₂, y₂) (mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, heqy.symm⟩))
            (anchor_mem_tPolyAt a b x₂ y₂)
        · exact @hdisj (x₁, y₂) (mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩))
            (mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩))
      · exact @hdisj (x₂, y₁) (mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩))
          (mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩))
    have hℙL_card : ℙL.card ≤ 1 := Finset.card_le_one.mpr fun R₁ hR₁ R₂ hR₂ ↦ by
      rw [Finset.mem_filter] at hR₁ hR₂
      exact hside_unique (x - 2 * (a : ℤ)) (x - (a : ℤ) - 1) (by omega)
        R₁ hR₁.1 R₂ hR₂.1 hR₁.2.1 hR₁.2.2 hR₂.2.1 hR₂.2.2
    have hℙR_card : ℙR.card ≤ 1 := Finset.card_le_one.mpr fun R₁ hR₁ R₂ hR₂ ↦ by
      rw [Finset.mem_filter] at hR₁ hR₂
      exact hside_unique (x + (a : ℤ) + 1) (x + 2 * (a : ℤ)) (by omega)
        R₁ hR₁.1 R₂ hR₂.1 hR₁.2.1 hR₁.2.2 hR₂.2.1 hR₂.2.2
    let blockedY : Finset ℤ := (ℙL ∪ ℙR).image tAnchorY
    have hblocked_card : blockedY.card ≤ 2 :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega))
    let validRows : Finset ℤ := Finset.Icc 1 (2 * (a : ℤ) + 1)
    have hrows_card : validRows.card = 2 * a + 1 := by dsimp [validRows]; rw [Int.card_Icc]; omega
    obtain ⟨y, hy_valid, hy_nblk⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : blockedY.card < validRows.card)
    have hy_bounds : 1 ≤ y ∧ y ≤ 2 * (a : ℤ) + 1 := Finset.mem_Icc.mp hy_valid
    have hfit : tPolyAt a b x y ⊆ squareBoardFinset (tPoly a b).card := by
      rw [tPolyAt_subset_board_iff]; exact ⟨hx_bounds.1, hx_bounds.2, hy_bounds.1, hy_bounds.2⟩
    obtain ⟨R, hRmem, hRhit⟩ := hℙ.2.2 (tPolyAt a b x y) (fixedEquiv_tPoly_tPolyAt _ _ _ _) hfit
    rw [Finset.not_disjoint_iff] at hRhit; obtain ⟨⟨i, j⟩, hvQ, hvR⟩ := hRhit
    obtain ⟨xR, yR, hReq⟩ := fixedEquiv_tPoly_iff.mp (hℙ.1 R hRmem)
    obtain ⟨hxRa, hyRa⟩ := tAnchor_eq a b xR yR; rw [← hReq] at hxRa hyRa
    have haway := hx_away R hRmem xR yR hReq
    rw [hReq, mem_tPolyAt] at hvR; rw [mem_tPolyAt] at hvQ
    rcases hvQ with ⟨hq1, hq2, hjy⟩ | ⟨hix, _, _⟩
    · rcases hvR with ⟨hr1, hr2, hry⟩ | ⟨hrx, _, _⟩
      · have hside : R ∈ ℙL ∪ ℙR := by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, hxRa]
          rcases haway with hltL | hgtR <;> [right; left] <;> exact ⟨hRmem, by omega, by omega⟩
        exact hy_nblk (Finset.mem_image.mpr ⟨R, hside, by omega⟩)
      · omega
    · rcases hvR with ⟨hr1, hr2, _⟩ | ⟨hrx, _, _⟩ <;> omega

/-- Clumsy fixed packing number of `tPoly a b` when $1 \le a$ and $2a < b$. -/
theorem cpFixed_tPoly_gt {a b : ℕ} (ha : 1 ≤ a) (hlt : 2 * a < b) :
    cpFixed (tPoly a b) = ⌈((b : ℝ) + 1) / (2 * (a : ℝ) + 1)⌉₊ := by
  rw [cpFixed_tPoly_gt_nat ha hlt, ← ceil_div_two_mul_add_one (b + 1) a]; push_cast; rfl

end FixedTPolyomino

/-! ### Free clumsy packing numbers for T polyominoes -/

section FreeTPolyomino

/-- Universal lower bound $2 \le cp^{free}(T_{a,b})$ whenever $1 \le a$ and $1 \le b$. -/
theorem two_le_cpFree_tPoly {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ≤ cpFree (tPoly a b) := by
  by_contra! hlt
  have h1 : 1 ≤ cpFree (tPoly a b) := one_le_cpFree_of_fits (tPoly_subset_board a b)
  have h_eq1 : cpFree (tPoly a b) = 1 := by omega
  obtain ⟨ℙ, hℙ, hcard⟩ :=
    exists_isClumsyFreePacking (squareBoardFinset (tPoly a b).card) (tPoly a b)
  change ℙ.card = cpFree (tPoly a b) at hcard; rw [h_eq1] at hcard
  have hne : ℙ.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ℙ', hℙ', hcard', c, d, hmem⟩ := exists_unrotated_freePacking_of_nonempty hℙ hne
  rw [hcard] at hcard'
  let x : ℤ := c + (a : ℤ) + 1; let y : ℤ := d + 1
  have hshift_eq : shiftPolyomino (tPoly a b) c d = tPolyAt a b x y := by
    rw [tPolyAt_def]; congr 1 <;> omega
  rw [hshift_eq] at hmem
  have hsingleton : ℙ' = {tPolyAt a b x y} := by
    obtain ⟨Q, hQ⟩ := Finset.card_eq_one.mp hcard'
    rw [hQ, Finset.mem_singleton] at hmem; rw [hQ, hmem]
  have hsub : tPolyAt a b x y ⊆ squareBoardFinset (tPoly a b).card := hℙ'.2.1.1 _ hmem
  rw [tPolyAt_subset_board_iff] at hsub
  rw [isFreePacking_iff_of_nonempty (tPoly_nonempty a b)] at hℙ'
  have hadd_contra : ∀ Q : Finset (ℤ × ℤ), FreeEquiv (tPoly a b) Q →
      Q ⊆ squareBoardFinset (tPoly a b).card → Disjoint Q (tPolyAt a b x y) → False := by
    intro Q hPQ hQB hdisj; obtain ⟨R, hR, hndisj⟩ := hℙ'.2.2 Q hPQ hQB
    rw [hsingleton, Finset.mem_singleton] at hR; exact hndisj (hR ▸ hdisj)
  have ht2 := fun c₁ c₂ ↦ freeEquiv_tPoly_tRot2At a b c₁ c₂
  by_cases hxn : x ≤ (a : ℤ) + (b : ℤ) <;> by_cases hy : y ≤ 2 * (a : ℤ)
  · refine hadd_contra (tRot2At a b (x + 1) (2 * (a : ℤ) + (b : ℤ) + 1)) (ht2 _ _)
      (by rw [tRot2At_subset_board_iff]; omega) ?_
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hvQ hvP
    rw [mem_tRot2At] at hvQ; rw [mem_tPolyAt] at hvP
    rcases hvQ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hvP with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · refine hadd_contra (tRot1At a b (2 * (a : ℤ) + (b : ℤ) + 1) ((a : ℤ) + 1))
      (freeEquiv_tPoly_tRot1At _ _ _ _) (by rw [tRot1At_subset_board_iff]; omega) ?_
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hvQ hvP
    rw [mem_tRot1At] at hvQ; rw [mem_tPolyAt] at hvP
    rcases hvQ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hvP with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · refine hadd_contra (tRot2At a b (x - 1) (2 * (a : ℤ) + (b : ℤ) + 1)) (ht2 _ _)
      (by rw [tRot2At_subset_board_iff]; omega) ?_
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hvQ hvP
    rw [mem_tRot2At] at hvQ; rw [mem_tPolyAt] at hvP
    rcases hvQ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hvP with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  · refine hadd_contra (tRot3At a b 1 ((a : ℤ) + 1))
      (freeEquiv_tPoly_tRot3At _ _ _ _) (by rw [tRot3At_subset_board_iff]; omega) ?_
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hvQ hvP
    rw [mem_tRot3At] at hvQ; rw [mem_tPolyAt] at hvP
    rcases hvQ with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hvP with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- Clumsy free packing number of the square-proportioned $T$ polyomino $T_{a,a}$ ($a \ge 1$)
equals $2$. -/
theorem cpFree_tPoly_diag {a : ℕ} (ha : 1 ≤ a) : cpFree (tPoly a a) = 2 := by
  apply le_antisymm
  · let Q0 : Finset (ℤ × ℤ) := tPolyAt a a ((a : ℤ) + 1) ((a : ℤ) + 1)
    let Q1 : Finset (ℤ × ℤ) := tRot1At a a (2 * (a : ℤ) + 2) (2 * (a : ℤ) + 1)
    let ℙ : Finset (Finset (ℤ × ℤ)) := {Q0, Q1}
    have hdisj01 : Disjoint Q0 Q1 := by
      rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv0 hv1
      dsimp [Q0] at hv0; dsimp [Q1] at hv1; rw [mem_tPolyAt] at hv0; rw [mem_tRot1At] at hv1
      rcases hv0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
    have hpack : IsFreePacking (squareBoardFinset (tPoly a a).card) (tPoly a a) ℙ := by
      rw [isFreePacking_iff_of_nonempty (tPoly_nonempty a a)]
      refine ⟨?_, ⟨?_, pairwiseDisjoint_pair hdisj01⟩, ?_⟩
      · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact freeEquiv_tPoly_tPolyAt a a _ _
        · rw [Finset.mem_singleton.mp hQ]; exact freeEquiv_tPoly_tRot1At a a _ _
      · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
        · rw [tPolyAt_subset_board_iff]; omega
        · rw [Finset.mem_singleton.mp hQ, tRot1At_subset_board_iff]; omega
      · intro Q hPQ hQB
        rcases freeEquiv_tPoly_iff.mp hPQ with
          ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
        · rw [tPolyAt_subset_board_iff] at hQB
          refine ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr ?_⟩
          by_cases hy : y ≤ (a : ℤ) + 1
          · refine ⟨(x, (a : ℤ) + 1), ?_, mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩
            rw [mem_tPolyAt]; by_cases heq : y = (a : ℤ) + 1 <;> [left; right] <;> omega
          · exact ⟨((a : ℤ) + 1, y), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
              mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩
        · rw [tRot1At_subset_board_iff] at hQB
          by_cases hx : x ≤ 2 * (a : ℤ) + 1
          · exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
              ⟨(x, (a : ℤ) + 1), mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩),
                mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
          · refine ⟨Q1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
              Finset.not_disjoint_iff.mpr ?_⟩
            by_cases hxeq : x = 2 * (a : ℤ) + 2
            · exact ⟨(2 * (a : ℤ) + 2, (a : ℤ) + 1),
                mem_tRot1At.mpr (Or.inl ⟨hxeq.symm, by omega, by omega⟩),
                mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
            · exact ⟨(2 * (a : ℤ) + 2, y), mem_tRot1At.mpr (Or.inr ⟨by omega, by omega, rfl⟩),
                mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
        · rw [tRot2At_subset_board_iff] at hQB
          by_cases hy : y ≤ 2 * (a : ℤ) + 1
          · refine ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
              ⟨(x, (a : ℤ) + 1), ?_, mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
            rw [mem_tRot2At]; by_cases heq : y = (a : ℤ) + 1 <;> [left; right] <;> omega
          · by_cases hxa : x = (a : ℤ) + 1
            · exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
                ⟨((a : ℤ) + 1, 2 * (a : ℤ) + 1),
                  mem_tRot2At.mpr (Or.inr ⟨hxa.symm, by omega, by omega⟩),
                  mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩⟩
            · exact ⟨Q1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
                Finset.not_disjoint_iff.mpr ⟨(x, 2 * (a : ℤ) + 1),
                  mem_tRot2At.mpr (Or.inr ⟨rfl, by omega, by omega⟩),
                  mem_tRot1At.mpr (Or.inr ⟨by omega, by omega, rfl⟩)⟩⟩
        · rw [tRot3At_subset_board_iff] at hQB
          exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
            ⟨(x, (a : ℤ) + 1), mem_tRot3At.mpr (Or.inl ⟨rfl, by omega, by omega⟩),
              mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
    calc cpFree (tPoly a a) ≤ ℙ.card := cpFree_le_of_isFreePacking hpack
      _ ≤ 2 := (Finset.card_insert_le Q0 {Q1}).trans (by simp [Finset.card_singleton])
  · exact two_le_cpFree_tPoly ha ha

private lemma card_insert_le_four {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  classical
  have h1 := Finset.card_insert_le a {b, c, d}; have h2 := Finset.card_insert_le b {c, d}
  have h3 := Finset.card_insert_le c {d}; have h4 : ({d} : Finset α).card = 1 := by simp
  omega

/-- Clumsy free packing bounds for any $T$ polyomino: $2 \le cp^{free}(T_{a,b}) \le 4$ whenever
$1 \le a$ and $1 \le b$. -/
theorem cpFree_tPoly_bounds {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ≤ cpFree (tPoly a b) ∧ cpFree (tPoly a b) ≤ 4 := by
  refine ⟨two_le_cpFree_tPoly ha hb, ?_⟩
  let c : ℕ := min a b; let n : ℕ := 2 * a + b + 1
  have hc_a : c ≤ a := min_le_left a b; have hc_b : c ≤ b := min_le_right a b
  have hc_pos : 1 ≤ c := le_min ha hb
  let P0 : Finset (ℤ × ℤ) := tPolyAt a b ((a : ℤ) + 1) (c : ℤ)
  let P1 : Finset (ℤ × ℤ) := tRot1At a b ((n : ℤ) - (c : ℤ) + 1) ((a : ℤ) + 1)
  let P2 : Finset (ℤ × ℤ) := tRot2At a b ((n : ℤ) - (a : ℤ)) ((n : ℤ) - (c : ℤ) + 1)
  let P3 : Finset (ℤ × ℤ) := tRot3At a b (c : ℤ) ((n : ℤ) - (a : ℤ))
  have hrot01 : boardRotate90Poly n P0 = P1 := by rw [boardRotate90Poly_tPolyAt]; congr 2; omega
  have hrot12 : boardRotate90Poly n P1 = P2 := by
    rw [boardRotate90Poly_tRot1At]; exact congrArg₂ (tRot2At a b) (by dsimp [n]; omega) rfl
  have hrot23 : boardRotate90Poly n P2 = P3 := by
    rw [boardRotate90Poly_tRot2At]; dsimp [n]; exact congrArg₂ (tRot3At a b) (by omega) rfl
  have hrot30 : boardRotate90Poly n P3 = P0 := by
    rw [boardRotate90Poly_tRot3At]; dsimp [n]; congr 2; omega
  have hP0_sub : P0 ⊆ squareBoardFinset n := by
    dsimp [P0]; rw [tPolyAt_subset_squareBoardFinset_iff]; dsimp [n]; omega
  have hP1_sub : P1 ⊆ squareBoardFinset n := by
    rw [← hrot01, boardRotate90Poly_subset_squareBoardFinset]; exact hP0_sub
  have hP2_sub : P2 ⊆ squareBoardFinset n := by
    rw [← hrot12, boardRotate90Poly_subset_squareBoardFinset]; exact hP1_sub
  have hP3_sub : P3 ⊆ squareBoardFinset n := by
    rw [← hrot23, boardRotate90Poly_subset_squareBoardFinset]; exact hP2_sub
  have hdisj01 : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv0 hv1
    dsimp [P0] at hv0; dsimp [P1, n] at hv1; rw [mem_tPolyAt] at hv0; rw [mem_tRot1At] at hv1
    rcases hv0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hdisj02 : Disjoint P0 P2 := by
    rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv0 hv2
    dsimp [P0] at hv0; dsimp [P2, n] at hv2; rw [mem_tPolyAt] at hv0; rw [mem_tRot2At] at hv2
    rcases hv0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega
  have hdisj12 : Disjoint P1 P2 := by
    rw [← hrot01, ← hrot12, boardRotate90Poly_disjoint]; exact hdisj01
  have hdisj23 : Disjoint P2 P3 := by
    rw [← hrot12, ← hrot23, boardRotate90Poly_disjoint]; exact hdisj12
  have hdisj30 : Disjoint P3 P0 := by
    rw [← hrot23, ← hrot30, boardRotate90Poly_disjoint]; exact hdisj23
  have hdisj13 : Disjoint P1 P3 := by
    rw [← hrot01, ← hrot23, boardRotate90Poly_disjoint]; exact hdisj02
  let ℙ : Finset (Finset (ℤ × ℤ)) := {P0, P1, P2, P3}
  have hℙ_img : ℙ.image (boardRotate90Poly n) = ℙ := by
    ext R; simp only [ℙ, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨P, rfl | rfl | rfl | rfl, rfl⟩ <;>
        [exact Or.inr (Or.inl hrot01); exact Or.inr (Or.inr (Or.inl hrot12));
         exact Or.inr (Or.inr (Or.inr hrot23)); exact Or.inl hrot30],
      by rintro (rfl | rfl | rfl | rfl) <;>
        [exact ⟨P3, Or.inr (Or.inr (Or.inr rfl)), hrot30⟩; exact ⟨P0, Or.inl rfl, hrot01⟩;
         exact ⟨P1, Or.inr (Or.inl rfl), hrot12⟩; exact ⟨P2, Or.inr (Or.inr (Or.inl rfl)), hrot23⟩]⟩
  have hhit_unrot : ∀ x y : ℤ, tPolyAt a b x y ⊆ squareBoardFinset n →
      ∃ P ∈ ℙ, ¬ Disjoint (tPolyAt a b x y) P := by
    intro x y hxy; rw [tPolyAt_subset_squareBoardFinset_iff] at hxy; dsimp [n] at hxy
    by_cases hab : a < b
    · have hc_eq : c = a := Nat.min_eq_left (Nat.le_of_lt hab)
      by_cases hy : y ≤ (a : ℤ) + 1
      · by_cases hx : x = (a : ℤ) + 1
        · refine ⟨P0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
            ⟨((a : ℤ) + 1, (a : ℤ) + 1), ?_,
              mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩⟩
          rw [mem_tPolyAt]; by_cases heq' : y = (a : ℤ) + 1 <;> [left; right] <;> omega
        · refine ⟨P1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(x, (a : ℤ) + 1), ?_,
              mem_tRot1At.mpr (Or.inr ⟨by dsimp [n]; omega, by dsimp [n]; omega, rfl⟩)⟩⟩
          rw [mem_tPolyAt]; by_cases heq' : y = (a : ℤ) + 1 <;> [left; right] <;> omega
      · by_cases hx : x ≤ (a : ℤ) + (b : ℤ)
        · exact ⟨P3, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            Finset.not_disjoint_iff.mpr ⟨(x, (a : ℤ) + (b : ℤ) + 1),
              mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩),
              mem_tRot3At.mpr (Or.inr ⟨by omega, by omega, by dsimp [n]; omega⟩)⟩⟩
        · exact ⟨P2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_self _ _)), Finset.not_disjoint_iff.mpr
            ⟨((a : ℤ) + (b : ℤ) + 1, (a : ℤ) + (b : ℤ) + 1),
              mem_tPolyAt.mpr (Or.inr ⟨by omega, by omega, by omega⟩),
              mem_tRot2At.mpr (Or.inr ⟨by dsimp [n]; omega, by dsimp [n]; omega,
                by dsimp [n]; omega⟩)⟩⟩
    · have hba : b ≤ a := Nat.le_of_not_lt hab
      have hc_eq : c = b := Nat.min_eq_right hba
      by_cases hy : y ≤ (b : ℤ)
      · refine ⟨P0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr ⟨(x, (b : ℤ)), ?_,
          mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, by omega⟩)⟩⟩
        rw [mem_tPolyAt]; by_cases heq' : y = (b : ℤ) <;> [left; right] <;> omega
      · by_cases hx : x ≤ (a : ℤ) + (b : ℤ)
        · exact ⟨P3, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
            Finset.not_disjoint_iff.mpr ⟨((b : ℤ), y),
              mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
              mem_tRot3At.mpr (Or.inl ⟨by omega, by dsimp [n]; omega, by dsimp [n]; omega⟩)⟩⟩
        · exact ⟨P1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(2 * (a : ℤ) + 2, y),
              mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
              mem_tRot1At.mpr (Or.inl ⟨by dsimp [n]; omega, by omega, by omega⟩)⟩⟩
  have hrot_step : ∀ Q : Finset (ℤ × ℤ),
      (∃ P ∈ ℙ, ¬ Disjoint (boardRotate90Poly n Q) P) → ∃ P ∈ ℙ, ¬ Disjoint Q P := by
    rintro Q ⟨P, hP, hndisj⟩
    have hP3 : (boardRotate90Poly n)^[3] P ∈ ℙ := by
      have himg1 : boardRotate90Poly n P ∈ ℙ := by rw [← hℙ_img]; exact Finset.mem_image_of_mem _ hP
      have himg2 : (boardRotate90Poly n)^[2] P ∈ ℙ := by
        rw [Function.iterate_succ_apply', Function.iterate_one, ← hℙ_img]
        exact Finset.mem_image_of_mem _ himg1
      rw [Function.iterate_succ_apply', ← hℙ_img]; exact Finset.mem_image_of_mem _ himg2
    refine ⟨(boardRotate90Poly n)^[3] P, hP3, ?_⟩
    rw [← boardRotate90Poly_disjoint (n := n)]
    have h4 : boardRotate90Poly n ((boardRotate90Poly n)^[3] P) = P := by
      have h' := (Function.iterate_succ_apply' (boardRotate90Poly n) 3 P).symm
      rwa [boardRotate90Poly_four] at h'
    rwa [h4]
  have hpack : IsFreePacking (squareBoardFinset (tPoly a b).card) (tPoly a b) ℙ := by
    rw [card_tPoly]; change IsFreePacking (squareBoardFinset n) (tPoly a b) ℙ
    rw [isFreePacking_iff_of_nonempty (tPoly_nonempty a b)]
    refine ⟨?_, ⟨?_, pairwiseDisjoint_quad hdisj01 hdisj02 hdisj30.symm hdisj12 hdisj13 hdisj23⟩,
      ?_⟩
    · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact freeEquiv_tPoly_tPolyAt a b _ _
      · rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact freeEquiv_tPoly_tRot1At a b _ _
        · rcases Finset.mem_insert.mp hQ with rfl | hQ
          · exact freeEquiv_tPoly_tRot2At a b _ _
          · rw [Finset.mem_singleton.mp hQ]; exact freeEquiv_tPoly_tRot3At a b _ _
    · intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact hP0_sub
      · rcases Finset.mem_insert.mp hQ with rfl | hQ
        · exact hP1_sub
        · rcases Finset.mem_insert.mp hQ with rfl | hQ
          · exact hP2_sub
          · rw [Finset.mem_singleton.mp hQ]; exact hP3_sub
    · intro Q hPQ hQB
      rcases freeEquiv_tPoly_iff.mp hPQ with
        ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
      · exact hhit_unrot x y hQB
      · refine hrot_step _ (hrot_step _ (hrot_step _ ?_))
        rw [boardRotate90Poly_tRot1At, boardRotate90Poly_tRot2At, boardRotate90Poly_tRot3At]
        refine hhit_unrot _ _ ?_
        rw [← boardRotate90Poly_tRot3At, ← boardRotate90Poly_tRot2At, ← boardRotate90Poly_tRot1At,
          boardRotate90Poly_subset_squareBoardFinset, boardRotate90Poly_subset_squareBoardFinset,
          boardRotate90Poly_subset_squareBoardFinset]; exact hQB
      · refine hrot_step _ (hrot_step _ ?_)
        rw [boardRotate90Poly_tRot2At, boardRotate90Poly_tRot3At]
        refine hhit_unrot _ _ ?_
        rw [← boardRotate90Poly_tRot3At, ← boardRotate90Poly_tRot2At,
          boardRotate90Poly_subset_squareBoardFinset, boardRotate90Poly_subset_squareBoardFinset]
        exact hQB
      · refine hrot_step _ ?_
        rw [boardRotate90Poly_tRot3At]
        refine hhit_unrot _ _ ?_
        rw [← boardRotate90Poly_tRot3At, boardRotate90Poly_subset_squareBoardFinset]; exact hQB
  exact (cpFree_le_of_isFreePacking hpack).trans (card_insert_le_four P0 P1 P2 P3)

end FreeTPolyomino

/-! ### The T_{4,3} three-piece free packing example and proof-errata counterexamples -/

section ExamplesAndErrata

/-- Explicit three-piece free packing of $T_{4,3}$ on the $12 \times 12$ board:
$T_{4,3}$ at $(5, 4)$, $T_{4,3}$ at $(5, 9)$, and $TR_{4,3}$ at $(10, 8)$. -/
def t43FreePackingSet : Finset (Finset (ℤ × ℤ)) :=
  {tPolyAt 4 3 5 4, tPolyAt 4 3 5 9, tRot1At 4 3 10 8}

/-- Definitional unfolding of `t43FreePackingSet`. -/
lemma t43FreePackingSet_def :
    t43FreePackingSet = {tPolyAt 4 3 5 4, tPolyAt 4 3 5 9, tRot1At 4 3 10 8} := rfl

private lemma t43_disjoint_01 : Disjoint (tPolyAt 4 3 5 4) (tPolyAt 4 3 5 9) :=
  tPolyAt_disjoint_of_y_lt (by omega)

private lemma t43_disjoint_02 : Disjoint (tPolyAt 4 3 5 4) (tRot1At 4 3 10 8) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv0 hv2; rw [mem_tPolyAt] at hv0; rw [mem_tRot1At] at hv2
  rcases hv0 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

private lemma t43_disjoint_12 : Disjoint (tPolyAt 4 3 5 9) (tRot1At 4 3 10 8) := by
  rw [Finset.disjoint_left]; rintro ⟨i, j⟩ hv1 hv2; rw [mem_tPolyAt] at hv1; rw [mem_tRot1At] at hv2
  rcases hv1 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rcases hv2 with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega

/-- `t43FreePackingSet` is a valid maximal free packing of `tPoly 4 3` on the $12 \times 12$
board. -/
theorem isFreePacking_t43FreePackingSet :
    IsFreePacking (squareBoardFinset (tPoly 4 3).card) (tPoly 4 3) t43FreePackingSet := by
  let Q0 := tPolyAt 4 3 5 4; let Q1 := tPolyAt 4 3 5 9; let Q2 := tRot1At 4 3 10 8
  rw [isFreePacking_iff_of_nonempty (tPoly_nonempty 4 3)]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Q hQ; rw [t43FreePackingSet_def] at hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · exact freeEquiv_tPoly_tPolyAt 4 3 5 4
    · rcases Finset.mem_insert.mp hQ with rfl | hQ
      · exact freeEquiv_tPoly_tPolyAt 4 3 5 9
      · rw [Finset.mem_singleton.mp hQ]; exact freeEquiv_tPoly_tRot1At 4 3 10 8
  · intro Q hQ; rw [t43FreePackingSet_def] at hQ
    rcases Finset.mem_insert.mp hQ with rfl | hQ
    · rw [tPolyAt_subset_board_iff]; omega
    · rcases Finset.mem_insert.mp hQ with rfl | hQ
      · rw [tPolyAt_subset_board_iff]; omega
      · rw [Finset.mem_singleton.mp hQ, tRot1At_subset_board_iff]; omega
  · rw [t43FreePackingSet_def]
    exact pairwiseDisjoint_triple t43_disjoint_01 t43_disjoint_02 t43_disjoint_12
  · intro Q hPQ hQB; rw [t43FreePackingSet_def]
    rcases freeEquiv_tPoly_iff.mp hPQ with
      ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩ | ⟨x, y, rfl⟩
    · rw [tPolyAt_subset_board_iff] at hQB
      by_cases hy4 : y ≤ 4
      · refine ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_,
          mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
        rw [mem_tPolyAt]; by_cases heq' : y = 4 <;> [left; right] <;> omega
      · by_cases hy5 : y = 5
        · exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
            ⟨(5, 5), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, hy5.symm⟩),
              mem_tPolyAt.mpr (Or.inr ⟨rfl, by omega, by omega⟩)⟩⟩
        · refine ⟨Q1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(x, 9), ?_,
              mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
          rw [mem_tPolyAt]; by_cases heq' : y = 9 <;> [left; right] <;> omega
    · rw [tRot1At_subset_board_iff] at hQB
      by_cases hx9 : x ≤ 9
      · exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
          ⟨(x, 4), mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩),
            mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
      · refine ⟨Q2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)), Finset.not_disjoint_iff.mpr ?_⟩
        by_cases hx10 : x = 10
        · exact ⟨(10, 4), mem_tRot1At.mpr (Or.inl ⟨hx10.symm, by omega, by omega⟩),
            mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
        · exact ⟨(10, y), mem_tRot1At.mpr (Or.inr ⟨by omega, by omega, rfl⟩),
            mem_tRot1At.mpr (Or.inl ⟨rfl, by omega, by omega⟩)⟩
    · rw [tRot2At_subset_board_iff] at hQB
      by_cases hy7 : y ≤ 7
      · refine ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr ⟨(x, 4), ?_,
          mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
        rw [mem_tRot2At]; by_cases heq' : y = 4 <;> [left; right] <;> omega
      · by_cases hy8 : y = 8
        · exact ⟨Q2, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)), Finset.not_disjoint_iff.mpr
            ⟨(7, 8), mem_tRot2At.mpr (Or.inl ⟨by omega, by omega, hy8.symm⟩),
              mem_tRot1At.mpr (Or.inr ⟨by omega, by omega, rfl⟩)⟩⟩
        · refine ⟨Q1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.not_disjoint_iff.mpr ⟨(x, 9), ?_,
              mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩
          rw [mem_tRot2At]; by_cases heq' : y = 9 <;> [left; right] <;> omega
    · rw [tRot3At_subset_board_iff] at hQB
      exact ⟨Q0, Finset.mem_insert_self _ _, Finset.not_disjoint_iff.mpr
        ⟨(x, 4), mem_tRot3At.mpr (Or.inl ⟨rfl, by omega, by omega⟩),
          mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩)⟩⟩

/-- `t43FreePackingSet` contains exactly $3$ polyominoes. -/
lemma card_t43FreePackingSet : t43FreePackingSet.card = 3 := by
  have hne01 : tPolyAt 4 3 5 4 ≠ tPolyAt 4 3 5 9 := fun h ↦ (tPolyAt_nonempty 4 3 5 4).ne_empty
    (by have hd := t43_disjoint_01; rwa [← h, Finset.disjoint_self_iff_empty] at hd)
  have hne02 : tPolyAt 4 3 5 4 ≠ tRot1At 4 3 10 8 := fun h ↦ (tPolyAt_nonempty 4 3 5 4).ne_empty
    (by have hd := t43_disjoint_02; rwa [← h, Finset.disjoint_self_iff_empty] at hd)
  have hne12 : tPolyAt 4 3 5 9 ≠ tRot1At 4 3 10 8 := fun h ↦ (tPolyAt_nonempty 4 3 5 9).ne_empty
    (by have hd := t43_disjoint_12; rwa [← h, Finset.disjoint_self_iff_empty] at hd)
  rw [t43FreePackingSet_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp [hne01, hne02, hne12]

/-- The clumsy free packing number of $T_{4,3}$ is at most $3$. -/
theorem cpFree_tPoly_four_three_le : cpFree (tPoly 4 3) ≤ 3 :=
  (cpFree_le_of_isFreePacking isFreePacking_t43FreePackingSet).trans_eq card_t43FreePackingSet

/-- Counterexample witnessing the clamping-row overlap when $n = 2a + b + 1$ satisfies
$n \equiv b + 1 \pmod{2b + 1}$: placing an added copy of $T_{a,b}$ with anchor at row
$n - (b + 1)$ overlaps the preceding arithmetic-progression piece at row $n - (2b + 1)$
at cell $(\lfloor b/2 \rfloor + a + 1, n - (b + 1))$ (for example $a = 3, b = 1, n = 8$). -/
lemma tPolyAt_clamp_sub_one_overlap {a b : ℕ} (hb : 1 ≤ b) (hle : b ≤ 2 * a)
    (hmod : (2 * a + b + 1) % (2 * b + 1) = b + 1) :
    let n : ℤ := (2 * a + b + 1 : ℕ)
    let x0 : ℤ := (a : ℤ) + ((b / 2 : ℕ) : ℤ) + 1
    tPolyAt a b x0 (n - (2 * (b : ℤ) + 1)) ⊆ squareBoardFinset (tPoly a b).card ∧
      tPolyAt a b x0 (n - ((b : ℤ) + 1)) ⊆ squareBoardFinset (tPoly a b).card ∧
      ¬ Disjoint (tPolyAt a b x0 (n - (2 * (b : ℤ) + 1)))
          (tPolyAt a b x0 (n - ((b : ℤ) + 1))) := by
  intro n x0
  have hdiv_ge : 1 ≤ (2 * a + b + 1) / (2 * b + 1) := Nat.div_pos (by omega) (Nat.succ_pos _)
  have hdm : (2 * b + 1) * ((2 * a + b + 1) / (2 * b + 1)) + (b + 1) = 2 * a + b + 1 := by
    have h := Nat.div_add_mod (2 * a + b + 1) (2 * b + 1); omega
  have hbound : 2 * b + 1 + (b + 1) ≤ 2 * a + b + 1 := by nlinarith
  have hx0_bounds : (a : ℤ) + 1 ≤ x0 ∧ x0 ≤ (a : ℤ) + (b : ℤ) + 1 := by
    have hb2 : (b / 2 : ℕ) ≤ b := Nat.div_le_self b 2; dsimp [x0]; omega
  refine ⟨?_, ?_, Finset.not_disjoint_iff.mpr ?_⟩
  · rw [tPolyAt_subset_board_iff]; dsimp [n]; omega
  · rw [tPolyAt_subset_board_iff]; dsimp [n]; omega
  · refine ⟨(x0, n - ((b : ℤ) + 1)), ?_, anchor_mem_tPolyAt _ _ _ _⟩
    rw [mem_tPolyAt]; right; refine ⟨rfl, ?_, ?_⟩ <;> omega

/-- Concrete $a = 1$ ($4 \times 4$ board) counterexample showing that an unrotated $T_{1,1}$
leaving column $4$ empty may still have anchor row $> a + 1$ and collide with $TR_{1,1}$ at
$C_{4, 3}$ at cell $(3, 3)$. -/
lemma tPolyAt_diag_anchor_overlap_tRot1At :
    tPolyAt 1 1 2 3 ⊆ squareBoardFinset (tPoly 1 1).card ∧
      (∀ j : ℤ, (4, j) ∉ tPolyAt 1 1 2 3) ∧
      tRot1At 1 1 4 3 ⊆ squareBoardFinset (tPoly 1 1).card ∧
      ¬ Disjoint (tPolyAt 1 1 2 3) (tRot1At 1 1 4 3) := by
  refine ⟨?_, ?_, ?_, Finset.not_disjoint_iff.mpr ?_⟩
  · rw [tPolyAt_subset_board_iff]; omega
  · intro j hj; rw [mem_tPolyAt] at hj; omega
  · rw [tRot1At_subset_board_iff]; omega
  · exact ⟨(3, 3), mem_tPolyAt.mpr (Or.inl ⟨by omega, by omega, rfl⟩),
      mem_tRot1At.mpr (Or.inr ⟨by omega, by omega, rfl⟩)⟩

end ExamplesAndErrata

end Papers.arxiv_2203_06675
