module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Binary-String Metatile Digraph and Walk-to-Tiling Bijections

Formalization of the binary-string metatile directed pseudograph from Section 5 and Section 6 of
Michael A. Allen, *On a Two-Parameter
Family of Generalizations of Pascal's Triangle* (`arXiv:2209.01377`), together with the
bijections between closed walks at `metatileZero m t` and $(1, m - 1; t)$-comb board tilings.

## Main declarations

- `Papers.arxiv_2209_01377.MetatileState`, `Papers.arxiv_2209_01377.metatileZero`,
  `Papers.arxiv_2209_01377.stepSquare`, `Papers.arxiv_2209_01377.canPlaceComb`,
  `Papers.arxiv_2209_01377.stepComb`, `Papers.arxiv_2209_01377.MetatileArc`:
  states and arcs ($S$ and $C$) of the binary-string metatile digraph for `(m, t)`.
- `Papers.arxiv_2209_01377.tileWeightedMetatileQuiver`,
  `Papers.arxiv_2209_01377.cellWeightedMetatileQuiver`: tile-count and cell-count weighted
  metatile digraphs.
- `Papers.arxiv_2209_01377.closedWalkEquivBoardCombTilings`: bijection between closed walks at
  `metatileZero m t` and `(1, m - 1; t)`-comb board tilings.
- `Papers.arxiv_2209_01377.walkCombsCountZ_tileWeighted_eq_chb`,
  `Papers.arxiv_2209_01377.walkCountZ_tileWeighted_eq_rowSum`,
  `Papers.arxiv_2209_01377.walkCombsCountZ_cellWeighted_eq_ch`,
  `Papers.arxiv_2209_01377.walkCountZ_cellWeighted_eq_antidiagSum`: walk-to-tiling
  identities for $\langle n \mid k \rangle_{m,t}$, row sums, $\binom{n}{k}_{m,t}$, and
  $(1, t - 1)$-antidiagonal sums.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 5: binary-string metatile digraph construction and
    tile-weighted walk correspondence.
  - Section 6: cell-weighted metatile digraph correspondence for
    $\binom{n}{k}_{m,t}$ and $(1, t - 1)$-antidiagonal sums.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Binary-String Metatile Digraph -/

theorem leastUnoccupied_nonempty (O : Finset ℕ) :
    ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O)).Nonempty := by
  by_contra hem
  rw [Finset.not_nonempty_iff_eq_empty] at hem
  have hsub : Finset.Icc (1 : ℕ) (O.card + 1) ⊆ O := fun x hx ↦ by
    by_contra hxO
    have hmem : x ∈ (Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O) :=
      Finset.mem_filter.mpr ⟨hx, hxO⟩
    rw [hem] at hmem; exact Finset.notMem_empty x hmem
  have hcard := Finset.card_le_card hsub; rw [Nat.card_Icc] at hcard; omega

/-- Least positive integer not belonging to a finite set `O : Finset ℕ`. -/
def leastUnoccupied (O : Finset ℕ) : ℕ :=
  ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O)).min' (leastUnoccupied_nonempty O)

/-- Unfolding lemma for `leastUnoccupied`. -/
theorem leastUnoccupied_def (O : Finset ℕ) :
    leastUnoccupied O =
      ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O)).min' (leastUnoccupied_nonempty O) := rfl

theorem leastUnoccupied_pos (O : Finset ℕ) : 1 ≤ leastUnoccupied O :=
  (Finset.mem_Icc.mp (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O))
      (leastUnoccupied_nonempty O))).1).1

theorem notMem_leastUnoccupied (O : Finset ℕ) : leastUnoccupied O ∉ O :=
  (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O))
      (leastUnoccupied_nonempty O))).2

theorem mem_of_lt_leastUnoccupied {O : Finset ℕ} {x : ℕ} (hx1 : 1 ≤ x)
    (hx : x < leastUnoccupied O) : x ∈ O := by
  have hle : leastUnoccupied O ≤ O.card + 1 :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp
      (Finset.min'_mem ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O))
        (leastUnoccupied_nonempty O))).1).2
  by_contra hxO
  have hmin := Finset.min'_le ((Finset.Icc (1 : ℕ) (O.card + 1)).filter (· ∉ O)) x
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, by omega⟩, hxO⟩)
  change leastUnoccupied O ≤ x at hmin
  omega

theorem leastUnoccupied_eq_iff {O : Finset ℕ} {δ : ℕ} :
    leastUnoccupied O = δ ↔ 1 ≤ δ ∧ δ ∉ O ∧ ∀ x, 1 ≤ x → x < δ → x ∈ O := by
  refine ⟨fun h ↦ h ▸ ⟨leastUnoccupied_pos O, notMem_leastUnoccupied O,
    fun _ ↦ mem_of_lt_leastUnoccupied⟩, fun ⟨h1, hnot, hlt⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact notMem_leastUnoccupied O (hlt (leastUnoccupied O) (leastUnoccupied_pos O) h)
  · exact hnot (mem_of_lt_leastUnoccupied h1 h)

@[simp] theorem leastUnoccupied_insert_zero (O : Finset ℕ) :
    leastUnoccupied (insert 0 O) = leastUnoccupied O := by
  rw [leastUnoccupied_eq_iff]
  refine ⟨leastUnoccupied_pos O, fun h ↦ ?_,
    fun x hx1 hx ↦ Finset.mem_insert_of_mem (mem_of_lt_leastUnoccupied hx1 hx)⟩
  rcases Finset.mem_insert.mp h with h0 | hO
  · have := leastUnoccupied_pos O; omega
  · exact notMem_leastUnoccupied O hO

/-- Shift elements of `O` strictly above `leastUnoccupied O` down by `leastUnoccupied O`. -/
def shiftAbove (O : Finset ℕ) : Finset ℕ :=
  (O.filter fun d ↦ leastUnoccupied O < d).image fun d ↦ d - leastUnoccupied O

/-- Unfolding lemma for `shiftAbove`. -/
theorem shiftAbove_def (O : Finset ℕ) :
    shiftAbove O =
      (O.filter fun d ↦ leastUnoccupied O < d).image fun d ↦ d - leastUnoccupied O := rfl

@[simp] theorem mem_shiftAbove_iff {O : Finset ℕ} {y : ℕ} :
    y ∈ shiftAbove O ↔ 1 ≤ y ∧ y + leastUnoccupied O ∈ O := by
  simp only [shiftAbove, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨d, ⟨hd, hlt⟩, rfl⟩
    have hsub : d - leastUnoccupied O + leastUnoccupied O = d := by omega
    exact ⟨by omega, hsub.symm ▸ hd⟩
  · rintro ⟨hy1, hyO⟩; exact ⟨y + leastUnoccupied O, ⟨hyO, by omega⟩, by omega⟩

@[simp] theorem shiftAbove_insert_zero (O : Finset ℕ) :
    shiftAbove (insert 0 O) = shiftAbove O := by
  ext y; simp only [mem_shiftAbove_iff, leastUnoccupied_insert_zero, Finset.mem_insert]
  have hpos := leastUnoccupied_pos O
  constructor
  · rintro ⟨hy1, h0 | hyO⟩
    · omega
    · exact ⟨hy1, hyO⟩
  · rintro ⟨hy1, hyO⟩; exact ⟨hy1, Or.inr hyO⟩

private lemma card_add_leastUnoccupied_of_zero_mem {O : Finset ℕ} (h0 : 0 ∈ O) :
    leastUnoccupied O + #(shiftAbove O) = #O := by
  have hpart : O = O.filter (· < leastUnoccupied O) ∪ O.filter (leastUnoccupied O < ·) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hlt : x < leastUnoccupied O
    · exact Or.inl ⟨hx, hlt⟩
    · have hne : x ≠ leastUnoccupied O := fun h ↦ notMem_leastUnoccupied O (h ▸ hx)
      exact Or.inr ⟨hx, by omega⟩
  have hdisj : Disjoint (O.filter (· < leastUnoccupied O)) (O.filter (leastUnoccupied O < ·)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hrange : O.filter (· < leastUnoccupied O) = Finset.range (leastUnoccupied O) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun hx ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le x) with rfl | hx1
    · exact ⟨h0, hx⟩
    · exact ⟨mem_of_lt_leastUnoccupied hx1 hx, hx⟩
  have him : #(shiftAbove O) = #(O.filter (leastUnoccupied O < ·)) := by
    rw [shiftAbove_def, Finset.card_image_of_injOn]
    intro d₁ hd₁ d₂ hd₂ hEq
    have h1 := (Finset.mem_filter.mp hd₁).2; have h2 := (Finset.mem_filter.mp hd₂).2
    dsimp only at hEq; omega
  calc leastUnoccupied O + #(shiftAbove O)
      = #(Finset.range (leastUnoccupied O)) + #(O.filter (leastUnoccupied O < ·)) := by
        rw [Finset.card_range, him]
    _ = #(O.filter (· < leastUnoccupied O)) + #(O.filter (leastUnoccupied O < ·)) := by rw [hrange]
    _ = #(O.filter (· < leastUnoccupied O) ∪ O.filter (leastUnoccupied O < ·)) :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ = #O := by rw [← hpart]

/-- State of the binary-string metatile digraph for parameters `(m, t)`: the set of occupied
positive offsets relative to the first unoccupied cell `0`. -/
@[ext] structure MetatileState (m t : ℕ) where
  /-- Occupied positive offsets relative to the first unoccupied cell `0`. -/
  val : Finset ℕ
  /-- Every occupied offset lies in `{1, ..., (t - 1) * m - 1}`. -/
  prop : val ⊆ Finset.Icc 1 ((t - 1) * m - 1)
  deriving DecidableEq

instance instFintypeMetatileState (m t : ℕ) : Fintype (MetatileState m t) :=
  Fintype.ofEquiv { W : Finset ℕ // W ∈ (Finset.Icc 1 ((t - 1) * m - 1)).powerset }
    { toFun := fun W ↦ ⟨W.1, Finset.mem_powerset.mp W.2⟩
      invFun := fun W ↦ ⟨W.val, Finset.mem_powerset.mpr W.prop⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- The `0` node of the metatile digraph, representing the empty board or a completed
metatile. -/
def metatileZero (m t : ℕ) : MetatileState m t := ⟨∅, Finset.empty_subset _⟩

/-- Unfolding lemma for `metatileZero`. -/
theorem metatileZero_def (m t : ℕ) : metatileZero m t = ⟨∅, Finset.empty_subset _⟩ := rfl

@[simp] theorem val_metatileZero (m t : ℕ) : (metatileZero m t).val = ∅ := rfl

/-- State transition when placing a unit square `S` at cell `0` in state `W`. -/
def stepSquare (m t : ℕ) (W : MetatileState m t) : MetatileState m t :=
  ⟨shiftAbove W.val, fun y hy ↦ by
    rw [mem_shiftAbove_iff] at hy
    have hmem := Finset.mem_Icc.mp (W.prop hy.2)
    have hpos := leastUnoccupied_pos W.val
    rw [Finset.mem_Icc]; omega⟩

/-- Unfolding lemma for `stepSquare`. -/
theorem stepSquare_def (m t : ℕ) (W : MetatileState m t) :
    (stepSquare m t W).val = shiftAbove W.val := rfl

/-- Predicate stating that a `(1, m - 1; t)`-comb can be placed starting at cell `0` in
state `W` without overlapping already-occupied offsets. -/
def canPlaceComb (m t : ℕ) (W : MetatileState m t) : Prop :=
  ∀ q ∈ Finset.range t, q * m ∉ W.val

/-- Unfolding lemma for `canPlaceComb`. -/
theorem canPlaceComb_def (m t : ℕ) (W : MetatileState m t) :
    canPlaceComb m t W = ∀ q ∈ Finset.range t, q * m ∉ W.val := rfl

instance instDecidableCanPlaceComb (m t : ℕ) (W : MetatileState m t) :
    Decidable (canPlaceComb m t W) :=
  inferInstanceAs (Decidable (∀ q ∈ Finset.range t, q * m ∉ W.val))

@[simp, grind =] theorem canPlaceComb_iff {m t : ℕ} {W : MetatileState m t} :
    canPlaceComb m t W ↔ ∀ q, 1 ≤ q → q < t → q * m ∉ W.val := by
  simp only [canPlaceComb, Finset.mem_range]
  refine ⟨fun h q _ hq ↦ h q hq, fun h q hq ↦ ?_⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · intro h0; have := (Finset.mem_Icc.mp (W.prop h0)).1; omega
  · exact h q hq1 hq

/-- State transition when placing a `(1, m - 1; t)`-comb `C` at cell `0` in state `W`. -/
def stepComb (m t : ℕ) (W : MetatileState m t) : MetatileState m t :=
  ⟨shiftAbove (insert 0 W.val ∪ (Finset.range t).image (· * m)), fun y hy ↦ by
    rw [mem_shiftAbove_iff] at hy
    set δ := leastUnoccupied (insert 0 W.val ∪ (Finset.range t).image (· * m))
    have hpos : 1 ≤ δ := leastUnoccupied_pos _
    rw [Finset.mem_Icc]; refine ⟨hy.1, ?_⟩
    rcases Finset.mem_union.mp hy.2 with hins | him
    · rcases Finset.mem_insert.mp hins with h0 | hW
      · omega
      · have := (Finset.mem_Icc.mp (W.prop hW)).2; omega
    · rcases Finset.mem_image.mp him with ⟨q, hq, hqm⟩
      rw [Finset.mem_range] at hq
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hqm; omega
      have hmul : q * m ≤ (t - 1) * m := Nat.mul_le_mul_right m (by omega)
      omega⟩

/-- Unfolding lemma for `stepComb`. -/
theorem stepComb_def (m t : ℕ) (W : MetatileState m t) :
    (stepComb m t W).val = shiftAbove (insert 0 W.val ∪ (Finset.range t).image (· * m)) := rfl

/-- Directed arcs of the binary-string metatile pseudograph from state `u` to state `v`:
either adding a unit square `S` or (when valid) adding a `(1, m - 1; t)`-comb `C`. -/
inductive MetatileArc (m t : ℕ) (u v : MetatileState m t) : Type
  /-- Arc corresponding to placing a unit square `S`. -/
  | square (h : stepSquare m t u = v) : MetatileArc m t u v
  /-- Arc corresponding to placing a `(1, m - 1; t)`-comb `C`. -/
  | comb (hcan : canPlaceComb m t u) (h : stepComb m t u = v) : MetatileArc m t u v
  deriving DecidableEq

instance instFintypeMetatileArc (m t : ℕ) (u v : MetatileState m t) :
    Fintype (MetatileArc m t u v) :=
  Fintype.ofEquiv
    { b : Bool // if b then stepSquare m t u = v else canPlaceComb m t u ∧ stepComb m t u = v }
    { toFun := fun ⟨b, hb⟩ ↦ match b, hb with
        | true, h => MetatileArc.square h
        | false, ⟨hcan, h⟩ => MetatileArc.comb hcan h
      invFun := fun
        | MetatileArc.square h => ⟨true, h⟩
        | MetatileArc.comb hcan h => ⟨false, ⟨hcan, h⟩⟩
      left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
      right_inv := fun e ↦ by cases e <;> rfl }

instance instQuiverMetatileState (m t : ℕ) : Quiver (MetatileState m t) := ⟨MetatileArc m t⟩

instance instFintypeHomMetatileState (m t : ℕ) (u v : MetatileState m t) : Fintype (u ⟶ v) :=
  instFintypeMetatileArc m t u v

instance instDecidableEqHomMetatileState (m t : ℕ) (u v : MetatileState m t) :
    DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (MetatileArc m t u v))

/-- Tile-weighted metatile digraph: every tile (`S` or `C`) has length `1`, with `0` combs
for `S` and `1` comb for `C`. -/
def tileWeightedMetatileQuiver (m t : ℕ) : WeightedQuiver (MetatileState m t) where
  len | .square _ => 1 | .comb _ _ => 1
  combs | .square _ => 0 | .comb _ _ => 1
  len_pos e := by cases e <;> exact Nat.zero_lt_one
  combs_le_len e := by cases e <;> simp

@[simp] theorem tileWeightedMetatileQuiver_len_square {m t : ℕ} {u v : MetatileState m t}
    (h : stepSquare m t u = v) :
    (tileWeightedMetatileQuiver m t).len (MetatileArc.square h) = 1 := rfl

@[simp] theorem tileWeightedMetatileQuiver_len_comb {m t : ℕ} {u v : MetatileState m t}
    (hcan : canPlaceComb m t u) (h : stepComb m t u = v) :
    (tileWeightedMetatileQuiver m t).len (MetatileArc.comb hcan h) = 1 := rfl

@[simp] theorem tileWeightedMetatileQuiver_combs_square {m t : ℕ} {u v : MetatileState m t}
    (h : stepSquare m t u = v) :
    (tileWeightedMetatileQuiver m t).combs (MetatileArc.square h) = 0 := rfl

@[simp] theorem tileWeightedMetatileQuiver_combs_comb {m t : ℕ} {u v : MetatileState m t}
    (hcan : canPlaceComb m t u) (h : stepComb m t u = v) :
    (tileWeightedMetatileQuiver m t).combs (MetatileArc.comb hcan h) = 1 := rfl

/-- Cell-weighted metatile digraph (for `1 ≤ t`): `S` occupies `1` cell (`0` combs) and `C`
occupies `t` cells (`1` comb). -/
def cellWeightedMetatileQuiver (m t : ℕ) (ht : 1 ≤ t) : WeightedQuiver (MetatileState m t) where
  len | .square _ => 1 | .comb _ _ => t
  combs | .square _ => 0 | .comb _ _ => 1
  len_pos e := by
    cases e with
    | square _ => exact Nat.zero_lt_one
    | comb _ _ => exact ht
  combs_le_len e := by
    cases e with
    | square _ => exact Nat.zero_le _
    | comb _ _ => exact ht

@[simp] theorem cellWeightedMetatileQuiver_len_square {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (h : stepSquare m t u = v) :
    (cellWeightedMetatileQuiver m t ht).len (MetatileArc.square h) = 1 := rfl

@[simp] theorem cellWeightedMetatileQuiver_len_comb {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (hcan : canPlaceComb m t u) (h : stepComb m t u = v) :
    (cellWeightedMetatileQuiver m t ht).len (MetatileArc.comb hcan h) = t := rfl

@[simp] theorem cellWeightedMetatileQuiver_combs_square {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (h : stepSquare m t u = v) :
    (cellWeightedMetatileQuiver m t ht).combs (MetatileArc.square h) = 0 := rfl

@[simp] theorem cellWeightedMetatileQuiver_combs_comb {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (hcan : canPlaceComb m t u) (h : stepComb m t u = v) :
    (cellWeightedMetatileQuiver m t ht).combs (MetatileArc.comb hcan h) = 1 := rfl

@[simp] theorem pathCombs_tileWeighted_eq_cellWeighted {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (p : Quiver.Path u v) :
    (tileWeightedMetatileQuiver m t).pathCombs p =
      (cellWeightedMetatileQuiver m t ht).pathCombs p := by
  induction p with
  | nil => rfl
  | cons p e ih => cases e <;> simp [ih]

theorem pathLen_cellWeighted_eq_tileWeighted_add {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (p : Quiver.Path u v) :
    (cellWeightedMetatileQuiver m t ht).pathLen p =
      (tileWeightedMetatileQuiver m t).pathLen p +
        (t - 1) * (tileWeightedMetatileQuiver m t).pathCombs p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases e with
    | square h => simp; omega
    | comb hcan h =>
      simp only [WeightedQuiver.pathLen_cons, WeightedQuiver.pathCombs_cons,
        tileWeightedMetatileQuiver_len_comb, tileWeightedMetatileQuiver_combs_comb,
        cellWeightedMetatileQuiver_len_comb]
      have ht1 : t = 1 + (t - 1) := by omega
      calc (cellWeightedMetatileQuiver m t ht).pathLen p + t
          = ((tileWeightedMetatileQuiver m t).pathLen p +
              (t - 1) * (tileWeightedMetatileQuiver m t).pathCombs p) + (1 + (t - 1)) := by
            rw [ih, ← ht1]
        _ = ((tileWeightedMetatileQuiver m t).pathLen p + 1) +
              (t - 1) * ((tileWeightedMetatileQuiver m t).pathCombs p + 1) := by ring

theorem mul_pathCombs_le_pathLen_cellWeighted {m t : ℕ} (ht : 1 ≤ t)
    {u v : MetatileState m t} (p : Quiver.Path u v) :
    t * (cellWeightedMetatileQuiver m t ht).pathCombs p ≤
      (cellWeightedMetatileQuiver m t ht).pathLen p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases e with
    | square h => simp; omega
    | comb hcan h =>
      simp only [WeightedQuiver.pathLen_cons, WeightedQuiver.pathCombs_cons,
        cellWeightedMetatileQuiver_len_comb, cellWeightedMetatileQuiver_combs_comb, Nat.mul_add,
        mul_one]
      omega

/-! ### Walk-to-Tiling Bijections and Triangle Identities -/

/-- Cells covered by a prefix `[1, a - 1]` together with shifted occupied offsets `W`. -/
def coveredCells {m t : ℕ} (a : ℕ) (W : MetatileState m t) : Finset ℕ :=
  Finset.Icc 1 (a - 1) ∪ W.val.image (a + ·)

@[simp] theorem mem_coveredCells_iff {m t a x : ℕ} (ha : 1 ≤ a) (W : MetatileState m t) :
    x ∈ coveredCells a W ↔ (1 ≤ x ∧ x < a) ∨ (a < x ∧ x - a ∈ W.val) := by
  simp only [coveredCells, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨d, hd, rfl⟩)
    · exact Or.inl ⟨h1, by omega⟩
    · have hd1 := (Finset.mem_Icc.mp (W.prop hd)).1; exact Or.inr ⟨by omega, by simpa using hd⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨x - a, h2, by omega⟩

@[simp] theorem coveredCells_zero {m t a : ℕ} (ha : 1 ≤ a) :
    coveredCells a (metatileZero m t) = Finset.Icc 1 (a - 1) := by
  ext x; rw [mem_coveredCells_iff ha]; simp; omega

theorem coveredCells_stepSquare {m t a : ℕ} (ha : 1 ≤ a) (W : MetatileState m t) :
    coveredCells (a + leastUnoccupied W.val) (stepSquare m t W) = insert a (coveredCells a W) := by
  set δ := leastUnoccupied W.val
  have hδ : 1 ≤ δ := leastUnoccupied_pos W.val
  ext x
  simp only [Finset.mem_insert, mem_coveredCells_iff (by omega : 1 ≤ a + δ),
    mem_coveredCells_iff ha, stepSquare_def, mem_shiftAbove_iff]
  constructor
  · rintro (⟨hx1, hxa⟩ | ⟨_, _, hmem⟩)
    · rcases lt_trichotomy x a with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨hx1, hlt⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨hgt, mem_of_lt_leastUnoccupied (by omega) (by omega)⟩)
    · exact Or.inr (Or.inr ⟨by omega, by convert hmem using 2; omega⟩)
  · rintro (rfl | ⟨hx1, hxa⟩ | ⟨hax, hmem⟩)
    · exact Or.inl ⟨ha, by omega⟩
    · exact Or.inl ⟨hx1, by omega⟩
    · rcases lt_trichotomy (x - a) δ with hlt | heq | hgt
      · exact Or.inl ⟨by omega, by omega⟩
      · exact absurd (by convert hmem using 1; exact heq.symm) (notMem_leastUnoccupied W.val)
      · exact Or.inr ⟨by omega, by omega, by convert hmem using 2; omega⟩

theorem disjoint_coveredCells_unitComb {m t a : ℕ} (ha : 1 ≤ a)
    {W : MetatileState m t} (hcan : canPlaceComb m t W) :
    Disjoint (coveredCells a W) (unitComb m t a) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2; rw [mem_coveredCells_iff ha] at hx1
  rcases mem_unitComb_iff.mp hx2 with ⟨q, hq, rfl⟩
  rcases hx1 with ⟨_, hlt⟩ | ⟨_, hmem⟩
  · omega
  · have hsub : a + q * m - a = q * m := by omega
    rw [hsub] at hmem; exact hcan q (Finset.mem_range.mpr hq) hmem

theorem coveredCells_stepComb {m t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) (W : MetatileState m t) :
    coveredCells (a + leastUnoccupied (insert 0 W.val ∪ (Finset.range t).image (· * m)))
      (stepComb m t W) = coveredCells a W ∪ unitComb m t a := by
  set O := insert 0 W.val ∪ (Finset.range t).image (· * m)
  set δ := leastUnoccupied O
  have hδ : 1 ≤ δ := leastUnoccupied_pos O
  have hδ_eq : leastUnoccupied (insert 0 W.val ∪ (Finset.range t).image (· * m)) = δ := rfl
  ext x
  simp only [Finset.mem_union, mem_coveredCells_iff (by omega : 1 ≤ a + δ),
    mem_coveredCells_iff ha, stepComb_def, mem_shiftAbove_iff, mem_unitComb_iff,
    Finset.mem_insert, Finset.mem_image, Finset.mem_range, hδ_eq]
  constructor
  · rintro (⟨hx1, hxa⟩ | ⟨_, _, (h0 | hW) | ⟨q, hq, hqm⟩⟩)
    · rcases lt_trichotomy x a with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hx1, hlt⟩)
      · exact Or.inr ⟨0, ht, by simp⟩
      · have hO' : x - a ∈ O := mem_of_lt_leastUnoccupied (by omega) (by omega)
        simp only [O, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
          Finset.mem_range] at hO'
        rcases hO' with (h0 | hW) | ⟨q, hq, hqm⟩
        · omega
        · exact Or.inl (Or.inr ⟨hgt, hW⟩)
        · exact Or.inr ⟨q, hq, by omega⟩
    · omega
    · exact Or.inl (Or.inr ⟨by omega, by convert hW using 1; omega⟩)
    · exact Or.inr ⟨q, hq, by omega⟩
  · rintro ((⟨hx1, hxa⟩ | ⟨hax, hW⟩) | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨hx1, by omega⟩
    · rcases lt_trichotomy (x - a) δ with hlt | heq | hgt
      · exact Or.inl ⟨by omega, by omega⟩
      · exact absurd (Finset.mem_union_left _
          (Finset.mem_insert_of_mem (by convert hW using 1; exact heq.symm)))
          (notMem_leastUnoccupied O)
      · exact Or.inr ⟨by omega, by omega,
          Or.inl (Or.inr (by convert hW using 1; omega))⟩
    · obtain ⟨k, hkm⟩ : ∃ k, q * m = k := ⟨_, rfl⟩
      rcases lt_trichotomy k δ with hlt | heq | hgt
      · exact Or.inl ⟨by omega, by omega⟩
      · exact absurd (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, hkm.trans heq⟩))
          (notMem_leastUnoccupied O)
      · exact Or.inr ⟨by omega, by omega, Or.inr ⟨q, hq, by omega⟩⟩

private lemma card_stepSquare {m t : ℕ} (W : MetatileState m t) :
    leastUnoccupied W.val + #(stepSquare m t W).val = #W.val + 1 := by
  have h0 : 0 ∉ W.val := fun h ↦ by have := (Finset.mem_Icc.mp (W.prop h)).1; omega
  have hsum := card_add_leastUnoccupied_of_zero_mem (Finset.mem_insert_self 0 W.val)
  rwa [leastUnoccupied_insert_zero, shiftAbove_insert_zero, ← stepSquare_def,
    Finset.card_insert_of_notMem h0] at hsum

private lemma card_stepComb {m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t) {W : MetatileState m t}
    (hcan : canPlaceComb m t W) :
    leastUnoccupied (insert 0 W.val ∪ (Finset.range t).image (· * m)) + #(stepComb m t W).val =
      #W.val + t := by
  set O := insert 0 W.val ∪ (Finset.range t).image (· * m)
  have h0 : 0 ∈ O := Finset.mem_union_left _ (Finset.mem_insert_self 0 W.val)
  have hsum := card_add_leastUnoccupied_of_zero_mem h0
  rw [← stepComb_def] at hsum
  have hO : O = W.val ∪ (Finset.range t).image (· * m) := by
    ext x; simp only [O, Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ((rfl | hx) | hx)
      · exact Or.inr ⟨0, ht, by simp⟩
      · exact Or.inl hx
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  have hdisj : Disjoint W.val ((Finset.range t).image (· * m)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨q, hq, rfl⟩; exact hcan q hq hx1
  have him : #((Finset.range t).image (· * m)) = t := by
    rw [Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ Nat.eq_of_mul_eq_mul_right hm h),
      Finset.card_range]
  rw [hsum, hO, Finset.card_union_of_disjoint hdisj, him]

/-- Evaluates a walk in the metatile digraph starting at cursor `a` into `(nextCursor, tiles)`. -/
def walkEval (m t : ℕ) {u : MetatileState m t} :
    ∀ {v : MetatileState m t}, ℕ → Quiver.Path u v → ℕ × Finset (Finset ℕ)
  | _, a, .nil => (a, ∅)
  | _, a, @Quiver.Path.cons _ _ _ w _ p e =>
    let r := walkEval m t a p
    match e with
    | .square _ => (r.1 + leastUnoccupied w.val, insert {r.1} r.2)
    | .comb _ _ =>
      (r.1 + leastUnoccupied (insert 0 w.val ∪ (Finset.range t).image (· * m)),
        insert (unitComb m t r.1) r.2)

@[simp] theorem walkEval_nil (m t a : ℕ) (u : MetatileState m t) :
    walkEval m t a (.nil : Quiver.Path u u) = (a, ∅) := rfl

@[simp] theorem walkEval_cons_square {m t a : ℕ} {u w v : MetatileState m t}
    (p : Quiver.Path u w) (h : stepSquare m t w = v) :
    walkEval m t a (p.cons (MetatileArc.square h)) =
      ((walkEval m t a p).1 + leastUnoccupied w.val,
        insert {(walkEval m t a p).1} (walkEval m t a p).2) := rfl

@[simp] theorem walkEval_cons_comb {m t a : ℕ} {u w v : MetatileState m t}
    (p : Quiver.Path u w) (hcan : canPlaceComb m t w) (h : stepComb m t w = v) :
    walkEval m t a (p.cons (MetatileArc.comb hcan h)) =
      ((walkEval m t a p).1 + leastUnoccupied (insert 0 w.val ∪ (Finset.range t).image (· * m)),
        insert (unitComb m t (walkEval m t a p).1) (walkEval m t a p).2) := rfl

private lemma walkEval_toPath_comp {m t : ℕ} {u w v : MetatileState m t}
    (a : ℕ) (e : u ⟶ w) (q : Quiver.Path w v) :
    match e with
    | .square _ =>
      walkEval m t a (e.toPath.comp q) =
        ((walkEval m t (a + leastUnoccupied u.val) q).1,
          insert {a} (walkEval m t (a + leastUnoccupied u.val) q).2)
    | .comb _ _ =>
      walkEval m t a (e.toPath.comp q) =
        ((walkEval m t (a + leastUnoccupied
            (insert 0 u.val ∪ (Finset.range t).image (· * m))) q).1,
          insert (unitComb m t a) (walkEval m t (a + leastUnoccupied
            (insert 0 u.val ∪ (Finset.range t).image (· * m))) q).2) := by
  cases e with
  | square h =>
    induction q with
    | nil => rfl
    | cons q f ih =>
      rw [Quiver.Path.comp_cons]
      cases f with
      | square g =>
        simp only [walkEval_cons_square] at ih ⊢
        rw [ih, Finset.insert_comm]
      | comb hcan' g =>
        simp only [walkEval_cons_comb] at ih ⊢
        rw [ih, Finset.insert_comm]
  | comb hcan h =>
    induction q with
    | nil => rfl
    | cons q f ih =>
      rw [Quiver.Path.comp_cons]
      cases f with
      | square g =>
        simp only [walkEval_cons_square] at ih ⊢
        rw [ih, Finset.insert_comm]
      | comb hcan' g =>
        simp only [walkEval_cons_comb] at ih ⊢
        rw [ih, Finset.insert_comm]

@[simp] theorem walkEval_toPath_square_comp {m t : ℕ} {u w v : MetatileState m t}
    (a : ℕ) (h : stepSquare m t u = w) (q : Quiver.Path w v) :
    walkEval m t a ((Quiver.Hom.toPath (MetatileArc.square h)).comp q) =
      ((walkEval m t (a + leastUnoccupied u.val) q).1,
        insert {a} (walkEval m t (a + leastUnoccupied u.val) q).2) :=
  walkEval_toPath_comp a (MetatileArc.square h) q

@[simp] theorem walkEval_toPath_comb_comp {m t : ℕ} {u w v : MetatileState m t}
    (a : ℕ) (hcan : canPlaceComb m t u) (h : stepComb m t u = w) (q : Quiver.Path w v) :
    walkEval m t a ((Quiver.Hom.toPath (MetatileArc.comb hcan h)).comp q) =
      ((walkEval m t (a + leastUnoccupied
          (insert 0 u.val ∪ (Finset.range t).image (· * m))) q).1,
        insert (unitComb m t a) (walkEval m t (a + leastUnoccupied
          (insert 0 u.val ∪ (Finset.range t).image (· * m))) q).2) :=
  walkEval_toPath_comp a (MetatileArc.comb hcan h) q

theorem walkEval_spec {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    {u v : MetatileState m t} {a : ℕ} (ha : 1 ≤ a) (p : Quiver.Path u v) :
    a ≤ (walkEval m t a p).1 ∧
    ((walkEval m t a p).2 : Set (Finset ℕ)).PairwiseDisjoint id ∧
    (∀ I ∈ (walkEval m t a p).2, IsCombTile m t I) ∧
    coveredCells a u ∪ (walkEval m t a p).2.biUnion id =
      coveredCells (walkEval m t a p).1 v ∧
    Disjoint (coveredCells a u) ((walkEval m t a p).2.biUnion id) ∧
    #((walkEval m t a p).2.filter fun I ↦ #I = t) =
      (cellWeightedMetatileQuiver m t (by omega)).pathCombs p ∧
    ((walkEval m t a p).1 - a) + #v.val =
      #u.val + (cellWeightedMetatileQuiver m t (by omega)).pathLen p := by
  induction p with
  | nil => simp
  | @cons w v p e ih =>
    obtain ⟨r1, r2, hr_eq⟩ : ∃ r1 r2, walkEval m t a p = (r1, r2) := ⟨_, _, rfl⟩
    rw [hr_eq] at ih; dsimp only at ih
    rcases ih with ⟨ha_le, hdisj, htiles, hunion, hdisjC, hcombs, hlen⟩
    have hr1 : 1 ≤ r1 := le_trans ha ha_le
    cases e with
    | square h =>
      cases h
      have hnot_cov : r1 ∉ coveredCells r1 w := by rw [mem_coveredCells_iff hr1]; omega
      have hnot_bi : r1 ∉ r2.biUnion id :=
        fun hmem ↦ hnot_cov (hunion ▸ Finset.mem_union_right _ hmem)
      have hcard_sq : #({r1} : Finset ℕ) ≠ t := by simp; omega
      have hstep := card_stepSquare w
      have hcov_step := coveredCells_stepSquare hr1 w
      rw [walkEval_cons_square, hr_eq]
      simp only [WeightedQuiver.pathCombs_cons, WeightedQuiver.pathLen_cons,
        cellWeightedMetatileQuiver_combs_square, cellWeightedMetatileQuiver_len_square]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [Finset.coe_insert]
        exact hdisj.insert fun I hI _ ↦
          Finset.disjoint_singleton_left.mpr fun hm ↦ hnot_bi (Finset.mem_biUnion.mpr ⟨I, hI, hm⟩)
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl | hI
        · exact isCombTile_singleton m t r1
        · exact htiles I hI
      · simp only [Finset.biUnion_insert, id_eq]
        rw [Finset.union_comm {r1}, ← Finset.union_assoc, hunion, Finset.union_comm _ {r1},
          ← Finset.insert_eq, hcov_step]
      · rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_singleton_right.mpr
          fun hm ↦ hnot_cov (hunion ▸ Finset.mem_union_left _ hm), hdisjC⟩
      · rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h hcard_sq), hcombs,
          add_zero]
    | comb hcan h =>
      cases h
      have hdisj_w : Disjoint (coveredCells r1 w) (unitComb m t r1) :=
        disjoint_coveredCells_unitComb hr1 hcan
      have hdisj_bi : Disjoint (r2.biUnion id) (unitComb m t r1) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          Finset.disjoint_left.mp hdisj_w (hunion ▸ Finset.mem_union_right _ hx1) hx2
      have hnot_mem : unitComb m t r1 ∉ r2 := fun hmem ↦ by
        rcases nonempty_unitComb (m := m) (t := t) (a := r1) (by omega) with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hdisj_bi (Finset.mem_biUnion.mpr ⟨_, hmem, hx⟩) hx
      have hcard_cb : #(unitComb m t r1) = t := card_unitComb hm t r1
      have hstep := card_stepComb hm (by omega) hcan
      have hcov_step := coveredCells_stepComb (by omega) hr1 w
      rw [walkEval_cons_comb, hr_eq]
      simp only [WeightedQuiver.pathCombs_cons, WeightedQuiver.pathLen_cons,
        cellWeightedMetatileQuiver_combs_comb, cellWeightedMetatileQuiver_len_comb]
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · rw [Finset.coe_insert]
        exact hdisj.insert fun I hI _ ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          Finset.disjoint_left.mp hdisj_bi (Finset.mem_biUnion.mpr ⟨I, hI, hx2⟩) hx1
      · intro I hI
        rcases Finset.mem_insert.mp hI with rfl | hI
        · exact isCombTile_unitComb m t r1
        · exact htiles I hI
      · simp only [Finset.biUnion_insert, id_eq]
        rw [Finset.union_comm (unitComb m t r1), ← Finset.union_assoc, hunion, hcov_step]
      · rw [Finset.biUnion_insert, Finset.disjoint_union_right]
        exact ⟨Finset.disjoint_left.mpr fun x hx1 hx2 ↦
          Finset.disjoint_left.mp hdisj_w (hunion ▸ Finset.mem_union_left _ hx1) hx2, hdisjC⟩
      · rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hcard_cb h),
          Finset.card_insert_of_notMem, hcombs]
        intro hmem; exact hnot_mem (Finset.mem_filter.mp hmem).1

theorem coveredCells_eq_Icc_imp {m t a N : ℕ} (ha : 1 ≤ a) {u : MetatileState m t}
    (h : coveredCells a u = Finset.Icc 1 N) : u = metatileZero m t := by
  have ha_gt : N < a := by
    by_contra hle
    have hmem : a ∈ coveredCells a u := h ▸ Finset.mem_Icc.mpr ⟨ha, Nat.le_of_not_lt hle⟩
    rw [mem_coveredCells_iff ha] at hmem; omega
  ext d; simp only [val_metatileZero, Finset.notMem_empty, iff_false]; intro hd
  have hd1 := (Finset.mem_Icc.mp (u.prop hd)).1
  have hmem : a + d ∈ Finset.Icc 1 N := by
    rw [← h, mem_coveredCells_iff ha]; exact Or.inr ⟨by omega, by simpa using hd⟩
  have := (Finset.mem_Icc.mp hmem).2; omega

theorem mem_biUnion_of_nonempty {m t a N : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a)
    {u : MetatileState m t} {parts : Finset (Finset ℕ)}
    (hne : parts.Nonempty) (htiles : ∀ I ∈ parts, IsCombTile m t I)
    (hunion : parts.biUnion id ∪ coveredCells a u = Finset.Icc 1 N)
    (hdisj : Disjoint (parts.biUnion id) (coveredCells a u)) :
    a ∈ parts.biUnion id := by
  have haN : a ≤ N := by
    by_contra hlt
    rcases hne with ⟨I, hI⟩
    have hIne : I.Nonempty := by
      rcases htiles I hI with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨b, Finset.mem_singleton_self b⟩
      · exact nonempty_unitComb ht
    rcases hIne with ⟨x, hx⟩
    have hx_bi : x ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨I, hI, hx⟩
    have hx_Icc := Finset.mem_Icc.mp (hunion ▸ Finset.mem_union_left _ hx_bi)
    exact Finset.disjoint_left.mp hdisj hx_bi
      ((mem_coveredCells_iff ha u).mpr (Or.inl ⟨hx_Icc.1, by omega⟩))
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_Icc.mpr ⟨ha, haN⟩) with ha_bi | ha_cov
  · exact ha_bi
  · rw [mem_coveredCells_iff ha] at ha_cov; omega

theorem tile_eq_of_mem_of_disjoint {m t a N : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a)
    {u : MetatileState m t} {parts : Finset (Finset ℕ)} {I : Finset ℕ}
    (hI : I ∈ parts) (haI : a ∈ I) (hTile : IsCombTile m t I)
    (hunion : parts.biUnion id ∪ coveredCells a u = Finset.Icc 1 N)
    (hdisj : Disjoint (parts.biUnion id) (coveredCells a u)) :
    I = {a} ∨ (I = unitComb m t a ∧ canPlaceComb m t u) := by
  have ha_le : ∀ x ∈ I, a ≤ x := fun x hx ↦ by
    have hx_bi : x ∈ parts.biUnion id := Finset.mem_biUnion.mpr ⟨I, hI, hx⟩
    have hx1 := (Finset.mem_Icc.mp (hunion ▸ Finset.mem_union_left _ hx_bi)).1
    by_contra hlt
    exact Finset.disjoint_left.mp hdisj hx_bi
      ((mem_coveredCells_iff ha u).mpr (Or.inl ⟨hx1, by omega⟩))
  rcases hTile with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [Finset.mem_singleton] at haI; subst haI; exact Or.inl rfl
  · obtain rfl : a = b :=
      le_antisymm (ha_le b (mem_unitComb_iff.mpr ⟨0, ht, by simp⟩)) (le_of_mem_unitComb haI)
    refine Or.inr ⟨rfl, ?_⟩; rw [canPlaceComb_iff]; intro q hq1 hqt hmem
    have hq_bi : a + q * m ∈ parts.biUnion id :=
      Finset.mem_biUnion.mpr ⟨_, hI, mem_unitComb_iff.mpr ⟨q, hqt, rfl⟩⟩
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      subst hm_eq; simp only [Nat.mul_zero] at hmem
      have := (Finset.mem_Icc.mp (u.prop hmem)).1; omega
    have hq_cov : a + q * m ∈ coveredCells a u := (mem_coveredCells_iff ha u).mpr
      (Or.inr ⟨by have := Nat.mul_pos hq1 hm_pos; omega, by simpa using hmem⟩)
    exact Finset.disjoint_left.mp hdisj hq_bi hq_cov

theorem erase_tile_step {m t a N : ℕ} {u u' : MetatileState m t}
    {parts : Finset (Finset ℕ)} {I₀ : Finset ℕ} (hI₀ : I₀ ∈ parts)
    (hdisj : (parts : Set (Finset ℕ)).PairwiseDisjoint id)
    (hunion : parts.biUnion id ∪ coveredCells a u = Finset.Icc 1 N)
    (hdisjC : Disjoint (parts.biUnion id) (coveredCells a u))
    {a' : ℕ} (hcov : coveredCells a' u' = coveredCells a u ∪ I₀) :
    (parts.erase I₀).biUnion id ∪ coveredCells a' u' = Finset.Icc 1 N ∧
      Disjoint ((parts.erase I₀).biUnion id) (coveredCells a' u') := by
  have hbi : I₀ ∪ (parts.erase I₀).biUnion id = parts.biUnion id := by
    change id I₀ ∪ (parts.erase I₀).biUnion id = parts.biUnion id
    rw [← Finset.biUnion_insert, Finset.insert_erase hI₀]
  have hdisj_er : Disjoint ((parts.erase I₀).biUnion id) I₀ := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_biUnion.mp hx1 with ⟨I, hI, hxI⟩
    rcases Finset.mem_erase.mp hI with ⟨hne, hIp⟩
    exact Finset.disjoint_left.mp (hdisj hIp hI₀ hne) hxI hx2
  refine ⟨?_, ?_⟩
  · rw [hcov]
    calc (parts.erase I₀).biUnion id ∪ (coveredCells a u ∪ I₀)
        = (I₀ ∪ (parts.erase I₀).biUnion id) ∪ coveredCells a u := by ac_rfl
      _ = Finset.Icc 1 N := by rw [hbi, hunion]
  · rw [hcov, Finset.disjoint_union_right]
    exact ⟨Disjoint.mono_left (Finset.biUnion_subset_biUnion_of_subset_left id
      (Finset.erase_subset I₀ parts)) hdisjC, hdisj_er⟩

/-- Reconstructs a walk to `metatileZero m t` from a pairwise disjoint collection of
admissible tiles covering the complement of `coveredCells a u` in `Finset.Icc 1 N`. -/
noncomputable def partsToWalk {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (N : ℕ)
    (a : ℕ) (u : MetatileState m t) (parts : Finset (Finset ℕ))
    (hdisj : (parts : Set (Finset ℕ)).PairwiseDisjoint id)
    (htiles : ∀ I ∈ parts, IsCombTile m t I) (ha : 1 ≤ a)
    (hunion : parts.biUnion id ∪ coveredCells a u = Finset.Icc 1 N)
    (hdisjC : Disjoint (parts.biUnion id) (coveredCells a u)) :
    Quiver.Path u (metatileZero m t) :=
  if hem : parts = ∅ then
    have hu : u = metatileZero m t := coveredCells_eq_Icc_imp (N := N) ha
      (by rw [hem, Finset.biUnion_empty, Finset.empty_union] at hunion; exact hunion)
    hu ▸ Quiver.Path.nil
  else
    have hne : parts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hem
    have ha_mem : a ∈ parts.biUnion id :=
      mem_biUnion_of_nonempty (by omega) ha hne htiles hunion hdisjC
    let I₀ := Exists.choose (Finset.mem_biUnion.mp ha_mem)
    have hI₀ : I₀ ∈ parts := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).1
    have haI₀ : a ∈ I₀ := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).2
    have _hcard : (parts.erase I₀).card < parts.card := Finset.card_erase_lt_of_mem hI₀
    have hdisj' : ((parts.erase I₀ : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id :=
      hdisj.subset (Finset.erase_subset I₀ parts)
    have htiles' : ∀ I ∈ parts.erase I₀, IsCombTile m t I :=
      fun I hI ↦ htiles I (Finset.erase_subset I₀ parts hI)
    if hsq : I₀ = {a} then
      let a' := a + leastUnoccupied u.val
      let u' := stepSquare m t u
      have ha' : 1 ≤ a' := by omega
      have hcov : coveredCells a' u' = coveredCells a u ∪ I₀ := by
        rw [hsq, Finset.union_comm, ← Finset.insert_eq]; exact coveredCells_stepSquare ha u
      have hrest := erase_tile_step hI₀ hdisj hunion hdisjC hcov
      Quiver.Hom.toPath (MetatileArc.square rfl) |>.comp
        (partsToWalk hm ht N a' u' (parts.erase I₀) hdisj' htiles' ha' hrest.1 hrest.2)
    else
      have hcomb : I₀ = unitComb m t a ∧ canPlaceComb m t u :=
        (tile_eq_of_mem_of_disjoint (by omega) ha hI₀ haI₀ (htiles I₀ hI₀)
          hunion hdisjC).resolve_left hsq
      let a' := a + leastUnoccupied (insert 0 u.val ∪ (Finset.range t).image (· * m))
      let u' := stepComb m t u
      have ha' : 1 ≤ a' := by omega
      have hcov : coveredCells a' u' = coveredCells a u ∪ I₀ := by
        rw [hcomb.1]; exact coveredCells_stepComb (by omega) ha u
      have hrest := erase_tile_step hI₀ hdisj hunion hdisjC hcov
      Quiver.Hom.toPath (MetatileArc.comb hcomb.2 rfl) |>.comp
        (partsToWalk hm ht N a' u' (parts.erase I₀) hdisj' htiles' ha' hrest.1 hrest.2)
termination_by parts.card

theorem walkEval_partsToWalk {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (N : ℕ)
    (a : ℕ) (u : MetatileState m t) (parts : Finset (Finset ℕ))
    (hdisj : (parts : Set (Finset ℕ)).PairwiseDisjoint id)
    (htiles : ∀ I ∈ parts, IsCombTile m t I) (ha : 1 ≤ a)
    (hunion : parts.biUnion id ∪ coveredCells a u = Finset.Icc 1 N)
    (hdisjC : Disjoint (parts.biUnion id) (coveredCells a u)) :
    (walkEval m t a
      (partsToWalk hm ht N a u parts hdisj htiles ha hunion hdisjC)).2 = parts := by
  induction hcard : parts.card using Nat.strong_induction_on generalizing a u parts with
  | ind n ih =>
    rw [partsToWalk.eq_def]
    split_ifs with hem
    · subst hem
      have hu : u = metatileZero m t := coveredCells_eq_Icc_imp (N := N) ha
        (by rw [Finset.biUnion_empty, Finset.empty_union] at hunion; exact hunion)
      subst hu; rfl
    · dsimp only
      split_ifs with hsq
      · rw [walkEval_toPath_square_comp]
        set ha_mem := mem_biUnion_of_nonempty (by omega) ha
          (Finset.nonempty_iff_ne_empty.mpr hem) htiles hunion hdisjC
        set I₀ := Exists.choose (Finset.mem_biUnion.mp ha_mem)
        have hI₀ : I₀ ∈ parts := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).1
        have hlt : (parts.erase I₀).card < n := hcard ▸ Finset.card_erase_lt_of_mem hI₀
        rw [ih _ hlt _ _ (parts.erase I₀) _ _ _ _ _ rfl, ← hsq, Finset.insert_erase hI₀]
      · rw [walkEval_toPath_comb_comp]
        set ha_mem := mem_biUnion_of_nonempty (by omega) ha
          (Finset.nonempty_iff_ne_empty.mpr hem) htiles hunion hdisjC
        set I₀ := Exists.choose (Finset.mem_biUnion.mp ha_mem)
        have hI₀ : I₀ ∈ parts := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).1
        have haI₀ : a ∈ I₀ := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).2
        have hlt : (parts.erase I₀).card < n := hcard ▸ Finset.card_erase_lt_of_mem hI₀
        have hcomb : I₀ = unitComb m t a ∧ canPlaceComb m t u :=
          (tile_eq_of_mem_of_disjoint (by omega) ha hI₀ haI₀ (htiles I₀ hI₀)
            hunion hdisjC).resolve_left hsq
        rw [ih _ hlt _ _ (parts.erase I₀) _ _ _ _ _ rfl, ← hcomb.1, Finset.insert_erase hI₀]

private lemma mem_tile_unique {parts : Finset (Finset ℕ)}
    (hdisj : (parts : Set (Finset ℕ)).PairwiseDisjoint id)
    {I₀ I₁ : Finset ℕ} (h₀ : I₀ ∈ parts) (h₁ : I₁ ∈ parts) {a : ℕ} (ha₀ : a ∈ I₀) (ha₁ : a ∈ I₁) :
    I₀ = I₁ := by
  by_contra hne; exact Finset.disjoint_left.mp (hdisj h₀ h₁ hne) ha₀ ha₁

theorem partsToWalk_congr {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) {N₁ N₂ a : ℕ}
    (hN : N₁ = N₂) {u : MetatileState m t} {p₁ p₂ : Finset (Finset ℕ)} (hp : p₁ = p₂)
    (hd₁ : (p₁ : Set (Finset ℕ)).PairwiseDisjoint id)
    (hd₂ : (p₂ : Set (Finset ℕ)).PairwiseDisjoint id)
    (ht₁ : ∀ I ∈ p₁, IsCombTile m t I) (ht₂ : ∀ I ∈ p₂, IsCombTile m t I)
    (ha₁ : 1 ≤ a) (ha₂ : 1 ≤ a)
    (hu₁ : p₁.biUnion id ∪ coveredCells a u = Finset.Icc 1 N₁)
    (hu₂ : p₂.biUnion id ∪ coveredCells a u = Finset.Icc 1 N₂)
    (hc₁ : Disjoint (p₁.biUnion id) (coveredCells a u))
    (hc₂ : Disjoint (p₂.biUnion id) (coveredCells a u)) :
    partsToWalk hm ht N₁ a u p₁ hd₁ ht₁ ha₁ hu₁ hc₁ =
      partsToWalk hm ht N₂ a u p₂ hd₂ ht₂ ha₂ hu₂ hc₂ := by
  subst hN hp; rfl

theorem partsToWalk_walkEval {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    {u : MetatileState m t} (a : ℕ) (ha : 1 ≤ a) (p : Quiver.Path u (metatileZero m t))
    (hdisj : ((walkEval m t a p).2 : Set (Finset ℕ)).PairwiseDisjoint id)
    (htiles : ∀ I ∈ (walkEval m t a p).2, IsCombTile m t I)
    (hunion : (walkEval m t a p).2.biUnion id ∪ coveredCells a u =
      Finset.Icc 1 ((walkEval m t a p).1 - 1))
    (hdisjC : Disjoint ((walkEval m t a p).2.biUnion id) (coveredCells a u)) :
    partsToWalk hm ht ((walkEval m t a p).1 - 1) a u (walkEval m t a p).2
      hdisj htiles ha hunion hdisjC = p := by
  induction hlen : p.length using Nat.strong_induction_on generalizing u a p with
  | ind n ih =>
    cases n with
    | zero =>
      obtain rfl := Quiver.Path.eq_of_length_zero p hlen
      obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
      rw [partsToWalk.eq_def]; split_ifs with hem
      · rfl
      · exact absurd (congrArg Prod.snd (walkEval_nil m t a (metatileZero m t))) hem
    | succ k =>
      obtain ⟨w, e, q, hq, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hlen
      rw [partsToWalk.eq_def]
      cases e with
      | square h =>
        cases h
        have heval := walkEval_toPath_square_comp a (rfl : stepSquare m t u = _) q
        have hem_ne : (walkEval m t a ((Quiver.Hom.toPath
            (MetatileArc.square (rfl : stepSquare m t u = _))).comp q)).2 ≠ ∅ := by
          rw [heval]; exact Finset.insert_ne_empty _ _
        split_ifs with hem
        · exact absurd hem hem_ne
        · dsimp only
          set a' := a + leastUnoccupied u.val; have ha' : 1 ≤ a' := by omega
          set ha_mem := mem_biUnion_of_nonempty (by omega) ha
            (Finset.nonempty_iff_ne_empty.mpr hem_ne) htiles hunion hdisjC
          set I₀ := Exists.choose (Finset.mem_biUnion.mp ha_mem)
          have hI₀ : I₀ ∈ _ := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).1
          have hI₀_eq : I₀ = {a} := mem_tile_unique hdisj hI₀
            (heval ▸ Finset.mem_insert_self _ _)
            (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).2 (Finset.mem_singleton_self a)
          split_ifs with hsq
          · have hcov : coveredCells a' (stepSquare m t u) = coveredCells a u ∪ I₀ := by
              rw [hI₀_eq, Finset.union_comm, ← Finset.insert_eq]; exact coveredCells_stepSquare ha u
            have hrest := erase_tile_step hI₀ hdisj hunion hdisjC hcov
            have hspec := walkEval_spec hm ht ha' q
            have hnot_sing : ({a} : Finset ℕ) ∉ (walkEval m t a' q).2 := fun hmem ↦
              Finset.disjoint_left.mp hspec.2.2.2.2.1
                (coveredCells_stepSquare ha u ▸ Finset.mem_insert_self a _)
                (Finset.mem_biUnion.mpr ⟨{a}, hmem, Finset.mem_singleton_self a⟩)
            have herase : (walkEval m t a ((Quiver.Hom.toPath
                (MetatileArc.square (rfl : stepSquare m t u = _))).comp q)).2.erase I₀ =
                (walkEval m t a' q).2 := by rw [hI₀_eq, heval, Finset.erase_insert hnot_sing]
            have hfst : (walkEval m t a ((Quiver.Hom.toPath
                (MetatileArc.square (rfl : stepSquare m t u = _))).comp q)).1 - 1 =
                (walkEval m t a' q).1 - 1 := by rw [heval]
            have hunion' : (walkEval m t a' q).2.biUnion id ∪ coveredCells a' (stepSquare m t u) =
                Finset.Icc 1 ((walkEval m t a' q).1 - 1) := by
              have hu' := hspec.2.2.2.1
              rwa [Finset.union_comm, coveredCells_zero (le_trans ha' hspec.1)] at hu'
            refine congrArg ((Quiver.Hom.toPath (V := MetatileState m t)
              (MetatileArc.square (rfl : stepSquare m t u = _))).comp) ?_
            exact (partsToWalk_congr hm ht hfst (p₁ := _) (p₂ := (walkEval m t a' q).2) herase
              (hdisj.subset (Finset.erase_subset I₀ _)) hspec.2.1
              (fun I hI ↦ htiles I (Finset.erase_subset I₀ _ hI)) hspec.2.2.1
              ha' ha' hrest.1 hunion' hrest.2 hspec.2.2.2.2.1.symm).trans
              (ih k (Nat.lt_succ_self k) a' ha' q hspec.2.1 hspec.2.2.1
                hunion' hspec.2.2.2.2.1.symm hq)
          · exact absurd hI₀_eq hsq
      | comb hcan h =>
        cases h
        have heval := walkEval_toPath_comb_comp a hcan (rfl : stepComb m t u = _) q
        have hem_ne : (walkEval m t a ((Quiver.Hom.toPath
            (MetatileArc.comb hcan (rfl : stepComb m t u = _))).comp q)).2 ≠ ∅ := by
          rw [heval]; exact Finset.insert_ne_empty _ _
        split_ifs with hem
        · exact absurd hem hem_ne
        · dsimp only
          set a' := a + leastUnoccupied (insert 0 u.val ∪ (Finset.range t).image (· * m))
          have ha' : 1 ≤ a' := by omega
          set ha_mem := mem_biUnion_of_nonempty (by omega) ha
            (Finset.nonempty_iff_ne_empty.mpr hem_ne) htiles hunion hdisjC
          set I₀ := Exists.choose (Finset.mem_biUnion.mp ha_mem)
          have hI₀ : I₀ ∈ _ := (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).1
          have hI₀_eq : I₀ = unitComb m t a := mem_tile_unique hdisj hI₀
            (heval ▸ Finset.mem_insert_self _ _)
            (Exists.choose_spec (Finset.mem_biUnion.mp ha_mem)).2
            (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩)
          have hnot_sq : I₀ ≠ {a} := fun hsq ↦ by
            have hc1 : #I₀ = t := hI₀_eq ▸ card_unitComb hm t a
            have hc2 : #I₀ = 1 := hsq ▸ Finset.card_singleton a
            omega
          split_ifs with hsq
          · exact absurd hsq hnot_sq
          · have hcov : coveredCells a' (stepComb m t u) = coveredCells a u ∪ I₀ := by
              rw [hI₀_eq]; exact coveredCells_stepComb (by omega) ha u
            have hrest := erase_tile_step hI₀ hdisj hunion hdisjC hcov
            have hspec := walkEval_spec hm ht ha' q
            have hnot_cb : unitComb m t a ∉ (walkEval m t a' q).2 := fun hmem ↦
              Finset.disjoint_left.mp hspec.2.2.2.2.1
                (coveredCells_stepComb (by omega) ha u ▸
                  Finset.mem_union_right _ (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))
                (Finset.mem_biUnion.mpr
                  ⟨unitComb m t a, hmem,
                    show a ∈ id (unitComb m t a) from mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩⟩)
            have herase : (walkEval m t a ((Quiver.Hom.toPath
                (MetatileArc.comb hcan (rfl : stepComb m t u = _))).comp q)).2.erase I₀ =
                (walkEval m t a' q).2 := by rw [hI₀_eq, heval, Finset.erase_insert hnot_cb]
            have hfst : (walkEval m t a ((Quiver.Hom.toPath
                (MetatileArc.comb hcan (rfl : stepComb m t u = _))).comp q)).1 - 1 =
                (walkEval m t a' q).1 - 1 := by rw [heval]
            have hunion' : (walkEval m t a' q).2.biUnion id ∪ coveredCells a' (stepComb m t u) =
                Finset.Icc 1 ((walkEval m t a' q).1 - 1) := by
              have hu' := hspec.2.2.2.1
              rwa [Finset.union_comm, coveredCells_zero (le_trans ha' hspec.1)] at hu'
            refine congrArg ((Quiver.Hom.toPath (V := MetatileState m t)
              (MetatileArc.comb hcan (rfl : stepComb m t u = _))).comp) ?_
            exact (partsToWalk_congr hm ht hfst (p₁ := _) (p₂ := (walkEval m t a' q).2) herase
              (hdisj.subset (Finset.erase_subset I₀ _)) hspec.2.1
              (fun I hI ↦ htiles I (Finset.erase_subset I₀ _ hI)) hspec.2.2.1
              ha' ha' hrest.1 hunion' hrest.2 hspec.2.2.2.2.1.symm).trans
              (ih k (Nat.lt_succ_self k) a' ha' q hspec.2.1 hspec.2.2.1
                hunion' hspec.2.2.2.2.1.symm hq)

/-- Fundamental bijection between closed walks at `metatileZero m t` of cell length `N` and
`k` combs and `(1, m - 1; t)`-comb tilings of `Finset.Icc 1 N` with `k` combs. -/
noncomputable def closedWalkEquivBoardCombTilings {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (N k : ℕ) :
    { p : Quiver.Path (metatileZero m t) (metatileZero m t) //
      (cellWeightedMetatileQuiver m t (by omega)).pathLen p = N ∧
        (cellWeightedMetatileQuiver m t (by omega)).pathCombs p = k } ≃
      { P : Finpartition (Finset.Icc 1 N) // IsCombTiling m t N P ∧ combCount t P = k } where
  toFun := fun ⟨p, _, hpK⟩ ↦
    have hspec := walkEval_spec hm ht (le_rfl : 1 ≤ 1) p
    have ha_eq : (walkEval m t 1 p).1 - 1 = N := by
      have hlen := hspec.2.2.2.2.2.2
      simp only [val_metatileZero, Finset.card_empty, add_zero, zero_add] at hlen; omega
    have hunion : (walkEval m t 1 p).2.biUnion id = Finset.Icc 1 N := by
      have hu := hspec.2.2.2.1
      rw [coveredCells_zero le_rfl, Finset.Icc_eq_empty (by omega), Finset.empty_union,
        coveredCells_zero hspec.1, ha_eq] at hu; exact hu
    have hbot : ∅ ∉ (walkEval m t 1 p).2 := fun hem ↦ by
      rcases hspec.2.2.1 ∅ hem with ⟨b, hb⟩ | ⟨b, hb⟩
      · exact Finset.singleton_ne_empty b hb.symm
      · exact (nonempty_unitComb (by omega)).ne_empty hb.symm
    ⟨{ parts := (walkEval m t 1 p).2
       supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hspec.2.1
       sup_parts := (Finset.sup_eq_biUnion _ id).trans hunion
       bot_notMem := hbot },
      ⟨hspec.2.2.1, hpK ▸ hspec.2.2.2.2.2.1⟩⟩
  invFun := fun ⟨P, hPt, hPk⟩ ↦
    have hdisj := Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep
    have hcov0 : coveredCells 1 (metatileZero m t) = ∅ := by
      rw [coveredCells_zero le_rfl, Finset.Icc_eq_empty (by omega)]
    have hunion : P.parts.biUnion id ∪ coveredCells 1 (metatileZero m t) = Finset.Icc 1 N := by
      rw [hcov0, Finset.union_empty, ← Finset.sup_eq_biUnion P.parts id, P.sup_parts]
    have hdisjC : Disjoint (P.parts.biUnion id) (coveredCells 1 (metatileZero m t)) := by
      rw [hcov0]; exact Finset.disjoint_empty_right _
    let p := partsToWalk hm ht N 1 (metatileZero m t) P.parts hdisj hPt le_rfl hunion hdisjC
    have hparts : (walkEval m t 1 p).2 = P.parts :=
      walkEval_partsToWalk hm ht N 1 (metatileZero m t) P.parts hdisj hPt le_rfl hunion hdisjC
    have hspec := walkEval_spec hm ht (le_rfl : 1 ≤ 1) p
    have ha_eq : (walkEval m t 1 p).1 - 1 = N := by
      have hu := hspec.2.2.2.1
      rw [hcov0, Finset.empty_union, coveredCells_zero hspec.1, hparts,
        ← Finset.sup_eq_biUnion P.parts id, P.sup_parts] at hu
      by_cases hN : 1 ≤ N
      · have hle1 := (Finset.mem_Icc.mp (hu ▸ Finset.mem_Icc.mpr ⟨hN, le_rfl⟩)).2
        have hle2 := (Finset.mem_Icc.mp (hu.symm ▸ Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).2
        omega
      · have hN0 : N = 0 := by omega
        subst hN0; rw [Finset.Icc_eq_empty (by omega), eq_comm, Finset.Icc_eq_empty_iff] at hu
        omega
    have hpL : (cellWeightedMetatileQuiver m t (by omega)).pathLen p = N := by
      have hlen := hspec.2.2.2.2.2.2
      simp only [val_metatileZero, Finset.card_empty, add_zero, zero_add] at hlen; omega
    have hpK : (cellWeightedMetatileQuiver m t (by omega)).pathCombs p = k := by
      rw [← hspec.2.2.2.2.2.1, hparts, ← combCount_def, hPk]
    ⟨p, hpL, hpK⟩
  left_inv := fun ⟨p, _, _⟩ ↦ by
    apply Subtype.ext; dsimp only
    have hspec := walkEval_spec hm ht (le_rfl : 1 ≤ 1) p
    have ha_eq : (walkEval m t 1 p).1 - 1 = N := by
      have hlen := hspec.2.2.2.2.2.2
      simp only [val_metatileZero, Finset.card_empty, add_zero, zero_add] at hlen; omega
    have hunion1 : (walkEval m t 1 p).2.biUnion id ∪ coveredCells 1 (metatileZero m t) =
        Finset.Icc 1 ((walkEval m t 1 p).1 - 1) := by
      simpa [coveredCells_zero hspec.1] using hspec.2.2.2.1
    have hunion2 : (walkEval m t 1 p).2.biUnion id ∪ coveredCells 1 (metatileZero m t) =
        Finset.Icc 1 N := by rw [ha_eq] at hunion1; exact hunion1
    exact (partsToWalk_congr hm ht ha_eq.symm (p₁ := (walkEval m t 1 p).2)
      (p₂ := (walkEval m t 1 p).2) rfl hspec.2.1 hspec.2.1 hspec.2.2.1 hspec.2.2.1 le_rfl le_rfl
      hunion2 hunion1 hspec.2.2.2.2.1.symm hspec.2.2.2.2.1.symm).trans
      (partsToWalk_walkEval hm ht 1 le_rfl p hspec.2.1 hspec.2.2.1 hunion1 hspec.2.2.2.2.1.symm)
  right_inv := fun ⟨P, hPt, _⟩ ↦ by
    apply Subtype.ext; apply Finpartition.ext; dsimp only
    have hcov0 : coveredCells 1 (metatileZero m t) = ∅ := by
      rw [coveredCells_zero le_rfl, Finset.Icc_eq_empty (by omega)]
    have hunion : P.parts.biUnion id ∪ coveredCells 1 (metatileZero m t) = Finset.Icc 1 N := by
      rw [hcov0, Finset.union_empty, ← Finset.sup_eq_biUnion P.parts id, P.sup_parts]
    have hdisjC : Disjoint (P.parts.biUnion id) (coveredCells 1 (metatileZero m t)) := by
      rw [hcov0]; exact Finset.disjoint_empty_right _
    exact walkEval_partsToWalk hm ht N 1 (metatileZero m t) P.parts
      (Finset.supIndep_iff_pairwiseDisjoint.mp P.supIndep) hPt le_rfl hunion hdisjC

private lemma card_closedWalks_eq_boardCombTilings {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    (n k : ℕ) :
    ((boundedPathsFinset (metatileZero m t) n (metatileZero m t)).filter fun p ↦
      (cellWeightedMetatileQuiver m t (by omega)).pathLen p = n ∧
        (cellWeightedMetatileQuiver m t (by omega)).pathCombs p = k).card =
      #(boardCombTilings m t n k) := by
  refine Finset.card_bij
    (fun p hp ↦ (closedWalkEquivBoardCombTilings hm ht n k ⟨p, (Finset.mem_filter.mp hp).2⟩).1)
    (fun p hp ↦ mem_boardCombTilings_iff.mpr
      (closedWalkEquivBoardCombTilings hm ht n k ⟨p, (Finset.mem_filter.mp hp).2⟩).2)
    (fun p₁ hp₁ p₂ hp₂ hEq ↦ congrArg Subtype.val
      ((closedWalkEquivBoardCombTilings hm ht n k).injective (Subtype.ext hEq)))
    (fun P hP ↦ ?_)
  obtain ⟨⟨p, hp⟩, hpEq⟩ := (closedWalkEquivBoardCombTilings hm ht n k).surjective
    ⟨P, mem_boardCombTilings_iff.mp hP⟩
  exact ⟨p, Finset.mem_filter.mpr ⟨mem_boundedPathsFinset_iff.mpr
    (le_trans ((cellWeightedMetatileQuiver m t (by omega)).length_le_pathLen p) hp.1.le), hp⟩,
    congrArg Subtype.val hpEq⟩

/-- Closed walks in the cell-weighted metatile digraph count $\binom{n}{k}_{m,t}$ (`ch m t n k`). -/
theorem walkCombsCountZ_cellWeighted_eq_ch {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n k : ℤ) :
    walkCombsCountZ (cellWeightedMetatileQuiver m t (by omega)) (metatileZero m t) n k =
      ch m t n k := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn; lift k to ℕ using hk
      rw [walkCombsCountZ_ofNat, ch_ofNat, card_closedWalks_eq_boardCombTilings hm ht n k]
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      rw [walkCombsCountZ_of_neg_right _ _ n hklt, ch_of_neg_right m t n hklt]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCombsCountZ_of_neg_left _ _ hnlt k, ch_of_neg_left m t hnlt k]

/-- Closed walks in the tile-weighted metatile digraph count $\langle n \mid k \rangle_{m,t}$
(`chb m t n k`). -/
theorem walkCombsCountZ_tileWeighted_eq_chb {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n k : ℤ) :
    walkCombsCountZ (tileWeightedMetatileQuiver m t) (metatileZero m t) n k =
      chb m t n k := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn; lift k to ℕ using hk
      by_cases hkn : k ≤ n
      · rw [walkCombsCountZ_ofNat, chb_ofNat, ite_eq_left_iff.mpr (fun h ↦ absurd hkn h),
          ← card_closedWalks_eq_boardCombTilings hm ht (n + (t - 1) * k) k]
        refine Finset.card_bij (fun p _ ↦ p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ h) (fun p hp ↦ ?_)
        · rcases Finset.mem_filter.mp hp with ⟨_, hpL, hpK⟩
          have hlen : (cellWeightedMetatileQuiver m t (by omega)).pathLen p = n + (t - 1) * k := by
            rw [pathLen_cellWeighted_eq_tileWeighted_add, hpL, hpK]
          have hcombs : (cellWeightedMetatileQuiver m t (by omega)).pathCombs p = k := by
            rw [← pathCombs_tileWeighted_eq_cellWeighted, hpK]
          exact Finset.mem_filter.mpr ⟨mem_boundedPathsFinset_iff.mpr
            (le_trans ((cellWeightedMetatileQuiver m t (by omega)).length_le_pathLen p) hlen.le),
            hlen, hcombs⟩
        · rcases Finset.mem_filter.mp hp with ⟨_, hpL, hpK⟩
          have hcombs : (tileWeightedMetatileQuiver m t).pathCombs p = k := by
            rw [pathCombs_tileWeighted_eq_cellWeighted (by omega), hpK]
          have hlen : (tileWeightedMetatileQuiver m t).pathLen p = n := by
            have h := pathLen_cellWeighted_eq_tileWeighted_add (m := m) (by omega) p
            rw [hcombs, hpL] at h; omega
          exact ⟨p, Finset.mem_filter.mpr ⟨mem_boundedPathsFinset_iff.mpr
            (le_trans ((tileWeightedMetatileQuiver m t).length_le_pathLen p) hlen.le),
            hlen, hcombs⟩, rfl⟩
      · rw [chb_of_lt m t (by omega), walkCombsCountZ_ofNat, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro p _ ⟨hpL, hpK⟩; have := (tileWeightedMetatileQuiver m t).pathCombs_le_pathLen p; omega
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      rw [walkCombsCountZ_of_neg_right _ _ n hklt, chb_of_neg_right m t n hklt]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCombsCountZ_of_neg_left _ _ hnlt k, chb_of_neg_left m t hnlt k]

private lemma walkCountZ_eq_sum_walkCombsCountZ {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n B : ℕ)
    (hB : ∀ p : Quiver.Path v₀ v₀, G.pathLen p = n → G.pathCombs p ≤ B) :
    walkCountZ G v₀ n = ∑ k ∈ Finset.range (B + 1), walkCombsCountZ G v₀ n k := by
  rw [walkCountZ_ofNat]
  let S := (boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p = n
  change S.card = _
  have hpart : S = (Finset.range (B + 1)).biUnion fun k ↦ S.filter fun p ↦ G.pathCombs p = k := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, S]
    refine ⟨fun ⟨hpB, hpL⟩ ↦ ⟨G.pathCombs p, by have := hB p hpL; omega, ⟨hpB, hpL⟩, rfl⟩,
      fun ⟨_, _, hpS, _⟩ ↦ hpS⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [walkCombsCountZ_ofNat]; congr 1; ext p; simp only [Finset.mem_filter, S]; tauto
  · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂; exact hne (hp₁.2.symm.trans hp₂.2)

/-- Total closed walks of length `n` in the tile-weighted metatile digraph equal the row sum
$\sum_k \langle n \mid k \rangle_{m,t}$ (`rowSum m t n`). -/
theorem walkCountZ_tileWeighted_eq_rowSum {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n : ℤ) :
    walkCountZ (tileWeightedMetatileQuiver m t) (metatileZero m t) n = rowSum m t n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [walkCountZ_eq_sum_walkCombsCountZ _ _ n n
      (fun p hpL ↦ hpL ▸ (tileWeightedMetatileQuiver m t).pathCombs_le_pathLen p), rowSum_ofNat]
    exact Finset.sum_congr rfl fun k _ ↦ walkCombsCountZ_tileWeighted_eq_chb hm ht n k
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCountZ_of_neg _ _ hnlt, rowSum_of_neg m t hnlt]

/-- Total closed walks of weight `n` in the cell-weighted metatile digraph equal the
$(1, t - 1)$-antidiagonal sum `antidiagSum m t (t - 1) n`. -/
theorem walkCountZ_cellWeighted_eq_antidiagSum {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n : ℤ) :
    walkCountZ (cellWeightedMetatileQuiver m t (by omega)) (metatileZero m t) n =
      antidiagSum m t (t - 1) n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [walkCountZ_eq_sum_walkCombsCountZ _ _ n (n / t) (fun p hpL ↦ by
      have hmul := mul_pathCombs_le_pathLen_cellWeighted (m := m) (by omega) p
      rw [hpL, Nat.mul_comm] at hmul
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul), antidiagSum_eq_sum_ch hm ht n]
    exact Finset.sum_congr rfl fun k _ ↦ walkCombsCountZ_cellWeighted_eq_ch hm ht n k
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCountZ_of_neg _ _ hnlt, antidiagSum_of_neg m t (t - 1) hnlt]

end Papers.arxiv_2209_01377
