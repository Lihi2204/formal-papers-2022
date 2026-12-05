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

public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.MetatileDigraph
public import Papers.arxiv_2209_01377.CommonNodeDigraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Metatile Classifications and Common-Node Recurrences for `(2, 3)` and `(2, 4)`

Section 5 metatile classifications (`m = 1`, `(m, t) = (2, 3)`) and Section 6 common-node
digraph instantiations and recurrences (`(2, 3)`, `(2, 4)`) from Michael A. Allen,
*On a Two-Parameter Family of Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.metatileOneSquare`, `metatileOneComb`, `firstReturnEquivFinTwo_one`,
  `metatileOne_weights`: `m = 1` metatiles `{S, C}`.
- `Papers.arxiv_2209_01377.S23`, `S23_closed`, `firstReturnEquivMetatiles23`,
  `hasCommonNode23`, `chb_rec_2_3`, `rowSum_rec_2_3`, `rowSum_2_3_eq_two_counterexample`,
  `antidiagSum_rec_2_3`: `(2, 3)` classification and recurrences.
- `Papers.arxiv_2209_01377.S24`, `S24_closed`, `hasCommonNode24`, `chb_rec_2_4`,
  `rowSum_rec_2_4`, `antidiagSum_rec_2_4`: `(2, 4)` digraph, common node, and recurrences.

## Source correspondence & errata

- `GenFibPwrTri_00.tex` §5 (`\label{s:meta}`, lines 568–581) and §6 (`\label{s:idn}`, lines
  879–1021: `\ref{I:rr23}`, `\ref{I:B23}`, `\ref{I:A23}`, `\ref{I:rr24}`, `\ref{I:B24}`,
  `\ref{I:A24}`).
- Erratum at `\ref{I:B23}` (line 915): printed `-\delta_{n,2}` yields `1` at `n = 2` whereas
  `B_2 = 2` (OEIS A011782). Disproved in `rowSum_2_3_eq_two_counterexample`.
-/

public section

namespace Papers.arxiv_2209_01377

open Finset

private local instance instFintypeHomSubVertex {V : Type*} [Quiver V]
    [∀ u v : V, Fintype (u ⟶ v)] (S : Finset V) (u v : SubVertex S) : Fintype (u ⟶ v) :=
  inferInstanceAs (Fintype (u.val ⟶ v.val))

private local instance instDecidableEqHomSubVertex {V : Type*} [Quiver V]
    [∀ u v : V, DecidableEq (u ⟶ v)] (S : Finset V) (u v : SubVertex S) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (u.val ⟶ v.val))

/-! ### Private Path-Splitting Helpers -/

private lemma vertices_toPath_comp_tail_dropLast {V : Type*} [Quiver V] {a b c : V}
    (e : a ⟶ b) (q : Quiver.Path b c) :
    (e.toPath.comp q).vertices.tail.dropLast = q.vertices.dropLast := by
  rw [vertices_toPath_comp, List.tail_cons]

private lemma vertices_toPath_comp_dropLast {V : Type*} [Quiver V] {a b c : V}
    (e : a ⟶ b) (q : Quiver.Path b c) :
    (e.toPath.comp q).vertices.dropLast = a :: q.vertices.dropLast := by
  rw [vertices_toPath_comp, List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil q)]

private lemma notMem_of_notMem_toPath_comp {V : Type*} [Quiver V] {a b c x : V}
    (e : a ⟶ b) (q : Quiver.Path b c) (hx : x ∉ (e.toPath.comp q).vertices) :
    x ≠ a ∧ x ≠ b ∧ x ∉ q.vertices := by
  rw [vertices_toPath_comp, List.mem_cons, not_or] at hx
  exact ⟨hx.1, fun h ↦ hx.2 (h ▸ Quiver.Path.start_mem_vertices q), hx.2⟩

private lemma notMem_tail_of_toPath_comp {V : Type*} [Quiver V] {a b c x : V}
    (e : a ⟶ b) (q : Quiver.Path b c) (hx : x ∉ (e.toPath.comp q).vertices.tail) :
    x ≠ b ∧ x ∉ q.vertices := by
  rw [vertices_toPath_comp, List.tail_cons] at hx
  exact ⟨fun h ↦ hx (h ▸ Quiver.Path.start_mem_vertices q), hx⟩

private lemma sub_sq {m t : ℕ} {S : Finset (MetatileState m t)} {u w : SubVertex S}
    (h : stepSquare m t u.val = w.val) (v : SubVertex S) (hv : stepSquare m t u.val = v.val) :
    w = v := SubVertex.ext (h.symm.trans hv)

private lemma sub_cb {m t : ℕ} {S : Finset (MetatileState m t)} {u w : SubVertex S}
    (h : stepComb m t u.val = w.val) (v : SubVertex S) (hv : stepComb m t u.val = v.val) :
    w = v := SubVertex.ext (h.symm.trans hv)

private lemma sub_path_eq_square_of_ne {m t : ℕ} {S : Finset (MetatileState m t)}
    {u v : SubVertex S} (bad : SubVertex S) (hne : u ≠ v) (q : Quiver.Path u v)
    (hbad : bad ∉ q.vertices.tail) (hv : v ∉ q.vertices.dropLast)
    (hs : stepSquare m t u.val = v.val) (hc : stepComb m t u.val = bad.val) :
    q = Quiver.Hom.toPath (MetatileArc.square hs : u ⟶ v) := by
  obtain ⟨w, e, q', hq⟩ := exists_firstEdge_of_ne hne q
  have hbad' := notMem_tail_of_toPath_comp e q' (hq ▸ hbad)
  rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at hv
  cases e with
  | square h => obtain rfl := sub_sq h v hs; obtain rfl := eq_nil_of_notMem_dropLast q' hv.2
                rw [hq, Quiver.Path.comp_nil]
  | comb _ h => obtain rfl := sub_cb h bad hc; exact absurd rfl hbad'.1

private lemma sub_path_eq_comb_of_ne {m t : ℕ} {S : Finset (MetatileState m t)}
    {u v : SubVertex S} (bad : SubVertex S) (hne : u ≠ v) (q : Quiver.Path u v)
    (hbad : bad ∉ q.vertices.tail) (hv : v ∉ q.vertices.dropLast)
    (hs : stepSquare m t u.val = bad.val) (hc : stepComb m t u.val = v.val)
    (hcan : canPlaceComb m t u.val) :
    q = Quiver.Hom.toPath (MetatileArc.comb hcan hc : u ⟶ v) := by
  obtain ⟨w, e, q', hq⟩ := exists_firstEdge_of_ne hne q
  have hbad' := notMem_tail_of_toPath_comp e q' (hq ▸ hbad)
  rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at hv
  cases e with
  | square h => obtain rfl := sub_sq h bad hs; exact absurd rfl hbad'.1
  | comb _ h => obtain rfl := sub_cb h v hc; obtain rfl := eq_nil_of_notMem_dropLast q' hv.2
                rw [hq, Quiver.Path.comp_nil]

/-! ### Section 5: `m = 1` Metatile Classification -/

/-- Placing a square `S` from `metatileZero 1 t` returns immediately to `metatileZero 1 t`. -/
theorem stepSquare_one_zero (t : ℕ) : stepSquare 1 t (metatileZero 1 t) = metatileZero 1 t := by
  ext y; simp [stepSquare_def, mem_shiftAbove_iff, val_metatileZero]

/-- A `(1, 0; t)`-comb can always be placed at `metatileZero 1 t`. -/
theorem canPlaceComb_one_zero (t : ℕ) : canPlaceComb 1 t (metatileZero 1 t) := by
  rw [canPlaceComb_iff]; intro q _ _ h; simp [val_metatileZero] at h

/-- Placing a `(1, 0; t)`-comb `C` from `metatileZero 1 t` returns immediately to
`metatileZero 1 t`. -/
theorem stepComb_one_zero (t : ℕ) : stepComb 1 t (metatileZero 1 t) = metatileZero 1 t := by
  set O := insert 0 (metatileZero 1 t).val ∪ (Finset.range t).image (· * 1)
  have hO : ∀ x, x ∈ O ↔ x = 0 ∨ x < t := fun x ↦ by simp [O, val_metatileZero]
  have hδ : leastUnoccupied O = max 1 t := by
    rw [leastUnoccupied_eq_iff]
    refine ⟨le_max_left 1 t, fun h ↦ ?_, fun x hx1 hx ↦ (hO x).mpr (Or.inr (by omega))⟩
    rcases (hO _).mp h with h0 | hlt <;> omega
  ext y; rw [stepComb_def, mem_shiftAbove_iff, val_metatileZero]
  simp only [Finset.notMem_empty, iff_false, not_and]; intro hy1 hyO
  have hy' : y + leastUnoccupied O ∈ O := hyO; rw [hδ] at hy'
  rcases (hO _).mp hy' with h0 | hlt <;> omega

/-- The free-square metatile `S` when `m = 1`. -/
@[expose] def metatileOneSquare (t : ℕ) : FirstReturnCycle (metatileZero 1 t) :=
  ⟨Quiver.Hom.toPath (MetatileArc.square (stepSquare_one_zero t)), by simp, by simp⟩
/-- The `t`-omino (comb) metatile `C` when `m = 1`. -/
@[expose] def metatileOneComb (t : ℕ) : FirstReturnCycle (metatileZero 1 t) :=
  ⟨Quiver.Hom.toPath (MetatileArc.comb (canPlaceComb_one_zero t) (stepComb_one_zero t)),
    by simp, by simp⟩

private lemma firstReturn_one_eq_square_or_comb {t : ℕ}
    (c : FirstReturnCycle (metatileZero 1 t)) :
    c = metatileOneSquare t ∨ c = metatileOneComb t := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos c.1 c.length_pos
  have hnot := c.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  have hw : w = metatileZero 1 t := by
    cases e with | square h => exact h.symm.trans (stepSquare_one_zero t)
                 | comb _ h => exact h.symm.trans (stepComb_one_zero t)
  subst hw; obtain rfl := eq_nil_of_notMem_dropLast q hnot
  cases e <;> [left; right] <;> (apply Subtype.ext; rw [hq, Quiver.Path.comp_nil]; rfl)

/-- Section 5 (`m = 1`): every first-return cycle (metatile) at `metatileZero 1 t` is either the
free square `S` or the comb (`t`-omino) `C`. -/
@[expose] def firstReturnEquivFinTwo_one (t : ℕ) : FirstReturnCycle (metatileZero 1 t) ≃ Fin 2 where
  toFun c := match c.1 with
    | .cons .nil (.square _) => 0 | .cons .nil (.comb _ _) => 1 | _ => 0
  invFun | 0 => metatileOneSquare t | 1 => metatileOneComb t
  left_inv c := by rcases firstReturn_one_eq_square_or_comb c with rfl | rfl <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp] theorem firstReturnEquivFinTwo_one_square (t : ℕ) :
    firstReturnEquivFinTwo_one t (metatileOneSquare t) = 0 := rfl
@[simp] theorem firstReturnEquivFinTwo_one_comb (t : ℕ) :
    firstReturnEquivFinTwo_one t (metatileOneComb t) = 1 := rfl
@[simp] theorem firstReturnEquivFinTwo_one_symm_zero (t : ℕ) :
    (firstReturnEquivFinTwo_one t).symm 0 = metatileOneSquare t := rfl
@[simp] theorem firstReturnEquivFinTwo_one_symm_one (t : ℕ) :
    (firstReturnEquivFinTwo_one t).symm 1 = metatileOneComb t := rfl

/-- Tile and cell lengths and comb counts of the two `m = 1` metatiles (`2 ≤ t`): `S` has
cell length `1` (`0` combs) and `C` is a `t`-omino with cell length `t > 1` (`1` comb). -/
theorem metatileOne_weights {t : ℕ} (ht : 2 ≤ t) :
    (tileWeightedMetatileQuiver 1 t).pathLen (metatileOneSquare t).1 = 1 ∧
      (tileWeightedMetatileQuiver 1 t).pathCombs (metatileOneSquare t).1 = 0 ∧
      (tileWeightedMetatileQuiver 1 t).pathLen (metatileOneComb t).1 = 1 ∧
      (tileWeightedMetatileQuiver 1 t).pathCombs (metatileOneComb t).1 = 1 ∧
      (cellWeightedMetatileQuiver 1 t (by omega)).pathLen (metatileOneSquare t).1 = 1 ∧
      (cellWeightedMetatileQuiver 1 t (by omega)).pathLen (metatileOneComb t).1 = t ∧
      1 < (cellWeightedMetatileQuiver 1 t (by omega)).pathLen (metatileOneComb t).1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, by simp [metatileOneComb], by simp [metatileOneComb]; omega⟩

/-! ### `(m, t) = (2, 3)` Reachable Digraph and Metatile Classification -/

/-- The `0101` node (`{1, 3}`) of the `(2, 3)` metatile digraph. -/
@[expose] def state23Node0101 : MetatileState 2 3 := ⟨{1, 3}, by decide⟩
/-- The `01` node (`{1}`) of the `(2, 3)` metatile digraph. -/
@[expose] def state23Node01 : MetatileState 2 3 := ⟨{1}, by decide⟩
/-- The 3 reachable vertices `{∅, {1, 3}, {1}}` of the `(2, 3)` metatile digraph. -/
@[expose] def S23 : Finset (MetatileState 2 3) :=
  {metatileZero 2 3, state23Node0101, state23Node01}

private lemma stepSquare_23_0 : stepSquare 2 3 (metatileZero 2 3) = metatileZero 2 3 := by decide
private lemma canPlaceComb_23_0 : canPlaceComb 2 3 (metatileZero 2 3) := by decide
private lemma stepComb_23_0 : stepComb 2 3 (metatileZero 2 3) = state23Node0101 := by decide
private lemma stepSquare_23_2 : stepSquare 2 3 state23Node0101 = state23Node01 := by decide
private lemma canPlaceComb_23_2 : canPlaceComb 2 3 state23Node0101 := by decide
private lemma stepComb_23_2 : stepComb 2 3 state23Node0101 = metatileZero 2 3 := by decide
private lemma stepSquare_23_1 : stepSquare 2 3 state23Node01 = metatileZero 2 3 := by decide
private lemma canPlaceComb_23_1 : canPlaceComb 2 3 state23Node01 := by decide
private lemma stepComb_23_1 : stepComb 2 3 state23Node01 = state23Node01 := by decide

/-- The 3-state set `S23` is closed under all outgoing arcs in the `(2, 3)` metatile digraph. -/
theorem S23_closed {a b : MetatileState 2 3} (ha : a ∈ S23) (e : a ⟶ b) : b ∈ S23 := by
  simp only [S23, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> cases e with
  | square h =>
    rw [← h]; (first | rw [stepSquare_23_0] | rw [stepSquare_23_2] | rw [stepSquare_23_1])
    simp [S23]
  | comb _ h =>
    rw [← h]; (first | rw [stepComb_23_0] | rw [stepComb_23_2] | rw [stepComb_23_1]); simp [S23]

private def loop23_01 : ℕ → Quiver.Path state23Node01 state23Node01
  | 0 => .nil | j + 1 => (loop23_01 j).cons (MetatileArc.comb canPlaceComb_23_1 stepComb_23_1)

private lemma loop23_01_length (j : ℕ) : (loop23_01 j).length = j := by
  induction j with | zero => rfl | succ j ih => simp [loop23_01, ih]

private lemma notMem_loop23_01_vertices : ∀ j : ℕ, metatileZero 2 3 ∉ (loop23_01 j).vertices
  | 0 => by simp [loop23_01, (by decide : metatileZero 2 3 ≠ state23Node01)]
  | j + 1 => by
    rw [loop23_01, Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton, not_or]; exact ⟨notMem_loop23_01_vertices j, by decide⟩

private lemma toPath_comp_loop23_01 (j : ℕ) :
    (Quiver.Hom.toPath (MetatileArc.comb canPlaceComb_23_1 stepComb_23_1)).comp (loop23_01 j) =
      loop23_01 (j + 1) := by
  induction j with | zero => rfl | succ j ih => rw [loop23_01, Quiver.Path.comp_cons, ih]; rfl

/-- The free-square metatile `S` for `(m, t) = (2, 3)`. -/
def metatile23S : FirstReturnCycle (metatileZero 2 3) :=
  ⟨Quiver.Hom.toPath (MetatileArc.square stepSquare_23_0), by simp, by simp⟩
/-- The `2`-comb metatile `C^2` for `(m, t) = (2, 3)`. -/
def metatile23CC : FirstReturnCycle (metatileZero 2 3) :=
  ⟨(Quiver.Hom.toPath (MetatileArc.comb canPlaceComb_23_0 stepComb_23_0)).comp
    (Quiver.Hom.toPath (MetatileArc.comb canPlaceComb_23_2 stepComb_23_2)), by simp, by
    rw [vertices_toPath_comp_tail_dropLast]
    simp [(by decide : metatileZero 2 3 ≠ state23Node0101)]⟩
/-- The `(j + 3)`-tile metatile `C S C^j S` (`j ≥ 0`) for `(m, t) = (2, 3)`. -/
def metatile23CSCjS (j : ℕ) : FirstReturnCycle (metatileZero 2 3) :=
  ⟨(Quiver.Hom.toPath (MetatileArc.comb canPlaceComb_23_0 stepComb_23_0)).comp
    ((Quiver.Hom.toPath (MetatileArc.square stepSquare_23_2)).comp
      ((loop23_01 j).cons (MetatileArc.square stepSquare_23_1))), by simp, by
    rw [vertices_toPath_comp_tail_dropLast, vertices_toPath_comp_dropLast, List.mem_cons, not_or]
    refine ⟨by decide, ?_⟩
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.dropLast_concat]
    exact notMem_loop23_01_vertices j⟩

private lemma length_metatile23CSCjS (j : ℕ) : (metatile23CSCjS j).1.length = j + 3 := by
  simp [metatile23CSCjS, loop23_01_length]; omega

private lemma path_23_01_to_zero_eq :
    ∀ j (q : Quiver.Path state23Node01 (metatileZero 2 3)), q.length = j + 1 →
      metatileZero 2 3 ∉ q.vertices.dropLast →
      q = (loop23_01 j).cons (MetatileArc.square stepSquare_23_1)
  | 0, q, hlen, _ => by
    obtain ⟨w, e, q', hq⟩ := exists_firstEdge_of_pos q (by omega)
    have h0 : q'.length = 0 := by have := congrArg Quiver.Path.length hq; simp at this; omega
    obtain rfl := Quiver.Path.eq_of_length_zero q' h0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero q' h0
    cases e with | square _ => rw [hq, Quiver.Path.comp_nil]; rfl
                 | comb _ h => exact absurd (stepComb_23_1.symm.trans h) (by decide)
  | j + 1, q, hlen, hnot => by
    obtain ⟨w, e, q', hq⟩ := exists_firstEdge_of_pos q (by omega)
    have hl : q'.length = j + 1 := by have := congrArg Quiver.Path.length hq; simp at this; omega
    rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at hnot
    cases e with
    | square h => obtain rfl : w = metatileZero 2 3 := h.symm.trans stepSquare_23_1
                  obtain rfl := eq_nil_of_notMem_dropLast q' hnot.2; simp at hl
    | comb _ h => obtain rfl : w = state23Node01 := h.symm.trans stepComb_23_1
                  rw [hq, path_23_01_to_zero_eq j q' hl hnot.2, Quiver.Path.comp_cons,
                    toPath_comp_loop23_01 j]

private lemma firstReturn23_classify (c : FirstReturnCycle (metatileZero 2 3)) :
    (c.1.length = 1 ∧ c = metatile23S) ∨ (c.1.length = 2 ∧ c = metatile23CC) ∨
      (∃ j, c.1.length = j + 3 ∧ c = metatile23CSCjS j) := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos c.1 c.length_pos
  have hnot := c.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  cases e with
  | square h => obtain rfl : w = metatileZero 2 3 := h.symm.trans stepSquare_23_0
                obtain rfl := eq_nil_of_notMem_dropLast q hnot
                exact Or.inl ⟨by simp [hq], Subtype.ext (by rw [hq, Quiver.Path.comp_nil]; rfl)⟩
  | comb _ h =>
    obtain rfl : w = state23Node0101 := h.symm.trans stepComb_23_0
    obtain ⟨w', e', q', hq'⟩ := exists_firstEdge_of_ne (by decide : state23Node0101 ≠ _) q
    rw [hq', vertices_toPath_comp_dropLast, List.mem_cons, not_or] at hnot
    cases e' with
    | square h' =>
      obtain rfl : w' = state23Node01 := h'.symm.trans stepSquare_23_2
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero fun h0 ↦
        (by decide : state23Node01 ≠ metatileZero 2 3) (Quiver.Path.eq_of_length_zero q' h0)
      have hq'eq := path_23_01_to_zero_eq j q' hj hnot.2
      refine Or.inr (Or.inr ⟨j, ?_, Subtype.ext (by rw [hq, hq', hq'eq]; rfl)⟩)
      simp [hq, hq', hq'eq, loop23_01_length]; omega
    | comb _ h' =>
      obtain rfl : w' = metatileZero 2 3 := h'.symm.trans stepComb_23_2
      obtain rfl := eq_nil_of_notMem_dropLast q' hnot.2
      exact Or.inr (Or.inl ⟨by simp [hq, hq'],
        Subtype.ext (by rw [hq, hq', Quiver.Path.comp_nil]; rfl)⟩)

/-- Section 5 (`(m, t) = (2, 3)`): bijection between first-return cycles (metatiles) at
`metatileZero 2 3` and `Unit ⊕ Unit ⊕ ℕ`, corresponding to `S`, `C^2`, and `C S C^j S`
(`j ≥ 0`). -/
def firstReturnEquivMetatiles23 : FirstReturnCycle (metatileZero 2 3) ≃ Unit ⊕ Unit ⊕ ℕ where
  toFun c := match c.1.length with
    | 1 => Sum.inl () | 2 => Sum.inr (Sum.inl ()) | j + 3 => Sum.inr (Sum.inr j) | 0 => Sum.inl ()
  invFun
    | Sum.inl () => metatile23S
    | Sum.inr (Sum.inl ()) => metatile23CC
    | Sum.inr (Sum.inr j) => metatile23CSCjS j
  left_inv c := by
    rcases firstReturn23_classify c with ⟨hl, rfl⟩ | ⟨hl, rfl⟩ | ⟨j, hl, rfl⟩ <;> simp [hl]
  right_inv
    | Sum.inl () => rfl | Sum.inr (Sum.inl ()) => rfl
    | Sum.inr (Sum.inr j) => by dsimp only; rw [length_metatile23CSCjS]

@[simp] theorem firstReturnEquivMetatiles23_symm_S :
    firstReturnEquivMetatiles23.symm (Sum.inl ()) = metatile23S := by
  dsimp only [firstReturnEquivMetatiles23]; rfl
@[simp] theorem firstReturnEquivMetatiles23_symm_CC :
    firstReturnEquivMetatiles23.symm (Sum.inr (Sum.inl ())) = metatile23CC := by
  dsimp only [firstReturnEquivMetatiles23]; rfl
@[simp] theorem firstReturnEquivMetatiles23_symm_CSCjS (j : ℕ) :
    firstReturnEquivMetatiles23.symm (Sum.inr (Sum.inr j)) = metatile23CSCjS j := by
  dsimp only [firstReturnEquivMetatiles23]; rfl

/-! ### `(m, t) = (2, 3)` Common-Node Digraph and Identities `I:rr23`, `I:B23`, `I:A23` -/

/-- The `0` node in `SubVertex S23`. -/
def v23Zero : SubVertex S23 := ⟨metatileZero 2 3, by simp [S23]⟩
/-- The `0101` node in `SubVertex S23`. -/
def v23Node0101 : SubVertex S23 := ⟨state23Node0101, by simp [S23]⟩
/-- The `01` common node in `SubVertex S23`. -/
def v23Node01 : SubVertex S23 := ⟨state23Node01, by simp [S23]⟩

private lemma subVertex23_eq (v : SubVertex S23) :
    v = v23Zero ∨ v = v23Node0101 ∨ v = v23Node01 := by
  have hv := v.mem; simp only [S23, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h <;> simp [SubVertex.ext_iff, h, v23Zero, v23Node0101, v23Node01]

/-- Node `01` (`v23Node01`) is a common node for `0` (`v23Zero`) in the `(2, 3)` subquiver. -/
theorem hasCommonNode23 : HasCommonNode v23Zero v23Node01 := by
  apply hasCommonNode_of_rank (by decide : v23Node01 ≠ v23Zero) (fun _ ↦ 0)
  intro u w hu0 hu1 hw0 hw1 ⟨e⟩
  rcases subVertex23_eq u with rfl | rfl | rfl
  · exact absurd rfl hu0
  · cases e with | square h => exact absurd (sub_sq h v23Node01 stepSquare_23_2) hw1
                 | comb _ h => exact absurd (sub_cb h v23Zero stepComb_23_2) hw0
  · exact absurd rfl hu1

private abbrev ev23_0S : v23Zero ⟶ v23Zero := MetatileArc.square stepSquare_23_0
private abbrev ev23_0C : v23Zero ⟶ v23Node0101 := MetatileArc.comb canPlaceComb_23_0 stepComb_23_0
private abbrev ev23_2S : v23Node0101 ⟶ v23Node01 := MetatileArc.square stepSquare_23_2
private abbrev ev23_2C : v23Node0101 ⟶ v23Zero := MetatileArc.comb canPlaceComb_23_2 stepComb_23_2
private abbrev ev23_1S : v23Node01 ⟶ v23Zero := MetatileArc.square stepSquare_23_1
private abbrev ev23_1C : v23Node01 ⟶ v23Node01 := MetatileArc.comb canPlaceComb_23_1 stepComb_23_1

private abbrev ic23_0 : InnerCycle v23Zero v23Node01 :=
  ⟨⟨ev23_1C.toPath, by decide, by decide⟩, by decide⟩
private abbrev oc23_S : OuterCycle v23Zero v23Node01 :=
  ⟨⟨ev23_0S.toPath, by decide, by decide⟩, by decide⟩
private abbrev oc23_CC : OuterCycle v23Zero v23Node01 :=
  ⟨⟨ev23_0C.toPath.comp ev23_2C.toPath, by decide, by decide⟩, by decide⟩
private abbrev fh23_CS : FirstHalf v23Zero v23Node01 :=
  ⟨ev23_0C.toPath.comp ev23_2S.toPath, by decide, by decide⟩
private abbrev sh23_S : SecondHalf v23Zero v23Node01 := ⟨ev23_1S.toPath, by decide, by decide⟩

private lemma innerCycle23_eq (r : InnerCycle v23Zero v23Node01) : r = ic23_0 := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos r.1.1 r.1.length_pos
  have hnot := r.1.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  have h0 := notMem_of_notMem_toPath_comp e q (hq ▸ r.2)
  cases e with
  | square h => obtain rfl := sub_sq h v23Zero stepSquare_23_1; exact absurd rfl h0.2.1
  | comb _ h => obtain rfl := sub_cb h v23Node01 stepComb_23_1; obtain rfl :=
                  eq_nil_of_notMem_dropLast q hnot; apply Subtype.ext; apply Subtype.ext
                rw [hq, Quiver.Path.comp_nil]

private lemma outerCycle23_eq (o : OuterCycle v23Zero v23Node01) : o = oc23_S ∨ o = oc23_CC := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos o.1.1 o.1.length_pos
  have hnot := o.1.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  have h01 := notMem_of_notMem_toPath_comp e q (hq ▸ o.2)
  cases e with
  | square h => obtain rfl := sub_sq h v23Zero stepSquare_23_0; obtain rfl :=
                  eq_nil_of_notMem_dropLast q hnot; left; apply Subtype.ext; apply Subtype.ext
                rw [hq, Quiver.Path.comp_nil]
  | comb _ h => obtain rfl := sub_cb h v23Node0101 stepComb_23_0; have hq_eq :=
                  sub_path_eq_comb_of_ne v23Node01 (by decide) q (h01.2.2 ∘ List.mem_of_mem_tail)
                    hnot stepSquare_23_2 stepComb_23_2 canPlaceComb_23_2
                right; apply Subtype.ext; apply Subtype.ext; rw [hq, hq_eq]

private lemma firstHalf23_eq (a : FirstHalf v23Zero v23Node01) : a = fh23_CS := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : v23Zero ≠ v23Node01) a.1
  have ha1 := notMem_tail_of_toPath_comp e q (hq ▸ a.2.1)
  have ha2 := a.2.2; rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at ha2
  cases e with
  | square h => obtain rfl := sub_sq h v23Zero stepSquare_23_0; exact absurd rfl ha1.1
  | comb _ h => obtain rfl := sub_cb h v23Node0101 stepComb_23_0; have hq_eq :=
                  sub_path_eq_square_of_ne v23Zero (by decide) q (ha1.2 ∘ List.mem_of_mem_tail)
                    ha2.2 stepSquare_23_2 stepComb_23_2; apply Subtype.ext; rw [hq, hq_eq]

private lemma secondHalf23_eq (b : SecondHalf v23Zero v23Node01) : b = sh23_S :=
  Subtype.ext (sub_path_eq_square_of_ne v23Node01 (by decide) b.1 b.2.1 b.2.2
    stepSquare_23_1 stepComb_23_1)

private def innerEquiv23 : Fin 1 ≃ InnerCycle v23Zero v23Node01 :=
  ⟨fun _ ↦ ic23_0, fun _ ↦ 0, fun i ↦ by fin_cases i; rfl, fun r ↦ (innerCycle23_eq r).symm⟩

private def outerEquiv23 : Fin 2 ≃ OuterCycle v23Zero v23Node01 :=
  ⟨fun | 0 => oc23_S | 1 => oc23_CC, fun o ↦ if o.1.1.length = 1 then 0 else 1,
   fun i ↦ by fin_cases i <;> rfl, fun o ↦ by rcases outerCycle23_eq o with rfl | rfl <;> rfl⟩

private def commonEquiv23 : Fin 1 ≃ CommonCircuit v23Zero v23Node01 :=
  ⟨fun _ ↦ (fh23_CS, sh23_S), fun _ ↦ 0, fun i ↦ by fin_cases i; rfl,
   fun cc ↦ Prod.ext (firstHalf23_eq cc.1).symm (secondHalf23_eq cc.2).symm⟩

private abbrev qTile23 := (tileWeightedMetatileQuiver 2 3).subquiver S23
private abbrev qCell23 := (cellWeightedMetatileQuiver 2 3 (by omega)).subquiver S23

private lemma tileWeights23 :
    qTile23.pathLen (innerEquiv23 0).1.1 = 1 ∧ qTile23.pathCombs (innerEquiv23 0).1.1 = 1 ∧
    qTile23.pathLen (outerEquiv23 0).1.1 = 1 ∧ qTile23.pathCombs (outerEquiv23 0).1.1 = 0 ∧
    qTile23.pathLen (outerEquiv23 1).1.1 = 2 ∧ qTile23.pathCombs (outerEquiv23 1).1.1 = 2 ∧
    qTile23.pathLen (commonEquiv23 0).1.1 + qTile23.pathLen (commonEquiv23 0).2.1 = 3 ∧
    qTile23.pathCombs (commonEquiv23 0).1.1 + qTile23.pathCombs (commonEquiv23 0).2.1 = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Identity `\ref{I:rr23}` (Eq. `\ref{e:rr23}`): recurrence relation for `\chb{n}{k}{2,3}` over all
integers `n` and `k`. -/
theorem chb_rec_2_3 (n k : ℤ) :
    (chb 2 3 n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) - (if n = 1 ∧ k = 1 then 1 else 0) +
        (chb 2 3 (n - 1) k : ℤ) + (chb 2 3 (n - 1) (k - 1) : ℤ) -
        (chb 2 3 (n - 2) (k - 1) : ℤ) + (chb 2 3 (n - 2) (k - 2) : ℤ) +
        (chb 2 3 (n - 3) (k - 1) : ℤ) - (chb 2 3 (n - 3) (k - 3) : ℤ) := by
  have hrec := commonNode_walkCombsCountZ_rec_fin qTile23 hasCommonNode23
    innerEquiv23 outerEquiv23 commonEquiv23 n k
  have hwalk : ∀ a b : ℤ, walkCombsCountZ qTile23 v23Zero a b = chb 2 3 a b := fun a b ↦ by
    rw [v23Zero, walkCombsCountZ_subquiver (tileWeightedMetatileQuiver 2 3) S23 (metatileZero 2 3)
      (by simp [S23]) S23_closed, walkCombsCountZ_tileWeighted_eq_chb (by omega) (by omega)]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := tileWeights23
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, h1, h2, h3, h4, h5, h6, h7, h8,
    hwalk, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, sub_zero,
    show n - (1 : ℤ) - 1 = n - 2 from by ring, show n - (2 : ℤ) - 1 = n - 3 from by ring,
    show k - (2 : ℤ) - 1 = k - 3 from by ring] at hrec; rw [hrec]; ring

/-- Repaired Identity `\ref{I:B23}`: for all integers `n`, the `n`-th row sum of
`\chb{n}{k}{2,3}` satisfies `B_n = \delta_{n,0} - \delta_{n,1} + 2 B_{n-1}` (with no
`-\delta_{n,2}` term). -/
theorem rowSum_rec_2_3 (n : ℤ) :
    (rowSum 2 3 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) + 2 * (rowSum 2 3 (n - 1) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin qTile23 hasCommonNode23
    innerEquiv23 outerEquiv23 commonEquiv23 n
  have hwalk : ∀ a : ℤ, walkCountZ qTile23 v23Zero a = rowSum 2 3 a := fun a ↦ by
    rw [v23Zero, walkCountZ_subquiver (tileWeightedMetatileQuiver 2 3) S23 (metatileZero 2 3)
      (by simp [S23]) S23_closed, walkCountZ_tileWeighted_eq_rowSum (by omega) (by omega)]
  obtain ⟨h1, _, h3, _, h5, _, h7, _⟩ := tileWeights23
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, h1, h3, h5, h7, hwalk, Nat.cast_one,
    Nat.cast_ofNat, show n - (1 : ℤ) - 1 = n - 2 from by ring,
    show n - (2 : ℤ) - 1 = n - 3 from by ring] at hrec; rw [hrec]; ring

/-- Counterexample at `n = 2` to the printed recurrence in Identity `\ref{I:B23}`:
`rowSum 2 3 2 = 2`, whereas the printed formula `\delta_{n,0} - \delta_{n,1} - \delta_{n,2} +
2 B_{n-1}` yields `1`. -/
theorem rowSum_2_3_eq_two_counterexample :
    (rowSum 2 3 2 : ℤ) = 2 ∧
      ((if (2 : ℤ) = 0 then 1 else 0) - (if (2 : ℤ) = 1 then 1 else 0) -
          (if (2 : ℤ) = 2 then 1 else 0) + 2 * (rowSum 2 3 ((2 : ℤ) - 1) : ℤ) : ℤ) = 1 ∧
      (rowSum 2 3 2 : ℤ) ≠
        (if (2 : ℤ) = 0 then 1 else 0) - (if (2 : ℤ) = 1 then 1 else 0) -
          (if (2 : ℤ) = 2 then 1 else 0) + 2 * (rowSum 2 3 ((2 : ℤ) - 1) : ℤ) := by
  have h0 : (rowSum 2 3 0 : ℤ) = 1 := by
    change (rowSum 2 3 (0 : ℕ) : ℤ) = 1
    rw [rowSum_ofNat, Finset.sum_range_one, Nat.cast_zero, chb_zero_zero]; rfl
  have h1 : (rowSum 2 3 1 : ℤ) = 1 := by
    have hr := rowSum_rec_2_3 1; rw [show (1 : ℤ) - 1 = 0 from rfl, h0,
      show ((if (1 : ℤ) = 0 then (1 : ℤ) else 0) - (if (1 : ℤ) = 1 then 1 else 0)) = -1 from by
        decide] at hr; linarith
  have h2 : (rowSum 2 3 2 : ℤ) = 2 := by
    have hr := rowSum_rec_2_3 2; rw [show (2 : ℤ) - 1 = 1 from rfl, h1,
      show ((if (2 : ℤ) = 0 then (1 : ℤ) else 0) - (if (2 : ℤ) = 1 then 1 else 0)) = 0 from by
        decide] at hr; linarith
  have hrhs : ((if (2 : ℤ) = 0 then 1 else 0) - (if (2 : ℤ) = 1 then 1 else 0) -
      (if (2 : ℤ) = 2 then 1 else 0) + 2 * (rowSum 2 3 ((2 : ℤ) - 1) : ℤ) : ℤ) = 1 := by
    rw [show (2 : ℤ) - 1 = 1 from rfl, h1]; decide
  exact ⟨h2, hrhs, by omega⟩

/-- Identity `\ref{I:A23}`: recurrence relation for the `n`-th `(1, 2)`-antidiagonal sum of
`\chb{n}{k}{2,3}` over all integers `n`. -/
theorem antidiagSum_rec_2_3 (n : ℤ) :
    (antidiagSum 2 3 2 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 3 then 1 else 0) +
        (antidiagSum 2 3 2 (n - 1) : ℤ) + (antidiagSum 2 3 2 (n - 3) : ℤ) -
        (antidiagSum 2 3 2 (n - 4) : ℤ) + (antidiagSum 2 3 2 (n - 5) : ℤ) +
        (antidiagSum 2 3 2 (n - 6) : ℤ) - (antidiagSum 2 3 2 (n - 9) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin qCell23 hasCommonNode23
    innerEquiv23 outerEquiv23 commonEquiv23 n
  have hwalk : ∀ a : ℤ, walkCountZ qCell23 v23Zero a = antidiagSum 2 3 2 a := fun a ↦ by
    rw [v23Zero, walkCountZ_subquiver (cellWeightedMetatileQuiver 2 3 (by omega)) S23
      (metatileZero 2 3) (by simp [S23]) S23_closed,
      walkCountZ_cellWeighted_eq_antidiagSum (by omega) (by omega)]
  obtain ⟨h1, h2, h3, h4⟩ : qCell23.pathLen (innerEquiv23 0).1.1 = 3 ∧
      qCell23.pathLen (outerEquiv23 0).1.1 = 1 ∧ qCell23.pathLen (outerEquiv23 1).1.1 = 6 ∧
      qCell23.pathLen (commonEquiv23 0).1.1 + qCell23.pathLen (commonEquiv23 0).2.1 = 5 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue, h1, h2, h3, h4, hwalk, Nat.cast_one,
    Nat.cast_ofNat, show n - (1 : ℤ) - 3 = n - 4 from by ring,
    show n - (6 : ℤ) - 3 = n - 9 from by ring] at hrec; rw [hrec]; ring

/-! ### `(m, t) = (2, 4)` Reachable Digraph and Identities `I:rr24`, `I:B24`, `I:A24` -/

/-- The `010101` node (`{1, 3, 5}`) of the `(2, 4)` metatile digraph. -/
@[expose] def state24Node010101 : MetatileState 2 4 := ⟨{1, 3, 5}, by decide⟩
/-- The `0101` node (`{1, 3}`) of the `(2, 4)` metatile digraph. -/
@[expose] def state24Node0101 : MetatileState 2 4 := ⟨{1, 3}, by decide⟩
/-- The `01` node (`{1}`) of the `(2, 4)` metatile digraph. -/
@[expose] def state24Node01 : MetatileState 2 4 := ⟨{1}, by decide⟩
/-- The 4 reachable vertices `{∅, {1, 3, 5}, {1, 3}, {1}}` of the `(2, 4)` metatile digraph. -/
@[expose] def S24 : Finset (MetatileState 2 4) :=
  {metatileZero 2 4, state24Node010101, state24Node0101, state24Node01}

private lemma stepSquare_24_0 : stepSquare 2 4 (metatileZero 2 4) = metatileZero 2 4 := by decide
private lemma canPlaceComb_24_0 : canPlaceComb 2 4 (metatileZero 2 4) := by decide
private lemma stepComb_24_0 : stepComb 2 4 (metatileZero 2 4) = state24Node010101 := by decide
private lemma stepSquare_24_3 : stepSquare 2 4 state24Node010101 = state24Node0101 := by decide
private lemma canPlaceComb_24_3 : canPlaceComb 2 4 state24Node010101 := by decide
private lemma stepComb_24_3 : stepComb 2 4 state24Node010101 = metatileZero 2 4 := by decide
private lemma stepSquare_24_2 : stepSquare 2 4 state24Node0101 = state24Node01 := by decide
private lemma canPlaceComb_24_2 : canPlaceComb 2 4 state24Node0101 := by decide
private lemma stepComb_24_2 : stepComb 2 4 state24Node0101 = state24Node01 := by decide
private lemma stepSquare_24_1 : stepSquare 2 4 state24Node01 = metatileZero 2 4 := by decide
private lemma canPlaceComb_24_1 : canPlaceComb 2 4 state24Node01 := by decide
private lemma stepComb_24_1 : stepComb 2 4 state24Node01 = state24Node0101 := by decide

/-- The 4-state set `S24` is closed under all outgoing arcs in the `(2, 4)` metatile digraph. -/
theorem S24_closed {a b : MetatileState 2 4} (ha : a ∈ S24) (e : a ⟶ b) : b ∈ S24 := by
  simp only [S24, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> cases e with
  | square h =>
    rw [← h]; simp [stepSquare_24_0, stepSquare_24_3, stepSquare_24_2, stepSquare_24_1, S24]
  | comb _ h =>
    rw [← h]; simp [stepComb_24_0, stepComb_24_3, stepComb_24_2, stepComb_24_1, S24]

/-- The `0` node in `SubVertex S24`. -/
def v24Zero : SubVertex S24 := ⟨metatileZero 2 4, by simp [S24]⟩
/-- The `010101` node in `SubVertex S24`. -/
def v24Node010101 : SubVertex S24 := ⟨state24Node010101, by simp [S24]⟩
/-- The `0101` common node in `SubVertex S24`. -/
def v24Node0101 : SubVertex S24 := ⟨state24Node0101, by simp [S24]⟩
/-- The `01` node in `SubVertex S24`. -/
def v24Node01 : SubVertex S24 := ⟨state24Node01, by simp [S24]⟩

private lemma subVertex24_eq (v : SubVertex S24) :
    v = v24Zero ∨ v = v24Node010101 ∨ v = v24Node0101 ∨ v = v24Node01 := by
  have hv := v.mem; simp only [S24, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h | h <;> simp [SubVertex.ext_iff, h, v24Zero, v24Node010101,
    v24Node0101, v24Node01]

/-- Node `0101` (`v24Node0101`) is a common node for `0` (`v24Zero`) in the `(2, 4)` subquiver. -/
theorem hasCommonNode24 : HasCommonNode v24Zero v24Node0101 := by
  apply hasCommonNode_of_rank (by decide : v24Node0101 ≠ v24Zero) (fun _ ↦ 0)
  intro u w hu0 hu2 hw0 hw2 ⟨e⟩
  rcases subVertex24_eq u with rfl | rfl | rfl | rfl
  · exact absurd rfl hu0
  · cases e with | square h => exact absurd (sub_sq h v24Node0101 stepSquare_24_3) hw2
                 | comb _ h => exact absurd (sub_cb h v24Zero stepComb_24_3) hw0
  · exact absurd rfl hu2
  · cases e with | square h => exact absurd (sub_sq h v24Zero stepSquare_24_1) hw0
                 | comb _ h => exact absurd (sub_cb h v24Node0101 stepComb_24_1) hw2

private abbrev e24_0S : v24Zero ⟶ v24Zero := MetatileArc.square stepSquare_24_0
private abbrev e24_0C : v24Zero ⟶ v24Node010101 := MetatileArc.comb canPlaceComb_24_0 stepComb_24_0
private abbrev e24_3S : v24Node010101 ⟶ v24Node0101 := MetatileArc.square stepSquare_24_3
private abbrev e24_3C : v24Node010101 ⟶ v24Zero := MetatileArc.comb canPlaceComb_24_3 stepComb_24_3
private abbrev e24_2S : v24Node0101 ⟶ v24Node01 := MetatileArc.square stepSquare_24_2
private abbrev e24_2C : v24Node0101 ⟶ v24Node01 := MetatileArc.comb canPlaceComb_24_2 stepComb_24_2
private abbrev e24_1S : v24Node01 ⟶ v24Zero := MetatileArc.square stepSquare_24_1
private abbrev e24_1C : v24Node01 ⟶ v24Node0101 := MetatileArc.comb canPlaceComb_24_1 stepComb_24_1

private abbrev ic24_SC : InnerCycle v24Zero v24Node0101 :=
  ⟨⟨e24_2S.toPath.comp e24_1C.toPath, by decide, by decide⟩, by decide⟩
private abbrev ic24_CC : InnerCycle v24Zero v24Node0101 :=
  ⟨⟨e24_2C.toPath.comp e24_1C.toPath, by decide, by decide⟩, by decide⟩
private abbrev oc24_S : OuterCycle v24Zero v24Node0101 :=
  ⟨⟨e24_0S.toPath, by decide, by decide⟩, by decide⟩
private abbrev oc24_CC : OuterCycle v24Zero v24Node0101 :=
  ⟨⟨e24_0C.toPath.comp e24_3C.toPath, by decide, by decide⟩, by decide⟩
private abbrev fh24_CS : FirstHalf v24Zero v24Node0101 :=
  ⟨e24_0C.toPath.comp e24_3S.toPath, by decide, by decide⟩
private abbrev sh24_SS : SecondHalf v24Zero v24Node0101 :=
  ⟨e24_2S.toPath.comp e24_1S.toPath, by decide, by decide⟩
private abbrev sh24_CS : SecondHalf v24Zero v24Node0101 :=
  ⟨e24_2C.toPath.comp e24_1S.toPath, by decide, by decide⟩

private lemma innerCycle24_eq (r : InnerCycle v24Zero v24Node0101) : r = ic24_SC ∨ r = ic24_CC := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos r.1.1 r.1.length_pos
  have hnot := r.1.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  have h0 := notMem_of_notMem_toPath_comp e q (hq ▸ r.2)
  have hw : w = v24Node01 := by
    cases e with | square h => exact sub_sq h v24Node01 stepSquare_24_2
                 | comb _ h => exact sub_cb h v24Node01 stepComb_24_2
  subst hw; have hq_eq := sub_path_eq_comb_of_ne v24Zero (by decide) q
    (h0.2.2 ∘ List.mem_of_mem_tail) hnot stepSquare_24_1 stepComb_24_1 canPlaceComb_24_1
  cases e <;> [left; right] <;> · apply Subtype.ext; apply Subtype.ext; rw [hq, hq_eq]

private lemma outerCycle24_eq (o : OuterCycle v24Zero v24Node0101) : o = oc24_S ∨ o = oc24_CC := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos o.1.1 o.1.length_pos
  have hnot := o.1.notMem_internal; rw [hq, vertices_toPath_comp_tail_dropLast] at hnot
  have h01 := notMem_of_notMem_toPath_comp e q (hq ▸ o.2)
  cases e with
  | square h => obtain rfl := sub_sq h v24Zero stepSquare_24_0; obtain rfl :=
                  eq_nil_of_notMem_dropLast q hnot; left; apply Subtype.ext; apply Subtype.ext
                rw [hq, Quiver.Path.comp_nil]
  | comb _ h => obtain rfl := sub_cb h v24Node010101 stepComb_24_0; have hq_eq :=
                  sub_path_eq_comb_of_ne v24Node0101 (by decide) q (h01.2.2 ∘ List.mem_of_mem_tail)
                    hnot stepSquare_24_3 stepComb_24_3 canPlaceComb_24_3
                right; apply Subtype.ext; apply Subtype.ext; rw [hq, hq_eq]

private lemma firstHalf24_eq (a : FirstHalf v24Zero v24Node0101) : a = fh24_CS := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : v24Zero ≠ v24Node0101) a.1
  have ha1 := notMem_tail_of_toPath_comp e q (hq ▸ a.2.1)
  have ha2 := a.2.2; rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at ha2
  cases e with
  | square h => obtain rfl := sub_sq h v24Zero stepSquare_24_0; exact absurd rfl ha1.1
  | comb _ h => obtain rfl := sub_cb h v24Node010101 stepComb_24_0; have hq_eq :=
                  sub_path_eq_square_of_ne v24Zero (by decide) q (ha1.2 ∘ List.mem_of_mem_tail)
                    ha2.2 stepSquare_24_3 stepComb_24_3; apply Subtype.ext; rw [hq, hq_eq]

private lemma secondHalf24_eq (b : SecondHalf v24Zero v24Node0101) :
    b = sh24_SS ∨ b = sh24_CS := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : v24Node0101 ≠ v24Zero) b.1
  have hb1 := notMem_tail_of_toPath_comp e q (hq ▸ b.2.1)
  have hb2 := b.2.2; rw [hq, vertices_toPath_comp_dropLast, List.mem_cons, not_or] at hb2
  have hw : w = v24Node01 := by
    cases e with | square h => exact sub_sq h v24Node01 stepSquare_24_2
                 | comb _ h => exact sub_cb h v24Node01 stepComb_24_2
  subst hw; have hq_eq := sub_path_eq_square_of_ne v24Node0101 (by decide) q
    (hb1.2 ∘ List.mem_of_mem_tail) hb2.2 stepSquare_24_1 stepComb_24_1
  cases e <;> [left; right] <;> · apply Subtype.ext; rw [hq, hq_eq]

private def innerEquiv24 : Fin 2 ≃ InnerCycle v24Zero v24Node0101 :=
  ⟨fun | 0 => ic24_SC | 1 => ic24_CC,
   fun r ↦ match r.1.1 with | .cons (.cons .nil (.square _)) _ => 0 | _ => 1,
   fun i ↦ by fin_cases i <;> rfl, fun r ↦ by rcases innerCycle24_eq r with rfl | rfl <;> rfl⟩

private def outerEquiv24 : Fin 2 ≃ OuterCycle v24Zero v24Node0101 :=
  ⟨fun | 0 => oc24_S | 1 => oc24_CC, fun o ↦ if o.1.1.length = 1 then 0 else 1,
   fun i ↦ by fin_cases i <;> rfl, fun o ↦ by rcases outerCycle24_eq o with rfl | rfl <;> rfl⟩

private def commonEquiv24 : Fin 2 ≃ CommonCircuit v24Zero v24Node0101 :=
  ⟨fun | 0 => (fh24_CS, sh24_SS) | 1 => (fh24_CS, sh24_CS),
   fun cc ↦ match cc.2.1 with | .cons (.cons .nil (.square _)) _ => 0 | _ => 1,
   fun i ↦ by fin_cases i <;> rfl,
   fun ⟨a, b⟩ ↦ by obtain rfl := firstHalf24_eq a; rcases secondHalf24_eq b with rfl | rfl <;> rfl⟩

private abbrev qTile24 := (tileWeightedMetatileQuiver 2 4).subquiver S24
private abbrev qCell24 := (cellWeightedMetatileQuiver 2 4 (by omega)).subquiver S24

private lemma tileWeights24 :
    qTile24.pathLen (innerEquiv24 0).1.1 = 2 ∧ qTile24.pathCombs (innerEquiv24 0).1.1 = 1 ∧
    qTile24.pathLen (innerEquiv24 1).1.1 = 2 ∧ qTile24.pathCombs (innerEquiv24 1).1.1 = 2 ∧
    qTile24.pathLen (outerEquiv24 0).1.1 = 1 ∧ qTile24.pathCombs (outerEquiv24 0).1.1 = 0 ∧
    qTile24.pathLen (outerEquiv24 1).1.1 = 2 ∧ qTile24.pathCombs (outerEquiv24 1).1.1 = 2 ∧
    qTile24.pathLen (commonEquiv24 0).1.1 + qTile24.pathLen (commonEquiv24 0).2.1 = 4 ∧
    qTile24.pathCombs (commonEquiv24 0).1.1 + qTile24.pathCombs (commonEquiv24 0).2.1 = 1 ∧
    qTile24.pathLen (commonEquiv24 1).1.1 + qTile24.pathLen (commonEquiv24 1).2.1 = 4 ∧
    qTile24.pathCombs (commonEquiv24 1).1.1 + qTile24.pathCombs (commonEquiv24 1).2.1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Identity `\ref{I:rr24}` (Eq. `\ref{e:rr24}`): recurrence relation for `\chb{n}{k}{2,4}` over all
integers `n` and `k`. -/
theorem chb_rec_2_4 (n k : ℤ) :
    (chb 2 4 n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) -
        (if n = 2 ∧ k = 1 then 1 else 0) - (if n = 2 ∧ k = 2 then 1 else 0) +
        (chb 2 4 (n - 1) k : ℤ) + (chb 2 4 (n - 2) (k - 1) : ℤ) +
        2 * (chb 2 4 (n - 2) (k - 2) : ℤ) - (chb 2 4 (n - 3) (k - 1) : ℤ) -
        (chb 2 4 (n - 3) (k - 2) : ℤ) + (chb 2 4 (n - 4) (k - 1) : ℤ) +
        (chb 2 4 (n - 4) (k - 2) : ℤ) - (chb 2 4 (n - 4) (k - 3) : ℤ) -
        (chb 2 4 (n - 4) (k - 4) : ℤ) := by
  have hrec := commonNode_walkCombsCountZ_rec_fin qTile24 hasCommonNode24
    innerEquiv24 outerEquiv24 commonEquiv24 n k
  have hwalk : ∀ a b : ℤ, walkCombsCountZ qTile24 v24Zero a b = chb 2 4 a b := fun a b ↦ by
    rw [v24Zero, walkCombsCountZ_subquiver (tileWeightedMetatileQuiver 2 4) S24 (metatileZero 2 4)
      (by simp [S24]) S24_closed, walkCombsCountZ_tileWeighted_eq_chb (by omega) (by omega)]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := tileWeights24
  simp only [Fin.sum_univ_two, Fin.isValue, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    hwalk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero,
    show n - (1 : ℤ) - 2 = n - 3 from by ring, show n - (2 : ℤ) - 2 = n - 4 from by ring,
    show k - (2 : ℤ) - 1 = k - 3 from by ring,
    show k - (2 : ℤ) - 2 = k - 4 from by ring] at hrec; rw [hrec]; ring

/-- Identity `\ref{I:B24}`: for all integers `n`, the `n`-th row sum of `\chb{n}{k}{2,4}`
satisfies `B_n = \delta_{n,0} - 2 \delta_{n,2} + B_{n-1} + 3 B_{n-2} - 2 B_{n-3}`. -/
theorem rowSum_rec_2_4 (n : ℤ) :
    (rowSum 2 4 n : ℤ) =
      (if n = 0 then 1 else 0) - 2 * (if n = 2 then 1 else 0) +
        (rowSum 2 4 (n - 1) : ℤ) + 3 * (rowSum 2 4 (n - 2) : ℤ) -
        2 * (rowSum 2 4 (n - 3) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin qTile24 hasCommonNode24
    innerEquiv24 outerEquiv24 commonEquiv24 n
  have hwalk : ∀ a : ℤ, walkCountZ qTile24 v24Zero a = rowSum 2 4 a := fun a ↦ by
    rw [v24Zero, walkCountZ_subquiver (tileWeightedMetatileQuiver 2 4) S24 (metatileZero 2 4)
      (by simp [S24]) S24_closed, walkCountZ_tileWeighted_eq_rowSum (by omega) (by omega)]
  obtain ⟨h1, _, h3, _, h5, _, h7, _, h9, _, h11, _⟩ := tileWeights24
  simp only [Fin.sum_univ_two, Fin.isValue, h1, h3, h5, h7, h9, h11, hwalk, Nat.cast_one,
    Nat.cast_ofNat, show n - (1 : ℤ) - 2 = n - 3 from by ring,
    show n - (2 : ℤ) - 2 = n - 4 from by ring] at hrec; rw [hrec]; ring

/-- Identity `\ref{I:A24}`: recurrence relation for the `n`-th `(1, 3)`-antidiagonal sum of
`\chb{n}{k}{2,4}` over all integers `n`. -/
theorem antidiagSum_rec_2_4 (n : ℤ) :
    (antidiagSum 2 4 3 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 5 then 1 else 0) - (if n = 8 then 1 else 0) +
        (antidiagSum 2 4 3 (n - 1) : ℤ) + (antidiagSum 2 4 3 (n - 5) : ℤ) -
        (antidiagSum 2 4 3 (n - 6) : ℤ) + (antidiagSum 2 4 3 (n - 7) : ℤ) +
        2 * (antidiagSum 2 4 3 (n - 8) : ℤ) - (antidiagSum 2 4 3 (n - 9) : ℤ) +
        (antidiagSum 2 4 3 (n - 10) : ℤ) - (antidiagSum 2 4 3 (n - 13) : ℤ) -
        (antidiagSum 2 4 3 (n - 16) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin qCell24 hasCommonNode24
    innerEquiv24 outerEquiv24 commonEquiv24 n
  have hwalk : ∀ a : ℤ, walkCountZ qCell24 v24Zero a = antidiagSum 2 4 3 a := fun a ↦ by
    rw [v24Zero, walkCountZ_subquiver (cellWeightedMetatileQuiver 2 4 (by omega)) S24
      (metatileZero 2 4) (by simp [S24]) S24_closed,
      walkCountZ_cellWeighted_eq_antidiagSum (by omega) (by omega)]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ : qCell24.pathLen (innerEquiv24 0).1.1 = 5 ∧
      qCell24.pathLen (innerEquiv24 1).1.1 = 8 ∧ qCell24.pathLen (outerEquiv24 0).1.1 = 1 ∧
      qCell24.pathLen (outerEquiv24 1).1.1 = 8 ∧
      qCell24.pathLen (commonEquiv24 0).1.1 + qCell24.pathLen (commonEquiv24 0).2.1 = 7 ∧
      qCell24.pathLen (commonEquiv24 1).1.1 + qCell24.pathLen (commonEquiv24 1).2.1 = 10 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Fin.sum_univ_two, Fin.isValue, h1, h2, h3, h4, h5, h6, hwalk, Nat.cast_one,
    Nat.cast_ofNat, show n - (1 : ℤ) - 5 = n - 6 from by ring,
    show n - (1 : ℤ) - 8 = n - 9 from by ring, show n - (8 : ℤ) - 5 = n - 13 from by ring,
    show n - (8 : ℤ) - 8 = n - 16 from by ring] at hrec; rw [hrec]; ring

end Papers.arxiv_2209_01377
