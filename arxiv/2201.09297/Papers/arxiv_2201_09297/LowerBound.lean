module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "State Complexity
   of Chromatic Memory in Infinite-Duration Games", arXiv:2201.09297,
   https://arxiv.org/abs/2201.09297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09297.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Tight Exponential Lower Bound for Chromatic Memory

Formalization of Section 6 (and the Section 1.2 two-state non-distinguishability observation) of
Alexander Kozachinskiy, *"State Complexity of Chromatic Memory in Infinite-Duration Games"*
(`arXiv:2201.09297`, `main.tex`).

## Main definitions

* `LowerColor`, `LowerNode`, `lowerArena`: the `(n + 3)`-node five-color arena of Figure 3
  (`main.tex:486-491`).
* `lowerMemory`, `lowerStrategy`, `countOfPath`: the `q`-state modulo-`q` counter strategy `S₁`
  (`main.tex:493-495`).
* `XY`, `suffixAfterNthX`, `suffixYCountMod`: the function `f : {x, y}* → {0, ..., q - 1}`
  counting `y`'s after the `(n + 1)`-st occurrence of `x` from the right (Definition 2,
  `main.tex:499-500`).
* `lowerWord`: the encoding `g : {0, ..., q - 1}^n → {x, y}*` (Definition 3, `main.tex:542-545`).

## Main results

* `lowerArena_exists_path_zwz` and `lowerArena_path_zwz_spec`: Lemma 6 (`lemma:paths`,
  `main.tex:503-510`).
* `lowerStrategy_prefix_c_imp_zero` and `lowerStrategy_prefix_d_imp_ne_zero`: Corollary 7
  (`cor:prefix`, `main.tex:528-531`).
* `lowerWord_exists_separating_suffix`: Lemma 9 (`lemma:word`, `main.tex:554-557`).
* `lowerWord_chromatic_states_ne`: Lemma 8 (`lemma:different`, `main.tex:547-550`).
* `lowerArena_chromatic_state_lower_bound` and `exists_arena_chromatic_state_lower_bound`:
  Theorem 5 (`thm:lower_bound`, `main.tex:350-353`).
* `two_state_automaton_not_distinguish_example`: the Section 1.2 observation (`main.tex:129`)
  that no 2-state deterministic automaton over `{0, 1}` distinguishes `0011` and `0011001111`.
-/

public section

namespace Papers.arxiv_2201_09297

open Cslib

section LowerBoundArena

/-- The five colors `C = {x, y, z, c, d}` of the lower-bound arena (`main.tex:489`). -/
inductive LowerColor : Type
  /-- Cycle-advance color `x`. -/
  | x
  /-- Counter-increment color `y`. -/
  | y
  /-- Entry/exit color `z`. -/
  | z
  /-- Zero-count choice color `c`. -/
  | c
  /-- Nonzero-count choice color `d`. -/
  | d
  deriving DecidableEq

/-- The two-letter subalphabet `{x, y}` (`main.tex:499`). -/
inductive XY : Type
  /-- Letter `x`. -/
  | x
  /-- Letter `y`. -/
  | y
  deriving DecidableEq

/-- Inclusion `{x, y} ↪ {x, y, z, c, d}`. -/
def XY.toLowerColor : XY → LowerColor
  | .x => .x
  | .y => .y

@[simp]
theorem XY.toLowerColor_x : XY.x.toLowerColor = LowerColor.x := by rfl

@[simp]
theorem XY.toLowerColor_y : XY.y.toLowerColor = LowerColor.y := by rfl

theorem XY.toLowerColor_injective : Function.Injective XY.toLowerColor := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- The `n + 3` nodes `{t, u, v₀, v₁, ..., vₙ}` of the lower-bound arena (`main.tex:489`). -/
inductive LowerNode (n : ℕ) : Type
  /-- The unique Player 0 node `t`. -/
  | t
  /-- The starting Player 1 node `u`. -/
  | u
  /-- The cycle nodes `v₀, v₁, ..., vₙ` controlled by Player 1. -/
  | cycle (i : Fin (n + 1))
  deriving DecidableEq

/-- Explicit equivalence `LowerNode n ≃ Unit ⊕ Unit ⊕ Fin (n + 1)`. -/
def lowerNodeEquiv (n : ℕ) : LowerNode n ≃ Unit ⊕ Unit ⊕ Fin (n + 1) where
  toFun
    | .t => Sum.inl ()
    | .u => Sum.inr (Sum.inl ())
    | .cycle i => Sum.inr (Sum.inr i)
  invFun
    | Sum.inl () => .t
    | Sum.inr (Sum.inl ()) => .u
    | Sum.inr (Sum.inr i) => .cycle i
  left_inv v := by cases v <;> rfl
  right_inv s := by
    rcases s with ⟨⟩ | ⟨⟩ | i <;> rfl

instance instFintypeLowerNode (n : ℕ) : Fintype (LowerNode n) :=
  Fintype.ofEquiv _ (lowerNodeEquiv n).symm

/-- Explicit equivalence `LowerColor ≃ Fin 5`. -/
def lowerColorEquiv : LowerColor ≃ Fin 5 where
  toFun
    | .x => 0
    | .y => 1
    | .z => 2
    | .c => 3
    | .d => 4
  invFun i :=
    match i.val with
    | 0 => .x
    | 1 => .y
    | 2 => .z
    | 3 => .c
    | _ => .d
  left_inv col := by cases col <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

instance instFintypeLowerColor : Fintype LowerColor :=
  Fintype.ofEquiv _ lowerColorEquiv.symm

/-- The lower-bound arena has exactly `n + 3` nodes (`main.tex:352`). -/
theorem card_lowerNode (n : ℕ) : Nat.card (LowerNode n) = n + 3 := by
  rw [Nat.card_congr (lowerNodeEquiv n), Nat.card_eq_fintype_card]
  simp
  omega

/-- Counterclockwise successor on the cycle `vₙ → ... → v₁ → v₀ → vₙ` (`main.tex:515`). -/
def predCycle (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  if h : i.val = 0 then Fin.last n else ⟨i.val - 1, by omega⟩

theorem predCycle_zero (n : ℕ) : predCycle n 0 = Fin.last n := by
  simp [predCycle]

theorem predCycle_val_of_pos (n : ℕ) {i : Fin (n + 1)} (hi : 0 < i.val) :
    (predCycle n i).val = i.val - 1 := by
  have hne : i.val ≠ 0 := by omega
  simp [predCycle, hne]

theorem predCycle_val_add_one_mod (n : ℕ) (i : Fin (n + 1)) :
    ((predCycle n i).val + 1) % (n + 1) = i.val := by
  by_cases h : i.val = 0
  · simp [predCycle, h]
  · have hlt : i.val < n + 1 := i.isLt
    have heq : i.val - 1 + 1 = i.val := by omega
    simp [predCycle, h, heq, Nat.mod_eq_of_lt hlt]

theorem predCycle_iter_add_mod (n : ℕ) (i : Fin (n + 1)) (k : ℕ) :
    (((predCycle n)^[k] i).val + k) % (n + 1) = i.val := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := predCycle_val_add_one_mod n ((predCycle n)^[k] i)
    calc
      ((predCycle n ((predCycle n)^[k] i)).val + (k + 1)) % (n + 1)
          = (((predCycle n ((predCycle n)^[k] i)).val + 1) + k) % (n + 1) := by
              congr 1; omega
      _ = ((((predCycle n ((predCycle n)^[k] i)).val + 1) % (n + 1)) + k) % (n + 1) := by
            rw [Nat.mod_add_mod]
      _ = (((predCycle n)^[k] i).val + k) % (n + 1) := by rw [hstep]
      _ = i.val := ih

theorem predCycle_iter_mod_eq_zero (n k : ℕ) :
    (predCycle n)^[k] ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ = 0 := by
  ext
  have h := predCycle_iter_add_mod n ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩ k
  set j := (predCycle n)^[k] ⟨k % (n + 1), Nat.mod_lt k (Nat.succ_pos n)⟩
  have hmod : j.val + k ≡ k [MOD n + 1] := by
    change (j.val + k) % (n + 1) = k % (n + 1)
    exact h
  have h0 : j.val + k ≡ 0 + k [MOD n + 1] := by simpa using hmod
  have hj0 : j.val ≡ 0 [MOD n + 1] := Nat.ModEq.add_right_cancel' k h0
  change j.val % (n + 1) = 0 % (n + 1) at hj0
  rw [Nat.mod_eq_of_lt j.isLt, Nat.zero_mod] at hj0
  exact hj0

/-- Edge set of the lower-bound arena (`main.tex:486-491`, `main.tex:514-523`). -/
def lowerEdges (n : ℕ) : Set (ColoredEdge (LowerNode n) LowerColor) :=
  { e |
    (∃ i : Fin (n + 1), e = ⟨.u, .z, .cycle i⟩) ∨
    (∃ i : Fin (n + 1), e = ⟨.cycle i, .y, .cycle i⟩) ∨
    (∃ i : Fin (n + 1), e = ⟨.cycle i, .x, .cycle (predCycle n i)⟩) ∨
    e = ⟨.cycle 0, .z, .t⟩ ∨
    e = ⟨.t, .c, .cycle 0⟩ ∨
    e = ⟨.t, .d, .cycle 0⟩ }

/-- The lower-bound arena `A` of Figure 3 (`main.tex:486-491`). -/
def lowerArena (n : ℕ) : Arena (LowerNode n) LowerColor where
  player0 := {LowerNode.t}
  player1 := { v | v ≠ LowerNode.t }
  edges := lowerEdges n
  finite_nodes := inferInstance
  union_eq_univ := by
    ext v
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact em (v = LowerNode.t)
  disjoint_players := by
    rw [Set.disjoint_left]
    intro v hv0 hv1
    exact hv1 hv0
  edges_finite := by
    have : Finite (ColoredEdge (LowerNode n) LowerColor) := by
      let e : ColoredEdge (LowerNode n) LowerColor ≃
          LowerNode n × LowerColor × LowerNode n :=
        { toFun := fun x ↦ (x.source, x.col, x.target)
          invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Finite.of_equiv _ e.symm
    exact Set.toFinite _
  out_nonempty s := by
    cases s with
    | t => exact ⟨⟨.t, .c, .cycle 0⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
    | u => exact ⟨⟨.u, .z, .cycle 0⟩, Or.inl ⟨0, rfl⟩, rfl⟩
    | cycle i => exact ⟨⟨.cycle i, .y, .cycle i⟩, Or.inr (Or.inl ⟨i, rfl⟩), rfl⟩

/-- The distinguished reset edge `(v₀, x, vₙ)` of `lowerArena n`. -/
def resetEdge (n : ℕ) : ColoredEdge (LowerNode n) LowerColor :=
  ⟨.cycle 0, .x, .cycle (Fin.last n)⟩

theorem mem_lowerArena_edges_iff (n : ℕ) (e : ColoredEdge (LowerNode n) LowerColor) :
    e ∈ (lowerArena n).edges ↔
      (∃ i : Fin (n + 1), e = ⟨.u, .z, .cycle i⟩) ∨
      (∃ i : Fin (n + 1), e = ⟨.cycle i, .y, .cycle i⟩) ∨
      (∃ i : Fin (n + 1), e = ⟨.cycle i, .x, .cycle (predCycle n i)⟩) ∨
      e = ⟨.cycle 0, .z, .t⟩ ∨
      e = ⟨.t, .c, .cycle 0⟩ ∨
      e = ⟨.t, .d, .cycle 0⟩ := Iff.rfl

theorem lowerArena_t_mem_player0 (n : ℕ) : LowerNode.t ∈ (lowerArena n).player0 := by rfl

theorem lowerArena_u_mem_player1 (n : ℕ) : LowerNode.u ∈ (lowerArena n).player1 := by
  intro h
  cases h

theorem lowerArena_edge_target_ne_u {n : ℕ} (e : (lowerArena n).edges) :
    e.val.target ≠ LowerNode.u := by
  rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h <;> simp [h]

/-- When `0 < n`, `resetEdge n` is the unique edge of `lowerArena n` from `v₀` to `vₙ`
(`main.tex:493`). -/
theorem eq_resetEdge_iff_source_target {n : ℕ} (hn : 0 < n) (e : (lowerArena n).edges) :
    e.val = resetEdge n ↔ e.val.source = .cycle 0 ∧ e.val.target = .cycle (Fin.last n) := by
  constructor
  · intro h
    simp [h, resetEdge]
  · rintro ⟨hsrc, htgt⟩
    have hne0 : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h0
      have hv := congrArg Fin.val h0
      simp at hv
      omega
    rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h
    · simp only [h] at hsrc
      cases hsrc
    · simp only [h, LowerNode.cycle.injEq] at hsrc htgt
      exact absurd (hsrc.symm.trans htgt) hne0
    · simp only [h, LowerNode.cycle.injEq] at hsrc
      subst hsrc
      rw [h, predCycle_zero]
      rfl
    · simp only [h] at htgt
      cases htgt
    · simp only [h] at hsrc
      cases hsrc
    · simp only [h] at hsrc
      cases hsrc

theorem lowerArena_edge_of_col_z {n : ℕ} (e : (lowerArena n).edges) (hc : e.val.col = .z) :
    (∃ i : Fin (n + 1), e.val = ⟨.u, .z, .cycle i⟩) ∨ e.val = ⟨.cycle 0, .z, .t⟩ := by
  rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h
  · exact Or.inl ⟨i, h⟩
  · simp [h] at hc
  · simp [h] at hc
  · exact Or.inr h
  · simp [h] at hc
  · simp [h] at hc

theorem lowerArena_edge_of_col_x {n : ℕ} (e : (lowerArena n).edges) (hc : e.val.col = .x) :
    ∃ i : Fin (n + 1), e.val = ⟨.cycle i, .x, .cycle (predCycle n i)⟩ := by
  rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h
  · simp [h] at hc
  · simp [h] at hc
  · exact ⟨i, h⟩
  · simp [h] at hc
  · simp [h] at hc
  · simp [h] at hc

theorem lowerArena_edge_of_col_y {n : ℕ} (e : (lowerArena n).edges) (hc : e.val.col = .y) :
    ∃ i : Fin (n + 1), e.val = ⟨.cycle i, .y, .cycle i⟩ := by
  rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h
  · simp [h] at hc
  · exact ⟨i, h⟩
  · simp [h] at hc
  · simp [h] at hc
  · simp [h] at hc
  · simp [h] at hc

theorem lowerArena_edge_of_source_t {n : ℕ} (e : (lowerArena n).edges) (hs : e.val.source = .t) :
    e.val = ⟨.t, .c, .cycle 0⟩ ∨ e.val = ⟨.t, .d, .cycle 0⟩ := by
  rcases e.property with ⟨i, h⟩ | ⟨i, h⟩ | ⟨i, h⟩ | h | h | h
  · simp [h] at hs
  · simp [h] at hs
  · simp [h] at hs
  · simp [h] at hs
  · exact Or.inl h
  · exact Or.inr h

theorem lowerArena_source_ne_t_of_col_ne_cd {n : ℕ} (e : (lowerArena n).edges)
    (hc : e.val.col ≠ .c) (hd : e.val.col ≠ .d) : e.val.source ≠ .t := by
  intro ht
  rcases lowerArena_edge_of_source_t e ht with h | h
  · exact hc (by simp [h])
  · exact hd (by simp [h])

/-- The `q`-state memory structure of strategy `S₁` maintaining `count ∈ {0, ..., q - 1}`
(`main.tex:493`). -/
def lowerMemory (n q : ℕ) (hq : 0 < q) : MemoryStructure (lowerArena n) (Fin q) where
  start := ⟨0, hq⟩
  tr m e :=
    if e.val.col = .y then
      ⟨(m.val + 1) % q, Nat.mod_lt _ hq⟩
    else if e.val = resetEdge n then
      ⟨0, hq⟩
    else
      m

private def edgeTToC (n : ℕ) : (lowerArena n).edges :=
  ⟨⟨.t, .c, .cycle 0⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩

private def edgeTToD (n : ℕ) : (lowerArena n).edges :=
  ⟨⟨.t, .d, .cycle 0⟩, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

private def lowerNext (n q : ℕ) (v : LowerNode n) (_hv : v ∈ (lowerArena n).player0)
    (m : Fin q) : (lowerArena n).edges :=
  if m.val = 0 then edgeTToC n else edgeTToD n

private theorem lowerNext_source (n q : ℕ) (v : LowerNode n) (hv : v ∈ (lowerArena n).player0)
    (m : Fin q) : (lowerNext n q v hv m).val.source = v := by
  have hvt : v = LowerNode.t := hv
  subst hvt
  unfold lowerNext
  split_ifs <;> rfl

/-- The `q`-state strategy `S₁` in `lowerArena n` (`main.tex:493`). -/
def lowerStrategy (n q : ℕ) (hq : 0 < q) : Strategy (lowerArena n) :=
  Strategy.ofMemory (lowerMemory n q hq) (lowerNext n q) (lowerNext_source n q)

/-- `lowerStrategy n q hq` is a `q`-state strategy. -/
theorem lowerStrategy_isStateStrategy (n q : ℕ) (hq : 0 < q) :
    (lowerStrategy n q hq).IsStateStrategy q :=
  (Strategy.isStateStrategy_iff_fin _ _).mpr
    ⟨lowerMemory n q hq, Strategy.isMemoryStrategy_ofMemory _ _ _⟩

/-- The counter value `count(p) ∈ {0, ..., q - 1}` of `S₁` after reading a finite path `p`
(`main.tex:495`). -/
def countOfPath (n q : ℕ) (hq : 0 < q) (p : FinitePath (lowerArena n)) : Fin q :=
  (lowerMemory n q hq).mtr (lowerMemory n q hq).start p.edges

end LowerBoundArena

section SuffixFunction

/-- Keeps symbols from a reversed `{x, y}` word until `k + 1` occurrences of `x` have been seen. -/
def takeUpToNX : ℕ → List XY → List XY
  | _, [] => []
  | k, .y :: rest => .y :: takeUpToNX k rest
  | 0, .x :: _ => []
  | k + 1, .x :: rest => .x :: takeUpToNX k rest

theorem takeUpToNX_of_count_le (k : ℕ) (l : List XY) (h : l.count .x ≤ k) :
    takeUpToNX k l = l := by
  induction l generalizing k with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | y =>
      have h' : rest.count .x ≤ k := by simpa using h
      simp [takeUpToNX, ih k h']
    | x =>
      have hpos : 1 ≤ k := by
        simp only [List.count_cons_self] at h
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hpos
      have h' : rest.count .x ≤ k' := by
        simp only [List.count_cons_self] at h
        omega
      simp [takeUpToNX, ih k' h']

theorem takeUpToNX_append_x (k : ℕ) (l₁ l₂ : List XY) (h : l₁.count .x = k) :
    takeUpToNX k (l₁ ++ .x :: l₂) = l₁ := by
  induction l₁ generalizing k with
  | nil =>
    simp only [List.count_nil] at h
    subst h
    rfl
  | cons a rest ih =>
    cases a with
    | y =>
      have h' : rest.count .x = k := by simpa using h
      simp [takeUpToNX, ih k h']
    | x =>
      simp only [List.count_cons_self] at h
      subst h
      simp [takeUpToNX, ih (rest.count .x) rfl]

/-- **Definition 2** (`main.tex:499-500`), subword `w'`: if `w` has at most `n` occurrences of `x`,
returns `w`; otherwise erases the `(n + 1)`-st occurrence of `x` from the right and everything to
its left. -/
def suffixAfterNthX (n : ℕ) (w : List XY) : List XY :=
  (takeUpToNX n w.reverse).reverse

/-- If `w` has at most `n` occurrences of `x`, then `suffixAfterNthX n w = w`. -/
theorem suffixAfterNthX_of_count_le (n : ℕ) (w : List XY) (h : w.count .x ≤ n) :
    suffixAfterNthX n w = w := by
  have hrev : w.reverse.count .x ≤ n := by simpa [List.count_reverse] using h
  simp [suffixAfterNthX, takeUpToNX_of_count_le n w.reverse hrev]

/-- If `v` has exactly `n` occurrences of `x`, then `suffixAfterNthX n (u ++ .x :: v) = v`. -/
theorem suffixAfterNthX_append_x (n : ℕ) (u v : List XY) (h : v.count .x = n) :
    suffixAfterNthX n (u ++ .x :: v) = v := by
  have hrev : v.reverse.count .x = n := by simpa [List.count_reverse] using h
  have hsplit : (u ++ .x :: v).reverse = v.reverse ++ .x :: u.reverse := by
    simp [List.reverse_append]
  simp [suffixAfterNthX, hsplit, takeUpToNX_append_x n v.reverse u.reverse hrev]

/-- **Definition 2** (`main.tex:499-500`): the function `f : {x, y}* → {0, ..., q - 1}` giving the
number of `y`'s in `suffixAfterNthX n w` modulo `q`. -/
def suffixYCountMod (n q : ℕ) (hq : 0 < q) (w : List XY) : Fin q :=
  ⟨((suffixAfterNthX n w).count .y) % q, Nat.mod_lt _ hq⟩

end SuffixFunction

section PathsLemma

private def cycleWalkEdges (n : ℕ) : Fin (n + 1) → List XY → List (lowerArena n).edges
  | _, [] => []
  | i, .y :: rest =>
      ⟨⟨.cycle i, .y, .cycle i⟩, Or.inr (Or.inl ⟨i, rfl⟩)⟩ :: cycleWalkEdges n i rest
  | i, .x :: rest =>
      ⟨⟨.cycle i, .x, .cycle (predCycle n i)⟩, Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))⟩ ::
        cycleWalkEdges n (predCycle n i) rest

private theorem cycleWalkEdges_valid (n : ℕ) (i : Fin (n + 1)) (w : List XY) :
    (lowerArena n).IsValidEdgesFrom (.cycle i) (cycleWalkEdges n i w) := by
  induction w generalizing i with
  | nil => simp [cycleWalkEdges]
  | cons a rest ih =>
    cases a with
    | y => exact ((lowerArena n).isValidEdgesFrom_cons ..).mpr ⟨rfl, ih i⟩
    | x => exact ((lowerArena n).isValidEdgesFrom_cons ..).mpr ⟨rfl, ih (predCycle n i)⟩

private theorem cycleWalkEdges_target (n : ℕ) (i : Fin (n + 1)) (w : List XY) :
    edgeListTarget (.cycle i) ((cycleWalkEdges n i w).map Subtype.val) =
      .cycle ((predCycle n)^[w.count .x] i) := by
  induction w generalizing i with
  | nil => simp [cycleWalkEdges]
  | cons a rest ih =>
    cases a with
    | y =>
      simp only [cycleWalkEdges, List.map_cons, edgeListTarget_cons, ih i]
      have hcnt : (XY.y :: rest).count .x = rest.count .x := by simp
      rw [hcnt]
    | x =>
      simp only [cycleWalkEdges, List.map_cons, edgeListTarget_cons, ih (predCycle n i)]
      have hcnt : (XY.x :: rest).count .x = rest.count .x + 1 := by simp
      rw [hcnt, Function.iterate_succ_apply]

private theorem cycleWalkEdges_colors (n : ℕ) (i : Fin (n + 1)) (w : List XY) :
    (cycleWalkEdges n i w).map (fun e ↦ e.val.col) = w.map XY.toLowerColor := by
  induction w generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | y => simp [cycleWalkEdges, ih i]
    | x => simp [cycleWalkEdges, ih (predCycle n i)]

/-- **Lemma 6(a)** (`lemma:paths`, `main.tex:507`):
For every `w ∈ {x, y}*`, there exists a finite path `p` in `lowerArena n` from `u` to `t` with
`col(p) = z w z`. -/
theorem lowerArena_exists_path_zwz (n : ℕ) (w : List XY) :
    ∃ p : FinitePath (lowerArena n),
      p.source = .u ∧ p.target = .t ∧
      p.colors = [.z] ++ w.map XY.toLowerColor ++ [.z] := by
  let i : Fin (n + 1) := ⟨(w.count .x) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  let eFirst : (lowerArena n).edges := ⟨⟨.u, .z, .cycle i⟩, Or.inl ⟨i, rfl⟩⟩
  let eLast : (lowerArena n).edges := ⟨⟨.cycle 0, .z, .t⟩, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
  let pFirst : FinitePath (lowerArena n) :=
    (FinitePath.nil (A := lowerArena n) .u).snoc eFirst
      (FinitePath.target_nil (A := lowerArena n) LowerNode.u).symm
  let pMid : FinitePath (lowerArena n) :=
    ⟨.cycle i, cycleWalkEdges n i w, cycleWalkEdges_valid n i w⟩
  have hFirstMid : pFirst.target = pMid.source := by simp [pFirst, pMid, eFirst]
  have hMidTarget : pMid.target = .cycle 0 := by
    rw [FinitePath.target_eq_edgeListTarget]
    change edgeListTarget (.cycle i) ((cycleWalkEdges n i w).map Subtype.val) = .cycle 0
    rw [cycleWalkEdges_target, predCycle_iter_mod_eq_zero]
  let p01 : FinitePath (lowerArena n) := pFirst.append pMid hFirstMid
  have hLastSrc : eLast.val.source = p01.target := by
    simp [p01, eLast, hMidTarget]
  let p : FinitePath (lowerArena n) := p01.snoc eLast hLastSrc
  refine ⟨p, ?_, ?_, ?_⟩
  · simp [p, p01, pFirst]
  · simp [p, eLast]
  · have hMidCol : pMid.colors = w.map XY.toLowerColor := by
      rw [FinitePath.colors_eq_map]
      exact cycleWalkEdges_colors n i w
    simp [p, p01, pFirst, eFirst, eLast, hMidCol]

private theorem exists_last_split {α : Type*} {P : α → Prop} {l : List α} (h : ∃ x ∈ l, P x) :
    ∃ l₁ x l₂, l = l₁ ++ x :: l₂ ∧ P x ∧ ∀ y ∈ l₂, ¬ P y := by
  classical
  induction l with
  | nil =>
    rcases h with ⟨x, hx, _⟩
    cases hx
  | cons a rest ih =>
    by_cases hrest : ∃ x ∈ rest, P x
    · obtain ⟨l₁, x, l₂, hEq, hx, hno⟩ := ih hrest
      exact ⟨a :: l₁, x, l₂, by simp [hEq], hx, hno⟩
    · push Not at hrest
      rcases h with ⟨x, hx, hPx⟩
      rcases List.mem_cons.mp hx with rfl | hxrest
      · exact ⟨[], x, rest, rfl, hPx, hrest⟩
      · exact absurd hPx (hrest x hxrest)

private theorem cycle_no_reset_spec (n q : ℕ) (hq : 0 < q) (a : Fin (n + 1))
    (es : List (lowerArena n).edges) (u : List XY)
    (hvalid : (lowerArena n).IsValidEdgesFrom (.cycle a) es)
    (hcol : es.map (fun e ↦ e.val.col) = u.map XY.toLowerColor)
    (hno : ∀ e ∈ es, e.val ≠ resetEdge n) (m : Fin q) :
    ∃ b : Fin (n + 1),
      edgeListTarget (.cycle a) (es.map Subtype.val) = .cycle b ∧
      b.val + u.count .x = a.val ∧
      ((lowerMemory n q hq).mtr m es).val = (m.val + u.count .y) % q := by
  induction es generalizing a u m with
  | nil =>
    have hu : u = [] := by
      cases u with
      | nil => rfl
      | cons _ _ => simp at hcol
    subst hu
    exact ⟨a, edgeListTarget_nil _, by simp, by simp [Nat.mod_eq_of_lt m.isLt]⟩
  | cons e rest ih =>
    cases u with
    | nil => simp at hcol
    | cons c u' =>
      simp only [List.map_cons, List.cons.injEq] at hcol
      obtain ⟨hcEq, hcol'⟩ := hcol
      rw [Arena.isValidEdgesFrom_cons] at hvalid
      obtain ⟨hsrc, hvalid'⟩ := hvalid
      have heNo : e.val ≠ resetEdge n := hno e (List.mem_cons_self ..)
      have hno' : ∀ e' ∈ rest, e'.val ≠ resetEdge n :=
        fun e' he' ↦ hno e' (List.mem_cons_of_mem e he')
      cases c with
      | y =>
        obtain ⟨i, hi⟩ := lowerArena_edge_of_col_y e hcEq
        have hia : i = a := by
          have : LowerNode.cycle i = LowerNode.cycle a := by simpa [hi] using hsrc
          injection this
        subst hia
        have htgt : e.val.target = .cycle i := by simp [hi]
        rw [htgt] at hvalid'
        let m₁ : Fin q := (lowerMemory n q hq).tr m e
        have hm₁ : m₁.val = (m.val + 1) % q := by
          simp [m₁, lowerMemory, hi]
        obtain ⟨b, hbTgt, hbX, hbY⟩ := ih i u' hvalid' hcol' hno' m₁
        refine ⟨b, ?_, ?_, ?_⟩
        · simpa [htgt] using hbTgt
        · simpa using hbX
        · change ((lowerMemory n q hq).mtr m₁ rest).val = _
          rw [hbY, hm₁]
          simp only [List.count_cons_self]
          rw [Nat.mod_add_mod]
          congr 1
          omega
      | x =>
        obtain ⟨i, hi⟩ := lowerArena_edge_of_col_x e hcEq
        have hia : i = a := by
          have : LowerNode.cycle i = LowerNode.cycle a := by simpa [hi] using hsrc
          injection this
        subst hia
        have hiPos : 0 < i.val := by
          by_contra h0
          have hi0 : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
          subst hi0
          apply heNo
          rw [hi, predCycle_zero]
          rfl
        have htgt : e.val.target = .cycle (predCycle n i) := by simp [hi]
        rw [htgt] at hvalid'
        let m₁ : Fin q := (lowerMemory n q hq).tr m e
        have hm₁ : m₁ = m := by
          have hy : e.val.col ≠ .y := by simp [hi]
          simp [m₁, lowerMemory, hy, heNo]
        obtain ⟨b, hbTgt, hbX, hbY⟩ := ih (predCycle n i) u' hvalid' hcol' hno' m₁
        refine ⟨b, ?_, ?_, ?_⟩
        · simpa [htgt] using hbTgt
        · rw [predCycle_val_of_pos n hiPos] at hbX
          simp only [List.count_cons_self]
          omega
        · change ((lowerMemory n q hq).mtr m₁ rest).val = _
          rw [hbY, hm₁]
          simp

/-- **Lemma 6(b)** (`lemma:paths`, `main.tex:508`):
Any finite path `p` in `lowerArena n` starting at `u` with `col(p) = z w z` ends at `t` and has
`count(p) = f(w)`. -/
theorem lowerArena_path_zwz_spec (n q : ℕ) (hq : 0 < q) (w : List XY)
    (p : FinitePath (lowerArena n)) (hsrc : p.source = .u)
    (hcol : p.colors = [.z] ++ w.map XY.toLowerColor ++ [.z]) :
    p.target = .t ∧ countOfPath n q hq p = suffixYCountMod n q hq w := by
  have hlen : p.edges.length = w.length + 2 := by
    have := congrArg List.length hcol
    simpa using this
  cases hes : p.edges with
  | nil => simp [hes] at hlen
  | cons e₀ tail =>
    have htail_ne : tail ≠ [] := by
      intro hnil
      simp [hes, hnil] at hlen
    let mid : List (lowerArena n).edges := tail.dropLast
    let eLast : (lowerArena n).edges := tail.getLast htail_ne
    have htailEq : tail = mid ++ [eLast] := (List.dropLast_append_getLast htail_ne).symm
    have hvalid := p.valid
    rw [hsrc, hes, Arena.isValidEdgesFrom_cons] at hvalid
    obtain ⟨he₀Src, hvalidTail⟩ := hvalid
    have hcolList : (e₀ :: (mid ++ [eLast])).map (fun e ↦ e.val.col) =
        .z :: (w.map XY.toLowerColor ++ [.z]) := by
      rw [FinitePath.colors_eq_map, hes, htailEq] at hcol
      simpa using hcol
    simp only [List.map_cons, List.map_append, List.map_nil, List.cons.injEq] at hcolList
    obtain ⟨he₀Col, htailCol⟩ := hcolList
    have hmidLen : mid.length = w.length := by
      have htl : tail.length = mid.length + 1 := by
        simpa using congrArg List.length htailEq
      simp only [hes, List.length_cons] at hlen
      omega
    have hmidCol : mid.map (fun e ↦ e.val.col) = w.map XY.toLowerColor := by
      have htake := congrArg (List.take w.length) htailCol
      have hleft : (mid.map (fun e ↦ e.val.col) ++ [eLast.val.col]).take w.length =
          mid.map (fun e ↦ e.val.col) := by
        rw [List.take_append_of_le_length (by simp [hmidLen]),
          List.take_of_length_le (by simp [hmidLen])]
      have hright : (w.map XY.toLowerColor ++ [LowerColor.z]).take w.length =
          w.map XY.toLowerColor := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [hleft, hright] at htake
      exact htake
    have heLastCol : eLast.val.col = .z := by
      rw [hmidCol] at htailCol
      exact List.singleton_injective (List.append_cancel_left htailCol)
    obtain ⟨j, hj⟩ | hj0 := lowerArena_edge_of_col_z e₀ he₀Col
    · have he₀Tgt : e₀.val.target = .cycle j := by simp [hj]
      rw [htailEq, he₀Tgt, (lowerArena n).isValidEdgesFrom_append] at hvalidTail
      obtain ⟨hvalidMid, hvalidLast⟩ := hvalidTail
      rw [Arena.isValidEdgesFrom_cons] at hvalidLast
      obtain ⟨heLastSrc, _⟩ := hvalidLast
      have hmidTgtNeU : edgeListTarget (.cycle j) (mid.map Subtype.val) ≠ .u := by
        cases hmid : mid.reverse with
        | nil =>
          have hnil : mid = [] := List.reverse_eq_nil_iff.mp hmid
          simp [hnil]
        | cons eM restM =>
          have hmidEq : mid = restM.reverse ++ [eM] := by
            have := congrArg List.reverse hmid
            simpa using this
          rw [hmidEq, List.map_append, List.map_singleton, edgeListTarget_append_singleton]
          exact lowerArena_edge_target_ne_u eM
      have heLastEq : eLast.val = ⟨.cycle 0, .z, .t⟩ := by
        rcases lowerArena_edge_of_col_z eLast heLastCol with ⟨k, hk⟩ | hk
        · exact absurd (heLastSrc.symm.trans (by simp [hk])) hmidTgtNeU
        · exact hk
      have hmidTgt : edgeListTarget (.cycle j) (mid.map Subtype.val) = .cycle 0 := by
        rw [← heLastSrc, heLastEq]
      have hpTgt : p.target = .t := by
        rw [FinitePath.target_eq_edgeListTarget]
        simp [hes, htailEq, heLastEq]
      have hcountMid : countOfPath n q hq p = (lowerMemory n q hq).mtr ⟨0, hq⟩ mid := by
        unfold countOfPath
        rw [hes, htailEq]
        have he₀Tr : (lowerMemory n q hq).tr (lowerMemory n q hq).start e₀ = ⟨0, hq⟩ := by
          simp [lowerMemory, hj, resetEdge]
        have heLastTr : ∀ m : Fin q, (lowerMemory n q hq).tr m eLast = m := fun m ↦ by
          simp [lowerMemory, heLastEq, resetEdge]
        change ((e₀ :: (mid ++ [eLast])).foldl (lowerMemory n q hq).tr (lowerMemory n q hq).start) =
          (lowerMemory n q hq).mtr ⟨0, hq⟩ mid
        rw [List.foldl_cons, he₀Tr, List.foldl_append, List.foldl_cons, List.foldl_nil, heLastTr]
        rfl
      refine ⟨hpTgt, ?_⟩
      rw [hcountMid]
      ext
      by_cases hreset : ∃ e ∈ mid, e.val = resetEdge n
      · obtain ⟨es₁, er, es₂, hmidSplit, her, hno₂⟩ := exists_last_split hreset
        have hlenSplit : w.length = es₁.length + 1 + es₂.length := by
          have := congrArg List.length hmidSplit
          simp only [List.length_append, List.length_cons] at this
          omega
        let u₁ : List XY := w.take es₁.length
        let u₂ : List XY := w.drop (es₁.length + 1)
        have hlt : es₁.length < w.length := by omega
        have hwSplit : w = u₁ ++ w[es₁.length] :: u₂ := by
          simp [u₁, u₂, List.getElem_cons_drop]
        have hu₁Len : u₁.length = es₁.length := by simp [u₁]; omega
        have hcolSplit :
            (es₁.map (fun e ↦ e.val.col)) ++ er.val.col :: (es₂.map (fun e ↦ e.val.col)) =
              (u₁.map XY.toLowerColor) ++
                (w[es₁.length]).toLowerColor :: (u₂.map XY.toLowerColor) := by
          have h1 : mid.map (fun e ↦ e.val.col) =
              es₁.map (fun e ↦ e.val.col) ++ er.val.col :: es₂.map (fun e ↦ e.val.col) := by
            rw [hmidSplit, List.map_append, List.map_cons]
          have h2 : w.map XY.toLowerColor =
              u₁.map XY.toLowerColor ++
                (w[es₁.length]).toLowerColor :: u₂.map XY.toLowerColor := by
            conv_lhs => rw [hwSplit]
            rw [List.map_append, List.map_cons]
          rw [← h1, ← h2, hmidCol]
        have hcolU₁ : es₁.map (fun e ↦ e.val.col) = u₁.map XY.toLowerColor := by
          have h := congrArg (List.take es₁.length) hcolSplit
          have hl : (es₁.map (fun e ↦ e.val.col) ++
              er.val.col :: es₂.map (fun e ↦ e.val.col)).take es₁.length =
              es₁.map (fun e ↦ e.val.col) := by
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have hr : (u₁.map XY.toLowerColor ++
              (w[es₁.length]).toLowerColor :: u₂.map XY.toLowerColor).take es₁.length =
              u₁.map XY.toLowerColor := by
            rw [List.take_append_of_le_length (by simp [hu₁Len]),
              List.take_of_length_le (by simp [hu₁Len])]
          rw [hl, hr] at h
          exact h
        rw [hcolU₁] at hcolSplit
        have htailSplit := List.append_cancel_left hcolSplit
        simp only [List.cons.injEq] at htailSplit
        obtain ⟨hcx, hcol₂⟩ := htailSplit
        have hwx : w[es₁.length] = XY.x := by
          apply XY.toLowerColor_injective
          rw [← hcx, her]
          rfl
        rw [hwx] at hwSplit
        rw [hmidSplit, (lowerArena n).isValidEdgesFrom_append] at hvalidMid
        obtain ⟨_, hvalidR⟩ := hvalidMid
        rw [Arena.isValidEdgesFrom_cons] at hvalidR
        obtain ⟨_, hvalid₂⟩ := hvalidR
        have herTgt : er.val.target = .cycle (Fin.last n) := by simp [her, resetEdge]
        rw [herTgt] at hvalid₂
        obtain ⟨b, hbTgt, hbX, hbY⟩ :=
          cycle_no_reset_spec n q hq (Fin.last n) es₂ u₂ hvalid₂ hcol₂ hno₂ ⟨0, hq⟩
        have hb0 : b = 0 := by
          rw [hmidSplit, List.map_append, List.map_cons, edgeListTarget_append,
            edgeListTarget_cons, herTgt, hbTgt] at hmidTgt
          injection hmidTgt
        subst hb0
        have hu₂X : u₂.count .x = n := by simpa using hbX
        have hsuf : suffixAfterNthX n w = u₂ := by
          rw [hwSplit]
          exact suffixAfterNthX_append_x n u₁ u₂ hu₂X
        have hmtrReset : (lowerMemory n q hq).mtr ⟨0, hq⟩ mid =
            (lowerMemory n q hq).mtr ⟨0, hq⟩ es₂ := by
          rw [hmidSplit, FLTS.mtr_append_eq]
          change (lowerMemory n q hq).mtr
            ((lowerMemory n q hq).tr ((lowerMemory n q hq).mtr ⟨0, hq⟩ es₁) er) es₂ = _
          have htrR :
              (lowerMemory n q hq).tr ((lowerMemory n q hq).mtr ⟨0, hq⟩ es₁) er = ⟨0, hq⟩ := by
            simp [lowerMemory, her, resetEdge]
          rw [htrR]
        rw [hmtrReset, hbY]
        simp [suffixYCountMod, hsuf]
      · push Not at hreset
        obtain ⟨b, hbTgt, hbX, hbY⟩ :=
          cycle_no_reset_spec n q hq j mid w hvalidMid hmidCol hreset ⟨0, hq⟩
        have hb0 : b = 0 := by
          rw [hbTgt] at hmidTgt
          injection hmidTgt
        subst hb0
        have hwX : w.count .x ≤ n := by
          have : w.count .x = j.val := by simpa using hbX
          omega
        have hsuf : suffixAfterNthX n w = w := suffixAfterNthX_of_count_le n w hwX
        rw [hbY]
        simp [suffixYCountMod, hsuf]
    · simp [hj0] at he₀Src

private theorem lowerStrategy_prefix_cd_iff (n q : ℕ) (hq : 0 < q) (w : List XY)
    (hcol : LowerColor) (hcd : hcol = .c ∨ hcol = .d)
    (α : ωSequence LowerColor) (hα : α ∈ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u)
    (hpref : α.take (w.length + 3) = [.z] ++ w.map XY.toLowerColor ++ [.z, hcol]) :
    hcol = .c ↔ suffixYCountMod n q hq w = ⟨0, hq⟩ := by
  obtain ⟨P, hPsrc, hPCons, rfl⟩ := (Arena.mem_colorsFrom_iff _ _ _).mp hα
  let p₁ : FinitePath (lowerArena n) := P.prefixPath (w.length + 2)
  have hp₁Col : p₁.colors = [.z] ++ w.map XY.toLowerColor ++ [.z] := by
    have htake : (P.colors.take (w.length + 3)).take (w.length + 2) =
        P.colors.take (w.length + 2) := by
      rw [ωSequence.take_take, Nat.min_eq_right (Nat.le_succ _)]
    rw [InfPath.prefixPath_colors, ← htake, hpref]
    have hsplit : ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z, hcol]) =
        ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z]) ++ [hcol] := by simp
    rw [hsplit, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  obtain ⟨hp₁Tgt, hp₁Cnt⟩ :=
    lowerArena_path_zwz_spec n q hq w p₁ (by simpa [p₁] using hPsrc) hp₁Col
  have hp₁P0 : p₁.target ∈ (lowerArena n).player0 := hp₁Tgt
  have hEdgeEq : P.edges (w.length + 2) = (lowerStrategy n q hq).move p₁ hp₁P0 :=
    (InfPath.isConsistent_iff P _).mp hPCons (w.length + 2) hp₁P0
  have hEdgeCol : (P.edges (w.length + 2)).val.col = hcol := by
    have hget := congrArg (fun l : List LowerColor ↦ l[w.length + 2]?) hpref
    rw [ωSequence.getElem?_take_succ] at hget
    have hrhs : ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z, hcol])[w.length + 2]? =
        some hcol := by
      have hsplit : ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z, hcol]) =
          ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z]) ++ [hcol] := by simp
      rw [hsplit]
      have hlen : ([LowerColor.z] ++ w.map XY.toLowerColor ++ [LowerColor.z]).length =
          w.length + 2 := by simp
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    rw [hrhs, Option.some.injEq, InfPath.colors_apply] at hget
    exact hget
  have hMoveCol : ((lowerStrategy n q hq).move p₁ hp₁P0).val.col =
      if (countOfPath n q hq p₁).val = 0 then .c else .d := by
    simp only [lowerStrategy, Strategy.ofMemory_move, countOfPath, lowerNext]
    by_cases h0 : ((lowerMemory n q hq).mtr (lowerMemory n q hq).start p₁.edges).val = 0
    · simp [h0, edgeTToC]
    · simp [h0, edgeTToD]
  rw [hEdgeEq, hMoveCol, hp₁Cnt] at hEdgeCol
  split_ifs at hEdgeCol with h0
  · subst hEdgeCol
    simp [Fin.ext_iff, h0]
  · subst hEdgeCol
    constructor
    · intro hc; cases hc
    · intro hzero
      exact absurd (congrArg Fin.val hzero) h0

/-- **Corollary 7(a)** (`cor:prefix`, `main.tex:528-531`):
If `z w z c` is a prefix of some color sequence in `col(S₁, u)`, then `f(w) = 0`. -/
theorem lowerStrategy_prefix_c_imp_zero (n q : ℕ) (hq : 0 < q) (w : List XY)
    (α : ωSequence LowerColor) (hα : α ∈ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u)
    (hpref : α.take (w.length + 3) = [.z] ++ w.map XY.toLowerColor ++ [.z, .c]) :
    suffixYCountMod n q hq w = ⟨0, hq⟩ :=
  (lowerStrategy_prefix_cd_iff n q hq w .c (Or.inl rfl) α hα hpref).mp rfl

/-- **Corollary 7(b)** (`cor:prefix`, `main.tex:528-531`):
If `z w z d` is a prefix of some color sequence in `col(S₁, u)`, then `f(w) ≠ 0`. -/
theorem lowerStrategy_prefix_d_imp_ne_zero (n q : ℕ) (hq : 0 < q) (w : List XY)
    (α : ωSequence LowerColor) (hα : α ∈ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u)
    (hpref : α.take (w.length + 3) = [.z] ++ w.map XY.toLowerColor ++ [.z, .d]) :
    suffixYCountMod n q hq w ≠ ⟨0, hq⟩ := by
  intro h0
  have hcd := (lowerStrategy_prefix_cd_iff n q hq w .d (Or.inr rfl) α hα hpref).mpr h0
  cases hcd

end PathsLemma

section LowerBoundProof

/-- **Definition 3** (`main.tex:542-545`):
`g(i₁, ..., iₙ) = x y^{i₁} x y^{i₂} ... x y^{iₙ} ∈ {x, y}*`. -/
def lowerWord (n q : ℕ) (κ : Fin n → Fin q) : List XY :=
  (List.finRange n).flatMap (fun j ↦ .x :: List.replicate (κ j).val .y)

private theorem flatMap_xy_count_x {n q : ℕ} (κ : Fin n → Fin q) (l : List (Fin n)) :
    (l.flatMap (fun j ↦ XY.x :: List.replicate (κ j).val XY.y)).count XY.x = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.cons_append, List.count_cons_self, List.count_append,
      List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.zero_add, ih,
      List.length_cons]

private theorem flatMap_xy_count_y {n q : ℕ} (κ : Fin n → Fin q) (l : List (Fin n)) :
    (l.flatMap (fun j ↦ XY.x :: List.replicate (κ j).val XY.y)).count XY.y =
      (l.map (fun j ↦ (κ j).val)).sum := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.cons_append,
      List.count_cons_of_ne (by decide : XY.x ≠ XY.y), List.count_append, List.count_replicate,
      beq_self_eq_true, ↓reduceIte, ih, List.map_cons, List.sum_cons]

private theorem lowerWord_split_at {n q : ℕ} (κ : Fin n → Fin q) (k : Fin n) :
    lowerWord n q κ =
      ((List.finRange n).take k.val).flatMap (fun j ↦ XY.x :: List.replicate (κ j).val XY.y) ++
      XY.x :: (List.replicate (κ k).val XY.y ++
        ((List.finRange n).drop (k.val + 1)).flatMap
          (fun j ↦ XY.x :: List.replicate (κ j).val XY.y)) := by
  have hlt : k.val < (List.finRange n).length := by simp
  have hget : (List.finRange n)[k.val] = k := by simp
  have hsplit : List.finRange n =
      (List.finRange n).take k.val ++ k :: (List.finRange n).drop (k.val + 1) := by
    conv_lhs => rw [← List.take_append_drop k.val (List.finRange n)]
    rw [← List.getElem_cons_drop hlt, hget]
  unfold lowerWord
  conv_lhs => rw [hsplit]
  simp [List.flatMap_append]

/-- **Lemma 9** (`lemma:word`, `main.tex:554-557`):
For any `κ₁ ≠ κ₂ : Fin n → Fin q`, there exists `w ∈ {x, y}*` such that
`f(g(κ₁) w) = 0` and `f(g(κ₂) w) ≠ 0`. -/
theorem lowerWord_exists_separating_suffix (n q : ℕ) (hq : 0 < q)
    (κ₁ κ₂ : Fin n → Fin q) (hne : κ₁ ≠ κ₂) :
    ∃ w : List XY,
      suffixYCountMod n q hq (lowerWord n q κ₁ ++ w) = ⟨0, hq⟩ ∧
      suffixYCountMod n q hq (lowerWord n q κ₂ ++ w) ≠ ⟨0, hq⟩ := by
  classical
  let diff : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ κ₁ j ≠ κ₂ j)
  have hdiff : diff.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext j
    by_contra hj
    have hmem : j ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty j hmem
  let k : Fin n := diff.max' hdiff
  have hkDiff : κ₁ k ≠ κ₂ k := (Finset.mem_filter.mp (Finset.max'_mem diff hdiff)).2
  have htailEq : ∀ j ∈ (List.finRange n).drop (k.val + 1), κ₁ j = κ₂ j := by
    intro j hj
    rw [List.mem_iff_getElem] at hj
    obtain ⟨m, hm, rfl⟩ := hj
    have hlt : k.val + 1 + m < n := by
      simp only [List.length_drop, List.length_finRange] at hm
      omega
    have hval : ((List.finRange n).drop (k.val + 1))[m].val = k.val + 1 + m := by
      simp [List.getElem_drop]
    have hgt : k < ((List.finRange n).drop (k.val + 1))[m] := by
      rw [Fin.lt_def, hval]
      omega
    by_contra hne_j
    have hmem : ((List.finRange n).drop (k.val + 1))[m] ∈ diff :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j⟩
    have hle := Finset.le_max' diff _ hmem
    exact absurd hgt (not_lt.mpr hle)
  let tailSum₁ : ℕ :=
    (((List.finRange n).drop (k.val + 1)).map (fun j ↦ (κ₁ j).val)).sum
  let tailSum₂ : ℕ :=
    (((List.finRange n).drop (k.val + 1)).map (fun j ↦ (κ₂ j).val)).sum
  have htailSumEq : tailSum₁ = tailSum₂ := by
    dsimp [tailSum₁, tailSum₂]
    congr 1
    exact List.map_congr_left fun j hj ↦ congrArg Fin.val (htailEq j hj)
  let r : ℕ := (q - ((κ₁ k).val + tailSum₁) % q) % q
  let w : List XY := List.replicate (k.val + 1) .x ++ List.replicate r .y
  have hsufVal : ∀ κ : Fin n → Fin q,
      (suffixYCountMod n q hq (lowerWord n q κ ++ w)).val =
        ((κ k).val +
          (((List.finRange n).drop (k.val + 1)).map (fun j ↦ (κ j).val)).sum + r) % q := by
    intro κ
    have hsplit : lowerWord n q κ ++ w =
        ((List.finRange n).take k.val).flatMap (fun j ↦ XY.x :: List.replicate (κ j).val XY.y) ++
        XY.x :: (List.replicate (κ k).val XY.y ++
          ((List.finRange n).drop (k.val + 1)).flatMap
            (fun j ↦ XY.x :: List.replicate (κ j).val XY.y) ++
          w) := by
      rw [lowerWord_split_at κ k]
      simp [List.append_assoc]
    have hcntX : (List.replicate (κ k).val XY.y ++
        ((List.finRange n).drop (k.val + 1)).flatMap
          (fun j ↦ XY.x :: List.replicate (κ j).val XY.y) ++
        w).count XY.x = n := by
      simp only [w, List.count_append, flatMap_xy_count_x, List.length_drop, List.length_finRange,
        List.count_replicate, beq_iff_eq, reduceCtorEq, ↓reduceIte, beq_self_eq_true]
      omega
    have hsuf := suffixAfterNthX_append_x n
      (((List.finRange n).take k.val).flatMap (fun j ↦ XY.x :: List.replicate (κ j).val XY.y))
      _ hcntX
    rw [← hsplit] at hsuf
    simp only [suffixYCountMod, hsuf]
    congr 1
    simp only [w, List.count_append, flatMap_xy_count_y, List.count_replicate, beq_self_eq_true,
      ↓reduceIte, beq_iff_eq, reduceCtorEq]
    omega
  have hzero₁ : ((κ₁ k).val + tailSum₁ + r) % q = 0 := by
    have hmodlt : ((κ₁ k).val + tailSum₁) % q < q := Nat.mod_lt _ hq
    calc
      ((κ₁ k).val + tailSum₁ + r) % q
          = (((κ₁ k).val + tailSum₁) % q + (q - ((κ₁ k).val + tailSum₁) % q) % q) % q := by
              rw [Nat.mod_add_mod]
      _ = (((κ₁ k).val + tailSum₁) % q + (q - ((κ₁ k).val + tailSum₁) % q)) % q := by
            rw [Nat.add_mod_mod]
      _ = q % q := by congr 1; omega
      _ = 0 := Nat.mod_self q
  refine ⟨w, ?_, ?_⟩
  · ext
    rw [hsufVal κ₁]
    exact hzero₁
  · intro hzero
    have h2 : ((κ₂ k).val + tailSum₁ + r) % q = 0 := by
      have hz := congrArg Fin.val hzero
      rw [hsufVal κ₂] at hz
      simpa [tailSum₂, htailSumEq] using hz
    have hmodEq : (κ₁ k).val + (tailSum₁ + r) ≡ (κ₂ k).val + (tailSum₁ + r) [MOD q] := by
      change ((κ₁ k).val + (tailSum₁ + r)) % q = ((κ₂ k).val + (tailSum₁ + r)) % q
      rw [← Nat.add_assoc, ← Nat.add_assoc, hzero₁, h2]
    have hvalEq : (κ₁ k).val ≡ (κ₂ k).val [MOD q] :=
      Nat.ModEq.add_right_cancel' (tailSum₁ + r) hmodEq
    change (κ₁ k).val % q = (κ₂ k).val % q at hvalEq
    rw [Nat.mod_eq_of_lt (κ₁ k).isLt, Nat.mod_eq_of_lt (κ₂ k).isLt] at hvalEq
    exact hkDiff (Fin.ext hvalEq)

private theorem path_consistent_of_colors_ne_cd {n : ℕ} (p : FinitePath (lowerArena n))
    (S : Strategy (lowerArena n)) (hcd : ∀ col ∈ p.colors, col ≠ .c ∧ col ≠ .d) :
    p.IsConsistent S := by
  rw [FinitePath.isConsistent_iff]
  intro i hi hv
  have hcolMem : p.edges[i].val.col ∈ p.colors := by
    rw [FinitePath.colors_eq_map]
    exact List.mem_map.mpr ⟨p.edges[i], List.getElem_mem hi, rfl⟩
  have ⟨hc, hd⟩ := hcd _ hcolMem
  have hsrcNe : p.edges[i].val.source ≠ .t := lowerArena_source_ne_t_of_col_ne_cd _ hc hd
  rw [p.getElem_source hi] at hsrcNe
  exact absurd hv hsrcNe

/-- **Lemma 8** (`lemma:different`, `main.tex:547-550`):
For any chromatic memory structure `mem` (with color transition `σ`) implementing a strategy `S₂`
with `col(S₂, u) ⊆ col(S₁, u)`, distinct tuples `κ₁ ≠ κ₂ : Fin n → Fin q` drive `σ` from
`mem.start` to distinct states on `z g(κ₁)` and `z g(κ₂)`. -/
theorem lowerWord_chromatic_states_ne (n q : ℕ) (hq : 0 < q)
    {M : Type*} (mem : MemoryStructure (lowerArena n) M) (σ : M → LowerColor → M)
    (hσ : ∀ (m : M) (e : (lowerArena n).edges), mem.tr m e = σ m e.val.col)
    (S₂ : Strategy (lowerArena n)) (hS₂ : S₂.IsMemoryStrategy mem)
    (hsub : (lowerArena n).colorsFrom S₂ .u ⊆ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u)
    (κ₁ κ₂ : Fin n → Fin q) (hne : κ₁ ≠ κ₂) :
    (FLTS.mk σ).mtr mem.start (.z :: (lowerWord n q κ₁).map XY.toLowerColor) ≠
      (FLTS.mk σ).mtr mem.start (.z :: (lowerWord n q κ₂).map XY.toLowerColor) := by
  intro heq
  obtain ⟨w, hw₁, hw₂⟩ := lowerWord_exists_separating_suffix n q hq κ₁ κ₂ hne
  obtain ⟨p₁, hp₁Src, hp₁Tgt, hp₁Col⟩ := lowerArena_exists_path_zwz n (lowerWord n q κ₁ ++ w)
  obtain ⟨p₂, hp₂Src, hp₂Tgt, hp₂Col⟩ := lowerArena_exists_path_zwz n (lowerWord n q κ₂ ++ w)
  have hxyNeCD : ∀ (u : List XY), ∀ col ∈ [.z] ++ u.map XY.toLowerColor ++ [.z],
      col ≠ .c ∧ col ≠ .d := by
    intro u col hmem
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at hmem
    rcases hmem with (rfl | ⟨a, _, rfl⟩) | rfl
    · exact ⟨by decide, by decide⟩
    · cases a <;> exact ⟨by decide, by decide⟩
    · exact ⟨by decide, by decide⟩
  have hp₁Cons : p₁.IsConsistent S₂ :=
    path_consistent_of_colors_ne_cd p₁ S₂ (hp₁Col ▸ hxyNeCD _)
  have hp₂Cons : p₂.IsConsistent S₂ :=
    path_consistent_of_colors_ne_cd p₂ S₂ (hp₂Col ▸ hxyNeCD _)
  have hstateEq : mem.mtr mem.start p₁.edges = mem.mtr mem.start p₂.edges := by
    rw [mem.mtr_eq_foldl_colors hσ, mem.mtr_eq_foldl_colors hσ,
      ← FinitePath.colors_eq_map, ← FinitePath.colors_eq_map]
    have hsplit₁ : p₁.colors =
        (.z :: (lowerWord n q κ₁).map XY.toLowerColor) ++ (w.map XY.toLowerColor ++ [.z]) := by
      simp [hp₁Col]
    have hsplit₂ : p₂.colors =
        (.z :: (lowerWord n q κ₂).map XY.toLowerColor) ++ (w.map XY.toLowerColor ++ [.z]) := by
      simp [hp₂Col]
    rw [hsplit₁, hsplit₂]
    calc
      (FLTS.mk σ).mtr mem.start
          ((.z :: (lowerWord n q κ₁).map XY.toLowerColor) ++ (w.map XY.toLowerColor ++ [.z]))
          = (FLTS.mk σ).mtr
              ((FLTS.mk σ).mtr mem.start (.z :: (lowerWord n q κ₁).map XY.toLowerColor))
              (w.map XY.toLowerColor ++ [.z]) := FLTS.mtr_append_eq
      _ = (FLTS.mk σ).mtr
              ((FLTS.mk σ).mtr mem.start (.z :: (lowerWord n q κ₂).map XY.toLowerColor))
              (w.map XY.toLowerColor ++ [.z]) := by rw [heq]
      _ = (FLTS.mk σ).mtr mem.start
              ((.z :: (lowerWord n q κ₂).map XY.toLowerColor) ++
                (w.map XY.toLowerColor ++ [.z])) := FLTS.mtr_append_eq.symm
  have hp₁P0 : p₁.target ∈ (lowerArena n).player0 := hp₁Tgt
  have hp₂P0 : p₂.target ∈ (lowerArena n).player0 := hp₂Tgt
  have hmoveEq : S₂.move p₁ hp₁P0 = S₂.move p₂ hp₂P0 :=
    Strategy.move_eq_of_isMemoryStrategy hS₂ hp₁P0 hp₂P0 (hp₁Tgt.trans hp₂Tgt.symm) hstateEq
  let e : (lowerArena n).edges := S₂.move p₁ hp₁P0
  have heSrc₁ : e.val.source = p₁.target := S₂.move_source p₁ hp₁P0
  have heSrc₂ : e.val.source = p₂.target := by
    change (S₂.move p₁ hp₁P0).val.source = p₂.target
    rw [hmoveEq]
    exact S₂.move_source p₂ hp₂P0
  have heSrcT : e.val.source = .t := heSrc₁.trans hp₁Tgt
  have hprefixOf : ∀ (p : FinitePath (lowerArena n)) (hSrc : p.source = .u)
      (hCons : p.IsConsistent S₂) (hP0 : p.target ∈ (lowerArena n).player0)
      (hMove : e = S₂.move p hP0) (hESrc : e.val.source = p.target),
      ∃ α ∈ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u,
        α.take (p.colors.length + 1) = p.colors ++ [e.val.col] := by
    intro p hSrc hCons hP0 hMove hESrc
    have hsnocCons : (p.snoc e hESrc).IsConsistent S₂ :=
      (FinitePath.isConsistent_snoc_iff p e hESrc S₂).mpr ⟨hCons, fun _ ↦ hMove⟩
    obtain ⟨P, hPSrc, hPCons, hPPref⟩ :=
      (p.snoc e hESrc).exists_infPath_consistent_extending S₂ hsnocCons
    have hPInS₂ : P.colors ∈ (lowerArena n).colorsFrom S₂ .u :=
      (Arena.mem_colorsFrom_iff S₂ .u P.colors).mpr
        ⟨P, by simpa [hSrc] using hPSrc, hPCons, rfl⟩
    refine ⟨P.colors, hsub hPInS₂, ?_⟩
    have hcolEq := congrArg FinitePath.colors hPPref
    simpa using hcolEq
  rcases lowerArena_edge_of_source_t e heSrcT with heC | heD
  · obtain ⟨α, hα, hpref⟩ := hprefixOf p₂ hp₂Src hp₂Cons hp₂P0 hmoveEq heSrc₂
    have hcolC : e.val.col = .c := by simp [heC]
    have hlen₂ : p₂.colors.length + 1 = (lowerWord n q κ₂ ++ w).length + 3 := by
      simp [hp₂Col]
      omega
    rw [hlen₂, hp₂Col, hcolC] at hpref
    have hpref' : α.take ((lowerWord n q κ₂ ++ w).length + 3) =
        [.z] ++ (lowerWord n q κ₂ ++ w).map XY.toLowerColor ++ [.z, .c] := by
      simpa [List.append_assoc] using hpref
    exact hw₂ (lowerStrategy_prefix_c_imp_zero n q hq (lowerWord n q κ₂ ++ w) α hα hpref')
  · obtain ⟨α, hα, hpref⟩ := hprefixOf p₁ hp₁Src hp₁Cons hp₁P0 rfl heSrc₁
    have hcolD : e.val.col = .d := by simp [heD]
    have hlen₁ : p₁.colors.length + 1 = (lowerWord n q κ₁ ++ w).length + 3 := by
      simp [hp₁Col]
      omega
    rw [hlen₁, hp₁Col, hcolD] at hpref
    have hpref' : α.take ((lowerWord n q κ₁ ++ w).length + 3) =
        [.z] ++ (lowerWord n q κ₁ ++ w).map XY.toLowerColor ++ [.z, .d] := by
      simpa [List.append_assoc] using hpref
    exact (lowerStrategy_prefix_d_imp_ne_zero n q hq (lowerWord n q κ₁ ++ w) α hα hpref') hw₁

/-- Concrete version of **Theorem 5** (`thm:lower_bound`, `main.tex:350-353`) on `lowerArena n`
and `lowerStrategy n q hq`: any chromatic `Q`-state strategy `S₂` with
`col(S₂, u) ⊆ col(S₁, u)` satisfies `q^n ≤ Q`. -/
theorem lowerArena_chromatic_state_lower_bound (n q : ℕ) (hq : 0 < q)
    {Q : ℕ} (S₂ : Strategy (lowerArena n)) (hS₂ : S₂.IsChromaticStateStrategy Q)
    (hsub : (lowerArena n).colorsFrom S₂ .u ⊆ (lowerArena n).colorsFrom (lowerStrategy n q hq) .u) :
    q ^ n ≤ Q := by
  obtain ⟨mem, hchr, hmem⟩ := (Strategy.isChromaticStateStrategy_iff_fin S₂ Q).mp hS₂
  obtain ⟨σ, hσ⟩ := (MemoryStructure.isChromatic_iff mem).mp hchr
  let φ : (Fin n → Fin q) → Fin Q := fun κ ↦
    (FLTS.mk σ).mtr mem.start (.z :: (lowerWord n q κ).map XY.toLowerColor)
  have hinj : Function.Injective φ := by
    intro κ₁ κ₂ hφ
    by_contra hne
    exact lowerWord_chromatic_states_ne n q hq mem σ hσ S₂ hmem hsub κ₁ κ₂ hne hφ
  have hcard := Fintype.card_le_of_injective φ hinj
  simpa using hcard

/-- **Theorem 5** (`thm:lower_bound`, `main.tex:350-353`):
For any `n ∈ ℕ` and `q ∈ ℤ⁺` (generalizing `n, q ∈ ℤ⁺`), there exists an arena `A` with `n + 3`
nodes, a node `u`, and a `q`-state Player 0 strategy `S₁` in `A` such that any chromatic `Q`-state
Player 0 strategy `S₂` satisfying `col(S₂, u) ⊆ col(S₁, u)` requires `Q ≥ q^n`. -/
theorem exists_arena_chromatic_state_lower_bound {n q : ℕ} (hq : 0 < q) :
    ∃ (V C : Type) (A : Arena V C) (u : V) (S₁ : Strategy A),
      Nat.card V = n + 3 ∧ S₁.IsStateStrategy q ∧
      ∀ (Q : ℕ) (S₂ : Strategy A),
        S₂.IsChromaticStateStrategy Q →
        A.colorsFrom S₂ u ⊆ A.colorsFrom S₁ u →
        q ^ n ≤ Q :=
  ⟨LowerNode n, LowerColor, lowerArena n, .u, lowerStrategy n q hq,
    card_lowerNode n, lowerStrategy_isStateStrategy n q hq,
    fun _ S₂ hS₂ hsub ↦ lowerArena_chromatic_state_lower_bound n q hq S₂ hS₂ hsub⟩

/-- Section 1.2 observation (`main.tex:129`): no 2-state deterministic automaton over `{0, 1}`
distinguishes the words `0011` and `0011001111`. -/
theorem two_state_automaton_not_distinguish_example (da : Cslib.Automata.DA (Fin 2) Bool) :
    da.mtr da.start [false, false, true, true] =
      da.mtr da.start [false, false, true, true, false, false, true, true, true, true] := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hpow : ∀ (f : Fin 2 → Fin 2) (s : Fin 2), f (f (f (f s))) = f (f s) := by
    intro f s
    fin_cases s <;>
    · rcases hfin2 (f 0) with h0 | h0 <;> rcases hfin2 (f 1) with h1 | h1 <;> simp [h0, h1]
  let f₀ : Fin 2 → Fin 2 := fun s ↦ da.tr s false
  let f₁ : Fin 2 → Fin 2 := fun s ↦ da.tr s true
  change f₁ (f₁ (f₀ (f₀ da.start))) =
    f₁ (f₁ (f₁ (f₁ (f₀ (f₀ (f₁ (f₁ (f₀ (f₀ da.start)))))))))
  have hcase : (∀ s, f₁ (f₁ s) = s) ∨ (∃ b, ∀ s, f₁ s = b) := by
    rcases hfin2 (f₁ 0) with h0 | h0 <;> rcases hfin2 (f₁ 1) with h1 | h1
    · exact Or.inr ⟨0, fun s ↦ by fin_cases s <;> simp [h0, h1]⟩
    · exact Or.inl fun s ↦ by fin_cases s <;> simp [h0, h1]
    · exact Or.inl fun s ↦ by fin_cases s <;> simp [h0, h1]
    · exact Or.inr ⟨1, fun s ↦ by fin_cases s <;> simp [h0, h1]⟩
  rcases hcase with hid | ⟨b, hconst⟩
  · simp [hid, hpow f₀]
  · simp [hconst]

end LowerBoundProof

end Papers.arxiv_2201_09297
