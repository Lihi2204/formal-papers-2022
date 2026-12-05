/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Bożyk, Oscar Defrain, Karolina
   Okrasa, Michał Pilipczuk, "On digraphs without onion star immersions", arXiv:2211.15477 (v1),
   https://arxiv.org/abs/2211.15477v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.DirectedImmersion

/-!
# Counterexample Multidigraph and Simple Path Families for Untrimmed `cla:paths`

This module defines the explicit family of finite loopless multidigraphs
`Papers.arxiv_2211_15477.untrimmedCounterexHom k` (for `k : ℕ`, used with `2 ≤ k`) and proves
that its constituent paths are simple (`ArrowWalk.IsPath`), preparing the refutation in
`Papers.arxiv_2211_15477.ClaimCounterexample` of the literal untrimmed formulation of
`\label{cla:paths}` in `wc-lemma.tex`.

For every `k ≥ 2`, the multidigraph `untrimmedCounterexHom k` contains:
* a root vertex `UntrimmedCounterexVertex.root` (`x`) and a simple path `qWalk` (`Q`) ending at
  `root`;
* `k` outgoing simple paths `untrimmedOutWalk i` (`P_i ∈ S'`) starting at `root`, each crossing
  `qWalk` at `qCrossingArc i : v1 i (k - 1) → qMid i`, whose strict prefix before that crossing is
  `trimmedOutWalk i` (`Pbar_i ∈ Sbar'`);
* `k` incoming simple paths `inWalk j` (`R_j ∈ Q'`) ending at `root`, traversing stage-1 crossing
  arcs `crossArc1 i j : u1 i j → v1 i j` (shared with `trimmedOutWalk i`) followed by stage-2
  crossing arcs `crossArc2 i j : u2 i j → v2 i j` (shared with the untrimmed tail of
  `untrimmedOutWalk i`).

## Main declarations

* `Papers.arxiv_2211_15477.UntrimmedCounterexVertex`,
  `Papers.arxiv_2211_15477.untrimmedCounterexHom`,
  `Papers.arxiv_2211_15477.isLoopless_untrimmedCounterexHom`.
* `Papers.arxiv_2211_15477.qCrossingArc`, `Papers.arxiv_2211_15477.crossArc1`,
  `Papers.arxiv_2211_15477.crossArc2`.
* `Papers.arxiv_2211_15477.qWalk`, `Papers.arxiv_2211_15477.qWalk_isPath`,
  `Papers.arxiv_2211_15477.trimmedOutWalk`, `Papers.arxiv_2211_15477.trimmedOutWalk_isPath`,
  `Papers.arxiv_2211_15477.untrimmedOutWalk`, `Papers.arxiv_2211_15477.untrimmedOutWalk_isPath`,
  `Papers.arxiv_2211_15477.inWalk`, `Papers.arxiv_2211_15477.inWalk_isPath`.

## Source correspondence

* `wc-lemma.tex`, lines 129–137:
  counterexample multidigraph and path-family definitions used in
  `Papers.arxiv_2211_15477.ClaimCounterexample`.

## Formalization notes

Formalization divergence for `wc-lemma.tex`, lines 129–137
(`trimmedQ'(P_1, P_2)` and `\label{cla:paths}`): trimming each `R ∈ Q'` after the `<_R`-latest
arc shared with the *untrimmed* paths `P_1, P_2 ∈ S'` rather than their trimmed prefixes
`Pbar_1, Pbar_2 ∈ Sbar'` allows post-`Q` arcs of `P_1 \ Pbar_1` or `P_2 \ Pbar_2` to eliminate all
crossings between `Sbar'` and `trimmedQ'(P_1, P_2)`.
-/

public section

namespace Papers.arxiv_2211_15477

open TauCeti Finset

/-! ### 1. Counterexample Digraph -/

section Digraph

/-- Vertices of the `k × k` two-layer counterexample multidigraph separating pre-`Q` crossings
from post-`Q` suffix crossings: a common root `root`, pre-`Q` crossing gadgets `(u1 i j, v1 i j)`,
`Q`-crossing intermediates `qMid i`, and post-`Q` untrimmed-tail gadgets `(u2 i j, v2 i j)`. -/
inductive UntrimmedCounterexVertex (k : ℕ) : Type
  | root
  | u1 (i j : Fin k)
  | v1 (i j : Fin k)
  | qMid (i : Fin k)
  | u2 (i j : Fin k)
  | v2 (i j : Fin k)
  deriving DecidableEq

/-- Finiteness of `UntrimmedCounterexVertex k`. -/
instance instFintypeUntrimmedCounterexVertex (k : ℕ) : Fintype (UntrimmedCounterexVertex k) :=
  Fintype.ofEquiv
    (Unit ⊕ (Fin k ⊕ ((Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k))))
    { toFun := fun w ↦ match w with
        | Sum.inl () => .root
        | Sum.inr (Sum.inl i) => .qMid i
        | Sum.inr (Sum.inr (Sum.inl (i, j))) => .u1 i j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => .v1 i j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) => .u2 i j
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))) => .v2 i j
      invFun := fun w ↦ match w with
        | .root => Sum.inl ()
        | .qMid i => Sum.inr (Sum.inl i)
        | .u1 i j => Sum.inr (Sum.inr (Sum.inl (i, j)))
        | .v1 i j => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))
        | .u2 i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
        | .v2 i j => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))
      left_inv := fun w ↦ by
        rcases w with ⟨⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ <;> rfl
      right_inv := fun w ↦ by cases w <;> rfl }

/-- Arrow family of the `k × k` two-layer loopless counterexample multidigraph routing `k`
outgoing paths through pre-`Q` crossing gadgets `(u1 i j, v1 i j)`, unique `Q`-crossing arcs at
`qMid i`, and post-`Q` tail gadgets `(u2 i j, v2 i j)` that also intersect all `k` incoming paths
strictly after their pre-`Q` crossings. -/
@[expose] def untrimmedCounterexHom (k : ℕ) :
    UntrimmedCounterexVertex k → UntrimmedCounterexVertex k → Type
  | .u1 i j, .v1 i' j' => PLift (i = i' ∧ j = j')
  | .u2 i j, .v2 i' j' => PLift (i = i' ∧ j = j')
  | .root, .u1 _ j => PLift (j.val = 0)
  | .v1 i j, .u1 i' j' =>
      PLift ((i = i' ∧ j'.val = j.val + 1) ∨ (j = j' ∧ i'.val = i.val + 1))
  | .v1 i j, .qMid i' => PLift (i = i' ∧ j.val + 1 = k)
  | .qMid i, .u2 i' j' => PLift (i = i' ∧ j'.val = 0)
  | .v2 i j, .u2 i' j' =>
      PLift ((i = i' ∧ j'.val = j.val + 1) ∨ (j = j' ∧ i'.val = i.val + 1))
  | .v1 i j, .u2 i' j' => PLift (i.val + 1 = k ∧ i'.val = 0 ∧ j = j')
  | .v2 i _, .root => PLift (i.val + 1 = k)
  | .qMid i, .v1 i' j' => PLift (i'.val = i.val + 1 ∧ j'.val + 1 = k)
  | .qMid i, .root => PLift (i.val + 1 = k)
  | _, _ => Empty

/-- Finiteness of the arc types of `untrimmedCounterexHom k`. -/
instance instFintypeUntrimmedCounterexHom (k : ℕ) :
    ∀ u w : UntrimmedCounterexVertex k, Fintype (untrimmedCounterexHom k u w)
  | .u1 _ _, .v1 _ _ | .u2 _ _, .v2 _ _ | .root, .u1 _ _ | .v1 _ _, .u1 _ _
  | .v1 _ _, .qMid _ | .qMid _, .u2 _ _ | .v2 _ _, .u2 _ _ | .v1 _ _, .u2 _ _
  | .v2 _ _, .root | .qMid _, .v1 _ _ | .qMid _, .root => inferInstanceAs (Fintype (PLift _))
  | .root, .root | .root, .v1 _ _ | .root, .qMid _ | .root, .u2 _ _ | .root, .v2 _ _
  | .u1 _ _, .root | .u1 _ _, .u1 _ _ | .u1 _ _, .qMid _ | .u1 _ _, .u2 _ _ | .u1 _ _, .v2 _ _
  | .v1 _ _, .root | .v1 _ _, .v1 _ _ | .v1 _ _, .v2 _ _
  | .qMid _, .qMid _ | .qMid _, .u1 _ _ | .qMid _, .v2 _ _
  | .u2 _ _, .root | .u2 _ _, .u1 _ _ | .u2 _ _, .v1 _ _ | .u2 _ _, .qMid _ | .u2 _ _, .u2 _ _
  | .v2 _ _, .u1 _ _ | .v2 _ _, .v1 _ _ | .v2 _ _, .qMid _ | .v2 _ _, .v2 _ _ =>
      inferInstanceAs (Fintype Empty)

/-- Decidable equality on the arc types of `untrimmedCounterexHom k`. -/
instance instDecidableEqUntrimmedCounterexHom (k : ℕ) :
    ∀ u w : UntrimmedCounterexVertex k, DecidableEq (untrimmedCounterexHom k u w)
  | .u1 _ _, .v1 _ _ | .u2 _ _, .v2 _ _ | .root, .u1 _ _ | .v1 _ _, .u1 _ _
  | .v1 _ _, .qMid _ | .qMid _, .u2 _ _ | .v2 _ _, .u2 _ _ | .v1 _ _, .u2 _ _
  | .v2 _ _, .root | .qMid _, .v1 _ _ | .qMid _, .root => fun ⟨_⟩ ⟨_⟩ ↦ isTrue rfl
  | .root, .root | .root, .v1 _ _ | .root, .qMid _ | .root, .u2 _ _ | .root, .v2 _ _
  | .u1 _ _, .root | .u1 _ _, .u1 _ _ | .u1 _ _, .qMid _ | .u1 _ _, .u2 _ _ | .u1 _ _, .v2 _ _
  | .v1 _ _, .root | .v1 _ _, .v1 _ _ | .v1 _ _, .v2 _ _
  | .qMid _, .qMid _ | .qMid _, .u1 _ _ | .qMid _, .v2 _ _
  | .u2 _ _, .root | .u2 _ _, .u1 _ _ | .u2 _ _, .v1 _ _ | .u2 _ _, .qMid _ | .u2 _ _, .u2 _ _
  | .v2 _ _, .u1 _ _ | .v2 _ _, .v1 _ _ | .v2 _ _, .qMid _ | .v2 _ _, .v2 _ _ =>
      inferInstanceAs (DecidableEq Empty)

/-- The counterexample digraph `untrimmedCounterexHom k` is loopless. -/
theorem isLoopless_untrimmedCounterexHom (k : ℕ) : IsLoopless (untrimmedCounterexHom k) :=
  (isLoopless_iff _).2 fun w ↦
    ⟨match w with | .root | .u1 _ _ | .v1 _ _ | .qMid _ | .u2 _ _ | .v2 _ _ => Empty.elim⟩

end Digraph

/-! ### 2. Path Families and Simple-Path Proofs -/

section WalkFamilies

private lemma isPath_cons_of_notMem {V : Type*} {Q : V → V → Type*} {s t x : V}
    {p : ArrowWalk Q s t} (hp : p.IsPath) (e : Q t x) (hx : x ∉ p.vertices) :
    (p.cons e).IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, List.concat_eq_append]
  rw [ArrowWalk.isPath_def] at hp
  exact hp.append (List.nodup_singleton _) (List.disjoint_singleton.2 hx)

private lemma mem_vertices_cons_cons {V : Type*} {Q : V → V → Type*} {s t x y : V}
    {p : ArrowWalk Q s t} {e₁ : Q t x} {e₂ : Q x y} {v : V} :
    v ∈ ((p.cons e₁).cons e₂).vertices ↔ v ∈ p.vertices ∨ v = x ∨ v = y := by
  rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
    List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
    List.mem_singleton, or_assoc]

/-- Membership decomposition for the arrow list of a doubly-extended walk `(p.cons e₁).cons e₂`. -/
lemma mem_arrows_cons_cons {V : Type*} {Q : V → V → Type*} {s t x y : V}
    {p : ArrowWalk Q s t} {e₁ : Q t x} {e₂ : Q x y} {a : Σ u w, Q u w} :
    a ∈ ((p.cons e₁).cons e₂).arrows ↔ a ∈ p.arrows ∨ a = ⟨t, x, e₁⟩ ∨ a = ⟨x, y, e₂⟩ := by
  simp

/-- Arc from `v1 i (k - 1)` down to `qMid i` shared by `untrimmedOutWalk i` and `qWalk`. -/
@[expose] def qStepDownArc {k : ℕ} (i : Fin k) :
    untrimmedCounterexHom k (.v1 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩) (.qMid i) :=
  PLift.up ⟨rfl, Nat.sub_add_cancel i.pos⟩

/-- Arc from `qMid i` up to `v1 (i + 1) (k - 1)` along `qWalk`. -/
@[expose] def qStepUpArc {k : ℕ} {i : ℕ} (hi : i + 1 < k) :
    untrimmedCounterexHom k (.qMid ⟨i, Nat.lt_of_succ_lt hi⟩)
      (.v1 ⟨i + 1, hi⟩ ⟨k - 1, Nat.sub_lt (Nat.zero_lt_of_lt hi) zero_lt_one⟩) :=
  PLift.up ⟨rfl, Nat.sub_add_cancel (Nat.zero_lt_of_lt hi)⟩

/-- Terminal arc of `qWalk` from `qMid (k - 1)` to `root`. -/
@[expose] def qExitArc {k : ℕ} (hk : 0 < k) :
    untrimmedCounterexHom k (.qMid ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) .root :=
  PLift.up (Nat.sub_add_cancel hk)

/-- Initial arc of `trimmedOutWalk i` from `root` to `u1 i 0`. -/
@[expose] def outEntryArc {k : ℕ} (i : Fin k) :
    untrimmedCounterexHom k .root (.u1 i ⟨0, i.pos⟩) :=
  PLift.up rfl

/-- Stage-1 crossing arc `u1 i j → v1 i j`. -/
@[expose] def cross1Arc {k : ℕ} (i j : Fin k) :
    untrimmedCounterexHom k (.u1 i j) (.v1 i j) :=
  PLift.up ⟨rfl, rfl⟩

/-- Horizontal stage-1 step `v1 i j → u1 i (j + 1)` along outgoing path `i`. -/
@[expose] def outRight1Arc {k : ℕ} (i : Fin k) {j : ℕ} (hj : j + 1 < k) :
    untrimmedCounterexHom k (.v1 i ⟨j, Nat.lt_of_succ_lt hj⟩) (.u1 i ⟨j + 1, hj⟩) :=
  PLift.up (Or.inl ⟨rfl, rfl⟩)

/-- Entry arc `qMid i → u2 i 0` into the post-`Q` tail of `untrimmedOutWalk i`. -/
@[expose] def outTailEntryArc {k : ℕ} (i : Fin k) :
    untrimmedCounterexHom k (.qMid i) (.u2 i ⟨0, i.pos⟩) :=
  PLift.up ⟨rfl, rfl⟩

/-- Stage-2 crossing arc `u2 i j → v2 i j`. -/
@[expose] def cross2Arc {k : ℕ} (i j : Fin k) :
    untrimmedCounterexHom k (.u2 i j) (.v2 i j) :=
  PLift.up ⟨rfl, rfl⟩

/-- Horizontal stage-2 step `v2 i j → u2 i (j + 1)` along the untrimmed tail of path `i`. -/
@[expose] def outRight2Arc {k : ℕ} (i : Fin k) {j : ℕ} (hj : j + 1 < k) :
    untrimmedCounterexHom k (.v2 i ⟨j, Nat.lt_of_succ_lt hj⟩) (.u2 i ⟨j + 1, hj⟩) :=
  PLift.up (Or.inl ⟨rfl, rfl⟩)

/-- Vertical stage-1 step `v1 i j → u1 (i + 1) j` along incoming path `j`. -/
@[expose] def inDown1Arc {k : ℕ} {i : ℕ} (hi : i + 1 < k) (j : Fin k) :
    untrimmedCounterexHom k (.v1 ⟨i, Nat.lt_of_succ_lt hi⟩ j) (.u1 ⟨i + 1, hi⟩ j) :=
  PLift.up (Or.inr ⟨rfl, rfl⟩)

/-- Bridge arc `v1 (k - 1) j → u2 0 j` connecting stage 1 to stage 2 of `inWalk j`. -/
@[expose] def inBridgeArc {k : ℕ} (j : Fin k) :
    untrimmedCounterexHom k (.v1 ⟨k - 1, Nat.sub_lt j.pos zero_lt_one⟩ j) (.u2 ⟨0, j.pos⟩ j) :=
  PLift.up ⟨Nat.sub_add_cancel j.pos, rfl, rfl⟩

/-- Vertical stage-2 step `v2 i j → u2 (i + 1) j` along incoming path `j`. -/
@[expose] def inDown2Arc {k : ℕ} {i : ℕ} (hi : i + 1 < k) (j : Fin k) :
    untrimmedCounterexHom k (.v2 ⟨i, Nat.lt_of_succ_lt hi⟩ j) (.u2 ⟨i + 1, hi⟩ j) :=
  PLift.up (Or.inr ⟨rfl, rfl⟩)

/-- Terminal arc `v2 (k - 1) j → root` of `inWalk j`. -/
@[expose] def inExitArc {k : ℕ} (j : Fin k) :
    untrimmedCounterexHom k (.v2 ⟨k - 1, Nat.sub_lt j.pos zero_lt_one⟩ j) .root :=
  PLift.up (Nat.sub_add_cancel j.pos)

/-- The crossing arc `v1 i (k - 1) → qMid i` shared by `untrimmedOutWalk i` and `qWalk`. -/
@[expose] def qCrossingArc {k : ℕ} (i : Fin k) : Σ u w, untrimmedCounterexHom k u w :=
  ⟨.v1 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩, .qMid i,
    (PLift.up ⟨rfl, Nat.sub_add_cancel i.pos⟩ :
      untrimmedCounterexHom k (.v1 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩) (.qMid i))⟩

/-- The stage-1 shared crossing arc `u1 i j → v1 i j` of `trimmedOutWalk i` and `inWalk j`. -/
@[expose] def crossArc1 {k : ℕ} (i j : Fin k) : Σ u w, untrimmedCounterexHom k u w :=
  ⟨.u1 i j, .v1 i j, (PLift.up ⟨rfl, rfl⟩ : untrimmedCounterexHom k (.u1 i j) (.v1 i j))⟩

/-- The stage-2 shared crossing arc `u2 i j → v2 i j` of the untrimmed tail of
`untrimmedOutWalk i` and `inWalk j`. -/
@[expose] def crossArc2 {k : ℕ} (i j : Fin k) : Σ u w, untrimmedCounterexHom k u w :=
  ⟨.u2 i j, .v2 i j, (PLift.up ⟨rfl, rfl⟩ : untrimmedCounterexHom k (.u2 i j) (.v2 i j))⟩

/-- Prefix of `qWalk` from `v1 0 (k - 1)` to `qMid i`. -/
@[expose] def qWalkTo {k : ℕ} (hk : 0 < k) : (i : ℕ) → (hi : i < k) →
    ArrowWalk (untrimmedCounterexHom k)
      (.v1 ⟨0, hk⟩ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) (.qMid ⟨i, hi⟩)
  | 0, hi => (ArrowWalk.nil _).cons (qStepDownArc ⟨0, hi⟩)
  | i + 1, hi => ((qWalkTo hk i (Nat.lt_of_succ_lt hi)).cons (qStepUpArc hi)).cons
      (qStepDownArc ⟨i + 1, hi⟩)

/-- Zero equation for `qWalkTo`. -/
theorem qWalkTo_zero {k : ℕ} (hk : 0 < k) (hi : 0 < k) :
    qWalkTo hk 0 hi = (ArrowWalk.nil _).cons (qStepDownArc ⟨0, hi⟩) := rfl

/-- Step equation for `qWalkTo`. -/
theorem qWalkTo_succ {k : ℕ} (hk : 0 < k) (i : ℕ) (hi : i + 1 < k) :
    qWalkTo hk (i + 1) hi =
      ((qWalkTo hk i (Nat.lt_of_succ_lt hi)).cons (qStepUpArc hi)).cons
        (qStepDownArc ⟨i + 1, hi⟩) := rfl

/-- The `Q`-path from `v1 0 (k - 1)` through `qMid 0, v1 1 (k - 1), ..., qMid (k - 1)` to
`root`. -/
@[expose] def qWalk {k : ℕ} (hk : 0 < k) :
    ArrowWalk (untrimmedCounterexHom k)
      (.v1 ⟨0, hk⟩ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) .root :=
  (qWalkTo hk (k - 1) (Nat.sub_lt hk zero_lt_one)).cons (qExitArc hk)

/-- Definitional equation for `qWalk`. -/
theorem qWalk_def {k : ℕ} (hk : 0 < k) :
    qWalk hk = (qWalkTo hk (k - 1) (Nat.sub_lt hk zero_lt_one)).cons (qExitArc hk) := rfl

private lemma mem_vertices_qWalkTo {k : ℕ} (hk : 0 < k) :
    ∀ (i : ℕ) (hi : i < k) {v : UntrimmedCounterexVertex k},
      v ∈ (qWalkTo hk i hi).vertices →
      (∃ r : Fin k, r.val ≤ i ∧ v = .v1 r ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩) ∨
      (∃ r : Fin k, r.val ≤ i ∧ v = .qMid r)
  | 0, hi, v, hv => by
      dsimp only [qWalkTo] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.mem_append, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl ⟨⟨0, hk⟩, Nat.zero_le _, rfl⟩
      · exact Or.inr ⟨⟨0, hi⟩, Nat.zero_le _, rfl⟩
  | i + 1, hi, v, hv => by
      dsimp only [qWalkTo] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      rcases hv with (hv | rfl) | rfl
      · rcases mem_vertices_qWalkTo hk i (Nat.lt_of_succ_lt hi) hv with
            ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
        · exact Or.inl ⟨r, Nat.le_succ_of_le hr, rfl⟩
        · exact Or.inr ⟨r, Nat.le_succ_of_le hr, rfl⟩
      · exact Or.inl ⟨⟨i + 1, hi⟩, le_rfl, rfl⟩
      · exact Or.inr ⟨⟨i + 1, hi⟩, le_rfl, rfl⟩

private lemma isPath_qWalkTo {k : ℕ} (hk : 0 < k) :
    ∀ (i : ℕ) (hi : i < k), (qWalkTo hk i hi).IsPath
  | 0, hi => by
      dsimp only [qWalkTo]
      exact isPath_cons_of_notMem (ArrowWalk.isPath_nil _) _ (by simp)
  | i + 1, hi => by
      dsimp only [qWalkTo]
      have hprev := isPath_qWalkTo hk i (Nat.lt_of_succ_lt hi)
      have hv1 : UntrimmedCounterexVertex.v1 ⟨i + 1, hi⟩ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∉
          (qWalkTo hk i (Nat.lt_of_succ_lt hi)).vertices := by
        intro hmem
        rcases mem_vertices_qWalkTo hk i (Nat.lt_of_succ_lt hi) hmem with
            ⟨r, hr, hEq⟩ | ⟨_, _, hEq⟩
        · have := congrArg Fin.val (UntrimmedCounterexVertex.v1.inj hEq).1
          dsimp only at this; omega
        · cases hEq
      have hq : UntrimmedCounterexVertex.qMid ⟨i + 1, hi⟩ ∉
          ((qWalkTo hk i (Nat.lt_of_succ_lt hi)).cons (qStepUpArc hi)).vertices := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | hEq)
        · rcases mem_vertices_qWalkTo hk i (Nat.lt_of_succ_lt hi) hmem with
              ⟨_, _, hEq⟩ | ⟨r, hr, hEq⟩
          · cases hEq
          · have := congrArg Fin.val (UntrimmedCounterexVertex.qMid.inj hEq)
            dsimp only at this; omega
        · cases hEq
      exact isPath_cons_of_notMem (isPath_cons_of_notMem hprev _ hv1) _ hq

/-- `qWalk hk` is a simple path. -/
theorem qWalk_isPath {k : ℕ} (hk : 0 < k) : (qWalk hk).IsPath := by
  dsimp only [qWalk]
  refine isPath_cons_of_notMem (isPath_qWalkTo hk (k - 1) (Nat.sub_lt hk zero_lt_one)) _ ?_
  intro hmem
  rcases mem_vertices_qWalkTo hk (k - 1) (Nat.sub_lt hk zero_lt_one) hmem with
      ⟨_, _, hEq⟩ | ⟨_, _, hEq⟩ <;> cases hEq

/-- Prefix of `trimmedOutWalk i` from `root` to `v1 i j`. -/
@[expose] def trimmedOutPrefix {k : ℕ} (i : Fin k) : (j : ℕ) → (hj : j < k) →
    ArrowWalk (untrimmedCounterexHom k) .root (.v1 i ⟨j, hj⟩)
  | 0, hj =>
      ((ArrowWalk.nil (Q := untrimmedCounterexHom k) .root).cons (outEntryArc i)).cons
        (cross1Arc i ⟨0, hj⟩)
  | j + 1, hj =>
      ((trimmedOutPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight1Arc i hj)).cons
        (cross1Arc i ⟨j + 1, hj⟩)

/-- Zero equation for `trimmedOutPrefix`. -/
theorem trimmedOutPrefix_zero {k : ℕ} (i : Fin k) (hj : 0 < k) :
    trimmedOutPrefix i 0 hj =
      ((ArrowWalk.nil (Q := untrimmedCounterexHom k) .root).cons (outEntryArc i)).cons
        (cross1Arc i ⟨0, hj⟩) := rfl

/-- Step equation for `trimmedOutPrefix`. -/
theorem trimmedOutPrefix_succ {k : ℕ} (i : Fin k) (j : ℕ) (hj : j + 1 < k) :
    trimmedOutPrefix i (j + 1) hj =
      ((trimmedOutPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight1Arc i hj)).cons
        (cross1Arc i ⟨j + 1, hj⟩) := rfl

/-- The trimmed outgoing path `Pbar_i` from `root` to `v1 i (k - 1)`. -/
@[expose] def trimmedOutWalk {k : ℕ} (i : Fin k) :
    ArrowWalk (untrimmedCounterexHom k) .root (.v1 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
  trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one)

/-- Definitional equation for `trimmedOutWalk`. -/
theorem trimmedOutWalk_def {k : ℕ} (i : Fin k) :
    trimmedOutWalk i = trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) := rfl

private lemma mem_vertices_trimmedOutPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) {v : UntrimmedCounterexVertex k},
      v ∈ (trimmedOutPrefix i j hj).vertices →
      v = .root ∨ ∃ c : Fin k, c.val ≤ j ∧ (v = .u1 i c ∨ v = .v1 i c)
  | 0, hj, v, hv => by
      dsimp only [trimmedOutPrefix] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
        List.concat_eq_append, List.concat_eq_append, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, hj⟩, Nat.zero_le _, Or.inl rfl⟩
      · exact Or.inr ⟨⟨0, hj⟩, Nat.zero_le _, Or.inr rfl⟩
  | j + 1, hj, v, hv => by
      dsimp only [trimmedOutPrefix] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      rcases hv with (hv | rfl) | rfl
      · rcases mem_vertices_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj) hv with
            rfl | ⟨c, hc, hEq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, Nat.le_succ_of_le hc, hEq⟩
      · exact Or.inr ⟨⟨j + 1, hj⟩, le_rfl, Or.inl rfl⟩
      · exact Or.inr ⟨⟨j + 1, hj⟩, le_rfl, Or.inr rfl⟩

private lemma isPath_trimmedOutPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k), (trimmedOutPrefix i j hj).IsPath
  | 0, hj => by
      dsimp only [trimmedOutPrefix]
      refine isPath_cons_of_notMem (isPath_cons_of_notMem (ArrowWalk.isPath_nil _) _ (by simp)) _ ?_
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.mem_append, List.mem_singleton, List.mem_singleton]
      rintro (h | h) <;> cases h
  | j + 1, hj => by
      dsimp only [trimmedOutPrefix]
      have hprev := isPath_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj)
      have hu : UntrimmedCounterexVertex.u1 i ⟨j + 1, hj⟩ ∉
          (trimmedOutPrefix i j (Nat.lt_of_succ_lt hj)).vertices := by
        intro hmem
        rcases mem_vertices_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj) hmem with
            hEq | ⟨c, hc, hEq | hEq⟩
        · cases hEq
        · have := congrArg Fin.val (UntrimmedCounterexVertex.u1.inj hEq).2
          dsimp only at this; omega
        · cases hEq
      have hv : UntrimmedCounterexVertex.v1 i ⟨j + 1, hj⟩ ∉
          ((trimmedOutPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight1Arc i hj)).vertices := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | hEq)
        · rcases mem_vertices_trimmedOutPrefix i j (Nat.lt_of_succ_lt hj) hmem with
              hEq | ⟨c, hc, hEq | hEq⟩
          · cases hEq
          · cases hEq
          · have := congrArg Fin.val (UntrimmedCounterexVertex.v1.inj hEq).2
            dsimp only at this; omega
        · cases hEq
      exact isPath_cons_of_notMem (isPath_cons_of_notMem hprev _ hu) _ hv

/-- Each `trimmedOutWalk i` is a simple path. -/
theorem trimmedOutWalk_isPath {k : ℕ} (i : Fin k) : (trimmedOutWalk i).IsPath :=
  isPath_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one)

/-- Prefix of `outTailWalk i` from `qMid i` to `v2 i j`. -/
@[expose] def outTailPrefix {k : ℕ} (i : Fin k) : (j : ℕ) → (hj : j < k) →
    ArrowWalk (untrimmedCounterexHom k) (.qMid i) (.v2 i ⟨j, hj⟩)
  | 0, hj =>
      ((ArrowWalk.nil (Q := untrimmedCounterexHom k) (.qMid i)).cons (outTailEntryArc i)).cons
        (cross2Arc i ⟨0, hj⟩)
  | j + 1, hj =>
      ((outTailPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight2Arc i hj)).cons
        (cross2Arc i ⟨j + 1, hj⟩)

/-- Zero equation for `outTailPrefix`. -/
theorem outTailPrefix_zero {k : ℕ} (i : Fin k) (hj : 0 < k) :
    outTailPrefix i 0 hj =
      ((ArrowWalk.nil (Q := untrimmedCounterexHom k) (.qMid i)).cons (outTailEntryArc i)).cons
        (cross2Arc i ⟨0, hj⟩) := rfl

/-- Step equation for `outTailPrefix`. -/
theorem outTailPrefix_succ {k : ℕ} (i : Fin k) (j : ℕ) (hj : j + 1 < k) :
    outTailPrefix i (j + 1) hj =
      ((outTailPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight2Arc i hj)).cons
        (cross2Arc i ⟨j + 1, hj⟩) := rfl

/-- Post-`Q` tail walk of `untrimmedOutWalk i` from `qMid i` to `v2 i (k - 1)`. -/
@[expose] def outTailWalk {k : ℕ} (i : Fin k) :
    ArrowWalk (untrimmedCounterexHom k)
      (.qMid i) (.v2 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
  outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one)

/-- Definitional equation for `outTailWalk`. -/
theorem outTailWalk_def {k : ℕ} (i : Fin k) :
    outTailWalk i = outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) := rfl

/-- The untrimmed outgoing path `P_i` extending `trimmedOutWalk i` through `qMid i` to
`v2 i (k - 1)`. -/
@[expose] def untrimmedOutWalk {k : ℕ} (i : Fin k) :
    ArrowWalk (untrimmedCounterexHom k) .root (.v2 i ⟨k - 1, Nat.sub_lt i.pos zero_lt_one⟩) :=
  ((trimmedOutWalk i).cons (qStepDownArc i)).comp (outTailWalk i)

/-- Definitional equation for `untrimmedOutWalk`. -/
theorem untrimmedOutWalk_def {k : ℕ} (i : Fin k) :
    untrimmedOutWalk i = ((trimmedOutWalk i).cons (qStepDownArc i)).comp (outTailWalk i) := rfl

private lemma mem_vertices_outTailPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k) {v : UntrimmedCounterexVertex k},
      v ∈ (outTailPrefix i j hj).vertices →
      v = .qMid i ∨ ∃ c : Fin k, c.val ≤ j ∧ (v = .u2 i c ∨ v = .v2 i c)
  | 0, hj, v, hv => by
      dsimp only [outTailPrefix] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil,
        List.concat_eq_append, List.concat_eq_append, List.mem_append, List.mem_append,
        List.mem_singleton, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with (rfl | rfl) | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨0, hj⟩, Nat.zero_le _, Or.inl rfl⟩
      · exact Or.inr ⟨⟨0, hj⟩, Nat.zero_le _, Or.inr rfl⟩
  | j + 1, hj, v, hv => by
      dsimp only [outTailPrefix] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      rcases hv with (hv | rfl) | rfl
      · rcases mem_vertices_outTailPrefix i j (Nat.lt_of_succ_lt hj) hv with
            rfl | ⟨c, hc, hEq⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, Nat.le_succ_of_le hc, hEq⟩
      · exact Or.inr ⟨⟨j + 1, hj⟩, le_rfl, Or.inl rfl⟩
      · exact Or.inr ⟨⟨j + 1, hj⟩, le_rfl, Or.inr rfl⟩

private lemma isPath_outTailPrefix {k : ℕ} (i : Fin k) :
    ∀ (j : ℕ) (hj : j < k), (outTailPrefix i j hj).IsPath
  | 0, hj => by
      dsimp only [outTailPrefix]
      refine isPath_cons_of_notMem (isPath_cons_of_notMem (ArrowWalk.isPath_nil _) _ (by simp)) _ ?_
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.mem_append, List.mem_singleton, List.mem_singleton]
      rintro (h | h) <;> cases h
  | j + 1, hj => by
      dsimp only [outTailPrefix]
      have hprev := isPath_outTailPrefix i j (Nat.lt_of_succ_lt hj)
      have hu : UntrimmedCounterexVertex.u2 i ⟨j + 1, hj⟩ ∉
          (outTailPrefix i j (Nat.lt_of_succ_lt hj)).vertices := by
        intro hmem
        rcases mem_vertices_outTailPrefix i j (Nat.lt_of_succ_lt hj) hmem with
            hEq | ⟨c, hc, hEq | hEq⟩
        · cases hEq
        · have := congrArg Fin.val (UntrimmedCounterexVertex.u2.inj hEq).2
          dsimp only at this; omega
        · cases hEq
      have hv : UntrimmedCounterexVertex.v2 i ⟨j + 1, hj⟩ ∉
          ((outTailPrefix i j (Nat.lt_of_succ_lt hj)).cons (outRight2Arc i hj)).vertices := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | hEq)
        · rcases mem_vertices_outTailPrefix i j (Nat.lt_of_succ_lt hj) hmem with
              hEq | ⟨c, hc, hEq | hEq⟩
          · cases hEq
          · cases hEq
          · have := congrArg Fin.val (UntrimmedCounterexVertex.v2.inj hEq).2
            dsimp only at this; omega
        · cases hEq
      exact isPath_cons_of_notMem (isPath_cons_of_notMem hprev _ hu) _ hv

/-- Each `untrimmedOutWalk i` is a simple path. -/
theorem untrimmedOutWalk_isPath {k : ℕ} (i : Fin k) : (untrimmedOutWalk i).IsPath := by
  dsimp only [untrimmedOutWalk]
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons,
    List.concat_eq_append, List.dropLast_concat]
  have htrim := trimmedOutWalk_isPath i
  have htail := isPath_outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one)
  rw [ArrowWalk.isPath_def] at htrim htail
  refine htrim.append htail fun v hv₁ hv₂ ↦ ?_
  rcases mem_vertices_trimmedOutPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) hv₁ with
      rfl | ⟨_, _, rfl | rfl⟩ <;>
    rcases mem_vertices_outTailPrefix i (k - 1) (Nat.sub_lt i.pos zero_lt_one) hv₂ with
      hEq | ⟨_, _, hEq | hEq⟩ <;> cases hEq

/-- Stage-1 segment of `inWalk j` from `u1 0 j` to `v1 i j`. -/
@[expose] def inWalk1 {k : ℕ} (j : Fin k) : (i : ℕ) → (hi : i < k) →
    ArrowWalk (untrimmedCounterexHom k) (.u1 ⟨0, j.pos⟩ j) (.v1 ⟨i, hi⟩ j)
  | 0, hi => (ArrowWalk.nil _).cons (cross1Arc ⟨0, hi⟩ j)
  | i + 1, hi => ((inWalk1 j i (Nat.lt_of_succ_lt hi)).cons (inDown1Arc hi j)).cons
      (cross1Arc ⟨i + 1, hi⟩ j)

/-- Zero equation for `inWalk1`. -/
theorem inWalk1_zero {k : ℕ} (j : Fin k) (hi : 0 < k) :
    inWalk1 j 0 hi = (ArrowWalk.nil _).cons (cross1Arc ⟨0, hi⟩ j) := rfl

/-- Step equation for `inWalk1`. -/
theorem inWalk1_succ {k : ℕ} (j : Fin k) (i : ℕ) (hi : i + 1 < k) :
    inWalk1 j (i + 1) hi =
      ((inWalk1 j i (Nat.lt_of_succ_lt hi)).cons (inDown1Arc hi j)).cons
        (cross1Arc ⟨i + 1, hi⟩ j) := rfl

/-- Stage-2 segment of `inWalk j` from `u2 0 j` to `v2 i j`. -/
@[expose] def inWalk2 {k : ℕ} (j : Fin k) : (i : ℕ) → (hi : i < k) →
    ArrowWalk (untrimmedCounterexHom k) (.u2 ⟨0, j.pos⟩ j) (.v2 ⟨i, hi⟩ j)
  | 0, hi => (ArrowWalk.nil _).cons (cross2Arc ⟨0, hi⟩ j)
  | i + 1, hi => ((inWalk2 j i (Nat.lt_of_succ_lt hi)).cons (inDown2Arc hi j)).cons
      (cross2Arc ⟨i + 1, hi⟩ j)

/-- Zero equation for `inWalk2`. -/
theorem inWalk2_zero {k : ℕ} (j : Fin k) (hi : 0 < k) :
    inWalk2 j 0 hi = (ArrowWalk.nil _).cons (cross2Arc ⟨0, hi⟩ j) := rfl

/-- Step equation for `inWalk2`. -/
theorem inWalk2_succ {k : ℕ} (j : Fin k) (i : ℕ) (hi : i + 1 < k) :
    inWalk2 j (i + 1) hi =
      ((inWalk2 j i (Nat.lt_of_succ_lt hi)).cons (inDown2Arc hi j)).cons
        (cross2Arc ⟨i + 1, hi⟩ j) := rfl

/-- Pre-stage-2 prefix of `inWalk j` from `u1 0 j` to `u2 0 j`. -/
@[expose] def inWalkPre2 {k : ℕ} (j : Fin k) :
    ArrowWalk (untrimmedCounterexHom k) (.u1 ⟨0, j.pos⟩ j) (.u2 ⟨0, j.pos⟩ j) :=
  (inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).cons (inBridgeArc j)

/-- Definitional equation for `inWalkPre2`. -/
theorem inWalkPre2_def {k : ℕ} (j : Fin k) :
    inWalkPre2 j =
      (inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).cons (inBridgeArc j) := rfl

/-- Stage-2 suffix of `inWalk j` from `u2 0 j` to `root`. -/
@[expose] def inWalkPost2 {k : ℕ} (j : Fin k) :
    ArrowWalk (untrimmedCounterexHom k) (.u2 ⟨0, j.pos⟩ j) .root :=
  (inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).cons (inExitArc j)

/-- Definitional equation for `inWalkPost2`. -/
theorem inWalkPost2_def {k : ℕ} (j : Fin k) :
    inWalkPost2 j =
      (inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).cons (inExitArc j) := rfl

/-- The incoming path `R_j` traversing stage-1 crossings `(u1 i j → v1 i j)` for all `i`,
followed by stage-2 crossings `(u2 i j → v2 i j)` for all `i`, and ending at `root`. -/
@[expose] def inWalk {k : ℕ} (j : Fin k) :
    ArrowWalk (untrimmedCounterexHom k) (.u1 ⟨0, j.pos⟩ j) .root :=
  (inWalkPre2 j).comp (inWalkPost2 j)

/-- Definitional equation for `inWalk`. -/
theorem inWalk_def {k : ℕ} (j : Fin k) :
    inWalk j = (inWalkPre2 j).comp (inWalkPost2 j) := rfl

private lemma mem_vertices_inWalk1 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) {v : UntrimmedCounterexVertex k},
      v ∈ (inWalk1 j i hi).vertices →
      ∃ r : Fin k, r.val ≤ i ∧ (v = .u1 r j ∨ v = .v1 r j)
  | 0, hi, v, hv => by
      dsimp only [inWalk1] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.mem_append, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨⟨0, j.pos⟩, Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨⟨0, hi⟩, Nat.zero_le _, Or.inr rfl⟩
  | i + 1, hi, v, hv => by
      dsimp only [inWalk1] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      rcases hv with (hv | rfl) | rfl
      · obtain ⟨r, hr, hEq⟩ := mem_vertices_inWalk1 j i (Nat.lt_of_succ_lt hi) hv
        exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
      · exact ⟨⟨i + 1, hi⟩, le_rfl, Or.inl rfl⟩
      · exact ⟨⟨i + 1, hi⟩, le_rfl, Or.inr rfl⟩

private lemma isPath_inWalk1 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k), (inWalk1 j i hi).IsPath
  | 0, hi => by
      dsimp only [inWalk1]
      exact isPath_cons_of_notMem (ArrowWalk.isPath_nil _) _ (by simp)
  | i + 1, hi => by
      dsimp only [inWalk1]
      have hprev := isPath_inWalk1 j i (Nat.lt_of_succ_lt hi)
      have hu : UntrimmedCounterexVertex.u1 ⟨i + 1, hi⟩ j ∉
          (inWalk1 j i (Nat.lt_of_succ_lt hi)).vertices := by
        intro hmem
        rcases mem_vertices_inWalk1 j i (Nat.lt_of_succ_lt hi) hmem with ⟨r, hr, hEq | hEq⟩
        · have := congrArg Fin.val (UntrimmedCounterexVertex.u1.inj hEq).1
          dsimp only at this; omega
        · cases hEq
      have hv : UntrimmedCounterexVertex.v1 ⟨i + 1, hi⟩ j ∉
          ((inWalk1 j i (Nat.lt_of_succ_lt hi)).cons (inDown1Arc hi j)).vertices := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | hEq)
        · rcases mem_vertices_inWalk1 j i (Nat.lt_of_succ_lt hi) hmem with ⟨r, hr, hEq | hEq⟩
          · cases hEq
          · have := congrArg Fin.val (UntrimmedCounterexVertex.v1.inj hEq).1
            dsimp only at this; omega
        · cases hEq
      exact isPath_cons_of_notMem (isPath_cons_of_notMem hprev _ hu) _ hv

private lemma mem_vertices_inWalk2 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k) {v : UntrimmedCounterexVertex k},
      v ∈ (inWalk2 j i hi).vertices →
      ∃ r : Fin k, r.val ≤ i ∧ (v = .u2 r j ∨ v = .v2 r j)
  | 0, hi, v, hv => by
      dsimp only [inWalk2] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_nil, List.concat_eq_append,
        List.mem_append, List.mem_singleton, List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨⟨0, j.pos⟩, Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨⟨0, hi⟩, Nat.zero_le _, Or.inr rfl⟩
  | i + 1, hi, v, hv => by
      dsimp only [inWalk2] at hv
      rw [ArrowWalk.vertices_cons, ArrowWalk.vertices_cons, List.concat_eq_append,
        List.concat_eq_append, List.mem_append, List.mem_append, List.mem_singleton,
        List.mem_singleton] at hv
      rcases hv with (hv | rfl) | rfl
      · obtain ⟨r, hr, hEq⟩ := mem_vertices_inWalk2 j i (Nat.lt_of_succ_lt hi) hv
        exact ⟨r, Nat.le_succ_of_le hr, hEq⟩
      · exact ⟨⟨i + 1, hi⟩, le_rfl, Or.inl rfl⟩
      · exact ⟨⟨i + 1, hi⟩, le_rfl, Or.inr rfl⟩

private lemma isPath_inWalk2 {k : ℕ} (j : Fin k) :
    ∀ (i : ℕ) (hi : i < k), (inWalk2 j i hi).IsPath
  | 0, hi => by
      dsimp only [inWalk2]
      exact isPath_cons_of_notMem (ArrowWalk.isPath_nil _) _ (by simp)
  | i + 1, hi => by
      dsimp only [inWalk2]
      have hprev := isPath_inWalk2 j i (Nat.lt_of_succ_lt hi)
      have hu : UntrimmedCounterexVertex.u2 ⟨i + 1, hi⟩ j ∉
          (inWalk2 j i (Nat.lt_of_succ_lt hi)).vertices := by
        intro hmem
        rcases mem_vertices_inWalk2 j i (Nat.lt_of_succ_lt hi) hmem with ⟨r, hr, hEq | hEq⟩
        · have := congrArg Fin.val (UntrimmedCounterexVertex.u2.inj hEq).1
          dsimp only at this; omega
        · cases hEq
      have hv : UntrimmedCounterexVertex.v2 ⟨i + 1, hi⟩ j ∉
          ((inWalk2 j i (Nat.lt_of_succ_lt hi)).cons (inDown2Arc hi j)).vertices := by
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
        rintro (hmem | hEq)
        · rcases mem_vertices_inWalk2 j i (Nat.lt_of_succ_lt hi) hmem with ⟨r, hr, hEq | hEq⟩
          · cases hEq
          · have := congrArg Fin.val (UntrimmedCounterexVertex.v2.inj hEq).1
            dsimp only at this; omega
        · cases hEq
      exact isPath_cons_of_notMem (isPath_cons_of_notMem hprev _ hu) _ hv

/-- Each `inWalk j` is a simple path. -/
theorem inWalk_isPath {k : ℕ} (j : Fin k) : (inWalk j).IsPath := by
  dsimp only [inWalk, inWalkPre2, inWalkPost2]
  rw [ArrowWalk.isPath_def, ArrowWalk.vertices_comp, ArrowWalk.vertices_cons,
    List.concat_eq_append, List.dropLast_concat, ArrowWalk.vertices_cons, List.concat_eq_append]
  have h1 := isPath_inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)
  have h2 := isPath_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)
  rw [ArrowWalk.isPath_def] at h1 h2
  have hroot : UntrimmedCounterexVertex.root ∉
      (inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).vertices := by
    intro hmem
    rcases mem_vertices_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) hmem with
      ⟨_, _, hEq | hEq⟩ <;> cases hEq
  have h2' : ((inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one)).vertices ++
      [UntrimmedCounterexVertex.root]).Nodup :=
    h2.append (List.nodup_singleton _) (List.disjoint_singleton.2 hroot)
  refine h1.append h2' fun v hv₁ hv₂ ↦ ?_
  rw [List.mem_append, List.mem_singleton] at hv₂
  rcases mem_vertices_inWalk1 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) hv₁ with
      ⟨_, _, rfl | rfl⟩ <;> rcases hv₂ with hv₂ | hEq
  · rcases mem_vertices_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) hv₂ with
      ⟨_, _, hEq | hEq⟩ <;> cases hEq
  · cases hEq
  · rcases mem_vertices_inWalk2 j (k - 1) (Nat.sub_lt j.pos zero_lt_one) hv₂ with
      ⟨_, _, hEq | hEq⟩ <;> cases hEq
  · cases hEq

end WalkFamilies

end Papers.arxiv_2211_15477
