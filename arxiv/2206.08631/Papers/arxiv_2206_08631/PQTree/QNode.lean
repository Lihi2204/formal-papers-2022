module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2206_08631.PQTree.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# PQ-Tree TSP Dynamic Programming Core: Combinators, Leaves, and Q-Nodes

This module provides the universe-polymorphic `TimeM ℕ` argmin (`minByListM`) and table-building
(`tabulateM`) combinators, the `DPNode` invariant, bitmask helpers, and the complete leaf and
two-phase Q-node chain DP (`leafDPM`, `chainStepM`, `chainListM`, `qNodeDPM`) for the
Burkard–Deineko–Woeginger (1996) PQ-tree TSP algorithm (`arXiv:2206.08631`, Section 4.4,
Theorem 2).

## Main definitions
- `minByListM`, `tabulateM`: `TimeM ℕ` argmin and table-building combinators.
- `DPNode`, `DPNode.Satisfies`, `TreeOrder`: bottom-up open-walk DP specification.
- `leafDPM`, `chainStepM`, `chainListM`, `qNodeDPM`: leaf and Q-node DP builders.

## Main results
- `minByListM_time`, `minByListM_spec_some`, `minByListM_spec_none`: exact time & argmin spec.
- `tabulateM_time`, `tabulateM_ret`: exact time & table lookup spec.
- `leafDPM_satisfies`, `qNodeDPM_satisfies`: soundness, optimality, and linear reconstruction time.
- `chainListM_time_le_of_trees`: `O(|S| * nodeCrossPairs cs)` time bound for Q-node chains.
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Algorithms.Lean
open scoped BigOperators

namespace PQTree

/-! ### List, dependent-head/last, and bitmask helpers -/

theorem list_map_const_sum {γ : Type*} (l : List γ) (c : ℕ) :
    (l.map fun _ ↦ c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ t ih => simp [Nat.succ_mul, Nat.add_comm]

theorem list_head_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ []) :
    L₁.head h₁ = L₂.head (h ▸ h₁) := by
  subst h; rfl

theorem list_getLast_eq_of_eq {α : Type*} {L₁ L₂ : List α} (h : L₁ = L₂) (h₁ : L₁ ≠ []) :
    L₁.getLast h₁ = L₂.getLast (h ▸ h₁) := by
  subst h; rfl

/-! ### Generic universe-polymorphic `TimeM ℕ` argmin and table-building combinators -/

/-- Recursive helper for `minByListM`, charging `1` tick per element examined. -/
@[expose] def minByListAux {γ β : Type*} (xs : List γ) (f : γ → Option (ℕ × β))
    (init : Option (ℕ × β)) : TimeM ℕ (Option (ℕ × β)) :=
  match xs with
  | [] => ⟨init, 0⟩
  | x :: rest =>
    let nextInit :=
      match f x with
      | none => init
      | some (c, b) =>
        match init with
        | none => some (c, b)
        | some (c₀, b₀) => if c < c₀ then some (c, b) else some (c₀, b₀)
    let tail := minByListAux rest f nextInit
    ⟨tail.ret, 1 + tail.time⟩

/-- Minimize a partial objective `f : γ → Option (ℕ × β)` over a list `xs`, charging `1` tick per
element examined and returning a candidate achieving the minimum `ℕ` cost. -/
@[expose] def minByListM {γ β : Type*} (xs : List γ) (f : γ → Option (ℕ × β)) :
    TimeM ℕ (Option (ℕ × β)) :=
  minByListAux xs f none

private theorem minByListAux_time {γ β : Type*} (xs : List γ) (f : γ → Option (ℕ × β))
    (init : Option (ℕ × β)) : (minByListAux xs f init).time = xs.length := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [minByListAux, List.length_cons, ih]
    omega

theorem minByListM_time {γ β : Type*} (xs : List γ) (f : γ → Option (ℕ × β)) :
    (minByListM xs f).time = xs.length :=
  minByListAux_time xs f none

private theorem minByListAux_spec {γ β : Type*} (xs : List γ) (f : γ → Option (ℕ × β))
    (init : Option (ℕ × β)) :
    (∀ c b, (minByListAux xs f init).ret = some (c, b) →
      (init = some (c, b) ∨ ∃ x ∈ xs, f x = some (c, b)) ∧
      (∀ c₀ b₀, init = some (c₀, b₀) → c ≤ c₀) ∧
      (∀ x ∈ xs, ∀ c' b', f x = some (c', b') → c ≤ c')) ∧
    ((minByListAux xs f init).ret = none ↔ init = none ∧ ∀ x ∈ xs, f x = none) := by
  induction xs generalizing init with
  | nil =>
    constructor
    · intro c b h
      change init = some (c, b) at h
      refine ⟨Or.inl h, fun c₀ b₀ h₀ ↦ ?_, fun x hx ↦ by simp at hx⟩
      rw [h₀] at h
      exact le_of_eq (congrArg Prod.fst (Option.some.inj h)).symm
    · simp [minByListAux]
  | cons x rest ih =>
    let step : Option (ℕ × β) :=
      match f x with
      | none => init
      | some (c, b) =>
        match init with
        | none => some (c, b)
        | some (c₀, b₀) => if c < c₀ then some (c, b) else some (c₀, b₀)
    have hret : (minByListAux (x :: rest) f init).ret = (minByListAux rest f step).ret := rfl
    rw [hret]
    obtain ⟨ih_some, ih_none⟩ := ih step
    constructor
    · intro c b h
      obtain ⟨hsrc, hstep_le, hrest_le⟩ := ih_some c b h
      refine ⟨?_, ?_, ?_⟩
      · rcases hsrc with hstep_eq | ⟨y, hy, hfy⟩
        · simp only [step] at hstep_eq
          cases hfx : f x with
          | none =>
            rw [hfx] at hstep_eq
            exact Or.inl hstep_eq
          | some cb =>
            rw [hfx] at hstep_eq
            cases init with
            | none => exact Or.inr ⟨x, by simp, hfx.trans hstep_eq⟩
            | some cb0 =>
              by_cases hlt : cb.1 < cb0.1
              · simp only [hlt, ↓reduceIte] at hstep_eq
                exact Or.inr ⟨x, by simp, hfx.trans hstep_eq⟩
              · simp only [hlt, ↓reduceIte] at hstep_eq
                exact Or.inl hstep_eq
        · exact Or.inr ⟨y, by simp [hy], hfy⟩
      · intro c₀ b₀ hinit
        cases hfx : f x with
        | none =>
          have hs : step = some (c₀, b₀) := by simp [step, hfx, hinit]
          exact hstep_le c₀ b₀ hs
        | some cb =>
          by_cases hlt : cb.1 < c₀
          · have hs : step = some cb := by simp [step, hfx, hinit, hlt]
            exact (hstep_le cb.1 cb.2 hs).trans (le_of_lt hlt)
          · have hs : step = some (c₀, b₀) := by simp [step, hfx, hinit, hlt]
            exact hstep_le c₀ b₀ hs
      · intro y hy c' b' hfy
        rcases List.mem_cons.1 hy with rfl | hyr
        · cases hinit : init with
          | none =>
            have hs : step = some (c', b') := by simp [step, hfy, hinit]
            exact hstep_le c' b' hs
          | some cb0 =>
            by_cases hlt : c' < cb0.1
            · have hs : step = some (c', b') := by simp [step, hfy, hinit, hlt]
              exact hstep_le c' b' hs
            · have hs : step = some cb0 := by simp [step, hfy, hinit, hlt]
              exact (hstep_le cb0.1 cb0.2 hs).trans (by omega)
        · exact hrest_le y hyr c' b' hfy
    · rw [ih_none]
      constructor
      · rintro ⟨hs, hr⟩
        have hfx : f x = none := by
          cases h : f x with
          | none => rfl
          | some cb =>
            cases init with
            | none => simp [step, h] at hs
            | some cb0 =>
              by_cases hlt : cb.1 < cb0.1 <;> simp [step, h, hlt] at hs
        have hinit : init = none := by simpa [step, hfx] using hs
        refine ⟨hinit, fun y hy ↦ ?_⟩
        rcases List.mem_cons.1 hy with rfl | hyr
        · exact hfx
        · exact hr y hyr
      · rintro ⟨hinit, hall⟩
        have hfx : f x = none := hall x (by simp)
        exact ⟨by simp [step, hfx, hinit], fun y hy ↦ hall y (by simp [hy])⟩

theorem minByListM_spec_some {γ β : Type*} {xs : List γ} {f : γ → Option (ℕ × β)}
    {c : ℕ} {b : β} (h : (minByListM xs f).ret = some (c, b)) :
    (∃ x ∈ xs, f x = some (c, b)) ∧ (∀ x ∈ xs, ∀ c' b', f x = some (c', b') → c ≤ c') := by
  obtain ⟨hsrc, _, hle⟩ := (minByListAux_spec xs f none).1 c b h
  exact ⟨hsrc.resolve_left (by simp), hle⟩

theorem minByListM_spec_none {γ β : Type*} {xs : List γ} {f : γ → Option (ℕ × β)} :
    (minByListM xs f).ret = none ↔ ∀ x ∈ xs, f x = none := by
  change (minByListAux xs f none).ret = none ↔ _
  simpa using (minByListAux_spec xs f none).2

/-- Recursive helper for `tabulateM`, supporting arbitrary universes `{α : Type u} {β : Type v}`. -/
@[expose] def tabulateAux {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β)
    (init : α → Option β) : TimeM ℕ (α → Option β) :=
  match xs with
  | [] => ⟨init, 0⟩
  | x :: rest =>
    let r := f x
    let tail := tabulateAux rest f (fun y ↦ if y = x then some r.ret else init y)
    ⟨tail.ret, r.time + 1 + tail.time⟩

/-- Evaluate a `TimeM ℕ` computation `f x` once for each `x ∈ xs`, charging `1` tick per table
write and storing the resulting map `α → Option β`. -/
@[expose] def tabulateM {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β) :
    TimeM ℕ (α → Option β) :=
  tabulateAux xs f (fun _ ↦ none)

private theorem tabulateAux_time {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β)
    (init : α → Option β) :
    (tabulateAux xs f init).time = (xs.map fun x ↦ (f x).time + 1).sum := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [tabulateAux, List.map_cons, List.sum_cons, ih]

theorem tabulateM_time {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β) :
    (tabulateM xs f).time = (xs.map fun x ↦ (f x).time + 1).sum :=
  tabulateAux_time xs f (fun _ ↦ none)

private theorem tabulateAux_ret {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β)
    (init : α → Option β) (y : α) :
    (tabulateAux xs f init).ret y = if y ∈ xs then some (f y).ret else init y := by
  induction xs generalizing init with
  | nil => simp [tabulateAux]
  | cons x rest ih =>
    simp only [tabulateAux, ih]
    by_cases hyr : y ∈ rest
    · simp [hyr]
    · by_cases hyx : y = x
      · subst hyx; simp [hyr]
      · simp [hyr, hyx]

theorem tabulateM_ret {α β : Type*} [DecidableEq α] (xs : List α) (f : α → TimeM ℕ β) (y : α) :
    (tabulateM xs f).ret y = if y ∈ xs then some (f y).ret else none :=
  tabulateAux_ret xs f (fun _ ↦ none) y

/-! ### Bottom-up DP node specification -/

/-- Output of bottom-up PQ-tree TSP dynamic programming on a subtree `S`:
- `leaves`: list of leaves `S.leavesList`;
- `cost x y`: optimal `openWalkCost D L` over `L ∈ S.perms` with head `x` and last `y` (or `none`
  if no such ordering exists);
- `recon x y acc`: prepends an optimal witness `L ∈ S.perms` onto `acc` using `O(|S|)` ticks. -/
structure DPNode (α : Type*) where
  /-- Leaf list of the subtree. -/
  leaves : List α
  /-- Optimal open-walk cost from leaf `x` to leaf `y`. -/
  cost : α → α → Option ℕ
  /-- Difference-list tour reconstructor from `(x, y)` prepending onto `acc`. -/
  recon : α → α → List α → TimeM ℕ (List α)

/-- Soundness, completeness, optimality, and linear reconstruction time invariant of a `DPNode`
with respect to an ordering predicate `P : α → α → List α → Prop`. -/
@[expose] def DPNode.Satisfies {α : Type*} (D : α → α → ℕ) (P : α → α → List α → Prop)
    (reconBound : ℕ) (node : DPNode α) : Prop :=
  (∀ x y c, node.cost x y = some c →
    (∀ L, P x y L → c ≤ openWalkCost D L) ∧
    (∀ acc, ∃ L, P x y L ∧ openWalkCost D L = c ∧
      (node.recon x y acc).ret = L ++ acc ∧ (node.recon x y acc).time ≤ reconBound)) ∧
  (∀ x y, node.cost x y = none → ∀ L, ¬P x y L)

/-- Predicate asserting that `L` belongs to `S.perms` with head `x` and last `y`. -/
@[expose] def TreeOrder {α : Type*} (S : PQTree α) (x y : α) (L : List α) : Prop :=
  MemPerms S L ∧ ∃ h : L ≠ [], L.head h = x ∧ L.getLast h = y

/-- Leaf DP node: `cost a a = some 0`, `recon` prepends `a` in 1 tick. -/
@[expose] def leafDPM {α : Type*} [DecidableEq α] (a : α) : TimeM ℕ (DPNode α) := do
  TimeM.tick 1
  pure
    { leaves := [a]
      cost := fun x y ↦ if x = a ∧ y = a then some 0 else none
      recon := fun _ _ acc ↦ do TimeM.tick 1; pure (a :: acc) }

theorem leafDPM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ) (a : α) :
    (leafDPM a).ret.Satisfies D (TreeOrder (.leaf a)) 1 := by
  constructor
  · intro x y c hc
    simp only [leafDPM, TimeM.ret_bind, TimeM.ret_pure] at hc
    split_ifs at hc with hxy
    obtain ⟨hx, hy⟩ := hxy
    obtain rfl := Option.some.inj hc
    rw [hx, hy]
    refine ⟨fun L _ ↦ Nat.zero_le _, fun acc ↦ ⟨[a], ⟨MemPerms.leaf a, List.cons_ne_nil _ _,
      rfl, rfl⟩, rfl, rfl, by simp [leafDPM]⟩⟩
  · intro x y hnone L ⟨hmem, hne, hh, hl⟩
    rw [memPerms_leaf_iff] at hmem
    subst hmem
    simp only [List.head_cons, List.getLast_singleton] at hh hl
    subst hh; subst hl
    simp [leafDPM] at hnone

/-! ### Q-node two-phase chain DP -/

/-- Two-phase Q-node chain extension: extends a prefix DP `pref` (starting in `startLeaves`, ending
in `prefEndLeaves`) by appending child `next` (`next.leaves`).
- Phase 1 bridges `prefEndLeaves → next.leaves` in `|startLeaves| * |next| * (|prefEnd| + 1)` ticks.
- Phase 2 traverses `next` in `|startLeaves| * |next| * (|next| + 1)` ticks. -/
@[expose] def chainStepM {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (startLeaves prefEndLeaves : List α) (pref next : DPNode α) : TimeM ℕ (DPNode α) := do
  let rowTbl ← tabulateM startLeaves fun x ↦ do
    let enterTbl ← tabulateM next.leaves fun v ↦
      minByListM prefEndLeaves fun u ↦
        (pref.cost x u).map fun cp ↦ (cp + D u v, u)
    tabulateM next.leaves fun y ↦
      minByListM next.leaves fun v ↦
        match (enterTbl v).join with
        | none => none
        | some (ce, u) => (next.cost v y).map fun cn ↦ (ce + cn, (u, v))
  pure
    { leaves := pref.leaves ++ next.leaves
      cost := fun x y ↦ ((rowTbl x).bind fun tbl ↦ (tbl y).join).map Prod.fst
      recon := fun x y acc ↦ do
        TimeM.tick 1
        match (rowTbl x).bind fun tbl ↦ (tbl y).join with
        | none => pure acc
        | some (_, (u, v)) =>
          let acc₁ ← next.recon v y acc
          pref.recon x u acc₁ }

theorem chainStepM_time {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (startLeaves prefEndLeaves : List α) (pref next : DPNode α) :
    (chainStepM D startLeaves prefEndLeaves pref next).time =
      startLeaves.length *
        (next.leaves.length * (prefEndLeaves.length + 1) +
         next.leaves.length * (next.leaves.length + 1) + 1) := by
  unfold chainStepM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero, tabulateM_time, minByListM_time,
    list_map_const_sum]

/-- Concatenation predicate for two consecutive chain stages `P₁` and `P₂`. -/
private def ChainOrder {α : Type*} (P₁ P₂ : α → α → List α → Prop) (x y : α) (L : List α) : Prop :=
  ∃ u v L₁ L₂, P₁ x u L₁ ∧ P₂ v y L₂ ∧ L = L₁ ++ L₂

private theorem chainStepM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {startLeaves prefEndLeaves : List α} {pref next : DPNode α}
    {P₁ P₂ : α → α → List α → Prop} {b₁ b₂ : ℕ}
    (h₁ : pref.Satisfies D P₁ b₁) (h₂ : next.Satisfies D P₂ b₂)
    (hstart : ∀ x u L₁, P₁ x u L₁ → x ∈ startLeaves)
    (hend : ∀ x u L₁, P₁ x u L₁ → u ∈ prefEndLeaves)
    (hnext_v : ∀ v y L₂, P₂ v y L₂ → v ∈ next.leaves)
    (hnext_y : ∀ v y L₂, P₂ v y L₂ → y ∈ next.leaves)
    (hne₁ : ∀ x u L₁, P₁ x u L₁ → ∃ h : L₁ ≠ [], L₁.getLast h = u)
    (hne₂ : ∀ v y L₂, P₂ v y L₂ → ∃ h : L₂ ≠ [], L₂.head h = v) :
    (chainStepM D startLeaves prefEndLeaves pref next).ret.Satisfies
      D (ChainOrder P₁ P₂) (1 + b₂ + b₁) := by
  have hlookup_eq : ∀ x y,
      (let rowTbl := (tabulateM startLeaves fun x ↦ do
        let enterTbl ← tabulateM next.leaves fun v ↦
          minByListM prefEndLeaves fun u ↦
            (pref.cost x u).map fun cp ↦ (cp + D u v, u)
        tabulateM next.leaves fun y ↦
          minByListM next.leaves fun v ↦
            match (enterTbl v).join with
            | none => none
            | some (ce, u) => (next.cost v y).map fun cn ↦ (ce + cn, (u, v))).ret
      (rowTbl x).bind fun tbl ↦ (tbl y).join) =
        if x ∈ startLeaves then
          if y ∈ next.leaves then
            (minByListM next.leaves fun v ↦
              match (if v ∈ next.leaves then
                (minByListM prefEndLeaves fun u ↦
                  (pref.cost x u).map fun cp ↦ (cp + D u v, u)).ret
              else none) with
              | none => none
              | some (ce, u) => (next.cost v y).map fun cn ↦ (ce + cn, (u, v))).ret
          else none
        else none := by
    intro x y
    dsimp only
    rw [tabulateM_ret]
    by_cases hx : x ∈ startLeaves
    · simp only [hx, ↓reduceIte, Option.bind_some, TimeM.ret_bind]
      rw [tabulateM_ret]
      by_cases hy : y ∈ next.leaves
      · simp only [hy, ↓reduceIte, Option.join_some]
        congr 2
        funext v
        rw [tabulateM_ret]
        split_ifs <;> rfl
      · simp [hy]
    · simp [hx]
  have hcost_eq : ∀ x y,
      (chainStepM D startLeaves prefEndLeaves pref next).ret.cost x y =
        (if x ∈ startLeaves then
          if y ∈ next.leaves then
            (minByListM next.leaves fun v ↦
              match (if v ∈ next.leaves then
                (minByListM prefEndLeaves fun u ↦
                  (pref.cost x u).map fun cp ↦ (cp + D u v, u)).ret
              else none) with
              | none => none
              | some (ce, u) => (next.cost v y).map fun cn ↦ (ce + cn, (u, v))).ret
          else none
        else none).map Prod.fst := fun x y ↦ congrArg (Option.map Prod.fst) (hlookup_eq x y)
  constructor
  · intro x y c hc
    rw [hcost_eq] at hc
    split_ifs at hc with hx hy
    · cases hmin : (minByListM next.leaves fun v ↦
          match (if v ∈ next.leaves then
            (minByListM prefEndLeaves fun u ↦
              (pref.cost x u).map fun cp ↦ (cp + D u v, u)).ret
          else none) with
          | none => none
          | some (ce, u) => (next.cost v y).map fun cn ↦ (ce + cn, (u, v))).ret with
      | none => simp [hmin] at hc
      | some cuv =>
        rcases cuv with ⟨c', u, v⟩
        simp only [hmin, Option.map_some] at hc
        obtain rfl := Option.some.inj hc
        obtain ⟨⟨v', hv', hfv'⟩, hmin_le⟩ := minByListM_spec_some hmin
        simp only [hv', ↓reduceIte] at hfv'
        cases henter : (minByListM prefEndLeaves fun u ↦
            (pref.cost x u).map fun cp ↦ (cp + D u v', u)).ret with
        | none => simp [henter] at hfv'
        | some ceu =>
          rcases ceu with ⟨ce, u'⟩
          simp only [henter] at hfv'
          cases hnc : next.cost v' y with
          | none => simp [hnc] at hfv'
          | some cn =>
            simp only [hnc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfv'
            obtain ⟨rfl, rfl, rfl⟩ := hfv'
            obtain ⟨⟨u'', hu'', hfu''⟩, _⟩ := minByListM_spec_some henter
            cases hpc : pref.cost x u'' with
            | none => simp [hpc] at hfu''
            | some cp =>
              simp only [hpc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfu''
              obtain ⟨rfl, rfl⟩ := hfu''
              refine ⟨?_, ?_⟩
              · rintro L ⟨uL, vL, L₁, L₂, hP₁, hP₂, rfl⟩
                have huL : uL ∈ prefEndLeaves := hend x uL L₁ hP₁
                have hvL : vL ∈ next.leaves := hnext_v vL y L₂ hP₂
                have hpcL : ∃ cpL, pref.cost x uL = some cpL ∧ cpL ≤ openWalkCost D L₁ := by
                  cases hc1 : pref.cost x uL with
                  | none => exact absurd hP₁ (h₁.2 x uL hc1 L₁)
                  | some cpL => exact ⟨cpL, rfl, (h₁.1 x uL cpL hc1).1 L₁ hP₁⟩
                have hncL : ∃ cnL, next.cost vL y = some cnL ∧ cnL ≤ openWalkCost D L₂ := by
                  cases hc2 : next.cost vL y with
                  | none => exact absurd hP₂ (h₂.2 vL y hc2 L₂)
                  | some cnL => exact ⟨cnL, rfl, (h₂.1 vL y cnL hc2).1 L₂ hP₂⟩
                obtain ⟨cpL, hpcL_eq, hcpL_le⟩ := hpcL
                obtain ⟨cnL, hncL_eq, hcnL_le⟩ := hncL
                cases henterL : (minByListM prefEndLeaves fun u ↦
                    (pref.cost x u).map fun cp ↦ (cp + D u vL, u)).ret with
                | none =>
                  have := (minByListM_spec_none.1 henterL) uL huL
                  simp [hpcL_eq] at this
                | some ceuL =>
                  rcases ceuL with ⟨ceL, uL'⟩
                  have hce_le : ceL ≤ cpL + D uL vL :=
                    (minByListM_spec_some henterL).2 uL huL (cpL + D uL vL) uL
                      (by simp [hpcL_eq])
                  have htot_le : cp + D u'' v' + cn ≤ ceL + cnL :=
                    hmin_le vL hvL (ceL + cnL) (uL', vL) (by simp [hvL, henterL, hncL_eq])
                  obtain ⟨hne1, hlast1⟩ := hne₁ x uL L₁ hP₁
                  obtain ⟨hne2, hhead2⟩ := hne₂ vL y L₂ hP₂
                  rw [openWalkCost_append D hne1 hne2, hlast1, hhead2]
                  omega
              · intro acc
                obtain ⟨L₂, hL₂, hcost₂, hret₂, htime₂⟩ := (h₂.1 v' y cn hnc).2 acc
                obtain ⟨L₁, hL₁, hcost₁, hret₁, htime₁⟩ := (h₁.1 x u'' cp hpc).2 (L₂ ++ acc)
                obtain ⟨hne1, hlast1⟩ := hne₁ x u'' L₁ hL₁
                obtain ⟨hne2, hhead2⟩ := hne₂ v' y L₂ hL₂
                refine ⟨L₁ ++ L₂, ⟨u'', v', L₁, L₂, hL₁, hL₂, rfl⟩, ?_, ?_, ?_⟩
                · rw [openWalkCost_append D hne1 hne2, hlast1, hhead2, hcost₁, hcost₂]
                · unfold chainStepM
                  simp only [TimeM.ret_bind, TimeM.ret_pure]
                  have hl := hlookup_eq x y
                  simp only [hx, hy, ↓reduceIte, hmin] at hl
                  rw [hl]
                  simp only [TimeM.ret_bind, hret₂, hret₁, List.append_assoc]
                · unfold chainStepM
                  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick]
                  have hl := hlookup_eq x y
                  simp only [hx, hy, ↓reduceIte, hmin] at hl
                  rw [hl]
                  simp only [TimeM.time_bind, hret₂]
                  omega
    · simp at hc
    · simp at hc
  · intro x y hnone L ⟨uL, vL, L₁, L₂, hP₁, hP₂, _⟩
    rw [hcost_eq] at hnone
    have hx : x ∈ startLeaves := hstart x uL L₁ hP₁
    have hy : y ∈ next.leaves := hnext_y vL y L₂ hP₂
    have huL : uL ∈ prefEndLeaves := hend x uL L₁ hP₁
    have hvL : vL ∈ next.leaves := hnext_v vL y L₂ hP₂
    simp only [hx, hy, ↓reduceIte, Option.map_eq_none_iff] at hnone
    have hnone_v := minByListM_spec_none.1 hnone vL hvL
    simp only [hvL, ↓reduceIte] at hnone_v
    cases hpcL : pref.cost x uL with
    | none => exact h₁.2 x uL hpcL L₁ hP₁
    | some cpL =>
      cases hncL : next.cost vL y with
      | none => exact h₂.2 vL y hncL L₂ hP₂
      | some cnL =>
        cases henterL : (minByListM prefEndLeaves fun u ↦
            (pref.cost x u).map fun cp ↦ (cp + D u vL, u)).ret with
        | none =>
          have := (minByListM_spec_none.1 henterL) uL huL
          simp [hpcL] at this
        | some ceuL =>
          simp [henterL, hncL] at hnone_v

/-- Run `chainStepM` left-to-right across a nonempty list of child `DPNode`s. -/
@[expose] def chainListM {α : Type*} [DecidableEq α] (D : α → α → ℕ) :
    List (DPNode α) → TimeM ℕ (DPNode α)
  | [] => pure ⟨[], fun _ _ ↦ none, fun _ _ acc ↦ pure acc⟩
  | [t] => pure t
  | t₀ :: t₁ :: rest => do
    let first ← chainStepM D t₀.leaves t₀.leaves t₀ t₁
    go t₀.leaves t₁.leaves first rest
where
  /-- Helper folding `chainStepM` over remaining child nodes. -/
  go (startLeaves lastLeaves : List α) (acc : DPNode α) : List (DPNode α) → TimeM ℕ (DPNode α)
    | [] => pure acc
    | next :: rest => do
      let acc' ← chainStepM D startLeaves lastLeaves acc next
      go startLeaves next.leaves acc' rest

private theorem chainListM_go_time_le {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (startLeaves : List α) (N : ℕ) (hstart : startLeaves.length ≤ N) :
    ∀ (lastLeaves : List α) (acc : DPNode α) (rest : List (DPNode α)),
      (∀ t ∈ rest, 1 ≤ t.leaves.length ∧ t.leaves.length ≤ N) →
      1 ≤ lastLeaves.length →
      (chainListM.go D startLeaves lastLeaves acc rest).time ≤
        5 * N * ((rest.zip (lastLeaves :: rest.map DPNode.leaves)).map
          (fun p ↦ p.1.leaves.length * p.2.length)).sum +
        5 * N * ((rest.map fun t ↦ startLeaves.length * t.leaves.length).sum)
  | _, _, [], _, _ => by simp [chainListM.go]
  | lastLeaves, acc, next :: rest, hrest, hlast => by
    simp only [chainListM.go, TimeM.time_bind, chainStepM_time]
    have hnext := hrest next (by simp)
    have ih := chainListM_go_time_le D startLeaves N hstart next.leaves
      (chainStepM D startLeaves lastLeaves acc next).ret rest
      (fun t ht ↦ hrest t (by simp [ht])) hnext.1
    have hstep :
        startLeaves.length * (next.leaves.length * (lastLeaves.length + 1) +
          next.leaves.length * (next.leaves.length + 1) + 1) ≤
        5 * N * (next.leaves.length * lastLeaves.length) +
          5 * N * (startLeaves.length * next.leaves.length) := by
      have h1 : startLeaves.length * (next.leaves.length * (lastLeaves.length + 1)) ≤
          2 * N * (next.leaves.length * lastLeaves.length) := by
        have ha : lastLeaves.length + 1 ≤ 2 * lastLeaves.length := by omega
        have hb : next.leaves.length * (lastLeaves.length + 1) ≤
            2 * (next.leaves.length * lastLeaves.length) := by nlinarith
        nlinarith
      have h2 : startLeaves.length * (next.leaves.length * (next.leaves.length + 1) + 1) ≤
          3 * N * (startLeaves.length * next.leaves.length) := by
        have ha : next.leaves.length * (next.leaves.length + 1) + 1 ≤
            3 * N * next.leaves.length := by nlinarith
        nlinarith
      nlinarith
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    linarith

/-- Running time bound for a single Q-node chain pass: `O(|S| * nodeCrossPairs cs)`. -/
theorem chainListM_time_le_of_trees {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (nodes : List (DPNode α))
    (hlen : nodes.length = cs.length)
    (hleaves : ∀ i (hi : i < cs.length), (nodes[i]'(by omega)).leaves = cs[i].leavesList)
    (hprop : ∀ c ∈ cs, c.Proper) :
    (chainListM D nodes).time ≤
      10 * (cs.map fun c ↦ c.leavesList.length).sum * nodeCrossPairs cs := by
  let S := (cs.map fun c ↦ c.leavesList.length).sum
  rcases hnodes : nodes with _ | ⟨t₀, rest0⟩
  · simp [chainListM]
  · rcases rest0 with _ | ⟨t₁, rest⟩
    · simp [chainListM]
    · simp only [chainListM, TimeM.time_bind, chainStepM_time]
      have hlen2 : 2 ≤ cs.length := by rw [← hlen, hnodes]; simp
      have hpos : ∀ t ∈ t₀ :: t₁ :: rest, 1 ≤ t.leaves.length ∧ t.leaves.length ≤ S := by
        intro t ht
        rw [← hnodes] at ht
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        have hi' : i < cs.length := by omega
        rw [hleaves i hi']
        refine ⟨(hprop _ (List.getElem_mem hi')).leavesList_length_pos, ?_⟩
        exact List.le_sum_of_mem (List.mem_map.2 ⟨cs[i], List.getElem_mem hi', rfl⟩)
      have ht0 := hpos t₀ (by simp)
      have ht1 := hpos t₁ (by simp)
      have hgo := chainListM_go_time_le D t₀.leaves S ht0.2 t₁.leaves
        (chainStepM D t₀.leaves t₀.leaves t₀ t₁).ret rest
        (fun t ht ↦ hpos t (by simp [ht])) ht1.1
      have hfirst :
          t₀.leaves.length * (t₁.leaves.length * (t₀.leaves.length + 1) +
            t₁.leaves.length * (t₁.leaves.length + 1) + 1) ≤
          5 * S * (t₀.leaves.length * t₁.leaves.length) := by
        have h1 : t₁.leaves.length * (t₀.leaves.length + 1) ≤
            2 * t₀.leaves.length * t₁.leaves.length := by nlinarith
        have h2 : t₁.leaves.length * (t₁.leaves.length + 1) + 1 ≤
            3 * S * t₁.leaves.length := by nlinarith
        nlinarith
      let a : Fin cs.length → ℕ := fun i ↦ cs[i.val].leavesList.length
      have hsum_adj :
          t₀.leaves.length * t₁.leaves.length +
            ((rest.zip (t₁.leaves :: rest.map DPNode.leaves)).map
              (fun p ↦ p.1.leaves.length * p.2.length)).sum ≤
          nodeCrossPairs cs := by
        rw [nodeCrossPairs_eq_fin_sum]
        have hzip_eq : ∀ (l : List (DPNode α)) (k : ℕ) (hk : k + 1 ≤ nodes.length)
            (prev : List α), l = nodes.drop (k + 1) →
            prev = (nodes[k]'(by omega)).leaves →
            ((l.zip (prev :: l.map DPNode.leaves)).map
              (fun p ↦ p.1.leaves.length * p.2.length)).sum ≤
            ∑ i : Fin cs.length,
              if k < i.val then
                ∑ j ∈ Finset.univ.erase i, a i * a j
              else 0 := by
          intro l
          induction l with
          | nil =>
            intro _ _ _ _ _
            simp
          | cons nxt tl ih =>
            intro k hk prev hl hprev
            have hlt_k1 : k + 1 < nodes.length := by
              have hlen_drop : (nodes.drop (k + 1)).length = (nxt :: tl).length :=
                congrArg List.length hl.symm
              simp at hlen_drop; omega
            have hnxt : nxt = nodes[k + 1]'hlt_k1 := by
              have hdrop := List.drop_eq_getElem_cons hlt_k1
              rw [hdrop] at hl
              exact (List.cons.inj hl).1
            have htl : tl = nodes.drop (k + 2) := by
              have hdrop : nodes.drop (k + 1) = nodes[k + 1]'hlt_k1 :: nodes.drop (k + 2) :=
                List.drop_eq_getElem_cons hlt_k1
              rw [hdrop, ← hnxt] at hl
              exact (List.cons.inj hl).2
            have ih_val := ih (k + 1) (by omega) nxt.leaves htl (by rw [hnxt])
            simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
            let idx1 : Fin cs.length := ⟨k + 1, by omega⟩
            let idx0 : Fin cs.length := ⟨k, by omega⟩
            have hne : idx0 ≠ idx1 := fun h ↦ by
              have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
            have hterm : nxt.leaves.length * prev.length ≤
                ∑ j ∈ Finset.univ.erase idx1, a idx1 * a j := by
              have hmem : idx0 ∈ Finset.univ.erase idx1 :=
                Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩
              have heq1 : nxt.leaves.length = a idx1 := by
                rw [hnxt, hleaves (k + 1) (by omega)]
              have heq0 : prev.length = a idx0 := by
                rw [hprev, hleaves k (by omega)]
              rw [heq1, heq0]
              exact Finset.single_le_sum (f := fun j ↦ a idx1 * a j) (fun _ _ ↦ Nat.zero_le _) hmem
            have hsplit :
                (∑ i : Fin cs.length, if k < i.val then
                  ∑ j ∈ Finset.univ.erase i, a i * a j else 0) =
                (∑ j ∈ Finset.univ.erase idx1, a idx1 * a j) +
                (∑ i : Fin cs.length, if k + 1 < i.val then
                  ∑ j ∈ Finset.univ.erase i, a i * a j else 0) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
              have hhead : (if k < idx1.val then
                  ∑ j ∈ Finset.univ.erase idx1, a idx1 * a j else 0) =
                  ∑ j ∈ Finset.univ.erase idx1, a idx1 * a j := by simp [idx1]
              rw [hhead]
              congr 1
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx1)]
              have hzero : (if k + 1 < idx1.val then
                  ∑ j ∈ Finset.univ.erase idx1, a idx1 * a j else 0) = 0 := by simp [idx1]
              rw [hzero, zero_add]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hne_i : i.val ≠ k + 1 := fun h ↦ (Finset.mem_erase.1 hi).1 (Fin.ext h)
              by_cases hgt : k < i.val
              · have hgt' : k + 1 < i.val := by omega
                simp [hgt, hgt']
              · have hgt' : ¬(k + 1 < i.val) := by omega
                simp [hgt, hgt']
            linarith
        have hdrop2 : rest = nodes.drop 2 := by rw [hnodes]; rfl
        have hprev1 : t₁.leaves = (nodes[1]'(by omega)).leaves := by simp [hnodes]
        have hrest_le := hzip_eq rest 1 (by omega) t₁.leaves hdrop2 hprev1
        let idx0 : Fin cs.length := ⟨0, by omega⟩
        let idx1 : Fin cs.length := ⟨1, by omega⟩
        have hterm0 : t₀.leaves.length * t₁.leaves.length ≤
            ∑ j ∈ Finset.univ.erase idx0, a idx0 * a j := by
          have h0 : t₀.leaves.length = a idx0 := by
            have := hleaves 0 (by omega); subst hnodes; exact congrArg List.length this
          have h1 : t₁.leaves.length = a idx1 := by
            have := hleaves 1 (by omega); subst hnodes; exact congrArg List.length this
          rw [h0, h1]
          exact Finset.single_le_sum (f := fun j ↦ a idx0 * a j) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.2 ⟨by intro h; have := congrArg Fin.val h; simp [idx0, idx1] at this,
              Finset.mem_univ _⟩)
        have hsum_le :
            (∑ j ∈ Finset.univ.erase idx0, a idx0 * a j) +
            (∑ i : Fin cs.length, if 1 < i.val then
              ∑ j ∈ Finset.univ.erase i, a i * a j else 0) ≤
            ∑ i : Fin cs.length, ∑ j ∈ Finset.univ.erase i, a i * a j := by
          conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          refine Nat.add_le_add_left ?_ _
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          have hz : (if 1 < idx0.val then ∑ j ∈ Finset.univ.erase idx0, a idx0 * a j else 0) = 0 :=
            by simp [idx0]
          rw [hz, zero_add]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> omega
        linarith
      have hsum_from0 :
          (rest.map fun t ↦ t₀.leaves.length * t.leaves.length).sum ≤ nodeCrossPairs cs := by
        rw [nodeCrossPairs_eq_fin_sum]
        let idx0 : Fin cs.length := ⟨0, by omega⟩
        have h0 : t₀.leaves.length = a idx0 := by
          have := hleaves 0 (by omega); subst hnodes; exact congrArg List.length this
        have hle_row : (rest.map fun t ↦ t₀.leaves.length * t.leaves.length).sum ≤
            ∑ j ∈ Finset.univ.erase idx0, a idx0 * a j := by
          have haux : ∀ (l : List (DPNode α)) (k : ℕ), 1 ≤ k →
              l = nodes.drop k →
              (l.map fun t ↦ a idx0 * t.leaves.length).sum ≤
                ∑ j : Fin cs.length, if k ≤ j.val then a idx0 * a j else 0 := by
            intro l
            induction l with
            | nil => intro _ _ _; simp
            | cons nxt tl ih =>
              intro k hk hl
              have hlt_k : k < nodes.length := by
                have := congrArg List.length hl.symm; simp at this; omega
              have hnxt : nxt = nodes[k]'hlt_k := by
                have hdrop := List.drop_eq_getElem_cons hlt_k
                rw [hdrop] at hl
                exact (List.cons.inj hl).1
              have htl : tl = nodes.drop (k + 1) := by
                have hdrop := List.drop_eq_getElem_cons hlt_k
                rw [hdrop, ← hnxt] at hl
                exact (List.cons.inj hl).2
              have ih_v := ih (k + 1) (by omega) htl
              simp only [List.map_cons, List.sum_cons]
              let idxk : Fin cs.length := ⟨k, by omega⟩
              have hlen_nxt : nxt.leaves.length = a idxk := by
                rw [hnxt, hleaves k (by omega)]
              rw [hlen_nxt]
              have hsplit :
                  (∑ j : Fin cs.length, if k ≤ j.val then a idx0 * a j else 0) =
                  a idx0 * a idxk +
                  (∑ j : Fin cs.length, if k + 1 ≤ j.val then a idx0 * a j else 0) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxk)]
                have hhd : (if k ≤ idxk.val then a idx0 * a idxk else 0) = a idx0 * a idxk := by
                  simp [idxk]
                rw [hhd]; congr 1
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idxk)]
                have hz : (if k + 1 ≤ idxk.val then a idx0 * a idxk else 0) = 0 := by simp [idxk]
                rw [hz, zero_add]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hnej : j.val ≠ k := fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)
                by_cases hge : k ≤ j.val
                · have hge' : k + 1 ≤ j.val := by omega
                  simp [hge, hge']
                · have hge' : ¬(k + 1 ≤ j.val) := by omega
                  simp [hge, hge']
              linarith
          have h1 := haux rest 2 (by omega) (by rw [hnodes]; rfl)
          rw [h0]
          refine h1.trans ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          have hz : (if 2 ≤ idx0.val then a idx0 * a idx0 else 0) = 0 := by simp [idx0]
          rw [hz, zero_add]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs <;> omega
        exact hle_row.trans (Finset.single_le_sum
          (f := fun i : Fin cs.length ↦ ∑ j ∈ Finset.univ.erase i, a i * a j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ idx0))
      change _ ≤ 10 * S * nodeCrossPairs cs
      nlinarith

/-- Forward Q-node order predicate on a list of child trees `cs`. -/
private def ChainTreeOrder {α : Type*} : List (PQTree α) → α → α → List α → Prop
  | [], _, _, _ => False
  | [c], x, y, L => TreeOrder c x y L
  | c :: rest, x, y, L =>
    ∃ u v L₁ L₂, TreeOrder c x u L₁ ∧ ChainTreeOrder rest v y L₂ ∧ L = L₁ ++ L₂

private theorem chainTreeOrder_eq_flatMap {α : Type*} (cs : List (PQTree α)) (hne : cs ≠ [])
    (hprop : ∀ c ∈ cs, c.Proper) (x y : α) (L : List α) :
    ChainTreeOrder cs x y L ↔
      (∃ ls : Fin cs.length → List α,
        (∀ i, MemPerms (cs[i.val]'i.isLt) (ls i)) ∧
        L = (List.finRange cs.length).flatMap ls) ∧
      (∃ h : L ≠ [], L.head h = x ∧ L.getLast h = y) := by
  induction cs generalizing x y L with
  | nil => exact absurd rfl hne
  | cons c rest ih =>
    cases rest with
    | nil =>
      constructor
      · rintro ⟨hmem, hneL, hh, hl⟩
        refine ⟨⟨fun _ ↦ L, fun i ↦ by
          have hlen1 : [c].length = 1 := rfl
          have hi : i.val = 0 := by have := i.isLt; omega
          simpa [hi] using hmem, ?_⟩, hneL, hh, hl⟩
        have hfr : List.finRange 1 = [0] := by decide
        change L = (List.finRange 1).flatMap (fun _ ↦ L)
        rw [hfr]; simp
      · rintro ⟨⟨ls, hls, rfl⟩, hneL, hh, hl⟩
        have hfr : List.finRange 1 = [0] := by decide
        have heq : (List.finRange [c].length).flatMap ls = ls 0 := by
          change (List.finRange 1).flatMap ls = _; rw [hfr]; simp
        have h0 : MemPerms c (ls 0) := by simpa using hls 0
        have hh' : (ls 0).head (heq ▸ hneL) = x := (list_head_eq_of_eq heq hneL).symm.trans hh
        have hl' : (ls 0).getLast (heq ▸ hneL) = y := (list_getLast_eq_of_eq heq hneL).symm.trans hl
        rw [heq]
        exact ⟨h0, heq ▸ hneL, hh', hl'⟩
    | cons c₂ rest₂ =>
      have hrest_ne : c₂ :: rest₂ ≠ [] := List.cons_ne_nil _ _
      have hprop_rest : ∀ t ∈ c₂ :: rest₂, t.Proper := fun t ht ↦ hprop t (by simp [ht])
      constructor
      · rintro ⟨u, v, L₁, L₂, ⟨hmem₁, hne₁, hh₁, _⟩, hrest, rfl⟩
        obtain ⟨⟨ls₂, hls₂, hL₂⟩, hne₂, _, hl₂⟩ :=
          (ih hrest_ne hprop_rest v y L₂).1 hrest
        let ls : Fin (c :: c₂ :: rest₂).length → List α :=
          Fin.cases L₁ ls₂
        refine ⟨⟨ls, fun i ↦ ?_, ?_⟩, List.append_ne_nil_of_left_ne_nil hne₁ _,
          by rw [List.head_append_of_ne_nil hne₁]; exact hh₁,
          by rw [List.getLast_append_of_ne_nil _ hne₂]; exact hl₂⟩
        · refine Fin.cases ?_ ?_ i
          · exact hmem₁
          · intro j; exact hls₂ j
        · rw [hL₂]
          change L₁ ++ (List.finRange (c₂ :: rest₂).length).flatMap ls₂ =
            (List.finRange ((c₂ :: rest₂).length + 1)).flatMap ls
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
          simp [ls]
      · rintro ⟨⟨ls, hls, rfl⟩, hneL, hh, hl⟩
        have hflat : (List.finRange (c :: c₂ :: rest₂).length).flatMap ls =
            ls 0 ++ (List.finRange (c₂ :: rest₂).length).flatMap (fun i ↦ ls i.succ) := by
          change (List.finRange ((c₂ :: rest₂).length + 1)).flatMap ls = _
          rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        have hmem₁ : MemPerms c (ls 0) := by simpa using hls 0
        have hne₁ : ls 0 ≠ [] := hmem₁.nonempty (hprop c (by simp))
        let L₂ := (List.finRange (c₂ :: rest₂).length).flatMap (fun i ↦ ls i.succ)
        have hls₂ : ∀ i : Fin (c₂ :: rest₂).length, MemPerms ((c₂ :: rest₂)[i.val]'i.isLt)
            (ls i.succ) := fun i ↦ by simpa using hls i.succ
        have hne₂ : L₂ ≠ [] := by
          have h0 : MemPerms c₂ (ls (0 : Fin (c₂ :: rest₂).length).succ) := by
            simpa using hls₂ 0
          have h0ne := h0.nonempty (hprop c₂ (by simp))
          have hfr : List.finRange (c₂ :: rest₂).length =
              0 :: (List.finRange rest₂.length).map Fin.succ := List.finRange_succ
          change (List.finRange (c₂ :: rest₂).length).flatMap (fun i ↦ ls i.succ) ≠ []
          rw [hfr, List.flatMap_cons]
          exact List.append_ne_nil_of_left_ne_nil h0ne _
        have hh' : (ls 0).head hne₁ = x := by
          have h1 := (list_head_eq_of_eq hflat hneL).symm.trans hh
          simpa [List.head_append_of_ne_nil hne₁] using h1
        have hl' : L₂.getLast hne₂ = y := by
          have h1 := (list_getLast_eq_of_eq hflat hneL).symm.trans hl
          have h2 : (ls 0 ++ L₂).getLast (hflat ▸ hneL) = L₂.getLast hne₂ :=
            List.getLast_append_of_ne_nil (hflat ▸ hneL) hne₂
          exact h2.symm.trans h1
        rw [hflat]
        refine ⟨(ls 0).getLast hne₁, L₂.head hne₂, ls 0, L₂, ⟨hmem₁, hne₁, hh', rfl⟩, ?_, rfl⟩
        exact (ih hrest_ne hprop_rest (L₂.head hne₂) y L₂).2
          ⟨⟨fun i ↦ ls i.succ, hls₂, rfl⟩, hne₂, rfl, hl'⟩

private theorem chainTreeOrder_mem_first {α : Type*} {c : PQTree α} {rest : List (PQTree α)}
    {x y : α} {L : List α} (h : ChainTreeOrder (c :: rest) x y L) :
    x ∈ c.leavesList := by
  cases rest with
  | nil =>
    obtain ⟨hmem, hne, hh, _⟩ := h
    rw [← hh]
    exact hmem.mem_leavesList (List.head_mem hne)
  | cons _ _ =>
    obtain ⟨_, _, L₁, _, ⟨hmem, hne, hh, _⟩, _, _⟩ := h
    rw [← hh]
    exact hmem.mem_leavesList (List.head_mem hne)

private theorem chainTreeOrder_mem_last {α : Type*} :
    ∀ {cs : List (PQTree α)} (hne : cs ≠ []) {x y : α} {L : List α},
      ChainTreeOrder cs x y L → y ∈ (cs.getLast hne).leavesList
  | [], hne, _, _, _, _ => absurd rfl hne
  | [c], _, _, _, _, ⟨hmem, hneL, _, hl⟩ => by
    rw [List.getLast_singleton, ← hl]
    exact hmem.mem_leavesList (List.getLast_mem hneL)
  | _ :: c₂ :: rest, _, _, _, _, ⟨_, _, _, L₂, _, hrest, _⟩ => by
    rw [List.getLast_cons (List.cons_ne_nil c₂ rest)]
    exact chainTreeOrder_mem_last (List.cons_ne_nil c₂ rest) hrest

private theorem chainTreeOrder_nonempty_last {α : Type*} :
    ∀ {cs : List (PQTree α)} {x y : α} {L : List α},
      ChainTreeOrder cs x y L → ∃ h : L ≠ [], L.getLast h = y
  | [], _, _, _, h => False.elim h
  | [_], _, _, _, ⟨_, hne, _, hl⟩ => ⟨hne, hl⟩
  | _ :: _ :: _, _, _, _, ⟨_, _, _, L₂, _, hrest, rfl⟩ => by
    obtain ⟨hne₂, hl₂⟩ := chainTreeOrder_nonempty_last hrest
    exact ⟨List.append_ne_nil_of_right_ne_nil _ hne₂,
      by rw [List.getLast_append_of_ne_nil _ hne₂]; exact hl₂⟩

private theorem chainListM_go_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    {startLeaves : List α} :
    ∀ (prefTrees restTrees : List (PQTree α)) (hne_pref : prefTrees ≠ [])
      (acc : DPNode α) (restNodes : List (DPNode α))
      (bAcc : ℕ) (restBounds : List ℕ)
      (hlen : restNodes.length = restTrees.length)
      (hblen : restBounds.length = restTrees.length),
      (∀ x y L, ChainTreeOrder prefTrees x y L → x ∈ startLeaves) →
      acc.Satisfies D (ChainTreeOrder prefTrees) bAcc →
      (∀ i (hi : i < restTrees.length),
        (restNodes[i]'(by omega)).leaves = restTrees[i].leavesList ∧
        (restNodes[i]'(by omega)).Satisfies D (TreeOrder restTrees[i])
          (restBounds[i]'(by omega))) →
      (chainListM.go D startLeaves (prefTrees.getLast hne_pref).leavesList acc
          restNodes).ret.Satisfies
        D (ChainTreeOrder (prefTrees ++ restTrees))
        (bAcc + restTrees.length + restBounds.sum) := by
  intro prefTrees restTrees
  induction restTrees generalizing prefTrees with
  | nil =>
    intro hne_pref acc restNodes bAcc restBounds hlen hblen _ hacc _
    cases restNodes with
    | nil =>
      cases restBounds with
      | nil => simpa [chainListM.go] using hacc
      | cons _ _ => simp at hblen
    | cons _ _ => simp at hlen
  | cons nextT restT ih =>
    intro hne_pref acc restNodes bAcc restBounds hlen hblen hstart hacc hrest
    cases restNodes with
    | nil => simp at hlen
    | cons nextN restN =>
      cases restBounds with
      | nil => simp at hblen
      | cons bNext bRest =>
        have h0 := hrest 0 (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hstep := chainStepM_satisfies D
          (startLeaves := startLeaves) (prefEndLeaves := (prefTrees.getLast hne_pref).leavesList)
          hacc h0.2 hstart
          (fun x u L₁ hP ↦ chainTreeOrder_mem_last hne_pref hP)
          (fun v y L₂ ⟨hmem, hne, hh, _⟩ ↦ by
            rw [h0.1, ← hh]; exact hmem.mem_leavesList (List.head_mem hne))
          (fun v y L₂ ⟨hmem, hne, _, hl⟩ ↦ by
            rw [h0.1, ← hl]; exact hmem.mem_leavesList (List.getLast_mem hne))
          (fun _ _ _ hP ↦ chainTreeOrder_nonempty_last hP)
          (fun _ _ _ ⟨_, hne, hh, _⟩ ↦ ⟨hne, hh⟩)
        have hchain_equiv : ∀ x y L,
            ChainOrder (ChainTreeOrder prefTrees) (TreeOrder nextT) x y L ↔
            ChainTreeOrder (prefTrees ++ [nextT]) x y L := by
          have haux : ∀ (ps : List (PQTree α)) (hps : ps ≠ []) (x y : α) (L : List α),
              ChainOrder (ChainTreeOrder ps) (TreeOrder nextT) x y L ↔
              ChainTreeOrder (ps ++ [nextT]) x y L := by
            intro ps
            induction ps with
            | nil => intro h; exact absurd rfl h
            | cons p ps' ihp =>
              intro _ x y L
              cases ps' with
              | nil => rfl
              | cons p₂ ps₂ =>
                constructor
                · rintro ⟨u, v, L₁, L₂, ⟨u₁, v₁, A, B, hA, hB, rfl⟩, hL₂, rfl⟩
                  refine ⟨u₁, v₁, A, B ++ L₂, hA, ?_, by simp [List.append_assoc]⟩
                  exact (ihp (List.cons_ne_nil p₂ ps₂) v₁ y (B ++ L₂)).1
                    ⟨u, v, B, L₂, hB, hL₂, rfl⟩
                · rintro ⟨u₁, v₁, A, C, hA, hC, rfl⟩
                  obtain ⟨u, v, B, L₂, hB, hL₂, rfl⟩ :=
                    (ihp (List.cons_ne_nil p₂ ps₂) v₁ y C).2 hC
                  exact ⟨u, v, A ++ B, L₂, ⟨u₁, v₁, A, B, hA, hB, rfl⟩, hL₂,
                    by simp [List.append_assoc]⟩
          exact haux prefTrees hne_pref
        have hstep' :
            (chainStepM D startLeaves (prefTrees.getLast hne_pref).leavesList acc
                nextN).ret.Satisfies
              D (ChainTreeOrder (prefTrees ++ [nextT])) (1 + bNext + bAcc) := by
          refine ⟨fun x y c hc ↦ ?_, fun x y hnone L hL ↦
            hstep.2 x y hnone L ((hchain_equiv x y L).2 hL)⟩
          obtain ⟨hle, hrec⟩ := hstep.1 x y c hc
          refine ⟨fun L hL ↦ hle L ((hchain_equiv x y L).2 hL), fun accL ↦ ?_⟩
          obtain ⟨L, hL, hcost, hret, htime⟩ := hrec accL
          exact ⟨L, (hchain_equiv x y L).1 hL, hcost, hret, htime⟩
        have hne_app : prefTrees ++ [nextT] ≠ [] := List.append_ne_nil_of_right_ne_nil _ (by simp)
        have hlast_app : ((prefTrees ++ [nextT]).getLast hne_app).leavesList = nextN.leaves := by
          rw [List.getLast_append_singleton, h0.1]
        have hstart_app :
            ∀ x y L, ChainTreeOrder (prefTrees ++ [nextT]) x y L → x ∈ startLeaves := by
          intro x y L hL
          obtain ⟨u, _, L₁, _, hL₁, _, _⟩ := (hchain_equiv x y L).2 hL
          exact hstart x u L₁ hL₁
        have hih := ih (prefTrees ++ [nextT]) hne_app
          (chainStepM D startLeaves (prefTrees.getLast hne_pref).leavesList acc nextN).ret
          restN (1 + bNext + bAcc) bRest (by simpa using hlen) (by simpa using hblen)
          hstart_app hstep' (fun i hi ↦ by
            have := hrest (i + 1) (by simp; omega)
            simpa using this)
        simp only [chainListM.go, TimeM.ret_bind]
        rw [← hlast_app]
        have heq_list : (prefTrees ++ [nextT]) ++ restT = prefTrees ++ (nextT :: restT) := by
          simp
        rw [heq_list] at hih
        have hbound : 1 + bNext + bAcc + restT.length + bRest.sum =
            bAcc + (nextT :: restT).length + (bNext :: bRest).sum := by
          simp; omega
        rw [hbound] at hih
        exact hih

private theorem chainListM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (nodes : List (DPNode α)) (bounds : List ℕ)
    (hlen : nodes.length = cs.length) (hblen : bounds.length = cs.length)
    (h2 : 2 ≤ cs.length)
    (hnodes : ∀ i (hi : i < cs.length),
      (nodes[i]'(by omega)).leaves = cs[i].leavesList ∧
      (nodes[i]'(by omega)).Satisfies D (TreeOrder cs[i]) (bounds[i]'(by omega))) :
    (chainListM D nodes).ret.Satisfies D (ChainTreeOrder cs)
      ((cs.length - 1) + bounds.sum) := by
  rcases hcs : cs with _ | ⟨c₀, rest0⟩
  · simp [hcs] at h2
  · rcases rest0 with _ | ⟨c₁, rest⟩
    · simp [hcs] at h2
    · subst hcs
      rcases nodes with _ | ⟨n₀, nrest0⟩
      · simp at hlen
      · rcases nrest0 with _ | ⟨n₁, nrest⟩
        · simp at hlen
        · rcases bounds with _ | ⟨b₀, brest0⟩
          · simp at hblen
          · rcases brest0 with _ | ⟨b₁, brest⟩
            · simp at hblen
            · have h0 := hnodes 0 (by simp)
              have h1 := hnodes 1 (by simp)
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1
              have hstep := chainStepM_satisfies D
                (startLeaves := n₀.leaves) (prefEndLeaves := n₀.leaves) h0.2 h1.2
                (fun x _ _ ⟨hmem, hne, hh, _⟩ ↦ by
                  rw [h0.1, ← hh]; exact hmem.mem_leavesList (List.head_mem hne))
                (fun _ u _ ⟨hmem, hne, _, hl⟩ ↦ by
                  rw [h0.1, ← hl]; exact hmem.mem_leavesList (List.getLast_mem hne))
                (fun v _ _ ⟨hmem, hne, hh, _⟩ ↦ by
                  rw [h1.1, ← hh]; exact hmem.mem_leavesList (List.head_mem hne))
                (fun _ y _ ⟨hmem, hne, _, hl⟩ ↦ by
                  rw [h1.1, ← hl]; exact hmem.mem_leavesList (List.getLast_mem hne))
                (fun _ _ _ ⟨_, hne, _, hl⟩ ↦ ⟨hne, hl⟩)
                (fun _ _ _ ⟨_, hne, hh, _⟩ ↦ ⟨hne, hh⟩)
              have hne2 : [c₀, c₁] ≠ [] := by simp
              have hlast2 : ([c₀, c₁].getLast hne2).leavesList = n₁.leaves := by
                simp [h1.1]
              have hstart2 :
                  ∀ x y L, ChainTreeOrder [c₀, c₁] x y L → x ∈ n₀.leaves := fun x y L hL ↦ by
                rw [h0.1]; exact chainTreeOrder_mem_first hL
              have hgo := chainListM_go_satisfies D [c₀, c₁] rest hne2
                (chainStepM D n₀.leaves n₀.leaves n₀ n₁).ret nrest (1 + b₁ + b₀) brest
                (by simpa using hlen) (by simpa using hblen) hstart2 hstep
                (fun i hi ↦ by
                  have := hnodes (i + 2) (by simp; omega)
                  simpa using this)
              simp only [chainListM, TimeM.ret_bind]
              rw [← hlast2]
              have heq_list : [c₀, c₁] ++ rest = c₀ :: c₁ :: rest := rfl
              rw [heq_list] at hgo
              have hbd : 1 + b₁ + b₀ + rest.length + brest.sum =
                  ((c₀ :: c₁ :: rest).length - 1) + (b₀ :: b₁ :: brest).sum := by
                simp; omega
              rw [hbd] at hgo
              exact hgo

/-- Combine forward and reverse chain DPs into a Q-node `DPNode`. -/
@[expose] def qNodeDPM {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (nodes : List (DPNode α)) : TimeM ℕ (DPNode α) := do
  let fwd ← chainListM D nodes
  let rev ← chainListM D nodes.reverse
  pure
    { leaves := (nodes.map DPNode.leaves).flatten
      cost := fun x y ↦
        match fwd.cost x y, rev.cost x y with
        | some c₁, some c₂ => some (min c₁ c₂)
        | some c₁, none => some c₁
        | none, some c₂ => some c₂
        | none, none => none
      recon := fun x y acc ↦ do
        TimeM.tick 1
        match fwd.cost x y, rev.cost x y with
        | some c₁, some c₂ =>
          if c₁ ≤ c₂ then fwd.recon x y acc else rev.recon x y acc
        | some _, none => fwd.recon x y acc
        | none, some _ => rev.recon x y acc
        | none, none => pure acc }

private theorem memPerms_qNode_iff_chainTreeOrder {α : Type*} (cs : List (PQTree α))
    (h2 : 2 ≤ cs.length) (hprop : ∀ c ∈ cs, c.Proper) (x y : α) (L : List α) :
    TreeOrder (.qNode cs) x y L ↔
      ChainTreeOrder cs x y L ∨ ChainTreeOrder cs.reverse x y L := by
  have hne : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hne_rev : cs.reverse ≠ [] := by simpa using hne
  have hprop_rev : ∀ c ∈ cs.reverse, c.Proper := fun c hc ↦ hprop c (List.mem_reverse.1 hc)
  rw [chainTreeOrder_eq_flatMap cs hne hprop,
    chainTreeOrder_eq_flatMap cs.reverse hne_rev hprop_rev]
  constructor
  · rintro ⟨hmem, hneL, hh, hl⟩
    cases hmem with
    | qNode_fwd _ ls hls =>
      exact Or.inl ⟨⟨ls, hls, rfl⟩, hneL, hh, hl⟩
    | qNode_rev _ ls hls =>
      right
      let e : Fin cs.reverse.length ≃ Fin cs.length := finCongr (List.length_reverse)
      let ls' : Fin cs.reverse.length → List α := fun i ↦ ls (Fin.rev (e i))
      refine ⟨⟨ls', fun i ↦ ?_, ?_⟩, hneL, hh, hl⟩
      · have hget : cs.reverse[i.val]'i.isLt = cs[(Fin.rev (e i)).val]'(Fin.rev (e i)).isLt := by
          rw [List.getElem_reverse]
          congr 1
          simp only [e, finCongr_apply, Fin.val_rev, Fin.val_cast]
          omega
        rw [hget]
        exact hls (Fin.rev (e i))
      · have hrev_fr : (List.finRange cs.length).reverse =
            (List.finRange cs.reverse.length).map fun i ↦ Fin.rev (e i) := by
          apply List.ext_getElem (by simp)
          intro k hk _
          rw [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
          apply Fin.ext
          simp only [e, finCongr_apply, Fin.val_rev, Fin.val_cast, List.length_finRange]
          omega
        rw [hrev_fr, List.flatMap_map]
  · rintro (⟨⟨ls, hls, rfl⟩, hneL, hh, hl⟩ | ⟨⟨ls', hls', rfl⟩, hneL, hh, hl⟩)
    · exact ⟨MemPerms.qNode_fwd cs ls hls, hneL, hh, hl⟩
    · let e : Fin cs.reverse.length ≃ Fin cs.length := finCongr (List.length_reverse)
      let ls : Fin cs.length → List α := fun i ↦ ls' (e.symm (Fin.rev i))
      have hls : ∀ i : Fin cs.length, MemPerms (cs[i.val]'i.isLt) (ls i) := fun i ↦ by
        have hval : (e.symm (Fin.rev i)).val = cs.length - (i.val + 1) := by
          simp [e, Fin.val_rev]
        have hget : cs[i.val]'i.isLt =
            cs.reverse[(e.symm (Fin.rev i)).val]'(e.symm (Fin.rev i)).isLt := by
          rw [List.getElem_reverse]
          congr 1
          rw [hval]
          omega
        rw [hget]
        exact hls' (e.symm (Fin.rev i))
      have hflat : (List.finRange cs.reverse.length).flatMap ls' =
          (List.finRange cs.length).reverse.flatMap ls := by
        have hrev_fr : (List.finRange cs.length).reverse =
            (List.finRange cs.reverse.length).map fun i ↦ Fin.rev (e i) := by
          apply List.ext_getElem (by simp)
          intro k hk _
          rw [List.getElem_reverse, List.getElem_map, List.getElem_finRange, List.getElem_finRange]
          apply Fin.ext
          simp only [e, finCongr_apply, Fin.val_rev, Fin.val_cast, List.length_finRange]
          omega
        rw [hrev_fr, List.flatMap_map]
        refine List.flatMap_congr fun i _ ↦ ?_
        simp [ls]
      have hh' := (list_head_eq_of_eq hflat hneL).symm.trans hh
      have hl' := (list_getLast_eq_of_eq hflat hneL).symm.trans hl
      rw [hflat]
      exact ⟨MemPerms.qNode_rev cs ls hls, hflat ▸ hneL, hh', hl'⟩

/-- Correctness, optimality, and linear reconstruction time of `qNodeDPM`. -/
theorem qNodeDPM_satisfies {α : Type*} [DecidableEq α] (D : α → α → ℕ)
    (cs : List (PQTree α)) (nodes : List (DPNode α)) (bounds : List ℕ)
    (hlen : nodes.length = cs.length) (hblen : bounds.length = cs.length)
    (h2 : 2 ≤ cs.length) (hprop : ∀ c ∈ cs, c.Proper)
    (hnodes : ∀ i (hi : i < cs.length),
      (nodes[i]'(by omega)).leaves = cs[i].leavesList ∧
      (nodes[i]'(by omega)).Satisfies D (TreeOrder cs[i]) (bounds[i]'(by omega))) :
    (qNodeDPM D nodes).ret.Satisfies D (TreeOrder (.qNode cs))
      (cs.length + bounds.sum) := by
  have hfwd := chainListM_satisfies D cs nodes bounds hlen hblen h2 hnodes
  have hrev := chainListM_satisfies D cs.reverse nodes.reverse bounds.reverse
    (by simp [hlen]) (by simp [hblen]) (by simp [h2]) (fun i hi ↦ by
      have hi' : cs.length - 1 - i < cs.length := by simp at hi; omega
      have h := hnodes (cs.length - 1 - i) hi'
      simp only [List.getElem_reverse, hlen, hblen]
      exact h)
  have hrev_bd : ((cs.reverse.length - 1) + bounds.reverse.sum) = (cs.length - 1) + bounds.sum := by
    simp
  rw [hrev_bd] at hrev
  constructor
  · intro x y c hc
    simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure] at hc
    cases hf : (chainListM D nodes).ret.cost x y with
    | none =>
      cases hr : (chainListM D nodes.reverse).ret.cost x y with
      | none => simp [hf, hr] at hc
      | some c₂ =>
        simp only [hf, hr] at hc
        obtain rfl := Option.some.inj hc
        refine ⟨fun L hL ↦ ?_, fun acc ↦ ?_⟩
        · rcases (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).1 hL with h1 | h2'
          · exact absurd h1 (hfwd.2 x y hf L)
          · exact (hrev.1 x y c₂ hr).1 L h2'
        · obtain ⟨L, hL, hcost, hret, htime⟩ := (hrev.1 x y c₂ hr).2 acc
          refine ⟨L, (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).2 (Or.inr hL), hcost,
            ?_, ?_⟩
          · simp [qNodeDPM, hf, hr, hret]
          · simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
              hf, hr]
            omega
    | some c₁ =>
      cases hr : (chainListM D nodes.reverse).ret.cost x y with
      | none =>
        simp only [hf, hr] at hc
        obtain rfl := Option.some.inj hc
        refine ⟨fun L hL ↦ ?_, fun acc ↦ ?_⟩
        · rcases (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).1 hL with h1 | h2'
          · exact (hfwd.1 x y c₁ hf).1 L h1
          · exact absurd h2' (hrev.2 x y hr L)
        · obtain ⟨L, hL, hcost, hret, htime⟩ := (hfwd.1 x y c₁ hf).2 acc
          refine ⟨L, (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).2 (Or.inl hL), hcost,
            ?_, ?_⟩
          · simp [qNodeDPM, hf, hr, hret]
          · simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
              hf, hr]
            omega
      | some c₂ =>
        simp only [hf, hr] at hc
        obtain rfl := Option.some.inj hc
        refine ⟨fun L hL ↦ ?_, fun acc ↦ ?_⟩
        · rcases (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).1 hL with h1 | h2'
          · exact (min_le_left c₁ c₂).trans ((hfwd.1 x y c₁ hf).1 L h1)
          · exact (min_le_right c₁ c₂).trans ((hrev.1 x y c₂ hr).1 L h2')
        · by_cases hle : c₁ ≤ c₂
          · obtain ⟨L, hL, hcost, hret, htime⟩ := (hfwd.1 x y c₁ hf).2 acc
            refine ⟨L, (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).2 (Or.inl hL),
              by rw [min_eq_left hle]; exact hcost, ?_, ?_⟩
            · simp [qNodeDPM, hf, hr, hle, hret]
            · simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
                hf, hr, hle, ↓reduceIte]
              omega
          · obtain ⟨L, hL, hcost, hret, htime⟩ := (hrev.1 x y c₂ hr).2 acc
            refine ⟨L, (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).2 (Or.inr hL),
              by rw [min_eq_right (by omega)]; exact hcost, ?_, ?_⟩
            · simp [qNodeDPM, hf, hr, hle, hret]
            · simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
                hf, hr, hle, ↓reduceIte]
              omega
  · intro x y hnone L hL
    simp only [qNodeDPM, TimeM.ret_bind, TimeM.ret_pure] at hnone
    cases hf : (chainListM D nodes).ret.cost x y with
    | some _ =>
      cases hr : (chainListM D nodes.reverse).ret.cost x y <;> simp [hf, hr] at hnone
    | none =>
      cases hr : (chainListM D nodes.reverse).ret.cost x y with
      | some _ => simp [hf, hr] at hnone
      | none =>
        rcases (memPerms_qNode_iff_chainTreeOrder cs h2 hprop x y L).1 hL with h1 | h2'
        · exact hfwd.2 x y hf L h1
        · exact hrev.2 x y hr L h2'

/-- Leaves list returned by `qNodeDPM`. -/
theorem qNodeDPM_leaves {α : Type*} [DecidableEq α] (D : α → α → ℕ) (nodes : List (DPNode α)) :
    (qNodeDPM D nodes).ret.leaves = (nodes.map DPNode.leaves).flatten := rfl

/-- Running time of `qNodeDPM` is the sum of the forward and reversed chain DP times. -/
theorem qNodeDPM_time {α : Type*} [DecidableEq α] (D : α → α → ℕ) (nodes : List (DPNode α)) :
    (qNodeDPM D nodes).time = (chainListM D nodes).time + (chainListM D nodes.reverse).time := by
  simp [qNodeDPM]

end PQTree

end Papers.arxiv_2206_08631
