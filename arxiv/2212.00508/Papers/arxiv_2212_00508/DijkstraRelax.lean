module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00508.WalkStructure
public import Papers.arxiv_2212_00508.RankOracles

/-!
# Buffered Dijkstra Relaxation Subroutines

This module provides the relaxation subroutines, parent-pointer invariants, and per-phase
specifications used by the two-buffer Dijkstra algorithm (`lemma:dijkstra`, `main.tex:558-762`)
in `Papers.«arxiv-2212.00508».Dijkstra`.

## Main definitions

* `pickMinVertex`, `relaxEdge`, `applyBatch₁`, `applyBatch₂`: pure distance/parent updates.
* `relaxShort₁`, `relaxShort₂`: Case 2 per-buffer-vertex exchange relaxations.
* `dijkstraPhase₁`, `dijkstraPhase₂`: combined Case 1 / Case 2 buffer update phases.
* `reconstructPath`: backtracks parent pointers along the shortest-path tree.
* `DijkstraState`, `ParValid`: Dijkstra search state and parent-pointer invariant.

## Main results

* `reconstructPath_spec`: exact walk reconstruction from `ParValid`.
* `dijkstraPhase₁_spec`, `dijkstraPhase₂_spec`: correctness and query bounds for both phases.
-/

public section

namespace Papers.arxiv_2212_00508

open Cslib

section DijkstraHelpers

/-- Pick an element of a list minimizing a linearly ordered key `f`. -/
def pickMinVertex {α γ : Type*} [LinearOrder γ] (f : α → γ) : List α → Option α
  | [] => none
  | x :: xs =>
    match pickMinVertex f xs with
    | none => some x
    | some y => if f x ≤ f y then some x else some y

theorem pickMinVertex_eq_none_iff {α γ : Type*} [LinearOrder γ] (f : α → γ) (l : List α) :
    pickMinVertex f l = none ↔ l = [] := by
  induction l with
  | nil => simp [pickMinVertex]
  | cons x xs _ =>
    simp only [pickMinVertex, List.cons_ne_nil, iff_false]
    cases pickMinVertex f xs with
    | none => simp
    | some y => dsimp only; split_ifs <;> simp

theorem pickMinVertex_spec {α γ : Type*} [LinearOrder γ] {f : α → γ} {l : List α} {v : α}
    (h : pickMinVertex f l = some v) :
    v ∈ l ∧ ∀ u ∈ l, f v ≤ f u := by
  induction l generalizing v with
  | nil => simp [pickMinVertex] at h
  | cons x xs ih =>
    simp only [pickMinVertex] at h
    cases hxs : pickMinVertex f xs with
    | none =>
      rw [hxs] at h
      have hxv : x = v := Option.some.inj h
      have hnil : xs = [] := (pickMinVertex_eq_none_iff f xs).mp hxs
      subst hxv; subst hnil
      exact ⟨by simp, fun u hu ↦ by simp only [List.mem_singleton] at hu; subst hu; exact le_rfl⟩
    | some y =>
      rw [hxs] at h; dsimp only at h
      obtain ⟨hymem, hymin⟩ := ih hxs
      split_ifs at h with hxy
      · have hxv : x = v := Option.some.inj h
        subst hxv
        refine ⟨List.mem_cons_self, fun u hu ↦ ?_⟩
        rcases List.mem_cons.mp hu with rfl | huxs
        · exact le_rfl
        · exact le_trans hxy (hymin u huxs)
      · have hyv : y = v := Option.some.inj h
        subst hyv
        refine ⟨List.mem_cons_of_mem x hymem, fun u hu ↦ ?_⟩
        rcases List.mem_cons.mp hu with rfl | huxs
        · exact le_of_not_ge hxy
        · exact hymin u huxs

/-- Relax a single directed edge `e` into `(dist, par)`. -/
def relaxEdge {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (e : ExchEdge α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    (α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α)) :=
  let cand := addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail)
  if cand < dist e.head then
    (Function.update dist e.head cand, Function.update par e.head (some e))
  else
    (dist, par)

private theorem relaxEdge_le {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (e : ExchEdge α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) (u : α) :
    (relaxEdge w₁ w₂ e dist par).1 u ≤ dist u := by
  unfold relaxEdge; dsimp only
  split_ifs with hlt
  · dsimp only
    by_cases hu : u = e.head
    · subst hu; rw [Function.update_self]; exact le_of_lt hlt
    · rw [Function.update_of_ne hu]
  · exact le_rfl

private theorem relaxEdge_head_le {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (e : ExchEdge α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    (relaxEdge w₁ w₂ e dist par).1 e.head ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail) := by
  unfold relaxEdge; dsimp only
  split_ifs with hlt
  · dsimp only; rw [Function.update_self]
  · exact le_of_not_gt hlt

private theorem relaxEdge_of_ne {α β : Type*} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (e : ExchEdge α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α))
    {u : α} (hu : u ≠ e.head) :
    (relaxEdge w₁ w₂ e dist par).1 u = dist u ∧ (relaxEdge w₁ w₂ e dist par).2 u = par u := by
  unfold relaxEdge; dsimp only
  split_ifs
  · exact ⟨Function.update_of_ne hu _ _, Function.update_of_ne hu _ _⟩
  · exact ⟨rfl, rfl⟩

/-- Apply the pointwise batch relaxation result of `relaxBuffer₁` to `(dist, par)`. -/
def applyBatch₁ {α β : Type*}
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (best : α → Option α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    (α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α)) :=
  (fun v ↦ match best v with
    | some b => min (dist v) (addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e1⟩) (dist b))
    | none => dist v,
   fun v ↦ match best v with
    | some b =>
      if addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e1⟩) (dist b) < dist v then
        some ⟨b, v, .e1⟩
      else par v
    | none => par v)

/-- Apply the pointwise batch relaxation result of `relaxBuffer₂` to `(dist, par)`. -/
def applyBatch₂ {α β : Type*}
    [AddCommGroup β] [LinearOrder β]
    (w₁ w₂ : α → β) (best : α → Option α)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    (α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α)) :=
  (fun v ↦ match best v with
    | some b => min (dist v) (addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e2⟩) (dist b))
    | none => dist v,
   fun v ↦ match best v with
    | some b =>
      if addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e2⟩) (dist b) < dist v then
        some ⟨b, v, .e2⟩
      else par v
    | none => par v)

/-- Case 2 relaxation for `B₁` (`|B₁| < T`, `main.tex:693-707`): for each `b ∈ B₁`, relax its
minimum-weight outgoing `E₁`-edge into `R`. -/
def relaxShort₁ {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (S₁ : Finset α) (R : List α) (w₁ w₂ : α → β)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    List α → FreeM (RankQuery α) ((α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α)))
  | [] => pure (dist, par)
  | b :: bs => do
    let v? ← findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))
    let (d', p') := match v? with
      | some v => relaxEdge w₁ w₂ ⟨b, v, .e1⟩ dist par
      | none => (dist, par)
    relaxShort₁ S₁ R w₁ w₂ d' p' bs

/-- Case 2 relaxation for `B₂` (`|B₂| < T`, `main.tex:693-707`): for each `b ∈ B₂`, relax its
minimum-weight outgoing `E₂`-edge into `R`. -/
def relaxShort₂ {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β]
    (S₂ : Finset α) (R : List α) (w₁ w₂ : α → β)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    List α → FreeM (RankQuery α) ((α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α)))
  | [] => pure (dist, par)
  | b :: bs => do
    let v? ← findExchangeIn S₂ R b w₂
    let (d', p') := match v? with
      | some v => relaxEdge w₁ w₂ ⟨b, v, .e2⟩ dist par
      | none => (dist, par)
    relaxShort₂ S₂ R w₁ w₂ d' p' bs

/-- Buffer update subroutine for `i = 1` (Cases 1 and 2 of `main.tex:679-708`). -/
def dijkstraPhase₁ {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (S₁ : Finset α) (R₁ B₁ : List α) (w₁ w₂ : α → β) (T : ℕ)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    FreeM (RankPairQuery α) (((α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α))) × List α) :=
  if T ≤ B₁.length then do
    let best ← RankPairQuery.liftLeft (relaxBuffer₁ S₁ B₁ w₁ dist R₁)
    pure (applyBatch₁ w₁ w₂ best dist par, [])
  else do
    let dp ← RankPairQuery.liftLeft (relaxShort₁ S₁ R₁ w₁ w₂ dist par B₁)
    pure (dp, B₁)

/-- Buffer update subroutine for `i = 2` (Cases 1 and 2 of `main.tex:679-708`). -/
def dijkstraPhase₂ {α β : Type} [DecidableEq α]
    [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    (S₂ : Finset α) (R₂ B₂ : List α) (w₁ w₂ : α → β) (T : ℕ)
    (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) :
    FreeM (RankPairQuery α) (((α → WithTop (β ×ₗ ℕ)) × (α → Option (ExchEdge α))) × List α) :=
  if T ≤ B₂.length then do
    let best ← RankPairQuery.liftRight (relaxBuffer₂ S₂ B₂ w₂ dist R₂)
    pure (applyBatch₂ w₁ w₂ best dist par, [])
  else do
    let dp ← RankPairQuery.liftRight (relaxShort₂ S₂ R₂ w₁ w₂ dist par B₂)
    pure (dp, B₂)

/-- Backtrack `n` steps along parent pointers `par` starting from `x` to recover `(v₀, es)`. -/
def reconstructPath {α : Type*} (par : α → Option (ExchEdge α)) :
    ℕ → α → α × List (ExchEdge α)
  | 0, x => (x, [])
  | n + 1, x =>
    match par x with
    | none => (x, [])
    | some e =>
      let (v₀, es) := reconstructPath par n e.tail
      (v₀, es ++ [e])

/-- State of the two-buffer Dijkstra algorithm (`lemma:dijkstra`, `main.tex:615-708`). -/
structure DijkstraState (α β : Type) where
  /-- Visited vertices `F` whose exact shortest distances are known. -/
  F : Finset α
  /-- Recently visited buffer `B₁ ⊆ F ∩ S₁`. -/
  B₁ : List α
  /-- Recently visited buffer `B₂ ⊆ F \ S₂`. -/
  B₂ : List α
  /-- Current lexicographic `(weight, edgeCount)` distance estimate `d̂(x)`. -/
  dist : α → WithTop (β ×ₗ ℕ)
  /-- Incoming shortest-path tree edge for each reached non-source vertex. -/
  par : α → Option (ExchEdge α)

/-- Validity of parent pointers relative to `F` and `dist`. -/
def ParValid {α β : Type} [DecidableEq α] [AddCommGroup β]
    (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (w₁ w₂ : α → β)
    (F : Finset α) (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)) : Prop :=
  ∀ x (p : β ×ₗ ℕ), dist x = (p : WithTop (β ×ₗ ℕ)) →
    (x ∈ S₁ \ S₂ ∧ p = toLex (0, 0)) ∨
      ∃ e : ExchEdge α, par x = some e ∧ IsExchEdge M₁ M₂ V S₁ S₂ e ∧
        e.head = x ∧ e.tail ∈ F ∧
        addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail) = (p : WithTop (β ×ₗ ℕ))

theorem parValid_iff {α β : Type} [DecidableEq α] [AddCommGroup β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    {F : Finset α} {dist : α → WithTop (β ×ₗ ℕ)} {par : α → Option (ExchEdge α)} :
    ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par ↔
      ∀ x (p : β ×ₗ ℕ), dist x = (p : WithTop (β ×ₗ ℕ)) →
        (x ∈ S₁ \ S₂ ∧ p = toLex (0, 0)) ∨
          ∃ e : ExchEdge α, par x = some e ∧ IsExchEdge M₁ M₂ V S₁ S₂ e ∧
            e.head = x ∧ e.tail ∈ F ∧
            addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail) = (p : WithTop (β ×ₗ ℕ)) :=
  Iff.rfl

theorem exchEdge_tail_mem {α : Type*} [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    (hS₁V : S₁ ⊆ V) {e : ExchEdge α} (he : IsExchEdge M₁ M₂ V S₁ S₂ e) : e.tail ∈ V := by
  rcases e with ⟨t, h, k⟩
  cases k with
  | e1 => exact hS₁V (isExchEdge_e1_iff.mp he).1
  | e2 => exact (Finset.mem_sdiff.mp (isExchEdge_e2_iff.mp he).1).1

theorem exchEdge_head_mem {α : Type*} [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    (hS₂V : S₂ ⊆ V) {e : ExchEdge α} (he : IsExchEdge M₁ M₂ V S₁ S₂ e) : e.head ∈ V := by
  rcases e with ⟨t, h, k⟩
  cases k with
  | e1 => exact (Finset.mem_sdiff.mp (isExchEdge_e1_iff.mp he).2.1).1
  | e2 => exact hS₂V (isExchEdge_e2_iff.mp he).2.1

theorem list_length_le_card_of_nodup {α : Type*} {l : List α} {S : Finset α}
    (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ S) : l.length ≤ S.card := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (fun x hx ↦ hsub x (List.mem_toFinset.mp hx))

end DijkstraHelpers

section PhaseSpecs

variable {α β : Type} [DecidableEq α] [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]

omit [DecidableEq α] in
theorem addEdgeCost_mono_cost {c₁ c₂ : β} (h : c₁ ≤ c₂) (d : WithTop (β ×ₗ ℕ)) :
    addEdgeCost c₁ d ≤ addEdgeCost c₂ d := by
  cases d with
  | top => simp only [addEdgeCost_top, le_rfl]
  | coe p =>
    simp only [addEdgeCost_coe, WithTop.coe_le_coe, Prod.Lex.le_iff, ofLex_toLex]
    rcases lt_or_eq_of_le h with hlt | rfl
    · exact Or.inl (add_lt_add_right hlt _)
    · exact Or.inr ⟨rfl, le_rfl⟩

omit [DecidableEq α] in
theorem addEdgeCost_mono_dist (c : β) {d₁ d₂ : WithTop (β ×ₗ ℕ)} (h : d₁ ≤ d₂) :
    addEdgeCost c d₁ ≤ addEdgeCost c d₂ := by
  cases d₁ with
  | top =>
    have hd₂ : d₂ = ⊤ := top_unique h
    subst hd₂; simp only [addEdgeCost_top, le_rfl]
  | coe p₁ =>
    cases d₂ with
    | top => simp only [addEdgeCost_top, le_top]
    | coe p₂ =>
      simp only [addEdgeCost_coe, WithTop.coe_le_coe, Prod.Lex.le_iff, ofLex_toLex] at h ⊢
      rcases h with hlt | ⟨heq, hle⟩
      · exact Or.inl (add_lt_add_left hlt c)
      · exact Or.inr ⟨by rw [heq], Nat.add_le_add_right hle 1⟩

omit [LinearOrder β] [IsOrderedAddMonoid β] in
theorem reconstructPath_spec {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    {F : Finset α} {dist : α → WithTop (β ×ₗ ℕ)} {par : α → Option (ExchEdge α)}
    (hS₁V : S₁ ⊆ V) (hS₂V : S₂ ⊆ V) (hpar : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par) :
    ∀ n x (w : β), dist x = ((toLex (w, n) : β ×ₗ ℕ) : WithTop (β ×ₗ ℕ)) →
      IsSXWalk M₁ M₂ V S₁ S₂ x (reconstructPath par n x).1 (reconstructPath par n x).2 ∧
        walkLexKey w₁ w₂ (reconstructPath par n x).2 = toLex (w, n) := by
  intro n
  induction n with
  | zero =>
    intro x w hx
    rcases hpar x (toLex (w, 0)) hx with ⟨hxsrc, hpeq⟩ | ⟨e, -, -, -, -, hcost⟩
    · have hw0 : w = 0 := congrArg (fun q ↦ (ofLex q).1) hpeq
      subst hw0
      refine ⟨isSXWalk_iff.mpr ⟨hxsrc, isValidWalk_nil_iff.mpr
        (hS₁V (Finset.mem_sdiff.mp hxsrc).1), walkEnd_nil x⟩, ?_⟩
      simp [reconstructPath, walkLexKey_eq]
    · cases ht : dist e.tail with
      | top => rw [ht, addEdgeCost_top] at hcost; simp at hcost
      | coe pt =>
        rw [ht, addEdgeCost_coe, WithTop.coe_eq_coe] at hcost
        have hlen := congrArg (fun q ↦ (ofLex q).2) hcost
        simp at hlen
  | succ n ih =>
    intro x w hx
    rcases hpar x (toLex (w, n + 1)) hx with ⟨-, hpeq⟩ | ⟨e, hpx, hedge, hhead, -, hcost⟩
    · have hlen := congrArg (fun q ↦ (ofLex q).2) hpeq
      simp at hlen
    · cases ht : dist e.tail with
      | top => rw [ht, addEdgeCost_top] at hcost; simp at hcost
      | coe pt =>
        rw [ht, addEdgeCost_coe, WithTop.coe_eq_coe] at hcost
        have hweq : (ofLex pt).1 + exchEdgeWeight w₁ w₂ e = w :=
          congrArg (fun q ↦ (ofLex q).1) hcost
        have hneq : (ofLex pt).2 = n := by
          have := congrArg (fun q ↦ (ofLex q).2) hcost
          simpa using this
        have hpt : pt = toLex ((ofLex pt).1, n) := by
          apply (Equiv.apply_eq_iff_eq ofLex).mp
          exact Prod.ext rfl hneq
        rw [hpt] at ht
        obtain ⟨hwalk_t, hkey_t⟩ := ih e.tail (ofLex pt).1 ht
        obtain ⟨hv₀, hval_t, hend_t⟩ := isSXWalk_iff.mp hwalk_t
        simp only [reconstructPath, hpx]
        have hval_e : IsValidWalk M₁ M₂ V S₁ S₂ e.tail [e] :=
          isValidWalk_cons_iff.mpr ⟨exchEdge_tail_mem hS₁V hedge, rfl, hedge,
            isValidWalk_nil_iff.mpr (exchEdge_head_mem hS₂V hedge)⟩
        have hval' : IsValidWalk M₁ M₂ V S₁ S₂
            (reconstructPath par n e.tail).1 ((reconstructPath par n e.tail).2 ++ [e]) :=
          hval_t.append (hend_t.symm ▸ hval_e)
        have hend' : walkEnd (reconstructPath par n e.tail).1
            ((reconstructPath par n e.tail).2 ++ [e]) = x := by
          rw [IsValidWalk.walkEnd_append, hend_t, walkEnd_cons, walkEnd_nil, hhead]
        refine ⟨isSXWalk_iff.mpr ⟨hv₀, hval', hend'⟩, ?_⟩
        rw [walkLexKey_eq] at hkey_t ⊢
        have hw_t : walkWeight w₁ w₂ (reconstructPath par n e.tail).2 = (ofLex pt).1 :=
          congrArg (fun q ↦ (ofLex q).1) hkey_t
        have hl_t : (reconstructPath par n e.tail).2.length = n :=
          congrArg (fun q ↦ (ofLex q).2) hkey_t
        rw [walkWeight_append, walkWeight_cons, walkWeight_nil, add_zero, hw_t, hweq,
          List.length_append, List.length_singleton, hl_t]

private theorem relaxShort₁_spec {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid oracle M₁)
    (hV₁ : M₁.E = (V : Set α)) (hS₁ : M₁.Indep (S₁ : Set α))
    {R : List α} (hRV : ∀ u ∈ R, u ∈ V) (hRS₁ : ∀ u ∈ R, u ∉ S₁)
    {F : Finset α} (hRF : ∀ u ∈ R, u ∉ F) (w₁ w₂ : α → β) :
    ∀ (bs : List α) (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)),
      (∀ b ∈ bs, b ∈ F ∧ b ∈ S₁) →
      ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par →
      let dp := (relaxShort₁ S₁ R w₁ w₂ dist par bs).eval oracle
      (∀ u, dp.1 u ≤ dist u) ∧
      (∀ u, u ∉ R → dp.1 u = dist u ∧ dp.2 u = par u) ∧
      ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dp.1 dp.2 ∧
      (∀ b ∈ bs, ∀ v ∈ R, IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, v, .e1⟩ →
        ∃ w ∈ R, dp.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e1⟩) (dist b)) ∧
      (relaxShort₁ S₁ R w₁ w₂ dist par bs).countQueries oracle ≤
        bs.length * (if R = [] then 0 else Nat.log 2 R.length + 1) := by
  intro bs
  induction bs with
  | nil =>
    intro dist par _ hpar
    exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ ⟨rfl, rfl⟩, hpar, fun _ hb ↦ absurd hb List.not_mem_nil,
      by simp [relaxShort₁]⟩
  | cons b bs ih =>
    intro dist par hbs hpar
    have hbF : b ∈ F := (hbs b List.mem_cons_self).1
    have hbS₁ : b ∈ S₁ := (hbs b List.mem_cons_self).2
    have hRE : ∀ u ∈ R, u ∈ M₁.E := fun u hu ↦ hV₁ ▸ Finset.mem_coe.mpr (hRV u hu)
    have hfe := lemma_find_exchange_out hM₁ (fun u ↦ OrderDual.toDual (w₁ u)) hS₁ hbS₁ hRE hRS₁
    set dp1 := match (findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))).eval oracle with
      | some v => relaxEdge w₁ w₂ ⟨b, v, .e1⟩ dist par
      | none => (dist, par)
    have hdp1_le : ∀ u, dp1.1 u ≤ dist u := by
      intro u; dsimp only [dp1]
      cases (findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))).eval oracle with
      | none => exact le_rfl
      | some v => exact relaxEdge_le w₁ w₂ ⟨b, v, .e1⟩ dist par u
    have hdp1_notR : ∀ u, u ∉ R → dp1.1 u = dist u ∧ dp1.2 u = par u := by
      intro u hu; have hfe1 := hfe.1; dsimp only [dp1]
      cases hv : (findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))).eval oracle with
      | none => exact ⟨rfl, rfl⟩
      | some v =>
        rw [hv] at hfe1
        exact relaxEdge_of_ne w₁ w₂ ⟨b, v, .e1⟩ dist par (fun h ↦ hu (h ▸ hfe1.1))
    have hdp1_F : ∀ u ∈ F, dp1.1 u = dist u := fun u hu ↦
      (hdp1_notR u (fun hR ↦ hRF u hR hu)).1
    have hdp1_par : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dp1.1 dp1.2 := by
      have hfe1 := hfe.1
      intro x p hx
      dsimp only [dp1] at hx ⊢
      cases hv : (findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))).eval oracle with
      | none => rw [hv] at hx; exact hpar x p hx
      | some v =>
        rw [hv] at hfe1 hx
        have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, v, .e1⟩ :=
          isExchEdge_e1_iff.mpr ⟨hbS₁, Finset.mem_sdiff.mpr ⟨hRV v hfe1.1, hRS₁ v hfe1.1⟩,
            hfe1.2.1⟩
        unfold relaxEdge at hx ⊢; dsimp only at hx ⊢
        split_ifs at hx ⊢ with hlt
        · dsimp only at hx ⊢
          by_cases hxv : x = v
          · subst hxv; rw [Function.update_self] at hx
            have hbx : b ≠ x := fun h ↦ hRF x hfe1.1 (h ▸ hbF)
            right
            refine ⟨⟨b, x, .e1⟩, Function.update_self _ _ _, hedge, rfl, hbF, ?_⟩
            rw [Function.update_of_ne hbx]
            exact hx
          · rw [Function.update_of_ne hxv] at hx
            rcases hpar x p hx with hsrc | ⟨e', hpe', he', hh', ht', hc'⟩
            · exact Or.inl hsrc
            · have htv : e'.tail ≠ v := fun h ↦ hRF v hfe1.1 (h ▸ ht')
              right
              exact ⟨e', by rw [Function.update_of_ne hxv]; exact hpe', he', hh', ht',
                by rw [Function.update_of_ne htv]; exact hc'⟩
        · exact hpar x p hx
    obtain ⟨hih_le, hih_notR, hih_par, hih_cov, hih_q⟩ :=
      ih dp1.1 dp1.2 (fun z hz ↦ hbs z (List.mem_cons_of_mem b hz)) hdp1_par
    have hev : (relaxShort₁ S₁ R w₁ w₂ dist par (b :: bs)).eval oracle =
        (relaxShort₁ S₁ R w₁ w₂ dp1.1 dp1.2 bs).eval oracle := by
      simp only [relaxShort₁, FreeM.eval_bind]; rfl
    rw [hev]
    refine ⟨fun u ↦ le_trans (hih_le u) (hdp1_le u),
      fun u hu ↦ ⟨(hih_notR u hu).1.trans (hdp1_notR u hu).1,
        (hih_notR u hu).2.trans (hdp1_notR u hu).2⟩,
      hih_par, ?_, ?_⟩
    · intro b' hb' v hvR hedge
      rcases List.mem_cons.mp hb' with rfl | hb'bs
      · have hfe1 := hfe.1
        cases hv : (findExchangeOut S₁ R b' (fun u ↦ OrderDual.toDual (w₁ u))).eval oracle with
        | none =>
          rw [hv] at hfe1
          exact absurd (isExchEdge_e1_iff.mp hedge).2.2 (hfe1 v hvR)
        | some w =>
          rw [hv] at hfe1
          have hwge : w₁ v ≤ w₁ w := hfe1.2.2 v hvR (isExchEdge_e1_iff.mp hedge).2.2
          have hcost_le : exchEdgeWeight w₁ w₂ ⟨b', w, .e1⟩ ≤
              exchEdgeWeight w₁ w₂ ⟨b', v, .e1⟩ := by
            simpa only [exchEdgeWeight_e1] using sub_le_sub_left hwge (w₁ b')
          refine ⟨w, hfe1.1, le_trans (hih_le w) ?_⟩
          have h1 : dp1.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b', w, .e1⟩) (dist b') := by
            dsimp only [dp1]; rw [hv]; exact relaxEdge_head_le w₁ w₂ ⟨b', w, .e1⟩ dist par
          exact le_trans h1 (addEdgeCost_mono_cost hcost_le (dist b'))
      · obtain ⟨w, hwR, hwle⟩ := hih_cov b' hb'bs v hvR hedge
        rw [hdp1_F b' (hbs b' (List.mem_cons_of_mem b hb'bs)).1] at hwle
        exact ⟨w, hwR, hwle⟩
    · simp only [relaxShort₁, FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
      have hq1 := hfe.2
      change (findExchangeOut S₁ R b (fun u ↦ OrderDual.toDual (w₁ u))).countQueries oracle +
          (relaxShort₁ S₁ R w₁ w₂ dp1.1 dp1.2 bs).countQueries oracle ≤ _
      omega

private theorem relaxShort₂_spec {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {oracle : {ι : Type} → RankQuery α ι → ι}
    (hM₂ : RankQuery.ImplementsMatroid oracle M₂)
    (hV₂ : M₂.E = (V : Set α)) (hS₂ : M₂.Indep (S₂ : Set α))
    {R : List α} (hRS₂ : ∀ u ∈ R, u ∈ S₂)
    {F : Finset α} (hRF : ∀ u ∈ R, u ∉ F) (hFV : F ⊆ V) (w₁ w₂ : α → β) :
    ∀ (bs : List α) (dist : α → WithTop (β ×ₗ ℕ)) (par : α → Option (ExchEdge α)),
      (∀ b ∈ bs, b ∈ F ∧ b ∉ S₂) →
      ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par →
      let dp := (relaxShort₂ S₂ R w₁ w₂ dist par bs).eval oracle
      (∀ u, dp.1 u ≤ dist u) ∧
      (∀ u, u ∉ R → dp.1 u = dist u ∧ dp.2 u = par u) ∧
      ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dp.1 dp.2 ∧
      (∀ b ∈ bs, ∀ v ∈ R, IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, v, .e2⟩ →
        ∃ w ∈ R, dp.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, v, .e2⟩) (dist b)) ∧
      (relaxShort₂ S₂ R w₁ w₂ dist par bs).countQueries oracle ≤
        bs.length * (if R = [] then 0 else Nat.log 2 R.length + 1) := by
  intro bs
  induction bs with
  | nil =>
    intro dist par _ hpar
    exact ⟨fun _ ↦ le_rfl, fun _ _ ↦ ⟨rfl, rfl⟩, hpar, fun _ hb ↦ absurd hb List.not_mem_nil,
      by simp [relaxShort₂]⟩
  | cons b bs ih =>
    intro dist par hbs hpar
    have hbF : b ∈ F := (hbs b List.mem_cons_self).1
    have hbS₂ : b ∉ S₂ := (hbs b List.mem_cons_self).2
    have hbV : b ∈ V := hFV hbF
    have hbE₂ : b ∈ M₂.E := hV₂ ▸ Finset.mem_coe.mpr hbV
    have hfe := lemma_find_exchange_in (bs := R) hM₂ w₂ hS₂ hbE₂ hbS₂
    set dp1 := match (findExchangeIn S₂ R b w₂).eval oracle with
      | some v => relaxEdge w₁ w₂ ⟨b, v, .e2⟩ dist par
      | none => (dist, par)
    have hdp1_le : ∀ u, dp1.1 u ≤ dist u := by
      intro u; dsimp only [dp1]
      cases (findExchangeIn S₂ R b w₂).eval oracle with
      | none => exact le_rfl
      | some v => exact relaxEdge_le w₁ w₂ ⟨b, v, .e2⟩ dist par u
    have hdp1_notR : ∀ u, u ∉ R → dp1.1 u = dist u ∧ dp1.2 u = par u := by
      intro u hu; have hfe1 := hfe.1; dsimp only [dp1]
      cases hv : (findExchangeIn S₂ R b w₂).eval oracle with
      | none => exact ⟨rfl, rfl⟩
      | some v =>
        rw [hv] at hfe1
        exact relaxEdge_of_ne w₁ w₂ ⟨b, v, .e2⟩ dist par (fun h ↦ hu (h ▸ hfe1.1))
    have hdp1_F : ∀ u ∈ F, dp1.1 u = dist u := fun u hu ↦
      (hdp1_notR u (fun hR ↦ hRF u hR hu)).1
    have hdp1_par : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dp1.1 dp1.2 := by
      have hfe1 := hfe.1
      intro x p hx
      dsimp only [dp1] at hx ⊢
      cases hv : (findExchangeIn S₂ R b w₂).eval oracle with
      | none => rw [hv] at hx; exact hpar x p hx
      | some v =>
        rw [hv] at hfe1 hx
        have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, v, .e2⟩ :=
          isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hbV, hbS₂⟩, hRS₂ v hfe1.1, hfe1.2.1⟩
        unfold relaxEdge at hx ⊢; dsimp only at hx ⊢
        split_ifs at hx ⊢ with hlt
        · dsimp only at hx ⊢
          by_cases hxv : x = v
          · subst hxv; rw [Function.update_self] at hx
            have hbx : b ≠ x := fun h ↦ hRF x hfe1.1 (h ▸ hbF)
            right
            refine ⟨⟨b, x, .e2⟩, Function.update_self _ _ _, hedge, rfl, hbF, ?_⟩
            rw [Function.update_of_ne hbx]
            exact hx
          · rw [Function.update_of_ne hxv] at hx
            rcases hpar x p hx with hsrc | ⟨e', hpe', he', hh', ht', hc'⟩
            · exact Or.inl hsrc
            · have htv : e'.tail ≠ v := fun h ↦ hRF v hfe1.1 (h ▸ ht')
              right
              exact ⟨e', by rw [Function.update_of_ne hxv]; exact hpe', he', hh', ht',
                by rw [Function.update_of_ne htv]; exact hc'⟩
        · exact hpar x p hx
    obtain ⟨hih_le, hih_notR, hih_par, hih_cov, hih_q⟩ :=
      ih dp1.1 dp1.2 (fun z hz ↦ hbs z (List.mem_cons_of_mem b hz)) hdp1_par
    have hev : (relaxShort₂ S₂ R w₁ w₂ dist par (b :: bs)).eval oracle =
        (relaxShort₂ S₂ R w₁ w₂ dp1.1 dp1.2 bs).eval oracle := by
      simp only [relaxShort₂, FreeM.eval_bind]; rfl
    rw [hev]
    refine ⟨fun u ↦ le_trans (hih_le u) (hdp1_le u),
      fun u hu ↦ ⟨(hih_notR u hu).1.trans (hdp1_notR u hu).1,
        (hih_notR u hu).2.trans (hdp1_notR u hu).2⟩,
      hih_par, ?_, ?_⟩
    · intro b' hb' v hvR hedge
      rcases List.mem_cons.mp hb' with rfl | hb'bs
      · have hfe1 := hfe.1
        cases hv : (findExchangeIn S₂ R b' w₂).eval oracle with
        | none =>
          rw [hv] at hfe1
          exact absurd (isExchEdge_e2_iff.mp hedge).2.2 (hfe1 v hvR)
        | some w =>
          rw [hv] at hfe1
          have hwle : w₂ w ≤ w₂ v := hfe1.2.2 v hvR (isExchEdge_e2_iff.mp hedge).2.2
          have hcost_le : exchEdgeWeight w₁ w₂ ⟨b', w, .e2⟩ ≤
              exchEdgeWeight w₁ w₂ ⟨b', v, .e2⟩ := by
            simpa only [exchEdgeWeight_e2] using sub_le_sub_right hwle (w₂ b')
          refine ⟨w, hfe1.1, le_trans (hih_le w) ?_⟩
          have h1 : dp1.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b', w, .e2⟩) (dist b') := by
            dsimp only [dp1]; rw [hv]; exact relaxEdge_head_le w₁ w₂ ⟨b', w, .e2⟩ dist par
          exact le_trans h1 (addEdgeCost_mono_cost hcost_le (dist b'))
      · obtain ⟨w, hwR, hwle⟩ := hih_cov b' hb'bs v hvR hedge
        rw [hdp1_F b' (hbs b' (List.mem_cons_of_mem b hb'bs)).1] at hwle
        exact ⟨w, hwR, hwle⟩
    · simp only [relaxShort₂, FreeM.countQueries_bind, List.length_cons, Nat.succ_mul]
      have hq1 := hfe.2
      change (findExchangeIn S₂ R b w₂).countQueries oracle +
          (relaxShort₂ S₂ R w₁ w₂ dp1.1 dp1.2 bs).countQueries oracle ≤ _
      omega

theorem dijkstraPhase₁_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₁ : RankQuery.ImplementsMatroid (RankPairQuery.left oracle) M₁)
    {V S₁ S₂ F : Finset α} {R₁ B₁ : List α} {w₁ w₂ : α → β} {T : ℕ}
    {dist : α → WithTop (β ×ₗ ℕ)} {par : α → Option (ExchEdge α)}
    (hV₁ : M₁.E = (V : Set α)) (hS₁ : M₁.Indep (S₁ : Set α))
    (hB₁sub : ∀ b ∈ B₁, b ∈ F ∧ b ∈ S₁) (hB₁nd : B₁.Nodup) (hB₁len : B₁.length ≤ V.card)
    (hR₁V : ∀ u ∈ R₁, u ∈ V) (hR₁F : ∀ u ∈ R₁, u ∉ F) (hR₁S₁ : ∀ u ∈ R₁, u ∉ S₁)
    (hR₁len : R₁.length ≤ V.card)
    (hR₁cov : ∀ u ∈ V, u ∉ F → u ∉ S₁ → u ∈ R₁)
    (hpar : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par) :
    let res := (dijkstraPhase₁ S₁ R₁ B₁ w₁ w₂ T dist par).eval oracle
    (∀ u, res.1.1 u ≤ dist u) ∧
    (∀ u ∈ F, res.1.1 u = dist u) ∧
    ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F res.1.1 res.1.2 ∧
    (∀ b ∈ res.2, b ∈ F ∧ b ∈ S₁) ∧ res.2.Nodup ∧
    (∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
      e.kind = .e1 → e.tail ∈ B₁ → e.head ∉ F →
      (e.tail ∉ res.2 → res.1.1 e.head ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail)) ∧
      ∃ w ∈ V \ F, res.1.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail)) ∧
    (if T ≤ B₁.length then
      res.2 = [] ∧ (dijkstraPhase₁ S₁ R₁ B₁ w₁ w₂ T dist par).countQueries oracle ≤
        V.card * (Nat.log 2 V.card + 1)
     else
      res.2 = B₁ ∧ (dijkstraPhase₁ S₁ R₁ B₁ w₁ w₂ T dist par).countQueries oracle ≤
        T * (Nat.log 2 V.card + 1)) := by
  dsimp only
  unfold dijkstraPhase₁
  split_ifs with hT₁
  · have hRE : ∀ u ∈ R₁, u ∈ M₁.E := fun u hu ↦ hV₁ ▸ Finset.mem_coe.mpr (hR₁V u hu)
    have hrel := lemma_relax₁ hM₁ (B₁ := B₁) w₁ dist hS₁ hRE hR₁S₁
    set best := (relaxBuffer₁ S₁ B₁ w₁ dist R₁).eval (RankPairQuery.left oracle)
    have hbest_notR : ∀ u, u ∉ R₁ → best u = none := fun u hu ↦
      eval_relaxBuffer₁_of_notMem (RankPairQuery.left oracle) S₁ B₁ w₁ dist R₁ hu
    have hbest_F : ∀ u ∈ F, best u = none := fun u hu ↦ hbest_notR u (fun hR ↦ hR₁F u hR hu)
    simp only [FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftLeft,
      FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      RankPairQuery.countQueries_liftLeft]
    have hle₁ : ∀ u, (applyBatch₁ w₁ w₂ best dist par).1 u ≤ dist u := by
      intro u; unfold applyBatch₁; dsimp only
      cases best u with
      | none => exact le_rfl
      | some b => exact min_le_left _ _
    have hF₁ : ∀ u ∈ F, (applyBatch₁ w₁ w₂ best dist par).1 u = dist u := by
      intro u hu; unfold applyBatch₁; dsimp only; rw [hbest_F u hu]
    have hpar₁ : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F
        (applyBatch₁ w₁ w₂ best dist par).1 (applyBatch₁ w₁ w₂ best dist par).2 := by
      intro x p hx
      unfold applyBatch₁ at hx ⊢; dsimp only at hx ⊢
      cases hbx : best x with
      | none =>
        rw [hbx] at hx; dsimp only at hx
        rcases hpar x p hx with h | ⟨e, hpe, he, hh, ht, hc⟩
        · exact Or.inl h
        · right; refine ⟨e, hpe, he, hh, ht, ?_⟩
          rw [hbest_F e.tail ht]; exact hc
      | some b =>
        rw [hbx] at hx; dsimp only at hx
        have hxR₁ : x ∈ R₁ := by
          by_contra hnot; rw [hbest_notR x hnot] at hbx; cases hbx
        have hspecx := hrel.1 x hxR₁
        change match best x with | some b => _ | none => _ at hspecx
        rw [hbx] at hspecx
        obtain ⟨hbB, hbind, -⟩ := hspecx
        have hbF := (hB₁sub b hbB).1
        have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, x, .e1⟩ :=
          isExchEdge_e1_iff.mpr ⟨(hB₁sub b hbB).2,
            Finset.mem_sdiff.mpr ⟨hR₁V x hxR₁, hR₁S₁ x hxR₁⟩, hbind⟩
        by_cases hlt : addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, x, .e1⟩) (dist b) < dist x
        · rw [min_eq_right (le_of_lt hlt)] at hx
          right; refine ⟨⟨b, x, .e1⟩, by simp only [hlt, ↓reduceIte], hedge, rfl, hbF, ?_⟩
          rw [hbest_F b hbF]; exact hx
        · rw [min_eq_left (le_of_not_gt hlt)] at hx
          rcases hpar x p hx with h | ⟨e, hpe, he, hh, ht, hc⟩
          · exact Or.inl h
          · right; refine ⟨e, by simp only [hlt, ↓reduceIte, hpe], he, hh, ht, ?_⟩
            rw [hbest_F e.tail ht]; exact hc
    refine ⟨hle₁, hF₁, hpar₁, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, ?_, trivial, ?_⟩
    · intro e hedge hk htB hhNotF
      rcases e with ⟨t, h, k⟩; cases hk
      have he1 := isExchEdge_e1_iff.mp hedge
      have hhV := (Finset.mem_sdiff.mp he1.2.1).1
      have hhR₁ : h ∈ R₁ := hR₁cov h hhV hhNotF (Finset.mem_sdiff.mp he1.2.1).2
      have hspec := hrel.1 h hhR₁
      change match best h with | some b => _ | none => _ at hspec
      have hle_e : (applyBatch₁ w₁ w₂ best dist par).1 h ≤
          addEdgeCost (exchEdgeWeight w₁ w₂ ⟨t, h, .e1⟩) (dist t) := by
        unfold applyBatch₁; dsimp only
        cases hbh : best h with
        | none => rw [hbh] at hspec; exact absurd he1.2.2 (hspec t htB)
        | some b =>
          rw [hbh] at hspec
          have hmin : addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, h, .e1⟩) (dist b) ≤
              addEdgeCost (exchEdgeWeight w₁ w₂ ⟨t, h, .e1⟩) (dist t) := by
            simpa only [exchEdgeWeight_e1] using hspec.2.2 t htB he1.2.2
          exact le_trans (min_le_right _ _) hmin
      exact ⟨fun _ ↦ hle_e, h, Finset.mem_sdiff.mpr ⟨hhV, hhNotF⟩, hle_e⟩
    · have hq := hrel.2
      have hlog : Nat.log 2 B₁.length ≤ Nat.log 2 V.card := Nat.log_mono_right hB₁len
      split_ifs at hq with hnil
      · exact le_trans hq (Nat.zero_le _)
      · exact le_trans hq (Nat.mul_le_mul hR₁len (Nat.add_le_add_right hlog 1))
  · have hshort := relaxShort₁_spec hM₁ hV₁ hS₁ hR₁V hR₁S₁ hR₁F w₁ w₂ B₁ dist par hB₁sub hpar
    simp only [FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftLeft,
      FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      RankPairQuery.countQueries_liftLeft]
    refine ⟨hshort.1, fun u hu ↦ (hshort.2.1 u (fun hR ↦ hR₁F u hR hu)).1,
      hshort.2.2.1, hB₁sub, hB₁nd, ?_, trivial, ?_⟩
    · intro e hedge hk htB hhNotF
      rcases e with ⟨t, h, k⟩; cases hk
      refine ⟨fun hnot ↦ absurd htB hnot, ?_⟩
      have he1 := isExchEdge_e1_iff.mp hedge
      have hhR₁ : h ∈ R₁ :=
        hR₁cov h (Finset.mem_sdiff.mp he1.2.1).1 hhNotF (Finset.mem_sdiff.mp he1.2.1).2
      obtain ⟨w, hwR₁, hwle⟩ := hshort.2.2.2.1 t htB h hhR₁ hedge
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hR₁V w hwR₁, hR₁F w hwR₁⟩, hwle⟩
    · have hq := hshort.2.2.2.2
      have hB_lt : B₁.length ≤ T := by omega
      have hlog : Nat.log 2 R₁.length ≤ Nat.log 2 V.card := Nat.log_mono_right hR₁len
      split_ifs at hq with hnil
      · exact le_trans hq (Nat.zero_le _)
      · exact le_trans hq (Nat.mul_le_mul hB_lt (Nat.add_le_add_right hlog 1))

theorem dijkstraPhase₂_spec
    {M₁ M₂ : Matroid α} {oracle : {ι : Type} → RankPairQuery α ι → ι}
    (hM₂ : RankQuery.ImplementsMatroid (RankPairQuery.right oracle) M₂)
    {V S₁ S₂ F : Finset α} {R₂ B₂ : List α} {w₁ w₂ : α → β} {T : ℕ}
    {dist : α → WithTop (β ×ₗ ℕ)} {par : α → Option (ExchEdge α)}
    (hV₂ : M₂.E = (V : Set α)) (hS₂ : M₂.Indep (S₂ : Set α)) (hFV : F ⊆ V)
    (hB₂sub : ∀ b ∈ B₂, b ∈ F ∧ b ∉ S₂) (hB₂nd : B₂.Nodup) (hB₂len : B₂.length ≤ V.card)
    (hR₂V : ∀ u ∈ R₂, u ∈ V) (hR₂F : ∀ u ∈ R₂, u ∉ F) (hR₂S₂ : ∀ u ∈ R₂, u ∈ S₂)
    (hR₂lenS : R₂.length ≤ S₂.card) (hR₂lenV : R₂.length ≤ V.card)
    (hR₂cov : ∀ u ∈ V, u ∉ F → u ∈ S₂ → u ∈ R₂)
    (hpar : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F dist par) :
    let res := (dijkstraPhase₂ S₂ R₂ B₂ w₁ w₂ T dist par).eval oracle
    (∀ u, res.1.1 u ≤ dist u) ∧
    (∀ u ∈ F, res.1.1 u = dist u) ∧
    ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F res.1.1 res.1.2 ∧
    (∀ b ∈ res.2, b ∈ F ∧ b ∉ S₂) ∧ res.2.Nodup ∧
    (∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
      e.kind = .e2 → e.tail ∈ B₂ → e.head ∉ F →
      (e.tail ∉ res.2 → res.1.1 e.head ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail)) ∧
      ∃ w ∈ V \ F, res.1.1 w ≤ addEdgeCost (exchEdgeWeight w₁ w₂ e) (dist e.tail)) ∧
    (if T ≤ B₂.length then
      res.2 = [] ∧ (dijkstraPhase₂ S₂ R₂ B₂ w₁ w₂ T dist par).countQueries oracle ≤
        S₂.card * (Nat.log 2 V.card + 1)
     else
      res.2 = B₂ ∧ (dijkstraPhase₂ S₂ R₂ B₂ w₁ w₂ T dist par).countQueries oracle ≤
        T * (Nat.log 2 V.card + 1)) := by
  dsimp only
  unfold dijkstraPhase₂
  split_ifs with hT₂
  · have hB₂E : ∀ b ∈ B₂, b ∈ M₂.E := fun b hb ↦
      hV₂ ▸ Finset.mem_coe.mpr (hFV (hB₂sub b hb).1)
    have hB₂S : ∀ b ∈ B₂, b ∉ S₂ := fun b hb ↦ (hB₂sub b hb).2
    have hrel := lemma_relax₂ hM₂ (B₂ := B₂) w₂ dist hS₂ hB₂E hB₂S hR₂S₂
    set best := (relaxBuffer₂ S₂ B₂ w₂ dist R₂).eval (RankPairQuery.right oracle)
    have hbest_notR : ∀ u, u ∉ R₂ → best u = none := fun u hu ↦
      eval_relaxBuffer₂_of_notMem (RankPairQuery.right oracle) S₂ B₂ w₂ dist R₂ hu
    have hbest_F : ∀ u ∈ F, best u = none := fun u hu ↦ hbest_notR u (fun hR ↦ hR₂F u hR hu)
    simp only [FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftRight,
      FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      RankPairQuery.countQueries_liftRight]
    have hle₂ : ∀ u, (applyBatch₂ w₁ w₂ best dist par).1 u ≤ dist u := by
      intro u; unfold applyBatch₂; dsimp only
      cases best u with
      | none => exact le_rfl
      | some b => exact min_le_left _ _
    have hF₂ : ∀ u ∈ F, (applyBatch₂ w₁ w₂ best dist par).1 u = dist u := by
      intro u hu; unfold applyBatch₂; dsimp only; rw [hbest_F u hu]
    have hpar₂ : ParValid M₁ M₂ V S₁ S₂ w₁ w₂ F
        (applyBatch₂ w₁ w₂ best dist par).1 (applyBatch₂ w₁ w₂ best dist par).2 := by
      intro x p hx
      unfold applyBatch₂ at hx ⊢; dsimp only at hx ⊢
      cases hbx : best x with
      | none =>
        rw [hbx] at hx; dsimp only at hx
        rcases hpar x p hx with h | ⟨e, hpe, he, hh, ht, hc⟩
        · exact Or.inl h
        · right; refine ⟨e, hpe, he, hh, ht, ?_⟩
          rw [hbest_F e.tail ht]; exact hc
      | some b =>
        rw [hbx] at hx; dsimp only at hx
        have hxR₂ : x ∈ R₂ := by
          by_contra hnot; rw [hbest_notR x hnot] at hbx; cases hbx
        have hspecx := hrel.1 x hxR₂
        change match best x with | some b => _ | none => _ at hspecx
        rw [hbx] at hspecx
        obtain ⟨hbB, hbind, -⟩ := hspecx
        have hbF := (hB₂sub b hbB).1
        have hedge : IsExchEdge M₁ M₂ V S₁ S₂ ⟨b, x, .e2⟩ :=
          isExchEdge_e2_iff.mpr ⟨Finset.mem_sdiff.mpr ⟨hFV hbF, (hB₂sub b hbB).2⟩,
            hR₂S₂ x hxR₂, hbind⟩
        by_cases hlt : addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, x, .e2⟩) (dist b) < dist x
        · rw [min_eq_right (le_of_lt hlt)] at hx
          right; refine ⟨⟨b, x, .e2⟩, by simp only [hlt, ↓reduceIte], hedge, rfl, hbF, ?_⟩
          rw [hbest_F b hbF]; exact hx
        · rw [min_eq_left (le_of_not_gt hlt)] at hx
          rcases hpar x p hx with h | ⟨e, hpe, he, hh, ht, hc⟩
          · exact Or.inl h
          · right; refine ⟨e, by simp only [hlt, ↓reduceIte, hpe], he, hh, ht, ?_⟩
            rw [hbest_F e.tail ht]; exact hc
    refine ⟨hle₂, hF₂, hpar₂, fun _ h ↦ absurd h List.not_mem_nil, List.nodup_nil, ?_, trivial, ?_⟩
    · intro e hedge hk htB hhNotF
      rcases e with ⟨t, h, k⟩; cases hk
      have he2 := isExchEdge_e2_iff.mp hedge
      have hhV : h ∈ V := Finset.mem_coe.mp (hV₂ ▸ hS₂.subset_ground he2.2.1)
      have hhR₂ : h ∈ R₂ := hR₂cov h hhV hhNotF he2.2.1
      have hspec := hrel.1 h hhR₂
      change match best h with | some b => _ | none => _ at hspec
      have hle_e : (applyBatch₂ w₁ w₂ best dist par).1 h ≤
          addEdgeCost (exchEdgeWeight w₁ w₂ ⟨t, h, .e2⟩) (dist t) := by
        unfold applyBatch₂; dsimp only
        cases hbh : best h with
        | none => rw [hbh] at hspec; exact absurd he2.2.2 (hspec t htB)
        | some b =>
          rw [hbh] at hspec
          have hmin : addEdgeCost (exchEdgeWeight w₁ w₂ ⟨b, h, .e2⟩) (dist b) ≤
              addEdgeCost (exchEdgeWeight w₁ w₂ ⟨t, h, .e2⟩) (dist t) := by
            simpa only [exchEdgeWeight_e2] using hspec.2.2 t htB he2.2.2
          exact le_trans (min_le_right _ _) hmin
      exact ⟨fun _ ↦ hle_e, h, Finset.mem_sdiff.mpr ⟨hhV, hhNotF⟩, hle_e⟩
    · have hq := hrel.2
      have hlog : Nat.log 2 B₂.length ≤ Nat.log 2 V.card := Nat.log_mono_right hB₂len
      split_ifs at hq with hnil
      · exact le_trans hq (Nat.zero_le _)
      · exact le_trans hq (Nat.mul_le_mul hR₂lenS (Nat.add_le_add_right hlog 1))
  · have hshort := relaxShort₂_spec hM₂ hV₂ hS₂ hR₂S₂ hR₂F hFV w₁ w₂ B₂ dist par hB₂sub hpar
    simp only [FreeM.eval_bind, FreeM.eval_pure, RankPairQuery.eval_liftRight,
      FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero,
      RankPairQuery.countQueries_liftRight]
    refine ⟨hshort.1, fun u hu ↦ (hshort.2.1 u (fun hR ↦ hR₂F u hR hu)).1,
      hshort.2.2.1, hB₂sub, hB₂nd, ?_, trivial, ?_⟩
    · intro e hedge hk htB hhNotF
      rcases e with ⟨t, h, k⟩; cases hk
      refine ⟨fun hnot ↦ absurd htB hnot, ?_⟩
      have he2 := isExchEdge_e2_iff.mp hedge
      have hhV : h ∈ V := Finset.mem_coe.mp (hV₂ ▸ hS₂.subset_ground he2.2.1)
      have hhR₂ : h ∈ R₂ := hR₂cov h hhV hhNotF he2.2.1
      obtain ⟨w, hwR₂, hwle⟩ := hshort.2.2.2.1 t htB h hhR₂ hedge
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hR₂V w hwR₂, hR₂F w hwR₂⟩, hwle⟩
    · have hq := hshort.2.2.2.2
      have hB_lt : B₂.length ≤ T := by omega
      have hlog : Nat.log 2 R₂.length ≤ Nat.log 2 V.card := Nat.log_mono_right hR₂lenV
      split_ifs at hq with hnil
      · exact le_trans hq (Nat.zero_le _)
      · exact le_trans hq (Nat.mul_le_mul hB_lt (Nat.add_le_add_right hlog 1))

end PhaseSpecs

end Papers.arxiv_2212_00508
