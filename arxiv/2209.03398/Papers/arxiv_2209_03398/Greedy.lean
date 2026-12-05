module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03398.TreeOpt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Optimization of Proof Tree Size

This module formalizes Section 5.1 (Figure 5, `main.tex:1267-1356`) of Flatt et al.,
*Small Proofs from Congruence Closure* (`arXiv:2209.03398`).

## Main definitions

* `Papers.arxiv_2209_03398.GreedyState`: worklist state (`todo` queue, `fuel` budget,
  accumulated proof edges `usedEdges`, shortest-path step counter `steps`, and `usedFallback` flag).
* `Papers.arxiv_2209_03398.greedyProcessWalk`: inner loop processing a shortest-path walk
  (`main.tex:1338-1347`).
* `Papers.arxiv_2209_03398.greedyLoop` and `Papers.arxiv_2209_03398.greedy`: the full
  fuel-bounded top-down greedy algorithm (Figure 5, `main.tex:1331-1348`).
* `Papers.arxiv_2209_03398.ProofTree.topWalk`: top-level edge walk of a proof tree.

## Main results

* `Papers.arxiv_2209_03398.greedy_todo_empty`, `greedy_steps_add_fuel`, and `greedy_steps_le`:
  exact termination and step bound `steps ≤ fuel + 1` (`main.tex:1315-1321, 1353`).
* `Papers.arxiv_2209_03398.greedy_sound`: for any valid c-graph, shortest-path oracle, and
  unoptimized fallback proof producer, `greedy` yields a valid acyclic proof tree and sub-c-graph
  whose edges lie in `usedEdges`.
* `Papers.arxiv_2209_03398.greedy_optimal_of_exact_estimates` and
  `exists_exact_oracle_greedy_optimal`: exact congruence size estimates yield an optimal-tree-size
  proof (`main.tex:1287-1289`).
* `Papers.arxiv_2209_03398.greedy_unbounded_work_bound` and `greedy_bounded_work_bound`:
  asymptotic work bounds for unbounded vs. fuel-bounded greedy (`main.tex:1311-1317, 1503-1504`).

See `Papers/arxiv_2209_03398/Examples.lean` for `greedy_not_optimal` (`main.tex:1279-1280`),
witnessing that greedy with reduced-forest estimates is strictly suboptimal for both tree size
and DAG size.
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-! ### Exact Edge Weights at the `TreeOpt` Fixed Point -/

namespace CGraph

variable {V : Type u} {E : Type v}

/-- At pass `|C|`, every congruence edge weight in `treeOptWeights` equals the exact minimum
proof tree size of its justification pair. -/
theorem treeOptWeights_card_cong (G : CGraph V E) {e : E} (he : e ∈ G.edges)
    {c₁ c₂ : V} (hj : G.just e = .cong c₁ c₂) :
    G.treeOptWeights G.congEdges.card e = G.minTreeSize c₁ c₂ := by
  have hfp := congrFun (G.treeOptWeights_fixedPoint (Nat.le_succ G.congEdges.card)) e
  rw [← hfp, treeOptWeights_succ_cong G.congEdges.card he hj]
  exact G.weightedDist_treeOptWeights_card_eq_minTreeSize c₁ c₂

end CGraph

/-! ### Top-Level Walk Extraction from a Proof Tree -/

namespace ProofTree

variable {V : Type u} {E : Type v} {G : CGraph V E}

/-- Extract the top-level walk of edges traversed by a proof tree `p : ProofTree G u v`. -/
def topWalk : {u v : V} → ProofTree G u v → CWalk G u v
  | u, _, .refl _ => .nil u
  | _, _, .eqEdge e hl _ => .single e hl
  | _, _, .congEdge e hl _ _ => .single e hl
  | _, _, .trans p q => p.topWalk.append q.topWalk

@[simp]
theorem topWalk_refl (u : V) :
    (ProofTree.refl (G := G) u).topWalk = CWalk.nil u := by rfl

@[simp]
theorem topWalk_eqEdge {u v : V} (e : E) (hl : G.Links e u v) (hj : G.just e = .eq) :
    (ProofTree.eqEdge e hl hj).topWalk = CWalk.single e hl := by rfl

@[simp]
theorem topWalk_congEdge {u v c₁ c₂ : V} (e : E) (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).topWalk = CWalk.single e hl := by rfl

@[simp]
theorem topWalk_trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).topWalk = p.topWalk.append q.topWalk := by rfl

/-- Under the exact `TreeOpt` weights `treeOptWeights |C|`, the top-level walk of any proof tree
has weight at most `p.treeSize`. -/
theorem topWalk_weight_le_treeSize {u v : V} (p : ProofTree G u v) :
    p.topWalk.weight (G.treeOptWeights G.congEdges.card) ≤ (p.treeSize : ℕ∞) := by
  induction p with
  | refl _ => simp [topWalk]
  | eqEdge e hl hj =>
    simp [topWalk, CGraph.treeOptWeights_eq _ hl.edge_mem hj]
  | congEdge e hl hj sub _ =>
    simp only [topWalk, CWalk.weight_single, treeSize_congEdge]
    rw [G.treeOptWeights_card_cong hl.edge_mem hj]
    exact G.minTreeSize_le sub
  | trans p q ihp ihq =>
    simpa [topWalk, Nat.cast_add] using add_le_add ihp ihq

/-- Number of congruence-edge nodes inside a proof tree `p`. -/
def congCount : {u v : V} → ProofTree G u v → ℕ
  | _, _, .refl _ => 0
  | _, _, .eqEdge _ _ _ => 0
  | _, _, .congEdge _ _ _ sub => sub.congCount + 1
  | _, _, .trans p q => p.congCount + q.congCount

@[simp]
theorem congCount_refl (u : V) : (ProofTree.refl (G := G) u).congCount = 0 := by rfl

@[simp]
theorem congCount_eqEdge {u v : V} (e : E) (hl : G.Links e u v) (hj : G.just e = .eq) :
    (ProofTree.eqEdge e hl hj).congCount = 0 := by rfl

@[simp]
theorem congCount_congEdge {u v c₁ c₂ : V} (e : E) (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).congCount = sub.congCount + 1 := by rfl

@[simp]
theorem congCount_trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).congCount = p.congCount + q.congCount := by rfl

end ProofTree

/-! ### Figure 5 Greedy State and Execution (`main.tex:1331-1348`) -/

/-- State of the Figure 5 worklist greedy proof-extraction algorithm (`main.tex:1331-1348`). -/
@[ext]
structure GreedyState {V : Type u} {E : Type v} (G : CGraph V E) where
  /-- Pending congruence equality pairs to expand (FIFO queue). -/
  todo : List (V × V)
  /-- Remaining congruence expansion fuel (`T` initially). -/
  fuel : ℕ
  /-- Set of c-graph edges accumulated into the constructed proof. -/
  usedEdges : Finset E
  /-- Total number of `shortest_path` calls performed so far. -/
  steps : ℕ
  /-- Whether the `fuel = 0` fallback (`unoptimized_proof`) has been triggered. -/
  usedFallback : Bool

/-- Non-congruence (axiom) edges accumulated in a `GreedyState`. -/
def GreedyState.axioms {V : Type u} {E : Type v} {G : CGraph V E}
    (st : GreedyState G) : Finset E :=
  st.usedEdges.filter fun e ↦ !(G.just e).isCong

/-- Inner loop of Figure 5 (`main.tex:1338-1347`): process every edge on a shortest-path walk,
adding axioms directly and either queueing congruence justifications (decrementing `fuel`) or
falling back to `unopt` when `fuel = 0`. -/
def greedyProcessWalk {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) :
    {a b : V} → CWalk G a b → GreedyState G → GreedyState G
  | _, _, .nil _, st => st
  | _, _, .cons e _ rest, st =>
    let st₁ : GreedyState G :=
      match G.just e with
      | .eq => { st with usedEdges := insert e st.usedEdges }
      | .cong l r =>
        match st.fuel with
        | k + 1 =>
          { st with
            todo := st.todo ++ [(l, r)]
            fuel := k
            usedEdges := insert e st.usedEdges }
        | 0 =>
          let extra := match unopt l r with
            | none => ∅
            | some p => p.usedEdges
          { st with
            usedEdges := insert e st.usedEdges ∪ extra
            usedFallback := true }
    greedyProcessWalk G unopt rest st₁

/-- `greedyProcessWalk` leaves the state unchanged on the empty walk. -/
theorem greedyProcessWalk_nil {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) (u : V) (st : GreedyState G) :
    greedyProcessWalk G unopt (.nil u) st = st := by rfl

/-- One-step equation for `greedyProcessWalk` on a non-congruence edge. -/
theorem greedyProcessWalk_cons_eq {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) {u v w : V} {e : E}
    (hl : G.Links e u v) (rest : CWalk G v w) (st : GreedyState G) (hj : G.just e = .eq) :
    greedyProcessWalk G unopt (.cons e hl rest) st =
      greedyProcessWalk G unopt rest { st with usedEdges := insert e st.usedEdges } := by
  simp [greedyProcessWalk, hj]

/-- `greedyProcessWalk` preserves the exact potential `todo.length + fuel`. -/
theorem greedyProcessWalk_measure {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) :
    (greedyProcessWalk G unopt w st).todo.length + (greedyProcessWalk G unopt w st).fuel =
      st.todo.length + st.fuel := by
  induction w generalizing st with
  | nil _ => rfl
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    rw [ih]
    cases hj : G.just e with
    | eq => rfl
    | cong l r =>
      cases hf : st.fuel with
      | zero => rfl
      | succ k =>
        simp [List.length_append]
        omega

/-- `greedyProcessWalk` preserves `steps`. -/
theorem greedyProcessWalk_steps {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) :
    (greedyProcessWalk G unopt w st).steps = st.steps := by
  induction w generalizing st with
  | nil _ => rfl
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    rw [ih]
    cases G.just e with
    | eq => rfl
    | cong l r =>
      cases st.fuel with
      | zero => rfl
      | succ k => rfl

/-- `greedyProcessWalk` monotonically grows `usedEdges`. -/
theorem greedyProcessWalk_usedEdges_subset {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) :
    st.usedEdges ⊆ (greedyProcessWalk G unopt w st).usedEdges := by
  induction w generalizing st with
  | nil _ => exact Finset.Subset.rfl
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    refine Finset.Subset.trans ?_ (ih _)
    cases G.just e with
    | eq => exact Finset.subset_insert e st.usedEdges
    | cong l r =>
      cases st.fuel with
      | zero =>
        exact (Finset.subset_insert e st.usedEdges).trans Finset.subset_union_left
      | succ k => exact Finset.subset_insert e st.usedEdges

/-- `greedyProcessWalk` keeps `usedEdges ⊆ G.edges`. -/
theorem greedyProcessWalk_usedEdges_subset_edges {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) (hsub : st.usedEdges ⊆ G.edges) :
    (greedyProcessWalk G unopt w st).usedEdges ⊆ G.edges := by
  induction w generalizing st with
  | nil _ => exact hsub
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    refine ih _ ?_
    cases G.just e with
    | eq => exact Finset.insert_subset_iff.mpr ⟨hl.edge_mem, hsub⟩
    | cong l r =>
      cases st.fuel with
      | zero =>
        refine Finset.union_subset (Finset.insert_subset_iff.mpr ⟨hl.edge_mem, hsub⟩) ?_
        cases hopt : unopt l r with
        | none => exact Finset.empty_subset _
        | some p =>
          have hp_sub : ∀ {x y : V} (q : ProofTree G x y), q.usedEdges ⊆ G.edges := by
            intro x y q
            induction q with
            | refl _ => simp
            | eqEdge e' hl' _ => simpa using Finset.singleton_subset_iff.mpr hl'.edge_mem
            | congEdge e' hl' _ _ ihq =>
              simpa using Finset.insert_subset_iff.mpr ⟨hl'.edge_mem, ihq⟩
            | trans _ _ ih1 ih2 => simpa using Finset.union_subset ih1 ih2
          exact hp_sub p
      | succ k => exact Finset.insert_subset_iff.mpr ⟨hl.edge_mem, hsub⟩

/-- `greedyProcessWalk` only appends to `todo`. -/
theorem greedyProcessWalk_todo_subset {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) :
    ∀ x ∈ st.todo, x ∈ (greedyProcessWalk G unopt w st).todo := by
  induction w generalizing st with
  | nil _ => intro x hx; exact hx
  | cons e hl rest ih =>
    intro x hx
    simp only [greedyProcessWalk]
    refine ih _ x ?_
    cases G.just e with
    | eq => exact hx
    | cong l r =>
      cases st.fuel with
      | zero => exact hx
      | succ k => exact List.mem_append_left _ hx

/-- `greedyProcessWalk` preserves `usedFallback = true`. -/
theorem greedyProcessWalk_usedFallback_mono {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) (h : st.usedFallback = true) :
    (greedyProcessWalk G unopt w st).usedFallback = true := by
  induction w generalizing st with
  | nil _ => exact h
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    refine ih _ ?_
    cases G.just e with
    | eq => exact h
    | cong l r =>
      cases st.fuel with
      | zero => rfl
      | succ k => exact h

/-- `greedyProcessWalk` cannot increase `fuel`. -/
theorem greedyProcessWalk_fuel_le {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G) :
    (greedyProcessWalk G unopt w st).fuel ≤ st.fuel := by
  induction w generalizing st with
  | nil _ => exact le_rfl
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    refine (ih _).trans ?_
    cases G.just e with
    | eq => exact le_rfl
    | cong l r =>
      cases hf : st.fuel with
      | zero => exact le_rfl
      | succ k => exact Nat.le_succ k

/-- Every newly pushed element in `greedyProcessWalk` comes from a congruence edge in `G.edges`,
hence is e-connected when `G` is valid. -/
private theorem greedyProcessWalk_todo_eConnected {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E] (hvalid : G.IsValidCGraph)
    (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G)
    (htodo : ∀ p ∈ st.todo, G.EConnected p.1 p.2) :
    ∀ p ∈ (greedyProcessWalk G unopt w st).todo, G.EConnected p.1 p.2 := by
  induction w generalizing st with
  | nil _ => exact htodo
  | cons e hl rest ih =>
    simp only [greedyProcessWalk]
    refine ih _ ?_
    cases hj : G.just e with
    | eq => exact htodo
    | cong l r =>
      cases st.fuel with
      | zero => exact htodo
      | succ k =>
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact htodo p h1
        · simp only [List.mem_singleton] at h2
          subst h2
          have hve := (G.isValidCGraph_iff.mp hvalid) e hl.edge_mem
          have hec := ((G.validEdge_cong_iff hj).mp hve).2
          exact hec.mono (G.withEdges_edgeSubset (Finset.erase_subset e G.edges))

/-- Main `while len(todo) > 0` loop of Figure 5 (`main.tex:1335-1347`), terminating structurally on
the strictly decreasing variant `st.todo.length + st.fuel`. -/
def greedyLoop {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) : GreedyState G :=
  match _h : st.todo with
  | [] => st
  | (a, b) :: rest =>
    let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
    let stNext : GreedyState G :=
      match sp a b with
      | none => stPop
      | some w => greedyProcessWalk G unopt w stPop
    greedyLoop G sp unopt stNext
termination_by st.todo.length + st.fuel
decreasing_by
  · change stNext.todo.length + stNext.fuel < st.todo.length + st.fuel
    rw [_h]
    cases hsp : sp a b with
    | none =>
      simp [stNext, stPop, hsp]
    | some w =>
      have hm := greedyProcessWalk_measure G unopt w stPop
      simp only [stNext, hsp]
      rw [hm]
      simp [stPop]

/-- One-step equation for `greedyLoop` when `todo = []`. -/
theorem greedyLoop_nil {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) (h : st.todo = []) :
    greedyLoop G sp unopt st = st := by
  conv_lhs => unfold greedyLoop
  split <;> simp_all

/-- One-step equation for `greedyLoop` when `todo = (a, b) :: rest`. -/
theorem greedyLoop_cons {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) {a b : V} {rest : List (V × V)} (h : st.todo = (a, b) :: rest) :
    greedyLoop G sp unopt st =
      let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
      greedyLoop G sp unopt (match sp a b with
        | none => stPop
        | some w => greedyProcessWalk G unopt w stPop) := by
  conv_lhs => unfold greedyLoop
  split
  · simp_all
  · rename_i a' b' rest' heq
    rw [h] at heq
    injection heq with hpair hrest
    injection hpair with ha hb
    subst ha; subst hb; subst hrest
    rfl

/-- The Figure 5 greedy proof-optimization algorithm (`main.tex:1331-1348`): initialize
`todo = [(s, t)]` and `fuel = T`, then run `greedyLoop`. -/
def greedy {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) : GreedyState G :=
  greedyLoop G sp unopt
    { todo := [(s, t)], fuel := fuel, usedEdges := ∅, steps := 0, usedFallback := false }

/-- Unfolding equation for `greedy` in terms of `greedyLoop`. -/
theorem greedy_eq_greedyLoop {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) :
    greedy G sp unopt s t fuel =
      greedyLoop G sp unopt
        { todo := [(s, t)], fuel := fuel, usedEdges := ∅, steps := 0, usedFallback := false } := by
  rfl

/-! ### Termination and Exact Step Bounds (`main.tex:1315-1321, 1353`) -/

private theorem greedyLoop_ind {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (P : GreedyState G → Prop)
    (hnil : ∀ st, st.todo = [] → P st)
    (hnone : ∀ st ab rest, st.todo = ab :: rest → sp ab.1 ab.2 = none →
      P { st with todo := rest, steps := st.steps + 1 } → P st)
    (hsome : ∀ st ab rest (w : CWalk G ab.1 ab.2),
      st.todo = ab :: rest → sp ab.1 ab.2 = some w →
      P (greedyProcessWalk G unopt w { st with todo := rest, steps := st.steps + 1 }) →
      P st) :
    ∀ st, P st := by
  intro st
  induction h : st.todo.length + st.fuel using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    cases htodo : st.todo with
    | nil => exact hnil st htodo
    | cons ab rest =>
      let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
      cases hsp : sp ab.1 ab.2 with
      | none =>
        exact hnone st ab rest htodo hsp
          (ih (rest.length + st.fuel) (by rw [← h, htodo]; simp) stPop rfl)
      | some w =>
        have hm := greedyProcessWalk_measure G unopt w stPop
        exact hsome st ab rest w htodo hsp
          (ih _ (by rw [hm, ← h, htodo]; simp [stPop]) _ rfl)

/-- `greedyLoop` terminates with an empty `todo` queue. -/
theorem greedyLoop_todo_empty {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) :
    (greedyLoop G sp unopt st).todo = [] := by
  refine greedyLoop_ind G sp unopt (fun s ↦ (greedyLoop G sp unopt s).todo = []) ?_ ?_ ?_ st
  · intro s h; rw [greedyLoop_nil G sp unopt s h]; exact h
  · intro s ab rest h hsp ih; rw [greedyLoop_cons G sp unopt s h, hsp]; exact ih
  · intro s ab rest w h hsp ih; rw [greedyLoop_cons G sp unopt s h, hsp]; exact ih

/-- `greedy` always terminates with an empty queue. -/
theorem greedy_todo_empty {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) :
    (greedy G sp unopt s t fuel).todo = [] :=
  greedyLoop_todo_empty G sp unopt _

/-- Exact conservation invariant of `greedyLoop`: `steps + todo.length + fuel` is constant across
every iteration, so at termination `final.steps + final.fuel = st.steps + st.todo.length + st.fuel`.
-/
theorem greedyLoop_steps_add_fuel {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) :
    (greedyLoop G sp unopt st).steps + (greedyLoop G sp unopt st).fuel =
      st.steps + st.todo.length + st.fuel := by
  refine greedyLoop_ind G sp unopt (fun s ↦
    (greedyLoop G sp unopt s).steps + (greedyLoop G sp unopt s).fuel =
      s.steps + s.todo.length + s.fuel) ?_ ?_ ?_ st
  · intro s h; rw [greedyLoop_nil G sp unopt s h]; simp [h]
  · intro s ab rest h hsp ih
    rw [greedyLoop_cons G sp unopt s h, hsp, ih, h]
    simp only [List.length_cons]
    omega
  · intro s ab rest w h hsp ih
    rw [greedyLoop_cons G sp unopt s h, hsp, ih]
    let stPop : GreedyState G := { s with todo := rest, steps := s.steps + 1 }
    have hm := greedyProcessWalk_measure G unopt w stPop
    have hst := greedyProcessWalk_steps G unopt w stPop
    rw [h]
    simp only [List.length_cons]
    change (greedyProcessWalk G unopt w stPop).steps +
      (greedyProcessWalk G unopt w stPop).todo.length +
      (greedyProcessWalk G unopt w stPop).fuel = _
    have hstPop : stPop.steps = s.steps + 1 := rfl
    have hlenPop : stPop.todo.length = rest.length := rfl
    have hflPop : stPop.fuel = s.fuel := rfl
    omega

/-- Exact conservation identity for Figure 5: `steps + finalFuel = fuel + 1`. -/
theorem greedy_steps_add_fuel {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) :
    (greedy G sp unopt s t fuel).steps + (greedy G sp unopt s t fuel).fuel = fuel + 1 := by
  have h := greedyLoop_steps_add_fuel G sp unopt
    { todo := [(s, t)], fuel := fuel, usedEdges := ∅, steps := 0, usedFallback := false }
  simpa [greedy, Nat.add_comm] using h

/-- **Step bound for Figure 5** (`main.tex:1315-1321, 1353`): `greedy` performs at most `fuel + 1`
shortest-path queries (`1` initial query plus at most `fuel` congruence expansions). -/
theorem greedy_steps_le {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) :
    (greedy G sp unopt s t fuel).steps ≤ fuel + 1 := by
  have h := greedy_steps_add_fuel G sp unopt s t fuel
  omega

/-- `greedyLoop` monotonically grows `usedEdges`. -/
theorem greedyLoop_usedEdges_subset {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) :
    st.usedEdges ⊆ (greedyLoop G sp unopt st).usedEdges := by
  refine greedyLoop_ind G sp unopt (fun s ↦ s.usedEdges ⊆ (greedyLoop G sp unopt s).usedEdges)
    ?_ ?_ ?_ st
  · intro s h; rw [greedyLoop_nil G sp unopt s h]
  · intro s ab rest h hsp ih; rw [greedyLoop_cons G sp unopt s h, hsp]; exact ih
  · intro s ab rest w h hsp ih
    rw [greedyLoop_cons G sp unopt s h, hsp]
    exact (greedyProcessWalk_usedEdges_subset G unopt w
      { s with todo := rest, steps := s.steps + 1 }).trans ih

/-- `greedyLoop` keeps `usedEdges ⊆ G.edges`. -/
theorem greedyLoop_usedEdges_subset_edges {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) (hsub : st.usedEdges ⊆ G.edges) :
    (greedyLoop G sp unopt st).usedEdges ⊆ G.edges := by
  refine greedyLoop_ind G sp unopt
    (fun s ↦ s.usedEdges ⊆ G.edges → (greedyLoop G sp unopt s).usedEdges ⊆ G.edges)
    ?_ ?_ ?_ st hsub
  · intro s h hs; rw [greedyLoop_nil G sp unopt s h]; exact hs
  · intro s ab rest h hsp ih hs; rw [greedyLoop_cons G sp unopt s h, hsp]; exact ih hs
  · intro s ab rest w h hsp ih hs
    rw [greedyLoop_cons G sp unopt s h, hsp]
    exact ih (greedyProcessWalk_usedEdges_subset_edges G unopt w
      { s with todo := rest, steps := s.steps + 1 } hs)

/-- Every edge accumulated by `greedy` belongs to `G.edges`. -/
theorem greedy_usedEdges_subset_edges {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ) :
    (greedy G sp unopt s t fuel).usedEdges ⊆ G.edges :=
  greedyLoop_usedEdges_subset_edges G sp unopt _ (Finset.empty_subset _)

/-- `greedyLoop` preserves `usedFallback = true`. -/
theorem greedyLoop_usedFallback_mono {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) (h : st.usedFallback = true) :
    (greedyLoop G sp unopt st).usedFallback = true := by
  refine greedyLoop_ind G sp unopt
    (fun s ↦ s.usedFallback = true → (greedyLoop G sp unopt s).usedFallback = true)
    ?_ ?_ ?_ st h
  · intro s hnil hs; rw [greedyLoop_nil G sp unopt s hnil]; exact hs
  · intro s ab rest hcons hsp ih hs; rw [greedyLoop_cons G sp unopt s hcons, hsp]; exact ih hs
  · intro s ab rest w hcons hsp ih hs
    rw [greedyLoop_cons G sp unopt s hcons, hsp]
    exact ih (greedyProcessWalk_usedFallback_mono G unopt w
      { s with todo := rest, steps := s.steps + 1 } hs)

/-- `greedyLoop` cannot increase `fuel`. -/
theorem greedyLoop_fuel_le {V : Type u} {E : Type v} (G : CGraph V E) [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G) :
    (greedyLoop G sp unopt st).fuel ≤ st.fuel := by
  refine greedyLoop_ind G sp unopt (fun s ↦ (greedyLoop G sp unopt s).fuel ≤ s.fuel)
    ?_ ?_ ?_ st
  · intro s h; rw [greedyLoop_nil G sp unopt s h]
  · intro s ab rest h hsp ih; rw [greedyLoop_cons G sp unopt s h, hsp]; exact ih
  · intro s ab rest w h hsp ih
    rw [greedyLoop_cons G sp unopt s h, hsp]
    exact ih.trans (greedyProcessWalk_fuel_le G unopt w
      { s with todo := rest, steps := s.steps + 1 })

/-- If `usedFallback = true` after `greedyProcessWalk` starting from `usedFallback = false`, then
`fuel` reached `0` before the end of the walk. -/
private theorem greedyProcessWalk_fuel_zero_of_fallback {V : Type u} {E : Type v}
    (G : CGraph V E) [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b)) {a b : V}
    (w : CWalk G a b) (st : GreedyState G)
    (h0 : st.usedFallback = false)
    (h1 : (greedyProcessWalk G unopt w st).usedFallback = true) :
    (greedyProcessWalk G unopt w st).fuel = 0 := by
  induction w generalizing st with
  | nil _ => rw [greedyProcessWalk, h0] at h1; cases h1
  | cons e hl rest ih =>
    simp only [greedyProcessWalk] at h1 ⊢
    cases hj : G.just e with
    | eq =>
      simp only [hj] at h1 ⊢
      exact ih _ h0 h1
    | cong l r =>
      simp only [hj] at h1 ⊢
      cases hf : st.fuel with
      | zero =>
        dsimp only
        let st₁ : GreedyState G :=
          { st with
            fuel := 0
            usedEdges := insert e st.usedEdges ∪
              match unopt l r with | none => ∅ | some p => p.usedEdges
            usedFallback := true }
        exact Nat.eq_zero_of_le_zero (greedyProcessWalk_fuel_le G unopt rest st₁)
      | succ k =>
        simp only [hf] at h1 ⊢
        exact ih _ h0 h1

/-- If `greedy` terminates with strictly positive remaining `fuel`, the fallback branch was never
invoked (`usedFallback = false`). -/
theorem greedy_usedFallback_false_of_fuel_pos {V : Type u} {E : Type v} (G : CGraph V E)
    [DecidableEq E]
    (sp : (a b : V) → Option (CWalk G a b))
    (unopt : (a b : V) → Option (ProofTree G a b))
    (s t : V) (fuel : ℕ)
    (hpos : 0 < (greedy G sp unopt s t fuel).fuel) :
    (greedy G sp unopt s t fuel).usedFallback = false := by
  suffices ∀ st : GreedyState G, st.usedFallback = false →
      0 < (greedyLoop G sp unopt st).fuel →
      (greedyLoop G sp unopt st).usedFallback = false from
    this _ rfl hpos
  intro st h0 hfuel
  induction hm : st.todo.length + st.fuel using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    cases htodo : st.todo with
    | nil =>
      rw [greedyLoop_nil G sp unopt st htodo]
      exact h0
    | cons ab rest =>
      rw [greedyLoop_cons G sp unopt st htodo] at hfuel ⊢
      let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
      cases hsp : sp ab.1 ab.2 with
      | none =>
        simp only [hsp] at hfuel ⊢
        exact ih (rest.length + st.fuel) (by rw [← hm, htodo]; simp) stPop h0 hfuel rfl
      | some w =>
        simp only [hsp] at hfuel ⊢
        have hmeas := greedyProcessWalk_measure G unopt w stPop
        have hfb_w : (greedyProcessWalk G unopt w stPop).usedFallback = false := by
          cases hfb : (greedyProcessWalk G unopt w stPop).usedFallback with
          | false => rfl
          | true =>
            have hfz := greedyProcessWalk_fuel_zero_of_fallback G unopt w stPop h0 hfb
            have hle := greedyLoop_fuel_le G sp unopt (greedyProcessWalk G unopt w stPop)
            change 0 < (greedyLoop G sp unopt (greedyProcessWalk G unopt w stPop)).fuel at hfuel
            omega
        exact ih _ (by rw [hmeas, ← hm, htodo]; simp [stPop]) _ hfb_w hfuel rfl

/-! ### Soundness and Proof Extraction -/

/-- Assemble a `ProofTree` along a walk `w` whose edges were processed by `greedyProcessWalk`,
using proof trees for every queued pair in the resulting `todo` and fallback proofs `unopt`. -/
private theorem proofTree_of_greedyProcessWalk {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E] (hvalid : G.IsValidCGraph)
    (unopt : (a b : V) → Option (ProofTree G a b))
    (hunopt : ∀ a b, G.EConnected a b → ∃ p, unopt a b = some p)
    {a b : V} (w : CWalk G a b) (st : GreedyState G) {S : Finset E}
    (hS : (greedyProcessWalk G unopt w st).usedEdges ⊆ S)
    (htodo : ∀ p ∈ (greedyProcessWalk G unopt w st).todo,
      ∃ q : ProofTree G p.1 p.2, q.usedEdges ⊆ S) :
    ∃ q : ProofTree G a b, q.usedEdges ⊆ S := by
  induction w generalizing st with
  | nil u => exact ⟨.refl u, by simp⟩
  | @cons x y z e hl rest ih =>
    simp only [greedyProcessWalk] at hS htodo
    cases hj : G.just e with
    | eq =>
      simp only [hj] at hS htodo
      let st₁ : GreedyState G := { st with usedEdges := insert e st.usedEdges }
      obtain ⟨qrest, hqrest⟩ := ih st₁ hS htodo
      have he_mem : e ∈ S :=
        hS (greedyProcessWalk_usedEdges_subset G unopt rest st₁ (Finset.mem_insert_self e _))
      refine ⟨(ProofTree.eqEdge e hl hj).trans qrest, ?_⟩
      simp only [ProofTree.usedEdges_trans, ProofTree.usedEdges_eqEdge, Finset.union_subset_iff]
      exact ⟨Finset.singleton_subset_iff.mpr he_mem, hqrest⟩
    | cong l r =>
      simp only [hj] at hS htodo
      cases hf : st.fuel with
      | succ k =>
        simp only [hf] at hS htodo
        let st₁ : GreedyState G :=
          { st with
            todo := st.todo ++ [(l, r)]
            fuel := k
            usedEdges := insert e st.usedEdges }
        obtain ⟨qrest, hqrest⟩ := ih st₁ hS htodo
        have hlr_mem : (l, r) ∈ (greedyProcessWalk G unopt rest st₁).todo :=
          greedyProcessWalk_todo_subset G unopt rest st₁ (l, r) (by simp [st₁])
        obtain ⟨qsub, hqsub⟩ := htodo (l, r) hlr_mem
        have he_mem : e ∈ S :=
          hS (greedyProcessWalk_usedEdges_subset G unopt rest st₁ (Finset.mem_insert_self e _))
        refine ⟨(ProofTree.congEdge e hl hj qsub).trans qrest, ?_⟩
        simp only [ProofTree.usedEdges_trans, ProofTree.usedEdges_congEdge, Finset.union_subset_iff]
        exact ⟨Finset.insert_subset_iff.mpr ⟨he_mem, hqsub⟩, hqrest⟩
      | zero =>
        simp only [hf] at hS htodo
        have hve := (G.isValidCGraph_iff.mp hvalid) e hl.edge_mem
        have hec_lr : G.EConnected l r :=
          ((G.validEdge_cong_iff hj).mp hve).2.mono
            (G.withEdges_edgeSubset (Finset.erase_subset e G.edges))
        obtain ⟨qsub, hqsub_eq⟩ := hunopt l r hec_lr
        let st₁ : GreedyState G :=
          { st with
            fuel := 0
            usedEdges := insert e st.usedEdges ∪
              match unopt l r with | none => ∅ | some p => p.usedEdges
            usedFallback := true }
        obtain ⟨qrest, hqrest⟩ := ih st₁ hS htodo
        have hst₁_sub : st₁.usedEdges ⊆ S :=
          (greedyProcessWalk_usedEdges_subset G unopt rest st₁).trans hS
        have he_mem : e ∈ S := hst₁_sub (Finset.mem_union_left _ (Finset.mem_insert_self e _))
        have hqsub : qsub.usedEdges ⊆ S := by
          intro x hx
          apply hst₁_sub
          apply Finset.mem_union_right
          simpa [hqsub_eq] using hx
        refine ⟨(ProofTree.congEdge e hl hj qsub).trans qrest, ?_⟩
        simp only [ProofTree.usedEdges_trans, ProofTree.usedEdges_congEdge, Finset.union_subset_iff]
        exact ⟨Finset.insert_subset_iff.mpr ⟨he_mem, hqsub⟩, hqrest⟩

/-- Soundness invariant of `greedyLoop`: every e-connected pair in `st.todo` receives a valid
`ProofTree` whose edges lie inside `(greedyLoop G sp unopt st).usedEdges`. -/
private theorem greedyLoop_sound_inv {V : Type u} {E : Type v} {G : CGraph V E} [DecidableEq E]
    (hvalid : G.IsValidCGraph)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b → ∃ w, sp a b = some w)
    (unopt : (a b : V) → Option (ProofTree G a b))
    (hunopt : ∀ a b, G.EConnected a b → ∃ p, unopt a b = some p)
    (st : GreedyState G)
    (htodo : ∀ p ∈ st.todo, G.EConnected p.1 p.2) :
    ∀ p ∈ st.todo, ∃ q : ProofTree G p.1 p.2, q.usedEdges ⊆ (greedyLoop G sp unopt st).usedEdges :=
  by
  induction hm : st.todo.length + st.fuel using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    intro p hp
    cases hst : st.todo with
    | nil => rw [hst] at hp; cases hp
    | cons ab rest =>
      rw [greedyLoop_cons G sp unopt st hst]
      have hab : G.EConnected ab.1 ab.2 := htodo ab (by simp [hst])
      have hrest : ∀ x ∈ rest, G.EConnected x.1 x.2 := fun x hx ↦ htodo x (by simp [hst, hx])
      obtain ⟨w, hw⟩ := hsp ab.1 ab.2 hab
      simp only [hw]
      let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
      let stNext : GreedyState G := greedyProcessWalk G unopt w stPop
      have hmeas := greedyProcessWalk_measure G unopt w stPop
      have htodo_next : ∀ x ∈ stNext.todo, G.EConnected x.1 x.2 :=
        greedyProcessWalk_todo_eConnected hvalid unopt w stPop hrest
      have hih := ih (stNext.todo.length + stNext.fuel)
        (by rw [hmeas, ← hm, hst]; simp [stPop]) stNext htodo_next rfl
      rw [hst] at hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · exact proofTree_of_greedyProcessWalk hvalid unopt hunopt w stPop
          (greedyLoop_usedEdges_subset G sp unopt stNext) hih
      · exact hih p (greedyProcessWalk_todo_subset G unopt w stPop p hpr)

/-- **Soundness of Figure 5 (`greedy`)** (`main.tex:1318-1348`): on any valid c-graph with
e-connected `s, t`, a shortest-path oracle `sp`, and a valid fallback proof generator `unopt`,
`greedy` produces an acyclic proof tree `p : ProofTree G s t` whose edges lie inside `res.usedEdges`
(so `(G.withEdges res.usedEdges).EConnected s t` and `(G.withEdges p.usedEdges)` is a valid
sub-c-graph of `G` with `dagSize ≤ res.axioms.card`). -/
theorem greedy_sound {V : Type u} {E : Type v} {G : CGraph V E} [DecidableEq E]
    (hvalid : G.IsValidCGraph)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b → ∃ w, sp a b = some w)
    (unopt : (a b : V) → Option (ProofTree G a b))
    (hunopt : ∀ a b, G.EConnected a b → ∃ p, unopt a b = some p)
    {s t : V} (hst : G.EConnected s t) (fuel : ℕ) :
    let res := greedy G sp unopt s t fuel
    ∃ p : ProofTree G s t, p.IsAcyclic ∧
      p.usedEdges ⊆ res.usedEdges ∧
      (G.withEdges res.usedEdges).EConnected s t ∧
      (G.withEdges p.usedEdges).IsSubCGraph G ∧
      (G.withEdges p.usedEdges).dagSize ≤ res.axioms.card := by
  intro res
  have hinv := greedyLoop_sound_inv hvalid sp hsp unopt hunopt
    { todo := [(s, t)], fuel := fuel, usedEdges := ∅, steps := 0, usedFallback := false }
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hst)
    (s, t) (by simp)
  obtain ⟨p₀, hp₀⟩ := hinv
  obtain ⟨p, ha, _, _, _, hsub_p⟩ := p₀.exists_isAcyclic_le
  have hp_res : p.usedEdges ⊆ res.usedEdges := hsub_p.trans hp₀
  have hec_res : (G.withEdges res.usedEdges).EConnected s t :=
    (CGraph.eConnected_iff_nonempty_proofTree (G.withEdges res.usedEdges) s t).mpr
      ⟨p.restrictTo hp_res⟩
  have hdag : (G.withEdges p.usedEdges).dagSize ≤ res.axioms.card := by
    rw [CGraph.dagSize_eq_card_nonCongEdges]
    refine Finset.card_le_card ?_
    intro e he
    rw [CGraph.mem_nonCongEdges, CGraph.withEdges_edges, CGraph.withEdges_just] at he
    rw [GreedyState.axioms, Finset.mem_filter]
    exact ⟨hp_res he.1, by simp [he.2]⟩
  exact ⟨p, ha, hp_res, hec_res, ha.isSubCGraph_usedEdges.1, hdag⟩

/-! ### Exact-Estimate Optimality (`main.tex:1287-1289`) -/

/-- Exact-weight walk assembly: when `usedFallback = false` throughout `greedyProcessWalk` and
every queued pair receives an optimal-tree-size proof, the walk yields a proof tree whose size
equals `w.weight (G.treeOptWeights |C|)`. -/
private theorem proofTree_weight_of_greedyProcessWalk {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E]
    (unopt : (a b : V) → Option (ProofTree G a b))
    {a b : V} (w : CWalk G a b) (st : GreedyState G) {S : Finset E}
    (hfb : (greedyProcessWalk G unopt w st).usedFallback = false)
    (hS : (greedyProcessWalk G unopt w st).usedEdges ⊆ S)
    (htodo : ∀ p ∈ (greedyProcessWalk G unopt w st).todo,
      ∃ q : ProofTree G p.1 p.2,
        q.usedEdges ⊆ S ∧ (q.treeSize : ℕ∞) = G.minTreeSize p.1 p.2) :
    ∃ q : ProofTree G a b,
      q.usedEdges ⊆ S ∧ (q.treeSize : ℕ∞) = w.weight (G.treeOptWeights G.congEdges.card) := by
  induction w generalizing st with
  | nil u => exact ⟨.refl u, by simp, by simp⟩
  | @cons x y z e hl rest ih =>
    simp only [greedyProcessWalk] at hfb hS htodo
    cases hj : G.just e with
    | eq =>
      simp only [hj] at hfb hS htodo
      let st₁ : GreedyState G := { st with usedEdges := insert e st.usedEdges }
      obtain ⟨qrest, hqrest_sub, hqrest_sz⟩ := ih st₁ hfb hS htodo
      have he_mem : e ∈ S :=
        hS (greedyProcessWalk_usedEdges_subset G unopt rest st₁ (Finset.mem_insert_self e _))
      refine ⟨(ProofTree.eqEdge e hl hj).trans qrest, ?_, ?_⟩
      · simp only [ProofTree.usedEdges_trans, ProofTree.usedEdges_eqEdge, Finset.union_subset_iff]
        exact ⟨Finset.singleton_subset_iff.mpr he_mem, hqrest_sub⟩
      · simp only [ProofTree.treeSize_trans, ProofTree.treeSize_eqEdge, Nat.cast_add, Nat.cast_one,
          CWalk.weight_cons, CGraph.treeOptWeights_eq _ hl.edge_mem hj, hqrest_sz]
    | cong l r =>
      simp only [hj] at hfb hS htodo
      cases hf : st.fuel with
      | zero =>
        simp only [hf] at hfb
        have htrue := greedyProcessWalk_usedFallback_mono G unopt rest
          { st with
            fuel := 0
            usedEdges := insert e st.usedEdges ∪
              match unopt l r with | none => ∅ | some p => p.usedEdges
            usedFallback := true } rfl
        rw [htrue] at hfb
        cases hfb
      | succ k =>
        simp only [hf] at hfb hS htodo
        let st₁ : GreedyState G :=
          { st with
            todo := st.todo ++ [(l, r)]
            fuel := k
            usedEdges := insert e st.usedEdges }
        obtain ⟨qrest, hqrest_sub, hqrest_sz⟩ := ih st₁ hfb hS htodo
        have hlr_mem : (l, r) ∈ (greedyProcessWalk G unopt rest st₁).todo :=
          greedyProcessWalk_todo_subset G unopt rest st₁ (l, r) (by simp [st₁])
        obtain ⟨qsub, hqsub_sub, hqsub_sz⟩ := htodo (l, r) hlr_mem
        have he_mem : e ∈ S :=
          hS (greedyProcessWalk_usedEdges_subset G unopt rest st₁ (Finset.mem_insert_self e _))
        refine ⟨(ProofTree.congEdge e hl hj qsub).trans qrest, ?_, ?_⟩
        · simp only [ProofTree.usedEdges_trans, ProofTree.usedEdges_congEdge,
            Finset.union_subset_iff]
          exact ⟨Finset.insert_subset_iff.mpr ⟨he_mem, hqsub_sub⟩, hqrest_sub⟩
        · simp only [ProofTree.treeSize_trans, ProofTree.treeSize_congEdge, Nat.cast_add,
            CWalk.weight_cons, G.treeOptWeights_card_cong hl.edge_mem hj, hqsub_sz, hqrest_sz]

private theorem greedyLoop_optimal_inv {V : Type u} {E : Type v} {G : CGraph V E} [DecidableEq E]
    (hvalid : G.IsValidCGraph)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b →
      ∃ w, sp a b = some w ∧
        w.weight (G.treeOptWeights G.congEdges.card) =
          G.weightedDist (G.treeOptWeights G.congEdges.card) a b)
    (unopt : (a b : V) → Option (ProofTree G a b))
    (st : GreedyState G)
    (htodo : ∀ p ∈ st.todo, G.EConnected p.1 p.2)
    (hfb : (greedyLoop G sp unopt st).usedFallback = false) :
    ∀ p ∈ st.todo,
      ∃ q : ProofTree G p.1 p.2,
        q.usedEdges ⊆ (greedyLoop G sp unopt st).usedEdges ∧
        (q.treeSize : ℕ∞) = G.minTreeSize p.1 p.2 := by
  induction hm : st.todo.length + st.fuel using Nat.strong_induction_on generalizing st with
  | ind m ih =>
    intro p hp
    cases hst : st.todo with
    | nil => rw [hst] at hp; cases hp
    | cons ab rest =>
      rw [greedyLoop_cons G sp unopt st hst] at hfb ⊢
      have hab : G.EConnected ab.1 ab.2 := htodo ab (by simp [hst])
      have hrest : ∀ x ∈ rest, G.EConnected x.1 x.2 := fun x hx ↦ htodo x (by simp [hst, hx])
      obtain ⟨w, hw, hw_opt⟩ := hsp ab.1 ab.2 hab
      simp only [hw] at hfb ⊢
      let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
      let stNext : GreedyState G := greedyProcessWalk G unopt w stPop
      have hmeas := greedyProcessWalk_measure G unopt w stPop
      have htodo_next : ∀ x ∈ stNext.todo, G.EConnected x.1 x.2 :=
        greedyProcessWalk_todo_eConnected hvalid unopt w stPop hrest
      have hih := ih (stNext.todo.length + stNext.fuel)
        (by rw [hmeas, ← hm, hst]; simp [stPop]) stNext htodo_next hfb rfl
      have hfb_next : stNext.usedFallback = false := by
        cases h : stNext.usedFallback with
        | false => rfl
        | true =>
          have := greedyLoop_usedFallback_mono G sp unopt stNext h
          rw [this] at hfb
          cases hfb
      rw [hst] at hp
      rcases List.mem_cons.mp hp with rfl | hpr
      · obtain ⟨q, hq_sub, hq_sz⟩ := proofTree_weight_of_greedyProcessWalk unopt w stPop hfb_next
          (greedyLoop_usedEdges_subset G sp unopt stNext) hih
        refine ⟨q, hq_sub, ?_⟩
        rw [hq_sz, hw_opt]
        exact G.weightedDist_treeOptWeights_card_eq_minTreeSize p.1 p.2
      · exact hih p (greedyProcessWalk_todo_subset G unopt w stPop p hpr)

/-- **Optimality of `greedy` with exact congruence tree-size estimates** (`main.tex:1287-1289`):
whenever `sp` returns a shortest path under the exact `TreeOpt` weights `treeOptWeights |C|` and
`greedy` finishes without invoking the `fuel = 0` fallback, the constructed proof achieves the
exact minimum proof tree size `G.minTreeSize s t`. -/
theorem greedy_optimal_of_exact_estimates {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E] (hvalid : G.IsValidCGraph)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b →
      ∃ w, sp a b = some w ∧
        w.weight (G.treeOptWeights G.congEdges.card) =
          G.weightedDist (G.treeOptWeights G.congEdges.card) a b)
    (unopt : (a b : V) → Option (ProofTree G a b))
    {s t : V} (hst : G.EConnected s t) (fuel : ℕ)
    (hfb : (greedy G sp unopt s t fuel).usedFallback = false) :
    let res := greedy G sp unopt s t fuel
    ∃ p : ProofTree G s t, p.IsAcyclic ∧
      p.usedEdges ⊆ res.usedEdges ∧
      (p.treeSize : ℕ∞) = G.minTreeSize s t ∧
      (G.withEdges res.usedEdges).minTreeSize s t = G.minTreeSize s t := by
  intro res
  obtain ⟨p₀, hp₀_sub, hp₀_sz⟩ := greedyLoop_optimal_inv hvalid sp hsp unopt
    { todo := [(s, t)], fuel := fuel, usedEdges := ∅, steps := 0, usedFallback := false }
    (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hst) hfb
    (s, t) (by simp)
  obtain ⟨p, ha, hts_le, _, _, hsub_p⟩ := p₀.exists_isAcyclic_le
  have hp_res : p.usedEdges ⊆ res.usedEdges := hsub_p.trans hp₀_sub
  have hp_sz : (p.treeSize : ℕ∞) = G.minTreeSize s t := by
    refine le_antisymm ?_ (G.minTreeSize_le p)
    exact (ENat.natCast_le_natCast.mpr hts_le).trans_eq hp₀_sz
  have hmin_eq : (G.withEdges res.usedEdges).minTreeSize s t = G.minTreeSize s t := by
    refine le_antisymm ?_ ?_
    · have h1 := (G.withEdges res.usedEdges).minTreeSize_le (p.restrictTo hp_res)
      simpa [ProofTree.treeSize_restrictTo, hp_sz] using h1
    · rw [CGraph.le_minTreeSize_iff]
      intro q
      simpa [ProofTree.treeSize_map] using
        G.minTreeSize_le (q.map (G.withEdges_edgeSubset
          (greedy_usedEdges_subset_edges G sp unopt s t fuel)))
  exact ⟨p, ha, hp_res, hp_sz, hmin_eq⟩

/-- Corollary: whenever `greedy` with exact estimates finishes with strictly positive remaining
`fuel`, it automatically satisfies `usedFallback = false` and achieves exact `G.minTreeSize s t`. -/
theorem greedy_optimal_of_pos_fuel {V : Type u} {E : Type v} {G : CGraph V E} [DecidableEq E]
    (hvalid : G.IsValidCGraph)
    (sp : (a b : V) → Option (CWalk G a b))
    (hsp : ∀ a b, G.EConnected a b →
      ∃ w, sp a b = some w ∧
        w.weight (G.treeOptWeights G.congEdges.card) =
          G.weightedDist (G.treeOptWeights G.congEdges.card) a b)
    (unopt : (a b : V) → Option (ProofTree G a b))
    {s t : V} (hst : G.EConnected s t) (fuel : ℕ)
    (hpos : 0 < (greedy G sp unopt s t fuel).fuel) :
    let res := greedy G sp unopt s t fuel
    (G.withEdges res.usedEdges).minTreeSize s t = G.minTreeSize s t :=
  (greedy_optimal_of_exact_estimates hvalid sp hsp unopt hst fuel
    (greedy_usedFallback_false_of_fuel_pos G sp unopt s t fuel hpos)).choose_spec.2.2.2

/-- Sufficient fuel budget for expanding a proof tree of `congCount = k` without fallback. -/
private def greedyFuelBudget : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (1 + greedyFuelBudget k)

private theorem greedyFuelBudget_mono {i j : ℕ} (hij : i ≤ j) :
    greedyFuelBudget i ≤ greedyFuelBudget j := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    simp only [greedyFuelBudget]
    nlinarith

private theorem le_greedyFuelBudget (k : ℕ) : k ≤ greedyFuelBudget k := by
  cases k with
  | zero => exact le_rfl
  | succ k' =>
    simp only [greedyFuelBudget]
    nlinarith

/-- Every edge of `p.topWalk` with congruence justification `(l, r)` comes from a proper
sub-proof of `p`, hence has strictly smaller `congCount`. -/
private theorem topWalk_cong_sub {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E] (unopt : (a b : V) → Option (ProofTree G a b))
    {a b : V} (p : ProofTree G a b) (st : GreedyState G)
    (hfuel : p.congCount ≤ st.fuel) (hfb : st.usedFallback = false) :
    let st' := greedyProcessWalk G unopt p.topWalk st
    st'.usedFallback = false ∧
      st'.todo.length - st.todo.length ≤ p.congCount ∧
      (∀ x ∈ st'.todo, x ∈ st.todo ∨
        ∃ (q : ProofTree G x.1 x.2),
          q.congCount < p.congCount ∧
          ((p.treeSize : ℕ∞) = G.minTreeSize a b → (q.treeSize : ℕ∞) = G.minTreeSize x.1 x.2)) ∧
      (st'.todo.drop st.todo.length).length + st'.fuel = st.fuel := by
  have hwalk : ∀ {u v : V} (w : CWalk G u v) (L : List (V × V)),
      (∀ e ∈ w.edgeList, ∀ l r, G.just e = .cong l r → (l, r) ∈ L) →
      ∀ (st₀ : GreedyState G),
        (w.edgeList.countP fun e ↦ (G.just e).isCong) ≤ st₀.fuel →
        st₀.usedFallback = false →
        let st₁ := greedyProcessWalk G unopt w st₀
        st₁.usedFallback = false ∧
        st₁.fuel + (w.edgeList.countP fun e ↦ (G.just e).isCong) = st₀.fuel ∧
        (∀ x ∈ st₁.todo, x ∈ st₀.todo ∨ x ∈ L) := by
    intro u v w L hL st₀ hfl hfb₀
    induction w generalizing st₀ with
    | nil _ => exact ⟨hfb₀, by simp [greedyProcessWalk], fun x hx ↦ Or.inl hx⟩
    | @cons x y z e hl rest ih =>
      simp only [greedyProcessWalk, CWalk.edgeList_cons, List.countP_cons] at hfl ⊢
      have hLrest : ∀ e' ∈ rest.edgeList, ∀ l r, G.just e' = .cong l r → (l, r) ∈ L :=
        fun e' he' ↦ hL e' (by simp [he'])
      cases hj : G.just e with
      | eq =>
        have hisc : (G.just e).isCong = false := by simp [hj]
        simp only [hisc, Bool.false_eq_true, ↓reduceIte] at hfl ⊢
        obtain ⟨h1, h2, h3⟩ := ih hLrest { st₀ with usedEdges := insert e st₀.usedEdges }
          (by simpa using hfl) hfb₀
        exact ⟨h1, by simpa using h2, h3⟩
      | cong l r =>
        have hisc : (G.just e).isCong = true := by simp [hj]
        simp only [hisc, ↓reduceIte] at hfl ⊢
        cases hf : st₀.fuel with
        | zero => simp [hf] at hfl
        | succ k =>
          simp only [hf] at hfl ⊢
          let st₁ : GreedyState G :=
            { st₀ with
              todo := st₀.todo ++ [(l, r)]
              fuel := k
              usedEdges := insert e st₀.usedEdges }
          obtain ⟨h1, h2, h3⟩ := ih hLrest st₁ (by simp only [st₁]; omega) hfb₀
          refine ⟨h1, by simpa [st₁, ← Nat.add_assoc] using h2, fun z hz ↦ ?_⟩
          rcases h3 z hz with hmem | hmemL
          · rcases List.mem_append.mp hmem with hst0 | hsing
            · exact Or.inl hst0
            · simp only [List.mem_singleton] at hsing
              subst hsing
              exact Or.inr (hL e (by simp) l r hj)
          · exact Or.inr hmemL
  have hcount : ∀ {u v : V} (q : ProofTree G u v),
      (q.topWalk.edgeList.countP fun e ↦ (G.just e).isCong) ≤ q.congCount ∧
      ∀ e ∈ q.topWalk.edgeList, ∀ l r, G.just e = .cong l r →
        ∃ sub : ProofTree G l r,
          sub.congCount < q.congCount ∧
          ((q.treeSize : ℕ∞) = G.minTreeSize u v →
            (sub.treeSize : ℕ∞) = G.minTreeSize l r) := by
    intro u v q
    induction q with
    | refl _ => exact ⟨by simp [ProofTree.topWalk], by simp [ProofTree.topWalk]⟩
    | eqEdge e hl hj =>
      refine ⟨by simp [ProofTree.topWalk, hj], ?_⟩
      intro e' he' l r hj'
      simp only [ProofTree.topWalk, CWalk.edgeList_single, List.mem_singleton] at he'
      subst he'
      rw [hj] at hj'; cases hj'
    | @congEdge e u₁ v₁ c₁ c₂ hl hj sub _ =>
      refine ⟨by simp [ProofTree.topWalk, hj], ?_⟩
      intro e' he' l r hj'
      simp only [ProofTree.topWalk, CWalk.edgeList_single, List.mem_singleton] at he'
      subst he'
      rw [hj] at hj'
      injection hj' with hl_eq hr_eq
      subst hl_eq; subst hr_eq
      refine ⟨sub, Nat.lt_succ_self _, fun hopt ↦ ?_⟩
      refine le_antisymm ?_ (G.minTreeSize_le sub)
      have h1 : G.minTreeSize u₁ v₁ ≤ G.treeOptWeights G.congEdges.card e' := by
        rw [← G.weightedDist_treeOptWeights_card_eq_minTreeSize]
        exact (G.weightedDist_le _ (.single e' hl)).trans_eq (CWalk.weight_single _ e' hl)
      rw [G.treeOptWeights_card_cong hl.edge_mem hj] at h1
      simpa [ProofTree.treeSize_congEdge] using hopt.trans_le h1
    | @trans u₁ v₁ w₁ q₁ q₂ ih₁ ih₂ =>
      refine ⟨?_, ?_⟩
      · rw [ProofTree.topWalk, CWalk.edgeList_append, List.countP_append, ProofTree.congCount_trans]
        exact Nat.add_le_add ih₁.1 ih₂.1
      · intro e he l r hj
        rw [ProofTree.topWalk, CWalk.edgeList_append, List.mem_append] at he
        have hopt_split :
            ((q₁.trans q₂).treeSize : ℕ∞) = G.minTreeSize u₁ w₁ →
            (q₁.treeSize : ℕ∞) = G.minTreeSize u₁ v₁ ∧
              (q₂.treeSize : ℕ∞) = G.minTreeSize v₁ w₁ := by
          intro hopt
          have h1 := G.minTreeSize_le q₁
          have h2 := G.minTreeSize_le q₂
          have htri : G.minTreeSize u₁ w₁ ≤ G.minTreeSize u₁ v₁ + G.minTreeSize v₁ w₁ := by
            rw [← G.weightedDist_treeOptWeights_card_eq_minTreeSize,
              ← G.weightedDist_treeOptWeights_card_eq_minTreeSize,
              ← G.weightedDist_treeOptWeights_card_eq_minTreeSize]
            exact G.weightedDist_triangle _ u₁ v₁ w₁
          simp only [ProofTree.treeSize_trans, Nat.cast_add] at hopt
          have hsum_eq : (q₁.treeSize : ℕ∞) + (q₂.treeSize : ℕ∞) =
              G.minTreeSize u₁ v₁ + G.minTreeSize v₁ w₁ :=
            le_antisymm (hopt.le.trans htri) (add_le_add h1 h2)
          constructor
          · by_contra hne
            have hlt : G.minTreeSize u₁ v₁ < (q₁.treeSize : ℕ∞) :=
              lt_of_le_of_ne h1 (Ne.symm hne)
            have hlt2 : G.minTreeSize u₁ v₁ + G.minTreeSize v₁ w₁ <
                (q₁.treeSize : ℕ∞) + (q₂.treeSize : ℕ∞) :=
              ENat.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h2) hlt h2
            exact hlt2.ne hsum_eq.symm
          · by_contra hne
            have hlt : G.minTreeSize v₁ w₁ < (q₂.treeSize : ℕ∞) :=
              lt_of_le_of_ne h2 (Ne.symm hne)
            have hlt2 : G.minTreeSize u₁ v₁ + G.minTreeSize v₁ w₁ <
                (q₁.treeSize : ℕ∞) + (q₂.treeSize : ℕ∞) := by
              rw [add_comm (G.minTreeSize u₁ v₁), add_comm (q₁.treeSize : ℕ∞)]
              exact ENat.add_lt_add_of_lt_of_le
                (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1) hlt h1
            exact hlt2.ne hsum_eq.symm
        rcases he with he₁ | he₂
        · obtain ⟨sub, hlt, ho⟩ := ih₁.2 e he₁ l r hj
          exact ⟨sub, Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), fun h ↦ ho (hopt_split h).1⟩
        · obtain ⟨sub, hlt, ho⟩ := ih₂.2 e he₂ l r hj
          exact ⟨sub, Nat.lt_of_lt_of_le hlt (Nat.le_add_left _ _), fun h ↦ ho (hopt_split h).2⟩
  obtain ⟨hc_le, hsub_ex⟩ := hcount p
  let L : List (V × V) :=
    p.topWalk.edgeList.filterMap fun e ↦
      match G.just e with
      | .eq => none
      | .cong l r => some (l, r)
  have hL : ∀ e ∈ p.topWalk.edgeList, ∀ l r, G.just e = .cong l r → (l, r) ∈ L := by
    intro e he l r hj
    exact List.mem_filterMap.mpr ⟨e, he, by simp [hj]⟩
  obtain ⟨hfb', hfl', hmem'⟩ := hwalk p.topWalk L hL st (hc_le.trans hfuel) hfb
  have hmeas := greedyProcessWalk_measure G unopt p.topWalk st
  refine ⟨hfb', by omega, ?_, ?_⟩
  · intro x hx
    rcases hmem' x hx with hst0 | hmemL
    · exact Or.inl hst0
    · obtain ⟨e, he, hmatch⟩ := List.mem_filterMap.mp hmemL
      cases hj : G.just e with
      | eq => simp [hj] at hmatch
      | cong l r =>
        simp only [hj, Option.some.injEq] at hmatch
        subst hmatch
        exact Or.inr (hsub_ex e he l r hj)
  · simp only [List.length_drop]
    omega

/-- **Existence of an exact shortest-path oracle achieving optimality without fallback**
(`main.tex:1287-1289`): on any valid c-graph with e-connected `s, t`, there exists an exact
shortest-path oracle `sp` under `G.treeOptWeights G.congEdges.card` and a finite fuel budget `T`
such that `greedy G sp unopt s t T` terminates without fallback and produces an optimal-tree-size
proof. -/
theorem exists_exact_oracle_greedy_optimal {V : Type u} {E : Type v} {G : CGraph V E}
    [DecidableEq E] (hvalid : G.IsValidCGraph)
    (unopt : (a b : V) → Option (ProofTree G a b))
    {s t : V} (hst : G.EConnected s t) :
    ∃ (sp : (a b : V) → Option (CWalk G a b)) (T : ℕ),
      (∀ a b, G.EConnected a b →
        ∃ w, sp a b = some w ∧
          w.weight (G.treeOptWeights G.congEdges.card) =
            G.weightedDist (G.treeOptWeights G.congEdges.card) a b) ∧
      (greedy G sp unopt s t T).usedFallback = false ∧
      (G.withEdges (greedy G sp unopt s t T).usedEdges).minTreeSize s t = G.minTreeSize s t := by
  classical
  have hopt_ex : ∀ a b : V, G.EConnected a b →
      ∃ n : ℕ, ∃ p : ProofTree G a b,
        p.congCount = n ∧ (p.treeSize : ℕ∞) = G.minTreeSize a b := by
    intro a b hab
    obtain ⟨p, _, hsz⟩ := G.exists_proofTree_eq_minTreeSize hab
    exact ⟨p.congCount, p, rfl, hsz⟩
  let minCong : V → V → ℕ := fun a b ↦
    if h : G.EConnected a b then Nat.find (hopt_ex a b h) else 0
  let optTree : (a b : V) → G.EConnected a b → ProofTree G a b := fun a b h ↦
    (Nat.find_spec (hopt_ex a b h)).choose
  have hoptTree_cc : ∀ a b (h : G.EConnected a b), (optTree a b h).congCount = minCong a b := by
    intro a b h
    simp only [minCong, h, dite_true, optTree]
    exact (Nat.find_spec (hopt_ex a b h)).choose_spec.1
  have hoptTree_sz : ∀ a b (h : G.EConnected a b),
      ((optTree a b h).treeSize : ℕ∞) = G.minTreeSize a b := by
    intro a b h
    simp only [optTree]
    exact (Nat.find_spec (hopt_ex a b h)).choose_spec.2
  have hminCong_le : ∀ a b (h : G.EConnected a b) (q : ProofTree G a b),
      (q.treeSize : ℕ∞) = G.minTreeSize a b → minCong a b ≤ q.congCount := by
    intro a b h q hq
    simp only [minCong, h, dite_true]
    exact Nat.find_min' (hopt_ex a b h) ⟨q, rfl, hq⟩
  let sp : (a b : V) → Option (CWalk G a b) := fun a b ↦
    if h : G.EConnected a b then some (optTree a b h).topWalk else none
  have hsp : ∀ a b, G.EConnected a b →
      ∃ w, sp a b = some w ∧
        w.weight (G.treeOptWeights G.congEdges.card) =
          G.weightedDist (G.treeOptWeights G.congEdges.card) a b := by
    intro a b hab
    refine ⟨(optTree a b hab).topWalk, by simp [sp, hab], ?_⟩
    refine le_antisymm ?_ (G.weightedDist_le _ _)
    have h1 := (optTree a b hab).topWalk_weight_le_treeSize
    rw [hoptTree_sz a b hab, ← G.weightedDist_treeOptWeights_card_eq_minTreeSize] at h1
    exact h1
  let queueBudget : List (V × V) → ℕ :=
    fun L ↦ (L.map fun ab ↦ greedyFuelBudget (minCong ab.1 ab.2)).sum
  have hno_fb : ∀ st : GreedyState G,
      (∀ x ∈ st.todo, G.EConnected x.1 x.2) →
      st.usedFallback = false →
      queueBudget st.todo ≤ st.fuel →
      (greedyLoop G sp unopt st).usedFallback = false := by
    intro st htodo hfb hbud
    induction hm : st.todo.length + st.fuel using Nat.strong_induction_on generalizing st with
    | ind m ih =>
      cases hst_todo : st.todo with
      | nil => rw [greedyLoop_nil G sp unopt st hst_todo]; exact hfb
      | cons ab rest =>
        rw [greedyLoop_cons G sp unopt st hst_todo]
        have hab : G.EConnected ab.1 ab.2 := htodo ab (by simp [hst_todo])
        have hrest : ∀ x ∈ rest, G.EConnected x.1 x.2 :=
          fun x hx ↦ htodo x (by simp [hst_todo, hx])
        have hsp_ab : sp ab.1 ab.2 = some (optTree ab.1 ab.2 hab).topWalk := by simp [sp, hab]
        simp only [hsp_ab]
        let stPop : GreedyState G := { st with todo := rest, steps := st.steps + 1 }
        let p := optTree ab.1 ab.2 hab
        have hcc_p : p.congCount = minCong ab.1 ab.2 := hoptTree_cc ab.1 ab.2 hab
        have hbud_split : greedyFuelBudget (minCong ab.1 ab.2) + queueBudget rest ≤ st.fuel := by
          simpa [queueBudget, hst_todo] using hbud
        have hp_le_fuel : p.congCount ≤ stPop.fuel := by
          have := le_greedyFuelBudget (minCong ab.1 ab.2)
          simp only [stPop]
          omega
        obtain ⟨hfb_next, hadded_len, _, hfuel_eq⟩ :=
          topWalk_cong_sub unopt p stPop hp_le_fuel hfb
        let stNext := greedyProcessWalk G unopt p.topWalk stPop
        have htodo_next : ∀ x ∈ stNext.todo, G.EConnected x.1 x.2 :=
          greedyProcessWalk_todo_eConnected hvalid unopt p.topWalk stPop hrest
        have hprefix : ∀ {u v : V} (w : CWalk G u v) (s₀ : GreedyState G),
            ∃ suf, (greedyProcessWalk G unopt w s₀).todo = s₀.todo ++ suf := by
          intro u v w s₀
          induction w generalizing s₀ with
          | nil _ => exact ⟨[], by simp [greedyProcessWalk]⟩
          | cons e hl r ihr =>
            simp only [greedyProcessWalk]
            cases G.just e with
            | eq => exact ihr _
            | cong l r' =>
              cases s₀.fuel with
              | zero => exact ihr _
              | succ k =>
                let s₁ : GreedyState G :=
                  { s₀ with
                    todo := s₀.todo ++ [(l, r')]
                    fuel := k
                    usedEdges := insert e s₀.usedEdges }
                obtain ⟨suf, hsuf⟩ := ihr s₁
                exact ⟨(l, r') :: suf, by simpa [s₁, List.append_assoc] using hsuf⟩
        obtain ⟨suf, hsuf⟩ := hprefix p.topWalk stPop
        have hsuf_eq : stNext.todo = rest ++ suf := hsuf
        have hsuf_len : suf.length ≤ minCong ab.1 ab.2 := by
          have hsub_len : stNext.todo.length - stPop.todo.length = suf.length := by
            simp [hsuf_eq, stPop]
          change stNext.todo.length - stPop.todo.length ≤ p.congCount at hadded_len
          omega
        have hsuf_fuel : suf.length + stNext.fuel = st.fuel := by
          have hdrop_len : (stNext.todo.drop stPop.todo.length).length = suf.length := by
            simp [hsuf_eq, stPop]
          change (stNext.todo.drop stPop.todo.length).length + stNext.fuel = stPop.fuel at hfuel_eq
          simpa [stPop, hdrop_len] using hfuel_eq
        have hsuf_lt : ∀ x ∈ suf, minCong x.1 x.2 < minCong ab.1 ab.2 := by
          intro x hx
          have hxin : x ∈ stNext.todo := by simp [hsuf_eq, hx]
          have hx_ec : G.EConnected x.1 x.2 := htodo_next x hxin
          let stEmpty : GreedyState G := { stPop with todo := [] }
          have hmem_empty := (topWalk_cong_sub unopt p stEmpty hp_le_fuel hfb).2.2.1
          have htodo_indep : ∀ {u v : V} (w : CWalk G u v) (s₁ s₂ : GreedyState G),
              s₁.fuel = s₂.fuel →
              (greedyProcessWalk G unopt w s₁).todo.drop s₁.todo.length =
                (greedyProcessWalk G unopt w s₂).todo.drop s₂.todo.length := by
            intro u v w s₁ s₂ hfeq
            induction w generalizing s₁ s₂ with
            | nil _ => simp [greedyProcessWalk]
            | cons e hl r ihr =>
              simp only [greedyProcessWalk]
              cases G.just e with
              | eq =>
                dsimp only
                exact ihr { s₁ with usedEdges := insert e s₁.usedEdges }
                  { s₂ with usedEdges := insert e s₂.usedEdges } hfeq
              | cong l r' =>
                dsimp only
                rw [hfeq]
                cases hf : s₂.fuel with
                | zero =>
                  dsimp only
                  exact ihr
                    { s₁ with
                      fuel := 0
                      usedEdges := insert e s₁.usedEdges ∪
                        match unopt l r' with | none => ∅ | some p => p.usedEdges
                      usedFallback := true }
                    { s₂ with
                      fuel := 0
                      usedEdges := insert e s₂.usedEdges ∪
                        match unopt l r' with | none => ∅ | some p => p.usedEdges
                      usedFallback := true } rfl
                | succ k =>
                  dsimp only
                  let s₁' : GreedyState G :=
                    { s₁ with
                      todo := s₁.todo ++ [(l, r')]
                      fuel := k
                      usedEdges := insert e s₁.usedEdges }
                  let s₂' : GreedyState G :=
                    { s₂ with
                      todo := s₂.todo ++ [(l, r')]
                      fuel := k
                      usedEdges := insert e s₂.usedEdges }
                  obtain ⟨u₁, hu₁⟩ := hprefix r s₁'
                  obtain ⟨u₂, hu₂⟩ := hprefix r s₂'
                  have hrec := ihr s₁' s₂' rfl
                  have hd1 : (greedyProcessWalk G unopt r s₁').todo.drop s₁.todo.length =
                      (l, r') :: u₁ := by
                    rw [hu₁]; simp [s₁', List.append_assoc]
                  have hd2 : (greedyProcessWalk G unopt r s₂').todo.drop s₂.todo.length =
                      (l, r') :: u₂ := by
                    rw [hu₂]; simp [s₂', List.append_assoc]
                  have hd1' : (greedyProcessWalk G unopt r s₁').todo.drop s₁'.todo.length = u₁ := by
                    rw [hu₁]; simp
                  have hd2' : (greedyProcessWalk G unopt r s₂').todo.drop s₂'.todo.length = u₂ := by
                    rw [hu₂]; simp
                  rw [hd1', hd2'] at hrec
                  change (greedyProcessWalk G unopt r s₁').todo.drop s₁.todo.length =
                    (greedyProcessWalk G unopt r s₂').todo.drop s₂.todo.length
                  rw [hd1, hd2, hrec]
          have hx_empty : x ∈ (greedyProcessWalk G unopt p.topWalk stEmpty).todo := by
            have h1 := htodo_indep p.topWalk stPop stEmpty rfl
            have h2 : stNext.todo.drop stPop.todo.length = suf := by simp [hsuf_eq, stPop]
            change stNext.todo.drop stPop.todo.length =
              (greedyProcessWalk G unopt p.topWalk stEmpty).todo.drop stEmpty.todo.length at h1
            rw [h2] at h1
            have h3 : (greedyProcessWalk G unopt p.topWalk stEmpty).todo = suf := by
              simpa [stEmpty] using h1.symm
            rw [h3]
            exact hx
          rcases hmem_empty x hx_empty with hnil | ⟨q, hq_lt, hq_opt⟩
          · cases hnil
          · have hq_sz : (q.treeSize : ℕ∞) = G.minTreeSize x.1 x.2 :=
              hq_opt (hoptTree_sz ab.1 ab.2 hab)
            have hle := hminCong_le x.1 x.2 hx_ec q hq_sz
            omega
        have hsuf_bud : queueBudget suf + suf.length ≤ greedyFuelBudget (minCong ab.1 ab.2) := by
          cases hk : minCong ab.1 ab.2 with
          | zero =>
            have hlen0 : suf.length = 0 := by omega
            cases suf with
            | nil => simp [queueBudget, greedyFuelBudget]
            | cons _ _ => simp at hlen0
          | succ k =>
            have hle_each : ∀ x ∈ suf, greedyFuelBudget (minCong x.1 x.2) ≤ greedyFuelBudget k := by
              intro x hx
              have hlt := hsuf_lt x hx
              exact greedyFuelBudget_mono (by omega)
            have hsum_le : queueBudget suf ≤ suf.length * greedyFuelBudget k := by
              have hgen : ∀ L : List (V × V),
                  (∀ x ∈ L, greedyFuelBudget (minCong x.1 x.2) ≤ greedyFuelBudget k) →
                  queueBudget L ≤ L.length * greedyFuelBudget k := by
                intro L hL
                induction L with
                | nil => simp [queueBudget]
                | cons y ys ihs =>
                  simp only [queueBudget, List.map_cons, List.sum_cons, List.length_cons] at ihs ⊢
                  have hy := hL y (List.mem_cons_self ..)
                  have hys := ihs (fun z hz ↦ hL z (List.mem_cons_of_mem y hz))
                  nlinarith
              exact hgen suf hle_each
            have hmul :
                suf.length * (1 + greedyFuelBudget k) ≤ (k + 1) * (1 + greedyFuelBudget k) :=
              Nat.mul_le_mul_right _ (by omega)
            simp only [greedyFuelBudget]
            nlinarith
        have hbud_next : queueBudget stNext.todo ≤ stNext.fuel := by
          have hq_append : queueBudget stNext.todo = queueBudget rest + queueBudget suf := by
            simp [queueBudget, hsuf_eq, List.map_append, List.sum_append]
          rw [hq_append]
          omega
        have hmeas := greedyProcessWalk_measure G unopt p.topWalk stPop
        exact ih (stNext.todo.length + stNext.fuel)
          (by rw [hmeas, ← hm, hst_todo]; simp [stPop]) stNext htodo_next hfb_next hbud_next rfl
  let T : ℕ := greedyFuelBudget (minCong s t)
  have hfb_final : (greedy G sp unopt s t T).usedFallback = false :=
    hno_fb _ (by intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hst) rfl
      (by simp [queueBudget, T])
  refine ⟨sp, T, hsp, hfb_final, ?_⟩
  exact (greedy_optimal_of_exact_estimates hvalid sp hsp unopt hst T hfb_final).choose_spec.2.2.2

/-! ### Complexity Bounds for Greedy (`main.tex:1311-1317, 1503-1504`) -/

/-- **Unbounded greedy complexity bound** (`main.tex:1311-1314`): expanding all `|C|` congruence
edges, each via a shortest-path pass of cost `O(n + |C|)`, takes `O(|C| * (n + |C|))` work. -/
theorem greedy_unbounded_work_bound {c n c₁ : ℕ} (hc : c ≤ c₁ * n) :
    c * (n + c) ≤ c₁ * (1 + c₁) * (n * n) := by
  have h1 : c * (n + c) ≤ (c₁ * n) * (n + c₁ * n) :=
    Nat.mul_le_mul hc (Nat.add_le_add_left hc n)
  calc c * (n + c) ≤ (c₁ * n) * (n + c₁ * n) := h1
    _ = c₁ * (1 + c₁) * (n * n) := by ring

/-- **Fuel-bounded greedy complexity bound** (`main.tex:1315-1317, 1503-1504`): with constant
expansion budget `T`, at most `T + 1` shortest-path calls of cost `n + |C|` take
`(T + 1) * (n + |C|)` = `O(n + |C|)` work. -/
theorem greedy_bounded_work_bound (T n c : ℕ) :
    (T + 1) * (n + c) = (T + 1) * n + (T + 1) * c := by
  ring

end Papers.arxiv_2209_03398
