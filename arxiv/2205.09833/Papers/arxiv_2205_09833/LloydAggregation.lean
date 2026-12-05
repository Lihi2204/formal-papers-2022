module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Taghibakhshi, Nicolas Nytko,
Tareq Zaman, Scott MacLachlan, Luke Olson, Matthew West, "Learning Interface Conditions
in Domain Decomposition Solvers", arXiv:2205.09833 (v1), https://arxiv.org/abs/2205.09833.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_09833.OptimizedSchwarz

/-!
# Modified Bellman-Ford Nearest-Center Search and Lloyd Subdomain Aggregation

Formalization of the modified Bellman-Ford nearest-center search, weighted shortest-path
correctness and bounded-radius finite termination, Lloyd subdomain aggregation, and linear
graph-based operation counts from Appendix E of Taghibakhshi et al., *Learning Interface
Conditions in Domain Decomposition Solvers* (`arXiv:2205.09833v1`), under standard Lean axioms.

## Main declarations

- **Modified Bellman-Ford search**: `NearestCenterLabels`, `bellmanFordInit`,
  `bellmanFordRelaxEdge`, `bellmanFordSweep`, `bellmanFordFinished`,
  `bellmanFordRelaxEdge_dist_le`, `bellmanFordRelaxEdge_dist_target_le`,
  `bellmanFordSweep_dist_le`, `bellmanFordSweep_eq_self_of_finished`,
  `bellmanFordSweep_iterate_center_mem`, `bellmanFordSweep_dist_center_eq_zero`.
- **Shortest-path correctness & bounded-radius termination**: `WeightedEdgeWalk`,
  `WeightedEdgeWalk.weight_eq_hops_of_unitWeight`, `bellmanFordSweep_dist_le_add_of_mem`,
  `bellmanFordSweep_iterate_dist_anti`, `bellmanFordSweep_iterate_dist_le_of_walk`,
  `exists_walk_of_bellmanFordSweep_iterate_dist_eq`, `bellmanFordFinished_of_bounded_radius`,
  `bellmanFordSweep_iterate_eq_self_of_bounded_radius`,
  `bellmanFordSweep_iterate_eq_of_ge_of_bounded_radius`,
  `bellmanFordSweep_iterate_dist_le_of_bounded_radius`,
  `bellmanFordSweep_iterate_dist_eq_sInf_of_bounded_radius`,
  `bellmanFordFinished_unitWeight_of_bounded_radius`.
- **Lloyd subdomain aggregation**: `lloydCluster`, `isNonOverlappingPartition_lloydCluster`,
  `lloydBorderNodes`, `lloydClusterCentroids`,
  `exists_mem_lloydClusterCentroids_of_cluster_nonempty`, `lloydAggregationStep`,
  `lloydAggregation`, `isNonOverlappingPartition_lloydAggregation`.
- **Graph-based operation counts**: `bellmanFordRelaxOps`, `lloydAggregationOps`,
  `bellmanFordRelaxOps_le_of_edge_bound`, `lloydAggregationOps_le_of_edge_bound`.

## Source correspondence

- `paper-oras-neurips.tex` (`arXiv:2205.09833v1`):
  - Appendix E, Algorithm 1, lines 661–687:
    `NearestCenterLabels`, `bellmanFordInit`, `bellmanFordRelaxEdge`, `bellmanFordSweep`,
    `bellmanFordFinished`, `bellmanFordSweep_eq_self_of_finished`.
  - Appendix E, lines 661, 689, 711: `WeightedEdgeWalk`,
    `bellmanFordSweep_iterate_dist_le_of_walk`,
    `exists_walk_of_bellmanFordSweep_iterate_dist_eq`,
    `bellmanFordFinished_of_bounded_radius`,
    `bellmanFordSweep_iterate_dist_eq_sInf_of_bounded_radius`,
    `bellmanFordFinished_unitWeight_of_bounded_radius`.
  - Appendix E, Algorithm 2, lines 661, 689–708: `lloydCluster`,
    `isNonOverlappingPartition_lloydCluster`, `lloydBorderNodes`, `lloydClusterCentroids`
    (formalizing the prose definition on line 661 of a centroid as a node farthest from the
    border set with tie-breaking; Algorithm 2 line 704 contains a strict-`>` typographical
    slip `g_i > g_j \forall n_i = n_j` which would make the centroid set empty whenever
    `j = i` is included), `lloydAggregationStep`, `lloydAggregation`.
  - Appendix E, Time Complexity paragraph, line 711: `bellmanFordRelaxOps`,
    `lloydAggregationOps`, `bellmanFordRelaxOps_le_of_edge_bound`,
    `lloydAggregationOps_le_of_edge_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_09833

/-! ### 1. Modified Bellman-Ford Nearest-Center Search -/

section ModifiedBellmanFord

/-- Nearest-center distance and center assignment on a vertex type `V`, storing for each vertex
`v : V` its current shortest-path distance `dist v : WithTop ℕ` (`⊤` representing `∞`) and its
assigned nearest cluster center `center v : Option V` (`none` representing unassigned `-1`). -/
@[ext]
structure NearestCenterLabels (V : Type*) where
  /-- Current graph distance `g_v` from vertex `v` to its assigned center (`⊤` for `∞`). -/
  dist : V → WithTop ℕ
  /-- Current nearest center `n_v` assigned to vertex `v` (`none` for unassigned `-1`). -/
  center : V → Option V

/-- Initialization of `NearestCenterLabels` for a set of initial center nodes `Vc : Finset V`:
centers `c ∈ Vc` receive distance `0` and center `some c`, while non-centers `i ∉ Vc` receive
distance `⊤` and center `none`. -/
def bellmanFordInit {V : Type*} [DecidableEq V] (Vc : Finset V) : NearestCenterLabels V where
  dist i := if i ∈ Vc then 0 else ⊤
  center i := if i ∈ Vc then some i else none

/-- Definitional expansion of `bellmanFordInit`. -/
theorem bellmanFordInit_def {V : Type*} [DecidableEq V] (Vc : Finset V) :
    bellmanFordInit Vc =
      { dist := fun i ↦ if i ∈ Vc then 0 else ⊤
        center := fun i ↦ if i ∈ Vc then some i else none } := by rfl

/-- Initial distance formula in `bellmanFordInit`. -/
@[simp, grind =]
theorem bellmanFordInit_dist {V : Type*} [DecidableEq V] (Vc : Finset V) (i : V) :
    (bellmanFordInit Vc).dist i = if i ∈ Vc then 0 else ⊤ := by rfl

/-- Initial center assignment formula in `bellmanFordInit`. -/
@[simp, grind =]
theorem bellmanFordInit_center {V : Type*} [DecidableEq V] (Vc : Finset V) (i : V) :
    (bellmanFordInit Vc).center i = if i ∈ Vc then some i else none := by rfl

/-- Every initial center `c ∈ Vc` has initial distance `0` in `bellmanFordInit`. -/
theorem bellmanFordInit_dist_center_eq_zero {V : Type*} [DecidableEq V] (Vc : Finset V)
    {c : V} (hc : c ∈ Vc) : (bellmanFordInit Vc).dist c = 0 := by
  simp [hc]

/-- Every non-center `i ∉ Vc` has initial distance `⊤` in `bellmanFordInit`. -/
theorem bellmanFordInit_dist_of_notMem {V : Type*} [DecidableEq V] (Vc : Finset V)
    {i : V} (hi : i ∉ Vc) : (bellmanFordInit Vc).dist i = ⊤ := by
  simp [hi]

/-- Every initial center `c ∈ Vc` is assigned to `some c` in `bellmanFordInit`. -/
theorem bellmanFordInit_center_of_mem {V : Type*} [DecidableEq V] (Vc : Finset V)
    {c : V} (hc : c ∈ Vc) : (bellmanFordInit Vc).center c = some c := by
  simp [hc]

/-- Every non-center `i ∉ Vc` is assigned `none` in `bellmanFordInit`. -/
theorem bellmanFordInit_center_of_notMem {V : Type*} [DecidableEq V] (Vc : Finset V)
    {i : V} (hi : i ∉ Vc) : (bellmanFordInit Vc).center i = none := by
  simp [hi]

/-- In `bellmanFordInit Vc`, every assigned center belongs to `Vc`. -/
theorem bellmanFordInit_center_mem {V : Type*} [DecidableEq V] (Vc : Finset V) (v c : V)
    (hv : (bellmanFordInit Vc).center v = some c) : c ∈ Vc := by
  rw [bellmanFordInit_center] at hv
  split_ifs at hv with hmem
  cases hv
  exact hmem

/-- Single directed edge relaxation on `(i, j)` with edge weight `w i j`: if
`s.dist i + (w i j : WithTop ℕ) < s.dist j`, updates `dist j` to `s.dist i + (w i j : WithTop ℕ)`
and `center j` to `s.center i`, leaving all other vertices unchanged. -/
def bellmanFordRelaxEdge {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) : NearestCenterLabels V :=
  if s.dist i + (w i j : WithTop ℕ) < s.dist j then
    { dist := Function.update s.dist j (s.dist i + (w i j : WithTop ℕ))
      center := Function.update s.center j (s.center i) }
  else s

/-- Definitional expansion of `bellmanFordRelaxEdge`. -/
theorem bellmanFordRelaxEdge_def {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) :
    bellmanFordRelaxEdge w i j s =
      if s.dist i + (w i j : WithTop ℕ) < s.dist j then
        { dist := Function.update s.dist j (s.dist i + (w i j : WithTop ℕ))
          center := Function.update s.center j (s.center i) }
      else s := by rfl

/-- Relaxing a single edge is monotonically non-increasing on all vertex distances. -/
theorem bellmanFordRelaxEdge_dist_le {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) (v : V) :
    (bellmanFordRelaxEdge w i j s).dist v ≤ s.dist v := by
  rw [bellmanFordRelaxEdge_def]
  split_ifs with h
  · by_cases hv : v = j
    · subst hv
      simp [h.le]
    · simp [hv]
  · exact le_rfl

/-- After relaxing edge `(i, j)`, the target vertex distance satisfies the edge inequality
`(bellmanFordRelaxEdge w i j s).dist j ≤ s.dist i + w i j`. -/
theorem bellmanFordRelaxEdge_dist_target_le {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) :
    (bellmanFordRelaxEdge w i j s).dist j ≤ s.dist i + (w i j : WithTop ℕ) := by
  rw [bellmanFordRelaxEdge_def]
  split_ifs with h
  · simp
  · exact le_of_not_gt h

/-- If edge `(i, j)` already satisfies the triangle inequality `s.dist j ≤ s.dist i + w i j`,
relaxing `(i, j)` leaves the nearest-center labels unchanged. -/
theorem bellmanFordRelaxEdge_eq_self_of_le {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) (h : s.dist j ≤ s.dist i + (w i j : WithTop ℕ)) :
    bellmanFordRelaxEdge w i j s = s := by
  rw [bellmanFordRelaxEdge_def, ite_eq_right_iff.mpr (fun hlt ↦ (not_lt_of_ge h hlt).elim)]

/-- Relaxing an edge preserves the invariant that every assigned center belongs to `Vc`. -/
theorem bellmanFordRelaxEdge_center_mem {V : Type*} [DecidableEq V] (w : V → V → ℕ) (i j : V)
    (s : NearestCenterLabels V) {Vc : Finset V}
    (h : ∀ v c, s.center v = some c → c ∈ Vc) (v c : V)
    (hv : (bellmanFordRelaxEdge w i j s).center v = some c) : c ∈ Vc := by
  rw [bellmanFordRelaxEdge_def] at hv
  split_ifs at hv with hlt
  · by_cases hvj : v = j
    · subst hvj
      simp only [Function.update_self] at hv
      exact h i c hv
    · simp only [Function.update_of_ne hvj] at hv
      exact h v c hv
  · exact h v c hv

/-- One full relaxation pass of the modified Bellman-Ford algorithm over an ordered list of edges
`edges : List (V × V)` with edge weights `w : V → V → ℕ`. -/
def bellmanFordSweep {V : Type*} [DecidableEq V] (edges : List (V × V)) (w : V → V → ℕ)
    (s : NearestCenterLabels V) : NearestCenterLabels V :=
  edges.foldl (fun st e ↦ bellmanFordRelaxEdge w e.1 e.2 st) s

/-- Definitional expansion of `bellmanFordSweep`. -/
theorem bellmanFordSweep_def {V : Type*} [DecidableEq V] (edges : List (V × V)) (w : V → V → ℕ)
    (s : NearestCenterLabels V) :
    bellmanFordSweep edges w s =
      edges.foldl (fun st e ↦ bellmanFordRelaxEdge w e.1 e.2 st) s := by rfl

/-- Sweeping over the empty edge list leaves the nearest-center labels unchanged. -/
@[simp, grind =]
theorem bellmanFordSweep_nil {V : Type*} [DecidableEq V] (w : V → V → ℕ)
    (s : NearestCenterLabels V) : bellmanFordSweep [] w s = s := by rfl

/-- Sweeping over `e :: edges` relaxes `e` first and then sweeps over `edges`. -/
@[simp, grind =]
theorem bellmanFordSweep_cons {V : Type*} [DecidableEq V] (e : V × V) (edges : List (V × V))
    (w : V → V → ℕ) (s : NearestCenterLabels V) :
    bellmanFordSweep (e :: edges) w s =
      bellmanFordSweep edges w (bellmanFordRelaxEdge w e.1 e.2 s) := by rfl

/-- A full Bellman-Ford sweep is monotonically non-increasing on all vertex distances. -/
theorem bellmanFordSweep_dist_le {V : Type*} [DecidableEq V] (edges : List (V × V))
    (w : V → V → ℕ) (s : NearestCenterLabels V) (v : V) :
    (bellmanFordSweep edges w s).dist v ≤ s.dist v := by
  induction edges generalizing s with
  | nil => exact le_rfl
  | cons e edges ih =>
    rw [bellmanFordSweep_cons]
    exact (ih (bellmanFordRelaxEdge w e.1 e.2 s)).trans
      (bellmanFordRelaxEdge_dist_le w e.1 e.2 s v)

/-- A full Bellman-Ford sweep preserves the invariant that every assigned center belongs to `Vc`. -/
theorem bellmanFordSweep_center_mem {V : Type*} [DecidableEq V] (edges : List (V × V))
    (w : V → V → ℕ) (s : NearestCenterLabels V) {Vc : Finset V}
    (h : ∀ v c, s.center v = some c → c ∈ Vc) (v c : V)
    (hv : (bellmanFordSweep edges w s).center v = some c) : c ∈ Vc := by
  induction edges generalizing s with
  | nil => exact h v c hv
  | cons e edges ih =>
    rw [bellmanFordSweep_cons] at hv
    exact ih (bellmanFordRelaxEdge w e.1 e.2 s)
      (bellmanFordRelaxEdge_center_mem w e.1 e.2 s h) hv

/-- After any number `K` of Bellman-Ford sweeps starting from `bellmanFordInit Vc`, every
assigned center belongs to `Vc`. -/
theorem bellmanFordSweep_iterate_center_mem {V : Type*} [DecidableEq V] (edges : List (V × V))
    (w : V → V → ℕ) (Vc : Finset V) (K : ℕ) (v c : V)
    (hv : ((bellmanFordSweep edges w)^[K] (bellmanFordInit Vc)).center v = some c) :
    c ∈ Vc := by
  induction K generalizing v c with
  | zero => exact bellmanFordInit_center_mem Vc v c hv
  | succ K ih =>
    rw [Function.iterate_succ_apply'] at hv
    exact bellmanFordSweep_center_mem edges w
      ((bellmanFordSweep edges w)^[K] (bellmanFordInit Vc)) ih v c hv

/-- Every initial center `c ∈ Vc` retains distance `0` after any number `K` of Bellman-Ford sweeps
from `bellmanFordInit Vc`. -/
@[simp, grind =]
theorem bellmanFordSweep_dist_center_eq_zero {V : Type*} [DecidableEq V] (edges : List (V × V))
    (w : V → V → ℕ) (Vc : Finset V) (K : ℕ) {c : V} (hc : c ∈ Vc) :
    ((bellmanFordSweep edges w)^[K] (bellmanFordInit Vc)).dist c = 0 := by
  induction K with
  | zero => exact bellmanFordInit_dist_center_eq_zero Vc hc
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    have hle := bellmanFordSweep_dist_le edges w
      ((bellmanFordSweep edges w)^[K] (bellmanFordInit Vc)) c
    rw [ih] at hle
    exact nonpos_iff_eq_zero.mp hle

/-- Termination predicate for the modified Bellman-Ford loop: no edge `(i, j) ∈ edges` admits a
strictly shorter path `s.dist i + w i j < s.dist j`. -/
def bellmanFordFinished {V : Type*} (edges : List (V × V)) (w : V → V → ℕ)
    (s : NearestCenterLabels V) : Prop :=
  ∀ e ∈ edges, s.dist e.2 ≤ s.dist e.1 + (w e.1 e.2 : WithTop ℕ)

/-- Definitional expansion of `bellmanFordFinished`. -/
theorem bellmanFordFinished_def {V : Type*} (edges : List (V × V)) (w : V → V → ℕ)
    (s : NearestCenterLabels V) :
    bellmanFordFinished edges w s ↔
      ∀ e ∈ edges, s.dist e.2 ≤ s.dist e.1 + (w e.1 e.2 : WithTop ℕ) := Iff.rfl

/-- Unfolding equivalence for `bellmanFordFinished`. -/
@[simp, grind =]
theorem bellmanFordFinished_iff {V : Type*} (edges : List (V × V)) (w : V → V → ℕ)
    (s : NearestCenterLabels V) :
    bellmanFordFinished edges w s ↔
      ∀ e ∈ edges, s.dist e.2 ≤ s.dist e.1 + (w e.1 e.2 : WithTop ℕ) := Iff.rfl

/-- When `bellmanFordFinished edges w s` holds, a full sweep `bellmanFordSweep` is an exact fixed
point (`bellmanFordSweep edges w s = s`), certifying termination of the modified Bellman-Ford
loop. -/
theorem bellmanFordSweep_eq_self_of_finished {V : Type*} [DecidableEq V] (edges : List (V × V))
    (w : V → V → ℕ) (s : NearestCenterLabels V) (h : bellmanFordFinished edges w s) :
    bellmanFordSweep edges w s = s := by
  induction edges generalizing s with
  | nil => rfl
  | cons e edges ih =>
    rw [bellmanFordSweep_cons,
      bellmanFordRelaxEdge_eq_self_of_le w e.1 e.2 s (h e List.mem_cons_self)]
    exact ih s (fun e' he' ↦ h e' (List.mem_cons_of_mem e he'))

end ModifiedBellmanFord

/-! ### 2. Shortest-Path Correctness and Bounded-Radius Finite Termination -/

section ShortestPathTermination

/-- Directed weighted edge walk in `edges` with edge weights `w : V → V → ℕ`, tracking the start
vertex `u`, end vertex `v`, number of edge hops `hops`, and accumulated weight `weight`. -/
inductive WeightedEdgeWalk {V : Type*} (edges : List (V × V)) (w : V → V → ℕ) :
    V → V → ℕ → ℕ → Prop
  | nil (v : V) : WeightedEdgeWalk edges w v v 0 0
  | snoc {u v t : V} {hops weight : ℕ} :
      WeightedEdgeWalk edges w u v hops weight → (v, t) ∈ edges →
      WeightedEdgeWalk edges w u t (hops + 1) (weight + w v t)

/-- For unit edge weights `w = fun _ _ ↦ 1`, the weight of any `WeightedEdgeWalk` equals its hop
count. -/
theorem WeightedEdgeWalk.weight_eq_hops_of_unitWeight {V : Type*} {edges : List (V × V)}
    {u v : V} {hops weight : ℕ}
    (hw : WeightedEdgeWalk edges (fun _ _ ↦ 1) u v hops weight) : weight = hops := by
  induction hw with
  | nil => rfl
  | snoc _ _ ih => omega

/-- After a full Bellman-Ford sweep over `edges`, every edge `(i, j) ∈ edges` satisfies the
one-step relaxation bound `(bellmanFordSweep edges w s).dist j ≤ s.dist i + w i j`. -/
theorem bellmanFordSweep_dist_le_add_of_mem {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (s : NearestCenterLabels V)
    {i j : V} (hij : (i, j) ∈ edges) :
    (bellmanFordSweep edges w s).dist j ≤ s.dist i + (w i j : WithTop ℕ) := by
  induction edges generalizing s with
  | nil => cases hij
  | cons e edges ih =>
    rw [bellmanFordSweep_cons]
    rcases List.mem_cons.mp hij with rfl | hmem
    · exact (bellmanFordSweep_dist_le edges w (bellmanFordRelaxEdge w i j s) j).trans
        (bellmanFordRelaxEdge_dist_target_le w i j s)
    · have h1 := ih (bellmanFordRelaxEdge w e.1 e.2 s) hmem
      have h2 := bellmanFordRelaxEdge_dist_le w e.1 e.2 s i
      exact h1.trans (add_le_add h2 le_rfl)

/-- Iterated Bellman-Ford sweeps are antitone in the sweep count on every vertex distance. -/
theorem bellmanFordSweep_iterate_dist_anti {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (s : NearestCenterLabels V) (v : V)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ((bellmanFordSweep edges w)^[k₂] s).dist v ≤
      ((bellmanFordSweep edges w)^[k₁] s).dist v := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact (bellmanFordSweep_dist_le edges w _ v).trans ih

/-- Shortest-path upper bound: if `c ∈ Vc` and there is a `WeightedEdgeWalk` from `c` to `v` of
`hops` edges and total weight `weight`, then after any `k ≥ hops` Bellman-Ford sweeps from
`bellmanFordInit Vc`, the distance label at `v` is at most `weight`. -/
theorem bellmanFordSweep_iterate_dist_le_of_walk {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) {c v : V}
    {hops weight k : ℕ} (hc : c ∈ Vc)
    (hw : WeightedEdgeWalk edges w c v hops weight) (hk : hops ≤ k) :
    ((bellmanFordSweep edges w)^[k] (bellmanFordInit Vc)).dist v ≤ (weight : WithTop ℕ) := by
  induction hw generalizing k with
  | nil =>
    rw [bellmanFordSweep_dist_center_eq_zero edges w Vc k hc]
    exact le_rfl
  | @snoc u t hops weight hw' hvt ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : hops ≤ m := Nat.le_of_succ_le_succ hk
    rw [Function.iterate_succ_apply']
    calc
      (bellmanFordSweep edges w
        ((bellmanFordSweep edges w)^[m] (bellmanFordInit Vc))).dist t
        ≤ ((bellmanFordSweep edges w)^[m] (bellmanFordInit Vc)).dist u +
            (w u t : WithTop ℕ) :=
          bellmanFordSweep_dist_le_add_of_mem edges w _ hvt
      _ ≤ (weight : WithTop ℕ) + (w u t : WithTop ℕ) := add_le_add (ih hm) le_rfl
      _ = ((weight + w u t : ℕ) : WithTop ℕ) := (WithTop.coe_add weight (w u t)).symm

private def WalkSoundInvariant {V : Type*} (edges : List (V × V)) (w : V → V → ℕ)
    (Vc : Finset V) (s : NearestCenterLabels V) : Prop :=
  ∀ v : V, ∀ d : ℕ, s.dist v = (d : WithTop ℕ) →
    ∃ c ∈ Vc, ∃ hops : ℕ, s.center v = some c ∧ WeightedEdgeWalk edges w c v hops d

private theorem walkSoundInvariant_init {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) :
    WalkSoundInvariant edges w Vc (bellmanFordInit Vc) := by
  intro v d hd
  rw [bellmanFordInit_dist] at hd
  split_ifs at hd with hv
  · have hd0 : d = 0 := by
      have : (0 : WithTop ℕ) = ((0 : ℕ) : WithTop ℕ) := rfl
      rw [this] at hd
      exact (WithTop.coe_eq_coe.mp hd).symm
    subst hd0
    exact ⟨v, hv, 0, bellmanFordInit_center_of_mem Vc hv, WeightedEdgeWalk.nil v⟩
  · exact (WithTop.top_ne_coe hd).elim

private theorem walkSoundInvariant_relaxEdge {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V)
    {i j : V} (hij : (i, j) ∈ edges) {s : NearestCenterLabels V}
    (hs : WalkSoundInvariant edges w Vc s) :
    WalkSoundInvariant edges w Vc (bellmanFordRelaxEdge w i j s) := by
  intro v d hd
  rw [bellmanFordRelaxEdge_def] at hd ⊢
  split_ifs at hd ⊢ with hlt
  · by_cases hvj : v = j
    · subst hvj
      simp only [Function.update_self] at hd ⊢
      cases hdi : s.dist i with
      | top =>
        rw [hdi, WithTop.top_add] at hd
        exact (WithTop.top_ne_coe hd).elim
      | coe di =>
        rw [hdi] at hd
        have hsum : di + w i v = d := by
          exact WithTop.coe_eq_coe.mp ((WithTop.coe_add di (w i v)).trans hd)
        obtain ⟨c, hc, hops, hcen, hw⟩ := hs i di hdi
        subst hsum
        exact ⟨c, hc, hops + 1, hcen, WeightedEdgeWalk.snoc hw hij⟩
    · simp only [Function.update_of_ne hvj] at hd ⊢
      exact hs v d hd
  · exact hs v d hd

private theorem walkSoundInvariant_sweep_sublist {V : Type*} [DecidableEq V]
    (edges es : List (V × V)) (w : V → V → ℕ) (Vc : Finset V)
    (hes : ∀ e ∈ es, e ∈ edges) {s : NearestCenterLabels V}
    (hs : WalkSoundInvariant edges w Vc s) :
    WalkSoundInvariant edges w Vc (bellmanFordSweep es w s) := by
  induction es generalizing s with
  | nil => exact hs
  | cons e es ih =>
    rw [bellmanFordSweep_cons]
    exact ih (fun e' he' ↦ hes e' (List.mem_cons_of_mem e he'))
      (walkSoundInvariant_relaxEdge edges w Vc (hes e List.mem_cons_self) hs)

/-- Walk soundness (lower bound): whenever the distance label of vertex `v` after `k` Bellman-Ford
sweeps from `bellmanFordInit Vc` is a finite natural number `d`, the assigned center `c` belongs
to `Vc` and is witnessed by a `WeightedEdgeWalk` from `c` to `v` of total weight `d`. -/
theorem exists_walk_of_bellmanFordSweep_iterate_dist_eq {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (k : ℕ) (v : V) (d : ℕ)
    (hd : ((bellmanFordSweep edges w)^[k] (bellmanFordInit Vc)).dist v = (d : WithTop ℕ)) :
    ∃ c ∈ Vc, ∃ hops : ℕ,
      ((bellmanFordSweep edges w)^[k] (bellmanFordInit Vc)).center v = some c ∧
      WeightedEdgeWalk edges w c v hops d := by
  have hinv :
      WalkSoundInvariant edges w Vc ((bellmanFordSweep edges w)^[k] (bellmanFordInit Vc)) := by
    clear hd
    induction k with
    | zero => exact walkSoundInvariant_init edges w Vc
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact walkSoundInvariant_sweep_sublist edges edges w Vc (fun _ h ↦ h) ih
  exact hinv v d hd

/-- Bounded-radius finite termination of modified Bellman-Ford: if every weighted walk from `Vc`
to any vertex `v` can be replaced by a walk from some `c' ∈ Vc` to `v` of at most `R` hops and
no greater weight, then `bellmanFordFinished` holds after `R` sweeps. -/
theorem bellmanFordFinished_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (R : ℕ)
    (hR : ∀ c ∈ Vc, ∀ v hops weight, WeightedEdgeWalk edges w c v hops weight →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, ∃ weight' ≤ weight,
        WeightedEdgeWalk edges w c' v hops' weight') :
    bellmanFordFinished edges w ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)) := by
  intro e he
  rcases e with ⟨i, j⟩
  cases hdi : ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)).dist i with
  | top =>
    simp
  | coe di =>
    obtain ⟨c, hc, hops, _, hw⟩ :=
      exists_walk_of_bellmanFordSweep_iterate_dist_eq edges w Vc R i di hdi
    obtain ⟨c', hc', hops', hhops', weight', hweight', hw'⟩ :=
      hR c hc j (hops + 1) (di + w i j) (WeightedEdgeWalk.snoc hw he)
    calc
      ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)).dist j
        ≤ (weight' : WithTop ℕ) :=
          bellmanFordSweep_iterate_dist_le_of_walk edges w Vc hc' hw' hhops'
      _ ≤ ((di + w i j : ℕ) : WithTop ℕ) := WithTop.coe_le_coe.mpr hweight'
      _ = (di : WithTop ℕ) + (w i j : WithTop ℕ) := WithTop.coe_add di (w i j)

/-- Under the bounded-radius walk hypothesis with radius `R`, a Bellman-Ford sweep leaves the
`R`-sweep state identically unchanged. -/
theorem bellmanFordSweep_iterate_eq_self_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (R : ℕ)
    (hR : ∀ c ∈ Vc, ∀ v hops weight, WeightedEdgeWalk edges w c v hops weight →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, ∃ weight' ≤ weight,
        WeightedEdgeWalk edges w c' v hops' weight') :
    bellmanFordSweep edges w ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)) =
      (bellmanFordSweep edges w)^[R] (bellmanFordInit Vc) :=
  bellmanFordSweep_eq_self_of_finished edges w _
    (bellmanFordFinished_of_bounded_radius edges w Vc R hR)

/-- Under the bounded-radius walk hypothesis with radius `R`, all sweep counts `k ≥ R` produce
the exact same nearest-center labels as `R` sweeps. -/
theorem bellmanFordSweep_iterate_eq_of_ge_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (R : ℕ)
    (hR : ∀ c ∈ Vc, ∀ v hops weight, WeightedEdgeWalk edges w c v hops weight →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, ∃ weight' ≤ weight,
        WeightedEdgeWalk edges w c' v hops' weight')
    {k : ℕ} (hk : R ≤ k) :
    (bellmanFordSweep edges w)^[k] (bellmanFordInit Vc) =
      (bellmanFordSweep edges w)^[R] (bellmanFordInit Vc) := by
  have hfix := bellmanFordSweep_iterate_eq_self_of_bounded_radius edges w Vc R hR
  induction hk with
  | refl => rfl
  | @step m _ ih =>
    rw [Function.iterate_succ_apply', ih, hfix]

/-- Under the bounded-radius walk hypothesis with radius `R`, the distance label at `v` after `R`
sweeps bounds the weight of every walk from `Vc` to `v` regardless of its hop count. -/
theorem bellmanFordSweep_iterate_dist_le_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (R : ℕ)
    (hR : ∀ c ∈ Vc, ∀ v hops weight, WeightedEdgeWalk edges w c v hops weight →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, ∃ weight' ≤ weight,
        WeightedEdgeWalk edges w c' v hops' weight')
    {c v : V} {hops weight : ℕ} (hc : c ∈ Vc)
    (hw : WeightedEdgeWalk edges w c v hops weight) :
    ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)).dist v ≤ (weight : WithTop ℕ) := by
  obtain ⟨c', hc', hops', hhops', weight', hweight', hw'⟩ := hR c hc v hops weight hw
  exact (bellmanFordSweep_iterate_dist_le_of_walk edges w Vc hc' hw' hhops').trans
    (WithTop.coe_le_coe.mpr hweight')

/-- Exact shortest-path characterization: under the bounded-radius walk hypothesis with radius
`R`, the distance label at every vertex `v` after `R` Bellman-Ford sweeps equals the infimum of
weights of all walks from `Vc` to `v` (and `⊤` if and only if `v` is unreachable from `Vc`). -/
theorem bellmanFordSweep_iterate_dist_eq_sInf_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) (R : ℕ)
    (hR : ∀ c ∈ Vc, ∀ v hops weight, WeightedEdgeWalk edges w c v hops weight →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, ∃ weight' ≤ weight,
        WeightedEdgeWalk edges w c' v hops' weight') (v : V) :
    ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)).dist v =
      sInf {d : WithTop ℕ |
        ∃ c ∈ Vc, ∃ hops weight, WeightedEdgeWalk edges w c v hops weight ∧
          d = (weight : WithTop ℕ)} := by
  apply le_antisymm
  · refine le_sInf fun d hd ↦ ?_
    rcases hd with ⟨c, hc, hops, weight, hw, rfl⟩
    exact bellmanFordSweep_iterate_dist_le_of_bounded_radius edges w Vc R hR hc hw
  · cases hdv : ((bellmanFordSweep edges w)^[R] (bellmanFordInit Vc)).dist v with
    | top => exact le_top
    | coe d =>
      obtain ⟨c, hc, hops, _, hw⟩ :=
        exists_walk_of_bellmanFordSweep_iterate_dist_eq edges w Vc R v d hdv
      exact sInf_le ⟨c, hc, hops, d, hw, rfl⟩

/-- Unweighted bounded-radius termination corollary: for unit edge weights `w = fun _ _ ↦ 1`, if
every vertex reachable from `Vc` is reachable within at most `R` hops from some center `c' ∈ Vc`,
then `bellmanFordFinished` holds after `R` sweeps. -/
theorem bellmanFordFinished_unitWeight_of_bounded_radius {V : Type*} [DecidableEq V]
    (edges : List (V × V)) (Vc : Finset V) (R : ℕ)
    (hR : ∀ v : V,
      (∃ c ∈ Vc, ∃ hops, WeightedEdgeWalk edges (fun _ _ ↦ 1) c v hops hops) →
      ∃ c' ∈ Vc, ∃ hops' ≤ R, WeightedEdgeWalk edges (fun _ _ ↦ 1) c' v hops' hops') :
    bellmanFordFinished edges (fun _ _ ↦ 1)
      ((bellmanFordSweep edges (fun _ _ ↦ 1))^[R] (bellmanFordInit Vc)) := by
  apply bellmanFordFinished_of_bounded_radius edges (fun _ _ ↦ 1) Vc R
  intro c hc v hops weight hw
  have hwh : weight = hops := hw.weight_eq_hops_of_unitWeight
  subst weight
  by_cases hle : hops ≤ R
  · exact ⟨c, hc, hops, hle, hops, le_rfl, hw⟩
  · obtain ⟨c', hc', hops', hhops', hw'⟩ := hR v ⟨c, hc, hops, hw⟩
    exact ⟨c', hc', hops', hhops', hops', by omega, hw'⟩

end ShortestPathTermination

/-! ### 3. Lloyd Subdomain Aggregation -/

section LloydAggregation

/-- Subdomain cluster `{v ∈ V | center v = c}` induced by a center assignment `center : V → S`. -/
def lloydCluster {V S : Type*} [Fintype V] [DecidableEq S] (center : V → S) (c : S) :
    Finset V :=
  Finset.univ.filter (fun v ↦ center v = c)

/-- Definitional expansion of `lloydCluster`. -/
theorem lloydCluster_def {V S : Type*} [Fintype V] [DecidableEq S] (center : V → S) (c : S) :
    lloydCluster center c = Finset.univ.filter (fun v ↦ center v = c) := by rfl

/-- Membership characterization for `lloydCluster`. -/
@[simp, grind =]
theorem mem_lloydCluster_iff {V S : Type*} [Fintype V] [DecidableEq S] (center : V → S)
    (c : S) (v : V) : v ∈ lloydCluster center c ↔ center v = c := by
  simp [lloydCluster_def]

/-- The clusters `lloydCluster center` induced by any center assignment `center : V → S` form a
non-overlapping partition of `V` in the sense of `IsNonOverlappingPartition`. -/
theorem isNonOverlappingPartition_lloydCluster {V S : Type*} [Fintype V] [DecidableEq V]
    [Fintype S] [DecidableEq S] (center : V → S) :
    IsNonOverlappingPartition (lloydCluster center) := by
  rw [isNonOverlappingPartition_iff]
  refine ⟨fun i j hij ↦ Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_, ?_⟩
  · rw [mem_lloydCluster_iff] at hvi hvj
    exact hij (hvi.symm.trans hvj)
  · ext v
    simp [lloydCluster_def]

/-- The border node set `B` in Lloyd aggregation: all vertices incident to at least one edge
`(i, j) ∈ edges` whose endpoints have distinct assigned centers `center i ≠ center j`. -/
def lloydBorderNodes {V : Type*} [Fintype V] [DecidableEq V] (edges : List (V × V))
    (center : V → Option V) : Finset V :=
  Finset.univ.filter (fun v ↦ ∃ e ∈ edges, center e.1 ≠ center e.2 ∧ (v = e.1 ∨ v = e.2))

/-- Definitional expansion of `lloydBorderNodes`. -/
theorem lloydBorderNodes_def {V : Type*} [Fintype V] [DecidableEq V] (edges : List (V × V))
    (center : V → Option V) :
    lloydBorderNodes edges center =
      Finset.univ.filter
        (fun v ↦ ∃ e ∈ edges, center e.1 ≠ center e.2 ∧ (v = e.1 ∨ v = e.2)) := by rfl

/-- Membership characterization for `lloydBorderNodes`. -/
@[simp, grind =]
theorem mem_lloydBorderNodes_iff {V : Type*} [Fintype V] [DecidableEq V] (edges : List (V × V))
    (center : V → Option V) (v : V) :
    v ∈ lloydBorderNodes edges center ↔
      ∃ e ∈ edges, center e.1 ≠ center e.2 ∧ (v = e.1 ∨ v = e.2) := by
  simp [lloydBorderNodes_def]

/-- If edge `e ∈ edges` connects nodes with distinct centers `center e.1 ≠ center e.2`, then its
first endpoint `e.1` belongs to `lloydBorderNodes edges center`. -/
theorem mem_lloydBorderNodes_fst {V : Type*} [Fintype V] [DecidableEq V] (edges : List (V × V))
    (center : V → Option V) {e : V × V} (he : e ∈ edges) (hne : center e.1 ≠ center e.2) :
    e.1 ∈ lloydBorderNodes edges center :=
  (mem_lloydBorderNodes_iff edges center e.1).mpr ⟨e, he, hne, Or.inl rfl⟩

/-- If edge `e ∈ edges` connects nodes with distinct centers `center e.1 ≠ center e.2`, then its
second endpoint `e.2` belongs to `lloydBorderNodes edges center`. -/
theorem mem_lloydBorderNodes_snd {V : Type*} [Fintype V] [DecidableEq V] (edges : List (V × V))
    (center : V → Option V) {e : V × V} (he : e ∈ edges) (hne : center e.1 ≠ center e.2) :
    e.2 ∈ lloydBorderNodes edges center :=
  (mem_lloydBorderNodes_iff edges center e.2).mpr ⟨e, he, hne, Or.inr rfl⟩

/-- The updated centroid set `V_c` in Lloyd aggregation: assigned nodes `i ∈ V` whose graph
distance `borderDist i` from the border set `B` is maximal among all nodes in the same cluster
(`center i = center j`), matching the farthest-from-boundary centroid definition (with tie-breaking
when multiple maximizers exist). -/
def lloydClusterCentroids {V : Type*} [Fintype V] [DecidableEq V]
    (borderDist : V → WithTop ℕ) (center : V → Option V) : Finset V :=
  Finset.univ.filter (fun i ↦
    center i ≠ none ∧ ∀ j : V, center i = center j → borderDist j ≤ borderDist i)

/-- Definitional expansion of `lloydClusterCentroids`. -/
theorem lloydClusterCentroids_def {V : Type*} [Fintype V] [DecidableEq V]
    (borderDist : V → WithTop ℕ) (center : V → Option V) :
    lloydClusterCentroids borderDist center =
      Finset.univ.filter (fun i ↦
        center i ≠ none ∧ ∀ j : V, center i = center j → borderDist j ≤ borderDist i) := by rfl

/-- Membership characterization for `lloydClusterCentroids`. -/
@[simp, grind =]
theorem mem_lloydClusterCentroids_iff {V : Type*} [Fintype V] [DecidableEq V]
    (borderDist : V → WithTop ℕ) (center : V → Option V) (i : V) :
    i ∈ lloydClusterCentroids borderDist center ↔
      center i ≠ none ∧ ∀ j : V, center i = center j → borderDist j ≤ borderDist i := by
  simp [lloydClusterCentroids_def]

/-- Every nonempty cluster `{j ∈ V | center j = some c}` contains at least one centroid in
`lloydClusterCentroids borderDist center`. -/
theorem exists_mem_lloydClusterCentroids_of_cluster_nonempty {V : Type*} [Fintype V]
    [DecidableEq V] (borderDist : V → WithTop ℕ) (center : V → Option V) (c : V)
    (hne : (Finset.univ.filter (fun j : V ↦ center j = some c)).Nonempty) :
    ∃ i ∈ lloydClusterCentroids borderDist center, center i = some c := by
  obtain ⟨i, hi_mem, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ.filter (fun j : V ↦ center j = some c)) borderDist hne
  have hic : center i = some c := (Finset.mem_filter.mp hi_mem).2
  refine ⟨i, (mem_lloydClusterCentroids_iff borderDist center i).mpr ⟨?_, ?_⟩, hic⟩
  · rw [hic]
    exact Option.some_ne_none c
  · intro j hij
    apply hi_max j
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ j, hij.symm.trans hic⟩

/-- One cycle of Lloyd aggregation: runs `numSweeps` modified Bellman-Ford sweeps from the current
center set `Vc`, identifies the inter-cluster border node set `B`, runs `numSweeps` modified
Bellman-Ford sweeps from `B` to compute border distances, and selects the new cluster centroids. -/
def lloydAggregationStep {V : Type*} [Fintype V] [DecidableEq V] (numSweeps : ℕ)
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) : Finset V :=
  let st₁ := (bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit Vc)
  let B := lloydBorderNodes edges st₁.center
  let st₂ := (bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit B)
  lloydClusterCentroids st₂.dist st₁.center

/-- Definitional expansion of `lloydAggregationStep`. -/
theorem lloydAggregationStep_def {V : Type*} [Fintype V] [DecidableEq V] (numSweeps : ℕ)
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) :
    lloydAggregationStep numSweeps edges w Vc =
      let st₁ := (bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit Vc)
      let B := lloydBorderNodes edges st₁.center
      let st₂ := (bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit B)
      lloydClusterCentroids st₂.dist st₁.center := by rfl

/-- Full `K`-cycle Lloyd aggregation algorithm: performs `K` iterations of `lloydAggregationStep`
starting from `Vc` and returns the final modified Bellman-Ford nearest-center assignment
`V → Option V`. -/
def lloydAggregation {V : Type*} [Fintype V] [DecidableEq V] (K numSweeps : ℕ)
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) : V → Option V :=
  let finalVc := (lloydAggregationStep numSweeps edges w)^[K] Vc
  ((bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit finalVc)).center

/-- Definitional expansion of `lloydAggregation`. -/
theorem lloydAggregation_def {V : Type*} [Fintype V] [DecidableEq V] (K numSweeps : ℕ)
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) :
    lloydAggregation K numSweeps edges w Vc =
      ((bellmanFordSweep edges w)^[numSweeps]
        (bellmanFordInit ((lloydAggregationStep numSweeps edges w)^[K] Vc))).center := by rfl

/-- At `K = 0` Lloyd cycles, `lloydAggregation` coincides with the nearest-center assignment
produced by `numSweeps` modified Bellman-Ford sweeps from `Vc`. -/
@[simp, grind =]
theorem lloydAggregation_zero {V : Type*} [Fintype V] [DecidableEq V] (numSweeps : ℕ)
    (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) :
    lloydAggregation 0 numSweeps edges w Vc =
      ((bellmanFordSweep edges w)^[numSweeps] (bellmanFordInit Vc)).center := by rfl

/-- The clusters produced by `lloydAggregation` form a non-overlapping partition of `V`. -/
theorem isNonOverlappingPartition_lloydAggregation {V : Type*} [Fintype V] [DecidableEq V]
    (K numSweeps : ℕ) (edges : List (V × V)) (w : V → V → ℕ) (Vc : Finset V) :
    IsNonOverlappingPartition (lloydCluster (lloydAggregation K numSweeps edges w Vc)) :=
  isNonOverlappingPartition_lloydCluster _

end LloydAggregation

/-! ### 4. Graph-Based Operation Counts for Modified Bellman-Ford and Lloyd Aggregation -/

section OperationCounts

/-- Exact number of edge-relaxation checks performed during `sweeps` full passes of modified
Bellman-Ford over `edges` (terminating after `R` effective sweeps plus one verification sweep uses
`R + 1` sweeps). -/
def bellmanFordRelaxOps {V : Type*} (edges : List (V × V)) (sweeps : ℕ) : ℕ :=
  sweeps * edges.length

/-- Definitional expansion of `bellmanFordRelaxOps`. -/
theorem bellmanFordRelaxOps_def {V : Type*} :
    (bellmanFordRelaxOps (V := V)) = fun edges sweeps ↦ sweeps * edges.length := by rfl

/-- Evaluation formula for `bellmanFordRelaxOps`. -/
@[simp, grind =]
theorem bellmanFordRelaxOps_apply {V : Type*} (edges : List (V × V)) (sweeps : ℕ) :
    bellmanFordRelaxOps edges sweeps = sweeps * edges.length := by rfl

/-- Graph-based operation count for `lloydCycles` cycles of Lloyd aggregation, where each cycle
executes two modified Bellman-Ford runs of `bfSweeps` sweeps each, one edge pass of length
`edges.length` to collect border nodes, and one vertex scan of size `Fintype.card V` to select
updated centroids. -/
def lloydAggregationOps {V : Type*} [Fintype V] (edges : List (V × V))
    (lloydCycles bfSweeps : ℕ) : ℕ :=
  lloydCycles * (2 * bellmanFordRelaxOps edges bfSweeps + edges.length + Fintype.card V)

/-- Definitional expansion of `lloydAggregationOps`. -/
theorem lloydAggregationOps_def {V : Type*} [Fintype V] :
    (lloydAggregationOps (V := V)) =
      fun edges lloydCycles bfSweeps ↦
        lloydCycles *
          (2 * bellmanFordRelaxOps edges bfSweeps + edges.length + Fintype.card V) := by rfl

/-- Evaluation formula for `lloydAggregationOps`. -/
@[simp, grind =]
theorem lloydAggregationOps_apply {V : Type*} [Fintype V] (edges : List (V × V))
    (lloydCycles bfSweeps : ℕ) :
    lloydAggregationOps edges lloydCycles bfSweeps =
      lloydCycles *
        (2 * bellmanFordRelaxOps edges bfSweeps + edges.length + Fintype.card V) := by rfl

/-- Linear vertex-count complexity bound for modified Bellman-Ford: when the edge count is
bounded by `dMax * Fintype.card V` (bounded vertex degree) and the number of sweeps is bounded by
`R + 1` (bounded radius plus one termination-verification pass), the total relaxation count is at
most `(R + 1) * dMax * Fintype.card V`. -/
theorem bellmanFordRelaxOps_le_of_edge_bound {V : Type*} [Fintype V]
    (edges : List (V × V)) {sweeps R dMax : ℕ}
    (hedge : edges.length ≤ dMax * Fintype.card V) (hsweeps : sweeps ≤ R + 1) :
    bellmanFordRelaxOps edges sweeps ≤ (R + 1) * dMax * Fintype.card V := by
  calc
    bellmanFordRelaxOps edges sweeps = sweeps * edges.length := rfl
    _ ≤ (R + 1) * (dMax * Fintype.card V) := Nat.mul_le_mul hsweeps hedge
    _ = (R + 1) * dMax * Fintype.card V := (Nat.mul_assoc (R + 1) dMax (Fintype.card V)).symm

/-- Linear vertex-count complexity bound for Lloyd aggregation: under bounded edge count
`edges.length ≤ dMax * Fintype.card V` and bounded Bellman-Ford sweep count `bfSweeps ≤ R + 1`,
`lloydCycles` cycles of Lloyd aggregation cost at most
`lloydCycles * (2 * (R + 1) * dMax + dMax + 1) * Fintype.card V` operations. -/
theorem lloydAggregationOps_le_of_edge_bound {V : Type*} [Fintype V]
    (edges : List (V × V)) {lloydCycles bfSweeps R dMax : ℕ}
    (hedge : edges.length ≤ dMax * Fintype.card V) (hsweeps : bfSweeps ≤ R + 1) :
    lloydAggregationOps edges lloydCycles bfSweeps ≤
      lloydCycles * (2 * (R + 1) * dMax + dMax + 1) * Fintype.card V := by
  have hbf : bellmanFordRelaxOps edges bfSweeps ≤ (R + 1) * dMax * Fintype.card V :=
    bellmanFordRelaxOps_le_of_edge_bound edges hedge hsweeps
  calc
    lloydAggregationOps edges lloydCycles bfSweeps
      = lloydCycles * (2 * bellmanFordRelaxOps edges bfSweeps + edges.length + Fintype.card V) :=
        rfl
    _ ≤ lloydCycles *
        (2 * ((R + 1) * dMax * Fintype.card V) + dMax * Fintype.card V + Fintype.card V) := by
          apply Nat.mul_le_mul_left
          exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 2 hbf) hedge) _
    _ = lloydCycles * (2 * (R + 1) * dMax + dMax + 1) * Fintype.card V := by
          ring

end OperationCounts

end Papers.arxiv_2205_09833
