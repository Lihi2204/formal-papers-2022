module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Y. Chen, "An Improved A* Search
   Algorithm for Road Networks Using New Heuristic Estimation", arXiv:2208.00312,
   https://arxiv.org/abs/2208.00312. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Weight
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-!
# Shortest-Path Graphs, Heuristics, and the `k`-Step Look-Ahead Function

Core definitions for `arXiv:2208.00312` ("An Improved A* Search Algorithm for Road Networks
Using New Heuristic Estimation", Kevin Y. Chen), covering Section 4.1 (Notation and Definitions,
`main.tex:151-160`), Section 4.3 heuristic predicates (`main.tex:234`), and Section 4.4 cut
function and `k`-step look-ahead heuristic (`main.tex:238-244`).

## Main definitions

* `WeightedDigraph`: directed, undirected, or mixed graph with nonnegative real edge costs.
* `WeightedDigraph.optDist`: single-pair shortest-path distance in `ℝ≥0∞`.
* `WeightedDigraph.IsShortestPath`: optimality predicate for a path from `s` to `t`.
* `IsMetricLowerBound`, `IsExactMetric`, `euclideanHeuristic`: metric / Euclidean networks.
* `IsAdmissible`, `IsConsistent`: admissible and consistent (monotone) heuristics.
* `WeightedDigraph.cutPath`: the path-cutting function `C(P, t)` stopping at the target `t`.
* `WeightedDigraph.literalLookAhead`: the exact-length `k`-step look-ahead formula
  (`main.tex:242`).
* `WeightedDigraph.lookAhead`: the target-terminating `k`-step look-ahead heuristic matching
  Algorithm 3 (`main.tex:242-288`).

## Main results

* `WeightedDigraph.exists_acyclic_subpath`: every path contains an acyclic subpath of no
  greater cost and length.
* `WeightedDigraph.optDist_eq_iInf_acyclic`: shortest-path distance equals the infimum over
  acyclic paths.
* `WeightedDigraph.exists_shortest_acyclic_path`: finite graphs attain every finite
  shortest-path distance along an acyclic path.
-/

open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2208_00312

/-- A weighted directed (or undirected/mixed, via symmetric edge weights) graph on vertex set `V`
with nonnegative edge costs `c(x, y) ∈ ℝ≥0` (`main.tex:155`). An undirected edge `{x, y}` of cost
`c` is represented by `weight x y = some c` and `weight y x = some c`. -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- `weight u v = some c` denotes an edge `e_{u,v}` of nonnegative cost `c`; `none` denotes the
  absence of an edge from `u` to `v`. -/
  weight : V → V → Option ℝ≥0

namespace WeightedDigraph

variable {V : Type*}

/-- The underlying unweighted directed graph of `G` (`main.tex:155`). -/
@[expose]
def toDigraph (G : WeightedDigraph V) : Digraph V where
  Adj u v := (G.weight u v).isSome

/-- `G` is undirected when every directed edge `(u, v)` has the same weight in reverse
(`main.tex:155`). -/
@[expose]
def IsUndirected (G : WeightedDigraph V) : Prop :=
  ∀ u v, G.weight u v = G.weight v u

/-- The extended nonnegative cost of a single step from `u` to `v`, equal to `⊤` when no edge
exists. -/
@[expose]
def edgeCost (G : WeightedDigraph V) (u v : V) : ℝ≥0∞ :=
  match G.weight u v with
  | none => ⊤
  | some c => (c : ℝ≥0∞)

/-- When edge `(u, v)` has weight `c`, `edgeCost u v` equals `(c : ℝ≥0∞)`. -/
theorem edgeCost_of_some (G : WeightedDigraph V) {u v : V} {c : ℝ≥0}
    (h : G.weight u v = some c) : G.edgeCost u v = (c : ℝ≥0∞) := by
  simp only [edgeCost, h]

/-- When there is no edge `(u, v)`, `edgeCost u v` equals `⊤`. -/
theorem edgeCost_of_none (G : WeightedDigraph V) {u v : V}
    (h : G.weight u v = none) : G.edgeCost u v = ⊤ := by
  simp only [edgeCost, h]

/-- Vertex wrapper equipping a `WeightedDigraph V` with its canonical `Quiver` structure so that
`Quiver.Path` models valid directed paths in `G` (`main.tex:157`). -/
@[ext]
structure Vertex (G : WeightedDigraph V) where
  /-- The underlying vertex in `V`. -/
  val : V

instance instDecidableEqVertex [DecidableEq V] (G : WeightedDigraph V) :
    DecidableEq G.Vertex :=
  fun a b => decidable_of_iff (a.val = b.val)
    ⟨Vertex.ext, congrArg Vertex.val⟩

instance instFiniteVertex [Finite V] (G : WeightedDigraph V) : Finite G.Vertex :=
  Finite.of_injective Vertex.val (fun _ _ h => Vertex.ext h)

/-- Canonical quiver on `G.Vertex`: an arrow from `u` to `v` is an edge weight `c` witnessing
`G.weight u.val v.val = some c`. -/
instance instQuiver (G : WeightedDigraph V) : Quiver G.Vertex where
  Hom u v := { c : ℝ≥0 // G.weight u.val v.val = some c }

instance instSubsingletonHom (G : WeightedDigraph V) (u v : G.Vertex) :
    Subsingleton (u ⟶ v) where
  allEq a b := Subtype.ext (Option.some.inj (a.2.symm.trans b.2))

/-- The nonnegative cost `c(x, y)` of an edge arrow in `G`, cast to `ℝ≥0∞`. -/
@[expose]
def arrowWeight (G : WeightedDigraph V) {u v : G.Vertex} (e : u ⟶ v) : ℝ≥0∞ :=
  (e.1 : ℝ≥0∞)

/-- The weight of a constructed edge arrow `⟨c, h⟩` equals `(c : ℝ≥0∞)`. -/
@[simp]
theorem arrowWeight_mk (G : WeightedDigraph V) {u v : G.Vertex} (c : ℝ≥0)
    (h : G.weight u.val v.val = some c) :
    G.arrowWeight (⟨c, h⟩ : u ⟶ v) = (c : ℝ≥0∞) := rfl

/-- The total cost `∑ c(n_i, n_{i+1})` of a valid path `p` in `G` (`main.tex:159`). -/
@[expose]
def pathCost (G : WeightedDigraph V) {u v : G.Vertex} (p : Quiver.Path u v) : ℝ≥0∞ :=
  p.addWeight G.arrowWeight

@[simp]
theorem pathCost_nil (G : WeightedDigraph V) (u : G.Vertex) :
    G.pathCost (Quiver.Path.nil : Quiver.Path u u) = 0 :=
  Quiver.Path.addWeight_nil G.arrowWeight u

@[simp]
theorem pathCost_cons (G : WeightedDigraph V) {a b c : G.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    G.pathCost (p.cons e) = G.pathCost p + G.arrowWeight e :=
  Quiver.Path.addWeight_cons G.arrowWeight p e

/-- Adding an edge `e` to a path increases its cost by the underlying label `(e.1 : ℝ≥0∞)`. -/
theorem pathCost_cons_coe (G : WeightedDigraph V) {a b c : G.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    G.pathCost (p.cons e) = G.pathCost p + (e.1 : ℝ≥0∞) :=
  pathCost_cons G p e

@[simp]
theorem pathCost_comp (G : WeightedDigraph V) {a b c : G.Vertex}
    (p : Quiver.Path a b) (q : Quiver.Path b c) :
    G.pathCost (p.comp q) = G.pathCost p + G.pathCost q :=
  Quiver.Path.addWeight_comp G.arrowWeight p q

@[simp]
theorem pathCost_toPath (G : WeightedDigraph V) {a b : G.Vertex} (e : a ⟶ b) :
    G.pathCost e.toPath = (e.1 : ℝ≥0∞) := by
  simp [Quiver.Hom.toPath, arrowWeight]

/-- Every path has finite total cost in `ℝ≥0∞`. -/
theorem pathCost_ne_top (G : WeightedDigraph V) {a b : G.Vertex}
    (p : Quiver.Path a b) : G.pathCost p ≠ ⊤ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [pathCost_cons]
    exact ENNReal.add_ne_top.mpr ⟨ih, ENNReal.coe_ne_top⟩

/-- A path is acyclic if it visits no vertex more than once (`main.tex:157`). -/
@[expose]
def IsAcyclic (G : WeightedDigraph V) {u v : G.Vertex} (p : Quiver.Path u v) : Prop :=
  p.vertices.Nodup

/-- Single-pair shortest-path distance `d(s, t)` in `G`: the infimum of costs of all valid paths
from `s` to `t`, and `⊤` when `t` is unreachable from `s` (`main.tex:155, 159`). -/
noncomputable def optDist (G : WeightedDigraph V) (s t : V) : ℝ≥0∞ :=
  ⨅ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, G.pathCost p

/-- A path from `s` to `t` solves the single-pair shortest-path problem if its total cost equals
`G.optDist s t` (`main.tex:159`). -/
@[expose]
def IsShortestPath (G : WeightedDigraph V) {s t : V}
    (p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩) : Prop :=
  G.pathCost p = G.optDist s t

/-- The shortest-path distance from any vertex to itself is `0`. -/
@[simp]
theorem optDist_self (G : WeightedDigraph V) (s : V) : G.optDist s s = 0 :=
  le_antisymm (iInf_le_of_le Quiver.Path.nil (by simp)) zero_le

/-- The shortest-path distance bounds the cost of every valid path between its endpoints. -/
theorem optDist_le_pathCost (G : WeightedDigraph V) {s t : V}
    (p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩) : G.optDist s t ≤ G.pathCost p :=
  iInf_le _ p

/-- A lower bound on the cost of every valid path from `s` to `t` bounds `optDist s t`. -/
theorem le_optDist (G : WeightedDigraph V) {s t : V} {a : ℝ≥0∞}
    (h : ∀ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, a ≤ G.pathCost p) :
    a ≤ G.optDist s t :=
  le_iInf h

/-- Lower-bound characterization of `optDist s t`. -/
theorem le_optDist_iff (G : WeightedDigraph V) {s t : V} {a : ℝ≥0∞} :
    a ≤ G.optDist s t ↔ ∀ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩, a ≤ G.pathCost p :=
  le_iInf_iff

/-- Triangle inequality for shortest-path distances. -/
theorem optDist_triangle (G : WeightedDigraph V) (s u t : V) :
    G.optDist s t ≤ G.optDist s u + G.optDist u t := by
  unfold optDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun q => ?_
  exact (G.optDist_le_pathCost (p.comp q)).trans_eq (G.pathCost_comp p q)

/-- Extending a shortest path by a single edge `(u, v)` bounds `optDist s v`. -/
theorem optDist_le_edge (G : WeightedDigraph V) {s u v : V} {c : ℝ≥0}
    (he : G.weight u v = some c) : G.optDist s v ≤ G.optDist s u + (c : ℝ≥0∞) := by
  let e : (⟨u⟩ : G.Vertex) ⟶ ⟨v⟩ := ⟨c, he⟩
  have huv : G.optDist u v ≤ (c : ℝ≥0∞) := by
    simpa [pathCost_toPath] using G.optDist_le_pathCost e.toPath
  exact (G.optDist_triangle s u v).trans (add_le_add_right huv _)

/-- Prepending a single edge `(u, v)` bounds `optDist u t`. -/
theorem optDist_le_edge_left (G : WeightedDigraph V) {u v t : V} {c : ℝ≥0}
    (he : G.weight u v = some c) : G.optDist u t ≤ (c : ℝ≥0∞) + G.optDist v t := by
  let e : (⟨u⟩ : G.Vertex) ⟶ ⟨v⟩ := ⟨c, he⟩
  have huv : G.optDist u v ≤ (c : ℝ≥0∞) := by
    simpa [pathCost_toPath] using G.optDist_le_pathCost e.toPath
  exact (G.optDist_triangle u v t).trans (add_le_add_left huv _)

/-- In a `WeightedDigraph`, a path is uniquely determined by its list of vertices. -/
theorem path_eq_of_vertices_eq (G : WeightedDigraph V) {a b : G.Vertex}
    {p q : Quiver.Path a b} (h : p.vertices = q.vertices) : p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q' e =>
      have hlen := congrArg List.length h
      simp [Quiver.Path.vertices_length] at hlen
  | @cons x y p' e ih =>
    cases q with
    | nil =>
      have hlen := congrArg List.length h
      simp [Quiver.Path.vertices_length] at hlen
    | @cons x' _ q' e' =>
      rw [Quiver.Path.vertices_cons, Quiver.Path.vertices_cons] at h
      simp only [List.concat_eq_append, List.append_cancel_right_eq] at h
      have hlast : x = x' := by
        have hx := Quiver.Path.vertices_getLast p'
        have hx' := Quiver.Path.vertices_getLast q'
        rw [← hx, ← hx']
        exact List.getLast_congr p'.vertices_ne_nil q'.vertices_ne_nil h
      subst hlast
      have hpq := ih h
      subst hpq
      rw [Subsingleton.elim e e']

/-- Every valid path contains an acyclic subpath with the same endpoints, no greater cost, no
greater length, and vertices drawn from the original path. -/
theorem exists_acyclic_subpath (G : WeightedDigraph V) {a b : G.Vertex}
    (p : Quiver.Path a b) :
    ∃ q : Quiver.Path a b,
      q.vertices.Nodup ∧
      G.pathCost q ≤ G.pathCost p ∧
      q.length ≤ p.length ∧
      ∀ x ∈ q.vertices, x ∈ p.vertices := by
  classical
  suffices ∀ n : ℕ, ∀ {u v : G.Vertex} (p : Quiver.Path u v), p.length ≤ n →
      ∃ q : Quiver.Path u v,
        q.vertices.Nodup ∧
        G.pathCost q ≤ G.pathCost p ∧
        q.length ≤ p.length ∧
        ∀ x ∈ q.vertices, x ∈ p.vertices by
    exact this p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro u v p hp
    have h0 : p.length = 0 := Nat.eq_zero_of_le_zero hp
    obtain rfl := Quiver.Path.eq_of_length_zero p h0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p h0
    exact ⟨.nil, by simp [Quiver.Path.vertices_nil], le_rfl, le_rfl, fun _ hx => hx⟩
  | succ n ih =>
    intro u v p hp
    cases p with
    | nil =>
      exact ⟨.nil, by simp [Quiver.Path.vertices_nil], le_rfl, le_rfl, fun _ hx => hx⟩
    | @cons w _ p' e =>
      have hp'len : p'.length ≤ n := Nat.le_of_succ_le_succ hp
      obtain ⟨q', hq'nodup, hq'cost, hq'len, hq'mem⟩ := ih p' hp'len
      by_cases hv : v ∈ q'.vertices
      · obtain ⟨r₁, r₂, hcomp⟩ := Quiver.Path.exists_eq_comp_of_mem_vertices q' hv
        have hr₁_nodup : r₁.vertices.Nodup := by
          rw [hcomp, Quiver.Path.vertices_comp] at hq'nodup
          have hsub : r₁.vertices = r₁.vertices.dropLast ++ [v] :=
            (Quiver.Path.dropLast_append_end_eq r₁).symm
          have hv_mem : v ∈ r₂.vertices := Quiver.Path.start_mem_vertices r₂
          rw [hsub, List.nodup_append]
          refine ⟨(List.nodup_append.mp hq'nodup).1, List.nodup_singleton v, ?_⟩
          intro x hx y hy
          rw [List.mem_singleton] at hy
          rw [hy]
          exact (List.nodup_append.mp hq'nodup).2.2 x hx v hv_mem
        have hr₁_cost : G.pathCost r₁ ≤ G.pathCost (p'.cons e) := by
          calc
            G.pathCost r₁ ≤ G.pathCost r₁ + G.pathCost r₂ := le_self_add
            _ = G.pathCost q' := by rw [← G.pathCost_comp, ← hcomp]
            _ ≤ G.pathCost p' := hq'cost
            _ ≤ G.pathCost p' + G.arrowWeight e := le_self_add
            _ = G.pathCost (p'.cons e) := (G.pathCost_cons p' e).symm
        have hr₁_len : r₁.length ≤ (p'.cons e).length := by
          have h1 : r₁.length ≤ q'.length := by
            rw [hcomp, Quiver.Path.length_comp]
            exact Nat.le_add_right _ _
          exact h1.trans (hq'len.trans (Nat.le_succ _))
        have hr₁_mem : ∀ x ∈ r₁.vertices, x ∈ (p'.cons e).vertices := by
          intro x hx
          rw [Quiver.Path.mem_vertices_cons]
          left
          apply hq'mem
          rw [hcomp, Quiver.Path.vertices_comp, List.mem_append]
          have hx' : x ∈ r₁.vertices.dropLast ++ [v] := by
            rwa [Quiver.Path.dropLast_append_end_eq]
          rcases List.mem_append.mp hx' with hx1 | hx2
          · exact Or.inl hx1
          · rw [List.mem_singleton] at hx2
            subst hx2
            exact Or.inr (Quiver.Path.start_mem_vertices r₂)
        exact ⟨r₁, hr₁_nodup, hr₁_cost, hr₁_len, hr₁_mem⟩
      · refine ⟨q'.cons e, ?_, ?_, ?_, ?_⟩
        · rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
          refine ⟨hq'nodup, List.nodup_singleton v, ?_⟩
          intro x hx y hy
          rw [List.mem_singleton] at hy
          subst hy
          exact fun hxv => hv (hxv ▸ hx)
        · rw [pathCost_cons, pathCost_cons]
          exact add_le_add_left hq'cost _
        · exact Nat.succ_le_succ hq'len
        · intro x hx
          rw [Quiver.Path.mem_vertices_cons] at hx ⊢
          rcases hx with hx | rfl
          · exact Or.inl (hq'mem x hx)
          · exact Or.inr rfl

/-- The shortest-path distance equals the infimum over acyclic paths (`main.tex:157, 159`). -/
theorem optDist_eq_iInf_acyclic (G : WeightedDigraph V) (s t : V) :
    G.optDist s t = ⨅ (p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩) (_ : p.vertices.Nodup),
      G.pathCost p := by
  apply le_antisymm
  · exact le_iInf fun p => le_iInf fun _ => G.optDist_le_pathCost p
  · unfold optDist
    refine le_iInf fun p => ?_
    obtain ⟨q, hq_nodup, hq_cost, _, _⟩ := G.exists_acyclic_subpath p
    exact (iInf₂_le q hq_nodup).trans hq_cost

/-- On a finite vertex set, every acyclic path has length strictly less than `Fintype.card V`. -/
theorem acyclic_length_lt_card [Fintype V] (G : WeightedDigraph V) {a b : G.Vertex}
    {p : Quiver.Path a b} (hp : p.vertices.Nodup) : p.length < Fintype.card V := by
  have hnodup : (p.vertices.map Vertex.val).Nodup :=
    hp.map (fun _ _ h => Vertex.ext h)
  have hle : (p.vertices.map Vertex.val).length ≤ Fintype.card V :=
    hnodup.length_le_card
  rw [List.length_map, Quiver.Path.vertices_length] at hle
  exact Nat.lt_of_succ_le hle

/-- The subtype of acyclic paths between two vertices in a finite weighted digraph is finite. -/
theorem finite_acyclic_paths [Finite V] (G : WeightedDigraph V) (a b : G.Vertex) :
    Finite { p : Quiver.Path a b // p.vertices.Nodup } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let f : { p : Quiver.Path a b // p.vertices.Nodup } →
      (Fin (Fintype.card V + 1) → Option V) :=
    fun p i => (p.1.vertices[i.1]?).map Vertex.val
  refine Finite.of_injective f ?_
  intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ h
  apply Subtype.ext
  apply G.path_eq_of_vertices_eq
  apply List.ext_getElem?
  intro i
  have hlen₁ : p₁.vertices.length ≤ Fintype.card V := by
    rw [Quiver.Path.vertices_length]
    exact G.acyclic_length_lt_card hp₁
  have hlen₂ : p₂.vertices.length ≤ Fintype.card V := by
    rw [Quiver.Path.vertices_length]
    exact G.acyclic_length_lt_card hp₂
  by_cases hi : i < Fintype.card V + 1
  · have hfi := congrFun h ⟨i, hi⟩
    change (p₁.vertices[i]?).map Vertex.val = (p₂.vertices[i]?).map Vertex.val at hfi
    cases h₁ : p₁.vertices[i]? <;> cases h₂ : p₂.vertices[i]? <;>
      simp only [h₁, h₂, Option.map_none, Option.map_some] at hfi
    · rfl
    · exact absurd hfi (by simp)
    · exact absurd hfi (by simp)
    · exact congrArg some (Vertex.ext (Option.some.inj hfi))
  · have hi₁ : p₁.vertices.length ≤ i := le_trans hlen₁ (by omega)
    have hi₂ : p₂.vertices.length ≤ i := le_trans hlen₂ (by omega)
    rw [List.getElem?_eq_none hi₁, List.getElem?_eq_none hi₂]

/-- On a finite graph, whenever `t` is reachable from `s` (`G.optDist s t ≠ ⊤`), the shortest-path
distance is attained by an acyclic shortest path (`main.tex:159`). -/
theorem exists_shortest_acyclic_path [Finite V] (G : WeightedDigraph V) {s t : V}
    (hfin : G.optDist s t ≠ ⊤) :
    ∃ p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩,
      p.vertices.Nodup ∧ G.IsShortestPath p := by
  classical
  have : Finite { p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩ // p.vertices.Nodup } :=
    G.finite_acyclic_paths ⟨s⟩ ⟨t⟩
  have : Fintype { p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩ // p.vertices.Nodup } :=
    Fintype.ofFinite _
  have hne : Nonempty { p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩ // p.vertices.Nodup } := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have htop : G.optDist s t = ⊤ := by
      rw [G.optDist_eq_iInf_acyclic]
      refine le_antisymm le_top (le_iInf fun p => le_iInf fun hp => ?_)
      exact (hemp.false ⟨p, hp⟩).elim
    exact hfin htop
  obtain ⟨⟨p, hp⟩, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun q : { p : Quiver.Path (⟨s⟩ : G.Vertex) ⟨t⟩ // p.vertices.Nodup } => G.pathCost q.1)
    Finset.univ_nonempty
  refine ⟨p, hp, le_antisymm ?_ (G.optDist_le_pathCost p)⟩
  rw [G.optDist_eq_iInf_acyclic]
  refine le_iInf fun q => le_iInf fun hq => ?_
  exact hmin ⟨q, hq⟩ (Finset.mem_univ _)

/-! ### Metric / Euclidean Networks and Heuristics (Sections 4.1 & 4.3) -/

/-- A weighted digraph embedded in a metric space `E` via `pos : V → E` satisfies the metric
lower-bound condition when every edge cost is at least the straight-line distance between its
endpoints (`main.tex:155, 234, 298`). -/
@[expose]
def IsMetricLowerBound {E : Type*} [PseudoMetricSpace E]
    (G : WeightedDigraph V) (pos : V → E) : Prop :=
  ∀ u v c, G.weight u v = some c → ENNReal.ofReal (dist (pos u) (pos v)) ≤ (c : ℝ≥0∞)

/-- A weighted digraph embedded in `E` is an exact metric (straight-line Euclidean) network when
every edge weight equals the exact distance between its endpoints. -/
@[expose]
def IsExactMetric {E : Type*} [PseudoMetricSpace E]
    (G : WeightedDigraph V) (pos : V → E) : Prop :=
  ∀ u v c, G.weight u v = some c → (c : ℝ≥0∞) = ENNReal.ofReal (dist (pos u) (pos v))

/-- Every exact metric network satisfies the metric lower-bound condition. -/
theorem IsExactMetric.isMetricLowerBound {E : Type*} [PseudoMetricSpace E]
    {G : WeightedDigraph V} {pos : V → E} (h : G.IsExactMetric pos) :
    G.IsMetricLowerBound pos :=
  fun u v c huc => (h u v c huc).ge

/-- Direct Euclidean (or metric) distance heuristic `n ↦ dist(pos n, pos t)`
(`main.tex:155, 234`). -/
@[expose]
noncomputable def euclideanHeuristic {E : Type*} [PseudoMetricSpace E]
    (pos : V → E) (t n : V) : ℝ≥0∞ :=
  ENNReal.ofReal (dist (pos n) (pos t))

@[simp]
theorem euclideanHeuristic_self {E : Type*} [PseudoMetricSpace E]
    (pos : V → E) (t : V) : euclideanHeuristic pos t t = 0 := by
  simp [euclideanHeuristic]

/-- If the metric distance from `pos n` to `pos t` equals a nonnegative value `d`, then
`euclideanHeuristic pos t n = (d : ℝ≥0∞)`. -/
theorem euclideanHeuristic_eq_of_dist_eq {E : Type*} [PseudoMetricSpace E]
    (pos : V → E) {t n : V} {d : ℝ≥0} (h : dist (pos n) (pos t) = (d : ℝ)) :
    euclideanHeuristic pos t n = (d : ℝ≥0∞) := by
  simp [euclideanHeuristic, h]

/-- Triangle inequality for the metric heuristic `euclideanHeuristic`. -/
theorem euclideanHeuristic_triangle {E : Type*} [PseudoMetricSpace E]
    (pos : V → E) (u v t : V) :
    euclideanHeuristic pos t u ≤
      ENNReal.ofReal (dist (pos u) (pos v)) + euclideanHeuristic pos t v := by
  simpa [euclideanHeuristic, ENNReal.ofReal_add dist_nonneg dist_nonneg] using
    ENNReal.ofReal_le_ofReal (dist_triangle (pos u) (pos v) (pos t))

/-- A heuristic `h` is *admissible* for target `t` if it never overestimates the true shortest-path
cost from any node `n` to `t` (`main.tex:234`). -/
@[expose]
def IsAdmissible (G : WeightedDigraph V) (t : V) (h : V → ℝ≥0∞) : Prop :=
  ∀ n, h n ≤ G.optDist n t

/-- A heuristic `h` is *consistent* (or *monotone*) for target `t` if `h t = 0` and
`h u ≤ c(u, v) + h v` for every edge `(u, v)` in `G` (`main.tex:234`). -/
@[expose]
def IsConsistent (G : WeightedDigraph V) (t : V) (h : V → ℝ≥0∞) : Prop :=
  h t = 0 ∧ ∀ u v c, G.weight u v = some c → h u ≤ (c : ℝ≥0∞) + h v

/-! ### Cut Function `C(P, t)` and `k`-Step Look-Ahead Heuristic (Section 4.4) -/

/-- A path avoids `X` on all its vertices (`main.tex:240`). -/
@[expose]
def AvoidsAll (G : WeightedDigraph V) (X : Set V) {u v : G.Vertex}
    (p : Quiver.Path u v) : Prop :=
  ∀ w ∈ p.vertices, w.val ∉ X

/-- A path avoids `X` on all vertices strictly after its starting vertex, matching Algorithm 3's
unvisited check on successors `n₁, n₂, ...` (`main.tex:269, 276`). -/
@[expose]
def AvoidsTail (G : WeightedDigraph V) (X : Set V) {u v : G.Vertex}
    (p : Quiver.Path u v) : Prop :=
  ∀ w ∈ p.vertices.tail, w.val ∉ X

/-- When the starting vertex is not in `X`, `AvoidsAll X p` and `AvoidsTail X p` coincide. -/
theorem avoidsAll_iff_avoidsTail (G : WeightedDigraph V) {X : Set V} {u v : G.Vertex}
    {p : Quiver.Path u v} (hu : u.val ∉ X) :
    G.AvoidsAll X p ↔ G.AvoidsTail X p := by
  constructor
  · intro h w hw
    exact h w (List.mem_of_mem_tail hw)
  · intro h w hw
    cases hv : p.vertices with
    | nil => exact (p.vertices_ne_nil hv).elim
    | cons hd tl =>
      have hhd : hd = u := by
        have hhead := Quiver.Path.vertices_head? p
        rw [hv] at hhead
        exact Option.some.inj hhead
      rw [hv, List.mem_cons] at hw
      rcases hw with rfl | htl
      · exact hhd ▸ hu
      · exact h w (by rw [hv]; exact htl)

@[simp]
theorem avoidsTail_nil (G : WeightedDigraph V) (X : Set V) (u : G.Vertex) :
    G.AvoidsTail X (Quiver.Path.nil : Quiver.Path u u) := by
  simp [AvoidsTail, Quiver.Path.vertices_nil]

/-- Characterization of `AvoidsTail X` on an extended path `p.cons e`. -/
theorem avoidsTail_cons_iff (G : WeightedDigraph V) {X : Set V} {a b c : G.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) :
    G.AvoidsTail X (p.cons e) ↔ G.AvoidsTail X p ∧ c.val ∉ X := by
  unfold AvoidsTail
  rw [Quiver.Path.vertices_cons, List.concat_eq_append]
  cases hv : p.vertices with
  | nil => exact (p.vertices_ne_nil hv).elim
  | cons hd tl =>
    simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun w hw => h w (Or.inl hw), h c (Or.inr rfl)⟩
    · rintro ⟨h₁, h₂⟩ w (hw | rfl)
      · exact h₁ w hw
      · exact h₂

/-- The cut function `C(P, t)` (`main.tex:240`): returns the prefix of `P` up to the first
occurrence of `t` if `P` visits `t`, and returns `P` unchanged otherwise. -/
noncomputable def cutPath (G : WeightedDigraph V) (t : G.Vertex) :
    ∀ {a b : G.Vertex}, Quiver.Path a b → Σ u : G.Vertex, Quiver.Path a u
  | a, _, .nil => ⟨a, .nil⟩
  | _, c, .cons p e =>
    let _ := Classical.propDecidable (t ∈ p.vertices)
    if t ∈ p.vertices then G.cutPath t p else ⟨c, p.cons e⟩

/-- Cutting the empty path leaves it unchanged. -/
@[simp]
theorem cutPath_nil (G : WeightedDigraph V) (t a : G.Vertex) :
    G.cutPath t (Quiver.Path.nil : Quiver.Path a a) = ⟨a, .nil⟩ := by
  simp only [cutPath]

/-- Once `t` has already been visited on `p`, cutting `p.cons e` drops `e`. -/
theorem cutPath_cons_of_mem (G : WeightedDigraph V) {t a b c : G.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) (ht : t ∈ p.vertices) :
    G.cutPath t (p.cons e) = G.cutPath t p := by
  simp only [cutPath, ht, ↓reduceIte]

/-- If `t` has not been visited on `p`, cutting `p.cons e` retains `p.cons e`. -/
theorem cutPath_cons_of_notMem (G : WeightedDigraph V) {t a b c : G.Vertex}
    (p : Quiver.Path a b) (e : b ⟶ c) (ht : t ∉ p.vertices) :
    G.cutPath t (p.cons e) = ⟨c, p.cons e⟩ := by
  simp only [cutPath, ht, ↓reduceIte]

/-- If `P` does not pass through `t`, then `C(P, t) = P` (`main.tex:240`). -/
theorem cutPath_eq_self_of_notMem (G : WeightedDigraph V) {t a b : G.Vertex}
    (p : Quiver.Path a b) (ht : t ∉ p.vertices) :
    G.cutPath t p = ⟨b, p⟩ := by
  cases p with
  | nil => simp only [cutPath_nil]
  | cons p' e =>
    have ht' : t ∉ p'.vertices := fun h =>
      ht (Quiver.Path.mem_vertices_cons p' e |>.mpr (Or.inl h))
    exact G.cutPath_cons_of_notMem p' e ht'

/-- The endpoint of `C(P, t)` is `t` if and only if `t` lies on `P` (`main.tex:240`). -/
theorem cutPath_fst_eq_target_iff (G : WeightedDigraph V) {t a b : G.Vertex}
    (p : Quiver.Path a b) :
    (G.cutPath t p).1 = t ↔ t ∈ p.vertices := by
  induction p with
  | nil =>
    simp [Quiver.Path.vertices_nil, eq_comm]
  | cons p' e ih =>
    by_cases ht : t ∈ p'.vertices
    · rw [G.cutPath_cons_of_mem p' e ht, ih]
      simp [ht]
    · rw [G.cutPath_cons_of_notMem p' e ht]
      simp [ht, eq_comm]

/-- `C(P, t)` is a prefix of `P`. -/
theorem cutPath_exists_suffix (G : WeightedDigraph V) {t a b : G.Vertex}
    (p : Quiver.Path a b) :
    ∃ r : Quiver.Path (G.cutPath t p).1 b, p = (G.cutPath t p).2.comp r := by
  induction p with
  | nil =>
    rw [G.cutPath_nil]
    exact ⟨.nil, rfl⟩
  | cons p' e ih =>
    by_cases ht : t ∈ p'.vertices
    · obtain ⟨r, hr⟩ := ih
      rw [G.cutPath_cons_of_mem p' e ht]
      exact ⟨r.cons e, by rw [Quiver.Path.comp_cons, ← hr]⟩
    · rw [G.cutPath_cons_of_notMem p' e ht]
      exact ⟨.nil, rfl⟩

/-- Cutting preserves acyclicity. -/
theorem cutPath_nodup (G : WeightedDigraph V) {t a b : G.Vertex}
    {p : Quiver.Path a b} (hp : p.vertices.Nodup) :
    (G.cutPath t p).2.vertices.Nodup := by
  induction p with
  | nil =>
    rw [G.cutPath_nil]
    exact hp
  | cons p' e ih =>
    by_cases ht : t ∈ p'.vertices
    · rw [G.cutPath_cons_of_mem p' e ht]
      apply ih
      rw [Quiver.Path.vertices_cons, List.concat_eq_append] at hp
      exact (List.nodup_append.mp hp).1
    · rw [G.cutPath_cons_of_notMem p' e ht]
      exact hp

/-- Cutting never increases path length. -/
theorem cutPath_length_le (G : WeightedDigraph V) {t a b : G.Vertex}
    (p : Quiver.Path a b) : (G.cutPath t p).2.length ≤ p.length := by
  obtain ⟨r, hr⟩ := G.cutPath_exists_suffix (t := t) p
  conv_rhs => rw [hr, Quiver.Path.length_comp]
  exact Nat.le_add_right _ _

/-- Cutting never increases path cost. -/
theorem cutPath_pathCost_le (G : WeightedDigraph V) {t a b : G.Vertex}
    (p : Quiver.Path a b) : G.pathCost (G.cutPath t p).2 ≤ G.pathCost p := by
  obtain ⟨r, hr⟩ := G.cutPath_exists_suffix (t := t) p
  conv_rhs => rw [hr, G.pathCost_comp]
  exact le_self_add

/-- An acyclic path ending at `t` is unchanged by `cutPath t`. -/
theorem cutPath_eq_self_of_nodup_end (G : WeightedDigraph V) {a t : G.Vertex}
    {p : Quiver.Path a t} (hp : p.vertices.Nodup) :
    G.cutPath t p = ⟨t, p⟩ := by
  cases p with
  | nil => exact G.cutPath_nil a a
  | cons p' e =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append] at hp
    have ht : t ∉ p'.vertices := fun hmem =>
      hp.2.2 t hmem t (List.mem_singleton.mpr rfl) rfl
    exact G.cutPath_cons_of_notMem p' e ht

/-- Cutting preserves `AvoidsTail X`. -/
theorem cutPath_avoidsTail (G : WeightedDigraph V) {X : Set V} {t a b : G.Vertex}
    {p : Quiver.Path a b} (hp : G.AvoidsTail X p) :
    G.AvoidsTail X (G.cutPath t p).2 := by
  induction p with
  | nil =>
    rw [G.cutPath_nil]
    exact hp
  | cons p' e ih =>
    by_cases ht : t ∈ p'.vertices
    · rw [G.cutPath_cons_of_mem p' e ht]
      exact ih (G.avoidsTail_cons_iff p' e |>.mp hp).1
    · rw [G.cutPath_cons_of_notMem p' e ht]
      exact hp

/-- The literal `k`-step look-ahead formula from Section 4.4 (`main.tex:240-242`):
`h(n) = min_{P ∈ S_{G,X,n,k}} [cost(C(P, t)) + h₀(end(C(P, t)))]`, where `S_{G,X,n,k}` consists
of acyclic paths of exact length `k` from `n` avoiding `X`. -/
noncomputable def literalLookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    (X : Set V) (k : ℕ) (t n : V) : ℝ≥0∞ :=
  ⨅ (v : G.Vertex) (p : Quiver.Path (⟨n⟩ : G.Vertex) v)
    (_ : p.vertices.Nodup ∧ p.length = k ∧ G.AvoidsAll X p),
    G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val

/-- Upper bound for `literalLookAhead` from any qualifying length-`k` acyclic path. -/
theorem literalLookAhead_le (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {k : ℕ} {t n : V} {v : G.Vertex} (p : Quiver.Path (⟨n⟩ : G.Vertex) v)
    (hnodup : p.vertices.Nodup) (hlen : p.length = k) (hav : G.AvoidsAll X p) :
    G.literalLookAhead h₀ X k t n ≤
      G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val :=
  iInf_le_of_le v (iInf_le_of_le p (iInf_le_of_le ⟨hnodup, hlen, hav⟩ le_rfl))

/-- Lower bound for `literalLookAhead` from a uniform lower bound over all qualifying paths. -/
theorem le_literalLookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {k : ℕ} {t n : V} {a : ℝ≥0∞}
    (h : ∀ (v : G.Vertex) (p : Quiver.Path (⟨n⟩ : G.Vertex) v),
      p.vertices.Nodup → p.length = k → G.AvoidsAll X p →
      a ≤ G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val) :
    a ≤ G.literalLookAhead h₀ X k t n :=
  le_iInf fun v => le_iInf fun p => le_iInf fun hp => h v p hp.1 hp.2.1 hp.2.2

/-- The target-terminating `k`-step look-ahead heuristic matching Algorithm 3 and remarks (1)–(2)
of Section 4.4 (`main.tex:242-288`): minimizes `cost(C(P, t)) + h₀(end(C(P, t)))` over acyclic
paths `P` from `n` avoiding `X` on successor vertices that either have length `k` or terminate at
`t` within at most `k` steps. -/
noncomputable def lookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    (X : Set V) (k : ℕ) (t n : V) : ℝ≥0∞ :=
  ⨅ (v : G.Vertex) (p : Quiver.Path (⟨n⟩ : G.Vertex) v)
    (_ : p.vertices.Nodup ∧ G.AvoidsTail X p ∧ (p.length = k ∨ (p.length ≤ k ∧ v.val = t))),
    G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val

/-- Upper bound for `lookAhead` from any qualifying look-ahead path. -/
theorem lookAhead_le (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {k : ℕ} {t n : V} {v : G.Vertex} (p : Quiver.Path (⟨n⟩ : G.Vertex) v)
    (hnodup : p.vertices.Nodup) (hav : G.AvoidsTail X p)
    (hterm : p.length = k ∨ (p.length ≤ k ∧ v.val = t)) :
    G.lookAhead h₀ X k t n ≤
      G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val :=
  iInf_le_of_le v (iInf_le_of_le p (iInf_le_of_le ⟨hnodup, hav, hterm⟩ le_rfl))

/-- Lower bound for `lookAhead` from a uniform lower bound over all qualifying look-ahead paths. -/
theorem le_lookAhead (G : WeightedDigraph V) (h₀ : V → ℝ≥0∞)
    {X : Set V} {k : ℕ} {t n : V} {a : ℝ≥0∞}
    (h : ∀ (v : G.Vertex) (p : Quiver.Path (⟨n⟩ : G.Vertex) v),
      p.vertices.Nodup → G.AvoidsTail X p →
      (p.length = k ∨ (p.length ≤ k ∧ v.val = t)) →
      a ≤ G.pathCost (G.cutPath ⟨t⟩ p).2 + h₀ (G.cutPath ⟨t⟩ p).1.val) :
    a ≤ G.lookAhead h₀ X k t n :=
  le_iInf fun v => le_iInf fun p => le_iInf fun hp => h v p hp.1 hp.2.1 hp.2.2

end WeightedDigraph

end Papers.arxiv_2208_00312
