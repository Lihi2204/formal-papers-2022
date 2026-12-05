module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee, "Utility
   Driven Job Selection Problem on Road Networks", arXiv:2207.07831,
   https://arxiv.org/abs/2207.07831. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.MergeSort.MergeSort
public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Order.Bounds.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Utility Driven Job Selection on Road Networks

This module formalizes the foundational definitions and properties from Section 2 and Section 3.2
of Mayank Singhal and Suman Banerjee, *Utility Driven Job Selection Problem on Road Networks*
(`arXiv:2207.07831`), together with the joint time/space cost monad and key-sorting utility used
to analyze Algorithms 1 and 2.

## Main definitions

- `Papers.arxiv_2207_07831.RoadNetwork`: Definition 1 (`main.tex:81-83`), realized as
  `SimpleGraph.WeightedGraph`.
- `Papers.arxiv_2207_07831.travelCost`: Pairwise travel cost `ℂ(v_i, v_j)` (`main.tex:86-95`).
- `Papers.arxiv_2207_07831.Job`: Definition 2 (`main.tex:96-105`, label `Def:2`).
- `Papers.arxiv_2207_07831.SatisfiesTemporalConstraint`,
  `Papers.arxiv_2207_07831.SatisfiesBudgetConstraint`,
  `Papers.arxiv_2207_07831.IsFeasibleSequence`,
  `Papers.arxiv_2207_07831.IsFeasibleSubset`: Temporal and budget feasibility
  (`main.tex:108-112`).
- `Papers.arxiv_2207_07831.earnedUtility`: Definition 3 (`main.tex:115-121`, label `Def:3`).
- `Papers.arxiv_2207_07831.IsOptimalJobSelection`: Definition 4
  (`main.tex:123-137`, label `Def:4`).
- `Papers.arxiv_2207_07831.jobPriority`: Definition 5
  (`main.tex:256-261`, label `Ref:Priority`).
- `Papers.arxiv_2207_07831.ResourceCost`, `Papers.arxiv_2207_07831.mergeSortByKey`: Joint
  time and peak auxiliary space cost monoid over `Cslib.Algorithms.Lean.TimeM` and instrumented
  key-based merge sort wrapping `Cslib.Algorithms.Lean.TimeM.mergeSort`.
-/

public section

namespace Papers.arxiv_2207_07831

open Cslib Cslib.Algorithms.Lean

universe u v

/-! ### Definition 1: Road Network and Pairwise Travel Cost -/

/-- Definition 1 (`main.tex:81-83`): A connected road network is a simple, undirected, connected
graph on a set of Points of Interest (POIs) with strictly positive real edge weights. -/
public abbrev RoadNetwork (V : Type u) := SimpleGraph.WeightedGraph V

/-- Pairwise travel cost `ℂ(u, v)` (`main.tex:86-95`): the edge weight `ω(u, v)` when `(u, v)` is
an edge of the road network, and the minimum path weight `SimpleGraph.vertexDist` otherwise. -/
noncomputable def travelCost {V : Type u} (G : RoadNetwork V) (u v : V) : ℝ := by
  classical
  exact if G.graph.Adj u v then G.weight s(u, v) else SimpleGraph.vertexDist G.graph G.weight u v

/-- Travel cost along an adjacent road segment equals its direct edge weight. -/
theorem travelCost_of_adj {V : Type u} (G : RoadNetwork V) {u v : V} (h : G.graph.Adj u v) :
    travelCost G u v = G.weight s(u, v) := by
  classical
  simp [travelCost, h]

/-- Travel cost between non-adjacent POIs equals shortest-path distance `SimpleGraph.vertexDist`. -/
theorem travelCost_of_not_adj {V : Type u} (G : RoadNetwork V) {u v : V} (h : ¬ G.graph.Adj u v) :
    travelCost G u v = SimpleGraph.vertexDist G.graph G.weight u v := by
  classical
  simp [travelCost, h]

/-- Symmetry of pairwise travel cost (`main.tex:95`): `ℂ(u, v) = ℂ(v, u)`. -/
theorem travelCost_comm {V : Type u} (G : RoadNetwork V) (u v : V) :
    travelCost G u v = travelCost G v u := by
  classical
  by_cases h : G.graph.Adj u v
  · rw [travelCost_of_adj G h, travelCost_of_adj G h.symm, Sym2.eq_swap]
  · have h' : ¬ G.graph.Adj v u := fun hvu => h hvu.symm
    rw [travelCost_of_not_adj G h, travelCost_of_not_adj G h', SimpleGraph.vertexDist_comm]

/-- Zero self-travel cost: `ℂ(u, u) = 0`. -/
@[simp]
theorem travelCost_self {V : Type u} (G : RoadNetwork V) (u : V) : travelCost G u u = 0 := by
  rw [travelCost_of_not_adj G (G.graph.loopless.irrefl u)]
  exact SimpleGraph.vertexDist_self G.weight_nonneg u

/-- Pairwise travel cost is always nonnegative. -/
theorem travelCost_nonneg {V : Type u} (G : RoadNetwork V) (u v : V) : 0 ≤ travelCost G u v := by
  by_cases h : G.graph.Adj u v
  · rw [travelCost_of_adj G h]
    exact G.weight_nonneg h
  · rw [travelCost_of_not_adj G h]
    exact SimpleGraph.vertexDist_nonneg G.weight_nonneg u v

/-- Shortest-path distance never exceeds the piecewise travel cost. -/
theorem vertexDist_le_travelCost {V : Type u} (G : RoadNetwork V) (u v : V) :
    SimpleGraph.vertexDist G.graph G.weight u v ≤ travelCost G u v := by
  by_cases h : G.graph.Adj u v
  · rw [travelCost_of_adj G h]
    exact SimpleGraph.vertexDist_adj_le G.weight_nonneg h
  · rw [travelCost_of_not_adj G h]

/-- If every direct edge is a shortest path between its endpoints, then `travelCost` coincides
with shortest-path distance `SimpleGraph.vertexDist`. -/
theorem travelCost_eq_vertexDist_of_geodesic {V : Type u} (G : RoadNetwork V)
    (hgeo : ∀ ⦃a b : V⦄, G.graph.Adj a b →
      SimpleGraph.vertexDist G.graph G.weight a b = G.weight s(a, b)) (u v : V) :
    travelCost G u v = SimpleGraph.vertexDist G.graph G.weight u v := by
  by_cases h : G.graph.Adj u v
  · rw [travelCost_of_adj G h, hgeo h]
  · exact travelCost_of_not_adj G h

/-- On a finite road network, the travel cost between non-adjacent POIs is attained by a simple
path (`main.tex:90`). -/
theorem exists_isPath_walkLength_eq_travelCost_of_not_adj {V : Type u} [Finite V]
    (G : RoadNetwork V) {u v : V} (h : ¬ G.graph.Adj u v) :
    ∃ p : G.graph.Walk u v, p.IsPath ∧ SimpleGraph.walkLength G.weight p = travelCost G u v := by
  rw [travelCost_of_not_adj G h]
  exact SimpleGraph.exists_isPath_walkLength_eq_vertexDist G.weight_nonneg (G.connected u v)

/-- On a finite road network, distinct POIs have strictly positive travel cost. -/
theorem travelCost_pos_of_ne {V : Type u} [Finite V] (G : RoadNetwork V) {u v : V} (hne : u ≠ v) :
    0 < travelCost G u v := by
  by_cases h : G.graph.Adj u v
  · rw [travelCost_of_adj G h]
    exact G.weight_pos h
  · rw [travelCost_of_not_adj G h]
    exact SimpleGraph.vertexDist_pos_of_ne G.weight_pos (G.connected u v) hne

/-- On a finite road network, travel cost vanishes if and only if the two POIs coincide. -/
theorem travelCost_eq_zero_iff {V : Type u} [Finite V] (G : RoadNetwork V) (u v : V) :
    travelCost G u v = 0 ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ travelCost_self G u⟩
  by_contra hne
  exact (travelCost_pos_of_ne G hne).ne' h

/-- On a finite road network, there is a strictly positive lower bound `cmin` on the travel cost
between any two distinct POIs. -/
theorem exists_pos_le_travelCost_of_ne {V : Type u} [Finite V] (G : RoadNetwork V) :
    ∃ cmin : ℝ, 0 < cmin ∧ ∀ u v : V, u ≠ v → cmin ≤ travelCost G u v := by
  obtain ⟨vmin, hvmin, hle⟩ := SimpleGraph.MetricGraph.exists_pos_le_dist_vertex (W := G)
  refine ⟨vmin, hvmin, fun u v hne => ?_⟩
  have hdist : vmin ≤ SimpleGraph.vertexDist G.graph G.weight u v := by
    simpa only [SimpleGraph.MetricGraph.dist_vertex] using hle u v hne
  exact hdist.trans (vertexDist_le_travelCost G u v)

/-! ### Definition 2: Job, Worker, and Problem Instance -/

/-- Definition 2 (`main.tex:96-106`, `\label{Def:2}`): A job quintuple
`(j_id, j_{p_id}, j_u, t_{j^s}, j_d)` with nonnegative utility (`Def:3`) and strictly positive
duration (`t_{j^f} > t_{j^s}`, `main.tex:106`). -/
@[ext]
structure Job (V : Type u) (ι : Type v) where
  /-- Unique job identifier `j_id`. -/
  id : ι
  /-- Originating POI `j_{p_id}`. -/
  poi : V
  /-- Earned utility `j_u` (nonnegative per Definition 3). -/
  utility : ℝ
  /-- Nonnegativity of job utility. -/
  utility_nonneg : 0 ≤ utility
  /-- Starting time `t_{j^s}`. -/
  startTime : ℝ
  /-- Duration `j_d`. -/
  duration : ℝ
  /-- Strict positivity of duration (`t_{j^f} > t_{j^s}`). -/
  duration_pos : 0 < duration

/-- Finishing time `t_{j^f} = t_{j^s} + j_d` of a job (`main.tex:106`). -/
def Job.finishTime {V : Type u} {ι : Type v} (j : Job V ι) : ℝ :=
  j.startTime + j.duration

/-- Finishing time equals starting time plus duration (`main.tex:106`). -/
theorem Job.finishTime_eq_add {V : Type u} {ι : Type v} (j : Job V ι) :
    j.finishTime = j.startTime + j.duration := by
  rfl

/-- Every job finishes strictly after it starts (`t_{j^f} > t_{j^s}`, `main.tex:106`). -/
theorem Job.startTime_lt_finishTime {V : Type u} {ι : Type v} (j : Job V ι) :
    j.startTime < j.finishTime := by
  unfold Job.finishTime
  linarith [j.duration_pos]

/-- The elapsed time `t_{j^f} - t_{j^s}` equals the job duration `j_d`. -/
@[simp]
theorem Job.finishTime_sub_startTime {V : Type u} {ι : Type v} (j : Job V ι) :
    j.finishTime - j.startTime = j.duration := by
  unfold Job.finishTime
  ring

/-- A worker `w` with initial POI `v_p`, working interval `[w^s, w^f]`, and nonnegative travel
budget `B` (`main.tex:179, 188-191, 271-274`). -/
@[ext]
structure Worker (V : Type u) where
  /-- Starting POI `v_p`. -/
  startPoi : V
  /-- Starting time `w^s`. -/
  startTime : ℝ
  /-- Ending time `w^f`. -/
  endTime : ℝ
  /-- Valid working interval `w^s ≤ w^f`. -/
  startTime_le_endTime : startTime ≤ endTime
  /-- Allocated travel budget `B`. -/
  budget : ℝ
  /-- Nonnegativity of travel budget. -/
  budget_nonneg : 0 ≤ budget

/-- A complete input instance to Algorithms 1 and 2 (`main.tex:188, 271`): road network `G`,
nonnegative pairwise travel-time matrix `T`, job database `jobs` with unique IDs, and worker `w`. -/
structure ProblemInstance (V : Type u) (ι : Type v) where
  /-- Underlying connected weighted road network. -/
  network : RoadNetwork V
  /-- Pairwise travel-time oracle `T(v_i, v_j)` provided as part of the input (`main.tex:106, 244`),
  modeled as an arbitrary nonnegative function on POIs (not coupled to `network` edge weights). -/
  travelTime : V → V → ℝ
  /-- Travel times are nonnegative. -/
  travelTime_nonneg : ∀ u v : V, 0 ≤ travelTime u v
  /-- Job database `J` as a list of size `k = jobs.length`. -/
  jobs : List (Job V ι)
  /-- Job IDs uniquely identify jobs in the database (`Def:2`, `main.tex:99`). -/
  jobs_id_nodup : (jobs.map Job.id).Nodup
  /-- The worker with initial POI, working interval, and travel budget. -/
  worker : Worker V

/-- Distinct job IDs in a `ProblemInstance` imply the job list has no duplicates. -/
theorem ProblemInstance.jobs_nodup {V : Type u} {ι : Type v} (inst : ProblemInstance V ι) :
    inst.jobs.Nodup :=
  List.Nodup.of_map Job.id inst.jobs_id_nodup

/-! ### Temporal Constraint, Budget Constraint, and Feasibility -/

/-- Temporal constraint (`main.tex:108`): for every consecutive pair `(j_x, j_{x+1})` in a
sequenced list of jobs, `t_{j_x^f} + T(v_x, v_{x+1}) ≤ t_{j_{x+1}^s}`. -/
def SatisfiesTemporalConstraint {V : Type u} {ι : Type v}
    (T : V → V → ℝ) (L : List (Job V ι)) : Prop :=
  L.IsChain (fun j₁ j₂ => j₁.finishTime + T j₁.poi j₂.poi ≤ j₂.startTime)

/-- The empty job sequence trivially satisfies the temporal constraint. -/
@[simp]
theorem satisfiesTemporalConstraint_nil {V : Type u} {ι : Type v} (T : V → V → ℝ) :
    SatisfiesTemporalConstraint (ι := ι) T [] := by
  simp [SatisfiesTemporalConstraint]

/-- A singleton job sequence trivially satisfies the temporal constraint. -/
@[simp]
theorem satisfiesTemporalConstraint_singleton {V : Type u} {ι : Type v}
    (T : V → V → ℝ) (j : Job V ι) :
    SatisfiesTemporalConstraint T [j] := by
  simp [SatisfiesTemporalConstraint]

/-- Recursive step characterization for `SatisfiesTemporalConstraint`. -/
theorem satisfiesTemporalConstraint_cons_cons {V : Type u} {ι : Type v}
    (T : V → V → ℝ) (j₁ j₂ : Job V ι) (rest : List (Job V ι)) :
    SatisfiesTemporalConstraint T (j₁ :: j₂ :: rest) ↔
      j₁.finishTime + T j₁.poi j₂.poi ≤ j₂.startTime ∧
        SatisfiesTemporalConstraint T (j₂ :: rest) := by
  simp [SatisfiesTemporalConstraint]

/-- Total inter-job travel cost `∑_{i=1}^{k-1} ℂ(v_i, v_{i+1})` (`main.tex:110`). -/
noncomputable def sequenceTravelCost {V : Type u} {ι : Type v}
    (G : RoadNetwork V) : List (Job V ι) → ℝ
  | [] => 0
  | [_] => 0
  | j₁ :: j₂ :: rest => travelCost G j₁.poi j₂.poi + sequenceTravelCost G (j₂ :: rest)

/-- Empty sequence has zero travel cost. -/
@[simp]
theorem sequenceTravelCost_nil {V : Type u} {ι : Type v} (G : RoadNetwork V) :
    sequenceTravelCost (ι := ι) G [] = 0 := by
  rfl

/-- Singleton sequence has zero inter-job travel cost. -/
@[simp]
theorem sequenceTravelCost_singleton {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (j : Job V ι) :
    sequenceTravelCost G [j] = 0 := by
  rfl

/-- Recursive step for `sequenceTravelCost`. -/
@[simp]
theorem sequenceTravelCost_cons_cons {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (j₁ j₂ : Job V ι) (rest : List (Job V ι)) :
    sequenceTravelCost G (j₁ :: j₂ :: rest) =
      travelCost G j₁.poi j₂.poi + sequenceTravelCost G (j₂ :: rest) := by
  rfl

/-- Inter-job travel cost of any job sequence is nonnegative. -/
theorem sequenceTravelCost_nonneg {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (L : List (Job V ι)) :
    0 ≤ sequenceTravelCost G L := by
  induction L with
  | nil => simp
  | cons j rest ih =>
    cases rest with
    | nil => simp
    | cons j₂ tail =>
      exact add_nonneg (travelCost_nonneg G j.poi j₂.poi) ih

/-- Travel cost of appending a job `j` to a nonempty sequence `L`. -/
theorem sequenceTravelCost_append_singleton {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (L : List (Job V ι)) (hL : L ≠ []) (j : Job V ι) :
    sequenceTravelCost G (L ++ [j]) =
      sequenceTravelCost G L + travelCost G (L.getLast hL).poi j.poi := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      have hne : b :: tail ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, sequenceTravelCost_cons_cons, List.getLast_cons hne]
      rw [← List.cons_append, ih hne]
      ring

/-- Temporal constraint for appending a job `j` to a nonempty sequence `L`. -/
theorem satisfiesTemporalConstraint_append_singleton {V : Type u} {ι : Type v}
    (T : V → V → ℝ) (L : List (Job V ι)) (hL : L ≠ []) (j : Job V ι)
    (hchain : SatisfiesTemporalConstraint T L)
    (hstep : (L.getLast hL).finishTime + T (L.getLast hL).poi j.poi ≤ j.startTime) :
    SatisfiesTemporalConstraint T (L ++ [j]) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, satisfiesTemporalConstraint_cons_cons,
        satisfiesTemporalConstraint_singleton, and_true]
      simpa using hstep
    | cons b tail =>
      have hne : b :: tail ≠ [] := List.cons_ne_nil _ _
      rw [satisfiesTemporalConstraint_cons_cons] at hchain
      simp only [List.cons_append, satisfiesTemporalConstraint_cons_cons]
      refine ⟨hchain.1, ih hne hchain.2 ?_⟩
      simpa [List.getLast_cons hne] using hstep

/-- Budget constraint (`main.tex:110`): total inter-job travel cost does not exceed budget `B`. -/
def SatisfiesBudgetConstraint {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (B : ℝ) (L : List (Job V ι)) : Prop :=
  sequenceTravelCost G L ≤ B

/-- Extract the travel-cost inequality from `SatisfiesBudgetConstraint`. -/
theorem SatisfiesBudgetConstraint.le {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {B : ℝ} {L : List (Job V ι)}
    (h : SatisfiesBudgetConstraint G B L) : sequenceTravelCost G L ≤ B := h

/-- Under nonnegative travel times, temporal feasibility implies strictly increasing start times. -/
theorem SatisfiesTemporalConstraint.pairwise_startTime_lt {V : Type u} {ι : Type v}
    {T : V → V → ℝ} (hT : ∀ u v : V, 0 ≤ T u v) {L : List (Job V ι)}
    (h : SatisfiesTemporalConstraint T L) :
    L.Pairwise (fun j₁ j₂ => j₁.startTime < j₂.startTime) := by
  have hchain_lt : L.IsChain (fun j₁ j₂ => j₁.startTime < j₂.startTime) := by
    refine h.imp fun j₁ j₂ hstep => ?_
    have h1 := j₁.startTime_lt_finishTime
    have h2 := hT j₁.poi j₂.poi
    linarith
  exact List.isChain_iff_pairwise.mp hchain_lt

/-- Under nonnegative travel times, any temporally feasible job sequence has no duplicate jobs. -/
theorem SatisfiesTemporalConstraint.nodup {V : Type u} {ι : Type v}
    {T : V → V → ℝ} (hT : ∀ u v : V, 0 ≤ T u v) {L : List (Job V ι)}
    (h : SatisfiesTemporalConstraint T L) : L.Nodup :=
  (h.pairwise_startTime_lt hT).imp fun hlt heq => (heq ▸ hlt).false

/-- A job sequence is feasible if it has no duplicates and satisfies both the temporal and budget
constraints (`main.tex:108-112`). -/
def IsFeasibleSequence {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (B : ℝ) (L : List (Job V ι)) : Prop :=
  L.Nodup ∧ SatisfiesTemporalConstraint T L ∧ SatisfiesBudgetConstraint G B L

/-- A feasible sequence has no duplicate jobs. -/
theorem IsFeasibleSequence.nodup {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {L : List (Job V ι)}
    (h : IsFeasibleSequence G T B L) : L.Nodup := h.1

/-- A feasible sequence satisfies the temporal constraint. -/
theorem IsFeasibleSequence.temporal {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {L : List (Job V ι)}
    (h : IsFeasibleSequence G T B L) : SatisfiesTemporalConstraint T L := h.2.1

/-- A feasible sequence satisfies the budget constraint. -/
theorem IsFeasibleSequence.budget {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {L : List (Job V ι)}
    (h : IsFeasibleSequence G T B L) : SatisfiesBudgetConstraint G B L := h.2.2

/-- Construct a feasible sequence from duplicate-freeness, temporal, and budget constraints. -/
theorem IsFeasibleSequence.mk {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {L : List (Job V ι)}
    (hnd : L.Nodup) (ht : SatisfiesTemporalConstraint T L)
    (hb : SatisfiesBudgetConstraint G B L) : IsFeasibleSequence G T B L :=
  ⟨hnd, ht, hb⟩

/-- A finite subset `I` of jobs is feasible if its elements admit a feasible execution sequence
(`main.tex:108-112, 123-135`). -/
def IsFeasibleSubset {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (B : ℝ) (I : Finset (Job V ι)) : Prop :=
  ∃ L : List (Job V ι), (∀ j, j ∈ L ↔ j ∈ I) ∧ IsFeasibleSequence G T B L

/-- The empty subset of jobs is feasible whenever `0 ≤ B`. -/
theorem isFeasibleSubset_empty {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    IsFeasibleSubset (ι := ι) G T B ∅ :=
  ⟨[], by simp, List.nodup_nil, satisfiesTemporalConstraint_nil T, by
    simpa [SatisfiesBudgetConstraint] using hB⟩

/-- Any singleton subset `{j}` is feasible whenever `0 ≤ B`. -/
theorem isFeasibleSubset_singleton {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) {B : ℝ} (hB : 0 ≤ B) (j : Job V ι) :
    IsFeasibleSubset G T B {j} :=
  ⟨[j], by simp, List.nodup_singleton j, satisfiesTemporalConstraint_singleton T j, by
    simpa [SatisfiesBudgetConstraint] using hB⟩

/-- Worker-anchored temporal constraint for Section 3 algorithms: the worker can reach the first
job from `(w.startPoi, w.startTime)`, satisfies all consecutive temporal constraints, and finishes
every selected job on or before `w.endTime` (`w^f`, `main.tex:179, 283`). -/
def SatisfiesWorkerTemporal {V : Type u} {ι : Type v}
    (T : V → V → ℝ) (w : Worker V) : List (Job V ι) → Prop
  | [] => True
  | j :: rest =>
    w.startTime + T w.startPoi j.poi ≤ j.startTime ∧
      SatisfiesTemporalConstraint T (j :: rest) ∧
      ∀ x ∈ j :: rest, x.finishTime ≤ w.endTime

/-- Worker-anchored total travel cost, including the initial leg from `w.startPoi` to the first
selected job (`main.tex:200, 287`). -/
noncomputable def workerTravelCost {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (w : Worker V) : List (Job V ι) → ℝ
  | [] => 0
  | j :: rest => travelCost G w.startPoi j.poi + sequenceTravelCost G (j :: rest)

/-- Empty sequence has zero worker travel cost. -/
@[simp]
theorem workerTravelCost_nil {V : Type u} {ι : Type v} (G : RoadNetwork V) (w : Worker V) :
    workerTravelCost (ι := ι) G w [] = 0 := by
  rfl

/-- Worker travel cost on a nonempty sequence splits into the initial leg and inter-job cost. -/
@[simp]
theorem workerTravelCost_cons {V : Type u} {ι : Type v} (G : RoadNetwork V) (w : Worker V)
    (j : Job V ι) (rest : List (Job V ι)) :
    workerTravelCost G w (j :: rest) =
      travelCost G w.startPoi j.poi + sequenceTravelCost G (j :: rest) := by
  rfl

/-- Inter-job travel cost is bounded above by worker-anchored travel cost. -/
theorem sequenceTravelCost_le_workerTravelCost {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (w : Worker V) (L : List (Job V ι)) :
    sequenceTravelCost G L ≤ workerTravelCost G w L := by
  cases L with
  | nil => simp [workerTravelCost]
  | cons j rest =>
    simp only [workerTravelCost]
    linarith [travelCost_nonneg G w.startPoi j.poi]

/-- Worker-anchored feasibility of a job sequence (`main.tex:197-200, 223-224, 283-288`). -/
def IsWorkerFeasible {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (w : Worker V) (L : List (Job V ι)) : Prop :=
  L.Nodup ∧ SatisfiesWorkerTemporal T w L ∧ workerTravelCost G w L ≤ w.budget

/-- The empty sequence is worker-feasible whenever the worker has nonnegative budget. -/
theorem isWorkerFeasible_nil {V : Type u} {ι : Type v} (G : RoadNetwork V) (T : V → V → ℝ)
    (w : Worker V) :
    IsWorkerFeasible (ι := ι) G T w [] :=
  ⟨List.nodup_nil, trivial, by simpa [workerTravelCost] using w.budget_nonneg⟩

/-- A singleton sequence `[j]` is worker-feasible if the worker can reach `j` on time, finish `j`
on or before `w.endTime` (`w^f`), and pay the travel cost within budget. -/
theorem isWorkerFeasible_singleton {V : Type u} {ι : Type v} {G : RoadNetwork V}
    {T : V → V → ℝ} {w : Worker V} {j : Job V ι}
    (htemp : w.startTime + T w.startPoi j.poi ≤ j.startTime)
    (hend : j.finishTime ≤ w.endTime)
    (hbud : travelCost G w.startPoi j.poi ≤ w.budget) :
    IsWorkerFeasible G T w [j] :=
  ⟨List.nodup_singleton j,
    ⟨htemp, satisfiesTemporalConstraint_singleton T j, fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hend⟩,
    by simpa [workerTravelCost] using hbud⟩

/-- Every job in a worker-feasible sequence finishes on or before the worker's ending time
`w.endTime` (`w^f`). -/
theorem IsWorkerFeasible.finishTime_le_endTime {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {w : Worker V} {L : List (Job V ι)}
    (h : IsWorkerFeasible G T w L) :
    ∀ j ∈ L, j.finishTime ≤ w.endTime := by
  cases L with
  | nil => simp
  | cons a rest => exact h.2.1.2.2

/-- Every worker-feasible job sequence satisfies Section 2 sequence feasibility. -/
theorem IsWorkerFeasible.to_isFeasibleSequence {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {w : Worker V} {L : List (Job V ι)}
    (h : IsWorkerFeasible G T w L) :
    IsFeasibleSequence G T w.budget L := by
  refine ⟨h.1, ?_, ?_⟩
  · cases L with
    | nil => exact satisfiesTemporalConstraint_nil T
    | cons j rest => exact h.2.1.2.1
  · exact (sequenceTravelCost_le_workerTravelCost G w L).trans h.2.2

/-- Appending a feasible next job preserves worker-anchored feasibility. -/
theorem isWorkerFeasible_append_singleton {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} (hT : ∀ u v : V, 0 ≤ T u v) {w : Worker V}
    {L : List (Job V ι)} (hL : L ≠ []) (hf : IsWorkerFeasible G T w L) (j : Job V ι)
    (htemp : (L.getLast hL).finishTime + T (L.getLast hL).poi j.poi ≤ j.startTime)
    (hend : j.finishTime ≤ w.endTime)
    (hbud : workerTravelCost G w L + travelCost G (L.getLast hL).poi j.poi ≤ w.budget) :
    IsWorkerFeasible G T w (L ++ [j]) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a rest =>
    have hchain : SatisfiesTemporalConstraint T ((a :: rest) ++ [j]) :=
      satisfiesTemporalConstraint_append_singleton T (a :: rest) hL j hf.2.1.2.1 htemp
    refine ⟨hchain.nodup hT, ⟨hf.2.1.1, hchain, ?_⟩, ?_⟩
    · intro x hx
      change x ∈ (a :: rest) ++ [j] at hx
      rcases List.mem_append.mp hx with hxl | hxj
      · exact hf.2.1.2.2 x hxl
      · rw [List.mem_singleton.mp hxj]
        exact hend
    · simp only [List.cons_append, workerTravelCost]
      have hseq := sequenceTravelCost_append_singleton G (a :: rest) hL j
      simp only [List.cons_append] at hseq
      rw [hseq]
      simpa [workerTravelCost, add_assoc] using hbud

/-! ### Definition 3: Earned Utility & Definition 4: Utility Driven Job Selection Problem -/

/-- Definition 3 (`main.tex:115-121`, `\label{Def:3}`, Eq. 1): Total earned utility
`B(I) = ∑_{j ∈ I} U(j)` of a finite subset of jobs `I`. -/
def earnedUtility {V : Type u} {ι : Type v} (I : Finset (Job V ι)) : ℝ :=
  ∑ j ∈ I, j.utility

/-- Total earned utility of a job list. -/
def listEarnedUtility {V : Type u} {ι : Type v} (L : List (Job V ι)) : ℝ :=
  (L.map Job.utility).sum

/-- Earned utility of the empty list is zero. -/
@[simp]
theorem listEarnedUtility_nil {V : Type u} {ι : Type v} :
    listEarnedUtility ([] : List (Job V ι)) = 0 := by
  rfl

/-- Earned utility of `j :: L` adds `j.utility` to `listEarnedUtility L`. -/
@[simp]
theorem listEarnedUtility_cons {V : Type u} {ι : Type v} (j : Job V ι) (L : List (Job V ι)) :
    listEarnedUtility (j :: L) = j.utility + listEarnedUtility L := by
  rfl

/-- Earned utility of the empty subset is zero (`B(∅) = 0`, `main.tex:120`). -/
@[simp]
theorem earnedUtility_empty {V : Type u} {ι : Type v} :
    earnedUtility (∅ : Finset (Job V ι)) = 0 := by
  simp [earnedUtility]

/-- Earned utility of a singleton job set `{j}` equals `j.utility`. -/
@[simp]
theorem earnedUtility_singleton {V : Type u} {ι : Type v} (j : Job V ι) :
    earnedUtility ({j} : Finset (Job V ι)) = j.utility := by
  simp [earnedUtility]

/-- Earned utility of any subset of jobs is nonnegative (`B : 2^J → ℝ_0^+`, `main.tex:120`). -/
theorem earnedUtility_nonneg {V : Type u} {ι : Type v} (I : Finset (Job V ι)) :
    0 ≤ earnedUtility I :=
  Finset.sum_nonneg fun j _ => j.utility_nonneg

/-- Earned utility is monotone with respect to subset inclusion. -/
@[gcongr]
theorem earnedUtility_mono {V : Type u} {ι : Type v} {I₁ I₂ : Finset (Job V ι)} (h : I₁ ⊆ I₂) :
    earnedUtility I₁ ≤ earnedUtility I₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun j _ _ => j.utility_nonneg

/-- Earned utility is additive on disjoint subsets. -/
theorem earnedUtility_union_disjoint {V : Type u} {ι : Type v}
    {I₁ I₂ : Finset (Job V ι)} (hd : Disjoint I₁ I₂) :
    earnedUtility (I₁.disjUnion I₂ hd) = earnedUtility I₁ + earnedUtility I₂ :=
  Finset.sum_disjUnion hd

/-- For a duplicate-free list `L` with the same elements as a finset `I`,
`listEarnedUtility L` equals `earnedUtility I`. -/
theorem listEarnedUtility_eq_earnedUtility {V : Type u} {ι : Type v}
    {L : List (Job V ι)} {I : Finset (Job V ι)}
    (hnd : L.Nodup) (hI : ∀ j, j ∈ I ↔ j ∈ L) :
    listEarnedUtility L = earnedUtility I := by
  classical
  have hEq : I = L.toFinset := by
    ext j
    simp [hI]
  rw [hEq]
  clear hI hEq I
  unfold listEarnedUtility earnedUtility
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Appending a job adds its utility to `listEarnedUtility`. -/
@[simp]
theorem listEarnedUtility_append_singleton {V : Type u} {ι : Type v}
    (L : List (Job V ι)) (j : Job V ι) :
    listEarnedUtility (L ++ [j]) = listEarnedUtility L + j.utility := by
  simp [listEarnedUtility]

/-- Reversing a list preserves `listEarnedUtility`. -/
@[simp]
theorem listEarnedUtility_reverse {V : Type u} {ι : Type v} (L : List (Job V ι)) :
    listEarnedUtility L.reverse = listEarnedUtility L := by
  simp [listEarnedUtility, List.map_reverse, List.sum_reverse]

/-- Definition 4 (`main.tex:123-137`, `\label{Def:4}`): `I` is an optimal solution to the
Utility Driven Job Selection Problem on `(G, T, B, J)` if `I ⊆ J` is feasible and maximizes
`earnedUtility` over all feasible subsets of `J`. -/
def IsOptimalJobSelection {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (B : ℝ) (J I : Finset (Job V ι)) : Prop :=
  I ⊆ J ∧ IsFeasibleSubset G T B I ∧
    ∀ I' : Finset (Job V ι), I' ⊆ J → IsFeasibleSubset G T B I' →
      earnedUtility I' ≤ earnedUtility I

/-- Any feasible subset `I' ⊆ J` earns at most the earned utility of an optimal selection `I`. -/
theorem IsOptimalJobSelection.le_optimal {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {J I I' : Finset (Job V ι)}
    (hopt : IsOptimalJobSelection G T B J I) (hsub : I' ⊆ J)
    (hfeas : IsFeasibleSubset G T B I') :
    earnedUtility I' ≤ earnedUtility I :=
  hopt.2.2 I' hsub hfeas

/-- Existence of an optimal solution for every finite job set `J` and nonnegative budget `B`. -/
theorem exists_optimal_job_selection {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) {B : ℝ} (hB : 0 ≤ B) (J : Finset (Job V ι)) :
    ∃ I : Finset (Job V ι), IsOptimalJobSelection G T B J I := by
  classical
  let feasible : Finset (Finset (Job V ι)) :=
    J.powerset.filter (fun I => IsFeasibleSubset G T B I)
  have hne : feasible.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨?_, isFeasibleSubset_empty G T hB⟩⟩
    exact Finset.mem_powerset.mpr (Finset.empty_subset J)
  obtain ⟨I, hImem, hImax⟩ := Finset.exists_max_image feasible earnedUtility hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hImem
  refine ⟨I, hImem.1, hImem.2, fun I' hI'sub hI'feas => ?_⟩
  exact hImax I' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hI'sub, hI'feas⟩)

/-- Optimal earned utility is monotone in the available job set `J` (contrasting with the
non-monotonicity of greedy heuristics observed in Section 4, `main.tex:358`). -/
theorem optimal_utility_mono {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {B : ℝ} {J₁ J₂ I₁ I₂ : Finset (Job V ι)}
    (hsub : J₁ ⊆ J₂) (hopt₁ : IsOptimalJobSelection G T B J₁ I₁)
    (hopt₂ : IsOptimalJobSelection G T B J₂ I₂) :
    earnedUtility I₁ ≤ earnedUtility I₂ :=
  hopt₂.2.2 I₁ (hopt₁.1.trans hsub) hopt₁.2.1

/-! ### Definition 5: Priority of a Job (Section 3.2) -/

/-- Definition 5 (`main.tex:256-261`, `\label{Ref:Priority}`, Eq. 3): Priority `ℙ_v(j)` of a job
`j` when the worker is at POI `v`. -/
noncomputable def jobPriority {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (v : V) (j : Job V ι) : ℝ :=
  (j.utility - travelCost G v j.poi) / (T v j.poi + (j.finishTime - j.startTime))

/-- The denominator `T(v, v_j) + (t_{j^f} - t_{j^s})` of `jobPriority` is strictly positive
whenever travel times are nonnegative. -/
theorem jobPriority_denom_pos {V : Type u} {ι : Type v}
    {T : V → V → ℝ} {v : V} {j : Job V ι} (hT : 0 ≤ T v j.poi) :
    0 < T v j.poi + (j.finishTime - j.startTime) := by
  rw [Job.finishTime_sub_startTime]
  linarith [j.duration_pos]

/-- Simplified formula expressing `jobPriority` directly in terms of `j.duration`. -/
theorem jobPriority_eq_div_duration {V : Type u} {ι : Type v}
    (G : RoadNetwork V) (T : V → V → ℝ) (v : V) (j : Job V ι) :
    jobPriority G T v j = (j.utility - travelCost G v j.poi) / (T v j.poi + j.duration) := by
  simp [jobPriority]

/-- Positivity of job priority (`main.tex:255`) when net utility `U(j) - ℂ(v, v_j)` is strictly
positive and travel time is nonnegative. -/
theorem jobPriority_pos {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {v : V} {j : Job V ι}
    (hT : 0 ≤ T v j.poi) (hnet : travelCost G v j.poi < j.utility) :
    0 < jobPriority G T v j :=
  div_pos (sub_pos.mpr hnet) (jobPriority_denom_pos hT)

/-- Priority strictly increases with job utility when POI, travel time, and duration are fixed
(`main.tex:253, 265`). -/
theorem jobPriority_strictMono_utility {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {v : V} {j₁ j₂ : Job V ι}
    (hT : 0 ≤ T v j₁.poi) (hpoi : j₁.poi = j₂.poi) (hdur : j₁.duration = j₂.duration)
    (hu : j₁.utility < j₂.utility) :
    jobPriority G T v j₁ < jobPriority G T v j₂ := by
  rw [jobPriority_eq_div_duration, jobPriority_eq_div_duration, ← hpoi, ← hdur]
  have hden : 0 < T v j₁.poi + j₁.duration := by linarith [j₁.duration_pos]
  exact div_lt_div_of_pos_right (by linarith) hden

/-- Priority strictly decreases as total time `T(v, v_j) + j_d` increases, when net utility is
equal and strictly positive (`main.tex:252, 265`). -/
theorem jobPriority_strictAnti_totalTime {V : Type u} {ι : Type v}
    {G : RoadNetwork V} {T : V → V → ℝ} {v : V} {j₁ j₂ : Job V ι}
    (hT₁ : 0 ≤ T v j₁.poi)
    (hnet_eq : j₁.utility - travelCost G v j₁.poi = j₂.utility - travelCost G v j₂.poi)
    (hnet_pos : 0 < j₁.utility - travelCost G v j₁.poi)
    (htime : T v j₁.poi + j₁.duration < T v j₂.poi + j₂.duration) :
    jobPriority G T v j₂ < jobPriority G T v j₁ := by
  rw [jobPriority_eq_div_duration, jobPriority_eq_div_duration, ← hnet_eq]
  have hden₁ : 0 < T v j₁.poi + j₁.duration := by linarith [j₁.duration_pos]
  exact div_lt_div_of_pos_left hnet_pos hden₁ htime

/-! ### Joint Time and Peak Auxiliary Space Cost Monad (`TimeM ResourceCost`) -/

/-- Joint resource cost tracking cumulative elementary operation time (`time`) and peak auxiliary
memory usage (`space`, excluding read-only inputs). Sequential composition adds time and takes the
maximum of peak space. -/
@[ext]
structure ResourceCost where
  /-- Accumulated elementary operation count. -/
  time : ℕ
  /-- Peak auxiliary space (in elements/words). -/
  space : ℕ

instance : Zero ResourceCost where
  zero := ⟨0, 0⟩

instance : Add ResourceCost where
  add a b := ⟨a.time + b.time, max a.space b.space⟩

@[simp]
theorem ResourceCost.zero_time : (0 : ResourceCost).time = 0 := rfl

@[simp]
theorem ResourceCost.zero_space : (0 : ResourceCost).space = 0 := rfl

@[simp]
theorem ResourceCost.add_time (a b : ResourceCost) : (a + b).time = a.time + b.time := rfl

@[simp]
theorem ResourceCost.add_space (a b : ResourceCost) : (a + b).space = max a.space b.space := rfl

instance : AddMonoid ResourceCost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc, max_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec

/-- Charge `t` elementary time steps and record peak auxiliary space `s`. -/
def charge (t s : ℕ) : TimeM ResourceCost PUnit :=
  TimeM.tick ⟨t, s⟩

@[simp]
theorem ret_charge (t s : ℕ) : (charge t s).ret = () := by
  rfl

@[simp]
theorem time_charge_time (t s : ℕ) : (charge t s).time.time = t := by
  rfl

@[simp]
theorem time_charge_space (t s : ℕ) : (charge t s).time.space = s := by
  rfl

/-! ### Key-Based Merge Sort Wrapping `Cslib.Algorithms.Lean.TimeM.mergeSort` -/

private structure KeyedIdx {n : ℕ} {K : Type} (key : Fin n → K) where
  idx : Fin n

private local instance instLinearOrderKeyedIdx {n : ℕ} {K : Type} [LinearOrder K]
    (key : Fin n → K) : LinearOrder (KeyedIdx key) :=
  LinearOrder.lift' (fun a : KeyedIdx key => toLex (key a.idx, a.idx)) fun a b h => by
    cases a; cases b
    simp only [toLex_inj, Prod.mk.injEq] at h
    exact congrArg KeyedIdx.mk h.2

private theorem keyedIdx_le_key {n : ℕ} {K : Type} [LinearOrder K] {key : Fin n → K}
    {a b : KeyedIdx key} (h : a ≤ b) : key a.idx ≤ key b.idx := by
  change toLex (key a.idx, a.idx) ≤ toLex (key b.idx, b.idx) at h
  rw [Prod.Lex.le_iff] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Key-based merge sort wrapping `Cslib.Algorithms.Lean.TimeM.mergeSort`, charging exact
comparison time plus linear output-materialization time and `2 * xs.length` auxiliary space. -/
def mergeSortByKey {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) : TimeM ResourceCost (List α) :=
  let keyFin : Fin xs.length → K := fun i => key xs[i]
  let idxList : List (KeyedIdx keyFin) := (List.finRange xs.length).map KeyedIdx.mk
  let sortedIdx : TimeM ℕ (List (KeyedIdx keyFin)) := TimeM.mergeSort idxList
  let result : List α := sortedIdx.ret.map (fun a => xs[a.idx])
  ⟨result, ⟨sortedIdx.time + xs.length, 2 * xs.length⟩⟩

/-- `mergeSortByKey` returns a permutation of the input list. -/
theorem mergeSortByKey_perm {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) :
    List.Perm (mergeSortByKey key xs).ret xs := by
  let keyFin : Fin xs.length → K := fun i => key xs[i]
  let idxList : List (KeyedIdx keyFin) := (List.finRange xs.length).map KeyedIdx.mk
  have hperm : List.Perm (TimeM.mergeSort idxList).ret idxList := TimeM.mergeSort_perm idxList
  have hmap : List.Perm ((TimeM.mergeSort idxList).ret.map (fun a => xs[a.idx]))
      (idxList.map (fun a => xs[a.idx])) := hperm.map _
  have hidx : idxList.map (fun a => xs[a.idx]) = xs :=
    List.ext_getElem (by simp [idxList]) fun i hi₁ hi₂ => by simp [idxList]
  simpa only [mergeSortByKey, hidx] using hmap

/-- `mergeSortByKey` preserves list length. -/
@[simp]
theorem mergeSortByKey_length {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) :
    (mergeSortByKey key xs).ret.length = xs.length :=
  (mergeSortByKey_perm key xs).length_eq

/-- `mergeSortByKey` produces a list sorted in nondecreasing order of `key`. -/
theorem mergeSortByKey_sorted {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) :
    ((mergeSortByKey key xs).ret.map key).Pairwise (· ≤ ·) := by
  let keyFin : Fin xs.length → K := fun i => key xs[i]
  let idxList : List (KeyedIdx keyFin) := (List.finRange xs.length).map KeyedIdx.mk
  have hsorted : (TimeM.mergeSort idxList).ret.Pairwise (· ≤ ·) :=
    TimeM.mergeSort_sorted idxList
  change (((TimeM.mergeSort idxList).ret.map (fun a => xs[a.idx])).map key).Pairwise (· ≤ ·)
  rw [List.map_map, List.pairwise_map]
  exact hsorted.imp fun h => keyedIdx_le_key h

/-- If `xs` already has strictly increasing keys, then `mergeSortByKey key xs` returns `xs`
unchanged. -/
theorem mergeSortByKey_eq_self_of_pairwise_lt {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) (hlt : (xs.map key).Pairwise (· < ·)) :
    (mergeSortByKey key xs).ret = xs := by
  have hperm := mergeSortByKey_perm key xs
  have hsort := mergeSortByKey_sorted key xs
  suffices ∀ (ys zs : List α), List.Perm ys zs → (ys.map key).Pairwise (· ≤ ·) →
      (zs.map key).Pairwise (· < ·) → ys = zs from
    this _ _ hperm hsort hlt
  intro ys
  induction ys with
  | nil =>
    intro zs hp _ _
    exact (List.perm_nil.mp hp.symm).symm
  | cons y ys ih =>
    intro zs hp hy hz
    cases zs with
    | nil =>
      exact absurd (List.perm_nil.mp hp) (List.cons_ne_nil _ _)
    | cons z zs =>
      rw [List.map_cons, List.pairwise_cons] at hy hz
      have hy_eq_z : y = z := by
        have hy_mem : y ∈ z :: zs := hp.subset List.mem_cons_self
        have hz_mem : z ∈ y :: ys := hp.symm.subset List.mem_cons_self
        rcases List.mem_cons.mp hy_mem with rfl | hy_zs
        · rfl
        · rcases List.mem_cons.mp hz_mem with rfl | hz_ys
          · rfl
          · have h1 : key z < key y := hz.1 (key y) (List.mem_map_of_mem hy_zs)
            have h2 : key y ≤ key z := hy.1 (key z) (List.mem_map_of_mem hz_ys)
            exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
      subst hy_eq_z
      exact congrArg (y :: ·) (ih zs hp.cons_inv hy.2 hz.2)

/-- Time cost of `mergeSortByKey` is at most `n * ⌈log₂ n⌉ + n` (via
`Cslib.Algorithms.Lean.TimeM.mergeSort_time`). -/
theorem mergeSortByKey_time_le {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) :
    (mergeSortByKey key xs).time.time ≤ xs.length * Nat.clog 2 xs.length + xs.length := by
  let keyFin : Fin xs.length → K := fun i => key xs[i]
  let idxList : List (KeyedIdx keyFin) := (List.finRange xs.length).map KeyedIdx.mk
  have hlen : idxList.length = xs.length := by simp [idxList]
  have htime := TimeM.mergeSort_time idxList
  rw [hlen] at htime
  exact Nat.add_le_add_right htime xs.length

/-- Auxiliary space of `mergeSortByKey` is `2 * xs.length`. -/
@[simp]
theorem mergeSortByKey_space {α : Type u} {K : Type} [LinearOrder K]
    (key : α → K) (xs : List α) :
    (mergeSortByKey key xs).time.space = 2 * xs.length := by
  rfl

/-! ### Asymptotic Helpers Connecting `Nat.clog 2` and `Real.log` -/

/-- Upper bound `Nat.clog 2 n ≤ Real.log n / Real.log 2 + 1` for all `n ≥ 1`. -/
theorem nat_clog2_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two hgt
    have hpow : 2 ^ (Nat.clog 2 n - 1) < n := by
      have hlt : Nat.clog 2 n - 1 < Nat.clog 2 n := Nat.sub_lt hpos Nat.one_pos
      exact (Nat.lt_clog_iff_pow_lt one_lt_two).mp hlt
    have hpow_r : (2 : ℝ) ^ (Nat.clog 2 n - 1) < (n : ℝ) := by exact_mod_cast hpow
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lt : Real.log ((2 : ℝ) ^ (Nat.clog 2 n - 1)) < Real.log (n : ℝ) :=
      Real.log_lt_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog_lt
    have hdiv : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.log (n : ℝ) / Real.log 2 :=
      (lt_div_iff₀ hlog2_pos).mpr hlog_lt
    have hcast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith

/-- Any monotone bound of the form `a + b * n + c * n * ⌈log₂ n⌉` is `O(n * log n)` along
`Filter.atTop`. -/
theorem isBigO_linear_add_mul_clog2 (a b c : ℕ) :
    (fun n : ℕ => ((a + b * n + c * (n * Nat.clog 2 n) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := (a + b + c : ℝ) / Real.log 2 + (c : ℝ) / Real.log 2
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) hn_r
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hlogn_ge
  have hclog := nat_clog2_le_real_log hn1
  have h1_le_log : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr hlogn_ge
  have hn_le_nlog : (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / Real.log 2 := by
    have := mul_le_mul_of_nonneg_left h1_le_log (show (0 : ℝ) ≤ n by positivity)
    simpa [mul_div_assoc] using this
  have h1_le_nlog : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) / Real.log 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact this.trans hn_le_nlog
  have hnclog : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) := by
    calc (n : ℝ) * (Nat.clog 2 n : ℝ)
        ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 1) :=
          mul_le_mul_of_nonneg_left hclog (by positivity)
      _ ≤ (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + Real.log (n : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) := by ring
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  have ha : (a : ℝ) ≤ (a : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) := by
    simpa using mul_le_mul_of_nonneg_left h1_le_nlog (show (0 : ℝ) ≤ (a : ℝ) by positivity)
  have hb : (b : ℝ) * (n : ℝ) ≤ (b : ℝ) * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hn_le_nlog (by positivity)
  have hc : (c : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ)) ≤
      (c : ℝ) * (2 * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2)) :=
    mul_le_mul_of_nonneg_left hnclog (by positivity)
  have hCeq : C * ((n : ℝ) * Real.log (n : ℝ)) =
      ((a : ℝ) + (b : ℝ) + 2 * (c : ℝ)) * ((n : ℝ) * Real.log (n : ℝ) / Real.log 2) := by
    simp only [C]
    ring
  rw [hCeq]
  linarith

end Papers.arxiv_2207_07831
