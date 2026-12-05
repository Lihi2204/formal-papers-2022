module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayank Singhal, Suman Banerjee,
   "Envy\mbox{-}free Trip Planning in Group Trip Planning Query Problem", arXiv:2207.07836,
   https://arxiv.org/abs/2207.07836. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Envy-Free Group Trip Planning Queries (`arXiv:2207.07836`)

This module formalizes Section 2 (`main.tex:77-133`) of Singhal and Banerjee,
*"Envy-free Trip Planning in Group Trip Planning Query Problem"* (`arXiv:2207.07836`):

* Definition 1 (`main.tex:80-83`): Road networks as positively weighted connected simple graphs,
  directly reusing `SimpleGraph.WeightedGraph` and shortest-path distance `SimpleGraph.vertexDist`
  from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`.
* Definition 2 (`Def:GTP_Query`, `main.tex:87-98`, Eq. `Eq:Dist_4`): Group Trip Planning (GTP)
  query instances, individual and aggregated group distances, and GTP optimality.
* Definition 3 (`Ref:Def_Envy_Free_GTP`, `main.tex:103-118`, Eq. `Eq:3`): Envy-free GTP query
  instances, feasibility, optimal envy-free trips, maximum pairwise envy difference `d^ρ_max`, and
  the surrogate Minimum Additional Distance problem.
* `TimeSpaceCost`: an additive monoid pairing elementary step counts (`+`) and peak auxiliary cell
  usage (`max`) for `Cslib.Algorithms.Lean.TimeM`.

## Main definitions

* `Papers.arxiv_2207_07836.RoadNetwork`: connected positively weighted road network.
* `Papers.arxiv_2207_07836.shortestPathDist`: shortest-path distance in a road network.
* `Papers.arxiv_2207_07836.GTPInstance`: Group Trip Planning query problem instance.
* `Papers.arxiv_2207_07836.EnvyFreeGTPInstance`: Envy-free GTP query problem instance.
* `Papers.arxiv_2207_07836.GTPInstance.poiCombinations`: cartesian product `Q = ∏ i, V_i`.
* `Papers.arxiv_2207_07836.GTPInstance.individualDist`: individual distance `D^ρ_{u_i}`.
* `Papers.arxiv_2207_07836.GTPInstance.aggregatedDist`: aggregated group distance `D_U(ρ)`.
* `Papers.arxiv_2207_07836.EnvyFreeGTPInstance.IsEnvyFree`: pairwise envy bound `|D_i - D_j| ≤ D`.
* `Papers.arxiv_2207_07836.GTPInstance.maxEnvyDiff`: maximum pairwise distance gap `d^ρ_max`.
* `Papers.arxiv_2207_07836.EnvyFreeGTPInstance.minAdditionalDist`: minimum additional threshold
  distance `ε = d - D`.
* `Papers.arxiv_2207_07836.TimeSpaceCost`: time-and-peak-space cost monoid for `TimeM`.

## Main results

* `Papers.arxiv_2207_07836.GTPInstance.aggregatedDist_eq_sum_individualDist`: equivalence between
  Equation `Eq:Dist_4` and the sum of individual distances.
* `Papers.arxiv_2207_07836.GTPInstance.maxEnvyDiff_eq_sup'_powersetCard_two`: exact match with
  the unordered-pair maximum `main.tex:167` for `2 ≤ b`.
* `Papers.arxiv_2207_07836.EnvyFreeGTPInstance.withThreshold_feasibleSet_nonempty_iff`: exact
  characterization of the Minimum Additional Distance surrogate problem (`Eq:3`).
* `Papers.arxiv_2207_07836.EnvyFreeGTPInstance.card_feasibleSet_mono`: monotonicity of the
  feasible solution count in the threshold `D` (`main.tex:305`).
-/

public section

namespace Papers.arxiv_2207_07836

open Cslib.Algorithms.Lean

universe u v

/-! ### Definition 1: Road Network -/

/-- A road network `G(V, E, W)` (Definition 1, `main.tex:80-83`): a connected simple graph on vertex
set `V` with strictly positive real edge weights `W : Sym2 V → ℝ`. -/
abbrev RoadNetwork (V : Type u) := SimpleGraph.WeightedGraph V

/-- Shortest-path distance `dist(u, v)` between two POIs `u` and `v` in a road network `G`
(`main.tex:83`). -/
noncomputable def shortestPathDist {V : Type u} (G : RoadNetwork V) (u v : V) : ℝ :=
  SimpleGraph.vertexDist G.graph G.weight u v

section RoadNetworkAPI

variable {V : Type u} (G : RoadNetwork V)

/-- Shortest-path distance in a road network is nonnegative. -/
theorem shortestPathDist_nonneg (u v : V) : 0 ≤ shortestPathDist G u v :=
  SimpleGraph.vertexDist_nonneg G.weight_nonneg u v

/-- Shortest-path distance from any vertex to itself is `0`. -/
@[simp]
theorem shortestPathDist_self (u : V) : shortestPathDist G u u = 0 :=
  SimpleGraph.vertexDist_self G.weight_nonneg u

/-- Shortest-path distance in an undirected road network is symmetric. -/
theorem shortestPathDist_comm (u v : V) :
    shortestPathDist G u v = shortestPathDist G v u :=
  SimpleGraph.vertexDist_comm u v

/-- Shortest-path distance satisfies the triangle inequality. -/
theorem shortestPathDist_triangle (u v w : V) :
    shortestPathDist G u w ≤ shortestPathDist G u v + shortestPathDist G v w :=
  SimpleGraph.vertexDist_triangle G.weight_nonneg (G.connected u v) (G.connected v w)

/-- Shortest-path distance is bounded above by the length of any walk connecting `u` and `v`. -/
theorem shortestPathDist_le_walkLength {u v : V} (p : G.graph.Walk u v) :
    shortestPathDist G u v ≤ SimpleGraph.walkLength G.weight p :=
  SimpleGraph.vertexDist_le G.weight_nonneg p

/-- Shortest-path distance between adjacent vertices is bounded above by the edge weight. -/
theorem shortestPathDist_adj_le {u v : V} (h : G.graph.Adj u v) :
    shortestPathDist G u v ≤ G.weight s(u, v) :=
  SimpleGraph.vertexDist_adj_le G.weight_nonneg h

/-- On a finite road network, every pair of vertices is joined by a simple path whose length
equals the shortest-path distance. -/
theorem exists_shortest_path [Finite V] (u v : V) :
    ∃ p : G.graph.Walk u v, p.IsPath ∧ SimpleGraph.walkLength G.weight p = shortestPathDist G u v :=
  SimpleGraph.exists_isPath_walkLength_eq_vertexDist G.weight_nonneg (G.connected u v)

/-- On a finite road network with positive edge weights, distinct vertices have strictly positive
shortest-path distance. -/
theorem shortestPathDist_pos_of_ne [Finite V] {u v : V} (hne : u ≠ v) :
    0 < shortestPathDist G u v :=
  SimpleGraph.vertexDist_pos_of_ne G.weight_pos (G.connected u v) hne

/-- On a finite road network, shortest-path distance vanishes if and only if the vertices agree. -/
theorem shortestPathDist_eq_zero_iff [Finite V] {u v : V} :
    shortestPathDist G u v = 0 ↔ u = v :=
  SimpleGraph.vertexDist_eq_zero_iff G.weight_pos (G.connected u v)

end RoadNetworkAPI

/-! ### Definition 2: Group Trip Planning Query Problem -/

/-- A Group Trip Planning (GTP) query instance (Definition 2, `Def:GTP_Query`, `main.tex:87-89`):
a road network with vertices marked into `k` pairwise disjoint POI categories `V₁, …, V_k`,
together with the source and destination vertices of `b` group members. -/
@[ext]
structure GTPInstance (V : Type u) (k b : ℕ) where
  /-- The underlying connected road network `G(V, E, W)`. -/
  roadNetwork : RoadNetwork V
  /-- The `k` POI categories `V₁, …, V_k`. -/
  categories : Fin k → Finset V
  /-- Vertices belong to at most one category (`V_i ∩ V_j = ∅` for `i ≠ j`). -/
  categories_disjoint : Pairwise fun i j ↦ Disjoint (categories i) (categories j)
  /-- Source locations `v^s₁, …, v^s_b` of the `b` group members. -/
  sources : Fin b → V
  /-- Destination locations `v^d₁, …, v^d_b` of the `b` group members. -/
  destinations : Fin b → V

namespace GTPInstance

variable {V : Type u} {k b : ℕ} (I : GTPInstance V k b)

/-- The set `Q = V₁ × V₂ × ⋯ × V_k` of all valid POI combinations selecting one POI from each
category (`main.tex:154`). -/
def poiCombinations : Finset (Fin k → V) :=
  Fintype.piFinset I.categories

/-- Membership characterization for `poiCombinations`. -/
theorem mem_poiCombinations {ρ : Fin k → V} :
    ρ ∈ I.poiCombinations ↔ ∀ i : Fin k, ρ i ∈ I.categories i :=
  Fintype.mem_piFinset

/-- Cardinality of `Q` equals the product `∏ i, |V_i|` (`main.tex:154`). -/
theorem card_poiCombinations :
    I.poiCombinations.card = ∏ i : Fin k, (I.categories i).card :=
  Fintype.card_piFinset I.categories

/-- `Q` is nonempty if and only if every category `V_i` is nonempty. -/
theorem poiCombinations_nonempty_iff :
    I.poiCombinations.Nonempty ↔ ∀ i : Fin k, (I.categories i).Nonempty := by
  classical
  constructor
  · rintro ⟨ρ, hρ⟩ i
    exact ⟨ρ i, (I.mem_poiCombinations.mp hρ) i⟩
  · intro h
    exact ⟨fun i ↦ (h i).choose, I.mem_poiCombinations.mpr fun i ↦ (h i).choose_spec⟩

/-- Because the `k` categories are pairwise disjoint subsets of `V`, the sum of their sizes is at
most `|V|`. -/
theorem sum_card_categories_le [Fintype V] :
    ∑ i : Fin k, (I.categories i).card ≤ Fintype.card V := by
  classical
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ I.categories_disjoint hij)]
  exact Finset.card_le_univ _

/-- The shared inter-POI distance `∑_{i=1}^{k-1} dist(v_i, v_{i+1})` traveled together by all
group members along a POI tuple `ρ = (v_1, …, v_k)`. -/
noncomputable def sharedPOIDist (ρ : Fin k → V) : ℝ :=
  ∑ i : Fin (k - 1),
    shortestPathDist I.roadNetwork (ρ ⟨i.1, by omega⟩) (ρ ⟨i.1 + 1, by omega⟩)

/-- Expansion of `sharedPOIDist` as a finite sum of consecutive shortest-path distances. -/
theorem sharedPOIDist_eq (ρ : Fin k → V) :
    I.sharedPOIDist ρ = ∑ i : Fin (k - 1),
      shortestPathDist I.roadNetwork (ρ ⟨i.1, by omega⟩) (ρ ⟨i.1 + 1, by omega⟩) := by
  unfold sharedPOIDist
  rfl

/-- The shared inter-POI distance is nonnegative. -/
theorem sharedPOIDist_nonneg (ρ : Fin k → V) : 0 ≤ I.sharedPOIDist ρ :=
  Finset.sum_nonneg fun _ _ ↦ shortestPathDist_nonneg I.roadNetwork _ _

/-- The individual distance `D^ρ_{u_i}` traveled by group member `u_i` for POI combination
`ρ = (v_1, …, v_k)` (`main.tex:100, 192`). -/
noncomputable def individualDist (hk : 0 < k) (ρ : Fin k → V) (u : Fin b) : ℝ :=
  shortestPathDist I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩) +
    I.sharedPOIDist ρ +
    shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) (I.destinations u)

/-- Decomposition of `individualDist` into source leg, shared inter-POI segment, and destination
leg. -/
theorem individualDist_eq (hk : 0 < k) (ρ : Fin k → V) (u : Fin b) :
    I.individualDist hk ρ u =
      shortestPathDist I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩) +
        I.sharedPOIDist ρ +
        shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          (I.destinations u) := by
  unfold individualDist
  rfl

/-- Individual traveled distance is nonnegative. -/
theorem individualDist_nonneg (hk : 0 < k) (ρ : Fin k → V) (u : Fin b) :
    0 ≤ I.individualDist hk ρ u := by
  unfold individualDist
  linarith [shortestPathDist_nonneg I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩),
    I.sharedPOIDist_nonneg ρ,
    shortestPathDist_nonneg I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
      (I.destinations u)]

/-- The difference between two members' individual distances cancels the shared inter-POI segment
and depends only on the first and last POIs `v_1` and `v_k`. -/
theorem individualDist_sub_eq (hk : 0 < k) (ρ : Fin k → V) (u₁ u₂ : Fin b) :
    I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂ =
      (shortestPathDist I.roadNetwork (I.sources u₁) (ρ ⟨0, hk⟩) +
        shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          (I.destinations u₁)) -
      (shortestPathDist I.roadNetwork (I.sources u₂) (ρ ⟨0, hk⟩) +
        shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩)
          (I.destinations u₂)) := by
  unfold individualDist
  ring

/-- The total aggregated distance `D_U(ρ)` traveled by the group (Equation `Eq:Dist_4`,
`main.tex:92-94`). -/
noncomputable def aggregatedDist (hk : 0 < k) (ρ : Fin k → V) : ℝ :=
  (∑ u : Fin b, shortestPathDist I.roadNetwork (I.sources u) (ρ ⟨0, hk⟩)) +
    (b : ℝ) * I.sharedPOIDist ρ +
    (∑ u : Fin b,
      shortestPathDist I.roadNetwork (ρ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) (I.destinations u))

/-- Equation `Eq:Dist_4` equals the sum of individual distances `∑_{u ∈ U} D^ρ_u`
(`main.tex:194`). -/
theorem aggregatedDist_eq_sum_individualDist (hk : 0 < k) (ρ : Fin k → V) :
    I.aggregatedDist hk ρ = ∑ u : Fin b, I.individualDist hk ρ u := by
  unfold aggregatedDist individualDist
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Aggregated group distance is nonnegative. -/
theorem aggregatedDist_nonneg (hk : 0 < k) (ρ : Fin k → V) : 0 ≤ I.aggregatedDist hk ρ := by
  rw [I.aggregatedDist_eq_sum_individualDist hk ρ]
  exact Finset.sum_nonneg fun u _ ↦ I.individualDist_nonneg hk ρ u

/-- Optimality predicate for the classical Group Trip Planning Query Problem (Definition 2,
`main.tex:96-98`). -/
def IsOptimalGTP (hk : 0 < k) (ρ : Fin k → V) : Prop :=
  ρ ∈ I.poiCombinations ∧ ∀ ρ' ∈ I.poiCombinations, I.aggregatedDist hk ρ ≤ I.aggregatedDist hk ρ'

/-- Characterization of `IsOptimalGTP`. -/
theorem isOptimalGTP_iff (hk : 0 < k) (ρ : Fin k → V) :
    I.IsOptimalGTP hk ρ ↔
      ρ ∈ I.poiCombinations ∧
        ∀ ρ' ∈ I.poiCombinations, I.aggregatedDist hk ρ ≤ I.aggregatedDist hk ρ' := by
  unfold IsOptimalGTP
  rfl

/-- Maximum pairwise difference `d^ρ_max = max_{u_i, u_j ∈ U} |D^ρ_{u_i} - D^ρ_{u_j}|` between
individual distances (`main.tex:167`), equal to `0` when `b = 0`. -/
noncomputable def maxEnvyDiff (hk : 0 < k) (ρ : Fin k → V) : ℝ :=
  if hb : 0 < b then
    Finset.univ.sup' ⟨(⟨0, hb⟩, ⟨0, hb⟩), Finset.mem_univ _⟩
      fun p : Fin b × Fin b ↦ |I.individualDist hk ρ p.1 - I.individualDist hk ρ p.2|
  else 0

/-- `maxEnvyDiff` is nonnegative. -/
theorem maxEnvyDiff_nonneg (hk : 0 < k) (ρ : Fin k → V) : 0 ≤ I.maxEnvyDiff hk ρ := by
  unfold maxEnvyDiff
  split_ifs with hb
  · have h0 : (⟨0, hb⟩, ⟨0, hb⟩) ∈ (Finset.univ : Finset (Fin b × Fin b)) := Finset.mem_univ _
    have hle := Finset.le_sup'
      (f := fun p : Fin b × Fin b ↦ |I.individualDist hk ρ p.1 - I.individualDist hk ρ p.2|) h0
    simpa only [sub_self, abs_zero] using hle
  · exact le_rfl

/-- Every pair of members has distance gap bounded by `maxEnvyDiff`. -/
theorem abs_individualDist_sub_le_maxEnvyDiff (hk : 0 < k) (ρ : Fin k → V) (u₁ u₂ : Fin b) :
    |I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂| ≤ I.maxEnvyDiff hk ρ := by
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.2
  unfold maxEnvyDiff
  rw [dite_eq_left hb]
  exact Finset.le_sup'
    (f := fun p : Fin b × Fin b ↦ |I.individualDist hk ρ p.1 - I.individualDist hk ρ p.2|)
    (Finset.mem_univ (u₁, u₂))

/-- `maxEnvyDiff ≤ D` holds (for `0 ≤ D`) iff every pair of group members satisfies
`|D^ρ_{u_i} - D^ρ_{u_j}| ≤ D`. -/
theorem maxEnvyDiff_le_iff (hk : 0 < k) (ρ : Fin k → V) {D : ℝ} (hD : 0 ≤ D) :
    I.maxEnvyDiff hk ρ ≤ D ↔
      ∀ u₁ u₂ : Fin b, |I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂| ≤ D := by
  constructor
  · intro h u₁ u₂
    exact (I.abs_individualDist_sub_le_maxEnvyDiff hk ρ u₁ u₂).trans h
  · intro h
    unfold maxEnvyDiff
    split_ifs with hb
    · exact Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2
    · exact hD

/-- When `2 ≤ b`, `maxEnvyDiff` coincides with the maximum over unordered 2-element subsets
`{u_i, u_j} ∈ C(U, 2)` (`main.tex:167`), equivalently ordered pairs `i < j`. -/
theorem maxEnvyDiff_eq_sup'_lt (hk : 0 < k) (ρ : Fin k → V) (hb : 2 ≤ b) :
    I.maxEnvyDiff hk ρ =
      (Finset.univ.filter fun p : Fin b × Fin b ↦ p.1 < p.2).sup'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        fun p ↦ |I.individualDist hk ρ p.1 - I.individualDist hk ρ p.2| := by
  have hb0 : 0 < b := by omega
  unfold maxEnvyDiff
  rw [dite_eq_left hb0]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact Finset.le_sup'
        (f := fun q : Fin b × Fin b ↦ |I.individualDist hk ρ q.1 - I.individualDist hk ρ q.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩)
    · rw [heq, sub_self, abs_zero]
      have hmem : ((⟨0, by omega⟩ : Fin b), (⟨1, by omega⟩ : Fin b)) ∈
          Finset.univ.filter (fun q : Fin b × Fin b ↦ q.1 < q.2) := by simp
      exact (abs_nonneg _).trans (Finset.le_sup'
        (f := fun q : Fin b × Fin b ↦ |I.individualDist hk ρ q.1 - I.individualDist hk ρ q.2|)
        hmem)
    · rw [abs_sub_comm]
      exact Finset.le_sup'
        (f := fun q : Fin b × Fin b ↦ |I.individualDist hk ρ q.1 - I.individualDist hk ρ q.2|)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (p.2, p.1), hgt⟩)
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    exact Finset.le_sup'
      (f := fun q : Fin b × Fin b ↦ |I.individualDist hk ρ q.1 - I.individualDist hk ρ q.2|)
      (Finset.mem_univ p)

/-- When `2 ≤ b`, `maxEnvyDiff` is attained by a pair of distinct members with `u₁ < u₂`. -/
theorem exists_lt_abs_individualDist_sub_eq_maxEnvyDiff (hk : 0 < k) (ρ : Fin k → V) (hb : 2 ≤ b) :
    ∃ u₁ u₂ : Fin b, u₁ < u₂ ∧
      |I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂| = I.maxEnvyDiff hk ρ := by
  rw [I.maxEnvyDiff_eq_sup'_lt hk ρ hb]
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ.filter fun q : Fin b × Fin b ↦ q.1 < q.2)
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    (fun q ↦ |I.individualDist hk ρ q.1 - I.individualDist hk ρ q.2|)
  exact ⟨p.1, p.2, (Finset.mem_filter.mp hp).2, hpeq.symm⟩

/-- Minimum over all POI combinations `ρ ∈ Q` of the maximum pairwise distance gap `d^ρ_max`
(Equation `Eq:3`, `main.tex:239-241`). -/
noncomputable def minMaxEnvyDiff (hk : 0 < k) (hne : I.poiCombinations.Nonempty) : ℝ :=
  I.poiCombinations.inf' hne (I.maxEnvyDiff hk)

/-- Expression of `minMaxEnvyDiff` as `Finset.inf'` over `poiCombinations`. -/
theorem minMaxEnvyDiff_eq (hk : 0 < k) (hne : I.poiCombinations.Nonempty) :
    I.minMaxEnvyDiff hk hne = I.poiCombinations.inf' hne (I.maxEnvyDiff hk) := by
  unfold minMaxEnvyDiff
  rfl

/-- `minMaxEnvyDiff` is nonnegative. -/
theorem minMaxEnvyDiff_nonneg (hk : 0 < k) (hne : I.poiCombinations.Nonempty) :
    0 ≤ I.minMaxEnvyDiff hk hne :=
  Finset.le_inf' _ _ fun ρ _ ↦ I.maxEnvyDiff_nonneg hk ρ

/-- `minMaxEnvyDiff` lower-bounds `maxEnvyDiff` for every POI combination `ρ ∈ Q`. -/
theorem minMaxEnvyDiff_le (hk : 0 < k) (hne : I.poiCombinations.Nonempty) {ρ : Fin k → V}
    (hρ : ρ ∈ I.poiCombinations) : I.minMaxEnvyDiff hk hne ≤ I.maxEnvyDiff hk ρ :=
  Finset.inf'_le (I.maxEnvyDiff hk) hρ

/-- `minMaxEnvyDiff` is attained by some POI combination `ρ ∈ Q`. -/
theorem exists_mem_poiCombinations_maxEnvyDiff_eq_min (hk : 0 < k)
    (hne : I.poiCombinations.Nonempty) :
    ∃ ρ ∈ I.poiCombinations, I.maxEnvyDiff hk ρ = I.minMaxEnvyDiff hk hne := by
  obtain ⟨ρ, hρ, heq⟩ := Finset.exists_mem_eq_inf' hne (I.maxEnvyDiff hk)
  exact ⟨ρ, hρ, heq.symm⟩

end GTPInstance

/-! ### Definition 3: Envy-Free Group Trip Planning Query Problem -/

/-- An Envy-Free Group Trip Planning Query Problem instance (Definition 3, `Ref:Def_Envy_Free_GTP`,
`main.tex:103-116`): a GTP query instance together with a nonnegative threshold distance `D`. -/
@[ext]
structure EnvyFreeGTPInstance (V : Type u) (k b : ℕ) extends GTPInstance V k b where
  /-- Threshold distance `D ≥ 0` bounding pairwise individual distance differences. -/
  threshold : ℝ
  /-- The threshold distance is nonnegative. -/
  threshold_nonneg : 0 ≤ threshold

namespace EnvyFreeGTPInstance

variable {V : Type u} {k b : ℕ} (I : EnvyFreeGTPInstance V k b)

/-- A POI combination `ρ` satisfies the envy-freeness constraint for threshold `D` if
`|D^ρ_{u_i} - D^ρ_{u_j}| ≤ D` for every pair of group members `u_i, u_j ∈ U`
(`main.tex:104, 115`). -/
def IsEnvyFree (hk : 0 < k) (ρ : Fin k → V) : Prop :=
  ∀ u₁ u₂ : Fin b, |I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂| ≤ I.threshold

/-- Characterization of `IsEnvyFree`. -/
theorem isEnvyFree_iff (hk : 0 < k) (ρ : Fin k → V) :
    I.IsEnvyFree hk ρ ↔
      ∀ u₁ u₂ : Fin b, |I.individualDist hk ρ u₁ - I.individualDist hk ρ u₂| ≤ I.threshold := by
  unfold IsEnvyFree
  rfl

/-- Envy-freeness is equivalent to `d^ρ_max ≤ D`. -/
theorem isEnvyFree_iff_maxEnvyDiff_le (hk : 0 < k) (ρ : Fin k → V) :
    I.IsEnvyFree hk ρ ↔ I.maxEnvyDiff hk ρ ≤ I.threshold :=
  (I.toGTPInstance.maxEnvyDiff_le_iff hk ρ I.threshold_nonneg).symm

/-- The feasible solution set of an Envy-Free GTP instance: all POI combinations `ρ ∈ Q`
satisfying the envy-freeness constraint. -/
noncomputable def feasibleSet (hk : 0 < k) : Finset (Fin k → V) := by
  classical
  exact I.poiCombinations.filter (I.IsEnvyFree hk)

/-- Membership characterization for `feasibleSet`. -/
theorem mem_feasibleSet (hk : 0 < k) {ρ : Fin k → V} :
    ρ ∈ I.feasibleSet hk ↔ ρ ∈ I.poiCombinations ∧ I.IsEnvyFree hk ρ := by
  classical
  unfold feasibleSet
  simp only [Finset.mem_filter]

/-- If `b ≤ 1`, then every POI combination is automatically envy-free. -/
theorem isEnvyFree_of_card_le_one (hk : 0 < k) (hb : b ≤ 1) (ρ : Fin k → V) :
    I.IsEnvyFree hk ρ := by
  intro u₁ u₂
  have hEq : u₁ = u₂ := Fin.ext (by omega)
  rw [hEq, sub_self, abs_zero]
  exact I.threshold_nonneg

/-- If the feasible set is empty while `Q` is nonempty, then there must be at least `2` group
members. -/
theorem two_le_of_feasibleSet_eq_empty (hk : 0 < k) (hne : I.poiCombinations.Nonempty)
    (hempty : I.feasibleSet hk = ∅) : 2 ≤ b := by
  by_contra hlt
  have hb : b ≤ 1 := by omega
  obtain ⟨ρ, hρ⟩ := hne
  have hmem : ρ ∈ I.feasibleSet hk :=
    (I.mem_feasibleSet hk).mpr ⟨hρ, I.isEnvyFree_of_card_le_one hk hb ρ⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

/-- An optimal solution of the Envy-Free GTP Query Problem (Definition 3, `main.tex:103-116`):
a feasible POI combination `ρ*` minimizing the aggregated distance `D_U`. -/
def IsOptimalEnvyFree (hk : 0 < k) (ρ : Fin k → V) : Prop :=
  ρ ∈ I.feasibleSet hk ∧ ∀ ρ' ∈ I.feasibleSet hk, I.aggregatedDist hk ρ ≤ I.aggregatedDist hk ρ'

/-- Characterization of `IsOptimalEnvyFree`. -/
theorem isOptimalEnvyFree_iff (hk : 0 < k) (ρ : Fin k → V) :
    I.IsOptimalEnvyFree hk ρ ↔
      ρ ∈ I.feasibleSet hk ∧
        ∀ ρ' ∈ I.feasibleSet hk, I.aggregatedDist hk ρ ≤ I.aggregatedDist hk ρ' := by
  unfold IsOptimalEnvyFree
  rfl

/-- Whenever the feasible solution set is nonempty, an optimal Envy-Free GTP solution exists. -/
theorem exists_isOptimalEnvyFree (hk : 0 < k) (hfeas : (I.feasibleSet hk).Nonempty) :
    ∃ ρ : Fin k → V, I.IsOptimalEnvyFree hk ρ := by
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image (I.feasibleSet hk) (I.aggregatedDist hk) hfeas
  exact ⟨ρ, hρ, hmin⟩

/-- Replacing the threshold distance `D` by a new nonnegative threshold `D'`. -/
def withThreshold (D' : ℝ) (hD' : 0 ≤ D') : EnvyFreeGTPInstance V k b where
  toGTPInstance := I.toGTPInstance
  threshold := D'
  threshold_nonneg := hD'

/-- Increasing the threshold `D` enlarges the feasible solution set (`main.tex:305`). -/
theorem feasibleSet_mono_threshold (hk : 0 < k) {D' : ℝ} (hD' : 0 ≤ D') (hle : I.threshold ≤ D') :
    I.feasibleSet hk ⊆ (I.withThreshold D' hD').feasibleSet hk := by
  intro ρ hρ
  rw [mem_feasibleSet] at hρ ⊢
  refine ⟨hρ.1, fun u₁ u₂ ↦ (hρ.2 u₁ u₂).trans hle⟩

/-- Increasing the threshold `D` monotonically increases the number of feasible solutions
(`main.tex:305`). -/
theorem card_feasibleSet_mono (hk : 0 < k) {D' : ℝ} (hD' : 0 ≤ D') (hle : I.threshold ≤ D') :
    (I.feasibleSet hk).card ≤ ((I.withThreshold D' hD').feasibleSet hk).card :=
  Finset.card_le_card (I.feasibleSet_mono_threshold hk hD' hle)

/-- Feasibility is nonempty if and only if `minMaxEnvyDiff ≤ D`. -/
theorem feasibleSet_nonempty_iff_minMaxEnvyDiff_le (hk : 0 < k) (hne : I.poiCombinations.Nonempty) :
    (I.feasibleSet hk).Nonempty ↔ I.minMaxEnvyDiff hk hne ≤ I.threshold := by
  constructor
  · rintro ⟨ρ, hρ⟩
    obtain ⟨hQ, hef⟩ := (I.mem_feasibleSet hk).mp hρ
    exact (I.minMaxEnvyDiff_le hk hne hQ).trans ((I.isEnvyFree_iff_maxEnvyDiff_le hk ρ).mp hef)
  · intro hle
    obtain ⟨ρ, hQ, hEq⟩ := I.exists_mem_poiCombinations_maxEnvyDiff_eq_min hk hne
    refine ⟨ρ, (I.mem_feasibleSet hk).mpr ⟨hQ, ?_⟩⟩
    exact (I.isEnvyFree_iff_maxEnvyDiff_le hk ρ).mpr (hEq.le.trans hle)

/-- The minimum additional distance `ε = d - D` for the surrogate problem (`main.tex:118, 226,
239-245`). -/
noncomputable def minAdditionalDist (hk : 0 < k) (hne : I.poiCombinations.Nonempty) : ℝ :=
  I.minMaxEnvyDiff hk hne - I.threshold

/-- Expression of `minAdditionalDist` as `minMaxEnvyDiff - threshold`. -/
theorem minAdditionalDist_eq (hk : 0 < k) (hne : I.poiCombinations.Nonempty) :
    I.minAdditionalDist hk hne = I.minMaxEnvyDiff hk hne - I.threshold := by
  unfold minAdditionalDist
  rfl

/-- Conservation law `D + ε = d` (`main.tex:324`): the sum of the threshold and the minimum
additional distance equals `d = min_{ρ ∈ Q} d^ρ_max`, independent of `D`. -/
theorem threshold_add_minAdditionalDist (hk : 0 < k) (hne : I.poiCombinations.Nonempty) :
    I.threshold + I.minAdditionalDist hk hne = I.minMaxEnvyDiff hk hne := by
  unfold minAdditionalDist
  ring

/-- When the feasible solution set is empty, the minimum additional distance `ε` is strictly
positive. -/
theorem minAdditionalDist_pos_of_feasibleSet_eq_empty (hk : 0 < k)
    (hne : I.poiCombinations.Nonempty) (hempty : I.feasibleSet hk = ∅) :
    0 < I.minAdditionalDist hk hne := by
  have hnot : ¬ (I.feasibleSet hk).Nonempty := by simp [hempty]
  rw [I.feasibleSet_nonempty_iff_minMaxEnvyDiff_le hk hne, not_le] at hnot
  unfold minAdditionalDist
  linarith

/-- Exact characterization of the Minimum Additional Distance surrogate problem (`main.tex:118,
239-245`): adding `δ` to `D` (with `0 ≤ D + δ`) makes the feasible set nonempty if and only if
`ε ≤ δ`. -/
theorem withThreshold_feasibleSet_nonempty_iff (hk : 0 < k) (hne : I.poiCombinations.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ I.threshold + δ) :
    ((I.withThreshold (I.threshold + δ) hδ).feasibleSet hk).Nonempty ↔
      I.minAdditionalDist hk hne ≤ δ := by
  rw [(I.withThreshold (I.threshold + δ) hδ).feasibleSet_nonempty_iff_minMaxEnvyDiff_le hk hne]
  change I.minMaxEnvyDiff hk hne ≤ I.threshold + δ ↔ I.minMaxEnvyDiff hk hne - I.threshold ≤ δ
  constructor <;> intro h <;> linarith

end EnvyFreeGTPInstance

/-! ### Time and Peak-Space Cost Monoid for `Cslib.Algorithms.Lean.TimeM` -/

/-- Combined time and peak auxiliary space cost: sequential composition sums elementary time
operations and takes the maximum of peak auxiliary cell counts. -/
@[ext]
structure TimeSpaceCost where
  /-- Accumulated elementary operation count. -/
  time : ℕ
  /-- Peak auxiliary memory usage in scalar cells. -/
  peakSpace : ℕ
  deriving DecidableEq

namespace TimeSpaceCost

instance instZero : Zero TimeSpaceCost := ⟨⟨0, 0⟩⟩

instance instAdd : Add TimeSpaceCost :=
  ⟨fun a b ↦ ⟨a.time + b.time, max a.peakSpace b.peakSpace⟩⟩

instance instAddMonoid : AddMonoid TimeSpaceCost where
  add_assoc a b c := by
    ext
    · exact Nat.add_assoc a.time b.time c.time
    · exact max_assoc a.peakSpace b.peakSpace c.peakSpace
  zero_add a := by
    ext
    · exact Nat.zero_add a.time
    · exact Nat.zero_max a.peakSpace
  add_zero a := by
    ext
    · exact Nat.add_zero a.time
    · exact Nat.max_zero a.peakSpace
  nsmul := nsmulRec

/-- Zero `TimeSpaceCost` has time `0`. -/
@[simp]
theorem zero_time : (0 : TimeSpaceCost).time = 0 := rfl

/-- Zero `TimeSpaceCost` has peak space `0`. -/
@[simp]
theorem zero_peakSpace : (0 : TimeSpaceCost).peakSpace = 0 := rfl

/-- Time of sequential composition is the sum of times. -/
@[simp]
theorem add_time (a b : TimeSpaceCost) : (a + b).time = a.time + b.time := rfl

/-- Peak space of sequential composition is the maximum of peak spaces. -/
@[simp]
theorem add_peakSpace (a b : TimeSpaceCost) :
    (a + b).peakSpace = max a.peakSpace b.peakSpace := rfl

/-- Record `t` elementary time steps and `s` live auxiliary cells in `TimeM TimeSpaceCost`. -/
def step (t s : ℕ) : TimeM TimeSpaceCost Unit :=
  TimeM.tick ⟨t, s⟩

/-- Charge `live` simultaneously retained auxiliary cells during a subcomputation `m`. -/
def withSpace {α : Type u} (live : ℕ) (m : TimeM TimeSpaceCost α) : TimeM TimeSpaceCost α :=
  ⟨m.ret, ⟨m.time.time, live + m.time.peakSpace⟩⟩

/-- `withSpace` preserves the return value. -/
@[simp]
theorem ret_withSpace {α : Type u} (live : ℕ) (m : TimeM TimeSpaceCost α) :
    (withSpace live m).ret = m.ret := by
  unfold withSpace
  rfl

/-- `withSpace` preserves the time cost. -/
@[simp]
theorem time_withSpace {α : Type u} (live : ℕ) (m : TimeM TimeSpaceCost α) :
    (withSpace live m).time.time = m.time.time := by
  unfold withSpace
  rfl

/-- `withSpace` adds `live` to the subcomputation's peak space. -/
@[simp]
theorem peakSpace_withSpace {α : Type u} (live : ℕ) (m : TimeM TimeSpaceCost α) :
    (withSpace live m).time.peakSpace = live + m.time.peakSpace := by
  unfold withSpace
  rfl

/-- `step` returns unit. -/
@[simp]
theorem ret_step (t s : ℕ) : (step t s).ret = () := by
  unfold step
  rfl

/-- `step` incurs `t` time units. -/
@[simp]
theorem time_step (t s : ℕ) : (step t s).time.time = t := by
  unfold step
  rfl

/-- `step` records `s` auxiliary cells. -/
@[simp]
theorem peakSpace_step (t s : ℕ) : (step t s).time.peakSpace = s := by
  unfold step
  rfl

/-- Universe-polymorphic sequential composition for `TimeM TimeSpaceCost`. -/
def bindU {α : Type u} {β : Type v} (m : TimeM TimeSpaceCost α)
    (f : α → TimeM TimeSpaceCost β) : TimeM TimeSpaceCost β :=
  let r := f m.ret
  ⟨r.ret, m.time + r.time⟩

/-- `bindU` returns the continuation's result. -/
@[simp]
theorem ret_bindU {α : Type u} {β : Type v} (m : TimeM TimeSpaceCost α)
    (f : α → TimeM TimeSpaceCost β) :
    (bindU m f).ret = (f m.ret).ret := by
  unfold bindU
  rfl

/-- `bindU` sums the two time costs. -/
@[simp]
theorem time_bindU {α : Type u} {β : Type v} (m : TimeM TimeSpaceCost α)
    (f : α → TimeM TimeSpaceCost β) :
    (bindU m f).time.time = m.time.time + (f m.ret).time.time := by
  unfold bindU
  rfl

/-- `bindU` takes the maximum of the two peak space costs. -/
@[simp]
theorem peakSpace_bindU {α : Type u} {β : Type v} (m : TimeM TimeSpaceCost α)
    (f : α → TimeM TimeSpaceCost β) :
    (bindU m f).time.peakSpace = max m.time.peakSpace (f m.ret).time.peakSpace := by
  unfold bindU
  rfl

end TimeSpaceCost

end Papers.arxiv_2207_07836
