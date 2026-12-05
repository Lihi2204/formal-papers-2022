module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Geometry.Euclidean.Sphere.Ptolemy
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Core Definitions for Graph Optimization with Locational Uncertainty

This module defines the foundational mathematical objects for
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`),
Section 1 and Section 2.1:

- Symmetric edge-weight and metric costs `weightCost`, `graphCost` for a finite simple graph `G`
  embedded at vertex locations `u : V → M`.
- Finite uncertainty-set families `U : V → Finset M`, realizations `realizations U`, worst-case
  robust cost `robustCost` (`c(G)`), pairwise maximum distances `dmax` (`d^{max}_{ij}`), and
  deterministic worst-case-distance cost `costMax` (`c^{max}(G)`).
- General `Set`-valued uncertainty families `setDmax`, `setCostMax`, `setRobustCost` used for
  infinite uncertainty sets such as closed Euclidean balls (Section 2.3.5, Proposition 10),
  together with their exact agreement with the finite-set definitions.
- Ptolemaic metric spaces (`IsPtolemaic`), including the theorem that every real inner product
  space is Ptolemaic (via `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`).
- Geometric medians (`IsGeometricMedian`) and the abstract subgraph optimization family
  `SubgraphOptProblem` modeling the class `S` and its robust counterpart.
-/

public section

namespace Papers.arxiv_2206_08187

/-! ### 1. Symmetric Edge Weights and Graph Costs -/

section WeightCost

variable {V M : Type*}

/-- Lift a symmetric function `d : M → M → ℝ` along a vertex placement `u : V → M` to unordered
vertex pairs `Sym2 V`. -/
def sym2Weight (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ d (u i) (u j), fun i j ↦ hsym (u i) (u j)⟩

/-- Evaluation of `sym2Weight` on an unordered pair `s(i, j)`. -/
@[simp]
theorem sym2Weight_mk (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M) (i j : V) :
    sym2Weight d hsym u s(i, j) = d (u i) (u j) := by
  rfl

/-- Nonnegativity of `sym2Weight` for nonnegative symmetric weight functions. -/
theorem sym2Weight_nonneg {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    (hnonneg : ∀ x y, 0 ≤ d x y) (u : V → M) (e : Sym2 V) :
    0 ≤ sym2Weight d hsym u e := by
  induction e using Sym2.ind with
  | _ i j => exact hnonneg (u i) (u j)

/-- The total edge cost `c(u, G) = ∑_{{i,j} ∈ E[G]} d(u_i, u_j)` of a finite simple graph `G`
under vertex locations `u` and symmetric weight function `d`. -/
noncomputable def weightCost [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    (u : V → M) (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, sym2Weight d hsym u e

/-- Specialization of `weightCost` to a pseudometric space `(M, dist)`. -/
noncomputable def graphCost [Fintype V] [PseudoMetricSpace M] (u : V → M) (G : SimpleGraph V) :
    ℝ :=
  weightCost dist dist_comm u G

/-- Sum expansion of `weightCost` over `G.edgeFinset` for any `Fintype G.edgeSet` instance. -/
theorem weightCost_eq_sum [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    (u : V → M) (G : SimpleGraph V) [Fintype G.edgeSet] :
    weightCost d hsym u G = ∑ e ∈ G.edgeFinset, sym2Weight d hsym u e := by
  classical
  unfold weightCost
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Sum expansion of `graphCost` over `G.edgeFinset` for any `Fintype G.edgeSet` instance. -/
theorem graphCost_eq_sum [Fintype V] [PseudoMetricSpace M] (u : V → M) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    graphCost u G = ∑ e ∈ G.edgeFinset, sym2Weight dist dist_comm u e :=
  weightCost_eq_sum dist dist_comm u G

/-- Nonnegativity of `weightCost` for nonnegative symmetric weight functions. -/
theorem weightCost_nonneg [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    (hnonneg : ∀ x y, 0 ≤ d x y) (u : V → M) (G : SimpleGraph V) :
    0 ≤ weightCost d hsym u G := by
  classical
  rw [weightCost_eq_sum]
  exact Finset.sum_nonneg fun e _ ↦ sym2Weight_nonneg hsym hnonneg u e

/-- Nonnegativity of `graphCost`. -/
theorem graphCost_nonneg [Fintype V] [PseudoMetricSpace M] (u : V → M) (G : SimpleGraph V) :
    0 ≤ graphCost u G :=
  weightCost_nonneg dist_comm (fun _ _ ↦ dist_nonneg) u G

private theorem edgeFinset_bot_eq_empty [Fintype (⊥ : SimpleGraph V).edgeSet] :
    (⊥ : SimpleGraph V).edgeFinset = ∅ := by
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- The edge weight cost of the empty graph `⊥` is `0`. -/
@[simp]
theorem weightCost_bot [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M) :
    weightCost d hsym u (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [weightCost_eq_sum, edgeFinset_bot_eq_empty, Finset.sum_empty]

/-- The metric graph cost of the empty graph `⊥` is `0`. -/
@[simp]
theorem graphCost_bot [Fintype V] [PseudoMetricSpace M] (u : V → M) :
    graphCost u (⊥ : SimpleGraph V) = 0 :=
  weightCost_bot dist dist_comm u

/-- `weightCost` depends only on the vertex locations on the support of `G`. -/
theorem weightCost_congr_on_support [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    {u v : V → M} {G : SimpleGraph V} (h : ∀ x ∈ G.support, u x = v x) :
    weightCost d hsym u G = weightCost d hsym v G := by
  classical
  rw [weightCost_eq_sum, weightCost_eq_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hadj : G.Adj i j := by simpa [SimpleGraph.mem_edgeFinset] using he
    have hi : i ∈ G.support := ⟨j, hadj⟩
    have hj : j ∈ G.support := ⟨i, hadj.symm⟩
    simp [h i hi, h j hj]

/-- `graphCost` depends only on the vertex locations on the support of `G`. -/
theorem graphCost_congr_on_support [Fintype V] [PseudoMetricSpace M] {u v : V → M}
    {G : SimpleGraph V} (h : ∀ x ∈ G.support, u x = v x) :
    graphCost u G = graphCost v G :=
  weightCost_congr_on_support dist_comm h

/-- Monotonicity of `weightCost` with respect to subgraph inclusion. -/
theorem weightCost_mono [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    (hnonneg : ∀ x y, 0 ≤ d x y) (u : V → M) {G H : SimpleGraph V} (hGH : G ≤ H) :
    weightCost d hsym u G ≤ weightCost d hsym u H := by
  classical
  rw [weightCost_eq_sum, weightCost_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ sym2Weight_nonneg hsym hnonneg u e
  intro e he
  rw [SimpleGraph.mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono hGH he

/-- Monotonicity of `graphCost` with respect to subgraph inclusion. -/
theorem graphCost_mono [Fintype V] [PseudoMetricSpace M] (u : V → M) {G H : SimpleGraph V}
    (hGH : G ≤ H) : graphCost u G ≤ graphCost u H :=
  weightCost_mono dist_comm (fun _ _ ↦ dist_nonneg) u hGH

private theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∩ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnonneg : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg hf
  linarith

/-- Subadditivity of `weightCost` under graph union. -/
theorem weightCost_sup_le [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    (hnonneg : ∀ x y, 0 ≤ d x y) (u : V → M) (G H : SimpleGraph V) :
    weightCost d hsym u (G ⊔ H) ≤ weightCost d hsym u G + weightCost d hsym u H := by
  classical
  have hedge : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [weightCost_eq_sum, weightCost_eq_sum, weightCost_eq_sum, hedge]
  exact sum_union_le_of_nonneg fun e _ ↦ sym2Weight_nonneg hsym hnonneg u e

/-- Additivity of `weightCost` for edge-disjoint graphs. -/
theorem weightCost_sup_of_disjoint_edges [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    (u : V → M) {G H : SimpleGraph V} (hdisj : Disjoint G.edgeSet H.edgeSet) :
    weightCost d hsym u (G ⊔ H) = weightCost d hsym u G + weightCost d hsym u H := by
  classical
  have hedge : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  have hdisjF : Disjoint G.edgeFinset H.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heH
    rw [SimpleGraph.mem_edgeFinset] at heG heH
    exact Set.disjoint_left.mp hdisj heG heH
  rw [weightCost_eq_sum, weightCost_eq_sum, weightCost_eq_sum, hedge, Finset.sum_union hdisjF]

/-- Metric cost of a single-edge graph `{i, j}` with `i ≠ j`. -/
theorem graphCost_edge_eq [Fintype V] [PseudoMetricSpace M] (u : V → M) {i j : V} (hij : i ≠ j) :
    graphCost u (SimpleGraph.fromEdgeSet {s(i, j)}) = dist (u i) (u j) := by
  classical
  have hedge : (SimpleGraph.fromEdgeSet {s(i, j)}).edgeFinset = {s(i, j)} := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    simpa [Sym2.mk_isDiag_iff] using hij
  rw [graphCost_eq_sum, hedge, Finset.sum_singleton, sym2Weight_mk]

end WeightCost

/-! ### 2. Finite Uncertainty Sets, Worst-Case Distances, and Robust Costs -/

section FiniteUncertainty

variable {V M : Type*}

/-- A vertex placement `u : V → M` is a realization of `U : V → Finset M` if `u i ∈ U i` for every
vertex `i`. -/
def IsRealization (U : V → Finset M) (u : V → M) : Prop :=
  ∀ i, u i ∈ U i

/-- Characterization of `IsRealization`. -/
theorem isRealization_iff (U : V → Finset M) (u : V → M) :
    IsRealization U u ↔ ∀ i, u i ∈ U i :=
  Iff.rfl

/-- The finite set of all realizations `u ∈ ∏ i, U i`. -/
noncomputable def realizations [Fintype V] (U : V → Finset M) : Finset (V → M) := by
  classical
  exact Fintype.piFinset U

/-- Membership in `realizations U` characterizes `IsRealization U`. -/
theorem mem_realizations_iff [Fintype V] (U : V → Finset M) (u : V → M) :
    u ∈ realizations U ↔ IsRealization U u := by
  classical
  simp [realizations, IsRealization]

/-- When every `U i` is nonempty, the finite product `realizations U` is nonempty. -/
theorem realizations_nonempty [Fintype V] {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) :
    (realizations U).Nonempty := by
  classical
  refine ⟨fun i ↦ (hU i).choose, ?_⟩
  rw [mem_realizations_iff, isRealization_iff]
  intro i
  exact (hU i).choose_spec

/-- The maximum pairwise symmetric weight between two finite nonempty uncertainty sets `A` and
`B`. -/
noncomputable def maxWeightPair (d : M → M → ℝ) (A B : Finset M) : ℝ :=
  if h : (A ×ˢ B).Nonempty then
    (A ×ˢ B).sup' h (fun p ↦ d p.1 p.2)
  else
    0

/-- The maximum pairwise distance `d^{max}_{ij} = max_{x ∈ U_i, y ∈ U_j} d(x, y)` between
uncertainty sets `U i` and `U j`. -/
noncomputable def dmax [PseudoMetricSpace M] (U : V → Finset M) (i j : V) : ℝ :=
  maxWeightPair dist (U i) (U j)

/-- Any pair `(x, y) ∈ A × B` has weight at most `maxWeightPair d A B`. -/
theorem le_maxWeightPair {d : M → M → ℝ} {A B : Finset M} {x y : M}
    (hx : x ∈ A) (hy : y ∈ B) : d x y ≤ maxWeightPair d A B := by
  have hmem : (x, y) ∈ A ×ˢ B := Finset.mem_product.mpr ⟨hx, hy⟩
  have hne : (A ×ˢ B).Nonempty := ⟨(x, y), hmem⟩
  rw [maxWeightPair, dite_eq_left hne]
  exact Finset.le_sup' (fun p : M × M ↦ d p.1 p.2) hmem

/-- Upper-bound characterization of `maxWeightPair d A B` for nonempty finsets `A` and `B`. -/
theorem maxWeightPair_le_iff {d : M → M → ℝ} {A B : Finset M}
    (hA : A.Nonempty) (hB : B.Nonempty) {r : ℝ} :
    maxWeightPair d A B ≤ r ↔ ∀ x ∈ A, ∀ y ∈ B, d x y ≤ r := by
  have hne : (A ×ˢ B).Nonempty := hA.product hB
  rw [maxWeightPair, dite_eq_left hne, Finset.sup'_le_iff]
  constructor
  · intro h x hx y hy
    exact h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  · intro h p hp
    rcases Finset.mem_product.mp hp with ⟨hx, hy⟩
    exact h p.1 hx p.2 hy

/-- Attainment of `maxWeightPair d A B` on nonempty finsets `A` and `B`. -/
theorem exists_maxWeightPair_attained (d : M → M → ℝ) {A B : Finset M}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, d x y = maxWeightPair d A B := by
  have hne : (A ×ˢ B).Nonempty := hA.product hB
  rw [maxWeightPair, dite_eq_left hne]
  obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.exists_mem_eq_sup' hne (fun p : M × M ↦ d p.1 p.2)
  rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
  exact ⟨x, hx, y, hy, heq.symm⟩

/-- Symmetry of `maxWeightPair` for symmetric weight functions. -/
theorem maxWeightPair_comm {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x) (A B : Finset M) :
    maxWeightPair d A B = maxWeightPair d B A := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · apply le_antisymm
      · rw [maxWeightPair_le_iff hA hB]
        intro x hx y hy
        rw [hsym]
        exact le_maxWeightPair hy hx
      · rw [maxWeightPair_le_iff hB hA]
        intro y hy x hx
        rw [hsym]
        exact le_maxWeightPair hx hy
    · have hB' : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      simp [maxWeightPair, hB']
  · have hA' : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [maxWeightPair, hA']

/-- Nonnegativity of `maxWeightPair` for nonnegative weight functions. -/
theorem maxWeightPair_nonneg {d : M → M → ℝ} (hnonneg : ∀ x y, 0 ≤ d x y) (A B : Finset M) :
    0 ≤ maxWeightPair d A B := by
  by_cases h : (A ×ˢ B).Nonempty
  · obtain ⟨⟨x, y⟩, hxy⟩ := h
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    exact (hnonneg x y).trans (le_maxWeightPair hx hy)
  · simp [maxWeightPair, h]

/-- Every pair `(x, y) ∈ U i × U j` has distance at most `dmax U i j`. -/
theorem dist_le_dmax [PseudoMetricSpace M] {U : V → Finset M} {i j : V} {x y : M}
    (hx : x ∈ U i) (hy : y ∈ U j) : dist x y ≤ dmax U i j :=
  le_maxWeightPair hx hy

/-- Upper-bound characterization of `dmax U i j`. -/
theorem dmax_le_iff [PseudoMetricSpace M] {U : V → Finset M} {i j : V}
    (hi : (U i).Nonempty) (hj : (U j).Nonempty) {r : ℝ} :
    dmax U i j ≤ r ↔ ∀ x ∈ U i, ∀ y ∈ U j, dist x y ≤ r :=
  maxWeightPair_le_iff hi hj

/-- Attainment of `dmax U i j` on nonempty uncertainty sets `U i` and `U j`. -/
theorem exists_dmax_attained [PseudoMetricSpace M] (U : V → Finset M) {i j : V}
    (hi : (U i).Nonempty) (hj : (U j).Nonempty) :
    ∃ x ∈ U i, ∃ y ∈ U j, dist x y = dmax U i j :=
  exists_maxWeightPair_attained dist hi hj

/-- Symmetry of `dmax`. -/
theorem dmax_comm [PseudoMetricSpace M] (U : V → Finset M) (i j : V) :
    dmax U i j = dmax U j i :=
  maxWeightPair_comm dist_comm (U i) (U j)

/-- Nonnegativity of `dmax`. -/
theorem dmax_nonneg [PseudoMetricSpace M] (U : V → Finset M) (i j : V) :
    0 ≤ dmax U i j :=
  maxWeightPair_nonneg (fun _ _ ↦ dist_nonneg) (U i) (U j)

/-- The worst-case-distance cost `c^{max}(G) = ∑_{{i,j} ∈ E[G]} d^{max}_{ij}` for a general
symmetric weight `d`. -/
noncomputable def weightCostMax [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    (U : V → Finset M) (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun i j ↦ maxWeightPair d (U i) (U j),
      fun i j ↦ maxWeightPair_comm hsym (U i) (U j)⟩ e

/-- The worst-case-distance cost `c^{max}(G) = ∑_{{i,j} ∈ E[G]} d^{max}_{ij}` in a pseudometric
space. -/
noncomputable def costMax [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) (G : SimpleGraph V) :
    ℝ :=
  weightCostMax dist dist_comm U G

/-- Sum expansion of `costMax` over `G.edgeFinset` for any `Fintype G.edgeSet` instance. -/
theorem costMax_eq_sum [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    costMax U G = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨dmax U, dmax_comm U⟩ e := by
  classical
  unfold costMax weightCostMax
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Nonnegativity of `costMax`. -/
theorem costMax_nonneg [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) (G : SimpleGraph V) :
    0 ≤ costMax U G := by
  classical
  rw [costMax_eq_sum]
  refine Finset.sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact dmax_nonneg U i j

/-- The worst-case-distance cost of the empty graph `⊥` is `0`. -/
@[simp]
theorem costMax_bot [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) :
    costMax U (⊥ : SimpleGraph V) = 0 := by
  classical
  rw [costMax_eq_sum, edgeFinset_bot_eq_empty, Finset.sum_empty]

/-- Monotonicity of `costMax` under subgraph inclusion. -/
theorem costMax_mono [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) {G H : SimpleGraph V}
    (hGH : G ≤ H) : costMax U G ≤ costMax U H := by
  classical
  rw [costMax_eq_sum, costMax_eq_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ ↦ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hGH he
  · induction e using Sym2.ind with
    | _ i j => exact dmax_nonneg U i j

/-- Subadditivity of `costMax` under graph union. -/
theorem costMax_sup_le [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) (G H : SimpleGraph V) :
    costMax U (G ⊔ H) ≤ costMax U G + costMax U H := by
  classical
  have hedge : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  rw [costMax_eq_sum, costMax_eq_sum, costMax_eq_sum, hedge]
  refine sum_union_le_of_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact dmax_nonneg U i j

/-- Additivity of `costMax` for edge-disjoint graphs. -/
theorem costMax_sup_of_disjoint_edges [Fintype V] [PseudoMetricSpace M] (U : V → Finset M)
    {G H : SimpleGraph V} (hdisj : Disjoint G.edgeSet H.edgeSet) :
    costMax U (G ⊔ H) = costMax U G + costMax U H := by
  classical
  have hedge : (G ⊔ H).edgeFinset = G.edgeFinset ∪ H.edgeFinset := by
    ext e
    simp [SimpleGraph.mem_edgeFinset]
  have hdisjF : Disjoint G.edgeFinset H.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heH
    rw [SimpleGraph.mem_edgeFinset] at heG heH
    exact Set.disjoint_left.mp hdisj heG heH
  rw [costMax_eq_sum, costMax_eq_sum, costMax_eq_sum, hedge, Finset.sum_union hdisjF]

/-- Worst-case-distance cost of a single-edge graph `{i, j}` with `i ≠ j`. -/
theorem costMax_edge_eq [Fintype V] [PseudoMetricSpace M] (U : V → Finset M) {i j : V}
    (hij : i ≠ j) :
    costMax U (SimpleGraph.fromEdgeSet {s(i, j)}) = dmax U i j := by
  classical
  have hedge : (SimpleGraph.fromEdgeSet {s(i, j)}).edgeFinset = {s(i, j)} := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Set.mem_singleton_iff, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    simpa [Sym2.mk_isDiag_iff] using hij
  rw [costMax_eq_sum, hedge, Finset.sum_singleton, Sym2.lift_mk]

/-- The robust worst-case cost `c(G) = max_{u ∈ U} c(u, G)` under a symmetric weight function `d`.
-/
noncomputable def weightRobustCost [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    (U : V → Finset M) (G : SimpleGraph V) : ℝ :=
  if h : (realizations U).Nonempty then
    (realizations U).sup' h (fun u ↦ weightCost d hsym u G)
  else
    0

/-- The robust worst-case cost `c(G) = max_{u ∈ U} c(u, G)` in a pseudometric space. -/
noncomputable def robustCost [Fintype V] [PseudoMetricSpace M]
    (U : V → Finset M) (G : SimpleGraph V) : ℝ :=
  weightRobustCost dist dist_comm U G

/-- Any realization `u` has cost at most `weightRobustCost`. -/
theorem weightCost_le_weightRobustCost [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    {U : V → Finset M} {u : V → M} (hu : IsRealization U u) (G : SimpleGraph V) :
    weightCost d hsym u G ≤ weightRobustCost d hsym U G := by
  have hmem : u ∈ realizations U := (mem_realizations_iff U u).mpr hu
  have hne : (realizations U).Nonempty := ⟨u, hmem⟩
  rw [weightRobustCost, dite_eq_left hne]
  exact Finset.le_sup' (fun v ↦ weightCost d hsym v G) hmem

/-- Any realization `u` has metric graph cost at most `robustCost U G`. -/
theorem graphCost_le_robustCost [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    {u : V → M} (hu : IsRealization U u) (G : SimpleGraph V) :
    graphCost u G ≤ robustCost U G :=
  weightCost_le_weightRobustCost dist_comm hu G

/-- Upper-bound characterization of `weightRobustCost`. -/
theorem weightRobustCost_le_iff [Fintype V] {d : M → M → ℝ} (hsym : ∀ x y, d x y = d y x)
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) {r : ℝ} :
    weightRobustCost d hsym U G ≤ r ↔ ∀ u, IsRealization U u → weightCost d hsym u G ≤ r := by
  have hne := realizations_nonempty hU
  rw [weightRobustCost, dite_eq_left hne, Finset.sup'_le_iff]
  simp only [mem_realizations_iff]

/-- Upper-bound characterization of `robustCost`. -/
theorem robustCost_le_iff [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) {r : ℝ} :
    robustCost U G ≤ r ↔ ∀ u, IsRealization U u → graphCost u G ≤ r :=
  weightRobustCost_le_iff dist_comm hU G

/-- Attainment of `weightRobustCost` by some realization `u`. -/
theorem exists_weightRobustCost_attained [Fintype V] (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x)
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) :
    ∃ u, IsRealization U u ∧ weightCost d hsym u G = weightRobustCost d hsym U G := by
  have hne := realizations_nonempty hU
  rw [weightRobustCost, dite_eq_left hne]
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup' hne (fun v ↦ weightCost d hsym v G)
  exact ⟨u, (mem_realizations_iff U u).mp hu, heq.symm⟩

/-- Attainment of `robustCost` by some realization `u`. -/
theorem exists_robustCost_attained [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) :
    ∃ u, IsRealization U u ∧ graphCost u G = robustCost U G :=
  exists_weightRobustCost_attained dist dist_comm hU G

/-- Nonnegativity of `robustCost`. -/
theorem robustCost_nonneg [Fintype V] [PseudoMetricSpace M]
    (U : V → Finset M) (G : SimpleGraph V) :
    0 ≤ robustCost U G := by
  by_cases h : (realizations U).Nonempty
  · obtain ⟨u, hu⟩ := h
    have hreal : IsRealization U u := (mem_realizations_iff U u).mp hu
    exact (graphCost_nonneg u G).trans (graphCost_le_robustCost hreal G)
  · simp [robustCost, weightRobustCost, h]

/-- The robust cost of the empty graph `⊥` is `0`. -/
@[simp]
theorem robustCost_bot [Fintype V] [PseudoMetricSpace M] {U : V → Finset M} :
    robustCost U (⊥ : SimpleGraph V) = 0 := by
  by_cases h : (realizations U).Nonempty
  · apply le_antisymm
    · rw [robustCost, weightRobustCost, dite_eq_left h, Finset.sup'_le_iff]
      intro u _
      simp
    · exact robustCost_nonneg U ⊥
  · simp [robustCost, weightRobustCost, h]

/-- Monotonicity of `robustCost` under subgraph inclusion. -/
theorem robustCost_mono [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) {G H : SimpleGraph V} (hGH : G ≤ H) :
    robustCost U G ≤ robustCost U H := by
  rw [robustCost_le_iff hU]
  intro u hu
  exact (graphCost_mono u hGH).trans (graphCost_le_robustCost hu H)

/-- Every realization's graph cost is bounded above by `costMax U G`. -/
theorem graphCost_le_costMax [Fintype V] [PseudoMetricSpace M] {U : V → Finset M} {u : V → M}
    (hu : IsRealization U u) (G : SimpleGraph V) :
    graphCost u G ≤ costMax U G := by
  classical
  rw [graphCost_eq_sum, costMax_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact dist_le_dmax (hu i) (hu j)

/-- The robust cost `c(G)` is always at most `c^{max}(G)`. -/
theorem robustCost_le_costMax [Fintype V] [PseudoMetricSpace M] {U : V → Finset M}
    (hU : ∀ i, (U i).Nonempty) (G : SimpleGraph V) :
    robustCost U G ≤ costMax U G := by
  rw [robustCost_le_iff hU]
  intro u hu
  exact graphCost_le_costMax hu G

/-- Additivity of `robustCost` for vertex-disjoint (disjoint-support) subgraphs. -/
theorem robustCost_sup_of_disjoint_support [Fintype V] [PseudoMetricSpace M]
    {U : V → Finset M} (hU : ∀ i, (U i).Nonempty) {G H : SimpleGraph V}
    (hdisj : Disjoint G.support H.support) :
    robustCost U (G ⊔ H) = robustCost U G + robustCost U H := by
  classical
  have hedgeDisj : Disjoint G.edgeSet H.edgeSet := by
    rw [Set.disjoint_left]
    intro e heG heH
    induction e using Sym2.ind with
    | _ i j =>
      have hiG : i ∈ G.support := ⟨j, heG⟩
      have hiH : i ∈ H.support := ⟨j, heH⟩
      exact Set.disjoint_left.mp hdisj hiG hiH
  apply le_antisymm
  · rw [robustCost_le_iff hU]
    intro u hu
    rw [graphCost, weightCost_sup_of_disjoint_edges dist_comm u hedgeDisj]
    exact add_le_add (graphCost_le_robustCost hu G) (graphCost_le_robustCost hu H)
  · obtain ⟨uG, huG, hEqG⟩ := exists_robustCost_attained hU G
    obtain ⟨uH, huH, hEqH⟩ := exists_robustCost_attained hU H
    let u : V → M := fun v ↦ if v ∈ G.support then uG v else uH v
    have hu : IsRealization U u := by
      intro v
      by_cases hv : v ∈ G.support <;> simp [u, hv, huG v, huH v]
    have hEqG' : graphCost u G = graphCost uG G :=
      graphCost_congr_on_support fun v hv ↦ by simp [u, hv]
    have hEqH' : graphCost u H = graphCost uH H :=
      graphCost_congr_on_support fun v hv ↦ by
        have hvG : v ∉ G.support := Set.disjoint_right.mp hdisj hv
        simp [u, hvG]
    calc robustCost U G + robustCost U H
        = graphCost uG G + graphCost uH H := by rw [hEqG, hEqH]
      _ = graphCost u G + graphCost u H := by rw [hEqG', hEqH']
      _ = graphCost u (G ⊔ H) :=
          (weightCost_sup_of_disjoint_edges dist_comm u hedgeDisj).symm
      _ ≤ robustCost U (G ⊔ H) := graphCost_le_robustCost hu (G ⊔ H)

/-- Averaging bound: for any finite nonempty family of realizations `f : Ω → V → M`, the average
graph cost over `Ω` is at most `robustCost U G`. -/
theorem avg_graphCost_le_robustCost [Fintype V] [PseudoMetricSpace M] {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {U : V → Finset M} (f : Ω → V → M) (hf : ∀ ω, IsRealization U (f ω))
    (G : SimpleGraph V) :
    (∑ ω : Ω, graphCost (f ω) G) / (Fintype.card Ω : ℝ) ≤ robustCost U G := by
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hpos]
  calc ∑ ω : Ω, graphCost (f ω) G
      ≤ ∑ _ω : Ω, robustCost U G :=
        Finset.sum_le_sum fun ω _ ↦ graphCost_le_robustCost (hf ω) G
    _ = robustCost U G * (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end FiniteUncertainty

/-! ### 3. General `Set`-Valued Uncertainty Sets (for Closed Balls and Infinite Sets) -/

section SetUncertainty

variable {V M : Type*} [PseudoMetricSpace M]

/-- A placement `u : V → M` lies in the `Set`-valued uncertainty family `U : V → Set M`. -/
def IsSetRealization (U : V → Set M) (u : V → M) : Prop :=
  ∀ i, u i ∈ U i

omit [PseudoMetricSpace M] in
/-- Characterization of `IsSetRealization`. -/
theorem isSetRealization_iff (U : V → Set M) (u : V → M) :
    IsSetRealization U u ↔ ∀ i, u i ∈ U i :=
  Iff.rfl

/-- Maximum pairwise distance between `Set`-valued uncertainty sets `U i` and `U j`, defined via
`sSup`. -/
noncomputable def setDmax (U : V → Set M) (i j : V) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ U i, ∃ y ∈ U j, dist x y = r}

/-- Symmetry of `setDmax`. -/
theorem setDmax_comm (U : V → Set M) (i j : V) : setDmax U i j = setDmax U j i := by
  unfold setDmax
  congr 1
  ext r
  constructor <;> rintro ⟨x, hx, y, hy, rfl⟩
  · exact ⟨y, hy, x, hx, dist_comm y x⟩
  · exact ⟨y, hy, x, hx, dist_comm y x⟩

/-- Any pair `(x, y) ∈ U i × U j` has distance at most `setDmax U i j` when pairwise distances are
bounded above. -/
theorem dist_le_setDmax {U : V → Set M} {i j : V}
    (hbdd : BddAbove {r : ℝ | ∃ x ∈ U i, ∃ y ∈ U j, dist x y = r})
    {x y : M} (hx : x ∈ U i) (hy : y ∈ U j) :
    dist x y ≤ setDmax U i j :=
  le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

/-- Upper bound on `setDmax U i j` for nonempty uncertainty sets `U i` and `U j`. -/
theorem setDmax_le {U : V → Set M} {i j : V} (hi : (U i).Nonempty) (hj : (U j).Nonempty)
    {r : ℝ} (h : ∀ x ∈ U i, ∀ y ∈ U j, dist x y ≤ r) :
    setDmax U i j ≤ r := by
  obtain ⟨x, hx⟩ := hi
  obtain ⟨y, hy⟩ := hj
  refine csSup_le ⟨dist x y, x, hx, y, hy, rfl⟩ ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Worst-case-distance cost `c^{max}(G)` for `Set`-valued uncertainty sets. -/
noncomputable def setCostMax [Fintype V] (U : V → Set M) (G : SimpleGraph V) : ℝ := by
  classical
  exact ∑ e ∈ G.edgeFinset, Sym2.lift ⟨setDmax U, setDmax_comm U⟩ e

/-- Sum expansion of `setCostMax` over `G.edgeFinset`. -/
theorem setCostMax_eq_sum [Fintype V] (U : V → Set M) (G : SimpleGraph V) [Fintype G.edgeSet] :
    setCostMax U G = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨setDmax U, setDmax_comm U⟩ e := by
  classical
  unfold setCostMax
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- Robust worst-case cost `c(G) = sup_{u ∈ ∏ U_i} c(u, G)` for `Set`-valued uncertainty sets. -/
noncomputable def setRobustCost [Fintype V] (U : V → Set M) (G : SimpleGraph V) : ℝ :=
  sSup {r : ℝ | ∃ u, IsSetRealization U u ∧ graphCost u G = r}

/-- Any set-realization has graph cost at most `setRobustCost U G` when costs are bounded above. -/
theorem graphCost_le_setRobustCost [Fintype V] {U : V → Set M} {G : SimpleGraph V}
    (hbdd : BddAbove {r : ℝ | ∃ u, IsSetRealization U u ∧ graphCost u G = r})
    {u : V → M} (hu : IsSetRealization U u) :
    graphCost u G ≤ setRobustCost U G :=
  le_csSup hbdd ⟨u, hu, rfl⟩

/-- Agreement between `setDmax` and `dmax` on finite nonempty uncertainty sets. -/
theorem setDmax_coe_eq_dmax (U : V → Finset M) {i j : V}
    (hi : (U i).Nonempty) (hj : (U j).Nonempty) :
    setDmax (fun k ↦ (U k : Set M)) i j = dmax U i j := by
  apply le_antisymm
  · exact setDmax_le hi hj fun x hx y hy ↦ dist_le_dmax hx hy
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_dmax_attained U hi hj
    rw [← hxy]
    refine dist_le_setDmax ⟨dmax U i j, ?_⟩ hx hy
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact dist_le_dmax ha hb

/-- Agreement between `setCostMax` and `costMax` on finite nonempty uncertainty sets. -/
theorem setCostMax_coe_eq_costMax [Fintype V] (U : V → Finset M) (hU : ∀ i, (U i).Nonempty)
    (G : SimpleGraph V) :
    setCostMax (fun k ↦ (U k : Set M)) G = costMax U G := by
  classical
  rw [setCostMax_eq_sum, costMax_eq_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j => exact setDmax_coe_eq_dmax U (hU i) (hU j)

/-- Agreement between `setRobustCost` and `robustCost` on finite nonempty uncertainty sets. -/
theorem setRobustCost_coe_eq_robustCost [Fintype V] (U : V → Finset M) (hU : ∀ i, (U i).Nonempty)
    (G : SimpleGraph V) :
    setRobustCost (fun k ↦ (U k : Set M)) G = robustCost U G := by
  apply le_antisymm
  · obtain ⟨u0, hu0, _⟩ := exists_robustCost_attained hU G
    refine csSup_le ⟨graphCost u0 G, u0, hu0, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact graphCost_le_robustCost hu G
  · obtain ⟨u, hu, hEq⟩ := exists_robustCost_attained hU G
    rw [← hEq]
    refine graphCost_le_setRobustCost ⟨robustCost U G, ?_⟩ hu
    rintro _ ⟨v, hv, rfl⟩
    exact graphCost_le_robustCost hv G

end SetUncertainty

/-! ### 4. Ptolemaic Metric Spaces -/

section Ptolemaic

/-- A (pseudo)metric space `(M, dist)` is **Ptolemaic** if it satisfies Ptolemy's inequality
`dist a c * dist b d ≤ dist a b * dist c d + dist b c * dist a d` for all four points
`a, b, c, d : M` (Section 2.2.1, `main.tex:506-514`). -/
def IsPtolemaic (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∀ a b c d : M, dist a c * dist b d ≤ dist a b * dist c d + dist b c * dist a d

/-- Characterization of `IsPtolemaic`. -/
theorem isPtolemaic_iff (M : Type*) [PseudoMetricSpace M] :
    IsPtolemaic M ↔
      ∀ a b c d : M, dist a c * dist b d ≤ dist a b * dist c d + dist b c * dist a d :=
  Iff.rfl

/-- Every real inner product space (and in particular every Euclidean space `EuclideanSpace ℝ ι`)
is Ptolemaic, via Mathlib's `EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist`. -/
theorem isPtolemaic_of_innerProductSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsPtolemaic E := by
  intro a b c d
  have h := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist a b c d
  linarith [mul_comm (dist b c) (dist a d)]

end Ptolemaic

/-! ### 5. Geometric Medians and Abstract Subgraph Optimization Problems -/

section OptimizationFramework

/-- A point `m ∈ S` is a **geometric median** of the finite set `S ⊆ M` if it minimizes the sum
of distances `∑ y ∈ S, dist x y` over `x ∈ S` (Section 2.1, `main.tex:399-402`). -/
def IsGeometricMedian {M : Type*} [PseudoMetricSpace M] (S : Finset M) (m : M) : Prop :=
  m ∈ S ∧ ∀ x ∈ S, ∑ y ∈ S, dist m y ≤ ∑ y ∈ S, dist x y

/-- Characterization of `IsGeometricMedian`. -/
theorem isGeometricMedian_iff {M : Type*} [PseudoMetricSpace M] (S : Finset M) (m : M) :
    IsGeometricMedian S m ↔ m ∈ S ∧ ∀ x ∈ S, ∑ y ∈ S, dist m y ≤ ∑ y ∈ S, dist x y :=
  Iff.rfl

/-- An abstract subgraph minimization instance in the family `S` of Section 1 (`eq:CO`,
`main.tex:303-315`): a finite simple host graph `host` on `V` together with a family `feasible`
of feasible subgraphs `G ≤ host`. -/
@[ext]
structure SubgraphOptProblem (V : Type*) where
  /-- The underlying host graph `G = (V, E)`. -/
  host : SimpleGraph V
  /-- The family `𝒢` of feasible subgraphs of `host`. -/
  feasible : Set (SimpleGraph V)
  /-- Every feasible graph is a subgraph of `host`. -/
  le_host : ∀ G ∈ feasible, G ≤ host

/-- A subgraph `G` is a `ρ`-approximate solution to the deterministic problem `min_{H ∈ 𝒢} c(u, H)`
under a symmetric weight function `d`. -/
def IsDetApprox {V M : Type*} [Fintype V] (P : SubgraphOptProblem V)
    (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M) (ρ : ℝ)
    (G : SimpleGraph V) : Prop :=
  G ∈ P.feasible ∧ ∀ H ∈ P.feasible, weightCost d hsym u G ≤ ρ * weightCost d hsym u H

/-- Characterization of `IsDetApprox`. -/
theorem isDetApprox_iff {V M : Type*} [Fintype V] (P : SubgraphOptProblem V)
    (d : M → M → ℝ) (hsym : ∀ x y, d x y = d y x) (u : V → M) (ρ : ℝ)
    (G : SimpleGraph V) :
    IsDetApprox P d hsym u ρ G ↔
      G ∈ P.feasible ∧ ∀ H ∈ P.feasible, weightCost d hsym u G ≤ ρ * weightCost d hsym u H :=
  Iff.rfl

/-- A subgraph `G` is a `ρ`-approximate solution to the deterministic worst-case-distance
counterpart `min_{H ∈ 𝒢} c^{max}(H)` (Algorithm 2, `algo:approx`, `main.tex:466-482`). -/
def IsCostMaxApprox {V M : Type*} [Fintype V] [PseudoMetricSpace M] (P : SubgraphOptProblem V)
    (U : V → Finset M) (ρ : ℝ) (G : SimpleGraph V) : Prop :=
  G ∈ P.feasible ∧ ∀ H ∈ P.feasible, costMax U G ≤ ρ * costMax U H

/-- Characterization of `IsCostMaxApprox`. -/
theorem isCostMaxApprox_iff {V M : Type*} [Fintype V] [PseudoMetricSpace M]
    (P : SubgraphOptProblem V) (U : V → Finset M) (ρ : ℝ) (G : SimpleGraph V) :
    IsCostMaxApprox P U ρ G ↔
      G ∈ P.feasible ∧ ∀ H ∈ P.feasible, costMax U G ≤ ρ * costMax U H :=
  Iff.rfl

/-- A subgraph `G` is a `ρ`-approximate solution to the robust problem
`ROBUST-Π : min_{H ∈ 𝒢} max_{u ∈ U} c(u, H)` (`eq:minmaxCO`, `main.tex:322-326`). -/
def IsRobustApprox {V M : Type*} [Fintype V] [PseudoMetricSpace M] (P : SubgraphOptProblem V)
    (U : V → Finset M) (ρ : ℝ) (G : SimpleGraph V) : Prop :=
  G ∈ P.feasible ∧ ∀ H ∈ P.feasible, robustCost U G ≤ ρ * robustCost U H

/-- Characterization of `IsRobustApprox`. -/
theorem isRobustApprox_iff {V M : Type*} [Fintype V] [PseudoMetricSpace M]
    (P : SubgraphOptProblem V) (U : V → Finset M) (ρ : ℝ) (G : SimpleGraph V) :
    IsRobustApprox P U ρ G ↔
      G ∈ P.feasible ∧ ∀ H ∈ P.feasible, robustCost U G ≤ ρ * robustCost U H :=
  Iff.rfl

end OptimizationFramework

end Papers.arxiv_2206_08187
