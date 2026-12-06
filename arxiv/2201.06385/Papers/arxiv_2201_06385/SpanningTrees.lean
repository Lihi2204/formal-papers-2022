/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karel Devriendt, Renaud Lambiotte,
   "Discrete curvature on graphs from the effective resistance", arXiv:2201.06385 (v3),
   https://arxiv.org/abs/2201.06385v3, DOI: https://doi.org/10.1088/2632-072x/ac730d. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2201_06385.Basic

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# Random Spanning Trees, Spanning Forests, and Theorem 2 (`arXiv:2201.06385v3`)

Formalization of weighted random spanning trees, spanning forests, component-product
factorization, and Kirchhoff's weighted resistance–probability identity (Theorem 2, §2.2 L195–203)
of Devriendt & Lambiotte, *Discrete curvature on graphs from the effective resistance*
(`main_arXiv.tex`, `arXiv:2201.06385v3`).

## Main declarations

- **Multigraph spanning forests & `ofSimpleGraph` bridge**:
  `Papers.arxiv_2201_06385.graphSpanningForestSets`,
  `Papers.arxiv_2201_06385.mem_graphSpanningForestSets_iff`,
  `Papers.arxiv_2201_06385.mem_graphSpanningForestSets_iff_isBase`,
  `Papers.arxiv_2201_06385.mem_graphSpanningForestSets_iff_maximal`,
  `Papers.arxiv_2201_06385.ofSimpleGraphVertEquiv`,
  `Papers.arxiv_2201_06385.resistorNetwork_ofSimpleGraph_map_eq`,
  `Papers.arxiv_2201_06385.weightedResistorNetwork_effectiveResistance_eq_ofSimpleGraph`.
- **Weighted spanning trees & Theorem 2 (connected)**:
  `Papers.arxiv_2201_06385.spanningTreeWeight`,
  `Papers.arxiv_2201_06385.spanningTreeFinset`,
  `Papers.arxiv_2201_06385.spanningTreeWeightSum`,
  `Papers.arxiv_2201_06385.spanningTreeWeightedProb`,
  `Papers.arxiv_2201_06385.spanningTreePMF`,
  `Papers.arxiv_2201_06385.relativeResistance_eq_spanningTreeWeightedProb`,
  `Papers.arxiv_2201_06385.relativeResistanceSym2_eq_spanningTreeWeightedProb`.
- **Spanning forests, component factorization & Theorem 2 (disconnected)**:
  `Papers.arxiv_2201_06385.spanningForestFinset`,
  `Papers.arxiv_2201_06385.spanningForestWeightSum`,
  `Papers.arxiv_2201_06385.spanningForestWeightedProb`,
  `Papers.arxiv_2201_06385.spanningForestPMF`,
  `Papers.arxiv_2201_06385.compEdgeProj`,
  `Papers.arxiv_2201_06385.compEdgeLift`,
  `Papers.arxiv_2201_06385.mem_spanningForestFinset_iff_forall_comp`,
  `Papers.arxiv_2201_06385.spanningForestWeightSum_eq_prod`,
  `Papers.arxiv_2201_06385.spanningForestPMF_eq_component_product`,
  `Papers.arxiv_2201_06385.spanningForestWeightedProb_eq_component`,
  `Papers.arxiv_2201_06385.relativeResistance_eq_spanningForestWeightedProb`,
  `Papers.arxiv_2201_06385.relativeResistanceSym2_eq_spanningForestWeightedProb`.

## Source correspondence

`main_arXiv.tex` (§2.2 L195–203).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork
open scoped Graph Matrix Sym2

/-! ### 1. Multigraph Spanning Forests and `ofSimpleGraph` Bridge -/

section MultigraphBridge

variable {α : Type*} {β : Type*}

/-- The set of spanning-forest edge subsets `F ⊆ E(G)` of a multigraph `G`. -/
def graphSpanningForestSets (G : Graph α β) : Set (Set β) :=
  {F : Set β | F ⊆ E(G) ∧ (G.restrict F).IsSpanningForest G}

@[simp, grind =]
theorem mem_graphSpanningForestSets_iff {G : Graph α β} {F : Set β} :
    F ∈ graphSpanningForestSets G ↔ F ⊆ E(G) ∧ (G.restrict F).IsSpanningForest G := Iff.rfl

theorem mem_graphSpanningForestSets_iff_isBase {G : Graph α β} {F : Set β} :
    F ∈ graphSpanningForestSets G ↔ G.cycleMatroid.IsBase F := G.cycleMatroid_isBase_iff.symm

theorem mem_graphSpanningForestSets_iff_maximal {G : Graph α β} {F : Set β} :
    F ∈ graphSpanningForestSets G ↔
      Maximal (fun B ↦ B ⊆ E(G) ∧ (G.restrict B).IsForest) F :=
  G.maximal_isForest_restrict_iff_isSpanningForest.symm

theorem finite_graphSpanningForestSets (G : Graph α β) [Finite E(G)] :
    (graphSpanningForestSets G).Finite :=
  (Set.toFinite E(G)).powerset.subset fun _ hF ↦ hF.1

theorem graph_connected_spanningForestSets_eq_spanningTreeSets {G : Graph α β}
    (hG : G.Connected) : graphSpanningForestSets G = G.spanningTreeSets := by
  ext F; rw [mem_graphSpanningForestSets_iff, Graph.mem_spanningTreeSets_iff,
    Graph.isSpanningTree_iff_isSpanningForest_and_connected]
  exact ⟨fun ⟨hFE, hSF⟩ ↦ ⟨hFE, hSF, hG⟩, fun ⟨hFE, hSF, _⟩ ↦ ⟨hFE, hSF⟩⟩

theorem ofSimpleGraph_connected_iff {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
  rw [Graph.connected_iff_forall_reachable, SimpleGraph.connected_iff]
  simp only [Graph.vertexSet_ofSimpleGraph, Set.mem_univ, forall_true_left,
    SimpleGraph.reachable_ofSimpleGraph_iff]
  exact ⟨fun ⟨⟨v, _⟩, hr⟩ ↦ ⟨hr, ⟨v⟩⟩, fun ⟨hr, ⟨v⟩⟩ ↦ ⟨⟨v, trivial⟩, hr⟩⟩

theorem ofSimpleGraph_isTree_iff {V : Type*} (G : SimpleGraph V) :
    (Graph.ofSimpleGraph G).IsTree ↔ G.IsTree := by
  rw [Graph.isTree_def, SimpleGraph.isTree_iff, ofSimpleGraph_connected_iff,
    Graph.isForest_ofSimpleGraph_iff]

theorem ofSimpleGraph_restrict_eq {V : Type*} (G : SimpleGraph V) {T : Set (Sym2 V)}
    (hT : T ⊆ G.edgeSet) :
    (Graph.ofSimpleGraph G).restrict T = Graph.ofSimpleGraph (SimpleGraph.fromEdgeSet T) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet,
    Set.mem_sdiff, Sym2.mem_diagSet]
  exact ⟨fun ⟨heT, rfl, heG⟩ ↦ ⟨rfl, heT, fun hd ↦ G.not_isDiag_of_mem_edgeSet heG hd⟩,
    fun ⟨rfl, heT, _⟩ ↦ ⟨heT, rfl, hT heT⟩⟩

theorem ofSimpleGraph_deleteEdges_eq {V : Type*} (G : SimpleGraph V) (s : Set (Sym2 V)) :
    (Graph.ofSimpleGraph G).deleteEdges s = Graph.ofSimpleGraph (G.deleteEdges s) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.deleteEdges_isLink, Graph.ofSimpleGraph_isLink,
    SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff]
  tauto

/-- Canonical vertex bijection `V(Graph.ofSimpleGraph G) ≃ V`. -/
@[expose] def ofSimpleGraphVertEquiv {V : Type*} (G : SimpleGraph V) :
    V(Graph.ofSimpleGraph G) ≃ V :=
  Equiv.subtypeUnivEquiv fun _ ↦ by simp

@[simp, grind =]
theorem ofSimpleGraphVertEquiv_apply {V : Type*} (G : SimpleGraph V)
    (x : V(Graph.ofSimpleGraph G)) : ofSimpleGraphVertEquiv G x = x.1 := rfl

@[simp, grind =]
theorem ofSimpleGraphVertEquiv_symm_apply {V : Type*} (G : SimpleGraph V) (x : V) :
    ((ofSimpleGraphVertEquiv G).symm x).1 = x := rfl

/-- Pushing `(Graph.ofSimpleGraph G).resistorNetwork w hw` forward along `ofSimpleGraphVertEquiv`
yields `weightedResistorNetwork G w`. -/
theorem resistorNetwork_ofSimpleGraph_map_eq {V : Type*} (G : SimpleGraph V) [Finite G.edgeSet]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) :
    ((Graph.ofSimpleGraph G).resistorNetwork w (by simpa using hw)).map
        (ofSimpleGraphVertEquiv G) = weightedResistorNetwork G w := by
  classical
  ext x y; rw [ResistorNetwork.map_conductance]
  by_cases hxy : x = y
  · subst hxy; simp [ResistorNetwork.conductance_self]
  · have hxy' : (ofSimpleGraphVertEquiv G).symm x ≠ (ofSimpleGraphVertEquiv G).symm y :=
      (ofSimpleGraphVertEquiv G).symm.injective.ne hxy
    rw [Graph.resistorNetwork_conductance_of_ne _ _ _ hxy']
    have hEfin : E(Graph.ofSimpleGraph G).Finite := by
      rw [Graph.edgeSet_ofSimpleGraph]; exact Set.toFinite _
    by_cases hadj : G.Adj x y
    · have heG : s(x, y) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
      rw [weightedResistorNetwork_conductance_of_adj hadj (hw _ heG),
        finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.sum_eq_single s(x, y)
          (fun e _ hne ↦ by simp [Graph.ofSimpleGraph_isLink, hne])
          (fun hnot ↦ absurd (hEfin.mem_toFinset.mpr (by simpa using heG)) hnot)]
      simp [Graph.ofSimpleGraph_isLink, heG]
    · rw [weightedResistorNetwork_conductance_of_not_adj G w hadj]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun e _ ↦ ?_
      have hnl : ¬ (Graph.ofSimpleGraph G).IsLink e x y := by
        rintro ⟨rfl, hmem⟩; exact hadj (G.mem_edgeSet.mp hmem)
      split_ifs with hlk
      · exact absurd hlk (by simpa using hnl)
      · rfl

theorem weightedResistorNetwork_effectiveResistance_eq_ofSimpleGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype V(Graph.ofSimpleGraph G)] (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (s t : V) :
    (weightedResistorNetwork G w).effectiveResistance s t =
      (Graph.ofSimpleGraph G).effectiveResistance w (by simpa using hw)
        ((ofSimpleGraphVertEquiv G).symm s) ((ofSimpleGraphVertEquiv G).symm t) := by
  rw [← resistorNetwork_ofSimpleGraph_map_eq G w hw, Graph.effectiveResistance_def]
  exact ResistorNetwork.effectiveResistance_map (ofSimpleGraphVertEquiv G) _
    ((ofSimpleGraphVertEquiv G).symm s) ((ofSimpleGraphVertEquiv G).symm t)

end MultigraphBridge

/-! ### 2. Weighted Spanning Trees and Theorem 2 -/

section WeightedSpanningTrees

variable {V : Type*}

/-- Weight `w(T) = ∏ e ∈ T, w e` of a finite edge set `T : Finset (Sym2 V)`. -/
def spanningTreeWeight (w : Sym2 V → ℝ) (T : Finset (Sym2 V)) : ℝ := ∏ e ∈ T, w e

theorem spanningTreeWeight_def (w : Sym2 V → ℝ) (T : Finset (Sym2 V)) :
    spanningTreeWeight w T = ∏ e ∈ T, w e := by unfold spanningTreeWeight; rfl

@[simp, grind =] theorem spanningTreeWeight_empty (w : Sym2 V → ℝ) :
    spanningTreeWeight w ∅ = 1 := by rw [spanningTreeWeight_def, Finset.prod_empty]

@[simp, grind =] theorem spanningTreeWeight_insert [DecidableEq V] {w : Sym2 V → ℝ} {e : Sym2 V}
    {T : Finset (Sym2 V)} (heT : e ∉ T) :
    spanningTreeWeight w (insert e T) = w e * spanningTreeWeight w T := by
  rw [spanningTreeWeight_def, Finset.prod_insert heT, spanningTreeWeight_def]

theorem spanningTreeWeight_pos {w : Sym2 V → ℝ} {T : Finset (Sym2 V)} (hw : ∀ e ∈ T, 0 < w e) :
    0 < spanningTreeWeight w T := by rw [spanningTreeWeight_def]; exact Finset.prod_pos hw

theorem spanningTreeWeight_nonneg {w : Sym2 V → ℝ} {T : Finset (Sym2 V)}
    (hw : ∀ e ∈ T, 0 ≤ w e) : 0 ≤ spanningTreeWeight w T := by
  rw [spanningTreeWeight_def]; exact Finset.prod_nonneg hw

/-- Finite set of all spanning-tree edge sets `T : Finset (Sym2 V)` of a finite simple graph `G`.
-/
noncomputable def spanningTreeFinset [Fintype V] (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun T ↦ (T : Set (Sym2 V)) ∈ (Graph.ofSimpleGraph G).spanningTreeSets)
    (Classical.decPred _) Finset.univ

theorem spanningTreeFinset_def [Fintype V] (G : SimpleGraph V) :
    spanningTreeFinset G = @Finset.filter (Finset (Sym2 V))
      (fun T ↦ (T : Set (Sym2 V)) ∈ (Graph.ofSimpleGraph G).spanningTreeSets)
      (Classical.decPred _) Finset.univ := by unfold spanningTreeFinset; rfl

@[simp, grind =] theorem mem_spanningTreeFinset_iff [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} :
    T ∈ spanningTreeFinset G ↔
      (T : Set (Sym2 V)) ∈ (Graph.ofSimpleGraph G).spanningTreeSets := by
  classical rw [spanningTreeFinset_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ T))

theorem mem_spanningTreeFinset_iff_isTree [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} :
    T ∈ spanningTreeFinset G ↔
      (T : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).IsTree := by
  rw [mem_spanningTreeFinset_iff, Graph.mem_spanningTreeSets_iff, Graph.edgeSet_ofSimpleGraph]
  refine and_congr_right fun hTE ↦ ?_
  rw [ofSimpleGraph_restrict_eq G hTE, Graph.isSpanningTree_def, ofSimpleGraph_isTree_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨⟨fun _ hx ↦ by simp at hx ⊢, fun e x y hlk ↦ ?_⟩, by simp⟩,
    h⟩⟩
  rw [Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet] at hlk
  rw [Graph.ofSimpleGraph_isLink]; exact ⟨hlk.1, hTE hlk.2.1⟩

theorem subset_edgeSet_of_mem_spanningTreeFinset [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : T ∈ spanningTreeFinset G) :
    (T : Set (Sym2 V)) ⊆ G.edgeSet :=
  (mem_spanningTreeFinset_iff_isTree.mp hT).1

theorem card_eq_sub_one_of_mem_spanningTreeFinset [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : T ∈ spanningTreeFinset G) : T.card + 1 = Fintype.card V := by
  obtain ⟨hTE, htree⟩ := mem_spanningTreeFinset_iff_isTree.mp hT
  have hnc := htree.ncard_edgeSet_add_one
  have hdiff : (T : Set (Sym2 V)) \ Sym2.diagSet = (T : Set (Sym2 V)) :=
    Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e heT hd ↦
      G.not_isDiag_of_mem_edgeSet (hTE heT) hd)
  rw [SimpleGraph.edgeSet_fromEdgeSet, hdiff, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card] at hnc
  exact hnc

theorem spanningTreeFinset_nonempty_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : (spanningTreeFinset G).Nonempty := by
  classical
  obtain ⟨T, hT⟩ := ((ofSimpleGraph_connected_iff G).mpr hconn).exists_isSpanningTree
  have hTE : E(T) ⊆ G.edgeSet := by simpa using hT.le.edgeSet_mono
  have hEq : (Graph.ofSimpleGraph G).restrict E(T) = T :=
    Graph.ext (by simp [hT.vertexSet_eq]) fun a x y ↦ by
      rw [Graph.restrict_isLink, hT.le.isLink_iff', and_comm]
  have hmem : E(T) ∈ (Graph.ofSimpleGraph G).spanningTreeSets :=
    ⟨by simpa using hTE, by rwa [hEq]⟩
  exact ⟨((Set.toFinite G.edgeSet).subset hTE).toFinset,
    mem_spanningTreeFinset_iff.mpr (by simpa using hmem)⟩

theorem spanningTreeFinset_eq_empty_of_not_connected [Fintype V] {G : SimpleGraph V}
    (hnc : ¬ G.Connected) : spanningTreeFinset G = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro T hT
  refine hnc ((mem_spanningTreeFinset_iff_isTree.mp hT).2.connected.mono ?_)
  rw [SimpleGraph.fromEdgeSet_le]
  exact Set.sdiff_subset.trans (subset_edgeSet_of_mem_spanningTreeFinset hT)

/-- Partition function `Z(G, w) = ∑_{T ∈ 𝒯} w(T)` over all spanning trees of `G`. -/
noncomputable def spanningTreeWeightSum [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ :=
  ∑ T ∈ spanningTreeFinset G, spanningTreeWeight w T

theorem spanningTreeWeightSum_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    spanningTreeWeightSum G w = ∑ T ∈ spanningTreeFinset G, spanningTreeWeight w T := by
  unfold spanningTreeWeightSum; rfl

theorem spanningTreeWeightSum_pos [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hconn : G.Connected) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    0 < spanningTreeWeightSum G w := by
  obtain ⟨T₀, hT₀⟩ := spanningTreeFinset_nonempty_of_connected hconn
  rw [spanningTreeWeightSum_def]
  exact Finset.sum_pos' (fun T hT ↦ spanningTreeWeight_nonneg fun e he ↦
      (hw e (subset_edgeSet_of_mem_spanningTreeFinset hT he)).le)
    ⟨T₀, hT₀, spanningTreeWeight_pos fun e he ↦
      hw e (subset_edgeSet_of_mem_spanningTreeFinset hT₀ he)⟩

/-- Weighted spanning-tree edge inclusion probability
`ℙ_G(e ∈ T) = ∑_{T ∈ 𝒯, e ∈ T} w(T) / ∑_{T ∈ 𝒯} w(T)`. -/
noncomputable def spanningTreeWeightedProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  (∑ T ∈ spanningTreeFinset G,
    @ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
      spanningTreeWeightSum G w

theorem spanningTreeWeightedProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (e : Sym2 V) :
    spanningTreeWeightedProb G w e =
      (∑ T ∈ spanningTreeFinset G,
        @ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
          spanningTreeWeightSum G w := by unfold spanningTreeWeightedProb; rfl

theorem spanningTreeWeightedProb_eq_sum_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (e : Sym2 V) :
    spanningTreeWeightedProb G w e =
      (∑ T ∈ spanningTreeFinset G with e ∈ T, spanningTreeWeight w T) /
        spanningTreeWeightSum G w := by
  classical rw [spanningTreeWeightedProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun T _ ↦ by by_cases h : e ∈ T <;> simp [h]

private lemma weightedProb_nonneg_aux {G : SimpleGraph V} (S : Finset (Finset (Sym2 V)))
    (hS : ∀ T ∈ S, (T : Set (Sym2 V)) ⊆ G.edgeSet) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (e : Sym2 V) :
    0 ≤ (∑ T ∈ S, @ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
      ∑ T ∈ S, spanningTreeWeight w T :=
  div_nonneg (Finset.sum_nonneg fun T hT ↦ by
    split_ifs
    · exact spanningTreeWeight_nonneg fun f hf ↦ hw f (hS T hT hf)
    · exact le_rfl)
    (Finset.sum_nonneg fun T hT ↦ spanningTreeWeight_nonneg fun f hf ↦ hw f (hS T hT hf))

private lemma weightedProb_le_one_aux {G : SimpleGraph V} (S : Finset (Finset (Sym2 V)))
    (hS : ∀ T ∈ S, (T : Set (Sym2 V)) ⊆ G.edgeSet) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (hpos : 0 < ∑ T ∈ S, spanningTreeWeight w T)
    (e : Sym2 V) :
    (∑ T ∈ S, @ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
      ∑ T ∈ S, spanningTreeWeight w T ≤ 1 := by
  rw [div_le_one hpos]; refine Finset.sum_le_sum fun T hT ↦ ?_
  split_ifs <;> [exact le_rfl; exact spanningTreeWeight_nonneg fun f hf ↦ hw f (hS T hT hf)]

private lemma weightedProb_eq_zero_aux {G : SimpleGraph V} (S : Finset (Finset (Sym2 V)))
    (hS : ∀ T ∈ S, (T : Set (Sym2 V)) ⊆ G.edgeSet) (w : Sym2 V → ℝ) {e : Sym2 V}
    (he : e ∉ G.edgeSet) :
    (∑ T ∈ S, @ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
      ∑ T ∈ S, spanningTreeWeight w T = 0 := by
  have hsum0 : (∑ T ∈ S, @ite ℝ (e ∈ T) (Classical.propDecidable _)
      (spanningTreeWeight w T) 0) = 0 :=
    Finset.sum_eq_zero fun T hT ↦ by
      have hne : e ∉ T := fun heT ↦ he (hS T hT heT); simp [hne]
  rw [hsum0, zero_div]

private lemma pmf_sum_one_aux (S : Finset (Finset (Sym2 V))) (w : Sym2 V → ℝ)
    (Z : ℝ) (hZ : 0 < Z) (hsum : ∑ T ∈ S, spanningTreeWeight w T = Z)
    (hw : ∀ T ∈ S, ∀ e ∈ T, 0 ≤ w e) :
    ∑ T ∈ S, @ite ENNReal (T ∈ S) (Classical.propDecidable _)
        (ENNReal.ofReal (spanningTreeWeight w T / Z)) 0 = 1 := by
  classical
  calc ∑ T ∈ S, @ite ENNReal (T ∈ S) (Classical.propDecidable _)
          (ENNReal.ofReal (spanningTreeWeight w T / Z)) 0
      = ∑ T ∈ S, ENNReal.ofReal (spanningTreeWeight w T / Z) :=
        Finset.sum_congr rfl fun T hT ↦ by simp [hT]
    _ = ENNReal.ofReal (∑ T ∈ S, spanningTreeWeight w T / Z) :=
        (ENNReal.ofReal_sum_of_nonneg fun T hT ↦
          div_nonneg (spanningTreeWeight_nonneg (hw T hT)) hZ.le).symm
    _ = ENNReal.ofReal (Z / Z) := by rw [← Finset.sum_div, hsum]
    _ = 1 := by rw [div_self hZ.ne', ENNReal.ofReal_one]

private lemma pmf_edge_mem_prob_aux {G : SimpleGraph V}
    (S : Finset (Finset (Sym2 V))) (hS : ∀ T ∈ S, (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    (hpos : 0 < ∑ T ∈ S, spanningTreeWeight w T) (μ : PMF (Finset (Sym2 V)))
    (hmem : ∀ T ∈ S,
      μ T = ENNReal.ofReal (spanningTreeWeight w T / ∑ T ∈ S, spanningTreeWeight w T))
    (hnot : ∀ T ∉ S, μ T = 0) (e : Sym2 V) [Finite V] :
    μ.toOuterMeasure {T : Finset (Sym2 V) | e ∈ T} =
      ENNReal.ofReal ((∑ T ∈ S, @ite ℝ (e ∈ T) (Classical.propDecidable _)
        (spanningTreeWeight w T) 0) / ∑ T ∈ S, spanningTreeWeight w T) := by
  classical
  let _ : Fintype (Finset (Sym2 V)) := Fintype.ofFinite _
  rw [PMF.toOuterMeasure_apply_fintype]
  have hsum : (∑ T : Finset (Sym2 V),
      ({T : Finset (Sym2 V) | e ∈ T} : Set (Finset (Sym2 V))).indicator μ T) =
      ∑ T ∈ S, ENNReal.ofReal
        ((@ite ℝ (e ∈ T) (Classical.propDecidable _) (spanningTreeWeight w T) 0) /
          ∑ T ∈ S, spanningTreeWeight w T) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      dsimp only [Set.indicator]; by_cases heT : e ∈ T <;> simp [heT, hmem T hT]
    · intro T _ hT; dsimp only [Set.indicator]; by_cases heT : e ∈ T <;> simp [heT, hnot T hT]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg fun T hT ↦ div_nonneg (by
    split_ifs
    · exact spanningTreeWeight_nonneg fun f hf ↦ (hw f (hS T hT hf)).le
    · exact le_rfl)
    hpos.le, ← Finset.sum_div]

theorem spanningTreeWeightedProb_nonneg [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (e : Sym2 V) : 0 ≤ spanningTreeWeightedProb G w e :=
  weightedProb_nonneg_aux (spanningTreeFinset G)
    (fun _ hT ↦ subset_edgeSet_of_mem_spanningTreeFinset hT) hw e

theorem spanningTreeWeightedProb_le_one [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (e : Sym2 V) : spanningTreeWeightedProb G w e ≤ 1 := by
  by_cases hconn : G.Connected
  · exact weightedProb_le_one_aux (spanningTreeFinset G)
      (fun _ hT ↦ subset_edgeSet_of_mem_spanningTreeFinset hT) (fun f hf ↦ (hw f hf).le)
      (spanningTreeWeightSum_pos hconn hw) e
  · simp [spanningTreeWeightedProb_def, spanningTreeFinset_eq_empty_of_not_connected hconn,
      spanningTreeWeightSum_def]

theorem spanningTreeWeightedProb_eq_zero_of_notMem_edgeSet [Fintype V] {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    spanningTreeWeightedProb G w e = 0 :=
  weightedProb_eq_zero_aux (spanningTreeFinset G)
    (fun _ hT ↦ subset_edgeSet_of_mem_spanningTreeFinset hT) w he

/-- Weighted random spanning tree probability mass function on a finite connected simple graph. -/
noncomputable def spanningTreePMF [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) : PMF (Finset (Sym2 V)) :=
  PMF.ofFinset
    (fun T ↦ @ite ENNReal (T ∈ spanningTreeFinset G) (Classical.propDecidable _)
      (ENNReal.ofReal (spanningTreeWeight w T / spanningTreeWeightSum G w)) 0)
    (spanningTreeFinset G)
    (pmf_sum_one_aux (spanningTreeFinset G) w (spanningTreeWeightSum G w)
      (spanningTreeWeightSum_pos hconn hw) rfl fun _ hT e he ↦
        (hw e (subset_edgeSet_of_mem_spanningTreeFinset hT he)).le)
    (fun T hT ↦ by simp [hT])

theorem spanningTreePMF_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) (T : Finset (Sym2 V)) :
    spanningTreePMF G w hw hconn T =
      @ite ENNReal (T ∈ spanningTreeFinset G) (Classical.propDecidable _)
        (ENNReal.ofReal (spanningTreeWeight w T / spanningTreeWeightSum G w)) 0 := by
  unfold spanningTreePMF; rfl

theorem spanningTreePMF_apply_of_mem [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) {T : Finset (Sym2 V)}
    (hT : T ∈ spanningTreeFinset G) :
    spanningTreePMF G w hw hconn T =
      ENNReal.ofReal (spanningTreeWeight w T / spanningTreeWeightSum G w) := by
  simp [spanningTreePMF_def, hT]

theorem spanningTreePMF_apply_of_notMem [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) {T : Finset (Sym2 V)}
    (hT : T ∉ spanningTreeFinset G) : spanningTreePMF G w hw hconn T = 0 := by
  simp [spanningTreePMF_def, hT]

@[simp, grind =] theorem spanningTreePMF_support [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) :
    (spanningTreePMF G w hw hconn).support = (spanningTreeFinset G : Set (Finset (Sym2 V))) := by
  ext T; simp only [PMF.mem_support_iff, SetLike.mem_coe]
  by_cases hT : T ∈ spanningTreeFinset G
  · have hpos : 0 < spanningTreeWeight w T / spanningTreeWeightSum G w := div_pos
      (spanningTreeWeight_pos fun e he ↦ hw e (subset_edgeSet_of_mem_spanningTreeFinset hT he))
      (spanningTreeWeightSum_pos hconn hw)
    rw [spanningTreePMF_apply_of_mem G w hw hconn hT]
    exact iff_of_true (ENNReal.ofReal_pos.mpr hpos).ne' hT
  · rw [spanningTreePMF_apply_of_notMem G w hw hconn hT]; exact iff_of_false (not_not.mpr rfl) hT

theorem spanningTreePMF_edge_mem_prob [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) (e : Sym2 V) :
    (spanningTreePMF G w hw hconn).toOuterMeasure {T : Finset (Sym2 V) | e ∈ T} =
      ENNReal.ofReal (spanningTreeWeightedProb G w e) :=
  pmf_edge_mem_prob_aux (spanningTreeFinset G)
    (fun _ hT ↦ subset_edgeSet_of_mem_spanningTreeFinset hT) w hw
    (spanningTreeWeightSum_pos hconn hw) (spanningTreePMF G w hw hconn)
    (fun _ hT ↦ spanningTreePMF_apply_of_mem G w hw hconn hT)
    (fun _ hT ↦ spanningTreePMF_apply_of_notMem G w hw hconn hT) e

private lemma det_reducedLaplacian_ofSimpleGraph_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype V(Graph.ofSimpleGraph G)]
    (w : Sym2 V → ℝ) (v₀ : V(Graph.ofSimpleGraph G)) :
    ((Graph.ofSimpleGraph G).reducedLaplacian w v₀).det = spanningTreeWeightSum G w := by
  classical
  let G' := Graph.ofSimpleGraph G
  have hdet := G'.det_reducedLaplacian_eq_finsum_finprod w v₀
  have hfinST := G'.finite_spanningTreeSets
  rw [hdet, finsum_mem_eq_finite_toFinset_sum _ hfinST, spanningTreeWeightSum_def]
  refine Finset.sum_bij (fun (T : Set (Sym2 V)) _ ↦ (Set.toFinite T).toFinset)
    (fun T hT ↦
      mem_spanningTreeFinset_iff.mpr (by simpa [G'] using hfinST.mem_toFinset.mp hT))
    (fun T₁ _ T₂ _ h ↦ by
      have hset : ((Set.toFinite T₁).toFinset : Set (Sym2 V)) =
          ((Set.toFinite T₂).toFinset : Set (Sym2 V)) :=
        congrArg (fun s : Finset (Sym2 V) ↦ (s : Set (Sym2 V))) h
      simpa using hset)
    (fun T hT ↦
      ⟨(T : Set (Sym2 V)), hfinST.mem_toFinset.mpr (mem_spanningTreeFinset_iff.mp hT),
        by ext e; simp⟩)
    (fun T _ ↦ by
      rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite T), spanningTreeWeight_def])

/-- **Weighted Kirchhoff resistance–probability identity (connected case)**: for any finite
connected simple graph `G` with positive edge weights `w`, the relative resistance of any edge
`G.Adj i j` equals the weighted random spanning-tree inclusion probability of `s(i, j)`. -/
theorem relativeResistance_eq_spanningTreeWeightedProb [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) {i j : V}
    (hadj : G.Adj i j) :
    relativeResistance (weightedResistorNetwork G w) i j =
      spanningTreeWeightedProb G w s(i, j) := by
  classical
  let G' := Graph.ofSimpleGraph G
  let _ : Fintype V(G') := Fintype.ofFinite V(G')
  have hEfin : E(G').Finite := Set.toFinite _
  have hw_nn : ∀ e ∈ G.edgeSet, 0 ≤ w e := fun e he ↦ (hw e he).le
  have hw' : ∀ e ∈ E(G'), 0 ≤ w e := by simpa [G'] using hw_nn
  have hwpos' : ∀ e ∈ E(G'), 0 < w e := by simpa [G'] using hw
  have hN'conn : (G'.resistorNetwork w hw').Connected :=
    (G'.resistorNetwork_connected_iff_of_pos w hwpos').mpr
      ((ofSimpleGraph_connected_iff G).mpr hconn)
  let i' : V(G') := (ofSimpleGraphVertEquiv G).symm i
  let j' : V(G') := (ofSimpleGraphVertEquiv G).symm j
  have hi' : i'.1 = i := rfl; have hj' : j'.1 = j := rfl
  have hij : i ≠ j := hadj.ne
  have hij' : i' ≠ j' := fun h ↦ hij (congrArg Subtype.val h)
  obtain ⟨φ, ⟨hφ, hφj⟩, -⟩ :=
    ResistorNetwork.existsUnique_isUnitPotential_grounded hN'conn i' j'
  let M := G'.reducedLaplacian w j'
  let φ' : {x : V(G') // x ≠ j'} → ℝ := fun x ↦ φ x.1
  let i'' : {x : V(G') // x ≠ j'} := ⟨i', hij'⟩
  have hMφ : M *ᵥ φ' = Pi.single i'' (1 : ℝ) := by
    ext x
    have hmul : (M *ᵥ φ') x = (G'.weightedLaplacian w *ᵥ φ) x.1 := by
      simp only [M, φ', Matrix.mulVec, dotProduct, Graph.reducedLaplacian_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j'), hφj, mul_zero, zero_add]
      exact Finset.sum_nbij (fun y : {z : V(G') // z ≠ j'} ↦ y.1)
        (fun y _ ↦ Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ ⟨⟨z, (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hmul, ← G'.resistorNetwork_netCurrent_eq_mulVec_weightedLaplacian w hw' φ x.1, hφ x.1]
    by_cases hxi : x = i''
    · subst hxi; simp [i'', ElectricalNetwork.unitDemand_apply_left hij']
    · have hxi1 : x.1 ≠ i' := fun h ↦ hxi (Subtype.ext h)
      rw [ElectricalNetwork.unitDemand_apply_of_ne hxi1 x.2]; simp [hxi]
  have hadj_mul := congrArg (M.adjugate *ᵥ ·) hMφ
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hadj_mul
  have hi_eq := congrFun hadj_mul i''
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply, φ'] at hi_eq
  let e₀ : Sym2 V := s(i, j); let w₀ : Sym2 V → ℝ := Function.update w e₀ 0
  let M₀ := G'.reducedLaplacian w₀ j'
  have hM_eq : M = M₀.updateRow i'' (M₀ i'' + w e₀ • Pi.single i'' (1 : ℝ)) := by
    have h_no_lk : ∀ x y : {z : V(G') // z ≠ j'}, ¬ G'.IsLink e₀ x.1.1 y.1.1 :=
      fun x y hlk ↦ by
        simp only [G', Graph.ofSimpleGraph_isLink, e₀] at hlk
        rcases Sym2.eq_iff.mp hlk.1 with ⟨_, h2⟩ | ⟨_, h2⟩
        · exact y.2 (Subtype.ext (h2.symm.trans hj'.symm))
        · exact x.2 (Subtype.ext (h2.symm.trans hj'.symm))
    have h_no_nl : ∀ x : {z : V(G') // z ≠ j'}, x ≠ i'' → ¬ G'.IsNonloopAt e₀ x.1.1 :=
      fun x hxi ⟨_, _, hlk⟩ ↦ by
        simp only [G', Graph.ofSimpleGraph_isLink, e₀] at hlk
        rcases Sym2.eq_iff.mp hlk.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hxi (Subtype.ext (Subtype.ext (h1.symm.trans hi'.symm)))
        · exact x.2 (Subtype.ext (h2.symm.trans hj'.symm))
    ext x y
    by_cases hxi : x = i'' <;> by_cases hyi : y = i''
    · subst hxi; subst hyi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, ↓reduceIte, mul_one, M, M₀, Graph.reducedLaplacian_apply,
        Graph.weightedLaplacian_apply_self]
      have he₀E : e₀ ∈ E(G') := by simpa [G', e₀] using hadj
      rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, finsum_mem_eq_finite_toFinset_sum _ hEfin,
        ← Finset.add_sum_erase _ _ (hEfin.mem_toFinset.mpr he₀E),
        ← Finset.add_sum_erase _ _ (hEfin.mem_toFinset.mpr he₀E)]
      have hnl : G'.IsNonloopAt e₀ i''.1.1 :=
        ⟨j, by rw [hi']; exact hij.symm, by rw [hi']; simpa [G', e₀] using hadj⟩
      have hsum_eq : (∑ e ∈ hEfin.toFinset.erase e₀,
          @ite ℝ (G'.IsNonloopAt e i''.1.1) (Classical.propDecidable _) (w e) 0) =
          ∑ e ∈ hEfin.toFinset.erase e₀,
          @ite ℝ (G'.IsNonloopAt e i''.1.1) (Classical.propDecidable _) (w₀ e) 0 :=
        Finset.sum_congr rfl fun e he ↦ by
          simp [w₀, Function.update_of_ne (Finset.mem_erase.mp he).1]
      rw [← hsum_eq]; simp [hnl, show w₀ e₀ = 0 from Function.update_self _ _ _]; ring
    · subst hxi
      have hxne : (i'' : {z : V(G') // z ≠ j'}).1 ≠ y.1 := fun h ↦ hyi (Subtype.ext h.symm)
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        hyi, ↓reduceIte, mul_zero, add_zero, M, M₀, Graph.reducedLaplacian_apply,
        Graph.weightedLaplacian_apply_of_ne G' _ hxne]
      congr 1; refine finsum_mem_congr rfl fun e _ ↦ ?_
      by_cases he : e = e₀
      · subst he; simp [h_no_lk i'' y]
      · simp only [w₀, Function.update_of_ne he]
    · subst hyi
      have hxne : x.1 ≠ i''.1 := fun h ↦ hxi (Subtype.ext h)
      simp only [Matrix.updateRow_ne hxi, M, M₀, Graph.reducedLaplacian_apply,
        Graph.weightedLaplacian_apply_of_ne G' _ hxne]
      congr 1; refine finsum_mem_congr rfl fun e _ ↦ ?_
      by_cases he : e = e₀
      · subst he; simp [h_no_lk x i'']
      · simp only [w₀, Function.update_of_ne he]
    · simp only [Matrix.updateRow_ne hxi, M, M₀, Graph.reducedLaplacian_apply]
      by_cases hxy : x = y
      · subst hxy; simp only [Graph.weightedLaplacian_apply_self]
        refine finsum_mem_congr rfl fun e _ ↦ ?_
        by_cases he : e = e₀
        · subst he; simp [h_no_nl x hxi]
        · simp only [w₀, Function.update_of_ne he]
      · have hxne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
        rw [Graph.weightedLaplacian_apply_of_ne G' w hxne,
          Graph.weightedLaplacian_apply_of_ne G' w₀ hxne]
        congr 1; refine finsum_mem_congr rfl fun e _ ↦ ?_
        by_cases he : e = e₀
        · subst he; simp [h_no_lk x y]
        · simp only [w₀, Function.update_of_ne he]
  have hMupd : M₀.updateRow i'' (Pi.single i'' 1) = M.updateRow i'' (Pi.single i'' 1) := by
    ext x y; by_cases hxi : x = i''
    · subst hxi; simp
    · have hrow := congrFun (congrFun hM_eq x) y
      rw [Matrix.updateRow_ne hxi, Matrix.updateRow_ne hxi]; rw [Matrix.updateRow_ne hxi] at hrow
      exact hrow.symm
  have hdet_rel : M.det = M₀.det + w e₀ * M.adjugate i'' i'' := by
    conv_lhs => rw [hM_eq]
    rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      hMupd, ← Matrix.adjugate_apply M i'' i'']
  have hMdet : M.det = spanningTreeWeightSum G w := det_reducedLaplacian_ofSimpleGraph_eq G w j'
  have hM₀det : M₀.det = ∑ T ∈ spanningTreeFinset G with e₀ ∉ T, spanningTreeWeight w T := by
    rw [show M₀.det = spanningTreeWeightSum G w₀ from
      det_reducedLaplacian_ofSimpleGraph_eq G w₀ j', spanningTreeWeightSum_def,
      ← Finset.sum_filter_add_sum_filter_not (spanningTreeFinset G) (e₀ ∈ ·)]
    have h0 : ∑ T ∈ spanningTreeFinset G with e₀ ∈ T, spanningTreeWeight w₀ T = 0 :=
      Finset.sum_eq_zero fun T hT ↦ by
        rw [spanningTreeWeight_def]
        exact Finset.prod_eq_zero (Finset.mem_filter.mp hT).2 (Function.update_self _ _ _)
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun T hT ↦ Finset.prod_congr rfl fun e he ↦ ?_
    exact Function.update_of_ne (fun heq ↦ by subst heq; exact (Finset.mem_filter.mp hT).2 he) _ _
  have hsplit : spanningTreeWeightSum G w =
      (∑ T ∈ spanningTreeFinset G with e₀ ∉ T, spanningTreeWeight w T) +
        ∑ T ∈ spanningTreeFinset G with e₀ ∈ T, spanningTreeWeight w T := by
    rw [spanningTreeWeightSum_def, add_comm]
    exact (Finset.sum_filter_add_sum_filter_not (spanningTreeFinset G) (e₀ ∈ ·)
      (spanningTreeWeight w)).symm
  have hnum : w e₀ * M.adjugate i'' i'' =
      ∑ T ∈ spanningTreeFinset G with e₀ ∈ T, spanningTreeWeight w T := by linarith
  have hR : (weightedResistorNetwork G w).effectiveResistance i j = φ' i'' := by
    rw [weightedResistorNetwork_effectiveResistance_eq_ofSimpleGraph G w hw_nn i j,
      Graph.effectiveResistance_def,
      ResistorNetwork.effectiveResistance_eq_of_isUnitPotential hφ, hφj, sub_zero]
  rw [relativeResistance_def,
    weightedResistorNetwork_conductance_of_adj hadj (hw_nn _ (G.mem_edgeSet.mpr hadj)),
    hR, spanningTreeWeightedProb_eq_sum_filter,
    eq_div_iff (spanningTreeWeightSum_pos hconn hw).ne', ← hMdet]
  calc w e₀ * φ' i'' * M.det = w e₀ * (M.det * φ' i'') := by ring
    _ = w e₀ * M.adjugate i'' i'' := by rw [hi_eq]
    _ = ∑ T ∈ spanningTreeFinset G with e₀ ∈ T, spanningTreeWeight w T := hnum

/-- **Weighted Kirchhoff resistance–probability identity (`Sym2 V` form, connected case)**: on a
finite connected weighted simple graph `(G, w)`, `c_e ω_e` equals the weighted random
spanning-tree inclusion probability of `e : Sym2 V`. -/
theorem relativeResistanceSym2_eq_spanningTreeWeightedProb [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) (e : Sym2 V) :
    relativeResistanceSym2 (weightedResistorNetwork G w) e =
      spanningTreeWeightedProb G w e := by
  induction e using Sym2.ind with | _ i j =>
  rw [relativeResistanceSym2_mk]
  by_cases hadj : G.Adj i j
  · exact relativeResistance_eq_spanningTreeWeightedProb G hw hconn hadj
  · have hnadj : ¬ (weightedResistorNetwork G w).supportGraph.Adj i j := by
      rwa [weightedResistorNetwork_supportGraph G hw]
    rw [relativeResistance_eq_zero_of_not_adj hnadj,
      spanningTreeWeightedProb_eq_zero_of_notMem_edgeSet w (by simpa using hadj)]

/-! ### 3. Spanning Forests, Component Factorization, and Disconnected Theorem 2 (`L203`) -/

/-- Finite set of all spanning-forest edge sets `F : Finset (Sym2 V)` of a finite simple
graph `G`. -/
noncomputable def spanningForestFinset [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun F ↦ (F : Set (Sym2 V)) ∈ graphSpanningForestSets (Graph.ofSimpleGraph G))
    (Classical.decPred _) Finset.univ

theorem spanningForestFinset_def [Fintype V] (G : SimpleGraph V) :
    spanningForestFinset G = @Finset.filter (Finset (Sym2 V))
      (fun F ↦ (F : Set (Sym2 V)) ∈ graphSpanningForestSets (Graph.ofSimpleGraph G))
      (Classical.decPred _) Finset.univ := by unfold spanningForestFinset; rfl

@[simp, grind =] theorem mem_spanningForestFinset_iff [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} :
    F ∈ spanningForestFinset G ↔
      (F : Set (Sym2 V)) ∈ graphSpanningForestSets (Graph.ofSimpleGraph G) := by
  classical rw [spanningForestFinset_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ F))

theorem mem_spanningForestFinset_iff_maximal [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} :
    F ∈ spanningForestFinset G ↔
      Maximal (fun B : Set (Sym2 V) ↦ B ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet B).IsAcyclic)
        (F : Set (Sym2 V)) := by
  rw [mem_spanningForestFinset_iff, mem_graphSpanningForestSets_iff_maximal]
  have hiff : ∀ B : Set (Sym2 V),
      (B ⊆ E(Graph.ofSimpleGraph G) ∧ ((Graph.ofSimpleGraph G).restrict B).IsForest) ↔
        (B ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet B).IsAcyclic) := fun B ↦ by
    rw [Graph.edgeSet_ofSimpleGraph]
    exact and_congr_right fun hB ↦ by
      rw [ofSimpleGraph_restrict_eq G hB, Graph.isForest_ofSimpleGraph_iff]
  simp_rw [Maximal, hiff]

theorem subset_edgeSet_of_mem_spanningForestFinset [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hF : F ∈ spanningForestFinset G) :
    (F : Set (Sym2 V)) ⊆ G.edgeSet :=
  (mem_spanningForestFinset_iff.mp hF).1

theorem spanningForestFinset_nonempty [Fintype V] (G : SimpleGraph V) :
    (spanningForestFinset G).Nonempty := by
  classical
  obtain ⟨F, hF⟩ := (Graph.ofSimpleGraph G).exists_isSpanningForest
  have hFE : E(F) ⊆ G.edgeSet := by simpa using hF.le.edgeSet_mono
  have hEq : (Graph.ofSimpleGraph G).restrict E(F) = F :=
    Graph.ext (by simp [hF.vertexSet_eq]) fun a x y ↦ by
      rw [Graph.restrict_isLink, hF.le.isLink_iff', and_comm]
  have hmem : E(F) ∈ graphSpanningForestSets (Graph.ofSimpleGraph G) :=
    ⟨by simpa using hFE, by rwa [hEq]⟩
  exact ⟨((Set.toFinite G.edgeSet).subset hFE).toFinset,
    mem_spanningForestFinset_iff.mpr (by simpa using hmem)⟩

theorem spanningForestFinset_eq_spanningTreeFinset_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) : spanningForestFinset G = spanningTreeFinset G := by
  ext F; rw [mem_spanningForestFinset_iff, mem_spanningTreeFinset_iff,
    graph_connected_spanningForestSets_eq_spanningTreeSets
      ((ofSimpleGraph_connected_iff G).mpr hconn)]

/-- Partition function `∑_{F ∈ ℱ} w(F)` over all spanning forests of `G`. -/
noncomputable def spanningForestWeightSum [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    ℝ :=
  ∑ F ∈ spanningForestFinset G, spanningTreeWeight w F

theorem spanningForestWeightSum_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ) :
    spanningForestWeightSum G w = ∑ F ∈ spanningForestFinset G, spanningTreeWeight w F := by
  unfold spanningForestWeightSum; rfl

theorem spanningForestWeightSum_pos [Fintype V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : 0 < spanningForestWeightSum G w := by
  obtain ⟨F₀, hF₀⟩ := spanningForestFinset_nonempty G; rw [spanningForestWeightSum_def]
  exact Finset.sum_pos' (fun F hF ↦ spanningTreeWeight_nonneg fun e he ↦
      (hw e (subset_edgeSet_of_mem_spanningForestFinset hF he)).le)
    ⟨F₀, hF₀, spanningTreeWeight_pos fun e he ↦
      hw e (subset_edgeSet_of_mem_spanningForestFinset hF₀ he)⟩

/-- Weighted spanning-forest edge inclusion probability. -/
noncomputable def spanningForestWeightedProb [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (e : Sym2 V) : ℝ :=
  (∑ F ∈ spanningForestFinset G,
    @ite ℝ (e ∈ F) (Classical.propDecidable _) (spanningTreeWeight w F) 0) /
      spanningForestWeightSum G w

theorem spanningForestWeightedProb_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (e : Sym2 V) :
    spanningForestWeightedProb G w e =
      (∑ F ∈ spanningForestFinset G,
        @ite ℝ (e ∈ F) (Classical.propDecidable _) (spanningTreeWeight w F) 0) /
          spanningForestWeightSum G w := by unfold spanningForestWeightedProb; rfl

theorem spanningForestWeightedProb_eq_sum_filter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (e : Sym2 V) :
    spanningForestWeightedProb G w e =
      (∑ F ∈ spanningForestFinset G with e ∈ F, spanningTreeWeight w F) /
        spanningForestWeightSum G w := by
  classical rw [spanningForestWeightedProb_def, Finset.sum_filter]; congr 1
  exact Finset.sum_congr rfl fun F _ ↦ by by_cases h : e ∈ F <;> simp [h]

theorem spanningForestWeightedProb_nonneg [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (e : Sym2 V) : 0 ≤ spanningForestWeightedProb G w e :=
  weightedProb_nonneg_aux (spanningForestFinset G)
    (fun _ hF ↦ subset_edgeSet_of_mem_spanningForestFinset hF) hw e

theorem spanningForestWeightedProb_le_one [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (e : Sym2 V) : spanningForestWeightedProb G w e ≤ 1 :=
  weightedProb_le_one_aux (spanningForestFinset G)
    (fun _ hF ↦ subset_edgeSet_of_mem_spanningForestFinset hF) (fun f hf ↦ (hw f hf).le)
    (spanningForestWeightSum_pos hw) e

theorem spanningForestWeightedProb_eq_zero_of_notMem_edgeSet [Fintype V] {G : SimpleGraph V}
    (w : Sym2 V → ℝ) {e : Sym2 V} (he : e ∉ G.edgeSet) :
    spanningForestWeightedProb G w e = 0 :=
  weightedProb_eq_zero_aux (spanningForestFinset G)
    (fun _ hF ↦ subset_edgeSet_of_mem_spanningForestFinset hF) w he

theorem spanningForestWeightedProb_eq_spanningTreeWeightedProb_of_connected [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (w : Sym2 V → ℝ) (e : Sym2 V) :
    spanningForestWeightedProb G w e = spanningTreeWeightedProb G w e := by
  rw [spanningForestWeightedProb_def, spanningTreeWeightedProb_def,
    spanningForestWeightSum_def, spanningTreeWeightSum_def,
    spanningForestFinset_eq_spanningTreeFinset_of_connected hconn]

/-- Weighted random spanning forest probability mass function on a finite simple graph. -/
noncomputable def spanningForestPMF [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) : PMF (Finset (Sym2 V)) :=
  PMF.ofFinset
    (fun F ↦ @ite ENNReal (F ∈ spanningForestFinset G) (Classical.propDecidable _)
      (ENNReal.ofReal (spanningTreeWeight w F / spanningForestWeightSum G w)) 0)
    (spanningForestFinset G)
    (pmf_sum_one_aux (spanningForestFinset G) w (spanningForestWeightSum G w)
      (spanningForestWeightSum_pos hw) rfl fun _ hF e he ↦
        (hw e (subset_edgeSet_of_mem_spanningForestFinset hF he)).le)
    (fun F hF ↦ by simp [hF])

theorem spanningForestPMF_def [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (F : Finset (Sym2 V)) :
    spanningForestPMF G w hw F =
      @ite ENNReal (F ∈ spanningForestFinset G) (Classical.propDecidable _)
        (ENNReal.ofReal (spanningTreeWeight w F / spanningForestWeightSum G w)) 0 := by
  unfold spanningForestPMF; rfl

theorem spanningForestPMF_apply_of_mem [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {F : Finset (Sym2 V)} (hF : F ∈ spanningForestFinset G) :
    spanningForestPMF G w hw F =
      ENNReal.ofReal (spanningTreeWeight w F / spanningForestWeightSum G w) := by
  simp [spanningForestPMF_def, hF]

theorem spanningForestPMF_apply_of_notMem [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) {F : Finset (Sym2 V)} (hF : F ∉ spanningForestFinset G) :
    spanningForestPMF G w hw F = 0 := by
  simp [spanningForestPMF_def, hF]

@[simp, grind =] theorem spanningForestPMF_support [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeSet, 0 < w e) :
    (spanningForestPMF G w hw).support =
      (spanningForestFinset G : Set (Finset (Sym2 V))) := by
  ext F; simp only [PMF.mem_support_iff, SetLike.mem_coe]
  by_cases hF : F ∈ spanningForestFinset G
  · have hpos : 0 < spanningTreeWeight w F / spanningForestWeightSum G w := div_pos
      (spanningTreeWeight_pos fun e he ↦ hw e (subset_edgeSet_of_mem_spanningForestFinset hF he))
      (spanningForestWeightSum_pos hw)
    rw [spanningForestPMF_apply_of_mem G w hw hF]
    exact iff_of_true (ENNReal.ofReal_pos.mpr hpos).ne' hF
  · rw [spanningForestPMF_apply_of_notMem G w hw hF]; exact iff_of_false (not_not.mpr rfl) hF

theorem spanningForestPMF_edge_mem_prob [Fintype V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (e : Sym2 V) :
    (spanningForestPMF G w hw).toOuterMeasure {F : Finset (Sym2 V) | e ∈ F} =
      ENNReal.ofReal (spanningForestWeightedProb G w e) :=
  pmf_edge_mem_prob_aux (spanningForestFinset G)
    (fun _ hF ↦ subset_edgeSet_of_mem_spanningForestFinset hF) w hw
    (spanningForestWeightSum_pos hw) (spanningForestPMF G w hw)
    (fun _ hF ↦ spanningForestPMF_apply_of_mem G w hw hF)
    (fun _ hF ↦ spanningForestPMF_apply_of_notMem G w hw hF) e

/-- Restriction of a finite edge set `F : Finset (Sym2 V)` to connected component `c`. -/
noncomputable def compEdgeProj {G : SimpleGraph V} (c : G.ConnectedComponent)
    [Fintype c.supp] (F : Finset (Sym2 V)) : Finset (Sym2 c.supp) :=
  @Finset.filter (Sym2 c.supp) (fun e ↦ e.map Subtype.val ∈ F) (Classical.decPred _) Finset.univ

theorem compEdgeProj_def {G : SimpleGraph V} (c : G.ConnectedComponent)
    [Fintype c.supp] (F : Finset (Sym2 V)) :
    compEdgeProj c F = @Finset.filter (Sym2 c.supp) (fun e ↦ e.map Subtype.val ∈ F)
      (Classical.decPred _) Finset.univ := by unfold compEdgeProj; rfl

@[simp, grind =] theorem mem_compEdgeProj_iff {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c.supp] {F : Finset (Sym2 V)} {e : Sym2 c.supp} :
    e ∈ compEdgeProj c F ↔ e.map Subtype.val ∈ F := by
  classical rw [compEdgeProj_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))

/-- Union of component edge sets `(T c)` lifted back to `Sym2 V`. -/
noncomputable def compEdgeLift {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (T : ∀ c : G.ConnectedComponent, Finset (Sym2 c.supp)) : Finset (Sym2 V) :=
  let _ : DecidableEq V := Classical.decEq V
  Finset.univ.biUnion fun c : G.ConnectedComponent ↦
    (T c).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

theorem compEdgeLift_def {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (T : ∀ c : G.ConnectedComponent, Finset (Sym2 c.supp)) :
    compEdgeLift T =
      let _ : DecidableEq V := Classical.decEq V
      Finset.univ.biUnion fun c : G.ConnectedComponent ↦
        (T c).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
  unfold compEdgeLift; rfl

@[simp, grind =] theorem mem_compEdgeLift_iff {G : SimpleGraph V}
    [Fintype G.ConnectedComponent]
    {T : ∀ c : G.ConnectedComponent, Finset (Sym2 c.supp)} {e : Sym2 V} :
    e ∈ compEdgeLift T ↔ ∃ c : G.ConnectedComponent, ∃ e' ∈ T c, e'.map Subtype.val = e := by
  classical rw [compEdgeLift_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Function.Embedding.coeFn_mk,
    true_and]

theorem compEdgeLift_proj {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    {F : Finset (Sym2 V)} (hFE : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    compEdgeLift (fun c ↦ @compEdgeProj V G c (instS c) F) = F := by
  ext e; rw [mem_compEdgeLift_iff]
  refine ⟨fun ⟨c, _, he', heq⟩ ↦ heq ▸ (@mem_compEdgeProj_iff V G c (instS c) F _).mp he',
    fun heF ↦ ?_⟩
  have heG : e ∈ G.edgeSet := hFE heF
  induction e using Sym2.ind with | _ x y =>
  rw [SimpleGraph.mem_edgeSet] at heG; let c := G.connectedComponentMk x
  exact ⟨c, s(⟨x, rfl⟩, ⟨y, c.mem_supp_of_adj_mem_supp rfl heG⟩),
    (@mem_compEdgeProj_iff V G c (instS c) F _).mpr heF, rfl⟩

theorem compEdgeProj_lift {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    (T : ∀ c : G.ConnectedComponent, Finset (Sym2 c.supp)) (c : G.ConnectedComponent) :
    @compEdgeProj V G c (instS c) (compEdgeLift T) = T c := by
  ext e; rw [@mem_compEdgeProj_iff V G c (instS c), mem_compEdgeLift_iff]
  refine ⟨?_, fun he ↦ ⟨c, e, he, rfl⟩⟩
  rintro ⟨c', e', he', heq⟩
  have heq₀ : e'.map Subtype.val = e.map Subtype.val := heq
  induction e using Sym2.ind with | _ u v =>
  induction e' using Sym2.ind with | _ u' v' =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  have hcc : c = c' := by
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact SimpleGraph.ConnectedComponent.eq_of_common_vertex u.2 (h1 ▸ u'.2)
    · exact SimpleGraph.ConnectedComponent.eq_of_common_vertex v.2 (h1 ▸ u'.2)
  subst hcc; exact (Sym2.map.injective Subtype.val_injective heq₀).symm ▸ he'

private lemma spanningTreeWeight_compEdgeLift {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] (w : Sym2 V → ℝ)
    (T : ∀ c : G.ConnectedComponent, Finset (Sym2 c.supp)) :
    spanningTreeWeight w (compEdgeLift T) =
      ∏ c : G.ConnectedComponent, spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) (T c) := by
  classical
  have hlift : compEdgeLift T = Finset.univ.biUnion fun c : G.ConnectedComponent ↦
      (T c).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    ext e; rw [mem_compEdgeLift_iff]
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Function.Embedding.coeFn_mk,
      true_and]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset G.ConnectedComponent)
      (fun c ↦ (T c).map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩) := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h2
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    simp only [Function.Embedding.coeFn_mk, Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex u₁.2 (h1' ▸ u₂.2))
    · exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex (h1'.symm ▸ v₁.2) u₂.2)
  rw [hlift, spanningTreeWeight_def, Finset.prod_biUnion hdisj]
  exact Finset.prod_congr rfl fun c _ ↦ by rw [Finset.prod_map, spanningTreeWeight_def]; rfl

/-- A subset `F ⊆ G.edgeSet` is a spanning forest iff its projection onto every connected
component `c` of `G` is a spanning tree of `c.toSimpleGraph`. -/
theorem mem_spanningForestFinset_iff_forall_comp [Fintype V] {G : SimpleGraph V}
    (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    {F : Finset (Sym2 V)} (hFE : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    F ∈ spanningForestFinset G ↔
      ∀ c : G.ConnectedComponent,
        @compEdgeProj V G c (instS c) F ∈
          @spanningTreeFinset c.supp (instS c) c.toSimpleGraph := by
  classical
  let H := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))
  have hHG : H ≤ G := by rw [SimpleGraph.fromEdgeSet_le]; exact Set.sdiff_subset.trans hFE
  have hHc : ∀ c : G.ConnectedComponent,
      SimpleGraph.fromEdgeSet
        ((@compEdgeProj V G c (instS c) F : Finset (Sym2 c.supp)) : Set (Sym2 c.supp)) =
        H.induce c.supp := fun c ↦ by
    ext u v; simp only [SimpleGraph.fromEdgeSet_adj, SetLike.mem_coe,
      @mem_compEdgeProj_iff V G c (instS c), Sym2.map_mk, SimpleGraph.induce_adj, H]
    exact and_congr_right fun _ ↦ Subtype.ext_iff.not
  have hwalk_supp : ∀ (c : G.ConnectedComponent) {u v : V} (hu : u ∈ c.supp) (p : H.Walk u v)
      (z : V), z ∈ p.support → z ∈ c.supp := fun c u v hu p z hz ↦ by
    have hrz : H.Reachable u z := p.reachable_of_mem_support p.start_mem_support hz
    change G.connectedComponentMk z = c
    rw [← (SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp hu]
    exact SimpleGraph.ConnectedComponent.sound (hrz.mono hHG).symm
  rw [mem_spanningForestFinset_iff, mem_graphSpanningForestSets_iff,
    ofSimpleGraph_restrict_eq G hFE, Graph.isSpanningForest_def,
    Graph.isForest_ofSimpleGraph_iff]
  constructor
  · rintro ⟨_, -, hAcyc, hReach⟩ c
    rw [@mem_spanningTreeFinset_iff_isTree c.supp (instS c)]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, @mem_compEdgeProj_iff V G c (instS c)] at he
      induction e using Sym2.ind with | _ u v => exact show G.Adj u.1 v.1 from hFE he
    · rw [hHc c]
      have : Nonempty c.supp := c.nonempty_supp.to_subtype
      refine ⟨⟨fun u v ↦ ?_⟩, hAcyc.induce c.supp⟩
      have hrH : H.Reachable u.1 v.1 := (SimpleGraph.reachable_ofSimpleGraph_iff H u.1 v.1).mp
        ((@hReach u.1 v.1).mpr ((SimpleGraph.reachable_ofSimpleGraph_iff G u.1 v.1).mpr
          (c.reachable_of_mem_supp u.2 v.2)))
      obtain ⟨p⟩ := hrH; exact ⟨p.induce c.supp (hwalk_supp c u.2 p)⟩
  · intro hc
    have hcTree : ∀ c : G.ConnectedComponent, (H.induce c.supp).IsTree := fun c ↦ by
      have hct := (@mem_spanningTreeFinset_iff_isTree c.supp (instS c)).mp (hc c)
      rw [hHc c] at hct; exact hct.2
    refine ⟨by simpa using hFE, ⟨⟨fun _ hx ↦ by simp at hx ⊢, fun e x y hlk ↦ ?_⟩, by simp⟩,
      ?_, fun x y ↦ ?_⟩
    · rw [Graph.ofSimpleGraph_isLink, SimpleGraph.edgeSet_fromEdgeSet] at hlk
      rw [Graph.ofSimpleGraph_isLink]; exact ⟨hlk.1, hFE hlk.2.1⟩
    · intro u p hp; let c := G.connectedComponentMk u
      have hp' : (p.induce c.supp (hwalk_supp c rfl p)).IsCycle :=
        SimpleGraph.Walk.IsCycle.of_map
          ((SimpleGraph.Walk.map_induce p (hwalk_supp c rfl p)).symm ▸ hp)
      exact (hcTree c).isAcyclic _ hp'
    · simp only [SimpleGraph.reachable_ofSimpleGraph_iff]
      refine ⟨fun hr ↦ hr.mono hHG, fun hr ↦ ?_⟩
      let c := G.connectedComponentMk x
      exact ((hcTree c).connected ⟨x, rfl⟩
        ⟨y, SimpleGraph.ConnectedComponent.sound hr.symm⟩).map
        (SimpleGraph.Embedding.induce c.supp).toHom

private noncomputable def spanningForestEquivPi [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (instS : ∀ c : G.ConnectedComponent, Fintype c.supp) :
    {F : Finset (Sym2 V) // F ∈ spanningForestFinset G} ≃
      ∀ c : G.ConnectedComponent,
        {T : Finset (Sym2 (SimpleGraph.ConnectedComponent.supp c)) //
          T ∈ @spanningTreeFinset (SimpleGraph.ConnectedComponent.supp c) (instS c)
            (SimpleGraph.ConnectedComponent.toSimpleGraph c)} :=
  { toFun := fun ⟨F, hF⟩ c ↦ ⟨@compEdgeProj V G c (instS c) F,
      (mem_spanningForestFinset_iff_forall_comp instS
        (subset_edgeSet_of_mem_spanningForestFinset hF)).mp hF c⟩
    invFun := fun T ↦ ⟨compEdgeLift fun c ↦ (T c).1, by
      have hTE : ∀ c, ((T c).1 : Set (Sym2 c.supp)) ⊆ c.toSimpleGraph.edgeSet := fun c ↦
        @subset_edgeSet_of_mem_spanningTreeFinset c.supp (instS c) _ _ (T c).2
      have hliftE : (compEdgeLift (fun c ↦ (T c).1) : Set (Sym2 V)) ⊆ G.edgeSet := by
        intro e he; rw [Finset.mem_coe, mem_compEdgeLift_iff] at he
        obtain ⟨c, e', he', rfl⟩ := he
        induction e' using Sym2.ind with | _ u v => exact show G.Adj u.1 v.1 from hTE c he'
      refine (mem_spanningForestFinset_iff_forall_comp instS hliftE).mpr fun c ↦ ?_
      rw [compEdgeProj_lift instS _ c]; exact (T c).2⟩
    left_inv := fun ⟨F, hF⟩ ↦
      Subtype.ext (compEdgeLift_proj instS (subset_edgeSet_of_mem_spanningForestFinset hF))
    right_inv := fun T ↦ funext fun c ↦ Subtype.ext (compEdgeProj_lift instS _ c) }

/-- **Weight sum factorization**. -/
theorem spanningForestWeightSum_eq_prod [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    (w : Sym2 V → ℝ) :
    spanningForestWeightSum G w =
      ∏ c : G.ConnectedComponent,
        @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph
          (fun e ↦ w (e.map Subtype.val)) := by
  classical
  let eqv := spanningForestEquivPi G instS
  have hL : spanningForestWeightSum G w =
      ∑ F : {F : Finset (Sym2 V) // F ∈ spanningForestFinset G}, spanningTreeWeight w F.1 := by
    rw [spanningForestWeightSum_def, ← Finset.sum_coe_sort (spanningForestFinset G)]
  have hR : (∏ c : G.ConnectedComponent,
      @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph (fun e ↦ w (e.map Subtype.val))) =
      ∑ T : (c : G.ConnectedComponent) →
        {T : Finset (Sym2 c.supp) // T ∈ @spanningTreeFinset c.supp (instS c) c.toSimpleGraph},
        ∏ c : G.ConnectedComponent,
          spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) (T c).1 := by
    have hprod_sum : (∏ c : G.ConnectedComponent,
        @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph
          (fun e ↦ w (e.map Subtype.val))) =
        ∏ c : G.ConnectedComponent,
          ∑ t : {T : Finset (Sym2 c.supp) //
              T ∈ @spanningTreeFinset c.supp (instS c) c.toSimpleGraph},
            spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) t.1 :=
      Finset.prod_congr rfl fun c _ ↦ by
        rw [spanningTreeWeightSum_def, Finset.sum_coe_sort]
    rw [hprod_sum]
    exact Fintype.prod_sum fun c (t : {T : Finset (Sym2 c.supp) //
      T ∈ @spanningTreeFinset c.supp (instS c) c.toSimpleGraph}) ↦
        spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) t.1
  rw [hL, hR]
  refine Fintype.sum_equiv eqv _ _ fun ⟨F, hF⟩ ↦ ?_
  have hprod := spanningTreeWeight_compEdgeLift w (T := fun c ↦ (eqv ⟨F, hF⟩ c).1)
  have hlift : compEdgeLift (fun c ↦ (eqv ⟨F, hF⟩ c).1) = F :=
    compEdgeLift_proj instS (subset_edgeSet_of_mem_spanningForestFinset hF)
  rw [← hprod, hlift]

/-- Independent component product law: under the weighted spanning-forest PMF, the probability of
a spanning forest `F` equals the product over connected components `c` of the spanning-tree
probabilities of its projections `compEdgeProj c F`. -/
theorem spanningForestPMF_eq_component_product [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {F : Finset (Sym2 V)}
    (hF : F ∈ spanningForestFinset G) :
    spanningForestPMF G w hw F =
      ∏ c : G.ConnectedComponent,
        @spanningTreePMF c.supp (instS c) c.toSimpleGraph (fun e ↦ w (e.map Subtype.val))
          (fun e he ↦ hw _ (by
            induction e using Sym2.ind with | _ u v => exact show G.Adj u.1 v.1 from he))
          c.connected_toSimpleGraph (@compEdgeProj V G c (instS c) F) := by
  classical
  have hFE := subset_edgeSet_of_mem_spanningForestFinset hF
  have hcomp := (mem_spanningForestFinset_iff_forall_comp instS hFE).mp hF
  have hw_comp : ∀ c : G.ConnectedComponent, ∀ e ∈ c.toSimpleGraph.edgeSet,
      0 < w (e.map Subtype.val) := fun c e he ↦ by
    induction e using Sym2.ind with | _ u v => exact hw _ (show G.Adj u.1 v.1 from he)
  have hW_eq : spanningTreeWeight w F =
      ∏ c : G.ConnectedComponent,
        spanningTreeWeight (fun e ↦ w (e.map Subtype.val))
          (@compEdgeProj V G c (instS c) F) := by
    conv_lhs => rw [← compEdgeLift_proj instS hFE]
    exact spanningTreeWeight_compEdgeLift w _
  have hZ_eq := spanningForestWeightSum_eq_prod G instS w
  rw [spanningForestPMF_apply_of_mem G w hw hF, hW_eq, hZ_eq, ← Finset.prod_div_distrib]
  trans ∏ c ∈ Finset.univ, ENNReal.ofReal
      (spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) (@compEdgeProj V G c (instS c) F) /
        @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph
          (fun e ↦ w (e.map Subtype.val)))
  · exact ENNReal.ofReal_prod_of_nonneg fun c _ ↦ div_nonneg
      (spanningTreeWeight_nonneg fun e he ↦
        (hw_comp c e (@subset_edgeSet_of_mem_spanningTreeFinset c.supp (instS c) _ _
          (hcomp c) e he)).le)
      (@spanningTreeWeightSum_pos c.supp (instS c) c.toSimpleGraph _
        c.connected_toSimpleGraph (hw_comp c)).le
  · exact Finset.prod_congr rfl fun c _ ↦
      (@spanningTreePMF_apply_of_mem c.supp (instS c) c.toSimpleGraph _ (hw_comp c)
        c.connected_toSimpleGraph _ (hcomp c)).symm

private lemma sum_pi_ite_eq_mul_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (i₀ : ι) (p : α i₀ → Prop) [DecidablePred p]
    (w : ∀ i, α i → ℝ) :
    (∑ f : ∀ i, α i, if p (f i₀) then ∏ i, w i (f i) else 0) =
      (∑ x : α i₀, if p x then w i₀ x else 0) *
        ∏ i ∈ Finset.univ.erase i₀, ∑ x : α i, w i x := by
  let eqvSplit : (∀ i, α i) ≃ α i₀ × (∀ i : {i // i ≠ i₀}, α i.1) :=
    { toFun := fun f ↦ ⟨f i₀, fun i ↦ f i.1⟩
      invFun := fun ⟨x₀, xr⟩ i ↦ if h : i = i₀ then h ▸ x₀ else xr ⟨i, h⟩
      left_inv := fun f ↦ funext fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x₀, xr⟩ ↦ Prod.ext (by simp) (funext fun ⟨i, h⟩ ↦ by simp [h]) }
  rw [Fintype.sum_equiv eqvSplit _ (fun q ↦ (if p q.1 then w i₀ q.1 else 0) *
      ∏ i : {i : ι // i ≠ i₀}, w i.1 (q.2 i)) (fun f ↦ by
    by_cases hp : p (f i₀)
    · simp only [hp, ↓reduceIte, eqvSplit, Equiv.coe_fn_mk]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      refine congrArg₂ (· * ·) rfl ?_
      exact Finset.prod_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun i ↦ by simp)
        (fun i ↦ w i (f i))
    · simp [hp, eqvSplit])]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  refine congrArg₂ (· * ·) rfl ?_
  rw [← Fintype.prod_sum (fun (i : {i : ι // i ≠ i₀}) (x : α i.1) ↦ w i.1 x)]
  exact Finset.prod_subtype (Finset.univ.erase i₀) (p := (· ≠ i₀)) (fun i ↦ by simp)
    (fun i ↦ ∑ x : α i, w i x) |>.symm

private lemma spanningForestWeighted_num_eq [Fintype V] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent] [DecidableEq G.ConnectedComponent]
    (instS : ∀ c : G.ConnectedComponent, Fintype c.supp)
    (w : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j) :
    let c₀ := G.connectedComponentMk i
    let i₀ : c₀.supp := ⟨i, rfl⟩
    let j₀ : c₀.supp := ⟨j, c₀.mem_supp_of_adj_mem_supp rfl hadj⟩
    (∑ F ∈ spanningForestFinset G,
      @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) (spanningTreeWeight w F) 0) =
      (∑ T ∈ @spanningTreeFinset c₀.supp (instS c₀) c₀.toSimpleGraph,
        @ite ℝ (s(i₀, j₀) ∈ T) (Classical.propDecidable _)
          (spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) T) 0) *
        ∏ c ∈ Finset.univ.erase c₀,
          @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph
            (fun e ↦ w (e.map Subtype.val)) := by
  intro c₀ i₀ j₀
  let _ : DecidableEq V := Classical.decEq V
  let eqv := spanningForestEquivPi G instS
  let αC : G.ConnectedComponent → Type _ := fun c ↦
    {T : Finset (Sym2 c.supp) // T ∈ @spanningTreeFinset c.supp (instS c) c.toSimpleGraph}
  let _ : DecidableEq c₀.supp := Subtype.instDecidableEq
  have heqv_sum : (∑ F ∈ spanningForestFinset G,
      @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) (spanningTreeWeight w F) 0) =
      ∑ f : ∀ c, αC c,
        if s(i₀, j₀) ∈ (f c₀).1 then
          ∏ c : G.ConnectedComponent,
            spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) (f c).1
        else 0 := by
    rw [← Finset.sum_coe_sort (spanningForestFinset G)]
    refine Fintype.sum_equiv eqv _ _ fun ⟨F, hF⟩ ↦ ?_
    have hFE := subset_edgeSet_of_mem_spanningForestFinset hF
    have hm : s(i, j) ∈ F ↔ s(i₀, j₀) ∈ (eqv ⟨F, hF⟩ c₀).1 := by
      change s(i, j) ∈ F ↔ s(i₀, j₀) ∈ @compEdgeProj V G c₀ (instS c₀) F
      rw [show s(i, j) = (s(i₀, j₀) : Sym2 c₀.supp).map Subtype.val from rfl,
        ← @mem_compEdgeProj_iff V G c₀ (instS c₀)]
    have hW : spanningTreeWeight w F =
        ∏ c : G.ConnectedComponent,
          spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) (eqv ⟨F, hF⟩ c).1 := by
      have hprod := spanningTreeWeight_compEdgeLift w (T := fun c ↦ (eqv ⟨F, hF⟩ c).1)
      have hlift : compEdgeLift (fun c ↦ (eqv ⟨F, hF⟩ c).1) = F :=
        compEdgeLift_proj instS hFE
      rw [← hprod, hlift]
    by_cases hij : s(i, j) ∈ F
    · have hij' : s(i₀, j₀) ∈ (eqv ⟨F, hF⟩ c₀).1 := hm.mp hij
      simp only [hij, hij', ↓reduceIte, hW]
    · have hij' : s(i₀, j₀) ∉ (eqv ⟨F, hF⟩ c₀).1 := mt hm.mpr hij
      simp only [hij, hij', ↓reduceIte]
  rw [heqv_sum, sum_pi_ite_eq_mul_prod (α := αC) c₀ (fun t₀ ↦ s(i₀, j₀) ∈ t₀.1)
    (fun _ t ↦ spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) t.1)]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← Finset.sum_coe_sort (@spanningTreeFinset c₀.supp (instS c₀) c₀.toSimpleGraph)
      (fun T ↦ @ite ℝ (s(i₀, j₀) ∈ T) (Classical.propDecidable _)
        (spanningTreeWeight (fun e ↦ w (e.map Subtype.val)) T) 0)]
    exact Fintype.sum_congr _ _ fun _ ↦ by split_ifs <;> rfl
  · exact Finset.prod_congr rfl fun c _ ↦ by rw [spanningTreeWeightSum_def, Finset.sum_coe_sort]

/-- Edge inclusion probability in a weighted random spanning forest equals the weighted
spanning-tree inclusion probability inside the connected component containing the edge. -/
theorem spanningForestWeightedProb_eq_component [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j)
    [inst₀ : Fintype (G.connectedComponentMk i).supp] :
    let c₀ := G.connectedComponentMk i
    let i₀ : c₀.supp := ⟨i, rfl⟩
    let j₀ : c₀.supp := ⟨j, c₀.mem_supp_of_adj_mem_supp rfl hadj⟩
    spanningForestWeightedProb G w s(i, j) =
      spanningTreeWeightedProb c₀.toSimpleGraph (fun e ↦ w (e.map Subtype.val)) s(i₀, j₀) := by
  intro c₀ i₀ j₀
  rcases (⟨Fintype.ofFinite _⟩ : Nonempty (Fintype G.ConnectedComponent)) with ⟨instC⟩
  rcases (⟨Classical.decEq _⟩ : Nonempty (DecidableEq G.ConnectedComponent)) with ⟨instD⟩
  rcases (⟨fun c : G.ConnectedComponent ↦ Fintype.ofFinite c.supp⟩ :
    Nonempty (∀ c : G.ConnectedComponent, Fintype c.supp)) with ⟨instS⟩
  have hnum := spanningForestWeighted_num_eq G instS w hadj
  have hden := spanningForestWeightSum_eq_prod G instS w
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c₀)] at hden
  have hrest_pos : 0 < ∏ c ∈ Finset.univ.erase c₀,
      @spanningTreeWeightSum c.supp (instS c) c.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val)) := by
    refine Finset.prod_pos fun c _ ↦ @spanningTreeWeightSum_pos c.supp (instS c)
      c.toSimpleGraph _ c.connected_toSimpleGraph fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v => exact hw _ (show G.Adj u.1 v.1 from he)
  have hcongr : ∀ (inst₁ inst₂ : Fintype c₀.supp),
      @spanningTreeWeightedProb c₀.supp inst₁ c₀.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val)) s(i₀, j₀) =
      @spanningTreeWeightedProb c₀.supp inst₂ c₀.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val)) s(i₀, j₀) := fun inst₁ inst₂ ↦ by
    obtain rfl := Subsingleton.elim inst₁ inst₂; rfl
  refine Eq.trans ?_ (hcongr (instS c₀) inst₀)
  rw [spanningForestWeightedProb_def, hnum, hden, mul_div_mul_right _ _ hrest_pos.ne',
    @spanningTreeWeightedProb_def c₀.supp (instS c₀)]

/-- Weighted Kirchhoff resistance–probability identity on arbitrary (possibly disconnected) finite
simple graphs: for any active edge `G.Adj i j`,
`relativeResistance (weightedResistorNetwork G w) i j` equals the weighted random spanning-forest
inclusion probability `spanningForestWeightedProb G w s(i, j)`. -/
theorem relativeResistance_eq_spanningForestWeightedProb [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    relativeResistance (weightedResistorNetwork G w) i j =
      spanningForestWeightedProb G w s(i, j) := by
  classical
  let c₀ := G.connectedComponentMk i
  let _ : Fintype c₀.supp := Fintype.ofFinite c₀.supp
  let i₀ : c₀.supp := ⟨i, rfl⟩; let j₀ : c₀.supp := ⟨j, c₀.mem_supp_of_adj_mem_supp rfl hadj⟩
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  let Nc := weightedResistorNetwork c₀.toSimpleGraph (fun e ↦ w (e.map Subtype.val))
  have hNc_eq : N.induce c₀.supp = Nc := by
    ext u v; rw [ResistorNetwork.induce_conductance]
    by_cases huv : c₀.toSimpleGraph.Adj u v
    · have hadj_uv : G.Adj u.1 v.1 := huv
      rw [weightedResistorNetwork_conductance_of_adj hadj_uv
          (hw _ (G.mem_edgeSet.mpr hadj_uv)).le,
        weightedResistorNetwork_conductance_of_adj huv
          (hw _ (G.mem_edgeSet.mpr hadj_uv)).le]; rfl
    · have hnadj_uv : ¬ G.Adj u.1 v.1 := huv
      rw [weightedResistorNetwork_conductance_of_not_adj G w hnadj_uv,
        weightedResistorNetwork_conductance_of_not_adj c₀.toSimpleGraph _ huv]
  have hS_iso : N.IsIsolated c₀.supp := by
    have hS_eq : {v : V | N.supportGraph.Reachable i v} = c₀.supp := by
      ext v; simp only [Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.mem_supp_iff, hsup]
      exact ⟨fun h ↦ SimpleGraph.ConnectedComponent.sound h.symm,
        fun h ↦ SimpleGraph.ConnectedComponent.exact h.symm⟩
    rw [← hS_eq]; exact N.isIsolated_reachableSet i
  have hR : N.effectiveResistance i j = Nc.effectiveResistance i₀ j₀ := by
    rw [← hNc_eq]
    exact N.effectiveResistance_induce hS_iso (u := i₀) (v := j₀)
      (by rw [hsup]; exact hadj.reachable)
  have hrel : relativeResistance N i j = relativeResistance Nc i₀ j₀ := by
    rw [relativeResistance_def, relativeResistance_def, hR,
      weightedResistorNetwork_conductance_of_adj hadj (hw _ (G.mem_edgeSet.mpr hadj)).le,
      weightedResistorNetwork_conductance_of_adj (show c₀.toSimpleGraph.Adj i₀ j₀ from hadj)
        (hw _ (G.mem_edgeSet.mpr hadj)).le]; rfl
  rw [hrel, spanningForestWeightedProb_eq_component G hw hadj]
  exact relativeResistance_eq_spanningTreeWeightedProb c₀.toSimpleGraph
    (fun e he ↦ by
      induction e using Sym2.ind with | _ u v => exact hw _ (show G.Adj u.1 v.1 from he))
    c₀.connected_toSimpleGraph hadj

/-- Unordered-pair (`Sym2 V`) form of the weighted Kirchhoff resistance–probability identity on an
arbitrary finite weighted simple graph. -/
theorem relativeResistanceSym2_eq_spanningForestWeightedProb [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (e : Sym2 V) :
    relativeResistanceSym2 (weightedResistorNetwork G w) e =
      spanningForestWeightedProb G w e := by
  induction e using Sym2.ind with | _ i j =>
  rw [relativeResistanceSym2_mk]
  by_cases hadj : G.Adj i j
  · exact relativeResistance_eq_spanningForestWeightedProb G hw hadj
  · have hnadj : ¬ (weightedResistorNetwork G w).supportGraph.Adj i j := by
      rwa [weightedResistorNetwork_supportGraph G hw]
    rw [relativeResistance_eq_zero_of_not_adj hnadj,
      spanningForestWeightedProb_eq_zero_of_notMem_edgeSet w (by simpa using hadj)]

end WeightedSpanningTrees

attribute [nolint defsWithUnderscore]
  graphSpanningForestSets ofSimpleGraphVertEquiv spanningTreeWeight spanningTreeFinset
  spanningTreeWeightSum spanningTreeWeightedProb spanningTreePMF spanningForestFinset
  spanningForestWeightSum spanningForestWeightedProb spanningForestPMF compEdgeProj compEdgeLift

end Papers.arxiv_2201_06385

end
