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

public import PaperLib.Combinatorics.SurfaceEmbedding.Examples
public import Papers.arxiv_2201_06385.SpanningTrees

import TauCeti.Combinatorics.Graph.Connectivity.Bond
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# Cycle/Cut Bounds, Cut-Equality, and Expected Combinatorial Curvature (`arXiv:2201.06385v3`)

Formalization of the Appendix A.1 cycle and cut bounds, the Appendix A.1–A.2 cut-equality bridge
criterion and vertex-incident component cuts, and the §4.2.1 / Appendix D.1 combinatorial
curvature (both tree/forest and closed surface embedding Gauss–Bonnet) and expected combinatorial
curvature theorem (Equation (8)) of Devriendt & Lambiotte,
*Discrete curvature on graphs from the effective resistance* (`main_arXiv.tex`,
`arXiv:2201.06385v3`).

## Main declarations

- **Cycle/cut bounds & cut-equality criterion**:
  `Papers.arxiv_2201_06385.sum_cycle_relativeResistanceSym2_le`,
  `Papers.arxiv_2201_06385.one_le_sum_cut_relativeResistanceSym2`,
  `Papers.arxiv_2201_06385.one_le_sum_edgeCut_relativeResistanceSym2`,
  `Papers.arxiv_2201_06385.one_le_sum_bond_relativeResistanceSym2`,
  `Papers.arxiv_2201_06385.sum_cut_relativeResistanceSym2_eq_one_iff`,
  `Papers.arxiv_2201_06385.sum_bond_relativeResistanceSym2_eq_one_iff`,
  `Papers.arxiv_2201_06385.vertexComponentCut`,
  `Papers.arxiv_2201_06385.isBond_vertexComponentCut_of_connected`,
  `Papers.arxiv_2201_06385.sum_neighbor_relativeResistance_eq_sum_vertexComponentCut`,
  `Papers.arxiv_2201_06385.one_le_sum_vertexComponentCut_relativeResistanceSym2`,
  `Papers.arxiv_2201_06385.sum_vertexComponentCut_relativeResistanceSym2_eq_one_iff`.
- **Combinatorial curvature & Equation (8)**:
  `Papers.arxiv_2201_06385.treeEdgeCombCurvature`,
  `Papers.arxiv_2201_06385.treeCombCurvature`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_treeCombCurvature_of_isAcyclic`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_treeCombCurvature_of_isTree`,
  `Papers.arxiv_2201_06385.surfaceCombCurvature`,
  `Papers.arxiv_2201_06385.card_corners_at_vertex_eq_degree`,
  `Papers.arxiv_2201_06385.sum_surfaceCombCurvature`,
  `Papers.arxiv_2201_06385.sum_surfaceCombCurvature_eq_eulerChar`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_expected_forestEdgeCombCurvature`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_expected_treeEdgeCombCurvature`,
  `Papers.arxiv_2201_06385.nodeCurvature_eq_expected_treeCombCurvature`.
- **Witnesses**:
  `Papers.arxiv_2201_06385.exists_weighted_K3_spanningTree_witness`,
  `Papers.arxiv_2201_06385.completeGraphFin4SurfaceEmbedding_surfaceCombCurvature`,
  `Papers.arxiv_2201_06385.exists_weighted_fin4_cutEquality_and_forest_witness`.

## Source correspondence

`main_arXiv.tex` (App. A.1 L577–585 & A.2, §4.2.1 L356–365,
App. D.1 L795–804).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork
open scoped Graph Sym2

/-! ### 1. Cycle Bound, Cut Bound, and Cut-Equality Criterion (Appendix A.1–A.2) -/

section CycleAndCutBounds

variable {V : Type*}

private lemma sum_edges_weightedProb_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (K : Finset (Sym2 V)) :
    ∑ e ∈ K, spanningForestWeightedProb G w e =
      (∑ F ∈ spanningForestFinset G,
        spanningTreeWeight w F * ((K.filter (· ∈ F)).card : ℝ)) /
          spanningForestWeightSum G w := by
  classical simp_rw [spanningForestWeightedProb_def, ← Finset.sum_div]
  rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by by_cases h : e ∈ F <;> simp [h]

/-- **Cycle bound**: along any simple cycle `c` in a finite weighted simple graph `(G, w)` with
positive edge weights `w`, `∑ e ∈ c.edges.toFinset, c_e ω_e ≤ c.length - 1`. -/
theorem sum_cycle_relativeResistanceSym2_le [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) [DecidableEq V] :
    ∑ e ∈ c.edges.toFinset, relativeResistanceSym2 (weightedResistorNetwork G w) e ≤
      (c.length : ℝ) - 1 := by
  classical
  simp_rw [relativeResistanceSym2_eq_spanningForestWeightedProb G hw]
  rw [sum_edges_weightedProb_eq, div_le_iff₀ (spanningForestWeightSum_pos hw),
    spanningForestWeightSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  have hWnn : 0 ≤ spanningTreeWeight w F := spanningTreeWeight_nonneg fun e he ↦
    (hw e (subset_edgeSet_of_mem_spanningForestFinset hF he)).le
  have hnotSub : ¬ (c.edges.toFinset ⊆ F) := fun hsub ↦ by
    have hcF : ∀ e ∈ c.edges, e ∈ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).edgeSet :=
      fun e he ↦ by
        rw [SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
        exact ⟨hsub (List.mem_toFinset.mpr he),
          G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet he)⟩
    exact (mem_spanningForestFinset_iff_maximal.mp hF).prop.2 _
      ((SimpleGraph.Walk.isCycle_transfer hcF).mpr hc)
  have hlt : (c.edges.toFinset.filter (· ∈ F)).card < c.edges.toFinset.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ hnotSub (heq ▸ fun _ he ↦ (Finset.mem_filter.mp he).2)⟩)
  have hlen : c.edges.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
  have hle_nat : (c.edges.toFinset.filter (· ∈ F)).card ≤ c.length - 1 := by omega
  have hpos_len : 1 ≤ c.length := le_trans (by decide : 1 ≤ 3) hc.three_le_length
  have hle_real : ((c.edges.toFinset.filter (· ∈ F)).card : ℝ) ≤ (c.length : ℝ) - 1 := by
    have h1 : ((c.edges.toFinset.filter (· ∈ F)).card : ℝ) ≤ ((c.length - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hle_nat
    have h2 : ((c.length - 1 : ℕ) : ℝ) = (c.length : ℝ) - 1 := by
      rw [Nat.cast_sub hpos_len, Nat.cast_one]
    linarith
  rw [mul_comm (spanningTreeWeight w F) _]
  exact mul_le_mul_of_nonneg_right hle_real hWnn

private lemma card_filter_mem_spanningForest_pos_of_sep [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Finset (Sym2 V)} {a b : V} (hreach : G.Reachable a b)
    (hsep : ¬ (G.deleteEdges (K : Set (Sym2 V))).Reachable a b)
    {F : Finset (Sym2 V)} (hF : F ∈ spanningForestFinset G) :
    1 ≤ (K.filter (· ∈ F)).card := by
  refine Finset.card_pos.mpr (by_contra fun hempty ↦ ?_)
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
  have hF_reach : (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).Reachable a b := by
    have hSF := mem_spanningForestFinset_iff.mp hF
    rw [mem_graphSpanningForestSets_iff] at hSF
    have hSF' := hSF.2
    rw [ofSimpleGraph_restrict_eq G (subset_edgeSet_of_mem_spanningForestFinset hF),
      Graph.isSpanningForest_def] at hSF'
    exact (SimpleGraph.reachable_ofSimpleGraph_iff _ a b).mp
      ((@hSF'.2.2 a b).mpr ((SimpleGraph.reachable_ofSimpleGraph_iff G a b).mpr hreach))
  have hle : SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) ≤ G.deleteEdges (K : Set (Sym2 V)) := by
    rw [SimpleGraph.fromEdgeSet_le, SimpleGraph.edgeSet_deleteEdges]
    exact Set.subset_sdiff.mpr
      ⟨Set.sdiff_subset.trans (subset_edgeSet_of_mem_spanningForestFinset hF),
       Set.disjoint_left.mpr fun e he heK ↦ hempty heK he.1⟩
  exact hsep (hF_reach.mono hle)

/-- **Cut bound**: for any edge set `K : Finset (Sym2 V)` separating two reachable vertices `a, b`
in `G`, `1 ≤ ∑ e ∈ K, c_e ω_e`. -/
theorem one_le_sum_cut_relativeResistanceSym2 [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {K : Finset (Sym2 V)} {a b : V}
    (hreach : G.Reachable a b) (hsep : ¬ (G.deleteEdges (K : Set (Sym2 V))).Reachable a b) :
    1 ≤ ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e := by
  classical
  simp_rw [relativeResistanceSym2_eq_spanningForestWeightedProb G hw]
  rw [sum_edges_weightedProb_eq, le_div_iff₀ (spanningForestWeightSum_pos hw), one_mul,
    spanningForestWeightSum_def]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  have hWnn : 0 ≤ spanningTreeWeight w F := spanningTreeWeight_nonneg fun e he ↦
    (hw e (subset_edgeSet_of_mem_spanningForestFinset hF he)).le
  calc spanningTreeWeight w F = spanningTreeWeight w F * 1 := (mul_one _).symm
    _ ≤ spanningTreeWeight w F * ((K.filter (· ∈ F)).card : ℝ) := mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_filter_mem_spanningForest_pos_of_sep hreach hsep hF) hWnn

/-- **Cut bound (edge-cut form)**: for any nonempty edge cut `K` of `G`, `1 ≤ ∑ e ∈ K, c_e ω_e`. -/
theorem one_le_sum_edgeCut_relativeResistanceSym2 [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {S : Set V} {K : Finset (Sym2 V)}
    (hKS : (K : Set (Sym2 V)) = (Graph.ofSimpleGraph G).edgeCut S) (hKne : K.Nonempty) :
    1 ≤ ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e := by
  obtain ⟨e, he⟩ := hKne
  obtain ⟨a, b, hab, haS, hbS⟩ := Graph.mem_edgeCut_iff.mp (hKS ▸ (Finset.mem_coe.mpr he))
  have hreach : G.Reachable a b := ((Graph.ofSimpleGraph_adj_iff a b).mp ⟨e, hab⟩).reachable
  have hsep : ¬ (G.deleteEdges (K : Set (Sym2 V))).Reachable a b := by
    rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq, hKS]
    exact (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut haS hbS
  exact one_le_sum_cut_relativeResistanceSym2 G hw hreach hsep

/-- **Cut bound (bond form)**: for any bond `K` of `G`, `1 ≤ ∑ e ∈ K, c_e ω_e`. -/
theorem one_le_sum_bond_relativeResistanceSym2 [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {K : Finset (Sym2 V)}
    (hB : (Graph.ofSimpleGraph G).IsBond (K : Set (Sym2 V))) :
    1 ≤ ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e := by
  obtain ⟨S, -, hKS⟩ := hB.isEdgeCut.exists_edgeCut
  exact one_le_sum_edgeCut_relativeResistanceSym2 G hw hKS.symm hB.nonempty

private lemma card_eq_one_of_forall_spanningTree_card_inter_eq_one [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hconn : G.Connected) {K : Finset (Sym2 V)}
    (hKE : (K : Set (Sym2 V)) ⊆ G.edgeSet) {S : Set V}
    (hKS : (K : Set (Sym2 V)) = (Graph.ofSimpleGraph G).edgeCut S) (hKne : K.Nonempty)
    (h_one : ∀ T ∈ spanningTreeFinset G, (K.filter (· ∈ T)).card = 1) : K.card = 1 := by
  classical
  by_contra hne1
  have hlt1 : 1 < K.card := lt_of_le_of_ne (Finset.card_pos.mpr hKne) (Ne.symm hne1)
  obtain ⟨T₀, hT₀⟩ := spanningTreeFinset_nonempty_of_connected hconn
  obtain ⟨e, he_uniq⟩ := Finset.card_eq_one.mp (h_one T₀ hT₀)
  have heK : e ∈ K := (Finset.mem_filter.mp (he_uniq ▸ Finset.mem_singleton_self e)).1
  have heT₀ : e ∈ T₀ := (Finset.mem_filter.mp (he_uniq ▸ Finset.mem_singleton_self e)).2
  have he_only : ∀ f ∈ K, f ∈ T₀ → f = e := fun f hfK hfT ↦
    Finset.mem_singleton.mp (he_uniq ▸ Finset.mem_filter.mpr ⟨hfK, hfT⟩)
  obtain ⟨e', he'K, he'ne⟩ : ∃ e' ∈ K, e' ≠ e := by
    by_contra hno; push Not at hno
    have hle := Finset.card_le_card (fun f hf ↦ Finset.mem_singleton.mpr (hno f hf))
    rw [Finset.card_singleton] at hle; omega
  have he'nT₀ : e' ∉ T₀ := fun he'T ↦ he'ne (he_only e' he'K he'T)
  let T₀_G := SimpleGraph.fromEdgeSet (T₀ : Set (Sym2 V))
  have hT₀_tree : T₀_G.IsTree := (mem_spanningTreeFinset_iff_isTree.mp hT₀).2
  have hT₀E := subset_edgeSet_of_mem_spanningTreeFinset hT₀
  let H := SimpleGraph.fromEdgeSet (insert e' (T₀ : Set (Sym2 V)))
  have hHE : (insert e' (T₀ : Set (Sym2 V))) ⊆ G.edgeSet := Set.insert_subset (hKE he'K) hT₀E
  have hH_le : H ≤ G := by rw [SimpleGraph.fromEdgeSet_le]; exact Set.sdiff_subset.trans hHE
  have hH_conn : H.Connected :=
    hT₀_tree.connected.mono (SimpleGraph.fromEdgeSet_mono (Set.subset_insert _ _))
  have hH_edgeSet : H.edgeSet = insert e' (T₀ : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun f hf hd ↦
      G.not_isDiag_of_mem_edgeSet (hHE hf) hd)
  have hH_card : H.edgeSet.ncard = Fintype.card V := by
    rw [hH_edgeSet, Set.ncard_insert_of_notMem (by simpa using he'nT₀) (Set.toFinite _),
      Set.ncard_coe_finset, card_eq_sub_one_of_mem_spanningTreeFinset hT₀]
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, c, hc⟩ := SimpleGraph.exists_isCycle_of_card_le (G := H)
    (by rw [Nat.card_eq_fintype_card, hH_card])
  have he'_mem_c : e' ∈ c.edges := by
    by_contra he'c
    have hcT₀ : ∀ f ∈ c.edges, f ∈ T₀_G.edgeSet := fun f hf ↦ by
      have hfH := c.edges_subset_edgeSet hf; rw [hH_edgeSet] at hfH
      have hfT₀ : f ∈ (T₀ : Set (Sym2 V)) := hfH.resolve_left (fun hfe' ↦ he'c (hfe' ▸ hf))
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact ⟨hfT₀, G.not_isDiag_of_mem_edgeSet (hT₀E hfT₀)⟩
    exact hT₀_tree.isAcyclic _ ((SimpleGraph.Walk.isCycle_transfer hcT₀).mpr hc)
  let cG : G.Walk u u := c.mapLe hH_le
  have hortho :=
    (cG.isCycle_toGraph_iff.mpr (hc.mapLe hH_le)).ncard_setOf_mem_edges_inter_edgeCut_ne_one S
  rw [← hKS, cG.edges_toGraph, SimpleGraph.Walk.edges_mapLe_eq_edges] at hortho
  have hsub_inter : {f | f ∈ c.edges} ∩ (K : Set (Sym2 V)) ⊆ {e, e'} := fun f ⟨hfc, hfK⟩ ↦ by
    have hfH := c.edges_subset_edgeSet hfc; rw [hH_edgeSet] at hfH
    exact hfH.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl (he_only f hfK h))
  have he_mem_c : e ∈ c.edges := by
    by_contra hec
    have heq_s : {f | f ∈ c.edges} ∩ (K : Set (Sym2 V)) = {e'} := by
      ext f; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨hfc, hfK⟩ ↦ (hsub_inter ⟨hfc, hfK⟩).resolve_left (fun hfe ↦ hec (hfe ▸ hfc)),
        fun hfe' ↦ hfe' ▸ ⟨he'_mem_c, he'K⟩⟩
    rw [heq_s, Set.ncard_singleton] at hortho; exact hortho rfl
  have hlen3 : 3 ≤ c.edges.toFinset.card := by
    rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup, SimpleGraph.Walk.length_edges]
    exact hc.three_le_length
  obtain ⟨e'', he''_mem⟩ : (c.edges.toFinset \ {e, e'}).Nonempty := by
    rw [← Finset.card_pos]
    have hle := Finset.card_sdiff_add_card_inter c.edges.toFinset {e, e'}
    have hinter : (c.edges.toFinset ∩ {e, e'}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  rw [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
    at he''_mem
  obtain ⟨he''_c, he''_ne_e, he''_ne_e'⟩ := he''_mem
  have he''_T₀ : e'' ∈ T₀ := by
    have hfH := c.edges_subset_edgeSet he''_c; rw [hH_edgeSet] at hfH
    exact hfH.resolve_left he''_ne_e'
  let T' := (insert e' T₀).erase e''
  have hT'_conn : (SimpleGraph.fromEdgeSet (T' : Set (Sym2 V))).Connected := by
    have hdel : H.deleteEdges {e''} = SimpleGraph.fromEdgeSet (T' : Set (Sym2 V)) := by
      ext x y
      simp only [H, T', SimpleGraph.deleteEdges_adj, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Finset.coe_erase, Finset.coe_insert, Set.mem_sdiff,
        Set.mem_singleton_iff]
      tauto
    rw [← hdel]
    exact hH_conn.preconnected.connected_deleteEdges_of_not_isBridge
      (fun hbr ↦ hbr.notMem_edges_of_isCycle hc he''_c)
  have hT'_E : (T' : Set (Sym2 V)) ⊆ G.edgeSet := fun f hf ↦ by
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_insert] at hf
    rcases hf.2 with rfl | hfT₀
    · exact hKE he'K
    · exact hT₀E hfT₀
  have hT'_card :
      (SimpleGraph.fromEdgeSet (T' : Set (Sym2 V))).edgeSet.ncard + 1 = Nat.card V := by
    have hdiff : (T' : Set (Sym2 V)) \ Sym2.diagSet = (T' : Set (Sym2 V)) :=
      Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun f hf hd ↦
        G.not_isDiag_of_mem_edgeSet (hT'_E hf) hd)
    rw [SimpleGraph.edgeSet_fromEdgeSet, hdiff, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      Finset.card_erase_of_mem (Finset.mem_insert_of_mem he''_T₀),
      Finset.card_insert_of_notMem he'nT₀, Nat.add_sub_cancel,
      card_eq_sub_one_of_mem_spanningTreeFinset hT₀]
  have hT'_mem : T' ∈ spanningTreeFinset G :=
    mem_spanningTreeFinset_iff_isTree.mpr
      ⟨hT'_E, SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hT'_conn, hT'_card⟩⟩
  have hsub2 : ({e, e'} : Finset (Sym2 V)) ⊆ K.filter (· ∈ T') := fun f hf ↦ by
    rcases Finset.mem_insert.mp hf with rfl | hf'
    · exact Finset.mem_filter.mpr ⟨heK, Finset.mem_erase.mpr ⟨Ne.symm he''_ne_e,
        Finset.mem_insert_of_mem heT₀⟩⟩
    · rw [Finset.mem_singleton.mp hf']
      exact Finset.mem_filter.mpr ⟨he'K, Finset.mem_erase.mpr ⟨Ne.symm he''_ne_e',
        Finset.mem_insert_self _ _⟩⟩
  have h2le := (Finset.card_le_card hsub2).trans_eq (h_one T' hT'_mem)
  rw [Finset.card_pair he'ne.symm] at h2le; omega

/-- Cut-equality criterion: for an edge cut `K ⊆ G.edgeSet` separating two reachable vertices `a, b`
in `G`, `∑ e ∈ K, c_e ω_e = 1` holds if and only if `K` is a singleton bridge `{e}` (and
equivalently every spanning forest meets `K` in one edge). -/
theorem sum_cut_relativeResistanceSym2_eq_one_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {K : Finset (Sym2 V)}
    (hKE : (K : Set (Sym2 V)) ⊆ G.edgeSet) {a b : V} (hreach : G.Reachable a b)
    (hsep : ¬ (G.deleteEdges (K : Set (Sym2 V))).Reachable a b) :
    ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e = 1 ↔
      K.card = 1 ∧ (∀ F ∈ spanningForestFinset G, ((K : Set (Sym2 V)) ∩ F).ncard = 1) ∧
        ∃ e, K = {e} ∧ G.IsBridge e := by
  classical
  constructor
  · intro hsum1
    have hprob1 : ∑ e ∈ K, spanningForestWeightedProb G w e = 1 := by
      simpa only [relativeResistanceSym2_eq_spanningForestWeightedProb G hw] using hsum1
    rw [sum_edges_weightedProb_eq, div_eq_one_iff_eq (spanningForestWeightSum_pos hw).ne',
      spanningForestWeightSum_def] at hprob1
    have h_all_one : ∀ F ∈ spanningForestFinset G, (K.filter (· ∈ F)).card = 1 := fun F hF ↦ by
      have hle_diff : ∑ F' ∈ spanningForestFinset G,
          spanningTreeWeight w F' * (((K.filter (· ∈ F')).card : ℝ) - 1) = 0 := by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hprob1, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun F' hF' ↦ mul_nonneg
        (spanningTreeWeight_nonneg fun e he ↦
          (hw e (subset_edgeSet_of_mem_spanningForestFinset hF' he)).le)
        (sub_nonneg.mpr (by exact_mod_cast
          card_filter_mem_spanningForest_pos_of_sep hreach hsep hF'))).mp hle_diff F hF
      have hWpos : 0 < spanningTreeWeight w F := spanningTreeWeight_pos fun e he ↦
        hw e (subset_edgeSet_of_mem_spanningForestFinset hF he)
      exact Nat.cast_injective (R := ℝ) (by
        simpa using (show ((K.filter (· ∈ F)).card : ℝ) = 1 by
          linarith [(mul_eq_zero.mp hz).resolve_left hWpos.ne']))
    let c₀ := G.connectedComponentMk a
    let _ : Fintype c₀.supp := Fintype.ofFinite c₀.supp
    let S_all : Set V := {v : V | (G.deleteEdges (K : Set (Sym2 V))).Reachable a v}
    let K₀ := K.filter (· ∈ (Graph.ofSimpleGraph G).edgeCut S_all)
    have hK₀_eq_cut : (K₀ : Set (Sym2 V)) = (Graph.ofSimpleGraph G).edgeCut S_all := by
      ext e; simp only [K₀, Finset.coe_filter, Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro he_cut
      have hsub := (Graph.ofSimpleGraph G).edgeCut_setOf_reachable_deleteEdges_subset
        (K : Set (Sym2 V)) a
      have he' : e ∈ (Graph.ofSimpleGraph G).edgeCut
          {y | ((Graph.ofSimpleGraph G).deleteEdges (K : Set (Sym2 V))).Reachable a y} := by
        rw [ofSimpleGraph_deleteEdges_eq]
        simpa only [SimpleGraph.reachable_ofSimpleGraph_iff] using he_cut
      exact hsub he'
    have hK₀_sep : ¬ (G.deleteEdges (K₀ : Set (Sym2 V))).Reachable a b := by
      rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq, hK₀_eq_cut]
      exact (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut
        (SimpleGraph.Reachable.rfl : (G.deleteEdges (K : Set (Sym2 V))).Reachable a a) hsep
    have hge1 := one_le_sum_cut_relativeResistanceSym2 G hw hreach hK₀_sep
    have hK₀_eq : K₀ = K := by
      by_contra hne
      obtain ⟨f, hf⟩ := Finset.nonempty_iff_ne_empty.mpr fun hem ↦ hne
        (Finset.Subset.antisymm (Finset.filter_subset _ _)
          (Finset.sdiff_eq_empty_iff_subset.mp hem))
      have hfpos : 0 < relativeResistanceSym2 (weightedResistorNetwork G w) f := by
        induction f using Sym2.ind with | _ x y =>
        rw [relativeResistanceSym2_mk]
        exact relativeResistance_pos_of_adj
          (by rw [weightedResistorNetwork_supportGraph G hw]; exact hKE (Finset.mem_sdiff.mp hf).1)
      have hsum_sdiff : ∑ e ∈ K \ K₀, relativeResistanceSym2 (weightedResistorNetwork G w) e +
          ∑ e ∈ K₀, relativeResistanceSym2 (weightedResistorNetwork G w) e =
          ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e :=
        Finset.sum_sdiff (Finset.filter_subset (· ∈ (Graph.ofSimpleGraph G).edgeCut S_all) K)
      have hsdiff_pos : 0 < ∑ e ∈ K \ K₀,
          relativeResistanceSym2 (weightedResistorNetwork G w) e :=
        Finset.sum_pos' (fun e _ ↦ relativeResistanceSym2_nonneg _ _) ⟨f, hf, hfpos⟩
      linarith
    have hK_cut : (K : Set (Sym2 V)) = (Graph.ofSimpleGraph G).edgeCut S_all := hK₀_eq ▸ hK₀_eq_cut
    have hK_comp : ∀ e ∈ K, ∃ u v, e = s(u, v) ∧ u ∈ c₀.supp ∧ v ∈ c₀.supp := fun e heK ↦ by
      obtain ⟨x, y, hxy, hxS, _⟩ := Graph.mem_edgeCut_iff.mp (hK_cut ▸ (Finset.mem_coe.mpr heK))
      have hax : G.Reachable a x := hxS.mono (SimpleGraph.deleteEdges_le _)
      have hadj : G.Adj x y := (Graph.ofSimpleGraph_adj_iff x y).mp ⟨e, hxy⟩
      rw [Graph.ofSimpleGraph_isLink] at hxy
      exact ⟨x, y, hxy.1, SimpleGraph.ConnectedComponent.sound hax.symm,
        SimpleGraph.ConnectedComponent.sound (hax.trans hadj.reachable).symm⟩
    let Kc : Finset (Sym2 c₀.supp) := compEdgeProj c₀ K
    have hKc_map : Kc.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ = K := by
      ext e; simp only [Kc, Finset.mem_map, Function.Embedding.coeFn_mk, mem_compEdgeProj_iff]
      refine ⟨fun ⟨_, he', heq⟩ ↦ heq ▸ he', fun heK ↦ ?_⟩
      obtain ⟨x, y, heq, hx, hy⟩ := hK_comp e heK
      subst heq; exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), heK, rfl⟩
    have hKc_cut : (Kc : Set (Sym2 c₀.supp)) =
        (Graph.ofSimpleGraph c₀.toSimpleGraph).edgeCut (Subtype.val ⁻¹' S_all) := by
      ext e; rw [Finset.mem_coe, mem_compEdgeProj_iff, Graph.mem_edgeCut_iff]
      induction e using Sym2.ind with | _ u v =>
      constructor
      · intro heK
        obtain ⟨x, y, hxy, hxS, hyS⟩ := Graph.mem_edgeCut_iff.mp (hK_cut ▸ (Finset.mem_coe.mpr heK))
        rw [Graph.ofSimpleGraph_isLink] at hxy
        rcases Sym2.eq_iff.mp hxy.1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨u, v, ⟨rfl, show G.Adj u.1 v.1 from hKE heK⟩, hxS, hyS⟩
        · exact ⟨v, u, ⟨Sym2.eq_swap, show G.Adj u.1 v.1 from hKE heK⟩, hxS, hyS⟩
      · rintro ⟨x, y, hxy, hxS, hyS⟩
        rw [Graph.ofSimpleGraph_isLink] at hxy
        have hadj : G.Adj u.1 v.1 := (SimpleGraph.mem_edgeSet _).mp hxy.2
        rw [← Finset.mem_coe, hK_cut]
        exact Graph.mem_edgeCut_iff.mpr
          ⟨x.1, y.1, ⟨congrArg (Sym2.map Subtype.val) hxy.1, G.mem_edgeSet.mpr hadj⟩, hxS, hyS⟩
    have hKc_ne : Kc.Nonempty := by
      by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
      rw [hno, Finset.map_empty] at hKc_map
      rw [← hKc_map] at hsep; exact hsep (by simpa using hreach)
    have hKc_E : (Kc : Set (Sym2 c₀.supp)) ⊆ c₀.toSimpleGraph.edgeSet := fun e he ↦ by
      rw [Finset.mem_coe, mem_compEdgeProj_iff] at he
      induction e using Sym2.ind with | _ u v => exact show G.Adj u.1 v.1 from hKE he
    have hKc_one : ∀ T ∈ spanningTreeFinset c₀.toSimpleGraph, (Kc.filter (· ∈ T)).card = 1 := by
      intro T hT
      let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
      let instS : ∀ c : G.ConnectedComponent, Fintype c.supp := fun c ↦ Fintype.ofFinite c.supp
      have hst_congr : ∀ (i₁ i₂ : Fintype c₀.supp),
          @spanningTreeFinset c₀.supp i₁ c₀.toSimpleGraph =
            @spanningTreeFinset c₀.supp i₂ c₀.toSimpleGraph := fun i₁ i₂ ↦ by
        obtain rfl := Subsingleton.elim i₁ i₂; rfl
      choose Tc hTc using fun c : G.ConnectedComponent ↦
        @spanningTreeFinset_nonempty_of_connected c.supp (instS c) c.toSimpleGraph
          c.connected_toSimpleGraph
      let F := compEdgeLift fun c ↦ if h : c = c₀ then h ▸ T else Tc c
      have hFTc : ∀ c, ((if h : c = c₀ then h ▸ T else Tc c : Finset (Sym2 c.supp)) :
          Set (Sym2 c.supp)) ⊆ c.toSimpleGraph.edgeSet := fun c ↦ by
        by_cases h : c = c₀
        · subst h; simpa using subset_edgeSet_of_mem_spanningTreeFinset hT
        · simp only [h, ↓reduceDIte]
          exact @subset_edgeSet_of_mem_spanningTreeFinset c.supp (instS c) _ _ (hTc c)
      have hFE : (F : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
        rw [Finset.mem_coe, mem_compEdgeLift_iff] at he; obtain ⟨c, e', he', rfl⟩ := he
        induction e' using Sym2.ind with | _ u v => exact show G.Adj u.1 v.1 from hFTc c he'
      have hF_mem : F ∈ spanningForestFinset G :=
        (mem_spanningForestFinset_iff_forall_comp instS hFE).mpr fun c ↦ by
          rw [compEdgeProj_lift instS _ c]
          by_cases h : c = c₀
          · subst h; simpa [hst_congr (instS c₀) ‹Fintype c₀.supp›] using hT
          · simp only [h, ↓reduceDIte]; exact hTc c
      have hproj_eq : compEdgeProj c₀ F = T := by
        have h1 : compEdgeProj c₀ F = @compEdgeProj V G c₀ (instS c₀) F := by ext e; simp
        rw [h1, compEdgeProj_lift instS]; simp
      have hfilt_eq : (Kc.filter (· ∈ T)).map
          ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ = K.filter (· ∈ F) := by
        ext e; simp only [Kc, Finset.mem_map, Finset.mem_filter, Function.Embedding.coeFn_mk]
        refine ⟨?_, fun ⟨heK, heF⟩ ↦ ?_⟩
        · rintro ⟨e', ⟨he'K, he'T⟩, heq'⟩
          rw [← heq']
          exact ⟨(mem_compEdgeProj_iff c₀).mp he'K,
            (mem_compEdgeProj_iff c₀).mp (hproj_eq.symm ▸ he'T)⟩
        · obtain ⟨x, y, heq, hx, hy⟩ := hK_comp e heK
          subst heq
          refine ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ⟨(mem_compEdgeProj_iff c₀).mpr heK, ?_⟩, rfl⟩
          rw [← hproj_eq, mem_compEdgeProj_iff]; exact heF
      rw [← h_all_one F hF_mem, ← hfilt_eq, Finset.card_map]
    have hK1 : K.card = 1 := by
      rw [← hKc_map, Finset.card_map]
      exact card_eq_one_of_forall_spanningTree_card_inter_eq_one c₀.connected_toSimpleGraph
        hKc_E hKc_cut hKc_ne hKc_one
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hK1
    have he_br : G.IsBridge e := by
      induction e using Sym2.ind with | _ x y =>
      have hex : s(x, y) ∈ (Graph.ofSimpleGraph G).edgeCut S_all := by
        rw [← hK_cut, he_eq]; simp
      obtain ⟨p, q, hpq, hpS, hqS⟩ := Graph.mem_edgeCut_iff.mp hex
      rw [Graph.ofSimpleGraph_isLink] at hpq
      have hsp : ¬ (G.deleteEdges {s(x, y)}).Reachable p q := by
        rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq,
          ← Finset.coe_singleton, ← he_eq, hK_cut]
        exact (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut hpS hqS
      rcases Sym2.eq_iff.mp hpq.1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SimpleGraph.isBridge_iff.mpr hsp
      · exact SimpleGraph.isBridge_iff.mpr fun h ↦ hsp h.symm
    refine ⟨hK1, fun F hF ↦ ?_, e, he_eq, he_br⟩
    have hcoe : (K : Set (Sym2 V)) ∩ F = ↑(K.filter (· ∈ F)) := by ext; simp
    rw [hcoe, Set.ncard_coe_finset]; exact h_all_one F hF
  · rintro ⟨_, _, e, rfl, he_br⟩
    rw [Finset.sum_singleton]
    have heG : e ∈ G.edgeSet := hKE (by simp)
    induction e using Sym2.ind with | _ x y =>
    rw [relativeResistanceSym2_mk]
    exact (relativeResistance_eq_one_iff_isBridge
      (by rwa [weightedResistorNetwork_supportGraph G hw])).mpr
        (by rwa [weightedResistorNetwork_supportGraph G hw])

/-- Bond form of the cut-equality criterion: `∑ e ∈ K, c_e ω_e = 1` holds for a bond `K` iff
`K` is a singleton bridge `{e}` (equivalently, every spanning forest meets `K` in one edge). -/
theorem sum_bond_relativeResistanceSym2_eq_one_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {K : Finset (Sym2 V)}
    (hB : (Graph.ofSimpleGraph G).IsBond (K : Set (Sym2 V))) :
    ∑ e ∈ K, relativeResistanceSym2 (weightedResistorNetwork G w) e = 1 ↔
      K.card = 1 ∧ (∀ F ∈ spanningForestFinset G, ((K : Set (Sym2 V)) ∩ F).ncard = 1) ∧
        ∃ e, K = {e} ∧ G.IsBridge e := by
  obtain ⟨S, -, hKS⟩ := hB.isEdgeCut.exists_edgeCut
  obtain ⟨e, he⟩ := hB.nonempty
  obtain ⟨a, b, hab, haS, hbS⟩ := Graph.mem_edgeCut_iff.mp (hKS ▸ he)
  have hKE : (K : Set (Sym2 V)) ⊆ G.edgeSet := by
    rw [← Graph.edgeSet_ofSimpleGraph]; exact hKS ▸ (Graph.ofSimpleGraph G).edgeCut_subset_edgeSet
  have hreach : G.Reachable a b := ((Graph.ofSimpleGraph_adj_iff a b).mp ⟨e, hab⟩).reachable
  have hsep : ¬ (G.deleteEdges (K : Set (Sym2 V))).Reachable a b := by
    rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq, ← hKS]
    exact (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut haS hbS
  exact sum_cut_relativeResistanceSym2_eq_one_iff G hw hKE hreach hsep

/-! #### Vertex-Incident Component Cuts (`G \ {i}`, for Appendix A.2) -/

/-- Edge cut of `G` consisting of all edges incident to `i` whose other endpoint lies in
connected component `C` of `G \ {i}`. -/
noncomputable def vertexComponentCut [Fintype V] (G : SimpleGraph V) (i : V)
    (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V)
    (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i}ᶜ : Set V), u ∈ C ∧ e = s(i, u.1))
    (Classical.decPred _) Finset.univ

theorem vertexComponentCut_def [Fintype V] (G : SimpleGraph V) (i : V)
    (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) :
    vertexComponentCut G i C = @Finset.filter (Sym2 V)
      (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i}ᶜ : Set V), u ∈ C ∧ e = s(i, u.1))
      (Classical.decPred _) Finset.univ := by unfold vertexComponentCut; rfl

@[simp, grind =] theorem mem_vertexComponentCut_iff [Fintype V] {G : SimpleGraph V} {i : V}
    {C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent} {e : Sym2 V} :
    e ∈ vertexComponentCut G i C ↔
      ∃ u : ({i}ᶜ : Set V), u ∈ C ∧ G.Adj i u.1 ∧ e = s(i, u.1) := by
  classical rw [vertexComponentCut_def]
  have hmem : e ∈ @Finset.filter (Sym2 V)
      (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i}ᶜ : Set V), u ∈ C ∧ e = s(i, u.1))
      (Classical.decPred _) Finset.univ ↔
      e ∈ G.edgeSet ∧ ∃ u : ({i}ᶜ : Set V), u ∈ C ∧ e = s(i, u.1) := by
    convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))
  rw [hmem]
  exact ⟨fun ⟨heG, u, hu, he⟩ ↦ ⟨u, hu, by simpa [he] using heG, he⟩,
    fun ⟨u, hu, hadj, he⟩ ↦ ⟨by simpa [he] using hadj, u, hu, he⟩⟩

theorem vertexComponentCut_subset_edgeSet [Fintype V] (G : SimpleGraph V) (i : V)
    (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) :
    (vertexComponentCut G i C : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦
  let ⟨_, _, hadj, h⟩ := mem_vertexComponentCut_iff.mp he; h ▸ G.mem_edgeSet.mpr hadj

theorem vertexComponentCut_eq_edgeCut [Fintype V] (G : SimpleGraph V) (i : V)
    (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) :
    (vertexComponentCut G i C : Set (Sym2 V)) =
      (Graph.ofSimpleGraph G).edgeCut (Subtype.val '' C.supp) := by
  ext e; rw [Finset.mem_coe, mem_vertexComponentCut_iff, Graph.mem_edgeCut_iff]
  constructor
  · rintro ⟨u, hu, hadj, rfl⟩
    exact ⟨u.1, i, ⟨Sym2.eq_swap, G.mem_edgeSet.mpr hadj⟩, ⟨u, hu, rfl⟩,
      fun ⟨v, _, hv⟩ ↦ v.2 hv⟩
  · rintro ⟨_, y, hxy, ⟨u, hu, rfl⟩, hy⟩
    rw [Graph.ofSimpleGraph_isLink] at hxy
    have hadj : G.Adj u.1 y := G.mem_edgeSet.mp (hxy.1 ▸ hxy.2)
    have hyi : y = i := by
      by_contra hne
      exact hy ⟨⟨y, hne⟩,
        C.mem_supp_of_adj_mem_supp hu (show (G.induce _).Adj u ⟨y, hne⟩ from hadj), rfl⟩
    subst hyi; exact ⟨u, hu, hadj.symm, hxy.1.trans Sym2.eq_swap⟩

theorem vertexComponentCut_nonempty_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) :
    (vertexComponentCut G i C).Nonempty := by
  obtain ⟨u, hu⟩ := C.nonempty_supp; obtain ⟨p⟩ := hconn.preconnected u.1 i
  obtain ⟨e, _, he⟩ := p.toGraph.exists_mem_edges_mem_edgeCut (S := Subtype.val '' C.supp)
    ⟨u, hu, rfl⟩ (fun ⟨v, _, hv⟩ ↦ v.2 hv)
  rw [← vertexComponentCut_eq_edgeCut] at he; exact ⟨e, he⟩

/-- On a connected finite graph `G`, every vertex-component cut separating a component `C` of
`G \ {i}` from `i` is a bond of `Graph.ofSimpleGraph G`. -/
theorem isBond_vertexComponentCut_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) (C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent) :
    (Graph.ofSimpleGraph G).IsBond (vertexComponentCut G i C : Set (Sym2 V)) := by
  classical
  rw [vertexComponentCut_eq_edgeCut]
  let S : Set V := Subtype.val '' C.supp
  rw [(ofSimpleGraph_connected_iff G).mpr hconn |>.isBond_edgeCut_iff (by simp)]
  have hind_conn : ∀ R : Set V, (G.induce R).Connected →
      ((Graph.ofSimpleGraph G).induce R).Connected := fun R hR ↦ by
    rw [Graph.connected_iff_forall_reachable]
    obtain ⟨v₀⟩ := hR.nonempty
    have hwalk : ∀ {a b : R}, (G.induce R).Walk a b →
        ((Graph.ofSimpleGraph G).induce R).Reachable a.1 b.1 := fun q ↦ by
      induction q with
      | @nil a => exact Graph.Reachable.refl (by simp [a.2])
      | @cons a b c hab _ ih =>
        have hlink : ((Graph.ofSimpleGraph G).induce R).IsLink s(a.1, b.1) a.1 b.1 := by
          rw [Graph.induce_isLink]; exact ⟨⟨rfl, G.mem_edgeSet.mpr hab⟩, a.2, b.2⟩
        exact hlink.reachable.trans ih
    refine ⟨⟨v₀.1, by simp [v₀.2]⟩, fun x y hx hy ↦ ?_⟩
    obtain ⟨p⟩ := hR.preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact hwalk p
  rw [Graph.vertexSet_ofSimpleGraph, show (Set.univ \ S) = Sᶜ from by ext; simp]
  refine ⟨hind_conn S ?_, hind_conn Sᶜ ?_⟩
  · refine { preconnected := fun x y ↦ ?_,
             nonempty := let ⟨u, hu⟩ := C.nonempty_supp; ⟨⟨u.1, ⟨u, hu, rfl⟩⟩⟩ }
    obtain ⟨p⟩ := C.connected_toSimpleGraph.preconnected
      ⟨x.2.choose, x.2.choose_spec.1⟩ ⟨y.2.choose, y.2.choose_spec.1⟩
    have hp := p.map ({ toFun := fun u ↦ ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
                        map_rel' := fun hadj' ↦ hadj' } : C.toSimpleGraph →g G.induce S)
    change (G.induce S).Walk ⟨x.2.choose.1, ⟨x.2.choose, x.2.choose_spec.1, rfl⟩⟩
      ⟨y.2.choose.1, ⟨y.2.choose, y.2.choose_spec.1, rfl⟩⟩ at hp
    have hx_eq : (⟨x.2.choose.1, ⟨x.2.choose, x.2.choose_spec.1, rfl⟩⟩ : S) = x :=
      Subtype.ext x.2.choose_spec.2
    have hy_eq : (⟨y.2.choose.1, ⟨y.2.choose, y.2.choose_spec.1, rfl⟩⟩ : S) = y :=
      Subtype.ext y.2.choose_spec.2
    rw [hx_eq, hy_eq] at hp; exact ⟨hp⟩
  · have hi_mem : i ∈ Sᶜ := fun ⟨v, _, hv⟩ ↦ v.2 hv
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨i, hi_mem⟩⟩ }
    have hreach_i : ∀ z : (Sᶜ : Set V), (G.induce Sᶜ).Reachable z ⟨i, hi_mem⟩ := fun ⟨z, hz⟩ ↦ by
      by_cases hzi : z = i
      · subst hzi; exact SimpleGraph.Reachable.rfl
      · let C' := (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨z, hzi⟩
        have hCC' : C' ≠ C := fun h ↦ hz ⟨⟨z, hzi⟩, h ▸ rfl, rfl⟩
        obtain ⟨e, he⟩ := vertexComponentCut_nonempty_of_connected hconn i C'
        obtain ⟨u, hu, hadj, _⟩ := mem_vertexComponentCut_iff.mp he
        have huS : u.1 ∈ Sᶜ := fun ⟨v, hvC, hv⟩ ↦
          hCC' (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu (Subtype.ext hv ▸ hvC))
        have hlift_C' : ∀ {a b : C'.supp}, C'.toSimpleGraph.Reachable a b →
            ∀ (ha : a.1.1 ∈ Sᶜ) (hb : b.1.1 ∈ Sᶜ),
              (G.induce Sᶜ).Reachable ⟨a.1.1, ha⟩ ⟨b.1.1, hb⟩ := fun ⟨p⟩ ha _ ↦
          ⟨p.map ({ toFun := fun w ↦ ⟨w.1.1, by
                      rintro ⟨v, hvC, hv⟩
                      exact hCC' (SimpleGraph.ConnectedComponent.eq_of_common_vertex w.2
                        (Subtype.ext hv ▸ hvC))⟩
                    map_rel' := fun hadj' ↦ hadj' } : C'.toSimpleGraph →g G.induce Sᶜ)⟩
        have hr_zu : (G.induce Sᶜ).Reachable ⟨z, hz⟩ ⟨u.1, huS⟩ :=
          hlift_C' (C'.connected_toSimpleGraph.preconnected ⟨⟨z, hzi⟩, rfl⟩ ⟨u, hu⟩) hz huS
        exact hr_zu.trans (SimpleGraph.Adj.reachable hadj.symm)
    exact (hreach_i x).trans (hreach_i y).symm

/-- **Vertex-incident cut partition**. -/
theorem sum_neighbor_relativeResistance_eq_sum_vertexComponentCut [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (i : V) [Fintype (G.neighborSet i)]
    [Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent] :
    ∑ j ∈ G.neighborFinset i, relativeResistance (weightedResistorNetwork G w) i j =
      ∑ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
        ∑ e ∈ vertexComponentCut G i C,
          relativeResistanceSym2 (weightedResistorNetwork G w) e := by
  classical
  have hcomp : ∀ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
      (∑ e ∈ vertexComponentCut G i C,
        relativeResistanceSym2 (weightedResistorNetwork G w) e) =
        ∑ j ∈ G.neighborFinset i,
          if hj : j ≠ i then
            if (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hj⟩ = C then
              relativeResistance (weightedResistorNetwork G w) i j else 0
          else 0 := by
    intro C
    have hfilt_eq : (∑ j ∈ G.neighborFinset i,
        if hj : j ≠ i then
          if (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hj⟩ = C then
            relativeResistance (weightedResistorNetwork G w) i j else 0
        else 0) =
        ∑ j ∈ (G.neighborFinset i).filter (fun j ↦
          ∃ hj : j ≠ i, (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hj⟩ = C),
          relativeResistance (weightedResistorNetwork G w) i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ≠ i <;> simp [hj]
    rw [hfilt_eq]
    refine Finset.sum_bij (fun e he ↦ (mem_vertexComponentCut_iff.mp he).choose.1)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun j hj ↦ ?_) (fun e he ↦ ?_)
    · have hspec := (mem_vertexComponentCut_iff.mp he).choose_spec
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset i _).mpr hspec.2.1,
        ⟨hspec.2.1.ne.symm, hspec.1⟩⟩
    · have h1 := (mem_vertexComponentCut_iff.mp he₁).choose_spec
      have h2 := (mem_vertexComponentCut_iff.mp he₂).choose_spec
      rw [h1.2.2, h2.2.2, h]
    · obtain ⟨hjN, hjne, hjC⟩ := Finset.mem_filter.mp hj
      have hmem : s(i, j) ∈ vertexComponentCut G i C := mem_vertexComponentCut_iff.mpr
        ⟨⟨j, hjne⟩, hjC, (G.mem_neighborFinset i j).mp hjN, rfl⟩
      refine ⟨s(i, j), hmem, ?_⟩
      have hu := (mem_vertexComponentCut_iff.mp hmem).choose_spec.2.2
      rcases Sym2.eq_iff.mp hu with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm
      · exact absurd h1.symm (mem_vertexComponentCut_iff.mp hmem).choose.2
    · have he_eq : e = s(i, (mem_vertexComponentCut_iff.mp he).choose.1) :=
        (mem_vertexComponentCut_iff.mp he).choose_spec.2.2
      conv_lhs => rw [he_eq, relativeResistanceSym2_mk]
  simp_rw [hcomp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjne : j ≠ i := ((G.mem_neighborFinset i j).mp hj).ne.symm
  let Cj := (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hjne⟩
  rw [Finset.sum_eq_single Cj (fun C _ hC ↦ by
    simp [Cj, hjne, hC.symm]) (fun h ↦ absurd (Finset.mem_univ Cj) h)]
  simp [Cj, hjne]

theorem one_le_sum_vertexComponentCut_relativeResistanceSym2 [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V}
    {C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent}
    (hne : (vertexComponentCut G i C).Nonempty) :
    1 ≤ ∑ e ∈ vertexComponentCut G i C,
      relativeResistanceSym2 (weightedResistorNetwork G w) e :=
  one_le_sum_edgeCut_relativeResistanceSym2 G hw (vertexComponentCut_eq_edgeCut G i C) hne

/-- Equality criterion on every nonempty vertex-incident component cut `vertexComponentCut G i C`.
-/
theorem sum_vertexComponentCut_relativeResistanceSym2_eq_one_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V}
    {C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent}
    (hne : (vertexComponentCut G i C).Nonempty) :
    ∑ e ∈ vertexComponentCut G i C, relativeResistanceSym2 (weightedResistorNetwork G w) e = 1 ↔
      (vertexComponentCut G i C).card = 1 ∧
        (∀ F ∈ spanningForestFinset G, ((vertexComponentCut G i C : Set (Sym2 V)) ∩ F).ncard = 1) ∧
        ∃ e, vertexComponentCut G i C = {e} ∧ G.IsBridge e := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u, hu, hadj, rfl⟩ := mem_vertexComponentCut_iff.mp he₀
  have hsep : ¬ (G.deleteEdges (vertexComponentCut G i C : Set (Sym2 V))).Reachable i u.1 := by
    rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq,
      vertexComponentCut_eq_edgeCut]
    have haS : u.1 ∈ Subtype.val '' C.supp := ⟨u, hu, rfl⟩
    have hiS : i ∉ Subtype.val '' C.supp := fun ⟨v, _, hv⟩ ↦ v.2 hv
    exact fun hr ↦ (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut haS hiS hr.symm
  exact sum_cut_relativeResistanceSym2_eq_one_iff G hw
    (vertexComponentCut_subset_edgeSet G i C) hadj.reachable hsep

end CycleAndCutBounds

/-! ### 2. Combinatorial Curvature, Gauss–Bonnet, and Equation (8) (§4.2.1 & Appendix D.1) -/

section CombinatorialCurvature

variable {V : Type*}

/-- Combinatorial curvature `1 - d_T(i) / 2` of an edge subset `T : Finset (Sym2 V)` at `i`. -/
noncomputable def treeEdgeCombCurvature (T : Finset (Sym2 V)) (i : V) : ℝ :=
  1 - ((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) T).card : ℝ) / 2

theorem treeEdgeCombCurvature_def (T : Finset (Sym2 V)) (i : V) :
    treeEdgeCombCurvature T i =
      1 - ((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) T).card : ℝ) / 2 := by
  unfold treeEdgeCombCurvature; rfl

/-- Combinatorial curvature `1 - d_T(i) / 2` of a tree/forest `T : SimpleGraph V`. -/
noncomputable def treeCombCurvature (T : SimpleGraph V) [Fintype V] (i : V) : ℝ :=
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  1 - (T.degree i : ℝ) / 2

theorem treeCombCurvature_def (T : SimpleGraph V) [Fintype V] (i : V) :
    treeCombCurvature T i =
      let _ : DecidableRel T.Adj := Classical.decRel T.Adj
      1 - (T.degree i : ℝ) / 2 := by unfold treeCombCurvature; rfl

@[simp, grind =] theorem treeCombCurvature_apply (T : SimpleGraph V) [Fintype V] (i : V)
    [Fintype (T.neighborSet i)] : treeCombCurvature T i = 1 - (T.degree i : ℝ) / 2 := by
  classical rw [treeCombCurvature_def]
  refine congrArg (fun d : ℕ ↦ 1 - (d : ℝ) / 2) ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun x _ ↦ x) (fun _ hx ↦ by simpa using hx)
    (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩)

theorem treeEdgeCombCurvature_eq_treeCombCurvature [Fintype V] {T : Finset (Sym2 V)}
    (hT : ∀ e ∈ T, ¬ e.IsDiag) (i : V) :
    treeEdgeCombCurvature T i =
      treeCombCurvature (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) i := by
  let _ : Fintype ((SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).neighborSet i) := Fintype.ofFinite _
  rw [treeEdgeCombCurvature_def, treeCombCurvature_apply,
    ← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) T).card =
      ((SimpleGraph.fromEdgeSet (T : Set (Sym2 V))).neighborFinset i).card := by
    symm
    refine Finset.card_bij (fun j _ ↦ s(i, j)) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
      (fun e he ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj] at hj
      exact (@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) T s(i, j)).mpr
        ⟨hj.1, Sym2.mem_mk_left i j⟩
    · rw [SimpleGraph.mem_neighborFinset, SimpleGraph.fromEdgeSet_adj] at hj₁
      rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2
      · exact absurd h2.symm hj₁.2
    · obtain ⟨heT, hie⟩ := (@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) T e).mp he
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.mp hie
      have hne : i ≠ j := fun heq ↦ hT s(i, j) heT (heq ▸ Sym2.mk_isDiag_iff.mpr rfl)
      exact ⟨j, (SimpleGraph.mem_neighborFinset _ i j).mpr
        (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨heT, hne⟩), rfl⟩
  rw [hcard]

/-- On any finite forest, resistance curvature equals combinatorial curvature `1 - d_i / 2`. -/
theorem nodeCurvature_eq_treeCombCurvature_of_isAcyclic [Fintype V] (T : SimpleGraph V)
    (hacyc : T.IsAcyclic) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork T w) i = treeCombCurvature T i := by
  classical
  let N := weightedResistorNetwork T w
  have hsup : N.supportGraph = T := weightedResistorNetwork_supportGraph T hw
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i, treeCombCurvature_apply T]
  have hsum : (∑ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j) =
      (T.degree i : ℝ) := by
    have hfin : N.supportGraph.neighborFinset i = T.neighborFinset i := by ext j; simp [hsup]
    rw [hfin, ← T.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadj : N.supportGraph.Adj i j := by rwa [hsup, ← T.mem_neighborFinset]
    have hbr : N.supportGraph.IsBridge s(i, j) := by
      rw [hsup]
      exact SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hacyc
        ((T.mem_neighborFinset i j).mp hj)
    have h1 := (relativeResistance_eq_one_iff_isBridge hadj).mpr hbr
    rw [h1, Nat.cast_one]
  rw [hsum]; ring

/-- On any finite tree `T`, resistance curvature equals combinatorial curvature `1 - d_i / 2`. -/
theorem nodeCurvature_eq_treeCombCurvature_of_isTree [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork T w) i = treeCombCurvature T i :=
  nodeCurvature_eq_treeCombCurvature_of_isAcyclic T hT.isAcyclic hw i

section SurfaceCombinatorialCurvature

universe u w

/-- Combinatorial curvature on a closed 2-cell surface embedding `Φ : G.SurfaceEmbedding`:
`p_i^{(co)} = 1 - d_i / 2 + ∑_{f ∋ i} 1 / d_f` (counting multiplicities per face corner). -/
noncomputable def surfaceCombCurvature {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] (i : V) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
  1 - (G.degree i : ℝ) / 2 +
    ∑ f : Φ.Face,
      ((@Finset.filter (Fin (Φ.sides f)) (fun k ↦ (Φ.side f k).fst = i)
        (Classical.decPred _) Finset.univ).card : ℝ) / (Φ.sides f : ℝ)

theorem surfaceCombCurvature_def {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] (i : V) :
    surfaceCombCurvature Φ i =
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      let _ : Fintype Φ.Face := Fintype.ofFinite Φ.Face
      1 - (G.degree i : ℝ) / 2 +
        ∑ f : Φ.Face,
          ((@Finset.filter (Fin (Φ.sides f)) (fun k ↦ (Φ.side f k).fst = i)
            (Classical.decPred _) Finset.univ).card : ℝ) / (Φ.sides f : ℝ) := by
  unfold surfaceCombCurvature; rfl

theorem surfaceCombCurvature_apply {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Fintype Φ.Face] (i : V) :
    surfaceCombCurvature Φ i =
      1 - (G.degree i : ℝ) / 2 +
        ∑ f : Φ.Face,
          ((Finset.univ.filter fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst = i).card : ℝ) /
            (Φ.sides f : ℝ) := by
  classical rw [surfaceCombCurvature_def]
  dsimp only
  congr 1
  · refine congrArg (fun d : ℕ ↦ 1 - (d : ℝ) / 2) ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun x _ ↦ x) (fun _ hx ↦ by simpa using hx)
      (fun _ _ _ _ h ↦ h) (fun x hx ↦ ⟨x, by simpa using hx, rfl⟩)
  · have hF_eq : Fintype.ofFinite Φ.Face = ‹Fintype Φ.Face› := Subsingleton.elim _ _
    rw [hF_eq]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    exact congrArg (fun s : Finset (Fin (Φ.sides f)) ↦ (s.card : ℝ) / (Φ.sides f : ℝ))
      (by ext k; simp)

/-- At every vertex `i` of a closed surface embedding `Φ`, the total number of face corners
incident to `i` equals `G.degree i`. -/
theorem card_corners_at_vertex_eq_degree {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] [DecidableRel G.Adj] [DecidableEq V]
    [Fintype Φ.Face] (i : V) :
    ∑ f : Φ.Face, (Finset.univ.filter fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst = i).card =
      G.degree i := by
  classical
  let S := Φ.toSurfaceModel
  let _ : Fintype S.Corner := Fintype.ofFinite _
  let _ : Fintype {c : S.Corner // S.cornerVertex c = i} := Fintype.ofFinite _
  let _ : Finite (S.vertexLink i).E :=
    inferInstanceAs (Finite ({c : S.Corner // S.cornerVertex c = i} × Bool))
  let _ : Fintype (S.vertexLink i).E := Fintype.ofFinite _
  let _ : Finite S.graph.E := Φ.finite_dart
  let _ : Finite (S.vertexLink i).V :=
    inferInstanceAs (Finite {e : S.graph.E // S.graph.src e = i})
  let _ : Fintype (S.vertexLink i).V := Fintype.ofFinite _
  have h1 : (∑ f : Φ.Face,
      (Finset.univ.filter fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst = i).card) =
      Nat.card {c : S.Corner // S.cornerVertex c = i} := by
    let eqvC : {c : S.Corner // S.cornerVertex c = i} ≃
        Σ f : Φ.Face, {k : Fin (Φ.sides f) // (Φ.side f k).fst = i} :=
      { toFun := fun ⟨c, hc⟩ ↦ ⟨c.1, ⟨c.2, by
          have hc' : (S.side c.1 c.2).fst = i := by
            rw [← S.outgoing_def]
            change S.graph.src (S.outgoing ⟨c.1, c.2⟩) = i
            rw [S.src_outgoing]; exact hc
          exact hc'⟩⟩
        invFun := fun ⟨f, ⟨k, hk⟩⟩ ↦ ⟨⟨f, k⟩, by
          rw [← S.src_outgoing, S.outgoing_def]; exact hk⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr eqvC, Nat.card_sigma]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h2 : Nat.card (S.vertexLink i).E = 2 * Nat.card {c : S.Corner // S.cornerVertex c = i} := by
    change Nat.card ({c : S.Corner // S.cornerVertex c = i} × Bool) = _
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  have h3 : Nat.card (S.vertexLink i).E = 2 * Nat.card (S.vertexLink i).V := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := (S.vertexLink i).src) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    have hdeg : ∀ e : (S.vertexLink i).V,
        (Finset.univ.filter fun d : (S.vertexLink i).E ↦ (S.vertexLink i).src d = e).card = 2 := by
      intro ⟨e, he⟩
      have hld := TauCeti.SurfaceModel.isClosed_iff_forall_linkDegree_eq_two.mp
        Φ.toSurfaceModel_isClosed e
      rw [S.linkDegree_def] at hld
      have heqQ : {d : (S.vertexLink i).E // (S.vertexLink i).src d = ⟨e, he⟩} ≃
          {d : (S.vertexLink (S.graph.src e)).E // ((S.vertexLink _).src d).1 = e} := by
        subst he
        exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, congrArg Subtype.val hd⟩, fun ⟨d, hd⟩ ↦ ⟨d, Subtype.ext hd⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr heqQ, hld]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
    ring
  have h4 : Nat.card (S.vertexLink i).V = G.degree i := by
    let eqvV : (S.vertexLink i).V ≃ G.neighborSet i :=
      { toFun := fun ⟨d, hd⟩ ↦ ⟨d.snd, (show d.fst = i from hd) ▸ d.adj⟩
        invFun := fun ⟨w, hw⟩ ↦ ⟨⟨(i, w), hw⟩, rfl⟩
        left_inv := fun ⟨⟨⟨a, b⟩, hab⟩, h⟩ ↦ by change a = i at h; subst h; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr eqvV, Nat.card_coe_set_eq, G.ncard_neighborSet i]
  omega

/-- **Discrete Gauss--Bonnet Theorem**: on any closed 2-cell surface embedding `Φ`,
`∑ i, p_i^{(co)} = |V| - |E| + |F|`. -/
theorem sum_surfaceCombCurvature {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] [Fintype Φ.Face] [Fintype G.edgeSet] :
    ∑ i : V, surfaceCombCurvature Φ i =
      (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) + (Fintype.card Φ.Face : ℝ) := by
  classical
  simp_rw [surfaceCombCurvature_apply Φ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.sum_div]
  have hdeg_sum : (∑ i : V, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    let _ : Fintype V(Graph.ofSimpleGraph G) := Fintype.ofFinite _
    let _ : Fintype E(Graph.ofSimpleGraph G) := Fintype.ofFinite _
    have hE := (Graph.ofSimpleGraph G).sum_degree_eq_two_mul_card_edgeSet
    have hEcard : Fintype.card E(Graph.ofSimpleGraph G) = G.edgeFinset.card := by
      rw [← G.card_edgeSet]; exact Fintype.card_congr (Equiv.refl _)
    have hdeg_eq : (∑ x : V(Graph.ofSimpleGraph G), (Graph.ofSimpleGraph G).degree x.1) =
        ∑ x : V, G.degree x :=
      Fintype.sum_equiv (ofSimpleGraphVertEquiv G) _ _
        fun x ↦ Graph.degree_ofSimpleGraph G x.1
    rw [hdeg_eq, hEcard] at hE; exact_mod_cast hE
  have hface_sum : (∑ i : V, ∑ f : Φ.Face,
      ((Finset.univ.filter fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst = i).card : ℝ) /
        (Φ.sides f : ℝ)) = (Fintype.card Φ.Face : ℝ) := by
    rw [Finset.sum_comm]
    calc ∑ f : Φ.Face, ∑ i : V,
          ((Finset.univ.filter fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst = i).card : ℝ) /
            (Φ.sides f : ℝ)
        = ∑ f : Φ.Face, (∑ i : V,
            ((Finset.univ.filter fun k : Fin (Φ.sides f) ↦
              (Φ.side f k).fst = i).card : ℝ)) / (Φ.sides f : ℝ) :=
          Finset.sum_congr rfl fun f _ ↦ (Finset.sum_div _ _ _).symm
      _ = ∑ f : Φ.Face, (Φ.sides f : ℝ) / (Φ.sides f : ℝ) := by
          refine Finset.sum_congr rfl fun f _ ↦ congrArg (· / (Φ.sides f : ℝ)) ?_
          have hfib := Finset.card_eq_sum_card_fiberwise
            (f := fun k : Fin (Φ.sides f) ↦ (Φ.side f k).fst)
            (s := (Finset.univ : Finset (Fin (Φ.sides f)))) (t := (Finset.univ : Finset V))
            (fun _ _ ↦ Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at hfib; exact_mod_cast hfib.symm
      _ = ∑ _f : Φ.Face, (1 : ℝ) := Finset.sum_congr rfl fun f _ ↦
          div_self (Nat.cast_ne_zero.mpr (Φ.sides_pos f).ne')
      _ = (Fintype.card Φ.Face : ℝ) := by simp
  rw [hdeg_sum, hface_sum]; ring

/-- Discrete Gauss--Bonnet in Euler-characteristic form: `∑ i, p_i^{(co)} = χ(Φ)`. -/
theorem sum_surfaceCombCurvature_eq_eulerChar {V : Type u} {G : SimpleGraph V}
    (Φ : G.SurfaceEmbedding.{u, w}) [Fintype V] :
    ∑ i : V, surfaceCombCurvature Φ i = (Φ.eulerChar : ℝ) := by
  classical
  have := Fintype.ofFinite Φ.Face; have := Fintype.ofFinite G.edgeSet
  have hE_eq : Nat.card Φ.toSurfaceModel.graph.GeomEdge = G.edgeSet.ncard :=
    SimpleGraph.SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet G
  have hV_eq : Nat.card Φ.toSurfaceModel.graph.V = Fintype.card V := by
    change Nat.card V = Fintype.card V; exact Nat.card_eq_fintype_card
  have hF_eq : Nat.card Φ.toSurfaceModel.Face = Fintype.card Φ.Face := by
    change Nat.card Φ.Face = Fintype.card Φ.Face; exact Nat.card_eq_fintype_card
  rw [sum_surfaceCombCurvature Φ, Φ.eulerChar_def, Φ.toSurfaceModel.eulerChar_def, hE_eq, hV_eq,
    hF_eq, ← Nat.card_coe_set_eq, @Nat.card_eq_fintype_card G.edgeSet _, G.card_edgeSet]
  change (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) + (Fintype.card Φ.Face : ℝ) =
    (((Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) + (Fintype.card Φ.Face : ℤ) : ℤ) : ℝ)
  push_cast; rfl

end SurfaceCombinatorialCurvature

/-- **Expected combinatorial curvature identity (general graphs)**: for any finite weighted
simple graph `(G, w)` with positive edge weights `w`, node resistance curvature equals the
expectation of `treeEdgeCombCurvature` under the weighted random spanning-forest law. -/
theorem nodeCurvature_eq_expected_forestEdgeCombCurvature [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i =
      ∑ F ∈ spanningForestFinset G,
        (spanningTreeWeight w F / spanningForestWeightSum G w) * treeEdgeCombCurvature F i := by
  classical
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  have hprob1 : ∑ F ∈ spanningForestFinset G,
      spanningTreeWeight w F / spanningForestWeightSum G w = 1 := by
    rw [← Finset.sum_div, ← spanningForestWeightSum_def,
      div_self (spanningForestWeightSum_pos hw).ne']
  have hdegF : ∀ F ∈ spanningForestFinset G,
      ((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) F).card : ℝ) =
        ∑ j ∈ G.neighborFinset i,
          @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) 1 0 := fun F hF ↦ by
    have hFE := subset_edgeSet_of_mem_spanningForestFinset hF
    have hite : (∑ j ∈ G.neighborFinset i, @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) 1 0) =
        ∑ j ∈ G.neighborFinset i, if s(i, j) ∈ F then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
    rw [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
    refine Finset.card_bij
      (fun e he ↦ (Sym2.mem_iff_exists.mp
        ((@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) F e).mp he).2).choose)
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun j hj ↦ ?_)
    · obtain ⟨heF, hie⟩ := (@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) F e).mp he
      have hj_eq : e = s(i, (Sym2.mem_iff_exists.mp hie).choose) :=
        (Sym2.mem_iff_exists.mp hie).choose_spec
      exact Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset i _).mpr (G.mem_edgeSet.mp (hj_eq ▸ hFE heF)), hj_eq ▸ heF⟩
    · have h1 := (Sym2.mem_iff_exists.mp
        ((@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) F e₁).mp he₁).2).choose_spec
      have h2 := (Sym2.mem_iff_exists.mp
        ((@Finset.mem_filter _ (fun e ↦ i ∈ e) (Classical.decPred _) F e₂).mp he₂).2).choose_spec
      rw [h1, h2, h]
    · obtain ⟨hjN, hjF⟩ := Finset.mem_filter.mp hj
      refine ⟨s(i, j), (@Finset.mem_filter _ (fun e ↦ i ∈ e)
        (Classical.decPred _) F s(i, j)).mpr ⟨hjF, Sym2.mem_mk_left i j⟩, ?_⟩
      rcases Sym2.eq_iff.mp (Sym2.mem_iff_exists.mp (Sym2.mem_mk_left i j)).choose_spec with
        ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm
      · exact absurd h2 ((G.mem_neighborFinset i j).mp hjN).ne.symm
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i]
  have hnb : N.supportGraph.neighborFinset i = G.neighborFinset i := by ext j; simp [hsup]
  rw [hnb]
  have hsum_res : ∑ j ∈ G.neighborFinset i, relativeResistance N i j =
      ∑ F ∈ spanningForestFinset G,
        (spanningTreeWeight w F / spanningForestWeightSum G w) *
          ((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) F).card : ℝ) := by
    calc ∑ j ∈ G.neighborFinset i, relativeResistance N i j
        = ∑ j ∈ G.neighborFinset i, spanningForestWeightedProb G w s(i, j) :=
          Finset.sum_congr rfl fun j hj ↦
            relativeResistance_eq_spanningForestWeightedProb G hw
              ((G.mem_neighborFinset i j).mp hj)
      _ = ∑ j ∈ G.neighborFinset i, ∑ F ∈ spanningForestFinset G,
            (spanningTreeWeight w F / spanningForestWeightSum G w) *
              @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) 1 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [spanningForestWeightedProb_def, Finset.sum_div]
          exact Finset.sum_congr rfl fun F _ ↦ by by_cases h : s(i, j) ∈ F <;> simp [h]
      _ = ∑ F ∈ spanningForestFinset G,
            (spanningTreeWeight w F / spanningForestWeightSum G w) *
              ∑ j ∈ G.neighborFinset i, @ite ℝ (s(i, j) ∈ F) (Classical.propDecidable _) 1 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun F _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun F hF ↦ by rw [hdegF F hF]
  rw [hsum_res]
  calc 1 - (1 / 2 : ℝ) * ∑ F ∈ spanningForestFinset G,
        (spanningTreeWeight w F / spanningForestWeightSum G w) *
          ((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) F).card : ℝ)
      = ∑ F ∈ spanningForestFinset G,
          (spanningTreeWeight w F / spanningForestWeightSum G w) * 1 -
        ∑ F ∈ spanningForestFinset G,
          (spanningTreeWeight w F / spanningForestWeightSum G w) *
            (((@Finset.filter (Sym2 V) (fun e ↦ i ∈ e) (Classical.decPred _) F).card : ℝ) / 2) := by
        simp_rw [mul_one, hprob1, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun F _ ↦ by ring
    _ = ∑ F ∈ spanningForestFinset G,
          (spanningTreeWeight w F / spanningForestWeightSum G w) * treeEdgeCombCurvature F i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun F _ ↦ ?_
        rw [treeEdgeCombCurvature_def]; ring

/-- **Expected combinatorial curvature identity (connected graphs)**: for any finite connected
weighted simple graph `(G, w)` with positive weights `w`, node resistance curvature equals the
expectation of `treeEdgeCombCurvature` under the weighted random spanning-tree law. -/
theorem nodeCurvature_eq_expected_treeEdgeCombCurvature [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i =
      ∑ T ∈ spanningTreeFinset G,
        (spanningTreeWeight w T / spanningTreeWeightSum G w) * treeEdgeCombCurvature T i := by
  rw [nodeCurvature_eq_expected_forestEdgeCombCurvature G hw i,
    spanningForestFinset_eq_spanningTreeFinset_of_connected hconn,
    spanningForestWeightSum_def, spanningForestFinset_eq_spanningTreeFinset_of_connected hconn,
    ← spanningTreeWeightSum_def]

/-- **Expected combinatorial curvature identity (`treeCombCurvature` form)**. -/
theorem nodeCurvature_eq_expected_treeCombCurvature [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (hconn : G.Connected) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i =
      ∑ T ∈ spanningTreeFinset G,
        (spanningTreeWeight w T / spanningTreeWeightSum G w) *
          treeCombCurvature (SimpleGraph.fromEdgeSet (T : Set (Sym2 V))) i := by
  rw [nodeCurvature_eq_expected_treeEdgeCombCurvature G hw hconn i]
  exact Finset.sum_congr rfl fun T hT ↦ congrArg _ (treeEdgeCombCurvature_eq_treeCombCurvature
    (fun e he ↦ G.not_isDiag_of_mem_edgeSet (subset_edgeSet_of_mem_spanningTreeFinset hT he)) i)

end CombinatorialCurvature

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section Witnesses

/-- **Weighted `K_3` spanning-tree witness**: explicit spanning trees, edge probabilities, cycle
and cut bounds, and expected combinatorial curvature identity. -/
theorem exists_weighted_K3_spanningTree_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let w : Sym2 (Fin 3) → ℝ := fun e ↦
      if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
    let N := weightedResistorNetwork G w
    spanningTreeFinset G =
        {({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))), {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} ∧
      spanningTreeWeightSum G w = 11 ∧
      spanningTreeWeightedProb G w s(0, 1) = 5 / 11 ∧
      spanningTreeWeightedProb G w s(0, 2) = 8 / 11 ∧
      spanningTreeWeightedProb G w s(1, 2) = 9 / 11 ∧
      relativeResistance N 0 1 = spanningTreeWeightedProb G w s(0, 1) ∧
      relativeResistance N 0 2 = spanningTreeWeightedProb G w s(0, 2) ∧
      relativeResistance N 1 2 = spanningTreeWeightedProb G w s(1, 2) ∧
      (∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))),
        relativeResistanceSym2 N e ≤ 2) ∧
      (1 ≤ ∑ e ∈ ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))), relativeResistanceSym2 N e) ∧
      nodeCurvature N 0 = ∑ T ∈ spanningTreeFinset G,
        (spanningTreeWeight w T / spanningTreeWeightSum G w) * treeEdgeCombCurvature T 0 ∧
      nodeCurvature N 1 = ∑ T ∈ spanningTreeFinset G,
        (spanningTreeWeight w T / spanningTreeWeightSum G w) * treeEdgeCombCurvature T 1 ∧
      nodeCurvature N 2 = ∑ T ∈ spanningTreeFinset G,
        (spanningTreeWeight w T / spanningTreeWeightSum G w) * treeEdgeCombCurvature T 2 := by
  classical
  let G : SimpleGraph (Fin 3) := ⊤
  let w : Sym2 (Fin 3) → ℝ := fun e ↦
    if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else if e = s(1, 2) then 3 else 0
  let N := weightedResistorNetwork G w
  have hw_pos : ∀ e ∈ G.edgeSet, 0 < w e := fun e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he; fin_cases a <;> fin_cases b <;> simp_all [G, w]
  have hconn : G.Connected := SimpleGraph.Connected.mk fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .rfl
    · exact SimpleGraph.Adj.reachable huv
  let T₁ : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}
  let T₂ : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}
  let T₃ : Finset (Sym2 (Fin 3)) := {s(0, 2), s(1, 2)}
  have hE : G.edgeFinset = {s(0, 1), s(0, 2), s(1, 2)} := by
    ext e; induction e using Sym2.ind with | _ a b =>
    fin_cases a <;> fin_cases b <;> simp [G, Sym2.eq_swap]
  have htree_pair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) ∈ spanningTreeFinset G :=
    fun a b c hab hac hbc ↦ by
      rw [mem_spanningTreeFinset_iff_isTree]
      have hTE : (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) ⊆
          G.edgeSet := by
        intro e he; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact G.mem_edgeSet.mpr hab
        · exact G.mem_edgeSet.mpr hac
      refine ⟨hTE, SimpleGraph.isTree_iff_connected_and_card.mpr
        ⟨SimpleGraph.Connected.mk fun u v ↦ ?_, ?_⟩⟩
      · have hr : ∀ x : Fin 3,
            (SimpleGraph.fromEdgeSet (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) :
              Set (Sym2 (Fin 3)))).Reachable x a := fun x ↦ by
          have hfin : x = a ∨ x = b ∨ x = c := by omega
          rcases hfin with rfl | rfl | rfl
          · exact .rfl
          · exact (SimpleGraph.Adj.reachable
              (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp, hab⟩)).symm
          · exact (SimpleGraph.Adj.reachable
              (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨by simp, hac⟩)).symm
        exact (hr u).trans (hr v).symm
      · have hd : (({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) \
            Sym2.diagSet = ({s(a, b), s(a, c)} : Finset (Sym2 (Fin 3))) :=
          Disjoint.sdiff_eq_left (Set.disjoint_left.mpr fun e he ↦
            G.not_isDiag_of_mem_edgeSet (hTE he))
        have hne_pair : s(a, b) ≠ s(a, c) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbc h2
          · exact hac h1
        rw [Nat.card_coe_set_eq, SimpleGraph.edgeSet_fromEdgeSet, hd, Set.ncard_coe_finset,
          Finset.card_pair hne_pair, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hST_eq : spanningTreeFinset G = {T₁, T₂, T₃} := by
    ext T; constructor
    · intro hT
      have hsub : T ⊆ G.edgeFinset := fun e he ↦
        G.mem_edgeFinset.mpr (subset_edgeSet_of_mem_spanningTreeFinset hT he)
      have hcard : T.card = 2 := by
        have hc := card_eq_sub_one_of_mem_spanningTreeFinset hT; rw [Fintype.card_fin] at hc; omega
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      have he₁ : e₁ ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :=
        hE ▸ hsub (Finset.mem_insert_self _ _)
      have he₂ : e₂ ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :=
        hE ▸ hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases Finset.mem_insert.mp he₁ with rfl | he₁'
      · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
          · simp [T₁]
          · rw [Finset.mem_singleton.mp he₂'']; simp [T₂]
      · rcases Finset.mem_insert.mp he₁' with rfl | he₁''
        · rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · simp [T₁, Finset.pair_comm]
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · exact absurd rfl hne
            · obtain rfl := Finset.mem_singleton.mp he₂''; simp [T₃]
        · obtain rfl := Finset.mem_singleton.mp he₁''
          rcases Finset.mem_insert.mp he₂ with rfl | he₂'
          · simp [T₂, Finset.pair_comm]
          · rcases Finset.mem_insert.mp he₂' with rfl | he₂''
            · simp [T₃, Finset.pair_comm]
            · obtain rfl := Finset.mem_singleton.mp he₂''; exact absurd rfl hne
    · intro hT
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact htree_pair 0 1 2 (by decide) (by decide) (by decide)
      · rcases Finset.mem_insert.mp hT' with rfl | hT''
        · simpa [T₂, Sym2.eq_swap, Finset.pair_comm] using
            htree_pair 1 0 2 (by decide) (by decide) (by decide)
        · rw [Finset.mem_singleton.mp hT'']
          simpa [T₃, Sym2.eq_swap, Finset.pair_comm] using
            htree_pair 2 0 1 (by decide) (by decide) (by decide)
  have h12 : T₁ ≠ T₂ := by decide
  have h13 : T₁ ≠ T₃ := by decide
  have h23 : T₂ ≠ T₃ := by decide
  have hW1 : spanningTreeWeight w T₁ = 2 := by
    rw [spanningTreeWeight_def, Finset.prod_pair (by decide)]; simp [w]
  have hW2 : spanningTreeWeight w T₂ = 3 := by
    rw [spanningTreeWeight_def, Finset.prod_pair (by decide)]; simp [w]
  have hW3 : spanningTreeWeight w T₃ = 6 := by
    rw [spanningTreeWeight_def, Finset.prod_pair (by decide)]; simp [w]; norm_num
  have hZ : spanningTreeWeightSum G w = 11 := by
    rw [spanningTreeWeightSum_def, hST_eq, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23, hW1, hW2, hW3]; norm_num
  have hP01 : spanningTreeWeightedProb G w s(0, 1) = 5 / 11 := by
    rw [spanningTreeWeightedProb_def, hZ, hST_eq, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]; simp [T₁, T₂, T₃, hW1, hW2]; norm_num
  have hP02 : spanningTreeWeightedProb G w s(0, 2) = 8 / 11 := by
    rw [spanningTreeWeightedProb_def, hZ, hST_eq, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]; simp [T₁, T₂, T₃, hW1, hW3]; norm_num
  have hP12 : spanningTreeWeightedProb G w s(1, 2) = 9 / 11 := by
    rw [spanningTreeWeightedProb_def, hZ, hST_eq, Finset.sum_insert (by simp [h12, h13]),
      Finset.sum_pair h23]; simp [T₁, T₂, T₃, hW2, hW3]; norm_num
  let cyc : G.Walk 0 0 :=
    SimpleGraph.Walk.cons (by decide : G.Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : G.Adj 1 2)
        (SimpleGraph.Walk.cons (by decide : G.Adj 2 0) .nil))
  have hcyc : cyc.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨by simp [cyc]⟩, by simp [cyc], by simp [cyc]⟩
  have hcyc_bd := sum_cycle_relativeResistanceSym2_le G hw_pos hcyc
  have hcyc_edges : cyc.edges.toFinset = {s(0, 1), s(1, 2), s(0, 2)} := by
    ext e; simp [cyc, Sym2.eq_swap]
  have hlen3 : (cyc.length : ℝ) = 3 := by simp [cyc]
  rw [hcyc_edges, hlen3] at hcyc_bd
  have hcyc_bd' : ∑ e ∈ ({s(0, 1), s(1, 2), s(0, 2)} : Finset (Sym2 (Fin 3))),
      relativeResistanceSym2 N e ≤ 2 := by
    linarith [hcyc_bd]
  have hsep01 : ¬ (G.deleteEdges (({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) :
      Set (Sym2 (Fin 3)))).Reachable 0 1 := by
    rintro ⟨p⟩; cases p with
    | @cons _ y _ hadj _ =>
      rw [SimpleGraph.deleteEdges_adj] at hadj; fin_cases y <;> simp_all [G]
  exact ⟨hST_eq, hZ, hP01, hP02, hP12,
    relativeResistance_eq_spanningTreeWeightedProb G hw_pos hconn (by decide : G.Adj 0 1),
    relativeResistance_eq_spanningTreeWeightedProb G hw_pos hconn (by decide : G.Adj 0 2),
    relativeResistance_eq_spanningTreeWeightedProb G hw_pos hconn (by decide : G.Adj 1 2),
    hcyc_bd',
    one_le_sum_cut_relativeResistanceSym2 G hw_pos (a := 0) (b := 1) (hconn.preconnected 0 1)
      hsep01,
    nodeCurvature_eq_expected_treeEdgeCombCurvature G hw_pos hconn 0,
    nodeCurvature_eq_expected_treeEdgeCombCurvature G hw_pos hconn 1,
    nodeCurvature_eq_expected_treeEdgeCombCurvature G hw_pos hconn 2⟩

/-- **`K_4` spherical embedding witness**: on `SimpleGraph.completeGraphFin4SurfaceEmbedding`,
every vertex has combinatorial curvature `1 / 2`, summing to `2 = χ(S^2)`. -/
theorem completeGraphFin4SurfaceEmbedding_surfaceCombCurvature :
    let Φ := SimpleGraph.completeGraphFin4SurfaceEmbedding
    (∀ i : Fin 4, surfaceCombCurvature Φ i = 1 / 2) ∧
      ∑ i : Fin 4, surfaceCombCurvature Φ i = 2 ∧
      ∑ i : Fin 4, surfaceCombCurvature Φ i = (Φ.eulerChar : ℝ) := by
  classical
  let Φ := SimpleGraph.completeGraphFin4SurfaceEmbedding
  let _ : Fintype Φ.Face := Fintype.ofFinite _
  have hχ : Φ.eulerChar = 2 := by
    have h := Φ.eulerChar_eq_two_sub_two_mul_genus
      SimpleGraph.isOrientable_completeGraphFin4SurfaceEmbedding
    rw [SimpleGraph.genus_completeGraphFin4SurfaceEmbedding] at h; omega
  have hE6 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
  have hF4 : Fintype.card Φ.Face = 4 := by
    have hdef := Φ.eulerChar_def
    have hE_eq : Nat.card Φ.toSurfaceModel.graph.GeomEdge =
        (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard :=
      SimpleGraph.SurfaceEmbedding.natCard_geomEdge_eq_ncard_edgeSet (⊤ : SimpleGraph (Fin 4))
    have hV_eq : Nat.card Φ.toSurfaceModel.graph.V = 4 := by
      change Nat.card (Fin 4) = 4; exact Nat.card_fin 4
    have hF_eq : Nat.card Φ.toSurfaceModel.Face = Fintype.card Φ.Face := by
      change Nat.card Φ.Face = Fintype.card Φ.Face; exact Nat.card_eq_fintype_card
    rw [Φ.toSurfaceModel.eulerChar_def, hE_eq, hV_eq, hF_eq, hE6] at hdef; omega
  have hsides3 : ∀ f : Φ.Face, Φ.sides f = 3 := by
    have hge3 : ∀ f : Φ.Face, 3 ≤ Φ.sides f := fun f ↦
      (Φ.isStrong_iff.mp SimpleGraph.isStrong_completeGraphFin4SurfaceEmbedding f).1
    have hsum12 : ∑ f : Φ.Face, Φ.sides f = 12 := by
      have hs := Φ.sum_sides_eq_two_mul_edgeCard
      rw [finsum_eq_sum_of_fintype, hE6] at hs; exact hs
    have hdiff0 : ∑ f : Φ.Face, (Φ.sides f - 3) = 0 := by
      have h1 : ∑ f : Φ.Face, (Φ.sides f - 3) + ∑ _f : Φ.Face, 3 = ∑ f : Φ.Face, Φ.sides f := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun f _ ↦ Nat.sub_add_cancel (hge3 f)
      rw [Finset.sum_const, Finset.card_univ, hF4, smul_eq_mul, hsum12] at h1; omega
    intro f; have := Finset.sum_eq_zero_iff.mp hdiff0 f (Finset.mem_univ f); have := hge3 f; omega
  have hcurv : ∀ i : Fin 4, surfaceCombCurvature Φ i = 1 / 2 := fun i ↦ by
    rw [surfaceCombCurvature_apply]; simp_rw [hsides3, ← Finset.sum_div]
    have hcor : (∑ f : Φ.Face, ((Finset.univ.filter fun k : Fin (Φ.sides f) ↦
        (Φ.side f k).fst = i).card : ℝ)) = ((⊤ : SimpleGraph (Fin 4)).degree i : ℝ) := by
      exact_mod_cast card_corners_at_vertex_eq_degree Φ i
    have hdeg3 : (⊤ : SimpleGraph (Fin 4)).degree i = 3 := by fin_cases i <;> decide
    rw [hcor, hdeg3]; norm_num
  have hsum2 : ∑ i : Fin 4, surfaceCombCurvature Φ i = 2 := by
    simp_rw [hcurv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_num
  exact ⟨hcurv, hsum2, by rw [hsum2, hχ]; norm_num⟩

/-- **Cut-equality criterion and disconnected spanning-forest witness on `Fin 4`**. -/
theorem exists_weighted_fin4_cutEquality_and_forest_witness :
    (let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3)}
     let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(2, 3) then 3 else 2
     let N := weightedResistorNetwork G w
     let C₃ := (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).connectedComponentMk ⟨3, by decide⟩
     let C₀ := (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).connectedComponentMk ⟨0, by decide⟩
     vertexComponentCut G 2 C₃ = {s(2, 3)} ∧
       vertexComponentCut G 2 C₀ = {s(0, 2), s(1, 2)} ∧
       ∑ e ∈ vertexComponentCut G 2 C₃, relativeResistanceSym2 N e = 1 ∧
       G.IsBridge s(2, 3) ∧
       1 < ∑ e ∈ vertexComponentCut G 2 C₀, relativeResistanceSym2 N e) ∧
    (let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
     let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 2 else if e = s(2, 3) then 5 else 0
     let N := weightedResistorNetwork G w
     spanningForestFinset G = {({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4)))} ∧
       relativeResistance N 0 1 = spanningForestWeightedProb G w s(0, 1) ∧
       relativeResistance N 2 3 = spanningForestWeightedProb G w s(2, 3) ∧
       ∀ i : Fin 4, nodeCurvature N i = ∑ F ∈ spanningForestFinset G,
         (spanningTreeWeight w F / spanningForestWeightSum G w) *
           treeEdgeCombCurvature F i) := by
  classical
  constructor
  · let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3)}
    let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(2, 3) then 3 else 2
    let N := weightedResistorNetwork G w
    let C₃ := (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).connectedComponentMk ⟨3, by decide⟩
    let C₀ := (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).connectedComponentMk ⟨0, by decide⟩
    have hw_pos : ∀ e ∈ G.edgeSet, 0 < w e := fun e _ ↦ by dsimp [w]; split_ifs <;> norm_num
    have hC₃ : vertexComponentCut G 2 C₃ = {s(2, 3)} := by
      ext e; rw [mem_vertexComponentCut_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, hu⟩, hC, hadj, rfl⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hC
        have hst : ∀ {a b : ({(2 : Fin 4)}ᶜ : Set (Fin 4))},
            (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).Walk a b → (a.1 = 3 ↔ b.1 = 3) := fun q ↦ by
          induction q with
          | nil => exact Iff.rfl
          | @cons a b _ hab _ ih =>
            have hne : a.1 ≠ 3 ∧ b.1 ≠ 3 := by
              have ha := a.2; have hb := b.2
              rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hab
              fin_cases a <;> fin_cases b <;> simp_all [G]
            exact (by simp [hne.1, hne.2] : a.1 = 3 ↔ b.1 = 3).trans ih
        have hu3 : u = 3 := (hst p).mpr rfl
        subst hu3; rfl
      · rintro rfl; exact ⟨⟨3, by decide⟩, rfl, by rw [SimpleGraph.fromEdgeSet_adj]; simp, rfl⟩
    have hC₀ : vertexComponentCut G 2 C₀ = {s(0, 2), s(1, 2)} := by
      ext e; rw [mem_vertexComponentCut_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨u, hu⟩, hC, hadj, rfl⟩
        have hne3 : u ≠ 3 := by
          intro h3; subst h3; obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hC
          cases p with
          | @cons _ v _ hab _ =>
            rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hab
            obtain ⟨v', hv'⟩ := v
            fin_cases v'
            · simp_all
            · simp_all
            · exact absurd rfl hv'
            · simp_all
        fin_cases u <;> simp_all [Sym2.eq_swap]
      · rintro (rfl | rfl)
        · exact ⟨⟨0, by decide⟩, rfl, by rw [SimpleGraph.fromEdgeSet_adj]; simp, Sym2.eq_swap⟩
        · have hadj01 : (G.induce ({(2 : Fin 4)}ᶜ : Set (Fin 4))).Adj ⟨0, by decide⟩
              ⟨1, by decide⟩ := by
            rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj]; simp
          exact ⟨⟨1, by decide⟩, SimpleGraph.ConnectedComponent.sound hadj01.reachable.symm,
            by rw [SimpleGraph.fromEdgeSet_adj]; simp, Sym2.eq_swap⟩
    have hrel_eval : ∀ (s t : Fin 4) (φ : Fin 4 → ℝ), N.IsUnitPotential s t φ → G.Adj s t →
        relativeResistance N s t = w s(s, t) * (φ s - φ t) := fun s t φ hφ hadj ↦ by
      rw [relativeResistance_def, N.effectiveResistance_eq_of_isUnitPotential hφ,
        weightedResistorNetwork_conductance_of_adj hadj (hw_pos _ (G.mem_edgeSet.mpr hadj)).le]
    have hrel23 : relativeResistance N 2 3 = 1 := by
      rw [hrel_eval 2 3 (fun | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 1 / 3 | 3 => 0) (fun x ↦ by
        rw [N.netCurrent_apply, unitDemand_def, Fin.sum_univ_four]
        fin_cases x <;> simp [N, G, w]) (by rw [SimpleGraph.fromEdgeSet_adj]; simp)]
      simp [w]
    have hrel02 : relativeResistance N 0 2 = 2 / 3 := by
      rw [hrel_eval 0 2 (fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 0 | 3 => 0) (fun x ↦ by
        rw [N.netCurrent_apply, unitDemand_def, Fin.sum_univ_four]
        fin_cases x <;> simp [N, G, w] <;> norm_num)
        (by rw [SimpleGraph.fromEdgeSet_adj]; simp)]
      simp [w]; norm_num
    have hrel12 : relativeResistance N 1 2 = 2 / 3 := by
      rw [hrel_eval 1 2 (fun | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 0 | 3 => 0) (fun x ↦ by
        rw [N.netCurrent_apply, unitDemand_def, Fin.sum_univ_four]
        fin_cases x <;> simp [N, G, w] <;> norm_num)
        (by rw [SimpleGraph.fromEdgeSet_adj]; simp)]
      simp [w]; norm_num
    have hbr23 : G.IsBridge s(2, 3) := by
      have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw_pos
      rw [← hsup]
      exact (relativeResistance_eq_one_iff_isBridge
        (by rw [hsup, SimpleGraph.fromEdgeSet_adj]; simp)).mp hrel23
    refine ⟨hC₃, hC₀, ?_, hbr23, ?_⟩
    · rw [hC₃, Finset.sum_singleton, relativeResistanceSym2_mk, hrel23]
    · rw [hC₀, Finset.sum_pair (by decide), relativeResistanceSym2_mk,
        relativeResistanceSym2_mk, hrel02, hrel12]; norm_num
  · let G : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(2, 3)}
    let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(0, 1) then 2 else if e = s(2, 3) then 5 else 0
    have hw_pos : ∀ e ∈ G.edgeSet, 0 < w e := fun e he ↦ by
      induction e using Sym2.ind with | _ a b =>
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at he
      fin_cases a <;> fin_cases b <;> simp_all [w]
    have hSF : spanningForestFinset G = {({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4)))} := by
      ext F; rw [Finset.mem_singleton, mem_spanningForestFinset_iff,
        mem_graphSpanningForestSets_iff, Graph.edgeSet_ofSimpleGraph]
      constructor
      · rintro ⟨hFE, hSF⟩
        have hF_reach : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 4)))).Reachable =
            G.Reachable := by
          ext x y; rw [ofSimpleGraph_restrict_eq G hFE, Graph.isSpanningForest_def] at hSF
          simpa [SimpleGraph.reachable_ofSimpleGraph_iff] using @hSF.2.2 x y
        have hmem_pair : ∀ a b : Fin 4, G.Adj a b → s(a, b) ∈ F := fun a b hab ↦ by
          have hr : (SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 4)))).Reachable a b := by
            rw [hF_reach]; exact SimpleGraph.Adj.reachable hab
          obtain ⟨p⟩ := hr; cases p with
          | nil => exact absurd rfl hab.ne
          | @cons _ y _ hadj _ =>
            rw [SimpleGraph.fromEdgeSet_adj] at hadj
            have hG := hFE hadj.1
            rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at hG
            rw [SimpleGraph.fromEdgeSet_adj] at hab
            have huniq : ∀ {u v w' : Fin 4}, (s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3)) →
                (s(u, w') = s(0, 1) ∨ s(u, w') = s(2, 3)) → u ≠ v → u ≠ w' → v = w' := by decide
            have hyb : b = y := huniq hab.1 hG.1 hab.2 hadj.2
            subst hyb; exact hadj.1
        exact Finset.Subset.antisymm (fun e he ↦ by
          have heG := hFE he; induction e using Sym2.ind with | _ a b =>
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj] at heG; simpa using heG.1)
          (fun e he ↦ by
            rcases Finset.mem_insert.mp he with rfl | he'
            · exact hmem_pair 0 1 (by rw [SimpleGraph.fromEdgeSet_adj]; simp)
            · rw [Finset.mem_singleton.mp he']
              exact hmem_pair 2 3 (by rw [SimpleGraph.fromEdgeSet_adj]; simp))
      · rintro rfl
        have hFE : (({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) ⊆
            G.edgeSet := fun e he ↦ by
          rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl <;> simp [G]
        refine ⟨hFE, ?_⟩
        rw [ofSimpleGraph_restrict_eq G hFE,
          show SimpleGraph.fromEdgeSet
              (({s(0, 1), s(2, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) = G from by
            ext x y; simp [G], Graph.isSpanningForest_def]
        refine ⟨Graph.IsSpanningSubgraph.rfl, ?_, fun _ _ ↦ Iff.rfl⟩
        rw [Graph.isForest_ofSimpleGraph_iff, SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
        intro u v huv
        rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
        cases p with
        | nil => exact huv.ne rfl
        | @cons _ y _ hxy _ =>
          have hd := SimpleGraph.deleteEdges_adj.mp hxy
          rw [SimpleGraph.fromEdgeSet_adj] at huv; have hu := huv.1
          rw [SimpleGraph.fromEdgeSet_adj] at hd; have hy := hd.1.1
          rcases hu with hu | hu <;> rcases hy with hy | hy
          · exact hd.2 (hy.trans hu.symm)
          · have h1 : s(u, y) = s(2, 3) := hy; have h2 : s(u, v) = s(0, 1) := hu
            rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              simp only [Sym2.eq_iff] at h1 <;> omega
          · have h1 : s(u, y) = s(0, 1) := hy; have h2 : s(u, v) = s(2, 3) := hu
            rcases Sym2.eq_iff.mp h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
              simp only [Sym2.eq_iff] at h1 <;> omega
          · exact hd.2 (hy.trans hu.symm)
    exact ⟨hSF,
      relativeResistance_eq_spanningForestWeightedProb G hw_pos
        (by rw [SimpleGraph.fromEdgeSet_adj]; simp),
      relativeResistance_eq_spanningForestWeightedProb G hw_pos
        (by rw [SimpleGraph.fromEdgeSet_adj]; simp),
      fun i ↦ nodeCurvature_eq_expected_forestEdgeCombCurvature G hw_pos i⟩

end Witnesses

attribute [nolint defsWithUnderscore]
  vertexComponentCut surfaceCombCurvature treeEdgeCombCurvature treeCombCurvature

end Papers.arxiv_2201_06385

end
