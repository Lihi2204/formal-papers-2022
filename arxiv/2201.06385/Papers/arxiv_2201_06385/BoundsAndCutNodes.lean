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

public import Papers.arxiv_2201_06385.CutBoundsAndCombCurvature
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import TauCeti.Combinatorics.Graph.Connectivity.Bond
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.Basic
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Stronger Curvature Bounds, Cut Nodes, and Fiedler's Dichotomy (`arXiv:2201.06385v3`)

Formalization of Section 3 lower-bound equality characterizations (Properties 2 and 3), Appendix
A.2 stronger node curvature bounds, equality characterization, cut-node curvature theorem, and
Fiedler's cut-node dichotomy (Properties 4 and 5, Corollary 1), and Appendix A.3 rewritten link
curvature formula, stronger link curvature bounds, and equality characterization (Property 6) of
Devriendt & Lambiotte, *Discrete curvature on graphs from the effective resistance*
(`main_arXiv.tex`, `arXiv:2201.06385v3`).

## Main declarations

- **Section 3**: `nodeCurvature_eq_one_sub_half_combDegree_iff`,
  `weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff`,
  `linkCurvature_eq_lower_bound_iff`.
- **Appendix A.2 Property 4**: `componentDeletedVertexCount`, `nodeCurvature_bounds_of_connected`,
  `nodeCurvature_eq_upper_bound_iff_of_connected`, `nodeCurvature_stronger_bounds`,
  `nodeCurvature_eq_stronger_upper_bound_iff`,
  `componentDeletedVertexCount_eq_degree_iff_forall_isBridge`.
- **Appendix A.2 Property 5 & Corollary 1**: `isCutVertex_iff_two_le_componentDeletedVertexCount`,
  `nodeCurvature_nonpos_of_isCutVertex`, `nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex`,
  `nodeCurvature_neg_iff_two_lt_degree_of_isCutVertex`, `fiedler_cutVertex_dichotomy`,
  `fiedler_cutVertex_component_dichotomy`.
- **Appendix A.3 Property 6**: `incidentOtherLinks`, `linkCurvature_eq_rewritten`,
  `pairComponentCut`, `linkCurvature_bounds_of_connected`,
  `linkCurvature_eq_upper_bound_iff_of_connected`, `componentDeletedEdgeCount`,
  `componentDeletedPairCount`, `linkCurvature_stronger_bounds`,
  `linkCurvature_eq_stronger_upper_bound_iff`.
- **Witnesses**: `exists_pathGraph4_cutVertex_witness`, `exists_starGraph_fin4_cutVertex_witness`,
  `exists_pawGraph_fin4_strict_bounds_witness`.

## Source correspondence

`main_arXiv.tex` (§3 L227–244, App. A.2 L600–625, App. A.3 L640–661).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_06385

open ElectricalNetwork
open scoped Graph Sym2

/-! ### 1. Section 3 Lower-Bound Equality Characterizations (Properties 2 and 3) -/

section LowerBoundEquality

variable {V : Type*}

private lemma combDegree_weighted_eq (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) [Fintype (G.neighborSet i)] :
    combDegree (weightedResistorNetwork G w) i = G.degree i := by
  rw [combDegree_def, weightedResistorNetwork_supportGraph G hw]; exact G.ncard_neighborSet i

/-- Node curvature lower-bound equality: `p_i = 1 - d_i / 2` iff every active link incident to
`i` is a cut link (bridge). -/
theorem nodeCurvature_eq_one_sub_half_combDegree_iff [Fintype V] (N : ResistorNetwork V) (i : V) :
    nodeCurvature N i = 1 - (combDegree N i : ℝ) / 2 ↔
      ∀ j : V, N.supportGraph.Adj i j → N.supportGraph.IsBridge s(i, j) := by
  classical
  rw [nodeCurvature_eq_sub_half_sum_neighborFinset N i, combDegree_eq_card_neighborFinset N i]
  have hcard : ((N.supportGraph.neighborFinset i).card : ℝ) =
      ∑ _j ∈ N.supportGraph.neighborFinset i, (1 : ℝ) := by simp
  have hsub_eq : (1 - (1 / 2 : ℝ) *
        ∑ j ∈ N.supportGraph.neighborFinset i, relativeResistance N i j =
      1 - ((N.supportGraph.neighborFinset i).card : ℝ) / 2) ↔
      ∑ j ∈ N.supportGraph.neighborFinset i, (1 - relativeResistance N i j) = 0 := by
    rw [Finset.sum_sub_distrib, ← hcard]; constructor <;> intro h <;> linarith
  rw [hsub_eq, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    sub_nonneg.mpr (relativeResistance_le_one N i j)]
  refine ⟨fun hall j hadj ↦ (relativeResistance_eq_one_iff_isBridge hadj).mp
      (by linarith [hall j ((N.supportGraph.mem_neighborFinset i j).mpr hadj)]),
    fun hbr j hj ↦ ?_⟩
  have hadj := (N.supportGraph.mem_neighborFinset i j).mp hj
  linarith [(relativeResistance_eq_one_iff_isBridge hadj).mpr (hbr j hadj)]

/-- Weighted-graph specialization of `nodeCurvature_eq_one_sub_half_combDegree_iff`. -/
theorem weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff [Fintype V]
    (G : SimpleGraph V) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V)
    [Fintype (G.neighborSet i)] :
    nodeCurvature (weightedResistorNetwork G w) i = 1 - (G.degree i : ℝ) / 2 ↔
      ∀ j : V, G.Adj i j → G.IsBridge s(i, j) := by
  rw [← combDegree_weighted_eq G hw i, nodeCurvature_eq_one_sub_half_combDegree_iff]
  simp_rw [weightedResistorNetwork_supportGraph G hw]

/-- Link curvature lower-bound equality: on an active link `i ∼ j`,
`κ_{ij} = (4 - d_i - d_j) / ω_{ij}` iff all links incident to `i` and `j` are bridges. -/
theorem linkCurvature_eq_lower_bound_iff [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    linkCurvature N i j =
      (4 - (combDegree N i : ℝ) - (combDegree N j : ℝ)) / N.effectiveResistance i j ↔
      (∀ x : V, N.supportGraph.Adj i x → N.supportGraph.IsBridge s(i, x)) ∧
        (∀ y : V, N.supportGraph.Adj j y → N.supportGraph.IsBridge s(j, y)) := by
  have hi_le := one_sub_half_combDegree_le_nodeCurvature N i
  have hj_le := one_sub_half_combDegree_le_nodeCurvature N j
  rw [linkCurvature_eq_of_adj hadj, div_left_inj₀ (effectiveResistance_pos_of_adj hadj).ne',
    ← nodeCurvature_eq_one_sub_half_combDegree_iff N i,
    ← nodeCurvature_eq_one_sub_half_combDegree_iff N j]
  exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ by linarith⟩

end LowerBoundEquality

/-! ### 2. Connected-Component Restriction Infrastructure -/

section ComponentRestriction

variable {V : Type*}

private lemma self_mem_comp_supp (G : SimpleGraph V) (i : V) :
    i ∈ (G.connectedComponentMk i).supp :=
  (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

private lemma compWeights_pos {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) :
    ∀ e ∈ c.toSimpleGraph.edgeSet, 0 < w (e.map Subtype.val) := fun e he ↦ by
  induction e using Sym2.ind with | _ a b => exact hw _ (show G.Adj a.1 b.1 from he)

private lemma induce_reachable_deleteEdges {G : SimpleGraph V} {S : Set V} {a b : S}
    (hr : (G.induce S).Reachable a b) {f : Sym2 V} {v : V} (hvS : v ∉ S) (hvf : v ∈ f) :
    (G.deleteEdges {f}).Reachable a.1 b.1 := by
  obtain ⟨q⟩ := hr; induction q with
  | nil => exact .rfl
  | @cons x y _ hxy _ ih =>
    refine (SimpleGraph.Adj.reachable ?_).trans ih
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hxy, fun heq ↦ by
      rcases Sym2.mem_iff.mp (heq ▸ hvf) with h | h <;> [exact hvS (h ▸ x.2); exact hvS (h ▸ y.2)]⟩

private lemma walk_not_mem_support_lift_comp {G : SimpleGraph V} {c : G.ConnectedComponent}
    {a b u : c.supp} (q : G.Walk a.1 b.1) (hu : u.1 ∉ q.support) :
    ∃ p : c.toSimpleGraph.Walk a b, u ∉ p.support := by
  have haux : ∀ {x y : V} (r : G.Walk x y) (hx : x ∈ c.supp) (hy : y ∈ c.supp),
      u.1 ∉ r.support → ∃ p : c.toSimpleGraph.Walk ⟨x, hx⟩ ⟨y, hy⟩, u ∉ p.support := by
    intro x y r; induction r with
    | nil =>
      intro _ _ hnot; refine ⟨.nil, fun hm ↦ hnot ?_⟩
      simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      exact congrArg Subtype.val hm
    | @cons x w y hxw _ ih =>
      intro hx hy hnot; simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
      let hw := c.mem_supp_of_adj_mem_supp hx hxw; obtain ⟨p', hp'⟩ := ih hw hy hnot.2
      refine ⟨.cons (show c.toSimpleGraph.Adj ⟨x, hx⟩ ⟨w, hw⟩ from hxw) p', ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
      exact ⟨fun h ↦ hnot.1 (congrArg Subtype.val h), hp'⟩
  exact haux q a.2 b.2 hu

private lemma walk_not_mem_support_map_comp {G : SimpleGraph V} {S : Set V}
    {a b : S} {v : V} (p : (G.induce S).Walk a b) (hv : ∀ z ∈ p.support, z.1 ≠ v) :
    ∃ q : G.Walk a.1 b.1, v ∉ q.support := by
  induction p with
  | @nil x =>
    refine ⟨.nil, ?_⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
    exact Ne.symm (hv x (by simp))
  | @cons x w _ hxw _ ih =>
    obtain ⟨q', hq'⟩ := ih fun z hz ↦ hv z (by simp [hz])
    refine ⟨.cons (show G.Adj x.1 w.1 from hxw) q', ?_⟩
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    exact ⟨Ne.symm (hv x (by simp)), hq'⟩

private lemma induce_compl_singleton_reachable_iff {G : SimpleGraph V} {i : V}
    (u v : ({i}ᶜ : Set V)) :
    (G.induce ({i}ᶜ : Set V)).Reachable u v ↔ ∃ p : G.Walk u.1 v.1, i ∉ p.support := by
  refine ⟨fun ⟨q⟩ ↦ walk_not_mem_support_map_comp q fun z _ ↦ z.2, fun ⟨p, hp⟩ ↦ ?_⟩
  have hlift : ∀ {x y : V} (r : G.Walk x y) (hx : x ∈ ({i}ᶜ : Set V)) (hy : y ∈ ({i}ᶜ : Set V)),
      i ∉ r.support → (G.induce ({i}ᶜ : Set V)).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y r; induction r with
    | nil => intro _ _ _; exact .rfl
    | @cons x w _ hxw _ ih =>
      intro hx hy hnot; simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
      have hw : w ∈ ({i}ᶜ : Set V) := fun hwi ↦ hnot.2 (hwi ▸ SimpleGraph.Walk.start_mem_support _)
      exact (show (G.induce ({i}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨w, hw⟩ from hxw).reachable.trans
        (ih hw hy hnot.2)
  exact hlift p u.2 v.2 hp

private lemma degree_toSimpleGraph_eq {G : SimpleGraph V} (c : G.ConnectedComponent)
    (u : c.supp) [Fintype (c.toSimpleGraph.neighborSet u)] [Fintype (G.neighborSet u.1)] :
    c.toSimpleGraph.degree u = G.degree u.1 := by
  rw [← c.toSimpleGraph.ncard_neighborSet u, ← G.ncard_neighborSet u.1,
    ← Set.ncard_image_of_injective (c.toSimpleGraph.neighborSet u) Subtype.val_injective]
  congr 1; ext x; simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
    fun hadj ↦ ⟨⟨x, c.mem_supp_of_adj_mem_supp u.2 hadj⟩, hadj, rfl⟩⟩

private lemma isBridge_toSimpleGraph_iff {G : SimpleGraph V} (c : G.ConnectedComponent)
    (u v : c.supp) : c.toSimpleGraph.IsBridge s(u, v) ↔ G.IsBridge s(u.1, v.1) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.isBridge_iff]
  refine not_congr ⟨fun ⟨p⟩ ↦ ⟨p.map ⟨Subtype.val, fun hxy ↦ by
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
      exact ⟨hxy.1, fun heq ↦ hxy.2 (Sym2.map.injective Subtype.val_injective heq)⟩⟩⟩,
    fun ⟨q⟩ ↦ ?_⟩
  have hlift : ∀ {a b : V} (r : (G.deleteEdges {s(u.1, v.1)}).Walk a b) (ha : a ∈ c.supp)
      (hb : b ∈ c.supp), (c.toSimpleGraph.deleteEdges {s(u, v)}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b r; induction r with
    | nil => intro _ _; exact .rfl
    | @cons x y _ hxy _ ih =>
      intro hx hz; rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
      refine (SimpleGraph.Adj.reachable ?_).trans (ih (c.mem_supp_of_adj_mem_supp hx hxy.1) hz)
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy.1, fun heq ↦ hxy.2 (congrArg (Sym2.map Subtype.val) heq)⟩
  exact hlift q u.2 v.2

private lemma forall_adj_isBridge_toSimpleGraph_iff {G : SimpleGraph V}
    (c : G.ConnectedComponent) (u : c.supp) :
    (∀ y : c.supp, c.toSimpleGraph.Adj u y → c.toSimpleGraph.IsBridge s(u, y)) ↔
      (∀ j : V, G.Adj u.1 j → G.IsBridge s(u.1, j)) :=
  ⟨fun h j hadj ↦ (isBridge_toSimpleGraph_iff c u ⟨j, c.mem_supp_of_adj_mem_supp u.2 hadj⟩).mp
      (h ⟨j, c.mem_supp_of_adj_mem_supp u.2 hadj⟩ hadj),
   fun h y hadj ↦ (isBridge_toSimpleGraph_iff c u y).mpr (h y.1 hadj)⟩

private lemma isCutVertex_toSimpleGraph_iff {G : SimpleGraph V} (c : G.ConnectedComponent)
    (u : c.supp) : c.toSimpleGraph.IsCutVertex u ↔ G.IsCutVertex u.1 := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support,
    SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hau, hbu, hr, hall⟩
    refine ⟨a.1, b.1, Subtype.coe_ne_coe.mpr hau, Subtype.coe_ne_coe.mpr hbu,
      hr.map (SimpleGraph.Embedding.induce c.supp).toHom, fun q ↦ ?_⟩
    by_contra hnot; obtain ⟨p, hp⟩ := walk_not_mem_support_lift_comp q hnot; exact hp (hall p)
  · rintro ⟨x, y, hxu, hyu, ⟨q₀⟩, hall⟩
    have hu_mem : u.1 ∈ q₀.support := hall q₀
    have hx : x ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      ((SimpleGraph.ConnectedComponent.sound
        (q₀.reachable_of_mem_support q₀.start_mem_support hu_mem)).trans u.2)
    have hy : y ∈ c.supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
      ((SimpleGraph.ConnectedComponent.sound
        (q₀.reachable_of_mem_support hu_mem q₀.end_mem_support).symm).trans u.2)
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun h ↦ hxu (congrArg Subtype.val h),
      fun h ↦ hyu (congrArg Subtype.val h),
      c.connected_toSimpleGraph.preconnected ⟨x, hx⟩ ⟨y, hy⟩, fun p ↦ ?_⟩
    by_contra hnot
    obtain ⟨q, hq⟩ := walk_not_mem_support_map_comp (S := c.supp) p
      fun z hz hzv ↦ hnot ((show z = u from Subtype.ext hzv) ▸ hz)
    exact hq (hall q)

private lemma weightedResistorNetwork_induce_comp_eq (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (c : G.ConnectedComponent) : (weightedResistorNetwork G w).induce c.supp =
      weightedResistorNetwork c.toSimpleGraph (fun e ↦ w (e.map Subtype.val)) := by
  ext u v; rw [ResistorNetwork.induce_conductance]
  by_cases huv : c.toSimpleGraph.Adj u v
  · have hadj : G.Adj u.1 v.1 := huv
    rw [weightedResistorNetwork_def, weightedResistorNetwork_def]; simp [huv, hadj]
  · rw [weightedResistorNetwork_conductance_of_not_adj G w (show ¬ G.Adj u.1 v.1 from huv),
      weightedResistorNetwork_conductance_of_not_adj c.toSimpleGraph _ huv]

private lemma weightedResistorNetwork_isIsolated_comp (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) :
    (weightedResistorNetwork G w).IsIsolated c.supp := by
  obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
  have hS_eq : {v : V | (weightedResistorNetwork G w).supportGraph.Reachable v₀ v} = c.supp := by
    ext v; simp only [Set.mem_ofPred_eq, SimpleGraph.ConnectedComponent.mem_supp_iff,
      weightedResistorNetwork_supportGraph G hw] at hv₀ ⊢
    exact ⟨fun hr ↦ (SimpleGraph.ConnectedComponent.sound hr.symm).trans hv₀,
      fun hv ↦ SimpleGraph.ConnectedComponent.exact (hv₀.trans hv.symm)⟩
  exact hS_eq ▸ (weightedResistorNetwork G w).isIsolated_reachableSet v₀

private lemma effectiveResistance_comp_eq [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) [Fintype c.supp] (u v : c.supp) :
    (weightedResistorNetwork G w).effectiveResistance u.1 v.1 =
      (weightedResistorNetwork c.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val))).effectiveResistance u v := by
  rw [← weightedResistorNetwork_induce_comp_eq G w c]
  exact (weightedResistorNetwork G w).effectiveResistance_induce
    (weightedResistorNetwork_isIsolated_comp G hw c)
    (by rw [weightedResistorNetwork_supportGraph G hw]; exact c.reachable_of_mem_supp u.2 v.2)

private lemma relativeResistance_comp_eq [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) [Fintype c.supp] (u v : c.supp) :
    relativeResistance (weightedResistorNetwork G w) u.1 v.1 =
      relativeResistance (weightedResistorNetwork c.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val))) u v := by
  rw [relativeResistance_def, relativeResistance_def, effectiveResistance_comp_eq G hw c u v,
    ← weightedResistorNetwork_induce_comp_eq G w c, ResistorNetwork.induce_conductance]

private lemma nodeCurvature_comp_eq [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) [Fintype c.supp] (u : c.supp) :
    nodeCurvature (weightedResistorNetwork G w) u.1 =
      nodeCurvature (weightedResistorNetwork c.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val))) u := by
  classical
  let N := weightedResistorNetwork G w; rw [nodeCurvature_def, nodeCurvature_def]; congr 2
  have hsub : ∑ j : V, relativeResistance N u.1 j =
      ∑ j ∈ Finset.univ.filter (· ∈ c.supp), relativeResistance N u.1 j := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact relativeResistance_eq_zero_of_not_adj (by
      rw [weightedResistorNetwork_supportGraph G hw]
      exact fun hadj ↦ hj (c.mem_supp_of_adj_mem_supp u.2 hadj))
  rw [hsub]
  exact Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun v _ ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, Subtype.ext rfl⟩)
    (fun x hx ↦ relativeResistance_comp_eq G hw c u ⟨x, (Finset.mem_filter.mp hx).2⟩)

private lemma linkCurvature_comp_eq [Fintype V] (G : SimpleGraph V) {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 < w e) (c : G.ConnectedComponent) [Fintype c.supp] (u v : c.supp) :
    linkCurvature (weightedResistorNetwork G w) u.1 v.1 =
      linkCurvature (weightedResistorNetwork c.toSimpleGraph
        (fun e ↦ w (e.map Subtype.val))) u v := by
  have hsup := weightedResistorNetwork_supportGraph G hw
  have hsup_c := weightedResistorNetwork_supportGraph c.toSimpleGraph (compWeights_pos hw c)
  rcases Classical.em (G.Adj u.1 v.1) with hadj | hnadj
  · rw [linkCurvature_eq_of_adj (by rwa [hsup]), linkCurvature_eq_of_adj (by rwa [hsup_c]),
      nodeCurvature_comp_eq G hw c u, nodeCurvature_comp_eq G hw c v,
      effectiveResistance_comp_eq G hw c u v]
  · rw [linkCurvature_eq_zero_of_not_adj (by rwa [hsup]),
      linkCurvature_eq_zero_of_not_adj (by rwa [hsup_c])]

end ComponentRestriction

/-! ### 3. Appendix A.2 Property 4: Stronger Node Curvature Bounds and Equality -/

section Property4

variable {V : Type*}

/-- Number of connected components `β(G_i \ {i})` of `G_i` after deleting vertex `i`. -/
noncomputable def componentDeletedVertexCount (G : SimpleGraph V) (i : V) : ℕ :=
  Nat.card (((G.connectedComponentMk i).toSimpleGraph).induce
    {x : (G.connectedComponentMk i).supp | x.1 ≠ i}).ConnectedComponent

theorem componentDeletedVertexCount_def (G : SimpleGraph V) (i : V) :
    componentDeletedVertexCount G i =
      Nat.card (((G.connectedComponentMk i).toSimpleGraph).induce
        {x : (G.connectedComponentMk i).supp | x.1 ≠ i}).ConnectedComponent := by
  unfold componentDeletedVertexCount; rfl

private lemma componentDeletedVertexCount_eq_compl (G : SimpleGraph V) (i : V) :
    componentDeletedVertexCount G i =
      Nat.card (((G.connectedComponentMk i).toSimpleGraph).induce
        ({⟨i, self_mem_comp_supp G i⟩}ᶜ :
          Set (G.connectedComponentMk i).supp)).ConnectedComponent := by
  rw [componentDeletedVertexCount_def, show {x : (G.connectedComponentMk i).supp | x.1 ≠ i} =
    ({⟨i, self_mem_comp_supp G i⟩}ᶜ : Set _) from Set.ext fun x ↦ by simp [Subtype.ext_iff]]

/-- When `G` is connected, `componentDeletedVertexCount G i` agrees with `β(G \ {i})`. -/
theorem componentDeletedVertexCount_eq_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) :
    componentDeletedVertexCount G i = Nat.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent := by
  rw [componentDeletedVertexCount_def]; let c := G.connectedComponentMk i
  have hmem : ∀ x : V, x ∈ c.supp := fun x ↦
    SimpleGraph.ConnectedComponent.sound (hconn.preconnected x i)
  let iso : (c.toSimpleGraph.induce {x : c.supp | x.1 ≠ i}) ≃g G.induce ({i}ᶜ : Set V) :=
    { toFun := fun u ↦ ⟨u.1.1, u.2⟩, invFun := fun v ↦ ⟨⟨v.1, hmem v.1⟩, v.2⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact Nat.card_congr iso.connectedComponentEquiv

private def sym2LeftEmb (a : V) : V ↪ Sym2 V where
  toFun x := s(a, x)
  inj' _ _ h := by rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

@[simp] private lemma sym2LeftEmb_apply (a x : V) : sym2LeftEmb a x = s(a, x) := rfl

private lemma card_neighbor_eq_sum_card_vertexComponentCut [Fintype V] (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] [Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent] :
    G.degree i =
      ∑ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent, (vertexComponentCut G i C).card := by
  classical
  have hdisj : Set.PairwiseDisjoint
      (Finset.univ : Finset (G.induce ({i}ᶜ : Set V)).ConnectedComponent)
      (vertexComponentCut G i) := fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ by
    obtain ⟨u₁, hu₁, _, rfl⟩ := mem_vertexComponentCut_iff.mp h1
    obtain ⟨u₂, hu₂, _, heq⟩ := mem_vertexComponentCut_iff.mp h2
    exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₁
      (Subtype.ext ((sym2LeftEmb i).injective heq) ▸ hu₂))
  have hunion : Finset.univ.biUnion (vertexComponentCut G i) =
      (G.neighborFinset i).map (sym2LeftEmb i) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_vertexComponentCut_iff,
      Finset.mem_map, G.mem_neighborFinset, sym2LeftEmb_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, u, _, hadj, rfl⟩; exact ⟨u.1, hadj, rfl⟩
    · rintro ⟨j, hadj, rfl⟩
      exact ⟨(G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hadj.ne.symm⟩,
        ⟨j, hadj.ne.symm⟩, rfl, hadj, rfl⟩
  rw [← Finset.card_biUnion hdisj, hunion, Finset.card_map, G.card_neighborFinset_eq_degree]

/-- Stronger node curvature bounds in the connected setting:
`1 - d_i / 2 ≤ p_i ≤ 1 - β(G \ {i}) / 2` on any finite connected weighted graph `(G, w)`. -/
theorem nodeCurvature_bounds_of_connected [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) [Fintype (G.neighborSet i)] :
    1 - (G.degree i : ℝ) / 2 ≤ nodeCurvature (weightedResistorNetwork G w) i ∧
      nodeCurvature (weightedResistorNetwork G w) i ≤
        1 - (Nat.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent : ℝ) / 2 := by
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  refine ⟨combDegree_weighted_eq G hw i ▸ one_sub_half_combDegree_le_nodeCurvature N i, ?_⟩
  classical
  let _ : Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, nodeCurvature_eq_sub_half_sum_neighborFinset N i,
    show N.supportGraph.neighborFinset i = G.neighborFinset i from
      Finset.ext fun j ↦ by simp [hsup],
    sum_neighbor_relativeResistance_eq_sum_vertexComponentCut G w i]
  have hsum_ge : (Fintype.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent : ℝ) ≤
      ∑ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
        ∑ e ∈ vertexComponentCut G i C, relativeResistanceSym2 N e := by
    simpa using Finset.sum_le_sum
      (s := (Finset.univ : Finset (G.induce ({i}ᶜ : Set V)).ConnectedComponent)) fun C _ ↦
      one_le_sum_vertexComponentCut_relativeResistanceSym2 G hw
        (vertexComponentCut_nonempty_of_connected hconn i C)
  linarith

private lemma card_compl_connectedComponent_eq_degree_iff_of_connected [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (i : V) [Fintype (G.neighborSet i)] :
    Nat.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent = G.degree i ↔
      ∀ j : V, G.Adj i j → G.IsBridge s(i, j) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  refine ⟨fun heq ↦ ?_, fun hbr ↦ ?_⟩
  · have hb := nodeCurvature_bounds_of_connected G hconn (w := fun _ ↦ 1) (fun _ _ ↦ one_pos) i
    rw [heq] at hb; exact (weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff
      G (fun _ _ ↦ one_pos) i).mp (le_antisymm hb.2 hb.1)
  · have hcard1 : ∀ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
        (vertexComponentCut G i C).card = 1 := fun C ↦ by
      obtain ⟨e₀, he₀⟩ := vertexComponentCut_nonempty_of_connected hconn i C
      obtain ⟨u₀, hu₀, hadj₀, rfl⟩ := mem_vertexComponentCut_iff.mp he₀
      refine Finset.card_eq_one.mpr ⟨s(i, u₀.1), Finset.ext fun e ↦ ?_⟩
      rw [Finset.mem_singleton]; refine ⟨fun he ↦ ?_, fun heq ↦ heq ▸ he₀⟩
      obtain ⟨u, hu, hadj, rfl⟩ := mem_vertexComponentCut_iff.mp he; by_contra hne
      have hadj0_del : (G.deleteEdges {s(i, u.1)}).Adj i u₀.1 := by
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hadj₀, Ne.symm hne⟩
      exact SimpleGraph.isBridge_iff.mp (hbr u.1 hadj)
        (hadj0_del.reachable.trans (induce_reachable_deleteEdges
          (C.reachable_of_mem_supp hu₀ hu) (by simp) (Sym2.mem_mk_left i u.1)))
    rw [Nat.card_eq_fintype_card, card_neighbor_eq_sum_card_vertexComponentCut G i]; simp [hcard1]

/-- Combinatorial bridge criterion: `β(G_i \ {i}) = d_i` iff every link incident to `i` is a
bridge of `G`. -/
theorem componentDeletedVertexCount_eq_degree_iff_forall_isBridge [Finite V]
    (G : SimpleGraph V) (i : V) [Fintype (G.neighborSet i)] :
    componentDeletedVertexCount G i = G.degree i ↔ ∀ j : V, G.Adj i j → G.IsBridge s(i, j) := by
  let c := G.connectedComponentMk i; let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  let _ : Fintype (c.toSimpleGraph.neighborSet i₀) := Fintype.ofFinite _
  rw [componentDeletedVertexCount_eq_compl G i, ← degree_toSimpleGraph_eq c i₀]
  exact (card_compl_connectedComponent_eq_degree_iff_of_connected
    c.connected_toSimpleGraph i₀).trans (forall_adj_isBridge_toSimpleGraph_iff c i₀)

/-- Upper-bound equality characterization in the connected setting:
`p_i = 1 - β(G \ {i}) / 2` iff every link incident to `i` is a bridge. -/
theorem nodeCurvature_eq_upper_bound_iff_of_connected [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i =
        1 - (Nat.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent : ℝ) / 2 ↔
      ∀ j : V, G.Adj i j → G.IsBridge s(i, j) := by
  classical
  let N := weightedResistorNetwork G w
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  let _ : Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  refine ⟨fun heq j hadj ↦ ?_, fun hbr ↦ ?_⟩
  · rw [Nat.card_eq_fintype_card, nodeCurvature_eq_sub_half_sum_neighborFinset N i,
      show N.supportGraph.neighborFinset i = G.neighborFinset i from
        Finset.ext fun x ↦ by simp [hsup],
      sum_neighbor_relativeResistance_eq_sum_vertexComponentCut G w i] at heq
    have hdiff0 : ∑ C : (G.induce ({i}ᶜ : Set V)).ConnectedComponent,
        ((∑ e ∈ vertexComponentCut G i C, relativeResistanceSym2 N e) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    have hall1 := (Finset.sum_eq_zero_iff_of_nonneg fun C _ ↦ sub_nonneg.mpr
      (one_le_sum_vertexComponentCut_relativeResistanceSym2 G hw
        (vertexComponentCut_nonempty_of_connected hconn i C))).mp hdiff0
    let Cj := (G.induce ({i}ᶜ : Set V)).connectedComponentMk ⟨j, hadj.ne.symm⟩
    obtain ⟨_, _, e, he_eq, he_br⟩ := (sum_vertexComponentCut_relativeResistanceSym2_eq_one_iff
      G hw (vertexComponentCut_nonempty_of_connected hconn i Cj)).mp
        (by linarith [hall1 Cj (Finset.mem_univ Cj)])
    have hmem : s(i, j) ∈ vertexComponentCut G i Cj :=
      mem_vertexComponentCut_iff.mpr ⟨⟨j, hadj.ne.symm⟩, rfl, hadj, rfl⟩
    exact (Finset.mem_singleton.mp (he_eq ▸ hmem)) ▸ he_br
  · rw [(card_compl_connectedComponent_eq_degree_iff_of_connected hconn i).mpr hbr]
    exact (weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw i).mpr hbr

/-- Stronger node curvature bounds on an arbitrary finite weighted graph `(G, w)`:
`1 - d_i / 2 ≤ p_i ≤ 1 - β(G_i \ {i}) / 2`. -/
theorem nodeCurvature_stronger_bounds [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) [Fintype (G.neighborSet i)] :
    1 - (G.degree i : ℝ) / 2 ≤ nodeCurvature (weightedResistorNetwork G w) i ∧
      nodeCurvature (weightedResistorNetwork G w) i ≤
        1 - (componentDeletedVertexCount G i : ℝ) / 2 := by
  let c := G.connectedComponentMk i; let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  let _ : Fintype (c.toSimpleGraph.neighborSet i₀) := Fintype.ofFinite _
  have hb := nodeCurvature_bounds_of_connected c.toSimpleGraph c.connected_toSimpleGraph
    (compWeights_pos hw c) i₀
  rwa [← degree_toSimpleGraph_eq c i₀, nodeCurvature_comp_eq G hw c i₀,
    componentDeletedVertexCount_eq_compl G i]

/-- Stronger upper-bound equality characterization on an arbitrary finite weighted graph:
`p_i = 1 - β(G_i \ {i}) / 2` iff every link incident to `i` is a cut link (bridge) of `G`. -/
theorem nodeCurvature_eq_stronger_upper_bound_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) (i : V) :
    nodeCurvature (weightedResistorNetwork G w) i =
        1 - (componentDeletedVertexCount G i : ℝ) / 2 ↔
      ∀ j : V, G.Adj i j → G.IsBridge s(i, j) := by
  let c := G.connectedComponentMk i; let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  rw [nodeCurvature_comp_eq G hw c i₀, componentDeletedVertexCount_eq_compl G i]
  exact (nodeCurvature_eq_upper_bound_iff_of_connected c.toSimpleGraph
    c.connected_toSimpleGraph (compWeights_pos hw c) i₀).trans
    (forall_adj_isBridge_toSimpleGraph_iff c i₀)

/-- Combinatorial upper bound `β(G_i \ {i}) ≤ d_i` for every vertex `i` of a finite graph `G`. -/
theorem componentDeletedVertexCount_le_degree [Finite V] (G : SimpleGraph V) (i : V)
    [Fintype (G.neighborSet i)] : componentDeletedVertexCount G i ≤ G.degree i := by
  let _ : Fintype V := Fintype.ofFinite V
  have hb := nodeCurvature_stronger_bounds G (w := fun _ ↦ 1) (fun _ _ ↦ one_pos) i
  exact_mod_cast (show (componentDeletedVertexCount G i : ℝ) ≤ (G.degree i : ℝ) by
    linarith [hb.1, hb.2])

/-- Whenever `G.Adj i j`, `1 ≤ β(G_i \ {i})`, implying `p_i ≤ 1 / 2` for non-isolated nodes. -/
theorem one_le_componentDeletedVertexCount_of_adj [Finite V] {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) : 1 ≤ componentDeletedVertexCount G i := by
  let c := G.connectedComponentMk i
  let j₀ : {x : c.supp | x.1 ≠ i} :=
    ⟨⟨j, c.mem_supp_of_adj_mem_supp (self_mem_comp_supp G i) hadj⟩, hadj.ne.symm⟩
  let H := c.toSimpleGraph.induce {x : c.supp | x.1 ≠ i}
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  rw [componentDeletedVertexCount_def, Nat.card_eq_fintype_card]
  exact @Fintype.card_pos H.ConnectedComponent _ ⟨H.connectedComponentMk j₀⟩

end Property4

/-! ### 4. Appendix A.2 Property 5: Cut Nodes (`prop: cut node is negative`, L616–620) -/

section Property5

variable {V : Type*}

/-- On a connected finite graph `G`, `i` is a cut vertex iff `2 ≤ β(G \ {i})`. -/
theorem isCutVertex_iff_two_le_card_compl_connectedComponent [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (i : V) :
    G.IsCutVertex i ↔ 2 ≤ Nat.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent := by
  let _ : Fintype (G.induce ({i}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨fun ⟨u, w, hui, hwi, _, hall⟩ ↦ ?_, fun h2 ↦ ?_⟩
  · let u' : ({i}ᶜ : Set V) := ⟨u, hui⟩; let w' : ({i}ᶜ : Set V) := ⟨w, hwi⟩
    have hne : (G.induce ({i}ᶜ : Set V)).connectedComponentMk u' ≠
        (G.induce ({i}ᶜ : Set V)).connectedComponentMk w' := fun heq ↦ by
      obtain ⟨p, hp⟩ := (induce_compl_singleton_reachable_iff u' w').mp
        (SimpleGraph.ConnectedComponent.exact heq)
      exact hp (hall p)
    have hlt := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩; omega
  · obtain ⟨C₁, C₂, hne⟩ := Fintype.one_lt_card_iff.mp (by omega :
      1 < Fintype.card (G.induce ({i}ᶜ : Set V)).ConnectedComponent)
    obtain ⟨u', rfl⟩ := Quot.exists_rep C₁; obtain ⟨w', rfl⟩ := Quot.exists_rep C₂
    refine ⟨u'.1, w'.1, u'.2, w'.2, hconn.preconnected u'.1 w'.1, fun p ↦ ?_⟩
    by_contra hnot; exact hne (SimpleGraph.ConnectedComponent.sound
      ((induce_compl_singleton_reachable_iff u' w').mpr ⟨p, hnot⟩))

/-- Structural cut-vertex characterization on arbitrary finite graphs:
`G.IsCutVertex i ↔ 2 ≤ β(G_i \ {i})`. -/
theorem isCutVertex_iff_two_le_componentDeletedVertexCount [Finite V] (G : SimpleGraph V) (i : V) :
    G.IsCutVertex i ↔ 2 ≤ componentDeletedVertexCount G i := by
  rw [← isCutVertex_toSimpleGraph_iff (G.connectedComponentMk i) ⟨i, self_mem_comp_supp G i⟩,
    componentDeletedVertexCount_eq_compl G i]
  exact isCutVertex_iff_two_le_card_compl_connectedComponent
    (G.connectedComponentMk i).connected_toSimpleGraph ⟨i, self_mem_comp_supp G i⟩

/-- Every cut vertex of a finite simple graph has combinatorial degree at least `2`. -/
theorem two_le_degree_of_isCutVertex [Finite V] {G : SimpleGraph V} {i : V}
    (hcut : G.IsCutVertex i) [Fintype (G.neighborSet i)] : 2 ≤ G.degree i :=
  ((isCutVertex_iff_two_le_componentDeletedVertexCount G i).mp hcut).trans
    (componentDeletedVertexCount_le_degree G i)

/-- Every cut node `i` has nonpositive node resistance curvature: `p_i ≤ 0`. -/
theorem nodeCurvature_nonpos_of_isCutVertex [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i) :
    nodeCurvature (weightedResistorNetwork G w) i ≤ 0 := by
  let _ : Fintype (G.neighborSet i) := Fintype.ofFinite _
  have h2 : (2 : ℝ) ≤ (componentDeletedVertexCount G i : ℝ) := by
    exact_mod_cast (isCutVertex_iff_two_le_componentDeletedVertexCount G i).mp hcut
  linarith [(nodeCurvature_stronger_bounds G hw i).2]

/-- Zero-curvature characterization at a cut node `i`: `p_i = 0 ↔ G.degree i = 2`. -/
theorem nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i)
    [Fintype (G.neighborSet i)] :
    nodeCurvature (weightedResistorNetwork G w) i = 0 ↔ G.degree i = 2 := by
  have h2 := (isCutVertex_iff_two_le_componentDeletedVertexCount G i).mp hcut
  have hb := (nodeCurvature_stronger_bounds G hw i).2
  refine ⟨fun hp0 ↦ ?_, fun hd2 ↦ ?_⟩
  · have h2r : (2 : ℝ) ≤ (componentDeletedVertexCount G i : ℝ) := by exact_mod_cast h2
    have hcomp_eq2 : componentDeletedVertexCount G i = 2 := by
      exact_mod_cast (show (componentDeletedVertexCount G i : ℝ) = 2 by linarith)
    have hdeg_eq := (componentDeletedVertexCount_eq_degree_iff_forall_isBridge G i).mpr
      ((nodeCurvature_eq_stronger_upper_bound_iff G hw i).mp (by linarith))
    omega
  · have hle := componentDeletedVertexCount_le_degree G i
    have hbr := (componentDeletedVertexCount_eq_degree_iff_forall_isBridge G i).mp (by omega)
    rw [(weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw i).mpr hbr, hd2]
    norm_num

/-- `combDegree` variant of `nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex`. -/
theorem nodeCurvature_eq_zero_iff_combDegree_eq_two_of_isCutVertex [Fintype V]
    (G : SimpleGraph V) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V}
    (hcut : G.IsCutVertex i) :
    nodeCurvature (weightedResistorNetwork G w) i = 0 ↔
      combDegree (weightedResistorNetwork G w) i = 2 := by
  let _ : Fintype (G.neighborSet i) := Fintype.ofFinite _
  rw [combDegree_weighted_eq G hw i,
    nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex G hw hcut]

/-- Strict negativity characterization at a cut node `i`: `p_i < 0 ↔ 2 < G.degree i`. -/
theorem nodeCurvature_neg_iff_two_lt_degree_of_isCutVertex [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i)
    [Fintype (G.neighborSet i)] :
    nodeCurvature (weightedResistorNetwork G w) i < 0 ↔ 2 < G.degree i := by
  have hd2 := two_le_degree_of_isCutVertex hcut
  rw [lt_iff_le_and_ne, and_iff_right (nodeCurvature_nonpos_of_isCutVertex G hw hcut), ne_eq,
    nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex G hw hcut]; omega

/-- `combDegree` variant of `nodeCurvature_neg_iff_two_lt_degree_of_isCutVertex`. -/
theorem nodeCurvature_neg_iff_two_lt_combDegree_of_isCutVertex [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i) :
    nodeCurvature (weightedResistorNetwork G w) i < 0 ↔
      2 < combDegree (weightedResistorNetwork G w) i := by
  let _ : Fintype (G.neighborSet i) := Fintype.ofFinite _
  rw [combDegree_weighted_eq G hw i, nodeCurvature_neg_iff_two_lt_degree_of_isCutVertex G hw hcut]

end Property5

/-! ### 5. Appendix A.2 Corollary 1: Fiedler's Cut-Node Dichotomy (L622–625) -/

section FiedlerDichotomy

variable {V : Type*}

private lemma isCutVertex_of_isBridge_of_adj_ne {G : SimpleGraph V} {u w y : V}
    (hadj_uw : G.Adj u w) (hbr_uw : G.IsBridge s(u, w)) (hadj_wy : G.Adj w y) (hyu : y ≠ u) :
    G.IsCutVertex w := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨u, y, hadj_uw.ne, hadj_wy.ne.symm, hadj_uw.reachable.trans hadj_wy.reachable, fun q ↦ ?_⟩
  by_contra hnot
  have hr_ind : (G.induce ({w}ᶜ : Set V)).Reachable ⟨u, hadj_uw.ne⟩ ⟨y, hadj_wy.ne.symm⟩ :=
    (induce_compl_singleton_reachable_iff ⟨u, hadj_uw.ne⟩ ⟨y, hadj_wy.ne.symm⟩).mpr ⟨q, hnot⟩
  have hyw_del : (G.deleteEdges {s(u, w)}).Adj y w := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    exact ⟨hadj_wy.symm, fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hyu h1; exact hadj_uw.ne h2.symm]⟩
  exact SimpleGraph.isBridge_iff.mp hbr_uw ((induce_reachable_deleteEdges hr_ind (by simp)
    (Sym2.mem_mk_right u w)).trans hyw_del.reachable)

/-- Fiedler's cut-node dichotomy in the connected setting: if a finite connected weighted graph
`(G, w)` has a cut node, then either `G` is isomorphic to a path graph or `G` has a vertex with
negative node resistance curvature. -/
theorem fiedler_cutVertex_dichotomy [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i) :
    Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∨
      ∃ x : V, nodeCurvature (weightedResistorNetwork G w) x < 0 := by
  classical
  rw [or_iff_not_imp_right]; intro hno_neg; push Not at hno_neg
  have hcut_bridges (z : V) (hz : G.IsCutVertex z) : ∀ y : V, G.Adj z y → G.IsBridge s(z, y) := by
    have hpz0 := le_antisymm (nodeCurvature_nonpos_of_isCutVertex G hw hz) (hno_neg z)
    have hdz2 := (nodeCurvature_eq_zero_iff_degree_eq_two_of_isCutVertex G hw hz).mp hpz0
    have h2 := (isCutVertex_iff_two_le_componentDeletedVertexCount G z).mp hz
    have hle := componentDeletedVertexCount_le_degree G z
    exact (componentDeletedVertexCount_eq_degree_iff_forall_isBridge G z).mp (by omega)
  have hstep {a b : V} (hab : G.Adj a b) (ha : ∀ z : V, G.Adj a z → G.IsBridge s(a, z))
      (y : V) (hby : G.Adj b y) : G.IsBridge s(b, y) :=
    if hy : y = a then hy ▸ Sym2.eq_swap ▸ ha _ hab
    else hcut_bridges _ (isCutVertex_of_isBridge_of_adj_ne hab (ha _ hab) hby hy) y hby
  have hwalk {a b : V} (p : G.Walk a b) :
      (∀ z : V, G.Adj a z → G.IsBridge s(a, z)) → ∀ y : V, G.Adj b y → G.IsBridge s(b, y) := by
    induction p with | nil => exact id | cons hac _ ih => exact fun ha ↦ ih (hstep hac ha)
  have hall_bridge (x : V) : ∀ y : V, G.Adj x y → G.IsBridge s(x, y) :=
    let ⟨p⟩ := hconn.preconnected i x; hwalk p (hcut_bridges i hcut)
  refine (SimpleGraph.IsTree.mk hconn (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      fun {x y} hxy ↦ hall_bridge x y hxy)).nonempty_iso_pathGraph_of_degree_le_two fun x ↦ ?_
  have hpx := (weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw x).mpr
    (hall_bridge x)
  exact_mod_cast (show (G.degree x : ℝ) ≤ 2 by linarith [hno_neg x])

/-- Fiedler's cut-node dichotomy on arbitrary finite weighted graphs: if `i` is a cut node of
`(G, w)`, then either its connected component `G_i` is isomorphic to a path graph or `G_i`
contains a vertex with negative node resistance curvature. -/
theorem fiedler_cutVertex_component_dichotomy [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i : V} (hcut : G.IsCutVertex i) :
    Nonempty ((G.connectedComponentMk i).toSimpleGraph ≃g
        SimpleGraph.pathGraph (Nat.card (G.connectedComponentMk i).supp)) ∨
      ∃ x ∈ (G.connectedComponentMk i).supp,
        nodeCurvature (weightedResistorNetwork G w) x < 0 := by
  let c := G.connectedComponentMk i; let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  rcases fiedler_cutVertex_dichotomy c.toSimpleGraph c.connected_toSimpleGraph
      (compWeights_pos hw c) ((isCutVertex_toSimpleGraph_iff c i₀).mpr hcut) with hpath | ⟨u, hneg⟩
  · left; rw [Nat.card_eq_fintype_card]; exact hpath
  · right; exact ⟨u.1, u.2, by rwa [nodeCurvature_comp_eq G hw c u]⟩

end FiedlerDichotomy

/-! ### 6. Appendix A.3 Property 6: Stronger Link Curvature Bounds and Equality (L640–661) -/

section Property6

variable {V : Type*}

/-- Set `𝓛_{ij}` of edges of `G` other than `s(i, j)` incident to `i` or `j`. -/
noncomputable def incidentOtherLinks [Fintype V] (G : SimpleGraph V) (i j : V) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V)
    (fun e ↦ e ∈ G.edgeSet ∧ e ≠ s(i, j) ∧ (i ∈ e ∨ j ∈ e)) (Classical.decPred _) Finset.univ

theorem incidentOtherLinks_def [Fintype V] (G : SimpleGraph V) (i j : V) :
    incidentOtherLinks G i j =
      @Finset.filter (Sym2 V) (fun e ↦ e ∈ G.edgeSet ∧ e ≠ s(i, j) ∧ (i ∈ e ∨ j ∈ e))
        (Classical.decPred _) Finset.univ := by unfold incidentOtherLinks; rfl

@[simp, grind =]
theorem mem_incidentOtherLinks_iff [Fintype V] {G : SimpleGraph V} {i j : V} {e : Sym2 V} :
    e ∈ incidentOtherLinks G i j ↔ e ∈ G.edgeSet ∧ e ≠ s(i, j) ∧ (i ∈ e ∨ j ∈ e) := by
  classical rw [incidentOtherLinks_def]
  convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))

theorem incidentOtherLinks_symm [Fintype V] (G : SimpleGraph V) (i j : V) :
    incidentOtherLinks G i j = incidentOtherLinks G j i := by
  ext e; rw [mem_incidentOtherLinks_iff, mem_incidentOtherLinks_iff, Sym2.eq_swap, or_comm]

private lemma incidentOtherLinks_disjoint_union [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    Disjoint (((G.neighborFinset i).erase j).map (sym2LeftEmb i))
        (((G.neighborFinset j).erase i).map (sym2LeftEmb j)) ∧
      incidentOtherLinks G i j = (((G.neighborFinset i).erase j).map (sym2LeftEmb i)) ∪
        (((G.neighborFinset j).erase i).map (sym2LeftEmb j)) := by
  refine ⟨Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_, Finset.ext fun e ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨_, _, heq⟩ := Finset.mem_map.mp h2
    rcases Sym2.eq_iff.mp heq with ⟨h1', _⟩ | ⟨h1', _⟩
    · exact hadj.ne h1'.symm
    · exact (Finset.mem_erase.mp hx).1 h1'.symm
  · simp only [mem_incidentOtherLinks_iff, Finset.mem_union, Finset.mem_map, Finset.mem_erase,
      G.mem_neighborFinset, sym2LeftEmb_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨heG, hne, hi | hj⟩
      · obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hi
        exact Or.inl ⟨x, ⟨fun h ↦ hne (by rw [h]), G.mem_edgeSet.mp heG⟩, rfl⟩
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hj
        exact Or.inr ⟨y, ⟨fun h ↦ hne (by rw [h, Sym2.eq_swap]), G.mem_edgeSet.mp heG⟩, rfl⟩
    · rintro (⟨x, ⟨hxj, hix⟩, rfl⟩ | ⟨y, ⟨hyi, hjy⟩, rfl⟩)
      · exact ⟨G.mem_edgeSet.mpr hix, fun h ↦ hxj ((sym2LeftEmb i).injective h),
          Or.inl (Sym2.mem_mk_left i x)⟩
      · exact ⟨G.mem_edgeSet.mpr hjy,
          fun h ↦ hyi ((sym2LeftEmb j).injective (h.trans Sym2.eq_swap)),
          Or.inr (Sym2.mem_mk_left j y)⟩

/-- On an edge `G.Adj i j`, `|𝓛_{ij}| + 2 = d_i + d_j`. -/
theorem card_incidentOtherLinks_add_two [Fintype V] {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    (incidentOtherLinks G i j).card + 2 = G.degree i + G.degree j := by
  classical
  obtain ⟨hdisj, hunion⟩ := incidentOtherLinks_disjoint_union hadj
  have hc1 := Finset.card_erase_add_one ((G.mem_neighborFinset i j).mpr hadj)
  have hc2 := Finset.card_erase_add_one ((G.mem_neighborFinset j i).mpr hadj.symm)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    ← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]; omega

/-- **Rewritten link resistance curvature**: on any active link `i ∼ j`,
`κ_{ij} = (4 - ∑_{e ∈ 𝓛_{ij}} c_e ω_e - 2 c_{ij} ω_{ij}) / ω_{ij}`. -/
theorem linkCurvature_eq_rewritten [Fintype V] {N : ResistorNetwork V} {i j : V}
    (hadj : N.supportGraph.Adj i j) :
    linkCurvature N i j =
      (4 - ∑ e ∈ incidentOtherLinks N.supportGraph i j, relativeResistanceSym2 N e -
        2 * relativeResistance N i j) / N.effectiveResistance i j := by
  classical
  obtain ⟨hdisj, hunion⟩ := incidentOtherLinks_disjoint_union hadj
  have hsum_i := Finset.add_sum_erase (N.supportGraph.neighborFinset i)
    (fun x ↦ relativeResistance N i x) ((N.supportGraph.mem_neighborFinset i j).mpr hadj)
  have hsum_j := Finset.add_sum_erase (N.supportGraph.neighborFinset j)
    (fun y ↦ relativeResistance N j y) ((N.supportGraph.mem_neighborFinset j i).mpr hadj.symm)
  have hsum_L : ∑ e ∈ incidentOtherLinks N.supportGraph i j, relativeResistanceSym2 N e =
      (∑ x ∈ (N.supportGraph.neighborFinset i).erase j, relativeResistance N i x) +
        (∑ y ∈ (N.supportGraph.neighborFinset j).erase i, relativeResistance N j y) := by
    rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]; simp
  rw [linkCurvature_eq_of_adj hadj, nodeCurvature_eq_sub_half_sum_neighborFinset N i,
    nodeCurvature_eq_sub_half_sum_neighborFinset N j]
  congr 1; rw [relativeResistance_symm N j i] at hsum_j; linarith

/-- Weighted-graph specialization of `linkCurvature_eq_rewritten`. -/
theorem weightedResistorNetwork_linkCurvature_eq_rewritten [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    let N := weightedResistorNetwork G w
    linkCurvature N i j = (4 - ∑ e ∈ incidentOtherLinks G i j, relativeResistanceSym2 N e -
      2 * relativeResistance N i j) / N.effectiveResistance i j := by
  intro N; have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  rw [linkCurvature_eq_rewritten (by rwa [hsup] : N.supportGraph.Adj i j), hsup]

/-- Edge cut of `G` between `{i, j}` and connected component `C` of `G \ {i, j}`. -/
noncomputable def pairComponentCut [Fintype V] (G : SimpleGraph V) (i j : V)
    (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) : Finset (Sym2 V) :=
  @Finset.filter (Sym2 V)
    (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i, j}ᶜ : Set V), u ∈ C ∧ (e = s(i, u.1) ∨ e = s(j, u.1)))
    (Classical.decPred _) Finset.univ

theorem pairComponentCut_def [Fintype V] (G : SimpleGraph V) (i j : V)
    (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) :
    pairComponentCut G i j C = @Finset.filter (Sym2 V)
      (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i, j}ᶜ : Set V), u ∈ C ∧ (e = s(i, u.1) ∨ e = s(j, u.1)))
      (Classical.decPred _) Finset.univ := by unfold pairComponentCut; rfl

@[simp, grind =]
theorem mem_pairComponentCut_iff [Fintype V] {G : SimpleGraph V} {i j : V}
    {C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent} {e : Sym2 V} :
    e ∈ pairComponentCut G i j C ↔ ∃ u : ({i, j}ᶜ : Set V), u ∈ C ∧
      ((G.Adj i u.1 ∧ e = s(i, u.1)) ∨ (G.Adj j u.1 ∧ e = s(j, u.1))) := by
  classical rw [pairComponentCut_def]
  have hmem : e ∈ @Finset.filter (Sym2 V)
      (fun e ↦ e ∈ G.edgeSet ∧ ∃ u : ({i, j}ᶜ : Set V), u ∈ C ∧ (e = s(i, u.1) ∨ e = s(j, u.1)))
      (Classical.decPred _) Finset.univ ↔
      e ∈ G.edgeSet ∧ ∃ u : ({i, j}ᶜ : Set V), u ∈ C ∧ (e = s(i, u.1) ∨ e = s(j, u.1)) := by
    convert Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))
  rw [hmem]
  exact ⟨fun ⟨heG, u, hu, h⟩ ↦ h.elim (fun hr ↦ ⟨u, hu, Or.inl ⟨G.mem_edgeSet.mp (hr ▸ heG), hr⟩⟩)
      (fun hr ↦ ⟨u, hu, Or.inr ⟨G.mem_edgeSet.mp (hr ▸ heG), hr⟩⟩),
    fun ⟨u, hu, h⟩ ↦ h.elim (fun ⟨ha, hr⟩ ↦ ⟨hr ▸ G.mem_edgeSet.mpr ha, u, hu, Or.inl hr⟩)
      (fun ⟨ha, hr⟩ ↦ ⟨hr ▸ G.mem_edgeSet.mpr ha, u, hu, Or.inr hr⟩)⟩

theorem pairComponentCut_subset_edgeSet [Fintype V] (G : SimpleGraph V) (i j : V)
    (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) :
    (pairComponentCut G i j C : Set (Sym2 V)) ⊆ G.edgeSet := fun _ he ↦ by
  rcases mem_pairComponentCut_iff.mp he with ⟨_, _, ⟨hadj, rfl⟩ | ⟨hadj, rfl⟩⟩ <;>
    exact G.mem_edgeSet.mpr hadj

theorem pairComponentCut_eq_edgeCut [Fintype V] (G : SimpleGraph V) (i j : V)
    (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) :
    (pairComponentCut G i j C : Set (Sym2 V)) =
      (Graph.ofSimpleGraph G).edgeCut (Subtype.val '' C.supp) := by
  ext e; rw [Finset.mem_coe, mem_pairComponentCut_iff, Graph.mem_edgeCut_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, ⟨hadj, rfl⟩ | ⟨hadj, rfl⟩⟩ <;>
      [exact ⟨u.1, i, ⟨Sym2.eq_swap, G.mem_edgeSet.mpr hadj⟩, ⟨u, hu, rfl⟩,
        fun ⟨v, _, hv⟩ ↦ v.2 (by simp [hv])⟩;
       exact ⟨u.1, j, ⟨Sym2.eq_swap, G.mem_edgeSet.mpr hadj⟩, ⟨u, hu, rfl⟩,
        fun ⟨v, _, hv⟩ ↦ v.2 (by simp [hv])⟩]
  · rintro ⟨_, y, hxy, ⟨u, hu, rfl⟩, hy⟩; rw [Graph.ofSimpleGraph_isLink] at hxy
    have hadj : G.Adj u.1 y := G.mem_edgeSet.mp (hxy.1 ▸ hxy.2)
    have hy_mem : y ∈ ({i, j} : Set V) := by
      by_contra hnot
      exact hy ⟨⟨y, hnot⟩, C.mem_supp_of_adj_mem_supp hu
        (show (G.induce _).Adj u ⟨y, hnot⟩ from hadj), rfl⟩
    rcases hy_mem with rfl | rfl <;>
      [exact ⟨u, hu, Or.inl ⟨hadj.symm, hxy.1.trans Sym2.eq_swap⟩⟩;
       exact ⟨u, hu, Or.inr ⟨hadj.symm, hxy.1.trans Sym2.eq_swap⟩⟩]

theorem pairComponentCut_nonempty_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (i j : V) (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) :
    (pairComponentCut G i j C).Nonempty := by
  obtain ⟨u, hu⟩ := C.nonempty_supp; obtain ⟨p⟩ := hconn.preconnected u.1 i
  obtain ⟨e, _, he⟩ := p.toGraph.exists_mem_edges_mem_edgeCut (S := Subtype.val '' C.supp)
    ⟨u, hu, rfl⟩ (fun ⟨v, _, hv⟩ ↦ v.2 (by simp [hv]))
  rw [← pairComponentCut_eq_edgeCut] at he; exact ⟨e, he⟩

private lemma pairComponentCut_biUnion_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (i j : V) [Fintype (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent] :
    Set.PairwiseDisjoint
        (Finset.univ : Finset (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent)
        (pairComponentCut G i j) ∧
      Finset.univ.biUnion (pairComponentCut G i j) = incidentOtherLinks G i j := by
  have hend : ∀ {a₁ a₂ : V} {u₁ u₂ : ({i, j}ᶜ : Set V)},
      a₁ ∈ ({i, j} : Set V) → s(a₁, u₁.1) = s(a₂, u₂.1) → u₁ = u₂ := fun {_ _ _ u₂} ha₁ heq ↦ by
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Subtype.ext h2
    · exact absurd (h1 ▸ ha₁) u₂.2
  refine ⟨fun C₁ _ C₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦ ?_, Finset.ext fun e ↦ ?_⟩
  · obtain ⟨u₁, hu₁, ⟨_, he₁⟩ | ⟨_, he₁⟩⟩ := mem_pairComponentCut_iff.mp h1 <;>
      obtain ⟨u₂, hu₂, ⟨_, he₂⟩ | ⟨_, he₂⟩⟩ := mem_pairComponentCut_iff.mp h2 <;>
      exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₁
        (hend (by simp) (he₁.symm.trans he₂) ▸ hu₂))
  · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_pairComponentCut_iff,
      mem_incidentOtherLinks_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨_, u, _, ⟨hadj, rfl⟩ | ⟨hadj, rfl⟩⟩
      · exact ⟨G.mem_edgeSet.mpr hadj, fun h ↦ u.2 (by simp [(sym2LeftEmb i).injective h]),
          Or.inl (Sym2.mem_mk_left i u.1)⟩
      · exact ⟨G.mem_edgeSet.mpr hadj,
          fun h ↦ u.2 (by simp [(sym2LeftEmb j).injective (h.trans Sym2.eq_swap)]),
          Or.inr (Sym2.mem_mk_left j u.1)⟩
    · rintro ⟨heG, hne, hi | hj⟩
      · obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.mp hi; have hadj : G.Adj i x := G.mem_edgeSet.mp heG
        have hx : x ∈ ({i, j}ᶜ : Set V) := fun h ↦ by
          rcases h with rfl | rfl <;> [exact hadj.ne rfl; exact hne rfl]
        exact ⟨(G.induce _).connectedComponentMk ⟨x, hx⟩, ⟨x, hx⟩, rfl, Or.inl ⟨hadj, rfl⟩⟩
      · obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hj; have hadj : G.Adj j y := G.mem_edgeSet.mp heG
        have hy : y ∈ ({i, j}ᶜ : Set V) := fun h ↦ by
          rcases h with rfl | rfl <;> [exact hne Sym2.eq_swap; exact hadj.ne rfl]
        exact ⟨(G.induce _).connectedComponentMk ⟨y, hy⟩, ⟨y, hy⟩, rfl, Or.inr ⟨hadj, rfl⟩⟩

/-- Partition of `∑_{e ∈ 𝓛_{ij}} c_e ω_e` across `pairComponentCut G i j C`. -/
theorem sum_incidentOtherLinks_eq_sum_pairComponentCut [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) (i j : V) [Fintype (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent] :
    ∑ e ∈ incidentOtherLinks G i j, relativeResistanceSym2 (weightedResistorNetwork G w) e =
      ∑ C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent,
        ∑ e ∈ pairComponentCut G i j C,
          relativeResistanceSym2 (weightedResistorNetwork G w) e := by
  classical
  obtain ⟨hdisj, hunion⟩ := pairComponentCut_biUnion_eq G i j
  rw [← hunion, Finset.sum_biUnion hdisj]

theorem one_le_sum_pairComponentCut_relativeResistanceSym2 [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V}
    {C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent}
    (hne : (pairComponentCut G i j C).Nonempty) :
    1 ≤ ∑ e ∈ pairComponentCut G i j C, relativeResistanceSym2 (weightedResistorNetwork G w) e :=
  one_le_sum_edgeCut_relativeResistanceSym2 G hw (pairComponentCut_eq_edgeCut G i j C) hne

theorem sum_pairComponentCut_relativeResistanceSym2_eq_one_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V}
    {C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent}
    (hne : (pairComponentCut G i j C).Nonempty) :
    ∑ e ∈ pairComponentCut G i j C, relativeResistanceSym2 (weightedResistorNetwork G w) e = 1 ↔
      (pairComponentCut G i j C).card = 1 ∧
        (∀ F ∈ spanningForestFinset G, ((pairComponentCut G i j C : Set (Sym2 V)) ∩ F).ncard = 1) ∧
        ∃ e, pairComponentCut G i j C = {e} ∧ G.IsBridge e := by
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨a, b, hab, haS, hbS⟩ :=
    Graph.mem_edgeCut_iff.mp ((pairComponentCut_eq_edgeCut G i j C) ▸ (Finset.mem_coe.mpr he₀))
  have hsep : ¬ (G.deleteEdges (pairComponentCut G i j C : Set (Sym2 V))).Reachable a b := by
    rw [← SimpleGraph.reachable_ofSimpleGraph_iff, ← ofSimpleGraph_deleteEdges_eq,
      pairComponentCut_eq_edgeCut]
    exact (Graph.ofSimpleGraph G).not_reachable_deleteEdges_edgeCut haS hbS
  exact sum_cut_relativeResistanceSym2_eq_one_iff G hw (pairComponentCut_subset_edgeSet G i j C)
    ((Graph.ofSimpleGraph_adj_iff a b).mp ⟨e₀, hab⟩).reachable hsep

private lemma card_deleteEdges_singleton_of_connected [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {i j : V} (hadj : G.Adj i j) :
    (G.IsBridge s(i, j) → Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent = 2) ∧
      (¬ G.IsBridge s(i, j) → Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent = 1) := by
  have hcnt1 : (Graph.ofSimpleGraph G).componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr ((ofSimpleGraph_connected_iff G).mpr hconn)
  have hdel_cnt : Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent =
      ((Graph.ofSimpleGraph G).deleteEdges {s(i, j)}).componentCount := by
    rw [← Graph.componentCount_ofSimpleGraph, ← ofSimpleGraph_deleteEdges_eq]
  have hbr_iff : (Graph.ofSimpleGraph G).IsBridge s(i, j) ↔ G.IsBridge s(i, j) := by
    rw [Graph.isBridge_ofSimpleGraph_iff, and_iff_right (G.mem_edgeSet.mpr hadj)]
  exact ⟨fun hbr ↦ by rw [hdel_cnt, (hbr_iff.mpr hbr).componentCount_deleteEdges, hcnt1],
    fun hnbr ↦ by
      rw [hdel_cnt, Graph.componentCount_deleteEdges_of_not_isBridge (mt hbr_iff.mp hnbr), hcnt1]⟩

/-- On connected `(G, w)`, `β(G \ s(i, j)) - 1 ≤ c_{ij} ω_{ij}`, with equality iff `s(i, j)` is a
bridge. -/
theorem deleteEdge_componentCount_sub_one_le_relativeResistance [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {i j : V} (hadj : G.Adj i j) :
    ((Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent : ℝ) - 1 ≤
        relativeResistance (weightedResistorNetwork G w) i j) ∧
      (relativeResistance (weightedResistorNetwork G w) i j =
          (Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent : ℝ) - 1 ↔
        G.IsBridge s(i, j)) := by
  have hsup := weightedResistorNetwork_supportGraph G hw
  have hadjN : (weightedResistorNetwork G w).supportGraph.Adj i j := by rwa [hsup]
  obtain ⟨hbr2, hnbr1⟩ := card_deleteEdges_singleton_of_connected hconn hadj
  by_cases hbr : G.IsBridge s(i, j)
  · rw [hbr2 hbr, (relativeResistance_eq_one_iff_isBridge hadjN).mpr (by rwa [hsup])]
    exact ⟨by norm_num, iff_of_true (by norm_num) hbr⟩
  · have hpos := relativeResistance_pos_of_adj hadjN
    rw [hnbr1 hbr, Nat.cast_one, sub_self]; exact ⟨hpos.le, iff_of_false hpos.ne' hbr⟩

private lemma card_pairComponentCut_eq_one_of_forall_isBridge [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {i j : V} (hadj : G.Adj i j)
    (hi : ∀ x : V, G.Adj i x → G.IsBridge s(i, x))
    (hj : ∀ y : V, G.Adj j y → G.IsBridge s(j, y))
    (C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent) :
    (pairComponentCut G i j C).card = 1 := by
  classical
  obtain ⟨e₀, he₀⟩ := pairComponentCut_nonempty_of_connected hconn i j C
  refine Finset.card_eq_one.mpr ⟨e₀, Finset.ext fun e ↦ ?_⟩
  rw [Finset.mem_singleton]; refine ⟨fun he ↦ ?_, fun heq ↦ heq ▸ he₀⟩; by_contra hne
  obtain ⟨u₀, hu₀, h0_cases⟩ := mem_pairComponentCut_iff.mp he₀
  obtain ⟨u₁, hu₁, h1_cases⟩ := mem_pairComponentCut_iff.mp he
  have hr := C.reachable_of_mem_supp hu₀ hu₁
  have hdel_adj {a b : V} (f : Sym2 V) (hab : G.Adj a b) (hneq : s(a, b) ≠ f) :
      (G.deleteEdges {f}).Adj a b := by
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]; exact ⟨hab, hneq⟩
  have hne_ij {u : ({i, j}ᶜ : Set V)} {f : Sym2 V} (hu : u.1 ∈ f) : f ≠ s(i, j) := fun h ↦ by
    rcases Sym2.mem_iff.mp (h ▸ hu) with h1 | h1 <;> exact u.2 (by simp [h1])
  rcases h0_cases with ⟨hadj₀, rfl⟩ | ⟨hadj₀, rfl⟩ <;>
    rcases h1_cases with ⟨hadj₁, rfl⟩ | ⟨hadj₁, rfl⟩
  · exact SimpleGraph.isBridge_iff.mp (hi u₁.1 hadj₁)
      ((hdel_adj _ hadj₀ (Ne.symm hne)).reachable.trans
        (induce_reachable_deleteEdges hr (by simp) (Sym2.mem_mk_left i u₁.1)))
  · exact SimpleGraph.isBridge_iff.mp (hi j hadj)
      (((hdel_adj _ hadj₀ (hne_ij (Sym2.mem_mk_right i u₀.1))).reachable.trans
        (induce_reachable_deleteEdges hr (by simp) (Sym2.mem_mk_left i j))).trans
        (hdel_adj _ hadj₁.symm (hne_ij (Sym2.mem_mk_left u₁.1 j))).reachable)
  · exact SimpleGraph.isBridge_iff.mp (hi j hadj)
      ((((hdel_adj _ hadj₀ (hne_ij (Sym2.mem_mk_right j u₀.1))).reachable.trans
        (induce_reachable_deleteEdges hr (by simp) (Sym2.mem_mk_left i j))).trans
        (hdel_adj _ hadj₁.symm (hne_ij (Sym2.mem_mk_left u₁.1 i))).reachable).symm)
  · exact SimpleGraph.isBridge_iff.mp (hj u₁.1 hadj₁)
      ((hdel_adj _ hadj₀ (Ne.symm hne)).reachable.trans
        (induce_reachable_deleteEdges hr (by simp) (Sym2.mem_mk_left j u₁.1)))

/-- **Stronger link curvature bounds (connected form)**: on any finite connected weighted graph,
`(4 - d_i - d_j) / ω_{ij} ≤ κ_{ij} ≤ (6 - 2 β(G \ s(i, j)) - β(G \ {i, j})) / ω_{ij}`. -/
theorem linkCurvature_bounds_of_connected [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    let N := weightedResistorNetwork G w
    (4 - (G.degree i : ℝ) - (G.degree j : ℝ)) / N.effectiveResistance i j ≤ linkCurvature N i j ∧
      linkCurvature N i j ≤ (6 - 2 * (Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent : ℝ) -
        (Nat.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent : ℝ)) /
          N.effectiveResistance i j := by
  intro N; have hadjN : N.supportGraph.Adj i j := by rwa [weightedResistorNetwork_supportGraph G hw]
  refine ⟨by rw [← combDegree_weighted_eq G hw i, ← combDegree_weighted_eq G hw j]
             exact linkCurvature_ge_of_adj hadjN, ?_⟩
  classical
  let _ : Fintype (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  rw [weightedResistorNetwork_linkCurvature_eq_rewritten G hw hadj,
    sum_incidentOtherLinks_eq_sum_pairComponentCut G w i j,
    Nat.card_eq_fintype_card (α := (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent)]
  have hsum_ge : (Fintype.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent : ℝ) ≤
      ∑ C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent,
        ∑ e ∈ pairComponentCut G i j C, relativeResistanceSym2 N e := by
    simpa using Finset.sum_le_sum
      (s := (Finset.univ : Finset (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent)) fun C _ ↦
      one_le_sum_pairComponentCut_relativeResistanceSym2 G hw
        (pairComponentCut_nonempty_of_connected hconn i j C)
  have hedge_ge := (deleteEdge_componentCount_sub_one_le_relativeResistance G hconn hw hadj).1
  exact div_le_div_of_nonneg_right (by linarith) (effectiveResistance_pos_of_adj hadjN).le

/-- Coincidence of the stronger link curvature lower and upper bound numerators when all links
incident to `i` and `j` are bridges. -/
theorem linkCurvature_upper_bound_num_eq_of_connected [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {i j : V} (hadj : G.Adj i j)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)]
    (hi : ∀ x : V, G.Adj i x → G.IsBridge s(i, x))
    (hj : ∀ y : V, G.Adj j y → G.IsBridge s(j, y)) :
    (6 - 2 * (Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent : ℝ) -
      (Nat.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent : ℝ)) =
      4 - (G.degree i : ℝ) - (G.degree j : ℝ) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  have hdel2 := (card_deleteEdges_singleton_of_connected hconn hadj).1 (hi j hadj)
  obtain ⟨hdisj, hunion⟩ := pairComponentCut_biUnion_eq G i j
  have hcardL : (incidentOtherLinks G i j).card =
      Fintype.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent := by
    rw [← hunion, Finset.card_biUnion hdisj]
    simp [card_pairComponentCut_eq_one_of_forall_isBridge hconn hadj hi hj]
  have hdeg_sum : ((incidentOtherLinks G i j).card : ℝ) + 2 =
      (G.degree i : ℝ) + (G.degree j : ℝ) := by exact_mod_cast card_incidentOtherLinks_add_two hadj
  rw [hdel2, Nat.card_eq_fintype_card, ← hcardL]; push_cast; linarith

/-- **Stronger link curvature upper-bound equality (connected form)**: equality holds iff all
links incident to `i` and `j` are bridges. -/
theorem linkCurvature_eq_upper_bound_iff_of_connected [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e)
    {i j : V} (hadj : G.Adj i j) :
    let N := weightedResistorNetwork G w
    linkCurvature N i j = (6 - 2 * (Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent : ℝ) -
      (Nat.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent : ℝ)) / N.effectiveResistance i j ↔
      (∀ x : V, G.Adj i x → G.IsBridge s(i, x)) ∧
        (∀ y : V, G.Adj j y → G.IsBridge s(j, y)) := by
  classical
  intro N; have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  have hadjN : N.supportGraph.Adj i j := by rwa [hsup]
  let _ : Fintype (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent := Fintype.ofFinite _
  refine ⟨fun heq ↦ ?_, fun ⟨hi, hj⟩ ↦ ?_⟩
  · rw [weightedResistorNetwork_linkCurvature_eq_rewritten G hw hadj,
      div_left_inj₀ (effectiveResistance_pos_of_adj hadjN).ne',
      sum_incidentOtherLinks_eq_sum_pairComponentCut G w i j,
      Nat.card_eq_fintype_card (α := (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent)] at heq
    have hsum_ge : (Fintype.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent : ℝ) ≤
        ∑ C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent,
          ∑ e ∈ pairComponentCut G i j C, relativeResistanceSym2 N e := by
      simpa using Finset.sum_le_sum
        (s := (Finset.univ : Finset (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent)) fun C _ ↦
        one_le_sum_pairComponentCut_relativeResistanceSym2 G hw
          (pairComponentCut_nonempty_of_connected hconn i j C)
    obtain ⟨hedge_ge, hedge_eq_iff⟩ :=
      deleteEdge_componentCount_sub_one_le_relativeResistance G hconn hw hadj
    have hbr_ij : G.IsBridge s(i, j) := hedge_eq_iff.mp (by linarith)
    have hdiff0 : ∑ C : (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent,
        ((∑ e ∈ pairComponentCut G i j C, relativeResistanceSym2 N e) - 1) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    have hall1 := (Finset.sum_eq_zero_iff_of_nonneg fun C _ ↦ sub_nonneg.mpr
      (one_le_sum_pairComponentCut_relativeResistanceSym2 G hw
        (pairComponentCut_nonempty_of_connected hconn i j C))).mp hdiff0
    have hL_bridge : ∀ e ∈ incidentOtherLinks G i j, G.IsBridge e := fun e he ↦ by
      obtain ⟨_, hunion⟩ := pairComponentCut_biUnion_eq G i j
      rw [← hunion, Finset.mem_biUnion] at he; obtain ⟨C, _, heC⟩ := he
      obtain ⟨_, _, f, hf_eq, hf_br⟩ := (sum_pairComponentCut_relativeResistanceSym2_eq_one_iff
        G hw (pairComponentCut_nonempty_of_connected hconn i j C)).mp
          (by linarith [hall1 C (Finset.mem_univ C)])
      exact (Finset.mem_singleton.mp (hf_eq ▸ heC)) ▸ hf_br
    refine ⟨fun x hix ↦ if hxj : x = j then hxj ▸ hbr_ij else hL_bridge s(i, x)
        (mem_incidentOtherLinks_iff.mpr ⟨G.mem_edgeSet.mpr hix,
          fun h ↦ hxj ((sym2LeftEmb i).injective h), Or.inl (Sym2.mem_mk_left i x)⟩),
      fun y hjy ↦ if hyi : y = i then by rw [hyi, Sym2.eq_swap]; exact hbr_ij else
        hL_bridge s(j, y) (mem_incidentOtherLinks_iff.mpr ⟨G.mem_edgeSet.mpr hjy,
          fun h ↦ hyi ((sym2LeftEmb j).injective (h.trans Sym2.eq_swap)),
          Or.inr (Sym2.mem_mk_left j y)⟩)⟩
  · rw [linkCurvature_upper_bound_num_eq_of_connected G hconn hadj hi hj,
      ← combDegree_weighted_eq G hw i, ← combDegree_weighted_eq G hw j,
      linkCurvature_eq_lower_bound_iff hadjN]; simp_rw [hsup]; exact ⟨hi, hj⟩

/-- Number of connected components `β(G_i \ (i, j))` after removing edge `s(i, j)` from the
connected component `G_i` of `i`. -/
noncomputable def componentDeletedEdgeCount (G : SimpleGraph V) (i j : V) : ℕ :=
  Nat.card (((G.connectedComponentMk i).toSimpleGraph).deleteEdges
    {e : Sym2 (G.connectedComponentMk i).supp | e.map Subtype.val = s(i, j)}).ConnectedComponent

theorem componentDeletedEdgeCount_def (G : SimpleGraph V) (i j : V) :
    componentDeletedEdgeCount G i j =
      Nat.card (((G.connectedComponentMk i).toSimpleGraph).deleteEdges
        {e : Sym2 (G.connectedComponentMk i).supp |
          e.map Subtype.val = s(i, j)}).ConnectedComponent := by
  unfold componentDeletedEdgeCount; rfl

theorem componentDeletedEdgeCount_eq_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (i j : V) :
    componentDeletedEdgeCount G i j = Nat.card (G.deleteEdges {s(i, j)}).ConnectedComponent := by
  rw [componentDeletedEdgeCount_def]; let c := G.connectedComponentMk i
  have hmem : ∀ x : V, x ∈ c.supp := fun x ↦
    SimpleGraph.ConnectedComponent.sound (hconn.preconnected x i)
  refine Nat.card_congr (SimpleGraph.Iso.connectedComponentEquiv
    { toFun := Subtype.val, invFun := fun x ↦ ⟨x, hmem x⟩, left_inv := fun ⟨_, _⟩ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_rel_iff' := fun {_ _} ↦ by
        rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]; rfl })

/-- Number of connected components `β(G_i \ {i, j})` after removing vertices `i, j` from the
connected component `G_i` of `i`. -/
noncomputable def componentDeletedPairCount (G : SimpleGraph V) (i j : V) : ℕ :=
  Nat.card (((G.connectedComponentMk i).toSimpleGraph).induce
    {x : (G.connectedComponentMk i).supp | x.1 ≠ i ∧ x.1 ≠ j}).ConnectedComponent

theorem componentDeletedPairCount_def (G : SimpleGraph V) (i j : V) :
    componentDeletedPairCount G i j =
      Nat.card (((G.connectedComponentMk i).toSimpleGraph).induce
        {x : (G.connectedComponentMk i).supp | x.1 ≠ i ∧ x.1 ≠ j}).ConnectedComponent := by
  unfold componentDeletedPairCount; rfl

theorem componentDeletedPairCount_eq_of_connected {G : SimpleGraph V}
    (hconn : G.Connected) (i j : V) :
    componentDeletedPairCount G i j = Nat.card (G.induce ({i, j}ᶜ : Set V)).ConnectedComponent := by
  rw [componentDeletedPairCount_def]; let c := G.connectedComponentMk i
  have hmem : ∀ x : V, x ∈ c.supp := fun x ↦
    SimpleGraph.ConnectedComponent.sound (hconn.preconnected x i)
  refine Nat.card_congr (SimpleGraph.Iso.connectedComponentEquiv
    { toFun := fun u ↦ ⟨u.1.1, by simp [u.2.1, u.2.2]⟩,
      invFun := fun v ↦ ⟨⟨v.1, hmem v.1⟩, by
        have hv := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff,
          Set.mem_singleton_iff, not_or] at hv; exact hv⟩,
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl, map_rel_iff' := Iff.rfl })

private lemma componentDeletedEdge_and_Pair_eq_compl {G : SimpleGraph V} {i j : V}
    (hadj : G.Adj i j) :
    let c := G.connectedComponentMk i; let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
    let j₀ : c.supp := ⟨j, c.mem_supp_of_adj_mem_supp (self_mem_comp_supp G i) hadj⟩
    componentDeletedEdgeCount G i j =
        Nat.card (c.toSimpleGraph.deleteEdges {s(i₀, j₀)}).ConnectedComponent ∧
      componentDeletedPairCount G i j =
        Nat.card (c.toSimpleGraph.induce ({i₀, j₀}ᶜ : Set c.supp)).ConnectedComponent := by
  intro c i₀ j₀
  have hedge_set : {e : Sym2 c.supp | e.map Subtype.val = s(i, j)} = {s(i₀, j₀)} :=
    Set.ext fun e ↦ ⟨fun h ↦ Sym2.map.injective Subtype.val_injective h, fun h ↦ h ▸ rfl⟩
  have hpair_set : {x : c.supp | x.1 ≠ i ∧ x.1 ≠ j} = ({i₀, j₀}ᶜ : Set c.supp) := by
    ext x; simp [i₀, j₀, Subtype.ext_iff]
  rw [componentDeletedEdgeCount_def, componentDeletedPairCount_def]
  dsimp only [c] at hedge_set hpair_set ⊢; rw [hedge_set, hpair_set]; exact ⟨rfl, rfl⟩

/-- **Stronger link curvature bounds (general form)**: on any finite weighted graph `(G, w)`,
`(4 - d_i - d_j) / ω_{ij} ≤ κ_{ij} ≤ (6 - 2 β(G_i \ (i, j)) - β(G_i \ {i, j})) / ω_{ij}`. -/
theorem linkCurvature_stronger_bounds [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j)
    [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)] :
    let N := weightedResistorNetwork G w
    (4 - (G.degree i : ℝ) - (G.degree j : ℝ)) / N.effectiveResistance i j ≤ linkCurvature N i j ∧
      linkCurvature N i j ≤ (6 - 2 * (componentDeletedEdgeCount G i j : ℝ) -
        (componentDeletedPairCount G i j : ℝ)) / N.effectiveResistance i j := by
  intro N; let c := G.connectedComponentMk i; let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  let j₀ : c.supp := ⟨j, c.mem_supp_of_adj_mem_supp (self_mem_comp_supp G i) hadj⟩
  let _ : Fintype (c.toSimpleGraph.neighborSet i₀) := Fintype.ofFinite _
  let _ : Fintype (c.toSimpleGraph.neighborSet j₀) := Fintype.ofFinite _
  obtain ⟨hE_eq, hP_eq⟩ := componentDeletedEdge_and_Pair_eq_compl hadj
  have hb := linkCurvature_bounds_of_connected c.toSimpleGraph c.connected_toSimpleGraph
    (compWeights_pos hw c) (show c.toSimpleGraph.Adj i₀ j₀ from hadj)
  rwa [← degree_toSimpleGraph_eq c i₀, ← degree_toSimpleGraph_eq c j₀,
    effectiveResistance_comp_eq G hw c i₀ j₀, linkCurvature_comp_eq G hw c i₀ j₀, hE_eq, hP_eq]

/-- Coincidence of the stronger link curvature bound numerators in the general graph setting when
all links incident to `i` and `j` are bridges. -/
theorem linkCurvature_stronger_upper_bound_num_eq [Finite V] (G : SimpleGraph V)
    {i j : V} (hadj : G.Adj i j) [Fintype (G.neighborSet i)] [Fintype (G.neighborSet j)]
    (hi : ∀ x : V, G.Adj i x → G.IsBridge s(i, x))
    (hj : ∀ y : V, G.Adj j y → G.IsBridge s(j, y)) :
    (6 - 2 * (componentDeletedEdgeCount G i j : ℝ) - (componentDeletedPairCount G i j : ℝ)) =
      4 - (G.degree i : ℝ) - (G.degree j : ℝ) := by
  let c := G.connectedComponentMk i; let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  let j₀ : c.supp := ⟨j, c.mem_supp_of_adj_mem_supp (self_mem_comp_supp G i) hadj⟩
  let _ : Fintype (c.toSimpleGraph.neighborSet i₀) := Fintype.ofFinite _
  let _ : Fintype (c.toSimpleGraph.neighborSet j₀) := Fintype.ofFinite _
  obtain ⟨hE_eq, hP_eq⟩ := componentDeletedEdge_and_Pair_eq_compl hadj
  rw [hE_eq, hP_eq, ← degree_toSimpleGraph_eq c i₀, ← degree_toSimpleGraph_eq c j₀]
  exact linkCurvature_upper_bound_num_eq_of_connected c.toSimpleGraph c.connected_toSimpleGraph
    (show c.toSimpleGraph.Adj i₀ j₀ from hadj) ((forall_adj_isBridge_toSimpleGraph_iff c i₀).mpr hi)
    ((forall_adj_isBridge_toSimpleGraph_iff c j₀).mpr hj)

/-- **Stronger link curvature upper-bound equality (general form)**: equality holds iff all links
incident to `i` and `j` are cut links (bridges) of `G`. -/
theorem linkCurvature_eq_stronger_upper_bound_iff [Fintype V] (G : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ G.edgeSet, 0 < w e) {i j : V} (hadj : G.Adj i j) :
    let N := weightedResistorNetwork G w
    linkCurvature N i j = (6 - 2 * (componentDeletedEdgeCount G i j : ℝ) -
      (componentDeletedPairCount G i j : ℝ)) / N.effectiveResistance i j ↔
      (∀ x : V, G.Adj i x → G.IsBridge s(i, x)) ∧
        (∀ y : V, G.Adj j y → G.IsBridge s(j, y)) := by
  intro N; let c := G.connectedComponentMk i; let _ : Fintype c.supp := Fintype.ofFinite c.supp
  let i₀ : c.supp := ⟨i, self_mem_comp_supp G i⟩
  let j₀ : c.supp := ⟨j, c.mem_supp_of_adj_mem_supp (self_mem_comp_supp G i) hadj⟩
  obtain ⟨hE_eq, hP_eq⟩ := componentDeletedEdge_and_Pair_eq_compl hadj
  rw [show N = weightedResistorNetwork G w from rfl,
    effectiveResistance_comp_eq G hw c i₀ j₀, linkCurvature_comp_eq G hw c i₀ j₀, hE_eq, hP_eq]
  exact (linkCurvature_eq_upper_bound_iff_of_connected c.toSimpleGraph
    c.connected_toSimpleGraph (compWeights_pos hw c)
      (show c.toSimpleGraph.Adj i₀ j₀ from hadj)).trans
    (and_congr (forall_adj_isBridge_toSimpleGraph_iff c i₀)
      (forall_adj_isBridge_toSimpleGraph_iff c j₀))

end Property6

/-! ### 7. Intended-Domain Non-Vacuity Witnesses (`Fin 4`) -/

section Witnesses

private lemma effRes_fin4 (N : ResistorNetwork (Fin 4)) (s t : Fin 4) (φ : Fin 4 → ℝ)
    (h : ∀ x : Fin 4, ∑ y : Fin 4, N.conductance x y * (φ x - φ y) = unitDemand s t x) :
    N.effectiveResistance s t = φ s - φ t :=
  N.effectiveResistance_eq_of_isUnitPotential fun x ↦ by rw [N.netCurrent_apply]; exact h x

private lemma degree_fin4_eq {G : SimpleGraph (Fin 4)} {i : Fin 4} [Fintype (G.neighborSet i)]
    (s : Finset (Fin 4)) {n : ℕ} (hn : s.card = n) (hs : ∀ x : Fin 4, G.Adj i x ↔ x ∈ s) :
    G.degree i = n := by
  classical rw [← G.card_neighborFinset_eq_degree,
    show G.neighborFinset i = s from Finset.ext fun x ↦ (G.mem_neighborFinset i x).trans (hs x), hn]

private lemma isTree_fin4_of_edges {G : SimpleGraph (Fin 4)} (hconn : G.Connected)
    (s : Finset (Sym2 (Fin 4))) (hcard : s.card + 1 = 4)
    (hs : ∀ a b : Fin 4, G.Adj a b ↔ s(a, b) ∈ s) : G.IsTree := by
  classical
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, G.card_edgeSet, Nat.card_eq_fintype_card, Fintype.card_fin,
    show G.edgeFinset = s from Finset.ext fun e ↦ Sym2.ind (fun a b ↦ by
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hs a b) e]; exact hcard

private def starGraphFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}

private def pawGraphFin4 : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(2, 3)}

/-- **`SimpleGraph.pathGraph 4` witness**: internal vertices `1, 2` are cut vertices of degree `2`
with `p_1 = p_2 = 0`, leaves `0, 3` have `p = 1 / 2`, and Fiedler's path-graph branch holds. -/
theorem exists_pathGraph4_cutVertex_witness :
    let G := SimpleGraph.pathGraph 4; let N := weightedResistorNetwork G (fun _ ↦ 1)
    G.Connected ∧ G.IsCutVertex 1 ∧ G.IsCutVertex 2 ∧ ¬ G.IsCutVertex 0 ∧ ¬ G.IsCutVertex 3 ∧
      nodeCurvature N 0 = 1 / 2 ∧ nodeCurvature N 1 = 0 ∧ nodeCurvature N 2 = 0 ∧
      nodeCurvature N 3 = 1 / 2 ∧ (∀ x : Fin 4, 0 ≤ nodeCurvature N x) ∧
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card (Fin 4))) := by
  classical
  intro G N; have hw : ∀ e ∈ G.edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have h01 : G.Adj 0 1 := by simp [G, SimpleGraph.pathGraph_adj]
  have h12 : G.Adj 1 2 := by simp [G, SimpleGraph.pathGraph_adj]
  have h23 : G.Adj 2 3 := by simp [G, SimpleGraph.pathGraph_adj]
  have hconn : G.Connected := ⟨fun u v ↦ by
    have hr0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x <;> [exact .rfl; exact h01.reachable; exact h01.reachable.trans h12.reachable;
        exact (h01.reachable.trans h12.reachable).trans h23.reachable]
    exact (hr0 u).symm.trans (hr0 v)⟩
  have hTree : G.IsTree := isTree_fin4_of_edges hconn {s(0, 1), s(1, 2), s(2, 3)} (by decide)
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [G, SimpleGraph.pathGraph_adj]
  have hbr : ∀ x y : Fin 4, G.Adj x y → G.IsBridge s(x, y) := fun _ _ hxy ↦
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hxy
  have hd0 : G.degree 0 = 1 := degree_fin4_eq {1} rfl fun x ↦ by
    fin_cases x <;> simp [G, SimpleGraph.pathGraph_adj]
  have hd1 : G.degree 1 = 2 := degree_fin4_eq {0, 2} (by decide) fun x ↦ by
    fin_cases x <;> simp [G, SimpleGraph.pathGraph_adj]
  have hd2 : G.degree 2 = 2 := degree_fin4_eq {1, 3} (by decide) fun x ↦ by
    fin_cases x <;> simp [G, SimpleGraph.pathGraph_adj]
  have hd3 : G.degree 3 = 1 := degree_fin4_eq {2} rfl fun x ↦ by
    fin_cases x <;> simp [G, SimpleGraph.pathGraph_adj]
  have hp_eq (i : Fin 4) : nodeCurvature N i = 1 - (G.degree i : ℝ) / 2 :=
    (weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw i).mpr (hbr i)
  have hp0 : nodeCurvature N 0 = 1 / 2 := by rw [hp_eq 0, hd0]; norm_num
  have hp1 : nodeCurvature N 1 = 0 := by rw [hp_eq 1, hd1]; norm_num
  have hp2 : nodeCurvature N 2 = 0 := by rw [hp_eq 2, hd2]; norm_num
  have hp3 : nodeCurvature N 3 = 1 / 2 := by rw [hp_eq 3, hd3]; norm_num
  refine ⟨hconn, isCutVertex_of_isBridge_of_adj_ne h01 (hbr 0 1 h01) h12 (by decide),
    isCutVertex_of_isBridge_of_adj_ne h12 (hbr 1 2 h12) h23 (by decide),
    fun hc ↦ by have := two_le_degree_of_isCutVertex hc; omega,
    fun hc ↦ by have := two_le_degree_of_isCutVertex hc; omega,
    hp0, hp1, hp2, hp3, fun x ↦ ?_, ⟨SimpleGraph.Iso.refl⟩⟩
  fin_cases x <;> dsimp <;> linarith [hp0, hp1, hp2, hp3]

/-- **Star graph `K_{1, 3}` on `Fin 4` witness**: center `0` is a cut vertex of degree `3 > 2`
with `p_0 = -1 / 2 < 0`, achieving equality in the stronger node and link curvature bounds and
witnessing Fiedler's negative-curvature branch (`¬ Nonempty (G ≃g pathGraph 4)`). -/
theorem exists_starGraph_fin4_cutVertex_witness :
    ∃ G : SimpleGraph (Fin 4),
      let N := weightedResistorNetwork G (fun _ ↦ 1)
      G.Connected ∧ G.IsCutVertex 0 ∧ componentDeletedVertexCount G 0 = 3 ∧
      nodeCurvature N 0 = -1 / 2 ∧ linkCurvature N 0 1 = 0 ∧
      componentDeletedEdgeCount G 0 1 = 2 ∧ componentDeletedPairCount G 0 1 = 2 ∧
      ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card (Fin 4))) ∧
      (∃ x : Fin 4, nodeCurvature N x < 0) := by
  classical
  refine ⟨starGraphFin4, ?_⟩; intro N; let G := starGraphFin4
  have hw : ∀ e ∈ G.edgeSet, (0 : ℝ) < 1 := fun _ _ ↦ one_pos
  have h01 : G.Adj 0 1 := by simp [G, starGraphFin4]
  have h02 : G.Adj 0 2 := by simp [G, starGraphFin4]
  have h03 : G.Adj 0 3 := by simp [G, starGraphFin4]
  have hconn : G.Connected := ⟨fun u v ↦ by
    have hr0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x <;> [exact .rfl; exact h01.reachable; exact h02.reachable; exact h03.reachable]
    exact (hr0 u).symm.trans (hr0 v)⟩
  have hTree : G.IsTree := isTree_fin4_of_edges hconn {s(0, 1), s(0, 2), s(0, 3)} (by decide)
    fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [G, starGraphFin4]
  have hbr : ∀ x y : Fin 4, G.Adj x y → G.IsBridge s(x, y) := fun _ _ hxy ↦
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hxy
  have hd0 : G.degree 0 = 3 := degree_fin4_eq {1, 2, 3} (by decide) fun x ↦ by
    fin_cases x <;> simp [G, starGraphFin4]
  have hd1 : G.degree 1 = 1 := degree_fin4_eq {0} rfl fun x ↦ by
    fin_cases x <;> simp [G, starGraphFin4]
  have hcomp0 : componentDeletedVertexCount G 0 = 3 := by
    rw [(componentDeletedVertexCount_eq_degree_iff_forall_isBridge G 0).mpr (hbr 0), hd0]
  have hp0 : nodeCurvature N 0 = -1 / 2 := by
    change nodeCurvature (weightedResistorNetwork G (fun _ ↦ 1)) 0 = -1 / 2
    rw [(weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw 0).mpr (hbr 0), hd0]
    norm_num
  have hp1 : nodeCurvature N 1 = 1 / 2 := by
    change nodeCurvature (weightedResistorNetwork G (fun _ ↦ 1)) 1 = 1 / 2
    rw [(weightedResistorNetwork_nodeCurvature_eq_one_sub_half_degree_iff G hw 1).mpr (hbr 1), hd1]
    norm_num
  have hk01 : linkCurvature N 0 1 = 0 := by
    rw [linkCurvature_eq_of_adj (by rwa [weightedResistorNetwork_supportGraph G hw]), hp0, hp1]
    norm_num
  have hdelE : componentDeletedEdgeCount G 0 1 = 2 := by
    rw [componentDeletedEdgeCount_eq_of_connected hconn 0 1]
    exact (card_deleteEdges_singleton_of_connected hconn h01).1 (hbr 0 1 h01)
  have hdelP : componentDeletedPairCount G 0 1 = 2 := by
    have hnum := linkCurvature_stronger_upper_bound_num_eq G h01 (hbr 0) (hbr 1)
    rw [hdelE, hd0, hd1] at hnum; push_cast at hnum
    exact_mod_cast (show (componentDeletedPairCount G 0 1 : ℝ) = 2 by linarith)
  have hnot_path : ¬ Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card (Fin 4))) := fun ⟨iso⟩ ↦ by
    have ha1 := (iso.adj_iff_of_pathGraph 0 1).mp h01
    have ha2 := (iso.adj_iff_of_pathGraph 0 2).mp h02
    have ha3 := (iso.adj_iff_of_pathGraph 0 3).mp h03
    have hn12 : (iso 1 : ℕ) ≠ (iso 2 : ℕ) := Fin.val_injective.ne (iso.injective.ne (by decide))
    have hn13 : (iso 1 : ℕ) ≠ (iso 3 : ℕ) := Fin.val_injective.ne (iso.injective.ne (by decide))
    have hn23 : (iso 2 : ℕ) ≠ (iso 3 : ℕ) := Fin.val_injective.ne (iso.injective.ne (by decide))
    omega
  exact ⟨hconn, (isCutVertex_iff_two_le_componentDeletedVertexCount G 0).mpr (by omega),
    hcomp0, hp0, hk01, hdelE, hdelP, hnot_path, ⟨0, by linarith⟩⟩

/-- **Paw graph (triangle + bridge) on `Fin 4` witness**: vertex `2` is a cut vertex with
`d_2 = 3` and `β(G \ {2}) = 2`, exhibiting strict two-sided gaps `-1/2 < p_2 = -1/6 < 0` for
node curvature and `0 < κ_{23} = 2 < 3 < 6` for link curvature. -/
theorem exists_pawGraph_fin4_strict_bounds_witness :
    ∃ (G : SimpleGraph (Fin 4)) (w : Sym2 (Fin 4) → ℝ), (∀ e ∈ G.edgeSet, 0 < w e) ∧
      let N := weightedResistorNetwork G w
      G.Connected ∧ G.Adj 2 3 ∧ G.IsCutVertex 2 ∧ componentDeletedVertexCount G 2 = 2 ∧
      1 - (combDegree N 2 : ℝ) / 2 < nodeCurvature N 2 ∧
      nodeCurvature N 2 < 1 - (componentDeletedVertexCount G 2 : ℝ) / 2 ∧
      nodeCurvature N 2 = -1 / 6 ∧
      (4 - (combDegree N 2 : ℝ) - (combDegree N 3 : ℝ)) / N.effectiveResistance 2 3 <
        linkCurvature N 2 3 ∧
      linkCurvature N 2 3 < (6 - 2 * (componentDeletedEdgeCount G 2 3 : ℝ) -
        (componentDeletedPairCount G 2 3 : ℝ)) / N.effectiveResistance 2 3 ∧
      (6 - 2 * (componentDeletedEdgeCount G 2 3 : ℝ) -
        (componentDeletedPairCount G 2 3 : ℝ)) / N.effectiveResistance 2 3 <
        2 / N.effectiveResistance 2 3 := by
  classical
  let G := pawGraphFin4; let w : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s(2, 3) then 3 else 2
  have hw : ∀ e ∈ G.edgeSet, 0 < w e := fun _ _ ↦ by dsimp only [w]; split_ifs <;> norm_num
  refine ⟨G, w, hw, ?_⟩; intro N
  have hsup : N.supportGraph = G := weightedResistorNetwork_supportGraph G hw
  have h02 : G.Adj 0 2 := by simp [G, pawGraphFin4]
  have h12 : G.Adj 1 2 := by simp [G, pawGraphFin4]
  have h23 : G.Adj 2 3 := by simp [G, pawGraphFin4]
  have hconn : G.Connected := ⟨fun u v ↦ by
    have hr2 : ∀ x : Fin 4, G.Reachable 2 x := fun x ↦ by
      fin_cases x <;> [exact h02.symm.reachable; exact h12.symm.reachable; exact .rfl;
        exact h23.reachable]
    exact (hr2 u).symm.trans (hr2 v)⟩
  have hR02 : N.effectiveResistance 0 2 = 1 / 3 := by
    rw [effRes_fin4 N 0 2 (fun | 0 => 1 / 3 | 1 => 1 / 6 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]
      fin_cases x <;> simp [N, G, pawGraphFin4, w] <;> norm_num]; norm_num
  have hR12 : N.effectiveResistance 1 2 = 1 / 3 := by
    rw [effRes_fin4 N 1 2 (fun | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 0 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]
      fin_cases x <;> simp [N, G, pawGraphFin4, w] <;> norm_num]; norm_num
  have hR23 : N.effectiveResistance 2 3 = 1 / 3 := by
    rw [effRes_fin4 N 2 3 (fun | 0 => 1 / 3 | 1 => 1 / 3 | 2 => 1 / 3 | 3 => 0) fun x ↦ by
      rw [Fin.sum_univ_four, unitDemand_def]; fin_cases x <;> simp [N, G, pawGraphFin4, w]]
    norm_num
  have hrel20 : relativeResistance N 2 0 = 2 / 3 := by
    rw [relativeResistance_symm, relativeResistance_def, hR02,
      weightedResistorNetwork_conductance_of_adj h02 (by simp [w])]; simp [w]; norm_num
  have hrel21 : relativeResistance N 2 1 = 2 / 3 := by
    rw [relativeResistance_symm, relativeResistance_def, hR12,
      weightedResistorNetwork_conductance_of_adj h12 (by simp [w])]; simp [w]; norm_num
  have hrel23 : relativeResistance N 2 3 = 1 := by
    rw [relativeResistance_def, hR23, weightedResistorNetwork_conductance_of_adj h23 (by simp [w])]
    simp [w]
  have hbr23 : G.IsBridge s(2, 3) := hsup ▸
    (relativeResistance_eq_one_iff_isBridge (hsup.symm ▸ h23)).mp hrel23
  have hcut2 : G.IsCutVertex 2 := isCutVertex_of_isBridge_of_adj_ne h23.symm
    (Sym2.eq_swap ▸ hbr23) h02.symm (by decide)
  have hp2 : nodeCurvature N 2 = -1 / 6 := by
    rw [nodeCurvature_def, Fin.sum_univ_four, hrel20, hrel21, relativeResistance_self N, hrel23]
    norm_num
  have hp3 : nodeCurvature N 3 = 1 / 2 := by
    rw [nodeCurvature_def, Fin.sum_univ_four,
      relativeResistance_eq_zero_of_not_adj (by rw [hsup]; simp [G, pawGraphFin4]),
      relativeResistance_eq_zero_of_not_adj (by rw [hsup]; simp [G, pawGraphFin4]),
      relativeResistance_symm N 3 2, hrel23, relativeResistance_self N]; norm_num
  have hk23 : linkCurvature N 2 3 = 2 := by
    rw [linkCurvature_eq_of_adj (hsup.symm ▸ h23), hp2, hp3, hR23]; norm_num
  have hcomp2 : componentDeletedVertexCount G 2 = 2 := by
    have hge2 := (isCutVertex_iff_two_le_componentDeletedVertexCount G 2).mp hcut2
    have hub : nodeCurvature N 2 ≤ 1 - (componentDeletedVertexCount G 2 : ℝ) / 2 :=
      (nodeCurvature_stronger_bounds G hw 2).2
    have hlt3 : componentDeletedVertexCount G 2 < 3 := by
      exact_mod_cast (show (componentDeletedVertexCount G 2 : ℝ) < 3 by linarith [hp2, hub])
    omega
  have hcd2 : combDegree N 2 = 3 := (combDegree_weighted_eq G hw 2).trans
    (degree_fin4_eq {0, 1, 3} (by decide) fun x ↦ by fin_cases x <;> simp [G, pawGraphFin4])
  have hcd3 : combDegree N 3 = 1 := (combDegree_weighted_eq G hw 3).trans
    (degree_fin4_eq {2} rfl fun x ↦ by fin_cases x <;> simp [G, pawGraphFin4])
  have hdelE : componentDeletedEdgeCount G 2 3 = 2 :=
    (componentDeletedEdgeCount_eq_of_connected hconn 2 3).trans
      ((card_deleteEdges_singleton_of_connected hconn h23).1 hbr23)
  have hdelP : componentDeletedPairCount G 2 3 = 1 := by
    have hge1 : 1 ≤ componentDeletedPairCount G 2 3 := by
      rw [componentDeletedPairCount_eq_of_connected hconn 2 3, Nat.card_eq_fintype_card]
      exact @Fintype.card_pos (G.induce ({2, 3}ᶜ : Set (Fin 4))).ConnectedComponent _
        ⟨(G.induce ({2, 3}ᶜ : Set (Fin 4))).connectedComponentMk ⟨0, by decide⟩⟩
    have hub : linkCurvature N 2 3 ≤ (6 - 2 * (componentDeletedEdgeCount G 2 3 : ℝ) -
        (componentDeletedPairCount G 2 3 : ℝ)) / N.effectiveResistance 2 3 :=
      (linkCurvature_stronger_bounds G hw h23).2
    rw [hk23, hdelE, hR23] at hub; norm_num at hub
    have hlt2 : componentDeletedPairCount G 2 3 < 2 := by
      exact_mod_cast (show (componentDeletedPairCount G 2 3 : ℝ) < 2 by linarith)
    omega
  exact ⟨hconn, h23, hcut2, hcomp2, by rw [hcd2, hp2]; norm_num, by rw [hcomp2, hp2]; norm_num,
    hp2, by rw [hcd2, hcd3, hR23, hk23]; norm_num, by rw [hdelE, hdelP, hR23, hk23]; norm_num,
    by rw [hdelE, hdelP, hR23]; norm_num⟩

end Witnesses

attribute [nolint defsWithUnderscore]
  incidentOtherLinks componentDeletedVertexCount componentDeletedEdgeCount
  componentDeletedPairCount pairComponentCut

end Papers.arxiv_2201_06385

end
