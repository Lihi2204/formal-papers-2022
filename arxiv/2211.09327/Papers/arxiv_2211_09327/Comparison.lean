module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Ikhlaq, S. Hayat, H. M. A. Siddiqui,
   "Unique identification and domination of edges in a graph: The vertex-edge dominant edge
   metric dimension", arXiv:2211.09327 (v1), https://arxiv.org/abs/2211.09327. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09327.Defs

import Mathlib.Tactic.FinCases

/-!
# Comparison Between Dominant Metric Dimension and VE-Dominant Edge Metric Dimension

This module formalizes Section 6 (`\label{sec6}`) of `arXiv:2211.09327v1` under standard Lean
axioms, comparing $\gamma_{md}(G)$ (`domMetricDim`) and $\gamma_{emd}(G)$ (`veDomEdgeMetricDim`):

- **Connected bipartite inequality and trees**: on any connected bipartite graph $G$, every
  dominant resolving set is a ve-dominant edge resolving set
  (`isVEDomEdgeGenerator_of_isDomMetricGenerator_of_isBipartite`), so $\gamma_{emd}(G) \le
  \gamma_{md}(G)$ (`veDomEdgeMetricDim_le_domMetricDim_of_isBipartite`), ruling out
  $\gamma_{md}(G) < \gamma_{emd}(G)$ (`not_exists_connected_isBipartite_domMetricDim_lt`) and
  yielding $\gamma_{emd}(T) \le \gamma_{md}(T)$ on trees
  (`veDomEdgeMetricDim_le_domMetricDim_of_isTree`).
- **General-graph three-way incomparability** (`general_connected_comparison_incomparable`):
  $\gamma_{emd}(S_{1,3}) = 2 < 3 = \gamma_{md}(S_{1,3})$ (`starGraph (0 : Fin 4)`),
  $\gamma_{emd}(K_3) = 2 = \gamma_{md}(K_3)$ (`completeGraph (Fin 3)`), and
  $\gamma_{md}(W_{1,6}) = 3 < 5 = \gamma_{emd}(W_{1,6})$ (`wheelGraph 6`).
- **Non-tree bipartite benchmark graphs and classification**: `fig2Graph` ($\Gamma$, 10 vertices:
  $\beta = 4$, $\beta_e = 3$, $\gamma = 2$, $\gamma_{emd} = 3 < 4 = \gamma_{md}$), `fig3Graph`
  ($\Omega$, 17 vertices: $\beta = \beta_e = \gamma = 5$, $\gamma_{md} = \gamma_{emd} = 6$),
  `fig4Graph` ($\Pi \cong K_{4,2}$: $\beta = \beta_e = \gamma_{md} = \gamma_{emd} = 4$), and
  `nonTree_bipartite_comparison_regimes`.

## Main declarations

- `isVEDomEdgeGenerator_of_isDomMetricGenerator_of_isBipartite`,
  `veDomEdgeMetricDim_le_domMetricDim_of_isBipartite`,
  `not_exists_connected_isBipartite_domMetricDim_lt`,
  `veDomEdgeMetricDim_le_domMetricDim_of_isTree`.
- `domMetricDim_starGraph_fin_four`, `veDomEdgeMetricDim_starGraph_fin_four`,
  `domMetricDim_completeGraph_fin_three`, `veDomEdgeMetricDim_completeGraph_fin_three`,
  `domMetricDim_wheelGraph_six`, `veDomEdgeMetricDim_wheelGraph_six`,
  `general_connected_comparison_incomparable`.
- `fig2Graph`, `metricDim_fig2Graph`, `edgeMetricDim_fig2Graph`, `veDomEdgeMetricDim_fig2Graph`,
  `domMetricDim_fig2Graph`, `veDomEdgeMetricDim_lt_domMetricDim_fig2Graph`.
- `fig3Graph`, `not_domMetricDim_lt_veDomEdgeMetricDim_fig3Graph`, `metricDim_fig3Graph`,
  `edgeMetricDim_fig3Graph`, `domMetricDim_fig3Graph`, `veDomEdgeMetricDim_fig3Graph`,
  `dominationNumber_fig3Graph`.
- `fig4Graph`, `fig4GraphIsoCompleteBipartite`, `domMetricDim_fig4Graph`,
  `veDomEdgeMetricDim_fig4Graph`, `nonTree_bipartite_comparison_regimes`.

## Source correspondence

- Section 6 (`\label{sec6}`, `\label{tab:COM}`): `general_connected_comparison_incomparable` and
  component star, complete, and wheel witnesses.
- Section 6.1 (`\label{treescomparison}`): `veDomEdgeMetricDim_le_domMetricDim_of_isBipartite`,
  `veDomEdgeMetricDim_le_domMetricDim_of_isTree`,
  `not_exists_connected_isBipartite_domMetricDim_lt`.
- Section 6.1 (`\label{remark01}`, `\label{remark02}`, `\label{remark03}`): `fig2Graph`,
  `fig3Graph`, `fig4Graph`, and `nonTree_bipartite_comparison_regimes`.

## Formalization notes

1. In Section 6.1 (`\label{remark01}`), $\Gamma$ (`fig2Graph`) has $\gamma_{md}(\Gamma) = 4$ via
   $\{b, f, g, h\}$ (`{1, 5, 6, 7}`) rather than $5$ (`domMetricDim_fig2Graph`); since
   $\gamma_{emd}(\Gamma) = 3$, $\gamma_{emd}(\Gamma) < \gamma_{md}(\Gamma)$ still holds.
2. In Section 6.1 (`\label{remark02}`), no finite connected bipartite graph satisfies
   $\gamma_{md} < \gamma_{emd}$ (`veDomEdgeMetricDim_le_domMetricDim_of_isBipartite`). On $\Omega$
   (`fig3Graph`), allowing rim vertices $b_k$ yields $\beta_e(\Omega) = 5$ (`{3, 9, 10, 13, 14}`),
   $\gamma_{emd}(\Omega) = 6 = \gamma_{md}(\Omega)$ (`{3, 7, 9, 10, 13, 14}`), and
   $\gamma(\Omega) = 5$ (`{0, 2, 4, 6, 8}`), so only $\gamma_{emd} < \gamma_{md}$ and
   $\gamma_{emd} = \gamma_{md}$ occur on connected non-tree bipartite graphs.
-/

@[expose] public section

namespace Papers.arxiv_2211_09327

open SimpleGraph

/-! ### 1. Connected Bipartite Inequality and Comparison on Trees -/

section BipartiteAndTrees

variable {V : Type*}

/-- On any connected bipartite simple graph `G`, every dominant resolving set is also a
vertex-edge dominant edge resolving set. -/
theorem isVEDomEdgeGenerator_of_isDomMetricGenerator_of_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) {S : Set V} (hS : IsDomMetricGenerator G S) :
    IsVEDomEdgeGenerator G S :=
  ⟨IsIsolatingSet.of_isDominatingSet hS.1, hconn.isEdgeMetricGenerator_of_isBipartite hbip hS.2⟩

/-- On any finite connected bipartite simple graph `G`, $\gamma_{emd}(G) \le \gamma_{md}(G)$. -/
theorem veDomEdgeMetricDim_le_domMetricDim_of_isBipartite [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hbip : G.IsBipartite) :
    veDomEdgeMetricDim G ≤ domMetricDim G := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim G
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator
    (isVEDomEdgeGenerator_of_isDomMetricGenerator_of_isBipartite hconn hbip hS)).trans_eq hcard

/-- No finite connected bipartite simple graph satisfies $\gamma_{md}(G) < \gamma_{emd}(G)$. -/
theorem not_exists_connected_isBipartite_domMetricDim_lt :
    ¬ ∃ (W : Type*) (_ : Fintype W) (G : SimpleGraph W),
      G.Connected ∧ G.IsBipartite ∧ domMetricDim G < veDomEdgeMetricDim G := by
  rintro ⟨_, _, _, hconn, hbip, hlt⟩
  exact (veDomEdgeMetricDim_le_domMetricDim_of_isBipartite hconn hbip).not_gt hlt

/-- Every finite tree `G` satisfies $\gamma_{emd}(G) \le \gamma_{md}(G)$. -/
theorem veDomEdgeMetricDim_le_domMetricDim_of_isTree [Finite V] {G : SimpleGraph V}
    (hT : G.IsTree) : veDomEdgeMetricDim G ≤ domMetricDim G :=
  veDomEdgeMetricDim_le_domMetricDim_of_isBipartite hT.connected hT.isBipartite

end BipartiteAndTrees

/-! ### 2. Private Finite-Graph Evaluation and Subset-Exclusion Helpers -/

section PrivateEvalHelpers

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

private lemma not_mono_of_card_lt {V : Type*} [Fintype V] {P : Set V → Prop}
    (hmono : ∀ ⦃A B : Set V⦄, A ⊆ B → P A → P B) {l : ℕ} (hl : l ≤ Fintype.card V)
    (hno : ¬ ∃ S : Finset V, S.card = l ∧ P (S : Set V))
    {K : Finset V} (hK : K.card < l) : ¬ P (K : Set V) := by
  classical
  intro hP
  obtain ⟨S, hKS, _, hScard⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ K) hK.le
    (by simpa using hl)
  exact hno ⟨S, hScard, hmono (Finset.coe_subset.mpr hKS) hP⟩

private lemma not_isTree_of_two_common_neighbors {V : Type*} {G : SimpleGraph V}
    {u v w₁ w₂ : V} (hne_uv : u ≠ v) (hne_w : w₁ ≠ w₂)
    (h1u : G.Adj u w₁) (h1v : G.Adj w₁ v) (h2u : G.Adj u w₂) (h2v : G.Adj w₂ v) :
    ¬ G.IsTree := fun hT ↦ by
  let p₁ : G.Walk u v := Walk.cons h1u (Walk.cons h1v Walk.nil)
  let p₂ : G.Walk u v := Walk.cons h2u (Walk.cons h2v Walk.nil)
  have hp₁ : p₁.IsPath := by simp [p₁, hne_uv, h1u.ne, h1v.ne]
  have hp₂ : p₂.IsPath := by simp [p₂, hne_uv, h2u.ne, h2v.ne]
  have heq := congrArg (fun q : G.Path u v ↦ q.1.snd)
    ((hT.isAcyclic.subsingleton_path u v).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
  exact hne_w heq

private def validDistSpec {V : Type*} [DecidableEq V] (verts : List V)
    (dirEdges : List (V × V)) (d : V → V → ℕ) : Bool :=
  (verts.all fun u ↦ verts.all fun v ↦ decide (d u v = 0 ↔ u = v)) &&
    (verts.all fun u ↦ verts.all fun v ↦
      (d u v == 0) || dirEdges.any fun p ↦ (p.1 == u) && (d p.2 v + 1 == d u v)) &&
    (dirEdges.all fun p ↦ verts.all fun v ↦ decide (d p.1 v ≤ d p.2 v + 1))

private lemma connected_and_dist_of_validDistSpec {V : Type*} [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (dirEdges : List (V × V)) (hdir : ∀ u w : V, G.Adj u w ↔ (u, w) ∈ dirEdges)
    (d : V → V → ℕ) (hspec : validDistSpec verts dirEdges d = true) :
    G.Connected ∧ ∀ u v : V, G.dist u v = d u v := by
  simp only [validDistSpec, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.exists] at hspec
  rcases hspec with ⟨⟨hzero, hstep⟩, hlip⟩
  refine connected_and_dist_eq_of_spec d
    (fun u v ↦ hzero u (hverts u) v (hverts v))
    (fun u v hpos ↦ ?_)
    (fun u w v hadj ↦ hlip (u, w) ((hdir u w).mp hadj) v (hverts v))
  rcases hstep u (hverts u) v (hverts v) with h0 | ⟨a, b, hab, ⟨rfl, hdec⟩⟩
  · omega
  · exact ⟨b, (hdir a b).mpr hab, hdec⟩

private def evalEdgeDist {V : Type*} (d : V → V → ℕ) (v : V) (e : Sym2 V) : ℕ :=
  e.lift ⟨fun x y ↦ min (d v x) (d v y), fun _ _ ↦ min_comm _ _⟩

private lemma edgeDist_eq_evalEdgeDist {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    (hd : ∀ u v : V, G.dist u v = d u v) (v : V) (e : Sym2 V) :
    G.edgeDist v e = evalEdgeDist d v e := by
  induction e using Sym2.ind with | _ x y => simp [evalEdgeDist, hd]

private def checkDom {V : Type*} [DecidableEq V] (verts : List V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) : Bool :=
  verts.all fun u ↦ decide (u ∈ L) || L.any fun v ↦ decide (G.Adj u v)

private lemma isDominatingSet_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (verts : List V) (hverts : ∀ u : V, u ∈ verts) (L : List V) :
    G.IsDominatingSet {x : V | x ∈ L} ↔ checkDom verts G L = true := by
  rw [G.isDominatingSet_iff]
  simp only [checkDom, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq,
    Set.mem_ofPred_eq]
  refine ⟨fun h u _ ↦ ?_, fun h u hu ↦ (h u (hverts u)).resolve_left hu⟩
  by_cases hu : u ∈ L
  · exact Or.inl hu
  · exact Or.inr (h u hu)

private def checkMetric {V : Type*} [DecidableEq V] (verts : List V) (d : V → V → ℕ)
    (L : List V) : Bool :=
  verts.all fun u ↦ verts.all fun v ↦ (u == v) || L.any fun w ↦ d w u != d w v

private lemma isMetricGenerator_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    G.IsMetricGenerator {x : V | x ∈ L} ↔ checkMetric verts d L = true := by
  rw [hconn.isMetricGenerator_iff_dist]
  simp only [checkMetric, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne, Set.mem_ofPred_eq, hd]
  refine ⟨fun h u _ v _ ↦ ?_, fun h u v hne ↦ (h u (hverts u) v (hverts v)).resolve_left hne⟩
  by_cases huv : u = v
  · exact Or.inl huv
  · exact Or.inr (h huv)

private def checkDomMetric {V : Type*} [DecidableEq V] (verts : List V) (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → V → ℕ) (L : List V) : Bool :=
  checkDom verts G L && checkMetric verts d L

private lemma isDomMetricGenerator_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    IsDomMetricGenerator G {x : V | x ∈ L} ↔ checkDomMetric verts G d L = true := by
  rw [isDomMetricGenerator_def, checkDomMetric, Bool.and_eq_true,
    isDominatingSet_of_list_iff verts hverts L,
    isMetricGenerator_of_list_iff hconn verts hverts d hd L]

private def checkVEDom {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) (G : SimpleGraph V)
    [DecidableRel G.Adj] (L : List V) : Bool :=
  edges.all fun e ↦ L.any fun w ↦ decide (VEDominatesEdge G w e)

private lemma isIsolatingSet_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges) (L : List V) :
    G.IsIsolatingSet {x : V | x ∈ L} ↔ checkVEDom edges G L = true := by
  rw [isIsolatingSet_iff_forall_edgeSet_veDominatesEdge]
  simp [checkVEDom, List.all_eq_true, List.any_eq_true, Subtype.forall, hedges]

private def checkEdgeMetric {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) (d : V → V → ℕ)
    (L : List V) : Bool :=
  edges.all fun e₁ ↦ edges.all fun e₂ ↦
    (e₁ == e₂) || L.any fun v ↦ evalEdgeDist d v e₁ != evalEdgeDist d v e₂

private lemma isEdgeMetricGenerator_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    G.IsEdgeMetricGenerator {x : V | x ∈ L} ↔ checkEdgeMetric edges d L = true := by
  rw [hconn.isEdgeMetricGenerator_iff_dist]
  simp only [checkEdgeMetric, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
    bne_iff_ne, Subtype.forall, hedges, Set.mem_ofPred_eq, edgeDist_eq_evalEdgeDist hd]
  refine ⟨fun h e₁ he₁ e₂ he₂ ↦ ?_, fun h e₁ he₁ e₂ he₂ hne ↦
    (h e₁ he₁ e₂ he₂).resolve_left fun heq ↦ hne (Subtype.ext heq)⟩
  by_cases heq : e₁ = e₂
  · exact Or.inl heq
  · exact Or.inr (h e₁ he₁ e₂ he₂ fun hsub ↦ heq (congrArg Subtype.val hsub))

private def checkVEDomEdge {V : Type*} [DecidableEq V] (edges : List (Sym2 V)) (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → V → ℕ) (L : List V) : Bool :=
  checkVEDom edges G L && checkEdgeMetric edges d L

private lemma isVEDomEdgeGenerator_of_list_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V) :
    IsVEDomEdgeGenerator G {x : V | x ∈ L} ↔ checkVEDomEdge edges G d L = true := by
  rw [isVEDomEdgeGenerator_def, checkVEDomEdge, Bool.and_eq_true,
    isIsolatingSet_of_list_iff edges hedges L,
    isEdgeMetricGenerator_of_list_iff hconn edges hedges d hd L]

private lemma toFinset_prop_and_le {V : Type*} [DecidableEq V] {P : Set V → Prop}
    {chk : List V → Bool} (hchk : ∀ L, P {x : V | x ∈ L} ↔ chk L = true) (L : List V)
    (h : chk L = true) : P (L.toFinset : Set V) ∧ L.toFinset.card ≤ L.length := by
  have hset : (L.toFinset : Set V) = {x : V | x ∈ L} := by ext x; simp
  exact ⟨by rwa [hset, hchk], List.toFinset_card_le L⟩

private lemma domMetricDim_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V)
    (hchk : checkDomMetric verts G d L = true) : domMetricDim G ≤ L.length :=
  let ⟨hg, hl⟩ := toFinset_prop_and_le (isDomMetricGenerator_of_list_iff hconn verts hverts d hd)
    L hchk
  (domMetricDim_le_of_isDomMetricGenerator hg).trans hl

private lemma veDomEdgeMetricDim_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges) (d : V → V → ℕ)
    (hd : ∀ u v : V, G.dist u v = d u v) (L : List V)
    (hchk : checkVEDomEdge edges G d L = true) : veDomEdgeMetricDim G ≤ L.length :=
  let ⟨hg, hl⟩ := toFinset_prop_and_le (isVEDomEdgeGenerator_of_list_iff hconn edges hedges d hd)
    L hchk
  (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hg).trans hl

private lemma metricDim_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (d : V → V → ℕ) (hd : ∀ u v : V, G.dist u v = d u v) (L : List V)
    (hchk : checkMetric verts d L = true) : G.metricDim ≤ L.length :=
  let ⟨hg, hl⟩ := toFinset_prop_and_le (isMetricGenerator_of_list_iff hconn verts hverts d hd)
    L hchk
  (G.metricDim_le_of_isMetricGenerator hg).trans hl

private lemma edgeMetricDim_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hconn : G.Connected) (edges : List (Sym2 V))
    (hedges : ∀ e : Sym2 V, e ∈ G.edgeSet ↔ e ∈ edges) (d : V → V → ℕ)
    (hd : ∀ u v : V, G.dist u v = d u v) (L : List V)
    (hchk : checkEdgeMetric edges d L = true) : G.edgeMetricDim ≤ L.length :=
  let ⟨hg, hl⟩ := toFinset_prop_and_le (isEdgeMetricGenerator_of_list_iff hconn edges hedges d hd)
    L hchk
  (G.edgeMetricDim_le_of_isEdgeMetricGenerator hg).trans hl

private lemma dominationNumber_le_length {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (verts : List V) (hverts : ∀ u : V, u ∈ verts)
    (L : List V) (hchk : checkDom verts G L = true) : G.dominationNumber ≤ L.length :=
  let ⟨hd, hl⟩ := toFinset_prop_and_le (isDominatingSet_of_list_iff verts hverts) L hchk
  (G.dominationNumber_le_of_isDominatingSet hd).trans hl

private def orderedPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦
    ((List.finRange n).filter (fun b ↦ decide (a < b))).map fun b ↦ (a, b)

private lemma mem_orderedPairs_of_lt {n : ℕ} {a b : Fin n} (hab : a < b) :
    (a, b) ∈ orderedPairs n := by
  simp only [orderedPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]; exact ⟨a, b, hab, rfl⟩

private lemma exists_orderedPair_of_card_eq_two {n : ℕ} {T : Finset (Fin n)} (hT : T.card = 2) :
    ∃ p ∈ orderedPairs n, (T : Set (Fin n)) = {x : Fin n | x ∈ [p.1, p.2]} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hT
  rcases lt_trichotomy a b with hlt | rfl | hlt
  · exact ⟨(a, b), mem_orderedPairs_of_lt hlt, by ext x; simp⟩
  · exact (hab rfl).elim
  · exact ⟨(b, a), mem_orderedPairs_of_lt hlt, by ext x; simp [or_comm]⟩

private def orderedTriples (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun a ↦ ((List.finRange n).filter (fun b ↦ decide (a < b))).flatMap
    fun b ↦ ((List.finRange n).filter (fun c ↦ decide (b < c))).map fun c ↦ (a, b, c)

private lemma mem_orderedTriples_of_lt {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    (a, b, c) ∈ orderedTriples n := by
  simp only [orderedTriples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]; exact ⟨a, b, hab, c, hbc, rfl⟩

private lemma exists_orderedTriple_of_card_eq_three {n : ℕ} {T : Finset (Fin n)}
    (hT : T.card = 3) :
    ∃ t ∈ orderedTriples n, (T : Set (Fin n)) = {x : Fin n | x ∈ [t.1, t.2.1, t.2.2]} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have h1 := Fin.val_ne_of_ne hab; have h2 := Fin.val_ne_of_ne hac; have h3 := Fin.val_ne_of_ne hbc
  by_cases hab' : a < b
  · by_cases hbc' : b < c
    · exact ⟨(a, b, c), mem_orderedTriples_of_lt hab' hbc', by ext x; simp⟩
    · by_cases hac' : a < c
      · exact ⟨(a, c, b), mem_orderedTriples_of_lt hac' (Fin.lt_def.mpr (by omega)),
          by ext x; simp; tauto⟩
      · exact ⟨(c, a, b), mem_orderedTriples_of_lt (Fin.lt_def.mpr (by omega)) hab',
          by ext x; simp; tauto⟩
  · have hba : b < a := Fin.lt_def.mpr (by omega)
    by_cases hac' : a < c
    · exact ⟨(b, a, c), mem_orderedTriples_of_lt hba hac', by ext x; simp; tauto⟩
    · by_cases hbc' : b < c
      · exact ⟨(b, c, a), mem_orderedTriples_of_lt hbc' (Fin.lt_def.mpr (by omega)),
          by ext x; simp; tauto⟩
      · exact ⟨(c, b, a), mem_orderedTriples_of_lt (Fin.lt_def.mpr (by omega)) hba,
          by ext x; simp; tauto⟩

private lemma two_le_card_of_no_singleton {n : ℕ} (hn : 1 ≤ n) {P : Set (Fin n) → Prop}
    (hmono : ∀ ⦃A B : Set (Fin n)⦄, A ⊆ B → P A → P B) {chk : List (Fin n) → Bool}
    (hchk : ∀ L, P {x : Fin n | x ∈ L} ↔ chk L = true)
    (hall : ((List.finRange n).all fun a ↦ !chk [a]) = true)
    {S : Finset (Fin n)} (hS : P (S : Set (Fin n))) : 2 ≤ S.card := by
  by_contra hlt
  have hno1 : ¬ ∃ T : Finset (Fin n), T.card = 1 ∧ P (T : Set (Fin n)) := by
    rintro ⟨T, hTcard, hTP⟩; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hTcard
    have hset : (({a} : Finset (Fin n)) : Set (Fin n)) = {x : Fin n | x ∈ [a]} := by ext x; simp
    rw [hset, hchk] at hTP
    have hf := List.all_eq_true.mp hall a (List.mem_finRange a); simp [hTP] at hf
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 1 by omega) with hlt1 | heq1
  · exact not_mono_of_card_lt hmono (by simpa using hn) hno1 hlt1 hS
  · exact hno1 ⟨S, heq1, hS⟩

private lemma three_le_card_of_no_pair {n : ℕ} (hn : 2 ≤ n) {P : Set (Fin n) → Prop}
    (hmono : ∀ ⦃A B : Set (Fin n)⦄, A ⊆ B → P A → P B) {chk : List (Fin n) → Bool}
    (hchk : ∀ L, P {x : Fin n | x ∈ L} ↔ chk L = true)
    (hall : ((orderedPairs n).all fun p ↦ !chk [p.1, p.2]) = true)
    {S : Finset (Fin n)} (hS : P (S : Set (Fin n))) : 3 ≤ S.card := by
  by_contra hlt
  have hno2 : ¬ ∃ T : Finset (Fin n), T.card = 2 ∧ P (T : Set (Fin n)) := by
    rintro ⟨T, hTcard, hTP⟩; obtain ⟨p, hp, hset⟩ := exists_orderedPair_of_card_eq_two hTcard
    rw [hset, hchk] at hTP; have hf := List.all_eq_true.mp hall p hp; simp [hTP] at hf
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 2 by omega) with hlt2 | heq2
  · exact not_mono_of_card_lt hmono (by simpa using hn) hno2 hlt2 hS
  · exact hno2 ⟨S, heq2, hS⟩

private lemma four_le_card_of_no_triple {n : ℕ} (hn : 3 ≤ n) {P : Set (Fin n) → Prop}
    (hmono : ∀ ⦃A B : Set (Fin n)⦄, A ⊆ B → P A → P B) {chk : List (Fin n) → Bool}
    (hchk : ∀ L, P {x : Fin n | x ∈ L} ↔ chk L = true)
    (hall : ((orderedTriples n).all fun t ↦ !chk [t.1, t.2.1, t.2.2]) = true)
    {S : Finset (Fin n)} (hS : P (S : Set (Fin n))) : 4 ≤ S.card := by
  by_contra hlt
  have hno3 : ¬ ∃ T : Finset (Fin n), T.card = 3 ∧ P (T : Set (Fin n)) := by
    rintro ⟨T, hTcard, hTP⟩; obtain ⟨t, ht, hset⟩ := exists_orderedTriple_of_card_eq_three hTcard
    rw [hset, hchk] at hTP; have hf := List.all_eq_true.mp hall t ht; simp [hTP] at hf
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 3 by omega) with hlt3 | heq3
  · exact not_mono_of_card_lt hmono (by simpa using hn) hno3 hlt3 hS
  · exact hno3 ⟨S, heq3, hS⟩

end PrivateEvalHelpers

/-! ### 3. Three-Way Incomparability on General Connected Graphs -/

section GeneralGraphIncomparability

/-! #### 3.1. Star graph $S_{1,3}$ (`starGraph (0 : Fin 4)`): $\gamma_{emd} < \gamma_{md}$ -/

private def star4Dist (u v : Fin 4) : ℕ :=
  if u = v then 0 else if u = 0 ∨ v = 0 then 1 else 2

private def star4DirEdges : List (Fin 4 × Fin 4) :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0)]

private def star4Edges : List (Sym2 (Fin 4)) := [s(0, 1), s(0, 2), s(0, 3)]

private lemma star4_dist_eq (u v : Fin 4) : (starGraph (0 : Fin 4)).dist u v = star4Dist u v :=
  (connected_and_dist_of_validDistSpec (List.finRange 4) List.mem_finRange star4DirEdges
    (by decide) star4Dist (by decide)).2 u v

private lemma mem_star4_edgeSet_iff (e : Sym2 (Fin 4)) :
    e ∈ (starGraph (0 : Fin 4)).edgeSet ↔ e ∈ star4Edges := by
  induction e using Sym2.ind with
  | _ x y => change (starGraph (0 : Fin 4)).Adj x y ↔ s(x, y) ∈ star4Edges; revert x y; decide

/-- The star graph $S_{1,3}$ (`starGraph (0 : Fin 4)`) has dominant metric dimension $3$. -/
theorem domMetricDim_starGraph_fin_four : domMetricDim (starGraph (0 : Fin 4)) = 3 := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim (starGraph (0 : Fin 4))
  refine le_antisymm
    (domMetricDim_le_length (connected_starGraph 0) (List.finRange 4) List.mem_finRange
      star4Dist star4_dist_eq [0, 1, 2] (by decide))
    ((three_le_card_of_no_pair (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isDomMetricGenerator_of_list_iff (connected_starGraph 0) (List.finRange 4) List.mem_finRange
        star4Dist star4_dist_eq) (by decide) hS).trans_eq hcard)

/-- The star graph $S_{1,3}$ (`starGraph (0 : Fin 4)`) has vertex-edge dominant edge metric
dimension $2$. -/
theorem veDomEdgeMetricDim_starGraph_fin_four :
    veDomEdgeMetricDim (starGraph (0 : Fin 4)) = 2 := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim (starGraph (0 : Fin 4))
  refine le_antisymm
    (veDomEdgeMetricDim_le_length (connected_starGraph 0) star4Edges mem_star4_edgeSet_iff
      star4Dist star4_dist_eq [1, 2] (by decide))
    ((two_le_card_of_no_singleton (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isVEDomEdgeGenerator_of_list_iff (connected_starGraph 0) star4Edges mem_star4_edgeSet_iff
        star4Dist star4_dist_eq) (by decide) hS).trans_eq hcard)

/-- Strict inequality $\gamma_{emd}(S_{1,3}) < \gamma_{md}(S_{1,3})$ on `starGraph (0 : Fin 4)`. -/
theorem veDomEdgeMetricDim_lt_domMetricDim_starGraph_fin_four :
    veDomEdgeMetricDim (starGraph (0 : Fin 4)) < domMetricDim (starGraph (0 : Fin 4)) := by
  rw [veDomEdgeMetricDim_starGraph_fin_four, domMetricDim_starGraph_fin_four]; omega

/-! #### 3.2. Complete graph $K_3$ (`completeGraph (Fin 3)`): $\gamma_{md} = \gamma_{emd}$ -/

private def k3Dist (u v : Fin 3) : ℕ := if u = v then 0 else 1

private def k3DirEdges : List (Fin 3 × Fin 3) :=
  [(0, 1), (1, 0), (0, 2), (2, 0), (1, 2), (2, 1)]

private def k3Edges : List (Sym2 (Fin 3)) := [s(0, 1), s(0, 2), s(1, 2)]

private lemma k3_dist_eq (u v : Fin 3) : (completeGraph (Fin 3)).dist u v = k3Dist u v :=
  (connected_and_dist_of_validDistSpec (List.finRange 3) List.mem_finRange k3DirEdges
    (by decide) k3Dist (by decide)).2 u v

private lemma mem_k3_edgeSet_iff (e : Sym2 (Fin 3)) :
    e ∈ (completeGraph (Fin 3)).edgeSet ↔ e ∈ k3Edges := by
  induction e using Sym2.ind with
  | _ x y => change (completeGraph (Fin 3)).Adj x y ↔ s(x, y) ∈ k3Edges; revert x y; decide

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) has dominant metric dimension $2$. -/
theorem domMetricDim_completeGraph_fin_three : domMetricDim (completeGraph (Fin 3)) = 2 := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim (completeGraph (Fin 3))
  refine le_antisymm
    (domMetricDim_le_length connected_top (List.finRange 3) List.mem_finRange
      k3Dist k3_dist_eq [0, 1] (by decide))
    ((two_le_card_of_no_singleton (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isDomMetricGenerator_of_list_iff connected_top (List.finRange 3) List.mem_finRange
        k3Dist k3_dist_eq) (by decide) hS).trans_eq hcard)

/-- The complete graph $K_3$ (`completeGraph (Fin 3)`) has vertex-edge dominant edge metric
dimension $2$. -/
theorem veDomEdgeMetricDim_completeGraph_fin_three :
    veDomEdgeMetricDim (completeGraph (Fin 3)) = 2 := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim (completeGraph (Fin 3))
  refine le_antisymm
    (veDomEdgeMetricDim_le_length connected_top k3Edges mem_k3_edgeSet_iff
      k3Dist k3_dist_eq [0, 1] (by decide))
    ((two_le_card_of_no_singleton (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isVEDomEdgeGenerator_of_list_iff connected_top k3Edges mem_k3_edgeSet_iff
        k3Dist k3_dist_eq) (by decide) hS).trans_eq hcard)

/-- Equality $\gamma_{md}(K_3) = \gamma_{emd}(K_3)$ on `completeGraph (Fin 3)`. -/
theorem domMetricDim_eq_veDomEdgeMetricDim_completeGraph_fin_three :
    domMetricDim (completeGraph (Fin 3)) = veDomEdgeMetricDim (completeGraph (Fin 3)) := by
  rw [domMetricDim_completeGraph_fin_three, veDomEdgeMetricDim_completeGraph_fin_three]

/-! #### 3.3. Wheel graph $W_{1,6}$ (`wheelGraph 6`): $\gamma_{md} < \gamma_{emd}$ -/

private def w6Verts : List (Option (Fin 6)) := none :: (List.finRange 6).map some

private lemma mem_w6Verts (x : Option (Fin 6)) : x ∈ w6Verts := by
  cases x <;> simp [w6Verts, List.mem_finRange]

private def w6Dist (u v : Option (Fin 6)) : ℕ :=
  if u = v then 0 else if decide ((wheelGraph 6).Adj u v) then 1 else 2

private def w6DirEdges : List (Option (Fin 6) × Option (Fin 6)) :=
  ((List.finRange 6).flatMap fun i ↦ [(none, some i), (some i, none)]) ++
    ((List.finRange 6).flatMap fun i ↦ [(some i, some (i + 1)), (some (i + 1), some i)])

private def w6Edges : List (Sym2 (Option (Fin 6))) :=
  ((List.finRange 6).map fun i ↦ s(none, some i)) ++
    ((List.finRange 6).map fun i ↦ s(some i, some (i + 1)))

private lemma w6_dist_eq (u v : Option (Fin 6)) : (wheelGraph 6).dist u v = w6Dist u v :=
  (connected_and_dist_of_validDistSpec w6Verts mem_w6Verts w6DirEdges
    (by decide) w6Dist (by decide)).2 u v

private lemma mem_w6_edgeSet_iff (e : Sym2 (Option (Fin 6))) :
    e ∈ (wheelGraph 6).edgeSet ↔ e ∈ w6Edges := by
  induction e using Sym2.ind with
  | _ x y => change (wheelGraph 6).Adj x y ↔ s(x, y) ∈ w6Edges; revert x y; decide

private lemma wheelGraph_six_spoke_edgeDist (w : Option (Fin 6)) (i : Fin 6) :
    (wheelGraph 6).edgeDist w s(none, some i) =
      match w with | none => 0 | some j => if j = i then 0 else 1 := by
  rw [edgeDist_mk, w6_dist_eq, w6_dist_eq]
  cases w with
  | none => simp [w6Dist]
  | some j =>
    by_cases hji : j = i
    · subst hji; simp [w6Dist]
    · have hne_none : (some j : Option (Fin 6)) ≠ none := by simp
      have hne_some : (some j : Option (Fin 6)) ≠ some i := fun h ↦ hji (Option.some.inj h)
      have hadj : (wheelGraph 6).Adj (some j) none := wheelGraph_adj_some_none 6 j
      simp only [hji, ↓reduceIte, w6Dist, hne_none, hne_some, hadj, decide_true]
      split_ifs <;> omega

/-- Every edge metric generator of `wheelGraph 6` has cardinality at least $5$. -/
theorem five_le_edgeMetricDim_wheelGraph_six : 5 ≤ (wheelGraph 6).edgeMetricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := (wheelGraph 6).exists_finset_card_eq_edgeMetricDim
  rw [(connected_wheelGraph 6).isEdgeMetricGenerator_iff_dist] at hS
  let P : Finset (Fin 6) := Finset.univ.filter (fun i ↦ some i ∈ S)
  let R : Finset (Fin 6) := Finset.univ.filter (fun i ↦ some i ∉ S)
  have hR_le : R.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ by_contra fun hne ↦ ?_
    have hi₁S : some i₁ ∉ S := (Finset.mem_filter.mp hi₁).2
    have hi₂S : some i₂ ∉ S := (Finset.mem_filter.mp hi₂).2
    let e₁ : (wheelGraph 6).edgeSet := ⟨s(none, some i₁), wheelGraph_adj_none_some 6 i₁⟩
    let e₂ : (wheelGraph 6).edgeSet := ⟨s(none, some i₂), wheelGraph_adj_none_some 6 i₂⟩
    have he_ne : e₁ ≠ e₂ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩
      · exact hne (Option.some.inj h)
      · cases h
    obtain ⟨w, hwS, hdiff⟩ := hS he_ne; apply hdiff
    change (wheelGraph 6).edgeDist w s(none, some i₁) = (wheelGraph 6).edgeDist w s(none, some i₂)
    rw [wheelGraph_six_spoke_edgeDist, wheelGraph_six_spoke_edgeDist]
    cases w with
    | none => rfl
    | some j =>
      simp [show j ≠ i₁ from fun h ↦ hi₁S (h ▸ hwS), show j ≠ i₂ from fun h ↦ hi₂S (h ▸ hwS)]
  have hPR : P.card + R.card = 6 :=
    (card_filter_add_card_filter_not Finset.univ (fun i : Fin 6 ↦ some i ∈ S)).trans (by decide)
  have hP_le : P.card ≤ S.card := by
    rw [← Finset.card_image_of_injective P (Option.some_injective (Fin 6))]
    exact Finset.card_le_card fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
  omega

/-- The wheel graph $W_{1,6}$ (`wheelGraph 6`) has dominant metric dimension $3$. -/
theorem domMetricDim_wheelGraph_six : domMetricDim (wheelGraph 6) = 3 := by
  have hconn := connected_wheelGraph 6
  refine le_antisymm (domMetricDim_le_length hconn w6Verts mem_w6Verts w6Dist w6_dist_eq
    [none, some 0, some 2] (by decide)) ?_
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_domMetricDim (wheelGraph 6); by_contra hlt
  have hno2 : ¬ ∃ T : Finset (Option (Fin 6)),
      T.card = 2 ∧ IsDomMetricGenerator (wheelGraph 6) (T : Set (Option (Fin 6))) := by
    have hall : ∀ a b : Option (Fin 6),
        checkDomMetric w6Verts (wheelGraph 6) w6Dist [a, b] = false := by decide
    rintro ⟨T, hTcard, hTgen⟩; obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hset : (({a, b} : Finset (Option (Fin 6))) : Set (Option (Fin 6))) =
        {x : Option (Fin 6) | x ∈ ([a, b] : List (Option (Fin 6)))} := by ext x; simp
    rw [hset, isDomMetricGenerator_of_list_iff hconn w6Verts mem_w6Verts w6Dist w6_dist_eq,
      hall a b] at hTgen; exact Bool.false_ne_true hTgen
  rcases Nat.lt_or_eq_of_le (show S.card ≤ 2 by omega) with hlt2 | heq2
  · exact not_mono_of_card_lt (fun _ _ h hA ↦ hA.mono h) (by decide) hno2 hlt2 hS
  · exact hno2 ⟨S, heq2, hS⟩

/-- The wheel graph $W_{1,6}$ (`wheelGraph 6`) has ve-dominant edge metric dimension $5$. -/
theorem veDomEdgeMetricDim_wheelGraph_six : veDomEdgeMetricDim (wheelGraph 6) = 5 :=
  le_antisymm
    (veDomEdgeMetricDim_le_length (connected_wheelGraph 6) w6Edges mem_w6_edgeSet_iff
      w6Dist w6_dist_eq [some 0, some 1, some 2, some 3, some 4] (by decide))
    (five_le_edgeMetricDim_wheelGraph_six.trans (edgeMetricDim_le_veDomEdgeMetricDim _))

/-- Strict inequality $\gamma_{md}(W_{1,6}) < \gamma_{emd}(W_{1,6})$ on `wheelGraph 6`. -/
theorem domMetricDim_lt_veDomEdgeMetricDim_wheelGraph_six :
    domMetricDim (wheelGraph 6) < veDomEdgeMetricDim (wheelGraph 6) := by
  rw [domMetricDim_wheelGraph_six, veDomEdgeMetricDim_wheelGraph_six]; omega

/-- Among finite connected graphs, $\gamma_{emd}$ and $\gamma_{md}$ are incomparable: all three
order relations $<$, $=$, and $>$ are realized. -/
theorem general_connected_comparison_incomparable :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ veDomEdgeMetricDim G < domMetricDim G) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ domMetricDim G = veDomEdgeMetricDim G) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ domMetricDim G < veDomEdgeMetricDim G) :=
  ⟨⟨Fin 4, inferInstance, starGraph 0, connected_starGraph 0,
      veDomEdgeMetricDim_lt_domMetricDim_starGraph_fin_four⟩,
    ⟨Fin 3, inferInstance, completeGraph (Fin 3), connected_top,
      domMetricDim_eq_veDomEdgeMetricDim_completeGraph_fin_three⟩,
    ⟨Option (Fin 6), inferInstance, wheelGraph 6, connected_wheelGraph 6,
      domMetricDim_lt_veDomEdgeMetricDim_wheelGraph_six⟩⟩

end GeneralGraphIncomparability

/-! ### 4. Non-Tree Bipartite Graph $\Gamma$ (`fig2Graph`, 10 Vertices, 14 Edges) -/

section Fig2Graph

/-- The 10-vertex non-tree bipartite graph $\Gamma$ on `Fin 10`, indexing $(a,\dots,j)$ as `0..9`
with bipartition $X = \{0, 2, 4, 5, 7\}$ and $Y = \{1, 3, 6, 8, 9\}$ and 14 edges. -/
def fig2Graph : SimpleGraph (Fin 10) where
  Adj u v :=
    ([(0, 1), (2, 1), (7, 1), (0, 3), (2, 3), (4, 3), (5, 3), (2, 6), (4, 6), (5, 6), (7, 6),
      (7, 8), (5, 9), (7, 9)] : List (Fin 10 × Fin 10)).any
      (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig2GraphAdj : DecidableRel fig2Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

private def fig2DistVec : Vector (Vector ℕ 10) 10 :=
  #v[#v[0, 1, 2, 1, 2, 2, 3, 2, 3, 3], #v[1, 0, 1, 2, 3, 3, 2, 1, 2, 2],
     #v[2, 1, 0, 1, 2, 2, 1, 2, 3, 3], #v[1, 2, 1, 0, 1, 1, 2, 3, 4, 2],
     #v[2, 3, 2, 1, 0, 2, 1, 2, 3, 3], #v[2, 3, 2, 1, 2, 0, 1, 2, 3, 1],
     #v[3, 2, 1, 2, 1, 1, 0, 1, 2, 2], #v[2, 1, 2, 3, 2, 2, 1, 0, 1, 1],
     #v[3, 2, 3, 4, 3, 3, 2, 1, 0, 2], #v[3, 2, 3, 2, 3, 1, 2, 1, 2, 0]]

private def fig2Dist (u v : Fin 10) : ℕ := (fig2DistVec.get u).get v

private def fig2EdgePairs : List (Fin 10 × Fin 10) :=
  [(0, 1), (2, 1), (7, 1), (0, 3), (2, 3), (4, 3), (5, 3), (2, 6), (4, 6), (5, 6), (7, 6),
    (7, 8), (5, 9), (7, 9)]

private def fig2DirEdges : List (Fin 10 × Fin 10) := fig2EdgePairs.flatMap fun p ↦ [p, (p.2, p.1)]
private def fig2Edges : List (Sym2 (Fin 10)) := fig2EdgePairs.map fun p ↦ s(p.1, p.2)

private lemma fig2Graph_connected_and_dist :
    fig2Graph.Connected ∧ ∀ u v : Fin 10, fig2Graph.dist u v = fig2Dist u v :=
  connected_and_dist_of_validDistSpec (List.finRange 10) List.mem_finRange fig2DirEdges
    (by decide) fig2Dist (by decide)

/-- The graph `fig2Graph` ($\Gamma$) is connected. -/
theorem connected_fig2Graph : fig2Graph.Connected := fig2Graph_connected_and_dist.1

private lemma mem_fig2Graph_edgeSet_iff (e : Sym2 (Fin 10)) :
    e ∈ fig2Graph.edgeSet ↔ e ∈ fig2Edges := by
  induction e using Sym2.ind with
  | _ x y => change fig2Graph.Adj x y ↔ s(x, y) ∈ fig2Edges; revert x y; decide

/-- Explicit bipartition of `fig2Graph` into $X = \{0, 2, 4, 5, 7\}$ and $Y = \{1, 3, 6, 8, 9\}$. -/
theorem isBipartiteWith_fig2Graph :
    fig2Graph.IsBipartiteWith ({0, 2, 4, 5, 7} : Set (Fin 10))
      ({1, 3, 6, 8, 9} : Set (Fin 10)) := by
  refine ⟨Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases hv₁ with rfl | rfl | rfl | rfl | rfl <;> simp at hv₂, ?_⟩
  have hadj : ∀ u v : Fin 10, fig2Graph.Adj u v →
      (u ∈ ([0, 2, 4, 5, 7] : List (Fin 10)) ∧ v ∈ ([1, 3, 6, 8, 9] : List (Fin 10))) ∨
      (u ∈ ([1, 3, 6, 8, 9] : List (Fin 10)) ∧ v ∈ ([0, 2, 4, 5, 7] : List (Fin 10))) := by decide
  intro u v h; simpa using hadj u v h

/-- The graph `fig2Graph` ($\Gamma$) is bipartite. -/
theorem isBipartite_fig2Graph : fig2Graph.IsBipartite := isBipartiteWith_fig2Graph.isBipartite

/-- The graph `fig2Graph` ($\Gamma$) is not a tree. -/
theorem not_isTree_fig2Graph : ¬ fig2Graph.IsTree :=
  not_isTree_of_two_common_neighbors (u := 0) (v := 2) (w₁ := 1) (w₂ := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The metric dimension of `fig2Graph` ($\Gamma$) is $\beta(\Gamma) = 4$. -/
theorem metricDim_fig2Graph : fig2Graph.metricDim = 4 := by
  obtain ⟨S, hcard, hS⟩ := fig2Graph.exists_finset_card_eq_metricDim
  refine le_antisymm
    (metricDim_le_length connected_fig2Graph (List.finRange 10) List.mem_finRange
      fig2Dist fig2Graph_connected_and_dist.2 [0, 2, 4, 5] (by decide))
    ((four_le_card_of_no_triple (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isMetricGenerator_of_list_iff connected_fig2Graph (List.finRange 10) List.mem_finRange
        fig2Dist fig2Graph_connected_and_dist.2) (by decide) hS).trans_eq hcard)

/-- The edge metric dimension of `fig2Graph` ($\Gamma$) is $\beta_e(\Gamma) = 3$. -/
theorem edgeMetricDim_fig2Graph : fig2Graph.edgeMetricDim = 3 := by
  obtain ⟨S, hcard, hS⟩ := fig2Graph.exists_finset_card_eq_edgeMetricDim
  refine le_antisymm
    (edgeMetricDim_le_length connected_fig2Graph fig2Edges mem_fig2Graph_edgeSet_iff
      fig2Dist fig2Graph_connected_and_dist.2 [1, 6, 9] (by decide))
    ((three_le_card_of_no_pair (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isEdgeMetricGenerator_of_list_iff connected_fig2Graph fig2Edges mem_fig2Graph_edgeSet_iff
        fig2Dist fig2Graph_connected_and_dist.2) (by decide) hS).trans_eq hcard)

/-- `{1, 6, 9}` ($\{b, g, j\}$) is a vertex-edge dominant edge resolving set of `fig2Graph`. -/
theorem isVEDomEdgeGenerator_fig2Graph_witness :
    IsVEDomEdgeGenerator fig2Graph ({1, 6, 9} : Set (Fin 10)) := by
  have hset : ({1, 6, 9} : Set (Fin 10)) = {x : Fin 10 | x ∈ ([1, 6, 9] : List (Fin 10))} := by
    ext x; simp
  rw [hset, isVEDomEdgeGenerator_of_list_iff connected_fig2Graph fig2Edges
    mem_fig2Graph_edgeSet_iff fig2Dist fig2Graph_connected_and_dist.2]; decide

/-- The vertex-edge dominant edge metric dimension of `fig2Graph` ($\Gamma$) is $3$. -/
theorem veDomEdgeMetricDim_fig2Graph : veDomEdgeMetricDim fig2Graph = 3 :=
  le_antisymm
    (veDomEdgeMetricDim_le_length connected_fig2Graph fig2Edges mem_fig2Graph_edgeSet_iff
      fig2Dist fig2Graph_connected_and_dist.2 [1, 6, 9] (by decide))
    (edgeMetricDim_fig2Graph.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim fig2Graph))

/-- `{1, 5, 6, 7}` ($\{b, f, g, h\}$) is a dominant metric generator of `fig2Graph`. -/
theorem isDomMetricGenerator_fig2Graph_witness :
    IsDomMetricGenerator fig2Graph ({1, 5, 6, 7} : Set (Fin 10)) := by
  have hset : ({1, 5, 6, 7} : Set (Fin 10)) =
      {x : Fin 10 | x ∈ ([1, 5, 6, 7] : List (Fin 10))} := by ext x; simp
  rw [hset, isDomMetricGenerator_of_list_iff connected_fig2Graph (List.finRange 10)
    List.mem_finRange fig2Dist fig2Graph_connected_and_dist.2]; decide

/-- The dominant metric dimension of `fig2Graph` ($\Gamma$) is $\gamma_{md}(\Gamma) = 4$. -/
theorem domMetricDim_fig2Graph : domMetricDim fig2Graph = 4 :=
  le_antisymm
    (domMetricDim_le_length connected_fig2Graph (List.finRange 10) List.mem_finRange
      fig2Dist fig2Graph_connected_and_dist.2 [1, 5, 6, 7] (by decide))
    (metricDim_fig2Graph.symm.trans_le (metricDim_le_domMetricDim fig2Graph))

/-- Counterexample to $\gamma_{md}(\Gamma) = 5$: `domMetricDim fig2Graph ≠ 5`. -/
theorem domMetricDim_fig2Graph_ne_five : domMetricDim fig2Graph ≠ 5 := by
  rw [domMetricDim_fig2Graph]; decide

/-- The domination number of `fig2Graph` ($\Gamma$) is $\gamma(\Gamma) = 2$ (via `{3, 7}`). -/
theorem dominationNumber_fig2Graph : fig2Graph.dominationNumber = 2 := by
  obtain ⟨S, hS, hcard⟩ := fig2Graph.exists_isDominatingSet_card_eq_dominationNumber
  refine le_antisymm
    (dominationNumber_le_length (List.finRange 10) List.mem_finRange [3, 7] (by decide))
    ((two_le_card_of_no_singleton (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isDominatingSet_of_list_iff (List.finRange 10) List.mem_finRange) (by decide) hS).trans_eq
      hcard)

/-- Strict inequality $\gamma_{emd}(\Gamma) < \gamma_{md}(\Gamma)$ ($3 < 4$) on `fig2Graph`. -/
theorem veDomEdgeMetricDim_lt_domMetricDim_fig2Graph :
    veDomEdgeMetricDim fig2Graph < domMetricDim fig2Graph := by
  rw [veDomEdgeMetricDim_fig2Graph, domMetricDim_fig2Graph]; omega

end Fig2Graph

/-! ### 5. Non-Tree Bipartite Graph $\Omega$ (`fig3Graph`, 17 Vertices, 24 Edges) -/

section Fig3Graph

/-- The 17-vertex non-tree bipartite graph $\Omega$ on `Fin 17`, indexing $a_1, \dots, a_8$ as
`0..7`, $b_0$ as `8`, and $b_1, \dots, b_8$ as `9..16`, with 24 edges. -/
def fig3Graph : SimpleGraph (Fin 17) where
  Adj u v :=
    ([(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8),
      (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16),
      (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (0, 16)] :
      List (Fin 17 × Fin 17)).any
      (fun p ↦ (u == p.1 && v == p.2) || (u == p.2 && v == p.1)) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig3GraphAdj : DecidableRel fig3Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

private def fig3EdgePairs : List (Fin 17 × Fin 17) :=
  [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8),
   (0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (6, 15), (7, 16),
   (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (0, 16)]

private def fig3A (l : Fin 8) : Fin 17 := ⟨l.val, by omega⟩
private def fig3B (k : Fin 8) : Fin 17 := ⟨9 + k.val, by omega⟩

private lemma fig3A_injective : Function.Injective fig3A := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; exact Fin.ext hv

private lemma fig3B_injective : Function.Injective fig3B := fun _ _ h ↦ by
  have hv := congrArg Fin.val h; dsimp [fig3B] at hv; exact Fin.ext (by omega)

private def fig3Dist (u v : Fin 17) : ℕ :=
  if u = v then 0
  else if u.val < 8 ∧ v.val < 8 then 2
  else if (u.val = 8 ∧ v.val < 8) ∨ (u.val < 8 ∧ v.val = 8) then 1
  else if (u.val = 8 ∧ 9 ≤ v.val) ∨ (9 ≤ u.val ∧ v.val = 8) then 2
  else if u.val < 8 ∧ 9 ≤ v.val then
    if u.val = v.val - 9 ∨ u.val = (v.val - 9 + 1) % 8 then 1 else 3
  else if 9 ≤ u.val ∧ v.val < 8 then
    if v.val = u.val - 9 ∨ v.val = (u.val - 9 + 1) % 8 then 1 else 3
  else if v.val - 9 = (u.val - 9 + 1) % 8 ∨ u.val - 9 = (v.val - 9 + 1) % 8 then 2 else 4

private def fig3DirEdges : List (Fin 17 × Fin 17) := fig3EdgePairs.flatMap fun p ↦ [p, (p.2, p.1)]
private def fig3Edges : List (Sym2 (Fin 17)) := fig3EdgePairs.map fun p ↦ s(p.1, p.2)

private lemma fig3Graph_connected_and_dist :
    fig3Graph.Connected ∧ ∀ u v : Fin 17, fig3Graph.dist u v = fig3Dist u v :=
  connected_and_dist_of_validDistSpec (List.finRange 17) List.mem_finRange fig3DirEdges
    (by decide) fig3Dist (by decide)

/-- The graph `fig3Graph` ($\Omega$) is connected. -/
theorem connected_fig3Graph : fig3Graph.Connected := fig3Graph_connected_and_dist.1

private lemma mem_fig3Graph_edgeSet_iff (e : Sym2 (Fin 17)) :
    e ∈ fig3Graph.edgeSet ↔ e ∈ fig3Edges := by
  induction e using Sym2.ind with
  | _ x y => change fig3Graph.Adj x y ↔ s(x, y) ∈ fig3Edges; revert x y; decide

/-- Explicit bipartition of `fig3Graph` into $\{v \mid v < 8\}$ and $\{v \mid 8 \le v\}$. -/
theorem isBipartiteWith_fig3Graph :
    fig3Graph.IsBipartiteWith {v : Fin 17 | v.val < 8} {v : Fin 17 | 8 ≤ v.val} := by
  refine ⟨Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by simp only [Set.mem_ofPred_eq] at hv₁ hv₂; omega,
    ?_⟩
  have hadj : ∀ u w : Fin 17, fig3Graph.Adj u w →
      (u.val < 8 ∧ 8 ≤ w.val) ∨ (8 ≤ u.val ∧ w.val < 8) := by decide
  intro u w h; exact hadj u w h

/-- The graph `fig3Graph` ($\Omega$) is bipartite. -/
theorem isBipartite_fig3Graph : fig3Graph.IsBipartite := isBipartiteWith_fig3Graph.isBipartite

/-- The graph `fig3Graph` ($\Omega$) is not a tree. -/
theorem not_isTree_fig3Graph : ¬ fig3Graph.IsTree :=
  not_isTree_of_two_common_neighbors (u := 0) (v := 1) (w₁ := 8) (w₂ := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Refutation of $\gamma_{md}(\Omega) < \gamma_{emd}(\Omega)$ on `fig3Graph`. -/
theorem not_domMetricDim_lt_veDomEdgeMetricDim_fig3Graph :
    ¬ (domMetricDim fig3Graph < veDomEdgeMetricDim fig3Graph) :=
  (veDomEdgeMetricDim_le_domMetricDim_of_isBipartite connected_fig3Graph
    isBipartite_fig3Graph).not_gt

/-- `{3, 9, 10, 13, 14}` ($\{a_4, b_1, b_2, b_5, b_6\}$) is a metric generator of `fig3Graph`. -/
theorem isMetricGenerator_fig3Graph_witness :
    fig3Graph.IsMetricGenerator ({3, 9, 10, 13, 14} : Set (Fin 17)) := by
  have hset : ({3, 9, 10, 13, 14} : Set (Fin 17)) =
      {x : Fin 17 | x ∈ ([3, 9, 10, 13, 14] : List (Fin 17))} := by ext x; simp
  rw [hset, isMetricGenerator_of_list_iff connected_fig3Graph (List.finRange 17)
    List.mem_finRange fig3Dist fig3Graph_connected_and_dist.2]; decide

/-- `{3, 9, 10, 13, 14}` is an edge metric generator of `fig3Graph`, refuting $\beta_e = 7$. -/
theorem isEdgeMetricGenerator_fig3Graph_witness :
    fig3Graph.IsEdgeMetricGenerator ({3, 9, 10, 13, 14} : Set (Fin 17)) :=
  connected_fig3Graph.isEdgeMetricGenerator_of_isBipartite isBipartite_fig3Graph
    isMetricGenerator_fig3Graph_witness

/-- `{3, 7, 9, 10, 13, 14}` ($\{a_4, a_8, b_1, b_2, b_5, b_6\}$) is a dominant metric generator
of `fig3Graph`. -/
theorem isDomMetricGenerator_fig3Graph_witness :
    IsDomMetricGenerator fig3Graph ({3, 7, 9, 10, 13, 14} : Set (Fin 17)) := by
  have hdom : fig3Graph.IsDominatingSet ({3, 7, 9, 10, 13, 14} : Set (Fin 17)) := by
    have hset : ({3, 7, 9, 10, 13, 14} : Set (Fin 17)) =
        {x : Fin 17 | x ∈ ([3, 7, 9, 10, 13, 14] : List (Fin 17))} := by ext x; simp
    rw [hset, isDominatingSet_of_list_iff (List.finRange 17) List.mem_finRange]; decide
  refine ⟨hdom, isMetricGenerator_fig3Graph_witness.mono fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp

/-- `{3, 7, 9, 10, 13, 14}` is a vertex-edge dominant edge resolving set of `fig3Graph`. -/
theorem isVEDomEdgeGenerator_fig3Graph_witness :
    IsVEDomEdgeGenerator fig3Graph ({3, 7, 9, 10, 13, 14} : Set (Fin 17)) :=
  isVEDomEdgeGenerator_of_isDomMetricGenerator_of_isBipartite connected_fig3Graph
    isBipartite_fig3Graph isDomMetricGenerator_fig3Graph_witness

/-! #### Spoke-pattern `Fin 256` lower-bound analysis for `fig3Graph` -/

private def fig3Spoke (l : Fin 8) : fig3Graph.edgeSet := ⟨s(fig3A l, 8), by revert l; decide⟩

private lemma fig3Spoke_injective : Function.Injective fig3Spoke := fun _ _ heq ↦ by
  rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h, _⟩ | ⟨h, _⟩
  · exact fig3A_injective h
  · have hv := congrArg Fin.val h; dsimp [fig3A] at hv; omega

private lemma fig3_edgeDist_spoke_eight (l : Fin 8) :
    fig3Graph.edgeDist 8 (fig3Spoke l).1 = 0 := by
  change fig3Graph.edgeDist 8 s(fig3A l, 8) = 0; rw [edgeDist_mk, dist_self, min_zero]

private lemma fig3_edgeDist_spoke_A (i l : Fin 8) :
    fig3Graph.edgeDist (fig3A i) (fig3Spoke l).1 = if i = l then 0 else 1 := by
  change fig3Graph.edgeDist (fig3A i) s(fig3A l, 8) = if i = l then 0 else 1
  rw [edgeDist_mk, fig3Graph_connected_and_dist.2, fig3Graph_connected_and_dist.2]
  revert i l; decide

private lemma fig3_edgeDist_spoke_B (k l : Fin 8) :
    fig3Graph.edgeDist (fig3B k) (fig3Spoke l).1 =
      if l.val = k.val ∨ l.val = (k.val + 1) % 8 then 1 else 2 := by
  change fig3Graph.edgeDist (fig3B k) s(fig3A l, 8) = _
  rw [edgeDist_mk, fig3Graph_connected_and_dist.2, fig3Graph_connected_and_dist.2]
  revert k l; decide

private abbrev Mask8 := Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool

private def maskGet (m : Mask8) (k : Fin 8) : Bool :=
  match k.val with
  | 0 => m.1 | 1 => m.2.1 | 2 => m.2.2.1 | 3 => m.2.2.2.1
  | 4 => m.2.2.2.2.1 | 5 => m.2.2.2.2.2.1 | 6 => m.2.2.2.2.2.2.1 | _ => m.2.2.2.2.2.2.2

private def maskToFinset (m : Mask8) : Finset (Fin 8) :=
  Finset.univ.filter fun k ↦ maskGet m k

private def maskPopcount (m : Mask8) : ℕ :=
  ((List.finRange 8).filter (maskGet m)).length

private lemma card_maskToFinset_eq_maskPopcount (m : Mask8) :
    (maskToFinset m).card = maskPopcount m := by
  have heq : maskToFinset m = ((List.finRange 8).filter (maskGet m)).toFinset := by
    ext k; simp [maskToFinset]
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]; rfl

private def finsetToMask (T : Finset (Fin 8)) : Mask8 :=
  (decide ((0 : Fin 8) ∈ T), decide ((1 : Fin 8) ∈ T), decide ((2 : Fin 8) ∈ T),
    decide ((3 : Fin 8) ∈ T), decide ((4 : Fin 8) ∈ T), decide ((5 : Fin 8) ∈ T),
    decide ((6 : Fin 8) ∈ T), decide ((7 : Fin 8) ∈ T))

private lemma maskToFinset_finsetToMask (T : Finset (Fin 8)) :
    maskToFinset (finsetToMask T) = T := by
  ext k; rw [maskToFinset, Finset.mem_filter, and_iff_right (Finset.mem_univ k)]
  fin_cases k <;> simp [maskGet, finsetToMask]

private def allMask8Pred (p : Mask8 → Bool) : Bool :=
  [false, true].all fun b0 ↦ [false, true].all fun b1 ↦ [false, true].all fun b2 ↦
    [false, true].all fun b3 ↦ [false, true].all fun b4 ↦ [false, true].all fun b5 ↦
      [false, true].all fun b6 ↦ [false, true].all fun b7 ↦ p (b0, b1, b2, b3, b4, b5, b6, b7)

private lemma mem_boolPair (b : Bool) : b ∈ ([false, true] : List Bool) := by cases b <;> simp

private lemma of_allMask8Pred {p : Mask8 → Bool} (h : allMask8Pred p = true) (m : Mask8) :
    p m = true := by
  rcases m with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [allMask8Pred, List.all_eq_true] at h
  exact h b0 (mem_boolPair b0) b1 (mem_boolPair b1) b2 (mem_boolPair b2) b3 (mem_boolPair b3)
    b4 (mem_boolPair b4) b5 (mem_boolPair b5) b6 (mem_boolPair b6) b7 (mem_boolPair b7)

private lemma eq_of_list_map_eq {α β : Type*} {f g : α → β} :
    ∀ {L : List α}, L.map f = L.map g → ∀ x ∈ L, f x = g x
  | [], _, _, hx => by simp at hx
  | _ :: L, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact h.1
    · exact eq_of_list_map_eq h.2 x hxL

private def spokePat (m : Mask8) (l : Fin 8) : List Bool :=
  (List.finRange 8).map fun k ↦
    maskGet m k && ((l.val == k.val) || (l.val == (k.val + 1) % 8))

private def dedupByPat {α β : Type*} [BEq β] (f : α → β) : List α → List α
  | [] => []
  | x :: xs =>
    let acc := dedupByPat f xs
    if acc.any (fun r ↦ f r == f x) then acc else x :: acc

private lemma exists_mem_dedupByPat {α β : Type*} [BEq β] [LawfulBEq β] (f : α → β) :
    ∀ {L : List α} {x : α}, x ∈ L → ∃ r ∈ dedupByPat f L, f r = f x
  | [], _, hx => by simp at hx
  | a :: L, x, hx => by
    dsimp only [dedupByPat]
    rcases List.mem_cons.mp hx with rfl | hxL
    · cases hany : (dedupByPat f L).any (fun r ↦ f r == f x)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨x, List.mem_cons_self, rfl⟩
      · simp only [↓reduceIte]
        obtain ⟨r, hr, heq⟩ := List.any_eq_true.mp hany; exact ⟨r, hr, beq_iff_eq.mp heq⟩
    · obtain ⟨r, hr, heq⟩ := exists_mem_dedupByPat f hxL
      cases hany : (dedupByPat f L).any (fun r' ↦ f r' == f a)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨r, List.mem_cons_of_mem a hr, heq⟩
      · simp only [↓reduceIte]; exact ⟨r, hr, heq⟩

private def spokeDistinct (m : Mask8) : ℕ :=
  (dedupByPat (spokePat m) (List.finRange 8)).length

private def spokeLowerBound (m : Mask8) : ℕ :=
  maskPopcount m + (8 - spokeDistinct m)

private lemma spokeLowerBound_ge_five (m : Mask8) : 5 ≤ spokeLowerBound m := by
  have hall : allMask8Pred (fun m' ↦
      spokeLowerBound m' != 0 && spokeLowerBound m' != 1 && spokeLowerBound m' != 2 &&
        spokeLowerBound m' != 3 && spokeLowerBound m' != 4) = true := by decide
  have hm := of_allMask8Pred hall m
  simp only [Bool.and_eq_true, bne_iff_ne] at hm; omega

private lemma fig3_partition_erase_eight (S : Finset (Fin 17)) :
    (Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)).image fig3A ∪
      (Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)).image fig3B = S.erase 8 ∧
    (Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)).card +
      (Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)).card = (S.erase 8).card := by
  let SA := Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)
  let SB := Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)
  have hunion : SA.image fig3A ∪ SB.image fig3B = S.erase 8 := by
    ext w; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, SA, SB, Finset.mem_erase, ne_eq]
    constructor
    · rintro (⟨i, hiS, rfl⟩ | ⟨k, hkS, rfl⟩)
      · refine ⟨fun h ↦ ?_, hiS⟩
        have hv : (fig3A i).val = (8 : Fin 17).val := congrArg Fin.val h
        dsimp [fig3A] at hv; omega
      · refine ⟨fun h ↦ ?_, hkS⟩
        have hv : (fig3B k).val = (8 : Fin 17).val := congrArg Fin.val h
        dsimp [fig3B] at hv; omega
    · rintro ⟨hne8, hwS⟩
      by_cases hlt : w.val < 8
      · have hw_eq : fig3A ⟨w.val, hlt⟩ = w := Fin.ext rfl
        exact Or.inl ⟨⟨w.val, hlt⟩, by rwa [hw_eq], hw_eq⟩
      · have hge9 : 9 ≤ w.val := by have : w.val ≠ 8 := fun h ↦ hne8 (Fin.ext h); omega
        have heq : fig3B ⟨w.val - 9, by omega⟩ = w := Fin.ext (by dsimp [fig3B]; omega)
        exact Or.inr ⟨⟨w.val - 9, by omega⟩, by rwa [heq], heq⟩
  have hdisj : Disjoint (SA.image fig3A) (SB.image fig3B) := by
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw₁; obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hw₂
    have hv := congrArg Fin.val heq; dsimp [fig3A, fig3B] at hv; omega
  refine ⟨hunion, ?_⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective SA fig3A_injective,
    Finset.card_image_of_injective SB fig3B_injective]

private lemma fig3_spokeLowerBound_le_of_isEdgeMetricGenerator {S : Finset (Fin 17)}
    (hS : fig3Graph.IsEdgeMetricGenerator (S : Set (Fin 17))) :
    spokeLowerBound (finsetToMask (Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S))) ≤
      (Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)).card +
      (Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)).card := by
  let SA := Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)
  let SB := Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)
  let m := finsetToMask SB
  have hm : maskToFinset m = SB := maskToFinset_finsetToMask SB
  rw [connected_fig3Graph.isEdgeMetricGenerator_iff_dist] at hS
  let R : Finset (Fin 8) := Finset.univ.filter (fun l : Fin 8 ↦ fig3A l ∉ S)
  have hinj : Set.InjOn (spokePat m) (R : Set (Fin 8)) := by
    intro l₁ hl₁ l₂ hl₂ hpat; by_contra hne
    have hl₁S : fig3A l₁ ∉ S := (Finset.mem_filter.mp hl₁).2
    have hl₂S : fig3A l₂ ∉ S := (Finset.mem_filter.mp hl₂).2
    obtain ⟨w, hwS, hdiff⟩ := hS (fig3Spoke_injective.ne hne); apply hdiff
    by_cases hw8 : w = 8
    · subst hw8; rw [fig3_edgeDist_spoke_eight, fig3_edgeDist_spoke_eight]
    · obtain ⟨hunion, _⟩ := fig3_partition_erase_eight S
      have hw_er : w ∈ S.erase 8 := Finset.mem_erase.mpr ⟨hw8, hwS⟩
      rw [← hunion, Finset.mem_union] at hw_er
      rcases hw_er with hwA | hwB
      · obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hwA
        have hiS : fig3A i ∈ S := (Finset.mem_filter.mp hiA).2
        have hil₁ : i ≠ l₁ := fun h ↦ hl₁S (h ▸ hiS)
        have hil₂ : i ≠ l₂ := fun h ↦ hl₂S (h ▸ hiS)
        rw [fig3_edgeDist_spoke_A, fig3_edgeDist_spoke_A]; simp [hil₁, hil₂]
      · obtain ⟨k, hkB, rfl⟩ := Finset.mem_image.mp hwB
        have hk_m : k ∈ maskToFinset m := by rwa [hm]
        have hbit : maskGet m k = true := (Finset.mem_filter.mp hk_m).2
        have hkeq := congrArg (· = true) (eq_of_list_map_eq hpat k (List.mem_finRange k))
        simp only [hbit, Bool.true_and, Bool.or_eq_true, beq_iff_eq] at hkeq
        rw [fig3_edgeDist_spoke_B, fig3_edgeDist_spoke_B]
        exact if_congr (eq_iff_iff.mp hkeq) rfl rfl
  have hsub : R.image (spokePat m) ⊆
      (dedupByPat (spokePat m) (List.finRange 8)).toFinset.image (spokePat m) := fun p hp ↦ by
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r, hr, heq⟩ := exists_mem_dedupByPat (spokePat m) (List.mem_finRange l)
    exact Finset.mem_image.mpr ⟨r, List.mem_toFinset.mpr hr, heq⟩
  have hR_le : R.card ≤ spokeDistinct m := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  have hSAR : SA.card + R.card = 8 :=
    (card_filter_add_card_filter_not Finset.univ (fun i : Fin 8 ↦ fig3A i ∈ S)).trans (by decide)
  have hpop : maskPopcount m = SB.card := by rw [← card_maskToFinset_eq_maskPopcount, hm]
  change maskPopcount m + (8 - spokeDistinct m) ≤ SA.card + SB.card; omega

/-- Every edge metric generator of `fig3Graph` ($\Omega$) has cardinality at least $5$. -/
theorem five_le_edgeMetricDim_fig3Graph : 5 ≤ fig3Graph.edgeMetricDim := by
  obtain ⟨S, hcard, hS⟩ := fig3Graph.exists_finset_card_eq_edgeMetricDim
  have hsp := fig3_spokeLowerBound_le_of_isEdgeMetricGenerator hS
  have hpart := (fig3_partition_erase_eight S).2
  have her : (S.erase 8).card ≤ S.card := Finset.card_erase_le
  have := spokeLowerBound_ge_five (finsetToMask (Finset.univ.filter fun k : Fin 8 ↦ fig3B k ∈ S))
  omega

/-- The edge metric dimension of `fig3Graph` ($\Omega$) is $\beta_e(\Omega) = 5$ (rather than
$7$). -/
theorem edgeMetricDim_fig3Graph : fig3Graph.edgeMetricDim = 5 := by
  refine le_antisymm ?_ five_le_edgeMetricDim_fig3Graph
  have hgen : fig3Graph.IsEdgeMetricGenerator
      (({3, 9, 10, 13, 14} : Finset (Fin 17)) : Set (Fin 17)) := by
    simpa using isEdgeMetricGenerator_fig3Graph_witness
  exact (fig3Graph.edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq (by decide)

/-- Counterexample to $\beta_e(\Omega) = 7$: `fig3Graph.edgeMetricDim ≠ 7`. -/
theorem edgeMetricDim_fig3Graph_ne_seven : fig3Graph.edgeMetricDim ≠ 7 := by
  rw [edgeMetricDim_fig3Graph]; decide

/-- The metric dimension of `fig3Graph` ($\Omega$) is $\beta(\Omega) = 5$. -/
theorem metricDim_fig3Graph : fig3Graph.metricDim = 5 :=
  le_antisymm
    (metricDim_le_length connected_fig3Graph (List.finRange 17) List.mem_finRange
      fig3Dist fig3Graph_connected_and_dist.2 [3, 9, 10, 13, 14] (by decide))
    (five_le_edgeMetricDim_fig3Graph.trans
      (connected_fig3Graph.edgeMetricDim_le_metricDim_of_isBipartite isBipartite_fig3Graph))

private def maskBList (m : Mask8) : List (Fin 17) :=
  ((List.finRange 8).filter (maskGet m)).map fig3B

private lemma mem_maskBList_iff (m : Mask8) (w : Fin 17) :
    w ∈ maskBList m ↔ w ∈ (maskToFinset m).image fig3B := by simp [maskBList, maskToFinset]

/-- Every vertex-edge dominant edge resolving set of `fig3Graph` ($\Omega$) has cardinality at
least $6$. -/
theorem six_le_veDomEdgeMetricDim_fig3Graph : 6 ≤ veDomEdgeMetricDim fig3Graph := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_veDomEdgeMetricDim fig3Graph
  by_contra hlt
  have hle5 : S.card ≤ 5 := by omega
  let SA := Finset.univ.filter (fun i : Fin 8 ↦ fig3A i ∈ S)
  let SB := Finset.univ.filter (fun k : Fin 8 ↦ fig3B k ∈ S)
  let m := finsetToMask SB
  have hm : maskToFinset m = SB := maskToFinset_finsetToMask SB
  have hpop : maskPopcount m = SB.card := by rw [← card_maskToFinset_eq_maskPopcount, hm]
  have h5 : 5 ≤ spokeLowerBound m := spokeLowerBound_ge_five m
  have hsp : spokeLowerBound m ≤ SA.card + SB.card :=
    fig3_spokeLowerBound_le_of_isEdgeMetricGenerator hS.2
  obtain ⟨hunion, hpart⟩ := fig3_partition_erase_eight S
  change SA.image fig3A ∪ SB.image fig3B = S.erase 8 at hunion
  change SA.card + SB.card = (S.erase 8).card at hpart
  have her_le : (S.erase 8).card ≤ S.card := Finset.card_erase_le
  have hsp_eq5 : spokeLowerBound m = 5 := by omega
  have her_eq : S.erase 8 = S :=
    Finset.eq_of_subset_of_card_le (Finset.erase_subset 8 S) (by omega)
  have hS_union : SA.image fig3A ∪ SB.image fig3B = S := hunion.trans her_eq
  have hcases_all : allMask8Pred (fun m' ↦ (spokeLowerBound m' != 5) ||
      (maskPopcount m' == 4) || (maskPopcount m' == 5)) = true := by decide
  have hcases_m := of_allMask8Pred hcases_all m
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, or_assoc] at hcases_m
  rcases hcases_m.resolve_left (not_not.mpr hsp_eq5) with hm4 | hm5
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (show SA.card = 1 by omega)
    have hS_set : (S : Set (Fin 17)) = {w : Fin 17 | w ∈ fig3A i :: maskBList m} := by
      rw [← hS_union, hi, ← hm]; ext w
      simp only [Finset.coe_union, Finset.image_singleton, Finset.coe_singleton, Set.mem_union,
        Set.mem_singleton_iff, Finset.mem_coe, ← mem_maskBList_iff, Set.mem_ofPred_eq,
        List.mem_cons]
    have hall4 : allMask8Pred (fun m' ↦ (spokeLowerBound m' != 5) || (maskPopcount m' != 4) ||
        (List.finRange 8).all fun j ↦
          !checkVEDom fig3Edges fig3Graph (fig3A j :: maskBList m')) = true := by decide
    have hiso := hS.1
    rw [hS_set, isIsolatingSet_of_list_iff fig3Edges mem_fig3Graph_edgeSet_iff] at hiso
    have hf := of_allMask8Pred hall4 m
    simp only [hsp_eq5, hm4, bne_self_eq_false, Bool.false_or, List.all_eq_true] at hf
    have hfi := hf i (List.mem_finRange i); simp [hiso] at hfi
  · have hSA0 : SA = ∅ := Finset.card_eq_zero.mp (by omega)
    have hS_set : (S : Set (Fin 17)) = {w : Fin 17 | w ∈ maskBList m} := by
      rw [← hS_union, hSA0, ← hm, Finset.image_empty, Finset.empty_union]
      ext w; exact (mem_maskBList_iff m w).symm
    have hall5 : allMask8Pred (fun m' ↦ (spokeLowerBound m' != 5) || (maskPopcount m' != 5) ||
        !checkVEDom fig3Edges fig3Graph (maskBList m')) = true := by decide
    have hiso := hS.1
    rw [hS_set, isIsolatingSet_of_list_iff fig3Edges mem_fig3Graph_edgeSet_iff] at hiso
    have hf := of_allMask8Pred hall5 m
    simp [hsp_eq5, hm5, hiso] at hf

/-- The vertex-edge dominant edge metric dimension of `fig3Graph` ($\Omega$) is
$\gamma_{emd}(\Omega) = 6$ (rather than $7$). -/
theorem veDomEdgeMetricDim_fig3Graph : veDomEdgeMetricDim fig3Graph = 6 := by
  refine le_antisymm ?_ six_le_veDomEdgeMetricDim_fig3Graph
  have hgen : IsVEDomEdgeGenerator fig3Graph
      (({3, 7, 9, 10, 13, 14} : Finset (Fin 17)) : Set (Fin 17)) := by
    simpa [-isVEDomEdgeGenerator_iff] using isVEDomEdgeGenerator_fig3Graph_witness
  exact (veDomEdgeMetricDim_le_of_isVEDomEdgeGenerator hgen).trans_eq (by decide)

/-- Counterexample to $\gamma_{emd}(\Omega) = 7$: `veDomEdgeMetricDim fig3Graph ≠ 7`. -/
theorem veDomEdgeMetricDim_fig3Graph_ne_seven : veDomEdgeMetricDim fig3Graph ≠ 7 := by
  rw [veDomEdgeMetricDim_fig3Graph]; decide

/-- The dominant metric dimension of `fig3Graph` ($\Omega$) is $\gamma_{md}(\Omega) = 6$. -/
theorem domMetricDim_fig3Graph : domMetricDim fig3Graph = 6 :=
  le_antisymm
    (domMetricDim_le_length connected_fig3Graph (List.finRange 17) List.mem_finRange
      fig3Dist fig3Graph_connected_and_dist.2 [3, 7, 9, 10, 13, 14] (by decide))
    (veDomEdgeMetricDim_fig3Graph.symm.trans_le
      (veDomEdgeMetricDim_le_domMetricDim_of_isBipartite connected_fig3Graph isBipartite_fig3Graph))

/-- On `fig3Graph` ($\Omega$), $\gamma_{md}(\Omega) = \gamma_{emd}(\Omega) = 6$. -/
theorem domMetricDim_eq_veDomEdgeMetricDim_fig3Graph :
    domMetricDim fig3Graph = veDomEdgeMetricDim fig3Graph := by
  rw [domMetricDim_fig3Graph, veDomEdgeMetricDim_fig3Graph]

private def fig3RimCovList (w : Fin 17) : List (Fin 17) :=
  ((List.finRange 8).map fig3B).filter fun r ↦ decide (r = w ∨ fig3Graph.Adj r w)

/-- The domination number of `fig3Graph` ($\Omega$) is $\gamma(\Omega) = 5$ (achieved by
`{0, 2, 4, 6, 8}` representing $\{a_1, a_3, a_5, a_7, b_0\}$, rather than $6$). -/
theorem dominationNumber_fig3Graph : fig3Graph.dominationNumber = 5 := by
  refine le_antisymm
    (dominationNumber_le_length (List.finRange 17) List.mem_finRange [0, 2, 4, 6, 8]
      (by decide)) ?_
  obtain ⟨S, hS, hcard⟩ := fig3Graph.exists_isDominatingSet_card_eq_dominationNumber
  by_contra hlt
  have hle4 : S.card ≤ 4 := by omega
  let rim : Finset (Fin 17) := ((List.finRange 8).map fig3B).toFinset
  have hrim_nodup : ((List.finRange 8).map fig3B).Nodup :=
    (List.nodup_finRange 8).map fig3B_injective
  have hrim_card : rim.card = 8 :=
    (List.toFinset_card_of_nodup hrim_nodup).trans (by decide)
  let cov (w : Fin 17) : Finset (Fin 17) := (fig3RimCovList w).toFinset
  have hcov_card : ∀ w : Fin 17, (cov w).card = (fig3RimCovList w).length := fun w ↦
    List.toFinset_card_of_nodup (hrim_nodup.filter _)
  have hsub : rim ⊆ S.biUnion cov := fun r hr ↦ by
    rw [Finset.mem_biUnion]
    have hrL : r ∈ (List.finRange 8).map fig3B := List.mem_toFinset.mp hr
    by_cases hrS : r ∈ S
    · exact ⟨r, hrS, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hrL, decide_eq_true (Or.inl rfl)⟩)⟩
    · obtain ⟨w, hwS, hadj⟩ := hS r hrS
      exact ⟨w, hwS, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hrL, decide_eq_true (Or.inr hadj)⟩)⟩
  have hcov_le : ∀ w : Fin 17, (fig3RimCovList w).length ≤ 2 := by decide
  have hcov_lt : ∀ w : Fin 17, 8 ≤ w.val → (fig3RimCovList w).length ≤ 1 := by decide
  have hall_lt8 : ∀ w ∈ S, w.val < 8 := fun w hwS ↦ by
    by_contra hge8
    have h1 : (cov w).card ≤ 1 := (hcov_card w).trans_le (hcov_lt w (by omega))
    have hsum : ∑ u ∈ S, (cov u).card = (cov w).card + ∑ u ∈ S.erase w, (cov u).card :=
      (Finset.add_sum_erase S (fun u ↦ (cov u).card) hwS).symm
    have her_sum : ∑ u ∈ S.erase w, (cov u).card ≤ (S.erase w).card * 2 :=
      (Finset.sum_le_sum fun u _ ↦ (hcov_card u).trans_le (hcov_le u)).trans_eq (by simp)
    have her_card : (S.erase w).card + 1 = S.card := Finset.card_erase_add_one hwS
    have hbi : rim.card ≤ ∑ u ∈ S, (cov u).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    omega
  let Aset : Finset (Fin 17) := (Finset.univ : Finset (Fin 8)).image fig3A
  have hA_card : Aset.card = 8 :=
    (Finset.card_image_of_injective _ fig3A_injective).trans (by decide)
  have hne : (Aset \ S).Nonempty := Finset.nonempty_of_ne_empty fun hemp ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨u, hu⟩ := hne
  obtain ⟨u_idx, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hu).1
  obtain ⟨w, hwS, hadj⟩ := hS (fig3A u_idx) (Finset.mem_sdiff.mp hu).2
  have hadj_ge8 : ∀ (idx : Fin 8) (z : Fin 17), fig3Graph.Adj (fig3A idx) z → 8 ≤ z.val := by
    decide
  have := hadj_ge8 u_idx w hadj
  have := hall_lt8 w hwS
  omega

end Fig3Graph

/-! ### 6. Non-Tree Bipartite Graph $\Pi$ (`fig4Graph`, 6 Vertices, 8 Edges) and Classification -/

section Fig4Graph

/-- The 6-vertex non-tree bipartite graph $\Pi$ on `Fin 6` (isomorphic to $K_{4,2}$), joining
$\{0, 1, 2, 3\}$ ($a_1, a_2, a_3, a_4$) completely to $\{4, 5\}$ ($b_1, b_2$). -/
def fig4Graph : SimpleGraph (Fin 6) where
  Adj u v := (u.val < 4 && 4 ≤ v.val) || (4 ≤ u.val && v.val < 4)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance instDecidableRelFig4GraphAdj : DecidableRel fig4Graph.Adj :=
  fun _ _ ↦ inferInstanceAs <| Decidable (_ = true)

/-- Explicit graph isomorphism identifying `fig4Graph` ($\Pi$) with
`completeBipartiteGraph (Fin 4) (Fin 2)` ($K_{4,2}$). -/
def fig4GraphIsoCompleteBipartite : fig4Graph ≃g completeBipartiteGraph (Fin 4) (Fin 2) where
  toFun i := if h : i.val < 4 then Sum.inl ⟨i.val, h⟩ else Sum.inr ⟨i.val - 4, by omega⟩
  invFun
    | Sum.inl a => ⟨a.val, by omega⟩
    | Sum.inr b => ⟨4 + b.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
  right_inv x := by
    cases x with
    | inl a => simp [a.isLt]
    | inr b =>
      have hnot : ¬ (4 + b.val < 4) := by omega
      simp only [hnot, ↓reduceDIte, Sum.inr.injEq]; exact Fin.ext (by dsimp; omega)
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    split_ifs <;> simp [completeBipartiteGraph_adj, fig4Graph] <;> omega

private def fig4Dist (u v : Fin 6) : ℕ :=
  if u = v then 0 else if decide (fig4Graph.Adj u v) then 1 else 2

private def fig4EdgePairs : List (Fin 6 × Fin 6) :=
  [(0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5)]

private def fig4DirEdges : List (Fin 6 × Fin 6) :=
  fig4EdgePairs.flatMap fun p ↦ [p, (p.2, p.1)]

private def fig4Edges : List (Sym2 (Fin 6)) :=
  fig4EdgePairs.map fun p ↦ s(p.1, p.2)

private lemma fig4Graph_connected_and_dist :
    fig4Graph.Connected ∧ ∀ u v : Fin 6, fig4Graph.dist u v = fig4Dist u v :=
  connected_and_dist_of_validDistSpec (List.finRange 6) List.mem_finRange fig4DirEdges
    (by decide) fig4Dist (by decide)

/-- The graph `fig4Graph` ($\Pi$) is connected. -/
theorem connected_fig4Graph : fig4Graph.Connected := fig4Graph_connected_and_dist.1

private lemma mem_fig4Graph_edgeSet_iff (e : Sym2 (Fin 6)) :
    e ∈ fig4Graph.edgeSet ↔ e ∈ fig4Edges := by
  induction e using Sym2.ind with
  | _ x y => change fig4Graph.Adj x y ↔ s(x, y) ∈ fig4Edges; revert x y; decide

/-- Explicit bipartition of `fig4Graph` into $\{0, 1, 2, 3\}$ and $\{4, 5\}$. -/
theorem isBipartiteWith_fig4Graph :
    fig4Graph.IsBipartiteWith {v : Fin 6 | v.val < 4} {v : Fin 6 | 4 ≤ v.val} := by
  refine ⟨Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by simp only [Set.mem_ofPred_eq] at hv₁ hv₂; omega,
    ?_⟩
  have hadj : ∀ u w : Fin 6, fig4Graph.Adj u w →
      (u.val < 4 ∧ 4 ≤ w.val) ∨ (4 ≤ u.val ∧ w.val < 4) := by decide
  intro u w h; exact hadj u w h

/-- The graph `fig4Graph` ($\Pi$) is bipartite. -/
theorem isBipartite_fig4Graph : fig4Graph.IsBipartite := isBipartiteWith_fig4Graph.isBipartite

/-- The graph `fig4Graph` ($\Pi$) is not a tree. -/
theorem not_isTree_fig4Graph : ¬ fig4Graph.IsTree :=
  not_isTree_of_two_common_neighbors (u := 0) (v := 1) (w₁ := 4) (w₂ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The edge metric dimension of `fig4Graph` ($\Pi$) is $\beta_e(\Pi) = 4$. -/
theorem edgeMetricDim_fig4Graph : fig4Graph.edgeMetricDim = 4 := by
  obtain ⟨S, hcard, hS⟩ := fig4Graph.exists_finset_card_eq_edgeMetricDim
  refine le_antisymm
    (edgeMetricDim_le_length connected_fig4Graph fig4Edges mem_fig4Graph_edgeSet_iff
      fig4Dist fig4Graph_connected_and_dist.2 [0, 1, 2, 4] (by decide))
    ((four_le_card_of_no_triple (by decide) (fun _ _ h hA ↦ hA.mono h)
      (isEdgeMetricGenerator_of_list_iff connected_fig4Graph fig4Edges mem_fig4Graph_edgeSet_iff
        fig4Dist fig4Graph_connected_and_dist.2) (by decide) hS).trans_eq hcard)

/-- The metric dimension of `fig4Graph` ($\Pi$) is $\beta(\Pi) = 4$. -/
theorem metricDim_fig4Graph : fig4Graph.metricDim = 4 :=
  le_antisymm
    (metricDim_le_length connected_fig4Graph (List.finRange 6) List.mem_finRange
      fig4Dist fig4Graph_connected_and_dist.2 [0, 1, 2, 4] (by decide))
    (edgeMetricDim_fig4Graph.symm.trans_le
      (connected_fig4Graph.edgeMetricDim_le_metricDim_of_isBipartite isBipartite_fig4Graph))

/-- The dominant metric dimension of `fig4Graph` ($\Pi$) is $\gamma_{md}(\Pi) = 4$. -/
theorem domMetricDim_fig4Graph : domMetricDim fig4Graph = 4 :=
  le_antisymm
    (domMetricDim_le_length connected_fig4Graph (List.finRange 6) List.mem_finRange
      fig4Dist fig4Graph_connected_and_dist.2 [0, 1, 2, 4] (by decide))
    (metricDim_fig4Graph.symm.trans_le (metricDim_le_domMetricDim fig4Graph))

/-- The vertex-edge dominant edge metric dimension of `fig4Graph` ($\Pi$) is
$\gamma_{emd}(\Pi) = 4$. -/
theorem veDomEdgeMetricDim_fig4Graph : veDomEdgeMetricDim fig4Graph = 4 :=
  le_antisymm
    ((veDomEdgeMetricDim_le_domMetricDim_of_isBipartite connected_fig4Graph
      isBipartite_fig4Graph).trans_eq domMetricDim_fig4Graph)
    (edgeMetricDim_fig4Graph.symm.trans_le (edgeMetricDim_le_veDomEdgeMetricDim fig4Graph))

/-- Equality $\gamma_{md}(\Pi) = \gamma_{emd}(\Pi)$ on `fig4Graph`. -/
theorem domMetricDim_eq_veDomEdgeMetricDim_fig4Graph :
    domMetricDim fig4Graph = veDomEdgeMetricDim fig4Graph := by
  rw [domMetricDim_fig4Graph, veDomEdgeMetricDim_fig4Graph]

/-- Complete classification of achievable comparison regimes between $\gamma_{emd}$ and
$\gamma_{md}$ on finite connected non-tree bipartite graphs:
- strict inequality $\gamma_{emd}(G) < \gamma_{md}(G)$ occurs (witnessed by `fig2Graph`, $3 < 4$),
- equality $\gamma_{emd}(G) = \gamma_{md}(G)$ occurs (witnessed by `fig4Graph`, $4 = 4$, and
  `fig3Graph`, $6 = 6$), and
- strict reverse inequality $\gamma_{md}(G) < \gamma_{emd}(G)$ never occurs. -/
theorem nonTree_bipartite_comparison_regimes :
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ ¬ G.IsTree ∧ veDomEdgeMetricDim G < domMetricDim G) ∧
    (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ ¬ G.IsTree ∧ veDomEdgeMetricDim G = domMetricDim G) ∧
    ¬ (∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ ¬ G.IsTree ∧ domMetricDim G < veDomEdgeMetricDim G) :=
  ⟨⟨Fin 10, inferInstance, fig2Graph, connected_fig2Graph, isBipartite_fig2Graph,
      not_isTree_fig2Graph, veDomEdgeMetricDim_lt_domMetricDim_fig2Graph⟩,
    ⟨Fin 6, inferInstance, fig4Graph, connected_fig4Graph, isBipartite_fig4Graph,
      not_isTree_fig4Graph, domMetricDim_eq_veDomEdgeMetricDim_fig4Graph.symm⟩,
    fun ⟨_, _, _, hconn, hbip, _, hlt⟩ ↦
      (veDomEdgeMetricDim_le_domMetricDim_of_isBipartite hconn hbip).not_gt hlt⟩

end Fig4Graph

end Papers.arxiv_2211_09327
