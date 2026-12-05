module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Approximate Max-Flow Min-Multicut on Bounded Treewidth Graphs

This module defines the mathematical objects from *Approximate Max-Flow Min-Multicut Theorem for
Graphs of Bounded Treewidth* (`arXiv:2211.06267`, Sections 1–6):

* Weighted shortest-path distances (`weightedDist`, `setDist`) taking values in `WithTop ℝ` so
  unreachable vertices have distance `⊤`, together with metric balls (`ball`), cut edges
  (`edgeCut`), cut capacity (`cutCap`), edge volume (`edgeVol`), and region-growing volumes
  (`ballVolPrime`, `ballVol`, `ballCutCap`).
* Multicommodity flows (`TerminalPath`, `IsFeasibleMultiflow`, `multiflowValue`), multicuts
  (`IsMulticut`), fractional multicuts (`IsFractionalMulticut`), small-diameter decompositions
  (`IsSmallDiameterDecomp`), and Conjecture 1 (`kMinorFreeMultiflowMulticutGapConjecture`,
  `main.tex:216-218`) on canonical `SimpleGraph.IsMinor`.
* Graphs of width `r` (`WidthDecomposition`, `HasWidthLe`, `main.tex:360-363`), together with
  rooted-tree ancestry, levels, subtrees, and bag-separator lemmas.
-/

public section

namespace Papers.arxiv_2211_06267

open SimpleGraph

section WeightedDistance

variable {V : Type*}

/-- Nonnegativity predicate for edge weights on a simple graph `G`. -/
def IsNonnegEdgeWeight (G : SimpleGraph V) (w : Sym2 V → ℝ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w s(u, v)

/-- Characterization of `IsNonnegEdgeWeight`. -/
theorem isNonnegEdgeWeight_iff {G : SimpleGraph V} {w : Sym2 V → ℝ} :
    IsNonnegEdgeWeight G w ↔ ∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ w s(u, v) := by
  rfl

/-- Applying `IsNonnegEdgeWeight` to an adjacent pair. -/
theorem IsNonnegEdgeWeight.apply {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsNonnegEdgeWeight G w) {u v : V} (hadj : G.Adj u v) : 0 ≤ w s(u, v) :=
  hw hadj

/-- Vertex-induced subgraph of `G` on a subset `U` kept on the same ambient vertex type `V`.
Vertices outside `U` are isolated, preserving ambient edge weight functions without transport. -/
def restrictGraph (G : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj u v := u ∈ U ∧ v ∈ U ∧ G.Adj u v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.2.2⟩

/-- Adjacency characterization for `restrictGraph`. -/
lemma restrictGraph_adj {G : SimpleGraph V} {U : Set V} {u v : V} :
    (restrictGraph G U).Adj u v ↔ u ∈ U ∧ v ∈ U ∧ G.Adj u v := by
  rfl

/-- `restrictGraph G U` is a subgraph of `G`. -/
theorem restrictGraph_le (G : SimpleGraph V) (U : Set V) : restrictGraph G U ≤ G :=
  fun _ _ h ↦ h.2.2

/-- Monotonicity of `restrictGraph` in the vertex subset. -/
@[gcongr]
theorem restrictGraph_mono {G : SimpleGraph V} {U₁ U₂ : Set V} (h : U₁ ⊆ U₂) :
    restrictGraph G U₁ ≤ restrictGraph G U₂ :=
  fun _ _ hadj ↦ ⟨h hadj.1, h hadj.2.1, hadj.2.2⟩

/-- `restrictGraph` preserves nonnegativity of edge weights. -/
theorem IsNonnegEdgeWeight.restrictGraph {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : IsNonnegEdgeWeight G w) (U : Set V) :
    IsNonnegEdgeWeight (restrictGraph G U) w :=
  fun _ _ h ↦ hw h.2.2

/-- Every vertex on a walk in `restrictGraph G U` starting in `U` lies in `U`. -/
theorem mem_of_mem_walk_support_restrictGraph {G : SimpleGraph V} {U : Set V}
    {u v : V} (p : (restrictGraph G U).Walk u v) (hu : u ∈ U) :
    ∀ w ∈ p.support, w ∈ U := by
  induction p with
  | nil =>
    intro w hw
    simp only [Walk.support_nil, List.mem_singleton] at hw
    rwa [hw]
  | cons hadj _ ih =>
    intro w hw
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact hadj.1
    · exact ih hadj.2.1 w hw

/-- A walk in `G` whose support lies in `U` lifts to a walk in `restrictGraph G U` with the same
edges and hence the same weighted length. -/
def walkToRestrictGraph {G : SimpleGraph V} {U : Set V} :
    ∀ {u v : V} (p : G.Walk u v), (∀ w ∈ p.support, w ∈ U) → (restrictGraph G U).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hU =>
    have hu : _ ∈ U := hU _ (by simp)
    have hv : _ ∈ U := hU _ (by simp)
    .cons (restrictGraph_adj.mpr ⟨hu, hv, hadj⟩)
      (walkToRestrictGraph q fun w hw ↦ hU w (by simp [hw]))

/-- Lifting a walk to `restrictGraph` preserves its weighted length. -/
@[simp]
theorem walkLength_walkToRestrictGraph {G : SimpleGraph V} {U : Set V} (l : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) (hU : ∀ w ∈ p.support, w ∈ U) :
    walkLength l (walkToRestrictGraph p hU) = walkLength l p := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [walkToRestrictGraph, walkLength_cons]
    rw [ih]

/-- Weighted shortest-path distance in `G` taking values in `WithTop ℝ`, with `⊤` for unreachable
pairs. Reuses `SimpleGraph.vertexDist` on reachable pairs so unreachable pairs never collapse to
`0`. -/
noncomputable def weightedDist (G : SimpleGraph V) (l : Sym2 V → ℝ) (u v : V) : WithTop ℝ := by
  classical
  exact if G.Reachable u v then (vertexDist G l u v : WithTop ℝ) else ⊤

/-- On reachable pairs, `weightedDist` coincides with `SimpleGraph.vertexDist`. -/
theorem weightedDist_of_reachable {G : SimpleGraph V} {l : Sym2 V → ℝ} {u v : V}
    (hr : G.Reachable u v) : weightedDist G l u v = (vertexDist G l u v : WithTop ℝ) := by
  classical
  simp [weightedDist, hr]

/-- On unreachable pairs, `weightedDist` equals `⊤`. -/
theorem weightedDist_of_not_reachable {G : SimpleGraph V} {l : Sym2 V → ℝ} {u v : V}
    (hr : ¬ G.Reachable u v) : weightedDist G l u v = ⊤ := by
  classical
  simp [weightedDist, hr]

/-- `weightedDist` is finite iff the endpoints are reachable. -/
theorem weightedDist_ne_top_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {u v : V} :
    weightedDist G l u v ≠ ⊤ ↔ G.Reachable u v := by
  classical
  by_cases hr : G.Reachable u v
  · simp [weightedDist, hr]
  · simp [weightedDist, hr]

/-- `weightedDist` is bounded by a finite real `t` iff `u` and `v` are reachable with
`vertexDist G l u v ≤ t`. -/
theorem weightedDist_le_coe_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {u v : V} {t : ℝ} :
    weightedDist G l u v ≤ (t : WithTop ℝ) ↔ G.Reachable u v ∧ vertexDist G l u v ≤ t := by
  classical
  by_cases hr : G.Reachable u v
  · simp [weightedDist, hr]
  · simp [weightedDist, hr]

/-- `weightedDist` is strictly less than a finite real `t` iff `u` and `v` are reachable with
`vertexDist G l u v < t`. -/
theorem weightedDist_lt_coe_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {u v : V} {t : ℝ} :
    weightedDist G l u v < (t : WithTop ℝ) ↔ G.Reachable u v ∧ vertexDist G l u v < t := by
  classical
  by_cases hr : G.Reachable u v
  · simp [weightedDist, hr]
  · simp [weightedDist, hr]

/-- Every walk gives an upper bound on `weightedDist`. -/
theorem weightedDist_le_walkLength {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {u v : V} (p : G.Walk u v) :
    weightedDist G l u v ≤ (walkLength l p : WithTop ℝ) := by
  rw [weightedDist_of_reachable ⟨p⟩]
  exact WithTop.coe_le_coe.mpr (vertexDist_le hl p)

/-- Nonnegativity of `weightedDist`. -/
theorem weightedDist_nonneg {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (u v : V) :
    (0 : WithTop ℝ) ≤ weightedDist G l u v := by
  by_cases hr : G.Reachable u v
  · rw [weightedDist_of_reachable hr]
    exact WithTop.coe_le_coe.mpr (vertexDist_nonneg hl u v)
  · rw [weightedDist_of_not_reachable hr]
    exact le_top

/-- Distance from a vertex to itself is `0`. -/
@[simp]
theorem weightedDist_self {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (u : V) :
    weightedDist G l u u = 0 := by
  rw [weightedDist_of_reachable Reachable.rfl, vertexDist_self hl u]
  rfl

/-- Symmetry of `weightedDist`. -/
theorem weightedDist_comm (G : SimpleGraph V) (l : Sym2 V → ℝ) (u v : V) :
    weightedDist G l u v = weightedDist G l v u := by
  by_cases hr : G.Reachable u v
  · rw [weightedDist_of_reachable hr, weightedDist_of_reachable hr.symm, vertexDist_comm]
  · have hr' : ¬ G.Reachable v u := fun h ↦ hr h.symm
    rw [weightedDist_of_not_reachable hr, weightedDist_of_not_reachable hr']

/-- Distance across an edge is at most its length. -/
theorem weightedDist_adj_le {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {u v : V} (h : G.Adj u v) :
    weightedDist G l u v ≤ (l s(u, v) : WithTop ℝ) := by
  rw [weightedDist_of_reachable h.reachable]
  exact WithTop.coe_le_coe.mpr (vertexDist_adj_le hl h)

/-- Triangle inequality for `weightedDist` across all vertices (including unreachable ones). -/
theorem weightedDist_triangle {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (u v w : V) :
    weightedDist G l u w ≤ weightedDist G l u v + weightedDist G l v w := by
  by_cases h1 : G.Reachable u v
  · by_cases h2 : G.Reachable v w
    · rw [weightedDist_of_reachable (h1.trans h2), weightedDist_of_reachable h1,
        weightedDist_of_reachable h2, ← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (vertexDist_triangle hl h1 h2)
    · rw [weightedDist_of_not_reachable h2, add_top]; exact le_top
  · rw [weightedDist_of_not_reachable h1, top_add]; exact le_top

/-- Mapping a walk along a subgraph inclusion preserves its weighted length. -/
theorem walkLength_map_ofLE {H G : SimpleGraph V} (hHG : H ≤ G) (l : Sym2 V → ℝ)
    {u v : V} (p : H.Walk u v) :
    walkLength l (p.map (Hom.ofLE hHG)) = walkLength l p := by
  induction p with
  | nil => rfl
  | cons hadj q ih => simp only [Walk.map_cons, walkLength_cons, Hom.ofLE_apply, ih]

/-- Subgraph antitonicity of `weightedDist`: removing edges cannot shorten distances. -/
theorem weightedDist_anti [Finite V] {H G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hHG : H ≤ G) (hl : IsNonnegEdgeWeight G l) (u v : V) :
    weightedDist G l u v ≤ weightedDist H l u v := by
  by_cases hr : H.Reachable u v
  · have hrG : G.Reachable u v := hr.mono hHG
    rw [weightedDist_of_reachable hrG, weightedDist_of_reachable hr]
    refine WithTop.coe_le_coe.mpr ?_
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist (fun a b hab ↦ hl (hHG hab)) hr
    exact (vertexDist_le hl (p.map (Hom.ofLE hHG))).trans_eq
      ((walkLength_map_ofLE hHG l p).trans hp)
  · rw [weightedDist_of_not_reachable hr]; exact le_top

/-- On a finite graph with nonnegative edge lengths, `weightedDist G l u v ≤ t` iff there exists
a walk from `u` to `v` of length at most `t`. -/
theorem weightedDist_le_coe_iff_exists_walk [Finite V] {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {u v : V} {t : ℝ} :
    weightedDist G l u v ≤ (t : WithTop ℝ) ↔ ∃ p : G.Walk u v, walkLength l p ≤ t := by
  constructor
  · intro h
    rw [weightedDist_le_coe_iff] at h
    obtain ⟨p, -, hp⟩ := exists_isPath_walkLength_eq_vertexDist hl h.1
    exact ⟨p, hp.le.trans h.2⟩
  · rintro ⟨p, hp⟩
    exact (weightedDist_le_walkLength hl p).trans (WithTop.coe_le_coe.mpr hp)

/-- Shortest-path distance from a finite vertex set `S` to a vertex `v` in `G`. Equals `⊤` when
`S` is empty or `v` is unreachable from `S`. -/
noncomputable def setDist (G : SimpleGraph V) (l : Sym2 V → ℝ) (S : Finset V) (v : V) :
    WithTop ℝ :=
  S.inf (fun u ↦ weightedDist G l u v)

/-- `setDist` to an empty set is `⊤`. -/
@[simp]
theorem setDist_empty (G : SimpleGraph V) (l : Sym2 V → ℝ) (v : V) :
    setDist G l ∅ v = ⊤ := by
  simp [setDist]

/-- `setDist` from a singleton `{u}` equals `weightedDist G l u v`. -/
@[simp]
theorem setDist_singleton (G : SimpleGraph V) (l : Sym2 V → ℝ) (u v : V) :
    setDist G l {u} v = weightedDist G l u v := by
  simp [setDist]

/-- Every `u ∈ S` gives an upper bound `setDist G l S v ≤ weightedDist G l u v`. -/
theorem setDist_le_of_mem {G : SimpleGraph V} {l : Sym2 V → ℝ} {S : Finset V} {u : V}
    (hu : u ∈ S) (v : V) : setDist G l S v ≤ weightedDist G l u v :=
  Finset.inf_le hu

/-- `setDist` is nonnegative for nonnegative edge weights. -/
theorem setDist_nonneg {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (S : Finset V) (v : V) :
    (0 : WithTop ℝ) ≤ setDist G l S v :=
  Finset.le_inf fun u _ ↦ weightedDist_nonneg hl u v

/-- Every vertex in `S` has distance `0` from `S`. -/
theorem setDist_eq_zero_of_mem {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) {S : Finset V} {v : V} (hv : v ∈ S) :
    setDist G l S v = 0 :=
  le_antisymm ((setDist_le_of_mem hv v).trans_eq (weightedDist_self hl v))
    (setDist_nonneg hl S v)

/-- `setDist` is antitonic in the center set `S`. -/
theorem setDist_anti_set {G : SimpleGraph V} {l : Sym2 V → ℝ} {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) (v : V) : setDist G l S₂ v ≤ setDist G l S₁ v :=
  Finset.inf_mono h

/-- `setDist` is antitonic in the graph `G`. -/
theorem setDist_anti_graph [Finite V] {H G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hHG : H ≤ G) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (v : V) :
    setDist G l S v ≤ setDist H l S v :=
  Finset.le_inf fun u hu ↦ (setDist_le_of_mem hu v).trans (weightedDist_anti hHG hl u v)

/-- Finite upper bound characterization for `setDist`: since `S` is finite and `t < ⊤`,
`setDist G l S v ≤ t` iff some `u ∈ S` satisfies `weightedDist G l u v ≤ t`. -/
theorem setDist_le_coe_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {S : Finset V} {v : V} {t : ℝ} :
    setDist G l S v ≤ (t : WithTop ℝ) ↔ ∃ u ∈ S, weightedDist G l u v ≤ (t : WithTop ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [setDist]
  | insert a s _ ih =>
    simp only [setDist, Finset.inf_insert, min_le_iff, Finset.mem_insert, exists_eq_or_imp]
    exact or_congr_right ih

/-- If `setDist G l S v ≠ ⊤`, it is attained by some `u ∈ S`. -/
theorem exists_mem_weightedDist_eq_setDist {G : SimpleGraph V} {l : Sym2 V → ℝ}
    {S : Finset V} {v : V} (h : setDist G l S v ≠ ⊤) :
    ∃ u ∈ S, weightedDist G l u v = setDist G l S v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (h (setDist_empty G l v)).elim
  | insert a s _ ih =>
    simp only [setDist, Finset.inf_insert] at h ⊢
    rcases le_total (weightedDist G l a v) (s.inf fun u ↦ weightedDist G l u v) with hle | hle
    · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
      rw [inf_eq_left.mpr hle]
    · have hs : setDist G l s v ≠ ⊤ := by
        intro htop
        rw [inf_eq_right.mpr hle] at h
        exact h htop
      obtain ⟨u, hu, hu_eq⟩ := ih hs
      refine ⟨u, Finset.mem_insert_of_mem hu, ?_⟩
      rw [inf_eq_right.mpr hle, hu_eq, setDist]

/-- Triangle inequality for `setDist` along an edge or general pair. -/
theorem setDist_triangle {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (S : Finset V) (u v : V) :
    setDist G l S v ≤ setDist G l S u + weightedDist G l u v := by
  by_cases hu : setDist G l S u = ⊤
  · rw [hu, top_add]; exact le_top
  · obtain ⟨w, hw, hweq⟩ := exists_mem_weightedDist_eq_setDist hu
    rw [← hweq]
    exact (setDist_le_of_mem hw v).trans (weightedDist_triangle hl w u v)

/-- Adjacent vertices differ in `setDist` by at most the edge length. -/
theorem setDist_adj_le {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (S : Finset V) {u v : V} (hadj : G.Adj u v) :
    setDist G l S v ≤ setDist G l S u + (l s(u, v) : WithTop ℝ) :=
  (setDist_triangle hl S u v).trans (add_le_add le_rfl (weightedDist_adj_le hl hadj))

end WeightedDistance

section BallsAndVolumes

variable {V : Type*}

/-- Total capacity `c(E') = ∑_{e ∈ E'} c(e)` of a finite set of edges (`main.tex:235`). -/
def cutCap (c : Sym2 V → ℝ) (E' : Finset (Sym2 V)) : ℝ :=
  ∑ e ∈ E', c e

/-- Expansion of `cutCap` as a finite sum over `E'`. -/
theorem cutCap_eq_sum (c : Sym2 V → ℝ) (E' : Finset (Sym2 V)) :
    cutCap c E' = ∑ e ∈ E', c e := by
  rfl

/-- Nonnegativity of `cutCap` when `c ≥ 0` on `E'`. -/
theorem cutCap_nonneg {c : Sym2 V → ℝ} {E' : Finset (Sym2 V)}
    (hc : ∀ e ∈ E', 0 ≤ c e) : 0 ≤ cutCap c E' :=
  Finset.sum_nonneg hc

/-- Subadditivity of `cutCap` over unions. -/
theorem cutCap_union_le [DecidableEq V] {c : Sym2 V → ℝ} {E₁ E₂ : Finset (Sym2 V)}
    (hc : ∀ e ∈ E₁ ∪ E₂, 0 ≤ c e) :
    cutCap c (E₁ ∪ E₂) ≤ cutCap c E₁ + cutCap c E₂ := by
  unfold cutCap
  have h1 := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := c)
  have h2 : 0 ≤ ∑ e ∈ E₁ ∩ E₂, c e :=
    Finset.sum_nonneg fun e he ↦ hc e (Finset.mem_union_left _ (Finset.mem_inter.mp he).1)
  linarith

/-- Single-edge contribution to `Vol'_G(S, t)` (`main.tex:281-285`):
* `c(u, v) * l(u, v)` if both `u, v ∈ B_G(S, t)`,
* `c(u, v) * (t - d_G(S, u))` if `u ∈ B_G(S, t)` and `v ∉ B_G(S, t)` (or symmetrically),
* `0` if neither endpoint lies in `B_G(S, t)`. -/
noncomputable def edgeVolContrib (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) :
    Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦
    let du := setDist G l S u
    let dv := setDist G l S v
    if max du dv ≤ (t : WithTop ℝ) then c s(u, v) * l s(u, v)
    else if min du dv ≤ (t : WithTop ℝ) then c s(u, v) * (t - (min du dv).untopD 0)
    else 0,
    fun u v ↦ by simp only [max_comm, min_comm, Sym2.eq_swap]⟩

/-- Evaluation of `edgeVolContrib` on `s(u, v)`. -/
theorem edgeVolContrib_mk (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ)
    (u v : V) :
    edgeVolContrib G c l S t s(u, v) =
      if max (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) then c s(u, v) * l s(u, v)
      else if min (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) then
        c s(u, v) * (t - (min (setDist G l S u) (setDist G l S v)).untopD 0)
      else 0 := by
  rfl

/-- Every edge contributes a nonnegative amount at most `c(e) * l(e)` to `Vol'_G(S, t)`. -/
theorem edgeVolContrib_nonneg_and_le {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (t : ℝ)
    {u v : V} (hadj : G.Adj u v) :
    0 ≤ edgeVolContrib G c l S t s(u, v) ∧
      edgeVolContrib G c l S t s(u, v) ≤ c s(u, v) * l s(u, v) := by
  rw [edgeVolContrib_mk]
  set du := setDist G l S u
  set dv := setDist G l S v
  have hc0 : 0 ≤ c s(u, v) := hc hadj
  have hl0 : 0 ≤ l s(u, v) := hl hadj
  split_ifs with hmax hmin
  · exact ⟨mul_nonneg hc0 hl0, le_rfl⟩
  · have hmin_ne : min du dv ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hmin
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hmin_ne
    have hat : a ≤ t := by
      rw [← ha] at hmin
      exact WithTop.coe_le_coe.mp hmin
    have hmax_le : max du dv ≤ min du dv + (l s(u, v) : WithTop ℝ) := by
      rcases le_total du dv with hle | hle
      · rw [max_eq_right hle, min_eq_left hle]
        exact setDist_adj_le hl S hadj
      · rw [max_eq_left hle, min_eq_right hle, Sym2.eq_swap]
        exact setDist_adj_le hl S hadj.symm
    have ht_lt : (t : WithTop ℝ) < max du dv := lt_of_not_ge hmax
    have ht_lt_add : t < a + l s(u, v) := by
      have h1 : (t : WithTop ℝ) < ((a + l s(u, v) : ℝ) : WithTop ℝ) := by
        rw [WithTop.coe_add, ha]
        exact lt_of_lt_of_le ht_lt hmax_le
      exact WithTop.coe_lt_coe.mp h1
    rw [← ha, WithTop.untopD_coe]
    constructor
    · exact mul_nonneg hc0 (sub_nonneg.mpr hat)
    · exact mul_le_mul_of_nonneg_left (by linarith) hc0
  · exact ⟨le_rfl, mul_nonneg hc0 hl0⟩

section FiniteBalls

variable [Fintype V]

/-- The closed ball `B_G(S, t) = {v ∈ V | d_G(S, v) ≤ t}` of radius `t` around `S` in `G`
(`main.tex:238-240, 276`). -/
noncomputable def ball (G : SimpleGraph V) (l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ setDist G l S v ≤ (t : WithTop ℝ))

/-- Membership characterization for `ball`. -/
theorem mem_ball_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {S : Finset V} {t : ℝ} {v : V} :
    v ∈ ball G l S t ↔ setDist G l S v ≤ (t : WithTop ℝ) := by
  classical
  simp [ball]

/-- Monotonicity of `ball` in radius `t`. -/
theorem ball_mono_radius {G : SimpleGraph V} {l : Sym2 V → ℝ} (S : Finset V) {t₁ t₂ : ℝ}
    (h : t₁ ≤ t₂) : ball G l S t₁ ⊆ ball G l S t₂ := by
  intro v hv
  rw [mem_ball_iff] at hv ⊢
  exact hv.trans (WithTop.coe_le_coe.mpr h)

/-- Monotonicity of `ball` in center set `S`. -/
theorem ball_mono_set {G : SimpleGraph V} {l : Sym2 V → ℝ} {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) (t : ℝ) : ball G l S₁ t ⊆ ball G l S₂ t := by
  intro v hv
  rw [mem_ball_iff] at hv ⊢
  exact (setDist_anti_set h v).trans hv

/-- Monotonicity of `ball` in the graph `G`. -/
theorem ball_mono_graph {H G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hHG : H ≤ G) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (t : ℝ) :
    ball H l S t ⊆ ball G l S t := by
  intro v hv
  rw [mem_ball_iff] at hv ⊢
  exact (setDist_anti_graph hHG hl S v).trans hv

/-- For `t ≥ 0`, the center set `S` is contained in `ball G l S t`. -/
theorem subset_ball_of_nonneg {G : SimpleGraph V} {l : Sym2 V → ℝ}
    (hl : IsNonnegEdgeWeight G l) (S : Finset V) {t : ℝ} (ht : 0 ≤ t) :
    S ⊆ ball G l S t := by
  intro v hv
  rw [mem_ball_iff, setDist_eq_zero_of_mem hl hv]
  exact WithTop.coe_le_coe.mpr ht

/-- For `S ⊆ U`, every vertex of `ball (restrictGraph G U) l S t` lies in `U`. -/
theorem ball_restrictGraph_subset {G : SimpleGraph V} {l : Sym2 V → ℝ}
    {U : Set V} {S : Finset V} (hSU : (S : Set V) ⊆ U) (t : ℝ) :
    (ball (restrictGraph G U) l S t : Set V) ⊆ U := by
  intro v hv
  rw [Finset.mem_coe, mem_ball_iff, setDist_le_coe_iff] at hv
  obtain ⟨u, huS, huv⟩ := hv
  rw [weightedDist_le_coe_iff] at huv
  obtain ⟨p⟩ := huv.1
  exact mem_of_mem_walk_support_restrictGraph p (hSU huS) v p.end_mem_support

/-- If neither endpoint of `e = s(u, v)` belongs to `ball G l S t`, then `edgeVolContrib` is `0`. -/
theorem edgeVolContrib_eq_zero_of_not_mem_ball {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    {S : Finset V} {t : ℝ} {u v : V}
    (hu : u ∉ ball G l S t) (hv : v ∉ ball G l S t) :
    edgeVolContrib G c l S t s(u, v) = 0 := by
  rw [mem_ball_iff] at hu hv
  rw [edgeVolContrib_mk]
  have hmin : ¬ min (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) := by
    simp [min_le_iff, hu, hv]
  have hmax : ¬ max (setDist G l S u) (setDist G l S v) ≤ (t : WithTop ℝ) := by
    simp [max_le_iff, hu, hv]
  simp [hmax, hmin]

/-- The finite edge set of `G` (classical `Finset` wrapper avoiding `[DecidableRel G.Adj]` in
signatures). -/
noncomputable def edgesFinset (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

/-- Membership in `edgesFinset G` coincides with `G.edgeSet`. -/
theorem mem_edgesFinset_iff {G : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgesFinset G ↔ e ∈ G.edgeSet := by
  classical
  simp [edgesFinset]

/-- The edge boundary `δ_G(S)` of a vertex set `S`: edges of `G` with exactly one endpoint in `S`
(`main.tex:235`). -/
noncomputable def edgeCut (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact (edgesFinset G).filter (fun e ↦
    e.lift ⟨fun u v ↦ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S),
      fun _ _ ↦ propext or_comm⟩)

/-- Membership in `edgeCut G S` for an edge `s(u, v)`. -/
theorem mem_edgeCut_iff {G : SimpleGraph V} {S : Finset V} {u v : V} :
    s(u, v) ∈ edgeCut G S ↔ G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  classical
  simp [edgeCut, mem_edgesFinset_iff]

/-- Every edge in `edgeCut G S` belongs to `edgesFinset G`. -/
theorem edgeCut_subset_edgesFinset (G : SimpleGraph V) (S : Finset V) :
    edgeCut G S ⊆ edgesFinset G := by
  classical
  exact Finset.filter_subset _ _

/-- Total weighted edge volume `F = ∑_{e ∈ E} c(e) l(e)` (`main.tex:311, 335, 391`). -/
noncomputable def edgeVol (G : SimpleGraph V) (c l : Sym2 V → ℝ) : ℝ :=
  ∑ e ∈ edgesFinset G, c e * l e

/-- Expansion of `edgeVol` as a finite sum over `edgesFinset G`. -/
theorem edgeVol_eq_sum (G : SimpleGraph V) (c l : Sym2 V → ℝ) :
    edgeVol G c l = ∑ e ∈ edgesFinset G, c e * l e := by
  rfl

/-- Nonnegativity of `edgeVol` for nonnegative capacities and lengths. -/
theorem edgeVol_nonneg {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    0 ≤ edgeVol G c l := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    exact mul_nonneg (hc he) (hl he)

/-- Capacity `C_G(S, t) = c(δ_G(B_G(S, t)))` of the cut edges leaving `B_G(S, t)`
(`main.tex:293-296`). -/
noncomputable def ballCutCap (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) : ℝ :=
  cutCap c (edgeCut G (ball G l S t))

/-- Characterization of `ballCutCap` as `cutCap c (edgeCut G (ball G l S t))`. -/
theorem ballCutCap_eq (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) :
    ballCutCap G c l S t = cutCap c (edgeCut G (ball G l S t)) := by
  rfl

/-- Volume `Vol'_G(S, t)` without the initial volume (`main.tex:289-292`). -/
noncomputable def ballVolPrime (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) :
    ℝ :=
  ∑ e ∈ edgesFinset G, edgeVolContrib G c l S t e

/-- Expansion of `ballVolPrime` as a finite sum of per-edge contributions. -/
theorem ballVolPrime_eq_sum (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (t : ℝ) :
    ballVolPrime G c l S t = ∑ e ∈ edgesFinset G, edgeVolContrib G c l S t e := by
  rfl

/-- Total ball volume `Vol_G(S, t) = V₀ + Vol'_G(S, t)` with initial volume `V₀`
(`main.tex:279-292`). -/
noncomputable def ballVol (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (V₀ t : ℝ) : ℝ :=
  V₀ + ballVolPrime G c l S t

/-- Characterization of `ballVol` as `V₀ + ballVolPrime G c l S t`. -/
theorem ballVol_eq_add (G : SimpleGraph V) (c l : Sym2 V → ℝ) (S : Finset V) (V₀ t : ℝ) :
    ballVol G c l S V₀ t = V₀ + ballVolPrime G c l S t := by
  rfl

/-- `ballVolPrime` is nonnegative. -/
theorem ballVolPrime_nonneg {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (t : ℝ) :
    0 ≤ ballVolPrime G c l S t := by
  refine Finset.sum_nonneg fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    exact (edgeVolContrib_nonneg_and_le hc hl S t he).1

/-- `ballVolPrime` never exceeds the total edge volume `edgeVol G c l`. -/
theorem ballVolPrime_le_edgeVol {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V) (t : ℝ) :
    ballVolPrime G c l S t ≤ edgeVol G c l := by
  refine Finset.sum_le_sum fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at he
    exact (edgeVolContrib_nonneg_and_le hc hl S t he).2

/-- `ballVol` is strictly positive whenever `V₀ > 0`. -/
theorem ballVol_pos {G : SimpleGraph V} {c l : Sym2 V → ℝ}
    (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) (S : Finset V)
    {V₀ : ℝ} (hV₀ : 0 < V₀) (t : ℝ) : 0 < ballVol G c l S V₀ t :=
  add_pos_of_pos_of_nonneg hV₀ (ballVolPrime_nonneg hc hl S t)

end FiniteBalls

end BallsAndVolumes

section MulticutAndFlow

variable {V : Type*}

/-- The type of simple source-sink paths for `k` terminal pairs `(s i, t i)` in `G`
(`main.tex:230`). -/
abbrev TerminalPath (G : SimpleGraph V) {k : ℕ} (s t : Fin k → V) :=
  { p : Σ i : Fin k, G.Walk (s i) (t i) // p.2.IsPath }

/-- On a finite graph, the type of simple source-sink paths is finite. -/
theorem finite_terminalPath [Finite V] (G : SimpleGraph V) {k : ℕ} (s t : Fin k → V) :
    Finite (TerminalPath G s t) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : TerminalPath G s t →
      Fin k × Fin (Fintype.card V) × (Fin (Fintype.card V) → V) :=
    fun p ↦ (p.1.1, ⟨p.1.2.length, p.2.length_lt⟩, fun j ↦ p.1.2.getVert j)
  have hf : Function.Injective f := by
    rintro ⟨⟨i₁, p₁⟩, hp₁⟩ ⟨⟨i₂, p₂⟩, hp₂⟩ h
    have hi : i₁ = i₂ := congrArg Prod.fst h
    subst hi
    have hlen : p₁.length = p₂.length := by
      simpa [f] using Fin.ext_iff.mp (congrArg (fun x ↦ x.2.1) h)
    have hget := congrArg (fun x ↦ x.2.2) h
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    refine Walk.ext_support (List.ext_getElem (by simp [hlen]) fun j hj₁ _ ↦ ?_)
    have hj : j < Fintype.card V := by
      simp only [Walk.length_support] at hj₁
      exact lt_of_lt_of_le hj₁ hp₁.length_lt
    simpa only [f, Walk.support_getElem_eq_getVert] using congrFun hget ⟨j, hj⟩
  exact Finite.of_injective f hf

/-- Total value `∑_{P ∈ P} f_P` of a multicommodity flow `f` (`main.tex:232, 259`). -/
noncomputable def multiflowValue [Finite V] {G : SimpleGraph V}
    {k : ℕ} {s t : Fin k → V} (f : TerminalPath G s t → ℝ) : ℝ :=
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  ∑ p : TerminalPath G s t, f p

/-- A multicommodity flow `f : TerminalPath G s t → ℝ` is feasible with respect to capacities `c`
if every path flow is nonnegative and the total flow across each edge `e ∈ E` is at most `c(e)`
(`main.tex:230, 260-261`). -/
def IsFeasibleMultiflow [Finite V] (G : SimpleGraph V) (c : Sym2 V → ℝ)
    {k : ℕ} (s t : Fin k → V) (f : TerminalPath G s t → ℝ) : Prop := by
  classical
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  exact (∀ p, 0 ≤ f p) ∧
    ∀ e ∈ G.edgeSet, (∑ p : TerminalPath G s t with e ∈ p.1.2.edges, f p) ≤ c e

/-- Expansion of `multiflowValue` using any `Fintype` instance on `TerminalPath G s t`. -/
theorem multiflowValue_eq_sum [Finite V] {G : SimpleGraph V} {k : ℕ} {s t : Fin k → V}
    [Fintype (TerminalPath G s t)] (f : TerminalPath G s t → ℝ) :
    multiflowValue f = ∑ p : TerminalPath G s t, f p := by
  unfold multiflowValue
  dsimp only
  exact Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)

/-- Characterization of `IsFeasibleMultiflow` using any `Fintype` instance on `TerminalPath`. -/
theorem isFeasibleMultiflow_iff [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {k : ℕ} {s t : Fin k → V} [Fintype (TerminalPath G s t)] [DecidableEq V]
    {f : TerminalPath G s t → ℝ} :
    IsFeasibleMultiflow G c s t f ↔
      (∀ p, 0 ≤ f p) ∧
        ∀ e ∈ G.edgeSet, (∑ p : TerminalPath G s t with e ∈ p.1.2.edges, f p) ≤ c e := by
  unfold IsFeasibleMultiflow
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun e he ↦ ?_⟩ <;> convert h2 e he using 1 <;>
    exact Finset.sum_congr (by ext p; simp) (fun _ _ ↦ rfl)

/-- An edge subset `E' ⊆ E` is a multicut for `(s_i, t_i)` if removing `E'` disconnects every
source-sink pair (`main.tex:232`). -/
def IsMulticut (G : SimpleGraph V) {k : ℕ} (s t : Fin k → V) (E' : Finset (Sym2 V)) : Prop :=
  (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ i : Fin k, ¬ (G.deleteEdges (E' : Set (Sym2 V))).Reachable (s i) (t i)

/-- Characterization of `IsMulticut`. -/
theorem isMulticut_iff {G : SimpleGraph V} {k : ℕ} {s t : Fin k → V} {E' : Finset (Sym2 V)} :
    IsMulticut G s t E' ↔
      (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ i : Fin k, ¬ (G.deleteEdges (E' : Set (Sym2 V))).Reachable (s i) (t i) := by
  rfl

/-- Equivalent path-hitting characterization of `IsMulticut`: `E' ⊆ E` hits every simple
source-sink path (`main.tex:232`). -/
theorem isMulticut_iff_hits_paths {G : SimpleGraph V} {k : ℕ} {s t : Fin k → V}
    {E' : Finset (Sym2 V)} :
    IsMulticut G s t E' ↔
      (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ p : TerminalPath G s t, ∃ e ∈ p.1.2.edges, e ∈ E' := by
  classical
  constructor
  · rintro ⟨hsub, hdisc⟩
    refine ⟨hsub, fun ⟨⟨i, p⟩, _⟩ ↦ ?_⟩
    by_contra hno
    push Not at hno
    apply hdisc i
    refine ⟨p.transfer (G.deleteEdges (E' : Set (Sym2 V))) fun e he ↦ ?_⟩
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet he, hno e he⟩
  · rintro ⟨hsub, hhit⟩
    refine ⟨hsub, fun i hreach ↦ ?_⟩
    obtain ⟨q⟩ := hreach
    let q' : G.Walk (s i) (t i) := q.map (Hom.ofLE (G.deleteEdges_le _))
    obtain ⟨e, he_bypass, heE'⟩ := hhit ⟨⟨i, q'.bypass⟩, q'.bypass_isPath⟩
    have he_q' : e ∈ q'.edges := q'.edges_bypass_sublist_edges.subset he_bypass
    have hq_edges : q'.edges = q.edges := by
      simp only [q', Walk.edges_map]
      have : (Hom.ofLE (G.deleteEdges_le (E' : Set (Sym2 V))) : _ → _) = id := rfl
      simp [this]
    rw [hq_edges] at he_q'
    have hmem := q.edges_subset_edgeSet he_q'
    rw [SimpleGraph.edgeSet_deleteEdges] at hmem
    exact hmem.2 heE'

/-- A feasible fractional multicut `x : Sym2 V → ℝ` satisfies `0 ≤ x(e) ≤ 1` for all edges and
`d_x(s_i, t_i) ≥ 1` for every source-sink pair (`main.tex:252-254`). -/
def IsFractionalMulticut (G : SimpleGraph V) {k : ℕ} (s t : Fin k → V) (x : Sym2 V → ℝ) : Prop :=
  (∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ x s(u, v) ∧ x s(u, v) ≤ 1) ∧
    ∀ i : Fin k, (1 : WithTop ℝ) ≤ weightedDist G x (s i) (t i)

/-- Characterization of `IsFractionalMulticut`. -/
theorem isFractionalMulticut_iff {G : SimpleGraph V} {k : ℕ} {s t : Fin k → V}
    {x : Sym2 V → ℝ} :
    IsFractionalMulticut G s t x ↔
      (∀ ⦃u v : V⦄, G.Adj u v → 0 ≤ x s(u, v) ∧ x s(u, v) ≤ 1) ∧
        ∀ i : Fin k, (1 : WithTop ℝ) ≤ weightedDist G x (s i) (t i) := by
  rfl

/-- A small diameter decomposition of `(G, l)` is an edge set `E' ⊆ E` such that every connected
component of `G \ E'` has weak diameter strictly less than `1` with respect to `d_G`
(`main.tex:311`). -/
def IsSmallDiameterDecomp (G : SimpleGraph V) (l : Sym2 V → ℝ) (E' : Finset (Sym2 V)) : Prop :=
  (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
    ∀ u v : V, (G.deleteEdges (E' : Set (Sym2 V))).Reachable u v →
      weightedDist G l u v < (1 : WithTop ℝ)

/-- Characterization of `IsSmallDiameterDecomp`. -/
theorem isSmallDiameterDecomp_iff {G : SimpleGraph V} {l : Sym2 V → ℝ} {E' : Finset (Sym2 V)} :
    IsSmallDiameterDecomp G l E' ↔
      (E' : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ u v : V, (G.deleteEdges (E' : Set (Sym2 V))).Reachable u v →
          weightedDist G l u v < (1 : WithTop ℝ) := by
  rfl

/-- Projection: the cut edges of a small-diameter decomposition belong to `G`. -/
theorem IsSmallDiameterDecomp.subset {G : SimpleGraph V} {l : Sym2 V → ℝ}
    {E' : Finset (Sym2 V)} (h : IsSmallDiameterDecomp G l E') :
    (E' : Set (Sym2 V)) ⊆ G.edgeSet := h.1

/-- Projection: vertices in the same component of `G \ E'` have `d_G`-distance `< 1`. -/
theorem IsSmallDiameterDecomp.dist_lt {G : SimpleGraph V} {l : Sym2 V → ℝ}
    {E' : Finset (Sym2 V)} (h : IsSmallDiameterDecomp G l E') {u v : V}
    (hr : (G.deleteEdges (E' : Set (Sym2 V))).Reachable u v) :
    weightedDist G l u v < (1 : WithTop ℝ) := h.2 u v hr

/-- A small diameter decomposition with respect to a feasible fractional multicut `x` is a feasible
multicut (`main.tex:311`). -/
theorem IsSmallDiameterDecomp.isMulticut {G : SimpleGraph V} {k : ℕ} {s t : Fin k → V}
    {x : Sym2 V → ℝ} {E' : Finset (Sym2 V)}
    (hsdd : IsSmallDiameterDecomp G x E') (hx : IsFractionalMulticut G s t x) :
    IsMulticut G s t E' := by
  refine ⟨hsdd.1, fun i hreach ↦ ?_⟩
  exact not_lt_of_ge (hx.2 i) (hsdd.2 (s i) (t i) hreach)

/-- **Conjecture 1** (`\label{conjecture1}`, `main.tex:216-218`, Abraham–Gavoille–Gupta–Neiman–
Talwar 2014): the multiflow-multicut gap for `K_r`-minor-free graphs is `Θ(ln(r + 1))`.
Recorded as a `Prop` predicate (not an axiom) using canonical `SimpleGraph.IsMinor`. -/
def kMinorFreeMultiflowMulticutGapConjecture : Prop :=
  (∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (r : ℕ) (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → ℝ)
      (k : ℕ) (s t : Fin k → Fin n),
      1 ≤ r →
      ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G →
      IsNonnegEdgeWeight G c →
      (∀ i, s i ≠ t i) →
      ∃ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 (Fin n))),
        IsFeasibleMultiflow G c s t f ∧ IsMulticut G s t E' ∧
        multiflowValue f ≤ cutCap c E' ∧
        cutCap c E' ≤ C₂ * Real.log (r + 1) * multiflowValue f) ∧
  (∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ r : ℕ, 3 ≤ r →
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → ℝ)
        (k : ℕ) (s t : Fin k → Fin n),
        ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G ∧
        IsNonnegEdgeWeight G c ∧
        (∀ i, s i ≠ t i) ∧
        (∃ f, IsFeasibleMultiflow G c s t f ∧ 0 < multiflowValue f) ∧
        ∀ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 (Fin n))),
          IsFeasibleMultiflow G c s t f → IsMulticut G s t E' →
          C₁ * Real.log (r + 1) * multiflowValue f ≤ cutCap c E')

end MulticutAndFlow

section WidthDecomposition

variable {V : Type*}

/-- **Definition 5** (*Graphs of width `r`*, `main.tex:360-363`): a rooted tree decomposition
whose bags partition `V`, have cardinality at most `r`, and cover every edge within a bag or a
parent-child bag pair. Indexed by `Fin (numBags + 1)` with root `0` and `parent i < i` for
`i ≠ 0`. -/
@[ext]
structure WidthDecomposition (G : SimpleGraph V) (r : ℕ) where
  /-- One less than the number of bags in the rooted tree `T`. -/
  numBags : ℕ
  /-- Parent map of the rooted tree `T` (root is `0`). -/
  parent : Fin (numBags + 1) → Fin (numBags + 1)
  /-- Root `0` is its own parent sentinel. -/
  parent_zero : parent 0 = 0
  /-- Every non-root bag has a strictly smaller parent index. -/
  parent_lt : ∀ i : Fin (numBags + 1), i ≠ 0 → parent i < i
  /-- Disjoint bags partitioning `V`. -/
  bag : Fin (numBags + 1) → Finset V
  /-- Every vertex belongs to at least one bag. -/
  exists_mem_bag : ∀ v : V, ∃ i, v ∈ bag i
  /-- Distinct bags are pairwise disjoint. -/
  bag_disjoint : ∀ ⦃i j : Fin (numBags + 1)⦄, i ≠ j → Disjoint (bag i) (bag j)
  /-- Every bag has size at most `r`. -/
  card_bag_le : ∀ i, (bag i).card ≤ r
  /-- Every edge has both endpoints in `bag i ∪ bag (parent i)` for some bag `i`. -/
  edge_in_parent_pair : ∀ ⦃u v : V⦄, G.Adj u v →
    ∃ i, (u ∈ bag i ∨ u ∈ bag (parent i)) ∧ (v ∈ bag i ∨ v ∈ bag (parent i))

/-- A graph `G` has width at most `r` if it admits a `WidthDecomposition G r` (`main.tex:360`). -/
def HasWidthLe (G : SimpleGraph V) (r : ℕ) : Prop :=
  Nonempty (WidthDecomposition G r)

/-- Characterization of `HasWidthLe`. -/
theorem hasWidthLe_iff {G : SimpleGraph V} {r : ℕ} :
    HasWidthLe G r ↔ Nonempty (WidthDecomposition G r) := by
  rfl

namespace WidthDecomposition

variable {G : SimpleGraph V} {r : ℕ}

/-- The unique bag index containing vertex `v`. -/
noncomputable def bagOf (W : WidthDecomposition G r) (v : V) : Fin (W.numBags + 1) :=
  (W.exists_mem_bag v).choose

/-- Every vertex lies in its assigned bag `W.bagOf v`. -/
theorem mem_bag_bagOf (W : WidthDecomposition G r) (v : V) : v ∈ W.bag (W.bagOf v) :=
  (W.exists_mem_bag v).choose_spec

/-- Uniqueness of the bag containing a vertex `v`. -/
theorem bagOf_eq_of_mem (W : WidthDecomposition G r) {v : V} {i : Fin (W.numBags + 1)}
    (hi : v ∈ W.bag i) : W.bagOf v = i := by
  by_contra hne
  exact Finset.disjoint_left.mp (W.bag_disjoint hne) (W.mem_bag_bagOf v) hi

/-- Characterization of bag membership via `bagOf`. -/
theorem mem_bag_iff (W : WidthDecomposition G r) {v : V} {i : Fin (W.numBags + 1)} :
    v ∈ W.bag i ↔ W.bagOf v = i :=
  ⟨fun h ↦ W.bagOf_eq_of_mem h, fun h ↦ h ▸ W.mem_bag_bagOf v⟩

/-- `W.parent i ≤ i` for every bag `i`. -/
theorem parent_le (W : WidthDecomposition G r) (i : Fin (W.numBags + 1)) : W.parent i ≤ i := by
  by_cases hi : i = 0
  · rw [hi, W.parent_zero]
  · exact (W.parent_lt i hi).le

/-- Adjacent vertices in `G` either lie in the same bag or in a parent-child pair of bags. -/
theorem bagOf_adj_cases (W : WidthDecomposition G r) {u v : V} (h : G.Adj u v) :
    W.bagOf u = W.bagOf v ∨ W.parent (W.bagOf u) = W.bagOf v ∨
      W.parent (W.bagOf v) = W.bagOf u := by
  obtain ⟨i, hu, hv⟩ := W.edge_in_parent_pair h
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · left; rw [W.bagOf_eq_of_mem hu, W.bagOf_eq_of_mem hv]
  · right; left; rw [W.bagOf_eq_of_mem hu, W.bagOf_eq_of_mem hv]
  · right; right; rw [W.bagOf_eq_of_mem hu, W.bagOf_eq_of_mem hv]
  · left; rw [W.bagOf_eq_of_mem hu, W.bagOf_eq_of_mem hv]

/-- Hop-distance (level) of bag `i` from root `0` in `T` (`main.tex:414, 678`). -/
def level (W : WidthDecomposition G r) (i : Fin (W.numBags + 1)) : ℕ :=
  if h : i = 0 then 0
  else level W (W.parent i) + 1
termination_by i.val
decreasing_by exact W.parent_lt i h

/-- Root `0` has level `0`. -/
@[simp]
theorem level_zero (W : WidthDecomposition G r) : W.level 0 = 0 := by
  rw [level]; simp

/-- Non-root bags have level `level (parent i) + 1`. -/
theorem level_of_ne_zero (W : WidthDecomposition G r) {i : Fin (W.numBags + 1)} (hi : i ≠ 0) :
    W.level i = W.level (W.parent i) + 1 := by
  rw [level]; simp [hi]

/-- `W.level (W.parent i) < W.level i` for non-root bags. -/
theorem level_parent_lt (W : WidthDecomposition G r) {i : Fin (W.numBags + 1)} (hi : i ≠ 0) :
    W.level (W.parent i) < W.level i := by
  rw [W.level_of_ne_zero hi]; omega

/-- `W.level i = 0` iff `i = 0`. -/
theorem level_eq_zero_iff (W : WidthDecomposition G r) {i : Fin (W.numBags + 1)} :
    W.level i = 0 ↔ i = 0 := by
  by_cases hi : i = 0
  · simp [hi]
  · rw [W.level_of_ne_zero hi]; simp [hi]

/-- Bag `i` is an ancestor of bag `j` (reflexively: `i = parent^[k] j` for some `k`). -/
def IsAncestor (W : WidthDecomposition G r) (i j : Fin (W.numBags + 1)) : Prop :=
  ∃ k : ℕ, W.parent^[k] j = i

/-- Characterization of `IsAncestor`. -/
theorem isAncestor_iff (W : WidthDecomposition G r) {i j : Fin (W.numBags + 1)} :
    W.IsAncestor i j ↔ ∃ k : ℕ, W.parent^[k] j = i := by
  rfl

/-- Bag `i` is a strict ancestor of bag `j`. -/
def IsStrictAncestor (W : WidthDecomposition G r) (i j : Fin (W.numBags + 1)) : Prop :=
  W.IsAncestor i j ∧ i ≠ j

/-- Characterization of `IsStrictAncestor`. -/
theorem isStrictAncestor_iff (W : WidthDecomposition G r) {i j : Fin (W.numBags + 1)} :
    W.IsStrictAncestor i j ↔ W.IsAncestor i j ∧ i ≠ j := by
  rfl

/-- Strict ancestry implies ancestry. -/
theorem IsStrictAncestor.isAncestor {W : WidthDecomposition G r} {i j : Fin (W.numBags + 1)}
    (h : W.IsStrictAncestor i j) : W.IsAncestor i j := h.1

/-- Strict ancestors are distinct. -/
theorem IsStrictAncestor.ne {W : WidthDecomposition G r} {i j : Fin (W.numBags + 1)}
    (h : W.IsStrictAncestor i j) : i ≠ j := h.2

/-- Reflexivity of `IsAncestor`. -/
theorem isAncestor_refl (W : WidthDecomposition G r) (i : Fin (W.numBags + 1)) :
    W.IsAncestor i i :=
  ⟨0, rfl⟩

/-- Transitivity of `IsAncestor`. -/
theorem IsAncestor.trans {W : WidthDecomposition G r} {i j k : Fin (W.numBags + 1)}
    (hij : W.IsAncestor i j) (hjk : W.IsAncestor j k) : W.IsAncestor i k := by
  obtain ⟨a, rfl⟩ := hij
  obtain ⟨b, rfl⟩ := hjk
  exact ⟨a + b, by rw [Function.iterate_add_apply]⟩

/-- `parent j` is an ancestor of `j`. -/
theorem isAncestor_parent (W : WidthDecomposition G r) (j : Fin (W.numBags + 1)) :
    W.IsAncestor (W.parent j) j :=
  ⟨1, rfl⟩

/-- Iterating `parent` never increases `level`. -/
theorem level_parent_iterate_le (W : WidthDecomposition G r) (k : ℕ) (j : Fin (W.numBags + 1)) :
    W.level (W.parent^[k] j) ≤ W.level j := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases h : W.parent^[k] j = 0
    · rw [h, W.parent_zero, W.level_zero]; exact Nat.zero_le _
    · exact (W.level_parent_lt h).le.trans ih

/-- If `i` is an ancestor of `j`, then `W.level i ≤ W.level j`. -/
theorem IsAncestor.level_le {W : WidthDecomposition G r} {i j : Fin (W.numBags + 1)}
    (h : W.IsAncestor i j) : W.level i ≤ W.level j := by
  obtain ⟨k, rfl⟩ := h
  exact W.level_parent_iterate_le k j

/-- If `i` is a strict ancestor of `j`, then `W.level i < W.level j`. -/
theorem IsStrictAncestor.level_lt {W : WidthDecomposition G r} {i j : Fin (W.numBags + 1)}
    (h : W.IsStrictAncestor i j) : W.level i < W.level j := by
  obtain ⟨⟨k, rfl⟩, hne⟩ := h
  cases k with
  | zero => exact (hne rfl).elim
  | succ k =>
    rw [Function.iterate_succ_apply]
    have hj : j ≠ 0 := by
      intro h0
      subst h0
      have hfix : ∀ m, W.parent^[m] 0 = 0 := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, W.parent_zero]
      exact hne (by simpa [Function.iterate_succ_apply, W.parent_zero] using hfix k)
    exact lt_of_le_of_lt (W.level_parent_iterate_le k (W.parent j)) (W.level_parent_lt hj)

/-- Antisymmetry of `IsAncestor`. -/
theorem IsAncestor.antisymm {W : WidthDecomposition G r} {i j : Fin (W.numBags + 1)}
    (hij : W.IsAncestor i j) (hji : W.IsAncestor j i) : i = j := by
  by_contra hne
  have hstrict : W.IsStrictAncestor i j := ⟨hij, hne⟩
  exact absurd hstrict.level_lt (not_lt_of_ge hji.level_le)

/-- `IsAncestor` implies `i = j` or `i` is an ancestor of `parent j`. -/
theorem isAncestor_iff_eq_or_parent (W : WidthDecomposition G r) {i j : Fin (W.numBags + 1)} :
    W.IsAncestor i j ↔ i = j ∨ (j ≠ 0 ∧ W.IsAncestor i (W.parent j)) := by
  constructor
  · rintro ⟨k, rfl⟩
    cases k with
    | zero => exact Or.inl rfl
    | succ k =>
      by_cases hj : j = 0
      · subst hj
        left
        have hfix : ∀ m, W.parent^[m] 0 = 0 := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply', ih, W.parent_zero]
        exact hfix (k + 1)
      · exact Or.inr ⟨hj, k, by rw [Function.iterate_succ_apply]⟩
  · rintro (rfl | ⟨_, h⟩)
    · exact W.isAncestor_refl _
    · exact h.trans (W.isAncestor_parent j)

/-- Two ancestors of the same bag `k` are comparable under `IsAncestor`. -/
theorem isAncestor_total_of_common_descendant (W : WidthDecomposition G r)
    {i j k : Fin (W.numBags + 1)} (hik : W.IsAncestor i k) (hjk : W.IsAncestor j k) :
    W.IsAncestor i j ∨ W.IsAncestor j i := by
  obtain ⟨a, rfl⟩ := hik
  obtain ⟨b, rfl⟩ := hjk
  rcases le_total a b with hab | hba
  · right
    refine ⟨b - a, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]
  · left
    refine ⟨a - b, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hba]

/-- Every bag has root `0` as an ancestor. -/
theorem isAncestor_zero (W : WidthDecomposition G r) (j : Fin (W.numBags + 1)) :
    W.IsAncestor 0 j := by
  suffices h : ∀ n (x : Fin (W.numBags + 1)), x.val = n → W.IsAncestor 0 x from h j.val j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact W.isAncestor_refl 0
    · have hlt : (W.parent x).val < n := hx ▸ W.parent_lt x hx0
      exact (ih _ hlt (W.parent x) rfl).trans (W.isAncestor_parent x)

/-- The finite set of bags in the subtree `T_B` rooted at bag `B`. -/
noncomputable def subtreeBags (W : WidthDecomposition G r) (B : Fin (W.numBags + 1)) :
    Finset (Fin (W.numBags + 1)) := by
  classical
  exact Finset.univ.filter (fun i ↦ W.IsAncestor B i)

/-- Membership characterization for `subtreeBags`. -/
theorem mem_subtreeBags_iff (W : WidthDecomposition G r) {B i : Fin (W.numBags + 1)} :
    i ∈ W.subtreeBags B ↔ W.IsAncestor B i := by
  classical
  simp [subtreeBags]

/-- The vertex set `V[T_B]` of the subtree rooted at bag `B` (`main.tex:419, 679`). -/
noncomputable def subtreeVerts (W : WidthDecomposition G r) (B : Fin (W.numBags + 1)) : Finset V :=
  by
    classical
    exact (W.subtreeBags B).biUnion W.bag

/-- Membership characterization for `subtreeVerts`. -/
theorem mem_subtreeVerts_iff (W : WidthDecomposition G r) {B : Fin (W.numBags + 1)} {v : V} :
    v ∈ W.subtreeVerts B ↔ W.IsAncestor B (W.bagOf v) := by
  classical
  simp only [subtreeVerts, Finset.mem_biUnion, mem_subtreeBags_iff, mem_bag_iff]
  exact ⟨fun ⟨i, hi, hbi⟩ ↦ hbi ▸ hi, fun h ↦ ⟨W.bagOf v, h, rfl⟩⟩

/-- `W.bag B ⊆ W.subtreeVerts B`. -/
theorem bag_subset_subtreeVerts (W : WidthDecomposition G r) (B : Fin (W.numBags + 1)) :
    W.bag B ⊆ W.subtreeVerts B := by
  intro v hv
  rw [W.mem_subtreeVerts_iff, W.bagOf_eq_of_mem hv]
  exact W.isAncestor_refl B

/-- If `B₁` is an ancestor of `B₂`, then `V[T_{B₂}] ⊆ V[T_{B₁}]`. -/
theorem subtreeVerts_subset_of_isAncestor (W : WidthDecomposition G r)
    {B₁ B₂ : Fin (W.numBags + 1)} (h : W.IsAncestor B₁ B₂) :
    W.subtreeVerts B₂ ⊆ W.subtreeVerts B₁ := by
  intro v hv
  rw [W.mem_subtreeVerts_iff] at hv ⊢
  exact h.trans hv

/-- **Bag Separator Property (entry)**: any walk in `G` from a vertex outside `V[T_B]`
to a vertex inside `V[T_B]` must visit a vertex in `B`. -/
theorem walk_intersects_bag_of_not_mem_subtreeVerts (W : WidthDecomposition G r)
    {B : Fin (W.numBags + 1)} {u v : V} (p : G.Walk u v)
    (hu : ¬ W.IsAncestor B (W.bagOf u)) (hv : W.IsAncestor B (W.bagOf v)) :
    ∃ x ∈ p.support, x ∈ W.bag B := by
  induction p with
  | nil => exact (hu hv).elim
  | cons hadj q ih =>
    rename_i u₁ w₁ v₁
    by_cases hw : W.IsAncestor B (W.bagOf w₁)
    · refine ⟨w₁, by simp, ?_⟩
      rw [W.mem_bag_iff]
      rcases W.bagOf_adj_cases hadj with heq | hpu | hpw
      · rw [heq] at hu; exact (hu hw).elim
      · have hanc : W.IsAncestor B (W.bagOf u₁) := by
          rw [← hpu] at hw
          exact hw.trans (W.isAncestor_parent _)
        exact (hu hanc).elim
      · rw [W.isAncestor_iff_eq_or_parent] at hw
        rcases hw with heq | ⟨_, hp⟩
        · exact heq.symm
        · rw [hpw] at hp; exact (hu hp).elim
    · obtain ⟨x, hx, hxb⟩ := ih hw hv
      exact ⟨x, by simp [hx], hxb⟩

/-- **Bag Separator Property (exit)**: any walk in `G` from a vertex in `V[T_B]` to a vertex
outside `V[T_B]` must visit a vertex in `W.bag (W.parent B)` (and hence `B ≠ 0`). -/
theorem walk_intersects_parent_of_exit_subtreeVerts (W : WidthDecomposition G r)
    {B : Fin (W.numBags + 1)} {u v : V} (p : G.Walk u v)
    (hu : W.IsAncestor B (W.bagOf u)) (hv : ¬ W.IsAncestor B (W.bagOf v)) :
    B ≠ 0 ∧ ∃ x ∈ p.support, x ∈ W.bag (W.parent B) := by
  have hB0 : B ≠ 0 := by
    intro h0; subst h0; exact hv (W.isAncestor_zero _)
  refine ⟨hB0, ?_⟩
  induction p with
  | nil => exact (hv hu).elim
  | cons hadj q ih =>
    rename_i u₁ w₁ v₁
    by_cases hw : W.IsAncestor B (W.bagOf w₁)
    · obtain ⟨x, hx, hxp⟩ := ih hw hv
      exact ⟨x, by simp [hx], hxp⟩
    · refine ⟨w₁, by simp, ?_⟩
      rw [W.mem_bag_iff]
      rcases W.bagOf_adj_cases hadj with heq | hpu | hpw
      · rw [← heq] at hw; exact (hw hu).elim
      · rw [W.isAncestor_iff_eq_or_parent] at hu
        rcases hu with heq | ⟨_, hp⟩
        · rw [← hpu, ← heq]
        · rw [hpu] at hp; exact (hw hp).elim
      · have hanc : W.IsAncestor B (W.bagOf w₁) := by
          rw [← hpw] at hu
          exact hu.trans (W.isAncestor_parent _)
        exact (hw hanc).elim

/-- Auxiliary dichotomy for decomposing any walk `p` ending in `V[T_B]` at its last visit to `B`. -/
private theorem walk_strict_subtree_or_split_last_bag (W : WidthDecomposition G r)
    {B : Fin (W.numBags + 1)} (l : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hv : W.IsAncestor B (W.bagOf v)) :
    (∀ w ∈ p.support, W.IsAncestor B (W.bagOf w) ∧ W.bagOf w ≠ B) ∨
      ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
        x ∈ W.bag B ∧
        (∀ w ∈ p₁.support, w ∈ p.support) ∧
        (∀ w ∈ p₂.support, w ∈ p.support) ∧
        (∀ w ∈ p₂.support, W.IsAncestor B (W.bagOf w)) ∧
        walkLength l p₁ + walkLength l p₂ = walkLength l p := by
  induction p with
  | nil =>
    rename_i u
    by_cases huB : W.bagOf u = B
    · right
      refine ⟨u, Walk.nil, Walk.nil, W.mem_bag_iff.mpr huB, fun _ h ↦ h, fun _ h ↦ h, ?_, by simp⟩
      intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact hv
    · left
      intro w hw; simp only [Walk.support_nil, List.mem_singleton] at hw; subst hw; exact ⟨hv, huB⟩
  | cons hadj q ih =>
    rename_i u₁ w₁ v₁
    rcases ih hv with hstrict | ⟨x, q₁, q₂, hxB, hq₁_sup, hq₂_sup, hq₂_anc, hlen⟩
    · have hw := hstrict w₁ q.start_mem_support
      have hu_anc : W.IsAncestor B (W.bagOf u₁) := by
        rcases W.bagOf_adj_cases hadj with heq | hpu | hpw
        · rw [heq]; exact hw.1
        · rw [← hpu] at hw; exact hw.1.trans (W.isAncestor_parent _)
        · rw [W.isAncestor_iff_eq_or_parent] at hw
          rcases hw.1 with heq | ⟨_, hp⟩
          · exact (hw.2 heq.symm).elim
          · rwa [hpw] at hp
      by_cases huB : W.bagOf u₁ = B
      · right
        refine ⟨u₁, Walk.nil, Walk.cons hadj q, W.mem_bag_iff.mpr huB,
          fun _ h ↦ by simp only [Walk.support_nil, List.mem_singleton] at h; subst h; simp,
          fun _ h ↦ h, ?_, by simp⟩
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hu_anc
        · exact (hstrict z hz).1
      · left
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨hu_anc, huB⟩
        · exact hstrict z hz
    · right
      refine ⟨x, Walk.cons hadj q₁, q₂, hxB, ?_, fun z hz ↦ by simp [hq₂_sup z hz], hq₂_anc, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz
        · exact Or.inl rfl
        · exact Or.inr (hq₁_sup z hz)
      · rw [walkLength_cons, walkLength_cons, add_assoc, hlen]

/-- **Last-visit split at bag `B`**: any walk `p` in `G` from a vertex in `B` or outside `V[T_B]`
to a vertex in `V[T_B]` splits at its last visit `x ∈ W.bag B` into a prefix `p₁ : G.Walk u x` and
a suffix `p₂ : G.Walk x v` whose vertices all lie in `V[T_B]`, preserving `p.support` and total
weighted length. -/
theorem exists_split_last_bag (W : WidthDecomposition G r) {B : Fin (W.numBags + 1)}
    (l : Sym2 V → ℝ) {u v : V} (p : G.Walk u v)
    (hu : W.bagOf u = B ∨ ¬ W.IsAncestor B (W.bagOf u))
    (hv : W.IsAncestor B (W.bagOf v)) :
    ∃ (x : V) (p₁ : G.Walk u x) (p₂ : G.Walk x v),
      x ∈ W.bag B ∧
      (∀ w ∈ p₁.support, w ∈ p.support) ∧
      (∀ w ∈ p₂.support, w ∈ p.support) ∧
      (∀ w ∈ p₂.support, W.IsAncestor B (W.bagOf w)) ∧
      walkLength l p₁ + walkLength l p₂ = walkLength l p := by
  rcases W.walk_strict_subtree_or_split_last_bag l p hv with hstrict | hsplit
  · have hu' := hstrict u p.start_mem_support
    rcases hu with hB | hnot
    · exact (hu'.2 hB).elim
    · exact (hnot hu'.1).elim
  · exact hsplit

end WidthDecomposition

end WidthDecomposition

end Papers.arxiv_2211_06267
