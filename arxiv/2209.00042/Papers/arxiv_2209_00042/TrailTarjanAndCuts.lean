module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v1),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.TrailEliminationSubgraphs

/-!
# Tarjan Auxiliary Digraph, Trail Flow Conservation, and Violating Cut Generation

Second part of the formalization of Section 3.2 and Appendix B
of Dias, Williams, Mumey, and Tomescu (`arXiv:2209.00042v1`):

1. **Remark 4 (`tarjanAuxDigraph`, `activeTerminalSet`, `tarjanAux_isStronglyConnected_iff`)**:
   characterizes strong connectivity of `tarjanAuxDigraph D s t W` induced on
   `activeTerminalSet D s t W` as Lemma 1's conditions (equivalently, `W` forming a single
   `s`–`t` trail), plus isolation of unvisited vertices outside `activeTerminalSet`.
2. **Relaxed trail conservation (`SatisfiesSingleTrailCons`, `SatisfiesTrailCons`)**:
   single-component and multi-component binary trail conservation constraints
   (`\eqref{eq:flow_trails_1}`, `\eqref{eqn:flow-conservation-trail}`).
3. **Cut generation (`IsViolatingSCSubgraph`, `exists_violating_scSubgraph_of_not_trail`)**:
   extracts a violating `SCSubgraph` with `N.sink ∉ C.verts` whenever a nonzero binary
   assignment satisfying `SatisfiesSingleTrailCons` is not induced by an `s`–`t` trail.
-/

public section

namespace Papers.arxiv_2209_00042

open Finset Relation TauCeti

section TarjanSingleSCCCheck

/-- Auxiliary digraph `G'` of Remark 4: `edgeSetDigraph D W` plus
the back-arc `(t, s)`. -/
def tarjanAuxDigraph {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) : Digraph V :=
  edgeSetDigraph D W ⊔ Digraph.ofArcSet {(t, s)}

/-- Definitional equality for `tarjanAuxDigraph`. -/
theorem tarjanAuxDigraph_def {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) :
    tarjanAuxDigraph D s t W = edgeSetDigraph D W ⊔ Digraph.ofArcSet {(t, s)} := by rfl

/-- Adjacency characterization for `tarjanAuxDigraph`. -/
@[simp, grind =]
theorem tarjanAuxDigraph_adj {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (u v : V) :
    (tarjanAuxDigraph D s t W).Adj u v ↔
      (∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W) ∨ (u = t ∧ v = s) := by
  simp [tarjanAuxDigraph_def, Digraph.ofArcSet_adj, Prod.mk.injEq]

/-- Active-plus-terminal vertex set `V(G')` for Remark 4. -/
def activeTerminalSet {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) : Set V :=
  {v : V | (edgeSetDigraph D W).IsActive v} ∪ {s, t}

/-- Definitional equality for `activeTerminalSet`. -/
theorem activeTerminalSet_def {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) :
    activeTerminalSet D s t W = {v : V | (edgeSetDigraph D W).IsActive v} ∪ {s, t} := by rfl

/-- Membership characterization for `activeTerminalSet`. -/
@[simp, grind =]
theorem mem_activeTerminalSet {V : Type*} (D : Digraph V) (s t : V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (v : V) :
    v ∈ activeTerminalSet D s t W ↔ (edgeSetDigraph D W).IsActive v ∨ v = s ∨ v = t := by
  simp only [activeTerminalSet_def, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- Unvisited vertices outside `activeTerminalSet D s t W` are isolated in `tarjanAuxDigraph`. -/
theorem not_isStronglyConnected_tarjanAux_of_exists_notMem_activeTerminalSet {V : Type*}
    (D : Digraph V) {s t : V} (W : Set (Σ u v : V, D.AdjHom u v))
    (hz : ∃ z : V, z ∉ activeTerminalSet D s t W) :
    ¬ (tarjanAuxDigraph D s t W).IsStronglyConnected := by
  obtain ⟨z, hz_not⟩ := hz
  rw [mem_activeTerminalSet] at hz_not; push Not at hz_not
  rcases hz_not with ⟨hz_act, hzs, hzt⟩
  intro hsc
  rcases Relation.ReflTransGen.cases_head (hsc.reflTransGen z s) with rfl | ⟨w, hzw, _⟩
  · exact hzs rfl
  · rw [tarjanAuxDigraph_adj] at hzw
    rcases hzw with ⟨e, heW⟩ | ⟨rfl, _⟩
    · exact hz_act (Digraph.IsActive.of_adj_left ((edgeSetDigraph_adj D W z w).mpr ⟨e, heW⟩))
    · exact hzt rfl

private lemma reflTransGen_edgeSet_to_sink_of_tarjan {V : Type*} (D : Digraph V)
    {s t : V} (W : Set (Σ u v : V, D.AdjHom u v)) {u : V}
    (h : ReflTransGen (tarjanAuxDigraph D s t W).Adj u t) :
    ReflTransGen (edgeSetDigraph D W).Adj u t := by
  refine Relation.ReflTransGen.head_induction_on h .refl fun {a b} hab _ ih ↦ ?_
  by_cases hat : a = t
  · subst hat; exact .refl
  · rw [tarjanAuxDigraph_adj] at hab
    rcases hab with ⟨e, heW⟩ | ⟨rfl, _⟩
    · exact .head ((edgeSetDigraph_adj D W a b).mpr ⟨e, heW⟩) ih
    · exact absurd rfl hat

private lemma reflTransGen_induce_activeTerminalSet_of_edgeSet {V : Type*} (D : Digraph V)
    {s t : V} (W : Set (Σ u v : V, D.AdjHom u v)) {u v : V}
    (hu : u ∈ activeTerminalSet D s t W) (h : ReflTransGen (edgeSetDigraph D W).Adj u v) :
    ∃ hv : v ∈ activeTerminalSet D s t W,
      ReflTransGen ((tarjanAuxDigraph D s t W).induce (activeTerminalSet D s t W)).Adj
        ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction h with
  | refl => exact ⟨hu, .refl⟩
  | @tail a b _ hab ih =>
    obtain ⟨ha, hrt⟩ := ih
    have hb : b ∈ activeTerminalSet D s t W :=
      (mem_activeTerminalSet D s t W b).mpr (.inl (Digraph.IsActive.of_adj_right hab))
    exact ⟨hb, hrt.tail (Digraph.induce_adj.mpr
      ((tarjanAuxDigraph_adj D s t W a b).mpr (.inl ((edgeSetDigraph_adj D W a b).mp hab))))⟩

private lemma reflTransGen_edgeSet_split_of_arrow {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)} {s t u w : V} (p : ArrowWalk D.AdjHom s t)
    (hpW : ∀ a ∈ p.arrows, a ∈ W) (e : D.AdjHom u w)
    (he : (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ p.arrows) :
    ReflTransGen (edgeSetDigraph D W).Adj s u ∧ ReflTransGen (edgeSetDigraph D W).Adj w t := by
  obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he
  have hp₁ : ∀ a ∈ p₁.arrows, a ∈ W := fun a ha ↦ hpW a <| by
    rw [hp_eq, ArrowWalk.arrows_comp]; exact List.mem_append_left _ ha
  have hp₂ : ∀ a ∈ p₂.arrows, a ∈ W := fun a ha ↦ hpW a <| by
    rw [hp_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons]; simp [ha]
  exact ⟨Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨restrictArrowWalk p₁ hp₁⟩,
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨restrictArrowWalk p₂ hp₂⟩⟩

/-- **Remark 4**: under relaxed conservation, `(tarjanAuxDigraph D s t
W).induce (activeTerminalSet D s t W)` is strongly connected iff `W` satisfies Lemma 1. -/
theorem tarjanAux_isStronglyConnected_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {s t : V} (hst : s ≠ t) (ht : D.IsSink t)
    (W : Finset (Σ u v : V, D.AdjHom u v))
    (hs_le : (edgeSetDigraph D (W : Set _)).outDegree s ≤ 1)
    (hcons : ∀ v : V, v ≠ s → v ≠ t →
      (edgeSetDigraph D (W : Set _)).inDegree v =
        (edgeSetDigraph D (W : Set _)).outDegree v) :
    ((tarjanAuxDigraph D s t (W : Set _)).induce
        (activeTerminalSet D s t (W : Set _))).IsStronglyConnected ↔
      (∀ v : V, excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦
        if (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) v =
        (if v = s then -1 else 0) + (if v = t then 1 else 0)) ∧
      ActiveSCCOutEdge D (W : Set (Σ u v : V, D.AdjHom u v)) t := by
  classical
  let DW := edgeSetDigraph D (W : Set (Σ u v : V, D.AdjHom u v))
  let S := activeTerminalSet D s t (W : Set (Σ u v : V, D.AdjHom u v))
  have hsS : s ∈ S := (mem_activeTerminalSet D s t (W : Set _) s).mpr (.inr (.inl rfl))
  have htS : t ∈ S := (mem_activeTerminalSet D s t (W : Set _) t).mpr (.inr (.inr rfl))
  constructor
  · intro hsc
    have hst_DW : ReflTransGen DW.Adj s t := reflTransGen_edgeSet_to_sink_of_tarjan D (W : Set _)
      ((hsc.reflTransGen ⟨s, hsS⟩ ⟨t, htS⟩).lift Subtype.val fun _ _ h ↦ Digraph.induce_adj.mp h)
    have ht_in_pos : 1 ≤ DW.inDegree t := by
      rcases Relation.ReflTransGen.cases_tail hst_DW with hst' | ⟨x, _, hxt⟩
      · exact absurd hst'.symm hst
      · exact Digraph.inDegree_pos_iff.mpr ⟨x, hxt⟩
    have ht_out0 : DW.outDegree t = 0 :=
      Digraph.isSink_iff_outDegree_eq_zero.mp (ht.anti (edgeSetDigraph_le D (W : Set _)))
    have hsum := (Digraph.sum_outDegree_eq_sum_inDegree DW).symm
    have hsum_diff : (DW.inDegree s : ℤ) - DW.outDegree s +
        ((DW.inDegree t : ℤ) - DW.outDegree t) = 0 := by
      have hz : ∑ v : V, ((DW.inDegree v : ℤ) - DW.outDegree v) = 0 := by
        simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, sub_self]
      have hz2 := Fintype.sum_eq_add s t hst (f := fun v ↦ (DW.inDegree v : ℤ) - DW.outDegree v)
        fun v ⟨hvs, hvt⟩ ↦ by dsimp only [DW]; rw [hcons v hvs hvt, sub_self]
      omega
    have hs_le' : DW.outDegree s ≤ 1 := hs_le
    refine ⟨excessAt_edgeSet_eq_ite_of_deg D W hst
      (by change (DW.inDegree s : ℤ) - DW.outDegree s = -1; omega)
      (by change (DW.inDegree t : ℤ) - DW.outDegree t = 1; omega) hcons, ?_⟩
    rw [activeSCCOutEdge_iff]
    intro C ⟨u₀, hu₀_car, hu₀_act⟩ hC_ne
    have hu₀S : u₀ ∈ S := (mem_activeTerminalSet D s t (W : Set _) u₀).mpr (.inl hu₀_act)
    have hu₀t_DW : ReflTransGen DW.Adj u₀ t :=
      reflTransGen_edgeSet_to_sink_of_tarjan D (W : Set _)
        ((hsc.reflTransGen ⟨u₀, hu₀S⟩ ⟨t, htS⟩).lift Subtype.val fun _ _ h ↦
          Digraph.induce_adj.mp h)
    by_contra hno_out
    push Not at hno_out
    have hC_sink : C.IsSink := Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y hxy ↦
      by_contra fun hy ↦ by
        obtain ⟨e, he⟩ := (edgeSetDigraph_adj D _ x y).mp hxy
        exact hno_out x hx y hy e he
    exact hC_ne (scc_eq_singleton_of_sink_mem ht
      (hC_sink.mem_carrier_of_reflTransGen hu₀_car hu₀t_DW))
  · rintro ⟨hbal, hout⟩
    obtain ⟨p, _, hp_mem⟩ := (exists_trail_of_edgeSet_iff D hst ht W).mpr ⟨hbal, hout⟩
    have hs_act : DW.IsActive s := by
      have hs := (excessAt_edgeSet_indicator D W s).symm.trans (hbal s)
      simp [hst] at hs; rw [Digraph.isActive_iff_outDegree_add_inDegree_pos]; dsimp only [DW]; omega
    have ht_act : DW.IsActive t := by
      have ht' := (excessAt_edgeSet_indicator D W t).symm.trans (hbal t)
      simp [hst.symm] at ht'
      rw [Digraph.isActive_iff_outDegree_add_inDegree_pos]; dsimp only [DW]; omega
    have hact_walk : ∀ u : V, DW.IsActive u →
        ReflTransGen DW.Adj s u ∧ ReflTransGen DW.Adj u t := by
      intro u hu
      have hpW : ∀ a ∈ p.arrows, a ∈ (W : Set _) := fun a ha ↦ (hp_mem a).mp ha
      obtain ⟨w, huw | hwu⟩ := hu
      · obtain ⟨e, heW⟩ := (edgeSetDigraph_adj D _ u w).mp huw
        obtain ⟨hsu, hwt⟩ := reflTransGen_edgeSet_split_of_arrow p hpW e ((hp_mem _).mpr heW)
        exact ⟨hsu, (ReflTransGen.single huw).trans hwt⟩
      · obtain ⟨e, heW⟩ := (edgeSetDigraph_adj D _ w u).mp hwu
        obtain ⟨hsw, hut⟩ := reflTransGen_edgeSet_split_of_arrow p hpW e ((hp_mem _).mpr heW)
        exact ⟨hsw.tail hwu, hut⟩
    have hact_mem : ∀ u ∈ S, DW.IsActive u := fun u hu ↦ by
      rcases (mem_activeTerminalSet D s t (W : Set _) u).mp hu with hu' | rfl | rfl
      exacts [hu', hs_act, ht_act]
    have hts_arc : ((tarjanAuxDigraph D s t (W : Set _)).induce S).Adj ⟨t, htS⟩ ⟨s, hsS⟩ :=
      Digraph.induce_adj.mpr ((tarjanAuxDigraph_adj D s t (W : Set _) t s).mpr (.inr ⟨rfl, rfl⟩))
    intro ⟨u, hu⟩ ⟨v, hv⟩
    have hut := (reflTransGen_induce_activeTerminalSet_of_edgeSet D (W : Set _) hu
      (hact_walk u (hact_mem u hu)).2).2
    have hsv := (reflTransGen_induce_activeTerminalSet_of_edgeSet D (W : Set _) hsS
      (hact_walk v (hact_mem v hv)).1).2
    exact (hut.tail hts_arc).trans hsv

/-- Strong connectivity of `tarjanAuxDigraph` on `activeTerminalSet` iff `W` forms a single
`s`–`t` trail. -/
theorem tarjanAux_isStronglyConnected_iff_exists_trail {V : Type*} [Fintype V]
    (D : Digraph V) {s t : V} (hst : s ≠ t) (ht : D.IsSink t)
    (W : Finset (Σ u v : V, D.AdjHom u v))
    (hs_le : (edgeSetDigraph D (W : Set _)).outDegree s ≤ 1)
    (hcons : ∀ v : V, v ≠ s → v ≠ t →
      (edgeSetDigraph D (W : Set _)).inDegree v =
        (edgeSetDigraph D (W : Set _)).outDegree v) :
    ((tarjanAuxDigraph D s t (W : Set _)).induce
        (activeTerminalSet D s t (W : Set _))).IsStronglyConnected ↔
      ∃ p : ArrowWalk D.AdjHom s t, IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ a ∈ W := by
  classical
  exact (tarjanAux_isStronglyConnected_iff D hst ht W hs_le hcons).trans
    (exists_trail_of_edgeSet_iff D hst ht W).symm

end TarjanSingleSCCCheck

section TrailConservationAndCuts

/-- Single-component relaxed conservation (`\eqref{eq:flow_trails_1}`,
`\eqref{eqn:flow-conservation-trail}`, binary `x`). -/
def SatisfiesSingleTrailCons {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
  (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e ≤ 1) ∧
  (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0)

/-- Definitional equality for `SatisfiesSingleTrailCons`. -/
theorem satisfiesSingleTrailCons_def {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) :
    SatisfiesSingleTrailCons N x =
      ((∀ u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
        (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e ≤ 1) ∧
        (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0)) := by rfl

/-- Biconditional characterization for `SatisfiesSingleTrailCons`. -/
theorem satisfiesSingleTrailCons_iff {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) :
    SatisfiesSingleTrailCons N x ↔
      (∀ u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) ∧
      (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x e ≤ 1) ∧
      (∀ v : V, v ≠ N.source → v ≠ N.sink → excessAt x v = 0) := by rfl

/-- Relaxed trail flow conservation (`\eqref{eq:flow_trails_1}`,
`\eqref{eqn:flow-conservation-trail}`) across all `k` components. -/
def SatisfiesTrailCons {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) : Prop :=
  (∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
  (∀ i : Fin k, ∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e ≤ 1) ∧
  (∀ (i : Fin k) (v : V), v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0)

/-- Definitional equality for `SatisfiesTrailCons`. -/
theorem satisfiesTrailCons_def {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesTrailCons N x =
      ((∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
        (∀ i : Fin k, ∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e ≤ 1) ∧
        (∀ (i : Fin k) (v : V), v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0)) := by rfl

/-- Biconditional characterization for `SatisfiesTrailCons`. -/
theorem satisfiesTrailCons_iff {V : Type*} [Fintype V] (N : FlowNetwork V) {k : ℕ}
    (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesTrailCons N x ↔
      (∀ i u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x i e : ℤ) : ℝ)) ∧
      (∀ i : Fin k, ∑ v : V, ∑ e : N.digraph.AdjHom N.source v, x i e ≤ 1) ∧
      (∀ (i : Fin k) (v : V), v ≠ N.source → v ≠ N.sink → excessAt (x i) v = 0) := by rfl

/-- `SatisfiesTrailCons` holds across all `k` indices iff `SatisfiesSingleTrailCons` holds for
each component. -/
theorem satisfiesTrailCons_iff_forall_single {V : Type*} [Fintype V] (N : FlowNetwork V)
    {k : ℕ} (x : Fin k → Assignment N.digraph.AdjHom ℤ) :
    SatisfiesTrailCons N x ↔ ∀ i : Fin k, SatisfiesSingleTrailCons N (x i) := by
  rw [satisfiesTrailCons_iff]; simp only [satisfiesSingleTrailCons_iff, forall_and]

/-- `C : SCSubgraph N.digraph` violates `\eqref{eq:trails-elim}` for `x` when `N.sink ∉ C.verts`,
all edges in `C.edges` have `x = 1`, and all edges in `C.outEdges` have `x = 0`. -/
def IsViolatingSCSubgraph {V : Type*} [Fintype V] (N : FlowNetwork V)
    (C : SCSubgraph N.digraph) (x : Assignment N.digraph.AdjHom ℤ) : Prop :=
  N.sink ∉ C.verts ∧ (∀ a ∈ C.edges, x a.2.2 = 1) ∧ (∀ a ∈ C.outEdges, x a.2.2 = 0)

/-- Definitional equality for `IsViolatingSCSubgraph`. -/
theorem isViolatingSCSubgraph_def {V : Type*} [Fintype V] (N : FlowNetwork V)
    (C : SCSubgraph N.digraph) (x : Assignment N.digraph.AdjHom ℤ) :
    IsViolatingSCSubgraph N C x =
      (N.sink ∉ C.verts ∧
        (∀ a ∈ C.edges, x a.2.2 = 1) ∧ (∀ a ∈ C.outEdges, x a.2.2 = 0)) := by rfl

/-- Biconditional characterization for `IsViolatingSCSubgraph`. -/
theorem isViolatingSCSubgraph_iff {V : Type*} [Fintype V] (N : FlowNetwork V)
    (C : SCSubgraph N.digraph) (x : Assignment N.digraph.AdjHom ℤ) :
    IsViolatingSCSubgraph N C x ↔
      N.sink ∉ C.verts ∧
        (∀ a ∈ C.edges, x a.2.2 = 1) ∧ (∀ a ∈ C.outEdges, x a.2.2 = 0) := by rfl

private lemma int_isBinary_iff {x : ℤ} :
    Optimization.IsBinary (x : ℝ) ↔ x = 0 ∨ x = 1 :=
  ⟨fun h ↦ h.imp Int.cast_eq_zero.mp fun h1 ↦ by exact_mod_cast h1,
    fun h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])⟩

private lemma exists_outEdges_mem_of_arrowWalk_to_not_mem {V : Type*} [Fintype V]
    {D : Digraph V} (C : SCSubgraph D) :
    ∀ {u v : V} (p : ArrowWalk D.AdjHom u v),
      (∃ a ∈ C.edges, a ∈ p.arrows) → v ∉ C.verts → ∃ a ∈ C.outEdges, a ∈ p.arrows
  | _, _, .nil _, ⟨_, _, ha⟩, _ => by simp at ha
  | _, _, .cons q e, ⟨a₀, ha₀C, ha₀p⟩, hv_not => by
    let ae : Σ x y : V, D.AdjHom x y := ⟨_, _, e⟩
    have hae_notC : ae ∉ C.edges := fun h ↦ hv_not (C.edges_mem_verts ae h).2
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha₀p
    have hq_hit : ∃ a ∈ C.edges, a ∈ q.arrows := by
      rcases ha₀p with ha₀q | rfl
      · exact ⟨a₀, ha₀C, ha₀q⟩
      · exact absurd ha₀C hae_notC
    by_cases hy : ae.1 ∈ C.verts
    · refine ⟨ae, (SCSubgraph.mem_outEdges C ae).mpr ⟨hy, hae_notC⟩, ?_⟩
      rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]; exact .inr rfl
    · obtain ⟨a, ha_out, ha_q⟩ := exists_outEdges_mem_of_arrowWalk_to_not_mem C q hq_hit hy
      exact ⟨a, ha_out, by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inl ha_q⟩

/-- Any binary indicator `x` of an `s`–`t` walk `p` satisfies `SatisfiesTrailElimImp C x` for
every `C : SCSubgraph N.digraph`. -/
theorem satisfiesTrailElimImp_of_trail {V : Type*} [Fintype V] (N : FlowNetwork V)
    {p : ArrowWalk N.digraph.AdjHom N.source N.sink} {x : Assignment N.digraph.AdjHom ℤ}
    (hx_bin : ∀ u v (e : N.digraph.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ))
    (hx_mem : ∀ a, x a.2.2 = 1 ↔ a ∈ p.arrows) (C : SCSubgraph N.digraph) :
    SatisfiesTrailElimImp C x := by
  classical
  rw [satisfiesTrailElimImp_iff]
  intro hsum
  have hall_C : ∀ a ∈ C.edges, a ∈ p.arrows := by
    by_contra hnot; push Not at hnot; obtain ⟨a₀, ha₀C, ha₀p⟩ := hnot
    have ha₀_0 : x a₀.2.2 = 0 := by
      rcases int_isBinary_iff.mp (hx_bin a₀.1 a₀.2.1 a₀.2.2) with h0 | h1
      · exact h0
      · exact absurd ((hx_mem a₀).mp h1) ha₀p
    have hle : ∑ a ∈ C.edges, x a.2.2 ≤ ∑ _ ∈ C.edges.erase a₀, (1 : ℤ) := by
      rw [← Finset.add_sum_erase C.edges (fun a ↦ x a.2.2) ha₀C, ha₀_0, zero_add]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rcases int_isBinary_iff.mp (hx_bin a.1 a.2.1 a.2.2) with h0 | h1 <;> omega
    have hcard_er := Finset.card_erase_add_one ha₀C
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hle; omega
  obtain ⟨a₀, ha₀⟩ := C.edges_nonempty
  obtain ⟨a₁, ha₁_out, ha₁_p⟩ := exists_outEdges_mem_of_arrowWalk_to_not_mem C p
    ⟨a₀, ha₀, hall_C a₀ ha₀⟩ (C.sink_not_mem_verts N.isSink_sink)
  have ha₁_x : x a₁.2.2 = 1 := (hx_mem a₁).mpr ha₁_p
  have hge : ∑ a ∈ C.outEdges, x a.2.2 ≥ x a₁.2.2 := by
    refine Finset.single_le_sum (f := fun a ↦ x a.2.2) (fun a _ ↦ ?_) ha₁_out
    rcases int_isBinary_iff.mp (hx_bin a.1 a.2.1 a.2.2) with h0 | h1 <;> omega
  omega

/-- A binary assignment matching the arrow membership of a trail `p` equals
`walkAssignment p 1`. -/
theorem walkAssignment_trail_eq_indicator {V : Type*} {D : Digraph V} {s t : V}
    (p : ArrowWalk D.AdjHom s t) (htr : IsTrail p) (x : Assignment D.AdjHom ℤ)
    (hx_bin : ∀ u v (e : D.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ))
    (hmem : ∀ u v (e : D.AdjHom u v),
      x e = 1 ↔ (⟨u, v, e⟩ : Σ a b : V, D.AdjHom a b) ∈ p.arrows) :
    x = walkAssignment p (1 : ℤ) := by
  classical
  funext u v e; rw [walkAssignment_eq_count, one_mul]
  rcases int_isBinary_iff.mp (hx_bin u v e) with hx0 | hx1
  · have hnm : (⟨u, v, e⟩ : Σ a b : V, D.AdjHom a b) ∉ p.arrows := fun hm ↦ by
      have := (hmem u v e).mpr hm; omega
    rw [hx0, List.count_eq_zero.mpr hnm]; simp
  · rw [hx1, List.count_eq_one_of_mem htr ((hmem u v e).mp hx1)]; simp

/-- The unit assignment `walkAssignment p 1` of any `s`–`t` trail `p` satisfies
`SatisfiesSingleTrailCons N`. -/
theorem single_trail_cons_of_trail {V : Type*} [Fintype V] (N : FlowNetwork V)
    (p : ArrowWalk N.digraph.AdjHom N.source N.sink) (htr : IsTrail p) :
    SatisfiesSingleTrailCons N (walkAssignment p (1 : ℤ)) := by
  classical
  rw [satisfiesSingleTrailCons_iff]
  refine ⟨fun u v e ↦ ?_, ?_, fun v hvs hvt ↦ ?_⟩
  · rw [walkAssignment_eq_count, one_mul]
    by_cases h : (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ p.arrows
    · rw [List.count_eq_one_of_mem htr h]; simp
    · rw [List.count_eq_zero.mpr h]; simp
  · have hbal := excessAt_walkAssignment p (1 : ℤ) N.source
    have hsum_in : ∑ u : V, ∑ e : N.digraph.AdjHom u N.source, walkAssignment p (1 : ℤ) e = 0 :=
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦
        absurd e.down (N.isSource_source u)
    rw [excessAt_def, hsum_in, zero_sub] at hbal
    by_cases hst : N.source = N.sink
    · simp only [hst, sub_self] at hbal; omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hst), zero_sub,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hbal; omega
  · rw [excessAt_walkAssignment, ite_eq_right_iff.mpr (fun h ↦ absurd h hvt),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvs), sub_self]

/-- **Cut-generation step (Algorithm 1, )**: any nonzero binary `x` satisfying
`SatisfiesSingleTrailCons N x` that is not induced by an `s`–`t` trail yields a violating
`SCSubgraph` with `N.sink ∉ C.verts`. -/
theorem exists_violating_scSubgraph_of_not_trail {V : Type*} [Fintype V] (N : FlowNetwork V)
    (x : Assignment N.digraph.AdjHom ℤ) (hx : SatisfiesSingleTrailCons N x) (hne : x ≠ 0)
    (hnot : ¬ ∃ p : ArrowWalk N.digraph.AdjHom N.source N.sink,
      IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ x a.2.2 = 1) :
    ∃ C : SCSubgraph N.digraph, IsViolatingSCSubgraph N C x := by
  classical
  have hex : ∃ u v : V, ∃ e : N.digraph.AdjHom u v, x e ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext fun u ↦ funext fun v ↦ funext fun e ↦ h u v e)
  obtain ⟨u₀, v₀, e₀, he₀⟩ := hex
  have hst : N.source ≠ N.sink := N.source_ne_sink_of_nonempty_edge ⟨⟨u₀, v₀, e₀⟩⟩
  let W : Finset (Σ u v : V, N.digraph.AdjHom u v) := Finset.univ.filter fun a ↦ x a.2.2 = 1
  have hW_mem : ∀ a : Σ u v : V, N.digraph.AdjHom u v, a ∈ W ↔ x a.2.2 = 1 := fun a ↦ by simp [W]
  have hW_ind_app : ∀ u w (e : N.digraph.AdjHom u w),
      (if (⟨u, w, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ W then (1 : ℤ) else 0) = x e := by
    intro u w e; rcases int_isBinary_iff.mp (hx.1 u w e) with h0 | h1
    · simp [W, h0]
    · simp [W, h1]
  have hW_fn : (fun ⦃u w : V⦄ (e : N.digraph.AdjHom u w) ↦
      if (⟨u, w, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ W then (1 : ℤ) else 0) = x :=
    funext fun u ↦ funext fun w ↦ funext fun e ↦ hW_ind_app u w e
  have hW_ne : W.Nonempty := by
    rcases int_isBinary_iff.mp (hx.1 u₀ v₀ e₀) with h0 | h1
    · exact absurd h0 he₀
    · exact ⟨⟨u₀, v₀, e₀⟩, (hW_mem _).mpr h1⟩
  let DW := edgeSetDigraph N.digraph (W : Set (Σ u v : V, N.digraph.AdjHom u v))
  have hDW_in_s : DW.inDegree N.source = 0 :=
    Digraph.isSource_iff_inDegree_eq_zero.mp (N.isSource_source.anti (edgeSetDigraph_le _ _))
  have hDW_out_t : DW.outDegree N.sink = 0 :=
    Digraph.isSink_iff_outDegree_eq_zero.mp (N.isSink_sink.anti (edgeSetDigraph_le _ _))
  have hDW_out_s : DW.outDegree N.source ≤ 1 := by
    have hsum := sum_edgeSet_indicator_out N.digraph W N.source
    simp_rw [hW_ind_app] at hsum; have hle := hx.2.1; dsimp only [DW]; omega
  have hDW_mid : ∀ v : V, v ≠ N.source → v ≠ N.sink → DW.inDegree v = DW.outDegree v := by
    intro v hvs hvt; have hsum := excessAt_edgeSet_indicator N.digraph W v
    rw [hW_fn, hx.2.2 v hvs hvt] at hsum; dsimp only [DW]; omega
  have hDW_st := sink_inDegree_eq_source_outDegree DW hst hDW_in_s hDW_out_t hDW_mid
  have hS_ex : ∃ S : DW.SCC, S.IsSink ∧ (∃ u ∈ S.carrier, DW.IsActive u) ∧
      S.carrier ≠ {N.sink} := by
    by_cases hbal : ∀ v : V, excessAt x v =
        (if v = N.source then -1 else 0) + (if v = N.sink then 1 else 0)
    · have hnot_out : ¬ ActiveSCCOutEdge N.digraph (W : Set _) N.sink := by
        intro hout
        obtain ⟨p, hp_tr, hp_mem⟩ :=
          (exists_trail_of_edgeSet_iff N.digraph hst N.isSink_sink W).mpr ⟨hW_fn ▸ hbal, hout⟩
        exact hnot ⟨p, hp_tr, fun a ↦ (hp_mem a).trans (hW_mem a)⟩
      rw [activeSCCOutEdge_iff] at hnot_out; push Not at hnot_out
      obtain ⟨S, ⟨u, hu, hu_act⟩, hS_ne, hno_out⟩ := hnot_out
      exact ⟨S, Digraph.SCC.isSink_iff_forall_adj.mpr fun a ha b hab ↦
        by_contra fun hb ↦ by
          obtain ⟨e, heW⟩ := (edgeSetDigraph_adj N.digraph _ a b).mp hab
          exact hno_out a ha b hb e heW, ⟨u, hu, hu_act⟩, hS_ne⟩
    · have hDW_out_s0 : DW.outDegree N.source = 0 := by
        by_contra hne0; apply hbal; intro v; rw [← hW_fn]
        dsimp only [DW] at hDW_in_s hDW_out_t hDW_out_s hDW_st hne0
        exact excessAt_edgeSet_eq_ite_of_deg N.digraph W hst (by omega) (by omega) hDW_mid v
      have ht_inact : ¬ DW.IsActive N.sink := by
        rw [Digraph.isActive_iff_outDegree_add_inDegree_pos]; omega
      obtain ⟨a_ex, ha_ex⟩ := hW_ne
      obtain ⟨S, hS_sink, _, w, hw_car, hw_act⟩ := exists_active_in_sink_scc DW
        (Digraph.IsActive.of_adj_left ((edgeSetDigraph_adj N.digraph _ a_ex.1 a_ex.2.1).mpr
          ⟨a_ex.2.2, Finset.mem_coe.mpr ha_ex⟩))
      exact ⟨S, hS_sink, ⟨w, hw_car, hw_act⟩, fun hEq ↦ by
        rw [hEq, Set.mem_singleton_iff] at hw_car; exact ht_inact (hw_car ▸ hw_act)⟩
  obtain ⟨S, hS_sink, ⟨u₁, hu₁_car, hu₁_act⟩, hS_ne⟩ := hS_ex
  have hsink_not : N.sink ∉ S.carrier := fun ht_car ↦
    hS_ne (scc_eq_singleton_of_sink_mem N.isSink_sink ht_car)
  let Cedges : Finset (Σ u v : V, N.digraph.AdjHom u v) :=
    W.filter fun a ↦ a.1 ∈ S.finset ∧ a.2.1 ∈ S.finset
  have hCedges_ne : Cedges.Nonempty := by
    have hu₁_out : ∃ w : V, DW.Adj u₁ w := by
      rcases hu₁_act with ⟨w, huw | hwu⟩
      · exact ⟨w, huw⟩
      · have hne_s : u₁ ≠ N.source := fun h ↦
          N.isSource_source w (h ▸ ((edgeSetDigraph_adj N.digraph _ w u₁).mp hwu).choose.down)
        have hne_t : u₁ ≠ N.sink := fun h ↦ hsink_not (h ▸ hu₁_car)
        exact Digraph.outDegree_pos_iff.mp
          ((hDW_mid u₁ hne_s hne_t) ▸ Digraph.inDegree_pos_iff.mpr ⟨w, hwu⟩)
    obtain ⟨w, hw_adj⟩ := hu₁_out
    obtain ⟨e, heW⟩ := (edgeSetDigraph_adj N.digraph _ u₁ w).mp hw_adj
    exact ⟨⟨u₁, w, e⟩, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heW,
      S.mem_finset.mpr hu₁_car,
      S.mem_finset.mpr (hS_sink.mem_carrier_of_adj hu₁_car hw_adj)⟩⟩
  have hSC : ((edgeSetDigraph N.digraph (Cedges : Set _)).induce
      (S.finset : Set V)).IsStronglyConnected := by
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have hrt := (Digraph.isStronglyConnected_induce_scc S).reflTransGen
      ⟨a, S.mem_finset.mp ha⟩ ⟨b, S.mem_finset.mp hb⟩
    refine hrt.lift
      (fun z : S.carrier ↦
        (⟨z.1, S.mem_finset.mpr (Digraph.SCC.mem_carrier.mp z.2)⟩ : (S.finset : Set V)))
      fun u v huv ↦ ?_
    dsimp only [Function.onFun]
    rw [Digraph.induce_adj] at huv ⊢
    rw [edgeSetDigraph_adj] at huv ⊢
    obtain ⟨e, heW⟩ := huv
    exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp heW,
      S.mem_finset.mpr (Digraph.SCC.mem_carrier.mp u.2),
      S.mem_finset.mpr (Digraph.SCC.mem_carrier.mp v.2)⟩)⟩
  refine ⟨⟨S.finset, Cedges, hCedges_ne, fun a ha ↦ (Finset.mem_filter.mp ha).2, hSC⟩,
    fun h ↦ hsink_not (S.mem_finset.mp h),
    fun a ha ↦ (hW_mem a).mp (Finset.mem_filter.mp ha).1, fun a ha ↦ ?_⟩
  rw [SCSubgraph.mem_outEdges] at ha
  rcases int_isBinary_iff.mp (hx.1 a.1 a.2.1 a.2.2) with h0 | h1
  · exact h0
  · have haW : a ∈ W := (hW_mem a).mpr h1
    have ha2 : a.2.1 ∈ S.finset := S.mem_finset.mpr
      (hS_sink.mem_carrier_of_adj (S.mem_finset.mp ha.1)
        ((edgeSetDigraph_adj N.digraph _ a.1 a.2.1).mpr ⟨a.2.2, Finset.mem_coe.mpr haW⟩))
    exact absurd (Finset.mem_filter.mpr ⟨haW, ha.1, ha2⟩) ha.2

end TrailConservationAndCuts

end Papers.arxiv_2209_00042
