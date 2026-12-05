module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fernando H. C. Dias, Lucia Williams, Brendan Mumey, and Alexandru I. Tomescu, "Minimum Flow
Decomposition in Graphs with Cycles using Integer Linear Programming", arXiv:2209.00042 (v1),
https://arxiv.org/abs/2209.00042. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_00042.Network
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Edge-Set Subdigraphs, Strongly Connected Subgraphs, and Trail Elimination

First part of the formalization of Section 3.2 and Appendix B
of Dias, Williams, Mumey, and Tomescu (`arXiv:2209.00042v1`):

1. **Edge-set subdigraphs and Lemma 1 (`edgeSetDigraph`, `exists_trail_of_edgeSet_iff`)**:
   characterizes when an edge set `W` orders into an `s`–`t` trail via unit excess conservation
   and `ActiveSCCOutEdge`.
2. **Strongly connected subgraphs (`SCSubgraph`, `SCSubgraph.outEdges`, `fullSCSubgraphSet`)**:
   nonempty strongly connected subgraphs `C` of `D`, their outgoing boundary `\delta^+(C) \ E(C)`,
   and finiteness of `SCSubgraph D`.
3. **Trail elimination and Remark 3 (`SatisfiesTrailElimImp`, `SatisfiesTrailElimDisj`,
   `SatisfiesSubTrail`, `exists_satisfiesSubTrail_iff`)**: equivalence between implicative trail
   elimination (`\eqref{eq:trails-elim}`), disjunctive trail elimination
   (`\eqref{eq:trails-disjunction}`), and the big-$M$ linearization `SatisfiesSubTrail` for
   `M ≥ |C|`.
-/

public section

namespace Papers.arxiv_2209_00042

open Finset Relation TauCeti

section EdgeSetSubdigraphAndLemma1

/-- Subdigraph of `D` whose arcs are the pairs `(u, v)` having an arrow in `W`. -/
def edgeSetDigraph {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) : Digraph V where
  Adj u v := ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W

/-- Definitional equality for `edgeSetDigraph`. -/
theorem edgeSetDigraph_def {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) :
    edgeSetDigraph D W = ⟨fun u v ↦ ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W⟩ := by rfl

/-- Adjacency characterization for `edgeSetDigraph`. -/
@[simp, grind =]
theorem edgeSetDigraph_adj {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (u v : V) :
    (edgeSetDigraph D W).Adj u v ↔ ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W := by rfl

/-- `edgeSetDigraph D W` is a spanning subdigraph of `D`. -/
theorem edgeSetDigraph_le {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) : edgeSetDigraph D W ≤ D :=
  fun _ _ ⟨e, _⟩ ↦ e.down

/-- Condition (2) of Lemma 1: every strongly connected
component `C` of `edgeSetDigraph D W` containing an active vertex and different from `{t}` has
at least one outgoing `W`-edge leaving `C`. -/
def ActiveSCCOutEdge {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (t : V) : Prop :=
  ∀ C : (edgeSetDigraph D W).SCC,
    (∃ u ∈ C.carrier, (edgeSetDigraph D W).IsActive u) → C.carrier ≠ {t} →
    ∃ u ∈ C.carrier, ∃ v ∉ C.carrier, ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W

/-- Definitional equality for `ActiveSCCOutEdge`. -/
theorem activeSCCOutEdge_def {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (t : V) :
    ActiveSCCOutEdge D W t =
      (∀ C : (edgeSetDigraph D W).SCC,
        (∃ u ∈ C.carrier, (edgeSetDigraph D W).IsActive u) → C.carrier ≠ {t} →
        ∃ u ∈ C.carrier, ∃ v ∉ C.carrier, ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W) := by rfl

/-- Biconditional characterization for `ActiveSCCOutEdge`. -/
theorem activeSCCOutEdge_iff {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) (t : V) :
    ActiveSCCOutEdge D W t ↔
      ∀ C : (edgeSetDigraph D W).SCC,
        (∃ u ∈ C.carrier, (edgeSetDigraph D W).IsActive u) → C.carrier ≠ {t} →
        ∃ u ∈ C.carrier, ∃ v ∉ C.carrier, ∃ e : D.AdjHom u v, ⟨u, v, e⟩ ∈ W := by rfl

/-- Canonical digraph homomorphism from `edgeSetDigraph D W` into `D`. -/
def edgeSetDigraphHom {V : Type*} (D : Digraph V)
    (W : Set (Σ u v : V, D.AdjHom u v)) : (edgeSetDigraph D W).Hom D where
  toFun := id
  map_rel' hadj := hadj.choose.down

private def liftEdgeSetArrow {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)}
    (a : Σ u v : V, (edgeSetDigraph D W).AdjHom u v) : Σ u v : V, D.AdjHom u v :=
  ⟨a.1, a.2.1, ⟨a.2.2.down.choose.down⟩⟩

private lemma liftEdgeSetArrow_injective {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)} :
    Function.Injective (liftEdgeSetArrow (D := D) (W := W)) := by
  rintro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ h
  obtain ⟨rfl, hv⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hv)
  simp [Subsingleton.elim e₁ e₂]

private lemma liftEdgeSetArrow_mem {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)}
    (a : Σ u v : V, (edgeSetDigraph D W).AdjHom u v) : liftEdgeSetArrow a ∈ W := by
  rcases a with ⟨u, v, ⟨e, he⟩⟩
  simpa [liftEdgeSetArrow, Subsingleton.elim ⟨e.down⟩ e] using he

/-- Restricts an `ArrowWalk` in `D` whose arrows all lie in `W` to an `ArrowWalk` in
`edgeSetDigraph D W`. -/
def restrictArrowWalk {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)} :
    ∀ {s t : V} (p : ArrowWalk D.AdjHom s t),
      (∀ a ∈ p.arrows, a ∈ W) → ArrowWalk (edgeSetDigraph D W).AdjHom s t
  | _, _, .nil s, _ => .nil s
  | _, _, .cons q e, hp =>
    have hq : ∀ a ∈ q.arrows, a ∈ W := fun a ha ↦
      hp a (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inl ha)
    have he : (⟨_, _, e⟩ : Σ u v : V, D.AdjHom u v) ∈ W :=
      hp _ (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inr (by simp))
    (restrictArrowWalk q hq).cons ⟨⟨e, he⟩⟩

/-- Mapping `restrictArrowWalk p hp` back into `D` via `edgeSetDigraphHom` preserves `arrows`. -/
theorem arrows_mapArrowWalk_restrictArrowWalk {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)} :
    ∀ {s t : V} (p : ArrowWalk D.AdjHom s t) (hp : ∀ a ∈ p.arrows, a ∈ W),
      ((edgeSetDigraphHom D W).mapArrowWalk (restrictArrowWalk p hp)).arrows = p.arrows
  | _, _, .nil s, _ => by simp [restrictArrowWalk]
  | _, _, .cons q e, hp => by
    have hq : ∀ a ∈ q.arrows, a ∈ W := fun a ha ↦
      hp a (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inl ha)
    have ih := arrows_mapArrowWalk_restrictArrowWalk q hq
    simp only [restrictArrowWalk, Digraph.Hom.arrows_mapArrowWalk, ArrowWalk.arrows_cons,
      List.map_append, List.map_singleton] at ih ⊢
    rw [ih]; rfl

/-- Sum of the `W`-indicator over outgoing arrows at `v` equals the outdegree of `v` in
`edgeSetDigraph D W`. -/
theorem sum_edgeSet_indicator_out {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (W : Finset (Σ u v : V, D.AdjHom u v)) (v : V) :
    (∑ w : V, ∑ e : D.AdjHom v w,
      if (⟨v, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) =
      ((edgeSetDigraph D (W : Set _)).outDegree v : ℤ) := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases h : (edgeSetDigraph D (W : Set _)).Adj v w
  · obtain ⟨e₀, he₀⟩ := h
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨e₀, he₀⟩ hn,
      Fintype.sum_eq_single e₀ fun e he ↦ absurd (Subsingleton.elim e e₀) he]
    simp [Finset.mem_coe.mp he₀]
  · rw [ite_eq_right_iff.mpr fun ha ↦ absurd ha h]
    exact Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun hm ↦
      absurd ⟨e, Finset.mem_coe.mpr hm⟩ h

private lemma sum_edgeSet_indicator_in {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (W : Finset (Σ u v : V, D.AdjHom u v)) (v : V) :
    (∑ u : V, ∑ e : D.AdjHom u v,
      if (⟨u, v, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) =
      ((edgeSetDigraph D (W : Set _)).inDegree v : ℤ) := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : (edgeSetDigraph D (W : Set _)).Adj u v
  · obtain ⟨e₀, he₀⟩ := h
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨e₀, he₀⟩ hn,
      Fintype.sum_eq_single e₀ fun e he ↦ absurd (Subsingleton.elim e e₀) he]
    simp [Finset.mem_coe.mp he₀]
  · rw [ite_eq_right_iff.mpr fun ha ↦ absurd ha h]
    exact Finset.sum_eq_zero fun e _ ↦ ite_eq_right_iff.mpr fun hm ↦
      absurd ⟨e, Finset.mem_coe.mpr hm⟩ h

/-- Excess of the `W`-indicator at `v` equals `inDegree v - outDegree v` in
`edgeSetDigraph D W`. -/
theorem excessAt_edgeSet_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (W : Finset (Σ u v : V, D.AdjHom u v)) (v : V) :
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦
      if (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) v =
      ((edgeSetDigraph D (W : Set _)).inDegree v : ℤ) -
        ((edgeSetDigraph D (W : Set _)).outDegree v : ℤ) := by
  rw [excessAt_def, sum_edgeSet_indicator_in, sum_edgeSet_indicator_out]

/-- Expresses `excessAt` of the `W`-indicator as `-1` at `s`, `+1` at `t`, and `0` elsewhere from
degree assumptions in `edgeSetDigraph D W`. -/
theorem excessAt_edgeSet_eq_ite_of_deg {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (W : Finset (Σ u v : V, D.AdjHom u v))
    {s t : V} (hst : s ≠ t)
    (hs : ((edgeSetDigraph D (W : Set _)).inDegree s : ℤ) -
      (edgeSetDigraph D (W : Set _)).outDegree s = -1)
    (ht : ((edgeSetDigraph D (W : Set _)).inDegree t : ℤ) -
      (edgeSetDigraph D (W : Set _)).outDegree t = 1)
    (hmid : ∀ v : V, v ≠ s → v ≠ t →
      (edgeSetDigraph D (W : Set _)).inDegree v =
        (edgeSetDigraph D (W : Set _)).outDegree v) (v : V) :
    excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦
      if (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) v =
      (if v = s then -1 else 0) + (if v = t then 1 else 0) := by
  rw [excessAt_edgeSet_indicator]
  by_cases hvs : v = s
  · subst hvs; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hst)]; exact hs
  · by_cases hvt : v = t
    · subst hvt; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvs),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact ht
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvs),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hvt)]
      have := hmid v hvs hvt; omega

/-- Every active vertex reaches a sink strongly connected component containing an active
vertex. -/
theorem exists_active_in_sink_scc {V : Type*} [Finite V] (D : Digraph V)
    {u : V} (hu : D.IsActive u) :
    ∃ S : D.SCC, S.IsSink ∧ D.toSCC u ≤ S ∧ ∃ w ∈ S.carrier, D.IsActive w := by
  obtain ⟨S, hS, hle⟩ := D.exists_isSink_le (D.toSCC u)
  obtain ⟨v, hv⟩ := S.carrier_nonempty
  have huv : ReflTransGen D.Adj u v := Digraph.toSCC_le_iff.mp (hv.symm ▸ hle)
  refine ⟨S, hS, hle, ?_⟩
  rcases Relation.ReflTransGen.cases_tail huv with rfl | ⟨_, _, hxv⟩
  · exact ⟨v, hv, hu⟩
  · exact ⟨v, hv, Digraph.IsActive.of_adj_right hxv⟩

private lemma reflTransGen_edgeSet_to_target_of_active {V : Type*} [Finite V]
    (D : Digraph V) {t : V} (W : Set (Σ u v : V, D.AdjHom u v))
    (hout : ActiveSCCOutEdge D W t) {u : V} (hu : (edgeSetDigraph D W).IsActive u) :
    ReflTransGen (edgeSetDigraph D W).Adj u t := by
  obtain ⟨S, hS, hle, w, hw, hw_act⟩ := exists_active_in_sink_scc (edgeSetDigraph D W) hu
  have hSc : S.carrier = {t} := by
    by_contra hne
    obtain ⟨x, hx, y, hy, e, heW⟩ := hout S ⟨w, hw, hw_act⟩ hne
    exact hy (hS.mem_carrier_of_adj hx ⟨e, heW⟩)
  exact Digraph.toSCC_le_iff.mp ((hSc ▸ Set.mem_singleton t).symm ▸ hle)

/-- Any strongly connected component of `edgeSetDigraph D W` containing a sink `t` of `D` equals
`{t}`. -/
theorem scc_eq_singleton_of_sink_mem {V : Type*} {D : Digraph V}
    {W : Set (Σ u v : V, D.AdjHom u v)} {t : V} (ht : D.IsSink t)
    {C : (edgeSetDigraph D W).SCC} (ht_car : t ∈ C.carrier) : C.carrier = {t} := by
  ext x
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hxt ↦ hxt ▸ ht_car⟩
  exact ht.eq_of_reflTransGen
    ((C.reflTransGen_of_mem_carrier ht_car hx).lift id fun _ _ h ↦ edgeSetDigraph_le D W h)

/-- Handshaking consequence: when `s` has indegree `0`, `t` has outdegree `0`, and all internal
vertices are balanced, the indegree of `t` equals the outdegree of `s`. -/
theorem sink_inDegree_eq_source_outDegree {V : Type*} [Fintype V] (DW : Digraph V)
    {s t : V} (hst : s ≠ t) (hin_s : DW.inDegree s = 0) (hout_t : DW.outDegree t = 0)
    (hmid : ∀ v : V, v ≠ s → v ≠ t → DW.inDegree v = DW.outDegree v) :
    (DW.inDegree t : ℤ) = DW.outDegree s := by
  have hsum := (Digraph.sum_outDegree_eq_sum_inDegree DW).symm
  have hz : ∑ v : V, ((DW.inDegree v : ℤ) - DW.outDegree v) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Nat.cast_sum, hsum, sub_self]
  have hz2 : ∑ v : V, ((DW.inDegree v : ℤ) - DW.outDegree v) =
      ((DW.inDegree s : ℤ) - DW.outDegree s) + ((DW.inDegree t : ℤ) - DW.outDegree t) :=
    Fintype.sum_eq_add s t hst fun v ⟨hvs, hvt⟩ ↦ by rw [hmid v hvs hvt, sub_self]
  omega

/-- **Lemma 1**: an edge set `W` orders into an `s`–`t`
trail traversing every edge of `W` once iff (1) the indicator of `W` has excess `-1` at `s`, `+1`
at `t`, and `0` elsewhere, and (2) every active SCC of `edgeSetDigraph D W` other than `{t}` has
an outgoing edge in `W`. -/
theorem exists_trail_of_edgeSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] {s t : V} (hst : s ≠ t) (ht : D.IsSink t)
    (W : Finset (Σ u v : V, D.AdjHom u v)) :
    (∃ p : ArrowWalk D.AdjHom s t, IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ a ∈ W) ↔
      (∀ v : V, excessAt (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦
        if (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) v =
        (if v = s then -1 else 0) + (if v = t then 1 else 0)) ∧
      ActiveSCCOutEdge D (W : Set (Σ u v : V, D.AdjHom u v)) t := by
  let DW := edgeSetDigraph D (W : Set (Σ u v : V, D.AdjHom u v))
  constructor
  · rintro ⟨p, hp_trail, hp_mem⟩
    have hp_ind : (fun ⦃u w : V⦄ (e : D.AdjHom u w) ↦
        if (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W then (1 : ℤ) else 0) =
        walkAssignment p (1 : ℤ) := by
      funext u w e; rw [walkAssignment_eq_count, one_mul]
      by_cases h : (⟨u, w, e⟩ : Σ a b : V, D.AdjHom a b) ∈ W
      · simp [h, List.count_eq_one_of_mem hp_trail ((hp_mem _).mpr h)]
      · simp [h, List.count_eq_zero.mpr fun hm ↦ h ((hp_mem _).mp hm)]
    refine ⟨fun v ↦ ?_, fun C ⟨u₀, hu₀_car, hu₀_act⟩ hC_ne ↦ ?_⟩
    · rw [hp_ind, excessAt_walkAssignment]; split_ifs <;> omega
    · by_contra hno_out
      push Not at hno_out
      have hC_sink : C.IsSink := Digraph.SCC.isSink_iff_forall_adj.mpr fun x hx y ⟨e, he⟩ ↦
        by_contra fun hy ↦ hno_out x hx y hy e he
      have hpW : ∀ a ∈ p.arrows, a ∈ (W : Set _) := fun a ha ↦ (hp_mem a).mp ha
      let q := restrictArrowWalk p hpW
      have hq_euler : DW.IsEulerianTrail q := by
        refine ⟨?_, fun a ↦ ?_⟩
        · have hnodup : ((edgeSetDigraphHom D (W : Set _)).mapArrowWalk q).arrows.Nodup := by
            rw [arrows_mapArrowWalk_restrictArrowWalk p hpW]; exact hp_trail
          rw [Digraph.Hom.arrows_mapArrowWalk] at hnodup; exact List.Nodup.of_map _ hnodup
        · have hmem_p : liftEdgeSetArrow a ∈ p.arrows := (hp_mem _).mpr (liftEdgeSetArrow_mem a)
          have hmap := arrows_mapArrowWalk_restrictArrowWalk p hpW
          rw [← hmap, Digraph.Hom.arrows_mapArrowWalk, List.mem_map] at hmem_p
          obtain ⟨a', ha', ha'_eq⟩ := hmem_p
          have hlinj : liftEdgeSetArrow a' = liftEdgeSetArrow a := by
            rcases a' with ⟨_, _, _⟩; rcases a with ⟨_, _, _⟩; exact ha'_eq
          exact (liftEdgeSetArrow_injective hlinj) ▸ ha'
      have hut : ReflTransGen DW.Adj u₀ t := by
        rcases hu₀_act with ⟨w, huw | hwu⟩
        · obtain ⟨_, p₂, _⟩ :=
            ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows (hq_euler.mem_arrows ⟨u₀, w, ⟨huw⟩⟩)
          exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
            ⟨((ArrowWalk.nil u₀).cons ⟨huw⟩).comp p₂⟩
        · obtain ⟨_, p₂, _⟩ :=
            ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows (hq_euler.mem_arrows ⟨w, u₀, ⟨hwu⟩⟩)
          exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₂⟩
      exact hC_ne (scc_eq_singleton_of_sink_mem ht
        (hC_sink.mem_carrier_of_reflTransGen hu₀_car hut))
  · rintro ⟨hbal, hout⟩
    have hdeg : ∀ v : V, (DW.inDegree v : ℤ) - DW.outDegree v =
        (if v = s then -1 else 0) + (if v = t then 1 else 0) :=
      fun v ↦ (excessAt_edgeSet_indicator D W v).symm.trans (hbal v)
    have hdeg_s : DW.outDegree s = DW.inDegree s + 1 := by
      have := hdeg s; simp [hst] at this; omega
    have hdeg_t : DW.inDegree t = DW.outDegree t + 1 := by
      have := hdeg t; simp [hst.symm] at this; omega
    have hdeg_mid : ∀ v : V, v ≠ s → v ≠ t → DW.inDegree v = DW.outDegree v := fun v hvs hvt ↦ by
      have := hdeg v; simp [hvs, hvt] at this; omega
    have hs_act : DW.IsActive s := by rw [Digraph.isActive_iff_outDegree_add_inDegree_pos]; omega
    have hst_reach : DW.toSimpleGraphInclusive.Reachable s t :=
      Digraph.reflTransGen_imp_reachable
        (reflTransGen_edgeSet_to_target_of_active D (W : Set _) hout hs_act)
    have hreach : ∀ u : V, DW.IsActive u → DW.toSimpleGraphInclusive.Reachable s u := fun u hu ↦
      hst_reach.trans (Digraph.reflTransGen_imp_reachable
        (reflTransGen_edgeSet_to_target_of_active D (W : Set _) hout hu)).symm
    obtain ⟨q, hq⟩ := (Digraph.exists_open_isEulerianTrail_iff DW hst).mpr
      ⟨hdeg_s, hdeg_t, hdeg_mid, hreach⟩
    let p : ArrowWalk D.AdjHom s t := (edgeSetDigraphHom D (W : Set _)).mapArrowWalk q
    have hp_arrows : p.arrows = q.arrows.map liftEdgeSetArrow := by
      have hmap := (edgeSetDigraphHom D (W : Set _)).arrows_mapArrowWalk q
      change p.arrows = _ at hmap; rw [hmap]
      refine List.map_congr_left fun ⟨u, v, e⟩ _ ↦ ?_
      simp [liftEdgeSetArrow, edgeSetDigraphHom]
    refine ⟨p, ?_, fun a ↦ ?_⟩
    · rw [isTrail_iff, hp_arrows]; exact hq.nodup_arrows.map liftEdgeSetArrow_injective
    · rw [hp_arrows, List.mem_map]
      refine ⟨fun ⟨a', _, h⟩ ↦ h ▸ liftEdgeSetArrow_mem a', fun haW ↦ ?_⟩
      rcases a with ⟨u, v, e⟩
      exact ⟨⟨u, v, ⟨e, haW⟩⟩, hq.mem_arrows _, by simp [liftEdgeSetArrow, Subsingleton.elim _ e]⟩

end EdgeSetSubdigraphAndLemma1

section SCSubgraphsAndRemark2

/-- A nonempty strongly connected subgraph `C = (V(C), E(C))` of `D`. -/
@[ext]
structure SCSubgraph {V : Type*} (D : Digraph V) where
  /-- Vertex set of the subgraph. -/
  verts : Finset V
  /-- Edge set of the subgraph. -/
  edges : Finset (Σ u v : V, D.AdjHom u v)
  /-- Nonemptiness of the edge set (`|C| ≥ 1`). -/
  edges_nonempty : edges.Nonempty
  /-- Endpoints of every edge in `C` lie in `verts`. -/
  edges_mem_verts : ∀ a ∈ edges, a.1 ∈ verts ∧ a.2.1 ∈ verts
  /-- Strong connectivity of the edge-induced subdigraph on `verts`. -/
  stronglyConnected :
    ((edgeSetDigraph D (edges : Set (Σ u v : V, D.AdjHom u v))).induce
      (verts : Set V)).IsStronglyConnected

/-- `SCSubgraph D` is finite when `V` is finite. -/
theorem scSubgraph_finite {V : Type*} [Finite V] (D : Digraph V) : Finite (SCSubgraph D) :=
  Finite.of_injective (fun C : SCSubgraph D ↦ (C.verts, C.edges)) fun _ _ h ↦
    SCSubgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `Finite` instance for `SCSubgraph D` over a finite vertex type. -/
noncomputable instance instFiniteSCSubgraph {V : Type*} [Finite V] (D : Digraph V) :
    Finite (SCSubgraph D) := scSubgraph_finite D

namespace SCSubgraph

/-- A sink `t` of `D` cannot belong to the vertex set of any strongly connected subgraph `C`. -/
theorem sink_not_mem_verts {V : Type*} {D : Digraph V} {t : V} (ht : D.IsSink t)
    (C : SCSubgraph D) : t ∉ C.verts := by
  intro ht_mem
  obtain ⟨a, ha⟩ := C.edges_nonempty
  have hrt := C.stronglyConnected ⟨t, ht_mem⟩ ⟨a.1, (C.edges_mem_verts a ha).1⟩
  rcases Relation.ReflTransGen.cases_head hrt with heq | ⟨w, htw, _⟩
  · have hat : a.1 = t := (congrArg Subtype.val heq).symm; exact ht a.2.1 (hat ▸ a.2.2.down)
  · rw [Digraph.induce_adj, edgeSetDigraph_adj] at htw; exact ht w.1 htw.choose.down

/-- Outgoing edges `\delta^+(C) \ E(C)` of `C : SCSubgraph D`. -/
noncomputable def outEdges {V : Type*} [Fintype V] {D : Digraph V}
    (C : SCSubgraph D) : Finset (Σ u v : V, D.AdjHom u v) :=
  (Set.toFinite {a : Σ u v : V, D.AdjHom u v | a.1 ∈ C.verts ∧ a ∉ C.edges}).toFinset

/-- Definitional equality for `SCSubgraph.outEdges`. -/
theorem outEdges_def {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D) :
    C.outEdges =
      (Set.toFinite {a : Σ u v : V, D.AdjHom u v | a.1 ∈ C.verts ∧ a ∉ C.edges}).toFinset := by
  rfl

/-- Membership characterization for `SCSubgraph.outEdges`. -/
@[simp, grind =]
theorem mem_outEdges {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (a : Σ u v : V, D.AdjHom u v) : a ∈ C.outEdges ↔ a.1 ∈ C.verts ∧ a ∉ C.edges := by
  simp [outEdges_def]

/-- `C.edges` and `C.outEdges` are disjoint. -/
theorem disjoint_edges_outEdges {V : Type*} [Fintype V] {D : Digraph V}
    (C : SCSubgraph D) : Disjoint C.edges C.outEdges :=
  Finset.disjoint_left.mpr fun a ha hmem ↦ ((mem_outEdges C a).mp hmem).2 ha

end SCSubgraph

/-- Finite set of all strongly connected subgraphs `SCSubgraph D`. -/
noncomputable def fullSCSubgraphSet {V : Type*} [Fintype V] (D : Digraph V) :
    Finset (SCSubgraph D) :=
  (Set.toFinite (Set.univ : Set (SCSubgraph D))).toFinset

/-- Definitional equality for `fullSCSubgraphSet`. -/
theorem fullSCSubgraphSet_def {V : Type*} [Fintype V] (D : Digraph V) :
    fullSCSubgraphSet D = (Set.toFinite (Set.univ : Set (SCSubgraph D))).toFinset := by rfl

/-- Every `C : SCSubgraph D` belongs to `fullSCSubgraphSet D`. -/
@[simp]
theorem mem_fullSCSubgraphSet {V : Type*} [Fintype V] (D : Digraph V) (C : SCSubgraph D) :
    C ∈ fullSCSubgraphSet D := by simp [fullSCSubgraphSet_def]

/-- Implicative trail elimination constraint `\eqref{eq:trails-elim}` for `C`. -/
def SatisfiesTrailElimImp {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) : Prop :=
  (∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ)) → 1 ≤ ∑ a ∈ C.outEdges, x a.2.2

/-- Definitional equality for `SatisfiesTrailElimImp`. -/
theorem satisfiesTrailElimImp_def {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) :
    SatisfiesTrailElimImp C x =
      ((∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ)) →
        1 ≤ ∑ a ∈ C.outEdges, x a.2.2) := by rfl

/-- Biconditional characterization for `SatisfiesTrailElimImp`. -/
theorem satisfiesTrailElimImp_iff {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) :
    SatisfiesTrailElimImp C x ↔
      ((∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ)) →
        1 ≤ ∑ a ∈ C.outEdges, x a.2.2) := by rfl

/-- Disjunctive trail elimination constraint `\eqref{eq:trails-disjunction}` for `C`. -/
def SatisfiesTrailElimDisj {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) : Prop :=
  ∑ a ∈ C.edges, x a.2.2 ≤ (C.edges.card : ℤ) - 1 ∨ 1 ≤ ∑ a ∈ C.outEdges, x a.2.2

/-- Definitional equality for `SatisfiesTrailElimDisj`. -/
theorem satisfiesTrailElimDisj_def {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) :
    SatisfiesTrailElimDisj C x =
      (∑ a ∈ C.edges, x a.2.2 ≤ (C.edges.card : ℤ) - 1 ∨
        1 ≤ ∑ a ∈ C.outEdges, x a.2.2) := by rfl

/-- Biconditional characterization for `SatisfiesTrailElimDisj`. -/
theorem satisfiesTrailElimDisj_iff {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (x : Assignment D.AdjHom ℤ) :
    SatisfiesTrailElimDisj C x ↔
      (∑ a ∈ C.edges, x a.2.2 ≤ (C.edges.card : ℤ) - 1 ∨
        1 ≤ ∑ a ∈ C.outEdges, x a.2.2) := by rfl

/-- Linearized trail elimination constraints `\eqref{eq:sub_trail}`
(`\eqref{eq:m1}`–`\eqref{eq:m4}`) with binary `β` and big-`M` constant `M`. -/
def SatisfiesSubTrail {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (M : ℤ) (x : Assignment D.AdjHom ℤ) (β : ℤ) : Prop :=
  Optimization.IsBinary (β : ℝ) ∧
  ∑ a ∈ C.edges, x a.2.2 ≥ (C.edges.card : ℤ) - M * (1 - β) ∧
  ∑ a ∈ C.edges, x a.2.2 - (C.edges.card : ℤ) + 1 - M * β ≤ 0 ∧
  ∑ a ∈ C.outEdges, x a.2.2 ≥ β

/-- Definitional equality for `SatisfiesSubTrail`. -/
theorem satisfiesSubTrail_def {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (M : ℤ) (x : Assignment D.AdjHom ℤ) (β : ℤ) :
    SatisfiesSubTrail C M x β =
      (Optimization.IsBinary (β : ℝ) ∧
        ∑ a ∈ C.edges, x a.2.2 ≥ (C.edges.card : ℤ) - M * (1 - β) ∧
        ∑ a ∈ C.edges, x a.2.2 - (C.edges.card : ℤ) + 1 - M * β ≤ 0 ∧
        ∑ a ∈ C.outEdges, x a.2.2 ≥ β) := by rfl

/-- Biconditional characterization for `SatisfiesSubTrail`. -/
theorem satisfiesSubTrail_iff {V : Type*} [Fintype V] {D : Digraph V} (C : SCSubgraph D)
    (M : ℤ) (x : Assignment D.AdjHom ℤ) (β : ℤ) :
    SatisfiesSubTrail C M x β ↔
      Optimization.IsBinary (β : ℝ) ∧
        ∑ a ∈ C.edges, x a.2.2 ≥ (C.edges.card : ℤ) - M * (1 - β) ∧
        ∑ a ∈ C.edges, x a.2.2 - (C.edges.card : ℤ) + 1 - M * β ≤ 0 ∧
        ∑ a ∈ C.outEdges, x a.2.2 ≥ β := by rfl

private lemma int_isBinary_iff {x : ℤ} :
    Optimization.IsBinary (x : ℝ) ↔ x = 0 ∨ x = 1 :=
  ⟨fun h ↦ h.imp Int.cast_eq_zero.mp fun h1 ↦ by exact_mod_cast h1,
    fun h ↦ h.elim (fun h0 ↦ by simp [h0]) (fun h1 ↦ by simp [h1])⟩

private lemma binary_sum_bounds {V : Type*} {D : Digraph V} {x : Assignment D.AdjHom ℤ}
    (hx : ∀ u v (e : D.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ))
    (S : Finset (Σ u v : V, D.AdjHom u v)) :
    0 ≤ ∑ a ∈ S, x a.2.2 ∧ ∑ a ∈ S, x a.2.2 ≤ (S.card : ℤ) := by
  have h01 : ∀ a ∈ S, 0 ≤ x a.2.2 ∧ x a.2.2 ≤ 1 := fun a _ ↦ by
    rcases int_isBinary_iff.mp (hx a.1 a.2.1 a.2.2) with h0 | h1 <;> omega
  refine ⟨Finset.sum_nonneg fun a ha ↦ (h01 a ha).1, ?_⟩
  calc ∑ a ∈ S, x a.2.2 ≤ ∑ _ ∈ S, (1 : ℤ) := Finset.sum_le_sum fun a ha ↦ (h01 a ha).2
    _ = (S.card : ℤ) := by simp

/-- For binary `x`, `\eqref{eq:trails-elim}` is equivalent to `\eqref{eq:trails-disjunction}`. -/
theorem satisfiesTrailElimImp_iff_disj {V : Type*} [Fintype V] {D : Digraph V}
    (C : SCSubgraph D) (x : Assignment D.AdjHom ℤ)
    (hx : ∀ u v (e : D.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) :
    SatisfiesTrailElimImp C x ↔ SatisfiesTrailElimDisj C x := by
  have hle := (binary_sum_bounds hx C.edges).2
  rw [satisfiesTrailElimImp_iff, satisfiesTrailElimDisj_iff]
  constructor <;> intro h
  · by_cases heq : ∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ)
    · exact .inr (h heq)
    · exact .inl (by omega)
  · intro heq; rcases h with hlt | hout <;> omega

/-- **Remark 3**: for binary `x` and `M ≥ |C|`, there
exists binary `β` satisfying `\eqref{eq:sub_trail}` iff `x` satisfies
`\eqref{eq:trails-disjunction}` (equivalently `\eqref{eq:trails-elim}`). -/
theorem exists_satisfiesSubTrail_iff {V : Type*} [Fintype V] {D : Digraph V}
    (C : SCSubgraph D) (M : ℤ) (hM : (C.edges.card : ℤ) ≤ M) (x : Assignment D.AdjHom ℤ)
    (hx : ∀ u v (e : D.AdjHom u v), Optimization.IsBinary ((x e : ℤ) : ℝ)) :
    (∃ β : ℤ, SatisfiesSubTrail C M x β) ↔ SatisfiesTrailElimDisj C x := by
  obtain ⟨hS0, hSC⟩ := binary_sum_bounds hx C.edges
  have hT0 : 0 ≤ ∑ a ∈ C.outEdges, x a.2.2 := (binary_sum_bounds hx C.outEdges).1
  have hC_pos : (1 : ℤ) ≤ (C.edges.card : ℤ) := by exact_mod_cast C.edges_nonempty.card_pos
  have hb0 : Optimization.IsBinary ((0 : ℤ) : ℝ) := int_isBinary_iff.mpr (.inl rfl)
  have hb1 : Optimization.IsBinary ((1 : ℤ) : ℝ) := int_isBinary_iff.mpr (.inr rfl)
  constructor
  · rintro ⟨β, hβ, hm1, hm2, hm3⟩
    rw [satisfiesTrailElimDisj_iff]
    rcases int_isBinary_iff.mp hβ with rfl | rfl
    · exact .inl (by omega)
    · exact .inr (by omega)
  · intro hdisj
    rw [satisfiesTrailElimDisj_iff] at hdisj
    rcases hdisj with hlt | hout
    · refine ⟨0, hb0, ?_, ?_, ?_⟩ <;> simp <;> omega
    · by_cases heq : ∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ)
      · refine ⟨1, hb1, ?_, ?_, ?_⟩ <;> simp <;> omega
      · refine ⟨0, hb0, ?_, ?_, ?_⟩ <;> simp <;> omega

end SCSubgraphsAndRemark2

end Papers.arxiv_2209_00042
