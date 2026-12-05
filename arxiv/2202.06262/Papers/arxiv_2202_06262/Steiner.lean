module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Steiner Trees and Cuts in Complete Metric Graphs

Graph-theoretic infrastructure on complete graphs `⊤ : SimpleGraph V` over finite pseudometric
spaces `[PseudoMetricSpace V] [Fintype V]` used across the formalization of Dabas and Gupta
(`arXiv:2202.06262`).

## Main definitions

- `Papers.arxiv_2202_06262.edgeDist`: metric edge weight lifted to `Sym2 V`.
- `Papers.arxiv_2202_06262.IsSteinerTree`: a subgraph `T : (⊤ : SimpleGraph V).Subgraph`
  spanning a terminal set `R : Finset V` whose induced graph `T.coe` is preconnected and acyclic
  (hence `T.coe.IsTree` whenever `R` is nonempty).
- `Papers.arxiv_2202_06262.steinerEdgeFinset`: finite edge set of a subgraph on a finite type.
- `Papers.arxiv_2202_06262.steinerSumCost`: sum of metric edge weights of a subgraph.
- `Papers.arxiv_2202_06262.steinerMaxCost`: maximum (bottleneck) edge weight of a subgraph.
- `Papers.arxiv_2202_06262.attachLeaves`: attaches a disjoint finite set of pendant leaves `L`
  to a nonempty tree `T₀` via an attachment map `attach : V → V`.
- `Papers.arxiv_2202_06262.cutEdges`: undirected cut `δ(S)` of edges crossing a vertex subset `S`.

## Main results

- `Papers.arxiv_2202_06262.IsSteinerTree.isTree`: every Steiner tree on a nonempty terminal set
  satisfies Mathlib's `SimpleGraph.IsTree`.
- `Papers.arxiv_2202_06262.attachLeaves_isSteinerTree`: attaching pendant leaves preserves the
  Steiner tree property.
- `Papers.arxiv_2202_06262.steinerSumCost_attachLeaves`: exact additive edge-cost formula for
  pendant leaf attachment.
- `Papers.arxiv_2202_06262.steinerMaxCost_attachLeaves_le`: bottleneck edge-cost bound for
  pendant leaf attachment.
- `Papers.arxiv_2202_06262.exists_cut_edge_of_isSteinerTree`: every cut separating two terminals
  of a Steiner tree contains at least one tree edge.
-/

public section

namespace Papers.arxiv_2202_06262

open SimpleGraph

/-! ### Edge distances on complete pseudometric graphs -/

section EdgeDist

variable {V : Type*} [PseudoMetricSpace V]

/-- Metric distance lifted to unordered pairs `Sym2 V`. -/
def edgeDist : Sym2 V → ℝ :=
  Sym2.lift ⟨dist, dist_comm⟩

@[simp]
theorem edgeDist_mk (u v : V) : edgeDist s(u, v) = dist u v := by
  rfl

theorem edgeDist_nonneg (e : Sym2 V) : 0 ≤ edgeDist e := by
  induction e using Sym2.ind with
  | _ u v => exact dist_nonneg

end EdgeDist

/-! ### Steiner trees as subgraphs of the complete graph -/

section SteinerTree

variable {V : Type*}

/-- A subgraph `T` of the complete graph `⊤ : SimpleGraph V` is a Steiner tree for terminal set
`R : Finset V` if `R ⊆ T.verts` and the induced graph `T.coe` is preconnected and acyclic.
When `R` is nonempty, `T.coe` is a `SimpleGraph.IsTree`; when `R = ∅`, the empty subgraph `⊥`
is permitted with zero connection cost. -/
structure IsSteinerTree (R : Finset V) (T : (⊤ : SimpleGraph V).Subgraph) : Prop where
  /-- Every terminal lies in the vertex set of `T`. -/
  subset_verts : (R : Set V) ⊆ T.verts
  /-- The induced graph `T.coe` is preconnected. -/
  preconnected : T.coe.Preconnected
  /-- The induced graph `T.coe` is acyclic. -/
  isAcyclic : T.coe.IsAcyclic

theorem isSteinerTree_bot : IsSteinerTree (∅ : Finset V) (⊥ : (⊤ : SimpleGraph V).Subgraph) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro ⟨x, hx⟩
    exact False.elim hx
  · intro ⟨x, hx⟩
    exact False.elim hx

/-- Whenever the terminal set `R` is nonempty, a Steiner tree `T` satisfies Mathlib's
`SimpleGraph.IsTree`. -/
theorem IsSteinerTree.isTree {R : Finset V} {T : (⊤ : SimpleGraph V).Subgraph}
    (h : IsSteinerTree R T) (hR : R.Nonempty) : T.coe.IsTree := by
  obtain ⟨r, hr⟩ := hR
  have hne : Nonempty T.verts := ⟨⟨r, h.subset_verts hr⟩⟩
  exact ⟨⟨h.preconnected⟩, h.isAcyclic⟩

theorem IsSteinerTree.mono_terminals {R₁ R₂ : Finset V} {T : (⊤ : SimpleGraph V).Subgraph}
    (h : IsSteinerTree R₂ T) (hR : R₁ ⊆ R₂) : IsSteinerTree R₁ T :=
  ⟨fun _ hx => h.subset_verts (hR hx), h.preconnected, h.isAcyclic⟩

theorem isSteinerTree_singleton (v : V) :
    IsSteinerTree ({v} : Finset V) ((⊤ : SimpleGraph V).singletonSubgraph v) := by
  have htree := SimpleGraph.IsTree.coe_singletonSubgraph (⊤ : SimpleGraph V) v
  refine ⟨by simp, htree.connected.preconnected, htree.isAcyclic⟩

/-- The finite set of edges of a subgraph on a finite vertex type `V`. -/
noncomputable def steinerEdgeFinset [Fintype V] (T : (⊤ : SimpleGraph V).Subgraph) :
    Finset (Sym2 V) :=
  (Set.toFinite T.edgeSet).toFinset

@[simp]
theorem mem_steinerEdgeFinset_iff [Fintype V] {T : (⊤ : SimpleGraph V).Subgraph} {e : Sym2 V} :
    e ∈ steinerEdgeFinset T ↔ e ∈ T.edgeSet :=
  Set.Finite.mem_toFinset _

@[simp]
theorem steinerEdgeFinset_bot [Fintype V] :
    steinerEdgeFinset (⊥ : (⊤ : SimpleGraph V).Subgraph) = ∅ := by
  ext e
  simp

/-- Sum of metric edge weights of a subgraph `T` of the complete graph. -/
noncomputable def steinerSumCost [PseudoMetricSpace V] [Fintype V]
    (T : (⊤ : SimpleGraph V).Subgraph) : ℝ :=
  ∑ e ∈ steinerEdgeFinset T, edgeDist e

theorem steinerSumCost_eq [PseudoMetricSpace V] [Fintype V]
    (T : (⊤ : SimpleGraph V).Subgraph) :
    steinerSumCost T = ∑ e ∈ steinerEdgeFinset T, edgeDist e := by
  rfl

theorem steinerSumCost_nonneg [PseudoMetricSpace V] [Fintype V]
    (T : (⊤ : SimpleGraph V).Subgraph) : 0 ≤ steinerSumCost T :=
  Finset.sum_nonneg fun e _ => edgeDist_nonneg e

@[simp]
theorem steinerSumCost_bot [PseudoMetricSpace V] [Fintype V] :
    steinerSumCost (⊥ : (⊤ : SimpleGraph V).Subgraph) = 0 := by
  simp [steinerSumCost]

theorem steinerSumCost_singleton [PseudoMetricSpace V] [Fintype V] (v : V) :
    steinerSumCost ((⊤ : SimpleGraph V).singletonSubgraph v) = 0 := by
  have h : steinerEdgeFinset ((⊤ : SimpleGraph V).singletonSubgraph v) = ∅ := by
    ext e
    simp only [mem_steinerEdgeFinset_iff, Finset.notMem_empty, iff_false]
    induction e using Sym2.ind with
    | _ u w => simp [SimpleGraph.singletonSubgraph]
  simp [steinerSumCost, h]

theorem edgeDist_le_steinerSumCost [PseudoMetricSpace V] [Fintype V]
    {T : (⊤ : SimpleGraph V).Subgraph} {e : Sym2 V} (he : e ∈ T.edgeSet) :
    edgeDist e ≤ steinerSumCost T := by
  rw [steinerSumCost_eq]
  exact Finset.single_le_sum (fun x _ => edgeDist_nonneg x) (mem_steinerEdgeFinset_iff.2 he)

/-- Bottleneck (maximum) edge weight of a subgraph `T`, defaulting to `0` when `T` has no edges. -/
noncomputable def steinerMaxCost [PseudoMetricSpace V] [Fintype V]
    (T : (⊤ : SimpleGraph V).Subgraph) : ℝ :=
  (steinerEdgeFinset T).fold max 0 edgeDist

theorem steinerMaxCost_nonneg [PseudoMetricSpace V] [Fintype V]
    (T : (⊤ : SimpleGraph V).Subgraph) : 0 ≤ steinerMaxCost T := by
  classical
  unfold steinerMaxCost
  induction (steinerEdgeFinset T) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

@[simp]
theorem steinerMaxCost_bot [PseudoMetricSpace V] [Fintype V] :
    steinerMaxCost (⊥ : (⊤ : SimpleGraph V).Subgraph) = 0 := by
  simp [steinerMaxCost]

theorem edgeDist_le_steinerMaxCost [PseudoMetricSpace V] [Fintype V]
    {T : (⊤ : SimpleGraph V).Subgraph} {e : Sym2 V} (he : e ∈ T.edgeSet) :
    edgeDist e ≤ steinerMaxCost T := by
  classical
  have he' : e ∈ steinerEdgeFinset T := mem_steinerEdgeFinset_iff.2 he
  unfold steinerMaxCost
  revert he'
  induction (steinerEdgeFinset T) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro hmem
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.1 hmem with rfl | hs
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hs)

theorem steinerMaxCost_le_iff [PseudoMetricSpace V] [Fintype V]
    {T : (⊤ : SimpleGraph V).Subgraph} {r : ℝ} (hr : 0 ≤ r) :
    steinerMaxCost T ≤ r ↔ ∀ e ∈ T.edgeSet, edgeDist e ≤ r := by
  classical
  constructor
  · intro h e he
    exact (edgeDist_le_steinerMaxCost he).trans h
  · intro h
    unfold steinerMaxCost
    have h' : ∀ e ∈ steinerEdgeFinset T, edgeDist e ≤ r :=
      fun e he => h e (mem_steinerEdgeFinset_iff.1 he)
    revert h'
    induction (steinerEdgeFinset T) using Finset.induction_on with
    | empty => intro _; simpa using hr
    | insert a s ha ih =>
      intro h'
      rw [Finset.fold_insert ha]
      exact max_le (h' a (Finset.mem_insert_self a s))
        (ih fun e he => h' e (Finset.mem_insert_of_mem he))

end SteinerTree

/-! ### Pendant leaf attachment onto a Steiner tree -/

section AttachLeaves

variable {V : Type*}

/-- Attach a finite set `L` of vertices disjoint from `T₀.verts` as pendant leaves, connecting
each `i ∈ L` to `attach i ∈ T₀.verts`. -/
def attachLeaves (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    (⊤ : SimpleGraph V).Subgraph where
  verts := T₀.verts ∪ (L : Set V)
  Adj u v := T₀.Adj u v ∨ (u ∈ L ∧ v = attach u) ∨ (v ∈ L ∧ u = attach v)
  adj_sub := by
    intro u v h
    rcases h with h0 | ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact T₀.adj_sub h0
    · intro heq
      exact Set.disjoint_left.1 hdisj hu (heq ▸ hattach u hu)
    · intro heq
      exact Set.disjoint_left.1 hdisj hv (heq.symm ▸ hattach v hv)
  edge_vert := by
    intro u v h
    rcases h with h0 | ⟨hu, _⟩ | ⟨hv, rfl⟩
    · exact Or.inl (T₀.edge_vert h0)
    · exact Or.inr hu
    · exact Or.inl (hattach v hv)
  symm := ⟨by
    intro u v h
    rcases h with h0 | h1 | h2
    · exact Or.inl (T₀.adj_symm h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩

theorem attachLeaves_verts (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    (attachLeaves T₀ L attach hdisj hattach).verts = T₀.verts ∪ (L : Set V) := by
  rfl

private lemma attachLeaves_le (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V)
    (attach : V → V) (hdisj : Disjoint (L : Set V) T₀.verts)
    (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    T₀ ≤ attachLeaves T₀ L attach hdisj hattach :=
  ⟨Set.subset_union_left, fun _ _ h => Or.inl h⟩

private lemma attachLeaves_preconnected {T₀ : (⊤ : SimpleGraph V).Subgraph}
    (hconn : T₀.coe.Preconnected) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    (attachLeaves T₀ L attach hdisj hattach).coe.Preconnected := by
  set T := attachLeaves T₀ L attach hdisj hattach
  have hlift : ∀ x y : T₀.verts,
      T.coe.Reachable ⟨x.1, Or.inl x.2⟩ ⟨y.1, Or.inl y.2⟩ := by
    intro x y
    obtain ⟨p⟩ := hconn x y
    exact ⟨p.map (SimpleGraph.Subgraph.inclusion (attachLeaves_le T₀ L attach hdisj hattach))⟩
  have htoBase : ∀ x : T.verts, ∃ b : T₀.verts, T.coe.Reachable x ⟨b.1, Or.inl b.2⟩ := by
    intro ⟨x, hx⟩
    rcases hx with hx0 | hxL
    · exact ⟨⟨x, hx0⟩, SimpleGraph.Reachable.refl _⟩
    · refine ⟨⟨attach x, hattach x hxL⟩, ?_⟩
      exact SimpleGraph.Adj.reachable (Or.inr (Or.inl ⟨hxL, rfl⟩))
  intro u v
  obtain ⟨bu, hbu⟩ := htoBase u
  obtain ⟨bv, hbv⟩ := htoBase v
  exact hbu.trans ((hlift bu bv).trans hbv.symm)

private lemma attachLeaves_adj_leaf_eq {T₀ : (⊤ : SimpleGraph V).Subgraph} {L : Finset V}
    {attach : V → V} {hdisj : Disjoint (L : Set V) T₀.verts}
    {hattach : ∀ i ∈ L, attach i ∈ T₀.verts} {u w : V} (hu : u ∈ L)
    (hadj : (attachLeaves T₀ L attach hdisj hattach).Adj u w) :
    w = attach u := by
  have hu0 : u ∉ T₀.verts := Set.disjoint_left.1 hdisj hu
  rcases hadj with h0 | ⟨_, rfl⟩ | ⟨hw, rfl⟩
  · exact False.elim (hu0 (T₀.edge_vert h0))
  · rfl
  · exact False.elim (hu0 (hattach w hw))

private lemma exists_last_edge_of_cons {W : Type*} {G : SimpleGraph W} {a b c : W}
    (h : G.Adj a b) (q : G.Walk b c) :
    ∃ wlast : W, G.Adj wlast c ∧ s(wlast, c) ∈ (SimpleGraph.Walk.cons h q).edges := by
  induction q generalizing a with
  | nil => exact ⟨a, h, by simp⟩
  | cons hadj tail ih =>
    obtain ⟨wl, hwl, hmem⟩ := ih hadj
    exact ⟨wl, hwl, List.mem_cons_of_mem _ hmem⟩

private lemma not_mem_leaf_of_isCycle_attachLeaves {T₀ : (⊤ : SimpleGraph V).Subgraph}
    {L : Finset V} {attach : V → V} {hdisj : Disjoint (L : Set V) T₀.verts}
    {hattach : ∀ i ∈ L, attach i ∈ T₀.verts}
    {x : (attachLeaves T₀ L attach hdisj hattach).verts}
    {c : (attachLeaves T₀ L attach hdisj hattach).coe.Walk x x} (hc : c.IsCycle) :
    ∀ u ∈ c.support, u.1 ∉ L := by
  intro u hu huL
  classical
  let c' := c.rotate u hu
  have hc' : c'.IsCycle := hc.rotate hu
  cases h : c' with
  | nil => exact hc'.ne_nil h
  | cons hadj1 rest =>
    cases rest with
    | nil =>
      exact (attachLeaves T₀ L attach hdisj hattach).coe.ne_of_adj hadj1 rfl
    | cons hadj2 tail =>
      have hnodup : (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 tail)).edges.Nodup :=
        h ▸ hc'.edges_nodup
      rename_i w1 w2
      have hw1 : w1.1 = attach u.1 :=
        attachLeaves_adj_leaf_eq (hdisj := hdisj) (hattach := hattach) huL hadj1
      obtain ⟨wlast, hadj_last, hmem_last⟩ := exists_last_edge_of_cons hadj2 tail
      have hwlast : wlast.1 = attach u.1 :=
        attachLeaves_adj_leaf_eq (hdisj := hdisj) (hattach := hattach) huL
          ((attachLeaves T₀ L attach hdisj hattach).coe.adj_symm hadj_last)
      have heq_w : wlast = w1 := Subtype.ext (hwlast.trans hw1.symm)
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
      have hsame_edge : s(u, w1) = s(wlast, u) := by
        rw [heq_w, Sym2.eq_swap]
      exact hnodup.1 (hsame_edge ▸ hmem_last)

private lemma attachLeaves_isAcyclic {T₀ : (⊤ : SimpleGraph V).Subgraph}
    (hacyc : T₀.coe.IsAcyclic) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    (attachLeaves T₀ L attach hdisj hattach).coe.IsAcyclic := by
  set T := attachLeaves T₀ L attach hdisj hattach
  intro x c hc
  have hnoL : ∀ u ∈ c.support, u.1 ∉ L := not_mem_leaf_of_isCycle_attachLeaves hc
  have hverts0 : ∀ u ∈ c.support, u.1 ∈ T₀.verts := by
    intro u hu
    rcases u.2 with h0 | hL
    · exact h0
    · exact False.elim (hnoL u hu hL)
  -- Pull back any walk whose support avoids `L` to a walk in `T₀.coe`.
  have hpull : ∀ {a b : T.verts} (p : T.coe.Walk a b)
      (hp : ∀ u ∈ p.support, u.1 ∉ L) (ha : a.1 ∈ T₀.verts) (hb : b.1 ∈ T₀.verts),
      ∃ q : T₀.coe.Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
        q.map (SimpleGraph.Subgraph.inclusion (attachLeaves_le T₀ L attach hdisj hattach)) = p := by
    intro a b p
    induction p with
    | nil =>
      intro _ ha _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons a b d hadj rest ih =>
      intro hp ha hd
      have haL : a.1 ∉ L := hp a (SimpleGraph.Walk.start_mem_support _)
      have hbL : b.1 ∉ L := hp b (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _))
      have hb0 : b.1 ∈ T₀.verts := by
        rcases b.2 with h0 | hL
        · exact h0
        · exact False.elim (hbL hL)
      have hadj0 : T₀.coe.Adj ⟨a.1, ha⟩ ⟨b.1, hb0⟩ := by
        rcases hadj with h0 | ⟨hL, _⟩ | ⟨hL, _⟩
        · exact h0
        · exact False.elim (haL hL)
        · exact False.elim (hbL hL)
      obtain ⟨q, hq⟩ := ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) hb0 hd
      refine ⟨SimpleGraph.Walk.cons hadj0 q, ?_⟩
      change SimpleGraph.Walk.cons hadj
        (q.map (SimpleGraph.Subgraph.inclusion (attachLeaves_le T₀ L attach hdisj hattach))) =
        SimpleGraph.Walk.cons hadj rest
      rw [hq]
      rfl
  have hx0 : x.1 ∈ T₀.verts := hverts0 x (SimpleGraph.Walk.start_mem_support _)
  obtain ⟨q, hq⟩ := hpull c hnoL hx0 hx0
  have hq_edges : q.edges.Nodup := by
    have hmap : (q.edges.map (Sym2.map
        (SimpleGraph.Subgraph.inclusion (attachLeaves_le T₀ L attach hdisj hattach)))).Nodup := by
      rw [← SimpleGraph.Walk.edges_map, hq]
      exact hc.edges_nodup
    exact hmap.of_map _
  have hq_ne_nil : q ≠ SimpleGraph.Walk.nil := by
    intro hnil
    subst hnil
    exact hc.ne_nil (by rw [← hq]; rfl)
  have hq_supp : q.support.tail.Nodup := by
    have hmap : (q.support.tail.map
        (SimpleGraph.Subgraph.inclusion (attachLeaves_le T₀ L attach hdisj hattach))).Nodup := by
      rw [List.map_tail, ← SimpleGraph.Walk.support_map, hq]
      exact hc.support_nodup
    exact hmap.of_map _
  have hq_cyc : q.IsCycle :=
    ⟨⟨⟨hq_edges⟩, hq_ne_nil⟩, hq_supp⟩
  exact hacyc q hq_cyc

/-- Attaching disjoint pendant leaves onto a Steiner tree yields a Steiner tree spanning the union
of terminals and new leaves. -/
theorem attachLeaves_isSteinerTree {R : Finset V} {T₀ : (⊤ : SimpleGraph V).Subgraph}
    (hT₀ : IsSteinerTree R T₀) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts)
    [DecidableEq V] :
    IsSteinerTree (R ∪ L) (attachLeaves T₀ L attach hdisj hattach) := by
  refine ⟨?_, attachLeaves_preconnected hT₀.preconnected L attach hdisj hattach,
    attachLeaves_isAcyclic hT₀.isAcyclic L attach hdisj hattach⟩
  intro x hx
  rcases Finset.mem_union.1 hx with hR | hL
  · exact Or.inl (hT₀.subset_verts hR)
  · exact Or.inr hL

theorem attachLeaves_edgeSet (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    (attachLeaves T₀ L attach hdisj hattach).edgeSet =
      T₀.edgeSet ∪ (fun i => s(i, attach i)) '' (L : Set V) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.Subgraph.mem_edgeSet, Set.mem_union, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro (h0 | ⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨u, hu, rfl⟩
      · exact Or.inr ⟨v, hv, Sym2.eq_swap⟩
    · rintro (h0 | ⟨i, hi, heq⟩)
      · exact Or.inl h0
      · rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨hi, rfl⟩)
        · exact Or.inr (Or.inr ⟨hi, rfl⟩)

private lemma attachLeaves_edge_disjoint (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V)
    (attach : V → V) (hdisj : Disjoint (L : Set V) T₀.verts) :
    Disjoint T₀.edgeSet ((fun i => s(i, attach i)) '' (L : Set V)) := by
  rw [Set.disjoint_left]
  rintro _ he0 ⟨i, hi, rfl⟩
  exact Set.disjoint_left.1 hdisj hi (T₀.edge_vert he0)

private lemma attachLeaves_edge_injOn (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V)
    (attach : V → V) (hdisj : Disjoint (L : Set V) T₀.verts)
    (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    Set.InjOn (fun i => s(i, attach i)) (L : Set V) := by
  intro i hi j hj heq
  rcases Sym2.eq_iff.1 heq with ⟨hij, _⟩ | ⟨hi_att, _⟩
  · exact hij
  · exact False.elim (Set.disjoint_left.1 hdisj hi (hi_att ▸ hattach j hj))

/-- Exact additive edge-cost identity for pendant leaf attachment. -/
theorem steinerSumCost_attachLeaves [PseudoMetricSpace V] [Fintype V]
    (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts) :
    steinerSumCost (attachLeaves T₀ L attach hdisj hattach) =
      steinerSumCost T₀ + ∑ i ∈ L, dist i (attach i) := by
  classical
  have hfinset : steinerEdgeFinset (attachLeaves T₀ L attach hdisj hattach) =
      steinerEdgeFinset T₀ ∪ L.image (fun i => s(i, attach i)) := by
    ext e
    simp only [mem_steinerEdgeFinset_iff, Finset.mem_union, Finset.mem_image,
      attachLeaves_edgeSet, Set.mem_union, Set.mem_image, Finset.mem_coe]
  have hdisj_f : Disjoint (steinerEdgeFinset T₀) (L.image (fun i => s(i, attach i))) := by
    rw [Finset.disjoint_left]
    intro e he0 heL
    rw [mem_steinerEdgeFinset_iff] at he0
    rcases Finset.mem_image.1 heL with ⟨i, hi, rfl⟩
    exact Set.disjoint_left.1 (attachLeaves_edge_disjoint T₀ L attach hdisj) he0
      ⟨i, hi, rfl⟩
  unfold steinerSumCost
  rw [hfinset, Finset.sum_union hdisj_f, Finset.sum_image]
  · simp only [edgeDist_mk]
  · intro i hi j hj heq
    exact attachLeaves_edge_injOn T₀ L attach hdisj hattach hi hj heq

/-- Bottleneck edge-cost upper bound for pendant leaf attachment. -/
theorem steinerMaxCost_attachLeaves_le [PseudoMetricSpace V] [Fintype V]
    (T₀ : (⊤ : SimpleGraph V).Subgraph) (L : Finset V) (attach : V → V)
    (hdisj : Disjoint (L : Set V) T₀.verts) (hattach : ∀ i ∈ L, attach i ∈ T₀.verts)
    {r : ℝ} (hT₀ : steinerMaxCost T₀ ≤ r) (hL : ∀ i ∈ L, dist i (attach i) ≤ r) :
    steinerMaxCost (attachLeaves T₀ L attach hdisj hattach) ≤ r := by
  have hr : 0 ≤ r := (steinerMaxCost_nonneg T₀).trans hT₀
  rw [steinerMaxCost_le_iff hr]
  intro e he
  rw [attachLeaves_edgeSet] at he
  rcases he with he0 | ⟨i, hi, rfl⟩
  · exact (edgeDist_le_steinerMaxCost he0).trans hT₀
  · simpa [edgeDist_mk] using hL i hi

end AttachLeaves

/-! ### Undirected graph cuts and Steiner-tree cut crossing -/

section Cuts

variable {V : Type*}

/-- Undirected cut `δ(S)`: edges of the complete graph on `V` with one endpoint in `S` and the
other endpoint outside `S`. -/
noncomputable def cutEdges [Fintype V] (S : Finset V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter fun e : Sym2 V =>
    Sym2.lift ⟨fun u v => (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S),
      fun _ _ => propext or_comm⟩ e

theorem mem_cutEdges_mk_iff [Fintype V] {S : Finset V} {u v : V} :
    s(u, v) ∈ cutEdges S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  simp [cutEdges]

/-- Every cut `δ(S)` separating two terminals `u ∈ R ∩ S` and `v ∈ R \ S` of a Steiner tree `T`
contains at least one edge of `T`. -/
theorem exists_cut_edge_of_isSteinerTree [Fintype V] {R S : Finset V}
    {T : (⊤ : SimpleGraph V).Subgraph} (hT : IsSteinerTree R T) {u v : V}
    (huR : u ∈ R) (hvR : v ∈ R) (huS : u ∈ S) (hvS : v ∉ S) :
    ∃ e ∈ T.edgeSet, e ∈ cutEdges S := by
  obtain ⟨p⟩ := hT.preconnected ⟨u, hT.subset_verts huR⟩ ⟨v, hT.subset_verts hvR⟩
  have hwalk : ∀ {a b : T.verts} (q : T.coe.Walk a b), a.1 ∈ S → b.1 ∉ S →
      ∃ e ∈ T.edgeSet, e ∈ cutEdges S := by
    intro a b q
    induction q with
    | nil =>
      intro ha hb
      exact False.elim (hb ha)
    | @cons a b d hadj rest ih =>
      intro ha hd
      by_cases hb : b.1 ∈ S
      · exact ih hb hd
      · refine ⟨s(a.1, b.1), ?_, mem_cutEdges_mk_iff.2 (Or.inl ⟨ha, hb⟩)⟩
        exact hadj
  exact hwalk p huS hvS

/-- The set of all edges of the complete graph `⊤ : SimpleGraph V` (i.e., non-diagonal pairs in
`Sym2 V`). -/
noncomputable def completeEdges [Fintype V] : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e : Sym2 V => ¬ e.IsDiag)

theorem mem_completeEdges_iff [Fintype V] {e : Sym2 V} :
    e ∈ completeEdges (V := V) ↔ ¬ e.IsDiag := by
  simp [completeEdges]

theorem edgeSet_subset_completeEdges [Fintype V] (T : (⊤ : SimpleGraph V).Subgraph) :
    steinerEdgeFinset T ⊆ completeEdges := by
  intro e he
  rw [mem_completeEdges_iff]
  rw [mem_steinerEdgeFinset_iff] at he
  exact (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeSet (T.edgeSet_subset he)

theorem cutEdges_subset_completeEdges [Fintype V] (S : Finset V) :
    cutEdges S ⊆ completeEdges := by
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_completeEdges_iff, Sym2.mk_isDiag_iff]
    rw [mem_cutEdges_mk_iff] at he
    rintro rfl
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1

end Cuts

end Papers.arxiv_2202_06262
