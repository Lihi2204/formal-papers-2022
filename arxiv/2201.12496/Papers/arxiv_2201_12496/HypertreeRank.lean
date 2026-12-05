module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, and Tianlong Ma,
   "A direct and elementary proof of the well-definedness of the interior and exterior polynomials
   of hypergraphs", arXiv:2201.12496 (v1), https://arxiv.org/abs/2201.12496. Original paper
   copyright (c) 2022 Xiaxia Guan, Xian'an Jin, and Tianlong Ma (retained under license), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or licensor is implied. See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.Hypertree
public import PaperLib.Combinatorics.Polymatroid.Hypergraphical

/-!
# Restricted Levi Graphs, Hypertree Rank Bounds, and Tight Edge Subsets

This module formalizes the connected-hypergraph and spanning-tree degree-realization bridges,
hyperedge-restriction rank theory, Kálmán's hypertree conditions, cycle-free bipartite subgraph
realization, hypertree sufficiency criteria, and tight-subset lattice closure from Xiaxia Guan,
Xian'an Jin, and Tianlong Ma, *"A direct and elementary proof of the well-definedness of the
interior and exterior polynomials of hypergraphs"* (`arXiv:2201.12496v1`).

## Main declarations

- `Papers.arxiv_2201_12496.verts_nonempty_of_leviGraph_connected`,
  `Papers.arxiv_2201_12496.nonempty_inc_of_leviGraph_connected`,
  `Papers.arxiv_2201_12496.leviGraph_connected_and_nonempty_edges_iff`,
  `Papers.arxiv_2201_12496.leviGraph_connected_iff_toHypergraph_isConnected`,
  `Papers.arxiv_2201_12496.leviGraph_connected_iff_edgeCompCount_eq_one`,
  `Papers.arxiv_2201_12496.isHypertree_iff_exists_spanningTree_degree`: equivalence between
  connectedness of the bipartite Levi incidence graph and connectedness of the hypergraph when
  hyperedges are nonempty, and subtraction-free spanning-tree degree realization `d_T(e) = f(e) + 1`
  of hypertrees.
- `Papers.arxiv_2201_12496.leviRestrictionVerts`, `Papers.arxiv_2201_12496.leviRestriction`,
  `Papers.arxiv_2201_12496.leviRestrictionCompCount`, `Papers.arxiv_2201_12496.leviExcess`,
  `Papers.arxiv_2201_12496.edgeCompCount_add_edgeUnionCard`,
  `Papers.arxiv_2201_12496.leviRestrictionCompCount_le_edgeUnionCard`,
  `Papers.arxiv_2201_12496.leviExcess_add_leviRestrictionCompCount`,
  `Papers.arxiv_2201_12496.leviExcess_eq_toPolymatroid_rk`,
  `Papers.arxiv_2201_12496.leviExcess_mono`,
  `Papers.arxiv_2201_12496.leviExcess_inter_add_union_le`,
  `Papers.arxiv_2201_12496.leviExcess_edges_of_connected`,
  `Papers.arxiv_2201_12496.leviExcess_add_one_le_edgeUnionCard`: the restricted bipartite graph
  `G|_{E'}`, its component count `c(E')`, the rank excess `μ(E') = |⋃ E'| - c(E')`, and its
  identification with the hypergraphical polymatroid rank `H.toPolymatroid.rk`.
- `Papers.arxiv_2201_12496.IsHypertree.le_ncard_neighborSet_leviGraph_sub_one`,
  `Papers.arxiv_2201_12496.IsHypertree.sum_edges_eq_card_verts_sub_one`,
  `Papers.arxiv_2201_12496.IsHypertree.sum_le_leviExcess`,
  `Papers.arxiv_2201_12496.IsHypertree.kalman_conditions`: Kálmán's necessary conditions on
  spanning hypertrees with respect to `leviExcess H`.
- `Papers.arxiv_2201_12496.isHypertree_of_sum_eq_and_le_leviExcess`,
  `Papers.arxiv_2201_12496.exists_isAcyclic_le_leviGraph_of_sum_le_leviExcess`,
  `Papers.arxiv_2201_12496.isSpanningTreeOfLevi_of_isAcyclic_of_sum_eq`,
  `isHypertree_of_forall_exists_hypertree_sum_le`: sufficiency of the `μ(E')`
  bounds, realization of `μ`-bounded profiles by cycle-free subgraphs of `H.leviGraph`, and
  pointwise subset-sum domination sufficiency for hypertrees.
- `Papers.arxiv_2201_12496.IsTightAt`, `Papers.arxiv_2201_12496.IsTightAt.of_sum_eq`,
  `Papers.arxiv_2201_12496.IsHypertree.isTightAt_edges`,
  `Papers.arxiv_2201_12496.IsTightAt.inter_and_union`,
  `Papers.arxiv_2201_12496.IsTightAt.inter`, `Papers.arxiv_2201_12496.IsTightAt.union`: tight
  hyperedge subsets `∑_{e ∈ E'} f(e) = μ(E')` and closure of tight subsets under intersection and
  union.

## Source correspondence

In `main.tex`:
- Section 1 (lines 63–65): `Papers.arxiv_2201_12496.verts_nonempty_of_leviGraph_connected`,
  `Papers.arxiv_2201_12496.nonempty_inc_of_leviGraph_connected`,
  `Papers.arxiv_2201_12496.leviGraph_connected_and_nonempty_edges_iff`,
  `Papers.arxiv_2201_12496.leviGraph_connected_iff_toHypergraph_isConnected`,
  `Papers.arxiv_2201_12496.isHypertree_iff_exists_spanningTree_degree`.
- Section 2, Definition 2 (lines 84–87): `Papers.arxiv_2201_12496.leviRestrictionVerts`,
  `Papers.arxiv_2201_12496.leviRestriction`, `Papers.arxiv_2201_12496.leviRestrictionCompCount`,
  `Papers.arxiv_2201_12496.leviExcess`, `Papers.arxiv_2201_12496.edgeCompCount_add_edgeUnionCard`,
  `Papers.arxiv_2201_12496.leviExcess_eq_toPolymatroid_rk`.
- Section 2, Theorem 3 (lines 89–97):
  `Papers.arxiv_2201_12496.IsHypertree.le_ncard_neighborSet_leviGraph_sub_one`,
  `Papers.arxiv_2201_12496.IsHypertree.sum_edges_eq_card_verts_sub_one`,
  `Papers.arxiv_2201_12496.IsHypertree.sum_le_leviExcess`,
  `Papers.arxiv_2201_12496.IsHypertree.kalman_conditions`.
- Section 2, Lemma 4 and spanning-tree remark (lines 99–102):
  `Papers.arxiv_2201_12496.exists_isAcyclic_le_leviGraph_of_sum_le_leviExcess`,
  `Papers.arxiv_2201_12496.isSpanningTreeOfLevi_of_isAcyclic_of_sum_eq`.
- Section 2, Lemma 5 (lines 103–105):
  `Papers.arxiv_2201_12496.isHypertree_of_sum_eq_and_le_leviExcess`.
- Section 2, Lemma 6 (lines 107–110):
  `Papers.arxiv_2201_12496.isHypertree_of_forall_exists_hypertree_sum_le`.
- Section 2, Definition 8 and sum-invariance remark (lines 129–132):
  `Papers.arxiv_2201_12496.IsTightAt`, `Papers.arxiv_2201_12496.IsTightAt.of_sum_eq`,
  `Papers.arxiv_2201_12496.IsHypertree.isTightAt_edges`.
- Section 2, Theorem 9 (lines 133–135): `Papers.arxiv_2201_12496.IsTightAt.inter_and_union`,
  `Papers.arxiv_2201_12496.IsTightAt.inter`, `Papers.arxiv_2201_12496.IsTightAt.union`.
-/

@[expose] public section

open scoped Finset
open MultiHypergraph

namespace Papers.arxiv_2201_12496

/-! ### 1. Connected hypergraphs and spanning-tree degree realization -/

section ConnectedAndRealization
variable {V E : Type*}

/-- If the Levi incidence graph `H.leviGraph` is connected and every active hyperedge of `H` is
nonempty, then the vertex set `H.verts` is nonempty. -/
theorem verts_nonempty_of_leviGraph_connected {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    H.verts.Nonempty := by
  rcases hconn.nonempty with ⟨v | e⟩
  · exact ⟨v.1, v.2⟩
  · rcases hne e.1 e.2 with ⟨v, hv⟩; exact ⟨v, H.inc_subset_verts e.2 hv⟩

/-- If `H.verts` is nonempty and `H.leviGraph` is connected, then every active hyperedge
`e ∈ H.edges` has a nonempty incident vertex set `H.inc e`. -/
theorem nonempty_inc_of_leviGraph_connected {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hconn : H.leviGraph.Connected) {e : E} (he : e ∈ H.edges) :
    (H.inc e).Nonempty := by
  rcases hV with ⟨v₀, hv₀⟩
  rcases hconn (Sum.inr ⟨e, he⟩) (Sum.inl ⟨v₀, hv₀⟩) with ⟨w⟩
  have hadj := w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  cases hs : w.snd with
  | inl v => rw [hs] at hadj; exact ⟨v.1, (H.leviGraph_adj_inr_inl ⟨e, he⟩ v).mp hadj⟩
  | inr e' => rw [hs] at hadj; exact False.elim (H.not_leviGraph_adj_inr_inr ⟨e, he⟩ e' hadj)

/-- Connectedness of `H.leviGraph` together with nonemptiness of all active hyperedges is
equivalent to nonemptiness of `H.verts` together with connectedness of `H.leviGraph`. -/
theorem leviGraph_connected_and_nonempty_edges_iff {H : MultiHypergraph V E} :
    (H.leviGraph.Connected ∧ ∀ e ∈ H.edges, (H.inc e).Nonempty) ↔
      (H.verts.Nonempty ∧ H.leviGraph.Connected) :=
  ⟨fun ⟨hconn, hne⟩ ↦ ⟨verts_nonempty_of_leviGraph_connected hconn hne, hconn⟩,
    fun ⟨hV, hconn⟩ ↦ ⟨hconn, fun _ he ↦ nonempty_inc_of_leviGraph_connected hV hconn he⟩⟩

private lemma toHypergraph_vertReachable_of_leviGraph_walk {H : MultiHypergraph V E}
    {x z : H.verts ⊕ H.edges} (w : H.leviGraph.Walk x z) (v : H.verts) (hz : z = Sum.inl v) :
    match x with
    | Sum.inl u => H.toHypergraph.VertReachable u.1 v.1
    | Sum.inr e => ∀ u ∈ H.inc e.1, H.toHypergraph.VertReachable u v.1 := by
  induction w with
  | nil =>
    cases hz; exact Hypergraph.VertReachable.refl (by rw [H.toHypergraph_vertexSet]; exact v.2)
  | @cons x y z hadj _ ih =>
    have ih' := ih hz
    cases x with
    | inl u =>
      cases y with
      | inl u' => exact False.elim (H.not_leviGraph_adj_inl_inl u u' hadj)
      | inr e => exact ih' u.1 ((H.leviGraph_adj_inl_inr u e).mp hadj)
    | inr e =>
      cases y with
      | inl u' =>
        intro u hu
        have hu' : u'.1 ∈ H.inc e.1 := (H.leviGraph_adj_inr_inl e u').mp hadj
        have he_mem : (H.inc e.1 : Set V) ∈ H.toHypergraph.edgeSet := by
          rw [H.toHypergraph_edgeSet]; exact ⟨e.1, e.2, rfl⟩
        exact (Hypergraph.VertReachable.of_mem_edgeSet he_mem hu hu').trans ih'
      | inr e' => exact False.elim (H.not_leviGraph_adj_inr_inr e e' hadj)

private lemma leviGraph_reachable_inl_iff {H : MultiHypergraph V E} (u v : H.verts) :
    H.leviGraph.Reachable (Sum.inl u) (Sum.inl v) ↔
      H.toHypergraph.VertReachable u.1 v.1 := by
  refine ⟨fun h ↦ h.elim fun w ↦ toHypergraph_vertReachable_of_leviGraph_walk w v rfl, fun h ↦ ?_⟩
  rcases (Hypergraph.vertReachable_def H.toHypergraph u.1 v.1).mp h with ⟨-, -, hrel⟩
  suffices ∀ {a b : V}, Relation.ReflTransGen H.toHypergraph.Adj a b →
      ∀ (ha : a ∈ H.verts) (hb : b ∈ H.verts),
        H.leviGraph.Reachable (Sum.inl ⟨a, ha⟩) (Sum.inl ⟨b, hb⟩) from this hrel u.2 v.2
  intro a b hrel
  induction hrel with
  | refl => exact fun _ _ ↦ SimpleGraph.Reachable.refl _
  | @tail x y _ hadj ih =>
    intro ha hy
    rcases hadj with ⟨f, hf, hxf, hyf⟩
    rw [H.toHypergraph_edgeSet] at hf
    rcases hf with ⟨e, he, rfl⟩
    have hxV : x ∈ H.verts := H.inc_subset_verts he hxf
    have h1 : H.leviGraph.Adj (Sum.inl ⟨x, hxV⟩) (Sum.inr ⟨e, he⟩) :=
      (H.leviGraph_adj_inl_inr ⟨x, hxV⟩ ⟨e, he⟩).mpr hxf
    have h2 : H.leviGraph.Adj (Sum.inr ⟨e, he⟩) (Sum.inl ⟨y, hy⟩) :=
      (H.leviGraph_adj_inr_inl ⟨e, he⟩ ⟨y, hy⟩).mpr hyf
    exact (ih ha hxV).trans (h1.reachable.trans h2.reachable)

/-- When every active hyperedge of `H` is nonempty, the Levi incidence graph `H.leviGraph` is
connected if and only if the associated hypergraph `H.toHypergraph` is connected. -/
theorem leviGraph_connected_iff_toHypergraph_isConnected {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    H.leviGraph.Connected ↔ H.toHypergraph.IsConnected := by
  rw [Hypergraph.isConnected_def, H.toHypergraph_vertexSet]
  constructor
  · intro hconn
    exact ⟨Finset.coe_nonempty.mpr (verts_nonempty_of_leviGraph_connected hconn hne),
      fun u hu v hv ↦ (leviGraph_reachable_inl_iff ⟨u, hu⟩ ⟨v, hv⟩).mp (hconn _ _)⟩
  · rintro ⟨⟨v₀, hv₀⟩, hreach⟩
    let center : H.verts ⊕ H.edges := Sum.inl ⟨v₀, hv₀⟩
    have hfrom : ∀ z : H.verts ⊕ H.edges, H.leviGraph.Reachable center z := fun z ↦ by
      cases z with
      | inl v => exact (leviGraph_reachable_inl_iff ⟨v₀, hv₀⟩ v).mpr (hreach hv₀ v.2)
      | inr e =>
        rcases hne e.1 e.2 with ⟨u, hu⟩
        have huV : u ∈ H.verts := H.inc_subset_verts e.2 hu
        have hadj : H.leviGraph.Adj (Sum.inl ⟨u, huV⟩) (Sum.inr e) :=
          (H.leviGraph_adj_inl_inr ⟨u, huV⟩ e).mpr hu
        exact ((leviGraph_reachable_inl_iff ⟨v₀, hv₀⟩ ⟨u, huV⟩).mpr
          (hreach hv₀ huV)).trans hadj.reachable
    have : Nonempty (H.verts ⊕ H.edges) := ⟨center⟩
    exact SimpleGraph.Connected.mk fun a b ↦ (hfrom a).symm.trans (hfrom b)

private lemma edgeSub_edges_eq_toHypergraph (H : MultiHypergraph V E) :
    H.edgeSub (H.edges : Set E) = H.toHypergraph := by
  apply Hypergraph.ext
  · rw [H.edgeSub_vertexSet, H.toHypergraph_vertexSet]
  · rw [H.edgeSub_edgeSet, Set.inter_self, H.toHypergraph_edgeSet]

/-- When every active hyperedge of `H` is nonempty, `H.leviGraph` is connected if and only if
`H.edgeCompCount (H.edges : Set E) = 1`. -/
theorem leviGraph_connected_iff_edgeCompCount_eq_one {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    H.leviGraph.Connected ↔ H.edgeCompCount (H.edges : Set E) = 1 := by
  rw [leviGraph_connected_iff_toHypergraph_isConnected hne,
    Hypergraph.isConnected_iff_componentCount_eq_one, H.edgeCompCount_def,
    edgeSub_edges_eq_toHypergraph H]

private lemma one_le_ncard_neighborSet_inr_of_isTree {H : MultiHypergraph V E}
    {T : SimpleGraph (H.verts ⊕ H.edges)} (hT : T.IsTree) (hV : H.verts.Nonempty)
    (e : H.edges) : 1 ≤ (T.neighborSet (Sum.inr e)).ncard := by
  rcases hV with ⟨v₀, hv₀⟩
  rcases hT.connected (Sum.inr e) (Sum.inl ⟨v₀, hv₀⟩) with ⟨w⟩
  exact (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨w.snd, w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))⟩

/-- When `H.verts` is nonempty, a profile `f : E → ℕ` is a spanning hypertree of `H` if and only if
`f` vanishes outside `H.edges` and there exists a spanning tree `T` of `H.leviGraph` in which every
hyperedge `e : H.edges` has degree `(T.neighborSet (Sum.inr e)).ncard = f e.1 + 1`. -/
theorem isHypertree_iff_exists_spanningTree_degree {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (f : E → ℕ) :
    H.IsHypertree f ↔
      (∀ e ∉ H.edges, f e = 0) ∧
        ∃ T : SimpleGraph (H.verts ⊕ H.edges),
          H.IsSpanningTreeOfLevi T ∧
          ∀ e : H.edges, (T.neighborSet (Sum.inr e)).ncard = f e.1 + 1 := by
  constructor
  · intro hf
    refine ⟨fun _ he ↦ hf.apply_eq_zero_of_notMem he, ?_⟩
    rcases (H.isHypertree_def f).mp hf with ⟨T, hT, htrim⟩
    refine ⟨T, hT, fun e ↦ ?_⟩
    have h1 := one_le_ncard_neighborSet_inr_of_isTree (H.isSpanningTreeOfLevi_iff.mp hT).2 hV e
    have hfe : H.trimmedEdgeDeg T e.1 = f e.1 := congrFun htrim e.1
    rw [H.trimmedEdgeDeg_of_mem e.2] at hfe
    change (T.neighborSet (Sum.inr e)).ncard - 1 = f e.1 at hfe; omega
  · rintro ⟨hzero, T, hT, hdeg⟩
    refine (H.isHypertree_def f).mpr ⟨T, hT, ?_⟩
    ext e; by_cases he : e ∈ H.edges
    · have hde : (T.neighborSet (Sum.inr ⟨e, he⟩)).ncard = f e + 1 := hdeg ⟨e, he⟩
      rw [H.trimmedEdgeDeg_of_mem he, hde]; omega
    · rw [H.trimmedEdgeDeg_of_notMem he, hzero e he]

end ConnectedAndRealization

/-! ### 2. Restricted Levi graphs `G|_{E'}`, component counts `c(E')`, and excess `μ(E')` -/

section LeviRestriction
variable {V E : Type*}

/-- The vertex subset of `H.verts ⊕ H.edges` spanned by a hyperedge subset `E' : Finset E`,
consisting of the active hyperedges in `E'` together with their endpoints in `H.verts`. -/
def leviRestrictionVerts (H : MultiHypergraph V E) (E' : Finset E) :
    Set (H.verts ⊕ H.edges) :=
  {x | match x with
    | Sum.inl v => ∃ e ∈ E', (v : V) ∈ H.inc e
    | Sum.inr e => (e : E) ∈ E'}

/-- Definitional unfolding of `leviRestrictionVerts H E'`. -/
lemma leviRestrictionVerts_def (H : MultiHypergraph V E) (E' : Finset E) :
    leviRestrictionVerts H E' =
      {x | match x with
        | Sum.inl v => ∃ e ∈ E', (v : V) ∈ H.inc e
        | Sum.inr e => (e : E) ∈ E'} := rfl

/-- Membership of a vertex node `Sum.inl v` in `leviRestrictionVerts H E'`. -/
@[simp, grind =]
lemma sum_inl_mem_leviRestrictionVerts_iff {H : MultiHypergraph V E} {E' : Finset E}
    {v : H.verts} :
    Sum.inl v ∈ leviRestrictionVerts H E' ↔ ∃ e ∈ E', (v : V) ∈ H.inc e := Iff.rfl

/-- Membership of an edge node `Sum.inr e` in `leviRestrictionVerts H E'`. -/
@[simp, grind =]
lemma sum_inr_mem_leviRestrictionVerts_iff {H : MultiHypergraph V E} {E' : Finset E}
    {e : H.edges} :
    Sum.inr e ∈ leviRestrictionVerts H E' ↔ (e : E) ∈ E' := Iff.rfl

/-- The empty hyperedge subset spans no vertices in `H.verts ⊕ H.edges`. -/
@[simp, grind =]
lemma leviRestrictionVerts_empty (H : MultiHypergraph V E) :
    leviRestrictionVerts H ∅ = ∅ := by ext x; cases x <;> simp

/-- The restricted bipartite Levi graph `G|_{E'}` induced on `leviRestrictionVerts H E'`. -/
def leviRestriction (H : MultiHypergraph V E) (E' : Finset E) :
    SimpleGraph (leviRestrictionVerts H E') :=
  H.leviGraph.induce (leviRestrictionVerts H E')

/-- Definitional unfolding of `leviRestriction H E'`. -/
lemma leviRestriction_def (H : MultiHypergraph V E) (E' : Finset E) :
    leviRestriction H E' = H.leviGraph.induce (leviRestrictionVerts H E') := rfl

/-- The number `c(E')` of connected components of the restricted Levi graph `leviRestriction H E'`.
-/
noncomputable def leviRestrictionCompCount (H : MultiHypergraph V E) (E' : Finset E) : ℕ :=
  Nat.card (leviRestriction H E').ConnectedComponent

/-- Definitional unfolding of `leviRestrictionCompCount H E'`. -/
lemma leviRestrictionCompCount_def (H : MultiHypergraph V E) (E' : Finset E) :
    leviRestrictionCompCount H E' = Nat.card (leviRestriction H E').ConnectedComponent := rfl

/-- The empty hyperedge restriction has `0` connected components. -/
@[simp, grind =]
lemma leviRestrictionCompCount_empty (H : MultiHypergraph V E) :
    leviRestrictionCompCount H ∅ = 0 := by
  rw [leviRestrictionCompCount_def]
  have hemp : IsEmpty (leviRestriction H ∅).ConnectedComponent :=
    ⟨Quot.ind fun ⟨x, hx⟩ ↦ False.elim (by simp at hx)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hemp)

/-- The hyperedge-subset rank excess `μ(E')`, equal to `0` when `E' = ∅` and to
`H.edgeUnionCard E' - leviRestrictionCompCount H E'` when `E'` is nonempty. -/
noncomputable def leviExcess (H : MultiHypergraph V E) (E' : Finset E) : ℕ :=
  @ite _ (E' = ∅) (Classical.dec _) 0 (H.edgeUnionCard E' - leviRestrictionCompCount H E')

/-- Definitional unfolding of `leviExcess H E'`. -/
lemma leviExcess_def (H : MultiHypergraph V E) (E' : Finset E) :
    leviExcess H E' =
      @ite _ (E' = ∅) (Classical.dec _) 0
        (H.edgeUnionCard E' - leviRestrictionCompCount H E') := rfl

/-- The excess `leviExcess H ∅` of the empty hyperedge set is `0`. -/
@[simp, grind =]
lemma leviExcess_empty (H : MultiHypergraph V E) : leviExcess H ∅ = 0 := by
  rw [leviExcess_def]; split_ifs with h <;> [rfl; exact False.elim (h rfl)]

/-- Evaluation of `leviExcess H E'` on a nonempty hyperedge subset `E'`. -/
lemma leviExcess_of_nonempty (H : MultiHypergraph V E) {E' : Finset E} (hE' : E'.Nonempty) :
    leviExcess H E' = H.edgeUnionCard E' - leviRestrictionCompCount H E' := by
  rw [leviExcess_def]; split_ifs with h <;> [exact False.elim (hE'.ne_empty h); rfl]

/-- Unconditional difference formula `leviExcess H E' = H.edgeUnionCard E' - c(E')`. -/
-- Kept off `@[simp]` so `leviExcess_empty` stays in `simpNF`.
@[grind =]
lemma leviExcess_eq_sub (H : MultiHypergraph V E) (E' : Finset E) :
    leviExcess H E' = H.edgeUnionCard E' - leviRestrictionCompCount H E' := by
  rw [leviExcess_def]; split_ifs with h
  · subst h; rw [H.edgeUnionCard_empty, leviRestrictionCompCount_empty]
  · rfl

private noncomputable def equivOfSurjectiveIff {X α β : Type*} {f : X → α} {g : X → β}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hfg : ∀ x y, f x = f y ↔ g x = g y) : α ≃ β where
  toFun a := g (hf a).choose
  invFun b := f (hg b).choose
  left_inv a := ((hfg _ _).mpr (hg _).choose_spec).trans (hf a).choose_spec
  right_inv b := ((hfg _ _).mp (hf _).choose_spec).trans (hg b).choose_spec

private lemma edgeSub_vertReachable_of_leviRestriction_walk {H : MultiHypergraph V E}
    {E' : Finset E} {x z : leviRestrictionVerts H E'}
    (w : (leviRestriction H E').Walk x z) (v : H.verts) (hz : z.1 = Sum.inl v) :
    match x.1 with
    | Sum.inl u => (H.edgeSub (E' : Set E)).VertReachable u.1 v.1
    | Sum.inr e => ∀ u ∈ H.inc e.1, (H.edgeSub (E' : Set E)).VertReachable u v.1 := by
  induction w with
  | @nil u =>
    rcases u with ⟨_, _⟩; cases hz
    exact Hypergraph.VertReachable.refl (by rw [H.edgeSub_vertexSet]; exact v.2)
  | @cons x y z hadj _ ih =>
    have ih' := ih hz
    have hadjL : H.leviGraph.Adj x.1 y.1 :=
      SimpleGraph.induce_adj.mp (by rwa [leviRestriction_def] at hadj)
    rcases x with ⟨u | e, hx⟩
    · rcases y with ⟨u' | e, _⟩
      · exact False.elim (H.not_leviGraph_adj_inl_inl u u' hadjL)
      · exact ih' u.1 ((H.leviGraph_adj_inl_inr u e).mp hadjL)
    · rcases y with ⟨u' | e', _⟩
      · intro u hu
        have hu' : u'.1 ∈ H.inc e.1 := (H.leviGraph_adj_inr_inl e u').mp hadjL
        have he_mem : (H.inc e.1 : Set V) ∈ (H.edgeSub (E' : Set E)).edgeSet := by
          rw [H.edgeSub_edgeSet]; exact ⟨e.1, ⟨hx, e.2⟩, rfl⟩
        exact (Hypergraph.VertReachable.of_mem_edgeSet he_mem hu hu').trans ih'
      · exact False.elim (H.not_leviGraph_adj_inr_inr e e' hadjL)

private lemma leviRestriction_reachable_inl_iff {H : MultiHypergraph V E} {E' : Finset E}
    {u v : H.verts} (hu : Sum.inl u ∈ leviRestrictionVerts H E')
    (hv : Sum.inl v ∈ leviRestrictionVerts H E') :
    (leviRestriction H E').Reachable ⟨Sum.inl u, hu⟩ ⟨Sum.inl v, hv⟩ ↔
      (H.edgeSub (E' : Set E)).VertReachable u.1 v.1 := by
  refine ⟨fun h ↦ h.elim fun w ↦ edgeSub_vertReachable_of_leviRestriction_walk w v rfl, fun h ↦ ?_⟩
  rcases (Hypergraph.vertReachable_def (H.edgeSub (E' : Set E)) u.1 v.1).mp h with ⟨-, -, hrel⟩
  suffices ∀ {a b : V}, Relation.ReflTransGen (H.edgeSub (E' : Set E)).Adj a b →
      ∀ (ha : a ∈ H.verts) (hb : b ∈ H.verts)
        (haR : Sum.inl ⟨a, ha⟩ ∈ leviRestrictionVerts H E')
        (hbR : Sum.inl ⟨b, hb⟩ ∈ leviRestrictionVerts H E'),
        (leviRestriction H E').Reachable ⟨Sum.inl ⟨a, ha⟩, haR⟩ ⟨Sum.inl ⟨b, hb⟩, hbR⟩ from
    this hrel u.2 v.2 hu hv
  intro a b hrel
  induction hrel with
  | refl => exact fun _ _ _ _ ↦ SimpleGraph.Reachable.refl _
  | @tail x y _ hadj ih =>
    intro ha hy haR hyR
    rcases hadj with ⟨f, hf, hxf, hyf⟩
    rw [H.edgeSub_edgeSet] at hf
    rcases hf with ⟨e, ⟨heE', heH⟩, rfl⟩
    have hxV : x ∈ H.verts := H.inc_subset_verts heH hxf
    have hxR : Sum.inl ⟨x, hxV⟩ ∈ leviRestrictionVerts H E' := ⟨e, heE', hxf⟩
    let eR : leviRestrictionVerts H E' := ⟨Sum.inr ⟨e, heH⟩, heE'⟩
    have h1 : (leviRestriction H E').Adj ⟨Sum.inl ⟨x, hxV⟩, hxR⟩ eR := by
      rw [leviRestriction_def, SimpleGraph.induce_adj]
      exact (H.leviGraph_adj_inl_inr ⟨x, hxV⟩ ⟨e, heH⟩).mpr hxf
    have h2 : (leviRestriction H E').Adj eR ⟨Sum.inl ⟨y, hy⟩, hyR⟩ := by
      rw [leviRestriction_def, SimpleGraph.induce_adj]
      exact (H.leviGraph_adj_inr_inl ⟨e, heH⟩ ⟨y, hy⟩).mpr hyf
    exact (ih ha hxV haR hxR).trans (h1.reachable.trans h2.reachable)

private lemma edgeSub_componentOf_outside {H : MultiHypergraph V E} {E' : Finset E} {u : V}
    (huV : u ∈ H.verts) (hu_not : ¬ ∃ e ∈ E', u ∈ H.inc e) :
    (H.edgeSub (E' : Set E)).componentOf u = {u} := by
  ext w; rw [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, by
    rintro rfl; exact Hypergraph.VertReachable.refl (by rw [H.edgeSub_vertexSet]; exact huV)⟩
  rcases (Hypergraph.vertReachable_def _ u w).mp h with ⟨-, -, hrel⟩; clear h
  cases hrel with
  | refl => rfl
  | @tail z _ hrel' hadj =>
    exfalso; revert w hadj
    induction hrel' with
    | refl =>
      rintro _ ⟨f, hf, huf, -⟩; rw [H.edgeSub_edgeSet] at hf
      rcases hf with ⟨e, ⟨heE', -⟩, rfl⟩; exact hu_not ⟨e, heE', huf⟩
    | tail _ hadj₀ ih => exact fun _ _ ↦ ih _ hadj₀

/-- **Component-union identity for hyperedge restrictions.** When every active hyperedge of `H` is
nonempty, for every `E' : Finset E`,
`H.edgeCompCount (E' : Set E) + H.edgeUnionCard E' = leviRestrictionCompCount H E' + #H.verts`. -/
theorem edgeCompCount_add_edgeUnionCard {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (E' : Finset E) :
    H.edgeCompCount (E' : Set E) + H.edgeUnionCard E' =
      leviRestrictionCompCount H E' + #H.verts := by
  classical
  let G := H.edgeSub (E' : Set E)
  let Ufin : Finset V := E'.biUnion H.inc
  let U : Set V := (Ufin : Set V)
  have hU_verts : ∀ {v : V}, v ∈ U → v ∈ H.verts := fun {v} hv ↦ by
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hv) with ⟨e, _, hve⟩
    exact H.mem_verts_of_mem_inc hve
  have hU_sub : U ⊆ (H.verts : Set V) := fun _ hv ↦ Finset.mem_coe.mpr (hU_verts hv)
  have hmemU : ∀ v : V, v ∈ U ↔ ∃ e ∈ E', v ∈ H.inc e := fun _ ↦ Finset.mem_biUnion
  let f : U → (leviRestriction H E').ConnectedComponent := fun u ↦
    (leviRestriction H E').connectedComponentMk
      ⟨Sum.inl ⟨u.1, hU_verts u.2⟩, sum_inl_mem_leviRestrictionVerts_iff.mpr ((hmemU u.1).mp u.2)⟩
  let g : U → G.componentOf '' U := fun u ↦ ⟨G.componentOf u.1, u.1, u.2, rfl⟩
  have hf_surj : Function.Surjective f := Quot.ind fun ⟨z, hz⟩ ↦ by
    cases z with
    | inl v => exact ⟨⟨v.1, (hmemU v.1).mpr (sum_inl_mem_leviRestrictionVerts_iff.mp hz)⟩, rfl⟩
    | inr e =>
      rcases hne e.1 e.2 with ⟨v₀, hv₀⟩
      have hv₀U : v₀ ∈ U :=
        (hmemU v₀).mpr ⟨e.1, sum_inr_mem_leviRestrictionVerts_iff.mp hz, hv₀⟩
      have hadj : (leviRestriction H E').Adj
          ⟨Sum.inl ⟨v₀, hU_verts hv₀U⟩,
            sum_inl_mem_leviRestrictionVerts_iff.mpr ((hmemU v₀).mp hv₀U)⟩
          ⟨Sum.inr e, hz⟩ := by
        rw [leviRestriction_def, SimpleGraph.induce_adj]
        exact (H.leviGraph_adj_inl_inr ⟨v₀, hU_verts hv₀U⟩ e).mpr hv₀
      exact ⟨⟨v₀, hv₀U⟩, SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable⟩
  have hg_surj : Function.Surjective g := fun ⟨_, u, hu, hC⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hC⟩
  have hfg : ∀ x y : U, f x = f y ↔ g x = g y := fun x y ↦ by
    have hxG : x.1 ∈ G.vertexSet := by rw [H.edgeSub_vertexSet]; exact hU_sub x.2
    change (leviRestriction H E').connectedComponentMk _ =
        (leviRestriction H E').connectedComponentMk _ ↔ g x = g y
    rw [SimpleGraph.ConnectedComponent.eq, leviRestriction_reachable_inl_iff,
      ← G.componentOf_eq_componentOf_iff hxG, Subtype.ext_iff]
  have hcard_in : (G.componentOf '' U).ncard = leviRestrictionCompCount H E' := by
    rw [← Nat.card_coe_set_eq, leviRestrictionCompCount_def]
    exact Nat.card_congr (equivOfSurjectiveIff hf_surj hg_surj hfg).symm
  let W : Set V := (H.verts : Set V) \ U
  have hV_union : G.vertexSet = U ∪ W := by rw [H.edgeSub_vertexSet, Set.union_sdiff_cancel hU_sub]
  have hout_eq : G.componentOf '' W = (fun u : V ↦ ({u} : Set V)) '' W :=
    Set.image_congr fun u ⟨huV, huU⟩ ↦ edgeSub_componentOf_outside huV (huU ∘ (hmemU u).mpr)
  have hcomp_split : G.components = (G.componentOf '' U) ∪ (G.componentOf '' W) := by
    rw [Hypergraph.components_def, hV_union, Set.image_union]
  have hdisj : Disjoint (G.componentOf '' U) (G.componentOf '' W) := by
    rw [hout_eq, Set.disjoint_left]
    rintro _ ⟨u, huU, rfl⟩ ⟨w, ⟨-, hwU⟩, heq⟩
    have huG : u ∈ G.componentOf u :=
      G.mem_componentOf_self (by rw [H.edgeSub_vertexSet]; exact hU_sub huU)
    rw [← heq] at huG; exact hwU (Set.mem_singleton_iff.mp huG ▸ huU)
  have hfinU : (G.componentOf '' U).Finite := Ufin.finite_toSet.image _
  have hfinW : (G.componentOf '' W).Finite :=
    (H.verts.finite_toSet.subset Set.sdiff_subset).image _
  have hcomp_ncard : H.edgeCompCount (E' : Set E) = leviRestrictionCompCount H E' + W.ncard := by
    rw [H.edgeCompCount_def, Hypergraph.componentCount_def, hcomp_split,
      Set.ncard_union_eq hdisj hfinU hfinW, hcard_in, hout_eq,
      Set.ncard_image_of_injective _ Set.singleton_injective]
  have hW_ncard : W.ncard + U.ncard = #H.verts := by
    rw [Set.ncard_sdiff hU_sub Ufin.finite_toSet,
      Nat.sub_add_cancel (Set.ncard_le_ncard hU_sub H.verts.finite_toSet), Set.ncard_coe_finset]
  have hU_ncard : U.ncard = H.edgeUnionCard E' := by
    rw [Set.ncard_coe_finset, H.edgeUnionCard_eq_card_biUnion]
  omega

/-- When every active hyperedge of `H` is nonempty, `leviRestrictionCompCount H E'` is at most
`H.edgeUnionCard E'`. -/
theorem leviRestrictionCompCount_le_edgeUnionCard {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (E' : Finset E) :
    leviRestrictionCompCount H E' ≤ H.edgeUnionCard E' := by
  have h1 := edgeCompCount_add_edgeUnionCard hne E'
  have h2 := H.edgeCompCount_le_card_verts (E' : Set E)
  omega

/-- Subtraction-free rank-excess identity: when every active hyperedge of `H` is nonempty,
`leviExcess H E' + leviRestrictionCompCount H E' = H.edgeUnionCard E'`. -/
theorem leviExcess_add_leviRestrictionCompCount {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (E' : Finset E) :
    leviExcess H E' + leviRestrictionCompCount H E' = H.edgeUnionCard E' := by
  rw [leviExcess_eq_sub]
  exact Nat.sub_add_cancel (leviRestrictionCompCount_le_edgeUnionCard hne E')

/-- When every active hyperedge of `H` is nonempty, `leviExcess H E'` coincides with the rank
`H.toPolymatroid.rk (E' : Set E)` of `E'` in the hypergraphical polymatroid `H.toPolymatroid`. -/
theorem leviExcess_eq_toPolymatroid_rk {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (E' : Finset E) :
    leviExcess H E' = H.toPolymatroid.rk (E' : Set E) := by
  have h1 := edgeCompCount_add_edgeUnionCard hne E'
  have h2 := leviExcess_add_leviRestrictionCompCount hne E'
  have h3 := H.toPolymatroid_rk_add_edgeCompCount (E' : Set E)
  omega

/-- Monotonicity of `leviExcess H` under subset inclusion when active hyperedges are nonempty. -/
theorem leviExcess_mono {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {E₁ E₂ : Finset E} (hsub : E₁ ⊆ E₂) :
    leviExcess H E₁ ≤ leviExcess H E₂ := by
  rw [leviExcess_eq_toPolymatroid_rk hne, leviExcess_eq_toPolymatroid_rk hne]
  exact H.toPolymatroid.rk_mono (Finset.coe_subset.mpr hsub)

/-- For a connected hypergraph `H` with nonempty hyperedges, `leviExcess H H.edges = #H.verts - 1`.
-/
theorem leviExcess_edges_of_connected {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    leviExcess H H.edges = #H.verts - 1 := by
  rw [leviExcess_eq_toPolymatroid_rk hne, H.toPolymatroid_rk,
    (leviGraph_connected_iff_edgeCompCount_eq_one hne).mp hconn]

/-- For every nonempty subset `E' ⊆ H.edges` in a hypergraph with nonempty hyperedges,
`leviExcess H E' + 1 ≤ H.edgeUnionCard E'`. -/
theorem leviExcess_add_one_le_edgeUnionCard {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {E' : Finset E} (hsub : E' ⊆ H.edges)
    (hE' : E'.Nonempty) :
    leviExcess H E' + 1 ≤ H.edgeUnionCard E' := by
  rcases hE' with ⟨e, he⟩
  have hpos : 1 ≤ leviRestrictionCompCount H E' := by
    rw [leviRestrictionCompCount_def]
    have : Nonempty (leviRestriction H E').ConnectedComponent :=
      ⟨(leviRestriction H E').connectedComponentMk ⟨Sum.inr ⟨e, hsub he⟩, he⟩⟩
    exact Nat.card_pos
  have hadd := leviExcess_add_leviRestrictionCompCount hne E'
  omega

end LeviRestriction

section LeviExcessSubmodular
variable {V E : Type*} [DecidableEq E]

/-- **Submodularity of `leviExcess H`.** When every active hyperedge of `H` is nonempty,
`leviExcess H (A ∩ B) + leviExcess H (A ∪ B) ≤ leviExcess H A + leviExcess H B`. -/
theorem leviExcess_inter_add_union_le {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) (A B : Finset E) :
    leviExcess H (A ∩ B) + leviExcess H (A ∪ B) ≤ leviExcess H A + leviExcess H B := by
  rw [leviExcess_eq_toPolymatroid_rk hne, leviExcess_eq_toPolymatroid_rk hne,
    leviExcess_eq_toPolymatroid_rk hne, leviExcess_eq_toPolymatroid_rk hne,
    Finset.coe_inter, Finset.coe_union]
  exact H.toPolymatroid.rk_submod (A : Set E) (B : Set E)

end LeviExcessSubmodular

/-! ### 3. Necessary conditions on spanning hypertrees -/

section KalmanConditions
variable {V E : Type*}

private lemma natCard_leviRestrictionVerts {H : MultiHypergraph V E} {E' : Finset E}
    (hE' : E' ⊆ H.edges) :
    Nat.card (leviRestrictionVerts H E') = H.edgeUnionCard E' + #E' := by
  classical
  let U : Finset V := E'.biUnion H.inc
  have hU : U ⊆ H.verts := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩; exact H.inc_subset_verts (hE' he) hve
  let ev : U ⊕ E' ≃ leviRestrictionVerts H E' :=
    { toFun
        | Sum.inl u => ⟨Sum.inl ⟨u.1, hU u.2⟩, Finset.mem_biUnion.mp u.2⟩
        | Sum.inr e => ⟨Sum.inr ⟨e.1, hE' e.2⟩, e.2⟩
      invFun
        | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v.1, Finset.mem_biUnion.mpr hv⟩
        | ⟨Sum.inr e, he⟩ => Sum.inr ⟨e.1, he⟩
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl }
  rw [Nat.card_congr ev.symm, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe, H.edgeUnionCard_eq_card_biUnion]

private lemma ncard_edgeSet_induce_leviRestrictionVerts {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph)
    {E' : Finset E} (hE' : E' ⊆ H.edges) :
    (G'.induce (leviRestrictionVerts H E')).edgeSet.ncard =
      ∑ e ∈ E'.attach, (G'.neighborSet (Sum.inr ⟨e.1, hE' e.2⟩)).ncard := by
  have hmem : ∀ (e : E') (z : G'.neighborSet (Sum.inr ⟨e.1, hE' e.2⟩)),
      z.1 ∈ leviRestrictionVerts H E' := by
    rintro ⟨e, heE'⟩ ⟨v | e', hz⟩
    · exact ⟨e, heE', (H.leviGraph_adj_inr_inl ⟨e, hE' heE'⟩ v).mp (hG' hz)⟩
    · exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hz))
  let φ : (e : E') × G'.neighborSet (Sum.inr ⟨e.1, hE' e.2⟩) →
      (G'.induce (leviRestrictionVerts H E')).edgeSet :=
    fun ⟨e, z⟩ ↦ ⟨s(⟨Sum.inr ⟨e.1, hE' e.2⟩, e.2⟩, ⟨z.1, hmem e z⟩), z.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e₁, he₁⟩, ⟨z₁, hz₁⟩⟩ ⟨⟨e₂, he₂⟩, ⟨z₂, hz₂⟩⟩ heq
      have hs := Sym2.eq_iff.mp (Subtype.mk.inj heq)
      cases z₁ with
      | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hz₁))
      | inl v₁ => cases z₂ with
        | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hz₂))
        | inl v₂ => rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> [(cases h1; cases h2; rfl); cases h1]
    · rintro ⟨m, hm⟩
      induction m using Sym2.ind with
      | _ a b =>
        have hab : G'.Adj a.1 b.1 := hm
        rcases a with ⟨a1, haR⟩; rcases b with ⟨b1, hbR⟩
        cases a1 with
        | inl v => cases b1 with
          | inl _ => exact False.elim (H.not_leviGraph_adj_inl_inl _ _ (hG' hab))
          | inr e => exact ⟨⟨⟨e.1, hbR⟩, ⟨Sum.inl v, hab.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
        | inr e => cases b1 with
          | inl v => exact ⟨⟨⟨e.1, haR⟩, ⟨Sum.inl v, hab⟩⟩, rfl⟩
          | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hab))
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective φ hφ).symm, Nat.card_sigma]
  simp_rw [Nat.card_coe_set_eq]; rfl

/-- When `H.verts` is nonempty, every spanning hypertree `f` of `H` satisfies
`f e.1 ≤ (H.leviGraph.neighborSet (Sum.inr e)).ncard - 1` for every active hyperedge `e : H.edges`.
-/
theorem IsHypertree.le_ncard_neighborSet_leviGraph_sub_one {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) {f : E → ℕ} (hf : H.IsHypertree f) (e : H.edges) :
    f e.1 ≤ (H.leviGraph.neighborSet (Sum.inr e)).ncard - 1 := by
  rcases (isHypertree_iff_exists_spanningTree_degree hV f).mp hf with ⟨_, T, hT, hdeg⟩
  have hle : (T.neighborSet (Sum.inr e)).ncard ≤ (H.leviGraph.neighborSet (Sum.inr e)).ncard :=
    Set.ncard_le_ncard (SimpleGraph.neighborSet_mono (H.isSpanningTreeOfLevi_iff.mp hT).1 _)
      (Set.toFinite _)
  have heq := hdeg e; omega

/-- When `H.verts` is nonempty, every spanning hypertree `f` of `H` satisfies
`∑ e ∈ H.edges, f e = #H.verts - 1`. -/
theorem IsHypertree.sum_edges_eq_card_verts_sub_one {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) {f : E → ℕ} (hf : H.IsHypertree f) :
    ∑ e ∈ H.edges, f e = #H.verts - 1 := by
  have h := ((H.isHypertree_iff_polymatroid hV f).mp hf).2.1; omega

/-- When every active hyperedge of `H` is nonempty, every spanning hypertree `f` of `H` satisfies
`∑ e ∈ E', f e ≤ leviExcess H E'` for every subset `E' ⊆ H.edges`. -/
theorem IsHypertree.sum_le_leviExcess {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {E' : Finset E} (hE' : E' ⊆ H.edges) :
    ∑ e ∈ E', f e ≤ leviExcess H E' := by
  rcases E'.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · simp
  · rcases hne e₀ (hE' he₀) with ⟨v₀, hv₀⟩
    have hV : H.verts.Nonempty := ⟨v₀, H.inc_subset_verts (hE' he₀) hv₀⟩
    rcases (isHypertree_iff_exists_spanningTree_degree hV f).mp hf with ⟨_, T, hT, hdeg⟩
    rcases H.isSpanningTreeOfLevi_iff.mp hT with ⟨hT_le, hT_tree⟩
    have hF_le : T.induce (leviRestrictionVerts H E') ≤ leviRestriction H E' := by
      rw [leviRestriction_def]; exact fun _ _ hadj ↦ hT_le hadj
    have hcomp_le : leviRestrictionCompCount H E' ≤
        Nat.card (T.induce (leviRestrictionVerts H E')).ConnectedComponent := by
      rw [leviRestrictionCompCount_def]
      exact Nat.card_le_card_of_surjective _
        (SimpleGraph.ConnectedComponent.surjective_map_ofLE hF_le)
    have hacyc := (hT_tree.isAcyclic.induce
      (leviRestrictionVerts H E')).ncard_edgeSet_add_card_connectedComponent
    have hsum_deg : ∑ e ∈ E'.attach, (T.neighborSet (Sum.inr ⟨e.1, hE' e.2⟩)).ncard =
        (∑ e ∈ E', f e) + #E' :=
      (Finset.sum_congr rfl fun e _ ↦ hdeg ⟨e.1, hE' e.2⟩).trans <| by
        rw [Finset.sum_add_distrib, Finset.sum_attach E' f, Finset.sum_const,
          Finset.card_attach, smul_eq_mul, mul_one]
    rw [ncard_edgeSet_induce_leviRestrictionVerts hT_le hE', hsum_deg,
      natCard_leviRestrictionVerts hE'] at hacyc
    have hex := leviExcess_add_leviRestrictionCompCount hne E'
    omega

/-- **Kálmán's necessary conditions for spanning hypertrees.** In a connected hypergraph `H` with
nonempty hyperedges, every spanning hypertree `f` satisfies `0 ≤ f(e) ≤ d_{Bip H}(e) - 1` for all
`e ∈ H.edges`, `∑_{e ∈ H.edges} f(e) = |V| - 1`, and `∑_{e ∈ E'} f(e) ≤ μ(E')` for all
`E' ⊆ H.edges`. -/
theorem IsHypertree.kalman_conditions {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) :
    (∀ e : H.edges, 0 ≤ f e.1 ∧ f e.1 ≤ (H.leviGraph.neighborSet (Sum.inr e)).ncard - 1) ∧
      ∑ e ∈ H.edges, f e = #H.verts - 1 ∧
      ∀ E' ⊆ H.edges, ∑ e ∈ E', f e ≤ leviExcess H E' := by
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  exact ⟨fun e ↦ ⟨Nat.zero_le _, IsHypertree.le_ncard_neighborSet_leviGraph_sub_one hV hf e⟩,
    IsHypertree.sum_edges_eq_card_verts_sub_one hV hf,
    fun _ hE' ↦ IsHypertree.sum_le_leviExcess hne hf hE'⟩

end KalmanConditions

/-! ### 4. Cycle-free subgraph realization and hypertree sufficiency criteria -/

section CycleFreeAndSufficiency
variable {V E : Type*}

/-- **Sufficiency of the `μ(E')` rank bounds for hypertrees.** In a connected hypergraph `H` with
nonempty hyperedges, any profile `g : E → ℕ` supported on `H.edges` with total sum
`∑_{e ∈ H.edges} g(e) = |V| - 1` and `∑_{e ∈ E'} g(e) ≤ μ(E')` on all nonempty `E' ⊆ H.edges`
is a spanning hypertree of `H`. -/
theorem isHypertree_of_sum_eq_and_le_leviExcess {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {g : E → ℕ}
    (hg_supp : ∀ e ∉ H.edges, g e = 0) (hg_sum : ∑ e ∈ H.edges, g e = #H.verts - 1)
    (hg_le : ∀ E' ⊆ H.edges, E'.Nonempty → ∑ e ∈ E', g e ≤ leviExcess H E') :
    H.IsHypertree g := by
  have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
  have hpos : 1 ≤ #H.verts := Finset.card_pos.mpr hV
  refine (H.isHypertree_iff_polymatroid hV g).mpr ⟨hg_supp, by omega, fun S hS hSne ↦ ?_⟩
  have h1 := hg_le S hS hSne
  have h2 := leviExcess_add_one_le_edgeUnionCard hne hS hSne
  omega

private lemma augment_step_of_sum_lt_leviExcess {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {h : E → ℕ}
    (hh_supp : ∀ e ∉ H.edges, h e = 0)
    (hh_le : ∀ S ⊆ H.edges, ∑ e ∈ S, h e ≤ leviExcess H S)
    (hlt : ∑ e ∈ H.edges, h e < leviExcess H H.edges) :
    ∃ h' : E → ℕ,
      (∀ e ∉ H.edges, h' e = 0) ∧
      (∀ e ∈ H.edges, h e ≤ h' e) ∧
      ∑ e ∈ H.edges, h' e = (∑ e ∈ H.edges, h e) + 1 ∧
      ∀ S ⊆ H.edges, ∑ e ∈ S, h' e ≤ leviExcess H S := by
  classical
  let tightFam : Finset (Finset E) :=
    H.edges.powerset.filter fun S ↦ ∑ e ∈ S, h e = leviExcess H S
  obtain ⟨M, hM_mem, hM_max⟩ :=
    Finset.exists_max_image tightFam Finset.card ⟨∅, by simp [tightFam]⟩
  rcases Finset.mem_filter.mp hM_mem with ⟨hM_pow, hM_tight⟩
  have hM_sub : M ⊆ H.edges := Finset.mem_powerset.mp hM_pow
  have hsub_M : ∀ S ⊆ H.edges, ∑ e ∈ S, h e = leviExcess H S → S ⊆ M := fun S hS htS ↦ by
    have hle_i := hh_le (M ∩ S) (Finset.inter_subset_left.trans hM_sub)
    have hle_u := hh_le (M ∪ S) (Finset.union_subset hM_sub hS)
    have hsum_ui := Finset.sum_union_inter (s₁ := M) (s₂ := S) (f := h)
    have hsubm := leviExcess_inter_add_union_le hne M S
    have hu_mem : M ∪ S ∈ tightFam := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hM_sub hS), by omega⟩
    exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left
      (hM_max (M ∪ S) hu_mem)) ▸ Finset.subset_union_right
  have hnot_sub : ¬ H.edges ⊆ M := fun hall ↦ by
    have hMeq : M = H.edges := Finset.Subset.antisymm hM_sub hall
    rw [hMeq] at hM_tight; omega
  obtain ⟨e₀, he₀, he₀_notM⟩ := Finset.not_subset.mp hnot_sub
  let h' : E → ℕ := Function.update h e₀ (h e₀ + 1)
  refine ⟨h', ?_, fun e _ ↦ by by_cases he : e = e₀ <;> simp [h', he], ?_, ?_⟩
  · intro e he
    simp [h', show e ≠ e₀ from fun heq ↦ he (heq ▸ he₀), hh_supp e he]
  · dsimp only [h']; rw [Finset.sum_update_of_mem he₀]
    have := Finset.sum_eq_add_sum_sdiff_singleton_of_mem he₀ h; omega
  · intro S hS; dsimp only [h']
    by_cases he₀S : e₀ ∈ S
    · rw [Finset.sum_update_of_mem he₀S]
      have hadd := Finset.sum_eq_add_sum_sdiff_singleton_of_mem he₀S h
      have hleS := hh_le S hS
      have hne_tight : ∑ e ∈ S, h e ≠ leviExcess H S := fun ht ↦ he₀_notM (hsub_M S hS ht he₀S)
      omega
    · rw [Finset.sum_update_of_notMem he₀S]; exact hh_le S hS

private lemma exists_sum_eq_leviExcess_ge {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) :
    ∀ (k : ℕ) {h : E → ℕ},
      (∀ e ∉ H.edges, h e = 0) →
      (∀ S ⊆ H.edges, ∑ e ∈ S, h e ≤ leviExcess H S) →
      leviExcess H H.edges - ∑ e ∈ H.edges, h e = k →
      ∃ f : E → ℕ,
        (∀ e ∉ H.edges, f e = 0) ∧
        (∀ e ∈ H.edges, h e ≤ f e) ∧
        ∑ e ∈ H.edges, f e = leviExcess H H.edges ∧
        ∀ S ⊆ H.edges, ∑ e ∈ S, f e ≤ leviExcess H S
  | 0, h, hh_supp, hh_le, hk => by
    have hle_all := hh_le H.edges Finset.Subset.rfl
    exact ⟨h, hh_supp, fun _ _ ↦ le_rfl, by omega, hh_le⟩
  | k + 1, h, hh_supp, hh_le, hk => by
    obtain ⟨h', hh'_supp, hh'_ge, hh'_sum, hh'_le⟩ :=
      augment_step_of_sum_lt_leviExcess hne hh_supp hh_le (by omega)
    obtain ⟨f, hf_supp, hf_ge, hf_sum, hf_le⟩ :=
      exists_sum_eq_leviExcess_ge hne k hh'_supp hh'_le (by omega)
    exact ⟨f, hf_supp, fun e he ↦ (hh'_ge e he).trans (hf_ge e he), hf_sum, hf_le⟩

/-- **Cycle-free Levi subgraph realization of `μ`-bounded profiles.** In a connected hypergraph
`H` with nonempty hyperedges, if `g : E → ℕ` satisfies `∑_{e ∈ E'} g(e) ≤ μ(E')` for every
nonempty subset `E' ⊆ H.edges`, then there exists an acyclic subgraph `G' ≤ H.leviGraph` such that
`(G'.neighborSet (Sum.inr e)).ncard = g e.1 + 1` for every active hyperedge `e : H.edges`. -/
theorem exists_isAcyclic_le_leviGraph_of_sum_le_leviExcess {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {g : E → ℕ}
    (hg_le : ∀ E' ⊆ H.edges, E'.Nonempty → ∑ e ∈ E', g e ≤ leviExcess H E') :
    ∃ G' : SimpleGraph (H.verts ⊕ H.edges),
      G' ≤ H.leviGraph ∧ G'.IsAcyclic ∧
      ∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = g e.1 + 1 := by
  classical
  rcases H.edges.eq_empty_or_nonempty with hE0 | _
  · exact ⟨⊥, bot_le, SimpleGraph.isAcyclic_bot, fun e ↦
      False.elim (Finset.notMem_empty e.1 (hE0 ▸ e.2))⟩
  · let g₀ : E → ℕ := fun e ↦ if e ∈ H.edges then g e else 0
    have hg₀_supp : ∀ e ∉ H.edges, g₀ e = 0 :=
      fun _ he ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (he h)
    have hg₀_le : ∀ S ⊆ H.edges, ∑ e ∈ S, g₀ e ≤ leviExcess H S := fun S hS ↦ by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · simp
      · rw [Finset.sum_congr rfl fun e he ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hS he))]
        exact hg_le S hS hSne
    obtain ⟨f, hf_supp, hf_ge, hf_sum, hf_le⟩ :=
      exists_sum_eq_leviExcess_ge hne (leviExcess H H.edges - ∑ e ∈ H.edges, g₀ e)
        hg₀_supp hg₀_le rfl
    rw [leviExcess_edges_of_connected hconn hne] at hf_sum
    have hf_ht : H.IsHypertree f :=
      isHypertree_of_sum_eq_and_le_leviExcess hconn hne hf_supp hf_sum
        (fun S hS _ ↦ hf_le S hS)
    have hV : H.verts.Nonempty := verts_nonempty_of_leviGraph_connected hconn hne
    rcases (isHypertree_iff_exists_spanningTree_degree hV f).mp hf_ht with ⟨_, T, hT, hT_deg⟩
    rcases H.isSpanningTreeOfLevi_iff.mp hT with ⟨hT_le, hT_tree⟩
    have hexN : ∀ e : H.edges,
        ∃ N ⊆ T.neighborSet (Sum.inr e), N.ncard = g e.1 + 1 := fun e ↦ by
      have hge_e : g e.1 ≤ f e.1 := by simpa [g₀, e.2] using hf_ge e.1 e.2
      exact Set.exists_subset_card_eq (by rw [hT_deg e]; omega)
    choose N hN_sub hN_card using hexN
    let G' : SimpleGraph (H.verts ⊕ H.edges) :=
      { Adj := fun u w ↦ match u, w with
          | Sum.inl v, Sum.inr e | Sum.inr e, Sum.inl v => Sum.inl v ∈ N e
          | _, _ => False
        symm := ⟨fun u w ↦ by cases u <;> cases w <;> exact id⟩
        loopless := ⟨fun u ↦ by cases u <;> exact id⟩ }
    have hG'_le_T : G' ≤ T := fun u w hadj ↦ by
      cases u <;> cases w
      · exact False.elim hadj
      · exact (hN_sub _ hadj).symm
      · exact hN_sub _ hadj
      · exact False.elim hadj
    refine ⟨G', hG'_le_T.trans hT_le, hT_tree.isAcyclic.anti hG'_le_T, fun e ↦ ?_⟩
    have hset_eq : G'.neighborSet (Sum.inr e) = N e := by
      ext z; cases z with
      | inl _ => exact Iff.rfl
      | inr e' => exact ⟨False.elim, fun hz ↦
          False.elim (H.not_leviGraph_adj_inr_inr e e' (hT_le (hN_sub e hz)))⟩
    rw [hset_eq, hN_card e]

private lemma ncard_edgeSet_of_le_leviGraph {H : MultiHypergraph V E}
    {G' : SimpleGraph (H.verts ⊕ H.edges)} (hG' : G' ≤ H.leviGraph) :
    G'.edgeSet.ncard = ∑ e ∈ H.edges.attach, (G'.neighborSet (Sum.inr e)).ncard := by
  let φ : (e : H.edges) × G'.neighborSet (Sum.inr e) → G'.edgeSet :=
    fun ⟨e, z⟩ ↦ ⟨s(Sum.inr e, z.1), z.2⟩
  have hφ : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨e₁, ⟨z₁, hz₁⟩⟩ ⟨e₂, ⟨z₂, hz₂⟩⟩ heq
      have hs := Sym2.eq_iff.mp (Subtype.mk.inj heq)
      cases z₁ with
      | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hz₁))
      | inl v₁ => cases z₂ with
        | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hz₂))
        | inl v₂ => rcases hs with ⟨h1, h2⟩ | ⟨h1, _⟩ <;> [(cases h1; cases h2; rfl); cases h1]
    · rintro ⟨m, hm⟩
      induction m using Sym2.ind with
      | _ a b =>
        have hab : G'.Adj a b := hm
        cases a with
        | inl v => cases b with
          | inl _ => exact False.elim (H.not_leviGraph_adj_inl_inl _ _ (hG' hab))
          | inr e => exact ⟨⟨e, ⟨Sum.inl v, hab.symm⟩⟩, Subtype.ext Sym2.eq_swap⟩
        | inr e => cases b with
          | inl v => exact ⟨⟨e, ⟨Sum.inl v, hab⟩⟩, rfl⟩
          | inr _ => exact False.elim (H.not_leviGraph_adj_inr_inr _ _ (hG' hab))
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective φ hφ).symm, Nat.card_sigma]
  simp_rw [Nat.card_coe_set_eq]; rfl

/-- When `H.verts` is nonempty, any acyclic subgraph `G' ≤ H.leviGraph` with hyperedge degrees
`(G'.neighborSet (Sum.inr e)).ncard = g e.1 + 1` and `∑_{e ∈ H.edges} g(e) = |V| - 1` is a
spanning tree of `H.leviGraph`. -/
theorem isSpanningTreeOfLevi_of_isAcyclic_of_sum_eq {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) {G' : SimpleGraph (H.verts ⊕ H.edges)} {g : E → ℕ}
    (hG'_le : G' ≤ H.leviGraph) (hG'_acyc : G'.IsAcyclic)
    (hdeg : ∀ e : H.edges, (G'.neighborSet (Sum.inr e)).ncard = g e.1 + 1)
    (hsum : ∑ e ∈ H.edges, g e = #H.verts - 1) :
    H.IsSpanningTreeOfLevi G' := by
  rw [H.isSpanningTreeOfLevi_iff,
    SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
  refine ⟨hG'_le, hG'_acyc, ?_⟩
  have hsum_deg : ∑ e ∈ H.edges.attach, (G'.neighborSet (Sum.inr e)).ncard =
      (∑ e ∈ H.edges, g e) + #H.edges :=
    (Finset.sum_congr rfl fun e _ ↦ hdeg e).trans <| by
      rw [Finset.sum_add_distrib, Finset.sum_attach H.edges g, Finset.sum_const,
        Finset.card_attach, smul_eq_mul, mul_one]
  rw [ncard_edgeSet_of_le_leviGraph hG'_le, hsum_deg, Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]
  have hpos : 1 ≤ #H.verts := Finset.card_pos.mpr hV
  omega

/-- **Subset-sum hypertree domination criterion.** In a connected hypergraph `H` with nonempty
hyperedges, if `g : E → ℕ` vanishes outside `H.edges`, satisfies `∑_{e ∈ H.edges} g(e) = |V| - 1`,
and on every nonempty subset `E' ⊆ H.edges` is majorized in sum by some spanning hypertree `f`
(`∑_{e ∈ E'} g(e) ≤ ∑_{e ∈ E'} f(e)`), then `g` is itself a spanning hypertree of `H`. -/
theorem isHypertree_of_forall_exists_hypertree_sum_le {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {g : E → ℕ}
    (hg_supp : ∀ e ∉ H.edges, g e = 0) (hg_sum : ∑ e ∈ H.edges, g e = #H.verts - 1)
    (hg_dom : ∀ E' ⊆ H.edges, E'.Nonempty →
      ∃ f, H.IsHypertree f ∧ ∑ e ∈ E', g e ≤ ∑ e ∈ E', f e) :
    H.IsHypertree g :=
  isHypertree_of_sum_eq_and_le_leviExcess hconn hne hg_supp hg_sum fun E' hE' hE'_ne ↦ by
    obtain ⟨f, hf, hle⟩ := hg_dom E' hE' hE'_ne
    exact hle.trans (IsHypertree.sum_le_leviExcess hne hf hE')

end CycleFreeAndSufficiency

/-! ### 5. Tight hyperedge subsets and intersection-union closure -/

section Tightness
variable {V E : Type*}

/-- A hyperedge subset `E' : Finset E` is *tight at `f`* in `H` if `∑_{e ∈ E'} f(e) = μ(E')`. -/
def IsTightAt (H : MultiHypergraph V E) (f : E → ℕ) (E' : Finset E) : Prop :=
  ∑ e ∈ E', f e = leviExcess H E'

/-- Definitional unfolding of `IsTightAt H f E'`. -/
lemma isTightAt_def (H : MultiHypergraph V E) (f : E → ℕ) (E' : Finset E) :
    IsTightAt H f E' ↔ ∑ e ∈ E', f e = leviExcess H E' := Iff.rfl

/-- Characterization of tightness `IsTightAt H f E'` as `∑_{e ∈ E'} f(e) = leviExcess H E'`. -/
-- Kept off `@[simp]` so `isTightAt_empty` stays in `simpNF`.
@[grind =]
lemma isTightAt_iff {H : MultiHypergraph V E} {f : E → ℕ} {E' : Finset E} :
    IsTightAt H f E' ↔ ∑ e ∈ E', f e = leviExcess H E' := Iff.rfl

/-- The empty hyperedge set is tight at every profile `f`. -/
@[simp, grind .]
lemma isTightAt_empty (H : MultiHypergraph V E) (f : E → ℕ) : IsTightAt H f ∅ := by
  simp [isTightAt_def]

/-- Tightness of `E'` depends only on the subset sum `∑_{e ∈ E'} f(e)`. -/
theorem IsTightAt.of_sum_eq {H : MultiHypergraph V E} {f g : E → ℕ} {E' : Finset E}
    (ht : IsTightAt H f E') (hsum : ∑ e ∈ E', f e = ∑ e ∈ E', g e) :
    IsTightAt H g E' := by
  rw [isTightAt_def] at ht ⊢; exact hsum.symm.trans ht

/-- In a connected hypergraph `H` with nonempty hyperedges, the full edge set `H.edges` is tight
at every spanning hypertree `f`. -/
theorem IsHypertree.isTightAt_edges {H : MultiHypergraph V E}
    (hconn : H.leviGraph.Connected) (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty)
    {f : E → ℕ} (hf : H.IsHypertree f) :
    IsTightAt H f H.edges := by
  rw [isTightAt_def, IsHypertree.sum_edges_eq_card_verts_sub_one
    (verts_nonempty_of_leviGraph_connected hconn hne) hf,
    leviExcess_edges_of_connected hconn hne]

end Tightness

section TightnessLattice
variable {V E : Type*} [DecidableEq E]

/-- **Uncrossing of tight hyperedge subsets.** When every active hyperedge of `H` is nonempty and
`f` is a spanning hypertree of `H`, if `A ⊆ H.edges` and `B ⊆ H.edges` are both tight at `f`,
then `A ∩ B` and `A ∪ B` are both tight at `f`. -/
theorem IsTightAt.inter_and_union {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {A B : Finset E} (hA : A ⊆ H.edges) (hB : B ⊆ H.edges)
    (htA : IsTightAt H f A) (htB : IsTightAt H f B) :
    IsTightAt H f (A ∩ B) ∧ IsTightAt H f (A ∪ B) := by
  rw [isTightAt_def] at htA htB
  rw [isTightAt_def, isTightAt_def]
  have hle_inter :=
    IsHypertree.sum_le_leviExcess hne hf (E' := A ∩ B) (Finset.inter_subset_left.trans hA)
  have hle_union := IsHypertree.sum_le_leviExcess hne hf (Finset.union_subset hA hB)
  have hsum := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hsub := leviExcess_inter_add_union_le hne A B
  omega

/-- Tight hyperedge subsets `A, B ⊆ H.edges` at a spanning hypertree `f` are closed under
intersection. -/
theorem IsTightAt.inter {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {A B : Finset E} (hA : A ⊆ H.edges) (hB : B ⊆ H.edges)
    (htA : IsTightAt H f A) (htB : IsTightAt H f B) :
    IsTightAt H f (A ∩ B) :=
  (htA.inter_and_union hne hf hA hB htB).1

/-- Tight hyperedge subsets `A, B ⊆ H.edges` at a spanning hypertree `f` are closed under union.
-/
theorem IsTightAt.union {H : MultiHypergraph V E}
    (hne : ∀ e ∈ H.edges, (H.inc e).Nonempty) {f : E → ℕ} (hf : H.IsHypertree f)
    {A B : Finset E} (hA : A ⊆ H.edges) (hB : B ⊆ H.edges)
    (htA : IsTightAt H f A) (htB : IsTightAt H f B) :
    IsTightAt H f (A ∪ B) :=
  (htA.inter_and_union hne hf hA hB htB).2

end TightnessLattice

end Papers.arxiv_2201_12496
