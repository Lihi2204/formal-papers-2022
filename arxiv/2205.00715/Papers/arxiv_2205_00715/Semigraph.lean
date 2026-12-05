module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pralhad M. Shinde, "Adjacency Spectra of
   Semigraphs", arXiv:2205.00715, https://arxiv.org/abs/2205.00715. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00715.SemigraphEdge

/-!
# Semigraph Combinatorics, Vertex/Edge Classifications, Connectedness, and Isomorphisms

This module formalizes the `Semigraph` structure, adjacency, consecutive adjacency, the graph
skeleton `G.skeleton`, the four-way vertex and edge partitions, partial edges and partial half
edges, edge counts, ordinary simple graphs (`IsGraph`), connectedness (`Connected`), and
semigraph isomorphisms (`Semigraph.Iso`) from Pralhad M. Shinde, *Adjacency Spectra of Semigraphs*
(`arXiv:2205.00715`).

## Main declarations

- `Papers.arxiv_2205_00715.Semigraph`: semigraph structure with pairwise subsingleton edge
  intersections.
- `Papers.arxiv_2205_00715.Semigraph.skeleton`: underlying simple graph of consecutive
  adjacencies.
- `Papers.arxiv_2205_00715.Semigraph.IsPureEndVertex`,
  `Papers.arxiv_2205_00715.Semigraph.IsPureMiddleVertex`,
  `Papers.arxiv_2205_00715.Semigraph.IsMiddleEndVertex`,
  `Papers.arxiv_2205_00715.Semigraph.IsIsolatedVertex`: four-way partition of vertices.
- `Papers.arxiv_2205_00715.Semigraph.IsFullEdge`,
  `Papers.arxiv_2205_00715.Semigraph.IsQuarterEdge`,
  `Papers.arxiv_2205_00715.Semigraph.IsHalfEdgeOne`,
  `Papers.arxiv_2205_00715.Semigraph.IsHalfEdgeTwo`: four-way partition of edges
  (`edgeCount_eq_add`).
- `Papers.arxiv_2205_00715.Semigraph.Connected`, `Papers.arxiv_2205_00715.Semigraph.Iso`.

## Source correspondence

- `\label{def:1}` and Preliminaries (pp. 2–3, lines 71–100): `Semigraph`, `Semigraph.Adj`,
  `Semigraph.ConsecAdj`, `Semigraph.IsPureEndVertex`, `Semigraph.IsPureMiddleVertex`,
  `Semigraph.IsMiddleEndVertex`, `Semigraph.IsIsolatedVertex`, `Semigraph.IsFullEdge`,
  `Semigraph.IsQuarterEdge`, `Semigraph.IsHalfEdge`, `Semigraph.IsHalfEdgeOne`,
  `Semigraph.IsHalfEdgeTwo`, `Semigraph.IsPartialHalfEdgeOf`, `Semigraph.IsPartialEdgeOf`.
- `\label{def:2}` and Notation 0.4 (p. 3, lines 131–144): `Semigraph.Connected`,
  `Semigraph.edgeCount`, `Semigraph.fullEdgeCount`, `Semigraph.quarterEdgeCount`,
  `Semigraph.halfEdgeOneCount`, `Semigraph.halfEdgeTwoCount`, `Semigraph.IsGraph`.
- `\label{def:3}` (pp. 3–4, lines 148–215): `Semigraph.skeleton`,
  `Semigraph.skeleton_eq_iSup`, `Semigraph.Iso.skeletonIso`.

## Formalization Notes

None in the definitions covered by this module. Note that in `\label{def:2}` (line 132),
connectedness is written for `u, v ∈ E` (meaning vertices `u, v ∈ V` belonging to edges when
`|V| ≥ 2`); we formalize `Semigraph.Connected` for all pairs of vertices `u, v : V` on nonempty
`V`, which rules out isolated vertices and agrees with `G.skeleton.Connected` when `[Nontrivial V]`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2205_00715

/-- A semigraph `G` on vertex type `V`: a set of unoriented duplicate-free vertex tuples of
length `≥ 2` such that any two distinct edges share at most one vertex. -/
@[ext]
structure Semigraph (V : Type*) where
  /-- The set of unoriented duplicate-free edges of the semigraph. -/
  edges : Set (SemigraphEdge V)
  inter_subsingleton :
    ∀ ⦃e₁⦄, e₁ ∈ edges → ∀ ⦃e₂⦄, e₂ ∈ edges → e₁ ≠ e₂ →
      Set.Subsingleton {v : V | v ∈ e₁ ∧ v ∈ e₂}

namespace Semigraph

variable {V W : Type*}

/-- Any two distinct vertices belonging to two edges of `G` force those edges to be equal. -/
theorem eq_of_mem_edges_of_mem_of_mem (G : Semigraph V) {e₁ e₂ : SemigraphEdge V}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges) {u v : V} (huv : u ≠ v)
    (hu₁ : u ∈ e₁) (hv₁ : v ∈ e₁) (hu₂ : u ∈ e₂) (hv₂ : v ∈ e₂) :
    e₁ = e₂ := by
  by_contra hne
  exact huv (G.inter_subsingleton he₁ he₂ hne ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩)

/-- Two vertices `u, v` are adjacent in `G` if `u ≠ v` and they belong to a common edge. -/
def Adj (G : Semigraph V) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e

theorem Adj_def (G : Semigraph V) (u v : V) :
    G.Adj u v = (u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e) := by
  rfl

@[simp, grind =]
theorem adj_iff {G : Semigraph V} {u v : V} :
    G.Adj u v ↔ u ≠ v ∧ ∃ e ∈ G.edges, u ∈ e ∧ v ∈ e := by
  rfl

theorem Adj.symm {G : Semigraph V} {u v : V} (h : G.Adj u v) : G.Adj v u :=
  ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩

theorem Adj.ne {G : Semigraph V} {u v : V} (h : G.Adj u v) : u ≠ v :=
  h.1

theorem not_adj_self (G : Semigraph V) (v : V) : ¬ G.Adj v v :=
  fun h ↦ h.1 rfl

/-- Adjacent vertices `u, v` belong to a unique edge of `G`. -/
theorem existsUnique_edge_of_adj {G : Semigraph V} {u v : V} (h : G.Adj u v) :
    ∃! e, e ∈ G.edges ∧ u ∈ e ∧ v ∈ e := by
  obtain ⟨huv, e, he, hu, hv⟩ := h
  exact ⟨e, ⟨he, hu, hv⟩, fun e' ⟨he', hu', hv'⟩ ↦
    G.eq_of_mem_edges_of_mem_of_mem he' he huv hu' hv' hu hv⟩

/-- Two vertices `u, v` are consecutively adjacent in `G` if `e.dist u v = 1` for some `e`. -/
def ConsecAdj (G : Semigraph V) (u v : V) : Prop :=
  ∃ e ∈ G.edges, e.dist u v = 1

theorem ConsecAdj_def (G : Semigraph V) (u v : V) :
    G.ConsecAdj u v = (∃ e ∈ G.edges, e.dist u v = 1) := by
  rfl

@[simp, grind =]
theorem consecAdj_iff {G : Semigraph V} {u v : V} :
    G.ConsecAdj u v ↔ ∃ e ∈ G.edges, e.dist u v = 1 := by
  rfl

theorem ConsecAdj.symm {G : Semigraph V} {u v : V} (h : G.ConsecAdj u v) : G.ConsecAdj v u := by
  obtain ⟨e, he, hd⟩ := h
  exact ⟨e, he, by rwa [SemigraphEdge.dist_comm]⟩

theorem ConsecAdj.ne {G : Semigraph V} {u v : V} (h : G.ConsecAdj u v) : u ≠ v := by
  obtain ⟨e, _, hd⟩ := h
  exact SemigraphEdge.ne_of_dist_pos (by rw [hd]; exact Nat.one_pos)

theorem ConsecAdj.adj {G : Semigraph V} {u v : V} (h : G.ConsecAdj u v) : G.Adj u v := by
  obtain ⟨e, he, hd⟩ := h
  have hpos : 0 < e.dist u v := by rw [hd]; exact Nat.one_pos
  exact ⟨SemigraphEdge.ne_of_dist_pos hpos, e, he,
    SemigraphEdge.mem_left_of_dist_pos hpos, SemigraphEdge.mem_right_of_dist_pos hpos⟩

/-- Consecutively adjacent vertices determine a unique edge of `G`. -/
theorem existsUnique_edge_of_consecAdj {G : Semigraph V} {u v : V} (h : G.ConsecAdj u v) :
    ∃! e, e ∈ G.edges ∧ e.dist u v = 1 := by
  obtain ⟨e, he, hd⟩ := h
  have hpos : 0 < e.dist u v := by rw [hd]; exact Nat.one_pos
  obtain ⟨hu, hv, huv⟩ := SemigraphEdge.dist_pos_iff.mp hpos
  refine ⟨e, ⟨he, hd⟩, fun e' ⟨he', hd'⟩ ↦ ?_⟩
  have hpos' : 0 < e'.dist u v := by rw [hd']; exact Nat.one_pos
  obtain ⟨hu', hv', _⟩ := SemigraphEdge.dist_pos_iff.mp hpos'
  exact G.eq_of_mem_edges_of_mem_of_mem he' he huv hu' hv' hu hv

/-- Graph skeleton `G^S` of a semigraph `G`: the simple graph on `V` whose edges are the
consecutively adjacent pairs in `G`. -/
def skeleton (G : Semigraph V) : SimpleGraph V where
  Adj := G.ConsecAdj
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.ne rfl⟩

theorem skeleton_def (G : Semigraph V) :
    G.skeleton =
      { Adj := G.ConsecAdj
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ h.ne rfl⟩ } := by
  rfl

@[simp, grind =]
theorem skeleton_adj {G : Semigraph V} {u v : V} :
    G.skeleton.Adj u v ↔ G.ConsecAdj u v := by
  rfl

/-- The skeleton `G.skeleton` equals the supremum `⨆ e ∈ G.edges, e.skeleton`. -/
theorem skeleton_eq_iSup (G : Semigraph V) :
    G.skeleton = ⨆ e ∈ G.edges, e.skeleton := by
  ext u v
  simp only [skeleton_adj, consecAdj_iff, SimpleGraph.iSup_adj, SemigraphEdge.skeleton_adj]
  exact ⟨fun ⟨e, he, hd⟩ ↦ ⟨e, ⟨he, hd⟩⟩, fun ⟨e, he, hd⟩ ↦ ⟨e, he, hd⟩⟩

/-! ### 1. Vertex Types -/

/-- A vertex `v` is a pure end vertex of `G` if it belongs to at least one edge of `G` and is an
end vertex of every edge to which it belongs. -/
def IsPureEndVertex (G : Semigraph V) (v : V) : Prop :=
  (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEndVertex v

theorem IsPureEndVertex_def (G : Semigraph V) (v : V) :
    G.IsPureEndVertex v =
      ((∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEndVertex v) := by
  rfl

@[grind =]
theorem isPureEndVertex_iff {G : Semigraph V} {v : V} :
    G.IsPureEndVertex v ↔ (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsEndVertex v := by
  rfl

/-- A vertex `v` is a pure middle vertex of `G` if it belongs to at least one edge of `G` and is a
middle vertex of every edge to which it belongs. -/
def IsPureMiddleVertex (G : Semigraph V) (v : V) : Prop :=
  (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddleVertex v

theorem IsPureMiddleVertex_def (G : Semigraph V) (v : V) :
    G.IsPureMiddleVertex v =
      ((∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddleVertex v) := by
  rfl

@[grind =]
theorem isPureMiddleVertex_iff {G : Semigraph V} {v : V} :
    G.IsPureMiddleVertex v ↔
      (∃ e ∈ G.edges, v ∈ e) ∧ ∀ e ∈ G.edges, v ∈ e → e.IsMiddleVertex v := by
  rfl

/-- A vertex `v` is a middle-end vertex of `G` if it is a middle vertex of at least one edge of `G`
and an end vertex of at least one edge of `G`. -/
def IsMiddleEndVertex (G : Semigraph V) (v : V) : Prop :=
  (∃ e ∈ G.edges, e.IsMiddleVertex v) ∧ (∃ e ∈ G.edges, e.IsEndVertex v)

theorem IsMiddleEndVertex_def (G : Semigraph V) (v : V) :
    G.IsMiddleEndVertex v =
      ((∃ e ∈ G.edges, e.IsMiddleVertex v) ∧ (∃ e ∈ G.edges, e.IsEndVertex v)) := by
  rfl

@[grind =]
theorem isMiddleEndVertex_iff {G : Semigraph V} {v : V} :
    G.IsMiddleEndVertex v ↔
      (∃ e ∈ G.edges, e.IsMiddleVertex v) ∧ (∃ e ∈ G.edges, e.IsEndVertex v) := by
  rfl

/-- A vertex `v` is isolated in `G` if it belongs to no edge of `G`. -/
def IsIsolatedVertex (G : Semigraph V) (v : V) : Prop :=
  ∀ e ∈ G.edges, v ∉ e

theorem IsIsolatedVertex_def (G : Semigraph V) (v : V) :
    G.IsIsolatedVertex v = ∀ e ∈ G.edges, v ∉ e := by
  rfl

@[grind =]
theorem isIsolatedVertex_iff {G : Semigraph V} {v : V} :
    G.IsIsolatedVertex v ↔ ∀ e ∈ G.edges, v ∉ e := by
  rfl

theorem isPureEndVertex_not_isPureMiddleVertex (G : Semigraph V) (v : V) :
    G.IsPureEndVertex v → ¬ G.IsPureMiddleVertex v := by
  rintro ⟨⟨e, he, hv⟩, hend⟩ ⟨_, hmid⟩
  exact (hend e he hv).not_isMiddleVertex (hmid e he hv)

theorem isPureEndVertex_not_isMiddleEndVertex (G : Semigraph V) (v : V) :
    G.IsPureEndVertex v → ¬ G.IsMiddleEndVertex v := by
  rintro ⟨_, hend⟩ ⟨⟨e, he, hmid⟩, _⟩
  exact hmid.not_isEndVertex (hend e he hmid.mem)

theorem isPureEndVertex_not_isIsolatedVertex (G : Semigraph V) (v : V) :
    G.IsPureEndVertex v → ¬ G.IsIsolatedVertex v := by
  rintro ⟨⟨e, he, hv⟩, _⟩ hiso
  exact hiso e he hv

theorem isPureMiddleVertex_not_isMiddleEndVertex (G : Semigraph V) (v : V) :
    G.IsPureMiddleVertex v → ¬ G.IsMiddleEndVertex v := by
  rintro ⟨_, hmid⟩ ⟨_, ⟨e, he, hend⟩⟩
  exact hend.not_isMiddleVertex (hmid e he hend.mem)

theorem isPureMiddleVertex_not_isIsolatedVertex (G : Semigraph V) (v : V) :
    G.IsPureMiddleVertex v → ¬ G.IsIsolatedVertex v := by
  rintro ⟨⟨e, he, hv⟩, _⟩ hiso
  exact hiso e he hv

theorem isMiddleEndVertex_not_isIsolatedVertex (G : Semigraph V) (v : V) :
    G.IsMiddleEndVertex v → ¬ G.IsIsolatedVertex v := by
  rintro ⟨⟨e, he, hmid⟩, _⟩ hiso
  exact hiso e he hmid.mem

theorem vertex_classification (G : Semigraph V) (v : V) :
    G.IsPureEndVertex v ∨ G.IsPureMiddleVertex v ∨ G.IsMiddleEndVertex v ∨
      G.IsIsolatedVertex v := by
  by_cases hex : ∃ e ∈ G.edges, v ∈ e
  · by_cases hallEnd : ∀ e ∈ G.edges, v ∈ e → e.IsEndVertex v
    · exact Or.inl ⟨hex, hallEnd⟩
    · push Not at hallEnd
      obtain ⟨e₁, he₁, hv₁, hnotEnd⟩ := hallEnd
      by_cases hexEnd : ∃ e ∈ G.edges, e.IsEndVertex v
      · exact Or.inr (Or.inr (Or.inl ⟨⟨e₁, he₁,
          SemigraphEdge.isMiddleVertex_iff.mpr ⟨hv₁, hnotEnd⟩⟩, hexEnd⟩))
      · exact Or.inr (Or.inl ⟨hex, fun e he hv ↦
          SemigraphEdge.isMiddleVertex_iff.mpr ⟨hv, fun hend ↦ hexEnd ⟨e, he, hend⟩⟩⟩)
  · exact Or.inr (Or.inr (Or.inr fun e he hv ↦ hex ⟨e, he, hv⟩))

theorem isPureEndVertex_iff_not_isMiddleEndVertex_of_isEndVertex {G : Semigraph V}
    {e : SemigraphEdge V} (he : e ∈ G.edges) {v : V} (hv : e.IsEndVertex v) :
    G.IsPureEndVertex v ↔ ¬ G.IsMiddleEndVertex v := by
  refine ⟨G.isPureEndVertex_not_isMiddleEndVertex v, fun hnot ↦ ⟨⟨e, he, hv.mem⟩, ?_⟩⟩
  intro e' he' hv'
  by_contra hnotEnd
  exact hnot ⟨⟨e', he', SemigraphEdge.isMiddleVertex_iff.mpr ⟨hv', hnotEnd⟩⟩, ⟨e, he, hv⟩⟩

theorem isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex {G : Semigraph V}
    {e : SemigraphEdge V} (he : e ∈ G.edges) {v : V} (hv : e.IsEndVertex v) :
    G.IsPureEndVertex v ∨ G.IsMiddleEndVertex v := by
  by_cases hm : G.IsMiddleEndVertex v
  · exact Or.inr hm
  · exact Or.inl ((G.isPureEndVertex_iff_not_isMiddleEndVertex_of_isEndVertex he hv).mpr hm)

/-! ### 2. Edge Types and Partial Edges -/

/-- An edge `e ∈ G.edges` is a full edge if both end vertices are pure end vertices of `G`. -/
def IsFullEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ ∀ v, e.IsEndVertex v → G.IsPureEndVertex v

theorem IsFullEdge_def (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsFullEdge e = (e ∈ G.edges ∧ ∀ v, e.IsEndVertex v → G.IsPureEndVertex v) := by
  rfl

@[grind =]
theorem isFullEdge_iff {G : Semigraph V} {e : SemigraphEdge V} :
    G.IsFullEdge e ↔ e ∈ G.edges ∧ ∀ v, e.IsEndVertex v → G.IsPureEndVertex v := by
  rfl

/-- An edge `e ∈ G.edges` is a quarter edge if `e.length = 2` and both end vertices are
middle-end vertices of `G`. -/
def IsQuarterEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ e.length = 2 ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v

theorem IsQuarterEdge_def (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsQuarterEdge e =
      (e ∈ G.edges ∧ e.length = 2 ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v) := by
  rfl

@[grind =]
theorem isQuarterEdge_iff {G : Semigraph V} {e : SemigraphEdge V} :
    G.IsQuarterEdge e ↔
      e ∈ G.edges ∧ e.length = 2 ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v := by
  rfl

/-- An edge `e ∈ G.edges` is a half edge if it has length `≥ 3` with at least one middle-end end
vertex, or length `2` with one middle-end and one pure-end vertex. -/
def IsHalfEdge (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧
    ((3 ≤ e.length ∧ ∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∨
      (e.length = 2 ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
        (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w)))

theorem IsHalfEdge_def (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdge e =
      (e ∈ G.edges ∧
        ((3 ≤ e.length ∧ ∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∨
          (e.length = 2 ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
            (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w)))) := by
  rfl

@[grind =]
theorem isHalfEdge_iff {G : Semigraph V} {e : SemigraphEdge V} :
    G.IsHalfEdge e ↔
      e ∈ G.edges ∧
        ((3 ≤ e.length ∧ ∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∨
          (e.length = 2 ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
            (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w))) := by
  rfl

/-- Half edges with one partial half edge (`m₃` count). -/
def IsHalfEdgeOne (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
    (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w)

theorem IsHalfEdgeOne_def (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdgeOne e =
      (e ∈ G.edges ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
        (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w)) := by
  rfl

@[grind =]
theorem isHalfEdgeOne_iff {G : Semigraph V} {e : SemigraphEdge V} :
    G.IsHalfEdgeOne e ↔
      e ∈ G.edges ∧ (∃ v, e.IsEndVertex v ∧ G.IsMiddleEndVertex v) ∧
        (∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w) := by
  rfl

/-- Half edges with two partial half edges (`m₄` count): length `≥ 3` and both end vertices are
middle-end vertices of `G`. -/
def IsHalfEdgeTwo (G : Semigraph V) (e : SemigraphEdge V) : Prop :=
  e ∈ G.edges ∧ 3 ≤ e.length ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v

theorem IsHalfEdgeTwo_def (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdgeTwo e =
      (e ∈ G.edges ∧ 3 ≤ e.length ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v) := by
  rfl

@[grind =]
theorem isHalfEdgeTwo_iff {G : Semigraph V} {e : SemigraphEdge V} :
    G.IsHalfEdgeTwo e ↔
      e ∈ G.edges ∧ 3 ≤ e.length ∧ ∀ v, e.IsEndVertex v → G.IsMiddleEndVertex v := by
  rfl

theorem isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdge e ↔ G.IsHalfEdgeOne e ∨ G.IsHalfEdgeTwo e := by
  constructor
  · rintro ⟨he, ⟨h3, ⟨v, hv_end, hv_mid⟩⟩ | ⟨_, hv, hw⟩⟩
    · by_cases hw : ∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w
      · exact Or.inl ⟨he, ⟨v, hv_end, hv_mid⟩, hw⟩
      · refine Or.inr ⟨he, h3, fun w hw_end ↦ ?_⟩
        exact (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hw_end).resolve_left
          (fun hp ↦ hw ⟨w, hw_end, hp⟩)
    · exact Or.inl ⟨he, hv, hw⟩
  · rintro (⟨he, hv, hw⟩ | ⟨he, h3, hall⟩)
    · have h2 := e.two_le_length
      rcases lt_or_ge e.length 3 with hlt | h3
      · exact ⟨he, Or.inr ⟨by omega, hv, hw⟩⟩
      · exact ⟨he, Or.inl ⟨h3, hv⟩⟩
    · obtain ⟨u, _, _, hiff⟩ := e.exists_two_endVertices
      have hu : e.IsEndVertex u := (hiff u).mpr (Or.inl rfl)
      exact ⟨he, Or.inl ⟨h3, u, hu, hall u hu⟩⟩

theorem isFullEdge_not_isQuarterEdge (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsFullEdge e → ¬ G.IsQuarterEdge e := by
  rintro ⟨_, hfull⟩ ⟨_, _, hq⟩
  obtain ⟨u, _, _, hiff⟩ := e.exists_two_endVertices
  have hu : e.IsEndVertex u := (hiff u).mpr (Or.inl rfl)
  exact G.isPureEndVertex_not_isMiddleEndVertex u (hfull u hu) (hq u hu)

theorem isFullEdge_not_isHalfEdge (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsFullEdge e → ¬ G.IsHalfEdge e := by
  rintro ⟨_, hfull⟩ hh
  rw [isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo] at hh
  rcases hh with ⟨_, ⟨v, hv_end, hv_mid⟩, _⟩ | ⟨_, _, hall⟩
  · exact G.isPureEndVertex_not_isMiddleEndVertex v (hfull v hv_end) hv_mid
  · obtain ⟨u, _, _, hiff⟩ := e.exists_two_endVertices
    have hu : e.IsEndVertex u := (hiff u).mpr (Or.inl rfl)
    exact G.isPureEndVertex_not_isMiddleEndVertex u (hfull u hu) (hall u hu)

theorem isQuarterEdge_not_isHalfEdge (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsQuarterEdge e → ¬ G.IsHalfEdge e := by
  rintro ⟨_, hl2, hq⟩ hh
  rw [isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo] at hh
  rcases hh with ⟨_, _, ⟨w, hw_end, hw_pure⟩⟩ | ⟨_, h3, _⟩
  · exact G.isPureEndVertex_not_isMiddleEndVertex w hw_pure (hq w hw_end)
  · omega

theorem isHalfEdgeOne_not_isHalfEdgeTwo (G : Semigraph V) (e : SemigraphEdge V) :
    G.IsHalfEdgeOne e → ¬ G.IsHalfEdgeTwo e := by
  rintro ⟨_, _, ⟨w, hw_end, hw_pure⟩⟩ ⟨_, _, hall⟩
  exact G.isPureEndVertex_not_isMiddleEndVertex w hw_pure (hall w hw_end)

theorem edge_classification {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges) :
    G.IsFullEdge e ∨ G.IsQuarterEdge e ∨ G.IsHalfEdgeOne e ∨ G.IsHalfEdgeTwo e := by
  by_cases hallPure : ∀ v, e.IsEndVertex v → G.IsPureEndVertex v
  · exact Or.inl ⟨he, hallPure⟩
  · push Not at hallPure
    obtain ⟨v, hv_end, hv_notPure⟩ := hallPure
    have hv_mid : G.IsMiddleEndVertex v :=
      (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hv_end).resolve_left hv_notPure
    by_cases hexPure : ∃ w, e.IsEndVertex w ∧ G.IsPureEndVertex w
    · exact Or.inr (Or.inr (Or.inl ⟨he, ⟨v, hv_end, hv_mid⟩, hexPure⟩))
    · have hallMid : ∀ w, e.IsEndVertex w → G.IsMiddleEndVertex w := fun w hw_end ↦
        (G.isPureEndVertex_or_isMiddleEndVertex_of_isEndVertex he hw_end).resolve_left
          (fun hp ↦ hexPure ⟨w, hw_end, hp⟩)
      have h2 := e.two_le_length
      rcases lt_or_ge e.length 3 with hlt | h3
      · exact Or.inr (Or.inl ⟨he, by omega, hallMid⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨he, h3, hallMid⟩))

theorem edge_classification_three {G : Semigraph V} {e : SemigraphEdge V} (he : e ∈ G.edges) :
    G.IsFullEdge e ∨ G.IsQuarterEdge e ∨ G.IsHalfEdge e := by
  rcases G.edge_classification he with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h3)))
  · exact Or.inr (Or.inr ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h4)))

theorem isFullEdge_of_not_isQuarterEdge_of_not_isHalfEdge {G : Semigraph V}
    {e : SemigraphEdge V} (he : e ∈ G.edges) (hnq : ¬ G.IsQuarterEdge e)
    (hnh : ¬ G.IsHalfEdge e) : G.IsFullEdge e := by
  rcases G.edge_classification_three he with hf | hq | hh
  · exact hf
  · exact False.elim (hnq hq)
  · exact False.elim (hnh hh)

/-- `(u, v)` is a partial half edge of `e` in `G` if `e` is a half edge, `e.dist u v = 1`, and
at least one of `u, v` is an end vertex of `e` that is a middle-end vertex of `G`. -/
def IsPartialHalfEdgeOf (G : Semigraph V) (e : SemigraphEdge V) (u v : V) : Prop :=
  G.IsHalfEdge e ∧ e.dist u v = 1 ∧
    ((e.IsEndVertex u ∧ G.IsMiddleEndVertex u) ∨ (e.IsEndVertex v ∧ G.IsMiddleEndVertex v))

theorem IsPartialHalfEdgeOf_def (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    G.IsPartialHalfEdgeOf e u v =
      (G.IsHalfEdge e ∧ e.dist u v = 1 ∧
        ((e.IsEndVertex u ∧ G.IsMiddleEndVertex u) ∨
          (e.IsEndVertex v ∧ G.IsMiddleEndVertex v))) := by
  rfl

@[grind =]
theorem isPartialHalfEdgeOf_iff {G : Semigraph V} {e : SemigraphEdge V} {u v : V} :
    G.IsPartialHalfEdgeOf e u v ↔
      G.IsHalfEdge e ∧ e.dist u v = 1 ∧
        ((e.IsEndVertex u ∧ G.IsMiddleEndVertex u) ∨
          (e.IsEndVertex v ∧ G.IsMiddleEndVertex v)) := by
  rfl

theorem IsPartialHalfEdgeOf.symm {G : Semigraph V} {e : SemigraphEdge V} {u v : V}
    (h : G.IsPartialHalfEdgeOf e u v) : G.IsPartialHalfEdgeOf e v u :=
  ⟨h.1, by rw [SemigraphEdge.dist_comm]; exact h.2.1, h.2.2.symm⟩

/-- Two vertices `u, v` form a partial half edge in `G`. -/
def IsPartialHalfEdge (G : Semigraph V) (u v : V) : Prop :=
  ∃ e, G.IsPartialHalfEdgeOf e u v

theorem IsPartialHalfEdge_def (G : Semigraph V) (u v : V) :
    G.IsPartialHalfEdge u v = ∃ e, G.IsPartialHalfEdgeOf e u v := by
  rfl

@[simp, grind =]
theorem isPartialHalfEdge_iff {G : Semigraph V} {u v : V} :
    G.IsPartialHalfEdge u v ↔ ∃ e, G.IsPartialHalfEdgeOf e u v := by
  rfl

theorem IsPartialHalfEdge.symm {G : Semigraph V} {u v : V} (h : G.IsPartialHalfEdge u v) :
    G.IsPartialHalfEdge v u :=
  let ⟨e, he⟩ := h
  ⟨e, he.symm⟩

theorem IsPartialHalfEdge.consecAdj {G : Semigraph V} {u v : V} (h : G.IsPartialHalfEdge u v) :
    G.ConsecAdj u v :=
  let ⟨e, ⟨he, hd, _⟩⟩ := h
  ⟨e, he.1, hd⟩

/-- `(u, v)` is a partial edge of `e` in `G`. -/
def IsPartialEdgeOf (G : Semigraph V) (e : SemigraphEdge V) (u v : V) : Prop :=
  e ∈ G.edges ∧ ¬ G.IsQuarterEdge e ∧ e.dist u v = 1 ∧ ¬ G.IsPartialHalfEdgeOf e u v

theorem IsPartialEdgeOf_def (G : Semigraph V) (e : SemigraphEdge V) (u v : V) :
    G.IsPartialEdgeOf e u v =
      (e ∈ G.edges ∧ ¬ G.IsQuarterEdge e ∧ e.dist u v = 1 ∧ ¬ G.IsPartialHalfEdgeOf e u v) := by
  rfl

@[grind =]
theorem isPartialEdgeOf_iff {G : Semigraph V} {e : SemigraphEdge V} {u v : V} :
    G.IsPartialEdgeOf e u v ↔
      e ∈ G.edges ∧ ¬ G.IsQuarterEdge e ∧ e.dist u v = 1 ∧ ¬ G.IsPartialHalfEdgeOf e u v := by
  rfl

theorem IsPartialEdgeOf.symm {G : Semigraph V} {e : SemigraphEdge V} {u v : V}
    (h : G.IsPartialEdgeOf e u v) : G.IsPartialEdgeOf e v u :=
  ⟨h.1, h.2.1, by rw [SemigraphEdge.dist_comm]; exact h.2.2.1, fun hp ↦ h.2.2.2 hp.symm⟩

/-- Two vertices `u, v` form a partial edge in `G`. -/
def IsPartialEdge (G : Semigraph V) (u v : V) : Prop :=
  ∃ e, G.IsPartialEdgeOf e u v

theorem IsPartialEdge_def (G : Semigraph V) (u v : V) :
    G.IsPartialEdge u v = ∃ e, G.IsPartialEdgeOf e u v := by
  rfl

@[simp, grind =]
theorem isPartialEdge_iff {G : Semigraph V} {u v : V} :
    G.IsPartialEdge u v ↔ ∃ e, G.IsPartialEdgeOf e u v := by
  rfl

theorem isPartialHalfEdge_of_length_eq_two_of_isHalfEdge {G : Semigraph V}
    {e : SemigraphEdge V} (hh : G.IsHalfEdge e) (hl2 : e.length = 2) {u v : V}
    (hu : e.IsEndVertex u) (hv : e.IsEndVertex v) (huv : u ≠ v) :
    G.IsPartialHalfEdgeOf e u v := by
  have hd : e.dist u v = 1 := by
    simpa [hl2] using SemigraphEdge.dist_endVertices_eq_length_sub_one hu hv huv
  rcases (G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mp hh with
    ⟨_, ⟨w, hw_end, hw_mid⟩, _⟩ | ⟨_, h3, _⟩
  · obtain ⟨a, b, _, hiff⟩ := e.exists_two_endVertices
    have hw_ab := (hiff w).mp hw_end
    have hu_ab := (hiff u).mp hu
    have hv_ab := (hiff v).mp hv
    have hwu_or_v : w = u ∨ w = v := by
      rcases hw_ab with rfl | rfl <;> rcases hu_ab with rfl | rfl <;>
        rcases hv_ab with rfl | rfl <;> tauto
    rcases hwu_or_v with rfl | rfl
    · exact ⟨hh, hd, Or.inl ⟨hu, hw_mid⟩⟩
    · exact ⟨hh, hd, Or.inr ⟨hv, hw_mid⟩⟩
  · omega

theorem ncard_partialHalfEdges_of_isHalfEdgeOne {G : Semigraph V} {e : SemigraphEdge V}
    (h1 : G.IsHalfEdgeOne e) :
    {p : Sym2 V | Sym2.lift ⟨fun u v ↦ G.IsPartialHalfEdgeOf e u v,
      fun _ _ ↦ propext ⟨IsPartialHalfEdgeOf.symm, IsPartialHalfEdgeOf.symm⟩⟩ p}.ncard =
      1 := by
  obtain ⟨f, hf⟩ := e.exists_hasOrder
  have hr2 : 2 ≤ e.length := e.two_le_length
  have hh : G.IsHalfEdge e := (G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h1)
  obtain ⟨he, ⟨v, hv_end, hv_mid⟩, ⟨w, hw_end, hw_pure⟩⟩ := h1
  obtain ⟨iv, rfl⟩ := hf.mem_iff.mp hv_end.mem
  obtain ⟨iw, rfl⟩ := hf.mem_iff.mp hw_end.mem
  rw [hf.isEndVertex_iff] at hv_end hw_end
  have hne : iv ≠ iw := fun heq ↦
    G.isPureEndVertex_not_isMiddleEndVertex (f iv) (heq ▸ hw_pure) hv_mid
  have hset :
      {p : Sym2 V | Sym2.lift ⟨fun u v ↦ G.IsPartialHalfEdgeOf e u v,
        fun _ _ ↦ propext ⟨IsPartialHalfEdgeOf.symm, IsPartialHalfEdgeOf.symm⟩⟩ p} =
        {if iv.1 = 0 then s(f iv, f ⟨1, by omega⟩)
         else s(f ⟨e.length - 2, by omega⟩, f iv)} := by
    ext p
    induction p using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hp
        have hpos : 0 < e.dist x y := by rw [hp.2.1]; exact Nat.one_pos
        obtain ⟨hx, hy, _⟩ := SemigraphEdge.dist_pos_iff.mp hpos
        obtain ⟨ix, rfl⟩ := hf.mem_iff.mp hx
        obtain ⟨iy, rfl⟩ := hf.mem_iff.mp hy
        have hdist1 : Int.natAbs ((ix : ℤ) - (iy : ℤ)) = 1 := by simpa [hf.dist_eq] using hp.2.1
        have hend_eq : ∀ z, e.IsEndVertex z ∧ G.IsMiddleEndVertex z → z = f iv := by
          intro z ⟨hz_end, hz_mid⟩
          obtain ⟨iz, rfl⟩ := hf.mem_iff.mp hz_end.mem
          rw [hf.isEndVertex_iff] at hz_end
          have hiz_ne : iz ≠ iw := fun heq ↦
            G.isPureEndVertex_not_isMiddleEndVertex (f iz) (heq ▸ hw_pure) hz_mid
          have hiz : iz = iv := by ext; omega
          exact congrArg f hiz
        rcases hp.2.2 with hxm | hym
        · have hix : ix = iv := f.injective (hend_eq (f ix) hxm)
          subst hix
          split_ifs with h0
          · have hiy : iy = ⟨1, by omega⟩ := Fin.ext (by change iy.1 = 1; omega)
            rw [hiy]
          · have hiy : iy = ⟨e.length - 2, by omega⟩ := Fin.ext (by
              change iy.1 = e.length - 2
              have hix_last : ix.1 = e.length - 1 := by omega
              omega)
            rw [hiy, Sym2.eq_swap]
        · have hiy : iy = iv := f.injective (hend_eq (f iy) hym)
          subst hiy
          split_ifs with h0
          · have hix : ix = ⟨1, by omega⟩ := Fin.ext (by change ix.1 = 1; omega)
            rw [hix, Sym2.eq_swap]
          · have hix : ix = ⟨e.length - 2, by omega⟩ := Fin.ext (by
              change ix.1 = e.length - 2
              have hiy_last : iy.1 = e.length - 1 := by omega
              omega)
            rw [hix]
      · intro heq
        split_ifs at heq with h0
        · have hm : G.IsPartialHalfEdgeOf e (f iv) (f ⟨1, by omega⟩) := by
            refine ⟨hh, ?_, Or.inl ⟨(hf.isEndVertex_iff iv).mpr (Or.inl h0), hv_mid⟩⟩
            rw [hf.dist_eq]
            change Int.natAbs ((iv.1 : ℤ) - 1) = 1
            omega
          change (Sym2.lift ⟨fun u v ↦ G.IsPartialHalfEdgeOf e u v,
            fun _ _ ↦ propext ⟨IsPartialHalfEdgeOf.symm, IsPartialHalfEdgeOf.symm⟩⟩) s(x, y)
          rw [heq]
          exact hm
        · have hlast : iv.1 = e.length - 1 := by omega
          have hm : G.IsPartialHalfEdgeOf e (f ⟨e.length - 2, by omega⟩) (f iv) := by
            refine ⟨hh, ?_, Or.inr ⟨(hf.isEndVertex_iff iv).mpr (Or.inr hlast), hv_mid⟩⟩
            rw [hf.dist_eq]
            change Int.natAbs (((e.length - 2 : ℕ) : ℤ) - (iv.1 : ℤ)) = 1
            omega
          change (Sym2.lift ⟨fun u v ↦ G.IsPartialHalfEdgeOf e u v,
            fun _ _ ↦ propext ⟨IsPartialHalfEdgeOf.symm, IsPartialHalfEdgeOf.symm⟩⟩) s(x, y)
          rw [heq]
          exact hm
  rw [hset, Set.ncard_singleton]

/-! ### 3. Edge Counts, Ordinary Graphs, Connectedness, and Isomorphisms -/

/-- Finset of all edges of `G` when `V` is finite. -/
noncomputable def edgeFinset (G : Semigraph V) [Fintype V] : Finset (SemigraphEdge V) :=
  let _ := Classical.propDecidable
  G.edges.toFinset

theorem edgeFinset_def (G : Semigraph V) [Fintype V] :
    G.edgeFinset = let _ := Classical.propDecidable; G.edges.toFinset := by
  rfl

@[simp, grind =]
theorem mem_edgeFinset {G : Semigraph V} [Fintype V] {e : SemigraphEdge V} :
    e ∈ G.edgeFinset ↔ e ∈ G.edges := by
  classical
  simp [edgeFinset_def]

/-- Total number `m` of edges of `G`. -/
noncomputable def edgeCount (G : Semigraph V) : ℕ :=
  G.edges.ncard

/-- Number `m₁` of full edges of `G`. -/
noncomputable def fullEdgeCount (G : Semigraph V) : ℕ :=
  {e : SemigraphEdge V | G.IsFullEdge e}.ncard

/-- Number `m₂` of quarter edges of `G`. -/
noncomputable def quarterEdgeCount (G : Semigraph V) : ℕ :=
  {e : SemigraphEdge V | G.IsQuarterEdge e}.ncard

/-- Number `m₃` of half edges with one partial half edge in `G`. -/
noncomputable def halfEdgeOneCount (G : Semigraph V) : ℕ :=
  {e : SemigraphEdge V | G.IsHalfEdgeOne e}.ncard

/-- Number `m₄` of half edges with two partial half edges in `G`. -/
noncomputable def halfEdgeTwoCount (G : Semigraph V) : ℕ :=
  {e : SemigraphEdge V | G.IsHalfEdgeTwo e}.ncard

theorem edgeCount_def (G : Semigraph V) : G.edgeCount = G.edges.ncard := by rfl
theorem fullEdgeCount_def (G : Semigraph V) :
    G.fullEdgeCount = {e : SemigraphEdge V | G.IsFullEdge e}.ncard := by rfl
theorem quarterEdgeCount_def (G : Semigraph V) :
    G.quarterEdgeCount = {e : SemigraphEdge V | G.IsQuarterEdge e}.ncard := by rfl
theorem halfEdgeOneCount_def (G : Semigraph V) :
    G.halfEdgeOneCount = {e : SemigraphEdge V | G.IsHalfEdgeOne e}.ncard := by rfl
theorem halfEdgeTwoCount_def (G : Semigraph V) :
    G.halfEdgeTwoCount = {e : SemigraphEdge V | G.IsHalfEdgeTwo e}.ncard := by rfl

theorem edgeCount_eq_card_edgeFinset (G : Semigraph V) [Fintype V] :
    G.edgeCount = G.edgeFinset.card := by
  rw [edgeCount_def, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

/-- Notation 0.4 edge-count decomposition: `m = m₁ + m₂ + m₃ + m₄` for any finite semigraph. -/
theorem edgeCount_eq_add [Finite V] (G : Semigraph V) :
    G.edgeCount =
      G.fullEdgeCount + G.quarterEdgeCount + G.halfEdgeOneCount + G.halfEdgeTwoCount := by
  let s1 : Set (SemigraphEdge V) := {e | G.IsFullEdge e}
  let s2 : Set (SemigraphEdge V) := {e | G.IsQuarterEdge e}
  let s3 : Set (SemigraphEdge V) := {e | G.IsHalfEdgeOne e}
  let s4 : Set (SemigraphEdge V) := {e | G.IsHalfEdgeTwo e}
  have hunion : G.edges = s1 ∪ (s2 ∪ (s3 ∪ s4)) := by
    ext e
    simp only [Set.mem_union, Set.mem_ofPred_eq, s1, s2, s3, s4]
    exact ⟨G.edge_classification, by rintro (h | h | h | h) <;> exact h.1⟩
  have h1234 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
    rw [Set.disjoint_left]
    rintro e h1 (h2 | h3 | h4)
    · exact G.isFullEdge_not_isQuarterEdge e h1 h2
    · exact G.isFullEdge_not_isHalfEdge e h1
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h3))
    · exact G.isFullEdge_not_isHalfEdge e h1
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h4))
  have h234 : Disjoint s2 (s3 ∪ s4) := by
    rw [Set.disjoint_left]
    rintro e h2 (h3 | h4)
    · exact G.isQuarterEdge_not_isHalfEdge e h2
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h3))
    · exact G.isQuarterEdge_not_isHalfEdge e h2
        ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h4))
  have h34 : Disjoint s3 s4 := by
    rw [Set.disjoint_left]
    exact G.isHalfEdgeOne_not_isHalfEdgeTwo
  rw [edgeCount_def, fullEdgeCount_def, quarterEdgeCount_def, halfEdgeOneCount_def,
    halfEdgeTwoCount_def, hunion]
  rw [Set.ncard_union_eq h1234 (Set.toFinite _) (Set.toFinite _)]
  rw [Set.ncard_union_eq h234 (Set.toFinite _) (Set.toFinite _)]
  rw [Set.ncard_union_eq h34 (Set.toFinite _) (Set.toFinite _)]
  change s1.ncard + (s2.ncard + (s3.ncard + s4.ncard)) =
    s1.ncard + s2.ncard + s3.ncard + s4.ncard
  omega

/-- A semigraph `G` is an ordinary simple graph if every edge has length `2`. -/
def IsGraph (G : Semigraph V) : Prop :=
  ∀ e ∈ G.edges, e.length = 2

theorem IsGraph_def (G : Semigraph V) :
    G.IsGraph = ∀ e ∈ G.edges, e.length = 2 := by
  rfl

@[simp, grind =]
theorem isGraph_iff {G : Semigraph V} :
    G.IsGraph ↔ ∀ e ∈ G.edges, e.length = 2 := by
  rfl

theorem IsGraph.isPureEndVertex {G : Semigraph V} (hG : G.IsGraph) {e : SemigraphEdge V}
    (he : e ∈ G.edges) {v : V} (hv : v ∈ e) : G.IsPureEndVertex v := by
  refine ⟨⟨e, he, hv⟩, fun e' he' hv' ↦ ?_⟩
  by_contra hnot
  exact SemigraphEdge.not_isMiddleVertex_of_length_eq_two (hG e' he') v
    (SemigraphEdge.isMiddleVertex_iff.mpr ⟨hv', hnot⟩)

theorem IsGraph.isFullEdge {G : Semigraph V} (hG : G.IsGraph) {e : SemigraphEdge V}
    (he : e ∈ G.edges) : G.IsFullEdge e :=
  ⟨he, fun _ hv ↦ hG.isPureEndVertex he hv.mem⟩

theorem IsGraph.not_isQuarterEdge {G : Semigraph V} (hG : G.IsGraph) (e : SemigraphEdge V) :
    ¬ G.IsQuarterEdge e := fun hq ↦
  G.isFullEdge_not_isQuarterEdge e (hG.isFullEdge hq.1) hq

theorem IsGraph.not_isHalfEdgeOne {G : Semigraph V} (hG : G.IsGraph) (e : SemigraphEdge V) :
    ¬ G.IsHalfEdgeOne e := fun h1 ↦
  G.isFullEdge_not_isHalfEdge e (hG.isFullEdge h1.1)
    ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inl h1))

theorem IsGraph.not_isHalfEdgeTwo {G : Semigraph V} (hG : G.IsGraph) (e : SemigraphEdge V) :
    ¬ G.IsHalfEdgeTwo e := fun h2 ↦
  G.isFullEdge_not_isHalfEdge e (hG.isFullEdge h2.1)
    ((G.isHalfEdge_iff_isHalfEdgeOne_or_isHalfEdgeTwo e).mpr (Or.inr h2))

theorem IsGraph.not_isHalfEdge {G : Semigraph V} (hG : G.IsGraph) (e : SemigraphEdge V) :
    ¬ G.IsHalfEdge e := fun hh ↦
  G.isFullEdge_not_isHalfEdge e (hG.isFullEdge hh.1) hh

theorem IsGraph.quarterEdgeCount_eq_zero {G : Semigraph V} (hG : G.IsGraph) :
    G.quarterEdgeCount = 0 := by
  have hempty : {e : SemigraphEdge V | G.IsQuarterEdge e} = ∅ := by
    ext e; simp [hG.not_isQuarterEdge e]
  rw [quarterEdgeCount_def, hempty, Set.ncard_empty]

theorem IsGraph.halfEdgeOneCount_eq_zero {G : Semigraph V} (hG : G.IsGraph) :
    G.halfEdgeOneCount = 0 := by
  have hempty : {e : SemigraphEdge V | G.IsHalfEdgeOne e} = ∅ := by
    ext e; simp [hG.not_isHalfEdgeOne e]
  rw [halfEdgeOneCount_def, hempty, Set.ncard_empty]

theorem IsGraph.halfEdgeTwoCount_eq_zero {G : Semigraph V} (hG : G.IsGraph) :
    G.halfEdgeTwoCount = 0 := by
  have hempty : {e : SemigraphEdge V | G.IsHalfEdgeTwo e} = ∅ := by
    ext e; simp [hG.not_isHalfEdgeTwo e]
  rw [halfEdgeTwoCount_def, hempty, Set.ncard_empty]

theorem IsGraph.edgeCount_eq_fullEdgeCount [Finite V] {G : Semigraph V} (hG : G.IsGraph) :
    G.edgeCount = G.fullEdgeCount := by
  rw [G.edgeCount_eq_add, hG.quarterEdgeCount_eq_zero, hG.halfEdgeOneCount_eq_zero,
    hG.halfEdgeTwoCount_eq_zero]
  omega

/-- A semigraph `G` is connected if `V` is nonempty and every pair of vertices `u, v` is joined
by a nonempty chain of edges of `G` whose consecutive intersections each have `ncard = 1`. -/
def Connected (G : Semigraph V) : Prop :=
  Nonempty V ∧ ∀ u v : V,
    ∃ es : List (SemigraphEdge V), ∃ h : es ≠ [],
      (∀ e ∈ es, e ∈ G.edges) ∧ u ∈ es.head h ∧ v ∈ es.getLast h ∧
      es.IsChain (fun e₁ e₂ ↦ {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1)

theorem Connected_def (G : Semigraph V) :
    G.Connected =
      (Nonempty V ∧ ∀ u v : V,
        ∃ es : List (SemigraphEdge V), ∃ h : es ≠ [],
          (∀ e ∈ es, e ∈ G.edges) ∧ u ∈ es.head h ∧ v ∈ es.getLast h ∧
          es.IsChain (fun e₁ e₂ ↦ {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1)) := by
  rfl

@[grind =]
theorem connected_iff {G : Semigraph V} :
    G.Connected ↔
      Nonempty V ∧ ∀ u v : V,
        ∃ es : List (SemigraphEdge V), ∃ h : es ≠ [],
          (∀ e ∈ es, e ∈ G.edges) ∧ u ∈ es.head h ∧ v ∈ es.getLast h ∧
          es.IsChain (fun e₁ e₂ ↦ {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1) := by
  rfl

theorem Connected.not_isIsolatedVertex {G : Semigraph V} (hG : G.Connected) (v : V) :
    ¬ G.IsIsolatedVertex v := by
  obtain ⟨es, hne, hed, hu, _, _⟩ := hG.2 v v
  intro hiso
  exact hiso (es.head hne) (hed _ (List.head_mem hne)) hu

private lemma skeleton_reachable_of_mem_edge {G : Semigraph V} {e : SemigraphEdge V}
    (he : e ∈ G.edges) {u v : V} (hu : u ∈ e) (hv : v ∈ e) :
    G.skeleton.Reachable u v := by
  have hle : e.skeleton ≤ G.skeleton := fun _ _ hab ↦ ⟨e, he, SemigraphEdge.skeleton_adj.mp hab⟩
  exact (SemigraphEdge.reachable_skeleton_of_mem hu hv).mono hle

private lemma skeleton_reachable_of_edge_chain {G : Semigraph V} :
    ∀ {es : List (SemigraphEdge V)} (hne : es ≠ []),
      (∀ e ∈ es, e ∈ G.edges) →
      es.IsChain (fun e₁ e₂ ↦ {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1) →
      ∀ {u v : V}, u ∈ es.head hne → v ∈ es.getLast hne → G.skeleton.Reachable u v
  | [], hne, _, _, _, _, _, _ => False.elim (hne rfl)
  | [e], _, hed, _, u, v, hu, hv =>
    skeleton_reachable_of_mem_edge (hed e (by simp)) (by simpa using hu) (by simpa using hv)
  | e₁ :: e₂ :: es, _, hed, hch, u, v, hu, hv => by
    rw [List.isChain_cons_cons] at hch
    have h1 : {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1 := hch.1
    have hne : {w : V | w ∈ e₁ ∧ w ∈ e₂}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨w, hw₁, hw₂⟩ := hne
    have hr1 : G.skeleton.Reachable u w :=
      skeleton_reachable_of_mem_edge (hed e₁ (by simp)) (by simpa using hu) hw₁
    have hr2 : G.skeleton.Reachable w v :=
      skeleton_reachable_of_edge_chain (by simp)
        (fun e he ↦ hed e (by simp [he])) hch.2 (by simpa using hw₂)
        (by simpa [List.getLast_cons (by simp : (e₂ :: es) ≠ [])] using hv)
    exact hr1.trans hr2

theorem Connected.skeleton_connected {G : Semigraph V} (hG : G.Connected) :
    G.skeleton.Connected := by
  have : Nonempty V := hG.1
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨es, hne, hed, hu, hv, hch⟩ := hG.2 u v
  exact skeleton_reachable_of_edge_chain hne hed hch hu hv

private lemma edge_chain_of_skeleton_walk {G : Semigraph V} {u : V} :
    ∀ {v : V}, G.skeleton.Walk u v → u ≠ v →
      ∃ es : List (SemigraphEdge V), ∃ h : es ≠ [],
        (∀ e ∈ es, e ∈ G.edges) ∧ u ∈ es.head h ∧ v ∈ es.getLast h ∧
        es.IsChain (fun e₁ e₂ ↦ {w : V | w ∈ e₁ ∧ w ∈ e₂}.ncard = 1)
  | _, .nil, huv => False.elim (huv rfl)
  | v, .cons (v := w) hadj q, _ => by
    obtain ⟨e, he, hd⟩ := G.skeleton_adj.mp hadj
    have hpos : 0 < e.dist u w := by rw [hd]; exact Nat.one_pos
    obtain ⟨hu, hw, _⟩ := SemigraphEdge.dist_pos_iff.mp hpos
    by_cases hwv : w = v
    · subst hwv
      exact ⟨[e], by simp, by simp [he], by simpa using hu, by simpa using hw,
        List.isChain_singleton _⟩
    · obtain ⟨es, hne, hed, hw', hv', hch⟩ := edge_chain_of_skeleton_walk q hwv
      by_cases he_head : e = es.head hne
      · refine ⟨es, hne, hed, ?_, hv', hch⟩
        rwa [← he_head]
      · refine ⟨e :: es, by simp, fun e' he' ↦ ?_, by simpa using hu,
          by simpa [List.getLast_cons hne] using hv', ?_⟩
        · rcases List.mem_cons.mp he' with rfl | hmem
          · exact he
          · exact hed e' hmem
        · cases es with
          | nil => exact False.elim (hne rfl)
          | cons e₂ es' =>
            rw [List.isChain_cons_cons]
            refine ⟨?_, hch⟩
            have he₂ : e₂ ∈ G.edges := hed e₂ (by simp)
            have hne_e : e ≠ e₂ := by simpa using he_head
            have hsub : {x : V | x ∈ e ∧ x ∈ e₂}.Subsingleton :=
              G.inter_subsingleton he he₂ hne_e
            have hw_inter : w ∈ {x : V | x ∈ e ∧ x ∈ e₂} := ⟨hw, by simpa using hw'⟩
            have hset : {x : V | x ∈ e ∧ x ∈ e₂} = {w} :=
              Set.Subsingleton.eq_singleton_of_mem hsub hw_inter
            rw [hset, Set.ncard_singleton]

/-- For nontrivial vertex sets, semigraph connectedness equals skeleton connectedness. -/
theorem connected_iff_skeleton_connected [Nontrivial V] (G : Semigraph V) :
    G.Connected ↔ G.skeleton.Connected := by
  constructor
  · exact Connected.skeleton_connected
  · intro hsk
    refine ⟨inferInstance, fun u v ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      obtain ⟨w, hwu⟩ := exists_ne u
      obtain ⟨p⟩ := hsk u w
      obtain ⟨es, hne, hed, hu, _, _⟩ := edge_chain_of_skeleton_walk p hwu.symm
      refine ⟨[es.head hne], by simp, ?_, by simpa using hu, by simpa using hu,
        List.isChain_singleton _⟩
      intro e he'
      rw [List.mem_singleton] at he'
      subst he'
      exact hed _ (List.head_mem hne)
    · obtain ⟨p⟩ := hsk u v
      exact edge_chain_of_skeleton_walk p huv

/-- An isomorphism `G ≃ₛ H` between semigraphs `G` on `V` and `H` on `W` is a vertex bijection
identifying `G.edges` and `H.edges`. -/
@[ext]
structure Iso (G : Semigraph V) (H : Semigraph W) where
  /-- Underlying vertex bijection of the semigraph isomorphism. -/
  toEquiv : V ≃ W
  mem_edges_iff : ∀ e : SemigraphEdge V, e.map toEquiv.toEmbedding ∈ H.edges ↔ e ∈ G.edges

namespace Iso

/-- Identity semigraph isomorphism. -/
def refl (G : Semigraph V) : G.Iso G where
  toEquiv := Equiv.refl V
  mem_edges_iff e := by
    have hid : e.map (Equiv.refl V).toEmbedding = e := SemigraphEdge.map_id e
    rw [hid]

/-- Inverse semigraph isomorphism. -/
def symm {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) : H.Iso G where
  toEquiv := φ.toEquiv.symm
  mem_edges_iff e := by
    have hmap : e = (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding := by
      rw [SemigraphEdge.map_map]
      have hcomp : φ.toEquiv.symm.toEmbedding.trans φ.toEquiv.toEmbedding =
          Function.Embedding.refl W := by
        ext x
        simp
      rw [hcomp, SemigraphEdge.map_id]
    calc
      e.map φ.toEquiv.symm.toEmbedding ∈ G.edges ↔
          (e.map φ.toEquiv.symm.toEmbedding).map φ.toEquiv.toEmbedding ∈ H.edges :=
        (φ.mem_edges_iff _).symm
      _ ↔ e ∈ H.edges := by rw [← hmap]

/-- Composition of semigraph isomorphisms. -/
def trans {U : Type*} {G : Semigraph V} {H : Semigraph W} {K : Semigraph U}
    (φ : G.Iso H) (ψ : H.Iso K) : G.Iso K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  mem_edges_iff e := by
    have hcomp : (φ.toEquiv.trans ψ.toEquiv).toEmbedding =
        φ.toEquiv.toEmbedding.trans ψ.toEquiv.toEmbedding := by
      ext x
      rfl
    rw [hcomp, ← SemigraphEdge.map_map, ψ.mem_edges_iff, φ.mem_edges_iff]

theorem map_consecAdj_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) (u v : V) :
    H.ConsecAdj (φ.toEquiv u) (φ.toEquiv v) ↔ G.ConsecAdj u v := by
  constructor
  · rintro ⟨e, he, hd⟩
    refine ⟨e.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e).mpr he, ?_⟩
    have hu : (e.map φ.toEquiv.symm.toEmbedding).dist u v = e.dist (φ.toEquiv u) (φ.toEquiv v) := by
      simpa using SemigraphEdge.dist_map_apply φ.toEquiv.symm.toEmbedding e (φ.toEquiv u)
        (φ.toEquiv v)
    rw [hu, hd]
  · rintro ⟨e, he, hd⟩
    refine ⟨e.map φ.toEquiv.toEmbedding, (φ.mem_edges_iff e).mpr he, ?_⟩
    exact (SemigraphEdge.dist_map_apply φ.toEquiv.toEmbedding e u v).trans hd

/-- An isomorphism of semigraphs induces an isomorphism of their graph skeletons. -/
def skeletonIso {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) :
    G.skeleton ≃g H.skeleton where
  toEquiv := φ.toEquiv
  map_rel_iff' := fun {u v} ↦ φ.map_consecAdj_iff u v

theorem isMiddleEndVertex_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) (v : V) :
    H.IsMiddleEndVertex (φ.toEquiv v) ↔ G.IsMiddleEndVertex v := by
  constructor
  · rintro ⟨⟨e₁, he₁, hm₁⟩, ⟨e₂, he₂, hend₂⟩⟩
    refine ⟨⟨e₁.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e₁).mpr he₁, ?_⟩,
      ⟨e₂.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e₂).mpr he₂, ?_⟩⟩
    · simpa using (SemigraphEdge.isMiddleVertex_map_apply φ.toEquiv.symm.toEmbedding e₁
        (φ.toEquiv v)).mpr hm₁
    · simpa using (SemigraphEdge.isEndVertex_map_apply φ.toEquiv.symm.toEmbedding e₂
        (φ.toEquiv v)).mpr hend₂
  · rintro ⟨⟨e₁, he₁, hm₁⟩, ⟨e₂, he₂, hend₂⟩⟩
    exact ⟨⟨e₁.map φ.toEquiv.toEmbedding, (φ.mem_edges_iff e₁).mpr he₁,
        (SemigraphEdge.isMiddleVertex_map_apply _ _ _).mpr hm₁⟩,
      ⟨e₂.map φ.toEquiv.toEmbedding, (φ.mem_edges_iff e₂).mpr he₂,
        (SemigraphEdge.isEndVertex_map_apply _ _ _).mpr hend₂⟩⟩

theorem isPureEndVertex_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) (v : V) :
    H.IsPureEndVertex (φ.toEquiv v) ↔ G.IsPureEndVertex v := by
  constructor
  · rintro ⟨⟨e, he, hv⟩, hall⟩
    refine ⟨⟨e.map φ.toEquiv.symm.toEmbedding, (φ.symm.mem_edges_iff e).mpr he, ?_⟩,
      fun e' he' hv' ↦ ?_⟩
    · have hmem := (SemigraphEdge.mem_map_apply (f := φ.toEquiv.symm.toEmbedding) (e := e)
        (v := φ.toEquiv v)).mpr hv
      simpa using hmem
    · have h1 := hall (e'.map φ.toEquiv.toEmbedding) ((φ.mem_edges_iff e').mpr he')
        ((SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hv')
      exact (SemigraphEdge.isEndVertex_map_apply φ.toEquiv.toEmbedding e' v).mp h1
  · rintro ⟨⟨e, he, hv⟩, hall⟩
    refine ⟨⟨e.map φ.toEquiv.toEmbedding, (φ.mem_edges_iff e).mpr he,
        (SemigraphEdge.mem_map_apply (f := φ.toEquiv.toEmbedding)).mpr hv⟩, fun e' he' hv' ↦ ?_⟩
    have hv'' : v ∈ e'.map φ.symm.toEquiv.toEmbedding := by
      have hmem := (SemigraphEdge.mem_map_apply (f := φ.symm.toEquiv.toEmbedding) (e := e')
        (v := φ.toEquiv v)).mpr hv'
      simpa [symm] using hmem
    have h1 := hall _ ((φ.symm.mem_edges_iff e').mpr he') hv''
    have h2 :
        (e'.map φ.symm.toEquiv.toEmbedding).IsEndVertex
          (φ.symm.toEquiv.toEmbedding (φ.toEquiv v)) := by
      simpa [symm] using h1
    exact (SemigraphEdge.isEndVertex_map_apply φ.symm.toEquiv.toEmbedding e' (φ.toEquiv v)).mp h2

theorem isQuarterEdge_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H)
    (e : SemigraphEdge V) :
    H.IsQuarterEdge (e.map φ.toEquiv.toEmbedding) ↔ G.IsQuarterEdge e := by
  constructor
  · rintro ⟨he, hl, hall⟩
    refine ⟨(φ.mem_edges_iff e).mp he, by simpa using hl, fun v hv ↦ ?_⟩
    exact (φ.isMiddleEndVertex_map_iff v).mp
      (hall _ ((SemigraphEdge.isEndVertex_map_apply _ _ _).mpr hv))
  · rintro ⟨he, hl, hall⟩
    refine ⟨(φ.mem_edges_iff e).mpr he, by simpa using hl, fun w hw ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.toEquiv.surjective w
    exact (φ.isMiddleEndVertex_map_iff v).mpr
      (hall v ((SemigraphEdge.isEndVertex_map_apply _ _ _).mp hw))

theorem isHalfEdge_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H)
    (e : SemigraphEdge V) :
    H.IsHalfEdge (e.map φ.toEquiv.toEmbedding) ↔ G.IsHalfEdge e := by
  simp only [isHalfEdge_iff, φ.mem_edges_iff, SemigraphEdge.length_map]
  constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩
  · rcases h with ⟨h3, ⟨w, hw_end, hw_mid⟩⟩ | ⟨h2, ⟨w, hw_end, hw_mid⟩, ⟨z, hz_end, hz_pure⟩⟩
    · obtain ⟨v, rfl⟩ := φ.toEquiv.surjective w
      exact Or.inl ⟨h3, v, (SemigraphEdge.isEndVertex_map_apply _ _ _).mp hw_end,
        (φ.isMiddleEndVertex_map_iff v).mp hw_mid⟩
    · obtain ⟨v, rfl⟩ := φ.toEquiv.surjective w
      obtain ⟨u, rfl⟩ := φ.toEquiv.surjective z
      exact Or.inr ⟨h2, ⟨v, (SemigraphEdge.isEndVertex_map_apply _ _ _).mp hw_end,
        (φ.isMiddleEndVertex_map_iff v).mp hw_mid⟩,
        ⟨u, (SemigraphEdge.isEndVertex_map_apply _ _ _).mp hz_end,
          (φ.isPureEndVertex_map_iff u).mp hz_pure⟩⟩
  · rcases h with ⟨h3, ⟨v, hv_end, hv_mid⟩⟩ | ⟨h2, ⟨v, hv_end, hv_mid⟩, ⟨u, hu_end, hu_pure⟩⟩
    · exact Or.inl ⟨h3, φ.toEquiv v, (SemigraphEdge.isEndVertex_map_apply _ _ _).mpr hv_end,
        (φ.isMiddleEndVertex_map_iff v).mpr hv_mid⟩
    · exact Or.inr ⟨h2, ⟨φ.toEquiv v, (SemigraphEdge.isEndVertex_map_apply _ _ _).mpr hv_end,
        (φ.isMiddleEndVertex_map_iff v).mpr hv_mid⟩,
        ⟨φ.toEquiv u, (SemigraphEdge.isEndVertex_map_apply _ _ _).mpr hu_end,
          (φ.isPureEndVertex_map_iff u).mpr hu_pure⟩⟩

theorem isPartialHalfEdgeOf_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H)
    (e : SemigraphEdge V) (u v : V) :
    H.IsPartialHalfEdgeOf (e.map φ.toEquiv.toEmbedding) (φ.toEquiv u) (φ.toEquiv v) ↔
      G.IsPartialHalfEdgeOf e u v := by
  have hd : (e.map φ.toEquiv.toEmbedding).dist (φ.toEquiv u) (φ.toEquiv v) = e.dist u v :=
    SemigraphEdge.dist_map_apply φ.toEquiv.toEmbedding e u v
  have heu :
      (e.map φ.toEquiv.toEmbedding).IsEndVertex (φ.toEquiv u) ↔ e.IsEndVertex u :=
    SemigraphEdge.isEndVertex_map_apply φ.toEquiv.toEmbedding e u
  have hev :
      (e.map φ.toEquiv.toEmbedding).IsEndVertex (φ.toEquiv v) ↔ e.IsEndVertex v :=
    SemigraphEdge.isEndVertex_map_apply φ.toEquiv.toEmbedding e v
  rw [isPartialHalfEdgeOf_iff, isPartialHalfEdgeOf_iff, φ.isHalfEdge_map_iff, hd, heu, hev,
    φ.isMiddleEndVertex_map_iff u, φ.isMiddleEndVertex_map_iff v]

theorem isPartialHalfEdge_map_iff {G : Semigraph V} {H : Semigraph W} (φ : G.Iso H) (u v : V) :
    H.IsPartialHalfEdge (φ.toEquiv u) (φ.toEquiv v) ↔ G.IsPartialHalfEdge u v := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e.map φ.toEquiv.symm.toEmbedding, ?_⟩
    have h1 := (φ.symm.isPartialHalfEdgeOf_map_iff e (φ.toEquiv u) (φ.toEquiv v)).mpr he
    simpa [symm] using h1
  · rintro ⟨e, he⟩
    exact ⟨e.map φ.toEquiv.toEmbedding, (φ.isPartialHalfEdgeOf_map_iff e u v).mpr he⟩

end Iso

end Semigraph

end Papers.arxiv_2205_00715
