module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Flatt, Samuel Coward, Max Willsey,
   Zachary Tatlock, Pavel Panchekha, "Small Proofs from Congruence Closure", arXiv:2209.03398,
   https://arxiv.org/abs/2209.03398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# C-graphs, E-connectivity, and Congruence Proof Trees

This module formalizes Section 3.1 (Definitions 1–6) and the proof-tree foundations of Section 4
(Definition 7) of Flatt et al., *Small Proofs from Congruence Closure* (`arXiv:2209.03398`,
`main.tex`).

## Main definitions

* `Papers.arxiv_2209_03398.Justification`: edge justification (either a direct equality or a
  congruence pair `(c₁, c₂)`), Definition 1 (`main.tex:953-960`).
* `Papers.arxiv_2209_03398.CGraph`: an undirected c-graph `(G, j)` with finite edge set,
  bridging directly to Mathlib's `Graph` and `SimpleGraph`.
* `Papers.arxiv_2209_03398.CGraph.EConnected` and `CGraph.ValidEdge`: mutually recursive
  edge validity and e-connectivity, Definitions 2–3 (`main.tex:993-1005`).
* `Papers.arxiv_2209_03398.CGraph.dagSize` and `CGraph.weightedDagSize`: DAG size `|E \ C|`
  and weighted DAG size, Definition 4 (`main.tex:1018-1031`).
* `Papers.arxiv_2209_03398.CGraph.IsSubCGraph` and `CGraph.IsMinDagSize`: valid sub-c-graphs
  and the Minimum DAG Size Problem, Definitions 5–6 (`main.tex:1095-1108`).
* `Papers.arxiv_2209_03398.ProofTree`: explicit congruence proof trees with `treeSize`
  (Definition 7, `main.tex:1159-1166`), `strictSize`, `depth`, `usedEdges`, and `IsAcyclic`.

## Main results

* `ProofTree.exists_isAcyclic_le`: every finite proof tree prunes to an acyclic proof tree without
  increasing `treeSize`, `strictSize`, or `usedEdges`.
* `CGraph.eConnected_iff_nonempty_proofTree`: equivalence between the mutually recursive
  Definitions 2–3 and the existence of a valid (acyclic) congruence proof tree.
* `CGraph.eConnected_iff_stratified`: equivalence with bottom-up stratified connectivity at
  depth `|C|`.
* `CGraph.dagSize_withEdges_le_treeSize` and `CGraph.minDagSize_le_minTreeSize`: tree size
  upper-bounds DAG size (`main.tex:1168-1172`).
* `CGraph.exists_minDagSize`: existence of an optimal-DAG-size sub-c-graph for any e-connected
  pair.
-/

public section

namespace Papers.arxiv_2209_03398

universe u v

/-- Edge justification in a c-graph (Definition 1, `main.tex:953-960`): either a direct input
equality between the edge's endpoints (`eq`) or a congruence subproof over children `c₁ = c₂`
(`cong c₁ c₂`). -/
inductive Justification (V : Type u) : Type u
  /-- Direct input equality between the endpoints of the edge. -/
  | eq : Justification V
  /-- Congruence justification requiring a subproof of `c₁ = c₂`. -/
  | cong (c₁ c₂ : V) : Justification V
  deriving DecidableEq

namespace Justification

/-- Boolean test for whether a justification is a congruence edge (`e ∈ C`). -/
@[expose]
def isCong {V : Type u} : Justification V → Bool
  | .eq => false
  | .cong _ _ => true

@[simp]
theorem isCong_eq {V : Type u} : (Justification.eq : Justification V).isCong = false := rfl

@[simp]
theorem isCong_cong {V : Type u} (c₁ c₂ : V) : (Justification.cong c₁ c₂).isCong = true := rfl

end Justification

/-- A **c-graph** `(G, j)` (Definition 1, `main.tex:953-960`): an undirected finite-edge graph
on vertices `V` with edge identifiers `E`, where each edge `e ∈ edges` connects `fst e` and
`snd e` symmetrically and carries a justification `just e`. -/
@[ext]
structure CGraph (V : Type u) (E : Type v) where
  /-- The finite set of edges `E` present in the c-graph. -/
  edges : Finset E
  /-- One endpoint of each edge (incidence is symmetric via `CGraph.Links`). -/
  fst : E → V
  /-- The other endpoint of each edge (incidence is symmetric via `CGraph.Links`). -/
  snd : E → V
  /-- Justification `j(e)` of each edge. -/
  just : E → Justification V

namespace CGraph

variable {V : Type u} {E : Type v}

/-- Undirected edge incidence in a c-graph: `e ∈ G.edges` connects `u` and `v`. -/
def Links (G : CGraph V E) (e : E) (u v : V) : Prop :=
  e ∈ G.edges ∧ ((G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u))

/-- Construct a `CGraph.Links` witness from edge membership and matching endpoints. -/
theorem Links.mk {G : CGraph V E} {e : E} {u v : V} (he : e ∈ G.edges)
    (hend : (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u)) : G.Links e u v :=
  ⟨he, hend⟩

/-- Extract the endpoint disjunction from `CGraph.Links`. -/
theorem Links.endpoints {G : CGraph V E} {e : E} {u v : V} (h : G.Links e u v) :
    (G.fst e = u ∧ G.snd e = v) ∨ (G.fst e = v ∧ G.snd e = u) :=
  h.2

/-- Symmetry of undirected edge incidence in a c-graph. -/
theorem Links.symm {G : CGraph V E} {e : E} {u v : V} (h : G.Links e u v) : G.Links e v u :=
  ⟨h.1, h.2.symm⟩

/-- An incident edge belongs to `G.edges`. -/
theorem Links.edge_mem {G : CGraph V E} {e : E} {u v : V} (h : G.Links e u v) : e ∈ G.edges :=
  h.1

/-- An edge in `G.edges` links its own `fst` and `snd` endpoints. -/
theorem links_fst_snd {G : CGraph V E} {e : E} (he : e ∈ G.edges) :
    G.Links e (G.fst e) (G.snd e) :=
  ⟨he, Or.inl ⟨rfl, rfl⟩⟩

/-- Symmetric incidence iff for `CGraph.Links`. -/
theorem links_comm (G : CGraph V E) (e : E) (u v : V) : G.Links e u v ↔ G.Links e v u :=
  ⟨Links.symm, Links.symm⟩

/-- An edge linking `x, y` and `z, w` must satisfy `x = z ∨ x = w`. -/
theorem Links.left_eq_or_eq {G : CGraph V E} {e : E} {x y z w : V}
    (h₁ : G.Links e x y) (h₂ : G.Links e z w) : x = z ∨ x = w := by
  rcases h₁.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp

/-- Underlying Mathlib undirected multigraph `Graph V E` of a c-graph. -/
def toMathlibGraph (G : CGraph V E) : Graph V E where
  vertexSet := Set.univ
  IsLink := G.Links
  edgeSet := (G.edges : Set E)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ h₁.left_eq_or_eq h₂
  edge_mem_iff_exists_isLink := fun e ↦
    ⟨fun he ↦ ⟨G.fst e, G.snd e, G.links_fst_snd he⟩, fun ⟨_, _, h⟩ ↦ h.edge_mem⟩
  left_mem_of_isLink := fun _ _ _ _ ↦ trivial

/-- Underlying Mathlib `SimpleGraph V` of a c-graph (ignoring loops and parallel multiplicities). -/
def toSimpleGraph (G : CGraph V E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, G.Links e u v
  symm := ⟨fun _ _ ⟨hne, e, hl⟩ ↦ ⟨hne.symm, e, hl.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization of `G.toSimpleGraph`. -/
theorem toSimpleGraph_adj (G : CGraph V E) {u v : V} :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ e, G.Links e u v := by rfl

/-- The set `C` of congruence edges in `G` (`main.tex:962-963`). -/
def congEdges (G : CGraph V E) : Finset E :=
  G.edges.filter (fun e ↦ (G.just e).isCong)

/-- The set `E \ C` of non-congruence (direct equality) edges in `G` (`main.tex:1019-1020`). -/
def nonCongEdges (G : CGraph V E) : Finset E :=
  G.edges.filter (fun e ↦ !(G.just e).isCong)

/-- Membership in `congEdges`. -/
theorem mem_congEdges {G : CGraph V E} {e : E} :
    e ∈ G.congEdges ↔ e ∈ G.edges ∧ (G.just e).isCong = true := by
  simp [congEdges]

/-- Membership in `nonCongEdges`. -/
theorem mem_nonCongEdges {G : CGraph V E} {e : E} :
    e ∈ G.nonCongEdges ↔ e ∈ G.edges ∧ G.just e = .eq := by
  simp only [nonCongEdges, Finset.mem_filter, Bool.not_eq_true']
  cases h : G.just e <;> simp

/-- Congruence edges form a subset of all edges. -/
theorem congEdges_subset (G : CGraph V E) : G.congEdges ⊆ G.edges :=
  Finset.filter_subset _ _

/-- Non-congruence edges form a subset of all edges. -/
theorem nonCongEdges_subset (G : CGraph V E) : G.nonCongEdges ⊆ G.edges :=
  Finset.filter_subset _ _

/-- Congruence and non-congruence edges partition `G.edges`. -/
theorem card_congEdges_add_card_nonCongEdges (G : CGraph V E) :
    G.congEdges.card + G.nonCongEdges.card = G.edges.card := by
  simpa [congEdges, nonCongEdges] using
    Finset.card_filter_add_card_filter_not (s := G.edges) (p := fun e ↦ (G.just e).isCong = true)

/-- **DAG size** of a c-graph: `|E \ C|`, the number of non-congruence edges
(Definition 4, `main.tex:1018-1021`). -/
def dagSize (G : CGraph V E) : ℕ :=
  G.nonCongEdges.card

/-- `dagSize` equals the cardinality of `nonCongEdges`. -/
theorem dagSize_eq_card_nonCongEdges (G : CGraph V E) : G.dagSize = G.nonCongEdges.card := by rfl

/-- **Weighted DAG size** `∑_{e ∈ E \ C} w(e)` (`main.tex:1023-1025`). -/
def weightedDagSize {M : Type*} [AddCommMonoid M] (G : CGraph V E) (w : E → M) : M :=
  ∑ e ∈ G.nonCongEdges, w e

/-- Unit-weighted DAG size equals `dagSize`. -/
theorem weightedDagSize_one (G : CGraph V E) :
    G.weightedDagSize (fun _ ↦ (1 : ℕ)) = G.dagSize := by
  simp [weightedDagSize, dagSize]

/-- Replace the edge set of `G` with `S` while keeping endpoints and justifications. -/
@[expose]
def withEdges (G : CGraph V E) (S : Finset E) : CGraph V E :=
  ⟨S, G.fst, G.snd, G.just⟩

@[simp]
theorem withEdges_edges (G : CGraph V E) (S : Finset E) : (G.withEdges S).edges = S := rfl

@[simp]
theorem withEdges_fst (G : CGraph V E) (S : Finset E) : (G.withEdges S).fst = G.fst := rfl

@[simp]
theorem withEdges_snd (G : CGraph V E) (S : Finset E) : (G.withEdges S).snd = G.snd := rfl

@[simp]
theorem withEdges_just (G : CGraph V E) (S : Finset E) : (G.withEdges S).just = G.just := rfl

/-- Replacing `G`'s edge set with `G.edges` returns `G`. -/
@[simp]
theorem withEdges_self (G : CGraph V E) : G.withEdges G.edges = G := rfl

/-- The reduced c-graph `(V, E \ {e}, j)` obtained by removing edge `e`
(Definition 2, `main.tex:997`). -/
@[expose]
def eraseEdge [DecidableEq E] (G : CGraph V E) (e : E) : CGraph V E :=
  G.withEdges (G.edges.erase e)

@[simp]
theorem eraseEdge_edges [DecidableEq E] (G : CGraph V E) (e : E) :
    (G.eraseEdge e).edges = G.edges.erase e := rfl

@[simp]
theorem eraseEdge_fst [DecidableEq E] (G : CGraph V E) (e : E) :
    (G.eraseEdge e).fst = G.fst := rfl

@[simp]
theorem eraseEdge_snd [DecidableEq E] (G : CGraph V E) (e : E) :
    (G.eraseEdge e).snd = G.snd := rfl

@[simp]
theorem eraseEdge_just [DecidableEq E] (G : CGraph V E) (e : E) :
    (G.eraseEdge e).just = G.just := rfl

/-- Subgraph edge inclusion (without requiring edge validity): `G₁`'s edges are a subset of `G₂`'s
edges with matching endpoints and justifications. -/
def EdgeSubset (G₁ G₂ : CGraph V E) : Prop :=
  G₁.edges ⊆ G₂.edges ∧
    ∀ e ∈ G₁.edges, G₁.fst e = G₂.fst e ∧ G₁.snd e = G₂.snd e ∧ G₁.just e = G₂.just e

/-- Edge-set inclusion from `EdgeSubset`. -/
theorem EdgeSubset.edges_subset {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) :
    G₁.edges ⊆ G₂.edges := h.1

/-- Agreement of `fst` on `G₁.edges` from `EdgeSubset`. -/
theorem EdgeSubset.fst_eq {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) {e : E}
    (he : e ∈ G₁.edges) : G₁.fst e = G₂.fst e := (h.2 e he).1

/-- Agreement of `snd` on `G₁.edges` from `EdgeSubset`. -/
theorem EdgeSubset.snd_eq {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) {e : E}
    (he : e ∈ G₁.edges) : G₁.snd e = G₂.snd e := (h.2 e he).2.1

/-- Agreement of `just` on `G₁.edges` from `EdgeSubset`. -/
theorem EdgeSubset.just_eq {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) {e : E}
    (he : e ∈ G₁.edges) : G₁.just e = G₂.just e := (h.2 e he).2.2

/-- `EdgeSubset` is reflexive. -/
theorem edgeSubset_refl (G : CGraph V E) : G.EdgeSubset G :=
  ⟨Finset.Subset.rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- `EdgeSubset` is transitive. -/
theorem EdgeSubset.trans {G₁ G₂ G₃ : CGraph V E}
    (h₁₂ : G₁.EdgeSubset G₂) (h₂₃ : G₂.EdgeSubset G₃) : G₁.EdgeSubset G₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun e he ↦ by
    have ⟨hf₁, hs₁, hj₁⟩ := h₁₂.2 e he
    have ⟨hf₂, hs₂, hj₂⟩ := h₂₃.2 e (h₁₂.1 he)
    exact ⟨hf₁.trans hf₂, hs₁.trans hs₂, hj₁.trans hj₂⟩⟩

/-- `G.withEdges S₁` is an edge-subset of `G.withEdges S₂` whenever `S₁ ⊆ S₂`. -/
theorem withEdges_edgeSubset_withEdges {G : CGraph V E} {S₁ S₂ : Finset E} (hS : S₁ ⊆ S₂) :
    (G.withEdges S₁).EdgeSubset (G.withEdges S₂) :=
  ⟨hS, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- `G.withEdges S` is an edge-subset of `G` whenever `S ⊆ G.edges`. -/
theorem withEdges_edgeSubset {G : CGraph V E} {S : Finset E} (hS : S ⊆ G.edges) :
    (G.withEdges S).EdgeSubset G :=
  ⟨hS, fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩

/-- `G.eraseEdge e` is an edge-subset of `G`. -/
theorem eraseEdge_edgeSubset [DecidableEq E] (G : CGraph V E) (e : E) :
    (G.eraseEdge e).EdgeSubset G :=
  withEdges_edgeSubset (Finset.erase_subset e G.edges)

/-- `EdgeSubset` preserves `Links`. -/
theorem EdgeSubset.links {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) {e : E} {u v : V}
    (hl : G₁.Links e u v) : G₂.Links e u v := by
  have ⟨hf, hs, _⟩ := h.2 e hl.1
  exact ⟨h.1 hl.1, by rw [← hf, ← hs]; exact hl.2⟩

/-- `EdgeSubset` is monotone on `dagSize`. -/
theorem EdgeSubset.dagSize_le {G₁ G₂ : CGraph V E} (h : G₁.EdgeSubset G₂) :
    G₁.dagSize ≤ G₂.dagSize := by
  apply Finset.card_le_card
  intro e he
  rw [mem_nonCongEdges] at he ⊢
  have ⟨_, _, hj⟩ := h.2 e he.1
  exact ⟨h.1 he.1, hj ▸ he.2⟩

/-- Erasing `e` preserves `EdgeSubset`. -/
theorem EdgeSubset.eraseEdge [DecidableEq E] {G₁ G₂ : CGraph V E}
    (h : G₁.EdgeSubset G₂) (e : E) : (G₁.eraseEdge e).EdgeSubset (G₂.eraseEdge e) :=
  ⟨Finset.erase_subset_erase e h.1, fun e' he' ↦ h.2 e' (Finset.mem_of_mem_erase he')⟩

/-! ### Definitions 2 and 3: Edge validity and e-connectivity -/

/-- **E-connectivity** in a c-graph (Definitions 2–3, `main.tex:993-1005`): two vertices `u` and
`v` are e-connected in `(G, j)` if there is a path between them consisting of valid edges, where
non-congruence edges are valid and a congruence edge `e` with `j(e) = (c₁ = c₂)` is valid iff
`c₁` and `c₂` are e-connected in `(V, E \ {e}, j)`. -/
def EConnected [DecidableEq E] (G : CGraph V E) (u v : V) : Prop :=
  Relation.ReflTransGen
    (fun x y ↦ ∃ e : G.edges,
      ((G.fst e.1 = x ∧ G.snd e.1 = y) ∨ (G.fst e.1 = y ∧ G.snd e.1 = x)) ∧
      match G.just e.1 with
      | .eq => True
      | .cong c₁ c₂ => EConnected (G.eraseEdge e.1) c₁ c₂)
    u v
termination_by G.edges.card
decreasing_by
  exact Finset.card_erase_lt_of_mem e.2

/-- **Valid edge** in a c-graph (Definition 2, `main.tex:993-999`): every non-congruence edge in
`G.edges` is valid, and a congruence edge `e ∈ G.edges` with `j(e) = (c₁ = c₂)` is valid iff
`c₁` and `c₂` are e-connected in `(V, E \ {e}, j)`. -/
def ValidEdge [DecidableEq E] (G : CGraph V E) (e : E) : Prop :=
  e ∈ G.edges ∧
    match G.just e with
    | .eq => True
    | .cong c₁ c₂ => (G.eraseEdge e).EConnected c₁ c₂

/-- Exact statement of Definition 2 for direct equality edges (`main.tex:998`). -/
theorem validEdge_of_eq [DecidableEq E] {G : CGraph V E} {e : E}
    (he : e ∈ G.edges) (hj : G.just e = .eq) : G.ValidEdge e := by
  simp [ValidEdge, he, hj]

/-- Exact statement of Definition 2 for congruence edges (`main.tex:995-997`). -/
theorem validEdge_cong_iff [DecidableEq E] {G : CGraph V E} {e : E} {c₁ c₂ : V}
    (hj : G.just e = .cong c₁ c₂) :
    G.ValidEdge e ↔ e ∈ G.edges ∧ (G.eraseEdge e).EConnected c₁ c₂ := by
  simp [ValidEdge, hj]

/-- Exact statement of Definition 3 (`main.tex:1001-1005`): `u` and `v` are e-connected in `G` iff
there is a path between them consisting of valid edges in `G`. -/
theorem eConnected_iff_reflTransGen_validEdge [DecidableEq E] (G : CGraph V E) (u v : V) :
    G.EConnected u v ↔
      Relation.ReflTransGen (fun x y ↦ ∃ e, G.Links e x y ∧ G.ValidEdge e) u v := by
  rw [EConnected]
  constructor <;> intro h
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨⟨e, he⟩, hxy, hv⟩
      exact ih.tail ⟨e, ⟨he, hxy⟩, ⟨he, hv⟩⟩
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, ⟨he, hxy⟩, ⟨_, hv⟩⟩
      exact ih.tail ⟨⟨e, he⟩, hxy, hv⟩

/-- E-connectivity is reflexive. -/
theorem eConnected_refl [DecidableEq E] (G : CGraph V E) (u : V) : G.EConnected u u :=
  (eConnected_iff_reflTransGen_validEdge G u u).mpr Relation.ReflTransGen.refl

/-- E-connectivity is transitive. -/
theorem EConnected.trans [DecidableEq E] {G : CGraph V E} {u v w : V}
    (h₁ : G.EConnected u v) (h₂ : G.EConnected v w) : G.EConnected u w := by
  rw [eConnected_iff_reflTransGen_validEdge] at h₁ h₂ ⊢
  exact h₁.trans h₂

/-- A single valid edge yields e-connectivity between its endpoints. -/
theorem eConnected_of_validEdge [DecidableEq E] {G : CGraph V E} {e : E} {u v : V}
    (hl : G.Links e u v) (hv : G.ValidEdge e) : G.EConnected u v := by
  rw [eConnected_iff_reflTransGen_validEdge]
  exact Relation.ReflTransGen.single ⟨e, hl, hv⟩

/-- E-connectivity is symmetric. -/
theorem EConnected.symm [DecidableEq E] {G : CGraph V E} {u v : V}
    (h : G.EConnected u v) : G.EConnected v u := by
  rw [eConnected_iff_reflTransGen_validEdge] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨e, hl, hv⟩
    exact (Relation.ReflTransGen.single ⟨e, hl.symm, hv⟩).trans ih

/-- E-connectivity is monotone under `EdgeSubset`. -/
theorem EConnected.mono [DecidableEq E] {G₁ G₂ : CGraph V E}
    (hsub : G₁.EdgeSubset G₂) {u v : V} (h : G₁.EConnected u v) : G₂.EConnected u v := by
  have aux : ∀ n (G₁ G₂ : CGraph V E), G₁.edges.card ≤ n → G₁.EdgeSubset G₂ →
      ∀ u v, G₁.EConnected u v → G₂.EConnected u v := by
    intro n
    induction n with
    | zero =>
      intro G₁ G₂ hcard hsub u v h
      rw [eConnected_iff_reflTransGen_validEdge] at h ⊢
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep _ =>
        rcases hstep with ⟨e, hl, _⟩
        have hpos := Finset.card_pos.mpr ⟨e, hl.1⟩
        omega
    | succ n ih =>
      intro G₁ G₂ hcard hsub u v h
      rw [eConnected_iff_reflTransGen_validEdge] at h ⊢
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ihp =>
        rcases hstep with ⟨e, hl, hv⟩
        refine ihp.tail ⟨e, hsub.links hl, hsub.1 hv.1, ?_⟩
        have ⟨_, _, hj⟩ := hsub.2 e hv.1
        have hv' := hv.2
        rw [← hj]
        cases hje : G₁.just e with
        | eq => trivial
        | cong c₁ c₂ =>
          rw [hje] at hv'
          have hlt : (G₁.eraseEdge e).edges.card ≤ n := by
            simp only [eraseEdge_edges]
            have := Finset.card_erase_lt_of_mem hv.1
            omega
          exact ih (G₁.eraseEdge e) (G₂.eraseEdge e) hlt (hsub.eraseEdge e) c₁ c₂ hv'
  exact aux G₁.edges.card G₁ G₂ le_rfl hsub u v h

/-- Edge validity is monotone under `EdgeSubset`. -/
theorem ValidEdge.mono [DecidableEq E] {G₁ G₂ : CGraph V E}
    (hsub : G₁.EdgeSubset G₂) {e : E} (hv : G₁.ValidEdge e) : G₂.ValidEdge e := by
  refine ⟨hsub.1 hv.1, ?_⟩
  have ⟨_, _, hj⟩ := hsub.2 e hv.1
  have hv' := hv.2
  rw [← hj]
  cases hje : G₁.just e with
  | eq => trivial
  | cong c₁ c₂ =>
    rw [hje] at hv'
    exact hv'.mono (hsub.eraseEdge e)

/-! ### Definitions 5 and 6: Valid sub-c-graphs and Minimum DAG Size -/

/-- A c-graph is **valid** if every edge in it is valid (`main.tex:990-991, 1096`). -/
def IsValidCGraph [DecidableEq E] (G : CGraph V E) : Prop :=
  ∀ e ∈ G.edges, G.ValidEdge e

/-- Characterization of `IsValidCGraph`. -/
theorem isValidCGraph_iff [DecidableEq E] (G : CGraph V E) :
    G.IsValidCGraph ↔ ∀ e ∈ G.edges, G.ValidEdge e := Iff.rfl

/-- **Valid sub-c-graph** `(G', j) ⊆ (G, j)` (Definition 5, `main.tex:1095-1099`): `G'` is a
subgraph of `G` and every edge in `G'` is valid in `G'`. -/
def IsSubCGraph [DecidableEq E] (G' G : CGraph V E) : Prop :=
  G'.EdgeSubset G ∧ G'.IsValidCGraph

/-- Characterization of `IsSubCGraph`. -/
theorem isSubCGraph_iff [DecidableEq E] (G' G : CGraph V E) :
    G'.IsSubCGraph G ↔ G'.EdgeSubset G ∧ G'.IsValidCGraph := Iff.rfl

/-- Extract the underlying `EdgeSubset` from `IsSubCGraph`. -/
theorem IsSubCGraph.edgeSubset [DecidableEq E] {G' G : CGraph V E} (h : G'.IsSubCGraph G) :
    G'.EdgeSubset G := h.1

/-- Extract `IsValidCGraph` from `IsSubCGraph`. -/
theorem IsSubCGraph.isValid [DecidableEq E] {G' G : CGraph V E} (h : G'.IsSubCGraph G) :
    G'.IsValidCGraph := h.2

/-- **The Minimum DAG Size Problem** (Definition 6, `main.tex:1104-1108`): `G'` is an optimal
valid sub-c-graph of `G` e-connecting `s` and `t` if `(G', j) ⊆ (G, j)`, `s` and `t` remain
e-connected in `G'`, and every such valid sub-c-graph has DAG size at least `G'.dagSize`. -/
def IsMinDagSize [DecidableEq E] (G G' : CGraph V E) (s t : V) : Prop :=
  G'.IsSubCGraph G ∧ G'.EConnected s t ∧
    ∀ G'' : CGraph V E, G''.IsSubCGraph G → G''.EConnected s t → G'.dagSize ≤ G''.dagSize

/-- Characterization of `IsMinDagSize`. -/
theorem isMinDagSize_iff [DecidableEq E] (G G' : CGraph V E) (s t : V) :
    G.IsMinDagSize G' s t ↔
      G'.IsSubCGraph G ∧ G'.EConnected s t ∧
        ∀ G'' : CGraph V E, G''.IsSubCGraph G → G''.EConnected s t → G'.dagSize ≤ G''.dagSize :=
  Iff.rfl

/-- Extract `IsSubCGraph` from `IsMinDagSize`. -/
theorem IsMinDagSize.isSubCGraph [DecidableEq E] {G G' : CGraph V E} {s t : V}
    (h : G.IsMinDagSize G' s t) : G'.IsSubCGraph G := h.1

/-- Extract `EConnected` from `IsMinDagSize`. -/
theorem IsMinDagSize.eConnected [DecidableEq E] {G G' : CGraph V E} {s t : V}
    (h : G.IsMinDagSize G' s t) : G'.EConnected s t := h.2.1

/-- Optimality projection from `IsMinDagSize`. -/
theorem IsMinDagSize.le_dagSize [DecidableEq E] {G G' : CGraph V E} {s t : V}
    (h : G.IsMinDagSize G' s t) {G'' : CGraph V E} (hsub : G''.IsSubCGraph G)
    (hconn : G''.EConnected s t) : G'.dagSize ≤ G''.dagSize := h.2.2 G'' hsub hconn

/-- Minimum DAG size in `ℕ∞` (`⊤` if `s` and `t` are not e-connected in `G`). -/
noncomputable def minDagSize [DecidableEq E] (G : CGraph V E) (s t : V) : ℕ∞ :=
  ⨅ (S : Finset E) (_ : (G.withEdges S).IsSubCGraph G ∧ (G.withEdges S).EConnected s t),
    ((G.withEdges S).dagSize : ℕ∞)

end CGraph

/-! ### Proof Trees, Pruning, Acyclicity, and Stratification -/

/-- An explicit congruence **proof tree** witnessing `u = v` in a c-graph `G`
(`main.tex:1007-1013, 1159-1166`). -/
inductive ProofTree {V : Type u} {E : Type v} (G : CGraph V E) : V → V → Type (max u v)
  /-- Reflexivity `u = u` (empty path, tree size `0`). -/
  | refl (u : V) : ProofTree G u u
  /-- Single non-congruence (direct equality) edge (tree size `1`). -/
  | eqEdge (e : E) {u v : V} (hl : G.Links e u v) (hj : G.just e = .eq) : ProofTree G u v
  /-- Single congruence edge justified recursively by a subproof of `c₁ = c₂`. -/
  | congEdge (e : E) {u v c₁ c₂ : V} (hl : G.Links e u v) (hj : G.just e = .cong c₁ c₂)
      (sub : ProofTree G c₁ c₂) : ProofTree G u v
  /-- Path concatenation (transitivity). -/
  | trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) : ProofTree G u w

namespace ProofTree

variable {V : Type u} {E : Type v} {G G₁ G₂ : CGraph V E}

/-- **Tree size** of a proof tree (Definition 7, `main.tex:1159-1166`): number of non-congruence
leaves counted with multiplicity across congruence subproofs. -/
def treeSize : {u v : V} → ProofTree G u v → ℕ
  | _, _, .refl _ => 0
  | _, _, .eqEdge _ _ _ => 1
  | _, _, .congEdge _ _ _ sub => sub.treeSize
  | _, _, .trans p q => p.treeSize + q.treeSize

@[simp]
theorem treeSize_refl (u : V) : (ProofTree.refl (G := G) u).treeSize = 0 := by rfl

@[simp]
theorem treeSize_eqEdge (e : E) {u v : V} (hl : G.Links e u v) (hj : G.just e = .eq) :
    (ProofTree.eqEdge e hl hj).treeSize = 1 := by rfl

@[simp]
theorem treeSize_congEdge (e : E) {u v c₁ c₂ : V} (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).treeSize = sub.treeSize := by rfl

@[simp]
theorem treeSize_trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).treeSize = p.treeSize + q.treeSize := by rfl

/-- Strict proof size adding `1` at every congruence step as well as every non-congruence edge
(strictly decreases across congruence steps, used to break congruence cycles in the ILP). -/
def strictSize : {u v : V} → ProofTree G u v → ℕ
  | _, _, .refl _ => 0
  | _, _, .eqEdge _ _ _ => 1
  | _, _, .congEdge _ _ _ sub => sub.strictSize + 1
  | _, _, .trans p q => p.strictSize + q.strictSize

@[simp]
theorem strictSize_refl (u : V) : (ProofTree.refl (G := G) u).strictSize = 0 := by rfl

@[simp]
theorem strictSize_eqEdge (e : E) {u v : V} (hl : G.Links e u v) (hj : G.just e = .eq) :
    (ProofTree.eqEdge e hl hj).strictSize = 1 := by rfl

@[simp]
theorem strictSize_congEdge (e : E) {u v c₁ c₂ : V} (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).strictSize = sub.strictSize + 1 := by rfl

@[simp]
theorem strictSize_trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).strictSize = p.strictSize + q.strictSize := by rfl

/-- Total number of constructors in a proof tree. -/
def nodeCount : {u v : V} → ProofTree G u v → ℕ
  | _, _, .refl _ => 1
  | _, _, .eqEdge _ _ _ => 1
  | _, _, .congEdge _ _ _ sub => sub.nodeCount + 1
  | _, _, .trans p q => p.nodeCount + q.nodeCount + 1

/-- Congruence-nesting depth of a proof tree (`main.tex:1209-1211`). -/
def depth : {u v : V} → ProofTree G u v → ℕ
  | _, _, .refl _ => 0
  | _, _, .eqEdge _ _ _ => 0
  | _, _, .congEdge _ _ _ sub => sub.depth + 1
  | _, _, .trans p q => max p.depth q.depth

@[simp]
theorem depth_refl (u : V) : (ProofTree.refl (G := G) u).depth = 0 := by rfl

@[simp]
theorem depth_eqEdge (e : E) {u v : V} (hl : G.Links e u v) (hj : G.just e = .eq) :
    (ProofTree.eqEdge e hl hj).depth = 0 := by rfl

@[simp]
theorem depth_congEdge (e : E) {u v c₁ c₂ : V} (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).depth = sub.depth + 1 := by rfl

@[simp]
theorem depth_trans {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).depth = max p.depth q.depth := by rfl

/-- Finite set of all c-graph edges appearing anywhere in a proof tree. -/
def usedEdges [DecidableEq E] : {u v : V} → ProofTree G u v → Finset E
  | _, _, .refl _ => ∅
  | _, _, .eqEdge e _ _ => {e}
  | _, _, .congEdge e _ _ sub => insert e sub.usedEdges
  | _, _, .trans p q => p.usedEdges ∪ q.usedEdges

@[simp]
theorem usedEdges_refl [DecidableEq E] (u : V) :
    (ProofTree.refl (G := G) u).usedEdges = ∅ := by rfl

@[simp]
theorem usedEdges_eqEdge [DecidableEq E] (e : E) {u v : V} (hl : G.Links e u v)
    (hj : G.just e = .eq) : (ProofTree.eqEdge e hl hj).usedEdges = {e} := by rfl

@[simp]
theorem usedEdges_congEdge [DecidableEq E] (e : E) {u v c₁ c₂ : V} (hl : G.Links e u v)
    (hj : G.just e = .cong c₁ c₂) (sub : ProofTree G c₁ c₂) :
    (ProofTree.congEdge e hl hj sub).usedEdges = insert e sub.usedEdges := by rfl

@[simp]
theorem usedEdges_trans [DecidableEq E] {u v w : V} (p : ProofTree G u v) (q : ProofTree G v w) :
    (p.trans q).usedEdges = p.usedEdges ∪ q.usedEdges := by rfl

/-- A proof tree is **acyclic** (strict Definition 2 validity) if no congruence edge appears
anywhere inside its own congruence subproof. -/
def IsAcyclic [DecidableEq E] : {u v : V} → ProofTree G u v → Prop
  | _, _, .refl _ => True
  | _, _, .eqEdge _ _ _ => True
  | _, _, .congEdge e _ _ sub => e ∉ sub.usedEdges ∧ sub.IsAcyclic
  | _, _, .trans p q => p.IsAcyclic ∧ q.IsAcyclic

/-- Every edge used in a proof tree belongs to `G.edges`. -/
theorem usedEdges_subset [DecidableEq E] {u v : V} (p : ProofTree G u v) :
    p.usedEdges ⊆ G.edges := by
  induction p with
  | refl _ => exact Finset.empty_subset _
  | eqEdge e hl _ => exact Finset.singleton_subset_iff.mpr hl.edge_mem
  | congEdge e hl _ _ ih => exact Finset.insert_subset hl.edge_mem ih
  | trans _ _ ih₁ ih₂ => exact Finset.union_subset ih₁ ih₂

/-- `treeSize` is at most `strictSize`. -/
theorem treeSize_le_strictSize {u v : V} (p : ProofTree G u v) :
    p.treeSize ≤ p.strictSize := by
  induction p with
  | refl _ => exact le_rfl
  | eqEdge _ _ _ => exact le_rfl
  | congEdge _ _ _ _ ih => simp only [treeSize, strictSize]; omega
  | trans _ _ ih₁ ih₂ => simp only [treeSize, strictSize]; omega

/-- Reversing a proof tree preserves `treeSize`, `strictSize`, `depth`, `usedEdges`, and
`IsAcyclic`. -/
def symm : {u v : V} → ProofTree G u v → ProofTree G v u
  | _, _, .refl u => .refl u
  | _, _, .eqEdge e hl hj => .eqEdge e hl.symm hj
  | _, _, .congEdge e hl hj sub => .congEdge e hl.symm hj sub
  | _, _, .trans p q => .trans q.symm p.symm

@[simp]
theorem treeSize_symm {u v : V} (p : ProofTree G u v) : p.symm.treeSize = p.treeSize := by
  induction p with
  | refl _ | eqEdge _ _ _ | congEdge _ _ _ _ => rfl
  | trans _ _ ih₁ ih₂ => simp only [symm, treeSize, ih₁, ih₂, Nat.add_comm]

@[simp]
theorem strictSize_symm {u v : V} (p : ProofTree G u v) : p.symm.strictSize = p.strictSize := by
  induction p with
  | refl _ | eqEdge _ _ _ | congEdge _ _ _ _ => rfl
  | trans _ _ ih₁ ih₂ => simp only [symm, strictSize, ih₁, ih₂, Nat.add_comm]

@[simp]
theorem depth_symm {u v : V} (p : ProofTree G u v) : p.symm.depth = p.depth := by
  induction p with
  | refl _ | eqEdge _ _ _ | congEdge _ _ _ _ => rfl
  | trans _ _ ih₁ ih₂ => simp only [symm, depth, ih₁, ih₂, Nat.max_comm]

@[simp]
theorem usedEdges_symm [DecidableEq E] {u v : V} (p : ProofTree G u v) :
    p.symm.usedEdges = p.usedEdges := by
  induction p with
  | refl _ | eqEdge _ _ _ | congEdge _ _ _ _ => rfl
  | trans _ _ ih₁ ih₂ => simp only [symm, usedEdges, ih₁, ih₂, Finset.union_comm]

/-- Transport a proof tree along an `EdgeSubset`. -/
def map (hsub : G₁.EdgeSubset G₂) : {u v : V} → ProofTree G₁ u v → ProofTree G₂ u v
  | _, _, .refl u => .refl u
  | _, _, .eqEdge e hl hj =>
    .eqEdge e (hsub.links hl) ((hsub.2 e hl.1).2.2.symm.trans hj)
  | _, _, .congEdge e hl hj sub =>
    .congEdge e (hsub.links hl) ((hsub.2 e hl.1).2.2.symm.trans hj) (sub.map hsub)
  | _, _, .trans p q => .trans (p.map hsub) (q.map hsub)

@[simp]
theorem treeSize_map (hsub : G₁.EdgeSubset G₂) {u v : V} (p : ProofTree G₁ u v) :
    (p.map hsub).treeSize = p.treeSize := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => exact ih
  | trans _ _ ih₁ ih₂ => simp only [map, treeSize, ih₁, ih₂]

@[simp]
theorem strictSize_map (hsub : G₁.EdgeSubset G₂) {u v : V} (p : ProofTree G₁ u v) :
    (p.map hsub).strictSize = p.strictSize := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => simp only [map, strictSize, ih]
  | trans _ _ ih₁ ih₂ => simp only [map, strictSize, ih₁, ih₂]

@[simp]
theorem depth_map (hsub : G₁.EdgeSubset G₂) {u v : V} (p : ProofTree G₁ u v) :
    (p.map hsub).depth = p.depth := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => simp only [map, depth, ih]
  | trans _ _ ih₁ ih₂ => simp only [map, depth, ih₁, ih₂]

@[simp]
theorem usedEdges_map [DecidableEq E] (hsub : G₁.EdgeSubset G₂) {u v : V} (p : ProofTree G₁ u v) :
    (p.map hsub).usedEdges = p.usedEdges := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => simp only [map, usedEdges, ih]
  | trans _ _ ih₁ ih₂ => simp only [map, usedEdges, ih₁, ih₂]

/-- Restrict a proof tree to any edge subset `S` containing all of its used edges. -/
def restrictTo [DecidableEq E] {S : Finset E} :
    {u v : V} → (p : ProofTree G u v) → p.usedEdges ⊆ S → ProofTree (G.withEdges S) u v
  | _, _, .refl u, _ => .refl u
  | _, _, .eqEdge e hl hj, hS =>
    .eqEdge e ⟨hS (Finset.mem_singleton_self e), hl.2⟩ hj
  | _, _, .congEdge e hl hj sub, hS =>
    .congEdge e ⟨hS (Finset.mem_insert_self e _), hl.2⟩ hj
      (sub.restrictTo (fun _ hx ↦ hS (Finset.mem_insert_of_mem hx)))
  | _, _, .trans p q, hS =>
    .trans (p.restrictTo (Finset.Subset.trans Finset.subset_union_left hS))
      (q.restrictTo (Finset.Subset.trans Finset.subset_union_right hS))

@[simp]
theorem usedEdges_restrictTo [DecidableEq E] {S : Finset E} {u v : V}
    (p : ProofTree G u v) (hS : p.usedEdges ⊆ S) :
    (p.restrictTo hS).usedEdges = p.usedEdges := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => simp only [restrictTo, usedEdges, ih]
  | trans _ _ ih₁ ih₂ => simp only [restrictTo, usedEdges, ih₁, ih₂]

@[simp]
theorem treeSize_restrictTo [DecidableEq E] {S : Finset E} {u v : V}
    (p : ProofTree G u v) (hS : p.usedEdges ⊆ S) :
    (p.restrictTo hS).treeSize = p.treeSize := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => exact ih _
  | trans _ _ ih₁ ih₂ => simp only [restrictTo, treeSize, ih₁, ih₂]

@[simp]
theorem isAcyclic_restrictTo [DecidableEq E] {S : Finset E} {u v : V}
    (p : ProofTree G u v) (hS : p.usedEdges ⊆ S) :
    (p.restrictTo hS).IsAcyclic ↔ p.IsAcyclic := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih =>
    simp only [restrictTo, IsAcyclic, usedEdges_restrictTo, ih]
  | trans _ _ ih₁ ih₂ =>
    simp only [restrictTo, IsAcyclic, ih₁, ih₂]

/-- If a congruence edge `e` with justification `(c₁, c₂)` occurs anywhere in a proof tree `p`,
then `p` contains a strictly smaller subproof of `(c₁, c₂)` with no larger `treeSize`,
strictly smaller `strictSize`, and subset `usedEdges`. -/
theorem exists_smaller_of_mem_usedEdges [DecidableEq E] {e : E} {c₁ c₂ : V}
    (hj : G.just e = .cong c₁ c₂) {u v : V} (p : ProofTree G u v) (he : e ∈ p.usedEdges) :
    ∃ sub : ProofTree G c₁ c₂,
      sub.nodeCount < p.nodeCount ∧
      sub.treeSize ≤ p.treeSize ∧
      sub.strictSize < p.strictSize ∧
      sub.usedEdges ⊆ p.usedEdges := by
  induction p with
  | refl _ => simp [usedEdges] at he
  | eqEdge e' _ hj' =>
    simp only [usedEdges, Finset.mem_singleton] at he
    subst he
    rw [hj] at hj'
    cases hj'
  | congEdge e' hl' hj' sub ih =>
    simp only [usedEdges, Finset.mem_insert] at he
    rcases he with rfl | hmem
    · rw [hj] at hj'
      injection hj' with hc₁ hc₂
      subst hc₁; subst hc₂
      exact ⟨sub, by simp [nodeCount], le_rfl, by simp [strictSize],
        Finset.subset_insert e sub.usedEdges⟩
    · obtain ⟨s, hnc, hts, hss, hsub⟩ := ih hmem
      exact ⟨s, by simp only [nodeCount]; omega, hts, by simp only [strictSize]; omega,
        hsub.trans (Finset.subset_insert e' sub.usedEdges)⟩
  | trans p₁ p₂ ih₁ ih₂ =>
    simp only [usedEdges, Finset.mem_union] at he
    rcases he with h₁ | h₂
    · obtain ⟨s, hnc, hts, hss, hsub⟩ := ih₁ h₁
      exact ⟨s, by simp only [nodeCount]; omega, by simp only [treeSize]; omega,
        by simp only [strictSize]; omega, hsub.trans Finset.subset_union_left⟩
    · obtain ⟨s, hnc, hts, hss, hsub⟩ := ih₂ h₂
      exact ⟨s, by simp only [nodeCount]; omega, by simp only [treeSize]; omega,
        by simp only [strictSize]; omega, hsub.trans Finset.subset_union_right⟩

/-- **Proof-tree pruning lemma**: every finite proof tree can be pruned to an acyclic proof tree
with no larger `treeSize`, `strictSize`, `nodeCount`, or `usedEdges`. -/
theorem exists_isAcyclic_le [DecidableEq E] {u v : V} (p : ProofTree G u v) :
    ∃ q : ProofTree G u v,
      q.IsAcyclic ∧ q.treeSize ≤ p.treeSize ∧ q.strictSize ≤ p.strictSize ∧
        q.nodeCount ≤ p.nodeCount ∧ q.usedEdges ⊆ p.usedEdges := by
  have aux : ∀ n {u v : V} (p : ProofTree G u v), p.nodeCount ≤ n →
      ∃ q : ProofTree G u v,
        q.IsAcyclic ∧ q.treeSize ≤ p.treeSize ∧ q.strictSize ≤ p.strictSize ∧
          q.nodeCount ≤ p.nodeCount ∧ q.usedEdges ⊆ p.usedEdges := by
    intro n
    induction n with
    | zero =>
      intro _ _ p h
      cases p <;> simp [nodeCount] at h
    | succ n ih =>
      intro u v p h
      cases p with
      | refl u => exact ⟨.refl u, trivial, le_rfl, le_rfl, le_rfl, Finset.Subset.rfl⟩
      | eqEdge e hl hj =>
        exact ⟨.eqEdge e hl hj, trivial, le_rfl, le_rfl, le_rfl, Finset.Subset.rfl⟩
      | trans p₁ p₂ =>
        simp only [nodeCount] at h
        obtain ⟨q₁, ha₁, ht₁, hs₁, hn₁, hu₁⟩ := ih p₁ (by omega)
        obtain ⟨q₂, ha₂, ht₂, hs₂, hn₂, hu₂⟩ := ih p₂ (by omega)
        exact ⟨.trans q₁ q₂, ⟨ha₁, ha₂⟩, by simp only [treeSize]; omega,
          by simp only [strictSize]; omega, by simp only [nodeCount]; omega,
          Finset.union_subset_union hu₁ hu₂⟩
      | congEdge e hl hj sub =>
        simp only [nodeCount] at h
        obtain ⟨sub', has, hts, hss, hns, hus⟩ := ih sub (by omega)
        by_cases he : e ∈ sub'.usedEdges
        · obtain ⟨sub'', hnc'', hts'', hss'', hus''⟩ :=
            exists_smaller_of_mem_usedEdges hj sub' he
          have hbound : (ProofTree.congEdge e hl hj sub'').nodeCount ≤ n := by
            simp only [nodeCount]; omega
          obtain ⟨q, haq, htq, hsq, hnq, huq⟩ := ih (.congEdge e hl hj sub'') hbound
          refine ⟨q, haq, htq.trans (hts''.trans hts), ?_, ?_, ?_⟩
          · simp only [strictSize] at hsq ⊢; omega
          · simp only [nodeCount] at hnq ⊢; omega
          · exact huq.trans (Finset.insert_subset_insert e (hus''.trans hus))
        · exact ⟨.congEdge e hl hj sub', ⟨he, has⟩, hts, by simp only [strictSize]; omega,
            by simp only [nodeCount]; omega, Finset.insert_subset_insert e hus⟩
  exact aux p.nodeCount p le_rfl

/-- An acyclic proof tree has congruence-nesting depth bounded by the number of distinct
congruence edges it uses. -/
theorem IsAcyclic.depth_le_card_usedCongEdges [DecidableEq E] {u v : V}
    {p : ProofTree G u v} (ha : p.IsAcyclic) :
    p.depth ≤ (p.usedEdges ∩ G.congEdges).card := by
  induction p with
  | refl _ => simp [depth]
  | eqEdge _ _ _ => simp [depth]
  | congEdge e hl hj sub ih =>
    rcases ha with ⟨hne, has⟩
    have hmem : e ∈ G.congEdges := CGraph.mem_congEdges.mpr ⟨hl.edge_mem, by simp [hj]⟩
    have hins : (insert e sub.usedEdges) ∩ G.congEdges =
        insert e (sub.usedEdges ∩ G.congEdges) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hxc⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hxc⟩
      · rintro (rfl | ⟨hx, hxc⟩)
        · exact ⟨Or.inl rfl, hmem⟩
        · exact ⟨Or.inr hx, hxc⟩
    have hnotin : e ∉ sub.usedEdges ∩ G.congEdges := fun h ↦ hne (Finset.mem_inter.mp h).1
    simp only [depth, usedEdges, hins, Finset.card_insert_of_notMem hnotin]
    have := ih has
    omega
  | trans p₁ p₂ ih₁ ih₂ =>
    rcases ha with ⟨ha₁, ha₂⟩
    have h₁ : p₁.depth ≤ ((p₁.usedEdges ∪ p₂.usedEdges) ∩ G.congEdges).card :=
      (ih₁ ha₁).trans (Finset.card_le_card
        (Finset.inter_subset_inter_right Finset.subset_union_left))
    have h₂ : p₂.depth ≤ ((p₁.usedEdges ∪ p₂.usedEdges) ∩ G.congEdges).card :=
      (ih₂ ha₂).trans (Finset.card_le_card
        (Finset.inter_subset_inter_right Finset.subset_union_right))
    exact max_le h₁ h₂

/-- Every acyclic proof tree has congruence depth at most `|C|` (`main.tex:1254-1257`). -/
theorem IsAcyclic.depth_le_card_congEdges [DecidableEq E] {u v : V}
    {p : ProofTree G u v} (ha : p.IsAcyclic) :
    p.depth ≤ G.congEdges.card :=
  ha.depth_le_card_usedCongEdges.trans (Finset.card_le_card Finset.inter_subset_right)

private theorem nodeCount_restrictTo [DecidableEq E] {S : Finset E} {u v : V}
    (p : ProofTree G u v) (hS : p.usedEdges ⊆ S) :
    (p.restrictTo hS).nodeCount = p.nodeCount := by
  induction p with
  | refl _ | eqEdge _ _ _ => rfl
  | congEdge _ _ _ _ ih => simp only [restrictTo, nodeCount, ih]
  | trans _ _ ih₁ ih₂ => simp only [restrictTo, nodeCount, ih₁, ih₂]

/-- Every acyclic proof tree witnesses `EConnected` (Definition 3). -/
theorem IsAcyclic.toEConnected [DecidableEq E] {u v : V} {p : ProofTree G u v}
    (ha : p.IsAcyclic) : G.EConnected u v := by
  have aux : ∀ n (H : CGraph V E) {a b : V} (q : ProofTree H a b),
      q.nodeCount ≤ n → q.IsAcyclic → H.EConnected a b := by
    intro n
    induction n with
    | zero =>
      intro H a b q hq
      cases q <;> simp [nodeCount] at hq
    | succ n ih' =>
      intro H a b q hq haq
      cases q with
      | refl a => exact H.eConnected_refl a
      | eqEdge e' hl' hj' =>
        exact H.eConnected_of_validEdge hl' (H.validEdge_of_eq hl'.edge_mem hj')
      | trans q₁ q₂ =>
        simp only [nodeCount] at hq
        exact (ih' H q₁ (by omega) haq.1).trans (ih' H q₂ (by omega) haq.2)
      | congEdge e' hl' hj' sub' =>
        simp only [nodeCount] at hq
        rcases haq with ⟨hne', has'⟩
        have hs' : sub'.usedEdges ⊆ (H.eraseEdge e').edges := by
          intro x hx
          rw [CGraph.eraseEdge_edges, Finset.mem_erase]
          exact ⟨fun hxe ↦ hne' (hxe ▸ hx), sub'.usedEdges_subset hx⟩
        have hnc : (sub'.restrictTo hs').nodeCount ≤ n := by
          rw [nodeCount_restrictTo]; omega
        have hc := ih' (H.eraseEdge e') (sub'.restrictTo hs') hnc
          ((sub'.isAcyclic_restrictTo hs').mpr has')
        exact H.eConnected_of_validEdge hl' ((H.validEdge_cong_iff hj').mpr ⟨hl'.edge_mem, hc⟩)
  exact aux p.nodeCount G p le_rfl ha

/-- Every proof tree (even before pruning) witnesses `EConnected`. -/
theorem toEConnected [DecidableEq E] {u v : V} (p : ProofTree G u v) : G.EConnected u v := by
  obtain ⟨q, ha, _, _, _, _⟩ := p.exists_isAcyclic_le
  exact ha.toEConnected

/-- The number of distinct non-congruence edges used in a proof tree is bounded by its `treeSize`
(`main.tex:1168-1172`). -/
theorem card_usedNonCongEdges_le_treeSize [DecidableEq E] {u v : V} (p : ProofTree G u v) :
    (p.usedEdges.filter (fun e ↦ !(G.just e).isCong)).card ≤ p.treeSize := by
  induction p with
  | refl _ => simp [usedEdges, treeSize]
  | eqEdge e _ _ =>
    simpa [usedEdges, treeSize] using
      Finset.card_filter_le ({e} : Finset E) (fun x ↦ !(G.just x).isCong)
  | congEdge e _ hj sub ih =>
    have hfilt : (insert e sub.usedEdges).filter (fun x ↦ !(G.just x).isCong) =
        sub.usedEdges.filter (fun x ↦ !(G.just x).isCong) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hnot⟩
        · simp [hj] at hnot
        · exact ⟨hx, hnot⟩
      · rintro ⟨hx, hnot⟩
        exact ⟨Or.inr hx, hnot⟩
    simpa only [usedEdges, treeSize, hfilt] using ih
  | trans p₁ p₂ ih₁ ih₂ =>
    calc ((p₁.usedEdges ∪ p₂.usedEdges).filter (fun e ↦ !(G.just e).isCong)).card
        = ((p₁.usedEdges.filter (fun e ↦ !(G.just e).isCong)) ∪
            (p₂.usedEdges.filter (fun e ↦ !(G.just e).isCong))).card := by
          rw [Finset.filter_union]
      _ ≤ (p₁.usedEdges.filter (fun e ↦ !(G.just e).isCong)).card +
            (p₂.usedEdges.filter (fun e ↦ !(G.just e).isCong)).card :=
          Finset.card_union_le _ _
      _ ≤ p₁.treeSize + p₂.treeSize := Nat.add_le_add ih₁ ih₂

/-- Every edge appearing in an acyclic proof tree is valid in `G.withEdges p.usedEdges`. -/
theorem IsAcyclic.validEdge_of_mem_usedEdges [DecidableEq E] {u v : V}
    {p : ProofTree G u v} (ha : p.IsAcyclic) {e : E} (he : e ∈ p.usedEdges) :
    (G.withEdges p.usedEdges).ValidEdge e := by
  induction p with
  | refl _ => simp [usedEdges] at he
  | eqEdge e' _ hj' =>
    simp only [usedEdges, Finset.mem_singleton] at he
    subst he
    exact (G.withEdges {e}).validEdge_of_eq (Finset.mem_singleton_self e) hj'
  | congEdge e' hl' hj' sub ih =>
    rcases ha with ⟨hne, has⟩
    simp only [usedEdges, Finset.mem_insert] at he ⊢
    rcases he with rfl | hmem
    · rw [CGraph.validEdge_cong_iff (G := G.withEdges (insert e sub.usedEdges)) hj']
      refine ⟨Finset.mem_insert_self e sub.usedEdges, ?_⟩
      have hsub : sub.usedEdges ⊆ ((G.withEdges (insert e sub.usedEdges)).eraseEdge e).edges := by
        intro x hx
        rw [CGraph.eraseEdge_edges, CGraph.withEdges_edges, Finset.mem_erase]
        exact ⟨fun hxe ↦ hne (hxe ▸ hx), Finset.mem_insert_of_mem hx⟩
      have hconn : (G.withEdges sub.usedEdges).EConnected _ _ :=
        ((sub.isAcyclic_restrictTo Finset.Subset.rfl).mpr has).toEConnected
      exact hconn.mono (CGraph.withEdges_edgeSubset_withEdges hsub)
    · exact (ih has hmem).mono
        (CGraph.withEdges_edgeSubset_withEdges (Finset.subset_insert e' sub.usedEdges))
  | trans p₁ p₂ ih₁ ih₂ =>
    simp only [usedEdges, Finset.mem_union] at he ⊢
    rcases he with h₁ | h₂
    · exact (ih₁ ha.1 h₁).mono
        (CGraph.withEdges_edgeSubset_withEdges Finset.subset_union_left)
    · exact (ih₂ ha.2 h₂).mono
        (CGraph.withEdges_edgeSubset_withEdges Finset.subset_union_right)

/-- Restricting `G` to the edges of an acyclic proof tree produces a valid sub-c-graph of `G`
e-connecting `u` and `v`. -/
theorem IsAcyclic.isSubCGraph_usedEdges [DecidableEq E] {u v : V}
    {p : ProofTree G u v} (ha : p.IsAcyclic) :
    (G.withEdges p.usedEdges).IsSubCGraph G ∧ (G.withEdges p.usedEdges).EConnected u v :=
  ⟨⟨CGraph.withEdges_edgeSubset p.usedEdges_subset,
      fun _ he ↦ ha.validEdge_of_mem_usedEdges he⟩,
   ((p.isAcyclic_restrictTo Finset.Subset.rfl).mpr ha).toEConnected⟩

/-- If `u ≠ v`, any proof tree of `u = v` has strictly positive `strictSize`. -/
theorem strictSize_pos_of_ne {u v : V} (p : ProofTree G u v) (hne : u ≠ v) :
    0 < p.strictSize := by
  classical
  induction p with
  | refl _ => exact (hne rfl).elim
  | eqEdge _ _ _ => simp [strictSize]
  | congEdge _ _ _ _ _ => simp [strictSize]
  | @trans a x b p₁ p₂ ih₁ ih₂ =>
    by_cases h : a = x
    · subst h; exact lt_of_lt_of_le (ih₂ hne) (Nat.le_add_left _ _)
    · exact lt_of_lt_of_le (ih₁ h) (Nat.le_add_right _ _)

end ProofTree

namespace CGraph

variable {V : Type u} {E : Type v}

/-- Every `EConnected` pair admits an acyclic proof tree. -/
theorem EConnected.exists_acyclic_proofTree [DecidableEq E] {G : CGraph V E} {u v : V}
    (h : G.EConnected u v) : ∃ p : ProofTree G u v, p.IsAcyclic := by
  have aux : ∀ n (G : CGraph V E), G.edges.card ≤ n → ∀ u v, G.EConnected u v →
      ∃ p : ProofTree G u v, p.IsAcyclic := by
    intro n
    induction n with
    | zero =>
      intro G hcard u v h
      rw [eConnected_iff_reflTransGen_validEdge] at h
      induction h with
      | refl => exact ⟨.refl u, trivial⟩
      | tail _ hstep _ =>
        rcases hstep with ⟨e, hl, _⟩
        have hpos := Finset.card_pos.mpr ⟨e, hl.1⟩
        omega
    | succ n ih =>
      intro G hcard u v h
      rw [eConnected_iff_reflTransGen_validEdge] at h
      induction h with
      | refl => exact ⟨.refl u, trivial⟩
      | tail _ hstep ihp =>
        obtain ⟨p₁, ha₁⟩ := ihp
        rcases hstep with ⟨e, hl, hv⟩
        cases hje : G.just e with
        | eq => exact ⟨.trans p₁ (.eqEdge e hl hje), ⟨ha₁, trivial⟩⟩
        | cong c₁ c₂ =>
          have hvc : (G.eraseEdge e).EConnected c₁ c₂ := ((G.validEdge_cong_iff hje).mp hv).2
          have hlt : (G.eraseEdge e).edges.card ≤ n := by
            simp only [eraseEdge_edges]
            have := Finset.card_erase_lt_of_mem hv.1
            omega
          obtain ⟨sub, has⟩ := ih (G.eraseEdge e) hlt c₁ c₂ hvc
          have hne : e ∉ (sub.map (G.eraseEdge_edgeSubset e)).usedEdges := by
            rw [ProofTree.usedEdges_map]
            intro hmem
            have := sub.usedEdges_subset hmem
            simp [eraseEdge] at this
          have has' : (sub.map (G.eraseEdge_edgeSubset e)).IsAcyclic := by
            clear hne hvc hlt hv hl hje ha₁ p₁ hcard
            induction sub with
            | refl _ | eqEdge _ _ _ => trivial
            | congEdge e' _ _ s ihs =>
              exact ⟨by rw [ProofTree.usedEdges_map]; exact has.1, ihs has.2⟩
            | trans _ _ ihs₁ ihs₂ => exact ⟨ihs₁ has.1, ihs₂ has.2⟩
          exact ⟨.trans p₁ (.congEdge e hl hje (sub.map (G.eraseEdge_edgeSubset e))),
            ⟨ha₁, ⟨hne, has'⟩⟩⟩
  exact aux G.edges.card G le_rfl u v h

/-- Equivalence between mutually recursive e-connectivity (Definitions 2–3) and existence of a
proof tree. -/
theorem eConnected_iff_nonempty_proofTree [DecidableEq E] (G : CGraph V E) (u v : V) :
    G.EConnected u v ↔ Nonempty (ProofTree G u v) :=
  ⟨fun h ↦ let ⟨p, _⟩ := h.exists_acyclic_proofTree; ⟨p⟩,
   fun ⟨p⟩ ↦ p.toEConnected⟩

/-- Bottom-up stratified e-connectivity up to `k` congruence layers (`main.tex:1209-1211`). -/
def StratifiedEConnected (G : CGraph V E) : ℕ → V → V → Prop
  | 0, u, v =>
    Relation.ReflTransGen (fun x y ↦ ∃ e, G.Links e x y ∧ G.just e = .eq) u v
  | k + 1, u, v =>
    Relation.ReflTransGen
      (fun x y ↦ ∃ e, G.Links e x y ∧
        match G.just e with
        | .eq => True
        | .cong c₁ c₂ => StratifiedEConnected G k c₁ c₂)
      u v

/-- `StratifiedEConnected G k u v` holds iff there is a proof tree of congruence depth `≤ k`. -/
theorem stratifiedEConnected_iff_exists_proofTree_depth_le (G : CGraph V E) (k : ℕ) (u v : V) :
    G.StratifiedEConnected k u v ↔ ∃ p : ProofTree G u v, p.depth ≤ k := by
  induction k generalizing u v with
  | zero =>
    constructor
    · intro h
      induction h with
      | refl => exact ⟨.refl u, le_rfl⟩
      | tail _ hstep ih =>
        obtain ⟨p, hp⟩ := ih
        rcases hstep with ⟨e, hl, hj⟩
        exact ⟨.trans p (.eqEdge e hl hj), by simp [ProofTree.depth, hp]⟩
    · rintro ⟨p, hp⟩
      induction p with
      | refl u => exact Relation.ReflTransGen.refl
      | eqEdge e hl hj => exact Relation.ReflTransGen.single ⟨e, hl, hj⟩
      | congEdge _ _ _ _ _ => simp [ProofTree.depth] at hp
      | trans p₁ p₂ ih₁ ih₂ =>
        simp only [ProofTree.depth, Nat.max_le] at hp
        exact (ih₁ hp.1).trans (ih₂ hp.2)
  | succ k ih =>
    constructor
    · intro h
      induction h with
      | refl => exact ⟨.refl u, Nat.zero_le _⟩
      | tail _ hstep ihp =>
        obtain ⟨p, hp⟩ := ihp
        rcases hstep with ⟨e, hl, hok⟩
        cases hje : G.just e with
        | eq =>
          exact ⟨.trans p (.eqEdge e hl hje), by simp [ProofTree.depth, hp]⟩
        | cong c₁ c₂ =>
          rw [hje] at hok
          obtain ⟨sub, hsub⟩ := (ih c₁ c₂).mp hok
          exact ⟨.trans p (.congEdge e hl hje sub),
            max_le hp (Nat.succ_le_succ hsub)⟩
    · rintro ⟨p, hp⟩
      induction p with
      | refl u => exact Relation.ReflTransGen.refl
      | eqEdge e hl hj => exact Relation.ReflTransGen.single ⟨e, hl, by simp [hj]⟩
      | congEdge e hl hj sub _ =>
        simp only [ProofTree.depth] at hp
        exact Relation.ReflTransGen.single ⟨e, hl, by
          simp only [hj]
          exact (ih _ _).mpr ⟨sub, by omega⟩⟩
      | trans p₁ p₂ ih₁ ih₂ =>
        simp only [ProofTree.depth, Nat.max_le] at hp
        exact (ih₁ hp.1).trans (ih₂ hp.2)

/-- E-connectivity coincides with bottom-up stratified connectivity at depth `|C|`. -/
theorem eConnected_iff_stratified [DecidableEq E] (G : CGraph V E) (u v : V) :
    G.EConnected u v ↔ G.StratifiedEConnected G.congEdges.card u v := by
  rw [eConnected_iff_nonempty_proofTree, stratifiedEConnected_iff_exists_proofTree_depth_le]
  constructor
  · rintro ⟨p⟩
    obtain ⟨q, ha, _, _, _, _⟩ := p.exists_isAcyclic_le
    exact ⟨q, ha.depth_le_card_congEdges⟩
  · rintro ⟨p, _⟩
    exact ⟨p⟩

/-- **Minimum tree size** of a proof of `s = t` in `G` (Definitions 7–8, `main.tex:1159-1186`),
with value `⊤` if `s` and `t` are not e-connected. -/
noncomputable def minTreeSize (G : CGraph V E) (s t : V) : ℕ∞ :=
  ⨅ (p : ProofTree G s t), (p.treeSize : ℕ∞)

/-- Minimum strict proof size of `s = t` in `G` (`⊤` if not e-connected). -/
noncomputable def minStrictSize (G : CGraph V E) (s t : V) : ℕ∞ :=
  ⨅ (p : ProofTree G s t), (p.strictSize : ℕ∞)

/-- Every proof tree upper-bounds `minTreeSize`. -/
theorem minTreeSize_le {G : CGraph V E} {s t : V} (p : ProofTree G s t) :
    G.minTreeSize s t ≤ (p.treeSize : ℕ∞) :=
  iInf_le _ p

@[simp]
theorem minTreeSize_self (G : CGraph V E) (u : V) : G.minTreeSize u u = 0 :=
  le_antisymm (by simpa using G.minTreeSize_le (.refl u)) zero_le

/-- Lower-bound characterization of `minTreeSize`. -/
theorem le_minTreeSize_iff {G : CGraph V E} {s t : V} {d : ℕ∞} :
    d ≤ G.minTreeSize s t ↔ ∀ p : ProofTree G s t, d ≤ (p.treeSize : ℕ∞) :=
  le_iInf_iff

/-- Every proof tree upper-bounds `minStrictSize`. -/
theorem minStrictSize_le {G : CGraph V E} {s t : V} (p : ProofTree G s t) :
    G.minStrictSize s t ≤ (p.strictSize : ℕ∞) :=
  iInf_le _ p

@[simp]
theorem minStrictSize_self (G : CGraph V E) (u : V) : G.minStrictSize u u = 0 :=
  le_antisymm (by simpa using G.minStrictSize_le (.refl u)) zero_le

/-- Lower-bound characterization of `minStrictSize`. -/
theorem le_minStrictSize_iff {G : CGraph V E} {s t : V} {d : ℕ∞} :
    d ≤ G.minStrictSize s t ↔ ∀ p : ProofTree G s t, d ≤ (p.strictSize : ℕ∞) :=
  le_iInf_iff

/-- Every valid sub-c-graph e-connecting `s` and `t` upper-bounds `minDagSize`. -/
theorem minDagSize_le [DecidableEq E] {G : CGraph V E} {S : Finset E} {s t : V}
    (hsub : (G.withEdges S).IsSubCGraph G) (hconn : (G.withEdges S).EConnected s t) :
    G.minDagSize s t ≤ ((G.withEdges S).dagSize : ℕ∞) :=
  iInf₂_le S ⟨hsub, hconn⟩

/-- Lower-bound characterization of `minDagSize`. -/
theorem le_minDagSize_iff [DecidableEq E] {G : CGraph V E} {s t : V} {d : ℕ∞} :
    d ≤ G.minDagSize s t ↔
      ∀ S : Finset E, (G.withEdges S).IsSubCGraph G → (G.withEdges S).EConnected s t →
        d ≤ ((G.withEdges S).dagSize : ℕ∞) := by
  rw [minDagSize]
  constructor
  · intro h S hsub hconn
    exact h.trans (iInf₂_le S ⟨hsub, hconn⟩)
  · intro h
    exact le_iInf fun S ↦ le_iInf fun ⟨hsub, hconn⟩ ↦ h S hsub hconn

/-- Minimum tree size is finite iff `s` and `t` are e-connected. -/
theorem minTreeSize_lt_top_iff [DecidableEq E] (G : CGraph V E) (s t : V) :
    G.minTreeSize s t < ⊤ ↔ G.EConnected s t := by
  rw [eConnected_iff_nonempty_proofTree, minTreeSize]
  constructor
  · intro h
    by_contra hne
    have : IsEmpty (ProofTree G s t) := not_nonempty_iff.mp hne
    simp at h
  · rintro ⟨p⟩
    exact lt_of_le_of_lt (iInf_le _ p) (WithTop.coe_lt_top p.treeSize)

/-- Minimum strict proof size is finite iff `s` and `t` are e-connected. -/
theorem minStrictSize_lt_top_iff [DecidableEq E] (G : CGraph V E) (s t : V) :
    G.minStrictSize s t < ⊤ ↔ G.EConnected s t := by
  rw [eConnected_iff_nonempty_proofTree, minStrictSize]
  constructor
  · intro h
    by_contra hne
    have : IsEmpty (ProofTree G s t) := not_nonempty_iff.mp hne
    simp at h
  · rintro ⟨p⟩
    exact lt_of_le_of_lt (iInf_le _ p) (WithTop.coe_lt_top p.strictSize)

/-- If `s` and `t` are e-connected, there exists an acyclic proof tree realizing `minTreeSize`. -/
theorem exists_proofTree_eq_minTreeSize [DecidableEq E] {G : CGraph V E} {s t : V}
    (h : G.EConnected s t) :
    ∃ p : ProofTree G s t, p.IsAcyclic ∧ (p.treeSize : ℕ∞) = G.minTreeSize s t := by
  classical
  have hne : Nonempty (ProofTree G s t) := (G.eConnected_iff_nonempty_proofTree s t).mp h
  let S : Set ℕ := {n | ∃ p : ProofTree G s t, p.treeSize = n}
  have hSne : S.Nonempty := let ⟨p⟩ := hne; ⟨p.treeSize, p, rfl⟩
  let m := Nat.find hSne
  obtain ⟨p₀, hp₀⟩ := Nat.find_spec hSne
  obtain ⟨p, ha, hle, _, _, _⟩ := p₀.exists_isAcyclic_le
  have hmin : ∀ q : ProofTree G s t, m ≤ q.treeSize := fun q ↦ Nat.find_min' hSne ⟨q, rfl⟩
  have hpeq : p.treeSize = m := le_antisymm (hle.trans_eq hp₀) (hmin p)
  refine ⟨p, ha, le_antisymm ?_ (iInf_le _ p)⟩
  rw [minTreeSize]
  refine le_iInf fun q ↦ ?_
  exact ENat.natCast_le_natCast.mpr (hpeq ▸ hmin q)

/-- If `s` and `t` are e-connected, there exists an acyclic proof tree realizing `minStrictSize`. -/
theorem exists_proofTree_eq_minStrictSize [DecidableEq E] {G : CGraph V E} {s t : V}
    (h : G.EConnected s t) :
    ∃ p : ProofTree G s t, p.IsAcyclic ∧ (p.strictSize : ℕ∞) = G.minStrictSize s t := by
  classical
  have hne : Nonempty (ProofTree G s t) := (G.eConnected_iff_nonempty_proofTree s t).mp h
  let S : Set ℕ := {n | ∃ p : ProofTree G s t, p.strictSize = n}
  have hSne : S.Nonempty := let ⟨p⟩ := hne; ⟨p.strictSize, p, rfl⟩
  let m := Nat.find hSne
  obtain ⟨p₀, hp₀⟩ := Nat.find_spec hSne
  obtain ⟨p, ha, _, hle, _, _⟩ := p₀.exists_isAcyclic_le
  have hmin : ∀ q : ProofTree G s t, m ≤ q.strictSize := fun q ↦ Nat.find_min' hSne ⟨q, rfl⟩
  have hpeq : p.strictSize = m := le_antisymm (hle.trans_eq hp₀) (hmin p)
  refine ⟨p, ha, le_antisymm ?_ (iInf_le _ p)⟩
  rw [minStrictSize]
  refine le_iInf fun q ↦ ?_
  exact ENat.natCast_le_natCast.mpr (hpeq ▸ hmin q)

/-- **Tree size upper-bounds DAG size** (`main.tex:1168-1172`): for every proof tree `p` of `u = v`,
the DAG size of the restricted sub-c-graph on `p.usedEdges` is at most `p.treeSize`. -/
theorem dagSize_withEdges_le_treeSize [DecidableEq E] {G : CGraph V E} {u v : V}
    (p : ProofTree G u v) :
    (G.withEdges p.usedEdges).dagSize ≤ p.treeSize :=
  p.card_usedNonCongEdges_le_treeSize

/-- Minimum DAG size is bounded above by minimum tree size (`main.tex:1168-1172`). -/
theorem minDagSize_le_minTreeSize [DecidableEq E] (G : CGraph V E) (s t : V) :
    G.minDagSize s t ≤ G.minTreeSize s t := by
  rw [minTreeSize]
  refine le_iInf fun p ↦ ?_
  obtain ⟨q, ha, hts, _, _, _⟩ := p.exists_isAcyclic_le
  have hsub := ha.isSubCGraph_usedEdges
  calc G.minDagSize s t
      ≤ ((G.withEdges q.usedEdges).dagSize : ℕ∞) := by
        rw [minDagSize]
        exact iInf₂_le q.usedEdges hsub
    _ ≤ (q.treeSize : ℕ∞) := ENat.natCast_le_natCast.mpr q.card_usedNonCongEdges_le_treeSize
    _ ≤ (p.treeSize : ℕ∞) := ENat.natCast_le_natCast.mpr hts

/-- Existence of a solution to the Minimum DAG Size Problem (Definition 6, `main.tex:1104-1108`)
whenever `s` and `t` are e-connected in `G`. -/
theorem exists_minDagSize [DecidableEq E] {G : CGraph V E} {s t : V} (h : G.EConnected s t) :
    ∃ G' : CGraph V E, G.IsMinDagSize G' s t := by
  classical
  obtain ⟨p, ha⟩ := h.exists_acyclic_proofTree
  let P : ℕ → Prop := fun k ↦ ∃ G' : CGraph V E, G'.IsSubCGraph G ∧ G'.EConnected s t ∧
    G'.dagSize = k
  have hex : ∃ k, P k :=
    ⟨(G.withEdges p.usedEdges).dagSize, G.withEdges p.usedEdges,
      ha.isSubCGraph_usedEdges.1, ha.isSubCGraph_usedEdges.2, rfl⟩
  obtain ⟨G', hsub, hconn, hcard⟩ := Nat.find_spec hex
  refine ⟨G', hsub, hconn, fun G'' hsub'' hconn'' ↦ ?_⟩
  rw [hcard]
  exact Nat.find_min' hex ⟨G'', hsub'', hconn'', rfl⟩

/-- The valid-edge restriction of a c-graph preserves e-connectivity and is a valid c-graph. -/
theorem exists_validRestriction [DecidableEq E] (G : CGraph V E) :
    ∃ G' : CGraph V E, G'.IsSubCGraph G ∧ ∀ u v, G'.EConnected u v ↔ G.EConnected u v := by
  classical
  let S : Finset E := G.edges.filter (fun e ↦ G.ValidEdge e)
  refine ⟨G.withEdges S, ⟨withEdges_edgeSubset (Finset.filter_subset _ _), ?_⟩, ?_⟩
  · intro e he
    have he' : e ∈ G.edges ∧ G.ValidEdge e := Finset.mem_filter.mp he
    have hval := he'.2
    cases hje : G.just e with
    | eq => exact (G.withEdges S).validEdge_of_eq he hje
    | cong c₁ c₂ =>
      rw [validEdge_cong_iff (G := G) hje] at hval
      rw [validEdge_cong_iff (G := G.withEdges S) hje]
      refine ⟨he, ?_⟩
      obtain ⟨p, ha⟩ := hval.2.exists_acyclic_proofTree
      have hpS : p.usedEdges ⊆ ((G.withEdges S).eraseEdge e).edges := by
        intro x hx
        have hxmem := p.usedEdges_subset hx
        rw [eraseEdge_edges, Finset.mem_erase] at hxmem
        rw [eraseEdge_edges, withEdges_edges, Finset.mem_erase]
        refine ⟨hxmem.1, Finset.mem_filter.mpr ⟨hxmem.2, ?_⟩⟩
        have hvx := ha.validEdge_of_mem_usedEdges hx
        exact hvx.mono ((withEdges_edgeSubset p.usedEdges_subset).trans (G.eraseEdge_edgeSubset e))
      let hp' := p.map (G.eraseEdge_edgeSubset e)
      have hpS' : hp'.usedEdges ⊆ ((G.withEdges S).eraseEdge e).edges := by
        rw [ProofTree.usedEdges_map]
        exact hpS
      exact (hp'.restrictTo hpS').toEConnected
  · intro u v
    constructor
    · exact fun h ↦ h.mono (withEdges_edgeSubset (Finset.filter_subset _ _))
    · intro h
      obtain ⟨p, ha⟩ := h.exists_acyclic_proofTree
      have hpS : p.usedEdges ⊆ S := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨p.usedEdges_subset hx,
          (ha.validEdge_of_mem_usedEdges hx).mono (withEdges_edgeSubset p.usedEdges_subset)⟩
      exact (p.restrictTo hpS).toEConnected

end CGraph

end Papers.arxiv_2209_03398
