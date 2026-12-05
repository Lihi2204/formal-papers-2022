module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Castanho, Mário Pereira,
   "Auto-active Verification of Graph Algorithms, Written in OCaml", arXiv:2207.09854,
   https://arxiv.org/abs/2207.09854. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09854.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Verified Graph Data Structures: Persistent Labeled Graph and Imperative Unlabeled Digraph

This module formalizes the two graph data structures verified in Section 4.1 (and Appendix A)
of Daniel Castanho and Mário Pereira, *Auto-active Verification of Graph Algorithms, Written in
OCaml* (`arXiv:2207.09854`):

1. `PersistentLabeledGraph` (`persistent_labeled_graph.ml`, §4.1, `main.tex:443-525`): an
   undirected, edge-labeled persistent multigraph (allowing parallel edges with distinct labels)
   maintaining vertex-domain closure and edge-symmetry invariants.
2. `ImperativeUnlabeledDigraph` (`imperative_unlabeled_digraph.ml`, §1 & §4,
   `main.tex:304, 425-427, 833-865`): a directed, unlabeled graph whose state transitions model
   the imperative hash-table implementation while preserving domain closure.

Both structures instantiate the abstract functor interface `GraphOps` (`T`, `main.tex:563-579`),
witnessing OCamlgraph's separation between graph data structures and graph algorithms.

## Main definitions

* `PersistentLabeledGraph`: undirected labeled persistent graph with closure and symmetry
  invariants (`main.tex:492-498`), plus operations `empty`, `isEmpty`, `nbVertex`, `memVertex`,
  `memEdgeE`, `memEdge`, `addVertex`, `addEdgeE`, `addEdge`, `removeEdgeE`, `removeEdge`,
  `removeVertex`, `succEList`, `findAllEdges`, `toDigraph`, `toGraphModel`, and
  `persistentLabeledGraphOps`.
* `ImperativeUnlabeledDigraph`: directed unlabeled graph with closure invariant, plus
  state-transition operations `empty`, `clear`, `isEmpty`, `nbVertex`, `memVertex`, `memEdge`,
  `addVertex`, `addEdge`, `removeEdge`, `removeVertex`, `toDigraph`, `toGraphModel`, and
  `imperativeDigraphOps`.

## Main results

* `PersistentLabeledGraph.mem_dom_of_mem_succEList`,
  `PersistentLabeledGraph.mem_findAllEdges_iff`,
  `PersistentLabeledGraph.endpoints_mem_dom_of_mem_findAllEdges`: verification of
  `find_all_edges` and the successor-membership invariant highlighted in §4.1 / Figure 2
  (`main.tex:507-508`).
* Functional specifications of every persistent and imperative graph operation, and verified
  `GraphOps` instantiations (`persistentLabeledGraphOps`, `imperativeDigraphOps`).
-/

public section

namespace Papers.arxiv_2207_09854

/-! ### Section 4.1: Persistent Labeled Undirected Graph (`main.tex:492-515`) -/

/-- Persistent undirected graph with labeled edges (`main.tex:492-498`).
Parallel edges between the same endpoints are permitted provided their labels differ.
The invariants match the GOSPEL record invariant verbatim: every neighbor `(v₂, l)` in
`adj v₁` (for `v₁ ∈ dom`) satisfies `v₂ ∈ dom` and `(v₁, l) ∈ adj v₂`. -/
@[ext]
structure PersistentLabeledGraph (V E : Type*) where
  /-- Finite set of vertices in the graph (`self.HM.dom`). -/
  dom : Finset V
  /-- Adjacency set of `(neighbor, label)` pairs for each vertex (`self.HM.view v`). -/
  adj : V → Finset (V × E)
  /-- Vertices outside `dom` have empty adjacency sets. -/
  adj_eq_empty_of_not_mem : ∀ {v}, v ∉ dom → adj v = ∅
  /-- Domain-closure invariant (`main.tex:496`). -/
  mem_dom_of_mem_adj : ∀ {v₁ v₂ l}, v₁ ∈ dom → (v₂, l) ∈ adj v₁ → v₂ ∈ dom
  /-- Undirected symmetry invariant (`main.tex:497`). -/
  symm_adj : ∀ {v₁ v₂ l}, v₁ ∈ dom → (v₂, l) ∈ adj v₁ → (v₁, l) ∈ adj v₂

namespace PersistentLabeledGraph

variable {V E : Type*}

/-- Any vertex with a nonempty adjacency entry belongs to `dom`. -/
theorem mem_dom_of_adj_mem (g : PersistentLabeledGraph V E) {v₁ v₂ : V} {l : E}
    (h : (v₂, l) ∈ g.adj v₁) : v₁ ∈ g.dom := by
  by_contra hnot
  rw [g.adj_eq_empty_of_not_mem hnot] at h
  exact Finset.notMem_empty _ h

/-- Bidirectional symmetry of labeled edges in a `PersistentLabeledGraph`. -/
theorem mem_adj_symm_iff (g : PersistentLabeledGraph V E) (v₁ v₂ : V) (l : E) :
    (v₂, l) ∈ g.adj v₁ ↔ (v₁, l) ∈ g.adj v₂ := by
  constructor
  · intro h
    exact g.symm_adj (g.mem_dom_of_adj_mem h) h
  · intro h
    exact g.symm_adj (g.mem_dom_of_adj_mem h) h

/-- Empty persistent labeled graph. -/
def empty : PersistentLabeledGraph V E where
  dom := ∅
  adj _ := ∅
  adj_eq_empty_of_not_mem _ := rfl
  mem_dom_of_mem_adj h := absurd h (Finset.notMem_empty _)
  symm_adj h := absurd h (Finset.notMem_empty _)

/-- `empty.dom = ∅`. -/
@[simp]
theorem empty_dom : (empty : PersistentLabeledGraph V E).dom = ∅ := by rfl

/-- `empty.adj v = ∅`. -/
@[simp]
theorem empty_adj (v : V) : (empty : PersistentLabeledGraph V E).adj v = ∅ := by rfl

/-- Number of vertices in the graph. -/
def nbVertex (g : PersistentLabeledGraph V E) : ℕ := g.dom.card

/-- Boolean emptiness check. -/
def isEmpty (g : PersistentLabeledGraph V E) : Bool :=
  decide (g.dom.card = 0)

/-- `isEmpty g = true ↔ g.dom = ∅`. -/
theorem isEmpty_eq_true_iff (g : PersistentLabeledGraph V E) :
    g.isEmpty = true ↔ g.dom = ∅ := by
  simp [isEmpty, Finset.card_eq_zero]

/-- Underlying Mathlib `Digraph V` obtained by forgetting edge labels. -/
def toDigraph (g : PersistentLabeledGraph V E) : Digraph V where
  Adj v₁ v₂ := ∃ l, (v₂, l) ∈ g.adj v₁

/-- The underlying digraph of a `PersistentLabeledGraph` is symmetric. -/
theorem toDigraph_adj_symm (g : PersistentLabeledGraph V E) {v₁ v₂ : V}
    (h : g.toDigraph.Adj v₁ v₂) : g.toDigraph.Adj v₂ v₁ := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, (g.mem_adj_symm_iff v₁ v₂ l).mp hl⟩

/-- Conversion of a `PersistentLabeledGraph` to the abstract GOSPEL `GraphModel`. -/
def toGraphModel [DecidableEq V] (g : PersistentLabeledGraph V E) : GraphModel V where
  isDirected := false
  dom := g.dom
  suc v := (g.adj v).image Prod.fst
  mem_dom_of_mem_suc hv₁ hv₂ := by
    obtain ⟨⟨w, l⟩, hmem, rfl⟩ := Finset.mem_image.mp hv₂
    exact g.mem_dom_of_mem_adj hv₁ hmem

/-- Domain of `g.toGraphModel` equals `g.dom`. -/
@[simp]
theorem toGraphModel_dom [DecidableEq V] (g : PersistentLabeledGraph V E) :
    g.toGraphModel.dom = g.dom := by rfl

/-- Edges in `g.toGraphModel` correspond to labeled edges in `g.adj`. -/
theorem toGraphModel_edge_iff [DecidableEq V] (g : PersistentLabeledGraph V E) (v₁ v₂ : V) :
    g.toGraphModel.Edge v₁ v₂ ↔ ∃ l, (v₂, l) ∈ g.adj v₁ := by
  rw [GraphModel.edge_iff]
  simp only [toGraphModel, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨w, l, hmem, rfl⟩
    exact ⟨l, hmem⟩
  · rintro ⟨l, hmem⟩
    exact ⟨v₂, l, hmem, rfl⟩

/-- Boolean vertex membership test. -/
def memVertex [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) : Bool :=
  decide (v ∈ g.dom)

/-- Specification of `memVertex`. -/
theorem memVertex_eq_true_iff [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) :
    g.memVertex v = true ↔ v ∈ g.dom := by
  simp [memVertex]

/-- Boolean labeled-edge membership test (`mem_edge_e`). -/
def memEdgeE [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) : Bool :=
  decide ((v₂, l) ∈ g.adj v₁)

/-- Specification of `memEdgeE`. -/
theorem memEdgeE_eq_true_iff [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) :
    g.memEdgeE v₁ l v₂ = true ↔ (v₂, l) ∈ g.adj v₁ := by
  simp [memEdgeE]

/-- Undirected symmetry of `memEdgeE`. -/
theorem memEdgeE_symm [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) :
    g.memEdgeE v₁ l v₂ = g.memEdgeE v₂ l v₁ := by
  apply Bool.eq_iff_iff.mpr
  rw [memEdgeE_eq_true_iff, memEdgeE_eq_true_iff, mem_adj_symm_iff]

/-- Boolean unlabeled-edge membership test (`mem_edge`). -/
def memEdge [DecidableEq V] (g : PersistentLabeledGraph V E) (v₁ v₂ : V) : Bool :=
  decide (v₂ ∈ (g.adj v₁).image Prod.fst)

/-- Specification of `memEdge`. -/
theorem memEdge_eq_true_iff [DecidableEq V] (g : PersistentLabeledGraph V E) (v₁ v₂ : V) :
    g.memEdge v₁ v₂ = true ↔ ∃ l, (v₂, l) ∈ g.adj v₁ := by
  simp only [memEdge, decide_eq_true_eq, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨w, l, hmem, rfl⟩
    exact ⟨l, hmem⟩
  · rintro ⟨l, hmem⟩
    exact ⟨v₂, l, hmem, rfl⟩

/-- Undirected symmetry of `memEdge`. -/
theorem memEdge_symm [DecidableEq V] (g : PersistentLabeledGraph V E) (v₁ v₂ : V) :
    g.memEdge v₁ v₂ = g.memEdge v₂ v₁ := by
  apply Bool.eq_iff_iff.mpr
  rw [memEdge_eq_true_iff, memEdge_eq_true_iff]
  constructor <;> rintro ⟨l, hl⟩ <;> exact ⟨l, (g.mem_adj_symm_iff _ _ l).mp hl⟩

/-- Persistent insertion of a vertex (`add_vertex`). -/
def addVertex [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) :
    PersistentLabeledGraph V E where
  dom := insert v g.dom
  adj := g.adj
  adj_eq_empty_of_not_mem h := g.adj_eq_empty_of_not_mem fun hv => h (Finset.mem_insert_of_mem hv)
  mem_dom_of_mem_adj _ hmem :=
    Finset.mem_insert_of_mem (g.mem_dom_of_mem_adj (g.mem_dom_of_adj_mem hmem) hmem)
  symm_adj _ hmem := g.symm_adj (g.mem_dom_of_adj_mem hmem) hmem

/-- `addVertex` inserts `v` into `dom`. -/
@[simp]
theorem addVertex_dom [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) :
    (g.addVertex v).dom = insert v g.dom := by rfl

/-- `addVertex` preserves all adjacency sets. -/
@[simp]
theorem addVertex_adj [DecidableEq V] (g : PersistentLabeledGraph V E) (v u : V) :
    (g.addVertex v).adj u = g.adj u := by rfl

private def addEdgeEAdj [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ u : V) : Finset (V × E) :=
  let s₁ := if u = v₁ then insert (v₂, l) (g.adj u) else g.adj u
  if u = v₂ then insert (v₁, l) s₁ else s₁

private theorem mem_addEdgeEAdj_iff [DecidableEq V] [DecidableEq E]
    (g : PersistentLabeledGraph V E) (v₁ : V) (l : E) (v₂ u w : V) (l' : E) :
    (w, l') ∈ addEdgeEAdj g v₁ l v₂ u ↔
      (w, l') ∈ g.adj u ∨ (u = v₁ ∧ w = v₂ ∧ l' = l) ∨ (u = v₂ ∧ w = v₁ ∧ l' = l) := by
  dsimp only [addEdgeEAdj]
  split_ifs <;> simp_all [Prod.mk.injEq] <;> grind

/-- Persistent insertion of an undirected labeled edge `(v₁, l, v₂)` (`add_edge_e`), adding
both endpoints to `dom` if not already present. -/
def addEdgeE [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) : PersistentLabeledGraph V E where
  dom := insert v₁ (insert v₂ g.dom)
  adj := addEdgeEAdj g v₁ l v₂
  adj_eq_empty_of_not_mem {u} hu := by
    have hu₁ : u ≠ v₁ := fun h => hu (h.symm ▸ Finset.mem_insert_self v₁ _)
    have hu₂ : u ≠ v₂ := fun h =>
      hu (Finset.mem_insert_of_mem (h.symm ▸ Finset.mem_insert_self v₂ _))
    have hud : u ∉ g.dom := fun h =>
      hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    simp [addEdgeEAdj, hu₁, hu₂, g.adj_eq_empty_of_not_mem hud]
  mem_dom_of_mem_adj {u w l'} _ hmem := by
    rw [mem_addEdgeEAdj_iff] at hmem
    rcases hmem with horig | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (g.mem_dom_of_mem_adj (g.mem_dom_of_adj_mem horig) horig))
    · simp [hw]
    · simp [hw]
  symm_adj {u w l'} _ hmem := by
    rw [mem_addEdgeEAdj_iff] at hmem ⊢
    rcases hmem with horig | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ((g.mem_adj_symm_iff u w l').mp horig)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

/-- `addEdgeE` adds both endpoints to `dom`. -/
@[simp]
theorem addEdgeE_dom [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) :
    (g.addEdgeE v₁ l v₂).dom = insert v₁ (insert v₂ g.dom) := by rfl

/-- Exact adjacency characterization of `addEdgeE`. -/
theorem mem_adj_addEdgeE_iff [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ u w : V) (l' : E) :
    (w, l') ∈ (g.addEdgeE v₁ l v₂).adj u ↔
      (w, l') ∈ g.adj u ∨ (u = v₁ ∧ w = v₂ ∧ l' = l) ∨ (u = v₂ ∧ w = v₁ ∧ l' = l) :=
  mem_addEdgeEAdj_iff g v₁ l v₂ u w l'

/-- Persistent insertion of an edge using `ORDERED_TYPE_DFT.default` (`add_edge`). -/
def addEdge [DecidableEq V] [DecidableEq E] (cE : OrderedTypeDft E)
    (g : PersistentLabeledGraph V E) (v₁ v₂ : V) : PersistentLabeledGraph V E :=
  g.addEdgeE v₁ cE.default v₂

private def removeEdgeEAdj [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ u : V) : Finset (V × E) :=
  let s₁ := if u = v₁ then (g.adj u).erase (v₂, l) else g.adj u
  if u = v₂ then s₁.erase (v₁, l) else s₁

private theorem mem_removeEdgeEAdj_iff [DecidableEq V] [DecidableEq E]
    (g : PersistentLabeledGraph V E) (v₁ : V) (l : E) (v₂ u w : V) (l' : E) :
    (w, l') ∈ removeEdgeEAdj g v₁ l v₂ u ↔
      (w, l') ∈ g.adj u ∧ ¬ (u = v₁ ∧ w = v₂ ∧ l' = l) ∧ ¬ (u = v₂ ∧ w = v₁ ∧ l' = l) := by
  dsimp only [removeEdgeEAdj]
  split_ifs <;> simp_all [Prod.mk.injEq] <;> grind

/-- Persistent removal of a single labeled edge `(v₁, l, v₂)` (`remove_edge_e`). -/
def removeEdgeE [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ : V) : PersistentLabeledGraph V E where
  dom := g.dom
  adj := removeEdgeEAdj g v₁ l v₂
  adj_eq_empty_of_not_mem {u} hu := by
    have h0 := g.adj_eq_empty_of_not_mem hu
    dsimp only [removeEdgeEAdj]
    split_ifs <;> simp [h0]
  mem_dom_of_mem_adj {u w l'} hu hmem := by
    rw [mem_removeEdgeEAdj_iff] at hmem
    exact g.mem_dom_of_mem_adj hu hmem.1
  symm_adj {u w l'} hu hmem := by
    rw [mem_removeEdgeEAdj_iff] at hmem ⊢
    refine ⟨g.symm_adj hu hmem.1, ?_, ?_⟩ <;> grind

/-- Exact adjacency characterization of `removeEdgeE`. -/
theorem mem_adj_removeEdgeE_iff [DecidableEq V] [DecidableEq E] (g : PersistentLabeledGraph V E)
    (v₁ : V) (l : E) (v₂ u w : V) (l' : E) :
    (w, l') ∈ (g.removeEdgeE v₁ l v₂).adj u ↔
      (w, l') ∈ g.adj u ∧ ¬ (u = v₁ ∧ w = v₂ ∧ l' = l) ∧ ¬ (u = v₂ ∧ w = v₁ ∧ l' = l) :=
  mem_removeEdgeEAdj_iff g v₁ l v₂ u w l'

/-- Persistent removal of all edges between `v₁` and `v₂` regardless of label (`remove_edge`). -/
def removeEdge [DecidableEq V] (g : PersistentLabeledGraph V E)
    (v₁ v₂ : V) : PersistentLabeledGraph V E where
  dom := g.dom
  adj u := (g.adj u).filter fun p => ¬ ((u = v₁ ∧ p.1 = v₂) ∨ (u = v₂ ∧ p.1 = v₁))
  adj_eq_empty_of_not_mem {u} hu := by
    simp [g.adj_eq_empty_of_not_mem hu]
  mem_dom_of_mem_adj {u w l'} hu hmem := by
    rw [Finset.mem_filter] at hmem
    exact g.mem_dom_of_mem_adj hu hmem.1
  symm_adj {u w l'} hu hmem := by
    rw [Finset.mem_filter] at hmem ⊢
    refine ⟨g.symm_adj hu hmem.1, ?_⟩
    grind

/-- Exact adjacency characterization of `removeEdge`. -/
theorem mem_adj_removeEdge_iff [DecidableEq V] (g : PersistentLabeledGraph V E)
    (v₁ v₂ u w : V) (l' : E) :
    (w, l') ∈ (g.removeEdge v₁ v₂).adj u ↔
      (w, l') ∈ g.adj u ∧ ¬ (u = v₁ ∧ w = v₂) ∧ ¬ (u = v₂ ∧ w = v₁) := by
  simp only [removeEdge, Finset.mem_filter]
  tauto

/-- Persistent removal of a vertex and all incident edges (`remove_vertex`). -/
def removeVertex [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) :
    PersistentLabeledGraph V E where
  dom := g.dom.erase v
  adj u := if u = v then ∅ else (g.adj u).filter fun p => p.1 ≠ v
  adj_eq_empty_of_not_mem {u} hu := by
    by_cases huv : u = v
    · simp [huv]
    · have hud : u ∉ g.dom := fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)
      simp [huv, g.adj_eq_empty_of_not_mem hud]
  mem_dom_of_mem_adj {u w l'} hu hmem := by
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hud : u ∈ g.dom := (Finset.mem_erase.mp hu).2
    simp only [huv, ↓reduceIte, Finset.mem_filter] at hmem
    exact Finset.mem_erase.mpr ⟨hmem.2, g.mem_dom_of_mem_adj hud hmem.1⟩
  symm_adj {u w l'} hu hmem := by
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hud : u ∈ g.dom := (Finset.mem_erase.mp hu).2
    simp only [huv, ↓reduceIte, Finset.mem_filter] at hmem
    have hwv : w ≠ v := hmem.2
    simp only [hwv, ↓reduceIte, Finset.mem_filter]
    exact ⟨g.symm_adj hud hmem.1, huv⟩

/-- `removeVertex` erases `v` from `dom`. -/
@[simp]
theorem removeVertex_dom [DecidableEq V] (g : PersistentLabeledGraph V E) (v : V) :
    (g.removeVertex v).dom = g.dom.erase v := by rfl

/-- Exact adjacency characterization of `removeVertex`. -/
theorem mem_adj_removeVertex_iff [DecidableEq V] (g : PersistentLabeledGraph V E)
    (v u w : V) (l' : E) :
    (w, l') ∈ (g.removeVertex v).adj u ↔ (w, l') ∈ g.adj u ∧ u ≠ v ∧ w ≠ v := by
  dsimp only [removeVertex]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv]

/-- List of outgoing `(neighbor, label)` pairs corresponding to `S.elements (HM.find v₁ g.self)`
(`main.tex:507-508`). -/
noncomputable def succEList (g : PersistentLabeledGraph V E) (v₁ : V) : List (V × E) :=
  (g.adj v₁).toList

/-- Verification of the successor-membership lemma highlighted in §4.1 / Figure 2
(`main.tex:507-508`): every `(v₂, l)` in `S.elements (HM.find v₁ g.self)` has `v₂ ∈ g.dom`
and the symmetric back-edge `(v₁, l) ∈ g.adj v₂`. -/
theorem mem_dom_of_mem_succEList (g : PersistentLabeledGraph V E) {v₁ : V} (hv₁ : v₁ ∈ g.dom)
    {e : V × E} (he : e ∈ g.succEList v₁) :
    e.1 ∈ g.dom ∧ (v₁, e.2) ∈ g.adj e.1 := by
  have hmem : (e.1, e.2) ∈ g.adj v₁ := by
    simpa [succEList] using he
  exact ⟨g.mem_dom_of_mem_adj hv₁ hmem, g.symm_adj hv₁ hmem⟩

/-- `find_all_edges` (`main.tex:507-508`): returns all edges `(v₁, l, v₂)` from `v₁` to `v₂`
present in `g`. -/
noncomputable def findAllEdges [DecidableEq V] (g : PersistentLabeledGraph V E) (v₁ v₂ : V) :
    List (V × E × V) :=
  ((g.succEList v₁).filter fun p => decide (p.1 = v₂)).map fun p => (v₁, p.2, v₂)

/-- Exact specification of `findAllEdges`. -/
theorem mem_findAllEdges_iff [DecidableEq V] (g : PersistentLabeledGraph V E)
    (v₁ v₂ : V) (e : V × E × V) :
    e ∈ g.findAllEdges v₁ v₂ ↔ e.1 = v₁ ∧ e.2.2 = v₂ ∧ (v₂, e.2.1) ∈ g.adj v₁ := by
  rcases e with ⟨a, l, b⟩
  simp only [findAllEdges, succEList, List.mem_map, List.mem_filter, Finset.mem_toList,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨w, l'⟩, ⟨hmem, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, hmem⟩
  · rintro ⟨rfl, rfl, hmem⟩
    exact ⟨(b, l), ⟨hmem, rfl⟩, rfl, rfl, rfl⟩

/-- Both endpoints of any edge returned by `findAllEdges` belong to `g.dom`
(`main.tex:507-508`). -/
theorem endpoints_mem_dom_of_mem_findAllEdges [DecidableEq V] (g : PersistentLabeledGraph V E)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ g.dom) {e : V × E × V} (he : e ∈ g.findAllEdges v₁ v₂) :
    e.1 ∈ g.dom ∧ e.2.2 ∈ g.dom := by
  rcases (g.mem_findAllEdges_iff v₁ v₂ e).mp he with ⟨h1, h2, hmem⟩
  exact ⟨h1 ▸ hv₁, h2 ▸ g.mem_dom_of_mem_adj hv₁ hmem⟩

/-- Instantiation of the abstract functor interface `GraphOps` (`T`, `main.tex:563-579`)
for `PersistentLabeledGraph`. -/
noncomputable def persistentLabeledGraphOps (cV : Comparable V) :
    GraphOps V (PersistentLabeledGraph V E) :=
  let : DecidableEq V := cV.toDecidableEq
  { isDirected := false
    vertex := cV
    model := fun g => g.toGraphModel
    is_directed_eq := fun _ => rfl
    succ := fun g v => (g.succEList v).map Prod.fst
    mem_succ_iff := fun g v _ v' => by
      simp only [succEList, List.mem_map, Finset.mem_toList, toGraphModel, Finset.mem_image]
    all := fun g => g.dom.toList
    mem_all_iff := fun g v => by
      simp [toGraphModel] }

/-- Domain of the model induced by `persistentLabeledGraphOps`. -/
@[simp]
theorem persistentLabeledGraphOps_model_dom (cV : Comparable V) (g : PersistentLabeledGraph V E) :
    ((persistentLabeledGraphOps (E := E) cV).model g).dom = g.dom := by
  rfl

/-- Edge relation of the model induced by `persistentLabeledGraphOps`. -/
theorem persistentLabeledGraphOps_model_edge_iff (cV : Comparable V)
    (g : PersistentLabeledGraph V E) (v₁ v₂ : V) :
    ((persistentLabeledGraphOps (E := E) cV).model g).Edge v₁ v₂ ↔ ∃ l, (v₂, l) ∈ g.adj v₁ := by
  let : DecidableEq V := cV.toDecidableEq
  exact g.toGraphModel_edge_iff v₁ v₂

end PersistentLabeledGraph

/-! ### Section 1 & 4: Imperative Unlabeled Digraph (`main.tex:304, 425-427, 833-865`) -/

/-- State model of the imperative unlabeled directed graph (`imperative_unlabeled_digraph.ml`,
`main.tex:304, 425-427, 833-865`): finite vertex domain `dom`, adjacency sets `adj`, and
domain-closure invariant. -/
@[ext]
structure ImperativeUnlabeledDigraph (V : Type*) where
  /-- Finite set of vertices belonging to the digraph. -/
  dom : Finset V
  /-- Outgoing adjacency set of each vertex. -/
  adj : V → Finset V
  /-- Vertices outside `dom` have empty adjacency sets. -/
  adj_eq_empty_of_not_mem : ∀ {v}, v ∉ dom → adj v = ∅
  /-- Domain-closure invariant: every successor of a vertex in `dom` belongs to `dom`. -/
  mem_dom_of_mem_adj : ∀ {v₁ v₂}, v₁ ∈ dom → v₂ ∈ adj v₁ → v₂ ∈ dom

namespace ImperativeUnlabeledDigraph

variable {V : Type*}

/-- Any vertex with an outgoing edge belongs to `dom`. -/
theorem mem_dom_of_adj_mem (g : ImperativeUnlabeledDigraph V) {v₁ v₂ : V}
    (h : v₂ ∈ g.adj v₁) : v₁ ∈ g.dom := by
  by_contra hnot
  rw [g.adj_eq_empty_of_not_mem hnot] at h
  exact Finset.notMem_empty _ h

/-- Empty imperative unlabeled digraph (`create`). -/
def empty : ImperativeUnlabeledDigraph V where
  dom := ∅
  adj _ := ∅
  adj_eq_empty_of_not_mem _ := rfl
  mem_dom_of_mem_adj h := absurd h (Finset.notMem_empty _)

/-- `empty.dom = ∅`. -/
@[simp]
theorem empty_dom : (empty : ImperativeUnlabeledDigraph V).dom = ∅ := by rfl

/-- `empty.adj v = ∅`. -/
@[simp]
theorem empty_adj (v : V) : (empty : ImperativeUnlabeledDigraph V).adj v = ∅ := by rfl

/-- Clearing a digraph resets it to `empty` (`clear`). -/
def clear (_g : ImperativeUnlabeledDigraph V) : ImperativeUnlabeledDigraph V := empty

/-- Number of vertices (`nb_vertex`). -/
def nbVertex (g : ImperativeUnlabeledDigraph V) : ℕ := g.dom.card

/-- Emptiness test (`is_empty`). -/
def isEmpty (g : ImperativeUnlabeledDigraph V) : Bool :=
  decide (g.dom.card = 0)

/-- `isEmpty g = true ↔ g.dom = ∅`. -/
theorem isEmpty_eq_true_iff (g : ImperativeUnlabeledDigraph V) :
    g.isEmpty = true ↔ g.dom = ∅ := by
  simp [isEmpty, Finset.card_eq_zero]

/-- Underlying Mathlib `Digraph V`. -/
def toDigraph (g : ImperativeUnlabeledDigraph V) : Digraph V where
  Adj v₁ v₂ := v₂ ∈ g.adj v₁

/-- Conversion to the abstract GOSPEL `GraphModel`. -/
def toGraphModel (g : ImperativeUnlabeledDigraph V) : GraphModel V where
  isDirected := true
  dom := g.dom
  suc := g.adj
  mem_dom_of_mem_suc := g.mem_dom_of_mem_adj

/-- `toGraphModel.dom = g.dom`. -/
@[simp]
theorem toGraphModel_dom (g : ImperativeUnlabeledDigraph V) :
    g.toGraphModel.dom = g.dom := by rfl

/-- `toGraphModel.Edge v₁ v₂ ↔ v₂ ∈ g.adj v₁`. -/
theorem toGraphModel_edge_iff (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) :
    g.toGraphModel.Edge v₁ v₂ ↔ v₂ ∈ g.adj v₁ := by
  rw [GraphModel.edge_iff]
  rfl

/-- Boolean vertex membership test (`mem_vertex`). -/
def memVertex [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) : Bool :=
  decide (v ∈ g.dom)

/-- Specification of `memVertex`. -/
theorem memVertex_eq_true_iff [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) :
    g.memVertex v = true ↔ v ∈ g.dom := by
  simp [memVertex]

/-- Boolean directed-edge membership test (`mem_edge`). -/
def memEdge [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) : Bool :=
  decide (v₂ ∈ g.adj v₁)

/-- Specification of `memEdge`. -/
theorem memEdge_eq_true_iff [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) :
    g.memEdge v₁ v₂ = true ↔ v₂ ∈ g.adj v₁ := by
  simp [memEdge]

/-- State transition inserting vertex `v` (`add_vertex`). -/
def addVertex [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) :
    ImperativeUnlabeledDigraph V where
  dom := insert v g.dom
  adj := g.adj
  adj_eq_empty_of_not_mem h := g.adj_eq_empty_of_not_mem fun hv => h (Finset.mem_insert_of_mem hv)
  mem_dom_of_mem_adj _ hmem :=
    Finset.mem_insert_of_mem (g.mem_dom_of_mem_adj (g.mem_dom_of_adj_mem hmem) hmem)

/-- `addVertex` inserts `v` into `dom`. -/
@[simp]
theorem addVertex_dom [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) :
    (g.addVertex v).dom = insert v g.dom := by rfl

/-- `addVertex` preserves adjacency sets. -/
@[simp]
theorem addVertex_adj [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v u : V) :
    (g.addVertex v).adj u = g.adj u := by rfl

/-- State transition inserting directed edge `v₁ → v₂` (`add_edge`), adding both endpoints
to `dom` if not already present. -/
def addEdge [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) :
    ImperativeUnlabeledDigraph V where
  dom := insert v₁ (insert v₂ g.dom)
  adj u := if u = v₁ then insert v₂ (g.adj u) else g.adj u
  adj_eq_empty_of_not_mem {u} hu := by
    have hu₁ : u ≠ v₁ := fun h => hu (h.symm ▸ Finset.mem_insert_self v₁ _)
    have hud : u ∉ g.dom := fun h =>
      hu (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    simp [hu₁, g.adj_eq_empty_of_not_mem hud]
  mem_dom_of_mem_adj {u w} _ hmem := by
    by_cases hu₁ : u = v₁
    · simp only [hu₁, ↓reduceIte, Finset.mem_insert] at hmem
      rcases hmem with hw | horig
      · simp [hw]
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (g.mem_dom_of_mem_adj (g.mem_dom_of_adj_mem horig) horig))
    · simp only [hu₁, ↓reduceIte] at hmem
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (g.mem_dom_of_mem_adj (g.mem_dom_of_adj_mem hmem) hmem))

/-- `addEdge` inserts both endpoints into `dom`. -/
@[simp]
theorem addEdge_dom [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) :
    (g.addEdge v₁ v₂).dom = insert v₁ (insert v₂ g.dom) := by rfl

/-- Exact adjacency characterization of `addEdge`. -/
theorem mem_adj_addEdge_iff [DecidableEq V] (g : ImperativeUnlabeledDigraph V)
    (v₁ v₂ u w : V) :
    w ∈ (g.addEdge v₁ v₂).adj u ↔ w ∈ g.adj u ∨ (u = v₁ ∧ w = v₂) := by
  dsimp only [addEdge]
  by_cases hu₁ : u = v₁
  · simp [hu₁, or_comm]
  · simp [hu₁]

/-- State transition removing directed edge `v₁ → v₂` (`remove_edge`). -/
def removeEdge [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v₁ v₂ : V) :
    ImperativeUnlabeledDigraph V where
  dom := g.dom
  adj u := if u = v₁ then (g.adj u).erase v₂ else g.adj u
  adj_eq_empty_of_not_mem {u} hu := by
    have h0 := g.adj_eq_empty_of_not_mem hu
    split_ifs <;> simp [h0]
  mem_dom_of_mem_adj {u w} hu hmem := by
    have horig : w ∈ g.adj u := by
      split_ifs at hmem
      · exact Finset.mem_of_mem_erase hmem
      · exact hmem
    exact g.mem_dom_of_mem_adj hu horig

/-- Exact adjacency characterization of `removeEdge`. -/
theorem mem_adj_removeEdge_iff [DecidableEq V] (g : ImperativeUnlabeledDigraph V)
    (v₁ v₂ u w : V) :
    w ∈ (g.removeEdge v₁ v₂).adj u ↔ w ∈ g.adj u ∧ ¬ (u = v₁ ∧ w = v₂) := by
  dsimp only [removeEdge]
  by_cases hu₁ : u = v₁
  · simp only [hu₁, ↓reduceIte, Finset.mem_erase, true_and]
    tauto
  · simp [hu₁]

/-- State transition removing vertex `v` and all incident edges (`remove_vertex`). -/
def removeVertex [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) :
    ImperativeUnlabeledDigraph V where
  dom := g.dom.erase v
  adj u := if u = v then ∅ else (g.adj u).erase v
  adj_eq_empty_of_not_mem {u} hu := by
    by_cases huv : u = v
    · simp [huv]
    · have hud : u ∉ g.dom := fun h => hu (Finset.mem_erase.mpr ⟨huv, h⟩)
      simp [huv, g.adj_eq_empty_of_not_mem hud]
  mem_dom_of_mem_adj {u w} hu hmem := by
    have huv : u ≠ v := (Finset.mem_erase.mp hu).1
    have hud : u ∈ g.dom := (Finset.mem_erase.mp hu).2
    simp only [huv, ↓reduceIte, Finset.mem_erase] at hmem
    exact Finset.mem_erase.mpr ⟨hmem.1, g.mem_dom_of_mem_adj hud hmem.2⟩

/-- `removeVertex` erases `v` from `dom`. -/
@[simp]
theorem removeVertex_dom [DecidableEq V] (g : ImperativeUnlabeledDigraph V) (v : V) :
    (g.removeVertex v).dom = g.dom.erase v := by rfl

/-- Exact adjacency characterization of `removeVertex`. -/
theorem mem_adj_removeVertex_iff [DecidableEq V] (g : ImperativeUnlabeledDigraph V)
    (v u w : V) :
    w ∈ (g.removeVertex v).adj u ↔ w ∈ g.adj u ∧ u ≠ v ∧ w ≠ v := by
  dsimp only [removeVertex]
  by_cases huv : u = v
  · simp [huv]
  · simp only [huv, ↓reduceIte, Finset.mem_erase, ne_eq, not_false_eq_true, true_and]
    tauto

/-- Instantiation of the abstract functor interface `GraphOps` (`T`, `main.tex:563-579`)
for `ImperativeUnlabeledDigraph`. -/
noncomputable def imperativeDigraphOps (cV : Comparable V) :
    GraphOps V (ImperativeUnlabeledDigraph V) where
  isDirected := true
  vertex := cV
  model := fun g => g.toGraphModel
  is_directed_eq := fun _ => rfl
  succ := fun g v => (g.adj v).toList
  mem_succ_iff := fun g v _ v' => by
    simp [toGraphModel]
  all := fun g => g.dom.toList
  mem_all_iff := fun g v => by
    simp [toGraphModel]

/-- Model of `imperativeDigraphOps` equals `toGraphModel`. -/
@[simp]
theorem imperativeDigraphOps_model (cV : Comparable V) (g : ImperativeUnlabeledDigraph V) :
    (imperativeDigraphOps cV).model g = g.toGraphModel := by
  rfl

end ImperativeUnlabeledDigraph

end Papers.arxiv_2207_09854
