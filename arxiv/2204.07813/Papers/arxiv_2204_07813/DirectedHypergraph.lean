module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Muranov, A. Szczepkowska, V. Vershinin,
   "Homology of weighted path complexes and directed hypergraphs", arXiv:2204.07813,
   https://arxiv.org/abs/2204.07813. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2204_07813.PathComplex
public import Papers.arxiv_2204_07813.WeightedPathHomology
public import Papers.arxiv_2204_07813.WeightedHomotopy

/-!
# Path Homology of Weighted Directed Hypergraphs (Section 3 through Theorem 3.8)

This module formalizes Section 3 (, Definitions 3.1–3.2, Propositions 3.3–3.4,
Lemmas 3.5–3.6, and Theorems 3.7–3.8) of Muranov, Szczepkowska, and Vershinin
(`arXiv:2204.07813`):

1. **Directed hypergraphs and weighted morphisms**:
   `DirectedHypergraph V`, nonempty subset pairs `nonemptyPairSet V` (`\mathbb{P}(V)`),
   boundary map `DirectedHypergraph.phi` (`\varphi_G`), morphisms `DirectedHypergraph.Hom`,
   `WeightedDirectedHypergraph V R`, subset weights `WeightedDirectedHypergraph.subsetWeight`,
   and vertex-weighted, edge-weighted, and strong-weighted morphisms (`VertexWeightedHom`,
   `EdgeWeightedHom`, `StrongWeightedHom`).
2. **Nerve functor `\mathfrak{N}^w` and edge-weighted homology**:
   origin/end collections `sourceSetSet` (`\mathbf{P}_0(G)`), `targetSetSet` (`\mathbf{P}_1(G)`),
   `incidentSetSet` (`\mathbf{P}_{01}(G)`), weighted nerve digraph
   `WeightedDirectedHypergraph.toWeightedDigraph`, functoriality
   `EdgeWeightedHom.mapWeightedDigraph`, and `edgeWeightedHomology` (`H_*^{\mathbf{e}}(G^\delta)`).
3. **Line digraph `I_1`, box products `G \Box I_1`, and weighted homotopy**:
   `lineDigraph1`, `WeightedDigraph.boxProdLine1`, `DirectedHypergraph.boxProdLine1`,
   `WeightedDirectedHypergraph.boxProdLine1`, one-step and multi-step homotopies, and
   `proposition_3_4`.
4. **Cylinder and nerve box-product isomorphisms**:
   `digraphBoxLine1IsoCylinder`, `nerveBoxLine1Iso`, and `nervePathBoxLine1Iso`.
5. **Homotopy invariance of `H_*^{\mathbf{e}}`**:
   `theorem_3_7` (invertible incident-subset weights) and `theorem_3_8` (unit weights over a
   `ℚ`-algebra).

## Main declarations

- `Papers.arxiv_2204_07813.DirectedHypergraph`, `Papers.arxiv_2204_07813.DirectedHypergraph.Hom`
- `Papers.arxiv_2204_07813.nonemptyPairSet`, `Papers.arxiv_2204_07813.mapNonemptyPairSet`,
  `Papers.arxiv_2204_07813.DirectedHypergraph.phi`
- `Papers.arxiv_2204_07813.WeightedDirectedHypergraph`,
  `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.subsetWeight`
- `Papers.arxiv_2204_07813.IsVertexWeighted`, `Papers.arxiv_2204_07813.IsEdgeWeighted`,
  `Papers.arxiv_2204_07813.IsStrongWeighted`,
  `Papers.arxiv_2204_07813.VertexWeightedHom`, `Papers.arxiv_2204_07813.EdgeWeightedHom`,
  `Papers.arxiv_2204_07813.StrongWeightedHom`
- `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.toWeightedDigraph`,
  `Papers.arxiv_2204_07813.EdgeWeightedHom.mapWeightedDigraph`,
  `Papers.arxiv_2204_07813.edgeWeightedHomology`,
  `Papers.arxiv_2204_07813.edgeWeightedHomologyMap`
- `Papers.arxiv_2204_07813.lineDigraph1`,
  `Papers.arxiv_2204_07813.WeightedDigraph.boxProdLine1`,
  `Papers.arxiv_2204_07813.DirectedHypergraph.boxProdLine1`,
  `Papers.arxiv_2204_07813.WeightedDirectedHypergraph.boxProdLine1`,
  `Papers.arxiv_2204_07813.proposition_3_4`
- `Papers.arxiv_2204_07813.digraphBoxLine1IsoCylinder`,
  `Papers.arxiv_2204_07813.nerveBoxLine1Iso`, `Papers.arxiv_2204_07813.nervePathBoxLine1Iso`
- `Papers.arxiv_2204_07813.theorem_3_7`, `Papers.arxiv_2204_07813.theorem_3_8`
-/

@[expose] public section

namespace Papers.arxiv_2204_07813

universe u v

open CategoryTheory

section DirectedHypergraphs

/-- Definition 3.1(i): a directed hypergraph `G = (V, E)` consists of a finite
vertex type `V` and a set `edges` of ordered pairs `(A, B)` of disjoint nonempty subsets of `V`
whose union covers `V`. -/
@[ext]
structure DirectedHypergraph (V : Type*) [Fintype V] where
  /-- The set `E` of directed hyperedges `(A, B)`. -/
  edges : Set (Set V × Set V)
  /-- Every arrow `(A, B) ∈ E` has nonempty origin `A`. -/
  nonempty_orig : ∀ e ∈ edges, e.1.Nonempty
  /-- Every arrow `(A, B) ∈ E` has nonempty end `B`. -/
  nonempty_end : ∀ e ∈ edges, e.2.Nonempty
  /-- Every arrow `(A, B) ∈ E` has disjoint origin and end. -/
  disjoint_ends : ∀ e ∈ edges, Disjoint e.1 e.2
  /-- The union of origins and ends of all arrows covers `V`. -/
  cover_vertices : ∀ v : V, ∃ e ∈ edges, v ∈ e.1 ∪ e.2

/-- The set `\mathbb{P}(V) = (\mathbf{P}(V) \setminus \{\emptyset\}) \times
(\mathbf{P}(V) \setminus \{\emptyset\})` of ordered pairs of nonempty subsets of `V`. -/
abbrev nonemptyPairSet (V : Type*) : Type _ :=
  { p : Set V × Set V // p.1.Nonempty ∧ p.2.Nonempty }

/-- Functorial action `\mathbb{P}(f) : \mathbb{P}(V) \to \mathbb{P}(W)` of a vertex map
`f : V → W` by direct image on both components. -/
def mapNonemptyPairSet {V W : Type*} (f : V → W) (p : nonemptyPairSet V) : nonemptyPairSet W :=
  ⟨(f '' p.1.1, f '' p.1.2), p.2.1.image f, p.2.2.image f⟩

@[simp]
lemma mapNonemptyPairSet_val {V W : Type*} (f : V → W) (p : nonemptyPairSet V) :
    (mapNonemptyPairSet f p).1 = (f '' p.1.1, f '' p.1.2) :=
  rfl

@[simp]
lemma mapNonemptyPairSet_id {V : Type*} (p : nonemptyPairSet V) :
    mapNonemptyPairSet id p = p := by
  ext <;> simp

@[simp]
lemma mapNonemptyPairSet_comp {U V W : Type*} (g : V → W) (f : U → V) (p : nonemptyPairSet U) :
    mapNonemptyPairSet g (mapNonemptyPairSet f p) = mapNonemptyPairSet (g ∘ f) p := by
  ext <;> simp [Set.image_image]

namespace DirectedHypergraph

/-- The natural boundary map `\varphi_G : E_G \to \mathbb{P}(V)` sending `(A \to B)` to `(A, B)`. -/
def phi {V : Type*} [Fintype V] (G : DirectedHypergraph V) (e : G.edges) : nonemptyPairSet V :=
  ⟨e.1, G.nonempty_orig e.1 e.2, G.nonempty_end e.1 e.2⟩

@[simp]
lemma phi_val {V : Type*} [Fintype V] (G : DirectedHypergraph V) (e : G.edges) :
    (G.phi e).1 = e.1 :=
  rfl

/-- A morphism `f = (f_V, f_E) : G \to H` of directed hypergraphs making Diagram (3.1)
`\varphi_H \circ f_E = \mathbb{P}(f_V) \circ \varphi_G` commute. -/
@[ext]
structure Hom {V W : Type*} [Fintype V] [Fintype W]
    (G : DirectedHypergraph V) (H : DirectedHypergraph W) where
  /-- The vertex map `f_V : V_G \to V_H`. -/
  toVertex : V → W
  /-- The arrow map `f_E : E_G \to E_H`. -/
  toEdge : G.edges → H.edges
  /-- Commutativity of Diagram (3.1). -/
  phi_comp : ∀ e : G.edges, H.phi (toEdge e) = mapNonemptyPairSet toVertex (G.phi e)

lemma Hom.toEdge_val {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) (e : G.edges) :
    (f.toEdge e).1 = (f.toVertex '' e.1.1, f.toVertex '' e.1.2) :=
  congrArg Subtype.val (f.phi_comp e)

lemma Hom.image_mem_edges {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H)
    {A B : Set V} (hAB : (A, B) ∈ G.edges) :
    (f.toVertex '' A, f.toVertex '' B) ∈ H.edges := by
  have he := (f.toEdge ⟨(A, B), hAB⟩).2
  rwa [f.toEdge_val] at he

lemma Hom.ext_toVertex {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} {f g : Hom G H}
    (h : f.toVertex = g.toVertex) :
    f = g := by
  ext1
  · exact h
  · funext e
    ext1
    rw [f.toEdge_val, g.toEdge_val, h]

/-- Identity morphism on a directed hypergraph. -/
def Hom.id {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Hom G G where
  toVertex := _root_.id
  toEdge := _root_.id
  phi_comp e := by
    ext <;> simp

@[simp]
lemma Hom.id_toVertex {V : Type*} [Fintype V] (G : DirectedHypergraph V) :
    (Hom.id G).toVertex = _root_.id :=
  rfl

@[simp]
lemma Hom.id_toEdge {V : Type*} [Fintype V] (G : DirectedHypergraph V) :
    (Hom.id G).toEdge = _root_.id :=
  rfl

/-- Composition of morphisms of directed hypergraphs. -/
def Hom.comp {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    {G : DirectedHypergraph U} {H : DirectedHypergraph V} {K : DirectedHypergraph W}
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toVertex := g.toVertex ∘ f.toVertex
  toEdge := g.toEdge ∘ f.toEdge
  phi_comp e := by
    change K.phi (g.toEdge (f.toEdge e)) = mapNonemptyPairSet (g.toVertex ∘ f.toVertex) (G.phi e)
    rw [g.phi_comp, f.phi_comp, mapNonemptyPairSet_comp]

@[simp]
lemma Hom.comp_toVertex {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    {G : DirectedHypergraph U} {H : DirectedHypergraph V} {K : DirectedHypergraph W}
    (g : Hom H K) (f : Hom G H) :
    (g.comp f).toVertex = g.toVertex ∘ f.toVertex :=
  rfl

@[simp]
lemma Hom.comp_toEdge {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    {G : DirectedHypergraph U} {H : DirectedHypergraph V} {K : DirectedHypergraph W}
    (g : Hom H K) (f : Hom G H) :
    (g.comp f).toEdge = g.toEdge ∘ f.toEdge :=
  rfl

@[simp]
lemma Hom.comp_id {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) :
    f.comp (Hom.id G) = f :=
  Hom.ext_toVertex rfl

@[simp]
lemma Hom.id_comp {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W} (f : Hom G H) :
    (Hom.id H).comp f = f :=
  Hom.ext_toVertex rfl

lemma Hom.comp_assoc {T U V W : Type*} [Fintype T] [Fintype U] [Fintype V] [Fintype W]
    {G₁ : DirectedHypergraph T} {G₂ : DirectedHypergraph U}
    {G₃ : DirectedHypergraph V} {G₄ : DirectedHypergraph W}
    (h : Hom G₃ G₄) (g : Hom G₂ G₃) (f : Hom G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Hom.ext_toVertex rfl

/-- The collection `\mathbf{P}_0(G)` of origin vertex sets of arrows in `G`. -/
def sourceSetSet {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Set (Set V) :=
  { A | ∃ B : Set V, (A, B) ∈ G.edges }

/-- The collection `\mathbf{P}_1(G)` of end vertex sets of arrows in `G`. -/
def targetSetSet {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Set (Set V) :=
  { B | ∃ A : Set V, (A, B) ∈ G.edges }

/-- The collection `\mathbf{P}_{01}(G) = \mathbf{P}_0(G) \cup \mathbf{P}_1(G)` of all origin
and end vertex sets of arrows in `G`. -/
def incidentSetSet {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Set (Set V) :=
  G.sourceSetSet ∪ G.targetSetSet

lemma nonempty_of_mem_incidentSetSet {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {C : Set V} (hC : C ∈ G.incidentSetSet) :
    C.Nonempty := by
  rcases hC with ⟨B, hCB⟩ | ⟨A, hAC⟩
  · exact G.nonempty_orig (C, B) hCB
  · exact G.nonempty_end (A, C) hAC

end DirectedHypergraph

/-- Definition 3.1(ii): a weighted directed hypergraph
`G^\delta = (V, E, \delta_V)` over a commutative ring `R`. -/
@[ext]
structure WeightedDirectedHypergraph (V R : Type*) [Fintype V] [CommRing R]
    extends DirectedHypergraph V where
  /-- The vertex weight function `\delta_V : V \to R`. -/
  weight : V → R

namespace WeightedDirectedHypergraph

/-- The weight `|X| = \sum_{x \in X} \delta_V(x)` of a vertex subset `X \subseteq V`. -/
noncomputable def subsetWeight {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (X : Set V) : R := by
  classical
  exact ∑ x ∈ X.toFinset, G.weight x

lemma subsetWeight_eq_sum {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (X : Set V) [DecidablePred (· ∈ X)] :
    G.subsetWeight X = ∑ x ∈ X.toFinset, G.weight x := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp

lemma subsetWeight_empty {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    G.subsetWeight ∅ = 0 := by
  classical
  rw [subsetWeight_eq_sum]
  simp

end WeightedDirectedHypergraph

/-! ### Weighted morphisms of directed hypergraphs (Definition 3.2) -/

/-- Definition 3.2(i): a hypergraph morphism `f : G \to H` is vertex-weighted
if `\delta_{V_H}(f_V(v)) = \delta_{V_G}(v)` for all `v \in V_G`. -/
def IsVertexWeighted {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph) : Prop :=
  ∀ v : V, H.weight (f.toVertex v) = G.weight v

/-- Definition 3.2(ii): a hypergraph morphism `f : G \to H` is edge-weighted if
`|A'| = |A|` and `|B'| = |B|` whenever `f_E(A \to B) = A' \to B'`. -/
def IsEdgeWeighted {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph) : Prop :=
  ∀ e : G.edges,
    H.subsetWeight (f.toEdge e).1.1 = G.subsetWeight e.1.1 ∧
      H.subsetWeight (f.toEdge e).1.2 = G.subsetWeight e.1.2

lemma isEdgeWeighted_iff {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph) :
    IsEdgeWeighted f ↔
      ∀ {A B : Set V}, (A, B) ∈ G.edges →
        H.subsetWeight (f.toVertex '' A) = G.subsetWeight A ∧
          H.subsetWeight (f.toVertex '' B) = G.subsetWeight B := by
  constructor
  · intro hf A B hAB
    have h := hf ⟨(A, B), hAB⟩
    rwa [f.toEdge_val] at h
  · intro hf e
    rw [f.toEdge_val]
    exact hf e.2

/-- Definition 3.2(iii): a hypergraph morphism `f : G \to H` is strong-weighted
if it is both vertex-weighted and edge-weighted. -/
def IsStrongWeighted {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph) : Prop :=
  IsVertexWeighted f ∧ IsEdgeWeighted f

/-- Morphism in the category `\mathcal{DH}^v` of vertex-weighted directed hypergraphs. -/
@[ext]
structure VertexWeightedHom {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (H : WeightedDirectedHypergraph W R)
    extends DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph where
  /-- Vertex weight preservation. -/
  vertex_weighted : IsVertexWeighted toHom

namespace VertexWeightedHom

lemma ext_toVertex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f g : VertexWeightedHom G H} (h : f.toVertex = g.toVertex) :
    f = g := by
  ext1
  · exact h
  · funext e
    ext1
    rw [f.toEdge_val, g.toEdge_val, h]

/-- Identity vertex-weighted morphism. -/
def id {V R : Type*} [Fintype V] [CommRing R] (G : WeightedDirectedHypergraph V R) :
    VertexWeightedHom G G where
  toHom := DirectedHypergraph.Hom.id G.toDirectedHypergraph
  vertex_weighted _ := rfl

/-- Composition of vertex-weighted morphisms. -/
def comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R}
    (g : VertexWeightedHom H K) (f : VertexWeightedHom G H) :
    VertexWeightedHom G K where
  toHom := g.toHom.comp f.toHom
  vertex_weighted u := by
    change K.weight (g.toVertex (f.toVertex u)) = G.weight u
    rw [g.vertex_weighted, f.vertex_weighted]

@[simp]
lemma comp_id {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    f.comp (id G) = f :=
  ext_toVertex rfl

@[simp]
lemma id_comp {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : VertexWeightedHom G H) :
    (id H).comp f = f :=
  ext_toVertex rfl

lemma comp_assoc {T U V W R : Type*} [Fintype T] [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G₁ : WeightedDirectedHypergraph T R} {G₂ : WeightedDirectedHypergraph U R}
    {G₃ : WeightedDirectedHypergraph V R} {G₄ : WeightedDirectedHypergraph W R}
    (h : VertexWeightedHom G₃ G₄) (g : VertexWeightedHom G₂ G₃) (f : VertexWeightedHom G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext_toVertex rfl

end VertexWeightedHom

/-- Morphism in the category `\mathcal{DH}^e` of edge-weighted directed hypergraphs. -/
@[ext]
structure EdgeWeightedHom {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (H : WeightedDirectedHypergraph W R)
    extends DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph where
  /-- Edge origin and end weight preservation. -/
  edge_weighted : IsEdgeWeighted toHom

namespace EdgeWeightedHom

lemma ext_toVertex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f g : EdgeWeightedHom G H} (h : f.toVertex = g.toVertex) :
    f = g := by
  ext1
  · exact h
  · funext e
    ext1
    rw [f.toEdge_val, g.toEdge_val, h]

/-- Identity edge-weighted morphism. -/
def id {V R : Type*} [Fintype V] [CommRing R] (G : WeightedDirectedHypergraph V R) :
    EdgeWeightedHom G G where
  toHom := DirectedHypergraph.Hom.id G.toDirectedHypergraph
  edge_weighted _ := ⟨rfl, rfl⟩

/-- Composition of edge-weighted morphisms. -/
def comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R}
    (g : EdgeWeightedHom H K) (f : EdgeWeightedHom G H) :
    EdgeWeightedHom G K where
  toHom := g.toHom.comp f.toHom
  edge_weighted e := by
    have hg := g.edge_weighted (f.toEdge e)
    have hf := f.edge_weighted e
    exact ⟨hg.1.trans hf.1, hg.2.trans hf.2⟩

@[simp]
lemma comp_id {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : EdgeWeightedHom G H) :
    f.comp (id G) = f :=
  ext_toVertex rfl

@[simp]
lemma id_comp {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : EdgeWeightedHom G H) :
    (id H).comp f = f :=
  ext_toVertex rfl

lemma comp_assoc {T U V W R : Type*} [Fintype T] [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G₁ : WeightedDirectedHypergraph T R} {G₂ : WeightedDirectedHypergraph U R}
    {G₃ : WeightedDirectedHypergraph V R} {G₄ : WeightedDirectedHypergraph W R}
    (h : EdgeWeightedHom G₃ G₄) (g : EdgeWeightedHom G₂ G₃) (f : EdgeWeightedHom G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext_toVertex rfl

end EdgeWeightedHom

/-- Morphism in the category `\mathcal{DH}^s` of strong-weighted directed hypergraphs. -/
@[ext]
structure StrongWeightedHom {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (H : WeightedDirectedHypergraph W R)
    extends DirectedHypergraph.Hom G.toDirectedHypergraph H.toDirectedHypergraph where
  /-- Simultaneous vertex and edge weight preservation. -/
  strong_weighted : IsStrongWeighted toHom

namespace StrongWeightedHom

lemma ext_toVertex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f g : StrongWeightedHom G H} (h : f.toVertex = g.toVertex) :
    f = g := by
  ext1
  · exact h
  · funext e
    ext1
    rw [f.toEdge_val, g.toEdge_val, h]

/-- Forgetful map from strong-weighted to vertex-weighted morphisms. -/
def toVertexWeightedHom {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : StrongWeightedHom G H) : VertexWeightedHom G H where
  toHom := f.toHom
  vertex_weighted := f.strong_weighted.1

/-- Forgetful map from strong-weighted to edge-weighted morphisms. -/
def toEdgeWeightedHom {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : StrongWeightedHom G H) : EdgeWeightedHom G H where
  toHom := f.toHom
  edge_weighted := f.strong_weighted.2

/-- Identity strong-weighted morphism. -/
def id {V R : Type*} [Fintype V] [CommRing R] (G : WeightedDirectedHypergraph V R) :
    StrongWeightedHom G G where
  toHom := DirectedHypergraph.Hom.id G.toDirectedHypergraph
  strong_weighted := ⟨fun _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Composition of strong-weighted morphisms. -/
def comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R}
    (g : StrongWeightedHom H K) (f : StrongWeightedHom G H) :
    StrongWeightedHom G K where
  toHom := g.toHom.comp f.toHom
  strong_weighted :=
    ⟨(g.toVertexWeightedHom.comp f.toVertexWeightedHom).vertex_weighted,
      (g.toEdgeWeightedHom.comp f.toEdgeWeightedHom).edge_weighted⟩

@[simp]
lemma comp_id {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : StrongWeightedHom G H) :
    f.comp (id G) = f :=
  ext_toVertex rfl

@[simp]
lemma id_comp {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : StrongWeightedHom G H) :
    (id H).comp f = f :=
  ext_toVertex rfl

lemma comp_assoc {T U V W R : Type*} [Fintype T] [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G₁ : WeightedDirectedHypergraph T R} {G₂ : WeightedDirectedHypergraph U R}
    {G₃ : WeightedDirectedHypergraph V R} {G₄ : WeightedDirectedHypergraph W R}
    (h : StrongWeightedHom G₃ G₄) (g : StrongWeightedHom G₂ G₃) (f : StrongWeightedHom G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  ext_toVertex rfl

end StrongWeightedHom

/-! ### Nerve functor `\mathfrak{N}^w` and Proposition 3.3 -/

namespace WeightedDirectedHypergraph

/-- The weighted nerve digraph `\mathfrak{N}^w(G)` of a weighted directed hypergraph `G^\delta`:
its vertices are `\mathbf{P}_{01}(G)`, its directed edges `(A \to B)` are the hyperedges
`(A, B) \in E_G`, and its vertex weight is `\delta(A) = |A|`. -/
noncomputable def toWeightedDigraph {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedDigraph { C : Set V // C ∈ G.incidentSetSet } R where
  digraph := { Adj := fun C₁ C₂ ↦ (C₁.1, C₂.1) ∈ G.edges }
  loopless C hCC :=
    (G.nonempty_orig (C.1, C.1) hCC).ne_empty
      (Disjoint.eq_bot_of_self (G.disjoint_ends (C.1, C.1) hCC))
  weight C := G.subsetWeight C.1

@[simp]
lemma toWeightedDigraph_adj {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R)
    (C₁ C₂ : { C : Set V // C ∈ G.incidentSetSet }) :
    G.toWeightedDigraph.digraph.Adj C₁ C₂ ↔ (C₁.1, C₂.1) ∈ G.edges :=
  Iff.rfl

@[simp]
lemma toWeightedDigraph_weight {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R)
    (C : { C : Set V // C ∈ G.incidentSetSet }) :
    G.toWeightedDigraph.weight C = G.subsetWeight C.1 :=
  rfl

end WeightedDirectedHypergraph

namespace EdgeWeightedHom

/-- Proposition 3.3: every edge-weighted morphism `f^e : G^\delta \to H^\delta`
induces a morphism of weighted digraphs `\mathfrak{N}^w(f) : \mathfrak{N}^w(G) \to
\mathfrak{N}^w(H)` sending `C \in \mathbf{P}_{01}(G)` to `f_V(C) \in \mathbf{P}_{01}(H)`. -/
def mapWeightedDigraph {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : EdgeWeightedHom G H) :
    WeightedDigraph.Hom G.toWeightedDigraph H.toWeightedDigraph where
  toFun C := ⟨f.toVertex '' C.1, by
    rcases C.2 with ⟨B, hCB⟩ | ⟨A, hAC⟩
    · exact Or.inl ⟨f.toVertex '' B, f.toHom.image_mem_edges hCB⟩
    · exact Or.inr ⟨f.toVertex '' A, f.toHom.image_mem_edges hAC⟩⟩
  map_adj {C₁ C₂} h := f.toHom.image_mem_edges h
  weight_comp C := by
    change H.subsetWeight (f.toVertex '' C.1) = G.subsetWeight C.1
    rcases C.2 with ⟨B, hCB⟩ | ⟨A, hAC⟩
    · exact ((isEdgeWeighted_iff f.toHom).mp f.edge_weighted hCB).1
    · exact ((isEdgeWeighted_iff f.toHom).mp f.edge_weighted hAC).2

@[simp]
lemma mapWeightedDigraph_apply_val {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : EdgeWeightedHom G H) (C : { C : Set V // C ∈ G.incidentSetSet }) :
    (f.mapWeightedDigraph C).1 = f.toVertex '' C.1 :=
  rfl

@[simp]
lemma mapWeightedDigraph_id {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    (EdgeWeightedHom.id G).mapWeightedDigraph = WeightedDigraph.Hom.id G.toWeightedDigraph := by
  ext1
  funext C
  exact Subtype.ext (Set.image_id C.1)

@[simp]
lemma mapWeightedDigraph_comp {U V W R : Type*} [Fintype U] [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph U R} {H : WeightedDirectedHypergraph V R}
    {K : WeightedDirectedHypergraph W R}
    (g : EdgeWeightedHom H K) (f : EdgeWeightedHom G H) :
    (g.comp f).mapWeightedDigraph = g.mapWeightedDigraph.comp f.mapWeightedDigraph := by
  ext1
  funext C
  exact Subtype.ext (Set.image_image g.toVertex f.toVertex C.1).symm

end EdgeWeightedHom

/-- The edge-weighted path homology groups
`H_n^{\mathbf{e}}(G^\delta) = H_n^{\mathbf{w}}(\mathfrak{D}^w(\mathfrak{N}^w(G^\delta)))`. -/
noncomputable def edgeWeightedHomology {V : Type u} {R : Type v} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (n : ℕ) : ModuleCat.{max u v, v} R :=
  weightedPathHomology G.toWeightedDigraph.toWeightedPathComplex n

/-- Induced homomorphism on edge-weighted path homology
`f_* : H_n^{\mathbf{e}}(G^\delta) \to H_n^{\mathbf{e}}(H^\delta)`. -/
noncomputable def edgeWeightedHomologyMap {V W : Type u} {R : Type v} [Fintype V] [Fintype W]
    [CommRing R] {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f : EdgeWeightedHom G H) (n : ℕ) :
    edgeWeightedHomology G n ⟶ edgeWeightedHomology H n :=
  weightedPathHomologyMap f.mapWeightedDigraph.mapWeightedPathComplex n

/-! ### Line digraph `I_1`, box products `G \Box I_1`, and Proposition 3.4 -/

/-- The directed interval digraph `I_1 = (0 \to 1)` on `Fin 2`. -/
def lineDigraph1 : Digraph (Fin 2) where
  Adj i j := i = 0 ∧ j = 1

lemma lineDigraph1_isLoopless : lineDigraph1.IsLoopless := fun _ ⟨h0, h1⟩ ↦
  zero_ne_one (h0.symm.trans h1)

namespace WeightedDigraph

/-- The box product `G^\delta \Box I_1` of a loopless weighted digraph `G^\delta` with
`I_1 = (0 \to 1)`. -/
def boxProdLine1 {V R : Type*} [CommRing R] (G : WeightedDigraph V R) :
    WeightedDigraph (V × Fin 2) R where
  digraph :=
    { Adj := fun p q ↦
        (p.1 = q.1 ∧ lineDigraph1.Adj p.2 q.2) ∨ (G.digraph.Adj p.1 q.1 ∧ p.2 = q.2) }
  loopless p hp := by
    rcases hp with ⟨_, h1⟩ | ⟨hG, _⟩
    · exact lineDigraph1_isLoopless p.2 h1
    · exact G.loopless p.1 hG
  weight p := G.weight p.1

@[simp]
lemma boxProdLine1_adj {V R : Type*} [CommRing R] (G : WeightedDigraph V R)
    (p q : V × Fin 2) :
    G.boxProdLine1.digraph.Adj p q ↔
      (p.1 = q.1 ∧ lineDigraph1.Adj p.2 q.2) ∨ (G.digraph.Adj p.1 q.1 ∧ p.2 = q.2) :=
  Iff.rfl

@[simp]
lemma boxProdLine1_weight {V R : Type*} [CommRing R] (G : WeightedDigraph V R)
    (p : V × Fin 2) :
    G.boxProdLine1.weight p = G.weight p.1 :=
  rfl

/-- Isomorphism of weighted digraphs `G^\delta \simeq H^\delta`. -/
structure Iso {V W R : Type*} [CommRing R]
    (G : WeightedDigraph V R) (H : WeightedDigraph W R) where
  /-- Forward morphism of weighted digraphs. -/
  hom : Hom G H
  /-- Inverse morphism of weighted digraphs. -/
  inv : Hom H G
  /-- Left inverse identity. -/
  inv_comp_hom : inv.comp hom = Hom.id G
  /-- Right inverse identity. -/
  hom_comp_inv : hom.comp inv = Hom.id H

/-- Functorial action of `\mathfrak{D}^w` on weighted digraph isomorphisms. -/
def Iso.mapWeightedPathComplexIso {V W R : Type*} [CommRing R]
    {G : WeightedDigraph V R} {H : WeightedDigraph W R} (e : Iso G H) :
    WeightedPathComplex.Iso G.toWeightedPathComplex H.toWeightedPathComplex where
  hom := e.hom.mapWeightedPathComplex
  inv := e.inv.mapWeightedPathComplex
  inv_comp_hom := by
    ext v
    exact congrArg (fun φ ↦ φ.toFun v) e.inv_comp_hom
  hom_comp_inv := by
    ext v
    exact congrArg (fun φ ↦ φ.toFun v) e.hom_comp_inv

end WeightedDigraph

namespace DirectedHypergraph

/-- The box product `G \Box I_1` of a directed hypergraph `G` with `I_1 = (0 \to 1)`:
its arrows are `A \times \{i\} \to B \times \{i\}` for `(A \to B) \in E_G`, `i \in \{0, 1\}`,
together with `A \times \{0\} \to A \times \{1\}` for `A \in \mathbf{P}_{01}(G)`. -/
def boxProdLine1 {V : Type*} [Fintype V] (G : DirectedHypergraph V) :
    DirectedHypergraph (V × Fin 2) where
  edges :=
    { e |
      (∃ (A B : Set V) (i : Fin 2), (A, B) ∈ G.edges ∧
        e = (A ×ˢ ({i} : Set (Fin 2)), B ×ˢ ({i} : Set (Fin 2)))) ∨
      (∃ (A : Set V) (i j : Fin 2), A ∈ G.incidentSetSet ∧ lineDigraph1.Adj i j ∧
        e = (A ×ˢ ({i} : Set (Fin 2)), A ×ˢ ({j} : Set (Fin 2)))) }
  nonempty_orig e he := by
    rcases he with ⟨A, B, i, hAB, rfl⟩ | ⟨A, i, _, hA, _, rfl⟩
    · exact (G.nonempty_orig (A, B) hAB).prod (Set.singleton_nonempty i)
    · exact (G.nonempty_of_mem_incidentSetSet hA).prod (Set.singleton_nonempty i)
  nonempty_end e he := by
    rcases he with ⟨A, B, i, hAB, rfl⟩ | ⟨A, _, j, hA, _, rfl⟩
    · exact (G.nonempty_end (A, B) hAB).prod (Set.singleton_nonempty i)
    · exact (G.nonempty_of_mem_incidentSetSet hA).prod (Set.singleton_nonempty j)
  disjoint_ends e he := by
    rcases he with ⟨A, B, i, hAB, rfl⟩ | ⟨A, i, j, _, hij, rfl⟩
    · exact Set.disjoint_prod.mpr (Or.inl (G.disjoint_ends (A, B) hAB))
    · refine Set.disjoint_prod.mpr (Or.inr (Set.disjoint_singleton.mpr ?_))
      rcases hij with ⟨rfl, rfl⟩
      exact zero_ne_one
  cover_vertices p := by
    rcases p with ⟨v, i⟩
    rcases G.cover_vertices v with ⟨e, he, hv⟩
    refine ⟨(e.1 ×ˢ ({i} : Set (Fin 2)), e.2 ×ˢ ({i} : Set (Fin 2))),
      Or.inl ⟨e.1, e.2, i, he, rfl⟩, ?_⟩
    rcases hv with hv1 | hv2
    · exact Or.inl ⟨hv1, rfl⟩
    · exact Or.inr ⟨hv2, rfl⟩

lemma prod_singleton_mem_boxProdLine1_edges {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {A B : Set V} (hAB : (A, B) ∈ G.edges) (i : Fin 2) :
    (A ×ˢ ({i} : Set (Fin 2)), B ×ˢ ({i} : Set (Fin 2))) ∈ G.boxProdLine1.edges :=
  Or.inl ⟨A, B, i, hAB, rfl⟩

lemma step_mem_boxProdLine1_edges {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {A : Set V} (hA : A ∈ G.incidentSetSet)
    {i j : Fin 2} (hij : lineDigraph1.Adj i j) :
    (A ×ˢ ({i} : Set (Fin 2)), A ×ˢ ({j} : Set (Fin 2))) ∈ G.boxProdLine1.edges :=
  Or.inr ⟨A, i, j, hA, hij, rfl⟩

private lemma image_pair_eq_prod_singleton {V : Type*} (A : Set V) (i : Fin 2) :
    (fun v : V ↦ (v, i)) '' A = A ×ˢ ({i} : Set (Fin 2)) := by
  ext ⟨v, j⟩
  simp [eq_comm]

/-- Bottom inclusion `G \to G \Box I_1` sending `v \mapsto (v, 0)`. -/
def inlHom {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Hom G G.boxProdLine1 where
  toVertex v := (v, 0)
  toEdge e := ⟨(e.1.1 ×ˢ ({0} : Set (Fin 2)), e.1.2 ×ˢ ({0} : Set (Fin 2))),
    G.prod_singleton_mem_boxProdLine1_edges e.2 0⟩
  phi_comp e := by
    ext <;> simp [image_pair_eq_prod_singleton]

/-- Top inclusion `G \to G \Box I_1` sending `v \mapsto (v, 1)`. -/
def inrHom {V : Type*} [Fintype V] (G : DirectedHypergraph V) : Hom G G.boxProdLine1 where
  toVertex v := (v, 1)
  toEdge e := ⟨(e.1.1 ×ˢ ({1} : Set (Fin 2)), e.1.2 ×ˢ ({1} : Set (Fin 2))),
    G.prod_singleton_mem_boxProdLine1_edges e.2 1⟩
  phi_comp e := by
    ext <;> simp [image_pair_eq_prod_singleton]

/-- One-step homotopy `f_0 \simeq_1 f_1` of directed hypergraph morphisms via `G \Box I_1`. -/
def OneStepHomotopic {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W}
    (f g : Hom G H) : Prop :=
  ∃ F : Hom G.boxProdLine1 H, F.comp G.inlHom = f ∧ F.comp G.inrHom = g

/-- Homotopy `f \simeq g` of directed hypergraph morphisms (equivalence closure of
`OneStepHomotopic`). -/
def Homotopic {V W : Type*} [Fintype V] [Fintype W]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W}
    (f g : Hom G H) : Prop :=
  Relation.EqvGen OneStepHomotopic f g

end DirectedHypergraph

namespace WeightedDirectedHypergraph

/-- The box product `G^\delta \Box I_1` of a weighted directed hypergraph `G^\delta` with `I_1`,
carrying vertex weight `\delta_{V_{G \Box I_1}}(v, i) = \delta_{V_G}(v)`. -/
def boxProdLine1 {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedDirectedHypergraph (V × Fin 2) R where
  toDirectedHypergraph := G.toDirectedHypergraph.boxProdLine1
  weight p := G.weight p.1

@[simp]
lemma boxProdLine1_weight {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (p : V × Fin 2) :
    G.boxProdLine1.weight p = G.weight p.1 :=
  rfl

lemma boxProdLine1_subsetWeight_prod_singleton {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) (A : Set V) (i : Fin 2) :
    G.boxProdLine1.subsetWeight (A ×ˢ ({i} : Set (Fin 2))) = G.subsetWeight A := by
  classical
  rw [subsetWeight_eq_sum (G := G.boxProdLine1), subsetWeight_eq_sum (G := G)]
  refine (Finset.sum_bij (fun (x : V) (_ : x ∈ A.toFinset) ↦ (x, i)) ?_ ?_ ?_ ?_).symm
  · intro x hx
    simp only [Set.mem_toFinset, Set.mem_prod, Set.mem_singleton_iff] at hx ⊢
    exact ⟨hx, trivial⟩
  · intro x₁ _ x₂ _ h
    exact (Prod.mk.inj h).1
  · intro p hp
    simp only [Set.mem_toFinset, Set.mem_prod, Set.mem_singleton_iff] at hp
    exact ⟨p.1, Set.mem_toFinset.mpr hp.1, Prod.ext rfl hp.2.symm⟩
  · intro _ _
    rfl

/-- Bottom inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^v`. -/
def inlVertexHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    VertexWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inlHom
  vertex_weighted _ := rfl

/-- Top inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^v`. -/
def inrVertexHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    VertexWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inrHom
  vertex_weighted _ := rfl

/-- Bottom inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^e`. -/
def inlEdgeHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    EdgeWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inlHom
  edge_weighted e :=
    ⟨G.boxProdLine1_subsetWeight_prod_singleton e.1.1 0,
      G.boxProdLine1_subsetWeight_prod_singleton e.1.2 0⟩

/-- Top inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^e`. -/
def inrEdgeHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    EdgeWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inrHom
  edge_weighted e :=
    ⟨G.boxProdLine1_subsetWeight_prod_singleton e.1.1 1,
      G.boxProdLine1_subsetWeight_prod_singleton e.1.2 1⟩

/-- Bottom inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^s`. -/
def inlStrongHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    StrongWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inlHom
  strong_weighted := ⟨G.inlVertexHom.vertex_weighted, G.inlEdgeHom.edge_weighted⟩

/-- Top inclusion `G^\delta \to G^\delta \Box I_1` in `\mathcal{DH}^s`. -/
def inrStrongHom {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    StrongWeightedHom G G.boxProdLine1 where
  toHom := G.toDirectedHypergraph.inrHom
  strong_weighted := ⟨G.inrVertexHom.vertex_weighted, G.inrEdgeHom.edge_weighted⟩

end WeightedDirectedHypergraph

/-- One-step homotopy in `\mathcal{DH}^v`. -/
def VertexWeightedOneStepHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : VertexWeightedHom G H) : Prop :=
  ∃ F : VertexWeightedHom G.boxProdLine1 H,
    F.comp G.inlVertexHom = f ∧ F.comp G.inrVertexHom = g

/-- Homotopy in `\mathcal{DH}^v`. -/
def VertexWeightedHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : VertexWeightedHom G H) : Prop :=
  Relation.EqvGen VertexWeightedOneStepHomotopic f g

/-- One-step homotopy in `\mathcal{DH}^e`. -/
def EdgeWeightedOneStepHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : EdgeWeightedHom G H) : Prop :=
  ∃ F : EdgeWeightedHom G.boxProdLine1 H,
    F.comp G.inlEdgeHom = f ∧ F.comp G.inrEdgeHom = g

/-- Homotopy in `\mathcal{DH}^e`. -/
def EdgeWeightedHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : EdgeWeightedHom G H) : Prop :=
  Relation.EqvGen EdgeWeightedOneStepHomotopic f g

/-- One-step homotopy in `\mathcal{DH}^s`. -/
def StrongWeightedOneStepHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : StrongWeightedHom G H) : Prop :=
  ∃ F : StrongWeightedHom G.boxProdLine1 H,
    F.comp G.inlStrongHom = f ∧ F.comp G.inrStrongHom = g

/-- Homotopy in `\mathcal{DH}^s`. -/
def StrongWeightedHomotopic {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    (f g : StrongWeightedHom G H) : Prop :=
  Relation.EqvGen StrongWeightedOneStepHomotopic f g

private lemma image_prod_singleton_eq_comp {V W : Type*} (F : V × Fin 2 → W) (A : Set V)
    (i : Fin 2) :
    F '' (A ×ˢ ({i} : Set (Fin 2))) = (fun v : V ↦ F (v, i)) '' A := by
  ext w
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, i, ⟨hx, rfl⟩, rfl⟩

/-- Proposition 3.4 (, `\chi = v`): if two vertex-weighted morphisms are one-step
homotopic as hypergraph morphisms via `F`, then `F` is vertex-weighted and witnesses a
vertex-weighted one-step homotopy. -/
theorem proposition_3_4_vertex {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f₀ f₁ : VertexWeightedHom G H}
    {F : DirectedHypergraph.Hom G.boxProdLine1.toDirectedHypergraph H.toDirectedHypergraph}
    (hF0 : F.comp G.toDirectedHypergraph.inlHom = f₀.toHom)
    (hF1 : F.comp G.toDirectedHypergraph.inrHom = f₁.toHom) :
    ∃ Fv : VertexWeightedHom G.boxProdLine1 H,
      Fv.toHom = F ∧ Fv.comp G.inlVertexHom = f₀ ∧ Fv.comp G.inrVertexHom = f₁ := by
  have hv : IsVertexWeighted F := by
    intro ⟨v, i⟩
    fin_cases i
    · simp only [Fin.zero_eta]
      have h0 : F.toVertex (v, 0) = f₀.toVertex v :=
        congrFun (congrArg DirectedHypergraph.Hom.toVertex hF0) v
      rw [h0, f₀.vertex_weighted]
      rfl
    · simp only [Fin.mk_one]
      have h1 : F.toVertex (v, 1) = f₁.toVertex v :=
        congrFun (congrArg DirectedHypergraph.Hom.toVertex hF1) v
      rw [h1, f₁.vertex_weighted]
      rfl
  refine ⟨⟨F, hv⟩, rfl, ?_, ?_⟩
  · exact VertexWeightedHom.ext_toVertex
      (congrArg DirectedHypergraph.Hom.toVertex hF0)
  · exact VertexWeightedHom.ext_toVertex
      (congrArg DirectedHypergraph.Hom.toVertex hF1)

/-- Proposition 3.4 (, `\chi = e`): if two edge-weighted morphisms are one-step
homotopic as hypergraph morphisms via `F`, then `F` is edge-weighted and witnesses an
edge-weighted one-step homotopy. -/
theorem proposition_3_4_edge {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f₀ f₁ : EdgeWeightedHom G H}
    {F : DirectedHypergraph.Hom G.boxProdLine1.toDirectedHypergraph H.toDirectedHypergraph}
    (hF0 : F.comp G.toDirectedHypergraph.inlHom = f₀.toHom)
    (hF1 : F.comp G.toDirectedHypergraph.inrHom = f₁.toHom) :
    ∃ Fe : EdgeWeightedHom G.boxProdLine1 H,
      Fe.toHom = F ∧ Fe.comp G.inlEdgeHom = f₀ ∧ Fe.comp G.inrEdgeHom = f₁ := by
  have hF0v : (fun v : V ↦ F.toVertex (v, 0)) = f₀.toVertex :=
    congrArg DirectedHypergraph.Hom.toVertex hF0
  have hF1v : (fun v : V ↦ F.toVertex (v, 1)) = f₁.toVertex :=
    congrArg DirectedHypergraph.Hom.toVertex hF1
  have he : IsEdgeWeighted F := by
    refine (isEdgeWeighted_iff F).mpr fun {X Y} hXY ↦ ?_
    rcases hXY with ⟨A, B, i, hAB, hpair⟩ | ⟨A, i, j, hA, hij, hpair⟩
    · injection hpair with hX hY
      subst hX hY
      rw [image_prod_singleton_eq_comp, image_prod_singleton_eq_comp,
        G.boxProdLine1_subsetWeight_prod_singleton, G.boxProdLine1_subsetWeight_prod_singleton]
      fin_cases i
      · simp only [Fin.zero_eta]
        rw [hF0v]
        exact (isEdgeWeighted_iff f₀.toHom).mp f₀.edge_weighted hAB
      · simp only [Fin.mk_one]
        rw [hF1v]
        exact (isEdgeWeighted_iff f₁.toHom).mp f₁.edge_weighted hAB
    · injection hpair with hX hY
      subst hX hY
      rcases hij with ⟨rfl, rfl⟩
      rw [image_prod_singleton_eq_comp, image_prod_singleton_eq_comp, hF0v, hF1v,
        G.boxProdLine1_subsetWeight_prod_singleton, G.boxProdLine1_subsetWeight_prod_singleton]
      rcases hA with ⟨B, hAB⟩ | ⟨B, hBA⟩
      · exact ⟨((isEdgeWeighted_iff f₀.toHom).mp f₀.edge_weighted hAB).1,
          ((isEdgeWeighted_iff f₁.toHom).mp f₁.edge_weighted hAB).1⟩
      · exact ⟨((isEdgeWeighted_iff f₀.toHom).mp f₀.edge_weighted hBA).2,
          ((isEdgeWeighted_iff f₁.toHom).mp f₁.edge_weighted hBA).2⟩
  refine ⟨⟨F, he⟩, rfl, ?_, ?_⟩
  · exact EdgeWeightedHom.ext_toVertex hF0v
  · exact EdgeWeightedHom.ext_toVertex hF1v

/-- Proposition 3.4 (, `\chi = s`): if two strong-weighted morphisms are one-step
homotopic as hypergraph morphisms via `F`, then `F` is strong-weighted and witnesses a
strong-weighted one-step homotopy. -/
theorem proposition_3_4_strong {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f₀ f₁ : StrongWeightedHom G H}
    {F : DirectedHypergraph.Hom G.boxProdLine1.toDirectedHypergraph H.toDirectedHypergraph}
    (hF0 : F.comp G.toDirectedHypergraph.inlHom = f₀.toHom)
    (hF1 : F.comp G.toDirectedHypergraph.inrHom = f₁.toHom) :
    ∃ Fs : StrongWeightedHom G.boxProdLine1 H,
      Fs.toHom = F ∧ Fs.comp G.inlStrongHom = f₀ ∧ Fs.comp G.inrStrongHom = f₁ := by
  rcases proposition_3_4_vertex (f₀ := f₀.toVertexWeightedHom) (f₁ := f₁.toVertexWeightedHom)
    hF0 hF1 with ⟨Fv, hFv, _, _⟩
  rcases proposition_3_4_edge (f₀ := f₀.toEdgeWeightedHom) (f₁ := f₁.toEdgeWeightedHom)
    hF0 hF1 with ⟨Fe, hFe, _, _⟩
  refine ⟨⟨F, ⟨hFv ▸ Fv.vertex_weighted, hFe ▸ Fe.edge_weighted⟩⟩, rfl, ?_, ?_⟩
  · exact StrongWeightedHom.ext_toVertex
      (congrArg DirectedHypergraph.Hom.toVertex hF0)
  · exact StrongWeightedHom.ext_toVertex
      (congrArg DirectedHypergraph.Hom.toVertex hF1)

/-- Proposition 3.4: for `\chi \in \{v, e, s\}`, any one-step homotopy `F`
between underlying hypergraph morphisms of `\chi`-weighted morphisms lifts to a `\chi`-weighted
one-step homotopy. -/
theorem proposition_3_4 {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R} :
    (∀ {f₀ f₁ : VertexWeightedHom G H},
      DirectedHypergraph.OneStepHomotopic f₀.toHom f₁.toHom →
        VertexWeightedOneStepHomotopic f₀ f₁) ∧
    (∀ {f₀ f₁ : EdgeWeightedHom G H},
      DirectedHypergraph.OneStepHomotopic f₀.toHom f₁.toHom →
        EdgeWeightedOneStepHomotopic f₀ f₁) ∧
    (∀ {f₀ f₁ : StrongWeightedHom G H},
      DirectedHypergraph.OneStepHomotopic f₀.toHom f₁.toHom →
        StrongWeightedOneStepHomotopic f₀ f₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro f₀ f₁ ⟨F, hF0, hF1⟩
    rcases proposition_3_4_vertex hF0 hF1 with ⟨Fv, _, h0, h1⟩
    exact ⟨Fv, h0, h1⟩
  · rintro f₀ f₁ ⟨F, hF0, hF1⟩
    rcases proposition_3_4_edge hF0 hF1 with ⟨Fe, _, h0, h1⟩
    exact ⟨Fe, h0, h1⟩
  · rintro f₀ f₁ ⟨F, hF0, hF1⟩
    rcases proposition_3_4_strong hF0 hF1 with ⟨Fs, _, h0, h1⟩
    exact ⟨Fs, h0, h1⟩

/-! ### Cylinder and nerve box-product isomorphisms (Lemmas 3.5 and 3.6) -/

/-- Canonical bijection `(V ⊕ V) ≃ (V × Fin 2)` sending `Sum.inl v ↦ (v, 0)` and
`Sum.inr v ↦ (v, 1)`. -/
def sumEquivProdFin2 (V : Type*) : (V ⊕ V) ≃ (V × Fin 2) where
  toFun := Sum.elim (fun v ↦ (v, 0)) (fun v ↦ (v, 1))
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by cases x <;> rfl
  right_inv p := by
    rcases p with ⟨v, i⟩
    fin_cases i <;> rfl

lemma cylinderPaths_map_sumEquivProdFin2 {V R : Type*} [CommRing R]
    (G : WeightedDigraph V R) {n : ℕ} {q : ElemPath (V ⊕ V) n}
    (hq : q ∈ G.toWeightedPathComplex.cylinder.paths n) :
    mapElemPath (sumEquivProdFin2 V) q ∈ G.boxProdLine1.toWeightedPathComplex.paths n := by
  rw [WeightedDigraph.mem_toWeightedPathComplex_paths]
  intro j
  rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨m, p, k, hp, hm, hq⟩
  · exact Or.inr ⟨hp j, rfl⟩
  · exact Or.inr ⟨hp j, rfl⟩
  · subst hm
    have hq_eq : q = PathComplex.cylBridge p k := funext hq
    subst hq_eq
    by_cases hj1 : j.succ.val ≤ k.val
    · have hj0 : j.castSucc.val ≤ k.val := by
        simp only [Fin.val_castSucc, Fin.val_succ] at hj1 ⊢; omega
      simp only [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj0,
        PathComplex.cylBridge_of_le p k hj1, sumEquivProdFin2, Equiv.coe_fn_mk, Sum.elim_inl,
        WeightedDigraph.boxProdLine1_adj]
      refine Or.inr ⟨?_, trivial⟩
      have hkm : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hj1' : j.val + 1 ≤ k.val := hj1
      set j' : Fin m := ⟨j.val, by omega⟩
      have hidx0 : (⟨j.castSucc.val, Nat.lt_of_le_of_lt hj0 k.isLt⟩ : Fin (m + 1)) = j'.castSucc :=
        Fin.ext rfl
      have hidx1 : (⟨j.succ.val, Nat.lt_of_le_of_lt hj1 k.isLt⟩ : Fin (m + 1)) = j'.succ :=
        Fin.ext rfl
      rw [hidx0, hidx1]
      exact hp j'
    · by_cases hj0 : j.castSucc.val ≤ k.val
      · have hj1' : k.val < j.succ.val := Nat.lt_of_not_ge hj1
        have hjk : j.val = k.val := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hj0 hj1'
          omega
        simp only [mapElemPath_apply, PathComplex.cylBridge_of_le p k hj0,
          PathComplex.cylBridge_of_gt p k hj1', sumEquivProdFin2, Equiv.coe_fn_mk,
          Sum.elim_inl, Sum.elim_inr, WeightedDigraph.boxProdLine1_adj]
        refine Or.inl ⟨?_, rfl, rfl⟩
        congr 1
      · have hj0' : k.val < j.castSucc.val := Nat.lt_of_not_ge hj0
        have hj1' : k.val < j.succ.val := Nat.lt_of_not_ge hj1
        simp only [mapElemPath_apply, PathComplex.cylBridge_of_gt p k hj0',
          PathComplex.cylBridge_of_gt p k hj1', sumEquivProdFin2, Equiv.coe_fn_mk, Sum.elim_inr,
          WeightedDigraph.boxProdLine1_adj]
        refine Or.inr ⟨?_, trivial⟩
        have hjm : j.val < m + 1 := j.isLt
        have hj0'' : k.val < j.val := hj0'
        set j' : Fin m := ⟨j.val - 1, by omega⟩
        have hidx0 : (⟨j.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = j'.castSucc := by
          ext; simp [j']
        have hidx1 : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j'.succ := by
          ext; simp [j']; omega
        rw [hidx0, hidx1]
        exact hp j'

private lemma extendLastPath {V R : Type*} [CommRing R] (G : WeightedDigraph V R)
    {n : ℕ} {p : ElemPath V n} (hp : p ∈ G.toWeightedPathComplex.paths n)
    {v : V} (hv : G.digraph.Adj (p (Fin.last n)) v) :
    Fin.lastCases v p ∈ G.toWeightedPathComplex.paths (n + 1) := by
  rw [WeightedDigraph.mem_toWeightedPathComplex_paths] at hp ⊢
  intro j
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.succ_last, Fin.lastCases_last, Fin.lastCases_castSucc]; exact hv
  · intro i
    have hc1 : i.castSucc.castSucc = (i.castSucc).castSucc := rfl
    have hc2 : i.castSucc.succ = (i.succ).castSucc := rfl
    rw [hc1, hc2, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hp i

lemma boxProdLine1_paths_map_symm {V R : Type*} [CommRing R]
    (G : WeightedDigraph V R) :
    ∀ {n : ℕ} {r : ElemPath (V × Fin 2) n},
      r ∈ G.boxProdLine1.toWeightedPathComplex.paths n →
        mapElemPath (sumEquivProdFin2 V).symm r ∈ G.toWeightedPathComplex.cylinder.paths n
  | 0, r, _ => by
    rcases h0 : r 0 with ⟨v, i⟩
    fin_cases i
    · have heq : mapElemPath (sumEquivProdFin2 V).symm r =
          mapElemPath Sum.inl (fun _ : Fin 1 ↦ v) := by
        ext j; fin_cases j; simp [mapElemPath_apply, sumEquivProdFin2, h0]
      rw [heq]
      exact PathComplex.inl_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex
        (G.toWeightedPathComplex.singleton_mem v)
    · have heq : mapElemPath (sumEquivProdFin2 V).symm r =
          mapElemPath Sum.inr (fun _ : Fin 1 ↦ v) := by
        ext j; fin_cases j; simp [mapElemPath_apply, sumEquivProdFin2, h0]
      rw [heq]
      exact PathComplex.inr_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex
        (G.toWeightedPathComplex.singleton_mem v)
  | n + 1, r, hr => by
    rw [WeightedDigraph.mem_toWeightedPathComplex_paths] at hr
    have hinit : Fin.init r ∈ G.boxProdLine1.toWeightedPathComplex.paths n := fun j ↦ by
      simpa [Fin.init] using hr j.castSucc
    have ih := boxProdLine1_paths_map_symm G hinit
    have hlast := hr (Fin.last n)
    rw [WeightedDigraph.boxProdLine1_adj] at hlast
    rcases ih with ⟨p, hp, hpeq⟩ | ⟨p, hp, hpeq⟩ | ⟨m, p, k, hp, hm, hkeq⟩
    · have h0 : r (Fin.last n).castSucc = (p (Fin.last n), 0) := by
        have h := congrArg (sumEquivProdFin2 V) (congrFun hpeq (Fin.last n))
        dsimp only [mapElemPath_apply, Fin.init] at h
        rw [(sumEquivProdFin2 V).apply_symm_apply] at h; exact h
      rw [h0] at hlast
      rcases hlast with ⟨hv, _, h1⟩ | ⟨hadj, h0'⟩
      · have heq : mapElemPath (sumEquivProdFin2 V).symm r =
            PathComplex.cylBridge p (Fin.last n) := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · rw [PathComplex.cylBridge_of_gt p (Fin.last n) (by simp [Fin.last])]
            have hr1 : r (Fin.last (n + 1)) = (p (Fin.last n), 1) := by
              rw [← Fin.succ_last]; exact Prod.ext hv.symm h1
            simp only [mapElemPath_apply, hr1]; rfl
          · intro i
            rw [PathComplex.cylBridge_of_le p (Fin.last n) (by dsimp [Fin.last]; omega)]
            have hi := congrFun hpeq i; simpa [mapElemPath_apply, Fin.init] using hi
        rw [heq]
        exact PathComplex.cylBridge_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex
          hp (Fin.last n)
      · let p' : ElemPath V (n + 1) := Fin.lastCases (r (Fin.last n).succ).1 p
        have hp' : p' ∈ G.toWeightedPathComplex.paths (n + 1) := extendLastPath G hp hadj
        have heq : mapElemPath (sumEquivProdFin2 V).symm r = mapElemPath Sum.inl p' := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · have hr0 : r (Fin.last (n + 1)) = ((r (Fin.last n).succ).1, 0) := by
              rw [← Fin.succ_last]; exact Prod.ext rfl h0'.symm
            simp only [mapElemPath_apply, hr0, p', Fin.lastCases_last]; rfl
          · intro i
            have hi := congrFun hpeq i
            simpa [mapElemPath_apply, Fin.init, p', Fin.lastCases_castSucc] using hi
        rw [heq]
        exact PathComplex.inl_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex hp'
    · have h1 : r (Fin.last n).castSucc = (p (Fin.last n), 1) := by
        have h := congrArg (sumEquivProdFin2 V) (congrFun hpeq (Fin.last n))
        dsimp only [mapElemPath_apply, Fin.init] at h
        rw [(sumEquivProdFin2 V).apply_symm_apply] at h; exact h
      rw [h1] at hlast
      rcases hlast with ⟨_, h10, _⟩ | ⟨hadj, h1'⟩
      · exact False.elim (one_ne_zero h10)
      · let p' : ElemPath V (n + 1) := Fin.lastCases (r (Fin.last n).succ).1 p
        have hp' : p' ∈ G.toWeightedPathComplex.paths (n + 1) := extendLastPath G hp hadj
        have heq : mapElemPath (sumEquivProdFin2 V).symm r = mapElemPath Sum.inr p' := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · have hr1 : r (Fin.last (n + 1)) = ((r (Fin.last n).succ).1, 1) := by
              rw [← Fin.succ_last]; exact Prod.ext rfl h1'.symm
            simp only [mapElemPath_apply, hr1, p', Fin.lastCases_last]; rfl
          · intro i
            have hi := congrFun hpeq i
            simpa [mapElemPath_apply, Fin.init, p', Fin.lastCases_castSucc] using hi
        rw [heq]
        exact PathComplex.inr_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex hp'
    · subst hm
      have hlast_gt : k.val < (Fin.last (m + 1)).val := by dsimp [Fin.last]; omega
      have h1 : r (Fin.last (m + 1)).castSucc = (p (Fin.last m), 1) := by
        have h := congrArg (sumEquivProdFin2 V) (hkeq (Fin.last (m + 1)))
        rw [PathComplex.cylBridge_of_gt p k hlast_gt] at h
        dsimp only [mapElemPath_apply, Fin.init] at h
        rw [(sumEquivProdFin2 V).apply_symm_apply] at h; exact h
      rw [h1] at hlast
      rcases hlast with ⟨_, h10, _⟩ | ⟨hadj, h1'⟩
      · exact False.elim (one_ne_zero h10)
      · let p' : ElemPath V (m + 1) := Fin.lastCases (r (Fin.last (m + 1)).succ).1 p
        have hp' : p' ∈ G.toWeightedPathComplex.paths (m + 1) := extendLastPath G hp hadj
        have heq : mapElemPath (sumEquivProdFin2 V).symm r =
            PathComplex.cylBridge p' k.castSucc := by
          ext j
          refine Fin.lastCases ?_ ?_ j
          · have hgt : k.castSucc.val < (Fin.last (m + 2)).val := by
              simp only [Fin.val_castSucc, Fin.val_last]; omega
            rw [PathComplex.cylBridge_of_gt p' k.castSucc hgt]
            have hr1 : r (Fin.last (m + 2)) = ((r (Fin.last (m + 1)).succ).1, 1) := by
              rw [← Fin.succ_last]; exact Prod.ext rfl h1'.symm
            simp only [mapElemPath_apply, hr1]
            have hidx : (⟨(Fin.last (m + 2)).val - 1, by omega⟩ : Fin (m + 2)) =
                Fin.last (m + 1) := by
              ext; simp
            rw [hidx]; simp only [p', Fin.lastCases_last]; rfl
          · intro i
            have hi := hkeq i
            dsimp only [mapElemPath_apply, Fin.init] at hi ⊢
            rw [hi]
            refine Fin.lastCases ?_ ?_ i
            · have hlt : k.val < (Fin.last (m + 1)).val := by dsimp [Fin.last]; omega
              have hlt' : k.castSucc.val < (Fin.last (m + 1)).castSucc.val := by
                simp only [Fin.val_castSucc, Fin.val_last]; omega
              rw [PathComplex.cylBridge_of_gt p k hlt,
                PathComplex.cylBridge_of_gt p' k.castSucc hlt']
              simp only [Sum.inr.injEq, p']
              have hidx : (⟨(Fin.last (m + 1)).castSucc.val - 1, by omega⟩ : Fin (m + 2)) =
                  (Fin.last m).castSucc := by
                ext; simp
              rw [hidx, Fin.lastCases_castSucc]
              rfl
            · intro i₀
              by_cases hik : i₀.castSucc.val ≤ k.val
              · rw [PathComplex.cylBridge_of_le p k hik,
                  PathComplex.cylBridge_of_le p' k.castSucc (by dsimp at hik ⊢; omega)]
                simp only [Sum.inl.injEq, p']
                have hidx : (⟨i₀.castSucc.castSucc.val, i₀.castSucc.isLt⟩ : Fin (m + 2)) =
                    i₀.castSucc :=
                  Fin.ext rfl
                rw [hidx, Fin.lastCases_castSucc]
                rfl
              · have hik' : k.val < i₀.castSucc.val := Nat.lt_of_not_ge hik
                rw [PathComplex.cylBridge_of_gt p k hik',
                  PathComplex.cylBridge_of_gt p' k.castSucc (by dsimp at hik' ⊢; omega)]
                simp only [Sum.inr.injEq, p']
                have hidx : (⟨i₀.castSucc.castSucc.val - 1, by omega⟩ : Fin (m + 2)) =
                    (⟨i₀.castSucc.val - 1, by omega⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
                rw [hidx, Fin.lastCases_castSucc]
        rw [heq]
        exact PathComplex.cylBridge_mem_cylinderPaths G.toWeightedPathComplex.toPathComplex
          hp' k.castSucc

/-- Lemma 3.5: for `I_1 = (0 \to 1)` and any loopless weighted digraph
`G^\delta`, the cylinder weighted path complex `{\mathfrak{D}^w(G^\delta)^\uparrow}^\delta` is
isomorphic to `\mathfrak{D}^w(G^\delta \Box I_1)` via `(V ⊕ V) ≃ (V × Fin 2)`. -/
def digraphBoxLine1IsoCylinder {V R : Type*} [CommRing R] (G : WeightedDigraph V R) :
    WeightedPathComplex.Iso G.toWeightedPathComplex.cylinder
      G.boxProdLine1.toWeightedPathComplex where
  hom :=
    { toFun := sumEquivProdFin2 V
      map_path := cylinderPaths_map_sumEquivProdFin2 G
      weight_comp := fun x ↦ by cases x <;> rfl }
  inv :=
    { toFun := (sumEquivProdFin2 V).symm
      map_path := boxProdLine1_paths_map_symm G
      weight_comp := fun ⟨v, i⟩ ↦ by fin_cases i <;> rfl }
  inv_comp_hom := by
    ext1; funext x; exact (sumEquivProdFin2 V).symm_apply_apply x
  hom_comp_inv := by
    ext1; funext p; exact (sumEquivProdFin2 V).apply_symm_apply p

/-- Transitivity of weighted path complex isomorphisms. -/
def WeightedPathComplex.Iso.trans {U V W R : Type*} [CommRing R]
    {P : WeightedPathComplex U R} {Q : WeightedPathComplex V R} {S : WeightedPathComplex W R}
    (e₁ : WeightedPathComplex.Iso P Q) (e₂ : WeightedPathComplex.Iso Q S) :
    WeightedPathComplex.Iso P S where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [WeightedPathComplex.Hom.comp_assoc, ← WeightedPathComplex.Hom.comp_assoc e₂.inv,
      e₂.inv_comp_hom, WeightedPathComplex.Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [WeightedPathComplex.Hom.comp_assoc, ← WeightedPathComplex.Hom.comp_assoc e₁.hom,
      e₁.hom_comp_inv, WeightedPathComplex.Hom.id_comp, e₂.hom_comp_inv]

lemma prod_singleton_mem_boxProdLine1_incidentSetSet {V : Type*} [Fintype V]
    (G : DirectedHypergraph V) {C : Set V} (hC : C ∈ G.incidentSetSet) (i : Fin 2) :
    C ×ˢ ({i} : Set (Fin 2)) ∈ G.boxProdLine1.incidentSetSet := by
  rcases hC with ⟨B, hCB⟩ | ⟨A, hAC⟩
  · exact Or.inl ⟨B ×ˢ ({i} : Set (Fin 2)), G.prod_singleton_mem_boxProdLine1_edges hCB i⟩
  · exact Or.inr ⟨A ×ˢ ({i} : Set (Fin 2)), G.prod_singleton_mem_boxProdLine1_edges hAC i⟩

private lemma exists_eq_prod_singleton_of_mem_boxProdLine1_incidentSetSet
    {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {D : Set (V × Fin 2)} (hD : D ∈ G.boxProdLine1.incidentSetSet) :
    ∃ (C : Set V) (i : Fin 2), C ∈ G.incidentSetSet ∧ D = C ×ˢ ({i} : Set (Fin 2)) := by
  rcases hD with ⟨E, hDE⟩ | ⟨E, hED⟩
  · rcases hDE with ⟨A, B, i, hAB, hpair⟩ | ⟨A, i, _, hA, _, hpair⟩
    · injection hpair with h1 _; exact ⟨A, i, Or.inl ⟨B, hAB⟩, h1⟩
    · injection hpair with h1 _; exact ⟨A, i, hA, h1⟩
  · rcases hED with ⟨A, B, i, hAB, hpair⟩ | ⟨A, _, j, hA, _, hpair⟩
    · injection hpair with _ h2; exact ⟨B, i, Or.inr ⟨A, hAB⟩, h2⟩
    · injection hpair with _ h2; exact ⟨A, j, hA, h2⟩

private lemma fst_image_prod_singleton {V : Type*} (C : Set V) (i : Fin 2) :
    Prod.fst '' (C ×ˢ ({i} : Set (Fin 2))) = C := by
  ext v
  simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, _⟩, rfl⟩; exact ha
  · intro hv; exact ⟨v, i, ⟨hv, rfl⟩, rfl⟩

lemma fst_image_mem_incidentSetSet {V : Type*} [Fintype V] (G : DirectedHypergraph V)
    {D : Set (V × Fin 2)} (hD : D ∈ G.boxProdLine1.incidentSetSet) :
    Prod.fst '' D ∈ G.incidentSetSet := by
  rcases exists_eq_prod_singleton_of_mem_boxProdLine1_incidentSetSet G hD with ⟨C, i, hC, hD'⟩
  rw [hD', fst_image_prod_singleton]
  exact hC

private lemma exists_zero_mem_prod_singleton {V : Type*} {C : Set V} (hC : C.Nonempty)
    (i : Fin 2) :
    (∃ v : V, (v, (0 : Fin 2)) ∈ C ×ˢ ({i} : Set (Fin 2))) ↔ i = 0 := by
  simp only [Set.mem_prod, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, _, hi⟩; exact hi.symm
  · rintro rfl; rcases hC with ⟨v, hv⟩; exact ⟨v, hv, rfl⟩

private lemma ite_exists_zero_mem_prod_singleton {V : Type*} {C : Set V} (hC : C.Nonempty)
    (i : Fin 2) {inst : Decidable (∃ v : V, (v, (0 : Fin 2)) ∈ C ×ˢ ({i} : Set (Fin 2)))} :
    (@ite _ (∃ v : V, (v, (0 : Fin 2)) ∈ C ×ˢ ({i} : Set (Fin 2))) inst (0 : Fin 2) 1) = i := by
  simp only [exists_zero_mem_prod_singleton hC]
  fin_cases i <;> rfl

/-- Lemma 3.6 (, weighted digraph level): for any weighted directed hypergraph
`G^\delta`, `\mathfrak{N}^w(G^\delta) \Box I_1 \simeq \mathfrak{N}^w(G^\delta \Box I_1)`. -/
noncomputable def nerveBoxLine1Iso {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedDigraph.Iso G.toWeightedDigraph.boxProdLine1 G.boxProdLine1.toWeightedDigraph where
  hom :=
    { toFun := fun p ↦ ⟨p.1.1 ×ˢ ({p.2} : Set (Fin 2)),
        prod_singleton_mem_boxProdLine1_incidentSetSet G.toDirectedHypergraph p.1.2 p.2⟩
      map_adj := fun {p q} hpq ↦ by
        rcases hpq with ⟨hC, hij⟩ | ⟨hadj, hi⟩
        · rw [WeightedDirectedHypergraph.toWeightedDigraph_adj, ← hC]
          exact G.toDirectedHypergraph.step_mem_boxProdLine1_edges p.1.2 hij
        · rw [WeightedDirectedHypergraph.toWeightedDigraph_adj, ← hi]
          exact G.toDirectedHypergraph.prod_singleton_mem_boxProdLine1_edges hadj p.2
      weight_comp := fun p ↦ G.boxProdLine1_subsetWeight_prod_singleton p.1.1 p.2 }
  inv :=
    { toFun := fun D ↦ by
        classical
        exact (⟨Prod.fst '' D.1, fst_image_mem_incidentSetSet G.toDirectedHypergraph D.2⟩,
          if ∃ v : V, (v, (0 : Fin 2)) ∈ D.1 then 0 else 1)
      map_adj := fun {D₁ D₂} hD ↦ by
        classical
        rcases hD with ⟨A, B, i, hAB, hpair⟩ | ⟨A, i, j, hA, hij, hpair⟩
        · injection hpair with h1 h2
          have hA_ne := G.toDirectedHypergraph.nonempty_of_mem_incidentSetSet (Or.inl ⟨B, hAB⟩)
          have hB_ne := G.toDirectedHypergraph.nonempty_of_mem_incidentSetSet (Or.inr ⟨A, hAB⟩)
          rw [WeightedDigraph.boxProdLine1_adj]
          refine Or.inr ⟨?_, ?_⟩
          · dsimp only
            rw [WeightedDirectedHypergraph.toWeightedDigraph_adj]
            dsimp only
            rw [h1, h2, fst_image_prod_singleton, fst_image_prod_singleton]
            exact hAB
          · dsimp only
            simp only [h1, h2, exists_zero_mem_prod_singleton hA_ne,
              exists_zero_mem_prod_singleton hB_ne]
        · injection hpair with h1 h2
          have hA_ne := G.toDirectedHypergraph.nonempty_of_mem_incidentSetSet hA
          rcases hij with ⟨rfl, rfl⟩
          rw [WeightedDigraph.boxProdLine1_adj]
          refine Or.inl ⟨?_, ?_⟩
          · ext1; dsimp only
            rw [h1, h2, fst_image_prod_singleton, fst_image_prod_singleton]
          · dsimp only
            simp only [h1, h2, exists_zero_mem_prod_singleton hA_ne]
            simp [lineDigraph1]
      weight_comp := fun D ↦ by
        classical
        rcases exists_eq_prod_singleton_of_mem_boxProdLine1_incidentSetSet
          G.toDirectedHypergraph D.2 with ⟨C, i, _, hD⟩
        dsimp only [WeightedDigraph.boxProdLine1_weight,
          WeightedDirectedHypergraph.toWeightedDigraph_weight]
        rw [hD, fst_image_prod_singleton, G.boxProdLine1_subsetWeight_prod_singleton] }
  inv_comp_hom := by
    ext1; funext ⟨C, i⟩
    have hC_ne := G.toDirectedHypergraph.nonempty_of_mem_incidentSetSet C.2
    ext1
    · exact Subtype.ext (fst_image_prod_singleton C.1 i)
    · exact ite_exists_zero_mem_prod_singleton hC_ne i
  hom_comp_inv := by
    classical
    ext1; funext D
    rcases exists_eq_prod_singleton_of_mem_boxProdLine1_incidentSetSet
      G.toDirectedHypergraph D.2 with ⟨C, i, hC, hD⟩
    have hC_ne := G.toDirectedHypergraph.nonempty_of_mem_incidentSetSet hC
    apply Subtype.ext
    change (Prod.fst '' D.1) ×ˢ
      ({if ∃ v : V, (v, (0 : Fin 2)) ∈ D.1 then (0 : Fin 2) else 1} : Set (Fin 2)) = D.1
    simp only [hD, fst_image_prod_singleton, ite_exists_zero_mem_prod_singleton hC_ne]

/-- Lemma 3.6: for any weighted directed hypergraph `G^\delta`, the cylinder
weighted path complex `{\mathfrak{D}^w(\mathfrak{N}^w(G^\delta))^\uparrow}^\delta` is
isomorphic to `\mathfrak{D}^w(\mathfrak{N}^w(G^\delta \Box I_1))`. -/
noncomputable def nervePathBoxLine1Iso {V R : Type*} [Fintype V] [CommRing R]
    (G : WeightedDirectedHypergraph V R) :
    WeightedPathComplex.Iso G.toWeightedDigraph.toWeightedPathComplex.cylinder
      G.boxProdLine1.toWeightedDigraph.toWeightedPathComplex :=
  (digraphBoxLine1IsoCylinder G.toWeightedDigraph).trans
    (nerveBoxLine1Iso G).mapWeightedPathComplexIso

/-! ### Homotopy invariance of edge-weighted hypergraph homology (Theorems 3.7 and 3.8) -/

private lemma weightedHomotopic_mapWeightedDigraph_of_edgeWeightedHomotopic
    {V W R : Type*} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f g : EdgeWeightedHom G H} (hfg : EdgeWeightedHomotopic f g) :
    WeightedHomotopic f.mapWeightedDigraph.mapWeightedPathComplex
      g.mapWeightedDigraph.mapWeightedPathComplex := by
  induction hfg with
  | rel f' g' hstep =>
    rcases hstep with ⟨F, hF0, hF1⟩
    refine Relation.EqvGen.rel _ _ ⟨F.mapWeightedDigraph.mapWeightedPathComplex.comp
      (nervePathBoxLine1Iso G).hom, ?_, ?_⟩
    · ext1
      funext C
      apply Subtype.ext
      change F.toVertex '' (C.1 ×ˢ ({0} : Set (Fin 2))) = f'.toVertex '' C.1
      rw [image_prod_singleton_eq_comp]
      have hF0v : (fun v : V ↦ F.toVertex (v, 0)) = f'.toVertex :=
        congrArg (fun φ : EdgeWeightedHom G H ↦ φ.toVertex) hF0
      rw [hF0v]
    · ext1
      funext C
      apply Subtype.ext
      change F.toVertex '' (C.1 ×ˢ ({1} : Set (Fin 2))) = g'.toVertex '' C.1
      rw [image_prod_singleton_eq_comp]
      have hF1v : (fun v : V ↦ F.toVertex (v, 1)) = g'.toVertex :=
        congrArg (fun φ : EdgeWeightedHom G H ↦ φ.toVertex) hF1
      rw [hF1v]
  | refl f' =>
    exact Relation.EqvGen.refl _
  | symm _ _ _ ih =>
    exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 =>
    exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Theorem 3.7: if `f^e, g^e : G^\delta \to H^\delta` are edge-weighted
homotopic morphisms of weighted directed hypergraphs and `|A|` is invertible in `R` for every
`A \in \mathbf{P}_{01}(G)`, then `f_* = g_* : H_n^{\mathbf{e}}(G^\delta) \to
H_n^{\mathbf{e}}(H^\delta)` for all `n \ge 0`. -/
theorem theorem_3_7 {V W : Type u} {R : Type v} [Fintype V] [Fintype W] [CommRing R]
    {G : WeightedDirectedHypergraph V R} {H : WeightedDirectedHypergraph W R}
    {f g : EdgeWeightedHom G H}
    (hfg : EdgeWeightedHomotopic f g)
    (hunit : ∀ A ∈ G.incidentSetSet, IsUnit (G.subsetWeight A))
    (n : ℕ) :
    edgeWeightedHomologyMap f n = edgeWeightedHomologyMap g n :=
  theorem_2_6 (weightedHomotopic_mapWeightedDigraph_of_edgeWeightedHomotopic hfg)
    (fun C ↦ hunit C.1 C.2) n

/-- Canonical unit-weight lift `G^1` of a directed hypergraph `G` with `\delta_V \equiv 1`,
representing objects of the subcategory `\mathcal{DH}^1`. -/
def DirectedHypergraph.toUnitWeighted {V : Type*} (R : Type*) [Fintype V] [CommRing R]
    (G : DirectedHypergraph V) : WeightedDirectedHypergraph V R where
  toDirectedHypergraph := G
  weight _ := 1

/-- Theorem 3.8: if `R` is an algebra over `\mathbb{Q}`, then edge-weighted
path homology `H_*^{\mathbf{e}}(-, R)` is homotopy invariant on the subcategory
`h\mathcal{DH}^1` where `\delta_V \equiv 1`. -/
theorem theorem_3_8 {V W : Type u} {R : Type v} [Fintype V] [Fintype W] [CommRing R]
    [Algebra ℚ R]
    {G : DirectedHypergraph V} {H : DirectedHypergraph W}
    {f g : EdgeWeightedHom (G.toUnitWeighted R) (H.toUnitWeighted R)}
    (hfg : EdgeWeightedHomotopic f g)
    (n : ℕ) :
    edgeWeightedHomologyMap f n = edgeWeightedHomologyMap g n := by
  refine theorem_3_7 hfg (fun A hA ↦ ?_) n
  classical
  have hA_ne : A.Nonempty := G.nonempty_of_mem_incidentSetSet hA
  have hcard_pos : 0 < A.toFinset.card := Finset.card_pos.mpr (Set.toFinset_nonempty.mpr hA_ne)
  have hcard_ne : (A.toFinset.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  rw [(G.toUnitWeighted R).subsetWeight_eq_sum]
  simp only [DirectedHypergraph.toUnitWeighted, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine IsUnit.of_mul_eq_one (algebraMap ℚ R (A.toFinset.card : ℚ)⁻¹) ?_
  have hcast : ((A.toFinset.card : ℕ) : R) = algebraMap ℚ R (A.toFinset.card : ℚ) := by
    simp
  rw [hcast, ← map_mul, mul_inv_cancel₀ hcard_ne, map_one]

end DirectedHypergraphs

end Papers.arxiv_2204_07813
