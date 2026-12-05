module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, Fu-Tao Hu,
   "Spectra of Weighted Uniform Hypertrees", arXiv:2203.15339, https://arxiv.org/abs/2203.15339,
   DOI: https://doi.org/10.37236/10942. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Wiener
public import Papers.arxiv_2203_15339.Defs

/-!
# Subhypertrees, Pendant Hyperedges, and Hyperedge-Deletion Eigenvalue Lifting

Subhypertree structure, vertex-induced subhypertree characterizations on Berge-acyclic uniform
hypergraphs, pendant hyperedges and isolated-vertex cleanup `H \ e`, and eigenvalue lifting of
`weightedAdjTensor` under hyperedge deletion (`arXiv:2203.15339`, Section 2.3, proved under standard
Lean axioms).

## Main declarations
- **Subhypertrees**: `IsSubhypertree`, `isSubhypertree_iff`, `isAcyclic_of_isSubhypergraph`,
  `eq_induce_of_isSubhypergraph_of_isConnected`, `IsSubhypertree.eq_induce`,
  `isConnected_induce_of_mem_components`, `induce_induce_of_mem_components`,
  `isSubhypertree_induce_of_mem_components`, `isHypertree_trivialOn_singleton`.
- **Pendant hyperedges and `H \ e`**: `deleteEdgeIsolated`,
  `setOf_incEdges_eq_singleton_eq_degree_one`, `deleteEdgeIsolated_vertexSet_of_mem`,
  `isSubhypergraph_deleteEdgeIsolated`, `isUniform_deleteEdgeIsolated`,
  `size_deleteEdgeIsolated_add_one`, `IsPendantEdge`, `IsPendantEdge.existsUnique_degree_ne_one`,
  `IsPendantEdge.two_le_degree_of_ne_one`, `IsPendantEdge.edgeSet_deleteEdgeIsolated_nonempty`,
  `IsPendantEdge.isConnected_deleteEdgeIsolated`, `IsPendantEdge.isSubhypertree_deleteEdgeIsolated`,
  `IsPendantEdge.size_deleteEdgeIsolated_add_one`.
- **Eigenvalue lifting along `H \ e`**: `incEdgesFinset_subset_of_isSubhypergraph`,
  `prod_vertFinsetOf_eq_of_isSubhypergraph`, `isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated`,
  `IsPendantEdge.isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated`.

## Source correspondence
- `main.tex`, Section 2.3 (lines 368–375):
  `IsSubhypertree`, `deleteEdgeIsolated`, `IsPendantEdge`.
-  (lines 377–402):
  `isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated`,
  `IsPendantEdge.isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated`.

## Formalization Notes
None.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section Subhypertrees
variable {V : Type*}

/-- `H'` is a *subhypertree* of `H` if `H'` is a subhypergraph of `H` and `H'` is a hypertree. -/
def IsSubhypertree (H' H : Hypergraph V) : Prop := H'.IsSubhypergraph H ∧ H'.IsHypertree

lemma isSubhypertree_def (H' H : Hypergraph V) :
    IsSubhypertree H' H ↔ H'.IsSubhypergraph H ∧ H'.IsHypertree := by rfl

@[simp, grind =] theorem isSubhypertree_iff {H' H : Hypergraph V} :
    IsSubhypertree H' H ↔ H'.IsSubhypergraph H ∧ H'.IsHypertree := by rfl

/-- Every subhypertree of `H` is a subhypergraph of `H`. -/
theorem IsSubhypertree.isSubhypergraph {H' H : Hypergraph V} (h : IsSubhypertree H' H) :
    H'.IsSubhypergraph H := h.1

/-- Every subhypertree of `H` is a hypertree. -/
theorem IsSubhypertree.isHypertree {H' H : Hypergraph V} (h : IsSubhypertree H' H) :
    H'.IsHypertree := h.2

/-- Every hypertree is a subhypertree of itself. -/
theorem IsSubhypertree.refl {H : Hypergraph V} (hH : H.IsHypertree) : IsSubhypertree H H :=
  ⟨IsSubhypergraph.refl H, hH⟩

/-- Transitivity of the subhypertree relation. -/
theorem IsSubhypertree.trans {H₁ H₂ H₃ : Hypergraph V} (h₁₂ : IsSubhypertree H₁ H₂)
    (h₂₃ : IsSubhypertree H₂ H₃) : IsSubhypertree H₁ H₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2⟩

/-- Every subhypertree of a `k`-uniform hypergraph is `k`-uniform. -/
theorem IsSubhypertree.isUniform {H' H : Hypergraph V} {k : ℕ} (h : IsSubhypertree H' H)
    (hu : H.IsUniform k) : H'.IsUniform k := by
  rw [isUniform_def] at hu ⊢; exact fun e he ↦ hu e ((isSubhypergraph_iff.mp h.1).2 he)

/-- Every subhypertree of a vertex-finite hypergraph has finite vertex set. -/
theorem IsSubhypertree.finite_vertexSet {H' H : Hypergraph V} (h : IsSubhypertree H' H)
    (hV : V(H).Finite) : V(H').Finite :=
  hV.subset (isSubhypergraph_iff.mp h.1).1

/-- Berge acyclicity is hereditary under subhypergraph inclusion. -/
theorem isAcyclic_of_isSubhypergraph {H' H : Hypergraph V} (hA : H.IsAcyclic)
    (hsub : H'.IsSubhypergraph H) : H'.IsAcyclic := by
  rw [isAcyclic_def] at hA ⊢; intro u w hw; rw [Walk.isCycle_iff] at hw
  refine hA (w.ofSubhypergraph hsub) ?_
  rw [Walk.isCycle_iff, w.length_ofSubhypergraph, w.vertices_ofSubhypergraph,
    w.edges_ofSubhypergraph]
  exact hw

/-- Every connected subhypergraph `H'` of a `k`-uniform (`2 ≤ k`) Berge-acyclic hypergraph `H` is
equal to the vertex-induced subhypergraph `H.induce V(H')`. -/
theorem eq_induce_of_isSubhypergraph_of_isConnected {H' H : Hypergraph V} {k : ℕ}
    (hk : 2 ≤ k) (hu : H.IsUniform k) (hA : H.IsAcyclic) (hsub : H'.IsSubhypergraph H)
    (hc : H'.IsConnected) : H' = H.induce V(H') := by
  rcases isSubhypergraph_iff.mp hsub with ⟨hV, hE⟩
  refine Hypergraph.ext ?_ ?_
  · rw [induce_vertexSet, Set.inter_eq_right.mpr hV]
  · ext e; rw [mem_induce_edgeSet_iff]
    refine ⟨fun he ↦ ⟨hE he, H'.subset_vertexSet_of_mem_edgeSet he⟩, fun ⟨heH, heV⟩ ↦ ?_⟩
    by_contra hnot
    have hcard : 1 < e.ncard := by rw [hu.ncard_eq heH]; omega
    obtain ⟨u, v, hue, hve, huv⟩ := (Set.one_lt_ncard_iff (hu.finite_of_mem heH)).mp hcard
    obtain ⟨p, hp⟩ := (H'.isConnected_iff_exists_isPath.mp hc).2 (heV hue) (heV hve)
    have hplen : 0 < p.length := p.length_pos_of_ne huv
    let p₀ : H.Walk u v := p.ofSubhypergraph hsub
    let c : H.Walk v v := .cons e heH hve hue huv.symm p₀
    have hc_cyc : c.IsCycle := by
      rw [Walk.isCycle_iff]; rcases Walk.isPath_iff.mp hp with ⟨hpv, hpe⟩
      refine ⟨?_, by simpa [c, p₀] using hpv, ?_⟩
      · simp only [c, Walk.length_cons, p₀, Walk.length_ofSubhypergraph]; omega
      · simp only [c, Walk.edges_cons, p₀, Walk.edges_ofSubhypergraph, List.nodup_cons]
        exact ⟨fun hm ↦ hnot (p.mem_edgeSet_of_mem_edges hm), hpe⟩
    exact (isAcyclic_def H).mp hA c hc_cyc

/-- Every subhypertree `H'` of a `k`-uniform (`2 ≤ k`) Berge-acyclic hypergraph `H` is induced by
its vertex set `V(H')`. -/
theorem IsSubhypertree.eq_induce {H' H : Hypergraph V} {k : ℕ} (hsub : IsSubhypertree H' H)
    (hk : 2 ≤ k) (hu : H.IsUniform k) (hA : H.IsAcyclic) : H' = H.induce V(H') :=
  eq_induce_of_isSubhypergraph_of_isConnected hk hu hA hsub.isSubhypergraph
    hsub.isHypertree.isConnected

/-- The subhypergraph induced by any connected component `C ∈ G.components` of `G` is connected. -/
theorem isConnected_induce_of_mem_components {G : Hypergraph V} {C : Set V}
    (hC : C ∈ G.components) : (G.induce C).IsConnected := by
  have hCV : C ⊆ V(G) := G.subset_vertexSet_of_mem_components hC
  have hVC : V(G.induce C) = C := by rw [induce_vertexSet, Set.inter_eq_right.mpr hCV]
  rw [isConnected_def]
  refine ⟨by rw [hVC]; exact G.nonempty_of_mem_components hC, fun u hu v hv ↦ ?_⟩
  have huC : u ∈ C := by rwa [← hVC]
  have hvC : v ∈ C := by rwa [← hVC]
  have hreachG : G.VertReachable u v :=
    mem_componentOf_iff.mp ((G.componentOf_eq_of_mem_components hC huC).symm ▸ hvC)
  have hstep : ∀ {y : V}, Relation.ReflTransGen G.Adj u y → (G.induce C).VertReachable u y := by
    intro y hrel; induction hrel with
    | refl => exact VertReachable.refl hu
    | @tail x z _ hadj ih =>
      obtain ⟨e, heG, hxe, hze⟩ := hadj
      have hxC : x ∈ C := by rw [← hVC]; exact ih.mem_right
      have heC : e ⊆ C := G.componentOf_eq_of_mem_components hC hxC ▸
        G.subset_componentOf_of_mem_edgeSet heG hxe
      exact ih.trans (VertReachable.of_mem_edgeSet (mem_induce_edgeSet_iff.mpr ⟨heG, heC⟩) hxe hze)
  exact hstep (vertReachable_def G u v |>.mp hreachG).2.2

/-- Inducing `H.induce S` on any connected component `C ∈ (H.induce S).components` coincides with
`H.induce C`. -/
theorem induce_induce_of_mem_components {H : Hypergraph V} {S C : Set V}
    (hC : C ∈ (H.induce S).components) : (H.induce S).induce C = H.induce C := by
  have hCS : C ⊆ S := ((H.induce S).subset_vertexSet_of_mem_components hC).trans
    (by rw [induce_vertexSet]; exact Set.inter_subset_right)
  refine Hypergraph.ext ?_ ?_
  · rw [induce_vertexSet, induce_vertexSet, induce_vertexSet, Set.inter_assoc,
      Set.inter_eq_right.mpr hCS]
  · ext e; simp only [mem_induce_edgeSet_iff]
    exact ⟨fun ⟨⟨he, _⟩, heC⟩ ↦ ⟨he, heC⟩, fun ⟨he, heC⟩ ↦ ⟨⟨he, heC.trans hCS⟩, heC⟩⟩

/-- Every connected component `C ∈ (H.induce S).components` of an induced subhypergraph of a
Berge-acyclic hypergraph `H` with nonempty hyperedges induces a subhypertree `H.induce C` of `H`. -/
theorem isSubhypertree_induce_of_mem_components {H : Hypergraph V} (hA : H.IsAcyclic)
    (hE : H.HasNonemptyEdges) {S C : Set V} (hC : C ∈ (H.induce S).components) :
    IsSubhypertree (H.induce C) H := by
  rw [isSubhypertree_iff, isHypertree_def]
  have hc : (H.induce C).IsConnected := by
    rw [← induce_induce_of_mem_components hC]; exact isConnected_induce_of_mem_components hC
  refine ⟨H.isSubhypergraph_induce C, hc, ?_,
    isAcyclic_of_isSubhypergraph hA (H.isSubhypergraph_induce C)⟩
  rw [hasNonemptyEdges_def] at hE ⊢; exact fun e he ↦ hE e (mem_induce_edgeSet_iff.mp he).1

/-- Any singleton edgeless hypergraph `trivialOn {v}` is a hypertree. -/
theorem isHypertree_trivialOn_singleton (v : V) : (trivialOn ({v} : Set V)).IsHypertree := by
  rw [isHypertree_def]; refine ⟨?_, ?_, ?_⟩
  · rw [isConnected_def]; refine ⟨⟨v, Set.mem_singleton v⟩, fun x hx y hy ↦ ?_⟩
    simp only [trivialOn_vertexSet, Set.mem_singleton_iff] at hx hy; subst hx; subst hy
    exact VertReachable.refl (Set.mem_singleton _)
  · rw [hasNonemptyEdges_def]; intro _ he; simp at he
  · rw [isAcyclic_def]; intro u w hw; rw [Walk.isCycle_iff] at hw
    cases w with
    | nil _ => simp at hw
    | cons _ he _ _ _ _ => simp at he

end Subhypertrees

section PendantEdges
variable {V : Type*}

/-- Delete a hyperedge `e` from `H` together with all resultant isolated vertices
`{v ∈ e | H.incEdges v = {e}}` (`H \ e`). -/
def deleteEdgeIsolated (H : Hypergraph V) (e : Set V) : Hypergraph V where
  vertexSet := V(H) \ {v ∈ e | H.incEdges v = {e}}
  edgeSet := E(H) \ {e}
  subset_vertexSet_of_mem_edgeSet' := by
    intro f hf v hvf
    exact ⟨H.mem_vertexSet_of_mem_edgeSet (hf.1 : f ∈ E(H)) (hvf : v ∈ f), fun h ↦
      hf.2 (Set.mem_singleton_iff.mp (h.2 ▸ mem_incEdges_iff.mpr ⟨hf.1, hvf⟩))⟩

lemma deleteEdgeIsolated_def (H : Hypergraph V) (e : Set V) :
    deleteEdgeIsolated H e =
      { vertexSet := V(H) \ {v ∈ e | H.incEdges v = {e}}
        edgeSet := E(H) \ {e}
        subset_vertexSet_of_mem_edgeSet' := by
          intro f hf v hvf
          exact ⟨H.mem_vertexSet_of_mem_edgeSet (hf.1 : f ∈ E(H)) (hvf : v ∈ f), fun h ↦
            hf.2 (Set.mem_singleton_iff.mp (h.2 ▸ mem_incEdges_iff.mpr ⟨hf.1, hvf⟩))⟩ } := by rfl

@[simp, grind =] theorem deleteEdgeIsolated_vertexSet (H : Hypergraph V) (e : Set V) :
    V(deleteEdgeIsolated H e) = V(H) \ {v ∈ e | H.incEdges v = {e}} := by rfl

@[simp, grind =] theorem deleteEdgeIsolated_edgeSet (H : Hypergraph V) (e : Set V) :
    E(deleteEdgeIsolated H e) = E(H) \ {e} := by rfl

/-- When `e ∈ E(H)`, the resultant isolated vertices `{v ∈ e | H.incEdges v = {e}}` are precisely
the degree-one vertices `{v ∈ e | H.degree v = 1}` of `H` in `e`. -/
theorem setOf_incEdges_eq_singleton_eq_degree_one {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) : {v ∈ e | H.incEdges v = {e}} = {v ∈ e | H.degree v = 1} := by
  ext v; simp only [Set.mem_sep_iff]
  refine and_congr_right fun hve ↦ ⟨fun hinc ↦ by rw [degree_def, hinc, Set.ncard_singleton],
    fun hdeg ↦ ?_⟩
  rw [degree_def, Set.ncard_eq_one] at hdeg; obtain ⟨f, hf⟩ := hdeg
  have hef : e = f := Set.mem_singleton_iff.mp (hf ▸ mem_incEdges_iff.mpr ⟨he, hve⟩)
  exact hef ▸ hf

/-- When `e ∈ E(H)`, `V(deleteEdgeIsolated H e) = V(H) \ {v ∈ e | H.degree v = 1}`. -/
theorem deleteEdgeIsolated_vertexSet_of_mem {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    V(deleteEdgeIsolated H e) = V(H) \ {v ∈ e | H.degree v = 1} := by
  rw [deleteEdgeIsolated_vertexSet, setOf_incEdges_eq_singleton_eq_degree_one he]

/-- `deleteEdgeIsolated H e` is always a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteEdgeIsolated (H : Hypergraph V) (e : Set V) :
    (deleteEdgeIsolated H e).IsSubhypergraph H :=
  isSubhypergraph_iff.mpr ⟨Set.sdiff_subset, Set.sdiff_subset⟩

/-- Deleting `e` along with resultant isolated vertices preserves `k`-uniformity. -/
theorem isUniform_deleteEdgeIsolated {H : Hypergraph V} {k : ℕ} (hu : H.IsUniform k)
    (e : Set V) : (deleteEdgeIsolated H e).IsUniform k := by
  rw [isUniform_def] at hu ⊢; exact fun f hf ↦ hu f hf.1

/-- When `V(H)` is finite and `e ∈ E(H)`, `(deleteEdgeIsolated H e).size + 1 = H.size`. -/
theorem size_deleteEdgeIsolated_add_one {H : Hypergraph V} (hV : V(H).Finite) {e : Set V}
    (he : e ∈ E(H)) : (deleteEdgeIsolated H e).size + 1 = H.size := by
  rw [size_def, size_def, deleteEdgeIsolated_edgeSet]
  exact Set.ncard_sdiff_singleton_add_one he (H.finite_edgeSet_of_finite_vertexSet hV)

/-- A hyperedge `e` is a *pendant edge* of a `k`-graph `H` if `e ∈ E(H)` and `e` contains exactly
`k - 1` vertices of degree `1` in `H`. -/
def IsPendantEdge (H : Hypergraph V) (k : ℕ) (e : Set V) : Prop :=
  e ∈ E(H) ∧ {v ∈ e | H.degree v = 1}.ncard = k - 1

lemma isPendantEdge_def (H : Hypergraph V) (k : ℕ) (e : Set V) :
    IsPendantEdge H k e ↔ e ∈ E(H) ∧ {v ∈ e | H.degree v = 1}.ncard = k - 1 := by rfl

@[simp, grind =] theorem isPendantEdge_iff {H : Hypergraph V} {k : ℕ} {e : Set V} :
    IsPendantEdge H k e ↔ e ∈ E(H) ∧ {v ∈ e | H.degree v = 1}.ncard = k - 1 := by rfl

/-- Every pendant edge of `H` belongs to `E(H)`. -/
theorem IsPendantEdge.mem_edgeSet {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) : e ∈ E(H) := hp.1

/-- Every pendant edge of `H` contains `k - 1` vertices of degree `1`. -/
theorem IsPendantEdge.ncard_degree_eq_one {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) : {v ∈ e | H.degree v = 1}.ncard = k - 1 := hp.2

/-- In a `k`-uniform hypergraph (`1 ≤ k`), every pendant edge `e` contains a unique attachment
vertex `u ∈ e` with `H.degree u ≠ 1`. -/
theorem IsPendantEdge.existsUnique_degree_ne_one {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hk : 1 ≤ k) (hu : H.IsUniform k) :
    ∃! u : V, u ∈ e ∧ H.degree u ≠ 1 := by
  have hef : e.Finite := hu.finite_of_mem hp.1
  have hsub : {v ∈ e | H.degree v = 1} ⊆ e := fun _ h ↦ h.1
  have hcard : (e \ {v ∈ e | H.degree v = 1}).ncard = 1 := by
    rw [Set.ncard_sdiff hsub (hef.subset hsub), hu.ncard_eq hp.1, hp.2]; omega
  obtain ⟨u, hu_eq⟩ := Set.ncard_eq_one.mp hcard
  have hu_mem : u ∈ e \ {v ∈ e | H.degree v = 1} := hu_eq ▸ Set.mem_singleton u
  refine ⟨u, ⟨hu_mem.1, fun h1 ↦ hu_mem.2 ⟨hu_mem.1, h1⟩⟩, fun w ⟨hwe, hwne⟩ ↦ ?_⟩
  have hw_mem : w ∈ e \ {v ∈ e | H.degree v = 1} := ⟨hwe, fun h ↦ hwne h.2⟩
  exact Set.mem_singleton_iff.mp (hu_eq ▸ hw_mem)

/-- When `V(H)` is finite, the attachment vertex `u ∈ e` (`H.degree u ≠ 1`) of any pendant edge
`e` has degree at least `2`. -/
theorem IsPendantEdge.two_le_degree_of_ne_one {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hV : V(H).Finite) {u : V} (hue : u ∈ e) (hdeg : H.degree u ≠ 1) :
    2 ≤ H.degree u := by
  have hpos : 0 < H.degree u := H.degree_pos_of_mem_edge hV hp.1 hue
  omega

/-- Any vertex `u ∈ e` of a pendant edge `e` satisfying `H.degree u ≠ 1` lies in another hyperedge
`f ∈ E(H)` distinct from `e`. -/
theorem IsPendantEdge.exists_mem_edgeSet_ne_of_degree_ne_one {H : Hypergraph V} {k : ℕ}
    {e : Set V} (hp : IsPendantEdge H k e) {u : V} (hue : u ∈ e) (hdeg : H.degree u ≠ 1) :
    ∃ f ∈ E(H), f ≠ e ∧ u ∈ f := by
  by_contra hno; push Not at hno
  have hinc : H.incEdges u = {e} := by
    ext f; simp only [mem_incEdges_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hfE, huf⟩ ↦ by_contra fun hne ↦ hno f hfE hne huf, fun hfe ↦ hfe ▸ ⟨hp.1, hue⟩⟩
  rw [degree_def, hinc, Set.ncard_singleton] at hdeg; exact hdeg rfl

/-- Deleting a pendant edge from any `k`-uniform hypergraph (`1 ≤ k`) leaves a nonempty hyperedge
set. -/
theorem IsPendantEdge.edgeSet_deleteEdgeIsolated_nonempty {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hk : 1 ≤ k) (hu : H.IsUniform k) :
    E(deleteEdgeIsolated H e).Nonempty := by
  obtain ⟨u, ⟨hue, hdeg⟩, -⟩ := hp.existsUnique_degree_ne_one hk hu
  obtain ⟨f, hfE, hfe, -⟩ := hp.exists_mem_edgeSet_ne_of_degree_ne_one hue hdeg
  exact ⟨f, hfE, hfe⟩

/-- Deleting a pendant edge along with resultant isolated vertices preserves connectedness for any
`k`-uniform hypergraph (`1 ≤ k`). -/
theorem IsPendantEdge.isConnected_deleteEdgeIsolated {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hk : 1 ≤ k) (hu : H.IsUniform k) (hc : H.IsConnected) :
    (deleteEdgeIsolated H e).IsConnected := by
  let H' := deleteEdgeIsolated H e
  let C := {v ∈ e | H.incEdges v = {e}}
  have hC_eq : C = {v ∈ e | H.degree v = 1} := setOf_incEdges_eq_singleton_eq_degree_one hp.1
  obtain ⟨u, ⟨hue, hudeg⟩, hu_uniq⟩ := hp.existsUnique_degree_ne_one hk hu
  have hu_not_C : u ∉ C := fun huC ↦ hudeg (hC_eq ▸ huC).2
  have huV' : u ∈ V(H') := ⟨H.mem_vertexSet_of_mem_edgeSet hp.1 hue, hu_not_C⟩
  have hreach_u : ∀ {x z : V} (p : H.Walk x z),
      p.vertices.Nodup → x ∉ C → u = z → H'.VertReachable x u := by
    intro x z p hnd hxC hzu; induction p with
    | nil _ => cases hzu; exact VertReachable.refl huV'
    | @cons x b z f hf hxf hbf _ r ih =>
      cases hzu; rcases List.nodup_cons.mp hnd with ⟨hx_not_r, hr_nd⟩
      by_cases hfe : f = e
      · subst hfe
        have hxu : x = u := hu_uniq x ⟨hxf, fun h1 ↦ hxC (hC_eq.symm ▸ ⟨hxf, h1⟩)⟩
        exact (hx_not_r (hxu ▸ r.end_mem_vertices)).elim
      · have hbC : b ∉ C := fun hb ↦
          hfe (Set.mem_singleton_iff.mp (hb.2 ▸ mem_incEdges_iff.mpr ⟨hf, hbf⟩))
        have hfH' : f ∈ E(H') := ⟨hf, hfe⟩
        exact (VertReachable.of_mem_edgeSet hfH' hxf hbf).trans (ih hr_nd hbC rfl)
  rw [isConnected_def]
  refine ⟨⟨u, huV'⟩, fun x hx y hy ↦ ?_⟩
  obtain ⟨px, hpx⟩ := (H.isConnected_iff_exists_isPath.mp hc).2 hx.1 huV'.1
  obtain ⟨py, hpy⟩ := (H.isConnected_iff_exists_isPath.mp hc).2 hy.1 huV'.1
  exact (hreach_u px (Walk.isPath_iff.mp hpx).1 hx.2 rfl).trans
    (hreach_u py (Walk.isPath_iff.mp hpy).1 hy.2 rfl).symm

/-- Deleting a pendant edge from a `k`-uniform hypertree (`2 ≤ k`) yields a subhypertree. -/
theorem IsPendantEdge.isSubhypertree_deleteEdgeIsolated {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hk : 2 ≤ k) (hu : H.IsUniform k) (hT : H.IsHypertree) :
    IsSubhypertree (deleteEdgeIsolated H e) H := by
  rw [isSubhypertree_iff, isHypertree_def]
  exact ⟨isSubhypergraph_deleteEdgeIsolated H e,
    hp.isConnected_deleteEdgeIsolated (by omega) hu hT.isConnected,
    (isUniform_deleteEdgeIsolated hu e).hasNonemptyEdges (by omega),
    isAcyclic_of_isSubhypergraph hT.isAcyclic (isSubhypergraph_deleteEdgeIsolated H e)⟩

/-- When `V(H)` is finite and `e` is a pendant edge of `H`,
`(deleteEdgeIsolated H e).size + 1 = H.size`. -/
theorem IsPendantEdge.size_deleteEdgeIsolated_add_one {H : Hypergraph V} {k : ℕ} {e : Set V}
    (hp : IsPendantEdge H k e) (hV : V(H).Finite) :
    (deleteEdgeIsolated H e).size + 1 = H.size :=
  Papers.arxiv_2203_15339.size_deleteEdgeIsolated_add_one hV hp.1

end PendantEdges

section EigenvalueLifting
variable {V : Type*}

/-- Monotonicity of `incEdgesFinset` under subhypergraph inclusion. -/
theorem incEdgesFinset_subset_of_isSubhypergraph {H' H : Hypergraph V}
    [Finite V(H')] [Finite V(H)] (hsub : H'.IsSubhypergraph H) (v : V) :
    incEdgesFinset H' v ⊆ incEdgesFinset H v := fun _ he ↦
  mem_incEdgesFinset.mpr ⟨(isSubhypergraph_iff.mp hsub).2 (mem_incEdgesFinset.mp he).1,
    (mem_incEdgesFinset.mp he).2⟩

/-- Product invariance over `vertFinsetOf` along subhypergraph inclusion when `U ⊆ V(H')`. -/
theorem prod_vertFinsetOf_eq_of_isSubhypergraph {R : Type*} [CommMonoid R]
    {H' H : Hypergraph V} [Finite V(H')] [Finite V(H)] (hsub : H'.IsSubhypergraph H)
    {U : Set V} (hU : U ⊆ V(H')) {x : V(H) → R} {y : V(H') → R}
    (hxy : ∀ u : V(H'), y u = x ⟨u.1, (isSubhypergraph_iff.mp hsub).1 u.2⟩) :
    ∏ u ∈ vertFinsetOf H' U, y u = ∏ u ∈ vertFinsetOf H U, x u :=
  Finset.prod_bij (fun u _ ↦ ⟨u.1, (isSubhypergraph_iff.mp hsub).1 u.2⟩)
    (fun _ hu ↦ (mem_vertFinsetOf (H := H)).mpr ((mem_vertFinsetOf (H := H')).mp hu))
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun v hv ↦ ⟨⟨v.1, hU ((mem_vertFinsetOf (H := H)).mp hv)⟩,
      (mem_vertFinsetOf (H := H')).mpr ((mem_vertFinsetOf (H := H)).mp hv), Subtype.ext rfl⟩)
    (fun u _ ↦ hxy u)

/-- For a `k`-uniform hypergraph `H` (`3 ≤ k`) and a hyperedge `e ∈ E(H)` containing at least two
degree-one vertices, every eigenvalue of `weightedAdjTensor (deleteEdgeIsolated H e) k w` is an
eigenvalue of `weightedAdjTensor H k w`. -/
theorem isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated {R : Type*} [Field R] [CharZero R]
    {H : Hypergraph V} {e : Set V} {k : ℕ} (hk : 3 ≤ k) [Fintype V(H)]
    [Fintype V(deleteEdgeIsolated H e)] (hu : H.IsUniform k) (w : Weighting V R) (he : e ∈ E(H))
    (hdeg : 2 ≤ {v ∈ e | H.degree v = 1}.ncard) {lam : R} :
    (weightedAdjTensor (deleteEdgeIsolated H e) k w).IsEigenvalue lam →
      (weightedAdjTensor H k w).IsEigenvalue lam := by
  classical
  let H' := deleteEdgeIsolated H e
  have hsub : H'.IsSubhypergraph H := isSubhypergraph_deleteEdgeIsolated H e
  have hVsub : V(H') ⊆ V(H) := (isSubhypergraph_iff.mp hsub).1
  let C : Set V := {v ∈ e | H.incEdges v = {e}}
  have hC_deg : C = {v ∈ e | H.degree v = 1} := setOf_incEdges_eq_singleton_eq_degree_one he
  have hC_card : 1 < C.ncard := by rw [hC_deg]; omega
  intro hlam; rw [Hypermatrix.isEigenvalue_iff] at hlam ⊢; obtain ⟨y, hy⟩ := hlam
  obtain ⟨hy_ne, hy_eq⟩ := (isEigenvector_weightedAdjTensor_iff (H := H') (by omega)
    (isUniform_deleteEdgeIsolated hu e) w lam y).mp hy
  let x : V(H) → R := fun v ↦ if hv : v.1 ∈ V(H') then y ⟨v.1, hv⟩ else 0
  have hx_ne : x ≠ 0 := fun hx0 ↦ hy_ne <| funext fun v' ↦ by
    have hv := congrFun hx0 ⟨v'.1, hVsub v'.2⟩
    simp only [x, H', v'.2, ↓reduceDIte, Pi.zero_apply] at hv ⊢; exact hv
  have prod_e_zero : ∀ v : V(H), ∏ u ∈ vertFinsetOf H (e \ {v.1}), x u = 0 := fun v ↦ by
    obtain ⟨c, hcC, hcv⟩ := Set.exists_ne_of_one_lt_ncard hC_card v.1
    let cH : V(H) := ⟨c, H.mem_vertexSet_of_mem_edgeSet he hcC.1⟩
    have hc_not_V' : cH.1 ∉ V(H') := fun h ↦ h.2 hcC
    have hc_mem : cH ∈ vertFinsetOf H (e \ {v.1}) :=
      mem_vertFinsetOf.mpr ⟨hcC.1, Set.mem_singleton_iff.not.mpr hcv⟩
    exact Finset.prod_eq_zero hc_mem (by simp [x, hc_not_V'])
  refine ⟨x, (isEigenvector_weightedAdjTensor_iff (H := H) (by omega) hu w lam x).mpr
    ⟨hx_ne, fun v ↦ ?_⟩⟩
  by_cases hv : v.1 ∈ V(H')
  · let v' : V(H') := ⟨v.1, hv⟩
    have hxv : x v = y v' := by simp only [x, hv, ↓reduceDIte]; rfl
    rw [hxv, hy_eq v']; symm
    rw [← Finset.sum_subset (incEdgesFinset_subset_of_isSubhypergraph hsub v.1)]
    · refine Finset.sum_congr rfl fun f hf ↦ congrArg (w.edge f * ·) ?_
      have hfV' : f \ {v.1} ⊆ V(H') :=
        Set.sdiff_subset.trans (H'.subset_vertexSet_of_mem_edgeSet (mem_incEdgesFinset.mp hf).1)
      exact (prod_vertFinsetOf_eq_of_isSubhypergraph hsub hfV'
        fun u ↦ by simp only [x, u.2, ↓reduceDIte]; rfl).symm
    · intro f hfH hf_not
      rcases mem_incEdgesFinset.mp hfH with ⟨hfE, hvf⟩
      have hfe : f = e := by_contra fun hne ↦ hf_not (mem_incEdgesFinset.mpr ⟨⟨hfE, hne⟩, hvf⟩)
      subst hfe; rw [prod_e_zero v, mul_zero]
  · have hxv : x v = 0 := by simp [x, hv]
    rw [hxv, zero_pow (by omega), mul_zero]; symm
    refine Finset.sum_eq_zero fun f hf ↦ ?_
    have hvC : v.1 ∈ C := by_contra fun hnotC ↦ hv ⟨v.2, hnotC⟩
    rcases mem_incEdgesFinset.mp hf with ⟨hfE, hvf⟩
    have hfe : f = e := Set.mem_singleton_iff.mp (hvC.2 ▸ mem_incEdges_iff.mpr ⟨hfE, hvf⟩)
    subst hfe; rw [prod_e_zero v, mul_zero]

/-- For a `k`-uniform hypergraph `H` (`3 ≤ k`) and a pendant edge `e` of `H`, every eigenvalue of
`weightedAdjTensor (deleteEdgeIsolated H e) k w` is an eigenvalue of `weightedAdjTensor H k w`. -/
theorem IsPendantEdge.isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated {R : Type*} [Field R]
    [CharZero R] {H : Hypergraph V} {e : Set V} {k : ℕ} (hp : IsPendantEdge H k e)
    [Fintype V(H)] [Fintype V(deleteEdgeIsolated H e)] (hk : 3 ≤ k) (hu : H.IsUniform k)
    (w : Weighting V R) {lam : R} :
    (weightedAdjTensor (deleteEdgeIsolated H e) k w).IsEigenvalue lam →
      (weightedAdjTensor H k w).IsEigenvalue lam :=
  Papers.arxiv_2203_15339.isEigenvalue_weightedAdjTensor_of_deleteEdgeIsolated hk hu w hp.1
    (by rw [hp.2]; omega)

end EigenvalueLifting

end Papers.arxiv_2203_15339
