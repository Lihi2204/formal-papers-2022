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

public import Papers.arxiv_2203_15339.MultivariateMatching

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Hypertree Branch Subhypergraphs and Product Factorizations

Rooted branch subhypergraphs `branchSubhypergraph T e v` across a deleted hyperedge `e` of a
hypertree `T`, preservation of connectedness, Berge acyclicity, uniformity, and hypertree
structure, strict size decrease, and product factorizations of `tildeMuEval` on `T.deleteEdge e`,
`T.induce (V(T) \ {v})`, punctured branches, and `T.induce (V(T) \ e)` (`arXiv:2203.15339`,
Section 4, proved under standard Lean axioms).

## Main declarations
- **Hypertree branch subhypergraphs**: `branchSubhypergraph`, `branchSubhypergraph_vertexSet`,
  `branchSubhypergraph_edgeSet`, `isSubhypergraph_branchSubhypergraph`,
  `branchSubhypergraph_edgeSet_subset`, `mem_vertexSet_branchSubhypergraph_self`,
  `notMem_edgeSet_branchSubhypergraph`, `isConnected_branchSubhypergraph`,
  `isAcyclic_branchSubhypergraph`, `isUniform_branchSubhypergraph`,
  `isHypertree_branchSubhypergraph`, `size_branchSubhypergraph_lt`.
- **Branch product factorizations**: `tildeMuEval_deleteEdge_eq_prod_branchSubhypergraph`,
  `tildeMuEval_induce_sdiff_singleton_eq_prod_branchSubhypergraph`,
  `tildeMuEval_branchSubhypergraph_induce_sdiff_singleton_eq_prod`,
  `tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph`.

## Source correspondence
`main.tex`: Section 4 (lines 586–645,
–).

## Formalization Notes
None.
-/

public section
open scoped Finset

namespace Papers.arxiv_2203_15339

open Hypergraph

section HypertreeBranches
variable {V R : Type*}

/-- The branch subhypergraph of `T` rooted at `v` across hyperedge `e`, induced on the connected
component of `v` in `T.deleteEdge e`. -/
def branchSubhypergraph (T : Hypergraph V) (e : Set V) (v : V) : Hypergraph V :=
  (T.deleteEdge e).induce ((T.deleteEdge e).componentOf v)

lemma branchSubhypergraph_def (T : Hypergraph V) (e : Set V) (v : V) :
    branchSubhypergraph T e v = (T.deleteEdge e).induce ((T.deleteEdge e).componentOf v) := by rfl

@[simp] theorem branchSubhypergraph_vertexSet (T : Hypergraph V) (e : Set V) (v : V) :
    V(branchSubhypergraph T e v) = (T.deleteEdge e).componentOf v :=
  Set.inter_eq_self_of_subset_right ((T.deleteEdge e).componentOf_subset_vertexSet v)

@[simp] theorem branchSubhypergraph_edgeSet (T : Hypergraph V) (e : Set V) (v : V) :
    E(branchSubhypergraph T e v) =
      {f ∈ E(T) \ {e} | f ⊆ (T.deleteEdge e).componentOf v} := by rfl

/-- `branchSubhypergraph T e v` is a subhypergraph of `T`. -/
theorem isSubhypergraph_branchSubhypergraph (T : Hypergraph V) (e : Set V) (v : V) :
    (branchSubhypergraph T e v).IsSubhypergraph T :=
  ((T.deleteEdge e).isSubhypergraph_induce _).trans (T.isSubhypergraph_deleteEdge e)

/-- Every hyperedge of `branchSubhypergraph T e v` belongs to `E(T)`. -/
theorem branchSubhypergraph_edgeSet_subset {T : Hypergraph V} {e : Set V} {v : V} :
    E(branchSubhypergraph T e v) ⊆ E(T) :=
  (isSubhypergraph_iff.mp (isSubhypergraph_branchSubhypergraph T e v)).2

/-- For `e ∈ E(T)` and `v ∈ e`, `v ∈ V(branchSubhypergraph T e v)`. -/
theorem mem_vertexSet_branchSubhypergraph_self {T : Hypergraph V} {e : Set V} {v : V}
    (he : e ∈ E(T)) (hve : v ∈ e) : v ∈ V(branchSubhypergraph T e v) := by
  rw [branchSubhypergraph_vertexSet]
  exact (T.deleteEdge e).mem_componentOf_self (T.mem_vertexSet_of_mem_edgeSet he hve)

/-- The deleted hyperedge `e` is never in `E(branchSubhypergraph T e v)`. -/
theorem notMem_edgeSet_branchSubhypergraph (T : Hypergraph V) (e : Set V) (v : V) :
    e ∉ E(branchSubhypergraph T e v) := fun h ↦ h.1.2 rfl

private lemma vertReachable_induce_componentOf {G : Hypergraph V} {v x y : V}
    (p : G.Walk x y) (hx : x ∈ G.componentOf v) :
    (G.induce (G.componentOf v)).VertReachable x y := by
  induction p with
  | nil hxV => exact VertReachable.refl ⟨hxV, hx⟩
  | cons f hf ha hb _ _ ih =>
    have hf_sub : f ⊆ G.componentOf v := fun t ht ↦ mem_componentOf_iff.mpr
      ((mem_componentOf_iff.mp hx).trans (VertReachable.of_mem_edgeSet hf ha ht))
    exact (VertReachable.of_mem_edgeSet (H := G.induce (G.componentOf v))
      (mem_induce_edgeSet_iff.mpr ⟨hf, hf_sub⟩) ha hb).trans (ih (hf_sub hb))

/-- For `e ∈ E(T)` and `v ∈ e`, `branchSubhypergraph T e v` is connected. -/
theorem isConnected_branchSubhypergraph {T : Hypergraph V} {e : Set V} {v : V}
    (he : e ∈ E(T)) (hve : v ∈ e) : (branchSubhypergraph T e v).IsConnected := by
  rw [isConnected_def]
  refine ⟨⟨v, mem_vertexSet_branchSubhypergraph_self he hve⟩, fun x hx y hy ↦ ?_⟩
  rw [branchSubhypergraph_vertexSet] at hx hy
  obtain ⟨p⟩ := vertReachable_iff_exists_walk.mp
    ((mem_componentOf_iff.mp hx).symm.trans (mem_componentOf_iff.mp hy))
  exact vertReachable_induce_componentOf p hx

/-- `branchSubhypergraph T e v` inherits Berge acyclicity from `T`. -/
theorem isAcyclic_branchSubhypergraph {T : Hypergraph V} (hA : T.IsAcyclic) (e : Set V) (v : V) :
    (branchSubhypergraph T e v).IsAcyclic := fun _ w hw ↦
  hA (w.ofSubhypergraph (isSubhypergraph_branchSubhypergraph T e v))
    ⟨by simpa using hw.1, by simpa using hw.2.1, by simpa using hw.2.2⟩

/-- `branchSubhypergraph T e v` inherits `k`-uniformity from `T`. -/
theorem isUniform_branchSubhypergraph {T : Hypergraph V} {k : ℕ} (hu : T.IsUniform k)
    (e : Set V) (v : V) : (branchSubhypergraph T e v).IsUniform k :=
  fun f hf ↦ hu f (branchSubhypergraph_edgeSet_subset hf)

/-- For a hypertree `T`, `e ∈ E(T)`, and `v ∈ e`, `branchSubhypergraph T e v` is a hypertree. -/
theorem isHypertree_branchSubhypergraph {T : Hypergraph V} (hT : T.IsHypertree) {e : Set V}
    {v : V} (he : e ∈ E(T)) (hve : v ∈ e) : (branchSubhypergraph T e v).IsHypertree :=
  ⟨isConnected_branchSubhypergraph he hve,
    fun f hf ↦ hT.hasNonemptyEdges f (branchSubhypergraph_edgeSet_subset hf),
    isAcyclic_branchSubhypergraph hT.isAcyclic e v⟩

/-- For vertex-finite `T` and `e ∈ E(T)`, `(branchSubhypergraph T e v).size < T.size`. -/
theorem size_branchSubhypergraph_lt {T : Hypergraph V} (hV : V(T).Finite) {e : Set V}
    (he : e ∈ E(T)) (v : V) : (branchSubhypergraph T e v).size < T.size := by
  rw [size_def, size_def]
  exact Set.ncard_lt_ncard ⟨branchSubhypergraph_edgeSet_subset,
    fun h ↦ notMem_edgeSet_branchSubhypergraph T e v (h he)⟩
    (T.finite_edgeSet_of_finite_vertexSet hV)

private lemma walk_vertReachable_of_mem_vertices {G : Hypergraph V} :
    ∀ {a b : V} (p : G.Walk a b) {x : V}, x ∈ p.vertices → G.VertReachable a x
  | _, _, .nil ha, _, hx => by
    simp only [Walk.vertices_nil, List.mem_singleton] at hx; subst hx; exact VertReachable.refl ha
  | _, _, .cons _ hf ha hb _ q, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hxq
    · exact VertReachable.refl (G.mem_vertexSet_of_mem_edgeSet hf ha)
    · exact (VertReachable.of_mem_edgeSet hf ha hb).trans (walk_vertReachable_of_mem_vertices q hxq)

private lemma walk_vertReachable_deleteEdge_of_notMem {G : Hypergraph V} {g : Set V} :
    ∀ {a b : V} (r : G.Walk a b), g ∉ r.edges → (G.deleteEdge g).VertReachable a b
  | _, _, .nil ha, _ => VertReachable.refl ha
  | _, _, .cons _ hg' ha hb _ r', hr =>
    (VertReachable.of_mem_edgeSet (H := G.deleteEdge g)
      ⟨hg', fun h ↦ hr (h ▸ List.mem_cons_self)⟩ ha hb).trans
      (walk_vertReachable_deleteEdge_of_notMem r' fun h ↦ hr (List.mem_cons_of_mem _ h))

private lemma tildeMuEval_induce_eq_prod_incEdges_subset [Field R] {T : Hypergraph V}
    [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) (lam : E(T) → R)
    {v : V} {X : Set V} (hX : X ⊆ V(T) \ {v}) (A : Finset (Set V)) (hA : A ⊆ incEdgesFinset T v)
    (hsub_X : ∀ g ∈ A, ∀ u ∈ g \ {v}, (T.deleteEdge g).componentOf u ⊆ X)
    (hcov_X : ∀ z ∈ X, ∃ g ∈ A, ∃ u ∈ g \ {v}, (T.deleteEdge g).VertReachable u z) :
    tildeMuEval (T.induce X) w (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
      ∏ g ∈ A.attach, ∏ u ∈ vertFinsetOf T (g.1 \ {v}),
        tildeMuEval (branchSubhypergraph T g.1 u.1) w
          (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) := by
  classical
  let G := T.induce X
  have hVG : V(G).Finite :=
    (Set.toFinite V(T)).subset (isSubhypergraph_iff.mp (T.isSubhypergraph_induce X)).1
  let S := A.attach.sigma fun g ↦ vertFinsetOf T (g.1 \ {v})
  have hsub : ∀ p ∈ S, (branchSubhypergraph T p.1.1 p.2.1).IsSubhypergraph G := fun p hp ↦ by
    have hVsub := hsub_X p.1.1 p.1.2 p.2.1 (mem_vertFinsetOf.mp (Finset.mem_sigma.mp hp).2)
    refine isSubhypergraph_iff.mpr ⟨?_, fun f hf ↦ mem_induce_edgeSet_iff.mpr
      ⟨branchSubhypergraph_edgeSet_subset hf, hf.2.trans hVsub⟩⟩
    rw [branchSubhypergraph_vertexSet, induce_vertexSet]
    exact Set.subset_inter (fun x hx ↦ (hX (hVsub hx)).1) hVsub
  have hdisj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      Disjoint V(branchSubhypergraph T p₁.1.1 p₁.2.1)
        V(branchSubhypergraph T p₂.1.1 p₂.2.1) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rcases mem_incEdgesFinset.mp (hA p₁.1.2) with ⟨hg₁, hv₁⟩
    rcases mem_incEdgesFinset.mp (hA p₂.1.2) with ⟨hg₂, hv₂⟩
    rcases mem_vertFinsetOf.mp (Finset.mem_sigma.mp hp₁).2 with ⟨hu₁g, hu₁v⟩
    rcases mem_vertFinsetOf.mp (Finset.mem_sigma.mp hp₂).2 with ⟨hu₂g, hu₂v⟩
    rw [branchSubhypergraph_vertexSet, branchSubhypergraph_vertexSet]
    by_cases hg12 : p₁.1.1 = p₂.1.1
    · have hu12 : p₁.2.1 ≠ p₂.2.1 := fun h ↦
        hne (Sigma.ext (Subtype.ext hg12) (heq_of_eq (Subtype.ext h)))
      exact hg12 ▸ hT.isAcyclic.disjoint_componentOf_deleteEdge hg₁ hu₁g (hg12 ▸ hu₂g) hu12
    · refine Set.disjoint_left.mpr fun z hz₁ hz₂ ↦ hg12 ?_
      obtain ⟨q₁, hq₁⟩ := vertReachable_iff_exists_isPath.mp (mem_componentOf_iff.mp hz₁)
      obtain ⟨q₂, hq₂⟩ := vertReachable_iff_exists_isPath.mp (mem_componentOf_iff.mp hz₂)
      have hcons : ∀ {g : Set V} (hg : g ∈ E(T)) {u : V} (hvg : v ∈ g) (hug : u ∈ g)
          (hvu : v ≠ u) {q : (T.deleteEdge g).Walk u z}, q.IsPath →
          (Walk.cons g hg hvg hug hvu
            (q.ofSubhypergraph (T.isSubhypergraph_deleteEdge g))).IsPath :=
        fun {_} hg {_} hvg hug hvu {_} hq ↦ by
          rw [Walk.isPath_iff, Walk.vertices_cons, Walk.edges_cons, Walk.vertices_ofSubhypergraph,
            Walk.edges_ofSubhypergraph]
          exact ⟨List.nodup_cons.mpr ⟨fun hvq ↦ hT.isAcyclic.not_vertReachable_deleteEdge_of_mem
            hg hug hvg hvu.symm (walk_vertReachable_of_mem_vertices _ hvq), hq.1⟩,
            List.nodup_cons.mpr ⟨fun hgq ↦ (Walk.mem_edgeSet_of_mem_edges _ hgq).2 rfl, hq.2⟩⟩
      exact List.head_eq_of_cons_eq (congrArg Walk.edges (hT.unique_isPath
        (hcons hg₁ hv₁ hu₁g (Ne.symm hu₁v) hq₁) (hcons hg₂ hv₂ hu₂g (Ne.symm hu₂v) hq₂)))
  have hcov : E(G) = ⋃ p ∈ S, E(branchSubhypergraph T p.1.1 p.2.1) := by
    ext f; simp only [Set.mem_iUnion]
    refine ⟨fun hfG ↦ ?_, fun ⟨p, hp, hf⟩ ↦ (isSubhypergraph_iff.mp (hsub p hp)).2 hf⟩
    rcases mem_induce_edgeSet_iff.mp hfG with ⟨hfT, hfX⟩
    obtain ⟨z, hzf⟩ := hT.hasNonemptyEdges f hfT
    obtain ⟨g, hgA, u, huv, hreach⟩ := hcov_X z (hfX hzf)
    rcases mem_incEdgesFinset.mp (hA hgA) with ⟨hgE, hvg⟩
    have hfg : f ≠ g := fun h ↦ (hX (hfX (h ▸ hvg))).2 rfl
    exact ⟨⟨⟨g, hgA⟩, ⟨u, T.mem_vertexSet_of_mem_edgeSet hgE huv.1⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, mem_vertFinsetOf.mpr huv⟩, ⟨hfT, hfg⟩,
      (((T.deleteEdge g).componentOf_eq_componentOf_iff
        (T.mem_vertexSet_of_mem_edgeSet hgE huv.1)).mpr hreach) ▸
        (T.deleteEdge g).subset_componentOf_of_mem_edgeSet ⟨hfT, hfg⟩ hzf⟩
  rw [tildeMuEval_eq_prod_attach_of_disjoint hVG w _ S _ hsub hdisj hcov, Finset.prod_attach S
    (fun p ↦ tildeMuEval (branchSubhypergraph T p.1.1 p.2.1) w
      (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩)), Finset.prod_sigma]

/-- Hypertree branch product factorization for `T.deleteEdge e`. -/
theorem tildeMuEval_deleteEdge_eq_prod_branchSubhypergraph [Field R] {T : Hypergraph V}
    [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) (lam : E(T) → R)
    {e : Set V} (he : e ∈ E(T)) :
    tildeMuEval (T.deleteEdge e) w (fun f ↦ lam ⟨f.1, f.2.1⟩) =
      ∏ v ∈ vertFinsetOf T e,
        tildeMuEval (branchSubhypergraph T e v.1) w
          (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) := by
  have hVd : V(T.deleteEdge e).Finite := Set.toFinite V(T)
  refine tildeMuEval_eq_prod_of_disjoint hVd w (fun f ↦ lam ⟨f.1, f.2.1⟩) (vertFinsetOf T e)
    (fun v : V(T) ↦ branchSubhypergraph T e v.1)
    (fun v ↦ (T.deleteEdge e).isSubhypergraph_induce ((T.deleteEdge e).componentOf v.1))
    (fun v₁ hv₁ v₂ hv₂ hne ↦ ?_) ?_
  · rw [branchSubhypergraph_vertexSet, branchSubhypergraph_vertexSet]
    exact hT.isAcyclic.disjoint_componentOf_deleteEdge he (mem_vertFinsetOf.mp hv₁)
      (mem_vertFinsetOf.mp hv₂) (Subtype.coe_ne_coe.mpr hne)
  · ext f; simp only [Set.mem_iUnion, branchSubhypergraph_edgeSet, deleteEdge_edgeSet]
    refine ⟨fun hf ↦ ?_, fun ⟨_, _, hf⟩ ↦ hf.1⟩
    obtain ⟨x, hxf⟩ := hT.hasNonemptyEdges f hf.1
    obtain ⟨a, hae, haC⟩ := (hT.deleteEdge_components_eq_image he).1 ▸
      (T.deleteEdge e).componentOf_mem_components (T.mem_vertexSet_of_mem_edgeSet hf.1 hxf)
    exact ⟨⟨a, T.mem_vertexSet_of_mem_edgeSet he hae⟩, mem_vertFinsetOf.mpr hae, hf,
      haC ▸ (T.deleteEdge e).subset_componentOf_of_mem_edgeSet hf hxf⟩

/-- Hypertree branch product factorization for `T.induce (V(T) \ {v})`. -/
theorem tildeMuEval_induce_sdiff_singleton_eq_prod_branchSubhypergraph [Field R] {T : Hypergraph V}
    [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) (lam : E(T) → R)
    {v : V} (hv : v ∈ V(T)) :
    tildeMuEval (T.induce (V(T) \ {v})) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
      ∏ g ∈ (incEdgesFinset T v).attach,
        ∏ u ∈ vertFinsetOf T (g.1 \ {v}),
          tildeMuEval (branchSubhypergraph T g.1 u.1) w
            (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) := by
  refine tildeMuEval_induce_eq_prod_incEdges_subset hT w lam Set.Subset.rfl
    (incEdgesFinset T v) Finset.Subset.rfl (fun g hg u hu x hx ↦ ?_) (fun z hz ↦ ?_)
  · rcases mem_incEdgesFinset.mp hg with ⟨hgE, hvg⟩
    exact ⟨(T.deleteEdge g).componentOf_subset_vertexSet _ hx, fun hxv ↦
      hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hgE hu.1 hvg hu.2
        (mem_componentOf_iff.mp (hxv ▸ hx))⟩
  · obtain ⟨p, hp, -⟩ := hT.isConnected.exists_isPath_length_eq_dist hv hz.1
    cases p with
    | nil => exact (hz.2 rfl).elim
    | @cons _ u _ g hg hvg hug hvu q =>
      exact ⟨g, mem_incEdgesFinset.mpr ⟨hg, hvg⟩, u, ⟨hug, hvu.symm⟩,
        walk_vertReachable_deleteEdge_of_notMem q (List.nodup_cons.mp hp.2).1⟩

/-- Hypertree branch product factorization for `(branchSubhypergraph T e v).induce` after deleting
the root vertex `v`. -/
theorem tildeMuEval_branchSubhypergraph_induce_sdiff_singleton_eq_prod [Field R]
    {T : Hypergraph V} [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R)
    (lam : E(T) → R) {e : Set V} (he : e ∈ E(T)) {v : V} (hve : v ∈ e) :
    tildeMuEval
        ((branchSubhypergraph T e v).induce (V(branchSubhypergraph T e v) \ {v})) w
        (fun f ↦ lam ⟨f.1,
          branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩) =
      ∏ g ∈ ((incEdgesFinset T v).erase e).attach,
        ∏ u ∈ vertFinsetOf T (g.1 \ {v}),
          tildeMuEval (branchSubhypergraph T g.1 u.1) w
            (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset f.2⟩) := by
  classical
  let X := V(branchSubhypergraph T e v) \ {v}
  have hX : X ⊆ V(T) \ {v} := fun x hx ↦
    ⟨(T.deleteEdge e).componentOf_subset_vertexSet _ (branchSubhypergraph_vertexSet T e v ▸ hx.1),
      hx.2⟩
  have hcongr : tildeMuEval ((branchSubhypergraph T e v).induce X) w
        (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩) =
      tildeMuEval (T.induce X) w (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) := by
    refine tildeMuEval_congr ?_ (fun _ _ _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl
    ext f; simp only [induce_edgeSet, branchSubhypergraph_edgeSet, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨hf, hs⟩ ↦ ⟨hf.1.1, hs⟩, fun ⟨hf, hs⟩ ↦
      ⟨⟨⟨hf, fun hfe ↦ (hs (hfe ▸ hve)).2 rfl⟩,
        hs.trans (by rw [← branchSubhypergraph_vertexSet]; exact Set.sdiff_subset)⟩, hs⟩⟩
  rw [hcongr]
  refine tildeMuEval_induce_eq_prod_incEdges_subset hT w lam hX ((incEdgesFinset T v).erase e)
    (Finset.erase_subset _ _) (fun g hg u hu z hz ↦ ?_) (fun z hz ↦ ?_)
  · rcases Finset.mem_erase.mp hg with ⟨hge, hg_inc⟩
    rcases mem_incEdgesFinset.mp hg_inc with ⟨hgE, hvg⟩
    obtain ⟨q⟩ := vertReachable_iff_exists_walk.mp (mem_componentOf_iff.mp hz)
    have hstep : ∀ {a b : V} (r : (T.deleteEdge g).Walk a b),
        (T.deleteEdge g).VertReachable u a → (T.deleteEdge e).VertReachable v a →
          (T.deleteEdge e).VertReachable v b := by
      intro a b r hua hva; induction r with
      | nil _ => exact hva
      | cons f hfg ha hb _ _ ih =>
        have hfe : f ≠ e := fun h ↦ hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he hve
          (h ▸ ha) (fun hva_eq ↦ hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hgE hu.1 hvg
            hu.2 (hva_eq ▸ hua)) hva
        exact ih (hua.trans (VertReachable.of_mem_edgeSet hfg ha hb))
          (hva.trans (VertReachable.of_mem_edgeSet (H := T.deleteEdge e) ⟨hfg.1, hfe⟩ ha hb))
    exact ⟨(branchSubhypergraph_vertexSet T e v).symm ▸ mem_componentOf_iff.mpr (hstep q
      (VertReachable.refl (T.mem_vertexSet_of_mem_edgeSet hgE hu.1))
      (VertReachable.of_mem_edgeSet (H := T.deleteEdge e) ⟨hgE, hge⟩ hvg hu.1)),
      fun hzv ↦ hT.isAcyclic.not_vertReachable_deleteEdge_of_mem hgE hu.1 hvg hu.2
        (mem_componentOf_iff.mp (hzv ▸ hz))⟩
  · obtain ⟨p₀, hp₀⟩ := vertReachable_iff_exists_isPath.mp
      (mem_componentOf_iff.mp (branchSubhypergraph_vertexSet T e v ▸ hz.1))
    cases p₀ with
    | nil => exact (hz.2 rfl).elim
    | @cons _ u _ g hgd hvg hug hvu q₀ =>
      exact ⟨g, Finset.mem_erase.mpr ⟨hgd.2, mem_incEdgesFinset.mpr ⟨hgd.1, hvg⟩⟩,
        u, ⟨hug, hvu.symm⟩, walk_vertReachable_deleteEdge_of_notMem
          (q₀.ofSubhypergraph (T.isSubhypergraph_deleteEdge e))
          (by rw [Walk.edges_ofSubhypergraph]; exact (List.nodup_cons.mp hp₀.2).1)⟩

/-- Hypertree branch product factorization for `T.induce (V(T) \ e)`. -/
theorem tildeMuEval_induce_sdiff_edge_eq_prod_branchSubhypergraph [Field R] {T : Hypergraph V}
    [Finite V(T)] (hT : T.IsHypertree) (w : Weighting V R) (lam : E(T) → R)
    {e : Set V} (he : e ∈ E(T)) :
    tildeMuEval (T.induce (V(T) \ e)) w
        (fun f ↦ lam ⟨f.1, (mem_induce_edgeSet_iff.mp f.2).1⟩) =
      ∏ v ∈ vertFinsetOf T e,
        tildeMuEval ((branchSubhypergraph T e v.1).induce
            (V(branchSubhypergraph T e v.1) \ {v.1})) w
          (fun f ↦ lam ⟨f.1,
            branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩) := by
  classical
  let G := T.induce (V(T) \ e)
  have hVG : V(G).Finite :=
    (Set.toFinite V(T)).subset (isSubhypergraph_iff.mp (T.isSubhypergraph_induce _)).1
  let F : V(T) → Hypergraph V := fun v ↦
    (branchSubhypergraph T e v.1).induce (V(branchSubhypergraph T e v.1) \ {v.1})
  have hsub : ∀ v ∈ vertFinsetOf T e, (F v).IsSubhypergraph G := fun v hv ↦ by
    have hVsub : V(branchSubhypergraph T e v.1) \ {v.1} ⊆ V(T) \ e := fun x hx ↦ by
      rw [branchSubhypergraph_vertexSet] at hx
      exact ⟨(T.deleteEdge e).componentOf_subset_vertexSet _ hx.1, fun hxe ↦
        hT.isAcyclic.not_vertReachable_deleteEdge_of_mem he (mem_vertFinsetOf.mp hv) hxe
          (Ne.symm hx.2) (mem_componentOf_iff.mp hx.1)⟩
    refine isSubhypergraph_iff.mpr ⟨?_, fun f hf ↦ mem_induce_edgeSet_iff.mpr
      ⟨branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp hf).1,
        (mem_induce_edgeSet_iff.mp hf).2.trans hVsub⟩⟩
    rw [induce_vertexSet, induce_vertexSet]; exact fun x hx ↦ ⟨(hVsub hx.2).1, hVsub hx.2⟩
  have hdisj : ∀ v₁ ∈ vertFinsetOf T e, ∀ v₂ ∈ vertFinsetOf T e, v₁ ≠ v₂ →
      Disjoint V(F v₁) V(F v₂) := fun v₁ hv₁ v₂ hv₂ hne ↦ by
    refine (hT.isAcyclic.disjoint_componentOf_deleteEdge he (mem_vertFinsetOf.mp hv₁)
      (mem_vertFinsetOf.mp hv₂) (Subtype.coe_ne_coe.mpr hne)).mono ?_ ?_ <;>
      (rw [induce_vertexSet, branchSubhypergraph_vertexSet]; exact Set.inter_subset_left)
  have hcov : E(G) = ⋃ v ∈ vertFinsetOf T e, E(F v) := by
    ext f; simp only [Set.mem_iUnion]
    refine ⟨fun hfG ↦ ?_, fun ⟨v, hv, hf⟩ ↦ (isSubhypergraph_iff.mp (hsub v hv)).2 hf⟩
    rcases mem_induce_edgeSet_iff.mp hfG with ⟨hfT, hfe_sub⟩
    obtain ⟨x, hxf⟩ := hT.hasNonemptyEdges f hfT
    obtain ⟨y, hye⟩ := hT.hasNonemptyEdges e he
    have hfe : f ≠ e := fun h ↦ (hfe_sub (h ▸ hye)).2 hye
    obtain ⟨a, hae, haC⟩ := (hT.deleteEdge_components_eq_image he).1 ▸
      (T.deleteEdge e).componentOf_mem_components (T.mem_vertexSet_of_mem_edgeSet hfT hxf)
    have hf_sub : f ⊆ (T.deleteEdge e).componentOf a :=
      haC ▸ (T.deleteEdge e).subset_componentOf_of_mem_edgeSet ⟨hfT, hfe⟩ hxf
    exact ⟨⟨a, T.mem_vertexSet_of_mem_edgeSet he hae⟩, mem_vertFinsetOf.mpr hae,
      mem_induce_edgeSet_iff.mpr ⟨⟨⟨hfT, hfe⟩, hf_sub⟩, fun z hz ↦
        ⟨(branchSubhypergraph_vertexSet T e a).symm ▸ hf_sub hz,
          fun hza ↦ (hfe_sub hz).2 (hza ▸ hae)⟩⟩⟩
  rw [tildeMuEval_eq_prod_attach_of_disjoint hVG w _ (vertFinsetOf T e) F hsub hdisj hcov,
    Finset.prod_attach (vertFinsetOf T e) (fun v ↦ tildeMuEval (F v) w
      (fun f ↦ lam ⟨f.1, branchSubhypergraph_edgeSet_subset (mem_induce_edgeSet_iff.mp f.2).1⟩))]

end HypertreeBranches

end Papers.arxiv_2203_15339
