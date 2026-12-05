module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Arunkumar, Peter J. Cameron, T.
   Kavaskar, T. Tamizh Chelvam, "Induced subgraphs of zero-divisor graphs", arXiv:2207.11741
   (v1), https://arxiv.org/abs/2207.11741v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.PseudoCographsPolar.ZeroDivisorGraph
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.RingTheory.Spectrum.Prime.Defs

import PaperLib.Algebra.Category.BoolRing

/-!
# Intersection Graphs, Subgraph Universality, and Boolean Zero-Divisor Graphs

This module develops the universality predicates, set-intersection graph representations, and
Boolean-ring zero-divisor graph embeddings for simple undirected graphs from `arXiv:2207.11741v1`:

1. **Subgraph-freeness and universality predicates**: `Papers.arxiv_2207_11741.IsSubgraphFree`,
   `Papers.arxiv_2207_11741.IsWeaklyUniversalSubgraphFree`,
   `Papers.arxiv_2207_11741.IsStronglyUniversalSubgraphFree`, and
   `Papers.arxiv_2207_11741.IsUniversalGraphClass`, with subgraph characterization, isomorphism
   invariance, and universe-transfer APIs.
2. **Set intersection graphs and natural set representations**:
   `Papers.arxiv_2207_11741.setIntersectionGraph`, the natural incident-edge-and-vertex set
   representation `Papers.arxiv_2207_11741.incidentEdgeVertexSet` and isomorphism
   `Papers.arxiv_2207_11741.isoIntersectionGraph` for arbitrary graphs, and the sharp `m + a + b`
   ground-set representation (`Papers.arxiv_2207_11741.exists_fin_setIntersectionGraph_iso_ncard`,
   `Papers.arxiv_2207_11741.exists_fin_setIntersectionGraph_iso_card`) accounting for edges,
   isolated vertices, and isolated edges.
3. **Boolean rings, Stone spectrum duality, and zero-divisor graph universality**: the power-set
   Boolean ring isomorphism `Papers.arxiv_2207_11741.asBoolRingSetPiZModTwo`, finite Stone
   representation `Papers.arxiv_2207_11741.booleanRingEquivPiZModTwo`, the complement-intersection
   characterization of induced subgraphs of Boolean zero-divisor graphs
   (`Papers.arxiv_2207_11741.exists_booleanRing_zeroDivisorGraph_embedding_iff`,
   `Papers.arxiv_2207_11741.exists_finite_booleanRing_zeroDivisorGraph_embedding_iff`), the $2^p$
   order bounds, universality of finite Boolean zero-divisor graphs
   (`Papers.arxiv_2207_11741.exists_finite_booleanRing_zeroDivisorGraph_embedding`,
   `Papers.arxiv_2207_11741.isUniversalGraphClass_booleanZeroDivisorGraphs`), the
   $\mathbb{Z}_2^k$ product embedding
   (`Papers.arxiv_2207_11741.exists_pos_pi_zmod_two_zeroDivisorGraph_embedding`), and explicit
   non-vacuity witnesses on `SimpleGraph.cycleGraph 4`.

Note: `Papers.arxiv_2207_11741.setIntersectionGraph` models intersection graphs on a subset
collection `X : Set (Set A)`, distinct in carrier signature and declaration name from the indexed
feature-map `SimpleGraph.intersectionGraph` in
`PaperLib.Probability.RandomIntersectionGraph.Basic`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2207_11741`:

* `IsSubgraphFree`, `IsWeaklyUniversalSubgraphFree`, `IsStronglyUniversalSubgraphFree`,
  `IsUniversalGraphClass`
* `setIntersectionGraph`, `setIntersectionGraphIsoOfEquiv`, `incidentEdgeVertexSet`,
  `isoIntersectionGraph`, `exists_fin_setIntersectionGraph_iso_ncard`,
  `exists_fin_setIntersectionGraph_iso_card`
* `asBoolRingSetPiZModTwo`, `card_asBoolRing_set`, `booleanRingEquivPiZModTwo`
* `embeddingZeroDivisorGraphAsBoolRingSet`, `embeddingZeroDivisorGraphAsBoolRingSetSum`,
  `exists_booleanRing_zeroDivisorGraph_embedding_iff`,
  `exists_finite_booleanRing_zeroDivisorGraph_embedding_iff`,
  `exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow`,
  `exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow_add_two`
* `exists_finite_booleanRing_zeroDivisorGraph_embedding`, `booleanZeroDivisorGraphClass`,
  `isUniversalGraphClass_booleanZeroDivisorGraphs`,
  `exists_pos_pi_zmod_two_zeroDivisorGraph_embedding`, `cycleGraphFourZeroDivisorEmbedding`

## Source correspondence

`main.tex` (`arXiv:2207.11741v1`):
* Section 1 universality definitions (lines 86–89): `IsSubgraphFree`, `isSubgraphFree_def`,
  `isSubgraphFree_iff`, `isSubgraphFree_iff_forall_subgraph_isEmpty_iso`,
  `isSubgraphFree_iff_of_iso_left`, `isSubgraphFree_iff_of_iso_right`,
  `IsWeaklyUniversalSubgraphFree`, `isWeaklyUniversalSubgraphFree_def`,
  `isWeaklyUniversalSubgraphFree_iff`, `isWeaklyUniversalSubgraphFree_iff_of_iso`,
  `IsStronglyUniversalSubgraphFree`, `isStronglyUniversalSubgraphFree_def`,
  `isStronglyUniversalSubgraphFree_iff`,
  `IsStronglyUniversalSubgraphFree.isWeaklyUniversalSubgraphFree`,
  `isStronglyUniversalSubgraphFree_iff_of_iso`, `IsUniversalGraphClass`,
  `isUniversalGraphClass_def`, `isUniversalGraphClass_iff`,
  `IsUniversalGraphClass.exists_embedding`
* Definition 1 (lines 105–110): `setIntersectionGraph`, `setIntersectionGraph_def`,
  `setIntersectionGraph_adj`, `setIntersectionGraphIsoOfEquiv`
* `\label{intersection}` (lines 112–126), `\label{rem1}` (lines 128–134), and Section 4
  intersection cardinality bound (lines 559–561): `incidentEdgeVertexSet`,
  `incidentEdgeVertexSet_def`, `incidentEdgeVertexSet_injective`,
  `inter_incidentEdgeVertexSet_nonempty_iff`, `isoIntersectionGraph`,
  `exists_finite_setIntersectionGraph_iso`, `exists_fin_setIntersectionGraph_iso_ncard`,
  `exists_fin_setIntersectionGraph_iso_card`
* `\label{lemmaBoolean}` (lines 141–150): `embeddingZeroDivisorGraphAsBoolRingSet`,
  `embeddingZeroDivisorGraphAsBoolRingSetSum`, `exists_booleanRing_zeroDivisorGraph_embedding_iff`,
  `exists_finite_booleanRing_zeroDivisorGraph_embedding_iff`
* `\label{theoremboolean}` (lines 152–158) and Section 4 Boolean order bound (lines 557–558):
  `card_asBoolRing_set`, `exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow`,
  `exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow_add_two`,
  `exists_finite_booleanRing_zeroDivisorGraph_embedding_univ`,
  `exists_finite_booleanRing_zeroDivisorGraph_embedding`, `booleanZeroDivisorGraphClass`,
  `isUniversalGraphClass_booleanZeroDivisorGraphs`
* Section 2.1 Corollary (lines 160–164): `asBoolRingSetPiZModTwo`, `booleanRingEquivPiZModTwo`,
  `exists_pos_pi_zmod_two_zeroDivisorGraph_embedding`, `cycleGraphFourZeroDivisorEmbedding`,
  `exists_pos_pi_zmod_two_zeroDivisorGraph_embedding_cycleGraph_four`,
  `isSubgraphFree_cycleGraph_four_completeGraph_three`,
  `not_isSubgraphFree_cycleGraph_four_completeGraph_two`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11741

open SimpleGraph
open scoped symmDiff

universe u v

/-! ### 1. Subgraph-Freeness and Graph Universality Predicates -/

section SubgraphFree

variable {V V' U U' : Type*}

/-- A graph `H` is `G`-free (`Papers.arxiv_2207_11741.IsSubgraphFree H G`) if there is no
injective graph homomorphism `G →g H`, equivalently no subgraph of `H` is isomorphic to `G`. -/
def IsSubgraphFree (H : SimpleGraph V) (G : SimpleGraph U) : Prop :=
  ∀ f : G →g H, ¬ Function.Injective f

/-- Definitional equality for `Papers.arxiv_2207_11741.IsSubgraphFree`. -/
theorem isSubgraphFree_def (H : SimpleGraph V) (G : SimpleGraph U) :
    IsSubgraphFree H G = (∀ f : G →g H, ¬ Function.Injective f) := rfl

@[simp, grind =] theorem isSubgraphFree_iff {H : SimpleGraph V} {G : SimpleGraph U} :
    IsSubgraphFree H G ↔ ∀ f : G →g H, ¬ Function.Injective f := Iff.rfl

/-- `H` is `G`-free if and only if no subgraph of `H` is isomorphic to `G`. -/
theorem isSubgraphFree_iff_forall_subgraph_isEmpty_iso {H : SimpleGraph V} {G : SimpleGraph U} :
    IsSubgraphFree H G ↔ ∀ H' : H.Subgraph, IsEmpty (H'.coe ≃g G) := by
  rw [isSubgraphFree_iff]
  refine ⟨fun h H' ↦ ⟨fun e ↦ h (H'.hom.comp e.symm.toHom)
    (Subtype.val_injective.comp e.symm.injective)⟩, fun h f hf ↦ ?_⟩
  let H' : H.Subgraph :=
    { verts := Set.range f
      Adj a b := ∃ x y : U, G.Adj x y ∧ f x = a ∧ f y = b
      adj_sub := by rintro _ _ ⟨x, y, hadj, rfl, rfl⟩; exact f.map_rel hadj
      edge_vert := by rintro _ _ ⟨x, _, _, rfl, _⟩; exact ⟨x, rfl⟩
      symm := ⟨by
        rintro _ _ ⟨x, y, hadj, rfl, rfl⟩
        exact ⟨y, x, hadj.symm, rfl, rfl⟩⟩ }
  let e : G ≃g H'.coe :=
    { toEquiv := Equiv.ofInjective f hf
      map_rel_iff' := fun {x y} ↦ by
        change H'.Adj (f x) (f y) ↔ G.Adj x y
        exact ⟨fun ⟨x', y', hadj, hx, hy⟩ ↦ hf hx ▸ hf hy ▸ hadj,
          fun hadj ↦ ⟨x, y, hadj, rfl, rfl⟩⟩ }
  exact (h H').false e.symm

/-- Graph isomorphism on the host graph preserves `Papers.arxiv_2207_11741.IsSubgraphFree`. -/
theorem isSubgraphFree_iff_of_iso_left {H : SimpleGraph V} {H' : SimpleGraph V'}
    (e : H ≃g H') (G : SimpleGraph U) :
    IsSubgraphFree H G ↔ IsSubgraphFree H' G := by
  simp only [isSubgraphFree_iff]
  exact ⟨fun h f hf ↦ h (e.symm.toHom.comp f) (e.symm.injective.comp hf),
    fun h f hf ↦ h (e.toHom.comp f) (e.injective.comp hf)⟩

/-- Graph isomorphism on the forbidden graph preserves
`Papers.arxiv_2207_11741.IsSubgraphFree`. -/
theorem isSubgraphFree_iff_of_iso_right (H : SimpleGraph V) {G : SimpleGraph U}
    {G' : SimpleGraph U'} (e : G ≃g G') :
    IsSubgraphFree H G ↔ IsSubgraphFree H G' := by
  simp only [isSubgraphFree_iff]
  exact ⟨fun h f hf ↦ h (f.comp e.toHom) (hf.comp e.injective),
    fun h f hf ↦ h (f.comp e.symm.toHom) (hf.comp e.symm.injective)⟩

end SubgraphFree

section Universality

/-- A graph `H : SimpleGraph V` (`V : Type u`) is weakly universal `G`-free if `V` is countable,
`H` is `G`-free, and every countable `G`-free graph in universe `u` admits an injective graph
homomorphism into `H`. -/
def IsWeaklyUniversalSubgraphFree {V : Type u} {U : Type v}
    (H : SimpleGraph V) (G : SimpleGraph U) : Prop :=
  Countable V ∧ IsSubgraphFree H G ∧
    ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
      IsSubgraphFree K G → ∃ f : K →g H, Function.Injective f

/-- Definitional equality for `Papers.arxiv_2207_11741.IsWeaklyUniversalSubgraphFree`. -/
theorem isWeaklyUniversalSubgraphFree_def {V : Type u} {U : Type v}
    (H : SimpleGraph V) (G : SimpleGraph U) :
    IsWeaklyUniversalSubgraphFree H G =
      (Countable V ∧ IsSubgraphFree H G ∧
        ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
          IsSubgraphFree K G → ∃ f : K →g H, Function.Injective f) := rfl

@[grind =] theorem isWeaklyUniversalSubgraphFree_iff {V : Type u} {U : Type v}
    {H : SimpleGraph V} {G : SimpleGraph U} :
    IsWeaklyUniversalSubgraphFree H G ↔
      Countable V ∧ IsSubgraphFree H G ∧
        ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
          IsSubgraphFree K G → ∃ f : K →g H, Function.Injective f := Iff.rfl

/-- Graph isomorphism preserves `Papers.arxiv_2207_11741.IsWeaklyUniversalSubgraphFree`. -/
theorem isWeaklyUniversalSubgraphFree_iff_of_iso {V V' : Type u} {U : Type v}
    {H : SimpleGraph V} {H' : SimpleGraph V'} (e : H ≃g H') (G : SimpleGraph U) :
    IsWeaklyUniversalSubgraphFree H G ↔ IsWeaklyUniversalSubgraphFree H' G := by
  rw [isWeaklyUniversalSubgraphFree_iff, isWeaklyUniversalSubgraphFree_iff]
  refine ⟨fun ⟨hc, hfree, huniv⟩ ↦ ⟨by let _ := hc; exact Countable.of_equiv V e.toEquiv,
      (isSubgraphFree_iff_of_iso_left e G).mp hfree, fun W _ K hK ↦ ?_⟩,
    fun ⟨hc, hfree, huniv⟩ ↦ ⟨by let _ := hc; exact Countable.of_equiv V' e.symm.toEquiv,
      (isSubgraphFree_iff_of_iso_left e G).mpr hfree, fun W _ K hK ↦ ?_⟩⟩
  · obtain ⟨f, hf⟩ := huniv W K hK
    exact ⟨e.toHom.comp f, e.injective.comp hf⟩
  · obtain ⟨f, hf⟩ := huniv W K hK
    exact ⟨e.symm.toHom.comp f, e.symm.injective.comp hf⟩

/-- A graph `H : SimpleGraph V` (`V : Type u`) is strongly universal `G`-free if `V` is countable,
`H` is `G`-free, and every countable `G`-free graph in universe `u` embeds into `H` as an induced
subgraph. -/
def IsStronglyUniversalSubgraphFree {V : Type u} {U : Type v}
    (H : SimpleGraph V) (G : SimpleGraph U) : Prop :=
  Countable V ∧ IsSubgraphFree H G ∧
    ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
      IsSubgraphFree K G → Nonempty (K ↪g H)

/-- Definitional equality for `Papers.arxiv_2207_11741.IsStronglyUniversalSubgraphFree`. -/
theorem isStronglyUniversalSubgraphFree_def {V : Type u} {U : Type v}
    (H : SimpleGraph V) (G : SimpleGraph U) :
    IsStronglyUniversalSubgraphFree H G =
      (Countable V ∧ IsSubgraphFree H G ∧
        ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
          IsSubgraphFree K G → Nonempty (K ↪g H)) := rfl

@[grind =] theorem isStronglyUniversalSubgraphFree_iff {V : Type u} {U : Type v}
    {H : SimpleGraph V} {G : SimpleGraph U} :
    IsStronglyUniversalSubgraphFree H G ↔
      Countable V ∧ IsSubgraphFree H G ∧
        ∀ (W : Type u) [Countable W] (K : SimpleGraph W),
          IsSubgraphFree K G → Nonempty (K ↪g H) := Iff.rfl

/-- Every strongly universal `G`-free graph is weakly universal `G`-free. -/
theorem IsStronglyUniversalSubgraphFree.isWeaklyUniversalSubgraphFree {V : Type u} {U : Type v}
    {H : SimpleGraph V} {G : SimpleGraph U} (h : IsStronglyUniversalSubgraphFree H G) :
    IsWeaklyUniversalSubgraphFree H G := by
  obtain ⟨hc, hfree, huniv⟩ := h
  exact ⟨hc, hfree, fun W _ K hK ↦
    let ⟨f⟩ := huniv W K hK
    ⟨f.toHom, f.injective⟩⟩

/-- Graph isomorphism preserves `Papers.arxiv_2207_11741.IsStronglyUniversalSubgraphFree`. -/
theorem isStronglyUniversalSubgraphFree_iff_of_iso {V V' : Type u} {U : Type v}
    {H : SimpleGraph V} {H' : SimpleGraph V'} (e : H ≃g H') (G : SimpleGraph U) :
    IsStronglyUniversalSubgraphFree H G ↔ IsStronglyUniversalSubgraphFree H' G := by
  rw [isStronglyUniversalSubgraphFree_iff, isStronglyUniversalSubgraphFree_iff]
  refine ⟨fun ⟨hc, hfree, huniv⟩ ↦ ⟨by let _ := hc; exact Countable.of_equiv V e.toEquiv,
      (isSubgraphFree_iff_of_iso_left e G).mp hfree, fun W _ K hK ↦ ?_⟩,
    fun ⟨hc, hfree, huniv⟩ ↦ ⟨by let _ := hc; exact Countable.of_equiv V' e.symm.toEquiv,
      (isSubgraphFree_iff_of_iso_left e G).mpr hfree, fun W _ K hK ↦ ?_⟩⟩
  · obtain ⟨f⟩ := huniv W K hK
    exact ⟨e.toEmbedding.comp f⟩
  · obtain ⟨f⟩ := huniv W K hK
    exact ⟨e.symm.toEmbedding.comp f⟩

/-- A class `C` of graphs in universe `u` is universal if every finite graph in universe `u`
is isomorphic to an induced subgraph of some graph in `C`. -/
def IsUniversalGraphClass (C : Set (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∀ (V : Type u) [Finite V] (G : SimpleGraph V), ∃ H ∈ C, Nonempty (G ↪g H.2)

/-- Definitional equality for `Papers.arxiv_2207_11741.IsUniversalGraphClass`. -/
theorem isUniversalGraphClass_def (C : Set (Σ W : Type u, SimpleGraph W)) :
    IsUniversalGraphClass C =
      (∀ (V : Type u) [Finite V] (G : SimpleGraph V), ∃ H ∈ C, Nonempty (G ↪g H.2)) := rfl

@[grind =] theorem isUniversalGraphClass_iff {C : Set (Σ W : Type u, SimpleGraph W)} :
    IsUniversalGraphClass C ↔
      ∀ (V : Type u) [Finite V] (G : SimpleGraph V), ∃ H ∈ C, Nonempty (G ↪g H.2) := Iff.rfl

/-- Universe-polymorphic elimination for `Papers.arxiv_2207_11741.IsUniversalGraphClass`: any
finite graph in an arbitrary universe `v` embeds as an induced subgraph into a member of `C`. -/
theorem IsUniversalGraphClass.exists_embedding {C : Set (Σ W : Type u, SimpleGraph W)}
    (hC : IsUniversalGraphClass C) {V : Type v} [Finite V] (G : SimpleGraph V) :
    ∃ H ∈ C, Nonempty (G ↪g H.2) := by
  let e : V ≃ ULift.{u} (Fin (Nat.card V)) := (Finite.equivFin V).trans Equiv.ulift.symm
  let G' : SimpleGraph (ULift.{u} (Fin (Nat.card V))) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  obtain ⟨H, hH, ⟨f⟩⟩ := hC (ULift.{u} (Fin (Nat.card V))) G'
  exact ⟨H, hH, ⟨f.comp hiso.toEmbedding⟩⟩

end Universality

/-! ### 2. Set Intersection Graphs `𝒢(X)` -/

/-- The intersection graph `𝒢(X)` on a collection `X : Set (Set A)` of subsets of `A`: vertices
are elements of `X`, and distinct subsets are adjacent iff their intersection is nonempty. -/
def setIntersectionGraph {A : Type*} (X : Set (Set A)) : SimpleGraph X where
  Adj S T := S ≠ T ∧ (S.1 ∩ T.1).Nonempty
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Set.inter_comm _ _ ▸ h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional characterization of adjacency in
`Papers.arxiv_2207_11741.setIntersectionGraph`. -/
theorem setIntersectionGraph_def {A : Type*} (X : Set (Set A)) (S T : X) :
    (setIntersectionGraph X).Adj S T = (S ≠ T ∧ (S.1 ∩ T.1).Nonempty) := rfl

@[simp, grind =] theorem setIntersectionGraph_adj {A : Type*} {X : Set (Set A)} {S T : X} :
    (setIntersectionGraph X).Adj S T ↔ S ≠ T ∧ (S.1 ∩ T.1).Nonempty := Iff.rfl

/-- A bijection `e : A ≃ B` of ground sets induces an isomorphism of set intersection graphs
between `X : Set (Set A)` and `(fun S ↦ e '' S) '' X : Set (Set B)`. -/
def setIntersectionGraphIsoOfEquiv {A B : Type*} (e : A ≃ B) (X : Set (Set A)) :
    setIntersectionGraph X ≃g setIntersectionGraph ((fun S : Set A ↦ e '' S) '' X) where
  toFun S := ⟨e '' S.1, ⟨S.1, S.2, rfl⟩⟩
  invFun T := ⟨e.symm '' T.1, by
    obtain ⟨S, hS, hST⟩ := T.2
    have heq : e.symm '' T.1 = S := by
      rw [← hST]
      ext a
      simp
    rwa [heq]⟩
  left_inv S := Subtype.ext (by ext a; simp)
  right_inv T := Subtype.ext (by ext b; simp)
  map_rel_iff' {S T} := by
    rw [setIntersectionGraph_adj, setIntersectionGraph_adj,
      ne_eq, Subtype.ext_iff, ne_eq, Subtype.ext_iff]
    change ¬ e '' S.1 = e '' T.1 ∧ (e '' S.1 ∩ e '' T.1).Nonempty ↔
      ¬ S.1 = T.1 ∧ (S.1 ∩ T.1).Nonempty
    rw [Set.image_eq_image e.injective, ← Set.image_inter e.injective, Set.image_nonempty]

@[simp] theorem coe_setIntersectionGraphIsoOfEquiv_apply {A B : Type*} (e : A ≃ B)
    (X : Set (Set A)) (S : X) :
    (setIntersectionGraphIsoOfEquiv e X S : Set B) = e '' S.1 := rfl

/-! ### 3. Natural Set Representation and Exact `m + a + b` Ground-Set Bound -/

section NaturalRepresentation

variable {V : Type u}

private lemma adj_of_mem_edgeSet_of_ne {G : SimpleGraph V} {e : Sym2 V} {v w : V}
    (he : e ∈ G.edgeSet) (hv : v ∈ e) (hw : w ∈ e) (hvw : v ≠ w) : G.Adj v w := by
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet] at he
    rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact absurd rfl hvw
    · exact he
    · exact he.symm
    · exact absurd rfl hvw

/-- Natural set representation of a vertex `v` of `G : SimpleGraph V` inside `Sym2 V ⊕ V`,
consisting of all edges of `G` incident with `v` (tagged left) together with `v` itself (tagged
right). -/
def incidentEdgeVertexSet (G : SimpleGraph V) (v : V) : Set (Sym2 V ⊕ V) :=
  {x | ∃ e ∈ G.edgeSet, v ∈ e ∧ x = .inl e} ∪ {.inr v}

/-- Definitional equality for `Papers.arxiv_2207_11741.incidentEdgeVertexSet`. -/
theorem incidentEdgeVertexSet_def (G : SimpleGraph V) (v : V) :
    incidentEdgeVertexSet G v = {x | ∃ e ∈ G.edgeSet, v ∈ e ∧ x = .inl e} ∪ {.inr v} := rfl

@[simp, grind =] theorem inl_mem_incidentEdgeVertexSet_iff (G : SimpleGraph V) (v : V)
    (e : Sym2 V) : .inl e ∈ incidentEdgeVertexSet G v ↔ e ∈ G.edgeSet ∧ v ∈ e := by
  simp [incidentEdgeVertexSet]

@[simp, grind =] theorem inr_mem_incidentEdgeVertexSet_iff (G : SimpleGraph V) (v u : V) :
    .inr u ∈ incidentEdgeVertexSet G v ↔ u = v := by
  simp [incidentEdgeVertexSet]

/-- The natural set representation `incidentEdgeVertexSet G` is injective on vertices. -/
theorem incidentEdgeVertexSet_injective (G : SimpleGraph V) :
    Function.Injective (incidentEdgeVertexSet G) := by
  intro v w hvw
  have hmem : (.inr v : Sym2 V ⊕ V) ∈ incidentEdgeVertexSet G w :=
    hvw ▸ (inr_mem_incidentEdgeVertexSet_iff G v v).mpr rfl
  exact (inr_mem_incidentEdgeVertexSet_iff G w v).mp hmem

/-- Distinct vertices `v ≠ w` are adjacent in `G` iff their incident-edge-and-vertex sets have
nonempty intersection. -/
theorem inter_incidentEdgeVertexSet_nonempty_iff (G : SimpleGraph V) {v w : V} (hvw : v ≠ w) :
    (incidentEdgeVertexSet G v ∩ incidentEdgeVertexSet G w).Nonempty ↔ G.Adj v w := by
  refine ⟨?_, fun hadj ↦ ⟨.inl s(v, w), ?_, ?_⟩⟩
  · rintro ⟨e | u, hv, hw⟩
    · obtain ⟨he, hve⟩ := (inl_mem_incidentEdgeVertexSet_iff G v e).mp hv
      obtain ⟨_, hwe⟩ := (inl_mem_incidentEdgeVertexSet_iff G w e).mp hw
      exact adj_of_mem_edgeSet_of_ne he hve hwe hvw
    · have huv := (inr_mem_incidentEdgeVertexSet_iff G v u).mp hv
      have huw := (inr_mem_incidentEdgeVertexSet_iff G w u).mp hw
      exact absurd (huv.symm.trans huw) hvw
  · exact (inl_mem_incidentEdgeVertexSet_iff G v s(v, w)).mpr
      ⟨G.mem_edgeSet.mpr hadj, Sym2.mem_mk_left v w⟩
  · exact (inl_mem_incidentEdgeVertexSet_iff G w s(v, w)).mpr
      ⟨G.mem_edgeSet.mpr hadj, Sym2.mem_mk_right v w⟩

/-- Canonical isomorphism identifying any graph `G` with the intersection graph of the range of
`incidentEdgeVertexSet G`. -/
noncomputable def isoIntersectionGraph (G : SimpleGraph V) :
    G ≃g setIntersectionGraph (Set.range (incidentEdgeVertexSet G)) where
  toEquiv := Equiv.ofInjective (incidentEdgeVertexSet G) (incidentEdgeVertexSet_injective G)
  map_rel_iff' {v w} := by
    rw [setIntersectionGraph_adj, (Equiv.ofInjective _ _).injective.ne_iff]
    change v ≠ w ∧ (incidentEdgeVertexSet G v ∩ incidentEdgeVertexSet G w).Nonempty ↔ G.Adj v w
    exact ⟨fun ⟨hvw, h⟩ ↦ (inter_incidentEdgeVertexSet_nonempty_iff G hvw).mp h,
      fun hadj ↦ ⟨hadj.ne, (inter_incidentEdgeVertexSet_nonempty_iff G hadj.ne).mpr hadj⟩⟩

@[simp] theorem isoIntersectionGraph_apply (G : SimpleGraph V) (v : V) :
    isoIntersectionGraph G v = ⟨incidentEdgeVertexSet G v, ⟨v, rfl⟩⟩ := rfl

@[simp] theorem coe_isoIntersectionGraph_apply (G : SimpleGraph V) (v : V) :
    (isoIntersectionGraph G v : Set (Sym2 V ⊕ V)) = incidentEdgeVertexSet G v := rfl

/-- Every finite graph `G : SimpleGraph V` (`V : Type u`) is isomorphic to a set intersection graph
over a finite ground type in universe `u`. -/
theorem exists_finite_setIntersectionGraph_iso [Finite V] (G : SimpleGraph V) :
    ∃ (A : Type u) (_ : Finite A) (X : Set (Set A)),
      Nonempty (G ≃g setIntersectionGraph X) :=
  ⟨Sym2 V ⊕ V, inferInstance, Set.range (incidentEdgeVertexSet G), ⟨isoIntersectionGraph G⟩⟩

end NaturalRepresentation

section ExactEdgeIsolatedRepresentation

/-- Every finite graph `G : SimpleGraph V` admits an intersection representation over a ground set
`Fin (m + a + b)` where `m = G.edgeSet.ncard` is the number of edges,
`a = {v : V | G.IsIsolated v}.ncard` is the number of isolated vertices, and
`b = {e ∈ G.edgeSet | ∀ v ∈ e, (G.neighborSet v).ncard = 1}.ncard` is the number of isolated
edges. -/
theorem exists_fin_setIntersectionGraph_iso_ncard {V : Type u} [Finite V] (G : SimpleGraph V) :
    ∃ X : Set (Set (Fin (G.edgeSet.ncard + {v : V | G.IsIsolated v}.ncard +
        {e ∈ G.edgeSet | ∀ v ∈ e, (G.neighborSet v).ncard = 1}.ncard))),
      Nonempty (G ≃g setIntersectionGraph X) := by
  classical
  let E : Set (Sym2 V) := G.edgeSet
  let IsoV : Set V := {v : V | G.IsIsolated v}
  let IsoE : Set (Sym2 V) := {e ∈ G.edgeSet | ∀ v ∈ e, (G.neighborSet v).ncard = 1}
  let Ω : Type u := E ⊕ IsoV ⊕ IsoE
  let rep : IsoE → V := fun e ↦ (Quot.out e.1).1
  let Φ : V → Set Ω := fun v ↦
    {x : Ω | ∃ e : E, v ∈ e.1 ∧ x = .inl e} ∪
      {x : Ω | ∃ hv : v ∈ IsoV, x = .inr (.inl ⟨v, hv⟩)} ∪
      {x : Ω | ∃ e : IsoE, v ∈ e.1 ∧ rep e = v ∧ x = .inr (.inr e)}
  have hrep_mem : ∀ e : IsoE, rep e ∈ e.1 := fun e ↦ by
    have hout : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    rw [← hout]
    exact Sym2.mem_mk_left _ _
  have hΦ_inj : Function.Injective Φ := by
    intro v w hvw_eq
    by_contra hvw
    by_cases hv_iso : v ∈ IsoV
    · have hmem : (.inr (.inl ⟨v, hv_iso⟩) : Ω) ∈ Φ w := by
        rw [← hvw_eq]
        exact Or.inl (Or.inr ⟨hv_iso, rfl⟩)
      rcases hmem with (⟨_, _, h⟩ | ⟨_, h⟩) | ⟨_, _, _, h⟩
      · cases h
      · exact hvw (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h)))
      · cases h
    · have hv_not_iso : ¬ G.IsIsolated v := hv_iso
      rw [IsIsolated, not_forall] at hv_not_iso
      obtain ⟨u₀, hu₀⟩ := hv_not_iso
      have hu₀_adj : G.Adj v u₀ := of_not_not hu₀
      have hsub_vw : ∀ u, G.Adj v u → u = w := fun u hadj ↦ by
        let e : E := ⟨s(v, u), G.mem_edgeSet.mpr hadj⟩
        have hmem : (.inl e : Ω) ∈ Φ w := by
          rw [← hvw_eq]
          exact Or.inl (Or.inl ⟨e, Sym2.mem_mk_left v u, rfl⟩)
        rcases hmem with (⟨e', hwe', h⟩ | ⟨_, h⟩) | ⟨_, _, _, h⟩
        · have he' : e' = e := Sum.inl.inj h.symm
          rw [he'] at hwe'
          rcases Sym2.mem_iff.mp hwe' with h1 | h2
          · exact absurd h1.symm hvw
          · exact h2.symm
        · cases h
        · cases h
      have hadj_vw : G.Adj v w := hsub_vw u₀ hu₀_adj ▸ hu₀_adj
      have hsub_wv : ∀ u, G.Adj w u → u = v := fun u hadj ↦ by
        let e : E := ⟨s(w, u), G.mem_edgeSet.mpr hadj⟩
        have hmem : (.inl e : Ω) ∈ Φ v := by
          rw [hvw_eq]
          exact Or.inl (Or.inl ⟨e, Sym2.mem_mk_left w u, rfl⟩)
        rcases hmem with (⟨e', hve', h⟩ | ⟨_, h⟩) | ⟨_, _, _, h⟩
        · have he' : e' = e := Sum.inl.inj h.symm
          rw [he'] at hve'
          rcases Sym2.mem_iff.mp hve' with h1 | h2
          · exact absurd h1 hvw
          · exact h2.symm
        · cases h
        · cases h
      have hnv : G.neighborSet v = {w} := by
        ext u; exact ⟨hsub_vw u, fun hu ↦ hu ▸ hadj_vw⟩
      have hnw : G.neighborSet w = {v} := by
        ext u; exact ⟨hsub_wv u, fun hu ↦ hu ▸ hadj_vw.symm⟩
      have he₀_iso : s(v, w) ∈ IsoE := by
        refine ⟨G.mem_edgeSet.mpr hadj_vw, fun z hz ↦ ?_⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · rw [hnv, Set.ncard_singleton]
        · rw [hnw, Set.ncard_singleton]
      let e₀ : IsoE := ⟨s(v, w), he₀_iso⟩
      rcases Sym2.mem_iff.mp (hrep_mem e₀) with hrep_v | hrep_w
      · have hmem : (.inr (.inr e₀) : Ω) ∈ Φ w := by
          rw [← hvw_eq]
          exact Or.inr ⟨e₀, Sym2.mem_mk_left v w, hrep_v, rfl⟩
        rcases hmem with (⟨_, _, h⟩ | ⟨_, h⟩) | ⟨e', _, hrep_w', h⟩
        · cases h
        · cases h
        · have he' : e' = e₀ := Sum.inr.inj (Sum.inr.inj h.symm)
          exact hvw (hrep_v.symm.trans (he' ▸ hrep_w'))
      · have hmem : (.inr (.inr e₀) : Ω) ∈ Φ v := by
          rw [hvw_eq]
          exact Or.inr ⟨e₀, Sym2.mem_mk_right v w, hrep_w, rfl⟩
        rcases hmem with (⟨_, _, h⟩ | ⟨_, h⟩) | ⟨e', _, hrep_v', h⟩
        · cases h
        · cases h
        · have he' : e' = e₀ := Sum.inr.inj (Sum.inr.inj h.symm)
          exact hvw ((he' ▸ hrep_v').symm.trans hrep_w)
  have hΦ_inter : ∀ {v w : V}, v ≠ w → ((Φ v ∩ Φ w).Nonempty ↔ G.Adj v w) := by
    intro v w hvw
    refine ⟨?_, fun hadj ↦ ?_⟩
    · rintro ⟨x, hxv, hxw⟩
      rcases hxv with (⟨ev, hvev, rfl⟩ | ⟨hv, rfl⟩) | ⟨ev, _, hrepv, rfl⟩
      · rcases hxw with (⟨ew, hwew, h⟩ | ⟨_, h⟩) | ⟨_, _, _, h⟩
        · have heq : ew = ev := Sum.inl.inj h.symm
          exact adj_of_mem_edgeSet_of_ne ev.2 hvev (heq ▸ hwew) hvw
        · cases h
        · cases h
      · rcases hxw with (⟨_, _, h⟩ | ⟨hw, h⟩) | ⟨_, _, _, h⟩
        · cases h
        · exact absurd (congrArg Subtype.val (Sum.inl.inj (Sum.inr.inj h))) hvw
        · cases h
      · rcases hxw with (⟨_, _, h⟩ | ⟨_, h⟩) | ⟨ew, _, hrepw, h⟩
        · cases h
        · cases h
        · have heq : ew = ev := Sum.inr.inj (Sum.inr.inj h.symm)
          exact absurd (hrepv.symm.trans (heq ▸ hrepw)) hvw
    · let e : E := ⟨s(v, w), G.mem_edgeSet.mpr hadj⟩
      exact ⟨.inl e, Or.inl (Or.inl ⟨e, Sym2.mem_mk_left v w, rfl⟩),
        Or.inl (Or.inl ⟨e, Sym2.mem_mk_right v w, rfl⟩)⟩
  let isoΩ : G ≃g setIntersectionGraph (Set.range Φ) :=
    { toEquiv := Equiv.ofInjective Φ hΦ_inj
      map_rel_iff' := fun {v w} ↦ by
        rw [setIntersectionGraph_adj, (Equiv.ofInjective Φ hΦ_inj).injective.ne_iff]
        change v ≠ w ∧ (Φ v ∩ Φ w).Nonempty ↔ G.Adj v w
        exact ⟨fun ⟨hvw, h⟩ ↦ (hΦ_inter hvw).mp h,
          fun hadj ↦ ⟨hadj.ne, (hΦ_inter hadj.ne).mpr hadj⟩⟩ }
  have hcard : Nat.card Ω = E.ncard + IsoV.ncard + IsoE.ncard := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      Nat.card_coe_set_eq, Nat.add_assoc]
  let eFin : Ω ≃ Fin (E.ncard + IsoV.ncard + IsoE.ncard) :=
    (Finite.equivFin Ω).trans (finCongr hcard)
  exact ⟨(fun S : Set Ω ↦ eFin '' S) '' Set.range Φ,
    ⟨isoΩ.trans (setIntersectionGraphIsoOfEquiv eFin _)⟩⟩

/-- Finite `Finset`-cardinality formulation of the `m + a + b` intersection representation: for
every finite graph `G` with `m = G.edgeFinset.card` edges, `a` isolated vertices, and `b` isolated
edges, `G` is isomorphic to a set intersection graph over `Fin (m + a + b)`. -/
theorem exists_fin_setIntersectionGraph_iso_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X : Set (Set (Fin (G.edgeFinset.card +
        (Finset.univ.filter fun v : V ↦ G.degree v = 0).card +
        (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, G.degree v = 1).card))),
      Nonempty (G ≃g setIntersectionGraph X) := by
  have hm : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have ha : (Finset.univ.filter fun v : V ↦ G.degree v = 0).card =
      {v : V | G.IsIsolated v}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [degree_eq_zero]
  have hb : (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, G.degree v = 1).card =
      {e ∈ G.edgeSet | ∀ v ∈ e, (G.neighborSet v).ncard = 1}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [ncard_neighborSet]
  rw [hm, ha, hb]
  exact exists_fin_setIntersectionGraph_iso_ncard G

end ExactEdgeIsolatedRepresentation

/-! ### 4. Power-Set Boolean Ring Isomorphism and Finite Stone Representation -/

private lemma zmod_two_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => absurd (Nat.lt_of_add_lt_add_right h) (Nat.not_lt_zero n)

/-- Canonical ring isomorphism `AsBoolRing (Set α) ≃+* (α → ZMod 2)` sending each subset of `α` to
its `{0, 1}`-valued indicator function. -/
noncomputable def asBoolRingSetPiZModTwo (α : Type*) :
    AsBoolRing (Set α) ≃+* (α → ZMod 2) where
  toFun S a := by classical exact if a ∈ ofBoolRing S then 1 else 0
  invFun f := toBoolRing {a : α | f a = 1}
  left_inv S := by
    classical
    apply ofBoolRing.injective
    ext a
    simp only [ofBoolRing_toBoolRing, Set.mem_ofPred_eq]
    by_cases ha : a ∈ ofBoolRing S <;> simp [ha]
  right_inv f := by
    classical
    ext a
    dsimp only [ofBoolRing_toBoolRing, Set.mem_ofPred_eq]
    rcases zmod_two_eq_zero_or_one (f a) with h0 | h1
    · simp [h0]
    · simp [h1]
  map_mul' S T := by
    classical
    ext a
    change (if a ∈ ofBoolRing (S * T) then (1 : ZMod 2) else 0) =
      (if a ∈ ofBoolRing S then 1 else 0) * (if a ∈ ofBoolRing T then 1 else 0)
    rw [ofBoolRing_mul]
    by_cases hS : a ∈ ofBoolRing S <;> by_cases hT : a ∈ ofBoolRing T <;>
      simp [hS, hT, Set.mem_inter_iff]
  map_add' S T := by
    classical
    ext a
    change (if a ∈ ofBoolRing (S + T) then (1 : ZMod 2) else 0) =
      (if a ∈ ofBoolRing S then 1 else 0) + (if a ∈ ofBoolRing T then 1 else 0)
    rw [ofBoolRing_add]
    by_cases hS : a ∈ ofBoolRing S <;> by_cases hT : a ∈ ofBoolRing T <;>
      simp only [hS, hT, Set.mem_symmDiff, not_true_eq_false, not_false_eq_true, and_self,
        and_false, false_and, or_self, or_false, false_or, ↓reduceIte] <;>
      decide

@[simp] theorem asBoolRingSetPiZModTwo_apply {α : Type*} (S : AsBoolRing (Set α)) (a : α)
    [Decidable (a ∈ ofBoolRing S)] :
    asBoolRingSetPiZModTwo α S a = if a ∈ ofBoolRing S then 1 else 0 := by
  by_cases ha : a ∈ ofBoolRing S <;> simp [asBoolRingSetPiZModTwo, ha]

theorem asBoolRingSetPiZModTwo_apply_of_mem {α : Type*} (S : AsBoolRing (Set α)) {a : α}
    (ha : a ∈ ofBoolRing S) : asBoolRingSetPiZModTwo α S a = 1 := by
  classical simp [ha]

theorem asBoolRingSetPiZModTwo_apply_of_notMem {α : Type*} (S : AsBoolRing (Set α)) {a : α}
    (ha : a ∉ ofBoolRing S) : asBoolRingSetPiZModTwo α S a = 0 := by
  classical simp [ha]

@[simp, grind =] theorem asBoolRingSetPiZModTwo_symm_apply {α : Type*} (f : α → ZMod 2) :
    (asBoolRingSetPiZModTwo α).symm f = toBoolRing {a : α | f a = 1} := rfl

section StoneDuality

variable {R : Type u} [BooleanRing R]

private lemma mem_or_one_sub_mem_of_isPrime {I : Ideal R} (hI : I.IsPrime) (r : R) :
    r ∈ I ∨ 1 - r ∈ I :=
  hI.mem_or_mem (by
    rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
    exact I.zero_mem)

private lemma exists_primeSpectrum_notMem_of_ne_zero {r : R} (hr : r ≠ 0) :
    ∃ p : PrimeSpectrum R, r ∉ p.asIdeal := by
  have hne_top : Ideal.span ({1 - r} : Set R) ≠ ⊤ := by
    intro htop
    rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
    obtain ⟨u, hu⟩ := htop
    apply hr
    calc r = 1 * r := (one_mul r).symm
      _ = ((1 - r) * u) * r := congrArg (· * r) hu
      _ = u * (r - r * r) := by ring
      _ = 0 := by rw [BooleanRing.mul_self, sub_self, mul_zero]
  obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hne_top
  refine ⟨⟨𝔪, h𝔪_max.isPrime⟩, fun hr_mem ↦ h𝔪_max.ne_top ?_⟩
  rw [Ideal.eq_top_iff_one]
  have h1r : 1 - r ∈ 𝔪 := hle (Ideal.subset_span rfl)
  have hsum := 𝔪.add_mem h1r hr_mem
  rwa [sub_add_cancel] at hsum

private lemma primeSpectrumSupport_mul (r s : R) :
    {p : PrimeSpectrum R | r * s ∉ p.asIdeal} =
      {p : PrimeSpectrum R | r ∉ p.asIdeal} ∩ {p : PrimeSpectrum R | s ∉ p.asIdeal} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun hr ↦ h (p.asIdeal.mul_mem_right s hr),
      fun hs ↦ h (p.asIdeal.mul_mem_left r hs)⟩,
    fun ⟨hr, hs⟩ h ↦ (p.isPrime.mem_or_mem h).elim hr hs⟩

private lemma primeSpectrumSupport_nonempty_iff {r : R} :
    {p : PrimeSpectrum R | r ∉ p.asIdeal}.Nonempty ↔ r ≠ 0 :=
  ⟨fun ⟨p, hp⟩ hr0 ↦ hp (hr0 ▸ p.asIdeal.zero_mem), exists_primeSpectrum_notMem_of_ne_zero⟩

private lemma primeSpectrumSupport_injective :
    Function.Injective (fun r : R ↦ {p : PrimeSpectrum R | r ∉ p.asIdeal}) := by
  intro r s hrs
  by_contra hne
  have hsub_ne : r - s ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨p, hp⟩ := exists_primeSpectrum_notMem_of_ne_zero hsub_ne
  have hiff : r ∉ p.asIdeal ↔ s ∉ p.asIdeal := by
    have := Set.ext_iff.mp hrs p
    simpa only [Set.mem_ofPred_eq] using this
  by_cases hr : r ∈ p.asIdeal
  · have hs : s ∈ p.asIdeal := of_not_not (mt hiff.mpr (not_not.mpr hr))
    exact hp (p.asIdeal.sub_mem hr hs)
  · have hs : s ∉ p.asIdeal := hiff.mp hr
    have hr1 : 1 - r ∈ p.asIdeal := (mem_or_one_sub_mem_of_isPrime p.isPrime r).resolve_left hr
    have hs1 : 1 - s ∈ p.asIdeal := (mem_or_one_sub_mem_of_isPrime p.isPrime s).resolve_left hs
    have hdiff : (1 - s) - (1 - r) ∈ p.asIdeal := p.asIdeal.sub_mem hs1 hr1
    have heq : (1 - s) - (1 - r) = r - s := by ring
    exact hp (heq ▸ hdiff)

/-- Cardinality of the power-set Boolean ring `AsBoolRing (Set α)` over a finite type `α`. -/
theorem card_asBoolRing_set (α : Type*) [Finite α] :
    Nat.card (AsBoolRing (Set α)) = 2 ^ Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_congr (asBoolRingSetPiZModTwo α).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_fun, ZMod.card 2, Nat.card_eq_fintype_card]

private lemma ite_mul_mem_asIdeal (p : PrimeSpectrum R) (x y : R)
    [Decidable (x * y ∈ p.asIdeal)] [Decidable (x ∈ p.asIdeal)] [Decidable (y ∈ p.asIdeal)] :
    (if x * y ∈ p.asIdeal then (0 : ZMod 2) else 1) =
      (if x ∈ p.asIdeal then 0 else 1) * (if y ∈ p.asIdeal then 0 else 1) := by
  by_cases hx : x ∈ p.asIdeal
  · simp [hx, p.asIdeal.mul_mem_right y hx]
  · by_cases hy : y ∈ p.asIdeal
    · simp [hx, hy, p.asIdeal.mul_mem_left x hy]
    · have hxy : x * y ∉ p.asIdeal := fun h ↦ (p.isPrime.mem_or_mem h).elim hx hy
      simp [hx, hy, hxy]

private lemma ite_add_mem_asIdeal (p : PrimeSpectrum R) (x y : R)
    [Decidable (x + y ∈ p.asIdeal)] [Decidable (x ∈ p.asIdeal)] [Decidable (y ∈ p.asIdeal)] :
    (if x + y ∈ p.asIdeal then (0 : ZMod 2) else 1) =
      (if x ∈ p.asIdeal then 0 else 1) + (if y ∈ p.asIdeal then 0 else 1) := by
  by_cases hx : x ∈ p.asIdeal
  · by_cases hy : y ∈ p.asIdeal
    · simp [hx, hy, p.asIdeal.add_mem hx hy]
    · have hxy : x + y ∉ p.asIdeal := fun h ↦ hy (by
        have hm := p.asIdeal.add_mem hx h
        rwa [← add_assoc, BooleanRing.add_self, zero_add] at hm)
      simp [hx, hy, hxy]
  · by_cases hy : y ∈ p.asIdeal
    · have hxy : x + y ∉ p.asIdeal := fun h ↦ hx (by
        have hm := p.asIdeal.add_mem h hy
        rwa [add_assoc, BooleanRing.add_self, add_zero] at hm)
      simp [hx, hy, hxy]
    · have hx' : 1 - x ∈ p.asIdeal :=
        (mem_or_one_sub_mem_of_isPrime p.isPrime x).resolve_left hx
      have hy' : 1 - y ∈ p.asIdeal :=
        (mem_or_one_sub_mem_of_isPrime p.isPrime y).resolve_left hy
      have hxy : x + y ∈ p.asIdeal := by
        have hm := p.asIdeal.add_mem hx' hy'
        have heq : (1 - x) + (1 - y) = x + y := by
          rw [BooleanRing.sub_eq_add, BooleanRing.sub_eq_add]
          calc 1 + x + (1 + y) = (1 + 1) + (x + y) := by ring
            _ = x + y := by rw [BooleanRing.add_self, zero_add]
        rwa [heq] at hm
      simp only [hx, hy, hxy, ↓reduceIte]
      decide

private lemma primeSpectrum_bijective_eval [Finite R] :
    Function.Bijective (fun (r : R) (p : PrimeSpectrum R) ↦
      by classical exact if r ∈ p.asIdeal then (0 : ZMod 2) else 1) := by
  classical
  have hfinSpec : Finite (PrimeSpectrum R) :=
    Finite.of_injective (fun p : PrimeSpectrum R ↦ (p.asIdeal : Set R))
      fun p q hpq ↦ PrimeSpectrum.ext (SetLike.coe_injective hpq)
  let _ : Fintype (PrimeSpectrum R) := @Fintype.ofFinite (PrimeSpectrum R) hfinSpec
  let ev : PrimeSpectrum R → R →+* ZMod 2 := fun p ↦
    { toFun r := if r ∈ p.asIdeal then 0 else 1
      map_one' := ite_eq_right fun h ↦ p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr h)
      map_zero' := ite_eq_left p.asIdeal.zero_mem
      map_mul' x y := ite_mul_mem_asIdeal p x y
      map_add' x y := ite_add_mem_asIdeal p x y }
  have heq_fn : (fun (r : R) (p : PrimeSpectrum R) ↦
      by classical exact if r ∈ p.asIdeal then (0 : ZMod 2) else 1) =
      fun r p ↦ ev p r := by
    ext r p
    change (if r ∈ p.asIdeal then (0 : ZMod 2) else 1) = if r ∈ p.asIdeal then 0 else 1
    congr
  rw [heq_fn]
  refine ⟨fun r s hrs ↦ ?_, fun g ↦ ?_⟩
  · apply primeSpectrumSupport_injective
    ext p
    simp only [Set.mem_ofPred_eq]
    have hp := congrFun hrs p
    change (if r ∈ p.asIdeal then (0 : ZMod 2) else 1) =
      (if s ∈ p.asIdeal then 0 else 1) at hp
    by_cases hr : r ∈ p.asIdeal <;> by_cases hs : s ∈ p.asIdeal
    · simp [hr, hs]
    · simp only [hr, hs, ↓reduceIte] at hp; exact absurd hp (by decide)
    · simp only [hr, hs, ↓reduceIte] at hp; exact absurd hp (by decide)
    · simp [hr, hs]
  · have hsep : ∀ p q : PrimeSpectrum R, p ≠ q → ∃ c : R, ev p c = 1 ∧ ev q c = 0 := by
      intro p q hpq
      have hne_set : (p.asIdeal : Set R) ≠ (q.asIdeal : Set R) :=
        fun h ↦ hpq (PrimeSpectrum.ext (SetLike.coe_injective h))
      obtain ⟨x, hxpq⟩ := Set.symmDiff_nonempty.mpr hne_set
      rcases hxpq with ⟨hxp, hxq⟩ | ⟨hxq, hxp⟩
      · refine ⟨1 - x, ?_, ?_⟩
        · have h1x : 1 - x ∉ p.asIdeal := fun h ↦ p.isPrime.ne_top
            (p.asIdeal.eq_top_iff_one.mpr (by
              have hsum := p.asIdeal.add_mem h hxp
              rwa [sub_add_cancel] at hsum))
          exact ite_eq_right h1x
        · have h1x : 1 - x ∈ q.asIdeal :=
            (mem_or_one_sub_mem_of_isPrime q.isPrime x).resolve_left hxq
          exact ite_eq_left h1x
      · exact ⟨x, ite_eq_right hxp, ite_eq_left hxq⟩
    let atom : PrimeSpectrum R → R := fun p ↦
      ∏ q : {q : PrimeSpectrum R // q ≠ p}, Classical.choose (hsep p q.1 q.2.symm)
    have hatom_self : ∀ p, ev p (atom p) = 1 := fun p ↦ by
      rw [map_prod]
      exact Finset.prod_eq_one fun q _ ↦ (Classical.choose_spec (hsep p q.1 q.2.symm)).1
    have hatom_ne : ∀ {p q}, q ≠ p → ev q (atom p) = 0 := fun {p q} hqp ↦ by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨q, hqp⟩ : {x // x ≠ p}))
        (Classical.choose_spec (hsep p q hqp.symm)).2
    refine ⟨∑ p : PrimeSpectrum R, if g p = 1 then atom p else 0, ?_⟩
    ext q
    dsimp only
    rw [map_sum]
    have hsum : (∑ p : PrimeSpectrum R, ev q (if g p = 1 then atom p else 0)) =
        ev q (if g q = 1 then atom q else 0) := by
      refine Finset.sum_eq_single q (fun p _ hpq ↦ ?_) (fun hq ↦ absurd (Finset.mem_univ q) hq)
      by_cases hgp : g p = 1
      · simp [hgp, hatom_ne hpq.symm]
      · simp [hgp]
    rw [hsum]
    have hgq : g q = 0 ∨ g q = 1 := match g q with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
      | ⟨n + 2, h⟩ => absurd (Nat.lt_of_add_lt_add_right h) (Nat.not_lt_zero n)
    rcases hgq with h0 | h1
    · simp [h0]
    · simp [h1, hatom_self q]

end StoneDuality

/-- Stone isomorphism identifying any finite Boolean ring `R` with the finite product ring
`PrimeSpectrum R → ZMod 2`. -/
noncomputable def booleanRingEquivPiZModTwo (R : Type u) [BooleanRing R] [Finite R] :
    R ≃+* (PrimeSpectrum R → ZMod 2) :=
  RingEquiv.ofBijective
    ({ toFun r p := by classical exact if r ∈ p.asIdeal then 0 else 1
       map_one' := by
         classical
         ext p
         exact ite_eq_right fun h ↦ p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr h)
       map_zero' := by
         classical
         ext p
         exact ite_eq_left p.asIdeal.zero_mem
       map_mul' x y := by
         classical
         ext p
         exact ite_mul_mem_asIdeal p x y
       map_add' x y := by
         classical
         ext p
         exact ite_add_mem_asIdeal p x y } : R →+* (PrimeSpectrum R → ZMod 2))
    (by exact primeSpectrum_bijective_eval)

@[simp] theorem booleanRingEquivPiZModTwo_apply (R : Type u) [BooleanRing R] [Finite R]
    (r : R) (p : PrimeSpectrum R) [Decidable (r ∈ p.asIdeal)] :
    booleanRingEquivPiZModTwo R r p = if r ∈ p.asIdeal then 0 else 1 := by
  by_cases hr : r ∈ p.asIdeal <;> simp [booleanRingEquivPiZModTwo, hr]

/-! ### 5. Boolean Zero-Divisor Graph Embeddings, Equivalence, and Universality -/

section BooleanZeroDivisorEmbeddings

private lemma finite_asBoolRing (α : Type*) [Finite α] : Finite (AsBoolRing α) :=
  Finite.of_equiv α toBoolRing

private lemma toBoolRing_mem_nonZeroZeroDivisors_of_nonempty_ne_univ {A : Type*} {S : Set A}
    (hS_ne : S.Nonempty) (hS_proper : S ≠ Set.univ) :
    toBoolRing S ∈ Ring.nonZeroZeroDivisors (AsBoolRing (Set A)) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  have hSc_ne : Sᶜ.Nonempty := Set.nonempty_compl.mpr hS_proper
  refine ⟨fun h0 ↦ hS_ne.ne_empty (congrArg ofBoolRing h0),
    toBoolRing Sᶜ, fun h0 ↦ hSc_ne.ne_empty (congrArg ofBoolRing h0), ?_⟩
  rw [← toBoolRing_inf]
  change toBoolRing (S ∩ Sᶜ) = 0
  rw [Set.inter_compl_self]
  rfl

/-- Given an intersection representation `φ : Gᶜ ≃g setIntersectionGraph X` consisting of nonempty
proper subsets of `A`, `G` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (AsBoolRing (Set A))`. -/
def embeddingZeroDivisorGraphAsBoolRingSet {V A : Type*} {G : SimpleGraph V}
    {X : Set (Set A)} (φ : Gᶜ ≃g setIntersectionGraph X)
    (hX : ∀ S ∈ X, S.Nonempty ∧ S ≠ Set.univ) :
    G ↪g zeroDivisorGraph (AsBoolRing (Set A)) where
  toFun v := ⟨toBoolRing (φ v).1, (by
    exact toBoolRing_mem_nonZeroZeroDivisors_of_nonempty_ne_univ
      (hX _ (φ v).2).1 (hX _ (φ v).2).2)⟩
  inj' := fun u w huw ↦ by
    have hval := congrArg (Subtype.val : Ring.nonZeroZeroDivisors _ → _) huw
    exact φ.injective (Subtype.ext (toBoolRing.injective hval))
  map_rel_iff' {u w} := by
    rw [zeroDivisorGraph_adj_iff_val_ne]
    change toBoolRing (φ u).1 ≠ toBoolRing (φ w).1 ∧
      toBoolRing (φ u).1 * toBoolRing (φ w).1 = 0 ↔ G.Adj u w
    rw [← toBoolRing_inf, toBoolRing.injective.ne_iff]
    change (φ u).1 ≠ (φ w).1 ∧ toBoolRing ((φ u).1 ∩ (φ w).1) = 0 ↔ G.Adj u w
    have hzero : toBoolRing ((φ u).1 ∩ (φ w).1) = 0 ↔ (φ u).1 ∩ (φ w).1 = ∅ :=
      ⟨fun h ↦ congrArg ofBoolRing h, fun h ↦ by rw [h]; rfl⟩
    have hne_val : (φ u).1 ≠ (φ w).1 ↔ u ≠ w :=
      ⟨fun h huw ↦ h (huw ▸ rfl), fun huw h ↦ φ.injective.ne huw (Subtype.ext h)⟩
    rw [hzero, ← Set.not_nonempty_iff_eq_empty, hne_val]
    by_cases huw : u = w
    · subst huw; simp
    · have hcompl := φ.map_rel_iff (a := u) (b := w)
      rw [setIntersectionGraph_adj, compl_adj, and_iff_right (φ.injective.ne huw),
        and_iff_right huw] at hcompl
      exact ⟨fun ⟨_, hdisj⟩ ↦ of_not_not (mt hcompl.mpr hdisj),
        fun hadj ↦ ⟨huw, fun hinter ↦ (hcompl.mp hinter) hadj⟩⟩

@[simp] theorem coe_embeddingZeroDivisorGraphAsBoolRingSet_apply {V A : Type*}
    {G : SimpleGraph V} {X : Set (Set A)} (φ : Gᶜ ≃g setIntersectionGraph X)
    (hX : ∀ S ∈ X, S.Nonempty ∧ S ≠ Set.univ) (v : V) :
    ((embeddingZeroDivisorGraphAsBoolRingSet φ hX v :
        Ring.nonZeroZeroDivisors (AsBoolRing (Set A))) : AsBoolRing (Set A)) =
      toBoolRing (φ v).1 := rfl

private lemma sumLift_mem_nonZeroZeroDivisors {A : Type*} (S : Set A) :
    toBoolRing (by classical exact if S = ∅ then ({.inr 0} : Set (A ⊕ Fin 2)) else Sum.inl '' S) ∈
      Ring.nonZeroZeroDivisors (AsBoolRing (Set (A ⊕ Fin 2))) := by
  classical
  apply toBoolRing_mem_nonZeroZeroDivisors_of_nonempty_ne_univ
  · by_cases hS : S = ∅
    · rw [ite_eq_left hS]; exact Set.singleton_nonempty _
    · rw [ite_eq_right hS]; exact (Set.nonempty_iff_ne_empty.mpr hS).image _
  · intro hall
    have hmem : (.inr 1 : A ⊕ Fin 2) ∈
        if S = ∅ then ({.inr 0} : Set (A ⊕ Fin 2)) else Sum.inl '' S := hall ▸ Set.mem_univ _
    by_cases hS : S = ∅
    · rw [ite_eq_left hS, Set.mem_singleton_iff] at hmem
      have h10 : (1 : Fin 2) = 0 := Sum.inr.inj hmem
      revert h10; decide
    · rw [ite_eq_right hS] at hmem
      rcases hmem with ⟨_, _, h⟩
      cases h

private lemma sumLift_injective {V A : Type*} {G : SimpleGraph V} {X : Set (Set A)}
    (φ : Gᶜ ≃g setIntersectionGraph X) :
    Function.Injective (fun v : V ↦
      by classical exact if (φ v).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2))
        else Sum.inl '' (φ v).1) := by
  classical
  intro u w huw
  dsimp only at huw
  by_cases hu : (φ u).1 = ∅ <;> by_cases hw : (φ w).1 = ∅
  · exact φ.injective (Subtype.ext (hu.trans hw.symm))
  · rw [ite_eq_left hu, ite_eq_right hw] at huw
    have hmem : (.inr 0 : A ⊕ Fin 2) ∈ Sum.inl '' (φ w).1 := huw ▸ Set.mem_singleton _
    rcases hmem with ⟨_, _, h⟩; cases h
  · rw [ite_eq_right hu, ite_eq_left hw] at huw
    have hmem : (.inr 0 : A ⊕ Fin 2) ∈ Sum.inl '' (φ u).1 := huw.symm ▸ Set.mem_singleton _
    rcases hmem with ⟨_, _, h⟩; cases h
  · rw [ite_eq_right hu, ite_eq_right hw, Set.image_eq_image Sum.inl_injective] at huw
    exact φ.injective (Subtype.ext huw)

private lemma sumLift_disjoint_iff_adj {V A : Type*} {G : SimpleGraph V} {X : Set (Set A)}
    (φ : Gᶜ ≃g setIntersectionGraph X) (u w : V) :
    ((by classical exact if (φ u).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2))
        else Sum.inl '' (φ u).1) ≠
      (by classical exact if (φ w).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2))
        else Sum.inl '' (φ w).1) ∧
      toBoolRing (((by classical exact if (φ u).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2))
          else Sum.inl '' (φ u).1) : Set (A ⊕ Fin 2)) ∩
        ((by classical exact if (φ w).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2))
          else Sum.inl '' (φ w).1) : Set (A ⊕ Fin 2))) = 0) ↔ G.Adj u w := by
  classical
  let ψ : V → Set (A ⊕ Fin 2) := fun v ↦
    if (φ v).1 = ∅ then {.inr 0} else Sum.inl '' (φ v).1
  change (ψ u ≠ ψ w ∧ toBoolRing (ψ u ∩ ψ w) = 0) ↔ G.Adj u w
  have hzero : toBoolRing (ψ u ∩ ψ w) = 0 ↔ ψ u ∩ ψ w = ∅ :=
    ⟨fun h ↦ congrArg ofBoolRing h, fun h ↦ by rw [h]; rfl⟩
  rw [hzero, ← Set.not_nonempty_iff_eq_empty, (sumLift_injective φ).ne_iff]
  by_cases huw : u = w
  · subst huw; simp
  · have hφ_ne : (φ u).1 ≠ (φ w).1 := fun h ↦ φ.injective.ne huw (Subtype.ext h)
    have hinter : (ψ u ∩ ψ w).Nonempty ↔ ((φ u).1 ∩ (φ w).1).Nonempty := by
      by_cases hu : (φ u).1 = ∅
      · have hw : (φ w).1 ≠ ∅ := fun h ↦ hφ_ne (hu.trans h.symm)
        dsimp only [ψ]
        rw [ite_eq_left hu, ite_eq_right hw, hu, Set.empty_inter]
        refine ⟨fun ⟨x, hxu, hxw⟩ ↦ ?_, fun ⟨_, hx⟩ ↦ False.elim hx⟩
        rw [Set.mem_singleton_iff] at hxu
        subst hxu
        rcases hxw with ⟨_, _, h⟩; cases h
      · by_cases hw : (φ w).1 = ∅
        · dsimp only [ψ]
          rw [ite_eq_right hu, ite_eq_left hw, hw, Set.inter_empty]
          refine ⟨fun ⟨x, hxu, hxw⟩ ↦ ?_, fun ⟨_, hx⟩ ↦ False.elim hx⟩
          rw [Set.mem_singleton_iff] at hxw
          subst hxw
          rcases hxu with ⟨_, _, h⟩; cases h
        · dsimp only [ψ]
          rw [ite_eq_right hu, ite_eq_right hw, ← Set.image_inter Sum.inl_injective,
            Set.image_nonempty]
    have hcompl := φ.map_rel_iff (a := u) (b := w)
    rw [setIntersectionGraph_adj, compl_adj, and_iff_right (φ.injective.ne huw),
      and_iff_right huw] at hcompl
    rw [hinter]
    exact ⟨fun ⟨_, hdisj⟩ ↦ of_not_not (mt hcompl.mpr hdisj),
      fun hadj ↦ ⟨huw, fun h ↦ (hcompl.mp h) hadj⟩⟩

/-- Given an arbitrary intersection representation `φ : Gᶜ ≃g setIntersectionGraph X` over `A`,
enlarging the ground set to `A ⊕ Fin 2` embeds `G` as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (AsBoolRing (Set (A ⊕ Fin 2)))`. -/
noncomputable def embeddingZeroDivisorGraphAsBoolRingSetSum {V A : Type*} {G : SimpleGraph V}
    {X : Set (Set A)} (φ : Gᶜ ≃g setIntersectionGraph X) :
    G ↪g zeroDivisorGraph (AsBoolRing (Set (A ⊕ Fin 2))) where
  toFun v := ⟨toBoolRing (by classical exact
      if (φ v).1 = ∅ then ({.inr 0} : Set (A ⊕ Fin 2)) else Sum.inl '' (φ v).1),
    by exact sumLift_mem_nonZeroZeroDivisors (φ v).1⟩
  inj' := fun u w huw ↦ by
    have hval := congrArg (Subtype.val : Ring.nonZeroZeroDivisors _ → _) huw
    exact sumLift_injective φ (toBoolRing.injective hval)
  map_rel_iff' {u w} := by
    rw [zeroDivisorGraph_adj_iff_val_ne]
    change toBoolRing _ ≠ toBoolRing _ ∧ toBoolRing _ * toBoolRing _ = 0 ↔ G.Adj u w
    rw [← toBoolRing_inf, toBoolRing.injective.ne_iff]
    exact sumLift_disjoint_iff_adj φ u w

/-- **Complement-intersection criterion for Boolean zero-divisor graph embeddings**: a graph
`G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into the zero-divisor graph of
some Boolean ring in universe `u` if and only if its complement `Gᶜ` is isomorphic to a set
intersection graph in universe `u`. -/
theorem exists_booleanRing_zeroDivisorGraph_embedding_iff {V : Type u} (G : SimpleGraph V) :
    (∃ (R : Type u) (_ : BooleanRing R), Nonempty (G ↪g zeroDivisorGraph R)) ↔
      ∃ (A : Type u) (X : Set (Set A)), Nonempty (Gᶜ ≃g setIntersectionGraph X) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨R, hR, ⟨f⟩⟩
    let g : V → Set (PrimeSpectrum R) := fun v ↦ {p : PrimeSpectrum R | (f v).1 ∉ p.asIdeal}
    have hg_inj : Function.Injective g :=
      primeSpectrumSupport_injective.comp (Subtype.val_injective.comp f.injective)
    refine ⟨PrimeSpectrum R, Set.range g, ⟨{
      toEquiv := Equiv.ofInjective g hg_inj
      map_rel_iff' := fun {u w} ↦ by
        rw [setIntersectionGraph_adj, (Equiv.ofInjective g hg_inj).injective.ne_iff]
        change u ≠ w ∧ (g u ∩ g w).Nonempty ↔ Gᶜ.Adj u w
        rw [← primeSpectrumSupport_mul, primeSpectrumSupport_nonempty_iff, compl_adj]
        exact ⟨fun ⟨huw, hmul⟩ ↦ ⟨huw, fun hadj ↦ hmul ((zeroDivisorGraph_adj.mp
          (f.map_rel_iff.mpr hadj)).2)⟩, fun ⟨huw, hnot_adj⟩ ↦ ⟨huw, fun hmul ↦ hnot_adj
          (f.map_rel_iff.mp (zeroDivisorGraph_adj.mpr ⟨f.injective.ne huw, hmul⟩))⟩⟩ }⟩⟩
  · rintro ⟨A, X, ⟨φ⟩⟩
    exact ⟨AsBoolRing (Set (A ⊕ Fin 2)), inferInstance,
      ⟨embeddingZeroDivisorGraphAsBoolRingSetSum φ⟩⟩

/-- Restricting an intersection representation of a finite graph over an arbitrary ground type
`A : Type u` to a finite subset of distinguishing and intersection witnesses yields an equivalent
representation over a finite ground type in universe `u`. -/
private lemma exists_finite_ground_of_setIntersectionGraph_iso {V A : Type u} [Finite V]
    {H : SimpleGraph V} {X : Set (Set A)} (φ : H ≃g setIntersectionGraph X) :
    ∃ (A₀ : Type u) (_ : Finite A₀) (X₀ : Set (Set A₀)),
      Nonempty (H ≃g setIntersectionGraph X₀) := by
  classical
  let P₁ := {p : V × V // p.1 ≠ p.2}
  have hP₁ : ∀ p : P₁, ((φ p.1.1).1 ∆ (φ p.1.2).1).Nonempty := fun p ↦
    Set.symmDiff_nonempty.mpr fun h ↦ φ.injective.ne p.2 (Subtype.ext h)
  let c₁ : P₁ → A := fun p ↦ Classical.choose (hP₁ p)
  let P₂ := {p : V × V // ((φ p.1).1 ∩ (φ p.2).1).Nonempty}
  let c₂ : P₂ → A := fun p ↦ Classical.choose p.2
  let A₀ : Set A := Set.range c₁ ∪ Set.range c₂
  have hA₀_fin : Finite A₀ := by
    have : Set.Finite A₀ := (Set.finite_range c₁).union (Set.finite_range c₂)
    exact this.to_subtype
  let θ : V → Set A₀ := fun v ↦ Subtype.val ⁻¹' (φ v).1
  have hθ_inj : Function.Injective θ := by
    intro u w huw
    by_contra hne
    let p : P₁ := ⟨(u, w), hne⟩
    have hc₁ : c₁ p ∈ (φ u).1 ∆ (φ w).1 := Classical.choose_spec (hP₁ p)
    let x₀ : A₀ := ⟨c₁ p, Or.inl ⟨p, rfl⟩⟩
    have hx₀ := Set.ext_iff.mp huw x₀
    change (c₁ p ∈ (φ u).1 ↔ c₁ p ∈ (φ w).1) at hx₀
    rcases hc₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (hx₀.mp h1)
    · exact h2 (hx₀.mpr h1)
  have hθ_inter : ∀ u w, (θ u ∩ θ w).Nonempty ↔ ((φ u).1 ∩ (φ w).1).Nonempty := fun u w ↦ by
    refine ⟨fun ⟨x, hxu, hxw⟩ ↦ ⟨x.1, hxu, hxw⟩, fun h ↦ ?_⟩
    let p : P₂ := ⟨(u, w), h⟩
    have hc₂ : c₂ p ∈ (φ u).1 ∩ (φ w).1 := Classical.choose_spec p.2
    exact ⟨⟨c₂ p, Or.inr ⟨p, rfl⟩⟩, hc₂.1, hc₂.2⟩
  refine ⟨A₀, hA₀_fin, Set.range θ, ⟨{
    toEquiv := Equiv.ofInjective θ hθ_inj
    map_rel_iff' := fun {u w} ↦ by
      rw [setIntersectionGraph_adj, (Equiv.ofInjective θ hθ_inj).injective.ne_iff]
      change u ≠ w ∧ (θ u ∩ θ w).Nonempty ↔ H.Adj u w
      rw [hθ_inter, ← φ.injective.ne_iff (x := u) (y := w), ← setIntersectionGraph_adj,
        φ.map_rel_iff] }⟩⟩

/-- **Finite complement-intersection criterion for Boolean zero-divisor graph embeddings**: a
finite graph `G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into the
zero-divisor graph of some finite Boolean ring in universe `u` if and only if its complement `Gᶜ`
is isomorphic to a set intersection graph in universe `u`. -/
theorem exists_finite_booleanRing_zeroDivisorGraph_embedding_iff {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    (∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
        Nonempty (G ↪g zeroDivisorGraph R)) ↔
      ∃ (A : Type u) (X : Set (Set A)), Nonempty (Gᶜ ≃g setIntersectionGraph X) := by
  refine ⟨fun ⟨R, hR, _, hf⟩ ↦
    (exists_booleanRing_zeroDivisorGraph_embedding_iff G).mp ⟨R, hR, hf⟩, ?_⟩
  rintro ⟨A, X, ⟨φ⟩⟩
  obtain ⟨A₀, hA₀, X₀, ⟨φ₀⟩⟩ := exists_finite_ground_of_setIntersectionGraph_iso φ
  exact ⟨AsBoolRing (Set (A₀ ⊕ Fin 2)), inferInstance, finite_asBoolRing _,
    ⟨embeddingZeroDivisorGraphAsBoolRingSetSum φ₀⟩⟩

/-- **Boolean ring $2^p$ order bound** (nonempty proper subsets): if `Gᶜ` is isomorphic to the
intersection graph of a family `X` of nonempty proper subsets of a finite ground set `A`, then `G`
embeds into the zero-divisor graph of a finite Boolean ring of cardinality `2 ^ Nat.card A`. -/
theorem exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow {V : Type v} {A : Type u}
    [Finite A] {G : SimpleGraph V} {X : Set (Set A)} (φ : Gᶜ ≃g setIntersectionGraph X)
    (hX : ∀ S ∈ X, S.Nonempty ∧ S ≠ Set.univ) :
    ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
      Nat.card R = 2 ^ Nat.card A ∧ Nonempty (G ↪g zeroDivisorGraph R) :=
  ⟨AsBoolRing (Set A), inferInstance, finite_asBoolRing _, card_asBoolRing_set A,
    ⟨embeddingZeroDivisorGraphAsBoolRingSet φ hX⟩⟩

/-- **Boolean ring $2^{p+2}$ order bound** (arbitrary subsets): if `Gᶜ` is isomorphic to the
intersection graph of an arbitrary family `X : Set (Set A)` over a finite ground set `A`, then `G`
embeds into the zero-divisor graph of a finite Boolean ring of cardinality
`2 ^ (Nat.card A + 2)`. -/
theorem exists_booleanRing_zeroDivisorGraph_embedding_card_eq_two_pow_add_two {V : Type v}
    {A : Type u} [Finite A] {G : SimpleGraph V} {X : Set (Set A)}
    (φ : Gᶜ ≃g setIntersectionGraph X) :
    ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
      Nat.card R = 2 ^ (Nat.card A + 2) ∧ Nonempty (G ↪g zeroDivisorGraph R) := by
  refine ⟨AsBoolRing (Set (A ⊕ Fin 2)), inferInstance, finite_asBoolRing _, ?_,
    ⟨embeddingZeroDivisorGraphAsBoolRingSetSum φ⟩⟩
  rw [card_asBoolRing_set, Nat.card_sum, Nat.card_fin]

/-- Universe-polymorphic universality of Boolean zero-divisor graphs: every finite graph
`G : SimpleGraph V` (`V : Type u`) embeds as an induced subgraph into the zero-divisor graph of a
finite Boolean ring `R : Type u`. -/
theorem exists_finite_booleanRing_zeroDivisorGraph_embedding_univ {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
      Nonempty (G ↪g zeroDivisorGraph R) :=
  (exists_finite_booleanRing_zeroDivisorGraph_embedding_iff G).mpr
    ⟨Sym2 V ⊕ V, Set.range (incidentEdgeVertexSet Gᶜ), ⟨isoIntersectionGraph Gᶜ⟩⟩

/-- **Universality of Boolean zero-divisor graphs**: every finite graph `G : SimpleGraph V` embeds
as an induced subgraph into the zero-divisor graph of a finite Boolean ring `R : Type`. -/
theorem exists_finite_booleanRing_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ (R : Type) (_ : BooleanRing R) (_ : Finite R),
      Nonempty (G ↪g zeroDivisorGraph R) := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap e.symm
  have hiso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
        rw [e.symm_apply_apply, e.symm_apply_apply] }
  obtain ⟨R, hR, hfin, ⟨f⟩⟩ := exists_finite_booleanRing_zeroDivisorGraph_embedding_univ G'
  exact ⟨R, hR, hfin, ⟨f.comp hiso.toEmbedding⟩⟩

/-- The class of zero-divisor graphs of finite Boolean rings in universe `u`. -/
def booleanZeroDivisorGraphClass : Set (Σ W : Type u, SimpleGraph W) :=
  {H | ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
    H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩}

/-- Definitional equality for `Papers.arxiv_2207_11741.booleanZeroDivisorGraphClass`. -/
theorem booleanZeroDivisorGraphClass_def :
    booleanZeroDivisorGraphClass.{u} =
      {H | ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
        H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩} := rfl

@[simp, grind =] theorem mem_booleanZeroDivisorGraphClass_iff
    {H : Σ W : Type u, SimpleGraph W} :
    H ∈ booleanZeroDivisorGraphClass.{u} ↔
      ∃ (R : Type u) (_ : BooleanRing R) (_ : Finite R),
        H = ⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩ := Iff.rfl

/-- The class `Papers.arxiv_2207_11741.booleanZeroDivisorGraphClass` of zero-divisor graphs of
finite Boolean rings is universal. -/
theorem isUniversalGraphClass_booleanZeroDivisorGraphs :
    IsUniversalGraphClass booleanZeroDivisorGraphClass.{u} := by
  intro V _ G
  obtain ⟨R, hR, hfin, ⟨f⟩⟩ := exists_finite_booleanRing_zeroDivisorGraph_embedding_univ G
  exact ⟨⟨Ring.nonZeroZeroDivisors R, zeroDivisorGraph R⟩, ⟨R, hR, hfin, rfl⟩, ⟨f⟩⟩

/-- **Product-of-`ℤ₂` zero-divisor graph universality**: for every finite graph `G`, there exists
`k : ℕ` with `0 < k` such that `G` embeds as an induced subgraph into
`SimpleGraph.zeroDivisorGraph (Fin k → ZMod 2)`. -/
theorem exists_pos_pi_zmod_two_zeroDivisorGraph_embedding {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    ∃ k : ℕ, 0 < k ∧ Nonempty (G ↪g zeroDivisorGraph (Fin k → ZMod 2)) := by
  let eV : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let G' : SimpleGraph (Fin (Nat.card V)) := G.comap eV.symm
  have hiso : G ≃g G' :=
    { toEquiv := eV
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (eV.symm (eV x)) (eV.symm (eV y)) ↔ G.Adj x y
        rw [eV.symm_apply_apply, eV.symm_apply_apply] }
  let A := (Sym2 (Fin (Nat.card V)) ⊕ Fin (Nat.card V)) ⊕ Fin 2
  let fBool : G' ↪g zeroDivisorGraph (AsBoolRing (Set A)) :=
    embeddingZeroDivisorGraphAsBoolRingSetSum (isoIntersectionGraph G'ᶜ)
  let k := Nat.card A
  have hk_pos : 0 < k := by
    have : Nonempty A := ⟨.inr 0⟩
    exact Nat.card_pos
  let eA : A ≃ Fin k := Finite.equivFin A
  let eRing : AsBoolRing (Set A) ≃+* (Fin k → ZMod 2) :=
    (asBoolRingSetPiZModTwo A).trans (RingEquiv.piCongrLeft' (fun _ ↦ ZMod 2) eA)
  exact ⟨k, hk_pos, ⟨eRing.zeroDivisorGraphIso.toEmbedding.comp (fBool.comp hiso.toEmbedding)⟩⟩

end BooleanZeroDivisorEmbeddings

/-! ### 6. Concrete Non-Vacuity Witnesses on `cycleGraph 4` -/

section NonVacuity

private lemma cycleFourVec_mem_nonZeroZeroDivisors (i : Fin 4) :
    (match i with
      | 0 => (![1, 0, 0, 0] : Fin 4 → ZMod 2)
      | 1 => ![0, 0, 1, 0]
      | 2 => ![1, 1, 0, 0]
      | 3 => ![0, 0, 1, 1]) ∈ Ring.nonZeroZeroDivisors (Fin 4 → ZMod 2) := by
  rw [Ring.mem_nonZeroZeroDivisors_iff]
  fin_cases i
  · refine ⟨fun h ↦ by have := congrFun h 0; revert this; decide,
      ![0, 0, 1, 0], fun h ↦ by have := congrFun h 2; revert this; decide, ?_⟩
    ext j; fin_cases j <;> decide
  · refine ⟨fun h ↦ by have := congrFun h 2; revert this; decide,
      ![1, 0, 0, 0], fun h ↦ by have := congrFun h 0; revert this; decide, ?_⟩
    ext j; fin_cases j <;> decide
  · refine ⟨fun h ↦ by have := congrFun h 0; revert this; decide,
      ![0, 0, 1, 0], fun h ↦ by have := congrFun h 2; revert this; decide, ?_⟩
    ext j; fin_cases j <;> decide
  · refine ⟨fun h ↦ by have := congrFun h 2; revert this; decide,
      ![1, 0, 0, 0], fun h ↦ by have := congrFun h 0; revert this; decide, ?_⟩
    ext j; fin_cases j <;> decide

/-- Explicit induced-subgraph embedding of the `4`-cycle `SimpleGraph.cycleGraph 4` into
`SimpleGraph.zeroDivisorGraph (Fin 4 → ZMod 2)`, realizing the `p = m + a + b = 4` complement
intersection bound (`2^4 = 16`). -/
def cycleGraphFourZeroDivisorEmbedding :
    cycleGraph 4 ↪g zeroDivisorGraph (Fin 4 → ZMod 2) where
  toFun i := ⟨match i with
      | 0 => ![1, 0, 0, 0]
      | 1 => ![0, 0, 1, 0]
      | 2 => ![1, 1, 0, 0]
      | 3 => ![0, 0, 1, 1], by exact cycleFourVec_mem_nonZeroZeroDivisors i⟩
  inj' i j hij := by
    have h := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | (exfalso; revert h; decide)
  map_rel_iff' {i j} := by
    rw [zeroDivisorGraph_adj_iff_val_ne]
    fin_cases i <;> fin_cases j
    all_goals
      refine ⟨fun ⟨hne, hmul⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · first
        | decide
        | exfalso; exact hne rfl
        | (exfalso; have h0 := congrFun hmul 0; have h2 := congrFun hmul 2;
            revert h0 h2; decide)
      · first
        | (exfalso; revert hadj; decide)
        | refine ⟨by decide, ?_⟩; ext k; fin_cases k <;> decide

/-- Intended-domain non-vacuity witness: `SimpleGraph.cycleGraph 4` embeds as an induced subgraph
into `SimpleGraph.zeroDivisorGraph (Fin 4 → ZMod 2)` (with `0 < 4`). -/
theorem exists_pos_pi_zmod_two_zeroDivisorGraph_embedding_cycleGraph_four :
    0 < 4 ∧ Nonempty (cycleGraph 4 ↪g zeroDivisorGraph (Fin 4 → ZMod 2)) :=
  ⟨by decide, ⟨cycleGraphFourZeroDivisorEmbedding⟩⟩

/-- Positive benchmark for `Papers.arxiv_2207_11741.IsSubgraphFree`: `cycleGraph 4` is
`K₃`-free. -/
theorem isSubgraphFree_cycleGraph_four_completeGraph_three :
    IsSubgraphFree (cycleGraph 4) (completeGraph (Fin 3)) := by
  rw [isSubgraphFree_iff]
  intro f _
  have h01 : (cycleGraph 4).Adj (f 0) (f 1) := f.map_rel (by decide)
  have h12 : (cycleGraph 4).Adj (f 1) (f 2) := f.map_rel (by decide)
  have h02 : (cycleGraph 4).Adj (f 0) (f 2) := f.map_rel (by decide)
  revert h01 h12 h02
  generalize f 0 = a, f 1 = b, f 2 = c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- Negative benchmark for `Papers.arxiv_2207_11741.IsSubgraphFree`: `cycleGraph 4` is not
`K₂`-free. -/
theorem not_isSubgraphFree_cycleGraph_four_completeGraph_two :
    ¬ IsSubgraphFree (cycleGraph 4) (completeGraph (Fin 2)) := by
  rw [isSubgraphFree_iff, not_forall]
  refine ⟨{
    toFun := fun i ↦ ⟨i.val, by omega⟩
    map_rel' := fun {i j} hij ↦ by fin_cases i <;> fin_cases j <;> revert hij <;> decide }, ?_⟩
  rw [not_not]
  intro i j hij
  exact Fin.ext (Fin.mk.inj hij)

end NonVacuity

end Papers.arxiv_2207_11741
