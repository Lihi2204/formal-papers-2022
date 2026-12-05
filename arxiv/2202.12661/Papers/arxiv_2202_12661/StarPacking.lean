module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Seyed Fakhari, "Lower bounds for the
   depth of second power of edge ideals", arXiv:2202.12661v1, https://arxiv.org/abs/2202.12661.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Packing
public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card

/-!
# Star Packings, Whiskered Triangles, and Neighborhood-Deletion Bounds

This module formalizes in Lean with standard axioms the graph-theoretic foundations on star
packings, whiskered triangles, neighborhood-deletion inequalities, and benchmark sharpness graphs
for S. A. Seyed Fakhari, *"Lower bounds for the depth of second power of edge ideals"*
(`arXiv:2202.12661v1`), using the canonical `PaperLib` carriers `SimpleGraph.corona`
(`PaperLib.Combinatorics.FailedZeroForcing.Products`), `SimpleGraph.fullStarSubgraph`
(`PaperLib.Combinatorics.SimpleGraph.KonigRay`), `SimpleGraph.IsTwoPacking`, and
`SimpleGraph.packingNumber` (`PaperLib.Combinatorics.Domination.Packing`).

## Main declarations

* **Whiskered triangle and benchmark graphs**:
  * `Papers.arxiv_2202_12661.whiskeredTriangle`: the whiskered triangle $W(K_3)$, defined as the
    unit-leaf corona `(⊤ : SimpleGraph (Fin 3)).corona (⊥ : SimpleGraph Unit)` on
    `Fin 3 ⊕ (Fin 3 × Unit)`.
  * `Papers.arxiv_2202_12661.whiskeredTriangleMinusLeaf`: the five-vertex graph obtained from
    $W(K_3)$ by deleting one pendant leaf, together with
    `isInducedSubgraphFree_whiskeredTriangle_whiskeredTriangleMinusLeaf` and
    `not_cliqueFree_three_whiskeredTriangleMinusLeaf`.
  * `Papers.arxiv_2202_12661.isInducedSubgraphFree_top_fin_three_iff_cliqueFree_three`,
    `Papers.arxiv_2202_12661.isInducedSubgraphFree_whiskeredTriangle_of_cliqueFree_three`,
    `Papers.arxiv_2202_12661.cliqueFree_three_pathGraph_four`, and
    `Papers.arxiv_2202_12661.isInducedSubgraphFree_whiskeredTriangle_pathGraph_four`.
* **Stars, star packings, and star packing number $\alpha_2(G)$**:
  * `Papers.arxiv_2202_12661.IsStarPacking`: family of pairwise vertex-disjoint full star
    subgraphs `G.fullStarSubgraph x`, bridged with `SimpleGraph.IsTwoPacking` via
    `injOn_fullStarSubgraph_of_isTwoPacking`, `isStarPacking_image_fullStarSubgraph_iff`,
    `ncard_image_fullStarSubgraph_of_isTwoPacking`, and `exists_isTwoPacking_of_isStarPacking`.
  * `Papers.arxiv_2202_12661.packingNumber_eq_sSup_isStarPacking`: identifies
    `SimpleGraph.packingNumber G` with the supremum of cardinalities of star packings of `G`,
    plus `exists_isStarPacking_ncard_eq_packingNumber` and `le_packingNumber_of_isStarPacking`.
* **Neighborhood-deletion inequalities and isolated-vertex reduction**:
  * `Papers.arxiv_2202_12661.isTwoPacking_induce_compl`,
    `Papers.arxiv_2202_12661.packingNumber_le_induce_compl_add_ncard`.
  * `Papers.arxiv_2202_12661.packingNumber_le_induce_compl_add_one`,
    `Papers.arxiv_2202_12661.packingNumber_le_induce_compl_add_two`,
    `Papers.arxiv_2202_12661.packingNumber_le_induce_compl_add_three`, and their signed
    integer companions.
  * `Papers.arxiv_2202_12661.packingNumber_eq_induce_compl_singleton_add_one_of_isolated`.
* **Triangle neighborhood deletion in $W(K_3)$-free graphs and benchmark evaluations**:
  * `Papers.arxiv_2202_12661.packingNumber_sub_two_le_induce_compl_triangle_neighbors` and
    `Papers.arxiv_2202_12661.packingNumber_le_induce_compl_triangle_neighbors_add_two`.
  * `Papers.arxiv_2202_12661.packingNumber_whiskeredTriangle`,
    `Papers.arxiv_2202_12661.packingNumber_whiskeredTriangleMinusLeaf`, and
    `Papers.arxiv_2202_12661.packingNumber_pathGraph_four`.

## Source correspondence

* `main.tex`, Section 2 (, lines 111–116):
  induced-subgraph freeness, $K_3$-freeness, whiskered triangle $W(K_3)$ (`whiskeredTriangle`),
  star subgraphs $\mathrm{St}(x)$ (`SimpleGraph.fullStarSubgraph`), star packings
  (`IsStarPacking`, `SimpleGraph.IsTwoPacking`), and star packing number $\alpha_2(G)$
  (`SimpleGraph.packingNumber` via `packingNumber_eq_sSup_isStarPacking`).
* `main.tex`, cited neighborhood-deletion bound
  `\cite[Lemma 3.1]{s10}` used in Equations and and Lemma 3.5
  (, lines 198–203, 222–227, 248, 300–301):
  `packingNumber_le_induce_compl_add_ncard`, `packingNumber_le_induce_compl_add_one`,
  `packingNumber_le_induce_compl_add_two`, and `packingNumber_le_induce_compl_add_three`.
* `main.tex`, Lemma 3.1 (, lines 144–152):
  `ncard_inter_triangle_neighbors_le_two`,
  `packingNumber_le_induce_compl_triangle_neighbors_add_two`, and
  `packingNumber_sub_two_le_induce_compl_triangle_neighbors`.
* `main.tex`, Examples 3.7 (, lines 384–390):
  `whiskeredTriangleMinusLeaf`, `packingNumber_whiskeredTriangle`,
  `packingNumber_whiskeredTriangleMinusLeaf`, and `packingNumber_pathGraph_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_12661

/-! ### 1. Whiskered Triangle and Benchmark Graphs -/

/-- The whiskered triangle $W(K_3)$ on `Fin 3 ⊕ (Fin 3 × Unit)`, obtained from the complete graph
$K_3$ on `Fin 3` via `SimpleGraph.corona (⊥ : SimpleGraph Unit)`, attaching a pendant leaf
`.inr (i, ())` to each base vertex `.inl i`. -/
abbrev whiskeredTriangle : SimpleGraph (Fin 3 ⊕ (Fin 3 × Unit)) :=
  (⊤ : SimpleGraph (Fin 3)).corona (⊥ : SimpleGraph Unit)

private theorem isIndContained_top_fin_three_whiskeredTriangle :
    SimpleGraph.IsIndContained (⊤ : SimpleGraph (Fin 3)) whiskeredTriangle :=
  ⟨{ toFun := Sum.inl
     inj' := Sum.inl_injective
     map_rel_iff' := Iff.rfl }⟩

/-- The five-vertex graph obtained from `whiskeredTriangle` by deleting the pendant leaf
`Sum.inr (2, ())`. -/
def whiskeredTriangleMinusLeaf :
    SimpleGraph ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  whiskeredTriangle.induce ({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ

/-- Definitional expansion of `whiskeredTriangleMinusLeaf`. -/
theorem whiskeredTriangleMinusLeaf_def :
    whiskeredTriangleMinusLeaf =
      whiskeredTriangle.induce ({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  rfl

/-- Two vertices of `whiskeredTriangleMinusLeaf` are adjacent if and only if their underlying
vertices are adjacent in `whiskeredTriangle`. -/
@[simp, grind =]
theorem whiskeredTriangleMinusLeaf_adj
    (u v : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ) :
    whiskeredTriangleMinusLeaf.Adj u v ↔ whiskeredTriangle.Adj u.1 v.1 :=
  Iff.rfl

/-- Deleting one leaf from $W(K_3)$ yields a $W(K_3)$-free graph, since a six-vertex graph cannot
embed injectively into a five-vertex graph. -/
theorem isInducedSubgraphFree_whiskeredTriangle_whiskeredTriangleMinusLeaf :
    whiskeredTriangleMinusLeaf.IsInducedSubgraphFree whiskeredTriangle := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hle := Nat.card_le_card_of_injective f f.injective
  have h5 :
      Nat.card ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ = 5 := by
    rw [Nat.card_coe_set_eq]
    have h := Set.ncard_add_ncard_compl
      ({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))
    rw [Set.ncard_singleton, show Nat.card (Fin 3 ⊕ (Fin 3 × Unit)) = 6 by simp] at h
    omega
  rw [show Nat.card (Fin 3 ⊕ (Fin 3 × Unit)) = 6 by simp, h5] at hle
  omega

/-- A graph `G` has no induced copy of $K_3$ if and only if `G` is triangle-free
(`G.CliqueFree 3`). -/
theorem isInducedSubgraphFree_top_fin_three_iff_cliqueFree_three {V : Type*}
    (G : SimpleGraph V) :
    G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) ↔ G.CliqueFree 3 := by
  rw [SimpleGraph.isInducedSubgraphFree_iff]
  refine ⟨fun h ↦ by_contra fun hnot ↦ h.false (G.topEmbeddingOfNotCliqueFree hnot),
    fun h ↦ ⟨fun f ↦ f.isContained.not_cliqueFree h⟩⟩

/-- Every triangle-free graph is induced-$W(K_3)$-free, since $K_3$ is an induced subgraph of
$W(K_3)$. -/
theorem isInducedSubgraphFree_whiskeredTriangle_of_cliqueFree_three {V : Type*}
    {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    G.IsInducedSubgraphFree whiskeredTriangle :=
  ((isInducedSubgraphFree_top_fin_three_iff_cliqueFree_three G).mpr hG).mono_right
    isIndContained_top_fin_three_whiskeredTriangle

/-- `whiskeredTriangleMinusLeaf` still contains the base triangle, hence separates
$W(K_3)$-free graphs from triangle-free graphs. -/
theorem not_cliqueFree_three_whiskeredTriangleMinusLeaf :
    ¬ whiskeredTriangleMinusLeaf.CliqueFree 3 := by
  rw [← isInducedSubgraphFree_top_fin_three_iff_cliqueFree_three,
    SimpleGraph.isInducedSubgraphFree_iff, not_isEmpty_iff]
  refine ⟨{ toFun := fun i ↦ ⟨Sum.inl i, by simp⟩
            inj' := fun _ _ h ↦ Sum.inl_injective (Subtype.ext_iff.mp h)
            map_rel_iff' := Iff.rfl }⟩

/-- The four-vertex path graph $P_4$ (`SimpleGraph.pathGraph 4`) is triangle-free. -/
theorem cliqueFree_three_pathGraph_four : (SimpleGraph.pathGraph 4).CliqueFree 3 :=
  SimpleGraph.cliqueFree_hasse_three

/-- The four-vertex path graph $P_4$ is induced-$W(K_3)$-free. -/
theorem isInducedSubgraphFree_whiskeredTriangle_pathGraph_four :
    (SimpleGraph.pathGraph 4).IsInducedSubgraphFree whiskeredTriangle :=
  isInducedSubgraphFree_whiskeredTriangle_of_cliqueFree_three cliqueFree_three_pathGraph_four

/-! ### 2. Star Packings and Equivalence with `SimpleGraph.packingNumber` -/

/-- A family `𝒳` of subgraphs of `G` is a star packing if every member of `𝒳` is a full star
subgraph `G.fullStarSubgraph x` and distinct members of `𝒳` have pairwise disjoint vertex sets. -/
def IsStarPacking {V : Type*} (G : SimpleGraph V) (𝒳 : Set G.Subgraph) : Prop :=
  (∀ H ∈ 𝒳, ∃ x : V, H = G.fullStarSubgraph x) ∧
    𝒳.Pairwise fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts

/-- Definitional expansion of `IsStarPacking`. -/
theorem isStarPacking_def {V : Type*} (G : SimpleGraph V) (𝒳 : Set G.Subgraph) :
    IsStarPacking G 𝒳 ↔
      (∀ H ∈ 𝒳, ∃ x : V, H = G.fullStarSubgraph x) ∧
        𝒳.Pairwise fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts :=
  Iff.rfl

/-- The empty family of subgraphs is a star packing. -/
@[simp]
theorem isStarPacking_empty {V : Type*} (G : SimpleGraph V) :
    IsStarPacking G ∅ :=
  ⟨fun _ h ↦ False.elim h, Set.pairwise_empty _⟩

/-- Every singleton star `{G.fullStarSubgraph x}` is a star packing. -/
@[simp]
theorem isStarPacking_singleton_fullStarSubgraph {V : Type*} (G : SimpleGraph V) (x : V) :
    IsStarPacking G {G.fullStarSubgraph x} :=
  ⟨fun _ h ↦ ⟨x, h⟩, Set.pairwise_singleton _ _⟩

/-- Subsets of star packings remain star packings. -/
theorem IsStarPacking.subset {V : Type*} {G : SimpleGraph V} {𝒳₁ 𝒳₂ : Set G.Subgraph}
    (h : IsStarPacking G 𝒳₂) (hsub : 𝒳₁ ⊆ 𝒳₂) :
    IsStarPacking G 𝒳₁ :=
  ⟨fun H hH ↦ h.1 H (hsub hH), h.2.mono hsub⟩

private lemma fullStarSubgraph_verts_eq_closedNeighborSet {V : Type*} (G : SimpleGraph V) (x : V) :
    (G.fullStarSubgraph x).verts = G.closedNeighborSet x :=
  rfl

private lemma isTwoPacking_eq_of_mem_closedNeighborSet {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.IsTwoPacking S) {x y z : V} (hx : x ∈ S) (hy : y ∈ S)
    (hzx : z ∈ G.closedNeighborSet x) (hzy : z ∈ G.closedNeighborSet y) :
    x = y := by
  by_contra hxy
  exact Set.disjoint_left.mp (hS hx hy hxy) hzx hzy

/-- Mapping centers to their full star subgraphs is injective on any `2`-packing, since each
center belongs to its own closed neighborhood. -/
theorem injOn_fullStarSubgraph_of_isTwoPacking {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsTwoPacking S) :
    Set.InjOn G.fullStarSubgraph S := by
  intro x hx y hy hxy
  have hverts : G.closedNeighborSet x = G.closedNeighborSet y :=
    congrArg SimpleGraph.Subgraph.verts hxy
  exact isTwoPacking_eq_of_mem_closedNeighborSet hS hx hy
    (G.self_mem_closedNeighborSet x) (hverts ▸ G.self_mem_closedNeighborSet x)

/-- The image under `G.fullStarSubgraph` of any `2`-packing is a star packing of `G`. -/
theorem isStarPacking_image_fullStarSubgraph {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsTwoPacking S) :
    IsStarPacking G (G.fullStarSubgraph '' S) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    have hxy : x ≠ y := fun h ↦ hne (congrArg G.fullStarSubgraph h)
    exact hS hx hy hxy

/-- On a vertex set `S`, the stars `G.fullStarSubgraph '' S` form a star packing with injective
center assignment `Set.InjOn G.fullStarSubgraph S` if and only if `S` is a `2`-packing.

The `Set.InjOn` condition rules out isolated-edge collisions such as $G = K_2$ with $S = V(K_2)$,
where both endpoints define the same full star subgraph so the image is a singleton even though the
two closed neighborhoods coincide. -/
theorem isStarPacking_image_fullStarSubgraph_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsStarPacking G (G.fullStarSubgraph '' S) ∧ Set.InjOn G.fullStarSubgraph S ↔
      G.IsTwoPacking S := by
  refine ⟨fun ⟨hP, hinj⟩ x hx y hy hxy ↦ ?_,
    fun hS ↦ ⟨isStarPacking_image_fullStarSubgraph hS,
      injOn_fullStarSubgraph_of_isTwoPacking hS⟩⟩
  have hne : G.fullStarSubgraph x ≠ G.fullStarSubgraph y := fun h ↦ hxy (hinj hx hy h)
  exact hP.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne

/-- On $K_2$, the two endpoints generate identical full star subgraphs, witnessing that
`G.fullStarSubgraph` need not be globally injective outside a `2`-packing. -/
theorem fullStarSubgraph_top_fin_two_zero_eq_one :
    (⊤ : SimpleGraph (Fin 2)).fullStarSubgraph 0 =
      (⊤ : SimpleGraph (Fin 2)).fullStarSubgraph 1 := by
  ext u v
  · fin_cases u <;> simp
  · fin_cases u <;> fin_cases v <;> simp

/-- For a `2`-packing `S`, the star family `G.fullStarSubgraph '' S` has the same `ncard` as `S`.
-/
theorem ncard_image_fullStarSubgraph_of_isTwoPacking {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.IsTwoPacking S) :
    (G.fullStarSubgraph '' S).ncard = S.ncard :=
  (injOn_fullStarSubgraph_of_isTwoPacking hS).ncard_image

/-- Every star packing `𝒳` of `G` arises as the image `G.fullStarSubgraph '' S` of a `2`-packing
`S` of equal cardinality. -/
theorem exists_isTwoPacking_of_isStarPacking {V : Type*} {G : SimpleGraph V}
    {𝒳 : Set G.Subgraph} (h𝒳 : IsStarPacking G 𝒳) :
    ∃ S : Set V, G.IsTwoPacking S ∧ G.fullStarSubgraph '' S = 𝒳 ∧ S.ncard = 𝒳.ncard := by
  let c : ↥𝒳 → V := fun H ↦ (h𝒳.1 H.1 H.2).choose
  have hc : ∀ H : ↥𝒳, G.fullStarSubgraph (c H) = H.1 :=
    fun H ↦ (h𝒳.1 H.1 H.2).choose_spec.symm
  let S : Set V := Set.range c
  have himg : G.fullStarSubgraph '' S = 𝒳 := by
    ext K
    constructor
    · rintro ⟨_, ⟨H, rfl⟩, rfl⟩
      rw [hc H]
      exact H.2
    · intro hK
      exact ⟨c ⟨K, hK⟩, ⟨⟨K, hK⟩, rfl⟩, hc ⟨K, hK⟩⟩
  have hS : G.IsTwoPacking S := by
    rintro _ ⟨H₁, rfl⟩ _ ⟨H₂, rfl⟩ hne
    have hH : H₁.1 ≠ H₂.1 := fun h ↦ hne (congrArg c (Subtype.ext h))
    have hdisj := h𝒳.2 H₁.2 H₂.2 hH
    rw [← hc H₁, ← hc H₂] at hdisj
    exact hdisj
  refine ⟨S, hS, himg, ?_⟩
  rw [← himg, ncard_image_fullStarSubgraph_of_isTwoPacking hS]

/-- On any finite graph `G`, `SimpleGraph.packingNumber G` coincides with the paper's star packing
number $\alpha_2(G)$, the supremum of cardinalities `𝒳.ncard` over all star packings `𝒳` of `G`.
-/
theorem packingNumber_eq_sSup_isStarPacking {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.packingNumber =
      sSup {n : ℕ | ∃ 𝒳 : Set G.Subgraph, IsStarPacking G 𝒳 ∧ 𝒳.ncard = n} := by
  rw [G.packingNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨P, hP, rfl⟩
    refine ⟨G.fullStarSubgraph '' (P : Set V), isStarPacking_image_fullStarSubgraph hP, ?_⟩
    rw [ncard_image_fullStarSubgraph_of_isTwoPacking hP, Set.ncard_coe_finset]
  · rintro ⟨𝒳, h𝒳, rfl⟩
    obtain ⟨S, hS, -, hcard⟩ := exists_isTwoPacking_of_isStarPacking h𝒳
    classical
    refine ⟨S.toFinite.toFinset, by simpa using hS, ?_⟩
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard]

/-- Every star packing in a finite graph has cardinality at most `G.packingNumber`. -/
theorem le_packingNumber_of_isStarPacking {V : Type*} [Fintype V] {G : SimpleGraph V}
    {𝒳 : Set G.Subgraph} (h𝒳 : IsStarPacking G 𝒳) :
    𝒳.ncard ≤ G.packingNumber := by
  obtain ⟨S, hS, -, hcard⟩ := exists_isTwoPacking_of_isStarPacking h𝒳
  classical
  have hP := G.le_packingNumber_of_isTwoPacking (P := S.toFinite.toFinset) (by simpa using hS)
  rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard] at hP

/-- Every finite graph admits a star packing attaining `G.packingNumber`. -/
theorem exists_isStarPacking_ncard_eq_packingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ 𝒳 : Set G.Subgraph, IsStarPacking G 𝒳 ∧ 𝒳.ncard = G.packingNumber := by
  obtain ⟨P, hP, hcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  refine ⟨G.fullStarSubgraph '' (P : Set V), isStarPacking_image_fullStarSubgraph hP, ?_⟩
  rw [ncard_image_fullStarSubgraph_of_isTwoPacking hP, Set.ncard_coe_finset, hcard]

/-! ### 3. Induced Subgraph Restriction and Neighborhood-Deletion Inequalities -/

/-- Restricting a `2`-packing `S` of `G` to the complement `Bᶜ` of any vertex set `B` produces a
`2`-packing of the induced subgraph `G.induce Bᶜ`. -/
theorem isTwoPacking_induce_compl {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : G.IsTwoPacking S) (B : Set V) :
    (G.induce Bᶜ).IsTwoPacking {u : ↥Bᶜ | u.1 ∈ S} := by
  intro u hu v hv huv
  refine Set.disjoint_left.mpr fun w hwu hwv ↦ ?_
  have hwu' : w.1 ∈ G.closedNeighborSet u.1 := by
    rcases (SimpleGraph.mem_closedNeighborSet (G.induce Bᶜ) u w).mp hwu with hwu_eq | hadj
    · rw [hwu_eq]; exact G.self_mem_closedNeighborSet u.1
    · exact (G.mem_closedNeighborSet u.1 w.1).mpr (Or.inr hadj)
  have hwv' : w.1 ∈ G.closedNeighborSet v.1 := by
    rcases (SimpleGraph.mem_closedNeighborSet (G.induce Bᶜ) v w).mp hwv with hwv_eq | hadj
    · rw [hwv_eq]; exact G.self_mem_closedNeighborSet v.1
    · exact (G.mem_closedNeighborSet v.1 w.1).mpr (Or.inr hadj)
  exact huv (Subtype.ext (isTwoPacking_eq_of_mem_closedNeighborSet hS hu hv hwu' hwv'))

/-- The restriction `{u : ↥Bᶜ | u.1 ∈ S}` has cardinality `(S \ B).ncard`. -/
theorem ncard_induce_compl_preimage {V : Type*} (S B : Set V) :
    ({u : ↥Bᶜ | u.1 ∈ S} : Set ↥Bᶜ).ncard = (S \ B).ncard := by
  rw [Set.ncard_subtype]
  rfl

private lemma subsingleton_inter_closedNeighborSet_of_isTwoPacking {V : Type*} {G : SimpleGraph V}
    {S : Set V} (hS : G.IsTwoPacking S) (v : V) :
    (S ∩ G.closedNeighborSet v).Subsingleton := by
  rintro z₁ ⟨hz₁S, hz₁v⟩ z₂ ⟨hz₂S, hz₂v⟩
  have hv₁ : v ∈ G.closedNeighborSet z₁ := by
    rcases (G.mem_closedNeighborSet v z₁).mp hz₁v with rfl | hadj
    · exact G.self_mem_closedNeighborSet z₁
    · exact (G.mem_closedNeighborSet z₁ v).mpr (Or.inr hadj.symm)
  have hv₂ : v ∈ G.closedNeighborSet z₂ := by
    rcases (G.mem_closedNeighborSet v z₂).mp hz₂v with rfl | hadj
    · exact G.self_mem_closedNeighborSet z₂
    · exact (G.mem_closedNeighborSet z₂ v).mpr (Or.inr hadj.symm)
  exact isTwoPacking_eq_of_mem_closedNeighborSet hS hz₁S hz₂S hv₁ hv₂

/-- If every `2`-packing of `G` meets `B` in at most `k` vertices, then deleting `B` decreases
`G.packingNumber` by at most `k`. -/
theorem packingNumber_le_induce_compl_add_of_inter_ncard_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} {B : Set V} [Fintype ↥Bᶜ] {k : ℕ}
    (hk : ∀ S : Set V, G.IsTwoPacking S → (S ∩ B).ncard ≤ k) :
    G.packingNumber ≤ (G.induce Bᶜ).packingNumber + k := by
  classical
  obtain ⟨P, hP, hPcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  let S : Set V := (P : Set V)
  have hScard : S.ncard = G.packingNumber := by
    rw [← hPcard, Set.ncard_coe_finset]
  let Pout : Finset ↥Bᶜ := Finset.univ.filter fun u : ↥Bᶜ ↦ u.1 ∈ S
  have hPout_coe : (Pout : Set ↥Bᶜ) = {u : ↥Bᶜ | u.1 ∈ S} := by
    ext u; simp [Pout]
  have hPout_pack : (G.induce Bᶜ).IsTwoPacking (Pout : Set ↥Bᶜ) := by
    rw [hPout_coe]
    exact isTwoPacking_induce_compl hP B
  have hind : (S \ B).ncard ≤ (G.induce Bᶜ).packingNumber := by
    rw [← ncard_induce_compl_preimage S B, ← hPout_coe, Set.ncard_coe_finset]
    exact (G.induce Bᶜ).le_packingNumber_of_isTwoPacking hPout_pack
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard S B
  have hinter := hk S hP
  omega

/-- General neighborhood-deletion inequality (`\cite[Lemma 3.1]{s10}`): if
`B ⊆ G.setClosedNeighborSet D`, then deleting `B` decreases `G.packingNumber` by at most
`D.ncard`. -/
theorem packingNumber_le_induce_compl_add_ncard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B D : Set V} (hBD : B ⊆ G.setClosedNeighborSet D) [Fintype ↥Bᶜ] :
    G.packingNumber ≤ (G.induce Bᶜ).packingNumber + D.ncard := by
  refine packingNumber_le_induce_compl_add_of_inter_ncard_le fun S hS ↦ ?_
  classical
  let P : Finset V := (S ∩ B).toFinite.toFinset
  let D' : Finset V := D.toFinite.toFinset
  have hP : G.IsSubsetTwoPacking B (P : Set V) := by
    rw [G.isSubsetTwoPacking_iff, Set.Finite.coe_toFinset]
    exact ⟨Set.inter_subset_right, hS.subset Set.inter_subset_left⟩
  have hD' : G.IsSubsetDominatingSet B (D' : Set V) := by
    rw [G.isSubsetDominatingSet_def, Set.Finite.coe_toFinset]
    exact hBD
  have hle := SimpleGraph.card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet hP hD'
  rwa [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
    Set.Finite.coe_toFinset] at hle

/-- Deleting a subset `B` of a single closed neighborhood `G.closedNeighborSet v` decreases
`G.packingNumber` by at most `1`. -/
theorem packingNumber_le_induce_compl_add_one {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v : V} (hB : B ⊆ G.closedNeighborSet v) [Fintype ↥Bᶜ] :
    G.packingNumber ≤ (G.induce Bᶜ).packingNumber + 1 := by
  have hB' : B ⊆ G.setClosedNeighborSet {v} := by simpa using hB
  simpa using packingNumber_le_induce_compl_add_ncard hB'

/-- Signed-integer form of the single-neighborhood deletion inequality. -/
theorem packingNumber_sub_one_le_induce_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v : V} (hB : B ⊆ G.closedNeighborSet v) [Fintype ↥Bᶜ] :
    (G.packingNumber : ℤ) - 1 ≤ ((G.induce Bᶜ).packingNumber : ℤ) := by
  have h := packingNumber_le_induce_compl_add_one hB
  omega

/-- Deleting a subset `B` of the union of two closed neighborhoods decreases `G.packingNumber` by at
most `2`. -/
theorem packingNumber_le_induce_compl_add_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v₁ v₂ : V} (hB : B ⊆ G.closedNeighborSet v₁ ∪ G.closedNeighborSet v₂)
    [Fintype ↥Bᶜ] :
    G.packingNumber ≤ (G.induce Bᶜ).packingNumber + 2 := by
  have hB' : B ⊆ G.setClosedNeighborSet {v₁, v₂} := by
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
    intro x hx
    rcases hB hx with hx₁ | hx₂
    · exact Set.mem_biUnion (Set.mem_insert v₁ {v₂}) hx₁
    · exact Set.mem_biUnion (Set.mem_insert_of_mem v₁ (Set.mem_singleton v₂)) hx₂
  exact (packingNumber_le_induce_compl_add_ncard hB').trans
    (Nat.add_le_add_left ((Set.ncard_insert_le v₁ {v₂}).trans (by simp)) _)

/-- Signed-integer form of the two-neighborhood deletion inequality. -/
theorem packingNumber_sub_two_le_induce_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v₁ v₂ : V} (hB : B ⊆ G.closedNeighborSet v₁ ∪ G.closedNeighborSet v₂)
    [Fintype ↥Bᶜ] :
    (G.packingNumber : ℤ) - 2 ≤ ((G.induce Bᶜ).packingNumber : ℤ) := by
  have h := packingNumber_le_induce_compl_add_two hB
  omega

/-- Deleting a subset `B` of the union of three closed neighborhoods decreases `G.packingNumber` by
at most `3`. -/
theorem packingNumber_le_induce_compl_add_three {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v₁ v₂ v₃ : V}
    (hB : B ⊆ G.closedNeighborSet v₁ ∪ G.closedNeighborSet v₂ ∪ G.closedNeighborSet v₃)
    [Fintype ↥Bᶜ] :
    G.packingNumber ≤ (G.induce Bᶜ).packingNumber + 3 := by
  have hB' : B ⊆ G.setClosedNeighborSet {v₁, v₂, v₃} := by
    rw [G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
    intro x hx
    rcases hB hx with (hx₁ | hx₂) | hx₃
    · exact Set.mem_biUnion (by simp) hx₁
    · exact Set.mem_biUnion (by simp) hx₂
    · exact Set.mem_biUnion (by simp) hx₃
  have hcard : ({v₁, v₂, v₃} : Set V).ncard ≤ 3 :=
    (Set.ncard_insert_le v₁ {v₂, v₃}).trans
      (Nat.add_le_add_right ((Set.ncard_insert_le v₂ {v₃}).trans (by simp)) 1)
  exact (packingNumber_le_induce_compl_add_ncard hB').trans (Nat.add_le_add_left hcard _)

/-- Signed-integer form of the three-neighborhood deletion inequality. -/
theorem packingNumber_sub_three_le_induce_compl {V : Type*} [Fintype V] {G : SimpleGraph V}
    {B : Set V} {v₁ v₂ v₃ : V}
    (hB : B ⊆ G.closedNeighborSet v₁ ∪ G.closedNeighborSet v₂ ∪ G.closedNeighborSet v₃)
    [Fintype ↥Bᶜ] :
    (G.packingNumber : ℤ) - 3 ≤ ((G.induce Bᶜ).packingNumber : ℤ) := by
  have h := packingNumber_le_induce_compl_add_three hB
  omega

/-- Deleting an isolated vertex `v` decreases the packing number by `1`
(`α₂(G) = α₂(G \ {v}) + 1`). -/
theorem packingNumber_eq_induce_compl_singleton_add_one_of_isolated {V : Type*} [Fintype V]
    {G : SimpleGraph V} {v : V} [Fintype ↥({v} : Set V)ᶜ] (hiso : ∀ w : V, ¬ G.Adj v w) :
    G.packingNumber = (G.induce ({v} : Set V)ᶜ).packingNumber + 1 := by
  classical
  refine le_antisymm
    (packingNumber_le_induce_compl_add_one
      (Set.singleton_subset_iff.mpr (G.self_mem_closedNeighborSet v))) ?_
  obtain ⟨T, hT, hTcard⟩ := (G.induce ({v} : Set V)ᶜ).exists_isTwoPacking_card_eq_packingNumber
  let P : Finset V := insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hv_notMem : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro u _ huv
    exact u.2 huv
  have hclosed_v : G.closedNeighborSet v = {v} := by
    ext w; simp [G.mem_closedNeighborSet, hiso]
  have hP : G.IsTwoPacking (P : Set V) := by
    intro a ha b hb hab
    simp only [P, Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at ha hb
    rcases ha with rfl | ⟨u₁, hu₁, rfl⟩ <;> rcases hb with rfl | ⟨u₂, hu₂, rfl⟩
    · exact absurd rfl hab
    · rw [hclosed_v, Set.disjoint_singleton_left, G.mem_closedNeighborSet]
      exact fun h ↦ h.elim (fun hvu ↦ u₂.2 hvu.symm) (fun hadj ↦ hiso u₂.1 hadj.symm)
    · rw [hclosed_v, Set.disjoint_singleton_right, G.mem_closedNeighborSet]
      exact fun h ↦ h.elim (fun hvu ↦ u₁.2 hvu.symm) (fun hadj ↦ hiso u₁.1 hadj.symm)
    · have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hab (congrArg Subtype.val h)
      refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
      have hwu₁ : w ≠ v := fun h ↦ by
        subst h
        exact ((G.mem_closedNeighborSet u₁.1 w).mp hw₁).elim
          (fun hvu ↦ u₁.2 hvu.symm) (fun hadj ↦ hiso u₁.1 hadj.symm)
      let w' : ↥({v} : Set V)ᶜ := ⟨w, hwu₁⟩
      have hw₁' : w' ∈ (G.induce ({v} : Set V)ᶜ).closedNeighborSet u₁ :=
        (SimpleGraph.mem_closedNeighborSet _ u₁ w').mpr <|
          ((G.mem_closedNeighborSet u₁.1 w).mp hw₁).imp Subtype.ext id
      have hw₂' : w' ∈ (G.induce ({v} : Set V)ᶜ).closedNeighborSet u₂ :=
        (SimpleGraph.mem_closedNeighborSet _ u₂ w').mpr <|
          ((G.mem_closedNeighborSet u₂.1 w).mp hw₂).imp Subtype.ext id
      exact Set.disjoint_left.mp (hT hu₁ hu₂ hu₁₂) hw₁' hw₂'
  have hPcard : P.card = (G.induce ({v} : Set V)ᶜ).packingNumber + 1 := by
    rw [Finset.card_insert_of_notMem hv_notMem, Finset.card_map, hTcard]
  exact hPcard.symm.le.trans (G.le_packingNumber_of_isTwoPacking hP)

/-! ### 4. Triangle Neighborhood Deletion in $W(K_3)$-Free Graphs -/

/-- In an induced-$W(K_3)$-free graph `G`, if `x₁, x₂, x₃` form a triangle in `G`, then any
`2`-packing `S` meets `G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃` in at most `2`
vertices. -/
theorem ncard_inter_triangle_neighbors_le_two {V : Type*} {G : SimpleGraph V}
    (hfree : G.IsInducedSubgraphFree whiskeredTriangle) {x₁ x₂ x₃ : V}
    (h₁₂ : G.Adj x₁ x₂) (h₂₃ : G.Adj x₂ x₃) (h₁₃ : G.Adj x₁ x₃)
    {S : Set V} (hS : G.IsTwoPacking S) :
    (S ∩ (G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃)).ncard ≤ 2 := by
  let x : Fin 3 → V | 0 => x₁ | 1 => x₂ | 2 => x₃
  have hx_adj : ∀ {i j : Fin 3}, i ≠ j → G.Adj (x i) (x j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact h₁₂ | exact h₁₃ | exact h₂₃ |
        exact h₁₂.symm | exact h₁₃.symm | exact h₂₃.symm
  have hx_inj : Function.Injective x := fun i j h ↦
    by_contra fun hij ↦ G.ne_of_adj (hx_adj hij) h
  let A : Set V := G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃
  change (S ∩ A).ncard ≤ 2
  let B : Fin 3 → Set V := fun i ↦ S ∩ G.neighborSet (x i)
  have hSA_eq : S ∩ A = B 0 ∪ B 1 ∪ B 2 := by
    ext w; simp only [A, B, x, Set.mem_inter_iff, Set.mem_union]; tauto
  have hB_le : ∀ i : Fin 3, (B i).ncard ≤ 1 := fun i ↦ by
    have hsub : (B i).Subsingleton :=
      (subsingleton_inter_closedNeighborSet_of_isTwoPacking hS (x i)).anti
        (Set.inter_subset_inter_right S (G.neighborSet_subset_closedNeighborSet (x i)))
    have : Finite ↥(B i) := hsub.finite
    exact Set.ncard_le_one_iff_subsingleton.mpr hsub
  have hSA_upper : (S ∩ A).ncard ≤ (B 0).ncard + (B 1).ncard + (B 2).ncard := by
    rw [hSA_eq]
    exact (Set.ncard_union_le (B 0 ∪ B 1) (B 2)).trans
      (Nat.add_le_add_right (Set.ncard_union_le (B 0) (B 1)) _)
  by_contra hgt
  have h0 := hB_le 0; have h1 := hB_le 1; have h2 := hB_le 2
  have hSA_three : (S ∩ A).ncard = 3 := by omega
  have hB_one : ∀ i : Fin 3, (B i).ncard = 1 := fun i ↦ by fin_cases i <;> dsimp <;> omega
  have hex_z : ∀ i : Fin 3, ∃ z : V, B i = {z} := fun i ↦ Set.ncard_eq_one.mp (hB_one i)
  let z : Fin 3 → V := fun i ↦ (hex_z i).choose
  have hB_eq : ∀ i : Fin 3, B i = {z i} := fun i ↦ (hex_z i).choose_spec
  have hz_mem : ∀ i : Fin 3, z i ∈ B i := fun i ↦ by rw [hB_eq i]; rfl
  have hzS : ∀ i : Fin 3, z i ∈ S := fun i ↦ (hz_mem i).1
  have hxz_adj : ∀ i : Fin 3, G.Adj (x i) (z i) := fun i ↦ (hz_mem i).2
  have hz_inj : Function.Injective z := fun i j hij ↦ by_contra fun hne ↦ by
    have hcard_le : (S ∩ A).ncard ≤ 2 := by
      rw [hSA_eq, hB_eq 0, hB_eq 1, hB_eq 2]
      fin_cases i <;> fin_cases j <;> dsimp at hij hne
      · exact absurd rfl hne
      · rw [hij, Set.union_self]; exact (Set.ncard_union_le _ _).trans (by simp)
      · rw [hij, Set.union_right_comm, Set.union_self]
        exact (Set.ncard_union_le _ _).trans (by simp)
      · rw [← hij, Set.union_self]; exact (Set.ncard_union_le _ _).trans (by simp)
      · exact absurd rfl hne
      · rw [hij, Set.union_assoc, Set.union_self]; exact (Set.ncard_union_le _ _).trans (by simp)
      · rw [← hij, Set.union_right_comm, Set.union_self]
        exact (Set.ncard_union_le _ _).trans (by simp)
      · rw [← hij, Set.union_assoc, Set.union_self]
        exact (Set.ncard_union_le _ _).trans (by simp)
      · exact absurd rfl hne
    omega
  have hnot_adj_zz : ∀ {i j : Fin 3}, i ≠ j → ¬ G.Adj (z i) (z j) := fun hij hadj ↦
    hS.isIndepSet (hzS _) (hzS _) (fun heq ↦ hij (hz_inj heq)) hadj
  have hnot_adj_xz : ∀ {i j : Fin 3}, i ≠ j → ¬ G.Adj (x i) (z j) := fun hij hadj ↦
    hij <| hz_inj <|
      isTwoPacking_eq_of_mem_closedNeighborSet hS (hzS _) (hzS _)
        ((G.mem_closedNeighborSet _ _).mpr (Or.inr (hxz_adj _).symm))
        ((G.mem_closedNeighborSet _ _).mpr (Or.inr hadj.symm))
  have hx_ne_z : ∀ i j : Fin 3, x i ≠ z j := fun i j hxeq ↦ by
    by_cases hij : i = j
    · subst hij; exact G.ne_of_adj (hxz_adj i) hxeq
    · exact hnot_adj_zz (Ne.symm hij) (hxeq ▸ hxz_adj i)
  let emb : whiskeredTriangle ↪g G :=
    { toFun := Sum.elim x fun p ↦ z p.1
      inj' := by
        rintro (i | ⟨i, ⟨⟩⟩) (j | ⟨j, ⟨⟩⟩) h
        · exact congrArg Sum.inl (hx_inj h)
        · exact False.elim (hx_ne_z i j h)
        · exact False.elim (hx_ne_z j i h.symm)
        · exact congrArg (fun k ↦ Sum.inr (k, ())) (hz_inj h)
      map_rel_iff' := by
        rintro (i | ⟨i, ⟨⟩⟩) (j | ⟨j, ⟨⟩⟩)
        · simp only [SimpleGraph.corona_adj_inl_inl, SimpleGraph.top_adj]
          exact ⟨fun h heq ↦ G.ne_of_adj h (congrArg x heq), hx_adj⟩
        · simp only [SimpleGraph.corona_adj_inl_inr]
          exact ⟨fun h ↦ by_contra fun hij ↦ hnot_adj_xz hij h, fun h ↦ h ▸ hxz_adj i⟩
        · simp only [SimpleGraph.corona_adj_inr_inl]
          exact ⟨fun h ↦ by_contra fun hij ↦ hnot_adj_xz (Ne.symm hij) h.symm,
            fun h ↦ h ▸ (hxz_adj i).symm⟩
        · simp only [SimpleGraph.corona_adj_inr_inr, SimpleGraph.bot_adj, and_false, iff_false]
          exact fun h ↦ if hij : i = j then G.ne_of_adj h (congrArg z hij) else hnot_adj_zz hij h }
  exact ((SimpleGraph.isInducedSubgraphFree_iff G whiskeredTriangle).mp hfree).false emb

/-- In a finite induced-$W(K_3)$-free graph `G`, deleting the open neighborhoods of the three
vertices of a triangle decreases `G.packingNumber` by at most `2` (additive `ℕ` form). -/
theorem packingNumber_le_induce_compl_triangle_neighbors_add_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree whiskeredTriangle)
    {x₁ x₂ x₃ : V} (h₁₂ : G.Adj x₁ x₂) (h₂₃ : G.Adj x₂ x₃) (h₁₃ : G.Adj x₁ x₃)
    [Fintype ↥(G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃)ᶜ] :
    G.packingNumber ≤
      (G.induce (G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃)ᶜ).packingNumber + 2 :=
  packingNumber_le_induce_compl_add_of_inter_ncard_le fun _ hS ↦
    ncard_inter_triangle_neighbors_le_two hfree h₁₂ h₂₃ h₁₃ hS

/-- In a finite induced-$W(K_3)$-free graph `G`, deleting the open neighborhoods of the three
vertices of a triangle satisfies
$\alpha_2(G \setminus \bigcup_{i=1}^3 N_G(x_i)) \ge \alpha_2(G) - 2$ (signed-integer form,
avoiding truncated subtraction). -/
theorem packingNumber_sub_two_le_induce_compl_triangle_neighbors {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree whiskeredTriangle)
    {x₁ x₂ x₃ : V} (h₁₂ : G.Adj x₁ x₂) (h₂₃ : G.Adj x₂ x₃) (h₁₃ : G.Adj x₁ x₃)
    [Fintype ↥(G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃)ᶜ] :
    (G.packingNumber : ℤ) - 2 ≤
      ((G.induce
        (G.neighborSet x₁ ∪ G.neighborSet x₂ ∪ G.neighborSet x₃)ᶜ).packingNumber : ℤ) := by
  have h := packingNumber_le_induce_compl_triangle_neighbors_add_two hfree h₁₂ h₂₃ h₁₃
  omega

/-! ### 5. Exact Packing Numbers of Benchmark Graphs -/

private theorem closedNeighborSet_whiskeredTriangle_inr (i : Fin 3) :
    whiskeredTriangle.closedNeighborSet (Sum.inr (i, ())) = {Sum.inr (i, ()), Sum.inl i} := by
  ext (j | ⟨j, ⟨⟩⟩) <;> simp [SimpleGraph.mem_closedNeighborSet, eq_comm]

private theorem isDominatingSet_whiskeredTriangle_range_inl :
    whiskeredTriangle.IsDominatingSet
      ((Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ (Fin 3 × Unit)) : Finset _) : Set _) := by
  rintro (i | ⟨i, ⟨⟩⟩) hmem
  · exact False.elim (hmem (by simp))
  · exact ⟨Sum.inl i, by simp, rfl⟩

/-- Exact star packing number of the whiskered triangle: $\alpha_2(W(K_3)) = 3$. -/
theorem packingNumber_whiskeredTriangle :
    whiskeredTriangle.packingNumber = 3 := by
  refine le_antisymm ?_ ?_
  · calc whiskeredTriangle.packingNumber
        ≤ whiskeredTriangle.dominationNumber := whiskeredTriangle.packingNumber_le_dominationNumber
      _ ≤ (Finset.univ.image (Sum.inl : Fin 3 → Fin 3 ⊕ (Fin 3 × Unit))).card :=
          whiskeredTriangle.dominationNumber_le_of_isDominatingSet
            isDominatingSet_whiskeredTriangle_range_inl
      _ = 3 := by rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
  · let P : Finset (Fin 3 ⊕ (Fin 3 × Unit)) := Finset.univ.image fun i : Fin 3 ↦ Sum.inr (i, ())
    have hP : whiskeredTriangle.IsTwoPacking (P : Set (Fin 3 ⊕ (Fin 3 × Unit))) := by
      rintro _ h₁ _ h₂ hne
      simp only [P, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at h₁ h₂
      obtain ⟨i, rfl⟩ := h₁
      obtain ⟨j, rfl⟩ := h₂
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ Sum.inr (k, ())) h)
      rw [closedNeighborSet_whiskeredTriangle_inr, closedNeighborSet_whiskeredTriangle_inr]
      refine Set.disjoint_left.mpr fun w hwi hwj ↦ ?_
      rcases hwi with rfl | rfl <;> rcases hwj with h | h
      · exact hij (Prod.ext_iff.mp (Sum.inr_injective h)).1
      · exact Sum.inr_ne_inl h
      · exact Sum.inl_ne_inr h
      · exact hij (Sum.inl_injective h)
    have hinj : Function.Injective (fun i : Fin 3 ↦ (Sum.inr (i, ()) : Fin 3 ⊕ (Fin 3 × Unit))) :=
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inr_injective h)).1
    have hcard : P.card = 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hcard.symm.le.trans (whiskeredTriangle.le_packingNumber_of_isTwoPacking hP)

/-- Sharpness of the `whiskeredTriangle`-freeness hypothesis in
`packingNumber_sub_two_le_induce_compl_triangle_neighbors`: on `whiskeredTriangle` itself, the
open neighborhoods of the base triangle cover all `6` vertices, so deleting them drops
`packingNumber` from `3` to `0`. -/
theorem not_packingNumber_le_induce_compl_triangle_neighbors_add_two_whiskeredTriangle :
    ¬ (whiskeredTriangle.packingNumber ≤
        (whiskeredTriangle.induce
          (whiskeredTriangle.neighborSet (Sum.inl 0) ∪
            whiskeredTriangle.neighborSet (Sum.inl 1) ∪
            whiskeredTriangle.neighborSet (Sum.inl 2))ᶜ).packingNumber + 2) := by
  have huniv :
      whiskeredTriangle.neighborSet (Sum.inl 0) ∪
          whiskeredTriangle.neighborSet (Sum.inl 1) ∪
          whiskeredTriangle.neighborSet (Sum.inl 2) = Set.univ := by
    ext (i | ⟨i, ⟨⟩⟩) <;> fin_cases i <;> decide
  have : IsEmpty
      ↥(whiskeredTriangle.neighborSet (Sum.inl 0) ∪
        whiskeredTriangle.neighborSet (Sum.inl 1) ∪
        whiskeredTriangle.neighborSet (Sum.inl 2))ᶜ := by rw [huniv]; simp
  rw [packingNumber_whiskeredTriangle, SimpleGraph.packingNumber_of_isEmpty]
  decide

private abbrev minusLeafBase0 :
    ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inl 0, by decide⟩

private abbrev minusLeafBase1 :
    ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inl 1, by decide⟩

private abbrev minusLeafInr0 :
    ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inr (0, ()), by decide⟩

private abbrev minusLeafInr1 :
    ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inr (1, ()), by decide⟩

/-- Exact star packing number of $W(K_3)$ minus one pendant leaf: $\alpha_2 = 2$. -/
theorem packingNumber_whiskeredTriangleMinusLeaf :
    whiskeredTriangleMinusLeaf.packingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : whiskeredTriangleMinusLeaf.IsDominatingSet
        (({minusLeafBase0, minusLeafBase1} : Finset _) : Set _) := by
      rintro ⟨x, hx⟩ hnotMem
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hnotMem
      rcases x with i | ⟨i, ⟨⟩⟩
      · fin_cases i
        · exact False.elim (hnotMem (Or.inl rfl))
        · exact False.elim (hnotMem (Or.inr rfl))
        · exact ⟨minusLeafBase0, by simp, by simp [minusLeafBase0]⟩
      · fin_cases i
        · exact ⟨minusLeafBase0, by simp, rfl⟩
        · exact ⟨minusLeafBase1, by simp, rfl⟩
        · exact False.elim (hx rfl)
    calc whiskeredTriangleMinusLeaf.packingNumber
        ≤ whiskeredTriangleMinusLeaf.dominationNumber :=
          whiskeredTriangleMinusLeaf.packingNumber_le_dominationNumber
      _ ≤ ({minusLeafBase0, minusLeafBase1} : Finset _).card :=
          whiskeredTriangleMinusLeaf.dominationNumber_le_of_isDominatingSet hdom
      _ = 2 := Finset.card_pair (by decide)
  · have hS : whiskeredTriangleMinusLeaf.IsTwoPacking
        (({minusLeafInr0, minusLeafInr1} : Finset _) : Set _) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      refine Set.disjoint_left.mpr fun w hwu hwv ↦ ?_
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · rcases w with ⟨i | ⟨i, ⟨⟩⟩, hx⟩ <;> fin_cases i <;>
          simp [SimpleGraph.mem_closedNeighborSet] at hwu hwv
      · rcases w with ⟨i | ⟨i, ⟨⟩⟩, hx⟩ <;> fin_cases i <;>
          simp [SimpleGraph.mem_closedNeighborSet] at hwu hwv
      · exact huv rfl
    have hcard : ({minusLeafInr0, minusLeafInr1} : Finset _).card = 2 :=
      Finset.card_pair (by decide)
    exact hcard.symm.le.trans (whiskeredTriangleMinusLeaf.le_packingNumber_of_isTwoPacking hS)

/-- Exact star packing number of the four-vertex path graph $P_4$: $\alpha_2(P_4) = 2$. -/
theorem packingNumber_pathGraph_four :
    (SimpleGraph.pathGraph 4).packingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hdom : (SimpleGraph.pathGraph 4).IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set _) := by
      intro u hu
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu
      fin_cases u
      · exact ⟨1, by simp, by decide⟩
      · exact False.elim (hu (Or.inl rfl))
      · exact False.elim (hu (Or.inr rfl))
      · exact ⟨2, by simp, by decide⟩
    calc (SimpleGraph.pathGraph 4).packingNumber
        ≤ (SimpleGraph.pathGraph 4).dominationNumber :=
          (SimpleGraph.pathGraph 4).packingNumber_le_dominationNumber
      _ ≤ ({1, 2} : Finset (Fin 4)).card :=
          (SimpleGraph.pathGraph 4).dominationNumber_le_of_isDominatingSet hdom
      _ = 2 := Finset.card_pair (by decide)
  · have hS : (SimpleGraph.pathGraph 4).IsTwoPacking (({0, 3} : Finset (Fin 4)) : Set _) := by
      intro u hu v hv huv
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      refine Set.disjoint_left.mpr fun w hwu hwv ↦ ?_
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact huv rfl
      · fin_cases w <;>
          simp [SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj] at hwu hwv
      · fin_cases w <;>
          simp [SimpleGraph.mem_closedNeighborSet, SimpleGraph.pathGraph_adj] at hwu hwv
      · exact huv rfl
    have hcard : ({0, 3} : Finset (Fin 4)).card = 2 := Finset.card_pair (by decide)
    exact hcard.symm.le.trans ((SimpleGraph.pathGraph 4).le_packingNumber_of_isTwoPacking hS)

end Papers.arxiv_2202_12661
