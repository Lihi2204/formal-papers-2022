module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.LocalGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Definitions for Deterministic Distributed Low-Diameter Clustering

Core graph-theoretic definitions, rooted-forest carriers, and synchronous broadcast-protocol
combinators for the formalization of Václav Rozhoň, Bernhard Haeupler, and Christoph Grunau,
*"A Simple Deterministic Distributed Low-Diameter Clustering"* (`arXiv:2210.11784`).

## Main definitions

* `Papers.arxiv_2210_11784.IsClustering`, `IsLowDiameterClustering`,
  `IsWeakDiameterClustering`: clusterings, strong-diameter clusterings (`def:low_diam_clustering`,
  `main.tex:376-383`), and weak-diameter clusterings (`main.tex:385`).
* `Papers.arxiv_2210_11784.inducedComponents`, `IsNetworkDecomposition`: network decompositions
  with `C` colors and strong diameter `D` (`def:network_decomposition`, `main.tex:393-396`).
* `Papers.arxiv_2210_11784.IsRulingSet`: `R`-ruling vertex subsets (`main.tex:562-564`).
* `Papers.arxiv_2210_11784.ForestState`, `ValidForest`, `IsAncestor`, `subtreeFinset`,
  `treeFinset`: rooted-forest carrier and ancestor/subtree API on a `SimpleGraph`.
* `Papers.arxiv_2210_11784.seqEndo`, `iterEndo`, `encodeProtocol`: message-preserving
  sequential/iterative combinators and `BitVec`-bandwidth wrapper on
  `Cslib.Distributed.LocalGraph.BroadcastProtocol`.
-/

public section

namespace Papers.arxiv_2210_11784

open Cslib.Distributed.LocalGraph

/-! ### Low-diameter clusterings, network decompositions, and ruling sets -/

/-- A clustering of a vertex set `V` is a collection of pairwise disjoint vertex subsets
(`main.tex:374`). -/
def IsClustering {V : Type*} (𝒞 : Set (Set V)) : Prop :=
  𝒞.PairwiseDisjoint id

/-- Characterization of `IsClustering`. -/
theorem isClustering_iff {V : Type*} {𝒞 : Set (Set V)} :
    IsClustering 𝒞 ↔ 𝒞.PairwiseDisjoint id :=
  Iff.rfl

/-- A low-diameter clustering `𝒞` of diameter `D` of a graph `G` (`def:low_diam_clustering`,
`main.tex:376-383`): pairwise disjoint clusters such that no two distinct clusters are adjacent in
`G` and each cluster induces a subgraph of strong diameter at most `D`. -/
structure IsLowDiameterClustering {V : Type*} (G : SimpleGraph V) (D : ℕ)
    (𝒞 : Set (Set V)) : Prop where
  /-- Distinct clusters are disjoint. -/
  pairwiseDisjoint : 𝒞.PairwiseDisjoint id
  /-- No two distinct clusters have an edge between them in `G`. -/
  nonAdjacent : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v
  /-- Each cluster induces a subgraph of strong diameter at most `D`. -/
  strongDiam_le : ∀ C ∈ 𝒞, (G.induce C).ediam ≤ D

/-- A weak-diameter clustering `𝒞` of weak diameter `D` of a graph `G` (`main.tex:385`):
pairwise disjoint, pairwise non-adjacent clusters such that any two vertices in the same cluster
have distance at most `D` in the ambient graph `G`. -/
structure IsWeakDiameterClustering {V : Type*} (G : SimpleGraph V) (D : ℕ)
    (𝒞 : Set (Set V)) : Prop where
  /-- Distinct clusters are disjoint. -/
  pairwiseDisjoint : 𝒞.PairwiseDisjoint id
  /-- No two distinct clusters have an edge between them in `G`. -/
  nonAdjacent : ∀ C₁ ∈ 𝒞, ∀ C₂ ∈ 𝒞, C₁ ≠ C₂ → ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v
  /-- Any two vertices in the same cluster are at distance at most `D` in `G`. -/
  weakDiam_le : ∀ C ∈ 𝒞, ∀ u ∈ C, ∀ v ∈ C, G.edist u v ≤ D

/-- Distinct clusters in a low-diameter clustering have graph distance at least `2`
(`def:low_diam_clustering` item 1, `main.tex:380`). -/
theorem IsLowDiameterClustering.two_le_edist {V : Type*} {G : SimpleGraph V} {D : ℕ}
    {𝒞 : Set (Set V)} (h : IsLowDiameterClustering G D 𝒞) {C₁ C₂ : Set V}
    (hC₁ : C₁ ∈ 𝒞) (hC₂ : C₂ ∈ 𝒞) (hne : C₁ ≠ C₂) {u v : V} (hu : u ∈ C₁) (hv : v ∈ C₂) :
    (2 : ℕ∞) ≤ G.edist u v := by
  have hne_uv : u ≠ v := fun heq =>
    Set.disjoint_left.1 (h.pairwiseDisjoint hC₁ hC₂ hne) hu (heq ▸ hv)
  have hnadj : ¬ G.Adj u v := h.nonAdjacent C₁ hC₁ C₂ hC₂ hne u hu v hv
  cases hd : G.edist u v with
  | top => exact le_top
  | coe n =>
    have h0 : n ≠ 0 := by
      intro h0
      subst h0
      exact hne_uv (SimpleGraph.edist_eq_zero_iff.1 hd)
    have h1 : n ≠ 1 := by
      intro h1
      subst h1
      exact hnadj ((SimpleGraph.edist_eq_one_iff_adj (G := G)).1 hd)
    have h2 : 2 ≤ n := by omega
    exact_mod_cast h2

/-- A low-diameter clustering has weak diameter at most `D`. -/
theorem IsLowDiameterClustering.toWeak {V : Type*} {G : SimpleGraph V} {D : ℕ}
    {𝒞 : Set (Set V)} (h : IsLowDiameterClustering G D 𝒞) :
    IsWeakDiameterClustering G D 𝒞 where
  pairwiseDisjoint := h.pairwiseDisjoint
  nonAdjacent := h.nonAdjacent
  weakDiam_le C hC u hu v hv := by
    have hle : (G.induce C).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ D :=
      SimpleGraph.edist_le_ediam.trans (h.strongDiam_le C hC)
    have hmap : G.edist u v ≤ (G.induce C).edist ⟨u, hu⟩ ⟨v, hv⟩ :=
      SimpleGraph.Hom.edist_le (SimpleGraph.Embedding.induce C).toHom ⟨u, hu⟩ ⟨v, hv⟩
    exact hmap.trans hle

/-- The family of nonempty clusters determined by a partial vertex-to-cluster-ID assignment
`out : V → Option ℕ`. -/
def clustersOfOutput {V : Type*} (out : V → Option ℕ) : Set (Set V) :=
  {C : Set V | ∃ c : ℕ, (∃ v : V, out v = some c) ∧ C = {v : V | out v = some c}}

/-- Membership characterization for `clustersOfOutput`. -/
theorem mem_clustersOfOutput_iff {V : Type*} {out : V → Option ℕ} {C : Set V} :
    C ∈ clustersOfOutput out ↔
      ∃ c : ℕ, (∃ v : V, out v = some c) ∧ C = {v : V | out v = some c} :=
  Iff.rfl

/-- The union of all clusters of `clustersOfOutput out` is the set of vertices assigned `some _`. -/
theorem sUnion_clustersOfOutput {V : Type*} (out : V → Option ℕ) :
    ⋃₀ clustersOfOutput out = {v : V | (out v).isSome} := by
  ext v
  simp only [Set.mem_sUnion, clustersOfOutput, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨C, ⟨c, _, rfl⟩, hv⟩
    have hv' : out v = some c := hv
    simp [hv']
  · intro hv
    cases h : out v with
    | none => simp [h] at hv
    | some c => exact ⟨{w | out w = some c}, ⟨c, ⟨v, h⟩, rfl⟩, h⟩

/-- Distinct clusters of `clustersOfOutput out` are pairwise disjoint. -/
theorem clustersOfOutput_pairwiseDisjoint {V : Type*} (out : V → Option ℕ) :
    (clustersOfOutput out).PairwiseDisjoint id := by
  rintro C₁ ⟨c₁, ⟨v₁, hv₁⟩, rfl⟩ C₂ ⟨c₂, ⟨v₂, hv₂⟩, rfl⟩ hne
  rw [Function.onFun, id, id, Set.disjoint_left]
  intro u hu₁ hu₂
  simp only [Set.mem_ofPred_eq] at hu₁ hu₂
  have hc : c₁ = c₂ := Option.some.inj (hu₁.symm.trans hu₂)
  exact hne (by subst hc; rfl)

/-- The set of connected components of the induced subgraph `G[S]`, viewed as subsets of `V`. -/
def inducedComponents {V : Type*} (G : SimpleGraph V) (S : Set V) : Set (Set V) :=
  Set.range fun K : (G.induce S).ConnectedComponent => Subtype.val '' K.supp

/-- The connected components of `G[S]` partition `S`. -/
theorem sUnion_inducedComponents {V : Type*} (G : SimpleGraph V) (S : Set V) :
    ⋃₀ inducedComponents G S = S := by
  ext v
  simp only [Set.mem_sUnion, inducedComponents, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨K, rfl⟩, ⟨w, hw⟩, _, rfl⟩
    exact hw
  · intro hv
    refine ⟨Subtype.val '' ((G.induce S).connectedComponentMk ⟨v, hv⟩).supp,
      ⟨(G.induce S).connectedComponentMk ⟨v, hv⟩, rfl⟩, ⟨v, hv⟩, ?_, rfl⟩
    exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2 rfl

/-- Distinct connected components of `G[S]` are disjoint and non-adjacent in `G`. -/
theorem inducedComponents_disjoint_and_nonAdj {V : Type*} (G : SimpleGraph V) (S : Set V) :
    (inducedComponents G S).PairwiseDisjoint id ∧
      ∀ C₁ ∈ inducedComponents G S, ∀ C₂ ∈ inducedComponents G S, C₁ ≠ C₂ →
        ∀ u ∈ C₁, ∀ v ∈ C₂, ¬ G.Adj u v := by
  constructor
  · rintro C₁ ⟨K₁, rfl⟩ C₂ ⟨K₂, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    rintro u ⟨⟨u₁, hu₁⟩, hmem₁, rfl⟩ ⟨⟨u₂, hu₂⟩, hmem₂, heq⟩
    have hsub : (⟨u₁, hu₁⟩ : S) = ⟨u₂, hu₂⟩ := Subtype.ext heq.symm
    have hK : K₁ = K₂ := by
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff K₁ _).1 hmem₁
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff K₂ _).1 hmem₂
      rw [← h1, ← h2, hsub]
    exact hne (congrArg (fun K : (G.induce S).ConnectedComponent => Subtype.val '' K.supp) hK)
  · rintro C₁ ⟨K₁, rfl⟩ C₂ ⟨K₂, rfl⟩ hne u ⟨⟨u₁, hu₁⟩, hmem₁, rfl⟩ v ⟨⟨v₂, hv₂⟩, hmem₂, rfl⟩ hadj
    have hreach : (G.induce S).Reachable ⟨u₁, hu₁⟩ ⟨v₂, hv₂⟩ :=
      SimpleGraph.Adj.reachable hadj
    have hK : K₁ = K₂ := by
      have h1 := (SimpleGraph.ConnectedComponent.mem_supp_iff K₁ _).1 hmem₁
      have h2 := (SimpleGraph.ConnectedComponent.mem_supp_iff K₂ _).1 hmem₂
      rw [← h1, ← h2]
      exact SimpleGraph.ConnectedComponent.sound hreach
    exact hne (congrArg (fun K : (G.induce S).ConnectedComponent => Subtype.val '' K.supp) hK)

/-- A network decomposition with `C` colors and diameter `D` (`def:network_decomposition`,
`main.tex:393-396`): a vertex coloring `col : V → Fin C` such that each color class induces a
low-diameter clustering of strong diameter at most `D`. -/
def IsNetworkDecomposition {V : Type*} (G : SimpleGraph V) (C D : ℕ)
    (col : V → Fin C) : Prop :=
  ∀ c : Fin C, IsLowDiameterClustering G D (inducedComponents G {v : V | col v = c})

/-- Unfolding characterization of `IsNetworkDecomposition`. -/
theorem isNetworkDecomposition_iff {V : Type*} {G : SimpleGraph V} {C D : ℕ}
    {col : V → Fin C} :
    IsNetworkDecomposition G C D col ↔
      ∀ c : Fin C, IsLowDiameterClustering G D (inducedComponents G {v : V | col v = c}) :=
  Iff.rfl

/-- If a vertex subset `S` admits a low-diameter clustering `𝒞` of diameter `D` with `⋃₀ 𝒞 = S`,
then the connected components of `G[S]` form a low-diameter clustering of diameter `D`. -/
theorem isLowDiameterClustering_inducedComponents_of_clustering {V : Type*} {G : SimpleGraph V}
    {D : ℕ} {S : Set V} {𝒞 : Set (Set V)} (h𝒞 : IsLowDiameterClustering G D 𝒞)
    (hU : ⋃₀ 𝒞 = S) :
    IsLowDiameterClustering G D (inducedComponents G S) := by
  have hdn := inducedComponents_disjoint_and_nonAdj G S
  refine ⟨hdn.1, hdn.2, ?_⟩
  rintro _ ⟨K, rfl⟩
  rw [SimpleGraph.ediam_le_iff]
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨⟨u', hu'⟩, hmem_u, rfl⟩ := hu
  obtain ⟨⟨v', hv'⟩, hmem_v, rfl⟩ := hv
  have huS : u' ∈ ⋃₀ 𝒞 := hU.symm ▸ hu'
  obtain ⟨C, hC, huC⟩ := Set.mem_sUnion.1 huS
  have hwalk_C : ∀ {x y : S}, (G.induce S).Walk x y → x.1 ∈ C → y.1 ∈ C := by
    intro x y p hxC
    induction p with
    | nil => exact hxC
    | @cons a b c hab _ ih =>
      have hbS : b.1 ∈ ⋃₀ 𝒞 := hU.symm ▸ b.2
      obtain ⟨C', hC', hbC'⟩ := Set.mem_sUnion.1 hbS
      have hCC' : C = C' := by
        by_contra hne
        exact h𝒞.nonAdjacent C hC C' hC' hne a.1 hxC b.1 hbC' hab
      exact ih (hCC' ▸ hbC')
  have hK_sub : ∀ w : S, w ∈ K.supp → w.1 ∈ C := by
    intro w hw
    have hreach : (G.induce S).Reachable ⟨u', hu'⟩ w := by
      rw [← SimpleGraph.ConnectedComponent.eq]
      exact ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).1 hmem_u).trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).1 hw).symm
    obtain ⟨p⟩ := hreach
    exact hwalk_C p huC
  have hC_sub_K : ∀ x : V, x ∈ C → ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ K.supp := by
    intro x hx
    have hxS : x ∈ S := hU ▸ Set.mem_sUnion.2 ⟨C, hC, hx⟩
    have hed : (G.induce C).edist ⟨u', huC⟩ ⟨x, hx⟩ ≤ D :=
      SimpleGraph.edist_le_ediam.trans (h𝒞.strongDiam_le C hC)
    have hreachC : (G.induce C).Reachable ⟨u', huC⟩ ⟨x, hx⟩ :=
      SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hed)
    obtain ⟨p⟩ := hreachC
    let incl : G.induce C →g G.induce S :=
      ⟨fun y => ⟨y.1, hU ▸ Set.mem_sUnion.2 ⟨C, hC, y.2⟩⟩, fun h => h⟩
    have hreachS : (G.induce S).Reachable ⟨u', hu'⟩ ⟨x, hxS⟩ := ⟨p.map incl⟩
    refine ⟨hxS, (SimpleGraph.ConnectedComponent.mem_supp_iff K _).2 ?_⟩
    exact (SimpleGraph.ConnectedComponent.sound hreachS.symm).trans
      ((SimpleGraph.ConnectedComponent.mem_supp_iff K _).1 hmem_u)
  have hC_eq : C = Subtype.val '' K.supp := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hmem⟩ := hC_sub_K x hx
      exact ⟨⟨x, hxS⟩, hmem, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hK_sub w hw
  have hvC : v' ∈ C := hK_sub ⟨v', hv'⟩ hmem_v
  have hedC : (G.induce C).edist ⟨u', huC⟩ ⟨v', hvC⟩ ≤ D :=
    SimpleGraph.edist_le_ediam.trans (h𝒞.strongDiam_le C hC)
  let f : G.induce C →g G.induce (Subtype.val '' K.supp) :=
    ⟨fun x => ⟨x.1, hC_eq ▸ x.2⟩, fun h => h⟩
  have hle := SimpleGraph.Hom.edist_le f ⟨u', huC⟩ ⟨v', hvC⟩
  exact hle.trans hedC

/-- A vertex subset `Q ⊆ V` is `R`-ruling in `G` if every vertex `v ∈ V` is at distance at most
`R` from some vertex in `Q` (`main.tex:562-564`). -/
def IsRulingSet {V : Type*} (G : SimpleGraph V) (R : ℕ) (Q : Set V) : Prop :=
  ∀ v : V, ∃ q ∈ Q, G.edist q v ≤ R

/-- Unfolding characterization of `IsRulingSet`. -/
theorem isRulingSet_iff {V : Type*} {G : SimpleGraph V} {R : ℕ} {Q : Set V} :
    IsRulingSet G R Q ↔ ∀ v : V, ∃ q ∈ Q, G.edist q v ≤ R :=
  Iff.rfl

/-! ### Rooted forest carrier and ancestor / subtree API -/

/-- A rooted forest state on vertex type `V`: each alive vertex records its root, optional parent
(`none` at a root), and distance (`depth`) to its root. -/
@[ext]
structure ForestState (V : Type*) where
  /-- Whether a vertex is alive (belongs to `V(F)`). -/
  alive : V → Bool
  /-- Root of the vertex's tree in the forest. -/
  root : V → V
  /-- Parent of the vertex in the forest (`none` iff the vertex is a root). -/
  parent : V → Option V
  /-- Length of the path from the vertex to its root in the forest. -/
  depth : V → ℕ

/-- Structural validity of a `ForestState` as a rooted spanning forest of the induced subgraph
on its alive vertices. -/
structure ValidForest {V : Type*} (G : SimpleGraph V) (F : ForestState V) : Prop where
  /-- The root of every alive vertex is alive. -/
  root_alive : ∀ u, F.alive u = true → F.alive (F.root u) = true
  /-- An alive vertex has no parent iff its depth is `0`. -/
  parent_none_iff : ∀ u, F.alive u = true → (F.parent u = none ↔ F.depth u = 0)
  /-- Every alive root is its own root. -/
  root_of_parent_none : ∀ u, F.alive u = true → F.parent u = none → F.root u = u
  /-- Every parent edge is an edge of `G` between alive vertices in the same tree, reducing depth
  by `1`. -/
  parent_spec : ∀ u p, F.alive u = true → F.parent u = some p →
    F.alive p = true ∧ G.Adj u p ∧ F.root p = F.root u ∧ F.depth u = F.depth p + 1

/-- The set of alive vertices of a forest state. -/
@[expose] def ForestState.aliveSet {V : Type*} (F : ForestState V) : Set V :=
  {v : V | F.alive v = true}

/-- The set of roots of a forest state. -/
@[expose] def ForestState.rootSet {V : Type*} (F : ForestState V) : Set V :=
  {v : V | F.alive v = true ∧ F.parent v = none}

/-- The finset of alive vertices of a forest state on a finite vertex type. -/
def ForestState.aliveFinset {V : Type*} [Fintype V] (F : ForestState V) : Finset V :=
  Finset.univ.filter fun v => F.alive v = true

/-- The finset of roots of a forest state on a finite vertex type. -/
def ForestState.rootFinset {V : Type*} [Fintype V] (F : ForestState V) : Finset V :=
  Finset.univ.filter fun v => F.alive v = true ∧ F.parent v = none

@[simp]
theorem ForestState.mem_aliveFinset {V : Type*} [Fintype V] (F : ForestState V) (v : V) :
    v ∈ F.aliveFinset ↔ F.alive v = true := by
  simp [ForestState.aliveFinset]

@[simp]
theorem ForestState.mem_rootFinset {V : Type*} [Fintype V] (F : ForestState V) (v : V) :
    v ∈ F.rootFinset ↔ F.alive v = true ∧ F.parent v = none := by
  simp [ForestState.rootFinset]

/-- The root of any alive vertex in a valid forest is itself a root (has depth `0` and no parent).
-/
theorem ValidForest.root_parent_none {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {u : V} (hu : F.alive u = true) :
    F.parent (F.root u) = none := by
  generalize hd : F.depth u = d
  induction d generalizing u with
  | zero =>
    have hp : F.parent u = none := (hF.parent_none_iff u hu).2 hd
    rw [hF.root_of_parent_none u hu hp]
    exact hp
  | succ d ih =>
    cases hp : F.parent u with
    | none =>
      have h0 := (hF.parent_none_iff u hu).1 hp
      omega
    | some p =>
      obtain ⟨hp_alive, _, hp_root, hp_depth⟩ := hF.parent_spec u p hu hp
      rw [← hp_root]
      exact ih hp_alive (by omega)

/-- Every alive vertex in a valid forest has distance at most `F.depth u` to `F.root u` in the
induced subgraph on `F.aliveSet`. -/
theorem ValidForest.edist_root_le_depth {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {u : V} (hu : F.alive u = true) :
    (G.induce F.aliveSet).edist ⟨F.root u, hF.root_alive u hu⟩ ⟨u, hu⟩ ≤ F.depth u := by
  generalize hd : F.depth u = d
  induction d generalizing u with
  | zero =>
    have hp : F.parent u = none := (hF.parent_none_iff u hu).2 hd
    have hr : F.root u = u := hF.root_of_parent_none u hu hp
    have hsub : (⟨F.root u, hF.root_alive u hu⟩ : F.aliveSet) = ⟨u, hu⟩ := Subtype.ext hr
    rw [hsub, SimpleGraph.edist_self]
    exact bot_le
  | succ d ih =>
    cases hp : F.parent u with
    | none =>
      have h0 := (hF.parent_none_iff u hu).1 hp
      omega
    | some p =>
      obtain ⟨hp_alive, hadj, hp_root, hp_depth⟩ := hF.parent_spec u p hu hp
      have ihp := ih hp_alive (by omega)
      have hroot_eq : (⟨F.root p, hF.root_alive p hp_alive⟩ : F.aliveSet) =
          ⟨F.root u, hF.root_alive u hu⟩ := Subtype.ext hp_root
      rw [hroot_eq] at ihp
      have hstep : (G.induce F.aliveSet).edist ⟨p, hp_alive⟩ ⟨u, hu⟩ ≤ 1 :=
        le_of_eq ((SimpleGraph.edist_eq_one_iff_adj (G := G.induce F.aliveSet)).2 hadj.symm)
      calc
        (G.induce F.aliveSet).edist ⟨F.root u, hF.root_alive u hu⟩ ⟨u, hu⟩
            ≤ (G.induce F.aliveSet).edist ⟨F.root u, hF.root_alive u hu⟩ ⟨p, hp_alive⟩ +
                (G.induce F.aliveSet).edist ⟨p, hp_alive⟩ ⟨u, hu⟩ :=
              SimpleGraph.edist_triangle
        _ ≤ (d : ℕ∞) + 1 := add_le_add ihp hstep
        _ = ((d + 1 : ℕ) : ℕ∞) := by push_cast; rfl

/-- `IsAncestor F v u` holds when `v` lies on the path from `u` to `F.root u` in `F`. -/
inductive IsAncestor {V : Type*} (F : ForestState V) : V → V → Prop
  | refl {u : V} (hu : F.alive u = true) : IsAncestor F u u
  | step {v u p : V} (hu : F.alive u = true) (hp : F.parent u = some p)
      (h : IsAncestor F v p) : IsAncestor F v u

/-- Basic invariants of the ancestor relation in a valid forest. -/
theorem IsAncestor.spec {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {v u : V} (h : IsAncestor F v u) :
    F.alive v = true ∧ F.alive u = true ∧ F.root v = F.root u ∧ F.depth v ≤ F.depth u := by
  induction h with
  | refl hu => exact ⟨hu, hu, rfl, le_rfl⟩
  | step hu hp _ ih =>
    obtain ⟨_, _, hroot, hdepth⟩ := hF.parent_spec _ _ hu hp
    exact ⟨ih.1, hu, ih.2.2.1.trans hroot, by omega⟩

/-- Transitivity of `IsAncestor`. -/
theorem IsAncestor.trans {V : Type*} {F : ForestState V} {a b c : V}
    (hab : IsAncestor F a b) (hbc : IsAncestor F b c) : IsAncestor F a c := by
  induction hbc with
  | refl _ => exact hab
  | step hu hp _ ih => exact IsAncestor.step hu hp ih

/-- Antisymmetry of `IsAncestor` in a valid forest. -/
theorem IsAncestor.antisymm {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {a b : V} (hab : IsAncestor F a b) (hba : IsAncestor F b a) :
    a = b := by
  cases hab with
  | refl _ => rfl
  | step hu hp h =>
    have h1 := h.spec hF
    have h2 := hba.spec hF
    obtain ⟨_, _, _, hdepth⟩ := hF.parent_spec _ _ hu hp
    omega

/-- In a valid forest, `F.root u` is an ancestor of every alive vertex `u`. -/
theorem ValidForest.root_isAncestor {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {u : V} (hu : F.alive u = true) :
    IsAncestor F (F.root u) u := by
  generalize hd : F.depth u = d
  induction d generalizing u with
  | zero =>
    have hp : F.parent u = none := (hF.parent_none_iff u hu).2 hd
    rw [hF.root_of_parent_none u hu hp]
    exact IsAncestor.refl hu
  | succ d ih =>
    cases hp : F.parent u with
    | none =>
      have h0 := (hF.parent_none_iff u hu).1 hp
      omega
    | some p =>
      obtain ⟨hp_alive, _, hp_root, hp_depth⟩ := hF.parent_spec u p hu hp
      rw [← hp_root]
      exact IsAncestor.step hu hp (ih hp_alive (by omega))

/-- The ancestors of any vertex in a forest are linearly ordered. -/
theorem IsAncestor.total {V : Type*} {F : ForestState V}
    {v₁ v₂ u : V}
    (h₁ : IsAncestor F v₁ u) (h₂ : IsAncestor F v₂ u) :
    IsAncestor F v₁ v₂ ∨ IsAncestor F v₂ v₁ := by
  induction h₁ with
  | refl _ => exact Or.inr h₂
  | @step u p hu hp h₁p ih =>
    cases h₂ with
    | refl _ => exact Or.inl (IsAncestor.step hu hp h₁p)
    | @step _ p' _ hp' h₂p' =>
      have hpp' : p = p' := Option.some.inj (hp.symm.trans hp')
      subst hpp'
      exact ih h₂p'

/-- If `v` is a proper ancestor of `u` and `F.parent u = some p`, then `v` is an ancestor of `p`. -/
theorem IsAncestor.of_ne_parent {V : Type*} {F : ForestState V} {v u p : V}
    (h : IsAncestor F v u) (hne : v ≠ u) (hp : F.parent u = some p) :
    IsAncestor F v p := by
  cases h with
  | refl _ => exact absurd rfl hne
  | step _ hp' h' =>
    have hpp' : p = _ := Option.some.inj (hp.symm.trans hp')
    exact hpp' ▸ h'

/-- If `v` is an ancestor of `u` and `v ≠ u`, then `u` has a parent `p` with `IsAncestor F v p`. -/
theorem IsAncestor.exists_parent {V : Type*} {F : ForestState V} {v u : V}
    (h : IsAncestor F v u) (hne : v ≠ u) :
    ∃ p, F.parent u = some p ∧ IsAncestor F v p := by
  cases h with
  | refl _ => exact absurd rfl hne
  | step _ hp h' => exact ⟨_, hp, h'⟩

/-- Every vertex in `F` has `F.depth v = F.depth u` and `IsAncestor F v u` iff `v = u`. -/
theorem IsAncestor.eq_of_depth_eq {V : Type*} {G : SimpleGraph V} {F : ForestState V}
    (hF : ValidForest G F) {v u : V} (h : IsAncestor F v u) (hd : F.depth v = F.depth u) :
    v = u := by
  cases h with
  | refl _ => rfl
  | step hu hp h' =>
    have hs := h'.spec hF
    obtain ⟨_, _, _, hdepth⟩ := hF.parent_spec _ _ hu hp
    omega

/-- Decidable check for `IsAncestor F v u` by walking up `k` parent steps. -/
def isAncestorFuel {V : Type*} [DecidableEq V] (F : ForestState V) : ℕ → V → V → Bool
  | 0, v, u => F.alive u && decide (v = u)
  | k + 1, v, u =>
    F.alive u &&
      (decide (v = u) ||
        match F.parent u with
        | none => false
        | some p => isAncestorFuel F k v p)

/-- `isAncestorFuel F k v u = true` implies `IsAncestor F v u`. -/
theorem isAncestor_of_isAncestorFuel {V : Type*} [DecidableEq V] {F : ForestState V}
    {k : ℕ} {v u : V} (h : isAncestorFuel F k v u = true) : IsAncestor F v u := by
  induction k generalizing u with
  | zero =>
    simp only [isAncestorFuel, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hu, rfl⟩
    exact IsAncestor.refl hu
  | succ k ih =>
    simp only [isAncestorFuel, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hu, rfl | hpar⟩
    · exact IsAncestor.refl hu
    · cases hp : F.parent u with
      | none => simp [hp] at hpar
      | some p =>
        simp only [hp] at hpar
        exact IsAncestor.step hu hp (ih hpar)

/-- In a valid forest, `IsAncestor F v u` implies `isAncestorFuel F (F.depth u) v u = true`. -/
theorem isAncestorFuel_of_isAncestor {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {F : ForestState V} (hF : ValidForest G F) {v u : V} (h : IsAncestor F v u)
    {k : ℕ} (hk : F.depth u ≤ k) : isAncestorFuel F k v u = true := by
  induction h generalizing k with
  | refl hu =>
    cases k with
    | zero => simp [isAncestorFuel, hu]
    | succ k => simp [isAncestorFuel, hu]
  | @step u p hu hp _ ih =>
    obtain ⟨_, _, _, hdepth⟩ := hF.parent_spec u p hu hp
    cases k with
    | zero => omega
    | succ k =>
      simp only [isAncestorFuel, hu, hp, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (ih (by omega))

/-- The finset of vertices in the subtree rooted at `v` in `F`. -/
noncomputable def subtreeFinset {V : Type*} [Fintype V] (F : ForestState V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u => IsAncestor F v u

@[simp]
theorem mem_subtreeFinset {V : Type*} [Fintype V] (F : ForestState V) (v u : V) :
    u ∈ subtreeFinset F v ↔ IsAncestor F v u := by
  classical
  simp [subtreeFinset]

/-- The finset of vertices in the tree of root `r` in `F`. -/
def treeFinset {V : Type*} [Fintype V] [DecidableEq V] (F : ForestState V) (r : V) : Finset V :=
  Finset.univ.filter fun u => F.alive u = true ∧ F.root u = r

@[simp]
theorem mem_treeFinset {V : Type*} [Fintype V] [DecidableEq V] (F : ForestState V) (r u : V) :
    u ∈ treeFinset F r ↔ F.alive u = true ∧ F.root u = r := by
  simp [treeFinset]

/-- For a root `r` of a valid forest `F`, `subtreeFinset F r = treeFinset F r`. -/
theorem subtreeFinset_eq_treeFinset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : ForestState V} (hF : ValidForest G F) {r : V} (hr : F.alive r = true)
    (hpar : F.parent r = none) : subtreeFinset F r = treeFinset F r := by
  ext u
  rw [mem_subtreeFinset, mem_treeFinset]
  constructor
  · intro h
    have hs := h.spec hF
    exact ⟨hs.2.1, hs.2.2.1.symm.trans (hF.root_of_parent_none r hr hpar)⟩
  · rintro ⟨hu, hru⟩
    rw [← hru]
    exact hF.root_isAncestor hu

/-- The finset of direct children of `u` in `F`. -/
def childrenFinset {V : Type*} [Fintype V] [DecidableEq V] (F : ForestState V) (u : V) : Finset V :=
  Finset.univ.filter fun w => F.alive w = true ∧ F.parent w = some u

@[simp]
theorem mem_childrenFinset {V : Type*} [Fintype V] [DecidableEq V] (F : ForestState V) (u w : V) :
    w ∈ childrenFinset F u ↔ F.alive w = true ∧ F.parent w = some u := by
  simp [childrenFinset]

/-- Every alive vertex `u` has subtree size equal to `1` plus the sum of its children's subtree
sizes. -/
theorem card_subtreeFinset_eq_one_add_sum_children {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : ForestState V} (hF : ValidForest G F) {u : V}
    (hu : F.alive u = true) :
    (subtreeFinset F u).card =
      1 + ∑ w ∈ childrenFinset F u, (subtreeFinset F w).card := by
  classical
  have hdisj : (childrenFinset F u : Set V).PairwiseDisjoint (subtreeFinset F) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_subtreeFinset] at hx₁ hx₂
    rw [Finset.mem_coe, mem_childrenFinset] at hw₁ hw₂
    have hd₁ : F.depth w₁ = F.depth u + 1 := (hF.parent_spec w₁ u hw₁.1 hw₁.2).2.2.2
    have hd₂ : F.depth w₂ = F.depth u + 1 := (hF.parent_spec w₂ u hw₂.1 hw₂.2).2.2.2
    rcases hx₁.total hx₂ with h₁₂ | h₂₁
    · exact hne (h₁₂.eq_of_depth_eq hF (hd₁.trans hd₂.symm))
    · exact hne (h₂₁.eq_of_depth_eq hF (hd₂.trans hd₁.symm)).symm
  have hunion :
      subtreeFinset F u = insert u ((childrenFinset F u).biUnion (subtreeFinset F)) := by
    ext x
    simp only [mem_subtreeFinset, Finset.mem_insert, Finset.mem_biUnion, mem_childrenFinset]
    constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        generalize hd : F.depth x = d
        induction d generalizing x with
        | zero =>
          have hspec := hx.spec hF
          exact absurd (hx.eq_of_depth_eq hF (by omega)) (Ne.symm hxu)
        | succ d ih =>
          obtain ⟨p, hp, hvp⟩ := hx.exists_parent (Ne.symm hxu)
          have hx_alive : F.alive x = true := (hx.spec hF).2.1
          obtain ⟨hp_alive, _, _, hdepth⟩ := hF.parent_spec x p hx_alive hp
          by_cases hpu : p = u
          · subst hpu
            exact ⟨x, ⟨hx_alive, hp⟩, IsAncestor.refl hx_alive⟩
          · obtain ⟨w, hw, hwx⟩ := ih p hvp hpu (by omega)
            exact ⟨w, hw, IsAncestor.step hx_alive hp hwx⟩
    · rintro (rfl | ⟨w, ⟨hw_alive, hw_par⟩, hwx⟩)
      · exact IsAncestor.refl hu
      · exact (IsAncestor.step hw_alive hw_par (IsAncestor.refl hu)).trans hwx
  have hu_not_mem : u ∉ (childrenFinset F u).biUnion (subtreeFinset F) := by
    simp only [Finset.mem_biUnion, mem_childrenFinset, mem_subtreeFinset, not_exists, not_and]
    rintro w ⟨hw_alive, hw_par⟩ hwu
    have hd1 : F.depth w = F.depth u + 1 := (hF.parent_spec w u hw_alive hw_par).2.2.2
    have hd2 : F.depth w ≤ F.depth u := (hwu.spec hF).2.2.2
    omega
  rw [hunion, Finset.card_insert_of_notMem hu_not_mem, Finset.card_biUnion hdisj]
  omega

/-! ### Message-preserving `BroadcastProtocol` combinators and `BitVec` encoding -/

/-- Sequential composition of two endomorphism `BroadcastProtocol`s sharing the same state type `S`
and message type `M`: runs `A` for `t` rounds, then runs `B` on the resulting states. -/
@[expose] def seqEndo {S M : Type*} (A : BroadcastProtocol S S M S) (t : ℕ)
    (B : BroadcastProtocol S S M S) : BroadcastProtocol S S M S where
  init s := s
  send r s := if r < t then A.send r s else B.send (r - t) s
  recv r s ms := if r < t then A.recv r s ms else B.recv (r - t) s ms
  output s := s

/-- For rounds `r ≤ t`, `seqEndo A t B` has the exact same states as `A`. -/
theorem seqEndo_state_le {V S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (A : BroadcastProtocol S S M S) (hA : A.init = id) (t : ℕ)
    (B : BroadcastProtocol S S M S) (x : V → S) {r : ℕ} (hr : r ≤ t) (u : V) :
    (seqEndo A t B).state G x r u = A.state G x r u := by
  induction r generalizing u with
  | zero =>
    simp [BroadcastProtocol.state_zero, seqEndo, hA]
  | succ r ih =>
    have hlt : r < t := by omega
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (if r < t then
        A.recv r ((seqEndo A t B).state G x r u)
          ((G.neighborFinset u).val.map fun w =>
            if r < t then A.send r ((seqEndo A t B).state G x r w)
            else B.send (r - t) ((seqEndo A t B).state G x r w))
      else _) = _
    simp only [hlt, ↓reduceIte, ih (by omega)]

/-- Running `seqEndo A t B` for `t + r` rounds equals running `B` for `r` rounds starting from the
round-`t` state of `A`. -/
theorem seqEndo_state_add {V S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (A : BroadcastProtocol S S M S) (hA : A.init = id) (t : ℕ)
    (B : BroadcastProtocol S S M S) (hB : B.init = id) (x : V → S) (r : ℕ) (u : V) :
    (seqEndo A t B).state G x (t + r) u = B.state G (A.state G x t) r u := by
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero, BroadcastProtocol.state_zero, hB, id]
    exact seqEndo_state_le A hA t B x le_rfl u
  | succ r ih =>
    have hge : ¬ t + r < t := by omega
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (if t + r < t then _ else
        B.recv (t + r - t) ((seqEndo A t B).state G x (t + r) u)
          ((G.neighborFinset u).val.map fun w =>
            if t + r < t then _
            else B.send (t + r - t) ((seqEndo A t B).state G x (t + r) w))) = _
    simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left, ih]

/-- Iterative composition of a sequence of `T`-round endomorphism `BroadcastProtocol`s `P 0, P 1, …`
sharing the same state type `S` and message type `M`. -/
@[expose] def iterEndo {S M : Type*} (P : ℕ → BroadcastProtocol S S M S) (T : ℕ) :
    BroadcastProtocol S S M S where
  init s := s
  send r s := if T = 0 then (P 0).send 0 s else (P (r / T)).send (r % T) s
  recv r s ms := if T = 0 then s else (P (r / T)).recv (r % T) s ms
  output s := s

/-- For `0 < T` and `r ≤ T`, running `iterEndo P T` for `k * T + r` rounds equals running `P k` for
`r` rounds starting from the round-`k * T` state of `iterEndo P T`. -/
theorem iterEndo_state_add {V S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : ℕ → BroadcastProtocol S S M S) (hP : ∀ k, (P k).init = id)
    {T : ℕ} (hT : 0 < T) (x : V → S) (k : ℕ) {r : ℕ} (hr : r ≤ T) (u : V) :
    (iterEndo P T).state G x (k * T + r) u =
      (P k).state G ((iterEndo P T).state G x (k * T)) r u := by
  have hTne : T ≠ 0 := Nat.ne_of_gt hT
  induction r generalizing u with
  | zero =>
    rw [Nat.add_zero, BroadcastProtocol.state_zero, hP k, id]
  | succ r ih =>
    have hlt : r < T := by omega
    have hdiv : (k * T + r) / T = k := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hT, Nat.div_eq_of_lt hlt, zero_add]
    have hmod : (k * T + r) % T = r := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [← Nat.add_assoc, BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change (if T = 0 then _ else
        (P ((k * T + r) / T)).recv ((k * T + r) % T) ((iterEndo P T).state G x (k * T + r) u)
          ((G.neighborFinset u).val.map fun w =>
            if T = 0 then _ else
              (P ((k * T + r) / T)).send ((k * T + r) % T)
                ((iterEndo P T).state G x (k * T + r) w))) = _
    simp only [hTne, ↓reduceIte, hdiv, hmod, ih (by omega)]

/-- One full `T`-round block of `iterEndo P T` advances from round `k * T` to `(k + 1) * T`. -/
theorem iterEndo_state_succ_mul {V S M : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : ℕ → BroadcastProtocol S S M S) (hP : ∀ k, (P k).init = id)
    {T : ℕ} (hT : 0 < T) (x : V → S) (k : ℕ) (u : V) :
    (iterEndo P T).state G x ((k + 1) * T) u =
      (P k).state G ((iterEndo P T).state G x (k * T)) T u := by
  rw [Nat.add_mul, one_mul]
  exact iterEndo_state_add P hP hT x k le_rfl u

/-- Wrap a `BroadcastProtocol` over message type `M` into a bandwidth-bounded `BitVec B`
`BroadcastProtocol` via an encoder `enc : M → BitVec B` and decoder `dec : BitVec B → M`. -/
@[expose] def encodeProtocol {I S M O : Type*} (P : BroadcastProtocol I S M O) (B : ℕ)
    (enc : M → BitVec B) (dec : BitVec B → M) : BroadcastProtocol I S (BitVec B) O where
  init := P.init
  send r s := enc (P.send r s)
  recv r s ms := P.recv r s (ms.map dec)
  output := P.output

/-- If every message sent by `P` during rounds `< r` round-trips through `dec ∘ enc`, then
`encodeProtocol P B enc dec` reaches the exact same state at round `r` as `P`. -/
theorem encodeProtocol_state {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : BroadcastProtocol I S M O) (B : ℕ) (enc : M → BitVec B) (dec : BitVec B → M)
    (x : V → I) {r : ℕ}
    (hrt : ∀ r' < r, ∀ v, dec (enc (P.send r' (P.state G x r' v))) = P.send r' (P.state G x r' v))
    (u : V) :
    (encodeProtocol P B enc dec).state G x r u = P.state G x r u := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have hrt_prev : ∀ r' < r, ∀ v,
        dec (enc (P.send r' (P.state G x r' v))) = P.send r' (P.state G x r' v) :=
      fun r' hr' v => hrt r' (Nat.lt_succ_of_lt hr') v
    rw [BroadcastProtocol.state_succ, BroadcastProtocol.state_succ]
    change P.recv r ((encodeProtocol P B enc dec).state G x r u)
        (((G.neighborFinset u).val.map fun w =>
          enc (P.send r ((encodeProtocol P B enc dec).state G x r w))).map dec) = _
    rw [ih hrt_prev u, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun w _ => ?_
    simp only [Function.comp_apply, ih hrt_prev w]
    exact hrt r (Nat.lt_succ_self r) w

/-- If every message sent by `P` during rounds `< r` round-trips through `dec ∘ enc`, then
`encodeProtocol P B enc dec` produces the exact same output at round `r` as `P`. -/
theorem encodeProtocol_run {V I S M O : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (P : BroadcastProtocol I S M O) (B : ℕ) (enc : M → BitVec B) (dec : BitVec B → M)
    (x : V → I) {r : ℕ}
    (hrt : ∀ r' < r, ∀ v, dec (enc (P.send r' (P.state G x r' v))) = P.send r' (P.state G x r' v))
    (u : V) :
    (encodeProtocol P B enc dec).run G x r u = P.run G x r u := by
  rw [BroadcastProtocol.run, BroadcastProtocol.run, encodeProtocol_state P B enc dec x hrt u]
  rfl

end Papers.arxiv_2210_11784
