module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marisa Gutierrez, Fábio Protti, Silvia B.
   Tondato, "Convex geometries over induced paths with bounded length", arXiv:2203.05588,
   https://arxiv.org/abs/2203.05588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphConvexity.Basic
public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# $l^k$-Convexity, Simplicial Extreme Points, $n$-Gems, and Solved Gems

This module formalizes the foundational graph-convexity definitions and preliminary results of
Gutierrez, Protti, and Tondato, *Convex geometries over induced paths with bounded length*
(`main.tex`, Sections 2 and 4), directly on canonical
`SimpleGraph V` carriers:

1. **$l^k$-intervals (`SimpleGraph.lkInterval`)**:
   For `u, v : V`, `G.lkInterval k u v` consists of `u` and `v` together with every vertex lying
   on some induced path `p : G.Walk u v` of length at most `k`.
2. **$l^k$-convexity (`SimpleGraph.IsLkConvex`, `SimpleGraph.lkConvexity`)**:
   Characterization via bounded-length induced paths, closure under intersections and inclusion
   chains (`SimpleGraph.isConvexityFamily_lkConvexity`), clique convexity, monotonicity in `k`,
   and induced-subgraph transfer (`IsLkConvex.preimage_coe`, `IsLkConvex.image_coe`).
3. **Iterated interval operators, capture, and $l^k$-convex hull (`SimpleGraph.lkStep`,
   `SimpleGraph.lkIterStep`, `SimpleGraph.IsLkCaptured`, `SimpleGraph.lkHull`)**:
   Directed-union presentation `G.lkHull k S = ⋃ j, G.lkIterStep k j S`, equivalence of vertex
   capture with hull membership, and finite-graph stabilization `exists_lkIterStep_eq_lkHull`.
4. **Extreme points, simpliciality, Proposition 1, and $l^k$-convex
   geometries (`SimpleGraph.lkExt`, `SimpleGraph.IsLkConvexGeometry`)**:
   Equivalence between extreme points of an $l^k$-convex set (`2 ≤ k`) and simplicial vertices of
   its induced subgraph (`IsLkConvex.mem_lkExt_iff_isSimplicial`), persistence of simplicial
   vertices across iterated interval steps (`isSimplicial_induce_lkIterStep_imp`), Proposition 1
   (`mem_lkExt_lkHull_isSimplicial` for all `2 ≤ k`, specialized to `k = 2 ∨ k = 3` in
   `mem_lkExt_lkHull_isSimplicial_of_two_or_three`), and bridge to `Set.IsConvexGeometryFamily`.
5. **$n$-gem graphs and solved gems (`SimpleGraph.gemGraph`, `SimpleGraph.gemGraphEmbeddingOfFan`,
   `SimpleGraph.IsSolvedGem`)**:
   Canonical `n`-gem `gemGraph n` on `Option (Fin (n + 1))` with universal apex `none` and induced
   spine `some 0, …, some (Fin.last n)`, connectivity, chordality, simplicial-vertex classification
   for `2 ≤ n`, fan-to-gem induced embeddings, and invariance of `IsSolvedGem` under $l^3$-convex
   induced subgraphs (`IsLkConvex.isSolvedGem_induce_iff`).

## Main declarations

- `SimpleGraph.lkInterval`, `SimpleGraph.IsLkConvex`, `SimpleGraph.lkConvexity`,
  `SimpleGraph.isConvexityFamily_lkConvexity`
- `SimpleGraph.lkStep`, `SimpleGraph.lkIterStep`, `SimpleGraph.IsLkCaptured`,
  `SimpleGraph.lkHull`, `SimpleGraph.lkHull_eq_iUnion_lkIterStep`,
  `SimpleGraph.exists_lkIterStep_eq_lkHull`
- `SimpleGraph.lkExt`, `SimpleGraph.IsLkConvex.mem_lkExt_iff_isSimplicial`,
  `SimpleGraph.isSimplicial_induce_lkIterStep_imp`,
  `SimpleGraph.mem_lkExt_lkHull_isSimplicial`,
  `SimpleGraph.mem_lkExt_lkHull_isSimplicial_of_two_or_three`,
  `SimpleGraph.IsLkConvexGeometry`,
  `SimpleGraph.isLkConvexGeometry_iff_isConvexGeometryFamily`
- `SimpleGraph.gemGraph`, `SimpleGraph.gemGraphSpineEmbedding`,
  `SimpleGraph.gemGraphSpineWalk`, `SimpleGraph.connected_gemGraph`,
  `SimpleGraph.isChordal_gemGraph`, `SimpleGraph.isSimplicial_gemGraph_iff`,
  `SimpleGraph.gemGraphEmbeddingOfFan`, `SimpleGraph.IsSolvedGem`,
  `SimpleGraph.IsLkConvex.isSolvedGem_induce_iff`

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{sec:prelim}`, lines 162–181, Figure `\label{fig0}`):
    `SimpleGraph.gemGraph`, `SimpleGraph.isUniversal_gemGraph_none`,
    `SimpleGraph.gemGraphSpineEmbedding`, `SimpleGraph.gemGraphSpineWalk`,
    `SimpleGraph.connected_gemGraph`, `SimpleGraph.isChordal_gemGraph`,
    `SimpleGraph.isSimplicial_gemGraph_iff`, `SimpleGraph.gemGraphEmbeddingOfFan`.
  - Section 2 (`\label{sec:prelim}`, lines 183–196 & 201):
    `SimpleGraph.lkInterval`, `SimpleGraph.IsLkConvex`, `SimpleGraph.lkConvexity`,
    `SimpleGraph.isConvexityFamily_lkConvexity`, `SimpleGraph.lkStep`,
    `SimpleGraph.lkIterStep`, `SimpleGraph.IsLkCaptured`, `SimpleGraph.lkHull`,
    `SimpleGraph.lkHull_eq_iUnion_lkIterStep`, `SimpleGraph.exists_lkIterStep_eq_lkHull`,
    `SimpleGraph.lkExt`, `SimpleGraph.IsLkConvex.mem_lkExt_iff_isSimplicial`,
    `SimpleGraph.isSimplicial_induce_lkIterStep_imp`, `SimpleGraph.IsLkConvexGeometry`,
    `SimpleGraph.isLkConvexGeometry_iff_isConvexGeometryFamily`.
  - Proposition 1 (`\label{prop:simplicial}`, lines 197–199):
    `SimpleGraph.mem_lkExt_lkHull_isSimplicial` (`GENERALIZES` `k ∈ {2, 3}` to all `2 ≤ k`),
    `SimpleGraph.mem_lkExt_lkHull_isSimplicial_of_two_or_three`.
  - Section 4 (lines 294–297):
    `SimpleGraph.IsSolvedGem`, `SimpleGraph.IsLkConvex.isSolvedGem_induce_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. $l^k$-Intervals -/

section LkInterval

variable {V : Type*} {G : SimpleGraph V}

/-- The *$l^k$-interval* `G.lkInterval k u v` between `u` and `v` in `G` consists of `u` and `v`
together with all vertices lying on some induced path between `u` and `v` in `G` of length at most
`k`. -/
def lkInterval (G : SimpleGraph V) (k : ℕ) (u v : V) : Set V :=
  {u, v} ∪ {w : V | ∃ p : G.Walk u v, p.IsInducedPath ∧ p.length ≤ k ∧ w ∈ p.support}

/-- Definitional equality for `SimpleGraph.lkInterval`. -/
theorem lkInterval_def (G : SimpleGraph V) (k : ℕ) (u v : V) :
    G.lkInterval k u v =
      {u, v} ∪ {w : V | ∃ p : G.Walk u v, p.IsInducedPath ∧ p.length ≤ k ∧ w ∈ p.support} :=
  rfl

@[simp, grind =]
theorem mem_lkInterval_iff {k : ℕ} {u v w : V} :
    w ∈ G.lkInterval k u v ↔
      w = u ∨ w = v ∨ ∃ p : G.Walk u v, p.IsInducedPath ∧ p.length ≤ k ∧ w ∈ p.support := by
  simp only [lkInterval, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, or_assoc]

/-- The left endpoint `u` always belongs to `G.lkInterval k u v`. -/
theorem left_mem_lkInterval (G : SimpleGraph V) (k : ℕ) (u v : V) :
    u ∈ G.lkInterval k u v :=
  mem_lkInterval_iff.mpr (.inl rfl)

/-- The right endpoint `v` always belongs to `G.lkInterval k u v`. -/
theorem right_mem_lkInterval (G : SimpleGraph V) (k : ℕ) (u v : V) :
    v ∈ G.lkInterval k u v :=
  mem_lkInterval_iff.mpr (.inr (.inl rfl))

/-- Both endpoints `{u, v}` lie inside `G.lkInterval k u v`. -/
theorem pair_subset_lkInterval (G : SimpleGraph V) (k : ℕ) (u v : V) :
    {u, v} ⊆ G.lkInterval k u v :=
  Set.subset_union_left

/-- Every vertex on an induced path `p : G.Walk u v` of length at most `k` belongs to
`G.lkInterval k u v`. -/
theorem mem_lkInterval_of_isInducedPath {k : ℕ} {u v w : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (hlen : p.length ≤ k) (hw : w ∈ p.support) :
    w ∈ G.lkInterval k u v :=
  mem_lkInterval_iff.mpr (.inr (.inr ⟨p, hp, hlen, hw⟩))

@[simp]
theorem lkInterval_self (G : SimpleGraph V) (k : ℕ) (u : V) :
    G.lkInterval k u u = {u} := by
  ext w
  rw [mem_lkInterval_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ .inl h⟩
  rintro (rfl | rfl | ⟨p, hp, -, hw⟩)
  · rfl
  · rfl
  · cases p with
    | nil => simpa using hw
    | cons hadj q =>
      exact (((Walk.cons_isPath_iff hadj q).mp hp.isPath).2 q.end_mem_support).elim

/-- Symmetry of $l^k$-intervals in their endpoints. -/
theorem lkInterval_comm (G : SimpleGraph V) (k : ℕ) (u v : V) :
    G.lkInterval k u v = G.lkInterval k v u := by
  have aux {a b : V} : G.lkInterval k a b ⊆ G.lkInterval k b a := by
    intro w hw
    rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, hp, hlen, hw⟩
    · exact G.right_mem_lkInterval k b w
    · exact G.left_mem_lkInterval k w a
    · exact mem_lkInterval_of_isInducedPath hp.reverse (by simpa using hlen) (by simpa using hw)
  exact Set.Subset.antisymm aux aux

/-- Monotonicity of `SimpleGraph.lkInterval` in the length bound `k`. -/
@[gcongr]
theorem lkInterval_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u v : V} :
    G.lkInterval k₁ u v ⊆ G.lkInterval k₂ u v := by
  intro w hw
  rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, hp, hlen, hw⟩
  · exact G.left_mem_lkInterval k₂ w v
  · exact G.right_mem_lkInterval k₂ u w
  · exact mem_lkInterval_of_isInducedPath hp (hlen.trans hk) hw

/-- For adjacent vertices `G.Adj u v`, every induced path from `u` to `v` is the single edge `u-v`,
so `G.lkInterval k u v = {u, v}`. -/
theorem Adj.lkInterval_eq {k : ℕ} {u v : V} (hadj : G.Adj u v) :
    G.lkInterval k u v = {u, v} := by
  apply Set.Subset.antisymm _ (G.pair_subset_lkInterval k u v)
  intro w hw
  rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, hp, -, hw⟩
  · exact Set.mem_insert w {v}
  · exact Set.mem_insert_of_mem u (Set.mem_singleton w)
  · rw [hp.support_eq_of_adj hadj] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Set.mem_insert w {v}
    · exact Set.mem_insert_of_mem u (Set.mem_singleton w)

/-- If every induced path between `u` and `v` has length strictly greater than `k`, then
`G.lkInterval k u v = {u, v}`. -/
theorem lkInterval_eq_pair_of_forall_gt {k : ℕ} {u v : V}
    (h : ∀ p : G.Walk u v, p.IsInducedPath → k < p.length) :
    G.lkInterval k u v = {u, v} := by
  apply Set.Subset.antisymm _ (G.pair_subset_lkInterval k u v)
  intro w hw
  rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, hp, hlen, -⟩
  · exact Set.mem_insert w {v}
  · exact Set.mem_insert_of_mem u (Set.mem_singleton w)
  · exact (Nat.not_lt.mpr hlen (h p hp)).elim

/-- For reachable vertices `u, v` at distance strictly greater than `k`, no induced path between
`u` and `v` has length at most `k`, so `G.lkInterval k u v = {u, v}`. -/
theorem Reachable.lkInterval_eq_pair_of_lt_dist {k : ℕ} {u v : V} (hr : G.Reachable u v)
    (hdist : k < G.dist u v) :
    G.lkInterval k u v = {u, v} := by
  refine lkInterval_eq_pair_of_forall_gt fun p _ ↦ ?_
  have hk_edist : (k : ℕ∞) < G.edist u v := hr.coe_dist_eq_edist ▸ Nat.cast_lt.mpr hdist
  exact Nat.cast_lt.mp (hk_edist.trans_le (edist_le p))

end LkInterval

/-! ### 2. $l^k$-Convexity and Graph Convexity Space -/

section LkConvexity

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `S : Set V` is *$l^k$-convex* in `G` if `G.lkInterval k u v ⊆ S` for every pair of
vertices `u, v ∈ S`. -/
def IsLkConvex (G : SimpleGraph V) (k : ℕ) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.lkInterval k u v ⊆ S

/-- Definitional equality for `SimpleGraph.IsLkConvex`. -/
theorem isLkConvex_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsLkConvex k S = (∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.lkInterval k u v ⊆ S) :=
  rfl

-- `@[simp]` omitted on `isLkConvex_iff` so `isLkConvex_empty`, `isLkConvex_univ`, and
-- `isLkConvex_singleton` stay in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsLkConvex`. -/
@[grind =]
theorem isLkConvex_iff {k : ℕ} {S : Set V} :
    G.IsLkConvex k S ↔ ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → G.lkInterval k u v ⊆ S :=
  Iff.rfl

/-- Characterization of `SimpleGraph.IsLkConvex` directly in terms of induced paths of length at
most `k`. -/
theorem isLkConvex_iff_forall_isInducedPath {k : ℕ} {S : Set V} :
    G.IsLkConvex k S ↔
      ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ ⦃p : G.Walk u v⦄,
        p.IsInducedPath → p.length ≤ k → ∀ w ∈ p.support, w ∈ S := by
  refine ⟨fun hS u v hu hv p hp hlen w hw ↦ hS hu hv (mem_lkInterval_of_isInducedPath hp hlen hw),
    fun h u v hu hv w hw ↦ ?_⟩
  rcases mem_lkInterval_iff.mp hw with rfl | rfl | ⟨p, hp, hlen, hw⟩
  · exact hu
  · exact hv
  · exact h hu hv hp hlen w hw

@[simp]
theorem isLkConvex_empty (G : SimpleGraph V) (k : ℕ) : G.IsLkConvex k ∅ :=
  fun _ _ hu ↦ hu.elim

@[simp]
theorem isLkConvex_univ (G : SimpleGraph V) (k : ℕ) : G.IsLkConvex k Set.univ :=
  fun _ _ _ _ _ _ ↦ Set.mem_univ _

/-- Every clique `S` in `G` is $l^k$-convex for every `k`. -/
theorem IsClique.isLkConvex {k : ℕ} {S : Set V} (hcl : G.IsClique S) : G.IsLkConvex k S := by
  intro u v hu hv w hw
  by_cases huv : u = v
  · subst huv
    rw [lkInterval_self, Set.mem_singleton_iff] at hw
    exact hw ▸ hu
  · rw [(hcl hu hv huv).lkInterval_eq] at hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv

@[simp]
theorem isLkConvex_singleton (G : SimpleGraph V) (k : ℕ) (u : V) : G.IsLkConvex k {u} :=
  (G.isClique_singleton u).isLkConvex

/-- Binary intersections of $l^k$-convex sets are $l^k$-convex. -/
theorem IsLkConvex.inter {k : ℕ} {S T : Set V} (hS : G.IsLkConvex k S) (hT : G.IsLkConvex k T) :
    G.IsLkConvex k (S ∩ T) :=
  fun _ _ ⟨huS, huT⟩ ⟨hvS, hvT⟩ _ hw ↦ ⟨hS huS hvS hw, hT huT hvT hw⟩

/-- Antitonicity of `SimpleGraph.IsLkConvex` in `k`: if `k₁ ≤ k₂`, every $l^{k₂}$-convex set is
$l^{k₁}$-convex. -/
theorem isLkConvex_anti_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {S : Set V} (hS : G.IsLkConvex k₂ S) :
    G.IsLkConvex k₁ S :=
  fun _ _ hu hv ↦ (lkInterval_mono_k hk).trans (hS hu hv)

/-- Restricting an $l^k$-convex set `T` of `G` to any induced subgraph `G.induce S` yields an
$l^k$-convex set `(↑) ⁻¹' T` in `G.induce S`. -/
theorem IsLkConvex.preimage_coe {k : ℕ} {S T : Set V} (hT : G.IsLkConvex k T) :
    (G.induce S).IsLkConvex k ((↑) ⁻¹' T) := by
  rw [isLkConvex_iff_forall_isInducedPath] at hT ⊢
  intro u v hu hv p hp hlen w hw
  have hmem : (w : V) ∈ (p.map (Embedding.induce S).toHom).support := by
    rw [Walk.support_map]
    exact List.mem_map_of_mem hw
  have hp_len : (p.map (Embedding.induce S).toHom).length ≤ k := by
    rw [Walk.length_map]
    exact hlen
  exact hT hu hv (hp.map_embedding (Embedding.induce S)) hp_len (w : V) hmem

/-- Pushing an $l^k$-convex subset `U` of an $l^k$-convex induced subgraph `G.induce S` forward to
`G` yields an $l^k$-convex subset `(↑) '' U` of `G`. -/
theorem IsLkConvex.image_coe {k : ℕ} {S : Set V} (hS : G.IsLkConvex k S) {U : Set S}
    (hU : (G.induce S).IsLkConvex k U) :
    G.IsLkConvex k ((↑) '' U) := by
  rw [isLkConvex_iff_forall_isInducedPath] at hS hU ⊢
  rintro _ _ ⟨u, huU, rfl⟩ ⟨v, hvU, rfl⟩ p hp hlen w hw
  have hs : ∀ z ∈ p.support, z ∈ S := fun z hz ↦ hS u.2 v.2 hp hlen z hz
  let pS : (G.induce S).Walk u v := p.induce S hs
  have hpS_map : pS.map (Embedding.induce S).toHom = p := Walk.map_induce p hs
  have hpS_len : pS.length ≤ k := by
    have h1 := congrArg Walk.length hpS_map
    rw [Walk.length_map] at h1
    exact h1.trans_le hlen
  have hw_map : w ∈ (pS.map (Embedding.induce S).toHom).support := hpS_map.symm ▸ hw
  rw [Walk.support_map, List.mem_map] at hw_map
  obtain ⟨w₀, hw₀, rfl⟩ := hw_map
  exact ⟨w₀, hU huU hvU (hp.induce hs) hpS_len w₀ hw₀, rfl⟩

/-- The *$l^k$-convexity* `G.lkConvexity k` on `V`, consisting of all $l^k$-convex subsets of
`G`. -/
def lkConvexity (G : SimpleGraph V) (k : ℕ) : Set (Set V) :=
  {S : Set V | G.IsLkConvex k S}

/-- Definitional equality for `SimpleGraph.lkConvexity`. -/
theorem lkConvexity_def (G : SimpleGraph V) (k : ℕ) :
    G.lkConvexity k = {S : Set V | G.IsLkConvex k S} :=
  rfl

@[simp, grind =]
theorem mem_lkConvexity_iff {k : ℕ} {S : Set V} :
    S ∈ G.lkConvexity k ↔ G.IsLkConvex k S :=
  Iff.rfl

/-- Unconditionally on any vertex type `V`, the family `G.lkConvexity k` of $l^k$-convex sets is an
abstract convexity family (`Set.IsConvexityFamily`). -/
theorem isConvexityFamily_lkConvexity (G : SimpleGraph V) (k : ℕ) :
    Set.IsConvexityFamily (G.lkConvexity k) := by
  rw [Set.isConvexityFamily_iff]
  refine ⟨G.isLkConvex_empty k, G.isLkConvex_univ k, fun D _ hDC ↦ ?_, fun D _ hDC hch ↦ ?_⟩
  · rw [mem_lkConvexity_iff]
    intro u v hu hv w hw
    exact Set.mem_sInter.mpr fun T hTD ↦ hDC hTD (Set.mem_sInter.mp hu T hTD)
      (Set.mem_sInter.mp hv T hTD) hw
  · rw [mem_lkConvexity_iff]
    intro u v hu hv w hw
    obtain ⟨A, hAD, huA⟩ := Set.mem_sUnion.mp hu
    obtain ⟨B, hBD, hvB⟩ := Set.mem_sUnion.mp hv
    rcases hch.total hAD hBD with hAB | hBA
    · exact Set.mem_sUnion_of_mem (hDC hBD (hAB huA) hvB hw) hBD
    · exact Set.mem_sUnion_of_mem (hDC hAD huA (hBA hvB) hw) hAD

end LkConvexity

/-! ### 3. Iterated Interval Operators, Capture, and $l^k$-Convex Hull -/

section LkHull

variable {V : Type*} {G : SimpleGraph V}

/-- The one-step $l^k$-interval operator `I_{l^k}[W] = ⋃ u ∈ W, ⋃ v ∈ W, G.lkInterval k u v`. -/
def lkStep (G : SimpleGraph V) (k : ℕ) (W : Set V) : Set V :=
  ⋃ u ∈ W, ⋃ v ∈ W, G.lkInterval k u v

/-- Definitional equality for `SimpleGraph.lkStep`. -/
theorem lkStep_def (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    G.lkStep k W = ⋃ u ∈ W, ⋃ v ∈ W, G.lkInterval k u v :=
  rfl

@[simp, grind =]
theorem mem_lkStep_iff {k : ℕ} {W : Set V} {x : V} :
    x ∈ G.lkStep k W ↔ ∃ u ∈ W, ∃ v ∈ W, x ∈ G.lkInterval k u v := by
  simp [lkStep]

/-- Extensivity of the one-step $l^k$-interval operator: `W ⊆ G.lkStep k W`. -/
theorem subset_lkStep (G : SimpleGraph V) (k : ℕ) (W : Set V) : W ⊆ G.lkStep k W :=
  fun u hu ↦ mem_lkStep_iff.mpr ⟨u, hu, u, hu, G.left_mem_lkInterval k u u⟩

/-- Monotonicity of `SimpleGraph.lkStep` with respect to set inclusion. -/
@[gcongr]
theorem lkStep_mono {k : ℕ} {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) :
    G.lkStep k W₁ ⊆ G.lkStep k W₂ :=
  fun _ hx ↦
    let ⟨u, hu, v, hv, hxuv⟩ := mem_lkStep_iff.mp hx
    mem_lkStep_iff.mpr ⟨u, h hu, v, h hv, hxuv⟩

@[simp]
theorem lkStep_empty (G : SimpleGraph V) (k : ℕ) : G.lkStep k ∅ = ∅ := by
  ext x
  simp

@[simp]
theorem lkStep_univ (G : SimpleGraph V) (k : ℕ) : G.lkStep k Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (G.subset_lkStep k Set.univ)

/-- Fixed-point characterization of $l^k$-convexity: `G.IsLkConvex k S ↔ G.lkStep k S = S`. -/
theorem isLkConvex_iff_lkStep_eq {k : ℕ} {S : Set V} :
    G.IsLkConvex k S ↔ G.lkStep k S = S := by
  refine ⟨fun hS ↦ Set.Subset.antisymm ?_ (G.subset_lkStep k S),
    fun hEq u v hu hv x hx ↦ hEq ▸ mem_lkStep_iff.mpr ⟨u, hu, v, hv, hx⟩⟩
  intro x hx
  obtain ⟨u, hu, v, hv, hxuv⟩ := mem_lkStep_iff.mp hx
  exact hS hu hv hxuv

/-- Every $l^k$-convex set is fixed by `SimpleGraph.lkStep`. -/
theorem IsLkConvex.lkStep_eq {k : ℕ} {S : Set V} (hS : G.IsLkConvex k S) :
    G.lkStep k S = S :=
  isLkConvex_iff_lkStep_eq.mp hS

/-- The `j`-fold iterated $l^k$-interval operator `I^j_{l^k}[W]`, defined recursively by
`I^0_{l^k}[W] = W` and `I^{j+1}_{l^k}[W] = I_{l^k}[I^j_{l^k}[W]]`. -/
def lkIterStep (G : SimpleGraph V) (k : ℕ) : ℕ → Set V → Set V
  | 0, W => W
  | j + 1, W => G.lkStep k (G.lkIterStep k j W)

@[simp, grind =]
theorem lkIterStep_zero (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    G.lkIterStep k 0 W = W :=
  rfl

@[simp, grind =]
theorem lkIterStep_succ (G : SimpleGraph V) (k j : ℕ) (W : Set V) :
    G.lkIterStep k (j + 1) W = G.lkStep k (G.lkIterStep k j W) :=
  rfl

-- `@[simp]` omitted on `lkIterStep_one` because `lkIterStep_succ` + `lkIterStep_zero` already
-- simplify `G.lkIterStep k 1 W` to `G.lkStep k W` (`simpNF`).
theorem lkIterStep_one (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    G.lkIterStep k 1 W = G.lkStep k W :=
  rfl

/-- Extensivity of `SimpleGraph.lkIterStep`: `W ⊆ G.lkIterStep k j W` for every `j`. -/
theorem subset_lkIterStep (G : SimpleGraph V) (k j : ℕ) (W : Set V) :
    W ⊆ G.lkIterStep k j W := by
  induction j with
  | zero => exact Set.Subset.rfl
  | succ j ih => exact ih.trans (G.subset_lkStep k _)

/-- Monotonicity of `SimpleGraph.lkIterStep` in the iteration count `j`. -/
@[gcongr]
theorem lkIterStep_mono_step {k j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) {W : Set V} :
    G.lkIterStep k j₁ W ⊆ G.lkIterStep k j₂ W :=
  Nat.le_induction Set.Subset.rfl (fun _ _ ih ↦ ih.trans (G.subset_lkStep k _)) j₂ hj

/-- Monotonicity of `SimpleGraph.lkIterStep` in the seed set `W`. -/
@[gcongr]
theorem lkIterStep_mono {k j : ℕ} {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) :
    G.lkIterStep k j W₁ ⊆ G.lkIterStep k j W₂ := by
  induction j with
  | zero => exact h
  | succ _ ih => exact G.lkStep_mono ih

/-- Addition law for iterated $l^k$-interval steps. -/
theorem lkIterStep_add (G : SimpleGraph V) (k i j : ℕ) (W : Set V) :
    G.lkIterStep k (i + j) W = G.lkIterStep k i (G.lkIterStep k j W) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add, lkIterStep_succ, lkIterStep_succ, ih]

@[simp]
theorem lkIterStep_empty (G : SimpleGraph V) (k j : ℕ) :
    G.lkIterStep k j ∅ = ∅ := by
  induction j with
  | zero => rfl
  | succ _ ih => simp [ih]

@[simp]
theorem lkIterStep_univ (G : SimpleGraph V) (k j : ℕ) :
    G.lkIterStep k j Set.univ = Set.univ := by
  induction j with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Every $l^k$-convex set is fixed by all iterates `SimpleGraph.lkIterStep`. -/
theorem IsLkConvex.lkIterStep_eq {k : ℕ} {S : Set V} (hS : G.IsLkConvex k S) (j : ℕ) :
    G.lkIterStep k j S = S := by
  induction j with
  | zero => rfl
  | succ _ ih => rw [lkIterStep_succ, ih, hS.lkStep_eq]

/-- A vertex `x : V` is *captured* by `W : Set V` under $l^k$-intervals if `x ∈ G.lkIterStep k j W`
for some iteration `j ≥ 0`. -/
def IsLkCaptured (G : SimpleGraph V) (k : ℕ) (W : Set V) (x : V) : Prop :=
  ∃ j : ℕ, x ∈ G.lkIterStep k j W

/-- Definitional equality for `SimpleGraph.IsLkCaptured`. -/
theorem isLkCaptured_def (G : SimpleGraph V) (k : ℕ) (W : Set V) (x : V) :
    G.IsLkCaptured k W x = (∃ j : ℕ, x ∈ G.lkIterStep k j W) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsLkCaptured`. -/
@[grind =]
theorem isLkCaptured_iff {k : ℕ} {W : Set V} {x : V} :
    G.IsLkCaptured k W x ↔ ∃ j : ℕ, x ∈ G.lkIterStep k j W :=
  Iff.rfl

/-- Every vertex of `W` is captured by `W` in `0` steps. -/
theorem IsLkCaptured.of_mem {k : ℕ} {W : Set V} {x : V} (hx : x ∈ W) :
    G.IsLkCaptured k W x :=
  ⟨0, hx⟩

/-- Monotonicity of `SimpleGraph.IsLkCaptured` in the capturing set `W`. -/
theorem IsLkCaptured.mono {k : ℕ} {W₁ W₂ : Set V} (h : W₁ ⊆ W₂) {x : V}
    (hx : G.IsLkCaptured k W₁ x) : G.IsLkCaptured k W₂ x :=
  let ⟨j, hj⟩ := hx
  ⟨j, G.lkIterStep_mono h hj⟩

/-- The *$l^k$-convex hull* `G.lkHull k S` of `S : Set V` in `G`, defined as the abstract convex
hull `Set.convexityHull (G.lkConvexity k) S`. -/
def lkHull (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set V :=
  Set.convexityHull (G.lkConvexity k) S

/-- Definitional equality for `SimpleGraph.lkHull`. -/
theorem lkHull_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.lkHull k S = Set.convexityHull (G.lkConvexity k) S :=
  rfl

/-- Membership characterization for `SimpleGraph.lkHull`: `x ∈ G.lkHull k S` iff `x` belongs to
every $l^k$-convex subset `T` of `G` containing `S`. -/
theorem mem_lkHull_iff {k : ℕ} {S : Set V} {x : V} :
    x ∈ G.lkHull k S ↔ ∀ ⦃T : Set V⦄, G.IsLkConvex k T → S ⊆ T → x ∈ T := by
  rw [lkHull_def, Set.mem_convexityHull_iff]
  simp only [mem_lkConvexity_iff]

/-- Extensivity of `SimpleGraph.lkHull`: `S ⊆ G.lkHull k S`. -/
theorem subset_lkHull (G : SimpleGraph V) (k : ℕ) (S : Set V) : S ⊆ G.lkHull k S :=
  Set.subset_convexityHull (G.lkConvexity k) S

/-- Minimality of `SimpleGraph.lkHull`: if `S ⊆ T` and `G.IsLkConvex k T`, then
`G.lkHull k S ⊆ T`. -/
theorem lkHull_min {k : ℕ} {S T : Set V} (hST : S ⊆ T) (hT : G.IsLkConvex k T) :
    G.lkHull k S ⊆ T :=
  Set.convexityHull_min hST hT

/-- Monotonicity of `SimpleGraph.lkHull` with respect to set inclusion. -/
@[gcongr]
theorem lkHull_mono {k : ℕ} {S T : Set V} (hST : S ⊆ T) :
    G.lkHull k S ⊆ G.lkHull k T :=
  Set.convexityHull_mono hST

/-- For every subset `S : Set V`, `G.lkHull k S` is $l^k$-convex in `G`. -/
theorem isLkConvex_lkHull (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.IsLkConvex k (G.lkHull k S) :=
  Set.convexityHull_mem (G.isConvexityFamily_lkConvexity k) S

/-- Every $l^k$-convex set equals its own $l^k$-convex hull. -/
theorem IsLkConvex.lkHull_eq {k : ℕ} {S : Set V} (hS : G.IsLkConvex k S) :
    G.lkHull k S = S :=
  Set.convexityHull_eq_self hS

/-- A subset `S` equals `G.lkHull k S` if and only if `S` is $l^k$-convex in `G`. -/
theorem lkHull_eq_self_iff {k : ℕ} {S : Set V} :
    G.lkHull k S = S ↔ G.IsLkConvex k S :=
  Set.convexityHull_eq_self_iff (G.isConvexityFamily_lkConvexity k)

@[simp]
theorem lkHull_empty (G : SimpleGraph V) (k : ℕ) : G.lkHull k ∅ = ∅ :=
  Set.convexityHull_empty (G.isLkConvex_empty k)

@[simp]
theorem lkHull_univ (G : SimpleGraph V) (k : ℕ) : G.lkHull k Set.univ = Set.univ :=
  Set.convexityHull_univ (G.lkConvexity k)

@[simp]
theorem lkHull_idem (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.lkHull k (G.lkHull k S) = G.lkHull k S :=
  Set.convexityHull_idem (G.isConvexityFamily_lkConvexity k) S

/-- The one-step $l^k$-interval expansion of `S` lies inside `G.lkHull k S`. -/
theorem lkStep_subset_lkHull (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.lkStep k S ⊆ G.lkHull k S :=
  (G.lkStep_mono (G.subset_lkHull k S)).trans (G.isLkConvex_lkHull k S).lkStep_eq.subset

/-- Every iterate `G.lkIterStep k j S` lies inside `G.lkHull k S`. -/
theorem lkIterStep_subset_lkHull (G : SimpleGraph V) (k j : ℕ) (S : Set V) :
    G.lkIterStep k j S ⊆ G.lkHull k S :=
  (G.lkIterStep_mono (G.subset_lkHull k S)).trans
    ((G.isLkConvex_lkHull k S).lkIterStep_eq j).subset

/-- Unconditional directed-union presentation of the $l^k$-convex hull:
`G.lkHull k S = ⋃ j : ℕ, G.lkIterStep k j S`. -/
theorem lkHull_eq_iUnion_lkIterStep (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.lkHull k S = ⋃ j : ℕ, G.lkIterStep k j S := by
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (G.lkIterStep_subset_lkHull k · S))
  refine lkHull_min (Set.subset_iUnion (G.lkIterStep k · S) 0) ?_
  intro u v hu hv w hw
  obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp hu
  obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp hv
  let m := max j₁ j₂
  have hu_m : u ∈ G.lkIterStep k m S := lkIterStep_mono_step (le_max_left j₁ j₂) hj₁
  have hv_m : v ∈ G.lkIterStep k m S := lkIterStep_mono_step (le_max_right j₁ j₂) hj₂
  exact Set.mem_iUnion.mpr ⟨m + 1, mem_lkStep_iff.mpr ⟨u, hu_m, v, hv_m, hw⟩⟩

/-- A vertex `x` is captured by `W` in finitely many $l^k$-interval steps if and only if
`x ∈ G.lkHull k W`. -/
@[grind =]
theorem isLkCaptured_iff_mem_lkHull {k : ℕ} {W : Set V} {x : V} :
    G.IsLkCaptured k W x ↔ x ∈ G.lkHull k W := by
  rw [isLkCaptured_iff, lkHull_eq_iUnion_lkIterStep, Set.mem_iUnion]

/-- On a finite vertex type `V`, the ascending chain `j ↦ G.lkIterStep k j S` stabilizes at some
index `j` where `G.lkIterStep k j S = G.lkIterStep k (j + 1) S` and
`G.lkHull k S = G.lkIterStep k j S`. -/
theorem exists_lkIterStep_eq_lkHull [Finite V] (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    ∃ j : ℕ, G.lkIterStep k j S = G.lkIterStep k (j + 1) S ∧
      G.lkHull k S = G.lkIterStep k j S := by
  let D : Set (Set V) := Set.range (fun j : ℕ ↦ G.lkIterStep k j S)
  have hDne : D.Nonempty := ⟨S, 0, rfl⟩
  obtain ⟨M, ⟨j, rfl⟩, hMmax⟩ := D.toFinite.exists_maximal hDne
  have hfix : G.lkIterStep k j S = G.lkIterStep k (j + 1) S :=
    Set.Subset.antisymm (G.subset_lkStep k _) (hMmax ⟨j + 1, rfl⟩ (G.subset_lkStep k _))
  have hconv : G.IsLkConvex k (G.lkIterStep k j S) :=
    isLkConvex_iff_lkStep_eq.mpr hfix.symm
  refine ⟨j, hfix, Set.Subset.antisymm ?_ (G.lkIterStep_subset_lkHull k j S)⟩
  exact lkHull_min (G.subset_lkIterStep k j S) hconv

end LkHull

/-! ### 4. Extreme Points, Simplicial Characterization, Proposition 1, and $l^k$-Convex
Geometries -/

section LkExtAndGeometries

variable {V : Type*} {G : SimpleGraph V}

/-- The set of *$l^k$-extreme points* `G.lkExt k S` of `S : Set V`, defined as
`Set.convexityExt (G.lkConvexity k) S = {x ∈ S | G.IsLkConvex k (S \ {x})}`. -/
def lkExt (G : SimpleGraph V) (k : ℕ) (S : Set V) : Set V :=
  Set.convexityExt (G.lkConvexity k) S

/-- Definitional equality for `SimpleGraph.lkExt`. -/
theorem lkExt_def (G : SimpleGraph V) (k : ℕ) (S : Set V) :
    G.lkExt k S = Set.convexityExt (G.lkConvexity k) S :=
  rfl

@[simp, grind =]
theorem mem_lkExt_iff {k : ℕ} {S : Set V} {x : V} :
    x ∈ G.lkExt k S ↔ x ∈ S ∧ G.IsLkConvex k (S \ {x}) := by
  rw [lkExt_def, Set.mem_convexityExt_iff, mem_lkConvexity_iff]

/-- Every $l^k$-extreme point of `S` belongs to `S`. -/
theorem lkExt_subset (G : SimpleGraph V) (k : ℕ) (S : Set V) : G.lkExt k S ⊆ S :=
  Set.convexityExt_subset (G.lkConvexity k) S

@[simp]
theorem lkExt_empty (G : SimpleGraph V) (k : ℕ) : G.lkExt k ∅ = ∅ :=
  Set.convexityExt_empty (G.lkConvexity k)

/-- Every $l^k$-extreme point of `G.lkHull k W` belongs to `W`. -/
theorem lkExt_lkHull_subset (G : SimpleGraph V) (k : ℕ) (W : Set V) :
    G.lkExt k (G.lkHull k W) ⊆ W :=
  Set.convexityExt_convexityHull_subset (G.lkConvexity k) W

/-- Simpliciality restricts monotonically to smaller induced subgraphs containing the vertex. -/
theorem IsSimplicial.induce_mono {S T : Set V} (hST : S ⊆ T) {x : V} (hx : x ∈ S)
    (h : (G.induce T).IsSimplicial ⟨x, hST hx⟩) :
    (G.induce S).IsSimplicial ⟨x, hx⟩ := by
  rw [isSimplicial_iff] at h ⊢
  intro a ha b hb hne
  exact h (x := ⟨a.1, hST a.2⟩) ha (y := ⟨b.1, hST b.2⟩) hb
    (fun heq ↦ hne (Subtype.ext (congrArg (Subtype.val : ↥T → V) heq)))

/-- Simpliciality in `G` restricts to any induced subgraph `G.induce S` containing `x`. -/
theorem IsSimplicial.induce {S : Set V} {x : V} (hx : x ∈ S) (h : G.IsSimplicial x) :
    (G.induce S).IsSimplicial ⟨x, hx⟩ := by
  rw [isSimplicial_iff] at h ⊢
  intro a ha b hb hne
  exact h ha hb (Subtype.coe_ne_coe.mpr hne)

/-- Simpliciality in `G.induce Set.univ` is equivalent to simpliciality in `G`. -/
theorem isSimplicial_induce_univ_iff {x : V} :
    (G.induce Set.univ).IsSimplicial ⟨x, Set.mem_univ x⟩ ↔ G.IsSimplicial x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.induce (Set.mem_univ x)⟩
  rw [isSimplicial_iff] at h ⊢
  intro a ha b hb hne
  exact h (x := ⟨a, Set.mem_univ a⟩) ha (y := ⟨b, Set.mem_univ b⟩) hb
    (fun heq ↦ hne (congrArg Subtype.val heq))

/-- For `2 ≤ k` and any $l^k$-convex set `S` in `G`, a vertex `x` is an $l^k$-extreme point of `S`
if and only if `x ∈ S` and `⟨x, hx⟩` is simplicial in the induced subgraph `G.induce S`. -/
theorem IsLkConvex.mem_lkExt_iff_isSimplicial {k : ℕ} (hk : 2 ≤ k) {S : Set V}
    (hS : G.IsLkConvex k S) {x : V} :
    x ∈ G.lkExt k S ↔ ∃ hx : x ∈ S, (G.induce S).IsSimplicial ⟨x, hx⟩ := by
  rw [mem_lkExt_iff]
  refine ⟨fun ⟨hx, hSdiff⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hsimp⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [isSimplicial_iff]
    intro a ha b hb hne
    by_contra hnadj
    have hab_ne : (a : V) ≠ (b : V) := Subtype.coe_ne_coe.mpr hne
    have hadj_xa : G.Adj x a.1 := ha
    have hadj_xb : G.Adj x b.1 := hb
    have ha_diff : a.1 ∈ S \ {x} := ⟨a.2, hadj_xa.ne.symm⟩
    have hb_diff : b.1 ∈ S \ {x} := ⟨b.2, hadj_xb.ne.symm⟩
    let p : G.Walk a.1 b.1 := Walk.cons hadj_xa.symm (Walk.cons hadj_xb .nil)
    have hp : p.IsInducedPath :=
      (Walk.isInducedPath_cons_cons_nil_iff hadj_xa.symm hadj_xb).mpr ⟨hab_ne, hnadj⟩
    have hx_mem : x ∈ S \ {x} := hSdiff ha_diff hb_diff
      (mem_lkInterval_of_isInducedPath hp (by simpa [p] using hk) (by simp [p]))
    exact hx_mem.2 rfl
  · rw [isLkConvex_iff_forall_isInducedPath]
    intro u v hu hv p hp hlen w hw
    have hs : ∀ z ∈ p.support, z ∈ S := fun z hz ↦
      isLkConvex_iff_forall_isInducedPath.mp hS hu.1 hv.1 hp hlen z hz
    refine ⟨hs w hw, ?_⟩
    rw [Set.mem_singleton_iff]
    rintro rfl
    let pS : (G.induce S).Walk ⟨u, hu.1⟩ ⟨v, hv.1⟩ := p.induce S hs
    have hpS_map : pS.map (Embedding.induce S).toHom = p := Walk.map_induce p hs
    have hw_map : w ∈ (pS.map (Embedding.induce S).toHom).support := hpS_map.symm ▸ hw
    rw [Walk.support_map, List.mem_map] at hw_map
    obtain ⟨z, hz, hzw⟩ := hw_map
    have hzx : z = ⟨w, hx⟩ := Subtype.ext hzw
    have hne_u : (⟨w, hx⟩ : ↥S) ≠ ⟨u, hu.1⟩ :=
      fun heq ↦ hu.2 (Set.mem_singleton_iff.mpr (congrArg (Subtype.val : ↥S → V) heq).symm)
    have hne_v : (⟨w, hx⟩ : ↥S) ≠ ⟨v, hv.1⟩ :=
      fun heq ↦ hv.2 (Set.mem_singleton_iff.mpr (congrArg (Subtype.val : ↥S → V) heq).symm)
    exact (hp.induce hs).not_isSimplicial_of_mem_support (hzx ▸ hz) hne_u hne_v hsimp

/-- For `2 ≤ k`, the $l^k$-extreme points of `Set.univ` are precisely the simplicial vertices of
`G`. -/
theorem mem_lkExt_univ_iff_isSimplicial {k : ℕ} (hk : 2 ≤ k) {x : V} :
    x ∈ G.lkExt k Set.univ ↔ G.IsSimplicial x := by
  rw [(G.isLkConvex_univ k).mem_lkExt_iff_isSimplicial hk]
  exact ⟨fun ⟨_, h⟩ ↦ isSimplicial_induce_univ_iff.mp h,
    fun h ↦ ⟨Set.mem_univ x, isSimplicial_induce_univ_iff.mpr h⟩⟩

@[simp]
theorem lkExt_univ_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    G.lkExt k Set.univ = {x : V | G.IsSimplicial x} := by
  ext x
  exact mem_lkExt_univ_iff_isSimplicial hk

/-- Any simplicial vertex of `G.induce (G.lkStep k W)` already lies in `W` and is simplicial in
`G.induce W`. -/
theorem isSimplicial_induce_lkStep_imp {k : ℕ} {W : Set V} {u : ↥(G.lkStep k W)}
    (hu : (G.induce (G.lkStep k W)).IsSimplicial u) :
    ∃ huW : u.1 ∈ W, (G.induce W).IsSimplicial ⟨u.1, huW⟩ := by
  have huW : u.1 ∈ W := by
    by_contra hnotW
    obtain ⟨x, hxW, y, hyW, huxy⟩ := mem_lkStep_iff.mp u.2
    rcases mem_lkInterval_iff.mp huxy with hux | huy | ⟨p, hp, hlen, hup⟩
    · exact hnotW (hux ▸ hxW)
    · exact hnotW (huy ▸ hyW)
    · have hs : ∀ z ∈ p.support, z ∈ G.lkStep k W := fun z hz ↦
        mem_lkStep_iff.mpr ⟨x, hxW, y, hyW, mem_lkInterval_of_isInducedPath hp hlen hz⟩
      let pS := p.induce (G.lkStep k W) hs
      have hpS_map : pS.map (Embedding.induce (G.lkStep k W)).toHom = p :=
        Walk.map_induce p hs
      have hu_map : u.1 ∈ (pS.map (Embedding.induce (G.lkStep k W)).toHom).support :=
        hpS_map.symm ▸ hup
      rw [Walk.support_map, List.mem_map] at hu_map
      obtain ⟨z, hz, hzu⟩ := hu_map
      have hzu' : z = u := Subtype.ext hzu
      have hne_x : u ≠ ⟨x, hs x p.start_mem_support⟩ :=
        fun heq ↦ hnotW ((congrArg Subtype.val heq) ▸ hxW)
      have hne_y : u ≠ ⟨y, hs y p.end_mem_support⟩ :=
        fun heq ↦ hnotW ((congrArg Subtype.val heq) ▸ hyW)
      exact (hp.induce hs).not_isSimplicial_of_mem_support (hzu' ▸ hz) hne_x hne_y hu
  exact ⟨huW, IsSimplicial.induce_mono (G.subset_lkStep k W) huW hu⟩

/-- Any simplicial vertex of `G.induce (G.lkIterStep k j W)` already lies in `W` and is simplicial
in `G.induce W`. -/
theorem isSimplicial_induce_lkIterStep_imp {k j : ℕ} {W : Set V} {u : ↥(G.lkIterStep k j W)}
    (hu : (G.induce (G.lkIterStep k j W)).IsSimplicial u) :
    ∃ huW : u.1 ∈ W, (G.induce W).IsSimplicial ⟨u.1, huW⟩ := by
  induction j with
  | zero => exact ⟨u.2, hu⟩
  | succ j ih =>
    obtain ⟨hu', hsimp'⟩ := isSimplicial_induce_lkStep_imp hu
    exact ih hsimp'

/-- For every `2 ≤ k` and `W : Set V`, every $l^k$-extreme point `u` of `G.lkHull k W` belongs to
`W` and is a simplicial vertex of `G.induce W`. -/
theorem mem_lkExt_lkHull_isSimplicial {k : ℕ} (hk : 2 ≤ k) {W : Set V} {u : V}
    (hu : u ∈ G.lkExt k (G.lkHull k W)) :
    ∃ huW : u ∈ W, (G.induce W).IsSimplicial ⟨u, huW⟩ := by
  have huW : u ∈ W := G.lkExt_lkHull_subset k W hu
  obtain ⟨_, hsimp⟩ := ((G.isLkConvex_lkHull k W).mem_lkExt_iff_isSimplicial hk).mp hu
  exact ⟨huW, IsSimplicial.induce_mono (G.subset_lkHull k W) huW hsimp⟩

/-- Specialization of `SimpleGraph.mem_lkExt_lkHull_isSimplicial` to `k ∈ {2, 3}`: if `k = 2` or
`k = 3`, then every $l^k$-extreme point of `G.lkHull k W` belongs to `W` and is simplicial in
`G.induce W`. -/
theorem mem_lkExt_lkHull_isSimplicial_of_two_or_three {k : ℕ} (hk : k = 2 ∨ k = 3) {W : Set V}
    {u : V} (hu : u ∈ G.lkExt k (G.lkHull k W)) :
    ∃ huW : u ∈ W, (G.induce W).IsSimplicial ⟨u, huW⟩ :=
  mem_lkExt_lkHull_isSimplicial (by omega) hu

/-- A simple graph `G` is an *$l^k$-convex geometry* if every $l^k$-convex subset `S` of `G` equals
the $l^k$-convex hull of its $l^k$-extreme points (`G.lkHull k (G.lkExt k S) = S`). -/
def IsLkConvexGeometry (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ ⦃S : Set V⦄, G.IsLkConvex k S → G.lkHull k (G.lkExt k S) = S

/-- Definitional equality for `SimpleGraph.IsLkConvexGeometry`. -/
theorem isLkConvexGeometry_def (G : SimpleGraph V) (k : ℕ) :
    G.IsLkConvexGeometry k =
      (∀ ⦃S : Set V⦄, G.IsLkConvex k S → G.lkHull k (G.lkExt k S) = S) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsLkConvexGeometry`. -/
@[grind =]
theorem isLkConvexGeometry_iff {k : ℕ} :
    G.IsLkConvexGeometry k ↔
      ∀ ⦃S : Set V⦄, G.IsLkConvex k S → G.lkHull k (G.lkExt k S) = S :=
  Iff.rfl

/-- `G` is an $l^k$-convex geometry if and only if `G.lkConvexity k` is an abstract convex geometry
family (`Set.IsConvexGeometryFamily`). -/
theorem isLkConvexGeometry_iff_isConvexGeometryFamily {k : ℕ} :
    G.IsLkConvexGeometry k ↔ Set.IsConvexGeometryFamily (G.lkConvexity k) := by
  rw [isLkConvexGeometry_iff, Set.isConvexGeometryFamily_iff]
  exact ⟨fun h ↦ ⟨G.isConvexityFamily_lkConvexity k, fun _ hS ↦ h hS⟩,
    fun ⟨_, h⟩ _ hS ↦ h hS⟩

/-- Minkowski–Krein–Milman reconstruction in an $l^k$-convex geometry. -/
theorem IsLkConvexGeometry.lkHull_lkExt {k : ℕ} (hG : G.IsLkConvexGeometry k) {S : Set V}
    (hS : G.IsLkConvex k S) : G.lkHull k (G.lkExt k S) = S :=
  hG hS

/-- Every nonempty $l^k$-convex set in an $l^k$-convex geometry possesses at least one $l^k$-extreme
point. -/
theorem IsLkConvexGeometry.lkExt_nonempty {k : ℕ} (hG : G.IsLkConvexGeometry k) {S : Set V}
    (hS : G.IsLkConvex k S) (hne : S.Nonempty) : (G.lkExt k S).Nonempty :=
  (isLkConvexGeometry_iff_isConvexGeometryFamily.mp hG).convexityExt_nonempty hS hne

end LkExtAndGeometries

/-! ### 5. $n$-Gem Graphs and Solved Gems -/

section GemGraph

/-- The canonical *$n$-gem graph* `gemGraph n` on `Option (Fin (n + 1))`, where `none` is the
universal apex vertex `u_n` adjacent to every spine vertex `some i`, and `some 0, …, some n` induce
the `n`-edge path `pathGraph (n + 1)`. -/
def gemGraph (n : ℕ) : SimpleGraph (Option (Fin (n + 1))) where
  Adj x y :=
    match x, y with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (pathGraph (n + 1)).Adj i j
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [adj_comm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

/-- Definitional equality for the adjacency relation of `SimpleGraph.gemGraph`. -/
theorem gemGraph_def (n : ℕ) (x y : Option (Fin (n + 1))) :
    (gemGraph n).Adj x y =
      match x, y with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some i, some j => (pathGraph (n + 1)).Adj i j :=
  rfl

/-- Explicit disjunction characterizing adjacency in `gemGraph n`. -/
theorem gemGraph_adj_iff {n : ℕ} {x y : Option (Fin (n + 1))} :
    (gemGraph n).Adj x y ↔
      (x = none ∧ ∃ j : Fin (n + 1), y = some j) ∨
        ((∃ i : Fin (n + 1), x = some i) ∧ y = none) ∨
        ∃ i j : Fin (n + 1), x = some i ∧ y = some j ∧ (pathGraph (n + 1)).Adj i j := by
  cases x <;> cases y <;> simp [gemGraph]

-- `@[simp]` omitted on `gemGraph_adj_none_none` because `SimpleGraph.irrefl` already simplifies
-- `¬ G.Adj x x` (`simpNF`).
@[grind .]
theorem gemGraph_adj_none_none (n : ℕ) : ¬ (gemGraph n).Adj none none :=
  id

@[simp, grind .]
theorem gemGraph_adj_none_some (n : ℕ) (i : Fin (n + 1)) : (gemGraph n).Adj none (some i) :=
  trivial

@[simp, grind .]
theorem gemGraph_adj_some_none (n : ℕ) (i : Fin (n + 1)) : (gemGraph n).Adj (some i) none :=
  trivial

@[simp, grind =]
theorem gemGraph_adj_some_some (n : ℕ) (i j : Fin (n + 1)) :
    (gemGraph n).Adj (some i) (some j) ↔ (pathGraph (n + 1)).Adj i j :=
  Iff.rfl

/-- The apex vertex `none` is universal in `gemGraph n`. -/
theorem isUniversal_gemGraph_none (n : ℕ) : (gemGraph n).IsUniversal none := by
  rintro (_ | i) hne
  · exact (hne rfl).elim
  · exact gemGraph_adj_none_some n i

/-- Canonical induced embedding `pathGraph (n + 1) ↪g gemGraph n` of the spine `i ↦ some i`. -/
def gemGraphSpineEmbedding (n : ℕ) : pathGraph (n + 1) ↪g gemGraph n where
  toFun := some
  inj' := Option.some_injective _
  map_rel_iff' := by simp

/-- Definitional equality for `SimpleGraph.gemGraphSpineEmbedding`. -/
theorem gemGraphSpineEmbedding_def (n : ℕ) :
    (gemGraphSpineEmbedding n : Fin (n + 1) → Option (Fin (n + 1))) = some :=
  rfl

@[simp, grind =]
theorem gemGraphSpineEmbedding_apply (n : ℕ) (i : Fin (n + 1)) :
    gemGraphSpineEmbedding n i = some i :=
  rfl

/-- Every `n`-gem graph `gemGraph n` is connected. -/
theorem connected_gemGraph (n : ℕ) : (gemGraph n).Connected :=
  Connected.of_isUniversal (isUniversal_gemGraph_none n)

/-- Every `n`-gem graph `gemGraph n` is chordal. -/
theorem isChordal_gemGraph (n : ℕ) : (gemGraph n).IsChordal := by
  rw [isChordal_iff_forall_isEmpty_cycleGraph_embedding]
  intro m hm
  refine ⟨fun f ↦ ?_⟩
  by_cases hnone : ∃ i : Fin m, f i = none
  · obtain ⟨i, hi⟩ := hnone
    have hex : ∃ j j' j'' : Fin m,
        i ≠ j ∧ i ≠ j' ∧ i ≠ j'' ∧ j ≠ j' ∧ j' ≠ j'' ∧ j'' ≠ j := by
      by_cases hi0 : i.val = 0
      · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ?_⟩
        simp [Fin.ext_iff, hi0]
      · by_cases hi1 : i.val = 1
        · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ?_⟩
          simp [Fin.ext_iff, hi1]
        · by_cases hi2 : i.val = 2
          · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩, ?_⟩
            simp [Fin.ext_iff, hi2]
          · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_⟩
            simp [Fin.ext_iff, hi0, hi1, hi2]
    obtain ⟨j, j', j'', hij, hij', hij'', h12, h23, h31⟩ := hex
    have hadj_j : (cycleGraph m).Adj i j :=
      f.map_adj_iff.mp (hi ▸ isUniversal_gemGraph_none n (hi ▸ f.injective.ne hij))
    have hadj_j' : (cycleGraph m).Adj i j' :=
      f.map_adj_iff.mp (hi ▸ isUniversal_gemGraph_none n (hi ▸ f.injective.ne hij'))
    have hadj_j'' : (cycleGraph m).Adj i j'' :=
      f.map_adj_iff.mp (hi ▸ isUniversal_gemGraph_none n (hi ▸ f.injective.ne hij''))
    rcases TauCeti.eq_or_eq_or_eq_of_cycleGraph_adj hadj_j hadj_j' hadj_j'' with h | h | h
    · exact h12 h
    · exact h23 h
    · exact h31 h
  · push Not at hnone
    let g : Fin m → Fin (n + 1) := fun i ↦ (f i).get (Option.isSome_iff_ne_none.mpr (hnone i))
    have hg_eq (i : Fin m) : some (g i) = f i := Option.some_get _
    let gEmb : cycleGraph m ↪g pathGraph (n + 1) :=
      { toFun := g
        inj' := fun a b hab ↦ f.injective (by rw [← hg_eq a, ← hg_eq b, hab])
        map_rel_iff' := fun {a b} ↦ by
          change (pathGraph (n + 1)).Adj (g a) (g b) ↔ (cycleGraph m).Adj a b
          rw [← gemGraph_adj_some_some n (g a) (g b), hg_eq a, hg_eq b, f.map_adj_iff] }
    exact (isChordal_iff_forall_isEmpty_cycleGraph_embedding.mp
      (isAcyclic_pathGraph (n + 1)).isChordal m hm).false gEmb

/-- For `2 ≤ n`, the simplicial vertices of `gemGraph n` are precisely the two spine endpoints
`some 0` and `some (Fin.last n)`. -/
theorem isSimplicial_gemGraph_iff {n : ℕ} (hn : 2 ≤ n) {v : Option (Fin (n + 1))} :
    (gemGraph n).IsSimplicial v ↔ v = some 0 ∨ v = some (Fin.last n) := by
  refine ⟨fun hsimp ↦ ?_, fun h ↦ ?_⟩
  · rw [isSimplicial_iff] at hsimp
    cases v with
    | none =>
      have hadj : (gemGraph n).Adj (some 0) (some (Fin.last n)) :=
        hsimp (gemGraph_adj_none_some n 0) (gemGraph_adj_none_some n (Fin.last n))
          (by simp [Fin.ext_iff]; omega)
      rw [gemGraph_adj_some_some, pathGraph_adj] at hadj
      simp only [Fin.val_zero, Fin.val_last] at hadj
      omega
    | some i =>
      by_cases hi0 : i = 0
      · exact .inl (congrArg some hi0)
      · by_cases hil : i = Fin.last n
        · exact .inr (congrArg some hil)
        · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 (Fin.ext h)
          have hi_lt : i.val < n :=
            lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h ↦ hil (Fin.ext h)
          let a : Fin (n + 1) := ⟨i.val - 1, by omega⟩
          let b : Fin (n + 1) := ⟨i.val + 1, by omega⟩
          have ha : (gemGraph n).Adj (some i) (some a) := by
            rw [gemGraph_adj_some_some, pathGraph_adj]
            exact .inr (by dsimp [a]; omega)
          have hb : (gemGraph n).Adj (some i) (some b) := by
            rw [gemGraph_adj_some_some, pathGraph_adj]
            exact .inl rfl
          have hab_ne : (some a : Option (Fin (n + 1))) ≠ some b := by
            intro hab
            have hab' : a.val = b.val := congrArg Fin.val (Option.some.inj hab)
            dsimp [a, b] at hab'
            omega
          have hadj_ab := hsimp ha hb hab_ne
          rw [gemGraph_adj_some_some, pathGraph_adj] at hadj_ab
          dsimp [a, b] at hadj_ab
          omega
  · rw [isSimplicial_iff]
    rcases h with rfl | rfl
    · rintro (_ | a) ha (_ | b) hb hne
      · exact (hne rfl).elim
      · exact gemGraph_adj_none_some n b
      · exact gemGraph_adj_some_none n a
      · rw [mem_neighborSet, gemGraph_adj_some_some, pathGraph_adj, Fin.val_zero] at ha hb
        have hab : a = b := Fin.ext (by omega)
        exact (hne (congrArg some hab)).elim
    · rintro (_ | a) ha (_ | b) hb hne
      · exact (hne rfl).elim
      · exact gemGraph_adj_none_some n b
      · exact gemGraph_adj_some_none n a
      · rw [mem_neighborSet, gemGraph_adj_some_some, pathGraph_adj, Fin.val_last] at ha hb
        have ha_lt := a.isLt
        have hb_lt := b.isLt
        have hab : a = b := Fin.ext (by omega)
        exact (hne (congrArg some hab)).elim

end GemGraph

section SolvedGems

variable {V : Type*} {G : SimpleGraph V}

/-- The induced spine walk `f (some 0) - … - f (some (Fin.last n))` of length `n` in `G` associated
to an `n`-gem embedding `f : gemGraph n ↪g G`. -/
def gemGraphSpineWalk {n : ℕ} (f : gemGraph n ↪g G) :
    G.Walk (f (some 0)) (f (some (Fin.last n))) :=
  (f.comp (gemGraphSpineEmbedding n)).toInducedPath

/-- Definitional equality for `SimpleGraph.gemGraphSpineWalk`. -/
theorem gemGraphSpineWalk_def {n : ℕ} (f : gemGraph n ↪g G) :
    gemGraphSpineWalk f = (f.comp (gemGraphSpineEmbedding n)).toInducedPath :=
  rfl

@[simp, grind =]
theorem length_gemGraphSpineWalk {n : ℕ} (f : gemGraph n ↪g G) :
    (gemGraphSpineWalk f).length = n :=
  Embedding.length_toInducedPath (f.comp (gemGraphSpineEmbedding n))

/-- Coordinate evaluation of `SimpleGraph.gemGraphSpineWalk` for `i ≤ n`. -/
theorem getVert_gemGraphSpineWalk {n : ℕ} (f : gemGraph n ↪g G) {i : ℕ} (hi : i ≤ n) :
    (gemGraphSpineWalk f).getVert i = f (some ⟨i, Nat.lt_succ_of_le hi⟩) :=
  Embedding.getVert_toInducedPath (f.comp (gemGraphSpineEmbedding n)) hi

@[simp, grind =]
theorem getVert_gemGraphSpineWalk_fin {n : ℕ} (f : gemGraph n ↪g G) (i : Fin (n + 1)) :
    (gemGraphSpineWalk f).getVert i.val = f (some i) :=
  Embedding.getVert_toInducedPath_fin (f.comp (gemGraphSpineEmbedding n)) i

/-- The spine walk `gemGraphSpineWalk f` of any induced `n`-gem embedding is an induced path in
`G`. -/
theorem isInducedPath_gemGraphSpineWalk {n : ℕ} (f : gemGraph n ↪g G) :
    (gemGraphSpineWalk f).IsInducedPath :=
  Embedding.isInducedPath_toInducedPath (f.comp (gemGraphSpineEmbedding n))

@[simp, grind .]
theorem apex_notMem_gemGraphSpineWalk {n : ℕ} (f : gemGraph n ↪g G) :
    f none ∉ (gemGraphSpineWalk f).support := by
  change f none ∉ (f.comp (gemGraphSpineEmbedding n)).toInducedPath.support
  rw [Embedding.mem_support_toInducedPath_iff]
  rintro ⟨i, hi⟩
  exact Option.some_ne_none i (f.injective hi)

/-- Canonical induced `n`-gem embedding `gemGraph n ↪g G` built from an induced path `p` of length
`n` and an apex vertex `w ∉ p.support` adjacent to every vertex of `p`, mapping `none ↦ w` and
`some i ↦ p.getVert i.val`. -/
def gemGraphEmbeddingOfFan {u v w : V} {p : G.Walk u v} {n : ℕ} (hp : p.IsInducedPath)
    (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    gemGraph n ↪g G where
  toFun
    | none => w
    | some i => p.getVert i.val
  inj'
    | none, none, _ => rfl
    | none, some j, h => by
        dsimp at h
        exact (hw_notMem (h ▸ p.getVert_mem_support j.val)).elim
    | some i, none, h => by
        dsimp at h
        exact (hw_notMem (h.symm ▸ p.getVert_mem_support i.val)).elim
    | some i, some j, h => by
        dsimp at h
        have hi : i.val ≤ p.length := by have := i.isLt; omega
        have hj : j.val ≤ p.length := by have := j.isLt; omega
        exact congrArg some <| Fin.ext <| hp.isPath.getVert_injOn
          (by rw [Set.mem_ofPred_eq]; exact hi) (by rw [Set.mem_ofPred_eq]; exact hj) h
  map_rel_iff' {x y} := by
    cases x with
    | none =>
      cases y with
      | none => simp
      | some j =>
        have hj : j.val ≤ p.length := by have := j.isLt; omega
        change G.Adj w (p.getVert j.val) ↔ (gemGraph n).Adj none (some j)
        simp [hw_adj j.val hj]
    | some i =>
      cases y with
      | none =>
        have hi : i.val ≤ p.length := by have := i.isLt; omega
        change G.Adj (p.getVert i.val) w ↔ (gemGraph n).Adj (some i) none
        simp [(hw_adj i.val hi).symm]
      | some j =>
        have hi : i.val ≤ p.length := by have := i.isLt; omega
        have hj : j.val ≤ p.length := by have := j.isLt; omega
        change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (n + 1)).Adj i j
        rw [hp.adj_getVert_iff hi hj, pathGraph_adj]

/-- Definitional equality for `SimpleGraph.gemGraphEmbeddingOfFan`. -/
theorem gemGraphEmbeddingOfFan_def {u v w : V} {p : G.Walk u v} {n : ℕ} (hp : p.IsInducedPath)
    (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    (gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj : Option (Fin (n + 1)) → V) =
      fun x ↦ match x with
        | none => w
        | some i => p.getVert i.val :=
  rfl

@[simp, grind =]
theorem gemGraphEmbeddingOfFan_none {u v w : V} {p : G.Walk u v} {n : ℕ} (hp : p.IsInducedPath)
    (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj none = w :=
  rfl

@[simp, grind =]
theorem gemGraphEmbeddingOfFan_some {u v w : V} {p : G.Walk u v} {n : ℕ} (hp : p.IsInducedPath)
    (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) (i : Fin (n + 1)) :
    gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj (some i) = p.getVert i.val :=
  rfl

-- `@[simp]` omitted on `gemGraphEmbeddingOfFan_some_zero` and `gemGraphEmbeddingOfFan_some_last`
-- because `gemGraphEmbeddingOfFan_some` already rewrites `some i` (`simpNF`).
@[grind =]
theorem gemGraphEmbeddingOfFan_some_zero {u v w : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj (some 0) = u := by
  simp

@[grind =]
theorem gemGraphEmbeddingOfFan_some_last {u v w : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj (some (Fin.last n)) = v := by
  simp [← hn]

@[grind =]
theorem mem_range_gemGraphEmbeddingOfFan_iff {u v w : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) {x : V} :
    x ∈ Set.range (gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj) ↔
      x = w ∨ x ∈ p.support := by
  refine ⟨?_, ?_⟩
  · rintro ⟨(_ | i), rfl⟩
    · exact .inl rfl
    · exact .inr (p.getVert_mem_support i.val)
  · rintro (rfl | hmem)
    · exact ⟨none, rfl⟩
    · obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
      exact ⟨some ⟨r, by omega⟩, rfl⟩

@[simp, grind =]
theorem range_gemGraphEmbeddingOfFan {u v w : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hn : p.length = n) (hw_notMem : w ∉ p.support)
    (hw_adj : ∀ r ≤ p.length, G.Adj w (p.getVert r)) :
    Set.range (gemGraphEmbeddingOfFan hp hn hw_notMem hw_adj) =
      insert w {x : V | x ∈ p.support} := by
  ext x
  exact mem_range_gemGraphEmbeddingOfFan_iff hp hn hw_notMem hw_adj

/-- An induced `n`-gem `f : gemGraph n ↪g G` in `G` is *solved* if `G` contains an induced path `q`
of length `3` (`P_4`) connecting the spine endpoints `f (some 0)` and `f (some (Fin.last n))` that
avoids the universal apex `f none`. -/
def IsSolvedGem (G : SimpleGraph V) {n : ℕ} (f : gemGraph n ↪g G) : Prop :=
  ∃ q : G.Walk (f (some 0)) (f (some (Fin.last n))),
    q.IsInducedPath ∧ q.length = 3 ∧ f none ∉ q.support

/-- Definitional equality for `SimpleGraph.IsSolvedGem`. -/
theorem isSolvedGem_def (G : SimpleGraph V) {n : ℕ} (f : gemGraph n ↪g G) :
    G.IsSolvedGem f =
      (∃ q : G.Walk (f (some 0)) (f (some (Fin.last n))),
        q.IsInducedPath ∧ q.length = 3 ∧ f none ∉ q.support) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSolvedGem`. -/
@[grind =]
theorem isSolvedGem_iff {n : ℕ} {f : gemGraph n ↪g G} :
    G.IsSolvedGem f ↔
      ∃ q : G.Walk (f (some 0)) (f (some (Fin.last n))),
        q.IsInducedPath ∧ q.length = 3 ∧ f none ∉ q.support :=
  Iff.rfl

/-- For any $l^3$-convex subset `S` of `G` and any induced `n`-gem `f : gemGraph n ↪g G.induce S`,
`f` is solved in `G.induce S` if and only if its pushforward `(Embedding.induce S).comp f` is solved
in `G`. -/
theorem IsLkConvex.isSolvedGem_induce_iff {S : Set V} (hS : G.IsLkConvex 3 S) {n : ℕ}
    (f : gemGraph n ↪g G.induce S) :
    (G.induce S).IsSolvedGem f ↔ G.IsSolvedGem ((Embedding.induce S).comp f) := by
  rw [isSolvedGem_iff, isSolvedGem_iff]
  refine ⟨fun ⟨q, hq, hqlen, hnotMem⟩ ↦ ?_, fun ⟨qG, hqG, hqlen, hnotMem⟩ ↦ ?_⟩
  · have hqG_len : (q.map (Embedding.induce S).toHom).length = 3 :=
      (Walk.length_map _ _).trans hqlen
    refine ⟨q.map (Embedding.induce S).toHom, hq.map_embedding (Embedding.induce S),
      hqG_len, fun hmem ↦ ?_⟩
    change (f none).1 ∈ (q.map (Embedding.induce S).toHom).support at hmem
    rw [Walk.support_map, List.mem_map] at hmem
    obtain ⟨z, hz, hzf⟩ := hmem
    exact hnotMem (Subtype.ext hzf ▸ hz)
  · let qG' : G.Walk ((Embedding.induce S).toHom (f (some 0)))
        ((Embedding.induce S).toHom (f (some (Fin.last n)))) := qG
    have hqG' : qG'.IsInducedPath := hqG
    have hqlen' : qG'.length = 3 := hqlen
    have hs : ∀ w ∈ qG'.support, w ∈ S := fun w hw ↦
      isLkConvex_iff_forall_isInducedPath.mp hS (f (some 0)).2 (f (some (Fin.last n))).2
        hqG' hqlen'.le w hw
    let q : (G.induce S).Walk (f (some 0)) (f (some (Fin.last n))) := qG'.induce S hs
    have hq_map : q.map (Embedding.induce S).toHom = qG' := Walk.map_induce qG' hs
    have hq_len : q.length = 3 := by
      have h1 := congrArg Walk.length hq_map
      rw [Walk.length_map] at h1
      exact h1.trans hqlen'
    refine ⟨q, hqG'.induce hs, hq_len, fun hmem ↦ hnotMem ?_⟩
    change (f none).1 ∈ qG'.support
    rw [← hq_map, Walk.support_map]
    exact List.mem_map_of_mem hmem

end SolvedGems

end SimpleGraph
