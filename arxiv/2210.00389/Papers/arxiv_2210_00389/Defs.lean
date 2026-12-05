module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Bader, Fuhuan Li, Anya Ganeshan,
   Ahmet Gundogdu, Jason Lew, Oliver Alvarado Rodriguez, Zhihui Du, "Triangle Counting Through
   Cover-Edges", arXiv:2210.00389, https://arxiv.org/abs/2210.00389. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.BFSTree
public import PaperLib.Combinatorics.StructuralDecomposition.ProductStructure.HPartition

import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Cover-Edge Sets and Breadth-First Search Edge Classification

Core definitions and foundational breadth-first search (BFS) properties for
*"Triangle Counting Through Cover-Edges"* (`arXiv:2210.00389`, Section 2.1, `main.tex:147-174`).

## Main definitions

- `IsCoverEdge`, `IsCoverEdgeSet`, `coverEdgeRatio`: Definition 1 (`def:coveredge`,
  `main.tex:152-156`) — cover-edges of a triangle, cover-edge sets, and the cover-edge ratio
  `k = |S| / |E|`.
- `IsTreeEdge`, `IsStrutEdge`, `IsHorizontalEdge`, `horizontalEdges`: Definition 2
  (`def:bfsedges`, `main.tex:158-165`) — BFS tree-edges, strut-edges, and horizontal-edges for a
  BFS spanning tree `SimpleGraph.IsBFSTree G T r` and BFS level `G.bfsLayer r`.
- `ComponentRoots`, `bfsLevel`, `IsBFSForest`, `IsForestTreeEdge`, `IsForestStrutEdge`,
  `IsForestHorizontalEdge`, `forestHorizontalEdges`: component-wise BFS forest extension for
  arbitrary (possibly disconnected) graphs (`alg:seq` lines 2–3, `main.tex:219-220, 234-235`).
- `ValidLeveling`: edge-wise level-difference predicate `|L u - L v| ≤ 1`.

## Main results

- `isCoverEdgeSet_edgeSet`: the full edge set is always a cover-edge set (`main.tex:156`).
- `exists_isBFSTree`, `exists_isBFSForest`: every connected graph admits a BFS spanning tree from
  any root, and every graph admits a BFS spanning forest from any component-root assignment.
- `isHorizontalEdge_iff_isIntraLayer`, `edge_classification`: for any BFS spanning
  tree, no tree-edge is intra-layer, horizontal-edges depend only on the BFS levels, and
  tree-, strut-, and horizontal-edges partition `G.edgeSet`.
- `isForestHorizontalEdge_iff_eq_level`, `forest_edge_classification`: corresponding
  partition and level-only characterization for BFS spanning forests on arbitrary graphs.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2210_00389

/-! ### Definition 1: Cover-Edge and Cover-Edge Set (`def:coveredge`, `main.tex:152-156`) -/

section CoverEdgeDefs

variable {V : Type*}

/-- An edge `e` of a simple graph `G` is a *cover-edge* of a triangle `Δ` if `Δ` is a 3-clique of
`G`, `e` belongs to `G.edgeSet`, and both endpoints of `e` lie in `Δ`
(`def:coveredge`, `main.tex:152-154`). -/
def IsCoverEdge (G : SimpleGraph V) (Δ : Finset V) (e : Sym2 V) : Prop :=
  G.IsNClique 3 Δ ∧ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ Δ

/-- Characterization of `IsCoverEdge`. -/
theorem isCoverEdge_iff {G : SimpleGraph V} {Δ : Finset V} {e : Sym2 V} :
    IsCoverEdge G Δ e ↔ G.IsNClique 3 Δ ∧ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ Δ :=
  Iff.rfl

/-- A cover-edge of `Δ` belongs to `G.edgeSet`. -/
theorem IsCoverEdge.mem_edgeSet {G : SimpleGraph V} {Δ : Finset V} {e : Sym2 V}
    (h : IsCoverEdge G Δ e) : e ∈ G.edgeSet :=
  h.2.1

/-- Characterization of `IsCoverEdge` on an unordered pair `s(u, v)`. -/
theorem isCoverEdge_mk_iff {G : SimpleGraph V} {Δ : Finset V} {u v : V} :
    IsCoverEdge G Δ s(u, v) ↔ G.IsNClique 3 Δ ∧ G.Adj u v ∧ u ∈ Δ ∧ v ∈ Δ := by
  simp [IsCoverEdge, Sym2.mem_iff]

/-- A set of edges `S ⊆ G.edgeSet` is a *cover-edge set* of `G` if every triangle `Δ` in `G` has
at least one cover-edge in `S` (`def:coveredge`, `main.tex:152-154`). -/
def IsCoverEdgeSet (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  S ⊆ G.edgeSet ∧ ∀ Δ : Finset V, G.IsNClique 3 Δ → ∃ e ∈ S, IsCoverEdge G Δ e

/-- Characterization of `IsCoverEdgeSet`. -/
theorem isCoverEdgeSet_iff {G : SimpleGraph V} {S : Set (Sym2 V)} :
    IsCoverEdgeSet G S ↔
      S ⊆ G.edgeSet ∧ ∀ Δ : Finset V, G.IsNClique 3 Δ → ∃ e ∈ S, IsCoverEdge G Δ e :=
  Iff.rfl

/-- Any superset of a cover-edge set contained in `G.edgeSet` is a cover-edge set. -/
theorem IsCoverEdgeSet.mono {G : SimpleGraph V} {S T : Set (Sym2 V)}
    (hS : IsCoverEdgeSet G S) (hST : S ⊆ T) (hTE : T ⊆ G.edgeSet) :
    IsCoverEdgeSet G T :=
  ⟨hTE, fun Δ hΔ ↦ let ⟨e, heS, he⟩ := hS.2 Δ hΔ; ⟨e, hST heS, he⟩⟩

/-- The full edge set `G.edgeSet` is always a cover-edge set (`main.tex:156`). -/
theorem isCoverEdgeSet_edgeSet (G : SimpleGraph V) : IsCoverEdgeSet G G.edgeSet := by
  classical
  refine ⟨Set.Subset.rfl, fun Δ hΔ ↦ ?_⟩
  obtain ⟨u, v, w, huv, _, _, hΔeq⟩ := Finset.card_eq_three.mp hΔ.card_eq
  have hu : u ∈ Δ := hΔeq ▸ by simp
  have hv : v ∈ Δ := hΔeq ▸ by simp
  have hadj : G.Adj u v := hΔ.isClique hu hv huv
  exact ⟨s(u, v), hadj, isCoverEdge_mk_iff.mpr ⟨hΔ, hadj, hu, hv⟩⟩

/-- The cover-edge ratio `k = |S| / |E|` of a finite edge subset `S` (`main.tex:156`). -/
noncomputable def coverEdgeRatio [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : ℝ :=
  (S.card : ℝ) / (G.edgeFinset.card : ℝ)

/-- The cover-edge ratio is nonnegative. -/
theorem coverEdgeRatio_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) : 0 ≤ coverEdgeRatio G S :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The cover-edge ratio of any subset `S ⊆ G.edgeFinset` is at most `1`. -/
theorem coverEdgeRatio_le_one [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset) :
    coverEdgeRatio G S ≤ 1 := by
  unfold coverEdgeRatio
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_card hS)) (Nat.cast_nonneg _)

/-- For a nonempty edge set, `coverEdgeRatio G S * |E| = |S|`. -/
theorem coverEdgeRatio_mul_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (hm : 0 < G.edgeFinset.card) :
    coverEdgeRatio G S * (G.edgeFinset.card : ℝ) = (S.card : ℝ) := by
  unfold coverEdgeRatio
  have hm' : (G.edgeFinset.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  exact div_mul_cancel₀ _ hm'

end CoverEdgeDefs

/-! ### Definition 2: BFS-Edge Classification (`def:bfsedges`, `main.tex:158-165`) -/

section BFSEdgeDefs

variable {V : Type*}

/-- An edge `e` of `G` is a *tree-edge* with respect to a BFS spanning tree `T` if `e ∈ T.edgeSet`
(`def:bfsedges`, `main.tex:161`). -/
def IsTreeEdge (G T : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∈ T.edgeSet

/-- An edge `e` of `G` is a *strut-edge* with respect to a BFS tree `T` rooted at `r` if `e` is a
non-tree edge whose endpoints lie on two adjacent BFS levels (`def:bfsedges`, `main.tex:162`). -/
def IsStrutEdge (G T : SimpleGraph V) (r : V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ T.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ G.IsInterLayer r u v

/-- An edge `e` of `G` is a *horizontal-edge* with respect to a BFS tree `T` rooted at `r` if `e`
is a non-tree edge whose endpoints lie on the same BFS level (`def:bfsedges`, `main.tex:163`). -/
def IsHorizontalEdge (G T : SimpleGraph V) (r : V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ T.edgeSet ∧ ∃ u v : V, e = s(u, v) ∧ G.IsIntraLayer r u v

/-- The set of all horizontal-edges (`BFS-CES`) induced by a BFS tree `T` rooted at `r`
(`main.tex:199`). -/
def horizontalEdges (G T : SimpleGraph V) (r : V) : Set (Sym2 V) :=
  {e | IsHorizontalEdge G T r e}

/-- Membership in `horizontalEdges` is `IsHorizontalEdge`. -/
@[simp]
theorem mem_horizontalEdges_iff {G T : SimpleGraph V} {r : V} {e : Sym2 V} :
    e ∈ horizontalEdges G T r ↔ IsHorizontalEdge G T r e :=
  Iff.rfl

/-- Every horizontal-edge belongs to `G.edgeSet`. -/
theorem IsHorizontalEdge.mem_edgeSet {G T : SimpleGraph V} {r : V} {e : Sym2 V}
    (h : IsHorizontalEdge G T r e) : e ∈ G.edgeSet :=
  h.1

/-- Characterization of `IsTreeEdge` on an unordered pair `s(u, v)`. -/
theorem isTreeEdge_mk_iff {G T : SimpleGraph V} {u v : V} :
    IsTreeEdge G T s(u, v) ↔ G.Adj u v ∧ T.Adj u v :=
  Iff.rfl

/-- Characterization of `IsStrutEdge` on an unordered pair `s(u, v)`. -/
theorem isStrutEdge_mk_iff {G T : SimpleGraph V} {r u v : V} :
    IsStrutEdge G T r s(u, v) ↔ G.Adj u v ∧ ¬ T.Adj u v ∧ G.IsInterLayer r u v := by
  refine ⟨fun ⟨hG, hT, a, b, heq, hinter⟩ ↦ ⟨hG, hT, ?_⟩,
    fun ⟨hG, hT, hinter⟩ ↦ ⟨hG, hT, u, v, rfl, hinter⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hinter
  · exact hinter.symm

/-- Characterization of `IsHorizontalEdge` on an unordered pair `s(u, v)`. -/
theorem isHorizontalEdge_mk_iff {G T : SimpleGraph V} {r u v : V} :
    IsHorizontalEdge G T r s(u, v) ↔ G.Adj u v ∧ ¬ T.Adj u v ∧ G.IsIntraLayer r u v := by
  refine ⟨fun ⟨hG, hT, a, b, heq, hintra⟩ ↦ ⟨hG, hT, ?_⟩,
    fun ⟨hG, hT, hintra⟩ ↦ ⟨hG, hT, u, v, rfl, hintra⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hintra
  · exact hintra.symm

/-- Every edge of a BFS spanning tree `T` connects adjacent BFS levels (never the same level). -/
theorem isInterLayer_of_isBFSTree_adj {G T : SimpleGraph V} {r u v : V}
    (hBFS : G.IsBFSTree T r) (hT : T.Adj u v) : G.IsInterLayer r u v := by
  rw [SimpleGraph.isInterLayer_def, ← hBFS.dist_eq u, ← hBFS.dist_eq v]
  rcases hBFS.isTree.dist_eq_dist_add_one_of_adj r hT with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

/-- No edge of a BFS spanning tree `T` is intra-layer. -/
theorem not_isIntraLayer_of_isBFSTree_adj {G T : SimpleGraph V} {r u v : V}
    (hBFS : G.IsBFSTree T r) (hT : T.Adj u v) : ¬ G.IsIntraLayer r u v :=
  (isInterLayer_of_isBFSTree_adj hBFS hT).not_isIntraLayer

/-- For any BFS spanning tree `T` of `G` rooted at `r`, an edge `s(u, v)` is horizontal if and
only if `G.Adj u v` and `u, v` lie on the same BFS level (independent of which BFS tree `T` was
selected). -/
theorem isHorizontalEdge_iff_isIntraLayer {G T : SimpleGraph V} {r u v : V}
    (hBFS : G.IsBFSTree T r) :
    IsHorizontalEdge G T r s(u, v) ↔ G.Adj u v ∧ G.IsIntraLayer r u v := by
  rw [isHorizontalEdge_mk_iff]
  refine ⟨fun ⟨hG, _, hi⟩ ↦ ⟨hG, hi⟩, fun ⟨hG, hi⟩ ↦ ⟨hG, fun hT ↦ ?_, hi⟩⟩
  exact not_isIntraLayer_of_isBFSTree_adj hBFS hT hi

/-- Tree-edges, strut-edges, and horizontal-edges are mutually disjoint and cover every edge of
`G` with respect to any subgraph `T` and root `r` (in particular, any BFS spanning tree;
`def:bfsedges`, `main.tex:158-165`). -/
theorem edge_classification (G T : SimpleGraph V) (r : V) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (IsTreeEdge G T e ∧ ¬ IsStrutEdge G T r e ∧ ¬ IsHorizontalEdge G T r e) ∨
    (¬ IsTreeEdge G T e ∧ IsStrutEdge G T r e ∧ ¬ IsHorizontalEdge G T r e) ∨
    (¬ IsTreeEdge G T e ∧ ¬ IsStrutEdge G T r e ∧ IsHorizontalEdge G T r e) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    by_cases hT : T.Adj u v
    · left
      refine ⟨⟨hadj, hT⟩, ?_, ?_⟩
      · rw [isStrutEdge_mk_iff]; exact fun h ↦ h.2.1 hT
      · rw [isHorizontalEdge_mk_iff]; exact fun h ↦ h.2.1 hT
    · rcases G.isIntraLayer_or_isInterLayer_of_adj r hadj with hintra | hinter
      · right; right
        refine ⟨fun h ↦ hT h.2, ?_, isHorizontalEdge_mk_iff.mpr ⟨hadj, hT, hintra⟩⟩
        rw [isStrutEdge_mk_iff]
        exact fun h ↦ h.2.2.not_isIntraLayer hintra
      · right; left
        refine ⟨fun h ↦ hT h.2, isStrutEdge_mk_iff.mpr ⟨hadj, hT, hinter⟩, ?_⟩
        rw [isHorizontalEdge_mk_iff]
        exact fun h ↦ hinter.not_isIntraLayer h.2.2

end BFSEdgeDefs

/-! ### Component-Wise BFS Forest and Valid Levelings (`alg:seq`, `main.tex:219-220, 234-235`) -/

section BFSForest

variable {V : Type*}

/-- A choice of BFS root vertex in each connected component of `G`, corresponding to lines 2–3 of
Algorithm 1 (`alg:seq`, `main.tex:219-220, 234-235`). -/
@[ext]
structure ComponentRoots (G : SimpleGraph V) where
  /-- The chosen root vertex of each connected component. -/
  root : G.ConnectedComponent → V
  /-- Each chosen root lies in its assigned connected component. -/
  mem_component : ∀ c : G.ConnectedComponent, G.connectedComponentMk (root c) = c

/-- Every simple graph admits a choice of component roots. -/
theorem nonempty_componentRoots (G : SimpleGraph V) : Nonempty (ComponentRoots G) := by
  classical
  exact ⟨⟨fun c ↦ Classical.choose c.exists_rep, fun c ↦ Classical.choose_spec c.exists_rep⟩⟩

/-- On a connected graph, any single vertex `r : V` defines a canonical `ComponentRoots`. -/
def ComponentRoots.ofConnected {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ComponentRoots G where
  root _ := r
  mem_component c := by
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (hconn r v)

/-- The component root of vertex `v` under `roots`. -/
def ComponentRoots.rootOf {G : SimpleGraph V} (roots : ComponentRoots G) (v : V) : V :=
  roots.root (G.connectedComponentMk v)

/-- Every vertex is reachable from its component root. -/
theorem ComponentRoots.reachable_rootOf {G : SimpleGraph V} (roots : ComponentRoots G) (v : V) :
    G.Reachable (roots.rootOf v) v :=
  ConnectedComponent.exact (roots.mem_component (G.connectedComponentMk v))

/-- Adjacent vertices share the same component root. -/
theorem ComponentRoots.rootOf_eq_of_adj {G : SimpleGraph V} (roots : ComponentRoots G)
    {u v : V} (hadj : G.Adj u v) : roots.rootOf u = roots.rootOf v := by
  unfold ComponentRoots.rootOf
  congr 1
  exact ConnectedComponent.sound hadj.reachable

/-- The component-wise BFS level `L(v)` of `v` in `G` (`main.tex:219-220`). -/
noncomputable def bfsLevel (G : SimpleGraph V) (roots : ComponentRoots G) (v : V) : ℕ :=
  G.bfsLayer (roots.rootOf v) v

/-- `bfsLevel G roots v` equals the shortest-path distance from `v`'s component root to `v`. -/
theorem bfsLevel_eq_dist (G : SimpleGraph V) (roots : ComponentRoots G) (v : V) :
    bfsLevel G roots v = G.dist (roots.root (G.connectedComponentMk v)) v := by
  rfl

/-- On a connected graph with single root `r`, `bfsLevel` coincides with `G.bfsLayer r`. -/
@[simp]
theorem bfsLevel_ofConnected {G : SimpleGraph V} (hconn : G.Connected) (r v : V) :
    bfsLevel G (ComponentRoots.ofConnected hconn r) v = G.bfsLayer r v := by
  rfl

/-- Every component root lies at level `0`. -/
theorem bfsLevel_root {G : SimpleGraph V} (roots : ComponentRoots G) (c : G.ConnectedComponent) :
    bfsLevel G roots (roots.root c) = 0 := by
  unfold bfsLevel ComponentRoots.rootOf
  rw [roots.mem_component c]
  exact G.bfsLayer_self (roots.root c)

/-- A vertex `v` lies at level `0` if and only if it is the root of its connected component. -/
theorem bfsLevel_eq_zero_iff {G : SimpleGraph V} (roots : ComponentRoots G) (v : V) :
    bfsLevel G roots v = 0 ↔ v = roots.rootOf v :=
  G.bfsLayer_eq_zero_iff (roots.reachable_rootOf v)

/-- A level assignment `L : V → ℕ` is a *valid BFS leveling* of `G` if every edge connects
vertices on the same level or on adjacent levels (`|L u - L v| ≤ 1`). -/
def ValidLeveling (G : SimpleGraph V) (L : V → ℕ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → L u = L v ∨ L u + 1 = L v ∨ L v + 1 = L u

/-- Extract the adjacent-level difference bound from a `ValidLeveling`. -/
theorem ValidLeveling.adj_level_diff {G : SimpleGraph V} {L : V → ℕ}
    (hL : ValidLeveling G L) {u v : V} (hadj : G.Adj u v) :
    L u = L v ∨ L u + 1 = L v ∨ L v + 1 = L u :=
  hL hadj

/-- Transfer `ValidLeveling` along a pointwise equal level function. -/
theorem validLeveling_of_eq {G : SimpleGraph V} {L₁ L₂ : V → ℕ}
    (hL : ValidLeveling G L₁) (heq : ∀ v : V, L₂ v = L₁ v) : ValidLeveling G L₂ := by
  intro u v hadj
  rw [heq u, heq v]
  exact hL hadj

/-- Single-root BFS layering `G.bfsLayer r` is a valid leveling of `G`. -/
theorem validLeveling_bfsLayer (G : SimpleGraph V) (r : V) :
    ValidLeveling G (G.bfsLayer r) := by
  intro u v hadj
  rcases G.isIntraLayer_or_isInterLayer_of_adj r hadj with hi | hi
  · left; exact hi
  · right; exact hi

/-- Component-wise BFS levels `bfsLevel G roots` form a valid leveling of any (possibly
disconnected) graph `G`. -/
theorem validLeveling_bfsLevel (G : SimpleGraph V) (roots : ComponentRoots G) :
    ValidLeveling G (bfsLevel G roots) := by
  intro u v hadj
  have hroot : roots.rootOf u = roots.rootOf v := roots.rootOf_eq_of_adj hadj
  unfold bfsLevel
  rw [← hroot]
  exact validLeveling_bfsLayer G (roots.rootOf u) hadj

/-- A spanning subgraph `F` of `G` is a *BFS spanning forest* for `roots` if `F` is acyclic,
`F ≤ G`, `F` has the same connected components as `G`, and `F` preserves shortest-path distances
from each component root. -/
def IsBFSForest (G F : SimpleGraph V) (roots : ComponentRoots G) : Prop :=
  F.IsAcyclic ∧ F ≤ G ∧ (∀ u v : V, F.Reachable u v ↔ G.Reachable u v) ∧
    ∀ v : V, F.dist (roots.rootOf v) v = G.dist (roots.rootOf v) v

/-- On a connected graph with single root `r`, `IsBFSForest` is equivalent to `IsBFSTree`. -/
theorem isBFSForest_ofConnected_iff {G F : SimpleGraph V} (hconn : G.Connected) (r : V) :
    IsBFSForest G F (ComponentRoots.ofConnected hconn r) ↔ G.IsBFSTree F r := by
  have : Nonempty V := hconn.nonempty
  rw [SimpleGraph.isBFSTree_iff]
  refine ⟨fun ⟨hacyc, hle, hreach, hdist⟩ ↦ ⟨⟨?_, hacyc⟩, hle, hdist⟩,
    fun ⟨htree, hle, hdist⟩ ↦ ⟨htree.isAcyclic, hle, ?_, hdist⟩⟩
  · exact ⟨fun u v ↦ (hreach u v).mpr (hconn u v)⟩
  · intro u v
    exact ⟨fun _ ↦ hconn u v, fun _ ↦ htree.connected u v⟩

/-- An edge `e` of `G` is a forest strut-edge if `e ∉ F.edgeSet` and its endpoints lie on adjacent
component-wise BFS levels. -/
def IsForestStrutEdge (G F : SimpleGraph V) (roots : ComponentRoots G) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ F.edgeSet ∧
    ∃ u v : V, e = s(u, v) ∧
      (bfsLevel G roots u + 1 = bfsLevel G roots v ∨
        bfsLevel G roots v + 1 = bfsLevel G roots u)

/-- An edge `e` of `G` is a forest horizontal-edge if `e ∉ F.edgeSet` and its endpoints lie on the
same component-wise BFS level. -/
def IsForestHorizontalEdge (G F : SimpleGraph V) (roots : ComponentRoots G) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ e ∉ F.edgeSet ∧
    ∃ u v : V, e = s(u, v) ∧ bfsLevel G roots u = bfsLevel G roots v

/-- The set of all horizontal-edges with respect to a BFS spanning forest `F`. -/
def forestHorizontalEdges (G F : SimpleGraph V) (roots : ComponentRoots G) : Set (Sym2 V) :=
  {e | IsForestHorizontalEdge G F roots e}

/-- Membership in `forestHorizontalEdges`. -/
@[simp]
theorem mem_forestHorizontalEdges_iff {G F : SimpleGraph V} {roots : ComponentRoots G}
    {e : Sym2 V} : e ∈ forestHorizontalEdges G F roots ↔ IsForestHorizontalEdge G F roots e :=
  Iff.rfl

/-- Every forest horizontal-edge belongs to `G.edgeSet`. -/
theorem IsForestHorizontalEdge.mem_edgeSet {G F : SimpleGraph V} {roots : ComponentRoots G}
    {e : Sym2 V} (h : IsForestHorizontalEdge G F roots e) : e ∈ G.edgeSet :=
  h.1

/-- Characterization of `IsForestStrutEdge` on `s(u, v)`. -/
theorem isForestStrutEdge_mk_iff {G F : SimpleGraph V} {roots : ComponentRoots G} {u v : V} :
    IsForestStrutEdge G F roots s(u, v) ↔
      G.Adj u v ∧ ¬ F.Adj u v ∧
        (bfsLevel G roots u + 1 = bfsLevel G roots v ∨
          bfsLevel G roots v + 1 = bfsLevel G roots u) := by
  refine ⟨fun ⟨hG, hF, a, b, heq, hl⟩ ↦ ⟨hG, hF, ?_⟩,
    fun ⟨hG, hF, hl⟩ ↦ ⟨hG, hF, u, v, rfl, hl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hl
  · exact hl.symm

/-- Characterization of `IsForestHorizontalEdge` on `s(u, v)`. -/
theorem isForestHorizontalEdge_mk_iff {G F : SimpleGraph V} {roots : ComponentRoots G} {u v : V} :
    IsForestHorizontalEdge G F roots s(u, v) ↔
      G.Adj u v ∧ ¬ F.Adj u v ∧ bfsLevel G roots u = bfsLevel G roots v := by
  refine ⟨fun ⟨hG, hF, a, b, heq, hl⟩ ↦ ⟨hG, hF, ?_⟩,
    fun ⟨hG, hF, hl⟩ ↦ ⟨hG, hF, u, v, rfl, hl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hl
  · exact hl.symm

/-- Every edge of a BFS spanning forest connects vertices at adjacent BFS levels. -/
theorem level_diff_one_of_isBFSForest_adj {G F : SimpleGraph V} {roots : ComponentRoots G}
    (hF : IsBFSForest G F roots) {u v : V} (hadj : F.Adj u v) :
    bfsLevel G roots u + 1 = bfsLevel G roots v ∨ bfsLevel G roots v + 1 = bfsLevel G roots u := by
  have hGadj : G.Adj u v := hF.2.1 hadj
  have hroot : roots.rootOf u = roots.rootOf v := roots.rootOf_eq_of_adj hGadj
  have hreach : F.Reachable (roots.rootOf u) u := (hF.2.2.1 _ _).mpr (roots.reachable_rootOf u)
  have hdist := hF.1.dist_eq_dist_add_one_of_adj_of_reachable (roots.rootOf u) hadj hreach
  unfold bfsLevel
  simp only [SimpleGraph.bfsLayer_def]
  rw [← hF.2.2.2 u, ← hF.2.2.2 v, ← hroot]
  rcases hdist with h | h
  · exact Or.inr h.symm
  · exact Or.inl h.symm

/-- For any BFS spanning forest `F`, an edge `s(u, v)` is horizontal if and only if `G.Adj u v`
and `u, v` have the same component-wise BFS level. -/
theorem isForestHorizontalEdge_iff_eq_level {G F : SimpleGraph V} {roots : ComponentRoots G}
    (hF : IsBFSForest G F roots) {u v : V} :
    IsForestHorizontalEdge G F roots s(u, v) ↔
      G.Adj u v ∧ bfsLevel G roots u = bfsLevel G roots v := by
  rw [isForestHorizontalEdge_mk_iff]
  refine ⟨fun ⟨hG, _, hl⟩ ↦ ⟨hG, hl⟩, fun ⟨hG, hl⟩ ↦ ⟨hG, fun hFadj ↦ ?_, hl⟩⟩
  rcases level_diff_one_of_isBFSForest_adj hF hFadj with h | h <;> omega

/-- Tree-edges, strut-edges, and horizontal-edges partition `G.edgeSet` for any subgraph `F` and
component roots `roots` (in particular, any BFS spanning forest). -/
theorem forest_edge_classification (G F : SimpleGraph V) (roots : ComponentRoots G)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    (IsTreeEdge G F e ∧ ¬ IsForestStrutEdge G F roots e ∧
      ¬ IsForestHorizontalEdge G F roots e) ∨
    (¬ IsTreeEdge G F e ∧ IsForestStrutEdge G F roots e ∧
      ¬ IsForestHorizontalEdge G F roots e) ∨
    (¬ IsTreeEdge G F e ∧ ¬ IsForestStrutEdge G F roots e ∧
      IsForestHorizontalEdge G F roots e) := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := he
    by_cases hFadj : F.Adj u v
    · left
      refine ⟨⟨hadj, hFadj⟩, ?_, ?_⟩
      · rw [isForestStrutEdge_mk_iff]; exact fun h ↦ h.2.1 hFadj
      · rw [isForestHorizontalEdge_mk_iff]; exact fun h ↦ h.2.1 hFadj
    · rcases validLeveling_bfsLevel G roots hadj with heq | hdiff
      · right; right
        refine ⟨fun h ↦ hFadj h.2, ?_, isForestHorizontalEdge_mk_iff.mpr ⟨hadj, hFadj, heq⟩⟩
        rw [isForestStrutEdge_mk_iff]
        rintro ⟨_, _, h | h⟩ <;> omega
      · right; left
        refine ⟨fun h ↦ hFadj h.2, isForestStrutEdge_mk_iff.mpr ⟨hadj, hFadj, hdiff⟩, ?_⟩
        rw [isForestHorizontalEdge_mk_iff]
        rintro ⟨_, _, heq⟩
        rcases hdiff with h | h <;> omega

/-! ### Existence of BFS Spanning Forests and BFS Spanning Trees -/

private lemma exists_parent_of_dist_pos {G : SimpleGraph V} {r v : V}
    (hreach : G.Reachable r v) (hne : v ≠ r) :
    ∃ p : V, G.Adj p v ∧ G.dist r p + 1 = G.dist r v := by
  obtain ⟨w, hw_len⟩ := hreach.exists_walk_length_eq_dist
  have hnil : ¬ w.Nil := Walk.not_nil_of_ne hne.symm
  have hadj : G.Adj w.penultimate v := w.adj_penultimate hnil
  refine ⟨w.penultimate, hadj, ?_⟩
  have hconcat := congrArg Walk.length (w.concat_dropLast hadj)
  rw [Walk.length_concat, hw_len] at hconcat
  have hle : G.dist r w.penultimate ≤ w.dropLast.length := G.dist_le w.dropLast
  have htri : G.dist r v ≤ G.dist r w.penultimate + 1 := by
    have hrp : G.Reachable r w.penultimate := w.dropLast.reachable
    obtain ⟨q, hq⟩ := hrp.exists_walk_length_eq_dist
    have := G.dist_le (q.concat hadj)
    rw [Walk.length_concat, hq] at this
    exact this
  omega

/-- Every simple graph `G` with a choice of component roots `roots` admits a BFS spanning forest
`F` (`IsBFSForest G F roots`). -/
theorem exists_isBFSForest (G : SimpleGraph V) (roots : ComponentRoots G) :
    ∃ F : SimpleGraph V, IsBFSForest G F roots := by
  classical
  let hasParent (v : V) : Prop := v ≠ roots.rootOf v
  let parent : V → V := fun v ↦
    if h : hasParent v then
      Classical.choose (exists_parent_of_dist_pos (roots.reachable_rootOf v) h)
    else v
  have hparent_spec : ∀ v : V, hasParent v →
      G.Adj (parent v) v ∧ G.dist (roots.rootOf v) (parent v) + 1 = G.dist (roots.rootOf v) v := by
    intro v hv
    simp only [parent, hv, ↓reduceDIte]
    exact Classical.choose_spec (exists_parent_of_dist_pos (roots.reachable_rootOf v) hv)
  have hparent_root : ∀ v : V, hasParent v → roots.rootOf (parent v) = roots.rootOf v :=
    fun v hv ↦ roots.rootOf_eq_of_adj (hparent_spec v hv).1
  have hparent_level : ∀ v : V, hasParent v →
      bfsLevel G roots (parent v) + 1 = bfsLevel G roots v := by
    intro v hv
    unfold bfsLevel
    simp only [SimpleGraph.bfsLayer_def]
    rw [hparent_root v hv]
    exact (hparent_spec v hv).2
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ (hasParent u ∧ parent u = v) ∨ (hasParent v ∧ parent v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u hu ↦ by
        rcases hu with ⟨h, heq⟩ | ⟨h, heq⟩
        · have hl := hparent_level u h; rw [heq] at hl; omega
        · have hl := hparent_level u h; rw [heq] at hl; omega⟩ }
  have hFleG : F ≤ G := by
    intro u v hF
    rcases hF with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact (hparent_spec u hu).1.symm
    · exact (hparent_spec v hv).1
  have hwalk_to_root : ∀ d : ℕ, ∀ v : V, bfsLevel G roots v = d →
      ∃ w : F.Walk (roots.rootOf v) v, w.length = d := by
    intro d
    induction d with
    | zero =>
      intro v hv
      have hvr : v = roots.rootOf v := (bfsLevel_eq_zero_iff roots v).mp hv
      exact ⟨Walk.nil.copy rfl hvr.symm, by simp⟩
    | succ k ih =>
      intro v hv
      have hv_ne : hasParent v := by
        intro heq
        have h0 : bfsLevel G roots v = 0 := (bfsLevel_eq_zero_iff roots v).mpr heq
        omega
      have hpl : bfsLevel G roots (parent v) = k := by
        have := hparent_level v hv_ne; omega
      obtain ⟨w, hw⟩ := ih (parent v) hpl
      have hFadj : F.Adj (parent v) v := Or.inr ⟨hv_ne, rfl⟩
      exact ⟨(w.copy (hparent_root v hv_ne) rfl).concat hFadj, by simp [hw]⟩
  have hreach_eq : ∀ u v : V, F.Reachable u v ↔ G.Reachable u v := by
    intro u v
    refine ⟨fun h ↦ h.mono hFleG, fun hG ↦ ?_⟩
    obtain ⟨wu, _⟩ := hwalk_to_root (bfsLevel G roots u) u rfl
    obtain ⟨wv, _⟩ := hwalk_to_root (bfsLevel G roots v) v rfl
    have hroot_eq : roots.rootOf u = roots.rootOf v := by
      unfold ComponentRoots.rootOf
      congr 1
      exact ConnectedComponent.sound hG
    rw [hroot_eq] at wu
    exact wu.reachable.symm.trans wv.reachable
  have hdist_eq : ∀ v : V, F.dist (roots.rootOf v) v = G.dist (roots.rootOf v) v := by
    intro v
    obtain ⟨w, hw⟩ := hwalk_to_root (bfsLevel G roots v) v rfl
    have hle : F.dist (roots.rootOf v) v ≤ G.dist (roots.rootOf v) v := by
      simpa [bfsLevel, SimpleGraph.bfsLayer_def] using (F.dist_le w).trans_eq hw
    have hge : G.dist (roots.rootOf v) v ≤ F.dist (roots.rootOf v) v := by
      have hFre : F.Reachable (roots.rootOf v) v := w.reachable
      obtain ⟨p, hp⟩ := hFre.exists_walk_length_eq_dist
      have := G.dist_le (p.map (Hom.ofLE hFleG))
      simpa [Walk.length_map, hp] using this
    omega
  have hacyc : F.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]
    intro v c hc
    -- Choose a vertex `u` in `c.support` maximizing `bfsLevel G roots`.
    have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨u, hu_mem, hu_max⟩ :=
      Finset.exists_max_image c.support.toFinset (bfsLevel G roots) hne
    have hu_supp : u ∈ c.support := List.mem_toFinset.mp hu_mem
    let c' : F.Walk u u := c.rotate u hu_supp
    have hc' : c'.IsCycle := hc.rotate hu_supp
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    cases hc'eq : c' with
    | nil =>
      rw [hc'eq] at hlen3
      simp at hlen3
    | cons h1 w1 =>
      rename_i a
      have hw1_len : 2 ≤ w1.length := by
        rw [hc'eq, Walk.length_cons] at hlen3; omega
      have hnodup : (Walk.cons h1 w1).edges.Nodup := hc'eq ▸ hc'.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnodup
      have hnotmem : s(u, a) ∉ w1.edges := hnodup.1
      have hw1_nnil : ¬ w1.Nil := fun h ↦ by
        cases h
        simp at hw1_len
      have hadj_pen : F.Adj w1.penultimate u := w1.adj_penultimate hw1_nnil
      have hcon : w1.dropLast.concat hadj_pen = w1 := w1.concat_dropLast hadj_pen
      have ha_supp : a ∈ c'.support := by
        rw [hc'eq, Walk.support_cons]
        exact List.mem_cons_of_mem u w1.start_mem_support
      have hpen_w1_supp : w1.penultimate ∈ w1.support := by
        rw [← congrArg Walk.support hcon, Walk.support_concat]
        exact List.mem_append_left _ w1.dropLast.end_mem_support
      have hpen_supp : w1.penultimate ∈ c'.support := by
        rw [hc'eq, Walk.support_cons]
        exact List.mem_cons_of_mem u hpen_w1_supp
      have ha_mem : a ∈ c.support := (Walk.mem_support_rotate_iff c u hu_supp).mp ha_supp
      have hpen_mem : w1.penultimate ∈ c.support :=
        (Walk.mem_support_rotate_iff c u hu_supp).mp hpen_supp
      have ha_le : bfsLevel G roots a ≤ bfsLevel G roots u :=
        hu_max a (List.mem_toFinset.mpr ha_mem)
      have hpen_le : bfsLevel G roots w1.penultimate ≤ bfsLevel G roots u :=
        hu_max w1.penultimate (List.mem_toFinset.mpr hpen_mem)
      have ha_eq : a = parent u := by
        rcases h1 with ⟨_, heq⟩ | ⟨hpar, heq⟩
        · exact heq.symm
        · have hl := hparent_level a hpar; rw [heq] at hl; omega
      have hpen_eq : w1.penultimate = parent u := by
        rcases hadj_pen with ⟨hpar, heq⟩ | ⟨_, heq⟩
        · have hl := hparent_level w1.penultimate hpar; rw [heq] at hl; omega
        · exact heq.symm
      have h_eq : a = w1.penultimate := ha_eq.trans hpen_eq.symm
      have hlast_mem : s(w1.penultimate, u) ∈ w1.edges := by
        rw [← hcon, Walk.edges_concat]
        simp
      have he_eq : s(u, a) = s(w1.penultimate, u) :=
        Sym2.eq_swap.trans (congrArg (fun x ↦ s(x, u)) h_eq)
      exact hnotmem (he_eq ▸ hlast_mem)
  exact ⟨F, hacyc, hFleG, hreach_eq, hdist_eq⟩

/-- Every connected graph `G` with a root vertex `r : V` admits a BFS spanning tree `T`
(`G.IsBFSTree T r`). -/
theorem exists_isBFSTree {G : SimpleGraph V} (hconn : G.Connected) (r : V) :
    ∃ T : SimpleGraph V, G.IsBFSTree T r := by
  obtain ⟨F, hF⟩ := exists_isBFSForest G (ComponentRoots.ofConnected hconn r)
  exact ⟨F, (isBFSForest_ofConnected_iff hconn r).mp hF⟩

end BFSForest

end Papers.arxiv_2210_00389
