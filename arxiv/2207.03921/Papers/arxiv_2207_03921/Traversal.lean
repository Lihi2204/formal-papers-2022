module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_03921.MeshAssembly
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Connected.Clopen

/-!
# Traversal of the Interaction Neighborhood

This module formalizes the graph-theoretic formulation and truncated breadth-first search
algorithm for traversing element interaction neighborhoods in nonlocal finite element assembly
from Section 2.5 of Manuel Klar, Christian Vollmann, and Volker Schulz, *`nlfem`: A flexible
2d FEM Code for Nonlocal Convection--Diffusion and Mechanics* (`arXiv:2207.03921v1`).

## Main declarations

- `Papers.«arxiv-2207.03921».adjacencyEdges`, `Papers.«arxiv-2207.03921».adjacencyGraph`,
  `Papers.«arxiv-2207.03921».adjacencyGraph_adj_iff_intersecting`: the element adjacency relation
  and simple graph on a finite mesh whose edges connect elements with intersecting closures.
- `Papers.«arxiv-2207.03921».interactionEdges`, `Papers.«arxiv-2207.03921».interactionGraph`,
  `Papers.«arxiv-2207.03921».interactingSet`,
  `Papers.«arxiv-2207.03921».inducedInteractionAdjGraph`: the interaction edge set from local
  stiffness blocks, symmetric interaction graph, interacting element set of a fixed element, and
  the adjacency subgraph induced on an interacting subset.
- `Papers.«arxiv-2207.03921».adjacencyGraph_le_interactionGraph`,
  `Papers.«arxiv-2207.03921».adjacencyGraph_le_euclideanInteractionGraph`: the adjacency graph is a
  spanning subgraph of the interaction graph whenever intersecting closures imply interaction (and
  unconditionally for Euclidean interaction at any positive horizon `δ > 0`).
- `Papers.«arxiv-2207.03921».literalStarGraph`,
  `Papers.«arxiv-2207.03921».connected_literalStarGraph`,
  `Papers.«arxiv-2207.03921».exists_literalStarGraph_connected_inducedAdj_disconnected`: the
  literal star graph on an interacting set is always connected when reflexive, whereas the induced
  adjacency subgraph on the same interacting set can be disconnected.
- `Papers.«arxiv-2207.03921».closedNeighborFinset`, `Papers.«arxiv-2207.03921».truncatedBfsLoop`,
  `Papers.«arxiv-2207.03921».truncatedBfs`:
  Algorithm 2 (truncated breadth-first traversal of the adjacency graph).
- `Papers.«arxiv-2207.03921».truncatedBfs_first_layer`,
  `Papers.«arxiv-2207.03921».truncatedBfs_first_layer_intersecting`,
  `Papers.«arxiv-2207.03921».truncatedBfs_sound`, `Papers.«arxiv-2207.03921».truncatedBfs_complete`,
  `Papers.«arxiv-2207.03921».truncatedBfs_incomplete_of_disconnected`:
  first-layer characterization, soundness, completeness under induced adjacency connectedness,
  and incompleteness when the induced adjacency subgraph is disconnected.
- `Papers.«arxiv-2207.03921».uShapedElem`, `Papers.«arxiv-2207.03921».uShapedSubdivision`,
  `Papers.«arxiv-2207.03921».uShapedSubdivision_assumption4_star_vs_bfs`,
  `Papers.«arxiv-2207.03921».uShapedInteracts`,
  `Papers.«arxiv-2207.03921».uShapedInteractsFromZero`,
  `Papers.«arxiv-2207.03921».instSymmUShapedInteracts`,
  `Papers.«arxiv-2207.03921».uShapedInteractsFromZero_iff`,
  `Papers.«arxiv-2207.03921».not_connected_inducedInteractionAdjGraph_uShapedElem`,
  `Papers.«arxiv-2207.03921».uShapedElem_assumption4_star_vs_bfs`: concrete 2D Euclidean U-shaped
  polyhedral subdivision of five closed rectangles at Euclidean horizon `δ = 9 / 10` whose global
  adjacency, global interaction, and per-element literal star graphs are all connected, yet whose
  induced adjacency subgraph on the interacting set of element `0` is disconnected so Algorithm 2
  fails to discover interacting element `4`.
- `Papers.«arxiv-2207.03921».connected_induced_adjacencyGraph_of_convex_cover`,
  `Papers.«arxiv-2207.03921».unitSquareTwoTriangles_connected_induced_adjacencyGraph`: finite
  closed covers of a convex hold-all domain induce connected adjacency subgraphs on every convex
  interaction region, instantiated on `unitSquareTwoTriangles.elem` over `[0, 1]²` and the closed
  ball of radius `1 / 2` centered at the origin.

## Source correspondence

- `subsec:traversal` / `graph:interactionEdges`: `adjacencyEdges`, `adjacencyGraph`,
  `interactionEdges`, `interactionGraph`, `adjacencyGraph_le_interactionGraph`, `interactingSet`,
  `inducedInteractionAdjGraph`.
- `assump:connectedInteraction`: `literalStarGraph`, `connected_literalStarGraph`,
  `exists_literalStarGraph_connected_inducedAdj_disconnected`, `uShapedElem`,
  `uShapedInteracts`, `uShapedInteractsFromZero`, `uShapedInteractsFromZero_iff`,
  `not_connected_inducedInteractionAdjGraph_uShapedElem`, `uShapedElem_assumption4_star_vs_bfs`.
- `fig:bfsFail`: `truncatedBfs_incomplete_of_disconnected`,
  `uShapedElem_assumption4_star_vs_bfs`.
- `fig:disconnected-domains`: `connected_induced_adjacencyGraph_of_convex_cover`,
  `unitSquareTwoTriangles_connected_induced_adjacencyGraph`.
- `alg:TraversalofInteratctionSet`: `closedNeighborFinset`, `truncatedBfsLoop`, `truncatedBfs`,
  `truncatedBfs_first_layer`, `truncatedBfs_sound`, `truncatedBfs_complete`.

## Formalization notes

In `subsec:traversal` (`assump:connectedInteraction`) of `arXiv:2207.03921v1`, the paper defines
the per-element subgraph $\mathbb{T}_{S_k} = (\mathcal{T}^h_k, E_{S_k})$ with edge set
$E_{S_k} = \{(\mathcal{E}_k, \mathcal{E}_\ell) \mid (\mathcal{E}_k, \mathcal{E}_\ell) \in E_S\}$
and assumes that $\mathbb{T}_{S_k}$ is connected. Literally, this edge set forms a star centered
at $\mathcal{E}_k$, which is automatically connected whenever $(\mathcal{E}_k, \mathcal{E}_k) \in
E_S$ (`connected_literalStarGraph`), so the assumption as literally written does not prevent the
induced adjacency subgraph on $\mathcal{T}^h_k$ from being disconnected, even on a connected 2D
polyhedral mesh with positive Euclidean ball horizon whose global adjacency and interaction
graphs are connected (`uShapedElem_assumption4_star_vs_bfs`,
`exists_literalStarGraph_connected_inducedAdj_disconnected`). The connectedness hypothesis
actually required for Algorithm 2 (`alg:TraversalofInteratctionSet`) to recover $\mathcal{T}^h_k$
is connectedness of the induced adjacency subgraph $\mathbb{T}_{adj}[\mathcal{T}^h_k]$
(`truncatedBfs_complete`).
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

/-! ### Adjacency and interaction graphs -/

section MeshGraphs

variable {K d J : ℕ}

/-- The set of pairs of element indices `(k, l)` whose element closures intersect. -/
def adjacencyEdges (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) : Set (Fin K × Fin K) :=
  {p | (closure (elem p.1) ∩ closure (elem p.2)).Nonempty}

theorem adjacencyEdges_def (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) :
    adjacencyEdges elem = {p | (closure (elem p.1) ∩ closure (elem p.2)).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_adjacencyEdges {elem : Fin K → Set (EuclideanSpace ℝ (Fin d))} {p : Fin K × Fin K} :
    p ∈ adjacencyEdges elem ↔ (closure (elem p.1) ∩ closure (elem p.2)).Nonempty :=
  Iff.rfl

/-- The simple adjacency graph on element indices `Fin K`, connecting distinct elements whose
closures have nonempty intersection. -/
def adjacencyGraph (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) : SimpleGraph (Fin K) where
  Adj k l := k ≠ l ∧ (closure (elem k) ∩ closure (elem l)).Nonempty
  symm := ⟨fun _ _ ⟨hne, x, hxk, hxl⟩ ↦ ⟨hne.symm, x, hxl, hxk⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem adjacencyGraph_def (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) (k l : Fin K) :
    (adjacencyGraph elem).Adj k l ↔
      k ≠ l ∧ (closure (elem k) ∩ closure (elem l)).Nonempty :=
  Iff.rfl

@[simp, grind =]
theorem adjacencyGraph_adj (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) (k l : Fin K) :
    (adjacencyGraph elem).Adj k l ↔
      k ≠ l ∧ (closure (elem k) ∩ closure (elem l)).Nonempty :=
  Iff.rfl

/-- Distinct elements of a `PolyhedralSubdivision` are adjacent in `adjacencyGraph T.elem` if and
only if they form an intersecting pair (`T.Intersecting k l`). -/
theorem adjacencyGraph_adj_iff_intersecting (T : PolyhedralSubdivision d K) (k l : Fin K) :
    (adjacencyGraph T.elem).Adj k l ↔ k ≠ l ∧ T.Intersecting k l :=
  Iff.rfl

/-- The set of pairs of element indices `(k, l)` for which the local stiffness block `A k l` has
at least one nonzero entry. -/
def interactionEdges (A : Fin K → Fin K → Fin J → Fin J → ℝ) : Set (Fin K × Fin K) :=
  {p | ∃ i j, A p.1 p.2 i j ≠ 0}

theorem interactionEdges_def (A : Fin K → Fin K → Fin J → Fin J → ℝ) :
    interactionEdges A = {p | ∃ i j, A p.1 p.2 i j ≠ 0} :=
  rfl

@[simp, grind =]
theorem mem_interactionEdges {A : Fin K → Fin K → Fin J → Fin J → ℝ} {p : Fin K × Fin K} :
    p ∈ interactionEdges A ↔ ∃ i j, A p.1 p.2 i j ≠ 0 :=
  Iff.rfl

/-- The simple interaction graph on `Fin K` induced by a symmetric interaction relation
`interacts`. -/
def interactionGraph (interacts : Fin K → Fin K → Prop) (hsym : Std.Symm interacts) :
    SimpleGraph (Fin K) where
  Adj k l := k ≠ l ∧ interacts k l
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, hsym.symm _ _ h⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem interactionGraph_def (interacts : Fin K → Fin K → Prop) (hsym : Std.Symm interacts)
    (k l : Fin K) :
    (interactionGraph interacts hsym).Adj k l ↔ k ≠ l ∧ interacts k l :=
  Iff.rfl

@[simp, grind =]
theorem interactionGraph_adj (interacts : Fin K → Fin K → Prop) (hsym : Std.Symm interacts)
    (k l : Fin K) :
    (interactionGraph interacts hsym).Adj k l ↔ k ≠ l ∧ interacts k l :=
  Iff.rfl

/-- Whenever intersecting element closures imply interaction, the adjacency graph is a spanning
subgraph of the interaction graph. -/
theorem adjacencyGraph_le_interactionGraph
    (elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    (interacts : Fin K → Fin K → Prop) (hsym : Std.Symm interacts)
    (h : ∀ k l, (closure (elem k) ∩ closure (elem l)).Nonempty → interacts k l) :
    adjacencyGraph elem ≤ interactionGraph interacts hsym :=
  fun k l ⟨hne, hinter⟩ ↦ ⟨hne, h k l hinter⟩

/-- For any positive interaction horizon `δ > 0`, the adjacency graph is a spanning subgraph of the
Euclidean ball interaction graph on `elem`. -/
theorem adjacencyGraph_le_euclideanInteractionGraph
    (elem : Fin K → Set (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ) :
    adjacencyGraph elem ≤
      interactionGraph (fun k l ↦ ∃ x ∈ elem k, ∃ y ∈ elem l, ‖x - y‖ ≤ δ)
        ⟨fun _ _ ⟨x, hx, y, hy, hxy⟩ ↦ ⟨y, hy, x, hx, by rwa [norm_sub_rev]⟩⟩ := by
  refine adjacencyGraph_le_interactionGraph elem _ _ fun k l ⟨z, hzk, hzl⟩ ↦ ?_
  rw [Metric.mem_closure_iff] at hzk hzl
  obtain ⟨x, hxk, hzx⟩ := hzk (δ / 2) (half_pos hδ)
  obtain ⟨y, hyl, hzy⟩ := hzl (δ / 2) (half_pos hδ)
  refine ⟨x, hxk, y, hyl, ?_⟩
  rw [← dist_eq_norm]
  calc
    dist x y ≤ dist x z + dist z y := dist_triangle x z y
    _ = dist z x + dist z y := by rw [dist_comm x z]
    _ ≤ δ / 2 + δ / 2 := add_le_add hzx.le hzy.le
    _ = δ := add_halves δ

/-- The set of element indices interacting with a fixed element `k`. -/
def interactingSet (interacts : Fin K → Fin K → Prop) (k : Fin K) : Set (Fin K) :=
  {l | interacts k l}

theorem interactingSet_def (interacts : Fin K → Fin K → Prop) (k : Fin K) :
    interactingSet interacts k = {l | interacts k l} :=
  rfl

@[simp, grind =]
theorem mem_interactingSet {interacts : Fin K → Fin K → Prop} {k l : Fin K} :
    l ∈ interactingSet interacts k ↔ interacts k l :=
  Iff.rfl

end MeshGraphs

section InducedGraph

variable {V : Type*}

/-- The adjacency subgraph induced on a subset `S` of vertices. -/
def inducedInteractionAdjGraph (G_adj : SimpleGraph V) (S : Set V) : SimpleGraph S :=
  G_adj.induce S

theorem inducedInteractionAdjGraph_def (G_adj : SimpleGraph V) (S : Set V) :
    inducedInteractionAdjGraph G_adj S = G_adj.induce S :=
  rfl

@[simp, grind =]
theorem inducedInteractionAdjGraph_adj (G_adj : SimpleGraph V) (S : Set V) (u v : S) :
    (inducedInteractionAdjGraph G_adj S).Adj u v ↔ G_adj.Adj u.1 v.1 :=
  Iff.rfl

/-! ### Literal star-graph discrepancy -/

/-- The undirected simple graph on `{l : V // interacts k l}` whose edges connect distinct
vertices whenever one of the endpoints is `k`. -/
def literalStarGraph (interacts : V → V → Prop) (k : V) :
    SimpleGraph {l : V // interacts k l} where
  Adj u v := u ≠ v ∧ (u.1 = k ∨ v.1 = k)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem literalStarGraph_def (interacts : V → V → Prop) (k : V)
    (u v : {l : V // interacts k l}) :
    (literalStarGraph interacts k).Adj u v ↔ u ≠ v ∧ (u.1 = k ∨ v.1 = k) :=
  Iff.rfl

@[simp, grind =]
theorem literalStarGraph_adj (interacts : V → V → Prop) (k : V)
    (u v : {l : V // interacts k l}) :
    (literalStarGraph interacts k).Adj u v ↔ u ≠ v ∧ (u.1 = k ∨ v.1 = k) :=
  Iff.rfl

/-- Whenever `k` interacts with itself, the literal star graph centered at `k` is connected
(every vertex reaches `⟨k, hk⟩` in at most one step). -/
theorem connected_literalStarGraph (interacts : V → V → Prop) (k : V) (hk : interacts k k) :
    (literalStarGraph interacts k).Connected := by
  have hnonempty : Nonempty {l : V // interacts k l} := ⟨⟨k, hk⟩⟩
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have hreach_root : ∀ w : {l : V // interacts k l},
      (literalStarGraph interacts k).Reachable w ⟨k, hk⟩ := by
    intro w
    by_cases hwk : w = ⟨k, hk⟩
    · rw [hwk]
    · exact SimpleGraph.Adj.reachable ⟨hwk, Or.inr rfl⟩
  exact (hreach_root u).trans (hreach_root v).symm

end InducedGraph

/-! ### Algorithm 2: Truncated breadth-first search -/

section TruncatedBfs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed neighborhood finset of `u` in `G_adj`, consisting of `u` together with all
adjacent vertices in `G_adj`. -/
def closedNeighborFinset (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj] (u : V) : Finset V :=
  insert u (G_adj.neighborFinset u)

theorem closedNeighborFinset_def (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj] (u : V) :
    closedNeighborFinset G_adj u = insert u (G_adj.neighborFinset u) :=
  rfl

@[simp, grind =]
theorem mem_closedNeighborFinset (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj] (u v : V) :
    v ∈ closedNeighborFinset G_adj u ↔ v = u ∨ G_adj.Adj u v := by
  simp [closedNeighborFinset]

/-- The fuel-bounded loop of Algorithm 2 (truncated breadth-first search). Given remaining fuel,
a FIFO queue of vertices, the set of visited vertices, and the set of discovered interacting
vertices, it returns the final `(visited, found)` pair. -/
noncomputable def truncatedBfsLoop (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) :
    ℕ → List V → Finset V → Finset V → Finset V × Finset V
  | 0, _, visited, found => (visited, found)
  | _ + 1, [], visited, found => (visited, found)
  | f + 1, u :: rest, visited, found =>
    let unvisited := (closedNeighborFinset G_adj u).toList.filter (fun v ↦ decide (v ∉ visited))
    let newFound := unvisited.filter isInteracting
    truncatedBfsLoop G_adj isInteracting f (rest ++ newFound)
      (visited ∪ closedNeighborFinset G_adj u) (found ∪ newFound.toFinset)

@[simp, grind =]
theorem truncatedBfsLoop_zero (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (queue : List V) (visited found : Finset V) :
    truncatedBfsLoop G_adj isInteracting 0 queue visited found = (visited, found) :=
  rfl

@[simp, grind =]
theorem truncatedBfsLoop_nil (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (fuel : ℕ) (visited found : Finset V) :
    truncatedBfsLoop G_adj isInteracting fuel [] visited found = (visited, found) := by
  cases fuel <;> rfl

theorem truncatedBfsLoop_succ_cons (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (f : ℕ) (u : V) (rest : List V) (visited found : Finset V) :
    truncatedBfsLoop G_adj isInteracting (f + 1) (u :: rest) visited found =
      let unvisited := (closedNeighborFinset G_adj u).toList.filter (fun v ↦ decide (v ∉ visited))
      let newFound := unvisited.filter isInteracting
      truncatedBfsLoop G_adj isInteracting f (rest ++ newFound)
        (visited ∪ closedNeighborFinset G_adj u) (found ∪ newFound.toFinset) :=
  rfl

/-- Algorithm 2: truncated breadth-first traversal of `G_adj` starting from `root`, evaluating
`isInteracting` on newly encountered closed neighbors and returning `(visited, found)`. -/
noncomputable def truncatedBfs (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) : Finset V × Finset V :=
  truncatedBfsLoop G_adj isInteracting (Fintype.card V + 2) [root] ∅ ∅

theorem truncatedBfs_def (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) :
    truncatedBfs G_adj isInteracting root =
      truncatedBfsLoop G_adj isInteracting (Fintype.card V + 2) [root] ∅ ∅ :=
  rfl

/-- After one step of `truncatedBfsLoop` from `[root]` with empty visited and found sets, the set
of evaluated/visited vertices is precisely `closedNeighborFinset G_adj root`. -/
theorem truncatedBfs_first_layer (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) :
    (truncatedBfsLoop G_adj isInteracting 1 [root] ∅ ∅).1 = closedNeighborFinset G_adj root := by
  simp [truncatedBfsLoop]

/-- In a `PolyhedralSubdivision`, the first layer of `truncatedBfsLoop` on `adjacencyGraph T.elem`
from a nonempty root element `root` consists precisely of the elements `l` with `T.Intersecting
root l`. -/
theorem truncatedBfs_first_layer_intersecting {d K : ℕ} (T : PolyhedralSubdivision d K)
    [DecidableRel (adjacencyGraph T.elem).Adj]
    (isInteracting : Fin K → Bool) (root : Fin K) (hroot : (T.elem root).Nonempty)
    (l : Fin K) :
    l ∈ (truncatedBfsLoop (adjacencyGraph T.elem) isInteracting 1 [root] ∅ ∅).1 ↔
      T.Intersecting root l := by
  rw [truncatedBfs_first_layer, mem_closedNeighborFinset, adjacencyGraph_adj]
  constructor
  · rintro (rfl | ⟨_, hinter⟩)
    · exact T.intersecting_refl hroot
    · exact hinter
  · intro hinter
    by_cases h : l = root
    · exact Or.inl h
    · exact Or.inr ⟨Ne.symm h, hinter⟩

private lemma mem_newFound_iff (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (u : V) (visited : Finset V) (v : V) :
    v ∈ ((closedNeighborFinset G_adj u).toList.filter
      (fun w ↦ decide (w ∉ visited))).filter isInteracting ↔
      (v = u ∨ G_adj.Adj u v) ∧ v ∉ visited ∧ isInteracting v = true := by
  simp only [List.mem_filter, Finset.mem_toList, mem_closedNeighborFinset, decide_eq_true_eq]
  tauto

private lemma length_newFound_le_card_sdiff (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (u : V) (visited : Finset V) :
    (((closedNeighborFinset G_adj u).toList.filter
      (fun w ↦ decide (w ∉ visited))).filter isInteracting).length ≤
      (closedNeighborFinset G_adj u \ visited).card := by
  have hnodup :
      (((closedNeighborFinset G_adj u).toList.filter
        (fun w ↦ decide (w ∉ visited))).filter isInteracting).Nodup :=
    ((Finset.nodup_toList _).filter _).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_le_card ?_
  intro v hv
  rw [List.mem_toFinset, mem_newFound_iff] at hv
  rw [Finset.mem_sdiff, mem_closedNeighborFinset]
  exact ⟨hv.1, hv.2.1⟩

private lemma truncatedBfsLoop_inv_sound (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) :
    ∀ (fuel : ℕ) (queue : List V) (visited found : Finset V),
      (∀ w ∈ queue, ∃ hw : w = root ∨ isInteracting w = true,
        (G_adj.induce {x | x = root ∨ isInteracting x = true}).Reachable
          ⟨root, Or.inl rfl⟩ ⟨w, hw⟩) →
      (∀ w ∈ found, ∃ hw : isInteracting w = true,
        (G_adj.induce {x | x = root ∨ isInteracting x = true}).Reachable
          ⟨root, Or.inl rfl⟩ ⟨w, Or.inr hw⟩) →
      ∀ v ∈ (truncatedBfsLoop G_adj isInteracting fuel queue visited found).2,
        ∃ hv : isInteracting v = true,
          (G_adj.induce {x | x = root ∨ isInteracting x = true}).Reachable
            ⟨root, Or.inl rfl⟩ ⟨v, Or.inr hv⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro queue visited found _ hfound v hv
    simp only [truncatedBfsLoop] at hv
    obtain ⟨hi, hr⟩ := hfound v hv
    exact ⟨hi, hr⟩
  | succ f ih =>
    intro queue visited found hqueue hfound
    cases queue with
    | nil =>
      intro v hv
      simp only [truncatedBfsLoop] at hv
      obtain ⟨hi, hr⟩ := hfound v hv
      exact ⟨hi, hr⟩
    | cons u rest =>
      simp only [truncatedBfsLoop]
      let unvisited := (closedNeighborFinset G_adj u).toList.filter (fun v ↦ decide (v ∉ visited))
      let newFound := unvisited.filter isInteracting
      obtain ⟨hu_mem, hu_reach⟩ := hqueue u List.mem_cons_self
      have hnew_prop : ∀ w ∈ newFound, ∃ hw : isInteracting w = true,
          (G_adj.induce {x | x = root ∨ isInteracting x = true}).Reachable
            ⟨root, Or.inl rfl⟩ ⟨w, Or.inr hw⟩ := by
        intro w hw
        have hwm := (mem_newFound_iff G_adj isInteracting u visited w).mp hw
        refine ⟨hwm.2.2, ?_⟩
        rcases hwm.1 with rfl | hadj
        · simpa using hu_reach
        · exact hu_reach.trans (SimpleGraph.Adj.reachable hadj)
      refine ih (rest ++ newFound) (visited ∪ closedNeighborFinset G_adj u)
        (found ∪ newFound.toFinset) ?_ ?_
      · intro w hw
        rw [List.mem_append] at hw
        rcases hw with hw | hw
        · exact hqueue w (List.mem_cons_of_mem u hw)
        · obtain ⟨hwi, hwr⟩ := hnew_prop w hw
          exact ⟨Or.inr hwi, hwr⟩
      · intro w hw
        rw [Finset.mem_union] at hw
        rcases hw with hw | hw
        · exact hfound w hw
        · rw [List.mem_toFinset] at hw
          exact hnew_prop w hw

/-- Soundness of Algorithm 2: every vertex returned in `found` satisfies `isInteracting v = true`
and is reachable from `root` in the adjacency subgraph induced on
`{w | w = root ∨ isInteracting w = true}`. -/
theorem truncatedBfs_sound (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) {v : V}
    (hv : v ∈ (truncatedBfs G_adj isInteracting root).2) :
    ∃ hvi : isInteracting v = true,
      (G_adj.induce {w | w = root ∨ isInteracting w = true}).Reachable
        ⟨root, Or.inl rfl⟩ ⟨v, Or.inr hvi⟩ := by
  refine truncatedBfsLoop_inv_sound G_adj isInteracting root (Fintype.card V + 2) [root] ∅ ∅
    ?_ ?_ v hv
  · intro w hw
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨Or.inl rfl, SimpleGraph.Reachable.refl _⟩
  · intro w hw
    simp at hw

private lemma truncatedBfsLoop_inv_complete (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) :
    ∀ (fuel : ℕ) (queue : List V) (visited found : Finset V),
      queue.length + (Finset.univ \ visited).card ≤ fuel →
      (∀ w ∈ visited, isInteracting w = true → w ∈ found) →
      (∀ w ∈ found, w ∉ queue → ∀ y, G_adj.Adj w y → y ∈ visited) →
      ∀ w ∈ (truncatedBfsLoop G_adj isInteracting fuel queue visited found).2,
        ∀ y, G_adj.Adj w y → isInteracting y = true →
          y ∈ (truncatedBfsLoop G_adj isInteracting fuel queue visited found).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro queue visited found hfuel hvis hclosed
    have hq : queue = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hq
    simp only [truncatedBfsLoop]
    intro w hw y hadj hyi
    exact hvis y (hclosed w hw (by simp) y hadj) hyi
  | succ f ih =>
    intro queue visited found hfuel hvis hclosed
    cases queue with
    | nil =>
      simp only [truncatedBfsLoop]
      intro w hw y hadj hyi
      exact hvis y (hclosed w hw (by simp) y hadj) hyi
    | cons u rest =>
      simp only [truncatedBfsLoop]
      let unvisited := (closedNeighborFinset G_adj u).toList.filter (fun v ↦ decide (v ∉ visited))
      let newFound := unvisited.filter isInteracting
      have hcard_split :
          (Finset.univ \ (visited ∪ closedNeighborFinset G_adj u)).card +
            (closedNeighborFinset G_adj u \ visited).card =
            (Finset.univ \ visited).card := by
        have hdisj : Disjoint (Finset.univ \ (visited ∪ closedNeighborFinset G_adj u))
            (closedNeighborFinset G_adj u \ visited) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_sdiff, Finset.mem_union] at hx1 hx2
          exact hx1.2 (Or.inr hx2.1)
        have hunion : (Finset.univ \ (visited ∪ closedNeighborFinset G_adj u)) ∪
            (closedNeighborFinset G_adj u \ visited) = Finset.univ \ visited := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
          tauto
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hlen_le : newFound.length ≤ (closedNeighborFinset G_adj u \ visited).card :=
        length_newFound_le_card_sdiff G_adj isInteracting u visited
      have hfuel' :
          (rest ++ newFound).length +
            (Finset.univ \ (visited ∪ closedNeighborFinset G_adj u)).card ≤ f := by
        simp only [List.length_cons, List.length_append] at hfuel ⊢
        omega
      have hvis' : ∀ w ∈ visited ∪ closedNeighborFinset G_adj u,
          isInteracting w = true → w ∈ found ∪ newFound.toFinset := by
        intro w hw hwi
        rw [Finset.mem_union] at hw ⊢
        rcases hw with hw | hw
        · exact Or.inl (hvis w hw hwi)
        · by_cases hwv : w ∈ visited
          · exact Or.inl (hvis w hwv hwi)
          · refine Or.inr ?_
            rw [List.mem_toFinset, mem_newFound_iff]
            exact ⟨(mem_closedNeighborFinset G_adj u w).mp hw, hwv, hwi⟩
      have hclosed' : ∀ w ∈ found ∪ newFound.toFinset, w ∉ rest ++ newFound →
          ∀ y, G_adj.Adj w y → y ∈ visited ∪ closedNeighborFinset G_adj u := by
        intro w hw hwnot y hadj
        rw [List.mem_append, not_or] at hwnot
        rw [Finset.mem_union] at hw ⊢
        rcases hw with hw | hw
        · by_cases hwu : w = u
          · subst hwu
            exact Or.inr ((mem_closedNeighborFinset G_adj w y).mpr (Or.inr hadj))
          · refine Or.inl (hclosed w hw ?_ y hadj)
            simp [hwu, hwnot.1]
        · rw [List.mem_toFinset] at hw
          exact absurd hw hwnot.2
      exact ih (rest ++ newFound) (visited ∪ closedNeighborFinset G_adj u)
        (found ∪ newFound.toFinset) hfuel' hvis' hclosed'

private lemma truncatedBfsLoop_found_subset (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) :
    ∀ (fuel : ℕ) (queue : List V) (visited found : Finset V),
      found ⊆ (truncatedBfsLoop G_adj isInteracting fuel queue visited found).2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _
    exact Finset.Subset.refl _
  | succ f ih =>
    intro queue visited found
    cases queue with
    | nil => exact Finset.Subset.refl _
    | cons u rest =>
      simp only [truncatedBfsLoop]
      exact Finset.subset_union_left.trans (ih _ _ _)

/-- Completeness of Algorithm 2: if `root` interacts and the adjacency subgraph induced on the
interacting vertices is connected, then `truncatedBfs` discovers every interacting vertex. -/
theorem truncatedBfs_complete (G_adj : SimpleGraph V) [DecidableRel G_adj.Adj]
    (isInteracting : V → Bool) (root : V) (hroot : isInteracting root = true)
    (hconn : (G_adj.induce {w | isInteracting w = true}).Connected) :
    (truncatedBfs G_adj isInteracting root).2 =
      Finset.univ.filter (fun w ↦ isInteracting w = true) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hv
    exact (truncatedBfs_sound G_adj isInteracting root hv).1
  · intro hvi
    have hroot_found : root ∈ (truncatedBfs G_adj isInteracting root).2 := by
      have hstep : truncatedBfs G_adj isInteracting root =
          truncatedBfsLoop G_adj isInteracting (Fintype.card V + 1)
            (((closedNeighborFinset G_adj root).toList.filter
              (fun w ↦ decide (w ∉ (∅ : Finset V)))).filter isInteracting)
            (∅ ∪ closedNeighborFinset G_adj root)
            (∅ ∪ (((closedNeighborFinset G_adj root).toList.filter
              (fun w ↦ decide (w ∉ (∅ : Finset V)))).filter isInteracting).toFinset) := rfl
      rw [hstep]
      refine truncatedBfsLoop_found_subset G_adj isInteracting _ _ _ _ ?_
      simp [hroot]
    have hclosed : ∀ w ∈ (truncatedBfs G_adj isInteracting root).2,
        ∀ y, G_adj.Adj w y → isInteracting y = true →
          y ∈ (truncatedBfs G_adj isInteracting root).2 := by
      refine truncatedBfsLoop_inv_complete G_adj isInteracting (Fintype.card V + 2) [root] ∅ ∅
        ?_ ?_ ?_
      · simp only [List.length_singleton, Finset.sdiff_empty, Finset.card_univ]
        omega
      · intro w hw; simp at hw
      · intro w hw; simp at hw
    obtain ⟨p⟩ := hconn ⟨root, hroot⟩ ⟨v, hvi⟩
    have hwalk : ∀ {a b : {w : V // isInteracting w = true}},
        (G_adj.induce {w | isInteracting w = true}).Walk a b →
        a.1 ∈ (truncatedBfs G_adj isInteracting root).2 →
        b.1 ∈ (truncatedBfs G_adj isInteracting root).2 := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons x y z hadj _ ih =>
        intro hx
        exact ih (hclosed x.1 hx y.1 hadj y.2)
    exact hwalk p hroot_found

end TruncatedBfs

/-! ### Explicit 3-element counterexamples -/

section Counterexamples

/-- The 3-vertex path graph `0 — 1 — 2` on `Fin 3`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨by decide⟩

/-- Decidability of adjacency in `path3Graph`. -/
instance instDecidableRelPath3GraphAdj : DecidableRel path3Graph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

theorem path3Graph_def (u v : Fin 3) :
    path3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

@[simp, grind =]
theorem path3Graph_adj (u v : Fin 3) :
    path3Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

private lemma path3_walk_eq_zero_of_avoid_one {P : Fin 3 → Prop} (hP : ∀ w, P w → w ≠ 1)
    {a b : {w : Fin 3 // P w}} (w : (path3Graph.induce {x | P x}).Walk a b) (ha : a.1 = 0) :
    b.1 = 0 := by
  induction w with
  | nil => exact ha
  | @cons x y z hadj _ _ =>
    have hy1 : y.1 ≠ 1 := hP y.1 y.2
    have hxy : path3Graph.Adj x.1 y.1 := hadj
    rw [path3Graph_adj, ha] at hxy
    rcases hxy with ⟨_, hy⟩ | ⟨h01, _⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
    · exact absurd hy hy1
    · exact absurd h01 (by decide)
    · exact absurd h01 (by decide)
    · exact absurd h02 (by decide)

private lemma not_connected_path3_induce :
    ¬ (path3Graph.induce {w : Fin 3 | w ≠ 1}).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨0, by decide⟩ ⟨2, by decide⟩
  have h20 : (2 : Fin 3) = 0 :=
    path3_walk_eq_zero_of_avoid_one (fun _ hw ↦ hw) p rfl
  exact absurd h20 (by decide)

private lemma two_notMem_truncatedBfs_path3 :
    (2 : Fin 3) ∉ (truncatedBfs path3Graph (fun w ↦ decide (w ≠ 1)) 0).2 := by
  intro hmem
  obtain ⟨_, hreach⟩ := truncatedBfs_sound path3Graph (fun w ↦ decide (w ≠ 1)) 0 hmem
  obtain ⟨p⟩ := hreach
  have hP : ∀ w : Fin 3, w = 0 ∨ decide (w ≠ 1) = true → w ≠ 1 := by
    intro w hw
    rcases hw with rfl | hne
    · decide
    · simpa using hne
  have h20 : (2 : Fin 3) = 0 := path3_walk_eq_zero_of_avoid_one hP p rfl
  exact absurd h20 (by decide)

/-- Witness of the literal star-graph discrepancy: on the 3-element path `0 — 1 — 2` with
symmetric interaction relation whose interacting set from `0` is `{0, 2}`, the literal star graph
centered at `0` is connected, yet the induced adjacency subgraph on `{0, 2}` is disconnected and
Algorithm 2 fails to discover `2` from `0`. -/
theorem exists_literalStarGraph_connected_inducedAdj_disconnected :
    ∃ (G_adj : SimpleGraph (Fin 3)) (_ : DecidableRel G_adj.Adj)
      (interacts : Fin 3 → Fin 3 → Prop) (isInteracting : Fin 3 → Bool),
      Std.Symm interacts ∧
      (∀ l, interacts 0 l ↔ isInteracting l = true) ∧
      interacts 0 0 ∧
      interacts 0 2 ∧
      (literalStarGraph interacts 0).Connected ∧
      ¬ (inducedInteractionAdjGraph G_adj {l | interacts 0 l}).Connected ∧
      (2 : Fin 3) ∉ (truncatedBfs G_adj isInteracting 0).2 := by
  refine ⟨path3Graph, inferInstance, fun k l ↦ k ≠ 1 ∧ l ≠ 1, fun l ↦ decide (l ≠ 1),
    ⟨fun _ _ ⟨hk, hl⟩ ↦ ⟨hl, hk⟩⟩, ?_, by decide, by decide, ?_, ?_,
    two_notMem_truncatedBfs_path3⟩
  · intro l
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    simp [h01]
  · exact connected_literalStarGraph (fun k l ↦ k ≠ 1 ∧ l ≠ 1) 0 (by decide)
  · have hset : {l : Fin 3 | (0 : Fin 3) ≠ 1 ∧ l ≠ 1} = {w : Fin 3 | w ≠ 1} := by
      ext l
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      simp [h01]
    rw [inducedInteractionAdjGraph_def, hset]
    exact not_connected_path3_induce

/-- Incompleteness of Algorithm 2 on a disconnected interaction neighborhood: on the 3-element
path `0 — 1 — 2` with `isInteracting = (fun w ↦ decide (w ≠ 1))`, vertex `2` satisfies
`isInteracting 2 = true` yet is not discovered by `truncatedBfs` starting from `0`. -/
theorem truncatedBfs_incomplete_of_disconnected :
    ∃ (G_adj : SimpleGraph (Fin 3)) (_ : DecidableRel G_adj.Adj) (isInteracting : Fin 3 → Bool),
      isInteracting 0 = true ∧
      isInteracting 2 = true ∧
      (2 : Fin 3) ∉ (truncatedBfs G_adj isInteracting 0).2 :=
  ⟨path3Graph, inferInstance, fun w ↦ decide (w ≠ 1), by decide, by decide,
    two_notMem_truncatedBfs_path3⟩

end Counterexamples

/-! ### 2D Euclidean U-shaped polyhedral domain counterexample -/

section UShapedCounterexample

/-- Five closed axis-aligned rectangles in `ℝ²` partitioning a U-shaped polyhedral domain:
a left vertical arm (`0`, `1`, `2`), a bottom horizontal base (`3`), and a right vertical arm
(`4`) separated from the left arm by a horizontal gap of width `3 / 5`. -/
def uShapedElem : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))
  | ⟨0, _⟩ => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 2 3}
  | ⟨1, _⟩ => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 2}
  | ⟨2, _⟩ => {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1}
  | ⟨3, _⟩ => {p | p 0 ∈ Set.Icc 1 (13 / 5) ∧ p 1 ∈ Set.Icc 0 (4 / 5)}
  | ⟨4, _⟩ => {p | p 0 ∈ Set.Icc (8 / 5) (13 / 5) ∧ p 1 ∈ Set.Icc (4 / 5) 3}

@[simp, grind =]
theorem uShapedElem_zero :
    uShapedElem 0 = {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 2 3} :=
  rfl

@[simp, grind =]
theorem uShapedElem_one :
    uShapedElem 1 = {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 1 2} :=
  rfl

@[simp, grind =]
theorem uShapedElem_two :
    uShapedElem 2 = {p | p 0 ∈ Set.Icc 0 1 ∧ p 1 ∈ Set.Icc 0 1} :=
  rfl

@[simp, grind =]
theorem uShapedElem_three :
    uShapedElem 3 = {p | p 0 ∈ Set.Icc 1 (13 / 5) ∧ p 1 ∈ Set.Icc 0 (4 / 5)} :=
  rfl

@[simp, grind =]
theorem uShapedElem_four :
    uShapedElem 4 = {p | p 0 ∈ Set.Icc (8 / 5) (13 / 5) ∧ p 1 ∈ Set.Icc (4 / 5) 3} :=
  rfl

/-- Euclidean ball interaction relation on `uShapedElem` with positive horizon `δ = 9 / 10`. -/
def uShapedInteracts (k l : Fin 5) : Prop :=
  ∃ x ∈ uShapedElem k, ∃ y ∈ uShapedElem l, ‖x - y‖ ≤ 9 / 10

theorem uShapedInteracts_def (k l : Fin 5) :
    uShapedInteracts k l ↔
      ∃ x ∈ uShapedElem k, ∃ y ∈ uShapedElem l, ‖x - y‖ ≤ 9 / 10 :=
  Iff.rfl

/-- Symmetry of the Euclidean ball interaction relation `uShapedInteracts`. -/
instance instSymmUShapedInteracts : Std.Symm uShapedInteracts where
  symm _ _ := by
    rintro ⟨x, hx, y, hy, hnorm⟩
    exact ⟨y, hy, x, hx, by rwa [norm_sub_rev]⟩

/-- Boolean indicator of interaction with element `0` on `uShapedElem` at horizon `δ = 9 / 10`. -/
def uShapedInteractsFromZero (l : Fin 5) : Bool :=
  decide (l = 0 ∨ l = 1 ∨ l = 4)

theorem uShapedInteractsFromZero_def (l : Fin 5) :
    uShapedInteractsFromZero l = decide (l = 0 ∨ l = 1 ∨ l = 4) :=
  rfl

private def uPt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then a else b)

private lemma uPt_zero (a b : ℝ) : uPt a b 0 = a := rfl

private lemma uPt_one (a b : ℝ) : uPt a b 1 = b := rfl

private lemma norm_sq_sub_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (x - y), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma isClosed_rect2 (a b c d : ℝ) :
    IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc a b ∧ p 1 ∈ Set.Icc c d} :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))

private lemma isClosed_uShapedElem (k : Fin 5) : IsClosed (uShapedElem k) :=
  match k with
  | ⟨0, _⟩ => isClosed_rect2 _ _ _ _
  | ⟨1, _⟩ => isClosed_rect2 _ _ _ _
  | ⟨2, _⟩ => isClosed_rect2 _ _ _ _
  | ⟨3, _⟩ => isClosed_rect2 _ _ _ _
  | ⟨4, _⟩ => isClosed_rect2 _ _ _ _

private lemma closure_uShapedElem (k : Fin 5) : closure (uShapedElem k) = uShapedElem k :=
  (isClosed_uShapedElem k).closure_eq

private lemma uShapedElem_nonempty (k : Fin 5) : (uShapedElem k).Nonempty := by
  rcases (by decide : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) k with
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨uPt 0 2, by norm_num [uShapedElem_zero, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 0 1, by norm_num [uShapedElem_one, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 0 0, by norm_num [uShapedElem_two, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 1 0, by norm_num [uShapedElem_three, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 2 1, by norm_num [uShapedElem_four, Set.mem_Icc, uPt_zero, uPt_one]⟩

private lemma uShapedInteracts_refl (k : Fin 5) : uShapedInteracts k k := by
  obtain ⟨x, hx⟩ := uShapedElem_nonempty k
  exact ⟨x, hx, x, hx, by norm_num⟩

private lemma not_uShapedInteracts_zero_of_y1_le {l : Fin 5}
    (hl : ∀ y ∈ uShapedElem l, y 1 ≤ 1) : ¬ uShapedInteracts 0 l := by
  rintro ⟨x, hx, y, hy, hnorm⟩
  have hx1 : 2 ≤ x 1 := hx.2.1
  have hy1 : y 1 ≤ 1 := hl y hy
  have hsq := norm_sq_sub_eq x y
  nlinarith [norm_nonneg (x - y), sq_nonneg (x 0 - y 0)]

/-- Element `0` of `uShapedElem` interacts at Euclidean horizon `δ = 9 / 10` precisely with
elements `0`, `1`, and `4`. -/
theorem uShapedInteractsFromZero_iff :
    ∀ l : Fin 5, uShapedInteractsFromZero l = true ↔ uShapedInteracts 0 l := by
  intro l
  rcases (by decide : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) l with
    rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun _ ↦ uShapedInteracts_refl 0, fun _ ↦ by decide⟩
  · refine ⟨fun _ ↦ ⟨uPt 0 2, ?_, uPt 0 2, ?_, by norm_num⟩, fun _ ↦ by decide⟩
    · norm_num [uShapedElem_zero, Set.mem_Icc, uPt_zero, uPt_one]
    · norm_num [uShapedElem_one, Set.mem_Icc, uPt_zero, uPt_one]
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim ?_⟩
    refine not_uShapedInteracts_zero_of_y1_le (fun _ hy ↦ ?_) h
    simp only [uShapedElem_two, Set.mem_ofPred_eq] at hy
    exact hy.2.2
  · refine ⟨fun h ↦ absurd h (by decide), fun h ↦ False.elim ?_⟩
    refine not_uShapedInteracts_zero_of_y1_le (fun _ hy ↦ ?_) h
    simp only [uShapedElem_three, Set.mem_ofPred_eq] at hy
    linarith [hy.2.2]
  · refine ⟨fun _ ↦ ⟨uPt 1 2, ?_, uPt (8 / 5) 2, ?_, ?_⟩, fun _ ↦ by decide⟩
    · norm_num [uShapedElem_zero, Set.mem_Icc, uPt_zero, uPt_one]
    · norm_num [uShapedElem_four, Set.mem_Icc, uPt_zero, uPt_one]
    · have hsq : ‖uPt 1 2 - uPt (8 / 5) 2‖ ^ 2 = 9 / 25 := by
        rw [norm_sq_sub_eq]
        norm_num [uPt_zero, uPt_one]
      nlinarith [norm_nonneg (uPt 1 2 - uPt (8 / 5) 2)]

private lemma adjacencyGraph_uShapedElem_adj_of_succ {k l : Fin 5} (h : k.1 + 1 = l.1) :
    (adjacencyGraph uShapedElem).Adj k l := by
  have hne : k ≠ l := by
    intro heq
    subst heq
    omega
  refine ⟨hne, ?_⟩
  rw [closure_uShapedElem, closure_uShapedElem]
  have hcases : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 4) :=
    (by decide : ∀ a b : Fin 5, a.1 + 1 = b.1 →
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4)) k l h
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨uPt 0 2, by norm_num [uShapedElem_zero, uShapedElem_one, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 0 1, by norm_num [uShapedElem_one, uShapedElem_two, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 1 0,
      by norm_num [uShapedElem_two, uShapedElem_three, Set.mem_Icc, uPt_zero, uPt_one]⟩
  · exact ⟨uPt 2 (4 / 5),
      by norm_num [uShapedElem_three, uShapedElem_four, Set.mem_Icc, uPt_zero, uPt_one]⟩

private lemma not_inter_uShapedElem_of_gap {k l : Fin 5} (h : k.1 + 2 ≤ l.1) :
    ¬ (uShapedElem k ∩ uShapedElem l).Nonempty := by
  rintro ⟨p, hpk, hpl⟩
  have hcases :
      ((k = 0 ∨ k = 1 ∨ k = 2) ∧ l = 4) ∨ ((k = 0 ∨ k = 1) ∧ l = 3) ∨ (k = 0 ∧ l = 2) :=
    (by decide : ∀ a b : Fin 5, a.1 + 2 ≤ b.1 →
      ((a = 0 ∨ a = 1 ∨ a = 2) ∧ b = 4) ∨ ((a = 0 ∨ a = 1) ∧ b = 3) ∨ (a = 0 ∧ b = 2)) k l h
  rcases hcases with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨rfl, rfl⟩
  · have hp4 : 8 / 5 ≤ p 0 := hpl.1.1
    rcases hk with rfl | rfl | rfl <;> linarith [hpk.1.2]
  · have hp3 : p 1 ≤ 4 / 5 := hpl.2.2
    rcases hk with rfl | rfl <;> linarith [hpk.2.1]
  · linarith [hpk.2.1, hpl.2.2]

/-- Two elements of `uShapedElem` are adjacent in `adjacencyGraph uShapedElem` if and only if
their indices differ by `1`. -/
lemma adjacencyGraph_uShapedElem_adj_iff (k l : Fin 5) :
    (adjacencyGraph uShapedElem).Adj k l ↔ k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 := by
  constructor
  · rintro ⟨hne, hp⟩
    rw [closure_uShapedElem, closure_uShapedElem] at hp
    by_contra hnot
    have hgap : k.1 + 2 ≤ l.1 ∨ l.1 + 2 ≤ k.1 := by
      have hval : k.1 ≠ l.1 := Fin.val_ne_of_ne hne
      omega
    rcases hgap with hkl | hlk
    · exact not_inter_uShapedElem_of_gap hkl hp
    · exact not_inter_uShapedElem_of_gap hlk (Set.inter_comm _ _ ▸ hp)
  · rintro (hkl | hlk)
    · exact adjacencyGraph_uShapedElem_adj_of_succ hkl
    · exact (adjacencyGraph_uShapedElem_adj_of_succ hlk).symm

/-- Decidability of adjacency in `adjacencyGraph uShapedElem`. -/
instance instDecidableRelAdjacencyGraphUShapedElemAdj :
    DecidableRel (adjacencyGraph uShapedElem).Adj :=
  fun k l ↦ decidable_of_iff (k.1 + 1 = l.1 ∨ l.1 + 1 = k.1)
    (adjacencyGraph_uShapedElem_adj_iff k l).symm

private lemma connected_adjacencyGraph_uShapedElem :
    (adjacencyGraph uShapedElem).Connected := by
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  have hreach : ∀ w : Fin 5, (adjacencyGraph uShapedElem).Reachable 0 w := by
    have h01 : (adjacencyGraph uShapedElem).Reachable 0 1 :=
      (adjacencyGraph_uShapedElem_adj_of_succ (k := 0) (l := 1) rfl).reachable
    have h02 : (adjacencyGraph uShapedElem).Reachable 0 2 :=
      h01.trans (adjacencyGraph_uShapedElem_adj_of_succ (k := 1) (l := 2) rfl).reachable
    have h03 : (adjacencyGraph uShapedElem).Reachable 0 3 :=
      h02.trans (adjacencyGraph_uShapedElem_adj_of_succ (k := 2) (l := 3) rfl).reachable
    have h04 : (adjacencyGraph uShapedElem).Reachable 0 4 :=
      h03.trans (adjacencyGraph_uShapedElem_adj_of_succ (k := 3) (l := 4) rfl).reachable
    intro w
    rcases (by decide : ∀ m : Fin 5, m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) w with
      rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl 0
    · exact h01
    · exact h02
    · exact h03
    · exact h04
  exact (hreach u).symm.trans (hreach v)

private lemma uShaped_walk_ne_four {P : Fin 5 → Prop}
    (hP : ∀ w, P w → w = 0 ∨ w = 1 ∨ w = 4)
    {a b : {w : Fin 5 // P w}}
    (w : ((adjacencyGraph uShapedElem).induce {x | P x}).Walk a b)
    (ha : a.1 ≠ 4) : b.1 ≠ 4 := by
  induction w with
  | nil => exact ha
  | @cons x y z hadj _ ih =>
    refine ih ?_
    intro hy4
    have hxy : (adjacencyGraph uShapedElem).Adj x.1 4 := hy4 ▸ hadj
    rw [adjacencyGraph_uShapedElem_adj_iff] at hxy
    rcases hP x.1 x.2 with hx0 | hx1 | hx4
    · rw [hx0] at hxy
      omega
    · rw [hx1] at hxy
      omega
    · exact ha hx4

/-- On `uShapedElem` with Euclidean horizon `δ = 9 / 10`, the adjacency subgraph induced on the
interacting element set `interactingSet uShapedInteracts 0 = {0, 1, 4}` is disconnected. -/
theorem not_connected_inducedInteractionAdjGraph_uShapedElem :
    ¬ (inducedInteractionAdjGraph (adjacencyGraph uShapedElem)
        (interactingSet uShapedInteracts 0)).Connected := by
  intro hconn
  have h0 : (0 : Fin 5) ∈ interactingSet uShapedInteracts 0 := uShapedInteracts_refl 0
  have h4 : (4 : Fin 5) ∈ interactingSet uShapedInteracts 0 :=
    (uShapedInteractsFromZero_iff 4).mp (by decide)
  obtain ⟨p⟩ := hconn ⟨0, h0⟩ ⟨4, h4⟩
  have hP : ∀ w : Fin 5, w ∈ interactingSet uShapedInteracts 0 → w = 0 ∨ w = 1 ∨ w = 4 := by
    intro w hw
    have hbw : uShapedInteractsFromZero w = true := (uShapedInteractsFromZero_iff w).mpr hw
    simpa [uShapedInteractsFromZero_def] using hbw
  have hne04 : (0 : Fin 5) ≠ 4 := by decide
  exact uShaped_walk_ne_four hP p hne04 rfl

/-- On the 2D Euclidean U-shaped polyhedral domain `uShapedElem` with horizon `δ = 9 / 10`, the
global adjacency graph is connected, the global interaction graph is connected, and the literal
star graph `literalStarGraph uShapedInteracts k` is connected for every element `k : Fin 5`, yet
element `4` interacts with element `0` while `truncatedBfs` starting from `0` fails to discover
`4`. -/
theorem uShapedElem_assumption4_star_vs_bfs :
    (adjacencyGraph uShapedElem).Connected ∧
    (interactionGraph uShapedInteracts instSymmUShapedInteracts).Connected ∧
    (∀ k : Fin 5, (literalStarGraph uShapedInteracts k).Connected) ∧
    uShapedInteracts 0 4 ∧
    (4 : Fin 5) ∉ (truncatedBfs (adjacencyGraph uShapedElem) uShapedInteractsFromZero 0).2 := by
  have hconn_adj : (adjacencyGraph uShapedElem).Connected :=
    connected_adjacencyGraph_uShapedElem
  have hle : adjacencyGraph uShapedElem ≤
      interactionGraph uShapedInteracts instSymmUShapedInteracts := by
    refine adjacencyGraph_le_interactionGraph uShapedElem uShapedInteracts
      instSymmUShapedInteracts (fun k l ⟨x, hxk, hxl⟩ ↦ ?_)
    rw [closure_uShapedElem] at hxk hxl
    exact ⟨x, hxk, x, hxl, by norm_num⟩
  refine ⟨hconn_adj, hconn_adj.mono hle,
    fun k ↦ connected_literalStarGraph uShapedInteracts k (uShapedInteracts_refl k),
    (uShapedInteractsFromZero_iff 4).mp (by decide), ?_⟩
  intro hmem
  obtain ⟨_, ⟨p⟩⟩ :=
    truncatedBfs_sound (adjacencyGraph uShapedElem) uShapedInteractsFromZero 0 hmem
  have hP : ∀ w : Fin 5,
      w = 0 ∨ uShapedInteractsFromZero w = true → w = 0 ∨ w = 1 ∨ w = 4 := by
    intro w hw
    rcases hw with rfl | hbw
    · exact Or.inl rfl
    · simpa [uShapedInteractsFromZero_def] using hbw
  have hne04 :
      (⟨0, Or.inl rfl⟩ : {w : Fin 5 // w = 0 ∨ uShapedInteractsFromZero w = true}).1 ≠ 4 := by
    decide
  exact uShaped_walk_ne_four hP p hne04 rfl

private lemma volume_coord_eq_zero (i : Fin 2) (c : ℝ) :
    MeasureTheory.volume {p : EuclideanSpace ℝ (Fin 2) | p i = c} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun p ↦ p i
      map_add' := fun p q ↦ rfl
      map_smul' := fun r p ↦ rfl }
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i c
  let eᵢ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i (1 : ℝ)
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : eᵢ ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    have hval : L eᵢ = 0 := hmem
    change eᵢ i = 0 at hval
    simp [eᵢ] at hval
  have hx₀i : x₀ i = c := by simp [x₀]
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | p i = c} =
      (fun v ↦ v + x₀) '' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker]
    constructor
    · intro hp
      refine ⟨p - x₀, ?_, sub_add_cancel p x₀⟩
      change (p - x₀) i = 0
      simp [hp, hx₀i]
    · rintro ⟨v, hv, rfl⟩
      change v i = 0 at hv
      change (v + x₀) i = c
      simp [hv, hx₀i]
  have himg_eq : (fun v ↦ v + x₀) '' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun v ↦ v + (-x₀)) ⁻¹' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hy
      exact ⟨y + (-x₀), hy, by simp⟩
  rw [hsub, himg_eq, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume (LinearMap.ker L) hker_ne_top]

private lemma aedisjoint_uShapedElem_of_lt {k l : Fin 5} (hkl : k.1 < l.1) :
    MeasureTheory.AEDisjoint MeasureTheory.volume (uShapedElem k) (uShapedElem l) := by
  by_cases hgap : k.1 + 2 ≤ l.1
  · refine Disjoint.aedisjoint (Set.disjoint_iff_inter_eq_empty.mpr ?_)
    exact Set.not_nonempty_iff_eq_empty.mp (not_inter_uShapedElem_of_gap hgap)
  · have hsucc : k.1 + 1 = l.1 := by omega
    have hcases : (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 2) ∨ (k = 2 ∧ l = 3) ∨ (k = 3 ∧ l = 4) :=
      (by decide : ∀ a b : Fin 5, a.1 + 1 = b.1 →
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4)) k l hsucc
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine MeasureTheory.measure_mono_null (fun p hp ↦ ?_) (volume_coord_eq_zero 1 2)
      exact le_antisymm hp.2.2.2 hp.1.2.1
    · refine MeasureTheory.measure_mono_null (fun p hp ↦ ?_) (volume_coord_eq_zero 1 1)
      exact le_antisymm hp.2.2.2 hp.1.2.1
    · refine MeasureTheory.measure_mono_null (fun p hp ↦ ?_) (volume_coord_eq_zero 0 1)
      exact le_antisymm hp.1.1.2 hp.2.1.1
    · refine MeasureTheory.measure_mono_null (fun p hp ↦ ?_) (volume_coord_eq_zero 1 (4 / 5))
      exact le_antisymm hp.1.2.2 hp.2.2.1

/-- The U-shaped five-rectangle mesh `uShapedElem` bundled as a `PolyhedralSubdivision 2 5`. -/
noncomputable def uShapedSubdivision : PolyhedralSubdivision 2 5 where
  elem := uShapedElem
  measurableSet_elem := fun k ↦ by
    fin_cases k <;>
      exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))).measurableSet
  aeDisjoint_elem := by
    intro k l hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact aedisjoint_uShapedElem_of_lt hlt
    · exact (aedisjoint_uShapedElem_of_lt hgt).symm

/-- Decidability of adjacency in `adjacencyGraph uShapedSubdivision.elem`. -/
instance instDecidableRelAdjacencyGraphUShapedSubdivisionAdj :
    DecidableRel (adjacencyGraph uShapedSubdivision.elem).Adj :=
  instDecidableRelAdjacencyGraphUShapedElemAdj

/-- On the bundled `PolyhedralSubdivision 2 5` instance `uShapedSubdivision` at horizon
`δ = 9 / 10`, all three graphs `adjacencyGraph uShapedSubdivision.elem`, `interactionGraph`, and
`literalStarGraph` are connected, yet element `4` interacts with element `0` while `truncatedBfs`
from `0` fails to discover `4` and `uShapedSubdivision.Intersecting 0 1` holds. -/
theorem uShapedSubdivision_assumption4_star_vs_bfs :
    (adjacencyGraph uShapedSubdivision.elem).Connected ∧
    (interactionGraph uShapedInteracts instSymmUShapedInteracts).Connected ∧
    (∀ k : Fin 5, (literalStarGraph uShapedInteracts k).Connected) ∧
    uShapedSubdivision.Intersecting 0 1 ∧
    uShapedInteracts 0 4 ∧
    (4 : Fin 5) ∉
      (truncatedBfs (adjacencyGraph uShapedSubdivision.elem) uShapedInteractsFromZero 0).2 := by
  have hbase := uShapedElem_assumption4_star_vs_bfs
  have hadj01 : (adjacencyGraph uShapedSubdivision.elem).Adj 0 1 :=
    (adjacencyGraph_uShapedElem_adj_iff 0 1).mpr (Or.inl rfl)
  exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hadj01.2, hbase.2.2.2.1, hbase.2.2.2.2⟩

end UShapedCounterexample

/-! ### Convex hold-all domain connectedness theorem -/

section ConvexHoldAll

variable {K d : ℕ}

/-- If the closures of a finite family of elements `elem : Fin K → Set (EuclideanSpace ℝ (Fin d))`
cover a convex hold-all domain `Ωhat`, then for any convex interaction region `B` meeting `Ωhat`,
the adjacency subgraph induced on the set `S` of elements whose closures meet `Ωhat ∩ B` is
connected (provided `S` is nonempty). -/
theorem connected_induced_adjacencyGraph_of_convex_cover
    (elem : Fin K → Set (EuclideanSpace ℝ (Fin d)))
    {Ωhat B : Set (EuclideanSpace ℝ (Fin d))}
    (hΩhat : Convex ℝ Ωhat) (hB : Convex ℝ B)
    (hcover : Ωhat ⊆ ⋃ k : Fin K, closure (elem k))
    (hS : {k : Fin K | (closure (elem k) ∩ (Ωhat ∩ B)).Nonempty}.Nonempty) :
    ((adjacencyGraph elem).induce
      {k : Fin K | (closure (elem k) ∩ (Ωhat ∩ B)).Nonempty}).Connected := by
  set S : Set (Fin K) := {k : Fin K | (closure (elem k) ∩ (Ωhat ∩ B)).Nonempty}
  set G : SimpleGraph S := (adjacencyGraph elem).induce S
  obtain ⟨k₀, hk₀⟩ := hS
  have hnonempty : Nonempty S := ⟨⟨k₀, hk₀⟩⟩
  refine SimpleGraph.Connected.mk (fun u v ↦ ?_)
  by_contra hnot
  set A : Set S := {w : S | G.Reachable u w}
  set C : Set S := {w : S | ¬ G.Reachable u w}
  have huA : u ∈ A := SimpleGraph.Reachable.refl u
  have hvC : v ∈ C := hnot
  have hno_edge : ∀ a ∈ A, ∀ c ∈ C, Disjoint (closure (elem a.1)) (closure (elem c.1)) := by
    intro a ha c hc
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hinter : (closure (elem a.1) ∩ closure (elem c.1)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hneq : a.1 ≠ c.1 := by
      intro heq
      have hac : a = c := Subtype.ext heq
      exact hc (hac ▸ ha)
    have hadj : G.Adj a c := ⟨hneq, hinter⟩
    exact hc (ha.trans hadj.reachable)
  set UA : Set (EuclideanSpace ℝ (Fin d)) := ⋃ a ∈ A, closure (elem a.1)
  set UC : Set (EuclideanSpace ℝ (Fin d)) := ⋃ c ∈ C, closure (elem c.1)
  have hUA_closed : IsClosed UA :=
    Set.Finite.isClosed_biUnion (Set.toFinite A) (fun _ _ ↦ isClosed_closure)
  have hUC_closed : IsClosed UC :=
    Set.Finite.isClosed_biUnion (Set.toFinite C) (fun _ _ ↦ isClosed_closure)
  have hsub : Ωhat ∩ B ⊆ UA ∪ UC := by
    intro x hx
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcover hx.1)
    have hkS : k ∈ S := ⟨x, hk, hx⟩
    by_cases hreach : G.Reachable u ⟨k, hkS⟩
    · exact Or.inl (Set.mem_biUnion hreach hk)
    · exact Or.inr (Set.mem_biUnion hreach hk)
  have hdisj_U : (Ωhat ∩ B) ∩ (UA ∩ UC) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hxA, hxC⟩
    obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hxA
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp hxC
    exact Set.disjoint_left.mp (hno_edge a haA c hcC) hxa hxc
  have hpre : IsPreconnected (Ωhat ∩ B) := (hΩhat.inter hB).isPreconnected
  have hcases := (isPreconnected_iff_subset_of_disjoint_closed.mp hpre)
    UA UC hUA_closed hUC_closed hsub hdisj_U
  rcases hcases with hsubA | hsubC
  · obtain ⟨x, hxv, hxOB⟩ := v.2
    have hxUA : x ∈ UA := hsubA hxOB
    obtain ⟨a, haA, hxa⟩ := Set.mem_iUnion₂.mp hxUA
    exact Set.disjoint_left.mp (hno_edge a haA v hvC) hxa hxv
  · obtain ⟨x, hxu, hxOB⟩ := u.2
    have hxUC : x ∈ UC := hsubC hxOB
    obtain ⟨c, hcC, hxc⟩ := Set.mem_iUnion₂.mp hxUC
    exact Set.disjoint_left.mp (hno_edge u huA c hcC) hxu hxc

/-- Concrete non-vacuity witness for `connected_induced_adjacencyGraph_of_convex_cover`: on
`unitSquareTwoTriangles.elem` with convex hold-all domain `[0, 1]²` and convex interaction ball
`Metric.closedBall 0 (1 / 2)`, the induced adjacency subgraph on elements whose closures meet
`[0, 1]² ∩ Metric.closedBall 0 (1 / 2)` is connected. -/
theorem unitSquareTwoTriangles_connected_induced_adjacencyGraph :
    ((adjacencyGraph unitSquareTwoTriangles.elem).induce
      {k : Fin 2 |
        (closure (unitSquareTwoTriangles.elem k) ∩
          ({x : EuclideanSpace ℝ (Fin 2) |
              x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} ∩
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2))).Nonempty}).Connected := by
  let Ωhat : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1}
  let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 2)
  have hΩhat : Convex ℝ Ωhat := by
    intro x hx y hy a b ha hb hab
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1.1, hy.1.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.1.2, hy.1.2]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2.1, hy.2.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith [hx.2.2, hy.2.2]
  have hB : Convex ℝ B := convex_closedBall 0 (1 / 2)
  have hcover : Ωhat ⊆ ⋃ k : Fin 2, closure (unitSquareTwoTriangles.elem k) := by
    dsimp only [Ωhat]
    rw [← unitSquareTwoTriangles_baseDomain, PolyhedralSubdivision.baseDomain_def]
    exact Set.iUnion_mono fun k ↦ subset_closure
  have hS :
      {k : Fin 2 | (closure (unitSquareTwoTriangles.elem k) ∩ (Ωhat ∩ B)).Nonempty}.Nonempty := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquareTwoTriangles.baseDomain := by
      rw [unitSquareTwoTriangles_baseDomain]
      simp
    rcases (PolyhedralSubdivision.mem_baseDomain_iff _ _).mp h0_mem with ⟨k, hk⟩
    exact ⟨k, 0, subset_closure hk, by simp [Ωhat], Metric.mem_closedBall_self (by norm_num)⟩
  exact connected_induced_adjacencyGraph_of_convex_cover
    unitSquareTwoTriangles.elem hΩhat hB hcover hS

end ConvexHoldAll

end Papers.arxiv_2207_03921
