module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Digraph.Connectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Optimal Lower Bound for M2ESBSS (`arXiv:2207.03401`)

This module formalizes the core directed-graph connectivity definitions from the Abstract and
Section 1 of Raed Jaberi, *Minimum $2$-edge strongly biconnected spanning directed subgraph
problem* (`arXiv:2207.03401`), together with Lemma 2.4.

## Main definitions

* `Papers.arxiv_2207_03401.IsStronglyConnected`: every vertex reaches every other vertex along
  directed edges (`ReflTransGen D.Adj`).
* `Papers.arxiv_2207_03401.IsStronglyBiconnected`: `D` is strongly connected and its underlying
  undirected graph `D.toSimpleGraphInclusive` is biconnected.
* `Papers.arxiv_2207_03401.deleteEdge`, `deleteEdges`, `addEdge`: single-edge and edge-set
  deletion and single-edge insertion on `Digraph V`.
* `Papers.arxiv_2207_03401.IsBBridge`: an arc `e` of `D` whose deletion breaks strong
  biconnectedness.
* `Papers.arxiv_2207_03401.IsKEdgeStronglyBiconnected`, `IsTwoEdgeStronglyBiconnected`:
  `k`-edge- and `2`-edge-strongly biconnected directed graphs (`3 ≤ ENat.card V`).
* `Papers.arxiv_2207_03401.IsStronglyBiconnectedComponent`: maximal strongly biconnected
  induced subgraph (Wu–Grumbach 2010).
* `Papers.arxiv_2207_03401.IsKEdgeConnected`, `IsTwoEdgeConnected`,
  `IsMinimalKEdgeConnectedSubgraph`, `IsMinimalTwoEdgeConnectedSubgraph`,
  `IsOptimalM2ESBSS`, `IsOptimalM2ECSS`: spanning subgraph connectivity and optimality predicates.
* `Papers.arxiv_2207_03401.arcCount`, `bBridgeCount`, `sbcCount`: exact cardinalities of arcs,
  b-bridges, and strongly biconnected components.

## Main results

* `Papers.arxiv_2207_03401.isTwoEdgeStronglyBiconnected_iff_isKEdgeStronglyBiconnected_two` and
  `isTwoEdgeStronglyBiconnected_iff_no_bBridges`: equivalence of the Abstract and Section 1
  characterizations of `2`-edge-strongly biconnected digraphs.
* `Papers.arxiv_2207_03401.two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected` and
  `two_mul_card_le_arcCount_of_isOptimalM2ESBSS`: Lemma 2.4,
  showing every `2`-edge-strongly biconnected spanning subgraph (and hence every optimal M2ESBSS
  solution) has at least `2 * |V|` edges.
-/

public section

open Finset Relation Set TauCeti

namespace Papers.arxiv_2207_03401

universe u

section BasicOperations

variable {V : Type u}

/-- Delete a single directed edge `e = (u, v)` from a digraph `D`. -/
def deleteEdge (D : Digraph V) (e : V × V) : Digraph V :=
  D \ { Adj := fun u v ↦ (u, v) = e }

/-- Delete a set `L` of directed edges from a digraph `D`. -/
def deleteEdges (D : Digraph V) (L : Set (V × V)) : Digraph V :=
  D \ { Adj := fun u v ↦ (u, v) ∈ L }

/-- Add a single directed edge `e = (u, v)` to a digraph `D`. -/
def addEdge (D : Digraph V) (e : V × V) : Digraph V :=
  D ⊔ { Adj := fun u v ↦ (u, v) = e }

/-- Adjacency characterization of `deleteEdge`. -/
@[simp]
theorem deleteEdge_adj (D : Digraph V) (e : V × V) (u v : V) :
    (deleteEdge D e).Adj u v ↔ D.Adj u v ∧ (u, v) ≠ e :=
  Iff.rfl

/-- Adjacency characterization of `deleteEdges`. -/
@[simp]
theorem deleteEdges_adj (D : Digraph V) (L : Set (V × V)) (u v : V) :
    (deleteEdges D L).Adj u v ↔ D.Adj u v ∧ (u, v) ∉ L :=
  Iff.rfl

/-- Adjacency characterization of `addEdge`. -/
@[simp]
theorem addEdge_adj (D : Digraph V) (e : V × V) (u v : V) :
    (addEdge D e).Adj u v ↔ D.Adj u v ∨ (u, v) = e :=
  Iff.rfl

/-- Deleting an edge produces a spanning subgraph. -/
theorem deleteEdge_le (D : Digraph V) (e : V × V) : deleteEdge D e ≤ D :=
  fun _ _ h ↦ h.1

/-- Deleting a set of edges produces a spanning subgraph. -/
theorem deleteEdges_le (D : Digraph V) (L : Set (V × V)) : deleteEdges D L ≤ D :=
  fun _ _ h ↦ h.1

/-- Adding an edge produces a spanning supergraph. -/
theorem le_addEdge (D : Digraph V) (e : V × V) : D ≤ addEdge D e :=
  fun _ _ h ↦ Or.inl h

/-- Monotonicity of `deleteEdge`. -/
@[gcongr]
theorem deleteEdge_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (e : V × V) :
    deleteEdge D₁ e ≤ deleteEdge D₂ e :=
  fun _ _ h' ↦ ⟨h h'.1, h'.2⟩

/-- Monotonicity of `deleteEdges` in the digraph. -/
@[gcongr]
theorem deleteEdges_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (L : Set (V × V)) :
    deleteEdges D₁ L ≤ deleteEdges D₂ L :=
  fun _ _ h' ↦ ⟨h h'.1, h'.2⟩

/-- Antitonicity of `deleteEdges` in the deleted edge set. -/
theorem deleteEdges_anti (D : Digraph V) {L₁ L₂ : Set (V × V)} (h : L₁ ⊆ L₂) :
    deleteEdges D L₂ ≤ deleteEdges D L₁ :=
  fun _ _ h' ↦ ⟨h'.1, fun hmem ↦ h'.2 (h hmem)⟩

/-- Deleting the empty set of edges leaves `D` unchanged. -/
@[simp]
theorem deleteEdges_empty (D : Digraph V) : deleteEdges D ∅ = D := by
  ext u v
  simp

/-- Deleting a singleton edge set coincides with `deleteEdge`. -/
@[simp]
theorem deleteEdges_singleton (D : Digraph V) (e : V × V) :
    deleteEdges D {e} = deleteEdge D e := by
  ext u v
  simp

/-- Deleting a non-edge leaves `D` unchanged. -/
theorem deleteEdge_of_not_adj {D : Digraph V} {e : V × V} (h : ¬ D.Adj e.1 e.2) :
    deleteEdge D e = D := by
  ext u v
  simp only [deleteEdge_adj, and_iff_left_iff_imp]
  intro huv heq
  rw [← heq] at h
  exact h huv

/-- Deleting an edge and then adding a distinct edge commutes with adding then deleting. -/
theorem addEdge_deleteEdge_comm (D : Digraph V) {e t : V × V} (hne : e ≠ t) :
    addEdge (deleteEdge D t) e = deleteEdge (addEdge D e) t := by
  ext u v
  simp only [addEdge_adj, deleteEdge_adj]
  constructor
  · rintro (⟨h1, h2⟩ | rfl)
    · exact ⟨Or.inl h1, h2⟩
    · exact ⟨Or.inr rfl, hne⟩
  · rintro ⟨h1 | rfl, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr rfl

/-- Adding an edge that belongs to a supergraph `G` stays below `G`. -/
theorem addEdge_le {D G : Digraph V} (hDG : D ≤ G) {e : V × V} (he : G.Adj e.1 e.2) :
    addEdge D e ≤ G := by
  intro u v huv
  rcases huv with h | rfl
  · exact hDG h
  · exact he

/-- The spanning subgraph `D` stays below `deleteEdge G t` when `D ≤ G` and `t` is not in `D`. -/
theorem le_deleteEdge_of_not_adj {D G : Digraph V} (hDG : D ≤ G) {t : V × V}
    (ht : ¬ D.Adj t.1 t.2) : D ≤ deleteEdge G t := by
  intro u v huv
  refine ⟨hDG huv, fun heq ↦ ?_⟩
  rw [← heq] at ht
  exact ht huv

/-- Deleting an edge `e` preserves `D` if `e` was just added to `D` and was absent from `D`. -/
theorem le_deleteEdge_addEdge (D : Digraph V) {e : V × V} (he : ¬ D.Adj e.1 e.2) :
    D ≤ deleteEdge (addEdge D e) e :=
  le_deleteEdge_of_not_adj (le_addEdge D e) he

/-- `deleteEdge` commutes with `Digraph.deleteArrows` for a single arrow. -/
theorem deleteArrows_eq_deleteEdges (D : Digraph V) (F : Set (Σ v w, D.AdjHom v w)) :
    D.deleteArrows F =
      deleteEdges D ((Digraph.sigmaAdjHomEquiv D) '' F |>.image Subtype.val) := by
  ext u v
  simp only [Digraph.deleteArrows_adj, deleteEdges_adj, Set.mem_image]
  constructor
  · rintro ⟨e, heF⟩
    refine ⟨e.down, ?_⟩
    rintro ⟨⟨p, hp⟩, ⟨a, haF, haeq⟩, hpeq⟩
    apply heF
    have hcoe : (a.1, a.2.1) = (u, v) := by
      have h1 := congrArg Subtype.val haeq
      rw [Digraph.sigmaAdjHomEquiv_apply_coe] at h1
      exact h1.trans hpeq
    rcases a with ⟨x, y, e'⟩
    rcases Prod.mk.inj hcoe with ⟨rfl, rfl⟩
    simpa only [Subsingleton.elim e' e] using haF
  · rintro ⟨huv, hnot⟩
    refine ⟨⟨huv⟩, fun heF ↦ hnot ?_⟩
    refine ⟨⟨(u, v), huv⟩, ⟨⟨u, v, ⟨huv⟩⟩, heF, ?_⟩, rfl⟩
    exact Subtype.ext (Digraph.sigmaAdjHomEquiv_apply_coe (D := D) ⟨u, v, ⟨huv⟩⟩)

end BasicOperations

section Connectivity

variable {V : Type u}

/-- A directed graph `D` is *strongly connected* when every vertex reaches every other vertex
along directed edges. -/
def IsStronglyConnected (D : Digraph V) : Prop :=
  ∀ u v : V, ReflTransGen D.Adj u v

/-- Characterization of `IsStronglyConnected`. -/
theorem isStronglyConnected_iff (D : Digraph V) :
    IsStronglyConnected D ↔ ∀ u v : V, ReflTransGen D.Adj u v :=
  Iff.rfl

/-- Strong connectivity is equivalent to `Quiver.IsStronglyConnected` on `D.AdjHom`. -/
theorem isStronglyConnected_iff_quiver (D : Digraph V) :
    IsStronglyConnected D ↔ @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ :=
  D.isStronglyConnected_iff.symm

/-- Strong connectivity is equivalent to `1`-arc-strong connectivity in `TauCeti`. -/
theorem isStronglyConnected_iff_isArcStrong_one (D : Digraph V) :
    IsStronglyConnected D ↔ IsArcStrong D.AdjHom 1 :=
  D.isArcStrong_one_iff.symm

/-- Adding edges preserves strong connectivity. -/
theorem IsStronglyConnected.mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (hsc : IsStronglyConnected D₁) : IsStronglyConnected D₂ :=
  fun u v ↦ ReflTransGen.mono (fun _ _ hab ↦ h hab) u v (hsc u v)

/-- A strongly connected digraph on a nonempty vertex set has a connected underlying graph. -/
theorem IsStronglyConnected.connected_toSimpleGraphInclusive [Nonempty V] {D : Digraph V}
    (hsc : IsStronglyConnected D) : D.toSimpleGraphInclusive.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have hreach := hsc u v
  induction hreach with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · exact heq ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable ⟨heq, Or.inl hbc⟩)

/-- An undirected simple graph `G` is *biconnected* if it is connected and has no cut vertex.
On graphs with at least `3` vertices, this agrees with `G.IsVertexConnected 2` by `TauCeti`'s
`SimpleGraph.isVertexConnected_two_iff`. -/
def IsBiconnected (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v

/-- Characterization of `IsBiconnected`. -/
theorem isBiconnected_iff (G : SimpleGraph V) :
    IsBiconnected G ↔ G.Connected ∧ ∀ v : V, ¬ G.IsCutVertex v :=
  Iff.rfl

/-- A biconnected graph is connected. -/
theorem IsBiconnected.connected {G : SimpleGraph V} (h : IsBiconnected G) : G.Connected := h.1

/-- A biconnected graph has no cut vertex. -/
theorem IsBiconnected.not_isCutVertex {G : SimpleGraph V} (h : IsBiconnected G) (v : V) :
    ¬ G.IsCutVertex v := h.2 v

/-- A connected simple graph has `v` as a cut vertex iff deleting `v` leaves a non-preconnected
induced graph. -/
theorem isCutVertex_iff_not_preconnected {G : SimpleGraph V} (hG : G.Connected) {v : V} :
    G.IsCutVertex v ↔ ¬ (G.induce ({v}ᶜ : Set V)).Preconnected := by
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support]
  constructor
  · rintro ⟨u, w, huv, hwv, -, hall⟩ hpre
    obtain ⟨p⟩ := hpre ⟨u, huv⟩ ⟨w, hwv⟩
    have hv : v ∈ (p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom).support :=
      hall (p.map (SimpleGraph.Embedding.induce ({v}ᶜ : Set V)).toHom)
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hv
    obtain ⟨y, _, hyv⟩ := hv
    exact y.2 hyv
  · intro hnot
    have hex : ∃ u w : ({v}ᶜ : Set V), ¬ (G.induce ({v}ᶜ : Set V)).Reachable u w := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨⟨u, hu⟩, ⟨w, hw⟩, hnr⟩ := hex
    refine ⟨u, w, hu, hw, hG u w, fun p ↦ ?_⟩
    by_contra hv
    apply hnr
    exact SimpleGraph.reachable_induce_iff.mpr ⟨p, fun y hy hvy ↦ hv (hvy ▸ hy)⟩

/-- Adding edges to a biconnected simple graph preserves biconnectedness. -/
theorem isBiconnected_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂)
    (hb : IsBiconnected G₁) : IsBiconnected G₂ := by
  refine ⟨hb.1.mono hle, fun v hv ↦ ?_⟩
  have hnot := (isCutVertex_iff_not_preconnected (hb.1.mono hle)).mp hv
  apply hnot
  have hpre : (G₁.induce ({v}ᶜ : Set V)).Preconnected := by
    by_contra h1
    exact hb.2 v ((isCutVertex_iff_not_preconnected hb.1).mpr h1)
  exact hpre.mono (SimpleGraph.comap_monotone _ hle)

/-- A directed graph `D` is *strongly biconnected* (Wu–Grumbach 2010) if `D` is strongly connected
and its underlying undirected graph `D.toSimpleGraphInclusive` is biconnected. -/
def IsStronglyBiconnected (D : Digraph V) : Prop :=
  IsStronglyConnected D ∧ IsBiconnected D.toSimpleGraphInclusive

/-- Characterization of `IsStronglyBiconnected`. -/
theorem isStronglyBiconnected_iff (D : Digraph V) :
    IsStronglyBiconnected D ↔ IsStronglyConnected D ∧ IsBiconnected D.toSimpleGraphInclusive :=
  Iff.rfl

/-- A strongly biconnected digraph is strongly connected. -/
theorem IsStronglyBiconnected.isStronglyConnected {D : Digraph V} (h : IsStronglyBiconnected D) :
    IsStronglyConnected D := h.1

/-- A strongly biconnected digraph has a biconnected underlying undirected graph. -/
theorem IsStronglyBiconnected.isBiconnected {D : Digraph V} (h : IsStronglyBiconnected D) :
    IsBiconnected D.toSimpleGraphInclusive := h.2

/-- Adding edges preserves strong biconnectedness. -/
theorem IsStronglyBiconnected.mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (hsb : IsStronglyBiconnected D₁) : IsStronglyBiconnected D₂ :=
  ⟨hsb.1.mono h, isBiconnected_mono (Digraph.toSimpleGraphInclusive_mono h) hsb.2⟩

/-- A strongly biconnected digraph has a nonempty vertex type. -/
theorem IsStronglyBiconnected.nonempty {D : Digraph V} (hsb : IsStronglyBiconnected D) :
    Nonempty V :=
  hsb.2.1.nonempty

/-- An edge `e` of `D` is a *b-bridge* if deleting `e` destroys strong biconnectedness.
When `D` is strongly biconnected, this matches Section 1 of `arXiv:2207.03401`. -/
def IsBBridge (D : Digraph V) (e : V × V) : Prop :=
  D.Adj e.1 e.2 ∧ ¬ IsStronglyBiconnected (deleteEdge D e)

/-- Characterization of `IsBBridge`. -/
theorem isBBridge_iff (D : Digraph V) (e : V × V) :
    IsBBridge D e ↔ D.Adj e.1 e.2 ∧ ¬ IsStronglyBiconnected (deleteEdge D e) :=
  Iff.rfl

/-- A b-bridge is an arc of `D`. -/
theorem IsBBridge.adj {D : Digraph V} {e : V × V} (h : IsBBridge D e) : D.Adj e.1 e.2 := h.1

/-- Deleting a b-bridge breaks strong biconnectedness. -/
theorem IsBBridge.not_isStronglyBiconnected {D : Digraph V} {e : V × V} (h : IsBBridge D e) :
    ¬ IsStronglyBiconnected (deleteEdge D e) := h.2

/-- A directed graph `D` is *`k`-edge-strongly biconnected* if it has at least three vertices,
is strongly biconnected, and remains strongly biconnected after deleting any set `L` of fewer than
`k` edges. -/
def IsKEdgeStronglyBiconnected (D : Digraph V) (k : ℕ) : Prop :=
  3 ≤ ENat.card V ∧ IsStronglyBiconnected D ∧
    ∀ L : Finset (V × V), L.card < k → IsStronglyBiconnected (deleteEdges D (L : Set (V × V)))

/-- A directed graph `D` is *`2`-edge-strongly biconnected* (Abstract of `arXiv:2207.03401`) if
it has at least three vertices, is strongly biconnected, and remains strongly biconnected after
deleting any single edge `e`. -/
def IsTwoEdgeStronglyBiconnected (D : Digraph V) : Prop :=
  3 ≤ ENat.card V ∧ IsStronglyBiconnected D ∧
    ∀ e : V × V, D.Adj e.1 e.2 → IsStronglyBiconnected (deleteEdge D e)

/-- Characterization of `IsTwoEdgeStronglyBiconnected`. -/
theorem isTwoEdgeStronglyBiconnected_iff (D : Digraph V) :
    IsTwoEdgeStronglyBiconnected D ↔
      3 ≤ ENat.card V ∧ IsStronglyBiconnected D ∧
        ∀ e : V × V, D.Adj e.1 e.2 → IsStronglyBiconnected (deleteEdge D e) :=
  Iff.rfl

/-- A `2`-edge-strongly biconnected digraph has at least three vertices. -/
theorem IsTwoEdgeStronglyBiconnected.card_ge_three {D : Digraph V}
    (h : IsTwoEdgeStronglyBiconnected D) : 3 ≤ ENat.card V := h.1

/-- A `2`-edge-strongly biconnected digraph is strongly biconnected. -/
theorem IsTwoEdgeStronglyBiconnected.isStronglyBiconnected {D : Digraph V}
    (h : IsTwoEdgeStronglyBiconnected D) : IsStronglyBiconnected D := h.2.1

/-- Deleting any arc from a `2`-edge-strongly biconnected digraph leaves a strongly biconnected
digraph. -/
theorem IsTwoEdgeStronglyBiconnected.deleteEdge_isStronglyBiconnected {D : Digraph V}
    (h : IsTwoEdgeStronglyBiconnected D) {e : V × V} (he : D.Adj e.1 e.2) :
    IsStronglyBiconnected (deleteEdge D e) := h.2.2 e he

/-- Adding edges preserves `2`-edge-strong biconnectedness. -/
theorem IsTwoEdgeStronglyBiconnected.mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (h2 : IsTwoEdgeStronglyBiconnected D₁) : IsTwoEdgeStronglyBiconnected D₂ := by
  refine ⟨h2.1, h2.2.1.mono h, fun e _ ↦ ?_⟩
  by_cases he : D₁.Adj e.1 e.2
  · exact (h2.2.2 e he).mono (deleteEdge_mono h e)
  · exact h2.2.1.mono (le_deleteEdge_of_not_adj h he)

/-- Equivalence between `IsTwoEdgeStronglyBiconnected` (Abstract) and
`IsKEdgeStronglyBiconnected D 2` (Section 1). -/
theorem isTwoEdgeStronglyBiconnected_iff_isKEdgeStronglyBiconnected_two (D : Digraph V) :
    IsTwoEdgeStronglyBiconnected D ↔ IsKEdgeStronglyBiconnected D 2 := by
  constructor
  · rintro ⟨hcard, hsb, hdel⟩
    refine ⟨hcard, hsb, fun L hL ↦ ?_⟩
    rcases Nat.lt_succ_iff.mp hL with hle
    rcases Nat.eq_zero_or_pos L.card with h0 | hpos
    · have hLe : L = ∅ := Finset.card_eq_zero.mp h0
      subst hLe
      simpa using hsb
    · have h1 : L.card = 1 := le_antisymm hle hpos
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton, deleteEdges_singleton]
      by_cases he : D.Adj e.1 e.2
      · exact hdel e he
      · rw [deleteEdge_of_not_adj he]
        exact hsb
  · rintro ⟨hcard, hsb, hdel⟩
    refine ⟨hcard, hsb, fun e _ ↦ ?_⟩
    have h1 := hdel {e} (by simp)
    simpa only [Finset.coe_singleton, deleteEdges_singleton] using h1

/-- A strongly biconnected directed graph with at least three vertices is `2`-edge-strongly
biconnected if and only if it has no b-bridges (Section 1 of `arXiv:2207.03401`). -/
theorem isTwoEdgeStronglyBiconnected_iff_no_bBridges {D : Digraph V}
    (hcard : 3 ≤ ENat.card V) (hsb : IsStronglyBiconnected D) :
    IsTwoEdgeStronglyBiconnected D ↔ ∀ e : V × V, ¬ IsBBridge D e := by
  constructor
  · intro h2 e ⟨he, hnot⟩
    exact hnot (h2.2.2 e he)
  · intro hno
    refine ⟨hcard, hsb, fun e he ↦ ?_⟩
    by_contra hnot
    exact hno e ⟨he, hnot⟩

/-- A *strongly biconnected component* of `D` (Wu–Grumbach 2010) is a maximal vertex set `B`
whose induced digraph `D.induce B` is strongly biconnected. -/
def IsStronglyBiconnectedComponent (D : Digraph V) (B : Set V) : Prop :=
  Maximal (fun C : Set V ↦ IsStronglyBiconnected (D.induce C)) B

/-- Characterization of `IsStronglyBiconnectedComponent`. -/
theorem isStronglyBiconnectedComponent_iff (D : Digraph V) (B : Set V) :
    IsStronglyBiconnectedComponent D B ↔
      Maximal (fun C : Set V ↦ IsStronglyBiconnected (D.induce C)) B :=
  Iff.rfl

/-- Every strongly biconnected component induces a strongly biconnected digraph. -/
theorem IsStronglyBiconnectedComponent.isStronglyBiconnected {D : Digraph V} {B : Set V}
    (h : IsStronglyBiconnectedComponent D B) : IsStronglyBiconnected (D.induce B) :=
  h.prop

/-- A directed graph `D` is *`k`-edge-connected* when its adjacency arrow family `D.AdjHom` is
`k`-arc-strong in `TauCeti`. -/
def IsKEdgeConnected (D : Digraph V) (k : ℕ) : Prop :=
  IsArcStrong D.AdjHom k

/-- A directed graph `D` is *`2`-edge-connected* when it is `2`-arc-strong. -/
def IsTwoEdgeConnected (D : Digraph V) : Prop :=
  IsKEdgeConnected D 2

/-- Characterization of `IsTwoEdgeConnected` as `IsKEdgeConnected D 2`. -/
theorem isTwoEdgeConnected_iff_isKEdgeConnected_two (D : Digraph V) :
    IsTwoEdgeConnected D ↔ IsKEdgeConnected D 2 :=
  Iff.rfl

/-- Characterization of `k`-edge-connectedness via `deleteEdges`. -/
theorem isKEdgeConnected_iff_deleteEdges (D : Digraph V) (k : ℕ) :
    IsKEdgeConnected D k ↔
      ∀ L : Finset (V × V), L.card < k →
        IsStronglyConnected (deleteEdges D (L : Set (V × V))) := by
  classical
  rw [IsKEdgeConnected, Digraph.isArcStrong_iff]
  constructor
  · intro h L hL
    let L' : Finset (V × V) := L.filter fun e ↦ D.Adj e.1 e.2
    have hL'_adj : ∀ e ∈ L', D.Adj e.1 e.2 := fun e he ↦
      ((Finset.mem_filter (p := fun p : V × V ↦ D.Adj p.1 p.2)).mp he).2
    let F : Finset (Σ v w, D.AdjHom v w) :=
      L'.attach.image fun e ↦ ⟨e.1.1, e.1.2, ⟨hL'_adj e.1 e.2⟩⟩
    have hFcard : F.card ≤ L.card := by
      calc F.card ≤ L'.attach.card := Finset.card_image_le
        _ = L'.card := Finset.card_attach
        _ ≤ L.card := Finset.card_filter_le _ _
    have hsc := h F (lt_of_le_of_lt hFcard hL)
    have hle : D.deleteArrows (F : Set _) ≤ deleteEdges D (L : Set (V × V)) := by
      intro u v huv
      rw [Digraph.deleteArrows_adj] at huv
      rcases huv with ⟨e, heF⟩
      refine ⟨e.down, fun hmem ↦ heF ?_⟩
      simp only [Finset.mem_coe, F, Finset.mem_image]
      have hmem' : (u, v) ∈ L' := Finset.mem_filter.mpr ⟨hmem, e.down⟩
      exact ⟨⟨(u, v), hmem'⟩, Finset.mem_attach _ _, rfl⟩
    exact fun s t ↦ ReflTransGen.mono (fun _ _ hab ↦ hle hab) s t (hsc s t)
  · intro h F hF s t
    let L : Finset (V × V) := F.image (fun a ↦ (a.1, a.2.1))
    have hLcard : L.card ≤ F.card := Finset.card_image_le
    have hsc := h L (lt_of_le_of_lt hLcard hF)
    have hle : deleteEdges D (L : Set (V × V)) ≤ D.deleteArrows (F : Set _) := by
      intro u v huv
      rw [Digraph.deleteArrows_adj]
      refine ⟨⟨huv.1⟩, fun heF ↦ huv.2 ?_⟩
      simp only [Finset.mem_coe, L, Finset.mem_image]
      exact ⟨⟨u, v, ⟨huv.1⟩⟩, heF, rfl⟩
    exact ReflTransGen.mono (fun _ _ hab ↦ hle hab) s t (hsc s t)

/-- A digraph is `2`-edge-connected iff it is strongly connected and has no strong bridges. -/
theorem isTwoEdgeConnected_iff (D : Digraph V) :
    IsTwoEdgeConnected D ↔
      IsStronglyConnected D ∧
        ∀ e : V × V, D.Adj e.1 e.2 → IsStronglyConnected (deleteEdge D e) := by
  rw [IsTwoEdgeConnected, isKEdgeConnected_iff_deleteEdges]
  constructor
  · intro h
    refine ⟨?_, fun e _ ↦ ?_⟩
    · simpa using h ∅ (by simp)
    · simpa only [Finset.coe_singleton, deleteEdges_singleton] using h {e} (by simp)
  · rintro ⟨hsc, hdel⟩ L hL
    rcases Nat.eq_zero_or_pos L.card with h0 | hpos
    · have hLe : L = ∅ := Finset.card_eq_zero.mp h0
      subst hLe
      simpa using hsc
    · have h1 : L.card = 1 := le_antisymm (Nat.lt_succ_iff.mp hL) hpos
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
      rw [Finset.coe_singleton, deleteEdges_singleton]
      by_cases he : D.Adj e.1 e.2
      · exact hdel e he
      · rw [deleteEdge_of_not_adj he]
        exact hsc

/-- Adding edges preserves `k`-edge-connectedness. -/
theorem IsKEdgeConnected.mono {D₁ D₂ : Digraph V} {k : ℕ} (h : D₁ ≤ D₂)
    (hk : IsKEdgeConnected D₁ k) : IsKEdgeConnected D₂ k := by
  rw [isKEdgeConnected_iff_deleteEdges] at hk ⊢
  exact fun L hL ↦ (hk L hL).mono (deleteEdges_mono h _)

/-- Adding edges preserves `2`-edge-connectedness. -/
theorem IsTwoEdgeConnected.mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂)
    (h2 : IsTwoEdgeConnected D₁) : IsTwoEdgeConnected D₂ :=
  IsKEdgeConnected.mono h h2

/-- Every `2`-edge-strongly biconnected digraph is `2`-edge-connected (proof of Lemma 2.4). -/
theorem IsTwoEdgeStronglyBiconnected.isTwoEdgeConnected {D : Digraph V}
    (h2 : IsTwoEdgeStronglyBiconnected D) : IsTwoEdgeConnected D :=
  (isTwoEdgeConnected_iff D).mpr ⟨h2.2.1.1, fun e he ↦ (h2.2.2 e he).1⟩

/-- A spanning subgraph `H ≤ G` is a *minimal `k`-edge-connected subgraph* of `G` when `H` is
`k`-edge-connected and deleting any arc of `H` destroys `k`-edge-connectedness. -/
def IsMinimalKEdgeConnectedSubgraph (G H : Digraph V) (k : ℕ) : Prop :=
  H ≤ G ∧ IsKEdgeConnected H k ∧
    ∀ e : V × V, H.Adj e.1 e.2 → ¬ IsKEdgeConnected (deleteEdge H e) k

/-- Characterization of `IsMinimalKEdgeConnectedSubgraph`. -/
theorem isMinimalKEdgeConnectedSubgraph_iff (G H : Digraph V) (k : ℕ) :
    IsMinimalKEdgeConnectedSubgraph G H k ↔
      H ≤ G ∧ IsKEdgeConnected H k ∧
        ∀ e : V × V, H.Adj e.1 e.2 → ¬ IsKEdgeConnected (deleteEdge H e) k :=
  Iff.rfl

/-- A minimal `k`-edge-connected subgraph is a spanning subgraph of `G`. -/
theorem IsMinimalKEdgeConnectedSubgraph.le {G H : Digraph V} {k : ℕ}
    (h : IsMinimalKEdgeConnectedSubgraph G H k) : H ≤ G := h.1

/-- A minimal `k`-edge-connected subgraph is `k`-edge-connected. -/
theorem IsMinimalKEdgeConnectedSubgraph.isKEdgeConnected {G H : Digraph V} {k : ℕ}
    (h : IsMinimalKEdgeConnectedSubgraph G H k) : IsKEdgeConnected H k := h.2.1

/-- Deleting any edge from a minimal `k`-edge-connected subgraph breaks `k`-edge-connectedness. -/
theorem IsMinimalKEdgeConnectedSubgraph.not_isKEdgeConnected_deleteEdge {G H : Digraph V} {k : ℕ}
    (h : IsMinimalKEdgeConnectedSubgraph G H k) {e : V × V} (he : H.Adj e.1 e.2) :
    ¬ IsKEdgeConnected (deleteEdge H e) k := h.2.2 e he

/-- A spanning subgraph `H ≤ G` is a *minimal `2`-edge-connected subgraph* of `G` when `H` is
`2`-edge-connected and deleting any arc of `H` destroys `2`-edge-connectedness. -/
def IsMinimalTwoEdgeConnectedSubgraph (G H : Digraph V) : Prop :=
  IsMinimalKEdgeConnectedSubgraph G H 2

/-- Characterization of `IsMinimalTwoEdgeConnectedSubgraph`. -/
theorem isMinimalTwoEdgeConnectedSubgraph_iff (G H : Digraph V) :
    IsMinimalTwoEdgeConnectedSubgraph G H ↔ IsMinimalKEdgeConnectedSubgraph G H 2 :=
  Iff.rfl

/-- A minimal `2`-edge-connected subgraph is a spanning subgraph of `G`. -/
theorem IsMinimalTwoEdgeConnectedSubgraph.le {G H : Digraph V}
    (h : IsMinimalTwoEdgeConnectedSubgraph G H) : H ≤ G := h.1

/-- A minimal `2`-edge-connected subgraph is `2`-edge-connected. -/
theorem IsMinimalTwoEdgeConnectedSubgraph.isTwoEdgeConnected {G H : Digraph V}
    (h : IsMinimalTwoEdgeConnectedSubgraph G H) : IsTwoEdgeConnected H := h.2.1

/-- Deleting any arc from a minimal `2`-edge-connected subgraph breaks `2`-edge-connectedness. -/
theorem IsMinimalTwoEdgeConnectedSubgraph.not_isTwoEdgeConnected_deleteEdge {G H : Digraph V}
    (h : IsMinimalTwoEdgeConnectedSubgraph G H) {e : V × V} (he : H.Adj e.1 e.2) :
    ¬ IsTwoEdgeConnected (deleteEdge H e) := h.2.2 e he

/-- Any proper subgraph of a minimal `k`-edge-connected subgraph fails to be `k`-edge-connected. -/
theorem IsMinimalKEdgeConnectedSubgraph.eq_of_le {G H H' : Digraph V} {k : ℕ}
    (hmin : IsMinimalKEdgeConnectedSubgraph G H k) (hle : H' ≤ H)
    (hk : IsKEdgeConnected H' k) : H' = H := by
  ext u v
  refine ⟨fun huv ↦ hle huv, fun huv ↦ ?_⟩
  by_contra hnot
  have hle' : H' ≤ deleteEdge H (u, v) := le_deleteEdge_of_not_adj hle hnot
  exact hmin.2.2 (u, v) huv (hk.mono hle')

/-- A minimal `2`-edge-connected subgraph is loopless. -/
theorem IsMinimalKEdgeConnectedSubgraph.not_adj_self {G H : Digraph V} {k : ℕ}
    (hmin : IsMinimalKEdgeConnectedSubgraph G H k) (v : V) : ¬ H.Adj v v := by
  intro hvv
  apply hmin.2.2 (v, v) hvv
  rw [isKEdgeConnected_iff_deleteEdges]
  intro L hL s t
  have hsc := (isKEdgeConnected_iff_deleteEdges H k).mp hmin.2.1 L hL s t
  induction hsc with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih =>
    by_cases heq : a = b
    · exact heq ▸ ih
    · refine ih.tail ⟨⟨hab.1, fun hpair ↦ ?_⟩, hab.2⟩
      have h1 : a = v := congrArg Prod.fst hpair
      have h2 : b = v := congrArg Prod.snd hpair
      exact heq (h1.trans h2.symm)

end Connectivity

section CardinalitiesAndLowerBound

variable {V : Type u}

/-- The number of directed edges (arcs) of a digraph `D` (equals `0` when infinite). -/
noncomputable def arcCount (D : Digraph V) : ℕ :=
  Set.ncard { e : V × V | D.Adj e.1 e.2 }

/-- Cardinality formula for `arcCount`. -/
theorem arcCount_eq_ncard (D : Digraph V) :
    arcCount D = Set.ncard { e : V × V | D.Adj e.1 e.2 } := by rfl

/-- The number of b-bridges of a digraph `D`. -/
noncomputable def bBridgeCount (D : Digraph V) : ℕ :=
  Set.ncard { e : V × V | IsBBridge D e }

/-- Cardinality formula for `bBridgeCount`. -/
theorem bBridgeCount_eq_ncard (D : Digraph V) :
    bBridgeCount D = Set.ncard { e : V × V | IsBBridge D e } := by rfl

/-- The number of strongly biconnected components of a digraph `D`. -/
noncomputable def sbcCount (D : Digraph V) : ℕ :=
  Set.ncard { B : Set V | IsStronglyBiconnectedComponent D B }

/-- Cardinality formula for `sbcCount`. -/
theorem sbcCount_eq_ncard (D : Digraph V) :
    sbcCount D = Set.ncard { B : Set V | IsStronglyBiconnectedComponent D B } := by rfl

/-- Decidable finset formula for `arcCount`. -/
theorem arcCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    arcCount D = (Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2).card := by
  rw [arcCount, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨u, v⟩
  simp

/-- Monotonicity of `arcCount`. -/
@[gcongr]
theorem arcCount_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    arcCount D₁ ≤ arcCount D₂ :=
  Set.ncard_le_ncard (fun _ he ↦ h he) (Set.toFinite _)

/-- Adding a non-edge increases `arcCount` by `1`. -/
theorem arcCount_addEdge_of_not_adj [Finite V] {D : Digraph V} {e : V × V}
    (h : ¬ D.Adj e.1 e.2) :
    arcCount (addEdge D e) = arcCount D + 1 := by
  have hset : { p : V × V | (addEdge D e).Adj p.1 p.2 } =
      insert e { p : V × V | D.Adj p.1 p.2 } := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, addEdge_adj, Set.mem_insert_iff]
    tauto
  rw [arcCount, arcCount, hset, Set.ncard_insert_of_notMem h (Set.toFinite _)]

/-- Adding any edge increases `arcCount` by at most `1`. -/
theorem arcCount_addEdge_le [Finite V] (D : Digraph V) (e : V × V) :
    arcCount (addEdge D e) ≤ arcCount D + 1 := by
  by_cases h : D.Adj e.1 e.2
  · have heq : addEdge D e = D := by
      ext u v
      simp only [addEdge_adj, or_iff_left_iff_imp]
      rintro rfl
      exact h
    rw [heq]
    exact Nat.le_succ _
  · rw [arcCount_addEdge_of_not_adj h]

/-- `arcCount` equals the sum of vertex out-degrees. -/
theorem arcCount_eq_sum_outDeg [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    arcCount D = ∑ v : V, (Finset.univ.filter fun w : V ↦ D.Adj v w).card := by
  rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Finset.card_filter]

/-- `arcCount` equals the sum of vertex in-degrees. -/
theorem arcCount_eq_sum_inDeg [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    arcCount D = ∑ v : V, (Finset.univ.filter fun u : V ↦ D.Adj u v).card := by
  rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type_right]
  simp only [Finset.card_filter]

/-- Every vertex in a `k`-edge-connected finite digraph with at least two vertices has out-degree
at least `k`. -/
theorem k_le_outDeg_of_isKEdgeConnected [Fintype V] [Nontrivial V] {D : Digraph V}
    [DecidableRel D.Adj] {k : ℕ} (hk : IsKEdgeConnected D k) (v : V) :
    k ≤ (Finset.univ.filter fun w : V ↦ D.Adj v w).card := by
  have h1 : (k : ℕ∞) ≤ arcConnectivity D.AdjHom :=
    (TauCeti.isArcStrong_iff_le_arcConnectivity k).mp hk
  have h2 : arcConnectivity D.AdjHom ≤ (#{w | D.Adj v w} : ℕ∞) :=
    Digraph.arcConnectivity_le_card_out (D := D) v
  exact_mod_cast h1.trans h2

/-- Every vertex in a `k`-edge-connected finite digraph with at least two vertices has in-degree
at least `k`. -/
theorem k_le_inDeg_of_isKEdgeConnected [Fintype V] [Nontrivial V] {D : Digraph V}
    [DecidableRel D.Adj] {k : ℕ} (hk : IsKEdgeConnected D k) (v : V) :
    k ≤ (Finset.univ.filter fun u : V ↦ D.Adj u v).card := by
  have h1 : (k : ℕ∞) ≤ arcConnectivity D.AdjHom :=
    (TauCeti.isArcStrong_iff_le_arcConnectivity k).mp hk
  have h2 : arcConnectivity D.AdjHom ≤ (#{u | D.Adj u v} : ℕ∞) :=
    Digraph.arcConnectivity_le_card_in (D := D) v
  exact_mod_cast h1.trans h2

/-- Every `k`-edge-connected finite digraph on at least two vertices has at least `k * |V|` arcs. -/
theorem k_mul_card_le_arcCount_of_isKEdgeConnected [Fintype V] [Nontrivial V] {D : Digraph V}
    {k : ℕ} (hk : IsKEdgeConnected D k) : k * Fintype.card V ≤ arcCount D := by
  classical
  rw [arcCount_eq_sum_outDeg]
  calc k * Fintype.card V = ∑ _v : V, k := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_comm]
    _ ≤ ∑ v : V, (Finset.univ.filter fun w : V ↦ D.Adj v w).card :=
      Finset.sum_le_sum fun v _ ↦ k_le_outDeg_of_isKEdgeConnected hk v

/-- An optimal solution for the Minimum `2`-Edge-Strongly Biconnected Spanning Subgraph
(M2ESBSS) problem on `G`. -/
def IsOptimalM2ESBSS (G H : Digraph V) : Prop :=
  H ≤ G ∧ IsTwoEdgeStronglyBiconnected H ∧
    ∀ H' : Digraph V, H' ≤ G → IsTwoEdgeStronglyBiconnected H' → arcCount H ≤ arcCount H'

/-- Characterization of `IsOptimalM2ESBSS`. -/
theorem isOptimalM2ESBSS_iff (G H : Digraph V) :
    IsOptimalM2ESBSS G H ↔
      H ≤ G ∧ IsTwoEdgeStronglyBiconnected H ∧
        ∀ H' : Digraph V, H' ≤ G → IsTwoEdgeStronglyBiconnected H' → arcCount H ≤ arcCount H' :=
  Iff.rfl

/-- An optimal solution for the Minimum `2`-Edge-Connected Spanning Subgraph (M2ECSS) problem
on `G`. -/
def IsOptimalM2ECSS (G H : Digraph V) : Prop :=
  H ≤ G ∧ IsTwoEdgeConnected H ∧
    ∀ H' : Digraph V, H' ≤ G → IsTwoEdgeConnected H' → arcCount H ≤ arcCount H'

/-- Characterization of `IsOptimalM2ECSS`. -/
theorem isOptimalM2ECSS_iff (G H : Digraph V) :
    IsOptimalM2ECSS G H ↔
      H ≤ G ∧ IsTwoEdgeConnected H ∧
        ∀ H' : Digraph V, H' ≤ G → IsTwoEdgeConnected H' → arcCount H ≤ arcCount H' :=
  Iff.rfl

/-- **Lemma 2.4 (, general form)**: Every `2`-edge-strongly
biconnected finite directed graph has at least `2 * |V|` edges. -/
theorem two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected [Fintype V] {D : Digraph V}
    (h2 : IsTwoEdgeStronglyBiconnected D) : 2 * Fintype.card V ≤ arcCount D := by
  have hcard : 3 ≤ Fintype.card V := by
    have h := h2.1
    rw [ENat.card_eq_coe_fintype_card] at h
    exact_mod_cast h
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact k_mul_card_le_arcCount_of_isKEdgeConnected h2.isTwoEdgeConnected

/-- **Lemma 2.4**: Any optimal solution `H` for the M2ESBSS
problem on `G` has at least `2 * |V|` edges. (Note that `IsOptimalM2ESBSS G H` implies `G` itself
is `2`-edge-strongly biconnected via monotonicity.) -/
theorem two_mul_card_le_arcCount_of_isOptimalM2ESBSS [Fintype V] {G H : Digraph V}
    (hopt : IsOptimalM2ESBSS G H) :
    2 * Fintype.card V ≤ arcCount H :=
  two_mul_card_le_arcCount_of_isTwoEdgeStronglyBiconnected hopt.2.1

/-- Existence of an optimal M2ESBSS solution for any finite `2`-edge-strongly biconnected
digraph `G`. -/
theorem exists_isOptimalM2ESBSS [Finite V] {G : Digraph V}
    (hG : IsTwoEdgeStronglyBiconnected G) :
    ∃ H : Digraph V, IsOptimalM2ESBSS G H := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun H : Digraph V ↦ H ≤ G ∧ IsTwoEdgeStronglyBiconnected H
  have hne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩⟩
  obtain ⟨H, hHS, hmin⟩ := S.exists_min_image arcCount hne
  rcases Finset.mem_filter.mp hHS with ⟨_, hHG, hH2⟩
  exact ⟨H, hHG, hH2, fun H' hH'G hH'2 ↦ hmin H' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH'G,
    hH'2⟩)⟩

/-- Every `k`-edge-connected finite digraph contains a minimal `k`-edge-connected spanning
subgraph. -/
theorem exists_isMinimalKEdgeConnectedSubgraph [Finite V] {G : Digraph V} {k : ℕ}
    (hG : IsKEdgeConnected G k) : ∃ H : Digraph V, IsMinimalKEdgeConnectedSubgraph G H k := by
  classical
  let _ := Fintype.ofFinite V
  let S : Finset (Digraph V) :=
    Finset.univ.filter fun H : Digraph V ↦ H ≤ G ∧ IsKEdgeConnected H k
  have hne : S.Nonempty := ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hG⟩⟩
  obtain ⟨H, hHS, hmin⟩ := S.exists_min_image arcCount hne
  rcases Finset.mem_filter.mp hHS with ⟨_, hHG, hHk⟩
  refine ⟨H, hHG, hHk, fun e he hdel ↦ ?_⟩
  have hmem : deleteEdge H e ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (deleteEdge_le H e).trans hHG, hdel⟩
  have hle := hmin (deleteEdge H e) hmem
  have hlt : arcCount (deleteEdge H e) < arcCount H := by
    have hadd : addEdge (deleteEdge H e) e = H := by
      ext u v
      simp only [addEdge_adj, deleteEdge_adj]
      constructor
      · rintro (⟨h1, _⟩ | rfl)
        · exact h1
        · exact he
      · intro h1
        by_cases h2 : (u, v) = e
        · exact Or.inr h2
        · exact Or.inl ⟨h1, h2⟩
    have hnot : ¬ (deleteEdge H e).Adj e.1 e.2 := by simp
    have heq := arcCount_addEdge_of_not_adj hnot
    rw [hadd] at heq
    omega
  omega

end CardinalitiesAndLowerBound

end Papers.arxiv_2207_03401
