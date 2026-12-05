module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import TauCeti.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Basic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Core Definitions and Structural Bounds for Minimum Strongly Biconnected Spanning Subgraphs

This module defines strongly connected directed graphs, biconnected undirected graphs, strongly
biconnected directed graphs, strongly biconnected components, and the optimal spanning subgraph
sizes for the minimum strongly connected spanning subgraph (MSCSS), minimum strongly biconnected
spanning subgraph (Min-SBSS), and minimum 2-vertex-connected / biconnected spanning undirected
subgraph problems from Raed Jaberi, *Minimum strongly biconnected spanning directed subgraph
problem* (`arXiv:2207.04321`).

## Main definitions

- `underlyingGraph`: the underlying undirected simple graph `SimpleGraph.fromRel G.Adj`.
- `IsLoopless`: a digraph has no self-loops (`∀ v, ¬G.Adj v v`).
- `IsStronglyConnected`: mutual directed reachability (`∀ u v, Relation.ReflTransGen G.Adj u v`).
- `IsBiconnected`: connected simple graph with no articulation point (`SimpleGraph.IsCutVertex`).
- `IsStronglyBiconnected`: strongly connected with biconnected underlying undirected graph.
- `IsStronglyBiconnectedComponent`: maximal strongly biconnected induced subgraph.
- `arcCount`, `edgeCount`, `optSCSS`, `optSBSS`, `optBiconnected`, `optTwoVertexConnected`.

## Main results

- `optSCSS_le_optSBSS`: Lemma 2.1 (`\label{def:sizeofsbss}`, `main.tex:217-222`).
- `optBiconnected_underlyingGraph_le_optSBSS` and
  `optTwoVertexConnected_underlyingGraph_le_optSBSS`: Lemma 2.6
  (`\label{def:sizeofsbssbsubgraph}`, `main.tex:283-288`).
- `card_le_arcCount_of_isStronglyConnected`: every strongly connected loopless digraph on
  `n ≥ 2` vertices has at least `n` arcs (`main.tex:278`).
- `isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected`: in any strongly connected
  digraph, the strongly biconnected components coincide with the blocks of its underlying graph.
- `blockCount_le_card_sub_one`: any finite connected simple graph on `n ≥ 2` vertices has at most
  `n - 1` blocks (at least `1`).
- `blockCount_addEdge_lt`: adding an edge between two vertices not sharing a block strictly
  decreases the number of blocks.
-/

public section

namespace Papers.arxiv_2207_04321

/-! ### 1. Digraph Connectivity and Underlying Undirected Graphs -/

section BasicDefs

variable {V : Type*}

/-- The underlying undirected simple graph of a directed graph `G`: two distinct vertices are
adjacent iff they are joined by an arc in either direction. -/
def underlyingGraph (G : Digraph V) : SimpleGraph V :=
  SimpleGraph.fromRel G.Adj

/-- Adjacency characterization for `underlyingGraph`. -/
theorem underlyingGraph_adj {G : Digraph V} {u v : V} :
    (underlyingGraph G).Adj u v ↔ u ≠ v ∧ (G.Adj u v ∨ G.Adj v u) :=
  SimpleGraph.fromRel_adj G.Adj u v

/-- `underlyingGraph` is monotone with respect to the subgraph order on `Digraph V`. -/
@[gcongr]
theorem underlyingGraph_mono {G H : Digraph V} (h : G ≤ H) :
    underlyingGraph G ≤ underlyingGraph H := by
  intro u v huv
  rw [underlyingGraph_adj] at huv ⊢
  exact ⟨huv.1, huv.2.imp (fun h1 => h h1) (fun h2 => h h2)⟩

/-- `underlyingGraph` distributes over binary suprema. -/
theorem underlyingGraph_sup (G H : Digraph V) :
    underlyingGraph (G ⊔ H) = underlyingGraph G ⊔ underlyingGraph H := by
  ext u v
  simp only [underlyingGraph_adj, Digraph.sup_adj, SimpleGraph.sup_adj]
  tauto

/-- A directed graph is *loopless* if it contains no self-loops. -/
def IsLoopless (G : Digraph V) : Prop :=
  ∀ v : V, ¬G.Adj v v

/-- Characterization of `IsLoopless`. -/
theorem isLoopless_iff {G : Digraph V} : IsLoopless G ↔ ∀ v : V, ¬G.Adj v v :=
  Iff.rfl

/-- Every subgraph of a loopless digraph is loopless. -/
theorem IsLoopless.mono {H G : Digraph V} (hG : IsLoopless G) (hle : H ≤ G) :
    IsLoopless H :=
  fun v hv => hG v (hle hv)

/-- A directed graph is *strongly connected* if every vertex can reach every other vertex via a
directed walk. -/
def IsStronglyConnected (G : Digraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen G.Adj u v

/-- Characterization of `IsStronglyConnected`. -/
theorem isStronglyConnected_iff {G : Digraph V} :
    IsStronglyConnected G ↔ ∀ u v : V, Relation.ReflTransGen G.Adj u v :=
  Iff.rfl

/-- Directed reachability between any pair of vertices in a strongly connected digraph. -/
theorem IsStronglyConnected.reachable {G : Digraph V} (hG : IsStronglyConnected G) (u v : V) :
    Relation.ReflTransGen G.Adj u v :=
  hG u v

/-- Strong connectivity is preserved by adding arcs. -/
theorem IsStronglyConnected.mono {H G : Digraph V} (hH : IsStronglyConnected H) (hle : H ≤ G) :
    IsStronglyConnected G := by
  intro u v
  induction hH u v with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hle hbc)

/-- Directed reachability implies undirected reachability in the underlying graph. -/
theorem reachable_underlyingGraph_of_reflTransGen {G : Digraph V} {u v : V}
    (h : Relation.ReflTransGen G.Adj u v) : (underlyingGraph G).Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl u
  | @tail b c _ hbc ih =>
    by_cases heq : b = c
    · exact heq ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable (underlyingGraph_adj.mpr ⟨heq, Or.inl hbc⟩))

/-- The underlying undirected graph of a strongly connected digraph on a nonempty vertex set is
connected (noted in `main.tex:68`). -/
theorem IsStronglyConnected.connected_underlyingGraph [Nonempty V] {G : Digraph V}
    (hG : IsStronglyConnected G) : (underlyingGraph G).Connected :=
  SimpleGraph.Connected.mk fun u v => reachable_underlyingGraph_of_reflTransGen (hG u v)

/-- An undirected simple graph is *biconnected* if it is connected and has no articulation point
(cut vertex). -/
def IsBiconnected (U : SimpleGraph V) : Prop :=
  U.Connected ∧ ∀ v : V, ¬U.IsCutVertex v

/-- Characterization of `IsBiconnected`. -/
theorem isBiconnected_iff {U : SimpleGraph V} :
    IsBiconnected U ↔ U.Connected ∧ ∀ v : V, ¬U.IsCutVertex v :=
  Iff.rfl

/-- A biconnected graph is connected. -/
theorem IsBiconnected.connected {U : SimpleGraph V} (hU : IsBiconnected U) : U.Connected :=
  hU.1

/-- A biconnected graph has no articulation point. -/
theorem IsBiconnected.not_isCutVertex {U : SimpleGraph V} (hU : IsBiconnected U) (v : V) :
    ¬U.IsCutVertex v :=
  hU.2 v

/-- Bridge to `TauCeti`'s `2`-vertex-connectivity: a simple graph is `2`-vertex-connected iff it
has at least `3` vertices and is biconnected. -/
theorem isVertexConnected_two_iff_isBiconnected {U : SimpleGraph V} :
    U.IsVertexConnected 2 ↔ 3 ≤ ENat.card V ∧ IsBiconnected U := by
  rw [SimpleGraph.isVertexConnected_two_iff, IsBiconnected]

/-- Lifting a walk whose support stays in `S` to a walk in `U.induce S`. -/
private def walkToInduce {U : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : U.Walk a b) (hall : ∀ x ∈ p.support, x ∈ S),
      (U.induce S).Walk ⟨a, hall a p.start_mem_support⟩ ⟨b, hall b p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := v) h p, hall =>
    SimpleGraph.Walk.cons (v := (⟨v, hall v (List.mem_cons_of_mem _ p.start_mem_support)⟩ : S))
      (show (U.induce S).Adj _ _ from h)
      (walkToInduce p fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem reachable_induce_of_walk {U : SimpleGraph V} {S : Set V} {a b : V}
    (p : U.Walk a b) (hall : ∀ x ∈ p.support, x ∈ S) :
    (U.induce S).Reachable ⟨a, hall a p.start_mem_support⟩ ⟨b, hall b p.end_mem_support⟩ :=
  ⟨walkToInduce p hall⟩

/-- Deleting any vertex from a connected graph with no cut vertices leaves a preconnected graph. -/
theorem IsBiconnected.preconnected_induce_compl {U : SimpleGraph V} (hU : IsBiconnected U)
    (v : V) : (U.induce ({v}ᶜ : Set V)).Preconnected := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have ha' : a ≠ v := Set.mem_compl_singleton_iff.mp ha
  have hb' : b ≠ v := Set.mem_compl_singleton_iff.mp hb
  obtain ⟨p, hp⟩ :=
    (hU.1 a b).exists_walk_notMem_support_of_not_isCutVertex (hU.2 v) ha' hb'
  exact reachable_induce_of_walk (S := {v}ᶜ) p fun x hx =>
    Set.mem_compl_singleton_iff.mpr fun hxv => hp (hxv ▸ hx)

private theorem support_mapLe_eq {U₁ U₂ : SimpleGraph V} (hle : U₁ ≤ U₂) {u w : V}
    (p : U₁.Walk u w) : (p.mapLe hle).support = p.support := by
  simp [SimpleGraph.Walk.mapLe]

/-- Biconnectedness is preserved by adding edges on the same vertex set. -/
theorem IsBiconnected.mono {U₁ U₂ : SimpleGraph V} (hU₁ : IsBiconnected U₁) (hle : U₁ ≤ U₂) :
    IsBiconnected U₂ := by
  refine ⟨hU₁.1.mono hle, fun v hv => ?_⟩
  rw [SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, _, hall⟩ := hv
  obtain ⟨p, hp⟩ :=
    (hU₁.1 u w).exists_walk_notMem_support_of_not_isCutVertex (hU₁.2 v) huv hwv
  have hmem := hall (p.mapLe hle)
  rw [support_mapLe_eq] at hmem
  exact hp hmem

/-- A directed graph `G` is *strongly biconnected* (Wu and Grumbach 2010; `main.tex:68`) if `G` is
strongly connected and its underlying undirected graph is biconnected (connected with no
articulation point). -/
def IsStronglyBiconnected (G : Digraph V) : Prop :=
  IsStronglyConnected G ∧ IsBiconnected (underlyingGraph G)

/-- Characterization of `IsStronglyBiconnected`. -/
theorem isStronglyBiconnected_iff {G : Digraph V} :
    IsStronglyBiconnected G ↔ IsStronglyConnected G ∧ IsBiconnected (underlyingGraph G) :=
  Iff.rfl

/-- A strongly biconnected digraph is strongly connected. -/
theorem IsStronglyBiconnected.isStronglyConnected {G : Digraph V} (hG : IsStronglyBiconnected G) :
    IsStronglyConnected G :=
  hG.1

/-- The underlying undirected graph of a strongly biconnected digraph is biconnected. -/
theorem IsStronglyBiconnected.isBiconnected_underlyingGraph {G : Digraph V}
    (hG : IsStronglyBiconnected G) : IsBiconnected (underlyingGraph G) :=
  hG.2

/-- Strong biconnectedness is preserved by adding arcs on the same vertex set. -/
theorem IsStronglyBiconnected.mono {H G : Digraph V} (hH : IsStronglyBiconnected H)
    (hle : H ≤ G) : IsStronglyBiconnected G :=
  ⟨hH.1.mono hle, hH.2.mono (underlyingGraph_mono hle)⟩

/-- A *strongly biconnected component* (Wu and Grumbach 2010) of a digraph `G` is a maximal vertex
subset `C` inducing a strongly biconnected subgraph of `G`. -/
def IsStronglyBiconnectedComponent (G : Digraph V) (C : Set V) : Prop :=
  Maximal (fun S : Set V => IsStronglyBiconnected (G.induce S)) C

end BasicDefs

/-! ### 2. Arc/Edge Counts and Optimal Spanning Subgraph Sizes -/

section CountsAndOptima

variable {V : Type*} [Fintype V]

/-- The number of directed arcs of a finite directed graph `G`. -/
noncomputable def arcCount (G : Digraph V) : ℕ := by
  classical exact (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card

/-- Evaluation of `arcCount` with an explicit `DecidableRel`. -/
theorem arcCount_eq_card_filter (G : Digraph V) [DecidableRel G.Adj] :
    arcCount G = (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card := by
  classical
  unfold arcCount
  congr 1
  ext e
  simp

/-- `arcCount` is monotone with respect to the subgraph order. -/
@[gcongr]
theorem arcCount_mono {H G : Digraph V} (hle : H ≤ G) : arcCount H ≤ arcCount G := by
  classical
  simp only [arcCount_eq_card_filter]
  exact Finset.card_le_card fun e he => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact hle he

/-- Subadditivity of `arcCount` under binary suprema. -/
theorem arcCount_sup_le (G H : Digraph V) : arcCount (G ⊔ H) ≤ arcCount G + arcCount H := by
  classical
  simp only [arcCount_eq_card_filter]
  calc
    (Finset.univ.filter fun e : V × V => (G ⊔ H).Adj e.1 e.2).card
      = ((Finset.univ.filter fun e : V × V => G.Adj e.1 e.2) ∪
          (Finset.univ.filter fun e : V × V => H.Adj e.1 e.2)).card := by
        congr 1
        ext e
        simp [Digraph.sup_adj]
    _ ≤ (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card +
        (Finset.univ.filter fun e : V × V => H.Adj e.1 e.2).card :=
      Finset.card_union_le _ _

/-- The number of arcs of the empty digraph is zero. -/
@[simp]
theorem arcCount_bot : arcCount (⊥ : Digraph V) = 0 := by
  classical
  simp [arcCount_eq_card_filter]

/-- The number of undirected edges of a finite simple graph `U`. -/
noncomputable def edgeCount (U : SimpleGraph V) : ℕ := by
  classical exact U.edgeFinset.card

/-- Evaluation of `edgeCount` with an explicit `DecidableRel`. -/
theorem edgeCount_eq_card_edgeFinset (U : SimpleGraph V) [DecidableRel U.Adj] :
    edgeCount U = U.edgeFinset.card := by
  classical
  unfold edgeCount
  congr 1
  ext e
  simp

/-- `edgeCount` is monotone with respect to the subgraph order. -/
@[gcongr]
theorem edgeCount_mono {U₁ U₂ : SimpleGraph V} (hle : U₁ ≤ U₂) :
    edgeCount U₁ ≤ edgeCount U₂ := by
  classical
  simp only [edgeCount_eq_card_edgeFinset]
  exact Finset.card_le_card fun e he => by
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hle he

/-- The underlying undirected graph of a digraph has at most as many undirected edges as the
digraph has directed arcs. -/
theorem edgeCount_underlyingGraph_le_arcCount (G : Digraph V) :
    edgeCount (underlyingGraph G) ≤ arcCount G := by
  classical
  rw [edgeCount_eq_card_edgeFinset, arcCount_eq_card_filter]
  let f : V × V → Sym2 V := fun e => s(e.1, e.2)
  have hsub : (underlyingGraph G).edgeFinset ⊆
      (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).image f := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (underlyingGraph G).Adj u v := he
      rw [underlyingGraph_adj] at huv
      rcases huv.2 with h1 | h2
      · exact Finset.mem_image.mpr ⟨(u, v), by simp [h1], rfl⟩
      · exact Finset.mem_image.mpr ⟨(v, u), by simp [h2], Sym2.eq_swap⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every undirected spanning subgraph `F ≤ underlyingGraph G` lifts to a directed spanning
subgraph `D ≤ G` with `F ≤ underlyingGraph D` and `arcCount D ≤ edgeCount F`. -/
theorem exists_lift_of_le_underlyingGraph {G : Digraph V} {F : SimpleGraph V}
    (hFG : F ≤ underlyingGraph G) :
    ∃ D : Digraph V, D ≤ G ∧ F ≤ underlyingGraph D ∧ arcCount D ≤ edgeCount F := by
  classical
  have hchoose : ∀ e : Sym2 V, e ∈ F.edgeFinset →
      ∃ p : V × V, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (underlyingGraph G).Adj u v := hFG he
      rw [underlyingGraph_adj] at huv
      rcases huv.2 with h1 | h2
      · exact ⟨(u, v), h1, rfl⟩
      · exact ⟨(v, u), h2, Sym2.eq_swap⟩
  let pick : F.edgeFinset → V × V := fun e => (hchoose e.1 e.2).choose
  let S : Finset (V × V) := Finset.univ.image pick
  let D : Digraph V := ⟨fun u v => (u, v) ∈ S⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro u v huv
    obtain ⟨e, _, heq⟩ := Finset.mem_image.mp huv
    have hspec : G.Adj (pick e).1 (pick e).2 := (hchoose e.1 e.2).choose_spec.1
    rw [heq] at hspec
    exact hspec
  · intro u v huv
    rw [underlyingGraph_adj]
    refine ⟨huv.ne, ?_⟩
    have hmem : s(u, v) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
    let e : F.edgeFinset := ⟨s(u, v), hmem⟩
    have hpe : pick e ∈ S := Finset.mem_image_of_mem pick (Finset.mem_univ e)
    have hsym : s((pick e).1, (pick e).2) = s(u, v) := (hchoose e.1 e.2).choose_spec.2
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; change (u, v) ∈ S; rwa [← h1, ← h2]
    · right; change (v, u) ∈ S; rwa [← h1, ← h2]
  · rw [arcCount_eq_card_filter, edgeCount_eq_card_edgeFinset]
    have hfilt : (Finset.univ.filter fun e : V × V => D.Adj e.1 e.2) = S := by
      ext e
      simp [D]
    rw [hfilt]
    calc
      S.card ≤ (Finset.univ : Finset F.edgeFinset).card := Finset.card_image_le
      _ = F.edgeFinset.card := by simp

/-- Every strongly connected digraph on `n ≥ 2` vertices has at least `n` arcs (`main.tex:278`). -/
theorem card_le_arcCount_of_isStronglyConnected {G : Digraph V}
    (hcard : 2 ≤ Fintype.card V) (hG : IsStronglyConnected G) :
    Fintype.card V ≤ arcCount G := by
  classical
  have hout : ∀ u : V, ∃ w : V, G.Adj u w := by
    intro u
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v, hvu⟩ := exists_ne u
    have hreach := hG u v
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hvu rfl).elim
    | @head a b hab _ _ => exact ⟨b, hab⟩
  let outArc : V → V × V := fun u => (u, (hout u).choose)
  have hinj : Function.Injective outArc := fun u₁ u₂ h => congrArg Prod.fst h
  have hsub : Finset.univ.image outArc ⊆ Finset.univ.filter fun e : V × V => G.Adj e.1 e.2 := by
    intro e he
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hout u).choose_spec
  rw [arcCount_eq_card_filter]
  calc
    Fintype.card V = (Finset.univ.image outArc).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ (Finset.univ.filter fun e : V × V => G.Adj e.1 e.2).card := Finset.card_le_card hsub

/-- Size of an optimal solution to the minimum strongly connected spanning subgraph problem
(MSCSS) on `G`. -/
noncomputable def optSCSS (G : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsStronglyConnected H ∧ arcCount H = k}

/-- Size of an optimal solution to the minimum strongly biconnected spanning directed subgraph
problem (Min-SBSS) on `G`. -/
noncomputable def optSBSS (G : Digraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧ arcCount H = k}

/-- Size of an optimal solution to the minimum biconnected spanning undirected subgraph problem
on `U`. -/
noncomputable def optBiconnected (U : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ U ∧ IsBiconnected H ∧ edgeCount H = k}

/-- Size of an optimal solution to the minimum 2-vertex-connected spanning undirected subgraph
problem on `U`. -/
noncomputable def optTwoVertexConnected (U : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ H : SimpleGraph V, H ≤ U ∧ H.IsVertexConnected 2 ∧ edgeCount H = k}

/-- Lower-bound characterization of `optSCSS`: every strongly connected spanning subgraph has at
least `optSCSS G` arcs. -/
theorem optSCSS_le {G H : Digraph V} (hle : H ≤ G) (hH : IsStronglyConnected H) :
    optSCSS G ≤ arcCount H :=
  Nat.sInf_le ⟨H, hle, hH, rfl⟩

/-- Existence of an optimal strongly connected spanning subgraph achieving `optSCSS G`. -/
theorem exists_optSCSS {G : Digraph V} (hG : IsStronglyConnected G) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyConnected H ∧ arcCount H = optSCSS G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsStronglyConnected H ∧ arcCount H = k})
    ⟨arcCount G, G, le_rfl, hG, rfl⟩

/-- Lower-bound characterization of `optSBSS`: every strongly biconnected spanning subgraph has at
least `optSBSS G` arcs. -/
theorem optSBSS_le {G H : Digraph V} (hle : H ≤ G) (hH : IsStronglyBiconnected H) :
    optSBSS G ≤ arcCount H :=
  Nat.sInf_le ⟨H, hle, hH, rfl⟩

/-- Existence of an optimal strongly biconnected spanning subgraph achieving `optSBSS G`. -/
theorem exists_optSBSS {G : Digraph V} (hG : IsStronglyBiconnected G) :
    ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧ arcCount H = optSBSS G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : Digraph V, H ≤ G ∧ IsStronglyBiconnected H ∧ arcCount H = k})
    ⟨arcCount G, G, le_rfl, hG, rfl⟩

/-- Lower-bound characterization of `optBiconnected`. -/
theorem optBiconnected_le {U H : SimpleGraph V} (hle : H ≤ U) (hH : IsBiconnected H) :
    optBiconnected U ≤ edgeCount H :=
  Nat.sInf_le ⟨H, hle, hH, rfl⟩

/-- Existence of an optimal biconnected spanning undirected subgraph achieving
`optBiconnected U`. -/
theorem exists_optBiconnected {U : SimpleGraph V} (hU : IsBiconnected U) :
    ∃ H : SimpleGraph V, H ≤ U ∧ IsBiconnected H ∧ edgeCount H = optBiconnected U :=
  Nat.sInf_mem (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ U ∧ IsBiconnected H ∧ edgeCount H = k})
    ⟨edgeCount U, U, le_rfl, hU, rfl⟩

/-- Lower-bound characterization of `optTwoVertexConnected`. -/
theorem optTwoVertexConnected_le {U H : SimpleGraph V} (hle : H ≤ U)
    (hH : H.IsVertexConnected 2) : optTwoVertexConnected U ≤ edgeCount H :=
  Nat.sInf_le ⟨H, hle, hH, rfl⟩

/-- Existence of an optimal 2-vertex-connected spanning undirected subgraph. -/
theorem exists_optTwoVertexConnected {U : SimpleGraph V} (hU : U.IsVertexConnected 2) :
    ∃ H : SimpleGraph V, H ≤ U ∧ H.IsVertexConnected 2 ∧
      edgeCount H = optTwoVertexConnected U :=
  Nat.sInf_mem
    (s := {k : ℕ | ∃ H : SimpleGraph V, H ≤ U ∧ H.IsVertexConnected 2 ∧ edgeCount H = k})
    ⟨edgeCount U, U, le_rfl, hU, rfl⟩

/-- When `3 ≤ Fintype.card V`, `optTwoVertexConnected U` coincides with `optBiconnected U`. -/
theorem optTwoVertexConnected_eq_optBiconnected {U : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    optTwoVertexConnected U = optBiconnected U := by
  have h3 : (3 : ENat) ≤ ENat.card V := by
    rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  unfold optTwoVertexConnected optBiconnected
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, isVertexConnected_two_iff_isBiconnected, h3, true_and]

/-- **Lemma 2.1 (`\label{def:sizeofsbss}`, `main.tex:217-222`)**: For any strongly biconnected
directed graph `G`, the size of an optimal strongly connected spanning subgraph is at most the size
of an optimal strongly biconnected spanning subgraph. -/
theorem optSCSS_le_optSBSS {G : Digraph V} (hG : IsStronglyBiconnected G) :
    optSCSS G ≤ optSBSS G := by
  obtain ⟨H, hle, hH, hcard⟩ := exists_optSBSS hG
  rw [← hcard]
  exact optSCSS_le hle hH.isStronglyConnected

/-- **Lemma 2.6 (`\label{def:sizeofsbssbsubgraph}`, `main.tex:283-288`)** (biconnected form): For
any strongly biconnected directed graph `G`, the size of an optimal biconnected spanning undirected
subgraph of `underlyingGraph G` is at most `optSBSS G`. -/
theorem optBiconnected_underlyingGraph_le_optSBSS {G : Digraph V} (hG : IsStronglyBiconnected G) :
    optBiconnected (underlyingGraph G) ≤ optSBSS G := by
  obtain ⟨H, hle, hH, hcard⟩ := exists_optSBSS hG
  rw [← hcard]
  exact (optBiconnected_le (underlyingGraph_mono hle) hH.isBiconnected_underlyingGraph).trans
    (edgeCount_underlyingGraph_le_arcCount H)

/-- **Lemma 2.6 (`\label{def:sizeofsbssbsubgraph}`, `main.tex:283-288`)** (2-vertex-connected form,
`3 ≤ Fintype.card V`): For any strongly biconnected directed graph `G` on at least `3` vertices,
the size of an optimal 2-vertex-connected spanning undirected subgraph of `underlyingGraph G` is at
most `optSBSS G`. -/
theorem optTwoVertexConnected_underlyingGraph_le_optSBSS {G : Digraph V}
    (hcard : 3 ≤ Fintype.card V) (hG : IsStronglyBiconnected G) :
    optTwoVertexConnected (underlyingGraph G) ≤ optSBSS G := by
  rw [optTwoVertexConnected_eq_optBiconnected hcard]
  exact optBiconnected_underlyingGraph_le_optSBSS hG

/-- Every strongly biconnected spanning subgraph of a digraph on `n ≥ 2` vertices has at
least `n` arcs, hence `n ≤ optSBSS G` (`main.tex:278`). -/
theorem card_le_optSBSS {G : Digraph V} (hcard : 2 ≤ Fintype.card V)
    (hG : IsStronglyBiconnected G) : Fintype.card V ≤ optSBSS G := by
  obtain ⟨H, _, hH, hcount⟩ := exists_optSBSS hG
  rw [← hcount]
  exact card_le_arcCount_of_isStronglyConnected hcard hH.isStronglyConnected

/-- Every strongly connected spanning subgraph of a digraph on `n ≥ 2` vertices has at
least `n` arcs, hence `n ≤ optSCSS G`. -/
theorem card_le_optSCSS {G : Digraph V} (hcard : 2 ≤ Fintype.card V)
    (hG : IsStronglyConnected G) : Fintype.card V ≤ optSCSS G := by
  obtain ⟨H, _, hH, hcount⟩ := exists_optSCSS hG
  rw [← hcount]
  exact card_le_arcCount_of_isStronglyConnected hcard hH

end CountsAndOptima

/-! ### 3. Strongly Biconnected Components and Block-Count Potential -/

section BlocksAndSBCC

variable {V : Type*}

/-- Helper: inductive directed walk representation. -/
private inductive DirWalk (G : Digraph V) : V → V → Type _
  | nil (u : V) : DirWalk G u u
  | cons {u v w : V} (h : G.Adj u v) (p : DirWalk G v w) : DirWalk G u w

private def DirWalk.length {G : Digraph V} : {u v : V} → DirWalk G u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

private def DirWalk.append {G : Digraph V} :
    {u v w : V} → DirWalk G u v → DirWalk G v w → DirWalk G u w
  | _, _, _, .nil _, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

private theorem exists_dirWalk_of_reflTransGen {G : Digraph V} {u v : V}
    (h : Relation.ReflTransGen G.Adj u v) : Nonempty (DirWalk G u v) := by
  induction h with
  | refl => exact ⟨.nil u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.append (.cons hbc (.nil c))⟩

/-- Vertices visited along a `DirWalk`. -/
private def DirWalk.toSupport {G : Digraph V} : {u v : V} → DirWalk G u v → List V
  | u, _, .nil _ => [u]
  | u, _, .cons _ p => u :: p.toSupport

private def DirWalk.toUndirWalk [DecidableEq V] {G : Digraph V} :
    {u v : V} → DirWalk G u v → (underlyingGraph G).Walk u v
  | _, _, .nil _ => .nil
  | u, _, .cons (v := v) h p =>
    if heq : u = v then heq ▸ p.toUndirWalk
    else .cons (underlyingGraph_adj.mpr ⟨heq, Or.inl h⟩) p.toUndirWalk

private theorem DirWalk.mem_toSupport_of_mem_toUndirWalk [DecidableEq V] {G : Digraph V}
    {u v : V} (p : DirWalk G u v) {x : V} (hx : x ∈ p.toUndirWalk.support) :
    x ∈ p.toSupport := by
  induction p with
  | nil _ => simpa [DirWalk.toUndirWalk, DirWalk.toSupport] using hx
  | @cons a b c h q ih =>
    unfold DirWalk.toUndirWalk at hx
    split_ifs at hx with heq
    · subst heq
      exact List.mem_cons_of_mem _ (ih hx)
    · simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hx)

/-- Split a directed walk leaving a set `B` at the first vertex where it re-enters `B`. -/
private theorem DirWalk.split_excursion {G : Digraph V} {B : Set V} :
    ∀ {u v : V} (p : DirWalk G u v), u ∉ B → v ∈ B →
      ∃ (w : V) (_ : w ∈ B) (q : DirWalk G u w) (r : DirWalk G w v),
        q.length + r.length = p.length ∧
        (∀ x ∈ q.toSupport, x ∈ B → x = w)
  | _, _, .nil _, hu, hv => (hu hv).elim
  | u, v, .cons (v := next) h p, hu, hv => by
    by_cases hnext : next ∈ B
    · refine ⟨next, hnext, .cons h (.nil next), p, by simp [DirWalk.length]; omega, ?_⟩
      intro x hx hxB
      simp only [DirWalk.toSupport, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (hu hxB).elim
      · rfl
    · obtain ⟨w, hw, q, r, hlen, hq⟩ := p.split_excursion hnext hv
      refine ⟨w, hw, .cons h q, r, by simp [DirWalk.length]; omega, ?_⟩
      intro x hx hxB
      simp only [DirWalk.toSupport, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact (hu hxB).elim
      · exact hq x hx hxB

/-- Every block of the underlying undirected graph of a strongly connected digraph induces a
strongly connected directed subgraph. -/
theorem IsStronglyConnected.isStronglyConnected_induce_of_isBlock {G : Digraph V}
    (hG : IsStronglyConnected G) {B : Set V} (hB : (underlyingGraph G).IsBlock B) :
    IsStronglyConnected (G.induce B) := by
  classical
  intro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p₀⟩ := exists_dirWalk_of_reflTransGen (hG x y)
  suffices ∀ n : ℕ, ∀ {a b : V} (ha : a ∈ B) (hb : b ∈ B) (p : DirWalk G a b),
      p.length ≤ n → Relation.ReflTransGen (G.induce B).Adj ⟨a, ha⟩ ⟨b, hb⟩ from
    this p₀.length hx hy p₀ le_rfl
  intro n
  induction n with
  | zero =>
    intro a b ha hb p hlen
    cases p with
    | nil _ => exact Relation.ReflTransGen.refl
    | cons _ _ => simp [DirWalk.length] at hlen
  | succ n ih =>
    intro a b ha hb p hlen
    cases p with
    | nil _ => exact Relation.ReflTransGen.refl
    | @cons _ c _ hac p' =>
      simp only [DirWalk.length] at hlen
      by_cases hc : c ∈ B
      · exact Relation.ReflTransGen.head (Digraph.induce_adj.mpr hac)
          (ih hc hb p' (by omega))
      · obtain ⟨w, hw, q, r, hqr, hqB⟩ := p'.split_excursion hc hb
        have hne_ac : a ≠ c := fun heq => hc (heq ▸ ha)
        have hadj_ac : (underlyingGraph G).Adj a c :=
          underlyingGraph_adj.mpr ⟨hne_ac, Or.inl hac⟩
        obtain ⟨C, ⟨hC, hacC⟩, _⟩ := hadj_ac.existsUnique_isBlock_superset_pair
        have haC : a ∈ C := hacC (by simp)
        have hcC : c ∈ C := hacC (by simp)
        have hBC : B ≠ C := fun hEq => hc (hEq ▸ hcC)
        have ha_mem := SimpleGraph.IsBlock.mem_support_of_ne hB hC hBC ha haC hw hcC
          q.toUndirWalk.reverse
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at ha_mem
        have haw : a = w := hqB a (q.mem_toSupport_of_mem_toUndirWalk ha_mem) ha
        subst haw
        exact ih ha hb r (by omega)

/-- The underlying graph of an induced digraph equals the induced subgraph of the underlying
graph. -/
theorem underlyingGraph_induce (G : Digraph V) (S : Set V) :
    underlyingGraph (G.induce S) = (underlyingGraph G).induce S := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp [underlyingGraph_adj, Digraph.induce_adj]

/-- In a strongly connected digraph `G`, the strongly biconnected components of `G` are precisely
the blocks of its underlying undirected graph `underlyingGraph G`. -/
theorem isStronglyBiconnectedComponent_iff_isBlock_of_isStronglyConnected {G : Digraph V}
    (hG : IsStronglyConnected G) {B : Set V} :
    IsStronglyBiconnectedComponent G B ↔ (underlyingGraph G).IsBlock B := by
  constructor
  · rintro ⟨hSB, hmax⟩
    have hU : ((underlyingGraph G).induce B).Connected ∧
        ∀ v, ¬((underlyingGraph G).induce B).IsCutVertex v := by
      rw [← underlyingGraph_induce]
      exact hSB.2
    obtain ⟨C, hC, hBC⟩ := SimpleGraph.exists_isBlock_superset hU.1 hU.2
    have hCSB : IsStronglyBiconnected (G.induce C) := by
      refine ⟨hG.isStronglyConnected_induce_of_isBlock hC, ?_⟩
      rw [underlyingGraph_induce]
      exact ⟨hC.connected, hC.not_isCutVertex⟩
    have hCB : C ⊆ B := hmax hCSB hBC
    exact Set.Subset.antisymm hBC hCB ▸ hC
  · intro hB
    refine ⟨⟨hG.isStronglyConnected_induce_of_isBlock hB, ?_⟩, ?_⟩
    · rw [underlyingGraph_induce]
      exact ⟨hB.connected, hB.not_isCutVertex⟩
    · intro C hCSB hBC
      have hU : ((underlyingGraph G).induce C).Connected ∧
          ∀ v, ¬((underlyingGraph G).induce C).IsCutVertex v := by
        rw [← underlyingGraph_induce]
        exact hCSB.2
      exact (hB.eq_of_subset hU.1 hU.2 hBC).symm.subset

/-- The number of blocks (biconnected components) of a finite simple graph `U`. -/
noncomputable def blockCount [Fintype V] (U : SimpleGraph V) : ℕ := by
  classical exact Fintype.card U.BlockVertex

/-- A connected simple graph on a nonempty vertex set is biconnected iff it has at most one
block. -/
theorem isBiconnected_iff_blockCount_le_one [Fintype V] {U : SimpleGraph V}
    (hU : U.Connected) : IsBiconnected U ↔ blockCount U ≤ 1 := by
  classical
  have : Nonempty V := hU.nonempty
  have hcard : blockCount U = Fintype.card U.BlockVertex := by
    unfold blockCount; convert rfl
  rw [hcard, Fintype.card_le_one_iff]
  constructor
  · intro hB B₁ B₂
    ext1
    have huniv : U.IsBlock Set.univ := by
      rw [SimpleGraph.isBlock_iff]
      let e : U.induce Set.univ ≃g U :=
        { toFun := Subtype.val
          invFun := fun x => ⟨x, trivial⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨e.connected_iff.mpr hB.1, fun v hv => hB.2 (e v) (hv.map e),
        fun C _ _ hsub => (Set.eq_univ_of_univ_subset hsub).symm⟩
    have h1 : B₁.1 = Set.univ := by
      obtain ⟨x, hx⟩ := B₁.2.nonempty
      have hne : ¬U.IsCutVertex x := hB.2 x
      rw [SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem] at hne
      exact hne.unique ⟨B₁.2, hx⟩ ⟨huniv, trivial⟩
    have h2 : B₂.1 = Set.univ := by
      obtain ⟨x, hx⟩ := B₂.2.nonempty
      have hne : ¬U.IsCutVertex x := hB.2 x
      rw [SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem] at hne
      exact hne.unique ⟨B₂.2, hx⟩ ⟨huniv, trivial⟩
    exact h1.trans h2.symm
  · intro hsub
    refine ⟨hU, fun v hv => ?_⟩
    obtain ⟨B, C, hB, hC, hBC, -, -⟩ := hv.exists_isBlock_ne
    have heq := hsub ⟨B, hB⟩ ⟨C, hC⟩
    exact hBC (congrArg Subtype.val heq)

/-- Every block of a connected simple graph on `n ≥ 2` vertices has at least `2` vertices. -/
theorem two_le_ncard_of_isBlock [Fintype V] {U : SimpleGraph V} (hU : U.Connected)
    (hcard : 2 ≤ Fintype.card V) {B : Set V} (hB : U.IsBlock B) : 2 ≤ B.ncard := by
  classical
  obtain ⟨u, hu⟩ := hB.nonempty
  have hnotiso : ¬U.IsIsolated u := by
    intro hiso
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hwu⟩ := exists_ne u
    have hreach := hU u w
    obtain ⟨p⟩ := hreach
    cases p with
    | nil => exact hwu rfl
    | @cons _ z _ huz _ => exact hiso z huz
  have hne_sing : B ≠ {u} := by
    intro heq
    rw [heq, SimpleGraph.isBlock_singleton_iff_isIsolated] at hB
    exact hnotiso hB
  have hsub : {u} ⊂ B :=
    Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hu, hne_sing.symm⟩
  obtain ⟨v, hvB, hvu⟩ := Set.exists_of_ssubset hsub
  have hne : u ≠ v := fun h => hvu (Set.mem_singleton_iff.mpr h.symm)
  have h2 : ({u, v} : Set V).ncard ≤ B.ncard :=
    Set.ncard_le_ncard (Set.pair_subset hu hvB) (Set.toFinite B)
  rwa [Set.ncard_pair hne] at h2

/-- A connected finite simple graph on `n ≥ 2` vertices has at least `1` and at most `n - 1`
blocks (`main.tex:263`, `main.tex:278`). -/
theorem blockCount_le_card_sub_one [Fintype V] {U : SimpleGraph V}
    (hU : U.Connected) (hcard : 2 ≤ Fintype.card V) :
    1 ≤ blockCount U ∧ blockCount U ≤ Fintype.card V - 1 := by
  classical
  have : Nonempty V := hU.nonempty
  have hcard_eq : blockCount U = Fintype.card U.BlockVertex := by
    unfold blockCount; convert rfl
  rw [hcard_eq]
  constructor
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨B, hB, _⟩ := U.exists_isBlock_mem v
    exact Fintype.card_pos_iff.mpr ⟨⟨B, hB⟩⟩
  · have htree : U.blockCutGraph.IsTree := U.blockCutGraph_isTree_iff.mpr hU
    have hedge_tree : U.blockCutGraph.edgeFinset.card + 1 =
        Fintype.card U.BlockCutVertex := htree.card_edgeFinset
    have hcard_sum : Fintype.card U.BlockCutVertex =
        Fintype.card U.BlockVertex + Fintype.card U.CutVertex := Fintype.card_sum
    have hbip_edges : ∑ c : U.CutVertex, U.blockCutGraph.degree (.inr c) =
        U.blockCutGraph.edgeFinset.card := by
      have hcard_edges :
          (Finset.univ.filter fun p : U.CutVertex × U.BlockVertex =>
            U.blockCutGraph.Adj (.inr p.1) (.inl p.2)).card =
          U.blockCutGraph.edgeFinset.card := by
        refine Finset.card_bij (fun p _ => s(Sum.inr p.1, Sum.inl p.2)) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact SimpleGraph.mem_edgeFinset.mpr hp
        · intro p₁ _ p₂ _ heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext (Sum.inr.inj h1) (Sum.inl.inj h2)
          · exact nomatch h1
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with
          | _ x y =>
            have hadj : U.blockCutGraph.Adj x y := he
            cases x with
            | inl B =>
              cases y with
              | inl B' => exact (U.not_blockCutGraph_adj_block_block B B' hadj).elim
              | inr c =>
                refine ⟨(c, B), ?_, Sym2.eq_swap⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hadj.symm
            | inr c =>
              cases y with
              | inl B =>
                refine ⟨(c, B), ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hadj
              | inr c' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c' hadj).elim
      rw [← hcard_edges]
      have hdeg_eq : ∀ c : U.CutVertex, U.blockCutGraph.degree (.inr c) =
          (Finset.univ.filter fun B : U.BlockVertex =>
            U.blockCutGraph.Adj (.inr c) (.inl B)).card := by
        intro c
        rw [SimpleGraph.degree]
        refine Finset.card_bij (fun x hx => by
          have hadj : U.blockCutGraph.Adj (.inr c) x :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hx
          match x with
          | .inl B => exact B
          | .inr c' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c' hadj).elim) ?_ ?_ ?_
        · intro x hx
          have hadj : U.blockCutGraph.Adj (.inr c) x :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hx
          cases x with
          | inl B =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hadj
          | inr c' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c' hadj).elim
        · intro x₁ hx₁ x₂ hx₂ heq
          have h1 : U.blockCutGraph.Adj (.inr c) x₁ :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hx₁
          have h2 : U.blockCutGraph.Adj (.inr c) x₂ :=
            (SimpleGraph.mem_neighborFinset _ _ _).mp hx₂
          cases x₁ with
          | inr c' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c' h1).elim
          | inl B₁ =>
            cases x₂ with
            | inr c'' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c'' h2).elim
            | inl B₂ =>
              dsimp at heq
              rw [heq]
        · intro B hB
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
          exact ⟨.inl B, (SimpleGraph.mem_neighborFinset _ _ _).mpr hB, rfl⟩
      simp_rw [hdeg_eq, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    let pairs := Finset.univ.filter fun p : U.BlockVertex × V => p.2 ∈ (p.1 : Set V)
    have hleft : 2 * Fintype.card U.BlockVertex ≤ pairs.card := by
      have hsum : pairs.card =
          ∑ B : U.BlockVertex, (Finset.univ.filter fun v : V => v ∈ (B : Set V)).card := by
        simp_rw [pairs, Finset.card_filter]
        exact Fintype.sum_prod_type _
      rw [hsum]
      calc
        2 * Fintype.card U.BlockVertex = ∑ _B : U.BlockVertex, 2 := by simp [mul_comm]
        _ ≤ ∑ B : U.BlockVertex, (Finset.univ.filter fun v : V => v ∈ (B : Set V)).card := by
          refine Finset.sum_le_sum fun B _ => ?_
          have h2 := two_le_ncard_of_isBlock hU hcard B.2
          have hnc : (B : Set V).ncard =
              (Finset.univ.filter fun v : V => v ∈ (B : Set V)).card := by
            rw [Set.ncard_eq_toFinset_card']
            congr 1
            ext v
            simp
          omega
    have hright : pairs.card =
        (Fintype.card V - Fintype.card U.CutVertex) + U.blockCutGraph.edgeFinset.card := by
      have hsum : pairs.card =
          ∑ v : V, (Finset.univ.filter fun B : U.BlockVertex => v ∈ (B : Set V)).card := by
        simp_rw [pairs, Finset.card_filter]
        exact Fintype.sum_prod_type_right _
      rw [hsum]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun v : V => U.IsCutVertex v)
        (f := fun v : V => (Finset.univ.filter fun B : U.BlockVertex => v ∈ (B : Set V)).card)).symm
      rw [hsplit, add_comm]
      congr 1
      · have h1 : ∀ v ∈ Finset.univ.filter (fun v : V => ¬U.IsCutVertex v),
            (Finset.univ.filter fun B : U.BlockVertex => v ∈ (B : Set V)).card = 1 := by
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [SimpleGraph.not_isCutVertex_iff_existsUnique_isBlock_mem] at hv
          obtain ⟨B₀, ⟨hB₀, hvB₀⟩, huniq⟩ := hv
          rw [Finset.card_eq_one]
          refine ⟨⟨B₀, hB₀⟩, ?_⟩
          ext B
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hvB => Subtype.ext (huniq B.1 ⟨B.2, hvB⟩), fun hEq => hEq ▸ hvB₀⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        have hcut_card : (Finset.univ.filter fun v : V => U.IsCutVertex v).card =
            Fintype.card U.CutVertex := (Fintype.card_subtype _).symm
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (p := fun v : V => U.IsCutVertex v)
        rw [Finset.card_univ, hcut_card] at htot
        omega
      · rw [← hbip_edges]
        refine (Finset.sum_bij (fun (c : U.CutVertex) _ => (c : V)) ?_ ?_ ?_ ?_).symm
        · intro c _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩
        · intro c₁ _ c₂ _ h
          exact Subtype.ext h
        · intro v hv
          exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
        · intro c _
          rw [SimpleGraph.degree]
          refine (Finset.card_bij (fun B _ => (.inl B : U.BlockCutVertex)) ?_ ?_ ?_).symm
          · intro B hB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ((U.blockCutGraph_adj_cutVertex_block c B).mpr hB)
          · intro B₁ _ B₂ _ h
            exact Sum.inl.inj h
          · intro x hx
            have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hx
            cases x with
            | inl B =>
              exact ⟨B, by simp [(U.blockCutGraph_adj_cutVertex_block c B).mp hadj], rfl⟩
            | inr c' => exact (U.not_blockCutGraph_adj_cutVertex_cutVertex c c' hadj).elim
    have hcut_le : Fintype.card U.CutVertex ≤ Fintype.card V := Fintype.card_subtype_le _
    omega

/-- Adding an edge `{u, w}` between two vertices not sharing any block of a connected finite simple
graph `U` strictly decreases `blockCount U`. -/
theorem blockCount_addEdge_lt [Fintype V] {U : SimpleGraph V}
    (hU : U.Connected) {u w : V}
    (hnot : ∀ B : Set V, U.IsBlock B → ¬(u ∈ B ∧ w ∈ B)) :
    blockCount (U ⊔ SimpleGraph.fromEdgeSet {s(u, w)}) < blockCount U := by
  classical
  set U' : SimpleGraph V := U ⊔ SimpleGraph.fromEdgeSet {s(u, w)}
  have hle : U ≤ U' := le_sup_left
  have hne_uw : u ≠ w := by
    intro heq
    subst heq
    obtain ⟨B, hB, huB⟩ := U.exists_isBlock_mem u
    exact hnot B hB ⟨huB, huB⟩
  have hnadj_uw : ¬U.Adj u w := by
    intro hadj
    obtain ⟨B, ⟨hB, hsub⟩, _⟩ := hadj.existsUnique_isBlock_superset_pair
    exact hnot B hB ⟨hsub (by simp), hsub (by simp)⟩
  have hadj'_uw : U'.Adj u w :=
    Or.inr ⟨Set.mem_singleton _, hne_uw⟩
  have hmap_ex : ∀ B : U.BlockVertex, ∃ B' : U'.BlockVertex, (B : Set V) ⊆ (B' : Set V) := by
    intro B
    have hBi : IsBiconnected (U.induce (B : Set V)) := ⟨B.2.connected, B.2.not_isCutVertex⟩
    have hBi' : IsBiconnected (U'.induce (B : Set V)) :=
      hBi.mono fun _ _ h => hle h
    obtain ⟨C, hC, hBC⟩ := SimpleGraph.exists_isBlock_superset hBi'.1 hBi'.2
    exact ⟨⟨C, hC⟩, hBC⟩
  let f : U.BlockVertex → U'.BlockVertex := fun B => (hmap_ex B).choose
  have hf_sub : ∀ B : U.BlockVertex, (B : Set V) ⊆ (f B : Set V) := fun B =>
    (hmap_ex B).choose_spec
  obtain ⟨p, hp⟩ := (hU u w).exists_isPath
  let p' : U'.Walk u w := p.mapLe hle
  have hp'_path : p'.IsPath := hp.mapLe hle
  let cyc : U'.Walk w w := SimpleGraph.Walk.cons hadj'_uw.symm p'
  have hcyc : cyc.IsCycle := by
    refine ⟨⟨⟨?_⟩, by simp [cyc]⟩, ?_⟩
    · simp only [cyc, SimpleGraph.Walk.edges_cons, List.nodup_cons]
      refine ⟨?_, hp'_path.isTrail.edges_nodup⟩
      intro hmem
      have hmem_p : s(w, u) ∈ p.edges := by
        simpa [p', SimpleGraph.Walk.mapLe] using hmem
      exact hnadj_uw (p.adj_of_mem_edges hmem_p).symm
    · simp only [cyc, SimpleGraph.Walk.support_cons, List.tail_cons]
      exact hp'_path.support_nodup
  have hcyc_2conn : cyc.toSubgraph.coe.IsVertexConnected 2 := hcyc.isVertexConnected_two_toSubgraph
  have hcyc_biconn : IsBiconnected (U'.induce cyc.toSubgraph.verts) := by
    have hsub_le : cyc.toSubgraph.coe ≤ U'.induce cyc.toSubgraph.verts :=
      fun _ _ h => cyc.toSubgraph.adj_sub h
    exact (isVertexConnected_two_iff_isBiconnected.mp hcyc_2conn).2.mono hsub_le
  obtain ⟨B_cyc, hB_cyc, hcyc_sub⟩ :=
    SimpleGraph.exists_isBlock_superset hcyc_biconn.1 hcyc_biconn.2
  have hsupp_sub : ∀ x ∈ p.support, x ∈ B_cyc := by
    intro x hx
    apply hcyc_sub
    rw [SimpleGraph.Walk.mem_verts_toSubgraph]
    simp only [cyc, SimpleGraph.Walk.support_cons, List.mem_cons]
    right
    simpa [p', support_mapLe_eq] using hx
  have hsurj : Function.Surjective f := by
    intro B'
    have hcard_ge2 : 2 ≤ Fintype.card V := by
      have : Nontrivial V := ⟨⟨u, w, hne_uw⟩⟩
      exact Fintype.one_lt_card_iff_nontrivial.mpr this
    have h2 : 2 ≤ (B' : Set V).ncard := two_le_ncard_of_isBlock (hU.mono hle) hcard_ge2 B'.2
    have hne_pair : ∃ a ∈ (B' : Set V), ∃ b ∈ (B' : Set V), U'.Adj a b := by
      obtain ⟨a, ha⟩ := B'.2.nonempty
      have hne_sing : (B' : Set V) ≠ {a} := by
        intro heq
        rw [heq, Set.ncard_singleton] at h2
        omega
      obtain ⟨b, hb, hba⟩ := Set.exists_of_ssubset
        (Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr ha, hne_sing.symm⟩)
      have hne_ab : a ≠ b := fun h => hba (Set.mem_singleton_iff.mpr h.symm)
      obtain ⟨c, hc, hac⟩ := B'.2.exists_adj_of_mem_of_ne ha hb hne_ab
      exact ⟨a, ha, c, hc, hac⟩
    obtain ⟨a, ha, b, hb, hab'⟩ := hne_pair
    have hex_U_edge : ∃ x ∈ (B' : Set V), ∃ y ∈ (B' : Set V), U.Adj x y := by
      rcases hab' with hab | hnew
      · exact ⟨a, ha, b, hb, hab⟩
      · have hsym : s(a, b) = s(u, w) := hnew.1
        have hu_mem : u ∈ (B' : Set V) := by
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hw_mem : w ∈ (B' : Set V) := by
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hB'_eq : (B' : Set V) = B_cyc :=
          B'.2.eq_of_adj_mem hB_cyc hadj'_uw hu_mem hw_mem
            (hsupp_sub u p.start_mem_support) (hsupp_sub w p.end_mem_support)
        cases p with
        | nil => exact (hne_uw rfl).elim
        | @cons _ z _ huz _ =>
          refine ⟨u, hu_mem, z, ?_, huz⟩
          rw [hB'_eq]
          exact hsupp_sub z (by simp)
    obtain ⟨x, hx, y, hy, hxy⟩ := hex_U_edge
    obtain ⟨B, ⟨hB, hxyB⟩, _⟩ := hxy.existsUnique_isBlock_superset_pair
    refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
    exact (f ⟨B, hB⟩).2.eq_of_adj_mem B'.2 (hle hxy)
      (hf_sub ⟨B, hB⟩ (hxyB (by simp))) (hf_sub ⟨B, hB⟩ (hxyB (by simp))) hx hy
  have hnot_inj : ¬Function.Injective f := by
    intro hinj
    have hedge_block : ∀ (x y : V) (hxy : U.Adj x y),
        x ∈ B_cyc → y ∈ B_cyc →
        ∃ B : U.BlockVertex, x ∈ (B : Set V) ∧ y ∈ (B : Set V) ∧ (f B : Set V) = B_cyc := by
      intro x y hxy hx hy
      obtain ⟨B, ⟨hB, hsub⟩, _⟩ := hxy.existsUnique_isBlock_superset_pair
      refine ⟨⟨B, hB⟩, hsub (by simp), hsub (by simp), ?_⟩
      exact (f ⟨B, hB⟩).2.eq_of_adj_mem hB_cyc (hle hxy)
        (hf_sub ⟨B, hB⟩ (hsub (by simp))) (hf_sub ⟨B, hB⟩ (hsub (by simp))) hx hy
    have hall_same : ∀ {a b : V} (q : U.Walk a b),
        (∀ x ∈ q.support, x ∈ B_cyc) →
        ∀ B₀ : U.BlockVertex, (f B₀ : Set V) = B_cyc → a ∈ (B₀ : Set V) → b ∈ (B₀ : Set V) := by
      intro a b q
      induction q with
      | nil => intro _ _ _ ha; exact ha
      | @cons a c b hac q ih =>
        intro hq B₀ hfB₀ haB₀
        obtain ⟨B₁, ha₁, hc₁, hfB₁⟩ :=
          hedge_block a c hac (hq a (by simp)) (hq c (by simp))
        have hEq : B₁ = B₀ := hinj (Subtype.ext (hfB₁.trans hfB₀.symm))
        rw [hEq] at hc₁
        exact ih (fun x hx => hq x (List.mem_cons_of_mem _ hx)) B₀ hfB₀ hc₁
    cases p with
    | nil => exact (hne_uw rfl).elim
    | @cons _ z _ huz q =>
      obtain ⟨B₀, hu₀, hz₀, hfB₀⟩ :=
        hedge_block u z huz (hsupp_sub u (by simp)) (hsupp_sub z (by simp))
      have hw₀ : w ∈ (B₀ : Set V) :=
        hall_same q (fun x hx => hsupp_sub x (List.mem_cons_of_mem _ hx)) B₀ hfB₀ hz₀
      exact hnot B₀.1 B₀.2 ⟨hu₀, hw₀⟩
  have hc1 : blockCount U' = Fintype.card U'.BlockVertex := by unfold blockCount; convert rfl
  have hc2 : blockCount U = Fintype.card U.BlockVertex := by unfold blockCount; convert rfl
  rw [hc1, hc2]
  exact Fintype.card_lt_of_surjective_not_injective f hsurj hnot_inj

end BlocksAndSBCC

end Papers.arxiv_2207_04321
