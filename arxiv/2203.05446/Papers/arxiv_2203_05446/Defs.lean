module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro O. Pinheiro, Alexsandro Oliveira
   Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias, "Algorithms for the Maximum
   Eulerian Cycle Decomposition Problem", arXiv:2203.05446, https://arxiv.org/abs/2203.05446.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Maximum Eulerian Cycle Decomposition: Core Definitions and Structural Lemmas

This module formalizes Section 2 of Pinheiro, Alexandrino, Oliveira,
de Souza, and Dias, *Algorithms for the Maximum Eulerian Cycle Decomposition Problem*
(`arXiv:2203.05446`, `main.tex:284-414`), built on canonical `Mathlib` `SimpleGraph` and `TauCeti`
graph-acyclicity carriers.

## Main definitions

- `HasEulerianCircuit`: existence of a closed Eulerian trail covering all edges of `G`
  (`main.tex:293`).
- `IsCycleEdgeSet`, `CycleOf`: edge sets of simple cycles in `G` (`main.tex:291, 418`).
- `IsCyclePacking`, `IsCycleDecomposition`: pairwise edge-disjoint collections of cycles and
  full edge-partitions into cycles (`main.tex:295`).
- `maxECD`: maximum cardinality of a cycle decomposition of `G` (`main.tex:297`).
- `removeCycle`, `removePacking`: edge-deletion residual graphs used in Section 3 and Section 4.

## Main results

- `CycleOf.eq_of_edges_subset`: simple cycles in a simple graph are minimal with respect to edge
  inclusion (key to branch-and-bound forbidden-cycle pricing in Section 3).
- `even_degree_removeCycle`, `even_degree_removePacking`: removing one cycle or a packing of
  edge-disjoint cycles preserves evenness of all vertex degrees (`main.tex:433, 496, 518`).
- `exists_cycleDecomposition_of_even_degree`, `exists_cycleDecomposition_of_eulerian`: every
  finite even-degree or Eulerian graph admits a cycle decomposition (`main.tex:297`).
- `hasEulerianCircuit_of_connected_even_degree`: every finite connected even-degree graph has an
  Eulerian circuit (`main.tex:293, 544`).
- `exists_cycle_through_of_even_degree_pos`: in a finite even-degree graph, every vertex of
  positive degree lies on at least one cycle (`main.tex:496`).
- `not_isBridge_of_even_degree`: no edge of a finite even-degree graph is a bridge
  (`main.tex:544`).
- `exists_maxCycleDecomposition_of_eulerian`: every finite Eulerian graph attains `maxECD`
  (`main.tex:297`).
-/

public section

namespace Papers.arxiv_2203_05446

open SimpleGraph

section CoreDefs

variable {V : Type*}

/-- A simple graph `G` has an *Eulerian circuit* if there exists a closed trail visiting every
edge of `G` (`main.tex:293`). -/
def HasEulerianCircuit (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (p : G.Walk u u), p.IsTrail ∧ p.edgeSet = G.edgeSet

/-- Characterization of `HasEulerianCircuit` in terms of `Mathlib`'s `Walk.IsEulerian`. -/
theorem hasEulerianCircuit_iff_isEulerian [DecidableEq V] {G : SimpleGraph V} :
    HasEulerianCircuit G ↔ ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
  constructor
  · rintro ⟨u, p, hp, he⟩
    exact ⟨u, p, (Walk.isEulerian_iff_isTrail_and_edgeSet_eq (p := p)).mpr ⟨hp, he⟩⟩
  · rintro ⟨u, p, hp⟩
    exact ⟨u, p, (Walk.isEulerian_iff_isTrail_and_edgeSet_eq (p := p)).mp hp⟩

/-- Every finite graph with an Eulerian circuit has even degree at every vertex. -/
theorem HasEulerianCircuit.even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : HasEulerianCircuit G) (v : V) : Even (G.degree v) := by
  classical
  obtain ⟨u, p, hp⟩ := hasEulerianCircuit_iff_isEulerian.mp hG
  exact (hp.even_degree_iff (w := v)).mpr fun hne ↦ (hne rfl).elim

/-- A finite set of edges `S` is a *cycle edge set* of `G` if it is the edge set of some simple
cycle in `G` (`main.tex:291, 295`). -/
def IsCycleEdgeSet (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = (S : Set (Sym2 V))

/-- Characterization of `IsCycleEdgeSet`. -/
theorem isCycleEdgeSet_iff {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    IsCycleEdgeSet G S ↔ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.edgeSet = (S : Set (Sym2 V)) :=
  by rfl

/-- The type of undirected simple cycles of `G`, represented canonically by their edge sets
(the collection `\mathcal{C}` in `main.tex:418`). -/
@[ext]
structure CycleOf (G : SimpleGraph V) where
  /-- The finite set of edges belonging to the cycle. -/
  edges : Finset (Sym2 V)
  /-- Witness that `edges` is the edge set of a simple cycle in `G`. -/
  isCycle : IsCycleEdgeSet G edges

/-- Construct a `CycleOf G` from a simple cycle walk `c : G.Walk u u`. -/
def CycleOf.ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle) : CycleOf G where
  edges := hc.isTrail.edgesFinset
  isCycle := ⟨u, c, hc, by
    ext e
    simp [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet]⟩

@[simp]
theorem CycleOf.edges_ofWalk {G : SimpleGraph V} {u : V} (c : G.Walk u u) (hc : c.IsCycle) :
    (CycleOf.ofWalk c hc).edges = hc.isTrail.edgesFinset := by
  rfl

/-- Every edge of a cycle belongs to `G.edgeSet`. -/
theorem CycleOf.edges_subset_edgeSet {G : SimpleGraph V} (C : CycleOf G) :
    (C.edges : Set (Sym2 V)) ⊆ G.edgeSet := by
  obtain ⟨u, c, _, hc⟩ := C.isCycle
  rw [← hc]
  exact c.edges_subset_edgeSet

/-- Every edge of a cycle belongs to `G.edgeFinset`. -/
theorem CycleOf.edges_subset_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : CycleOf G) : C.edges ⊆ G.edgeFinset := fun _ he ↦
  mem_edgeFinset.mpr (C.edges_subset_edgeSet he)

/-- Every simple cycle in a simple graph has at least `3` edges. -/
theorem CycleOf.three_le_card_edges {G : SimpleGraph V} (C : CycleOf G) : 3 ≤ C.edges.card := by
  obtain ⟨u, c, hc, hce⟩ := C.isCycle
  have hfe : hc.isTrail.edgesFinset = C.edges := by
    ext e
    have := Set.ext_iff.mp hce e
    simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using this
  rw [← hfe]
  have hcard : hc.isTrail.edgesFinset.card = c.length := by
    change Multiset.card (Multiset.ofList c.edges) = c.length
    simp
  rw [hcard]
  exact hc.three_le_length

/-- Every simple cycle has a nonempty edge set. -/
theorem CycleOf.edges_nonempty {G : SimpleGraph V} (C : CycleOf G) : C.edges.Nonempty :=
  Finset.card_pos.mp (by have := C.three_le_card_edges; omega)

/-- Every cycle in a subgraph `H ≤ G` lifts to a cycle of `G` with the same edge set. -/
def CycleOf.mapLe {G H : SimpleGraph V} (hHG : H ≤ G) (C : CycleOf H) : CycleOf G where
  edges := C.edges
  isCycle := by
    obtain ⟨u, c, hc, hce⟩ := C.isCycle
    refine ⟨u, c.mapLe hHG, hc.mapLe hHG, ?_⟩
    rw [← hce]
    ext e
    simp [Walk.mem_edgeSet]

@[simp]
theorem CycleOf.edges_mapLe {G H : SimpleGraph V} (hHG : H ≤ G) (C : CycleOf H) :
    (C.mapLe hHG).edges = C.edges := by
  rfl

/-- `CycleOf.mapLe` is injective. -/
theorem CycleOf.mapLe_injective {G H : SimpleGraph V} (hHG : H ≤ G) :
    Function.Injective (CycleOf.mapLe hHG) := fun _ _ h ↦
  CycleOf.ext (by simpa using congrArg CycleOf.edges h)

/-- A `CycleOf G` whose edges all lie in a subgraph `H ≤ G` restricts to a `CycleOf H`. -/
def CycleOf.restrictOfSubset {G H : SimpleGraph V} (C : CycleOf G)
    (hsub : (C.edges : Set (Sym2 V)) ⊆ H.edgeSet) : CycleOf H where
  edges := C.edges
  isCycle := by
    obtain ⟨u, c, hc, hce⟩ := C.isCycle
    have hmem : ∀ e ∈ c.edges, e ∈ H.edgeSet := fun e he ↦ hsub (hce ▸ Walk.mem_edgeSet.mpr he)
    let c' : H.Walk u u := c.transfer H hmem
    refine ⟨u, c', ?_, ?_⟩
    · have hsupp : c'.support = c.support := Walk.support_transfer c hmem
      have hedges : c'.edges = c.edges := Walk.edges_transfer c hmem
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · rw [hedges]; exact hc.edges_nodup
      · intro hnil
        apply hc.ne_nil
        have hlen : c.length = 0 := by
          have h1 : c'.length = 0 := by simp [hnil]
          simpa [c', Walk.length_transfer] using h1
        cases c with
        | nil => rfl
        | cons _ _ => simp at hlen
      · rw [hsupp]; exact hc.support_nodup
    · rw [← hce]
      ext e
      simp [Walk.mem_edgeSet, c']

@[simp]
theorem CycleOf.edges_restrictOfSubset {G H : SimpleGraph V} (C : CycleOf G)
    (hsub : (C.edges : Set (Sym2 V)) ⊆ H.edgeSet) :
    (C.restrictOfSubset hsub).edges = C.edges := by
  rfl

/-- `CycleOf G` is finite whenever `V` is finite. -/
noncomputable instance instFintypeCycleOf [Fintype V] {G : SimpleGraph V} :
    Fintype (CycleOf G) := by
  classical
  exact Fintype.ofInjective CycleOf.edges (fun _ _ h ↦ CycleOf.ext h)

/-- `CycleOf G` has decidable equality whenever `V` does. -/
instance instDecidableEqCycleOf [DecidableEq V] {G : SimpleGraph V} :
    DecidableEq (CycleOf G) := fun C₁ C₂ ↦
  decidable_of_iff (C₁.edges = C₂.edges) ⟨CycleOf.ext, congrArg CycleOf.edges⟩

/-- A *cycle packing* in `G` is a finite collection of pairwise edge-disjoint cycles
(`main.tex:432`). -/
def IsCyclePacking (G : SimpleGraph V) (H : Finset (CycleOf G)) : Prop :=
  (H : Set (CycleOf G)).PairwiseDisjoint CycleOf.edges

/-- Characterization of `IsCyclePacking`. -/
theorem isCyclePacking_iff {G : SimpleGraph V} {H : Finset (CycleOf G)} :
    IsCyclePacking G H ↔ (H : Set (CycleOf G)).PairwiseDisjoint CycleOf.edges := by
  rfl

/-- A *cycle decomposition* of `G` is a cycle packing whose edge sets partition `G.edgeSet`
(`main.tex:295`). -/
def IsCycleDecomposition (G : SimpleGraph V) (H : Finset (CycleOf G)) : Prop :=
  IsCyclePacking G H ∧ (⋃ C ∈ H, (C.edges : Set (Sym2 V))) = G.edgeSet

/-- Characterization of `IsCycleDecomposition`. -/
theorem isCycleDecomposition_iff {G : SimpleGraph V} {H : Finset (CycleOf G)} :
    IsCycleDecomposition G H ↔
      IsCyclePacking G H ∧ (⋃ C ∈ H, (C.edges : Set (Sym2 V))) = G.edgeSet := by
  rfl

/-- Every cycle decomposition is a cycle packing. -/
theorem IsCycleDecomposition.packing {G : SimpleGraph V} {H : Finset (CycleOf G)}
    (hH : IsCycleDecomposition G H) : IsCyclePacking G H :=
  hH.1

/-- The edge sets of a cycle decomposition cover `G.edgeSet`. -/
theorem IsCycleDecomposition.iUnion_eq {G : SimpleGraph V} {H : Finset (CycleOf G)}
    (hH : IsCycleDecomposition G H) : (⋃ C ∈ H, (C.edges : Set (Sym2 V))) = G.edgeSet :=
  hH.2

/-- `Finset.biUnion` characterization of `IsCycleDecomposition` on finite graphs. -/
theorem isCycleDecomposition_iff_biUnion [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : Finset (CycleOf G)} :
    IsCycleDecomposition G H ↔ IsCyclePacking G H ∧ H.biUnion CycleOf.edges = G.edgeFinset := by
  rw [isCycleDecomposition_iff, and_congr_right_iff]
  intro _
  constructor
  · intro hunion
    ext e
    rw [Finset.mem_biUnion, mem_edgeFinset, ← hunion, Set.mem_iUnion₂]
    simp
  · intro hbi
    ext e
    rw [Set.mem_iUnion₂, ← mem_edgeFinset, ← hbi, Finset.mem_biUnion]
    simp

/-- The maximum cardinality of a cycle decomposition of `G` (the objective value of `MAX-ECD`,
`main.tex:297`). -/
noncomputable def maxECD (G : SimpleGraph V) : ℕ :=
  sSup { k : ℕ | ∃ H : Finset (CycleOf G), IsCycleDecomposition G H ∧ H.card = k }

/-- Removing the edges of a single cycle `C` from `G`. -/
def removeCycle (G : SimpleGraph V) (C : CycleOf G) : SimpleGraph V :=
  G.deleteEdges (C.edges : Set (Sym2 V))

/-- Removing all edges covered by a collection of cycles `H` from `G`. -/
def removePacking (G : SimpleGraph V) (H : Finset (CycleOf G)) : SimpleGraph V :=
  G.deleteEdges (⋃ C ∈ H, (C.edges : Set (Sym2 V)))

/-- `removeCycle G C ≤ G`. -/
theorem removeCycle_le {G : SimpleGraph V} (C : CycleOf G) : removeCycle G C ≤ G :=
  deleteEdges_le _

/-- `removePacking G H ≤ G`. -/
theorem removePacking_le {G : SimpleGraph V} (H : Finset (CycleOf G)) : removePacking G H ≤ G :=
  deleteEdges_le _

/-- Edge set of `removeCycle G C`. -/
theorem edgeSet_removeCycle {G : SimpleGraph V} (C : CycleOf G) :
    (removeCycle G C).edgeSet = G.edgeSet \ (C.edges : Set (Sym2 V)) := by
  exact G.edgeSet_deleteEdges (C.edges : Set (Sym2 V))

/-- Edge finset of `removeCycle G C`. -/
theorem edgeFinset_removeCycle [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : CycleOf G) [DecidableRel (removeCycle G C).Adj] :
    (removeCycle G C).edgeFinset = G.edgeFinset \ C.edges := by
  ext e
  rw [mem_edgeFinset, edgeSet_removeCycle, Set.mem_sdiff, Finset.mem_sdiff, mem_edgeFinset,
    Finset.mem_coe]

/-- Edge count drops by `C.edges.card` (at least `3`) when removing a cycle `C`. -/
theorem card_edgeFinset_removeCycle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : CycleOf G) [DecidableRel (removeCycle G C).Adj] :
    (removeCycle G C).edgeFinset.card + C.edges.card = G.edgeFinset.card := by
  classical
  rw [edgeFinset_removeCycle, Finset.card_sdiff_add_card_eq_card C.edges_subset_edgeFinset]

/-- Edge set of `removePacking G H`. -/
theorem edgeSet_removePacking {G : SimpleGraph V} (H : Finset (CycleOf G)) :
    (removePacking G H).edgeSet = G.edgeSet \ (⋃ C ∈ H, (C.edges : Set (Sym2 V))) := by
  exact G.edgeSet_deleteEdges (⋃ C ∈ H, (C.edges : Set (Sym2 V)))

/-- Edge finset of `removePacking G H`. -/
theorem edgeFinset_removePacking [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : Finset (CycleOf G)) [DecidableRel (removePacking G H).Adj] :
    (removePacking G H).edgeFinset = G.edgeFinset \ H.biUnion CycleOf.edges := by
  ext e
  rw [mem_edgeFinset, removePacking, edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_sdiff,
    mem_edgeFinset, Finset.mem_biUnion, Set.mem_iUnion₂]
  simp

end CoreDefs

section IncidenceAndMinimality

variable {V : Type*}

private lemma countP_edges_isPath [DecidableEq V] {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (x : V) :
    p.edges.countP (fun e ↦ x ∈ e) =
      if x ∈ p.support then (if u = v then 0 else if x = u ∨ x = v then 1 else 2) else 0 := by
  induction p with
  | nil => simp
  | @cons a b w hab q ih =>
    have hq : q.IsPath := hp.of_cons
    have ha_notMem : a ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have haw : a ≠ w := fun h ↦ ha_notMem (h ▸ q.end_mem_support)
    have hq_count := ih hq
    rw [Walk.edges_cons, List.countP_cons, hq_count]
    by_cases hxa : x = a
    · subst hxa
      simp [ha_notMem, haw]
    · by_cases hxb : x = b
      · subst hxb
        have hmem_q : x ∈ q.support := q.start_mem_support
        by_cases hbw : x = w
        · simp [hbw, haw]
        · simp [hxa, hbw, haw, hmem_q]
      · have hnot_e : x ∉ s(a, b) := by simp [hxa, hxb]
        by_cases hxq : x ∈ q.support
        · by_cases hbw : b = w
          · subst hbw
            have hqnil : q = Walk.nil := by
              cases q with
              | nil => rfl
              | cons _ r =>
                have hnd := hq.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact (hnd.1 r.end_mem_support).elim
            subst hqnil
            have hxb' : x = b := by simpa using hxq
            exact (hxb hxb').elim
          · by_cases hxw : x = w
            · subst hxw
              simp [hbw, haw, hxa, hxb, hxq]
            · simp [hxa, hxb, hbw, haw, hxw, hxq]
        · simp [hxa, hxq, hnot_e]

/-- Every vertex on a simple cycle is incident to exactly `2` edges of the cycle, and every vertex
off the cycle is incident to `0` edges of the cycle. -/
theorem countP_edges_isCycle [DecidableEq V] {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (x : V) :
    c.edges.countP (fun e ↦ x ∈ e) = if x ∈ c.support then 2 else 0 := by
  cases c with
  | nil => exact (hc.ne_nil rfl).elim
  | @cons _ b _ hab p =>
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simpa using hc.support_nodup
    have hbu : b ≠ u := hab.ne.symm
    have hcount := countP_edges_isPath hp x
    rw [Walk.edges_cons, List.countP_cons, hcount]
    have hsupp : x ∈ (Walk.cons hab p).support ↔ x ∈ p.support := by
      simp only [Walk.support_cons, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun hxu ↦ hxu ▸ p.end_mem_support) id, Or.inr⟩
    by_cases hxp : x ∈ p.support
    · by_cases hxu : x = u
      · subst hxu
        simp [hbu, hxp]
      · by_cases hxb : x = b
        · subst hxb
          simp [hbu, hxp]
        · simp [hbu, hxu, hxb, hxp]
    · have hxu : x ≠ u := fun h ↦ hxp (h ▸ p.end_mem_support)
      have hxb : x ≠ b := fun h ↦ hxp (h ▸ p.start_mem_support)
      simp [hxp, hxu, hxb]

/-- The number of edges in a cycle `C` incident to a vertex `x` is either `0` or `2` (in particular
always even). -/
theorem card_filter_cycle_edges_mem [DecidableEq V] {G : SimpleGraph V} (C : CycleOf G) (x : V) :
    (C.edges.filter (x ∈ ·)).card = 0 ∨ (C.edges.filter (x ∈ ·)).card = 2 := by
  obtain ⟨u, c, hc, hce⟩ := C.isCycle
  have hfe : hc.isTrail.edgesFinset = C.edges := by
    ext e
    have := Set.ext_iff.mp hce e
    simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using this
  rw [← hfe, Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
  change (Multiset.ofList c.edges).countP (fun e ↦ x ∈ e) = 0 ∨
    (Multiset.ofList c.edges).countP (fun e ↦ x ∈ e) = 2
  rw [Multiset.coe_countP, countP_edges_isCycle hc x]
  split_ifs <;> simp

/-- **Minimal-support property of simple cycles**: if the edge set of a simple cycle `C₁` is a
subset of the edge set of a simple cycle `C₂`, then `C₁ = C₂`. -/
theorem CycleOf.eq_of_edges_subset {G : SimpleGraph V} {C₁ C₂ : CycleOf G}
    (hsub : C₁.edges ⊆ C₂.edges) : C₁ = C₂ := by
  classical
  obtain ⟨u₁, c₁, hc₁, hce₁⟩ := C₁.isCycle
  obtain ⟨u₂, c₂, hc₂, hce₂⟩ := C₂.isCycle
  have hfe₁ : hc₁.isTrail.edgesFinset = C₁.edges := by
    ext e; simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using Set.ext_iff.mp hce₁ e
  have hfe₂ : hc₂.isTrail.edgesFinset = C₂.edges := by
    ext e; simpa [Walk.IsTrail.edgesFinset, Walk.mem_edgeSet] using Set.ext_iff.mp hce₂ e
  have hcount : ∀ {u : V} {c : G.Walk u u} (hc : c.IsCycle) (x : V),
      (hc.isTrail.edgesFinset.filter (x ∈ ·)).card = if x ∈ c.support then 2 else 0 := by
    intro u c hc x
    rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
    change (Multiset.ofList c.edges).countP (fun e ↦ x ∈ e) = _
    rw [Multiset.coe_countP, countP_edges_isCycle hc x]
  have hclosed : ∀ {x y : V}, x ∈ c₁.support → s(x, y) ∈ C₂.edges →
      s(x, y) ∈ C₁.edges ∧ y ∈ c₁.support := by
    intro x y hx hxy
    have hx₂ : x ∈ c₂.support := by
      have hcard_pos : 0 < (C₂.edges.filter (x ∈ ·)).card :=
        Finset.card_pos.mpr ⟨s(x, y), Finset.mem_filter.mpr ⟨hxy, by simp⟩⟩
      by_contra hx2
      rw [← hfe₂, hcount hc₂ x, ite_eq_right_iff.mpr (fun h ↦ (hx2 h).elim)] at hcard_pos
      exact Nat.lt_irrefl 0 hcard_pos
    have hfilt_sub : C₁.edges.filter (x ∈ ·) ⊆ C₂.edges.filter (x ∈ ·) :=
      Finset.filter_subset_filter _ hsub
    have hfilt_eq : C₁.edges.filter (x ∈ ·) = C₂.edges.filter (x ∈ ·) := by
      refine Finset.eq_of_subset_of_card_le hfilt_sub ?_
      rw [← hfe₁, ← hfe₂, hcount hc₁ x, hcount hc₂ x,
        ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), ite_eq_left_iff.mpr (fun h ↦ (h hx₂).elim)]
    have hmem₁ : s(x, y) ∈ C₁.edges :=
      (Finset.mem_filter.mp (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hxy, by simp⟩)).1
    have hy : y ∈ c₁.support := by
      have he : s(x, y) ∈ c₁.edges := by
        rw [← Walk.mem_edgeSet, hce₁]; exact hmem₁
      exact c₁.mem_support_of_mem_edges he (by simp)
    exact ⟨hmem₁, hy⟩
  obtain ⟨e₀, he₀⟩ := C₁.edges_nonempty
  have he₀₁ : e₀ ∈ c₁.edges := by rw [← Walk.mem_edgeSet, hce₁]; exact he₀
  have he₀₂ : e₀ ∈ c₂.edges := by rw [← Walk.mem_edgeSet, hce₂]; exact hsub he₀
  have hex_v₀ : ∃ v₀ : V, v₀ ∈ e₀ := by
    induction e₀ using Sym2.ind with
    | _ a b => exact ⟨a, by simp⟩
  obtain ⟨v₀, hv₀e⟩ := hex_v₀
  have hv₀₁ : v₀ ∈ c₁.support := c₁.mem_support_of_mem_edges he₀₁ hv₀e
  have hv₀₂ : v₀ ∈ c₂.support := c₂.mem_support_of_mem_edges he₀₂ hv₀e
  have hwalk : ∀ {a b : V} (w : G.Walk a b), a ∈ c₁.support →
      (∀ e ∈ w.edges, e ∈ C₂.edges) → ∀ e ∈ w.edges, e ∈ C₁.edges := by
    intro a b w
    induction w with
    | nil => intro _ _ e he; simp at he
    | @cons x y z hxy q ih =>
      intro hx hq₂ e he
      have hxy₂ : s(x, y) ∈ C₂.edges := hq₂ s(x, y) (by simp)
      obtain ⟨hxy₁, hy₁⟩ := hclosed hx hxy₂
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | heq
      · exact hxy₁
      · exact ih hy₁ (fun e' he' ↦ hq₂ e' (by simp [he'])) e heq
  apply CycleOf.ext
  refine Finset.Subset.antisymm hsub (fun e he ↦ ?_)
  have he_rot : e ∈ (c₂.rotate v₀ hv₀₂).edges := by
    rw [(c₂.rotate_edges v₀ hv₀₂).mem_iff, ← Walk.mem_edgeSet, hce₂]
    exact he
  exact hwalk (c₂.rotate v₀ hv₀₂) hv₀₁
    (fun e' he' ↦ by
      have : e' ∈ c₂.edges := (c₂.rotate_edges v₀ hv₀₂).mem_iff.mp he'
      have : e' ∈ (C₂.edges : Set (Sym2 V)) := hce₂ ▸ Walk.mem_edgeSet.mpr this
      exact this)
    e he_rot

end IncidenceAndMinimality

section EvenDegreesAndDecompositions

variable {V : Type*}

/-- Removing a simple cycle from an even-degree graph preserves even degree at every vertex
(`main.tex:496`). -/
theorem even_degree_removeCycle [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ v : V, Even (G.degree v)) (C : CycleOf G) [DecidableRel (removeCycle G C).Adj]
    (v : V) : Even ((removeCycle G C).degree v) := by
  classical
  have hinc : (removeCycle G C).incidenceFinset v =
      G.incidenceFinset v \ C.edges.filter (v ∈ ·) := by
    ext e
    simp only [incidenceFinset_eq_filter, edgeFinset_removeCycle, Finset.mem_filter,
      Finset.mem_sdiff]
    tauto
  have hsub : C.edges.filter (v ∈ ·) ⊆ G.incidenceFinset v := fun e he ↦ by
    obtain ⟨heC, hve⟩ := Finset.mem_filter.mp he
    rw [incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨C.edges_subset_edgeFinset heC, hve⟩
  have hdeg : (removeCycle G C).degree v + (C.edges.filter (v ∈ ·)).card = G.degree v := by
    rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc,
      Finset.card_sdiff_add_card_eq_card hsub]
  have hevC : Even (C.edges.filter (v ∈ ·)).card := by
    rcases card_filter_cycle_edges_mem C v with h0 | h2
    · rw [h0]; exact Even.zero
    · rw [h2]; exact ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := hG v
  obtain ⟨k, hk⟩ := hevC
  exact ⟨m - k, by omega⟩

/-- Removing any edge-disjoint cycle packing from an even-degree graph preserves even degree at
every vertex (`main.tex:433, 518`). -/
theorem even_degree_removePacking [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ v : V, Even (G.degree v)) {H : Finset (CycleOf G)} (hH : IsCyclePacking G H)
    [DecidableRel (removePacking G H).Adj] (v : V) :
    Even ((removePacking G H).degree v) := by
  classical
  have hinc : (removePacking G H).incidenceFinset v =
      G.incidenceFinset v \ (H.biUnion CycleOf.edges).filter (v ∈ ·) := by
    ext e
    simp only [incidenceFinset_eq_filter, edgeFinset_removePacking, Finset.mem_filter,
      Finset.mem_sdiff]
    tauto
  have hsub : (H.biUnion CycleOf.edges).filter (v ∈ ·) ⊆ G.incidenceFinset v := fun e he ↦ by
    obtain ⟨heH, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp heH
    rw [incidenceFinset_eq_filter, Finset.mem_filter]
    exact ⟨C.edges_subset_edgeFinset heC, hve⟩
  have hdeg : (removePacking G H).degree v +
      ((H.biUnion CycleOf.edges).filter (v ∈ ·)).card = G.degree v := by
    rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc,
      Finset.card_sdiff_add_card_eq_card hsub]
  have hfilt : (H.biUnion CycleOf.edges).filter (v ∈ ·) =
      H.biUnion (fun C ↦ C.edges.filter (v ∈ ·)) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    tauto
  have hdisj : (H : Set (CycleOf G)).PairwiseDisjoint (fun C ↦ C.edges.filter (v ∈ ·)) :=
    fun C₁ h₁ C₂ h₂ hne ↦
      Finset.disjoint_filter_filter (hH h₁ h₂ hne)
  have hevH : Even ((H.biUnion CycleOf.edges).filter (v ∈ ·)).card := by
    rw [hfilt, Finset.card_biUnion hdisj]
    refine Finset.sum_induction _ Even (fun _ _ ha hb ↦ ha.add hb) .zero fun C _ ↦ ?_
    rcases card_filter_cycle_edges_mem C v with h0 | h2
    · rw [h0]; exact Even.zero
    · rw [h2]; exact ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := hG v
  obtain ⟨k, hk⟩ := hevH
  exact ⟨m - k, by omega⟩

/-- Every cycle packing `H` of a finite simple graph `G` satisfies `3 * H.card ≤ G.edgeFinset.card`.
-/
theorem three_mul_card_le_card_edgeFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) :
    3 * H.card ≤ G.edgeFinset.card := by
  classical
  have hsub : H.biUnion CycleOf.edges ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    exact C.edges_subset_edgeFinset heC
  calc
    3 * H.card = ∑ _C ∈ H, 3 := by simp [mul_comm]
    _ ≤ ∑ C ∈ H, C.edges.card := Finset.sum_le_sum fun C _ ↦ C.three_le_card_edges
    _ = (H.biUnion CycleOf.edges).card := (Finset.card_biUnion hH).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card hsub

/-- Consequently, every cycle packing satisfies `H.card ≤ G.edgeFinset.card / 3`. -/
theorem card_le_card_edgeFinset_div_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) :
    H.card ≤ G.edgeFinset.card / 3 := by
  have := three_mul_card_le_card_edgeFinset hH
  omega

/-- Every nonempty finite even-degree simple graph contains at least one simple cycle. -/
theorem exists_cycle_of_ne_bot_of_even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hne : G ≠ ⊥) (hG : ∀ v : V, Even (G.degree v)) : Nonempty (CycleOf G) := by
  classical
  have hex : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    rw [← not_isAcyclic_iff_exists_isCycle]
    intro hacyc
    obtain ⟨x, y, hadj⟩ : ∃ x y : V, G.Adj x y := by
      by_contra! hno
      exact hne (SimpleGraph.ext (funext₂ fun a b ↦ propext ⟨fun h ↦ (hno a b h).elim, False.elim⟩))
    have : Nonempty G.support := ⟨⟨x, y, hadj⟩⟩
    obtain ⟨⟨v, hv_supp⟩, hle⟩ := (hacyc.induce G.support).exists_degree_le_one
    have hdeg_eq : (G.induce G.support).degree ⟨v, hv_supp⟩ = G.degree v := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z _ ↦ z.1) (fun z hz ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext)
        fun w hw ↦ ?_
      · rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hz
      · rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨⟨w, v, hw.symm⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
    have hpos : 0 < G.degree v := (G.degree_pos_iff_exists_adj v).mpr hv_supp
    obtain ⟨k, hk⟩ := hG v
    omega
  obtain ⟨u, c, hc⟩ := hex
  exact ⟨CycleOf.ofWalk c hc⟩

/-- Every finite even-degree simple graph admits a cycle decomposition (Veblen's theorem). -/
theorem exists_cycleDecomposition_of_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v : V, Even (G.degree v)) :
    ∃ H : Finset (CycleOf G), IsCycleDecomposition G H := by
  classical
  have hmain : ∀ (n : ℕ) (K : SimpleGraph V) [DecidableRel K.Adj],
      K.edgeFinset.card = n → (∀ v : V, Even (K.degree v)) →
      ∃ H : Finset (CycleOf K), IsCycleDecomposition K H := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K _ hn hK
      by_cases hbot : K = ⊥
      · subst hbot
        exact ⟨∅, by simp [IsCycleDecomposition, IsCyclePacking]⟩
      · obtain ⟨C⟩ := exists_cycle_of_ne_bot_of_even_degree hbot hK
        let K' : SimpleGraph V := removeCycle K C
        have hlt : K'.edgeFinset.card < n := by
          have hcard : K'.edgeFinset.card + C.edges.card = K.edgeFinset.card :=
            card_edgeFinset_removeCycle C
          have h3 := C.three_le_card_edges
          omega
        have hK' : ∀ v : V, Even (K'.degree v) := even_degree_removeCycle hK C
        obtain ⟨H', hpack', hunion'⟩ := ih K'.edgeFinset.card hlt K' rfl hK'
        let f : CycleOf K' → CycleOf K := CycleOf.mapLe (removeCycle_le C)
        refine ⟨insert C (H'.image f), ?_, ?_⟩
        · intro C₁ h₁ C₂ h₂ hne
          rw [Finset.mem_coe, Finset.mem_insert] at h₁ h₂
          have hdisj_C : ∀ D ∈ H', Disjoint C.edges (f D).edges := fun D _ ↦
            Finset.disjoint_left.mpr fun e heC heD ↦ by
              have heK' : e ∈ K'.edgeSet := D.edges_subset_edgeSet heD
              rw [edgeSet_removeCycle] at heK'
              exact heK'.2 heC
          rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
          · exact (hne rfl).elim
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₂
            exact hdisj_C D hD
          · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₁
            exact (hdisj_C D hD).symm
          · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h₁
            obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp h₂
            have hneD : D₁ ≠ D₂ := fun h ↦ hne (h ▸ rfl)
            exact hpack' hD₁ hD₂ hneD
        · ext e
          simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_image]
          constructor
          · rintro ⟨D, rfl | ⟨D', _, rfl⟩, heD⟩
            · exact D.edges_subset_edgeSet heD
            · exact edgeSet_mono (removeCycle_le C) (D'.edges_subset_edgeSet heD)
          · intro heK
            by_cases heC : e ∈ C.edges
            · exact ⟨C, Or.inl rfl, heC⟩
            · have heK' : e ∈ K'.edgeSet := by
                rw [edgeSet_removeCycle]; exact ⟨heK, heC⟩
              rw [← hunion', Set.mem_iUnion₂] at heK'
              obtain ⟨D', hD', heD'⟩ := heK'
              exact ⟨f D', Or.inr ⟨D', hD', rfl⟩, heD'⟩
  exact hmain G.edgeFinset.card G rfl hG

/-- **Section 2 (`main.tex:297`)**: every finite Eulerian graph admits a cycle decomposition. -/
theorem exists_cycleDecomposition_of_eulerian [Finite V] {G : SimpleGraph V}
    (hG : HasEulerianCircuit G) :
    ∃ H : Finset (CycleOf G), IsCycleDecomposition G H := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact exists_cycleDecomposition_of_even_degree hG.even_degree

/-- In a finite even-degree graph, every vertex of positive degree lies on at least one simple
cycle (`main.tex:496`). -/
theorem exists_cycle_through_of_even_degree_pos [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v : V, Even (G.degree v)) {v : V} (hv : 0 < G.degree v) :
    ∃ (C : CycleOf G) (c : G.Walk v v), c.IsCycle ∧ c.edgeSet = (C.edges : Set (Sym2 V)) := by
  classical
  obtain ⟨w, hvw⟩ := (G.degree_pos_iff_exists_adj v).mp hv
  obtain ⟨H, _, hunion⟩ := exists_cycleDecomposition_of_even_degree hG
  have he : s(v, w) ∈ G.edgeSet := hvw
  rw [← hunion, Set.mem_iUnion₂] at he
  obtain ⟨C, _, heC⟩ := he
  obtain ⟨u, c, hc, hce⟩ := C.isCycle
  have hec : s(v, w) ∈ c.edges := by rw [← Walk.mem_edgeSet, hce]; exact heC
  have hvs : v ∈ c.support := c.mem_support_of_mem_edges hec (by simp)
  refine ⟨C, c.rotate v hvs, (Walk.isCycle_rotate hvs).mpr hc, ?_⟩
  rw [← hce]
  ext e
  simp only [Walk.mem_edgeSet]
  exact (c.rotate_edges v hvs).mem_iff

/-- No edge of a finite even-degree simple graph is a bridge (`main.tex:544`). -/
theorem not_isBridge_of_even_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : ∀ v : V, Even (G.degree v)) {e : Sym2 V} (he : e ∈ G.edgeSet) : ¬ G.IsBridge e := by
  intro hb
  obtain ⟨H, _, hunion⟩ := exists_cycleDecomposition_of_even_degree hG
  rw [← hunion, Set.mem_iUnion₂] at he
  obtain ⟨C, _, heC⟩ := he
  obtain ⟨u, c, hc, hce⟩ := C.isCycle
  exact hb.notMem_edges_of_isCycle hc (by rw [← Walk.mem_edgeSet, hce]; exact heC)

/-- **Euler's theorem**: every finite connected even-degree graph has an Eulerian circuit
(`main.tex:293, 544`). -/
theorem hasEulerianCircuit_of_connected_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (heven : ∀ v : V, Even (G.degree v)) :
    HasEulerianCircuit G := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  have hgrow : ∀ (n : ℕ) (u : V) (t : G.Walk u u), t.IsTrail →
      G.edgeFinset.card - t.edges.toFinset.card = n →
      HasEulerianCircuit G := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u t ht hrem
      by_cases hcov : ∀ e ∈ G.edgeSet, e ∈ t.edges
      · refine ⟨u, t, ht, ?_⟩
        exact Set.Subset.antisymm t.edges_subset_edgeSet (fun e he ↦ hcov e he)
      · push Not at hcov
        obtain ⟨e₀, he₀G, he₀t⟩ := hcov
        let K : SimpleGraph V := G.deleteEdges t.edgeSet
        have hK_even : ∀ v : V, Even (K.degree v) := by
          intro v
          have hinc :
              K.incidenceFinset v = G.incidenceFinset v \ ht.edgesFinset.filter (v ∈ ·) := by
            ext e
            rw [incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_sdiff,
              incidenceFinset_eq_filter, Finset.mem_filter, Finset.mem_filter,
              mem_edgeFinset, mem_edgeFinset]
            change (e ∈ (G.deleteEdges t.edgeSet).edgeSet ∧ v ∈ e) ↔
              (e ∈ G.edgeSet ∧ v ∈ e) ∧ ¬(e ∈ t.edges ∧ v ∈ e)
            rw [edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet]
            tauto
          have hsub : ht.edgesFinset.filter (v ∈ ·) ⊆ G.incidenceFinset v := fun e he ↦ by
            obtain ⟨het, hve⟩ := Finset.mem_filter.mp he
            rw [incidenceFinset_eq_filter, Finset.mem_filter, mem_edgeFinset]
            exact ⟨t.edges_subset_edgeSet het, hve⟩
          have hdeg : K.degree v + (ht.edgesFinset.filter (v ∈ ·)).card = G.degree v := by
            rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, hinc,
              Finset.card_sdiff_add_card_eq_card hsub]
          have hevt : Even (ht.edgesFinset.filter (v ∈ ·)).card := by
            rw [Finset.card_def, Finset.filter_val, ← Multiset.countP_eq_card_filter]
            change Even ((Multiset.ofList t.edges).countP (fun e ↦ v ∈ e))
            rw [Multiset.coe_countP]
            exact (ht.even_countP_edges_iff v).mpr fun hne ↦ (hne rfl).elim
          obtain ⟨m, hm⟩ := heven v
          obtain ⟨k, hk⟩ := hevt
          exact ⟨m - k, by omega⟩
        have hex_w : ∃ w ∈ t.support, 0 < K.degree w := by
          have hex_x : ∃ x : V, x ∈ e₀ := by
            induction e₀ using Sym2.ind with
            | _ a b => exact ⟨a, by simp⟩
          obtain ⟨x, hx_e₀⟩ := hex_x
          have hx_deg : 0 < K.degree x := by
            rw [K.degree_pos_iff_exists_adj]
            have he₀K : e₀ ∈ K.edgeSet := by
              rw [edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet]
              exact ⟨he₀G, he₀t⟩
            induction e₀ using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hx_e₀
              rcases hx_e₀ with rfl | rfl
              · exact ⟨b, he₀K⟩
              · exact ⟨a, he₀K.symm⟩
          by_cases hxt : x ∈ t.support
          · exact ⟨x, hxt, hx_deg⟩
          · obtain ⟨q⟩ := hconn u x
            have hstep : ∀ {a b : V} (w : G.Walk a b), a ∈ t.support → b ∉ t.support →
                ∃ z ∈ t.support, 0 < K.degree z := by
              intro a b w
              induction w with
              | nil => intro ha hb; exact (hb ha).elim
              | @cons p₁ p₂ p₃ hp₁₂ q' ihq =>
                intro hp₁ hp₃
                by_cases hp₂ : p₂ ∈ t.support
                · exact ihq hp₂ hp₃
                · refine ⟨p₁, hp₁, (K.degree_pos_iff_exists_adj p₁).mpr ⟨p₂, ?_⟩⟩
                  rw [deleteEdges_adj]
                  refine ⟨hp₁₂, fun hmem ↦ hp₂ ?_⟩
                  rw [Walk.mem_edgeSet] at hmem
                  exact t.mem_support_of_mem_edges hmem (by simp)
            exact hstep q t.start_mem_support hxt
        obtain ⟨w, hwt, hwK⟩ := hex_w
        obtain ⟨_, c, hc, _⟩ := exists_cycle_through_of_even_degree_pos hK_even hwK
        let cG : G.Walk w w := c.mapLe (deleteEdges_le t.edgeSet)
        have hcG : cG.IsCycle := hc.mapLe (deleteEdges_le t.edgeSet)
        have hdisj_tc : (t.rotate w hwt).edges.Disjoint cG.edges := by
          intro e het hec
          have het' : e ∈ t.edges := (t.rotate_edges w hwt).mem_iff.mp het
          have hec' : e ∈ K.edgeSet := by
            have hec_c : e ∈ c.edges := by simpa [cG] using hec
            exact c.edges_subset_edgeSet hec_c
          rw [edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet] at hec'
          exact hec'.2 het'
        let t' : G.Walk w w := (t.rotate w hwt).append cG
        have ht' : t'.IsTrail :=
          (Walk.isTrail_append _ _).mpr ⟨(Walk.isTrail_rotate hwt).mpr ht, hcG.isTrail, hdisj_tc⟩
        have hcard_t' : t'.edges.toFinset.card = t.edges.toFinset.card + c.length := by
          have hdisj_fin : Disjoint t.edges.toFinset cG.edges.toFinset := by
            refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
            rw [List.mem_toFinset] at he1 he2
            exact hdisj_tc ((t.rotate_edges w hwt).mem_iff.mpr he1) he2
          have heq_set : t'.edges.toFinset = t.edges.toFinset ∪ cG.edges.toFinset := by
            ext e
            simp only [t', Walk.edges_append, List.mem_toFinset, List.mem_append, Finset.mem_union]
            exact or_congr_left (t.rotate_edges w hwt).mem_iff
          have hcG_card : cG.edges.toFinset.card = c.length := by
            rw [List.toFinset_card_of_nodup hcG.edges_nodup]
            simp [cG]
          rw [heq_set, Finset.card_union_of_disjoint hdisj_fin, hcG_card]
        have hsub_t' : t'.edges.toFinset ⊆ G.edgeFinset := fun e he ↦
          mem_edgeFinset.mpr (t'.edges_subset_edgeSet (List.mem_toFinset.mp he))
        have hle_G : t'.edges.toFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub_t'
        have hlt_rem : G.edgeFinset.card - t'.edges.toFinset.card < n := by
          have h3 : 3 ≤ c.length := hc.three_le_length
          omega
        exact ih _ hlt_rem w t' ht' rfl
  exact hgrow G.edgeFinset.card v₀ Walk.nil Walk.IsTrail.nil (by simp)

/-- Every cycle decomposition `H` of a finite graph has `H.card ≤ maxECD G`. -/
theorem IsCycleDecomposition.card_le_maxECD [Finite V] {G : SimpleGraph V}
    {H : Finset (CycleOf G)} (hH : IsCycleDecomposition G H) :
    H.card ≤ maxECD G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_csSup ?_ ⟨H, hH, rfl⟩
  refine ⟨G.edgeFinset.card / 3, ?_⟩
  rintro k ⟨H', hH', rfl⟩
  exact card_le_card_edgeFinset_div_three hH'.1

/-- `maxECD G ≤ G.edgeFinset.card / 3` on every finite simple graph. -/
theorem maxECD_le_card_edgeFinset_div_three [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] :
    maxECD G ≤ G.edgeFinset.card / 3 := by
  classical
  by_cases hne :
      { k : ℕ | ∃ H : Finset (CycleOf G), IsCycleDecomposition G H ∧ H.card = k }.Nonempty
  · refine csSup_le hne ?_
    rintro k ⟨H, hH, rfl⟩
    exact card_le_card_edgeFinset_div_three hH.1
  · rw [maxECD, Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le _

/-- Every finite even-degree simple graph attains `maxECD G` by an optimal cycle decomposition. -/
theorem exists_maxCycleDecomposition_of_even_degree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v : V, Even (G.degree v)) :
    ∃ H : Finset (CycleOf G), IsCycleDecomposition G H ∧ H.card = maxECD G := by
  classical
  let S : Set ℕ := { k : ℕ | ∃ H : Finset (CycleOf G), IsCycleDecomposition G H ∧ H.card = k }
  have hne : S.Nonempty := by
    obtain ⟨H, hH⟩ := exists_cycleDecomposition_of_even_degree hG
    exact ⟨H.card, H, hH, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨G.edgeFinset.card / 3, ?_⟩
    rintro k ⟨H, hH, rfl⟩
    exact card_le_card_edgeFinset_div_three hH.1
  exact Nat.sSup_mem hne hbdd

/-- **Section 2 (`main.tex:297`)**: every finite Eulerian graph has a cycle decomposition of maximum
cardinality `maxECD G`. -/
theorem exists_maxCycleDecomposition_of_eulerian [Finite V] {G : SimpleGraph V}
    (hG : HasEulerianCircuit G) :
    ∃ H : Finset (CycleOf G), IsCycleDecomposition G H ∧ H.card = maxECD G := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact exists_maxCycleDecomposition_of_even_degree hG.even_degree

end EvenDegreesAndDecompositions

end Papers.arxiv_2203_05446
