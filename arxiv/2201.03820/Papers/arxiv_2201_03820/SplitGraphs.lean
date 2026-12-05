module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Saraswati Nanoti, "Eternal
   Vertex Cover on Bipartite and Co-Bipartite Graphs", arXiv:2201.03820,
   https://arxiv.org/abs/2201.03820. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03820.BipartiteConstruction
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Split Graphs: Refutation of `main.tex:1868` and Exact EVC / ECVC Characterization

This module formalizes the structural results on split graphs refuting the split-graph reduction
at `arXiv:2201.03820`, `main.tex:1868`, and establishing the exact closed-form characterization of
`HasEternalVertexCover` and `HasEternalConnectedVertexCover` on all finite split graphs:

1. **Refutation of the split-graph reduction (`main.tex:1868`)**: adding all edges within
   `B ∪ {★}` in `bipartiteConstruction x` produces a split graph `splitConstruction x` whose
   `evc` and `ecvc` are at most `|B| + 2 ≤ |B| + k + 2` for **every** `RBDSInstance` `x`
   (`splitConstruction_hasECVC_add_two`), even on connected `NO`-instances satisfying all standing
   and preprocessing hypotheses (`rbdsCycle6`, `splitReduction_not_equivalent`).
2. **Exact closed-form characterization for all finite split graphs**
   (`hasEternalVertexCover_splitGraph_iff`, `hasEternalConnectedVertexCover_splitGraph_iff`): for
   any finite split graph with maximal clique split partition `(K, I)`, `evc(G) = |K| - 1` when
   no vertex of `I` has a neighbor in `K`, and otherwise `evc(G) = ecvc(G) ∈ {|K|, |K| + 1}` with
   `evc(G) = |K|` iff `SplitTight G K I`.

The polynomial-time deciders and unconditional polynomial kernel / compression theorems refuting
the split-graph claim in Theorem 1 live in `Papers/arxiv_2201_03820/SplitPolyTime.lean`.

## Main definitions

- `Papers.arxiv_2201_03820.splitConstruction`, `rbdsCycle6`: the modified split-graph
  construction of `main.tex:1868` and connected 6-cycle counterexample.
- `Papers.arxiv_2201_03820.IsMaximalSplitPartition`, `SplitTight`: structural characterization
  of eternal vertex cover on finite split graphs.

## Main results

- `splitConstruction_isSplit`, `splitConstruction_hasECVC_add_two`,
  `splitReduction_not_equivalent`: disproof of the split-graph reduction at `main.tex:1868`.
- `exists_isMaximalSplitPartition`, `hasEternalVertexCover_splitGraph_iff`,
  `hasEternalConnectedVertexCover_splitGraph_iff`: exact characterizations of `EVC` and `ECVC` on
  all finite split graphs.
-/

public section

namespace Papers.arxiv_2201_03820

open Cslib.Complexity

section SplitReductionRefutation

/-- The modified construction of `arXiv:2201.03820`, `main.tex:1868`: start from
`bipartiteConstruction x` and add all edges between pairs of vertices in `B ∪ {★}`. -/
def splitConstruction (x : RBDSInstance) : Graph :=
  let H := bipartiteConstruction x
  let b := (distinctList x.blue).length
  let cliqueEdges :=
    (List.range b).map (fun i => (starV, blueV i)) ++
      (List.range b).flatMap fun i => (List.range b).map fun j => (blueV i, blueV j)
  ⟨H.vertices, cliqueEdges ++ H.edges⟩

private theorem mem_splitConstruction_edges (x : RBDSInstance) (u v : ℕ) :
    (u, v) ∈ (splitConstruction x).edges ↔
      (∃ i < (distinctList x.blue).length, u = starV ∧ v = blueV i) ∨
      (∃ i < (distinctList x.blue).length, ∃ j < (distinctList x.blue).length,
        u = blueV i ∧ v = blueV j) ∨
      (u, v) ∈ (bipartiteConstruction x).edges := by
  simp only [splitConstruction, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ((⟨i, hi, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩) | h)
    · exact Or.inl ⟨i, hi, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, rfl, rfl⟩)
    · exact Or.inr (Or.inr h)
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨i, hi, j, hj, rfl, rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨i, hi, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, j, hj, rfl, rfl⟩)
    · exact Or.inr h

/-- `splitConstruction x` is always a split graph, with clique `B ∪ {★}` and independent set
`V \ (B ∪ {★})`. -/
theorem splitConstruction_isSplit (x : RBDSInstance) :
    (splitConstruction x).induced.IsSplit := by
  let K : Set {v // v ∈ (splitConstruction x).vertices} :=
    {v | v.1 = starV ∨ ∃ i < (distinctList x.blue).length, v.1 = blueV i}
  rw [SimpleGraph.isSplit_iff_exists_isClique_isIndepSet_compl]
  refine ⟨K, ?_, ?_⟩
  · intro u hu v hv huv
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
    refine ⟨hne, ?_⟩
    rcases hu with hu0 | ⟨i, hi, hui⟩ <;> rcases hv with hv0 | ⟨j, hj, hvj⟩
    · exact absurd (hu0.trans hv0.symm) hne
    · exact Or.inl ((mem_splitConstruction_edges x _ _).2 (Or.inl ⟨j, hj, hu0, hvj⟩))
    · exact Or.inr ((mem_splitConstruction_edges x _ _).2 (Or.inl ⟨i, hi, hv0, hui⟩))
    · exact Or.inl
        ((mem_splitConstruction_edges x _ _).2 (Or.inr (Or.inl ⟨i, hi, j, hj, hui, hvj⟩)))
  · intro u hu v hv _ hadj
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at hadj
    have hdir : ∀ a b : {w // w ∈ (splitConstruction x).vertices},
        (a.1, b.1) ∈ (splitConstruction x).edges → a ∈ K ∨ b ∈ K := by
      intro a b hab
      rcases (mem_splitConstruction_edges x a.1 b.1).1 hab with
        ⟨_, _, ha, -⟩ | ⟨i, hi, _, _, ha, -⟩ | hb
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr ⟨i, hi, ha⟩)
      · rcases (mem_bipartiteConstruction_edges x a.1 b.1).1 hb with
          ⟨ha, -⟩ | ⟨_, _, i, hi, -, -, hb'⟩ | ⟨i, hi, _, _, ha, -⟩ |
          ⟨_, _, ha, -⟩ | ⟨_, _, ha, -⟩
        · exact Or.inl (Or.inl ha)
        · exact Or.inr (Or.inr ⟨i, hi, hb'⟩)
        · exact Or.inl (Or.inr ⟨i, hi, ha⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inl ha)
    rcases hadj.2 with h1 | h2
    · rcases hdir u v h1 with huK | hvK
      · exact hu huK
      · exact hv hvK
    · rcases hdir v u h2 with hvK | huK
      · exact hv hvK
      · exact hu huK

/-- **Key structural refutation of `main.tex:1868`**: for **every** `RBDSInstance` `x` (whether a
YES- or NO-instance of `RBDS`), `splitConstruction x` admits an eternal **connected** vertex cover
of size at most `|B| + 2`. -/
theorem splitConstruction_hasECVC_add_two (x : RBDSInstance) :
    HasEternalConnectedVertexCover (splitConstruction x).induced (x.blue.toFinset.card + 2) := by
  classical
  set b := (distinctList x.blue).length
  have hb_eq : b = x.blue.toFinset.card := length_distinctList x.blue
  have hstar_mem : starV ∈ (splitConstruction x).vertices :=
    (mem_bipartiteConstruction_vertices x starV).2 (Or.inl rfl)
  have hdag_mem : daggerV ∈ (splitConstruction x).vertices :=
    (mem_bipartiteConstruction_vertices x daggerV).2 (Or.inr (Or.inl rfl))
  have hblue_mem : ∀ i < b, blueV i ∈ (splitConstruction x).vertices := fun i hi =>
    (mem_bipartiteConstruction_vertices x _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
  let sNode : {v // v ∈ (splitConstruction x).vertices} := ⟨starV, hstar_mem⟩
  let dNode : {v // v ∈ (splitConstruction x).vertices} := ⟨daggerV, hdag_mem⟩
  let bNode (i : Fin b) : {v // v ∈ (splitConstruction x).vertices} :=
    ⟨blueV i.1, hblue_mem i.1 i.2⟩
  let K₀ : Finset {v // v ∈ (splitConstruction x).vertices} :=
    insert sNode ((Finset.univ : Finset (Fin b)).image bNode)
  have hK₀_card : K₀.card ≤ b + 1 := by
    calc K₀.card
        ≤ ((Finset.univ : Finset (Fin b)).image bNode).card + 1 := Finset.card_insert_le _ _
      _ ≤ (Finset.univ : Finset (Fin b)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = b + 1 := by rw [Finset.card_fin]
  have hK₀_vc : (splitConstruction x).induced.IsVertexCover (K₀ : Set _) := by
    intro u v huv
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj] at huv
    have hdir : ∀ a b' : {w // w ∈ (splitConstruction x).vertices},
        (a.1, b'.1) ∈ (splitConstruction x).edges → a ∈ K₀ ∨ b' ∈ K₀ := by
      intro a b' hab
      rcases (mem_splitConstruction_edges x a.1 b'.1).1 hab with
        ⟨_, _, ha, -⟩ | ⟨i, hi, _, _, ha, -⟩ | hb
      · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
      · exact Or.inl (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ha.symm⟩))
      · rcases (mem_bipartiteConstruction_edges x a.1 b'.1).1 hb with
          ⟨ha, -⟩ | ⟨_, _, i, hi, -, -, hb'⟩ | ⟨i, hi, _, _, ha, -⟩ |
          ⟨_, _, ha, -⟩ | ⟨_, _, ha, -⟩
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
        · exact Or.inr (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext hb'.symm⟩))
        · exact Or.inl (Finset.mem_insert_of_mem
            (Finset.mem_image.2 ⟨⟨i, hi⟩, Finset.mem_univ _, Subtype.ext ha.symm⟩))
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
        · exact Or.inl (Finset.mem_insert.2 (Or.inl (Subtype.ext ha)))
    rcases huv.2 with h1 | h2
    · simpa [Finset.mem_coe] using hdir u v h1
    · simpa [Finset.mem_coe] using (hdir v u h2).symm
  have hstar_K₀ : sNode ∈ (K₀ : Set _) := Finset.mem_coe.2 (Finset.mem_insert_self _ _)
  have hK₀_conn : ((splitConstruction x).induced.induce (K₀ : Set _)).Connected := by
    have hreach : ∀ z : (K₀ : Set {w // w ∈ (splitConstruction x).vertices}),
        ((splitConstruction x).induced.induce (K₀ : Set _)).Reachable ⟨sNode, hstar_K₀⟩ z := by
      intro z
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 z.2) with hzs | hzB
      · rw [show z = ⟨sNode, hstar_K₀⟩ from Subtype.ext hzs]
      · obtain ⟨i, -, hzi⟩ := Finset.mem_image.1 hzB
        have hadj :
            ((splitConstruction x).induced.induce (K₀ : Set _)).Adj ⟨sNode, hstar_K₀⟩ z := by
          change (splitConstruction x).induced.Adj sNode z.1
          rw [← hzi, Graph.induced_adj, Graph.toSimpleGraph_adj]
          exact ⟨starV_ne_blueV i.1,
            Or.inl ((mem_splitConstruction_edges x _ _).2 (Or.inl ⟨i.1, i.2, rfl, rfl⟩))⟩
        exact hadj.reachable
    have : Nonempty (K₀ : Set _) := ⟨⟨sNode, hstar_K₀⟩⟩
    exact ⟨fun a c => (hreach a).symm.trans (hreach c)⟩
  have hdag_not : dNode ∉ K₀ := by
    intro hmem
    rcases Finset.mem_insert.1 hmem with h1 | h2
    · exact absurd (congrArg Subtype.val h1) starV_ne_daggerV.symm
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h2
      exact absurd (congrArg Subtype.val hi) (daggerV_ne_blueV i.1).symm
  have hdag_adj : (splitConstruction x).induced.Adj dNode sNode := by
    rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
    exact ⟨starV_ne_daggerV.symm, Or.inr ((mem_splitConstruction_edges x _ _).2
      (Or.inr (Or.inr ((mem_bipartiteConstruction_edges x _ _).2 (Or.inl ⟨rfl, rfl⟩)))))⟩
  have hExt : ∃ y, y ∉ K₀ ∧ ∃ w ∈ K₀, (splitConstruction x).induced.Adj y w :=
    ⟨dNode, hdag_not, sNode, Finset.mem_insert_self _ _, hdag_adj⟩
  exact (hasEternalConnectedVertexCover_of_connected_vertexCover hK₀_vc hK₀_conn hExt).mono
    (by omega)

/-- Consequently, `(splitConstruction x, |B| + k + 2)` is a YES-instance of both `EVC` and `ECVC`
for **every** `RBDSInstance` `x`. -/
theorem splitConstruction_always_yes (x : RBDSInstance) :
    HasEternalConnectedVertexCover (splitConstruction x).induced
      (x.blue.toFinset.card + x.k + 2) ∧
    HasEternalVertexCover (splitConstruction x).induced (x.blue.toFinset.card + x.k + 2) := by
  have h := (splitConstruction_hasECVC_add_two x).mono
    (show x.blue.toFinset.card + 2 ≤ x.blue.toFinset.card + x.k + 2 by omega)
  exact ⟨h, h.hasEternalVertexCover⟩

/-- Concrete connected 6-cycle `RBDS` NO-instance (`|R| = |B| = 3`, `k = 1`, edges `(i, i)` and
`(i, (i + 1) mod 3)`), satisfying **all** standing and preprocessing hypotheses of
`arXiv:2201.03820`, `main.tex:538`. -/
def rbdsCycle6 : RBDSInstance :=
  ⟨[0, 1, 2], [0, 1, 2], [(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 0)], 1⟩

/-- Non-vacuity witness: `rbdsCycle6` satisfies every standing and preprocessing hypothesis of
`arXiv:2201.03820`, `main.tex:538` (connected bipartite graph, every blue vertex has a red
neighbor, `1 < |B|`, and `0 < k < |B|`). -/
theorem rbdsCycle6_valid :
    rbdsCycle6.toSimpleGraph.Connected ∧
    (∀ b ∈ rbdsCycle6.blue, ∃ r ∈ rbdsCycle6.red, (r, b) ∈ rbdsCycle6.edges) ∧
    1 < rbdsCycle6.blue.toFinset.card ∧
    0 < rbdsCycle6.k ∧ rbdsCycle6.k < rbdsCycle6.blue.toFinset.card := by
  have hcard : rbdsCycle6.blue.toFinset.card = 3 := by decide
  have hk_eq : rbdsCycle6.k = 1 := rfl
  refine ⟨?_, ?_, by omega, by omega, by omega⟩
  · let r0 : {r // r ∈ rbdsCycle6.red} := ⟨0, by decide⟩
    let r1 : {r // r ∈ rbdsCycle6.red} := ⟨1, by decide⟩
    let r2 : {r // r ∈ rbdsCycle6.red} := ⟨2, by decide⟩
    let b0 : {b // b ∈ rbdsCycle6.blue} := ⟨0, by decide⟩
    let b1 : {b // b ∈ rbdsCycle6.blue} := ⟨1, by decide⟩
    let b2 : {b // b ∈ rbdsCycle6.blue} := ⟨2, by decide⟩
    have e00 : rbdsCycle6.toSimpleGraph.Adj (.inl r0) (.inr b0) :=
      (RBDSInstance.toSimpleGraph_adj_inl_inr rbdsCycle6 r0 b0).2 (by decide)
    have e01 : rbdsCycle6.toSimpleGraph.Adj (.inl r0) (.inr b1) :=
      (RBDSInstance.toSimpleGraph_adj_inl_inr rbdsCycle6 r0 b1).2 (by decide)
    have e11 : rbdsCycle6.toSimpleGraph.Adj (.inl r1) (.inr b1) :=
      (RBDSInstance.toSimpleGraph_adj_inl_inr rbdsCycle6 r1 b1).2 (by decide)
    have e12 : rbdsCycle6.toSimpleGraph.Adj (.inl r1) (.inr b2) :=
      (RBDSInstance.toSimpleGraph_adj_inl_inr rbdsCycle6 r1 b2).2 (by decide)
    have e22 : rbdsCycle6.toSimpleGraph.Adj (.inl r2) (.inr b2) :=
      (RBDSInstance.toSimpleGraph_adj_inl_inr rbdsCycle6 r2 b2).2 (by decide)
    have hreach : ∀ v, rbdsCycle6.toSimpleGraph.Reachable (.inl r0) v := by
      rintro (⟨r, hr⟩ | ⟨b, hb⟩)
      · have : r = 0 ∨ r = 1 ∨ r = 2 := by simpa [rbdsCycle6] using hr
        rcases this with rfl | rfl | rfl
        · rfl
        · exact e01.reachable.trans e11.symm.reachable
        · exact (e01.reachable.trans e11.symm.reachable).trans
            (e12.reachable.trans e22.symm.reachable)
      · have : b = 0 ∨ b = 1 ∨ b = 2 := by simpa [rbdsCycle6] using hb
        rcases this with rfl | rfl | rfl
        · exact e00.reachable
        · exact e01.reachable
        · exact (e01.reachable.trans e11.symm.reachable).trans e12.reachable
    have : Nonempty ({r // r ∈ rbdsCycle6.red} ⊕ {b // b ∈ rbdsCycle6.blue}) := ⟨.inl r0⟩
    exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
  · intro b hb
    have : b = 0 ∨ b = 1 ∨ b = 2 := by simpa [rbdsCycle6] using hb
    rcases this with rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩

/-- `rbdsCycle6` is a NO-instance of `RBDS`. -/
theorem rbdsCycle6_notMem_RBDS : rbdsCycle6 ∉ RBDS := by
  intro hx
  obtain ⟨S, hSR, hcard, hdom⟩ := mem_RBDS_iff.1 hx
  obtain ⟨r0, hr0S, hr0⟩ := hdom 0 (by decide)
  obtain ⟨r1, hr1S, hr1⟩ := hdom 1 (by decide)
  obtain ⟨r2, hr2S, hr2⟩ := hdom 2 (by decide)
  have hS1 : S.card ≤ 1 := hcard
  have heq01 : r0 = r1 := Finset.card_le_one.1 hS1 r0 hr0S r1 hr1S
  have heq02 : r0 = r2 := Finset.card_le_one.1 hS1 r0 hr0S r2 hr2S
  subst heq01; subst heq02
  have hr0_mem : r0 ∈ rbdsCycle6.red := hSR r0 hr0S
  have : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by simpa [rbdsCycle6] using hr0_mem
  rcases this with rfl | rfl | rfl <;> simp [rbdsCycle6] at hr0 hr1 hr2

/-- **Public disproof of the split-graph reduction claim at `arXiv:2201.03820`, `main.tex:1868`**:
there exists a connected `RBDS` NO-instance satisfying all standing and preprocessing hypotheses
whose `splitConstruction` is a split graph admitting both `EVC` and `ECVC` of size `|B| + k + 2`.
-/
theorem splitReduction_not_equivalent :
    ∃ x : RBDSInstance,
      x.toSimpleGraph.Connected ∧
      (∀ b ∈ x.blue, ∃ r ∈ x.red, (r, b) ∈ x.edges) ∧
      1 < x.blue.toFinset.card ∧
      0 < x.k ∧ x.k < x.blue.toFinset.card ∧
      (splitConstruction x).induced.IsSplit ∧
      x ∉ RBDS ∧
      HasEternalConnectedVertexCover (splitConstruction x).induced
        (x.blue.toFinset.card + x.k + 2) ∧
      HasEternalVertexCover (splitConstruction x).induced (x.blue.toFinset.card + x.k + 2) :=
  ⟨rbdsCycle6, rbdsCycle6_valid.1, rbdsCycle6_valid.2.1, rbdsCycle6_valid.2.2.1,
    rbdsCycle6_valid.2.2.2.1, rbdsCycle6_valid.2.2.2.2, splitConstruction_isSplit rbdsCycle6,
    rbdsCycle6_notMem_RBDS, (splitConstruction_always_yes rbdsCycle6).1,
    (splitConstruction_always_yes rbdsCycle6).2⟩

end SplitReductionRefutation

section SplitGraphCharacterization

variable {V : Type*}

/-- A finite split partition `(K, I)` of `G` whose clique part `K` is inclusion-maximal: no vertex
of the independent set `I` is adjacent to every vertex of `K`. -/
def IsMaximalSplitPartition (G : SimpleGraph V) (K I : Finset V) : Prop :=
  Disjoint K I ∧ (∀ v : V, v ∈ K ∨ v ∈ I) ∧ G.IsClique (K : Set V) ∧ G.IsIndepSet (I : Set V) ∧
    ∀ x ∈ I, ∃ u ∈ K, ¬G.Adj u x

/-- Unpacking characterization of `IsMaximalSplitPartition`. -/
theorem isMaximalSplitPartition_iff {G : SimpleGraph V} {K I : Finset V} :
    IsMaximalSplitPartition G K I ↔
      Disjoint K I ∧ (∀ v : V, v ∈ K ∨ v ∈ I) ∧ G.IsClique (K : Set V) ∧ G.IsIndepSet (I : Set V) ∧
        ∀ x ∈ I, ∃ u ∈ K, ¬G.Adj u x :=
  Iff.rfl

/-- Every finite split graph admits a maximal clique split partition. -/
theorem exists_isMaximalSplitPartition [Finite V] {G : SimpleGraph V} (h : G.IsSplit) :
    ∃ K I : Finset V, IsMaximalSplitPartition G K I := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨K0, I0, hpart⟩ := h
  have haux : ∀ n : ℕ, ∀ K I : Finset V, I.card = n →
      Disjoint K I → (∀ v : V, v ∈ K ∨ v ∈ I) → G.IsClique (K : Set V) → G.IsIndepSet (I : Set V) →
        ∃ K' I' : Finset V, IsMaximalSplitPartition G K' I' := by
    intro n
    induction n with
    | zero =>
      intro K I hcard hdisj hunion hK hI
      have hI0 : I = ∅ := Finset.card_eq_zero.1 hcard
      exact ⟨K, I, hdisj, hunion, hK, hI, fun x hx => False.elim (by simp [hI0] at hx)⟩
    | succ n ih =>
      intro K I hcard hdisj hunion hK hI
      by_cases hmax : ∀ x ∈ I, ∃ u ∈ K, ¬G.Adj u x
      · exact ⟨K, I, hdisj, hunion, hK, hI, hmax⟩
      · push Not at hmax
        obtain ⟨x, hxI, hxall⟩ := hmax
        refine ih (insert x K) (I.erase x) (by rw [Finset.card_erase_of_mem hxI, hcard]; rfl)
          ?_ ?_ ?_ ?_
        · rw [Finset.disjoint_left]
          intro v hvK hvI
          rcases Finset.mem_insert.1 hvK with rfl | hvK'
          · exact (Finset.mem_erase.1 hvI).1 rfl
          · exact Finset.disjoint_left.1 hdisj hvK' (Finset.mem_erase.1 hvI).2
        · intro v
          by_cases hvx : v = x
          · subst hvx; exact Or.inl (Finset.mem_insert_self _ _)
          · rcases hunion v with hvK | hvI
            · exact Or.inl (Finset.mem_insert_of_mem hvK)
            · exact Or.inr (Finset.mem_erase.2 ⟨hvx, hvI⟩)
        · intro a ha b hb hab
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haK <;>
            rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hbK
          · exact absurd rfl hab
          · exact (hxall b hbK).symm
          · exact hxall a haK
          · exact hK haK hbK hab
        · intro a ha b hb hab
          exact hI (Finset.mem_erase.1 (Finset.mem_coe.1 ha)).2
            (Finset.mem_erase.1 (Finset.mem_coe.1 hb)).2 hab
  refine haux I0.toFinset.card K0.toFinset I0.toFinset rfl ?_ ?_ ?_ ?_
  · rw [Finset.disjoint_left]
    intro v hvK hvI
    exact Set.disjoint_left.1 hpart.disjoint (Set.mem_toFinset.1 hvK) (Set.mem_toFinset.1 hvI)
  · intro v
    rcases hpart.mem_or_mem v with hv | hv
    · exact Or.inl (Set.mem_toFinset.2 hv)
    · exact Or.inr (Set.mem_toFinset.2 hv)
  · intro a ha b hb hab
    exact hpart.isClique (Set.mem_toFinset.1 ha) (Set.mem_toFinset.1 hb) hab
  · intro a ha b hb hab
    exact hpart.isIndepSet (Set.mem_toFinset.1 ha) (Set.mem_toFinset.1 hb) hab

/-- The exact tightness condition for `evc(G) = |K|` on a split graph with maximal clique split
partition `(K, I)` having at least one cross edge: either some clique vertex has no neighbor in
`I`, or every non-isolated `x ∈ I` has at least two neighbors in `K` and a private clique neighbor
`u ∈ K` whose only neighbor in `I` is `x`. -/
def SplitTight (G : SimpleGraph V) (K I : Finset V) : Prop :=
  (∃ u ∈ K, ∀ x ∈ I, ¬G.Adj u x) ∨
  (∀ x ∈ I, (∃ v ∈ K, G.Adj v x) →
    (∃ w₁ ∈ K, ∃ w₂ ∈ K, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂) ∧
    ∃ u ∈ K, ∀ y ∈ I, G.Adj u y ↔ y = x)

/-- Unpacking characterization of `SplitTight`. -/
theorem splitTight_iff {G : SimpleGraph V} {K I : Finset V} :
    SplitTight G K I ↔
      (∃ u ∈ K, ∀ x ∈ I, ¬G.Adj u x) ∨
      (∀ x ∈ I, (∃ v ∈ K, G.Adj v x) →
        (∃ w₁ ∈ K, ∃ w₂ ∈ K, w₁ ≠ w₂ ∧ G.Adj x w₁ ∧ G.Adj x w₂) ∧
        ∃ u ∈ K, ∀ y ∈ I, G.Adj u y ↔ y = x) :=
  Iff.rfl

private theorem clique_induce_connected {G : SimpleGraph V} {K : Finset V}
    (hK : G.IsClique (K : Set V)) (hne : K.Nonempty) :
    (G.induce (K : Set V)).Connected := by
  obtain ⟨w₀, hw₀⟩ := hne
  have : Nonempty (K : Set V) := ⟨⟨w₀, Finset.mem_coe.2 hw₀⟩⟩
  refine ⟨fun a b => ?_⟩
  by_cases hab : a = b
  · rw [hab]
  · have hadj : (G.induce (K : Set V)).Adj a b :=
      hK a.2 b.2 (fun h => hab (Subtype.ext h))
    exact hadj.reachable

private theorem splitGraph_hasECVC_of_tight {G : SimpleGraph V} {K I : Finset V}
    (hpart : IsMaximalSplitPartition G K I)
    (hcross : ∃ x ∈ I, ∃ u ∈ K, G.Adj u x)
    (htight : SplitTight G K I) :
    HasEternalConnectedVertexCover G K.card := by
  classical
  obtain ⟨hdisj, hunion, hK, hI, hmax⟩ := hpart
  have hK_ge2 : 2 ≤ K.card := by
    obtain ⟨x₀, hx₀I, u₀, hu₀K, hadj⟩ := hcross
    obtain ⟨w₀, hw₀K, hnot⟩ := hmax x₀ hx₀I
    have hne : u₀ ≠ w₀ := fun h => hnot (h ▸ hadj)
    have hsub : ({u₀, w₀} : Finset V) ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz1
      · exact hu₀K
      · exact Finset.mem_singleton.1 hz1 ▸ hw₀K
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  rcases htight with ⟨u₀, hu₀K, hu₀_free⟩ | hpriv
  · let K₀ := K.erase u₀
    have hK₀_card : K₀.card + 1 = K.card := by
      rw [Finset.card_erase_of_mem hu₀K]; omega
    have hK₀_vc : G.IsVertexCover (K₀ : Set V) := by
      intro a b hab
      rcases hunion a with haK | haI <;> rcases hunion b with hbK | hbI
      · by_cases hau : a = u₀
        · subst hau
          exact Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hab.ne', hbK⟩))
        · exact Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hau, haK⟩))
      · have hau : a ≠ u₀ := fun h => hu₀_free b hbI (h ▸ hab)
        exact Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hau, haK⟩))
      · have hbu : b ≠ u₀ := fun h => hu₀_free a haI (h ▸ hab.symm)
        exact Or.inr (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hbu, hbK⟩))
      · exact absurd hab (hI haI hbI hab.ne)
    have hK₀_ne : K₀.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨w₀, hw₀K₀⟩ := hK₀_ne
    have hK₀_cl : G.IsClique (K₀ : Set V) := fun a ha b hb hab =>
      hK (Finset.mem_erase.1 (Finset.mem_coe.1 ha)).2
        (Finset.mem_erase.1 (Finset.mem_coe.1 hb)).2 hab
    have hK₀_conn : (G.induce (K₀ : Set V)).Connected := clique_induce_connected hK₀_cl ⟨w₀, hw₀K₀⟩
    have hExt : ∃ y, y ∉ K₀ ∧ ∃ w ∈ K₀, G.Adj y w :=
      ⟨u₀, Finset.notMem_erase u₀ K, w₀, hw₀K₀,
        hK hu₀K (Finset.mem_erase.1 hw₀K₀).2 (Finset.mem_erase.1 hw₀K₀).1.symm⟩
    rw [← hK₀_card]
    exact hasEternalConnectedVertexCover_of_connected_vertexCover hK₀_vc hK₀_conn hExt
  · rw [hasEternalConnectedVertexCover_iff_exists_family]
    let isPriv (x u : V) : Prop := x ∈ I ∧ u ∈ K ∧ ∀ y ∈ I, G.Adj u y ↔ y = x
    let F : Set (Finset V) :=
      {S | S = K ∨ ∃ x u, isPriv x u ∧ S = insert x (K.erase u)}
    have hK_conn : (G.induce (K : Set V)).Connected :=
      clique_induce_connected hK (Finset.card_pos.1 (by omega))
    -- Prove one direction of defending from `Sx = insert x (K.erase u)` when `a ∈ Sx`, `b ∉ Sx`.
    have hdef_Sx : ∀ x u, isPriv x u → ∀ a b, G.Adj a b →
        a ∈ insert x (K.erase u) → b ∉ insert x (K.erase u) →
        ∃ S' ∈ F, IsGuardMove G (insert x (K.erase u)) S' a b := by
      intro x u ⟨hxI, huK, hux⟩ a b hab haS hbS
      set Sx := insert x (K.erase u)
      have hux_adj : G.Adj u x := (hux x hxI).2 rfl
      have hxK : x ∉ K := Finset.disjoint_right.1 hdisj hxI
      have hxSx : x ∈ Sx := Finset.mem_insert_self _ _
      have huSx : u ∉ Sx := by
        intro h; rcases Finset.mem_insert.1 h with h1 | h2
        · exact hxK (h1 ▸ huK)
        · exact (Finset.mem_erase.1 h2).1 rfl
      have hins_u : insert u (Sx.erase x) = K := by
        have hxnot : x ∉ K.erase u := fun h => hxK (Finset.mem_erase.1 h).2
        rw [Finset.erase_insert hxnot, Finset.insert_erase huK]
      by_cases hbu : b = u
      · subst hbu
        by_cases hax : a = x
        · subst hax
          refine ⟨K, Or.inl rfl, ?_⟩
          have hmv := isGuardMove_single hxSx huSx hab
          rwa [hins_u] at hmv
        · have haK : a ∈ K := (Finset.mem_erase.1 ((Finset.mem_insert.1 haS).resolve_left hax)).2
          refine ⟨K, Or.inl rfl, ?_⟩
          by_cases hxa : G.Adj x a
          · have hmv := isGuardMove_chain2 hxSx haS (Ne.symm hax) huSx hxa hab
            rwa [hins_u] at hmv
          · obtain ⟨⟨w₁, hw₁K, w₂, hw₂K, hw12, hxw1, hxw2⟩, -⟩ :=
              hpriv x hxI ⟨b, huK, hux_adj⟩
            have hw_ex : ∃ w' ∈ K, w' ≠ b ∧ w' ≠ a ∧ G.Adj x w' := by
              by_cases h1 : w₁ = b
              · subst h1
                exact ⟨w₂, hw₂K, hw12.symm, fun h => hxa (h ▸ hxw2), hxw2⟩
              · exact ⟨w₁, hw₁K, h1, fun h => hxa (h ▸ hxw1), hxw1⟩
            obtain ⟨w', hw'K, hw'u, hw'a, hxw'⟩ := hw_ex
            have hw'Sx : w' ∈ Sx := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hw'u, hw'K⟩)
            have hmv := isGuardMove_chain3 hxSx hw'Sx haS (fun h => hxK (h ▸ hw'K))
              (Ne.symm hax) hw'a huSx hxw' (hK hw'K haK hw'a) hab
            rwa [hins_u] at hmv
      · have hbK : b ∉ K := fun h => hbS (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbu, h⟩))
        have hbI : b ∈ I := (hunion b).resolve_left hbK
        have hbx : b ≠ x := fun h => hbS (h ▸ hxSx)
        have haK : a ∈ K := by
          rcases Finset.mem_insert.1 haS with rfl | haKu
          · exact absurd hab (hI hxI hbI hab.ne)
          · exact (Finset.mem_erase.1 haKu).2
        obtain ⟨-, u', hu'K, hu'b⟩ := hpriv b hbI ⟨a, haK, hab⟩
        have hu'u : u' ≠ u := by
          intro h; subst h
          exact hbx ((hux b hbI).1 ((hu'b b hbI).2 rfl))
        have hu'Sx : u' ∈ Sx := Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hu'u, hu'K⟩)
        have hu'x : u' ≠ x := fun h => hxK (h ▸ hu'K)
        have hres : insert b (insert u ((Sx.erase u').erase x)) = insert b (K.erase u') := by
          ext z
          simp only [Sx, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨hzx, hzu', rfl | ⟨hzu, hzK⟩⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨hu'u.symm, huK⟩
            · exact absurd rfl hzx
            · exact Or.inr ⟨hzu', hzK⟩
          · rintro (rfl | ⟨hzu', hzK⟩)
            · exact Or.inl rfl
            · by_cases hzu : z = u
              · subst hzu; exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨fun h => hxK (h ▸ hzK), hzu', Or.inr ⟨hzu, hzK⟩⟩)
        refine ⟨insert b (K.erase u'), Or.inr ⟨b, u', ⟨hbI, hu'K, hu'b⟩, rfl⟩, ?_⟩
        by_cases hau' : a = u'
        · subst hau'
          have hmv := isGuardMove_two_disj hu'Sx hxSx hu'x hbu hbS huSx hab hux_adj.symm
          rwa [hres] at hmv
        · have hax : a ≠ x := fun h => hxK (h ▸ haK)
          have hmv := isGuardMove_chain2_and_single hu'Sx haS hxSx (Ne.symm hau') hu'x hax
            hbS huSx hbu (hK hu'K haK (Ne.symm hau')) hab hux_adj.symm
          rwa [hres] at hmv
    refine ⟨F, isEternalConnectedVertexCoverFamily_iff.2
      ⟨isEternalVertexCoverFamily_iff.2 ⟨⟨K, Or.inl rfl⟩, ?_, ?_⟩, ?_⟩⟩
    · rintro S (rfl | ⟨x, u, ⟨hxI, huK, -⟩, rfl⟩)
      · exact le_rfl
      · have hxnot : x ∉ K.erase u := fun h =>
          Finset.disjoint_left.1 hdisj (Finset.mem_erase.1 h).2 hxI
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem huK]
        omega
    · rintro S (hSK | ⟨x, u, hpriv_xu, rfl⟩) a b hab
      · subst S
        by_cases haK : a ∈ K <;> by_cases hbK : b ∈ K
        · exact ⟨K, Or.inl rfl, isGuardMove_swap haK hbK hab⟩
        · have hbI : b ∈ I := (hunion b).resolve_left hbK
          obtain ⟨-, u', hu'K, hu'b⟩ := hpriv b hbI ⟨a, haK, hab⟩
          refine ⟨insert b (K.erase u'), Or.inr ⟨b, u', ⟨hbI, hu'K, hu'b⟩, rfl⟩, ?_⟩
          by_cases hau' : a = u'
          · subst hau'; exact isGuardMove_single hu'K hbK hab
          · exact isGuardMove_chain2 hu'K haK (Ne.symm hau') hbK (hK hu'K haK (Ne.symm hau')) hab
        · have haI : a ∈ I := (hunion a).resolve_left haK
          obtain ⟨-, u', hu'K, hu'a⟩ := hpriv a haI ⟨b, hbK, hab.symm⟩
          refine ⟨insert a (K.erase u'), Or.inr ⟨a, u', ⟨haI, hu'K, hu'a⟩, rfl⟩, ?_⟩
          by_cases hbu' : b = u'
          · subst hbu'; exact (isGuardMove_single hu'K haK hab.symm).symm_edge
          · exact (isGuardMove_chain2 hu'K hbK (Ne.symm hbu') haK
              (hK hu'K hbK (Ne.symm hbu')) hab.symm).symm_edge
        · exact absurd hab (hI ((hunion a).resolve_left haK) ((hunion b).resolve_left hbK) hab.ne)
      · by_cases haS : a ∈ insert x (K.erase u) <;> by_cases hbS : b ∈ insert x (K.erase u)
        · exact ⟨insert x (K.erase u), Or.inr ⟨x, u, hpriv_xu, rfl⟩, isGuardMove_swap haS hbS hab⟩
        · exact hdef_Sx x u hpriv_xu a b hab haS hbS
        · obtain ⟨S', hS'F, hmv⟩ := hdef_Sx x u hpriv_xu b a hab.symm hbS haS
          exact ⟨S', hS'F, hmv.symm_edge⟩
        · obtain ⟨hxI, huK, hux⟩ := hpriv_xu
          have ha_or_b : a ∈ insert x (K.erase u) ∨ b ∈ insert x (K.erase u) := by
            rcases hunion a with haK | haI <;> rcases hunion b with hbK | hbI
            · by_cases hau : a = u
              · subst hau
                exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hab.ne', hbK⟩))
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hau, haK⟩))
            · by_cases hau : a = u
              · subst hau; have := (hux b hbI).1 hab; subst this
                exact Or.inr (Finset.mem_insert_self _ _)
              · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hau, haK⟩))
            · by_cases hbu : b = u
              · subst hbu; have := (hux a haI).1 hab.symm; subst this
                exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hbu, hbK⟩))
            · exact absurd hab (hI haI hbI hab.ne)
          rcases ha_or_b with ha | hb
          · exact absurd ha haS
          · exact absurd hb hbS
    · rintro S (rfl | ⟨x, u, ⟨hxI, huK, hux⟩, rfl⟩)
      · exact hK_conn
      · obtain ⟨⟨w₁, hw₁K, w₂, hw₂K, hw12, hxw1, hxw2⟩, -⟩ :=
          hpriv x hxI ⟨u, huK, (hux x hxI).2 rfl⟩
        have hw_ex : ∃ w ∈ K.erase u, G.Adj x w := by
          by_cases h1 : w₁ = u
          · subst h1; exact ⟨w₂, Finset.mem_erase.2 ⟨hw12.symm, hw₂K⟩, hxw2⟩
          · exact ⟨w₁, Finset.mem_erase.2 ⟨h1, hw₁K⟩, hxw1⟩
        obtain ⟨w, hwKu, hxw⟩ := hw_ex
        have hwS : w ∈ ((insert x (K.erase u) : Finset V) : Set V) :=
          Finset.mem_coe.2 (Finset.mem_insert_of_mem hwKu)
        have hreach : ∀ z : ((insert x (K.erase u) : Finset V) : Set V),
            (G.induce ((insert x (K.erase u) : Finset V) : Set V)).Reachable z ⟨w, hwS⟩ := by
          intro z
          rcases Finset.mem_insert.1 (Finset.mem_coe.1 z.2) with hzx | hzKu
          · exact (show (G.induce _).Adj z ⟨w, hwS⟩ by
              change G.Adj z.1 w; rw [hzx]; exact hxw).reachable
          · by_cases hzw : z.1 = w
            · rw [show z = ⟨w, hwS⟩ from Subtype.ext hzw]
            · exact (show (G.induce _).Adj z ⟨w, hwS⟩ from
                hK (Finset.mem_erase.1 hzKu).2 (Finset.mem_erase.1 hwKu).2 hzw).reachable
        have : Nonempty ((insert x (K.erase u) : Finset V) : Set V) := ⟨⟨w, hwS⟩⟩
        exact ⟨fun a b => (hreach a).trans (hreach b).symm⟩

private theorem splitGraph_tight_of_hasEVC {G : SimpleGraph V} {K I : Finset V}
    (hpart : IsMaximalSplitPartition G K I)
    (hEVC : HasEternalVertexCover G K.card) :
    SplitTight G K I := by
  classical
  obtain ⟨hdisj, hunion, hK, hI, hmax⟩ := hpart
  by_cases ha : ∃ u ∈ K, ∀ x ∈ I, ¬G.Adj u x
  · exact Or.inl ha
  · right
    push Not at ha
    obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 hEVC
    have hmem_I_struct : ∀ S ∈ F, ∀ x ∈ I, x ∈ S →
        ∃ u ∈ K, u ∉ S ∧ (∀ y ∈ I, G.Adj u y ↔ y = x) ∧ S = insert x (K.erase u) := by
      intro S hSF x hxI hxS
      have hvc := hF.isVertexCover hSF
      have hcard := hF.card_le hSF
      have hxK : x ∉ K := Finset.disjoint_right.1 hdisj hxI
      have hnot_sub : ¬K ⊆ S := by
        intro hsub
        have hsub' : insert x K ⊆ S := Finset.insert_subset_iff.2 ⟨hxS, hsub⟩
        have := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hxK] at this
        omega
      obtain ⟨u, huK, huS⟩ := Finset.not_subset.1 hnot_sub
      have hKu_sub : K.erase u ⊆ S := by
        intro w hw
        obtain ⟨hwu, hwK⟩ := Finset.mem_erase.1 hw
        exact (hvc (hK hwK huK hwu)).resolve_right huS
      have hins_sub : insert x (K.erase u) ⊆ S := Finset.insert_subset_iff.2 ⟨hxS, hKu_sub⟩
      have hxnot : x ∉ K.erase u := fun h => hxK (Finset.mem_erase.1 h).2
      have hSeq : S = insert x (K.erase u) := by
        refine (Finset.eq_of_subset_of_card_le hins_sub ?_).symm
        rw [Finset.card_insert_of_notMem hxnot, Finset.card_erase_of_mem huK]
        have hu_pos : 1 ≤ K.card := Finset.card_pos.2 ⟨u, huK⟩
        omega
      refine ⟨u, huK, huS, fun y hyI => ?_, hSeq⟩
      constructor
      · intro huy
        have hyS : y ∈ S := (hvc huy).resolve_left huS
        rw [hSeq] at hyS
        rcases Finset.mem_insert.1 hyS with rfl | hyKu
        · rfl
        · exact absurd (Finset.mem_erase.1 hyKu).2 (Finset.disjoint_right.1 hdisj hyI)
      · rintro rfl
        obtain ⟨y₀, hy₀I, huy₀⟩ := ha u huK
        have hy₀S : y₀ ∈ S := (hvc huy₀).resolve_left huS
        rw [hSeq] at hy₀S
        rcases Finset.mem_insert.1 hy₀S with rfl | hy₀Ku
        · exact huy₀
        · exact absurd (Finset.mem_erase.1 hy₀Ku).2 (Finset.disjoint_right.1 hdisj hy₀I)
    intro x hxI ⟨v₀, hv₀K, hv₀x⟩
    obtain ⟨S₀, hS₀F⟩ := hF.nonempty
    have hex_S1 : ∃ S₁ ∈ F, x ∈ S₁ := by
      by_cases hxS0 : x ∈ S₀
      · exact ⟨S₀, hS₀F, hxS0⟩
      · obtain ⟨S₁, hS₁F, hmv⟩ := hF.defend hS₀F hv₀x
        exact ⟨S₁, hS₁F, hmv.dest_mem_of_notMem hxS0⟩
    obtain ⟨S₁, hS₁F, hxS1⟩ := hex_S1
    obtain ⟨u, huK, huS1, hux, hS1_eq⟩ := hmem_I_struct S₁ hS₁F x hxI hxS1
    refine ⟨?_, u, huK, hux⟩
    by_contra hlt2
    push Not at hlt2
    have huniq : ∀ w ∈ K, G.Adj x w → w = u := by
      intro w hwK hxw
      by_contra hwu
      exact hlt2 u huK w hwK (Ne.symm hwu) ((hux x hxI).2 rfl).symm hxw
    obtain ⟨w, hwK, hnot_wx⟩ := hmax x hxI
    have hwu : w ≠ u := fun h => hnot_wx (h ▸ (hux x hxI).2 rfl)
    have hwS1 : w ∈ S₁ := hS1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hwu, hwK⟩)
    obtain ⟨S₂, hS₂F, hmv⟩ := hF.defend hS₁F (hK hwK huK hwu)
    have huS2 : u ∈ S₂ := hmv.dest_mem_of_notMem huS1
    obtain ⟨f, hmove, g, hg⟩ := isGuardMove_iff.1 hmv
    have hgw : (g : V) = w ∧ (f g : V) = u := by
      rcases hg with h1 | ⟨hgu, -⟩
      · exact h1
      · exact absurd (hgu ▸ g.2) huS1
    have hfx_eq : (f ⟨x, hxS1⟩ : V) = x := by
      rcases hmove ⟨x, hxS1⟩ with heq | hadj
      · exact heq
      · have hfxK : (f ⟨x, hxS1⟩ : V) ∈ K := by
          rcases hunion (f ⟨x, hxS1⟩ : V) with h | h
          · exact h
          · exact absurd hadj (hI hxI h hadj.ne)
        have hfxu : (f ⟨x, hxS1⟩ : V) = u := huniq _ hfxK hadj
        have hEq : f ⟨x, hxS1⟩ = f g := Subtype.ext (hfxu.trans hgw.2.symm)
        have hxw : x = w := (congrArg Subtype.val (f.injective hEq)).trans hgw.1
        exact absurd (hxw ▸ hwK) (Finset.disjoint_right.1 hdisj hxI)
    have hxS2 : x ∈ S₂ := hfx_eq ▸ (f ⟨x, hxS1⟩).2
    obtain ⟨u', hu'K, hu'S2, hu'x, -⟩ := hmem_I_struct S₂ hS₂F x hxI hxS2
    have hu'_eq : u' = u := huniq u' hu'K ((hu'x x hxI).2 rfl).symm
    exact hu'S2 (hu'_eq ▸ huS2)

private theorem card_le_of_hasEVC_cross {G : SimpleGraph V} {K I : Finset V}
    (hpart : IsMaximalSplitPartition G K I)
    (hcross : ∃ x ∈ I, ∃ u ∈ K, G.Adj u x) {k : ℕ}
    (hEVC : HasEternalVertexCover G k) : K.card ≤ k := by
  classical
  obtain ⟨hdisj, _, hK, _, hmax⟩ := hpart
  have hK_ge2 : 2 ≤ K.card := by
    obtain ⟨x₀, hx₀I, u₀, hu₀K, hadj⟩ := hcross
    obtain ⟨w₀, hw₀K, hnot⟩ := hmax x₀ hx₀I
    have hne : u₀ ≠ w₀ := fun h => hnot (h ▸ hadj)
    have hsub : ({u₀, w₀} : Finset V) ⊆ K := by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz1
      · exact hu₀K
      · exact Finset.mem_singleton.1 hz1 ▸ hw₀K
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at this
  by_contra hlt
  have hk_le : k ≤ K.card - 1 := by omega
  obtain ⟨F, hF⟩ := hasEternalVertexCover_iff_exists_family.1 hEVC
  obtain ⟨S₀, hS₀F⟩ := hF.nonempty
  have hno_I : ∀ S ∈ F, ∀ x ∈ I, x ∉ S := by
    intro S hSF x hxI hxS
    have hvc := hF.isVertexCover hSF
    have hcard : S.card ≤ K.card - 1 := (hF.card_le hSF).trans hk_le
    have hSpos : 1 ≤ S.card := Finset.card_pos.2 ⟨x, hxS⟩
    have hxK : x ∉ K := Finset.disjoint_right.1 hdisj hxI
    have hsub : (S ∩ K) ⊆ S.erase x := by
      intro z hz
      exact Finset.mem_erase.2 ⟨fun h => hxK (h ▸ (Finset.mem_inter.1 hz).2),
        (Finset.mem_inter.1 hz).1⟩
    have hinter_le : (S ∩ K).card ≤ K.card - 2 := by
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxS] at h1
      omega
    have hsdiff_ge : 2 ≤ (K \ S).card := by
      have h1 := Finset.card_sdiff_add_card_inter K S
      rw [Finset.inter_comm] at h1
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (K \ S).card by omega)
    obtain ⟨haK, haS⟩ := Finset.mem_sdiff.1 ha
    obtain ⟨hbK, hbS⟩ := Finset.mem_sdiff.1 hb
    rcases hvc (hK haK hbK hab) with h1 | h2
    · exact haS h1
    · exact hbS h2
  obtain ⟨x₀, hx₀I, u₀, hu₀K, hadj⟩ := hcross
  have hx₀not : x₀ ∉ S₀ := hno_I S₀ hS₀F x₀ hx₀I
  obtain ⟨S₁, hS₁F, hmv⟩ := hF.defend hS₀F hadj
  exact hno_I S₁ hS₁F x₀ hx₀I (hmv.dest_mem_of_notMem hx₀not)

/-- **Exact characterization of `HasEternalVertexCover` on all finite split graphs**: given a
maximal clique split partition `(K, I)`, if no vertex of `I` has a neighbor in `K` then
`evc(G) = |K| - 1`; otherwise `evc(G) = |K|` iff `SplitTight G K I`, else `evc(G) = |K| + 1`. -/
theorem hasEternalVertexCover_splitGraph_iff [Finite V] {G : SimpleGraph V} {K I : Finset V}
    (hpart : IsMaximalSplitPartition G K I) {k : ℕ} :
    HasEternalVertexCover G k ↔
      ((∃ x ∈ I, ∃ u ∈ K, G.Adj u x) ∧
        ((SplitTight G K I ∧ K.card ≤ k) ∨ (¬SplitTight G K I ∧ K.card + 1 ≤ k))) ∨
      ((¬∃ x ∈ I, ∃ u ∈ K, G.Adj u x) ∧ K.card - 1 ≤ k) := by
  classical
  obtain ⟨hdisj, hunion, hK, hI, hmax⟩ := hpart
  by_cases hcross : ∃ x ∈ I, ∃ u ∈ K, G.Adj u x
  · constructor
    · intro hEVC
      left
      refine ⟨hcross, ?_⟩
      by_cases ht : SplitTight G K I
      · exact Or.inl ⟨ht, card_le_of_hasEVC_cross ⟨hdisj, hunion, hK, hI, hmax⟩ hcross hEVC⟩
      · right
        refine ⟨ht, ?_⟩
        have hge := card_le_of_hasEVC_cross ⟨hdisj, hunion, hK, hI, hmax⟩ hcross hEVC
        by_contra hlt
        have hk_eq : k = K.card := by omega
        exact ht (splitGraph_tight_of_hasEVC ⟨hdisj, hunion, hK, hI, hmax⟩ (hk_eq ▸ hEVC))
    · rintro (⟨-, ⟨ht, hle⟩ | ⟨-, hle⟩⟩ | ⟨hnc, -⟩)
      · exact (splitGraph_hasECVC_of_tight ⟨hdisj, hunion, hK, hI, hmax⟩ hcross
          ht).hasEternalVertexCover.mono hle
      · obtain ⟨x₀, hx₀I, u₀, hu₀K, hadj⟩ := hcross
        have hK_vc : G.IsVertexCover (K : Set V) := by
          intro a b hab
          rcases hunion a with haK | haI
          · exact Or.inl haK
          · rcases hunion b with hbK | hbI
            · exact Or.inr hbK
            · exact absurd hab (hI haI hbI hab.ne)
        have hK_conn : (G.induce (K : Set V)).Connected := clique_induce_connected hK ⟨u₀, hu₀K⟩
        have hExt : ∃ y, y ∉ K ∧ ∃ w ∈ K, G.Adj y w :=
          ⟨x₀, Finset.disjoint_right.1 hdisj hx₀I, u₀, hu₀K, hadj.symm⟩
        exact (hasEternalConnectedVertexCover_of_connected_vertexCover hK_vc hK_conn
          hExt).hasEternalVertexCover.mono hle
      · exact absurd hcross hnc
  · have hnocross : ∀ a ∈ K, ∀ b ∈ I, ¬G.Adj a b :=
      fun a ha b hb hadj => hcross ⟨b, hb, a, ha, hadj⟩
    have hK_top : G.induce (K : Set V) = ⊤ := by
      ext a b
      simp only [SimpleGraph.induce_adj, SimpleGraph.top_adj, ne_eq]
      exact ⟨fun h => fun heq => h.ne (congrArg Subtype.val heq),
        fun h => hK a.2 b.2 (fun heq => h (Subtype.ext heq))⟩
    have hI_bot : G.induce (I : Set V) = ⊥ := by
      ext a b
      simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      intro h; exact hI a.2 b.2 h.ne h
    have hevc_le : evc G ≤ K.card - 1 := by
      have hsum := evc_le_sum_of_no_cross_edges hdisj hunion hnocross
      rw [hK_top, hI_bot, evc_top, evc_bot, Nat.add_zero] at hsum
      simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hsum
    have hge : K.card - 1 ≤ evc G := by
      have hm : K.card - 1 ≤ mvc G := by
        obtain ⟨S, hS_vc, hS_card⟩ := exists_vertexCover_card_eq_mvc G
        rw [← hS_card]
        by_contra hlt
        have hsdiff : 2 ≤ (K \ S).card := by
          have h1 := Finset.card_sdiff_add_card_inter K S
          have h2 : (K ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (K \ S).card by omega)
        rcases hS_vc (hK (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1 hab) with h1 | h2
        · exact (Finset.mem_sdiff.1 ha).2 h1
        · exact (Finset.mem_sdiff.1 hb).2 h2
      exact hm.trans (mvc_le_evc G)
    have hevc_eq : evc G = K.card - 1 := le_antisymm hevc_le hge
    constructor
    · intro hEVC
      exact Or.inr ⟨hcross, hevc_eq ▸ evc_le_iff.2 hEVC⟩
    · rintro (⟨hc, -⟩ | ⟨-, hle⟩)
      · exact absurd hc hcross
      · exact evc_le_iff.1 (hevc_eq.symm ▸ hle)

/-- **Exact characterization of `HasEternalConnectedVertexCover` on all finite split graphs**:
identical to `HasEternalVertexCover` whenever there is at least one cross edge, and otherwise
requires `Nonempty V`, `1 ≤ k`, and `|K| - 1 ≤ k`. -/
theorem hasEternalConnectedVertexCover_splitGraph_iff [Finite V] {G : SimpleGraph V}
    {K I : Finset V} (hpart : IsMaximalSplitPartition G K I) {k : ℕ} :
    HasEternalConnectedVertexCover G k ↔
      ((∃ x ∈ I, ∃ u ∈ K, G.Adj u x) ∧
        ((SplitTight G K I ∧ K.card ≤ k) ∨ (¬SplitTight G K I ∧ K.card + 1 ≤ k))) ∨
      ((¬∃ x ∈ I, ∃ u ∈ K, G.Adj u x) ∧ Nonempty V ∧ 1 ≤ k ∧ K.card - 1 ≤ k) := by
  classical
  obtain ⟨hdisj, hunion, hK, hI, hmax⟩ := hpart
  by_cases hcross : ∃ x ∈ I, ∃ u ∈ K, G.Adj u x
  · constructor
    · intro hECVC
      rcases (hasEternalVertexCover_splitGraph_iff ⟨hdisj, hunion, hK, hI, hmax⟩).1
          hECVC.hasEternalVertexCover with h1 | ⟨hnc, -⟩
      · exact Or.inl h1
      · exact absurd hcross hnc
    · rintro (⟨-, ⟨ht, hle⟩ | ⟨-, hle⟩⟩ | ⟨hnc, -⟩)
      · exact (splitGraph_hasECVC_of_tight ⟨hdisj, hunion, hK, hI, hmax⟩ hcross ht).mono hle
      · obtain ⟨x₀, hx₀I, u₀, hu₀K, hadj⟩ := hcross
        have hK_vc : G.IsVertexCover (K : Set V) := by
          intro a b hab
          rcases hunion a with haK | haI
          · exact Or.inl haK
          · rcases hunion b with hbK | hbI
            · exact Or.inr hbK
            · exact absurd hab (hI haI hbI hab.ne)
        have hK_conn : (G.induce (K : Set V)).Connected := clique_induce_connected hK ⟨u₀, hu₀K⟩
        have hExt : ∃ y, y ∉ K ∧ ∃ w ∈ K, G.Adj y w :=
          ⟨x₀, Finset.disjoint_right.1 hdisj hx₀I, u₀, hu₀K, hadj.symm⟩
        exact (hasEternalConnectedVertexCover_of_connected_vertexCover hK_vc hK_conn hExt).mono hle
      · exact absurd hcross hnc
  · constructor
    · intro hECVC
      obtain ⟨F, hF⟩ := hasEternalConnectedVertexCover_iff_exists_family.1 hECVC
      obtain ⟨hFEVC, hconn⟩ := isEternalConnectedVertexCoverFamily_iff.1 hF
      obtain ⟨S₀, hS₀F⟩ := hFEVC.nonempty
      obtain ⟨⟨v₀, hv₀S₀⟩⟩ := (hconn S₀ hS₀F).nonempty
      have hk1 : 1 ≤ k :=
        Nat.lt_of_lt_of_le (Finset.card_pos.2 ⟨v₀, hv₀S₀⟩) (hFEVC.card_le hS₀F)
      have hkle : K.card - 1 ≤ k := by
        rcases (hasEternalVertexCover_splitGraph_iff ⟨hdisj, hunion, hK, hI, hmax⟩).1
            hECVC.hasEternalVertexCover with ⟨hc, -⟩ | ⟨-, hle⟩
        · exact absurd hc hcross
        · exact hle
      exact Or.inr ⟨hcross, ⟨v₀⟩, hk1, hkle⟩
    · rintro (⟨hc, -⟩ | ⟨-, ⟨v₀⟩, hk1, hkle⟩)
      · exact absurd hc hcross
      · rw [hasEternalConnectedVertexCover_iff_exists_family]
        by_cases hK2 : 2 ≤ K.card
        · let F : Set (Finset V) := {S | ∃ u ∈ K, S = K.erase u}
          obtain ⟨u₀, hu₀K⟩ := Finset.card_pos.1 (show 0 < K.card by omega)
          refine ⟨F, isEternalConnectedVertexCoverFamily_iff.2
            ⟨isEternalVertexCoverFamily_iff.2 ⟨⟨K.erase u₀, u₀, hu₀K, rfl⟩, ?_, ?_⟩, ?_⟩⟩
          · rintro _ ⟨u, huK, rfl⟩
            rw [Finset.card_erase_of_mem huK]; exact hkle
          · rintro _ ⟨u, huK, rfl⟩ a b hab
            have haK : a ∈ K := by
              rcases hunion a with h | haI
              · exact h
              · rcases hunion b with hbK | hbI
                · exact absurd ⟨a, haI, b, hbK, hab.symm⟩ hcross
                · exact absurd hab (hI haI hbI hab.ne)
            have hbK : b ∈ K := by
              rcases hunion b with h | hbI
              · exact h
              · exact absurd ⟨b, hbI, a, haK, hab⟩ hcross
            by_cases hau : a = u
            · subst hau
              refine ⟨K.erase b, ⟨b, hbK, rfl⟩, ?_⟩
              have hmv := isGuardMove_single (Finset.mem_erase.2 ⟨hab.ne', hbK⟩)
                (Finset.notMem_erase a K) hab.symm
              have heq : insert a ((K.erase a).erase b) = K.erase b := by
                ext z; simp only [Finset.mem_insert, Finset.mem_erase]
                by_cases hza : z = a
                · subst hza; simp [hab.ne, haK]
                · simp [hza]
              rw [heq] at hmv; exact hmv.symm_edge
            · by_cases hbu : b = u
              · subst hbu
                refine ⟨K.erase a, ⟨a, haK, rfl⟩, ?_⟩
                have hmv := isGuardMove_single (Finset.mem_erase.2 ⟨hau, haK⟩)
                  (Finset.notMem_erase b K) hab
                have heq : insert b ((K.erase b).erase a) = K.erase a := by
                  ext z; simp only [Finset.mem_insert, Finset.mem_erase]
                  by_cases hzb : z = b
                  · subst hzb; simp [hab.ne', hbK]
                  · simp [hzb]
                rwa [heq] at hmv
              · exact ⟨K.erase u, ⟨u, huK, rfl⟩,
                  isGuardMove_swap (Finset.mem_erase.2 ⟨hau, haK⟩)
                    (Finset.mem_erase.2 ⟨hbu, hbK⟩) hab⟩
          · rintro _ ⟨u, huK, rfl⟩
            have hne : (K.erase u).Nonempty :=
              Finset.card_pos.1 (by rw [Finset.card_erase_of_mem huK]; omega)
            have hcl : G.IsClique ((K.erase u : Finset V) : Set V) := fun a ha b hb hab =>
              hK (Finset.mem_erase.1 (Finset.mem_coe.1 ha)).2
                (Finset.mem_erase.1 (Finset.mem_coe.1 hb)).2 hab
            exact clique_induce_connected hcl hne
        · have hno_edge : ∀ a b : V, ¬G.Adj a b := by
            intro a b hab
            rcases hunion a with haK | haI <;> rcases hunion b with hbK | hbI
            · have hne : a ≠ b := hab.ne
              have hsub : ({a, b} : Finset V) ⊆ K := by
                intro z hz
                rcases Finset.mem_insert.1 hz with rfl | hz1
                · exact haK
                · exact Finset.mem_singleton.1 hz1 ▸ hbK
              have := Finset.card_le_card hsub
              rw [Finset.card_pair hne] at this; omega
            · exact hcross ⟨b, hbI, a, haK, hab⟩
            · exact hcross ⟨a, haI, b, hbK, hab.symm⟩
            · exact hI haI hbI hab.ne hab
          refine ⟨{({v₀} : Finset V)}, isEternalConnectedVertexCoverFamily_iff.2
            ⟨isEternalVertexCoverFamily_iff.2 ⟨⟨{v₀}, rfl⟩, ?_, ?_⟩, ?_⟩⟩
          · rintro _ rfl; simpa using hk1
          · rintro _ rfl a b hab; exact absurd hab (hno_edge a b)
          · rintro _ rfl
            have : Nonempty (({v₀} : Finset V) : Set V) := ⟨⟨v₀, by simp⟩⟩
            refine ⟨fun a b => ?_⟩
            have ha : a.1 = v₀ := by simpa using a.2
            have hb : b.1 = v₀ := by simpa using b.2
            rw [show a = b from Subtype.ext (ha.trans hb.symm)]

end SplitGraphCharacterization

end Papers.arxiv_2201_03820
