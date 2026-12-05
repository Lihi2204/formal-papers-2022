module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Lucena, "Loss Functions for
   Classification using Structured Entropy", arXiv:2206.07122 (v1),
   https://arxiv.org/abs/2206.07122. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07122.StructuredEntropy
public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Order.Partition.Coarsening
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Graphical Structures and Variable Random Partitions

Formalization of graphical structures, spanning-tree edge-deletion partitions into connected vertex
sets, and variable random partitions from Section 4.3 of Brian Lucena, *"Loss Functions for
Classification using Structured
Entropy"* (`arXiv:2206.07122v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- Connected-component partitions: `connectedComponentPartition`,
  `mem_part_connectedComponentPartition_iff`, `connectedComponentPartition_part_eq_iff`,
  `connectedComponentPartitionEquiv`, `ncard_parts_connectedComponentPartition`,
  `card_parts_connectedComponentPartition`, `isConnectedSet_of_mem_connectedComponentPartition`,
  `isConnectedSet_of_mem_connectedComponentPartition_le`.
- Spanning-tree `(m - 1)`-edge deletion: `card_parts_deleteEdges_spanningTree`,
  `isConnectedSet_of_mem_deleteEdges_spanningTree`,
  `mem_connectedSets_of_mem_deleteEdges_spanningTree`,
  `exists_deleteEdges_spanningTree_partition`.
- Variable random partitions: `varRandomPartition`, `varRandomPartition_apply`,
  `support_varRandomPartition_subset`, `isConnectedSet_of_mem_support_varRandomPartition`.
- Concrete 12-month graphical witness: `cycle12ThreeCutEdges`, `cycle12VarPartition`,
  `card_parts_cycle12VarPartition`, `isConnectedSet_of_mem_cycle12VarPartition`,
  `isConnectedSet_of_mem_support_varRandomPartition_cycle12`.

## Source correspondence

Corresponds to Section 4.3 of
`arXiv:2206.07122v1`:
- Spanning-tree edge deletion into `m` connected vertex sets: `connectedComponentPartition`,
  `card_parts_deleteEdges_spanningTree`, `exists_deleteEdges_spanningTree_partition`.
- Variable random partition mixing `⊥` with a sampled connected partition `S₁`:
  `varRandomPartition`, `isConnectedSet_of_mem_support_varRandomPartition`, `cycle12VarPartition`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal NNReal
open PaperLib.SimpleGraph

namespace Papers.arxiv_2206_07122

section GraphicalStructure

noncomputable section

section ConnectedPartitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite partition of `Finset.univ : Finset V` into the connected components of a simple
graph `H : SimpleGraph V`. -/
def connectedComponentPartition (H : SimpleGraph V) : Finpartition (Finset.univ : Finset V) := by
  classical
  exact Finpartition.ofSetoid H.reachableSetoid

/-- Definitional unfolding of `connectedComponentPartition`. -/
lemma connectedComponentPartition_def (H : SimpleGraph V) :
    connectedComponentPartition H =
      @Finpartition.ofSetoid V _ _ H.reachableSetoid (Classical.decRel _) := by
  classical
  rfl

/-- Membership characterization for the block of `connectedComponentPartition H` containing `u`. -/
@[simp, grind =]
theorem mem_part_connectedComponentPartition_iff (H : SimpleGraph V) {u v : V} :
    v ∈ (connectedComponentPartition H).part u ↔ H.Reachable u v := by
  classical
  rw [connectedComponentPartition_def, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

/-- Two vertices `u` and `v` lie in the same block of `connectedComponentPartition H` if and only
if they are reachable in `H`. -/
theorem connectedComponentPartition_part_eq_iff (H : SimpleGraph V) {u v : V} :
    (connectedComponentPartition H).part u = (connectedComponentPartition H).part v ↔
      H.Reachable u v := by
  constructor
  · intro heq
    have hv : v ∈ (connectedComponentPartition H).part u := by
      rw [heq]
      exact (connectedComponentPartition H).mem_part (Finset.mem_univ v)
    exact (mem_part_connectedComponentPartition_iff H).mp hv
  · intro huv
    ext w
    simp only [mem_part_connectedComponentPartition_iff]
    exact ⟨fun huw ↦ huv.symm.trans huw, fun hvw ↦ huv.trans hvw⟩

/-- Canonical bijection between the connected components `H.ConnectedComponent` and the blocks
`(connectedComponentPartition H).parts`. -/
def connectedComponentPartitionEquiv (H : SimpleGraph V) :
    H.ConnectedComponent ≃ (connectedComponentPartition H).parts where
  toFun := Quot.lift
    (fun u ↦ ⟨(connectedComponentPartition H).part u,
      (connectedComponentPartition H).part_mem.mpr (Finset.mem_univ u)⟩)
    (fun _ _ huv ↦ Subtype.ext ((connectedComponentPartition_part_eq_iff H).mpr huv))
  invFun B :=
    H.connectedComponentMk ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose
  left_inv c := by
    refine c.ind fun u ↦ ?_
    let B : (connectedComponentPartition H).parts :=
      ⟨(connectedComponentPartition H).part u,
        (connectedComponentPartition H).part_mem.mpr (Finset.mem_univ u)⟩
    have hv : ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose ∈ B.1 :=
      ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose_spec
    have hreach : H.Reachable u
        ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose :=
      (mem_part_connectedComponentPartition_iff H).mp hv
    exact (SimpleGraph.ConnectedComponent.eq.mpr hreach).symm
  right_inv B := by
    have hv : ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose ∈ B.1 :=
      ((connectedComponentPartition H).nonempty_of_mem_parts B.2).choose_spec
    exact Subtype.ext ((connectedComponentPartition H).part_eq_of_mem B.2 hv)

/-- The number of parts of `connectedComponentPartition H` equals `Nat.card H.ConnectedComponent`.
-/
theorem ncard_parts_connectedComponentPartition (H : SimpleGraph V) :
    (connectedComponentPartition H).parts.card = Nat.card H.ConnectedComponent := by
  rw [← Fintype.card_coe (connectedComponentPartition H).parts, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (connectedComponentPartitionEquiv H)).symm

/-- The number of parts of `connectedComponentPartition H` equals
`Fintype.card H.ConnectedComponent`. -/
theorem card_parts_connectedComponentPartition (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] :
    (connectedComponentPartition H).parts.card = Fintype.card H.ConnectedComponent := by
  rw [ncard_parts_connectedComponentPartition, Nat.card_eq_fintype_card]

/-- Every block `B` of `connectedComponentPartition H` is a connected vertex set in `H`. -/
theorem isConnectedSet_of_mem_connectedComponentPartition (H : SimpleGraph V)
    {B : Finset V} (hB : B ∈ (connectedComponentPartition H).parts) :
    IsConnectedSet H (B : Set V) := by
  obtain ⟨u, hu⟩ := (connectedComponentPartition H).nonempty_of_mem_parts hB
  have hB_eq : (B : Set V) = (H.connectedComponentMk u).supp := by
    ext v
    rw [Finset.mem_coe, ← (connectedComponentPartition H).part_eq_of_mem hB hu,
      mem_part_connectedComponentPartition_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, SimpleGraph.reachable_comm]
  rw [isConnectedSet_def, hB_eq]
  exact (H.connectedComponentMk u).connected_toSimpleGraph

/-- If `H ≤ G`, then every block `B` of `connectedComponentPartition H` is a connected vertex
set in `G`. -/
theorem isConnectedSet_of_mem_connectedComponentPartition_le {G H : SimpleGraph V}
    (hle : H ≤ G) {B : Finset V} (hB : B ∈ (connectedComponentPartition H).parts) :
    IsConnectedSet G (B : Set V) :=
  (isConnectedSet_of_mem_connectedComponentPartition H hB).mono hle

/-- Removing `m - 1` edges `E ⊆ T.edgeFinset` (`1 ≤ m`) from a spanning tree `T` produces a
graph whose connected component partition has exactly `m` blocks. -/
theorem card_parts_deleteEdges_spanningTree {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {m : ℕ} (hm₁ : 1 ≤ m) {E : Finset (Sym2 V)}
    (hET : E ⊆ T.edgeFinset) (hE : E.card = m - 1) :
    (connectedComponentPartition (T.deleteEdges (E : Set (Sym2 V)))).parts.card = m := by
  classical
  let T' := T.deleteEdges (E : Set (Sym2 V))
  have hT'_acyc : T'.IsAcyclic := hT.isAcyclic.anti (T.deleteEdges_le _)
  have hncard := hT'_acyc.ncard_edgeSet_add_card_connectedComponent
  have hT_edges : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hT'_edges : T'.edgeSet.ncard = T.edgeFinset.card - E.card := by
    rw [Set.ncard_eq_toFinset_card']
    change T'.edgeFinset.card = T.edgeFinset.card - E.card
    rw [T.edgeFinset_deleteEdges E, Finset.card_sdiff_of_subset hET]
  have hE_le : E.card ≤ T.edgeFinset.card := Finset.card_le_card hET
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  rw [ncard_parts_connectedComponentPartition]
  have hsum : (T.edgeFinset.card - E.card) + Nat.card T'.ConnectedComponent = Fintype.card V := by
    calc (T.edgeFinset.card - E.card) + Nat.card T'.ConnectedComponent
        = T'.edgeSet.ncard + Nat.card T'.ConnectedComponent := by rw [hT'_edges]
      _ = Nat.card V := hncard
      _ = Fintype.card V := hcardV
  have hsum' : (T.edgeFinset.card - (m - 1)) + Nat.card T'.ConnectedComponent =
      T.edgeFinset.card + 1 := by
    rw [← hE, hsum, hT_edges]
  have hm_le : m - 1 ≤ T.edgeFinset.card := by omega
  change Nat.card T'.ConnectedComponent = m
  omega

/-- Every block of `connectedComponentPartition (T.deleteEdges (E : Set (Sym2 V)))` for a
spanning tree `T ≤ G` is a connected vertex set of `G`. -/
theorem isConnectedSet_of_mem_deleteEdges_spanningTree {G T : SimpleGraph V} (hTG : T ≤ G)
    (E : Set (Sym2 V)) {B : Finset V}
    (hB : B ∈ (connectedComponentPartition (T.deleteEdges E)).parts) :
    IsConnectedSet G (B : Set V) :=
  isConnectedSet_of_mem_connectedComponentPartition_le ((T.deleteEdges_le E).trans hTG) hB

/-- Every block of `connectedComponentPartition (T.deleteEdges (E : Set (Sym2 V)))` for a
spanning tree `T ≤ G` belongs to `G.connectedSets`. -/
theorem mem_connectedSets_of_mem_deleteEdges_spanningTree {G T : SimpleGraph V} (hTG : T ≤ G)
    (E : Set (Sym2 V)) {B : Finset V}
    (hB : B ∈ (connectedComponentPartition (T.deleteEdges E)).parts) :
    B ∈ connectedSets G :=
  mem_connectedSets_iff_isConnectedSet.mpr
    (isConnectedSet_of_mem_deleteEdges_spanningTree hTG E hB)

/-- For any connected finite graph `G` and any `1 ≤ m ≤ Fintype.card V`, there exist a spanning
tree `T ≤ G` and a set `E` of `m - 1` edges of `T` whose deletion yields a partition of `V` into
`m` connected vertex sets of `G`. -/
theorem exists_deleteEdges_spanningTree_partition {G : SimpleGraph V} (hG : G.Connected)
    {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ Fintype.card V) :
    ∃ (T : SimpleGraph V), T ≤ G ∧ T.IsTree ∧
      ∃ E : Finset (Sym2 V), (E : Set (Sym2 V)) ⊆ T.edgeSet ∧ E.card = m - 1 ∧
        let S₁ := connectedComponentPartition (T.deleteEdges (E : Set (Sym2 V)))
        S₁.parts.card = m ∧ ∀ B ∈ S₁.parts, IsConnectedSet G (B : Set V) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hle : m - 1 ≤ T.edgeFinset.card := by
    have := hT.card_edgeFinset
    omega
  obtain ⟨E, hET, hE⟩ := Finset.exists_subset_card_eq hle
  refine ⟨T, hTG, hT, E, ?_, hE, ?_, ?_⟩
  · simpa [SimpleGraph.coe_edgeFinset] using Finset.coe_subset.mpr hET
  · exact card_parts_deleteEdges_spanningTree hT hm₁ hET hE
  · intro B hB
    exact isConnectedSet_of_mem_deleteEdges_spanningTree hTG (E : Set (Sym2 V)) hB

/-- The variable random partition assigning weight `p₀` to the singleton partition `⊥` and
`1 - p₀` to a chosen partition `S₁`. -/
def varRandomPartition (S₁ : Finpartition (Finset.univ : Finset V))
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    PMF (Finpartition (Finset.univ : Finset V)) :=
  (PMF.pure ⊥).mix
    (by
      ext
      simp [Real.coe_toNNReal p₀ hp₀, Real.coe_toNNReal (1 - p₀) (sub_nonneg.mpr hp₁)] :
      p₀.toNNReal + (1 - p₀).toNNReal = 1)
    (PMF.pure S₁)

/-- Definitional unfolding of `varRandomPartition`. -/
lemma varRandomPartition_def (S₁ : Finpartition (Finset.univ : Finset V))
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    varRandomPartition S₁ p₀ hp₀ hp₁ =
      (PMF.pure ⊥).mix
        (by
          ext
          simp [Real.coe_toNNReal p₀ hp₀, Real.coe_toNNReal (1 - p₀) (sub_nonneg.mpr hp₁)] :
          p₀.toNNReal + (1 - p₀).toNNReal = 1)
        (PMF.pure S₁) := by rfl

/-- Pointwise evaluation of `varRandomPartition`. -/
theorem varRandomPartition_apply (S₁ : Finpartition (Finset.univ : Finset V))
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) (S : Finpartition (Finset.univ : Finset V)) :
    varRandomPartition S₁ p₀ hp₀ hp₁ S =
      ENNReal.ofReal p₀ * PMF.pure (⊥ : Finpartition (Finset.univ : Finset V)) S +
        ENNReal.ofReal (1 - p₀) * PMF.pure S₁ S := by
  rw [varRandomPartition_def, PMF.mix_apply]
  rfl

/-- Every partition in the support of `varRandomPartition S₁ p₀ hp₀ hp₁` is either `⊥` or `S₁`. -/
theorem support_varRandomPartition_subset (S₁ : Finpartition (Finset.univ : Finset V))
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) :
    (varRandomPartition S₁ p₀ hp₀ hp₁).support ⊆ ({⊥, S₁} : Set _) := by
  intro S hS
  rw [PMF.mem_support_iff, varRandomPartition_apply] at hS
  by_cases hbot : S = ⊥
  · simp [hbot]
  · by_cases hS1 : S = S₁
    · simp [hS1]
    · exfalso
      apply hS
      simp [PMF.pure_apply, hbot, hS1]

/-- If every block of `S₁` is a connected vertex set of `G`, then every block of every partition
in the support of `varRandomPartition S₁ p₀ hp₀ hp₁` is a connected vertex set of `G`. -/
theorem isConnectedSet_of_mem_support_varRandomPartition {G : SimpleGraph V}
    {S₁ : Finpartition (Finset.univ : Finset V)}
    (hS₁ : ∀ B ∈ S₁.parts, IsConnectedSet G (B : Set V))
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1)
    {S : Finpartition (Finset.univ : Finset V)}
    (hS : S ∈ (varRandomPartition S₁ p₀ hp₀ hp₁).support)
    {B : Finset V} (hB : B ∈ S.parts) :
    IsConnectedSet G (B : Set V) := by
  have hmem := support_varRandomPartition_subset S₁ p₀ hp₀ hp₁ hS
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with rfl | rfl
  · obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB
    rw [Finset.coe_singleton]
    exact isConnectedSet_singleton G v
  · exact hS₁ B hB

/-! #### Concrete Non-Vacuity Witness on `SimpleGraph.cycleGraph 12` -/

/-- The 3 edges `{s(2, 3), s(5, 6), s(8, 9)}` deleted from the spanning path tree
`SimpleGraph.pathGraph 12` of `SimpleGraph.cycleGraph 12`. -/
def cycle12ThreeCutEdges : Finset (Sym2 (Fin 12)) :=
  {s(2, 3), s(5, 6), s(8, 9)}

/-- `cycle12ThreeCutEdges` is contained in the edge set of `SimpleGraph.pathGraph 12`. -/
theorem cycle12ThreeCutEdges_subset_pathGraph :
    cycle12ThreeCutEdges ⊆ (SimpleGraph.pathGraph 12).edgeFinset := by
  intro e he
  simp only [cycle12ThreeCutEdges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] <;>
    decide

/-- `cycle12ThreeCutEdges` has cardinality `3 = 4 - 1`. -/
theorem card_cycle12ThreeCutEdges : cycle12ThreeCutEdges.card = 3 := by
  decide

/-- The 4-block partition of `Fin 12` obtained by deleting `cycle12ThreeCutEdges` from the
spanning path tree `SimpleGraph.pathGraph 12` of `SimpleGraph.cycleGraph 12`. -/
def cycle12VarPartition : Finpartition (Finset.univ : Finset (Fin 12)) :=
  connectedComponentPartition
    ((SimpleGraph.pathGraph 12).deleteEdges (cycle12ThreeCutEdges : Set (Sym2 (Fin 12))))

/-- `cycle12VarPartition` has exactly `4` parts. -/
theorem card_parts_cycle12VarPartition : cycle12VarPartition.parts.card = 4 := by
  exact card_parts_deleteEdges_spanningTree (SimpleGraph.isTree_pathGraph_add_one 11)
    (m := 4) (by norm_num) cycle12ThreeCutEdges_subset_pathGraph card_cycle12ThreeCutEdges

/-- Every block of `cycle12VarPartition` is a connected vertex set of `SimpleGraph.cycleGraph 12`.
-/
theorem isConnectedSet_of_mem_cycle12VarPartition {B : Finset (Fin 12)}
    (hB : B ∈ cycle12VarPartition.parts) :
    IsConnectedSet (SimpleGraph.cycleGraph 12) (B : Set (Fin 12)) :=
  isConnectedSet_of_mem_deleteEdges_spanningTree SimpleGraph.pathGraph_le_cycleGraph
    (cycle12ThreeCutEdges : Set (Sym2 (Fin 12))) hB

/-- Every block of every partition in the support of
`varRandomPartition cycle12VarPartition p₀ hp₀ hp₁` is a connected vertex set of
`SimpleGraph.cycleGraph 12`. -/
theorem isConnectedSet_of_mem_support_varRandomPartition_cycle12
    (p₀ : ℝ) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1)
    {S : Finpartition (Finset.univ : Finset (Fin 12))}
    (hS : S ∈ (varRandomPartition cycle12VarPartition p₀ hp₀ hp₁).support)
    {B : Finset (Fin 12)} (hB : B ∈ S.parts) :
    IsConnectedSet (SimpleGraph.cycleGraph 12) (B : Set (Fin 12)) :=
  isConnectedSet_of_mem_support_varRandomPartition
    (fun _ hB' ↦ isConnectedSet_of_mem_cycle12VarPartition hB') p₀ hp₀ hp₁ hS hB

end ConnectedPartitions

end

end GraphicalStructure

end Papers.arxiv_2206_07122
