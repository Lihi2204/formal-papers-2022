module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork
public import Papers.toc_v018a016.ExecutionTrees

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option

/-!
# Adjacent-Vertex Minimum-Cost Executions (Lemma A.3) and Holant Equivalence (Appendix A.3)

This module formalizes the remaining appendix results of Per Austrin, Petteri Kaski, and Kaie
Kubjas, *Tensor Network Complexity of Multilinear Maps* (Theory of Computing, 2022,
doi:10.4086/toc.2022.v018a016):

* **Lemma A.3 (`exists_minCost_execution_adjacent`)**: Every loopless connected tensor network
  admits a minimum-cost execution whose every step contracts two adjacent vertices (`AllAdjacent`).
* **Appendix A.3 (`SignatureGrid`, `holant`, `holant_eq_value`, and bridge to
  `Cslib.Circuits.Frontier.TensorNetwork.contraction`)**: Signature grids (and multigraph tensor
  networks from `CslibFrontier`) embed directly as boundaryless `HyperTensorNetwork`s whose
  value equals the Holant / contraction sum.

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u

namespace Papers.toc_v018a016

open scoped BigOperators HyperTensorNetwork SocketedMap
open Cslib.Circuits.Frontier.Carving

/-! ### Lemma A.3: Minimum-cost executions contracting only adjacent vertices -/

/-- Two vertex subsets `W₁, W₂ ⊆ V(D)` share a mode if some hyperedge is incident to both. -/
def SharesMode {F : Type*} (D : HyperTensorNetwork.{u} F) (W₁ W₂ : Finset D.V) : Prop :=
  ∃ e : D.E, (∃ u ∈ W₁, D.inc u e) ∧ (∃ v ∈ W₂, D.inc v e)

/-- Number of non-adjacent internal nodes in a binary execution tree `t`. -/
noncomputable def nonAdjCount {F : Type*} (D : HyperTensorNetwork.{u} F) : BinTree D.V → ℕ
  | .leaf _ => 0
  | .node l r => by
    classical
    exact nonAdjCount D l + nonAdjCount D r +
      if SharesMode D (treeFinset l) (treeFinset r) then 0 else 1

/-- Every internal node of `t` combines two subtrees sharing a common mode. -/
def IsAdjacentExecTree {F : Type*} (D : HyperTensorNetwork.{u} F) : BinTree D.V → Prop
  | .leaf _ => True
  | .node l r =>
      SharesMode D (treeFinset l) (treeFinset r) ∧ IsAdjacentExecTree D l ∧ IsAdjacentExecTree D r

private theorem isAdjacentExecTree_iff_nonAdjCount_eq_zero {F : Type*}
    (D : HyperTensorNetwork.{u} F) (t : BinTree D.V) :
    IsAdjacentExecTree D t ↔ nonAdjCount D t = 0 := by
  classical
  induction t with
  | leaf _ => simp [IsAdjacentExecTree, nonAdjCount]
  | node l r ihl ihr =>
    change (SharesMode D (treeFinset l) (treeFinset r) ∧
        IsAdjacentExecTree D l ∧ IsAdjacentExecTree D r) ↔
      (nonAdjCount D l + nonAdjCount D r +
        if SharesMode D (treeFinset l) (treeFinset r) then 0 else 1) = 0
    rw [ihl, ihr]
    by_cases h : SharesMode D (treeFinset l) (treeFinset r)
    · simp only [h, true_and, ↓reduceIte, add_zero, Nat.add_eq_zero_iff]
    · simp only [h, false_and, ↓reduceIte, false_iff]
      omega

/-- If `W₁` and `W₂` share no common mode, then `D.subBoundary W₁ ⊆ D.subBoundary (W₁ ∪ W₂)`. -/
private theorem subBoundary_subset_union_of_not_sharesMode {F : Type*}
    {D : HyperTensorNetwork.{u} F} {W₁ W₂ : Finset D.V}
    (hno : ¬ SharesMode D W₁ W₂) :
    D.subBoundary W₁ ⊆ D.subBoundary (W₁ ∪ W₂) := by
  intro e he
  rw [D.mem_subBoundary_iff] at he ⊢
  rcases he with ⟨⟨u, hu, huinc⟩, hbd⟩
  refine ⟨⟨u, Finset.mem_union_left _ hu, huinc⟩, ?_⟩
  rcases hbd with hb | ⟨w, hw, hwinc⟩
  · exact Or.inl hb
  · refine Or.inr ⟨w, fun hwu => ?_, hwinc⟩
    rcases Finset.mem_union.mp hwu with h1 | h2
    · exact hw h1
    · exact hno ⟨e, ⟨u, hu, huinc⟩, ⟨w, h2, hwinc⟩⟩

private theorem sharesMode_symm {F : Type*} {D : HyperTensorNetwork.{u} F} {W₁ W₂ : Finset D.V}
    (h : SharesMode D W₁ W₂) : SharesMode D W₂ W₁ :=
  let ⟨e, h1, h2⟩ := h; ⟨e, h2, h1⟩

private theorem sharesMode_union_left_iff {F : Type*} {D : HyperTensorNetwork.{u} F}
    {A B C : Finset D.V} :
    SharesMode D (A ∪ B) C ↔ SharesMode D A C ∨ SharesMode D B C := by
  constructor
  · rintro ⟨e, ⟨u, hu, hui⟩, ⟨v, hv, hvi⟩⟩
    rcases Finset.mem_union.mp hu with hA | hB
    · exact Or.inl ⟨e, ⟨u, hA, hui⟩, ⟨v, hv, hvi⟩⟩
    · exact Or.inr ⟨e, ⟨u, hB, hui⟩, ⟨v, hv, hvi⟩⟩
  · rintro (⟨e, ⟨u, hA, hui⟩, hC⟩ | ⟨e, ⟨u, hB, hui⟩, hC⟩)
    · exact ⟨e, ⟨u, Finset.mem_union_left _ hA, hui⟩, hC⟩
    · exact ⟨e, ⟨u, Finset.mem_union_right _ hB, hui⟩, hC⟩

private theorem sharesMode_union_right_iff {F : Type*} {D : HyperTensorNetwork.{u} F}
    {A B C : Finset D.V} :
    SharesMode D A (B ∪ C) ↔ SharesMode D A B ∨ SharesMode D A C := by
  constructor
  · intro h; rcases sharesMode_union_left_iff.mp (sharesMode_symm h) with h1 | h2
    · exact Or.inl (sharesMode_symm h1)
    · exact Or.inr (sharesMode_symm h2)
  · rintro (h | h)
    · exact sharesMode_symm (sharesMode_union_left_iff.mpr (Or.inl (sharesMode_symm h)))
    · exact sharesMode_symm (sharesMode_union_left_iff.mpr (Or.inr (sharesMode_symm h)))

private theorem nodeCost_le_of_subBoundary_subset {F : Type*} (D : HyperTensorNetwork.{u} F)
    {l₁ r₁ l₂ r₂ : BinTree D.V}
    (hsub : D.subBoundary (treeFinset l₁) ∪ D.subBoundary (treeFinset r₁) ⊆
      D.subBoundary (treeFinset l₂) ∪ D.subBoundary (treeFinset r₂)) :
    D.nodeCost l₁ r₁ ≤ D.nodeCost l₂ r₂ := by
  rw [D.nodeCost_eq_prod, D.nodeCost_eq_prod]
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun e _ _ =>
    Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))

/-- Single-step reduction of `nonAdjCount` on any `BinTree D.V` with `nonAdjCount > 0`.
Either returns a recombined tree `s'` with strictly smaller `nonAdjCount`, or splits `s` into
two non-adjacent subtrees `(A, B)` whose combined `nonAdjCount` is strictly smaller than `s`. -/
private theorem reduce_nonAdj_subtree {F : Type*} (D : HyperTensorNetwork.{u} F) :
    ∀ (s : BinTree D.V), (treeLeaves s).Nodup → 0 < nonAdjCount D s →
      (∃ s' : BinTree D.V, (treeLeaves s').Nodup ∧ treeFinset s' = treeFinset s ∧
        D.execTreeCost s' ≤ D.execTreeCost s ∧ nonAdjCount D s' < nonAdjCount D s) ∨
      (∃ A B : BinTree D.V, (treeLeaves A).Nodup ∧ (treeLeaves B).Nodup ∧
        Disjoint (treeFinset A) (treeFinset B) ∧
        treeFinset A ∪ treeFinset B = treeFinset s ∧
        ¬ SharesMode D (treeFinset A) (treeFinset B) ∧
        D.execTreeCost A ≤ D.execTreeCost s ∧ D.execTreeCost B ≤ D.execTreeCost s ∧
        nonAdjCount D A + nonAdjCount D B < nonAdjCount D s) := by
  classical
  intro s
  induction s with
  | leaf _ =>
    intro _ hpos
    simp [nonAdjCount] at hpos
  | node P Q ihP ihQ =>
    intro hnd hpos
    rw [treeLeaves_node, List.nodup_append] at hnd
    have hdisjPQ : Disjoint (treeFinset P) (treeFinset Q) := by
      rw [Finset.disjoint_left]
      intro v hvP hvQ
      exact hnd.2.2 v ((mem_treeFinset_iff_mem_treeLeaves P v).mp hvP) v
        ((mem_treeFinset_iff_mem_treeLeaves Q v).mp hvQ) rfl
    have hnodup_union : ∀ {X Y : BinTree D.V}, (treeLeaves X).Nodup → (treeLeaves Y).Nodup →
        Disjoint (treeFinset X) (treeFinset Y) → (treeLeaves (BinTree.node X Y)).Nodup := by
      intro X Y hX hY hd
      rw [treeLeaves_node, List.nodup_append]
      exact ⟨hX, hY, fun a ha b hb heq => by
        subst heq
        exact Finset.disjoint_left.mp hd ((mem_treeFinset_iff_mem_treeLeaves X a).mpr ha)
          ((mem_treeFinset_iff_mem_treeLeaves Y a).mpr hb)⟩
    have hnonAdj_eq : ∀ X Y : BinTree D.V,
        nonAdjCount D (.node X Y) =
          nonAdjCount D X + nonAdjCount D Y +
            if SharesMode D (treeFinset X) (treeFinset Y) then 0 else 1 :=
      fun _ _ => rfl
    -- Helper handling a split `(A, B)` of one child `P` combined with sibling `Q` (when `nodeCost`
    -- is symmetric in `P` and `Q`).
    have hcombine : ∀ {P₀ Q₀ A B : BinTree D.V},
        (treeLeaves Q₀).Nodup → Disjoint (treeFinset P₀) (treeFinset Q₀) →
        (treeLeaves A).Nodup → (treeLeaves B).Nodup →
        Disjoint (treeFinset A) (treeFinset B) →
        treeFinset A ∪ treeFinset B = treeFinset P₀ →
        ¬ SharesMode D (treeFinset A) (treeFinset B) →
        D.execTreeCost A ≤ D.execTreeCost P₀ → D.execTreeCost B ≤ D.execTreeCost P₀ →
        nonAdjCount D A + nonAdjCount D B < nonAdjCount D P₀ →
        (∃ s' : BinTree D.V, (treeLeaves s').Nodup ∧ treeFinset s' = treeFinset (.node P₀ Q₀) ∧
          D.execTreeCost s' ≤ D.execTreeCost (.node P₀ Q₀) ∧
          nonAdjCount D s' < nonAdjCount D (.node P₀ Q₀)) ∨
        (∃ A' B' : BinTree D.V, (treeLeaves A').Nodup ∧ (treeLeaves B').Nodup ∧
          Disjoint (treeFinset A') (treeFinset B') ∧
          treeFinset A' ∪ treeFinset B' = treeFinset (.node P₀ Q₀) ∧
          ¬ SharesMode D (treeFinset A') (treeFinset B') ∧
          D.execTreeCost A' ≤ D.execTreeCost (.node P₀ Q₀) ∧
          D.execTreeCost B' ≤ D.execTreeCost (.node P₀ Q₀) ∧
          nonAdjCount D A' + nonAdjCount D B' < nonAdjCount D (.node P₀ Q₀)) := by
      intro P₀ Q₀ A B hQnd hdPQ hAnd hBnd hdAB hABeq hnoAB hcA hcB hnaAB
      have hdAQ : Disjoint (treeFinset A) (treeFinset Q₀) :=
        hdPQ.mono_left (hABeq ▸ Finset.subset_union_left)
      have hdBQ : Disjoint (treeFinset B) (treeFinset Q₀) :=
        hdPQ.mono_left (hABeq ▸ Finset.subset_union_right)
      have hsubA : D.subBoundary (treeFinset A) ⊆ D.subBoundary (treeFinset P₀) := by
        rw [← hABeq]
        exact subBoundary_subset_union_of_not_sharesMode hnoAB
      have hsubB : D.subBoundary (treeFinset B) ⊆ D.subBoundary (treeFinset P₀) := by
        rw [← hABeq, Finset.union_comm]
        exact subBoundary_subset_union_of_not_sharesMode (fun h => hnoAB (sharesMode_symm h))
      have hcostAQ : D.nodeCost A Q₀ ≤ D.nodeCost P₀ Q₀ :=
        nodeCost_le_of_subBoundary_subset D (Finset.union_subset_union_left hsubA)
      have hcostBQ : D.nodeCost B Q₀ ≤ D.nodeCost P₀ Q₀ :=
        nodeCost_le_of_subBoundary_subset D (Finset.union_subset_union_left hsubB)
      by_cases hAQ : SharesMode D (treeFinset A) (treeFinset Q₀)
      · by_cases hBQ : SharesMode D (treeFinset B) (treeFinset Q₀)
        · -- Case 1: `Q₀` shares a mode with both `A` and `B` -> recombine `(.node (.node A Q₀) B)`!
          left
          refine ⟨.node (.node A Q₀) B, ?_, ?_, ?_, ?_⟩
          · exact hnodup_union (hnodup_union hAnd hQnd hdAQ) hBnd
              (by rw [treeFinset_node]; exact Finset.disjoint_union_left.mpr ⟨hdAB, hdBQ.symm⟩)
          · simp only [treeFinset_node, ← hABeq]; ext v; simp [or_left_comm, or_comm]
          · have hcost_top : D.nodeCost (.node A Q₀) B ≤ D.nodeCost P₀ Q₀ := by
              refine nodeCost_le_of_subBoundary_subset D ?_
              rw [treeFinset_node]
              exact Finset.union_subset
                ((D.subBoundary_union_subset _ _).trans (Finset.union_subset_union_left hsubA))
                (hsubB.trans Finset.subset_union_left)
            simp only [HyperTensorNetwork.execTreeCost_node]
            omega
          · have hAQB : SharesMode D (treeFinset (.node A Q₀)) (treeFinset B) := by
              rw [treeFinset_node, sharesMode_union_left_iff]
              exact Or.inr (sharesMode_symm hBQ)
            simp only [hnonAdj_eq, hAQ, hAQB, ↓reduceIte]
            split_ifs <;> omega
        · -- Case 2: `Q₀` shares a mode with `A` only -> stay split `(.node A Q₀, B)`!
          right
          refine ⟨.node A Q₀, B, hnodup_union hAnd hQnd hdAQ, hBnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [treeFinset_node]; exact Finset.disjoint_union_left.mpr ⟨hdAB, hdBQ.symm⟩
          · simp only [treeFinset_node, ← hABeq]; ext v; simp [or_left_comm, or_comm]
          · rw [treeFinset_node, sharesMode_union_left_iff]
            rintro (h1 | h2)
            · exact hnoAB h1
            · exact hBQ (sharesMode_symm h2)
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [hnonAdj_eq, hAQ, ↓reduceIte]; split_ifs <;> omega
      · by_cases hBQ : SharesMode D (treeFinset B) (treeFinset Q₀)
        · -- Case 3: `Q₀` shares a mode with `B` only -> stay split `(A, .node B Q₀)`!
          right
          refine ⟨A, .node B Q₀, hAnd, hnodup_union hBnd hQnd hdBQ, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [treeFinset_node]; exact Finset.disjoint_union_right.mpr ⟨hdAB, hdAQ⟩
          · simp only [treeFinset_node, ← hABeq]; ext v; simp
          · rw [treeFinset_node, sharesMode_union_right_iff]
            rintro (h1 | h2)
            · exact hnoAB h1
            · exact hAQ h2
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [hnonAdj_eq, hBQ, ↓reduceIte]; split_ifs <;> omega
        · -- Case 4: `Q₀` shares no mode with `A` or `B` -> `¬ SharesMode D P₀ Q₀`, stay split!
          have hnoPQ : ¬ SharesMode D (treeFinset P₀) (treeFinset Q₀) := by
            rw [← hABeq, sharesMode_union_left_iff]
            rintro (h1 | h2)
            · exact hAQ h1
            · exact hBQ h2
          right
          refine ⟨.node A Q₀, B, hnodup_union hAnd hQnd hdAQ, hBnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [treeFinset_node]; exact Finset.disjoint_union_left.mpr ⟨hdAB, hdBQ.symm⟩
          · simp only [treeFinset_node, ← hABeq]; ext v; simp [or_left_comm, or_comm]
          · rw [treeFinset_node, sharesMode_union_left_iff]
            rintro (h1 | h2)
            · exact hnoAB h1
            · exact hBQ (sharesMode_symm h2)
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [HyperTensorNetwork.execTreeCost_node]; omega
          · simp only [hnonAdj_eq, hAQ, hnoPQ, ↓reduceIte]; omega
    by_cases hP : 0 < nonAdjCount D P
    · rcases ihP hnd.1 hP with ⟨P', hP'nd, hP'set, hP'cost, hP'na⟩ |
          ⟨A, B, hAnd, hBnd, hdAB, hABeq, hnoAB, hcA, hcB, hnaAB⟩
      · left
        refine ⟨.node P' Q, hnodup_union hP'nd hnd.2.1 (hP'set ▸ hdisjPQ), ?_, ?_, ?_⟩
        · simp [treeFinset_node, hP'set]
        · have hnc : D.nodeCost P' Q = D.nodeCost P Q := by
            rw [D.nodeCost_eq_prod, D.nodeCost_eq_prod, hP'set]
          simp only [HyperTensorNetwork.execTreeCost_node, hnc]; omega
        · simp only [hnonAdj_eq, hP'set]; omega
      · exact hcombine hnd.2.1 hdisjPQ hAnd hBnd hdAB hABeq hnoAB hcA hcB hnaAB
    · by_cases hQ : 0 < nonAdjCount D Q
      · rcases ihQ hnd.2.1 hQ with ⟨Q', hQ'nd, hQ'set, hQ'cost, hQ'na⟩ |
            ⟨A, B, hAnd, hBnd, hdAB, hABeq, hnoAB, hcA, hcB, hnaAB⟩
        · left
          refine ⟨.node P Q', hnodup_union hnd.1 hQ'nd (hQ'set ▸ hdisjPQ), ?_, ?_, ?_⟩
          · simp [treeFinset_node, hQ'set]
          · have hnc : D.nodeCost P Q' = D.nodeCost P Q := by
              rw [D.nodeCost_eq_prod, D.nodeCost_eq_prod, hQ'set]
            simp only [HyperTensorNetwork.execTreeCost_node, hnc]; omega
          · simp only [hnonAdj_eq, hQ'set]; omega
        · -- Mirror `hcombine` with `Q` in place of `P` and `P` in place of `Q`.
          have hswap_cost : D.execTreeCost (.node Q P) = D.execTreeCost (.node P Q) := by
            have hnc : D.nodeCost Q P = D.nodeCost P Q := by
              rw [D.nodeCost_eq_prod, D.nodeCost_eq_prod, Finset.union_comm]
            simp only [HyperTensorNetwork.execTreeCost_node, hnc]
            omega
          have hswap_na : nonAdjCount D (.node Q P) = nonAdjCount D (.node P Q) := by
            simp only [hnonAdj_eq]
            have hiff : SharesMode D (treeFinset Q) (treeFinset P) ↔
                SharesMode D (treeFinset P) (treeFinset Q) :=
              ⟨sharesMode_symm, sharesMode_symm⟩
            simp only [hiff]; omega
          have hswap_set : treeFinset (.node Q P) = treeFinset (.node P Q) := by
            simp only [treeFinset_node, Finset.union_comm]
          rcases hcombine hnd.1 hdisjPQ.symm hAnd hBnd hdAB hABeq hnoAB hcA hcB hnaAB with
            ⟨s', hs'nd, hs'set, hs'cost, hs'na⟩ |
            ⟨A', B', hA'nd, hB'nd, hdA'B', hA'B'eq, hnoA'B', hcA', hcB', hnaA'B'⟩
          · exact Or.inl ⟨s', hs'nd, hs'set.trans hswap_set, hs'cost.trans_eq hswap_cost,
              hswap_na ▸ hs'na⟩
          · exact Or.inr ⟨A', B', hA'nd, hB'nd, hdA'B', hA'B'eq.trans hswap_set, hnoA'B',
              hcA'.trans_eq hswap_cost, hcB'.trans_eq hswap_cost, hswap_na ▸ hnaA'B'⟩
      · -- Both `P` and `Q` have `nonAdjCount = 0`, so `¬ SharesMode D P Q` and split `(P, Q)`!
        have hP0 : nonAdjCount D P = 0 := by omega
        have hQ0 : nonAdjCount D Q = 0 := by omega
        have hnoPQ : ¬ SharesMode D (treeFinset P) (treeFinset Q) := by
          intro h
          rw [hnonAdj_eq] at hpos
          simp only [h, ↓reduceIte, hP0, hQ0] at hpos
          omega
        right
        refine ⟨P, Q, hnd.1, hnd.2.1, hdisjPQ, (treeFinset_node P Q).symm, hnoPQ, ?_, ?_, ?_⟩
        · simp only [HyperTensorNetwork.execTreeCost_node]; omega
        · simp only [HyperTensorNetwork.execTreeCost_node]; omega
        · rw [hnonAdj_eq]; simp only [hnoPQ, ↓reduceIte, hP0, hQ0]; omega

/-- Any `BinTree` execution tree of a connected tensor network `D` can be transformed into an
adjacent binary execution tree without increasing cost. -/
theorem exists_adjacentExecTree_le {F : Type*} (D : HyperTensorNetwork.{u} F)
    (hconn : D.IsConnected) (t : BinTree D.V) (ht : D.IsExecTree t) :
    ∃ t' : BinTree D.V, D.IsExecTree t' ∧ IsAdjacentExecTree D t' ∧
      D.execTreeCost t' ≤ D.execTreeCost t := by
  classical
  suffices h : ∀ k (t : BinTree D.V), D.IsExecTree t → nonAdjCount D t ≤ k →
      ∃ t' : BinTree D.V, D.IsExecTree t' ∧ IsAdjacentExecTree D t' ∧
        D.execTreeCost t' ≤ D.execTreeCost t from
    h (nonAdjCount D t) t ht le_rfl
  intro k
  induction k with
  | zero =>
    intro t ht hk
    exact ⟨t, ht, (isAdjacentExecTree_iff_nonAdjCount_eq_zero D t).mpr (Nat.eq_zero_of_le_zero hk),
      le_rfl⟩
  | succ k ih =>
    intro t ht hk
    by_cases h0 : nonAdjCount D t = 0
    · exact ⟨t, ht, (isAdjacentExecTree_iff_nonAdjCount_eq_zero D t).mpr h0, le_rfl⟩
    · rcases reduce_nonAdj_subtree D t ht.1 (by omega) with
        ⟨t₁, ht₁_nd, ht₁_set, ht₁_cost, ht₁_na⟩ |
        ⟨A, B, _, _, hdAB, hABeq, hnoAB, _, _, _⟩
      · have ht₁_part : D.IsExecTree t₁ := by
          refine ⟨ht₁_nd, ?_⟩
          ext v
          rw [← mem_treeLeaves_iff_mem_leafSet, ← mem_treeFinset_iff_mem_treeLeaves, ht₁_set,
            mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_iff_mem_leafSet, ht.2]
        obtain ⟨t', ht'_part, ht'_adj, ht'_cost⟩ := ih t₁ ht₁_part (by omega)
        exact ⟨t', ht'_part, ht'_adj, ht'_cost.trans ht₁_cost⟩
      · exfalso
        have huniv : treeFinset A ∪ treeFinset B = Finset.univ := by
          rw [hABeq]
          ext v
          rw [mem_treeFinset_iff_mem_treeLeaves, mem_treeLeaves_iff_mem_leafSet, ht.2]
          simp
        obtain ⟨a, ha⟩ := treeFinset_nonempty A
        obtain ⟨b, hb⟩ := treeFinset_nonempty B
        obtain ⟨p⟩ := hconn.preconnected a b
        have hcross : ∀ {x y : D.V} (w : D.adjGraph.Walk x y),
            x ∈ treeFinset A → y ∈ treeFinset B → SharesMode D (treeFinset A) (treeFinset B) := by
          intro x y w
          induction w with
          | nil =>
            intro hxA hxB
            exact False.elim (Finset.disjoint_left.mp hdAB hxA hxB)
          | @cons u v z huv rest ihw =>
            intro huA hzB
            have hvU : v ∈ treeFinset A ∪ treeFinset B := by rw [huniv]; exact Finset.mem_univ v
            rcases Finset.mem_union.mp hvU with hvA | hvB
            · exact ihw hvA hzB
            · rcases huv with ⟨_, e, hue, hve⟩
              exact ⟨e, ⟨u, huA, hue⟩, ⟨v, hvB, hve⟩⟩
        exact hnoAB (hcross p ha hb)

/-- Expand the contracted vertex `none` to `.node (.leaf u) (.leaf v)` and unwrap `some w`. -/
private def expandPairTreeAdj {α : Type*} [DecidableEq α] (u v : α) :
    Option {w : α // w ∉ ({u, v} : Finset α)} → BinTree α
  | none => .node (.leaf u) (.leaf v)
  | some w => .leaf w.1

/-- Lift a binary tree avoiding `{u', v'}` into `Option {w // w ∉ {u', v'}}`. -/
private def liftBinTreeAdj {α : Type*} [DecidableEq α] (u' v' : α) :
    ∀ (s : BinTree α), (∀ w ∈ treeLeaves s, w ∉ ({u', v'} : Finset α)) →
      BinTree (Option {w : α // w ∉ ({u', v'} : Finset α)})
  | .leaf a, ha => .leaf (some ⟨a, ha a (by simp [treeLeaves])⟩)
  | .node a b, hab => .node
      (liftBinTreeAdj u' v' a fun w hw => hab w (by simp [treeLeaves, hw]))
      (liftBinTreeAdj u' v' b fun w hw => hab w (by simp [treeLeaves, hw]))

/-- Leaf-finset membership under `expandPairTreeAdj`. -/
private theorem mem_treeFinset_expandPairTreeAdj {α : Type*} [DecidableEq α]
    (u v : α) [DecidableEq (Option {x : α // x ∉ ({u, v} : Finset α)})]
    (s : BinTree (Option {x : α // x ∉ ({u, v} : Finset α)})) (w : α) :
    w ∈ treeFinset (binTreeSubst (expandPairTreeAdj u v) s) ↔
      (w ∈ ({u, v} : Finset α) ∧
        (none : Option {x : α // x ∉ ({u, v} : Finset α)}) ∈ treeFinset s) ∨
      (∃ hw : w ∉ ({u, v} : Finset α),
        (some ⟨w, hw⟩ : Option {x : α // x ∉ ({u, v} : Finset α)}) ∈ treeFinset s) := by
  induction s with
  | leaf x =>
    cases x with
    | none =>
      simp [binTreeSubst_leaf, expandPairTreeAdj, treeFinset_node, treeFinset_leaf]
    | some z =>
      simp only [binTreeSubst_leaf, expandPairTreeAdj, treeFinset_leaf, Finset.mem_singleton,
        reduceCtorEq, and_false, false_or, Option.some.injEq]
      exact ⟨fun h => ⟨h ▸ z.2, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩
  | node l r ihl ihr =>
    simp only [binTreeSubst_node, treeFinset_node, Finset.mem_union, ihl, ihr]
    constructor
    · rintro ((⟨hw, hn⟩ | ⟨hw, hs⟩) | (⟨hw, hn⟩ | ⟨hw, hs⟩))
      · exact Or.inl ⟨hw, Or.inl hn⟩
      · exact Or.inr ⟨hw, Or.inl hs⟩
      · exact Or.inl ⟨hw, Or.inr hn⟩
      · exact Or.inr ⟨hw, Or.inr hs⟩
    · rintro (⟨hw, hn | hn⟩ | ⟨hw, hs | hs⟩)
      · exact Or.inl (Or.inl ⟨hw, hn⟩)
      · exact Or.inr (Or.inl ⟨hw, hn⟩)
      · exact Or.inl (Or.inr ⟨hw, hs⟩)
      · exact Or.inr (Or.inr ⟨hw, hs⟩)

/-- Locate an adjacent cherry `(u, v)` inside any non-leaf `IsAdjacentExecTree` and collapse it
to `none` while preserving `IsAdjacentExecTree` on `D / {u, v}`. -/
private theorem exists_adjacent_cherry_collapse {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) (s : BinTree D.V) (hnd : (treeLeaves s).Nodup)
    (hnotleaf : ∀ a, s ≠ .leaf a) (hadj_s : IsAdjacentExecTree D s) :
    ∃ (u v : D.V) (_huv : u ≠ v) (_huv_adj : D.Adjacent u v)
      (s' : BinTree (Option {w : D.V // w ∉ ({u, v} : Finset D.V)})),
      (treeLeaves s').Nodup ∧
      (∀ x, x ∈ treeLeaves s' ↔
        match x with | none => True | some w => w.1 ∈ treeLeaves s) ∧
      IsAdjacentExecTree (D.contract {u, v} (Finset.insert_nonempty u {v})) s' ∧
      binTreeSubst (expandPairTreeAdj u v) s' = s := by
  have hlift_adj :
      ∀ (u v : D.V) (hW : ({u, v} : Finset D.V).Nonempty)
        (s' : BinTree (D.contract {u, v} hW).V),
        (treeLeaves s').Nodup →
        IsAdjacentExecTree D (binTreeSubst (expandPairTreeAdj u v) s') →
        IsAdjacentExecTree (D.contract {u, v} hW) s' := by
    intro u v hW s'
    let f : (D.contract {u, v} hW).V → BinTree D.V := expandPairTreeAdj u v
    induction s' with
    | leaf _ => intro _ _; trivial
    | node l r ihl ihr =>
      intro hnd' hadj_sub
      rw [treeLeaves_node, List.nodup_append] at hnd'
      have hsub_node : IsAdjacentExecTree D (.node (binTreeSubst f l) (binTreeSubst f r)) := by
        have h1 : binTreeSubst (expandPairTreeAdj u v) (BinTree.node l r) =
            .node (binTreeSubst f l) (binTreeSubst f r) :=
          binTreeSubst_node f l r
        exact h1 ▸ hadj_sub
      rcases hsub_node with ⟨⟨e, ⟨a, ha, hai⟩, ⟨b, hb, hbi⟩⟩, hL, hR⟩
      refine ⟨?_, ihl hnd'.1 hL, ihr hnd'.2.1 hR⟩
      let noneV : (D.contract {u, v} hW).V := none
      have hnone_disj : ¬ (noneV ∈ treeFinset l ∧ noneV ∈ treeFinset r) := by
        rintro ⟨hl, hr⟩
        exact hnd'.2.2 noneV ((mem_treeFinset_iff_mem_treeLeaves l noneV).mp hl)
          noneV ((mem_treeFinset_iff_mem_treeLeaves r noneV).mp hr) rfl
      have ha' := (@mem_treeFinset_expandPairTreeAdj _ D.instDecEqV u v
        (D.contract {u, v} hW).instDecEqV l a).mp ha
      have hb' := (@mem_treeFinset_expandPairTreeAdj _ D.instDecEqV u v
        (D.contract {u, v} hW).instDecEqV r b).mp hb
      have he_mem : D.boundary e ∨ ∃ w : D.V, w ∉ ({u, v} : Finset D.V) ∧ D.inc w e := by
        rcases ha' with ⟨_, hnl⟩ | ⟨ha_out, _⟩
        · rcases hb' with ⟨_, hnr⟩ | ⟨hb_out, _⟩
          · exact False.elim (hnone_disj ⟨hnl, hnr⟩)
          · exact Or.inr ⟨b, hb_out, hbi⟩
        · exact Or.inr ⟨a, ha_out, hai⟩
      let e' : (D.contract {u, v} hW).E := ⟨e, he_mem⟩
      refine ⟨e', ?_, ?_⟩
      · rcases ha' with ⟨haW, hnl⟩ | ⟨ha_out, hsl⟩
        · exact ⟨none, hnl, a, haW, hai⟩
        · exact ⟨some ⟨a, ha_out⟩, hsl, hai⟩
      · rcases hb' with ⟨hbW, hnr⟩ | ⟨hb_out, hsr⟩
        · exact ⟨none, hnr, b, hbW, hbi⟩
        · exact ⟨some ⟨b, hb_out⟩, hsr, hbi⟩
  have hex_cherry :
      ∀ (q : BinTree D.V), (treeLeaves q).Nodup → (∀ a, q ≠ .leaf a) → IsAdjacentExecTree D q →
        ∃ (u v : D.V) (_huv : u ≠ v) (_huv_adj : D.Adjacent u v)
          (q' : BinTree (Option {w : D.V // w ∉ ({u, v} : Finset D.V)})),
          (treeLeaves q').Nodup ∧
          (∀ x, x ∈ treeLeaves q' ↔
            match x with | none => True | some w => w.1 ∈ treeLeaves q) ∧
          binTreeSubst (expandPairTreeAdj u v) q' = q := by
    intro q
    induction q with
    | leaf a => intro _ h; exact False.elim (h a rfl)
    | node l r ihl ihr =>
      intro hnd_q _ hadj_q
      rw [treeLeaves_node, List.nodup_append] at hnd_q
      cases l with
      | leaf u =>
        cases r with
        | leaf v =>
          have huv : u ≠ v := fun h => hnd_q.2.2 u (by simp ) v
            (by simp ) h
          rcases hadj_q.1 with ⟨e, ⟨a, ha, hai⟩, ⟨b, hb, hbi⟩⟩
          rw [treeFinset_leaf, Finset.mem_singleton] at ha hb
          rw [ha] at hai; rw [hb] at hbi
          refine ⟨u, v, huv, ⟨huv, e, hai, hbi⟩, .leaf none, List.nodup_singleton _, fun x => ?_,
            by rw [binTreeSubst_leaf]; rfl⟩
          cases x with
          | none => simp
          | some w =>
            simp only [treeLeaves_node, treeLeaves_leaf, List.mem_singleton, reduceCtorEq,
              false_iff,
              List.mem_append]
            rintro (h | h) <;> exact w.2 (by simp [h])
        | node rl rr =>
          obtain ⟨u', v', huv', huv'_adj, tr', htr'_nd, htr'_mem, htr'_eq⟩ :=
            ihr hnd_q.2.1 (fun _ h => by cases h) hadj_q.2.2
          have hu_notin : u ∉ ({u', v'} : Finset D.V) := by
            intro hm
            have hmem_r : u ∈ (treeLeaves (BinTree.node rl rr)) := by
              rw [← htr'_eq]
              have hnone : none ∈ treeLeaves tr' := (htr'_mem none).mpr trivial
              clear htr'_eq htr'_mem htr'_nd hnd_q ihr ihl hadj_q
              induction tr' with
              | leaf x =>
                cases x with
                | none =>
                  simp only [binTreeSubst_leaf, expandPairTreeAdj, treeLeaves_node, treeLeaves_leaf,
                    List.mem_append,
                    List.mem_singleton]
                  simpa using hm
                | some _ => simp  at hnone
              | node a b iha ihb =>
                simp only [binTreeSubst_node, treeLeaves_node, List.mem_append] at hnone ⊢
                rcases hnone with h | h
                · exact Or.inl (iha h)
                · exact Or.inr (ihb h)
            exact hnd_q.2.2 u (by simp ) u hmem_r rfl
          refine ⟨u', v', huv', huv'_adj, .node (.leaf (some ⟨u, hu_notin⟩)) tr', ?_,
            fun x => ?_, ?_⟩
          · rw [treeLeaves_node, List.nodup_append]
            refine ⟨List.nodup_singleton _, htr'_nd, fun a ha b hb heq => ?_⟩
            simp only [treeLeaves_leaf, List.mem_singleton] at ha
            subst ha; subst heq
            exact hnd_q.2.2 u (by simp ) u ((htr'_mem _).mp hb) rfl
          · cases x with
            | none =>
              simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
                reduceCtorEq,
                false_or, iff_true]
              exact (htr'_mem none).mpr trivial
            | some w =>
              simp only [treeLeaves_node, treeLeaves_leaf, List.mem_append, List.mem_singleton,
                Option.some.injEq,
                Subtype.ext_iff, htr'_mem]
          · simp [binTreeSubst_node, binTreeSubst_leaf, expandPairTreeAdj, htr'_eq]
      | node ll lr =>
        obtain ⟨u', v', huv', huv'_adj, tl', htl'_nd, htl'_mem, htl'_eq⟩ :=
          ihl hnd_q.1 (fun _ h => by cases h) hadj_q.2.1
        have hr_notin : ∀ w ∈ treeLeaves r, w ∉ ({u', v'} : Finset D.V) := by
          intro w hwr hm
          have hmem_l : w ∈ (treeLeaves (BinTree.node ll lr)) := by
            rw [← htl'_eq]
            have hnone : none ∈ treeLeaves tl' := (htl'_mem none).mpr trivial
            clear htl'_eq htl'_mem htl'_nd hnd_q ihl ihr hadj_q
            induction tl' with
            | leaf x =>
              cases x with
              | none =>
                simp only [binTreeSubst_leaf, expandPairTreeAdj, treeLeaves_node, treeLeaves_leaf,
                  List.mem_append,
                  List.mem_singleton]
                simpa using hm
              | some _ => simp  at hnone
            | node a b iha ihb =>
              simp only [binTreeSubst_node, treeLeaves_node, List.mem_append] at hnone ⊢
              rcases hnone with h | h
              · exact Or.inl (iha h)
              · exact Or.inr (ihb h)
          exact hnd_q.2.2 w hmem_l w hwr rfl
        have hliftR_spec : ∀ (q₀ : BinTree D.V)
            (hs : ∀ w ∈ treeLeaves q₀, w ∉ ({u', v'} : Finset D.V)),
            (treeLeaves q₀).Nodup →
            (treeLeaves (liftBinTreeAdj u' v' q₀ hs)).Nodup ∧
            (∀ x, x ∈ (treeLeaves (liftBinTreeAdj u' v' q₀ hs)) ↔
              match x with | none => False | some w => w.1 ∈ treeLeaves q₀) ∧
            binTreeSubst (expandPairTreeAdj u' v') (liftBinTreeAdj u' v' q₀ hs) = q₀ := by
          intro q₀
          induction q₀ with
          | leaf a =>
            intro hs _
            refine ⟨List.nodup_singleton _, fun x => ?_,
              by simp [liftBinTreeAdj, binTreeSubst_leaf, expandPairTreeAdj]⟩
            cases x with
            | none => simp [liftBinTreeAdj]
            | some w => simp [liftBinTreeAdj, Subtype.ext_iff, eq_comm]
          | node a b iha ihb =>
            intro hs hnds
            rw [treeLeaves_node, List.nodup_append] at hnds
            obtain ⟨hnda, hmema, heqa⟩ := iha (fun w hw => hs w (by simp [hw])) hnds.1
            obtain ⟨hndb, hmemb, heqb⟩ := ihb (fun w hw => hs w (by simp [hw])) hnds.2.1
            refine ⟨List.nodup_append.mpr ⟨hnda, hndb, fun x hx y hy hxy => ?_⟩, fun x => ?_, ?_⟩
            · subst hxy
              cases x with
              | none => exact (hmema none).mp hx
              | some w => exact hnds.2.2 w.1 ((hmema _).mp hx) w.1 ((hmemb _).mp hy) rfl
            · cases x with
              | none => simp [liftBinTreeAdj, hmema, hmemb]
              | some w => simp [liftBinTreeAdj, hmema, hmemb]
            · simp [liftBinTreeAdj, binTreeSubst_node, heqa, heqb]
        obtain ⟨hr'_nd, hr'_mem, hr'_eq⟩ := hliftR_spec r hr_notin hnd_q.2.1
        refine ⟨u', v', huv', huv'_adj, .node tl' (liftBinTreeAdj u' v' r hr_notin), ?_,
          fun x => ?_, ?_⟩
        · rw [treeLeaves_node, List.nodup_append]
          refine ⟨htl'_nd, hr'_nd, fun a ha b hb heq => ?_⟩
          subst heq
          cases a with
          | none => exact (hr'_mem none).mp hb
          | some w => exact hnd_q.2.2 w.1 ((htl'_mem _).mp ha) w.1 ((hr'_mem _).mp hb) rfl
        · cases x with
          | none =>
            simp only [treeLeaves_node, List.mem_append, iff_true]
            exact Or.inl ((htl'_mem none).mpr trivial)
          | some w =>
            simp only [treeLeaves_node, List.mem_append, htl'_mem, hr'_mem]
        · simp [binTreeSubst_node, htl'_eq, hr'_eq]
  obtain ⟨u, v, huv, huv_adj, s', hs'_nd, hs'_mem, hs'_eq⟩ := hex_cherry s hnd hnotleaf hadj_s
  let s'V : BinTree (D.contract {u, v} (Finset.insert_nonempty u {v})).V := s'
  have hadj_sub : IsAdjacentExecTree D (binTreeSubst (expandPairTreeAdj u v) s'V) := by
    change IsAdjacentExecTree D (binTreeSubst (expandPairTreeAdj u v) s')
    rw [hs'_eq]; exact hadj_s
  exact ⟨u, v, huv, huv_adj, s', hs'_nd, hs'_mem,
    hlift_adj u v (Finset.insert_nonempty u {v}) s'V hs'_nd hadj_sub, hs'_eq⟩

/-- Boundary preservation when lifting a subset `S` of `(D / W).V` back to `D.V`. -/
private theorem subBoundary_lift_contract_adj {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) (W : Finset D.V) (hW : W.Nonempty)
    (S : Finset (D.contract W hW).V) (liftS : Finset D.V)
    (hmem_lift : ∀ v : D.V, v ∈ liftS ↔
      (v ∈ W ∧ (none : (D.contract W hW).V) ∈ S) ∨
      (∃ hv : v ∉ W, (some ⟨v, hv⟩ : (D.contract W hW).V) ∈ S)) :
    ((D.contract W hW).subBoundary S).map
      (⟨Subtype.val, Subtype.val_injective⟩ : (D.contract W hW).E ↪ D.E) =
      D.subBoundary liftS := by
  ext e
  constructor
  · intro he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    rw [HyperTensorNetwork.mem_subBoundary_iff] at he' ⊢
    rcases he' with ⟨⟨x, hxS, hxinc⟩, hbd⟩
    refine ⟨?_, ?_⟩
    · cases x with
      | none =>
        rcases hxinc with ⟨u, huW, huinc⟩
        exact ⟨u, (hmem_lift u).mpr (Or.inl ⟨huW, hxS⟩), huinc⟩
      | some u =>
        exact ⟨u.1, (hmem_lift u.1).mpr (Or.inr ⟨u.2, hxS⟩), hxinc⟩
    · rcases hbd with hb | ⟨y, hyS, hyinc⟩
      · exact Or.inl hb
      · cases y with
        | none =>
          rcases hyinc with ⟨u, huW, huinc⟩
          refine Or.inr ⟨u, fun huL => ?_, huinc⟩
          rcases (hmem_lift u).mp huL with ⟨_, hn⟩ | ⟨hu', _⟩
          · exact hyS hn
          · exact hu' huW
        | some u =>
          refine Or.inr ⟨u.1, fun huL => ?_, hyinc⟩
          rcases (hmem_lift u.1).mp huL with ⟨huW, _⟩ | ⟨_, hs⟩
          · exact u.2 huW
          · exact hyS hs
  · intro he
    rw [HyperTensorNetwork.mem_subBoundary_iff] at he
    rcases he with ⟨⟨u, huL, huinc⟩, hbd⟩
    have he_mem : D.boundary e ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e := by
      by_cases huW : u ∈ W
      · rcases hbd with hb | ⟨v, hvL, hvinc⟩
        · exact Or.inl hb
        · by_cases hvW : v ∈ W
          · rcases (hmem_lift u).mp huL with ⟨_, hn⟩ | ⟨hnu, _⟩
            · exact False.elim (hvL ((hmem_lift v).mpr (Or.inl ⟨hvW, hn⟩)))
            · exact False.elim (hnu huW)
          · exact Or.inr ⟨v, hvW, hvinc⟩
      · exact Or.inr ⟨u, huW, huinc⟩
    let e' : (D.contract W hW).E := ⟨e, he_mem⟩
    refine Finset.mem_map.mpr ⟨e', ?_, rfl⟩
    rw [HyperTensorNetwork.mem_subBoundary_iff]
    refine ⟨?_, ?_⟩
    · rcases (hmem_lift u).mp huL with ⟨huW, hn⟩ | ⟨huW, hs⟩
      · exact ⟨none, hn, u, huW, huinc⟩
      · exact ⟨some ⟨u, huW⟩, hs, huinc⟩
    · rcases hbd with hb | ⟨v, hvL, hvinc⟩
      · exact Or.inl hb
      · by_cases hvW : v ∈ W
        · refine Or.inr ⟨none, fun hn => hvL ((hmem_lift v).mpr (Or.inl ⟨hvW, hn⟩)), v, hvW, hvinc⟩
        · exact Or.inr ⟨some ⟨v, hvW⟩, fun hs => hvL ((hmem_lift v).mpr (Or.inr ⟨hvW, hs⟩)), hvinc⟩

/-- Every adjacent binary execution tree of a loopless network `D` produces an `AllAdjacent`
execution with the exact same cost. -/
theorem BinTree.exists_adjacent_execution_of_isAdjacentExecTree {F : Type*} [CommSemiring F]
    {D : HyperTensorNetwork.{u} F} (hloop : D.IsLoopless)
    {t : BinTree D.V} (ht : D.IsExecTree t) (hadj : IsAdjacentExecTree D t) :
    ∃ E : HyperTensorNetwork.Execution D, E.AllAdjacent ∧ E.cost = D.execTreeCost t := by
  suffices h : ∀ k (D : HyperTensorNetwork.{u} F), D.IsLoopless → Fintype.card D.V ≤ k →
      ∀ (t : BinTree D.V), D.IsExecTree t → IsAdjacentExecTree D t →
        ∃ E : HyperTensorNetwork.Execution D, E.AllAdjacent ∧ E.cost = D.execTreeCost t from
    h (Fintype.card D.V) D hloop le_rfl t ht hadj
  intro k
  induction k with
  | zero =>
    intro D _ hk t _ _
    obtain ⟨v⟩ := treeFinset_nonempty t
    have hpos : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  | succ k ih =>
    intro D hloop hk t ht hadj
    cases t with
    | leaf v =>
      have hcard1 : Fintype.card D.V = 1 := by
        have hsub : Subsingleton D.V := ⟨fun a b => by
          have ha : a ∈ (BinTree.leaf v).leafSet := by rw [ht.2]; trivial
          have hb : b ∈ (BinTree.leaf v).leafSet := by rw [ht.2]; trivial
          rw [BinTree.leafSet_leaf] at ha hb
          exact ha.trans hb.symm⟩
        exact Fintype.card_eq_one_iff.mpr ⟨v, fun a => Subsingleton.elim a v⟩
      exact ⟨.done hcard1 hloop, trivial, by simp⟩
    | node tl tr =>
      let t0 : BinTree D.V := .node tl tr
      obtain ⟨u, v, huv, huv_adj, t', ht'_nd, ht'_mem, ht'_adj, ht'_eq⟩ :=
        exists_adjacent_cherry_collapse D t0 ht.1 (fun _ h => by dsimp only [t0] at h; cases h) hadj
      have hW : ({u, v} : Finset D.V).Nonempty := Finset.insert_nonempty u {v}
      have hW2 : ({u, v} : Finset D.V).card = 2 := Finset.card_pair huv
      have hcard' : Fintype.card (D.contract {u, v} hW).V ≤ k := by
        change Fintype.card (Option {w : D.V // w ∉ ({u, v} : Finset D.V)}) ≤ k
        rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, hW2]
        have hge2 : 2 ≤ Fintype.card D.V := by
          have := Finset.card_le_univ ({u, v} : Finset D.V)
          omega
        omega
      let t'V : BinTree (D.contract {u, v} hW).V := t'
      have ht'_part : (D.contract {u, v} hW).IsExecTree t'V := by
        refine ⟨ht'_nd, ?_⟩
        ext x
        rw [← mem_treeLeaves_iff_mem_leafSet]
        let xO : Option {w : D.V // w ∉ ({u, v} : Finset D.V)} := x
        change xO ∈ treeLeaves t' ↔ xO ∈ Set.univ
        rw [ht'_mem xO]
        simp only [Set.mem_univ, iff_true]
        cases xO with
        | none => trivial
        | some w => exact (mem_treeLeaves_iff_mem_leafSet t0 w.1).mpr (by rw [ht.2]; trivial)
      obtain ⟨rest, hrest_adj, hrest_cost⟩ :=
        ih (D.contract {u, v} hW) (hloop.contract {u, v} hW) hcard' t'V ht'_part ht'_adj
      let f : (D.contract {u, v} hW).V → BinTree D.V := expandPairTreeAdj u v
      have hnode_eq : ∀ l r : BinTree (D.contract {u, v} hW).V,
          D.nodeCost (binTreeSubst f l) (binTreeSubst f r) =
            (D.contract {u, v} hW).nodeCost l r := by
        intro l r
        rw [D.nodeCost_eq_prod, (D.contract {u, v} hW).nodeCost_eq_prod]
        have hl := subBoundary_lift_contract_adj D {u, v} hW (treeFinset l)
          (treeFinset (binTreeSubst f l))
          (@mem_treeFinset_expandPairTreeAdj _ D.instDecEqV u v
            (D.contract {u, v} hW).instDecEqV l)
        have hr := subBoundary_lift_contract_adj D {u, v} hW (treeFinset r)
          (treeFinset (binTreeSubst f r))
          (@mem_treeFinset_expandPairTreeAdj _ D.instDecEqV u v
            (D.contract {u, v} hW).instDecEqV r)
        rw [← hl, ← hr, ← Finset.map_union, Finset.prod_map]
        rfl
      let noneV : (D.contract {u, v} hW).V := none
      have htree_cost : ∀ s : BinTree (D.contract {u, v} hW).V,
          (treeLeaves s).Nodup →
          D.execTreeCost (binTreeSubst f s) =
            if noneV ∈ treeLeaves s then
              max (D.contractCost {u, v}) ((D.contract {u, v} hW).execTreeCost s)
            else (D.contract {u, v} hW).execTreeCost s := by
        intro s
        induction s with
        | leaf x =>
          intro _
          simp only [binTreeSubst_leaf, HyperTensorNetwork.execTreeCost_leaf, treeLeaves_leaf,
            List.mem_singleton]
          by_cases hx : x = noneV
          · have hfx : f x = .node (.leaf u) (.leaf v) := by rw [hx]; rfl
            rw [hfx]
            have htrue : (noneV = x) = True := eq_true hx.symm
            simp only [htrue, ↓reduceIte, HyperTensorNetwork.execTreeCost_node,
              HyperTensorNetwork.execTreeCost_leaf, hloop.nodeCost_leaf_leaf,
              max_eq_left (Nat.zero_le _)]
          · obtain ⟨w, hw⟩ : ∃ w, x = (some w : (D.contract {u, v} hW).V) := by
              cases x with
              | none => exact False.elim (hx rfl)
              | some w => exact ⟨w, rfl⟩
            have hfx : f x = .leaf w.1 := by rw [hw]; rfl
            rw [hfx]
            have hfalse : (noneV = x) = False := eq_false (Ne.symm hx)
            simp only [hfalse, ↓reduceIte, HyperTensorNetwork.execTreeCost_leaf]
        | node l r ihl ihr =>
          intro hnd
          rw [treeLeaves_node, List.nodup_append] at hnd
          have hlc := ihl hnd.1
          have hrc := ihr hnd.2.1
          have hdisj : ¬ (noneV ∈ treeLeaves l ∧ noneV ∈ treeLeaves r) :=
            fun ⟨h1, h2⟩ => hnd.2.2 noneV h1 noneV h2 rfl
          have hmem_app : noneV ∈ treeLeaves (BinTree.node l r) ↔
              noneV ∈ treeLeaves l ∨ noneV ∈ treeLeaves r := by
            rw [treeLeaves_node, List.mem_append]
          simp only [binTreeSubst_node, HyperTensorNetwork.execTreeCost_node, hnode_eq l r,
            hlc, hrc, hmem_app]
          by_cases hl : noneV ∈ treeLeaves l <;> by_cases hr : noneV ∈ treeLeaves r
          · exact False.elim (hdisj ⟨hl, hr⟩)
          · simp only [hl, hr, ↓reduceIte, true_or]; omega
          · simp only [hl, hr, ↓reduceIte, or_true]; omega
          · simp only [hl, hr, ↓reduceIte, or_self]
      have hnone_mem : noneV ∈ treeLeaves t'V := (ht'_mem none).mpr trivial
      have hcost := htree_cost t'V ht'_nd
      simp only [hnone_mem, ↓reduceIte] at hcost
      have hsubst_eq : binTreeSubst f t'V = t0 := ht'_eq
      rw [hsubst_eq] at hcost
      have hvalid : D.ValidStep {u, v} := Or.inl (by omega)
      refine ⟨.step {u, v} hW hvalid rest, ⟨⟨u, v, rfl, huv_adj⟩, hrest_adj⟩, ?_⟩
      rw [HyperTensorNetwork.Execution.cost_step, hrest_cost, hcost]

/-- **Lemma A.3 (Execution by contracting adjacent tensors, Appendix A.2)**: Every loopless
connected tensor network admits a minimum-cost execution whose contracted sets all have size `2`
and consist of adjacent vertices. -/
theorem exists_minCost_execution_adjacent {F : Type*} [CommSemiring F]
    (D : HyperTensorNetwork.{u} F) (hloop : D.IsLoopless) (hconn : D.IsConnected) :
    ∃ E : HyperTensorNetwork.Execution D, E.cost = D.netCost ∧ E.AllAdjacent := by
  have : Nonempty D.V := hconn.nonempty
  obtain ⟨t₀, ht₀, ht₀_cost⟩ := exists_minCost_execTree_of_loopless D hloop
  obtain ⟨t, ht, ht_adj, ht_le⟩ := exists_adjacentExecTree_le D hconn t₀ ht₀
  obtain ⟨E, hE_adj, hE_cost⟩ :=
    BinTree.exists_adjacent_execution_of_isAdjacentExecTree hloop ht ht_adj
  exact ⟨E, le_antisymm (hE_cost.trans_le (ht_le.trans_eq ht₀_cost)) (D.netCost_le_of_execution E),
    hE_adj⟩

/-! ### Appendix A.3: Holant framework and `CslibFrontier.TensorNetwork` bridge -/

/-- A Holant signature grid `Ω = (G, S, f)` on an undirected multigraph (Appendix A.3):
finite vertices `V`, finite edges `E` with endpoints `src, tgt : E → V`, finite alphabet `S`,
and at each vertex `v` a signature `sig v` depending only on the edges incident to `v`. -/
structure SignatureGrid (F : Type*) (S : Type u) (V E : Type u)
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] where
  /-- Source endpoint of each edge. -/
  src : E → V
  /-- Target endpoint of each edge. -/
  tgt : E → V
  /-- Signature function `f_v` at each vertex `v`, taking values on its incident edges. -/
  sig : ∀ v : V, ({e : E // src e = v ∨ tgt e = v} → S) → F

namespace SignatureGrid

variable {F : Type*} {S V E : Type u} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The Holant `Holant_Ω = ∑_{σ : E → S} ∏_{v ∈ V} f_v(σ|_{E(v)})` (Appendix A.3). -/
def holant [CommSemiring F] (Ω : SignatureGrid F S V E) : F :=
  ∑ σ : E → S, ∏ v : V, Ω.sig v (fun e => σ e.1)

/-- Convert a signature grid `Ω` into a boundaryless `HyperTensorNetwork` (Appendix A.3). -/
def toHyperTensorNetwork (Ω : SignatureGrid F S V E) : HyperTensorNetwork.{u} F where
  V := V
  E := E
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e := Ω.src e = v ∨ Ω.tgt e = v
  decInc _ _ := inferInstance
  boundary _ := False
  decBoundary _ := inferInstance
  nondeg e := ⟨Ω.src e, Or.inl rfl⟩
  idx _ := S
  fintypeIdx _ := inferInstance
  decEqIdx _ := inferInstance
  nonemptyIdx _ := inferInstance
  tensor v x := Ω.sig v x

/-- **Appendix A.3**: The value of the boundaryless tensor network associated to a signature grid
`Ω` equals `Ω.holant` at the unique empty-boundary position. -/
theorem holant_eq_value [CommSemiring F] (Ω : SignatureGrid F S V E)
    (i : Position Ω.toHyperTensorNetwork.BoundaryMode
      (fun e => Ω.toHyperTensorNetwork.idx e.1)) :
    Ω.toHyperTensorNetwork.value i = Ω.holant := by
  let D := Ω.toHyperTensorNetwork
  change D.value i = Ω.holant
  rw [D.value_eq_sum_prod, holant]
  let ePos : Position D.InternalMode (fun e => D.idx e.1) ≃ (E → S) :=
    { toFun := fun j e => j ⟨e, not_false⟩
      invFun := fun σ e => σ e.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv ePos _ _ fun j => ?_
  refine Finset.prod_congr rfl fun v _ => ?_
  change Ω.sig v _ = Ω.sig v _
  congr 1
  funext e
  have hnb : ¬ D.boundary (e.1 : D.E) := not_false
  change D.combinePos i j (e.1 : D.E) = ePos j e.1
  rw [D.combinePos_of_not_boundary i j hnb]
  rfl

end SignatureGrid

/-- **Upstream bridge (`Cslib.Circuits.Frontier.TensorNetwork` → `HyperTensorNetwork`)**:
Every multigraph tensor network `N` from `CslibFrontier` embeds as a boundaryless
`HyperTensorNetwork` whose value equals `N.contraction`. -/
noncomputable def ofCslibTensorNetwork {F : Type*} {S V E : Type u}
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (N : Cslib.Circuits.Frontier.TensorNetwork F S V E) :
    HyperTensorNetwork.{u} F :=
  let s₀ : S := Classical.arbitrary S
  ({ src := N.src
     tgt := N.tgt
     sig := fun v x => N.tensor v (fun e =>
       if h : N.src e = v ∨ N.tgt e = v then x ⟨e, h⟩ else s₀) } : SignatureGrid F S V E)
    |>.toHyperTensorNetwork

/-- The value of `ofCslibTensorNetwork N` equals `N.contraction`. -/
theorem value_ofCslibTensorNetwork {F : Type*} [CommSemiring F] {S V E : Type u}
    [Fintype S] [DecidableEq S] [Nonempty S] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (N : Cslib.Circuits.Frontier.TensorNetwork F S V E)
    (i : Position (ofCslibTensorNetwork N).BoundaryMode
      (fun e => (ofCslibTensorNetwork N).idx e.1)) :
    (ofCslibTensorNetwork N).value i = N.contraction := by
  let s₀ : S := Classical.arbitrary S
  let Ω : SignatureGrid F S V E :=
    { src := N.src
      tgt := N.tgt
      sig := fun v x => N.tensor v (fun e =>
        if h : N.src e = v ∨ N.tgt e = v then x ⟨e, h⟩ else s₀) }
  change Ω.toHyperTensorNetwork.value i = N.contraction
  rw [Ω.holant_eq_value i, SignatureGrid.holant, Cslib.Circuits.Frontier.TensorNetwork.contraction]
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun v _ => ?_
  exact N.tensor_congr v _ _ fun e he => by simp [he]

end Papers.toc_v018a016
