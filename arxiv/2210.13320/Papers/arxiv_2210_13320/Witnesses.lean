module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Daga, "Edge-Cuts and Rooted Spanning
   Trees", arXiv:2210.13320v1, https://arxiv.org/abs/2210.13320. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13320.CutDetermination

/-!
# Concrete Graph and Rooted Spanning Tree Witnesses (`arXiv:2210.13320`)

This module constructs explicit finite simple graphs and rooted spanning trees demonstrating joint
non-vacuity of all hypotheses in the cut characterization, pairwise reduction, and cut-determination
theorems:

1. **`starSpanningTree` in `K_4` (`Fin 4`)**: a 3-respecting cut `{0}` where the tree-cut set
   `S = {1, 2, 3}` is pairwise tree-independent (**CASE-1**), yielding `\gamma(1^\downarrow,
   2^\downarrow, 3^\downarrow) = 0` and `|\delta(\{0\})| = 3`.
2. **`branchTree` in `branchGraph` (`Fin 6`)**: a 6-vertex graph with 9 edges and a branching
   spanning tree rooted at `0` exhibiting:
   - **CASE-2** on `{1, 3, 4}` (chain `1 → 3 → 4`, reducing to `pairGamma` at `(4, 1)`),
   - **CASE-3** on `{1, 2, 3}` (common ancestor `1` with incomparable children `2, 3`, yielding
     `0`),
   - **CASE-4** on `{1, 3, 5}` (non-independent pair `(1, 3)` with independent vertex `5`,
     eliminating `1` to reduce to `{3, 5}`),
   - the 2-respecting property of `3^{\downarrow T} \triangle 5^{\downarrow T}`,
   - a genuine 3-respecting cut `A = {1, 2, 5}` with `|\delta(A)| = 6` matching both main theorems.
3. **`extBranchTree` in `extBranchGraph` (`Fin 7`)**: a non-isomorphic 7-vertex graph with an
   additional pendant vertex `6` attached to the root `0`, establishing joint non-vacuity of the
   cross-graph invariance theorems `card_edgeBoundaryFinset_eq_of_equiv` and
   `card_edgeBoundaryFinset_eq_of_twoRespecting_equiv`.

## Formalization notes

None.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2210_13320

section StarK4Witness

/-- The star spanning tree on `Fin 4` rooted at `0`, with edges `{s(0, 1), s(0, 2), s(0, 3)}`. -/
@[expose] def starSpanningTree : SimpleGraph (Fin 4) :=
  fromEdgeSet (({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4)))

/-- Definitional expansion of `starSpanningTree`. -/
theorem starSpanningTree_def :
    starSpanningTree = fromEdgeSet
      (({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := rfl

@[simp, grind =]
theorem starSpanningTree_adj (u v : Fin 4) :
    starSpanningTree.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) ∧ u ≠ v := by
  simp [starSpanningTree_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `starSpanningTree`. -/
instance instDecidableRelStarSpanningTreeAdj : DecidableRel starSpanningTree.Adj :=
  fun u v ↦ decidable_of_iff _ (starSpanningTree_adj u v).symm

/-- `starSpanningTree` is a subgraph of `K_4` (`⊤`). -/
theorem starSpanningTree_le_top : starSpanningTree ≤ (⊤ : SimpleGraph (Fin 4)) := by
  intro u v huv
  rw [starSpanningTree_adj] at huv
  exact huv.2

/-- `starSpanningTree` is a tree on `Fin 4`. -/
theorem isTree_starSpanningTree : starSpanningTree.IsTree := by
  have h0 : ∀ v : Fin 4, starSpanningTree.Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp [starSpanningTree_adj])
    · exact Adj.reachable (by simp [starSpanningTree_adj])
    · exact Adj.reachable (by simp [starSpanningTree_adj])
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩, ?_⟩
  have hcard : starSpanningTree.edgeFinset.card = 3 := by decide
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
    Nat.card_eq_fintype_card]
  decide

private lemma starSpanningTree_uniquePath_zero (v : Fin 4) :
    (isTree_starSpanningTree.uniquePath 0 v).support =
      if v = 0 then [0] else [0, v] := by
  match v with
  | 0 => simp
  | 1 =>
    have hadj : starSpanningTree.Adj 0 1 := by simp [starSpanningTree_adj]
    have hp : (Walk.cons hadj Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_starSpanningTree.uniquePath_eq_of_isPath hp]
    rfl
  | 2 =>
    have hadj : starSpanningTree.Adj 0 2 := by simp [starSpanningTree_adj]
    have hp : (Walk.cons hadj Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_starSpanningTree.uniquePath_eq_of_isPath hp]
    rfl
  | 3 =>
    have hadj : starSpanningTree.Adj 0 3 := by simp [starSpanningTree_adj]
    have hp : (Walk.cons hadj Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_starSpanningTree.uniquePath_eq_of_isPath hp]
    rfl

private lemma starSpanningTree_isAncestor_iff (u v : Fin 4) :
    isTree_starSpanningTree.IsAncestor 0 u v ↔ u = 0 ∨ u = v := by
  rw [IsTree.isAncestor_def, starSpanningTree_uniquePath_zero v]
  fin_cases v <;> fin_cases u <;> decide

private lemma starSpanningTree_descFinset_eq (v : Fin 4) :
    descFinset isTree_starSpanningTree 0 v =
      Finset.univ.filter fun u : Fin 4 ↦ decide (v = 0 ∨ v = u) := by
  ext u
  rw [mem_descFinset_iff, starSpanningTree_isAncestor_iff, Finset.mem_filter]
  simp

private lemma starSpanningTree_treeEdge_eq {v : Fin 4} (hv : v ≠ 0) :
    treeEdge isTree_starSpanningTree 0 v = s(0, v) := by
  rw [treeEdge_def]
  have hpar : isTree_starSpanningTree.treeParent 0 v = 0 := by
    rw [isTree_starSpanningTree.treeParent_eq_iff hv, IsTree.isChild_def,
      starSpanningTree_isAncestor_iff, starSpanningTree_adj]
    refine ⟨⟨?_, hv.symm⟩, Or.inl rfl⟩
    fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
    · decide
  rw [hpar]

/-- **Concrete `K_4` Witness (`CASE-1` + 3-Respecting Cut)**:
in `K_4` with `starSpanningTree` rooted at `0`, the cut `{0}` has tree-cut set `S = {1, 2, 3}`,
which is pairwise tree-independent (`CASE-1`) with
`\gamma(1^\downarrow, 2^\downarrow, 3^\downarrow) = 0`, and exact cut cardinality
`|\delta(\{0\})| =
  3` matching `kWayGammaEval_eq_treeGamma` and `card_edgeBoundaryFinset_eq_cutSizeEval`. -/
theorem star_k4_witness :
    let hT := isTree_starSpanningTree
    let S : Finset (Fin 4) := {1, 2, 3}
    (⊤ : SimpleGraph (Fin 4)).IsSpanningTree starSpanningTree.edgeSet ∧
      starSpanningTree.edgeFinset ∩ (⊤ : SimpleGraph (Fin 4)).edgeBoundaryFinset {0} =
        S.image (treeEdge hT 0) ∧
      (S : Set (Fin 4)).Pairwise (TreeIndep hT 0) ∧
      treeGamma (⊤ : SimpleGraph (Fin 4)) hT 0 S = 0 ∧
      kWayGammaEval (fun x y ↦ x ∈ (hT.uniquePath 0 y).support)
        (pairGamma (⊤ : SimpleGraph (Fin 4)) hT 0) S = 0 ∧
      ((⊤ : SimpleGraph (Fin 4)).edgeBoundaryFinset {0}).card = 3 ∧
      cutSizeEval S (singleGamma (⊤ : SimpleGraph (Fin 4)) hT 0)
        (pairGamma (⊤ : SimpleGraph (Fin 4)) hT 0)
        (fun x y ↦ x ∈ (hT.uniquePath 0 y).support) = 3 := by
  intro hT S
  have hspan : (⊤ : SimpleGraph (Fin 4)).IsSpanningTree starSpanningTree.edgeSet :=
    isSpanningTree_edgeSet_iff.mpr ⟨starSpanningTree_le_top, hT⟩
  have hcut : starSpanningTree.edgeFinset ∩
      (⊤ : SimpleGraph (Fin 4)).edgeBoundaryFinset {0} = S.image (treeEdge hT 0) := by
    have himg : S.image (treeEdge hT 0) =
        ({s(0, 1), s(0, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
      ext e
      simp only [S, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · rw [starSpanningTree_treeEdge_eq (by decide)]; decide
        · rw [starSpanningTree_treeEdge_eq (by decide)]; decide
        · rw [starSpanningTree_treeEdge_eq (by decide)]; decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, starSpanningTree_treeEdge_eq (by decide)⟩
        · exact ⟨2, Or.inr (Or.inl rfl), starSpanningTree_treeEdge_eq (by decide)⟩
        · exact ⟨3, Or.inr (Or.inr rfl), starSpanningTree_treeEdge_eq (by decide)⟩
    rw [himg]
    decide
  have hindep : (S : Set (Fin 4)).Pairwise (TreeIndep hT 0) := by
    intro x hx y hy hne
    rw [treeIndep_iff, starSpanningTree_descFinset_eq x, starSpanningTree_descFinset_eq y]
    fin_cases x <;> fin_cases y <;> dsimp only <;> revert hx hy hne <;> decide
  have hgamma : treeGamma (⊤ : SimpleGraph (Fin 4)) hT 0 S = 0 :=
    treeGamma_eq_zero_of_pairwise_treeIndep (⊤ : SimpleGraph (Fin 4)) hT 0 (by decide) hindep
  have hkeval : kWayGammaEval (fun x y ↦ x ∈ (hT.uniquePath 0 y).support)
      (pairGamma (⊤ : SimpleGraph (Fin 4)) hT 0) S = 0 := by
    rw [kWayGammaEval_eq_treeGamma (⊤ : SimpleGraph (Fin 4)) hT 0 _ (by decide)
      (fun _ _ _ _ _ ↦ rfl), hgamma]
  have hcard : ((⊤ : SimpleGraph (Fin 4)).edgeBoundaryFinset {0}).card = 3 := by decide
  have heval : cutSizeEval S (singleGamma (⊤ : SimpleGraph (Fin 4)) hT 0)
      (pairGamma (⊤ : SimpleGraph (Fin 4)) hT 0)
      (fun x y ↦ x ∈ (hT.uniquePath 0 y).support) = 3 := by
    rw [← card_edgeBoundaryFinset_eq_cutSizeEval starSpanningTree_le_top hT 0 {0} S hcut, hcard]
    rfl
  exact ⟨hspan, hcut, hindep, hgamma, hkeval, hcard, heval⟩

end StarK4Witness

section BranchGraphWitness

/-- A 6-vertex graph on `Fin 6` with 9 edges containing `branchTree` plus chords
`{s(0, 2), s(2, 4), s(2, 5), s(4, 5)}`. -/
@[expose] def branchGraph : SimpleGraph (Fin 6) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5),
    s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `branchGraph`. -/
theorem branchGraph_def :
    branchGraph = fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5),
      s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := rfl

@[simp, grind =]
theorem branchGraph_adj (u v : Fin 6) :
    branchGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5),
        s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 6))) ∧ u ≠ v := by
  simp [branchGraph_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `branchGraph`. -/
instance instDecidableRelBranchGraphAdj : DecidableRel branchGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (branchGraph_adj u v).symm

/-- A branching spanning tree `branchTree` on `Fin 6` rooted at `0` with edges
`{s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5)}`. -/
@[expose] def branchTree : SimpleGraph (Fin 6) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5)} :
    Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6)))

/-- Definitional expansion of `branchTree`. -/
theorem branchTree_def :
    branchTree = fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5)} :
      Finset (Sym2 (Fin 6))) : Set (Sym2 (Fin 6))) := rfl

@[simp, grind =]
theorem branchTree_adj (u v : Fin 6) :
    branchTree.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5)} :
        Finset (Sym2 (Fin 6))) ∧ u ≠ v := by
  simp [branchTree_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `branchTree`. -/
instance instDecidableRelBranchTreeAdj : DecidableRel branchTree.Adj :=
  fun u v ↦ decidable_of_iff _ (branchTree_adj u v).symm

/-- `branchTree` is a spanning subgraph of `branchGraph`. -/
theorem branchTree_le_branchGraph : branchTree ≤ branchGraph := by
  intro u v huv
  rw [branchTree_adj] at huv
  rw [branchGraph_adj]
  refine ⟨?_, huv.2⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `branchTree` is a tree on `Fin 6`. -/
theorem isTree_branchTree : branchTree.IsTree := by
  have h01 : branchTree.Adj 0 1 := by simp [branchTree_adj]
  have h12 : branchTree.Adj 1 2 := by simp [branchTree_adj]
  have h13 : branchTree.Adj 1 3 := by simp [branchTree_adj]
  have h34 : branchTree.Adj 3 4 := by simp [branchTree_adj]
  have h05 : branchTree.Adj 0 5 := by simp [branchTree_adj]
  have h0 : ∀ v : Fin 6, branchTree.Reachable 0 v := by
    intro v
    match v with
    | 0 => exact Reachable.refl 0
    | 1 => exact h01.reachable
    | 2 => exact h01.reachable.trans h12.reachable
    | 3 => exact h01.reachable.trans h13.reachable
    | 4 => exact (h01.reachable.trans h13.reachable).trans h34.reachable
    | 5 => exact h05.reachable
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩, ?_⟩
  have hcard : branchTree.edgeFinset.card = 5 := by decide
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
    Nat.card_eq_fintype_card]
  decide

private def branchSupport : Fin 6 → List (Fin 6)
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | 3 => [0, 1, 3]
  | 4 => [0, 1, 3, 4]
  | 5 => [0, 5]

private lemma branchTree_uniquePath_support (v : Fin 6) :
    (isTree_branchTree.uniquePath 0 v).support = branchSupport v := by
  have h01 : branchTree.Adj 0 1 := by simp [branchTree_adj]
  have h12 : branchTree.Adj 1 2 := by simp [branchTree_adj]
  have h13 : branchTree.Adj 1 3 := by simp [branchTree_adj]
  have h34 : branchTree.Adj 3 4 := by simp [branchTree_adj]
  have h05 : branchTree.Adj 0 5 := by simp [branchTree_adj]
  match v with
  | 0 => simp [branchSupport]
  | 1 =>
    have hp : (Walk.cons h01 Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_branchTree.uniquePath_eq_of_isPath hp]; rfl
  | 2 =>
    have hp : (Walk.cons h01 (Walk.cons h12 Walk.nil)).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_branchTree.uniquePath_eq_of_isPath hp]; rfl
  | 3 =>
    have hp : (Walk.cons h01 (Walk.cons h13 Walk.nil)).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_branchTree.uniquePath_eq_of_isPath hp]; rfl
  | 4 =>
    have hp : (Walk.cons h01 (Walk.cons h13 (Walk.cons h34 Walk.nil))).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [← isTree_branchTree.uniquePath_eq_of_isPath hp]; rfl
  | 5 =>
    have hp : (Walk.cons h05 Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_branchTree.uniquePath_eq_of_isPath hp]; rfl

private lemma branchTree_isAncestor_iff (u v : Fin 6) :
    isTree_branchTree.IsAncestor 0 u v ↔ u ∈ branchSupport v := by
  rw [IsTree.isAncestor_def, branchTree_uniquePath_support]

private lemma branchTree_descFinset_eq (v : Fin 6) :
    descFinset isTree_branchTree 0 v =
      Finset.univ.filter fun u : Fin 6 ↦ decide (v ∈ branchSupport u) := by
  ext u
  rw [mem_descFinset_iff, branchTree_isAncestor_iff, Finset.mem_filter]
  simp

private def branchParent : Fin 6 → Fin 6
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 0

private lemma branchTree_treeParent_eq {v : Fin 6} (hv : v ≠ 0) :
    isTree_branchTree.treeParent 0 v = branchParent v := by
  rw [isTree_branchTree.treeParent_eq_iff hv, IsTree.isChild_def,
    branchTree_isAncestor_iff, branchTree_adj]
  fin_cases v
  · exact absurd rfl hv
  all_goals decide

private lemma branchTree_treeEdge_eq {v : Fin 6} (hv : v ≠ 0) :
    treeEdge isTree_branchTree 0 v = s(branchParent v, v) := by
  rw [treeEdge_def, branchTree_treeParent_eq hv]

/-- **Concrete `branchGraph` Witness (`CASE-2`–`CASE-4`, 2-Respecting & 3-Respecting Cut)**:
on `branchGraph` (`Fin 6`) with `branchTree` rooted at `0`:
1. `S₂ = {1, 3, 4}` realizes **CASE-2** (`\gamma = pairGamma 4 1 = 1`),
2. `S₃ = {1, 2, 3}` realizes **CASE-3** (`\gamma = 0`),
3. `S₄ = {1, 3, 5}` realizes **CASE-4** (`\gamma = pairGamma 3 5 = 1`),
4. `3^{\downarrow T} \triangle 5^{\downarrow T}` 2-respects `branchTree` with tree edges
   `{e_T(3), e_T(5)}`,
5. `A = {1, 2, 5}` is a 3-respecting cut with `E(T) \cap \delta(A) = \{e_T(1), e_T(3), e_T(5)\}`
   and exact cut size `|\delta(A)| = 6` matching `kWayGammaEval` and `cutSizeEval`. -/
theorem branch_graph_witness :
    let hT := isTree_branchTree
    let S₂ : Finset (Fin 6) := {1, 3, 4}
    let S₃ : Finset (Fin 6) := {1, 2, 3}
    let S₄ : Finset (Fin 6) := {1, 3, 5}
    let A : Finset (Fin 6) := {1, 2, 5}
    branchGraph.IsSpanningTree branchTree.edgeSet ∧
    (∃ x'' ∈ S₂, ∀ y'' ∈ S₂, hT.IsAncestor 0 y'' x'') ∧
      treeGamma branchGraph hT 0 S₂ = pairGamma branchGraph hT 0 4 1 ∧
      pairGamma branchGraph hT 0 4 1 = 1 ∧
    (∃ x' ∈ S₃, ∀ y' ∈ S₃, y' ∈ descFinset hT 0 x') ∧
      (∀ x'' ∈ S₃, ∃ y'' ∈ S₃, ¬hT.IsAncestor 0 y'' x'') ∧
      treeGamma branchGraph hT 0 S₃ = 0 ∧
    (∃ x ∈ S₄, ∃ y ∈ S₄, x ≠ y ∧ ¬TreeIndep hT 0 x y) ∧
      (∀ x' ∈ S₄, ∃ y' ∈ S₄, y' ∉ descFinset hT 0 x') ∧
      treeGamma branchGraph hT 0 S₄ = pairGamma branchGraph hT 0 3 5 ∧
      kWayGammaEval (fun x y ↦ x ∈ (hT.uniquePath 0 y).support)
        (pairGamma branchGraph hT 0) S₄ = 1 ∧
    branchTree.edgeFinset ∩
        branchGraph.edgeBoundaryFinset (symmDiff (descFinset hT 0 3) (descFinset hT 0 5)) =
      {treeEdge hT 0 3, treeEdge hT 0 5} ∧
    branchTree.edgeFinset ∩ branchGraph.edgeBoundaryFinset A = S₄.image (treeEdge hT 0) ∧
      (branchGraph.edgeBoundaryFinset A).card = 6 ∧
      cutSizeEval S₄ (singleGamma branchGraph hT 0) (pairGamma branchGraph hT 0)
        (fun x y ↦ x ∈ (hT.uniquePath 0 y).support) = 6 := by
  intro hT S₂ S₃ S₄ A
  have hspan : branchGraph.IsSpanningTree branchTree.edgeSet :=
    isSpanningTree_edgeSet_iff.mpr ⟨branchTree_le_branchGraph, hT⟩
  have hS2_chain : ∃ x'' ∈ S₂, ∀ y'' ∈ S₂, hT.IsAncestor 0 y'' x'' := by
    refine ⟨4, by decide, fun y hy ↦ (branchTree_isAncestor_iff y 4).mpr ?_⟩
    fin_cases y <;> dsimp only <;> revert hy <;> decide
  have hS2_eq : treeGamma branchGraph hT 0 S₂ = pairGamma branchGraph hT 0 4 1 := by
    rw [treeGamma_of_nonempty branchGraph hT 0 (by decide : S₂.Nonempty), pairGamma_def]
    simp only [S₂]
    rw [Finset.inf'_insert (Finset.insert_nonempty 3 {4}),
      Finset.inf'_insert (Finset.singleton_nonempty 4), Finset.inf'_singleton,
      branchTree_descFinset_eq 1, branchTree_descFinset_eq 3, branchTree_descFinset_eq 4]
    decide
  have h41 : pairGamma branchGraph hT 0 4 1 = 1 := by
    rw [pairGamma_def, branchTree_descFinset_eq 4, branchTree_descFinset_eq 1]
    decide
  have hS3_top : ∃ x' ∈ S₃, ∀ y' ∈ S₃, y' ∈ descFinset hT 0 x' := by
    refine ⟨1, by decide, fun y hy ↦ (branchTree_descFinset_eq 1).symm ▸ ?_⟩
    fin_cases y <;> dsimp only <;> revert hy <;> decide
  have hS3_notchain : ∀ x'' ∈ S₃, ∃ y'' ∈ S₃, ¬hT.IsAncestor 0 y'' x'' := by
    intro x hx
    fin_cases x <;> dsimp only
    · exact absurd hx (by decide)
    · exact ⟨2, ⟨by decide, fun h ↦ by revert h; rw [branchTree_isAncestor_iff]; decide⟩⟩
    · exact ⟨3, ⟨by decide, fun h ↦ by revert h; rw [branchTree_isAncestor_iff]; decide⟩⟩
    · exact ⟨2, ⟨by decide, fun h ↦ by revert h; rw [branchTree_isAncestor_iff]; decide⟩⟩
    · exact absurd hx (by decide)
    · exact absurd hx (by decide)
  have hS3_eq : treeGamma branchGraph hT 0 S₃ = 0 :=
    treeGamma_eq_zero_of_exists_top_not_chain branchGraph hT 0 hS3_top
      fun x hx ↦ by
        obtain ⟨y, hy, hny⟩ := hS3_notchain x hx
        exact ⟨y, hy, fun hmem ↦ hny ((hT.mem_ancestorFinset_iff).mp hmem)⟩
  have hS4_notindep : ∃ x ∈ S₄, ∃ y ∈ S₄, x ≠ y ∧ ¬TreeIndep hT 0 x y := by
    refine ⟨1, by decide, 3, by decide, by decide, ?_⟩
    rw [treeIndep_iff, branchTree_descFinset_eq 1, branchTree_descFinset_eq 3]
    decide
  have hS4_nottop : ∀ x' ∈ S₄, ∃ y' ∈ S₄, y' ∉ descFinset hT 0 x' := by
    intro x hx
    fin_cases x <;> dsimp only
    · exact absurd hx (by decide)
    · exact ⟨5, ⟨by decide, fun h ↦ by
        rw [branchTree_descFinset_eq] at h
        revert h; decide⟩⟩
    · exact absurd hx (by decide)
    · exact ⟨5, ⟨by decide, fun h ↦ by
        rw [branchTree_descFinset_eq] at h
        revert h; decide⟩⟩
    · exact absurd hx (by decide)
    · exact ⟨1, ⟨by decide, fun h ↦ by
        rw [branchTree_descFinset_eq] at h
        revert h; decide⟩⟩
  have hS4_eq : treeGamma branchGraph hT 0 S₄ = pairGamma branchGraph hT 0 3 5 := by
    rw [treeGamma_of_nonempty branchGraph hT 0 (by decide : S₄.Nonempty), pairGamma_def]
    simp only [S₄]
    rw [Finset.inf'_insert (Finset.insert_nonempty 3 {5}),
      Finset.inf'_insert (Finset.singleton_nonempty 5), Finset.inf'_singleton,
      branchTree_descFinset_eq 1, branchTree_descFinset_eq 3, branchTree_descFinset_eq 5]
    decide
  have h35 : pairGamma branchGraph hT 0 3 5 = 1 := by
    rw [pairGamma_def, branchTree_descFinset_eq 3, branchTree_descFinset_eq 5]
    decide
  have hS4_keval : kWayGammaEval (fun x y ↦ x ∈ (hT.uniquePath 0 y).support)
      (pairGamma branchGraph hT 0) S₄ = 1 := by
    rw [kWayGammaEval_eq_treeGamma branchGraph hT 0 _ (by decide) (fun _ _ _ _ _ ↦ rfl),
      hS4_eq, h35]
  have h2resp : branchTree.edgeFinset ∩
      branchGraph.edgeBoundaryFinset (symmDiff (descFinset hT 0 3) (descFinset hT 0 5)) =
      {treeEdge hT 0 3, treeEdge hT 0 5} :=
    twoRespecting_symmDiff_descFinset branchTree_le_branchGraph hT (by decide) (by decide)
      (by decide)
  have hcut :
      branchTree.edgeFinset ∩ branchGraph.edgeBoundaryFinset A = S₄.image (treeEdge hT 0) := by
    have himg : S₄.image (treeEdge hT 0) =
        ({s(0, 1), s(1, 3), s(0, 5)} : Finset (Sym2 (Fin 6))) := by
      ext e
      simp only [S₄, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · rw [branchTree_treeEdge_eq (by decide)]; decide
        · rw [branchTree_treeEdge_eq (by decide)]; decide
        · rw [branchTree_treeEdge_eq (by decide)]; decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, branchTree_treeEdge_eq (by decide)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), branchTree_treeEdge_eq (by decide)⟩
        · exact ⟨5, Or.inr (Or.inr rfl), branchTree_treeEdge_eq (by decide)⟩
    rw [himg]
    decide
  have hAcard : (branchGraph.edgeBoundaryFinset A).card = 6 := by decide
  have hAeval : cutSizeEval S₄ (singleGamma branchGraph hT 0) (pairGamma branchGraph hT 0)
      (fun x y ↦ x ∈ (hT.uniquePath 0 y).support) = 6 := by
    rw [← card_edgeBoundaryFinset_eq_cutSizeEval branchTree_le_branchGraph hT 0 A S₄ hcut, hAcard]
    rfl
  exact ⟨hspan, hS2_chain, hS2_eq, h41, hS3_top, hS3_notchain, hS3_eq,
    hS4_notindep, hS4_nottop, hS4_eq, hS4_keval, h2resp, hcut, hAcard, hAeval⟩

end BranchGraphWitness

section CrossGraphEquivWitness

/-- A 7-vertex graph on `Fin 7` extending `branchGraph` with an extra pendant vertex `6`
attached to the root `0`. -/
@[expose] def extBranchGraph : SimpleGraph (Fin 7) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6),
    s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7)))

/-- Definitional expansion of `extBranchGraph`. -/
theorem extBranchGraph_def :
    extBranchGraph = fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6),
      s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7))) := rfl

@[simp, grind =]
theorem extBranchGraph_adj (u v : Fin 7) :
    extBranchGraph.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6),
        s(0, 2), s(2, 4), s(2, 5), s(4, 5)} : Finset (Sym2 (Fin 7))) ∧ u ≠ v := by
  simp [extBranchGraph_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `extBranchGraph`. -/
instance instDecidableRelExtBranchGraphAdj : DecidableRel extBranchGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (extBranchGraph_adj u v).symm

/-- A spanning tree `extBranchTree` on `Fin 7` rooted at `0` with edges
`{s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6)}`. -/
@[expose] def extBranchTree : SimpleGraph (Fin 7) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6)} :
    Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7)))

/-- Definitional expansion of `extBranchTree`. -/
theorem extBranchTree_def :
    extBranchTree = fromEdgeSet (({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6)} :
      Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7))) := rfl

@[simp, grind =]
theorem extBranchTree_adj (u v : Fin 7) :
    extBranchTree.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(1, 3), s(3, 4), s(0, 5), s(0, 6)} :
        Finset (Sym2 (Fin 7))) ∧ u ≠ v := by
  simp [extBranchTree_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `extBranchTree`. -/
instance instDecidableRelExtBranchTreeAdj : DecidableRel extBranchTree.Adj :=
  fun u v ↦ decidable_of_iff _ (extBranchTree_adj u v).symm

/-- `extBranchTree` is a spanning subgraph of `extBranchGraph`. -/
theorem extBranchTree_le_extBranchGraph : extBranchTree ≤ extBranchGraph := by
  intro u v huv
  rw [extBranchTree_adj] at huv
  rw [extBranchGraph_adj]
  refine ⟨?_, huv.2⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `extBranchTree` is a tree on `Fin 7`. -/
theorem isTree_extBranchTree : extBranchTree.IsTree := by
  have h01 : extBranchTree.Adj 0 1 := by simp [extBranchTree_adj]
  have h12 : extBranchTree.Adj 1 2 := by simp [extBranchTree_adj]
  have h13 : extBranchTree.Adj 1 3 := by simp [extBranchTree_adj]
  have h34 : extBranchTree.Adj 3 4 := by simp [extBranchTree_adj]
  have h05 : extBranchTree.Adj 0 5 := by simp [extBranchTree_adj]
  have h06 : extBranchTree.Adj 0 6 := by simp [extBranchTree_adj]
  have h0 : ∀ v : Fin 7, extBranchTree.Reachable 0 v := by
    intro v
    match v with
    | 0 => exact Reachable.refl 0
    | 1 => exact h01.reachable
    | 2 => exact h01.reachable.trans h12.reachable
    | 3 => exact h01.reachable.trans h13.reachable
    | 4 => exact (h01.reachable.trans h13.reachable).trans h34.reachable
    | 5 => exact h05.reachable
    | 6 => exact h06.reachable
  refine isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ (h0 u).symm.trans (h0 v)⟩, ?_⟩
  have hcard : extBranchTree.edgeFinset.card = 6 := by decide
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
    Nat.card_eq_fintype_card]
  decide

private def extBranchSupport : Fin 7 → List (Fin 7)
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | 3 => [0, 1, 3]
  | 4 => [0, 1, 3, 4]
  | 5 => [0, 5]
  | 6 => [0, 6]

private lemma extBranchTree_uniquePath_support (v : Fin 7) :
    (isTree_extBranchTree.uniquePath 0 v).support = extBranchSupport v := by
  have h01 : extBranchTree.Adj 0 1 := by simp [extBranchTree_adj]
  have h12 : extBranchTree.Adj 1 2 := by simp [extBranchTree_adj]
  have h13 : extBranchTree.Adj 1 3 := by simp [extBranchTree_adj]
  have h34 : extBranchTree.Adj 3 4 := by simp [extBranchTree_adj]
  have h05 : extBranchTree.Adj 0 5 := by simp [extBranchTree_adj]
  have h06 : extBranchTree.Adj 0 6 := by simp [extBranchTree_adj]
  match v with
  | 0 => simp [extBranchSupport]
  | 1 =>
    have hp : (Walk.cons h01 Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl
  | 2 =>
    have hp : (Walk.cons h01 (Walk.cons h12 Walk.nil)).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl
  | 3 =>
    have hp : (Walk.cons h01 (Walk.cons h13 Walk.nil)).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl
  | 4 =>
    have hp : (Walk.cons h01 (Walk.cons h13 (Walk.cons h34 Walk.nil))).IsPath := by
      rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl
  | 5 =>
    have hp : (Walk.cons h05 Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl
  | 6 =>
    have hp : (Walk.cons h06 Walk.nil).IsPath := by rw [Walk.isPath_def]; simp
    rw [← isTree_extBranchTree.uniquePath_eq_of_isPath hp]; rfl

private lemma extBranchTree_isAncestor_iff (u v : Fin 7) :
    isTree_extBranchTree.IsAncestor 0 u v ↔ u ∈ extBranchSupport v := by
  rw [IsTree.isAncestor_def, extBranchTree_uniquePath_support]

private lemma extBranchTree_descFinset_eq (v : Fin 7) :
    descFinset isTree_extBranchTree 0 v =
      Finset.univ.filter fun u : Fin 7 ↦ decide (v ∈ extBranchSupport u) := by
  ext u
  rw [mem_descFinset_iff, extBranchTree_isAncestor_iff, Finset.mem_filter]
  simp

private def extBranchParent : Fin 7 → Fin 7
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 0
  | 6 => 0

private lemma extBranchTree_treeParent_eq {v : Fin 7} (hv : v ≠ 0) :
    isTree_extBranchTree.treeParent 0 v = extBranchParent v := by
  rw [isTree_extBranchTree.treeParent_eq_iff hv, IsTree.isChild_def,
    extBranchTree_isAncestor_iff, extBranchTree_adj]
  fin_cases v
  · exact absurd rfl hv
  all_goals decide

private lemma extBranchTree_treeEdge_eq {v : Fin 7} (hv : v ≠ 0) :
    treeEdge isTree_extBranchTree 0 v = s(extBranchParent v, v) := by
  rw [treeEdge_def, extBranchTree_treeParent_eq hv]

private lemma extBranch_single_eq (x : Fin 6) (hx : x ∈ ({1, 3, 5} : Finset (Fin 6))) :
    (branchGraph.edgeBoundaryFinset
      (Finset.univ.filter fun u : Fin 6 ↦ decide (x ∈ branchSupport u))).card =
    (extBranchGraph.edgeBoundaryFinset
      (Finset.univ.filter fun u : Fin 7 ↦
        decide ((⟨x.1, by omega⟩ : Fin 7) ∈ extBranchSupport u))).card := by
  fin_cases x <;> revert hx <;> decide

private lemma extBranch_two_eq (x y : Fin 6)
    (hx : x ∈ ({1, 3, 5} : Finset (Fin 6))) (hy : y ∈ ({1, 3, 5} : Finset (Fin 6)))
    (hxy : x ≠ y) :
    (branchGraph.edgeBoundaryFinset (symmDiff
      (Finset.univ.filter fun u : Fin 6 ↦ decide (x ∈ branchSupport u))
      (Finset.univ.filter fun u : Fin 6 ↦ decide (y ∈ branchSupport u)))).card =
    (extBranchGraph.edgeBoundaryFinset (symmDiff
      (Finset.univ.filter fun u : Fin 7 ↦
        decide ((⟨x.1, by omega⟩ : Fin 7) ∈ extBranchSupport u))
      (Finset.univ.filter fun u : Fin 7 ↦
        decide ((⟨y.1, by omega⟩ : Fin 7) ∈ extBranchSupport u)))).card := by
  fin_cases x <;> fin_cases y <;> revert hx hy hxy <;> decide

private lemma extBranch_anc_iff (x y : Fin 6)
    (hx : x ∈ ({1, 3, 5} : Finset (Fin 6))) (hy : y ∈ ({1, 3, 5} : Finset (Fin 6))) :
    (x ∈ branchSupport y ↔ (⟨x.1, by omega⟩ : Fin 7) ∈ extBranchSupport ⟨y.1, by omega⟩) := by
  fin_cases x <;> fin_cases y <;> revert hx hy <;> decide

/-- **Cross-Graph Equivalence Witness (`Fin 6` vs `Fin 7`)**:
establishes joint non-vacuity of all hypotheses in `card_edgeBoundaryFinset_eq_of_equiv` and
`card_edgeBoundaryFinset_eq_of_twoRespecting_equiv` on two non-isomorphic graphs (`branchGraph` on
`Fin 6` and `extBranchGraph` on `Fin 7`), showing both `A = {1, 2, 5} ⊆ Fin 6` and
`A' = {1, 2, 5} ⊆ Fin 7` are 3-respecting cuts with equal cardinality `6`. -/
theorem cross_graph_equiv_witness :
    let hT₁ := isTree_branchTree
    let hT₂ := isTree_extBranchTree
    let S₁ : Finset (Fin 6) := {1, 3, 5}
    let S₂ : Finset (Fin 7) := {1, 3, 5}
    let A₁ : Finset (Fin 6) := {1, 2, 5}
    let A₂ : Finset (Fin 7) := {1, 2, 5}
    ∃ (e : S₁ ≃ S₂),
      branchTree.edgeFinset ∩ branchGraph.edgeBoundaryFinset A₁ = S₁.image (treeEdge hT₁ 0) ∧
      extBranchTree.edgeFinset ∩ extBranchGraph.edgeBoundaryFinset A₂ = S₂.image (treeEdge hT₂ 0) ∧
      (∀ x : S₁, singleGamma branchGraph hT₁ 0 x.1 = singleGamma extBranchGraph hT₂ 0 (e x).1) ∧
      (∀ x y : S₁, x.1 ≠ y.1 →
        (branchGraph.edgeBoundaryFinset
          (symmDiff (descFinset hT₁ 0 x.1) (descFinset hT₁ 0 y.1))).card =
        (extBranchGraph.edgeBoundaryFinset
          (symmDiff (descFinset hT₂ 0 (e x).1) (descFinset hT₂ 0 (e y).1))).card) ∧
      (∀ x y : S₁,
        (x.1 ∈ (hT₁.uniquePath 0 y.1).support ↔
          (e x).1 ∈ (hT₂.uniquePath 0 (e y).1).support)) ∧
      (branchGraph.edgeBoundaryFinset A₁).card = (extBranchGraph.edgeBoundaryFinset A₂).card ∧
      (extBranchGraph.edgeBoundaryFinset A₂).card = 6 := by
  intro hT₁ hT₂ S₁ S₂ A₁ A₂
  let e : S₁ ≃ S₂ :=
    { toFun := fun x ↦ ⟨⟨x.1.1, by omega⟩, by
        have hx := x.2
        fin_cases x <;> decide⟩
      invFun := fun y ↦ ⟨⟨y.1.1, by
        have hy := y.2
        fin_cases y <;> decide⟩, by
        have hy := y.2
        fin_cases y <;> decide⟩
      left_inv := fun x ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun y ↦ Subtype.ext (Fin.ext rfl) }
  have hcut₁ :
      branchTree.edgeFinset ∩ branchGraph.edgeBoundaryFinset A₁ = S₁.image (treeEdge hT₁ 0) := by
    have himg : S₁.image (treeEdge hT₁ 0) =
        ({s(0, 1), s(1, 3), s(0, 5)} : Finset (Sym2 (Fin 6))) := by
      ext edge
      simp only [S₁, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · rw [branchTree_treeEdge_eq (by decide)]; decide
        · rw [branchTree_treeEdge_eq (by decide)]; decide
        · rw [branchTree_treeEdge_eq (by decide)]; decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, branchTree_treeEdge_eq (by decide)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), branchTree_treeEdge_eq (by decide)⟩
        · exact ⟨5, Or.inr (Or.inr rfl), branchTree_treeEdge_eq (by decide)⟩
    rw [himg]
    decide
  have hcut₂ :
      extBranchTree.edgeFinset ∩ extBranchGraph.edgeBoundaryFinset A₂ =
        S₂.image (treeEdge hT₂ 0) := by
    have himg : S₂.image (treeEdge hT₂ 0) =
        ({s(0, 1), s(1, 3), s(0, 5)} : Finset (Sym2 (Fin 7))) := by
      ext edge
      simp only [S₂, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨x, rfl | rfl | rfl, rfl⟩
        · rw [extBranchTree_treeEdge_eq (by decide)]; decide
        · rw [extBranchTree_treeEdge_eq (by decide)]; decide
        · rw [extBranchTree_treeEdge_eq (by decide)]; decide
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, extBranchTree_treeEdge_eq (by decide)⟩
        · exact ⟨3, Or.inr (Or.inl rfl), extBranchTree_treeEdge_eq (by decide)⟩
        · exact ⟨5, Or.inr (Or.inr rfl), extBranchTree_treeEdge_eq (by decide)⟩
    rw [himg]
    decide
  have hsingle :
      ∀ x : S₁, singleGamma branchGraph hT₁ 0 x.1 = singleGamma extBranchGraph hT₂ 0 (e x).1 := by
    intro ⟨x, hx⟩
    rw [singleGamma_def, singleGamma_def, branchTree_descFinset_eq, extBranchTree_descFinset_eq]
    exact extBranch_single_eq x hx
  have htwo : ∀ x y : S₁, x.1 ≠ y.1 →
      (branchGraph.edgeBoundaryFinset
        (symmDiff (descFinset hT₁ 0 x.1) (descFinset hT₁ 0 y.1))).card =
      (extBranchGraph.edgeBoundaryFinset
        (symmDiff (descFinset hT₂ 0 (e x).1) (descFinset hT₂ 0 (e y).1))).card := by
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [branchTree_descFinset_eq, branchTree_descFinset_eq,
      extBranchTree_descFinset_eq, extBranchTree_descFinset_eq]
    exact extBranch_two_eq x y hx hy hxy
  have hanc : ∀ x y : S₁,
      (x.1 ∈ (hT₁.uniquePath 0 y.1).support ↔
        (e x).1 ∈ (hT₂.uniquePath 0 (e y).1).support) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    rw [branchTree_uniquePath_support, extBranchTree_uniquePath_support]
    exact extBranch_anc_iff x y hx hy
  have heq : (branchGraph.edgeBoundaryFinset A₁).card =
    (extBranchGraph.edgeBoundaryFinset A₂).card :=
    card_edgeBoundaryFinset_eq_of_twoRespecting_equiv branchTree_le_branchGraph hT₁ 0 A₁ S₁ hcut₁
      extBranchTree_le_extBranchGraph hT₂ 0 A₂ S₂ hcut₂ e hsingle htwo hanc
  have hcard₂ : (extBranchGraph.edgeBoundaryFinset A₂).card = 6 := by decide
  exact ⟨e, hcut₁, hcut₂, hsingle, htwo, hanc, heq, hcard₂⟩

end CrossGraphEquivWitness

end Papers.arxiv_2210_13320

end
