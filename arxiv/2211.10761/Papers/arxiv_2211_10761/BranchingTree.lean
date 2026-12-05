module
/- Source paper attribution (adapted work):
Author: Mykhailo Zarichnyi
Title: There is no universal proper metric spaces for asymptotic dimension 1
Source: arXiv:2211.10761 (2022-11-19), https://arxiv.org/abs/2211.10761
Copyright © 2022 Mykhailo Zarichnyi (retained under the license).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Distributed without warranties (see Section 5 of CC BY 4.0).
Modifications: this Lean 4 module is an AI-generated formalization adapted from the source
preprint; no endorsement by the original author is implied. -/

public import Papers.arxiv_2211_10761.Defs
public import Papers.arxiv_2211_10761.TreeOne

import PaperLib.Topology.Coarse.AssouadNagataProduct

/-!
# Glued Scaled Branching Tree $S(\psi)$ and Isometric Branch Embeddings

This module develops the metric-tree geometry and scaled branch embeddings for Zarichnyi's glued
tree $S(\psi)$ (`ZarichnyiTreeS ψ`, defined in `Papers.arxiv_2211_10761.Defs`) parameterized by a
branching-multiplicity sequence $\psi : \mathbb{N} \to \mathbb{N}$:

1. **Metric properties of $S(\psi)$**:
   - Definitional and field-unfolding API for `zarichnyiSRootedTree`, `zarichnyiSGluing`,
     `branchRoot`, and `branchLeaf`.
   - Proof that `ZarichnyiTreeS ψ` is proper (`properSpace_zarichnyiTreeS`), a metric tree
     (`isRealTree_zarichnyiTreeS`), geodesic (`isGeodesicSpace_zarichnyiTreeS`), of asymptotic
     dimension at most $1$ (`hasAsymptoticDimLE_one_zarichnyiTreeS`), and nontrivial
     (`nontrivial_zarichnyiTreeS`, `instNontrivialZarichnyiTreeS`).
2. **Isometric branch embeddings $k T_1(\psi) \hookrightarrow S(\psi)$**:
   - `embedScaledTree` and `isometry_embedScaledTree`: explicit isometric embeddings of the
     rescaled tree `WithScaledDist (k : ℝ) (TreeOneSpace ψ)` ($k \ge 1$) onto the $k$-th branch
     attached at $y_k = k - 1$, carrying `treeOneRoot ψ` to `branchRoot ψ k hk` and each level-`n`
     leaf to `branchLeaf ψ k hk n hn a` at distance $k n$ from $y_k$ (`dist_branchRoot_branchLeaf`)
     and mutual distance $2 k$ (`dist_branchLeaf_ne`).

## Main declarations

- `zarichnyiSRootedTree_root`, `zarichnyiSRootedTree_parent_mainSpine_zero`,
  `zarichnyiSRootedTree_parent_mainSpine_succ`, `zarichnyiSRootedTree_parent_branch`,
  `zarichnyiSRootedTree_depth_mainSpine`, `zarichnyiSRootedTree_depth_branch`
- `zarichnyiSGluing_tree`, `zarichnyiSGluing_edgeLen_mainSpine`, `zarichnyiSGluing_edgeLen_branch`
- `properSpace_zarichnyiTreeS`, `isRealTree_zarichnyiTreeS`, `isGeodesicSpace_zarichnyiTreeS`,
  `hasAsymptoticDimLE_one_zarichnyiTreeS`, `nontrivial_zarichnyiTreeS`,
  `instNontrivialZarichnyiTreeS`
- `branchRoot_def`, `branchLeaf_def`, `embedScaledTree`, `isometry_embedScaledTree`,
  `embedScaledTree_root`, `embedScaledTree_leaf`, `dist_branchRoot_branchLeaf`,
  `dist_branchLeaf_ne`

## Source correspondence

- `main.tex` (`arXiv:2211.10761`, 2022-11-19), Section 3, proof of
  the main theorem, lines 142--147: construction of the glued tree $S$ containing isometric copies
  of $T_k = k T_1$ attached at $y_k = k - 1$.

## Formalization notes

None.
-/

public section

open Set Metric

namespace Papers.arxiv_2211_10761

/-! ### 1. Glued Scaled Branching Tree $S(\psi)$ -/

section ZarichnyiTreeS

/-- Root of `zarichnyiSRootedTree ψ`. -/
@[simp, grind =]
theorem zarichnyiSRootedTree_root (ψ : ℕ → ℕ) :
    (zarichnyiSRootedTree ψ).root = .mainSpine 0 := rfl

/-- Parent of the root `.mainSpine 0` in `zarichnyiSRootedTree ψ`. -/
@[simp, grind =]
theorem zarichnyiSRootedTree_parent_mainSpine_zero (ψ : ℕ → ℕ) :
    (zarichnyiSRootedTree ψ).parent (.mainSpine 0) = .mainSpine 0 := rfl

/-- Parent of a positive spine vertex `.mainSpine (m + 1)` in `zarichnyiSRootedTree ψ`. -/
@[simp, grind =]
theorem zarichnyiSRootedTree_parent_mainSpine_succ (ψ : ℕ → ℕ) (m : ℕ) :
    (zarichnyiSRootedTree ψ).parent (.mainSpine (m + 1)) = .mainSpine m := rfl

/-- Parent of a branch vertex `.branch n hn v hv` in `zarichnyiSRootedTree ψ`. -/
theorem zarichnyiSRootedTree_parent_branch (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (v : TreeOneIdx ψ) (hv : v ≠ .spine 0) :
    (zarichnyiSRootedTree ψ).parent (.branch n hn v hv) =
      if hpar : (treeOneRootedTree ψ).parent v = .spine 0 then
        ZarichnyiSIdx.mainSpine (n - 1)
      else
        ZarichnyiSIdx.branch n hn ((treeOneRootedTree ψ).parent v) hpar := rfl

/-- Depth of a main-spine vertex `.mainSpine m` in `zarichnyiSRootedTree ψ`. -/
@[simp, grind =]
theorem zarichnyiSRootedTree_depth_mainSpine (ψ : ℕ → ℕ) (m : ℕ) :
    (zarichnyiSRootedTree ψ).depth (.mainSpine m) = m := rfl

/-- Depth of a branch vertex `.branch n hn v hv` in `zarichnyiSRootedTree ψ`. -/
@[simp, grind =]
theorem zarichnyiSRootedTree_depth_branch (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (v : TreeOneIdx ψ) (hv : v ≠ .spine 0) :
    (zarichnyiSRootedTree ψ).depth (.branch n hn v hv) =
      (n - 1) + (treeOneRootedTree ψ).depth v := rfl

/-- Underlying rooted tree index of `zarichnyiSGluing ψ`. -/
@[simp, grind =]
theorem zarichnyiSGluing_tree (ψ : ℕ → ℕ) :
    (zarichnyiSGluing ψ).tree = zarichnyiSRootedTree ψ := rfl

/-- Every main-spine edge of `zarichnyiSGluing ψ` has length `1`. -/
@[simp, grind =]
theorem zarichnyiSGluing_edgeLen_mainSpine (ψ : ℕ → ℕ) (m : ℕ) :
    (zarichnyiSGluing ψ).edgeLen (.mainSpine m) = 1 := rfl

/-- Every edge inside the `n`-th branch of `zarichnyiSGluing ψ` has length `n`. -/
@[simp, grind =]
theorem zarichnyiSGluing_edgeLen_branch (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n)
    (v : TreeOneIdx ψ) (hv : v ≠ .spine 0) :
    (zarichnyiSGluing ψ).edgeLen (.branch n hn v hv) = (n : ℝ) := rfl

private lemma finite_children_treeOne (ψ : ℕ → ℕ) (j : TreeOneIdx ψ) :
    {i : TreeOneIdx ψ | (treeOneRootedTree ψ).parent i = j}.Finite := by
  cases j with
  | leaf _ _ _ =>
    refine finite_empty.subset fun i hi ↦ ?_
    rw [mem_ofPred_eq] at hi
    cases i with
    | spine m =>
      cases m with
      | zero => rw [treeOneRootedTree_parent_spine_zero] at hi; cases hi
      | succ m => rw [treeOneRootedTree_parent_spine_succ] at hi; cases hi
    | leaf _ _ _ => rw [treeOneRootedTree_parent_leaf] at hi; cases hi
  | spine m =>
    have hfin : ({TreeOneIdx.spine 0, TreeOneIdx.spine (m + 1)} ∪
        range (fun a : Fin (ψ (m + 1)) ↦ TreeOneIdx.leaf (m + 1) (Nat.succ_pos m) a)).Finite :=
      ((finite_singleton _).insert _).union (finite_range _)
    refine hfin.subset fun i hi ↦ ?_
    rw [mem_ofPred_eq] at hi
    cases i with
    | spine k =>
      cases k with
      | zero => exact Or.inl (mem_insert _ _)
      | succ k =>
        rw [treeOneRootedTree_parent_spine_succ] at hi
        injection hi with hkm; subst hkm
        exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
    | leaf k _ a =>
      rw [treeOneRootedTree_parent_leaf] at hi
      injection hi with hkm
      have hk_eq : k = m + 1 := by omega
      subst hk_eq
      exact Or.inr ⟨a, rfl⟩

private lemma finite_children_zarichnyiS (ψ : ℕ → ℕ) (j : ZarichnyiSIdx ψ) :
    {i : ZarichnyiSIdx ψ | (zarichnyiSRootedTree ψ).parent i = j}.Finite := by
  cases j with
  | mainSpine m =>
    let C₀ : Set (TreeOneIdx ψ) :=
      {v : TreeOneIdx ψ | v ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent v = .spine 0}
    have hC₀ : C₀.Finite := (finite_children_treeOne ψ (.spine 0)).subset fun _ h ↦ h.2
    have _ : Finite C₀ := hC₀.to_subtype
    have hfin : ({ZarichnyiSIdx.mainSpine 0, ZarichnyiSIdx.mainSpine (m + 1)} ∪
        range (fun u : C₀ ↦
          ZarichnyiSIdx.branch (m + 1) (Nat.succ_pos m) u.1 u.2.1)).Finite :=
      ((finite_singleton _).insert _).union (finite_range _)
    refine hfin.subset fun i hi ↦ ?_
    cases i with
    | mainSpine k =>
      cases k with
      | zero => exact Or.inl (mem_insert _ _)
      | succ k =>
        injection hi with hkm; subst hkm
        exact Or.inl (mem_insert_of_mem _ (mem_singleton _))
    | branch n hn v hv =>
      change (zarichnyiSRootedTree ψ).parent (.branch n hn v hv) = .mainSpine m at hi
      rw [zarichnyiSRootedTree_parent_branch] at hi
      by_cases hpar : (treeOneRootedTree ψ).parent v = .spine 0
      · simp only [hpar, ↓reduceDIte] at hi
        injection hi with hnm
        have hn_eq : n = m + 1 := by omega
        subst hn_eq
        exact Or.inr ⟨⟨v, hv, hpar⟩, rfl⟩
      · simp only [hpar, ↓reduceDIte] at hi; cases hi
  | branch n hn w _ =>
    let Cw : Set (TreeOneIdx ψ) :=
      {v : TreeOneIdx ψ | v ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent v = w}
    have hCw : Cw.Finite := (finite_children_treeOne ψ w).subset fun _ h ↦ h.2
    have _ : Finite Cw := hCw.to_subtype
    refine (finite_range (fun u : Cw ↦ ZarichnyiSIdx.branch n hn u.1 u.2.1)).subset fun i hi ↦ ?_
    cases i with
    | mainSpine k => cases k <;> cases hi
    | branch n' hn' v hv =>
      change (zarichnyiSRootedTree ψ).parent (.branch n' hn' v hv) = .branch n hn w _ at hi
      rw [zarichnyiSRootedTree_parent_branch] at hi
      by_cases hpar : (treeOneRootedTree ψ).parent v = .spine 0
      · simp only [hpar, ↓reduceDIte] at hi; cases hi
      · simp only [hpar, ↓reduceDIte] at hi
        injection hi with hn_eq hp_eq; subst hn_eq
        exact ⟨⟨v, hv, hp_eq⟩, rfl⟩

/-- `ZarichnyiTreeS ψ` is a proper metric space for every multiplicity function
`ψ : ℕ → ℕ`. -/
theorem properSpace_zarichnyiTreeS (ψ : ℕ → ℕ) : ProperSpace (ZarichnyiTreeS ψ) :=
  let _ : ∀ i : ZarichnyiSIdx ψ, ProperSpace ((zarichnyiSGluing ψ).X i) :=
    fun _ ↦ (inferInstance : ProperSpace PUnit)
  TreeGluedSpace.properSpace_of_finite_children_of_edgeLen_ge (zarichnyiSGluing ψ)
    (finite_children_zarichnyiS ψ) ⟨1, zero_lt_one, fun i _ ↦ by
      cases i with
      | mainSpine _ => exact le_rfl
      | branch n hn _ _ => exact Nat.one_le_cast.mpr hn⟩

private lemma isRealTree_punit : IsRealTree PUnit where
  exists_isGeodesicSegment x y := by
    cases x; cases y
    exact ⟨fun _ ↦ PUnit.unit, TauCeti.isGeodesicSegment_const PUnit.unit⟩
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl PUnit.unit fun x y z ↦ by
        cases x; cases y; cases z; simp

/-- `ZarichnyiTreeS ψ` is a metric tree (`IsRealTree`). -/
theorem isRealTree_zarichnyiTreeS (ψ : ℕ → ℕ) : IsRealTree (ZarichnyiTreeS ψ) :=
  let _ : ∀ i : ZarichnyiSIdx ψ, IsRealTree ((zarichnyiSGluing ψ).X i) := fun _ ↦ isRealTree_punit
  TreeGluedSpace.isRealTree (zarichnyiSGluing ψ)

/-- `ZarichnyiTreeS ψ` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
theorem isGeodesicSpace_zarichnyiTreeS (ψ : ℕ → ℕ) :
    TauCeti.IsGeodesicSpace (ZarichnyiTreeS ψ) :=
  (isRealTree_zarichnyiTreeS ψ).toIsGeodesicSpace

/-- `ZarichnyiTreeS ψ` has asymptotic dimension at most `1`. -/
theorem hasAsymptoticDimLE_one_zarichnyiTreeS (ψ : ℕ → ℕ) :
    @CoarseSpace.HasAsymptoticDimLE 1 (ZarichnyiTreeS ψ) (CoarseSpace.ofPseudoMetricSpace _) :=
  let _ : IsRealTree (ZarichnyiTreeS ψ) := isRealTree_zarichnyiTreeS ψ
  (IsRealTree.hasAssouadNagataDimLE_one (ZarichnyiTreeS ψ)).hasAsymptoticDimLE

/-- `ZarichnyiTreeS ψ` is nontrivial, witnessed by `.mainSpine 0` and `.mainSpine 1`. -/
theorem nontrivial_zarichnyiTreeS (ψ : ℕ → ℕ) : Nontrivial (ZarichnyiTreeS ψ) :=
  ⟨.piecePt (.mainSpine 0) PUnit.unit, .piecePt (.mainSpine 1) PUnit.unit, fun h ↦ by cases h⟩

scoped instance instNontrivialZarichnyiTreeS (ψ : ℕ → ℕ) : Nontrivial (ZarichnyiTreeS ψ) :=
  nontrivial_zarichnyiTreeS ψ

/-- Definitional unfolding of `branchRoot ψ k hk`. -/
theorem branchRoot_def (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    branchRoot ψ k hk = TreeGluedSpace.piecePt (.mainSpine (k - 1)) PUnit.unit := rfl

/-- Definitional unfolding of `branchLeaf ψ k hk n hn a`. -/
theorem branchLeaf_def (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) (a : Fin (ψ n)) :
    branchLeaf ψ k hk n hn a =
      TreeGluedSpace.piecePt (.branch k hk (.leaf n hn a) (by intro h; cases h)) PUnit.unit := rfl

/-! ### 2. Isometric Branch Embeddings $k T_1(\psi) \hookrightarrow S(\psi)$ -/

/-- Canonical embedding of the $k$-rescaled branching tree
`WithScaledDist (k : ℝ) (TreeOneSpace ψ)` ($k \ge 1$) onto the $k$-th branch
$T_k = k T_1(\psi)$ attached at $y_k = k - 1$ inside `ZarichnyiTreeS ψ`. -/
def embedScaledTree (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    WithScaledDist (k : ℝ) (TreeOneSpace ψ) → ZarichnyiTreeS ψ := fun x ↦
  match ofWithScaledDist x with
  | .piecePt (.spine 0) _ => branchRoot ψ k hk
  | .piecePt (.spine (m + 1)) _ =>
    TreeGluedSpace.piecePt (.branch k hk (.spine (m + 1)) (by intro h; cases h)) PUnit.unit
  | .piecePt (.leaf n hn a) _ => branchLeaf ψ k hk n hn a
  | .edgePt v hv t ht =>
    TreeGluedSpace.edgePt (.branch k hk v hv) (by intro h; cases h) ((k : ℝ) * t)
      ⟨mul_pos (Nat.cast_pos.mpr hk) ht.1, by
        change (k : ℝ) * t < (k : ℝ)
        exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hk) ht.2⟩

private def embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (v : TreeOneIdx ψ) :
    ZarichnyiSIdx ψ :=
  match v with
  | .spine 0 => .mainSpine (k - 1)
  | .spine (m + 1) => .branch k hk (.spine (m + 1)) (by intro h; cases h)
  | .leaf n hn a => .branch k hk (.leaf n hn a) (by intro h; cases h)

private lemma embedBranchIdx_root (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    embedBranchIdx ψ k hk (.spine 0) = .mainSpine (k - 1) := rfl

private lemma embedBranchIdx_of_ne_root {ψ : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) {v : TreeOneIdx ψ}
    (hv : v ≠ .spine 0) :
    embedBranchIdx ψ k hk v = .branch k hk v hv := by
  cases v with
  | spine m => cases m with | zero => exact absurd rfl hv | succ _ => rfl
  | leaf _ _ _ => rfl

private lemma embedScaledTree_piecePt (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (v : TreeOneIdx ψ)
    (p : (treeOneGluing ψ).X v) :
    embedScaledTree ψ k hk (toWithScaledDist (TreeGluedSpace.piecePt v p)) =
      TreeGluedSpace.piecePt (embedBranchIdx ψ k hk v)
        ((zarichnyiSGluing ψ).attachChild (embedBranchIdx ψ k hk v)) := by
  cases v with
  | spine m => cases m <;> rfl
  | leaf _ _ _ => rfl

private lemma embedScaledTree_edgePt (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (v : TreeOneIdx ψ)
    (hv : v ≠ (treeOneGluing ψ).tree.root) (t : ℝ)
    (ht : 0 < t ∧ t < (treeOneGluing ψ).edgeLen v) :
    embedScaledTree ψ k hk (toWithScaledDist (TreeGluedSpace.edgePt v hv t ht)) =
      TreeGluedSpace.edgePt (D := zarichnyiSGluing ψ) (.branch k hk v hv) (by intro h; cases h)
        ((k : ℝ) * t) ⟨mul_pos (Nat.cast_pos.mpr hk) ht.1, by
          change (k : ℝ) * t < (k : ℝ)
          exact mul_lt_of_lt_one_right (Nat.cast_pos.mpr hk) ht.2⟩ := rfl

private lemma embedBranchIdx_injective (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (embedBranchIdx ψ k hk) := by
  intro u v huv
  by_cases hu : u = .spine 0 <;> by_cases hv : v = .spine 0
  · rw [hu, hv]
  · rw [hu, embedBranchIdx_root, embedBranchIdx_of_ne_root hk hv] at huv; cases huv
  · rw [hv, embedBranchIdx_root, embedBranchIdx_of_ne_root hk hu] at huv; cases huv
  · rw [embedBranchIdx_of_ne_root hk hu, embedBranchIdx_of_ne_root hk hv] at huv
    injection huv

private lemma parent_embedBranchIdx_of_ne_root {ψ : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) {v : TreeOneIdx ψ}
    (hv : v ≠ .spine 0) :
    (zarichnyiSRootedTree ψ).parent (embedBranchIdx ψ k hk v) =
      embedBranchIdx ψ k hk ((treeOneRootedTree ψ).parent v) := by
  rw [embedBranchIdx_of_ne_root hk hv, zarichnyiSRootedTree_parent_branch]
  by_cases hpar : (treeOneRootedTree ψ).parent v = .spine 0
  · simp only [hpar, ↓reduceDIte, embedBranchIdx_root]
  · simp only [hpar, ↓reduceDIte, embedBranchIdx_of_ne_root hk hpar]

private lemma depth_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (v : TreeOneIdx ψ) :
    (zarichnyiSRootedTree ψ).depth (embedBranchIdx ψ k hk v) =
      (k - 1) + (treeOneRootedTree ψ).depth v := by
  by_cases hv : v = .spine 0
  · subst hv; simp [embedBranchIdx_root]
  · rw [embedBranchIdx_of_ne_root hk hv, zarichnyiSRootedTree_depth_branch]

private lemma anc_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (m : ℕ) {v : TreeOneIdx ψ}, m ≤ (treeOneRootedTree ψ).depth v →
      (zarichnyiSRootedTree ψ).anc m (embedBranchIdx ψ k hk v) =
        embedBranchIdx ψ k hk ((treeOneRootedTree ψ).anc m v)
  | 0, _, _ => rfl
  | m + 1, v, hm => by
    have hv : v ≠ .spine 0 := (treeOneRootedTree ψ).ne_root_of_depth_pos (by omega)
    have hdp := (treeOneRootedTree ψ).depth_parent v hv
    rw [RootedTreeIndex.anc_succ_right, RootedTreeIndex.anc_succ_right,
      parent_embedBranchIdx_of_ne_root hk hv]
    exact anc_embedBranchIdx ψ k hk m (by omega)

private lemma ancAt_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) {v : TreeOneIdx ψ} {d : ℕ}
    (hd : d ≤ (treeOneRootedTree ψ).depth v) :
    (zarichnyiSRootedTree ψ).ancAt (embedBranchIdx ψ k hk v) ((k - 1) + d) =
      embedBranchIdx ψ k hk ((treeOneRootedTree ψ).ancAt v d) := by
  rw [RootedTreeIndex.ancAt_def, RootedTreeIndex.ancAt_def, depth_embedBranchIdx,
    show (k - 1) + (treeOneRootedTree ψ).depth v - ((k - 1) + d) =
      (treeOneRootedTree ψ).depth v - d by omega]
  exact anc_embedBranchIdx ψ k hk _ (Nat.sub_le _ _)

private lemma lcaDepth_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (u v : TreeOneIdx ψ) :
    (zarichnyiSRootedTree ψ).lcaDepth (embedBranchIdx ψ k hk u) (embedBranchIdx ψ k hk v) =
      (k - 1) + (treeOneRootedTree ψ).lcaDepth u v := by
  set d := (treeOneRootedTree ψ).lcaDepth u v
  have hdu : d ≤ (treeOneRootedTree ψ).depth u := (treeOneRootedTree ψ).lcaDepth_le_left u v
  have hdv : d ≤ (treeOneRootedTree ψ).depth v := (treeOneRootedTree ψ).lcaDepth_le_right u v
  have hge : (k - 1) + d ≤
      (zarichnyiSRootedTree ψ).lcaDepth (embedBranchIdx ψ k hk u) (embedBranchIdx ψ k hk v) := by
    refine (zarichnyiSRootedTree ψ).le_lcaDepth_iff.mpr ⟨?_, ?_, ?_⟩
    · rw [depth_embedBranchIdx]; omega
    · rw [depth_embedBranchIdx]; omega
    · rw [ancAt_embedBranchIdx ψ k hk hdu, ancAt_embedBranchIdx ψ k hk hdv,
        (treeOneRootedTree ψ).ancAt_lcaDepth]
  refine le_antisymm ?_ hge
  set D := (zarichnyiSRootedTree ψ).lcaDepth (embedBranchIdx ψ k hk u) (embedBranchIdx ψ k hk v)
  obtain ⟨hDu, hDv, hancD⟩ := (zarichnyiSRootedTree ψ).le_lcaDepth_iff.mp (le_refl D)
  rw [depth_embedBranchIdx] at hDu hDv
  have hD_split : D = (k - 1) + (D - (k - 1)) := by omega
  have hdu' : D - (k - 1) ≤ (treeOneRootedTree ψ).depth u := by omega
  have hdv' : D - (k - 1) ≤ (treeOneRootedTree ψ).depth v := by omega
  rw [hD_split, ancAt_embedBranchIdx ψ k hk hdu', ancAt_embedBranchIdx ψ k hk hdv'] at hancD
  have hle_d : D - (k - 1) ≤ d :=
    (treeOneRootedTree ψ).le_lcaDepth_iff.mpr
      ⟨hdu', hdv', embedBranchIdx_injective ψ k hk hancD⟩
  omega

private lemma isAnc_embedBranchIdx_iff (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (u v : TreeOneIdx ψ) :
    (zarichnyiSRootedTree ψ).IsAnc (embedBranchIdx ψ k hk u) (embedBranchIdx ψ k hk v) ↔
      (treeOneRootedTree ψ).IsAnc u v := by
  rw [← (zarichnyiSRootedTree ψ).lcaDepth_eq_left_iff,
    ← (treeOneRootedTree ψ).lcaDepth_eq_left_iff, lcaDepth_embedBranchIdx, depth_embedBranchIdx]
  omega

private lemma upWalk_congr_subsingleton {I : Type*} (D : TreeGluing I)
    (hsub : ∀ i, Subsingleton (D.X i)) {i j : I} (hij : i = j) (x : D.X i) (y : D.X j)
    (m : ℕ) :
    TreeGluedSpace.upWalk D i x m = TreeGluedSpace.upWalk D j y m := by
  subst hij; rw [(hsub i).elim x y]

private lemma upWalk_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (m : ℕ) {v : TreeOneIdx ψ}, m ≤ (treeOneRootedTree ψ).depth v →
      (TreeGluedSpace.upWalk (zarichnyiSGluing ψ) (embedBranchIdx ψ k hk v)
          ((zarichnyiSGluing ψ).attachChild (embedBranchIdx ψ k hk v)) m).1 =
        (k : ℝ) * (TreeGluedSpace.upWalk (treeOneGluing ψ) v
          ((treeOneGluing ψ).attachChild v) m).1
  | 0, _, _ => by
    rw [TreeGluedSpace.upWalk_zero, TreeGluedSpace.upWalk_zero]
    dsimp only; ring
  | m + 1, v, hm => by
    have hv : v ≠ .spine 0 := (treeOneRootedTree ψ).ne_root_of_depth_pos (by omega)
    have hdp := (treeOneRootedTree ψ).depth_parent v hv
    rw [TreeGluedSpace.upWalk_succ_left, TreeGluedSpace.upWalk_succ_left, dist_self, dist_self,
      zero_add, zero_add]
    have hparS : (zarichnyiSGluing ψ).tree.parent (embedBranchIdx ψ k hk v) =
        embedBranchIdx ψ k hk ((treeOneRootedTree ψ).parent v) :=
      parent_embedBranchIdx_of_ne_root hk hv
    have hedgeS : (zarichnyiSGluing ψ).edgeLen (embedBranchIdx ψ k hk v) = (k : ℝ) := by
      rw [embedBranchIdx_of_ne_root hk hv, zarichnyiSGluing_edgeLen_branch]
    have hwalkS := congrArg Prod.fst (upWalk_congr_subsingleton (zarichnyiSGluing ψ)
      (fun _ ↦ (inferInstance : Subsingleton PUnit)) hparS
      ((zarichnyiSGluing ψ).attachParent (embedBranchIdx ψ k hk v))
      ((zarichnyiSGluing ψ).attachChild
        (embedBranchIdx ψ k hk ((treeOneRootedTree ψ).parent v)))
      m)
    have hwalk1 := congrArg Prod.fst (upWalk_congr_subsingleton (treeOneGluing ψ)
      (fun _ ↦ (inferInstance : Subsingleton PUnit))
      (i := (treeOneGluing ψ).tree.parent v) (j := (treeOneRootedTree ψ).parent v) rfl
      ((treeOneGluing ψ).attachParent v)
      ((treeOneGluing ψ).attachChild ((treeOneRootedTree ψ).parent v)) m)
    have hrec :=
      upWalk_embedBranchIdx ψ k hk m (v := (treeOneRootedTree ψ).parent v) (by omega)
    rw [hedgeS, treeOneGluing_edgeLen, hwalkS, hwalk1, hrec]
    ring

private lemma vertDist_eq_upWalk_add {I : Type*} (D : TreeGluing I)
    (hsub : ∀ i, Subsingleton (D.X i)) (p q : Σ j, D.X j) :
    TreeGluedSpace.vertDist D p q =
      (TreeGluedSpace.upWalk D p.1 p.2 (D.tree.depth p.1 - D.tree.lcaDepth p.1 q.1)).1 +
        (TreeGluedSpace.upWalk D q.1 q.2
          (D.tree.depth q.1 - D.tree.lcaDepth p.1 q.1)).1 := by
  rw [TreeGluedSpace.vertDist_def]
  set d := D.tree.lcaDepth p.1 q.1
  set upP := (TreeGluedSpace.upWalk D p.1 p.2 (D.tree.depth p.1 - d)).2
  set upQ := (TreeGluedSpace.upWalk D q.1 q.2 (D.tree.depth q.1 - d)).2
  have hfst : upP.1 = upQ.1 := by
    simp only [upP, upQ, TreeGluedSpace.upWalk_vert_fst]
    exact D.tree.ancAt_lcaDepth p.1 q.1
  rcases hP : upP with ⟨i₁, x₁⟩
  rcases hQ : upQ with ⟨i₂, x₂⟩
  rw [hP, hQ] at hfst
  dsimp only at hfst ⊢
  subst hfst
  change _ + TreeGluedSpace.sigmaPieceDist D upP upQ + _ = _
  rw [hP, hQ, TreeGluedSpace.sigmaPieceDist_same, (hsub i₁).elim x₁ x₂, dist_self,
    add_zero]

private lemma vertDist_embedBranchIdx (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (p q : Σ j, (treeOneGluing ψ).X j) :
    TreeGluedSpace.vertDist (zarichnyiSGluing ψ)
        (TreeGluedSpace.chEnd (zarichnyiSGluing ψ) (embedBranchIdx ψ k hk p.1))
        (TreeGluedSpace.chEnd (zarichnyiSGluing ψ) (embedBranchIdx ψ k hk q.1)) =
      (k : ℝ) * TreeGluedSpace.vertDist (treeOneGluing ψ) p q := by
  rw [vertDist_eq_upWalk_add (zarichnyiSGluing ψ) (fun _ ↦ (inferInstance : Subsingleton PUnit)),
    vertDist_eq_upWalk_add (treeOneGluing ψ) (fun _ ↦ (inferInstance : Subsingleton PUnit))]
  dsimp only [TreeGluedSpace.chEnd_def, zarichnyiSGluing_tree, treeOneGluing_tree]
  rw [lcaDepth_embedBranchIdx, depth_embedBranchIdx, depth_embedBranchIdx]
  set d := (treeOneRootedTree ψ).lcaDepth p.1 q.1
  have hsub_u : (k - 1) + (treeOneRootedTree ψ).depth p.1 - ((k - 1) + d) =
      (treeOneRootedTree ψ).depth p.1 - d := by omega
  have hsub_v : (k - 1) + (treeOneRootedTree ψ).depth q.1 - ((k - 1) + d) =
      (treeOneRootedTree ψ).depth q.1 - d := by omega
  have hp1 := congrArg Prod.fst (upWalk_congr_subsingleton (treeOneGluing ψ)
    (fun _ ↦ (inferInstance : Subsingleton PUnit)) rfl p.2
    ((treeOneGluing ψ).attachChild p.1) ((treeOneRootedTree ψ).depth p.1 - d))
  have hq1 := congrArg Prod.fst (upWalk_congr_subsingleton (treeOneGluing ψ)
    (fun _ ↦ (inferInstance : Subsingleton PUnit)) rfl q.2
    ((treeOneGluing ψ).attachChild q.1) ((treeOneRootedTree ψ).depth q.1 - d))
  rw [hsub_u, hsub_v, hp1, hq1, upWalk_embedBranchIdx ψ k hk _ (Nat.sub_le _ _),
    upWalk_embedBranchIdx ψ k hk _ (Nat.sub_le _ _), mul_add]

/-- `embedScaledTree ψ k hk` is an isometric embedding from
`WithScaledDist (k : ℝ) (TreeOneSpace ψ)` into `ZarichnyiTreeS ψ`. -/
theorem isometry_embedScaledTree (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    let _ : Fact (0 < (k : ℝ)) := ⟨Nat.cast_pos.mpr hk⟩
    Isometry (embedScaledTree ψ k hk) := by
  let _ : Fact (0 < (k : ℝ)) := ⟨Nat.cast_pos.mpr hk⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let g : TreeOneSpace ψ → ZarichnyiTreeS ψ := fun z ↦
    embedScaledTree ψ k hk (toWithScaledDist z)
  have hg_piece : ∀ v p, g (TreeGluedSpace.piecePt v p) =
      TreeGluedSpace.piecePt (embedBranchIdx ψ k hk v)
        ((zarichnyiSGluing ψ).attachChild (embedBranchIdx ψ k hk v)) :=
    embedScaledTree_piecePt ψ k hk
  have hg_edge : ∀ v hv t ht, g (TreeGluedSpace.edgePt v hv t ht) =
      TreeGluedSpace.edgePt (D := zarichnyiSGluing ψ) (.branch k hk v hv)
        (by intro h; cases h) ((k : ℝ) * t) ⟨mul_pos hk_pos ht.1, by
          change (k : ℝ) * t < (k : ℝ); exact mul_lt_of_lt_one_right hk_pos ht.2⟩ :=
    embedScaledTree_edgePt ψ k hk
  have hlower : ∀ z : TreeOneSpace ψ,
      TreeGluedSpace.lowerIdx (zarichnyiSGluing ψ) (g z) =
        embedBranchIdx ψ k hk (TreeGluedSpace.lowerIdx (treeOneGluing ψ) z) := by
    intro z
    cases z with
    | piecePt v p => rw [hg_piece, TreeGluedSpace.lowerIdx_piecePt, TreeGluedSpace.lowerIdx_piecePt]
    | edgePt v hv t ht =>
      rw [hg_edge, TreeGluedSpace.lowerIdx_edgePt, TreeGluedSpace.lowerIdx_edgePt]
      exact (embedBranchIdx_of_ne_root hk hv).symm
  have hsel : ∀ u w : TreeOneSpace ψ,
      TreeGluedSpace.selectPortal (zarichnyiSGluing ψ) (g u) (g w) =
        TreeGluedSpace.selectPortal (treeOneGluing ψ) u w := by
    intro u w
    cases u with
    | piecePt v p =>
      rw [hg_piece, TreeGluedSpace.selectPortal_piecePt, TreeGluedSpace.selectPortal_piecePt]
    | edgePt v hv t ht =>
      rw [hg_edge, TreeGluedSpace.selectPortal_edgePt, TreeGluedSpace.selectPortal_edgePt,
        hlower w]
      have hiff : (zarichnyiSGluing ψ).tree.IsAnc (.branch k hk v hv)
          (embedBranchIdx ψ k hk (TreeGluedSpace.lowerIdx (treeOneGluing ψ) w)) ↔
          (treeOneGluing ψ).tree.IsAnc v (TreeGluedSpace.lowerIdx (treeOneGluing ψ) w) := by
        dsimp only [zarichnyiSGluing_tree, treeOneGluing_tree]
        rw [← embedBranchIdx_of_ne_root hk hv]
        exact isAnc_embedBranchIdx_iff ψ k hk v _
      by_cases h : (treeOneGluing ψ).tree.IsAnc v (TreeGluedSpace.lowerIdx (treeOneGluing ψ) w)
      · have h' := hiff.mpr h; simp only [h, h', decide_true]
      · have h' : ¬ (zarichnyiSGluing ψ).tree.IsAnc (.branch k hk v hv)
            (embedBranchIdx ψ k hk (TreeGluedSpace.lowerIdx (treeOneGluing ψ) w)) :=
          fun hc ↦ h (hiff.mp hc)
        simp only [h, h', decide_false]
  have hportal : ∀ (z : TreeOneSpace ψ) (b : Bool),
      TreeGluedSpace.portal (zarichnyiSGluing ψ) (g z) b =
        ((k : ℝ) * (TreeGluedSpace.portal (treeOneGluing ψ) z b).1,
          TreeGluedSpace.chEnd (zarichnyiSGluing ψ)
            (embedBranchIdx ψ k hk (TreeGluedSpace.portal (treeOneGluing ψ) z b).2.1)) := by
    intro z b
    cases z with
    | piecePt v p =>
      rw [hg_piece, TreeGluedSpace.portal_piecePt, TreeGluedSpace.portal_piecePt]
      exact Prod.ext (by dsimp only; ring) rfl
    | edgePt v hv t ht =>
      cases b
      · rw [hg_edge, TreeGluedSpace.portal_edgePt_false, TreeGluedSpace.portal_edgePt_false]
        refine Prod.ext rfl (Sigma.ext ?_ (heq_of_eq rfl))
        change (zarichnyiSRootedTree ψ).parent (.branch k hk v hv) =
          embedBranchIdx ψ k hk ((treeOneRootedTree ψ).parent v)
        rw [← embedBranchIdx_of_ne_root hk hv]
        exact parent_embedBranchIdx_of_ne_root hk hv
      · rw [hg_edge, TreeGluedSpace.portal_edgePt_true, TreeGluedSpace.portal_edgePt_true]
        have hedgeS : (zarichnyiSGluing ψ).edgeLen (.branch k hk v hv) = (k : ℝ) :=
          zarichnyiSGluing_edgeLen_branch ψ hk v hv
        rw [hedgeS, treeOneGluing_edgeLen]
        refine Prod.ext (by dsimp only; ring) (Sigma.ext ?_ (heq_of_eq rfl))
        exact (embedBranchIdx_of_ne_root hk hv).symm
  have hdist_g : ∀ u w : TreeOneSpace ψ, dist (g u) (g w) = (k : ℝ) * dist u w := by
    intro u w
    by_cases hsame : ∃ v hv t ht s hs,
        u = TreeGluedSpace.edgePt v hv t ht ∧ w = TreeGluedSpace.edgePt v hv s hs
    · rcases hsame with ⟨v, hv, t, ht, s, hs, rfl, rfl⟩
      rw [hg_edge, hg_edge, TreeGluedSpace.dist_edgePt_same, TreeGluedSpace.dist_edgePt_same,
        ← mul_sub, abs_mul, abs_of_pos hk_pos]
    · have hne_uw : ∀ v hv t ht s hs,
          u = TreeGluedSpace.edgePt v hv t ht → w = TreeGluedSpace.edgePt v hv s hs → False :=
        fun v hv t ht s hs hu hw ↦ hsame ⟨v, hv, t, ht, s, hs, hu, hw⟩
      have hne_g : ∀ i hi t' ht' s' hs',
          g u = TreeGluedSpace.edgePt i hi t' ht' →
            g w = TreeGluedSpace.edgePt i hi s' hs' → False := by
        intro i hi t' ht' s' hs' hgu hgw
        cases u with
        | piecePt v p => rw [hg_piece] at hgu; cases hgu
        | edgePt v₁ hv₁ t ht =>
          cases w with
          | piecePt v p => rw [hg_piece] at hgw; cases hgw
          | edgePt v₂ hv₂ s hs =>
            rw [hg_edge] at hgu; rw [hg_edge] at hgw
            cases hgu; cases hgw
            exact hne_uw v₁ hv₁ t ht s hs rfl rfl
      rw [TreeGluedSpace.dist_eq_selectPortal (zarichnyiSGluing ψ) hne_g,
        TreeGluedSpace.dist_eq_selectPortal (treeOneGluing ψ) hne_uw, hsel u w, hsel w u,
        TreeGluedSpace.portalPairDist_def, TreeGluedSpace.portalPairDist_def,
        hportal u _, hportal w _, vertDist_embedBranchIdx]
      dsimp only
      ring
  exact Isometry.of_dist_eq fun x y ↦ hdist_g (ofWithScaledDist x) (ofWithScaledDist y)

/-- `embedScaledTree ψ k hk` sends the scaled root `toWithScaledDist (treeOneRoot ψ)` to
`branchRoot ψ k hk`. -/
@[simp, grind =] theorem embedScaledTree_root (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    embedScaledTree ψ k hk (toWithScaledDist (treeOneRoot ψ)) = branchRoot ψ k hk := by
  exact embedScaledTree_piecePt ψ k hk (.spine 0) PUnit.unit

/-- `embedScaledTree ψ k hk` sends each scaled leaf `toWithScaledDist (treeOneLeaf ψ hn a)`
to `branchLeaf ψ k hk n hn a`. -/
@[simp, grind =] theorem embedScaledTree_leaf (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (hn : 1 ≤ n) (a : Fin (ψ n)) :
    embedScaledTree ψ k hk (toWithScaledDist (treeOneLeaf ψ hn a)) =
      branchLeaf ψ k hk n hn a := by
  exact embedScaledTree_piecePt ψ k hk (.leaf n hn a) PUnit.unit

/-- Every level-`n` leaf `branchLeaf ψ k hk n hn a` in the $k$-th branch of `ZarichnyiTreeS ψ` lies
at distance `k * n` from its branch root `branchRoot ψ k hk`. -/
@[simp] theorem dist_branchRoot_branchLeaf (ψ : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n)
    (a : Fin (ψ n)) :
    dist (branchRoot ψ k hk) (branchLeaf ψ k hk n hn a) = (k : ℝ) * (n : ℝ) := by
  let _ : Fact (0 < (k : ℝ)) := ⟨Nat.cast_pos.mpr hk⟩
  rw [← embedScaledTree_root ψ k hk, ← embedScaledTree_leaf ψ k hk n hn a,
    (isometry_embedScaledTree ψ k hk).dist_eq, dist_toWithScaledDist, dist_treeOneRoot_leaf]

/-- Distinct level-`n` leaves `branchLeaf ψ k hk n hn a` and `branchLeaf ψ k hk n hn b` in the
$k$-th branch of `ZarichnyiTreeS ψ` are at mutual distance `2 * k`. -/
theorem dist_branchLeaf_ne {ψ : ℕ → ℕ} {k : ℕ} {hk : 1 ≤ k} {n : ℕ} {hn : 1 ≤ n}
    {a b : Fin (ψ n)} (hab : a ≠ b) :
    dist (branchLeaf ψ k hk n hn a) (branchLeaf ψ k hk n hn b) = 2 * (k : ℝ) := by
  let _ : Fact (0 < (k : ℝ)) := ⟨Nat.cast_pos.mpr hk⟩
  rw [← embedScaledTree_leaf ψ k hk n hn a, ← embedScaledTree_leaf ψ k hk n hn b,
    (isometry_embedScaledTree ψ k hk).dist_eq, dist_toWithScaledDist, dist_treeOneLeaf_ne hab,
    mul_comm]

end ZarichnyiTreeS

end Papers.arxiv_2211_10761

end
