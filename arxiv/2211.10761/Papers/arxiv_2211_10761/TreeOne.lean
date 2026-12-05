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
import PaperLib.Topology.Coarse.AssouadNagataProduct

/-!
# Unit-Edge Branching Tree $T_1(\psi)$

This module develops the combinatorial and metric properties of the unit-edge branching tree
$T_1(\psi)$ (`TreeOneSpace ψ`) parameterized by $\psi : \mathbb{N} \to \mathbb{N}$:

- Definitional and field-unfolding API for `treeSphere`, `treeOneRootedTree`, `treeOneGluing`,
  `treeOneRoot`, and `treeOneLeaf` (reusing `xiCount_def` from `Papers.arxiv_2211_10761.Defs`).
- Combinatorial parent-child graph `treeOneGraph ψ` and proof that it is a tree (`IsTree`).
- Properness (`ProperSpace`), metric-tree structure (`IsRealTree`), geodesic property
  (`TauCeti.IsGeodesicSpace`), nontriviality, and exact distances between root, spine vertices, and
  leaves.
- Sphere finiteness, the sphere-cardinality lower bound $\psi(n) \le \Xi(n)$ for $n \ge 1$,
  unboundedness, and exact asymptotic dimension `1`.
-/

public section

open Set Metric

namespace Papers.arxiv_2211_10761

/-- Definitional unfolding of `treeSphere`. -/
theorem treeSphere_def (T : Type*) [MetricSpace T] (t₀ : T) (n : ℕ) :
    treeSphere T t₀ n = {t : T | dist t₀ t = n} := rfl

/-- Root of `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_root (ψ : ℕ → ℕ) :
    (treeOneRootedTree ψ).root = .spine 0 := rfl

/-- Parent of the root `.spine 0` in `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_parent_spine_zero (ψ : ℕ → ℕ) :
    (treeOneRootedTree ψ).parent (.spine 0) = .spine 0 := rfl

/-- Parent of a positive spine vertex `.spine (m + 1)` in `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_parent_spine_succ (ψ : ℕ → ℕ) (m : ℕ) :
    (treeOneRootedTree ψ).parent (.spine (m + 1)) = .spine m := rfl

/-- Parent of a leaf vertex `.leaf n hn a` in `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_parent_leaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    (treeOneRootedTree ψ).parent (.leaf n hn a) = .spine (n - 1) := rfl

/-- Depth of a spine vertex `.spine m` in `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_depth_spine (ψ : ℕ → ℕ) (m : ℕ) :
    (treeOneRootedTree ψ).depth (.spine m) = m := rfl

/-- Depth of a leaf vertex `.leaf n hn a` in `treeOneRootedTree ψ`. -/
@[simp, grind =]
theorem treeOneRootedTree_depth_leaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    (treeOneRootedTree ψ).depth (.leaf n hn a) = n := rfl

/-- Underlying rooted tree index of `treeOneGluing ψ`. -/
@[simp, grind =]
theorem treeOneGluing_tree (ψ : ℕ → ℕ) :
    (treeOneGluing ψ).tree = treeOneRootedTree ψ := rfl

/-- Every edge of `treeOneGluing ψ` has length `1`. -/
@[simp, grind =]
theorem treeOneGluing_edgeLen (ψ : ℕ → ℕ) (v : TreeOneIdx ψ) :
    (treeOneGluing ψ).edgeLen v = 1 := rfl

/-- Definitional unfolding of `treeOneRoot ψ`. -/
theorem treeOneRoot_def (ψ : ℕ → ℕ) :
    treeOneRoot ψ = TreeGluedSpace.piecePt (.spine 0) PUnit.unit := rfl

/-- Definitional unfolding of `treeOneLeaf ψ hn a`. -/
theorem treeOneLeaf_def (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    treeOneLeaf ψ hn a = TreeGluedSpace.piecePt (.leaf n hn a) PUnit.unit := rfl

/-- Underlying undirected simple graph of `treeOneRootedTree ψ`, joining each non-root vertex to
its parent. -/
def treeOneGraph (ψ : ℕ → ℕ) : SimpleGraph (TreeOneIdx ψ) where
  Adj u v :=
    (u ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent u = v) ∨
      (v ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent v = u)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, hp⟩ | ⟨hu, hp⟩ <;>
      · have hdp := (treeOneRootedTree ψ).depth_parent u hu
        rw [hp] at hdp
        omega⟩

/-- Adjacency characterization for `treeOneGraph ψ`. -/
@[simp, grind =]
theorem treeOneGraph_adj (ψ : ℕ → ℕ) (u v : TreeOneIdx ψ) :
    (treeOneGraph ψ).Adj u v ↔
      (u ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent u = v) ∨
        (v ≠ .spine 0 ∧ (treeOneRootedTree ψ).parent v = u) := Iff.rfl

private lemma treeOneGraph_reachable_root (ψ : ℕ → ℕ) (u : TreeOneIdx ψ) :
    (treeOneGraph ψ).Reachable u (.spine 0) := by
  induction hd : (treeOneRootedTree ψ).depth u generalizing u with
  | zero =>
    have hu : u = .spine 0 := (treeOneRootedTree ψ).eq_root_of_depth_zero u hd
    rw [hu]
  | succ d ih =>
    have hu : u ≠ .spine 0 := (treeOneRootedTree ψ).ne_root_of_depth_pos (by omega)
    have hdp := (treeOneRootedTree ψ).depth_parent u hu
    have hadj : (treeOneGraph ψ).Adj u ((treeOneRootedTree ψ).parent u) :=
      (treeOneGraph_adj ψ u _).mpr (Or.inl ⟨hu, rfl⟩)
    exact hadj.reachable.trans (ih ((treeOneRootedTree ψ).parent u) (by omega))

/-- The parent-child simple graph `treeOneGraph ψ` is a combinatorial tree. -/
theorem treeOneGraph_isTree (ψ : ℕ → ℕ) : (treeOneGraph ψ).IsTree where
  connected :=
    { preconnected := fun u v ↦
        (treeOneGraph_reachable_root ψ u).trans (treeOneGraph_reachable_root ψ v).symm
      nonempty := ⟨.spine 0⟩ }
  isAcyclic := by
    intro v c hc
    let S : Finset (TreeOneIdx ψ) := c.support.toFinset
    have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨w, hwS, hw_max⟩ := S.exists_max_image (treeOneRootedTree ψ).depth hS
    have hw : w ∈ c.support := List.mem_toFinset.mp hwS
    have hsub : c.toSubgraph.neighborSet w ⊆ {(treeOneRootedTree ψ).parent w} := by
      intro z hz
      have hadj : (treeOneGraph ψ).Adj w z := c.toSubgraph.adj_sub hz
      have hz_supp : z ∈ c.support := c.mem_verts_toSubgraph.mp (c.toSubgraph.edge_vert hz.symm)
      have hz_le : (treeOneRootedTree ψ).depth z ≤ (treeOneRootedTree ψ).depth w :=
        hw_max z (List.mem_toFinset.mpr hz_supp)
      rcases (treeOneGraph_adj ψ w z).mp hadj with ⟨_, rfl⟩ | ⟨hz0, hpz⟩
      · exact mem_singleton _
      · exfalso
        have hdp := (treeOneRootedTree ψ).depth_parent z hz0
        rw [hpz] at hdp
        omega
    have hcard2 : (c.toSubgraph.neighborSet w).ncard = 2 :=
      hc.ncard_neighborSet_toSubgraph_eq_two hw
    have hcard1 : (c.toSubgraph.neighborSet w).ncard ≤ 1 :=
      (Set.ncard_le_ncard hsub (finite_singleton _)).trans (by simp)
    omega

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

/-- `TreeOneSpace ψ` is a proper metric space for every `ψ : ℕ → ℕ`. -/
theorem properSpace_treeOneSpace (ψ : ℕ → ℕ) : ProperSpace (TreeOneSpace ψ) :=
  let _ : ∀ i : TreeOneIdx ψ, ProperSpace ((treeOneGluing ψ).X i) :=
    fun _ ↦ (inferInstance : ProperSpace PUnit)
  TreeGluedSpace.properSpace_of_finite_children_of_edgeLen_ge (treeOneGluing ψ)
    (finite_children_treeOne ψ) ⟨1, zero_lt_one, fun _ _ ↦ le_rfl⟩

private lemma isRealTree_punit : IsRealTree PUnit where
  exists_isGeodesicSegment x y := by
    cases x; cases y
    exact ⟨fun _ ↦ PUnit.unit, TauCeti.isGeodesicSegment_const PUnit.unit⟩
  isGromovHyperbolicWith_zero := by
    simpa only [mul_zero] using
      IsGromovHyperbolicWith.of_basepoint le_rfl PUnit.unit fun x y z ↦ by
        cases x; cases y; cases z; simp

/-- `TreeOneSpace ψ` is a metric tree (`IsRealTree`). -/
theorem isRealTree_treeOneSpace (ψ : ℕ → ℕ) : IsRealTree (TreeOneSpace ψ) :=
  let _ : ∀ i : TreeOneIdx ψ, IsRealTree ((treeOneGluing ψ).X i) := fun _ ↦ isRealTree_punit
  TreeGluedSpace.isRealTree (treeOneGluing ψ)

/-- `TreeOneSpace ψ` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
theorem isGeodesicSpace_treeOneSpace (ψ : ℕ → ℕ) : TauCeti.IsGeodesicSpace (TreeOneSpace ψ) :=
  (isRealTree_treeOneSpace ψ).toIsGeodesicSpace

/-- `TreeOneSpace ψ` has asymptotic dimension at most `1`. -/
theorem hasAsymptoticDimLE_one_treeOneSpace (ψ : ℕ → ℕ) :
    @CoarseSpace.HasAsymptoticDimLE 1 (TreeOneSpace ψ) (CoarseSpace.ofPseudoMetricSpace _) :=
  let _ : IsRealTree (TreeOneSpace ψ) := isRealTree_treeOneSpace ψ
  (IsRealTree.hasAssouadNagataDimLE_one (TreeOneSpace ψ)).hasAsymptoticDimLE

/-- `TreeOneSpace ψ` is nontrivial, witnessed by `.spine 0` and `.spine 1`. -/
theorem nontrivial_treeOneSpace (ψ : ℕ → ℕ) : Nontrivial (TreeOneSpace ψ) :=
  ⟨.piecePt (.spine 0) PUnit.unit, .piecePt (.spine 1) PUnit.unit, fun h ↦ by cases h⟩

scoped instance instNontrivialTreeOneSpace (ψ : ℕ → ℕ) : Nontrivial (TreeOneSpace ψ) :=
  nontrivial_treeOneSpace ψ

private lemma treeOneGluing_rootOrigin (ψ : ℕ → ℕ) :
    TreeGluedSpace.piecePt (D := treeOneGluing ψ) (treeOneGluing ψ).tree.root
      ((treeOneGluing ψ).attachChild (treeOneGluing ψ).tree.root) = treeOneRoot ψ := by
  rw [treeOneRoot_def]
  congr 1

private lemma treeOneGluing_piecePt_spine (ψ : ℕ → ℕ) (m : ℕ) :
    TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine m)
      ((treeOneGluing ψ).attachChild (.spine m)) =
      TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine m) PUnit.unit :=
  rfl

private lemma treeOneGluing_piecePt_leaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.leaf n hn a)
      ((treeOneGluing ψ).attachChild (.leaf n hn a)) = treeOneLeaf ψ hn a :=
  rfl

/-- Distance from `treeOneRoot ψ` to the `m`-th spine vertex `.spine m` is `m`. -/
theorem dist_treeOneRoot_spine (ψ : ℕ → ℕ) (m : ℕ) :
    dist (treeOneRoot ψ) (TreeGluedSpace.piecePt (.spine m) PUnit.unit) = (m : ℝ) := by
  induction m with
  | zero => rw [treeOneRoot_def, dist_self, Nat.cast_zero]
  | succ m ih =>
    have hne : (TreeOneIdx.spine (m + 1) : TreeOneIdx ψ) ≠ (treeOneGluing ψ).tree.root := by
      rw [treeOneGluing_tree, treeOneRootedTree_root]; intro h; cases h
    have hd := TreeGluedSpace.dist_rootOrigin_piecePt_of_ne_root (treeOneGluing ψ) hne
      ((treeOneGluing ψ).attachChild (.spine (m + 1)))
    rw [dist_self, add_zero] at hd
    have hpar : TreeGluedSpace.piecePt (D := treeOneGluing ψ)
        ((treeOneGluing ψ).tree.parent (.spine (m + 1)))
        ((treeOneGluing ψ).attachParent (.spine (m + 1))) =
        TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine m) PUnit.unit := by
      congr 1
    rw [treeOneGluing_rootOrigin, hpar, treeOneGluing_piecePt_spine, treeOneGluing_edgeLen] at hd
    rw [hd, ih]
    push_cast; ring

/-- Every level-`n` leaf `treeOneLeaf ψ hn a` lies at distance `n` from `treeOneRoot ψ`. -/
@[simp]
theorem dist_treeOneRoot_leaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    dist (treeOneRoot ψ) (treeOneLeaf ψ hn a) = (n : ℝ) := by
  have hne : (TreeOneIdx.leaf n hn a : TreeOneIdx ψ) ≠ (treeOneGluing ψ).tree.root := by
    rw [treeOneGluing_tree, treeOneRootedTree_root]; intro h; cases h
  have hd := TreeGluedSpace.dist_rootOrigin_piecePt_of_ne_root (treeOneGluing ψ) hne
    ((treeOneGluing ψ).attachChild (.leaf n hn a))
  rw [dist_self, add_zero] at hd
  have hpar : TreeGluedSpace.piecePt (D := treeOneGluing ψ)
      ((treeOneGluing ψ).tree.parent (.leaf n hn a))
      ((treeOneGluing ψ).attachParent (.leaf n hn a)) =
      TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine (n - 1)) PUnit.unit := by
    congr 1
  rw [treeOneGluing_rootOrigin, hpar, treeOneGluing_piecePt_leaf, treeOneGluing_edgeLen] at hd
  rw [hd, dist_treeOneRoot_spine]
  exact_mod_cast Nat.sub_add_cancel hn

/-- Distinct level-`n` leaves `treeOneLeaf ψ hn a` and `treeOneLeaf ψ hn b` lie at mutual
distance `2`. -/
theorem dist_treeOneLeaf_ne {ψ : ℕ → ℕ} {n : ℕ} {hn : 1 ≤ n} {a b : Fin (ψ n)} (hab : a ≠ b) :
    dist (treeOneLeaf ψ hn a) (treeOneLeaf ψ hn b) = 2 := by
  have hu : (TreeOneIdx.leaf n hn a : TreeOneIdx ψ) ≠ (treeOneGluing ψ).tree.root := by
    rw [treeOneGluing_tree, treeOneRootedTree_root]; intro h; cases h
  have hv : (TreeOneIdx.leaf n hn b : TreeOneIdx ψ) ≠ (treeOneGluing ψ).tree.root := by
    rw [treeOneGluing_tree, treeOneRootedTree_root]; intro h; cases h
  have hnot_anc : ¬ (treeOneGluing ψ).tree.IsAnc (.leaf n hn a) (.leaf n hn b) := by
    intro hanc
    have hsub := hanc.anc_sub
    rw [treeOneGluing_tree, treeOneRootedTree_depth_leaf, treeOneRootedTree_depth_leaf,
      Nat.sub_self, RootedTreeIndex.anc_zero] at hsub
    cases hsub; exact hab rfl
  have hsp := TreeGluedSpace.vertDist_split_edge (treeOneGluing ψ) hu
    (p := TreeGluedSpace.chEnd (treeOneGluing ψ) (.leaf n hn a))
    (q := TreeGluedSpace.chEnd (treeOneGluing ψ) (.leaf n hn b))
    ((treeOneGluing ψ).tree.isAnc_refl _) hnot_anc
  have hd : dist (treeOneLeaf ψ hn a) (treeOneLeaf ψ hn b) =
      TreeGluedSpace.vertDist (treeOneGluing ψ)
        (TreeGluedSpace.chEnd (treeOneGluing ψ) (.leaf n hn a))
        (TreeGluedSpace.chEnd (treeOneGluing ψ) (.leaf n hn b)) := by
    rw [← treeOneGluing_piecePt_leaf ψ hn a, ← treeOneGluing_piecePt_leaf ψ hn b]
    exact TreeGluedSpace.dist_piecePt_piecePt (treeOneGluing ψ) (.leaf n hn a) (.leaf n hn b)
      ((treeOneGluing ψ).attachChild _) ((treeOneGluing ψ).attachChild _)
  have hpar : TreeGluedSpace.parEnd (treeOneGluing ψ) (.leaf n hn a) =
      TreeGluedSpace.parEnd (treeOneGluing ψ) (.leaf n hn b) := rfl
  rw [hd, hsp, TreeGluedSpace.vertDist_self, hpar,
    TreeGluedSpace.vertDist_parEnd_chEnd (treeOneGluing ψ) hv, treeOneGluing_edgeLen]
  norm_num

/-- Every level-`n` leaf `treeOneLeaf ψ hn a` lies at distance `1` from `.spine (n - 1)`. -/
theorem dist_treeOneSpine_leaf (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (a : Fin (ψ n)) :
    dist (treeOneLeaf ψ hn a)
      (TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine (n - 1)) PUnit.unit) = 1 := by
  have hv : (TreeOneIdx.leaf n hn a : TreeOneIdx ψ) ≠ (treeOneGluing ψ).tree.root := by
    rw [treeOneGluing_tree, treeOneRootedTree_root]; intro h; cases h
  rw [dist_comm, ← treeOneGluing_piecePt_leaf ψ hn a]
  have hpar : TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine (n - 1)) PUnit.unit =
      TreeGluedSpace.piecePt (D := treeOneGluing ψ)
        ((treeOneGluing ψ).tree.parent (.leaf n hn a))
        ((treeOneGluing ψ).attachParent (.leaf n hn a)) := rfl
  rw [hpar, TreeGluedSpace.dist_piecePt_piecePt]
  exact (TreeGluedSpace.vertDist_parEnd_chEnd (treeOneGluing ψ) hv).trans
    (treeOneGluing_edgeLen ψ (.leaf n hn a))

/-- Every integer-radius sphere around `treeOneRoot ψ` in `TreeOneSpace ψ` is finite. -/
theorem finite_treeSphere_treeOneSpace (ψ : ℕ → ℕ) (n : ℕ) :
    (treeSphere (TreeOneSpace ψ) (treeOneRoot ψ) n).Finite := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (finite_singleton (treeOneRoot ψ)).subset fun x hx ↦ ?_
    rw [mem_treeSphere, Nat.cast_zero, dist_comm, dist_eq_zero] at hx
    exact mem_singleton_iff.mpr hx
  · have hfin : ({TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine n) PUnit.unit} ∪
        range (treeOneLeaf ψ hn)).Finite :=
      (finite_singleton _).union (finite_range _)
    refine hfin.subset fun x hx ↦ ?_
    rw [mem_treeSphere] at hx
    cases x with
    | piecePt v p =>
      cases p
      cases v with
      | spine m =>
        rw [dist_treeOneRoot_spine] at hx
        have hmn : m = n := Nat.cast_inj.mp hx
        subst hmn; exact Or.inl (mem_singleton _)
      | leaf m hm a =>
        rw [← treeOneLeaf_def ψ hm a, dist_treeOneRoot_leaf] at hx
        have hmn : m = n := Nat.cast_inj.mp hx
        subst hmn; exact Or.inr ⟨a, rfl⟩
    | edgePt v hv t ht =>
      exfalso
      have hd := TreeGluedSpace.dist_rootOrigin_edgePt (treeOneGluing ψ) hv ht
      rw [treeOneGluing_rootOrigin, treeOneGluing_tree] at hd
      rw [hd] at hx
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (treeOneRootedTree ψ).parent v = .spine k := by
        cases v with
        | spine m =>
          cases m with
          | zero => exact ⟨0, treeOneRootedTree_parent_spine_zero ψ⟩
          | succ m => exact ⟨m, treeOneRootedTree_parent_spine_succ ψ m⟩
        | leaf m hm a => exact ⟨m - 1, treeOneRootedTree_parent_leaf ψ hm a⟩
      have hpar : TreeGluedSpace.piecePt (D := treeOneGluing ψ)
          ((treeOneRootedTree ψ).parent v) ((treeOneGluing ψ).attachParent v) =
          TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine k) PUnit.unit := by
        congr 1
      rw [hpar, dist_treeOneRoot_spine] at hx
      have hlen : (treeOneGluing ψ).edgeLen v = 1 := treeOneGluing_edgeLen ψ v
      rw [hlen] at ht
      rcases lt_or_ge k n with hlt | hge
      · have hle : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith [ht.2]
      · have hle : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hge
        linarith [ht.1]

/-- For every `1 ≤ n`, the sphere cardinality $\Xi(n)$ of `TreeOneSpace ψ` at radius `n` around
`treeOneRoot ψ` satisfies $\psi(n) \le \Xi(n)$. -/
theorem le_xiCount_treeOneSpace (ψ : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ψ n ≤ xiCount (TreeOneSpace ψ) (treeOneRoot ψ) n := by
  have hinj : Function.Injective (treeOneLeaf ψ hn) := fun a b h ↦ by
    rw [treeOneLeaf_def, treeOneLeaf_def] at h
    cases h; rfl
  have hsub : range (treeOneLeaf ψ hn) ⊆ treeSphere (TreeOneSpace ψ) (treeOneRoot ψ) n := by
    rintro _ ⟨a, rfl⟩
    exact mem_treeSphere.mpr (dist_treeOneRoot_leaf ψ hn a)
  have hle := Set.ncard_le_ncard hsub (finite_treeSphere_treeOneSpace ψ n)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
  rw [xiCount_def]
  exact hle

/-- `TreeOneSpace ψ` is unbounded for every `ψ : ℕ → ℕ`. -/
theorem not_boundedSpace_treeOneSpace (ψ : ℕ → ℕ) : ¬ BoundedSpace (TreeOneSpace ψ) := by
  intro hbdd
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := TreeOneSpace ψ))
  let m : ℕ := ⌊max C 0⌋₊ + 1
  have hm_gt : C < (m : ℝ) := by
    have hlt : max C 0 < (m : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (max C 0)
    exact (le_max_left C 0).trans_lt hlt
  have hle := hC (mem_univ (treeOneRoot ψ))
    (mem_univ (TreeGluedSpace.piecePt (D := treeOneGluing ψ) (.spine m) PUnit.unit))
  rw [dist_treeOneRoot_spine] at hle
  linarith

/-- `TreeOneSpace ψ` does not have asymptotic dimension `0`. -/
theorem not_hasAsymptoticDimLE_zero_treeOneSpace (ψ : ℕ → ℕ) :
    ¬ @CoarseSpace.HasAsymptoticDimLE 0 (TreeOneSpace ψ) (CoarseSpace.ofPseudoMetricSpace _) := by
  intro h0
  let _ : CoarseSpace (TreeOneSpace ψ) := CoarseSpace.ofPseudoMetricSpace _
  let _ : TauCeti.IsGeodesicSpace (TreeOneSpace ψ) := isGeodesicSpace_treeOneSpace ψ
  have hasdim0 : CoarseSpace.asymptoticDim (TreeOneSpace ψ) = 0 :=
    CoarseSpace.asymptoticDim_eq_zero_iff.mpr h0
  exact not_boundedSpace_treeOneSpace ψ
    (CoarseSpace.asymptoticDim_ofPseudoMetricSpace_eq_zero_iff_boundedSpace_of_isLengthSpace.mp
      hasdim0)

/-- `TreeOneSpace ψ` has exact asymptotic dimension `1`. -/
theorem asymptoticDim_treeOneSpace (ψ : ℕ → ℕ) :
    @CoarseSpace.asymptoticDim (TreeOneSpace ψ) (CoarseSpace.ofPseudoMetricSpace _) = 1 := by
  let _ : CoarseSpace (TreeOneSpace ψ) := CoarseSpace.ofPseudoMetricSpace _
  exact CoarseSpace.asymptoticDim_eq_one_iff.mpr
    ⟨hasAsymptoticDimLE_one_treeOneSpace ψ, not_hasAsymptoticDimLE_zero_treeOneSpace ψ⟩

end Papers.arxiv_2211_10761

end
