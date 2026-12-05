module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avah Banerjee, "An adjacency labeling
   scheme based on a tree-decomposition", arXiv:2201.04749, https://arxiv.org/abs/2201.04749.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_04749.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Section 2: Caterpillar-Type Balanced Decomposition of Rooted Trees

This module formalizes Section 2 of Avah Banerjee, *"An adjacency labeling scheme based on a
tree-decomposition"* (`arXiv:2201.04749`, `main.tex:275-377`):

## Main results

- **Ancestor-closed subtrees & `r`-path components**: `rPathSet`, `offPathRoots`, `rPathBaseSet`,
  component-to-sector bijection `connectedComponentComplRPathEquiv`, caterpillar base
  `isCaterpillar_rPathBase`, and edge-partition properties (i)–(iii) (`main.tex:320-330`).
- **Hierarchy properties**: `inCaterpillarClass_mono` (`𝒞_{p-1} ⊆ 𝒞_p`, `main.tex:319`),
  `isCaterpillar_of_numLeaves_le_three` (`ℒ_3 ⊆ 𝒞_0`, `main.tex:367`).
- **Lemma 1 (`lmm: cater`, `main.tex:339-364`)**: `exists_rPath_components_leaves_le_half`
  (generalized to all finite rooted trees, without requiring `NoUnaryNonRoot`).
- **Theorem 2 (`thm: cater`, `main.tex:334-337, 365-370`)**:
  `inCaterpillarClass_log2_of_numLeaves_le` and `inCaterpillarClass_of_inLeafClass`
  (`ℒ_n ⊆ 𝒞_{⌊log₂ n⌋}` for every `n ≥ 1`).
-/

public section

namespace Papers.arxiv_2201_04749

open SimpleGraph

/-! ### 1. Ancestor-Closed Subtrees and Rooted Leaf Counting -/

section AncestorClosedAndLeaves

variable {V : Type*} {T : SimpleGraph V}

private theorem length_walk_induce {s : Set V} {a b : V} (w : T.Walk a b)
    (hw : ∀ x ∈ w.support, x ∈ s) : (w.induce s hw).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Any two ancestors of a common vertex `x` in a rooted tree are comparable. -/
private theorem isAncestor_or_isAncestor_of_common_descendant (hT : T.IsTree) {r a b x : V}
    (ha : hT.IsAncestor r a x) (hb : hT.IsAncestor r b x) :
    hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
  classical
  have hle_case : ∀ u v : V, hT.IsAncestor r u x → hT.IsAncestor r v x →
      T.dist r u ≤ T.dist r v → hT.IsAncestor r u v := by
    intro u v hu hv hle
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hu
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hv
    have hsplit := Walk.take_spec (hT.uniquePath r x) hv
    have hu_mem : u ∈ ((hT.uniquePath r x).takeUntil v hv).support ∨
        u ∈ ((hT.uniquePath r x).dropUntil v hv).support := by
      have h' : u ∈ (((hT.uniquePath r x).takeUntil v hv).append
          ((hT.uniquePath r x).dropUntil v hv)).support := by
        rw [hsplit]
        exact hu
      exact (Walk.mem_support_append_iff _ _).mp h'
    have htake : (hT.uniquePath r x).takeUntil v hv = hT.uniquePath r v :=
      hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r x).takeUntil hv)
    rcases hu_mem with hL | hR
    · rw [IsTree.isAncestor_def, ← htake]
      exact hL
    · have hdrop : (hT.uniquePath r x).dropUntil v hv = hT.uniquePath v x :=
        hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r x).dropUntil hv)
      rw [hdrop] at hR
      have h3 := hT.dist_add_dist_eq_of_mem_uniquePath_support hR
      have hvu : T.dist v u = 0 := by omega
      have heq : v = u := hT.connected.dist_eq_zero_iff.mp hvu
      exact heq ▸ hT.isAncestor_refl r v
  rcases le_total (T.dist r a) (T.dist r b) with hle | hle
  · exact Or.inl (hle_case a b ha hb hle)
  · exact Or.inr (hle_case b a hb ha hle)

/-- In an ancestor-closed subtree `T[S₀]` containing `r`, graph distance equals ambient
distance in `T`. -/
theorem dist_induce_ancestorClosed (hT : T.IsTree) (r : V) (S₀ : Set V) (hr : r ∈ S₀)
    (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀) (x y : S₀) :
    (T.induce S₀).dist x y = T.dist x.1 y.1 := by
  classical
  have hmem : ∀ w ∈ (hT.uniquePath x.1 y.1).support, w ∈ S₀ := by
    intro w hw
    let q : T.Walk x.1 y.1 := (hT.uniquePath x.1 r).append (hT.uniquePath r y.1)
    have hbp := q.support_bypass_subset_support
      ((hT.uniquePath_eq_of_isPath q.bypass_isPath) ▸ hw)
    rcases (Walk.mem_support_append_iff _ _).mp hbp with hwx | hwy
    · rw [← hT.uniquePath_reverse r x.1, Walk.support_reverse, List.mem_reverse] at hwx
      exact hanc x.1 x.2 w hwx
    · exact hanc y.1 y.2 w hwy
  refine le_antisymm ?_ ?_
  · let p := (hT.uniquePath x.1 y.1).induce S₀ hmem
    exact ((length_walk_induce _ _).trans (hT.uniquePath_length_eq_dist x.1 y.1)) ▸ dist_le p
  · obtain ⟨q, hq⟩ :=
      (isTree_induce_ancestorClosed hT r S₀ hr hanc).connected.exists_walk_length_eq_dist x y
    have hlen : (q.map (⟨Subtype.val, fun h ↦ h⟩ : T.induce S₀ →g T)).length = q.length :=
      q.length_map _
    rw [← hq, ← hlen]
    exact dist_le _

/-- Ancestor relation in an ancestor-closed subtree coincides with that in `(T, r)`. -/
theorem isAncestor_induce_ancestorClosed_iff (hT : T.IsTree) (r : V) (S₀ : Set V) (hr : r ∈ S₀)
    (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀) {x y : S₀} :
    (isTree_induce_ancestorClosed hT r S₀ hr hanc).IsAncestor ⟨r, hr⟩ x y ↔
      hT.IsAncestor r x.1 y.1 := by
  rw [(isTree_induce_ancestorClosed hT r S₀ hr hanc).isAncestor_iff_dist_add_dist_eq,
    hT.isAncestor_iff_dist_add_dist_eq,
    dist_induce_ancestorClosed hT r S₀ hr hanc ⟨r, hr⟩ x,
    dist_induce_ancestorClosed hT r S₀ hr hanc x y,
    dist_induce_ancestorClosed hT r S₀ hr hanc ⟨r, hr⟩ y]

/-- Child relation in an ancestor-closed subtree coincides with that in `(T, r)`. -/
theorem isChild_induce_ancestorClosed_iff (hT : T.IsTree) (r : V) (S₀ : Set V) (hr : r ∈ S₀)
    (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀) {x y : S₀} :
    (isTree_induce_ancestorClosed hT r S₀ hr hanc).IsChild ⟨r, hr⟩ x y ↔
      hT.IsChild r x.1 y.1 := by
  rw [(isTree_induce_ancestorClosed hT r S₀ hr hanc).isChild_def, hT.isChild_def,
    isAncestor_induce_ancestorClosed_iff hT r S₀ hr hanc]
  rfl

/-- Leaf characterization in an ancestor-closed subtree: `x ∈ S₀` is a leaf of `T[S₀]` iff no
child of `x` in `T` lies in `S₀`. -/
theorem isLeaf_induce_ancestorClosed_iff (hT : T.IsTree) (r : V) (S₀ : Set V) (hr : r ∈ S₀)
    (hanc : ∀ x ∈ S₀, ∀ y, hT.IsAncestor r y x → y ∈ S₀) {x : S₀} :
    (isTree_induce_ancestorClosed hT r S₀ hr hanc).IsLeaf ⟨r, hr⟩ x ↔
      ∀ y : V, hT.IsChild r x.1 y → y ∉ S₀ := by
  rw [(isTree_induce_ancestorClosed hT r S₀ hr hanc).isLeaf_iff]
  constructor
  · intro h y hy hyS
    exact h ⟨y, hyS⟩ ((isChild_induce_ancestorClosed_iff hT r S₀ hr hanc).mpr hy)
  · intro h y hy
    exact h y.1 ((isChild_induce_ancestorClosed_iff hT r S₀ hr hanc).mp hy) y.2

/-- Every finite rooted tree has at least one rooted leaf (realized by any vertex of maximum
depth). -/
theorem exists_isLeaf [Finite V] (hT : T.IsTree) (r : V) : ∃ w : V, hT.IsLeaf r w := by
  obtain ⟨w, hw⟩ := hT.exists_vertexLength_eq_height r
  refine ⟨w, hT.isLeaf_iff.mpr fun c hc ↦ ?_⟩
  have hle := hT.vertexLength_le_height r c
  have hstep := hc.vertexLength_eq
  omega

/-- Every vertex in a finite rooted tree has a rooted-leaf descendant. -/
theorem exists_isLeaf_of_isAncestor [Finite V] (hT : T.IsTree) (r u : V) :
    ∃ w : V, hT.IsAncestor r u w ∧ hT.IsLeaf r w := by
  obtain ⟨⟨w, hwu⟩, hw⟩ := exists_isLeaf (hT.isTree_sectorGraph r u) (hT.sectorRoot r u)
  exact ⟨w, hwu, (hT.isLeaf_sectorGraph_iff (o := r) (u := u) (x := ⟨w, hwu⟩)).mp hw⟩

/-- Every finite rooted tree has at least one leaf (`numLeaves ≥ 1`). -/
theorem numLeaves_pos [Finite V] (hT : T.IsTree) (r : V) : 0 < numLeaves hT r := by
  obtain ⟨w, hw⟩ := exists_isLeaf hT r
  have : Nonempty (leafSet hT r) := ⟨⟨w, (mem_leafSet_iff hT).mpr hw⟩⟩
  rw [numLeaves_eq_card]
  exact Nat.card_pos

/-- The set of rooted leaves of `(T, r)` lying inside the sector below `u`. -/
def sectorLeaves (hT : T.IsTree) (r u : V) : Set V :=
  leafSet hT r ∩ hT.sector r u

@[simp] theorem mem_sectorLeaves_iff (hT : T.IsTree) {r u v : V} :
    v ∈ sectorLeaves hT r u ↔ hT.IsLeaf r v ∧ hT.IsAncestor r u v := by
  simp [sectorLeaves]

/-- The number of leaves of the sector subtree `T_u` equals `Nat.card (sectorLeaves hT r u)`. -/
theorem numLeaves_sectorGraph_eq (hT : T.IsTree) (r u : V) :
    numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) =
      Nat.card (sectorLeaves hT r u) := by
  rw [numLeaves_eq_card]
  let e : leafSet (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) ≃ sectorLeaves hT r u :=
    { toFun := fun x ↦
        ⟨x.1.1, (mem_sectorLeaves_iff hT).mpr
          ⟨(hT.isLeaf_sectorGraph_iff).mp ((mem_leafSet_iff _).mp x.2), x.1.2⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, ((mem_sectorLeaves_iff hT).mp y.2).2⟩,
          (mem_leafSet_iff _).mpr ((hT.isLeaf_sectorGraph_iff).mpr
            ((mem_sectorLeaves_iff hT).mp y.2).1)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact Nat.card_congr e

/-- Every sector subtree of a finite rooted tree has at least one leaf. -/
theorem numLeaves_sectorGraph_pos [Finite V] (hT : T.IsTree) (r u : V) :
    0 < numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) :=
  numLeaves_pos (hT.isTree_sectorGraph r u) (hT.sectorRoot r u)

/-- For an internal vertex `u`, its sector leaves partition into the disjoint union of its
children's sector leaves. -/
theorem sectorLeaves_eq_biUnion_children (hT : T.IsTree) {r u : V} (hu : ¬ hT.IsLeaf r u) :
    sectorLeaves hT r u = ⋃ c ∈ hT.children r u, sectorLeaves hT r c := by
  ext v
  simp only [mem_sectorLeaves_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hvleaf, hanc⟩
    have hne : v ≠ u := fun h ↦ hu (h ▸ hvleaf)
    obtain ⟨c, ⟨hc, hcv⟩, _⟩ :=
      (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := u) (v := v)).mp ⟨hanc, hne⟩
    exact ⟨c, hc, hvleaf, hcv⟩
  · rintro ⟨c, hc, hvleaf, hcv⟩
    exact ⟨hvleaf, hT.isAncestor_trans hc.isAncestor hcv⟩

/-- The leaf count of an internal vertex's sector equals the sum of leaf counts of its
children's sectors. -/
theorem numLeaves_sectorGraph_eq_sum_children [Fintype V] (hT : T.IsTree) {r u : V}
    (hu : ¬ hT.IsLeaf r u) [DecidablePred (· ∈ hT.children r u)] :
    numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) =
      ∑ c ∈ Finset.univ.filter (· ∈ hT.children r u),
        numLeaves (hT.isTree_sectorGraph r c) (hT.sectorRoot r c) := by
  classical
  have hcard : ∀ x : V,
      numLeaves (hT.isTree_sectorGraph r x) (hT.sectorRoot r x) =
        (Finset.univ.filter (· ∈ sectorLeaves hT r x)).card := by
    intro x
    rw [numLeaves_sectorGraph_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp_rw [hcard]
  have hEq : Finset.univ.filter (· ∈ sectorLeaves hT r u) =
      (Finset.univ.filter (· ∈ hT.children r u)).biUnion
        (fun c ↦ Finset.univ.filter (· ∈ sectorLeaves hT r c)) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [sectorLeaves_eq_biUnion_children hT hu]
    simp only [Set.mem_iUnion, exists_prop, mem_sectorLeaves_iff]
  rw [hEq, Finset.card_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
  change Disjoint (Finset.univ.filter (· ∈ sectorLeaves hT r c₁))
    (Finset.univ.filter (· ∈ sectorLeaves hT r c₂))
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  rw [Finset.mem_filter] at hv₁ hv₂
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁.2 hc₂.2 hne)
    ((mem_sectorLeaves_iff hT).mp hv₁.2).2 ((mem_sectorLeaves_iff hT).mp hv₂.2).2

/-- Every finite rooted tree with at most one leaf is a caterpillar (`main.tex:367`). -/
theorem isCaterpillar_of_numLeaves_le_one [Finite V] (hT : T.IsTree) (r : V)
    (hle : numLeaves hT r ≤ 1) : IsCaterpillar hT r := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w, hw⟩ := exists_isLeaf hT r
  rw [isCaterpillar_iff]
  refine ⟨w, hw, fun v hv ↦ ?_⟩
  obtain ⟨w', hvw', hw'⟩ := exists_isLeaf_of_isAncestor hT r v
  rw [numLeaves_eq_card] at hle
  have hsub : Subsingleton (leafSet hT r) :=
    Finite.card_le_one_iff_subsingleton.mp hle
  have hww' : w' = w := congrArg Subtype.val
    (@Subsingleton.elim _ hsub ⟨w', (mem_leafSet_iff hT).mpr hw'⟩
      ⟨w, (mem_leafSet_iff hT).mpr hw⟩)
  exact False.elim (hv (hww' ▸ hvw'))

/-- Under `NoUnaryNonRoot`, every finite rooted tree with at most `3` leaves is a caterpillar
(`ℒ_3 ⊆ 𝒞_0`, `main.tex:367`). -/
theorem isCaterpillar_of_numLeaves_le_three [Finite V] (hT : T.IsTree) (r : V)
    (hnu : NoUnaryNonRoot hT r) (hle : numLeaves hT r ≤ 3) : IsCaterpillar hT r := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hchild_ge2 : ∀ u : V, u ≠ r → ¬ hT.IsLeaf r u →
      2 ≤ numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) := by
    intro u hur hnl
    rcases (noUnaryNonRoot_iff.mp hnu) u hur with hl | ⟨c₁, hc₁, c₂, hc₂, hne⟩
    · exact False.elim (hnl hl)
    · rw [numLeaves_sectorGraph_eq_sum_children hT hnl]
      have hsub : ({c₁, c₂} : Finset V) ⊆ Finset.univ.filter (· ∈ hT.children r u) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂⟩
      have h1 := numLeaves_sectorGraph_pos hT r c₁
      have h2 := numLeaves_sectorGraph_pos hT r c₂
      have hsum := Finset.sum_le_sum_of_subset (f := fun c ↦
        numLeaves (hT.isTree_sectorGraph r c) (hT.sectorRoot r c)) hsub
      rw [Finset.sum_pair hne] at hsum
      omega
  have huniq_nonleaf : ∀ u : V, ∀ c₁ c₂ : V,
      hT.IsChild r u c₁ → ¬ hT.IsLeaf r c₁ →
      hT.IsChild r u c₂ → ¬ hT.IsLeaf r c₂ → c₁ = c₂ := by
    intro u c₁ c₂ hc₁ hnl₁ hc₂ hnl₂
    by_contra hne
    have h1 := hchild_ge2 c₁ hc₁.ne_root hnl₁
    have h2 := hchild_ge2 c₂ hc₂.ne_root hnl₂
    have hdisj : Disjoint (sectorLeaves hT r c₁) (sectorLeaves hT r c₂) :=
      Set.disjoint_left.mpr fun v hv₁ hv₂ ↦
        Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne)
          ((mem_sectorLeaves_iff hT).mp hv₁).2 ((mem_sectorLeaves_iff hT).mp hv₂).2
    have hle_tot : numLeaves (hT.isTree_sectorGraph r c₁) (hT.sectorRoot r c₁) +
        numLeaves (hT.isTree_sectorGraph r c₂) (hT.sectorRoot r c₂) ≤ numLeaves hT r := by
      rw [numLeaves_sectorGraph_eq, numLeaves_sectorGraph_eq, numLeaves_eq_card]
      simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hdisjF : Disjoint (Finset.univ.filter (· ∈ sectorLeaves hT r c₁))
          (Finset.univ.filter (· ∈ sectorLeaves hT r c₂)) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact Set.disjoint_left.mp hdisj
          (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
      rw [← Finset.card_union_of_disjoint hdisjF]
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_union] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ x, (mem_leafSet_iff hT).mpr (hx.elim
        (fun h ↦ ((mem_sectorLeaves_iff hT).mp (Finset.mem_filter.mp h).2).1)
        (fun h ↦ ((mem_sectorLeaves_iff hT).mp (Finset.mem_filter.mp h).2).1))⟩
    omega
  rw [isCaterpillar_iff]
  by_cases hall : ∀ v : V, hT.IsLeaf r v
  · exact ⟨r, hall r, fun v _ ↦ hall v⟩
  · push Not at hall
    let S : Finset V := Finset.univ.filter (fun v ↦ ¬ hT.IsLeaf r v)
    have hSne : S.Nonempty := by
      obtain ⟨v, hv⟩ := hall
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    obtain ⟨u, huS, huMax⟩ := Finset.exists_max_image S (T.vertexLength r) hSne
    have hunl : ¬ hT.IsLeaf r u := (Finset.mem_filter.mp huS).2
    obtain ⟨c, hc⟩ := (hT.not_isLeaf_iff_isInternal.mp hunl)
    have hcleaf : hT.IsLeaf r c := by
      by_contra hcnl
      have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcnl⟩
      have hle' := huMax c hcS
      have hstep := hc.vertexLength_eq
      omega
    refine ⟨c, hcleaf, fun v hv ↦ ?_⟩
    by_contra hvnl
    have hcomp : ∀ a b : V, ¬ hT.IsLeaf r a → ¬ hT.IsLeaf r b →
        hT.IsAncestor r a b ∨ hT.IsAncestor r b a := by
      intro a b ha hb
      by_contra hnot
      push Not at hnot
      let CA : Finset V :=
        Finset.univ.filter (fun x ↦ hT.IsAncestor r x a ∧ hT.IsAncestor r x b)
      have hCAne : CA.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r,
        hT.isAncestor_root r a, hT.isAncestor_root r b⟩⟩
      obtain ⟨m, hmCA, hmMax⟩ := Finset.exists_max_image CA (T.vertexLength r) hCAne
      have ⟨hma, hmb⟩ := (Finset.mem_filter.mp hmCA).2
      have hma_ne : a ≠ m := fun h ↦ hnot.1 (h ▸ hmb)
      have hmb_ne : b ≠ m := fun h ↦ hnot.2 (h ▸ hma)
      obtain ⟨ca, ⟨hca, hcaa⟩, _⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := m) (v := a)).mp ⟨hma, hma_ne⟩
      obtain ⟨cb, ⟨hcb, hcbb⟩, _⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := m) (v := b)).mp ⟨hmb, hmb_ne⟩
      have hca_nl : ¬ hT.IsLeaf r ca := by
        intro hcal
        have heq : a = ca := by
          by_contra hne
          obtain ⟨d, ⟨hd, _⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := ca) (v := a)).mp ⟨hcaa, hne⟩
          exact (hT.isLeaf_iff.mp hcal) d hd
        exact ha (heq ▸ hcal)
      have hcb_nl : ¬ hT.IsLeaf r cb := by
        intro hcbl
        have heq : b = cb := by
          by_contra hne
          obtain ⟨d, ⟨hd, _⟩, _⟩ :=
            (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := cb) (v := b)).mp ⟨hcbb, hne⟩
          exact (hT.isLeaf_iff.mp hcbl) d hd
        exact hb (heq ▸ hcbl)
      have hceq : ca = cb := huniq_nonleaf m ca cb hca hca_nl hcb hcb_nl
      have hcaCA : ca ∈ CA := Finset.mem_filter.mpr ⟨Finset.mem_univ ca, hcaa, hceq ▸ hcbb⟩
      have hle' := hmMax ca hcaCA
      have hstep := hca.vertexLength_eq
      omega
    rcases hcomp v u hvnl hunl with hvu | huv
    · exact hv (hT.isAncestor_trans hvu hc.isAncestor)
    · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvnl⟩
      have hle1 := huMax v hvS
      have hvu_eq : u = v := by
        by_contra hne
        have hlt := hT.vertexLength_lt_of_isAncestor_ne huv hne
        omega
      exact hv (hvu_eq ▸ hc.isAncestor)

end AncestorClosedAndLeaves

/-! ### 2. `r`-Paths, Off-Path Components, and Properties (i)–(iii) -/

section RPathDecomposition

variable {V : Type*} {T : SimpleGraph V}

/-- Vertex set of the `r`-path from `r` to `w` (`main.tex:320`). -/
def rPathSet (hT : T.IsTree) (r w : V) : Set V :=
  {v : V | hT.IsAncestor r v w}

@[simp] theorem mem_rPathSet_iff (hT : T.IsTree) {r w v : V} :
    v ∈ rPathSet hT r w ↔ hT.IsAncestor r v w := by
  rfl

theorem root_mem_rPathSet (hT : T.IsTree) (r w : V) : r ∈ rPathSet hT r w :=
  hT.isAncestor_root r w

theorem end_mem_rPathSet (hT : T.IsTree) (r w : V) : w ∈ rPathSet hT r w :=
  hT.isAncestor_refl r w

/-- `rPathSet hT r w` is ancestor-closed. -/
theorem rPathSet_ancestorClosed (hT : T.IsTree) (r w : V) :
    ∀ x ∈ rPathSet hT r w, ∀ y, hT.IsAncestor r y x → y ∈ rPathSet hT r w :=
  fun _ hx _ hyx ↦ hT.isAncestor_trans hyx hx

/-- Set of roots of components of `T \ P` (`main.tex:322-327`): vertices outside `P` whose
parent lies on `P`. -/
def offPathRoots (hT : T.IsTree) (r w : V) : Set V :=
  {z : V | z ∉ rPathSet hT r w ∧ ∃ p ∈ rPathSet hT r w, hT.IsChild r p z}

/-- Membership characterization for `offPathRoots`. -/
theorem mem_offPathRoots_iff (hT : T.IsTree) {r w z : V} :
    z ∈ offPathRoots hT r w ↔ z ∉ rPathSet hT r w ∧ ∃ p ∈ rPathSet hT r w, hT.IsChild r p z := by
  rfl

/-- Every vertex outside `P` belongs to the sector of a unique root `z ∈ offPathRoots hT r w`. -/
theorem existsUnique_offPathRoot_of_notMem (hT : T.IsTree) (r w : V) {x : V}
    (hx : x ∉ rPathSet hT r w) :
    ∃! z : V, z ∈ offPathRoots hT r w ∧ x ∈ hT.sector r z := by
  classical
  have hInd : ∀ d : ℕ, ∀ y : V, T.dist r y = d → y ∉ rPathSet hT r w →
      ∃ z ∈ offPathRoots hT r w, y ∈ hT.sector r z := by
    intro d
    induction d with
    | zero =>
        intro y hy hynot
        have hyr : y = r := (hT.connected.dist_eq_zero_iff.mp hy).symm
        exact False.elim (hynot (hyr ▸ root_mem_rPathSet hT r w))
    | succ d ih =>
        intro y hy hynot
        have hyne : y ≠ r := by
          intro h
          rw [h, dist_self] at hy
          omega
        obtain ⟨p, hp, _⟩ := hT.existsUnique_parent r hyne
        by_cases hpP : p ∈ rPathSet hT r w
        · exact ⟨y, (mem_offPathRoots_iff hT).mpr ⟨hynot, p, hpP, hp⟩, hT.isAncestor_refl r y⟩
        · have hpdist : T.dist r p = d := by
            have hstep := hp.vertexLength_eq
            rw [vertexLength_def, vertexLength_def] at hstep
            omega
          obtain ⟨z, hz, hpz⟩ := ih p hpdist hpP
          exact ⟨z, hz, hT.isAncestor_trans hpz hp.isAncestor⟩
  obtain ⟨z, hz, hxz⟩ := hInd (T.dist r x) x rfl hx
  refine ⟨z, ⟨hz, hxz⟩, ?_⟩
  rintro z' ⟨hz', hxz'⟩
  obtain ⟨hz'not, p', hp'P, hp'z'⟩ := (mem_offPathRoots_iff hT).mp hz'
  obtain ⟨hznot, p, hpP, hpz⟩ := (mem_offPathRoots_iff hT).mp hz
  rcases isAncestor_or_isAncestor_of_common_descendant hT hxz hxz' with hzz' | hz'z
  · by_contra hne
    have hne' : z ≠ z' := Ne.symm hne
    have hanc_p' : hT.IsAncestor r z p' := by
      have hp' := hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) (u := z) (v := z')
        hp'z'.ne_root
      have hpar : hT.treeParent r z' = p' := (hT.treeParent_eq_iff hp'z'.ne_root).mpr hp'z'
      rw [hpar] at hp'
      exact (hp'.mp hzz').resolve_left hne'
    exact hznot (rPathSet_ancestorClosed hT r w p' hp'P z hanc_p')
  · by_contra hne
    have hanc_p : hT.IsAncestor r z' p := by
      have hp := hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) (u := z') (v := z)
        hpz.ne_root
      have hpar : hT.treeParent r z = p := (hT.treeParent_eq_iff hpz.ne_root).mpr hpz
      rw [hpar] at hp
      exact (hp.mp hz'z).resolve_left hne
    exact hz'not (rPathSet_ancestorClosed hT r w p hpP z' hanc_p)

/-- Every sector `hT.sector r z` of an off-path root `z ∈ offPathRoots hT r w` is disjoint from
`rPathSet hT r w`. -/
theorem sector_subset_compl_rPathSet (hT : T.IsTree) {r w z : V} (hz : z ∈ offPathRoots hT r w) :
    hT.sector r z ⊆ (rPathSet hT r w)ᶜ :=
  fun x hxz hxP ↦ ((mem_offPathRoots_iff hT).mp hz).1 (rPathSet_ancestorClosed hT r w x hxP z hxz)

/-- Two vertices outside `P` lie in the same connected component of `T \ P` iff they belong to
the same off-path root's sector. -/
theorem reachable_compl_rPathSet_iff (hT : T.IsTree) (r w : V)
    (x y : ↥(rPathSet hT r w)ᶜ) :
    (T.induce (rPathSet hT r w)ᶜ).Reachable x y ↔
      ∃ z ∈ offPathRoots hT r w, x.1 ∈ hT.sector r z ∧ y.1 ∈ hT.sector r z := by
  constructor
  · rintro ⟨walk⟩
    induction walk with
    | @nil a =>
        obtain ⟨z, ⟨hz, haz⟩, _⟩ := existsUnique_offPathRoot_of_notMem hT r w a.2
        exact ⟨z, hz, haz, haz⟩
    | @cons a b c hab _ ih =>
        obtain ⟨z, hz, hbz, hcz⟩ := ih
        refine ⟨z, hz, ?_, hcz⟩
        have hadj : T.Adj a.1 b.1 := hab
        rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hadj with hba | hab'
        · rcases eq_or_ne b.1 z with hbz_eq | hbz_ne
          · obtain ⟨p, hpP, hpz⟩ := ((mem_offPathRoots_iff hT).mp hz).2
            have hap : a.1 = p := hba.unique_parent (hbz_eq ▸ hpz)
            exact False.elim (a.2 (hap ▸ hpP))
          · have hp := hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) (u := z) (v := b.1)
              hba.ne_root
            have hpar : hT.treeParent r b.1 = a.1 := (hT.treeParent_eq_iff hba.ne_root).mpr hba
            rw [hpar] at hp
            exact (hp.mp hbz).resolve_left (Ne.symm hbz_ne)
        · exact hT.isAncestor_trans hbz hab'.isAncestor
  · rintro ⟨z, hz, hxz, hyz⟩
    have hmem : ∀ u ∈ (hT.uniquePath x.1 y.1).support, u ∈ (rPathSet hT r w)ᶜ :=
      fun u hu ↦ sector_subset_compl_rPathSet hT hz (hT.mem_sector_of_mem_uniquePath hxz hyz hu)
    exact ⟨(hT.uniquePath x.1 y.1).induce (rPathSet hT r w)ᶜ hmem⟩

/-- Canonical bijection between connected components of `T \ P` and `offPathRoots hT r w`
(`main.tex:322-327`). -/
noncomputable def connectedComponentComplRPathEquiv (hT : T.IsTree) (r w : V) :
    (T.induce (rPathSet hT r w)ᶜ).ConnectedComponent ≃ offPathRoots hT r w := by
  classical
  let toFun : (T.induce (rPathSet hT r w)ᶜ).ConnectedComponent → offPathRoots hT r w :=
    Quot.lift
      (fun x ↦ ⟨(existsUnique_offPathRoot_of_notMem hT r w x.2).choose,
        (existsUnique_offPathRoot_of_notMem hT r w x.2).choose_spec.1.1⟩)
      (fun x y hxy ↦ by
        obtain ⟨z, hz, hxz, hyz⟩ := (reachable_compl_rPathSet_iff hT r w x y).mp hxy
        have hx := (existsUnique_offPathRoot_of_notMem hT r w x.2).choose_spec.2 z ⟨hz, hxz⟩
        have hy := (existsUnique_offPathRoot_of_notMem hT r w y.2).choose_spec.2 z ⟨hz, hyz⟩
        exact Subtype.ext (hx.symm.trans hy))
  let invFun : offPathRoots hT r w → (T.induce (rPathSet hT r w)ᶜ).ConnectedComponent :=
    fun z ↦ (T.induce (rPathSet hT r w)ᶜ).connectedComponentMk
      ⟨z.1, ((mem_offPathRoots_iff hT).mp z.2).1⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · intro C
    refine C.ind fun x ↦ ?_
    apply ConnectedComponent.eq.mpr
    rw [reachable_compl_rPathSet_iff]
    let z := (existsUnique_offPathRoot_of_notMem hT r w x.2).choose
    have hz := (existsUnique_offPathRoot_of_notMem hT r w x.2).choose_spec.1
    exact ⟨z, hz.1, hT.isAncestor_refl r z, hz.2⟩
  · intro z
    apply Subtype.ext
    exact ((existsUnique_offPathRoot_of_notMem hT r w
      ((mem_offPathRoots_iff hT).mp z.2).1).choose_spec.2 z.1
      ⟨z.2, hT.isAncestor_refl r z.1⟩).symm

/-- Number of leaves of `T` in a connected component `C` of `T \ P` equals the leaf count of
its corresponding sector subtree `T_z`. -/
theorem card_leaves_connectedComponent_eq (hT : T.IsTree) (r w : V)
    (C : (T.induce (rPathSet hT r w)ᶜ).ConnectedComponent) :
    Nat.card {x : ↥(rPathSet hT r w)ᶜ |
        (T.induce (rPathSet hT r w)ᶜ).connectedComponentMk x = C ∧ hT.IsLeaf r x.1} =
      numLeaves (hT.isTree_sectorGraph r (connectedComponentComplRPathEquiv hT r w C).1)
        (hT.sectorRoot r (connectedComponentComplRPathEquiv hT r w C).1) := by
  let z := connectedComponentComplRPathEquiv hT r w C
  have hz_not : z.1 ∉ rPathSet hT r w := ((mem_offPathRoots_iff hT).mp z.2).1
  rw [numLeaves_sectorGraph_eq]
  have hC_eq : C = (T.induce (rPathSet hT r w)ᶜ).connectedComponentMk ⟨z.1, hz_not⟩ :=
    ((connectedComponentComplRPathEquiv hT r w).left_inv C).symm
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, (mem_sectorLeaves_iff hT).mpr ⟨x.2.2, ?_⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, sector_subset_compl_rPathSet hT z.2 ((mem_sectorLeaves_iff hT).mp y.2).2⟩,
          ?_, ((mem_sectorLeaves_iff hT).mp y.2).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  · have hreach : (T.induce (rPathSet hT r w)ᶜ).Reachable x.1 ⟨z.1, hz_not⟩ :=
      ConnectedComponent.eq.mp (x.2.1.trans hC_eq)
    obtain ⟨z', hz', hxz', hzz'⟩ := (reachable_compl_rPathSet_iff hT r w _ _).mp hreach
    have heq : z' = z.1 :=
      (existsUnique_offPathRoot_of_notMem hT r w hz_not).unique ⟨hz', hzz'⟩
        ⟨z.2, hT.isAncestor_refl r z.1⟩
    exact heq ▸ hxz'
  · have hreach : (T.induce (rPathSet hT r w)ᶜ).Reachable
        ⟨y.1, sector_subset_compl_rPathSet hT z.2 ((mem_sectorLeaves_iff hT).mp y.2).2⟩
        ⟨z.1, hz_not⟩ := by
      rw [reachable_compl_rPathSet_iff]
      exact ⟨z.1, z.2, ((mem_sectorLeaves_iff hT).mp y.2).2, hT.isAncestor_refl r z.1⟩
    exact (ConnectedComponent.eq.mpr hreach).trans hC_eq.symm

/-- Property (i) of `main.tex:327`: the root `z ∈ offPathRoots hT r w` is the unique vertex of
its component `hT.sector r z` closest to `r` in `T`. -/
theorem dist_root_lt_of_mem_sector_ne (hT : T.IsTree) {r z x : V}
    (hx : x ∈ hT.sector r z) (hne : x ≠ z) : T.dist r z < T.dist r x :=
  hT.vertexLength_lt_of_isAncestor_ne hx (Ne.symm hne)

/-- Vertex set of the caterpillar base `T_0` consisting of all edges incident with at least one
vertex of `P` (`main.tex:323`): `P ∪ offPathRoots hT r w`. -/
def rPathBaseSet (hT : T.IsTree) (r w : V) : Set V :=
  rPathSet hT r w ∪ offPathRoots hT r w

/-- Membership characterization for `rPathBaseSet`. -/
theorem mem_rPathBaseSet_iff (hT : T.IsTree) {r w x : V} :
    x ∈ rPathBaseSet hT r w ↔ x ∈ rPathSet hT r w ∨ x ∈ offPathRoots hT r w := by
  rfl

theorem root_mem_rPathBaseSet (hT : T.IsTree) (r w : V) : r ∈ rPathBaseSet hT r w :=
  (mem_rPathBaseSet_iff hT).mpr (Or.inl (root_mem_rPathSet hT r w))

/-- `rPathBaseSet hT r w` is ancestor-closed. -/
theorem rPathBaseSet_ancestorClosed (hT : T.IsTree) (r w : V) :
    ∀ x ∈ rPathBaseSet hT r w, ∀ y, hT.IsAncestor r y x → y ∈ rPathBaseSet hT r w := by
  intro x hx y hyx
  rw [mem_rPathBaseSet_iff] at hx ⊢
  rcases hx with hxP | hxR
  · exact Or.inl (rPathSet_ancestorClosed hT r w x hxP y hyx)
  · rcases eq_or_ne y x with rfl | hne
    · exact Or.inr hxR
    · obtain ⟨p, hpP, hpx⟩ := ((mem_offPathRoots_iff hT).mp hxR).2
      have hpar : hT.treeParent r x = p := (hT.treeParent_eq_iff hpx.ne_root).mpr hpx
      have hyp : hT.IsAncestor r y p := by
        have h := (hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) (u := y) (v := x)
          hpx.ne_root).mp hyx
        rw [hpar] at h
        exact h.resolve_left hne
      exact Or.inl (rPathSet_ancestorClosed hT r w p hpP y hyp)

/-- Every `z ∈ offPathRoots hT r w` is a leaf of the base tree `T₀ = T[rPathBaseSet hT r w]`. -/
theorem isLeaf_rPathBase_of_mem_offPathRoots (hT : T.IsTree) (r w : V) {z : V}
    (hz : z ∈ offPathRoots hT r w) :
    (isTree_induce_ancestorClosed hT r (rPathBaseSet hT r w)
      (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)).IsLeaf
      ⟨r, root_mem_rPathBaseSet hT r w⟩ ⟨z, (mem_rPathBaseSet_iff hT).mpr (Or.inr hz)⟩ := by
  rw [isLeaf_induce_ancestorClosed_iff hT r (rPathBaseSet hT r w)
    (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)]
  intro y hy hyS
  rw [mem_rPathBaseSet_iff] at hyS
  rcases hyS with hyP | hyR
  · exact ((mem_offPathRoots_iff hT).mp hz).1
      (rPathSet_ancestorClosed hT r w y hyP z hy.isAncestor)
  · obtain ⟨p, hpP, hpy⟩ := ((mem_offPathRoots_iff hT).mp hyR).2
    have hzp : z = p := hy.unique_parent hpy
    exact ((mem_offPathRoots_iff hT).mp hz).1 (hzp ▸ hpP)

/-- Every child edge leaving `rPathBaseSet hT r w` starts at a leaf of `T₀` (in fact in
`offPathRoots hT r w`). -/
theorem isLeaf_rPathBase_of_child_notMem (hT : T.IsTree) (r w : V) {x : V}
    (hx : x ∈ rPathBaseSet hT r w) {y : V} (hxy : hT.IsChild r x y)
    (hy : y ∉ rPathBaseSet hT r w) :
    (isTree_induce_ancestorClosed hT r (rPathBaseSet hT r w)
      (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)).IsLeaf
      ⟨r, root_mem_rPathBaseSet hT r w⟩ ⟨x, hx⟩ := by
  rcases (mem_rPathBaseSet_iff hT).mp hx with hxP | hxR
  · exfalso
    by_cases hyP : y ∈ rPathSet hT r w
    · exact hy ((mem_rPathBaseSet_iff hT).mpr (Or.inl hyP))
    · exact hy ((mem_rPathBaseSet_iff hT).mpr
        (Or.inr ((mem_offPathRoots_iff hT).mpr ⟨hyP, x, hxP, hxy⟩)))
  · exact isLeaf_rPathBase_of_mem_offPathRoots hT r w hxR

/-- The base tree `T₀ = T[rPathBaseSet hT r w]` is always a caterpillar (`main.tex:323`). -/
theorem isCaterpillar_rPathBase (hT : T.IsTree) (r w : V) :
    IsCaterpillar (isTree_induce_ancestorClosed hT r (rPathBaseSet hT r w)
      (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w))
      ⟨r, root_mem_rPathBaseSet hT r w⟩ := by
  let S₀ := rPathBaseSet hT r w
  rw [isCaterpillar_iff]
  by_cases hwleaf : hT.IsLeaf r w
  · refine ⟨⟨w, (mem_rPathBaseSet_iff hT).mpr (Or.inl (end_mem_rPathSet hT r w))⟩, ?_,
      fun v hv ↦ ?_⟩
    · rw [isLeaf_induce_ancestorClosed_iff hT r S₀
        (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)]
      exact fun y hy _ ↦ (hT.isLeaf_iff.mp hwleaf) y hy
    · rcases (mem_rPathBaseSet_iff hT).mp v.2 with hvP | hvR
      · exfalso
        exact hv ((isAncestor_induce_ancestorClosed_iff hT r S₀
          (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)).mpr hvP)
      · exact isLeaf_rPathBase_of_mem_offPathRoots hT r w hvR
  · obtain ⟨c, hc⟩ := hT.not_isLeaf_iff_isInternal.mp hwleaf
    have hcnotP : c ∉ rPathSet hT r w := by
      intro hcP
      have hwc : w = c := hT.isAncestor_antisymm hc.isAncestor hcP
      exact hc.ne hwc
    have hcR : c ∈ offPathRoots hT r w :=
      (mem_offPathRoots_iff hT).mpr ⟨hcnotP, w, end_mem_rPathSet hT r w, hc⟩
    refine ⟨⟨c, (mem_rPathBaseSet_iff hT).mpr (Or.inr hcR)⟩,
      isLeaf_rPathBase_of_mem_offPathRoots hT r w hcR, fun v hv ↦ ?_⟩
    rcases (mem_rPathBaseSet_iff hT).mp v.2 with hvP | hvR
    · exfalso
      have hvc : hT.IsAncestor r v.1 c := hT.isAncestor_trans hvP hc.isAncestor
      exact hv ((isAncestor_induce_ancestorClosed_iff hT r S₀
        (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)).mpr hvc)
    · exact isLeaf_rPathBase_of_mem_offPathRoots hT r w hvR

/-- Property (ii) of `main.tex:328`: every edge `{a, b}` of `T` either has at least one
endpoint on `P` (hence lies in `T₀`) or has both endpoints in `hT.sector r z` for a unique
nontrivial root `z ∈ offPathRoots hT r w` (`¬ hT.IsLeaf r z`), and these two cases are mutually
exclusive. -/
theorem edge_partition_rPath (hT : T.IsTree) (r w : V) {a b : V} (hab : T.Adj a b) :
    (a ∈ rPathSet hT r w ∨ b ∈ rPathSet hT r w) ↔
      ¬ ∃ z ∈ offPathRoots hT r w, ¬ hT.IsLeaf r z ∧ a ∈ hT.sector r z ∧ b ∈ hT.sector r z := by
  constructor
  · rintro (haP | hbP) ⟨z, hz, _, haz, hbz⟩
    · exact sector_subset_compl_rPathSet hT hz haz haP
    · exact sector_subset_compl_rPathSet hT hz hbz hbP
  · intro hno
    by_contra hnot
    push Not at hnot
    obtain ⟨haNot, hbNot⟩ := hnot
    obtain ⟨z, hz, haz, hbz⟩ :=
      (reachable_compl_rPathSet_iff hT r w ⟨a, haNot⟩ ⟨b, hbNot⟩).mp
        (Adj.reachable (show (T.induce (rPathSet hT r w)ᶜ).Adj ⟨a, haNot⟩ ⟨b, hbNot⟩ from hab))
    have hznl : ¬ hT.IsLeaf r z := by
      intro hzleaf
      have ha_eq : a = z := by
        by_contra hne
        obtain ⟨c, ⟨hc, _⟩, _⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := z) (v := a)).mp ⟨haz, hne⟩
        exact (hT.isLeaf_iff.mp hzleaf) c hc
      have hb_eq : b = z := by
        by_contra hne
        obtain ⟨c, ⟨hc, _⟩, _⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := z) (v := b)).mp ⟨hbz, hne⟩
        exact (hT.isLeaf_iff.mp hzleaf) c hc
      exact hab.ne (ha_eq.trans hb_eq.symm)
    exact hno ⟨z, hz, hznl, haz, hbz⟩

end RPathDecomposition

/-! ### 3. Monotonicity of `𝒞_p`, Lemma 1 (`lmm: cater`), and Theorem 2 (`thm: cater`) -/

section MainCaterpillarTheorems

private theorem iso_dist_eq {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (e : G₁ ≃g G₂) (a b : W₁) :
    G₂.dist (e a) (e b) = G₁.dist a b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := h₁.connected.exists_walk_length_eq_dist a b
    have hlen : (p.map e.toHom).length = p.length := p.length_map _
    exact hp ▸ hlen ▸ dist_le (p.map e.toHom)
  · obtain ⟨q, hq⟩ := h₂.connected.exists_walk_length_eq_dist (e a) (e b)
    have hlen : (q.map e.symm.toHom).length = q.length := q.length_map _
    have hle := dist_le (q.map e.symm.toHom)
    rw [hlen, hq] at hle
    have ha : e.symm.toHom (e a) = a := e.symm_apply_apply a
    have hb : e.symm.toHom (e b) = b := e.symm_apply_apply b
    rwa [ha, hb] at hle

/-- Rooted tree isomorphisms preserve membership in `InCaterpillarClass q`. -/
theorem inCaterpillarClass_of_iso.{u} :
    ∀ {q : ℕ} {W₁ W₂ : Type u} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
      {h₁ : G₁.IsTree} {h₂ : G₂.IsTree} {o₁ : W₁} {o₂ : W₂},
      (e : G₁ ≃g G₂) → e o₁ = o₂ → InCaterpillarClass q h₁ o₁ → InCaterpillarClass q h₂ o₂ := by
  intro q
  induction q with
  | zero =>
      intro W₁ W₂ G₁ G₂ h₁ h₂ o₁ o₂ e he hc
      have hdist : ∀ a b : W₁, G₂.dist (e a) (e b) = G₁.dist a b := iso_dist_eq h₁ h₂ e
      have hanc_iff : ∀ a b : W₁, h₂.IsAncestor o₂ (e a) (e b) ↔ h₁.IsAncestor o₁ a b := by
        intro a b
        rw [h₂.isAncestor_iff_dist_add_dist_eq, h₁.isAncestor_iff_dist_add_dist_eq, ← he,
          hdist o₁ a, hdist a b, hdist o₁ b]
      have hchild_iff : ∀ a b : W₁, h₂.IsChild o₂ (e a) (e b) ↔ h₁.IsChild o₁ a b := by
        intro a b
        rw [h₂.isChild_def, h₁.isChild_def, e.map_adj_iff, hanc_iff]
      have hleaf_iff : ∀ a : W₁, h₂.IsLeaf o₂ (e a) ↔ h₁.IsLeaf o₁ a := by
        intro a
        rw [h₂.isLeaf_iff, h₁.isLeaf_iff]
        constructor
        · intro h b hb
          exact h (e b) ((hchild_iff a b).mpr hb)
        · intro h c hc
          have hc' : h₁.IsChild o₁ a (e.symm c) := by
            rw [← hchild_iff, e.apply_symm_apply]
            exact hc
          exact h (e.symm c) hc'
      cases hc with
      | zero hcat₁ =>
          obtain ⟨w, hwleaf, hwcat⟩ := isCaterpillar_iff.mp hcat₁
          refine InCaterpillarClass.zero (isCaterpillar_iff.mpr ⟨e w, (hleaf_iff w).mpr hwleaf,
            fun v hv ↦ ?_⟩)
          have hv₁ : e.symm v ∉ (h₁.uniquePath o₁ w).support := by
            intro hmem
            have hanc₂ : h₂.IsAncestor o₂ v (e w) := by
              have := (hanc_iff (e.symm v) w).mpr hmem
              simpa using this
            exact hv hanc₂
          have hvl := hwcat (e.symm v) hv₁
          simpa using (hleaf_iff (e.symm v)).mpr hvl
  | succ q ih =>
      intro W₁ W₂ G₁ G₂ h₁ h₂ o₁ o₂ e he hc
      have hdist : ∀ a b : W₁, G₂.dist (e a) (e b) = G₁.dist a b := iso_dist_eq h₁ h₂ e
      have hanc_iff : ∀ a b : W₁, h₂.IsAncestor o₂ (e a) (e b) ↔ h₁.IsAncestor o₁ a b := by
        intro a b
        rw [h₂.isAncestor_iff_dist_add_dist_eq, h₁.isAncestor_iff_dist_add_dist_eq, ← he,
          hdist o₁ a, hdist a b, hdist o₁ b]
      have hchild_iff : ∀ a b : W₁, h₂.IsChild o₂ (e a) (e b) ↔ h₁.IsChild o₁ a b := by
        intro a b
        rw [h₂.isChild_def, h₁.isChild_def, e.map_adj_iff, hanc_iff]
      have hleaf_iff : ∀ a : W₁, h₂.IsLeaf o₂ (e a) ↔ h₁.IsLeaf o₁ a := by
        intro a
        rw [h₂.isLeaf_iff, h₁.isLeaf_iff]
        constructor
        · intro h b hb
          exact h (e b) ((hchild_iff a b).mpr hb)
        · intro h c hc
          have hc' : h₁.IsChild o₁ a (e.symm c) := by
            rw [← hchild_iff, e.apply_symm_apply]
            exact hc
          exact h (e.symm c) hc'
      cases hc with
      | succ S₁ ho₁ hanc₁ hcat₁ hleaf₁ hsub₁ =>
          let S₂ : Set W₂ := e '' S₁
          have ho₂ : o₂ ∈ S₂ := ⟨o₁, ho₁, he⟩
          have hanc₂ : ∀ x ∈ S₂, ∀ y, h₂.IsAncestor o₂ y x → y ∈ S₂ := by
            rintro _ ⟨a, ha, rfl⟩ y hy
            refine ⟨e.symm y, hanc₁ a ha (e.symm y) ?_, e.apply_symm_apply y⟩
            rw [← hanc_iff, e.apply_symm_apply]
            exact hy
          let eS : G₁.induce S₁ ≃g G₂.induce S₂ :=
            { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
              invFun := fun y ↦ ⟨e.symm y.1, by
                rcases y.2 with ⟨a, ha, hya⟩
                simpa [← hya] using ha⟩
              left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
              map_rel_iff' := fun {a b} ↦ e.map_adj_iff }
          have hcat₂ : IsCaterpillar (isTree_induce_ancestorClosed h₂ o₂ S₂ ho₂ hanc₂)
              ⟨o₂, ho₂⟩ := by
            obtain ⟨w, hwl, hwc⟩ := isCaterpillar_iff.mp hcat₁
            rw [isCaterpillar_iff]
            refine ⟨eS w, ?_, fun v hv ↦ ?_⟩
            · rw [isLeaf_induce_ancestorClosed_iff h₂ o₂ S₂ ho₂ hanc₂]
              intro y hy hyS
              rcases hyS with ⟨b, hb, rfl⟩
              exact (isLeaf_induce_ancestorClosed_iff h₁ o₁ S₁ ho₁ hanc₁).mp hwl b
                ((hchild_iff w.1 b).mp hy) hb
            · have heSv : e (eS.symm v).1 = v.1 := e.apply_symm_apply v.1
              have hvS : eS.symm v ∉ ((isTree_induce_ancestorClosed h₁ o₁ S₁ ho₁ hanc₁).uniquePath
                  ⟨o₁, ho₁⟩ w).support := by
                intro hmem
                have hanc_sub : h₁.IsAncestor o₁ (eS.symm v).1 w.1 :=
                  (isAncestor_induce_ancestorClosed_iff h₁ o₁ S₁ ho₁ hanc₁).mp hmem
                have hanc_sub₂ : h₂.IsAncestor o₂ v.1 (eS w).1 := by
                  have h' := (hanc_iff (eS.symm v).1 w.1).mpr hanc_sub
                  rwa [heSv] at h'
                exact hv ((isAncestor_induce_ancestorClosed_iff h₂ o₂ S₂ ho₂ hanc₂).mpr hanc_sub₂)
              have hvl := hwc (eS.symm v) hvS
              rw [isLeaf_induce_ancestorClosed_iff h₂ o₂ S₂ ho₂ hanc₂]
              intro y hy hyS
              rcases hyS with ⟨b, hb, rfl⟩
              have hcb : h₁.IsChild o₁ (eS.symm v).1 b := by
                rw [← hchild_iff, heSv]
                exact hy
              exact (isLeaf_induce_ancestorClosed_iff h₁ o₁ S₁ ho₁ hanc₁).mp hvl b hcb hb
          have hleaf₂ : ∀ x (hx : x ∈ S₂) (y : W₂), h₂.IsChild o₂ x y → y ∉ S₂ →
              (isTree_induce_ancestorClosed h₂ o₂ S₂ ho₂ hanc₂).IsLeaf ⟨o₂, ho₂⟩ ⟨x, hx⟩ := by
            rintro _ ⟨a, ha, rfl⟩ y hy hyNot
            rw [isLeaf_induce_ancestorClosed_iff h₂ o₂ S₂ ho₂ hanc₂]
            have hyNot₁ : e.symm y ∉ S₁ := fun h ↦ hyNot ⟨e.symm y, h, e.apply_symm_apply y⟩
            have hch₁ : h₁.IsChild o₁ a (e.symm y) := by
              rw [← hchild_iff, e.apply_symm_apply]
              exact hy
            have hal := hleaf₁ a ha (e.symm y) hch₁ hyNot₁
            intro b hb hbS
            rcases hbS with ⟨c, hc, rfl⟩
            exact (isLeaf_induce_ancestorClosed_iff h₁ o₁ S₁ ho₁ hanc₁).mp hal c
              ((hchild_iff a c).mp hb) hc
          refine InCaterpillarClass.succ S₂ ho₂ hanc₂ hcat₂ hleaf₂ fun z hz hzl hznl ↦ ?_
          rcases hz with ⟨a, ha, rfl⟩
          have hal : (isTree_induce_ancestorClosed h₁ o₁ S₁ ho₁ hanc₁).IsLeaf
              ⟨o₁, ho₁⟩ ⟨a, ha⟩ := by
            rw [isLeaf_induce_ancestorClosed_iff h₁ o₁ S₁ ho₁ hanc₁]
            intro b hb hbS
            exact (isLeaf_induce_ancestorClosed_iff h₂ o₂ S₂ ho₂ hanc₂).mp hzl (e b)
              ((hchild_iff a b).mpr hb) ⟨b, hbS, rfl⟩
          have hanl : ¬ h₁.IsLeaf o₁ a := fun h ↦ hznl ((hleaf_iff a).mpr h)
          let eSec : h₁.sectorGraph o₁ a ≃g h₂.sectorGraph o₂ (e a) :=
            { toFun := fun x ↦ ⟨e x.1, (hanc_iff a x.1).mpr x.2⟩
              invFun := fun y ↦ ⟨e.symm y.1, by
                have hy2 : h₂.IsAncestor o₂ (e a) y.1 := y.2
                rw [← e.apply_symm_apply y.1] at hy2
                exact (hanc_iff a (e.symm y.1)).mp hy2⟩
              left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
              right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
              map_rel_iff' := fun {x y} ↦ e.map_adj_iff }
          exact ih eSec (Subtype.ext rfl) (hsub₁ a ha hal hanl)

/-- `𝒞_p ⊆ 𝒞_{p+1}` (`main.tex:319`), obtained by attaching `T` to the root of `K_1 ∈ 𝒞_0`. -/
theorem inCaterpillarClass_succ.{u} {p : ℕ} {V : Type u} {T : SimpleGraph V} {hT : T.IsTree}
    {r : V} (h : InCaterpillarClass p hT r) : InCaterpillarClass (p + 1) hT r := by
  have hr : r ∈ ({r} : Set V) := Set.mem_singleton r
  have hanc : ∀ x ∈ ({r} : Set V), ∀ y, hT.IsAncestor r y x → y ∈ ({r} : Set V) := by
    intro x hx y hyx
    rw [Set.mem_singleton_iff] at hx ⊢
    exact hT.isAncestor_root_iff.mp (hx ▸ hyx)
  have hcat : IsCaterpillar (isTree_induce_ancestorClosed hT r {r} hr hanc) ⟨r, hr⟩ := by
    rw [isCaterpillar_iff]
    refine ⟨⟨r, hr⟩, ?_, fun v hv ↦ ?_⟩
    · rw [isLeaf_induce_ancestorClosed_iff hT r {r} hr hanc]
      intro y hy hyr
      rw [Set.mem_singleton_iff] at hyr
      exact hy.ne_root hyr
    · exfalso
      have hv_eq : v = ⟨r, hr⟩ := Subtype.ext (Set.mem_singleton_iff.mp v.2)
      exact hv (hv_eq ▸ (isTree_induce_ancestorClosed hT r {r} hr hanc).isAncestor_refl _ _)
  have hleaf : ∀ x (hx : x ∈ ({r} : Set V)) (y : V), hT.IsChild r x y → y ∉ ({r} : Set V) →
      (isTree_induce_ancestorClosed hT r {r} hr hanc).IsLeaf ⟨r, hr⟩ ⟨x, hx⟩ := by
    intro x hx _ _ _
    rw [isLeaf_induce_ancestorClosed_iff hT r {r} hr hanc]
    intro y hy hyr
    rw [Set.mem_singleton_iff] at hyr
    exact hy.ne_root hyr
  refine InCaterpillarClass.succ {r} hr hanc hcat hleaf fun z hz _ _ ↦ ?_
  have hzr : z = r := Set.mem_singleton_iff.mp hz
  let eRoot : T ≃g hT.sectorGraph r z :=
    { toFun := fun x ↦ ⟨x, hzr ▸ hT.isAncestor_root r x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact inCaterpillarClass_of_iso eRoot (Subtype.ext hzr.symm) h

/-- Monotonicity of the caterpillar hierarchy: `p ≤ q → 𝒞_p ⊆ 𝒞_q` (`main.tex:319`). -/
theorem inCaterpillarClass_mono.{u} {p q : ℕ} (hpq : p ≤ q) {V : Type u} {T : SimpleGraph V}
    {hT : T.IsTree} {r : V} (h : InCaterpillarClass p hT r) : InCaterpillarClass q hT r := by
  induction hpq with
  | refl => exact h
  | step _ ih => exact inCaterpillarClass_succ ih

/-- Maximum leaf count among all off-path subtrees of `T \ P` for an `r`-path ending at `w`
(`h(P)` in `main.tex:348`). -/
private noncomputable def maxOffPathLeaves {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (r w : V) : ℕ := by
  classical
  exact (Finset.univ.filter (· ∈ offPathRoots hT r w)).sup fun z ↦
    numLeaves (hT.isTree_sectorGraph r z) (hT.sectorRoot r z)

/-- **Lemma 1 (`lmm: cater`, `main.tex:339-364`)**: Every finite rooted tree `(T, r)` with
`n = numLeaves hT r` (`n ≥ 1`) has an `r`-path `P` (from `r` to some `w`) such that every
off-path component of `T \ P` has at most `n / 2` leaves. (Generalized to hold for all finite
rooted trees without requiring `NoUnaryNonRoot`.) -/
theorem exists_rPath_components_leaves_le_half {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (r : V) :
    ∃ w : V,
      (∀ z ∈ offPathRoots hT r w,
        2 * numLeaves (hT.isTree_sectorGraph r z) (hT.sectorRoot r z) ≤ numLeaves hT r) ∧
      (∀ C : (T.induce (rPathSet hT r w)ᶜ).ConnectedComponent,
        2 * Nat.card {x : ↥(rPathSet hT r w)ᶜ |
          (T.induce (rPathSet hT r w)ᶜ).connectedComponentMk x = C ∧ hT.IsLeaf r x.1} ≤
          numLeaves hT r) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  obtain ⟨w, -, hwMin⟩ := Finset.exists_min_image Finset.univ (maxOffPathLeaves hT r)
    ⟨r, Finset.mem_univ r⟩
  have hle_z : ∀ z ∈ offPathRoots hT r w,
      2 * numLeaves (hT.isTree_sectorGraph r z) (hT.sectorRoot r z) ≤ numLeaves hT r := by
    by_contra hnot
    push Not at hnot
    obtain ⟨z, hz, hgt⟩ := hnot
    let n₁ := numLeaves (hT.isTree_sectorGraph r z) (hT.sectorRoot r z)
    have hn₁_ge2 : 2 ≤ n₁ := by
      have hn_pos : 1 ≤ numLeaves hT r := numLeaves_pos hT r
      by_contra hlt2
      have hn₁_eq1 : n₁ = 1 := by
        have := numLeaves_sectorGraph_pos hT r z
        omega
      have hn_eq1 : numLeaves hT r = 1 := by omega
      obtain ⟨wleaf, hwleaf⟩ := exists_isLeaf hT r
      have hwleaf_not : ∀ u ∈ offPathRoots hT r wleaf, False := by
        intro u hu
        obtain ⟨v, hvu, hvleaf⟩ := exists_isLeaf_of_isAncestor hT r u
        have hcard1 : Nat.card (leafSet hT r) ≤ 1 := by
          rw [← numLeaves_eq_card]
          omega
        have hsub : Subsingleton (leafSet hT r) :=
          Finite.card_le_one_iff_subsingleton.mp hcard1
        have heq : v = wleaf := congrArg Subtype.val
          (@Subsingleton.elim _ hsub ⟨v, (mem_leafSet_iff hT).mpr hvleaf⟩
            ⟨wleaf, (mem_leafSet_iff hT).mpr hwleaf⟩)
        exact sector_subset_compl_rPathSet hT hu hvu (heq ▸ end_mem_rPathSet hT r wleaf)
      have hmax0 : maxOffPathLeaves hT r wleaf = 0 := by
        unfold maxOffPathLeaves
        change (Finset.univ.filter (· ∈ offPathRoots hT r wleaf)).sup _ = ⊥
        rw [Finset.sup_eq_bot_iff]
        intro u hu
        exact False.elim (hwleaf_not u (Finset.mem_filter.mp hu).2)
      have hz_le : n₁ ≤ maxOffPathLeaves hT r w := by
        unfold maxOffPathLeaves
        exact Finset.le_sup (f := fun u ↦ numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
      have hmin_le := hwMin wleaf (Finset.mem_univ wleaf)
      omega
    let S : Finset V := Finset.univ.filter fun u ↦
      u ∈ hT.sector r z ∧ numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) = n₁
    have hSne : S.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z,
      hT.self_mem_sector r z, rfl⟩⟩
    obtain ⟨zStar, hzStarS, hzStarMax⟩ := Finset.exists_max_image S (T.vertexLength r) hSne
    obtain ⟨hzStar_sec, hzStar_eq⟩ := (Finset.mem_filter.mp hzStarS).2
    have hlt_max : maxOffPathLeaves hT r zStar < n₁ := by
      unfold maxOffPathLeaves
      have hbot : 0 < n₁ := by omega
      rw [Finset.sup_lt_iff hbot]
      intro u hu
      have huR : u ∈ offPathRoots hT r zStar := (Finset.mem_filter.mp hu).2
      obtain ⟨huNot, p, hpP, hpu⟩ := (mem_offPathRoots_iff hT).mp huR
      by_cases huz : u ∈ hT.sector r zStar
      · have hp_eq : p = zStar := by
          have hp_anc_zStar : hT.IsAncestor r p zStar := hpP
          have hpar := hT.isAncestor_iff_eq_or_isAncestor_treeParent (o := r) (u := zStar) (v := u)
            hpu.ne_root
          have hpar_eq : hT.treeParent r u = p := (hT.treeParent_eq_iff hpu.ne_root).mpr hpu
          rw [hpar_eq] at hpar
          have hu_ne : zStar ≠ u := fun h ↦ huNot (h ▸ end_mem_rPathSet hT r zStar)
          exact hT.isAncestor_antisymm hp_anc_zStar ((hpar.mp huz).resolve_left hu_ne)
        have hu_sec_z : u ∈ hT.sector r z := hT.isAncestor_trans hzStar_sec huz
        have hu_le : numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) ≤ n₁ := by
          rw [← hzStar_eq, numLeaves_sectorGraph_eq, numLeaves_sectorGraph_eq]
          simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          refine Finset.card_le_card fun v hv ↦ ?_
          rw [Finset.mem_filter] at hv ⊢
          have hv' := (mem_sectorLeaves_iff hT).mp hv.2
          exact ⟨Finset.mem_univ v,
            (mem_sectorLeaves_iff hT).mpr ⟨hv'.1, hT.isAncestor_trans huz hv'.2⟩⟩
        by_contra hge
        have hu_eq : numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) = n₁ := by omega
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_sec_z, hu_eq⟩
        have hle' := hzStarMax u huS
        have hstep : T.vertexLength r u = T.vertexLength r zStar + 1 :=
          hp_eq ▸ hpu.vertexLength_eq
        omega
      · have hdisj : Disjoint (sectorLeaves hT r u) (sectorLeaves hT r zStar) := by
          rw [Set.disjoint_left]
          intro v hvu hvz
          rcases isAncestor_or_isAncestor_of_common_descendant hT
              ((mem_sectorLeaves_iff hT).mp hvu).2
              ((mem_sectorLeaves_iff hT).mp hvz).2 with h1 | h2
          · exact huNot h1
          · exact huz h2
        have hle_tot : numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u) + n₁ ≤
            numLeaves hT r := by
          rw [← hzStar_eq, numLeaves_sectorGraph_eq, numLeaves_sectorGraph_eq, numLeaves_eq_card]
          simp_rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hdisjF : Disjoint (Finset.univ.filter (· ∈ sectorLeaves hT r u))
              (Finset.univ.filter (· ∈ sectorLeaves hT r zStar)) := by
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            exact Set.disjoint_left.mp hdisj
              (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2
          rw [← Finset.card_union_of_disjoint hdisjF]
          refine Finset.card_le_card fun x hx ↦ ?_
          rw [Finset.mem_union] at hx
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ x, (mem_leafSet_iff hT).mpr (hx.elim
            (fun h ↦ ((mem_sectorLeaves_iff hT).mp (Finset.mem_filter.mp h).2).1)
            (fun h ↦ ((mem_sectorLeaves_iff hT).mp (Finset.mem_filter.mp h).2).1))⟩
        omega
    have hz_le : n₁ ≤ maxOffPathLeaves hT r w := by
      unfold maxOffPathLeaves
      exact Finset.le_sup (f := fun u ↦ numLeaves (hT.isTree_sectorGraph r u) (hT.sectorRoot r u))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩)
    have hmin_le := hwMin zStar (Finset.mem_univ zStar)
    omega
  refine ⟨w, hle_z, fun C ↦ ?_⟩
  rw [card_leaves_connectedComponent_eq hT r w C]
  exact hle_z _ (connectedComponentComplRPathEquiv hT r w C).2

/-- **Theorem 2 (`thm: cater`, `main.tex:334-337, 365-370`)** (generalized): For every `n ≥ 1`,
every finite rooted tree `(T, r)` with at most `n` leaves belongs to `𝒞_{⌊log₂ n⌋}`. -/
theorem inCaterpillarClass_log2_of_numLeaves_le.{u} :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ {V : Type u} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (r : V),
        numLeaves hT r ≤ n → InCaterpillarClass (Nat.log 2 n) hT r := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro hn V _ T hT r hle
      by_cases h1 : n = 1
      · subst h1
        rw [Nat.log_one_right]
        exact InCaterpillarClass.zero (isCaterpillar_of_numLeaves_le_one hT r hle)
      · have hn2 : 2 ≤ n := by omega
        have hlog_eq : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
          have hdiv := Nat.log_div_base 2 n
          have hpos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn2)
          omega
        rw [hlog_eq]
        obtain ⟨w, hw_z, _⟩ := exists_rPath_components_leaves_le_half hT r
        let S₀ := rPathBaseSet hT r w
        refine InCaterpillarClass.succ S₀ (root_mem_rPathBaseSet hT r w)
          (rPathBaseSet_ancestorClosed hT r w) (isCaterpillar_rPathBase hT r w)
          (fun x hx y hxy hy ↦ isLeaf_rPathBase_of_child_notMem hT r w hx hxy hy)
          fun z hz hzl hznl ↦ ?_
        have hzR : z ∈ offPathRoots hT r w := by
          rcases (mem_rPathBaseSet_iff hT).mp hz with hzP | hzR
          · exfalso
            obtain ⟨c, hc⟩ := hT.not_isLeaf_iff_isInternal.mp hznl
            have hcS₀ : c ∈ S₀ := by
              by_cases hcP : c ∈ rPathSet hT r w
              · exact (mem_rPathBaseSet_iff hT).mpr (Or.inl hcP)
              · exact (mem_rPathBaseSet_iff hT).mpr
                  (Or.inr ((mem_offPathRoots_iff hT).mpr ⟨hcP, z, hzP, hc⟩))
            exact (isLeaf_induce_ancestorClosed_iff hT r S₀
              (root_mem_rPathBaseSet hT r w) (rPathBaseSet_ancestorClosed hT r w)).mp hzl c hc hcS₀
          · exact hzR
        have hz_half : numLeaves (hT.isTree_sectorGraph r z) (hT.sectorRoot r z) ≤ n / 2 := by
          have := hw_z z hzR
          omega
        exact ih (n / 2) (by omega) (by omega) (hT.isTree_sectorGraph r z) (hT.sectorRoot r z)
          hz_half

/-- **Theorem 2 (`thm: cater`, `main.tex:334-337`)**: For every integer `n ≥ 1`,
`ℒ_n ⊆ 𝒞_{⌊log₂ n⌋}`. -/
theorem inCaterpillarClass_of_inLeafClass.{u} {n : ℕ} (hn : 1 ≤ n)
    {V : Type u} [Finite V] {T : SimpleGraph V} {hT : T.IsTree} {r : V}
    (h : InLeafClass n hT r) : InCaterpillarClass (Nat.log 2 n) hT r :=
  inCaterpillarClass_log2_of_numLeaves_le n hn hT r (inLeafClass_iff.mp h).2

end MainCaterpillarTheorems

end Papers.arxiv_2201_04749
