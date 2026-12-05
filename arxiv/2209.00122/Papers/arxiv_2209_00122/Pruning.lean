module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Ferreira, Gerco van Heerdt, Alexandra
   Silva, "Tree-Based Adaptive Model Learning", arXiv:2209.00122,
   https://arxiv.org/abs/2209.00122, DOI: https://doi.org/10.1007/978-3-031-15629-8_10. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00122.TreeProperties

import Mathlib.Tactic.Basic

/-!
# Classification-Tree Minimization and Root-Preserving Pruning

This module proves the correctness properties of `removeLeaf`, `minimizeTree` (Subroutine 4,
`alg:minimizetree`, `main.tex:324-341, 371`), and the root-preserving incremental initializer
`pruneWithRoot` for Ferreira, van Heerdt, and Silva, *Tree-Based Adaptive Model Learning*
(`arXiv:2209.00122`).

## Main results

* `ClassificationTree.NodupLeaves.minimizeTree_isSeparating`: repaired `minimizeTree` establishes
  the separating invariant `IsSeparating L` (Section 3.1, `main.tex:371`).
* `ClassificationTree.NodupLeaves.minimizeTree_pairwise_not_nerode`: every pair of distinct leaves
  remaining after `minimizeTree` represents distinct Myhill–Nerode equivalence classes (Section 3,
  `main.tex:341`).
* `ClassificationTree.NodupLeaves.minimizeTree_isValidTree_of_surviving_leaves`: whenever a
  `Node []` tree retains at least one self-sifting leaf in each root child, `minimizeTree`
  preserves `RootIsNil` and yields a valid tree.
* `ClassificationTree.pruneWithRoot_isValidTree` and
  `ClassificationTree.NodupLeaves.pruneWithRoot_eq_minimizeTree`: root-preserving pruning
  unconditionally yields a valid classification tree and coincides with `minimizeTree` whenever
  both sides of the root survive.
-/

public section

namespace Papers.arxiv_2209_00122

universe u

namespace ClassificationTree

variable {α : Type u}

section RemoveLeafAndMinimize

/-- Every leaf label of `t.removeLeaf l` was already a leaf label of `t`. -/
theorem removeLeaf_leafLabels_subset [DecidableEq α] (t l : ClassificationTree α) :
    ∀ s ∈ (t.removeLeaf l).leafLabels, s ∈ t.leafLabels := by
  induction t with
  | leaf u => intro s hs; exact hs
  | node e lt rt ihl ihr =>
    intro s hs
    simp only [removeLeaf_node] at hs
    split_ifs at hs with h1 h2
    · exact List.mem_append_right _ hs
    · exact List.mem_append_left _ hs
    · simp only [leafLabels_node, List.mem_append] at hs ⊢
      rcases hs with hsl | hsr
      · exact Or.inl (ihl s hsl)
      · exact Or.inr (ihr s hsr)

/-- Every leaf in `(t.removeLeaf l).leaves` belongs to `t.leaves`. -/
theorem removeLeaf_leaves_subset [DecidableEq α] (t l : ClassificationTree α) :
    (t.removeLeaf l).leaves ⊆ t.leaves := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := (mem_leaves_iff_exists_leaf _ x).mp hx
  exact (leaf_mem_leaves_iff t s).mpr (removeLeaf_leafLabels_subset t l s hs)

/-- `removeLeaf` preserves `NodupLeaves`. -/
theorem NodupLeaves.removeLeaf_nodupLeaves [DecidableEq α] {t l : ClassificationTree α}
    (hnd : t.NodupLeaves) : (t.removeLeaf l).NodupLeaves := by
  induction t with
  | leaf s => exact hnd
  | node e lt rt ihl ihr =>
    simp only [removeLeaf_node]
    split_ifs with h1 h2
    · exact hnd.right
    · exact hnd.left
    · refine List.nodup_append.mpr ⟨ihl hnd.left, ihr hnd.right, ?_⟩
      intro a ha b hb hEq
      exact (List.nodup_append.mp hnd).2.2 a (removeLeaf_leafLabels_subset lt l a ha)
        b (removeLeaf_leafLabels_subset rt l b hb) hEq

/-- Removing a proper leaf `l` (`l ≠ t`) from a tree with distinct leaves removes `l` from
`leaves`. -/
theorem NodupLeaves.not_mem_leaves_removeLeaf [DecidableEq α] {t l : ClassificationTree α}
    (hnd : t.NodupLeaves) (hl : l ∈ t.leaves) (hne : l ≠ t) : l ∉ (t.removeLeaf l).leaves := by
  induction t with
  | leaf s =>
    simp only [removeLeaf_leaf, leaves_leaf, Finset.mem_singleton]
    exact hne
  | node e lt rt ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    obtain ⟨s, hs⟩ := exists_leaf_of_mem_leaves hl
    simp only [removeLeaf_node]
    split_ifs with h1 h2
    · subst h1
      have hself : lt ∈ lt.leaves := by rw [hs]; simp
      exact Finset.disjoint_left.mp hdisj hself
    · subst h2
      have hself : rt ∈ rt.leaves := by rw [hs]; simp
      exact Finset.disjoint_right.mp hdisj hself
    · simp only [leaves_node, Finset.mem_union] at hl ⊢
      push Not
      rcases hl with hll | hlr
      · exact ⟨ihl hnd.left hll (Ne.symm h1),
          fun hm => Finset.disjoint_left.mp hdisj hll (removeLeaf_leaves_subset rt l hm)⟩
      · exact ⟨fun hm => Finset.disjoint_right.mp hdisj hlr (removeLeaf_leaves_subset lt l hm),
          ihr hnd.right hlr (Ne.symm h2)⟩

/-- Removing another leaf `leaf s` preserves membership and self-sifting for any leaf `l' ≠ leaf s`
that already sifts back to itself. -/
theorem NodupLeaves.sift_self_preserved_by_removeLeaf [DecidableEq α]
    {t l' : ClassificationTree α} (hnd : t.NodupLeaves) (mq : List α → Bool) (s : List α)
    (hl' : l' ∈ t.leaves) (hne : l' ≠ leaf s) (hsift : t.sift mq l'.label = l') :
    l' ∈ (t.removeLeaf (leaf s)).leaves ∧ (t.removeLeaf (leaf s)).sift mq l'.label = l' := by
  induction t with
  | leaf u =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl'
    subst hl'
    exact ⟨by simp, rfl⟩
  | node e lt rt ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    simp only [leaves_node, Finset.mem_union] at hl'
    simp only [removeLeaf_node]
    rcases hl' with hll' | hlr'
    · have hnotR : l' ∉ rt.leaves := Finset.disjoint_left.mp hdisj hll'
      have hmqf : mq (l'.label ++ e) = false := by
        by_contra ht
        have htrue : mq (l'.label ++ e) = true := Bool.eq_true_of_not_eq_false ht
        simp only [sift_node, htrue, ↓reduceIte] at hsift
        exact hnotR (hsift ▸ rt.sift_mem_leaves mq l'.label)
      have hsift_l : lt.sift mq l'.label = l' := by
        simpa [sift_node, hmqf] using hsift
      split_ifs with h1 h2
      · subst h1
        simp only [leaves_leaf, Finset.mem_singleton] at hll'
        exact False.elim (hne hll')
      · exact ⟨hll', hsift_l⟩
      · obtain ⟨hm, hs⟩ := ihl hnd.left hll' hsift_l
        exact ⟨Finset.mem_union_left _ hm, by simp [sift_node, hmqf, hs]⟩
    · have hnotL : l' ∉ lt.leaves := Finset.disjoint_right.mp hdisj hlr'
      have hmqt : mq (l'.label ++ e) = true := by
        by_contra hf
        have hfalse : mq (l'.label ++ e) = false := Bool.eq_false_iff.mpr hf
        simp only [sift_node, hfalse, Bool.false_eq_true, ↓reduceIte] at hsift
        exact hnotL (hsift ▸ lt.sift_mem_leaves mq l'.label)
      have hsift_r : rt.sift mq l'.label = l' := by
        simpa [sift_node, hmqt] using hsift
      split_ifs with h1 h2
      · exact ⟨hlr', hsift_r⟩
      · subst h2
        simp only [leaves_leaf, Finset.mem_singleton] at hlr'
        exact False.elim (hne hlr')
      · obtain ⟨hm, hs⟩ := ihr hnd.right hlr' hsift_r
        exact ⟨Finset.mem_union_right _ hm, by simp [sift_node, hmqt, hs]⟩

private theorem minimizeTree_fold_inv [DecidableEq α] (mq : List α → Bool) :
    ∀ (todo done : List (ClassificationTree α)) (cur : ClassificationTree α),
      cur.NodupLeaves →
      (∀ l ∈ todo, ∃ s, l = leaf s) →
      (∀ l ∈ cur.leaves, l ∈ done ∨ l ∈ todo) →
      (∀ l ∈ cur.leaves, l ∈ done → cur.sift mq l.label = l) →
      let res := todo.foldl (fun t l => if t.sift mq l.label = l then t else t.removeLeaf l) cur
      res.NodupLeaves ∧
      (∀ l ∈ res.leaves, l ∈ cur.leaves) ∧
      (∀ l ∈ res.leaves, res.sift mq l.label = l) ∧
      (∀ l ∈ cur.leaves, cur.sift mq l.label = l → l ∈ res.leaves) := by
  intro todo
  induction todo with
  | nil =>
    intro done cur hnd _ hcov hdone
    refine ⟨hnd, fun _ h => h, ?_, fun _ h _ => h⟩
    intro l hl
    rcases hcov l hl with hd | ht
    · exact hdone l hl hd
    · exact False.elim (List.not_mem_nil ht)
  | cons a rest ih =>
    intro done cur hnd hleaves hcov hdone
    obtain ⟨sa, hsa⟩ := hleaves a (List.mem_cons_self ..)
    have hrest_leaves : ∀ l ∈ rest, ∃ s, l = leaf s :=
      fun l hl => hleaves l (List.mem_cons_of_mem _ hl)
    dsimp only [List.foldl_cons]
    by_cases hsift : cur.sift mq a.label = a
    · simp only [hsift, ↓reduceIte]
      have hcov' : ∀ l ∈ cur.leaves, l ∈ a :: done ∨ l ∈ rest := by
        intro l hl
        rcases hcov l hl with hd | ht
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.mp ht with rfl | hr
          · exact Or.inl (List.mem_cons_self ..)
          · exact Or.inr hr
      have hdone' : ∀ l ∈ cur.leaves, l ∈ a :: done → cur.sift mq l.label = l := by
        intro l hl hmem
        rcases List.mem_cons.mp hmem with rfl | hd
        · exact hsift
        · exact hdone l hl hd
      exact ih (a :: done) cur hnd hrest_leaves hcov' hdone'
    · simp only [hsift, ↓reduceIte]
      have hne_cur : a ≠ cur := by
        intro hEq
        subst hEq
        rw [hsa] at hsift
        exact hsift rfl
      let cur' := cur.removeLeaf a
      have hnd' : cur'.NodupLeaves := hnd.removeLeaf_nodupLeaves
      have hsub : cur'.leaves ⊆ cur.leaves := removeLeaf_leaves_subset cur a
      have ha_not : a ∉ cur'.leaves := by
        by_cases ha_in : a ∈ cur.leaves
        · exact hnd.not_mem_leaves_removeLeaf ha_in hne_cur
        · exact fun hm => ha_in (hsub hm)
      have hcov' : ∀ l ∈ cur'.leaves, l ∈ done ∨ l ∈ rest := by
        intro l hl
        rcases hcov l (hsub hl) with hd | ht
        · exact Or.inl hd
        · rcases List.mem_cons.mp ht with rfl | hr
          · exact False.elim (ha_not hl)
          · exact Or.inr hr
      have hdone' : ∀ l ∈ cur'.leaves, l ∈ done → cur'.sift mq l.label = l := by
        intro l hl hd
        have hl_ne : l ≠ leaf sa := by
          intro hEq
          rw [hEq, ← hsa] at hl
          exact ha_not hl
        have hpres := hnd.sift_self_preserved_by_removeLeaf mq sa (hsub hl) hl_ne
          (hdone l (hsub hl) hd)
        simpa [cur', hsa] using hpres.2
      obtain ⟨h1, h2, h3, h4⟩ := ih done cur' hnd' hrest_leaves hcov' hdone'
      refine ⟨h1, fun l hl => hsub (h2 l hl), h3, ?_⟩
      intro l hl hself
      have hl_ne : l ≠ a := fun hEq => hsift (hEq ▸ hself)
      have hl_ne_s : l ≠ leaf sa := hsa ▸ hl_ne
      have hpres := hnd.sift_self_preserved_by_removeLeaf mq sa hl hl_ne_s hself
      have hm' : l ∈ cur'.leaves := by simpa [cur', hsa] using hpres.1
      have hs' : cur'.sift mq l.label = l := by simpa [cur', hsa] using hpres.2
      exact h4 l hm' hs'

/-- Repaired `minimizeTree` establishes the separating invariant `IsSeparating L`
(Section 3, `main.tex:324-341, 371`). -/
theorem NodupLeaves.minimizeTree_isSeparating [DecidableEq α] {t : ClassificationTree α}
    {L : Language α} {mq : List α → Bool} (hnd : t.NodupLeaves)
    (hmq : ∀ w, mq w = true ↔ w ∈ L) :
    (t.minimizeTree mq).IsSeparating L := by
  have hleaves : ∀ l ∈ t.leafList, ∃ s, l = leaf s :=
    fun l hl => exists_leaf_of_mem_leaves ((mem_leaves_iff_mem_leafList t l).mpr hl)
  have hcov : ∀ l ∈ t.leaves, l ∈ ([] : List (ClassificationTree α)) ∨ l ∈ t.leafList :=
    fun l hl => Or.inr ((mem_leaves_iff_mem_leafList t l).mp hl)
  have hdone : ∀ l ∈ t.leaves, l ∈ ([] : List (ClassificationTree α)) → t.sift mq l.label = l :=
    fun _ _ h => False.elim (List.not_mem_nil h)
  obtain ⟨hnd', _, hall, _⟩ := minimizeTree_fold_inv mq t.leafList [] t hnd hleaves hcov hdone
  exact (hnd'.isSeparating_iff_forall_sift_self hmq).mpr hall

/-- Every pair of distinct leaves remaining after `minimizeTree` represents distinct Myhill–Nerode
equivalence classes (Section 3, `main.tex:341`). -/
theorem NodupLeaves.minimizeTree_pairwise_not_nerode {β : Type} [DecidableEq β]
    {t : ClassificationTree β} {L : Language β} {mq : List β → Bool}
    (hnd : t.NodupLeaves) (hmq : ∀ w, mq w = true ↔ w ∈ L) :
    ({ s : List β | s ∈ (t.minimizeTree mq).leafLabels }).Pairwise
      (fun x y => ¬ L.NerodeCongruence.r x y) :=
  (hnd.minimizeTree_isSeparating hmq).pairwise_not_nerode

/-- Any leaf that already sifts back to itself in `t` survives `minimizeTree`. -/
theorem NodupLeaves.mem_leaves_minimizeTree_of_sift_self [DecidableEq α]
    {t l : ClassificationTree α} (hnd : t.NodupLeaves) (mq : List α → Bool)
    (hl : l ∈ t.leaves) (hsift : t.sift mq l.label = l) :
    l ∈ (t.minimizeTree mq).leaves := by
  have hleaves : ∀ x ∈ t.leafList, ∃ s, x = leaf s :=
    fun x hx => exists_leaf_of_mem_leaves ((mem_leaves_iff_mem_leafList t x).mpr hx)
  have hcov : ∀ x ∈ t.leaves, x ∈ ([] : List (ClassificationTree α)) ∨ x ∈ t.leafList :=
    fun x hx => Or.inr ((mem_leaves_iff_mem_leafList t x).mp hx)
  have hdone : ∀ x ∈ t.leaves, x ∈ ([] : List (ClassificationTree α)) → t.sift mq x.label = x :=
    fun _ _ h => False.elim (List.not_mem_nil h)
  obtain ⟨_, _, _, hsurv⟩ := minimizeTree_fold_inv mq t.leafList [] t hnd hleaves hcov hdone
  exact hsurv l hl hsift

/-- If `t = node [] lt rt` has distinct leaves and at least one leaf on each side already sifts
to itself, then `minimizeTree` preserves the root classifier `[]` and produces a valid tree. -/
theorem NodupLeaves.minimizeTree_isValidTree_of_surviving_leaves [DecidableEq α]
    {lt rt : ClassificationTree α} {L : Language α} {mq : List α → Bool}
    (hnd : (node [] lt rt).NodupLeaves) (hmq : ∀ w, mq w = true ↔ w ∈ L)
    (hl : ∃ x ∈ lt.leaves, (node [] lt rt).sift mq x.label = x)
    (hr : ∃ y ∈ rt.leaves, (node [] lt rt).sift mq y.label = y) :
    ((node [] lt rt).minimizeTree mq).IsValidTree L := by
  refine ⟨hnd.minimizeTree_isSeparating hmq, ?_⟩
  obtain ⟨x, hxl, hxs⟩ := hl
  obtain ⟨y, hyr, hys⟩ := hr
  suffices hroot : ∀ (todo : List (ClassificationTree α)) (lcur rcur : ClassificationTree α),
      (node [] lcur rcur).NodupLeaves →
      (∀ u ∈ todo, ∃ s, u = leaf s) →
      x ∈ lcur.leaves → (node [] lcur rcur).sift mq x.label = x →
      y ∈ rcur.leaves → (node [] lcur rcur).sift mq y.label = y →
      (todo.foldl (fun t l => if t.sift mq l.label = l then t else t.removeLeaf l)
        (node [] lcur rcur)).RootIsNil by
    exact hroot (node [] lt rt).leafList lt rt hnd
      (fun u hu => exists_leaf_of_mem_leaves ((mem_leaves_iff_mem_leafList _ u).mpr hu))
      hxl hxs hyr hys
  intro todo
  induction todo with
  | nil =>
    intro lcur rcur _ _ _ _ _ _
    exact ⟨lcur, rcur, rfl⟩
  | cons a rest ih =>
    intro lcur rcur hndc hlv hxlc hxsc hyrc hysc
    obtain ⟨sa, hsa⟩ := hlv a (List.mem_cons_self ..)
    have hrest_lv : ∀ u ∈ rest, ∃ s, u = leaf s :=
      fun u hu => hlv u (List.mem_cons_of_mem _ hu)
    dsimp only [List.foldl_cons]
    by_cases hkeep : (node [] lcur rcur).sift mq a.label = a
    · simp only [hkeep, ↓reduceIte]
      exact ih lcur rcur hndc hrest_lv hxlc hxsc hyrc hysc
    · simp only [hkeep, ↓reduceIte]
      have hx_ne : x ≠ leaf sa := fun hEq => hkeep (hsa ▸ hEq ▸ hxsc)
      have hy_ne : y ≠ leaf sa := fun hEq => hkeep (hsa ▸ hEq ▸ hysc)
      have hl_ne : lcur ≠ a := by
        intro hEq
        rw [hEq, hsa, leaves_leaf, Finset.mem_singleton] at hxlc
        exact hx_ne hxlc
      have hr_ne : rcur ≠ a := by
        intro hEq
        rw [hEq, hsa, leaves_leaf, Finset.mem_singleton] at hyrc
        exact hy_ne hyrc
      have hrem_eq : (node [] lcur rcur).removeLeaf a =
          node [] (lcur.removeLeaf a) (rcur.removeLeaf a) := by
        simp [hl_ne, hr_ne]
      rw [hrem_eq]
      have hnd_next : (node [] (lcur.removeLeaf a) (rcur.removeLeaf a)).NodupLeaves := by
        rw [← hrem_eq]
        exact hndc.removeLeaf_nodupLeaves
      have hx_pres := hndc.sift_self_preserved_by_removeLeaf mq sa
        (Finset.mem_union_left _ hxlc) hx_ne hxsc
      have hy_pres := hndc.sift_self_preserved_by_removeLeaf mq sa
        (Finset.mem_union_right _ hyrc) hy_ne hysc
      rw [← hsa, hrem_eq] at hx_pres hy_pres
      have hxl_next : x ∈ (lcur.removeLeaf a).leaves := by
        rcases Finset.mem_union.mp hx_pres.1 with h | h
        · exact h
        · exfalso
          exact Finset.disjoint_left.mp hndc.disjoint_leaves hxlc
            (removeLeaf_leaves_subset rcur a h)
      have hyr_next : y ∈ (rcur.removeLeaf a).leaves := by
        rcases Finset.mem_union.mp hy_pres.1 with h | h
        · exfalso
          exact Finset.disjoint_right.mp hndc.disjoint_leaves hyrc
            (removeLeaf_leaves_subset lcur a h)
        · exact h
      exact ih (lcur.removeLeaf a) (rcur.removeLeaf a) hnd_next hrest_lv
        hxl_next hx_pres.2 hyr_next hy_pres.2

end RemoveLeafAndMinimize

section RootPreservingPruning

private theorem foldl_pruneSide_none [DecidableEq α] (mq : List α → Bool) (expectedRoot : Bool)
    (xs : List (ClassificationTree α)) :
    xs.foldl (pruneSideStep mq expectedRoot) none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem pruneSide_fold_leaves_subset [DecidableEq α] (mq : List α → Bool)
    (expectedRoot : Bool) :
    ∀ (xs : List (ClassificationTree α)) (cur : Option (ClassificationTree α))
      (res : ClassificationTree α) (base : Finset (ClassificationTree α)),
      (∀ t, cur = some t → t.leaves ⊆ base) →
      xs.foldl (pruneSideStep mq expectedRoot) cur = some res →
      res.leaves ⊆ base := by
  intro xs
  induction xs with
  | nil =>
    intro cur res base hsub hres
    exact hsub res hres
  | cons a rest ih =>
    intro cur res base hsub hres
    dsimp only [List.foldl_cons] at hres
    cases cur with
    | none =>
      simp only [pruneSideStep_none, foldl_pruneSide_none] at hres
      cases hres
    | some t =>
      simp only [pruneSideStep_some] at hres
      split_ifs at hres with h1 h2
      · exact ih (some t) res base hsub hres
      · rw [foldl_pruneSide_none] at hres
        cases hres
      · refine ih (some (t.removeLeaf a)) res base ?_ hres
        intro u hu
        cases hu
        exact (removeLeaf_leaves_subset t a).trans (hsub t rfl)

private theorem pruneSide_fold_inv [DecidableEq α] (mq : List α → Bool) (expectedRoot : Bool) :
    ∀ (todo done : List (ClassificationTree α)) (cur : Option (ClassificationTree α)),
      (∀ l ∈ todo, ∃ s, l = leaf s) →
      (∀ t, cur = some t →
        t.NodupLeaves ∧
        (∀ l ∈ t.leaves, l ∈ done ∨ l ∈ todo) ∧
        (∀ l ∈ t.leaves, l ∈ done → mq l.label = expectedRoot ∧ t.sift mq l.label = l)) →
      ∀ res, todo.foldl (pruneSideStep mq expectedRoot) cur = some res →
        res.NodupLeaves ∧
        (∀ l ∈ res.leaves, mq l.label = expectedRoot ∧ res.sift mq l.label = l) := by
  intro todo
  induction todo with
  | nil =>
    intro done cur _ hinv res hres
    obtain ⟨hnd, hcov, hdone⟩ := hinv res hres
    refine ⟨hnd, fun l hl => ?_⟩
    rcases hcov l hl with hd | ht
    · exact hdone l hl hd
    · exact False.elim (List.not_mem_nil ht)
  | cons a rest ih =>
    intro done cur hlv hinv res hres
    obtain ⟨sa, hsa⟩ := hlv a (List.mem_cons_self ..)
    have hrest_lv : ∀ l ∈ rest, ∃ s, l = leaf s :=
      fun l hl => hlv l (List.mem_cons_of_mem _ hl)
    dsimp only [List.foldl_cons] at hres
    cases cur with
    | none =>
      simp only [pruneSideStep_none, foldl_pruneSide_none] at hres
      cases hres
    | some t =>
      obtain ⟨hnd, hcov, hdone⟩ := hinv t rfl
      simp only [pruneSideStep_some] at hres
      by_cases hkeep : mq a.label = expectedRoot ∧ t.sift mq a.label = a
      · simp only [hkeep] at hres
        refine ih (a :: done) (some t) hrest_lv ?_ res hres
        intro t' ht'
        cases ht'
        refine ⟨hnd, ?_, ?_⟩
        · intro l hl
          rcases hcov l hl with hd | ht
          · exact Or.inl (List.mem_cons_of_mem _ hd)
          · rcases List.mem_cons.mp ht with rfl | hr
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr hr
        · intro l hl hmem
          rcases List.mem_cons.mp hmem with rfl | hd
          · exact hkeep
          · exact hdone l hl hd
      · simp only [hkeep, ↓reduceIte] at hres
        by_cases hEq : t = a
        · simp only [hEq, ↓reduceIte, foldl_pruneSide_none] at hres
          cases hres
        · simp only [hEq, ↓reduceIte] at hres
          let t' := t.removeLeaf a
          have hnd' : t'.NodupLeaves := hnd.removeLeaf_nodupLeaves
          have hsub : t'.leaves ⊆ t.leaves := removeLeaf_leaves_subset t a
          have ha_not : a ∉ t'.leaves := by
            by_cases ha_in : a ∈ t.leaves
            · exact hnd.not_mem_leaves_removeLeaf ha_in (Ne.symm hEq)
            · exact fun hm => ha_in (hsub hm)
          refine ih done (some t') hrest_lv ?_ res hres
          intro u hu
          cases hu
          refine ⟨hnd', ?_, ?_⟩
          · intro l hl
            rcases hcov l (hsub hl) with hd | ht
            · exact Or.inl hd
            · rcases List.mem_cons.mp ht with rfl | hr
              · exact False.elim (ha_not hl)
              · exact Or.inr hr
          · intro l hl hd
            obtain ⟨hmq_l, hsift_l⟩ := hdone l (hsub hl) hd
            have hl_ne : l ≠ leaf sa := by
              intro h
              rw [h, ← hsa] at hl
              exact ha_not hl
            have hpres := hnd.sift_self_preserved_by_removeLeaf mq sa (hsub hl) hl_ne hsift_l
            exact ⟨hmq_l, by simpa [t', hsa] using hpres.2⟩

/-- Whenever `pruneSide sub mq expectedRoot` returns `some sub'`, `sub'` is separating for `L` and
every leaf access sequence in `sub'` has membership value `expectedRoot`. -/
theorem NodupLeaves.pruneSide_spec [DecidableEq α] {sub sub' : ClassificationTree α}
    {L : Language α} {mq : List α → Bool} {expectedRoot : Bool}
    (hnd : sub.NodupLeaves) (hmq : ∀ w, mq w = true ↔ w ∈ L)
    (h : sub.pruneSide mq expectedRoot = some sub') :
    sub'.IsSeparating L ∧ ∀ s ∈ sub'.leafLabels, mq s = expectedRoot := by
  have hlv : ∀ l ∈ sub.leafList, ∃ s, l = leaf s :=
    fun l hl => exists_leaf_of_mem_leaves ((mem_leaves_iff_mem_leafList sub l).mpr hl)
  have hinv : ∀ t, some sub = some t →
      t.NodupLeaves ∧
      (∀ l ∈ t.leaves, l ∈ ([] : List (ClassificationTree α)) ∨ l ∈ sub.leafList) ∧
      (∀ l ∈ t.leaves, l ∈ ([] : List (ClassificationTree α)) →
        mq l.label = expectedRoot ∧ t.sift mq l.label = l) := by
    intro t ht
    cases ht
    exact ⟨hnd, fun l hl => Or.inr ((mem_leaves_iff_mem_leafList sub l).mp hl),
      fun _ _ hm => False.elim (List.not_mem_nil hm)⟩
  obtain ⟨hnd', hall⟩ :=
    pruneSide_fold_inv mq expectedRoot sub.leafList [] (some sub) hlv hinv sub' h
  refine ⟨(hnd'.isSeparating_iff_forall_sift_self hmq).mpr (fun l hl => (hall l hl).2), ?_⟩
  intro s hs
  exact (hall (leaf s) ((leaf_mem_leaves_iff sub' s).mpr hs)).1

/-- Root-preserving incremental pruning `pruneWithRoot` unconditionally produces a valid
classification tree (satisfying both `IsSeparating L` and `RootIsNil`) for any previous tree
`tree` and witnesses `wBot`, `wTop` separating `⊥` from `⊤`. -/
theorem pruneWithRoot_isValidTree [DecidableEq α] (tree : ClassificationTree α)
    {L : Language α} {mq : List α → Bool} (hmq : ∀ w, mq w = true ↔ w ∈ L)
    {wBot wTop : List α} (hBot : mq wBot = false) (hTop : mq wTop = true) :
    (tree.pruneWithRoot mq wBot wTop).IsValidTree L := by
  have hbase : (node [] (leaf wBot) (leaf wTop)).IsValidTree L := by
    refine ⟨?_, ⟨leaf wBot, leaf wTop, rfl⟩⟩
    simp only [isSeparating_node_iff, leafLabels_leaf, List.mem_singleton, forall_eq,
      List.append_nil, isSeparating_leaf, and_true]
    exact ⟨fun hm => by simp [(hmq _).mpr hm] at hBot, (hmq _).mp hTop⟩
  cases tree with
  | leaf _ => exact hbase
  | node e lt rt =>
    cases e with
    | cons _ _ => exact hbase
    | nil =>
      simp only [pruneWithRoot_node_nil]
      by_cases hnd : (node [] lt rt).leafLabels.Nodup
      · simp only [hnd, ↓reduceIte]
        have hndN : (node [] lt rt).NodupLeaves := hnd
        refine ⟨?_, ⟨_, _, rfl⟩⟩
        simp only [isSeparating_node_iff, List.append_nil]
        have hleft :
            (∀ s ∈ ((pruneSide lt mq false).getD (leaf wBot)).leafLabels, s ∉ L) ∧
            ((pruneSide lt mq false).getD (leaf wBot)).IsSeparating L := by
          cases hpl : pruneSide lt mq false with
          | none =>
            simp only [Option.getD_none, leafLabels_leaf, List.mem_singleton, forall_eq,
              isSeparating_leaf, and_true]
            exact fun hm => by simp [(hmq _).mpr hm] at hBot
          | some l' =>
            obtain ⟨hsep, hall⟩ := hndN.left.pruneSide_spec hmq hpl
            refine ⟨fun s hs hm => ?_, hsep⟩
            have hf := hall s hs
            simp [(hmq s).mpr hm] at hf
        have hright :
            (∀ s ∈ ((pruneSide rt mq true).getD (leaf wTop)).leafLabels, s ∈ L) ∧
            ((pruneSide rt mq true).getD (leaf wTop)).IsSeparating L := by
          cases hpr : pruneSide rt mq true with
          | none =>
            simp only [Option.getD_none, leafLabels_leaf, List.mem_singleton, forall_eq,
              isSeparating_leaf, and_true]
            exact (hmq _).mp hTop
          | some r' =>
            obtain ⟨hsep, hall⟩ := hndN.right.pruneSide_spec hmq hpr
            exact ⟨fun s hs => (hmq s).mp (hall s hs), hsep⟩
        exact ⟨hleft.1, hright.1, hleft.2, hright.2⟩
      · simp only [hnd, ↓reduceIte]
        exact hbase

private theorem foldl_minimize_left_side [DecidableEq α] (mq : List α → Bool) :
    ∀ (todo : List (ClassificationTree α)) (lcur rcur l' : ClassificationTree α),
      (∀ x ∈ todo, (∃ s, x = leaf s) ∧ x ∉ rcur.leaves) →
      todo.foldl (pruneSideStep mq false) (some lcur) = some l' →
      todo.foldl (fun t l => if t.sift mq l.label = l then t else t.removeLeaf l)
        (node [] lcur rcur) = node [] l' rcur := by
  intro todo
  induction todo with
  | nil =>
    intro lcur rcur l' _ h
    cases h
    rfl
  | cons a rest ih =>
    intro lcur rcur l' hcond hfold
    dsimp only [List.foldl_cons] at hfold ⊢
    simp only [pruneSideStep_some] at hfold
    obtain ⟨⟨sa, hsa⟩, ha_not_r⟩ := hcond a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, (∃ s, x = leaf s) ∧ x ∉ rcur.leaves :=
      fun x hx => hcond x (List.mem_cons_of_mem _ hx)
    have hsift_iff :
        (node [] lcur rcur).sift mq a.label = a ↔
          mq a.label = false ∧ lcur.sift mq a.label = a := by
      simp only [sift_node, List.append_nil]
      cases hmq : mq a.label with
      | false => simp
      | true =>
        simp only [↓reduceIte, Bool.true_eq_false, false_and, iff_false]
        intro hEq
        exact ha_not_r (hEq ▸ rcur.sift_mem_leaves mq a.label)
    by_cases hkeep : mq a.label = false ∧ lcur.sift mq a.label = a
    · simp only [hkeep] at hfold
      have hk : (node [] lcur rcur).sift mq a.label = a := hsift_iff.mpr hkeep
      simp only [hk, ↓reduceIte]
      exact ih lcur rcur l' hrest hfold
    · simp only [hkeep, ↓reduceIte] at hfold
      have hnk : (node [] lcur rcur).sift mq a.label ≠ a := fun h => hkeep (hsift_iff.mp h)
      simp only [hnk, ↓reduceIte]
      have hne_l : lcur ≠ a := by
        intro hEq
        simp only [hEq, ↓reduceIte, foldl_pruneSide_none] at hfold
        cases hfold
      simp only [hne_l, ↓reduceIte] at hfold
      have hne_r : rcur ≠ a := fun hEq =>
        ha_not_r (by rw [hEq, hsa]; simp)
      have hrem_r : rcur.removeLeaf a = rcur := by
        rw [hsa]
        exact removeLeaf_leaf_of_not_mem_leaves (hsa ▸ ha_not_r)
      have hrem_eq : (node [] lcur rcur).removeLeaf a = node [] (lcur.removeLeaf a) rcur := by
        simp [hne_l, hne_r, hrem_r]
      rw [hrem_eq]
      exact ih (lcur.removeLeaf a) rcur l' hrest hfold

private theorem foldl_minimize_right_side [DecidableEq α] (mq : List α → Bool) :
    ∀ (todo : List (ClassificationTree α)) (lcur rcur r' : ClassificationTree α),
      (∀ x ∈ todo, (∃ s, x = leaf s) ∧ x ∉ lcur.leaves) →
      todo.foldl (pruneSideStep mq true) (some rcur) = some r' →
      todo.foldl (fun t l => if t.sift mq l.label = l then t else t.removeLeaf l)
        (node [] lcur rcur) = node [] lcur r' := by
  intro todo
  induction todo with
  | nil =>
    intro lcur rcur r' _ h
    cases h
    rfl
  | cons a rest ih =>
    intro lcur rcur r' hcond hfold
    dsimp only [List.foldl_cons] at hfold ⊢
    simp only [pruneSideStep_some] at hfold
    obtain ⟨⟨sa, hsa⟩, ha_not_l⟩ := hcond a (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, (∃ s, x = leaf s) ∧ x ∉ lcur.leaves :=
      fun x hx => hcond x (List.mem_cons_of_mem _ hx)
    have hsift_iff :
        (node [] lcur rcur).sift mq a.label = a ↔
          mq a.label = true ∧ rcur.sift mq a.label = a := by
      simp only [sift_node, List.append_nil]
      cases hmq : mq a.label with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, false_and, iff_false]
        intro hEq
        exact ha_not_l (hEq ▸ lcur.sift_mem_leaves mq a.label)
    by_cases hkeep : mq a.label = true ∧ rcur.sift mq a.label = a
    · simp only [hkeep] at hfold
      have hk : (node [] lcur rcur).sift mq a.label = a := hsift_iff.mpr hkeep
      simp only [hk, ↓reduceIte]
      exact ih lcur rcur r' hrest hfold
    · simp only [hkeep, ↓reduceIte] at hfold
      have hnk : (node [] lcur rcur).sift mq a.label ≠ a := fun h => hkeep (hsift_iff.mp h)
      simp only [hnk, ↓reduceIte]
      have hne_r : rcur ≠ a := by
        intro hEq
        simp only [hEq, ↓reduceIte, foldl_pruneSide_none] at hfold
        cases hfold
      simp only [hne_r, ↓reduceIte] at hfold
      have hne_l : lcur ≠ a := fun hEq =>
        ha_not_l (by rw [hEq, hsa]; simp)
      have hrem_l : lcur.removeLeaf a = lcur := by
        rw [hsa]
        exact removeLeaf_leaf_of_not_mem_leaves (hsa ▸ ha_not_l)
      have hrem_eq : (node [] lcur rcur).removeLeaf a = node [] lcur (rcur.removeLeaf a) := by
        simp [hne_l, hne_r, hrem_l]
      rw [hrem_eq]
      exact ih lcur (rcur.removeLeaf a) r' hrest hfold

/-- Whenever both sides of a `Node []` root survive `pruneSide`, `pruneWithRoot` produces the exact
same tree as `minimizeTree`. -/
theorem NodupLeaves.pruneWithRoot_eq_minimizeTree [DecidableEq α]
    {lt rt l' r' : ClassificationTree α} (mq : List α → Bool) (wBot wTop : List α)
    (hnd : (node [] lt rt).NodupLeaves)
    (hl : lt.pruneSide mq false = some l') (hr : rt.pruneSide mq true = some r') :
    (node [] lt rt).pruneWithRoot mq wBot wTop = (node [] lt rt).minimizeTree mq := by
  have hdisj := hnd.disjoint_leaves
  have hcondL : ∀ x ∈ lt.leafList, (∃ s, x = leaf s) ∧ x ∉ rt.leaves := by
    intro x hx
    have hxm : x ∈ lt.leaves := (mem_leaves_iff_mem_leafList lt x).mpr hx
    exact ⟨exists_leaf_of_mem_leaves hxm, Finset.disjoint_left.mp hdisj hxm⟩
  have hstep1 := foldl_minimize_left_side mq lt.leafList lt rt l' hcondL hl
  have hl'_sub : l'.leaves ⊆ lt.leaves :=
    pruneSide_fold_leaves_subset mq false lt.leafList (some lt) l' lt.leaves
      (fun t ht => by cases ht; exact Finset.Subset.refl _) hl
  have hcondR : ∀ x ∈ rt.leafList, (∃ s, x = leaf s) ∧ x ∉ l'.leaves := by
    intro x hx
    have hxm : x ∈ rt.leaves := (mem_leaves_iff_mem_leafList rt x).mpr hx
    exact ⟨exists_leaf_of_mem_leaves hxm, fun h => Finset.disjoint_left.mp hdisj (hl'_sub h) hxm⟩
  have hstep2 := foldl_minimize_right_side mq rt.leafList l' rt r' hcondR hr
  simp only [pruneWithRoot_node_nil, show (node [] lt rt).leafLabels.Nodup from hnd, ↓reduceIte,
    hl, hr, Option.getD_some, minimizeTree_eq_foldl, leafList_node, List.foldl_append,
    hstep1, hstep2]

end RootPreservingPruning

end ClassificationTree

end Papers.arxiv_2209_00122

end
