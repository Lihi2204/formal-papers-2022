module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joachim Gudmundsson, Zijin Huang, Sampson
   Wong, "Approximating the lambda-low-density value", arXiv:2211.07039,
   https://arxiv.org/abs/2211.07039. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2211_07039.DynamicTreeInsert
import Mathlib.Tactic.Linarith

/-!
# Dynamic Compressed Quadtree Deletion and Har-Peled Theorem 2.22 (`arXiv:2211.07039`, Appendix B)

Completes Har-Peled Theorem 2.22 (`cthm:quadtree_operations`, `main.tex:750-753`) by formalizing
`O(log n)` square deletion with degree-1 routing-node contraction on `DynQuadtree`, and packaging
point-location, insertion, and deletion into `harPeled_thm_2_22`.

## Main definitions

- `Papers.arxiv_2211_07039.DynQuadtree.deleteSquare`: `O(log n)` deletion of a canonical square
  from a dynamic compressed quadtree, preserving `DynQuadtree.Valid` and `|V| ≤ 2 |stored| + 1`.

## Main results

- `Papers.arxiv_2211_07039.DynQuadtree.deleteSquare_spec`: correctness and `O(log n)` time bound
  for `DynQuadtree.deleteSquare`.
- `Papers.arxiv_2211_07039.harPeled_thm_2_22`: Theorem `cthm:quadtree_operations` (Har-Peled
  Theorem 2.22, `main.tex:750-753`).
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.DataStructure

/-- Contracts a single non-root node `u ∈ qt.tree` with at most `1` child out of `qt` (`O(log n)`
time). -/
private def contractSingleNode (qt : DynQuadtree) (u : CanonicalSquare) :
    TimeM ℕ DynQuadtree := do
  let tree' ← avlEraseTime u qt.tree
  match qt.parent u with
  | none => return qt
  | some p =>
    let uCh := qt.children u
    let pCh' := (qt.children p).erase u ++ uCh
    TimeM.tick ((qt.children p).length + uCh.length + 1)
    return {
      tree := tree'
      stored := qt.stored
      parent := fun x ↦ if x = u then none else if x ∈ uCh then some p else qt.parent x
      children := Function.update (Function.update qt.children p pCh') u []
    }

/-- Structural preservation of `contractSingleNode` on any non-root node `u ∈ qt.tree` with
`(qt.children u).length ≤ 1`. -/
private lemma contractSingleNode_spec {qt : DynQuadtree} (hqt : qt.Valid) {u : CanonicalSquare}
    (huV : u ∈ qt.tree.elements) (hu0 : u ≠ CanonicalSquare.root)
    (hu_ch : (qt.children u).length ≤ 1) :
    let qt' := ⟪contractSingleNode qt u⟫
    ∃ p ∈ qt.tree.elements, qt.parent u = some p ∧
      qt'.tree.Valid ∧
      qt'.tree.elements = qt.tree.elements.erase u ∧
      qt'.stored = qt.stored ∧
      CanonicalSquare.root ∈ qt'.tree.elements ∧
      qt'.stored.erase u ⊆ qt'.tree.elements ∧
      (∀ a ∈ qt'.tree.elements, ∀ b ∈ qt'.tree.elements, a.lca b ∈ qt'.tree.elements) ∧
      qt'.parent CanonicalSquare.root = none ∧
      (∀ v, v ∉ qt'.tree.elements → qt'.parent v = none) ∧
      (∀ v ∈ qt'.tree.elements, v ≠ CanonicalSquare.root →
        ∃ par ∈ qt'.tree.elements, qt'.parent v = some par ∧ par < v ∧ par.toPath <+: v.toPath ∧
          ∀ w ∈ qt'.tree.elements, w ≠ v → w.toPath <+: v.toPath → w.toPath <+: par.toPath) ∧
      (∀ x, (qt'.children x).Nodup) ∧
      (∀ x ∈ qt'.tree.elements, ∀ c,
        c ∈ qt'.children x ↔ c ∈ qt'.tree.elements ∧ qt'.parent c = some x) ∧
      (∀ x, x ∉ qt'.tree.elements → qt'.children x = []) ∧
      (∀ x, (qt'.children x).length ≤ 4) ∧
      (∀ v ∈ qt'.tree.elements, v ≠ p → (qt'.children v).length = (qt.children v).length) ∧
      (qt'.children p).length = (qt.children p).length - 1 + (qt.children u).length ∧
      (contractSingleNode qt u).time ≤ 2 * Nat.log 2 (qt.tree.elements.card + 1) + 7 := by
  dsimp only
  obtain ⟨p, hpV, hpu, hp_lt_u, hp_pre_u, hp_max⟩ := hqt.parent_spec u huV hu0
  have hup_ne : u ≠ p := hp_lt_u.ne'
  have htree_val : (AVLTree.erase u qt.tree).Valid := AVLTree.valid_erase hqt.avlValid u
  have htree_el : (AVLTree.erase u qt.tree).elements = qt.tree.elements.erase u :=
    AVLTree.elements_erase hqt.avlValid.ordered u
  let uCh := qt.children u
  let pCh' := (qt.children p).erase u ++ uCh
  have hret : ⟪contractSingleNode qt u⟫ = {
      tree := AVLTree.erase u qt.tree
      stored := qt.stored
      parent := fun x ↦ if x = u then none else if x ∈ uCh then some p else qt.parent x
      children := Function.update (Function.update qt.children p pCh') u [] } := by
    simp [contractSingleNode, hpu, uCh, pCh']
  have hu_in_pch : u ∈ qt.children p := (hqt.children_iff p hpV u).mpr ⟨huV, hpu⟩
  have hu_not_uch : u ∉ uCh := by
    intro h
    have hpar := ((hqt.children_iff u huV u).mp h).2
    rw [hpu] at hpar; injection hpar with heq; exact hup_ne heq.symm
  have hroot_not_uch : CanonicalSquare.root ∉ uCh := by
    intro h
    have hpar := ((hqt.children_iff u huV _).mp h).2
    rw [hqt.parent_root] at hpar; cases hpar
  have hdisj : ∀ c, c ∈ (qt.children p).erase u → c ∉ uCh := by
    intro c hc1 hc2
    have h1 := ((hqt.children_iff p hpV c).mp (List.mem_of_mem_erase hc1)).2
    have h2 := ((hqt.children_iff u huV c).mp hc2).2
    rw [h1] at h2; injection h2 with heq; exact hup_ne heq.symm
  have hlca_er : ∀ a ∈ qt.tree.elements.erase u, ∀ b ∈ qt.tree.elements.erase u,
      a.lca b ∈ qt.tree.elements.erase u := by
    intro a ha b hb
    rw [Finset.mem_erase] at ha hb ⊢
    refine ⟨?_, hqt.lca_closed a ha.2 b hb.2⟩
    intro heq
    have hua : u.toPath <+: a.toPath := heq ▸ CanonicalSquare.lca_isPrefix_left a b
    have hub : u.toPath <+: b.toPath := heq ▸ CanonicalSquare.lca_isPrefix_right a b
    obtain ⟨ca, hcaV, huca, hcaa, huca_ne, hca_par⟩ :=
      hqt.exists_shallowest_strict_desc ha.2 hua ha.1.symm
    obtain ⟨cb, hcbV, hucb, hcbb, hucb_ne, hcb_par⟩ :=
      hqt.exists_shallowest_strict_desc hb.2 hub hb.1.symm
    have hca_ch : ca ∈ uCh := by
      have hca0 : ca ≠ CanonicalSquare.root := by
        rintro rfl
        have hlen := huca.length_le
        simp only [CanonicalSquare.toPath_root, List.length_nil,
          CanonicalSquare.toPath_length] at hlen
        exact huca_ne (CanonicalSquare.toPath_injective
          (List.IsPrefix.eq_of_length huca (by simp [CanonicalSquare.toPath_length]; omega)))
      obtain ⟨pa, hpaV, hpa_eq, _, _, hpa_max⟩ := hqt.parent_spec ca hcaV hca0
      have h1 := hca_par pa hpaV hpa_eq
      have h2 := hpa_max u huV huca_ne huca
      have heq_pa : pa = u := CanonicalSquare.toPath_injective
        (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
      exact (hqt.children_iff u huV ca).mpr ⟨hcaV, heq_pa ▸ hpa_eq⟩
    have hcb_ch : cb ∈ uCh := by
      have hcb0 : cb ≠ CanonicalSquare.root := by
        rintro rfl
        have hlen := hucb.length_le
        simp only [CanonicalSquare.toPath_root, List.length_nil,
          CanonicalSquare.toPath_length] at hlen
        exact hucb_ne (CanonicalSquare.toPath_injective
          (List.IsPrefix.eq_of_length hucb (by simp [CanonicalSquare.toPath_length]; omega)))
      obtain ⟨pb, hpbV, hpb_eq, _, _, hpb_max⟩ := hqt.parent_spec cb hcbV hcb0
      have h1 := hcb_par pb hpbV hpb_eq
      have h2 := hpb_max u huV hucb_ne hucb
      have heq_pb : pb = u := CanonicalSquare.toPath_injective
        (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
      exact (hqt.children_iff u huV cb).mpr ⟨hcbV, heq_pb ▸ hpb_eq⟩
    have hcab : ca = cb := by
      cases huch : uCh with
      | nil => rw [huch] at hca_ch; cases hca_ch
      | cons x xs =>
        cases xs with
        | nil =>
          rw [huch, List.mem_singleton] at hca_ch hcb_ch
          exact hca_ch.trans hcb_ch.symm
        | cons y ys =>
          have : uCh.length ≤ 1 := hu_ch
          rw [huch] at this; simp at this
    subst hcab
    have hca_u : ca.toPath <+: u.toPath := heq ▸ CanonicalSquare.isPrefix_lca_iff.mpr ⟨hcaa, hcbb⟩
    exact huca_ne (CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length huca (le_antisymm huca.length_le hca_u.length_le)))
  have hpar_spec : ∀ v ∈ qt.tree.elements.erase u, v ≠ CanonicalSquare.root →
      ∃ par ∈ qt.tree.elements.erase u,
        (if v = u then none else if v ∈ uCh then some p else qt.parent v) = some par ∧
        par < v ∧ par.toPath <+: v.toPath ∧
        ∀ w ∈ qt.tree.elements.erase u, w ≠ v → w.toPath <+: v.toPath →
          w.toPath <+: par.toPath := by
    intro v hv hv0
    rw [Finset.mem_erase] at hv
    obtain ⟨hvu, hvV⟩ := hv
    by_cases hvc : v ∈ uCh
    · obtain ⟨u', _, hu'eq, hv_lt, hv_pre, hv_max⟩ := hqt.parent_spec v hvV hv0
      have hvu_par := ((hqt.children_iff u huV v).mp hvc).2
      rw [hvu_par] at hu'eq; injection hu'eq with heq; subst heq
      refine ⟨p, Finset.mem_erase.mpr ⟨hup_ne.symm, hpV⟩, by simp [hvu, hvc],
        lt_trans hp_lt_u hv_lt, hp_pre_u.trans hv_pre, ?_⟩
      intro w hw hne hwv
      rw [Finset.mem_erase] at hw
      exact hp_max w hw.2 hw.1 (hv_max w hw.2 hne hwv)
    · obtain ⟨par, hparV, hpar_eq, hpar_lt, hpar_pre, hpar_max⟩ := hqt.parent_spec v hvV hv0
      have hpar_ne_u : par ≠ u := by
        intro heq; subst par
        exact hvc ((hqt.children_iff u huV v).mpr ⟨hvV, hpar_eq⟩)
      refine ⟨par, Finset.mem_erase.mpr ⟨hpar_ne_u, hparV⟩, by simp [hvu, hvc, hpar_eq],
        hpar_lt, hpar_pre, fun w hw ↦ hpar_max w (Finset.mem_erase.mp hw).2⟩
  have hch_nd : ∀ x, (Function.update (Function.update qt.children p pCh') u [] x).Nodup := by
    intro x
    by_cases hxu : x = u
    · subst x; rw [Function.update_self]; exact List.nodup_nil
    · rw [Function.update_of_ne hxu]
      by_cases hxp : x = p
      · subst x; rw [Function.update_self]
        exact List.nodup_append.mpr
          ⟨(hqt.children_nodup p).erase _, hqt.children_nodup u, fun a ha b hb hab ↦
            hdisj a ha (hab ▸ hb)⟩
      · rw [Function.update_of_ne hxp]; exact hqt.children_nodup x
  have hch_iff : ∀ x ∈ qt.tree.elements.erase u, ∀ c,
      c ∈ Function.update (Function.update qt.children p pCh') u [] x ↔
        c ∈ qt.tree.elements.erase u ∧
        (if c = u then none else if c ∈ uCh then some p else qt.parent c) = some x := by
    intro x hx c
    rw [Finset.mem_erase] at hx
    obtain ⟨hxu, hxV⟩ := hx
    rw [Function.update_of_ne hxu]
    by_cases hxp : x = p
    · subst x
      rw [Function.update_self, List.mem_append]
      constructor
      · rintro (hc1 | hc2)
        · have hne : c ≠ u := by
            rintro rfl
            exact (hqt.children_nodup p).not_mem_erase hc1
          have hc := (hqt.children_iff p hpV c).mp (List.mem_of_mem_erase hc1)
          exact ⟨Finset.mem_erase.mpr ⟨hne, hc.1⟩, by simp [hne, hdisj c hc1, hc.2]⟩
        · have hc := (hqt.children_iff u huV c).mp hc2
          have hne : c ≠ u := fun h ↦ hu_not_uch (h ▸ hc2)
          exact ⟨Finset.mem_erase.mpr ⟨hne, hc.1⟩, by simp [hne, hc2]⟩
      · rintro ⟨hcE, hpar⟩
        rw [Finset.mem_erase] at hcE
        by_cases hc2 : c ∈ uCh
        · exact Or.inr hc2
        · simp only [hcE.1, ↓reduceIte, hc2] at hpar
          exact Or.inl ((List.mem_erase_of_ne hcE.1).mpr
            ((hqt.children_iff p hpV c).mpr ⟨hcE.2, hpar⟩))
    · rw [Function.update_of_ne hxp, hqt.children_iff x hxV c]
      constructor
      · rintro ⟨hcV, hpar⟩
        have hcu : c ≠ u := by
          rintro rfl; rw [hpu] at hpar; injection hpar with heq; exact hxp heq.symm
        have hnc : c ∉ uCh := fun hc ↦ by
          have := ((hqt.children_iff u huV c).mp hc).2
          rw [hpar] at this; injection this with heq; exact hxu heq
        exact ⟨Finset.mem_erase.mpr ⟨hcu, hcV⟩, by simp [hcu, hnc, hpar]⟩
      · rintro ⟨hcE, hpar⟩
        rw [Finset.mem_erase] at hcE
        by_cases hc2 : c ∈ uCh
        · simp only [hcE.1, ↓reduceIte, hc2, Option.some.injEq] at hpar
          exact (hxp hpar.symm).elim
        · simp only [hcE.1, ↓reduceIte, hc2] at hpar
          exact ⟨hcE.2, hpar⟩
  have hch_notMem : ∀ x, x ∉ qt.tree.elements.erase u →
      Function.update (Function.update qt.children p pCh') u [] x = [] := by
    intro x hx
    by_cases hxu : x = u
    · subst hxu; rw [Function.update_self]
    · rw [Function.update_of_ne hxu]
      have hxV : x ∉ qt.tree.elements := fun h ↦ hx (Finset.mem_erase.mpr ⟨hxu, h⟩)
      have hxp : x ≠ p := fun h ↦ hxV (h ▸ hpV)
      rw [Function.update_of_ne hxp]; exact hqt.children_notMem x hxV
  have hpCh'_len : pCh'.length = (qt.children p).length - 1 + uCh.length := by
    simp only [pCh', List.length_append, List.length_erase_of_mem hu_in_pch]
  have hch_le : ∀ x, (Function.update (Function.update qt.children p pCh') u [] x).length ≤ 4 := by
    intro x
    by_cases hxu : x = u
    · subst x; rw [Function.update_self]; simp
    · rw [Function.update_of_ne hxu]
      by_cases hxp : x = p
      · subst x; rw [Function.update_self, hpCh'_len]
        have := hqt.children_length_le p
        have hpos : 1 ≤ (qt.children p).length := List.length_pos_of_mem hu_in_pch
        dsimp only [uCh]
        omega
      · rw [Function.update_of_ne hxp]; exact hqt.children_length_le x
  rw [hret]
  refine ⟨p, hpV, hpu, htree_val, htree_el, rfl,
    by rw [htree_el]; exact Finset.mem_erase.mpr ⟨hu0.symm, hqt.root_mem⟩,
    by rw [htree_el]; exact Finset.erase_subset_erase u hqt.stored_sub,
    by rw [htree_el]; exact hlca_er,
    by simp [hu0.symm, hroot_not_uch, hqt.parent_root], ?_, ?_, hch_nd, ?_, ?_, hch_le, ?_, ?_, ?_⟩
  · intro v hv
    rw [htree_el] at hv
    by_cases hvu : v = u
    · simp [hvu]
    · have hvV : v ∉ qt.tree.elements := fun h ↦ hv (Finset.mem_erase.mpr ⟨hvu, h⟩)
      have hnc : v ∉ uCh := fun hc ↦ hvV ((hqt.children_iff u huV v).mp hc).1
      simp [hvu, hnc, hqt.parent_notMem v hvV]
  · intro v hv hv0; rw [htree_el] at hv ⊢; exact hpar_spec v hv hv0
  · intro x hx c; rw [htree_el] at hx ⊢; exact hch_iff x hx c
  · intro x hx; rw [htree_el] at hx; exact hch_notMem x hx
  · intro v hv hvp
    rw [htree_el, Finset.mem_erase] at hv
    dsimp only
    rw [Function.update_of_ne hv.1, Function.update_of_ne hvp]
  · dsimp only
    rw [Function.update_of_ne hup_ne.symm, Function.update_self]; exact hpCh'_len
  · simp only [contractSingleNode, avlEraseTime_time, time_bind, time_tick, time_pure, hpu]
    have hev := AVLTree.eraseVisits_le_cachedHeight hqt.avlValid.heightConsistent u
    have hh := hqt.avlValid.cachedHeight_le_two_mul_log
    have h4p := hqt.children_length_le p
    omega

/-- Deletes canonical square `q` from `qt.stored` in `O(log n)` time, contracting `q` (and at most
one newly degree-1 unstored parent) to preserve `DynQuadtree.Valid` (`main.tex:750-753`). -/
def DynQuadtree.deleteSquare (qt : DynQuadtree) (q : CanonicalSquare) :
    TimeM ℕ DynQuadtree := do
  let present ← avlContainsTime q qt.tree
  if !present || decide (q = CanonicalSquare.root) then
    return { qt with stored := qt.stored.erase q }
  else
    let qt0 := { qt with stored := qt.stored.erase q }
    if 2 ≤ (qt0.children q).length then
      return qt0
    else
      match qt0.parent q with
      | none => return qt0
      | some p =>
        let qt1 ← contractSingleNode qt0 q
        if decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
            2 ≤ (qt1.children p).length then
          return qt1
        else
          contractSingleNode qt1 p

private lemma contractSingleNode_with_stored (qt : DynQuadtree) (S : Finset CanonicalSquare)
    (u : CanonicalSquare) :
    ⟪contractSingleNode { qt with stored := S } u⟫ =
      { ⟪contractSingleNode qt u⟫ with stored := S } ∧
    (contractSingleNode { qt with stored := S } u).time = (contractSingleNode qt u).time := by
  simp only [contractSingleNode, avlEraseTime_ret, avlEraseTime_time, ret_bind, time_bind]
  cases qt.parent u <;> simp

/-- Correctness and `O(log n)` time bound of `DynQuadtree.deleteSquare` (`main.tex:750-753`). -/
theorem DynQuadtree.deleteSquare_spec {qt : DynQuadtree} (hqt : qt.Valid) (q : CanonicalSquare) :
    let qt' := ⟪qt.deleteSquare q⟫
    qt'.Valid ∧
      qt'.stored = qt.stored.erase q ∧
      qt'.tree.elements ⊆ qt.tree.elements ∧
      (qt.deleteSquare q).time ≤ 6 * Nat.log 2 (qt.tree.elements.card + 1) + 16 := by
  dsimp only
  have hcont_t := AVLTree.searchVisits_le_cachedHeight hqt.avlValid.heightConsistent q
  have hh := hqt.avlValid.cachedHeight_le_two_mul_log
  by_cases hskip : q ∉ qt.tree.elements ∨ q = CanonicalSquare.root
  · have hcond : (!AVLTree.contains q qt.tree || decide (q = CanonicalSquare.root)) = true := by
      rcases hskip with hnot | rfl
      · have hcb : AVLTree.contains q qt.tree = false :=
          Bool.eq_false_iff.mpr fun h ↦
            hnot ((AVLTree.contains_eq_true hqt.avlValid.ordered q).mp h)
        simp [hcb]
      · simp
    have hret : ⟪qt.deleteSquare q⟫ = { qt with stored := qt.stored.erase q } := by
      simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, ret_bind, ret_pure, hcond,
        ↓reduceIte]
    rw [hret]
    refine ⟨?_, rfl, Finset.Subset.refl _, ?_⟩
    · refine ⟨hqt.avlValid, hqt.root_mem, (Finset.erase_subset q _).trans hqt.stored_sub,
        hqt.lca_closed, hqt.parent_root, hqt.parent_notMem, hqt.parent_spec,
        hqt.children_nodup, hqt.children_iff, hqt.children_notMem, hqt.children_length_le, ?_⟩
      intro v hvV hv0 hvns
      have hv_ns_old : v ∉ qt.stored := by
        intro hmem
        rcases hskip with hnot | rfl
        · have hvq : v ≠ q := fun h ↦ hnot (h ▸ hvV)
          exact hvns (Finset.mem_erase.mpr ⟨hvq, hmem⟩)
        · exact hvns (Finset.mem_erase.mpr ⟨hv0, hmem⟩)
      exact hqt.nonStored_branching v hvV hv0 hv_ns_old
    · simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, avlContainsTime_time, time_bind,
      time_pure, hcond, ↓reduceIte]
      omega
  · push Not at hskip
    obtain ⟨hqV, hq0⟩ := hskip
    have hcb : AVLTree.contains q qt.tree = true :=
      (AVLTree.contains_eq_true hqt.avlValid.ordered q).mpr hqV
    have hcond : (!AVLTree.contains q qt.tree || decide (q = CanonicalSquare.root)) = false := by
      simp [hcb, hq0]
    let qt0 : DynQuadtree := { qt with stored := qt.stored.erase q }
    by_cases hch2 : 2 ≤ (qt.children q).length
    · have hret : ⟪qt.deleteSquare q⟫ = qt0 := by
        simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, ret_bind, ret_pure, hcond,
          Bool.false_eq_true, ↓reduceIte, hch2]
        rfl
      rw [hret]
      refine ⟨?_, rfl, Finset.Subset.refl _, ?_⟩
      · refine ⟨hqt.avlValid, hqt.root_mem, (Finset.erase_subset q _).trans hqt.stored_sub,
          hqt.lca_closed, hqt.parent_root, hqt.parent_notMem, hqt.parent_spec,
          hqt.children_nodup, hqt.children_iff, hqt.children_notMem, hqt.children_length_le, ?_⟩
        intro v hvV hv0 hvns
        by_cases hvq : v = q
        · exact hvq ▸ hch2
        · exact hqt.nonStored_branching v hvV hv0
            (fun h ↦ hvns (Finset.mem_erase.mpr ⟨hvq, h⟩))
      · simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, avlContainsTime_time, time_bind,
        time_pure, hcond, Bool.false_eq_true, ↓reduceIte, hch2]
        omega
    · have hch1 : (qt.children q).length ≤ 1 := by omega
      obtain ⟨p, hpV, hqp, hc1_avl, hc1_el, hc1_st, hc1_root, hc1_sub, hc1_lca, hc1_proot,
        hc1_pnm, hc1_pspec, hc1_cnd, hc1_ciff, hc1_cnm, hc1_cle, hc1_cother, hc1_cp, hc1_time⟩ :=
        contractSingleNode_spec hqt hqV hq0 hch1
      have hws1 := contractSingleNode_with_stored qt (qt.stored.erase q) q
      let qt1_raw := ⟪contractSingleNode qt q⟫
      let qt1 := ⟪contractSingleNode qt0 q⟫
      have hqt1_eq : qt1 = { qt1_raw with stored := qt.stored.erase q } := hws1.1
      have hqt1_el : qt1.tree.elements = qt.tree.elements.erase q := by
        rw [hqt1_eq]; exact hc1_el
      have hqt1_st : qt1.stored = qt.stored.erase q := by rw [hqt1_eq]
      have hqt1_ch : qt1.children = qt1_raw.children := by rw [hqt1_eq]
      have hqt1_sub : qt1.stored ⊆ qt1.tree.elements := by
        rw [hqt1_st, hqt1_eq]; exact hc1_st ▸ hc1_sub
      by_cases hp_ok : p = CanonicalSquare.root ∨ p ∈ qt1.stored ∨ 2 ≤ (qt1.children p).length
      · have hcond2 : (decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
            decide (2 ≤ (qt1.children p).length)) = true := by
          rcases hp_ok with h | h | h <;> simp [h]
        have hret : ⟪qt.deleteSquare q⟫ = qt1 := by
          simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, ret_bind, hcond,
            Bool.false_eq_true, ↓reduceIte, hch2, hqp]
          change ⟪if decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
              decide (2 ≤ (qt1.children p).length) then return qt1 else contractSingleNode qt1 p⟫ =
                _
          simp [hcond2]
        rw [hret]
        refine ⟨?_, hqt1_st, by rw [hqt1_el]; exact Finset.erase_subset q _, ?_⟩
        · rw [hqt1_eq]
          refine ⟨hc1_avl, hc1_root, by simpa [hqt1_eq] using hqt1_sub, hc1_lca, hc1_proot,
            hc1_pnm, hc1_pspec, hc1_cnd, hc1_ciff, hc1_cnm, hc1_cle, ?_⟩
          intro v hvV hv0 hvns
          by_cases hvp : v = p
          · subst hvp
            rcases hp_ok with h | h | h
            · exact (hv0 h).elim
            · rw [hqt1_st] at h; exact (hvns h).elim
            · rwa [hqt1_ch] at h
          · rw [hc1_cother v hvV hvp]
            rw [hc1_el, Finset.mem_erase] at hvV
            exact hqt.nonStored_branching v hvV.2 hv0
              (fun h ↦ hvns (Finset.mem_erase.mpr ⟨hvV.1, h⟩))
        · have htime_eq : (qt.deleteSquare q).time =
              (avlContainsTime q qt.tree).time + (contractSingleNode qt0 q).time := by
            simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, avlContainsTime_time,
              time_bind, hcond, Bool.false_eq_true, ↓reduceIte, hch2, hqp]
            change _ + (_ + (if decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
                decide (2 ≤ (qt1.children p).length) then return qt1
                else contractSingleNode qt1 p).time) = _
            simp only [hcond2, ↓reduceIte, time_pure, add_zero]
            rfl
          rw [htime_eq, hws1.2]
          simp only [avlContainsTime_time]
          omega
      · push Not at hp_ok
        obtain ⟨hp0, hp_ns, hp_lt2⟩ := hp_ok
        have hcond2 : (decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
            decide (2 ≤ (qt1.children p).length)) = false := by
          simp [hp0, hp_ns, hp_lt2]
        have hp_ne_q : p ≠ q := by
          obtain ⟨p', _, hp'eq, hplt, _, _⟩ := hqt.parent_spec q hqV hq0
          rw [hqp] at hp'eq; injection hp'eq with heq; subst heq; exact hplt.ne
        have hp_ns_old : p ∉ qt.stored := fun h ↦
          hp_ns (hqt1_st.symm ▸ Finset.mem_erase.mpr ⟨hp_ne_q, h⟩)
        have hp_ch_old : 2 ≤ (qt.children p).length := hqt.nonStored_branching p hpV hp0 hp_ns_old
        have hp_ch1_eq : (qt1.children p).length = 1 := by
          rw [hqt1_ch] at hp_lt2 ⊢; dsimp only [qt1_raw] at hp_lt2 ⊢; omega
        have hpV1 : p ∈ qt1.tree.elements := by
          rw [hqt1_el]; exact Finset.mem_erase.mpr ⟨hp_ne_q, hpV⟩
        -- Build valid proxy `qt1_tmp` by temporarily inserting `p` into `stored`.
        let qt1_tmp : DynQuadtree := { qt1_raw with stored := insert p (qt.stored.erase q) }
        have hqt1_tmp_val : qt1_tmp.Valid := by
          refine ⟨hc1_avl, hc1_root, ?_, hc1_lca, hc1_proot, hc1_pnm, hc1_pspec, hc1_cnd,
            hc1_ciff, hc1_cnm, hc1_cle, ?_⟩
          · exact Finset.insert_subset (by simpa [hqt1_eq] using hpV1)
              (by simpa [hqt1_eq] using hqt1_sub)
          · intro v hvV hv0 hvns
            by_cases hvp : v = p
            · exact (hvns (hvp ▸ Finset.mem_insert_self _ _)).elim
            · rw [hc1_cother v hvV hvp]
              rw [hc1_el, Finset.mem_erase] at hvV
              exact hqt.nonStored_branching v hvV.2 hv0
                (fun h ↦ hvns (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvV.1, h⟩)))
        obtain ⟨gp, hgpV1, hpgp, hc2_avl, hc2_el, hc2_st, hc2_root, hc2_sub, hc2_lca, hc2_proot,
          hc2_pnm, hc2_pspec, hc2_cnd, hc2_ciff, hc2_cnm, hc2_cle, hc2_cother, hc2_cgp, hc2_time⟩ :=
          contractSingleNode_spec hqt1_tmp_val (by simpa [hqt1_eq] using hpV1) hp0
            (by rw [← hqt1_ch]; exact hp_ch1_eq.le)
        have hws2 := contractSingleNode_with_stored qt1_tmp (qt.stored.erase q) p
        have hqt1_as_tmp : qt1 = { qt1_tmp with stored := qt.stored.erase q } := by
          rw [hqt1_eq]
        let qt2_raw := ⟪contractSingleNode qt1_tmp p⟫
        let qt2 := ⟪contractSingleNode qt1 p⟫
        have hqt2_eq : qt2 = { qt2_raw with stored := qt.stored.erase q } := by
          dsimp only [qt2]; rw [hqt1_as_tmp]; exact hws2.1
        have hret : ⟪qt.deleteSquare q⟫ = qt2 := by
          simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, ret_bind, hcond,
            Bool.false_eq_true, ↓reduceIte, hch2, hqp]
          change ⟪if decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
              decide (2 ≤ (qt1.children p).length) then return qt1 else contractSingleNode qt1 p⟫ =
                _
          simp [hcond2, qt2]
        rw [hret]
        have hqt2_el_sub : qt2.tree.elements ⊆ qt.tree.elements := by
          rw [hqt2_eq, hc2_el]
          exact (Finset.erase_subset p _).trans (hc1_el ▸ Finset.erase_subset q _)
        refine ⟨?_, by rw [hqt2_eq], hqt2_el_sub, ?_⟩
        · rw [hqt2_eq]
          refine ⟨hc2_avl, hc2_root, ?_, hc2_lca, hc2_proot, hc2_pnm, hc2_pspec, hc2_cnd,
            hc2_ciff, hc2_cnm, hc2_cle, ?_⟩
          · have hst_er : qt2_raw.stored.erase p = qt.stored.erase q := by
              rw [hc2_st]
              exact Finset.erase_insert (by rwa [← hqt1_st])
            rwa [← hst_er]
          · intro v hvV hv0 hvns
            have hvV1 : v ∈ qt1_raw.tree.elements := (hc2_el ▸ Finset.erase_subset p _) hvV
            have hv_ne_p : v ≠ p := (Finset.mem_erase.mp (hc2_el ▸ hvV)).1
            have hv_ne_q : v ≠ q := (Finset.mem_erase.mp (hc1_el ▸ hvV1)).1
            have hvV0 : v ∈ qt.tree.elements := (Finset.mem_erase.mp (hc1_el ▸ hvV1)).2
            have hv_ch_old : 2 ≤ (qt.children v).length :=
              hqt.nonStored_branching v hvV0 hv0 (fun h ↦ hvns (Finset.mem_erase.mpr ⟨hv_ne_q, h⟩))
            by_cases hvgp : v = gp
            · subst hvgp
              have hgp_ch1 : (qt1_tmp.children v).length = (qt.children v).length :=
                hc1_cother v hvV1 hv_ne_p
              have hp_ch1' : (qt1_tmp.children p).length = 1 := by
                change (qt1_raw.children p).length = 1; rwa [← hqt1_ch]
              rw [hc2_cgp, hgp_ch1, hp_ch1']
              omega
            · rw [hc2_cother v hvV hvgp]
              change 2 ≤ (qt1_raw.children v).length
              rw [hc1_cother v hvV1 hv_ne_p]
              exact hv_ch_old
        · have htime_eq : (qt.deleteSquare q).time =
              (avlContainsTime q qt.tree).time + (contractSingleNode qt0 q).time +
              (contractSingleNode qt1 p).time := by
            simp only [DynQuadtree.deleteSquare, avlContainsTime_ret, avlContainsTime_time,
              time_bind, hcond, Bool.false_eq_true, ↓reduceIte, hch2, hqp]
            change _ + (_ + (if decide (p = CanonicalSquare.root) || decide (p ∈ qt1.stored) ||
                decide (2 ≤ (qt1.children p).length) then return qt1
                else contractSingleNode qt1 p).time) = _
            simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
            exact (Nat.add_assoc _ _ _).symm
          have hcard_le : qt1_tmp.tree.elements.card ≤ qt.tree.elements.card := by
            change qt1_raw.tree.elements.card ≤ _
            rw [hc1_el]; exact Finset.card_erase_le
          have hlog_le : Nat.log 2 (qt1_tmp.tree.elements.card + 1) ≤
              Nat.log 2 (qt.tree.elements.card + 1) := Nat.log_mono_right (by omega)
          dsimp only [qt0] at htime_eq
          rw [htime_eq, hws1.2, hqt1_as_tmp, hws2.2]
          simp only [avlContainsTime_time]
          omega

/-- Theorem `cthm:quadtree_operations` (Har-Peled Theorem 2.22, `main.tex:750-753`): a dynamic
compressed quadtree `DynQuadtree` over `P = qt.stored` maintains `|V| ≤ 2 |P| + 1` nodes and
supports point-location, insertion, and deletion in `O(log |V|)` time per operation. -/
theorem harPeled_thm_2_22 {qt : DynQuadtree} (hqt : qt.Valid) (q : CanonicalSquare) :
    qt.tree.elements.card ≤ 2 * qt.stored.card + 1 ∧
      (let u := ⟪qt.pointLocation q⟫
       u ∈ qt.tree.elements ∧ u.toPath <+: q.toPath ∧
         (∀ w ∈ qt.tree.elements, w.toPath <+: q.toPath → w.toPath <+: u.toPath) ∧
         (qt.pointLocation q).time ≤ 4 * Nat.log 2 (qt.tree.elements.card + 1)) ∧
      (let res := ⟪qt.insertSquare q⟫
       res.1.Valid ∧ res.1.stored = insert q qt.stored ∧
         q ∈ res.1.tree.elements ∧ res.2.length ≤ 2 ∧
         (qt.insertSquare q).time ≤ 24 * Nat.log 2 (qt.tree.elements.card + 2) + 24) ∧
      (let qt' := ⟪qt.deleteSquare q⟫
       qt'.Valid ∧ qt'.stored = qt.stored.erase q ∧
         (qt.deleteSquare q).time ≤ 6 * Nat.log 2 (qt.tree.elements.card + 1) + 16) := by
  have h1 := hqt.card_tree_le
  have h2 := qt.pointLocation_spec hqt q
  have h3 := qt.insertSquare_spec hqt q
  have h4 := qt.deleteSquare_spec hqt q
  exact ⟨h1, h2, ⟨h3.1, h3.2.1, h3.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.2⟩,
    ⟨h4.1, h4.2.1, h4.2.2.2⟩⟩

end Papers.arxiv_2211_07039
