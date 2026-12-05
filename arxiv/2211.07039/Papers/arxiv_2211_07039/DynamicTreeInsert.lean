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
public import Papers.arxiv_2211_07039.DynamicTree
import Mathlib.Tactic.Linarith

/-!
# Dynamic Compressed Quadtree Insertion (`arXiv:2211.07039`, Appendix B)

Formalizes `O(log n)` square insertion on `DynQuadtree` (part of Har-Peled Theorem 2.22,
`cthm:quadtree_operations`, `main.tex:750-753`), returning the at most `2` newly created tree nodes
needed by Algorithm 3 (`alg:insert`).

## Main definitions

- `Papers.arxiv_2211_07039.DynQuadtree.insertSquare`: `O(log n)` insertion of a canonical square
  into `DynQuadtree`.

## Main results

- `Papers.arxiv_2211_07039.DynQuadtree.insertSquare_spec`: correctness, newly added node list
  characterization, and `O(log n)` time bound for `DynQuadtree.insertSquare`.
-/

public section

namespace Papers.arxiv_2211_07039

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.TimeM
open Cslib.DataStructure
open Cslib.DataStructure.OrderedSet

private lemma prefix_or_prefix {α : Type*} {a b c : List α}
    (ha : a <+: c) (hb : b <+: c) : a <+: b ∨ b <+: a := by
  rcases ha with ⟨ta, rfl⟩
  rcases hb with ⟨tb, htb⟩
  rcases List.append_eq_append_iff.mp htb with ⟨d, rfl, _⟩ | ⟨d, rfl, _⟩
  · exact Or.inr ⟨d, rfl⟩
  · exact Or.inl ⟨d, rfl⟩

/-- Constant-time prefix test `a.toPath <+: b.toPath` for `CanonicalSquare`. -/
private def dynIsPrefixBool (a b : CanonicalSquare) : Bool :=
  decide (a.level ≤ b.level ∧
    b.ix / 2 ^ (b.level - a.level) = a.ix ∧
    b.iy / 2 ^ (b.level - a.level) = a.iy)

private lemma dynIsPrefixBool_eq_true (a b : CanonicalSquare) :
    dynIsPrefixBool a b = true ↔ a.toPath <+: b.toPath := by
  unfold dynIsPrefixBool
  rw [decide_eq_true_eq, ← CanonicalSquare.isPrefix_toPath_iff_div]

private lemma children_le_four_of_lca {V : Finset CanonicalSquare}
    (hlca : ∀ u ∈ V, ∀ v ∈ V, u.lca v ∈ V)
    (parent : CanonicalSquare → Option CanonicalSquare)
    (hpar : ∀ v ∈ V, ∀ p, parent v = some p →
      p < v ∧ p.toPath <+: v.toPath ∧
      ∀ w ∈ V, w ≠ v → w.toPath <+: v.toPath → w.toPath <+: p.toPath)
    {p : CanonicalSquare} {cs : List CanonicalSquare}
    (hnd : cs.Nodup) (hcs : ∀ c ∈ cs, c ∈ V ∧ parent c = some p) :
    cs.length ≤ 4 := by
  have hlt_len : ∀ c ∈ cs, p.level < c.toPath.length := by
    intro c hc
    obtain ⟨hcV, hpc⟩ := hcs c hc
    obtain ⟨hlt, hpre, _⟩ := hpar c hcV p hpc
    have hlen_le := hpre.length_le
    simp only [CanonicalSquare.toPath_length] at hlen_le ⊢
    by_contra hge
    have heq_len : p.toPath.length = c.toPath.length := by
      simp only [CanonicalSquare.toPath_length]; omega
    exact hlt.ne (CanonicalSquare.toPath_injective (List.IsPrefix.eq_of_length hpre heq_len))
  let f : {c : CanonicalSquare // c ∈ cs} → Fin 4 :=
    fun ⟨c, hc⟩ ↦ c.toPath[p.level]'(hlt_len c hc)
  have hfinj : Function.Injective f := by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hfeq
    by_contra hne
    have hne' : c₁ ≠ c₂ := fun h ↦ hne (Subtype.ext h)
    obtain ⟨hc₁V, hp₁⟩ := hcs c₁ hc₁
    obtain ⟨hc₂V, hp₂⟩ := hcs c₂ hc₂
    obtain ⟨_, hpre₁, hmax₁⟩ := hpar c₁ hc₁V p hp₁
    obtain ⟨_, hpre₂, hmax₂⟩ := hpar c₂ hc₂V p hp₂
    have hmk : ∀ (c : CanonicalSquare) (hc : c ∈ cs),
        p.toPath <+: c.toPath → p.toPath ++ [c.toPath[p.level]'(hlt_len c hc)] <+: c.toPath := by
      intro c hc hpre
      rcases hpre with ⟨t, ht⟩
      cases t with
      | nil =>
        have := congrArg List.length ht
        rw [List.append_nil, CanonicalSquare.toPath_length] at this
        have := hlt_len c hc
        omega
      | cons q qs =>
        refine ⟨qs, ?_⟩
        have hplen : p.toPath.length = p.level := CanonicalSquare.toPath_length p
        have hq : c.toPath[p.level]'(hlt_len c hc) = q := by
          have h1 : c.toPath[p.level]'(hlt_len c hc) =
              (p.toPath ++ q :: qs)[p.level]'(by rw [ht]; exact hlt_len c hc) := by
            congr 1; exact ht.symm
          rw [h1, List.getElem_append_right (le_of_eq hplen)]
          simp [hplen]
        rw [hq, List.append_assoc, List.singleton_append, ht]
    let w := c₁.lca c₂
    have hwV : w ∈ V := hlca c₁ hc₁V c₂ hc₂V
    have hpw : (p.child (f ⟨c₁, hc₁⟩)).toPath <+: w.toPath := by
      refine CanonicalSquare.isPrefix_lca_iff.mpr ?_
      rw [CanonicalSquare.toPath_child]
      refine ⟨hmk c₁ hc₁ hpre₁, ?_⟩
      rw [hfeq]
      exact hmk c₂ hc₂ hpre₂
    have hlen_gt : p.toPath.length < w.toPath.length := by
      have := hpw.length_le
      rw [CanonicalSquare.toPath_child] at this
      simp at this; omega
    by_cases h1 : w = c₁
    · have := (hmax₂ w hwV (h1 ▸ hne') (CanonicalSquare.lca_isPrefix_right _ _)).length_le
      omega
    · have := (hmax₁ w hwV h1 (CanonicalSquare.lca_isPrefix_left _ _)).length_le
      omega
  have hcard := Fintype.card_le_of_injective f hfinj
  have hcs_card : Fintype.card {c : CanonicalSquare // c ∈ cs} = cs.length := by
    rw [Fintype.card_of_subtype cs.toFinset (fun _ ↦ List.mem_toFinset),
      List.toFinset_card_of_nodup hnd]
  simpa [hcs_card] using hcard

/-- Inserts a single new node `u ∉ qt.tree` below its deepest ancestor `p = pointLocation qt u`,
re-parenting any children of `p` that lie inside `u` (`O(log n)` time). -/
private def insertSingleNode (qt : DynQuadtree) (u : CanonicalSquare) :
    TimeM ℕ DynQuadtree := do
  let p ← qt.pointLocation u
  let tree' ← avlInsertTime u qt.tree
  let moved := (qt.children p).filter (fun c ↦ dynIsPrefixBool u c)
  let kept := (qt.children p).filter (fun c ↦ !dynIsPrefixBool u c)
  TimeM.tick ((qt.children p).length + 1)
  return {
    tree := tree'
    stored := qt.stored
    parent := fun x ↦ if x = u then some p else if x ∈ moved then some u else qt.parent x
    children := Function.update (Function.update qt.children p (u :: kept)) u moved
  }

/-- Structural preservation of `insertSingleNode` when inserting `u ∉ qt.tree` preserves
LCA-closure. -/
private lemma insertSingleNode_spec {qt : DynQuadtree} (hqt : qt.Valid) {u : CanonicalSquare}
    (hu_not : u ∉ qt.tree.elements)
    (hlca_new : ∀ a ∈ insert u qt.tree.elements, ∀ b ∈ insert u qt.tree.elements,
      a.lca b ∈ insert u qt.tree.elements) :
    let qt' := ⟪insertSingleNode qt u⟫
    let p := ⟪qt.pointLocation u⟫
    qt'.tree.Valid ∧
      qt'.tree.elements = insert u qt.tree.elements ∧
      qt'.stored = qt.stored ∧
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
      qt'.parent u = some p ∧
      qt'.children u = (qt.children p).filter (fun c ↦ dynIsPrefixBool u c) ∧
      (∀ v ∈ qt.tree.elements, (qt.children v).length ≤ (qt'.children v).length) ∧
      (insertSingleNode qt u).time ≤ 6 * Nat.log 2 (qt.tree.elements.card + 1) + 6 := by
  dsimp only
  obtain ⟨hpV, hpu, hpmax, hptime⟩ := qt.pointLocation_spec hqt u
  let p := ⟪qt.pointLocation u⟫
  let moved := (qt.children p).filter (fun c ↦ dynIsPrefixBool u c)
  let kept := (qt.children p).filter (fun c ↦ !dynIsPrefixBool u c)
  have hup_ne : u ≠ p := fun h ↦ hu_not (h ▸ hpV)
  have hu_ne_root : u ≠ CanonicalSquare.root := fun h ↦ hu_not (h ▸ hqt.root_mem)
  have hp_lt_u : p < u := CanonicalSquare.lt_of_strict_prefix hpu hup_ne.symm
  have htree_val : (AVLTree.insert u qt.tree).Valid := AVLTree.valid_insert hqt.avlValid u
  have htree_el : (AVLTree.insert u qt.tree).elements = insert u qt.tree.elements :=
    AVLTree.elements_insert u qt.tree
  have hret : ⟪insertSingleNode qt u⟫ = {
      tree := AVLTree.insert u qt.tree
      stored := qt.stored
      parent := fun x ↦ if x = u then some p else if x ∈ moved then some u else qt.parent x
      children := Function.update (Function.update qt.children p (u :: kept)) u moved } := by
    simp [insertSingleNode, p, moved, kept]
  have hmoved_iff : ∀ c, c ∈ moved ↔ c ∈ qt.children p ∧ u.toPath <+: c.toPath := by
    intro c; simp [moved, dynIsPrefixBool_eq_true]
  have hkept_iff : ∀ c, c ∈ kept ↔ c ∈ qt.children p ∧ ¬ (u.toPath <+: c.toPath) := by
    intro c; simp [kept, Bool.eq_false_iff, dynIsPrefixBool_eq_true]
  have hmoved_not_root : CanonicalSquare.root ∉ moved := by
    intro h
    have hch := ((hmoved_iff _).mp h).1
    have hpar := ((hqt.children_iff p hpV _).mp hch).2
    rw [hqt.parent_root] at hpar
    cases hpar
  have hpar_spec : ∀ v ∈ insert u qt.tree.elements, v ≠ CanonicalSquare.root →
      ∃ par ∈ insert u qt.tree.elements,
        (if v = u then some p else if v ∈ moved then some u else qt.parent v) = some par ∧
        par < v ∧ par.toPath <+: v.toPath ∧
        ∀ w ∈ insert u qt.tree.elements, w ≠ v → w.toPath <+: v.toPath → w.toPath <+: par.toPath :=
        by
    intro v hv hv0
    rcases Finset.mem_insert.mp hv with rfl | hvV
    · refine ⟨p, Finset.mem_insert_of_mem hpV, by simp, hp_lt_u, hpu, ?_⟩
      intro w hw hne hwu
      rcases Finset.mem_insert.mp hw with rfl | hwV
      · exact (hne rfl).elim
      · exact hpmax w hwV hwu
    · have hvu : v ≠ u := fun h ↦ hu_not (h ▸ hvV)
      by_cases hvm : v ∈ moved
      · have hmv := (hmoved_iff v).mp hvm
        have hv_par := ((hqt.children_iff p hpV v).mp hmv.1).2
        obtain ⟨p', _, hp'eq, _, _, hp'max⟩ := hqt.parent_spec v hvV hv0
        rw [hv_par] at hp'eq; injection hp'eq with hpeq; subst hpeq
        refine ⟨u, Finset.mem_insert_self _ _, by simp [hvu, hvm],
          CanonicalSquare.lt_of_strict_prefix hmv.2 hvu.symm, hmv.2, ?_⟩
        intro w hw hne hwv
        rcases Finset.mem_insert.mp hw with rfl | hwV
        · exact List.prefix_refl _
        · exact (hp'max w hwV hne hwv).trans hpu
      · obtain ⟨par, hparV, hpar_eq, hpar_lt, hpar_pre, hpar_max⟩ := hqt.parent_spec v hvV hv0
        refine ⟨par, Finset.mem_insert_of_mem hparV, by simp [hvu, hvm, hpar_eq],
          hpar_lt, hpar_pre, ?_⟩
        intro w hw hne hwv
        rcases Finset.mem_insert.mp hw with hwu | hwV
        · rw [hwu] at hwv ⊢
          -- `u.toPath <+: v.toPath`, and `v ∉ moved`, so `par ≠ p` and `u.toPath <+: par.toPath`!
          have hpar_ne_p : par ≠ p := by
            intro heq
            subst heq
            exact hvm ((hmoved_iff v).mpr ⟨(hqt.children_iff p hpV v).mpr ⟨hvV, hpar_eq⟩, hwv⟩)
          have hp_pre_par : p.toPath <+: par.toPath :=
            hpar_max p hpV (fun h ↦ hup_ne (CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length hpu
                (le_antisymm hpu.length_le (h ▸ hwv).length_le))).symm)
              (hpu.trans hwv)
          have hnot_par_pre_u : ¬ (par.toPath <+: u.toPath) := by
            intro hpu'
            have h1 := hpmax par hparV hpu'
            exact hpar_ne_p (CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le hp_pre_par.length_le)))
          rcases prefix_or_prefix hwv hpar_pre with h | h
          · exact h
          · exact (hnot_par_pre_u h).elim
        · exact hpar_max w hwV hne hwv
  have hch_nd : ∀ x,
      (Function.update (Function.update qt.children p (u :: kept)) u moved x).Nodup := by
    intro x
    by_cases hxu : x = u
    · rw [hxu, Function.update_self]; exact (hqt.children_nodup p).filter _
    · rw [Function.update_of_ne hxu]
      by_cases hxp : x = p
      · rw [hxp, Function.update_self]
        refine List.nodup_cons.mpr ⟨?_, (hqt.children_nodup p).filter _⟩
        intro hu_in
        have := ((hqt.children_iff p hpV u).mp ((hkept_iff u).mp hu_in).1).1
        exact hu_not this
      · rw [Function.update_of_ne hxp]; exact hqt.children_nodup x
  have hch_iff : ∀ x ∈ insert u qt.tree.elements, ∀ c,
      c ∈ Function.update (Function.update qt.children p (u :: kept)) u moved x ↔
        c ∈ insert u qt.tree.elements ∧
        (if c = u then some p else if c ∈ moved then some u else qt.parent c) = some x := by
    intro x hx c
    by_cases hxu : x = u
    · rw [hxu, Function.update_self]
      constructor
      · intro hcm
        have hcV := ((hqt.children_iff p hpV c).mp ((hmoved_iff c).mp hcm).1).1
        have hcu : c ≠ u := fun h ↦ hu_not (h ▸ hcV)
        exact ⟨Finset.mem_insert_of_mem hcV, by simp [hcu, hcm]⟩
      · rintro ⟨_, hpar⟩
        by_cases hcu : c = u
        · simp only [hcu, ↓reduceIte, Option.some.injEq] at hpar; exact (hup_ne hpar.symm).elim
        · by_cases hcm : c ∈ moved
          · exact hcm
          · simp only [hcu, ↓reduceIte, hcm] at hpar
            have hcu' : c ∈ qt.tree.elements := by
              by_contra hnc; rw [hqt.parent_notMem c hnc] at hpar; cases hpar
            obtain ⟨par, hparV, hp_eq, _, _, _⟩ := hqt.parent_spec c hcu'
              (by rintro rfl; rw [hqt.parent_root] at hpar; cases hpar)
            rw [hp_eq] at hpar; injection hpar with heq; exact (hu_not (heq ▸ hparV)).elim
    · rw [Function.update_of_ne hxu]
      have hxV : x ∈ qt.tree.elements := (Finset.mem_insert.mp hx).resolve_left hxu
      by_cases hxp : x = p
      · subst hxp
        rw [Function.update_self, List.mem_cons]
        constructor
        · rintro (rfl | hck)
          · exact ⟨Finset.mem_insert_self _ _, by simp⟩
          · have hch := ((hkept_iff c).mp hck)
            have hc := (hqt.children_iff p hpV c).mp hch.1
            have hcu : c ≠ u := fun h ↦ hu_not (h ▸ hc.1)
            have hnm : c ∉ moved := fun hm ↦ hch.2 ((hmoved_iff c).mp hm).2
            exact ⟨Finset.mem_insert_of_mem hc.1, by simp [hcu, hnm, hc.2]⟩
        · rintro ⟨hcI, hpar⟩
          by_cases hcu : c = u
          · exact Or.inl hcu
          · by_cases hcm : c ∈ moved
            · simp only [hcu, ↓reduceIte, hcm, Option.some.injEq] at hpar
              exact (hup_ne hpar).elim
            · simp only [hcu, ↓reduceIte, hcm] at hpar
              have hcV : c ∈ qt.tree.elements := (Finset.mem_insert.mp hcI).resolve_left hcu
              have hchp : c ∈ qt.children p := (hqt.children_iff p hpV c).mpr ⟨hcV, hpar⟩
              exact Or.inr ((hkept_iff c).mpr ⟨hchp, fun hpre ↦ hcm ((hmoved_iff c).mpr ⟨hchp,
              hpre⟩)⟩)
      · rw [Function.update_of_ne hxp, hqt.children_iff x hxV c]
        constructor
        · rintro ⟨hcV, hpar⟩
          have hcu : c ≠ u := fun h ↦ hu_not (h ▸ hcV)
          have hnm : c ∉ moved := fun hm ↦ by
            have hp_eq := ((hqt.children_iff p hpV c).mp ((hmoved_iff c).mp hm).1).2
            rw [hpar] at hp_eq; injection hp_eq with heq; exact hxp heq
          exact ⟨Finset.mem_insert_of_mem hcV, by simp [hcu, hnm, hpar]⟩
        · rintro ⟨hcI, hpar⟩
          by_cases hcu : c = u
          · subst hcu; simp only [↓reduceIte, Option.some.injEq] at hpar; exact (hxp hpar.symm).elim
          · by_cases hcm : c ∈ moved
            · simp only [hcu, ↓reduceIte, hcm, Option.some.injEq] at hpar; exact (hxu
            hpar.symm).elim
            · simp only [hcu, ↓reduceIte, hcm] at hpar
              exact ⟨(Finset.mem_insert.mp hcI).resolve_left hcu, hpar⟩
  have hch_notMem : ∀ x, x ∉ insert u qt.tree.elements →
      Function.update (Function.update qt.children p (u :: kept)) u moved x = [] := by
    intro x hx
    have hxu : x ≠ u := fun h ↦ hx (h ▸ Finset.mem_insert_self _ _)
    have hxV : x ∉ qt.tree.elements := fun h ↦ hx (Finset.mem_insert_of_mem h)
    have hxp : x ≠ p := fun h ↦ hxV (h ▸ hpV)
    rw [Function.update_of_ne hxu, Function.update_of_ne hxp]
    exact hqt.children_notMem x hxV
  have hch_le : ∀ x,
      (Function.update (Function.update qt.children p (u :: kept)) u moved x).length ≤ 4 := by
    intro x
    by_cases hx : x ∈ insert u qt.tree.elements
    · refine children_le_four_of_lca hlca_new
        (fun y ↦ if y = u then some p else if y ∈ moved then some u else qt.parent y) ?_
        (hch_nd x) (fun c hc ↦ (hch_iff x hx c).mp hc)
      intro v hv q hq
      have hv0 : v ≠ CanonicalSquare.root := by
        rintro rfl
        simp only [hu_ne_root.symm, ↓reduceIte, hmoved_not_root, hqt.parent_root] at hq
        cases hq
      obtain ⟨par, _, hpar_eq, h1, h2, h3⟩ := hpar_spec v hv hv0
      rw [hpar_eq] at hq; injection hq with heq; subst heq
      exact ⟨h1, h2, h3⟩
    · rw [hch_notMem x hx]; simp
  rw [hret]
  dsimp only
  refine ⟨htree_val, htree_el, rfl,
    by simp [hu_ne_root.symm, hmoved_not_root, hqt.parent_root], ?_, ?_,
    hch_nd, ?_, ?_, hch_le, by simp [p], by rw [Function.update_self], ?_, ?_⟩
  · intro v hv
    rw [htree_el] at hv
    have hvu : v ≠ u := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    have hvV : v ∉ qt.tree.elements := fun h ↦ hv (Finset.mem_insert_of_mem h)
    have hnm : v ∉ moved := fun hm ↦ hvV ((hqt.children_iff p hpV v).mp ((hmoved_iff v).mp hm).1).1
    simp [hvu, hnm, hqt.parent_notMem v hvV]
  · intro v hv hv0
    rw [htree_el] at hv ⊢
    exact hpar_spec v hv hv0
  · intro x hx c
    rw [htree_el] at hx ⊢
    exact hch_iff x hx c
  · intro x hx
    rw [htree_el] at hx
    exact hch_notMem x hx
  · intro v hvV
    have hvu : v ≠ u := fun h ↦ hu_not (h ▸ hvV)
    rw [Function.update_of_ne hvu]
    by_cases hvp : v = p
    · rw [hvp, Function.update_self, List.length_cons]
      have hmoved_le_one : moved.length ≤ 1 := by
        have huniq : ∀ c₁ ∈ moved, ∀ c₂ ∈ moved, c₁ = c₂ := by
          intro c₁ hc₁ c₂ hc₂
          by_contra hne
          have hm1 := (hmoved_iff c₁).mp hc₁
          have hm2 := (hmoved_iff c₂).mp hc₂
          have h1 := (hqt.children_iff p hpV c₁).mp hm1.1
          have h2 := (hqt.children_iff p hpV c₂).mp hm2.1
          have hc10 : c₁ ≠ CanonicalSquare.root := by
            rintro rfl; rw [hqt.parent_root] at h1; cases h1.2
          have hc20 : c₂ ≠ CanonicalSquare.root := by
            rintro rfl; rw [hqt.parent_root] at h2; cases h2.2
          obtain ⟨p1, _, hp1eq, _, _, hp1max⟩ := hqt.parent_spec c₁ h1.1 hc10
          obtain ⟨p2, _, hp2eq, _, _, hp2max⟩ := hqt.parent_spec c₂ h2.1 hc20
          rw [h1.2] at hp1eq; injection hp1eq with he1; subst he1
          rw [h2.2] at hp2eq; injection hp2eq with he2; subst he2
          let z := c₁.lca c₂
          have hzV : z ∈ qt.tree.elements := hqt.lca_closed c₁ h1.1 c₂ h2.1
          have huz : u.toPath <+: z.toPath := CanonicalSquare.isPrefix_lca_iff.mpr ⟨hm1.2, hm2.2⟩
          have hp_lt_u' : p.toPath.length < u.toPath.length := by
            have hle : p.toPath.length ≤ u.toPath.length := hpu.length_le
            by_contra hge
            have heq_len : p.toPath.length = u.toPath.length := by omega
            exact hup_ne (CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length hpu heq_len)).symm
          have hp_lt_z : p.toPath.length < z.toPath.length := lt_of_lt_of_le hp_lt_u' huz.length_le
          by_cases hz1 : z = c₁
          · have hzp := (hp2max z hzV (hz1 ▸ hne) (CanonicalSquare.lca_isPrefix_right _
          _)).length_le
            omega
          · have hzp := (hp1max z hzV hz1 (CanonicalSquare.lca_isPrefix_left _ _)).length_le
            omega
        cases hm : moved with
        | nil => simp
        | cons a t =>
          cases t with
          | nil => simp
          | cons b rest =>
            have hab : a = b := huniq a (hm ▸ List.mem_cons_self)
              b (hm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            have hnd : moved.Nodup := (hqt.children_nodup p).filter _
            rw [hm, List.nodup_cons] at hnd
            exact (hnd.1 (hab ▸ List.mem_cons_self)).elim
      have hsplit : ∀ (l : List CanonicalSquare) (f : CanonicalSquare → Bool),
          (l.filter f).length + (l.filter (fun c ↦ !f c)).length = l.length := by
        intro l f
        induction l with
        | nil => simp
        | cons a t ih =>
          cases hfa : f a <;> simp [hfa] <;> omega
      have hsum := hsplit (qt.children p) (fun c ↦ dynIsPrefixBool u c)
      change moved.length + kept.length = (qt.children p).length at hsum
      omega
    · rw [Function.update_of_ne hvp]
  · simp only [insertSingleNode, avlInsertTime_time, time_bind, time_tick, time_pure]
    have hsv := AVLTree.searchVisits_le_cachedHeight hqt.avlValid.heightConsistent u
    have hhh := hqt.avlValid.cachedHeight_le_two_mul_log
    have hch4 := hqt.children_length_le p
    dsimp only [p] at hch4
    omega


private lemma lca_eq_left_or_right_of_between {a b c : CanonicalSquare}
    (hab : a ≤ b) (hbc : b ≤ c) :
    a.lca c = a.lca b ∨ a.lca c = b.lca c := by
  have hac_b : (a.lca c).toPath <+: b.toPath :=
    CanonicalSquare.isPrefix_of_le_of_le hab hbc
      (CanonicalSquare.lca_isPrefix_left a c) (CanonicalSquare.lca_isPrefix_right a c)
  rcases prefix_or_prefix
      (CanonicalSquare.lca_isPrefix_right a b) (CanonicalSquare.lca_isPrefix_left b c) with h | h
  · left
    have h1 : (a.lca c).toPath <+: (a.lca b).toPath :=
      CanonicalSquare.isPrefix_lca_iff.mpr ⟨CanonicalSquare.lca_isPrefix_left a c, hac_b⟩
    have h2 : (a.lca b).toPath <+: (a.lca c).toPath :=
      CanonicalSquare.isPrefix_lca_iff.mpr
        ⟨CanonicalSquare.lca_isPrefix_left a b, h.trans (CanonicalSquare.lca_isPrefix_right b c)⟩
    exact CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
  · right
    have h1 : (a.lca c).toPath <+: (b.lca c).toPath :=
      CanonicalSquare.isPrefix_lca_iff.mpr ⟨hac_b, CanonicalSquare.lca_isPrefix_right a c⟩
    have h2 : (b.lca c).toPath <+: (a.lca c).toPath :=
      CanonicalSquare.isPrefix_lca_iff.mpr
        ⟨h.trans (CanonicalSquare.lca_isPrefix_left a b), CanonicalSquare.lca_isPrefix_right b c⟩
    exact CanonicalSquare.toPath_injective
      (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))

private def insertSquareBranch (qt : DynQuadtree) (w q : CanonicalSquare) (single : Bool) :
    TimeM ℕ (DynQuadtree × List CanonicalSquare) :=
  if single then do
    let qt1 ← insertSingleNode qt q
    return ({ qt1 with stored := insert q qt1.stored }, [q])
  else do
    let qt1 ← insertSingleNode qt w
    let qt2 ← insertSingleNode qt1 q
    return ({ qt2 with stored := insert q qt2.stored }, [w, q])

/-- Inserts canonical square `q` into `qt` in `O(log n)` time, returning `(qt', insertedNodes)`
where `insertedNodes` lists the at most `2` newly added tree nodes (`w` if a new routing LCA node
was created, and `q` if `q ∉ qt.tree`) (`main.tex:750-763`). -/
def DynQuadtree.insertSquare (qt : DynQuadtree) (q : CanonicalSquare) :
    TimeM ℕ (DynQuadtree × List CanonicalSquare) := do
  let present ← avlContainsTime q qt.tree
  if present then
    return ({ qt with stored := insert q qt.stored }, [])
  else
    let predOpt ← avlPredLT q qt.tree
    let succOpt ← avlSuccTime q qt.tree
    let pred := predOpt.getD CanonicalSquare.root
    let w₁ := pred.lca q
    let w := match succOpt with
      | none => w₁
      | some s => if w₁.level ≤ (q.lca s).level then q.lca s else w₁
    let wPresent ← avlContainsTime w qt.tree
    insertSquareBranch qt w q (wPresent || decide (w = q))

/-- Correctness and `O(log n)` time bound of `DynQuadtree.insertSquare` (`main.tex:750-753`). -/
theorem DynQuadtree.insertSquare_spec {qt : DynQuadtree} (hqt : qt.Valid) (q : CanonicalSquare) :
    let res := ⟪qt.insertSquare q⟫
    let qt' := res.1
    let added := res.2
    qt'.Valid ∧
      qt'.stored = insert q qt.stored ∧
      qt.tree.elements ⊆ qt'.tree.elements ∧
      q ∈ qt'.tree.elements ∧
      added.Nodup ∧
      added.length ≤ 2 ∧
      (∀ v, v ∈ added ↔ v ∈ qt'.tree.elements ∧ v ∉ qt.tree.elements) ∧
      (qt.insertSquare q).time ≤ 24 * Nat.log 2 (qt.tree.elements.card + 2) + 24 := by
  dsimp only
  have hlog_mono : Nat.log 2 (qt.tree.elements.card + 1) ≤ Nat.log 2 (qt.tree.elements.card + 2) :=
    Nat.log_mono_right (by omega)
  have hcont_t := AVLTree.searchVisits_le_cachedHeight hqt.avlValid.heightConsistent q
  have hh := hqt.avlValid.cachedHeight_le_two_mul_log
  by_cases hqV : q ∈ qt.tree.elements
  · have hcb : AVLTree.contains q qt.tree = true :=
      (AVLTree.contains_eq_true hqt.avlValid.ordered q).mpr hqV
    have hret : ⟪qt.insertSquare q⟫ = ({ qt with stored := insert q qt.stored }, []) := by
      simp [DynQuadtree.insertSquare, hcb]
    rw [hret]
    refine ⟨?_, rfl, Finset.Subset.refl _, hqV, List.nodup_nil, by simp, fun v ↦ by simp, ?_⟩
    · refine ⟨hqt.avlValid, hqt.root_mem, Finset.insert_subset hqV hqt.stored_sub,
        hqt.lca_closed, hqt.parent_root, hqt.parent_notMem, hqt.parent_spec,
        hqt.children_nodup, hqt.children_iff, hqt.children_notMem, hqt.children_length_le, ?_⟩
      intro v hvV hv0 hvns
      exact hqt.nonStored_branching v hvV hv0 (fun h ↦ hvns (Finset.mem_insert_of_mem h))
    · simp only [DynQuadtree.insertSquare, avlContainsTime_ret, avlContainsTime_time, time_bind,
      time_pure, hcb, ↓reduceIte]
      omega
  · have hcb : AVLTree.contains q qt.tree = false :=
      Bool.eq_false_iff.mpr fun h ↦ hqV ((AVLTree.contains_eq_true hqt.avlValid.ordered q).mp h)
    have hq0 : q ≠ CanonicalSquare.root := fun h ↦ hqV (h ▸ hqt.root_mem)
    have hroot_lt_q : CanonicalSquare.root < q :=
      lt_of_le_of_ne (CanonicalSquare.root_le q) hq0.symm
    have hpred_spec := avlPredLT_spec q hqt.avlValid.ordered
    have hsucc_spec := AVLTree.successor_spec hqt.avlValid.ordered q
    have hroot_in_pred : CanonicalSquare.root ∈ (qt.tree.elements).filter (· < q) :=
      Finset.mem_filter.mpr ⟨hqt.root_mem, hroot_lt_q⟩
    cases hpred : ⟪avlPredLT q qt.tree⟫ with
    | none =>
      rw [hpred] at hpred_spec
      simp only [GreatestResult] at hpred_spec
      rw [hpred_spec] at hroot_in_pred
      exact (Finset.notMem_empty _ hroot_in_pred).elim
    | some pred =>
      rw [hpred] at hpred_spec
      simp only [GreatestResult, Finset.mem_filter] at hpred_spec
      let w₁ := pred.lca q
      let w := match AVLTree.successor q qt.tree with
        | none => w₁
        | some s => if w₁.level ≤ (q.lca s).level then q.lca s else w₁
      have hw_witness : ∃ y ∈ qt.tree.elements, w = y.lca q ∧ y ≠ q := by
        cases hso : AVLTree.successor q qt.tree with
        | none => exact ⟨pred, hpred_spec.1.1, by simp [w, hso, w₁], hpred_spec.1.2.ne⟩
        | some s =>
          rw [hso] at hsucc_spec
          simp only [LeastResult, Finset.mem_filter] at hsucc_spec
          by_cases hcmp : w₁.level ≤ (q.lca s).level
          · exact ⟨s, hsucc_spec.1.1, by simp [w, hso, hcmp, CanonicalSquare.lca_comm],
              hsucc_spec.1.2.ne'⟩
          · exact ⟨pred, hpred_spec.1.1, by simp [w, hso, hcmp, w₁], hpred_spec.1.2.ne⟩
      have hw_pre_q : w.toPath <+: q.toPath := by
        rcases hw_witness with ⟨y, _, hwy, _⟩
        rw [hwy]
        exact CanonicalSquare.lca_isPrefix_right y q
      have hw1_pre_w : w₁.toPath <+: w.toPath := by
        cases hso : AVLTree.successor q qt.tree with
        | none => simp [w, hso]
        | some s =>
          by_cases hcmp : w₁.level ≤ (q.lca s).level
          · simp only [w, hso, hcmp, ↓reduceIte]
            rcases prefix_or_prefix (CanonicalSquare.lca_isPrefix_right pred q)
                (CanonicalSquare.lca_isPrefix_left q s) with h | h
            · exact h
            · have hlen := h.length_le
              simp only [CanonicalSquare.toPath_length] at hlen
              dsimp only [w₁] at hcmp ⊢
              exact List.IsPrefix.eq_of_length h (by simp [CanonicalSquare.toPath_length]; omega)
                ▸ List.prefix_refl _
          · simp [w, hso, hcmp]
      -- Key closure property: `x.lca q ∈ insert w qt.tree.elements` for all `x ∈ qt.tree.elements`.
      have hx_lca_q : ∀ x ∈ qt.tree.elements, x.lca q ∈ insert w qt.tree.elements := by
        intro x hxV
        have hxq_ne : x ≠ q := fun h ↦ hqV (h ▸ hxV)
        rcases lt_or_gt_of_ne hxq_ne with hlt | hgt
        · have hx_le_pred : x ≤ pred := hpred_spec.2 x ⟨hxV, hlt⟩
          rcases lca_eq_left_or_right_of_between hx_le_pred hpred_spec.1.2.le with heq | heq
          · rw [heq]; exact Finset.mem_insert_of_mem (hqt.lca_closed x hxV pred hpred_spec.1.1)
          · rw [heq]
            cases hso : AVLTree.successor q qt.tree with
            | none => exact Finset.mem_insert.mpr (Or.inl (by simp [w, hso, w₁]))
            | some s =>
              rw [hso] at hsucc_spec; simp only [LeastResult, Finset.mem_filter] at hsucc_spec
              by_cases hcmp : w₁.level ≤ (q.lca s).level
              · have hw1_pre_s : w₁.toPath <+: s.toPath := by
                  have h1 : w₁.toPath <+: (q.lca s).toPath := by
                    simpa [w, hso, hcmp] using hw1_pre_w
                  exact h1.trans (CanonicalSquare.lca_isPrefix_right q s)
                have hps_pre_q : (pred.lca s).toPath <+: q.toPath :=
                  CanonicalSquare.isPrefix_of_le_of_le hpred_spec.1.2.le hsucc_spec.1.2.le
                    (CanonicalSquare.lca_isPrefix_left pred s)
                    (CanonicalSquare.lca_isPrefix_right pred s)
                have h1 : w₁.toPath <+: (pred.lca s).toPath :=
                  CanonicalSquare.isPrefix_lca_iff.mpr
                    ⟨CanonicalSquare.lca_isPrefix_left pred q, hw1_pre_s⟩
                have h2 : (pred.lca s).toPath <+: w₁.toPath :=
                  CanonicalSquare.isPrefix_lca_iff.mpr
                    ⟨CanonicalSquare.lca_isPrefix_left pred s, hps_pre_q⟩
                have heq' : w₁ = pred.lca s := CanonicalSquare.toPath_injective
                  (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
                rw [show pred.lca q = w₁ from rfl, heq']
                exact Finset.mem_insert_of_mem (hqt.lca_closed pred hpred_spec.1.1 s hsucc_spec.1.1)
              · exact Finset.mem_insert.mpr (Or.inl (by simp [w, hso, hcmp, w₁]))
        · have hx_in_s : x ∈ (qt.tree.elements).filter (q < ·) := Finset.mem_filter.mpr ⟨hxV, hgt⟩
          cases hso : AVLTree.successor q qt.tree with
          | none =>
            rw [hso] at hsucc_spec; simp only [LeastResult] at hsucc_spec
            rw [hsucc_spec] at hx_in_s; exact (Finset.notMem_empty _ hx_in_s).elim
          | some s =>
            rw [hso] at hsucc_spec; simp only [LeastResult, Finset.mem_filter] at hsucc_spec
            have hs_le_x : s ≤ x := hsucc_spec.2 x ⟨hxV, hgt⟩
            rw [CanonicalSquare.lca_comm]
            rcases lca_eq_left_or_right_of_between hsucc_spec.1.2.le hs_le_x with heq | heq
            · rw [heq]
              by_cases hcmp : w₁.level ≤ (q.lca s).level
              · exact Finset.mem_insert.mpr (Or.inl (by simp [w, hso, hcmp]))
              · have hqs_pre_w1 : (q.lca s).toPath <+: w₁.toPath := by
                  rcases prefix_or_prefix (CanonicalSquare.lca_isPrefix_left q s)
                      (CanonicalSquare.lca_isPrefix_right pred q) with h | h
                  · exact h
                  · have hlen := h.length_le
                    simp only [CanonicalSquare.toPath_length] at hlen
                    dsimp only [w₁] at hcmp; omega
                have hqs_pre_pred : (q.lca s).toPath <+: pred.toPath :=
                  hqs_pre_w1.trans (CanonicalSquare.lca_isPrefix_left pred q)
                have hps_pre_q : (pred.lca s).toPath <+: q.toPath :=
                  CanonicalSquare.isPrefix_of_le_of_le hpred_spec.1.2.le hsucc_spec.1.2.le
                    (CanonicalSquare.lca_isPrefix_left pred s)
                    (CanonicalSquare.lca_isPrefix_right pred s)
                have h1 : (q.lca s).toPath <+: (pred.lca s).toPath :=
                  CanonicalSquare.isPrefix_lca_iff.mpr
                    ⟨hqs_pre_pred, CanonicalSquare.lca_isPrefix_right q s⟩
                have h2 : (pred.lca s).toPath <+: (q.lca s).toPath :=
                  CanonicalSquare.isPrefix_lca_iff.mpr
                    ⟨hps_pre_q, CanonicalSquare.lca_isPrefix_right pred s⟩
                have heq' : q.lca s = pred.lca s := CanonicalSquare.toPath_injective
                  (List.IsPrefix.eq_of_length h1 (le_antisymm h1.length_le h2.length_le))
                rw [heq']
                exact Finset.mem_insert_of_mem (hqt.lca_closed pred hpred_spec.1.1 s hsucc_spec.1.1)
            · rw [heq]; exact Finset.mem_insert_of_mem (hqt.lca_closed s hsucc_spec.1.1 x hxV)
      -- Also `insert w qt.tree.elements` is LCA-closed.
      have hlca_w : ∀ a ∈ insert w qt.tree.elements, ∀ b ∈ insert w qt.tree.elements,
          a.lca b ∈ insert w qt.tree.elements := by
        have hw_x : ∀ x ∈ qt.tree.elements, w.lca x ∈ insert w qt.tree.elements := by
          intro x hxV
          rcases hw_witness with ⟨y, hyV, hwy, _⟩
          have hw_y : w.toPath <+: y.toPath := hwy ▸ CanonicalSquare.lca_isPrefix_left y q
          rcases prefix_or_prefix hw_y (CanonicalSquare.lca_isPrefix_left y x) with h | h
          · have hwx : w.toPath <+: x.toPath := h.trans (CanonicalSquare.lca_isPrefix_right y x)
            have heq : w.lca x = w := CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length (CanonicalSquare.lca_isPrefix_left w x)
                (le_antisymm (CanonicalSquare.lca_isPrefix_left w x).length_le
                  (CanonicalSquare.isPrefix_lca_iff.mpr ⟨List.prefix_refl _, hwx⟩).length_le))
            rw [heq]; exact Finset.mem_insert_self _ _
          · have h1 : (y.lca x).toPath <+: (w.lca x).toPath :=
              CanonicalSquare.isPrefix_lca_iff.mpr ⟨h, CanonicalSquare.lca_isPrefix_right y x⟩
            have h2 : (w.lca x).toPath <+: (y.lca x).toPath :=
              CanonicalSquare.isPrefix_lca_iff.mpr
                ⟨(CanonicalSquare.lca_isPrefix_left w x).trans hw_y,
                 CanonicalSquare.lca_isPrefix_right w x⟩
            have heq : w.lca x = y.lca x := CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le))
            rw [heq]; exact Finset.mem_insert_of_mem (hqt.lca_closed y hyV x hxV)
        intro a ha b hb
        rcases Finset.mem_insert.mp ha with rfl | haV <;>
          rcases Finset.mem_insert.mp hb with rfl | hbV
        · rw [CanonicalSquare.lca_self]; exact Finset.mem_insert_self _ _
        · exact hw_x b hbV
        · rw [CanonicalSquare.lca_comm]; exact hw_x a haV
        · exact Finset.mem_insert_of_mem (hqt.lca_closed a haV b hbV)
      have hpred_t := avlPredLT_time_le q hqt.avlValid.heightConsistent
      have hsucc_t := AVLTree.successorVisits_le_cachedHeight hqt.avlValid.heightConsistent q
      have hwcont_t := AVLTree.searchVisits_le_cachedHeight hqt.avlValid.heightConsistent w
      by_cases hcase : w ∈ qt.tree.elements ∨ w = q
      · -- Single insertion of `q`: `insert q qt.tree.elements` is already LCA-closed!
        have hcond : (AVLTree.contains w qt.tree || decide (w = q)) = true := by
          rcases hcase with hwV | hwq
          · simp [(AVLTree.contains_eq_true hqt.avlValid.ordered w).mpr hwV]
          · simp [hwq]
        have hlca_q : ∀ a ∈ insert q qt.tree.elements, ∀ b ∈ insert q qt.tree.elements,
            a.lca b ∈ insert q qt.tree.elements := by
          have hsub_wq : insert w qt.tree.elements ⊆ insert q qt.tree.elements := by
            rcases hcase with hwV | hwq
            · exact Finset.insert_subset (Finset.mem_insert_of_mem hwV) (Finset.subset_insert _ _)
            · rw [hwq]
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | haV <;>
            rcases Finset.mem_insert.mp hb with rfl | hbV
          · rw [CanonicalSquare.lca_self]; exact Finset.mem_insert_self _ _
          · rw [CanonicalSquare.lca_comm]; exact hsub_wq (hx_lca_q b hbV)
          · exact hsub_wq (hx_lca_q a haV)
          · exact Finset.mem_insert_of_mem (hqt.lca_closed a haV b hbV)
        have h1 := insertSingleNode_spec hqt hqV hlca_q
        let qt1 := ⟪insertSingleNode qt q⟫
        have hret : ⟪qt.insertSquare q⟫ = ({ qt1 with stored := insert q qt1.stored }, [q]) := by
          simp only [DynQuadtree.insertSquare, avlContainsTime_ret, avlSuccTime_ret, ret_bind,
            hcb, Bool.false_eq_true, ↓reduceIte, hpred, Option.getD_some]
          change ⟪insertSquareBranch qt w q (AVLTree.contains w qt.tree || decide (w = q))⟫ = _
          simp [insertSquareBranch, hcond, qt1]
        rw [hret]
        dsimp only
        refine ⟨?_, by simp [qt1, h1.2.2.1],
          by dsimp only [qt1]; rw [h1.2.1]; exact Finset.subset_insert _ _,
          by dsimp only [qt1]; rw [h1.2.1]; exact Finset.mem_insert_self _ _,
          List.nodup_singleton _, by simp, ?_, ?_⟩
        · refine ⟨h1.1,
            by dsimp only [qt1]; rw [h1.2.1]; exact Finset.mem_insert_of_mem hqt.root_mem,
            ?_, ?_, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
            h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, ?_⟩
          · dsimp only [qt1]; rw [h1.2.2.1, h1.2.1]
            exact Finset.insert_subset_insert q hqt.stored_sub
          · dsimp only [qt1]; rw [h1.2.1]; exact hlca_q
          · intro v hvV hv0 hvns
            dsimp only [qt1] at hvV hvns ⊢
            rw [h1.2.1] at hvV
            rcases Finset.mem_insert.mp hvV with rfl | hv_old
            · exact (hvns (Finset.mem_insert_self _ _)).elim
            · have hv_ns_old : v ∉ qt.stored := fun h ↦
                hvns (Finset.mem_insert_of_mem (h1.2.2.1.symm ▸ h))
              exact le_trans (hqt.nonStored_branching v hv_old hv0 hv_ns_old)
                (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_old)
        · intro v
          dsimp only [qt1]
          simp only [List.mem_singleton, h1.2.1, Finset.mem_insert]
          constructor
          · rintro rfl; exact ⟨Or.inl rfl, hqV⟩
          · rintro ⟨rfl | hvV, hnv⟩
            · rfl
            · exact (hnv hvV).elim
        · have ht_ins := h1.2.2.2.2.2.2.2.2.2.2.2.2.2
          have htime_eq : (qt.insertSquare q).time =
              (avlContainsTime q qt.tree).time + (avlPredLT q qt.tree).time +
              (avlSuccTime q qt.tree).time + (avlContainsTime w qt.tree).time +
              (insertSingleNode qt q).time := by
            have hcont_ret : ⟪avlContainsTime q qt.tree⟫ = false := by simp [hcb]
            have hsucc_ret : ⟪avlSuccTime q qt.tree⟫ = AVLTree.successor q qt.tree := by
              simp
            have hw_ret : ⟪avlContainsTime w qt.tree⟫ = AVLTree.contains w qt.tree := by
              simp
            have hbr : (insertSquareBranch qt w q
                (AVLTree.contains w qt.tree || decide (w = q))).time =
                (insertSingleNode qt q).time := by
              simp [insertSquareBranch, hcond]
            unfold DynQuadtree.insertSquare
            simp only [time_bind, hcont_ret, Bool.false_eq_true, ↓reduceIte, hpred,
              Option.getD_some, hsucc_ret]
            change _ + (_ + (_ + ((avlContainsTime w qt.tree).time +
              (insertSquareBranch qt w q
                (⟪avlContainsTime w qt.tree⟫ || decide (w = q))).time))) = _
            rw [hw_ret, hbr]
            omega
          rw [htime_eq]
          simp only [avlContainsTime_time, avlSuccTime_time]
          omega
      · -- Two-step insertion: `w ∉ qt.tree` and `w ≠ q`, so insert `w` then `q`!
        push Not at hcase
        obtain ⟨hwV, hwq⟩ := hcase
        have hwb : AVLTree.contains w qt.tree = false :=
          Bool.eq_false_iff.mpr fun h ↦ hwV ((AVLTree.contains_eq_true hqt.avlValid.ordered w).mp h)
        have hcond : (AVLTree.contains w qt.tree || decide (w = q)) = false := by
          simp [hwb, hwq]
        have h1 := insertSingleNode_spec hqt hwV hlca_w
        let qt1 := ⟪insertSingleNode qt w⟫
        let qt1_tmp : DynQuadtree := { qt1 with stored := insert w qt1.stored }
        have hqt1_tmp_val : qt1_tmp.Valid := by
          refine ⟨h1.1,
            by dsimp only [qt1_tmp, qt1]; rw [h1.2.1]; exact Finset.mem_insert_of_mem hqt.root_mem,
            ?_, ?_, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
            h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.1, ?_⟩
          · dsimp only [qt1_tmp, qt1]; rw [h1.2.2.1, h1.2.1]
            exact Finset.insert_subset_insert w hqt.stored_sub
          · dsimp only [qt1_tmp, qt1]; rw [h1.2.1]; exact hlca_w
          · intro v hvV hv0 hvns
            dsimp only [qt1_tmp, qt1] at hvV hvns ⊢
            rw [h1.2.1] at hvV
            rcases Finset.mem_insert.mp hvV with rfl | hv_old
            · exact (hvns (Finset.mem_insert_self _ _)).elim
            · have hv_ns_old : v ∉ qt.stored := fun h ↦
                hvns (Finset.mem_insert_of_mem (h1.2.2.1.symm ▸ h))
              exact le_trans (hqt.nonStored_branching v hv_old hv0 hv_ns_old)
                (h1.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_old)
        have hq_not_qt1 : q ∉ qt1_tmp.tree.elements := by
          change q ∉ qt1.tree.elements
          dsimp only [qt1]
          rw [h1.2.1, Finset.mem_insert]
          rintro (h | h)
          · exact hwq h.symm
          · exact hqV h
        have hlca_wq : ∀ a ∈ insert q qt1_tmp.tree.elements, ∀ b ∈ insert q qt1_tmp.tree.elements,
            a.lca b ∈ insert q qt1_tmp.tree.elements := by
          have hel : qt1_tmp.tree.elements = insert w qt.tree.elements := h1.2.1
          rw [hel]
          have hw_lca_q : w.lca q = w := CanonicalSquare.toPath_injective
            (List.IsPrefix.eq_of_length (CanonicalSquare.lca_isPrefix_left w q)
              (le_antisymm (CanonicalSquare.lca_isPrefix_left w q).length_le
                (CanonicalSquare.isPrefix_lca_iff.mpr ⟨List.prefix_refl _, hw_pre_q⟩).length_le))
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | ha1 <;>
            rcases Finset.mem_insert.mp hb with rfl | hb1
          · rw [CanonicalSquare.lca_self]; exact Finset.mem_insert_self _ _
          · rcases Finset.mem_insert.mp hb1 with rfl | hbV
            · rw [CanonicalSquare.lca_comm, hw_lca_q]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · rw [CanonicalSquare.lca_comm]
              exact Finset.mem_insert_of_mem (hx_lca_q b hbV)
          · rcases Finset.mem_insert.mp ha1 with rfl | haV
            · rw [hw_lca_q]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            · exact Finset.mem_insert_of_mem (hx_lca_q a haV)
          · exact Finset.mem_insert_of_mem (hlca_w a ha1 b hb1)
        have h2 := insertSingleNode_spec hqt1_tmp_val hq_not_qt1 hlca_wq
        have hins_same_ret : ⟪insertSingleNode qt1 q⟫.tree = ⟪insertSingleNode qt1_tmp q⟫.tree ∧
            ⟪insertSingleNode qt1 q⟫.parent = ⟪insertSingleNode qt1_tmp q⟫.parent ∧
            ⟪insertSingleNode qt1 q⟫.children = ⟪insertSingleNode qt1_tmp q⟫.children ∧
            (insertSingleNode qt1 q).time = (insertSingleNode qt1_tmp q).time := by
          simp [insertSingleNode, qt1_tmp]
        let qt2 := ⟪insertSingleNode qt1 q⟫
        let qt2_tmp := ⟪insertSingleNode qt1_tmp q⟫
        have hqt2_eq : { qt2 with stored := insert q qt2.stored } =
            { qt2_tmp with stored := insert q qt.stored } := by
          have hst : qt2.stored = qt.stored := by
            have : qt2.stored = qt1.stored := by simp [qt2, insertSingleNode]
            exact this.trans h1.2.2.1
          rw [hst]
          rcases hins_same_ret with ⟨h_t, h_p, h_c, _⟩
          change qt2.tree = qt2_tmp.tree at h_t
          change qt2.parent = qt2_tmp.parent at h_p
          change qt2.children = qt2_tmp.children at h_c
          rcases hq2 : qt2 with ⟨t1, s1, p1, c1⟩
          rcases hq2t : qt2_tmp with ⟨t2, s2, p2, c2⟩
          rw [hq2, hq2t] at h_t h_p h_c
          simp only at h_t h_p h_c
          subst h_t h_p h_c
          rfl
        have hret :
            ⟪qt.insertSquare q⟫ = ({ qt2_tmp with stored := insert q qt.stored }, [w, q]) := by
          rw [← hqt2_eq]
          simp only [DynQuadtree.insertSquare, avlContainsTime_ret, avlSuccTime_ret, ret_bind,
            hcb, Bool.false_eq_true, ↓reduceIte, hpred, Option.getD_some]
          change ⟪insertSquareBranch qt w q (AVLTree.contains w qt.tree || decide (w = q))⟫ = _
          simp [insertSquareBranch, hcond, qt1, qt2]
        -- Crucial branching fact: `w` has `≥ 2` children in `qt2_tmp` (`q` and `c` on path to `y`)!
        have hw_two_ch : 2 ≤ (qt2_tmp.children w).length := by
          rcases hw_witness with ⟨y, hyV, hwy_eq, _⟩
          have hwy_pre : w.toPath <+: y.toPath := hwy_eq ▸ CanonicalSquare.lca_isPrefix_left y q
          have hwy_ne : w ≠ y := fun h ↦ hwV (h ▸ hyV)
          obtain ⟨c, hcV, hwc_pre, _, hwc_ne, hc_par_pre⟩ :=
            hqt.exists_shallowest_strict_desc hyV hwy_pre hwy_ne
          have hc0 : c ≠ CanonicalSquare.root := by
            rintro rfl
            have hlen := hwc_pre.length_le
            simp only [CanonicalSquare.toPath_root, List.length_nil,
              CanonicalSquare.toPath_length] at hlen
            exact hwc_ne (CanonicalSquare.toPath_injective
              (List.IsPrefix.eq_of_length hwc_pre (by simp [CanonicalSquare.toPath_length]; omega)))
          obtain ⟨par_c, hpar_cV, hpar_c_eq, _, hpar_c_pre, hpar_c_max⟩ := hqt.parent_spec c hcV hc0
          obtain ⟨hpV, hpw_pre, hpmax, _⟩ := qt.pointLocation_spec hqt w
          let p := ⟪qt.pointLocation w⟫
          have hpar_pre_p : par_c.toPath <+: p.toPath :=
            hpmax par_c hpar_cV (hc_par_pre par_c hpar_cV hpar_c_eq)
          have hp_ne_c : p ≠ c := by
            intro h; subst h
            have := List.IsPrefix.eq_of_length hpw_pre
              (le_antisymm hpw_pre.length_le hwc_pre.length_le)
            exact hwc_ne (CanonicalSquare.toPath_injective this).symm
          have hp_pre_par : p.toPath <+: par_c.toPath :=
            hpar_c_max p hpV hp_ne_c (hpw_pre.trans hwc_pre)
          have hpar_eq_p : par_c = p := CanonicalSquare.toPath_injective
            (List.IsPrefix.eq_of_length hpar_pre_p
              (le_antisymm hpar_pre_p.length_le hp_pre_par.length_le))
          have hc_in_qt1 : c ∈ qt1_tmp.children w := by
            change c ∈ qt1.children w
            dsimp only [qt1]
            rw [h1.2.2.2.2.2.2.2.2.2.2.2.1]
            exact List.mem_filter.mpr ⟨(hqt.children_iff p hpV c).mpr ⟨hcV, hpar_eq_p ▸ hpar_c_eq⟩,
              (dynIsPrefixBool_eq_true w c).mpr hwc_pre⟩
          -- Now show `⟪qt1_tmp.pointLocation q⟫ = w`!
          obtain ⟨hpqV, hpq_pre, hpq_max, _⟩ := qt1_tmp.pointLocation_spec hqt1_tmp_val q
          let pq := ⟪qt1_tmp.pointLocation q⟫
          have hw_in_qt1 : w ∈ qt1_tmp.tree.elements := by
            change w ∈ qt1.tree.elements
            dsimp only [qt1]
            rw [h1.2.1]
            exact Finset.mem_insert_self _ _
          have hw_pre_pq : w.toPath <+: pq.toPath := hpq_max w hw_in_qt1 hw_pre_q
          have hpq_pre_w : pq.toPath <+: w.toPath := by
            change pq ∈ qt1.tree.elements at hpqV
            dsimp only [qt1] at hpqV
            rw [h1.2.1] at hpqV
            rcases Finset.mem_insert.mp hpqV with hpqw | hpq_old
            · rw [hpqw]
            · have hpq_lt_q : pq < q := CanonicalSquare.lt_of_strict_prefix hpq_pre
                (fun h ↦ hqV (h ▸ hpq_old))
              have hpq_le_pred : pq ≤ pred := hpred_spec.2 pq ⟨hpq_old, hpq_lt_q⟩
              have hpq_pre_pred : pq.toPath <+: pred.toPath :=
                CanonicalSquare.isPrefix_of_le_of_le hpq_le_pred hpred_spec.1.2.le
                  (List.prefix_refl _) hpq_pre
              exact (CanonicalSquare.isPrefix_lca_iff.mpr ⟨hpq_pre_pred, hpq_pre⟩).trans hw1_pre_w
          have hpq_eq_w : pq = w := CanonicalSquare.toPath_injective
            (List.IsPrefix.eq_of_length hpq_pre_w
              (le_antisymm hpq_pre_w.length_le hw_pre_pq.length_le))
          -- Show `c` is NOT prefixed by `q` (else `q.toPath <+: c.toPath` implies `w = q`)!
          have hnot_q_pre_c : ¬ (q.toPath <+: c.toPath) := by
            intro hqc
            have hq_lt_c : q < c := CanonicalSquare.lt_of_strict_prefix hqc (fun h ↦ hqV (h ▸ hcV))
            have hc_in_s : c ∈ (qt.tree.elements).filter (q < ·) :=
              Finset.mem_filter.mpr ⟨hcV, hq_lt_c⟩
            cases hso : AVLTree.successor q qt.tree with
            | none =>
              rw [hso] at hsucc_spec; simp only [LeastResult] at hsucc_spec
              rw [hsucc_spec] at hc_in_s; exact (Finset.notMem_empty _ hc_in_s).elim
            | some s =>
              rw [hso] at hsucc_spec; simp only [LeastResult, Finset.mem_filter] at hsucc_spec
              have hq_pre_s : q.toPath <+: s.toPath :=
                CanonicalSquare.isPrefix_of_le_of_le hsucc_spec.1.2.le
                  (hsucc_spec.2 c ⟨hcV, hq_lt_c⟩) (List.prefix_refl _) hqc
              have hqs_eq_q : q.lca s = q := CanonicalSquare.toPath_injective
                (List.IsPrefix.eq_of_length (CanonicalSquare.lca_isPrefix_left q s)
                  (le_antisymm (CanonicalSquare.lca_isPrefix_left q s).length_le
                    (CanonicalSquare.isPrefix_lca_iff.mpr
                      ⟨List.prefix_refl _, hq_pre_s⟩).length_le))
              have hcmp : w₁.level ≤ (q.lca s).level := by
                rw [hqs_eq_q]
                have := (CanonicalSquare.lca_isPrefix_right pred q).length_le
                simp only [CanonicalSquare.toPath_length] at this; exact this
              have hw_eq_q : w = q := by
                dsimp only [w]
                rw [hso]
                simp only [hcmp, ↓reduceIte]
                exact hqs_eq_q
              exact hwq hw_eq_q
          -- Both `q` and `c` belong to `qt2_tmp.children w` with `q ≠ c`!
          have hq_in_ch : q ∈ qt2_tmp.children w := by
            refine (h2.2.2.2.2.2.2.2.1 w
              (by rw [h2.2.1]; exact Finset.mem_insert_of_mem hw_in_qt1) q).mpr ?_
            exact ⟨by rw [h2.2.1]; exact Finset.mem_insert_self _ _,
              hpq_eq_w ▸ h2.2.2.2.2.2.2.2.2.2.2.1⟩
          have hc_in_ch : c ∈ qt2_tmp.children w := by
            have hpar_c_qt2 : qt2_tmp.parent c = some w := by
              have hpar_c_qt1 : qt1_tmp.parent c = some w :=
                ((hqt1_tmp_val.children_iff w hw_in_qt1 c).mp hc_in_qt1).2
              have hc_not_moved : c ∉ qt2_tmp.children q := by
                dsimp only [qt2_tmp]
                rw [h2.2.2.2.2.2.2.2.2.2.2.2.1]
                intro hmem
                exact hnot_q_pre_c ((dynIsPrefixBool_eq_true q c).mp (List.mem_filter.mp hmem).2)
              have hc_ne_q : c ≠ q := fun h ↦ hqV (h ▸ hcV)
              have hc_mem_or : c ∈ qt2_tmp.children q ∨ qt2_tmp.parent c = qt1_tmp.parent c := by
                simp only [qt2_tmp, insertSingleNode, ret_bind, ret_pure]
                split_ifs with h1' h2'
                · exact (hc_ne_q h1').elim
                · left; simp [h2']
                · right; rfl
              rcases hc_mem_or with hm | heq
              · exact (hc_not_moved hm).elim
              · exact heq.trans hpar_c_qt1
            have hc_in_qt2 : c ∈ qt2_tmp.tree.elements := by
              dsimp only [qt2_tmp]; rw [h2.2.1]; change c ∈ insert q qt1.tree.elements
              dsimp only [qt1]; rw [h1.2.1]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hcV)
            exact (h2.2.2.2.2.2.2.2.1 w
              (by rw [h2.2.1]; exact Finset.mem_insert_of_mem hw_in_qt1) c).mpr ⟨hc_in_qt2,
              hpar_c_qt2⟩
          have hqc_ne : q ≠ c := fun h ↦ hqV (h ▸ hcV)
          have hsub_pair : ({q, c} : Finset CanonicalSquare) ⊆ (qt2_tmp.children w).toFinset := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> simp [hq_in_ch, hc_in_ch]
          have hcard2 := Finset.card_le_card hsub_pair
          rw [Finset.card_pair hqc_ne,
            List.toFinset_card_of_nodup (h2.2.2.2.2.2.2.1 w)] at hcard2
          exact hcard2
        rw [hret]
        dsimp only
        have hV2_eq : qt2_tmp.tree.elements = insert q (insert w qt.tree.elements) := by
          dsimp only [qt2_tmp]; rw [h2.2.1]; change insert q qt1.tree.elements = _
          dsimp only [qt1]; rw [h1.2.1]
        refine ⟨?_, rfl,
          by rw [hV2_eq]; exact (Finset.subset_insert w _).trans (Finset.subset_insert q _),
          by rw [hV2_eq]; exact Finset.mem_insert_self _ _,
          List.nodup_cons.mpr ⟨by simp [hwq], List.nodup_singleton _⟩, by simp, ?_, ?_⟩
        · refine ⟨h2.1,
            by rw [hV2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hqt.root_mem),
            ?_, ?_, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
            h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2.1, ?_⟩
          · rw [hV2_eq]
            exact Finset.insert_subset (Finset.mem_insert_self _ _)
              (hqt.stored_sub.trans
                ((Finset.subset_insert w _).trans (Finset.subset_insert q _)))
          · dsimp only [qt2_tmp]; rw [h2.2.1]; exact hlca_wq
          · intro v hvV hv0 hvns
            rw [hV2_eq] at hvV
            rcases Finset.mem_insert.mp hvV with rfl | hv1
            · exact (hvns (Finset.mem_insert_self _ _)).elim
            · rcases Finset.mem_insert.mp hv1 with rfl | hv_old
              · exact hw_two_ch
              · have hv_ns_old : v ∉ qt.stored := fun h ↦ hvns (Finset.mem_insert_of_mem h)
                have hv_in_qt1 : v ∈ qt1_tmp.tree.elements := by
                  change v ∈ qt1.tree.elements; dsimp only [qt1]; rw [h1.2.1]
                  exact Finset.mem_insert_of_mem hv_old
                have hlen1 := h1.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_old
                have hlen2 := h2.2.2.2.2.2.2.2.2.2.2.2.2.1 v hv_in_qt1
                exact le_trans (hqt.nonStored_branching v hv_old hv0 hv_ns_old)
                  (le_trans hlen1 hlen2)
        · intro v
          simp only [List.mem_cons, List.not_mem_nil, or_false, hV2_eq, Finset.mem_insert]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), hwV⟩
            · exact ⟨Or.inl rfl, hqV⟩
          · rintro ⟨rfl | rfl | hvV, hnv⟩
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact (hnv hvV).elim
        · have ht1 := h1.2.2.2.2.2.2.2.2.2.2.2.2.2
          have ht2 := h2.2.2.2.2.2.2.2.2.2.2.2.2.2
          have hcard1 : qt1_tmp.tree.elements.card = qt.tree.elements.card + 1 := by
            change qt1.tree.elements.card = _; dsimp only [qt1]
            rw [h1.2.1, Finset.card_insert_of_notMem hwV]
          have hlog2 : Nat.log 2 (qt1_tmp.tree.elements.card + 1) =
              Nat.log 2 (qt.tree.elements.card + 2) := by rw [hcard1]
          rw [hlog2] at ht2
          have htime_eq : (qt.insertSquare q).time =
              (avlContainsTime q qt.tree).time + (avlPredLT q qt.tree).time +
              (avlSuccTime q qt.tree).time + (avlContainsTime w qt.tree).time +
              (insertSingleNode qt w).time + (insertSingleNode qt1 q).time := by
            have hcont_ret : ⟪avlContainsTime q qt.tree⟫ = false := by simp [hcb]
            have hsucc_ret : ⟪avlSuccTime q qt.tree⟫ = AVLTree.successor q qt.tree := by
              simp
            have hw_ret : ⟪avlContainsTime w qt.tree⟫ = AVLTree.contains w qt.tree := by
              simp
            have hbr : (insertSquareBranch qt w q
                (AVLTree.contains w qt.tree || decide (w = q))).time =
                (insertSingleNode qt w).time + (insertSingleNode qt1 q).time := by
              simp [insertSquareBranch, hcond, qt1]
            unfold DynQuadtree.insertSquare
            simp only [time_bind, hcont_ret, Bool.false_eq_true, ↓reduceIte, hpred,
              Option.getD_some, hsucc_ret]
            change _ + (_ + (_ + ((avlContainsTime w qt.tree).time +
              (insertSquareBranch qt w q
                (⟪avlContainsTime w qt.tree⟫ || decide (w = q))).time))) = _
            rw [hw_ret, hbr]
            omega
          rw [htime_eq, hins_same_ret.2.2.2]
          simp only [avlContainsTime_time, avlSuccTime_time]
          omega

end Papers.arxiv_2211_07039
