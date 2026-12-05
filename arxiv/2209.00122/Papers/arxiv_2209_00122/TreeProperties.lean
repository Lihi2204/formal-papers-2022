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

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2209_00122.Defs

import Mathlib.Tactic.Basic

/-!
# Classification-Tree Invariants, Myhill–Nerode Bounds, and `updateTree`

This module proves the separating-invariant, Myhill–Nerode cardinality, Appendix A tree-operation,
and `updateTree` theorems for Ferreira, van Heerdt, and Silva, *Tree-Based Adaptive Model Learning*
(`arXiv:2209.00122`, Sections 2.1, 3.1, and Appendix A).

## Main results

* `ClassificationTree.IsSeparating.nodupLeaves`: every separating classification tree has pairwise
  distinct leaf access sequences.
* `ClassificationTree.IsSeparating.numLeaves_le_card_leftQuotient` and
  `ClassificationTree.IsSeparating.numLeaves_le_card_nerodeQuotient`: in a separating tree, distinct
  leaves lie in distinct Myhill–Nerode equivalence classes, so `numLeaves` cannot exceed the number
  of Myhill–Nerode classes (Section 3.1, `main.tex:373`).
* `ClassificationTree.NodupLeaves.split_eq_replaceLeaf`,
  `ClassificationTree.NodupLeaves.removeLeaf_eq_removeLeafPaper_of_parent_ne_root`, and
  `ClassificationTree.NodupLeaves.sift_ne_at_lca`: Appendix A specifications for `parent`,
  `outcome`, `setChild`, `split`, `removeLeaf`, and `lca`.
* `ClassificationTree.IsValidTree.updateTree_spec`: for any valid classification tree (satisfying
  both the separating invariant and root classifier `[]`) and any counterexample `c`, repaired
  `updateTree` preserves validity and increases `numLeaves` by `1` (Section 3.1, `main.tex:374`).
-/

public section

namespace Papers.arxiv_2209_00122

universe u

namespace ClassificationTree

variable {α : Type u}

section SeparatingAndMyhillNerode

/-- Left and right leaf labels of a separating internal node are disjoint. -/
theorem IsSeparating.disjoint_leafLabels {e : List α} {l r : ClassificationTree α}
    {L : Language α} (h : (node e l r).IsSeparating L) :
    List.Disjoint l.leafLabels r.leafLabels := by
  intro s hsl hsr
  exact h.1 s hsl (h.2.1 s hsr)

/-- Every separating classification tree has pairwise distinct leaf access sequences. -/
theorem IsSeparating.nodupLeaves {t : ClassificationTree α} {L : Language α}
    (h : t.IsSeparating L) : t.NodupLeaves := by
  induction t with
  | leaf s => exact nodupLeaves_leaf s
  | node e l r ihl ihr =>
    refine List.nodup_append.mpr ⟨ihl h.2.2.1, ihr h.2.2.2, ?_⟩
    intro a ha b hb hEq
    exact h.disjoint_leafLabels (hEq ▸ ha) hb

/-- Any two distinct leaf labels in a separating tree have distinct left quotients in `L`. -/
theorem IsSeparating.leftQuotient_ne_of_ne {t : ClassificationTree α} {L : Language α}
    (h : t.IsSeparating L) {s₁ s₂ : List α} (h₁ : s₁ ∈ t.leafLabels) (h₂ : s₂ ∈ t.leafLabels)
    (hne : s₁ ≠ s₂) : L.leftQuotient s₁ ≠ L.leftQuotient s₂ := by
  induction t with
  | leaf s =>
    simp only [leafLabels_leaf, List.mem_singleton] at h₁ h₂
    exact False.elim (hne (h₁.trans h₂.symm))
  | node e l r ihl ihr =>
    simp only [leafLabels_node, List.mem_append] at h₁ h₂
    rcases h₁ with h₁l | h₁r <;> rcases h₂ with h₂l | h₂r
    · exact ihl h.2.2.1 h₁l h₂l
    · intro hEq
      have hmem : e ∈ L.leftQuotient s₂ := (Language.mem_leftQuotient s₂ e).mpr (h.2.1 s₂ h₂r)
      rw [← hEq, Language.mem_leftQuotient] at hmem
      exact h.1 s₁ h₁l hmem
    · intro hEq
      have hmem : e ∈ L.leftQuotient s₁ := (Language.mem_leftQuotient s₁ e).mpr (h.2.1 s₁ h₁r)
      rw [hEq, Language.mem_leftQuotient] at hmem
      exact h.1 s₂ h₂l hmem
    · exact ihr h.2.2.2 h₁r h₂r

/-- The left-quotient map is injective on the leaves of a separating tree. -/
theorem IsSeparating.injective_leftQuotient [DecidableEq α] {t : ClassificationTree α}
    {L : Language α} (h : t.IsSeparating L) :
    Function.Injective (fun q : { x // x ∈ t.leaves } =>
      (⟨L.leftQuotient q.val.label, ⟨q.val.label, rfl⟩⟩ : Set.range L.leftQuotient)) := by
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
  obtain ⟨s₁, hs₁, rfl⟩ := (mem_leaves_iff_exists_leaf t x₁).mp hx₁
  obtain ⟨s₂, hs₂, rfl⟩ := (mem_leaves_iff_exists_leaf t x₂).mp hx₂
  have hval : L.leftQuotient s₁ = L.leftQuotient s₂ := congrArg Subtype.val hEq
  by_contra hne
  have hsne : s₁ ≠ s₂ := fun h' => hne (Subtype.ext (congrArg leaf h'))
  exact h.leftQuotient_ne_of_ne hs₁ hs₂ hsne hval

/-- In a separating tree for a regular language `L`, the number of leaves is at most the number of
Myhill–Nerode equivalence classes `Nat.card (Set.range L.leftQuotient)` (Section 3.1,
`main.tex:373`). -/
theorem IsSeparating.numLeaves_le_card_leftQuotient {t : ClassificationTree α} {L : Language α}
    (h : t.IsSeparating L) (hL : L.IsRegular) :
    t.numLeaves ≤ Nat.card (Set.range L.leftQuotient) := by
  classical
  have hfin : Finite (Set.range L.leftQuotient) := hL.finite_range_leftQuotient.to_subtype
  have hle := Nat.card_le_card_of_injective _ h.injective_leftQuotient
  rw [Nat.card_coe_set_eq] at hle
  simpa [Finset.coe_sort_coe, h.nodupLeaves.card_leaves] using hle

/-- In a separating tree for the language of any finite-state DFA `M`, the number of leaves is at
most the number of states of `M` (Section 3.1, `main.tex:373`). -/
theorem IsSeparating.numLeaves_le_card_states {t : ClassificationTree α} {σ : Type*} [Fintype σ]
    {M : DFA α σ} (h : t.IsSeparating M.accepts) :
    t.numLeaves ≤ Fintype.card σ := by
  classical
  have hinj : Function.Injective (fun q : { x // x ∈ t.leaves } => M.eval q.val.label) := by
    rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hEq
    obtain ⟨s₁, hs₁, rfl⟩ := (mem_leaves_iff_exists_leaf t x₁).mp hx₁
    obtain ⟨s₂, hs₂, rfl⟩ := (mem_leaves_iff_exists_leaf t x₂).mp hx₂
    dsimp only [label_leaf] at hEq
    by_contra hne
    have hsne : s₁ ≠ s₂ := fun h' => hne (Subtype.ext (congrArg leaf h'))
    apply h.leftQuotient_ne_of_ne hs₁ hs₂ hsne
    rw [Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply, hEq]
  have hle := Fintype.card_le_of_injective _ hinj
  simpa [Fintype.card_coe, h.nodupLeaves.card_leaves] using hle

/-- Every pair of distinct leaf access sequences in a separating tree is inequivalent under
`Cslib`'s `Language.NerodeCongruence` (Section 3.1, `main.tex:373`). -/
theorem IsSeparating.pairwise_not_nerode {β : Type} {t : ClassificationTree β} {L : Language β}
    (h : t.IsSeparating L) :
    ({ s : List β | s ∈ t.leafLabels }).Pairwise (fun x y => ¬ L.NerodeCongruence.r x y) := by
  intro x hx y hy hne hrel
  apply h.leftQuotient_ne_of_ne hx hy hne
  ext z
  simp only [Language.mem_leftQuotient]
  exact hrel z

/-- In a separating tree for a regular language `L`, the number of leaves is at most
`Nat.card L.NerodeQuotient`, proved directly via `Cslib`'s `Language.dfa_num_state_ge`
(Section 3.1, `main.tex:373`). -/
theorem IsSeparating.numLeaves_le_card_nerodeQuotient {β : Type} {t : ClassificationTree β}
    {L : Language β} (h : t.IsSeparating L) (hL : L.IsRegular) :
    t.numLeaves ≤ Nat.card L.NerodeQuotient := by
  classical
  have : Finite L.NerodeQuotient := hL.finite_nerodeQuotient
  let ws : Set (List β) := { s | s ∈ t.leafLabels }
  have : Finite ws := (List.finite_toSet t.leafLabels).to_subtype
  have hle := Language.dfa_num_state_ge (l := L) (ws := ws) h.pairwise_not_nerode
    (M := L.NerodeCongruenceDA) (Language.nerodeCongruenceDA_language_eq L)
  have hcard : Nat.card ws = t.numLeaves := by
    have hset : ws = ↑t.leafLabels.toFinset := by
      ext s
      simp [ws]
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup h.nodupLeaves, length_leafLabels]
  simpa [hcard] using hle

end SeparatingAndMyhillNerode

section NodupStructure

/-- In a tree with distinct leaves, the left subtree of a node has distinct leaves. -/
theorem NodupLeaves.left {e : List α} {l r : ClassificationTree α}
    (h : (node e l r).NodupLeaves) : l.NodupLeaves :=
  (List.nodup_append.mp h).1

/-- In a tree with distinct leaves, the right subtree of a node has distinct leaves. -/
theorem NodupLeaves.right {e : List α} {l r : ClassificationTree α}
    (h : (node e l r).NodupLeaves) : r.NodupLeaves :=
  (List.nodup_append.mp h).2.1

/-- In a tree with distinct leaves, the left and right leaf sets of a node are disjoint. -/
theorem NodupLeaves.disjoint_leaves [DecidableEq α] {e : List α} {l r : ClassificationTree α}
    (h : (node e l r).NodupLeaves) : Disjoint l.leaves r.leaves := by
  rw [Finset.disjoint_left]
  intro x hxl hxr
  obtain ⟨s, hs₁, rfl⟩ := (mem_leaves_iff_exists_leaf l x).mp hxl
  have hs₂ : s ∈ r.leafLabels := (leaf_mem_leaves_iff r s).mp hxr
  exact (List.nodup_append.mp h).2.2 s hs₁ s hs₂ rfl

/-- In a tree with distinct leaves, the left and right subtree sets of a node are disjoint. -/
theorem NodupLeaves.disjoint_nodes [DecidableEq α] {e : List α} {l r : ClassificationTree α}
    (h : (node e l r).NodupLeaves) : Disjoint l.nodes r.nodes := by
  rw [Finset.disjoint_left]
  intro x hxl hxr
  obtain ⟨y, hy⟩ := x.leaves_nonempty
  have hyl : y ∈ l.leaves := leaves_subset_of_mem_nodes hxl hy
  have hyr : y ∈ r.leaves := leaves_subset_of_mem_nodes hxr hy
  exact Finset.disjoint_left.mp h.disjoint_leaves hyl hyr

/-- In a tree with distinct leaves, the left and right children of a node are distinct. -/
theorem NodupLeaves.left_ne_right {e : List α} {l r : ClassificationTree α}
    (h : (node e l r).NodupLeaves) : l ≠ r := by
  classical
  intro hEq
  exact Finset.disjoint_left.mp h.disjoint_nodes l.self_mem_nodes (hEq ▸ r.self_mem_nodes)

/-- `setChild` is a no-op when `p` does not belong to `t.nodes`. -/
theorem setChild_of_not_mem_nodes [DecidableEq α] {t p : ClassificationTree α} (b : Bool)
    (n : ClassificationTree α) (hp : p ∉ t.nodes) : t.setChild p b n = t := by
  induction t with
  | leaf s => rfl
  | node e l r ihl ihr =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union, not_or] at hp
    have hne : node e l r ≠ p := Ne.symm hp.1
    simp only [setChild_node, hne, ↓reduceIte, ihl hp.2.1, ihr hp.2.2]

/-- `replaceLeaf` is a no-op when `l` does not belong to `t.leaves`. -/
theorem replaceLeaf_of_not_mem_leaves [DecidableEq α] {t l rep : ClassificationTree α}
    (hl : l ∉ t.leaves) : t.replaceLeaf l rep = t := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl
    have hne : leaf s ≠ l := Ne.symm hl
    simp only [replaceLeaf_leaf, hne, ↓reduceIte]
  | node e lt rt ihl ihr =>
    simp only [leaves_node, Finset.mem_union, not_or] at hl
    simp only [replaceLeaf_node, ihl hl.1, ihr hl.2]

/-- `parent` returns `none` when `target` is not in `t.nodes`. -/
theorem parent_of_not_mem_nodes [DecidableEq α] {t target : ClassificationTree α}
    (ht : target ∉ t.nodes) : t.parent target = none := by
  induction t with
  | leaf s => rfl
  | node e l r ihl ihr =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union, not_or] at ht
    have hnl : target ≠ l := fun hEq => ht.2.1 (hEq ▸ l.self_mem_nodes)
    have hnr : target ≠ r := fun hEq => ht.2.2 (hEq ▸ r.self_mem_nodes)
    simp only [parent_node, hnl, hnr, or_self, ↓reduceIte, ihl ht.2.1, ihr ht.2.2, Option.or_none]

/-- `parent` returns `none` for the root itself. -/
theorem parent_self [DecidableEq α] (t : ClassificationTree α) : t.parent t = none := by
  cases t with
  | leaf _ => rfl
  | node e l r =>
    have hnl : node e l r ≠ l := fun hEq =>
      not_mem_nodes_left e l r (by rw [hEq]; exact l.self_mem_nodes)
    have hnr : node e l r ≠ r := fun hEq =>
      not_mem_nodes_right e l r (by rw [hEq]; exact r.self_mem_nodes)
    simp only [parent_node, hnl, hnr, or_self, ↓reduceIte,
      parent_of_not_mem_nodes (not_mem_nodes_left e l r),
      parent_of_not_mem_nodes (not_mem_nodes_right e l r), Option.or_none]

/-- If `parent t x = some p`, then `p ∈ t.nodes` and `x` is a child of `p`. -/
theorem parent_mem_nodes_and_child [DecidableEq α] {t x p : ClassificationTree α}
    (hp : t.parent x = some p) : p ∈ t.nodes ∧ x ∈ p.children := by
  induction t with
  | leaf _ => simp [parent_leaf] at hp
  | node e l r ihl ihr =>
    simp only [parent_node] at hp
    split_ifs at hp with h
    · cases hp
      refine ⟨self_mem_nodes _, ?_⟩
      simp only [children_node, Finset.mem_insert, Finset.mem_singleton]
      exact h
    · cases hl : l.parent x with
      | some pl =>
        rw [hl, Option.some_or] at hp
        cases hp
        obtain ⟨hm, hc⟩ := ihl hl
        exact ⟨by simp [nodes_node, hm], hc⟩
      | none =>
        rw [hl, Option.none_or] at hp
        obtain ⟨hm, hc⟩ := ihr hp
        exact ⟨by simp [nodes_node, hm], hc⟩

/-- Every proper subtree `x ∈ t.nodes` (`x ≠ t`) has a parent in `t`. -/
theorem exists_parent_of_mem_nodes [DecidableEq α] {t x : ClassificationTree α}
    (hx : x ∈ t.nodes) (hne : x ≠ t) : ∃ p, t.parent x = some p := by
  induction t with
  | leaf s =>
    simp only [nodes_leaf, Finset.mem_singleton] at hx
    exact False.elim (hne hx)
  | node e l r ihl ihr =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hxl | hxr
    · exact False.elim (hne rfl)
    · simp only [parent_node]
      by_cases hch : x = l ∨ x = r
      · exact ⟨node e l r, by simp [hch]⟩
      · simp only [hch, ↓reduceIte]
        obtain ⟨p, hp⟩ := ihl hxl (fun h => hch (Or.inl h))
        exact ⟨p, by rw [hp, Option.some_or]⟩
    · simp only [parent_node]
      by_cases hch : x = l ∨ x = r
      · exact ⟨node e l r, by simp [hch]⟩
      · simp only [hch, ↓reduceIte]
        cases hl : l.parent x with
        | some p => exact ⟨p, by rw [Option.some_or]⟩
        | none =>
          obtain ⟨p, hp⟩ := ihr hxr (fun h => hch (Or.inr h))
          exact ⟨p, by rw [Option.none_or, hp]⟩

/-- For a tree with distinct leaves, `parent` and `outcome` on a proper leaf uniquely locate it so
that `setChild` coincides with structural `replaceLeaf`. -/
theorem NodupLeaves.setChild_parent_outcome_eq_replaceLeaf [DecidableEq α]
    {t l rep : ClassificationTree α} (hnd : t.NodupLeaves) (hl : l ∈ t.leaves) (hne : l ≠ t) :
    ∃ p b, t.parent l = some p ∧ t.outcome l = some b ∧
      t.setChild p b rep = t.replaceLeaf l rep := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl
    exact False.elim (hne hl)
  | node e lt rt ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    have hdisjN := hnd.disjoint_nodes
    simp only [leaves_node, Finset.mem_union] at hl
    rcases hl with hll | hlr
    · have hl_not_r : l ∉ rt.leaves := Finset.disjoint_left.mp hdisj hll
      have hl_not_rN : l ∉ rt.nodes := fun h =>
        Finset.disjoint_left.mp hdisjN (leaves_subset_nodes lt hll) h
      by_cases hEq : l = lt
      · subst hEq
        have hlr_ne : l ≠ rt := hnd.left_ne_right
        refine ⟨node e l rt, false, ?_, ?_, ?_⟩
        · simp [parent_node]
        · simp only [outcome_of_ne hne, parent_node, true_or, ↓reduceIte, child_node_true,
            decide_eq_false hlr_ne.symm]
        · obtain ⟨s, rfl⟩ := exists_leaf_of_mem_leaves hll
          simp only [setChild_node, ↓reduceIte, Bool.false_eq_true, replaceLeaf_node,
            replaceLeaf_leaf, replaceLeaf_of_not_mem_leaves hl_not_r]
      · obtain ⟨p, b, hp, hout, hsc⟩ := ihl hnd.left hll hEq
        have hlr_ne : l ≠ rt := fun h => hl_not_rN (h ▸ rt.self_mem_nodes)
        have hp_mem : p ∈ lt.nodes := (parent_mem_nodes_and_child hp).1
        have hp_ne_root : node e lt rt ≠ p := fun h =>
          not_mem_nodes_left e lt rt (h ▸ hp_mem)
        have hp_not_r : p ∉ rt.nodes := Finset.disjoint_left.mp hdisjN hp_mem
        have hnot_or : ¬(l = lt ∨ l = rt) := not_or.mpr ⟨hEq, hlr_ne⟩
        have hp_root : (node e lt rt).parent l = some p := by
          simp only [parent_node, hnot_or, ↓reduceIte, hp, Option.some_or]
        refine ⟨p, b, hp_root, ?_, ?_⟩
        · simp only [outcome_of_ne hne, hp_root]
          simp only [outcome_of_ne hEq, hp] at hout
          exact hout
        · simp only [setChild_node, hp_ne_root, ↓reduceIte, hsc,
            setChild_of_not_mem_nodes b rep hp_not_r,
            replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_r]
    · have hl_not_l : l ∉ lt.leaves := Finset.disjoint_right.mp hdisj hlr
      have hl_not_lN : l ∉ lt.nodes := fun h =>
        Finset.disjoint_right.mp hdisjN (leaves_subset_nodes rt hlr) h
      by_cases hEq : l = rt
      · subst hEq
        refine ⟨node e lt l, true, ?_, ?_, ?_⟩
        · simp [parent_node]
        · simp only [outcome_of_ne hne, parent_node, or_true, ↓reduceIte, child_node_true,
            decide_true]
        · obtain ⟨s, rfl⟩ := exists_leaf_of_mem_leaves hlr
          simp only [setChild_node, ↓reduceIte, replaceLeaf_node, replaceLeaf_leaf,
            replaceLeaf_of_not_mem_leaves hl_not_l]
      · obtain ⟨p, b, hp, hout, hsc⟩ := ihr hnd.right hlr hEq
        have hll_ne : l ≠ lt := fun h => hl_not_lN (h ▸ lt.self_mem_nodes)
        have hp_mem : p ∈ rt.nodes := (parent_mem_nodes_and_child hp).1
        have hp_ne_root : node e lt rt ≠ p := fun h =>
          not_mem_nodes_right e lt rt (h ▸ hp_mem)
        have hp_not_l : p ∉ lt.nodes := Finset.disjoint_right.mp hdisjN hp_mem
        have hnot_or : ¬(l = lt ∨ l = rt) := not_or.mpr ⟨hll_ne, hEq⟩
        have hp_root : (node e lt rt).parent l = some p := by
          simp only [parent_node, hnot_or, ↓reduceIte,
            parent_of_not_mem_nodes hl_not_lN, Option.none_or, hp]
        refine ⟨p, b, hp_root, ?_, ?_⟩
        · simp only [outcome_of_ne hne, hp_root]
          simp only [outcome_of_ne hEq, hp] at hout
          exact hout
        · simp only [setChild_node, hp_ne_root, ↓reduceIte, hsc,
            setChild_of_not_mem_nodes b rep hp_not_l,
            replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_l]

/-- On any tree with distinct leaves, Subroutine A.12 (`split`) coincides with structural
`replaceLeaf` at leaf `l`. -/
theorem NodupLeaves.split_eq_replaceLeaf [DecidableEq α] {t l : ClassificationTree α}
    (hnd : t.NodupLeaves) (hl : l ∈ t.leaves) (w e : List α) (b : Bool) :
    t.split l w e b = t.replaceLeaf l (if b then node e l (leaf w) else node e (leaf w) l) := by
  by_cases hEq : t = l
  · subst hEq
    obtain ⟨s, rfl⟩ := exists_leaf_of_mem_leaves hl
    simp [split_self, replaceLeaf_leaf]
  · obtain ⟨p, ob, hp, hout, hsc⟩ :=
      hnd.setChild_parent_outcome_eq_replaceLeaf hl (Ne.symm hEq)
        (rep := if b then node e l (leaf w) else node e (leaf w) l)
    simp only [split_of_ne hEq, hp, hout]
    exact hsc

/-- `removeLeaf` is a no-op when `l ∉ t.nodes`. -/
theorem removeLeaf_of_not_mem_nodes [DecidableEq α] {t l : ClassificationTree α}
    (hl : l ∉ t.nodes) : t.removeLeaf l = t := by
  induction t with
  | leaf s => rfl
  | node e lt rt ihl ihr =>
    simp only [nodes_node, Finset.mem_insert, Finset.mem_union, not_or] at hl
    have hnl : lt ≠ l := fun hEq => hl.2.1 (hEq ▸ lt.self_mem_nodes)
    have hnr : rt ≠ l := fun hEq => hl.2.2 (hEq ▸ rt.self_mem_nodes)
    simp only [removeLeaf_node, hnl, hnr, ↓reduceIte, ihl hl.2.1, ihr hl.2.2]

/-- `removeLeaf` on a leaf `leaf s` is a no-op when `leaf s ∉ t.leaves`. -/
theorem removeLeaf_leaf_of_not_mem_leaves [DecidableEq α] {t : ClassificationTree α} {s : List α}
    (hl : leaf s ∉ t.leaves) : t.removeLeaf (leaf s) = t := by
  apply removeLeaf_of_not_mem_nodes
  intro hmem
  exact hl (leaves_subset_of_mem_nodes hmem (by simp))

/-- Repaired `removeLeaf` coincides with Appendix A `removeLeafPaper` whenever the parent of `l` is
strictly below the root of `t` (Subroutine A.10, `alg:removeleaf`, `main.tex:660-668`). -/
theorem NodupLeaves.removeLeaf_eq_removeLeafPaper_of_parent_ne_root [DecidableEq α]
    {t l nd : ClassificationTree α} (hnd : t.NodupLeaves) (hl : l ∈ t.leaves)
    (hpar : t.parent l = some nd) (hne : nd ≠ t) :
    t.removeLeaf l = t.removeLeafPaper l := by
  induction t with
  | leaf _ => simp [parent_leaf] at hpar
  | node e lt rt ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    have hdisjN := hnd.disjoint_nodes
    obtain ⟨sl, hsl⟩ := exists_leaf_of_mem_leaves hl
    have hne_l_root : l ≠ node e lt rt := by rw [hsl]; simp
    simp only [leaves_node, Finset.mem_union] at hl
    rcases hl with hll | hlr
    · have hl_not_r : l ∉ rt.leaves := Finset.disjoint_left.mp hdisj hll
      have hl_not_rN : l ∉ rt.nodes := fun h =>
        Finset.disjoint_left.mp hdisjN (leaves_subset_nodes lt hll) h
      have hnl : l ≠ lt := fun h => by
        have hp : (node e lt rt).parent l = some (node e lt rt) := by simp [parent_node, h]
        rw [hp] at hpar
        cases hpar
        exact hne rfl
      have hnr : l ≠ rt := fun h => hl_not_rN (h ▸ rt.self_mem_nodes)
      have hnot_or : ¬(l = lt ∨ l = rt) := not_or.mpr ⟨hnl, hnr⟩
      have hpar_l : lt.parent l = some nd := by
        simp only [parent_node, hnot_or, ↓reduceIte] at hpar
        cases hlp : lt.parent l with
        | some p =>
          rw [hlp, Option.some_or] at hpar
          exact hpar
        | none =>
          rw [hlp, Option.none_or, parent_of_not_mem_nodes hl_not_rN] at hpar
          cases hpar
      have hnd_mem : nd ∈ lt.nodes := (parent_mem_nodes_and_child hpar_l).1
      have hnd_not_r : nd ∉ rt.nodes := Finset.disjoint_left.mp hdisjN hnd_mem
      have hnd_ne_r : nd ≠ rt := fun h => hnd_not_r (h ▸ rt.self_mem_nodes)
      have hout_l : (node e lt rt).outcome l = lt.outcome l := by
        simp only [outcome_of_ne hne_l_root, outcome_of_ne hnl, hpar, hpar_l]
      by_cases hnd_eq : nd = lt
      · subst hnd_eq
        cases hlt_eq : nd with
        | leaf _ =>
          rw [hlt_eq] at hpar_l
          simp [parent_leaf] at hpar_l
        | node e' ll lr =>
          rw [hlt_eq] at hnd hpar hpar_l hout_l hne hnl hnd_ne_r
          have hll_ne_lr : ll ≠ lr := hnd.left.left_ne_right
          simp only [removeLeaf_node, hnl.symm, hnr.symm, ↓reduceIte,
            removeLeaf_of_not_mem_nodes hl_not_rN]
          by_cases hll_eq : l = ll
          · subst hll_eq
            have hout_val : (node e' l lr).outcome l = some false := by
              simp only [outcome_of_ne hnl, parent_node, true_or, ↓reduceIte, child_node_true,
                decide_eq_false hll_ne_lr.symm]
            have hpar_nd : (node e (node e' l lr) rt).parent (node e' l lr) =
                some (node e (node e' l lr) rt) := by
              simp [parent_node]
            have hout_nd : (node e (node e' l lr) rt).outcome (node e' l lr) = some false := by
              simp only [outcome_of_ne hne, hpar_nd, child_node_true,
                decide_eq_false hnd_ne_r.symm]
            simp only [removeLeafPaper_eq_match, hpar, hout_l, hout_val, Bool.not_false,
              child_node_true, hpar_nd, hout_nd, setChild_node, ↓reduceIte, Bool.false_eq_true]
          · have hlr_eq : l = lr := by
              simp only [parent_node] at hpar_l
              split_ifs at hpar_l with hc
              · exact hc.resolve_left hll_eq
              · exfalso
                cases h1 : ll.parent l with
                | some p =>
                  rw [h1, Option.some_or] at hpar_l
                  cases hpar_l
                  exact not_mem_nodes_left e' ll lr (parent_mem_nodes_and_child h1).1
                | none =>
                  rw [h1, Option.none_or] at hpar_l
                  exact not_mem_nodes_right e' ll lr (parent_mem_nodes_and_child hpar_l).1
            subst hlr_eq
            have hout_val : (node e' ll l).outcome l = some true := by
              simp only [outcome_of_ne hnl, parent_node, or_true, ↓reduceIte, child_node_true,
                decide_true]
            have hpar_nd : (node e (node e' ll l) rt).parent (node e' ll l) =
                some (node e (node e' ll l) rt) := by
              simp [parent_node]
            have hout_nd : (node e (node e' ll l) rt).outcome (node e' ll l) = some false := by
              simp only [outcome_of_ne hne, hpar_nd, child_node_true,
                decide_eq_false hnd_ne_r.symm]
            simp only [removeLeafPaper_eq_match, hpar, hout_l, hout_val, Bool.not_true,
              child_node_false, hpar_nd, hout_nd, setChild_node, ↓reduceIte, Bool.false_eq_true,
              hll_ne_lr]
      · have ih := ihl hnd.left hll hpar_l hnd_eq
        simp only [removeLeaf_node, hnl.symm, hnr.symm, ↓reduceIte,
          removeLeaf_of_not_mem_nodes hl_not_rN, ih]
        obtain ⟨gp, hgp⟩ := exists_parent_of_mem_nodes hnd_mem hnd_eq
        have hgp_mem : gp ∈ lt.nodes := (parent_mem_nodes_and_child hgp).1
        have hgp_not_r : gp ∉ rt.nodes := Finset.disjoint_left.mp hdisjN hgp_mem
        have hgp_ne_root : node e lt rt ≠ gp := fun h =>
          not_mem_nodes_left e lt rt (h ▸ hgp_mem)
        have hnd_not_or : ¬(nd = lt ∨ nd = rt) := not_or.mpr ⟨hnd_eq, hnd_ne_r⟩
        have hpar_nd : (node e lt rt).parent nd = some gp := by
          simp only [parent_node, hnd_not_or, ↓reduceIte, hgp, Option.some_or]
        have hout_nd : (node e lt rt).outcome nd = lt.outcome nd := by
          simp only [outcome_of_ne hne, outcome_of_ne hnd_eq, hpar_nd, hgp]
        simp only [removeLeafPaper_eq_match, hpar, hpar_l, hout_l]
        cases lt.outcome l with
        | none => rfl
        | some b =>
          simp only [hpar_nd, hgp, hout_nd]
          cases nd.child (!b) with
          | none => rfl
          | some sib =>
            cases lt.outcome nd with
            | none => rfl
            | some ob =>
              simp only [setChild_node, hgp_ne_root, ↓reduceIte,
                setChild_of_not_mem_nodes ob sib hgp_not_r]
    · have hl_not_l : l ∉ lt.leaves := Finset.disjoint_right.mp hdisj hlr
      have hl_not_lN : l ∉ lt.nodes := fun h =>
        Finset.disjoint_right.mp hdisjN (leaves_subset_nodes rt hlr) h
      have hnr : l ≠ rt := fun h => by
        have hp : (node e lt rt).parent l = some (node e lt rt) := by simp [parent_node, h]
        rw [hp] at hpar
        cases hpar
        exact hne rfl
      have hnl : l ≠ lt := fun h => hl_not_lN (h ▸ lt.self_mem_nodes)
      have hnot_or : ¬(l = lt ∨ l = rt) := not_or.mpr ⟨hnl, hnr⟩
      have hpar_r : rt.parent l = some nd := by
        simp only [parent_node, hnot_or, ↓reduceIte,
          parent_of_not_mem_nodes hl_not_lN, Option.none_or] at hpar
        exact hpar
      have hnd_mem : nd ∈ rt.nodes := (parent_mem_nodes_and_child hpar_r).1
      have hnd_not_l : nd ∉ lt.nodes := Finset.disjoint_right.mp hdisjN hnd_mem
      have hnd_ne_l : nd ≠ lt := fun h => hnd_not_l (h ▸ lt.self_mem_nodes)
      have hout_r : (node e lt rt).outcome l = rt.outcome l := by
        simp only [outcome_of_ne hne_l_root, outcome_of_ne hnr, hpar, hpar_r]
      by_cases hnd_eq : nd = rt
      · subst hnd_eq
        cases hrt_eq : nd with
        | leaf _ =>
          rw [hrt_eq] at hpar_r
          simp [parent_leaf] at hpar_r
        | node e' rl rr =>
          rw [hrt_eq] at hnd hpar hpar_r hout_r hne hnr hnd_ne_l
          have hrl_ne_rr : rl ≠ rr := hnd.right.left_ne_right
          simp only [removeLeaf_node, hnl.symm, hnr.symm, ↓reduceIte,
            removeLeaf_of_not_mem_nodes hl_not_lN]
          by_cases hrl_eq : l = rl
          · subst hrl_eq
            have hout_val : (node e' l rr).outcome l = some false := by
              simp only [outcome_of_ne hnr, parent_node, true_or, ↓reduceIte, child_node_true,
                decide_eq_false hrl_ne_rr.symm]
            have hpar_nd : (node e lt (node e' l rr)).parent (node e' l rr) =
                some (node e lt (node e' l rr)) := by
              simp [parent_node]
            have hout_nd : (node e lt (node e' l rr)).outcome (node e' l rr) = some true := by
              simp only [outcome_of_ne hne, hpar_nd, child_node_true, decide_true]
            simp only [removeLeafPaper_eq_match, hpar, hout_r, hout_val, Bool.not_false,
              child_node_true, hpar_nd, hout_nd, setChild_node, ↓reduceIte]
          · have hrr_eq : l = rr := by
              simp only [parent_node] at hpar_r
              split_ifs at hpar_r with hc
              · exact hc.resolve_left hrl_eq
              · exfalso
                cases h1 : rl.parent l with
                | some p =>
                  rw [h1, Option.some_or] at hpar_r
                  cases hpar_r
                  exact not_mem_nodes_left e' rl rr (parent_mem_nodes_and_child h1).1
                | none =>
                  rw [h1, Option.none_or] at hpar_r
                  exact not_mem_nodes_right e' rl rr (parent_mem_nodes_and_child hpar_r).1
            subst hrr_eq
            have hout_val : (node e' rl l).outcome l = some true := by
              simp only [outcome_of_ne hnr, parent_node, or_true, ↓reduceIte, child_node_true,
                decide_true]
            have hpar_nd : (node e lt (node e' rl l)).parent (node e' rl l) =
                some (node e lt (node e' rl l)) := by
              simp [parent_node]
            have hout_nd : (node e lt (node e' rl l)).outcome (node e' rl l) = some true := by
              simp only [outcome_of_ne hne, hpar_nd, child_node_true, decide_true]
            simp only [removeLeafPaper_eq_match, hpar, hout_r, hout_val, Bool.not_true,
              child_node_false, hpar_nd, hout_nd, setChild_node, ↓reduceIte, hrl_ne_rr]
      · have ih := ihr hnd.right hlr hpar_r hnd_eq
        simp only [removeLeaf_node, hnl.symm, hnr.symm, ↓reduceIte,
          removeLeaf_of_not_mem_nodes hl_not_lN, ih]
        obtain ⟨gp, hgp⟩ := exists_parent_of_mem_nodes hnd_mem hnd_eq
        have hgp_mem : gp ∈ rt.nodes := (parent_mem_nodes_and_child hgp).1
        have hgp_not_l : gp ∉ lt.nodes := Finset.disjoint_right.mp hdisjN hgp_mem
        have hgp_ne_root : node e lt rt ≠ gp := fun h =>
          not_mem_nodes_right e lt rt (h ▸ hgp_mem)
        have hnd_not_or : ¬(nd = lt ∨ nd = rt) := not_or.mpr ⟨hnd_ne_l, hnd_eq⟩
        have hpar_nd : (node e lt rt).parent nd = some gp := by
          simp only [parent_node, hnd_not_or, ↓reduceIte,
            parent_of_not_mem_nodes hnd_not_l, Option.none_or, hgp]
        have hout_nd : (node e lt rt).outcome nd = rt.outcome nd := by
          simp only [outcome_of_ne hne, outcome_of_ne hnd_eq, hpar_nd, hgp]
        simp only [removeLeafPaper_eq_match, hpar, hpar_r, hout_r]
        cases rt.outcome l with
        | none => rfl
        | some b =>
          simp only [hpar_nd, hgp, hout_nd]
          cases nd.child (!b) with
          | none => rfl
          | some sib =>
            cases rt.outcome nd with
            | none => rfl
            | some ob =>
              simp only [setChild_node, hgp_ne_root, ↓reduceIte,
                setChild_of_not_mem_nodes ob sib hgp_not_l]

/-- Characterization of `lca` on two distinct leaves of a tree with distinct leaves
(Subroutine A.11, `main.tex:670-679`). -/
theorem NodupLeaves.lca_spec [DecidableEq α] {t l₁ l₂ : ClassificationTree α}
    (hnd : t.NodupLeaves) (h₁ : l₁ ∈ t.leaves) (h₂ : l₂ ∈ t.leaves) (hne : l₁ ≠ l₂) :
    ∃ e lt rt, t.lca l₁ l₂ = some (node e lt rt) ∧
      node e lt rt ∈ t.nodes ∧
      ((l₁ ∈ lt.leaves ∧ l₂ ∈ rt.leaves) ∨ (l₁ ∈ rt.leaves ∧ l₂ ∈ lt.leaves)) := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at h₁ h₂
    exact False.elim (hne (h₁.trans h₂.symm))
  | node e l r ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    simp only [leaves_node, Finset.mem_union] at h₁ h₂
    rcases h₁ with h₁l | h₁r <;> rcases h₂ with h₂l | h₂r
    · obtain ⟨e', lf, rt, hlca, hmem, hside⟩ := ihl hnd.left h₁l h₂l
      exact ⟨e', lf, rt, by simp [lca_node, h₁l, h₂l, hlca], by simp [nodes_node, hmem], hside⟩
    · have h₂nl : l₂ ∉ l.leaves := Finset.disjoint_right.mp hdisj h₂r
      have h₁nr : l₁ ∉ r.leaves := Finset.disjoint_left.mp hdisj h₁l
      refine ⟨e, l, r, ?_, self_mem_nodes _, Or.inl ⟨h₁l, h₂r⟩⟩
      simp [lca_node, h₁l, h₂r, h₂nl, h₁nr]
    · have h₁nl : l₁ ∉ l.leaves := Finset.disjoint_right.mp hdisj h₁r
      have h₂nr : l₂ ∉ r.leaves := Finset.disjoint_left.mp hdisj h₂l
      refine ⟨e, l, r, ?_, self_mem_nodes _, Or.inr ⟨h₁r, h₂l⟩⟩
      simp [lca_node, h₁r, h₂l, h₁nl, h₂nr]
    · have h₁nl : l₁ ∉ l.leaves := Finset.disjoint_right.mp hdisj h₁r
      obtain ⟨e', lf, rt, hlca, hmem, hside⟩ := ihr hnd.right h₁r h₂r
      exact ⟨e', lf, rt, by simp [lca_node, h₁nl, h₁r, h₂r, hlca],
        by simp [nodes_node, hmem], hside⟩

/-- If two words sift to distinct leaves in a tree with distinct leaves, then the classifier at
their lowest common ancestor distinguishes them under `mq`. -/
theorem NodupLeaves.sift_ne_at_lca [DecidableEq α] {t : ClassificationTree α}
    (hnd : t.NodupLeaves) (mq : List α → Bool) {w₁ w₂ : List α}
    (hne : t.sift mq w₁ ≠ t.sift mq w₂) :
    ∃ anc, t.lca (t.sift mq w₁) (t.sift mq w₂) = some anc ∧
      mq (w₁ ++ anc.label) ≠ mq (w₂ ++ anc.label) := by
  induction t with
  | leaf s => exact False.elim (hne rfl)
  | node e l r ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    by_cases h1 : mq (w₁ ++ e) = true <;> by_cases h2 : mq (w₂ ++ e) = true
    · simp only [sift_node, h1, h2, ↓reduceIte] at hne ⊢
      have hr1 : r.sift mq w₁ ∈ r.leaves := r.sift_mem_leaves mq w₁
      have hr2 : r.sift mq w₂ ∈ r.leaves := r.sift_mem_leaves mq w₂
      have hnl1 : r.sift mq w₁ ∉ l.leaves := Finset.disjoint_right.mp hdisj hr1
      obtain ⟨anc, hlca, hdiff⟩ := ihr hnd.right hne
      exact ⟨anc, by simp [lca_node, hnl1, hr1, hr2, hlca], hdiff⟩
    · have h2f : mq (w₂ ++ e) = false := Bool.eq_false_iff.mpr h2
      simp only [sift_node, h1, h2f, ↓reduceIte, Bool.false_eq_true]
      have hr1 : r.sift mq w₁ ∈ r.leaves := r.sift_mem_leaves mq w₁
      have hl2 : l.sift mq w₂ ∈ l.leaves := l.sift_mem_leaves mq w₂
      have hnl1 : r.sift mq w₁ ∉ l.leaves := Finset.disjoint_right.mp hdisj hr1
      have hnr2 : l.sift mq w₂ ∉ r.leaves := Finset.disjoint_left.mp hdisj hl2
      refine ⟨node e l r, ?_, ?_⟩
      · simp [lca_node, hr1, hl2, hnl1, hnr2]
      · simp [label_node, h1, h2f]
    · have h1f : mq (w₁ ++ e) = false := Bool.eq_false_iff.mpr h1
      simp only [sift_node, h1f, h2, ↓reduceIte, Bool.false_eq_true]
      have hl1 : l.sift mq w₁ ∈ l.leaves := l.sift_mem_leaves mq w₁
      have hr2 : r.sift mq w₂ ∈ r.leaves := r.sift_mem_leaves mq w₂
      have hnr1 : l.sift mq w₁ ∉ r.leaves := Finset.disjoint_left.mp hdisj hl1
      have hnl2 : r.sift mq w₂ ∉ l.leaves := Finset.disjoint_right.mp hdisj hr2
      refine ⟨node e l r, ?_, ?_⟩
      · simp [lca_node, hl1, hr2, hnr1, hnl2]
      · simp [label_node, h1f, h2]
    · have h1f : mq (w₁ ++ e) = false := Bool.eq_false_iff.mpr h1
      have h2f : mq (w₂ ++ e) = false := Bool.eq_false_iff.mpr h2
      simp only [sift_node, h1f, h2f, ↓reduceIte, Bool.false_eq_true] at hne ⊢
      have hl1 : l.sift mq w₁ ∈ l.leaves := l.sift_mem_leaves mq w₁
      have hl2 : l.sift mq w₂ ∈ l.leaves := l.sift_mem_leaves mq w₂
      obtain ⟨anc, hlca, hdiff⟩ := ihl hnd.left hne
      exact ⟨anc, by simp [lca_node, hl1, hl2, hlca], hdiff⟩

end NodupStructure

section SiftBuildHypUpdate

/-- In a separating tree, every leaf access sequence sifts back to its own leaf. -/
theorem IsSeparating.sift_self [DecidableEq α] {t : ClassificationTree α} {L : Language α}
    {mq : List α → Bool} (hsep : t.IsSeparating L) (hmq : ∀ w, mq w = true ↔ w ∈ L)
    {l : ClassificationTree α} (hl : l ∈ t.leaves) :
    t.sift mq l.label = l := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl
    subst hl
    rfl
  | node e lt rt ihl ihr =>
    simp only [leaves_node, Finset.mem_union] at hl
    rcases hl with hll | hlr
    · obtain ⟨s, hs, rfl⟩ := (mem_leaves_iff_exists_leaf lt l).mp hll
      have hfalse : mq (s ++ e) = false :=
        Bool.eq_false_iff.mpr (fun ht => hsep.1 s hs ((hmq _).mp ht))
      simp only [sift_node, label_leaf, hfalse, Bool.false_eq_true, ↓reduceIte]
      exact ihl hsep.2.2.1 hll
    · obtain ⟨s, hs, rfl⟩ := (mem_leaves_iff_exists_leaf rt l).mp hlr
      have htrue : mq (s ++ e) = true := (hmq _).mpr (hsep.2.1 s hs)
      simp only [sift_node, label_leaf, htrue, ↓reduceIte]
      exact ihr hsep.2.2.2 hlr

/-- A tree with distinct leaves is separating for `L` if and only if every leaf's access sequence
sifts back to itself. -/
theorem NodupLeaves.isSeparating_iff_forall_sift_self [DecidableEq α]
    {t : ClassificationTree α} {L : Language α} {mq : List α → Bool}
    (hnd : t.NodupLeaves) (hmq : ∀ w, mq w = true ↔ w ∈ L) :
    t.IsSeparating L ↔ ∀ l ∈ t.leaves, t.sift mq l.label = l := by
  refine ⟨fun hsep l hl => hsep.sift_self hmq hl, ?_⟩
  induction t with
  | leaf s => intro _; trivial
  | node e lt rt ihl ihr =>
    intro hall
    have hdisj := hnd.disjoint_leaves
    refine ⟨?_, ?_, ihl hnd.left ?_, ihr hnd.right ?_⟩
    · intro s hs
      have hl : leaf s ∈ (node e lt rt).leaves :=
        Finset.mem_union_left _ ((leaf_mem_leaves_iff lt s).mpr hs)
      have hsift := hall (leaf s) hl
      simp only [sift_node, label_leaf] at hsift
      intro hmem
      have htrue : mq (s ++ e) = true := (hmq _).mpr hmem
      simp only [htrue, ↓reduceIte] at hsift
      have hmemR : leaf s ∈ rt.leaves := hsift ▸ rt.sift_mem_leaves mq s
      exact Finset.disjoint_left.mp hdisj ((leaf_mem_leaves_iff lt s).mpr hs) hmemR
    · intro s hs
      have hr : leaf s ∈ (node e lt rt).leaves :=
        Finset.mem_union_right _ ((leaf_mem_leaves_iff rt s).mpr hs)
      have hsift := hall (leaf s) hr
      simp only [sift_node, label_leaf] at hsift
      by_contra hnot
      have hfalse : mq (s ++ e) = false := Bool.eq_false_iff.mpr (fun ht => hnot ((hmq _).mp ht))
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hsift
      have hmemL : leaf s ∈ lt.leaves := hsift ▸ lt.sift_mem_leaves mq s
      exact Finset.disjoint_left.mp hdisj hmemL ((leaf_mem_leaves_iff rt s).mpr hs)
    · intro l hl
      have hsift := hall l (Finset.mem_union_left _ hl)
      simp only [sift_node] at hsift
      split_ifs at hsift with hmqe
      · exfalso
        have hmemR : l ∈ rt.leaves := hsift ▸ rt.sift_mem_leaves mq l.label
        exact Finset.disjoint_left.mp hdisj hl hmemR
      · exact hsift
    · intro l hl
      have hsift := hall l (Finset.mem_union_right _ hl)
      simp only [sift_node] at hsift
      split_ifs at hsift with hmqe
      · exact hsift
      · exfalso
        have hmemL : l ∈ lt.leaves := hsift ▸ lt.sift_mem_leaves mq l.label
        exact Finset.disjoint_left.mp hdisj hmemL hl

/-- When the root classifier is `[]` and leaves are distinct, sifting `w` reaches an accepting state
of `buildHyp` if and only if `w ∈ L` (Section 2.1, `main.tex:219`). -/
theorem RootIsNil.sift_mem_accept_iff [DecidableEq α] {t : ClassificationTree α} {L : Language α}
    {mq : List α → Bool} (hroot : t.RootIsNil) (hnd : t.NodupLeaves)
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (w : List α) :
    t.siftState mq w ∈ (t.buildHyp mq).accept ↔ w ∈ L := by
  obtain ⟨lt, rt, rfl⟩ := hroot
  have hdisj := hnd.disjoint_leaves
  simp only [mem_buildHyp_accept_iff, child_node_true, siftState_val, sift_node, List.append_nil]
  by_cases h : mq w = true
  · simp only [h, ↓reduceIte, rt.sift_mem_leaves mq w, true_iff]
    exact (hmq w).mp h
  · have hf : mq w = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hnot : lt.sift mq w ∉ rt.leaves :=
      Finset.disjoint_left.mp hdisj (lt.sift_mem_leaves mq w)
    simp only [hnot, false_iff]
    intro hw
    exact h ((hmq w).mpr hw)

/-- When the root classifier is `[]` and leaves are distinct, `buildHyp` agrees with `L` on the
empty word `[]` (Section 2.1, `main.tex:244`). -/
theorem RootIsNil.mem_accepts_nil_iff [DecidableEq α] {t : ClassificationTree α} {L : Language α}
    {mq : List α → Bool} (hroot : t.RootIsNil) (hnd : t.NodupLeaves)
    (hmq : ∀ w, mq w = true ↔ w ∈ L) :
    [] ∈ (t.buildHyp mq).accepts ↔ [] ∈ L := by
  rw [DFA.mem_accepts, DFA.eval_nil]
  exact hroot.sift_mem_accept_iff hnd hmq []

/-- Leaf labels of `replaceLeaf t l rep` come from either `t` or `rep`. -/
theorem mem_leafLabels_replaceLeaf [DecidableEq α] {t l rep : ClassificationTree α} {s : List α}
    (hs : s ∈ (t.replaceLeaf l rep).leafLabels) :
    s ∈ t.leafLabels ∨ s ∈ rep.leafLabels := by
  induction t with
  | leaf u =>
    simp only [replaceLeaf_leaf] at hs
    split_ifs at hs with h
    · exact Or.inr hs
    · exact Or.inl hs
  | node e lt rt ihl ihr =>
    simp only [replaceLeaf_node, leafLabels_node, List.mem_append] at hs ⊢
    rcases hs with hsl | hsr
    · rcases ihl hsl with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases ihr hsr with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h

/-- Replacing a single leaf `l` in a tree with distinct leaves by `rep` changes `numLeaves` by
`rep.numLeaves - 1`. -/
theorem NodupLeaves.numLeaves_replaceLeaf [DecidableEq α] {t l rep : ClassificationTree α}
    (hnd : t.NodupLeaves) (hl : l ∈ t.leaves) :
    (t.replaceLeaf l rep).numLeaves + 1 = t.numLeaves + rep.numLeaves := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl
    subst hl
    simp [replaceLeaf_leaf, Nat.add_comm]
  | node e lt rt ihl ihr =>
    have hdisj := hnd.disjoint_leaves
    simp only [leaves_node, Finset.mem_union] at hl
    rcases hl with hll | hlr
    · have hl_not_r : l ∉ rt.leaves := Finset.disjoint_left.mp hdisj hll
      simp only [replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_r, numLeaves_node]
      have ih := ihl hnd.left hll
      omega
    · have hl_not_l : l ∉ lt.leaves := Finset.disjoint_right.mp hdisj hlr
      simp only [replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_l, numLeaves_node]
      have ih := ihr hnd.right hlr
      omega

/-- Splitting a leaf `l` reached by sifting `w` using a classifier `e` that distinguishes `w` and
`l.label` preserves the separating invariant `IsSeparating L`. -/
theorem IsSeparating.replaceLeaf_split [DecidableEq α] {t l : ClassificationTree α}
    {L : Language α} {mq : List α → Bool} (hsep : t.IsSeparating L)
    (hmq : ∀ u, mq u = true ↔ u ∈ L) (hl : l ∈ t.leaves) {w e : List α}
    (hsift : t.sift mq w = l) (hdiff : mq (w ++ e) ≠ mq (l.label ++ e)) :
    (t.replaceLeaf l
      (if mq (w ++ e) then node e l (leaf w) else node e (leaf w) l)).IsSeparating L := by
  induction t with
  | leaf s =>
    simp only [leaves_leaf, Finset.mem_singleton] at hl
    subst hl
    simp only [replaceLeaf_leaf, ↓reduceIte, label_leaf] at hdiff ⊢
    cases hwb : mq (w ++ e) with
    | true =>
      have hsf : mq (s ++ e) = false := by
        rw [hwb] at hdiff
        exact Bool.eq_false_iff.mpr (fun ht => hdiff ht.symm)
      simp only [↓reduceIte, isSeparating_node_iff, leafLabels_leaf, List.mem_singleton,
        forall_eq, isSeparating_leaf, and_true]
      exact ⟨fun hm => by simp [(hmq _).mpr hm] at hsf, (hmq _).mp hwb⟩
    | false =>
      have hst : mq (s ++ e) = true := by
        rw [hwb] at hdiff
        exact Bool.eq_true_of_not_eq_false (Ne.symm hdiff)
      simp only [Bool.false_eq_true, ↓reduceIte, isSeparating_node_iff, leafLabels_leaf,
        List.mem_singleton, forall_eq, isSeparating_leaf, and_true]
      exact ⟨fun hm => by simp [(hmq _).mpr hm] at hwb, (hmq _).mp hst⟩
  | node e' lt rt ihl ihr =>
    have hnd := hsep.nodupLeaves
    have hdisj := hnd.disjoint_leaves
    simp only [leaves_node, Finset.mem_union] at hl
    rcases hl with hll | hlr
    · have hl_not_r : l ∉ rt.leaves := Finset.disjoint_left.mp hdisj hll
      have hwe' : mq (w ++ e') = false := by
        by_contra ht
        have htrue : mq (w ++ e') = true := Bool.eq_true_of_not_eq_false ht
        simp only [sift_node, htrue, ↓reduceIte] at hsift
        exact hl_not_r (hsift ▸ rt.sift_mem_leaves mq w)
      have hsift_l : lt.sift mq w = l := by
        simpa [sift_node, hwe'] using hsift
      have hw_not_L : w ++ e' ∉ L := fun hm => by simp [(hmq _).mpr hm] at hwe'
      simp only [replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_r, isSeparating_node_iff]
      refine ⟨?_, hsep.2.1, ihl hsep.2.2.1 hll hsift_l, hsep.2.2.2⟩
      intro s hs
      rcases mem_leafLabels_replaceLeaf hs with hfold | hnew
      · exact hsep.1 s hfold
      · obtain ⟨u, hu, hlu⟩ := (mem_leaves_iff_exists_leaf lt l).mp hll
        rw [hlu] at hnew
        split_ifs at hnew with hwb <;>
          simp only [leafLabels_node, leafLabels_leaf, List.mem_append, List.mem_singleton] at hnew
        · rcases hnew with hsu | hsw
          · exact hsu ▸ hsep.1 u hu
          · exact hsw ▸ hw_not_L
        · rcases hnew with hsw | hsu
          · exact hsw ▸ hw_not_L
          · exact hsu ▸ hsep.1 u hu
    · have hl_not_l : l ∉ lt.leaves := Finset.disjoint_right.mp hdisj hlr
      have hwe' : mq (w ++ e') = true := by
        by_contra hf
        have hfalse : mq (w ++ e') = false := Bool.eq_false_iff.mpr hf
        simp only [sift_node, hfalse, Bool.false_eq_true, ↓reduceIte] at hsift
        exact hl_not_l (hsift ▸ lt.sift_mem_leaves mq w)
      have hsift_r : rt.sift mq w = l := by
        simpa [sift_node, hwe'] using hsift
      have hw_mem_L : w ++ e' ∈ L := (hmq _).mp hwe'
      simp only [replaceLeaf_node, replaceLeaf_of_not_mem_leaves hl_not_l, isSeparating_node_iff]
      refine ⟨hsep.1, ?_, hsep.2.2.1, ihr hsep.2.2.2 hlr hsift_r⟩
      intro s hs
      rcases mem_leafLabels_replaceLeaf hs with hfold | hnew
      · exact hsep.2.1 s hfold
      · obtain ⟨u, hu, hlu⟩ := (mem_leaves_iff_exists_leaf rt l).mp hlr
        rw [hlu] at hnew
        split_ifs at hnew with hwb <;>
          simp only [leafLabels_node, leafLabels_leaf, List.mem_append, List.mem_singleton] at hnew
        · rcases hnew with hsu | hsw
          · exact hsu ▸ hsep.2.1 u hu
          · exact hsw ▸ hw_mem_L
        · rcases hnew with hsw | hsu
          · exact hsw ▸ hw_mem_L
          · exact hsu ▸ hsep.2.1 u hu

/-- Specification of `findDivergence`: when it returns `some i`, `i` is the least index in
`[start, bound)` where sifting `c.take i` diverges from `(buildHyp tree mq).eval (c.take i)`. -/
theorem findDivergence_spec [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) (start bound i : ℕ)
    (h : tree.findDivergence mq c start bound = some i) :
    start ≤ i ∧ i < bound ∧
      tree.sift mq (c.take i) ≠ ((tree.buildHyp mq).eval (c.take i)).val ∧
      ∀ j, start ≤ j → j < i →
        tree.sift mq (c.take j) = ((tree.buildHyp mq).eval (c.take j)).val := by
  by_cases hlt : start < bound
  · rw [findDivergence_of_lt _ _ _ hlt] at h
    split_ifs at h with hne
    · cases h
      exact ⟨le_rfl, hlt, hne, fun j h1 h2 => by omega⟩
    · push Not at hne
      obtain ⟨h1, h2, h3, h4⟩ := findDivergence_spec tree mq c (start + 1) bound i h
      refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjeq : j = start
      · subst hjeq
        exact hne
      · exact h4 j (by omega) hj2
  · rw [findDivergence_of_ge _ _ _ (by omega)] at h
    cases h
termination_by bound - start

/-- Completeness of `findDivergence`: if any index in `[start, bound)` diverges, `findDivergence`
returns `some i`. -/
theorem exists_findDivergence [DecidableEq α] (tree : ClassificationTree α) (mq : List α → Bool)
    (c : List α) (start bound : ℕ)
    (hex : ∃ j, start ≤ j ∧ j < bound ∧
      tree.sift mq (c.take j) ≠ ((tree.buildHyp mq).eval (c.take j)).val) :
    ∃ i, tree.findDivergence mq c start bound = some i := by
  obtain ⟨j, hj1, hj2, hjne⟩ := hex
  have hlt : start < bound := by omega
  rw [findDivergence_of_lt _ _ _ hlt]
  by_cases hne : tree.sift mq (c.take start) ≠ ((tree.buildHyp mq).eval (c.take start)).val
  · exact ⟨start, by simp [hne]⟩
  · simp only [hne, ↓reduceIte]
    have hgt : start + 1 ≤ j := by
      by_contra hle
      have hEq : j = start := by omega
      subst hEq
      exact hne hjne
    exact exists_findDivergence tree mq c (start + 1) bound ⟨j, hgt, hj2, hjne⟩
termination_by bound - start

/-- For any valid classification tree `t` and any counterexample `c` disagreeing between `buildHyp`
and `L`, sifting `c` disagrees with `(buildHyp t mq).eval c`. -/
theorem IsValidTree.sift_ne_eval_of_counterexample [DecidableEq α] {t : ClassificationTree α}
    {L : Language α} {mq : List α → Bool} (hv : t.IsValidTree L)
    (hmq : ∀ w, mq w = true ↔ w ∈ L) {c : List α}
    (hcex : c ∈ (t.buildHyp mq).accepts ↔ c ∉ L) :
    t.sift mq c ≠ ((t.buildHyp mq).eval c).val := by
  intro hEq
  have hst : t.siftState mq c = (t.buildHyp mq).eval c := Subtype.ext hEq
  have hL : c ∈ L ↔ t.siftState mq c ∈ (t.buildHyp mq).accept :=
    (hv.2.sift_mem_accept_iff hv.1.nodupLeaves hmq c).symm
  rw [hst, ← DFA.mem_accepts] at hL
  exact iff_not_self (hL.trans hcex)

/-- Repaired `updateTree` preserves `IsValidTree L` and strictly increases `numLeaves` by `1` for
every counterexample `c` (and in particular every counterexample of length at least `2`, repairing
Section 3.1, `main.tex:374` and Subroutine 3, `main.tex:252`). -/
theorem IsValidTree.updateTree_spec [DecidableEq α] {t : ClassificationTree α} {L : Language α}
    {mq : List α → Bool} (hv : t.IsValidTree L) (hmq : ∀ w, mq w = true ↔ w ∈ L)
    {c : List α} (hcex : c ∈ (t.buildHyp mq).accepts ↔ c ∉ L) :
    (t.updateTree mq c).IsValidTree L ∧ (t.updateTree mq c).numLeaves = t.numLeaves + 1 := by
  have hnd := hv.1.nodupLeaves
  have hne_end : t.sift mq (c.take c.length) ≠ ((t.buildHyp mq).eval (c.take c.length)).val := by
    simpa [List.take_length] using hv.sift_ne_eval_of_counterexample hmq hcex
  obtain ⟨i, hi⟩ := exists_findDivergence t mq c 0 (c.length + 1)
    ⟨c.length, Nat.zero_le _, Nat.lt_succ_self _, hne_end⟩
  obtain ⟨_, hi_lt, hne_i, hprev_all⟩ := findDivergence_spec t mq c 0 (c.length + 1) i hi
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    subst hi0
    exact hne_i rfl
  have hi_sub_lt : i - 1 < c.length := by omega
  let a : α := c[i - 1]'hi_sub_lt
  have hget : c[i - 1]? = some a := List.getElem?_eq_getElem hi_sub_lt
  have htake : c.take i = c.take (i - 1) ++ [a] := by
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq]
    simpa [hget] using List.take_add_one (l := c) (i := i - 1)
  have hprev_eq : t.sift mq (c.take (i - 1)) = ((t.buildHyp mq).eval (c.take (i - 1))).val :=
    hprev_all (i - 1) (Nat.zero_le _) (by omega)
  let sprev := t.sift mq (c.take (i - 1))
  have hshat_eq : ((t.buildHyp mq).eval (c.take i)).val = t.sift mq (sprev.label ++ [a]) := by
    rw [htake, DFA.eval_append_singleton]
    change t.sift mq (((t.buildHyp mq).eval (c.take (i - 1))).val.label ++ [a]) = _
    rw [← hprev_eq]
  have hne_sift : t.sift mq (c.take (i - 1) ++ [a]) ≠ t.sift mq (sprev.label ++ [a]) := by
    rw [← htake, ← hshat_eq]
    exact hne_i
  obtain ⟨anc, hlca, hdiff_anc⟩ := hnd.sift_ne_at_lca mq hne_sift
  have hdiff : mq (c.take (i - 1) ++ (a :: anc.label)) ≠ mq (sprev.label ++ (a :: anc.label)) := by
    simpa [List.append_assoc] using hdiff_anc
  have hlca_eq : t.lca (t.sift mq (c.take i)) ((t.buildHyp mq).eval (c.take i)).val = some anc := by
    rw [hshat_eq, htake]
    exact hlca
  let e := a :: anc.label
  let b := mq (c.take (i - 1) ++ e)
  let rep :=
    if b then node e sprev (leaf (c.take (i - 1))) else node e (leaf (c.take (i - 1))) sprev
  have hupd_eq : t.updateTree mq c = t.replaceLeaf sprev rep := by
    rw [updateTree_eq_bounded, updateTreeBounded_of_some hi hget hlca_eq]
    exact hnd.split_eq_replaceLeaf (t.sift_mem_leaves mq (c.take (i - 1))) (c.take (i - 1)) e b
  rw [hupd_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hv.1.replaceLeaf_split hmq (t.sift_mem_leaves mq (c.take (i - 1))) rfl hdiff
  · obtain ⟨lt, rt, rfl⟩ := hv.2
    exact ⟨lt.replaceLeaf sprev rep, rt.replaceLeaf sprev rep, rfl⟩
  · have hrep_num : rep.numLeaves = 2 := by
      obtain ⟨s, hs⟩ := t.sift_is_leaf mq (c.take (i - 1))
      have hsp : sprev.numLeaves = 1 := by simp [sprev, hs]
      dsimp only [rep]
      split_ifs <;> simp [hsp]
    have hnum := hnd.numLeaves_replaceLeaf (t.sift_mem_leaves mq (c.take (i - 1))) (rep := rep)
    change (t.replaceLeaf sprev rep).numLeaves + 1 = t.numLeaves + rep.numLeaves at hnum
    rw [hrep_num] at hnum
    omega

end SiftBuildHypUpdate

end ClassificationTree

end Papers.arxiv_2209_00122

end
