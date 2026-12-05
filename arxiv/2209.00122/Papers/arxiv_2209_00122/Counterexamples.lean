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

public import Papers.arxiv_2209_00122.Progress

import Mathlib.Tactic.Basic

/-!
# Concrete Counterexamples to Source Pseudocode Discrepancies and Non-Vacuity Witnesses

This module proves concrete, intended-domain counterexamples under standard Lean axioms for the
three compiled pseudocode/invariant discrepancies identified in Ferreira, van Heerdt, and Silva,
*Tree-Based Adaptive Model Learning* (`arXiv:2209.00122`, `main.tex`), together with non-degenerate
joint-hypothesis witnesses for the repaired theorems.

## Main results

* `updateTreePaper_misses_last_prefix`: demonstrates that the loop bound
  `i ∈ [0 ... length(c) - 1]` in Subroutine 3 (`alg:updatetree`, `main.tex:252`) misses the full
  word `i = |c|` on a valid 2-leaf classification tree for the regular language `{[false, false]}`
  and length-2 counterexample `[false, false]`, leaving the tree unchanged, whereas repaired
  `updateTree` splits at `i = 2` and increases `numLeaves` by `1`.
* `removeLeafPaper_fails_on_root_child`: demonstrates that literal Appendix A `removeLeafPaper`
  (Subroutine A.10, `alg:removeleaf`, `main.tex:665-667`) fails to remove a direct child of the
  root because `parent tree tree = none`, causing `minimizeTreePaper` to violate `IsSeparating`.
* `incremental_loses_root_and_stalls_on_len3_counterexample`: starting from the exact minimal
  3-leaf classification tree `treePrev` learned for a 3-state minimal DFA `dfaPrev`, after mutating
  to the regular language `L₁ = {[true], [false, false, false]}`, `minimizeTree` establishes the
  separating property (`main.tex:370`) yet deletes the root classifier `[]`. The length-3
  counterexample `[false, false, false]` then satisfies `sift = reach_H` on every prefix
  `0 ≤ i ≤ 3`, so `updateTree` performs no split (refuting the literal statement at `main.tex:374`
  under the separating invariant alone).
* `incremental_stalls_for_every_counterexample`: on the mutated 3-state regular language
  `L₁' = {[true]}`, every counterexample word `w` in `L(H₁) Δ L₁'` fails to trigger any split in
  `updateTree`, so no equivalence oracle can advance Algorithm 2 past `tree₁`.
* `repaired_incremental_witness`: non-degenerate joint-hypothesis witness showing that the
  repaired incremental algorithm unconditionally learns `dfaPrev`, `dfaMut`, and `dfaMutB`
  minimally with progress `1`, and that the surviving-leaves specialization of Algorithm 2 is
  jointly inhabited on a nontrivial mutation.
-/

public section

namespace Papers.arxiv_2209_00122

section DiscrepancyOneUpdateTreeLoop

/-- Four-state DFA over `Bool` accepting the singleton language `{[false, false]}`:
states are `0` (start), `1` (seen `[false]`), `2` (seen `[false, false]`, accepting), `3` (dead).
-/
@[expose]
def dfaSingletonAA : DFA Bool (Fin 4) where
  step q a :=
    match q.val, a with
    | 0, false => 1
    | 1, false => 2
    | _, _ => 3
  start := 0
  accept := {2}

/-- Decidable membership oracle for `{[false, false]}`. -/
@[expose]
def mqSingletonAA (w : List Bool) : Bool :=
  decide (w = [false, false])

/-- `mqSingletonAA` faithfully decides membership in `dfaSingletonAA.accepts`. -/
theorem mqSingletonAA_iff (w : List Bool) :
    mqSingletonAA w = true ↔ w ∈ dfaSingletonAA.accepts := by
  have hdead : ∀ v : List Bool, dfaSingletonAA.evalFrom 3 v = 3 := by
    intro v
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hacc : ∀ u : List Bool, u ∈ dfaSingletonAA.accepts ↔ u = [false, false] := by
    intro u
    cases u with
    | nil => simp [DFA.mem_accepts, dfaSingletonAA]
    | cons a u₁ =>
      cases a with
      | true =>
        rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
        have hs : dfaSingletonAA.step dfaSingletonAA.start true = 3 := rfl
        rw [hs, hdead]
        simp [dfaSingletonAA]
      | false =>
        cases u₁ with
        | nil => simp [DFA.mem_accepts, dfaSingletonAA]
        | cons b u₂ =>
          cases b with
          | true =>
            rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons]
            have hs : dfaSingletonAA.step (dfaSingletonAA.step dfaSingletonAA.start false) true = 3
              := rfl
            rw [hs, hdead]
            simp [dfaSingletonAA]
          | false =>
            cases u₂ with
            | nil =>
              simp only [DFA.mem_accepts, iff_true]
              rfl
            | cons c u₃ =>
              rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons,
                DFA.evalFrom_cons]
              have hs : dfaSingletonAA.step
                  (dfaSingletonAA.step (dfaSingletonAA.step dfaSingletonAA.start false) false) c = 3
                := by cases c <;> rfl
              rw [hs, hdead]
              simp [dfaSingletonAA]
  simp [mqSingletonAA, hacc]

/-- Initial 2-leaf Kearns–Vazirani classification tree for `dfaSingletonAA`. -/
@[expose]
def treeAA : ClassificationTree Bool :=
  .node [] (.leaf []) (.leaf [false, false])

/-- `treeAA` is a valid classification tree for `dfaSingletonAA.accepts`. -/
theorem treeAA_isValidTree : treeAA.IsValidTree dfaSingletonAA.accepts := by
  refine ⟨?_, ⟨_, _, rfl⟩⟩
  simp only [treeAA, ClassificationTree.isSeparating_node_iff, ClassificationTree.leafLabels_leaf,
    List.mem_singleton, forall_eq, List.append_nil, ClassificationTree.isSeparating_leaf, and_true]
  constructor
  · intro h
    have hm := (mqSingletonAA_iff []).mpr h
    simp [mqSingletonAA] at hm
  · exact (mqSingletonAA_iff [false, false]).mp rfl

/-- Counterexample to the literal loop bound `i ∈ [0 ... length(c) - 1]` of Subroutine 3
(`alg:updatetree`, `main.tex:252`): on the valid tree `treeAA` for `dfaSingletonAA`, the length-2
word `[false, false]` is a counterexample where `sift` and `reach_H` agree for all `i < 2`, so
`updateTreePaper` returns `treeAA` unchanged whereas repaired `updateTree` splits at `i = 2` and
increases `numLeaves` to `3`. -/
theorem updateTreePaper_misses_last_prefix :
    ([false, false] : List Bool) ∈ dfaSingletonAA.accepts ∧
    ([false, false] : List Bool) ∉ (treeAA.buildHyp mqSingletonAA).accepts ∧
    (∀ i < ([false, false] : List Bool).length,
      treeAA.sift mqSingletonAA ([false, false].take i) =
        ((treeAA.buildHyp mqSingletonAA).eval ([false, false].take i)).val) ∧
    treeAA.updateTreePaper mqSingletonAA [false, false] = treeAA ∧
    (treeAA.updateTree mqSingletonAA [false, false]).numLeaves = treeAA.numLeaves + 1 := by
  have hmem : ([false, false] : List Bool) ∈ dfaSingletonAA.accepts :=
    (mqSingletonAA_iff [false, false]).mp rfl
  have hnot : ([false, false] : List Bool) ∉ (treeAA.buildHyp mqSingletonAA).accepts := by
    rw [DFA.mem_accepts, ClassificationTree.mem_buildHyp_accept_iff, DFA.eval,
      DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil,
      ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step,
      ClassificationTree.buildHyp_step]
    simp [treeAA, mqSingletonAA]
  have hagree : ∀ i < ([false, false] : List Bool).length,
      treeAA.sift mqSingletonAA ([false, false].take i) =
        ((treeAA.buildHyp mqSingletonAA).eval ([false, false].take i)).val := by
    intro i hi
    have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases hi2 with rfl | rfl
    · rw [List.take_zero, DFA.eval_nil, ClassificationTree.buildHyp_start,
        ClassificationTree.siftState_val]
    · change treeAA.sift mqSingletonAA [false] =
        ((treeAA.buildHyp mqSingletonAA).eval [false]).val
      rw [DFA.eval_singleton, ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step]
      simp [treeAA, mqSingletonAA]
  have hpaper : treeAA.updateTreePaper mqSingletonAA [false, false] = treeAA := by
    have hnone : treeAA.findDivergence mqSingletonAA [false, false] 0 2 = none := by
      cases hf : treeAA.findDivergence mqSingletonAA [false, false] 0 2 with
      | none => rfl
      | some j =>
        obtain ⟨_, hj_lt, hj_ne, _⟩ := ClassificationTree.findDivergence_spec _ _ _ _ _ j hf
        exact False.elim (hj_ne (hagree j hj_lt))
    rw [ClassificationTree.updateTreePaper_eq_bounded]
    exact ClassificationTree.updateTreeBounded_of_none hnone
  have hrep : (treeAA.updateTree mqSingletonAA [false, false]).numLeaves = treeAA.numLeaves + 1 :=
    (treeAA_isValidTree.updateTree_spec mqSingletonAA_iff
      ⟨fun h => False.elim (hnot h), fun h => False.elim (h hmem)⟩).2
  exact ⟨hmem, hnot, hagree, hpaper, hrep⟩

end DiscrepancyOneUpdateTreeLoop

section DiscrepancyTwoRemoveLeafRootChild

/-- Two-leaf classification tree with root classifier `[]` and direct leaf children `[]` and
`[false]`. -/
@[expose]
def treeRootChild : ClassificationTree Bool :=
  .node [] (.leaf []) (.leaf [false])

/-- Counterexample to literal Appendix A `removeLeafPaper` (Subroutine A.10, `alg:removeleaf`,
`main.tex:665-667`): removing the direct root child `.leaf [false]` leaves `treeRootChild`
unchanged because `parent treeRootChild treeRootChild = none`, so `minimizeTreePaper` fails to
establish `IsSeparating (⊥ : Language Bool)`, whereas repaired `removeLeaf` and `minimizeTree`
succeed. -/
theorem removeLeafPaper_fails_on_root_child :
    treeRootChild.removeLeafPaper (.leaf [false]) = treeRootChild ∧
    ¬ (treeRootChild.minimizeTreePaper (fun _ => false)).IsSeparating (⊥ : Language Bool) ∧
    treeRootChild.removeLeaf (.leaf [false]) = .leaf [] ∧
    (treeRootChild.minimizeTree (fun _ => false)).IsSeparating (⊥ : Language Bool) := by
  have hrem : treeRootChild.removeLeafPaper (.leaf [false]) = treeRootChild := by
    rw [ClassificationTree.removeLeafPaper_eq_match]
    have hne : ClassificationTree.leaf [false] ≠ treeRootChild := by simp [treeRootChild]
    rw [ClassificationTree.outcome_of_ne hne]
    simp [treeRootChild]
  have hminPaper : treeRootChild.minimizeTreePaper (fun _ => false) = treeRootChild := by
    simp only [ClassificationTree.minimizeTreePaper_eq_foldl, treeRootChild,
      ClassificationTree.leafList_node, ClassificationTree.leafList_leaf, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil, ClassificationTree.label_leaf,
      ClassificationTree.sift_node, ClassificationTree.sift_leaf,
      Bool.false_eq_true, ↓reduceIte]
    have hne : ClassificationTree.leaf ([] : List Bool) ≠ ClassificationTree.leaf [false] := by
      simp
    simp only [hne, ↓reduceIte]
    exact hrem
  have hnotSep :
      ¬ (treeRootChild.minimizeTreePaper (fun _ => false)).IsSeparating (⊥ : Language Bool) := by
    rw [hminPaper]
    intro hsep
    have hmem : ([false] : List Bool) ++ [] ∈ (⊥ : Language Bool) :=
      hsep.2.1 [false] (by simp)
    exact hmem
  have hremFix : treeRootChild.removeLeaf (.leaf [false]) = .leaf [] := by
    simp [treeRootChild]
  have hminFix :
      (treeRootChild.minimizeTree (fun _ => false)).IsSeparating (⊥ : Language Bool) := by
    have hnd : treeRootChild.NodupLeaves := by
      rw [ClassificationTree.nodupLeaves_iff]
      simp [treeRootChild]
    exact hnd.minimizeTree_isSeparating (L := (⊥ : Language Bool))
      (fun _ => ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim h⟩)
  exact ⟨hrem, hnotSep, hremFix, hminFix⟩

end DiscrepancyTwoRemoveLeafRootChild

section DiscrepancyThreeRootLossAndStall

/-- Previous three-state minimal DFA over `Bool` (`false = a`, `true = b`):
state `0` is start (non-accepting, `a ↦ 1`, `b ↦ 2`), state `1` is non-accepting (`a ↦ 2`,
`b ↦ 1`), and state `2` is an accepting sink. -/
@[expose]
def dfaPrev : DFA Bool (Fin 3) where
  step q a :=
    match q.val, a with
    | 0, false => 1
    | 0, true => 2
    | 1, false => 2
    | 1, true => 1
    | _, _ => 2
  start := 0
  accept := {2}

/-- Decidable membership oracle for `dfaPrev`. -/
@[expose]
def mqPrev (w : List Bool) : Bool :=
  decide (dfaPrev.eval w = 2)

/-- `mqPrev` faithfully decides `dfaPrev.accepts`. -/
theorem mqPrev_iff (w : List Bool) : mqPrev w = true ↔ w ∈ dfaPrev.accepts := by
  rw [mqPrev, decide_eq_true_eq, DFA.mem_accepts]
  rfl

/-- Exact final 3-leaf Kearns–Vazirani classification tree learned for `dfaPrev`:
`Node [] (Node [true] (Leaf [false]) (Leaf [])) (Leaf [false, false])`. -/
@[expose]
def treePrev : ClassificationTree Bool :=
  .node [] (.node [true] (.leaf [false]) (.leaf [])) (.leaf [false, false])

/-- `treePrev` is a valid classification tree for `dfaPrev.accepts`, and `buildHyp treePrev mqPrev`
accepts `dfaPrev.accepts` verbatim (so `treePrev` is an exact final learned tree of `dfaPrev`). -/
theorem treePrev_valid_and_exact :
    treePrev.IsValidTree dfaPrev.accepts ∧
    (treePrev.buildHyp mqPrev).accepts = dfaPrev.accepts := by
  have hv : treePrev.IsValidTree dfaPrev.accepts := by
    refine ⟨?_, ⟨_, _, rfl⟩⟩
    simp only [treePrev, ClassificationTree.isSeparating_node_iff,
      ClassificationTree.leafLabels_node, ClassificationTree.leafLabels_leaf, List.mem_append,
      List.mem_singleton, ClassificationTree.isSeparating_leaf, and_true]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      rcases hs with rfl | rfl <;>
        · intro h
          have hm := (mqPrev_iff _).mpr h
          simp [mqPrev, DFA.eval, dfaPrev] at hm
    · intro s hs
      subst hs
      exact (mqPrev_iff _).mp rfl
    · refine ⟨?_, ?_⟩
      · intro s hs
        subst hs
        intro h
        have hm := (mqPrev_iff _).mpr h
        simp [mqPrev, DFA.eval, dfaPrev] at hm
      · intro s hs
        subst hs
        exact (mqPrev_iff _).mp rfl
  refine ⟨hv, ?_⟩
  -- Prove that `(treePrev.buildHyp mqPrev).eval w` tracks `dfaPrev.eval w` via a 3-state map.
  let φ : Fin 3 → { l // l ∈ treePrev.leaves } := fun q =>
    match q.val with
    | 0 => ⟨.leaf [], by simp [treePrev]⟩
    | 1 => ⟨.leaf [false], by simp [treePrev]⟩
    | _ => ⟨.leaf [false, false], by simp [treePrev]⟩
  have hstep : ∀ (q : Fin 3) (a : Bool),
      (treePrev.buildHyp mqPrev).step (φ q) a = φ (dfaPrev.step q a) := by
    intro q a
    rw [ClassificationTree.buildHyp_step]
    fin_cases q <;> cases a <;>
      apply Subtype.ext <;>
      simp [φ, treePrev, mqPrev, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_nil, dfaPrev]
  have heval : ∀ w : List Bool, (treePrev.buildHyp mqPrev).eval w = φ (dfaPrev.eval w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      apply Subtype.ext
      rw [DFA.eval_nil, ClassificationTree.buildHyp_start, ClassificationTree.siftState_val]
      simp [φ, treePrev, mqPrev, DFA.eval, dfaPrev]
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, ih, hstep]
  ext w
  rw [DFA.mem_accepts, DFA.mem_accepts, heval]
  generalize dfaPrev.eval w = q
  fin_cases q
  · rw [ClassificationTree.mem_buildHyp_accept_iff]
    simp only [φ, treePrev, dfaPrev, ClassificationTree.child_node_true,
      ClassificationTree.leaves_leaf, Finset.mem_singleton, Set.mem_singleton_iff, Fin.isValue]
    constructor <;> (intro h; cases h)
  · rw [ClassificationTree.mem_buildHyp_accept_iff]
    simp only [φ, treePrev, dfaPrev, ClassificationTree.child_node_true,
      ClassificationTree.leaves_leaf, Finset.mem_singleton, Set.mem_singleton_iff, Fin.isValue]
    constructor <;> (intro h; cases h)
  · rw [ClassificationTree.mem_buildHyp_accept_iff]
    simp only [φ, treePrev, dfaPrev, ClassificationTree.child_node_true,
      ClassificationTree.leaves_leaf, Finset.mem_singleton, Set.mem_singleton_iff, Fin.isValue]
    exact ⟨fun _ => rfl, fun _ => trivial⟩

/-- Mutated five-state DFA over `Bool` accepting `{[true], [false, false, false]}` (neither `∅`
nor `⊤`). -/
@[expose]
def dfaMut : DFA Bool (Fin 5) where
  step q a :=
    match q.val, a with
    | 0, false => 1
    | 0, true => 3
    | 1, false => 2
    | 2, false => 3
    | _, _ => 4
  start := 0
  accept := {3}

/-- Decidable membership oracle for `dfaMut`. -/
@[expose]
def mqMut (w : List Bool) : Bool :=
  decide (w = [true] ∨ w = [false, false, false])

/-- `mqMut` faithfully decides `dfaMut.accepts`. -/
theorem mqMut_iff (w : List Bool) : mqMut w = true ↔ w ∈ dfaMut.accepts := by
  have hdead : ∀ v : List Bool, dfaMut.evalFrom 4 v = 4 := by
    intro v
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hacc : ∀ u : List Bool, u ∈ dfaMut.accepts ↔ u = [true] ∨ u = [false, false, false] := by
    intro u
    cases u with
    | nil => simp [DFA.mem_accepts, dfaMut]
    | cons a u₁ =>
      cases a with
      | true =>
        cases u₁ with
        | nil =>
          simp only [DFA.mem_accepts, true_or, iff_true]
          rfl
        | cons b v =>
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons]
          have hs : dfaMut.step (dfaMut.step dfaMut.start true) b = 4 := by cases b <;> rfl
          rw [hs, hdead]
          simp [dfaMut]
      | false =>
        cases u₁ with
        | nil => simp [DFA.mem_accepts, dfaMut]
        | cons b u₂ =>
          cases b with
          | true =>
            rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons]
            have hs : dfaMut.step (dfaMut.step dfaMut.start false) true = 4 := rfl
            rw [hs, hdead]
            simp [dfaMut]
          | false =>
            cases u₂ with
            | nil =>
              simp only [DFA.mem_accepts, List.cons.injEq, Bool.false_eq_true, false_and,
                true_and, reduceCtorEq, or_self, iff_false]
              intro h
              cases h
            | cons c u₃ =>
              cases c with
              | true =>
                rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons,
                  DFA.evalFrom_cons]
                have hs : dfaMut.step (dfaMut.step (dfaMut.step dfaMut.start false) false) true = 4
                  := rfl
                rw [hs, hdead]
                simp [dfaMut]
              | false =>
                cases u₃ with
                | nil =>
                  simp only [DFA.mem_accepts, or_true, iff_true]
                  rfl
                | cons d v =>
                  rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons,
                    DFA.evalFrom_cons, DFA.evalFrom_cons]
                  have hs : dfaMut.step
                      (dfaMut.step (dfaMut.step (dfaMut.step dfaMut.start false) false) false) d = 4
                    := by cases d <;> rfl
                  rw [hs, hdead]
                  simp [dfaMut]
  simp [mqMut, hacc]

/-- Counterexample to the literal claim at Section 3.1 (`main.tex:370-374`) and Algorithm 2
(`alg:incremental`, `main.tex:343-364`): starting from the exact minimal tree `treePrev` of
`dfaPrev` and mutating to the regular language `L₁ = {[true], [false, false, false]}` (neither `∅`
nor `⊤`), `minimizeTree` produces `tree₁ = node [true] (leaf [false]) (leaf [])`, which satisfies
the paper's separating property (`IsSeparating`) yet loses the root classifier `[]`. The length-3
counterexample `[false, false, false]` then has `sift = reach_H` on every prefix `0 ≤ i ≤ 3`, so
`updateTree` performs no split and `numLeaves` does not increase. -/
theorem incremental_loses_root_and_stalls_on_len3_counterexample :
    let tree₁ := treePrev.minimizeTree mqMut
    tree₁ = .node [true] (.leaf [false]) (.leaf []) ∧
    tree₁.IsSeparating dfaMut.accepts ∧
    ¬ tree₁.RootIsNil ∧
    ([false, false, false] : List Bool).length = 3 ∧
    ([false, false, false] : List Bool) ∈ dfaMut.accepts ∧
    ([false, false, false] : List Bool) ∉ (tree₁.buildHyp mqMut).accepts ∧
    (∀ i ≤ ([false, false, false] : List Bool).length,
      tree₁.sift mqMut ([false, false, false].take i) =
        ((tree₁.buildHyp mqMut).eval ([false, false, false].take i)).val) ∧
    tree₁.updateTree mqMut [false, false, false] = tree₁ := by
  have hmin : treePrev.minimizeTree mqMut = .node [true] (.leaf [false]) (.leaf []) := by
    simp [ClassificationTree.minimizeTree_eq_foldl, treePrev, mqMut]
  have hsep : (treePrev.minimizeTree mqMut).IsSeparating dfaMut.accepts := by
    have hnd : treePrev.NodupLeaves := treePrev_valid_and_exact.1.1.nodupLeaves
    exact hnd.minimizeTree_isSeparating mqMut_iff
  have hnotRoot : ¬ (treePrev.minimizeTree mqMut).RootIsNil := by
    rw [hmin]
    rintro ⟨_, _, h⟩
    cases h
  have hmem : ([false, false, false] : List Bool) ∈ dfaMut.accepts :=
    (mqMut_iff [false, false, false]).mp (by decide)
  have hnotH :
      ([false, false, false] : List Bool) ∉ ((treePrev.minimizeTree mqMut).buildHyp mqMut).accepts
    := by
    rw [hmin, DFA.mem_accepts, ClassificationTree.mem_buildHyp_accept_iff, DFA.eval,
      DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil,
      ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step,
      ClassificationTree.buildHyp_step, ClassificationTree.buildHyp_step]
    simp [mqMut]
  have hagree : ∀ i ≤ ([false, false, false] : List Bool).length,
      (treePrev.minimizeTree mqMut).sift mqMut ([false, false, false].take i) =
        (((treePrev.minimizeTree mqMut).buildHyp mqMut).eval
          ([false, false, false].take i)).val := by
    rw [hmin]
    intro i hi
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · rw [List.take_zero, DFA.eval_nil, ClassificationTree.buildHyp_start,
        ClassificationTree.siftState_val]
    · simp only [List.take_succ_cons, List.take_zero]
      rw [DFA.eval_singleton, ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step]
      simp [mqMut]
    · simp only [List.take_succ_cons, List.take_zero]
      rw [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil,
        ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step,
        ClassificationTree.buildHyp_step]
      simp [mqMut]
    · simp only [List.take_succ_cons, List.take_zero]
      rw [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_cons, DFA.evalFrom_nil,
        ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step,
        ClassificationTree.buildHyp_step, ClassificationTree.buildHyp_step]
      simp [mqMut]
  have hstall :
      (treePrev.minimizeTree mqMut).updateTree mqMut [false, false, false] =
        treePrev.minimizeTree mqMut := by
    have hnone :
        (treePrev.minimizeTree mqMut).findDivergence mqMut [false, false, false] 0 4 = none := by
      cases hf : (treePrev.minimizeTree mqMut).findDivergence mqMut [false, false, false] 0 4 with
      | none => rfl
      | some j =>
        obtain ⟨_, hj_lt, hj_ne, _⟩ :=
          ClassificationTree.findDivergence_spec _ _ _ _ _ j hf
        exact False.elim (hj_ne (hagree j (by simp; omega)))
    rw [ClassificationTree.updateTree_eq_bounded]
    exact ClassificationTree.updateTreeBounded_of_none hnone
  exact ⟨hmin, hsep, hnotRoot, rfl, hmem, hnotH, hagree, hstall⟩

/-- Mutated three-state DFA over `Bool` accepting the singleton `{[true]}` (neither `∅` nor `⊤`).
-/
@[expose]
def dfaMutB : DFA Bool (Fin 3) where
  step q a :=
    match q.val, a with
    | 0, true => 1
    | _, _ => 2
  start := 0
  accept := {1}

/-- Decidable membership oracle for `dfaMutB`. -/
@[expose]
def mqMutB (w : List Bool) : Bool :=
  decide (w = [true])

/-- `mqMutB` faithfully decides `dfaMutB.accepts`. -/
theorem mqMutB_iff (w : List Bool) : mqMutB w = true ↔ w ∈ dfaMutB.accepts := by
  have hdead : ∀ v : List Bool, dfaMutB.evalFrom 2 v = 2 := by
    intro v
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hacc : ∀ u : List Bool, u ∈ dfaMutB.accepts ↔ u = [true] := by
    intro u
    cases u with
    | nil => simp [DFA.mem_accepts, dfaMutB]
    | cons a u₁ =>
      cases a with
      | false =>
        rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons]
        have hs : dfaMutB.step dfaMutB.start false = 2 := rfl
        rw [hs, hdead]
        simp [dfaMutB]
      | true =>
        cases u₁ with
        | nil =>
          simp only [DFA.mem_accepts, iff_true]
          rfl
        | cons b v =>
          rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_cons]
          have hs : dfaMutB.step (dfaMutB.step dfaMutB.start true) b = 2 := by cases b <;> rfl
          rw [hs, hdead]
          simp [dfaMutB]
  simp [mqMutB, hacc]

/-- Oracle-independent stall of Algorithm 2 after root loss: on `dfaMutB` (`{[true]}`),
`tree₁ := treePrev.minimizeTree mqMutB` satisfies `IsSeparating dfaMutB.accepts`, yet
`H₁ := buildHyp tree₁ mqMutB` accepts `{[]} ≠ {[true]}` and **every** counterexample word `w`
in `L(H₁) Δ L(dfaMutB)` satisfies `sift = reach_H` on every prefix, so `updateTree` returns
`tree₁` unchanged regardless of which equivalence oracle is used. -/
theorem incremental_stalls_for_every_counterexample :
    let tree₁ := treePrev.minimizeTree mqMutB
    tree₁ = .node [true] (.leaf [false]) (.leaf []) ∧
    tree₁.IsSeparating dfaMutB.accepts ∧
    (tree₁.buildHyp mqMutB).accepts ≠ dfaMutB.accepts ∧
    ∀ w : List Bool, (w ∈ (tree₁.buildHyp mqMutB).accepts ↔ w ∉ dfaMutB.accepts) →
      (∀ i ≤ w.length, tree₁.sift mqMutB (w.take i) = ((tree₁.buildHyp mqMutB).eval (w.take i)).val)
        ∧ tree₁.updateTree mqMutB w = tree₁ := by
  have hmin : treePrev.minimizeTree mqMutB = .node [true] (.leaf [false]) (.leaf []) := by
    simp [ClassificationTree.minimizeTree_eq_foldl, treePrev, mqMutB]
  have hsep : (treePrev.minimizeTree mqMutB).IsSeparating dfaMutB.accepts :=
    treePrev_valid_and_exact.1.1.nodupLeaves.minimizeTree_isSeparating mqMutB_iff
  have haccH : ∀ u : List Bool,
      u ∈ ((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).accepts ↔
        u = [] := by
    intro u
    cases u with
    | nil =>
      rw [DFA.mem_accepts, ClassificationTree.mem_buildHyp_accept_iff, DFA.eval_nil,
        ClassificationTree.buildHyp_start]
      simp [mqMutB]
    | cons a v =>
      have hsink : ∀ (x : List Bool),
          (((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).evalFrom
            ⟨.leaf [false], by simp⟩ x).val = .leaf [false] := by
        intro x
        induction x with
        | nil => rfl
        | cons b rest ih =>
          have hstep :
              ((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).step
                ⟨.leaf [false], by simp⟩ b = ⟨.leaf [false], by simp⟩ := by
            apply Subtype.ext
            rw [ClassificationTree.buildHyp_step]
            cases b <;> simp [mqMutB]
          rw [DFA.evalFrom_cons, hstep]
          exact ih
      have hfirst :
          (((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).eval
            (a :: v)).val = .leaf [false] := by
        rw [DFA.eval, DFA.evalFrom_cons]
        have hst :
            ((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).step
              ((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).start a
            = ⟨.leaf [false], by simp⟩ := by
          apply Subtype.ext
          rw [ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step]
          cases a <;> simp [mqMutB]
        rw [hst]
        exact hsink v
      rw [DFA.mem_accepts, ClassificationTree.mem_buildHyp_accept_iff]
      simp only [ClassificationTree.child_node_true, ClassificationTree.leaves_leaf,
        Finset.mem_singleton, hfirst, reduceCtorEq]
      simp
  have hne : ((treePrev.minimizeTree mqMutB).buildHyp mqMutB).accepts ≠ dfaMutB.accepts := by
    rw [hmin]
    intro hEq
    have hnil : ([] : List Bool) ∈ dfaMutB.accepts := by
      rw [← hEq]
      exact (haccH []).mpr rfl
    have hfalse := (mqMutB_iff []).mpr hnil
    simp [mqMutB] at hfalse
  refine ⟨hmin, hsep, hne, ?_⟩
  intro w hcex
  rw [hmin] at hcex ⊢
  have hw_cases : w = [] ∨ w = [true] := by
    by_contra hneither
    push Not at hneither
    have h1 : w ∉
        ((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).accepts := by
      rw [haccH]
      exact hneither.1
    have h2 : w ∉ dfaMutB.accepts := by
      intro hm
      have ht := (mqMutB_iff w).mpr hm
      simp [mqMutB, hneither.2] at ht
    exact h1 (hcex.mpr h2)
  have hagree : ∀ i ≤ w.length,
      (ClassificationTree.node [true] (.leaf [false]) (.leaf [])).sift mqMutB (w.take i) =
        (((ClassificationTree.node [true] (.leaf [false]) (.leaf [])).buildHyp mqMutB).eval
          (w.take i)).val := by
    rcases hw_cases with rfl | rfl
    · intro i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0
      rw [List.take_zero, DFA.eval_nil, ClassificationTree.buildHyp_start,
        ClassificationTree.siftState_val]
    · intro i hi
      have hi2 : i = 0 ∨ i = 1 := by simp at hi; omega
      rcases hi2 with rfl | rfl
      · rw [List.take_zero, DFA.eval_nil, ClassificationTree.buildHyp_start,
          ClassificationTree.siftState_val]
      · simp only [List.take_succ_cons, List.take_zero]
        rw [DFA.eval_singleton, ClassificationTree.buildHyp_start, ClassificationTree.buildHyp_step]
        simp [mqMutB]
  refine ⟨hagree, ?_⟩
  have hnone :
      (ClassificationTree.node [true] (.leaf [false]) (.leaf [])).findDivergence mqMutB w 0
        (w.length + 1) = none := by
    cases hf :
        (ClassificationTree.node [true] (.leaf [false]) (.leaf [])).findDivergence mqMutB w 0
          (w.length + 1) with
    | none => rfl
    | some j =>
      obtain ⟨_, hj_lt, hj_ne, _⟩ := ClassificationTree.findDivergence_spec _ _ _ _ _ j hf
      exact False.elim (hj_ne (hagree j (by omega)))
  rw [ClassificationTree.updateTree_eq_bounded]
  exact ClassificationTree.updateTreeBounded_of_none hnone

end DiscrepancyThreeRootLossAndStall

section NonVacuityWitnesses

/-- Joint non-vacuity witness showing that the repaired incremental algorithm unconditionally
learns `dfaMut` and `dfaMutB` starting from `some treePrev` (producing minimal DFAs with progress
`1` at `α = 1/2`), and that the surviving-leaves hypothesis of Algorithm 2 is jointly inhabited on
the non-degenerate 3-state minimal DFA `dfaPrev`. -/
theorem repaired_incremental_witness :
    ∃ (eqPrev : EquivalenceOracle dfaPrev.accepts)
      (eqMut : EquivalenceOracle dfaMut.accepts)
      (eqMutB : EquivalenceOracle dfaMutB.accepts),
      ((incrementalKVRepaired (some treePrev) mqMut eqMut).toDA mqMut).IsMinimalAutomaton
        dfaMut.accepts ∧
      ((incrementalKVRepaired (some treePrev) mqMutB eqMutB).toDA mqMutB).IsMinimalAutomaton
        dfaMutB.accepts ∧
      automatonProgress (1 / 2 : ℝ) dfaMut
        ((incrementalKVRepaired (some treePrev) mqMut eqMut).toDFA mqMut) = 1 ∧
      ((incrementalKV (some treePrev) mqPrev eqPrev).toDFA mqPrev).accepts = dfaPrev.accepts := by
  obtain ⟨eqPrev⟩ := EquivalenceOracle.nonempty dfaPrev.accepts
  obtain ⟨eqMut⟩ := EquivalenceOracle.nonempty dfaMut.accepts
  obtain ⟨eqMutB⟩ := EquivalenceOracle.nonempty dfaMutB.accepts
  have hregPrev : dfaPrev.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, dfaPrev, rfl⟩
  have hregMut : dfaMut.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin 5, inferInstance, dfaMut, rfl⟩
  have hregMutB : dfaMutB.accepts.IsRegular :=
    Language.isRegular_iff.mpr ⟨Fin 3, inferInstance, dfaMutB, rfl⟩
  refine ⟨eqPrev, eqMut, eqMutB,
    incrementalKVRepaired_minimal_da hregMut (some treePrev) mqMut_iff eqMut,
    incrementalKVRepaired_minimal_da hregMutB (some treePrev) mqMutB_iff eqMutB, ?_, ?_⟩
  · have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    rw [automatonProgress_eq_one_iff hα]
    exact (incrementalKVRepaired_correct hregMut (some treePrev) mqMut_iff eqMut).1.symm
  · have hnd : treePrev.NodupLeaves := treePrev_valid_and_exact.1.1.nodupLeaves
    have hl : ∃ x ∈ (ClassificationTree.node [true] (.leaf [false]) (.leaf [])).leaves,
        treePrev.sift mqPrev x.label = x :=
      ⟨.leaf [], by simp, by simp [treePrev, mqPrev, DFA.eval, dfaPrev]⟩
    have hr : ∃ y ∈ (ClassificationTree.leaf ([false, false] : List Bool)).leaves,
        treePrev.sift mqPrev y.label = y :=
      ⟨.leaf [false, false], by simp, by simp [treePrev, mqPrev, DFA.eval, dfaPrev]⟩
    exact (incrementalKV_correct_of_surviving_leaves hregPrev mqPrev_iff eqPrev hnd hl hr).1

end NonVacuityWitnesses

end Papers.arxiv_2209_00122

end
