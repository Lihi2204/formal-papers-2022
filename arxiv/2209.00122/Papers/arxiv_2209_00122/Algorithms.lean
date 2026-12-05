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

public import Papers.arxiv_2209_00122.Pruning

import Mathlib.Tactic.Basic

/-!
# Classic and Incremental Kearns–Vazirani Learning Algorithms

This module formalizes Algorithms 1 and 2 and proves their termination, correctness, and
minimality from Ferreira, van Heerdt, and Silva, *Tree-Based Adaptive Model Learning*
(`arXiv:2209.00122`, Sections 2.1, 3, and 3.1).

## Main definitions

* `LearningResult`: outcome of a learning run (either a trivial 1-state DFA `A_⊤`/`A_⊥`, or a
  final classification tree `tree` yielding `buildHyp tree mq`).
* `kvLoop`: counterexample-driven refinement loop (`main.tex:295-299`, `main.tex:357-361`).
* `classicKVFuel`, `classicKV`: Classic Kearns–Vazirani algorithm (Algorithm 1, `alg:classickv`,
  `main.tex:285-302`).
* `incrementalKVFuel`, `incrementalKV`: Incremental algorithm using `minimizeTree` (Algorithm 2,
  `alg:incremental`, `main.tex:343-364`).
* `incrementalKVRepairedFuel`, `incrementalKVRepaired`: root-preserving repaired Incremental
  algorithm using `pruneWithRoot`.
* `learnStream`: iterative adaptive learning across an evolving stream of regular languages.

## Main results

* `kvLoop_terminates`: starting from any valid classification tree `tree` for a regular language
  `L`, `kvLoop` terminates in at most `N - tree.numLeaves` iterations (where `N` is the number of
  Myhill–Nerode equivalence classes of `L`), stabilizes for all larger budgets, and produces a
  valid minimal tree accepting `L`.
* `classicKV_correct`, `classicKV_minimal_da`: termination, correctness, and minimality of
  Algorithm 1 (`alg:classickv`).
* `incrementalKV_correct_of_rootIsNil`, `incrementalKV_correct_of_surviving_leaves`: termination,
  correctness, and minimality of Algorithm 2 (`alg:incremental`) when `minimizeTree` preserves the
  root classifier `[]`.
* `incrementalKVRepaired_correct`, `incrementalKVRepaired_minimal_da`: unconditional termination,
  correctness, and minimality of the root-preserving repaired incremental algorithm for arbitrary
  previous classification trees, agreeing identically with Algorithm 2 whenever both root subtrees
  survive pruning (`incrementalKVRepairedFuel_eq_incrementalKVFuel`).
* `learnStream_correct`: every hypothesis in an evolving stream run accepts the corresponding
  target language minimally.
-/

public section

namespace Papers.arxiv_2209_00122

universe u

/-- Outcome of a tree-based model learning run: either a trivial one-state hypothesis (`A_⊤` when
`acceptAll = true`, `A_⊥` when `acceptAll = false`) or a learned classification tree. -/
inductive LearningResult (α : Type u) : Type u
  /-- Trivial one-state automaton (`dfaTop` if `true`, `dfaBot` if `false`). -/
  | trivial (acceptAll : Bool) : LearningResult α
  /-- Hypothesis extracted from a learned classification tree via `buildHyp`. -/
  | fromTree (tree : ClassificationTree α) : LearningResult α
  deriving DecidableEq

namespace LearningResult

variable {α : Type u}

/-- State type of the DFA associated with a `LearningResult`. -/
@[expose]
def State [DecidableEq α] : LearningResult α → Type u
  | .trivial _ => PUnit.{u + 1}
  | .fromTree t => { l // l ∈ t.leaves }

/-- Finiteness of the state space of a `LearningResult`. -/
instance instFintypeState [DecidableEq α] (res : LearningResult α) : Fintype res.State := by
  cases res with
  | trivial _ => exact inferInstanceAs (Fintype PUnit.{u + 1})
  | fromTree t => exact inferInstanceAs (Fintype { l // l ∈ t.leaves })

/-- Extracts the hypothesis `DFA` represented by a `LearningResult`. -/
@[expose]
def toDFA [DecidableEq α] (res : LearningResult α) (mq : List α → Bool) : DFA α res.State :=
  match res with
  | .trivial true => dfaTop α
  | .trivial false => dfaBot α
  | .fromTree t => t.buildHyp mq

/-- Extracts the hypothesis as a `Cslib.Automata.DA.FinAcc` automaton. -/
@[expose]
def toDA [DecidableEq α] (res : LearningResult α) (mq : List α → Bool) :
    Cslib.Automata.DA.FinAcc res.State α :=
  match res with
  | .trivial true =>
    { tr := fun _ _ => PUnit.unit, start := PUnit.unit, accept := Set.univ }
  | .trivial false =>
    { tr := fun _ _ => PUnit.unit, start := PUnit.unit, accept := ∅ }
  | .fromTree t => t.buildHypDA mq

/-- `toDA` and `toDFA` accept the exact same language. -/
theorem language_toDA [DecidableEq α] (res : LearningResult α) (mq : List α → Bool) :
    Cslib.Automata.Acceptor.language (res.toDA mq) = (res.toDFA mq).accepts := by
  cases res with
  | trivial b =>
    cases b <;> ext w <;> rfl
  | fromTree t =>
    exact t.language_buildHypDA mq

/-- Optional classification tree retained for reuse in a subsequent incremental run. -/
@[expose]
def tree? : LearningResult α → Option (ClassificationTree α)
  | .trivial _ => none
  | .fromTree t => some t

/-- Number of states reported by a `LearningResult`. -/
@[expose]
def numStates : LearningResult α → ℕ
  | .trivial _ => 1
  | .fromTree t => t.numLeaves

/-- The state space of `fromTree t` has cardinality `t.numLeaves` when `t` has distinct leaves. -/
theorem card_state_fromTree [DecidableEq α] {t : ClassificationTree α} (hnd : t.NodupLeaves) :
    Fintype.card (fromTree t).State = t.numLeaves := by
  change Fintype.card { l // l ∈ t.leaves } = t.numLeaves
  rw [Fintype.card_coe, hnd.card_leaves]

end LearningResult

section LoopAndAlgorithms

variable {α : Type u}

/-- Main counterexample-driven refinement loop shared by Algorithms 1 and 2
(`main.tex:295-299` and `main.tex:357-361`), running for at most `fuel` iterations. -/
@[expose]
def kvLoop [DecidableEq α] {L : Language α} (mq : List α → Bool)
    (eq : EquivalenceOracle L) : ℕ → ClassificationTree α → ClassificationTree α
  | 0, tree => tree
  | fuel + 1, tree =>
    match eq.query (tree.buildHyp mq) with
    | none => tree
    | some cex => kvLoop mq eq fuel (tree.updateTree mq cex)

/-- `kvLoop` preserves `IsValidTree L` for every iteration budget `fuel`. -/
theorem kvLoop_isValidTree [DecidableEq α] {L : Language α} {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    ∀ (fuel : ℕ) {tree : ClassificationTree α},
      tree.IsValidTree L → (kvLoop mq eq fuel tree).IsValidTree L
  | 0, _, hv => hv
  | fuel + 1, tree, hv => by
    simp only [kvLoop]
    cases hq : eq.query (tree.buildHyp mq) with
    | none => exact hv
    | some cex =>
      have hcex := eq.counterexample_of_some hq
      exact kvLoop_isValidTree hmq eq fuel (hv.updateTree_spec hmq hcex).1

/-- Once `eq.query (tree.buildHyp mq) = none`, `kvLoop` returns `tree` immediately for any fuel. -/
theorem kvLoop_of_eq_none [DecidableEq α] {L : Language α} {mq : List α → Bool}
    {eq : EquivalenceOracle L} {tree : ClassificationTree α}
    (hq : eq.query (tree.buildHyp mq) = none) :
    ∀ fuel, kvLoop mq eq fuel tree = tree
  | 0 => rfl
  | _ + 1 => by simp [kvLoop, hq]

/-- For any finite-state DFA `M` accepting `L`, the number of left quotients of `L` is at most
`Fintype.card σ`. -/
theorem card_leftQuotient_le_of_dfa {L : Language α} {σ : Type*} [Fintype σ]
    {M : DFA α σ} (hM : M.accepts = L) :
    Nat.card (Set.range L.leftQuotient) ≤ Fintype.card σ := by
  let f : σ → Language α := M.acceptsFrom
  have hsub : Set.range L.leftQuotient ⊆ Set.range f := by
    rintro _ ⟨w, rfl⟩
    refine ⟨M.eval w, ?_⟩
    rw [← hM, Language.leftQuotient_accepts_apply]
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hle1 : Nat.card (Set.range L.leftQuotient) ≤ Nat.card (Set.range f) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub hfin
  have hle2 : Nat.card (Set.range f) ≤ Fintype.card σ := by
    have hsurj : Function.Surjective (Set.rangeFactorization f) := Set.rangeFactorization_surjective
    have hle := Nat.card_le_card_of_surjective _ hsurj
    simpa [Nat.card_eq_fintype_card] using hle
  exact hle1.trans hle2

/-- Termination, correctness, stabilization, and minimality of `kvLoop` (Section 3.1,
`main.tex:368-375`): starting from any valid classification tree `tree` for a regular language `L`,
if `Nat.card (Set.range L.leftQuotient) ≤ tree.numLeaves + fuel`, then `kvLoop` terminates with
`eq.query = none`, produces a valid minimal tree accepting `L`, and stabilizes for all larger
budgets `fuel' ≥ fuel`. -/
theorem kvLoop_terminates [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    {mq : List α → Bool} (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    ∀ (fuel : ℕ) {tree : ClassificationTree α},
      tree.IsValidTree L →
      Nat.card (Set.range L.leftQuotient) ≤ tree.numLeaves + fuel →
      let final := kvLoop mq eq fuel tree
      eq.query (final.buildHyp mq) = none ∧
      (final.buildHyp mq).accepts = L ∧
      final.IsValidTree L ∧
      final.numLeaves = Nat.card (Set.range L.leftQuotient) ∧
      ∀ fuel', fuel ≤ fuel' → kvLoop mq eq fuel' tree = final := by
  intro fuel
  induction fuel with
  | zero =>
    intro tree hv hbound
    simp only [Nat.add_zero] at hbound
    have hq : eq.query (tree.buildHyp mq) = none := by
      cases h : eq.query (tree.buildHyp mq) with
      | none => rfl
      | some cex =>
        exfalso
        have hcex := eq.counterexample_of_some h
        obtain ⟨hv', hnum'⟩ := hv.updateTree_spec hmq hcex
        have hle := hv'.1.numLeaves_le_card_leftQuotient hL
        omega
    have hacc : (tree.buildHyp mq).accepts = L := eq.accepts_eq_of_none hq
    have hle1 : tree.numLeaves ≤ Nat.card (Set.range L.leftQuotient) :=
      hv.1.numLeaves_le_card_leftQuotient hL
    have hle2 : Nat.card (Set.range L.leftQuotient) ≤ tree.numLeaves := by
      have hcard := card_leftQuotient_le_of_dfa hacc
      simpa [Fintype.card_coe, hv.1.nodupLeaves.card_leaves] using hcard
    refine ⟨hq, hacc, hv, le_antisymm hle1 hle2, ?_⟩
    intro fuel' _
    exact kvLoop_of_eq_none hq fuel'
  | succ k ih =>
    intro tree hv hbound
    dsimp only
    generalize hfinal : kvLoop mq eq (k + 1) tree = final
    cases hq : eq.query (tree.buildHyp mq) with
    | none =>
      have hstep : kvLoop mq eq (k + 1) tree = tree := by simp [kvLoop, hq]
      rw [hstep] at hfinal
      subst hfinal
      have hacc : (tree.buildHyp mq).accepts = L := eq.accepts_eq_of_none hq
      have hle1 : tree.numLeaves ≤ Nat.card (Set.range L.leftQuotient) :=
        hv.1.numLeaves_le_card_leftQuotient hL
      have hle2 : Nat.card (Set.range L.leftQuotient) ≤ tree.numLeaves := by
        have hcard := card_leftQuotient_le_of_dfa hacc
        simpa [Fintype.card_coe, hv.1.nodupLeaves.card_leaves] using hcard
      refine ⟨hq, hacc, hv, le_antisymm hle1 hle2, ?_⟩
      intro fuel' _
      exact kvLoop_of_eq_none hq fuel'
    | some cex =>
      have hstep : kvLoop mq eq (k + 1) tree = kvLoop mq eq k (tree.updateTree mq cex) := by
        simp [kvLoop, hq]
      rw [hstep] at hfinal
      subst hfinal
      have hcex := eq.counterexample_of_some hq
      obtain ⟨hv', hnum'⟩ := hv.updateTree_spec hmq hcex
      have hbound' : Nat.card (Set.range L.leftQuotient) ≤ (tree.updateTree mq cex).numLeaves + k :=
        by omega
      obtain ⟨h1, h2, h3, h4, hstab⟩ := ih hv' hbound'
      refine ⟨h1, h2, h3, h4, ?_⟩
      intro fuel' hle
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hle
      have hsucc : m + (k + 1) = (m + k) + 1 := by omega
      rw [hsucc]
      simp only [kvLoop, hq]
      exact hstab (m + k) (by omega)

/-- Classic Kearns–Vazirani algorithm (Algorithm 1, `alg:classickv`, `main.tex:285-302`) with loop
iteration budget `fuel`. -/
@[expose]
def classicKVFuel [DecidableEq α] {L : Language α} (mq : List α → Bool)
    (eq : EquivalenceOracle L) (fuel : ℕ) : LearningResult α :=
  let init := mq []
  let h0 := if init then dfaTop α else dfaBot α
  match eq.query h0 with
  | none => .trivial init
  | some s =>
    let tree0 :=
      if init then ClassificationTree.node [] (.leaf s) (.leaf [])
      else ClassificationTree.node [] (.leaf []) (.leaf s)
    .fromTree (kvLoop mq eq fuel tree0)

/-- Classic Kearns–Vazirani algorithm instantiated with the Myhill–Nerode iteration budget
`Nat.card (Set.range L.leftQuotient)`. -/
noncomputable def classicKV [DecidableEq α] {L : Language α} (mq : List α → Bool)
    (eq : EquivalenceOracle L) : LearningResult α :=
  classicKVFuel mq eq (Nat.card (Set.range L.leftQuotient))

/-- Incremental Kearns–Vazirani algorithm (Algorithm 2, `alg:incremental`, `main.tex:343-364`) using
repaired `minimizeTree` and `updateTree`, with iteration budget `fuel`. -/
@[expose]
def incrementalKVFuel [DecidableEq α] {L : Language α} (prevTree : Option (ClassificationTree α))
    (mq : List α → Bool) (eq : EquivalenceOracle L) (fuel : ℕ) : LearningResult α :=
  let init := mq []
  let h0 := if init then dfaTop α else dfaBot α
  match eq.query h0 with
  | none => .trivial init
  | some s =>
    let tree0 :=
      match prevTree with
      | none =>
        if init then ClassificationTree.node [] (.leaf s) (.leaf [])
        else ClassificationTree.node [] (.leaf []) (.leaf s)
      | some prev => prev.minimizeTree mq
    .fromTree (kvLoop mq eq fuel tree0)

/-- Incremental Kearns–Vazirani algorithm with the Myhill–Nerode iteration budget. -/
noncomputable def incrementalKV [DecidableEq α] {L : Language α}
    (prevTree : Option (ClassificationTree α)) (mq : List α → Bool)
    (eq : EquivalenceOracle L) : LearningResult α :=
  incrementalKVFuel prevTree mq eq (Nat.card (Set.range L.leftQuotient))

/-- Root-preserving repaired Incremental algorithm: identical to Algorithm 2 (`alg:incremental`,
`main.tex:343-364`), except that when `prevTree = some prev`, it uses `pruneWithRoot` with the
witness pair `(wBot, wTop)` from `init = mq []` and `s = eq.query h0` so the root classifier `[]`
is always preserved. -/
@[expose]
def incrementalKVRepairedFuel [DecidableEq α] {L : Language α}
    (prevTree : Option (ClassificationTree α)) (mq : List α → Bool)
    (eq : EquivalenceOracle L) (fuel : ℕ) : LearningResult α :=
  let init := mq []
  let h0 := if init then dfaTop α else dfaBot α
  match eq.query h0 with
  | none => .trivial init
  | some s =>
    let wBot := if init then s else []
    let wTop := if init then [] else s
    let tree0 :=
      match prevTree with
      | none => ClassificationTree.node [] (.leaf wBot) (.leaf wTop)
      | some prev => prev.pruneWithRoot mq wBot wTop
    .fromTree (kvLoop mq eq fuel tree0)

/-- Root-preserving repaired Incremental algorithm with the Myhill–Nerode iteration budget. -/
noncomputable def incrementalKVRepaired [DecidableEq α] {L : Language α}
    (prevTree : Option (ClassificationTree α)) (mq : List α → Bool)
    (eq : EquivalenceOracle L) : LearningResult α :=
  incrementalKVRepairedFuel prevTree mq eq (Nat.card (Set.range L.leftQuotient))

private theorem witnesses_of_initial_counterexample {L : Language α} {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) {eq : EquivalenceOracle L} {s : List α}
    (hq : eq.query (if mq [] then dfaTop α else dfaBot α) = some s) :
    mq (if mq [] then s else []) = false ∧ mq (if mq [] then [] else s) = true := by
  cases hinit : mq [] with
  | true =>
    simp only [hinit, ↓reduceIte] at hq ⊢
    have hcex := eq.counterexample_of_some hq
    have hs_not_L : s ∉ L := hcex.mp (by rw [accepts_dfaTop]; trivial)
    exact ⟨Bool.eq_false_iff.mpr (fun ht => hs_not_L ((hmq s).mp ht)), trivial⟩
  | false =>
    simp only [hinit, Bool.false_eq_true, ↓reduceIte] at hq ⊢
    have hcex := eq.counterexample_of_some hq
    have hs_mem_L : s ∈ L := by
      by_contra hnot
      have hbot : s ∈ (dfaBot α).accepts := hcex.mpr hnot
      rw [accepts_dfaBot] at hbot
      exact hbot
    exact ⟨trivial, (hmq s).mpr hs_mem_L⟩

private theorem initial_tree_isValidTree {L : Language α} {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) {eq : EquivalenceOracle L} {s : List α}
    (hq : eq.query (if mq [] then dfaTop α else dfaBot α) = some s) :
    (ClassificationTree.node []
      (.leaf (if mq [] then s else []))
      (.leaf (if mq [] then [] else s))).IsValidTree L := by
  obtain ⟨hBot, hTop⟩ := witnesses_of_initial_counterexample hmq hq
  refine ⟨?_, ⟨_, _, rfl⟩⟩
  simp only [ClassificationTree.isSeparating_node_iff, ClassificationTree.leafLabels_leaf,
    List.mem_singleton, forall_eq, List.append_nil, ClassificationTree.isSeparating_leaf, and_true]
  exact ⟨fun hm => by simp [(hmq _).mpr hm] at hBot, (hmq _).mp hTop⟩

private theorem card_leftQuotient_of_trivial {L : Language α} {b : Bool}
    (hacc : (if b then dfaTop α else dfaBot α).accepts = L) :
    Nat.card (Set.range L.leftQuotient) = 1 := by
  have hle : Nat.card (Set.range L.leftQuotient) ≤ 1 := by
    have h := card_leftQuotient_le_of_dfa hacc
    simpa [Fintype.card_punit] using h
  have hpos : 0 < Nat.card (Set.range L.leftQuotient) := by
    have hne : Nonempty (Set.range L.leftQuotient) := ⟨⟨L.leftQuotient [], ⟨[], rfl⟩⟩⟩
    have hreg : L.IsRegular := by
      rw [← hacc]
      exact Language.isRegular_iff.mpr ⟨PUnit.{u + 1}, inferInstance, _, rfl⟩
    have : Finite (Set.range L.leftQuotient) := hreg.finite_range_leftQuotient.to_subtype
    exact Nat.card_pos
  omega

private theorem trivial_result_correct [DecidableEq α] {L : Language α} {mq : List α → Bool}
    {eq : EquivalenceOracle L} (hq : eq.query (if mq [] then dfaTop α else dfaBot α) = none) :
    ((LearningResult.trivial (α := α) (mq [])).toDFA mq).accepts = L ∧
    Fintype.card (LearningResult.trivial (α := α) (mq [])).State =
      Nat.card (Set.range L.leftQuotient) ∧
    ∀ t, (LearningResult.trivial (α := α) (mq [])).tree? = some t → t.IsValidTree L := by
  have hacc := eq.accepts_eq_of_none hq
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · cases hinit : mq [] <;> simp only [LearningResult.toDFA, hinit, ↓reduceIte,
      Bool.false_eq_true] at hacc ⊢ <;> exact hacc
  · have hc := card_leftQuotient_of_trivial hacc
    rw [hc]
    exact Fintype.card_punit

/-- Termination, correctness, and exact Myhill–Nerode minimality of Classic Kearns–Vazirani
(Algorithm 1, `alg:classickv`, `main.tex:285-302`) for any fuel budget `fuel` satisfying
`Nat.card (Set.range L.leftQuotient) ≤ fuel + 2`. -/
theorem classicKVFuel_correct [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    {mq : List α → Bool} (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L)
    {fuel : ℕ} (hfuel : Nat.card (Set.range L.leftQuotient) ≤ fuel + 2) :
    let res := classicKVFuel mq eq fuel
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) := by
  dsimp only
  generalize hres : classicKVFuel mq eq fuel = res
  cases hq : eq.query (if mq [] then dfaTop α else dfaBot α) with
  | none =>
    have hstep : classicKVFuel mq eq fuel = .trivial (mq []) := by simp [classicKVFuel, hq]
    rw [hstep] at hres
    subst hres
    exact trivial_result_correct hq
  | some s =>
    have htree_eq :
        (if mq [] then ClassificationTree.node [] (.leaf s) (.leaf [])
         else ClassificationTree.node [] (.leaf []) (.leaf s)) =
        ClassificationTree.node []
          (.leaf (if mq [] then s else []))
          (.leaf (if mq [] then [] else s)) := by
      cases mq [] <;> rfl
    have hstep : classicKVFuel mq eq fuel = .fromTree (kvLoop mq eq fuel
        (ClassificationTree.node []
          (.leaf (if mq [] then s else []))
          (.leaf (if mq [] then [] else s)))) := by
      simp [classicKVFuel, hq, htree_eq]
    rw [hstep] at hres
    subst hres
    have hv0 := initial_tree_isValidTree hmq hq
    have hbound : Nat.card (Set.range L.leftQuotient) ≤
        (ClassificationTree.node [] (.leaf (if mq [] then s else []))
          (.leaf (if mq [] then [] else s))).numLeaves + fuel := by
      rw [ClassificationTree.numLeaves_node, ClassificationTree.numLeaves_leaf,
        ClassificationTree.numLeaves_leaf]
      omega
    obtain ⟨_, hacc, hv, hnum, _⟩ := kvLoop_terminates hL hmq eq fuel hv0 hbound
    refine ⟨hacc, ?_, fun t ht => by cases ht; exact hv⟩
    rw [LearningResult.card_state_fromTree hv.1.nodupLeaves]
    exact hnum

/-- Correctness and minimality of `classicKV` (Algorithm 1, `alg:classickv`,
`main.tex:285-302`). -/
theorem classicKV_correct [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    {mq : List α → Bool} (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    let res := classicKV mq eq
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) :=
  classicKVFuel_correct hL hmq eq (by omega)

/-- Correctness and `Cslib` minimality (`IsMinimalAutomaton`) of `classicKV`. -/
theorem classicKV_minimal_da {β : Type} [DecidableEq β] {L : Language β} (hL : L.IsRegular)
    {mq : List β → Bool} (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    ((classicKV mq eq).toDA mq).IsMinimalAutomaton L := by
  obtain ⟨hacc, _, htree⟩ := classicKV_correct hL hmq eq
  have hlang : Cslib.Automata.Acceptor.language ((classicKV mq eq).toDA mq) = L := by
    rw [LearningResult.language_toDA, hacc]
  refine ⟨hlang, ?_⟩
  have hge : Nat.card L.NerodeQuotient ≤ Nat.card (classicKV mq eq).State := by
    have hmin := Language.dfa_num_state_min (M := (classicKV mq eq).toDA mq)
    rwa [hlang] at hmin
  have hle : Nat.card (classicKV mq eq).State ≤ Nat.card L.NerodeQuotient := by
    cases hres : classicKV mq eq with
    | trivial _ =>
      have : Finite L.NerodeQuotient := hL.finite_nerodeQuotient
      have : Nonempty L.NerodeQuotient := ⟨⟦[]⟧⟩
      have hpos : 0 < Nat.card L.NerodeQuotient := Nat.card_pos
      rw [LearningResult.State, Nat.card_eq_fintype_card, Fintype.card_punit]
      exact hpos
    | fromTree t =>
      have hv := htree t (by simp [hres, LearningResult.tree?])
      have hcard_eq : Nat.card (LearningResult.fromTree t).State = t.numLeaves := by
        simp [LearningResult.State, Nat.card_eq_fintype_card, Fintype.card_coe,
          hv.1.nodupLeaves.card_leaves]
      rw [hcard_eq]
      exact hv.1.numLeaves_le_card_nerodeQuotient hL
  exact le_antisymm hle hge

/-- Termination, correctness, and minimality of Algorithm 2 (`alg:incremental`,
`main.tex:343-364, 368-375`) under the exact condition that when a previous tree is supplied it has
distinct leaves and its `minimizeTree` retains the root classifier `[]`. -/
theorem incrementalKVFuel_correct_of_rootIsNil [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    {prevTree : Option (ClassificationTree α)} {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L)
    (hprev : ∀ prev, prevTree = some prev →
      prev.NodupLeaves ∧ (prev.minimizeTree mq).RootIsNil)
    {fuel : ℕ} (hfuel : Nat.card (Set.range L.leftQuotient) ≤ fuel + 1) :
    let res := incrementalKVFuel prevTree mq eq fuel
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) := by
  dsimp only
  generalize hres : incrementalKVFuel prevTree mq eq fuel = res
  cases hq : eq.query (if mq [] then dfaTop α else dfaBot α) with
  | none =>
    have hstep : incrementalKVFuel prevTree mq eq fuel = .trivial (mq []) := by
      simp [incrementalKVFuel, hq]
    rw [hstep] at hres
    subst hres
    exact trivial_result_correct hq
  | some s =>
    cases prevTree with
    | none =>
      have htree_eq :
          (if mq [] then ClassificationTree.node [] (.leaf s) (.leaf [])
           else ClassificationTree.node [] (.leaf []) (.leaf s)) =
          ClassificationTree.node []
            (.leaf (if mq [] then s else []))
            (.leaf (if mq [] then [] else s)) := by
        cases mq [] <;> rfl
      have hstep : incrementalKVFuel none mq eq fuel = .fromTree (kvLoop mq eq fuel
          (ClassificationTree.node []
            (.leaf (if mq [] then s else []))
            (.leaf (if mq [] then [] else s)))) := by
        simp [incrementalKVFuel, hq, htree_eq]
      rw [hstep] at hres
      subst hres
      have hv0 := initial_tree_isValidTree hmq hq
      have hbound : Nat.card (Set.range L.leftQuotient) ≤
          (ClassificationTree.node [] (.leaf (if mq [] then s else []))
            (.leaf (if mq [] then [] else s))).numLeaves + fuel := by
        rw [ClassificationTree.numLeaves_node, ClassificationTree.numLeaves_leaf,
          ClassificationTree.numLeaves_leaf]
        omega
      obtain ⟨_, hacc, hv, hnum, _⟩ := kvLoop_terminates hL hmq eq fuel hv0 hbound
      refine ⟨hacc, ?_, fun t ht => by cases ht; exact hv⟩
      rw [LearningResult.card_state_fromTree hv.1.nodupLeaves]
      exact hnum
    | some prev =>
      have hstep : incrementalKVFuel (some prev) mq eq fuel =
          .fromTree (kvLoop mq eq fuel (prev.minimizeTree mq)) := by
        simp [incrementalKVFuel, hq]
      rw [hstep] at hres
      subst hres
      obtain ⟨hnd, hroot⟩ := hprev prev rfl
      have hv0 : (prev.minimizeTree mq).IsValidTree L := ⟨hnd.minimizeTree_isSeparating hmq, hroot⟩
      have hpos : 1 ≤ (prev.minimizeTree mq).numLeaves := (prev.minimizeTree mq).numLeaves_pos
      have hbound : Nat.card (Set.range L.leftQuotient) ≤ (prev.minimizeTree mq).numLeaves + fuel :=
        by omega
      obtain ⟨_, hacc, hv, hnum, _⟩ := kvLoop_terminates hL hmq eq fuel hv0 hbound
      refine ⟨hacc, ?_, fun t ht => by cases ht; exact hv⟩
      rw [LearningResult.card_state_fromTree hv.1.nodupLeaves]
      exact hnum

/-- Corollary for Algorithm 2 when `prev = node [] lt rt` has distinct leaves and at least one
self-sifting leaf survives on each side of the root. -/
theorem incrementalKV_correct_of_surviving_leaves [DecidableEq α] {L : Language α}
    (hL : L.IsRegular) {lt rt : ClassificationTree α} {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L)
    (hnd : (ClassificationTree.node [] lt rt).NodupLeaves)
    (hl : ∃ x ∈ lt.leaves, (ClassificationTree.node [] lt rt).sift mq x.label = x)
    (hr : ∃ y ∈ rt.leaves, (ClassificationTree.node [] lt rt).sift mq y.label = y) :
    let res := incrementalKV (some (.node [] lt rt)) mq eq
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) := by
  refine incrementalKVFuel_correct_of_rootIsNil hL hmq eq ?_ (by omega)
  intro prev hprev
  cases hprev
  exact ⟨hnd, (hnd.minimizeTree_isValidTree_of_surviving_leaves hmq hl hr).2⟩

/-- Unconditional termination, correctness, and exact Myhill–Nerode minimality of the
root-preserving repaired Incremental algorithm for ANY regular language `L` and ANY optional
previous classification tree `prevTree`. -/
theorem incrementalKVRepairedFuel_correct [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    (prevTree : Option (ClassificationTree α)) {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L)
    {fuel : ℕ} (hfuel : Nat.card (Set.range L.leftQuotient) ≤ fuel + 2) :
    let res := incrementalKVRepairedFuel prevTree mq eq fuel
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) := by
  dsimp only
  generalize hres : incrementalKVRepairedFuel prevTree mq eq fuel = res
  cases hq : eq.query (if mq [] then dfaTop α else dfaBot α) with
  | none =>
    have hstep : incrementalKVRepairedFuel prevTree mq eq fuel = .trivial (mq []) := by
      simp [incrementalKVRepairedFuel, hq]
    rw [hstep] at hres
    subst hres
    exact trivial_result_correct hq
  | some s =>
    obtain ⟨hBot, hTop⟩ := witnesses_of_initial_counterexample hmq hq
    let wBot := if mq [] then s else []
    let wTop := if mq [] then [] else s
    let tree0 :=
      match prevTree with
      | none => ClassificationTree.node [] (.leaf wBot) (.leaf wTop)
      | some prev => prev.pruneWithRoot mq wBot wTop
    have hstep : incrementalKVRepairedFuel prevTree mq eq fuel =
        .fromTree (kvLoop mq eq fuel tree0) := by
      simp [incrementalKVRepairedFuel, hq, tree0, wBot, wTop]
    rw [hstep] at hres
    subst hres
    have hv0 : tree0.IsValidTree L := by
      cases prevTree with
      | none => exact initial_tree_isValidTree hmq hq
      | some prev => exact prev.pruneWithRoot_isValidTree hmq hBot hTop
    have hnum_ge : 2 ≤ tree0.numLeaves := by
      obtain ⟨lt, rt, hEq⟩ := hv0.2
      rw [hEq, ClassificationTree.numLeaves_node]
      have h1 := lt.numLeaves_pos
      have h2 := rt.numLeaves_pos
      omega
    have hbound : Nat.card (Set.range L.leftQuotient) ≤ tree0.numLeaves + fuel := by omega
    obtain ⟨_, hacc, hv, hnum, _⟩ := kvLoop_terminates hL hmq eq fuel hv0 hbound
    refine ⟨hacc, ?_, fun t ht => by cases ht; exact hv⟩
    rw [LearningResult.card_state_fromTree hv.1.nodupLeaves]
    exact hnum

/-- Unconditional correctness and minimality of `incrementalKVRepaired`. -/
theorem incrementalKVRepaired_correct [DecidableEq α] {L : Language α} (hL : L.IsRegular)
    (prevTree : Option (ClassificationTree α)) {mq : List α → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    let res := incrementalKVRepaired prevTree mq eq
    (res.toDFA mq).accepts = L ∧
    Fintype.card res.State = Nat.card (Set.range L.leftQuotient) ∧
    (∀ t, res.tree? = some t → t.IsValidTree L) :=
  incrementalKVRepairedFuel_correct hL prevTree hmq eq (by omega)

/-- Unconditional `Cslib` minimality (`IsMinimalAutomaton`) of `incrementalKVRepaired`. -/
theorem incrementalKVRepaired_minimal_da {β : Type} [DecidableEq β] {L : Language β}
    (hL : L.IsRegular) (prevTree : Option (ClassificationTree β)) {mq : List β → Bool}
    (hmq : ∀ w, mq w = true ↔ w ∈ L) (eq : EquivalenceOracle L) :
    ((incrementalKVRepaired prevTree mq eq).toDA mq).IsMinimalAutomaton L := by
  obtain ⟨hacc, _, htree⟩ := incrementalKVRepaired_correct hL prevTree hmq eq
  have hlang :
      Cslib.Automata.Acceptor.language ((incrementalKVRepaired prevTree mq eq).toDA mq) = L := by
    rw [LearningResult.language_toDA, hacc]
  refine ⟨hlang, ?_⟩
  have hge : Nat.card L.NerodeQuotient ≤
      Nat.card (incrementalKVRepaired prevTree mq eq).State := by
    have hmin := Language.dfa_num_state_min (M := (incrementalKVRepaired prevTree mq eq).toDA mq)
    rwa [hlang] at hmin
  have hle : Nat.card (incrementalKVRepaired prevTree mq eq).State ≤
      Nat.card L.NerodeQuotient := by
    cases hres : incrementalKVRepaired prevTree mq eq with
    | trivial _ =>
      have : Finite L.NerodeQuotient := hL.finite_nerodeQuotient
      have : Nonempty L.NerodeQuotient := ⟨⟦[]⟧⟩
      have hpos : 0 < Nat.card L.NerodeQuotient := Nat.card_pos
      rw [LearningResult.State, Nat.card_eq_fintype_card, Fintype.card_punit]
      exact hpos
    | fromTree t =>
      have hv := htree t (by simp [hres, LearningResult.tree?])
      have hcard_eq : Nat.card (LearningResult.fromTree t).State = t.numLeaves := by
        simp [LearningResult.State, Nat.card_eq_fintype_card, Fintype.card_coe,
          hv.1.nodupLeaves.card_leaves]
      rw [hcard_eq]
      exact hv.1.numLeaves_le_card_nerodeQuotient hL
  exact le_antisymm hle hge

/-- Exact equivalence between the repaired incremental algorithm and Algorithm 2 whenever both
sides of a `Node []` previous tree survive `pruneSide`. -/
theorem incrementalKVRepairedFuel_eq_incrementalKVFuel [DecidableEq α] {L : Language α}
    {lt rt l' r' : ClassificationTree α} (mq : List α → Bool) (eq : EquivalenceOracle L)
    (fuel : ℕ) (hnd : (ClassificationTree.node [] lt rt).NodupLeaves)
    (hl : lt.pruneSide mq false = some l') (hr : rt.pruneSide mq true = some r') :
    incrementalKVRepairedFuel (some (.node [] lt rt)) mq eq fuel =
      incrementalKVFuel (some (.node [] lt rt)) mq eq fuel := by
  simp only [incrementalKVRepairedFuel, incrementalKVFuel]
  cases eq.query (if mq [] then dfaTop α else dfaBot α) with
  | none => rfl
  | some s =>
    dsimp only
    rw [hnd.pruneWithRoot_eq_minimizeTree mq _ _ hl hr]

/-- Iterative adaptive learning over an evolving stream `(L n)` of target languages: step `0` runs
from scratch (`none`), and step `n + 1` reuses the classification tree learned at step `n`. -/
noncomputable def learnStream [DecidableEq α] (L : ℕ → Language α)
    (mq : ℕ → List α → Bool) (eq : ∀ n, EquivalenceOracle (L n)) : ℕ → LearningResult α
  | 0 => incrementalKVRepaired none (mq 0) (eq 0)
  | n + 1 => incrementalKVRepaired (learnStream L mq eq n).tree? (mq (n + 1)) (eq (n + 1))

/-- Every hypothesis produced by `learnStream` on a stream of regular languages accepts its
corresponding target language minimally. -/
theorem learnStream_correct [DecidableEq α] (L : ℕ → Language α)
    (hL : ∀ n, (L n).IsRegular) (mq : ℕ → List α → Bool)
    (hmq : ∀ n w, mq n w = true ↔ w ∈ L n) (eq : ∀ n, EquivalenceOracle (L n)) (n : ℕ) :
    let res := learnStream L mq eq n
    (res.toDFA (mq n)).accepts = L n ∧
    Fintype.card res.State = Nat.card (Set.range (L n).leftQuotient) := by
  cases n with
  | zero =>
    obtain ⟨h1, h2, _⟩ := incrementalKVRepaired_correct (hL 0) none (hmq 0) (eq 0)
    exact ⟨h1, h2⟩
  | succ k =>
    obtain ⟨h1, h2, _⟩ := incrementalKVRepaired_correct (hL (k + 1))
      (learnStream L mq eq k).tree? (hmq (k + 1)) (eq (k + 1))
    exact ⟨h1, h2⟩

end LoopAndAlgorithms

end Papers.arxiv_2209_00122

end
