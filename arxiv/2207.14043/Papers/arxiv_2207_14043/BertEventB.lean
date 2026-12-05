module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Stock, Atif Mashkoor, Michael
   Leuschel, Alexander Egyed, "Trace Refinement in B and Event-B", arXiv:2207.14043,
   https://arxiv.org/abs/2207.14043. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2207_14043.Defs

import Mathlib.Data.Finset.Insert

/-!
# BERT Algorithm 2: Trace Refinement for Event-B

This module formalizes Algorithm 2 (`alg:algEB`, Section 4.2, `main.tex:246–297`) of *Trace
Refinement in B and Event-B* (`arXiv:2207.14043`) with the prose-consistent set-difference
livelock filter `t \ entry(2)` (`main.tex:246, 280`; see `BertEventBAnalysis.lean` and
`README.md` `## Formalization Notes` for formal counterexamples to the literal `t ∩ entry(2)`
expression printed in line 21 of `alg:algEB`).

## Main definitions

- `Papers.arxiv_2207_14043.EBEntry`: search-state triple `(trace, remaining, seen)` matching
  `trace(entry(0), entry(1), entry(2))` in `alg:algEB` (`main.tex:255, 263`).
- `Papers.arxiv_2207_14043.whileGuard`, `Papers.arxiv_2207_14043.bertEBStepEntry`,
  `Papers.arxiv_2207_14043.bertEBStep`, `Papers.arxiv_2207_14043.bertEBRunStep`,
  `Papers.arxiv_2207_14043.bertEBIter`, `Papers.arxiv_2207_14043.bertEBHaltsAt`,
  `Papers.arxiv_2207_14043.bertEBResultAt`: step-indexed BFS execution of `FindPath` in
  `alg:algEB`.
- `Papers.arxiv_2207_14043.bertEBFinite`: terminating specialization on finite concrete state
  and operation types `[Fintype OpC] [Fintype StateC]`.
- `Papers.arxiv_2207_14043.PartialEventBRefines`: inductive invariant characterizing every
  reachable candidate entry `(trace, remaining, seen)` explored by Algorithm 2.

## Main results

- `mem_bertEBIter_iff`: exact characterization of the BFS frontier after `k` iterations.
- `bertEBResultAt_sound`: every trace returned by Algorithm 2 is a valid Event-B trace refinement
  (and hence a valid `Cslib.LTS.Execution`).
- `shortest_eventBRefinesFrom_implies_partialEventBRefines`: cycle pruning (`tran ∉ entry.seen`)
  never discards any minimum-length Event-B trace refinement.
- `bertEB_halts_at_minLength` & `mem_bertEBResultAt_minLength_iff`: completeness and exact
  minimality of Algorithm 2 (`main.tex:246`) — whenever any Event-B trace refinement exists,
  Algorithm 2 halts at the minimum possible concrete trace length `k*` and returns precisely all
  minimum-length Event-B trace refinements.
- `bertEB_zero_added_behavior_of_direct`: if a zero-added-behavior refinement of length
  `T.length` exists, Algorithm 2 halts at `T.length` and returns only zero-added-behavior
  solutions (`main.tex:246`).
- `bertEB_halts_of_finite` & `mem_bertEBFinite_iff`: guaranteed termination and exact
  minimum-length characterization on finite state/operation spaces.
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

universe u v w z

/-- Candidate search entry `trace(entry(0), entry(1), entry(2))` maintained by Algorithm 2
(`alg:algEB`, `main.tex:246, 255–286`). -/
@[ext]
structure EBEntry (OpA : Type u) (StateA : Type v) (OpC : Type w) (StateC : Type z) where
  /-- Concrete trace built so far (`entry(0)`). -/
  trace : Trace OpC StateC
  /-- Remaining abstract transitions yet to be matched (`entry(1)`). -/
  remaining : Trace OpA StateA
  /-- Already visited skip/stuttering transitions since the last direct match (`entry(2)`). -/
  seen : Finset (Transition OpC StateC)
deriving DecidableEq

/-- The `while` loop continuation condition of Algorithm 2 (`alg:algEB`, line 263):
`|currentTraces| ≠ 0 ∧ ¬∃ trace ∈ currentTraces, |trace(1)| = 0`. -/
@[expose]
def whileGuard {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (frontier : List (EBEntry OpA StateA OpC StateC)) : Bool :=
  !frontier.isEmpty && !frontier.any (fun e ↦ e.remaining.isEmpty)

theorem whileGuard_eq_true_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    {frontier : List (EBEntry OpA StateA OpC StateC)} :
    whileGuard frontier = true ↔ frontier ≠ [] ∧ ∀ e ∈ frontier, e.remaining ≠ [] := by
  simp [whileGuard, List.isEmpty_iff]

theorem whileGuard_eq_false_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    {frontier : List (EBEntry OpA StateA OpC StateC)} :
    whileGuard frontier = false ↔ frontier = [] ∨ ∃ e ∈ frontier, e.remaining = [] := by
  rw [← Bool.not_eq_true, whileGuard_eq_true_iff]
  by_cases h : frontier = []
  · simp [h]
  · simp [h]

@[simp]
theorem whileGuard_nil {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z} :
    whileGuard ([] : List (EBEntry OpA StateA OpC StateC)) = false := rfl

@[simp]
theorem whileGuard_singleton_nil {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (tr : Trace OpC StateC) (seen : Finset (Transition OpC StateC)) :
    whileGuard [({ trace := tr, remaining := [], seen := seen } :
      EBEntry OpA StateA OpC StateC)] = false := rfl

@[simp]
theorem whileGuard_singleton_cons {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (tr : Trace OpC StateC) (a : Transition OpA StateA) (rest : Trace OpA StateA)
    (seen : Finset (Transition OpC StateC)) :
    whileGuard [({ trace := tr, remaining := a :: rest, seen := seen } :
      EBEntry OpA StateA OpC StateC)] = true := rfl

/-- Expansion of a single candidate `entry` in one iteration of Algorithm 2 (`alg:algEB`,
lines 269–286), using the prose-consistent set-difference livelock filter `tran ∉ entry.seen`
(`main.tex:246, 280`). -/
@[expose]
def bertEBStepEntry {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (entry : EBEntry OpA StateA OpC StateC) :
    List (EBEntry OpA StateA OpC StateC) :=
  match entry.remaining with
  | [] => []
  | ⟨op, s⟩ :: rest =>
    let cS := lastState root entry.trace
    let directTrans : List (Transition OpC StateC) :=
      (altList op).flatMap fun op' ↦
        ((succ cS op').filter (fun s' ↦ decide (sub s s'))).map fun s' ↦ ⟨op', s'⟩
    let directEntries :=
      directTrans.map fun tran ↦ ⟨entry.trace ++ [tran], rest, ∅⟩
    let hiddenTrans : List (Transition OpC StateC) :=
      ((skipList ++ altList op).flatMap fun op' ↦
        ((succ cS op').filter (fun s' ↦ decide (stutter cS s'))).map fun s' ↦ ⟨op', s'⟩).filter
        fun tran ↦ decide (tran ∉ entry.seen)
    let hiddenEntries :=
      hiddenTrans.map fun tran ↦
        ⟨entry.trace ++ [tran], ⟨op, s⟩ :: rest, insert tran entry.seen⟩
    directEntries ++ hiddenEntries

/-- One full frontier expansion step of Algorithm 2 (`alg:algEB`, lines 265–288). -/
@[expose]
def bertEBStep {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  frontier.flatMap (bertEBStepEntry succ altList skipList sub stutter root)

/-- One guarded `while`-loop step of Algorithm 2 (`alg:algEB`, lines 263–290): expands `frontier`
while `whileGuard frontier` holds, and freezes once a solution is found or the frontier empties. -/
@[expose]
def bertEBRunStep {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  if whileGuard frontier then
    bertEBStep succ altList skipList sub stutter root frontier
  else
    frontier

/-- Initial singleton frontier `⟨trace(⟨(_, root)⟩, T, ∅)⟩` (`alg:algEB`, line 255). -/
@[expose]
def bertEBInit {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (T : Trace OpA StateA) : List (EBEntry OpA StateA OpC StateC) :=
  [⟨[], T, ∅⟩]

/-- Membership in `bertEBInit T`. -/
@[simp]
theorem mem_bertEBInit_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    {T : Trace OpA StateA} {e : EBEntry OpA StateA OpC StateC} :
    e ∈ bertEBInit T ↔ e = ⟨[], T, ∅⟩ := by
  simp [bertEBInit]

/-- The initial frontier is duplicate-free. -/
theorem bertEBInit_nodup {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (T : Trace OpA StateA) : (bertEBInit (OpC := OpC) (StateC := StateC) T).Nodup := by
  simp [bertEBInit]

/-- Unfolding a singleton `bertEBInit` as a list literal. -/
theorem bertEBInit_eq_singleton {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (T : Trace OpA StateA) :
    (bertEBInit (OpC := OpC) (StateC := StateC) T) = [⟨[], T, ∅⟩] := rfl

/-- Membership in one full frontier step `bertEBStep`. -/
theorem mem_bertEBStep_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {frontier : List (EBEntry OpA StateA OpC StateC)}
    {e' : EBEntry OpA StateA OpC StateC} :
    e' ∈ bertEBStep succ altList skipList sub stutter root frontier ↔
      ∃ e ∈ frontier, e' ∈ bertEBStepEntry succ altList skipList sub stutter root e := by
  simp [bertEBStep]

/-- Guarded step when `whileGuard frontier = true`. -/
theorem bertEBRunStep_of_true {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {frontier : List (EBEntry OpA StateA OpC StateC)}
    (hg : whileGuard frontier = true) :
    bertEBRunStep succ altList skipList sub stutter root frontier =
      bertEBStep succ altList skipList sub stutter root frontier := by
  simp [bertEBRunStep, hg]

/-- Guarded step when `whileGuard frontier = false`. -/
theorem bertEBRunStep_of_false {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {frontier : List (EBEntry OpA StateA OpC StateC)}
    (hg : whileGuard frontier = false) :
    bertEBRunStep succ altList skipList sub stutter root frontier = frontier := by
  simp [bertEBRunStep, hg]

/-- The frontier `currentTraces` after `k` guarded iterations of Algorithm 2. -/
@[expose]
def bertEBIter {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) :
    List (EBEntry OpA StateA OpC StateC) :=
  (bertEBRunStep succ altList skipList sub stutter root)^[k] (bertEBInit T)

/-- Zero iterations of Algorithm 2 return `bertEBInit T`. -/
@[simp]
theorem bertEBIter_zero {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) :
    bertEBIter succ altList skipList sub stutter root 0 T = bertEBInit T := rfl

/-- Step recurrence for `bertEBIter`. -/
theorem bertEBIter_succ {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) :
    bertEBIter succ altList skipList sub stutter root (k + 1) T =
      bertEBRunStep succ altList skipList sub stutter root
        (bertEBIter succ altList skipList sub stutter root k T) :=
  Function.iterate_succ_apply' ..

/-- Predicate asserting that Algorithm 2 has terminated by iteration `k` (`whileGuard = false`). -/
def bertEBHaltsAt {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) : Prop :=
  whileGuard (bertEBIter succ altList skipList sub stutter root k T) = false

/-- Characterization of `bertEBHaltsAt` in terms of `whileGuard`. -/
theorem bertEBHaltsAt_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC}
    {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {k : ℕ} {T : Trace OpA StateA} :
    bertEBHaltsAt succ altList skipList sub stutter root k T ↔
      whileGuard (bertEBIter succ altList skipList sub stutter root k T) = false :=
  Iff.rfl

/-- Solutions extracted at iteration `k` (`alg:algEB`, line 292):
`{trace | trace ∈ currentTraces ∧ |trace(1)| = 0}`. -/
@[expose]
def bertEBResultAt {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) :
    List (Trace OpC StateC) :=
  ((bertEBIter succ altList skipList sub stutter root k T).filter
    (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace

/-- Once Algorithm 2 has halted at iteration `k`, all subsequent iterations `n ≥ k` leave the
frontier unchanged. -/
theorem bertEBIter_eq_of_halts {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA} {k n : ℕ}
    (hhalts : bertEBHaltsAt succ altList skipList sub stutter root k T) (hkn : k ≤ n) :
    bertEBIter succ altList skipList sub stutter root n T =
      bertEBIter succ altList skipList sub stutter root k T := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    simp only [bertEBIter, Function.iterate_succ_apply'] at ih ⊢
    rw [ih]
    unfold bertEBHaltsAt bertEBIter at hhalts
    simp [bertEBRunStep, hhalts]

/-- Halting is monotone in the iteration count. -/
theorem bertEBHaltsAt_mono {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA} {k n : ℕ}
    (hhalts : bertEBHaltsAt succ altList skipList sub stutter root k T) (hkn : k ≤ n) :
    bertEBHaltsAt succ altList skipList sub stutter root n T := by
  unfold bertEBHaltsAt
  rw [bertEBIter_eq_of_halts hhalts hkn]
  exact hhalts

/-- Results stabilize once Algorithm 2 halts. -/
theorem bertEBResultAt_eq_of_halts {OpA : Type u} {StateA : Type v} {OpC : Type w}
    {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC} {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA} {k n : ℕ}
    (hhalts : bertEBHaltsAt succ altList skipList sub stutter root k T) (hkn : k ≤ n) :
    bertEBResultAt succ altList skipList sub stutter root n T =
      bertEBResultAt succ altList skipList sub stutter root k T := by
  simp only [bertEBResultAt, bertEBIter_eq_of_halts hhalts hkn]

/-! ### Inductive Search-State Invariant `PartialEventBRefines` -/

/-- Reachable search states of Algorithm 2 (`alg:algEB`) starting from `⟨[], T, ∅⟩` at concrete
state `root`, recording direct refinement transitions (which consume one abstract transition and
clear `seen`) and cycle-free skip/stuttering transitions (which preserve `remaining` and insert
into `seen`). -/
inductive PartialEventBRefines {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (ltsC : LTS StateC OpC) (sub : StateA → StateC → Prop) (stutter : StateC → StateC → Prop)
    (alt : OpA → Set OpC) (skip : Set OpC) (root : StateC) (T : Trace OpA StateA) :
    EBEntry OpA StateA OpC StateC → Prop where
  /-- Initial entry `⟨[], T, ∅⟩`. -/
  | start :
      PartialEventBRefines ltsC sub stutter alt skip root T ⟨[], T, ∅⟩
  /-- One direct refinement step consuming the head abstract transition `(op, s)` and resetting
  `seen` to `∅`. -/
  | stepDirect {tr : Trace OpC StateC} {op : OpA} {s : StateA}
      {rest : Trace OpA StateA} {seen : Finset (Transition OpC StateC)}
      {op' : OpC} {s' : StateC}
      (hprev : PartialEventBRefines ltsC sub stutter alt skip root T ⟨tr, ⟨op, s⟩ :: rest, seen⟩)
      (halt : op' ∈ alt op)
      (htr : ltsC.Tr (lastState root tr) op' s')
      (hsub : sub s s') :
      PartialEventBRefines ltsC sub stutter alt skip root T ⟨tr ++ [⟨op', s'⟩], rest, ∅⟩
  /-- One unseen `skip`-refining or stuttering step keeping `remaining` unchanged and recording
  `⟨op', s'⟩` in `seen`. -/
  | stepHidden {tr : Trace OpC StateC} {op : OpA} {s : StateA}
      {rest : Trace OpA StateA} {seen : Finset (Transition OpC StateC)}
      {op' : OpC} {s' : StateC}
      (hprev : PartialEventBRefines ltsC sub stutter alt skip root T ⟨tr, ⟨op, s⟩ :: rest, seen⟩)
      (hkind : op' ∈ skip ∨ op' ∈ alt op)
      (htr : ltsC.Tr (lastState root tr) op' s')
      (hstut : stutter (lastState root tr) s')
      (hnotseen : ⟨op', s'⟩ ∉ seen) :
      PartialEventBRefines ltsC sub stutter alt skip root T
        ⟨tr ++ [⟨op', s'⟩], ⟨op, s⟩ :: rest, insert ⟨op', s'⟩ seen⟩

/-- Every reachable entry in `PartialEventBRefines` has `remaining.length ≤ T.length`. -/
theorem PartialEventBRefines.remaining_length_le {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e) :
    e.remaining.length ≤ T.length := by
  induction h with
  | start => exact le_refl _
  | stepDirect _ _ _ _ ih =>
    dsimp only at ih ⊢
    simp only [List.length_cons] at ih
    omega
  | stepHidden _ _ _ _ _ ih => exact ih

/-- Combining a reachable partial entry `⟨tr, rem, seen⟩` with a valid Event-B refinement `T_tail`
of the remaining abstract trace `rem` from `lastState root tr` yields a valid Event-B refinement
`tr ++ T_tail` of the entire trace `T`. -/
theorem PartialEventBRefines.complete_to_eventBRefinesFrom {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (hpre : PartialEventBRefines ltsC sub stutter alt skip root T e)
    {T_tail : Trace OpC StateC}
    (hsuf : EventBRefinesFrom ltsC sub stutter alt skip (lastState root e.trace)
      e.remaining T_tail) :
    EventBRefinesFrom ltsC sub stutter alt skip root T (e.trace ++ T_tail) := by
  induction hpre generalizing T_tail with
  | start =>
    simpa using hsuf
  | @stepDirect tr op s rest seen op' s' _ halt htr hsub ih =>
    simp only [lastState_append_singleton] at hsuf
    have hstep : EventBRefinesFrom ltsC sub stutter alt skip (lastState root tr)
        (⟨op, s⟩ :: rest) (⟨op', s'⟩ :: T_tail) :=
      EventBRefinesFrom.direct halt htr hsub hsuf
    simpa [List.append_assoc] using ih hstep
  | @stepHidden tr op s rest seen op' s' _ hkind htr hstut _ ih =>
    simp only [lastState_append_singleton] at hsuf
    have hstep : EventBRefinesFrom ltsC sub stutter alt skip (lastState root tr)
        (⟨op, s⟩ :: rest) (⟨op', s'⟩ :: T_tail) :=
      EventBRefinesFrom.hidden hkind htr hstut hsuf
    simpa [List.append_assoc] using ih hstep

/-- Soundness of `PartialEventBRefines`: any reachable entry with empty `remaining` gives a valid
Event-B trace refinement of `T`. -/
theorem PartialEventBRefines.to_eventBRefinesFrom {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (hpre : PartialEventBRefines ltsC sub stutter alt skip root T e)
    (hrem : e.remaining = []) :
    EventBRefinesFrom ltsC sub stutter alt skip root T e.trace := by
  have h := hpre.complete_to_eventBRefinesFrom (T_tail := []) (by rw [hrem]; exact .nil _)
  simpa using h

/-- Prefix reachability: if `e` is reachable in `PartialEventBRefines`, then for every
`j ≤ e.trace.length` there exists a reachable entry `e_j` of trace length `j` with `e_j` a step
along the derivation of `e`. -/
theorem PartialEventBRefines.exists_length_le {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e)
    {j : ℕ} (hj : j ≤ e.trace.length) :
    ∃ e' : EBEntry OpA StateA OpC StateC,
      PartialEventBRefines ltsC sub stutter alt skip root T e' ∧ e'.trace.length = j := by
  induction h with
  | start =>
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨⟨[], T, ∅⟩, .start, hj0.symm⟩
  | @stepDirect tr _ _ _ _ _ _ hprev halt htr hsub ih =>
    dsimp only at hj ih
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j ≤ tr.length
    · exact ih hlt
    · have heq : j = tr.length + 1 := by omega
      exact ⟨_, .stepDirect hprev halt htr hsub, by simp [heq]⟩
  | @stepHidden tr _ _ _ _ _ _ hprev hkind htr hstut hnotseen ih =>
    dsimp only at hj ih
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j ≤ tr.length
    · exact ih hlt
    · have heq : j = tr.length + 1 := by omega
      exact ⟨_, .stepHidden hprev hkind htr hstut hnotseen, by simp [heq]⟩

/-- Key cycle-excision lemma: every transition `t ∈ e.seen` recorded in a reachable partial entry
was already reached at some earlier (or current) partial entry with the exact same `remaining`
abstract trace, trace length `≤ e.trace.length`, and ending in concrete state `t.state`. -/
theorem PartialEventBRefines.mem_seen_exists_prefix {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e)
    {t : Transition OpC StateC} (ht : t ∈ e.seen) :
    ∃ (tr₀ : Trace OpC StateC) (seen₀ : Finset (Transition OpC StateC)),
      PartialEventBRefines ltsC sub stutter alt skip root T ⟨tr₀, e.remaining, seen₀⟩ ∧
      tr₀.length ≤ e.trace.length ∧
      lastState root tr₀ = t.state := by
  induction h with
  | start => simp at ht
  | stepDirect => simp at ht
  | @stepHidden tr op s rest seen op' s' hprev hkind htr hstut hnotseen ih =>
    rw [Finset.mem_insert] at ht
    rcases ht with rfl | hmem
    · refine ⟨tr ++ [⟨op', s'⟩], insert ⟨op', s'⟩ seen,
        .stepHidden hprev hkind htr hstut hnotseen, le_refl _, by simp⟩
    · obtain ⟨tr₀, seen₀, hpre₀, hlen₀, hlast₀⟩ := ih hmem
      exact ⟨tr₀, seen₀, hpre₀, le_trans hlen₀ (by simp), hlast₀⟩

/-- Cycle-free shortest-path completeness: if `e` is a reachable partial entry and `T_tail`
completes `e` to a minimum-length Event-B trace refinement of `T`, then `e.trace ++ T_tail` is
reached by `PartialEventBRefines` with `remaining = []` (no shortest refinement is ever pruned
by `tran ∉ entry.seen`). -/
theorem shortest_extension_implies_partialEventBRefines {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (hpre : PartialEventBRefines ltsC sub stutter alt skip root T e)
    {T_tail : Trace OpC StateC}
    (hsuf : EventBRefinesFrom ltsC sub stutter alt skip (lastState root e.trace) e.remaining T_tail)
    (hmin : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
      (e.trace ++ T_tail).length ≤ T''.length) :
    ∃ seen_end : Finset (Transition OpC StateC),
      PartialEventBRefines ltsC sub stutter alt skip root T ⟨e.trace ++ T_tail, [], seen_end⟩ := by
  rcases e with ⟨tr, rem, seen⟩
  dsimp only at hsuf hmin ⊢
  generalize hc : lastState root tr = cS at hsuf
  induction hsuf generalizing tr seen with
  | nil cS =>
    exact ⟨seen, by simpa using hpre⟩
  | @direct cS s' op s op' rest T_tail' halt htr hsub hrest ih =>
    subst hc
    let tran : Transition OpC StateC := ⟨op', s'⟩
    have hpre' : PartialEventBRefines ltsC sub stutter alt skip root T
        ⟨tr ++ [tran], rest, ∅⟩ :=
      PartialEventBRefines.stepDirect hpre halt htr hsub
    have hmin' : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
        ((tr ++ [tran]) ++ T_tail').length ≤ T''.length := by
      intro T'' hT''
      simpa [tran, List.append_assoc] using hmin T'' hT''
    obtain ⟨seen_end, hend⟩ := ih (tr ++ [tran]) ∅ hpre' hmin' (by simp [tran])
    exact ⟨seen_end, by simpa [tran, List.append_assoc] using hend⟩
  | @hidden cS s' op s op' rest T_tail' hkind htr hstut hrest ih =>
    subst hc
    let tran : Transition OpC StateC := ⟨op', s'⟩
    have hnotseen : tran ∉ seen := by
      intro hmem
      obtain ⟨tr₀, seen₀, hpre₀, hlen₀, hlast₀⟩ := hpre.mem_seen_exists_prefix hmem
      have hshorter : EventBRefinesFrom ltsC sub stutter alt skip root T (tr₀ ++ T_tail') :=
        hpre₀.complete_to_eventBRefinesFrom (by simpa [tran, hlast₀] using hrest)
      have hle := hmin (tr₀ ++ T_tail') hshorter
      simp only [List.length_append, List.length_cons] at hle hlen₀
      omega
    have hpre' : PartialEventBRefines ltsC sub stutter alt skip root T
        ⟨tr ++ [tran], ⟨op, s⟩ :: rest, insert tran seen⟩ :=
      PartialEventBRefines.stepHidden hpre hkind htr hstut hnotseen
    have hmin' : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
        ((tr ++ [tran]) ++ T_tail').length ≤ T''.length := by
      intro T'' hT''
      simpa [tran, List.append_assoc] using hmin T'' hT''
    obtain ⟨seen_end, hend⟩ := ih (tr ++ [tran]) (insert tran seen) hpre' hmin' (by simp [tran])
    exact ⟨seen_end, by simpa [tran, List.append_assoc] using hend⟩

/-- Every minimum-length Event-B trace refinement of `T` is reached by `PartialEventBRefines`. -/
theorem shortest_eventBRefinesFrom_implies_partialEventBRefines {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {T' : Trace OpC StateC}
    (href : EventBRefinesFrom ltsC sub stutter alt skip root T T')
    (hmin : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
      T'.length ≤ T''.length) :
    ∃ seen_end : Finset (Transition OpC StateC),
      PartialEventBRefines ltsC sub stutter alt skip root T ⟨T', [], seen_end⟩ := by
  simpa using shortest_extension_implies_partialEventBRefines
    (e := ⟨[], T, ∅⟩) PartialEventBRefines.start (by simpa using href) (by simpa using hmin)

/-! ### Exact Frontier Characterization, Soundness, Completeness, and Minimality -/

/-- Membership characterization for a single entry expansion `bertEBStepEntry`. -/
theorem mem_bertEBStepEntry_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {e e' : EBEntry OpA StateA OpC StateC} :
    e' ∈ bertEBStepEntry succ altList skipList sub stutter root e ↔
      ∃ op s rest op' s',
        e.remaining = ⟨op, s⟩ :: rest ∧
        ltsC.Tr (lastState root e.trace) op' s' ∧
        ((op' ∈ alt op ∧ sub s s' ∧ e' = ⟨e.trace ++ [⟨op', s'⟩], rest, ∅⟩) ∨
         ((op' ∈ skip ∨ op' ∈ alt op) ∧ stutter (lastState root e.trace) s' ∧
           ⟨op', s'⟩ ∉ e.seen ∧
           e' = ⟨e.trace ++ [⟨op', s'⟩], ⟨op, s⟩ :: rest, insert ⟨op', s'⟩ e.seen⟩)) := by
  cases hrem : e.remaining with
  | nil =>
    simp [bertEBStepEntry, hrem]
  | cons head rest =>
    rcases head with ⟨op, s⟩
    simp only [bertEBStepEntry, hrem, List.mem_append, List.mem_map, List.mem_filter,
      List.mem_flatMap, decide_eq_true_eq, hsucc, halt, hskip, List.cons.injEq,
      Transition.mk.injEq]
    constructor
    · rintro (⟨tran, ⟨op', hop', s', ⟨htr, hsub⟩, rfl⟩, rfl⟩ |
              ⟨tran, ⟨⟨op', hop', s', ⟨htr, hstut⟩, rfl⟩, hnot⟩, rfl⟩)
      · exact ⟨op, s, rest, op', s', ⟨⟨rfl, rfl⟩, rfl⟩, htr, Or.inl ⟨hop', hsub, rfl⟩⟩
      · exact ⟨op, s, rest, op', s', ⟨⟨rfl, rfl⟩, rfl⟩, htr, Or.inr ⟨hop', hstut, hnot, rfl⟩⟩
    · rintro ⟨op₁, s₁, rest₁, op', s', ⟨⟨rfl, rfl⟩, rfl⟩, htr,
              ⟨hop', hsub, rfl⟩ | ⟨hkind, hstut, hnot, rfl⟩⟩
      · exact Or.inl ⟨⟨op', s'⟩, ⟨op', hop', s', ⟨htr, hsub⟩, rfl⟩, rfl⟩
      · exact Or.inr ⟨⟨op', s'⟩, ⟨⟨op', hkind, s', ⟨htr, hstut⟩, rfl⟩, hnot⟩, rfl⟩

/-- Exact BFS frontier characterization: as long as Algorithm 2 has not halted before iteration `k`,
the frontier `bertEBIter ... k T` contains precisely the `PartialEventBRefines` entries of
concrete trace length `k`. -/
theorem mem_bertEBIter_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) (k : ℕ)
    (hrun : ∀ j < k, whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true)
    (e : EBEntry OpA StateA OpC StateC) :
    e ∈ bertEBIter succ altList skipList sub stutter root k T ↔
      e.trace.length = k ∧ PartialEventBRefines ltsC sub stutter alt skip root T e := by
  induction k generalizing e with
  | zero =>
    simp only [bertEBIter, Function.iterate_zero, id_eq, bertEBInit, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, PartialEventBRefines.start⟩
    · rintro ⟨hlen, hpre⟩
      cases hpre with
      | start => rfl
      | stepDirect => simp at hlen
      | stepHidden => simp at hlen
  | succ k ih =>
    have hrun_k : whileGuard (bertEBIter succ altList skipList sub stutter root k T) = true :=
      hrun k (Nat.lt_succ_self k)
    have hrun_lt : ∀ j < k,
        whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true :=
      fun j hj ↦ hrun j (Nat.lt_succ_of_lt hj)
    have hstep_eq : bertEBIter succ altList skipList sub stutter root (k + 1) T =
        bertEBStep succ altList skipList sub stutter root
          (bertEBIter succ altList skipList sub stutter root k T) := by
      unfold bertEBIter at hrun_k ⊢
      rw [Function.iterate_succ_apply']
      simp [bertEBRunStep, hrun_k]
    rw [hstep_eq, bertEBStep, List.mem_flatMap]
    constructor
    · rintro ⟨ep, hmem_ep, hmem_e⟩
      obtain ⟨hlen_ep, hpre_ep⟩ := (ih hrun_lt ep).mp hmem_ep
      rw [mem_bertEBStepEntry_iff hsucc halt hskip] at hmem_e
      rcases hmem_e with ⟨op, s, rest, op', s', hrem, htr,
        ⟨hop', hsub, rfl⟩ | ⟨hkind, hstut, hnot, rfl⟩⟩
      · cases ep with
        | mk tr rem seen =>
          dsimp only at hrem htr hlen_ep ⊢
          subst hrem
          exact ⟨by simp [hlen_ep], PartialEventBRefines.stepDirect hpre_ep hop' htr hsub⟩
      · cases ep with
        | mk tr rem seen =>
          dsimp only at hrem htr hlen_ep hnot ⊢
          subst hrem
          exact ⟨by simp [hlen_ep],
            PartialEventBRefines.stepHidden hpre_ep hkind htr hstut hnot⟩
    · rintro ⟨hlen, hpre⟩
      cases hpre with
      | start => simp at hlen
      | @stepDirect tr op s rest seen op' s' hprev hop' htr hsub =>
        simp only [List.length_append, List.length_singleton, Nat.succ_inj] at hlen
        refine ⟨⟨tr, ⟨op, s⟩ :: rest, seen⟩, (ih hrun_lt _).mpr ⟨hlen, hprev⟩, ?_⟩
        rw [mem_bertEBStepEntry_iff hsucc halt hskip]
        exact ⟨op, s, rest, op', s', rfl, htr, Or.inl ⟨hop', hsub, rfl⟩⟩
      | @stepHidden tr op s rest seen op' s' hprev hkind htr hstut hnot =>
        simp only [List.length_append, List.length_singleton, Nat.succ_inj] at hlen
        refine ⟨⟨tr, ⟨op, s⟩ :: rest, seen⟩, (ih hrun_lt _).mpr ⟨hlen, hprev⟩, ?_⟩
        rw [mem_bertEBStepEntry_iff hsucc halt hskip]
        exact ⟨op, s, rest, op', s', rfl, htr, Or.inr ⟨hkind, hstut, hnot, rfl⟩⟩

/-- Soundness of Algorithm 2 (`alg:algEB`, `main.tex:246–297`): at every iteration `k`, every trace
returned in `bertEBResultAt ... k T` is a valid Event-B trace refinement of `T` from `root`. -/
theorem bertEBResultAt_sound {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA} {k : ℕ} {T' : Trace OpC StateC}
    (hmem : T' ∈ bertEBResultAt succ altList skipList sub stutter root k T) :
    EventBRefinesFrom ltsC sub stutter alt skip root T T' := by
  classical
  by_cases hhalt : ∃ j < k, bertEBHaltsAt succ altList skipList sub stutter root j T
  · let j₀ := Nat.find hhalt
    have hj₀_spec : j₀ < k ∧ bertEBHaltsAt succ altList skipList sub stutter root j₀ T :=
      Nat.find_spec hhalt
    have hrun : ∀ j < j₀,
        whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true := by
      intro j hj
      have hnot : ¬ (j < k ∧ bertEBHaltsAt succ altList skipList sub stutter root j T) :=
        Nat.find_min hhalt hj
      have hne : ¬ bertEBHaltsAt succ altList skipList sub stutter root j T :=
        fun hh ↦ hnot ⟨lt_trans hj hj₀_spec.1, hh⟩
      exact Bool.eq_true_of_not_eq_false hne
    rw [bertEBResultAt_eq_of_halts hj₀_spec.2 (le_of_lt hj₀_spec.1)] at hmem
    simp only [bertEBResultAt, List.mem_map, List.mem_filter, List.isEmpty_iff] at hmem
    rcases hmem with ⟨e, ⟨he_mem, he_rem⟩, rfl⟩
    exact ((mem_bertEBIter_iff hsucc halt hskip root T j₀ hrun e).mp he_mem).2.to_eventBRefinesFrom
      he_rem
  · have hrun : ∀ j < k,
        whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true := by
      intro j hj
      exact Bool.eq_true_of_not_eq_false (fun hh ↦ hhalt ⟨j, hj, hh⟩)
    simp only [bertEBResultAt, List.mem_map, List.mem_filter, List.isEmpty_iff] at hmem
    rcases hmem with ⟨e, ⟨he_mem, he_rem⟩, rfl⟩
    exact ((mem_bertEBIter_iff hsucc halt hskip root T k hrun e).mp he_mem).2.to_eventBRefinesFrom
      he_rem

/-- Completeness and exact minimum-length halting of Algorithm 2 (`alg:algEB`, `main.tex:246`):
if `k*` is the minimum concrete length among all valid Event-B trace refinements of `T`, then
Algorithm 2 stays active for all `j < k*`, halts at iteration `k*`, and returns precisely the set
of all minimum-length Event-B trace refinements of `T`. -/
theorem bertEB_halts_and_minimal_at {OpA : Type u} {StateA : Type v} {OpC : Type w}
    {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) (kStar : ℕ)
    (hex : ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧ T'.length = kStar)
    (hmin : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' → kStar ≤ T''.length) :
    (∀ j < kStar, ¬ bertEBHaltsAt succ altList skipList sub stutter root j T) ∧
    bertEBHaltsAt succ altList skipList sub stutter root kStar T ∧
    (∀ T', T' ∈ bertEBResultAt succ altList skipList sub stutter root kStar T ↔
      EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧ T'.length = kStar) := by
  obtain ⟨TStar, hTStar_ref, hTStar_len⟩ := hex
  obtain ⟨seen_end, hTStar_partial⟩ :=
    shortest_eventBRefinesFrom_implies_partialEventBRefines hTStar_ref (fun T'' h ↦
      hTStar_len ▸ hmin T'' h)
  have hrun : ∀ j < kStar,
      whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hrun_prev : ∀ i < j,
          whileGuard (bertEBIter succ altList skipList sub stutter root i T) = true :=
        fun i hi ↦ ih i hi (lt_trans hi hj)
      rw [whileGuard_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro hempty
        obtain ⟨ej, hej_pre, hej_len⟩ := hTStar_partial.exists_length_le
          (show j ≤ TStar.length by omega)
        have hmem := (mem_bertEBIter_iff hsucc halt hskip root T j hrun_prev ej).mpr
          ⟨hej_len, hej_pre⟩
        rw [hempty] at hmem
        exact List.not_mem_nil hmem
      · intro e hmem hrem
        obtain ⟨hlen_e, hpre_e⟩ :=
          (mem_bertEBIter_iff hsucc halt hskip root T j hrun_prev e).mp hmem
        have href_e := hpre_e.to_eventBRefinesFrom hrem
        have hle := hmin e.trace href_e
        omega
  refine ⟨fun j hj hh ↦ ?_, ?_, ?_⟩
  · rw [bertEBHaltsAt] at hh
    rw [hrun j hj] at hh
    exact Bool.noConfusion hh
  · rw [bertEBHaltsAt, whileGuard_eq_false_iff]
    refine Or.inr ⟨⟨TStar, [], seen_end⟩, ?_, rfl⟩
    exact (mem_bertEBIter_iff hsucc halt hskip root T kStar hrun _).mpr
      ⟨hTStar_len, hTStar_partial⟩
  · intro T'
    constructor
    · intro hmem
      have href := bertEBResultAt_sound hsucc halt hskip hmem
      simp only [bertEBResultAt, List.mem_map, List.mem_filter, List.isEmpty_iff] at hmem
      rcases hmem with ⟨e, ⟨he_mem, _⟩, rfl⟩
      have hlen := ((mem_bertEBIter_iff hsucc halt hskip root T kStar hrun e).mp he_mem).1
      exact ⟨href, hlen⟩
    · rintro ⟨href, hlen⟩
      obtain ⟨seen', hpartial'⟩ :=
        shortest_eventBRefinesFrom_implies_partialEventBRefines href (fun T'' h ↦ hlen ▸ hmin T'' h)
      simp only [bertEBResultAt, List.mem_map, List.mem_filter, List.isEmpty_iff]
      exact ⟨⟨T', [], seen'⟩,
        ⟨(mem_bertEBIter_iff hsucc halt hskip root T kStar hrun _).mpr ⟨hlen, hpartial'⟩, rfl⟩,
        rfl⟩

/-- Existence-form completeness and minimality of Algorithm 2 (`alg:algEB`, `main.tex:246`):
whenever ANY Event-B trace refinement of `T` exists, Algorithm 2 halts at some `k*` and returns
a nonempty list consisting of all minimum-length Event-B trace refinements of `T`. -/
theorem bertEB_complete_and_minimal {OpA : Type u} {StateA : Type v} {OpC : Type w}
    {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA)
    (hex : ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T') :
    ∃ kStar : ℕ,
      bertEBHaltsAt succ altList skipList sub stutter root kStar T ∧
      (bertEBResultAt succ altList skipList sub stutter root kStar T) ≠ [] ∧
      ∀ T', T' ∈ bertEBResultAt succ altList skipList sub stutter root kStar T ↔
        EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧
        ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' → T'.length ≤ T''.length := by
  classical
  have hex_len : ∃ n, ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧ T'.length = n :=
    let ⟨T', h⟩ := hex; ⟨T'.length, T', h, rfl⟩
  let kStar := Nat.find hex_len
  have hk_spec : ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧ T'.length = kStar :=
    Nat.find_spec hex_len
  have hk_min : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
      kStar ≤ T''.length := by
    intro T'' hT''
    exact Nat.find_min' hex_len ⟨T'', hT'', rfl⟩
  obtain ⟨_, hhalts, hmem_iff⟩ :=
    bertEB_halts_and_minimal_at hsucc halt hskip root T kStar hk_spec hk_min
  refine ⟨kStar, hhalts, ?_, ?_⟩
  · intro hempty
    obtain ⟨TStar, hTStar, hlen⟩ := hk_spec
    have hmem := (hmem_iff TStar).mpr ⟨hTStar, hlen⟩
    rw [hempty] at hmem
    exact List.not_mem_nil hmem
  · intro T'
    rw [hmem_iff]
    constructor
    · rintro ⟨href, hlen⟩
      exact ⟨href, fun T'' hT'' ↦ hlen ▸ hk_min T'' hT''⟩
    · rintro ⟨href, hle⟩
      obtain ⟨TStar, hTStar, hlen⟩ := hk_spec
      exact ⟨href, le_antisymm (hle TStar hTStar |>.trans_eq hlen) (hk_min T' href)⟩

/-- Zero-added-behavior guarantee (`subsec:eventB`, `main.tex:246`): if a direct Event-B trace
refinement without added `skip`/stuttering transitions (length `T.length`) exists, then
Algorithm 2 halts at iteration `T.length` and every returned trace has length `T.length`. -/
theorem bertEB_zero_added_behavior_of_direct {OpA : Type u} {StateA : Type v} {OpC : Type w}
    {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA)
    (hdirect : ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧
      T'.length = T.length) :
    bertEBHaltsAt succ altList skipList sub stutter root T.length T ∧
    (bertEBResultAt succ altList skipList sub stutter root T.length T) ≠ [] ∧
    ∀ T' ∈ bertEBResultAt succ altList skipList sub stutter root T.length T,
      T'.length = T.length := by
  have hmin : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
      T.length ≤ T''.length := fun _ h ↦ h.length_le
  obtain ⟨_, hhalts, hmem_iff⟩ :=
    bertEB_halts_and_minimal_at hsucc halt hskip root T T.length hdirect hmin
  refine ⟨hhalts, ?_, fun T' hmem ↦ ((hmem_iff T').mp hmem).2⟩
  intro hempty
  obtain ⟨T', hT', hlen⟩ := hdirect
  have hmem := (hmem_iff T').mpr ⟨hT', hlen⟩
  rw [hempty] at hmem
  exact List.not_mem_nil hmem

/-! ### Guaranteed Termination on Finite Concrete Transition Spaces -/

/-- Cardinality of `Transition OpC StateC` via `OpC × StateC`. -/
private theorem card_finset_transition_le {OpC : Type w} {StateC : Type z}
    [Fintype OpC] [Fintype StateC]
    (s : Finset (Transition OpC StateC)) :
    s.card ≤ Fintype.card OpC * Fintype.card StateC := by
  classical
  let f : Transition OpC StateC → OpC × StateC := fun t ↦ (t.op, t.state)
  have hf : Function.Injective f := by
    intro a b hab
    exact Transition.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab)
  calc s.card = (s.image f).card := (Finset.card_image_of_injective s hf).symm
    _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card OpC * Fintype.card StateC := by
      simp [Fintype.card_prod]

/-- Every reachable entry in `PartialEventBRefines` on a finite transition space has trace length
bounded by `(T.length - e.remaining.length) * (M + 1) + e.seen.card`, where
`M = Fintype.card OpC * Fintype.card StateC`. -/
theorem PartialEventBRefines.trace_length_le_of_fintype {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC] [Fintype OpC] [Fintype StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e) :
    e.trace.length ≤
      (T.length - e.remaining.length) * (Fintype.card OpC * Fintype.card StateC + 1) +
        e.seen.card := by
  set M := Fintype.card OpC * Fintype.card StateC
  induction h with
  | start => simp
  | @stepDirect tr op s rest seen op' s' hprev _ _ _ ih =>
    dsimp only at ih ⊢
    have hrem : rest.length + 1 ≤ T.length := by
      simpa using hprev.remaining_length_le
    have hcard : seen.card ≤ M := card_finset_transition_le seen
    have hdiff : T.length - rest.length = (T.length - (rest.length + 1)) + 1 := by omega
    simp only [List.length_append, List.length_singleton, Finset.card_empty, add_zero]
    simp only [List.length_cons] at ih
    rw [hdiff, Nat.add_mul, Nat.one_mul]
    omega
  | @stepHidden tr op s rest seen op' s' _ _ _ _ hnotseen ih =>
    dsimp only at ih ⊢
    simp only [List.length_append, List.length_singleton, Finset.card_insert_of_notMem hnotseen]
    omega

/-- Explicit finite-space termination bound for Algorithm 2:
`fuel = (T.length + 1) * (Fintype.card OpC * Fintype.card StateC + 1)`. -/
@[expose]
def bertEBFiniteBound {OpA : Type u} {StateA : Type v} (OpC : Type w) (StateC : Type z)
    [Fintype OpC] [Fintype StateC] (T : Trace OpA StateA) : ℕ :=
  (T.length + 1) * (Fintype.card OpC * Fintype.card StateC + 1)

/-- Computable terminating BERT for Event-B on finite state and operation spaces. -/
@[expose]
def bertEBFinite {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC] [Fintype OpC] [Fintype StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) : List (Trace OpC StateC) :=
  bertEBResultAt succ altList skipList sub stutter root (bertEBFiniteBound OpC StateC T) T

/-- Guaranteed termination of Algorithm 2 on any finite concrete transition space (even in the
presence of stuttering or `skip` cycles, thanks to `seen` cycle elimination). -/
theorem bertEB_halts_of_finite {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC] [Fintype OpC] [Fintype StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) :
    bertEBHaltsAt succ altList skipList sub stutter root (bertEBFiniteBound OpC StateC T) T := by
  by_cases hearly : ∃ j < bertEBFiniteBound OpC StateC T,
      bertEBHaltsAt succ altList skipList sub stutter root j T
  · rcases hearly with ⟨j, hj, hhalts⟩
    exact bertEBHaltsAt_mono hhalts (le_of_lt hj)
  · have hrun : ∀ j < bertEBFiniteBound OpC StateC T,
        whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true :=
      fun j hj ↦ Bool.eq_true_of_not_eq_false (fun hh ↦ hearly ⟨j, hj, hh⟩)
    rw [bertEBHaltsAt, whileGuard_eq_false_iff]
    refine Or.inl (List.eq_nil_iff_forall_not_mem.mpr fun e hmem ↦ ?_)
    obtain ⟨hlen, hpre⟩ :=
      (mem_bertEBIter_iff hsucc halt hskip root T (bertEBFiniteBound OpC StateC T) hrun e).mp hmem
    have hbound := hpre.trace_length_le_of_fintype
    have hcard : e.seen.card ≤ Fintype.card OpC * Fintype.card StateC :=
      card_finset_transition_le e.seen
    have hsub_le : T.length - e.remaining.length ≤ T.length := Nat.sub_le _ _
    have hmul : (T.length - e.remaining.length) * (Fintype.card OpC * Fintype.card StateC + 1) ≤
        T.length * (Fintype.card OpC * Fintype.card StateC + 1) :=
      Nat.mul_le_mul_right _ hsub_le
    simp only [bertEBFiniteBound, Nat.add_mul, Nat.one_mul] at hlen
    omega

/-- Complete specification of `bertEBFinite`: on any finite concrete transition space,
`bertEBFinite` returns precisely the set of all minimum-length Event-B trace refinements of `T`
(and returns `[]` iff no Event-B trace refinement of `T` exists). -/
theorem mem_bertEBFinite_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC] [Fintype OpC] [Fintype StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) (T' : Trace OpC StateC) :
    T' ∈ bertEBFinite succ altList skipList sub stutter root T ↔
      EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧
        ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
          T'.length ≤ T''.length := by
  by_cases hex : ∃ T₀, EventBRefinesFrom ltsC sub stutter alt skip root T T₀
  · classical
    have hex_len : ∃ n, ∃ T₀, EventBRefinesFrom ltsC sub stutter alt skip root T T₀ ∧
        T₀.length = n := let ⟨T₀, h₀⟩ := hex; ⟨T₀.length, T₀, h₀, rfl⟩
    let kStar := Nat.find hex_len
    have hk_spec : ∃ T₀, EventBRefinesFrom ltsC sub stutter alt skip root T T₀ ∧
        T₀.length = kStar := Nat.find_spec hex_len
    have hk_min : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
        kStar ≤ T''.length := fun T'' hT'' ↦ Nat.find_min' hex_len ⟨T'', hT'', rfl⟩
    obtain ⟨_, hhalts, hmem_iff⟩ :=
      bertEB_halts_and_minimal_at hsucc halt hskip root T kStar hk_spec hk_min
    have hk_le : kStar ≤ bertEBFiniteBound OpC StateC T := by
      obtain ⟨T₀, hT₀_ref, hT₀_len⟩ := hk_spec
      obtain ⟨seen₀, hpre₀⟩ := shortest_eventBRefinesFrom_implies_partialEventBRefines hT₀_ref
        (fun T'' hT'' ↦ hT₀_len.symm ▸ hk_min T'' hT'')
      have hbound := hpre₀.trace_length_le_of_fintype
      dsimp only at hbound
      have hcard := card_finset_transition_le seen₀
      simp only [List.length_nil, Nat.sub_zero] at hbound
      simp only [bertEBFiniteBound, Nat.add_mul, Nat.one_mul]
      omega
    rw [bertEBFinite, bertEBResultAt_eq_of_halts hhalts hk_le, hmem_iff]
    constructor
    · rintro ⟨href, hlen⟩
      exact ⟨href, fun T'' hT'' ↦ hlen.symm ▸ hk_min T'' hT''⟩
    · rintro ⟨href, hle⟩
      obtain ⟨T₀, hT₀_ref, hT₀_len⟩ := hk_spec
      exact ⟨href, le_antisymm (hle T₀ hT₀_ref |>.trans_eq hT₀_len) (hk_min T' href)⟩
  · constructor
    · intro hmem
      exact absurd ⟨T', bertEBResultAt_sound hsucc halt hskip hmem⟩ hex
    · rintro ⟨href, _⟩
      exact absurd ⟨T', href⟩ hex

end Papers.arxiv_2207_14043
