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

public import Cslib.Foundations.Semantics.LTS.OmegaExecution
public import Cslib.Foundations.Semantics.LTS.Termination
public import Papers.arxiv_2207_14043.BertEventB

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.Dedup

/-!
# Convergence, Divergence, Optimizations, and Literal-Pseudocode Analysis for BERT Event-B

This module formalizes the remaining theoretical claims for Event-B trace refinement in *Trace
Refinement in B and Event-B* (`arXiv:2207.14043`):
1. **Convergence and Termination** (Section 3.2, `main.tex:176–178`; Section 4.3, `main.tex:301`):
   an Event-B convergent variant `V : StateC → ℕ` strictly decreasing on `skip`/stuttering steps
   implies `Cslib.LTS.Terminating` on the hidden-step LTS and guarantees termination of Algorithm 2
   even on infinite concrete state spaces.
2. **Divergence without Convergence** (Section 3.2, `main.tex:176–178`; Section 4.3,
   `main.tex:301`): without convergence on an infinite state space, the hidden-step LTS admits an
   infinite `Cslib.LTS.OmegaExecution` and Algorithm 2 never halts.
3. **Practical Optimizations** (Section 4.3, `subsec:limits`, `main.tex:303`):
   - Per-iteration candidate deduplication preserves the exact set of search entries and minimal
     solutions while maintaining duplicate-free frontiers.
   - Depth-bounded mixed breadth/depth-first search with backtracking (`directFirstSearch`) is
     sound (`directFirst_sound`), complete up to the depth bound (`directFirst_complete_of_le`,
     `directFirst_complete_of_finite`), backtracks out of dead-end direct branches
     (`directFirst_backtracks_on_dead_end`), and does not always return a shortest Event-B trace
     refinement (`directFirst_not_minimal`).
4. **Formalization Notes — Literal Algorithm 2 Discrepancies** (`alg:algEB`, `main.tex:279–280`):
   - Replacing set difference `t \ entry(2)` with the literal set intersection `t ∩ entry(2)`
     printed on line 21 of `alg:algEB` makes the hidden branch permanently empty from `seen = ∅`
     (breaking completeness whenever any `skip` or stuttering step is required) and causes infinite
     livelock when `seen` starts nonempty containing a self-loop.
   - Interpreting `s' ⊑ cS` on line 20 (`main.tex:279`) as full-state inclusion (forcing `s' = cS`
     on equal domains per `valLe_antisymm_of_same_domain`) prevents any state-changing `skip` or
     stuttering transition (`eqStutter_incomplete_when_concrete_evolves`).

## Main definitions

- `Papers.arxiv_2207_14043.hiddenLTS`: the sub-LTS of `skip` and stuttering transitions.
- `Papers.arxiv_2207_14043.HasConvergentVariant`: Event-B `ℕ`-variant decreasing on every hidden
  step.
- `Papers.arxiv_2207_14043.bertEBDedupIter`: deduplicated Algorithm 2 BFS frontier.
- `Papers.arxiv_2207_14043.directFirstSearch`, `Papers.arxiv_2207_14043.directFirstResultAt`:
  depth-bounded mixed breadth/depth-first search with backtracking (`main.tex:303`).
- `Papers.arxiv_2207_14043.bertEBStepEntryLiteralInter`, `bertEBIterLiteralInter`: literal
  `t ∩ entry(2)` variant of Algorithm 2 (`main.tex:280`).

## Main results

- `HasConvergentVariant.hiddenLTS_terminating`, `bertEB_halts_of_convergent_variant`: convergence
  implies `Cslib.LTS.Terminating` and guaranteed halting of Algorithm 2 on arbitrary (possibly
  infinite) finitely branching state spaces.
- `bertEB_diverges_without_convergence`: infinite-state divergence witness with a
  `Cslib.LTS.OmegaExecution` where Algorithm 2 runs forever.
- `mem_bertEBDedupIter_iff`, `bertEBDedupIter_nodup`: exact preservation of Algorithm 2 under
  candidate deduplication (`main.tex:303`).
- `directFirst_sound`, `directFirst_complete_of_le`, `directFirst_complete_of_finite`,
  `directFirst_backtracks_on_dead_end`, `directFirst_not_minimal`: soundness, backtracking
  completeness, and non-minimality of mixed direct-first search (`main.tex:303`).
- `literalInter_hidden_empty_of_empty_seen`, `literalInter_incomplete_when_hidden_required`,
  `literalInter_livelock_of_nonempty_seen`, `eqStutter_incomplete_when_concrete_evolves`:
  counterexample theorems documenting the literal line 20–21 discrepancies in `alg:algEB`
  (`main.tex:279–280`).
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

universe u v w z

/-! ### Event-B Convergence and Infinite-State Termination (`main.tex:176–178, 301`) -/

/-- The sub-LTS consisting of all concrete `skip`-refining and stuttering transitions (preserving
the abstract state via `stutter`). -/
def hiddenLTS {OpA : Type u} {OpC : Type w} {StateC : Type z}
    (ltsC : LTS StateC OpC) (stutter : StateC → StateC → Prop)
    (alt : OpA → Set OpC) (skip : Set OpC) : LTS StateC OpC where
  Tr cS op' s' := (op' ∈ skip ∨ ∃ op, op' ∈ alt op) ∧ ltsC.Tr cS op' s' ∧ stutter cS s'

/-- Transition characterization for `hiddenLTS`. -/
theorem hiddenLTS_tr_iff {OpA : Type u} {OpC : Type w} {StateC : Type z}
    {ltsC : LTS StateC OpC} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {cS s' : StateC} {op' : OpC} :
    (hiddenLTS ltsC stutter alt skip).Tr cS op' s' ↔
      (op' ∈ skip ∨ ∃ op, op' ∈ alt op) ∧ ltsC.Tr cS op' s' ∧ stutter cS s' :=
  Iff.rfl

/-- An Event-B convergence variant (`sec:descriptionEventB`, `main.tex:176–178`): a natural-number
variant `V : StateC → ℕ` that strictly decreases on every `skip` or stuttering transition. -/
def HasConvergentVariant {OpA : Type u} {OpC : Type w} {StateC : Type z}
    (ltsC : LTS StateC OpC) (stutter : StateC → StateC → Prop)
    (alt : OpA → Set OpC) (skip : Set OpC) (V : StateC → ℕ) : Prop :=
  ∀ cS op' s', (hiddenLTS ltsC stutter alt skip).Tr cS op' s' → V s' < V cS

/-- Characterization of `HasConvergentVariant`. -/
theorem hasConvergentVariant_iff {OpA : Type u} {OpC : Type w} {StateC : Type z}
    {ltsC : LTS StateC OpC} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {V : StateC → ℕ} :
    HasConvergentVariant ltsC stutter alt skip V ↔
      ∀ cS op' s', (hiddenLTS ltsC stutter alt skip).Tr cS op' s' → V s' < V cS :=
  Iff.rfl

/-- A convergent variant guarantees `Cslib.LTS.Terminating` on the hidden-step LTS (no infinite
sequence of invisible concrete transitions can occur). -/
theorem HasConvergentVariant.hiddenLTS_terminating {OpA : Type u} {OpC : Type w} {StateC : Type z}
    {ltsC : LTS StateC OpC} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {V : StateC → ℕ}
    (hconv : HasConvergentVariant ltsC stutter alt skip V) :
    (hiddenLTS ltsC stutter alt skip).Terminating := by
  refine ⟨Relation.Terminating.iff_isEmpty_chain.mpr ⟨fun ⟨f, hf⟩ ↦ ?_⟩⟩
  have hdec : ∀ n, V (f (n + 1)) < V (f n) := by
    intro n
    obtain ⟨op', htr⟩ := hf n
    exact hconv (f n) op' (f (n + 1)) htr
  have hle : ∀ n, V (f n) + n ≤ V (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hlt := hdec k
      omega
  have := hle (V (f 0) + 1)
  omega

/-- Helper: every remaining abstract transition in a reachable `PartialEventBRefines` entry
belongs to the original trace `T`. -/
private theorem PartialEventBRefines.remaining_subset {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {root : StateC} {T : Trace OpA StateA}
    {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e) :
    ∀ a ∈ e.remaining, a ∈ T := by
  induction h with
  | start => intro a ha; exact ha
  | stepDirect _ _ _ _ ih =>
    intro a ha
    exact ih a (List.mem_cons_of_mem _ ha)
  | stepHidden _ _ _ _ _ ih => exact ih

/-- Guaranteed termination of Algorithm 2 under Event-B convergence (`sec:descriptionEventB`,
`main.tex:176–178`; `subsec:limits`, `main.tex:301`): even when `StateC` is infinite, if the
hidden transitions admit a convergent variant `V : StateC → ℕ` (and `succ`, `altList`, `skipList`
are finite enumerators), Algorithm 2 is guaranteed to halt in finitely many iterations. -/
theorem bertEB_halts_of_convergent_variant {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {V : StateC → ℕ} (hconv : HasConvergentVariant ltsC stutter alt skip V)
    (root : StateC) (T : Trace OpA StateA) :
    ∃ K : ℕ, bertEBHaltsAt succ altList skipList sub stutter root K T := by
  let allOps : List OpC := skipList ++ T.flatMap (fun t ↦ altList t.op)
  let stepFinset : Finset StateC → Finset StateC := fun F ↦
    F ∪ F.biUnion (fun cS ↦ (allOps.flatMap (fun op' ↦ succ cS op')).toFinset)
  have hsub_step : ∀ F : Finset StateC, F ⊆ stepFinset F := fun _ ↦ Finset.subset_union_left
  have hstep_mono : ∀ {F₁ F₂ : Finset StateC}, F₁ ⊆ F₂ → stepFinset F₁ ⊆ stepFinset F₂ := by
    intro F₁ F₂ h₁₂ x hx
    simp only [stepFinset, Finset.mem_union, Finset.mem_biUnion] at hx ⊢
    rcases hx with hx | ⟨cS, hcS, hx⟩
    · exact Or.inl (h₁₂ hx)
    · exact Or.inr ⟨cS, h₁₂ hcS, hx⟩
  have hiter_mono : ∀ {m n : ℕ}, m ≤ n →
      stepFinset^[m] {root} ⊆ stepFinset^[n] {root} := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ k hmk ih =>
      rw [Function.iterate_succ_apply']
      exact Finset.Subset.trans ih (hsub_step _)
  have hstep_mem : ∀ {F : Finset StateC} {cS s' : StateC} {op' : OpC},
      cS ∈ F → op' ∈ allOps → ltsC.Tr cS op' s' → s' ∈ stepFinset F := by
    intro F cS s' op' hcS hop' htr
    simp only [stepFinset, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_flatMap]
    exact Or.inr ⟨cS, hcS, op', hop', (hsucc cS op' s').mpr htr⟩
  have hreach : ∀ {e : EBEntry OpA StateA OpC StateC},
      PartialEventBRefines ltsC sub stutter alt skip root T e →
      lastState root e.trace ∈ stepFinset^[e.trace.length] {root} := by
    intro e hpre
    induction hpre with
    | start => simp
    | @stepDirect tr op s rest seen op' s' hprev hop' htr _ ih =>
      have hmemT : ⟨op, s⟩ ∈ T := hprev.remaining_subset ⟨op, s⟩ (List.mem_cons_self ..)
      have hop_all : op' ∈ allOps := by
        simp only [allOps, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨⟨op, s⟩, hmemT, (halt op op').mpr hop'⟩
      have hmem_next : s' ∈ stepFinset (stepFinset^[tr.length] {root}) :=
        hstep_mem ih hop_all htr
      simpa [Function.iterate_succ_apply'] using hmem_next
    | @stepHidden tr op s rest seen op' s' hprev hkind htr _ _ ih =>
      have hmemT : ⟨op, s⟩ ∈ T := hprev.remaining_subset ⟨op, s⟩ (List.mem_cons_self ..)
      have hop_all : op' ∈ allOps := by
        simp only [allOps, List.mem_append, List.mem_flatMap]
        rcases hkind with hsk | hal
        · exact Or.inl ((hskip op').mpr hsk)
        · exact Or.inr ⟨⟨op, s⟩, hmemT, (halt op op').mpr hal⟩
      have hmem_next : s' ∈ stepFinset (stepFinset^[tr.length] {root}) :=
        hstep_mem ih hop_all htr
      simpa [Function.iterate_succ_apply'] using hmem_next
  let B : ℕ → ℕ := Nat.rec (V root) (fun _ prev ↦ prev + 1 + (stepFinset^[prev + 1] {root}).sup V)
  have hB_mono : ∀ {m n : ℕ}, m ≤ n → B m ≤ B n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_refl _
    | succ k hmk ih => exact le_trans ih (by dsimp [B]; omega)
  have hbound : ∀ {e : EBEntry OpA StateA OpC StateC},
      PartialEventBRefines ltsC sub stutter alt skip root T e →
      e.trace.length + V (lastState root e.trace) ≤ B (T.length - e.remaining.length) := by
    intro e hpre
    induction hpre with
    | start =>
      simp [B]
    | @stepDirect tr op s rest seen op' s' hprev hop' htr hsub ih =>
      dsimp only at ih ⊢
      simp only [List.length_cons] at ih
      have hrem : rest.length + 1 ≤ T.length := by simpa using hprev.remaining_length_le
      set m := T.length - (rest.length + 1)
      have hdiff : T.length - rest.length = m + 1 := by omega
      have hlen_le : tr.length ≤ B m := by omega
      have hpre' := PartialEventBRefines.stepDirect hprev hop' htr hsub
      have hmem_s' : s' ∈ stepFinset^[B m + 1] {root} := by
        have hr := hreach hpre'
        simp only [lastState_append_singleton, List.length_append, List.length_singleton] at hr
        exact hiter_mono (Nat.succ_le_succ hlen_le) hr
      have hV_le : V s' ≤ (stepFinset^[B m + 1] {root}).sup V := Finset.le_sup hmem_s'
      have hB_succ : B (m + 1) = B m + 1 + (stepFinset^[B m + 1] {root}).sup V := rfl
      rw [hdiff, hB_succ]
      simp only [List.length_append, List.length_singleton, lastState_append_singleton]
      omega
    | @stepHidden tr op s rest seen op' s' hprev hkind htr hstut _ ih =>
      dsimp only at ih ⊢
      have hV_lt : V s' < V (lastState root tr) := by
        apply hconv (lastState root tr) op' s'
        refine ⟨?_, htr, hstut⟩
        rcases hkind with hsk | hal
        · exact Or.inl hsk
        · exact Or.inr ⟨op, hal⟩
      simp only [List.length_append, List.length_singleton, lastState_append_singleton]
      omega
  refine ⟨B T.length + 1, ?_⟩
  by_cases hearly : ∃ j < B T.length + 1,
      bertEBHaltsAt succ altList skipList sub stutter root j T
  · rcases hearly with ⟨j, hj, hhalts⟩
    exact bertEBHaltsAt_mono hhalts (le_of_lt hj)
  · have hrun : ∀ j < B T.length + 1,
        whileGuard (bertEBIter succ altList skipList sub stutter root j T) = true :=
      fun j hj ↦ Bool.eq_true_of_not_eq_false (fun hh ↦ hearly ⟨j, hj, bertEBHaltsAt_iff.mpr hh⟩)
    rw [bertEBHaltsAt_iff, whileGuard_eq_false_iff]
    refine Or.inl (List.eq_nil_iff_forall_not_mem.mpr fun e hmem ↦ ?_)
    obtain ⟨hlen, hpre⟩ :=
      (mem_bertEBIter_iff hsucc halt hskip root T (B T.length + 1) hrun e).mp hmem
    have hb := hbound hpre
    have hBm : B (T.length - e.remaining.length) ≤ B T.length := hB_mono (Nat.sub_le _ _)
    omega

/-! ### Divergence Without Convergence (`main.tex:176–178, 301`) -/

/-- Divergence witness (`sec:descriptionEventB`, `main.tex:178`; `subsec:limits`, `main.tex:301`):
on an infinite concrete state space (`ℕ`) with a non-convergent `skip`-refining event discovering
fresh states `0 → 1 → 2 → ⋯` while the target abstract transition is unreachable, the hidden-step
LTS admits an infinite `Cslib.LTS.OmegaExecution` (hence is not `Terminating`), and Algorithm 2
never halts (`∀ k, ¬ bertEBHaltsAt ... k`). -/
theorem bertEB_diverges_without_convergence :
    let ltsC : LTS ℕ Bool := ⟨fun n op m ↦ op = false ∧ m = n + 1⟩
    let succ : ℕ → Bool → List ℕ := fun n op ↦ if op = false then [n + 1] else []
    let alt : Unit → Set Bool := fun _ ↦ {true}
    let altList : Unit → List Bool := fun _ ↦ [true]
    let skip : Set Bool := {false}
    let skipList : List Bool := [false]
    let sub : Unit → ℕ → Prop := fun _ _ ↦ True
    let stutter : ℕ → ℕ → Prop := fun _ _ ↦ True
    let T : Trace Unit Unit := [⟨(), ()⟩]
    (∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s') ∧
    (∃ ss μs, (hiddenLTS ltsC stutter alt skip).OmegaExecution ss μs) ∧
    ¬ (hiddenLTS ltsC stutter alt skip).Terminating ∧
    ∀ k : ℕ, ¬ bertEBHaltsAt succ altList skipList sub stutter 0 k T := by
  intro ltsC succ alt altList skip skipList sub stutter T
  have hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s' := by
    intro cS op' s'
    cases op' <;> simp [succ, ltsC]
  have halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op := by
    intro _ op'; simp [altList, alt]
  have hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip := by
    intro op'; simp [skipList, skip]
  have hω : (hiddenLTS ltsC stutter alt skip).OmegaExecution
      (ωSequence.mk (fun n ↦ n)) (ωSequence.const false) := by
    intro n
    exact ⟨Or.inl rfl, ⟨rfl, rfl⟩, trivial⟩
  have hnotterm : ¬ (hiddenLTS ltsC stutter alt skip).Terminating := by
    intro hterm
    have hisemp := Relation.Terminating.iff_isEmpty_chain.mp hterm.terminating
    exact hisemp.false ⟨fun n ↦ n, fun n ↦ ⟨false, hω n⟩⟩
  -- For every k, construct the unique length-k partial entry reaching state k.
  have hchain : ∀ k : ℕ, ∃ (tr : Trace Bool ℕ) (seen : Finset (Transition Bool ℕ)),
      PartialEventBRefines ltsC sub stutter alt skip 0 T ⟨tr, T, seen⟩ ∧
      tr.length = k ∧
      lastState 0 tr = k ∧
      (∀ t ∈ seen, t.state ≤ k) := by
    intro k
    induction k with
    | zero =>
      exact ⟨[], ∅, .start, rfl, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨tr, seen, hpre, hlen, hlast, hseen⟩ := ih
      have hnotseen : ⟨false, k + 1⟩ ∉ seen := by
        intro hmem
        have := hseen ⟨false, k + 1⟩ hmem
        dsimp only at this
        omega
      refine ⟨tr ++ [⟨false, k + 1⟩], insert ⟨false, k + 1⟩ seen, ?_, by simp [hlen], by simp, ?_⟩
      · exact PartialEventBRefines.stepHidden hpre (Or.inl rfl)
          ⟨rfl, by simp [hlast]⟩ trivial hnotseen
      · intro t ht
        rw [Finset.mem_insert] at ht
        rcases ht with rfl | hmem
        · exact le_refl _
        · exact Nat.le_succ_of_le (hseen t hmem)
  have hno_complete : ∀ e, PartialEventBRefines ltsC sub stutter alt skip 0 T e →
      e.remaining ≠ [] := by
    intro e hpre
    induction hpre with
    | start => simp [T]
    | @stepDirect _ _ _ _ _ op' _ _ hop' htr _ _ =>
      have htrue : op' = true := hop'
      have hfalse : op' = false := htr.1
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    | stepHidden _ _ _ _ _ _ => simp
  have hnever : ∀ k : ℕ,
      whileGuard (bertEBIter succ altList skipList sub stutter 0 k T) = true := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [whileGuard_eq_true_iff]
      refine ⟨?_, ?_⟩
      · intro hempty
        obtain ⟨tr, seen, hpre, hlen, _, _⟩ := hchain k
        have hmem := (mem_bertEBIter_iff hsucc halt hskip 0 T k ih _).mpr ⟨hlen, hpre⟩
        rw [hempty] at hmem
        exact List.not_mem_nil hmem
      · intro e hmem
        exact hno_complete e ((mem_bertEBIter_iff hsucc halt hskip 0 T k ih e).mp hmem).2
  refine ⟨hsucc, ⟨ωSequence.mk (fun n ↦ n), ωSequence.const false, hω⟩, hnotterm, fun k hh ↦ ?_⟩
  rw [bertEBHaltsAt_iff, hnever k] at hh
  exact Bool.noConfusion hh

/-! ### Practical Optimizations (`subsec:limits`, `main.tex:303`) -/

/-- Guarded Algorithm 2 step with duplicate candidate pruning (`subsec:limits`, `main.tex:303`). -/
@[expose]
def bertEBDedupRunStep {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpA] [DecidableEq StateA] [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  if whileGuard frontier then
    (bertEBStep succ altList skipList sub stutter root frontier).dedup
  else
    frontier

/-- Deduplicated Algorithm 2 BFS frontier after `k` iterations (`subsec:limits`, `main.tex:303`).
-/
@[expose]
def bertEBDedupIter {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpA] [DecidableEq StateA] [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) :
    List (EBEntry OpA StateA OpC StateC) :=
  (bertEBDedupRunStep succ altList skipList sub stutter root)^[k] (bertEBInit T)

/-- Helper: `whileGuard` depends only on the set of elements in the frontier. -/
private theorem whileGuard_eq_of_mem_iff {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z}
    {f₁ f₂ : List (EBEntry OpA StateA OpC StateC)} (h : ∀ e, e ∈ f₁ ↔ e ∈ f₂) :
    whileGuard f₁ = whileGuard f₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [whileGuard_eq_true_iff]
  constructor
  · rintro ⟨hne, hall⟩
    refine ⟨?_, fun e he ↦ hall e ((h e).mpr he)⟩
    intro hnil
    apply hne
    exact List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ by
      have := (h e).mp he; rw [hnil] at this; exact List.not_mem_nil this
  · rintro ⟨hne, hall⟩
    refine ⟨?_, fun e he ↦ hall e ((h e).mp he)⟩
    intro hnil
    apply hne
    exact List.eq_nil_iff_forall_not_mem.mpr fun e he ↦ by
      have := (h e).mpr he; rw [hnil] at this; exact List.not_mem_nil this

/-- Candidate sub-trace deduplication (`subsec:limits`, `main.tex:303`) preserves the exact set of
entries at every iteration of Algorithm 2 (hence preserves halting, soundness, completeness, and
minimality) while keeping every frontier duplicate-free. -/
theorem mem_bertEBDedupIter_iff {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpA] [DecidableEq StateA] [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) (k : ℕ) (e : EBEntry OpA StateA OpC StateC) :
    e ∈ bertEBDedupIter succ altList skipList sub stutter root k T ↔
      e ∈ bertEBIter succ altList skipList sub stutter root k T := by
  induction k generalizing e with
  | zero =>
    rw [bertEBIter_zero]
    simp [bertEBDedupIter]
  | succ k ih =>
    have hguard : whileGuard (bertEBDedupIter succ altList skipList sub stutter root k T) =
        whileGuard (bertEBIter succ altList skipList sub stutter root k T) :=
      whileGuard_eq_of_mem_iff ih
    have hdedup_succ : bertEBDedupIter succ altList skipList sub stutter root (k + 1) T =
        bertEBDedupRunStep succ altList skipList sub stutter root
          (bertEBDedupIter succ altList skipList sub stutter root k T) :=
      Function.iterate_succ_apply' ..
    rw [bertEBIter_succ, hdedup_succ]
    dsimp only [bertEBDedupRunStep]
    rw [hguard]
    cases hg : whileGuard (bertEBIter succ altList skipList sub stutter root k T) with
    | false =>
      rw [bertEBRunStep_of_false hg]
      simpa using ih e
    | true =>
      rw [bertEBRunStep_of_true hg]
      simp only [ite_true, List.mem_dedup, mem_bertEBStep_iff]
      constructor
      · rintro ⟨ep, hmem, hstep⟩
        exact ⟨ep, (ih ep).mp hmem, hstep⟩
      · rintro ⟨ep, hmem, hstep⟩
        exact ⟨ep, (ih ep).mpr hmem, hstep⟩

/-- Every deduplicated frontier is duplicate-free. -/
theorem bertEBDedupIter_nodup {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpA] [DecidableEq StateA] [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) (k : ℕ) :
    (bertEBDedupIter succ altList skipList sub stutter root k T).Nodup := by
  induction k with
  | zero =>
    simpa [bertEBDedupIter] using bertEBInit_nodup (OpC := OpC) (StateC := StateC) T
  | succ k ih =>
    unfold bertEBDedupIter at ih ⊢
    rw [Function.iterate_succ_apply']
    dsimp only [bertEBDedupRunStep]
    split_ifs
    · exact List.nodup_dedup _
    · exact ih

/-- Direct-step frontier expansion for mixed breadth/depth-first search (`subsec:limits`,
`main.tex:303`): expands every entry in `frontier` by all matching direct concrete transitions. -/
@[expose]
def directFirstDirectStep {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    (succ : StateC → OpC → List StateC) (altList : OpA → List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  frontier.flatMap fun entry ↦
    match entry.remaining with
    | [] => []
    | ⟨op, s⟩ :: rest =>
      let cS := lastState root entry.trace
      ((altList op).flatMap fun op' ↦
        ((succ cS op').filter (fun s' ↦ decide (sub s s'))).map fun s' ↦ ⟨op', s'⟩).map
        fun tran ↦ ⟨entry.trace ++ [tran], rest, ∅⟩

/-- Hidden-step frontier expansion for mixed breadth/depth-first search (`subsec:limits`,
`main.tex:303`): expands every entry in `frontier` by all unseen `skip`/stuttering transitions. -/
@[expose]
def directFirstHiddenStep {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC) (altList : OpA → List OpC) (skipList : List OpC)
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  frontier.flatMap fun entry ↦
    match entry.remaining with
    | [] => []
    | ⟨op, s⟩ :: rest =>
      let cS := lastState root entry.trace
      (((skipList ++ altList op).flatMap fun op' ↦
        ((succ cS op').filter (fun s' ↦ decide (stutter cS s'))).map fun s' ↦ ⟨op', s'⟩).filter
        fun tran ↦ decide (tran ∉ entry.seen)).map
        fun tran ↦ ⟨entry.trace ++ [tran], ⟨op, s⟩ :: rest, insert tran entry.seen⟩

/-- Depth-bounded mixed breadth/depth-first search with backtracking (`subsec:limits`,
`main.tex:303`): first expands `frontier` breadth-first along direct refinement steps and recurses;
if that branch returns no solution within remaining depth `fuel`, it backtracks and explores the
`skip`/stuttering transitions from `frontier`. -/
@[expose]
def directFirstSearch {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) :
    ℕ → List (EBEntry OpA StateA OpC StateC) → List (Trace OpC StateC)
  | 0, frontier =>
    (frontier.filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace
  | fuel' + 1, frontier =>
    if frontier.isEmpty then []
    else
      let done := (frontier.filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace
      if done.isEmpty then
        let directNext := directFirstDirectStep succ altList sub root frontier
        let directSols :=
          directFirstSearch succ altList skipList sub stutter root fuel' directNext
        if directSols.isEmpty then
          let hiddenNext :=
            directFirstHiddenStep succ altList skipList stutter root frontier
          directFirstSearch succ altList skipList sub stutter root fuel' hiddenNext
        else directSols
      else done

/-- Solutions returned by depth-bounded backtracking mixed direct-first search with depth limit `k`
starting from `bertEBInit T` (`subsec:limits`, `main.tex:303`). -/
@[expose]
def directFirstResultAt {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) : List (Trace OpC StateC) :=
  directFirstSearch succ altList skipList sub stutter root k (bertEBInit T)

private theorem directFirstSearch_zero {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC) (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    directFirstSearch succ altList skipList sub stutter root 0 frontier =
      (frontier.filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace := rfl

private theorem directFirstSearch_succ {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC) (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (fuel : ℕ) (frontier : List (EBEntry OpA StateA OpC StateC)) :
    directFirstSearch succ altList skipList sub stutter root (fuel + 1) frontier =
      if frontier.isEmpty then []
      else
        let done := (frontier.filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace
        if done.isEmpty then
          let directNext := directFirstDirectStep succ altList sub root frontier
          let directSols :=
            directFirstSearch succ altList skipList sub stutter root fuel directNext
          if directSols.isEmpty then
            let hiddenNext :=
              directFirstHiddenStep succ altList skipList stutter root frontier
            directFirstSearch succ altList skipList sub stutter root fuel hiddenNext
          else directSols
        else done := rfl

private theorem directFirstDirectStep_partial {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop}
    {root : StateC} {T : Trace OpA StateA}
    {frontier : List (EBEntry OpA StateA OpC StateC)}
    (hfront : ∀ e ∈ frontier, PartialEventBRefines ltsC sub stutter alt skip root T e) :
    ∀ e' ∈ directFirstDirectStep succ altList sub root frontier,
      PartialEventBRefines ltsC sub stutter alt skip root T e' := by
  intro e' he'
  simp only [directFirstDirectStep, List.mem_flatMap] at he'
  rcases he' with ⟨ep, hep_mem, hep_step⟩
  have hpre := hfront ep hep_mem
  cases hrem : ep.remaining with
  | nil => simp [hrem] at hep_step
  | cons head rest =>
    rcases head with ⟨op, s⟩
    rw [hrem] at hep_step
    simp only [List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
      hsucc, halt] at hep_step
    rcases hep_step with ⟨tran, ⟨op', hop', s', ⟨htr, hsub⟩, rfl⟩, rfl⟩
    cases ep with
    | mk tr rem seen =>
      dsimp only at hrem htr hsub ⊢
      subst hrem
      exact .stepDirect hpre hop' htr hsub

private theorem directFirstHiddenStep_partial {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA}
    {frontier : List (EBEntry OpA StateA OpC StateC)}
    (hfront : ∀ e ∈ frontier, PartialEventBRefines ltsC sub stutter alt skip root T e) :
    ∀ e' ∈ directFirstHiddenStep succ altList skipList stutter root frontier,
      PartialEventBRefines ltsC sub stutter alt skip root T e' := by
  intro e' he'
  simp only [directFirstHiddenStep, List.mem_flatMap] at he'
  rcases he' with ⟨ep, hep_mem, hep_step⟩
  have hpre := hfront ep hep_mem
  cases hrem : ep.remaining with
  | nil => simp [hrem] at hep_step
  | cons head rest =>
    rcases head with ⟨op, s⟩
    rw [hrem] at hep_step
    simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_append,
      decide_eq_true_eq, hsucc, halt, hskip] at hep_step
    rcases hep_step with ⟨tran, ⟨⟨op', hkind, s', ⟨htr, hstut⟩, rfl⟩, hnot⟩, rfl⟩
    cases ep with
    | mk tr rem seen =>
      dsimp only at hrem htr hstut hnot ⊢
      subst hrem
      exact .stepHidden hpre hkind htr hstut hnot

/-- Soundness of backtracking mixed direct-first search (`subsec:limits`, `main.tex:303`): every
trace it returns is a valid Event-B trace refinement of `T`. -/
theorem directFirst_sound {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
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
    (hmem : T' ∈ directFirstResultAt succ altList skipList sub stutter root k T) :
    EventBRefinesFrom ltsC sub stutter alt skip root T T' := by
  have hsearch : ∀ fuel frontier,
      (∀ e ∈ frontier, PartialEventBRefines ltsC sub stutter alt skip root T e) →
      ∀ T' ∈ directFirstSearch succ altList skipList sub stutter root fuel frontier,
        EventBRefinesFrom ltsC sub stutter alt skip root T T' := by
    intro fuel
    induction fuel with
    | zero =>
      intro frontier hfront T' hT'
      dsimp only [directFirstSearch] at hT'
      rw [List.mem_map] at hT'
      rcases hT' with ⟨e, he_filt, rfl⟩
      rw [List.mem_filter, List.isEmpty_iff] at he_filt
      exact (hfront e he_filt.1).to_eventBRefinesFrom he_filt.2
    | succ fuel' ih =>
      intro frontier hfront T' hT'
      dsimp only [directFirstSearch] at hT'
      split_ifs at hT' with hempty hdone hdirect
      · simp at hT'
      · exact ih _ (directFirstHiddenStep_partial hsucc halt hskip hfront) T' hT'
      · exact ih _ (directFirstDirectStep_partial hsucc halt hfront) T' hT'
      · rw [List.mem_map] at hT'
        rcases hT' with ⟨e, he_filt, rfl⟩
        rw [List.mem_filter, List.isEmpty_iff] at he_filt
        exact (hfront e he_filt.1).to_eventBRefinesFrom he_filt.2
  apply hsearch k (bertEBInit T) _ T' hmem
  intro e he
  rw [mem_bertEBInit_iff] at he
  subst he
  exact .start

private inductive StepChain {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC) (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) :
    ℕ → EBEntry OpA StateA OpC StateC → EBEntry OpA StateA OpC StateC → Prop where
  | zero (e : EBEntry OpA StateA OpC StateC) :
      StepChain succ altList skipList sub stutter root 0 e e
  | step {n : ℕ} {e₁ e₂ e₃ : EBEntry OpA StateA OpC StateC}
      (h12 : e₂ ∈ bertEBStepEntry succ altList skipList sub stutter root e₁)
      (h23 : StepChain succ altList skipList sub stutter root n e₂ e₃) :
      StepChain succ altList skipList sub stutter root (n + 1) e₁ e₃

private theorem partialEventBRefines_to_stepChain {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA} {e : EBEntry OpA StateA OpC StateC}
    (h : PartialEventBRefines ltsC sub stutter alt skip root T e) :
    StepChain succ altList skipList sub stutter root e.trace.length ⟨[], T, ∅⟩ e := by
  have stepChain_append : ∀ {n : ℕ} {e₁ e₂ e₃ : EBEntry OpA StateA OpC StateC},
      StepChain succ altList skipList sub stutter root n e₁ e₂ →
      e₃ ∈ bertEBStepEntry succ altList skipList sub stutter root e₂ →
      StepChain succ altList skipList sub stutter root (n + 1) e₁ e₃ := by
    intro n e₁ e₂ e₃ hc hstep
    induction hc with
    | zero _ => exact StepChain.step hstep (StepChain.zero _)
    | step h12 _ ih => exact StepChain.step h12 (ih hstep)
  induction h with
  | start => exact StepChain.zero _
  | @stepDirect tr op s rest seen op' s' _ halt' htr hsub ih =>
    have hstep : ⟨tr ++ [⟨op', s'⟩], rest, ∅⟩ ∈
        bertEBStepEntry succ altList skipList sub stutter root ⟨tr, ⟨op, s⟩ :: rest, seen⟩ :=
      (mem_bertEBStepEntry_iff hsucc halt hskip).mpr
        ⟨op, s, rest, op', s', rfl, htr, Or.inl ⟨halt', hsub, rfl⟩⟩
    simpa [List.length_append] using stepChain_append ih hstep
  | @stepHidden tr op s rest seen op' s' _ hkind htr hstut hnot ih =>
    have hstep : ⟨tr ++ [⟨op', s'⟩], ⟨op, s⟩ :: rest, insert ⟨op', s'⟩ seen⟩ ∈
        bertEBStepEntry succ altList skipList sub stutter root ⟨tr, ⟨op, s⟩ :: rest, seen⟩ :=
      (mem_bertEBStepEntry_iff hsucc halt hskip).mpr
        ⟨op, s, rest, op', s', rfl, htr, Or.inr ⟨hkind, hstut, hnot, rfl⟩⟩
    simpa [List.length_append] using stepChain_append ih hstep

private theorem directFirstSearch_nonempty_of_stepChain {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} :
    ∀ {fuel d : ℕ} {frontier : List (EBEntry OpA StateA OpC StateC)}
      {e e_end : EBEntry OpA StateA OpC StateC},
      e ∈ frontier →
      StepChain succ altList skipList sub stutter root d e e_end →
      e_end.remaining = [] →
      d ≤ fuel →
      directFirstSearch succ altList skipList sub stutter root fuel frontier ≠ [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro d frontier e e_end he hc hrem hd
    have hd0 : d = 0 := by omega
    subst hd0
    cases hc with
    | zero =>
      dsimp only [directFirstSearch]
      exact List.ne_nil_of_mem
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, List.isEmpty_iff.mpr hrem⟩, rfl⟩)
  | succ fuel' ih =>
    intro d frontier e e_end he hc hrem hd
    dsimp only [directFirstSearch]
    have hne : frontier.isEmpty = false := by
      cases frontier with
      | nil => simp at he
      | cons _ _ => rfl
    split_ifs with hempty hdone hdirect
    · exact absurd hempty (by simp [hne])
    · cases hc with
      | zero =>
        have hmem_done : e.trace ∈ (frontier.filter (fun x ↦ x.remaining.isEmpty)).map
            EBEntry.trace :=
          List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, List.isEmpty_iff.mpr hrem⟩, rfl⟩
        have hdone_ne : ¬((frontier.filter (fun x ↦ x.remaining.isEmpty)).map
            EBEntry.trace).isEmpty = true := by
          rw [List.isEmpty_iff]
          exact List.ne_nil_of_mem hmem_done
        exact absurd hdone hdone_ne
      | @step d' _ e₂ _ h12 h23 =>
        have hd' : d' ≤ fuel' := by omega
        rw [mem_bertEBStepEntry_iff hsucc halt hskip] at h12
        rcases h12 with ⟨op, s, rest, op', s', he_rem, htr, ⟨hop', hsub, rfl⟩ |
            ⟨hkind, hstut, hnot, rfl⟩⟩
        · have he₂_dir : ⟨e.trace ++ [⟨op', s'⟩], rest, ∅⟩ ∈
              directFirstDirectStep succ altList sub root frontier := by
            simp only [directFirstDirectStep, List.mem_flatMap]
            refine ⟨e, he, ?_⟩
            rw [he_rem]
            simp only [List.mem_map, List.mem_filter, List.mem_flatMap, decide_eq_true_eq,
              hsucc, halt]
            exact ⟨⟨op', s'⟩, ⟨op', hop', s', ⟨htr, hsub⟩, rfl⟩, rfl⟩
          have hsol := ih he₂_dir h23 hrem hd'
          exact absurd hdirect (by simp [List.isEmpty_iff, hsol])
        · have he₂_hid : ⟨e.trace ++ [⟨op', s'⟩], ⟨op, s⟩ :: rest, insert ⟨op', s'⟩ e.seen⟩ ∈
              directFirstHiddenStep succ altList skipList stutter root frontier := by
            simp only [directFirstHiddenStep, List.mem_flatMap]
            refine ⟨e, he, ?_⟩
            rw [he_rem]
            simp only [List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_append,
              decide_eq_true_eq, hsucc, halt, hskip]
            exact ⟨⟨op', s'⟩, ⟨⟨op', hkind, s', ⟨htr, hstut⟩, rfl⟩, hnot⟩, rfl⟩
          exact ih he₂_hid h23 hrem hd'
    · exact mt List.isEmpty_iff.mpr hdirect
    · exact mt List.isEmpty_iff.mpr hdone

/-- Completeness of backtracking mixed direct-first search up to depth bound `k` (`subsec:limits`,
`main.tex:303`): whenever any Event-B trace refinement of `T` exists (so a minimum-length
refinement `T_min` exists), if `T_min.length ≤ k` then `directFirstResultAt ... k T` returns a
nonempty list of valid Event-B trace refinements. -/
theorem directFirst_complete_of_le {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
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
    (hex : ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧ T'.length ≤ k) :
    directFirstResultAt succ altList skipList sub stutter root k T ≠ [] := by
  have hex_any : ∃ n, ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' ∧
      T'.length = n := by
    rcases hex with ⟨T', hT', _⟩
    exact ⟨T'.length, T', hT', rfl⟩
  classical
  let kStar := Nat.find hex_any
  obtain ⟨T_min, hTmin_ref, hTmin_len⟩ := Nat.find_spec hex_any
  have hmin : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip root T T'' →
      T_min.length ≤ T''.length := by
    intro T'' hT''
    rw [hTmin_len]
    exact Nat.find_min' hex_any ⟨T'', hT'', rfl⟩
  have hk_le : T_min.length ≤ k := by
    rcases hex with ⟨T', hT', hlen'⟩
    exact (hmin T' hT').trans hlen'
  obtain ⟨seen_end, hpart⟩ :=
    shortest_eventBRefinesFrom_implies_partialEventBRefines hTmin_ref hmin
  have hchain := partialEventBRefines_to_stepChain hsucc halt hskip hpart
  exact directFirstSearch_nonempty_of_stepChain hsucc halt hskip
    (mem_bertEBInit_iff.mpr rfl) hchain rfl hk_le

/-- Finite-space completeness of backtracking mixed direct-first search (`subsec:limits`,
`main.tex:303`): at depth bound `bertEBFiniteBound OpC StateC T`, `directFirstResultAt` returns a
nonempty list iff an Event-B trace refinement of `T` exists. -/
theorem directFirst_complete_of_finite {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    [Fintype OpC] [Fintype StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (T : Trace OpA StateA) :
    directFirstResultAt succ altList skipList sub stutter root
        (bertEBFiniteBound OpC StateC T) T ≠ [] ↔
      ∃ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' := by
  constructor
  · intro hne
    rcases List.exists_mem_of_ne_nil _ hne with ⟨T', hT'⟩
    exact ⟨T', directFirst_sound hsucc halt hskip hT'⟩
  · intro hex
    have hfin := bertEB_complete_and_minimal hsucc halt hskip root T hex
    rcases hfin with ⟨kStar, _, hres_ne, hchar⟩
    rcases List.exists_mem_of_ne_nil _ hres_ne with ⟨T_opt, hTopt_mem⟩
    have hTopt := (hchar T_opt).mp hTopt_mem
    have hmin_at := bertEB_halts_and_minimal_at hsucc halt hskip root T T_opt.length
      ⟨T_opt, hTopt.1, rfl⟩ hTopt.2
    have hhalts := bertEB_halts_of_finite (sub := sub) (stutter := stutter) hsucc halt hskip root T
    have hbound : T_opt.length ≤ bertEBFiniteBound OpC StateC T := by
      by_contra hlt
      push Not at hlt
      exact hmin_at.1 (bertEBFiniteBound OpC StateC T) hlt hhalts
    exact directFirst_complete_of_le hsucc halt hskip root T (bertEBFiniteBound OpC StateC T)
      ⟨T_opt, hTopt.1, hbound⟩

/-- Backtracking witness (`subsec:limits`, `main.tex:303`): when the immediate direct step leads to
a dead end, `directFirstSearch` backtracks out of the failed direct branch and discovers the valid
Event-B trace refinement via the `skip` branch. -/
theorem directFirst_backtracks_on_dead_end :
    let succ : Fin 5 → Fin 3 → List (Fin 5) := fun cS op ↦
      match cS.val, op.val with
      | 0, 0 => [1] -- direct `a` leads to dead end `1` (cannot execute `b`)
      | 0, 2 => [2] -- `skip` leads to viable branch
      | 2, 0 => [3] -- direct `a`
      | 3, 1 => [4] -- direct `b`
      | _, _ => []
    let ltsC : LTS (Fin 5) (Fin 3) := ⟨fun cS op s' ↦ s' ∈ succ cS op⟩
    let alt : Fin 2 → Set (Fin 3) := fun op ↦ {⟨op.val, by omega⟩}
    let altList : Fin 2 → List (Fin 3) := fun op ↦ [⟨op.val, by omega⟩]
    let skip : Set (Fin 3) := {2}
    let skipList : List (Fin 3) := [2]
    let sub : Fin 2 → Fin 5 → Prop := fun a c ↦
      (a = 0 ∧ (c = 1 ∨ c = 3)) ∨ (a = 1 ∧ c = 4)
    let stutter : Fin 5 → Fin 5 → Prop := fun _ c₂ ↦ c₂ = 2
    let T : Trace (Fin 2) (Fin 2) := [⟨0, 0⟩, ⟨1, 1⟩]
    let T_sol : Trace (Fin 3) (Fin 5) := [⟨2, 2⟩, ⟨0, 3⟩, ⟨1, 4⟩]
    directFirstResultAt succ altList skipList sub stutter 0 3 T = [T_sol] ∧
      EventBRefinesFrom ltsC sub stutter alt skip 0 T T_sol := by
  intro succ ltsC alt altList skip skipList sub stutter T T_sol
  have hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s' := fun _ _ _ ↦ Iff.rfl
  have halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op := by
    intro op op'; simp [altList, alt]
  have hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip := by
    intro op'; simp [skipList, skip]
  have hres : directFirstResultAt succ altList skipList sub stutter 0 3 T = [T_sol] := by
    let e0 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 5) := ⟨[], T, ∅⟩
    let e1 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 5) := ⟨[⟨0, 1⟩], [⟨1, 1⟩], ∅⟩
    let e2 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 5) := ⟨[⟨2, 2⟩], T, {⟨2, 2⟩}⟩
    let e3 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 5) := ⟨[⟨2, 2⟩, ⟨0, 3⟩], [⟨1, 1⟩], ∅⟩
    let e4 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 5) := ⟨T_sol, [], ∅⟩
    have hd0 : directFirstDirectStep succ altList sub 0 [e0] = [e1] := by
      simp [directFirstDirectStep, e0, e1, T, succ, altList, sub]
    have hd1 : directFirstDirectStep succ altList sub 0 [e1] = [] := by
      simp [directFirstDirectStep, e1, succ, altList, sub]
    have hh1 : directFirstHiddenStep succ altList skipList stutter 0 [e1] = [] := by
      simp [directFirstHiddenStep, e1, succ, altList, skipList, stutter]
    have hh0 : directFirstHiddenStep succ altList skipList stutter 0 [e0] = [e2] := by
      simp [directFirstHiddenStep, e0, e2, T, succ, altList, skipList, stutter]
    have hd2 : directFirstDirectStep succ altList sub 0 [e2] = [e3] := by
      simp [directFirstDirectStep, e2, e3, T, succ, altList, sub]
    have hd3 : directFirstDirectStep succ altList sub 0 [e3] = [e4] := by
      simp [directFirstDirectStep, e3, e4, T_sol, succ, altList, sub]
    have hdone0 :
        (([e0].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e0, T]
    have hdone1 :
        (([e1].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e1]
    have hdone2 :
        (([e2].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e2, T]
    have hdone3 :
        (([e3].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e3]
    have hs_nil : directFirstSearch succ altList skipList sub stutter 0 1 [] = [] := by
      rw [directFirstSearch_succ]
      simp
    have hs1 : directFirstSearch succ altList skipList sub stutter 0 2 [e1] = [] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone1, hd1, hh1, hs_nil,
        List.isEmpty_nil]
    have hs4 : directFirstSearch succ altList skipList sub stutter 0 0 [e4] = [T_sol] := by
      rw [directFirstSearch_zero]
      simp [e4]
    have hs3 : directFirstSearch succ altList skipList sub stutter 0 1 [e3] = [T_sol] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone3, hd3, hs4]
    have hs2 : directFirstSearch succ altList skipList sub stutter 0 2 [e2] = [T_sol] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone2, hd2, hs3]
    dsimp only [directFirstResultAt]
    rw [bertEBInit_eq_singleton]
    change directFirstSearch succ altList skipList sub stutter 0 3 [e0] = [T_sol]
    rw [directFirstSearch_succ]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone0, hd0, hs1,
      List.isEmpty_nil, hh0, hs2]
  exact ⟨hres, directFirst_sound hsucc halt hskip (by rw [hres]; simp)⟩

/-- Non-minimality of backtracking mixed direct-first search (`subsec:limits`, `main.tex:303`):
there exists a finite concrete machine and abstract trace `T` on which mixed direct-first search
finds a valid Event-B refinement of length 4 (entering the immediate direct branch that succeeds in
4 steps, so backtracking is not triggered), whereas BFS Algorithm 2 (`bertEBFinite`) finds the
optimal refinement of length 3 (taking one `skip` step first). -/
theorem directFirst_not_minimal :
    let succ : Fin 8 → Fin 3 → List (Fin 8) := fun cS op ↦
      match cS.val, op.val with
      | 0, 0 => [1] -- direct `a` leads to slow branch (needs 2 skips before `b`)
      | 1, 2 => [2] -- skip 1
      | 2, 2 => [3] -- skip 2
      | 3, 1 => [4] -- direct `b` (total length 4)
      | 0, 2 => [5] -- 1 skip leads to fast branch
      | 5, 0 => [6] -- direct `a`
      | 6, 1 => [7] -- direct `b` (total length 3)
      | _, _ => []
    let ltsC : LTS (Fin 8) (Fin 3) := ⟨fun cS op s' ↦ s' ∈ succ cS op⟩
    let alt : Fin 2 → Set (Fin 3) := fun op ↦ {⟨op.val, by omega⟩}
    let altList : Fin 2 → List (Fin 3) := fun op ↦ [⟨op.val, by omega⟩]
    let skip : Set (Fin 3) := {2}
    let skipList : List (Fin 3) := [2]
    let sub : Fin 2 → Fin 8 → Prop := fun a c ↦
      (a = 0 ∧ (c = 1 ∨ c = 6)) ∨ (a = 1 ∧ (c = 4 ∨ c = 7))
    let stutter : Fin 8 → Fin 8 → Prop := fun _ _ ↦ True
    let T : Trace (Fin 2) (Fin 2) := [⟨0, 0⟩, ⟨1, 1⟩]
    (∃ T_df ∈ directFirstResultAt succ altList skipList sub stutter 0 4 T,
      EventBRefinesFrom ltsC sub stutter alt skip 0 T T_df ∧ T_df.length = 4) ∧
    (∃ T_opt ∈ bertEBResultAt succ altList skipList sub stutter 0 3 T,
      EventBRefinesFrom ltsC sub stutter alt skip 0 T T_opt ∧ T_opt.length = 3) ∧
    (∀ T_df ∈ directFirstResultAt succ altList skipList sub stutter 0 4 T, T_df.length = 4) := by
  intro succ ltsC alt altList skip skipList sub stutter T
  have hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s' := fun _ _ _ ↦ Iff.rfl
  have halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op := by
    intro op op'; simp [altList, alt]
  have hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip := by
    intro op'; simp [skipList, skip]
  let T_df : Trace (Fin 3) (Fin 8) := [⟨0, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩]
  let T_opt : Trace (Fin 3) (Fin 8) := [⟨2, 5⟩, ⟨0, 6⟩, ⟨1, 7⟩]
  have hdf_eq : directFirstResultAt succ altList skipList sub stutter 0 4 T = [T_df] := by
    let e0 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 8) := ⟨[], T, ∅⟩
    let e1 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 8) := ⟨[⟨0, 1⟩], [⟨1, 1⟩], ∅⟩
    let e2 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 8) := ⟨[⟨0, 1⟩, ⟨2, 2⟩], [⟨1, 1⟩], {⟨2, 2⟩}⟩
    let e3 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 8) :=
      ⟨[⟨0, 1⟩, ⟨2, 2⟩, ⟨2, 3⟩], [⟨1, 1⟩], {⟨2, 3⟩, ⟨2, 2⟩}⟩
    let e4 : EBEntry (Fin 2) (Fin 2) (Fin 3) (Fin 8) := ⟨T_df, [], ∅⟩
    have hd0 : directFirstDirectStep succ altList sub 0 [e0] = [e1] := by
      simp [directFirstDirectStep, e0, e1, T, succ, altList, sub]
    have hd1 : directFirstDirectStep succ altList sub 0 [e1] = [] := by
      simp [directFirstDirectStep, e1, succ, altList, sub]
    have hh1 : directFirstHiddenStep succ altList skipList stutter 0 [e1] = [e2] := by
      simp [directFirstHiddenStep, e1, e2, succ, altList, skipList, stutter]
    have hd2 : directFirstDirectStep succ altList sub 0 [e2] = [] := by
      simp [directFirstDirectStep, e2, succ, altList, sub]
    have hh2 : directFirstHiddenStep succ altList skipList stutter 0 [e2] = [e3] := by
      simp [directFirstHiddenStep, e2, e3, succ, altList, skipList, stutter]
    have hd3 : directFirstDirectStep succ altList sub 0 [e3] = [e4] := by
      simp [directFirstDirectStep, e3, e4, T_df, succ, altList, sub]
    have hdone0 :
        (([e0].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e0, T]
    have hdone1 :
        (([e1].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e1]
    have hdone2 :
        (([e2].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e2]
    have hdone3 :
        (([e3].filter (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace).isEmpty = true := by
      simp [e3]
    have hs_nil2 : directFirstSearch succ altList skipList sub stutter 0 2 [] = [] := by
      rw [directFirstSearch_succ]; simp
    have hs_nil1 : directFirstSearch succ altList skipList sub stutter 0 1 [] = [] := by
      rw [directFirstSearch_succ]; simp
    have hs4 : directFirstSearch succ altList skipList sub stutter 0 0 [e4] = [T_df] := by
      rw [directFirstSearch_zero]; simp [e4]
    have hs3 : directFirstSearch succ altList skipList sub stutter 0 1 [e3] = [T_df] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone3, hd3, hs4]
    have hs2 : directFirstSearch succ altList skipList sub stutter 0 2 [e2] = [T_df] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone2, hd2, hs_nil1,
        List.isEmpty_nil, hh2, hs3]
    have hs1 : directFirstSearch succ altList skipList sub stutter 0 3 [e1] = [T_df] := by
      rw [directFirstSearch_succ]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone1, hd1, hs_nil2,
        List.isEmpty_nil, hh1, hs2]
    dsimp only [directFirstResultAt]
    rw [bertEBInit_eq_singleton]
    change directFirstSearch succ altList skipList sub stutter 0 4 [e0] = [T_df]
    rw [directFirstSearch_succ]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdone0, hd0, hs1]
  have hopt_ref : EventBRefinesFrom ltsC sub stutter alt skip 0 T T_opt := by
    refine EventBRefinesFrom.hidden (Or.inl rfl) (by simp [ltsC, succ]) trivial ?_
    refine EventBRefinesFrom.direct rfl (by simp [ltsC, succ]) (Or.inl ⟨rfl, Or.inr rfl⟩) ?_
    refine EventBRefinesFrom.direct rfl (by simp [ltsC, succ]) (Or.inr ⟨rfl, Or.inr rfl⟩) ?_
    exact EventBRefinesFrom.nil 7
  have hmin3 : ∀ T'', EventBRefinesFrom ltsC sub stutter alt skip 0 T T'' → 3 ≤ T''.length := by
    intro T'' h
    dsimp only [T] at h
    cases h with
    | @direct _ s' _ _ op' _ rest₁ halt₁ htr₁ hsub₁ hrest₁ =>
      have hop' : op' = 0 := halt₁
      subst hop'
      have hs' : s' = 1 := by simpa [ltsC, succ] using htr₁
      subst hs'
      cases hrest₁ with
      | @direct _ s₂ _ _ op₂ _ _ halt₂ htr₂ _ _ =>
        have hop₂ : op₂ = 1 := halt₂
        subst hop₂
        simp [ltsC, succ] at htr₂
      | @hidden _ s₂ _ _ op₂ _ rest₂ hkind₂ htr₂ _ hrest₂ =>
        have hstep₂ : op₂ = 2 ∧ s₂ = 2 := by
          rcases hkind₂ with hsk | hal
          · have : op₂ = 2 := hsk; subst this; exact ⟨rfl, by simpa [ltsC, succ] using htr₂⟩
          · have : op₂ = 1 := hal; subst this; simp [ltsC, succ] at htr₂
        rcases hstep₂ with ⟨rfl, rfl⟩
        have hlen := hrest₂.length_le
        simp only [List.length_cons] at hlen ⊢
        omega
    | @hidden _ _ _ _ _ _ rest₁ _ _ _ hrest₁ =>
      have hlen := hrest₁.length_le
      simp only [List.length_cons] at hlen ⊢
      omega
  have hopt_mem : T_opt ∈ bertEBResultAt succ altList skipList sub stutter 0 3 T := by
    have hmain := bertEB_halts_and_minimal_at hsucc halt hskip 0 T 3 ⟨T_opt, hopt_ref, rfl⟩ hmin3
    exact (hmain.2.2 T_opt).mpr ⟨hopt_ref, rfl⟩
  have hdf_mem : T_df ∈ directFirstResultAt succ altList skipList sub stutter 0 4 T := by
    simp [hdf_eq]
  refine ⟨⟨T_df, hdf_mem, directFirst_sound hsucc halt hskip hdf_mem, rfl⟩,
    ⟨T_opt, hopt_mem, hopt_ref, rfl⟩, ?_⟩
  intro tr htr
  rw [hdf_eq, List.mem_singleton] at htr
  subst htr
  rfl

/-! ### Formalization Notes: Literal `t ∩ entry(2)` Discrepancy (`alg:algEB`, `main.tex:280`) -/

/-- Literal version of `bertEBStepEntry` using set intersection `tran ∈ entry.seen` instead of
set difference `tran ∉ entry.seen`, matching the literal formula `t ← t ∩ entry(2)` printed on
line 21 of Algorithm 2 (`alg:algEB`, `main.tex:280`). -/
@[expose]
def bertEBStepEntryLiteralInter {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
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
        fun tran ↦ decide (tran ∈ entry.seen)
    let hiddenEntries :=
      hiddenTrans.map fun tran ↦
        ⟨entry.trace ++ [tran], ⟨op, s⟩ :: rest, insert tran entry.seen⟩
    directEntries ++ hiddenEntries

/-- Guarded iteration of the literal `t ∩ entry(2)` variant of Algorithm 2 starting from an
arbitrary initial frontier. -/
@[expose]
def bertEBIterLiteralInterFrom {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (init : List (EBEntry OpA StateA OpC StateC)) :
    List (EBEntry OpA StateA OpC StateC) :=
  (fun frontier ↦
    if whileGuard frontier then
      frontier.flatMap (bertEBStepEntryLiteralInter succ altList skipList sub stutter root)
    else
      frontier)^[k] init

/-- Result extraction for the literal `t ∩ entry(2)` variant starting from `⟨[], T, ∅⟩`. -/
@[expose]
def bertEBResultAtLiteralInter {OpA : Type u} {StateA : Type v} {OpC : Type w} {StateC : Type z}
    [DecidableEq OpC] [DecidableEq StateC]
    (succ : StateC → OpC → List StateC)
    (altList : OpA → List OpC) (skipList : List OpC)
    (sub : StateA → StateC → Prop) [∀ a c, Decidable (sub a c)]
    (stutter : StateC → StateC → Prop) [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    (root : StateC) (k : ℕ) (T : Trace OpA StateA) : List (Trace OpC StateC) :=
  ((bertEBIterLiteralInterFrom succ altList skipList sub stutter root k (bertEBInit T)).filter
    (fun e ↦ e.remaining.isEmpty)).map EBEntry.trace

/-- Discrepancy theorem 1 (`alg:algEB`, `main.tex:280`): when `entry.seen = ∅`, the literal
`t ∩ entry(2)` hidden branch yields zero hidden entries, so every successor produced by
`bertEBStepEntryLiteralInter` is a direct refinement step with `seen = ∅` and strictly shorter
`remaining`. -/
theorem literalInter_hidden_empty_of_empty_seen {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {succ : StateC → OpC → List StateC}
    {altList : OpA → List OpC} {skipList : List OpC}
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {e e' : EBEntry OpA StateA OpC StateC}
    (hseen : e.seen = ∅)
    (hmem : e' ∈ bertEBStepEntryLiteralInter succ altList skipList sub stutter root e) :
    e'.seen = ∅ ∧ e'.remaining.length + 1 = e.remaining.length ∧
      e'.trace.length = e.trace.length + 1 := by
  cases hrem : e.remaining with
  | nil => simp [bertEBStepEntryLiteralInter, hrem] at hmem
  | cons head rest =>
    rcases head with ⟨op, s⟩
    simp only [bertEBStepEntryLiteralInter, hrem, hseen, Finset.notMem_empty, decide_false,
      List.mem_append, List.mem_map, List.mem_filter, Bool.false_eq_true, and_false] at hmem
    rcases hmem with ⟨tran, _, rfl⟩ | ⟨_, hfalse, _⟩
    · simp
    · exact False.elim hfalse

/-- Discrepancy theorem 2 (`alg:algEB`, `main.tex:280`): starting from `seen = ∅`, every entry
produced at any iteration `k` of the literal `t ∩ entry(2)` variant satisfies
`e.trace.length + e.remaining.length = T.length` (no `skip` or stuttering step is ever taken).
Consequently, whenever every valid Event-B refinement of `T` requires at least one `skip` or
stuttering transition (length `> T.length`), literal Algorithm 2 returns `[]` at every iteration
`k` (failing to refine `T`). -/
theorem literalInter_incomplete_when_hidden_required {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop} [∀ c₁ c₂, Decidable (stutter c₁ c₂)]
    {root : StateC} {T : Trace OpA StateA}
    (hneed_hidden : ∀ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' →
      T.length < T'.length)
    (k : ℕ) :
    bertEBResultAtLiteralInter succ altList skipList sub stutter root k T = [] := by
  have hinv : ∀ n e,
      e ∈ bertEBIterLiteralInterFrom succ altList skipList sub stutter root n (bertEBInit T) →
      e.seen = ∅ ∧ e.trace.length + e.remaining.length = T.length ∧
        PartialEventBRefines ltsC sub stutter alt skip root T e := by
    intro n
    induction n with
    | zero =>
      intro e he
      simp only [bertEBIterLiteralInterFrom, Function.iterate_zero, id_eq, mem_bertEBInit_iff] at he
      subst he
      exact ⟨rfl, by simp, .start⟩
    | succ n ih =>
      intro e he
      unfold bertEBIterLiteralInterFrom at he
      rw [Function.iterate_succ_apply'] at he
      split_ifs at he with hg
      · simp only [List.mem_flatMap] at he
        rcases he with ⟨ep, hep_mem, hep_step⟩
        obtain ⟨hseen, hlen, hpre⟩ := ih ep hep_mem
        obtain ⟨hseen', hrem', htr'⟩ := literalInter_hidden_empty_of_empty_seen hseen hep_step
        refine ⟨hseen', by omega, ?_⟩
        cases hrem : ep.remaining with
        | nil => simp [bertEBStepEntryLiteralInter, hrem] at hep_step
        | cons head rest =>
          rcases head with ⟨op, s⟩
          simp only [bertEBStepEntryLiteralInter, hrem, hseen, Finset.notMem_empty, decide_false,
            List.mem_append, List.mem_map, List.mem_filter, Bool.false_eq_true, and_false,
            List.mem_flatMap, decide_eq_true_eq, hsucc, halt] at hep_step
          rcases hep_step with ⟨tran, ⟨op', hop', s', ⟨htr, hsub⟩, rfl⟩, rfl⟩ | ⟨_, hfalse, _⟩
          · cases ep with
            | mk tr rem seen =>
              dsimp only at hrem htr hsub ⊢
              subst hrem
              exact .stepDirect hpre hop' htr hsub
          · exact False.elim hfalse
      · exact ih e he
  refine List.eq_nil_iff_forall_not_mem.mpr fun T' hmem ↦ ?_
  simp only [bertEBResultAtLiteralInter, List.mem_map, List.mem_filter, List.isEmpty_iff] at hmem
  rcases hmem with ⟨e, ⟨he_mem, he_rem⟩, rfl⟩
  obtain ⟨_, hlen, hpre⟩ := hinv k e he_mem
  have href := hpre.to_eventBRefinesFrom he_rem
  have hlt := hneed_hidden e.trace href
  rw [he_rem, List.length_nil, add_zero] at hlen
  omega

/-- Discrepancy theorem 3 (`alg:algEB`, `main.tex:280`): if `seen` starts nonempty containing a
`skip` self-loop `⟨false, ()⟩` on a 1-state finite machine where the abstract target is
unreachable, the literal `t ∩ entry(2)` variant retains that self-loop on every iteration and
livelocks forever (`∀ k, whileGuard ... = true`), whereas the repaired `t \ entry(2)` algorithm
prunes the self-loop and halts in 1 step. -/
theorem literalInter_livelock_of_nonempty_seen :
    let succ : Unit → Bool → List Unit := fun _ op ↦ if op = false then [()] else []
    let altList : Unit → List Bool := fun _ ↦ [true]
    let skipList : List Bool := [false]
    let sub : Unit → Unit → Prop := fun _ _ ↦ True
    let stutter : Unit → Unit → Prop := fun _ _ ↦ True
    let T : Trace Unit Unit := [⟨(), ()⟩]
    let initWithSeen : List (EBEntry Unit Unit Bool Unit) :=
      [⟨[], T, {⟨false, ()⟩}⟩]
    (∀ k : ℕ,
      whileGuard (bertEBIterLiteralInterFrom succ altList skipList sub stutter () k initWithSeen) =
        true) ∧
    whileGuard (bertEBRunStep succ altList skipList sub stutter () initWithSeen) = false := by
  intro succ altList skipList sub stutter T initWithSeen
  refine ⟨?_, ?_⟩
  · have hiter : ∀ k : ℕ,
        bertEBIterLiteralInterFrom succ altList skipList sub stutter () k initWithSeen =
          [⟨List.replicate k ⟨false, ()⟩, T, {⟨false, ()⟩}⟩] := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        unfold bertEBIterLiteralInterFrom at ih ⊢
        rw [Function.iterate_succ_apply', ih]
        have hguard : whileGuard [⟨List.replicate k ⟨false, ()⟩, T, {⟨false, ()⟩}⟩] = true :=
          whileGuard_singleton_cons ..
        simp only [hguard, ite_true, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          bertEBStepEntryLiteralInter, T, altList, skipList, succ, stutter, sub]
        simp [List.replicate_succ']
    intro k
    rw [hiter k]
    exact whileGuard_singleton_cons ..
  · have hg : whileGuard initWithSeen = true := whileGuard_singleton_cons ..
    rw [bertEBRunStep_of_true hg]
    have hnil : bertEBStep succ altList skipList sub stutter () initWithSeen = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun e hmem ↦ ?_
      rw [mem_bertEBStep_iff] at hmem
      rcases hmem with ⟨ep, hep, hstep⟩
      simp only [initWithSeen, List.mem_singleton] at hep
      subst hep
      let ltsC : LTS Unit Bool := ⟨fun _ op _ ↦ op = false⟩
      have hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s' := by
        intro _ op' _; cases op' <;> simp [succ, ltsC]
      have halt : ∀ op op', op' ∈ altList op ↔ op' ∈ ({true} : Set Bool) := by
        intro _ op'; simp [altList]
      have hskip : ∀ op', op' ∈ skipList ↔ op' ∈ ({false} : Set Bool) := by
        intro op'; simp [skipList]
      rw [mem_bertEBStepEntry_iff hsucc halt hskip] at hstep
      rcases hstep with ⟨op, s, rest, op', s', _, htr, ⟨hop', _, _⟩ | ⟨_, _, hnot, _⟩⟩
      · have htrue : op' = true := hop'
        have hfalse : op' = false := htr
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
      · have hfalse : op' = false := htr
        subst hfalse
        exact hnot (Finset.mem_singleton_self _)
    rw [hnil]
    exact whileGuard_nil

/-- Discrepancy theorem 4 (`alg:algEB`, `main.tex:279`): if the stuttering predicate on line 20 is
equality `Eq` (as forced by full-domain valuation inclusion `valLe s' cS` per
`valLe_antisymm_of_same_domain`) and every hidden transition changes the concrete state (`s' ≠ cS`),
then every `EventBRefinesFrom` under `Eq`-stuttering has length equal to `T.length`. Consequently,
whenever every valid Event-B refinement of `T` requires at least one state-changing `skip` or
stuttering transition (`T.length < T'.length`), Algorithm 2 with `stutter := Eq` returns `[]` at
every iteration `k`. -/
theorem eqStutter_incomplete_when_concrete_evolves {OpA : Type u} {StateA : Type v}
    {OpC : Type w} {StateC : Type z} [DecidableEq OpC] [DecidableEq StateC]
    {ltsC : LTS StateC OpC} {succ : StateC → OpC → List StateC}
    {alt : OpA → Set OpC} {altList : OpA → List OpC}
    {skip : Set OpC} {skipList : List OpC}
    (hsucc : ∀ cS op' s', s' ∈ succ cS op' ↔ ltsC.Tr cS op' s')
    (halt : ∀ op op', op' ∈ altList op ↔ op' ∈ alt op)
    (hskip : ∀ op', op' ∈ skipList ↔ op' ∈ skip)
    {sub : StateA → StateC → Prop} [∀ a c, Decidable (sub a c)]
    {stutter : StateC → StateC → Prop}
    (hno_self_hidden : ∀ cS op' s',
      (op' ∈ skip ∨ ∃ op, op' ∈ alt op) → ltsC.Tr cS op' s' → s' ≠ cS)
    (heq_stut : ∀ c₁ c₂, c₁ = c₂ → stutter c₁ c₂)
    {root : StateC} {T : Trace OpA StateA}
    (hneed_hidden : ∀ T', EventBRefinesFrom ltsC sub stutter alt skip root T T' →
      T.length < T'.length)
    (k : ℕ) :
    bertEBResultAt succ altList skipList sub Eq root k T = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun T' hmem ↦ ?_
  have hrefEq : EventBRefinesFrom ltsC sub Eq alt skip root T T' :=
    bertEBResultAt_sound hsucc halt hskip hmem
  have hlen_eq : ∀ {cS : StateC} {T₀ : Trace OpA StateA} {T₀' : Trace OpC StateC},
      EventBRefinesFrom ltsC sub Eq alt skip cS T₀ T₀' → T₀'.length = T₀.length := by
    intro cS T₀ T₀' href
    induction href with
    | nil _ => rfl
    | direct _ _ _ _ ih => simp [ih]
    | @hidden cS s' op _ op' _ _ hkind htr hstut _ =>
      have hne : s' ≠ cS := by
        refine hno_self_hidden cS op' s' ?_ htr
        rcases hkind with hsk | hal
        · exact Or.inl hsk
        · exact Or.inr ⟨op, hal⟩
      exact absurd hstut.symm hne
  have hrefStut : EventBRefinesFrom ltsC sub stutter alt skip root T T' := by
    have lift_stut : ∀ {cS : StateC} {T₀ : Trace OpA StateA} {T₀' : Trace OpC StateC},
        EventBRefinesFrom ltsC sub Eq alt skip cS T₀ T₀' →
        EventBRefinesFrom ltsC sub stutter alt skip cS T₀ T₀' := by
      intro cS T₀ T₀' href
      induction href with
      | nil cS => exact .nil cS
      | direct halt' htr hsub _ ih => exact .direct halt' htr hsub ih
      | hidden hkind htr hstut _ ih => exact .hidden hkind htr (heq_stut _ _ hstut) ih
    exact lift_stut hrefEq
  have hlt := hneed_hidden T' hrefStut
  have heq := hlen_eq hrefEq
  omega

end Papers.arxiv_2207_14043
