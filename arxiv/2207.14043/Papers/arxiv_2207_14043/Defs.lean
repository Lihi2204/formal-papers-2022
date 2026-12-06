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

public import Cslib.Foundations.Semantics.LTS.Execution
public import Cslib.Foundations.Semantics.LTS.HasTau

/-!
# Core Definitions for Trace Refinement in B and Event-B

This module defines traces, valid machine executions (via `Cslib.LTS.Execution`), classical B trace
refinement (Section 3.1, `main.tex:165`), and Event-B trace refinement with operation renaming,
`skip`-refining events, and stuttering steps (Section 3.2, `main.tex:174–178`), for the
formalization of *Trace Refinement in B and Event-B* (`arXiv:2207.14043`).

## Main definitions

- `Papers.arxiv_2207_14043.Transition`: a trace entry `(op, state)` recording an executed
  operation and the resulting state.
- `Papers.arxiv_2207_14043.Trace`: an ordered list of transitions (`List (Transition Op State)`).
- `Papers.arxiv_2207_14043.lastState`: the state reached at the end of a trace from a given root.
- `Papers.arxiv_2207_14043.ValidTrace`: validity of a trace in a `Cslib.LTS` via
  `Cslib.LTS.Execution`.
- `Papers.arxiv_2207_14043.IsBTraceRefinement`: 1:1 order- and length-preserving B trace
  refinement (`subsec:descriptionB`, `main.tex:165`).
- `Papers.arxiv_2207_14043.EventBRefinesFrom`: Event-B trace refinement permitting `alt`
  operation renaming/1:n refinement, `skip`-refining events, and abstract-state-preserving
  stuttering (`sec:descriptionEventB`, `main.tex:174–178`).
- `Papers.arxiv_2207_14043.HiddenOp`, `Papers.arxiv_2207_14043.hideEventBLTS`: CSP-style
  transition hiding turning `skip` and stuttering transitions into `HasTau.τ` (Section 7,
  `main.tex:427`).

## Main results

- `validTrace_append_single_iff`: extending a valid trace by one transition is equivalent to
  taking a single `Cslib.LTS.Tr` step from its last state.
- `isBTraceRefinement_iff_index`: index-level characterization matching the three conditions of
  Section 3.1 (`main.tex:165`).
- `IsBTraceRefinement.trans`: transitivity of B trace refinement along a refinement chain.
- `EventBRefinesFrom.validTrace`, `EventBRefinesFrom.length_le`,
  `EventBRefinesFrom.exists_strictMono_embedding`: every Event-B trace refinement yields a valid
  concrete execution whose length is at least that of the abstract trace, with a strictly
  order-preserving embedding of abstract steps into concrete steps.
- `EventBRefinesFrom.to_sMTr`: unconditional connection between Event-B trace refinement and
  weak multistep transitions `Cslib.LTS.SMTr` in `hideEventBLTS` (Section 7, `main.tex:427`).
- `EventBRefinesFrom.trans`: transitivity of Event-B trace refinement across multi-step
  refinement chains (Section 5, `main.tex:313, 356`).
-/

public section

namespace Papers.arxiv_2207_14043

open Cslib

universe u v w z

/-- A single trace transition `t = (op, state)` recording the operation executed (including its
parameters) and the state reached (`subsec:descriptionB`, `main.tex:165`; `alg:algB`,
`main.tex:212`). -/
@[ext]
structure Transition (Op : Type u) (State : Type v) where
  /-- The operation (and parameters) executed in this transition. -/
  op : Op
  /-- The state reached after executing `op`. -/
  state : State
deriving DecidableEq, Repr

/-- A finite trace `T = [t₁, ..., tₙ]` is an ordered list of transitions (`subsec:descriptionB`,
`main.tex:165`). -/
abbrev Trace (Op : Type u) (State : Type v) := List (Transition Op State)

/-- The state reached at the end of `T` starting from `root`, matching `(_, currentState) ← last`
on the root-prefixed trace `⟨(_, root)⟩ ++ T` (`alg:algB`, `main.tex:227`; `alg:algEB`,
`main.tex:270`). -/
@[expose]
def lastState {Op : Type u} {State : Type v} (root : State) (T : Trace Op State) : State :=
  (T.getLast?).elim root Transition.state

@[simp]
theorem lastState_nil {Op : Type u} {State : Type v} (root : State) :
    lastState root ([] : Trace Op State) = root := rfl

@[simp]
theorem lastState_cons {Op : Type u} {State : Type v} (root : State)
    (t : Transition Op State) (T : Trace Op State) :
    lastState root (t :: T) = lastState t.state T := by
  cases T with
  | nil => rfl
  | cons t' rest =>
    simp only [lastState, List.getLast?_cons_cons]
    cases h : (t' :: rest).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.cons_ne_nil _ _)
    | some x => rfl

@[simp]
theorem lastState_append_singleton {Op : Type u} {State : Type v} (root : State)
    (T : Trace Op State) (t : Transition Op State) :
    lastState root (T ++ [t]) = t.state := by
  cases t
  simp [lastState]

theorem lastState_append {Op : Type u} {State : Type v} (root : State)
    (T₁ T₂ : Trace Op State) :
    lastState root (T₁ ++ T₂) = lastState (lastState root T₁) T₂ := by
  induction T₁ generalizing root with
  | nil => simp
  | cons t rest ih => simp [ih]

/-- A trace `T` is valid from `root` in a labelled transition system `lts` iff the state sequence
`root :: T.map Transition.state` and operation sequence `T.map Transition.op` form a finite
execution `Cslib.LTS.Execution` in `lts`. -/
def ValidTrace {State : Type u} {Op : Type v} (lts : LTS State Op) (root : State)
    (T : Trace Op State) : Prop :=
  lts.Execution root (T.map Transition.op) (lastState root T) (root :: T.map Transition.state)

/-- Characterization of `ValidTrace` in terms of `Cslib.LTS.Execution`. -/
theorem validTrace_iff {State : Type u} {Op : Type v} {lts : LTS State Op} {root : State}
    {T : Trace Op State} :
    ValidTrace lts root T ↔
      lts.Execution root (T.map Transition.op) (lastState root T)
        (root :: T.map Transition.state) :=
  Iff.rfl

@[simp]
theorem validTrace_nil {State : Type u} {Op : Type v} (lts : LTS State Op) (root : State) :
    ValidTrace lts root ([] : Trace Op State) := by
  exact LTS.Execution.refl root

theorem validTrace_cons_iff {State : Type u} {Op : Type v} {lts : LTS State Op} {root : State}
    {t : Transition Op State} {T : Trace Op State} :
    ValidTrace lts root (t :: T) ↔ lts.Tr root t.op t.state ∧ ValidTrace lts t.state T := by
  constructor
  · intro h
    cases h with
    | stepL htr hex =>
      have hhead := hex.head
      simp only [List.map_cons, List.head_cons] at hhead
      subst hhead
      exact ⟨htr, by simpa [ValidTrace] using hex⟩
  · rintro ⟨htr, hrest⟩
    exact LTS.Execution.stepL htr (by simpa [ValidTrace] using hrest)

/-- A valid trace induces a multistep transition `Cslib.LTS.MTr` in `lts`. -/
theorem ValidTrace.to_mTr {State : Type u} {Op : Type v} {lts : LTS State Op} {root : State}
    {T : Trace Op State} (h : ValidTrace lts root T) :
    lts.MTr root (T.map Transition.op) (lastState root T) :=
  LTS.Execution.to_mTr h

/-- A valid trace's operation sequence belongs to `Cslib.LTS.traces`. -/
theorem ValidTrace.ops_mem_traces {State : Type u} {Op : Type v} {lts : LTS State Op}
    {root : State} {T : Trace Op State} (h : ValidTrace lts root T) :
    T.map Transition.op ∈ lts.traces root :=
  LTS.traces_in h.to_mTr

/-- Concatenating two traces is valid iff the first is valid from `root` and the second is valid
from `lastState root T₁`. -/
theorem validTrace_append_iff {State : Type u} {Op : Type v} {lts : LTS State Op} {root : State}
    {T₁ T₂ : Trace Op State} :
    ValidTrace lts root (T₁ ++ T₂) ↔
      ValidTrace lts root T₁ ∧ ValidTrace lts (lastState root T₁) T₂ := by
  induction T₁ generalizing root with
  | nil => simp
  | cons t rest ih =>
    simp only [List.cons_append, validTrace_cons_iff, lastState_cons, ih, and_assoc]

/-- Extending a valid trace by a single transition `(op, s')` is valid iff the prefix is valid
and `lts.Tr (lastState root T) op s'` holds. -/
theorem validTrace_append_single_iff {State : Type u} {Op : Type v} {lts : LTS State Op}
    {root : State} {T : Trace Op State} {t : Transition Op State} :
    ValidTrace lts root (T ++ [t]) ↔
      ValidTrace lts root T ∧ lts.Tr (lastState root T) t.op t.state := by
  rw [validTrace_append_iff, validTrace_cons_iff]
  simp

/-- Every step index `k < T.length` of a valid trace satisfies `lts.Tr prev T[k].op T[k].state`. -/
theorem ValidTrace.tr_at {State : Type u} {Op : Type v} {lts : LTS State Op} {root : State}
    {T : Trace Op State} (h : ValidTrace lts root T) (k : ℕ) (hk : k < T.length) :
    lts.Tr ((root :: T.map Transition.state)[k]'(by simp; omega))
      (T[k]'hk).op (T[k]'hk).state := by
  have htr := h.trans k (by simpa using hk)
  simpa using htr

/-- Every multistep transition `lts.MTr root ops target` lifts to a valid trace whose operations
are `ops` and whose final state is `target`. -/
theorem exists_validTrace_of_mTr {State : Type u} {Op : Type v} {lts : LTS State Op}
    {root target : State} {ops : List Op} (h : lts.MTr root ops target) :
    ∃ T : Trace Op State, ValidTrace lts root T ∧
      T.map Transition.op = ops ∧ lastState root T = target := by
  induction h with
  | refl =>
    exact ⟨[], validTrace_nil lts _, rfl, rfl⟩
  | @stepL s₁ μ s₂ μs s₃ htr _ ih =>
    obtain ⟨T, hval, hops, hlast⟩ := ih
    refine ⟨⟨μ, s₂⟩ :: T, validTrace_cons_iff.mpr ⟨htr, hval⟩, ?_, ?_⟩
    · simp [hops]
    · simp [hlast]

/-- Classical B trace refinement (`subsec:descriptionB`, `main.tex:165`; `alg:algB`,
`main.tex:228`). A concrete trace `T'` from `root` in `ltsC` refines an abstract trace `T` under
state subsumption `sub` (`s ⊑ s'`) iff `T'` is valid in `ltsC` and matches `T` step-by-step in
exact order, operation name/parameters, and length with `sub a.state c.state` at each step. -/
def IsBTraceRefinement {StateA : Type u} {StateC : Type v} {Op : Type w}
    (ltsC : LTS StateC Op) (sub : StateA → StateC → Prop) (root : StateC)
    (T : Trace Op StateA) (T' : Trace Op StateC) : Prop :=
  ValidTrace ltsC root T' ∧
    List.Forall₂ (fun a c ↦ a.op = c.op ∧ sub a.state c.state) T T'

@[simp]
theorem isBTraceRefinement_nil_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T' : Trace Op StateC} :
    IsBTraceRefinement ltsC sub root [] T' ↔ T' = [] := by
  constructor
  · rintro ⟨_, hfa⟩
    cases hfa
    rfl
  · rintro rfl
    exact ⟨validTrace_nil ltsC root, List.Forall₂.nil⟩

/-- A B trace refinement is a valid concrete trace in `ltsC`. -/
theorem IsBTraceRefinement.validTrace {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {T' : Trace Op StateC}
    (h : IsBTraceRefinement ltsC sub root T T') : ValidTrace ltsC root T' :=
  h.1

/-- Constructing a B trace refinement from concrete trace validity and pairwise correspondence. -/
theorem IsBTraceRefinement.mk {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {T' : Trace Op StateC}
    (hval : ValidTrace ltsC root T')
    (hfa : List.Forall₂ (fun a c ↦ a.op = c.op ∧ sub a.state c.state) T T') :
    IsBTraceRefinement ltsC sub root T T' :=
  ⟨hval, hfa⟩

/-- Stepwise characterization of B trace refinement on nonempty traces. -/
theorem isBTraceRefinement_cons_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {a : Transition Op StateA} {T : Trace Op StateA}
    {c : Transition Op StateC} {T' : Trace Op StateC} :
    IsBTraceRefinement ltsC sub root (a :: T) (c :: T') ↔
      ltsC.Tr root c.op c.state ∧ a.op = c.op ∧ sub a.state c.state ∧
        IsBTraceRefinement ltsC sub c.state T T' := by
  constructor
  · rintro ⟨hval, hfa⟩
    rw [validTrace_cons_iff] at hval
    cases hfa with
    | cons hac hrest => exact ⟨hval.1, hac.1, hac.2, ⟨hval.2, hrest⟩⟩
  · rintro ⟨htr, hop, hsub, ⟨hval, hrest⟩⟩
    exact ⟨validTrace_cons_iff.mpr ⟨htr, hval⟩, List.Forall₂.cons ⟨hop, hsub⟩ hrest⟩

/-- Section 3.1 property (3) (`main.tex:165`): the concrete and abstract traces have equal
length. -/
theorem IsBTraceRefinement.length_eq {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {T' : Trace Op StateC}
    (h : IsBTraceRefinement ltsC sub root T T') : T'.length = T.length :=
  h.2.length_eq.symm

private theorem forall₂_getElem_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂) :
    ∀ (i : ℕ) (hi : i < l₁.length), R (l₁[i]'hi) (l₂[i]'(h.length_eq ▸ hi)) := by
  induction h with
  | nil => intro i hi; simp at hi
  | cons hr _ ih =>
    intro i hi
    cases i with
    | zero => exact hr
    | succ j => exact ih j (Nat.lt_of_succ_lt_succ hi)

private theorem forall₂_of_getElem {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {l₂ : List β} (hlen : l₁.length = l₂.length)
    (h : ∀ (i : ℕ) (hi : i < l₁.length), R (l₁[i]'hi) (l₂[i]'(hlen ▸ hi))) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.succ_inj] at hlen
      refine List.Forall₂.cons (h 0 (Nat.zero_lt_succ _)) (ih hlen fun i hi ↦ ?_)
      exact h (i + 1) (Nat.succ_lt_succ hi)

private theorem forall₂_append_of_forall₂ {α β : Type*} {R : α → β → Prop}
    {l₁ l₁' : List α} {l₂ l₂' : List β}
    (h : List.Forall₂ R l₁ l₂) (h' : List.Forall₂ R l₁' l₂') :
    List.Forall₂ R (l₁ ++ l₁') (l₂ ++ l₂') := by
  induction h with
  | nil => exact h'
  | cons hr _ ih => exact List.Forall₂.cons hr ih

private theorem forall₂_split_append_singleton {α β : Type*} {R : α → β → Prop}
    {l₁ : List α} {a : α} {l₂ : List β} {b : β}
    (h : List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b])) :
    List.Forall₂ R l₁ l₂ ∧ R a b := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      cases h with
      | cons hr hnil => exact ⟨List.Forall₂.nil, hr⟩
    | cons _ _ =>
      have hlen := h.length_eq
      simp at hlen
  | cons x l₁ ih =>
    cases l₂ with
    | nil =>
      have hlen := h.length_eq
      simp at hlen
    | cons y l₂ =>
      cases h with
      | cons hr hrest =>
        obtain ⟨hpref, hlast⟩ := ih hrest
        exact ⟨List.Forall₂.cons hr hpref, hlast⟩

private theorem forall₂_trans {α β γ : Type*} {R : α → β → Prop} {S : β → γ → Prop}
    {T : α → γ → Prop} (hcomp : ∀ a b c, R a b → S b c → T a c)
    {l₁ : List α} {l₂ : List β} {l₃ : List γ}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ S l₂ l₃) :
    List.Forall₂ T l₁ l₃ := by
  induction h₁ generalizing l₃ with
  | nil =>
    cases h₂
    exact List.Forall₂.nil
  | cons hr _ ih =>
    cases h₂ with
    | cons hs hrest => exact List.Forall₂.cons (hcomp _ _ _ hr hs) (ih hrest)

/-- Section 3.1 properties (1)–(3) (`main.tex:165`): index-level characterization of B trace
refinement (distinguishable counterpart, order preservation, equal length). -/
theorem isBTraceRefinement_iff_index {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {T' : Trace Op StateC} :
    IsBTraceRefinement ltsC sub root T T' ↔
      ValidTrace ltsC root T' ∧
        ∃ hlen : T'.length = T.length,
          ∀ (i : ℕ) (hi : i < T.length),
            (T[i]'hi).op = (T'[i]'(hlen ▸ hi)).op ∧
              sub (T[i]'hi).state (T'[i]'(hlen ▸ hi)).state := by
  constructor
  · rintro ⟨hval, hfa⟩
    exact ⟨hval, hfa.length_eq.symm, forall₂_getElem_of_forall₂ hfa⟩
  · rintro ⟨hval, hlen, hget⟩
    exact ⟨hval, forall₂_of_getElem hlen.symm hget⟩

/-- Extending a B trace refinement by one abstract transition `(op, s)` and one concrete
transition `(op', s')`. -/
theorem isBTraceRefinement_append_single_iff {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {a : Transition Op StateA} {T' : Trace Op StateC}
    {c : Transition Op StateC} :
    IsBTraceRefinement ltsC sub root (T ++ [a]) (T' ++ [c]) ↔
      IsBTraceRefinement ltsC sub root T T' ∧
        ltsC.Tr (lastState root T') c.op c.state ∧
        a.op = c.op ∧ sub a.state c.state := by
  constructor
  · rintro ⟨hval, hfa⟩
    rw [validTrace_append_single_iff] at hval
    obtain ⟨hpref, hlast⟩ := forall₂_split_append_singleton hfa
    exact ⟨⟨hval.1, hpref⟩, hval.2, hlast.1, hlast.2⟩
  · rintro ⟨⟨hval, hfa⟩, htr, hop, hsub⟩
    refine ⟨validTrace_append_single_iff.mpr ⟨hval, htr⟩, ?_⟩
    exact forall₂_append_of_forall₂ hfa (List.Forall₂.cons ⟨hop, hsub⟩ List.Forall₂.nil)

/-- Transitivity of B trace refinement across two refinement steps `M₀ → M₁ → M₂`. -/
theorem IsBTraceRefinement.trans {State₀ State₁ State₂ Op : Type*}
    {lts₁ : LTS State₁ Op} {lts₂ : LTS State₂ Op}
    {sub₁ : State₀ → State₁ → Prop} {sub₂ : State₁ → State₂ → Prop}
    {root₁ : State₁} {root₂ : State₂}
    {T₀ : Trace Op State₀} {T₁ : Trace Op State₁} {T₂ : Trace Op State₂}
    (h₁ : IsBTraceRefinement lts₁ sub₁ root₁ T₀ T₁)
    (h₂ : IsBTraceRefinement lts₂ sub₂ root₂ T₁ T₂) :
    IsBTraceRefinement lts₂ (Relation.Comp sub₁ sub₂) root₂ T₀ T₂ := by
  refine ⟨h₂.validTrace, forall₂_trans ?_ h₁.2 h₂.2⟩
  intro a b c hab hbc
  exact ⟨hab.1.trans hbc.1, ⟨b.state, hab.2, hbc.2⟩⟩

/-- Event-B trace refinement (`sec:descriptionEventB`, `main.tex:174–178`; `alg:algEB`,
`main.tex:271–286`): `EventBRefinesFrom ltsC sub stutter alt skip cS T T'` states that concrete
trace `T'` starting from state `cS` in `ltsC` refines abstract trace `T`, where:
- each abstract transition `(op, s)` is matched in order by a concrete transition `(op', s')` with
  `op' ∈ alt op` and `sub s s'` (`direct`), and
- before matching `(op, s)`, finitely many concrete `skip`-refining (`op' ∈ skip`) or stuttering
  (`op' ∈ alt op`) transitions preserving the abstract state (`stutter cS s'`) may occur
  (`hidden`). -/
inductive EventBRefinesFrom {StateA : Type u} {StateC : Type v} {OpA : Type w} {OpC : Type z}
    (ltsC : LTS StateC OpC) (sub : StateA → StateC → Prop) (stutter : StateC → StateC → Prop)
    (alt : OpA → Set OpC) (skip : Set OpC) :
    StateC → Trace OpA StateA → Trace OpC StateC → Prop where
  /-- An empty abstract trace is refined by the empty concrete trace from any state. -/
  | nil (cS : StateC) :
      EventBRefinesFrom ltsC sub stutter alt skip cS [] []
  /-- A direct concrete refinement step matching the head abstract transition `(op, s)`. -/
  | direct {cS s' : StateC} {op : OpA} {s : StateA} {op' : OpC}
      {T : Trace OpA StateA} {T' : Trace OpC StateC}
      (halt : op' ∈ alt op)
      (htr : ltsC.Tr cS op' s')
      (hsub : sub s s')
      (hrest : EventBRefinesFrom ltsC sub stutter alt skip s' T T') :
      EventBRefinesFrom ltsC sub stutter alt skip cS (⟨op, s⟩ :: T) (⟨op', s'⟩ :: T')
  /-- A concrete `skip`-refining or stuttering step that leaves the pending abstract trace
  unchanged while satisfying `stutter cS s'`. -/
  | hidden {cS s' : StateC} {op : OpA} {s : StateA} {op' : OpC}
      {T : Trace OpA StateA} {T' : Trace OpC StateC}
      (hkind : op' ∈ skip ∨ op' ∈ alt op)
      (htr : ltsC.Tr cS op' s')
      (hstut : stutter cS s')
      (hrest : EventBRefinesFrom ltsC sub stutter alt skip s' (⟨op, s⟩ :: T) T') :
      EventBRefinesFrom ltsC sub stutter alt skip cS (⟨op, s⟩ :: T) (⟨op', s'⟩ :: T')

/-- Every Event-B trace refinement is a valid concrete trace in `ltsC`. -/
theorem EventBRefinesFrom.validTrace {StateA : Type u} {StateC : Type v} {OpA : Type w}
    {OpC : Type z} {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} {alt : OpA → Set OpC} {skip : Set OpC}
    {cS : StateC} {T : Trace OpA StateA} {T' : Trace OpC StateC}
    (h : EventBRefinesFrom ltsC sub stutter alt skip cS T T') :
    ValidTrace ltsC cS T' := by
  induction h with
  | nil cS => exact validTrace_nil ltsC cS
  | direct _ htr _ _ ih => exact validTrace_cons_iff.mpr ⟨htr, ih⟩
  | hidden _ htr _ _ ih => exact validTrace_cons_iff.mpr ⟨htr, ih⟩

/-- Section 3.2 property (3) (`main.tex:174`): an Event-B concrete refinement trace is at least as
long as the abstract trace it refines. -/
theorem EventBRefinesFrom.length_le {StateA : Type u} {StateC : Type v} {OpA : Type w}
    {OpC : Type z} {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} {alt : OpA → Set OpC} {skip : Set OpC}
    {cS : StateC} {T : Trace OpA StateA} {T' : Trace OpC StateC}
    (h : EventBRefinesFrom ltsC sub stutter alt skip cS T T') :
    T.length ≤ T'.length := by
  induction h with
  | nil => simp
  | direct _ _ _ _ ih => simpa using Nat.succ_le_succ ih
  | hidden _ _ _ _ ih => exact Nat.le_succ_of_le ih

/-- Section 3.2 properties (1) and (2) (`main.tex:174`): every Event-B trace refinement admits a
strictly order-preserving (hence injective / distinguishable) embedding `φ : Fin T.length →
Fin T'.length` mapping each abstract transition to its matching concrete counterpart. -/
theorem EventBRefinesFrom.exists_strictMono_embedding {StateA : Type u} {StateC : Type v}
    {OpA : Type w} {OpC : Type z} {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} {alt : OpA → Set OpC} {skip : Set OpC}
    {cS : StateC} {T : Trace OpA StateA} {T' : Trace OpC StateC}
    (h : EventBRefinesFrom ltsC sub stutter alt skip cS T T') :
    ∃ φ : Fin T.length → Fin T'.length,
      StrictMono φ ∧
      ∀ i : Fin T.length,
        (T'[φ i]).op ∈ alt (T[i]).op ∧ sub (T[i]).state (T'[φ i]).state := by
  induction h with
  | nil =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | @direct cS s' op s op' T T' halt _ hsub _ ih =>
    obtain ⟨φ, hmono, hmatch⟩ := ih
    refine ⟨Fin.cases ⟨0, Nat.zero_lt_succ _⟩ (fun j ↦ (φ j).succ), ?_, ?_⟩
    · intro i₁ i₂ hlt
      cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => exact absurd hlt (lt_irrefl _)
        | succ j₂ => exact Fin.succ_pos _
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact absurd hlt (Nat.not_lt_zero _)
        | succ j₂ =>
          exact Fin.succ_lt_succ_iff.mpr (hmono (Fin.succ_lt_succ_iff.mp hlt))
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨halt, hsub⟩
      | succ j => exact hmatch j
  | @hidden cS s' op s op' T T' _ _ _ _ ih =>
    obtain ⟨φ, hmono, hmatch⟩ := ih
    refine ⟨fun i ↦ (φ i).succ, fun i₁ i₂ hlt ↦ Fin.succ_lt_succ_iff.mpr (hmono hlt), ?_⟩
    intro i
    exact hmatch i

/-- Every classical B trace refinement is an Event-B trace refinement with identity operation map
`alt op = {op}` and `skip = ∅` (and any stuttering predicate). -/
theorem IsBTraceRefinement.to_eventBRefinesFrom {StateA : Type u} {StateC : Type v} {Op : Type w}
    {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop} {stutter : StateC → StateC → Prop}
    {root : StateC} {T : Trace Op StateA} {T' : Trace Op StateC}
    (h : IsBTraceRefinement ltsC sub root T T') :
    EventBRefinesFrom ltsC sub stutter (fun op ↦ {op}) ∅ root T T' := by
  rcases h with ⟨hval, hfa⟩
  induction hfa generalizing root with
  | nil => exact EventBRefinesFrom.nil root
  | @cons a c T T' hac _ ih =>
    rw [validTrace_cons_iff] at hval
    exact EventBRefinesFrom.direct hac.1.symm hval.1 hac.2 (ih hval.2)

/-- An equal-length Event-B trace refinement with `alt op = {op}` is a classical B trace
refinement (connecting Section 3.1 and Section 3.2, `main.tex:165, 174`). -/
theorem isBTraceRefinement_iff_eventBRefinesFrom_eq_length {StateA : Type u} {StateC : Type v}
    {Op : Type w} {ltsC : LTS StateC Op} {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} {root : StateC}
    {T : Trace Op StateA} {T' : Trace Op StateC} :
    IsBTraceRefinement ltsC sub root T T' ↔
      EventBRefinesFrom ltsC sub stutter (fun op ↦ {op}) ∅ root T T' ∧
        T'.length = T.length := by
  constructor
  · intro h
    exact ⟨h.to_eventBRefinesFrom, h.length_eq⟩
  · rintro ⟨heb, hlen⟩
    refine ⟨heb.validTrace, ?_⟩
    induction heb with
    | nil => exact List.Forall₂.nil
    | direct halt _ hsub hrest ih =>
      simp only [List.length_cons, Nat.succ_inj] at hlen
      exact List.Forall₂.cons ⟨halt.symm, hsub⟩ (ih hlen)
    | hidden _ _ _ hrest _ =>
      have hle := hrest.length_le
      simp only [List.length_cons] at hlen hle
      omega

/-- Operation label type for CSP-style transition hiding (Section 7, `main.tex:427`): direct
abstract operations remain visible (`visible op`), while `skip` and stuttering concrete transitions
are hidden as internal `tau` (`HasTau.τ`). -/
inductive HiddenOp (OpA : Type w) where
  /-- A visible abstract operation matched by a direct concrete transition. -/
  | visible (op : OpA)
  /-- An internal hidden (`skip` or stuttering) transition. -/
  | tau
deriving DecidableEq, Repr

instance instHasTauHiddenOp {OpA : Type w} : HasTau (HiddenOp OpA) := ⟨.tau⟩

/-- Transition-hiding LTS (`main.tex:427`): turns every concrete `skip` or abstract-stuttering
transition into `HasTau.τ`, while exposing direct `alt op` transitions under `HiddenOp.visible op`.
-/
def hideEventBLTS {StateC : Type v} {OpA : Type w} {OpC : Type z}
    (ltsC : LTS StateC OpC) (stutter : StateC → StateC → Prop)
    (alt : OpA → Set OpC) (skip : Set OpC) : LTS StateC (HiddenOp OpA) where
  Tr c₁ lbl c₂ :=
    match lbl with
    | .visible op => ∃ op' ∈ alt op, ltsC.Tr c₁ op' c₂
    | .tau => ∃ op', ltsC.Tr c₁ op' c₂ ∧ (op' ∈ skip ∨ (stutter c₁ c₂ ∧ ∃ op, op' ∈ alt op))

/-- Visible transition characterization in `hideEventBLTS`. -/
theorem hideEventBLTS_tr_visible_iff {StateC : Type v} {OpA : Type w} {OpC : Type z}
    {ltsC : LTS StateC OpC} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {c₁ c₂ : StateC} {op : OpA} :
    (hideEventBLTS ltsC stutter alt skip).Tr c₁ (.visible op) c₂ ↔
      ∃ op' ∈ alt op, ltsC.Tr c₁ op' c₂ :=
  Iff.rfl

/-- Hidden `τ`-transition characterization in `hideEventBLTS`. -/
theorem hideEventBLTS_tr_tau_iff {StateC : Type v} {OpA : Type w} {OpC : Type z}
    {ltsC : LTS StateC OpC} {stutter : StateC → StateC → Prop}
    {alt : OpA → Set OpC} {skip : Set OpC} {c₁ c₂ : StateC} :
    (hideEventBLTS ltsC stutter alt skip).Tr c₁ HasTau.τ c₂ ↔
      ∃ op', ltsC.Tr c₁ op' c₂ ∧ (op' ∈ skip ∨ (stutter c₁ c₂ ∧ ∃ op, op' ∈ alt op)) :=
  Iff.rfl

/-- Connection to CSP-style transition hiding and `Cslib.LTS.SMTr` (Section 7, `main.tex:427`):
hiding `skip` and stuttering transitions as `HasTau.τ` via `hideEventBLTS`, every Event-B trace
refinement projects to a weak multistep transition `Cslib.LTS.SMTr` matching the abstract operation
sequence without any artificial label restriction on stuttering steps. -/
theorem EventBRefinesFrom.to_sMTr {StateA : Type u} {StateC : Type v} {OpA : Type w}
    {OpC : Type z} {ltsC : LTS StateC OpC} {sub : StateA → StateC → Prop}
    {stutter : StateC → StateC → Prop} {alt : OpA → Set OpC} {skip : Set OpC}
    {cS : StateC} {T : Trace OpA StateA} {T' : Trace OpC StateC}
    (h : EventBRefinesFrom ltsC sub stutter alt skip cS T T') :
    (hideEventBLTS ltsC stutter alt skip).SMTr cS
      (T.map (fun t ↦ HiddenOp.visible t.op)) (lastState cS T') := by
  induction h with
  | nil cS =>
    simpa using LTS.SMTr.refl (hideEventBLTS ltsC stutter alt skip) cS
  | @direct cS s' op s op' T T' halt htr _ _ ih =>
    have hvis : (hideEventBLTS ltsC stutter alt skip).Tr cS (.visible op) s' :=
      ⟨op', halt, htr⟩
    have h1 : (hideEventBLTS ltsC stutter alt skip).SMTr cS [.visible op] s' :=
      LTS.SMTr.fromMTr (LTS.MTr.single (hideEventBLTS ltsC stutter alt skip) hvis)
    simpa using h1.comp ih
  | @hidden cS s' op s op' T T' hkind htr hstut _ ih =>
    have hτ : (hideEventBLTS ltsC stutter alt skip).Tr cS HasTau.τ s' := by
      refine ⟨op', htr, ?_⟩
      rcases hkind with hskip | halt
      · exact Or.inl hskip
      · exact Or.inr ⟨hstut, op, halt⟩
    have h1 : (hideEventBLTS ltsC stutter alt skip).SMTr cS [] s' :=
      LTS.sMTr_τSTr_iff.mp (Relation.ReflTransGen.single hτ)
    simpa using h1.comp ih

/-- Transitivity of Event-B trace refinement along a multi-step refinement chain
`M₀ → M₁ → M₂` (Section 5.1, `main.tex:313`; Section 5.2, `main.tex:356`), when concrete
alternatives of intermediate operations compose into `alt₁₂`, `stutter₂` preserves the
intermediate coupling `sub₂` (as holds when stuttering keeps the abstract projection unchanged),
and concrete refinements of intermediate `skip`/stuttering steps preserve `stutter₁₂`. -/
theorem EventBRefinesFrom.trans {State₀ State₁ State₂ Op₀ Op₁ Op₂ : Type*}
    {lts₁ : LTS State₁ Op₁} {lts₂ : LTS State₂ Op₂}
    {sub₁ : State₀ → State₁ → Prop} {sub₂ : State₁ → State₂ → Prop}
    {stutter₁ : State₁ → State₁ → Prop} {stutter₂ : State₂ → State₂ → Prop}
    {stutter₁₂ : State₂ → State₂ → Prop}
    {alt₁ : Op₀ → Set Op₁} {alt₂ : Op₁ → Set Op₂} {alt₁₂ : Op₀ → Set Op₂}
    {skip₁ : Set Op₁} {skip₂ : Set Op₂} {skip₁₂ : Set Op₂}
    (halt_comp : ∀ op₀ op₁ op₂, op₁ ∈ alt₁ op₀ → op₂ ∈ alt₂ op₁ → op₂ ∈ alt₁₂ op₀)
    (hskip_sub : skip₂ ⊆ skip₁₂)
    (hskip_comp : ∀ op₁ op₂, op₁ ∈ skip₁ → op₂ ∈ alt₂ op₁ → op₂ ∈ skip₁₂)
    (hstut₂ : ∀ c₁ c₂, stutter₂ c₁ c₂ → stutter₁₂ c₁ c₂)
    (hstut₂_sub : ∀ s₁ c₂ c₂', sub₂ s₁ c₂ → stutter₂ c₂ c₂' → sub₂ s₁ c₂')
    (hstut₁ : ∀ s₁ s₁' c₁ c₂, sub₂ s₁ c₁ → sub₂ s₁' c₂ → stutter₁ s₁ s₁' → stutter₁₂ c₁ c₂)
    {c₁ : State₁} {c₂ : State₂} (hsub_root : sub₂ c₁ c₂)
    {T₀ : Trace Op₀ State₀} {T₁ : Trace Op₁ State₁} {T₂ : Trace Op₂ State₂}
    (h₁ : EventBRefinesFrom lts₁ sub₁ stutter₁ alt₁ skip₁ c₁ T₀ T₁)
    (h₂ : EventBRefinesFrom lts₂ sub₂ stutter₂ alt₂ skip₂ c₂ T₁ T₂) :
    EventBRefinesFrom lts₂ (Relation.Comp sub₁ sub₂) stutter₁₂ alt₁₂ skip₁₂ c₂ T₀ T₂ := by
  induction h₂ generalizing c₁ T₀ with
  | nil c₂ =>
    cases h₁ with
    | nil => exact EventBRefinesFrom.nil c₂
  | @direct c₂ s₂' op₁ s₁' op₂ T₁ T₂ halt₂ htr₂ hsub₂ hrest₂ ih =>
    cases h₁ with
    | @direct _ _ op₀ s₀ _ T₀ _ halt₁ _ hsub₁ hrest₁ =>
      exact EventBRefinesFrom.direct (halt_comp op₀ op₁ op₂ halt₁ halt₂) htr₂
        ⟨s₁', hsub₁, hsub₂⟩ (ih hsub₂ hrest₁)
    | @hidden _ _ op₀ s₀ _ T₀ _ hkind₁ _ hstut₁_step hrest₁ =>
      have hkind₁₂ : op₂ ∈ skip₁₂ ∨ op₂ ∈ alt₁₂ op₀ := by
        rcases hkind₁ with hsk | hal
        · exact Or.inl (hskip_comp op₁ op₂ hsk halt₂)
        · exact Or.inr (halt_comp op₀ op₁ op₂ hal halt₂)
      exact EventBRefinesFrom.hidden hkind₁₂ htr₂
        (hstut₁ c₁ s₁' c₂ s₂' hsub_root hsub₂ hstut₁_step)
        (ih hsub₂ hrest₁)
  | @hidden c₂ s₂' op₁ s₁' op₂ T₁ T₂ hkind₂ htr₂ hstut₂_step hrest₂ ih =>
    have hsub' : sub₂ c₁ s₂' := hstut₂_sub c₁ c₂ s₂' hsub_root hstut₂_step
    cases h₁ with
    | @direct _ _ op₀ s₀ _ T₀' _ halt₁ htr₁ hsub₁ hrest₁ =>
      have hkind₁₂ : op₂ ∈ skip₁₂ ∨ op₂ ∈ alt₁₂ op₀ := by
        rcases hkind₂ with hsk | hal
        · exact Or.inl (hskip_sub hsk)
        · exact Or.inr (halt_comp op₀ op₁ op₂ halt₁ hal)
      exact EventBRefinesFrom.hidden hkind₁₂ htr₂ (hstut₂ c₂ s₂' hstut₂_step)
        (ih hsub' (EventBRefinesFrom.direct halt₁ htr₁ hsub₁ hrest₁))
    | @hidden _ _ op₀ s₀ _ T₀' _ hkind₁ htr₁ hstut₁_step hrest₁ =>
      have hkind₁₂ : op₂ ∈ skip₁₂ ∨ op₂ ∈ alt₁₂ op₀ := by
        rcases hkind₂ with hsk | hal
        · exact Or.inl (hskip_sub hsk)
        · rcases hkind₁ with hsk₁ | hal₁
          · exact Or.inl (hskip_comp op₁ op₂ hsk₁ hal)
          · exact Or.inr (halt_comp op₀ op₁ op₂ hal₁ hal)
      exact EventBRefinesFrom.hidden hkind₁₂ htr₂ (hstut₂ c₂ s₂' hstut₂_step)
        (ih hsub' (EventBRefinesFrom.hidden hkind₁ htr₁ hstut₁_step hrest₁))

end Papers.arxiv_2207_14043
