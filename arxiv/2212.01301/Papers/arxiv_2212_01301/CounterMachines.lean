module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.AFLSubst

import Cslib.Computability.Automata.EpsilonNA.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Reversal-Bounded Multicounter and Pushdown-Counter Machines (`NCM`, `DCM`, `NPDA`, `NPCM`)

This module formalizes one-way nondeterministic and deterministic reversal-bounded multicounter
machines (`NCM`, `DCM`), pushdown automata (`NPDA`), and pushdown automata augmented with
reversal-bounded counters (`NPCM`) from Section 2 (`main.tex:313-315`) and Ibarra (1978),
together with the virtual 1-reversal sub-counter infrastructure (`SubPhase`, `SubIdx`, `TraceState`,
`PhaseCompat`) used in `NCMTrace.lean` and `Lem0.lean`.

## Main definitions

- `CounterOp`, `CounterDir`, `CounterOp.apply`, `CounterOp.nextDirRev`.
- `NCM`, `NCM.IsDeterministic`, `NPCMRule`, `NPCM`, `NPDA`.
- `ncmFamily`, `dcmFamily`, `npdaFamily`, `npcmFamily`.
- `eraseRightHom`: homomorphism erasing auxiliary counter symbols `α ⊕ β → α`.
- `SubPhase`, `SubIdx`, `TraceState`, `PhaseCompat`: virtual 1-reversal sub-counter trace state.

## Main results

- `regFamily_le_dcmFamily`, `dcmFamily_le_ncmFamily`, `regFamily_le_ncmFamily`: basic inclusions
  among regular and reversal-bounded multicounter families.
- `npdaFamily_le_npcmFamily`, `ncmFamily_le_npcmFamily`: inclusions into `NPCM`.
- `phaseCompat_prefix_value`, `sumSubVal_append_inc`, `sumSubVal_append_dec`: invariants relating
  virtual 1-reversal sub-counter symbol counts to counter values.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-! ### Counter Operations, Reversal Tracking, and Homomorphism Helpers -/

/-- Elementary operations on a single non-negative integer counter. -/
inductive CounterOp where
  | stay
  | inc
  | dec
  deriving DecidableEq

instance : Fintype CounterOp :=
  ⟨{.stay, .inc, .dec}, fun x => by cases x <;> simp⟩

/-- Direction state of a single counter for tracking reversals between non-decreasing and
non-increasing behavior. -/
inductive CounterDir where
  | init
  | inc
  | dec
  deriving DecidableEq

instance : Fintype CounterDir :=
  ⟨{.init, .inc, .dec}, fun x => by cases x <;> simp⟩

/-- Relational semantics of a single counter operation on counter values in `ℕ`. -/
@[expose] def CounterOp.apply : CounterOp → ℕ → ℕ → Prop
  | .stay, c, c' => c' = c
  | .inc, c, c' => c' = c + 1
  | .dec, c, c' => c = c' + 1

@[simp] theorem CounterOp.apply_stay (c c' : ℕ) : CounterOp.stay.apply c c' ↔ c' = c := Iff.rfl

@[simp] theorem CounterOp.apply_inc (c c' : ℕ) : CounterOp.inc.apply c c' ↔ c' = c + 1 := Iff.rfl

@[simp] theorem CounterOp.apply_dec (c c' : ℕ) : CounterOp.dec.apply c c' ↔ c = c' + 1 := Iff.rfl

/-- Updating the `(direction, reversalCount)` pair of a counter under an operation. -/
@[expose] def CounterOp.nextDirRev : CounterOp → CounterDir → ℕ → CounterDir × ℕ
  | .stay, d, r => (d, r)
  | .inc, .init, r => (.inc, r)
  | .inc, .inc, r => (.inc, r)
  | .inc, .dec, r => (.inc, r + 1)
  | .dec, .init, r => (.dec, r)
  | .dec, .dec, r => (.dec, r)
  | .dec, .inc, r => (.dec, r + 1)

@[simp] theorem CounterOp.nextDirRev_stay (d : CounterDir) (r : ℕ) :
    CounterOp.stay.nextDirRev d r = (d, r) := rfl

@[simp] theorem CounterOp.nextDirRev_inc_init (r : ℕ) :
    CounterOp.inc.nextDirRev .init r = (.inc, r) := rfl

@[simp] theorem CounterOp.nextDirRev_inc_inc (r : ℕ) :
    CounterOp.inc.nextDirRev .inc r = (.inc, r) := rfl

@[simp] theorem CounterOp.nextDirRev_inc_dec (r : ℕ) :
    CounterOp.inc.nextDirRev .dec r = (.inc, r + 1) := rfl

@[simp] theorem CounterOp.nextDirRev_dec_init (r : ℕ) :
    CounterOp.dec.nextDirRev .init r = (.dec, r) := rfl

@[simp] theorem CounterOp.nextDirRev_dec_dec (r : ℕ) :
    CounterOp.dec.nextDirRev .dec r = (.dec, r) := rfl

@[simp] theorem CounterOp.nextDirRev_dec_inc (r : ℕ) :
    CounterOp.dec.nextDirRev .inc r = (.dec, r + 1) := rfl

theorem CounterOp.nextDirRev_snd_ge (op : CounterOp) (d : CounterDir) (r : ℕ) :
    r ≤ (op.nextDirRev d r).2 := by
  cases op <;> cases d <;> simp [CounterOp.nextDirRev]

/-- The homomorphism `(α ⊕ β)* → α*` fixing `Sum.inl a` and erasing `Sum.inr b`. -/
def eraseRightHom (α β : Type*) : Language.Hom (α ⊕ β) α :=
  Language.Hom.lift fun
    | Sum.inl a => [a]
    | Sum.inr _ => []

theorem eraseRightHom_inl {α β : Type*} (a : α) : eraseRightHom α β [Sum.inl a] = [a] := by
  simp [eraseRightHom, Language.Hom.lift_eq_flatMap]

theorem eraseRightHom_inr {α β : Type*} (b : β) : eraseRightHom α β [Sum.inr b] = [] := by
  simp [eraseRightHom, Language.Hom.lift_eq_flatMap]

theorem isWeakCoding_eraseRightHom (α β : Type*) : IsWeakCoding (eraseRightHom α β) := by
  rw [isWeakCoding_iff]
  rintro (a | b)
  · simp [eraseRightHom_inl]
  · simp [eraseRightHom_inr]

/-! ### Nondeterministic and Deterministic Reversal-Bounded Multicounter Machines -/

/-- One-way nondeterministic `k`-counter machine with reversal bound `revBound`
(`main.tex:313-315`). The zero-test argument `Fin k → Bool` receives `decide (c i ≠ 0)`. -/
structure NCM (Q A : Type) (k : ℕ) where
  /-- Maximum allowed reversals per counter in any accepting computation. -/
  revBound : ℕ
  /-- Transition relation `(q, input, nonZeroFlags, q', counterOps)`. -/
  Tr : Q → Option A → (Fin k → Bool) → Q → (Fin k → CounterOp) → Prop
  /-- Initial state. -/
  start : Q
  /-- Set of accepting states. -/
  accept : Set Q

/-- A configuration of a `k`-counter machine. -/
@[ext]
structure NCMConfig (Q : Type) (k : ℕ) where
  /-- Control state. -/
  state : Q
  /-- Current counter values. -/
  cnt : Fin k → ℕ
  /-- Current monotonicity direction per counter. -/
  dir : Fin k → CounterDir
  /-- Number of reversals executed so far per counter. -/
  rev : Fin k → ℕ

/-- One computation step of an `NCM`, respecting zero tests and the reversal bound. -/
@[expose] def NCM.Step {Q A : Type} {k : ℕ} (M : NCM Q A k)
    (c : NCMConfig Q k) (inp : Option A) (c' : NCMConfig Q k) : Prop :=
  ∃ ops : Fin k → CounterOp,
    M.Tr c.state inp (fun i => decide (c.cnt i ≠ 0)) c'.state ops ∧
    ∀ i : Fin k,
      (ops i).apply (c.cnt i) (c'.cnt i) ∧
      (c'.dir i, c'.rev i) = (ops i).nextDirRev (c.dir i) (c.rev i) ∧
      c'.rev i ≤ M.revBound

/-- Multi-step derivation relation of an `NCM` accumulating the consumed input word. -/
inductive NCM.Steps {Q A : Type} {k : ℕ} (M : NCM Q A k) :
    NCMConfig Q k → List A → NCMConfig Q k → Prop
  | refl (c : NCMConfig Q k) : M.Steps c [] c
  | step {c₁ c₂ c₃ : NCMConfig Q k} {inp : Option A} {w : List A}
      (h1 : M.Step c₁ inp c₂) (h2 : M.Steps c₂ w c₃) :
      M.Steps c₁ (inp.toList ++ w) c₃

theorem NCM.Steps.trans {Q A : Type} {k : ℕ} {M : NCM Q A k}
    {c₁ c₂ c₃ : NCMConfig Q k} {w₁ w₂ : List A}
    (h1 : M.Steps c₁ w₁ c₂) (h2 : M.Steps c₂ w₂ c₃) :
    M.Steps c₁ (w₁ ++ w₂) c₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact .step hs (ih h2)

/-- Initial configuration of an `NCM`. -/
@[expose] def NCM.initConfig {Q A : Type} {k : ℕ} (M : NCM Q A k) : NCMConfig Q k :=
  ⟨M.start, 0, fun _ => .init, 0⟩

@[simp] theorem NCM.initConfig_state {Q A : Type} {k : ℕ} (M : NCM Q A k) :
    M.initConfig.state = M.start := rfl

@[simp] theorem NCM.initConfig_cnt {Q A : Type} {k : ℕ} (M : NCM Q A k) :
    M.initConfig.cnt = 0 := rfl

@[simp] theorem NCM.initConfig_dir {Q A : Type} {k : ℕ} (M : NCM Q A k) :
    M.initConfig.dir = fun _ => .init := rfl

@[simp] theorem NCM.initConfig_rev {Q A : Type} {k : ℕ} (M : NCM Q A k) :
    M.initConfig.rev = 0 := rfl

/-- Language accepted by an `NCM` by final state. -/
def NCM.language {Q A : Type} {k : ℕ} (M : NCM Q A k) : Language A :=
  { w | ∃ c : NCMConfig Q k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept }

theorem NCM.mem_language_iff {Q A : Type} {k : ℕ} {M : NCM Q A k} {w : List A} :
    w ∈ M.language ↔ ∃ c : NCMConfig Q k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept :=
  Iff.rfl

/-- Determinism predicate for a reversal-bounded multicounter machine (`DCM`): from each
`(q, zeroFlags)`, either at most one `λ`-transition and no reading transitions exist, or no
`λ`-transitions exist and at most one transition exists per input symbol. -/
def NCM.IsDeterministic {Q A : Type} {k : ℕ} (M : NCM Q A k) : Prop :=
  ∀ (q : Q) (z : Fin k → Bool),
    (∀ q₁ ops₁ q₂ ops₂, M.Tr q none z q₁ ops₁ → M.Tr q none z q₂ ops₂ →
      q₁ = q₂ ∧ ops₁ = ops₂) ∧
    (∀ a q₁ ops₁ q₂ ops₂, M.Tr q none z q₁ ops₁ → ¬ M.Tr q (some a) z q₂ ops₂) ∧
    (∀ a q₁ ops₁ q₂ ops₂, M.Tr q (some a) z q₁ ops₁ → M.Tr q (some a) z q₂ ops₂ →
      q₁ = q₂ ∧ ops₁ = ops₂)

/-- The language family `NCM` (`main.tex:314`). -/
def ncmFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (Q : Type) (_ : Finite Q) (k : ℕ) (M : NCM Q α k), L = M.language }⟩

/-- The language family `DCM` (`main.tex:314`). -/
def dcmFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (Q : Type) (_ : Finite Q) (k : ℕ) (M : NCM Q α k),
    M.IsDeterministic ∧ L = M.language }⟩

theorem mem_ncmFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ ncmFamily.mem α ↔
      ∃ (Q : Type) (_ : Finite Q) (k : ℕ) (M : NCM Q α k), L = M.language := Iff.rfl

theorem mem_dcmFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ dcmFamily.mem α ↔
      ∃ (Q : Type) (_ : Finite Q) (k : ℕ) (M : NCM Q α k),
        M.IsDeterministic ∧ L = M.language := Iff.rfl

theorem dcmFamily_le_ncmFamily : dcmFamily ≤ ncmFamily := by
  rw [LanguageFamily.le_def]
  rintro α _ L ⟨Q, hQ, k, M, _, rfl⟩
  exact ⟨Q, hQ, k, M, rfl⟩

theorem regFamily_le_dcmFamily : regFamily ≤ dcmFamily := by
  rw [LanguageFamily.le_def]
  intro α _ L hL
  obtain ⟨Q, hQ, dfa, hdfa⟩ := IsRegular.iff_dfa.mp (mem_regFamily_iff.mp hL)
  let M : NCM Q α 0 :=
    { revBound := 0
      Tr := fun q inp _ q' _ => ∃ a : α, inp = some a ∧ dfa.tr q a = q'
      start := dfa.start
      accept := dfa.accept }
  refine ⟨Q, hQ, 0, M, ?_, ?_⟩
  · intro q z
    refine ⟨fun _ _ _ _ h1 => by rcases h1 with ⟨_, h, _⟩; simp at h,
      fun _ _ _ _ _ h1 => by rcases h1 with ⟨_, h, _⟩; simp at h,
      fun a q₁ ops₁ q₂ ops₂ h1 h2 => ?_⟩
    rcases h1 with ⟨a₁, ha₁, hq₁⟩
    rcases h2 with ⟨a₂, ha₂, hq₂⟩
    injection ha₁ with ha₁; injection ha₂ with ha₂; subst ha₁; subst ha₂
    exact ⟨hq₁.symm.trans hq₂, funext fun i => i.elim0⟩
  · rw [← hdfa]
    have hsound : ∀ {c₁ c₂ : NCMConfig Q 0} {w : List α},
        M.Steps c₁ w c₂ → dfa.mtr c₁.state w = c₂.state := by
      intro c₁ c₂ w h
      induction h with
      | refl _ => exact FLTS.mtr_nil_eq
      | @step c₁' c₂' c₃' inp w' h1 _ ih =>
        rcases h1 with ⟨_, ⟨a, rfl, htr⟩, _⟩
        rw [Option.toList_some, FLTS.mtr_append_eq]
        have h1' : dfa.mtr c₁'.state [a] = dfa.tr c₁'.state a := by simp [FLTS.mtr]
        rw [h1', htr]; exact ih
    have hcomp : ∀ (w : List α) (c₁ : NCMConfig Q 0),
        M.Steps c₁ w ⟨dfa.mtr c₁.state w, c₁.cnt, c₁.dir, c₁.rev⟩ := by
      intro w
      induction w with
      | nil =>
        intro c₁
        have hnil : (⟨dfa.mtr c₁.state [], c₁.cnt, c₁.dir, c₁.rev⟩ : NCMConfig Q 0) = c₁ := by
          ext <;> simp [FLTS.mtr_nil_eq]
        rw [hnil]; exact .refl _
      | cons a w ih =>
        intro c₁
        let c_mid : NCMConfig Q 0 := ⟨dfa.tr c₁.state a, c₁.cnt, c₁.dir, c₁.rev⟩
        have hstep : M.Step c₁ (some a) c_mid :=
          ⟨fun i => i.elim0, ⟨a, rfl, rfl⟩, fun i => i.elim0⟩
        have h1' : dfa.mtr c₁.state (a :: w) = dfa.mtr (dfa.tr c₁.state a) w := by
          rw [show a :: w = [a] ++ w from rfl, FLTS.mtr_append_eq]; simp [FLTS.mtr]
        simpa [c_mid, h1'] using NCM.Steps.step hstep (ih c_mid)
    ext w
    change (dfa.mtr dfa.start w ∈ dfa.accept) ↔
      ∃ c : NCMConfig Q 0, M.Steps M.initConfig w c ∧ c.state ∈ M.accept
    constructor
    · intro hw
      exact ⟨⟨dfa.mtr dfa.start w, M.initConfig.cnt, M.initConfig.dir, M.initConfig.rev⟩,
        hcomp w M.initConfig, hw⟩
    · rintro ⟨c, hst, hacc⟩
      have hm := hsound hst
      change dfa.mtr M.start w = c.state at hm
      rwa [hm]

theorem regFamily_le_ncmFamily : regFamily ≤ ncmFamily :=
  regFamily_le_dcmFamily.trans dcmFamily_le_ncmFamily

/-! ### Pushdown Automata with Reversal-Bounded Counters (`NPCM` and `NPDA`) -/

/-- A single transition rule of a pushdown automaton with `k` reversal-bounded counters. -/
structure NPCMRule (Q A Γ : Type) (k : ℕ) where
  /-- Source control state. -/
  src : Q
  /-- Consumed input symbol, or `none` for a `λ`-transition. -/
  input : Option A
  /-- Top stack symbol popped by the rule. -/
  top : Γ
  /-- Counter non-zero flags tested by the rule. -/
  zeroTest : Fin k → Bool
  /-- Destination control state. -/
  dst : Q
  /-- String pushed onto the stack in place of `top` (head = new top). -/
  push : List Γ
  /-- Counter operations executed by the rule. -/
  ops : Fin k → CounterOp

/-- One-way nondeterministic pushdown automaton with `k` reversal-bounded counters (`NPCM`,
`main.tex:314`). The rule list is explicitly finite. -/
structure NPCM (Q A Γ : Type) (k : ℕ) where
  /-- Maximum allowed reversals per counter in any accepting computation. -/
  revBound : ℕ
  /-- Bottom-of-stack symbol initially on the pushdown. -/
  initStack : Γ
  /-- Initial control state. -/
  start : Q
  /-- Set of accepting control states. -/
  accept : Set Q
  /-- Finite list of transition rules. -/
  rules : List (NPCMRule Q A Γ k)

/-- A one-way nondeterministic pushdown automaton (`NPDA`) is an `NPCM` with `0` counters. -/
abbrev NPDA (Q A Γ : Type) := NPCM Q A Γ 0

/-- A configuration of an `NPCM`. -/
@[ext]
structure NPCMConfig (Q Γ : Type) (k : ℕ) where
  /-- Control state. -/
  state : Q
  /-- Stack contents (head = top of stack). -/
  stack : List Γ
  /-- Current counter values. -/
  cnt : Fin k → ℕ
  /-- Current monotonicity direction per counter. -/
  dir : Fin k → CounterDir
  /-- Reversal count per counter. -/
  rev : Fin k → ℕ

/-- One computation step of an `NPCM`. -/
@[expose] def NPCM.Step {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k)
    (c : NPCMConfig Q Γ k) (inp : Option A) (c' : NPCMConfig Q Γ k) : Prop :=
  ∃ r ∈ M.rules, ∃ rest : List Γ,
    r.src = c.state ∧
    r.input = inp ∧
    c.stack = r.top :: rest ∧
    r.zeroTest = (fun i => decide (c.cnt i ≠ 0)) ∧
    c'.state = r.dst ∧
    c'.stack = r.push ++ rest ∧
    ∀ i : Fin k,
      (r.ops i).apply (c.cnt i) (c'.cnt i) ∧
      (c'.dir i, c'.rev i) = (r.ops i).nextDirRev (c.dir i) (c.rev i) ∧
      c'.rev i ≤ M.revBound

/-- Multi-step derivation relation of an `NPCM`. -/
inductive NPCM.Steps {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    NPCMConfig Q Γ k → List A → NPCMConfig Q Γ k → Prop
  | refl (c : NPCMConfig Q Γ k) : M.Steps c [] c
  | step {c₁ c₂ c₃ : NPCMConfig Q Γ k} {inp : Option A} {w : List A}
      (h1 : M.Step c₁ inp c₂) (h2 : M.Steps c₂ w c₃) :
      M.Steps c₁ (inp.toList ++ w) c₃

theorem NPCM.Steps.trans {Q A Γ : Type} {k : ℕ} {M : NPCM Q A Γ k}
    {c₁ c₂ c₃ : NPCMConfig Q Γ k} {w₁ w₂ : List A}
    (h1 : M.Steps c₁ w₁ c₂) (h2 : M.Steps c₂ w₂ c₃) :
    M.Steps c₁ (w₁ ++ w₂) c₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [List.append_assoc]
    exact .step hs (ih h2)

/-- Initial configuration of an `NPCM`. -/
@[expose] def NPCM.initConfig {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) : NPCMConfig Q Γ k :=
  ⟨M.start, [M.initStack], 0, fun _ => .init, 0⟩

@[simp] theorem NPCM.initConfig_state {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    M.initConfig.state = M.start := rfl

@[simp] theorem NPCM.initConfig_stack {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    M.initConfig.stack = [M.initStack] := rfl

@[simp] theorem NPCM.initConfig_cnt {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    M.initConfig.cnt = 0 := rfl

@[simp] theorem NPCM.initConfig_dir {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    M.initConfig.dir = fun _ => .init := rfl

@[simp] theorem NPCM.initConfig_rev {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) :
    M.initConfig.rev = 0 := rfl

/-- Language accepted by an `NPCM` by final state. -/
def NPCM.language {Q A Γ : Type} {k : ℕ} (M : NPCM Q A Γ k) : Language A :=
  { w | ∃ c : NPCMConfig Q Γ k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept }

theorem NPCM.mem_language_iff {Q A Γ : Type} {k : ℕ} {M : NPCM Q A Γ k} {w : List A} :
    w ∈ M.language ↔ ∃ c : NPCMConfig Q Γ k, M.Steps M.initConfig w c ∧ c.state ∈ M.accept :=
  Iff.rfl

/-- The language family `NPDA` of one-way nondeterministic pushdown automata. -/
def npdaFamily : LanguageFamily :=
  ⟨fun α _ =>
    { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : NPDA Q α Γ), L = M.language }⟩

/-- The language family `NPCM` (`main.tex:314`). -/
def npcmFamily : LanguageFamily :=
  ⟨fun α _ =>
    { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (k : ℕ) (M : NPCM Q α Γ k),
      L = M.language }⟩

theorem mem_npdaFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ npdaFamily.mem α ↔
      ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : NPDA Q α Γ), L = M.language := Iff.rfl

theorem mem_npcmFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ npcmFamily.mem α ↔
      ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (k : ℕ) (M : NPCM Q α Γ k),
        L = M.language := Iff.rfl

theorem npdaFamily_le_npcmFamily : npdaFamily ≤ npcmFamily := by
  rw [LanguageFamily.le_def]
  rintro α _ L ⟨Q, Γ, hQ, hΓ, M, rfl⟩
  exact ⟨Q, Γ, hQ, hΓ, 0, M, rfl⟩

/-- Every `NCM` embeds into an `NPCM` with trivial `Unit` pushdown stack. -/
theorem ncmFamily_le_npcmFamily : ncmFamily ≤ npcmFamily := by
  rw [LanguageFamily.le_def]
  rintro α _ L ⟨Q, hQ, k, M, rfl⟩
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype α := Fintype.ofFinite α
  let allRules : List (NPCMRule Q α Unit k) :=
    (Finset.univ :
      Finset (Q × Option α × (Fin k → Bool) × Q × (Fin k → CounterOp))).toList.filterMap
      fun ⟨q, inp, z, q', ops⟩ =>
        if M.Tr q inp z q' ops then some ⟨q, inp, (), z, q', [()], ops⟩ else none
  let M' : NPCM Q α Unit k :=
    { revBound := M.revBound
      initStack := ()
      start := M.start
      accept := M.accept
      rules := allRules }
  have hrule : ∀ r : NPCMRule Q α Unit k, r ∈ M'.rules ↔
      r.push = [()] ∧ M.Tr r.src r.input r.zeroTest r.dst r.ops := by
    intro r
    simp only [M', allRules, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and,
      Prod.exists]
    constructor
    · rintro ⟨q, inp, z, q', ops, h⟩
      split_ifs at h with htr
      injection h with hr; subst hr; exact ⟨rfl, htr⟩
    · rintro ⟨hpush, htr⟩
      refine ⟨r.src, r.input, r.zeroTest, r.dst, r.ops, ?_⟩
      simp only [htr, ↓reduceIte, Option.some.injEq]
      cases r; simp_all
  refine ⟨Q, Unit, hQ, inferInstance, k, M', ?_⟩
  have hiff : ∀ (w : List α) (c₁ c₂ : NCMConfig Q k),
      M.Steps c₁ w c₂ ↔
        M'.Steps ⟨c₁.state, [()], c₁.cnt, c₁.dir, c₁.rev⟩ w
          ⟨c₂.state, [()], c₂.cnt, c₂.dir, c₂.rev⟩ := by
    intro w c₁ c₂
    constructor
    · intro h
      induction h with
      | refl c => exact .refl _
      | @step c₁' c₂' c₃' inp w' h1 _ ih =>
        rcases h1 with ⟨ops, htr, hops⟩
        let r : NPCMRule Q α Unit k :=
          ⟨c₁'.state, inp, (), fun i => decide (c₁'.cnt i ≠ 0), c₂'.state, [()], ops⟩
        have hr : r ∈ M'.rules := (hrule r).mpr ⟨rfl, htr⟩
        exact .step ⟨r, hr, [], rfl, rfl, rfl, rfl, rfl, rfl, hops⟩ ih
    · intro h
      generalize he1 : (⟨c₁.state, [()], c₁.cnt, c₁.dir, c₁.rev⟩ : NPCMConfig Q Unit k) = cfg₁ at h
      generalize he2 : (⟨c₂.state, [()], c₂.cnt, c₂.dir, c₂.rev⟩ : NPCMConfig Q Unit k) = cfg₂ at h
      induction h generalizing c₁ c₂ with
      | refl _ =>
        have hEq := he1.trans he2.symm
        cases c₁; cases c₂
        simp only [NPCMConfig.mk.injEq] at hEq
        obtain ⟨rfl, _, rfl, rfl, rfl⟩ := hEq
        exact .refl _
      | @step cfg₁' cmid cend inp w' h1 h2 ih =>
        subst he1; subst he2
        rcases h1 with ⟨r, hr, rest, hsrc, hinp, hstk, hz, hdst, hpush', hops⟩
        obtain ⟨hpush, htr⟩ := (hrule r).mp hr
        injection hstk with _ hrest
        subst hrest
        have hstk_mid : cmid.stack = [()] := by rw [hpush', hpush]; rfl
        let cm : NCMConfig Q k := ⟨cmid.state, cmid.cnt, cmid.dir, cmid.rev⟩
        have hcm : (⟨cm.state, [()], cm.cnt, cm.dir, cm.rev⟩ : NPCMConfig Q Unit k) = cmid := by
          cases cmid
          exact NPCMConfig.ext rfl hstk_mid.symm rfl rfl rfl
        have hstep : M.Step c₁ inp cm := by
          refine ⟨r.ops, ?_, hops⟩
          dsimp only at hsrc hz
          dsimp only [cm]
          rw [← hsrc, ← hinp, ← hz, hdst]
          exact htr
        exact .step hstep (ih cm c₂ hcm rfl)
  ext w
  rw [NCM.mem_language_iff, NPCM.mem_language_iff]
  constructor
  · rintro ⟨c, hst, hacc⟩
    exact ⟨⟨c.state, [()], c.cnt, c.dir, c.rev⟩, (hiff w M.initConfig c).mp hst, hacc⟩
  · rintro ⟨c, hst, hacc⟩
    have hstk : c.stack = [()] := by
      have aux : ∀ {c₁ c₂ : NPCMConfig Q Unit k} {u : List α},
          M'.Steps c₁ u c₂ → c₁.stack = [()] → c₂.stack = [()] := by
        intro c₁ c₂ u h
        induction h with
        | refl _ => exact id
        | step h1 _ ih =>
          intro hs
          rcases h1 with ⟨r, hr, rest, _, _, hstk', _, _, hpush', _⟩
          obtain ⟨hpush, _⟩ := (hrule r).mp hr
          rw [hs] at hstk'
          injection hstk' with _ hrest
          subst hrest
          exact ih (by rw [hpush', hpush]; rfl)
      exact aux hst rfl
    let c₀ : NCMConfig Q k := ⟨c.state, c.cnt, c.dir, c.rev⟩
    have hc : (⟨c₀.state, [()], c₀.cnt, c₀.dir, c₀.rev⟩ : NPCMConfig Q Unit k) = c := by
      cases c
      exact NPCMConfig.ext rfl hstk.symm rfl rfl rfl
    exact ⟨c₀, (hiff w M.initConfig c₀).mpr (hc.symm ▸ hst), hacc⟩

/-! ### Direct Multi-Reversal to 1-Reversal Virtual Sub-Counter Trace Encoding -/

/-- Four-phase automaton state for a single virtual 1-reversal sub-counter:
- `initZero`: counter is `0`, no `C` or `D` emitted yet;
- `incPos`: counter is `> 0`, `≥ 1` `C` emitted and `0` `D` emitted;
- `decPos`: counter is `> 0`, `≥ 1` `C` and `≥ 1` `D` emitted (no further `C` allowed);
- `finalZero`: counter has returned to `0` (no further `C` or `D` allowed). -/
inductive SubPhase where
  | initZero
  | incPos
  | decPos
  | finalZero
  deriving DecidableEq

instance : Fintype SubPhase :=
  ⟨{.initZero, .incPos, .decPos, .finalZero}, fun x => by cases x <;> simp⟩

/-- Whether a virtual 1-reversal sub-counter phase represents a strictly positive counter value. -/
@[expose] def SubPhase.isPos : SubPhase → Bool
  | .incPos | .decPos => true
  | .initZero | .finalZero => false

@[simp] theorem SubPhase.isPos_initZero : SubPhase.initZero.isPos = false := rfl
@[simp] theorem SubPhase.isPos_incPos : SubPhase.incPos.isPos = true := rfl
@[simp] theorem SubPhase.isPos_decPos : SubPhase.decPos.isPos = true := rfl
@[simp] theorem SubPhase.isPos_finalZero : SubPhase.finalZero.isPos = false := rfl

/-- Whether a virtual 1-reversal sub-counter phase represents a zero counter value. -/
@[expose] def SubPhase.isZero : SubPhase → Bool
  | .initZero | .finalZero => true
  | .incPos | .decPos => false

@[simp] theorem SubPhase.isZero_initZero : SubPhase.initZero.isZero = true := rfl
@[simp] theorem SubPhase.isZero_incPos : SubPhase.incPos.isZero = false := rfl
@[simp] theorem SubPhase.isZero_decPos : SubPhase.decPos.isZero = false := rfl
@[simp] theorem SubPhase.isZero_finalZero : SubPhase.finalZero.isZero = true := rfl

/-- Virtual sub-counter index `(i, j)` for original counter `i : Fin k` and increasing phase
`j : Fin (l / 2 + 1)`. -/
abbrev SubIdx (k l : ℕ) := Fin k × Fin (l / 2 + 1)

/-- Counter parity/zero invariant along any run starting from `(cnt = 0, dir = .init, rev = 0)`. -/
@[expose] def CounterDirInv (cnt : ℕ) (dir : CounterDir) (rev : ℕ) : Prop :=
  match dir with
  | .init => cnt = 0 ∧ rev = 0
  | .inc => Even rev
  | .dec => Odd rev

theorem counterDirInv_init (cnt rev : ℕ) :
    CounterDirInv cnt .init rev ↔ cnt = 0 ∧ rev = 0 := Iff.rfl

theorem counterDirInv_inc (cnt rev : ℕ) : CounterDirInv cnt .inc rev ↔ Even rev := Iff.rfl

theorem counterDirInv_dec (cnt rev : ℕ) : CounterDirInv cnt .dec rev ↔ Odd rev := Iff.rfl

theorem counterDirInv_step {op : CounterOp} {c c' : ℕ} {d d' : CounterDir} {r r' : ℕ}
    (hinv : CounterDirInv c d r) (happ : op.apply c c')
    (hdr : (d', r') = op.nextDirRev d r) :
    CounterDirInv c' d' r' := by
  cases op <;> cases d <;>
    simp only [CounterOp.apply, CounterOp.nextDirRev, Prod.mk.injEq] at happ hdr
  · rcases hdr with ⟨rfl, rfl⟩; subst happ; exact hinv
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv
  · rcases hdr with ⟨rfl, rfl⟩; simp [CounterDirInv, hinv.2]
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv.add_one
  · simp [CounterDirInv] at hinv; omega
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv.add_one
  · rcases hdr with ⟨rfl, rfl⟩; exact hinv

/-- Finite control state of the trace machine simulating a `k`-counter `l`-reversal machine.
- `sim`: ready to simulate one transition of the counter machine;
- `emit`: sequentially emitting the `0` or `1` counter symbol (`C_u`/`D_u`) for counters `idx..k-1`;
- `drain`: draining remaining positive virtual sub-counters with `D_u` symbols before accepting. -/
inductive TraceState (Q : Type) (k l : ℕ) where
  | sim (q : Q) (dr : Fin k → CounterDir × Fin (l + 1)) (ph : SubIdx k l → SubPhase)
  | emit (nextQ : Q) (ops : Fin k → CounterOp) (idx : Fin (k + 1))
      (dr : Fin k → CounterDir × Fin (l + 1)) (ph : SubIdx k l → SubPhase)
  | drain (ph : SubIdx k l → SubPhase)

instance instFiniteTraceState {Q : Type} [Finite Q] {k l : ℕ} :
    Finite (TraceState Q k l) := by
  let S := (Q × (Fin k → CounterDir × Fin (l + 1)) × (SubIdx k l → SubPhase)) ⊕
    (Q × (Fin k → CounterOp) × Fin (k + 1) × (Fin k → CounterDir × Fin (l + 1)) ×
      (SubIdx k l → SubPhase)) ⊕
    (SubIdx k l → SubPhase)
  have : Finite S := inferInstance
  refine Finite.of_injective (f := fun s : TraceState Q k l => match s with
    | .sim q dr ph => Sum.inl (q, dr, ph)
    | .emit nq ops idx dr ph => Sum.inr (Sum.inl (nq, ops, idx, dr, ph))
    | .drain ph => Sum.inr (Sum.inr ph)) ?_
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  · subst h; rfl

/-- Single-counter emission step: updates `(dr i, ph)` for counter `i` under `op` and emits
`none` (for `.stay`), `some (inr ((i, j), false))` (for `.inc`), or
`some (inr ((i, j), true))` (for `.dec`). -/
@[expose] def EmitStep {k l : ℕ} (i : Fin k) (op : CounterOp)
    (dr : Fin k → CounterDir × Fin (l + 1)) (ph : SubIdx k l → SubPhase)
    (out : Option (SubIdx k l × Bool))
    (dr' : Fin k → CounterDir × Fin (l + 1)) (ph' : SubIdx k l → SubPhase) : Prop :=
  let nr := op.nextDirRev (dr i).1 (dr i).2.1
  ∃ hle : nr.2 ≤ l,
    dr' = Function.update dr i (nr.1, ⟨nr.2, Nat.lt_succ_of_le hle⟩) ∧
    match op with
    | .stay => out = none ∧ ph' = ph
    | .inc =>
        ∃ hlt : nr.2 / 2 < l / 2 + 1,
          let u : SubIdx k l := (i, ⟨nr.2 / 2, hlt⟩)
          (ph u = .initZero ∨ ph u = .incPos) ∧
          out = some (u, false) ∧
          ph' = Function.update ph u .incPos
    | .dec =>
        ∃ j : Fin (l / 2 + 1),
          let u : SubIdx k l := (i, j)
          (ph u = .incPos ∨ ph u = .decPos) ∧
          out = some (u, true) ∧
          (ph' = Function.update ph u .decPos ∨ ph' = Function.update ph u .finalZero)

theorem emitStep_stay {k l : ℕ} {i : Fin k}
    {dr dr' : Fin k → CounterDir × Fin (l + 1)} {ph : SubIdx k l → SubPhase}
    (hle : (CounterOp.stay.nextDirRev (dr i).1 (dr i).2.1).2 ≤ l)
    (hdr' : dr' = Function.update dr i
      ((CounterOp.stay.nextDirRev (dr i).1 (dr i).2.1).1,
        ⟨(CounterOp.stay.nextDirRev (dr i).1 (dr i).2.1).2, Nat.lt_succ_of_le hle⟩)) :
    EmitStep i .stay dr ph none dr' ph :=
  ⟨hle, hdr', rfl, rfl⟩

theorem emitStep_inc {k l : ℕ} {i : Fin k}
    {dr dr' : Fin k → CounterDir × Fin (l + 1)} {ph ph' : SubIdx k l → SubPhase}
    {u : SubIdx k l}
    (hle : (CounterOp.inc.nextDirRev (dr i).1 (dr i).2.1).2 ≤ l)
    (hdr' : dr' = Function.update dr i
      ((CounterOp.inc.nextDirRev (dr i).1 (dr i).2.1).1,
        ⟨(CounterOp.inc.nextDirRev (dr i).1 (dr i).2.1).2, Nat.lt_succ_of_le hle⟩))
    (hlt : (CounterOp.inc.nextDirRev (dr i).1 (dr i).2.1).2 / 2 < l / 2 + 1)
    (hu : u = (i, ⟨(CounterOp.inc.nextDirRev (dr i).1 (dr i).2.1).2 / 2, hlt⟩))
    (hph : ph u = .initZero ∨ ph u = .incPos)
    (hph' : ph' = Function.update ph u .incPos) :
    EmitStep i .inc dr ph (some (u, false)) dr' ph' := by
  subst hu
  exact ⟨hle, hdr', hlt, hph, rfl, hph'⟩

theorem emitStep_dec {k l : ℕ} {i : Fin k}
    {dr dr' : Fin k → CounterDir × Fin (l + 1)} {ph ph' : SubIdx k l → SubPhase}
    {j : Fin (l / 2 + 1)}
    (hle : (CounterOp.dec.nextDirRev (dr i).1 (dr i).2.1).2 ≤ l)
    (hdr' : dr' = Function.update dr i
      ((CounterOp.dec.nextDirRev (dr i).1 (dr i).2.1).1,
        ⟨(CounterOp.dec.nextDirRev (dr i).1 (dr i).2.1).2, Nat.lt_succ_of_le hle⟩))
    (hph : ph (i, j) = .incPos ∨ ph (i, j) = .decPos)
    (hph' : ph' = Function.update ph (i, j) .decPos ∨
      ph' = Function.update ph (i, j) .finalZero) :
    EmitStep i .dec dr ph (some ((i, j), true)) dr' ph' :=
  ⟨hle, hdr', j, hph, rfl, hph'⟩

/-- Single drain step: nondeterministically decrements any positive virtual sub-counter `u`. -/
@[expose] def DrainStep {k l : ℕ} (ph : SubIdx k l → SubPhase)
    (out : SubIdx k l × Bool) (ph' : SubIdx k l → SubPhase) : Prop :=
  ∃ u : SubIdx k l,
    (ph u = .incPos ∨ ph u = .decPos) ∧
    out = (u, true) ∧
    (ph' = Function.update ph u .decPos ∨ ph' = Function.update ph u .finalZero)

/-- Phase-monotonicity and emission-count invariant of a single virtual sub-counter `u` along a
sequence of `SubPhase` transitions and trace symbols. -/
def PhaseCompat {A : Type} {k l : ℕ} (u : SubIdx k l)
    (p₁ p₂ : SubPhase) (w : List (A ⊕ (SubIdx k l × Bool))) : Prop :=
  let c := parikh w (Sum.inr (u, false))
  let d := parikh w (Sum.inr (u, true))
  match p₁, p₂ with
  | .initZero, .initZero => c = 0 ∧ d = 0
  | .initZero, .incPos => 1 ≤ c ∧ d = 0
  | .initZero, .decPos => 1 ≤ c ∧ 1 ≤ d
  | .initZero, .finalZero => 1 ≤ c ∧ 1 ≤ d
  | .incPos, .incPos => d = 0
  | .incPos, .decPos => 1 ≤ d
  | .incPos, .finalZero => 1 ≤ d
  | .decPos, .decPos => c = 0
  | .decPos, .finalZero => c = 0 ∧ 1 ≤ d
  | .finalZero, .finalZero => c = 0 ∧ d = 0
  | _, _ => False

theorem phaseCompat_nil {A : Type} {k l : ℕ} (u : SubIdx k l) (p : SubPhase) :
    PhaseCompat (A := A) u p p [] := by
  cases p <;> simp [PhaseCompat]

theorem phaseCompat_trans {A : Type} {k l : ℕ} (u : SubIdx k l)
    {p₁ p₂ p₃ : SubPhase} {w₁ w₂ : List (A ⊕ (SubIdx k l × Bool))}
    (h1 : PhaseCompat u p₁ p₂ w₁) (h2 : PhaseCompat u p₂ p₃ w₂) :
    PhaseCompat u p₁ p₃ (w₁ ++ w₂) := by
  simp only [PhaseCompat, parikh_append, Pi.add_apply] at h1 h2 ⊢
  cases p₁ <;> cases p₂ <;> cases p₃ <;> simp_all <;> omega

theorem phaseCompat_of_unchanged {A : Type} {k l : ℕ} (u : SubIdx k l) (p : SubPhase)
    (w : List (A ⊕ (SubIdx k l × Bool)))
    (hc : parikh w (Sum.inr (u, false)) = 0) (hd : parikh w (Sum.inr (u, true)) = 0) :
    PhaseCompat u p p w := by
  cases p <;> simp [PhaseCompat, hc, hd]

theorem phaseCompat_of_inc {A : Type} {k l : ℕ} (u : SubIdx k l) {p : SubPhase}
    (hp : p = .initZero ∨ p = .incPos) :
    PhaseCompat (A := A) u p .incPos [Sum.inr (u, false)] := by
  have hne : (Sum.inr (u, true) : A ⊕ (SubIdx k l × Bool)) ≠ Sum.inr (u, false) := by
    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
  rcases hp with rfl | rfl <;>
    simp [PhaseCompat, parikh_singleton_self, parikh_singleton_ne hne]

theorem phaseCompat_of_dec {A : Type} {k l : ℕ} (u : SubIdx k l) {p p' : SubPhase}
    (hp : p = .incPos ∨ p = .decPos) (hp' : p' = .decPos ∨ p' = .finalZero) :
    PhaseCompat (A := A) u p p' [Sum.inr (u, true)] := by
  have hne : (Sum.inr (u, false) : A ⊕ (SubIdx k l × Bool)) ≠ Sum.inr (u, true) := by
    intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
  rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
    simp [PhaseCompat, parikh_singleton_self, parikh_singleton_ne hne]

/-- Key soundness lemma: if a full trace `w₁ ++ w₂` starts at `.initZero`, passes through `p` at
the cut `(w₁, w₂)`, ends in `.initZero` or `.finalZero`, and has `#C_u = #D_u`, then
`#C_u(w₁) ≥ #D_u(w₁)` and `#C_u(w₁) - #D_u(w₁) > 0 ↔ p.isPos = true`. -/
theorem phaseCompat_prefix_value {A : Type} {k l : ℕ} {u : SubIdx k l}
    {p pEnd : SubPhase} {w₁ w₂ : List (A ⊕ (SubIdx k l × Bool))}
    (h1 : PhaseCompat u .initZero p w₁) (h2 : PhaseCompat u p pEnd w₂)
    (hend : pEnd.isZero = true)
    (heq : parikh (w₁ ++ w₂) (Sum.inr (u, false)) = parikh (w₁ ++ w₂) (Sum.inr (u, true))) :
    parikh w₁ (Sum.inr (u, true)) ≤ parikh w₁ (Sum.inr (u, false)) ∧
    decide (parikh w₁ (Sum.inr (u, false)) - parikh w₁ (Sum.inr (u, true)) ≠ 0) = p.isPos := by
  simp only [PhaseCompat, parikh_append, Pi.add_apply] at h1 h2 heq
  cases pEnd <;> simp [SubPhase.isZero] at hend
  · cases p <;> simp_all [SubPhase.isPos]
  · cases p <;> simp_all [SubPhase.isPos] <;> omega

/-- Phase-sum non-zero flag of original counter `i`. -/
@[expose] def phIsPos {k l : ℕ} (ph : SubIdx k l → SubPhase) (i : Fin k) : Bool :=
  decide (∃ j : Fin (l / 2 + 1), (ph (i, j)).isPos = true)

theorem phIsPos_eq_true_iff {k l : ℕ} (ph : SubIdx k l → SubPhase) (i : Fin k) :
    phIsPos ph i = true ↔ ∃ j : Fin (l / 2 + 1), (ph (i, j)).isPos = true := by
  simp [phIsPos]

/-- Value of virtual sub-counter `u` after prefix `w₁`. -/
@[expose] noncomputable def subVal {A : Type} {k l : ℕ}
    (w₁ : List (A ⊕ (SubIdx k l × Bool))) (u : SubIdx k l) : ℕ :=
  parikh w₁ (Sum.inr (u, false)) - parikh w₁ (Sum.inr (u, true))

theorem parikh_true_lt_false_of_subVal_ne_zero {A : Type} {k l : ℕ}
    {w : List (A ⊕ (SubIdx k l × Bool))} {u : SubIdx k l} (hne : subVal w u ≠ 0) :
    parikh w (Sum.inr (u, true)) < parikh w (Sum.inr (u, false)) := by
  simp only [subVal] at hne; omega

/-- Reconstructed value of original counter `i` as sum of its virtual sub-counters. -/
@[expose] noncomputable def sumSubVal {A : Type} {k l : ℕ}
    (w₁ : List (A ⊕ (SubIdx k l × Bool))) (i : Fin k) : ℕ :=
  ∑ j : Fin (l / 2 + 1), subVal w₁ (i, j)

theorem sumSubVal_eq_zero_iff {A : Type} {k l : ℕ}
    (w : List (A ⊕ (SubIdx k l × Bool))) (i : Fin k) :
    sumSubVal w i = 0 ↔ ∀ j : Fin (l / 2 + 1), subVal w (i, j) = 0 := by
  simp [sumSubVal]

theorem sumSubVal_nil {A : Type} {k l : ℕ} (i : Fin k) :
    sumSubVal (A := A) (k := k) (l := l) [] i = 0 := by
  simp [sumSubVal, subVal]

theorem sumSubVal_append_inl {A : Type} {k l : ℕ}
    (w : List (A ⊕ (SubIdx k l × Bool))) (a : A) (i : Fin k) :
    sumSubVal (w ++ [Sum.inl a]) i = sumSubVal w i := by
  simp only [sumSubVal, subVal, parikh_append, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : (Sum.inr ((i, j), false) : A ⊕ (SubIdx k l × Bool)) ≠ Sum.inl a := by
    intro h; cases h
  have h2 : (Sum.inr ((i, j), true) : A ⊕ (SubIdx k l × Bool)) ≠ Sum.inl a := by
    intro h; cases h
  simp [parikh_singleton_ne h1, parikh_singleton_ne h2]

theorem sumSubVal_append_inc {A : Type} {k l : ℕ}
    (w : List (A ⊕ (SubIdx k l × Bool))) (u : SubIdx k l) (i : Fin k)
    (hle : parikh w (Sum.inr (u, true)) ≤ parikh w (Sum.inr (u, false))) :
    sumSubVal (w ++ [Sum.inr (u, false)]) i =
      if i = u.1 then sumSubVal w i + 1 else sumSubVal w i := by
  rcases u with ⟨i₀, j₀⟩
  simp only [sumSubVal, subVal, parikh_append, Pi.add_apply]
  let e₀ : A ⊕ (SubIdx k l × Bool) := Sum.inr ((i₀, j₀), false)
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin (l / 2 + 1),
        parikh w (Sum.inr ((i, j), false)) + parikh [e₀] (Sum.inr ((i, j), false)) -
          (parikh w (Sum.inr ((i, j), true)) + parikh [e₀] (Sum.inr ((i, j), true))) =
        (parikh w (Sum.inr ((i, j), false)) - parikh w (Sum.inr ((i, j), true))) +
          if j = j₀ then 1 else 0 := by
      intro j
      have hne2 : Sum.inr ((i, j), true) ≠ e₀ := by
        intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
      by_cases hj : j = j₀
      · subst hj
        rw [parikh_singleton_self, parikh_singleton_ne hne2]
        simp only [add_zero, ↓reduceIte]; omega
      · have hne1 : Sum.inr ((i, j), false) ≠ e₀ := by
          intro h; apply hj; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).1).2
        rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
        simp [hj]
    calc ∑ j : Fin (l / 2 + 1),
          (parikh w (Sum.inr ((i, j), false)) + parikh [e₀] (Sum.inr ((i, j), false)) -
            (parikh w (Sum.inr ((i, j), true)) + parikh [e₀] (Sum.inr ((i, j), true))))
        = ∑ j : Fin (l / 2 + 1),
          ((parikh w (Sum.inr ((i, j), false)) - parikh w (Sum.inr ((i, j), true))) +
            if j = j₀ then 1 else 0) := Finset.sum_congr rfl fun j _ => hterm j
      _ = (∑ j : Fin (l / 2 + 1),
            (parikh w (Sum.inr ((i, j), false)) - parikh w (Sum.inr ((i, j), true)))) + 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀]
          simp
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne1 : Sum.inr ((i, j), false) ≠ e₀ := by
      intro h; apply hi; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).1).1
    have hne2 : Sum.inr ((i, j), true) ≠ e₀ := by
      intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
    rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]; simp

theorem sumSubVal_append_dec {A : Type} {k l : ℕ}
    (w : List (A ⊕ (SubIdx k l × Bool))) (u : SubIdx k l) (i : Fin k)
    (hlt : parikh w (Sum.inr (u, true)) < parikh w (Sum.inr (u, false))) :
    (if i = u.1 then sumSubVal (w ++ [Sum.inr (u, true)]) i + 1
     else sumSubVal (w ++ [Sum.inr (u, true)]) i) = sumSubVal w i := by
  rcases u with ⟨i₀, j₀⟩
  simp only [sumSubVal, subVal, parikh_append, Pi.add_apply]
  let e₀ : A ⊕ (SubIdx k l × Bool) := Sum.inr ((i₀, j₀), true)
  by_cases hi : i = i₀
  · subst hi
    simp only [↓reduceIte]
    have hterm : ∀ j : Fin (l / 2 + 1),
        (parikh w (Sum.inr ((i, j), false)) + parikh [e₀] (Sum.inr ((i, j), false)) -
          (parikh w (Sum.inr ((i, j), true)) + parikh [e₀] (Sum.inr ((i, j), true)))) +
          (if j = j₀ then 1 else 0) =
        parikh w (Sum.inr ((i, j), false)) - parikh w (Sum.inr ((i, j), true)) := by
      intro j
      have hne1 : Sum.inr ((i, j), false) ≠ e₀ := by
        intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
      by_cases hj : j = j₀
      · subst hj
        rw [parikh_singleton_ne hne1, parikh_singleton_self]
        simp only [add_zero, ↓reduceIte]; omega
      · have hne2 : Sum.inr ((i, j), true) ≠ e₀ := by
          intro h; apply hj; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).1).2
        rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]
        simp [hj]
    calc (∑ j : Fin (l / 2 + 1),
          (parikh w (Sum.inr ((i, j), false)) + parikh [e₀] (Sum.inr ((i, j), false)) -
            (parikh w (Sum.inr ((i, j), true)) + parikh [e₀] (Sum.inr ((i, j), true))))) + 1
        = ∑ j : Fin (l / 2 + 1),
          ((parikh w (Sum.inr ((i, j), false)) + parikh [e₀] (Sum.inr ((i, j), false)) -
            (parikh w (Sum.inr ((i, j), true)) + parikh [e₀] (Sum.inr ((i, j), true)))) +
            if j = j₀ then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀]; simp
      _ = ∑ j : Fin (l / 2 + 1),
            (parikh w (Sum.inr ((i, j), false)) - parikh w (Sum.inr ((i, j), true))) :=
          Finset.sum_congr rfl fun j _ => hterm j
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne1 : Sum.inr ((i, j), false) ≠ e₀ := by
      intro h; injection h with h; exact Bool.noConfusion (Prod.mk.inj h).2
    have hne2 : Sum.inr ((i, j), true) ≠ e₀ := by
      intro h; apply hi; injection h with h; exact (Prod.mk.inj (Prod.mk.inj h).1).1
    rw [parikh_singleton_ne hne1, parikh_singleton_ne hne2]; simp

end Papers.arxiv_2212_01301
