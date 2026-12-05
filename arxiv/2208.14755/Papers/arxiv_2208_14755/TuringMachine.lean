module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sum

import Mathlib.Computability.StateTransition

/-!
# Turing Machines and Bridge from Mathlib's `Turing.TM0`

This module formalizes the deterministic single-tape Turing machine model
`M = ⟨Q, Σ, q_I, q_h, δ⟩` from Section 3 (lines 326–331) of Ori Roth,
*Python Type Hints are Turing Complete* (`arXiv:2208.14755`), together with:

1. An oriented half-tape configuration view (`RothTM.OrientedCfg`) that matches the
   left- and right-facing subtyping machine queries of Section 3 (`table:new:encoding`,
   `eq:new:initial:query`) in exact lockstep.
2. A faithful step-for-step simulation (`RothTM.ofTM0`) of any Mathlib Post–Turing machine
   `Turing.TM0.Machine Γ Λ`, proving `(Turing.TM0.eval M w).Dom ↔ (RothTM.ofTM0 M).Accepts w`.

## Main definitions

* `RothTM`: Turing machine `⟨Q, Σ, q_I, q_h, δ⟩` with partial transition function
  `δ : Q × (Σ ∪ {⊥}) ⇀ Q × Σ × {L, R}` writing non-blank symbols `b ∈ Σ`.
* `RothTM.Cfg`, `RothTM.step`, `RothTM.StepsIn`, `RothTM.AcceptsIn`, `RothTM.Accepts`,
  `RothTM.RejectsIn`: standard configuration semantics.
* `RothTM.OrientedCfg`, `RothTM.orientedStep`, `RothTM.OrientedStepsIn`: oriented
  half-tape configuration semantics used in Section 3.
* `TM0State`, `RothTM.ofTM0`: faithful simulation of `Turing.TM0.Machine`.

## Main results

* `RothTM.orientedStep_toCfg` and `RothTM.acceptsIn_iff_oriented`: exact lockstep
  equivalence between standard and oriented TM execution.
* `RothTM.tm0_eval_dom_iff_accepts`: a `Turing.TM0.Machine` halts on input `w` if and only
  if `RothTM.ofTM0 M` accepts `w`.
-/

public section

namespace Papers.arxiv_2208_14755

universe u v

/-! ## Direction Helper -/

/-- Reverse a Turing machine head direction (`L ↔ R`). -/
@[expose] def dirFlip : Turing.Dir → Turing.Dir
  | .left => .right
  | .right => .left

@[simp]
theorem dirFlip_left : dirFlip .left = .right := rfl

@[simp]
theorem dirFlip_right : dirFlip .right = .left := rfl

@[simp]
theorem dirFlip_flip (d : Turing.Dir) : dirFlip (dirFlip d) = d := by
  cases d <;> rfl

theorem dirFlip_ne (d : Turing.Dir) : dirFlip d ≠ d := by
  cases d <;> decide

/-! ## Roth's Turing Machine Model (Section 3, lines 326–331) -/

/-- Deterministic single-tape Turing machine `M = ⟨Q, Γ, q_I, q_h, δ⟩` (Section 3,
lines 326–331). Tape cells hold either a symbol in `Γ` (`some a`) or the blank `⊥` (`none`);
every defined transition writes a non-blank symbol `b : Γ` and moves `L` or `R`. The machine
accepts upon reaching the termination state `halt` (`q_h`) and rejects when `delta` is
undefined (`none`) in a non-halting state. -/
@[ext]
structure RothTM (Q : Type u) (Γ : Type v) : Type max u v where
  /-- Initial state `q_I`. -/
  init : Q
  /-- Accepting termination state `q_h`. -/
  halt : Q
  /-- Partial transition function `δ : Q × (Γ ∪ {⊥}) ⇀ Q × Γ × {L, R}`. -/
  delta : Q → Option Γ → Option (Q × Γ × Turing.Dir)
  /-- The termination state `q_h` has no outgoing transitions. -/
  delta_halt : ∀ a, delta halt a = none

namespace RothTM

variable {Q : Type u} {Γ : Type v}

/-- Standard Turing machine configuration `(state, left, head, right)`, where `left` stores
cells strictly left of the head (nearest first) and `right` stores cells strictly right of
the head (nearest first), with `none` representing an unvisited blank cell `⊥`. -/
@[ext]
structure Cfg (Q : Type u) (Γ : Type v) : Type max u v where
  /-- Current control state. -/
  state : Q
  /-- Tape cells strictly left of the head (nearest first). -/
  left : List Γ
  /-- Current cell under the head (`none` = blank `⊥`). -/
  head : Option Γ
  /-- Tape cells strictly right of the head (nearest first). -/
  right : List Γ
  deriving DecidableEq, Repr

/-- Initial configuration of `M` on input word `w = a₁…aₘ` (Figure 1, lines 215–216). -/
@[expose] def initCfg (M : RothTM Q Γ) (w : List Γ) : Cfg Q Γ where
  state := M.init
  left := []
  head := w.head?
  right := w.tail

/-- Single transition step of `M`. Returns `none` in the halting state or on undefined `δ`. -/
@[expose] def step (M : RothTM Q Γ) (c : Cfg Q Γ) : Option (Cfg Q Γ) :=
  match M.delta c.state c.head with
  | none => none
  | some (q', b, .left) => some ⟨q', c.left.tail, c.left.head?, b :: c.right⟩
  | some (q', b, .right) => some ⟨q', b :: c.left, c.right.head?, c.right.tail⟩

theorem step_of_halt (M : RothTM Q Γ) {c : Cfg Q Γ} (h : c.state = M.halt) :
    M.step c = none := by
  simp [step, h, M.delta_halt]

/-- Exact `t`-step execution relation of `M`. -/
inductive StepsIn (M : RothTM Q Γ) : ℕ → Cfg Q Γ → Cfg Q Γ → Prop
  /-- Zero steps. -/
  | zero (c : Cfg Q Γ) : StepsIn M 0 c c
  /-- One step followed by `t` steps. -/
  | succ {t : ℕ} {c₁ c₂ c₃ : Cfg Q Γ}
      (hstep : M.step c₁ = some c₂) (hrest : StepsIn M t c₂ c₃) :
      StepsIn M (t + 1) c₁ c₃

theorem stepsIn_unique {M : RothTM Q Γ} {t : ℕ} {c c₁ c₂ : Cfg Q Γ}
    (h₁ : M.StepsIn t c c₁) (h₂ : M.StepsIn t c c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | zero _ =>
    cases h₂
    rfl
  | succ hstep _ ih =>
    cases h₂ with
    | succ hstep₂ hrest₂ =>
      rw [hstep] at hstep₂
      cases hstep₂
      exact ih hrest₂

theorem stepsIn_trans {M : RothTM Q Γ} {t₁ t₂ : ℕ} {c₁ c₂ c₃ : Cfg Q Γ}
    (h₁ : M.StepsIn t₁ c₁ c₂) (h₂ : M.StepsIn t₂ c₂ c₃) :
    M.StepsIn (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | succ hstep _ ih =>
    rw [Nat.succ_add]
    exact .succ hstep (ih h₂)

/-- `M` accepts input `w` in exactly `t` steps (reaches termination state `q_h`). -/
def AcceptsIn (M : RothTM Q Γ) (t : ℕ) (w : List Γ) : Prop :=
  ∃ c, M.StepsIn t (M.initCfg w) c ∧ c.state = M.halt

theorem acceptsIn_iff (M : RothTM Q Γ) (t : ℕ) (w : List Γ) :
    M.AcceptsIn t w ↔ ∃ c, M.StepsIn t (M.initCfg w) c ∧ c.state = M.halt := Iff.rfl

/-- `M` accepts input `w` if it reaches `q_h` in finitely many steps (Section 3, line 330). -/
def Accepts (M : RothTM Q Γ) (w : List Γ) : Prop :=
  ∃ t, M.AcceptsIn t w

theorem accepts_iff (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔ ∃ t, M.AcceptsIn t w := Iff.rfl

/-- `M` rejects input `w` in `t` steps if it reaches a non-halting configuration with
undefined transition `δ(q, a)` (Section 3, line 463). -/
def RejectsIn (M : RothTM Q Γ) (t : ℕ) (w : List Γ) : Prop :=
  ∃ c, M.StepsIn t (M.initCfg w) c ∧ c.state ≠ M.halt ∧ M.step c = none

theorem rejectsIn_iff (M : RothTM Q Γ) (t : ℕ) (w : List Γ) :
    M.RejectsIn t w ↔ ∃ c, M.StepsIn t (M.initCfg w) c ∧ c.state ≠ M.halt ∧ M.step c = none :=
  Iff.rfl

theorem stepsIn_eq_of_step_none {M : RothTM Q Γ} {t₁ t₂ : ℕ} {c c₁ c₂ : Cfg Q Γ}
    (h₁ : M.StepsIn t₁ c c₁) (hnone₁ : M.step c₁ = none)
    (h₂ : M.StepsIn t₂ c c₂) (hnone₂ : M.step c₂ = none) :
    t₁ = t₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing t₂ with
  | zero _ =>
    cases h₂ with
    | zero _ => exact ⟨rfl, rfl⟩
    | succ hstep _ => rw [hnone₁] at hstep; cases hstep
  | succ hstep₁ _ ih =>
    cases h₂ with
    | zero _ => rw [hnone₂] at hstep₁; cases hstep₁
    | succ hstep₂ hrest₂ =>
      rw [hstep₁] at hstep₂
      cases hstep₂
      obtain ⟨ht, hc⟩ := ih hnone₁ hrest₂
      exact ⟨congrArg Nat.succ ht, hc⟩

theorem acceptsIn_unique {M : RothTM Q Γ} {t₁ t₂ : ℕ} {w : List Γ}
    (h₁ : M.AcceptsIn t₁ w) (h₂ : M.AcceptsIn t₂ w) : t₁ = t₂ := by
  rcases h₁ with ⟨c₁, hs₁, hq₁⟩
  rcases h₂ with ⟨c₂, hs₂, hq₂⟩
  exact (stepsIn_eq_of_step_none hs₁ (M.step_of_halt hq₁) hs₂ (M.step_of_halt hq₂)).1

theorem not_accepts_of_rejectsIn {M : RothTM Q Γ} {t : ℕ} {w : List Γ}
    (hrej : M.RejectsIn t w) : ¬ M.Accepts w := by
  rintro ⟨t', c', hs', hq'⟩
  rcases hrej with ⟨c, hs, hne, hnone⟩
  have ⟨_, hceq⟩ := stepsIn_eq_of_step_none hs hnone hs' (M.step_of_halt hq')
  exact hne (hceq ▸ hq')

/-! ## Oriented Half-Tape Configurations (Section 3 Encoding Invariant) -/

/-- Oriented configuration `(state, dir, back, front)` matching the subtyping query
`Q_state^dir (encodeHalf back) <: encodeHalf front`:
* `dir` is the head orientation (`L` or `R`),
* `back` lists cells strictly behind the head (nearest first),
* `front` lists cells from the head forward in direction `dir` (head cell first; `[]` means
  the head is on the blank sentinel `⊥`). -/
@[ext]
structure OrientedCfg (Q : Type u) (Γ : Type v) : Type max u v where
  /-- Current control state. -/
  state : Q
  /-- Current head orientation (`left` or `right`). -/
  dir : Turing.Dir
  /-- Half-tape strictly behind the head (nearest first). -/
  back : List Γ
  /-- Half-tape from the head forward in direction `dir` (head cell first). -/
  front : List Γ
  deriving DecidableEq

/-- Initial oriented configuration (right-facing, matching Eq. `eq:new:initial:query`). -/
@[expose] def OrientedCfg.init (M : RothTM Q Γ) (w : List Γ) : OrientedCfg Q Γ where
  state := M.init
  dir := .right
  back := []
  front := w

@[simp]
theorem OrientedCfg.init_state (M : RothTM Q Γ) (w : List Γ) :
    (OrientedCfg.init M w).state = M.init := rfl

@[simp]
theorem OrientedCfg.init_dir (M : RothTM Q Γ) (w : List Γ) :
    (OrientedCfg.init M w).dir = .right := rfl

@[simp]
theorem OrientedCfg.init_back (M : RothTM Q Γ) (w : List Γ) :
    (OrientedCfg.init M w).back = [] := rfl

@[simp]
theorem OrientedCfg.init_front (M : RothTM Q Γ) (w : List Γ) :
    (OrientedCfg.init M w).front = w := rfl

/-- Forget head orientation to obtain the standard `RothTM.Cfg`. -/
@[expose] def OrientedCfg.toCfg (c : OrientedCfg Q Γ) : Cfg Q Γ :=
  match c.dir with
  | .right => ⟨c.state, c.back, c.front.head?, c.front.tail⟩
  | .left => ⟨c.state, c.front.tail, c.front.head?, c.back⟩

theorem OrientedCfg.init_toCfg (M : RothTM Q Γ) (w : List Γ) :
    (OrientedCfg.init M w).toCfg = M.initCfg w := rfl

/-- Single transition step on oriented configurations. -/
@[expose] def orientedStep (M : RothTM Q Γ) (c : OrientedCfg Q Γ) : Option (OrientedCfg Q Γ) :=
  match M.delta c.state c.front.head? with
  | none => none
  | some (q', b, d') =>
      if d' = c.dir then
        some ⟨q', c.dir, b :: c.back, c.front.tail⟩
      else
        some ⟨q', dirFlip c.dir, b :: c.front.tail, c.back⟩

theorem orientedStep_of_halt (M : RothTM Q Γ) {c : OrientedCfg Q Γ} (h : c.state = M.halt) :
    M.orientedStep c = none := by
  simp [orientedStep, h, M.delta_halt]

theorem orientedStep_nil_same (M : RothTM Q Γ) {q q' : Q} {b : Γ} {d : Turing.Dir}
    {back : List Γ} (hδ : M.delta q none = some (q', b, d)) :
    M.orientedStep ⟨q, d, back, []⟩ = some ⟨q', d, b :: back, []⟩ := by
  simp [orientedStep, hδ]

theorem orientedStep_nil_opp (M : RothTM Q Γ) {q q' : Q} {b : Γ} {d : Turing.Dir}
    {back : List Γ} (hδ : M.delta q none = some (q', b, dirFlip d)) :
    M.orientedStep ⟨q, d, back, []⟩ = some ⟨q', dirFlip d, [b], back⟩ := by
  have hne : dirFlip d ≠ d := by cases d <;> decide
  simp [orientedStep, hδ, hne]

theorem orientedStep_cons_same (M : RothTM Q Γ) {q q' : Q} {a b : Γ} {d : Turing.Dir}
    {back rest : List Γ} (hδ : M.delta q (some a) = some (q', b, d)) :
    M.orientedStep ⟨q, d, back, a :: rest⟩ = some ⟨q', d, b :: back, rest⟩ := by
  simp [orientedStep, hδ]

theorem orientedStep_cons_opp (M : RothTM Q Γ) {q q' : Q} {a b : Γ} {d : Turing.Dir}
    {back rest : List Γ} (hδ : M.delta q (some a) = some (q', b, dirFlip d)) :
    M.orientedStep ⟨q, d, back, a :: rest⟩ = some ⟨q', dirFlip d, b :: rest, back⟩ := by
  have hne : dirFlip d ≠ d := by cases d <;> decide
  simp [orientedStep, hδ, hne]

/-- Four-way case elimination for an oriented TM transition `M.orientedStep c = some c'`,
corresponding directly to Cases I–IV of Section 3 (and their `L ↔ R` duals). -/
theorem orientedStep_cases {M : RothTM Q Γ} {c c' : OrientedCfg Q Γ}
    (hstep : M.orientedStep c = some c') :
    (∃ q q' a b d back rest, c = ⟨q, d, back, a :: rest⟩ ∧ c' = ⟨q', d, b :: back, rest⟩ ∧
      q ≠ M.halt ∧ M.delta q (some a) = some (q', b, d)) ∨
    (∃ q q' a b d back rest, c = ⟨q, d, back, a :: rest⟩ ∧
      c' = ⟨q', dirFlip d, b :: rest, back⟩ ∧
      q ≠ M.halt ∧ M.delta q (some a) = some (q', b, dirFlip d)) ∨
    (∃ q q' b d back, c = ⟨q, d, back, []⟩ ∧ c' = ⟨q', d, b :: back, []⟩ ∧
      q ≠ M.halt ∧ M.delta q none = some (q', b, d)) ∨
    (∃ q q' b d back, c = ⟨q, d, back, []⟩ ∧ c' = ⟨q', dirFlip d, [b], back⟩ ∧
      q ≠ M.halt ∧ M.delta q none = some (q', b, dirFlip d)) := by
  rcases c with ⟨q, d, back, front⟩
  have hne : q ≠ M.halt := by
    intro hq; subst hq
    simp [orientedStep, M.delta_halt] at hstep
  cases front with
  | nil =>
    simp only [orientedStep, List.head?_nil, List.tail_nil] at hstep
    cases hδ : M.delta q none with
    | none => simp [hδ] at hstep
    | some r =>
      rcases r with ⟨q', b, d'⟩
      rw [hδ] at hstep
      by_cases hdir : d' = d
      · subst hdir
        simp only [↓reduceIte, Option.some.injEq] at hstep
        exact Or.inr (Or.inr (Or.inl ⟨q, q', b, d', back, rfl, hstep.symm, hne, hδ⟩))
      · have hd' : d' = dirFlip d := by cases d <;> cases d' <;> simp_all
        subst hd'
        simp only [hdir, ↓reduceIte, Option.some.injEq] at hstep
        exact Or.inr (Or.inr (Or.inr ⟨q, q', b, d, back, rfl, hstep.symm, hne, hδ⟩))
  | cons a rest =>
    simp only [orientedStep, List.head?_cons, List.tail_cons] at hstep
    cases hδ : M.delta q (some a) with
    | none => simp [hδ] at hstep
    | some r =>
      rcases r with ⟨q', b, d'⟩
      rw [hδ] at hstep
      by_cases hdir : d' = d
      · subst hdir
        simp only [↓reduceIte, Option.some.injEq] at hstep
        exact Or.inl ⟨q, q', a, b, d', back, rest, rfl, hstep.symm, hne, hδ⟩
      · have hd' : d' = dirFlip d := by cases d <;> cases d' <;> simp_all
        subst hd'
        simp only [hdir, ↓reduceIte, Option.some.injEq] at hstep
        exact Or.inr (Or.inl ⟨q, q', a, b, d, back, rest, rfl, hstep.symm, hne, hδ⟩)

/-- Exact lockstep commutation between `orientedStep` and `step`. -/
theorem orientedStep_toCfg (M : RothTM Q Γ) (c : OrientedCfg Q Γ) :
    (M.orientedStep c).map OrientedCfg.toCfg = M.step c.toCfg := by
  rcases c with ⟨q, d, back, front⟩
  cases d with
  | right =>
    simp only [orientedStep, OrientedCfg.toCfg, step]
    cases h : M.delta q front.head? with
    | none => rfl
    | some r =>
      rcases r with ⟨q', b, d'⟩
      cases d' <;> rfl
  | left =>
    simp only [orientedStep, OrientedCfg.toCfg, step]
    cases h : M.delta q front.head? with
    | none => rfl
    | some r =>
      rcases r with ⟨q', b, d'⟩
      cases d' <;> rfl

/-- Exact `t`-step execution on oriented configurations. -/
inductive OrientedStepsIn (M : RothTM Q Γ) : ℕ → OrientedCfg Q Γ → OrientedCfg Q Γ → Prop
  /-- Zero steps. -/
  | zero (c : OrientedCfg Q Γ) : OrientedStepsIn M 0 c c
  /-- One oriented step followed by `t` steps. -/
  | succ {t : ℕ} {c₁ c₂ c₃ : OrientedCfg Q Γ}
      (hstep : M.orientedStep c₁ = some c₂) (hrest : OrientedStepsIn M t c₂ c₃) :
      OrientedStepsIn M (t + 1) c₁ c₃

theorem orientedStepsIn_toCfg {M : RothTM Q Γ} {t : ℕ} {c₁ c₂ : OrientedCfg Q Γ}
    (h : M.OrientedStepsIn t c₁ c₂) : M.StepsIn t c₁.toCfg c₂.toCfg := by
  induction h with
  | zero _ => exact .zero _
  | @succ t c₁' c₂' c₃' hstep _ ih =>
    have hcomm := M.orientedStep_toCfg c₁'
    rw [hstep] at hcomm
    exact .succ hcomm.symm ih

theorem exists_orientedStepsIn_of_stepsIn {M : RothTM Q Γ} {t : ℕ}
    {c₁ : OrientedCfg Q Γ} {c₂ : Cfg Q Γ}
    (h : M.StepsIn t c₁.toCfg c₂) :
    ∃ c₂' : OrientedCfg Q Γ, M.OrientedStepsIn t c₁ c₂' ∧ c₂'.toCfg = c₂ := by
  generalize hc : c₁.toCfg = cfg₁ at h
  induction h generalizing c₁ with
  | zero _ =>
    exact ⟨c₁, .zero c₁, hc⟩
  | succ hstep hrest ih =>
    have hcomm := M.orientedStep_toCfg c₁
    rw [hc, hstep] at hcomm
    cases hopt : M.orientedStep c₁ with
    | none => rw [hopt] at hcomm; cases hcomm
    | some mid =>
      rw [hopt] at hcomm
      simp only [Option.map_some, Option.some.injEq] at hcomm
      obtain ⟨c₂', hsteps, heq⟩ := ih hcomm
      exact ⟨c₂', .succ hopt hsteps, heq⟩

/-- Acceptance in `t` steps is equivalent between standard and oriented configurations. -/
theorem acceptsIn_iff_oriented (M : RothTM Q Γ) (t : ℕ) (w : List Γ) :
    M.AcceptsIn t w ↔
      ∃ c : OrientedCfg Q Γ,
        M.OrientedStepsIn t (OrientedCfg.init M w) c ∧ c.state = M.halt := by
  constructor
  · rintro ⟨cfg, hsteps, hq⟩
    obtain ⟨c, hosteps, hto⟩ := exists_orientedStepsIn_of_stepsIn
      (c₁ := OrientedCfg.init M w) hsteps
    refine ⟨c, hosteps, ?_⟩
    have hst : c.toCfg.state = cfg.state := congrArg Cfg.state hto
    have hst' : c.state = c.toCfg.state := by
      rcases c with ⟨q, d, back, front⟩
      cases d <;> rfl
    exact hst'.trans (hst.trans hq)
  · rintro ⟨c, hosteps, hq⟩
    refine ⟨c.toCfg, orientedStepsIn_toCfg hosteps, ?_⟩
    rcases c with ⟨q, d, back, front⟩
    cases d <;> exact hq

/-! ## Faithful Simulation of Mathlib's `Turing.TM0.Machine` -/

/-- State space of the `RothTM` simulating a Mathlib `Turing.TM0.Machine Γ Λ`:
`main q` executes the `TM0` state `q`, `stepBack q'` steps back left after simulating a
`TM0.Stmt.write` via a write-and-move-right, and `halt` is the accepting termination state. -/
inductive TM0State (Λ : Type u) : Type u
  /-- Normal simulation state corresponding to `TM0` label `q`. -/
  | main (q : Λ)
  /-- Auxiliary state that steps left to complete a `TM0.Stmt.write` in place. -/
  | stepBack (q : Λ)
  /-- Accepting halting state `q_h`. -/
  | halt
  deriving DecidableEq, Repr

/-- Equivalence between `TM0State Λ` and `Option (Λ ⊕ Λ)`. -/
def TM0State.equivOptionSum {Λ : Type u} : TM0State Λ ≃ Option (Λ ⊕ Λ) where
  toFun
    | .main q => some (.inl q)
    | .stepBack q => some (.inr q)
    | .halt => none
  invFun
    | some (.inl q) => .main q
    | some (.inr q) => .stepBack q
    | none => .halt
  left_inv s := by cases s <;> rfl
  right_inv o := by rcases o with _ | (q | q) <;> rfl

instance instFintypeTM0State {Λ : Type u} [Fintype Λ] : Fintype (TM0State Λ) :=
  Fintype.ofEquiv _ TM0State.equivOptionSum.symm

/-- Decode an optional Roth tape symbol (`none` = blank `⊥`) to a `TM0` symbol (`default`). -/
@[expose] def decodeSym {Γ : Type*} [Inhabited Γ] : Option Γ → Γ
  | none => default
  | some a => a

/-- Decode a `RothTM` configuration's tape into a Mathlib `Turing.Tape Γ`. -/
@[expose] def decodeTape {Q' Γ : Type*} [Inhabited Γ] (c : Cfg Q' Γ) : Turing.Tape Γ where
  head := decodeSym c.head
  left := Turing.ListBlank.mk c.left
  right := Turing.ListBlank.mk c.right

/-- Construct the `RothTM` simulating any Mathlib `Turing.TM0.Machine Γ Λ`.
Each `TM0` move takes 1 step, each `TM0` write takes 2 steps (write + move right, then
rewrite without changing the decoded cell + move left), and halting takes 1 step into `halt`. -/
@[expose] def ofTM0 {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) : RothTM (TM0State Λ) Γ where
  init := .main default
  halt := .halt
  delta
    | .halt, _ => none
    | .stepBack q', x => some (.main q', decodeSym x, .left)
    | .main q, x =>
        match M q (decodeSym x) with
        | none => some (.halt, decodeSym x, .right)
        | some (q', .move d) => some (.main q', decodeSym x, d)
        | some (q', .write b) => some (.stepBack q', b, .right)
  delta_halt _ := rfl

private theorem listBlank_mk_head {Γ : Type*} [Inhabited Γ] (l : List Γ) :
    (Turing.ListBlank.mk l).head = decodeSym l.head? := by
  cases l <;> rfl

private theorem listBlank_mk_tail {Γ : Type*} [Inhabited Γ] (l : List Γ) :
    (Turing.ListBlank.mk l).tail = Turing.ListBlank.mk l.tail := by
  cases l <;> rfl

private theorem listBlank_mk_cons_decodeSym_head?_tail {Γ : Type*} [Inhabited Γ] (l : List Γ) :
    Turing.ListBlank.mk (decodeSym l.head? :: l.tail) = Turing.ListBlank.mk l := by
  cases l with
  | nil =>
    change (Turing.ListBlank.mk []).cons (default : Γ) = Turing.ListBlank.mk []
    rw [Turing.ListBlank.cons_mk]
    exact Quotient.sound' (Or.inr ⟨1, rfl⟩)
  | cons a as => rfl

private theorem decodeTape_init {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    decodeTape ((ofTM0 M).initCfg w) = Turing.Tape.mk₁ w := by
  cases w <;> rfl

private theorem ofTM0_sim_reaches {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) {t₁ t₂ : Turing.TM0.Cfg Γ Λ}
    (hreach : StateTransition.Reaches (Turing.TM0.step M) t₁ t₂)
    (hstop : Turing.TM0.step M t₂ = none) :
    ∀ c : Cfg (TM0State Λ) Γ, c.state = .main t₁.q → decodeTape c = t₁.Tape →
      ∃ n c', (ofTM0 M).StepsIn n c c' ∧ c'.state = .halt := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro c hq htap
    have hnone : M t₂.q (decodeSym c.head) = none := by
      have hhd : decodeSym c.head = t₂.Tape.head := congrArg Turing.Tape.head htap
      rw [hhd]
      simp only [Turing.TM0.step, Option.map_eq_none_iff] at hstop
      exact hstop
    have hstep : (ofTM0 M).step c =
        some ⟨.halt, decodeSym c.head :: c.left, c.right.head?, c.right.tail⟩ := by
      simp [step, ofTM0, hq, hnone]
    exact ⟨1, _, .succ hstep (.zero _), rfl⟩
  | @head a b hstepTM _ ih =>
    intro c hq htap
    have hhd : decodeSym c.head = a.Tape.head := congrArg Turing.Tape.head htap
    simp only [Turing.TM0.step, Option.mem_def, Option.map_eq_some_iff] at hstepTM
    rcases hstepTM with ⟨⟨q', stmt⟩, hM, rfl⟩
    rw [← hhd] at hM
    cases stmt with
    | move d =>
      cases d with
      | left =>
        have hs : (ofTM0 M).step c =
            some ⟨.main q', c.left.tail, c.left.head?, decodeSym c.head :: c.right⟩ := by
          simp [step, ofTM0, hq, hM]
        have htap' : decodeTape (⟨TM0State.main q', c.left.tail, c.left.head?,
            decodeSym c.head :: c.right⟩ : Cfg (TM0State Λ) Γ) =
            Turing.Tape.move .left a.Tape := by
          rw [← htap]
          rcases c with ⟨st, L, hd, R⟩
          cases L <;> rfl
        obtain ⟨n, c', hsteps, hhalt⟩ := ih _ rfl htap'
        exact ⟨n + 1, c', .succ hs hsteps, hhalt⟩
      | right =>
        have hs : (ofTM0 M).step c =
            some ⟨.main q', decodeSym c.head :: c.left, c.right.head?, c.right.tail⟩ := by
          simp [step, ofTM0, hq, hM]
        have htap' : decodeTape (⟨TM0State.main q', decodeSym c.head :: c.left,
            c.right.head?, c.right.tail⟩ : Cfg (TM0State Λ) Γ) =
            Turing.Tape.move .right a.Tape := by
          rw [← htap]
          rcases c with ⟨st, L, hd, R⟩
          cases R <;> rfl
        obtain ⟨n, c', hsteps, hhalt⟩ := ih _ rfl htap'
        exact ⟨n + 1, c', .succ hs hsteps, hhalt⟩
    | write sym =>
      have hs₁ : (ofTM0 M).step c =
          some ⟨.stepBack q', sym :: c.left, c.right.head?, c.right.tail⟩ := by
        simp [step, ofTM0, hq, hM]
      have hs₂ : (ofTM0 M).step ⟨.stepBack q', sym :: c.left, c.right.head?, c.right.tail⟩ =
          some ⟨.main q', c.left, some sym, decodeSym c.right.head? :: c.right.tail⟩ := by
        simp [step, ofTM0]
      have htap' : decodeTape (⟨TM0State.main q', c.left, some sym,
          decodeSym c.right.head? :: c.right.tail⟩ : Cfg (TM0State Λ) Γ) =
          Turing.Tape.write sym a.Tape := by
        rw [← htap]
        simp only [decodeTape, Turing.Tape.write, decodeSym]
        congr 1
        exact listBlank_mk_cons_decodeSym_head?_tail c.right
      obtain ⟨n, c', hsteps, hhalt⟩ := ih _ rfl htap'
      exact ⟨n + 2, c', .succ hs₁ (.succ hs₂ hsteps), hhalt⟩

private theorem tm0_reaches_of_ofTM0_stepsIn {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) :
    ∀ n : ℕ, ∀ c c' : Cfg (TM0State Λ) Γ,
      (ofTM0 M).StepsIn n c c' → c'.state = .halt →
      ∀ q : Λ, c.state = .main q →
        ∃ t₂ : Turing.TM0.Cfg Γ Λ,
          StateTransition.Reaches (Turing.TM0.step M) ⟨q, decodeTape c⟩ t₂ ∧
          Turing.TM0.step M t₂ = none := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c c' hsteps hhalt q hq
    cases hsteps with
    | zero _ => rw [hq] at hhalt; cases hhalt
    | succ hstep hrest =>
      rename_i m mid
      simp only [step, ofTM0, hq] at hstep
      cases hM : M q (decodeSym c.head) with
      | none =>
        refine ⟨⟨q, decodeTape c⟩, .refl, ?_⟩
        simp [Turing.TM0.step, decodeTape, hM]
      | some r =>
        rcases r with ⟨q', stmt⟩
        rw [hM] at hstep
        cases stmt with
        | move d =>
          cases d with
          | left =>
            simp only [Option.some.injEq] at hstep
            subst hstep
            have htmStep : Turing.TM0.step M ⟨q, decodeTape c⟩ =
                some ⟨q', decodeTape (⟨TM0State.main q', c.left.tail, c.left.head?,
                  decodeSym c.head :: c.right⟩ : Cfg (TM0State Λ) Γ)⟩ := by
              simp only [Turing.TM0.step, decodeTape, hM, Option.map_some, Turing.Tape.move]
              cases hL : c.left <;> rfl
            obtain ⟨t₂, hreach, hstop⟩ := ih m (Nat.lt_succ_self m) _ c' hrest hhalt q' rfl
            exact ⟨t₂, .head htmStep hreach, hstop⟩
          | right =>
            simp only [Option.some.injEq] at hstep
            subst hstep
            have htmStep : Turing.TM0.step M ⟨q, decodeTape c⟩ =
                some ⟨q', decodeTape (⟨TM0State.main q', decodeSym c.head :: c.left,
                  c.right.head?, c.right.tail⟩ : Cfg (TM0State Λ) Γ)⟩ := by
              simp only [Turing.TM0.step, decodeTape, hM, Option.map_some, Turing.Tape.move]
              cases hR : c.right <;> rfl
            obtain ⟨t₂, hreach, hstop⟩ := ih m (Nat.lt_succ_self m) _ c' hrest hhalt q' rfl
            exact ⟨t₂, .head htmStep hreach, hstop⟩
        | write sym =>
          simp only [Option.some.injEq] at hstep
          subst hstep
          cases hrest with
          | zero _ => cases hhalt
          | succ hstep₂ hrest₂ =>
            rename_i m' mid₂
            simp only [step, ofTM0, List.tail_cons, List.head?_cons, Option.some.injEq] at hstep₂
            subst hstep₂
            have htmStep : Turing.TM0.step M ⟨q, decodeTape c⟩ =
                some ⟨q', decodeTape (⟨TM0State.main q', c.left, some sym,
                  decodeSym c.right.head? :: c.right.tail⟩ : Cfg (TM0State Λ) Γ)⟩ := by
              simp only [Turing.TM0.step, decodeTape, hM, Option.map_some, Turing.Tape.write]
              congr 3
              exact (listBlank_mk_cons_decodeSym_head?_tail c.right).symm
            obtain ⟨t₂, hreach, hstop⟩ := ih m' (by omega) _ c' hrest₂ hhalt q' rfl
            exact ⟨t₂, .head htmStep hreach, hstop⟩

/-- A Mathlib Post–Turing machine `M` halts on input `w` if and only if the simulating
`RothTM.ofTM0 M` accepts `w`. -/
theorem tm0_eval_dom_iff_accepts {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    (Turing.TM0.eval M w).Dom ↔ (ofTM0 M).Accepts w := by
  rw [Turing.TM0.eval, Part.map_Dom, Part.dom_iff_mem]
  constructor
  · rintro ⟨t₂, ht₂⟩
    obtain ⟨hreach, hstop⟩ := StateTransition.mem_eval.mp ht₂
    obtain ⟨n, c', hsteps, hhalt⟩ :=
      ofTM0_sim_reaches M hreach hstop ((ofTM0 M).initCfg w) rfl (decodeTape_init M w)
    exact ⟨n, c', hsteps, hhalt⟩
  · rintro ⟨n, c', hsteps, hhalt⟩
    obtain ⟨t₂, hreach, hstop⟩ :=
      tm0_reaches_of_ofTM0_stepsIn M n ((ofTM0 M).initCfg w) c' hsteps hhalt default rfl
    rw [decodeTape_init M w] at hreach
    exact ⟨t₂, StateTransition.mem_eval.mpr ⟨hreach, hstop⟩⟩

end RothTM

end Papers.arxiv_2208_14755
