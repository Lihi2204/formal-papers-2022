module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Mathlib.Computability.Halting
public import Mathlib.Data.Fin.VecNotation
public import CslibFrontier.Computability.Machines.Turing.SingleTape.TM0Restrict

import CslibFrontier.Computability.Machines.Turing.TM2.PartrecToTM2
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Three-counter machines simulating `Turing.TM0` and r.e. predicates

This module defines finite-state three-counter machines (`CM3`) and compiles any finite-state
Post–Turing machine (`Turing.TM0.Machine`)—and hence any recursively enumerable predicate on `ℕ`
as well as the universal machine `Turing.TM0.Universal.M₀'`—into an equivalent `CM3`:

* `CM3Instr`, `CM3`, `CM3.step`, `CM3.exec`, `CM3.HaltsFrom`, `CM3.Halts`.
* `exists_cm3_of_tm0`: every finite-state `TM0` machine on binary-encoded input tape
  `a_init :: n.bits.reverse.map sym` is simulated by a `CM3 (Fin nQ)`.
* `exists_cm3_of_rePred_nat`: every `REPred (p : ℕ → Prop)` is the halting set of a `CM3 (Fin nQ)`.
* `exists_cm3_universal`: the universal halting set `((ofNat Code n).eval 0).Dom` is the halting
  set of a fixed `CM3 (Fin nQ)`.
-/

public section

namespace Papers.arxiv_2210_15642

section CounterMachineDefs

/-- Instruction set of a deterministic 3-counter machine over control state type `Q`. -/
inductive CM3Instr (Q : Type*) where
  /-- Increment counter `r` and move to state `next`. -/
  | inc (r : Fin 3) (next : Q) : CM3Instr Q
  /-- Test counter `r`: if positive, decrement and move to `ifPos`; if zero, move to `ifZero`. -/
  | dec (r : Fin 3) (ifPos ifZero : Q) : CM3Instr Q
  /-- Halt. -/
  | halt : CM3Instr Q

/-- A deterministic 3-counter machine with control states `Q`. -/
@[ext]
structure CM3 (Q : Type*) where
  /-- Initial control state. -/
  init : Q
  /-- Program assigning an instruction to each control state. -/
  prog : Q → CM3Instr Q

/-- Single deterministic step of a 3-counter machine. -/
def CM3.step {Q : Type*} (M : CM3 Q) : Q × (Fin 3 → ℕ) → Option (Q × (Fin 3 → ℕ))
  | (q, c) =>
    match M.prog q with
    | .inc r q' => some (q', Function.update c r (c r + 1))
    | .dec r qp qz =>
      if c r = 0 then some (qz, c) else some (qp, Function.update c r (c r - 1))
    | .halt => none

theorem CM3.step_halt {Q : Type*} (M : CM3 Q) {q : Q} {c : Fin 3 → ℕ}
    (h : M.prog q = .halt) : M.step (q, c) = none := by
  simp [CM3.step, h]

theorem CM3.step_inc {Q : Type*} (M : CM3 Q) {q q' : Q} {r : Fin 3} {c : Fin 3 → ℕ}
    (h : M.prog q = .inc r q') : M.step (q, c) = some (q', Function.update c r (c r + 1)) := by
  simp [CM3.step, h]

theorem CM3.step_dec_zero {Q : Type*} (M : CM3 Q) {q qp qz : Q} {r : Fin 3} {c : Fin 3 → ℕ}
    (h : M.prog q = .dec r qp qz) (hz : c r = 0) : M.step (q, c) = some (qz, c) := by
  simp [CM3.step, h, hz]

theorem CM3.step_dec_pos {Q : Type*} (M : CM3 Q) {q qp qz : Q} {r : Fin 3} {c : Fin 3 → ℕ}
    (h : M.prog q = .dec r qp qz) (hne : c r ≠ 0) :
    M.step (q, c) = some (qp, Function.update c r (c r - 1)) := by
  simp [CM3.step, h, hne]

/-- Multi-step (`t` steps) deterministic execution of a 3-counter machine. -/
def CM3.exec {Q : Type*} (M : CM3 Q) : ℕ → Q × (Fin 3 → ℕ) → Option (Q × (Fin 3 → ℕ))
  | 0, cfg => some cfg
  | t + 1, cfg => (M.step cfg).bind (M.exec t)

@[simp]
theorem CM3.exec_zero {Q : Type*} (M : CM3 Q) (cfg : Q × (Fin 3 → ℕ)) :
    M.exec 0 cfg = some cfg := by rfl

@[simp]
theorem CM3.exec_succ {Q : Type*} (M : CM3 Q) (t : ℕ) (cfg : Q × (Fin 3 → ℕ)) :
    M.exec (t + 1) cfg = (M.step cfg).bind (M.exec t) := by rfl

theorem CM3.exec_add {Q : Type*} (M : CM3 Q) (t₁ t₂ : ℕ) (cfg : Q × (Fin 3 → ℕ)) :
    M.exec (t₁ + t₂) cfg = (M.exec t₁ cfg).bind (M.exec t₂) := by
  induction t₁ generalizing cfg with
  | zero => simp
  | succ t₁ ih =>
    rw [Nat.succ_add, CM3.exec_succ, CM3.exec_succ, Option.bind_assoc]
    cases h : M.step cfg with
    | none => rfl
    | some cfg' => exact ih cfg'

theorem CM3.exec_none_of_halt {Q : Type*} (M : CM3 Q) {q : Q} {c : Fin 3 → ℕ}
    (hhalt : M.prog q = .halt) {t : ℕ} (ht : 0 < t) :
    M.exec t (q, c) = none := by
  cases t with
  | zero => omega
  | succ t => simp [CM3.exec_succ, CM3.step, hhalt]

/-- Halting from an arbitrary configuration `(q, c)`. -/
def CM3.HaltsFrom {Q : Type*} (M : CM3 Q) (cfg : Q × (Fin 3 → ℕ)) : Prop :=
  ∃ t qf cf, M.exec t cfg = some (qf, cf) ∧ M.prog qf = .halt

/-- Halting on input `n : ℕ`, starting in `(M.init, ![n, 0, 0])`. -/
def CM3.Halts {Q : Type*} (M : CM3 Q) (n : ℕ) : Prop :=
  M.HaltsFrom (M.init, ![n, 0, 0])

theorem CM3.haltsFrom_iff {Q : Type*} (M : CM3 Q) (cfg : Q × (Fin 3 → ℕ)) :
    M.HaltsFrom cfg ↔ ∃ t qf cf, M.exec t cfg = some (qf, cf) ∧ M.prog qf = .halt :=
  Iff.rfl

theorem CM3.halts_iff {Q : Type*} (M : CM3 Q) (n : ℕ) :
    M.Halts n ↔ M.HaltsFrom (M.init, ![n, 0, 0]) :=
  Iff.rfl

/-- Deterministic execution invariance of `CM3.HaltsFrom`. -/
theorem CM3.haltsFrom_iff_of_exec {Q : Type*} (M : CM3 Q) {t₁ : ℕ}
    {cfg cfg' : Q × (Fin 3 → ℕ)} (h : M.exec t₁ cfg = some cfg') :
    M.HaltsFrom cfg ↔ M.HaltsFrom cfg' := by
  constructor
  · rintro ⟨t, qf, cf, ht, hhalt⟩
    by_cases hle : t₁ ≤ t
    · have hsub : M.exec (t₁ + (t - t₁)) cfg = some (qf, cf) := by rwa [Nat.add_sub_of_le hle]
      rw [CM3.exec_add, h, Option.bind_some] at hsub
      exact ⟨t - t₁, qf, cf, hsub, hhalt⟩
    · exfalso
      have hlt : 0 < t₁ - t := by omega
      have hsub : M.exec (t + (t₁ - t)) cfg = some cfg' := by
        rwa [Nat.add_sub_of_le (by omega)]
      rw [CM3.exec_add, ht, Option.bind_some, CM3.exec_none_of_halt M hhalt hlt] at hsub
      simp at hsub
  · rintro ⟨t₂, qf, cf, ht₂, hhalt⟩
    refine ⟨t₁ + t₂, qf, cf, ?_, hhalt⟩
    rw [CM3.exec_add, h, Option.bind_some, ht₂]

/-- Reindex a 3-counter machine along a state bijection. -/
def CM3.reindex {Q Q' : Type*} (M : CM3 Q) (e : Q ≃ Q') : CM3 Q' where
  init := e M.init
  prog := fun q' =>
    match M.prog (e.symm q') with
    | .inc r next => .inc r (e next)
    | .dec r qp qz => .dec r (e qp) (e qz)
    | .halt => .halt

theorem CM3.halts_reindex {Q Q' : Type*} (M : CM3 Q) (e : Q ≃ Q') (n : ℕ) :
    (M.reindex e).Halts n ↔ M.Halts n := by
  have hstep : ∀ (q : Q) (c : Fin 3 → ℕ),
      (M.reindex e).step (e q, c) = (M.step (q, c)).map (fun p => (e p.1, p.2)) := by
    intro q c
    simp only [CM3.step, CM3.reindex, Equiv.symm_apply_apply]
    cases M.prog q with
    | inc r next => rfl
    | dec r qp qz => dsimp only; split_ifs <;> rfl
    | halt => rfl
  have hexec : ∀ (t : ℕ) (q : Q) (c : Fin 3 → ℕ),
      (M.reindex e).exec t (e q, c) = (M.exec t (q, c)).map (fun p => (e p.1, p.2)) := by
    intro t
    induction t with
    | zero => intro q c; rfl
    | succ t ih =>
      intro q c
      rw [CM3.exec_succ, CM3.exec_succ, hstep]
      cases M.step (q, c) with
      | none => rfl
      | some p => exact ih p.1 p.2
  have hprog_halt : ∀ q : Q, (M.reindex e).prog (e q) = .halt ↔ M.prog q = .halt := by
    intro q
    simp only [CM3.reindex, Equiv.symm_apply_apply]
    cases M.prog q <;> simp
  have hinit : (M.reindex e).init = e M.init := rfl
  simp only [CM3.halts_iff, CM3.haltsFrom_iff, hinit]
  constructor
  · rintro ⟨t, qf', cf, h, hh⟩
    rw [hexec] at h
    cases h0 : M.exec t (M.init, ![n, 0, 0]) with
    | none => simp [h0] at h
    | some p =>
      simp only [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨t, p.1, p.2, h0, (hprog_halt p.1).mp hh⟩
  · rintro ⟨t, qf, cf, h, hh⟩
    refine ⟨t, e qf, cf, ?_, (hprog_halt qf).mpr hh⟩
    rw [hexec, h]; rfl

end CounterMachineDefs

section TM0ToCM3

open Relation Turing StateTransition

/-- Finite control states for the `CM3` simulator of a `TM0.Machine Γ Λ` with tape base `B`. -/
private inductive SimState (Λ Γ : Type*) (B : ℕ) where
  | initCheck
  | initDiv (odd : Bool)
  | initInc2
  | initCopy (b : Bool)
  | initCopyInc (b : Bool)
  | initMulLoop (b : Bool)
  | initMulInc (b : Bool) (j : Fin B)
  | initAdd (rem : Fin B)
  | initBack
  | initBackInc
  | tm (q : Λ) (a : Γ)
  | pushLoop (dir : Bool) (q' : Λ) (a : Γ)
  | pushInc (dir : Bool) (q' : Λ) (a : Γ) (j : Fin B)
  | pushAdd (dir : Bool) (q' : Λ) (rem : Fin B)
  | pushCopy (dir : Bool) (q' : Λ)
  | pushCopyInc (dir : Bool) (q' : Λ)
  | popStep (dir : Bool) (q' : Λ) (j : Fin B)
  | popInc (dir : Bool) (q' : Λ)
  | popCopy (dir : Bool) (q' : Λ) (rem : Fin B)
  | popCopyInc (dir : Bool) (q' : Λ) (rem : Fin B)

private theorem finite_simState {Λ Γ : Type*} [Finite Λ] [Finite Γ] (B : ℕ) :
    Finite (SimState Λ Γ B) := by
  have := Fintype.ofFinite Λ
  have := Fintype.ofFinite Γ
  let T := Fin 20 × Option Bool × Option Λ × Option Γ × Option (Fin B)
  have : Finite T := inferInstance
  let f : SimState Λ Γ B → T := fun s => match s with
    | .initCheck => (0, none, none, none, none)
    | .initDiv b => (1, some b, none, none, none)
    | .initInc2 => (2, none, none, none, none)
    | .initCopy b => (3, some b, none, none, none)
    | .initCopyInc b => (4, some b, none, none, none)
    | .initMulLoop b => (5, some b, none, none, none)
    | .initMulInc b j => (6, some b, none, none, some j)
    | .initAdd r => (7, none, none, none, some r)
    | .initBack => (8, none, none, none, none)
    | .initBackInc => (9, none, none, none, none)
    | .tm q a => (10, none, some q, some a, none)
    | .pushLoop d q a => (11, some d, some q, some a, none)
    | .pushInc d q a j => (12, some d, some q, some a, some j)
    | .pushAdd d q r => (13, some d, some q, none, some r)
    | .pushCopy d q => (14, some d, some q, none, none)
    | .pushCopyInc d q => (15, some d, some q, none, none)
    | .popStep d q j => (16, some d, some q, none, some j)
    | .popInc d q => (17, some d, some q, none, none)
    | .popCopy d q r => (18, some d, some q, none, some r)
    | .popCopyInc d q r => (19, some d, some q, none, some r)
  let g : T → Option (SimState Λ Γ B) := fun t => match t with
    | (0, none, none, none, none) => some .initCheck
    | (1, some b, none, none, none) => some (.initDiv b)
    | (2, none, none, none, none) => some .initInc2
    | (3, some b, none, none, none) => some (.initCopy b)
    | (4, some b, none, none, none) => some (.initCopyInc b)
    | (5, some b, none, none, none) => some (.initMulLoop b)
    | (6, some b, none, none, some j) => some (.initMulInc b j)
    | (7, none, none, none, some r) => some (.initAdd r)
    | (8, none, none, none, none) => some .initBack
    | (9, none, none, none, none) => some .initBackInc
    | (10, none, some q, some a, none) => some (.tm q a)
    | (11, some d, some q, some a, none) => some (.pushLoop d q a)
    | (12, some d, some q, some a, some j) => some (.pushInc d q a j)
    | (13, some d, some q, none, some r) => some (.pushAdd d q r)
    | (14, some d, some q, none, none) => some (.pushCopy d q)
    | (15, some d, some q, none, none) => some (.pushCopyInc d q)
    | (16, some d, some q, none, some j) => some (.popStep d q j)
    | (17, some d, some q, none, none) => some (.popInc d q)
    | (18, some d, some q, none, some r) => some (.popCopy d q r)
    | (19, some d, some q, none, some r) => some (.popCopyInc d q r)
    | _ => none
  have hgf : ∀ s, g (f s) = some s := by intro s; cases s <;> rfl
  exact Finite.of_injective f fun x y h => Option.some.inj (by rw [← hgf x, ← hgf y, h])

private theorem upd0 (a b c x : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 0 x = ![x, b, c] := by
  funext i; fin_cases i <;> rfl

private theorem upd1 (a b c x : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 1 x = ![a, x, c] := by
  funext i; fin_cases i <;> rfl

private theorem upd2 (a b c x : ℕ) :
    Function.update (![a, b, c] : Fin 3 → ℕ) 2 x = ![a, b, x] := by
  funext i; fin_cases i <;> rfl

/-- Base-`B` encoding of a tape half `List Γ` (nearest symbol in lowest digit). -/
private def encTape {Γ : Type*} (B : ℕ) (code : Γ → Fin B) : List Γ → ℕ
  | [] => 0
  | x :: xs => B * encTape B code xs + (code x).val

private theorem encTape_head_mod {Γ : Type*} [Inhabited Γ] {B : ℕ} (hB : 0 < B)
    (code : Γ ≃ Fin B) (hdef : code default = ⟨0, hB⟩) (L : List Γ) :
    encTape B code L % B = (code L.headI).val := by
  cases L with
  | nil => simp [encTape, hdef]
  | cons x xs =>
    simp only [encTape, List.headI_cons, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (code x).isLt

private theorem encTape_tail_div {Γ : Type*} {B : ℕ} (hB : 0 < B) (code : Γ ≃ Fin B) (L : List Γ) :
    encTape B code L / B = encTape B code L.tail := by
  cases L with
  | nil => simp [encTape]
  | cons x xs =>
    simp only [encTape, List.tail_cons]
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt (code x).isLt, Nat.add_zero]

/-- Deterministic `k`-step execution of `TM0.step`. -/
private def tm0Exec {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    ℕ → TM0.Cfg Γ Λ → Option (TM0.Cfg Γ Λ)
  | 0, c => some c
  | k + 1, c => (TM0.step M c).bind (tm0Exec M k)

private theorem tm0_reaches_iff_exec {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (c₁ c₂ : TM0.Cfg Γ Λ) :
    StateTransition.Reaches (TM0.step M) c₁ c₂ ↔ ∃ k, tm0Exec M k c₁ = some c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      have hadd : ∀ (n : ℕ) (x : TM0.Cfg Γ Λ),
          tm0Exec M (n + 1) x = (tm0Exec M n x).bind (TM0.step M) := by
        intro n
        induction n with
        | zero => intro x; simp [tm0Exec]
        | succ n ihn =>
          intro x
          simp only [tm0Exec]
          cases TM0.step M x with
          | none => rfl
          | some y => exact ihn y
      rw [hadd, hk]; exact hstep
  · rintro ⟨k, hk⟩
    induction k generalizing c₁ with
    | zero =>
      simp only [tm0Exec, Option.some.injEq] at hk
      subst hk; exact Relation.ReflTransGen.refl
    | succ k ih =>
      simp only [tm0Exec] at hk
      cases hst : TM0.step M c₁ with
      | none => simp [hst] at hk
      | some mid =>
        rw [hst, Option.bind_some] at hk
        exact Relation.ReflTransGen.head hst (ih mid hk)

/-- Any finite-state `TM0` machine running on binary-encoded tape `a_init :: n.bits.reverse.map sym`
is faithfully simulated by a finite-state 3-counter machine `CM3 (Fin nQ)`. -/
theorem exists_cm3_of_tm0 {Γ Λ : Type*} [Finite Γ] [Inhabited Γ] [Finite Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (a_init : Γ) (sym : Bool → Γ) :
    ∃ (nQ : ℕ) (C : CM3 (Fin nQ)), ∀ n : ℕ,
      C.Halts n ↔ TM0.Halts M (a_init :: n.bits.reverse.map sym) := by
  classical
  have := Fintype.ofFinite Γ
  have := Fintype.ofFinite Λ
  let B := Fintype.card Γ
  have hB : 0 < B := Fintype.card_pos
  let e0 : Γ ≃ Fin B := Fintype.equivFin Γ
  let zeroFin : Fin B := ⟨0, hB⟩
  let code : Γ ≃ Fin B := e0.trans (Equiv.swap (e0 default) zeroFin)
  have hcode_def : code default = zeroFin := by simp [code]
  let incFin : Fin B → Option (Fin B) := fun j =>
    if h : j.val + 1 < B then some ⟨j.val + 1, h⟩ else none
  let decFin : Fin B → Option (Fin B) := fun j =>
    if h : 0 < j.val then some ⟨j.val - 1, by omega⟩ else none
  let C : CM3 (SimState Λ Γ B) :=
    { init := .initCheck
      prog := fun s => match s with
        | .initCheck => .dec 0 (.initDiv true) (.tm default a_init)
        | .initDiv odd =>
          .dec 0 (if odd then .initInc2 else .initDiv true) (.initCopy odd)
        | .initInc2 => .inc 2 (.initDiv false)
        | .initCopy b => .dec 2 (.initCopyInc b) (.initMulLoop b)
        | .initCopyInc b => .inc 0 (.initCopy b)
        | .initMulLoop b => .dec 1 (.initMulInc b zeroFin) (.initAdd (code (sym b)))
        | .initMulInc b j =>
          match incFin j with
          | some j' => .inc 2 (.initMulInc b j')
          | none => .inc 2 (.initMulLoop b)
        | .initAdd rem =>
          match decFin rem with
          | some rem' => .inc 2 (.initAdd rem')
          | none => .dec 2 .initBackInc .initCheck
        | .initBack => .dec 2 .initBackInc .initCheck
        | .initBackInc => .inc 1 .initBack
        | .tm q a =>
          match M q a with
          | none => .halt
          | some (q', .write b) => .dec 2 (.tm q' b) (.tm q' b)
          | some (q', .move .right) => .dec 2 (.pushLoop true q' a) (.pushLoop true q' a)
          | some (q', .move .left) => .dec 2 (.pushLoop false q' a) (.pushLoop false q' a)
        | .pushLoop dir q' a =>
          .dec (if dir then 0 else 1) (.pushInc dir q' a zeroFin) (.pushAdd dir q' (code a))
        | .pushInc dir q' a j =>
          match incFin j with
          | some j' => .inc 2 (.pushInc dir q' a j')
          | none => .inc 2 (.pushLoop dir q' a)
        | .pushAdd dir q' rem =>
          match decFin rem with
          | some rem' => .inc 2 (.pushAdd dir q' rem')
          | none => .dec 2 (.pushCopyInc dir q') (.popStep dir q' zeroFin)
        | .pushCopy dir q' => .dec 2 (.pushCopyInc dir q') (.popStep dir q' zeroFin)
        | .pushCopyInc dir q' => .inc (if dir then 0 else 1) (.pushCopy dir q')
        | .popStep dir q' j =>
          match incFin j with
          | some j' => .dec (if dir then 1 else 0) (.popStep dir q' j') (.popCopy dir q' j)
          | none => .dec (if dir then 1 else 0) (.popInc dir q') (.popCopy dir q' j)
        | .popInc dir q' => .inc 2 (.popStep dir q' zeroFin)
        | .popCopy dir q' rem =>
          .dec 2 (.popCopyInc dir q' rem) (.tm q' (code.symm rem))
        | .popCopyInc dir q' rem => .inc (if dir then 1 else 0) (.popCopy dir q' rem) }
  -- Helper lemmas for each deterministic macro phase.
  have hCopy0 : ∀ (b : Bool) (x y z : ℕ),
      ∃ t, C.exec t (.initCopy b, ![x, y, z]) = some (.initMulLoop b, ![x + z, y, 0]) := by
    intro b x y z
    induction z generalizing x with
    | zero =>
      refine ⟨1, ?_⟩
      simp [C, CM3.exec_succ, CM3.step]
    | succ z ih =>
      obtain ⟨t, ht⟩ := ih (x + 1)
      refine ⟨t + 2, ?_⟩
      rw [show t + 2 = 2 + t by omega, CM3.exec_add]
      have h2 : C.exec 2 (.initCopy b, ![x, y, z + 1]) = some (.initCopy b, ![x + 1, y, z]) := by
        simp [C, CM3.exec_succ, CM3.step, upd2, upd0]
      rw [h2, Option.bind_some]
      simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
  have hDiv2 : ∀ (x y z : ℕ) (odd : Bool),
      ∃ t, C.exec t (.initDiv odd, ![x, y, z]) =
        some (.initCopy (xor odd x.bodd),
          ![0, y, z + (if odd then (x + 1) / 2 else x / 2)]) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro y z odd
      cases x with
      | zero =>
        refine ⟨1, ?_⟩
        cases odd <;> simp [C, CM3.exec_succ, CM3.step]
      | succ x =>
        cases odd with
        | false =>
          obtain ⟨t, ht⟩ := ih x (Nat.lt_succ_self x) y z true
          refine ⟨t + 1, ?_⟩
          rw [show t + 1 = 1 + t by omega, CM3.exec_add]
          have h1 : C.exec 1 (.initDiv false, ![x + 1, y, z]) =
            some (.initDiv true, ![x, y, z]) := by
            simp [C, CM3.exec_succ, CM3.step, upd0]
          rw [h1, Option.bind_some, ht]
          simp [Nat.bodd_succ]
        | true =>
          obtain ⟨t, ht⟩ := ih x (Nat.lt_succ_self x) y (z + 1) false
          refine ⟨t + 2, ?_⟩
          rw [show t + 2 = 2 + t by omega, CM3.exec_add]
          have h2 : C.exec 2 (.initDiv true, ![x + 1, y, z]) =
              some (.initDiv false, ![x, y, z + 1]) := by
            simp [C, CM3.exec_succ, CM3.step, upd0, upd2]
          rw [h2, Option.bind_some, ht]
          have hbit : xor false x.bodd = xor true (x + 1).bodd := by
            rw [Nat.bodd_succ]; cases x.bodd <;> rfl
          have hdiv : z + 1 + x / 2 = z + (x + 1 + 1) / 2 := by omega
          simp [hbit, hdiv]
  have hInitBack : ∀ (x y z : ℕ),
      ∃ t, C.exec t (.initBack, ![x, y, z]) = some (.initCheck, ![x, y + z, 0]) := by
    intro x y z
    induction z generalizing y with
    | zero => exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
    | succ z ih =>
      obtain ⟨t, ht⟩ := ih (y + 1)
      refine ⟨t + 2, ?_⟩
      rw [show t + 2 = 2 + t by omega, CM3.exec_add]
      have h2 : C.exec 2 (.initBack, ![x, y, z + 1]) = some (.initBack, ![x, y + 1, z]) := by
        simp [C, CM3.exec_succ, CM3.step, upd2, upd1]
      rw [h2, Option.bind_some]
      simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
  have hInitAdd : ∀ (rem : Fin B) (x z : ℕ),
      ∃ t, C.exec t (.initAdd rem, ![x, 0, z]) = some (.initCheck, ![x, z + rem.val, 0]) := by
    intro rem
    suffices ∀ (k : ℕ) (hk : k < B) (x z : ℕ),
        ∃ t, C.exec t (.initAdd ⟨k, hk⟩, ![x, 0, z]) = some (.initCheck, ![x, z + k, 0]) from
      fun x z => this rem.val rem.isLt x z
    intro k
    induction k with
    | zero =>
      intro hk x z
      cases z with
      | zero =>
        exact ⟨1, by simp [C, decFin, CM3.exec_succ, CM3.step]⟩
      | succ z =>
        obtain ⟨t, ht⟩ := hInitBack x 1 z
        refine ⟨t + 2, ?_⟩
        rw [show t + 2 = 2 + t by omega, CM3.exec_add]
        have h2 : C.exec 2 (.initAdd ⟨0, hk⟩, ![x, 0, z + 1]) = some (.initBack, ![x, 1, z]) := by
          simp [C, decFin, CM3.exec_succ, CM3.step, upd2, upd1]
        rw [h2, Option.bind_some]
        simpa [Nat.add_comm 1 z] using ht
    | succ k ih =>
      intro hk x z
      obtain ⟨t, ht⟩ := ih (by omega) x (z + 1)
      refine ⟨t + 1, ?_⟩
      rw [show t + 1 = 1 + t by omega, CM3.exec_add]
      have hdec : decFin ⟨k + 1, hk⟩ = some ⟨k, by omega⟩ := by
        change (if h : 0 < k + 1 then some (⟨k + 1 - 1, by omega⟩ : Fin B) else none) =
          some (⟨k, by omega⟩ : Fin B)
        simp
      have h1 : C.exec 1 (.initAdd ⟨k + 1, hk⟩, ![x, 0, z]) =
          some (.initAdd ⟨k, by omega⟩, ![x, 0, z + 1]) := by
        simp [C, hdec, CM3.exec_succ, CM3.step, upd2]
      rw [h1, Option.bind_some]
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht
  have hInitMulInc : ∀ (b : Bool) (j : Fin B) (x y z : ℕ),
      ∃ t, C.exec t (.initMulInc b j, ![x, y, z]) =
        some (.initMulLoop b, ![x, y, z + (B - j.val)]) := by
    intro b
    suffices ∀ (rem j : ℕ) (hj : j < B), B - j = rem → ∀ (x y z : ℕ),
        ∃ t, C.exec t (.initMulInc b ⟨j, hj⟩, ![x, y, z]) =
          some (.initMulLoop b, ![x, y, z + rem]) from
      fun j x y z => this (B - j.val) j.val j.isLt rfl x y z
    intro rem
    induction rem with
    | zero => intro j hj h; omega
    | succ rem ih =>
      intro j hj hrem x y z
      by_cases hlt : j + 1 < B
      · obtain ⟨t, ht⟩ := ih (j + 1) hlt (by omega) x y (z + 1)
        refine ⟨t + 1, ?_⟩
        rw [show t + 1 = 1 + t by omega, CM3.exec_add]
        have h1 : C.exec 1 (.initMulInc b ⟨j, hj⟩, ![x, y, z]) =
            some (.initMulInc b ⟨j + 1, hlt⟩, ![x, y, z + 1]) := by
          simp [C, incFin, hlt, CM3.exec_succ, CM3.step, upd2]
        rw [h1, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ht
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        exact ⟨1, by simp [C, incFin, hlt, CM3.exec_succ, CM3.step, upd2]⟩
  have hInitMul : ∀ (b : Bool) (x y z : ℕ),
      ∃ t, C.exec t (.initMulLoop b, ![x, y, z]) =
        some (.initCheck, ![x, z + B * y + (code (sym b)).val, 0]) := by
    intro b x y
    induction y with
    | zero =>
      intro z
      obtain ⟨t, ht⟩ := hInitAdd (code (sym b)) x z
      refine ⟨t + 1, ?_⟩
      rw [show t + 1 = 1 + t by omega, CM3.exec_add]
      have h1 : C.exec 1 (.initMulLoop b, ![x, 0, z]) =
          some (.initAdd (code (sym b)), ![x, 0, z]) := by
        simp [C, CM3.exec_succ, CM3.step]
      rw [h1, Option.bind_some]
      simpa using ht
    | succ y ih =>
      intro z
      obtain ⟨t₁, ht₁⟩ := hInitMulInc b zeroFin x y z
      obtain ⟨t₂, ht₂⟩ := ih (z + B)
      refine ⟨1 + t₁ + t₂, ?_⟩
      rw [CM3.exec_add, CM3.exec_add]
      have h1 : C.exec 1 (.initMulLoop b, ![x, y + 1, z]) =
          some (.initMulInc b zeroFin, ![x, y, z]) := by
        simp [C, CM3.exec_succ, CM3.step, upd1]
      rw [h1, Option.bind_some]
      have ht₁' : C.exec t₁ (.initMulInc b zeroFin, ![x, y, z]) =
          some (.initMulLoop b, ![x, y, z + B]) := by simpa [zeroFin] using ht₁
      rw [ht₁', Option.bind_some, ht₂]
      congr 2
      have : z + B + B * y + (code (sym b)).val = z + B * (y + 1) + (code (sym b)).val := by ring
      simp [this]
  -- Init phase: from `(initCheck, ![n, encTape B code R, 0])` to
  -- `(tm default a_init, ![0, encTape B code (n.bits.reverse.map sym ++ R), 0])`.
  have hInitPhase : ∀ (n : ℕ) (R : List Γ),
      ∃ t, C.exec t (.initCheck, ![n, encTape B code R, 0]) =
        some (.tm default a_init, ![0, encTape B code (n.bits.reverse.map sym ++ R), 0]) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro R
      cases n with
      | zero =>
        exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
      | succ n =>
        have h1 : C.exec 1 (.initCheck, ![n + 1, encTape B code R, 0]) =
            some (.initDiv true, ![n, encTape B code R, 0]) := by
          simp [C, CM3.exec_succ, CM3.step, upd0]
        obtain ⟨t₁, ht₁⟩ := hDiv2 n (encTape B code R) 0 true
        have hbodd : xor true n.bodd = (n + 1).bodd := by rw [Nat.bodd_succ]; cases n.bodd <;> rfl
        have hdiv : (n + 1) / 2 = (n + 1).div2 := by rw [Nat.div2_val]
        obtain ⟨t₂, ht₂⟩ := hCopy0 (n + 1).bodd 0 (encTape B code R) (n + 1).div2
        obtain ⟨t₃, ht₃⟩ := hInitMul (n + 1).bodd (n + 1).div2 (encTape B code R) 0
        have hlt : (n + 1).div2 < n + 1 := by rw [Nat.div2_val]; omega
        obtain ⟨t₄, ht₄⟩ := ih (n + 1).div2 hlt (sym (n + 1).bodd :: R)
        refine ⟨1 + t₁ + t₂ + t₃ + t₄, ?_⟩
        rw [CM3.exec_add, CM3.exec_add, CM3.exec_add, CM3.exec_add, h1, Option.bind_some]
        have ht₁' : C.exec t₁ (.initDiv true, ![n, encTape B code R, 0]) =
            some (.initCopy (n + 1).bodd, ![0, encTape B code R, (n + 1).div2]) := by
          simpa [hbodd, hdiv] using ht₁
        rw [ht₁', Option.bind_some]
        have ht₂' : C.exec t₂ (.initCopy (n + 1).bodd, ![0, encTape B code R, (n + 1).div2]) =
            some (.initMulLoop (n + 1).bodd, ![(n + 1).div2, encTape B code R, 0]) := by
          simpa using ht₂
        rw [ht₂', Option.bind_some]
        have ht₃' : C.exec t₃ (.initMulLoop (n + 1).bodd, ![(n + 1).div2, encTape B code R, 0]) =
            some (.initCheck, ![(n + 1).div2, encTape B code (sym (n + 1).bodd :: R), 0]) := by
          simpa [encTape] using ht₃
        rw [ht₃', Option.bind_some, ht₄]
        have hbits : (n + 1).bits = (n + 1).bodd :: (n + 1).div2.bits := by
          conv_lhs => rw [← Nat.bit_bodd_div2 (n + 1)]
          have hne : (n + 1).bodd ≠ false ∨ (n + 1).div2 ≠ 0 := by
            by_cases hb : (n + 1).bodd = false
            · right
              have h2 := Nat.bodd_add_div2 (n + 1)
              rw [hb] at h2
              intro hd; rw [hd] at h2; simp at h2
            · exact Or.inl hb
          rw [Nat.bits_append_bit _ _ (by intro h; rcases hne with h1 | h2 <;> simp_all)]
        simp [hbits, List.append_assoc]
  -- Push & Pop macro lemmas for `dir = true` (move right) and `dir = false` (move left).
  have hPushCopy : ∀ (dir : Bool) (q' : Λ) (x y z : ℕ),
      ∃ t, C.exec t (.pushCopy dir q', ![x, y, z]) =
        some (.popStep dir q' zeroFin, if dir then ![x + z, y, 0] else ![x, y + z, 0]) := by
    intro dir q' x y z
    cases dir with
    | true =>
      induction z generalizing x with
      | zero => exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
      | succ z ih =>
        obtain ⟨t, ht⟩ := ih (x + 1)
        refine ⟨t + 2, ?_⟩
        rw [show t + 2 = 2 + t by omega, CM3.exec_add]
        have h2 : C.exec 2 (.pushCopy true q', ![x, y, z + 1]) =
            some (.pushCopy true q', ![x + 1, y, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd2, upd0]
        rw [h2, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
    | false =>
      induction z generalizing y with
      | zero => exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
      | succ z ih =>
        obtain ⟨t, ht⟩ := ih (y + 1)
        refine ⟨t + 2, ?_⟩
        rw [show t + 2 = 2 + t by omega, CM3.exec_add]
        have h2 : C.exec 2 (.pushCopy false q', ![x, y, z + 1]) =
            some (.pushCopy false q', ![x, y + 1, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd2, upd1]
        rw [h2, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
  have hPushAdd : ∀ (dir : Bool) (q' : Λ) (rem : Fin B) (x y z : ℕ),
      (if dir then x else y) = 0 →
      ∃ t, C.exec t (.pushAdd dir q' rem, ![x, y, z]) =
        some (.popStep dir q' zeroFin, if dir then ![z + rem.val, y, 0] else ![x, z +
          rem.val, 0]) := by
    intro dir q' rem
    suffices ∀ (k : ℕ) (hk : k < B) (x y z : ℕ), (if dir then x else y) = 0 →
        ∃ t, C.exec t (.pushAdd dir q' ⟨k, hk⟩, ![x, y, z]) =
          some (.popStep dir q' zeroFin, if dir then ![z + k, y, 0] else ![x, z + k, 0]) from
      fun x y z h0 => this rem.val rem.isLt x y z h0
    intro k
    induction k with
    | zero =>
      intro hk x y z h0
      cases dir with
      | true =>
        simp only [↓reduceIte] at h0 ⊢; subst h0
        cases z with
        | zero => exact ⟨1, by simp [C, decFin, CM3.exec_succ, CM3.step]⟩
        | succ z =>
          obtain ⟨t, ht⟩ := hPushCopy true q' 1 y z
          refine ⟨t + 2, ?_⟩
          rw [show t + 2 = 2 + t by omega, CM3.exec_add]
          have h2 : C.exec 2 (.pushAdd true q' ⟨0, hk⟩, ![0, y, z + 1]) =
              some (.pushCopy true q', ![1, y, z]) := by
            simp [C, decFin, CM3.exec_succ, CM3.step, upd2, upd0]
          rw [h2, Option.bind_some]
          simpa [Nat.add_comm 1 z] using ht
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢; subst h0
        cases z with
        | zero => exact ⟨1, by simp [C, decFin, CM3.exec_succ, CM3.step]⟩
        | succ z =>
          obtain ⟨t, ht⟩ := hPushCopy false q' x 1 z
          refine ⟨t + 2, ?_⟩
          rw [show t + 2 = 2 + t by omega, CM3.exec_add]
          have h2 : C.exec 2 (.pushAdd false q' ⟨0, hk⟩, ![x, 0, z + 1]) =
              some (.pushCopy false q', ![x, 1, z]) := by
            simp [C, decFin, CM3.exec_succ, CM3.step, upd2, upd1]
          rw [h2, Option.bind_some]
          simpa [Nat.add_comm 1 z] using ht
    | succ k ih =>
      intro hk x y z h0
      obtain ⟨t, ht⟩ := ih (by omega) x y (z + 1) h0
      refine ⟨t + 1, ?_⟩
      rw [show t + 1 = 1 + t by omega, CM3.exec_add]
      have hdec : decFin ⟨k + 1, hk⟩ = some ⟨k, by omega⟩ := by
        change (if h : 0 < k + 1 then some (⟨k + 1 - 1, by omega⟩ : Fin B) else none) =
          some (⟨k, by omega⟩ : Fin B)
        simp
      have h1 : C.exec 1 (.pushAdd dir q' ⟨k + 1, hk⟩, ![x, y, z]) =
          some (.pushAdd dir q' ⟨k, by omega⟩, ![x, y, z + 1]) := by
        simp [C, hdec, CM3.exec_succ, CM3.step, upd2]
      rw [h1, Option.bind_some]
      cases dir <;> simpa [Nat.add_assoc, Nat.add_comm 1 k] using ht
  have hPushInc : ∀ (dir : Bool) (q' : Λ) (a : Γ) (j : Fin B) (x y z : ℕ),
      ∃ t, C.exec t (.pushInc dir q' a j, ![x, y, z]) =
        some (.pushLoop dir q' a, ![x, y, z + (B - j.val)]) := by
    intro dir q' a
    suffices ∀ (rem j : ℕ) (hj : j < B), B - j = rem → ∀ (x y z : ℕ),
        ∃ t, C.exec t (.pushInc dir q' a ⟨j, hj⟩, ![x, y, z]) =
          some (.pushLoop dir q' a, ![x, y, z + rem]) from
      fun j x y z => this (B - j.val) j.val j.isLt rfl x y z
    intro rem
    induction rem with
    | zero => intro j hj h; omega
    | succ rem ih =>
      intro j hj hrem x y z
      by_cases hlt : j + 1 < B
      · obtain ⟨t, ht⟩ := ih (j + 1) hlt (by omega) x y (z + 1)
        refine ⟨t + 1, ?_⟩
        rw [show t + 1 = 1 + t by omega, CM3.exec_add]
        have h1 : C.exec 1 (.pushInc dir q' a ⟨j, hj⟩, ![x, y, z]) =
            some (.pushInc dir q' a ⟨j + 1, hlt⟩, ![x, y, z + 1]) := by
          simp [C, incFin, hlt, CM3.exec_succ, CM3.step, upd2]
        rw [h1, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ht
      · have hrem0 : rem = 0 := by omega
        subst hrem0
        exact ⟨1, by simp [C, incFin, hlt, CM3.exec_succ, CM3.step, upd2]⟩
  have hPushLoop : ∀ (dir : Bool) (q' : Λ) (a : Γ) (x y z : ℕ),
      ∃ t, C.exec t (.pushLoop dir q' a, ![x, y, z]) =
        some (.popStep dir q' zeroFin,
          if dir then ![z + B * x + (code a).val, y, 0]
          else ![x, z + B * y + (code a).val, 0]) := by
    intro dir q' a x y
    cases dir with
    | true =>
      induction x with
      | zero =>
        intro z
        obtain ⟨t, ht⟩ := hPushAdd true q' (code a) 0 y z rfl
        refine ⟨t + 1, ?_⟩
        rw [show t + 1 = 1 + t by omega, CM3.exec_add]
        have h1 : C.exec 1 (.pushLoop true q' a, ![0, y, z]) =
            some (.pushAdd true q' (code a), ![0, y, z]) := by
          simp [C, CM3.exec_succ, CM3.step]
        rw [h1, Option.bind_some]; simpa using ht
      | succ x ih =>
        intro z
        obtain ⟨t₁, ht₁⟩ := hPushInc true q' a zeroFin x y z
        obtain ⟨t₂, ht₂⟩ := ih (z + B)
        refine ⟨1 + t₁ + t₂, ?_⟩
        rw [CM3.exec_add, CM3.exec_add]
        have h1 : C.exec 1 (.pushLoop true q' a, ![x + 1, y, z]) =
            some (.pushInc true q' a zeroFin, ![x, y, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd0]
        rw [h1, Option.bind_some]
        have ht₁' : C.exec t₁ (.pushInc true q' a zeroFin, ![x, y, z]) =
            some (.pushLoop true q' a, ![x, y, z + B]) := by simpa [zeroFin] using ht₁
        rw [ht₁', Option.bind_some, ht₂]
        have heq : z + B + B * x + (code a).val = z + B * (x + 1) + (code a).val := by ring
        simp [heq]
    | false =>
      induction y with
      | zero =>
        intro z
        obtain ⟨t, ht⟩ := hPushAdd false q' (code a) x 0 z rfl
        refine ⟨t + 1, ?_⟩
        rw [show t + 1 = 1 + t by omega, CM3.exec_add]
        have h1 : C.exec 1 (.pushLoop false q' a, ![x, 0, z]) =
            some (.pushAdd false q' (code a), ![x, 0, z]) := by
          simp [C, CM3.exec_succ, CM3.step]
        rw [h1, Option.bind_some]; simpa using ht
      | succ y ih =>
        intro z
        obtain ⟨t₁, ht₁⟩ := hPushInc false q' a zeroFin x y z
        obtain ⟨t₂, ht₂⟩ := ih (z + B)
        refine ⟨1 + t₁ + t₂, ?_⟩
        rw [CM3.exec_add, CM3.exec_add]
        have h1 : C.exec 1 (.pushLoop false q' a, ![x, y + 1, z]) =
            some (.pushInc false q' a zeroFin, ![x, y, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd1]
        rw [h1, Option.bind_some]
        have ht₁' : C.exec t₁ (.pushInc false q' a zeroFin, ![x, y, z]) =
            some (.pushLoop false q' a, ![x, y, z + B]) := by simpa [zeroFin] using ht₁
        rw [ht₁', Option.bind_some, ht₂]
        have heq : z + B + B * y + (code a).val = z + B * (y + 1) + (code a).val := by ring
        simp [heq]
  have hPopCopy : ∀ (dir : Bool) (q' : Λ) (rem : Fin B) (x y z : ℕ),
      ∃ t, C.exec t (.popCopy dir q' rem, ![x, y, z]) =
        some (.tm q' (code.symm rem), if dir then ![x, y + z, 0] else ![x + z, y, 0]) := by
    intro dir q' rem x y z
    cases dir with
    | true =>
      induction z generalizing y with
      | zero => exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
      | succ z ih =>
        obtain ⟨t, ht⟩ := ih (y + 1)
        refine ⟨t + 2, ?_⟩
        rw [show t + 2 = 2 + t by omega, CM3.exec_add]
        have h2 : C.exec 2 (.popCopy true q' rem, ![x, y, z + 1]) =
            some (.popCopy true q' rem, ![x, y + 1, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd2, upd1]
        rw [h2, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
    | false =>
      induction z generalizing x with
      | zero => exact ⟨1, by simp [C, CM3.exec_succ, CM3.step]⟩
      | succ z ih =>
        obtain ⟨t, ht⟩ := ih (x + 1)
        refine ⟨t + 2, ?_⟩
        rw [show t + 2 = 2 + t by omega, CM3.exec_add]
        have h2 : C.exec 2 (.popCopy false q' rem, ![x, y, z + 1]) =
            some (.popCopy false q' rem, ![x + 1, y, z]) := by
          simp [C, CM3.exec_succ, CM3.step, upd2, upd0]
        rw [h2, Option.bind_some]
        simpa [Nat.add_assoc, Nat.add_comm 1 z] using ht
  have hPopStep : ∀ (dir : Bool) (q' : Λ) (x y : ℕ),
      ∃ t, C.exec t (.popStep dir q' zeroFin, ![x, y, 0]) =
        if dir then some (.tm q' (code.symm ⟨y % B, Nat.mod_lt y hB⟩), ![x, y / B, 0])
        else some (.tm q' (code.symm ⟨x % B, Nat.mod_lt x hB⟩), ![x / B, y, 0]) := by
    intro dir q'
    have hloop : ∀ (n : ℕ) (other z : ℕ) (j : ℕ) (hj : j < B),
        ∃ t, C.exec t (.popStep dir q' ⟨j, hj⟩, if dir then ![other, n, z] else ![n, other, z]) =
          some (.tm q' (code.symm ⟨(n + j) % B, Nat.mod_lt _ hB⟩),
            if dir then ![other, z + (n + j) / B, 0] else ![z + (n + j) / B, other, 0]) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro other z j hj
        cases n with
        | zero =>
          obtain ⟨t, ht⟩ := hPopCopy dir q' ⟨j, hj⟩
            (if dir then other else 0) (if dir then 0 else other) z
          refine ⟨1 + t, ?_⟩
          rw [CM3.exec_add]
          have h1 : C.exec 1 (.popStep dir q' ⟨j, hj⟩,
                if dir then ![other, 0, z] else ![0, other, z]) =
              some (.popCopy dir q' ⟨j, hj⟩,
                if dir then ![other, 0, z] else ![0, other, z]) := by
            cases dir <;> by_cases hlt : j + 1 < B <;>
              simp [C, incFin, hlt, CM3.exec_succ, CM3.step]
          rw [h1, Option.bind_some]
          have hmod : j % B = j := Nat.mod_eq_of_lt hj
          have hdiv : j / B = 0 := Nat.div_eq_of_lt hj
          cases dir <;> simpa [hmod, hdiv] using ht
        | succ n =>
          by_cases hlt : j + 1 < B
          · obtain ⟨t, ht⟩ := ih n (Nat.lt_succ_self n) other z (j + 1) hlt
            refine ⟨1 + t, ?_⟩
            rw [CM3.exec_add]
            have h1 : C.exec 1 (.popStep dir q' ⟨j, hj⟩,
                  if dir then ![other, n + 1, z] else ![n + 1, other, z]) =
                some (.popStep dir q' ⟨j + 1, hlt⟩,
                  if dir then ![other, n, z] else ![n, other, z]) := by
              cases dir <;> simp [C, incFin, hlt, CM3.exec_succ, CM3.step, upd0, upd1]
            rw [h1, Option.bind_some, ht]
            have hadd : n + (j + 1) = n + 1 + j := by omega
            simp [hadd]
          · have hjB : j + 1 = B := by omega
            obtain ⟨t, ht⟩ := ih n (Nat.lt_succ_self n) other (z + 1) 0 hB
            refine ⟨2 + t, ?_⟩
            rw [CM3.exec_add]
            have h2 : C.exec 2 (.popStep dir q' ⟨j, hj⟩,
                  if dir then ![other, n + 1, z] else ![n + 1, other, z]) =
                some (.popStep dir q' ⟨0, hB⟩,
                  if dir then ![other, n, z + 1] else ![n, other, z + 1]) := by
              cases dir <;> simp [C, incFin, hlt, zeroFin, CM3.exec_succ, CM3.step, upd0, upd1,
                upd2]
            rw [h2, Option.bind_some, ht]
            have hmod : n % B = (n + 1 + j) % B := by
              rw [show n + 1 + j = n + B by omega, Nat.add_mod_right]
            have hdiv : z + 1 + n / B = z + (n + 1 + j) / B := by
              rw [show n + 1 + j = n + B by omega, Nat.add_div_right _ hB]; omega
            cases dir <;> simp [hmod, hdiv]
    intro x y
    cases dir with
    | true =>
      obtain ⟨t, ht⟩ := hloop y x 0 0 hB
      exact ⟨t, by simpa [zeroFin] using ht⟩
    | false =>
      obtain ⟨t, ht⟩ := hloop x y 0 0 hB
      exact ⟨t, by simpa [zeroFin] using ht⟩
  -- Forward step simulation: each `TM0.step` is simulated in `t > 0` steps of `C`.
  have hSimStep : ∀ (q : Λ) (a : Γ) (L R : List Γ),
      match M q a with
      | none => C.prog (.tm q a) = .halt
      | some (q', .write b) =>
        ∃ t > 0, C.exec t (.tm q a, ![encTape B code L, encTape B code R, 0]) =
          some (.tm q' b, ![encTape B code L, encTape B code R, 0])
      | some (q', .move .right) =>
        ∃ t > 0, C.exec t (.tm q a, ![encTape B code L, encTape B code R, 0]) =
          some (.tm q' R.headI, ![encTape B code (a :: L), encTape B code R.tail, 0])
      | some (q', .move .left) =>
        ∃ t > 0, C.exec t (.tm q a, ![encTape B code L, encTape B code R, 0]) =
          some (.tm q' L.headI, ![encTape B code L.tail, encTape B code (a :: R), 0]) := by
    intro q a L R
    cases hM : M q a with
    | none => simp [C, hM]
    | some st =>
      rcases st with ⟨q', stmt⟩
      cases stmt with
      | write b =>
        refine ⟨1, Nat.zero_lt_one, ?_⟩
        simp [C, hM, CM3.exec_succ, CM3.step]
      | move dir =>
        cases dir with
        | right =>
          obtain ⟨t₁, ht₁⟩ := hPushLoop true q' a (encTape B code L) (encTape B code R) 0
          obtain ⟨t₂, ht₂⟩ := hPopStep true q' (encTape B code (a :: L)) (encTape B code R)
          refine ⟨1 + t₁ + t₂, by omega, ?_⟩
          rw [CM3.exec_add, CM3.exec_add]
          have h1 : C.exec 1 (.tm q a, ![encTape B code L, encTape B code R, 0]) =
              some (.pushLoop true q' a, ![encTape B code L, encTape B code R, 0]) := by
            simp [C, hM, CM3.exec_succ, CM3.step]
          rw [h1, Option.bind_some]
          have ht₁' : C.exec t₁ (.pushLoop true q' a, ![encTape B code L, encTape B code R, 0]) =
              some (.popStep true q' zeroFin, ![encTape B code (a :: L), encTape B code R, 0]) := by
            simpa [encTape] using ht₁
          rw [ht₁', Option.bind_some, ht₂]
          simp only [↓reduceIte]
          have hhd : code.symm ⟨encTape B code R % B, Nat.mod_lt _ hB⟩ = R.headI := by
            have : (⟨encTape B code R % B, Nat.mod_lt _ hB⟩ : Fin B) = code R.headI :=
              Fin.ext (encTape_head_mod hB code hcode_def R)
            rw [this, Equiv.symm_apply_apply]
          rw [hhd, encTape_tail_div hB code R]
        | left =>
          obtain ⟨t₁, ht₁⟩ := hPushLoop false q' a (encTape B code L) (encTape B code R) 0
          obtain ⟨t₂, ht₂⟩ := hPopStep false q' (encTape B code L) (encTape B code (a :: R))
          refine ⟨1 + t₁ + t₂, by omega, ?_⟩
          rw [CM3.exec_add, CM3.exec_add]
          have h1 : C.exec 1 (.tm q a, ![encTape B code L, encTape B code R, 0]) =
              some (.pushLoop false q' a, ![encTape B code L, encTape B code R, 0]) := by
            simp [C, hM, CM3.exec_succ, CM3.step]
          rw [h1, Option.bind_some]
          have ht₁' : C.exec t₁ (.pushLoop false q' a, ![encTape B code L, encTape B code R, 0]) =
              some (.popStep false q' zeroFin, ![encTape B code L, encTape B code (a :: R),
                0]) := by
            simpa [encTape] using ht₁
          rw [ht₁', Option.bind_some, ht₂]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hhd : code.symm ⟨encTape B code L % B, Nat.mod_lt _ hB⟩ = L.headI := by
            have : (⟨encTape B code L % B, Nat.mod_lt _ hB⟩ : Fin B) = code L.headI :=
              Fin.ext (encTape_head_mod hB code hcode_def L)
            rw [this, Equiv.symm_apply_apply]
          rw [hhd, encTape_tail_div hB code L]
  -- Equivalence of halting from any `TM0.cfgOf q a L R`.
  have hSimIff : ∀ (q : Λ) (a : Γ) (L R : List Γ),
      C.HaltsFrom (.tm q a, ![encTape B code L, encTape B code R, 0]) ↔
        ∃ c, StateTransition.Reaches (TM0.step M) (TM0.cfgOf q a L R) c ∧ TM0.step M c = none := by
    intro q a L R
    constructor
    · rintro ⟨t, qf, cf, ht, hhalt⟩
      induction t using Nat.strongRecOn generalizing q a L R with
      | ind t ih =>
        have hs := hSimStep q a L R
        cases hM : M q a with
        | none =>
          exact ⟨TM0.cfgOf q a L R, Relation.ReflTransGen.refl, TM0.step_of_eq_none hM L R⟩
        | some st =>
          rcases st with ⟨q', stmt⟩
          rw [hM] at hs
          cases stmt with
          | write b =>
            obtain ⟨t₁, ht₁pos, ht₁⟩ := hs
            by_cases hle : t₁ ≤ t
            · have hsub : C.exec (t₁ +
              (t - t₁)) (.tm q a, ![encTape B code L, encTape B code R, 0]) =
                  some (qf, cf) := by rwa [Nat.add_sub_of_le hle]
              rw [CM3.exec_add, ht₁, Option.bind_some] at hsub
              obtain ⟨c, hreach, hnone⟩ := ih (t - t₁) (by omega) q' b L R hsub
              exact ⟨c, Relation.ReflTransGen.head (TM0.step_of_eq_write hM L R) hreach, hnone⟩
            · exfalso
              have hsub : C.exec (t +
                (t₁ - t)) (.tm q a, ![encTape B code L, encTape B code R, 0]) =
                  some (.tm q' b, ![encTape B code L, encTape B code R, 0]) := by
                rwa [Nat.add_sub_of_le (by omega)]
              rw [CM3.exec_add, ht, Option.bind_some,
                CM3.exec_none_of_halt C hhalt (by omega)] at hsub
              simp at hsub
          | move dir =>
            cases dir with
            | right =>
              obtain ⟨t₁, ht₁pos, ht₁⟩ := hs
              by_cases hle : t₁ ≤ t
              · have hsub : C.exec (t₁ + (t - t₁))
                    (.tm q a, ![encTape B code L, encTape B code R, 0]) = some (qf, cf) := by
                  rwa [Nat.add_sub_of_le hle]
                rw [CM3.exec_add, ht₁, Option.bind_some] at hsub
                obtain ⟨c, hreach, hnone⟩ := ih (t - t₁) (by omega) q' R.headI (a :: L) R.tail hsub
                exact ⟨c, Relation.ReflTransGen.head (TM0.step_of_eq_right hM L R) hreach, hnone⟩
              · exfalso
                have hsub : C.exec (t + (t₁ - t))
                    (.tm q a, ![encTape B code L, encTape B code R, 0]) =
                    some (.tm q' R.headI, ![encTape B code (a :: L), encTape B code R.tail,
                      0]) := by
                  rwa [Nat.add_sub_of_le (by omega)]
                rw [CM3.exec_add, ht, Option.bind_some,
                  CM3.exec_none_of_halt C hhalt (by omega)] at hsub
                simp at hsub
            | left =>
              obtain ⟨t₁, ht₁pos, ht₁⟩ := hs
              by_cases hle : t₁ ≤ t
              · have hsub : C.exec (t₁ + (t - t₁))
                    (.tm q a, ![encTape B code L, encTape B code R, 0]) = some (qf, cf) := by
                  rwa [Nat.add_sub_of_le hle]
                rw [CM3.exec_add, ht₁, Option.bind_some] at hsub
                obtain ⟨c, hreach, hnone⟩ := ih (t - t₁) (by omega) q' L.headI L.tail (a :: R) hsub
                exact ⟨c, Relation.ReflTransGen.head (TM0.step_of_eq_left hM L R) hreach, hnone⟩
              · exfalso
                have hsub : C.exec (t + (t₁ - t))
                    (.tm q a, ![encTape B code L, encTape B code R, 0]) =
                    some (.tm q' L.headI, ![encTape B code L.tail, encTape B code (a :: R),
                      0]) := by
                  rwa [Nat.add_sub_of_le (by omega)]
                rw [CM3.exec_add, ht, Option.bind_some,
                  CM3.exec_none_of_halt C hhalt (by omega)] at hsub
                simp at hsub
    · rintro ⟨c, hreach, hnone⟩
      obtain ⟨k, hk⟩ := (tm0_reaches_iff_exec M _ _).mp hreach
      clear hreach
      induction k generalizing q a L R with
      | zero =>
        simp only [tm0Exec, Option.some.injEq] at hk
        subst hk
        have hs := hSimStep q a L R
        cases hM : M q a with
        | none =>
          rw [hM] at hs
          exact ⟨0, .tm q a, ![encTape B code L, encTape B code R, 0], rfl, hs⟩
        | some st =>
          rcases st with ⟨q', stmt⟩
          cases stmt with
          | write b => rw [TM0.step_of_eq_write hM L R] at hnone; simp at hnone
          | move dir =>
            cases dir with
            | right => rw [TM0.step_of_eq_right hM L R] at hnone; simp at hnone
            | left => rw [TM0.step_of_eq_left hM L R] at hnone; simp at hnone
      | succ k ih =>
        simp only [tm0Exec] at hk
        have hs := hSimStep q a L R
        cases hM : M q a with
        | none => rw [TM0.step_of_eq_none hM L R] at hk; simp at hk
        | some st =>
          rcases st with ⟨q', stmt⟩
          rw [hM] at hs
          cases stmt with
          | write b =>
            rw [TM0.step_of_eq_write hM L R, Option.bind_some] at hk
            obtain ⟨t₁, _, ht₁⟩ := hs
            exact (C.haltsFrom_iff_of_exec ht₁).mpr (ih q' b L R hk)
          | move dir =>
            cases dir with
            | right =>
              rw [TM0.step_of_eq_right hM L R, Option.bind_some] at hk
              obtain ⟨t₁, _, ht₁⟩ := hs
              exact (C.haltsFrom_iff_of_exec ht₁).mpr (ih q' R.headI (a :: L) R.tail hk)
            | left =>
              rw [TM0.step_of_eq_left hM L R, Option.bind_some] at hk
              obtain ⟨t₁, _, ht₁⟩ := hs
              exact (C.haltsFrom_iff_of_exec ht₁).mpr (ih q' L.headI L.tail (a :: R) hk)
  -- Reindex `SimState Λ Γ B` into `Fin nQ`.
  have : Finite (SimState Λ Γ B) := finite_simState B
  obtain ⟨nQ, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (SimState Λ Γ B)
  refine ⟨nQ, C.reindex eQ, fun n => ?_⟩
  rw [CM3.halts_reindex, CM3.halts_iff]
  obtain ⟨t₀, ht₀⟩ := hInitPhase n []
  have ht₀' : C.exec t₀ (C.init, ![n, 0, 0]) =
      some (.tm default a_init, ![encTape B code [], encTape B code (n.bits.reverse.map sym),
        0]) := by
    simpa [C, encTape] using ht₀
  rw [C.haltsFrom_iff_of_exec ht₀', hSimIff default a_init [] (n.bits.reverse.map sym)]
  rfl

private theorem trInit_trList_eq (n : ℕ) :
    let G := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'
    let f : PartrecToTM2.Γ' → G := fun a =>
      (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))
    let g : G → G := fun x => (true, x.2)
    TM2to1.trInit (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.K'.main
        (PartrecToTM2.trList [n]) =
      g (f PartrecToTM2.Γ'.cons) ::
        n.bits.reverse.map
          (fun b => f (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0)) := by
  intro G f g
  have htr : TM2to1.trInit (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.K'.main
      (PartrecToTM2.trList [n]) =
      g (((PartrecToTM2.trList [n]).reverse.map f).headI) ::
        ((PartrecToTM2.trList [n]).reverse.map f).tail := rfl
  have hlist : PartrecToTM2.trList [n] = PartrecToTM2.trNat n ++ [PartrecToTM2.Γ'.cons] := rfl
  rw [htr, hlist, PartrecToTM2.trNat_eq_map_bits]
  simp [List.reverse_append, List.map_reverse, List.map_map, Function.comp_def]

/-- Every recursively enumerable predicate on `ℕ` is the halting set of a finite-state
3-counter machine `CM3 (Fin nQ)`. -/
theorem exists_cm3_of_rePred_nat {p : ℕ → Prop} (hp : REPred p) :
    ∃ (nQ : ℕ) (C : CM3 (Fin nQ)), ∀ n : ℕ, p n ↔ C.Halts n := by
  classical
  obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hp
  have hf : Partrec fun n : ℕ => c.eval n :=
    Nat.Partrec.Code.eval_part.comp (Computable.const c) Computable.id
  obtain ⟨u, hu⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  let _ : Inhabited PartrecToTM2.Λ' := ⟨PartrecToTM2.trNormal u PartrecToTM2.Cont'.halt⟩
  let M₂ : PartrecToTM2.Λ' →
      TM2.Stmt (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.Λ'
        (Option PartrecToTM2.Γ') := PartrecToTM2.tr
  let M₁ := TM2to1.tr M₂
  let M₀ := TM1to0.tr M₁
  have hsup₂ : TM2.Supports M₂ (PartrecToTM2.codeSupp u PartrecToTM2.Cont'.halt :
      Finset PartrecToTM2.Λ') := PartrecToTM2.tr_supports u PartrecToTM2.Cont'.halt
  let S₁ := TM2to1.trSupp M₂ (PartrecToTM2.codeSupp u PartrecToTM2.Cont'.halt :
      Finset PartrecToTM2.Λ')
  have hsup₁ : TM1.Supports M₁ S₁ := TM2to1.tr_supports M₂ hsup₂
  let S₀ := TM1to0.trStmts M₁ S₁
  have hsup₀ : TM0.Supports M₀ (S₀ : Set (TM1to0.Λ' M₁)) := TM1to0.tr_supports M₁ hsup₁
  let _ : Inhabited (S₀ : Set (TM1to0.Λ' M₁)) := ⟨⟨default, hsup₀.1⟩⟩
  let M₀' : TM0.Machine (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ')
      (S₀ : Set (TM1to0.Λ' M₁)) := TM0.restrict M₀ hsup₀
  let inp : ℕ → List (TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ') :=
    fun n => TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [n])
  have hdom : ∀ n : ℕ, (TM0.eval M₀' (inp n)).Dom ↔ (u.eval [n]).Dom := by
    intro n
    dsimp only [inp, M₀']
    rw [TM0.eval_restrict_dom M₀ hsup₀, show M₀ = TM1to0.tr M₁ from rfl, TM1to0.tr_eval,
      show M₁ = TM2to1.tr M₂ from rfl, TM2to1.tr_eval_dom]
    rw [TM2.eval, Part.map_Dom]
    have hinit_eq : (TM2.init PartrecToTM2.K'.main (PartrecToTM2.trList [n]) :
        TM2.Cfg (fun _ : PartrecToTM2.K' => PartrecToTM2.Γ') PartrecToTM2.Λ'
          (Option PartrecToTM2.Γ')) = PartrecToTM2.init u [n] := by
      simp only [TM2.init, PartrecToTM2.init]
      congr 1 with k : 1
      cases k <;> rfl
    rw [hinit_eq]
    have htr_ev := PartrecToTM2.tr_eval u [n]
    change StateTransition.eval (TM2.step M₂) _ = _ at htr_ev
    rw [htr_ev]
    rfl
  let G := TM2to1.Γ' PartrecToTM2.K' fun _ => PartrecToTM2.Γ'
  let f : PartrecToTM2.Γ' → G := fun a =>
    (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))
  let g : G → G := fun x => (true, x.2)
  obtain ⟨nQ, C, hC⟩ := exists_cm3_of_tm0 M₀' (g (f PartrecToTM2.Γ'.cons))
    (fun b => f (if b then PartrecToTM2.Γ'.bit1 else PartrecToTM2.Γ'.bit0))
  refine ⟨nQ, C, fun n => ?_⟩
  rw [hc n, hC n, ← trInit_trList_eq n, ← TM0.eval_dom_iff, hdom n]
  have hcode_eq : u.eval [n] = pure <$> c.eval n := hu ⟨[n], rfl⟩
  rw [hcode_eq]; rfl

/-- The universal halting predicate `((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom` is the
halting set of a fixed finite-state 3-counter machine `CM3 (Fin nQ)`. -/
theorem exists_cm3_universal :
    ∃ (nQ : ℕ) (C : CM3 (Fin nQ)), ∀ n : ℕ,
      ((Denumerable.ofNat Nat.Partrec.Code n).eval 0).Dom ↔ C.Halts n := by
  have hf : Partrec fun n : ℕ => (Denumerable.ofNat Nat.Partrec.Code n).eval 0 :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat _) (Computable.const 0)
  exact exists_cm3_of_rePred_nat hf.dom_re

end TM0ToCM3

end Papers.arxiv_2210_15642
