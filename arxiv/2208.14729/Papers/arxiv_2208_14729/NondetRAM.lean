module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: František Mráz, Friedrich Otto,
   "Non-Returning Finite Automata With Translucent Letters", arXiv:2208.14729,
   https://arxiv.org/abs/2208.14729, DOI: https://doi.org/10.4204/EPTCS.367.10. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.RAM.Input
import Mathlib.Data.List.GetD

/-!
# Nondeterministic Logarithmic-Cost Cook–Reckhow RAMs

This module extends the Cook–Reckhow logarithmic-cost RAM (`Cslib.RAM`) with a single
nondeterministic bounded-choice instruction `choose d bound` that writes an arbitrary natural
number `v ≤ bound` into register `d` at logarithmic cost `bitLength v + bitLength bound`.

It also provides:
* `liftRAMTail`: embeds any deterministic `Cslib.RAM.Program` after a prefix of length `off` with
  exact forward and backward correspondence to `Cslib.RAM.run` and `Cslib.RAM.time`.
* `guessCertPrefix`: a fixed 32-instruction nondeterministic RAM prefix taking pure input
  `Cslib.RAM.Input.encode 5 w_enc`, shifting `w_enc` up by one register, nondeterministically
  guessing a certificate `cert` of length `≤ (w_enc.length + 1) * maxFactor` with entries
  `≤ maxVal`, and leaving the exact initial register state of
  `Cslib.RAM.Input.encode 5 (w_enc.length :: (w_enc ++ cert))` at `pc = 32` in
  `O((w_enc.length + 1) * log(w_enc.length + 1))` logarithmic time.
-/

public section

namespace Papers.arxiv_2208_14729

open Cslib.RAM

/-! ## Nondeterministic RAM Instructions, Execution, and Logarithmic Cost -/

/-- Nondeterministic Cook–Reckhow RAM instruction: either a standard deterministic `Cslib.RAM.Instr`
or a bounded nondeterministic choice `choose d bound` writing some `v ≤ bound` into register `d`. -/
inductive NondetRAMInstr : Type where
  /-- Standard deterministic Cook–Reckhow RAM instruction. -/
  | det (i : Instr)
  /-- Nondeterministically write any `v ≤ bound` into register `d`. -/
  | choose (d bound : ℕ)
deriving DecidableEq, Repr

/-- A nondeterministic RAM program is a list of instructions. -/
abbrev NondetRAMProgram := List NondetRAMInstr

/-- Single labelled execution step `s₁ -[c]-> s₂` under Cook–Reckhow logarithmic cost. -/
inductive NondetRAMStep (p : NondetRAMProgram) : State → ℕ → State → Prop where
  /-- Execute a deterministic instruction at `s.pc` with cost `Cslib.RAM.logCost`. -/
  | det {s : State} {i : Instr} (hi : p[s.pc]? = some (.det i)) :
      NondetRAMStep p s (logCost i s.regs) (i.exec s)
  /-- Nondeterministically choose `v ≤ bound` into register `d` with logarithmic cost
  `bitLength v + bitLength bound`. -/
  | choose {s : State} {d bound v : ℕ} (hi : p[s.pc]? = some (.choose d bound))
      (hv : v ≤ bound) :
      NondetRAMStep p s (bitLength v + bitLength bound) ⟨s.pc + 1, s.regs.write d v⟩

/-- Multi-step execution `s₁ -[t]->* s₂` accumulating total logarithmic cost `t`. -/
inductive NondetRAMRun (p : NondetRAMProgram) : State → ℕ → State → Prop where
  /-- Zero steps, zero cost. -/
  | refl (s : State) : NondetRAMRun p s 0 s
  /-- Prepend a single step of cost `c₁` to a run of cost `c₂`. -/
  | step {s₁ s₂ s₃ : State} {c₁ c₂ : ℕ}
      (h1 : NondetRAMStep p s₁ c₁ s₂) (h2 : NondetRAMRun p s₂ c₂ s₃) :
      NondetRAMRun p s₁ (c₁ + c₂) s₃

/-- Sequential composition of nondeterministic RAM runs adds their logarithmic costs. -/
theorem NondetRAMRun.trans {p : NondetRAMProgram} {s₁ s₂ s₃ : State} {t₁ t₂ : ℕ}
    (h1 : NondetRAMRun p s₁ t₁ s₂) (h2 : NondetRAMRun p s₂ t₂ s₃) :
    NondetRAMRun p s₁ (t₁ + t₂) s₃ := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    rw [Nat.add_assoc]
    exact .step hs (ih h2)

/-- A single step yields a one-step run with identical cost. -/
theorem NondetRAMStep.toRun {p : NondetRAMProgram} {s₁ s₂ : State} {c : ℕ}
    (h : NondetRAMStep p s₁ c s₂) : NondetRAMRun p s₁ c s₂ := by
  simpa using NondetRAMRun.step h (.refl s₂)

/-- A nondeterministic RAM program accepts `inputs` within logarithmic time `T` if some run from
`State.init inputs` of total logarithmic cost `≤ T` halts (`p.length ≤ s.pc`) with output `1`. -/
inductive NondetRAMAcceptsInTime (p : NondetRAMProgram) (inputs : List ℕ) (T : ℕ) : Prop where
  /-- Witnessing accepting run of total logarithmic cost `≤ T`. -/
  | intro (time : ℕ) (time_le : time ≤ T) (finalState : State)
      (run : NondetRAMRun p (State.init inputs) time finalState)
      (halted : p.length ≤ finalState.pc) (output_eq_one : finalState.regs.output = 1)

/-- Non-vacuity witness for `NondetRAMAcceptsInTime`: a 1-instruction choosing program accepts in
time `2`, while a 1-instruction zero-output program rejects. -/
theorem nondetRAM_nonvacuous :
    NondetRAMAcceptsInTime [.choose 0 1] [] 2 ∧
      ¬ NondetRAMAcceptsInTime [.det (.const 0 0)] [] 10 := by
  constructor
  · refine ⟨2, le_rfl, ⟨1, (State.init []).regs.write 0 1⟩, ?_, le_rfl, rfl⟩
    have hst : NondetRAMStep [.choose 0 1] (State.init []) (bitLength 1 + bitLength 1)
        ⟨1, (State.init []).regs.write 0 1⟩ := .choose rfl le_rfl
    exact hst.toRun
  · rintro ⟨t, _, s, hrun, hhalt, hout⟩
    cases hrun with
    | refl => simp [State.init] at hhalt
    | step h1 h2 =>
      cases h1 with
      | det hi =>
        simp only [State.init_pc, List.getElem?_cons_zero, Option.some.injEq,
          NondetRAMInstr.det.injEq] at hi
        subst hi
        cases h2 with
        | refl =>
          simp [Instr.exec, Cslib.URM.Regs.output, Cslib.URM.Regs.write] at hout
        | step hbad _ =>
          cases hbad with
          | det hnone => simp [Instr.exec] at hnone
          | choose hnone _ => simp [Instr.exec] at hnone
      | choose hi _ => simp [State.init_pc] at hi

/-! ## Embedding Deterministic `Cslib.RAM.Program` Tails -/

/-- Shift jump targets of a deterministic RAM instruction by `off`. -/
def shiftRAMInstr (off : ℕ) : Instr → Instr
  | .jpos i q => .jpos i (q + off)
  | inst => inst

/-- Lift a deterministic `Cslib.RAM.Program` to sit after a prefix of length `off`. -/
def liftRAMTail (off : ℕ) (tail : Program) : NondetRAMProgram :=
  tail.map fun i => .det (shiftRAMInstr off i)

/-- Length of `liftRAMTail`. -/
theorem length_liftRAMTail (off : ℕ) (tail : Program) :
    (liftRAMTail off tail).length = tail.length :=
  List.length_map _

private theorem shiftRAMInstr_exec (off : ℕ) (i : Instr) (s : State) :
    (shiftRAMInstr off i).exec ⟨off + s.pc, s.regs⟩ =
      ⟨off + (i.exec s).pc, (i.exec s).regs⟩ := by
  cases i <;> simp only [shiftRAMInstr, Instr.exec]
  · simp only [State.mk.injEq, and_true]; omega
  · simp only [State.mk.injEq, and_true]; omega
  · simp only [State.mk.injEq, and_true]; omega
  · simp only [State.mk.injEq, and_true]; omega
  · simp only [State.mk.injEq, and_true]; omega
  · simp only [State.mk.injEq, and_true]; omega
  · split_ifs <;> simp only [State.mk.injEq, and_true] <;> omega

private theorem shiftRAMInstr_logCost (off : ℕ) (i : Instr) (r : Cslib.URM.Regs) :
    logCost (shiftRAMInstr off i) r = logCost i r := by
  cases i <;> rfl

/-- Forward simulation: any deterministic `Cslib.RAM.run` of `tail` embeds into `pre ++
liftRAMTail pre.length tail` with identical logarithmic cost. -/
theorem nondetRAMRun_of_ram_run (pre : NondetRAMProgram) (tail : Program) (k : ℕ) (s : State) :
    NondetRAMRun (pre ++ liftRAMTail pre.length tail)
      ⟨pre.length + s.pc, s.regs⟩ (time logCost tail k s)
      ⟨pre.length + (run tail k s).pc, (run tail k s).regs⟩ := by
  induction k generalizing s with
  | zero => exact .refl _
  | succ k ih =>
    rw [run_succ, time_succ]
    cases hi : tail[s.pc]? with
    | none =>
      rw [step, hi, stepCost, hi, Nat.zero_add]
      exact ih s
    | some inst =>
      rw [step_of_getElem? hi, stepCost_of_getElem? hi]
      have hget : (pre ++ liftRAMTail pre.length tail)[pre.length + s.pc]? =
          some (.det (shiftRAMInstr pre.length inst)) := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          liftRAMTail, List.getElem?_map, hi]
        rfl
      have hst : NondetRAMStep (pre ++ liftRAMTail pre.length tail)
          ⟨pre.length + s.pc, s.regs⟩ (logCost inst s.regs)
          ⟨pre.length + (inst.exec s).pc, (inst.exec s).regs⟩ := by
        rw [← shiftRAMInstr_logCost pre.length inst s.regs, ← shiftRAMInstr_exec pre.length inst s]
        exact .det hget
      exact .step hst (ih (inst.exec s))

/-- Backward correspondence: any halting run of `pre ++ liftRAMTail pre.length tail` starting inside
`tail` matches a halting deterministic `Cslib.RAM.run` of `tail`. -/
theorem ram_run_of_nondetRAMRun_tail (pre : NondetRAMProgram) (tail : Program)
    {s₁ s₂ : State} {t : ℕ}
    (hrun : NondetRAMRun (pre ++ liftRAMTail pre.length tail) s₁ t s₂)
    {pc₀ : ℕ} (hpc : s₁.pc = pre.length + pc₀)
    (hhalt : pre.length + tail.length ≤ s₂.pc) :
    ∃ k, (run tail k ⟨pc₀, s₁.regs⟩).isHalted tail ∧
      s₂.regs = (run tail k ⟨pc₀, s₁.regs⟩).regs := by
  induction hrun generalizing pc₀ with
  | refl s =>
    refine ⟨0, ?_, rfl⟩
    rw [run_zero, State.isHalted_iff]
    dsimp only
    rw [hpc] at hhalt
    omega
  | @step s₁ s₂ s₃ c₁ c₂ h1 _ ih =>
    have hpc_eq : s₁ = ⟨pre.length + pc₀, s₁.regs⟩ := by cases s₁; simp_all
    cases h1 with
    | @det i hi =>
      rw [hpc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        liftRAMTail, List.getElem?_map] at hi
      cases htail : tail[pc₀]? with
      | none => rw [htail] at hi; cases hi
      | some inst =>
        rw [htail] at hi
        simp only [Option.map_some, Option.some.injEq, NondetRAMInstr.det.injEq] at hi
        subst hi
        have hexec : (shiftRAMInstr pre.length inst).exec s₁ =
            ⟨pre.length + (inst.exec ⟨pc₀, s₁.regs⟩).pc, (inst.exec ⟨pc₀, s₁.regs⟩).regs⟩ := by
          conv_lhs => rw [hpc_eq]
          exact shiftRAMInstr_exec pre.length inst ⟨pc₀, s₁.regs⟩
        obtain ⟨k, hk_halt, hk_regs⟩ := ih (pc₀ := (inst.exec ⟨pc₀, s₁.regs⟩).pc)
          (by rw [hexec]) hhalt
        refine ⟨k + 1, ?_, ?_⟩
        · rw [run_succ, step_of_getElem? htail]
          simpa [hexec] using hk_halt
        · rw [run_succ, step_of_getElem? htail]
          simpa [hexec] using hk_regs
    | @choose d bound v hi _ =>
      rw [hpc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        liftRAMTail, List.getElem?_map] at hi
      cases htail : tail[pc₀]? <;> simp [htail] at hi

/-! ## Nondeterministic Certificate-Guessing Prefix (`guessCertPrefix`) -/

/-- A fixed 32-instruction nondeterministic RAM prefix. Given `State.init (Input.encode 5 w_enc)`:
1. Shifts `[w_enc.length] ++ w_enc` up by 1 register (`5..5+n` → `6..6+n`).
2. Nondeterministically guesses `cert` of length `≤ (n + 1) * maxFactor` with entries `≤ maxVal`
   into registers `7 + n .. 7 + n + cert.length - 1`, setting register `5` to `1 + n + cert.length`.
3. Clears scratch registers `0..4`, landing at `pc = 32` with exact register contents of
   `State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))`. -/
def guessCertPrefix (maxVal maxFactor : ℕ) : NondetRAMProgram :=
  [ -- Phase 1 (pc 0..11): shift `regs[5..5+n]` up by 1 to `regs[6..6+n]`
    .det (.const 0 1),
    .det (.add 1 5 0),
    .det (.const 2 5),
    .det (.add 2 2 5),
    .det (.const 3 6),
    .det (.add 3 3 5),
    .det (.load 4 2),
    .det (.store 3 4),
    .det (.sub 1 1 0),
    .det (.sub 2 2 0),
    .det (.sub 3 3 0),
    .det (.jpos 1 6),
    -- Phase 2 setup (pc 12..18): budget `r1 = (n+1)*maxFactor`, ptr `r2 = 7+n`, len `r5 = 1+n`
    .det (.const 0 1),
    .det (.add 1 6 0),
    .det (.const 2 maxFactor),
    .det (.mul 1 1 2),
    .det (.const 2 7),
    .det (.add 2 2 6),
    .det (.add 5 6 0),
    -- Phase 2 guess loop (pc 19..26)
    .choose 3 1,
    .det (.jpos 3 27),
    .choose 4 maxVal,
    .det (.store 2 4),
    .det (.add 2 2 0),
    .det (.add 5 5 0),
    .det (.sub 1 1 0),
    .det (.jpos 1 19),
    -- Phase 3 (pc 27..31): clear scratch registers `0..4`
    .det (.const 0 0),
    .det (.const 1 0),
    .det (.const 2 0),
    .det (.const 3 0),
    .det (.const 4 0) ]

/-- `guessCertPrefix` has length `32`. -/
theorem length_guessCertPrefix (maxVal maxFactor : ℕ) :
    (guessCertPrefix maxVal maxFactor).length = 32 := by rfl

private theorem getElem?_prefix_lt {pre tail : NondetRAMProgram} {k : ℕ} (hk : k < pre.length) :
    (pre ++ tail)[k]? = pre[k]? :=
  List.getElem?_append_left hk

private theorem det_step_at {p : NondetRAMProgram} {s : State} {i : Instr}
    (hi : p[s.pc]? = some (.det i)) :
    NondetRAMStep p s (logCost i s.regs) (i.exec s) :=
  .det hi

private theorem det_step_unique {p : NondetRAMProgram} {s s' : State} {i : Instr} {c : ℕ}
    (hi : p[s.pc]? = some (.det i)) (hstep : NondetRAMStep p s c s') :
    s' = i.exec s := by
  cases hstep with
  | det hi' => rw [hi] at hi'; cases hi'; rfl
  | choose hi' _ => rw [hi] at hi'; cases hi'

private def shiftRegs (w_enc : List ℕ) (m v : ℕ) : Cslib.URM.Regs
  | 0 => 1
  | 1 => m
  | 2 => 4 + m
  | 3 => 5 + m
  | 4 => v
  | i + 5 =>
    if 6 + m ≤ i + 5 then (w_enc.length :: w_enc).getD (i + 5 - 6) 0
    else (w_enc.length :: w_enc).getD i 0

private def guessRegs (w_enc cert : List ℕ) (rem r3 r4 : ℕ) : Cslib.URM.Regs
  | 0 => 1
  | 1 => rem
  | 2 => 7 + w_enc.length + cert.length
  | 3 => r3
  | 4 => r4
  | 5 => 1 + w_enc.length + cert.length
  | 6 => w_enc.length
  | i + 7 => (w_enc ++ cert).getD i 0

private theorem read_encode5 (xs : List ℕ) (i : ℕ) :
    (Cslib.URM.Regs.ofInputs (Input.encode 5 xs)).read i =
      if i < 5 then 0 else (xs.length :: xs).getD (i - 5) 0 := by
  change (List.replicate 5 0 ++ xs.length :: xs).getD i 0 = _
  by_cases hi : i < 5
  · rw [ite_eq_left hi, List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate 0 hi]
  · rw [ite_eq_right hi,
      List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
      List.length_replicate]

private theorem shiftRegs_init (w_enc : List ℕ) :
    let regs₀ := (State.init (Input.encode 5 w_enc)).regs
    let regs₁ := regs₀.write 0 1
    let regs₂ := regs₁.write 1 (w_enc.length + 1)
    let regs₃ := regs₂.write 2 5
    let regs₄ := regs₃.write 2 (5 + w_enc.length)
    let regs₅ := regs₄.write 3 6
    let regs₆ := regs₅.write 3 (6 + w_enc.length)
    regs₆ = shiftRegs w_enc (w_enc.length + 1) 0 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · simp only [shiftRegs, Cslib.URM.Regs.write, Function.update_apply,
      show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; omega
  · simp only [shiftRegs, Cslib.URM.Regs.write, Function.update_apply, ↓reduceIte]; omega
  · simp [shiftRegs, State.init, Cslib.URM.Regs.write, Cslib.URM.Regs.ofInputs, Input.encode]
  · simp only [shiftRegs, Cslib.URM.Regs.write, Function.update_apply,
      show i + 5 ≠ 0 by omega, show i + 5 ≠ 1 by omega, show i + 5 ≠ 2 by omega,
      show i + 5 ≠ 3 by omega, ↓reduceIte]
    have hread := read_encode5 w_enc (i + 5)
    simp only [show ¬(i + 5 < 5) by omega, ↓reduceIte, Nat.add_sub_cancel] at hread
    change (Cslib.URM.Regs.ofInputs (Input.encode 5 w_enc)).read (i + 5) = _
    rw [hread]
    split_ifs with hge
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    · rfl

private theorem shiftRegs_round_eq (w_enc : List ℕ) (m v : ℕ) :
    let s₀ := shiftRegs w_enc (m + 1) v
    let v' := (w_enc.length :: w_enc).getD m 0
    let s₁ := s₀.write 4 v'
    let s₂ := s₁.write (6 + m) v'
    let s₃ := s₂.write 1 m
    let s₄ := s₃.write 2 (4 + m)
    let s₅ := s₄.write 3 (5 + m)
    s₅ = shiftRegs w_enc m v' := by
  funext i
  rcases i with _ | _ | _ | _ | _ | i
  · simp [shiftRegs, Cslib.URM.Regs.write, show 0 ≠ 6 + m by omega]
  · simp [shiftRegs, Cslib.URM.Regs.write]
  · simp [shiftRegs, Cslib.URM.Regs.write]
  · simp [shiftRegs, Cslib.URM.Regs.write]
  · simp [shiftRegs, Cslib.URM.Regs.write, show 4 ≠ 6 + m by omega]
  · simp only [shiftRegs, Cslib.URM.Regs.write, Function.update_apply,
      show i + 5 ≠ 1 by omega, show i + 5 ≠ 2 by omega, show i + 5 ≠ 3 by omega,
      show i + 5 ≠ 4 by omega, ↓reduceIte]
    by_cases hEq : i + 5 = 6 + m
    · rw [ite_eq_left hEq, ite_eq_left (by omega)]
      congr 1; omega
    · rw [ite_eq_right hEq]
      split_ifs with h1 h2 <;> first | rfl | omega

private theorem guessRegs_init_eq (w_enc : List ℕ) (maxFactor v : ℕ) :
    let s₀ := shiftRegs w_enc 0 v
    let s₁ := s₀.write 0 1
    let s₂ := s₁.write 1 (w_enc.length + 1)
    let s₃ := s₂.write 2 maxFactor
    let s₄ := s₃.write 1 ((w_enc.length + 1) * maxFactor)
    let s₅ := s₄.write 2 7
    let s₆ := s₅.write 2 (7 + w_enc.length)
    let s₇ := s₆.write 5 (w_enc.length + 1)
    s₇ = guessRegs w_enc [] ((w_enc.length + 1) * maxFactor) 5 v := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [guessRegs, Cslib.URM.Regs.write]; omega
  · simp [guessRegs, shiftRegs, Cslib.URM.Regs.write]
  · simp only [guessRegs, shiftRegs, Cslib.URM.Regs.write, Function.update_apply,
      show i + 7 ≠ 0 by omega, show i + 7 ≠ 1 by omega, show i + 7 ≠ 2 by omega,
      show i + 7 ≠ 5 by omega, ↓reduceIte, List.append_nil]
    have hge : 6 + 0 ≤ (i + 2) + 5 := by omega
    change (if 6 + 0 ≤ (i + 2) + 5 then (w_enc.length :: w_enc).getD ((i + 2) + 5 - 6) 0
      else (w_enc.length :: w_enc).getD (i + 2) 0) = w_enc.getD i 0
    rw [ite_eq_left hge, show (i + 2) + 5 - 6 = i + 1 by omega]
    rfl

private theorem guessRegs_step_eq (w_enc cert : List ℕ) (rem r3 r4 v : ℕ) :
    let s₀ := guessRegs w_enc cert (rem + 1) r3 r4
    let s₁ := s₀.write 3 0
    let s₂ := s₁.write 4 v
    let s₃ := s₂.write (7 + w_enc.length + cert.length) v
    let s₄ := s₃.write 2 (7 + w_enc.length + cert.length + 1)
    let s₅ := s₄.write 5 (1 + w_enc.length + cert.length + 1)
    let s₆ := s₅.write 1 rem
    s₆ = guessRegs w_enc (cert ++ [v]) rem 0 v := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · simp [guessRegs, Cslib.URM.Regs.write, show 0 ≠ 7 + w_enc.length + cert.length by omega]
  · simp [guessRegs, Cslib.URM.Regs.write]
  · simp [guessRegs, Cslib.URM.Regs.write]; omega
  · simp [guessRegs, Cslib.URM.Regs.write, show 3 ≠ 7 + w_enc.length + cert.length by omega]
  · simp [guessRegs, Cslib.URM.Regs.write, show 4 ≠ 7 + w_enc.length + cert.length by omega]
  · simp [guessRegs, Cslib.URM.Regs.write]; omega
  · simp [guessRegs, Cslib.URM.Regs.write, show 6 ≠ 7 + w_enc.length + cert.length by omega]
  · simp only [guessRegs, Cslib.URM.Regs.write, Function.update_apply,
      show i + 7 ≠ 1 by omega, show i + 7 ≠ 2 by omega, show i + 7 ≠ 3 by omega,
      show i + 7 ≠ 4 by omega, show i + 7 ≠ 5 by omega, ↓reduceIte]
    by_cases hEq : i + 7 = 7 + w_enc.length + cert.length
    · rw [ite_eq_left hEq]
      have hi : i = (w_enc ++ cert).length := by simp only [List.length_append]; omega
      rw [hi, ← List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    · rw [ite_eq_right hEq, ← List.append_assoc, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD]
      by_cases hlt : i < (w_enc ++ cert).length
      · rw [List.getElem?_append_left hlt]
      · have hgt : (w_enc ++ cert).length + 1 ≤ i := by
          have hlen_app : (w_enc ++ cert).length = w_enc.length + cert.length := List.length_append
          omega
        rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by
            simp only [List.length_append, List.length_singleton] at hgt ⊢; omega)]

private theorem guessRegs_clear_eq (w_enc cert : List ℕ) (rem r3 r4 : ℕ) :
    let s₀ := guessRegs w_enc cert rem r3 r4
    let s₅ := ((((s₀.write 0 0).write 1 0).write 2 0).write 3 0).write 4 0
    s₅ = (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs := by
  funext i
  change (((((guessRegs w_enc cert rem r3 r4).write 0 0).write 1 0).write 2 0).write 3 0).write 4 0
    i = (Cslib.URM.Regs.ofInputs (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).read i
  rw [read_encode5]
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · simp [guessRegs, Cslib.URM.Regs.write]; omega
  · simp [guessRegs, Cslib.URM.Regs.write]
  · simp only [guessRegs, Cslib.URM.Regs.write, Function.update_apply,
      show i + 7 ≠ 0 by omega, show i + 7 ≠ 1 by omega, show i + 7 ≠ 2 by omega,
      show i + 7 ≠ 3 by omega, show i + 7 ≠ 4 by omega,
      show ¬(i + 7 < 5) by omega, ↓reduceIte, show i + 7 - 5 = i + 2 by omega]
    rfl

/-! ### Phase-by-Phase Execution of `guessCertPrefix` -/

private theorem phase1_setup_fwd (maxVal maxFactor : ℕ) (tail : NondetRAMProgram)
    (w_enc : List ℕ) {B : ℕ}
    (hBn : bitLength (6 + w_enc.length) ≤ B) :
    ∃ t ≤ 12 * B, NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      (State.init (Input.encode 5 w_enc)) t
      ⟨6, shiftRegs w_enc (w_enc.length + 1) 0⟩ := by
  let p := guessCertPrefix maxVal maxFactor ++ tail
  let r₀ := (State.init (Input.encode 5 w_enc)).regs
  have hr5 : r₀.read 5 = w_enc.length := by
    have := read_encode5 w_enc 5; simpa [r₀, State.init] using this
  let r₁ := r₀.write 0 1
  let r₂ := r₁.write 1 (w_enc.length + 1)
  let r₃ := r₂.write 2 5
  let r₄ := r₃.write 2 (5 + w_enc.length)
  let r₅ := r₄.write 3 6
  let r₆ := r₅.write 3 (6 + w_enc.length)
  have hs0 : NondetRAMStep p ⟨0, r₀⟩ (bitLength 1) ⟨1, r₁⟩ := .det (i := .const 0 1) rfl
  have hs1 : NondetRAMStep p ⟨1, r₁⟩ (bitLength w_enc.length + bitLength 1) ⟨2, r₂⟩ := by
    have h := det_step_at (p := p) (s := ⟨1, r₁⟩) (i := .add 1 5 0) rfl
    simpa [Instr.exec, logCost, r₁, r₂, hr5, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have hs2 : NondetRAMStep p ⟨2, r₂⟩ (bitLength 5) ⟨3, r₃⟩ := .det (i := .const 2 5) rfl
  have hs3 : NondetRAMStep p ⟨3, r₃⟩ (bitLength 5 + bitLength w_enc.length) ⟨4, r₄⟩ := by
    have h := det_step_at (p := p) (s := ⟨3, r₃⟩) (i := .add 2 2 5) rfl
    simpa [Instr.exec, logCost, r₃, r₄, r₂, r₁, hr5, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have hs4 : NondetRAMStep p ⟨4, r₄⟩ (bitLength 6) ⟨5, r₅⟩ := .det (i := .const 3 6) rfl
  have hs5 : NondetRAMStep p ⟨5, r₅⟩ (bitLength 6 + bitLength w_enc.length) ⟨6, r₆⟩ := by
    have h := det_step_at (p := p) (s := ⟨5, r₅⟩) (i := .add 3 3 5) rfl
    simpa [Instr.exec, logCost, r₅, r₆, r₄, r₃, r₂, r₁, hr5, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have hrun := NondetRAMRun.step hs0 (.step hs1 (.step hs2 (.step hs3 (.step hs4 hs5.toRun))))
  have hr6_eq : r₆ = shiftRegs w_enc (w_enc.length + 1) 0 := shiftRegs_init w_enc
  rw [hr6_eq] at hrun
  have h1 : bitLength 1 ≤ B := (bitLength_mono (by omega)).trans hBn
  have h5 : bitLength 5 ≤ B := (bitLength_mono (by omega)).trans hBn
  have h6 : bitLength 6 ≤ B := (bitLength_mono (by omega)).trans hBn
  have hn : bitLength w_enc.length ≤ B := (bitLength_mono (by omega)).trans hBn
  exact ⟨_, by omega, hrun⟩

private theorem phase1_loop_fwd (maxVal maxFactor : ℕ) (tail : NondetRAMProgram)
    (w_enc : List ℕ) (m v : ℕ) {B : ℕ}
    (hm : 1 ≤ m) (hB : 1 ≤ B)
    (hBm : bitLength (6 + m) ≤ B)
    (hBw : ∀ x ∈ w_enc, bitLength x ≤ B)
    (hBn : bitLength w_enc.length ≤ B) :
    ∃ v', ∃ t ≤ 12 * m * B, NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      ⟨6, shiftRegs w_enc m v⟩ t ⟨12, shiftRegs w_enc 0 v'⟩ := by
  let p := guessCertPrefix maxVal maxFactor ++ tail
  induction m generalizing v with
  | zero => omega
  | succ m ih =>
    let s₀ := shiftRegs w_enc (m + 1) v
    let v' := (w_enc.length :: w_enc).getD m 0
    let s₁ := s₀.write 4 v'
    let s₂ := s₁.write (6 + m) v'
    let s₃ := s₂.write 1 m
    let s₄ := s₃.write 2 (4 + m)
    let s₅ := s₄.write 3 (5 + m)
    have hr2 : s₀.read 2 = 5 + m := by change 4 + (m + 1) = 5 + m; omega
    have hr3 : s₀.read 3 = 6 + m := by change 5 + (m + 1) = 6 + m; omega
    have hr_src : s₀.read (5 + m) = v' := by
      rw [Nat.add_comm 5 m]
      change (if 6 + (m + 1) ≤ m + 5 then (w_enc.length :: w_enc).getD (m + 5 - 6) 0
        else (w_enc.length :: w_enc).getD m 0) = v'
      rw [ite_eq_right (by omega)]
    have hs6 : NondetRAMStep p ⟨6, s₀⟩ (bitLength (5 + m) + bitLength v') ⟨7, s₁⟩ := by
      have h := det_step_at (p := p) (s := ⟨6, s₀⟩) (i := .load 4 2) rfl
      simpa [Instr.exec, logCost, s₁, hr2, hr_src] using h
    have hs7 : NondetRAMStep p ⟨7, s₁⟩ (bitLength (6 + m) + bitLength v') ⟨8, s₂⟩ := by
      have h := det_step_at (p := p) (s := ⟨7, s₁⟩) (i := .store 3 4) rfl
      simpa [Instr.exec, logCost, s₁, s₂, hr3, Cslib.URM.Regs.write_read_self,
        Cslib.URM.Regs.write_read_of_ne] using h
    have hs8 : NondetRAMStep p ⟨8, s₂⟩ (bitLength (m + 1) + bitLength 1) ⟨9, s₃⟩ := by
      have h := det_step_at (p := p) (s := ⟨8, s₂⟩) (i := .sub 1 1 0) rfl
      have h21 : s₂.read 1 = m + 1 := by
        simp [s₂, s₁, s₀, shiftRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 1 ≠ 6 + m by omega]
      have h20 : s₂.read 0 = 1 := by
        simp [s₂, s₁, s₀, shiftRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 6 + m by omega]
      simpa [Instr.exec, logCost, s₃, h21, h20] using h
    have hs9 : NondetRAMStep p ⟨9, s₃⟩ (bitLength (5 + m) + bitLength 1) ⟨10, s₄⟩ := by
      have h := det_step_at (p := p) (s := ⟨9, s₃⟩) (i := .sub 2 2 0) rfl
      have h32 : s₃.read 2 = 5 + m := by
        simp [s₃, s₂, s₁, hr2, Cslib.URM.Regs.write_read_of_ne, show 2 ≠ 6 + m by omega]
      have h30 : s₃.read 0 = 1 := by
        simp [s₃, s₂, s₁, s₀, shiftRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 6 + m by omega]
      simpa [Instr.exec, logCost, s₄, h32, h30, show 5 + m - 1 = 4 + m by omega] using h
    have hs10 : NondetRAMStep p ⟨10, s₄⟩ (bitLength (6 + m) + bitLength 1) ⟨11, s₅⟩ := by
      have h := det_step_at (p := p) (s := ⟨10, s₄⟩) (i := .sub 3 3 0) rfl
      have h43 : s₄.read 3 = 6 + m := by
        simp [s₄, s₃, s₂, s₁, hr3, Cslib.URM.Regs.write_read_of_ne, show 3 ≠ 6 + m by omega]
      have h40 : s₄.read 0 = 1 := by
        simp [s₄, s₃, s₂, s₁, s₀, shiftRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 6 + m by omega]
      simpa [Instr.exec, logCost, s₅, h43, h40, show 6 + m - 1 = 5 + m by omega] using h
    have hs5_eq : s₅ = shiftRegs w_enc m v' := shiftRegs_round_eq w_enc m v
    have hbv' : bitLength v' ≤ B := by
      dsimp only [v']
      cases m with
      | zero => simpa using hBn
      | succ m' =>
        change bitLength (w_enc.getD m' 0) ≤ B
        by_cases hlt : m' < w_enc.length
        · rw [List.getD_eq_getElem _ _ hlt]
          exact hBw _ (List.getElem_mem hlt)
        · rw [List.getD_eq_default _ _ (by omega)]
          exact hB
    have h1B : bitLength 1 ≤ B := (bitLength_mono (by omega)).trans hBm
    have h5mB : bitLength (5 + m) ≤ B := (bitLength_mono (by omega)).trans hBm
    have h6mB : bitLength (6 + m) ≤ B := (bitLength_mono (by omega)).trans hBm
    have hm1B : bitLength (m + 1) ≤ B := (bitLength_mono (by omega)).trans hBm
    have hmB : bitLength m ≤ B := (bitLength_mono (by omega)).trans hBm
    cases m with
    | zero =>
      have hs11 : NondetRAMStep p ⟨11, s₅⟩ (bitLength 0) ⟨12, shiftRegs w_enc 0 v'⟩ := by
        have h := det_step_at (p := p) (s := ⟨11, s₅⟩) (i := .jpos 1 6) rfl
        have h51 : s₅.read 1 = 0 := by rw [hs5_eq]; rfl
        simp only [Instr.exec, logCost, h51] at h
        simpa [hs5_eq] using h
      have hrun := NondetRAMRun.step hs6 (.step hs7 (.step hs8 (.step hs9 (.step hs10 hs11.toRun))))
      exact ⟨v', _, by nlinarith, hrun⟩
    | succ m' =>
      have hs11 : NondetRAMStep p ⟨11, s₅⟩ (bitLength (m' + 1))
          ⟨6, shiftRegs w_enc (m' + 1) v'⟩ := by
        have h := det_step_at (p := p) (s := ⟨11, s₅⟩) (i := .jpos 1 6) rfl
        have h51 : s₅.read 1 = m' + 1 := by rw [hs5_eq]; rfl
        simp only [Instr.exec, logCost, h51] at h
        simpa [hs5_eq] using h
      have hround := NondetRAMRun.step hs6
        (.step hs7 (.step hs8 (.step hs9 (.step hs10 hs11.toRun))))
      obtain ⟨v'', t', ht', hrest⟩ := ih v' (by omega)
        ((bitLength_mono (by omega)).trans hBm)
      exact ⟨v'', _, by nlinarith, hround.trans hrest⟩

private theorem phase2_setup_fwd (maxVal maxFactor : ℕ) (tail : NondetRAMProgram)
    (w_enc : List ℕ) (v : ℕ) {B : ℕ}
    (hBn : bitLength (7 + w_enc.length) ≤ B)
    (hBf : bitLength maxFactor ≤ B) :
    ∃ t ≤ 14 * B, NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      ⟨12, shiftRegs w_enc 0 v⟩ t
      ⟨19, guessRegs w_enc [] ((w_enc.length + 1) * maxFactor) 5 v⟩ := by
  let p := guessCertPrefix maxVal maxFactor ++ tail
  let s₀ := shiftRegs w_enc 0 v
  let s₁ := s₀.write 0 1
  let s₂ := s₁.write 1 (w_enc.length + 1)
  let s₃ := s₂.write 2 maxFactor
  let s₄ := s₃.write 1 ((w_enc.length + 1) * maxFactor)
  let s₅ := s₄.write 2 7
  let s₆ := s₅.write 2 (7 + w_enc.length)
  let s₇ := s₆.write 5 (w_enc.length + 1)
  have hs06 : s₀.read 6 = w_enc.length := by rfl
  have h12 : NondetRAMStep p ⟨12, s₀⟩ (bitLength 1) ⟨13, s₁⟩ := .det (i := .const 0 1) rfl
  have h13 : NondetRAMStep p ⟨13, s₁⟩ (bitLength w_enc.length + bitLength 1) ⟨14, s₂⟩ := by
    have h := det_step_at (p := p) (s := ⟨13, s₁⟩) (i := .add 1 6 0) rfl
    simpa [Instr.exec, logCost, s₁, s₂, hs06, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have h14 : NondetRAMStep p ⟨14, s₂⟩ (bitLength maxFactor) ⟨15, s₃⟩ :=
    .det (i := .const 2 maxFactor) rfl
  have h15 : NondetRAMStep p ⟨15, s₃⟩ (bitLength (w_enc.length + 1) + bitLength maxFactor)
      ⟨16, s₄⟩ := by
    have h := det_step_at (p := p) (s := ⟨15, s₃⟩) (i := .mul 1 1 2) rfl
    simpa [Instr.exec, logCost, s₃, s₄, s₂, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have h16 : NondetRAMStep p ⟨16, s₄⟩ (bitLength 7) ⟨17, s₅⟩ := .det (i := .const 2 7) rfl
  have h17 : NondetRAMStep p ⟨17, s₅⟩ (bitLength 7 + bitLength w_enc.length) ⟨18, s₆⟩ := by
    have h := det_step_at (p := p) (s := ⟨17, s₅⟩) (i := .add 2 2 6) rfl
    simpa [Instr.exec, logCost, s₅, s₆, s₄, s₃, s₂, s₁, hs06, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have h18 : NondetRAMStep p ⟨18, s₆⟩ (bitLength w_enc.length + bitLength 1) ⟨19, s₇⟩ := by
    have h := det_step_at (p := p) (s := ⟨18, s₆⟩) (i := .add 5 6 0) rfl
    simpa [Instr.exec, logCost, s₆, s₇, s₅, s₄, s₃, s₂, s₁, hs06, Cslib.URM.Regs.write_read_self,
      Cslib.URM.Regs.write_read_of_ne] using h
  have hrun := NondetRAMRun.step h12
    (.step h13 (.step h14 (.step h15 (.step h16 (.step h17 h18.toRun)))))
  have hs7_eq : s₇ = guessRegs w_enc [] ((w_enc.length + 1) * maxFactor) 5 v :=
    guessRegs_init_eq w_enc maxFactor v
  rw [hs7_eq] at hrun
  have h1B : bitLength 1 ≤ B := (bitLength_mono (by omega)).trans hBn
  have h7B : bitLength 7 ≤ B := (bitLength_mono (by omega)).trans hBn
  have hnB : bitLength w_enc.length ≤ B := (bitLength_mono (by omega)).trans hBn
  have hn1B : bitLength (w_enc.length + 1) ≤ B := (bitLength_mono (by omega)).trans hBn
  exact ⟨_, by omega, hrun⟩

private theorem phase3_clear_fwd (maxVal maxFactor : ℕ) (tail : NondetRAMProgram)
    (w_enc cert : List ℕ) (rem r3 r4 : ℕ) :
    NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      ⟨27, guessRegs w_enc cert rem r3 r4⟩ 5
      ⟨32, (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs⟩ := by
  let p := guessCertPrefix maxVal maxFactor ++ tail
  let s₀ := guessRegs w_enc cert rem r3 r4
  have h27 : NondetRAMStep p ⟨27, s₀⟩ 1 ⟨28, s₀.write 0 0⟩ := .det (i := .const 0 0) rfl
  have h28 : NondetRAMStep p ⟨28, s₀.write 0 0⟩ 1 ⟨29, (s₀.write 0 0).write 1 0⟩ :=
    .det (i := .const 1 0) rfl
  have h29 : NondetRAMStep p ⟨29, (s₀.write 0 0).write 1 0⟩ 1
      ⟨30, ((s₀.write 0 0).write 1 0).write 2 0⟩ := .det (i := .const 2 0) rfl
  have h30 : NondetRAMStep p ⟨30, ((s₀.write 0 0).write 1 0).write 2 0⟩ 1
      ⟨31, (((s₀.write 0 0).write 1 0).write 2 0).write 3 0⟩ := .det (i := .const 3 0) rfl
  have h31 : NondetRAMStep p ⟨31, (((s₀.write 0 0).write 1 0).write 2 0).write 3 0⟩ 1
      ⟨32, ((((s₀.write 0 0).write 1 0).write 2 0).write 3 0).write 4 0⟩ :=
    .det (i := .const 4 0) rfl
  have hrun := NondetRAMRun.step h27 (.step h28 (.step h29 (.step h30 h31.toRun)))
  rw [guessRegs_clear_eq] at hrun
  exact hrun

private theorem phase2_loop_fwd (maxVal maxFactor : ℕ) (tail : NondetRAMProgram)
    (w_enc preCert restCert : List ℕ) (rem r3 r4 : ℕ) {B : ℕ}
    (hrem : 1 ≤ rem) (hlen : restCert.length ≤ rem)
    (hvals : ∀ v ∈ restCert, v ≤ maxVal)
    (hB : 1 ≤ B)
    (hBaddr : bitLength (7 + w_enc.length + preCert.length + restCert.length) ≤ B)
    (hBrem : bitLength rem ≤ B)
    (hBval : bitLength maxVal ≤ B) :
    ∃ rem' r3' r4', ∃ t ≤ 14 * (restCert.length + 1) * B,
      NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        ⟨19, guessRegs w_enc preCert rem r3 r4⟩ t
        ⟨27, guessRegs w_enc (preCert ++ restCert) rem' r3' r4'⟩ := by
  let p := guessCertPrefix maxVal maxFactor ++ tail
  induction restCert generalizing preCert rem r3 r4 with
  | nil =>
    let s₀ := guessRegs w_enc preCert rem r3 r4
    have h19 : NondetRAMStep p ⟨19, s₀⟩ (bitLength 1 + bitLength 1)
        ⟨20, s₀.write 3 1⟩ := .choose rfl le_rfl
    have h20 : NondetRAMStep p ⟨20, s₀.write 3 1⟩ (bitLength 1)
        ⟨27, s₀.write 3 1⟩ := by
      have h := det_step_at (p := p) (s := ⟨20, s₀.write 3 1⟩) (i := .jpos 3 27) rfl
      simpa [Instr.exec, logCost, Cslib.URM.Regs.write_read_self] using h
    have hs1_eq : s₀.write 3 1 = guessRegs w_enc preCert rem 1 r4 := by
      funext i
      rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rfl
    have hrun := NondetRAMRun.step h19 h20.toRun
    rw [hs1_eq] at hrun
    have h1B : bitLength 1 ≤ B := (bitLength_mono (by omega)).trans hBrem
    refine ⟨rem, 1, r4, _, ?_, by simpa using hrun⟩
    simp; nlinarith
  | cons v rest ih =>
    obtain ⟨rem', rfl⟩ := Nat.exists_eq_add_of_le' hrem
    have hv_le : v ≤ maxVal := hvals v List.mem_cons_self
    let s₀ := guessRegs w_enc preCert (rem' + 1) r3 r4
    let s₁ := s₀.write 3 0
    let s₂ := s₁.write 4 v
    let s₃ := s₂.write (7 + w_enc.length + preCert.length) v
    let s₄ := s₃.write 2 (7 + w_enc.length + preCert.length + 1)
    let s₅ := s₄.write 5 (1 + w_enc.length + preCert.length + 1)
    let s₆ := s₅.write 1 rem'
    have h19 : NondetRAMStep p ⟨19, s₀⟩ (bitLength 0 + bitLength 1) ⟨20, s₁⟩ :=
      .choose rfl (Nat.zero_le 1)
    have h20 : NondetRAMStep p ⟨20, s₁⟩ (bitLength 0) ⟨21, s₁⟩ := by
      have h := det_step_at (p := p) (s := ⟨20, s₁⟩) (i := .jpos 3 27) rfl
      simpa [Instr.exec, logCost, s₁, Cslib.URM.Regs.write_read_self] using h
    have h21 : NondetRAMStep p ⟨21, s₁⟩ (bitLength v + bitLength maxVal) ⟨22, s₂⟩ :=
      .choose rfl hv_le
    have h22 : NondetRAMStep p ⟨22, s₂⟩
        (bitLength (7 + w_enc.length + preCert.length) + bitLength v) ⟨23, s₃⟩ := by
      have h := det_step_at (p := p) (s := ⟨22, s₂⟩) (i := .store 2 4) rfl
      have h2_2 : s₂.read 2 = 7 + w_enc.length + preCert.length := by
        simp [s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write]
      have h2_4 : s₂.read 4 = v := by simp [s₂, Cslib.URM.Regs.write_read_self]
      simpa [Instr.exec, logCost, s₃, h2_2, h2_4] using h
    have h23 : NondetRAMStep p ⟨23, s₃⟩
        (bitLength (7 + w_enc.length + preCert.length) + bitLength 1) ⟨24, s₄⟩ := by
      have h := det_step_at (p := p) (s := ⟨23, s₃⟩) (i := .add 2 2 0) rfl
      have h32 : s₃.read 2 = 7 + w_enc.length + preCert.length := by
        simp [s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 2 ≠ 7 + w_enc.length + preCert.length by omega]
      have h30 : s₃.read 0 = 1 := by
        simp [s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 7 + w_enc.length + preCert.length by omega]
      simpa [Instr.exec, logCost, s₄, h32, h30] using h
    have h24 : NondetRAMStep p ⟨24, s₄⟩
        (bitLength (1 + w_enc.length + preCert.length) + bitLength 1) ⟨25, s₅⟩ := by
      have h := det_step_at (p := p) (s := ⟨24, s₄⟩) (i := .add 5 5 0) rfl
      have h45 : s₄.read 5 = 1 + w_enc.length + preCert.length := by
        simp [s₄, s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 5 ≠ 7 + w_enc.length + preCert.length by omega]
      have h40 : s₄.read 0 = 1 := by
        simp [s₄, s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 7 + w_enc.length + preCert.length by omega]
      simpa [Instr.exec, logCost, s₅, h45, h40] using h
    have h25 : NondetRAMStep p ⟨25, s₅⟩
        (bitLength (rem' + 1) + bitLength 1) ⟨26, s₆⟩ := by
      have h := det_step_at (p := p) (s := ⟨25, s₅⟩) (i := .sub 1 1 0) rfl
      have h51 : s₅.read 1 = rem' + 1 := by
        simp [s₅, s₄, s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 1 ≠ 7 + w_enc.length + preCert.length by omega]
      have h50 : s₅.read 0 = 1 := by
        simp [s₅, s₄, s₃, s₂, s₁, s₀, guessRegs, Cslib.URM.Regs.read, Cslib.URM.Regs.write,
          show 0 ≠ 7 + w_enc.length + preCert.length by omega]
      simpa [Instr.exec, logCost, s₆, h51, h50] using h
    have hs6_eq : s₆ = guessRegs w_enc (preCert ++ [v]) rem' 0 v :=
      guessRegs_step_eq w_enc preCert rem' r3 r4 v
    have h1B : bitLength 1 ≤ B := (bitLength_mono (by omega)).trans hBrem
    have hvB : bitLength v ≤ B := (bitLength_mono hv_le).trans hBval
    have haddrB : bitLength (7 + w_enc.length + preCert.length) ≤ B :=
      (bitLength_mono (by omega)).trans hBaddr
    have hlenB : bitLength (1 + w_enc.length + preCert.length) ≤ B :=
      (bitLength_mono (by omega)).trans hBaddr
    have hrem'B : bitLength rem' ≤ B := (bitLength_mono (by omega)).trans hBrem
    cases rem' with
    | zero =>
      have hrest_nil : rest = [] := by
        simp only [List.length_cons] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest_nil
      have h26 : NondetRAMStep p ⟨26, s₆⟩ (bitLength 0)
          ⟨27, guessRegs w_enc (preCert ++ [v]) 0 0 v⟩ := by
        have h := det_step_at (p := p) (s := ⟨26, s₆⟩) (i := .jpos 1 19) rfl
        have h61 : s₆.read 1 = 0 := by rw [hs6_eq]; rfl
        simp only [Instr.exec, logCost, h61] at h
        simpa [hs6_eq] using h
      have hrun := NondetRAMRun.step h19
        (.step h20 (.step h21 (.step h22 (.step h23 (.step h24 (.step h25 h26.toRun))))))
      refine ⟨0, 0, v, _, ?_, by simpa using hrun⟩
      simp; nlinarith
    | succ rem'' =>
      have h26 : NondetRAMStep p ⟨26, s₆⟩ (bitLength (rem'' + 1))
          ⟨19, guessRegs w_enc (preCert ++ [v]) (rem'' + 1) 0 v⟩ := by
        have h := det_step_at (p := p) (s := ⟨26, s₆⟩) (i := .jpos 1 19) rfl
        have h61 : s₆.read 1 = rem'' + 1 := by rw [hs6_eq]; rfl
        simp only [Instr.exec, logCost, h61] at h
        simpa [hs6_eq] using h
      have hstep := NondetRAMRun.step h19
        (.step h20 (.step h21 (.step h22 (.step h23 (.step h24 (.step h25 h26.toRun))))))
      have haddr' : bitLength (7 + w_enc.length + (preCert ++ [v]).length + rest.length) ≤ B :=
        (bitLength_mono (by simp; omega)).trans hBaddr
      obtain ⟨rem_f, r3_f, r4_f, t_rest, ht_rest, hrest_run⟩ :=
        ih (preCert ++ [v]) (rem'' + 1) 0 v (by omega) (by simp at hlen; omega)
          (fun u hu => hvals u (List.mem_cons_of_mem v hu)) haddr' hrem'B
      refine ⟨rem_f, r3_f, r4_f, _, ?_, by simpa [List.append_assoc] using hstep.trans hrest_run⟩
      simp; nlinarith

/-- Forward correctness and `O((n + 1) * B)` logarithmic cost of `guessCertPrefix`: for any
certificate `cert` of length `≤ (w_enc.length + 1) * maxFactor` with entries `≤ maxVal`,
`guessCertPrefix` reaches `pc = 32` with the exact initial register state of
`Input.encode 5 (w_enc.length :: (w_enc ++ cert))`. -/
theorem nondetRAMRun_guessCertPrefix_fwd {maxVal maxFactor : ℕ} (hF : 1 ≤ maxFactor)
    (tail : NondetRAMProgram) (w_enc cert : List ℕ)
    (hlen : cert.length ≤ (w_enc.length + 1) * maxFactor)
    (hvals : ∀ v ∈ cert, v ≤ maxVal) {B : ℕ}
    (hB : 1 ≤ B)
    (hBtot : bitLength (7 + w_enc.length + (w_enc.length + 1) * maxFactor) ≤ B)
    (hBval : bitLength maxVal ≤ B)
    (hBw : ∀ x ∈ w_enc, bitLength x ≤ B) :
    ∃ t ≤ (14 * (maxFactor + 2) + 31) * (w_enc.length + 1) * B,
      NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        (State.init (Input.encode 5 w_enc)) t
        ⟨32, (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs⟩ := by
  have hBn : bitLength (7 + w_enc.length) ≤ B := (bitLength_mono (by omega)).trans hBtot
  have hBf : bitLength maxFactor ≤ B := by
    refine (bitLength_mono ?_).trans hBtot
    have : 1 * maxFactor ≤ (w_enc.length + 1) * maxFactor := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨t1, ht1, hr1⟩ := phase1_setup_fwd maxVal maxFactor tail w_enc
    ((bitLength_mono (by omega)).trans hBn)
  obtain ⟨v', t2, ht2, hr2⟩ := phase1_loop_fwd maxVal maxFactor tail w_enc (w_enc.length + 1) 0
    (by omega) hB ((bitLength_mono (by omega)).trans hBtot) hBw
    ((bitLength_mono (by omega)).trans hBn)
  obtain ⟨t3, ht3, hr3⟩ := phase2_setup_fwd maxVal maxFactor tail w_enc v' hBn hBf
  have hrem_pos : 1 ≤ (w_enc.length + 1) * maxFactor := by
    have : 1 * 1 ≤ (w_enc.length + 1) * maxFactor := Nat.mul_le_mul (by omega) hF
    omega
  obtain ⟨rem', r3', r4', t4, ht4, hr4⟩ :=
    phase2_loop_fwd maxVal maxFactor tail w_enc [] cert ((w_enc.length + 1) * maxFactor) 5 v'
      hrem_pos hlen hvals hB
      ((bitLength_mono (by simp; omega)).trans hBtot)
      ((bitLength_mono (by omega)).trans hBtot) hBval
  have hr5 := phase3_clear_fwd maxVal maxFactor tail w_enc cert rem' r3' r4'
  have htot_run := (((hr1.trans hr2).trans hr3).trans (by simpa using hr4)).trans hr5
  refine ⟨_, ?_, htot_run⟩
  have h4' : t4 ≤ 14 * ((w_enc.length + 1) * maxFactor + 1) * B := by
    have : (cert.length + 1) * B ≤ ((w_enc.length + 1) * maxFactor + 1) * B :=
      Nat.mul_le_mul_right B (by omega)
    nlinarith
  nlinarith

/-! ### Backward (Soundness) Correspondence for `guessCertPrefix` -/

private theorem phase3_clear_bwd {maxVal maxFactor : ℕ} {tail : NondetRAMProgram}
    {w_enc cert : List ℕ} {rem r3 r4 t : ℕ} {s_fin : State}
    (hrun : NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      ⟨27, guessRegs w_enc cert rem r3 r4⟩ t s_fin)
    (hfin : 32 ≤ s_fin.pc) :
    ∃ t', NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      ⟨32, (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs⟩ t' s_fin := by
  let s₀ := guessRegs w_enc cert rem r3 r4
  cases hrun with
  | refl => simp at hfin
  | step h27 hrun =>
    have e27 := det_step_unique (i := .const 0 0) rfl h27; subst e27
    cases hrun with
    | refl => simp [Instr.exec] at hfin
    | step h28 hrun =>
      have e28 := det_step_unique (i := .const 1 0) rfl h28; subst e28
      cases hrun with
      | refl => simp [Instr.exec] at hfin
      | step h29 hrun =>
        have e29 := det_step_unique (i := .const 2 0) rfl h29; subst e29
        cases hrun with
        | refl => simp [Instr.exec] at hfin
        | step h30 hrun =>
          have e30 := det_step_unique (i := .const 3 0) rfl h30; subst e30
          cases hrun with
          | refl => simp [Instr.exec] at hfin
          | step h31 hrun =>
            have e31 := det_step_unique (i := .const 4 0) rfl h31; subst e31
            exact ⟨_, by simpa [Instr.exec, guessRegs_clear_eq] using hrun⟩

private theorem phase2_loop_bwd {maxVal maxFactor : ℕ} {tail : NondetRAMProgram}
    {w_enc : List ℕ} {rem : ℕ} :
    ∀ {preCert : List ℕ} {r3 r4 t : ℕ} {s_fin : State},
      1 ≤ rem →
      (∀ v ∈ preCert, v ≤ maxVal) →
      NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        ⟨19, guessRegs w_enc preCert rem r3 r4⟩ t s_fin →
      32 ≤ s_fin.pc →
      ∃ cert : List ℕ,
        cert.length ≤ preCert.length + rem ∧
        (∀ v ∈ cert, v ≤ maxVal) ∧
        ∃ t', NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
          ⟨32, (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs⟩ t' s_fin := by
  induction rem with
  | zero => intro _ _ _ _ _ h; omega
  | succ rem ih =>
    intro preCert r3 r4 t s_fin _ hpre hrun hfin
    cases hrun with
    | refl => simp at hfin
    | step h19 hrun =>
      cases h19 with
      | det hi => simp [guessCertPrefix] at hi
      | @choose d bound b hi hb =>
        change (guessCertPrefix maxVal maxFactor ++ tail)[19]? = _ at hi
        rw [getElem?_prefix_lt (by rw [length_guessCertPrefix]; decide)] at hi
        simp only [guessCertPrefix, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, NondetRAMInstr.choose.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        cases hrun with
        | refl => simp at hfin
        | step h20 hrun =>
          have e20 := det_step_unique (i := .jpos 3 27) rfl h20; subst e20
          by_cases hb0 : b = 0
          · subst hb0
            have hpc21 : (Instr.jpos 3 27).exec
                ⟨20, (guessRegs w_enc preCert (rem + 1) r3 r4).write 3 0⟩ =
                ⟨21, (guessRegs w_enc preCert (rem + 1) r3 r4).write 3 0⟩ := by
              simp [Instr.exec, Cslib.URM.Regs.write_read_self]
            rw [hpc21] at hrun
            cases hrun with
            | refl => simp at hfin
            | step h21 hrun =>
              cases h21 with
              | det hi21 => simp [guessCertPrefix] at hi21
              | @choose d2 b2 v hi21 hv =>
                change (guessCertPrefix maxVal maxFactor ++ tail)[21]? = _ at hi21
                rw [getElem?_prefix_lt (by rw [length_guessCertPrefix]; decide)] at hi21
                simp only [guessCertPrefix, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, NondetRAMInstr.choose.injEq] at hi21
                obtain ⟨rfl, rfl⟩ := hi21
                cases hrun with
                | refl => simp at hfin
                | step h22 hrun =>
                  have e22 := det_step_unique (i := .store 2 4) rfl h22; subst e22
                  cases hrun with
                  | refl => simp [Instr.exec] at hfin
                  | step h23 hrun =>
                    have e23 := det_step_unique (i := .add 2 2 0) rfl h23; subst e23
                    cases hrun with
                    | refl => simp [Instr.exec] at hfin
                    | step h24 hrun =>
                      have e24 := det_step_unique (i := .add 5 5 0) rfl h24; subst e24
                      cases hrun with
                      | refl => simp [Instr.exec] at hfin
                      | step h25 hrun =>
                        have e25 := det_step_unique (i := .sub 1 1 0) rfl h25; subst e25
                        have hs26 : ((Instr.sub 1 1 0).exec
                            ((Instr.add 5 5 0).exec ((Instr.add 2 2 0).exec ((Instr.store 2 4).exec
                              ⟨22, ((guessRegs w_enc preCert (rem + 1) r3 r4).write 3 0).write
                                4 v⟩)))) =
                            ⟨26, guessRegs w_enc (preCert ++ [v]) rem 0 v⟩ := by
                          ext1
                          · rfl
                          · have hr0 : (guessRegs w_enc preCert (rem + 1) r3 r4).read 0 = 1 := rfl
                            have hr1 : (guessRegs w_enc preCert (rem + 1) r3 r4).read 1 =
                                rem + 1 := rfl
                            have hr2 : (guessRegs w_enc preCert (rem + 1) r3 r4).read 2 =
                                7 + w_enc.length + preCert.length := rfl
                            have hr5 : (guessRegs w_enc preCert (rem + 1) r3 r4).read 5 =
                                1 + w_enc.length + preCert.length := rfl
                            simpa [Instr.exec, hr0, hr1, hr2, hr5, Cslib.URM.Regs.write_read_self,
                              Cslib.URM.Regs.write_read_of_ne,
                              show 0 ≠ 7 + w_enc.length + preCert.length by omega,
                              show 1 ≠ 7 + w_enc.length + preCert.length by omega,
                              show 2 ≠ 7 + w_enc.length + preCert.length by omega,
                              show 5 ≠ 7 + w_enc.length + preCert.length by omega] using
                              guessRegs_step_eq w_enc preCert rem r3 r4 v
                        rw [hs26] at hrun
                        cases hrun with
                        | refl => simp at hfin
                        | step h26 hrun =>
                          have e26 := det_step_unique (i := .jpos 1 19) rfl h26; subst e26
                          have hpre' : ∀ u ∈ preCert ++ [v], u ≤ maxVal := by
                            intro u hu
                            rcases List.mem_append.mp hu with hu | hu
                            · exact hpre u hu
                            · rw [List.mem_singleton.mp hu]; exact hv
                          cases rem with
                          | zero =>
                            have hpc27 : (Instr.jpos 1 19).exec
                                ⟨26, guessRegs w_enc (preCert ++ [v]) 0 0 v⟩ =
                                ⟨27, guessRegs w_enc (preCert ++ [v]) 0 0 v⟩ := by
                              simp [Instr.exec, guessRegs, Cslib.URM.Regs.read]
                            rw [hpc27] at hrun
                            obtain ⟨t', ht'⟩ := phase3_clear_bwd hrun hfin
                            exact ⟨preCert ++ [v], by simp, hpre', t', ht'⟩
                          | succ rem' =>
                            have hpc19 : (Instr.jpos 1 19).exec
                                ⟨26, guessRegs w_enc (preCert ++ [v]) (rem' + 1) 0 v⟩ =
                                ⟨19, guessRegs w_enc (preCert ++ [v]) (rem' + 1) 0 v⟩ := by
                              simp [Instr.exec, guessRegs, Cslib.URM.Regs.read]
                            rw [hpc19] at hrun
                            obtain ⟨cert, hclen, hcvals, t', ht'⟩ := ih (by omega) hpre' hrun hfin
                            exact ⟨cert, by simp at hclen; omega, hcvals, t', ht'⟩
          · have hbpos : 0 < b := by omega
            have hpc27 : (Instr.jpos 3 27).exec
                ⟨20, (guessRegs w_enc preCert (rem + 1) r3 r4).write 3 b⟩ =
                ⟨27, guessRegs w_enc preCert (rem + 1) b r4⟩ := by
              ext1
              · simp [Instr.exec, Cslib.URM.Regs.write_read_self, hbpos]
              · funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rfl
            rw [hpc27] at hrun
            obtain ⟨t', ht'⟩ := phase3_clear_bwd hrun hfin
            exact ⟨preCert, by omega, hpre, t', ht'⟩

private theorem phase1_loop_bwd {maxVal maxFactor : ℕ} {tail : NondetRAMProgram}
    {w_enc : List ℕ} {m : ℕ} :
    ∀ {v t : ℕ} {s_fin : State},
      1 ≤ m →
      NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        ⟨6, shiftRegs w_enc m v⟩ t s_fin →
      32 ≤ s_fin.pc →
      ∃ v' t', NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        ⟨12, shiftRegs w_enc 0 v'⟩ t' s_fin := by
  induction m with
  | zero => intro _ _ _ h; omega
  | succ m ih =>
    intro v t s_fin _ hrun hfin
    cases hrun with
    | refl => simp at hfin
    | step h6 hrun =>
      have e6 := det_step_unique (i := .load 4 2) rfl h6; subst e6
      cases hrun with
      | refl => simp [Instr.exec] at hfin
      | step h7 hrun =>
        have e7 := det_step_unique (i := .store 3 4) rfl h7; subst e7
        cases hrun with
        | refl => simp [Instr.exec] at hfin
        | step h8 hrun =>
          have e8 := det_step_unique (i := .sub 1 1 0) rfl h8; subst e8
          cases hrun with
          | refl => simp [Instr.exec] at hfin
          | step h9 hrun =>
            have e9 := det_step_unique (i := .sub 2 2 0) rfl h9; subst e9
            cases hrun with
            | refl => simp [Instr.exec] at hfin
            | step h10 hrun =>
              have e10 := det_step_unique (i := .sub 3 3 0) rfl h10; subst e10
              have hs11 : ((Instr.sub 3 3 0).exec ((Instr.sub 2 2 0).exec ((Instr.sub 1 1 0).exec
                  ((Instr.store 3 4).exec
                    ((Instr.load 4 2).exec ⟨6, shiftRegs w_enc (m + 1) v⟩))))) =
                  ⟨11, shiftRegs w_enc m ((w_enc.length :: w_enc).getD m 0)⟩ := by
                ext1
                · rfl
                · have hsrc : (shiftRegs w_enc (m + 1) v).read (5 + m) =
                      (w_enc.length :: w_enc).getD m 0 := by
                    rw [Nat.add_comm 5 m]
                    change (if 6 + (m + 1) ≤ m + 5 then (w_enc.length :: w_enc).getD (m + 5 - 6) 0
                      else (w_enc.length :: w_enc).getD m 0) = _
                    rw [ite_eq_right (by omega)]
                  have hr0 : (shiftRegs w_enc (m + 1) v).read 0 = 1 := rfl
                  have hr1 : (shiftRegs w_enc (m + 1) v).read 1 = m + 1 := rfl
                  have hr2 : (shiftRegs w_enc (m + 1) v).read 2 = 5 + m := by
                    change 4 + (m + 1) = 5 + m; omega
                  have hr3 : (shiftRegs w_enc (m + 1) v).read 3 = 6 + m := by
                    change 5 + (m + 1) = 6 + m; omega
                  simpa [Instr.exec, hr0, hr1, hr2, hr3, hsrc, Cslib.URM.Regs.write_read_self,
                    Cslib.URM.Regs.write_read_of_ne, show 0 ≠ 6 + m by omega,
                    show 1 ≠ 6 + m by omega, show 2 ≠ 6 + m by omega,
                    show 3 ≠ 6 + m by omega,
                    show 5 + m - 1 = 4 + m by omega, show 6 + m - 1 = 5 + m by omega] using
                    shiftRegs_round_eq w_enc m v
              rw [hs11] at hrun
              cases hrun with
              | refl => simp at hfin
              | step h11 hrun =>
                have e11 := det_step_unique (i := .jpos 1 6) rfl h11; subst e11
                cases m with
                | zero =>
                  have hpc12 : (Instr.jpos 1 6).exec
                      ⟨11, shiftRegs w_enc 0 ((w_enc.length :: w_enc).getD 0 0)⟩ =
                      ⟨12, shiftRegs w_enc 0 ((w_enc.length :: w_enc).getD 0 0)⟩ := by
                    simp [Instr.exec, shiftRegs, Cslib.URM.Regs.read]
                  rw [hpc12] at hrun
                  exact ⟨_, _, hrun⟩
                | succ m' =>
                  have hpc6 : (Instr.jpos 1 6).exec
                      ⟨11, shiftRegs w_enc (m' + 1) ((w_enc.length :: w_enc).getD (m' + 1) 0)⟩ =
                      ⟨6, shiftRegs w_enc (m' + 1) ((w_enc.length :: w_enc).getD (m' + 1) 0)⟩ := by
                    simp [Instr.exec, shiftRegs, Cslib.URM.Regs.read]
                  rw [hpc6] at hrun
                  exact ih (by omega) hrun hfin

/-- Backward (soundness) theorem for `guessCertPrefix`: any run starting from `Input.encode 5 w_enc`
that reaches `pc ≥ 32` must pass through `pc = 32` holding `Input.encode 5 (w_enc.length ::
(w_enc ++ cert))` for some bounded certificate `cert`. -/
theorem nondetRAMRun_guessCertPrefix_bwd {maxVal maxFactor : ℕ} (hF : 1 ≤ maxFactor)
    {tail : NondetRAMProgram} {w_enc : List ℕ} {t : ℕ} {s_fin : State}
    (hrun : NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
      (State.init (Input.encode 5 w_enc)) t s_fin)
    (hfin : 32 ≤ s_fin.pc) :
    ∃ cert : List ℕ,
      cert.length ≤ (w_enc.length + 1) * maxFactor ∧
      (∀ v ∈ cert, v ≤ maxVal) ∧
      ∃ t', NondetRAMRun (guessCertPrefix maxVal maxFactor ++ tail)
        ⟨32, (State.init (Input.encode 5 (w_enc.length :: (w_enc ++ cert)))).regs⟩ t' s_fin := by
  have hr5 : (State.init (Input.encode 5 w_enc)).regs.read 5 = w_enc.length := by
    have := read_encode5 w_enc 5; simpa [State.init] using this
  -- Step deterministically through pc 0..5.
  cases hrun with
  | refl => simp [State.init] at hfin
  | step h0 hrun =>
    have e0 := det_step_unique (i := .const 0 1) rfl h0; subst e0
    cases hrun with
    | refl => simp [Instr.exec] at hfin
    | step h1 hrun =>
      have e1 := det_step_unique (i := .add 1 5 0) rfl h1; subst e1
      cases hrun with
      | refl => simp [Instr.exec] at hfin
      | step h2 hrun =>
        have e2 := det_step_unique (i := .const 2 5) rfl h2; subst e2
        cases hrun with
        | refl => simp [Instr.exec] at hfin
        | step h3 hrun =>
          have e3 := det_step_unique (i := .add 2 2 5) rfl h3; subst e3
          cases hrun with
          | refl => simp [Instr.exec] at hfin
          | step h4 hrun =>
            have e4 := det_step_unique (i := .const 3 6) rfl h4; subst e4
            cases hrun with
            | refl => simp [Instr.exec] at hfin
            | step h5 hrun =>
              have e5 := det_step_unique (i := .add 3 3 5) rfl h5; subst e5
              have hs6 : ((Instr.add 3 3 5).exec ((Instr.const 3 6).exec ((Instr.add 2 2 5).exec
                  ((Instr.const 2 5).exec ((Instr.add 1 5 0).exec ((Instr.const 0 1).exec
                    (State.init (Input.encode 5 w_enc)))))))) =
                  ⟨6, shiftRegs w_enc (w_enc.length + 1) 0⟩ := by
                ext1
                · rfl
                · simpa [Instr.exec, hr5, Cslib.URM.Regs.write_read_self,
                    Cslib.URM.Regs.write_read_of_ne] using shiftRegs_init w_enc
              rw [hs6] at hrun
              obtain ⟨v', t1, hrun⟩ := phase1_loop_bwd (by omega) hrun hfin
              -- Step deterministically through pc 12..18.
              cases hrun with
              | refl => simp at hfin
              | step h12 hrun =>
                have e12 := det_step_unique (i := .const 0 1) rfl h12; subst e12
                cases hrun with
                | refl => simp [Instr.exec] at hfin
                | step h13 hrun =>
                  have e13 := det_step_unique (i := .add 1 6 0) rfl h13; subst e13
                  cases hrun with
                  | refl => simp [Instr.exec] at hfin
                  | step h14 hrun =>
                    have e14 := det_step_unique (i := .const 2 maxFactor) rfl h14; subst e14
                    cases hrun with
                    | refl => simp [Instr.exec] at hfin
                    | step h15 hrun =>
                      have e15 := det_step_unique (i := .mul 1 1 2) rfl h15; subst e15
                      cases hrun with
                      | refl => simp [Instr.exec] at hfin
                      | step h16 hrun =>
                        have e16 := det_step_unique (i := .const 2 7) rfl h16; subst e16
                        cases hrun with
                        | refl => simp [Instr.exec] at hfin
                        | step h17 hrun =>
                          have e17 := det_step_unique (i := .add 2 2 6) rfl h17; subst e17
                          cases hrun with
                          | refl => simp [Instr.exec] at hfin
                          | step h18 hrun =>
                            have e18 := det_step_unique (i := .add 5 6 0) rfl h18; subst e18
                            have hs19 : ((Instr.add 5 6 0).exec ((Instr.add 2 2 6).exec
                                ((Instr.const 2 7).exec ((Instr.mul 1 1 2).exec
                                  ((Instr.const 2 maxFactor).exec ((Instr.add 1 6 0).exec
                                    ((Instr.const 0 1).exec ⟨12, shiftRegs w_enc 0 v'⟩))))))) =
                                ⟨19, guessRegs w_enc [] ((w_enc.length + 1) * maxFactor) 5 v'⟩ := by
                              ext1
                              · rfl
                              · have h6 : (shiftRegs w_enc 0 v').read 6 = w_enc.length := by rfl
                                simpa [Instr.exec, h6, Cslib.URM.Regs.write_read_self,
                                  Cslib.URM.Regs.write_read_of_ne] using
                                  guessRegs_init_eq w_enc maxFactor v'
                            rw [hs19] at hrun
                            have hrem : 1 ≤ (w_enc.length + 1) * maxFactor := by
                              have : 1 * 1 ≤ (w_enc.length + 1) * maxFactor :=
                                Nat.mul_le_mul (by omega) hF
                              omega
                            obtain ⟨cert, hlen, hvals, t', ht'⟩ :=
                              phase2_loop_bwd hrem (by simp) hrun hfin
                            exact ⟨cert, by simpa using hlen, hvals, t', ht'⟩

end Papers.arxiv_2208_14729
