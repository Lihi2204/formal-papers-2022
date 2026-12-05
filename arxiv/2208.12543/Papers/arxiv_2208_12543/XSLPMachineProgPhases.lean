module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2208_12543.XSLPMachineProgCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tape-Manipulation Phases for `compileAROSM`

Deterministic `DetSteps` lemmas for rewinding `tOut`, clearing `tReg`, copying halt indices,
skipping/copying framed registers, clearing `tOut` & rewinding `tReg`, and reading command tags.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM

public section

/-! ### Tape-manipulation deterministic phases (`rewOut`, `clrReg`, `copyIdx`, `skipFrame`,
`copyFrame`, `clrOut`, `rewReg`) -/

/-- Rewind `tOut` from `out.length` back to `0` (`out.length ≥ 1`). -/
noncomputable def detSteps_rewOut {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (reg input out stk : List Bool) {S : ℕ}
    (hout_pos : 1 ≤ out.length) (hS : max 1 out.length ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .rewOutStart) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 (out.length : ℤ) stk)
      (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 0 stk) := by
  refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
  have h0 : (compileAROSM tm).stepDet .rewOutStart
      (stdCfg input (some .rewOutStart) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 (out.length : ℤ) stk) =
      stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
        0 1 ((out.length - 1 : ℕ) : ℤ) stk := by
    have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
      (st := some .rewOutStart) (t0 := fun _ => none) (t1 := tapeAt 1 (frame reg))
      (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := (out.length : ℤ)) (stk := stk)
      (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, -1)) (out := none) (st' := some .rewOut)
    have hp : (out.length : ℤ) + (-1 : ℤ) = ((out.length - 1 : ℕ) : ℤ) := by omega
    simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
      compileAROSM_trDet, hp] using hstep
  rw [h0]
  have hwalk : ∀ (m : ℕ), m < out.length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
          0 1 (m : ℤ) stk)
        (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
          0 1 0 stk) := by
    intro m
    induction m with
    | zero =>
      intro hlt
      simp only [Nat.cast_zero]
      have hw : tapeAt 0 out (0 : ℤ) = some out[0] := by simpa using tapeAt_get 0 out hlt
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw]) ?_
      have hs1 : (compileAROSM tm).stepDet .rewOut
          (stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 0 stk) =
          stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 (-1 : ℤ) stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .rewOut) (t0 := fun _ => none) (t1 := tapeAt 1 (frame reg))
            (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 0) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, -1)) (out := none)
            (st' := some .rewOut))
      rw [hs1]
      have hw' : tapeAt 0 out (-1 : ℤ) = none := by simpa using tapeAt_before 0 out
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw']) ?_
      have hs2 : (compileAROSM tm).stepDet .rewOut
          (stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 (-1 : ℤ) stk) =
          stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 0 stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw'] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .rewOut) (t0 := fun _ => none) (t1 := tapeAt 1 (frame reg))
            (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := -1) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
            (st' := some .clrRegGoR))
      rw [hs2]
      exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | succ m ih =>
      intro hlt
      simp only [Nat.cast_add, Nat.cast_one]
      have hw : tapeAt 0 out ((m : ℤ) + 1) = some out[m + 1] := by
        simpa [Nat.cast_add, Nat.cast_one] using tapeAt_get 0 out hlt
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw]) ?_
      have hs1 : (compileAROSM tm).stepDet .rewOut
          (stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 ((m : ℤ) + 1) stk) =
          stdCfg input (some .rewOut) (fun _ => none) (tapeAt 1 (frame reg)) (tapeAt 0 out)
            0 1 (m : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .rewOut) (t0 := fun _ => none) (t1 := tapeAt 1 (frame reg))
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := (m : ℤ) + 1) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, -1)) (out := none) (st' := some .rewOut)
        have hp : ((m : ℤ) + 1) + (-1 : ℤ) = (m : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
      rw [hs1]
      exact ih (by omega)
  exact hwalk (out.length - 1) (by omega)

/-- Erase `tReg` (`tapeAt 1 w`, `w ≠ []`) completely to blank and leave `pos1 = 1`. -/
noncomputable def detSteps_clrReg {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input w out stk : List Bool) {S : ℕ}
    (hw_pos : 1 ≤ w.length) (hS : w.length + 1 ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out) 0 1 0 stk)
      (stdCfg input (some .readTag0) (fun _ => none) (fun _ => none) (tapeAt 0 out) 0 1 0 stk) := by
  have hgoR : ∀ (rem : ℕ), rem ≤ w.length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
          0 (1 + ((w.length - rem : ℕ) : ℤ)) 0 stk)
        (stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
          0 (w.length : ℤ) 0 stk) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hw : tapeAt 1 w (1 + (w.length : ℤ)) = none := tapeAt_after 1 w
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw]) ?_
      have hs : (compileAROSM tm).stepDet .clrRegGoR
          (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
            0 (1 + (w.length : ℤ)) 0 stk) =
          stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
            0 (w.length : ℤ) 0 stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrRegGoR) (t0 := fun _ => none) (t1 := tapeAt 1 w) (t2 := tapeAt 0 out)
          (p0 := 0) (p1 := 1 + (w.length : ℤ)) (p2 := 0) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, -1)) (a2 := (none, 0)) (out := none)
          (st' := some .clrRegGoL)
        have hp : (1 + (w.length : ℤ)) + (-1 : ℤ) = (w.length : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | succ rem ih =>
      intro hle
      have hidx : w.length - (rem + 1) < w.length := by omega
      have hw : tapeAt 1 w (1 + ((w.length - (rem + 1) : ℕ) : ℤ)) =
          some w[w.length - (rem + 1)] := tapeAt_get 1 w hidx
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw]) ?_
      have hs : (compileAROSM tm).stepDet .clrRegGoR
          (stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
            0 (1 + ((w.length - (rem + 1) : ℕ) : ℤ)) 0 stk) =
          stdCfg input (some .clrRegGoR) (fun _ => none) (tapeAt 1 w) (tapeAt 0 out)
            0 (1 + ((w.length - rem : ℕ) : ℤ)) 0 stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrRegGoR) (t0 := fun _ => none) (t1 := tapeAt 1 w) (t2 := tapeAt 0 out)
          (p0 := 0) (p1 := 1 + ((w.length - (rem + 1) : ℕ) : ℤ)) (p2 := 0) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 1)) (a2 := (none, 0)) (out := none)
          (st' := some .clrRegGoR)
        have hp : (1 + ((w.length - (rem + 1) : ℕ) : ℤ)) + (1 : ℤ) =
            1 + ((w.length - rem : ℕ) : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
      rw [hs]; exact ih (by omega)
  have hgoL : ∀ (u : List Bool), u.length ≤ w.length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 u) (tapeAt 0 out)
          0 (u.length : ℤ) 0 stk)
        (stdCfg input (some .readTag0) (fun _ => none) (fun _ => none) (tapeAt 0 out)
          0 1 0 stk) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.length_nil, Nat.cast_zero]
      have hw : tapeAt 1 [] (0 : ℤ) = none := by simp [tapeAt_nil]
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_inputPos, stdCfg_workTapes,
          stdCfg_workTapePos, mkAct_output, hw]) ?_
      have hs : (compileAROSM tm).stepDet .clrRegGoL
          (stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 []) (tapeAt 0 out)
            0 0 0 stk) =
          stdCfg input (some .readTag0) (fun _ => none) (fun _ => none) (tapeAt 0 out)
            0 1 0 stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, tapeAt_nil] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .clrRegGoL) (t0 := fun _ => none) (t1 := tapeAt 1 []) (t2 := tapeAt 0 out)
            (p0 := 0) (p1 := 0) (p2 := 0) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 1)) (a2 := (none, 0)) (out := none)
            (st' := some .readTag0))
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | append_singleton u b ih =>
      intro hle
      simp only [List.length_append, List.length_singleton] at hle
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
      have hp_eq : (u.length : ℤ) + 1 = 1 + (u.length : ℤ) := by omega
      have hw : tapeAt 1 (u ++ [b]) ((u.length : ℤ) + 1) = some b := by
        rw [hp_eq]
        have hg := tapeAt_get 1 (u ++ [b]) (i := u.length) (by simp)
        simpa using hg
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .clrRegGoL
          (stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 (u ++ [b])) (tapeAt 0 out)
            0 ((u.length : ℤ) + 1) 0 stk) =
          stdCfg input (some .clrRegGoL) (fun _ => none) (tapeAt 1 u) (tapeAt 0 out)
            0 (u.length : ℤ) 0 stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrRegGoL) (t0 := fun _ => none) (t1 := tapeAt 1 (u ++ [b]))
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := (u.length : ℤ) + 1) (p2 := 0) (stk := stk)
          (a0 := (none, 0)) (a1 := (some none, -1)) (a2 := (none, 0)) (out := none)
          (st' := some .clrRegGoL)
        have hupd : Function.update (tapeAt 1 (u ++ [b])) ((u.length : ℤ) + 1) none =
            tapeAt 1 u := by rw [hp_eq]; exact tapeAt_update_dropLast 1 u b
        have hp' : ((u.length : ℤ) + 1) + (-1 : ℤ) = (u.length : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hupd, hp'] using hstep
      rw [hs]; exact ih (by omega)
  have h1 := hgoR w.length le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, add_zero] at h1
  exact h1.trans (hgoL w le_rfl)

/-- Copy remaining bits `bs` on `tOut` (starting at `pos2 = 2`) onto `tIdx` (starting at `0`) and
halt (`state = none`). -/
noncomputable def detSteps_copyIdx {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input bs stk : List Bool) {S : ℕ} (hS : bs.length + 2 ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .copyIdx) (fun _ => none) (fun _ => none)
        (tapeAt 0 ([false, false] ++ bs)) 0 1 2 stk)
      (stdCfg input none (tapeAt 0 bs) (fun _ => none)
        (tapeAt 0 ([false, false] ++ bs)) (bs.length : ℤ) 1 (2 + bs.length : ℤ) stk) := by
  have hloop : ∀ (pre suf : List Bool), bs = pre ++ suf →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .copyIdx) (tapeAt 0 pre) (fun _ => none)
          (tapeAt 0 ([false, false] ++ bs)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk)
        (stdCfg input none (tapeAt 0 bs) (fun _ => none)
          (tapeAt 0 ([false, false] ++ bs)) (bs.length : ℤ) 1 (2 + bs.length : ℤ) stk) := by
    intro pre suf
    induction suf generalizing pre with
    | nil =>
      intro hbs
      have hpre : pre = bs := by simpa using hbs.symm
      subst hpre
      have hw : tapeAt 0 (false :: false :: pre) (2 + pre.length : ℤ) = none := by
        have hlen : (0 : ℤ) + ((false :: false :: pre).length : ℤ) = 2 + (pre.length : ℤ) := by
          simp; ring
        rw [← hlen]
        exact tapeAt_after 0 (false :: false :: pre)
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .copyIdx
          (stdCfg input (some .copyIdx) (tapeAt 0 pre) (fun _ => none)
            (tapeAt 0 ([false, false] ++ pre)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk) =
          stdCfg input none (tapeAt 0 pre) (fun _ => none)
            (tapeAt 0 ([false, false] ++ pre)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .copyIdx) (t0 := tapeAt 0 pre) (t1 := fun _ => none)
            (t2 := tapeAt 0 ([false, false] ++ pre)) (p0 := (pre.length : ℤ)) (p1 := 1)
            (p2 := (2 + pre.length : ℤ)) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 0)) (out := none) (st' := none))
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | cons b suf' ih =>
      intro hbs
      have hplen : pre.length + 1 ≤ bs.length := by rw [hbs]; simp
      have hidx : 2 + pre.length < (false :: false :: bs).length := by simp; omega
      have hw : tapeAt 0 (false :: false :: bs) (2 + pre.length : ℤ) = some b := by
        have hg := tapeAt_get 0 (false :: false :: bs) hidx
        have hpos : (0 : ℤ) + ((2 + pre.length : ℕ) : ℤ) = 2 + (pre.length : ℤ) := by omega
        have hget : (false :: false :: bs)[2 + pre.length]'hidx = b := by
          have h1 : (false :: false :: bs)[2 + pre.length]'hidx = bs[pre.length]'(by omega) := by
            simp [Nat.add_comm]
          rw [h1]
          simp [hbs]
        rw [← hpos, hg, hget]
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .copyIdx
          (stdCfg input (some .copyIdx) (tapeAt 0 pre) (fun _ => none)
            (tapeAt 0 ([false, false] ++ bs)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk) =
          stdCfg input (some .copyIdx) (tapeAt 0 (pre ++ [b])) (fun _ => none)
            (tapeAt 0 ([false, false] ++ bs)) ((pre ++ [b]).length : ℤ) 1
            (2 + (pre ++ [b]).length : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .copyIdx) (t0 := tapeAt 0 pre) (t1 := fun _ => none)
          (t2 := tapeAt 0 ([false, false] ++ bs)) (p0 := (pre.length : ℤ)) (p1 := 1)
          (p2 := (2 + pre.length : ℤ)) (stk := stk)
          (a0 := (some (some b), 1)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
          (st' := some .copyIdx)
        have hupd : Function.update (tapeAt 0 pre) (pre.length : ℤ) (some b) =
            tapeAt 0 (pre ++ [b]) := by simpa using tapeAt_update_append 0 pre b
        have hp0 : (pre.length : ℤ) + (1 : ℤ) = ((pre ++ [b]).length : ℤ) := by simp
        have hp2 : (2 + (pre.length : ℤ)) + (1 : ℤ) = 2 + ((pre ++ [b]).length : ℤ) := by
          simp; ring
        have hact_eq : (compileAROSM tm).stepDet .copyIdx
            (stdCfg input (some .copyIdx) (tapeAt 0 pre) (fun _ => none)
              (tapeAt 0 ([false, false] ++ bs)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk) =
            (mkAct 0 (some (some b), 1) (none, 0) (none, 1) none (some .copyIdx)).apply
              (stdCfg input (some .copyIdx) (tapeAt 0 pre) (fun _ => none)
                (tapeAt 0 ([false, false] ++ bs)) (pre.length : ℤ) 1 (2 + pre.length : ℤ) stk) := by
          simp only [AROSM.stepDet_eq, compileAROSM_trDet, cfg_workTapeSymbols_eq,
            stdCfg_workTapes, stdCfg_workTapePos, List.cons_append, List.nil_append, hw]
        rw [hact_eq, hstep]
        simp only [SignType.coe_one, SignType.coe_zero, add_zero, Option.toList_none,
          List.append_nil, hupd, hp0, hp2]
      rw [hs]
      exact ih (pre ++ [b]) (by simp [hbs])
  simpa [tapeAt_nil] using hloop [] bs rfl

/-- Skip `frame u` on `tOut` starting from `skipFrameTag` at position `pre.length`. -/
noncomputable def detSteps_skipFrame {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input pre u suf stk : List Bool) {S : ℕ}
    (hS : max 1 (pre.length + (frame u).length) ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
        (tapeAt 0 (pre ++ frame u ++ suf)) 0 1 (pre.length : ℤ) stk)
      (stdCfg input (some .readPush0) (fun _ => none) (fun _ => none)
        (tapeAt 0 (pre ++ frame u ++ suf)) 0 1 (pre.length + (frame u).length : ℤ) stk) := by
  induction u generalizing pre with
  | nil =>
    have hw : tapeAt 0 (pre ++ false :: suf) (pre.length : ℤ) = some false := by
      have hg := tapeAt_get 0 (pre ++ false :: suf) (i := pre.length) (by simp)
      have hget : (pre ++ false :: suf)[pre.length]'(by simp) = false := by simp
      simpa [hget] using hg
    refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
      simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
        stdCfg_workTapePos]; split <;> rfl) ?_
    have hs : (compileAROSM tm).stepDet .skipFrameTag
        (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ frame [] ++ suf)) 0 1 (pre.length : ℤ) stk) =
        stdCfg input (some .readPush0) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ frame [] ++ suf)) 0 1 (pre.length + (frame []).length : ℤ) stk := by
      have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .skipFrameTag) (t0 := fun _ => none) (t1 := fun _ => none)
        (t2 := tapeAt 0 (pre ++ frame [] ++ suf)) (p0 := 0) (p1 := 1) (p2 := (pre.length : ℤ))
        (stk := stk) (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
        (st' := some .readPush0)
      simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
        stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, frame] using hstep
    rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
  | cons b bs ih =>
    have hEq : pre ++ frame (b :: bs) ++ suf = (pre ++ [true, b]) ++ frame bs ++ suf := by
      simp [frame, List.append_assoc]
    have hidx0 : pre.length < (pre ++ true :: b :: (frame bs ++ suf)).length := by simp
    have hw0 : tapeAt 0 (pre ++ frame (b :: bs) ++ suf) (pre.length : ℤ) = some true := by
      have hfeq : pre ++ frame (b :: bs) ++ suf = pre ++ true :: b :: (frame bs ++ suf) := by
        simp [frame, List.append_assoc]
      rw [hfeq]
      have hg := tapeAt_get 0 (pre ++ true :: b :: (frame bs ++ suf)) hidx0
      have hget : (pre ++ true :: b :: (frame bs ++ suf))[pre.length]'hidx0 = true := by simp
      simpa [hget] using hg
    refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
      simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
        stdCfg_workTapePos]; split <;> rfl) ?_
    have hs1 : (compileAROSM tm).stepDet .skipFrameTag
        (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) 0 1 (pre.length : ℤ) stk) =
        stdCfg input (some .skipFrameBit) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) 0 1 (pre.length + 1 : ℤ) stk := by
      have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .skipFrameTag) (t0 := fun _ => none) (t1 := fun _ => none)
        (t2 := tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) (p0 := 0) (p1 := 1)
        (p2 := (pre.length : ℤ)) (stk := stk)
        (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
        (st' := some .skipFrameBit)
      have hact_eq : (compileAROSM tm).stepDet .skipFrameTag
          (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
            (tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) 0 1 (pre.length : ℤ) stk) =
          (mkAct 0 (none, 0) (none, 0) (none, 1) none (some .skipFrameBit)).apply
            (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
              (tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) 0 1 (pre.length : ℤ) stk) := by
        simp only [AROSM.stepDet_eq, compileAROSM_trDet, cfg_workTapeSymbols_eq,
          stdCfg_workTapes, stdCfg_workTapePos, hw0]
      rw [hact_eq, hstep]
      simp only [SignType.coe_one, SignType.coe_zero, add_zero, Option.toList_none, List.append_nil]
    rw [hs1]
    have hlen_step : (frame (b :: bs)).length = 2 + (frame bs).length := by
      simp [length_frame]; omega
    refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
    have hs2 : (compileAROSM tm).stepDet .skipFrameBit
        (stdCfg input (some .skipFrameBit) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) 0 1 (pre.length + 1 : ℤ) stk) =
        stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
          (tapeAt 0 ((pre ++ [true, b]) ++ frame bs ++ suf)) 0 1
          ((pre ++ [true, b]).length : ℤ) stk := by
      have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .skipFrameBit) (t0 := fun _ => none) (t1 := fun _ => none)
        (t2 := tapeAt 0 (pre ++ frame (b :: bs) ++ suf)) (p0 := 0) (p1 := 1)
        (p2 := (pre.length + 1 : ℤ)) (stk := stk)
        (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
        (st' := some .skipFrameTag)
      have hp : ((pre.length : ℤ) + 1) + (1 : ℤ) = ((pre ++ [true, b]).length : ℤ) := by
        simp; ring
      simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet, hEq, hp] using hstep
    rw [hs2]
    have hrec := ih (pre ++ [true, b]) (by simp [List.length_append] at hS ⊢; omega)
    have hpos_eq : ((pre ++ [true, b]).length : ℤ) + ((frame bs).length : ℤ) =
        (pre.length : ℤ) + ((frame (b :: bs)).length : ℤ) := by
      simp only [List.length_append, List.length_cons, List.length_nil, hlen_step]
      push_cast; ring
    rw [hEq, ← hpos_eq]
    exact hrec

/-- Copy `frame u` from `tOut` (starting at `pre.length`) onto `tReg` (starting at `1`), ending
in `clrOutGoR`. -/
noncomputable def detSteps_copyFrame {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input pre u suf stk : List Bool) {S : ℕ}
    (hS : max ((frame u).length + 1) (pre.length + (frame u).length) ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .copyFrameTag) (fun _ => none) (fun _ => none)
        (tapeAt 0 (pre ++ frame u ++ suf)) 0 1 (pre.length : ℤ) stk)
      (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame u))
        (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (frame u).length : ℤ)
        (pre.length + (frame u).length : ℤ) stk) := by
  have hgen : ∀ (w₁ u' : List Bool) (pre' : List Bool),
      pre ++ frame u ++ suf = pre' ++ frame u' ++ suf →
      w₁ ++ frame u' = frame u →
      pre'.length + (frame u').length = pre.length + (frame u).length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .copyFrameTag) (fun _ => none) (tapeAt 1 w₁)
          (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + w₁.length : ℤ) (pre'.length : ℤ) stk)
        (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame u))
          (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (frame u).length : ℤ)
          (pre.length + (frame u).length : ℤ) stk) := by
    intro w₁ u'
    induction u' generalizing w₁ with
    | nil =>
      intro pre' hstr hw1 hpl
      have hw1len : w₁.length + 1 = (frame u).length := by
        have := congrArg List.length hw1; simpa [frame] using this
      have hidx : pre'.length < (pre' ++ frame [] ++ suf).length := by simp [frame]
      have hw : tapeAt 0 (pre ++ (frame u ++ suf)) (pre'.length : ℤ) = some false := by
        rw [← List.append_assoc, hstr]
        have hg := tapeAt_get 0 (pre' ++ frame [] ++ suf) hidx
        have hget : (pre' ++ frame [] ++ suf)[pre'.length]'hidx = false := by
          simp [frame, List.append_assoc]
        simpa [hget] using hg
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .copyFrameTag
          (stdCfg input (some .copyFrameTag) (fun _ => none) (tapeAt 1 w₁)
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + w₁.length : ℤ) (pre'.length : ℤ) stk) =
          stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame u))
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (frame u).length : ℤ)
            (pre.length + (frame u).length : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .copyFrameTag) (t0 := fun _ => none) (t1 := tapeAt 1 w₁)
          (t2 := tapeAt 0 (pre ++ frame u ++ suf)) (p0 := 0) (p1 := 1 + (w₁.length : ℤ))
          (p2 := (pre'.length : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (some (some false), 1)) (a2 := (none, 1)) (out := none)
          (st' := some .clrOutGoR)
        have hupd : Function.update (tapeAt 1 w₁) (1 + (w₁.length : ℤ)) (some false) =
            tapeAt 1 (frame u) := by
          rw [tapeAt_update_append]; simpa [frame] using congrArg (tapeAt 1) hw1
        have hp1 : (1 + (w₁.length : ℤ)) + (1 : ℤ) = 1 + ((frame u).length : ℤ) := by omega
        have hfr0 : (frame []).length = 1 := rfl
        have hp2 : (pre'.length : ℤ) + (1 : ℤ) =
            (pre.length : ℤ) + ((frame u).length : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, List.append_assoc,
          hw, hupd, hp1, hp2] using hstep
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | cons b bs ih =>
      intro pre' hstr hw1 hpl
      have hlen_step : (frame (b :: bs)).length = 2 + (frame bs).length := by
        simp [length_frame]; omega
      have hw1len : w₁.length + 2 + (frame bs).length = (frame u).length := by
        have h := congrArg List.length hw1
        rw [List.length_append, hlen_step] at h
        omega
      have hEq : pre' ++ frame (b :: bs) ++ suf = (pre' ++ [true, b]) ++ frame bs ++ suf := by
        simp [frame, List.append_assoc]
      have hidx0 : pre'.length < (pre' ++ frame (b :: bs) ++ suf).length := by
        simp [frame]
      have hw0 : tapeAt 0 (pre ++ (frame u ++ suf)) (pre'.length : ℤ) = some true := by
        rw [← List.append_assoc, hstr]
        have hg := tapeAt_get 0 (pre' ++ frame (b :: bs) ++ suf) hidx0
        have hget : (pre' ++ frame (b :: bs) ++ suf)[pre'.length]'hidx0 = true := by
          simp [frame, List.append_assoc]
        simpa [hget] using hg
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs1 : (compileAROSM tm).stepDet .copyFrameTag
          (stdCfg input (some .copyFrameTag) (fun _ => none) (tapeAt 1 w₁)
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + w₁.length : ℤ) (pre'.length : ℤ) stk) =
          stdCfg input (some .copyFrameBit) (fun _ => none) (tapeAt 1 (w₁ ++ [true]))
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (w₁ ++ [true]).length : ℤ)
            (pre'.length + 1 : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .copyFrameTag) (t0 := fun _ => none) (t1 := tapeAt 1 w₁)
          (t2 := tapeAt 0 (pre ++ frame u ++ suf)) (p0 := 0) (p1 := 1 + (w₁.length : ℤ))
          (p2 := (pre'.length : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (some (some true), 1)) (a2 := (none, 1)) (out := none)
          (st' := some .copyFrameBit)
        have hupd := tapeAt_update_append 1 w₁ true
        have hp1 : (1 + (w₁.length : ℤ)) + (1 : ℤ) = 1 + ((w₁ ++ [true]).length : ℤ) := by
          simp; ring
        have hp2 : (pre'.length : ℤ) + (1 : ℤ) = (pre'.length : ℤ) + 1 := rfl
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, List.append_assoc,
          hw0, hupd, hp1, hp2] using hstep
      rw [hs1]
      have hidx1 : pre'.length + 1 < (pre' ++ frame (b :: bs) ++ suf).length := by
        simp [frame]
      have hw1_bit : tapeAt 0 (pre ++ frame u ++ suf) (pre'.length + 1 : ℤ) = some b := by
        rw [hstr]
        have hg := tapeAt_get 0 (pre' ++ frame (b :: bs) ++ suf) hidx1
        have hget : (pre' ++ frame (b :: bs) ++ suf)[pre'.length + 1]'hidx1 = b := by
          simp only [frame, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
          rw [List.getElem_append_right (by omega : pre'.length ≤ pre'.length + 1)]
          have h1 : pre'.length + 1 - pre'.length = 1 := by omega
          simp [h1]
        simpa [hget] using hg
      have hw1_len_le : 1 + (w₁ ++ [true]).length ≤ S := by simp; omega
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; rfl) ?_
      have hs2 : (compileAROSM tm).stepDet .copyFrameBit
          (stdCfg input (some .copyFrameBit) (fun _ => none) (tapeAt 1 (w₁ ++ [true]))
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (w₁ ++ [true]).length : ℤ)
            (pre'.length + 1 : ℤ) stk) =
          stdCfg input (some .copyFrameTag) (fun _ => none) (tapeAt 1 (w₁ ++ [true, b]))
            (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (w₁ ++ [true, b]).length : ℤ)
            ((pre' ++ [true, b]).length : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .copyFrameBit) (t0 := fun _ => none) (t1 := tapeAt 1 (w₁ ++ [true]))
          (t2 := tapeAt 0 (pre ++ frame u ++ suf)) (p0 := 0)
          (p1 := 1 + ((w₁ ++ [true]).length : ℤ)) (p2 := (pre'.length + 1 : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (some (some b), 1)) (a2 := (none, 1)) (out := none)
          (st' := some .copyFrameTag)
        have hupd : Function.update (tapeAt 1 (w₁ ++ [true]))
            (1 + ((w₁ ++ [true]).length : ℤ)) (some b) = tapeAt 1 (w₁ ++ [true, b]) := by
          rw [tapeAt_update_append]; simp [List.append_assoc]
        have hp1 : (1 + ((w₁ ++ [true]).length : ℤ)) + (1 : ℤ) =
            1 + ((w₁ ++ [true, b]).length : ℤ) := by simp; ring
        have hp2 : ((pre'.length : ℤ) + 1) + (1 : ℤ) =
            ((pre' ++ [true, b]).length : ℤ) := by simp; ring
        have hact_eq : (compileAROSM tm).stepDet .copyFrameBit
            (stdCfg input (some .copyFrameBit) (fun _ => none) (tapeAt 1 (w₁ ++ [true]))
              (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (w₁ ++ [true]).length : ℤ)
              (pre'.length + 1 : ℤ) stk) =
            (mkAct 0 (none, 0) (some (some b), 1) (none, 1) none (some .copyFrameTag)).apply
              (stdCfg input (some .copyFrameBit) (fun _ => none) (tapeAt 1 (w₁ ++ [true]))
                (tapeAt 0 (pre ++ frame u ++ suf)) 0 (1 + (w₁ ++ [true]).length : ℤ)
                (pre'.length + 1 : ℤ) stk) := by
          simp only [AROSM.stepDet_eq, compileAROSM_trDet, cfg_workTapeSymbols_eq,
            stdCfg_workTapes, stdCfg_workTapePos, hw1_bit, Option.getD_some]
        rw [hact_eq, hstep]
        simp only [SignType.coe_one, SignType.coe_zero, add_zero, Option.toList_none,
          List.append_nil, hupd, hp1, hp2]
      rw [hs2]
      exact ih (w₁ ++ [true, b]) (pre' ++ [true, b]) (hstr.trans hEq)
        (by simpa [frame, List.append_assoc] using hw1)
        (by rw [hlen_step] at hpl; simp only [List.length_append, List.length_cons, List.length_nil]
            omega)
  simpa [tapeAt_nil] using hgen [] u pre rfl rfl rfl

/-- Erase `tOut` (`out ≠ []`) from any `p2 ≤ out.length` and rewind `tReg` (`w ≠ []`) back to
`loopCfg`! -/
noncomputable def detSteps_clrOutAndRewReg {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input nextReg out stk : List Bool) {p2 : ℕ} {S : ℕ}
    (hp2 : p2 ≤ out.length) (hout_pos : 1 ≤ out.length)
    (hS : max ((frame nextReg).length + 1) (max 1 out.length) ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame nextReg)) (tapeAt 0 out)
        0 (1 + (frame nextReg).length : ℤ) (p2 : ℤ) stk)
      (loopCfg tm input nextReg stk) := by
  have hgoR : ∀ (rem : ℕ), rem ≤ out.length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame nextReg)) (tapeAt 0 out)
          0 (1 + (frame nextReg).length : ℤ) ((out.length - rem : ℕ) : ℤ) stk)
        (stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg)) (tapeAt 0 out)
          0 (1 + (frame nextReg).length : ℤ) ((out.length - 1 : ℕ) : ℤ) stk) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have hw : tapeAt 0 out (out.length : ℤ) = none := by simpa using tapeAt_after 0 out
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .clrOutGoR
          (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 out) 0 (1 + (frame nextReg).length : ℤ) (out.length : ℤ) stk) =
          stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 out) 0 (1 + (frame nextReg).length : ℤ) ((out.length - 1 : ℕ) : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrOutGoR) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1 + ((frame nextReg).length : ℤ))
          (p2 := (out.length : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, -1)) (out := none)
          (st' := some .clrOutGoL)
        have hp : (out.length : ℤ) + (-1 : ℤ) = ((out.length - 1 : ℕ) : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | succ rem ih =>
      intro hle
      have hidx : out.length - (rem + 1) < out.length := by omega
      have hw : tapeAt 0 out ((out.length - (rem + 1) : ℕ) : ℤ) =
          some out[out.length - (rem + 1)] := by simpa using tapeAt_get 0 out hidx
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .clrOutGoR
          (stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 out) 0 (1 + (frame nextReg).length : ℤ)
            ((out.length - (rem + 1) : ℕ) : ℤ) stk) =
          stdCfg input (some .clrOutGoR) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 out) 0 (1 + (frame nextReg).length : ℤ)
            ((out.length - rem : ℕ) : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrOutGoR) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1 + ((frame nextReg).length : ℤ))
          (p2 := ((out.length - (rem + 1) : ℕ) : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
          (st' := some .clrOutGoR)
        have hp : ((out.length - (rem + 1) : ℕ) : ℤ) + (1 : ℤ) =
            ((out.length - rem : ℕ) : ℤ) := by omega
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
      rw [hs]; exact ih (by omega)
  have hgoL : ∀ (u : List Bool), u.length ≤ out.length →
      DetSteps (compileAROSM tm) input S
        (stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg)) (tapeAt 0 u)
          0 (1 + (frame nextReg).length : ℤ) ((u.length : ℤ) - 1) stk)
        (stdCfg input (some .rewRegStart) (fun _ => none) (tapeAt 1 (frame nextReg))
          (fun _ => none) 0 (1 + (frame nextReg).length : ℤ) 0 stk) := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      intro _
      simp only [List.length_nil, Nat.cast_zero, zero_sub]
      have hw : tapeAt 0 [] (-1 : ℤ) = none := by simp [tapeAt_nil]
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .clrOutGoL
          (stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 []) 0 (1 + (frame nextReg).length : ℤ) (-1 : ℤ) stk) =
          stdCfg input (some .rewRegStart) (fun _ => none) (tapeAt 1 (frame nextReg))
            (fun _ => none) 0 (1 + (frame nextReg).length : ℤ) 0 stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, tapeAt_nil] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .clrOutGoL) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
            (t2 := tapeAt 0 []) (p0 := 0) (p1 := 1 + ((frame nextReg).length : ℤ))
            (p2 := -1) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
            (st' := some .rewRegStart))
      rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    | append_singleton u b ih =>
      intro hle
      have hlen : ((u ++ [b]).length : ℤ) - 1 = (u.length : ℤ) := by simp
      rw [hlen]
      have hw : tapeAt 0 (u ++ [b]) (u.length : ℤ) = some b := by
        have hg := tapeAt_get 0 (u ++ [b]) (i := u.length) (by simp)
        simpa using hg
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
        simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
          stdCfg_workTapePos]; split <;> rfl) ?_
      have hs : (compileAROSM tm).stepDet .clrOutGoL
          (stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 (u ++ [b])) 0 (1 + (frame nextReg).length : ℤ) (u.length : ℤ) stk) =
          stdCfg input (some .clrOutGoL) (fun _ => none) (tapeAt 1 (frame nextReg))
            (tapeAt 0 u) 0 (1 + (frame nextReg).length : ℤ) ((u.length : ℤ) - 1) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .clrOutGoL) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
          (t2 := tapeAt 0 (u ++ [b])) (p0 := 0) (p1 := 1 + ((frame nextReg).length : ℤ))
          (p2 := (u.length : ℤ)) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (some none, -1)) (out := none)
          (st' := some .clrOutGoL)
        have hupd : Function.update (tapeAt 0 (u ++ [b])) (u.length : ℤ) none =
            tapeAt 0 u := by simpa using tapeAt_update_dropLast 0 u b
        have hp' : (u.length : ℤ) + (-1 : ℤ) = (u.length : ℤ) - 1 := by ring
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
          stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hupd, hp'] using hstep
      rw [hs]; exact ih (by simp at hle; omega)
  have hrew : DetSteps (compileAROSM tm) input S
      (stdCfg input (some .rewRegStart) (fun _ => none) (tapeAt 1 (frame nextReg))
        (fun _ => none) 0 (1 + (frame nextReg).length : ℤ) 0 stk)
      (loopCfg tm input nextReg stk) := by
    refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
    have hs0 : (compileAROSM tm).stepDet .rewRegStart
        (stdCfg input (some .rewRegStart) (fun _ => none) (tapeAt 1 (frame nextReg))
          (fun _ => none) 0 (1 + (frame nextReg).length : ℤ) 0 stk) =
        stdCfg input (some .rewReg) (fun _ => none) (tapeAt 1 (frame nextReg))
          (fun _ => none) 0 ((frame nextReg).length : ℤ) 0 stk := by
      have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .rewRegStart) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
        (t2 := fun _ => none) (p0 := 0) (p1 := 1 + ((frame nextReg).length : ℤ)) (p2 := 0)
        (stk := stk) (a0 := (none, 0)) (a1 := (none, -1)) (a2 := (none, 0)) (out := none)
        (st' := some .rewReg)
      have hp : (1 + ((frame nextReg).length : ℤ)) + (-1 : ℤ) =
          ((frame nextReg).length : ℤ) := by ring
      simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet, hp] using hstep
    rw [hs0]
    have hwalk : ∀ (m : ℕ), m ≤ (frame nextReg).length →
        DetSteps (compileAROSM tm) input S
          (stdCfg input (some .rewReg) (fun _ => none) (tapeAt 1 (frame nextReg))
            (fun _ => none) 0 (m : ℤ) 0 stk)
          (loopCfg tm input nextReg stk) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.cast_zero]
        have hw : tapeAt 1 (frame nextReg) (0 : ℤ) = none := by
          simpa using tapeAt_before 1 (frame nextReg)
        refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
          simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
            stdCfg_workTapePos]; split <;> rfl) ?_
        have hs : (compileAROSM tm).stepDet .rewReg
            (stdCfg input (some .rewReg) (fun _ => none) (tapeAt 1 (frame nextReg))
              (fun _ => none) 0 0 0 stk) = loopCfg tm input nextReg stk := by
          simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
            stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, loopCfg_eq] using
            (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
              (st := some .rewReg) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
              (t2 := fun _ => none) (p0 := 0) (p1 := 0) (p2 := 0) (stk := stk)
              (a0 := (none, 0)) (a1 := (none, 1)) (a2 := (none, 0)) (out := none)
              (st' := some (.simPre tm.q₀)))
        rw [hs]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
      | succ m ih =>
        intro hle
        simp only [Nat.cast_add, Nat.cast_one]
        have hidx : m < (frame nextReg).length := by omega
        have hw : tapeAt 1 (frame nextReg) ((m : ℤ) + 1) = some (frame nextReg)[m] := by
          have hg := tapeAt_get 1 (frame nextReg) hidx
          have heq : (1 : ℤ) + (m : ℤ) = (m : ℤ) + 1 := by ring
          simpa [heq] using hg
        refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) (by
          simp only [compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_workTapes,
            stdCfg_workTapePos]; split <;> rfl) ?_
        have hs : (compileAROSM tm).stepDet .rewReg
            (stdCfg input (some .rewReg) (fun _ => none) (tapeAt 1 (frame nextReg))
              (fun _ => none) 0 ((m : ℤ) + 1) 0 stk) =
            stdCfg input (some .rewReg) (fun _ => none) (tapeAt 1 (frame nextReg))
              (fun _ => none) 0 (m : ℤ) 0 stk := by
          have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .rewReg) (t0 := fun _ => none) (t1 := tapeAt 1 (frame nextReg))
            (t2 := fun _ => none) (p0 := 0) (p1 := (m : ℤ) + 1) (p2 := 0) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, -1)) (a2 := (none, 0)) (out := none)
            (st' := some .rewReg)
          have hp : ((m : ℤ) + 1) + (-1 : ℤ) = (m : ℤ) := by ring
          simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
            stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw, hp] using hstep
        rw [hs]; exact ih (by omega)
    exact hwalk (frame nextReg).length le_rfl
  have h1 := hgoR (out.length - p2) (Nat.sub_le _ _)
  have hp2_eq : out.length - (out.length - p2) = p2 := by omega
  rw [hp2_eq] at h1
  have h2 := hgoL out le_rfl
  have hl_eq : ((out.length - 1 : ℕ) : ℤ) = (out.length : ℤ) - 1 := by omega
  rw [hl_eq] at h1
  exact (h1.trans h2).trans hrew

/-- Helper reading the 2-bit tag `[b0, b1]` at cells `0, 1` of `tOut` and jumping to `nxt`. -/
noncomputable def detSteps_readTag {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input rest stk : List Bool) (b0 b1 : Bool) {S : ℕ} (hS : 2 ≤ S) :
    DetSteps (compileAROSM tm) input S
      (stdCfg input (some .readTag0) (fun _ => none) (fun _ => none)
        (tapeAt 0 (b0 :: b1 :: rest)) 0 1 0 stk)
      (stdCfg input (some (match b0, b1 with
          | false, false => .copyIdx
          | false, true => .readPush0
          | true, false => .branchExist
          | true, true => .branchUniv))
        (fun _ => none) (fun _ => none) (tapeAt 0 (b0 :: b1 :: rest)) 0 1 2 stk) := by
  have hw0 : tapeAt 0 (b0 :: b1 :: rest) (0 : ℤ) = some b0 := by
    have hg := tapeAt_get 0 (b0 :: b1 :: rest) (i := 0) (by simp)
    simpa only [zero_add, Nat.cast_zero, List.getElem_cons_zero] using hg
  refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
  have hs1 : (compileAROSM tm).stepDet .readTag0
      (stdCfg input (some .readTag0) (fun _ => none) (fun _ => none)
        (tapeAt 0 (b0 :: b1 :: rest)) 0 1 0 stk) =
      stdCfg input (some (.readTag1 b0)) (fun _ => none) (fun _ => none)
        (tapeAt 0 (b0 :: b1 :: rest)) 0 1 1 stk := by
    simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
      compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos, stdCfg_workTapes,
      stdCfg_workTapePos, stdCfg_output, hw0] using
      (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .readTag0) (t0 := fun _ => none) (t1 := fun _ => none)
        (t2 := tapeAt 0 (b0 :: b1 :: rest)) (p0 := 0) (p1 := 1) (p2 := 0) (stk := stk)
        (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
        (st' := some (.readTag1 b0)))
  rw [hs1]
  have hw1 : tapeAt 0 (b0 :: b1 :: rest) (1 : ℤ) = some b1 := by
    have hg := tapeAt_get 0 (b0 :: b1 :: rest) (i := 1) (by simp)
    simpa only [zero_add, Nat.cast_one, List.getElem_cons_succ, List.getElem_cons_zero] using hg
  refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
  have hs2 : (compileAROSM tm).stepDet (.readTag1 b0)
      (stdCfg input (some (.readTag1 b0)) (fun _ => none) (fun _ => none)
        (tapeAt 0 (b0 :: b1 :: rest)) 0 1 1 stk) =
      stdCfg input (some (match b0, b1 with
          | false, false => .copyIdx
          | false, true => .readPush0
          | true, false => .branchExist
          | true, true => .branchUniv))
        (fun _ => none) (fun _ => none) (tapeAt 0 (b0 :: b1 :: rest)) 0 1 2 stk := by
    cases b0 <;> cases b1 <;>
      simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos,
        stdCfg_workTapes, stdCfg_workTapePos, stdCfg_output, hw1] using
        (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some (.readTag1 _)) (t0 := fun _ => none) (t1 := fun _ => none)
          (t2 := tapeAt 0 (_ :: _ :: rest)) (p0 := 0) (p1 := 1) (p2 := 1) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
          (st' := some _))
  rw [hs2]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))

/-- Execute `readPush0 → readPush1` (pushing `p` onto stack!) → `copyFrame` → `clrOutAndRewReg`
starting from `readPush0` at `pre.length` where `out = pre ++ encPush p ++ frame nextReg ++ suf`. -/
theorem execPushAndCopy {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (input pre nextReg suf stk : List Bool) (p : Option Bool) {S : ℕ}
    (hS : max ((frame nextReg).length + 1)
      (max 2 (pre ++ encPush p ++ frame nextReg ++ suf).length) ≤ S) :
    ∃ (cMid : (compileAROSM tm).Config input)
      (_ : DetSteps (compileAROSM tm) input S
        (stdCfg input (some .readPush0) (fun _ => none) (fun _ => none)
          (tapeAt 0 (pre ++ encPush p ++ frame nextReg ++ suf)) 0 1 (pre.length : ℤ) stk)
        cMid)
      (q : ProgState Q) (_ : cMid.state = some q) (_ : (compileAROSM tm).kind q = .det)
      (_ : AROSM.cfgSpace cMid ≤ S)
      (_ : DetSteps (compileAROSM tm) input S
        ((compileAROSM tm).stepDet q cMid) (loopCfg tm input nextReg (stk ++ p.toList))),
      cMid.output = stk ∧ ((compileAROSM tm).stepDet q cMid).output = stk ++ p.toList := by
  set out := pre ++ encPush p ++ frame nextReg ++ suf
  have hout_eq : out = (pre ++ encPush p) ++ frame nextReg ++ suf := by
    simp [out, List.append_assoc]
  have hp_len : (encPush p).length = 2 := by
    cases p with | none => rfl | some b => cases b <;> rfl
  have hlen_le : pre.length + 2 ≤ out.length := by
    simp [out, hp_len]
  set b0 := (encPush p)[0]'(by omega)
  set b1 := (encPush p)[1]'(by omega)
  have hb_push : (if b0 then some b1 else none) = p := by
    cases p with
    | none => rfl
    | some b => cases b <;> rfl
  have hw0 : tapeAt 0 out (pre.length : ℤ) = some b0 := by
    have hg := tapeAt_get 0 out (i := pre.length) (by omega)
    have hget : out[pre.length]'(by omega) = b0 := by
      simp only [out, List.append_assoc, List.getElem_append_right le_rfl, Nat.sub_self]
      rw [List.getElem_append_left (by omega)]
    simpa [hget] using hg
  set cMid := stdCfg (k := k) (Q := Q) input (some (.readPush1 b0)) (fun _ => none) (fun _ => none)
    (tapeAt 0 out) 0 1 (pre.length + 1 : ℤ) stk
  have hsp_mid : AROSM.cfgSpace cMid ≤ S := stdCfg_space_le (by omega) (by omega) (by omega)
  have hd1_step : (compileAROSM tm).stepDet .readPush0
      (stdCfg input (some .readPush0) (fun _ => none) (fun _ => none)
        (tapeAt 0 out) 0 1 (pre.length : ℤ) stk) = cMid := by
    simpa [cMid, AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
      compileAROSM_trDet, cfg_workTapeSymbols_eq, stdCfg_state, stdCfg_inputPos, stdCfg_workTapes,
      stdCfg_workTapePos, stdCfg_output, hw0] using
      (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
        (st := some .readPush0) (t0 := fun _ => none) (t1 := fun _ => none)
        (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := (pre.length : ℤ)) (stk := stk)
        (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
        (st' := some (.readPush1 b0)))
  have hd1 : DetSteps (compileAROSM tm) input S
      (stdCfg input (some .readPush0) (fun _ => none) (fun _ => none)
        (tapeAt 0 out) 0 1 (pre.length : ℤ) stk) cMid :=
    DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl
      (by rw [hd1_step]; exact DetSteps.refl hsp_mid)
  have hw1 : tapeAt 0 out (pre.length + 1 : ℤ) = some b1 := by
    have hg := tapeAt_get 0 out (i := pre.length + 1) (by omega)
    have hget : out[pre.length + 1]'(by omega) = b1 := by
      simp only [out, List.append_assoc,
        List.getElem_append_right (by omega : pre.length ≤ pre.length + 1)]
      have h1 : pre.length + 1 - pre.length = 1 := by omega
      simp only [h1]
      rw [List.getElem_append_left (by omega)]
    simpa [hget] using hg
  have hmid_step : (compileAROSM tm).stepDet (.readPush1 b0) cMid =
      stdCfg input (some .copyFrameTag) (fun _ => none) (fun _ => none)
        (tapeAt 0 ((pre ++ encPush p) ++ frame nextReg ++ suf)) 0 1
        ((pre ++ encPush p).length : ℤ) (stk ++ p.toList) := by
    have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
      (st := some (.readPush1 b0)) (t0 := fun _ => none) (t1 := fun _ => none)
      (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := (pre.length + 1 : ℤ)) (stk := stk)
      (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := p)
      (st' := some .copyFrameTag)
    have hp2 : ((pre.length : ℤ) + 1) + (1 : ℤ) = ((pre ++ encPush p).length : ℤ) := by
      simp [hp_len]; ring
    have hact_eq : (compileAROSM tm).stepDet (.readPush1 b0) cMid =
        (mkAct 0 (none, 0) (none, 0) (none, 1) p (some .copyFrameTag)).apply cMid := by
      simp only [AROSM.stepDet_eq, compileAROSM_trDet, cMid, cfg_workTapeSymbols_eq,
        stdCfg_workTapes, stdCfg_workTapePos, hw1, Option.getD_some, hb_push]
    rw [hact_eq, hstep]
    simp only [SignType.coe_one, SignType.coe_zero, add_zero, hp2, hout_eq]
  have hcopy := detSteps_copyFrame tm input (pre ++ encPush p) nextReg suf (stk ++ p.toList)
    (S := S) (by simp [out, List.length_append] at hS ⊢; omega)
  have hclr := detSteps_clrOutAndRewReg tm input nextReg
    ((pre ++ encPush p) ++ frame nextReg ++ suf) (stk ++ p.toList)
    (p2 := (pre ++ encPush p).length + (frame nextReg).length) (S := S)
    (by simp; omega) (by simp [length_frame]; omega)
    (by simp [out, List.length_append] at hS ⊢; omega)
  have hd2 : DetSteps (compileAROSM tm) input S
      ((compileAROSM tm).stepDet (.readPush1 b0) cMid)
      (loopCfg tm input nextReg (stk ++ p.toList)) := by
    rw [hmid_step]
    exact hcopy.trans (by simpa [Nat.cast_add] using hclr)
  refine ⟨cMid, hd1, .readPush1 b0, rfl, rfl, hsp_mid, hd2, rfl, ?_⟩
  rw [hmid_step]; rfl


end

end Papers.arxiv_2208_12543
