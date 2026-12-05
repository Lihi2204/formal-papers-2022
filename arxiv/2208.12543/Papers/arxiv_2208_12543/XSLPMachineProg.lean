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
import Papers.arxiv_2208_12543.XSLPMachineProgSim
import Papers.arxiv_2208_12543.XSLPMachineProgPhases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# High-Level AROSM Program Compiler (`exists_compiled_AROSM`)

Forward and backward compilation theorems connecting `ProgTree` to `compileAROSM tm`.
-/

namespace Papers.arxiv_2208_12543

open Turing Turing.MultiTapeTM

public section

/-! ### Master forward & backward compilation theorems -/

/-- **Forward Compilation Theorem**: given a `ProgTree` for `step` on `input` where `tm` tidily
computes `encAROSMCmd encBits (step (reg, input))` within space `S` at every visited register `reg`
(and every visited register/command satisfies the space bound `S`), `compileAROSM tm` admits a
`ForallCompTree` with identical acceptance, stack size, nondeterminism, conondeterminism,
alternation, and contraction, and working space at most `S`. -/
theorem compileAROSM_of_progTree {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (step : List Bool × List Bool → AROSMCmd (List Bool)) (input : List Bool) (S : ℕ)
    (hS2 : 2 ≤ S)
    (T : ProgTree step input [] [])
    (hregs : T.AllRegs fun reg =>
      ∃ t s, tm.ComputesTidilyInTimeAndSpace (frame reg ++ input)
        (encCmdBits encBits (step (reg, input))) t s ∧
        s ≤ S ∧
        (frame reg).length + 1 ≤ S ∧
        (encCmdBits encBits (step (reg, input))).length + 2 ≤ S) :
    ∃ U : ForallCompTree (compileAROSM tm) input ((compileAROSM tm).initCfg input),
      (U.Accepting ↔ T.Accepting) ∧
      U.workingSpace ≤ S ∧
      U.stackSize = T.stackSize ∧
      U.nondeterminism = T.nondeterminism ∧
      U.conondeterminism = T.conondeterminism ∧
      U.alternation = T.alternation ∧
      U.contraction = T.contraction := by
  suffices hmain : ∀ {reg stk : List Bool} (T : ProgTree step input reg stk), (T.AllRegs fun r =>
        ∃ t s, tm.ComputesTidilyInTimeAndSpace (frame r ++ input)
          (encCmdBits encBits (step (r, input))) t s ∧
          s ≤ S ∧ (frame r).length + 1 ≤ S ∧
          (encCmdBits encBits (step (r, input))).length + 2 ≤ S) →
      ∃ U : ForallCompTree (compileAROSM tm) input (loopCfg tm input reg stk),
        (U.Accepting ↔ T.Accepting) ∧
        U.workingSpace ≤ S ∧
        U.stackSize = T.stackSize ∧
        U.nondeterminism = T.nondeterminism ∧
        U.conondeterminism = T.conondeterminism ∧
        (∀ cur, ForallCompTree.alternationAux cur U = ProgTree.alternationAux cur T) ∧
        U.collectFromUnivBlock = T.collectFromUnivBlock ∧
        U.collectFromExistBlock = T.collectFromExistBlock by
    obtain ⟨U0, h1, h2, h3, h4, h5, h6, h7, _⟩ := hmain T hregs
    have hboot := (detSteps_boot tm input).mono (by omega : 1 ≤ S)
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, _⟩ := hboot.prependTree_props U0
    refine ⟨hboot.prependTree U0, p1.trans h1, ?_, p3.trans h3, p4.trans h4, p5.trans h5,
      (p6 none).trans (h6 none), congrArg OrderedTree.node (p7.trans h7)⟩
    exact p2.trans (max_le le_rfl h2)
  intro reg stk T
  induction T with
  | @halt reg stk idx hstep =>
    intro hreg
    obtain ⟨t, s, htidy, hs, hfr, hcmd⟩ := hreg
    set out := encCmdBits encBits (step (reg, input))
    have hout : out = [false, false] ++ encNat idx := by simp [out, hstep, encCmdBits_halt]
    have hlen_idx : (encNat idx).length + 2 = out.length := by
      rw [hout]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    have hsim := detSteps_simRun tm reg input out stk htidy hfr (by omega) hs
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by rw [hout]; simp) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S) (by simp [length_frame]) hfr
    have htag := detSteps_readTag tm input (encNat idx) stk (S := S) false false hS2
    have hcpy := detSteps_copyIdx tm input (encNat idx) stk (S := S) (by omega)
    have hchain := (((hsim.trans hrew).trans hclr).trans (by simpa [hout] using htag)).trans hcpy
    set cFin := stdCfg (k := k) (Q := Q) input none (tapeAt 0 (encNat idx)) (fun _ => none)
      (tapeAt 0 ([false, false] ++ encNat idx)) ((encNat idx).length : ℤ) 1
      (2 + (encNat idx).length : ℤ) stk
    have hqFin : cFin.state = none := rfl
    let leafU : ForallCompTree (compileAROSM tm) input cFin := .leaf hqFin
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := hchain.prependTree_props leafU
    have hacc : leafU.Accepting ↔ stk.getD idx false = true := by
      have htb : AROSM.tapePrefixBits (tapeAt 0 (encNat idx)) = encNat idx :=
        AROSM.tapePrefixBits_eq_of_cells (fun i hi => by simpa using tapeAt_get 0 (encNat idx) hi)
          (by simpa using tapeAt_after 0 (encNat idx))
      dsimp only [leafU]
      rw [ForallCompTree.Accepting_leaf, AROSM.acceptsFinal_eq, AROSM.finalIndex_unfold_eq]
      simp only [cFin, stdCfg_state, true_and, stdCfg_output, stdCfg_workTapes]
      rw [htb, encNat_apply, AROSM.bitsToNat_bits]
    refine ⟨hchain.prependTree leafU, p1.trans hacc, ?_, p3, p4, p5, p6, p7, p8⟩
    refine p2.trans (max_le le_rfl ?_)
    exact stdCfg_space_le (by omega) (by omega) (by omega)
  | @det reg stk p next hstep ch ih =>
    rintro ⟨hreg, hch⟩
    obtain ⟨t, s, htidy, hs, hfr, hcmd⟩ := hreg
    obtain ⟨Uch, c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih hch
    set out := encCmdBits encBits (step (reg, input))
    have hout : out = [false, true] ++ encPush p ++ frame next ++ [] := by
      simp [out, hstep, encCmdBits_det]
    have hsim := detSteps_simRun tm reg input out stk htidy hfr (by omega) hs
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by rw [hout]; simp) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S) (by simp [length_frame]) hfr
    have htag := detSteps_readTag tm input (encPush p ++ frame next) stk (S := S) false true hS2
    have hpre := ((hsim.trans hrew).trans hclr).trans (by simpa [hout] using htag)
    have hfr_next : (frame next).length + 1 ≤ S := by
      have : (frame next).length + 4 ≤ out.length + 2 := by
        rw [hout]
        cases p with
        | none => simp [encPush_none]
        | some b => cases b <;> simp [encPush_false, encPush_true]
      omega
    obtain ⟨cMid, d1, q, hq, hk, hspMid, d2, hmid_out, _⟩ :=
      execPushAndCopy tm input [false, true] next [] stk p (S := S) (by
        have hlen_eq : ([false, true] ++ encPush p ++ frame next ++ []).length = out.length := by
          rw [hout]
        omega)
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := d2.prependTree_props Uch
    let Umid : ForallCompTree (compileAROSM tm) input cMid := .det hq hk (d2.prependTree Uch)
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      (hpre.trans (by simpa [hout] using d1)).prependTree_props Umid
    have hstk_le : stk.length ≤ (stk ++ p.toList).length := by simp
    have hstk_ge : (stk ++ p.toList).length ≤ Uch.stackSize := by
      have hge : ∀ {x : (compileAROSM tm).Config input}
          (V : ForallCompTree (compileAROSM tm) input x), x.output.length ≤ V.stackSize := by
        intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      exact hge Uch
    refine ⟨_, r1.trans (q1.trans c1), ?_, ?_, r4.trans (q4.trans c4), r5.trans (q5.trans c5),
      fun cur => (r6 cur).trans ((q6 cur).trans (c6 cur)),
      r7.trans (q7.trans c7), r8.trans (q8.trans c8)⟩
    · refine r2.trans (max_le le_rfl ?_)
      simp only [Umid, ForallCompTree.workingSpace_det]
      exact max_le hspMid (q2.trans (max_le le_rfl c2))
    · simp only [r3, Umid, ForallCompTree.stackSize_det, hmid_out, q3, c3, ProgTree.stackSize_det]
  | @exist reg stk p0 p1 r0 r1 hstep b ch ih =>
    rintro ⟨hreg, hch⟩
    obtain ⟨t, s, htidy, hs, hfr, hcmd⟩ := hreg
    set out := encCmdBits encBits (step (reg, input))
    have hout : out = [true, false] ++ encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1 := by
      simp [out, hstep, encCmdBits_exist]
    have hsim := detSteps_simRun tm reg input out stk htidy hfr (by omega) hs
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by rw [hout]; simp) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S) (by simp [length_frame]) hfr
    have htag := detSteps_readTag tm input (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) stk
      (S := S) true false hS2
    set cBr := stdCfg (k := k) (Q := Q) input (some .branchExist) (fun _ => none) (fun _ => none)
      (tapeAt 0 out) 0 1 2 stk
    have hpre : DetSteps (compileAROSM tm) input S (loopCfg tm input reg stk) cBr :=
      ((hsim.trans hrew).trans hclr).trans (by
        have h1 : true :: false :: (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) = out := by
          simpa [List.append_assoc] using hout.symm
        change DetSteps _ _ _ _ (stdCfg input (some .branchExist) _ _ (tapeAt 0 out) 0 1 2 stk)
        rw [← h1]; exact htag)
    have hbr_step : (compileAROSM tm).stepBranch .branchExist b cBr =
        stdCfg input (some (if b then .skipPush0 else .readPush0)) (fun _ => none) (fun _ => none)
          (tapeAt 0 out) 0 1 2 stk := by
      simpa [cBr, AROSM.stepBranch_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet] using
        (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .branchExist) (t0 := fun _ => none) (t1 := fun _ => none)
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 0)) (out := none)
          (st' := some (if b then .skipPush0 else .readPush0)))
    have hbranch_tree :
        ∃ Usub : ForallCompTree (compileAROSM tm) input
          ((compileAROSM tm).stepBranch .branchExist b cBr), (Usub.Accepting ↔ ch.Accepting) ∧
          Usub.workingSpace ≤ S ∧
          Usub.stackSize = ch.stackSize ∧
          Usub.nondeterminism = ch.nondeterminism ∧
          Usub.conondeterminism = ch.conondeterminism ∧
          (∀ cur, ForallCompTree.alternationAux cur Usub = ProgTree.alternationAux cur ch) ∧
          Usub.collectFromUnivBlock = ch.collectFromUnivBlock ∧
          Usub.collectFromExistBlock = ch.collectFromExistBlock := by
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hbr_step ⊢
        obtain ⟨Uch, c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih hch
        have hlen_r0 : (frame r0).length + 1 ≤ S := by
          have : (frame r0).length + 2 ≤ out.length := by rw [hout]; simp; omega
          omega
        obtain ⟨cMid, d1, q, hq, hk, hspMid, d2, hmid_out, _⟩ :=
          execPushAndCopy tm input [true, false] r0 (encPush p1 ++ frame r1) stk p0 (S := S) (by
            have : ([true, false] ++ encPush p0 ++ frame r0 ++ (encPush p1 ++ frame r1)).length =
                out.length := by simp [hout, List.append_assoc]
            omega)
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := d2.prependTree_props Uch
        let Umid : ForallCompTree (compileAROSM tm) input cMid := .det hq hk (d2.prependTree Uch)
        have hd1' : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchExist false cBr) cMid := by
          rw [hbr_step]; simpa [hout, List.append_assoc] using d1
        obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hd1'.prependTree_props Umid
        have hstk_le : stk.length ≤ ch.stackSize := by
          have hge : ∀ {x : (compileAROSM tm).Config input}
              (V : ForallCompTree (compileAROSM tm) input x), x.output.length ≤ V.stackSize := by
            intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
              ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
              ForallCompTree.stackSize_univ]
          have := hge Uch; rw [c3] at this
          simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
        refine ⟨hd1'.prependTree Umid, r1.trans (q1.trans c1), ?_, ?_, r4.trans (q4.trans c4),
          r5.trans (q5.trans c5), fun cur => (r6 cur).trans ((q6 cur).trans (c6 cur)),
          r7.trans (q7.trans c7), r8.trans (q8.trans c8)⟩
        · exact r2.trans (max_le le_rfl (by
            simp only [Umid, ForallCompTree.workingSpace_det]
            exact max_le hspMid (q2.trans (max_le le_rfl c2))))
        · simp only [r3, Umid, ForallCompTree.stackSize_det, hmid_out, q3, c3]
          exact Nat.max_eq_right hstk_le
      | true =>
        simp only [↓reduceIte] at hbr_step ⊢
        obtain ⟨Uch, c1, c2, c3, c4, c5, c6, c7, c8⟩ := ih hch
        have hp0_len : (encPush p0).length = 2 := by
          cases p0 with | none => rfl | some x => cases x <;> rfl
        have hpre4 : ([true, false] ++ encPush p0).length = 4 := by simp [hp0_len]
        have hout_ge4 : 4 ≤ out.length := by rw [hout]; simp [hp0_len, length_frame]
        have hskip0 : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchExist true cBr)
            (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
              (tapeAt 0 out) 0 1 (([true, false] ++ encPush p0).length : ℤ) stk) := by
          rw [hbr_step]
          refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
          have hs1 : (compileAROSM tm).stepDet .skipPush0
              (stdCfg input (some .skipPush0) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 2 stk) =
              stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 3 stk := by
            simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
              compileAROSM_trDet, SignType.coe_one] using
              (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
                (st := some .skipPush0) (t0 := fun _ => none) (t1 := fun _ => none)
                (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
                (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
                (st' := some .skipPush1))
          rw [hs1]
          refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
          have hs2 : (compileAROSM tm).stepDet .skipPush1
              (stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 3 stk) =
              stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 (([true, false] ++ encPush p0).length : ℤ) stk := by
            have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
              (st := some .skipPush1) (t0 := fun _ => none) (t1 := fun _ => none)
              (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 3) (stk := stk)
              (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
              (st' := some .skipFrameTag)
            simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
              compileAROSM_trDet, SignType.coe_one, hp0_len] using hstep
          rw [hs2]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
        have hskipF := detSteps_skipFrame tm input ([true, false] ++ encPush p0) r0
          (encPush p1 ++ frame r1) stk (S := S) (by
            have : ([true, false] ++ encPush p0).length + (frame r0).length ≤ out.length := by
              rw [hout]; simp; omega
            omega)
        have hlen_r1 : (frame r1).length + 1 ≤ S := by
          have : (frame r1).length + 2 ≤ out.length := by rw [hout]; simp; omega
          omega
        obtain ⟨cMid, d1, q, hq, hk, hspMid, d2, hmid_out, _⟩ :=
          execPushAndCopy tm input ([true, false] ++ encPush p0 ++ frame r0) r1 [] stk p1 (S := S)
            (by
              have : (([true, false] ++ encPush p0 ++ frame r0) ++ encPush p1 ++ frame r1 ++
                  []).length = out.length := by simp [hout, List.append_assoc]
              omega)
        have hfull : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchExist true cBr) cMid :=
          (hskip0.trans (by simpa [hout, List.append_assoc] using hskipF)).trans (by
            convert d1 using 2
            · congr 1; simp [List.append_assoc]
            · simp [Nat.cast_add]; ring)
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := d2.prependTree_props Uch
        let Umid : ForallCompTree (compileAROSM tm) input cMid := .det hq hk (d2.prependTree Uch)
        obtain ⟨r1', r2', r3', r4', r5', r6', r7', r8'⟩ := hfull.prependTree_props Umid
        have hstk_le : stk.length ≤ ch.stackSize := by
          have hge : ∀ {x : (compileAROSM tm).Config input}
              (V : ForallCompTree (compileAROSM tm) input x), x.output.length ≤ V.stackSize := by
            intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
              ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
              ForallCompTree.stackSize_univ]
          have := hge Uch; rw [c3] at this
          simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
        refine ⟨hfull.prependTree Umid, r1'.trans (q1.trans c1), ?_, ?_, r4'.trans (q4.trans c4),
          r5'.trans (q5.trans c5), fun cur => (r6' cur).trans ((q6 cur).trans (c6 cur)),
          r7'.trans (q7.trans c7), r8'.trans (q8.trans c8)⟩
        · exact r2'.trans (max_le le_rfl (by
            simp only [Umid, ForallCompTree.workingSpace_det]
            exact max_le hspMid (q2.trans (max_le le_rfl c2))))
        · simp only [r3', Umid, ForallCompTree.stackSize_det, hmid_out, q3, c3]
          exact Nat.max_eq_right hstk_le
    obtain ⟨Usub, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hbranch_tree
    have hqBr : cBr.state = some .branchExist := rfl
    have hkBr : (compileAROSM tm).kind .branchExist = .exist := rfl
    let Ubr : ForallCompTree (compileAROSM tm) input cBr := .exist hqBr hkBr b Usub
    obtain ⟨p1', p2', p3', p4', p5', p6', p7', p8'⟩ := hpre.prependTree_props Ubr
    refine ⟨hpre.prependTree Ubr, p1'.trans s1, ?_, ?_, ?_, p5'.trans s5, ?_,
      p7'.trans (congrArg (fun x => [x]) s8), p8'.trans s8⟩
    · refine p2'.trans (max_le le_rfl ?_)
      simp only [Ubr, ForallCompTree.workingSpace_exist]
      exact max_le (stdCfg_space_le (by omega) (by omega) (by omega)) s2
    · rw [p3']
      simp only [Ubr, ForallCompTree.stackSize_exist, ProgTree.stackSize_exist, cBr,
        stdCfg_output, s3]
    · rw [p4']
      simp only [Ubr, ForallCompTree.nondeterminism_exist, ProgTree.nondeterminism_exist, s4]
    · intro cur; rw [p6' cur]
      simp only [Ubr, ForallCompTree.alternationAux_exist, ProgTree.alternationAux_exist, s6]
  | @univ reg stk p0 p1 r0 r1 hstep l r ihl ihr =>
    rintro ⟨hreg, hl, hr⟩
    obtain ⟨t, s, htidy, hs, hfr, hcmd⟩ := hreg
    obtain ⟨Ul, cl1, cl2, cl3, cl4, cl5, cl6, cl7, cl8⟩ := ihl hl
    obtain ⟨Ur, cr1, cr2, cr3, cr4, cr5, cr6, cr7, cr8⟩ := ihr hr
    set out := encCmdBits encBits (step (reg, input))
    have hout : out = [true, true] ++ encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1 := by
      simp [out, hstep, encCmdBits_univ]
    have hsim := detSteps_simRun tm reg input out stk htidy hfr (by omega) hs
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by rw [hout]; simp) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S) (by simp [length_frame]) hfr
    have htag := detSteps_readTag tm input (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) stk
      (S := S) true true hS2
    set cBr := stdCfg (k := k) (Q := Q) input (some .branchUniv) (fun _ => none) (fun _ => none)
      (tapeAt 0 out) 0 1 2 stk
    have hpre : DetSteps (compileAROSM tm) input S (loopCfg tm input reg stk) cBr :=
      ((hsim.trans hrew).trans hclr).trans (by
        have h1 : true :: true :: (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) = out := by
          simpa [List.append_assoc] using hout.symm
        change DetSteps _ _ _ _ (stdCfg input (some .branchUniv) _ _ (tapeAt 0 out) 0 1 2 stk)
        rw [← h1]; exact htag)
    have hbr_step : ∀ b : Bool, (compileAROSM tm).stepBranch .branchUniv b cBr =
        stdCfg input (some (if b then .skipPush0 else .readPush0)) (fun _ => none) (fun _ => none)
          (tapeAt 0 out) 0 1 2 stk := by
      intro b
      simpa [cBr, AROSM.stepBranch_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
        compileAROSM_trDet] using
        (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .branchUniv) (t0 := fun _ => none) (t1 := fun _ => none)
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 0)) (out := none)
          (st' := some (if b then .skipPush0 else .readPush0)))
    -- Left branch (`false`)
    have hlen_r0 : (frame r0).length + 1 ≤ S := by
      have : (frame r0).length + 2 ≤ out.length := by rw [hout]; simp; omega
      omega
    obtain ⟨cMidL, d1L, qL, hqL, hkL, hspMidL, d2L, hmidL_out, _⟩ :=
      execPushAndCopy tm input [true, true] r0 (encPush p1 ++ frame r1) stk p0 (S := S) (by
        have : ([true, true] ++ encPush p0 ++ frame r0 ++ (encPush p1 ++ frame r1)).length =
            out.length := by simp [hout, List.append_assoc]
        omega)
    obtain ⟨ql1, ql2, ql3, ql4, ql5, ql6, ql7, ql8⟩ := d2L.prependTree_props Ul
    let UmidL : ForallCompTree (compileAROSM tm) input cMidL := .det hqL hkL (d2L.prependTree Ul)
    have hd1L' : DetSteps (compileAROSM tm) input S
        ((compileAROSM tm).stepBranch .branchUniv false cBr) cMidL := by
      rw [hbr_step false]; simpa [hout, List.append_assoc] using d1L
    obtain ⟨rl1, rl2, rl3, rl4, rl5, rl6, rl7, rl8⟩ := hd1L'.prependTree_props UmidL
    have hstkL : stk.length ≤ l.stackSize := by
      have hge : ∀ {x : (compileAROSM tm).Config input}
          (V : ForallCompTree (compileAROSM tm) input x), x.output.length ≤ V.stackSize := by
        intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      have := hge Ul; rw [cl3] at this
      simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
    -- Right branch (`true`)
    have hp0_len : (encPush p0).length = 2 := by
      cases p0 with | none => rfl | some x => cases x <;> rfl
    have hpre4 : ([true, true] ++ encPush p0).length = 4 := by simp [hp0_len]
    have hout_ge4 : 4 ≤ out.length := by rw [hout]; simp [hp0_len, length_frame]
    have hskip0 : DetSteps (compileAROSM tm) input S
        ((compileAROSM tm).stepBranch .branchUniv true cBr)
        (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
          (tapeAt 0 out) 0 1 (([true, true] ++ encPush p0).length : ℤ) stk) := by
      rw [hbr_step true]
      simp only [↓reduceIte]
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
      have hs1 : (compileAROSM tm).stepDet .skipPush0
          (stdCfg input (some .skipPush0) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 2 stk) =
          stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 3 stk := by
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, SignType.coe_one] using
          (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
            (st := some .skipPush0) (t0 := fun _ => none) (t1 := fun _ => none)
            (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
            (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
            (st' := some .skipPush1))
      rw [hs1]
      refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
      have hs2 : (compileAROSM tm).stepDet .skipPush1
          (stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 3 stk) =
          stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 (([true, true] ++ encPush p0).length : ℤ) stk := by
        have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
          (st := some .skipPush1) (t0 := fun _ => none) (t1 := fun _ => none)
          (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 3) (stk := stk)
          (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
          (st' := some .skipFrameTag)
        simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
          compileAROSM_trDet, SignType.coe_one, hp0_len] using hstep
      rw [hs2]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
    have hskipF := detSteps_skipFrame tm input ([true, true] ++ encPush p0) r0
      (encPush p1 ++ frame r1) stk (S := S) (by
        have : ([true, true] ++ encPush p0).length + (frame r0).length ≤ out.length := by
          rw [hout]; simp; omega
        omega)
    have hlen_r1 : (frame r1).length + 1 ≤ S := by
      have : (frame r1).length + 2 ≤ out.length := by rw [hout]; simp; omega
      omega
    obtain ⟨cMidR, d1R, qR, hqR, hkR, hspMidR, d2R, hmidR_out, _⟩ :=
      execPushAndCopy tm input ([true, true] ++ encPush p0 ++ frame r0) r1 [] stk p1 (S := S) (by
        have : (([true, true] ++ encPush p0 ++ frame r0) ++ encPush p1 ++ frame r1 ++ []).length =
            out.length := by simp [hout, List.append_assoc]
        omega)
    have hfullR : DetSteps (compileAROSM tm) input S
        ((compileAROSM tm).stepBranch .branchUniv true cBr) cMidR :=
      (hskip0.trans (by simpa [hout, List.append_assoc] using hskipF)).trans (by
        convert d1R using 2
        · congr 1; simp [List.append_assoc]
        · simp [Nat.cast_add]; ring)
    obtain ⟨qr1, qr2, qr3, qr4, qr5, qr6, qr7, qr8⟩ := d2R.prependTree_props Ur
    let UmidR : ForallCompTree (compileAROSM tm) input cMidR := .det hqR hkR (d2R.prependTree Ur)
    obtain ⟨rr1, rr2, rr3, rr4, rr5, rr6, rr7, rr8⟩ := hfullR.prependTree_props UmidR
    have hstkR : stk.length ≤ r.stackSize := by
      have hge : ∀ {x : (compileAROSM tm).Config input}
          (V : ForallCompTree (compileAROSM tm) input x), x.output.length ≤ V.stackSize := by
        intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf, ForallCompTree.stackSize_det,
          ForallCompTree.stackSize_exist, ForallCompTree.stackSize_univ]
      have := hge Ur; rw [cr3] at this
      simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
    have hqBr : cBr.state = some .branchUniv := rfl
    have hkBr : (compileAROSM tm).kind .branchUniv = .univ := rfl
    let Ubr : ForallCompTree (compileAROSM tm) input cBr :=
      .univ hqBr hkBr (hd1L'.prependTree UmidL) (hfullR.prependTree UmidR)
    obtain ⟨p1', p2', p3', p4', p5', p6', p7', p8'⟩ := hpre.prependTree_props Ubr
    refine ⟨hpre.prependTree Ubr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact p1'.trans (and_congr (rl1.trans (ql1.trans cl1)) (rr1.trans (qr1.trans cr1)))
    · refine p2'.trans (max_le le_rfl ?_)
      simp only [Ubr, ForallCompTree.workingSpace_univ]
      refine max_le (stdCfg_space_le (by omega) (by omega) (by omega)) (max_le ?_ ?_)
      · exact rl2.trans (max_le le_rfl (by
          simp only [UmidL, ForallCompTree.workingSpace_det]
          exact max_le hspMidL (ql2.trans (max_le le_rfl cl2))))
      · exact rr2.trans (max_le le_rfl (by
          simp only [UmidR, ForallCompTree.workingSpace_det]
          exact max_le hspMidR (qr2.trans (max_le le_rfl cr2))))
    · rw [p3']
      simp only [Ubr, ForallCompTree.stackSize_univ]
      rw [rl3, rr3]
      simp only [cBr, stdCfg_output, UmidL, UmidR, ForallCompTree.stackSize_det, hmidL_out,
        hmidR_out, ql3, qr3, cl3, cr3, ProgTree.stackSize_univ, Nat.max_eq_right hstkL,
        Nat.max_eq_right hstkR]
    · rw [p4']
      simp only [Ubr, ForallCompTree.nondeterminism_univ, rl4, rr4, UmidL, UmidR,
        ForallCompTree.nondeterminism_det, ql4, qr4, cl4, cr4, ProgTree.nondeterminism_univ]
    · rw [p5']
      simp only [Ubr, ForallCompTree.conondeterminism_univ, rl5, rr5, UmidL, UmidR,
        ForallCompTree.conondeterminism_det, ql5, qr5, cl5, cr5, ProgTree.conondeterminism_univ]
    · intro cur
      rw [p6' cur]
      simp only [Ubr, ForallCompTree.alternationAux_univ, rl6, rr6, UmidL, UmidR,
        ForallCompTree.alternationAux_det, ql6, qr6, cl6, cr6, ProgTree.alternationAux_univ]
    · rw [p7']
      simp only [Ubr, ForallCompTree.collectFromUnivBlock_univ, rl7, rr7, UmidL, UmidR,
        ForallCompTree.collectFromUnivBlock_det, ql7, qr7, cl7, cr7,
        ProgTree.collectFromUnivBlock_univ]
    · rw [p8']
      simp only [Ubr, ForallCompTree.collectFromExistBlock_univ, rl7, rr7, UmidL, UmidR,
        ForallCompTree.collectFromUnivBlock_det, ql7, qr7, cl7, cr7,
        ProgTree.collectFromExistBlock_univ]

/-- Helper measuring structural node count of a `ForallCompTree` (for well-founded recursion in
`progTree_of_compileAROSM`). -/
private def treeSize {k : ℕ} {State : Type} {M : AROSM k State} {input : List Bool} :
    ∀ {c : M.Config input}, ForallCompTree M input c → ℕ
  | _, .leaf _ => 1
  | _, .det _ _ ch => 1 + treeSize ch
  | _, .exist _ _ _ ch => 1 + treeSize ch
  | _, .univ _ _ l r => 1 + treeSize l + treeSize r

private theorem treeSize_peelTree_le {k : ℕ} {State : Type} {M : AROSM k State}
    {input : List Bool} {S : ℕ} {c₁ c₂ : M.Config input}
    (d : DetSteps M input S c₁ c₂) (T : ForallCompTree M input c₁) :
    treeSize (d.peelTree T) ≤ treeSize T := by
  induction d with
  | refl _ => exact le_rfl
  | @step c c' q hq hk _ _ rest ih =>
    cases T with
    | leaf hfinal => exact absurd (hq.symm.trans hfinal) (Option.some_ne_none _)
    | @det _ q' hq' _ ch =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq
      exact (ih ch).trans (by simp [treeSize])
    | @exist _ q' hq' hk' _ _ =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq; exact absurd (hk'.symm.trans hk) (by decide)
    | @univ _ q' hq' hk' _ _ =>
      have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
      subst hqq; exact absurd (hk'.symm.trans hk) (by decide)

/-- **Backward Extraction Theorem (with valid-register invariant)**: if `Valid` contains `[]`, is
closed under `step (·, input)`, and `tm` tidily computes `encCmdBits encBits (step (reg, input))`
for every `Valid` register `reg`, then ANY `ForallCompTree` of `compileAROSM tm` on `input`
extracts a `ProgTree` for `step` on `input` with identical acceptance, stack size, nondeterminism,
conondeterminism, alternation, and contraction. -/
theorem progTree_of_compileAROSM_valid {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (step : List Bool × List Bool → AROSMCmd (List Bool)) (input : List Bool)
    (Valid : List Bool → Prop) (hvalid0 : Valid [])
    (hclosed : ∀ reg, Valid reg →
      match step (reg, input) with
      | .halt _ => True
      | .det _ next => Valid next
      | .exist _ r0 _ r1 => Valid r0 ∧ Valid r1
      | .univ _ r0 _ r1 => Valid r0 ∧ Valid r1)
    (htidy_all : ∀ reg : List Bool, Valid reg → ∃ t s,
      tm.ComputesTidilyInTimeAndSpace (frame reg ++ input)
        (encCmdBits encBits (step (reg, input))) t s)
    (U : ForallCompTree (compileAROSM tm) input ((compileAROSM tm).initCfg input)) :
    ∃ T : ProgTree step input [] [], (T.Accepting ↔ U.Accepting) ∧
      T.stackSize = U.stackSize ∧
      T.nondeterminism = U.nondeterminism ∧
      T.conondeterminism = U.conondeterminism ∧
      T.alternation = U.alternation ∧
      T.contraction = U.contraction := by
  suffices hmain : ∀ (N : ℕ) (reg stk : List Bool)
      (U : ForallCompTree (compileAROSM tm) input (loopCfg tm input reg stk)), Valid reg →
      treeSize U ≤ N →
      ∃ T : ProgTree step input reg stk, (T.Accepting ↔ U.Accepting) ∧
        T.stackSize = U.stackSize ∧
        T.nondeterminism = U.nondeterminism ∧
        T.conondeterminism = U.conondeterminism ∧
        (∀ cur, ProgTree.alternationAux cur T = ForallCompTree.alternationAux cur U) ∧
        T.collectFromUnivBlock = U.collectFromUnivBlock ∧
        T.collectFromExistBlock = U.collectFromExistBlock by
    have hboot := detSteps_boot tm input
    obtain ⟨p1, p2, p3, p4, p5, p6, _⟩ := hboot.peelTree_props U
    obtain ⟨T, t1, t2, t3, t4, t5, t6, _⟩ := hmain _ [] [] (hboot.peelTree U) hvalid0 le_rfl
    exact ⟨T, t1.trans p1, t2.trans p2, t3.trans p3, t4.trans p4,
      (t5 none).trans (p5 none), congrArg OrderedTree.node (t6.trans p6)⟩
  intro N
  induction N with
  | zero =>
    intro reg stk U _ hN
    cases U <;> simp [treeSize] at hN
  | succ N ih =>
    intro reg stk U hval hN
    obtain ⟨t, s, htidy⟩ := htidy_all reg hval
    have hcl := hclosed reg hval
    set out := encCmdBits encBits (step (reg, input))
    set S := s + (frame reg).length + out.length + 10
    have hsim := detSteps_simRun tm reg input out stk (S := S) htidy
      (by omega) (by omega) (by omega)
    have hout_ge2 : 2 ≤ out.length := encCmdBits_length_ge_two encBits (step (reg, input))
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by omega) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S)
      (by simp [length_frame]) (by omega)
    cases hst : step (reg, input) with
    | halt idx =>
      have hout : out = [false, false] ++ encNat idx := by simp [out, hst, encCmdBits_halt]
      have hlen_idx : (encNat idx).length + 2 = out.length := by
        rw [hout]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have htag := detSteps_readTag tm input (encNat idx) stk (S := S) false false (by omega)
      have hcpy := detSteps_copyIdx tm input (encNat idx) stk (S := S) (by omega)
      have hchain := (((hsim.trans hrew).trans hclr).trans (by simpa [hout] using htag)).trans hcpy
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hchain.peelTree_props U
      set Ufin := hchain.peelTree U
      cases hU : Ufin with
      | det hq _ _ => simp [stdCfg_state] at hq
      | exist hq _ _ _ => simp [stdCfg_state] at hq
      | univ hq _ _ _ => simp [stdCfg_state] at hq
      | leaf _ =>
        have hacc : stk.getD idx false = true ↔ Ufin.Accepting := by
          rw [hU]
          simp only [ForallCompTree.Accepting_leaf, AROSM.acceptsFinal_eq,
            stdCfg_state, stdCfg_output, true_and]
          have htb : AROSM.tapePrefixBits (tapeAt 0 (encNat idx)) = encNat idx :=
            AROSM.tapePrefixBits_eq_of_cells
              (fun i hi => by simpa using tapeAt_get 0 (encNat idx) hi)
              (by simpa using tapeAt_after 0 (encNat idx))
          rw [AROSM.finalIndex_unfold_eq]
          change _ ↔
            stk.getD (AROSM.bitsToNat (AROSM.tapePrefixBits (tapeAt 0 (encNat idx)))) false = true
          rw [htb, encNat_apply, AROSM.bitsToNat_bits]
        refine ⟨.halt hst, hacc.trans p1, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← p2, hU]; rfl
        · rw [← p3, hU]; rfl
        · rw [← p4, hU]; rfl
        · intro cur; rw [← p5 cur, hU]; rfl
        · rw [← p6, hU]; rfl
        · rw [← p7, hU]; rfl
    | det p next =>
      have hout : out = [false, true] ++ encPush p ++ frame next ++ [] := by
        simp [out, hst, encCmdBits_det]
      have htag := detSteps_readTag tm input (encPush p ++ frame next) stk (S := S) false true
        (by omega)
      have hpre := ((hsim.trans hrew).trans hclr).trans (by simpa [hout] using htag)
      obtain ⟨cMid, d1, q, hq, hk, _, d2, hmid_out, _⟩ :=
        execPushAndCopy tm input [false, true] next [] stk p (S := S) (by
          have : ([false, true] ++ encPush p ++ frame next ++ []).length = out.length := by
            rw [hout]
          have : (frame next).length ≤ out.length := by rw [hout]; simp; omega
          omega)
      have hfull1 := hpre.trans (by simpa [hout] using d1)
      obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hfull1.peelTree_props U
      have hsz1 := treeSize_peelTree_le hfull1 U
      set Umid := hfull1.peelTree U
      cases hUm : Umid with
      | leaf hfin => exact absurd (hq.symm.trans hfin) (Option.some_ne_none _)
      | exist hq' hk' _ _ =>
        have := Option.some.inj (hq'.symm.trans hq); subst this
        exact absurd (hk'.symm.trans hk) (by decide)
      | univ hq' hk' _ _ =>
        have := Option.some.inj (hq'.symm.trans hq); subst this
        exact absurd (hk'.symm.trans hk) (by decide)
      | @det _ q' hq' _ chU =>
        have hqq : q' = q := Option.some.inj (hq'.symm.trans hq)
        subst hqq
        have hsz_ch : treeSize chU ≤ N := by
          have : treeSize Umid = 1 + treeSize chU := by rw [hUm]; rfl
          omega
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := d2.peelTree_props chU
        have hsz2 := treeSize_peelTree_le d2 chU
        obtain ⟨Tch, c1, c2, c3, c4, c5, c6, c7⟩ := ih next (stk ++ p.toList) (d2.peelTree chU)
          (by simpa [hst] using hcl) (hsz2.trans hsz_ch)
        refine ⟨.det hst Tch, c1.trans (q1.trans (by rw [← p1, hUm]; rfl)), ?_,
          c3.trans (q3.trans (by rw [← p3, hUm]; rfl)),
          c4.trans (q4.trans (by rw [← p4, hUm]; rfl)),
          fun cur => (c5 cur).trans ((q5 cur).trans (by rw [← p5 cur, hUm]; rfl)),
          c6.trans (q6.trans (by rw [← p6, hUm]; rfl)),
          c7.trans (q7.trans (by rw [← p7, hUm]; rfl))⟩
        rw [← p2, hUm]
        simp only [ProgTree.stackSize_det, ForallCompTree.stackSize_det, hmid_out, c2, q2]
    | exist p0 r0 p1 r1 =>
      have hout : out = [true, false] ++ encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1 := by
        simp [out, hst, encCmdBits_exist]
      have htag := detSteps_readTag tm input (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1)
        stk (S := S) true false (by omega)
      have hpre : DetSteps (compileAROSM tm) input S (loopCfg tm input reg stk)
          (stdCfg input (some .branchExist) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 2 stk) :=
        ((hsim.trans hrew).trans hclr).trans (by
          have h1 : true :: false :: (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) = out := by
            simpa [List.append_assoc] using hout.symm
          rw [← h1]; exact htag)
      obtain ⟨p1', p2', p3', p4', p5', p6', p7'⟩ := hpre.peelTree_props U
      have hsz1 := treeSize_peelTree_le hpre U
      set Ubr := hpre.peelTree U
      cases hUb : Ubr with
      | leaf hfin => simp [stdCfg_state] at hfin
      | det hq' hk' _ =>
        have : _ = ProgState.branchExist := Option.some.inj hq'.symm
        subst this; simp [compileAROSM_kind] at hk'
      | univ hq' hk' _ _ =>
        have : _ = ProgState.branchExist := Option.some.inj hq'.symm
        subst this; simp [compileAROSM_kind] at hk'
      | @exist _ q' hq' _ b chU =>
        have hqq : q' = .branchExist := Option.some.inj hq'.symm
        subst hqq
        have hsz_ch : treeSize chU ≤ N := by
          have : treeSize Ubr = 1 + treeSize chU := by rw [hUb]; rfl
          omega
        have hbr_step : (compileAROSM tm).stepBranch .branchExist b
            (stdCfg input (some .branchExist) (fun _ => none) (fun _ => none)
              (tapeAt 0 out) 0 1 2 stk) =
            stdCfg input (some (if b then .skipPush0 else .readPush0))
              (fun _ => none) (fun _ => none) (tapeAt 0 out) 0 1 2 stk := by
          simpa [AROSM.stepBranch_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet] using
            (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
              (st := some .branchExist) (t0 := fun _ => none) (t1 := fun _ => none)
              (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
              (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 0)) (out := none)
              (st' := some (if b then .skipPush0 else .readPush0)))
        have hex_sub :
            ∃ Tch : ProgTree step input (if b then r1 else r0)
              (stk ++ (if b then p1 else p0).toList), (Tch.Accepting ↔ chU.Accepting) ∧
              Tch.stackSize = chU.stackSize ∧
              Tch.nondeterminism = chU.nondeterminism ∧
              Tch.conondeterminism = chU.conondeterminism ∧
              (∀ cur, ProgTree.alternationAux cur Tch = ForallCompTree.alternationAux cur chU) ∧
              Tch.collectFromUnivBlock = chU.collectFromUnivBlock ∧
              Tch.collectFromExistBlock = chU.collectFromExistBlock := by
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hbr_step ⊢
            obtain ⟨cMid, d1, q, hq, hk, _, d2, hmid_out, _⟩ :=
              execPushAndCopy tm input [true, false] r0 (encPush p1 ++ frame r1) stk p0 (S := S)
                (by
                  have : ([true, false] ++ encPush p0 ++ frame r0 ++
                      (encPush p1 ++ frame r1)).length = out.length := by
                    simp [hout, List.append_assoc]
                  have : (frame r0).length ≤ out.length := by rw [hout]; simp; omega
                  omega)
            have hd1' : DetSteps (compileAROSM tm) input S
                ((compileAROSM tm).stepBranch .branchExist false
                  (stdCfg input (some .branchExist) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 2 stk)) cMid := by
              rw [hbr_step]; simpa [hout, List.append_assoc] using d1
            obtain ⟨r1', r2', r3', r4', r5', r6', r7'⟩ := hd1'.peelTree_props chU
            have hsz2 := treeSize_peelTree_le hd1' chU
            set Um := hd1'.peelTree chU
            cases hUm : Um with
            | leaf hfin => exact absurd (hq.symm.trans hfin) (Option.some_ne_none _)
            | exist hq'' hk'' _ _ =>
              have := Option.some.inj (hq''.symm.trans hq); subst this
              exact absurd (hk''.symm.trans hk) (by decide)
            | univ hq'' hk'' _ _ =>
              have := Option.some.inj (hq''.symm.trans hq); subst this
              exact absurd (hk''.symm.trans hk) (by decide)
            | @det _ q'' hq'' _ ch2 =>
              have hqq'' : q'' = q := Option.some.inj (hq''.symm.trans hq)
              subst hqq''
              have hsz3 : treeSize (d2.peelTree ch2) ≤ N := by
                have h1 := treeSize_peelTree_le d2 ch2
                have h2 : treeSize Um = 1 + treeSize ch2 := by rw [hUm]; rfl
                omega
              obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := d2.peelTree_props ch2
              obtain ⟨Tch, c1, c2, c3, c4, c5, c6, c7⟩ := ih r0 (stk ++ p0.toList)
                (d2.peelTree ch2) (by rw [hst] at hcl; exact hcl.1) hsz3
              have hstk_le : stk.length ≤ ch2.stackSize := by
                have hge : ∀ {x : (compileAROSM tm).Config input}
                    (V : ForallCompTree (compileAROSM tm) input x),
                    x.output.length ≤ V.stackSize := by
                  intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
                    ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
                    ForallCompTree.stackSize_univ]
                have := hge (d2.peelTree ch2)
                rw [q2] at this
                simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
              refine ⟨Tch, c1.trans (q1.trans (by rw [← r1', hUm]; rfl)), ?_,
                c3.trans (q3.trans (by rw [← r3', hUm]; rfl)),
                c4.trans (q4.trans (by rw [← r4', hUm]; rfl)),
                fun cur => (c5 cur).trans ((q5 cur).trans (by rw [← r5' cur, hUm]; rfl)),
                c6.trans (q6.trans (by rw [← r6', hUm]; rfl)),
                c7.trans (q7.trans (by rw [← r7', hUm]; rfl))⟩
              rw [← r2', hUm]; simp only [ForallCompTree.stackSize_det, hmid_out, c2, q2]
              exact (Nat.max_eq_right hstk_le).symm
          | true =>
            simp only [↓reduceIte] at hbr_step ⊢
            have hp0_len : (encPush p0).length = 2 := by
              cases p0 with | none => rfl | some x => cases x <;> rfl
            have hpre4 : ([true, false] ++ encPush p0).length = 4 := by simp [hp0_len]
            have hskip0 : DetSteps (compileAROSM tm) input S
                ((compileAROSM tm).stepBranch .branchExist true
                  (stdCfg input (some .branchExist) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 2 stk))
                (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
                  (tapeAt 0 out) 0 1 (([true, false] ++ encPush p0).length : ℤ) stk) := by
              rw [hbr_step]
              refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
              have hs1 : (compileAROSM tm).stepDet .skipPush0
                  (stdCfg input (some .skipPush0) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 2 stk) =
                  stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 3 stk := by
                simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
                  compileAROSM_trDet, SignType.coe_one] using
                  (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
                    (st := some .skipPush0) (t0 := fun _ => none) (t1 := fun _ => none)
                    (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
                    (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
                    (st' := some .skipPush1))
              rw [hs1]
              refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
              have hs2 : (compileAROSM tm).stepDet .skipPush1
                  (stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 3 stk) =
                  stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 (([true, false] ++ encPush p0).length : ℤ) stk := by
                have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
                  (st := some .skipPush1) (t0 := fun _ => none) (t1 := fun _ => none)
                  (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 3) (stk := stk)
                  (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
                  (st' := some .skipFrameTag)
                simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
                  compileAROSM_trDet, SignType.coe_one, hp0_len] using hstep
              rw [hs2]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
            have hskipF := detSteps_skipFrame tm input ([true, false] ++ encPush p0) r0
              (encPush p1 ++ frame r1) stk (S := S) (by
                have : ([true, false] ++ encPush p0).length + (frame r0).length ≤ out.length := by
                  rw [hout]; simp; omega
                omega)
            obtain ⟨cMid, d1, q, hq, hk, _, d2, hmid_out, _⟩ :=
              execPushAndCopy tm input ([true, false] ++ encPush p0 ++ frame r0) r1 [] stk p1
                (S := S) (by
                  have : (([true, false] ++ encPush p0 ++ frame r0) ++ encPush p1 ++ frame r1 ++
                      []).length = out.length := by simp [hout, List.append_assoc]
                  have : (frame r1).length ≤ out.length := by rw [hout]; simp; omega
                  omega)
            have hfull : DetSteps (compileAROSM tm) input S
                ((compileAROSM tm).stepBranch .branchExist true
                  (stdCfg input (some .branchExist) (fun _ => none) (fun _ => none)
                    (tapeAt 0 out) 0 1 2 stk)) cMid :=
              (hskip0.trans (by simpa [hout, List.append_assoc] using hskipF)).trans (by
                convert d1 using 2
                · congr 1; simp [List.append_assoc]
                · simp [Nat.cast_add]; ring)
            obtain ⟨r1', r2', r3', r4', r5', r6', r7'⟩ := hfull.peelTree_props chU
            have hsz2 := treeSize_peelTree_le hfull chU
            set Um := hfull.peelTree chU
            cases hUm : Um with
            | leaf hfin => exact absurd (hq.symm.trans hfin) (Option.some_ne_none _)
            | exist hq'' hk'' _ _ =>
              have := Option.some.inj (hq''.symm.trans hq); subst this
              exact absurd (hk''.symm.trans hk) (by decide)
            | univ hq'' hk'' _ _ =>
              have := Option.some.inj (hq''.symm.trans hq); subst this
              exact absurd (hk''.symm.trans hk) (by decide)
            | @det _ q'' hq'' _ ch2 =>
              have hqq'' : q'' = q := Option.some.inj (hq''.symm.trans hq)
              subst hqq''
              have hsz3 : treeSize (d2.peelTree ch2) ≤ N := by
                have h1 := treeSize_peelTree_le d2 ch2
                have h2 : treeSize Um = 1 + treeSize ch2 := by rw [hUm]; rfl
                omega
              obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := d2.peelTree_props ch2
              obtain ⟨Tch, c1, c2, c3, c4, c5, c6, c7⟩ := ih r1 (stk ++ p1.toList)
                (d2.peelTree ch2) (by rw [hst] at hcl; exact hcl.2) hsz3
              have hstk_le : stk.length ≤ ch2.stackSize := by
                have hge : ∀ {x : (compileAROSM tm).Config input}
                    (V : ForallCompTree (compileAROSM tm) input x),
                    x.output.length ≤ V.stackSize := by
                  intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
                    ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
                    ForallCompTree.stackSize_univ]
                have := hge (d2.peelTree ch2)
                rw [q2] at this
                simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
              refine ⟨Tch, c1.trans (q1.trans (by rw [← r1', hUm]; rfl)), ?_,
                c3.trans (q3.trans (by rw [← r3', hUm]; rfl)),
                c4.trans (q4.trans (by rw [← r4', hUm]; rfl)),
                fun cur => (c5 cur).trans ((q5 cur).trans (by rw [← r5' cur, hUm]; rfl)),
                c6.trans (q6.trans (by rw [← r6', hUm]; rfl)),
                c7.trans (q7.trans (by rw [← r7', hUm]; rfl))⟩
              rw [← r2', hUm]; simp only [ForallCompTree.stackSize_det, hmid_out, c2, q2]
              exact (Nat.max_eq_right hstk_le).symm
        obtain ⟨Tch, s1, s2, s3, s4, s5, s6, s7⟩ := hex_sub
        refine ⟨.exist hst b Tch, s1.trans (by rw [← p1', hUb]; rfl), ?_, ?_,
          s4.trans (by rw [← p4', hUb]; rfl), ?_,
          (congrArg (fun x => [x]) s7).trans (by rw [← p6', hUb]; rfl),
          s7.trans (by rw [← p7', hUb]; rfl)⟩
        · rw [← p2', hUb]; simp [ProgTree.stackSize_exist, ForallCompTree.stackSize_exist,
          stdCfg_output, s2]
        · rw [← p3', hUb]; simp [ProgTree.nondeterminism_exist,
          ForallCompTree.nondeterminism_exist, s3]
        · intro cur; rw [← p5' cur, hUb]
          simp [ProgTree.alternationAux_exist, ForallCompTree.alternationAux_exist, s5]
    | univ p0 r0 p1 r1 =>
      have hout : out = [true, true] ++ encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1 := by
        simp [out, hst, encCmdBits_univ]
      have htag := detSteps_readTag tm input (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1)
        stk (S := S) true true (by omega)
      have hpre : DetSteps (compileAROSM tm) input S (loopCfg tm input reg stk)
          (stdCfg input (some .branchUniv) (fun _ => none) (fun _ => none)
            (tapeAt 0 out) 0 1 2 stk) :=
        ((hsim.trans hrew).trans hclr).trans (by
          have h1 : true :: true :: (encPush p0 ++ frame r0 ++ encPush p1 ++ frame r1) = out := by
            simpa [List.append_assoc] using hout.symm
          rw [← h1]; exact htag)
      obtain ⟨p1', p2', p3', p4', p5', p6', p7'⟩ := hpre.peelTree_props U
      have hsz1 := treeSize_peelTree_le hpre U
      set Ubr := hpre.peelTree U
      cases hUb : Ubr with
      | leaf hfin => simp [stdCfg_state] at hfin
      | det hq' hk' _ =>
        have : _ = ProgState.branchUniv := Option.some.inj hq'.symm
        subst this; simp [compileAROSM_kind] at hk'
      | exist hq' hk' _ _ =>
        have : _ = ProgState.branchUniv := Option.some.inj hq'.symm
        subst this; simp [compileAROSM_kind] at hk'
      | @univ _ q' hq' _ chL chR =>
        have hqq : q' = .branchUniv := Option.some.inj hq'.symm
        subst hqq
        have hsz_L : treeSize chL ≤ N := by
          have : treeSize Ubr = 1 + treeSize chL + treeSize chR := by rw [hUb]; rfl
          omega
        have hsz_R : treeSize chR ≤ N := by
          have : treeSize Ubr = 1 + treeSize chL + treeSize chR := by rw [hUb]; rfl
          omega
        have hbr_step : ∀ b : Bool, (compileAROSM tm).stepBranch .branchUniv b
            (stdCfg input (some .branchUniv) (fun _ => none) (fun _ => none)
              (tapeAt 0 out) 0 1 2 stk) =
            stdCfg input (some (if b then .skipPush0 else .readPush0))
              (fun _ => none) (fun _ => none) (tapeAt 0 out) 0 1 2 stk := by
          intro b
          simpa [AROSM.stepBranch_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
            compileAROSM_trDet] using
            (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
              (st := some .branchUniv) (t0 := fun _ => none) (t1 := fun _ => none)
              (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
              (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 0)) (out := none)
              (st' := some (if b then .skipPush0 else .readPush0)))
        -- Left branch
        obtain ⟨cMidL, d1L, qL, hqL, hkL, _, d2L, hmidL_out, _⟩ :=
          execPushAndCopy tm input [true, true] r0 (encPush p1 ++ frame r1) stk p0 (S := S) (by
            have : ([true, true] ++ encPush p0 ++ frame r0 ++ (encPush p1 ++ frame r1)).length =
                out.length := by simp [hout, List.append_assoc]
            have : (frame r0).length ≤ out.length := by rw [hout]; simp; omega
            omega)
        have hd1L' : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchUniv false
              (stdCfg input (some .branchUniv) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 2 stk)) cMidL := by
          rw [hbr_step false]; simpa [hout, List.append_assoc] using d1L
        obtain ⟨rl1, rl2, rl3, rl4, rl5, rl6, rl7⟩ := hd1L'.peelTree_props chL
        have hszL2 := treeSize_peelTree_le hd1L' chL
        set UmL := hd1L'.peelTree chL
        have hLeft :
            ∃ Tl : ProgTree step input r0 (stk ++ p0.toList), (Tl.Accepting ↔ chL.Accepting) ∧
              Tl.stackSize = chL.stackSize ∧
              Tl.nondeterminism = chL.nondeterminism ∧
              Tl.conondeterminism = chL.conondeterminism ∧
              (∀ cur, ProgTree.alternationAux cur Tl = ForallCompTree.alternationAux cur chL) ∧
              Tl.collectFromUnivBlock = chL.collectFromUnivBlock := by
          cases hUmL : UmL with
          | leaf hfin => exact absurd (hqL.symm.trans hfin) (Option.some_ne_none _)
          | exist hq'' hk'' _ _ =>
            have := Option.some.inj (hq''.symm.trans hqL); subst this
            exact absurd (hk''.symm.trans hkL) (by decide)
          | univ hq'' hk'' _ _ =>
            have := Option.some.inj (hq''.symm.trans hqL); subst this
            exact absurd (hk''.symm.trans hkL) (by decide)
          | @det _ q'' hq'' _ ch2 =>
            have hqq'' : q'' = qL := Option.some.inj (hq''.symm.trans hqL)
            subst hqq''
            have hsz3 : treeSize (d2L.peelTree ch2) ≤ N := by
              have h1 := treeSize_peelTree_le d2L ch2
              have h2 : treeSize UmL = 1 + treeSize ch2 := by rw [hUmL]; rfl
              omega
            obtain ⟨q1, q2, q3, q4, q5, q6, _⟩ := d2L.peelTree_props ch2
            obtain ⟨Tl, c1, c2, c3, c4, c5, c6, _⟩ := ih r0 (stk ++ p0.toList)
              (d2L.peelTree ch2) (by rw [hst] at hcl; exact hcl.1) hsz3
            have hstk_le : stk.length ≤ ch2.stackSize := by
              have hge : ∀ {x : (compileAROSM tm).Config input}
                  (V : ForallCompTree (compileAROSM tm) input x),
                  x.output.length ≤ V.stackSize := by
                intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
                  ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
                  ForallCompTree.stackSize_univ]
              have := hge (d2L.peelTree ch2)
              rw [q2] at this
              simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
            refine ⟨Tl, c1.trans (q1.trans (by rw [← rl1, hUmL]; rfl)), ?_,
              c3.trans (q3.trans (by rw [← rl3, hUmL]; rfl)),
              c4.trans (q4.trans (by rw [← rl4, hUmL]; rfl)),
              fun cur => (c5 cur).trans ((q5 cur).trans (by rw [← rl5 cur, hUmL]; rfl)),
              c6.trans (q6.trans (by rw [← rl6, hUmL]; rfl))⟩
            rw [← rl2, hUmL]; simp only [ForallCompTree.stackSize_det, hmidL_out, c2, q2]
            exact (Nat.max_eq_right hstk_le).symm
        -- Right branch
        have hp0_len : (encPush p0).length = 2 := by
          cases p0 with | none => rfl | some x => cases x <;> rfl
        have hpre4 : ([true, true] ++ encPush p0).length = 4 := by simp [hp0_len]
        have hskip0 : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchUniv true
              (stdCfg input (some .branchUniv) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 2 stk))
            (stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
              (tapeAt 0 out) 0 1 (([true, true] ++ encPush p0).length : ℤ) stk) := by
          rw [hbr_step true]
          simp only [↓reduceIte]
          refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
          have hs1 : (compileAROSM tm).stepDet .skipPush0
              (stdCfg input (some .skipPush0) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 2 stk) =
              stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 3 stk := by
            simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
              compileAROSM_trDet, SignType.coe_one] using
              (mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
                (st := some .skipPush0) (t0 := fun _ => none) (t1 := fun _ => none)
                (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 2) (stk := stk)
                (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
                (st' := some .skipPush1))
          rw [hs1]
          refine DetSteps.step rfl rfl (stdCfg_space_le (by omega) (by omega) (by omega)) rfl ?_
          have hs2 : (compileAROSM tm).stepDet .skipPush1
              (stdCfg input (some .skipPush1) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 3 stk) =
              stdCfg input (some .skipFrameTag) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 (([true, true] ++ encPush p0).length : ℤ) stk := by
            have hstep := mkAct_apply_stdCfg (k := k) (Q := Q) (input := input)
              (st := some .skipPush1) (t0 := fun _ => none) (t1 := fun _ => none)
              (t2 := tapeAt 0 out) (p0 := 0) (p1 := 1) (p2 := 3) (stk := stk)
              (a0 := (none, 0)) (a1 := (none, 0)) (a2 := (none, 1)) (out := none)
              (st' := some .skipFrameTag)
            simpa [AROSM.stepDet_eq, compileAROSM_q₀, compileAROSM_kind, compileAROSM_trBranch,
              compileAROSM_trDet, SignType.coe_one, hp0_len] using hstep
          rw [hs2]; exact DetSteps.refl (stdCfg_space_le (by omega) (by omega) (by omega))
        have hskipF := detSteps_skipFrame tm input ([true, true] ++ encPush p0) r0
          (encPush p1 ++ frame r1) stk (S := S) (by
            have : ([true, true] ++ encPush p0).length + (frame r0).length ≤ out.length := by
              rw [hout]; simp; omega
            omega)
        obtain ⟨cMidR, d1R, qR, hqR, hkR, _, d2R, hmidR_out, _⟩ :=
          execPushAndCopy tm input ([true, true] ++ encPush p0 ++ frame r0) r1 [] stk p1 (S := S)
            (by
              have : (([true, true] ++ encPush p0 ++ frame r0) ++ encPush p1 ++ frame r1 ++
                  []).length = out.length := by simp [hout, List.append_assoc]
              have : (frame r1).length ≤ out.length := by rw [hout]; simp; omega
              omega)
        have hfullR : DetSteps (compileAROSM tm) input S
            ((compileAROSM tm).stepBranch .branchUniv true
              (stdCfg input (some .branchUniv) (fun _ => none) (fun _ => none)
                (tapeAt 0 out) 0 1 2 stk)) cMidR :=
          (hskip0.trans (by simpa [hout, List.append_assoc] using hskipF)).trans (by
            convert d1R using 2
            · congr 1; simp [List.append_assoc]
            · simp [Nat.cast_add]; ring)
        obtain ⟨rr1, rr2, rr3, rr4, rr5, rr6, rr7⟩ := hfullR.peelTree_props chR
        have hszR2 := treeSize_peelTree_le hfullR chR
        set UmR := hfullR.peelTree chR
        have hRight :
            ∃ Tr : ProgTree step input r1 (stk ++ p1.toList), (Tr.Accepting ↔ chR.Accepting) ∧
              Tr.stackSize = chR.stackSize ∧
              Tr.nondeterminism = chR.nondeterminism ∧
              Tr.conondeterminism = chR.conondeterminism ∧
              (∀ cur, ProgTree.alternationAux cur Tr = ForallCompTree.alternationAux cur chR) ∧
              Tr.collectFromUnivBlock = chR.collectFromUnivBlock := by
          cases hUmR : UmR with
          | leaf hfin => exact absurd (hqR.symm.trans hfin) (Option.some_ne_none _)
          | exist hq'' hk'' _ _ =>
            have := Option.some.inj (hq''.symm.trans hqR); subst this
            exact absurd (hk''.symm.trans hkR) (by decide)
          | univ hq'' hk'' _ _ =>
            have := Option.some.inj (hq''.symm.trans hqR); subst this
            exact absurd (hk''.symm.trans hkR) (by decide)
          | @det _ q'' hq'' _ ch2 =>
            have hqq'' : q'' = qR := Option.some.inj (hq''.symm.trans hqR)
            subst hqq''
            have hsz3 : treeSize (d2R.peelTree ch2) ≤ N := by
              have h1 := treeSize_peelTree_le d2R ch2
              have h2 : treeSize UmR = 1 + treeSize ch2 := by rw [hUmR]; rfl
              omega
            obtain ⟨q1, q2, q3, q4, q5, q6, _⟩ := d2R.peelTree_props ch2
            obtain ⟨Tr, c1, c2, c3, c4, c5, c6, _⟩ := ih r1 (stk ++ p1.toList)
              (d2R.peelTree ch2) (by rw [hst] at hcl; exact hcl.2) hsz3
            have hstk_le : stk.length ≤ ch2.stackSize := by
              have hge : ∀ {x : (compileAROSM tm).Config input}
                  (V : ForallCompTree (compileAROSM tm) input x),
                  x.output.length ≤ V.stackSize := by
                intro x V; cases V <;> simp [ForallCompTree.stackSize_leaf,
                  ForallCompTree.stackSize_det, ForallCompTree.stackSize_exist,
                  ForallCompTree.stackSize_univ]
              have := hge (d2R.peelTree ch2)
              rw [q2] at this
              simp only [loopCfg_eq, stdCfg_output, List.length_append] at this; omega
            refine ⟨Tr, c1.trans (q1.trans (by rw [← rr1, hUmR]; rfl)), ?_,
              c3.trans (q3.trans (by rw [← rr3, hUmR]; rfl)),
              c4.trans (q4.trans (by rw [← rr4, hUmR]; rfl)),
              fun cur => (c5 cur).trans ((q5 cur).trans (by rw [← rr5 cur, hUmR]; rfl)),
              c6.trans (q6.trans (by rw [← rr6, hUmR]; rfl))⟩
            rw [← rr2, hUmR]; simp only [ForallCompTree.stackSize_det, hmidR_out, c2, q2]
            exact (Nat.max_eq_right hstk_le).symm
        obtain ⟨Tl, sl1, sl2, sl3, sl4, sl5, sl6⟩ := hLeft
        obtain ⟨Tr, sr1, sr2, sr3, sr4, sr5, sr6⟩ := hRight
        refine ⟨.univ hst Tl Tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← p1', hUb]; exact and_congr sl1 sr1
        · rw [← p2', hUb]; simp [ProgTree.stackSize_univ, ForallCompTree.stackSize_univ,
          stdCfg_output, sl2, sr2]
        · rw [← p3', hUb]; simp [ProgTree.nondeterminism_univ,
          ForallCompTree.nondeterminism_univ, sl3, sr3]
        · rw [← p4', hUb]
          simp [ProgTree.conondeterminism_univ, ForallCompTree.conondeterminism_univ, sl4, sr4]
        · intro cur; rw [← p5' cur, hUb]
          simp [ProgTree.alternationAux_univ, ForallCompTree.alternationAux_univ, sl5, sr5]
        · rw [← p6', hUb]
          simp [ProgTree.collectFromUnivBlock_univ, ForallCompTree.collectFromUnivBlock_univ,
            sl6, sr6]
        · rw [← p7', hUb]
          simp [ProgTree.collectFromExistBlock_univ, ForallCompTree.collectFromExistBlock_univ,
            sl6, sr6]

/-- **Backward Extraction Theorem**: if `tm` tidily computes
`encCmdBits encBits (step (reg, input))` for every register `reg`, then ANY `ForallCompTree` of
`compileAROSM tm` on `input` extracts a `ProgTree` for `step` on `input` with identical acceptance,
stack size, nondeterminism, conondeterminism, alternation, and contraction. -/
theorem progTree_of_compileAROSM {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (step : List Bool × List Bool → AROSMCmd (List Bool)) (input : List Bool)
    (htidy_all : ∀ reg : List Bool, ∃ t s, tm.ComputesTidilyInTimeAndSpace (frame reg ++ input)
        (encCmdBits encBits (step (reg, input))) t s)
    (U : ForallCompTree (compileAROSM tm) input ((compileAROSM tm).initCfg input)) :
    ∃ T : ProgTree step input [] [], (T.Accepting ↔ U.Accepting) ∧
      T.stackSize = U.stackSize ∧
      T.nondeterminism = U.nondeterminism ∧
      T.conondeterminism = U.conondeterminism ∧
      T.alternation = U.alternation ∧
      T.contraction = U.contraction :=
  progTree_of_compileAROSM_valid tm step input (fun _ => True) trivial
    (fun reg _ => by cases step (reg, input) <;> simp)
    (fun reg _ => htidy_all reg) U

/-- Convenience wrapper: compile any `ComputableInTimeAndSpace` step function (automatically tidied
via `Cslib`'s `tidy false true`) into a concrete finite-state `AROSM` with exact forward and
backward `ProgTree` correspondence. -/
theorem exists_compiled_AROSM
    {step : List Bool × List Bool → AROSMCmd (List Bool)}
    {t s : List Bool × List Bool → ℕ}
    (hcomp : ComputableInTimeAndSpace step (encPair encBits encBits) (encAROSMCmd encBits) t s) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : AROSM k State) (c : ℕ), M.kind M.q₀ ≠ .exist ∧
      (∀ (input : List Bool) (S : ℕ) (T : ProgTree step input [] []), (T.AllRegs fun reg =>
          c * (s (reg, input) + 1) ≤ S ∧
          2 * reg.length + 2 ≤ S ∧
          (encCmdBits encBits (step (reg, input))).length + 2 ≤ S) →
        2 ≤ S →
        ∃ U : ForallCompTree M input (M.initCfg input), (U.Accepting ↔ T.Accepting) ∧
          U.workingSpace ≤ S ∧
          U.stackSize = T.stackSize ∧
          U.nondeterminism = T.nondeterminism ∧
          U.conondeterminism = T.conondeterminism ∧
          U.alternation = T.alternation ∧
          U.contraction = T.contraction) ∧
      (∀ (input : List Bool) (U : ForallCompTree M input (M.initCfg input)),
        ∃ T : ProgTree step input [] [], (T.Accepting ↔ U.Accepting) ∧
          T.stackSize = U.stackSize ∧
          T.nondeterminism = U.nondeterminism ∧
          T.conondeterminism = U.conondeterminism ∧
          T.alternation = U.alternation ∧
          T.contraction = U.contraction) := by
  obtain ⟨k, Q, hfin, tm, htm⟩ := hcomp
  let := hfin
  let tm' := tidy false true tm
  have htidy : ∀ p : List Bool × List Bool,
      tm'.ComputesTidilyInTimeAndSpace (frame p.1 ++ p.2) (encCmdBits encBits (step p))
        (2 * t p + 3 * s p + 2 * k + 4) (2 * s p + 2 * k * (3 * s p + 2 * k + 3)) := by
    intro p
    exact (htm p).computesTidily_tidy Bool.false_ne_true
  let c : ℕ := (2 + 6 * k) + 2 * k * (2 * k + 3)
  refine ⟨(k + k) + 3, ProgState _, inferInstance, compileAROSM tm', c,
    compileAROSM_q₀_ne_exist tm', ?_, ?_⟩
  · intro input S T hregs hS2
    refine compileAROSM_of_progTree tm' step input S hS2 T ?_
    have himp : ∀ {r sk} (U : ProgTree step input r sk), (U.AllRegs fun reg =>
          c * (s (reg, input) + 1) ≤ S ∧
          2 * reg.length + 2 ≤ S ∧
          (encCmdBits encBits (step (reg, input))).length + 2 ≤ S) →
        (U.AllRegs fun reg =>
          ∃ t' s', tm'.ComputesTidilyInTimeAndSpace (frame reg ++ input)
            (encCmdBits encBits (step (reg, input))) t' s' ∧
            s' ≤ S ∧ (frame reg).length + 1 ≤ S ∧
            (encCmdBits encBits (step (reg, input))).length + 2 ≤ S) := by
      have hbound (x : ℕ) : 2 * x + 2 * k * (3 * x + 2 * k + 3) ≤ c * (x + 1) := by
        have h : c * (x + 1) =
            2 * x + 2 * k * (3 * x + 2 * k + 3) + (2 + 6 * k + 2 * k * (2 * k + 3) * x) := by
          dsimp only [c]; ring
        omega
      intro r sk U
      induction U with
      | @halt reg _ _ _ =>
        rintro ⟨h1, h2, h3⟩
        exact ⟨_, _, htidy (reg, input), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩
      | @det reg _ _ _ _ ch ih =>
        rintro ⟨⟨h1, h2, h3⟩, hch⟩
        exact ⟨⟨_, _, htidy (reg, input), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩,
          ih hch⟩
      | @exist reg _ _ _ _ _ _ _ ch ih =>
        rintro ⟨⟨h1, h2, h3⟩, hch⟩
        exact ⟨⟨_, _, htidy (reg, input), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩,
          ih hch⟩
      | @univ reg _ _ _ _ _ _ l r ihl ihr =>
        rintro ⟨⟨h1, h2, h3⟩, hl, hr⟩
        exact ⟨⟨_, _, htidy (reg, input), (hbound _).trans h1, by rw [length_frame]; omega, h3⟩,
          ihl hl, ihr hr⟩
    exact himp T hregs
  · intro input U
    exact progTree_of_compileAROSM tm' step input (fun reg => ⟨_, _, htidy (reg, input)⟩) U

end

end Papers.arxiv_2208_12543
