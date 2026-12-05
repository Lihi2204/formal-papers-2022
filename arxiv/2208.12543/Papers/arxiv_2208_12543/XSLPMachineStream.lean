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

public import Papers.arxiv_2208_12543.XSLPMachineTyped
public import Papers.arxiv_2208_12543.XSLPMachineSimCore
public import Papers.arxiv_2208_12543.PLTools
import Papers.arxiv_2208_12543.XSLPMachineProgSim
import Papers.arxiv_2208_12543.XSLPMachineProgPhases
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Streaming Compiler and Algorithmic Universal Trees (Lemmas 11 & 12)

This module provides:
1. **`computableInTimeAndSpace_of_streamProg`**: a general deterministic streaming compiler turning
   any space-bounded `.det`/`.halt`-only `TypedProgTree` program into a `ComputableInTimeAndSpace`
   (and hence `ComputableInPL`) multi-tape Turing machine.
2. **`universalTree2`**: a degree-`≥ 2` variant of the Jurdziński–Lazić / Czerwiński et al.
   universal ordered tree `U_{n, k}` with no degree-1 internal nodes, exact depth `k`,
   `≤ 8 * 4 ^ k * n ^ 2` leaves, embedding `universalTree n k`, and satisfying Lemma 12's
   greedy child allocation (`universalTree2_stronger_embedding`).
3. **Algorithmic Lemma 11 (`lem:universal-tree`)**: `computableInPL_universalTree` and
   `computableInPL_universalTree2`, emitting `encOrderedTree (universalTree n k)` and
   `encOrderedTree (universalTree2 n k)` in deterministic `O(k + log n)` space via an explicit
   DFS stack of `≤ 2 * k + log₂ n + 2` 3-bit frames.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Deterministic streaming compiler (`DetSteps` → `ComputableInTimeAndSpace`) -/

private theorem DetSteps.toRun {k : ℕ} {State : Type} {M : AROSM k State} {input : List Bool}
    {S : ℕ} {c₁ c₂ : M.Config input} (d : DetSteps M input S c₁ c₂) :
    ∃ n : ℕ, (M.branchTM false).step^[n] c₁ = c₂ ∧
      ∀ m ≤ n, AROSM.cfgSpace ((M.branchTM false).step^[m] c₁) ≤ S := by
  induction d with
  | refl hsp =>
    exact ⟨0, rfl, fun m hm => by rw [Nat.le_zero.mp hm]; exact hsp⟩
  | @step c c' q hq hk hsp _ rest ih =>
    obtain ⟨n, hn, hsp_rest⟩ := ih
    have hstep_eq : (M.branchTM false).step c = M.stepDet q c := by
      rw [MultiTapeTM.step_of_state hq]
      simp [AROSM.branchTM_eq, AROSM.stepDet_eq, MultiTapeTM.tr_ofTr, hk]
    refine ⟨n + 1, ?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, hstep_eq]; exact hn
    · cases m with
      | zero => exact hsp
      | succ m' =>
        rw [Function.iterate_succ_apply, hstep_eq]
        exact hsp_rest m' (by omega)

public section

/-- Predicate asserting a `TypedProgTree` uses only `.det` and `.halt` (no branching). -/
@[expose] def TypedProgTree.DetOnly {ρ : Type} {step : ρ → AROSMCmd ρ} :
    ∀ {r : ρ} {stk : List Bool}, TypedProgTree step r stk → Prop
  | _, _, .halt _ => True
  | _, _, .det _ ch => ch.DetOnly
  | _, _, .exist _ _ _ => False
  | _, _, .univ _ _ _ => False

/-- Final accumulated stack (output stream) of a deterministic `TypedProgTree`. -/
@[expose] def TypedProgTree.detOutput {ρ : Type} {step : ρ → AROSMCmd ρ} :
    ∀ {r : ρ} {stk : List Bool}, TypedProgTree step r stk → List Bool
  | _, stk, .halt _ => stk
  | _, _, .det _ ch => ch.detOutput
  | _, stk, .exist _ _ _ => stk
  | _, stk, .univ _ _ _ => stk

private def ProgTree.DetOnly {step : List Bool × List Bool → AROSMCmd (List Bool)}
    {input : List Bool} : ∀ {reg stk : List Bool}, ProgTree step input reg stk → Prop
  | _, _, .halt _ => True
  | _, _, .det _ ch => ch.DetOnly
  | _, _, .exist _ _ _ => False
  | _, _, .univ _ _ _ => False

private def ProgTree.detOutput {step : List Bool × List Bool → AROSMCmd (List Bool)}
    {input : List Bool} : ∀ {reg stk : List Bool}, ProgTree step input reg stk → List Bool
  | _, stk, .halt _ => stk
  | _, _, .det _ ch => ch.detOutput
  | _, stk, .exist _ _ _ => stk
  | _, stk, .univ _ _ _ => stk

private theorem compileAROSM_stream_aux {k : ℕ} {Q : Type} (tm : MultiTapeTM k Bool Q)
    (step : List Bool × List Bool → AROSMCmd (List Bool)) (input : List Bool) (S : ℕ)
    (hS2 : 2 ≤ S) :
    ∀ {reg stk : List Bool} (T : ProgTree step input reg stk), T.DetOnly →
      (T.AllRegs fun r =>
        ∃ t s, tm.ComputesTidilyInTimeAndSpace (frame r ++ input)
          (encCmdBits encBits (step (r, input))) t s ∧
          s ≤ S ∧ (frame r).length + 1 ≤ S ∧
          (encCmdBits encBits (step (r, input))).length + 2 ≤ S) →
      ∃ n : ℕ,
        (((compileAROSM tm).branchTM false).step^[n] (loopCfg tm input reg stk)).state = none ∧
        (((compileAROSM tm).branchTM false).step^[n] (loopCfg tm input reg stk)).output =
          T.detOutput ∧
        ∀ m ≤ n,
          AROSM.cfgSpace (((compileAROSM tm).branchTM false).step^[m] (loopCfg tm input reg stk)) ≤
            S := by
  intro reg stk T
  induction T with
  | @halt reg stk idx hstep =>
    intro _ hreg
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
    obtain ⟨n, hn, hsp⟩ := hchain.toRun
    exact ⟨n, by rw [hn]; rfl, by rw [hn]; rfl, hsp⟩
  | @det reg stk p next hstep ch ih =>
    intro hdet ⟨hreg, hch⟩
    obtain ⟨t, s, htidy, hs, hfr, hcmd⟩ := hreg
    obtain ⟨n2, hst2, hout2, hsp2⟩ := ih hdet hch
    set out := encCmdBits encBits (step (reg, input))
    have hout : out = [false, true] ++ encPush p ++ frame next ++ [] := by
      simp [out, hstep, encCmdBits_det]
    have hsim := detSteps_simRun tm reg input out stk htidy hfr (by omega) hs
    have hrew := detSteps_rewOut tm reg input out stk (S := S) (by rw [hout]; simp) (by omega)
    have hclr := detSteps_clrReg tm input (frame reg) out stk (S := S) (by simp [length_frame]) hfr
    have htag := detSteps_readTag tm input (encPush p ++ frame next) stk (S := S) false true hS2
    have hpre := ((hsim.trans hrew).trans hclr).trans (by simpa [hout] using htag)
    obtain ⟨cMid, d1, q, hq, hk, hspMid, d2, _, _⟩ :=
      execPushAndCopy tm input [false, true] next [] stk p (S := S) (by
        have hlen_eq : ([false, true] ++ encPush p ++ frame next ++ []).length = out.length := by
          rw [hout]
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_eq ⊢
        omega)
    obtain ⟨n0, hn0, hsp0⟩ := (hpre.trans (by simpa [hout] using d1)).toRun
    obtain ⟨n1, hn1, hsp1⟩ := d2.toRun
    have hstepMid : ((compileAROSM tm).branchTM false).step cMid =
        (compileAROSM tm).stepDet q cMid := by
      rw [MultiTapeTM.step_of_state hq]
      simp [AROSM.branchTM_eq, AROSM.stepDet_eq, MultiTapeTM.tr_ofTr, hk]
    refine ⟨n0 + 1 + n1 + n2, ?_, ?_, fun m hm => ?_⟩
    · rw [show n0 + 1 + n1 + n2 = n2 + (n1 + (1 + n0)) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        hn0, Function.iterate_one, hstepMid, hn1]
      exact hst2
    · rw [show n0 + 1 + n1 + n2 = n2 + (n1 + (1 + n0)) by omega,
        Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
        hn0, Function.iterate_one, hstepMid, hn1]
      exact hout2
    · by_cases hm0 : m ≤ n0
      · exact hsp0 m hm0
      · by_cases hm1 : m ≤ n0 + 1 + n1
        · rw [show m = (m - (n0 + 1)) + (1 + n0) by omega,
            Function.iterate_add_apply, Function.iterate_add_apply,
            hn0, Function.iterate_one, hstepMid]
          exact hsp1 (m - (n0 + 1)) (by omega)
        · rw [show m = (m - (n0 + 1 + n1)) + (n1 + (1 + n0)) by omega,
            Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            hn0, Function.iterate_one, hstepMid, hn1]
          exact hsp2 (m - (n0 + 1 + n1)) (by omega)
  | exist _ _ _ => intro h; exact False.elim h
  | univ _ _ _ => intro h; exact False.elim h

private theorem typedToProg_det {ρ : Type} {encR : ρ ↪ List Bool}
    {step : ρ → AROSMCmd ρ} {input : List Bool}
    {stepRaw : List Bool × List Bool → AROSMCmd (List Bool)}
    (hstep : ∀ r, stepRaw (encR r, input) = (step r).map encR) :
    ∀ {r : ρ} {stk : List Bool} (T : TypedProgTree step r stk), T.DetOnly →
      ∃ P : ProgTree stepRaw input (encR r) stk, P.DetOnly ∧
        P.detOutput = T.detOutput ∧
        (∀ Q : List Bool → Prop, T.AllRegs (fun x => Q (encR x)) → P.AllRegs Q) := by
  intro r stk T
  induction T with
  | @halt r stk idx h =>
    intro _
    have hraw : stepRaw (encR r, input) = .halt idx := by rw [hstep r, h]; rfl
    exact ⟨.halt hraw, trivial, rfl, fun _ hQ => hQ⟩
  | @det r stk p nx h ch ih =>
    intro hdet
    obtain ⟨Pch, h1, h2, h3⟩ := ih hdet
    have hraw : stepRaw (encR r, input) = .det p (encR nx) := by rw [hstep r, h]; rfl
    exact ⟨.det hraw Pch, h1, h2, fun Q ⟨hQr, hQch⟩ => ⟨hQr, h3 Q hQch⟩⟩
  | exist _ _ _ => intro h; exact False.elim h
  | univ _ _ _ => intro h; exact False.elim h

/-- **Deterministic Streaming Compiler**: given a typed register program
`step : Reg × α → AROSMCmd Reg` computable in time `t_step` and space `s_step` with `encR r₀ = []`,
there is a single finite-state deterministic `MultiTapeTM` such that whenever `a` has a
`.det`/`.halt`-only `TypedProgTree` with `detOutput = encOut (f a)` and all visited registers
fitting within space `S`, the TM halts on `encIn a` with output `encOut (f a)` and work-tape space
at most `S`. -/
theorem exists_compiled_stream_typed {α Reg : Type}
    {encIn : α ↪ List Bool} {encR : Reg ↪ List Bool}
    {step : Reg × α → AROSMCmd Reg} {t_step s_step : Reg × α → ℕ}
    {r₀ : Reg} (hr₀ : encR r₀ = [])
    (hstep : ComputableInTimeAndSpace step (encPair encR encIn) (encAROSMCmd encR) t_step s_step) :
    ∃ (cC : ℕ) (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State),
      ∀ (a : α) (S : ℕ) (T : TypedProgTree (fun r => step (r, a)) r₀ []), T.DetOnly →
        T.AllRegs (fun r =>
          cC * (s_step (r, a) + 1) ≤ S ∧
          2 * (encR r).length + 2 ≤ S ∧
          (encCmdBits encR (step (r, a))).length + 2 ≤ S) →
        2 ≤ S →
        ∃ n : ℕ, (tm.step^[n] (tm.initCfg (encIn a))).state = none ∧
          (tm.step^[n] (tm.initCfg (encIn a))).output = T.detOutput ∧
          ∀ m ≤ n, ∀ i : Fin k,
            ((tm.step^[m] (tm.initCfg (encIn a))).workTapePos i).natAbs ≤ S := by
  classical
  let stepRaw : List Bool × List Bool → AROSMCmd (List Bool) := fun ⟨regBits, inpBits⟩ =>
    if h : ∃ p : Reg × α, encPair encR encIn p = frame regBits ++ inpBits then
      (step (Classical.choose h)).map encR
    else .halt 0
  have hraw_eq : ∀ r a, stepRaw (encR r, encIn a) = (step (r, a)).map encR := by
    intro r a
    have hex : ∃ p : Reg × α, encPair encR encIn p = frame (encR r) ++ encIn a := ⟨(r, a), rfl⟩
    simp only [stepRaw, hex, ↓reduceDIte]
    have hspec : encPair encR encIn (Classical.choose hex) = encPair encR encIn (r, a) :=
      Classical.choose_spec hex
    rw [(encPair encR encIn).injective hspec]
  obtain ⟨k0, Q0, hfin0, tm0, htm0⟩ := hstep
  let := hfin0
  let tmT := tidy false true tm0
  have htidy : ∀ p : Reg × α, tmT.ComputesTidilyInTimeAndSpace (frame (encR p.1) ++ encIn p.2)
        (encCmdBits encR (step p))
        (2 * t_step p + 3 * s_step p + 2 * k0 + 4)
        (2 * s_step p + 2 * k0 * (3 * s_step p + 2 * k0 + 3)) := fun p =>
    (htm0 p).computesTidily_tidy Bool.false_ne_true
  let cT : ℕ := (2 + 6 * k0) + 2 * k0 * (2 * k0 + 3)
  have hbound (x : ℕ) : 2 * x + 2 * k0 * (3 * x + 2 * k0 + 3) ≤ cT * (x + 1) := by
    have h : cT * (x + 1) =
        2 * x + 2 * k0 * (3 * x + 2 * k0 + 3) + (2 + 6 * k0 + 2 * k0 * (2 * k0 + 3) * x) := by
      dsimp only [cT]; ring
    omega
  let M := compileAROSM tmT
  refine ⟨cT, (k0 + k0) + 3, ProgState _, inferInstance, M.branchTM false, ?_⟩
  intro a S T hdet hregs hS2
  obtain ⟨P, hPdet, hPout, hPall⟩ := typedToProg_det (stepRaw := stepRaw)
    (fun r => hraw_eq r a) T hdet
  have hPregs : P.AllRegs fun r =>
      ∃ t s, tmT.ComputesTidilyInTimeAndSpace (frame r ++ encIn a)
        (encCmdBits encBits (stepRaw (r, encIn a))) t s ∧
        s ≤ S ∧ (frame r).length + 1 ≤ S ∧
        (encCmdBits encBits (stepRaw (r, encIn a))).length + 2 ≤ S := by
    refine hPall _ ?_
    have hmono' : ∀ {r sk} (V : TypedProgTree (fun x => step (x, a)) r sk), V.DetOnly →
        V.AllRegs (fun x =>
          cT * (s_step (x, a) + 1) ≤ S ∧ 2 * (encR x).length + 2 ≤ S ∧
            (encCmdBits encR (step (x, a))).length + 2 ≤ S) →
        V.AllRegs (fun x =>
          ∃ t s, tmT.ComputesTidilyInTimeAndSpace (frame (encR x) ++ encIn a)
            (encCmdBits encBits (stepRaw (encR x, encIn a))) t s ∧
            s ≤ S ∧ (frame (encR x)).length + 1 ≤ S ∧
            (encCmdBits encBits (stepRaw (encR x, encIn a))).length + 2 ≤ S) := by
      intro r sk V
      induction V with
      | @halt r' _ _ _ =>
        intro _ ⟨hs, hr, hc⟩
        have hcmd_eq : encCmdBits encBits (stepRaw (encR r', encIn a)) =
            encCmdBits encR (step (r', a)) := by
          rw [hraw_eq r' a]; exact encCmdBits_map encR (step (r', a))
        exact ⟨_, _, by simpa [hcmd_eq] using htidy (r', a), (hbound _).trans hs,
          by simp [length_frame]; omega, by rw [hcmd_eq]; exact hc⟩
      | @det r' _ _ _ _ ch ih =>
        intro hd ⟨⟨hs, hr, hc⟩, hch⟩
        have hcmd_eq : encCmdBits encBits (stepRaw (encR r', encIn a)) =
            encCmdBits encR (step (r', a)) := by
          rw [hraw_eq r' a]; exact encCmdBits_map encR (step (r', a))
        exact ⟨⟨_, _, by simpa [hcmd_eq] using htidy (r', a), (hbound _).trans hs,
          by simp [length_frame]; omega, by rw [hcmd_eq]; exact hc⟩, ih hd hch⟩
      | exist _ _ _ _ => intro hd; exact False.elim hd
      | univ _ _ _ _ _ => intro hd; exact False.elim hd
    exact hmono' T hdet hregs
  have hstream : ∀ (reg0 : List Bool) (_ : reg0 = [])
      (P0 : ProgTree stepRaw (encIn a) reg0 []), P0.DetOnly →
      (P0.AllRegs fun r =>
        ∃ t s, tmT.ComputesTidilyInTimeAndSpace (frame r ++ encIn a)
          (encCmdBits encBits (stepRaw (r, encIn a))) t s ∧
          s ≤ S ∧ (frame r).length + 1 ≤ S ∧
          (encCmdBits encBits (stepRaw (r, encIn a))).length + 2 ≤ S) →
      ∃ n : ℕ, (((M.branchTM false).step^[n] (loopCfg tmT (encIn a) [] [])).state = none) ∧
        (((M.branchTM false).step^[n] (loopCfg tmT (encIn a) [] [])).output = P0.detOutput) ∧
        ∀ m ≤ n,
          AROSM.cfgSpace ((M.branchTM false).step^[m] (loopCfg tmT (encIn a) [] [])) ≤ S := by
    rintro _ rfl P0 h1 h2
    exact compileAROSM_stream_aux tmT stepRaw (encIn a) S hS2 P0 h1 h2
  obtain ⟨nb, hnb, hspb⟩ := ((detSteps_boot tmT (encIn a)).mono (by omega : 1 ≤ S)).toRun
  obtain ⟨nr, hst, hout, hspr⟩ := hstream (encR r₀) hr₀ P hPdet hPregs
  have hinit_eq : M.initCfg (encIn a) = (M.branchTM false).initCfg (encIn a) := rfl
  rw [hinit_eq] at hnb hspb
  refine ⟨nb + nr, ?_, ?_, fun m hm i => ?_⟩
  · rw [Nat.add_comm nb nr, Function.iterate_add_apply, hnb]; exact hst
  · rw [Nat.add_comm nb nr, Function.iterate_add_apply, hnb, hout, hPout]
  · by_cases hmb : m ≤ nb
    · exact AROSM.cfgSpace_le_iff.mp (hspb m hmb) i
    · rw [show m = (m - nb) + nb by omega, Function.iterate_add_apply, hnb]
      exact AROSM.cfgSpace_le_iff.mp (hspr (m - nb) (by omega)) i

private theorem computesInTimeAndSpace_of_step_run {k : ℕ} {State : Type}
    (tm : MultiTapeTM k Bool State) {x out : List Bool} {n S : ℕ}
    (hhalt : (tm.step^[n] (tm.initCfg x)).state = none)
    (hout : (tm.step^[n] (tm.initCfg x)).output = out)
    (hsp : ∀ m ≤ n, ∀ i : Fin k, ((tm.step^[m] (tm.initCfg x)).workTapePos i).natAbs ≤ S) :
    tm.ComputesInTimeAndSpace x out n (k * (2 * S + 1)) := by
  rw [MultiTapeTM.computesInTimeAndSpace_iff_exists_runPath]
  let p := MultiTapeNTM.ComputationPath.ofDeterministic tm x n
  refine ⟨p.toRunPath, rfl, ?_, ?_, le_rfl, ?_⟩
  · change (tm.runFrom (tm.initCfg x) n).Halted
    exact hhalt
  · change (tm.runFrom (tm.initCfg x) n).output = out
    exact hout
  · unfold MultiTapeNTM.RunPath.space
    have hcard : (Finset.Icc (-(S : ℤ)) (S : ℤ)).card = 2 * S + 1 := by
      rw [Int.card_Icc]; omega
    calc ∑ i : Fin k, MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i
        ≤ ∑ _i : Fin k, (Finset.Icc (-(S : ℤ)) (S : ℤ)).card := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine MultiTapeNTM.RunPath.spaceUsedByTape_le_card p.toRunPath fun z hz => ?_
          rcases hz with ⟨m, rfl⟩
          have hm_le : m.1 ≤ n := Nat.le_of_lt_succ m.2
          have hpos : ((tm.step^[m.1] (tm.initCfg x)).workTapePos i).natAbs ≤ S := hsp m.1 hm_le i
          have hpeq : p.toRunPath m = tm.step^[m.1] (tm.initCfg x) := by
            rw [MultiTapeTM.runPath_apply_eq_runFrom]; rfl
          rw [hpeq, Finset.mem_Icc]
          omega
      _ = k * (2 * S + 1) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, hcard]

/-- High-level `ComputableInPL` wrapper around `exists_compiled_stream_typed`: any logspace
register step function with a deterministic `TypedProgTree` whose registers and encoded commands
stay within `F (κ a) + c * (Nat.log2 |encIn a| + 1)` yields a `ComputableInPL` function. -/
theorem computableInPL_of_stream_typed {α β Reg : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {encR : Reg ↪ List Bool}
    {κ : α → ℕ} {f : α → β} {step : Reg × α → AROSMCmd Reg}
    {r₀ : Reg} (hr₀ : encR r₀ = [])
    (hstep : ComputableInLogSpace step (encPair encR encIn) (encAROSMCmd encR))
    {F : ℕ → ℕ} {c : ℕ} (hF : ComputableNat F)
    (hrun : ∀ a : α, ∃ T : TypedProgTree (fun r => step (r, a)) r₀ [],
      T.DetOnly ∧ T.detOutput = encOut (f a) ∧
      T.AllRegs fun r =>
        (encR r).length ≤ F (κ a) + c * (Nat.log2 (encIn a).length + 1) ∧
        (encCmdBits encR (step (r, a))).length ≤ F (κ a) + c * (Nat.log2 (encIn a).length + 1)) :
    ComputableInPL f encIn encOut κ := by
  classical
  obtain ⟨t_step, c_step, htm_step⟩ := hstep
  obtain ⟨cC, k, State, hfin, tm, hcomp⟩ := exists_compiled_stream_typed hr₀ htm_step
  let F1 : ℕ → ℕ := fun p => (cC * (2 * c_step + 1) + 2) * F p + (4 * cC * (c_step + 1) + 4)
  let c1 : ℕ := cC * c_step * (2 * c + 1) + 2 * c + 2
  have hF1 : ComputableNat F1 :=
    ((ComputableNat.const _).mul hF).add (ComputableNat.const _)
  have hex : ∀ a : α, ∃ n : ℕ, (tm.step^[n] (tm.initCfg (encIn a))).state = none ∧
      (tm.step^[n] (tm.initCfg (encIn a))).output = encOut (f a) ∧
      ∀ m ≤ n, ∀ i : Fin k, ((tm.step^[m] (tm.initCfg (encIn a))).workTapePos i).natAbs ≤
          F1 (κ a) + c1 * (Nat.log2 (encIn a).length + 1) := by
    intro a
    obtain ⟨T, hdet, hout, hregs⟩ := hrun a
    set L := Nat.log2 (encIn a).length + 1
    set B := F (κ a) + c * L
    set S := F1 (κ a) + c1 * L
    have hreg_to_S : ∀ r : Reg, (encR r).length ≤ B ∧ (encCmdBits encR (step (r, a))).length ≤ B →
        cC * (c_step * (Nat.log2 (encPair encR encIn (r, a)).length + 1) + 1) ≤ S ∧
        2 * (encR r).length + 2 ≤ S ∧
        (encCmdBits encR (step (r, a))).length + 2 ≤ S := by
      intro r ⟨hr, hc⟩
      have hlog_pair : Nat.log2 (encPair encR encIn (r, a)).length + 1 ≤ 2 * B + L + 3 := by
        simp only [length_encPair]
        have hlt1 : 2 * (encR r).length + 1 < 2 ^ (2 * B + 1) := by
          have : 2 * B + 1 < 2 ^ (2 * B + 1) := Nat.lt_two_pow_self
          omega
        have hlt2 : (encIn a).length < 2 ^ L := Nat.lt_log2_self
        have hsum_lt : 2 * (encR r).length + 1 + (encIn a).length < 2 ^ (2 * B + L + 2) := by
          have hp1 : 2 ^ (2 * B + 1) ≤ 2 ^ (2 * B + L + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hp2 : 2 ^ L ≤ 2 ^ (2 * B + L + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have hpow : 2 ^ (2 * B + L + 2) = 2 ^ (2 * B + L + 1) + 2 ^ (2 * B + L + 1) := by
            rw [show 2 * B + L + 2 = (2 * B + L + 1) + 1 by omega, pow_succ]; ring
          omega
        rcases Nat.eq_zero_or_pos (2 * (encR r).length + 1 + (encIn a).length) with h0 | hpos
        · rw [h0]; simp
        · have := (Nat.log2_lt hpos.ne').2 hsum_lt
          omega
      have hB_le : 2 * B + 2 ≤ S := by
        have hdiff : S = (2 * B + 2) + (cC * (2 * c_step + 1) * F (κ a) +
            (4 * cC * (c_step + 1) + 2) + (cC * c_step * (2 * c + 1) + 2) * L) := by
          dsimp only [S, B, F1, c1]; ring
        omega
      have hstep_le : cC * (c_step * (2 * B + L + 3) + 1) ≤ S := by
        have hdiff : S = cC * (c_step * (2 * B + L + 3) + 1) +
            ((cC + 2) * F (κ a) + (cC * c_step + 3 * cC + 4) + (2 * c + 2) * L) := by
          dsimp only [S, B, F1, c1]; ring
        omega
      refine ⟨(Nat.mul_le_mul_left cC (Nat.add_le_add_right
        (Nat.mul_le_mul_left c_step hlog_pair) 1)).trans hstep_le, by omega, by omega⟩
    have hT_S : T.AllRegs fun r =>
        cC * (c_step * (Nat.log2 (encPair encR encIn (r, a)).length + 1) + 1) ≤ S ∧
        2 * (encR r).length + 2 ≤ S ∧
        (encCmdBits encR (step (r, a))).length + 2 ≤ S := by
      have hmono : ∀ {r sk} (V : TypedProgTree (fun x => step (x, a)) r sk), V.DetOnly →
          V.AllRegs (fun x => (encR x).length ≤ B ∧ (encCmdBits encR (step (x, a))).length ≤ B) →
          V.AllRegs (fun x =>
            cC * (c_step * (Nat.log2 (encPair encR encIn (x, a)).length + 1) + 1) ≤ S ∧
            2 * (encR x).length + 2 ≤ S ∧
            (encCmdBits encR (step (x, a))).length + 2 ≤ S) := by
        intro r sk V
        induction V with
        | halt _ => intro _ h; exact hreg_to_S _ h
        | det _ ch ih => intro hd ⟨h1, h2⟩; exact ⟨hreg_to_S _ h1, ih hd h2⟩
        | exist _ _ _ _ => intro hd; exact False.elim hd
        | univ _ _ _ _ _ => intro hd; exact False.elim hd
      exact hmono T hdet hregs
    obtain ⟨n, h1, h2, h3⟩ := hcomp a S T hdet hT_S (by dsimp only [S, F1]; omega)
    exact ⟨n, h1, h2.trans hout, h3⟩
  let F2 : ℕ → ℕ := fun p => 2 * k * F1 p + k
  let c2 : ℕ := 2 * k * c1
  have hF2 : ComputableNat F2 :=
    ((ComputableNat.const (2 * k)).mul hF1).add (ComputableNat.const k)
  refine ⟨fun a => Classical.choose (hex a), F2, c2, hF2, k, State, hfin, tm, fun a => ?_⟩
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hex a)
  have hcts := computesInTimeAndSpace_of_step_run tm h1 h2 h3
  have hsp_eq : k * (2 * (F1 (κ a) + c1 * (Nat.log2 (encIn a).length + 1)) + 1) =
      F2 (κ a) + c2 * (Nat.log2 (encIn a).length + 1) := by
    dsimp only [F2, c2]; ring
  rw [hsp_eq] at hcts
  exact hcts


end

end Papers.arxiv_2208_12543
