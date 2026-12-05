module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanyukta Deshpande, Lavanya Marla, Alan
   Scheller-Wolf, Siddharth Prakash Singh, "Capacity Management in a Pandemic with Endogenous
   Patient Choices and Flows", arXiv:2207.05016 (v1), https://arxiv.org/abs/2207.05016. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_05016.MultiPeriodDefs
public import Papers.arxiv_2207_05016.SinglePeriodDecomposition
public import Papers.arxiv_2207_05016.TractabilityExtremePoints
public import Papers.arxiv_2207_05016.TractabilityNonlinear

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Refutations of Literal Multi-Period Extreme-Point Claims (`arXiv:2207.05016`)

This module formalizes standard-Lean-axioms-only counterexamples refuting the literal multi-period
extreme-point claims in Section 5.2 of Deshpande, Marla, Scheller-Wolf, and Singh
(`arXiv:2207.05016v1`, `arxivsubmission.tex`, lines 1360–1436):

1. **`disproof_literal_extptperiod2`** (`lem: extptperiod2`, lines 1372–1380): Under the paper's
   exact two-period objective `twoPeriodObj` (`eqn: 2periodobjective`), which includes the
   end-of-horizon queue penalty `terminalPenalty P2 x2`, there exist well-posed parameters with
   `Gam2 < (carryoverParams P1 P2 t2 x1).lam` for every feasible `x1` such that no full-capacity
   Period-2 state (in particular no single-period optimal Period-2 state and no state in
   `extPts6to8 ++ extPts9to16`) is two-period optimal.
2. **`disproof_lem_thefinallemma_and_prop_2periods`** (`lem: thefinallemma`, lines 1410–1423, and
   `prop: 2periods`, lines 1365–1428): Even when Period-2 capacity is fully utilized, there exist
   well-posed parameters with `0 < Gam1 < P1.lam`, `0 < Gam2 < (carryoverParams P1 P2 t2 x1).lam`
   for all feasible `x1`, and `0 < t1, t2` for which a strictly interior Period-1 state in
   Combination `16` (`ceP1IntState`) paired with a feasible Period-2 state (`ceP2IntState`)
   achieves strictly lower `twoPeriodObj` than every two-period feasible trajectory whose Period-1
   state is an extreme point of any linear combination polytope, belongs to
   `extPts6to8 ++ extPts9to16`, or allocates zero capacity. Verified via exact rational LP dual
   certificates.
3. **`disproof_thm_nperiods`** (`thm: nperiods`, lines 1360–1362, proof 1431–1436): Instantiates
   `n = 2` in `MultiPeriodOptimal` via `twoPeriodObj_eq_multiPeriodObj`, showing that an optimal
   `n`-period trajectory need not take extreme-point Period-1 decisions.
4. **`nonvacuity_disproof_witness`**: Joint well-posedness and feasibility witness for all
   counterexample instances.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

/-! ## Section 0: Shared Uniqueness Helper for Zero-Capacity States -/

private lemma zeroCap_fields {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ} {x : FluidState}
    (hx : IsFeasible P Gam x) (hcap : x.totalCap = 0) :
    x.muE1 = 0 ∧ x.muE23 = 0 ∧ x.muC = 0 ∧ x.muN = 0 ∧
      x.aE1 = 0 ∧ x.aE2 = 0 ∧ x.aE3 = 0 ∧ x.aC = 0 ∧ x.aN = 0 ∧
      x.qE1 = 0 ∧ x.qE23 = 0 ∧ x.qC = 0 ∧ x.qN = 0 ∧
      x.repoVec =
        (repoMatrixFree P)⁻¹ *ᵥ ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3] := by
  have hm := hx.mu_nonneg
  have htc : x.muE1 + x.muE23 + x.muC + x.muN = 0 := by rwa [FluidState.totalCap_def] at hcap
  have hmE1 : x.muE1 = 0 := by linarith
  have hmE23 : x.muE23 = 0 := by linarith
  have hmC : x.muC = 0 := by linarith
  have hmN : x.muN = 0 := by linarith
  have hHP := hx.flowHP; rw [flowHPEq_def, hmE1, sub_zero] at hHP
  have hden1 : 0 < P.lam1 + P.b1 * x.h1 + (x.qC + x.qN) * P.d21 := by
    have := mul_nonneg hP.b1_nonneg hx.h_nonneg.1
    have := mul_nonneg (add_nonneg hx.q_nonneg.2.2.1 hx.q_nonneg.2.2.2) hP.d21_nonneg
    linarith [hP.lam1_pos]
  have haE1 : x.aE1 = 0 := (mul_eq_zero.mp hHP).resolve_left hden1.ne'
  have haE3 : x.aE3 = 0 := hx.hped_prio_aE (by linarith)
  have haE2 : x.aE2 = 0 := le_antisymm (hx.aE_order.1.trans haE3.le) hx.aE2_mem.1
  have hC := hx.flowC; rw [flowCEq_def, haE2, hmC, sub_zero] at hC
  have hCfac : P.p * P.lam2 * P.pc + P.p * P.b2 * x.h2C +
      ((1 - P.p) * P.lam2 * P.pc + (1 - P.p) * P.b2 * x.h2C) * (1 - 0) =
      P.lam2 * P.pc + P.b2 * x.h2C := by ring
  rw [hCfac] at hC
  have hdenC : 0 < P.lam2 * P.pc + P.b2 * x.h2C := by
    nlinarith [mul_pos hP.lam2_pos hP.pc_pos, hP.b2_nonneg, hx.h_nonneg.2.1]
  have haC : x.aC = 0 := (mul_eq_zero.mp hC).resolve_right hdenC.ne'
  have hN := hx.flowN; rw [flowNEq_def, haE2, hmN, sub_zero] at hN
  have hNfac : P.p * P.lam2 * (1 - P.pc) + P.p * P.b2 * x.h2N +
      ((1 - P.p) * P.lam2 * (1 - P.pc) + (1 - P.p) * P.b2 * x.h2N) * (1 - 0) =
      P.lam2 * (1 - P.pc) + P.b2 * x.h2N := by ring
  rw [hNfac] at hN
  have hdenN : 0 < P.lam2 * (1 - P.pc) + P.b2 * x.h2N := by
    nlinarith [mul_pos hP.lam2_pos (sub_pos.mpr hP.pc_lt_one), hP.b2_nonneg, hx.h_nonneg.2.2.1]
  have haN : x.aN = 0 := (mul_eq_zero.mp hN).resolve_right hdenN.ne'
  have hqE1 : x.qE1 = 0 := by rw [hx.qE1_cong (by linarith), hmE1, zero_mul]
  have hqE23 : x.qE23 = 0 := hx.qE23_hped_cong (by linarith)
  have hqC : x.qC = 0 := by rw [hx.qC_cong (by linarith), hmC, zero_mul]
  have hqN : x.qN = 0 := by rw [hx.qN_cong (by linarith), hmN, zero_mul]
  have hrhs : repoNetRhs P x = ![P.lam1, P.lam2 * P.pc, P.lam2 * (1 - P.pc), P.lam3] := by
    ext i; fin_cases i <;>
      simp [repoNetRhs_zero, repoNetRhs_one, repoNetRhs_two, repoNetRhs_three, served2C_def,
        served2N_def, served3_def, hmE1, hqC, hqN, haE2, haE3, haC, haN]
  have hrepo := repoVec_eq_inv_mulVec hP hx
  rw [hrhs] at hrepo
  exact ⟨hmE1, hmE23, hmC, hmN, haE1, haE2, haE3, haC, haN, hqE1, hqE23, hqC, hqN, hrepo⟩

private lemma eq_of_totalCap_eq_zero {P : HospitalParams} (hP : P.WellPosed) {Gam1 Gam2 : ℝ}
    {x y : FluidState} (hx : IsFeasible P Gam1 x) (hy : IsFeasible P Gam2 y)
    (hx0 : x.totalCap = 0) (hy0 : y.totalCap = 0) : x = y := by
  have fx := zeroCap_fields hP hx hx0
  have fy := zeroCap_fields hP hy hy0
  have hrepo : x.repoVec = y.repoVec := fx.2.2.2.2.2.2.2.2.2.2.2.2.2.trans
    fy.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
  ext
  · exact fx.2.2.2.2.1.trans fy.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.1.trans fy.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.2.1.symm
  · exact fx.1.trans fy.1.symm
  · exact fx.2.1.trans fy.2.1.symm
  · exact fx.2.2.1.trans fy.2.2.1.symm
  · exact fx.2.2.2.1.trans fy.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.2.2.2.2.1.symm
  · exact fx.2.2.2.2.2.2.2.2.2.2.2.2.1.trans fy.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  · exact congrFun hrepo 0
  · exact congrFun hrepo 1
  · exact congrFun hrepo 2
  · exact congrFun hrepo 3

private lemma vecToState_c16_feasible_of_checks {P : HospitalParams} (hP : P.WellPosed)
    (Gam : ℝ) (v : Fin 8 → ℝ)
    (heq : ∀ i : Fin 8, combEqLin P .c16 i v = combEqRhs P Gam .c16 i)
    (hnn : ∀ i : Fin 8, 0 ≤ v i)
    (hsl : ∀ k : Fin 3, combSlackRhs P .c16 k < combSlackLin P .c16 k v) :
    Combination.IsFeasibleIn P Gam .c16 (vecToState P .c16 v) ∧
      (vecToState P .c16 v).totalCap = Gam :=
  vecToState_isFeasibleIn hP (by simp) (mem_combPolytope_iff.mpr ⟨heq, hnn, hsl⟩)

/-! ## Section 1: Refutation of Literal `lem: extptperiod2` (with `terminalPenalty`) -/

/-- Period-1 parameters for the `lem: extptperiod2` counterexample (high queue thresholds
`tauE1 = 100`, `tauC = tauN = 400`). -/
noncomputable def ce2Params1 : HospitalParams where
  lam1 := 1; lam2 := 2; lam3 := 1
  s1 := 1 / 2; s2 := 1 / 4; s3 := 1 / 8
  p := 1 / 2; pc := 1 / 2; r := 1 / 2; B := 100; phi := 1
  d10 := 1 / 100; d12 := 1 / 100; d21 := 1 / 100
  d23 := 1 / 100; d32 := 1 / 100; d34 := 1 / 100
  b1 := 1 / 20; b2 := 1 / 20; b3 := 1 / 20
  sig1 := 1; sig2 := 1; sig3 := 1

/-- Period-2 parameters for the `lem: extptperiod2` counterexample. -/
noncomputable def ce2Params2 : HospitalParams where
  lam1 := 2; lam2 := 2; lam3 := 2
  s1 := 1 / 2; s2 := 1 / 4; s3 := 1 / 8
  p := 1 / 2; pc := 1 / 2; r := 1 / 2; B := 100; phi := 1
  d10 := 1 / 100; d12 := 1 / 100; d21 := 1 / 100
  d23 := 1 / 100; d32 := 1 / 100; d34 := 1 / 100
  b1 := 1 / 20; b2 := 1 / 20; b3 := 1 / 20
  sig1 := 1; sig2 := 1; sig3 := 1

lemma ce2Params1_wellPosed : ce2Params1.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ce2Params1]

lemma ce2Params2_wellPosed : ce2Params2.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ce2Params2]

private noncomputable def ce2P1ZeroVec : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 5200 / 5201, 5150 / 5201, 5150 / 5201, 5200 / 5201]

/-- Unique feasible Period-1 state for `(ce2Params1, Gam1 = 0)`. -/
noncomputable def ce2P1ZeroState : FluidState := vecToState ce2Params1 .c16 ce2P1ZeroVec

lemma ce2P1ZeroState_isFeasible :
    IsFeasible ce2Params1 0 ce2P1ZeroState ∧ ce2P1ZeroState.totalCap = 0 := by
  have h := vecToState_c16_feasible_of_checks ce2Params1_wellPosed 0 ce2P1ZeroVec
    (fun i ↦ by
      fin_cases i <;>
        simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
          combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
          repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ce2P1ZeroVec, ce2Params1, HospitalParams.tauC_def,
          HospitalParams.tauN_def] <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ce2P1ZeroVec])
    (fun k ↦ by
      fin_cases k <;>
        simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
          combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ce2P1ZeroVec, ce2Params1] <;> norm_num)
  exact ⟨h.1.1, h.2⟩

private lemma ce2P1_carryover_vals :
    let P2' := carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState
    P2'.lam1 = 15602 / 5201 ∧ P2'.lam2 = 20702 / 5201 ∧ P2'.pc = 1 / 2 ∧
      P2'.lam3 = 15602 / 5201 := by
  have hb1 : bufferS1 ce2P1ZeroState = 5200 / 5201 := by
    simp [bufferS1_def, ce2P1ZeroState, vecToState_qE1, Combination.isHpedFull_def, ce2P1ZeroVec]
  have hb2C : bufferS2C ce2Params1 ce2P1ZeroState = 5150 / 5201 := by
    have ha3 : ce2P1ZeroState.aE3 ≠ 1 := by
      simp [ce2P1ZeroState, vecToState_aE3, Combination.isHpedFull_def]
    rw [bufferS2C_eq_of_aE3_ne_one ha3]
    simp [ce2P1ZeroState, vecToState_qC, Combination.isCFull_def, ce2P1ZeroVec]
  have hb2N : bufferS2N ce2Params1 ce2P1ZeroState = 5150 / 5201 := by
    have ha3 : ce2P1ZeroState.aE3 ≠ 1 := by
      simp [ce2P1ZeroState, vecToState_aE3, Combination.isHpedFull_def]
    rw [bufferS2N_eq_of_aE3_ne_one ha3]
    simp [ce2P1ZeroState, vecToState_qN, Combination.isNFull_def, ce2P1ZeroVec]
  have hb3 : bufferS3 ce2P1ZeroState = 5200 / 5201 := by
    have ha3 : ce2P1ZeroState.aE3 < 1 := by
      simp [ce2P1ZeroState, vecToState_aE3, Combination.isHpedFull_def]
    rw [bufferS3_eq_of_aE3_lt_one ha3]
    simp [ce2P1ZeroState, vecToState_qE23, Combination.isHpedFull_def, ce2P1ZeroVec]
  simp only [carryoverParams_def, effectiveParams_lam1, effectiveParams_lam2, effectiveParams_pc,
    effectiveParams_lam3, hb1, hb2C, hb2N, hb3, ce2Params2]
  norm_num

private noncomputable def ce2P2ZeroVec : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 80605300 / 27050401, 53570200 / 27050401,
    53570200 / 27050401, 80605300 / 27050401]

/-- Zero-allocation Period-2 state beating every full-capacity Period-2 state under
`twoPeriodObj` (due to `terminalPenalty`). -/
noncomputable def ce2P2ZeroState : FluidState :=
  vecToState (carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState) .c16 ce2P2ZeroVec

lemma ce2P2ZeroState_isFeasible :
    IsFeasible (carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState) (1 / 2) ce2P2ZeroState := by
  set P2' := carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState
  have hP2' : P2'.WellPosed :=
    carryoverParams_wellPosed ce2Params1_wellPosed ce2Params2_wellPosed
      ce2P1ZeroState_isFeasible.1 zero_lt_one
  have hv_vals := ce2P1_carryover_vals
  dsimp only at hv_vals
  rcases hv_vals with ⟨hl1, hl2, hpc, hl3⟩
  have hfl : P2'.sig1 = 1 ∧ P2'.sig2 = 1 ∧ P2'.sig3 = 1 ∧ P2'.d10 = 1 / 100 ∧
      P2'.d12 = 1 / 100 ∧ P2'.d21 = 1 / 100 ∧ P2'.d23 = 1 / 100 ∧ P2'.d32 = 1 / 100 ∧
      P2'.d34 = 1 / 100 ∧ P2'.b1 = 1 / 20 ∧ P2'.b2 = 1 / 20 ∧ P2'.b3 = 1 / 20 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [P2', carryoverParams_def, ce2Params2]
  have h := vecToState_c16_feasible_of_checks hP2' 0 ce2P2ZeroVec
    (fun i ↦ by
      fin_cases i <;>
        simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
          combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
          repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ce2P2ZeroVec, hfl, P2', hl1, hl2, hpc, hl3] <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ce2P2ZeroVec])
    (fun k ↦ by
      fin_cases k <;>
        simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
          combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ce2P2ZeroVec, hfl, P2', hl1, hl2, hpc] <;> norm_num)
  exact h.1.1.mono_cap (by norm_num)

private lemma ce2P2ZeroState_cost_lt :
    objective ce2Params2 ce2P2ZeroState * 1 + terminalPenalty ce2Params2 ce2P2ZeroState < 6 := by
  have ha3 : ce2P2ZeroState.aE3 < 1 := by
    simp [ce2P2ZeroState, vecToState_aE3, Combination.isHpedFull_def]
  rw [objective_def, terminalPenalty_def, bufferS1_def, bufferS3_eq_of_aE3_lt_one ha3]
  simp only [ce2P2ZeroState, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3,
    vecToState_qE1, vecToState_qE23, vecToState_qC, vecToState_qN, Combination.isHpedFull_def,
    Combination.isCFull_def, Combination.isNFull_def, ce2P2ZeroVec, ce2Params2, ↓reduceIte,
    Bool.false_eq_true, ite_self]
  norm_num

private lemma ce2_fullCap_cost_ge {x2 : FluidState}
    (hx2 : IsFeasible (carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState) (1 / 2) x2)
    (hcap : x2.totalCap = 1 / 2) :
    25 ≤ objective ce2Params2 x2 * 1 + terminalPenalty ce2Params2 x2 := by
  set P2' := carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState
  have hvals := ce2P1_carryover_vals
  dsimp only at hvals
  rcases hvals with ⟨hl1, hl2, hpc, -⟩
  have hP2' : P2'.WellPosed :=
    carryoverParams_wellPosed ce2Params1_wellPosed ce2Params2_wellPosed
      ce2P1ZeroState_isFeasible.1 zero_lt_one
  have hm := hx2.mu_nonneg
  have hq := hx2.q_nonneg
  have hh := hx2.h_nonneg
  have htc : x2.muE1 + x2.muE23 + x2.muC + x2.muN = 1 / 2 := by
    rwa [FluidState.totalCap_def] at hcap
  have haE1 : x2.aE1 < 1 := lt_of_le_of_ne hx2.aE1_mem.2 fun h1 ↦ by
    have hHP := hx2.flowHP; rw [flowHPEq_def, h1, mul_one] at hHP
    have hb1 : P2'.b1 = 1 / 20 := by simp [P2', carryoverParams_def, ce2Params2]
    have hd21 : P2'.d21 = 1 / 100 := by simp [P2', carryoverParams_def, ce2Params2]
    have hl1' : P2'.lam1 = 15602 / 5201 := hl1
    rw [hl1', hb1, hd21] at hHP
    linarith
  have haE3 : x2.aE3 = 0 := hx2.hped_prio_aE haE1
  have haE2 : x2.aE2 = 0 := le_antisymm (hx2.aE_order.1.trans haE3.le) hx2.aE2_mem.1
  have hmE23 : x2.muE23 = 0 := hx2.hped_prio_mu haE1
  have haC : x2.aC < 1 := lt_of_le_of_ne hx2.aC_mem.2 fun h1 ↦ by
    have hC := hx2.flowC; rw [flowCEq_def, h1, haE2] at hC
    have hp : P2'.p = 1 / 2 := by simp [P2', carryoverParams_def, ce2Params2]
    have hb2 : P2'.b2 = 1 / 20 := by simp [P2', carryoverParams_def, ce2Params2]
    have hl2' : P2'.lam2 = 20702 / 5201 := hl2
    have hpc' : P2'.pc = 1 / 2 := hpc
    rw [hp, hl2', hpc', hb2] at hC; linarith
  have haN : x2.aN < 1 := lt_of_le_of_ne hx2.aN_mem.2 fun h1 ↦ by
    have hN := hx2.flowN; rw [flowNEq_def, h1, haE2] at hN
    have hp : P2'.p = 1 / 2 := by simp [P2', carryoverParams_def, ce2Params2]
    have hb2 : P2'.b2 = 1 / 20 := by simp [P2', carryoverParams_def, ce2Params2]
    have hl2' : P2'.lam2 = 20702 / 5201 := hl2
    have hpc' : P2'.pc = 1 / 2 := hpc
    rw [hp, hl2', hpc', hb2] at hN; linarith
  have htauE1 : P2'.tauE1 = 100 := by
    simp [P2', carryoverParams_def, HospitalParams.tauE1_def, ce2Params2]; norm_num
  have htauC : P2'.tauC = 400 := by
    simp [P2', carryoverParams_def, HospitalParams.tauC_def, ce2Params2]; norm_num
  have htauN : P2'.tauN = 400 := by
    simp [P2', carryoverParams_def, HospitalParams.tauN_def, ce2Params2]; norm_num
  have hqE1 : x2.qE1 = 100 * x2.muE1 := by rw [hx2.qE1_cong haE1, htauE1]; ring
  have hqC : x2.qC = 400 * x2.muC := by rw [hx2.qC_cong haC, htauC]; ring
  have hqN : x2.qN = 400 * x2.muN := by rw [hx2.qN_cong haN, htauN]; ring
  have hobj_nn : 0 ≤ objective ce2Params2 x2 := by
    simpa [P2', carryoverParams_def] using hx2.objective_nonneg hP2'
  have hterm : 25 ≤ terminalPenalty ce2Params2 x2 := by
    rw [terminalPenalty_def, bufferS1_def, bufferS3_eq_of_aE3_lt_one (by linarith)]
    simp only [haE3, zero_ne_one, ↓reduceIte, ce2Params2]
    linarith
  linarith

private lemma extPts_totalCap_eq {P : HospitalParams} (hP : P.WellPosed) {Gam : ℝ}
    {x : FluidState} (hx : x ∈ extPts6to8 P Gam ++ extPts9to16 P Gam) : x.totalCap = Gam := by
  rw [List.mem_append] at hx
  rcases hx with h68 | h916
  · rw [mem_extPts6to8_iff] at h68
    rcases h68 with rfl | rfl | rfl
    · exact extPt6_totalCap_eq P Gam
    · exact extPt7_totalCap_eq P Gam
    · exact extPt8_totalCap_eq P Gam
  · rw [mem_extPts9to16_iff] at h916
    rcases h916 with ⟨b, rfl⟩
    have h4 := basisVec_combEqLin hP Gam b 4
    rw [combEqLin_4, combEqRhs_4] at h4
    rw [FluidState.totalCap_def, basisState_def]
    simpa using h4

/-- **Refutation of literal `lem: extptperiod2`** (`arxivsubmission.tex:1372-1380`):
Under `twoPeriodObj` (`eqn: 2periodobjective`, including `terminalPenalty`), there exist well-posed
parameters with `Gam2 < (carryoverParams P1 P2 t2 x1).lam` for all feasible `x1` such that no
full-capacity Period-2 state (nor any single-period optimal Period-2 state or state in
`extPts6to8 ++ extPts9to16`) is two-period optimal. -/
theorem disproof_literal_extptperiod2 :
    ∃ (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ),
      P1.WellPosed ∧ P2.WellPosed ∧ 0 ≤ Gam1 ∧ 0 < Gam2 ∧ 0 < t1 ∧ 0 < t2 ∧
      (∀ x1, IsFeasible P1 Gam1 x1 → Gam2 < (carryoverParams P1 P2 t2 x1).lam) ∧
      (∃ x1 x2, TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2) ∧
      ∀ x1 x2, TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 →
        (x2.totalCap = Gam2 ∨
          IsOptimal (carryoverParams P1 P2 t2 x1) Gam2 x2 ∨
          x2 ∈ extPts6to8 (carryoverParams P1 P2 t2 x1) Gam2 ++
            extPts9to16 (carryoverParams P1 P2 t2 x1) Gam2) →
        ¬ TwoPeriodOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 := by
  refine ⟨ce2Params1, ce2Params2, 0, 1 / 2, 1, 1, ce2Params1_wellPosed, ce2Params2_wellPosed,
    le_rfl, by norm_num, zero_lt_one, zero_lt_one, ?_,
    ⟨ce2P1ZeroState, ce2P2ZeroState, (twoPeriodFeasible_iff ..).mpr
      ⟨ce2P1ZeroState_isFeasible.1, ce2P2ZeroState_isFeasible⟩⟩, ?_⟩
  · intro x1 hx1
    have hlam : (carryoverParams ce2Params1 ce2Params2 1 x1).lam =
        ce2Params2.lam1 + bufferS1 x1 / 1 +
          (ce2Params2.lam2 + (bufferS2C ce2Params1 x1 + bufferS2N ce2Params1 x1) / 1) +
          (ce2Params2.lam3 + bufferS3 x1 / 1) := by
      simp [HospitalParams.lam_def, carryoverParams_def]
    rw [hlam]
    have hb1 := bufferS1_nonneg hx1
    have hb2C := bufferS2C_nonneg ce2Params1_wellPosed hx1
    have hb2N := bufferS2N_nonneg ce2Params1_wellPosed hx1
    have hb3 := bufferS3_nonneg hx1
    dsimp [ce2Params2]
    linarith
  · intro x1 x2 hfeas hcond hopt
    rw [twoPeriodFeasible_iff] at hfeas
    have hx1_cap : x1.totalCap = 0 := by
      have hm := hfeas.1.mu_nonneg
      have hle := hfeas.1.cap_le; rw [FluidState.totalCap_def] at hle ⊢; linarith
    have hx1_eq : x1 = ce2P1ZeroState :=
      eq_of_totalCap_eq_zero ce2Params1_wellPosed hfeas.1 ce2P1ZeroState_isFeasible.1 hx1_cap
        ce2P1ZeroState_isFeasible.2
    subst hx1_eq
    have hP2' : (carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState).WellPosed :=
      carryoverParams_wellPosed ce2Params1_wellPosed ce2Params2_wellPosed hfeas.1 zero_lt_one
    have hlam_gt : (1 / 2 : ℝ) < (carryoverParams ce2Params1 ce2Params2 1 ce2P1ZeroState).lam := by
      have hvals := ce2P1_carryover_vals; dsimp only at hvals
      rw [HospitalParams.lam_def, hvals.1, hvals.2.1, hvals.2.2.2]; norm_num
    have hcap2 : x2.totalCap = 1 / 2 := by
      rcases hcond with h | h | h
      · exact h
      · exact h.totalCap_eq_of_lt_lam hP2' hlam_gt
      · exact extPts_totalCap_eq hP2' h
    have hle_opt := ((twoPeriodOptimal_iff_unnorm (by norm_num : (0 : ℝ) < 1 + 1) _ _).mp hopt).2
      ce2P1ZeroState ce2P2ZeroState ((twoPeriodFeasible_iff ..).mpr
        ⟨ce2P1ZeroState_isFeasible.1, ce2P2ZeroState_isFeasible⟩)
    rw [twoPeriodUnnormObj_eq, twoPeriodUnnormObj_eq] at hle_opt
    linarith [ce2P2ZeroState_cost_lt, ce2_fullCap_cost_ge hfeas.2 hcap2]

/-! ## Section 2: Refutation of `lem: thefinallemma`, `prop: 2periods`, and `thm: nperiods` -/

/-- Period-1 parameters for the two-period and `n`-period interior-optimality counterexample. -/
noncomputable def ceP1 : HospitalParams where
  lam1 := 1; lam2 := 6 / 5; lam3 := 1 / 10
  s1 := 4 / 5; s2 := 1 / 2; s3 := 1 / 10
  p := 1 / 2; pc := 11 / 20; r := 1 / 5; B := 1 / 20; phi := 1 / 2
  d10 := 1 / 2; d12 := 1 / 100; d21 := 1 / 100
  d23 := 1 / 100; d32 := 1 / 100; d34 := 1 / 10
  b1 := 1 / 20; b2 := 1 / 20; b3 := 1 / 20
  sig1 := 1 / 2; sig2 := 1 / 4; sig3 := 1 / 2

/-- Period-2 parameters for the two-period and `n`-period interior-optimality counterexample. -/
noncomputable def ceP2 : HospitalParams where
  lam1 := 1 / 10; lam2 := 1 / 2; lam3 := 1 / 10
  s1 := 4 / 5; s2 := 1 / 2; s3 := 1 / 10
  p := 1 / 2; pc := 11 / 20; r := 1 / 5; B := 1 / 20; phi := 1 / 2
  d10 := 1 / 2; d12 := 1 / 100; d21 := 1 / 100
  d23 := 1 / 100; d32 := 1 / 100; d34 := 1 / 10
  b1 := 1 / 20; b2 := 1 / 20; b3 := 1 / 20
  sig1 := 1 / 2; sig2 := 1 / 4; sig3 := 1 / 2

lemma ceP1_wellPosed : ceP1.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ceP1]

lemma ceP2_wellPosed : ceP2.WellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [ceP2]

private noncomputable def ceP1IntVec : Fin 8 → ℝ :=
  ![1 / 4, 0, 0, 1 / 4, 1293373 / 1661850, 163846771 / 66474000,
    72506449 / 66474000, 738601 / 3323700]

private noncomputable def ceP1B16aVec : Fin 8 → ℝ :=
  ![1 / 2, 0, 0, 0, 17926 / 33237, 408859 / 166185, 37169 / 18465, 7886 / 33237]

private noncomputable def ceP1B16bVec : Fin 8 → ℝ :=
  ![0, 0, 1 / 2, 0, 281741 / 276975, 6841657 / 11079000, 7461361 / 3693000, 114767 / 553950]

private noncomputable def ceP1B16cVec : Fin 8 → ℝ :=
  ![0, 0, 0, 1 / 2, 281741 / 276975, 82074971 / 33237000, 5602249 / 33237000, 114767 / 553950]

private noncomputable def ceP1ZeroVec : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 11462 / 11079, 273691 / 110790, 24881 / 12310, 2632 / 11079]

/-- Strictly interior Period-1 state (`mu = (1/4, 0, 0, 1/4)` in Combination `16`). -/
noncomputable def ceP1IntState : FluidState := vecToState ceP1 .c16 ceP1IntVec

/-- Extreme point `b16a` (`mu = (1/2, 0, 0, 0)`) of `combClosedPolytope ceP1 (1/2) .c16`. -/
noncomputable def ceP1B16aState : FluidState := vecToState ceP1 .c16 ceP1B16aVec

/-- Extreme point `b16b` (`mu = (0, 0, 1/2, 0)`) of `combClosedPolytope ceP1 (1/2) .c16`. -/
noncomputable def ceP1B16bState : FluidState := vecToState ceP1 .c16 ceP1B16bVec

/-- Extreme point `b16c` (`mu = (0, 0, 0, 1/2)`) of `combClosedPolytope ceP1 (1/2) .c16`. -/
noncomputable def ceP1B16cState : FluidState := vecToState ceP1 .c16 ceP1B16cVec

/-- Zero-allocation Period-1 state (`mu = 0`) for `ceP1`. -/
noncomputable def ceP1ZeroState : FluidState := vecToState ceP1 .c16 ceP1ZeroVec

private lemma ceP1_c16_poly_check (v : Fin 8 → ℝ) (Gam : ℝ)
    (heq : ∀ i : Fin 8, combEqLin ceP1 .c16 i v = combEqRhs ceP1 Gam .c16 i)
    (hnn : ∀ i : Fin 8, 0 ≤ v i)
    (hsl : ∀ k : Fin 3, combSlackRhs ceP1 .c16 k < combSlackLin ceP1 .c16 k v) :
    Combination.IsFeasibleIn ceP1 Gam .c16 (vecToState ceP1 .c16 v) ∧
      (vecToState ceP1 .c16 v).totalCap = Gam :=
  vecToState_isFeasibleIn ceP1_wellPosed (by simp) (mem_combPolytope_iff.mpr ⟨heq, hnn, hsl⟩)

lemma ceP1IntState_isFeasibleIn :
    Combination.IsFeasibleIn ceP1 (1 / 2) .c16 ceP1IntState := by
  refine (ceP1_c16_poly_check ceP1IntVec (1 / 2) ?_ ?_ ?_).1
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1IntVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro i; fin_cases i <;> norm_num [ceP1IntVec]
  · intro k; fin_cases k <;>
      simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
        combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1IntVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num

lemma ceP1B16aState_isFeasibleIn :
    Combination.IsFeasibleIn ceP1 (1 / 2) .c16 ceP1B16aState := by
  refine (ceP1_c16_poly_check ceP1B16aVec (1 / 2) ?_ ?_ ?_).1
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16aVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro i; fin_cases i <;> norm_num [ceP1B16aVec]
  · intro k; fin_cases k <;>
      simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
        combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16aVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num

lemma ceP1B16bState_isFeasibleIn :
    Combination.IsFeasibleIn ceP1 (1 / 2) .c16 ceP1B16bState := by
  refine (ceP1_c16_poly_check ceP1B16bVec (1 / 2) ?_ ?_ ?_).1
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16bVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro i; fin_cases i <;> norm_num [ceP1B16bVec]
  · intro k; fin_cases k <;>
      simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
        combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16bVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num

lemma ceP1B16cState_isFeasibleIn :
    Combination.IsFeasibleIn ceP1 (1 / 2) .c16 ceP1B16cState := by
  refine (ceP1_c16_poly_check ceP1B16cVec (1 / 2) ?_ ?_ ?_).1
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16cVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro i; fin_cases i <;> norm_num [ceP1B16cVec]
  · intro k; fin_cases k <;>
      simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
        combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16cVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num

lemma ceP1ZeroState_isFeasible :
    IsFeasible ceP1 (1 / 2) ceP1ZeroState ∧ ceP1ZeroState.totalCap = 0 := by
  have h := ceP1_c16_poly_check ceP1ZeroVec 0 (fun i ↦ by
    fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1ZeroVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ceP1ZeroVec])
    (fun k ↦ by
      fin_cases k <;>
        simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
          combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ceP1ZeroVec, ceP1] <;> norm_num)
  exact ⟨h.1.1.mono_cap (by norm_num), h.2⟩

private lemma ceP1_c16_carryover_vals (v : Fin 8 → ℝ) (x : FluidState)
    (hx : x = vecToState ceP1 .c16 v)
    (hv2 : 0 ≤ v 2) (hv3 : 0 ≤ v 3) (hv5 : 0 ≤ v 5) (hv6 : 0 ≤ v 6) :
    let P2' := carryoverParams ceP1 ceP2 5 x
    P2'.lam1 = 1 / 10 + (v 4 + (1 / 20) * v 0) / 5 ∧
      P2'.lam2 = 1 / 2 + ((v 5 + (1 / 5) * v 2) + (v 6 + (1 / 5) * v 3)) / 5 ∧
      P2'.lam2 * P2'.pc = 11 / 40 + (v 5 + (1 / 5) * v 2) / 5 ∧
      P2'.lam2 * (1 - P2'.pc) = 9 / 40 + (v 6 + (1 / 5) * v 3) / 5 ∧
      P2'.lam3 = 1 / 10 + v 7 / 5 := by
  intro P2'
  have ha3 : x.aE3 = 0 := by rw [hx]; simp [vecToState_aE3, Combination.isHpedFull_def]
  have hb1 : bufferS1 x = v 4 + (1 / 20) * v 0 := by
    rw [hx]; simp only [bufferS1_def, vecToState_h1, vecToState_qE1, Combination.isHpedFull_def,
      Bool.false_eq_true, ↓reduceIte, HospitalParams.tauE1_def, ceP1]; ring
  have hb2C : bufferS2C ceP1 x = v 5 + (1 / 5) * v 2 := by
    rw [bufferS2C_eq_of_aE3_ne_one (by rw [ha3]; norm_num), hx]
    simp only [vecToState_h2C, vecToState_qC, Combination.isCFull_def, Bool.false_eq_true,
      ↓reduceIte, HospitalParams.tauC_def, ceP1]; ring
  have hb2N : bufferS2N ceP1 x = v 6 + (1 / 5) * v 3 := by
    rw [bufferS2N_eq_of_aE3_ne_one (by rw [ha3]; norm_num), hx]
    simp only [vecToState_h2N, vecToState_qN, Combination.isNFull_def, Bool.false_eq_true,
      ↓reduceIte, HospitalParams.tauN_def, ceP1]; ring
  have hb3 : bufferS3 x = v 7 := by
    rw [bufferS3_eq_of_aE3_lt_one (by rw [ha3]; norm_num), hx]
    simp [vecToState_h3, vecToState_qE23, Combination.isHpedFull_def]
  have hden : ceP2.lam2 + (bufferS2C ceP1 x + bufferS2N ceP1 x) / 5 ≠ 0 := by
    rw [hb2C, hb2N]; dsimp [ceP2]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [P2', carryoverParams_def, hb1, ceP2]
  · simp [P2', carryoverParams_def, hb2C, hb2N, ceP2]
  · rw [show P2' = effectiveParams ceP2 5 (bufferS1 x) (bufferS2C ceP1 x)
        (bufferS2N ceP1 x) (bufferS3 x) from carryoverParams_def ..,
      effectiveParams_lam2_mul_pc hden, hb2C]
    dsimp [ceP2]; ring
  · rw [show P2' = effectiveParams ceP2 5 (bufferS1 x) (bufferS2C ceP1 x)
        (bufferS2N ceP1 x) (bufferS3 x) from carryoverParams_def ..,
      effectiveParams_lam2_mul_one_sub_pc hden, hb2N]
    dsimp [ceP2]; ring
  · simp [P2', carryoverParams_def, hb3, ceP2]

private lemma ceP1Int_carryover_vals :
    let P2' := carryoverParams ceP1 ceP2 5 ceP1IntState
    P2'.lam1 = 17160569 / 66474000 ∧
      P2'.lam2 = 5073274 / 4154625 ∧
      P2'.pc = 255248521 / 405861920 ∧
      P2'.lam2 * P2'.pc = 255248521 / 332370000 ∧
      P2'.lam2 * (1 - P2'.pc) = 150613399 / 332370000 ∧
      P2'.lam3 = 2400451 / 16618500 := by
  have h := ceP1_c16_carryover_vals ceP1IntVec ceP1IntState rfl (by norm_num [ceP1IntVec])
    (by norm_num [ceP1IntVec]) (by norm_num [ceP1IntVec]) (by norm_num [ceP1IntVec])
  dsimp only at h
  have hl1 : (carryoverParams ceP1 ceP2 5 ceP1IntState).lam1 = 17160569 / 66474000 := by
    rw [h.1]; norm_num [ceP1IntVec]
  have hl2 : (carryoverParams ceP1 ceP2 5 ceP1IntState).lam2 = 5073274 / 4154625 := by
    rw [h.2.1]; norm_num [ceP1IntVec]
  have hl2C : (carryoverParams ceP1 ceP2 5 ceP1IntState).lam2 *
      (carryoverParams ceP1 ceP2 5 ceP1IntState).pc = 255248521 / 332370000 := by
    rw [h.2.2.1]; norm_num [ceP1IntVec]
  have hl2N : (carryoverParams ceP1 ceP2 5 ceP1IntState).lam2 *
      (1 - (carryoverParams ceP1 ceP2 5 ceP1IntState).pc) = 150613399 / 332370000 := by
    rw [h.2.2.2.1]; norm_num [ceP1IntVec]
  have hpc : (carryoverParams ceP1 ceP2 5 ceP1IntState).pc = 255248521 / 405861920 := by
    rw [hl2] at hl2C; linarith
  have hl3 : (carryoverParams ceP1 ceP2 5 ceP1IntState).lam3 = 2400451 / 16618500 := by
    rw [h.2.2.2.2]; norm_num [ceP1IntVec]
  exact ⟨hl1, hl2, hpc, hl2C, hl2N, hl3⟩

private noncomputable def ceP2IntVec : Fin 8 → ℝ :=
  ![65144407734507657273083 / 251027817374534496608700, 0,
    373142719110702608405 / 10041112694981379864348,
    113797887318625649973317 / 251027817374534496608700,
    178757979837193617701 / 6972994927070402683575,
    3406234045238080406003729 / 1255139086872672483043500,
    4468210055573819731351 / 1255139086872672483043500,
    17656144769129848189619 / 62756954343633624152175]

/-- Feasible Period-2 state (`b10b` in Combination `10`) paired with `ceP1IntState`. -/
noncomputable def ceP2IntState : FluidState :=
  vecToState (carryoverParams ceP1 ceP2 5 ceP1IntState) .c10 ceP2IntVec

private lemma ceP2_carryover_fields (x1 : FluidState) :
    let P2' := carryoverParams ceP1 ceP2 5 x1
    P2'.sig1 = 1 / 2 ∧ P2'.sig2 = 1 / 4 ∧ P2'.sig3 = 1 / 2 ∧ P2'.d10 = 1 / 2 ∧
      P2'.d12 = 1 / 100 ∧ P2'.d21 = 1 / 100 ∧ P2'.d23 = 1 / 100 ∧ P2'.d32 = 1 / 100 ∧
      P2'.d34 = 1 / 10 ∧ P2'.b1 = 1 / 20 ∧ P2'.b2 = 1 / 20 ∧ P2'.b3 = 1 / 20 ∧
      P2'.tauC = 1 / 5 ∧ P2'.tauN = 1 / 5 ∧ P2'.tauE3 = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [carryoverParams_def, HospitalParams.tauC_def, HospitalParams.tauN_def,
      HospitalParams.tauE3_def, ceP2] <;> norm_num

lemma ceP2IntState_isFeasible :
    IsFeasible (carryoverParams ceP1 ceP2 5 ceP1IntState) (3 / 4) ceP2IntState := by
  set P2' := carryoverParams ceP1 ceP2 5 ceP1IntState
  have hP2' : P2'.WellPosed :=
    carryoverParams_wellPosed ceP1_wellPosed ceP2_wellPosed ceP1IntState_isFeasibleIn.1
      (by norm_num)
  have hvals := ceP1Int_carryover_vals
  dsimp only at hvals
  rcases hvals with ⟨hl1, hl2, hpc, -, -, hl3⟩
  have hfl := ceP2_carryover_fields ceP1IntState
  dsimp only at hfl
  have hv : ceP2IntVec ∈ combPolytope P2' (3 / 4) .c10 := by
    rw [mem_combPolytope_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;>
        simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
          combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
          repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ceP2IntVec, P2', hfl, hl1, hl2, hpc, hl3] <;>
        norm_num
    · fin_cases i <;> norm_num [ceP2IntVec]
    · fin_cases k <;>
        simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0, combSlackRhs_1,
          combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
          Combination.isNFull_def, ceP2IntVec, P2', hfl, hl2, hpc, hl3] <;> norm_num
  exact (vecToState_isFeasibleIn hP2' (by simp) hv).1.1

lemma ceInt_twoPeriodFeasible :
    TwoPeriodFeasible ceP1 ceP2 (1 / 2) (3 / 4) 5 ceP1IntState ceP2IntState :=
  (twoPeriodFeasible_iff ..).mpr ⟨ceP1IntState_isFeasibleIn.1, ceP2IntState_isFeasible⟩

lemma ceInt_unnormObj_lt :
    twoPeriodUnnormObj ceP1 ceP2 6 5 ceP1IntState ceP2IntState < 256 / 25 := by
  have ha3 : ceP2IntState.aE3 = 0 := by
    simp [ceP2IntState, vecToState_aE3, Combination.isHpedFull_def, ceP2IntVec]
  rw [twoPeriodUnnormObj_eq, objective_def, objective_def, terminalPenalty_def, bufferS1_def,
    bufferS3_eq_of_aE3_lt_one (by rw [ha3]; norm_num),
    ite_eq_right (fun h ↦ absurd h (by rw [ha3]; norm_num))]
  simp only [ceP1IntState, ceP2IntState, vecToState_h1, vecToState_h2C, vecToState_h2N,
    vecToState_h3, vecToState_qE1, vecToState_qE23, vecToState_qC, vecToState_qN,
    Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def, ceP1IntVec,
    ceP2IntVec, ↓reduceIte, Bool.false_eq_true, carryoverParams_def,
    effectiveParams_tauE3, HospitalParams.tauC_def, ceP1, ceP2]
  norm_num

/-! ### Period-1 Extreme-Point Classification for `(ceP1, Gam1 = 1/2)` -/

private lemma ceP1_feasible_in_c16 {x1 : FluidState} (hx1 : IsFeasible ceP1 (1 / 2) x1) :
    Combination.IsFeasibleIn ceP1 (1 / 2) .c16 x1 := by
  have hm := hx1.mu_nonneg
  have hq := hx1.q_nonneg
  have hh := hx1.h_nonneg
  have hcap : x1.muE1 + x1.muE23 + x1.muC + x1.muN ≤ 1 / 2 := by
    simpa [FluidState.totalCap_def] using hx1.cap_le
  have haE1 : x1.aE1 < 1 := lt_of_le_of_ne hx1.aE1_mem.2 fun h1 ↦ by
    have hHP := hx1.flowHP; rw [flowHPEq_def, h1, mul_one] at hHP; dsimp [ceP1] at hHP; linarith
  have haE3 : x1.aE3 = 0 := hx1.hped_prio_aE haE1
  have haE2 : x1.aE2 = 0 := le_antisymm (hx1.aE_order.1.trans haE3.le) hx1.aE2_mem.1
  have haC : x1.aC < 1 := lt_of_le_of_ne hx1.aC_mem.2 fun h1 ↦ by
    have hC := hx1.flowC; rw [flowCEq_def, h1, haE2] at hC; dsimp [ceP1] at hC; linarith
  have haN : x1.aN < 1 := lt_of_le_of_ne hx1.aN_mem.2 fun h1 ↦ by
    have hN := hx1.flowN; rw [flowNEq_def, h1, haE2] at hN; dsimp [ceP1] at hN; linarith
  exact ⟨hx1, ⟨⟨hx1.aE1_mem.1, haE1⟩, haE2, haE3⟩, ⟨hx1.aC_mem.1, haC⟩, ⟨hx1.aN_mem.1, haN⟩⟩

private lemma ceP1_combClosedPolytope_eq_c16 {c : Combination} (hc : c.IsLinComb)
    {v : Fin 8 → ℝ} (hv : v ∈ combClosedPolytope ceP1 (1 / 2) c) : c = .c16 := by
  rw [mem_combClosedPolytope_iff] at hv
  rcases hv with ⟨heq, hnn, -⟩
  have h4 := heq 4; rw [combEqLin_4, combEqRhs_4] at h4
  have h5 := heq 5; rw [combEqLin_5, combEqRhs_5] at h5
  have h6 := heq 6; rw [combEqLin_6, combEqRhs_6] at h6
  have h7 := heq 7; rw [combEqLin_7, combEqRhs_7] at h7
  rw [Combination.isLinComb_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
      ceP1] at h5; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
  · simp [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
      HospitalParams.tauC_def, ceP1] at h5; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
  · simp [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
      HospitalParams.tauN_def, ceP1] at h5; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
  · simp [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
      HospitalParams.tauC_def, HospitalParams.tauN_def, ceP1] at h5
    linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
  · simp [Combination.isCFull_def, ceP1] at h6; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 5]
  · simp [Combination.isNFull_def, ceP1] at h7; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 6]
  · simp [Combination.isCFull_def, ceP1] at h6; linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 5]
  · rfl

private lemma ceP1_basisVec_eq :
    basisVec ceP1 (1 / 2) .b16a = ceP1B16aVec ∧
      basisVec ceP1 (1 / 2) .b16b = ceP1B16bVec ∧
      basisVec ceP1 (1 / 2) .b16c = ceP1B16cVec := by
  have hb (b : LinBasis) (hbc : b.comb = .c16) (v : Fin 8 → ℝ)
      (heq : ∀ i : Fin 8, combEqLin ceP1 .c16 i v = combEqRhs ceP1 (1 / 2) .c16 i)
      (h6 : ∀ k : Fin 4, b.row6Coord = some k → v (k.castAdd 4) = 0)
      (h7 : ∀ k : Fin 4, b.row7Coord = some k → v (k.castAdd 4) = 0) :
      basisVec ceP1 (1 / 2) b = v :=
    (basisVec_unique ceP1_wellPosed (hbc ▸ heq) h6 h7).symm
  refine ⟨hb .b16a (by simp [LinBasis.comb_def]) ceP1B16aVec ?_ ?_ ?_,
    hb .b16b (by simp [LinBasis.comb_def]) ceP1B16bVec ?_ ?_ ?_,
    hb .b16c (by simp [LinBasis.comb_def]) ceP1B16cVec ?_ ?_ ?_⟩
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16aVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro k hk
    simp only [LinBasis.row6Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16aVec]
  · intro k hk
    simp only [LinBasis.row7Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16aVec]
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16bVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro k hk
    simp only [LinBasis.row6Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16bVec]
  · intro k hk
    simp only [LinBasis.row7Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16bVec]
  · intro i; fin_cases i <;>
      simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5,
        combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2,
        repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, ceP1B16cVec, ceP1, HospitalParams.tauC_def,
        HospitalParams.tauN_def] <;> norm_num
  · intro k hk
    simp only [LinBasis.row6Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16cVec]
  · intro k hk
    simp only [LinBasis.row7Coord_def, Option.some.injEq] at hk; subst hk; norm_num [ceP1B16cVec]

private lemma ceP1_extremePoints_eq {c : Combination} (hc : c.IsLinComb) {v : Fin 8 → ℝ}
    (hv : v ∈ Set.extremePoints ℝ (combClosedPolytope ceP1 (1 / 2) c)) :
    c = .c16 ∧ (v = ceP1B16aVec ∨ v = ceP1B16bVec ∨ v = ceP1B16cVec) := by
  have hmem := extremePoints_subset hv
  have hc16 : c = .c16 := ceP1_combClosedPolytope_eq_c16 hc hmem
  subst hc16
  rw [mem_combClosedPolytope_iff] at hmem
  have h4 := hmem.1 4; rw [combEqLin_4, combEqRhs_4] at h4
  have hnn := hmem.2.1
  have hsl : ∀ k : Fin 3, combSlackRhs ceP1 .c16 k < combSlackLin ceP1 .c16 k v := fun k ↦ by
    fin_cases k
    · change combSlackRhs ceP1 .c16 0 < combSlackLin ceP1 .c16 0 v
      rw [combSlackRhs_0, combSlackLin_0]
      simp only [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
        Bool.false_eq_true, ↓reduceIte, HospitalParams.tauC_def, HospitalParams.tauN_def, ceP1]
      linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 4]
    · change combSlackRhs ceP1 .c16 1 < combSlackLin ceP1 .c16 1 v
      rw [combSlackRhs_1, combSlackLin_1]
      simp only [Combination.isCFull_def, Bool.false_eq_true, ↓reduceIte, ceP1]
      linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 5]
    · change combSlackRhs ceP1 .c16 2 < combSlackLin ceP1 .c16 2 v
      rw [combSlackRhs_2, combSlackLin_2]
      simp only [Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, ceP1]
      linarith [hnn 0, hnn 1, hnn 2, hnn 3, hnn 6]
  obtain ⟨b, hb, rfl⟩ := mem_extremePoints_eq_basisVec ceP1_wellPosed hc hv hsl
  rw [LinBasis.ofComb_def] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hbv := ceP1_basisVec_eq
  rcases hb with rfl | rfl | rfl
  · exact ⟨rfl, Or.inl hbv.1⟩
  · exact ⟨rfl, Or.inr (Or.inl hbv.2.1)⟩
  · exact ⟨rfl, Or.inr (Or.inr hbv.2.2)⟩

private lemma ceP1_extPts_feasible_eq {x1 : FluidState} (hx1 : IsFeasible ceP1 (1 / 2) x1)
    (hmem : x1 ∈ extPts6to8 ceP1 (1 / 2) ++ extPts9to16 ceP1 (1 / 2)) :
    x1 = ceP1B16aState ∨ x1 = ceP1B16bState ∨ x1 = ceP1B16cState := by
  have hc16 := ceP1_feasible_in_c16 hx1
  have hin := hc16.2; rw [Combination.inComb_def] at hin
  rw [List.mem_append] at hmem
  rcases hmem with h68 | h916
  · rw [mem_extPts6to8_iff] at h68
    rcases h68 with rfl | rfl | rfl
    · have hlt := hin.1.1.2; rw [extPt6_def] at hlt; dsimp at hlt; linarith
    · have hlt := hin.1.1.2; rw [extPt7_def] at hlt; dsimp at hlt; linarith
    · have hlt := hin.1.1.2; rw [extPt8_def] at hlt; dsimp at hlt; linarith
  · rw [mem_extPts9to16_iff] at h916
    rcases h916 with ⟨b, rfl⟩
    have hbv := ceP1_basisVec_eq
    cases b <;>
      simp only [basisState_def, LinBasis.comb_def, vecToState_aE1, vecToState_aC, vecToState_aN,
        Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
        ↓reduceIte, Bool.false_eq_true] at hin ⊢
    all_goals try linarith
    · exact Or.inl (by rw [ceP1B16aState, ← hbv.1])
    · exact Or.inr (Or.inl (by rw [ceP1B16bState, ← hbv.2.1]))
    · exact Or.inr (Or.inr (by rw [ceP1B16cState, ← hbv.2.2]))

private lemma ceP1IntState_not_extreme :
    (∀ c : Combination, c.IsLinComb →
      stateToVec ceP1IntState ∉ Set.extremePoints ℝ (combClosedPolytope ceP1 (1 / 2) c)) ∧
      ceP1IntState ∉ extPts6to8 ceP1 (1 / 2) ++ extPts9to16 ceP1 (1 / 2) := by
  constructor
  · intro c hc hmem
    obtain ⟨_, hvec⟩ := ceP1_extremePoints_eq hc hmem
    have hv : stateToVec ceP1IntState = ceP1IntVec := stateToVec_vecToState _ _ _
    rw [hv] at hvec
    rcases hvec with h | h | h
    · have h0 := congrFun h 0; norm_num [ceP1IntVec, ceP1B16aVec] at h0
    · have h0 := congrFun h 0; norm_num [ceP1IntVec, ceP1B16bVec] at h0
    · have h0 := congrFun h 0; norm_num [ceP1IntVec, ceP1B16cVec] at h0
  · intro hmem
    rcases ceP1_extPts_feasible_eq ceP1IntState_isFeasibleIn.1 hmem with h | h | h
    · have := congrArg FluidState.muE1 h
      simp [ceP1IntState, ceP1B16aState, ceP1IntVec, ceP1B16aVec] at this
    · have := congrArg FluidState.muE1 h
      simp [ceP1IntState, ceP1B16bState, ceP1IntVec, ceP1B16bVec] at this
    · have := congrArg FluidState.muE1 h
      simp [ceP1IntState, ceP1B16cState, ceP1IntVec, ceP1B16cVec] at this

/-! ### Period-2 Exact Rational LP Dual Lower Bounds -/

private lemma ceP2_base_constraints {x1 x2 : FluidState}
    (hx1 : IsFeasible ceP1 (1 / 2) x1)
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 x1) (3 / 4) x2) :
    let P2' := carryoverParams ceP1 ceP2 5 x1
    let s1 := x2.muE1
    let s2C := served2C P2' x2
    let s2N := served2N P2' x2
    let s3 := served3 P2' x2
    let q2 := if x2.aE3 = 1 then x2.qE23 else 0
    let q3 := if x2.aE3 < 1 then x2.qE23 else 0
    (101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
        (1 / 100) * x2.qC - (1 / 100) * x2.qN = P2'.lam1 ∧
      -(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
        (1 / 100) * x2.h3 + s2C + s2N = P2'.lam2 ∧
      -(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3 = P2'.lam3 ∧
      s1 + s2C + s2N + s3 ≤ 3 / 4 ∧
      s1 - (1 / 20) * x2.h1 - (1 / 100) * x2.qC - (1 / 100) * x2.qN ≤ P2'.lam1 ∧
      (0 ≤ x2.h1 ∧ 0 ≤ x2.h2C ∧ 0 ≤ x2.h2N ∧ 0 ≤ x2.h3 ∧
        0 ≤ s1 ∧ 0 ≤ s2C ∧ 0 ≤ s2N ∧ 0 ≤ s3 ∧
        0 ≤ x2.qE1 ∧ 0 ≤ q2 ∧ 0 ≤ q3 ∧ 0 ≤ x2.qC ∧ 0 ≤ x2.qN) ∧
      objective ceP2 x2 * 5 + terminalPenalty ceP2 x2 =
        (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
        (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN := by
  intro P2' s1 s2C s2N s3 q2 q3
  have hP2' : P2'.WellPosed :=
    carryoverParams_wellPosed ceP1_wellPosed ceP2_wellPosed hx1 (by norm_num)
  have hfl := ceP2_carryover_fields x1
  dsimp only at hfl
  have hM := repoMatrixFree_mulVec_repoVec hx2
  have h0 := congrFun hM 0; have h1 := congrFun hM 1
  have h2 := congrFun hM 2; have h3 := congrFun hM 3
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, repoMatrixFree_apply_00,
    repoMatrixFree_apply_01, repoMatrixFree_apply_02, repoMatrixFree_apply_03,
    repoMatrixFree_apply_10, repoMatrixFree_apply_11, repoMatrixFree_apply_12,
    repoMatrixFree_apply_13, repoMatrixFree_apply_20, repoMatrixFree_apply_21,
    repoMatrixFree_apply_22, repoMatrixFree_apply_23, repoMatrixFree_apply_30,
    repoMatrixFree_apply_31, repoMatrixFree_apply_32, repoMatrixFree_apply_33,
    FluidState.repoVec_zero, FluidState.repoVec_one, FluidState.repoVec_two,
    FluidState.repoVec_three, repoNetRhs_zero, repoNetRhs_one, repoNetRhs_two,
    repoNetRhs_three, hfl] at h0 h1 h2 h3
  have hE0 : (101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
      (1 / 100) * x2.qC - (1 / 100) * x2.qN = P2'.lam1 := by
    dsimp [s1, P2'] at h0 ⊢; linarith
  have hE12 : -(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
      (1 / 100) * x2.h3 + s2C + s2N = P2'.lam2 := by
    dsimp [s2C, s2N, P2'] at h1 h2 ⊢; linarith
  have hE3 : -(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3 = P2'.lam3 := by
    dsimp [s3, P2'] at h3 ⊢; linarith
  have hUcap : s1 + s2C + s2N + s3 ≤ 3 / 4 := by
    rw [← totalCap_eq_sum_served hx2]; exact hx2.cap_le
  have hUs1 : s1 - (1 / 20) * x2.h1 - (1 / 100) * x2.qC - (1 / 100) * x2.qN ≤ P2'.lam1 := by
    have hHP := hx2.flowHP; rw [flowHPEq_def, hfl.2.2.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.1] at hHP
    have hpos : 0 ≤ P2'.lam1 + (1 / 20) * x2.h1 + (x2.qC + x2.qN) * (1 / 100) := by
      linarith [hP2'.lam1_pos, hx2.h_nonneg.1, hx2.q_nonneg.2.2.1, hx2.q_nonneg.2.2.2]
    have hmul : (P2'.lam1 + (1 / 20) * x2.h1 + (x2.qC + x2.qN) * (1 / 100)) * x2.aE1 ≤
        (P2'.lam1 + (1 / 20) * x2.h1 + (x2.qC + x2.qN) * (1 / 100)) * 1 :=
      mul_le_mul_of_nonneg_left hx2.aE1_mem.2 hpos
    dsimp [s1, P2'] at hmul hHP ⊢; linarith
  have hs2C_nn : 0 ≤ s2C := by
    rw [show s2C = served2C P2' x2 from rfl, served2C_def]
    have hf1 : (1 - x2.aE2) * (1 - x2.aC) ≤ 1 := by
      nlinarith [hx2.aE2_mem.1, hx2.aE2_mem.2, hx2.aC_mem.1, hx2.aC_mem.2]
    exact mul_nonneg (sub_nonneg.mpr hf1)
      (add_nonneg (mul_nonneg hP2'.lam2_pos.le hP2'.pc_pos.le)
        (mul_nonneg hP2'.b2_nonneg hx2.h_nonneg.2.1))
  have hs2N_nn : 0 ≤ s2N := by
    rw [show s2N = served2N P2' x2 from rfl, served2N_def]
    have hf1 : (1 - x2.aE2) * (1 - x2.aN) ≤ 1 := by
      nlinarith [hx2.aE2_mem.1, hx2.aE2_mem.2, hx2.aN_mem.1, hx2.aN_mem.2]
    exact mul_nonneg (sub_nonneg.mpr hf1)
      (add_nonneg (mul_nonneg hP2'.lam2_pos.le (sub_nonneg.mpr hP2'.pc_lt_one.le))
        (mul_nonneg hP2'.b2_nonneg hx2.h_nonneg.2.2.1))
  have hs3_nn : 0 ≤ s3 := by
    rw [show s3 = served3 P2' x2 from rfl, served3_def]
    exact mul_nonneg (add_nonneg hP2'.lam3_pos.le (mul_nonneg hP2'.b3_nonneg hx2.h_nonneg.2.2.2))
      hx2.aE3_mem.1
  have hq2_nn : 0 ≤ q2 := by dsimp [q2]; split_ifs <;> [exact hx2.q_nonneg.2.1; exact le_rfl]
  have hq3_nn : 0 ≤ q3 := by dsimp [q3]; split_ifs <;> [exact hx2.q_nonneg.2.1; exact le_rfl]
  have hobj : objective ceP2 x2 * 5 + terminalPenalty ceP2 x2 =
      (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
      (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN := by
    rw [objective_def, terminalPenalty_def, bufferS1_def, bufferS3_def]
    dsimp [q2, q3, ceP2]; ring
  exact ⟨hE0, hE12, hE3, hUcap, hUs1,
    ⟨hx2.h_nonneg.1, hx2.h_nonneg.2.1, hx2.h_nonneg.2.2.1, hx2.h_nonneg.2.2.2,
      hx2.mu_nonneg.1, hs2C_nn, hs2N_nn, hs3_nn, hx2.q_nonneg.1, hq2_nn, hq3_nn,
      hx2.q_nonneg.2.2.1, hx2.q_nonneg.2.2.2⟩, hobj⟩

private lemma ceP2_universal_lb {x1 x2 : FluidState}
    (hx1 : IsFeasible ceP1 (1 / 2) x1)
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 x1) (3 / 4) x2) :
    let P2' := carryoverParams ceP1 ceP2 5 x1
    objective ceP1 x1 * 6 + (219 / 50) * P2'.lam1 + (219 / 50) * P2'.lam2 +
      (16 / 25) * P2'.lam3 - (219 / 50) * (3 / 4) ≤
      twoPeriodUnnormObj ceP1 ceP2 6 5 x1 x2 := by
  intro P2'
  have hc := ceP2_base_constraints hx1 hx2
  dsimp only at hc
  rcases hc with ⟨hE0, hE12, hE3, hUcap, hUs1,
    ⟨hh1, hh2C, hh2N, hh3, _, _, _, hs3, hqE1, hq2, hq3, hqC, hqN⟩, hobj⟩
  set s1 := x2.muE1
  set s2C := served2C P2' x2
  set s2N := served2N P2' x2
  set s3 := served3 P2' x2
  set q2 := if x2.aE3 = 1 then x2.qE23 else 0
  set q3 := if x2.aE3 < 1 then x2.qE23 else 0
  have hident :
      (131 / 25) * ((101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
          (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
        (219 / 50) * (-(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
          (1 / 100) * x2.h3 + s2C + s2N) +
        (16 / 25) * (-(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3) -
        (219 / 50) * (s1 + s2C + s2N + s3) -
        (43 / 50) * (s1 - (1 / 20) * x2.h1 - (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
        ((21 / 2500) * x2.h1 + (3 / 2500) * x2.h2C + (3 / 2500) * x2.h2N +
          (17 / 5000) * x2.h3 + (187 / 50) * s3 + (4 / 5) * x2.qE1 + (1 / 2) * q2 +
          (1 / 10) * q3 + (2719 / 5000) * x2.qC + (2719 / 5000) * x2.qN) =
        (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
        (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN := by
    ring
  have hrc : 0 ≤ (21 / 2500) * x2.h1 + (3 / 2500) * x2.h2C + (3 / 2500) * x2.h2N +
      (17 / 5000) * x2.h3 + (187 / 50) * s3 + (4 / 5) * x2.qE1 + (1 / 2) * q2 +
      (1 / 10) * q3 + (2719 / 5000) * x2.qC + (2719 / 5000) * x2.qN := by
    linarith only [hh1, hh2C, hh2N, hh3, hs3, hqE1, hq2, hq3, hqC, hqN]
  rw [hE0, hE12, hE3, ← hobj] at hident
  rw [twoPeriodUnnormObj_eq]
  linarith only [hident, hrc, hUcap, hUs1]

private lemma ceP1B16b_twoPeriodUnnormObj_gt {x2 : FluidState}
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 ceP1B16bState) (3 / 4) x2) :
    256 / 25 < twoPeriodUnnormObj ceP1 ceP2 6 5 ceP1B16bState x2 := by
  have hlb := ceP2_universal_lb ceP1B16bState_isFeasibleIn.1 hx2
  have hc := ceP1_c16_carryover_vals ceP1B16bVec ceP1B16bState rfl (by norm_num [ceP1B16bVec])
    (by norm_num [ceP1B16bVec]) (by norm_num [ceP1B16bVec]) (by norm_num [ceP1B16bVec])
  dsimp only at hlb hc
  have hval : 256 / 25 < objective ceP1 ceP1B16bState * 6 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1B16bState).lam1 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1B16bState).lam2 +
      (16 / 25) * (carryoverParams ceP1 ceP2 5 ceP1B16bState).lam3 - (219 / 50) * (3 / 4) := by
    rw [hc.1, hc.2.1, hc.2.2.2.2, objective_def]
    simp only [ceP1B16bState, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3,
      ceP1B16bVec, ceP1]
    norm_num
  linarith only [hlb, hval]

private lemma ceP1B16c_twoPeriodUnnormObj_gt {x2 : FluidState}
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 ceP1B16cState) (3 / 4) x2) :
    256 / 25 < twoPeriodUnnormObj ceP1 ceP2 6 5 ceP1B16cState x2 := by
  have hlb := ceP2_universal_lb ceP1B16cState_isFeasibleIn.1 hx2
  have hc := ceP1_c16_carryover_vals ceP1B16cVec ceP1B16cState rfl (by norm_num [ceP1B16cVec])
    (by norm_num [ceP1B16cVec]) (by norm_num [ceP1B16cVec]) (by norm_num [ceP1B16cVec])
  dsimp only at hlb hc
  have hval : 256 / 25 < objective ceP1 ceP1B16cState * 6 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1B16cState).lam1 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1B16cState).lam2 +
      (16 / 25) * (carryoverParams ceP1 ceP2 5 ceP1B16cState).lam3 - (219 / 50) * (3 / 4) := by
    rw [hc.1, hc.2.1, hc.2.2.2.2, objective_def]
    simp only [ceP1B16cState, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3,
      ceP1B16cVec, ceP1]
    norm_num
  linarith only [hlb, hval]

private lemma ceP1Zero_twoPeriodUnnormObj_gt {x2 : FluidState}
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 ceP1ZeroState) (3 / 4) x2) :
    256 / 25 < twoPeriodUnnormObj ceP1 ceP2 6 5 ceP1ZeroState x2 := by
  have hlb := ceP2_universal_lb ceP1ZeroState_isFeasible.1 hx2
  have hc := ceP1_c16_carryover_vals ceP1ZeroVec ceP1ZeroState rfl (by norm_num [ceP1ZeroVec])
    (by norm_num [ceP1ZeroVec]) (by norm_num [ceP1ZeroVec]) (by norm_num [ceP1ZeroVec])
  dsimp only at hlb hc
  have hval : 256 / 25 < objective ceP1 ceP1ZeroState * 6 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1ZeroState).lam1 +
      (219 / 50) * (carryoverParams ceP1 ceP2 5 ceP1ZeroState).lam2 +
      (16 / 25) * (carryoverParams ceP1 ceP2 5 ceP1ZeroState).lam3 - (219 / 50) * (3 / 4) := by
    rw [hc.1, hc.2.1, hc.2.2.2.2, objective_def]
    simp only [ceP1ZeroState, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3,
      ceP1ZeroVec, ceP1]
    norm_num
  linarith only [hlb, hval]

private lemma ceP1B16a_twoPeriodUnnormObj_gt {x2 : FluidState}
    (hx2 : IsFeasible (carryoverParams ceP1 ceP2 5 ceP1B16aState) (3 / 4) x2) :
    256 / 25 < twoPeriodUnnormObj ceP1 ceP2 6 5 ceP1B16aState x2 := by
  set P2' := carryoverParams ceP1 ceP2 5 ceP1B16aState
  have hv := ceP1_c16_carryover_vals ceP1B16aVec ceP1B16aState rfl (by norm_num [ceP1B16aVec])
    (by norm_num [ceP1B16aVec]) (by norm_num [ceP1B16aVec]) (by norm_num [ceP1B16aVec])
  dsimp only at hv
  have hl1 : P2'.lam1 = 1415017 / 6647400 := by rw [hv.1]; norm_num [ceP1B16aVec]
  have hl2 : P2'.lam2 = 463537 / 332370 := by rw [hv.2.1]; norm_num [ceP1B16aVec]
  have hl2C : P2'.lam2 * P2'.pc = 5098907 / 6647400 := by rw [hv.2.2.1]; norm_num [ceP1B16aVec]
  have hl2N : P2'.lam2 * (1 - P2'.pc) = 463537 / 738600 := by
    rw [hv.2.2.2.1]; norm_num [ceP1B16aVec]
  have hl3 : P2'.lam3 = 49009 / 332370 := by rw [hv.2.2.2.2]; norm_num [ceP1B16aVec]
  have hobj1 : objective ceP1 ceP1B16aState * 6 = 351122 / 55395 := by
    rw [objective_def]
    simp only [ceP1B16aState, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3,
      ceP1B16aVec, ceP1]
    norm_num
  have hfl := ceP2_carryover_fields ceP1B16aState
  dsimp only at hfl
  have hc := ceP2_base_constraints ceP1B16aState_isFeasibleIn.1 hx2
  dsimp only at hc
  rcases hc with ⟨hE0, hE12, hE3, hUcap, hUs1,
    ⟨hh1, hh2C, hh2N, hh3, hs1, hs2C, hs2N, hs3, hqE1, hq2, hq3, hqC, hqN⟩, hobj2⟩
  set s1 := x2.muE1
  set s2C := served2C P2' x2
  set s2N := served2N P2' x2
  set s3 := served3 P2' x2
  set q2 := if x2.aE3 = 1 then x2.qE23 else 0
  set q3 := if x2.aE3 < 1 then x2.qE23 else 0
  rw [twoPeriodUnnormObj_eq, hobj1, add_assoc]
  rw [hl1] at hE0 hUs1; rw [hl2] at hE12; rw [hl3] at hE3
  rcases eq_or_lt_of_le hx2.aE3_mem.2 with ha3 | ha3
  · -- Branch 1: `aE3 = 1`
    have hs3_eq : s3 - (1 / 20) * x2.h3 = 49009 / 332370 := by
      have : s3 = 49009 / 332370 + (1 / 20) * x2.h3 := by
        rw [show s3 = served3 P2' x2 from rfl, served3_def, ha3, mul_one, hl3,
          hfl.2.2.2.2.2.2.2.2.2.2.2.1]
      linarith only [this]
    have hident :
        (26 / 5) * ((101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
            (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
          (43 / 10) * (-(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
            (1 / 100) * x2.h3 + s2C + s2N) +
          (9 / 10) * (-(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3) -
          (43 / 10) * (s1 + s2C + s2N + s3) -
          (9 / 10) * (s1 - (1 / 20) * x2.h1 - (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
          (17 / 5) * (s3 - (1 / 20) * x2.h3) +
          ((23 / 500) * x2.h1 + (1 / 40) * x2.h2C + (1 / 40) * x2.h2N + (7 / 500) * x2.h3 +
            (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (543 / 1000) * x2.qC +
            (543 / 1000) * x2.qN) =
          (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
          (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN := by
      ring
    have hrc : 0 ≤ (23 / 500) * x2.h1 + (1 / 40) * x2.h2C + (1 / 40) * x2.h2N +
        (7 / 500) * x2.h3 + (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 +
        (543 / 1000) * x2.qC + (543 / 1000) * x2.qN := by
      linarith only [hh1, hh2C, hh2N, hh3, hqE1, hq2, hq3, hqC, hqN]
    rw [hE0, hE12, hE3, hs3_eq, ← hobj2] at hident
    linarith only [hident, hrc, hUcap, hUs1]
  · -- `aE3 < 1`: implies `aE2 = 0`, `served2C = muC`, `served2N = muN`, `aC < 1`,
    -- `qC = (1/5) * served2C`, and `q3 = (1/6) * served3`.
    have ha2 : x2.aE2 = 0 := hx2.lped_prio_aE ha3
    have hmuC : x2.muC = s2C := by
      have hC := hx2.flowC; rw [flowCEq_def, ha2] at hC
      rw [show s2C = served2C P2' x2 from rfl, served2C_def, ha2]; linarith only [hC]
    have hmuN : x2.muN = s2N := by
      have hN := hx2.flowN; rw [flowNEq_def, ha2] at hN
      rw [show s2N = served2N P2' x2 from rfl, served2N_def, ha2]; linarith only [hN]
    have hmu23 : x2.muE23 = s3 := by
      have hLP := hx2.flowLP; rw [flowLPEq_def, ha2] at hLP
      rw [show s3 = served3 P2' x2 from rfl, served3_def]; linarith only [hLP]
    have haC : x2.aC < 1 := lt_of_le_of_ne hx2.aC_mem.2 fun h1 ↦ by
      have hs2C_eq : s2C = 5098907 / 6647400 + (1 / 20) * x2.h2C := by
        rw [show s2C = served2C P2' x2 from rfl, served2C_def, ha2, h1, hl2C,
          hfl.2.2.2.2.2.2.2.2.2.2.1]; ring
      linarith only [hs2C_eq, hUcap, hs1, hs2N, hs3, hh2C]
    have hqC_eq : x2.qC - (1 / 5) * s2C = 0 := by
      have : x2.qC = (1 / 5) * s2C := by
        rw [hx2.qC_cong haC, hmuC, hfl.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
      linarith only [this]
    have hq3_eq : q3 - (1 / 6) * s3 = 0 := by
      have : q3 = (1 / 6) * s3 := by
        dsimp only [q3]
        simp only [ha3, ↓reduceIte]
        rcases eq_or_lt_of_le hx2.aE1_mem.2 with ha1 | ha1
        · rw [hx2.qE23_s3_cong ha1 ha3, hmu23, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring
        · have ha3z : x2.aE3 = 0 := hx2.hped_prio_aE ha1
          rw [hx2.qE23_hped_cong ha1, show s3 = served3 P2' x2 from rfl, served3_def, ha3z]; ring
      linarith only [this]
    rcases eq_or_lt_of_le hx2.aN_mem.2 with haN | haN
    · -- Branch 2: `aE3 < 1 ∧ aN = 1`
      have hs2N_eq : s2N - (1 / 20) * x2.h2N = 463537 / 738600 := by
        have : s2N = 463537 / 738600 + (1 / 20) * x2.h2N := by
          rw [show s2N = served2N P2' x2 from rfl, served2N_def, ha2, haN, hl2N,
            hfl.2.2.2.2.2.2.2.2.2.2.1]; ring
        linarith only [this]
      have hident :
          (529 / 100) * ((101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
              (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
            (219 / 50) * (-(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
              (1 / 100) * x2.h3 + s2C + s2N) +
            (16 / 25) * (-(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3) -
            (529 / 100) * (s1 + s2C + s2N + s3) +
            (11 / 20) * (x2.qC - (1 / 5) * s2C) +
            (91 / 100) * (s2N - (1 / 20) * x2.h2N) +
            ((9 / 10000) * x2.h1 + (17 / 10000) * x2.h2C + (59 / 1250) * x2.h2N +
              (17 / 5000) * x2.h3 + (51 / 50) * s2C + (93 / 20) * s3 + (4 / 5) * x2.qE1 +
              (1 / 2) * q2 + (1 / 10) * q3 + (29 / 10000) * x2.qC + (5529 / 10000) * x2.qN) =
            (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
            (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN :=
        by ring
      have hrc : 0 ≤ (9 / 10000) * x2.h1 + (17 / 10000) * x2.h2C + (59 / 1250) * x2.h2N +
          (17 / 5000) * x2.h3 + (51 / 50) * s2C + (93 / 20) * s3 + (4 / 5) * x2.qE1 +
          (1 / 2) * q2 + (1 / 10) * q3 + (29 / 10000) * x2.qC + (5529 / 10000) * x2.qN := by
        linarith only [hh1, hh2C, hh2N, hh3, hs2C, hs3, hqE1, hq2, hq3, hqC, hqN]
      rw [hE0, hE12, hE3, hqC_eq, hs2N_eq, ← hobj2] at hident
      linarith only [hident, hrc, hUcap]
    · -- Branch 3: `aE3 < 1 ∧ aN < 1`
      have hqN_eq : x2.qN - (1 / 5) * s2N = 0 := by
        have : x2.qN = (1 / 5) * s2N := by
          rw [hx2.qN_cong haN, hmuN, hfl.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
        linarith only [this]
      have hident :
          (5243 / 1000) * ((101 / 100) * x2.h1 - (1 / 100) * x2.h2C - (1 / 100) * x2.h2N + s1 -
              (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
            (548 / 125) * (-(1 / 100) * x2.h1 + (27 / 100) * x2.h2C + (27 / 100) * x2.h2N -
              (1 / 100) * x2.h3 + s2C + s2N) +
            (129 / 200) * (-(1 / 100) * x2.h2C - (1 / 100) * x2.h2N + (61 / 100) * x2.h3 + s3) -
            (1069 / 250) * (s1 + s2C + s2N + s3) -
            (967 / 1000) * (s1 - (1 / 20) * x2.h1 - (1 / 100) * x2.qC - (1 / 100) * x2.qN) +
            (271 / 500) * (x2.qC - (1 / 5) * s2C) +
            (1 / 10) * (q3 - (1 / 6) * s3) +
            (271 / 500) * (x2.qN - (1 / 5) * s2N) +
            ((3 / 50000) * x2.h1 + (1 / 5000) * x2.h2C + (1 / 5000) * x2.h2N +
              (39 / 100000) * x2.h3 + (1 / 2500) * s2C + (1 / 2500) * s2N +
              (10943 / 3000) * s3 + (4 / 5) * x2.qE1 + (1 / 2) * q2 +
              (19 / 25000) * x2.qC + (19 / 25000) * x2.qN) =
            (53 / 10) * x2.h1 + (9 / 8) * x2.h2C + (9 / 8) * x2.h2N + (7 / 20) * x2.h3 +
            (4 / 5) * x2.qE1 + (1 / 2) * q2 + (1 / 10) * q3 + (1 / 2) * x2.qC + (1 / 2) * x2.qN :=
        by ring
      have hrc : 0 ≤ (3 / 50000) * x2.h1 + (1 / 5000) * x2.h2C + (1 / 5000) * x2.h2N +
          (39 / 100000) * x2.h3 + (1 / 2500) * s2C + (1 / 2500) * s2N +
          (10943 / 3000) * s3 + (4 / 5) * x2.qE1 + (1 / 2) * q2 +
          (19 / 25000) * x2.qC + (19 / 25000) * x2.qN := by
        linarith only [hh1, hh2C, hh2N, hh3, hs2C, hs2N, hs3, hqE1, hq2, hqC, hqN]
      rw [hE0, hE12, hE3, hqC_eq, hq3_eq, hqN_eq, ← hobj2] at hident
      linarith only [hident, hrc, hUcap, hUs1]

private lemma ceP2_carryover_lam_gt {x1 : FluidState} (hx1 : IsFeasible ceP1 (1 / 2) x1) :
    3 / 4 < (carryoverParams ceP1 ceP2 5 x1).lam := by
  have hc16 := (ceP1_feasible_in_c16 hx1).2
  rw [Combination.inComb_def] at hc16
  have ha3 : x1.aE3 = 0 := hc16.1.2.2
  have hb1 : bufferS1 x1 = x1.h1 + x1.qE1 := bufferS1_def x1
  have hb2C : bufferS2C ceP1 x1 = x1.h2C + x1.qC :=
    bufferS2C_eq_of_aE3_ne_one (by rw [ha3]; norm_num)
  have hb2N : bufferS2N ceP1 x1 = x1.h2N + x1.qN :=
    bufferS2N_eq_of_aE3_ne_one (by rw [ha3]; norm_num)
  have hb3 : bufferS3 x1 = x1.h3 + x1.qE23 :=
    bufferS3_eq_of_aE3_lt_one (by rw [ha3]; norm_num)
  have hcons := weighted_repo_conservation hx1
  rw [HospitalParams.lam_def] at hcons
  dsimp [ceP1] at hcons
  have hlam : (carryoverParams ceP1 ceP2 5 x1).lam =
      7 / 10 + (bufferS1 x1 + bufferS2C ceP1 x1 + bufferS2N ceP1 x1 + bufferS3 x1) / 5 := by
    simp only [HospitalParams.lam_def, carryoverParams_def, effectiveParams_lam1,
      effectiveParams_lam2, effectiveParams_lam3, ceP2]
    ring
  rw [hlam, hb1, hb2C, hb2N, hb3]
  have hh := hx1.h_nonneg
  have hq := hx1.q_nonneg
  linarith [hx1.cap_le]

private lemma ceP1_candidate_strictly_worse {x1 x2 : FluidState}
    (hfeas : TwoPeriodFeasible ceP1 ceP2 (1 / 2) (3 / 4) 5 x1 x2)
    (h1 : x1 ∈ extPts6to8 ceP1 (1 / 2) ++ extPts9to16 ceP1 (1 / 2) ∨
      (∃ c : Combination, c.IsLinComb ∧
        stateToVec x1 ∈ Set.extremePoints ℝ (combClosedPolytope ceP1 (1 / 2) c)) ∨
      x1.totalCap = 0) :
    twoPeriodObj ceP1 ceP2 6 5 ceP1IntState ceP2IntState <
      twoPeriodObj ceP1 ceP2 6 5 x1 x2 := by
  rw [twoPeriodFeasible_iff] at hfeas
  have hunnorm : 256 / 25 < twoPeriodUnnormObj ceP1 ceP2 6 5 x1 x2 := by
    rcases h1 with hmem | ⟨c, hc, hext⟩ | hzero
    · rcases ceP1_extPts_feasible_eq hfeas.1 hmem with rfl | rfl | rfl
      · exact ceP1B16a_twoPeriodUnnormObj_gt hfeas.2
      · exact ceP1B16b_twoPeriodUnnormObj_gt hfeas.2
      · exact ceP1B16c_twoPeriodUnnormObj_gt hfeas.2
    · obtain ⟨hc16, hvec⟩ := ceP1_extremePoints_eq hc hext
      subst hc16
      have hx1_eq : x1 = vecToState ceP1 .c16 (stateToVec x1) :=
        (vecToState_stateToVec ceP1_wellPosed (by simp) (ceP1_feasible_in_c16 hfeas.1)).symm
      rcases hvec with h | h | h
      · have : x1 = ceP1B16aState := by rw [hx1_eq, h, ceP1B16aState]
        subst this; exact ceP1B16a_twoPeriodUnnormObj_gt hfeas.2
      · have : x1 = ceP1B16bState := by rw [hx1_eq, h, ceP1B16bState]
        subst this; exact ceP1B16b_twoPeriodUnnormObj_gt hfeas.2
      · have : x1 = ceP1B16cState := by rw [hx1_eq, h, ceP1B16cState]
        subst this; exact ceP1B16c_twoPeriodUnnormObj_gt hfeas.2
    · have : x1 = ceP1ZeroState :=
        eq_of_totalCap_eq_zero ceP1_wellPosed hfeas.1 ceP1ZeroState_isFeasible.1 hzero
          ceP1ZeroState_isFeasible.2
      subst this; exact ceP1Zero_twoPeriodUnnormObj_gt hfeas.2
  have hT : (0 : ℝ) < 6 + 5 := by norm_num
  rw [twoPeriodObj_eq_of_pos hT, twoPeriodObj_eq_of_pos hT]
  exact div_lt_div_of_pos_right (ceInt_unnormObj_lt.trans hunnorm) hT

/-- **Refutation of `lem: thefinallemma` and `prop: 2periods`**
(`arxivsubmission.tex:1365-1428`):
There exist well-posed two-period parameters with `0 < Gam1 < P1.lam`, `0 < Gam2`,
`Gam2 < (carryoverParams P1 P2 t2 x1).lam` for all feasible `x1`, and `0 < t1, t2`, together with
a strictly interior Period-1 feasible pair `(x1_int, x2_int)` whose two-period objective is
strictly smaller than that of every feasible `(x1, x2)` with `x1` in `extPts6to8 ++ extPts9to16`,
at any extreme point of any linear combination polytope `combClosedPolytope P1 Gam1 c`, or at zero
capacity; hence none of those extreme-point Period-1 states can participate in a
`TwoPeriodOptimal` solution. -/
theorem disproof_lem_thefinallemma_and_prop_2periods :
    ∃ (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ) (x1_int x2_int : FluidState),
      P1.WellPosed ∧ P2.WellPosed ∧
      0 < Gam1 ∧ Gam1 < P1.lam ∧ 0 < Gam2 ∧
      (∀ x1, IsFeasible P1 Gam1 x1 → Gam2 < (carryoverParams P1 P2 t2 x1).lam) ∧
      0 < t1 ∧ 0 < t2 ∧
      TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1_int x2_int ∧
      (∀ c : Combination, c.IsLinComb →
        stateToVec x1_int ∉ Set.extremePoints ℝ (combClosedPolytope P1 Gam1 c)) ∧
      x1_int ∉ extPts6to8 P1 Gam1 ++ extPts9to16 P1 Gam1 ∧
      ∀ x1 x2 : FluidState, TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 →
        (x1 ∈ extPts6to8 P1 Gam1 ++ extPts9to16 P1 Gam1 ∨
          (∃ c : Combination, c.IsLinComb ∧
            stateToVec x1 ∈ Set.extremePoints ℝ (combClosedPolytope P1 Gam1 c)) ∨
          x1.totalCap = 0) →
        twoPeriodObj P1 P2 t1 t2 x1_int x2_int < twoPeriodObj P1 P2 t1 t2 x1 x2 ∧
          ¬ TwoPeriodOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 := by
  refine ⟨ceP1, ceP2, 1 / 2, 3 / 4, 6, 5, ceP1IntState, ceP2IntState, ceP1_wellPosed,
    ceP2_wellPosed, by norm_num, by rw [HospitalParams.lam_def]; norm_num [ceP1], by norm_num,
    fun _ hx1 ↦ ceP2_carryover_lam_gt hx1, by norm_num, by norm_num,
    ceInt_twoPeriodFeasible, ceP1IntState_not_extreme.1, ceP1IntState_not_extreme.2, ?_⟩
  intro x1 x2 hfeas hcond
  have hlt := ceP1_candidate_strictly_worse hfeas hcond
  refine ⟨hlt, fun hopt ↦ ?_⟩
  rw [twoPeriodOptimal_iff] at hopt
  exact not_le_of_gt hlt (hopt.2 ceP1IntState ceP2IntState ceInt_twoPeriodFeasible)

/-- **Refutation of `thm: nperiods`** (`arxivsubmission.tex:1360-1362`, proof `1431-1436`):
Instantiating `n = 2` in `MultiPeriodOptimal`, there exists a well-posed `2`-period specification
with `0 < cap`, `0 < len`, and `(spec k).cap < (periodEffParams spec x k).lam` for every feasible
trajectory `x`, together with a feasible trajectory `x_int` with non-extreme Period-1 state, that
strictly beats every feasible trajectory whose Period-1 state is an extreme point or zero-capacity
state; hence no such trajectory is `MultiPeriodOptimal`. -/
theorem disproof_thm_nperiods :
    ∃ (n : ℕ) (hn : 0 < n) (spec : Fin n → PeriodSpec) (x_int : Fin n → FluidState),
      (∀ k : Fin n, (spec k).params.WellPosed ∧ 0 < (spec k).cap ∧ 0 < (spec k).len) ∧
      (∀ x : Fin n → FluidState, MultiPeriodFeasible spec x →
        ∀ k : Fin n, (spec k).cap < (periodEffParams spec x k).lam) ∧
      MultiPeriodFeasible spec x_int ∧
      (∀ c : Combination, c.IsLinComb →
        stateToVec (x_int ⟨0, hn⟩) ∉
          Set.extremePoints ℝ (combClosedPolytope (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap c)) ∧
      x_int ⟨0, hn⟩ ∉ extPts6to8 (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap ++
        extPts9to16 (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap ∧
      ∀ x : Fin n → FluidState, MultiPeriodFeasible spec x →
        (x ⟨0, hn⟩ ∈ extPts6to8 (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap ++
            extPts9to16 (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap ∨
          (∃ c : Combination, c.IsLinComb ∧
            stateToVec (x ⟨0, hn⟩) ∈
              Set.extremePoints ℝ
                (combClosedPolytope (spec ⟨0, hn⟩).params (spec ⟨0, hn⟩).cap c)) ∨
          (x ⟨0, hn⟩).totalCap = 0) →
        multiPeriodObj spec x_int < multiPeriodObj spec x ∧ ¬ MultiPeriodOptimal spec x := by
  let spec : Fin 2 → PeriodSpec := ![PeriodSpec.mk ceP1 (1 / 2) 6, PeriodSpec.mk ceP2 (3 / 4) 5]
  let x_int : Fin 2 → FluidState := ![ceP1IntState, ceP2IntState]
  have h1_eq : (1 : Fin 2) = Fin.succ (0 : Fin 1) := rfl
  have h0_eq : Fin.castSucc (0 : Fin 1) = (0 : Fin 2) := rfl
  have hfeas_int : MultiPeriodFeasible spec x_int := by
    rw [multiPeriodFeasible_iff]
    intro k; fin_cases k
    · change IsFeasible (periodEffParams spec x_int 0) (spec 0).cap (x_int 0)
      rw [periodEffParams_zero]
      exact ceP1IntState_isFeasibleIn.1
    · change IsFeasible (periodEffParams spec x_int 1) (spec 1).cap (x_int 1)
      rw [h1_eq, periodEffParams_succ, h0_eq, periodEffParams_zero]
      exact ceP2IntState_isFeasible
  refine ⟨2, by decide, spec, x_int, ?_, ?_, hfeas_int, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact ⟨ceP1_wellPosed, by norm_num [spec], by norm_num [spec]⟩
    · exact ⟨ceP2_wellPosed, by norm_num [spec], by norm_num [spec]⟩
  · intro x hx k
    rw [multiPeriodFeasible_iff] at hx
    have hx0 : IsFeasible ceP1 (1 / 2) (x 0) := by
      have h := hx 0; rw [periodEffParams_zero] at h; exact h
    fin_cases k
    · change (spec 0).cap < (periodEffParams spec x 0).lam
      rw [periodEffParams_zero, HospitalParams.lam_def]; norm_num [spec, ceP1]
    · change (spec 1).cap < (periodEffParams spec x 1).lam
      rw [h1_eq, periodEffParams_succ, h0_eq, periodEffParams_zero]
      exact ceP2_carryover_lam_gt hx0
  · exact ceP1IntState_not_extreme.1
  · exact ceP1IntState_not_extreme.2
  · intro x hx hcond
    rw [multiPeriodFeasible_iff] at hx
    have hx_vec : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
    have h2feas : TwoPeriodFeasible ceP1 ceP2 (1 / 2) (3 / 4) 5 (x 0) (x 1) := by
      rw [twoPeriodFeasible_iff]
      refine ⟨?_, ?_⟩
      · have h0 := hx 0; rw [periodEffParams_zero] at h0; exact h0
      · have h1 := hx 1; rw [h1_eq, periodEffParams_succ, h0_eq, periodEffParams_zero] at h1
        exact h1
    have hlt := ceP1_candidate_strictly_worse h2feas hcond
    rw [twoPeriodObj_eq_multiPeriodObj ceP1 ceP2 (1 / 2) (3 / 4) 6 5,
      twoPeriodObj_eq_multiPeriodObj ceP1 ceP2 (1 / 2) (3 / 4) 6 5, ← hx_vec] at hlt
    refine ⟨hlt, fun hopt ↦ ?_⟩
    rw [multiPeriodOptimal_iff] at hopt
    exact not_le_of_gt hlt (hopt.2 x_int hfeas_int)

/-- Joint non-vacuity witness confirming all standing well-posedness and feasibility hypotheses
for both counterexample parameter instances (`ce2Params1`/`ce2Params2` and `ceP1`/`ceP2`). -/
theorem nonvacuity_disproof_witness :
    ce2Params1.WellPosed ∧ ce2Params2.WellPosed ∧ ceP1.WellPosed ∧ ceP2.WellPosed ∧
      TwoPeriodFeasible ce2Params1 ce2Params2 0 (1 / 2) 1 ce2P1ZeroState ce2P2ZeroState ∧
      TwoPeriodFeasible ceP1 ceP2 (1 / 2) (3 / 4) 5 ceP1IntState ceP2IntState ∧
      IsFeasible ceP1 (1 / 2) ceP1B16aState ∧ IsFeasible ceP1 (1 / 2) ceP1B16bState ∧
      IsFeasible ceP1 (1 / 2) ceP1B16cState ∧ IsFeasible ceP1 (1 / 2) ceP1ZeroState :=
  ⟨ce2Params1_wellPosed, ce2Params2_wellPosed, ceP1_wellPosed, ceP2_wellPosed,
    (twoPeriodFeasible_iff ..).mpr ⟨ce2P1ZeroState_isFeasible.1, ce2P2ZeroState_isFeasible⟩,
    ceInt_twoPeriodFeasible, ceP1B16aState_isFeasibleIn.1, ceP1B16bState_isFeasibleIn.1,
    ceP1B16cState_isFeasibleIn.1, ceP1ZeroState_isFeasible.1⟩

end

end Papers.arxiv_2207_05016
