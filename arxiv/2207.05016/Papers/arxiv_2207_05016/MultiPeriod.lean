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

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Segment
public import Papers.arxiv_2207_05016.ExtremeSet
public import Papers.arxiv_2207_05016.MultiPeriodDefs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Period Optimality, Linearity Regimes, and Switching Points (`arXiv:2207.05016`)

Formalizes Section 5.2 of Deshpande, Marla, Scheller-Wolf, and Singh (`arXiv:2207.05016v1`):
`lem: extptperiod2` (no-terminal & restricted terminal), `lem: linearperiod1` (symmetric,
`d12 = d32 = 0`, fixed `pc_eff`, and asymmetric counterexample), and `lem: candidateoptsolnspd1`.
-/

namespace Papers.arxiv_2207_05016

public section

open Matrix Set

private lemma decisionVec_eq_stateToVec (x : FluidState) : decisionVec x = stateToVec x := by
  ext i; fin_cases i <;> simp

/-! ## Section 1: `lem: extptperiod2` (No-Terminal & Restricted Terminal Forms) -/

/-- Unnormalized two-period objective without end-of-horizon `terminalPenalty`. -/
noncomputable def twoPeriodNoTerminalUnnormObj (P1 P2 : HospitalParams) (t1 t2 : ℝ)
    (x1 x2 : FluidState) : ℝ :=
  objective P1 x1 * t1 + objective (carryoverParams P1 P2 t2 x1) x2 * t2

lemma twoPeriodNoTerminalUnnormObj_def (P1 P2 : HospitalParams) (t1 t2 : ℝ)
    (x1 x2 : FluidState) : twoPeriodNoTerminalUnnormObj P1 P2 t1 t2 x1 x2 =
    objective P1 x1 * t1 + objective (carryoverParams P1 P2 t2 x1) x2 * t2 := by rfl

lemma twoPeriodNoTerminalUnnormObj_eq (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    twoPeriodNoTerminalUnnormObj P1 P2 t1 t2 x1 x2 =
      objective P1 x1 * t1 + objective P2 x2 * t2 := by
  rw [twoPeriodNoTerminalUnnormObj_def, carryoverParams_def, objective_effectiveParams]

/-- Time-averaged two-period objective without `terminalPenalty`. -/
noncomputable def twoPeriodNoTerminalObj (P1 P2 : HospitalParams) (t1 t2 : ℝ)
    (x1 x2 : FluidState) : ℝ :=
  if t1 + t2 = 0 then 0 else twoPeriodNoTerminalUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2)

lemma twoPeriodNoTerminalObj_def (P1 P2 : HospitalParams) (t1 t2 : ℝ) (x1 x2 : FluidState) :
    twoPeriodNoTerminalObj P1 P2 t1 t2 x1 x2 = if t1 + t2 = 0 then 0
      else twoPeriodNoTerminalUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2) := by rfl

lemma twoPeriodNoTerminalObj_eq_of_pos {P1 P2 : HospitalParams} {t1 t2 : ℝ} (hT : 0 < t1 + t2)
    (x1 x2 : FluidState) : twoPeriodNoTerminalObj P1 P2 t1 t2 x1 x2 =
    twoPeriodNoTerminalUnnormObj P1 P2 t1 t2 x1 x2 / (t1 + t2) := by
  simp [twoPeriodNoTerminalObj_def, hT.ne']

/-- Global optimality under the two-period objective without `terminalPenalty`. -/
def TwoPeriodNoTerminalOptimal (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ)
    (x1 x2 : FluidState) : Prop :=
  TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ∧ ∀ y1 y2 : FluidState,
    TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 y1 y2 →
      twoPeriodNoTerminalObj P1 P2 t1 t2 x1 x2 ≤ twoPeriodNoTerminalObj P1 P2 t1 t2 y1 y2

lemma twoPeriodNoTerminalOptimal_iff (P1 P2 : HospitalParams) (Gam1 Gam2 t1 t2 : ℝ)
    (x1 x2 : FluidState) : TwoPeriodNoTerminalOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 ↔
    TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 x1 x2 ∧ ∀ y1 y2 : FluidState,
      TwoPeriodFeasible P1 P2 Gam1 Gam2 t2 y1 y2 → twoPeriodNoTerminalObj P1 P2 t1 t2 x1 x2 ≤
        twoPeriodNoTerminalObj P1 P2 t1 t2 y1 y2 := by rfl

/-- **Sharp Repaired `lem: extptperiod2` (without `terminalPenalty`)**: Period-2 optimality in the
no-terminal two-period problem is attained in `extremeSet (carryoverParams P1 P2 t2 x1) Gam2`. -/
theorem lem_extptperiod2_noTerminal {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) {Gam1 Gam2 t1 t2 : ℝ} (ht1 : 0 ≤ t1) (ht2 : 0 < t2)
    (hGam2 : 0 ≤ Gam2) :
    (∀ x1 : FluidState, IsFeasible P1 Gam1 x1 →
      let P2' := carryoverParams P1 P2 t2 x1
      ∃ sol2 ∈ extremeSet P2' Gam2, IsOptimal P2' Gam2 sol2 ∧
        ∀ y2 : FluidState, IsFeasible P2' Gam2 y2 →
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 sol2 ≤
            twoPeriodNoTerminalObj P1 P2 t1 t2 x1 y2) ∧
    (∀ x1 x2 : FluidState, TwoPeriodNoTerminalOptimal P1 P2 Gam1 Gam2 t1 t2 x1 x2 →
      ∃ sol2 ∈ extremeSet (carryoverParams P1 P2 t2 x1) Gam2,
        TwoPeriodNoTerminalOptimal P1 P2 Gam1 Gam2 t1 t2 x1 sol2) := by
  have hT : 0 < t1 + t2 := by linarith only [ht1, ht2]
  have h1 (x1 : FluidState) (hx1 : IsFeasible P1 Gam1 x1) :=
    exists_isOptimal_mem_extremeSet (carryoverParams_wellPosed hP1 hP2 hx1 ht2) hGam2
  have hle (x1 a b : FluidState) (hab : objective (carryoverParams P1 P2 t2 x1) a ≤
        objective (carryoverParams P1 P2 t2 x1) b) :
      twoPeriodNoTerminalObj P1 P2 t1 t2 x1 a ≤ twoPeriodNoTerminalObj P1 P2 t1 t2 x1 b := by
    simp only [twoPeriodNoTerminalObj_eq_of_pos hT, twoPeriodNoTerminalUnnormObj_def]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hab ht2.le)) hT.le
  refine ⟨fun x1 hx1 ↦ ?_, fun x1 x2 hopt ↦ ?_⟩
  · obtain ⟨sol2, hmem, hsol2⟩ := h1 x1 hx1
    exact ⟨sol2, hmem, hsol2, fun y2 hy2 ↦ hle x1 sol2 y2 (hsol2.2 y2 hy2)⟩
  · have hfe := (twoPeriodFeasible_iff _ _ _ _ _ _ _).mp hopt.1
    obtain ⟨sol2, hmem, hsol2⟩ := h1 x1 hfe.1
    exact ⟨sol2, hmem, (twoPeriodFeasible_iff _ _ _ _ _ _ _).mpr ⟨hfe.1, hsol2.1⟩,
      fun y1 y2 hy ↦ (hle x1 sol2 x2 (hsol2.2 x2 hfe.2)).trans (hopt.2 y1 y2 hy)⟩

/-- Linear functional computing `terminalPenalty P x` on Combinations `1`–`4` and `9`–`16`. -/
noncomputable def terminalPenaltyLinear (P : HospitalParams) (c : Combination) :
    (Fin 8 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := P.s1 * combBufferMap P c v 0 +
    P.s2 * (combBufferMap P c v 1 + combBufferMap P c v 2) + P.s3 * combBufferMap P c v 3
  map_add' u v := by simp only [map_add, Pi.add_apply]; ring
  map_smul' r v := by simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma terminalPenaltyLinear_apply (P : HospitalParams) (c : Combination) (v : Fin 8 → ℝ) :
    terminalPenaltyLinear P c v = P.s1 * combBufferMap P c v 0 +
      P.s2 * (combBufferMap P c v 1 + combBufferMap P c v 2) +
      P.s3 * combBufferMap P c v 3 := by rfl

lemma terminalPenalty_eq_linear {P : HospitalParams} {Gam : ℝ} {c : Combination}
    (hc : c.toNat ≤ 4 ∨ 9 ≤ c.toNat) {x : FluidState} (hx : Combination.IsFeasibleIn P Gam c x) :
    terminalPenalty P x = terminalPenaltyLinear P c (stateToVec x) := by
  have hbuf := buffers_eq_linear_of_comb_one_to_four_or_nine_to_sixteen hc hx
  have hb0 := congrFun hbuf 0; have hb1 := congrFun hbuf 1
  have hb2 := congrFun hbuf 2; have hb3 := congrFun hbuf 3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hb0 hb1 hb2 hb3
  have ⟨hf, hin⟩ := (Combination.isFeasibleIn_def P Gam c x).mp hx
  rw [Combination.inComb_def] at hin
  have hcase : x.aE3 < 1 ∨ x.qE23 = 0 := by
    cases c <;> simp only [Combination.toNat_c1, Combination.toNat_c2, Combination.toNat_c3,
      Combination.toNat_c4, Combination.toNat_c5, Combination.toNat_c6, Combination.toNat_c7,
      Combination.toNat_c8, Combination.toNat_c9, Combination.toNat_c10, Combination.toNat_c11,
      Combination.toNat_c12, Combination.toNat_c13, Combination.toNat_c14, Combination.toNat_c15,
      Combination.toNat_c16] at hc <;> first | exact False.elim (by omega) |
      exact Or.inl (by dsimp only at hin; linarith) |
      exact Or.inr (hf.qE23_full (by dsimp only at hin; linarith))
  have hif : (if x.aE3 = 1 then x.qE23 else 0) = 0 := by
    rcases hcase with h | h <;> [simp [h.ne]; simp [h]]
  have ⟨h2C, h2N⟩ := buffers_eq_of_aE3_lt_one_or_qE23_eq_zero P hcase
  rw [terminalPenalty_def, show x.h2C + x.h2N + (if x.aE3 = 1 then x.qE23 else 0) + x.qC + x.qN =
      combBufferMap P c (decisionVec x) 1 + combBufferMap P c (decisionVec x) 2 by
      rw [hif]; linarith only [hb1, hb2, h2C, h2N],
    hb0, hb3, decisionVec_eq_stateToVec x, terminalPenaltyLinear_apply]

/-- Linear functional for `objective * t + terminalPenalty` on Combinations `1`–`4`, `9`–`16`. -/
noncomputable def twoPeriodSecondObjLinear (P : HospitalParams) (t : ℝ) (c : Combination) :
    (Fin 8 → ℝ) →ₗ[ℝ] ℝ := t • objDual P + terminalPenaltyLinear P c

lemma twoPeriodSecondObjLinear_apply (P : HospitalParams) (t : ℝ) (c : Combination)
    (v : Fin 8 → ℝ) : twoPeriodSecondObjLinear P t c v =
    objDual P v * t + terminalPenaltyLinear P c v := by
  simp only [twoPeriodSecondObjLinear, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring

theorem twoPeriodSecondObj_eq_of_isFeasibleIn {P : HospitalParams} {Gam t : ℝ}
    {c : Combination} (hc : c.toNat ≤ 4 ∨ 9 ≤ c.toNat) {x : FluidState}
    (hx : Combination.IsFeasibleIn P Gam c x) :
    objective P x * t + terminalPenalty P x = twoPeriodSecondObjLinear P t c (stateToVec x) := by
  rw [twoPeriodSecondObjLinear_apply, objDual_stateToVec, terminalPenalty_eq_linear hc hx]

/-- Inside a linear combination `c.IsLinComb` with strict slacks at the minimizer, the Period-2
objective with `terminalPenalty` attains its minimum at a Table-3 basis state in `extPts9to16`. -/
theorem exists_min_period2WithTerminal_extPts9to16_of_comb {P2' : HospitalParams}
    (hP2' : P2'.WellPosed) {Gam2 t2 : ℝ} {c : Combination} (hc : c.IsLinComb)
    (hne : (combClosedPolytope P2' Gam2 c).Nonempty)
    (hsl_opt : ∀ v ∈ Set.extremePoints ℝ (combClosedPolytope P2' Gam2 c),
      (∀ y ∈ combClosedPolytope P2' Gam2 c,
        twoPeriodSecondObjLinear P2' t2 c v ≤ twoPeriodSecondObjLinear P2' t2 c y) →
      ∀ k : Fin 3, combSlackRhs P2' c k < combSlackLin P2' c k v) :
    ∃ b ∈ LinBasis.ofComb c,
      basisState P2' Gam2 b ∈ extPts9to16 P2' Gam2 ∧
      c.IsFeasibleIn P2' Gam2 (basisState P2' Gam2 b) ∧
      (basisState P2' Gam2 b).totalCap = Gam2 ∧
      ∀ y : FluidState, c.IsFeasibleIn P2' Gam2 y → y.totalCap = Gam2 →
        objective P2' (basisState P2' Gam2 b) * t2 + terminalPenalty P2' (basisState P2' Gam2 b) ≤
          objective P2' y * t2 + terminalPenalty P2' y := by
  obtain ⟨v, hv_ext, hv_min⟩ :=
    exists_min_extremePoint_of_affine hP2' hne (twoPeriodSecondObjLinear P2' t2 c).toAffineMap
  obtain ⟨b, hb, rfl, hmem, hfeas, hcap⟩ :=
    exists_min_basisState_of_strict hP2' hc hv_ext (hsl_opt v hv_ext hv_min)
  refine ⟨b, hb, hmem, hfeas, hcap, fun y hy hycap ↦ ?_⟩
  rw [twoPeriodSecondObj_eq_of_isFeasibleIn (Or.inr (Combination.isLinComb_def c |>.mp hc)) hfeas,
    twoPeriodSecondObj_eq_of_isFeasibleIn (Or.inr (Combination.isLinComb_def c |>.mp hc)) hy,
    stateToVec_basisState]
  exact hv_min _ (combPolytope_subset_closed _ _ _ (stateToVec_mem_combPolytope hP2' hc hy hycap))

/-! ## Section 2: Period-1 Linearity Regimes (`lem: linearperiod1`) -/

private lemma sym_ker3_zero {P : HospitalParams} (hP : P.WellPosed)
    {w4 w56 w7 d0 d1 e0 e30 e31 : ℝ} (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hc0 : e30 ≤ d0)
    (hc1 : e0 + e31 ≤ d1) (he0 : 0 ≤ e0) (he30 : 0 ≤ e30) (he31 : 0 ≤ e31)
    (hr0 : (P.sig1 + P.d12 + P.d10 + d0) * w4 = (P.d21 + e0) * w56)
    (hr12 : (P.sig2 + P.d23 + P.d21 + d1) * w56 = P.d12 * w4 + P.d32 * w7)
    (hr3 : (P.d32 + P.d34 + P.sig3) * w7 = e30 * w4 + (P.d23 + e31) * w56) :
    w4 = 0 ∧ w56 = 0 ∧ w7 = 0 := by
  have ha4 : 0 < P.sig1 + P.d10 := by linarith only [hP.sig1_pos, hP.d10_nonneg]
  have ha7 : 0 < P.d34 + P.sig3 := by linarith only [hP.d34_nonneg, hP.sig3_pos]
  have amp {c x : ℝ} (hc : 0 < c) : c * |x| = |c * x| := by rw [abs_mul, abs_of_pos hc]
  have alt {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a * x + b * y| ≤ a * |x| + b * |y| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h0 : (P.sig1 + P.d12 + P.d10 + d0) * |w4| ≤ (P.d21 + e0) * |w56| := by
    rw [amp (by linarith only [ha4, hP.d12_nonneg, hd0]), hr0, abs_mul,
      abs_of_nonneg (add_nonneg hP.d21_nonneg he0)]
  have h1 : (P.sig2 + P.d23 + P.d21 + d1) * |w56| ≤ P.d12 * |w4| + P.d32 * |w7| := by
    rw [amp (by linarith only [hP.sig2_pos, hP.d23_nonneg, hP.d21_nonneg, hd1]), hr12]
    exact alt hP.d12_nonneg hP.d32_nonneg
  have h2 : (P.d32 + P.d34 + P.sig3) * |w7| ≤ e30 * |w4| + (P.d23 + e31) * |w56| := by
    rw [amp (by linarith only [ha7, hP.d32_nonneg]), hr3]
    exact alt he30 (add_nonneg hP.d23_nonneg he31)
  have n4 := mul_nonneg ha4.le (abs_nonneg w4)
  have n56 := mul_nonneg hP.sig2_pos.le (abs_nonneg w56)
  have n7 := mul_nonneg ha7.le (abs_nonneg w7)
  have m0 := mul_nonneg (sub_nonneg.mpr hc0) (abs_nonneg w4)
  have m1 := mul_nonneg (by linarith only [hc1] : 0 ≤ d1 - e0 - e31) (abs_nonneg w56)
  have gz {a x : ℝ} (ha : 0 < a) (hax : a * |x| = 0) : x = 0 :=
    abs_eq_zero.mp ((mul_eq_zero.mp hax).resolve_left ha.ne')
  exact ⟨gz ha4 (by linarith only [h0, h1, h2, n4, n56, n7, m0, m1]),
    gz hP.sig2_pos (by linarith only [h0, h1, h2, n4, n56, n7, m0, m1]),
    gz ha7 (by linarith only [h0, h1, h2, n4, n56, n7, m0, m1])⟩

private lemma basisVec_effectiveParams_sym {P2 : HospitalParams} (hP2 : P2.WellPosed)
    {t2 b1 b2C b2N b3 Gam2 : ℝ} (hP2' : (effectiveParams P2 t2 b1 b2C b2N b3).WellPosed)
    {b2 : LinBasis} (hb2 : b2 = .b9 ∨ b2 = .b12a ∨ b2 = .b13 ∨ b2 = .b16a) :
    let P2' := effectiveParams P2 t2 b1 b2C b2N b3
    let ySym : Fin 5 → ℝ :=
      ![P2.lam1 + b1 / t2, (P2.lam2 + (b2C + b2N) / t2) * P2.pc,
        (P2.lam2 + (b2C + b2N) / t2) * (1 - P2.pc), P2.lam3 + b3 / t2, Gam2]
    let v' := basisVec P2' Gam2 b2; let v0 := basisVecLinear P2 b2 ySym
    v' 0 = v0 0 ∧ v' 1 = v0 1 ∧ v' 2 + v' 3 = v0 2 + v0 3 ∧
      v' 4 = v0 4 ∧ v' 5 + v' 6 = v0 5 + v0 6 ∧ v' 7 = v0 7 := by
  intro P2' ySym v' v0
  have he' := basisVec_combEqLin hP2' Gam2 b2
  have h0_ := congrFun (basisSysMap_basisVecLinear hP2 b2 ySym)
  have h0' := he' 0; have h1' := he' 1; have h2' := he' 2; have h3' := he' 3
  have h4' := he' 4; have h5' := he' 5
  have h00 := h0_ 0; have h01 := h0_ 1; have h02 := h0_ 2; have h03 := h0_ 3
  have h04 := h0_ 4; have h05 := h0_ 5; have h06 := h0_ 6; have h07 := h0_ 7
  simp only [basisSysMap_apply, basisRhsMap_apply] at h00 h01 h02 h03 h04 h05
  have hy0 : ySym 0 = P2.lam1 + b1 / t2 := rfl
  rw [combEqLin_0, repoMulVec_vec_0] at h0' h00; rw [combEqLin_1, repoMulVec_vec_1] at h1' h01
  rw [combEqLin_2, repoMulVec_vec_2] at h2' h02; rw [combEqLin_3, repoMulVec_vec_3] at h3' h03
  rw [combEqLin_4] at h4' h04; rw [combEqLin_5] at h5' h05
  set w0 := v' 0 - v0 0; set w1 := v' 1 - v0 1; set w23 := (v' 2 + v' 3) - (v0 2 + v0 3)
  set w4 := v' 4 - v0 4; set w56 := (v' 5 + v' 6) - (v0 5 + v0 6); set w7 := v' 7 - v0 7
  have hlam2' : P2'.lam2 * P2'.pc + P2'.lam2 * (1 - P2'.pc) = ySym 1 + ySym 2 := by
    simp only [ySym, Matrix.cons_val_one, Matrix.cons_val, P2', effectiveParams_lam2]; ring
  have hpc' : P2'.d12 * P2'.pc * v' 4 + P2'.d12 * (1 - P2'.pc) * v' 4 = P2.d12 * v' 4 ∧
      P2'.d32 * P2'.pc * v' 7 + P2'.d32 * (1 - P2'.pc) * v' 7 = P2.d32 * v' 7 := by
    simp only [P2', effectiveParams_d12, effectiveParams_d32]; exact ⟨by ring, by ring⟩
  dsimp only [P2', v'] at hlam2' hpc'
  have heq_row3 : w1 - P2.d23 * w56 + (P2.d32 + P2.d34 + P2.sig3) * w7 = 0 := by
    simp only [combEqRhs_3, ySym, Matrix.cons_val, effectiveParams_lam3, effectiveParams_d23,
      effectiveParams_d32, effectiveParams_d34, effectiveParams_sig3] at h3' h03
    dsimp [w1, w56, w7]; linear_combination h3' - h03
  have heq_row4 : w0 + w1 + w23 = 0 := by
    simp only [combEqRhs_4, ySym, Matrix.cons_val] at h4' h04
    dsimp [w0, w1, w23]; linear_combination h4' - h04
  have heq_row12 : w23 - P2.d12 * w4 + (P2.sig2 + P2.d23 + P2.d21) * w56 - P2.d32 * w7 = 0 := by
    simp only [combEqRhs_1, combEqRhs_2, effectiveParams_sig2, effectiveParams_d23,
      effectiveParams_d21] at h1' h2'
    dsimp [w23, w4, w56, w7, v0] at *
    linear_combination (h1' + h2' + hpc'.1 + hpc'.2) - h01 - h02 + hlam2'
  let d1 : ℝ := if b2.comb.isCFull then P2.b2 else 0
  have hd1_nn : 0 ≤ d1 := by dsimp [d1]; split_ifs <;> [exact hP2.b2_nonneg; exact le_rfl]
  have hCF : (b2.row6Coord = none ∧ b2.row7Coord = none ∧ b2.comb.isCFull = true ∧
        b2.comb.isNFull = true) ∨ (b2.row6Coord = some 2 ∧ b2.row7Coord = some 3 ∧
        b2.comb.isCFull = false ∧ b2.comb.isNFull = false) := by
    rcases hb2 with rfl | rfl | rfl | rfl <;> simp [LinBasis.comb_def, Combination.isCFull_def,
      Combination.isNFull_def, LinBasis.row6Coord_def, LinBasis.row7Coord_def]
  have ⟨hC', hN', hC0, hN0, hw23e⟩ :
      (if b2.comb.isCFull then 0 else -(P2.tauC * P2.d21)) * v' 2 = 0 ∧
      (if b2.comb.isNFull then 0 else -(P2.tauN * P2.d21)) * v' 3 = 0 ∧
      (if b2.comb.isCFull then 0 else -(P2.tauC * P2.d21)) * v0 2 = 0 ∧
      (if b2.comb.isNFull then 0 else -(P2.tauN * P2.d21)) * v0 3 = 0 ∧ (w23 = d1 * w56) := by
    rcases hCF with ⟨h6c, h7c, hC, hN⟩ | ⟨h6c, h7c, hC, hN⟩
    · have h6' := he' 6; have h7' := he' 7
      simp only [basisSysMap_apply, basisRhsMap_apply, h6c, h7c, hC, hN, ↓reduceIte,
        combEqLin_6, combEqLin_7, combEqRhs_6, combEqRhs_7,
        effectiveParams_b2] at h6' h7' h06 h07
      refine ⟨by simp [hC], by simp [hN], by simp [hC], by simp [hN], ?_⟩
      simp only [d1, w23, w56, hC, ↓reduceIte]; linear_combination h6' + h7' - h06 - h07 + hlam2'
    · have hv'2 : v' 2 = 0 := by simpa using basisVec_row6_eq_zero hP2' Gam2 (k := 2) h6c
      have hv'3 : v' 3 = 0 := by simpa using basisVec_row7_eq_zero hP2' Gam2 (k := 3) h7c
      have hv02 : v0 2 = 0 := by
        simp only [basisSysMap_apply, basisRhsMap_apply, h6c, hC, Bool.false_eq_true,
          ↓reduceIte] at h06; exact h06
      have hv03 : v0 3 = 0 := by
        simp only [basisSysMap_apply, basisRhsMap_apply, h7c, hN, Bool.false_eq_true,
          ↓reduceIte] at h07; exact h07
      refine ⟨by simp [hv'2], by simp [hv'3], by simp [hv02], by simp [hv03], ?_⟩
      simp only [d1, w23, hC, Bool.false_eq_true, ↓reduceIte, hv'2, hv'3, hv02, hv03]; ring
  dsimp only [v', v0, P2'] at hC' hN' hC0 hN0
  simp only [combEqRhs_0, combEqRhs_5, hy0, effectiveParams_lam1, effectiveParams_d12,
    effectiveParams_d10, effectiveParams_d21, effectiveParams_sig1, effectiveParams_b1,
    effectiveParams_tauC, effectiveParams_tauN, hC', hN', hC0, hN0, add_zero] at h0' h00 h5' h05
  have hrow0 : w0 + (P2.sig1 + P2.d12 + P2.d10) * w4 - P2.d21 * w56 = 0 := by
    dsimp [w0, w4, w56]; linear_combination h0' - h00
  have hrow5 : if b2.comb.isHpedFull then w0 - P2.b1 * w4 = 0 else w1 = 0 := by
    cases hf : b2.comb.isHpedFull <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at h5' h05 ⊢
    · dsimp [w1]; linear_combination h5' - h05
    · dsimp [w0, w4]; linear_combination h5' - h05
  have hsol : w0 = 0 ∧ w1 = 0 ∧ w23 = 0 ∧ w4 = 0 ∧ w56 = 0 ∧ w7 = 0 := by
    cases hH : b2.comb.isHpedFull <;> simp only [hH, Bool.false_eq_true, ↓reduceIte] at hrow5
    · obtain ⟨h4, h56, h7⟩ := sym_ker3_zero hP2 (w4 := w4) (w56 := w56) (w7 := w7) (d0 := 0)
        (d1 := d1) (e0 := d1) (e30 := 0) (e31 := 0) le_rfl hd1_nn le_rfl
        (by linarith only [hd1_nn]) hd1_nn le_rfl le_rfl
        (by linear_combination hrow0 - heq_row4 + hrow5 + hw23e)
        (by linear_combination heq_row12 - hw23e) (by linear_combination heq_row3 - hrow5)
      exact ⟨by linear_combination heq_row4 - hrow5 - hw23e - d1 * h56, hrow5,
        by linear_combination hw23e + d1 * h56, h4, h56, h7⟩
    · obtain ⟨h4, h56, h7⟩ := sym_ker3_zero hP2 (w4 := w4) (w56 := w56) (w7 := w7) (d0 := P2.b1)
        (d1 := d1) (e0 := 0) (e30 := P2.b1) (e31 := d1) hP2.b1_nonneg hd1_nn le_rfl
        (by linarith only [hd1_nn]) le_rfl hP2.b1_nonneg hd1_nn
        (by linear_combination hrow0 - hrow5) (by linear_combination heq_row12 - hw23e)
        (by linear_combination heq_row3 - heq_row4 + hrow5 + hw23e)
      exact ⟨by linear_combination hrow5 + P2.b1 * h4,
        by linear_combination heq_row4 - hrow5 - hw23e - P2.b1 * h4 - d1 * h56,
        by linear_combination hw23e + d1 * h56, h4, h56, h7⟩
  exact ⟨sub_eq_zero.mp hsol.1, sub_eq_zero.mp hsol.2.1, sub_eq_zero.mp hsol.2.2.1,
    sub_eq_zero.mp hsol.2.2.2.1, sub_eq_zero.mp hsol.2.2.2.2.1, sub_eq_zero.mp hsol.2.2.2.2.2⟩

private lemma basisVec_effectiveParams_eq_of {P2 P2pc : HospitalParams} (hP2pc : P2pc.WellPosed)
    {t2 b1 b2C b2N b3 Gam2 : ℝ} (hP2' : (effectiveParams P2 t2 b1 b2C b2N b3).WellPosed)
    (hs : P2pc.d10 = P2.d10 ∧ P2pc.d12 = P2.d12 ∧ P2pc.d21 = P2.d21 ∧ P2pc.d23 = P2.d23 ∧
      P2pc.d32 = P2.d32 ∧ P2pc.d34 = P2.d34 ∧ P2pc.b1 = P2.b1 ∧ P2pc.b2 = P2.b2 ∧
      P2pc.b3 = P2.b3 ∧ P2pc.sig1 = P2.sig1 ∧ P2pc.sig2 = P2.sig2 ∧ P2pc.sig3 = P2.sig3 ∧
      P2pc.tauC = P2.tauC ∧ P2pc.tauN = P2.tauN)
    (hpc : (P2.d12 = 0 ∧ P2.d32 = 0) ∨ (effectiveParams P2 t2 b1 b2C b2N b3).pc = P2pc.pc)
    (b2 : LinBasis) :
    let P2' := effectiveParams P2 t2 b1 b2C b2N b3
    basisVec P2' Gam2 b2 = basisVecLinear P2pc b2 (modelInputs P2' Gam2) := by
  intro P2'; refine basisVecLinear_eq_of_basisSysMap hP2pc (y := modelInputs P2' Gam2) ?_
  rw [← basisSysMap_basisVec hP2' Gam2 b2]; ext i; rw [basisSysMap_apply, basisSysMap_apply]
  have hcomb (c : Combination) (j : Fin 8) (v : Fin 8 → ℝ) :
      combEqLin P2pc c j v = combEqLin P2' c j v := by
    rcases hs with ⟨hd10, hd12, hd21, hd23, hd32, hd34, hb1, hb2, _hb3, hs1, hs2, hs3, htC, htN⟩
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, combEqLin_0, combEqLin_1,
      combEqLin_2, combEqLin_3, combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7,
      repoMulVec_vec_0, repoMulVec_vec_1, repoMulVec_vec_2, repoMulVec_vec_3, P2',
      effectiveParams_d10, effectiveParams_d12, effectiveParams_d21, effectiveParams_d23,
      effectiveParams_d32, effectiveParams_d34, effectiveParams_b1, effectiveParams_b2,
      effectiveParams_sig1, effectiveParams_sig2, effectiveParams_sig3, effectiveParams_tauC,
      effectiveParams_tauN, hd10, hd12, hd21, hd23, hd32, hd34, hb1, hb2, hs1, hs2, hs3, htC, htN]
    all_goals rcases hpc with ⟨h0a, h0b⟩ | hpc_eq
    all_goals first | simp only [h0a, h0b, zero_mul, neg_zero, zero_add] | rw [← hpc_eq]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> try exact hcomb _ _ _
  · cases b2.row6Coord <;> [exact hcomb _ _ _; rfl]
  · cases b2.row7Coord <;> [exact hcomb _ _ _; rfl]

private def aff8 (lin : (Fin 8 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ where
  toFun v := lin v + c; linear := lin
  map_vadd' p v := by simp only [vadd_eq_add, map_add]; ring

private lemma aff8_apply (lin : (Fin 8 → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (v : Fin 8 → ℝ) :
    aff8 lin c v = lin v + c := by rfl

private noncomputable def effInputsSymLin (P2 : HospitalParams) (t2 : ℝ) :
    (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun b := ![b 0 / t2, ((b 1 + b 2) / t2) * P2.pc, ((b 1 + b 2) / t2) * (1 - P2.pc), b 3 / t2, 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

private noncomputable def effInputsAsymLin (t2 : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) where
  toFun b := ![b 0 / t2, b 1 / t2, b 2 / t2, b 3 / t2, 0]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by ext i; fin_cases i <;> simp <;> ring

private lemma modelInputs_eff_eq (P2 : HospitalParams) {t2 b1 b2C b2N b3 Gam2 : ℝ}
    (h2 : P2.lam2 + (b2C + b2N) / t2 ≠ 0) :
    modelInputs (effectiveParams P2 t2 b1 b2C b2N b3) Gam2 =
      effInputsAsymLin t2 ![b1, b2C, b2N, b3] + modelInputs P2 Gam2 := by
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
    effInputsAsymLin, LinearMap.coe_mk, AddHom.coe_mk, modelInputs_0, modelInputs_1, modelInputs_2,
    modelInputs_3, modelInputs_4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    effectiveParams_lam1, effectiveParams_lam3, effectiveParams_lam2_mul_pc h2,
    effectiveParams_lam2_mul_one_sub_pc h2] <;> ring

private noncomputable def symTermVecLin (P2 : HospitalParams) (b2 : LinBasis) :
    (Fin 8 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := P2.s1 * (v 4 + if b2.comb.isHpedFull then 0 else v 0 * P2.tauE1) +
    P2.s2 * (v 5 + v 6 + (if b2.comb.isCFull then 0 else v 2 * P2.tauC) +
      (if b2.comb.isNFull then 0 else v 3 * P2.tauN)) +
    P2.s3 * (v 7 + if b2.comb.isHpedFull then v 1 * P2.tauE3 else 0)
  map_add' u v := by simp only [Pi.add_apply]; split_ifs <;> ring
  map_smul' r v := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private lemma terminalPenalty_carryover_basisState_eq (P1 P2 : HospitalParams) (t2 Gam2 : ℝ)
    (x1 : FluidState) {b2 : LinBasis}
    (ha3 : (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2).aE3 < 1) :
    terminalPenalty P2 (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2) =
      symTermVecLin P2 b2 (basisVec (carryoverParams P1 P2 t2 x1) Gam2 b2) := by
  rw [terminalPenalty_def, bufferS1_def, bufferS3_eq_of_aE3_lt_one ha3,
    ite_eq_right_iff.mpr fun h ↦ absurd h ha3.ne, basisState_def]
  simp only [vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3, vecToState_qE1,
    vecToState_qE23, vecToState_qC, vecToState_qN, carryoverParams_def, effectiveParams_tauE1,
    effectiveParams_tauE3, effectiveParams_tauC, effectiveParams_tauN, symTermVecLin,
    LinearMap.coe_mk, AddHom.coe_mk]; ring

private lemma symTermVecLin_sym_eq (P2 : HospitalParams) {b2 : LinBasis}
    (hb2 : b2 = .b9 ∨ b2 = .b12a ∨ b2 = .b13 ∨ b2 = .b16a) {u v : Fin 8 → ℝ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h23 : u 2 + u 3 = v 2 + v 3)
    (h4 : u 4 = v 4) (h56 : u 5 + u 6 = v 5 + v 6) (h7 : u 7 = v 7) :
    symTermVecLin P2 b2 u = symTermVecLin P2 b2 v := by
  have htau : P2.tauN = P2.tauC := by rw [HospitalParams.tauN_def, HospitalParams.tauC_def]
  simp only [symTermVecLin, LinearMap.coe_mk, AddHom.coe_mk]
  rcases hb2 with rfl | rfl | rfl | rfl <;>
    simp only [LinBasis.comb_def, Combination.isHpedFull_def, Combination.isCFull_def,
      Combination.isNFull_def, Bool.false_eq_true, ↓reduceIte, htau]
  · linear_combination P2.s1 * h4 + P2.s2 * h56 + P2.s3 * h7 + (P2.s3 * P2.tauE3) * h1
  · linear_combination P2.s1 * h4 + P2.s2 * h56 + (P2.s2 * P2.tauC) * h23 +
      P2.s3 * h7 + (P2.s3 * P2.tauE3) * h1
  · linear_combination P2.s1 * h4 + (P2.s1 * P2.tauE1) * h0 + P2.s2 * h56 + P2.s3 * h7
  · linear_combination P2.s1 * h4 + (P2.s1 * P2.tauE1) * h0 + P2.s2 * h56 +
      (P2.s2 * P2.tauC) * h23 + P2.s3 * h7

private lemma objective_carryover_basisState_eq_objDual (P1 P2 : HospitalParams) (t2 Gam2 : ℝ)
    (x1 : FluidState) (b2 : LinBasis) :
    objective (carryoverParams P1 P2 t2 x1) (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2) =
      objDual P2 (basisVec (carryoverParams P1 P2 t2 x1) Gam2 b2) := by
  rw [objective_def, objDual_apply, basisState_def]
  simp only [vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3, carryoverParams_def,
    effectiveParams_s1, effectiveParams_s2, effectiveParams_s3, effectiveParams_d10,
    effectiveParams_sig1, effectiveParams_sig2, effectiveParams_sig3]

private lemma terminalPenalty_fullCapOptState {P2 P2' : HospitalParams} (hP2' : P2'.WellPosed) :
    terminalPenalty P2 (fullCapOptState P2') = 0 := by
  set s := fullCapOptState P2'
  have hf := (Combination.isFeasibleIn_def _ _ _ _).mp (fullCapOptState_isFeasibleIn_c1 hP2' le_rfl)
  have hin := hf.2; rw [Combination.inComb_def] at hin; dsimp only at hin
  have hobj := fullCapOptState_objective P2'; rw [objective_def] at hobj
  have hh := hf.1.h_nonneg
  have hc0 : 0 < P2'.d10 + P2'.s1 * P2'.sig1 :=
    by linarith only [hP2'.d10_nonneg, mul_pos hP2'.s1_pos hP2'.sig1_pos]
  have hc1 := mul_pos hP2'.s2_pos hP2'.sig2_pos; have hc2 := mul_pos hP2'.s3_pos hP2'.sig3_pos
  have h01 := mul_nonneg hc0.le hh.1; have h02 := mul_nonneg hc1.le hh.2.1
  have h03 := mul_nonneg hc1.le hh.2.2.1; have h04 := mul_nonneg hc2.le hh.2.2.2
  have hz {c x : ℝ} (hc : 0 < c) (hcx : c * x = 0) : x = 0 :=
    (mul_eq_zero.mp hcx).resolve_left hc.ne'
  have h0s : s.h1 = 0 ∧ s.h2C = 0 ∧ s.h2N = 0 ∧ s.h3 = 0 := by
    refine ⟨hz hc0 ?_, hz hc1 ?_, hz hc1 ?_, hz hc2 ?_⟩ <;> linarith only [hobj, h01, h02, h03, h04]
  rw [terminalPenalty_def, bufferS1_def, bufferS3_eq_of_one_le_aE3 hin.1.2.2.ge,
    hf.1.qE1_full hin.1.1, hf.1.qE23_full hin.1.2.1, hf.1.qC_full hin.2.1, hf.1.qN_full hin.2.2,
    h0s.1, h0s.2.1, h0s.2.2.1, h0s.2.2.2]
  simp only [ite_self, add_zero, mul_zero]

private abbrev BasisAffinePair (P1 P2 : HospitalParams) (Gam2 t1 t2 : ℝ) (S : Set FluidState)
    (b2 : LinBasis) : Prop :=
  (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
    twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L0 (decisionVec x1)) ∧
  ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
    (basisState P2' Gam2 b2).aE3 < 1 →
    twoPeriodObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L1 (decisionVec x1)

private abbrev StateAffinePair (P1 P2 : HospitalParams) (t1 t2 : ℝ) (S : Set FluidState)
    (f : HospitalParams → FluidState) : Prop :=
  (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S,
    twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (f (carryoverParams P1 P2 t2 x1)) =
      L0 (decisionVec x1)) ∧
  ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S,
    twoPeriodObj P1 P2 t1 t2 x1 (f (carryoverParams P1 P2 t2 x1)) = L1 (decisionVec x1)

private lemma linearPeriod1_basis_of_repr {P1 P2 : HospitalParams} {Gam2 t1 t2 : ℝ}
    (hT : 0 < t1 + t2) {S : Set FluidState} (b2 : LinBasis)
    (inLin : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ)) (vBase : Fin 8 → ℝ)
    (hobj_eq : ∀ x1 ∈ S,
      objective (carryoverParams P1 P2 t2 x1) (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2) =
        objDual P2 (inLin (decisionVec x1) + vBase))
    (hterm_eq : ∀ x1 ∈ S, (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2).aE3 < 1 →
      terminalPenalty P2 (basisState (carryoverParams P1 P2 t2 x1) Gam2 b2) =
        symTermVecLin P2 b2 (inLin (decisionVec x1) + vBase)) :
    BasisAffinePair P1 P2 Gam2 t1 t2 S b2 := by
  let lin0 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := (t1 + t2)⁻¹ • (t1 • objDual P1 + t2 • (objDual P2).comp inLin)
  let k0 : ℝ := (t1 + t2)⁻¹ * (t2 * objDual P2 vBase)
  let lin1 : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := (t1 + t2)⁻¹ •
    (t1 • objDual P1 + t2 • (objDual P2).comp inLin + (symTermVecLin P2 b2).comp inLin)
  let k1 : ℝ := (t1 + t2)⁻¹ * (t2 * objDual P2 vBase + symTermVecLin P2 b2 vBase)
  refine ⟨⟨aff8 lin0 k0, fun x1 hx1 ↦ ?_⟩, ⟨aff8 lin1 k1, fun x1 hx1 ha3 ↦ ?_⟩⟩
  · dsimp only; rw [twoPeriodNoTerminalObj_eq_of_pos hT, twoPeriodNoTerminalUnnormObj_def,
      ← objDual_stateToVec P1 x1, hobj_eq x1 hx1, map_add, aff8_apply]
    simp only [lin0, k0, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      smul_eq_mul, ← decisionVec_eq_stateToVec x1]; ring
  · rw [twoPeriodObj_eq_of_pos hT, twoPeriodUnnormObj_def, ← objDual_stateToVec P1 x1,
      hobj_eq x1 hx1, hterm_eq x1 hx1 ha3, map_add, map_add, aff8_apply]
    simp only [lin1, k1, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      smul_eq_mul, ← decisionVec_eq_stateToVec x1]; ring

private lemma linearPeriod1_sym_core {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) {Gam1 Gam2 t1 t2 : ℝ} (ht2 : 0 < t2) (hT : 0 < t1 + t2)
    {S : Set FluidState} (hS : ∀ x1 ∈ S, IsFeasible P1 Gam1 x1)
    (Bmap : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hB : ∀ x1 ∈ S, ![bufferS1 x1, bufferS2C P1 x1, bufferS2N P1 x1, bufferS3 x1] =
      Bmap (decisionVec x1)) :
    (∀ b2 : LinBasis, b2 = .b9 ∨ b2 = .b12a ∨ b2 = .b13 ∨ b2 = .b16a →
      BasisAffinePair P1 P2 Gam2 t1 t2 S b2) ∧
    StateAffinePair P1 P2 t1 t2 S (fun P2' ↦ extPt8 P2' Gam2) ∧
    StateAffinePair P1 P2 t1 t2 S fullCapOptState := by
  let yBase : Fin 5 → ℝ := modelInputs P2 Gam2
  have hySym (x1 : FluidState) (hx1 : x1 ∈ S) :
      ![P2.lam1 + bufferS1 x1 / t2, (P2.lam2 + (bufferS2C P1 x1 + bufferS2N P1 x1) / t2) * P2.pc,
        (P2.lam2 + (bufferS2C P1 x1 + bufferS2N P1 x1) / t2) * (1 - P2.pc),
        P2.lam3 + bufferS3 x1 / t2, Gam2] =
      (effInputsSymLin P2 t2).comp Bmap (decisionVec x1) + yBase := by
    ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.add_apply,
      LinearMap.comp_apply, effInputsSymLin, LinearMap.coe_mk, AddHom.coe_mk, yBase,
      modelInputs_0, modelInputs_1, modelInputs_2, modelInputs_3, modelInputs_4, ← hB x1 hx1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  refine ⟨fun b2 hb2 ↦ ?_, ?_, ?_⟩
  · have hsym (x1 : FluidState) (hx1 : x1 ∈ S) := by
      have h := basisVec_effectiveParams_sym hP2 (Gam2 := Gam2)
        (by rw [← carryoverParams_def]; exact carryoverParams_wellPosed hP1 hP2 (hS x1 hx1) ht2) hb2
      dsimp only at h; rwa [hySym x1 hx1, map_add, ← carryoverParams_def] at h
    refine linearPeriod1_basis_of_repr hT b2
      ((basisVecLinear P2 b2).comp ((effInputsSymLin P2 t2).comp Bmap))
      (basisVecLinear P2 b2 yBase) (fun x1 hx1 ↦ ?_) (fun x1 hx1 ha3 ↦ ?_)
    · have hs := hsym x1 hx1; rw [objective_carryover_basisState_eq_objDual, objDual_apply,
        objDual_apply]; simp only [LinearMap.comp_apply] at hs ⊢
      linear_combination (P2.d10 + P2.s1 * P2.sig1) * hs.2.2.2.1 +
        (P2.s2 * P2.sig2) * hs.2.2.2.2.1 + (P2.s3 * P2.sig3) * hs.2.2.2.2.2
    · have hs := hsym x1 hx1; rw [terminalPenalty_carryover_basisState_eq P1 P2 t2 Gam2 x1 ha3]
      exact symTermVecLin_sym_eq P2 hb2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
  · let p (i : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    let b0Lin := (p 0).comp (t2⁻¹ • Bmap); let sumB := (p 0 + p 1 + p 2 + p 3).comp (t2⁻¹ • Bmap)
    let kD := K678 P2 / D678 P2; let H0 := (P2.lam - Gam2) / D678 P2
    let wH : ℝ := P2.s1 * c1Coeff P2 + P2.s2 + P2.s3 * c3Coeff P2
    let hLin := (D678 P2)⁻¹ • sumB
    let q23Lin := P2.tauE2 • (-(b0Lin + (P2.b1 * c1Coeff P2) • hLin))
    let lin0 := (t1 + t2)⁻¹ • (t1 • objDual P1 + (t2 * kD) • sumB)
    let k0 := (t1 + t2)⁻¹ * (t2 * (kD * (P2.lam - Gam2)))
    let lin1 := (t1 + t2)⁻¹ • (t1 • objDual P1 + (t2 * kD) • sumB + wH • hLin + P2.s2 • q23Lin)
    let k1 := (t1 + t2)⁻¹ * (t2 * (kD * (P2.lam - Gam2)) + wH * H0 +
      P2.tauE2 * P2.s2 * (Gam2 - P2.lam1 - P2.b1 * c1Coeff P2 * H0))
    have hKD (x1 : FluidState) : K678 (carryoverParams P1 P2 t2 x1) = K678 P2 ∧
        D678 (carryoverParams P1 P2 t2 x1) = D678 P2 := by
      simp [K678_def, D678_def, c1Coeff_def, c3Coeff_def, carryoverParams_def]
    have hlam (x1 : FluidState) (hx1 : x1 ∈ S) :
        (carryoverParams P1 P2 t2 x1).lam = P2.lam + sumB (decisionVec x1) := by
      have hsumB : sumB (decisionVec x1) =
          (bufferS1 x1 + bufferS2C P1 x1 + bufferS2N P1 x1 + bufferS3 x1) / t2 := by
        simp [sumB, p, ← hB x1 hx1]; ring
      simp [carryoverParams_def, HospitalParams.lam_def, hsumB]; ring
    refine ⟨⟨aff8 lin0 k0, fun x1 hx1 ↦ ?_⟩, ⟨aff8 lin1 k1, fun x1 hx1 ↦ ?_⟩⟩
    · have hP2' := carryoverParams_wellPosed hP1 hP2 (hS x1 hx1) ht2; dsimp only
      rw [twoPeriodNoTerminalObj_eq_of_pos hT, twoPeriodNoTerminalUnnormObj_def,
        extPt8_obj_eq hP2', (hKD x1).1, (hKD x1).2, hlam x1 hx1, ← objDual_stateToVec P1 x1,
        aff8_apply]
      simp only [lin0, k0, kD, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        ← decisionVec_eq_stateToVec x1]; ring
    · have hb0 := congrFun (hB x1 hx1) 0; simp only [Matrix.cons_val_zero] at hb0
      set P2' := carryoverParams P1 P2 t2 x1
      have hP2' := carryoverParams_wellPosed hP1 hP2 (hS x1 hx1) ht2
      have hpar : c1Coeff P2' = c1Coeff P2 ∧ c3Coeff P2' = c3Coeff P2 ∧ P2'.tauE2 = P2.tauE2 ∧
          P2'.b1 = P2.b1 := by simp [c1Coeff_def, c3Coeff_def, P2', carryoverParams_def]
      have hl1 : P2'.lam1 = P2.lam1 + b0Lin (decisionVec x1) := by
        simp only [P2', carryoverParams_def, effectiveParams_lam1, b0Lin, p, LinearMap.comp_apply,
          LinearMap.proj_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, ← hb0]; ring
      have hH : (P2'.lam - Gam2) / D678 P2' = H0 + hLin (decisionVec x1) := by
        rw [(hKD x1).2, hlam x1 hx1]; simp only [H0, hLin, LinearMap.smul_apply, smul_eq_mul]; ring
      have hterm : terminalPenalty P2 (extPt8 P2' Gam2) = wH * (H0 + hLin (decisionVec x1)) +
          P2.s2 * (P2.tauE2 * (Gam2 - P2.lam1 - P2.b1 * c1Coeff P2 * H0) +
            q23Lin (decisionVec x1)) := by
        rw [terminalPenalty_def, bufferS1_def,
          bufferS3_eq_of_one_le_aE3 (by rw [extPt8_def] : (extPt8 P2' Gam2).aE3 = 1).ge,
          extPt8_def]; dsimp only
        simp only [↓reduceIte, hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2, hH, hl1, wH, q23Lin,
          LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, smul_eq_mul]; ring
      dsimp only; rw [twoPeriodObj_eq_of_pos hT, twoPeriodUnnormObj_def, extPt8_obj_eq hP2',
        (hKD x1).1, (hKD x1).2, hlam x1 hx1, hterm, ← objDual_stateToVec P1 x1, aff8_apply]
      simp only [lin1, k1, kD, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
        ← decisionVec_eq_stateToVec x1]; ring
  · let lin : (Fin 8 → ℝ) →ₗ[ℝ] ℝ := (t1 / (t1 + t2)) • objDual P1
    refine ⟨⟨aff8 lin 0, fun x1 _ ↦ ?_⟩, ⟨aff8 lin 0, fun x1 hx1 ↦ ?_⟩⟩
    · rw [twoPeriodNoTerminalObj_eq_of_pos hT, twoPeriodNoTerminalUnnormObj_def,
        fullCapOptState_objective, zero_mul, add_zero, ← objDual_stateToVec P1 x1, aff8_apply]
      simp only [lin, LinearMap.smul_apply, smul_eq_mul, ← decisionVec_eq_stateToVec x1]; ring
    · have hterm := terminalPenalty_fullCapOptState (P2 := P2)
        (carryoverParams_wellPosed hP1 hP2 (hS x1 hx1) ht2)
      rw [twoPeriodObj_eq_of_pos hT, twoPeriodUnnormObj_def, fullCapOptState_objective,
        zero_mul, add_zero, hterm, add_zero, ← objDual_stateToVec P1 x1, aff8_apply]
      simp only [lin, LinearMap.smul_apply, smul_eq_mul, ← decisionVec_eq_stateToVec x1]; ring

/-- **Lemma `lem: linearperiod1` (Symmetric Regimes)**:
Over `c1..c4, c9..c16`, or `c6..c8` with `P1.b2 = 0`, fixed `(aC0, aN0)`, and `0 < aE2 < 1`, bases
`.b9, .b12a, .b13, .b16a`, `extPt8`, and `fullCapOptState` give affine maps of `decisionVec x1`. -/
theorem lem_linearperiod1_symmetric {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) {Gam1 Gam2 t1 t2 : ℝ} (ht2 : 0 < t2) (hT : 0 < t1 + t2) :
    (∀ comb1 : Combination, comb1.toNat ≤ 4 ∨ 9 ≤ comb1.toNat →
      (∀ b2 : LinBasis, b2 = .b9 ∨ b2 = .b12a ∨ b2 = .b13 ∨ b2 = .b16a →
        (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          (basisState P2' Gam2 b2).aE3 < 1 →
          twoPeriodObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L1 (decisionVec x1)) ∧
      ((∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (extPt8 P2' Gam2) = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodObj P1 P2 t1 t2 x1 (extPt8 P2' Gam2) = L1 (decisionVec x1)) ∧
      ((∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (fullCapOptState P2') = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
          let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodObj P1 P2 t1 t2 x1 (fullCapOptState P2') = L1 (decisionVec x1))) ∧
    (P1.b2 = 0 → ∀ aC0 aN0 : ℝ, (aC0 = 0 ∨ aC0 = 1) → (aN0 = 0 ∨ aN0 = 1) →
      (P1.p < 1 ∨ aC0 = 0 ∨ aN0 = 0) →
      let S := {x1 : FluidState | IsFeasible P1 Gam1 x1 ∧ x1.aE1 = 1 ∧ x1.aE3 = 1 ∧
        0 < x1.aE2 ∧ x1.aE2 < 1 ∧ x1.aC = aC0 ∧ x1.aN = aN0}
      (∀ b2 : LinBasis, b2 = .b9 ∨ b2 = .b12a ∨ b2 = .b13 ∨ b2 = .b16a →
        (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          (basisState P2' Gam2 b2).aE3 < 1 →
          twoPeriodObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L1 (decisionVec x1)) ∧
      ((∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (extPt8 P2' Gam2) = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodObj P1 P2 t1 t2 x1 (extPt8 P2' Gam2) = L1 (decisionVec x1)) ∧
      ((∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (fullCapOptState P2') = L0 (decisionVec x1)) ∧
        ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
          twoPeriodObj P1 P2 t1 t2 x1 (fullCapOptState P2') = L1 (decisionVec x1))) := by
  refine ⟨fun comb1 hc1 ↦ linearPeriod1_sym_core hP1 hP2 ht2 hT
    (S := {x1 | comb1.IsFeasibleIn P1 Gam1 x1}) (Gam2 := Gam2)
    (fun _ hx ↦ ((Combination.isFeasibleIn_def _ _ _ _).mp hx).1) (combBufferMap P1 comb1)
    (fun _ hx ↦ buffers_eq_linear_of_comb_one_to_four_or_nine_to_sixteen hc1 hx),
    fun hb2 aC0 aN0 haC haN hp ↦ ?_⟩
  obtain ⟨Lbuf, hLbuf⟩ := buffers_eq_linear_six_to_eight_of_b2_eq_zero hP1 hb2 aC0 aN0 haC haN hp
  exact linearPeriod1_sym_core hP1 hP2 ht2 hT (Gam2 := Gam2) (fun _ hx ↦ hx.1) Lbuf
    fun x1 hx ↦ hLbuf Gam1 x1 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
      hx.2.2.2.2.2.2

private lemma linearPeriod1_of_basisVecLinear {P1 P2 P2pc : HospitalParams}
    (hP1 : P1.WellPosed) (hP2 : P2.WellPosed) {Gam1 Gam2 t1 t2 : ℝ} (ht2 : 0 < t2)
    (hT : 0 < t1 + t2) {comb1 : Combination} (hc1 : comb1.toNat ≤ 4 ∨ 9 ≤ comb1.toNat)
    {S : Set FluidState} (b2 : LinBasis)
    (hS : ∀ x1 ∈ S, comb1.IsFeasibleIn P1 Gam1 x1 ∧
      basisVec (carryoverParams P1 P2 t2 x1) Gam2 b2 =
        basisVecLinear P2pc b2 (modelInputs (carryoverParams P1 P2 t2 x1) Gam2)) :
    BasisAffinePair P1 P2 Gam2 t1 t2 S b2 := by
  let yBase : Fin 5 → ℝ := modelInputs P2 Gam2
  let inAsym : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    (basisVecLinear P2pc b2).comp ((effInputsAsymLin t2).comp (combBufferMap P1 comb1))
  have hv_eq (x1 : FluidState) (hx1 : x1 ∈ S) :
      basisVec (carryoverParams P1 P2 t2 x1) Gam2 b2 =
        inAsym (decisionVec x1) + basisVecLinear P2pc b2 yBase := by
    have hP2' := carryoverParams_wellPosed hP1 hP2
      ((Combination.isFeasibleIn_def _ _ _ _).mp (hS x1 hx1).1).1 ht2
    have h2 : P2.lam2 + (bufferS2C P1 x1 + bufferS2N P1 x1) / t2 ≠ 0 := by
      simpa [carryoverParams_def] using hP2'.lam2_pos.ne'
    have hbuf := buffers_eq_linear_of_comb_one_to_four_or_nine_to_sixteen hc1 (hS x1 hx1).1
    rw [(hS x1 hx1).2, carryoverParams_def, modelInputs_eff_eq P2 h2, hbuf, map_add]
    simp only [inAsym, yBase, LinearMap.comp_apply]
  refine linearPeriod1_basis_of_repr hT b2 inAsym (basisVecLinear P2pc b2 yBase)
    (fun x1 hx1 ↦ by rw [objective_carryover_basisState_eq_objDual, hv_eq x1 hx1])
    fun x1 hx1 ha3 ↦ by
      rw [terminalPenalty_carryover_basisState_eq P1 P2 t2 Gam2 x1 ha3, hv_eq x1 hx1]

/-- **Lemma `lem: linearperiod1` (`delta_{12} = delta_{32} = 0`)**:
when `P2.d12 = 0 ∧ P2.d32 = 0`, `pc_eff` drops out of `repoMatrixFree P2'` for all `16` bases. -/
theorem lem_linearperiod1_d12_d32_zero {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) (hd12 : P2.d12 = 0) (hd32 : P2.d32 = 0) {Gam1 Gam2 t1 t2 : ℝ}
    (ht2 : 0 < t2) (hT : 0 < t1 + t2) {comb1 : Combination}
    (hc1 : comb1.toNat ≤ 4 ∨ 9 ≤ comb1.toNat) (b2 : LinBasis) :
    (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
      let P2' := carryoverParams P1 P2 t2 x1
      twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L0 (decisionVec x1)) ∧
    ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 : FluidState, comb1.IsFeasibleIn P1 Gam1 x1 →
      let P2' := carryoverParams P1 P2 t2 x1
      (basisState P2' Gam2 b2).aE3 < 1 →
      twoPeriodObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L1 (decisionVec x1) :=
  linearPeriod1_of_basisVecLinear (P2pc := P2) (Gam1 := Gam1) (Gam2 := Gam2)
    (S := {x1 | comb1.IsFeasibleIn P1 Gam1 x1}) hP1 hP2 ht2 hT hc1 b2 fun x1 hx1 ↦ by
    have hP2' := carryoverParams_wellPosed hP1 hP2
      ((Combination.isFeasibleIn_def _ _ _ _).mp hx1).1 ht2
    rw [carryoverParams_def] at hP2' ⊢
    exact ⟨hx1, basisVec_effectiveParams_eq_of hP2 hP2'
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (Or.inl ⟨hd12, hd32⟩) b2⟩

/-- **Lemma `lem: linearperiod1` (Fixed `pc_eff`)**: when `(carryoverParams P1 P2 t2 x1).pc = pc0`
is constant on `S`, all `16` bases `b2 : LinBasis` give affine maps of `decisionVec x1`. -/
theorem lem_linearperiod1_fixed_pc {P1 P2 : HospitalParams} (hP1 : P1.WellPosed)
    (hP2 : P2.WellPosed) {Gam1 Gam2 t1 t2 pc0 : ℝ} (ht2 : 0 < t2) (hT : 0 < t1 + t2)
    {comb1 : Combination} (hc1 : comb1.toNat ≤ 4 ∨ 9 ≤ comb1.toNat) {S : Set FluidState}
    (hS : ∀ x1 ∈ S, comb1.IsFeasibleIn P1 Gam1 x1 ∧ (carryoverParams P1 P2 t2 x1).pc = pc0)
    (b2 : LinBasis) :
    (∃ L0 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
      twoPeriodNoTerminalObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L0 (decisionVec x1)) ∧
    ∃ L1 : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ x1 ∈ S, let P2' := carryoverParams P1 P2 t2 x1
      (basisState P2' Gam2 b2).aE3 < 1 →
      twoPeriodObj P1 P2 t1 t2 x1 (basisState P2' Gam2 b2) = L1 (decisionVec x1) := by
  by_cases hSne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hSne
    have hP2'0 := carryoverParams_wellPosed hP1 hP2
      ((Combination.isFeasibleIn_def _ _ _ _).mp (hS x0 hx0).1).1 ht2
    have hP2pc : ({ P2 with pc := pc0 } : HospitalParams).WellPosed :=
      ⟨hP2.1, hP2.2, hP2.3, hP2.4, hP2.5, hP2.6, hP2.7, hP2.8, hP2.9, (hS x0 hx0).2 ▸ hP2'0.pc_pos,
        (hS x0 hx0).2 ▸ hP2'0.pc_lt_one, hP2.12, hP2.13, hP2.14, hP2.15, hP2.16, hP2.17, hP2.18,
        hP2.19, hP2.20, hP2.21, hP2.22, hP2.23, hP2.24, hP2.25, hP2.26, hP2.27, hP2.28, hP2.29,
        hP2.30⟩
    refine linearPeriod1_of_basisVecLinear (P2pc := { P2 with pc := pc0 }) (Gam1 := Gam1)
      (Gam2 := Gam2) hP1 hP2 ht2 hT hc1 b2 fun x1 hx1 ↦ ?_
    have hP2' := carryoverParams_wellPosed hP1 hP2
      ((Combination.isFeasibleIn_def _ _ _ _).mp (hS x1 hx1).1).1 ht2
    have hpc_eq := (hS x1 hx1).2; rw [carryoverParams_def] at hP2' hpc_eq ⊢
    exact ⟨(hS x1 hx1).1, basisVec_effectiveParams_eq_of hP2pc hP2' ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, by simp [HospitalParams.tauC_def],
      by simp [HospitalParams.tauN_def]⟩ (Or.inr hpc_eq) b2⟩
  · exact ⟨⟨aff8 0 0, fun x1 hx1 ↦ absurd ⟨x1, hx1⟩ hSne⟩,
      ⟨aff8 0 0, fun x1 hx1 ↦ absurd ⟨x1, hx1⟩ hSne⟩⟩

/-! ### 2C. Counterexample: Asymmetric Nonlinearity when `delta_{12} > 0` -/

/-- Well-posed Period-1 parameters for the `lem: linearperiod1` asymmetric counterexample. -/
noncomputable def asymP1 : HospitalParams where
  lam1 := 1; lam2 := 2; lam3 := 1; s1 := 1 / 2; s2 := 1 / 4; s3 := 1 / 8
  p := 1 / 2; pc := 3 / 4; r := 1; B := 1; phi := 1
  d10 := 0; d12 := 0; d21 := 0; d23 := 0; d32 := 0; d34 := 0
  b1 := 0; b2 := 0; b3 := 0; sig1 := 1; sig2 := 1; sig3 := 1

/-- Period-2 parameters (`delta_{12} = delta_{21} = beta_2 = 1/2`) for the counterexample. -/
noncomputable def asymP2 : HospitalParams where
  lam1 := 1; lam2 := 4; lam3 := 2; s1 := 4 / 5; s2 := 1 / 2; s3 := 1 / 4
  p := 1 / 2; pc := 4 / 5; r := 1; B := 1; phi := 1 / 4
  d10 := 0; d12 := 1 / 2; d21 := 1 / 2; d23 := 0; d32 := 0; d34 := 0
  b1 := 0; b2 := 1 / 2; b3 := 0; sig1 := 1; sig2 := 1; sig3 := 1

lemma asymP1_wellPosed : asymP1.WellPosed := by constructor <;> norm_num [asymP1]

lemma asymP2_wellPosed : asymP2.WellPosed := by constructor <;> norm_num [asymP2]

/-- Parametric `(mu, H)` decision vector along a Combination-`16` line segment in Period 1. -/
noncomputable def asymP1Vec (u : ℝ) : Fin 8 → ℝ := ![u, 0, 1 / 2 - u, 0, 1 - u, 1 + u, 1 / 2, 1]

/-- Parametric Period-1 state along the Combination-`16` line segment `u ∈ [0, 1/2]`. -/
noncomputable def asymP1State (u : ℝ) : FluidState := vecToState asymP1 .c16 (asymP1Vec u)

lemma asymP1Vec_lineMap (u : ℝ) :
    asymP1Vec u = AffineMap.lineMap (asymP1Vec 0) (asymP1Vec (1 / 2)) (2 * u) := by
  rw [AffineMap.lineMap_apply_module]; ext i; fin_cases i <;> simp [asymP1Vec] <;> ring

lemma asymP1State_isFeasibleIn {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Combination.IsFeasibleIn asymP1 (1 / 2) .c16 (asymP1State u) ∧
      (asymP1State u).totalCap = 1 / 2 := by
  refine vecToState_isFeasibleIn asymP1_wellPosed (by simp) (mem_combPolytope_iff.mpr ⟨?_, ?_, ?_⟩)
  · intro i; fin_cases i <;> simp [combEqLin_0, combEqLin_1, combEqLin_2, combEqLin_3,
      combEqLin_4, combEqLin_5, combEqLin_6, combEqLin_7, repoMulVec_vec_0, repoMulVec_vec_1,
      repoMulVec_vec_2, repoMulVec_vec_3, Combination.isHpedFull_def, Combination.isCFull_def,
      Combination.isNFull_def, asymP1Vec, asymP1] <;> norm_num
  · intro i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, asymP1Vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith only [hu.1, hu.2]
  · intro k; fin_cases k <;> simp [combSlackLin_0, combSlackLin_1, combSlackLin_2,
      combSlackRhs_0, combSlackRhs_1, combSlackRhs_2, Combination.isHpedFull_def,
      Combination.isCFull_def, Combination.isNFull_def, asymP1Vec, asymP1] <;>
      linarith only [hu.1, hu.2]

private lemma asymP1_carryover_vals {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    let P2' := carryoverParams asymP1 asymP2 50 (asymP1State u)
    P2'.lam1 = 1 + (1 - u / 3) / 50 ∧ P2'.lam2 = 4 + (7 / 2 - 3 * u) / 50 ∧
      P2'.lam2 * P2'.pc = 16 / 5 + (3 - 3 * u) / 50 ∧
      P2'.lam2 * (1 - P2'.pc) = 4 / 5 + 1 / 100 ∧ P2'.lam3 = 2 + 1 / 50 := by
  have ha3 : (asymP1State u).aE3 = 0 := by
    simp [asymP1State, vecToState_aE3, Combination.isHpedFull_def]
  have ⟨htau1, htauC, htauN⟩ : asymP1.tauE1 = 2 / 3 ∧ asymP1.tauC = 4 ∧ asymP1.tauN = 4 := by
    rw [HospitalParams.tauE1_def, HospitalParams.tauC_def, HospitalParams.tauN_def]
    norm_num [asymP1]
  have hb1 : bufferS1 (asymP1State u) = 1 - u / 3 := by
    simp [bufferS1_def, asymP1State, vecToState_qE1, Combination.isHpedFull_def, asymP1Vec, htau1]
    ring
  have hb2C : bufferS2C asymP1 (asymP1State u) = 3 - 3 * u := by
    rw [bufferS2C_eq_of_aE3_ne_one (by rw [ha3]; norm_num)]
    simp [asymP1State, vecToState_qC, Combination.isCFull_def, asymP1Vec, htauC]; ring
  have hb2N : bufferS2N asymP1 (asymP1State u) = 1 / 2 := by
    rw [bufferS2N_eq_of_aE3_ne_one (by rw [ha3]; norm_num)]
    simp [asymP1State, vecToState_qN, Combination.isNFull_def, asymP1Vec, htauN]
  have hb3 : bufferS3 (asymP1State u) = 1 := by
    rw [bufferS3_eq_of_aE3_lt_one (by rw [ha3]; norm_num)]
    simp [asymP1State, vecToState_qE23, Combination.isHpedFull_def, asymP1Vec]
  have hden : asymP2.lam2 + (bufferS2C asymP1 (asymP1State u) +
      bufferS2N asymP1 (asymP1State u)) / 50 ≠ 0 := by
    rw [hb2C, hb2N]; dsimp [asymP2]; linarith only [hu.1, hu.2]
  exact ⟨by rw [carryoverParams_def, effectiveParams_lam1, hb1]; rfl,
    by rw [carryoverParams_def, effectiveParams_lam2, hb2C, hb2N]; dsimp [asymP2]; ring,
    by rw [carryoverParams_def, effectiveParams_lam2_mul_pc hden, hb2C]; dsimp [asymP2]; ring,
    by rw [carryoverParams_def, effectiveParams_lam2_mul_one_sub_pc hden, hb2N]
       dsimp [asymP2]; ring,
    by rw [carryoverParams_def, effectiveParams_lam3, hb3]; rfl⟩

private abbrev AsymP2Prop (P2' : HospitalParams) : Prop :=
  (∃ b1 b2C b2N b3, P2' = effectiveParams asymP2 50 b1 b2C b2N b3) ∧
  61 / 60 ≤ P2'.lam1 ∧ P2'.lam1 ≤ 51 / 50 ∧ 323 / 100 ≤ P2'.lam2 * P2'.pc ∧
  P2'.lam2 * P2'.pc ≤ 163 / 50 ∧ P2'.lam2 * (1 - P2'.pc) = 81 / 100 ∧ P2'.lam3 = 101 / 50

private lemma asymP2_phys {P2' : HospitalParams}
    (h : ∃ b1 b2C b2N b3, P2' = effectiveParams asymP2 50 b1 b2C b2N b3) :
    P2'.s1 = 4 / 5 ∧ P2'.s2 = 1 / 2 ∧ P2'.s3 = 1 / 4 ∧ P2'.p = 1 / 2 ∧
    P2'.d10 = 0 ∧ P2'.d12 = 1 / 2 ∧ P2'.d21 = 1 / 2 ∧ P2'.d23 = 0 ∧ P2'.d32 = 0 ∧
    P2'.d34 = 0 ∧ P2'.b1 = 0 ∧ P2'.b2 = 1 / 2 ∧ P2'.b3 = 0 ∧ P2'.sig1 = 1 ∧
    P2'.sig2 = 1 ∧ P2'.sig3 = 1 ∧ P2'.tauC = 8 ∧ P2'.tauN = 8 ∧ P2'.tauE3 = 4 / 5 := by
  rcases h with ⟨_, _, _, _, rfl⟩
  simp [HospitalParams.tauC_def, HospitalParams.tauN_def, HospitalParams.tauE3_def, asymP2]
  norm_num

private lemma asymP2_prop {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    AsymP2Prop (carryoverParams asymP1 asymP2 50 (asymP1State u)) := by
  have hv := asymP1_carryover_vals hu; dsimp only at hv
  exact ⟨⟨_, _, _, _, carryoverParams_def _ _ _ _⟩, by linarith only [hv.1, hu.2],
    by linarith only [hv.1, hu.1], by linarith only [hv.2.2.1, hu.2],
    by linarith only [hv.2.2.1, hu.1], by rw [hv.2.2.2.1]; norm_num, by rw [hv.2.2.2.2]; norm_num⟩

private lemma asym_b10a_formulas {P2' : HospitalParams} (hP2' : P2'.WellPosed)
    (hs : AsymP2Prop P2') :
    let v := basisVec P2' (5 / 2) .b10a; let sol2 := basisState P2' (5 / 2) .b10a
    v 0 = P2'.lam1 ∧ v 2 = 0 ∧ (33 - P2'.pc) * v 4 = 8 * (P2'.lam2 * P2'.pc) ∧
      v 5 = (2 / 3) * (P2'.lam2 * P2'.pc) + (1 / 3) * P2'.pc * v 4 ∧
      v 6 = (1 / 4) * (1 - P2'.pc) * v 4 ∧ v 3 = P2'.lam2 * (1 - P2'.pc) + (1 / 2) * v 6 ∧
      v 1 = 5 / 2 - v 0 - v 3 ∧ v 7 = P2'.lam3 - v 1 ∧
      Combination.IsFeasibleIn P2' (5 / 2) .c10 sol2 ∧
      objective P2' sol2 = (4 / 5) * v 4 + (1 / 2) * (v 5 + v 6) + (1 / 4) * v 7 ∧
      terminalPenalty asymP2 sol2 =
        (4 / 5) * v 4 + (1 / 2) * (v 5 + v 6) + (1 / 4) * (v 7 + (4 / 5) * v 1) := by
  intro v sol2
  obtain ⟨heff, hl1_lo, hl1_hi, hl2C_lo, hl2C_hi, hl2N, hl3⟩ := hs
  obtain ⟨hs1, hs2, hs3, _hp, hd10, hd12, hd21, hd23, hd32, hd34, hb1, hb2, hb3, hsig1, hsig2,
    hsig3, htauC, _htauN, htauE3⟩ := asymP2_phys heff
  have hv2 : v 2 = 0 :=
    basisVec_row6_eq_zero hP2' (5 / 2) (b := .b10a) (k := 2) (by rw [LinBasis.row6Coord_def])
  have he (i : Fin 8) : combEqLin P2' .c10 i v = combEqRhs P2' (5 / 2) .c10 i := by
    simpa [LinBasis.comb_def] using basisVec_combEqLin hP2' (5 / 2) .b10a i
  have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3; have h4 := he 4
  have h5 := he 5; have h7 := he 7
  rw [combEqLin_0, repoMulVec_vec_0] at h0; rw [combEqLin_1, repoMulVec_vec_1] at h1
  rw [combEqLin_2, repoMulVec_vec_2] at h2; rw [combEqLin_3, repoMulVec_vec_3] at h3
  rw [combEqLin_4] at h4; rw [combEqLin_5] at h5; rw [combEqLin_7] at h7
  simp only [Combination.isHpedFull_def, Combination.isCFull_def, Combination.isNFull_def,
    Bool.false_eq_true, ↓reduceIte, combEqRhs_0, combEqRhs_1, combEqRhs_2, combEqRhs_3,
    combEqRhs_4, combEqRhs_5, combEqRhs_7, hv2, hd10, hd12, hd21, hd23, hd32, hd34, hb1, hb2,
    hsig1, hsig2, hsig3, htauC] at h0 h1 h2 h3 h4 h5 h7
  have hv0 : v 0 = P2'.lam1 := by linarith only [h5]
  have hv6 : v 6 = (1 / 4) * (1 - P2'.pc) * v 4 := by linarith only [h2, h7]
  have hv5 : v 5 = (2 / 3) * (P2'.lam2 * P2'.pc) + (1 / 3) * P2'.pc * v 4 := by linarith only [h1]
  have hv3 : v 3 = P2'.lam2 * (1 - P2'.pc) + (1 / 2) * v 6 := by linarith only [h7]
  have hv1 : v 1 = 5 / 2 - v 0 - v 3 := by linarith only [h4]
  have hv7 : v 7 = P2'.lam3 - v 1 := by linarith only [h3]
  rw [hv0] at h0
  have hv4_eq : (33 - P2'.pc) * v 4 = 8 * (P2'.lam2 * P2'.pc) := by
    linear_combination 24 * h0 + 12 * hv5 + 12 * hv6
  have hpc0 := hP2'.pc_pos; have hpc1 := hP2'.pc_lt_one
  have hden_pos : 0 < 33 - P2'.pc := by linarith only [hpc1]
  have hv4_pos : 0 ≤ v 4 := nonneg_of_mul_nonneg_right (by linarith only [hv4_eq, hl2C_lo]) hden_pos
  have hv4_lt : v 4 < 1 :=
    (mul_lt_mul_iff_right₀ hden_pos).mp (by linarith only [hv4_eq, hl2C_hi, hpc1])
  have hv6_nn : 0 ≤ v 6 := by rw [hv6]; nlinarith only [hpc1, hv4_pos]
  have hv6_le : v 6 ≤ 1 / 4 := by rw [hv6]; nlinarith only [hpc0, hv4_pos, hv4_lt]
  have hv5_nn : 0 ≤ v 5 := by rw [hv5]; nlinarith only [hl2C_lo, hpc0, hv4_pos]
  have hv3_nn : 0 ≤ v 3 := by linarith only [hv3, hl2N, hv6_nn]
  have hv1_pos : 0 < v 1 := by linarith only [hv1, hv0, hl1_hi, hv3, hl2N, hv6_le]
  have hv1_lt : v 1 < P2'.lam3 := by linarith only [hv1, hv0, hl1_lo, hv3_nn, hl3]
  have hv7_nn : 0 ≤ v 7 := by linarith only [hv7, hv1_lt]
  have hpoly : v ∈ combPolytope P2' (5 / 2) .c10 := by
    refine mem_combPolytope_iff.mpr ⟨he, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        first | linarith only [hv0, hl1_lo] | exact hv1_pos.le | linarith only [hv2] |
          exact hv3_nn | exact hv4_pos | exact hv5_nn | exact hv6_nn | exact hv7_nn
    · fin_cases k <;> simp [combSlackLin_0, combSlackLin_1, combSlackLin_2, combSlackRhs_0,
        combSlackRhs_1, combSlackRhs_2, Combination.isHpedFull_def, Combination.isCFull_def,
        Combination.isNFull_def, hb2, hb3, hv2] <;> linarith only [hv1_lt, hl2C_lo, hv5_nn]
  have hfeas : Combination.IsFeasibleIn P2' (5 / 2) .c10 sol2 := by
    dsimp only [sol2]; rw [basisState_def, LinBasis.comb_def]
    exact (vecToState_isFeasibleIn hP2' (by simp) hpoly).1
  have hobj : objective P2' sol2 = (4 / 5) * v 4 + (1 / 2) * (v 5 + v 6) + (1 / 4) * v 7 := by
    rw [objective_def, hs1, hs2, hs3, hd10, hsig1, hsig2, hsig3]; simp only [sol2,
      basisState_def, vecToState_h1, vecToState_h2C, vecToState_h2N, vecToState_h3]; ring
  have hterm : terminalPenalty asymP2 sol2 =
      (4 / 5) * v 4 + (1 / 2) * (v 5 + v 6) + (1 / 4) * (v 7 + (4 / 5) * v 1) := by
    have hfd := (Combination.isFeasibleIn_def _ _ _ _).mp hfeas
    rw [Combination.inComb_def] at hfd; dsimp only at hfd
    have ha3 : sol2.aE3 < 1 := hfd.2.1.2.2.2
    rw [terminalPenalty_def, bufferS1_def, bufferS3_eq_of_aE3_lt_one ha3,
      ite_eq_right_iff.mpr fun h ↦ absurd h ha3.ne, hfd.1.qE1_full hfd.2.1.1,
      hfd.1.qC_cong hfd.2.2.1.2, hfd.1.qN_full hfd.2.2.2,
      hfd.1.qE23_s3_cong hfd.2.1.1 ha3, htauE3]
    simp only [asymP2, sol2, basisState_def, vecToState_h1, vecToState_h2C, vecToState_h2N,
      vecToState_h3, vecToState_muC, vecToState_muE23, htauC,
      show basisVec P2' (5 / 2) .b10a 2 = 0 from hv2]; ring
  exact ⟨hv0, hv2, hv4_eq, hv5, hv6, hv3, hv1, hv7, hfeas, hobj, hterm⟩

private lemma asym_caseA_alg (pc l1 l2C l2N l3 v4 v5 v6 v3 v1 v7 y1 y2C y2N y3 q1 mu1 mu23 muC
    muN DH SC : ℝ)
    (hv5 : v5 = (2 / 3) * l2C + (1 / 3) * pc * v4) (hv6 : v6 = (1 / 4) * (1 - pc) * v4)
    (hv3 : v3 = l2N + (1 / 2) * v6) (hv1 : v1 = 5 / 2 - l1 - v3) (hv7 : v7 = l3 - v1)
    (hdh2N : y2N - v6 = (1 / 4) * (1 - pc) * (y1 - v4))
    (hdh2C : y2C - v5 = (1 / 3) * pc * (y1 - v4) - (2 / 3) * muC)
    (hdh1 : (33 - pc) * (y1 - v4) = 24 * DH - 8 * muC) (hmuN : muN = l2N + (1 / 2) * y2N)
    (hmu1 : mu1 = l1 + 4 * muC - DH) (hmu23 : mu23 = 5 / 2 - SC - mu1 - muC - muN)
    (hy3 : y3 = l3 - mu23) :
    ((33 - pc) * (((4 / 5) * y1 + (1 / 2) * (y2C + y2N) + (1 / 4) * y3) -
        ((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * v7)) =
      DH * (pc / 2 + 147 / 10) + muC * (113 / 5 - pc) + SC * (33 / 4 - pc / 4)) ∧
    ((33 - pc) * ((((4 / 5) * y1 + (1 / 2) * (y2C + y2N) + (1 / 4) * y3) * 50 +
        ((4 / 5) * (y1 + q1) + (1 / 2) * (y2C + y2N + 8 * muC) + (1 / 4) * (y3 + (4 / 5) * mu23)))
        - (((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * v7) * 50 +
          ((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * (v7 + (4 / 5) * v1)))) =
      (33 - pc) * ((4 / 5) * q1) + DH * (259 * pc / 10 + 7557 / 10) +
        muC * (6259 / 5 - 271 * pc / 5) + SC * (8283 / 20 - 251 * pc / 20)) := by
  subst y3 mu23 mu1 muN v7 v1 v3 v6 v5; constructor
  · linear_combination (pc / 96 + 153 / 160) * hdh1 + ((33 - pc) / 2) * hdh2C +
      ((33 - pc) * (5 / 8)) * hdh2N
  · linear_combination (89 * pc / 160 + 7799 / 160) * hdh1 +
      (1683 / 2 - 51 * pc / 2) * hdh2C + (41943 / 40 - 1271 * pc / 40) * hdh2N

private lemma asym_caseB_alg (pc l1 l2C l2N l3 v4 v5 v6 v3 v1 v7 y1 y2C y2N y3 q1 mu1 mu23 muC
    muN DH SC : ℝ) (hv4 : (33 - pc) * v4 = 8 * l2C)
    (hv5 : v5 = (2 / 3) * l2C + (1 / 3) * pc * v4) (hv6 : v6 = (1 / 4) * (1 - pc) * v4)
    (hv3 : v3 = l2N + (1 / 2) * v6) (hv1 : v1 = 5 / 2 - l1 - v3) (hv7 : v7 = l3 - v1)
    (h2CN : y2C + y2N = (1 / 3) * y1 + (2 / 3) * (l2C + l2N - muC - muN))
    (hy1 : y1 = (3 * DH + l2C + l2N - muC - muN) / 4) (hmu1 : mu1 = l1 + 4 * muC + 4 * muN - DH)
    (hmu23 : mu23 = 5 / 2 - SC - mu1 - muC - muN) (hy3 : y3 = l3 - mu23) :
    ((33 - pc) * (((4 / 5) * y1 + (1 / 2) * (y2C + y2N) + (1 / 4) * y3) -
        ((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * v7)) =
      DH * (627 / 40 - 19 * pc / 40) + l2C * (13 / 40 - 13 * pc / 40) +
      l2N * (429 / 40 - 13 * pc / 40) + muC * (891 / 40 - 27 * pc / 40) +
      muN * (891 / 40 - 27 * pc / 40) + SC * (33 / 4 - pc / 4)) ∧
    ((33 - pc) * ((((4 / 5) * y1 + (1 / 2) * (y2C + y2N) + (1 / 4) * y3) * 50 +
        ((4 / 5) * (y1 + q1) + (1 / 2) * (y2C + y2N + 8 * muC + 8 * muN) +
          (1 / 4) * (y3 + (4 / 5) * mu23))) -
        (((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * v7) * 50 +
          ((4 / 5) * v4 + (1 / 2) * (v5 + v6) + (1 / 4) * (v7 + (4 / 5) * v1)))) =
      (33 - pc) * ((4 / 5) * q1) + DH * (32241 / 40 - 977 * pc / 40) +
      SC * (8283 / 20 - 251 * pc / 20) + l2C * (671 / 40 - 671 * pc / 40) +
      l2N * (22143 / 40 - 671 * pc / 40) + muC * (49401 / 40 - 1497 * pc / 40) +
      muN * (49401 / 40 - 1497 * pc / 40)) := by
  subst y3 mu23 mu1 y1 v7 v1 v3 v6 v5; rw [h2CN]; constructor
  · linear_combination -((459 + 5 * pc) / 480) * hv4
  · linear_combination -(89 * pc / 160 + 7799 / 160) * hv4

private lemma asym_b10a_opt_of_spec {P2' : HospitalParams} (hP2' : P2'.WellPosed)
    (hs : AsymP2Prop P2') :
    let sol2 := basisState P2' (5 / 2) .b10a
    Combination.IsFeasibleIn P2' (5 / 2) .c10 sol2 ∧ IsOptimal P2' (5 / 2) sol2 ∧
      ∀ y : FluidState, IsFeasible P2' (5 / 2) y →
        objective P2' sol2 * 50 + terminalPenalty asymP2 sol2 ≤
          objective P2' y * 50 + terminalPenalty asymP2 y := by
  intro sol2
  have ⟨heff, hl1_lo, _hl1_hi, hl2C_lo, _hl2C_hi, hl2N, hl3⟩ := hs
  obtain ⟨hs1, hs2, hs3, hp, hd10, hd12, hd21, hd23, hd32, hd34, hb1, hb2, hb3, hsig1, hsig2,
    hsig3, htauC, htauN, htauE3⟩ := asymP2_phys heff
  obtain ⟨hv0, _, hv4_eq, hv5, hv6, hv3, hv1, hv7, hfeas, hsol_obj, hsol_term⟩ :=
    asym_b10a_formulas hP2' hs
  have hpc0 := hP2'.pc_pos; have hpc1 := hP2'.pc_lt_one
  have hden_pos : 0 < 33 - P2'.pc := by linarith only [hpc1]
  have hpc1' : 0 ≤ 1 - P2'.pc := sub_nonneg.mpr hpc1.le
  have hboth (y : FluidState) (hy : IsFeasible P2' (5 / 2) y) :
      objective P2' sol2 ≤ objective P2' y ∧
      objective P2' sol2 * 50 + terminalPenalty asymP2 sol2 ≤
        objective P2' y * 50 + terminalPenalty asymP2 y := by
    have hcap := hy.cap_le; rw [FluidState.totalCap_def] at hcap
    have ha3 : y.aE3 < 1 := by_contra fun hge ↦ by
      have ha3e : y.aE3 = 1 := le_antisymm hy.aE3_mem.2 (not_lt.mp hge)
      have ha1e : y.aE1 = 1 := le_antisymm hy.aE1_mem.2 (ha3e ▸ hy.aE_order.2)
      have hHP := hy.flowHP; have hLP := hy.flowLP; have hs2f := s2LPFlow_nonneg hP2' hy
      rw [flowHPEq_def, ha1e, mul_one] at hHP; rw [flowLPEq_def, ha3e, mul_one] at hLP
      rw [s2LPFlow_def, s2CovidLPFlow_def, s2NonCovidLPFlow_def] at hs2f
      linarith only [hHP, hLP, hs2f, hcap, hl1_lo, hl3, hy.mu_nonneg.2.2.1, hy.mu_nonneg.2.2.2,
        mul_nonneg (add_nonneg hy.q_nonneg.2.2.1 hy.q_nonneg.2.2.2) hP2'.d21_nonneg,
        mul_nonneg hP2'.b1_nonneg hy.h_nonneg.1, mul_nonneg hP2'.b3_nonneg hy.h_nonneg.2.2.2]
    have ha2 : y.aE2 = 0 := hy.lped_prio_aE ha3
    have haC : y.aC < 1 := by_contra fun hge ↦ by
      have hC := hy.flowC
      rw [flowCEq_def, le_antisymm hy.aC_mem.2 (not_lt.mp hge), ha2, sub_zero, mul_one,
        one_mul] at hC
      linarith only [hC, hcap, hl2C_lo, hy.mu_nonneg.1, hy.mu_nonneg.2.1, hy.mu_nonneg.2.2.2,
        mul_nonneg hP2'.b2_nonneg hy.h_nonneg.2.1]
    have hqC : y.qC = 8 * y.muC := by rw [hy.qC_cong haC, htauC]; ring
    have hq23 : y.qE23 = (4 / 5) * y.muE23 := by
      rcases eq_or_lt_of_le hy.aE1_mem.2 with ha1 | ha1
      · rw [hy.qE23_s3_cong ha1 ha3, htauE3]; ring
      · rw [hy.hped_prio_mu ha1, hy.qE23_hped_cong ha1, mul_zero]
    have hy_h3 : y.h3 = P2'.lam3 - y.muE23 := by
      have hLP := hy.flowLP; have h3 := hy.flowH3
      rw [flowLPEq_def, ha2] at hLP; rw [flowH3Eq_def] at h3
      simp only [hd23, hd32, hd34, hb3, hsig3, mul_zero, add_zero] at hLP h3
      linear_combination -(hLP + h3)
    have hHP := hy.flowHP; have hH1 := hy.flowH1; have hH2C := hy.flowH2C; have hC := hy.flowC
    rw [flowHPEq_def, hqC, hd21, hb1] at hHP
    rw [flowH1Eq_def, hqC, hd10, hd12, hd21, hb1, hsig1] at hH1
    rw [flowH2CEq_def, ha2] at hH2C; rw [flowCEq_def, ha2] at hC
    have h2C_eq : -(1 / 2) * P2'.pc * y.h1 + (3 / 2) * y.h2C = P2'.lam2 * P2'.pc - y.muC := by
      simp only [hd12, hd21, hd23, hd32, hb2, hsig2, hp, sub_zero, mul_zero, mul_one] at hH2C hC
      linarith only [hH2C, hC]
    set DH := P2'.lam1 + 4 * y.muC + (1 / 2) * y.qN - y.muE1
    set SC := 5 / 2 - (y.muE1 + y.muE23 + y.muC + y.muN)
    have hDH : 0 ≤ DH := by
      have hmul := mul_nonneg (by linarith only [hy.q_nonneg.2.2.2, hy.mu_nonneg.2.2.1,
        hl1_lo] : 0 ≤ P2'.lam1 + 4 * y.muC + (1 / 2) * y.qN) (sub_nonneg.mpr hy.aE1_mem.2)
      dsimp [DH]; linarith only [hHP, hmul]
    have hSC : 0 ≤ SC := sub_nonneg.mpr hcap
    have hH1_eq : (3 / 2) * y.h1 - (1 / 2) * y.h2C - (1 / 2) * y.h2N = DH := by
      dsimp [DH]; linarith only [hH1, hHP]
    have hy_obj : objective P2' y = (4 / 5) * y.h1 + (1 / 2) * (y.h2C + y.h2N) + (1 / 4) * y.h3 :=
      by rw [objective_def, hs1, hs2, hs3, hd10, hsig1, hsig2, hsig3]; ring
    have hy_term : terminalPenalty asymP2 y = (4 / 5) * (y.h1 + y.qE1) +
        (1 / 2) * (y.h2C + y.h2N + y.qC + y.qN) + (1 / 4) * (y.h3 + y.qE23) := by
      rw [terminalPenalty_def, bufferS1_def, bufferS3_eq_of_aE3_lt_one ha3]
      simp only [ha3.ne, ↓reduceIte, asymP2]; ring
    have nn {a b : ℝ} (h : 0 ≤ (33 - P2'.pc) * (a - b)) : b ≤ a :=
      sub_nonneg.mp (nonneg_of_mul_nonneg_right h hden_pos)
    have mpc {x : ℝ} (hx : 0 ≤ x) := mul_nonneg hx hpc1'
    have hq1m := mul_nonneg hden_pos.le hy.q_nonneg.1
    rcases eq_or_lt_of_le hy.aN_mem.2 with haN | haN
    · have hqN : y.qN = 0 := hy.qN_full haN
      have hH2N := hy.flowH2N; have hN := hy.flowN
      rw [flowH2NEq_def, ha2, haN] at hH2N; rw [flowNEq_def, ha2, haN] at hN
      have h2N_eq : -(1 / 2) * (1 - P2'.pc) * y.h1 + 2 * y.h2N = 0 := by
        simp only [hd12, hd21, hd23, hd32, hb2, hsig2, sub_self, mul_zero, zero_add] at hH2N
        linarith only [hH2N]
      have hmuN_eq : y.muN = P2'.lam2 * (1 - P2'.pc) + (1 / 2) * y.h2N := by
        simp only [hp, hb2, one_mul, sub_zero] at hN; linarith only [hN]
      set v := basisVec P2' (5 / 2) .b10a
      have h_dh2N : y.h2N - v 6 = (1 / 4) * (1 - P2'.pc) * (y.h1 - v 4) := by
        linarith only [hv6, h2N_eq]
      have h_dh2C : y.h2C - v 5 = (1 / 3) * P2'.pc * (y.h1 - v 4) - (2 / 3) * y.muC := by
        linarith only [hv5, h2C_eq]
      have h_dh1 : (33 - P2'.pc) * (y.h1 - v 4) = 24 * DH - 8 * y.muC := by
        have h0' : (3 / 2) * v 4 - (1 / 2) * v 5 - (1 / 2) * v 6 = 0 := by
          rw [hv5, hv6]; linear_combination (1 / 24) * hv4_eq
        linear_combination 24 * hH1_eq - 24 * h0' + 12 * h_dh2C + 12 * h_dh2N
      have hid := asym_caseA_alg _ _ _ _ _ _ _ _ _ _ _ y.h1 y.h2C y.h2N y.h3 y.qE1 y.muE1
        y.muE23 y.muC y.muN DH SC hv5 hv6 hv3 (hv0 ▸ hv1) hv7 h_dh2N h_dh2C h_dh1 hmuN_eq
        (by dsimp [DH]; rw [hqN]; ring) (by dsimp [SC]; ring) hy_h3
      rw [hqC, hqN, add_zero, hq23] at hy_term
      rw [← hy_obj, ← hsol_obj, ← hy_term, ← hsol_term] at hid
      refine ⟨nn ?_, nn ?_⟩ <;> linarith only [hid.1, hid.2, hq1m, mul_nonneg hDH hpc0.le,
        mpc hy.mu_nonneg.2.2.1, mpc hSC, hDH, hy.mu_nonneg.2.2.1, hSC]
    · have hqN : y.qN = 8 * y.muN := by rw [hy.qN_cong haN, htauN]; ring
      have hH2N := hy.flowH2N; have hN := hy.flowN
      rw [flowH2NEq_def, ha2] at hH2N; rw [flowNEq_def, ha2] at hN
      have h2N_eq : -(1 / 2) * (1 - P2'.pc) * y.h1 + (3 / 2) * y.h2N =
          P2'.lam2 * (1 - P2'.pc) - y.muN := by
        simp only [hd12, hd21, hd23, hd32, hb2, hsig2, hp, sub_zero, mul_zero, mul_one] at hH2N hN
        linarith only [hH2N, hN]
      have hy_sum2 : y.h2C + y.h2N = (1 / 3) * y.h1 + (2 / 3) *
          (P2'.lam2 * P2'.pc + P2'.lam2 * (1 - P2'.pc) - y.muC - y.muN) := by
        linear_combination (2 / 3) * h2C_eq + (2 / 3) * h2N_eq
      have hy_h1 : y.h1 =
          (3 * DH + P2'.lam2 * P2'.pc + P2'.lam2 * (1 - P2'.pc) - y.muC - y.muN) / 4 := by
        linear_combination (3 / 4) * hH1_eq + (3 / 8) * hy_sum2
      have hid := asym_caseB_alg _ _ _ _ _ _ _ _ _ _ _ y.h1 y.h2C y.h2N y.h3 y.qE1 y.muE1
        y.muE23 y.muC y.muN DH SC hv4_eq hv5 hv6 hv3 (hv0 ▸ hv1) hv7 hy_sum2 hy_h1
        (by dsimp [DH]; rw [hqN]; ring) (by dsimp [SC]; ring) hy_h3
      rw [hqC, hqN, hq23] at hy_term; rw [← hy_obj, ← hsol_obj, ← hy_term, ← hsol_term] at hid
      have hl2N_nn : 0 ≤ P2'.lam2 * (1 - P2'.pc) := by linarith only [hl2N]
      have hl2C_nn : 0 ≤ P2'.lam2 * P2'.pc := by linarith only [hl2C_lo]
      refine ⟨nn ?_, nn ?_⟩ <;> linarith only [hid.1, hid.2, hq1m, mpc hDH, mpc hl2C_nn,
        mpc hl2N_nn, mpc hy.mu_nonneg.2.2.1, mpc hy.mu_nonneg.2.2.2, mpc hSC, hDH, hl2N_nn,
        hy.mu_nonneg.2.2.1, hy.mu_nonneg.2.2.2, hSC]
  exact ⟨hfeas, ⟨hfeas.1, fun y hy ↦ (hboth y hy).1⟩, fun y hy ↦ (hboth y hy).2⟩

private lemma asym_exact_vals :
    let sol (u : ℝ) := basisState (carryoverParams asymP1 asymP2 50 (asymP1State u)) (5 / 2) .b10a
    let P2' (u : ℝ) := carryoverParams asymP1 asymP2 50 (asymP1State u)
    (P2' 0).pc ≠ (P2' (1 / 2)).pc ∧ objective (P2' 0) (sol 0) = 57804881 / 26210000 ∧
    objective (P2' (1 / 4)) (sol (1 / 4)) = 7821437 / 3561000 ∧
    objective (P2' (1 / 2)) (sol (1 / 2)) = 170733793 / 78054000 ∧
    twoPeriodObj asymP1 asymP2 1 50 (asymP1State 0) (sol 0) = (2977665447 / 26210000) / 51 ∧
    twoPeriodObj asymP1 asymP2 1 50 (asymP1State (1 / 4)) (sol (1 / 4)) =
      (805391497 / 7122000) / 51 ∧
    twoPeriodObj asymP1 asymP2 1 50 (asymP1State (1 / 2)) (sol (1 / 2)) =
      (8785918009 / 78054000) / 51 := by
  have eval_at (u l1v l2Cv pcv obj2v tpv : ℝ) (hnum : u ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      1 + (1 - u / 3) / 50 = l1v ∧ 16 / 5 + (3 - 3 * u) / 50 = l2Cv ∧
      (l2Cv + 81 / 100) * pcv = l2Cv ∧ l2Cv + 81 / 100 ≠ 0 ∧ 33 - pcv ≠ 0 ∧
      ((4 / 5) * (8 * l2Cv / (33 - pcv)) + (1 / 2) * ((2 / 3) * l2Cv +
        (1 / 3) * pcv * (8 * l2Cv / (33 - pcv)) + (1 / 4) * (1 - pcv) * (8 * l2Cv / (33 - pcv))) +
        (1 / 4) * (101 / 50 - (5 / 2 - l1v - (81 / 100 +
          (1 / 2) * ((1 / 4) * (1 - pcv) * (8 * l2Cv / (33 - pcv))))))) = obj2v ∧
      ((1 - u / 4) * 1 + obj2v * 50 + (obj2v + (1 / 5) * (5 / 2 - l1v - (81 / 100 +
        (1 / 2) * ((1 / 4) * (1 - pcv) * (8 * l2Cv / (33 - pcv))))))) / 51 = tpv) :
      let P2' := carryoverParams asymP1 asymP2 50 (asymP1State u)
      let sol2 := basisState P2' (5 / 2) .b10a
      P2'.pc = pcv ∧ objective P2' sol2 = obj2v ∧
        twoPeriodObj asymP1 asymP2 1 50 (asymP1State u) sol2 = tpv := by
    intro P2' sol2; rcases hnum with ⟨hu, hl1, hl2C, hpc_eq, hl2_ne, hden, h2, htp⟩
    have hv := asymP1_carryover_vals hu; dsimp only at hv
    have hl1' := hv.1.trans hl1; have hl2C' := hv.2.2.1.trans hl2C
    have hl2' : P2'.lam2 = l2Cv + 81 / 100 := by rw [hv.2.1, ← hl2C]; ring
    have hl2N' : P2'.lam2 * (1 - P2'.pc) = 81 / 100 := by rw [hv.2.2.2.1]; norm_num
    have hl3' : P2'.lam3 = 101 / 50 := by rw [hv.2.2.2.2]; norm_num
    have hpc : P2'.pc = pcv := mul_left_cancel₀ (hl2'.symm ▸ hl2_ne) (by rw [hl2C', hl2', hpc_eq])
    obtain ⟨hv0, _, hv4_eq, hv5, hv6, hv3, hv1, hv7, _, hobj, hterm⟩ := asym_b10a_formulas
      (carryoverParams_wellPosed asymP1_wellPosed asymP2_wellPosed
        ((Combination.isFeasibleIn_def _ _ _ _).mp (asymP1State_isFeasibleIn hu).1).1 (by norm_num))
      (asymP2_prop hu)
    have hv4 : basisVec P2' (5 / 2) .b10a 4 = 8 * l2Cv / (33 - pcv) := by
      dsimp only [P2'] at hpc hl2C' hv4_eq ⊢; rw [← hpc, ← hl2C', ← hv4_eq]; field_simp [hpc ▸ hden]
    have hobj2 : objective P2' sol2 = obj2v := by
      rw [hobj, hv7, hv1, hv0, hv3, hv5, hv6, hv4, hl1', hl2C', hl2N', hl3', hpc]; exact h2
    have hterm2 : terminalPenalty asymP2 sol2 = obj2v + (1 / 5) * (5 / 2 - l1v - (81 / 100 +
        (1 / 2) * ((1 / 4) * (1 - pcv) * (8 * l2Cv / (33 - pcv))))) := by
      rw [← hobj2, hobj, hterm, hv1, hv0, hv3, hv6, hv4, hl1', hl2N', hpc]; ring
    have hobj1' : objective asymP1 (asymP1State u) = 1 - u / 4 := by
      simp only [objective_def, asymP1, asymP1State, vecToState_h1, vecToState_h2C,
        vecToState_h2N, vecToState_h3, asymP1Vec, Matrix.cons_val]; ring
    refine ⟨hpc, hobj2, ?_⟩
    rw [twoPeriodObj_eq_of_pos (by norm_num : (0 : ℝ) < 1 + 50), twoPeriodUnnormObj_def,
      hobj1', hobj2, hterm2, show (1 + 50 : ℝ) = 51 by norm_num]; exact htp
  have h0 := eval_at 0 (51 / 50) (163 / 50) (326 / 407) (57804881 / 26210000)
    ((2977665447 / 26210000) / 51) (by norm_num)
  have hm := eval_at (1 / 4) (611 / 600) (649 / 200) (649 / 811) (7821437 / 3561000)
    ((805391497 / 7122000) / 51) (by norm_num)
  have h1 := eval_at (1 / 2) (61 / 60) (323 / 100) (323 / 404) (170733793 / 78054000)
    ((8785918009 / 78054000) / 51) (by norm_num)
  exact ⟨by rw [h0.1, h1.1]; norm_num, h0.2.1, hm.2.1, h1.2.1, h0.2.2, hm.2.2, h1.2.2⟩

/-- **Counterexample to unstated symmetry assumption in `lem: linearperiod1`**:
when `P2.d12 > 0` and `pc_eff` varies across a Combination-`16` Period-1 segment, `.b10a` stays
Period-2 optimal yet both Period-2 and `twoPeriodObj` objectives are strictly nonlinear. -/
theorem lem_linearperiod1_asymmetric_nonlinear :
    asymP1.WellPosed ∧ asymP2.WellPosed ∧ 0 < asymP2.d12 ∧
    (∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      Combination.IsFeasibleIn asymP1 (1 / 2) .c16 (asymP1State u) ∧
      decisionVec (asymP1State u) =
        AffineMap.lineMap (decisionVec (asymP1State 0)) (decisionVec (asymP1State (1 / 2)))
          (2 * u) ∧
      let P2' := carryoverParams asymP1 asymP2 50 (asymP1State u)
      let sol2 := basisState P2' (5 / 2) .b10a
      Combination.IsFeasibleIn P2' (5 / 2) .c10 sol2 ∧ IsOptimal P2' (5 / 2) sol2 ∧
      ∀ y2 : FluidState, IsFeasible P2' (5 / 2) y2 →
        twoPeriodObj asymP1 asymP2 1 50 (asymP1State u) sol2 ≤
          twoPeriodObj asymP1 asymP2 1 50 (asymP1State u) y2) ∧
    (carryoverParams asymP1 asymP2 50 (asymP1State 0)).pc ≠
      (carryoverParams asymP1 asymP2 50 (asymP1State (1 / 2))).pc ∧
    (¬ ∃ L : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      let P2' := carryoverParams asymP1 asymP2 50 (asymP1State u)
      objective P2' (basisState P2' (5 / 2) .b10a) = L (decisionVec (asymP1State u))) ∧
    (¬ ∃ L : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
      let P2' := carryoverParams asymP1 asymP2 50 (asymP1State u)
      twoPeriodObj asymP1 asymP2 1 50 (asymP1State u) (basisState P2' (5 / 2) .b10a) =
        L (decisionVec (asymP1State u))) := by
  have hev := asym_exact_vals; dsimp only at hev
  have hline (u : ℝ) : decisionVec (asymP1State u) = AffineMap.lineMap
      (decisionVec (asymP1State 0)) (decisionVec (asymP1State (1 / 2))) (2 * u) := by
    simp only [decisionVec_eq_stateToVec, asymP1State, stateToVec_vecToState]
    exact asymP1Vec_lineMap u
  have hnot_aff (f : ℝ → ℝ) (hf : ¬ f (1 / 4) = (1 - (1 / 2 : ℝ)) * f 0 + (1 / 2 : ℝ) * f (1 / 2)) :
      ¬ ∃ L : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ, ∀ u ∈ Set.Icc (0 : ℝ) (1 / 2),
        f u = L (decisionVec (asymP1State u)) := by
    rintro ⟨L, hL⟩
    have hmid : decisionVec (asymP1State (1 / 4)) = AffineMap.lineMap
        (decisionVec (asymP1State 0)) (decisionVec (asymP1State (1 / 2))) (1 / 2 : ℝ) := by
      rw [hline (1 / 4), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    have hLmid := congrArg L hmid
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
      ← hL 0 (by norm_num), ← hL (1 / 4) (by norm_num), ← hL (1 / 2) (by norm_num)] at hLmid
    exact hf hLmid
  refine ⟨asymP1_wellPosed, asymP2_wellPosed, by norm_num [asymP2], fun u hu ↦ ?_, hev.1, ?_, ?_⟩
  · have hopt := asym_b10a_opt_of_spec (carryoverParams_wellPosed asymP1_wellPosed asymP2_wellPosed
      ((Combination.isFeasibleIn_def _ _ _ _).mp (asymP1State_isFeasibleIn hu).1).1 (by norm_num))
      (asymP2_prop hu)
    dsimp only at hopt
    refine ⟨(asymP1State_isFeasibleIn hu).1, hline u, hopt.1, hopt.2.1, fun y2 hy2 ↦ ?_⟩
    simp only [twoPeriodObj_eq_of_pos (by norm_num : (0 : ℝ) < 1 + 50),
      twoPeriodUnnormObj_def, add_assoc]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (hopt.2.2 y2 hy2)) (by norm_num)
  · exact hnot_aff _ (by rw [hev.2.1, hev.2.2.1, hev.2.2.2.1]; norm_num)
  · exact hnot_aff _ (by rw [hev.2.2.2.2.1, hev.2.2.2.2.2.1, hev.2.2.2.2.2.2]; norm_num)

/-! ## Section 3: Candidate Optimal Period-1 Solutions (`lem: candidateoptsolnspd1`) -/

private lemma affineMap_apply_eq {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (x : Fin n → ℝ) :
    g x = g.linear x + g 0 := by simpa [vadd_eq_add] using g.map_vadd 0 x

private lemma affineMap_apply_sum_eq_one {ι : Type*} {n : ℕ} (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    {s : Finset ι} {w : ι → ℝ} (f : ι → Fin n → ℝ) (hw : ∑ i ∈ s, w i = 1) :
    g (∑ i ∈ s, w i • f i) = ∑ i ∈ s, w i * g (f i) := by
  rw [affineMap_apply_eq g, map_sum]; simp_rw [map_smul, smul_eq_mul]
  rw [← one_mul (g 0), ← hw, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_add, ← affineMap_apply_eq]

private lemma finset_elim_sum {n : ℕ} {M : Type} [AddCommMonoid M] [Module ℝ M]
    (T : Finset (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → M)
    {p z_rm z_kp : Fin n → ℝ} {wp rem : ℝ} (hrmT : z_rm ∈ T) (hkpT : z_kp ∈ T)
    (hne : z_rm ≠ z_kp) (hw : wp • f p + rem • f z_kp = w z_rm • f z_rm + w z_kp • f z_kp) :
    let base := T.erase z_rm; let wk : (Fin n → ℝ) → ℝ := fun x ↦ if x = z_kp then rem else w x
    let w1 : (Fin n → ℝ) → ℝ := fun x ↦ (if x = p then wp else 0) + (if x ∈ base then wk x else 0)
    ∑ x ∈ insert p base, w1 x • f x = ∑ x ∈ T, w x • f x := by
  intro base wk w1; have hkp_base : z_kp ∈ base := Finset.mem_erase.mpr ⟨hne.symm, hkpT⟩
  have hsum0 : ∑ x ∈ insert p base, w1 x • f x = wp • f p + ∑ x ∈ base, wk x • f x := by
    simp_rw [w1, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq_of_mem' (insert p base) p _ (Finset.mem_insert_self p base),
      ← Finset.sum_filter]
    congr 1; refine Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have h1 : ∑ x ∈ base, wk x • f x = rem • f z_kp + ∑ x ∈ base.erase z_kp, w x • f x := by
    rw [← Finset.add_sum_erase base (fun x ↦ wk x • f x) hkp_base]
    exact congr_arg₂ (· + ·) (by simp [wk])
      (Finset.sum_congr rfl fun x hx ↦ by simp [wk, (Finset.mem_erase.mp hx).1])
  have h2 : ∑ x ∈ T, w x • f x =
      w z_rm • f z_rm + w z_kp • f z_kp + ∑ x ∈ base.erase z_kp, w x • f x := by
    rw [← Finset.add_sum_erase T (fun x ↦ w x • f x) hrmT,
      ← Finset.add_sum_erase base (fun x ↦ w x • f x) hkp_base, add_assoc]
  rw [hsum0, h1, ← add_assoc, hw, h2]

private lemma sum_filter_pos_smul {ι M : Type*} [AddCommMonoid M] [Module ℝ M] (s : Finset ι)
    {w : ι → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) (f : ι → M) :
    ∑ x ∈ s.filter (fun x ↦ 0 < w x), w x • f x = ∑ x ∈ s, w x • f x := by
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x hx ↦ ?_
  split_ifs with h <;> [rfl; rw [le_antisymm (not_lt.mp h) (hw x hx), zero_smul]]

private lemma halfspace_elim {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ) {v : Fin n → ℝ} (hrv : r ≤ g v) :
    ∀ m : ℕ, ∀ (T : Finset (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ),
      (T.filter (fun e ↦ g e < r)).card + (T.filter (fun e ↦ r < g e)).card ≤ m →
      (∀ e ∈ T, 0 < w e) → ∑ e ∈ T, w e = 1 → ∑ e ∈ T, w e • e = v → (∀ e ∈ T, e ∈ K) →
      (∀ e ∈ T, g e < r → e ∈ Set.extremePoints ℝ K) →
      (∀ e ∈ T, r ≤ g e → e ∈ Set.extremePoints ℝ K ∨
        (g e = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w' ∈ Set.extremePoints ℝ K,
          g u < r ∧ r < g w' ∧ e ∈ openSegment ℝ u w')) →
      ∃ (T' : Finset (Fin n → ℝ)) (w' : (Fin n → ℝ) → ℝ),
        (∀ e ∈ T', 0 < w' e) ∧ ∑ e ∈ T', w' e = 1 ∧ ∑ e ∈ T', w' e • e = v ∧
        (∀ e ∈ T', e ∈ K ∧ r ≤ g e) ∧
        ∀ e ∈ T', e ∈ Set.extremePoints ℝ K ∨
          (g e = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w0 ∈ Set.extremePoints ℝ K,
            g u < r ∧ r < g w0 ∧ e ∈ openSegment ℝ u w0) := by
  intro m; induction m with
  | zero =>
    intro T w _ hw_pos hsum hvec hK_T _ hge_T
    have hge (e : Fin n → ℝ) (he : e ∈ T) : r ≤ g e := not_lt.mp fun hlt ↦ by
      have : 0 < (T.filter (fun e ↦ g e < r)).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hlt⟩⟩; omega
    exact ⟨T, w, hw_pos, hsum, hvec, fun e he ↦ ⟨hK_T e he, hge e he⟩,
      fun e he ↦ hge_T e he (hge e he)⟩
  | succ m ih =>
    intro T w hm hw_pos hsum hvec hK_T hlt_T hge_T
    by_cases hneg : (T.filter (fun e ↦ g e < r)).Nonempty
    · obtain ⟨u, hu⟩ := hneg; obtain ⟨huT, hgu⟩ := Finset.mem_filter.mp hu
      have hpos : (T.filter (fun e ↦ r < g e)).Nonempty := by
        by_contra hemp
        have hle (e : Fin n → ℝ) (he : e ∈ T) : g e ≤ r :=
          not_lt.mp fun hlt ↦ hemp ⟨e, Finset.mem_filter.mpr ⟨he, hlt⟩⟩
        have h0a := mul_neg_of_pos_of_neg (hw_pos u huT) (sub_neg.mpr hgu)
        have h0b := Finset.sum_nonpos fun e (he : e ∈ T.erase u) ↦ mul_nonpos_of_nonneg_of_nonpos
          (hw_pos e (Finset.mem_of_mem_erase he)).le
          (sub_nonpos.mpr (hle e (Finset.mem_of_mem_erase he)))
        have hgv : ∑ e ∈ T, w e * (g e - r) = g v - r := by
          rw [← hvec, affineMap_apply_sum_eq_one g _ hsum]
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
        rw [← Finset.add_sum_erase T (fun e ↦ w e * (g e - r)) huT] at hgv
        linarith only [hrv, hgv, h0a, h0b]
      obtain ⟨z, hz⟩ := hpos; obtain ⟨hzT, hgz⟩ := Finset.mem_filter.mp hz
      have huz : u ≠ z := fun h ↦ by subst h; linarith only [hgu, hgz]
      have huE := hlt_T u huT hgu
      have hzE := (hge_T z hzT hgz.le).resolve_right fun h ↦ by linarith only [h.1, hgz]
      have hdiff : 0 < g z - g u := by linarith only [hgu, hgz]
      let p : Fin n → ℝ := ((g z - r) / (g z - g u)) • u + ((r - g u) / (g z - g u)) • z
      have hp_lin : (g z - g u) • p = (g z - r) • u + (r - g u) • z := by
        dsimp [p]; rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hdiff.ne', mul_div_cancel₀ _ hdiff.ne']
      have hp_seg : p ∈ openSegment ℝ u z := ⟨_, _, div_pos (by linarith only [hgz]) hdiff,
        div_pos (by linarith only [hgu]) hdiff, by field_simp [hdiff.ne']; ring, rfl⟩
      have hpK : p ∈ K := hK.openSegment_subset (hK_T u huT) (hK_T z hzT) hp_seg
      have hgp : g p = r := by
        rw [affineMap_apply_eq g p]; dsimp [p]; rw [map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul, show g.linear u = g u - g 0 by linarith [affineMap_apply_eq g u],
          show g.linear z = g z - g 0 by linarith [affineMap_apply_eq g z]]
        field_simp [hdiff.ne']; ring
      have hstep (z_rm z_kp : Fin n → ℝ) (wp rem : ℝ) (hrmT : z_rm ∈ T) (hkpT : z_kp ∈ T)
          (hne : z_rm ≠ z_kp) (hwp : 0 < wp) (hrem : 0 ≤ rem) (hw_sum : wp + rem = w z_rm + w z_kp)
          (hw_vec : wp • p + rem • z_kp = w z_rm • z_rm + w z_kp • z_kp)
          (hrm_bad : g z_rm < r ∨ r < g z_rm) := by
        let base := T.erase z_rm; let T0 := insert p base
        let wk : (Fin n → ℝ) → ℝ := fun x ↦ if x = z_kp then rem else w x
        let w1 : (Fin n → ℝ) → ℝ :=
          fun x ↦ (if x = p then wp else 0) + (if x ∈ base then wk x else 0)
        have hw1_nn : ∀ x ∈ T0, 0 ≤ w1 x := fun x _ ↦ add_nonneg
          (by split_ifs; exacts [hwp.le, le_rfl]) (by
            split_ifs with hxb <;> [dsimp [wk]; exact le_rfl]
            split_ifs; exacts [hrem, (hw_pos x (Finset.mem_of_mem_erase hxb)).le])
        have hsum0 : ∑ x ∈ T0, w1 x = 1 := by
          simpa only [smul_eq_mul, mul_one] using (finset_elim_sum T w (fun _ ↦ (1 : ℝ)) (p := p)
            hrmT hkpT hne (by simpa [smul_eq_mul, mul_one] using hw_sum)).trans
            (by simpa using hsum)
        have hvec0 : ∑ x ∈ T0, w1 x • x = v :=
          (finset_elim_sum T w id hrmT hkpT hne hw_vec).trans hvec
        let T' := T0.filter (fun x ↦ 0 < w1 x)
        have hsub (Q : (Fin n → ℝ) → Prop) [DecidablePred Q] (hpQ : ¬ Q p) :
            T'.filter Q ⊆ T.filter Q := fun e he ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
            with rfl | heb
          exacts [absurd (Finset.mem_filter.mp he).2 hpQ,
            Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase heb, (Finset.mem_filter.mp he).2⟩]
        have hrm_not : z_rm ∉ T' := fun h ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl | heb
          exacts [by rcases hrm_bad with h1 | h1 <;> linarith only [hgp, h1],
            (Finset.mem_erase.mp heb).1 rfl]
        have hcard :
            (T'.filter (fun e ↦ g e < r)).card + (T'.filter (fun e ↦ r < g e)).card ≤ m := by
          have hlt {Q : (Fin n → ℝ) → Prop} [DecidablePred Q] (hpQ : ¬ Q p) (hrmQ : Q z_rm) :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub Q hpQ, fun heq ↦ hrm_not
              (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨hrmT, hrmQ⟩)).1⟩)
          rcases hrm_bad with h1 | h1
          · have := hlt (Q := fun e ↦ g e < r) (by linarith only [hgp]) h1
            have := Finset.card_le_card (hsub (fun e ↦ r < g e) (by linarith only [hgp])); omega
          · have := hlt (Q := fun e ↦ r < g e) (by linarith only [hgp]) h1
            have := Finset.card_le_card (hsub (fun e ↦ g e < r) (by linarith only [hgp])); omega
        have mem_T' {e : Fin n → ℝ} (he : e ∈ T') : e = p ∨ e ∈ T :=
          (Finset.mem_insert.mp (Finset.mem_filter.mp he).1).imp id Finset.mem_of_mem_erase
        exact ih T' w1 hcard (fun e he ↦ (Finset.mem_filter.mp he).2)
          (by simpa only [smul_eq_mul, mul_one] using
            (sum_filter_pos_smul T0 hw1_nn (fun _ ↦ (1 : ℝ))).trans (by simpa using hsum0))
          ((sum_filter_pos_smul T0 hw1_nn id).trans hvec0)
          (fun e he ↦ (mem_T' he).elim (· ▸ hpK) (hK_T e))
          (fun e he hlt ↦ (mem_T' he).elim
            (fun h ↦ False.elim (by subst h; linarith only [hgp, hlt])) (fun ht ↦ hlt_T e ht hlt))
          (fun e he hge ↦ (mem_T' he).elim
            (· ▸ Or.inr ⟨hgp, u, huE, z, hzE, hgu, hgz, hp_seg⟩) (fun ht ↦ hge_T e ht hge))
      rcases le_total (w u * (r - g u)) (w z * (g z - r)) with hle | hle
      · refine hstep u z (w u * (g z - g u) / (g z - r)) (w z - w u * (r - g u) / (g z - r))
          huT hzT huz (div_pos (mul_pos (hw_pos u huT) hdiff) (sub_pos.mpr hgz))
          (sub_nonneg.mpr ((div_le_iff₀ (sub_pos.mpr hgz)).mpr hle))
          (by field_simp [(sub_pos.mpr hgz).ne']; ring) ?_ (Or.inl hgu)
        rw [show w u * (g z - g u) / (g z - r) = w u / (g z - r) * (g z - g u) by ring,
          ← smul_smul, hp_lin, smul_add, smul_smul, smul_smul,
          div_mul_cancel₀ _ (sub_pos.mpr hgz).ne', div_mul_eq_mul_div, sub_smul]; abel
      · refine hstep z u (w z * (g z - g u) / (r - g u)) (w u - w z * (g z - r) / (r - g u))
          hzT huT huz.symm (div_pos (mul_pos (hw_pos z hzT) hdiff) (sub_pos.mpr hgu))
          (sub_nonneg.mpr ((div_le_iff₀ (sub_pos.mpr hgu)).mpr hle))
          (by field_simp [(sub_pos.mpr hgu).ne']; ring) ?_ (Or.inr hgz)
        rw [show w z * (g z - g u) / (r - g u) = w z / (r - g u) * (g z - g u) by ring,
          ← smul_smul, hp_lin, smul_add, smul_smul, smul_smul,
          div_mul_cancel₀ _ (sub_pos.mpr hgu).ne', div_mul_eq_mul_div, sub_smul]; abel
    · have hge (e : Fin n → ℝ) (he : e ∈ T) : r ≤ g e :=
        not_lt.mp fun hlt ↦ hneg ⟨e, Finset.mem_filter.mpr ⟨he, hlt⟩⟩
      exact ⟨T, w, hw_pos, hsum, hvec, fun e he ↦ ⟨hK_T e he, hge e he⟩,
        fun e he ↦ hge_T e he (hge e he)⟩

private lemma not_extremePoint_of_finset_mem {n : ℕ} {P : Set (Fin n → ℝ)} (hP : Convex ℝ P)
    {s : Finset (Fin n → ℝ)} {w : (Fin n → ℝ) → ℝ} {v : Fin n → ℝ}
    (hv : v ∈ P.extremePoints ℝ) (hv_not : v ∉ s) (hsP : ∀ e ∈ s, e ∈ P)
    (hw_pos : ∀ e ∈ s, 0 < w e) (hsum : ∑ e ∈ s, w e = 1) (hvec : ∑ e ∈ s, w e • e = v) :
    False := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨e, he⟩; · simp at hsum
  have he_ne : e ≠ v := fun h ↦ hv_not (h ▸ he)
  have hwe_lt : w e < 1 := lt_of_le_of_ne
    (hsum ▸ Finset.single_le_sum (fun f hf ↦ (hw_pos f hf).le) he) fun h1 ↦ by
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun f hf ↦
      (hw_pos f (Finset.mem_of_mem_erase hf)).le).mp
      (by linarith only [Finset.add_sum_erase s w he, hsum, h1])
    exact he_ne (by rw [← hvec, ← Finset.add_sum_erase s (fun f ↦ w f • f) he, h1, one_smul,
      Finset.sum_eq_zero (fun f hf ↦ by rw [hall0 f hf, zero_smul]), add_zero])
  let y : Fin n → ℝ := (1 - w e)⁻¹ • ∑ f ∈ s.erase e, w f • f
  have hy_P : y ∈ P := by
    rw [show y = ∑ f ∈ s.erase e, ((1 - w e)⁻¹ * w f) • f by simp [y, Finset.smul_sum, smul_smul]]
    refine hP.sum_mem (fun f hf ↦ mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hwe_lt.le))
      (hw_pos f (Finset.mem_of_mem_erase hf)).le) ?_ fun f hf ↦ hsP f (Finset.mem_of_mem_erase hf)
    rw [← Finset.mul_sum, show ∑ f ∈ s.erase e, w f = 1 - w e by
      linarith [Finset.add_sum_erase s w he, hsum], inv_mul_cancel₀ (sub_ne_zero.mpr hwe_lt.ne')]
  exact he_ne (hv.2 (hsP e he) hy_P ⟨w e, 1 - w e, hw_pos e he, sub_pos.mpr hwe_lt, by ring,
    by dsimp [y]; rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hwe_lt.ne'), one_smul,
      Finset.add_sum_erase s (fun f ↦ w f • f) he, hvec]⟩)

/-- **Halfspace Extreme-Point Characterization (`lem: candidateoptsolnspd1`)**:
Every extreme point `v` of `K ∩ {u | r ≤ g u}` not in `K.extremePoints ℝ` satisfies `g v = r` and
lies on the open segment between extreme points `u, w ∈ K.extremePoints ℝ` with `g u < r < g w`. -/
theorem extremePoints_inter_halfspace_subset {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex.IsCompactPolyhedron K) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ)
    {v : Fin n → ℝ} (hv : v ∈ Set.extremePoints ℝ (K ∩ {u | r ≤ g u}))
    (hv_not : v ∉ Set.extremePoints ℝ K) :
    g v = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w ∈ Set.extremePoints ℝ K,
      g u < r ∧ r < g w ∧ v ∈ openSegment ℝ u w := by
  classical
  have hpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hK).2
  have hv_hull : v ∈ convexHull ℝ (hpoly.extremePoints_finite.toFinset : Set (Fin n → ℝ)) := by
    rw [Set.Finite.coe_toFinset, ← hpoly.convexHull_extremePoints]
    exact (extremePoints_subset hv).1
  obtain ⟨w0, hw0_nn, hw0_sum, hw0_vec⟩ := Finset.mem_convexHull'.mp hv_hull
  let s := hpoly.extremePoints_finite.toFinset.filter (fun e ↦ 0 < w0 e)
  have hs_sub (e : Fin n → ℝ) (he : e ∈ s) : e ∈ Set.extremePoints ℝ K :=
    (hpoly.extremePoints_finite.mem_toFinset).mp (Finset.mem_filter.mp he).1
  obtain ⟨T', w', hw'_pos, hsum', hvec', hT'_P, hT'_prop⟩ :=
    halfspace_elim hK.convex g r (extremePoints_subset hv).2
      ((s.filter (fun e ↦ g e < r)).card + (s.filter (fun e ↦ r < g e)).card)
      s w0 le_rfl (fun e he ↦ (Finset.mem_filter.mp he).2)
      (by simpa only [smul_eq_mul, mul_one] using
        (sum_filter_pos_smul _ hw0_nn (fun _ ↦ (1 : ℝ))).trans (by simpa using hw0_sum))
      ((sum_filter_pos_smul _ hw0_nn id).trans hw0_vec)
      (fun e he ↦ extremePoints_subset (hs_sub e he)) (fun e he _ ↦ hs_sub e he)
      (fun e he _ ↦ Or.inl (hs_sub e he))
  exact (hT'_prop v (by_contra fun hv_nmem ↦ not_extremePoint_of_finset_mem
    (hK.convex.inter ((convex_Ici r).affine_preimage g))
    hv hv_nmem hT'_P hw'_pos hsum' hvec')).resolve_left hv_not

theorem extremePoints_inter_halfspace_dichotomy {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex.IsCompactPolyhedron K) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ)
    {v : Fin n → ℝ} (hv : v ∈ Set.extremePoints ℝ (K ∩ {u | r ≤ g u})) :
    v ∈ Set.extremePoints ℝ K ∨
      (g v = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w ∈ Set.extremePoints ℝ K,
        g u < r ∧ r < g w ∧ v ∈ openSegment ℝ u w) := by
  by_cases hvK : v ∈ Set.extremePoints ℝ K
  exacts [Or.inl hvK, Or.inr (extremePoints_inter_halfspace_subset hK g r hv hvK)]

theorem isCompactPolyhedron_inter_halfspace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex.IsCompactPolyhedron K) (g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ)
    (hne : (K ∩ {u | r ≤ g u}).Nonempty) : Convex.IsCompactPolyhedron (K ∩ {u | r ≤ g u}) := by
  let f : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
    { toFun := fun x ↦ r - g x, linear := -g.linear
      map_vadd' := fun p v ↦ by
        have := g.map_vadd p v; simp only [vadd_eq_add, LinearMap.neg_apply] at *; linarith
      cont := by
        rw [show (fun x : Fin n → ℝ ↦ r - g x) = fun x ↦ r - (g.linear x + g 0) from
          funext fun x ↦ congrArg (r - ·) (affineMap_apply_eq g x)]
        exact continuous_const.sub
          ((LinearMap.continuous_of_finiteDimensional g.linear).add continuous_const) }
  have hpoly : TauCeti.IsConvexPolyhedron {u : Fin n → ℝ | r ≤ g u} := by
    rw [show {u : Fin n → ℝ | r ≤ g u} = {u | f u ≤ 0} from by ext u; exact sub_nonpos.symm]
    exact TauCeti.isConvexPolyhedron_setOf_le f
  exact ⟨hne, hK.isCompact.inter_right hpoly.isClosed, hK.isConvexPolyhedron.inter hpoly⟩

theorem exists_min_affine_inter_halfspace {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK : Convex.IsCompactPolyhedron K) (L g : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ)
    (hne : (K ∩ {u | r ≤ g u}).Nonempty) :
    ∃ v ∈ Set.extremePoints ℝ (K ∩ {u | r ≤ g u}), (∀ y ∈ K ∩ {u | r ≤ g u}, L v ≤ L y) ∧
      (v ∈ Set.extremePoints ℝ K ∨
        (g v = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w ∈ Set.extremePoints ℝ K,
          g u < r ∧ r < g w ∧ v ∈ openSegment ℝ u w)) := by
  have hpoly := (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_inter_halfspace hK g r hne)).2
  have hext : ((K ∩ {u | r ≤ g u}).extremePoints ℝ).Nonempty := by_contra fun hemp ↦ by
    obtain ⟨x, hx⟩ := hne; have h1 := hpoly.convexHull_extremePoints
    rw [not_nonempty_iff_eq_empty.mp hemp, convexHull_empty] at h1; exact (h1 ▸ hx).elim
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image _ L hpoly.extremePoints_finite hext
  exact ⟨v, hv, fun y hy ↦ convexHull_min (fun z hz ↦ hmin z hz)
    ((convex_Ici (L v)).affine_preimage L) (hpoly.convexHull_extremePoints ▸ hy),
    extremePoints_inter_halfspace_dichotomy hK g r hv⟩

/-- **Lemma `lem: candidateoptsolnspd1`**:
On `K := combClosedPolytope P1 Gam1 comb1` restricted by `{u | r ≤ g u}`, any affine `L` attains its
minimum at an extreme point or switching point (`openSegment` edge of `K` where `g v = r`). -/
theorem lem_candidateoptsolnspd1 {P1 : HospitalParams} (hP1 : P1.WellPosed)
    {Gam1 : ℝ} {comb1 : Combination} (L g : (Fin 8 → ℝ) →ᵃ[ℝ] ℝ) (r : ℝ)
    (hne : (combClosedPolytope P1 Gam1 comb1 ∩ {u | r ≤ g u}).Nonempty) :
    let K := combClosedPolytope P1 Gam1 comb1
    ∃ v ∈ Set.extremePoints ℝ (K ∩ {u | r ≤ g u}), (∀ y ∈ K ∩ {u | r ≤ g u}, L v ≤ L y) ∧
      (v ∈ Set.extremePoints ℝ K ∨
        (g v = r ∧ ∃ u ∈ Set.extremePoints ℝ K, ∃ w ∈ Set.extremePoints ℝ K,
          g u < r ∧ r < g w ∧ v ∈ openSegment ℝ u w)) ∧
      (comb1.IsLinComb →
        (∀ e ∈ Set.extremePoints ℝ K,
          ∀ k : Fin 3, combSlackRhs P1 comb1 k < combSlackLin P1 comb1 k e) →
        (∃ b ∈ LinBasis.ofComb comb1,
          v = basisVec P1 Gam1 b ∧ basisState P1 Gam1 b ∈ extPts9to16 P1 Gam1) ∨
        (g v = r ∧ ∃ b1 ∈ LinBasis.ofComb comb1, ∃ b2 ∈ LinBasis.ofComb comb1,
          g (basisVec P1 Gam1 b1) < r ∧ r < g (basisVec P1 Gam1 b2) ∧
          v ∈ openSegment ℝ (basisVec P1 Gam1 b1) (basisVec P1 Gam1 b2))) := by
  intro K
  obtain ⟨v, hv_ext, hmin, hdich⟩ := exists_min_affine_inter_halfspace
    (combClosedPolytope_isCompactPolyhedron hP1 ⟨hne.some, hne.some_mem.1⟩) L g r hne
  refine ⟨v, hv_ext, hmin, hdich, fun hc1 hsl ↦ ?_⟩
  rcases hdich with hvK | ⟨hgv, u, hu, w, hw, hgu, hgw, hseg⟩
  · obtain ⟨b, hb, rfl⟩ := mem_extremePoints_eq_basisVec hP1 hc1 hvK (hsl v hvK)
    exact Or.inl ⟨b, hb, rfl, mem_extPts9to16_iff.mpr ⟨b, rfl⟩⟩
  · obtain ⟨b1, hb1, rfl⟩ := mem_extremePoints_eq_basisVec hP1 hc1 hu (hsl u hu)
    obtain ⟨b2, hb2, rfl⟩ := mem_extremePoints_eq_basisVec hP1 hc1 hw (hsl w hw)
    exact Or.inr ⟨hgv, b1, hb1, b2, hb2, hgu, hgw, hseg⟩

end

end Papers.arxiv_2207_05016
