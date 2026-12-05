module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Klöppelt, Julian Berberich, Frank
   Allgöwer, Matthias A. Müller, "A novel constraint tightening approach for robust data-driven
   predictive control", arXiv:2203.07055 (v1), https://arxiv.org/abs/2203.07055. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07055.StateFeedbackCostDecay

/-!
# Single-Block Transition and Cost-Decay Lemma for State-Feedback MPC

Isolates the single `n`-step block transition (`t ↦ t + n`) used in the proof of Theorem 1
(, Subsection 3.2) of Klöppelt, Berberich, Allgöwer, and Müller
(`arXiv:2203.07055v1`), proving candidate recursive feasibility and one-block Lyapunov decay
`J_L^*(x_{t+n}) ≤ ρ J_L^*(x_t) + (1 - ρ) β(w_max)`.

## Main declarations

- `TunedParamsSF`: bundled regularization, tightening-bound, and Lyapunov-gain constants for
  Theorem 1.
- `single_block_step_sf`: single `n`-step block transition establishing candidate feasibility and
  one-block value decay.

## Source correspondence

Corresponds to `paper_ck.tex` (`arXiv:2203.07055v1`), Subsection 3.2,
Theorem 1.
-/

@[expose] public section

namespace Papers.arxiv_2203_07055

open Matrix
open scoped NNReal

section BlockStepSF

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]

/-- Single `n`-step block transition (`t ↦ t + n`) establishing candidate recursive feasibility
and one-block cost decay `J_L^*(x_{t+n}) ≤ ρ J_L^*(x_t) + (1 - ρ) β(w_max)`. -/
lemma single_block_step_sf
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    (hAB : Matrix.IsControllable A B)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.PosDef) (hR : R.PosDef)
    {N L : ℕ} (hdim : 0 < Fintype.card n) (hdim_lt_L : Fintype.card n < L)
    (hLN : L + Fintype.card n + 1 ≤ N)
    {nu_d : ℕ → m → ℝ} {xHat_d : ℕ → n → ℝ}
    (hxHat_d : ∀ k < N, xHat_d (k + 1) = preStabMatrix A B K *ᵥ xHat_d k + B *ᵥ nu_d k)
    (hPE : Matrix.IsColPersistentlyExciting nu_d (L + Fintype.card n + 1)
      (N + 1 - (L + Fintype.card n + 1)))
    {xMax uMax kBar : ℝ} (hxMax : 0 < xMax) (huMax : 0 < uMax)
    (hkBar : Matrix.maxRowL1Norm K ≤ kBar)
    {V_ROA : ℝ} (hV : 0 < V_ROA)
    (P : TunedParamsSF A B K Q R N L hdim xMax uMax kBar V_ROA)
    (hcPe_eq : P.cPe = cPeConstant nu_d xHat_d L N)
    {wMax : ℝ} (hwMax_pos : 0 < wMax)
    (hwMax_le_wBar : wMax ≤ P.wBar) (hwMax_le_cPe : wMax ≤ P.cPeBar / P.cPe)
    {w_d : ℕ → n → ℝ} (hw_d : ∀ i < N, inDisturbanceBox wMax (w_d i))
    (hdb_origin : ∀ x₀ : n → ℝ, ‖x₀‖ ≤ P.r0 →
      (feasibleSetSF nu_d (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        K N L hdim (canonicalPowerBound (preStabMatrix A B K))
        (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
        P.cPe P.Gamma xMax uMax kBar x₀).Nonempty ∧
      optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d
        (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
        K N L hdim (canonicalPowerBound (preStabMatrix A B K))
        (canonicalDisturbanceBound (preStabMatrix A B K) wMax) P.cPe P.Gamma xMax uMax kBar x₀ ≤
        P.C_upper * ‖x₀‖ ^ 2)
    (x_t : n → ℝ) (wBlock : ℕ → n → ℝ)
    (hwBlock : ∀ j < Fintype.card n, inDisturbanceBox wMax (wBlock j))
    (hfeas_t : (feasibleSetSF nu_d
      (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
      K N L hdim (canonicalPowerBound (preStabMatrix A B K))
      (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
      P.cPe P.Gamma xMax uMax kBar x_t).Nonempty)
    (hJ_t : optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d
      (fun k ↦ xHat_d k + cumulatedDisturbance (preStabMatrix A B K) w_d k)
      K N L hdim (canonicalPowerBound (preStabMatrix A B K))
      (canonicalDisturbanceBound (preStabMatrix A B K) wMax)
      P.cPe P.Gamma xMax uMax kBar x_t ≤ V_ROA) :
    let dim := Fintype.card n
    let A_K := preStabMatrix A B K
    let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
    let rhoA := canonicalPowerBound A_K
    let dBar := canonicalDisturbanceBound A_K wMax
    ∃ (zStar : DecisionSF n m L (N + 1 - L)) (xBlock : ℕ → n → ℝ),
      IsOptimalSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar x_t zStar ∧
      xBlock 0 = x_t ∧
      (∀ (j : ℕ) (hj : j < dim),
        xBlock (j + 1) = A *ᵥ xBlock j +
          B *ᵥ (K *ᵥ xBlock j + zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) +
          wBlock j) ∧
      (∀ (j : ℕ) (hj : j < dim),
        inStateBox xMax (xBlock j) ∧
        inInputBox uMax (K *ᵥ xBlock j + zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩)) ∧
      (feasibleSetSF nu_d x_d K N L hdim rhoA dBar P.cPe P.Gamma xMax uMax kBar
        (xBlock dim)).Nonempty ∧
      optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
        P.cPe P.Gamma xMax uMax kBar (xBlock dim) ≤
        P.rho * optimalValueSF Q R P.lamAlpha P.lamSigma wMax nu_d x_d K N L hdim rhoA dBar
          P.cPe P.Gamma xMax uMax kBar x_t + (1 - P.rho) * (P.betaSlope * wMax) := by
  classical
  dsimp only
  let dim := Fintype.card n
  let A_K := preStabMatrix A B K
  let rhoA := canonicalPowerBound A_K
  let dUnit := canonicalDisturbanceBound A_K 1
  let dBar := canonicalDisturbanceBound A_K wMax
  let x_d := fun k ↦ xHat_d k + cumulatedDisturbance A_K w_d k
  let M_cols : ℕ := N + 1 - L
  have hM_pos : 0 < M_cols := by omega
  have hL1 : 1 ≤ L := by omega
  have hdim_lt_L : dim < L := by omega
  have hPE_L : Matrix.IsColPersistentlyExciting nu_d (L + dim) (N + 1 - (L + dim)) :=
    hPE.mono_totalLength (by omega) (by omega) (by omega)
  have hkBar_nn : 0 ≤ kBar := le_trans (Matrix.maxRowL1Norm_nonneg K) hkBar
  have hrho_nn : ∀ k, 0 ≤ rhoA k := fun k ↦ Matrix.maxRowL1Norm_nonneg _
  have hdUnit_nn : ∀ k, 0 ≤ dUnit k := (isDisturbanceBound_canonical A_K 1).nonneg zero_le_one
  have hd_canon : IsDisturbanceBound A_K wMax dBar := isDisturbanceBound_canonical A_K wMax
  have hrho_canon : IsPowerBound A_K rhoA := isPowerBound_canonical A_K
  have htraj_d : IsDisturbedStateTrajectory A_K B x_d nu_d w_d N := by
    intro k hk
    dsimp only [x_d]
    rw [hxHat_d k hk, cumulatedDisturbance_succ, mulVec_add]
    abel
  have hundist : undisturbedState A_K x_d w_d = xHat_d := by
    ext k i; simp [undisturbedState_def, x_d]
  have hcPe_le_self : cPeConstant nu_d (undisturbedState A_K x_d w_d) L N ≤ P.cPe := by
    rw [hundist, hcPe_eq]
  have hwMax_le_1 : wMax ≤ 1 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this; exact le_trans this (min_le_left _ _)
  have hwMax_le_b1 : wMax ≤ P.b1 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this
    exact le_trans this
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hwMax_le_b2 : wMax ≤ P.b2 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this
    exact le_trans this (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hwMax_le_b5 : wMax ≤ P.b5 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this
    exact le_trans this (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))))))
  have hwMax_le_b7 : wMax ≤ P.b7 := by
    have := hwMax_le_wBar; rw [P.hwBar] at this
    exact le_trans this (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))))))
  have hcpw_le_1 : P.cPe * wMax ≤ 1 := by
    have h2 := (le_div_iff₀ P.hcPe_pos).mp hwMax_le_cPe
    have h3 : P.cPe * wMax ≤ P.cPeBar := by
      linarith only [h2, show P.cPe * wMax = wMax * P.cPe by ring]
    rw [P.hcPeBar] at h3
    exact le_trans h3 (min_le_left _ _)
  have hwMax_le_sqrt : wMax ≤ Real.sqrt wMax := by
    have hsq : wMax ^ 2 ≤ wMax := by nlinarith [hwMax_pos.le, hwMax_le_1]
    calc
      wMax = Real.sqrt (wMax ^ 2) := (Real.sqrt_sq hwMax_pos.le).symm
      _ ≤ Real.sqrt wMax := Real.sqrt_le_sqrt hsq
  have hcpw_le_sqrt : P.cPe * wMax ≤ Real.sqrt wMax := by
    have hb7 : wMax * (1 + P.cPe ^ 2) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (P.hb7 ▸ hwMax_le_b7)
    have hsq : (P.cPe * wMax) ^ 2 ≤ wMax := by nlinarith [hwMax_pos.le, sq_nonneg P.cPe]
    calc
      P.cPe * wMax = Real.sqrt ((P.cPe * wMax) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg P.hcPe_pos.le hwMax_pos.le)).symm
      _ ≤ Real.sqrt wMax := Real.sqrt_le_sqrt hsq
  have hCa_nn : 0 ≤ P.C_alpha := P.hC_alpha.symm ▸ Real.sqrt_nonneg _
  have hCs_nn : 0 ≤ P.C_sigma := P.hC_sigma.symm ▸ Real.sqrt_nonneg _
  have hcAL_nn : 0 ≤ P.cAL := P.hcAL.symm ▸ cAlpha_nonneg hrho_nn hdUnit_nn N L L
  have hcSL_nn : 0 ≤ P.cSL := P.hcSL.symm ▸ cSigma_nonneg hrho_nn L
  have hEL_nn : 0 ≤ P.E_L := by rw [P.hE_L]; positivity
  have hrhoMax_nn : 0 ≤ P.rhoMax := by rw [P.hrhoMax]; exact Finset.sum_nonneg fun k _ ↦ hrho_nn k
  have hbMax_pos : 0 < P.bMax := by rw [P.hbMax]; have := Matrix.maxRowL1Norm_nonneg B; linarith
  have hmaxSigma_nn : 0 ≤ P.maxSigmaBound := by
    rw [P.hmaxSigmaBound, P.hmaxAlphaBound, P.hmaxNuBound]
    have hdN_nn : 0 ≤ P.dN := P.hdN.symm ▸ hdUnit_nn N
    have hdd_nn : 0 ≤ P.dd := P.hdd.symm ▸ hdUnit_nn dim
    have := P.hcPe_pos.le; have := P.hGamma_pos.le
    positivity
  have hKstage_nn : 0 ≤ P.K_stage := by
    rw [P.hK_stage]; have := P.hCQ_nn; positivity
  have hcAmax_nn : 0 ≤ P.cAmax := by
    rw [P.hcAmax]; exact Finset.sum_nonneg fun k _ ↦ cAlpha_nonneg hrho_nn hdUnit_nn N L k
  have hcSmax_nn : 0 ≤ P.cSmax := by
    rw [P.hcSmax]; exact Finset.sum_nonneg fun k _ ↦ cSigma_nonneg hrho_nn k
  have heps1_pos : 0 < P.eps1 := by rw [P.heps1]; have := P.hkappa_pos; positivity
  have heps2_pos : 0 < P.eps2 := by rw [P.heps2]; have := P.hkappa_pos; positivity
  have hrho_nonneg : 0 ≤ P.rho := by
    rw [P.hrho]; linarith only [P.hkappa_pos, P.hkappa_le]
  have hrho_lt_one : P.rho < 1 := by
    rw [P.hrho]; linarith only [P.hkappa_pos, P.hkappa_le]
  obtain ⟨zStar, hzStar⟩ := exists_optimal_sf hQ hR
    (by linarith only [P.hlaMin]) (by linarith only [P.hlsMin]) hwMax_pos
    nu_d x_d K N L hdim rhoA dBar P.cPe P.Gamma xMax uMax kBar x_t hfeas_t
  have hzF := hzStar.1
  have hzObj : objectiveSF Q R P.lamAlpha P.lamSigma wMax zStar ≤ V_ROA := by
    rw [hzStar.2]; exact hJ_t
  let xBlock : ℕ → n → ℝ :=
    Nat.rec x_t fun j prev ↦
      if hj : j < dim then
        A *ᵥ prev + B *ᵥ (K *ᵥ prev + zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) + wBlock j
      else prev
  have hxBlock0 : xBlock 0 = x_t := rfl
  have hxBlock_step : ∀ (j : ℕ) (hj : j < dim),
      xBlock (j + 1) = A *ᵥ xBlock j +
        B *ᵥ (K *ᵥ xBlock j + zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) + wBlock j := by
    intro j hj; dsimp only [xBlock]; simp [hj]
  have hxBlock_pre : ∀ (j : ℕ) (hj : j < dim),
      xBlock (0 + j + 1) = A_K *ᵥ xBlock (0 + j) +
        B *ᵥ zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩ + wBlock (0 + j) := by
    intro j hj
    simp only [zero_add]
    rw [hxBlock_step j hj]
    exact closedLoopStep_eq_preStab A B K (xBlock j) _ (wBlock j)
  have hblock_constr : ∀ (j : ℕ) (hj : j < dim),
      inStateBox xMax (xBlock j) ∧
      inInputBox uMax (K *ᵥ xBlock j + zStar.2.2.1 ⟨j, lt_of_lt_of_le hj (by omega)⟩) := by
    intro j hj
    simpa [hxBlock0] using closedLoop_block_constraints_sf (by omega) hdim (by omega)
      hwMax_pos.le htraj_d hw_d hrho_canon hd_canon hkBar 0
      (fun i hi ↦ by simpa using hwBlock i hi) hzF hxBlock_pre ⟨j, hj⟩
  let nuExt : ℕ → m → ℝ := fun i ↦ if h : i < L then zStar.2.2.1 ⟨i, h⟩ else 0
  let xHatStar : ℕ → n → ℝ := openLoopPredictedState A_K B x_t nuExt
  let dStep : n → ℝ := cumulatedDisturbance A_K wBlock dim
  have hxNext_eq : xBlock dim = xHatStar dim + dStep := by
    simpa [hxBlock0, xHatStar, nuExt, dStep] using
      closedLoopState_eq_openLoop_add_cumulatedDisturbance (by omega) zStar 0 dim le_rfl
        hxBlock_pre
  have hdStep : ‖dStep‖ ≤ dBar dim :=
    norm_cumulatedDisturbance_le hd_canon fun i hi ↦ hwBlock i hi
  obtain ⟨nuDb, hdb_zero, hdb_norm⟩ := P.hGamma_spec.2 (xHatStar L)
  let zCand := candidateDecisionSF A_K B nu_d x_d xHat_d N L (xBlock dim) zStar nuDb
  have hstage_nn : ∀ k : Fin L,
      0 ≤ stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) :=
    fun k ↦ add_nonneg (by simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hR.posSemidef _)
      (by simpa using Matrix.PosSemidef.dotProduct_mulVec_nonneg hQ.posSemidef _)
  have hsum_stage_nn :
      0 ≤ ∑ k : Fin L, stageCostSF Q R (zStar.2.2.1 k) (zStar.2.2.2 k.castSucc) :=
    Finset.sum_nonneg fun k _ ↦ hstage_nn k
  have ha_sq_nn : 0 ≤ ∑ j : Fin M_cols, (zStar.1 j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs_sq_nn : 0 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have ha_l2_le : P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) ≤ V_ROA := by
    rw [objectiveSF_def] at hzObj
    have hs_term_nn : 0 ≤ (P.lamSigma / wMax) *
        (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) :=
      mul_nonneg (div_nonneg (by linarith only [P.hlsMin]) hwMax_pos.le) hs_sq_nn
    linarith only [hzObj, hsum_stage_nn, hs_term_nn]
  have hs_l2_le :
      (P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) ≤ V_ROA := by
    rw [objectiveSF_def] at hzObj
    have ha_term_nn : 0 ≤ P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith only [P.hlaMin]) hwMax_pos.le) ha_sq_nn
    linarith only [hzObj, hsum_stage_nn, ha_term_nn]
  have ha_l1_l2 : wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
      ((M_cols : ℝ) / P.lamAlpha) * (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by
    have h1 : (∑ j : Fin M_cols, |zStar.1 j|) ^ 2 ≤
        (M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) := by
      have hcs := l1_norm_le_sqrt_card_mul_l2 zStar.1
      simp only [Fintype.card_fin] at hcs
      calc
        (∑ j : Fin M_cols, |zStar.1 j|) ^ 2
            ≤ (Real.sqrt (M_cols : ℝ) * Real.sqrt (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hcs 2
        _ = (Real.sqrt (M_cols : ℝ)) ^ 2 *
              (Real.sqrt (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) ^ 2 := by ring
        _ = (M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2) := by
              rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ha_sq_nn]
    calc
      wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2
          ≤ wMax * ((M_cols : ℝ) * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hwMax_pos.le
      _ = ((M_cols : ℝ) / P.lamAlpha) *
            (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) := by
            field_simp [show P.lamAlpha ≠ 0 by linarith only [P.hlaMin]]
  have ha_l1_le : wMax * (∑ j : Fin M_cols, |zStar.1 j|) ≤ P.C_alpha * Real.sqrt wMax := by
    have h1 :
        (wMax * (∑ j : Fin M_cols, |zStar.1 j|)) ^ 2 ≤ (P.C_alpha * Real.sqrt wMax) ^ 2 := by
      have h2 :
          ((M_cols : ℝ) / P.lamAlpha) *
            (P.lamAlpha * wMax * (∑ j : Fin M_cols, (zStar.1 j) ^ 2)) ≤
          ((M_cols : ℝ) / P.lamAlpha) * V_ROA :=
        mul_le_mul_of_nonneg_left ha_l2_le
          (div_nonneg (Nat.cast_nonneg _) (by linarith only [P.hlaMin]))
      have h3 : (P.C_alpha * Real.sqrt wMax) ^ 2 = ((M_cols : ℝ) * V_ROA / P.lamAlpha) * wMax := by
        have := hV; have := P.hlaMin
        rw [P.hC_alpha, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hwMax_pos.le]
      calc
        (wMax * (∑ j : Fin M_cols, |zStar.1 j|)) ^ 2
            = wMax * (wMax * (∑ j : Fin M_cols, |zStar.1 j|) ^ 2) := by ring
        _ ≤ wMax * (((M_cols : ℝ) / P.lamAlpha) * V_ROA) :=
              mul_le_mul_of_nonneg_left (le_trans ha_l1_l2 h2) hwMax_pos.le
        _ = ((M_cols : ℝ) * V_ROA / P.lamAlpha) * wMax := by ring
        _ = (P.C_alpha * Real.sqrt wMax) ^ 2 := h3.symm
    calc
      wMax * (∑ j : Fin M_cols, |zStar.1 j|)
          = Real.sqrt ((wMax * (∑ j : Fin M_cols, |zStar.1 j|)) ^ 2) :=
            (Real.sqrt_sq (mul_nonneg hwMax_pos.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))).symm
      _ ≤ Real.sqrt ((P.C_alpha * Real.sqrt wMax) ^ 2) := Real.sqrt_le_sqrt h1
      _ = P.C_alpha * Real.sqrt wMax :=
            Real.sqrt_sq (mul_nonneg hCa_nn (Real.sqrt_nonneg _))
  let supSigma : ℝ := ((Finset.univ.sup fun r : Fin (L + 1) ↦ ‖zStar.2.1 r‖₊ : ℝ≥0) : ℝ)
  have hsupSigma_nn : 0 ≤ supSigma := NNReal.coe_nonneg _
  have hsupSigma_sq : supSigma ^ 2 ≤
      (1 / P.lamSigma) * wMax *
        ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
    have h1 : supSigma ^ 2 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 := by
      have h2 : supSigma ≤ Real.sqrt (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2) := by
        dsimp only [supSigma]
        rw [← NNReal.coe_mk _ (Real.sqrt_nonneg _), NNReal.coe_le_coe, Finset.sup_le_iff]
        intro r _
        rw [← NNReal.coe_le_coe, NNReal.coe_mk, coe_nnNorm,
          pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro i
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (le_trans (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
            (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ r)))
      calc
        supSigma ^ 2 ≤ (Real.sqrt (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ hsupSigma_nn h2 2
        _ = ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 := Real.sq_sqrt hs_sq_nn
    calc
      supSigma ^ 2 ≤ ∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2 := h1
      _ = (1 / P.lamSigma) * wMax *
            ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) := by
          field_simp [show P.lamSigma ≠ 0 by linarith only [P.hlsMin], hwMax_pos.ne']
  have hsupSigma_le : supSigma ≤ P.C_sigma * Real.sqrt wMax := by
    have h1 : supSigma ^ 2 ≤ (P.C_sigma * Real.sqrt wMax) ^ 2 := by
      have h2 : (1 / P.lamSigma) * wMax *
          ((P.lamSigma / wMax) * (∑ k : Fin (L + 1), ∑ i : n, (zStar.2.1 k i) ^ 2)) ≤
          (1 / P.lamSigma) * wMax * V_ROA :=
        mul_le_mul_of_nonneg_left hs_l2_le
          (mul_nonneg (one_div_nonneg.mpr (by linarith only [P.hlsMin])) hwMax_pos.le)
      have h3 : (P.C_sigma * Real.sqrt wMax) ^ 2 = (1 / P.lamSigma) * wMax * V_ROA := by
        rw [P.hC_sigma, mul_pow, Real.sq_sqrt (div_nonneg hV.le (by linarith only [P.hlsMin])),
          Real.sq_sqrt hwMax_pos.le]
        ring
      linarith only [le_trans hsupSigma_sq h2, h3]
    calc
      supSigma = Real.sqrt (supSigma ^ 2) := (Real.sqrt_sq hsupSigma_nn).symm
      _ ≤ Real.sqrt ((P.C_sigma * Real.sqrt wMax) ^ 2) := Real.sqrt_le_sqrt h1
      _ = P.C_sigma * Real.sqrt wMax :=
            Real.sqrt_sq (mul_nonneg hCs_nn (Real.sqrt_nonneg _))
  have hxHatL_le : ‖xHatStar L‖ ≤ P.E_L * Real.sqrt wMax := by
    have herrL := prediction_error_bound_sf (by omega) hdim hwMax_pos.le htraj_d hw_d
      hrho_canon hd_canon hzF ⟨L, Nat.lt_succ_self L⟩
    simp only [hzF.2.2.2.1, sub_zero] at herrL
    have hca_eq : cAlpha rhoA dBar N L L = P.cAL * wMax := by
      rw [P.hcAL]; exact cAlpha_canonical_eq_mul_wMax A_K wMax N L L
    rw [hca_eq, ← P.hcSL] at herrL
    have h1 : P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ≤
        P.cAL * (P.C_alpha * Real.sqrt wMax) :=
      mul_le_mul_of_nonneg_left ha_l1_le hcAL_nn
    have h2 : P.cSL * supSigma ≤ P.cSL * (P.C_sigma * Real.sqrt wMax) :=
      mul_le_mul_of_nonneg_left hsupSigma_le hcSL_nn
    have herrL' : ‖xHatStar L‖ ≤
        P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma := by
      have heq : P.cAL * wMax * (∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma =
          P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma := by ring
      linarith only [herrL, heq]
    have heq2 : P.cAL * (P.C_alpha * Real.sqrt wMax) + P.cSL * (P.C_sigma * Real.sqrt wMax) =
        (P.cAL * P.C_alpha + P.cSL * P.C_sigma) * Real.sqrt wMax := by ring
    rw [P.hE_L]
    linarith only [herrL', h1, h2, heq2]
  have hnuDb_l1_le : (∑ j : Fin dim, ∑ r : m, |nuDb j r|) ≤ P.Gamma * P.E_L * Real.sqrt wMax := by
    have h1 := mul_le_mul_of_nonneg_left hxHatL_le P.hGamma_pos.le
    have heq : P.Gamma * (P.E_L * Real.sqrt wMax) = P.Gamma * P.E_L * Real.sqrt wMax := by ring
    linarith only [hdb_norm, h1, heq]
  have hnuStar_l1_le : (∑ k : Fin L, ∑ r : m, |zStar.2.2.1 k r|) ≤
      (L : ℝ) * (Fintype.card m : ℝ) * uMax := by
    have h1 : ∀ k : Fin L, (∑ r : m, |zStar.2.2.1 k r|) ≤ (Fintype.card m : ℝ) * uMax := by
      intro k
      have hic := hzF.2.2.2.2.2 k
      have hnonneg := inputTighteningTuple_nonneg (N := N) (L := L) hdim hrho_nn
        (hd_canon.nonneg hwMax_pos.le) P.hcPe_pos.le P.hGamma_pos.le hxMax.le hkBar_nn k.1
      have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : m, |zStar.2.2.1 j r| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have ha_nn : 0 ≤ ∑ j : Fin M_cols, |zStar.1 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hs_nn : 0 ≤ ‖zStar.2.1‖ := norm_nonneg _
      have hKx_nn : 0 ≤ ‖K *ᵥ zStar.2.2.2 k.castSucc‖ := norm_nonneg _
      have ht1 := mul_nonneg hnonneg.1 hnu_nn
      have ht2 := mul_nonneg hnonneg.2.1 ha_nn
      have ht3 := mul_nonneg hnonneg.2.2.1 hs_nn
      have hnorm_le : ‖zStar.2.2.1 k‖ ≤ uMax := by
        linarith only [hic, ht1, ht2, ht3, hnonneg.2.2.2, hKx_nn]
      calc
        (∑ r : m, |zStar.2.2.1 k r|) ≤ ∑ _r : m, ‖zStar.2.2.1 k‖ :=
          Finset.sum_le_sum fun r _ ↦ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (zStar.2.2.1 k) r
        _ = (Fintype.card m : ℝ) * ‖zStar.2.2.1 k‖ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card m : ℝ) * uMax :=
          mul_le_mul_of_nonneg_left hnorm_le (Nat.cast_nonneg _)
    calc
      (∑ k : Fin L, ∑ r : m, |zStar.2.2.1 k r|)
          ≤ ∑ _k : Fin L, (Fintype.card m : ℝ) * uMax := Finset.sum_le_sum fun k _ ↦ h1 k
      _ = (L : ℝ) * (Fintype.card m : ℝ) * uMax := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hnuCand_l1_le : (∑ k : Fin L, ∑ r : m, |zCand.2.2.1 k r|) ≤ P.maxNuBound := by
    have h0 := candidate_input_l1_le (by omega) hdim (by omega) hwMax_pos.le htraj_d hw_d
      hrho_canon hd_canon P.hGamma_pos.le hzF hdb_norm
    have hca_eq : cAlpha rhoA dBar N L L = P.cAL * wMax := by
      rw [P.hcAL]; exact cAlpha_canonical_eq_mul_wMax A_K wMax N L L
    rw [hca_eq, ← P.hcSL] at h0
    have h0' : (∑ k : Fin L, ∑ r : m, |zCand.2.2.1 k r|) ≤
        (∑ k : Fin L, ∑ r : m, |zStar.2.2.1 k r|) +
          P.Gamma * (P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma) := by
      dsimp only [zCand, candidateDecisionSF_def, dim, supSigma, M_cols] at *
      have heq_a : P.cAL * wMax * (∑ j : Fin (N + 1 - L), |zStar.1 j|) =
          P.cAL * (wMax * ∑ j : Fin (N + 1 - L), |zStar.1 j|) := by ring
      linarith only [h0, heq_a]
    rw [P.hmaxNuBound, P.hE_L]
    have h1 : P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) ≤
        P.cAL * (P.C_alpha * Real.sqrt wMax) :=
      mul_le_mul_of_nonneg_left ha_l1_le hcAL_nn
    have h2 : P.cSL * supSigma ≤ P.cSL * (P.C_sigma * Real.sqrt wMax) :=
      mul_le_mul_of_nonneg_left hsupSigma_le hcSL_nn
    have hsqrt_le_1 : Real.sqrt wMax ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hwMax_le_1
    have h3 : P.cAL * (wMax * ∑ j : Fin M_cols, |zStar.1 j|) + P.cSL * supSigma ≤
        (P.cAL * P.C_alpha + P.cSL * P.C_sigma) * Real.sqrt wMax := by
      have heq_b : P.cAL * (P.C_alpha * Real.sqrt wMax) + P.cSL * (P.C_sigma * Real.sqrt wMax) =
          (P.cAL * P.C_alpha + P.cSL * P.C_sigma) * Real.sqrt wMax := by ring
      linarith only [h1, h2, heq_b]
    have h4 : P.Gamma * ((P.cAL * P.C_alpha + P.cSL * P.C_sigma) * Real.sqrt wMax) ≤
        P.Gamma * (P.cAL * P.C_alpha + P.cSL * P.C_sigma) := by
      have hpos : 0 ≤ P.cAL * P.C_alpha + P.cSL * P.C_sigma := by positivity
      have hm := mul_le_mul_of_nonneg_left hsqrt_le_1 hpos
      have hm' := mul_le_mul_of_nonneg_left hm P.hGamma_pos.le
      linarith only [hm']
    have h3g := mul_le_mul_of_nonneg_left h3 P.hGamma_pos.le
    linarith only [h0', hnuStar_l1_le, h3g, h4]
  have halphaCand_l1_le : (∑ j : Fin M_cols, |zCand.1 j|) ≤ P.maxAlphaBound := by
    have h0 := candidate_alpha_l1_le (by omega) hdim hdim_lt_L hwMax_pos.le htraj_d hw_d
      hrho_canon hd_canon hcPe_le_self P.hGamma_pos.le hzF (candidateNuSF L dim zStar.2.2.1 nuDb)
    rw [hundist] at h0
    have hcand_a : zCand.1 = candidateAlphaSF nu_d xHat_d L N dim
        (candidateNuSF L dim zStar.2.2.1 nuDb) (xHatStar dim) := by
      dsimp only [zCand, xHatStar, nuExt, dim]
      rw [candidateDecisionSF_def, hzF.2.2.1]
    have hcand_nu : zCand.2.2.1 = candidateNuSF L dim zStar.2.2.1 nuDb := rfl
    rw [P.hmaxAlphaBound]
    have h0' : ∑ j : Fin M_cols, |zCand.1 j| ≤
        P.cPe * ((∑ k : Fin L, ∑ r : m, |zCand.2.2.1 k r|) +
          (dim : ℝ) * xMax + (dim : ℝ) * dBar dim) := by
      simpa only [hcand_a, hcand_nu] using h0
    have hd_le : dBar dim ≤ P.dd := by
      have heq : dBar dim = P.dd * wMax := by
        rw [P.hdd]; exact canonicalDisturbanceBound_eq_mul_wMax A_K wMax dim
      have hdd_nn : 0 ≤ P.dd := P.hdd.symm ▸ hdUnit_nn dim
      have hmul := mul_le_mul_of_nonneg_left hwMax_le_1 hdd_nn
      linarith only [heq, hmul]
    have hdim_nn : 0 ≤ (dim : ℝ) := Nat.cast_nonneg _
    have hsum_le :
        (∑ k : Fin L, ∑ r : m, |zCand.2.2.1 k r|) + (dim : ℝ) * xMax + (dim : ℝ) * dBar dim ≤
        P.maxNuBound + (dim : ℝ) * xMax + (dim : ℝ) * P.dd := by
      have h2 := mul_le_mul_of_nonneg_left hd_le hdim_nn
      linarith only [hnuCand_l1_le, h2]
    exact le_trans h0' (mul_le_mul_of_nonneg_left hsum_le P.hcPe_pos.le)
  have hundist' : undisturbedState (A + B * K) x_d w_d = xHat_d := hundist
  have hsigmaCand_le : ∀ k : Fin (L + 1), ‖zCand.2.1 k‖ ≤ P.maxSigmaBound * wMax := by
    intro k
    have h0 := candidate_sigma_linfty_le ((Matrix.isControllable_add_mul_iff K).mpr hAB)
      hdim (by omega) (by omega) hwMax_pos.le htraj_d hw_d hPE_L hd_canon
      (xBlock dim) dStep hdStep zStar nuDb
      (by rw [hzF.2.2.1]; exact hdb_zero)
      (by rw [hzF.2.2.1]; exact hxNext_eq) k
    rw [hundist'] at h0
    change ‖zCand.2.1 k‖ ≤ dBar N * (∑ j : Fin M_cols, |zCand.1 j|) + dBar dim at h0
    rw [P.hmaxSigmaBound]
    have hdN_eq : dBar N = P.dN * wMax := by
      rw [P.hdN]; exact canonicalDisturbanceBound_eq_mul_wMax A_K wMax N
    have hdd_eq : dBar dim = P.dd * wMax := by
      rw [P.hdd]; exact canonicalDisturbanceBound_eq_mul_wMax A_K wMax dim
    have hdN_nn : 0 ≤ P.dN := P.hdN.symm ▸ hdUnit_nn N
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left halphaCand_l1_le hdN_nn) hwMax_pos.le
    have heq : wMax * (P.dN * P.maxAlphaBound) + P.dd * wMax =
        (P.dN * P.maxAlphaBound + P.dd) * wMax := by ring
    have heq2 : P.dN * wMax * (∑ j : Fin M_cols, |zCand.1 j|) =
        wMax * (P.dN * (∑ j : Fin M_cols, |zCand.1 j|)) := by ring
    rw [hdN_eq, hdd_eq] at h0
    linarith only [h0, h1, heq, heq2]
  -- Tail state norm bound for k ≥ L - dim:
  have hxCand_tail_le : ∀ (k : Fin L), ¬ (k.1 < L - dim) →
      ‖zCand.2.2.2 k.castSucc‖ ≤ P.E_tail * Real.sqrt wMax := by
    intro k hk_ge
    have hk0 : ¬ (k.1 = 0) := by omega
    let j := k.1 - (L - dim)
    have hj_lt : j < dim := by omega
    have hx_eq : zCand.2.2.2 k.castSucc =
        openLoopPredictedState A_K B (xHatStar L)
          (fun i ↦ if hi : i < dim then nuDb ⟨i, hi⟩ else 0) j := by
      dsimp only [zCand, xHatStar, nuExt, dim, j]
      simp only [candidateDecisionSF_def, candidateXSF_def, hzF.2.2.1, Fin.val_castSucc,
        hk0, ↓reduceIte]
      by_cases hk_le : k.1 ≤ L - Fintype.card n
      · have hkj : k.1 - (L - Fintype.card n) = 0 := by omega
        have hkL : k.1 + Fintype.card n = L := by omega
        simp only [hk_le, ↓reduceIte, hkL, hkj, openLoopPredictedState_zero]
      · simp only [hk_le, ↓reduceIte]
        rw [openLoopPredictedState_def, openLoopPredictedState_def]
        rw [Matrix.controlTrajectory_eq_pow_add_sum]
        simp only [Matrix.mulVec_mulVec]
    rw [hx_eq]
    have h1 := openLoopPredictedState_norm_le A_K B (xHatStar L)
      (fun i ↦ if hi : i < dim then nuDb ⟨i, hi⟩ else 0) j P.rhoMax P.bMax
      (fun r hr ↦ le_trans (hrho_canon r) (by
        rw [P.hrhoMax]
        exact Finset.single_le_sum (fun s _ ↦ hrho_nn s) (Finset.mem_range.mpr (by omega))))
      (by rw [P.hbMax]; linarith) hrhoMax_nn hbMax_pos.le
    have hsum_nu : (∑ i ∈ Finset.range j, ∑ r : m,
        |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r|) ≤ P.Gamma * P.E_L * Real.sqrt wMax := by
      calc
        (∑ i ∈ Finset.range j, ∑ r : m, |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r|)
            ≤ ∑ i ∈ Finset.range dim, ∑ r : m, |(if hi : i < dim then nuDb ⟨i, hi⟩ else 0) r| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj_lt.le)
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        _ = ∑ i : Fin dim, ∑ r : m, |nuDb i r| := by
              rw [Finset.sum_fin_eq_sum_range]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hid : i < dim := Finset.mem_range.mp hi
              simp [hid]
        _ ≤ P.Gamma * P.E_L * Real.sqrt wMax := hnuDb_l1_le
    rw [P.hE_tail]
    have ha := mul_le_mul_of_nonneg_left hxHatL_le hrhoMax_nn
    have hb := mul_le_mul_of_nonneg_left hsum_nu (mul_nonneg hrhoMax_nn hbMax_pos.le)
    have heq : P.rhoMax * (P.E_L * Real.sqrt wMax) +
        P.rhoMax * P.bMax * (P.Gamma * P.E_L * Real.sqrt wMax) =
        (P.rhoMax * P.E_L + P.rhoMax * P.bMax * (P.Gamma * P.E_L)) * Real.sqrt wMax := by ring
    linarith only [h1, ha, hb, heq]
  -- Candidate feasibility at xBlock dim:
  have hEtail_nn : 0 ≤ P.E_tail := by
    rw [P.hE_tail]; have := P.hGamma_pos.le; positivity
  have hmaxNu_nn : 0 ≤ P.maxNuBound := by
    rw [P.hmaxNuBound]; have := P.hGamma_pos.le; positivity
  have hmaxA_nn : 0 ≤ P.maxAlphaBound := by
    have hdd_nn : 0 ≤ P.dd := P.hdd.symm ▸ hdUnit_nn dim
    rw [P.hmaxAlphaBound]; have := P.hcPe_pos.le; positivity
  have htailSX_nn : 0 ≤ P.tailSlackX := by
    rw [P.htailSlackX]; have := P.hAU; have := P.hAA; have := P.hAS; have := P.hAC
    positivity
  have htailSU_nn : 0 ≤ P.tailSlackU := by
    rw [P.htailSlackU]; have := P.hBU; have := P.hBA; have := P.hBS; have := P.hBC
    have := P.hGamma_pos.le; positivity
  have hcand_feas : zCand ∈ feasibleSetSF nu_d x_d K N L hdim rhoA dBar P.cPe P.Gamma xMax uMax kBar
      (xBlock dim) := by
    have hhb := candidate_hankel_and_boundary_sf ((Matrix.isControllable_add_mul_iff K).mpr hAB)
      hdim (by omega) (by omega) htraj_d hPE_L (xBlock dim) dStep zStar nuDb
      (by rw [hzF.2.2.1]; exact hdb_zero)
      (by rw [hzF.2.2.1]; exact hxNext_eq)
    rw [hundist'] at hhb
    refine ⟨hhb.1, hhb.2.1, hhb.2.2.1, hhb.2.2.2.1, ?_, ?_⟩
    · intro k
      by_cases hk : k.1 < L - dim
      · have hpre :=
          (candidate_prefix_constraints_sf ((Matrix.isControllable_add_mul_iff K).mpr hAB)
            hdim hdim_lt_L (by omega) hwMax_pos.le htraj_d hw_d hPE_L hrho_canon hd_canon
            hcPe_le_self P.hGamma_pos.le hkBar hzF (xBlock dim) dStep hdStep nuDb
            hdb_zero hdb_norm hxNext_eq k hk).1
        rw [hundist'] at hpre
        exact hpre
      · obtain ⟨h1, h2, h3, h4, _, _, _, _⟩ := P.htight_bnd wMax P.cPe hwMax_pos.le hwMax_le_1
          P.hcPe_pos.le hcpw_le_1 k.1
          (lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) (Nat.le_mul_of_pos_right (L + 1) hdim))
        have hdBar_eq : dBar = fun j ↦ canonicalDisturbanceBound A_K 1 j * wMax :=
          funext fun j ↦ canonicalDisturbanceBound_eq_mul_wMax A_K wMax j
        rw [← hdBar_eq] at h1 h2 h3 h4
        have h1' : aU dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 ≤
            P.AU * Real.sqrt wMax :=
          le_trans h1 (mul_le_mul_of_nonneg_left hcpw_le_sqrt P.hAU)
        have h2' : aAlpha dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 ≤
            P.AA * Real.sqrt wMax :=
          le_trans h2 (mul_le_mul_of_nonneg_left hwMax_le_sqrt P.hAA)
        have h4' : aC dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 ≤
            2 * P.AC * Real.sqrt wMax := by
          calc
            aC dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1
                ≤ P.AC * (wMax + P.cPe * wMax) := h4
            _ ≤ P.AC * (Real.sqrt wMax + Real.sqrt wMax) :=
                  mul_le_mul_of_nonneg_left (add_le_add hwMax_le_sqrt hcpw_le_sqrt) P.hAC
            _ = 2 * P.AC * Real.sqrt wMax := by ring
        have hx_k : ‖zCand.2.2.2 k.castSucc‖ ≤ P.E_tail * Real.sqrt wMax := hxCand_tail_le k hk
        have hnu_k : (∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r|) ≤ P.maxNuBound := hnuCand_l1_le
        have halpha_k : (∑ j : Fin M_cols, |zCand.1 j|) ≤ P.maxAlphaBound := halphaCand_l1_le
        have hsig_k : ‖zCand.2.1‖ ≤ P.maxSigmaBound * Real.sqrt wMax := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hmaxSigma_nn (Real.sqrt_nonneg _))]
          intro r
          have hm := mul_le_mul_of_nonneg_left hwMax_le_sqrt hmaxSigma_nn
          linarith only [hsigmaCand_le r, hm]
        have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have ha_nn : 0 ≤ ∑ j : Fin M_cols, |zCand.1 j| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hm1 := mul_le_mul h1' hnu_k hnu_nn (mul_nonneg P.hAU (Real.sqrt_nonneg _))
        have hm2 := mul_le_mul h2' halpha_k ha_nn (mul_nonneg P.hAA (Real.sqrt_nonneg _))
        have hm3 := mul_le_mul h3 hsig_k (norm_nonneg _) P.hAS
        have hLHS : ‖zCand.2.2.2 k.castSucc‖ +
            aU dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 *
              (∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r|) +
            aAlpha dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 *
              (∑ j : Fin M_cols, |zCand.1 j|) +
            aSigma dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 * ‖zCand.2.1‖ +
            aC dim N L hdim rhoA dBar P.cPe P.Gamma xMax k.1 ≤
            P.tailSlackX * Real.sqrt wMax := by
          rw [P.htailSlackX]
          have hAU_s :
              P.AU * Real.sqrt wMax * P.maxNuBound = P.AU * P.maxNuBound * Real.sqrt wMax := by
            ring
          have hAA_s : P.AA * Real.sqrt wMax * P.maxAlphaBound =
              P.AA * P.maxAlphaBound * Real.sqrt wMax := by ring
          have hAS_s : P.AS * (P.maxSigmaBound * Real.sqrt wMax) =
              P.AS * P.maxSigmaBound * Real.sqrt wMax := by ring
          have hsum_rhs :
              P.E_tail * Real.sqrt wMax + P.AU * P.maxNuBound * Real.sqrt wMax +
                P.AA * P.maxAlphaBound * Real.sqrt wMax +
                P.AS * P.maxSigmaBound * Real.sqrt wMax + 2 * P.AC * Real.sqrt wMax =
              (P.E_tail + P.AU * P.maxNuBound + P.AA * P.maxAlphaBound +
                P.AS * P.maxSigmaBound + 2 * P.AC) * Real.sqrt wMax := by ring
          linarith only [hx_k, hm1, hm2, hm3, h4', hAU_s, hAA_s, hAS_s, hsum_rhs]
        have hsqrt_b : Real.sqrt wMax ≤ xMax / (2 * (P.tailSlackX + 1)) := by
          have hw1 := hwMax_le_b1; rw [P.hb1] at hw1
          calc
            Real.sqrt wMax ≤ Real.sqrt ((xMax / (2 * (P.tailSlackX + 1))) ^ 2) :=
              Real.sqrt_le_sqrt hw1
            _ = xMax / (2 * (P.tailSlackX + 1)) := Real.sqrt_sq (by positivity)
        have hfin : P.tailSlackX * Real.sqrt wMax ≤ xMax := by
          have hden : 0 < 2 * (P.tailSlackX + 1) := by positivity
          have h1' := (le_div_iff₀ hden).mp hsqrt_b
          have h2' : P.tailSlackX * Real.sqrt wMax ≤ (P.tailSlackX + 1) * Real.sqrt wMax :=
            mul_le_mul_of_nonneg_right (by linarith only) (Real.sqrt_nonneg _)
          linarith only [h1', h2', hxMax]
        exact le_trans hLHS hfin
    · intro k
      by_cases hk : k.1 < L - dim
      · have hpre :=
          (candidate_prefix_constraints_sf ((Matrix.isControllable_add_mul_iff K).mpr hAB)
            hdim hdim_lt_L (by omega) hwMax_pos.le htraj_d hw_d hPE_L hrho_canon hd_canon
            hcPe_le_self P.hGamma_pos.le hkBar hzF (xBlock dim) dStep hdStep nuDb
            hdb_zero hdb_norm hxNext_eq k hk).2
        rw [hundist'] at hpre
        exact hpre
      · obtain ⟨_, _, _, _, h5, h6, h7, h8⟩ := P.htight_bnd wMax P.cPe hwMax_pos.le hwMax_le_1
          P.hcPe_pos.le hcpw_le_1 k.1
          (lt_of_lt_of_le (Nat.lt_succ_of_lt k.2) (Nat.le_mul_of_pos_right (L + 1) hdim))
        have hdBar_eq : dBar = fun j ↦ canonicalDisturbanceBound A_K 1 j * wMax :=
          funext fun j ↦ canonicalDisturbanceBound_eq_mul_wMax A_K wMax j
        rw [← hdBar_eq] at h5 h6 h7 h8
        have h5' : bU dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 ≤
            P.BU * Real.sqrt wMax :=
          le_trans h5 (mul_le_mul_of_nonneg_left hcpw_le_sqrt P.hBU)
        have h6' : bAlpha dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 ≤
            P.BA * Real.sqrt wMax :=
          le_trans h6 (mul_le_mul_of_nonneg_left hwMax_le_sqrt P.hBA)
        have h8' : bC dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 ≤
            2 * P.BC * Real.sqrt wMax := by
          calc
            bC dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1
                ≤ P.BC * (wMax + P.cPe * wMax) := h8
            _ ≤ P.BC * (Real.sqrt wMax + Real.sqrt wMax) :=
                  mul_le_mul_of_nonneg_left (add_le_add hwMax_le_sqrt hcpw_le_sqrt) P.hBC
            _ = 2 * P.BC * Real.sqrt wMax := by ring
        have hx_k : ‖zCand.2.2.2 k.castSucc‖ ≤ P.E_tail * Real.sqrt wMax := hxCand_tail_le k hk
        have hnu_tot : (∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r|) ≤ P.maxNuBound := hnuCand_l1_le
        have halpha_k : (∑ j : Fin M_cols, |zCand.1 j|) ≤ P.maxAlphaBound := halphaCand_l1_le
        have hnu_k : ‖zCand.2.2.1 k‖ ≤ P.Gamma * P.E_L * Real.sqrt wMax := by
          have hk' : ¬ k.1 < L - Fintype.card n := hk
          let jIdx : Fin (Fintype.card n) := ⟨k.1 - (L - Fintype.card n), by omega⟩
          have hdef : zCand.2.2.1 k = nuDb jIdx := by
            simp only [zCand, candidateDecisionSF_def, candidateNuSF_def]
            exact dite_eq_right (fun h ↦ False.elim (hk' h))
          have hrhs_nn : 0 ≤ P.Gamma * P.E_L * Real.sqrt wMax :=
            mul_nonneg (mul_nonneg P.hGamma_pos.le hEL_nn) (Real.sqrt_nonneg _)
          rw [hdef, pi_norm_le_iff_of_nonneg hrhs_nn]
          intro r
          have h1 : |nuDb jIdx r| ≤ ∑ r' : m, |nuDb jIdx r'| :=
            Finset.single_le_sum (f := fun r' : m ↦ |nuDb jIdx r'|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
          have h2 : (∑ r' : m, |nuDb jIdx r'|) ≤
              ∑ j : Fin (Fintype.card n), ∑ r' : m, |nuDb j r'| :=
            Finset.single_le_sum (f := fun j : Fin (Fintype.card n) ↦ ∑ r' : m, |nuDb j r'|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ jIdx)
          simpa [Real.norm_eq_abs] using le_trans h1 (le_trans h2 hnuDb_l1_le)
        have hsig_k : ‖zCand.2.1‖ ≤ P.maxSigmaBound * Real.sqrt wMax := by
          rw [pi_norm_le_iff_of_nonneg (mul_nonneg hmaxSigma_nn (Real.sqrt_nonneg _))]
          intro r
          have hm := mul_le_mul_of_nonneg_left hwMax_le_sqrt hmaxSigma_nn
          linarith only [hsigmaCand_le r, hm]
        have hKx_k : ‖K *ᵥ zCand.2.2.2 k.castSucc‖ ≤ kBar * (P.E_tail * Real.sqrt wMax) :=
          le_trans (Matrix.norm_mulVec_le_maxRowL1Norm_mul K _)
            (mul_le_mul hkBar hx_k (norm_nonneg _) hkBar_nn)
        have hnu_nn : 0 ≤ ∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r| :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have ha_nn : 0 ≤ ∑ j : Fin M_cols, |zCand.1 j| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hm5 := mul_le_mul h5' hnu_tot hnu_nn (mul_nonneg P.hBU (Real.sqrt_nonneg _))
        have hm6 := mul_le_mul h6' halpha_k ha_nn (mul_nonneg P.hBA (Real.sqrt_nonneg _))
        have hm7 := mul_le_mul h7 hsig_k (norm_nonneg _) P.hBS
        have hLHS : ‖zCand.2.2.1 k‖ +
            bU dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 *
              (∑ j : Fin L, ∑ r : m, |zCand.2.2.1 j r|) +
            bAlpha dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 *
              (∑ j : Fin M_cols, |zCand.1 j|) +
            bSigma dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 * ‖zCand.2.1‖ +
            bC dim N L hdim rhoA dBar P.cPe P.Gamma xMax kBar k.1 +
            ‖K *ᵥ zCand.2.2.2 k.castSucc‖ ≤
            P.tailSlackU * Real.sqrt wMax := by
          rw [P.htailSlackU]
          have hBU_s :
              P.BU * Real.sqrt wMax * P.maxNuBound = P.BU * P.maxNuBound * Real.sqrt wMax := by
            ring
          have hBA_s : P.BA * Real.sqrt wMax * P.maxAlphaBound =
              P.BA * P.maxAlphaBound * Real.sqrt wMax := by ring
          have hBS_s : P.BS * (P.maxSigmaBound * Real.sqrt wMax) =
              P.BS * P.maxSigmaBound * Real.sqrt wMax := by ring
          have hsum_rhs :
              P.Gamma * P.E_L * Real.sqrt wMax + P.BU * P.maxNuBound * Real.sqrt wMax +
                P.BA * P.maxAlphaBound * Real.sqrt wMax +
                P.BS * P.maxSigmaBound * Real.sqrt wMax + 2 * P.BC * Real.sqrt wMax +
                kBar * (P.E_tail * Real.sqrt wMax) =
              (P.Gamma * P.E_L + P.BU * P.maxNuBound + P.BA * P.maxAlphaBound +
                P.BS * P.maxSigmaBound + 2 * P.BC + kBar * P.E_tail) * Real.sqrt wMax := by
            ring
          linarith only [hnu_k, hm5, hm6, hm7, h8', hKx_k, hBU_s, hBA_s, hBS_s, hsum_rhs]
        have hsqrt_b : Real.sqrt wMax ≤ uMax / (2 * (P.tailSlackU + 1)) := by
          have hw2 := hwMax_le_b2; rw [P.hb2] at hw2
          calc
            Real.sqrt wMax ≤ Real.sqrt ((uMax / (2 * (P.tailSlackU + 1))) ^ 2) :=
              Real.sqrt_le_sqrt hw2
            _ = uMax / (2 * (P.tailSlackU + 1)) := Real.sqrt_sq (by positivity)
        have hfin : P.tailSlackU * Real.sqrt wMax ≤ uMax := by
          have hden : 0 < 2 * (P.tailSlackU + 1) := by positivity
          have h1' := (le_div_iff₀ hden).mp hsqrt_b
          have h2' : P.tailSlackU * Real.sqrt wMax ≤ (P.tailSlackU + 1) * Real.sqrt wMax :=
            mul_le_mul_of_nonneg_right (by linarith only) (Real.sqrt_nonneg _)
          linarith only [h1', h2', huMax]
        exact le_trans hLHS hfin
  -- Cost decay J^*(xBlock dim) ≤ rho * J^*(x_t) + (1 - rho) * (betaSlope * wMax):
  have hcost_decay := cost_decay_block_sf hQ hR hdim hdim_lt_L hLN hxHat_d hxMax hV P
    hwMax_pos hwMax_le_wBar hw_d hdb_origin x_t zStar hzStar hzObj
    (xBlock dim) dStep hdStep nuDb hdb_norm hxNext_eq
    halphaCand_l1_le hsigmaCand_le hcand_feas
  exact ⟨zStar, xBlock, hzStar, hxBlock0, hxBlock_step, hblock_constr,
    ⟨zCand, hcand_feas⟩, hcost_decay⟩

end BlockStepSF

end Papers.arxiv_2203_07055
