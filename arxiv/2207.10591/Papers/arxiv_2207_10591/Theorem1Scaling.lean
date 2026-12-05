module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Barzegar Khalilsarai, Yi Song, Tianyu
   Yang, Giuseppe Caire, "FDD Massive MIMO Channel Training Optimal Rate Distortion Bounds and
   the Efficiency of one-shot Schemes", arXiv:2207.10591 (v1), https://arxiv.org/abs/2207.10591.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10591.OperationalAchievability

/-!
# Theorem 1: Fundamental Operational & Information Rate-Distortion QSE Scaling

This module completes the formalization of Theorem 1 of `arXiv:2207.10591v1` under standard Lean
axioms, establishing
both the operational block-coding distortion-rate scaling of `remoteOpDistortionRate` and the
matching information-theoretic `remoteInfoDistortionRate` scaling and universal converse:

* **Operational-vs-informational bounds**: `remoteInfoDistortionRate_le_remoteOpDistortionRate`,
  `remoteOpDistortionRate_le_trace`, and `remoteOpDistortionRate_le_ecsq_block`.
* **Operational distortion-rate scaling**: `remoteOpDistortionRate_scaling_of_posDef` and
  `remoteOpDistortionRate_scaling_of_lt`.
* **Main theorems**: `thm_rate_asymp` (wideband isotropic pilots),
  `thm_rate_asymp_ofdm` (frequency-selective multi-subcarrier OFDM pilots under
  `HasOFDMPilotObservability`, without requiring `r ≤ T_p`), and
  `thm_rate_asymp_ofdm_of_posDef_le` (the `r ≤ T_p` positive-definite Gram specialization).

## Source correspondence

Formalizes Section `\label{sec:RD_LB}` (Theorem `\label{thm:rate_asymp}`, equation
`\label{eq:decay_exponent_ub}`) and Appendix A in
`main-one-col.tex` (`arXiv:2207.10591v1`).

## Formalization Notes

See `README.md#formalization-notes` for verified strict-vs-non-strict boundary conditions
(`β_tr = r`, `β_fb = r`) and the nats-vs-bits conversion factor `Real.log 2`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Operational distortion-rate inequalities for `channelPilotJointMeasure` -/

private lemma uplinkBitBudget_one_one_one_rpow_sub_one {R_bits : ℝ} :
    uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) = R_bits := by
  rw [uplinkBitBudget_def, uplinkCapacity_def]
  have hpow : 1 + (1 : ℝ) * 1 * ((2 : ℝ) ^ R_bits - 1) = (2 : ℝ) ^ R_bits := by ring
  rw [Nat.cast_one, one_mul, hpow, Real.logb_rpow zero_lt_two (by norm_num)]

/-- **Operational converse on `remoteOpDistortionRate`**: for any nonnegative rate `R_bits`
(in bits), the operational remote distortion-rate function on `channelPilotJointMeasure` is
lower-bounded by the informational remote distortion-rate function at `R_bits * Real.log 2`
nats. -/
theorem remoteInfoDistortionRate_le_remoteOpDistortionRate {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_bits : ℝ} (hR : 0 ≤ R_bits) :
    InformationTheory.remoteInfoDistortionRate (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) (R_bits * Real.log 2) ≤
      InformationTheory.remoteOpDistortionRate (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) R_bits := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hne : { D : ℝ | InformationTheory.IsAchievableRemoteRD
      (channelPilotJointMeasure μ SigmaH Xtr) (InformationTheory.sqEuclideanDist n)
      R_bits D }.Nonempty :=
    ⟨SigmaH.trace.re, (isAchievableRemoteRD_zero_rate μ hSigma Xtr).mono_rate hR⟩
  rw [InformationTheory.remoteOpDistortionRate_def,
    lem_remoteInfoDistortionRate_eq μ hSigma Xtr (mul_nonneg hR hlog2.le),
    mul_div_cancel_right₀ _ hlog2.ne']
  refine le_csInf hne fun D hD ↦ ?_
  have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ R_bits :=
    Real.one_le_rpow one_le_two hR
  have hsnr_nn : 0 ≤ (2 : ℝ) ^ R_bits - 1 := sub_nonneg.mpr h1le
  have hbud_eq : uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) = R_bits :=
    uplinkBitBudget_one_one_one_rpow_sub_one
  have hbud_nn : 0 ≤ uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) := by
    rw [hbud_eq]; exact hR
  simpa only [hbud_eq] using
    remote_op_distortion_lower_bound hbud_nn μ hSigma Xtr hD hbud_eq.ge

/-- **Zero-rate upper bound on `remoteOpDistortionRate`**: for every `R_bits ≥ 0`,
`remoteOpDistortionRate` is at most the prior channel trace `SigmaH.trace.re`. -/
theorem remoteOpDistortionRate_le_trace {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_bits : ℝ} (hR : 0 ≤ R_bits) :
    InformationTheory.remoteOpDistortionRate (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) R_bits ≤
      SigmaH.trace.re := by
  rw [InformationTheory.remoteOpDistortionRate_def]
  have hbdd : BddBelow { D : ℝ | InformationTheory.IsAchievableRemoteRD
      (channelPilotJointMeasure μ SigmaH Xtr) (InformationTheory.sqEuclideanDist n)
      R_bits D } := by
    refine ⟨0, fun D hD ↦ ?_⟩
    have hle := InformationTheory.remoteInfoDistortionRate_nonneg
      (channelPilotJointMeasure μ SigmaH Xtr) (d := InformationTheory.sqEuclideanDist n)
      (fun x z ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (R_bits * Real.log 2)
    have hlow : InformationTheory.remoteInfoDistortionRate
        (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) (R_bits * Real.log 2) ≤ D := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      rw [lem_remoteInfoDistortionRate_eq μ hSigma Xtr (mul_nonneg hR hlog2.le),
        mul_div_cancel_right₀ _ hlog2.ne']
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ R_bits := Real.one_le_rpow one_le_two hR
      have hbud_eq : uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) = R_bits :=
        uplinkBitBudget_one_one_one_rpow_sub_one
      have hbud_nn : 0 ≤ uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) := by
        rw [hbud_eq]; exact hR
      simpa only [hbud_eq] using
        remote_op_distortion_lower_bound hbud_nn μ hSigma Xtr hD hbud_eq.ge
    exact hle.trans hlow
  exact csInf_le hbdd ((isAchievableRemoteRD_zero_rate μ hSigma Xtr).mono_rate hR)

/-- **Deterministic ECSQ block-coding upper bound on `remoteOpDistortionRate`**: whenever
`opBlockExcessPerMode * r < R_bits` and `0 < (mmseCovariance SigmaH Xtr).trace.re`,
`remoteOpDistortionRate` at `R_bits` is at most `mmseDistortion + 3 * Dq` where
`Dq = gaussianDistortionRate lam_hat (R_bits - opBlockExcessPerMode * r)`. -/
theorem remoteOpDistortionRate_le_ecsq_block {n r p : ℕ} (μ : Fin n → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_bits : ℝ}
    (hR : opBlockExcessPerMode * (r : ℝ) < R_bits)
    (hChat_pos : 0 < (mmseCovariance SigmaH Xtr).trace.re) :
    let hSigma_psd := posSemidef_spectral_cov hlam hSigma
    let lam_hat := (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
    let Dq := InformationTheory.gaussianDistortionRate lam_hat
      (R_bits - opBlockExcessPerMode * (r : ℝ))
    InformationTheory.remoteOpDistortionRate (channelPilotJointMeasure μ SigmaH Xtr)
        (InformationTheory.sqEuclideanDist n) R_bits ≤
      mmseDistortion SigmaH Xtr + 3 * Dq := by
  intro hSigma_psd lam_hat Dq
  rw [InformationTheory.remoteOpDistortionRate_def]
  have hR_nn : 0 ≤ R_bits := by
    have h0 : 0 ≤ opBlockExcessPerMode * (r : ℝ) := by
      norm_num [opBlockExcessPerMode_def]
    linarith
  have hbdd : BddBelow { D : ℝ | InformationTheory.IsAchievableRemoteRD
      (channelPilotJointMeasure μ SigmaH Xtr) (InformationTheory.sqEuclideanDist n)
      R_bits D } := by
    refine ⟨0, fun D hD ↦ ?_⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ R_bits := Real.one_le_rpow one_le_two hR_nn
    have hbud_eq : uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) = R_bits :=
      uplinkBitBudget_one_one_one_rpow_sub_one
    have hbud_nn : 0 ≤ uplinkBitBudget 1 1 1 ((2 : ℝ) ^ R_bits - 1) := by
      rw [hbud_eq]; exact hR_nn
    have hlow := remote_op_distortion_lower_bound hbud_nn μ hSigma_psd Xtr hD hbud_eq.ge
    have hinfo_nn := InformationTheory.remoteInfoDistortionRate_nonneg
      (channelPilotJointMeasure μ SigmaH Xtr) (d := InformationTheory.sqEuclideanDist n)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (R_bits * Real.log 2)
    rw [lem_remoteInfoDistortionRate_eq μ hSigma_psd Xtr (mul_nonneg hR_nn hlog2.le),
      mul_div_cancel_right₀ _ hlog2.ne'] at hinfo_nn
    rw [hbud_eq] at hlow
    exact hinfo_nn.trans hlow
  exact csInf_le hbdd (isAchievableRemoteRD_ecsq_block μ hlam hSigma Xtr hR hChat_pos)

/-! ### 2. Operational distortion-rate scaling (`remoteOpDistortionRate`) -/

/-- **Full-rank operational distortion-rate scaling**: when `0 < M`, `0 < r`, `r ≤ β_tr`, `0 < κ`,
`Uhᴴ * Uh = 1`, `∀ i, 0 < lam i`, and `((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`, the operational
remote distortion-rate `remoteOpDistortionRate` at `uplinkBitBudget M κ β_fb snrDL` scales as
`Θ(snrDL ^ (-rdQSE r β_tr β_fb))` with QSE `rdQSE r β_tr β_fb`. -/
theorem remoteOpDistortionRate_scaling_of_posDef {M n r β_tr β_fb : ℕ} (hM : 0 < M)
    (hr : 0 < r) (hle : r ≤ β_tr) {κ : ℝ} (hκ : 0 < κ) (μ : Fin n → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (hfull : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    let d_op : ℝ → ℝ := fun snrDL ↦
      InformationTheory.remoteOpDistortionRate
        (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (InformationTheory.sqEuclideanDist n) (uplinkBitBudget M κ β_fb snrDL)
    HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
      HasQualityScalingExponent d_op (rdQSE r β_tr β_fb) := by
  intro d_op
  have hSigma_psd : SigmaH.PosSemidef := posSemidef_spectral_cov hlam hSigma
  have htr_pos : 0 < SigmaH.trace.re := by
    obtain ⟨_, _, hdist0⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma
      (0 : Matrix (Fin n) (Fin β_tr) ℂ)
    have h0_eq : mmseDistortion SigmaH (0 : Matrix (Fin n) (Fin β_tr) ℂ) = SigmaH.trace.re := by
      simp [mmseDistortion_def, mmseCovariance_def]
    rw [← h0_eq, hdist0, mmseGramMatrix_def]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one,
      Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨hinfo_asymp, _⟩ :=
    remoteDistortionRate_scaling_of_posDef (M := M) (β_fb := β_fb) hM hr hle hκ μ hUh hlam hSigma
      X₀ hfull
  obtain ⟨c₁, _, x₁, hc₁, _, hx₁, hb₁⟩ := hinfo_asymp
  rcases Nat.eq_zero_or_pos β_fb with rfl | hβfb
  · have hqse0 : rdQSE r β_tr 0 = 0 := by
      simp [rdQSE_def, hle]
    have hasymp : HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr 0)) := by
      refine ⟨c₁, SigmaH.trace.re, max x₁ 1, hc₁, htr_pos,
        lt_of_lt_of_le hx₁ (le_max_left _ _), fun snrDL hsnr ↦ ?_⟩
      have hx₁_le : x₁ ≤ snrDL := le_trans (le_max_left _ _) hsnr
      have h1_le : 1 ≤ snrDL := le_trans (le_max_right _ _) hsnr
      have hrpow_eq : snrDL ^ (-rdQSE r β_tr 0) = 1 := by
        rw [hqse0, neg_zero, Real.rpow_zero]
      have hbud0 : uplinkBitBudget M κ 0 snrDL = 0 := by
        simp [uplinkBitBudget_def]
      have hlo_info := (hb₁ snrDL hx₁_le).1
      dsimp only [d_op] at hlo_info ⊢
      rw [hrpow_eq, hbud0] at hlo_info ⊢
      have hlo_op := remoteInfoDistortionRate_le_remoteOpDistortionRate μ hSigma_psd
        ((Real.sqrt snrDL : ℂ) • X₀) (R_bits := 0) le_rfl
      have hhi_op := remoteOpDistortionRate_le_trace μ hSigma_psd
        ((Real.sqrt snrDL : ℂ) • X₀) (R_bits := 0) le_rfl
      rw [zero_mul] at hlo_info hlo_op
      exact ⟨hlo_info.trans hlo_op, by linarith⟩
    exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling hasymp⟩
  · have htend : Filter.Tendsto (fun snrDL ↦ uplinkBitBudget M κ β_fb snrDL)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (Nat.cast_pos.mpr hβfb) (tendsto_uplinkCapacity_atTop hM hκ)
    obtain ⟨x_R, hx_R⟩ :=
      Filter.eventually_atTop.mp (htend.eventually_gt_atTop (opBlockExcessPerMode * (r : ℝ)))
    obtain ⟨c₀, hc₀, hgrd_ge⟩ :=
      gaussianDistortionRate_mmseCovariance_ge_of_posDef hr hUh hlam hSigma X₀ hfull
    obtain ⟨hmmse_asymp, _⟩ := mmseDistortion_scaling_of_posDef hr hUh hlam hSigma X₀ hfull
    obtain ⟨_, c_mmse, x_m, _, hc_mmse, hx_m, hb_m⟩ := hmmse_asymp
    have hbase := hasAsympScaling_one_add_mul_rpow (mul_pos (Nat.cast_pos.mpr hM) hκ)
      ((β_fb : ℝ) / (r : ℝ))
    obtain ⟨_, c_pow, x_p, _, hc_pow, hx_p, hb_p⟩ := hbase
    let C_q : ℝ := 3 * (r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ opBlockExcessPerMode * c_pow
    let x₀ : ℝ := max (max x₁ 1) (max x_R (max x_m x_p))
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le one_pos ((le_max_right x₁ 1).trans (le_max_left _ _))
    have hasymp : HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) := by
      refine ⟨c₁, c_mmse + C_q, x₀, hc₁, by positivity, hx₀_pos, fun snrDL hsnr ↦ ?_⟩
      have hx₁_le : x₁ ≤ snrDL :=
        le_trans ((le_max_left x₁ 1).trans (le_max_left _ _)) hsnr
      have h1_le : 1 ≤ snrDL :=
        le_trans ((le_max_right x₁ 1).trans (le_max_left _ _)) hsnr
      have hxR_le : x_R ≤ snrDL :=
        le_trans ((le_max_left x_R _).trans (le_max_right _ _)) hsnr
      have hxm_le : x_m ≤ snrDL :=
        le_trans (((le_max_left x_m x_p).trans (le_max_right x_R _)).trans
          (le_max_right _ _)) hsnr
      have hxp_le : x_p ≤ snrDL :=
        le_trans (((le_max_right x_m x_p).trans (le_max_right x_R _)).trans
          (le_max_right _ _)) hsnr
      have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
        mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le (by linarith))
      let Xtr := (Real.sqrt snrDL : ℂ) • X₀
      have hlo_op : c₁ * snrDL ^ (-rdQSE r β_tr β_fb) ≤ d_op snrDL :=
        (hb₁ snrDL hx₁_le).1.trans
          (remoteInfoDistortionRate_le_remoteOpDistortionRate μ hSigma_psd Xtr hbud_nn)
      have hR_gt : opBlockExcessPerMode * (r : ℝ) < uplinkBitBudget M κ β_fb snrDL :=
        hx_R snrDL hxR_le
      have hChat_pos : 0 < (mmseCovariance SigmaH Xtr).trace.re := by
        have hge := hgrd_ge snrDL h1_le 0 le_rfl
        rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl] at hge
        have hChat_psd := mmseCovariance_posSemidef hSigma_psd Xtr
        have hsum_eq :
            (∑ i : Fin n, max 0 (hChat_psd.isHermitian.eigenvalues i)) =
              (mmseCovariance SigmaH Xtr).trace.re := by
          have h1 :
              (∑ i : Fin n, max 0 (hChat_psd.isHermitian.eigenvalues i)) =
                ∑ i : Fin n, hChat_psd.isHermitian.eigenvalues i :=
            Finset.sum_congr rfl fun i _ ↦ max_eq_right (hChat_psd.eigenvalues_nonneg i)
          rw [h1]
          exact sum_eigenvalues_eq_trace_re_op hChat_psd
        rw [hsum_eq] at hge
        have hpos_lhs : 0 < (r : ℝ) * c₀ * (2 : ℝ) ^ (-(0 : ℝ) / (r : ℝ)) := by positivity
        linarith
      have hup_ecsq :=
        remoteOpDistortionRate_le_ecsq_block μ hlam hSigma Xtr hR_gt hChat_pos
      have hReff_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ) :=
        sub_nonneg.mpr hR_gt.le
      have hgrd_up := gaussianDistortionRate_mmseCovariance_le hr hlam hSigma Xtr hReff_nn
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      have hexp_eq :
          -(uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ)) / (r : ℝ) =
            opBlockExcessPerMode + (-uplinkBitBudget M κ β_fb snrDL / (r : ℝ)) := by
        field_simp [hr_ne]; ring
      have hpow_split :
          (2 : ℝ) ^ (-(uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ)) /
              (r : ℝ)) =
            (2 : ℝ) ^ opBlockExcessPerMode *
              (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := by
        rw [hexp_eq, Real.rpow_add zero_lt_two,
          rpow_neg_uplinkBitBudget_div hκ (by linarith)]
      have hmmse_up : mmseDistortion SigmaH Xtr ≤ c_mmse * snrDL ^ (-rdQSE r β_tr β_fb) := by
        have h1 : mmseDistortion SigmaH Xtr ≤ c_mmse * snrDL ^ (-1 : ℝ) := by
          simpa only [Real.rpow_neg_one] using (hb_m snrDL hxm_le).2
        have hpow_le : snrDL ^ (-1 : ℝ) ≤ snrDL ^ (-rdQSE r β_tr β_fb) := by
          refine Real.rpow_le_rpow_of_exponent_le h1_le ?_
          simp only [rdQSE_def, hle, ↓reduceIte, neg_le_neg_iff]
          exact min_le_left 1 _
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_le hc_mmse.le)
      have hq_up :
          3 * InformationTheory.gaussianDistortionRate
              (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
              (uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ)) ≤
            C_q * snrDL ^ (-rdQSE r β_tr β_fb) := by
        have hpow1 : (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) ≤
            c_pow * snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) := (hb_p snrDL hxp_le).2
        have hpow2 : snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) ≤ snrDL ^ (-rdQSE r β_tr β_fb) := by
          refine Real.rpow_le_rpow_of_exponent_le h1_le ?_
          simp only [rdQSE_def, hle, ↓reduceIte, neg_le_neg_iff]
          exact min_le_right 1 _
        rw [hpow_split] at hgrd_up
        calc
          3 * InformationTheory.gaussianDistortionRate
                (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
                (uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ))
              ≤ 3 * ((r : ℝ) * SigmaH.trace.re *
                  ((2 : ℝ) ^ opBlockExcessPerMode *
                    (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))))) :=
                mul_le_mul_of_nonneg_left hgrd_up (by norm_num)
          _ = 3 * (r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ opBlockExcessPerMode *
                (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := by ring
          _ ≤ 3 * (r : ℝ) * SigmaH.trace.re * (2 : ℝ) ^ opBlockExcessPerMode *
                (c_pow * snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
          _ = C_q * snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) := by dsimp only [C_q]; ring
          _ ≤ C_q * snrDL ^ (-rdQSE r β_tr β_fb) :=
              mul_le_mul_of_nonneg_left hpow2 (by positivity)
      refine ⟨hlo_op, hup_ecsq.trans ?_⟩
      calc
        mmseDistortion SigmaH Xtr +
            3 * InformationTheory.gaussianDistortionRate
              (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
              (uplinkBitBudget M κ β_fb snrDL - opBlockExcessPerMode * (r : ℝ))
            ≤ c_mmse * snrDL ^ (-rdQSE r β_tr β_fb) + C_q * snrDL ^ (-rdQSE r β_tr β_fb) :=
              add_le_add hmmse_up hq_up
        _ = (c_mmse + C_q) * snrDL ^ (-rdQSE r β_tr β_fb) := by ring
    exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling hasymp⟩

/-- **Rank-deficient operational distortion-rate converse**: whenever `β_tr < r`, for EVERY
normalized pilot matrix `X₀`, `remoteOpDistortionRate` at `uplinkBitBudget M κ β_fb snrDL` scales
as `Θ(1)` with QSE `0`. -/
theorem remoteOpDistortionRate_scaling_of_lt {M n r β_tr β_fb : ℕ} (hr : 0 < r) (hlt : β_tr < r)
    {κ : ℝ} (hκ : 0 ≤ κ) (μ : Fin n → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) :
    let d_op : ℝ → ℝ := fun snrDL ↦
      InformationTheory.remoteOpDistortionRate
        (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (InformationTheory.sqEuclideanDist n) (uplinkBitBudget M κ β_fb snrDL)
    HasAsympScaling d_op (fun _ ↦ 1) ∧ HasQualityScalingExponent d_op 0 := by
  intro d_op
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma
    (0 : Matrix (Fin n) (Fin β_tr) ℂ)
  have htr_pos : 0 < SigmaH.trace.re := by
    obtain ⟨_, _, hdist0⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma
      (0 : Matrix (Fin n) (Fin β_tr) ℂ)
    have h0_eq : mmseDistortion SigmaH (0 : Matrix (Fin n) (Fin β_tr) ℂ) = SigmaH.trace.re := by
      simp [mmseDistortion_def, mmseCovariance_def]
    rw [← h0_eq, hdist0, mmseGramMatrix_def]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, inv_one, Matrix.mul_one,
      Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]
    exact Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  obtain ⟨hinfo_asymp, _⟩ := remoteDistortionRate_scaling_of_lt (M := M) (β_fb := β_fb) hr hlt
    hκ μ hUh hlam hSigma X₀
  obtain ⟨c₁, _, x₀, hc₁, _, hx₀, hb⟩ := hinfo_asymp
  have hasymp : HasAsympScaling d_op (fun _ ↦ 1) := by
    refine ⟨c₁, SigmaH.trace.re, max x₀ 1, hc₁, htr_pos,
      lt_of_lt_of_le hx₀ (le_max_left _ _), fun snrDL hsnr ↦ ?_⟩
    have hx₀_le : x₀ ≤ snrDL := le_trans (le_max_left _ _) hsnr
    have h1_le : 1 ≤ snrDL := le_trans (le_max_right _ _) hsnr
    have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ (by linarith))
    have hlo_info := (hb snrDL hx₀_le).1
    have hlo_op := remoteInfoDistortionRate_le_remoteOpDistortionRate μ hSigma_psd
      ((Real.sqrt snrDL : ℂ) • X₀) hbud_nn
    have hhi_op := remoteOpDistortionRate_le_trace μ hSigma_psd
      ((Real.sqrt snrDL : ℂ) • X₀) hbud_nn
    refine ⟨?_, ?_⟩
    · simpa only [mul_one] using hlo_info.trans hlo_op
    · simpa only [mul_one] using hhi_op
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [neg_zero, Real.rpow_zero] using hasymp

/-! ### 3. Theorem 1 (`thm_rate_asymp` and `thm_rate_asymp_ofdm`) -/

/-- **Theorem 1 (`\label{thm:rate_asymp}`, `\label{eq:decay_exponent_ub}` — Fundamental
Rate-Distortion Quality Scaling Exponent, Wideband Isotropic Pilots)**:
for a rank-`r` MIMO-OFDM channel `SigmaH = Uh * diagonal lam * Uhᴴ` with `0 < M`, `0 < r`,
`0 < κ`, `Uhᴴ * Uh = 1`, and `∀ i, 0 < lam i`:
1. Under `isotropicPilotMeasure M N β_tr 1`, for `a.e. X₀`, the remote information distortion-rate
   `D_h^r(β_fb * C_ul(snrDL))` scales as `Θ(snrDL ^ (-rdQSE r β_tr β_fb))` with optimal QSE
   `rdQSE r β_tr β_fb = 1{β_tr ≥ r} * min(1, β_fb / r)`.
2. Under `isotropicPilotMeasure M N β_tr 1`, for `a.e. X₀`, the operational remote
   distortion-rate `remoteOpDistortionRate` at `uplinkBitBudget M κ β_fb snrDL` also scales as
   `Θ(snrDL ^ (-rdQSE r β_tr β_fb))` with QSE `rdQSE r β_tr β_fb`.
3. For EVERY pilot matrix `X₀` and EVERY operationally achievable remote rate-distortion family
   `(R(snrDL), D(snrDL))` with `R(snrDL) ≤ uplinkBitBudget M κ β_fb snrDL`, the operational
   distortion `D(snrDL)` is lower-bounded by `D_h^r(β_fb * C_ul(snrDL))` for all `snrDL ≥ 0`. -/
theorem thm_rate_asymp {M N r β_tr β_fb : ℕ} (hM : 0 < M) (hr : 0 < r) {κ : ℝ} (hκ : 0 < κ)
    (μ : Fin (M * N) → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i) :
    let e := channelIndexEquivFin M N
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1,
      let d_rd : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2)
      HasAsympScaling d_rd (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_rd (rdQSE r β_tr β_fb)) ∧
    (∀ᵐ X₀ ∂isotropicPilotMeasure M N β_tr 1,
      let d_op : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteOpDistortionRate
          (channelPilotJointMeasure μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL)
      HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_op (rdQSE r β_tr β_fb)) ∧
    (∀ (X₀ : Matrix (ChannelIndex M N) (Fin β_tr) ℂ) (R D : ℝ → ℝ),
      (∀ snrDL ≥ (0 : ℝ), R snrDL ≤ uplinkBitBudget M κ β_fb snrDL) →
      (∀ snrDL ≥ (0 : ℝ),
        InformationTheory.IsAchievableRemoteRD
          (channelPilotJointMeasure μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N)) (R snrDL) (D snrDL)) →
      ∀ snrDL ≥ (0 : ℝ),
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH
            ((Real.sqrt snrDL : ℂ) • X₀.submatrix e.symm id))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2) ≤ D snrDL) := by
  intro e Uh' SigmaH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    have hconj : Uh'ᴴ * Uh' = Uhᴴ * Uh := by
      ext i j
      simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
    exact hconj.trans hUh
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh' hlam (rfl : SigmaH = _)
    (0 : Matrix (Fin (M * N)) (Fin β_tr) ℂ)
  refine ⟨?_, ?_, fun X₀ R D hR hach snrDL hsnr ↦ ?_⟩
  · by_cases hle : r ≤ β_tr
    · have hUh_pos : (Uhᴴ * Uh).PosDef := by rw [hUh]; exact Matrix.PosDef.one
      filter_upwards [ae_posDef_isotropicPilotMeasure Uh hUh_pos hle] with X₀ hPos
      have hPos' : ((Uh'ᴴ * X₀.submatrix e.symm id) *
          (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ).PosDef := by
        have heq : (Uh'ᴴ * X₀.submatrix e.symm id) * (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ =
            (Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ := by
          have hmul : Uh'ᴴ * X₀.submatrix e.symm id = Uhᴴ * X₀ := by
            ext i j
            simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
              id_eq]
            exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
          rw [hmul]
        rwa [heq]
      exact remoteDistortionRate_scaling_of_posDef hM hr hle hκ μ hUh' hlam rfl _ hPos'
    · refine ae_of_all _ fun X₀ ↦ ?_
      have hres := remoteDistortionRate_scaling_of_lt (M := M) (β_fb := β_fb) hr
        (Nat.lt_of_not_le hle) hκ.le μ hUh' hlam (rfl : SigmaH = _) (X₀.submatrix e.symm id)
      simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hres
  · by_cases hle : r ≤ β_tr
    · have hUh_pos : (Uhᴴ * Uh).PosDef := by rw [hUh]; exact Matrix.PosDef.one
      filter_upwards [ae_posDef_isotropicPilotMeasure Uh hUh_pos hle] with X₀ hPos
      have hPos' : ((Uh'ᴴ * X₀.submatrix e.symm id) *
          (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ).PosDef := by
        have heq : (Uh'ᴴ * X₀.submatrix e.symm id) * (Uh'ᴴ * X₀.submatrix e.symm id)ᴴ =
            (Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ := by
          have hmul : Uh'ᴴ * X₀.submatrix e.symm id = Uhᴴ * X₀ := by
            ext i j
            simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
              id_eq]
            exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
          rw [hmul]
        rwa [heq]
      exact remoteOpDistortionRate_scaling_of_posDef hM hr hle hκ μ hUh' hlam rfl _ hPos'
    · refine ae_of_all _ fun X₀ ↦ ?_
      have hres := remoteOpDistortionRate_scaling_of_lt (M := M) (β_fb := β_fb) hr
        (Nat.lt_of_not_le hle) hκ.le μ hUh' hlam (rfl : SigmaH = _) (X₀.submatrix e.symm id)
      simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hres
  · have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le hsnr)
    rw [lem_remoteInfoDistortionRate_eq μ hSigma_psd _ (mul_nonneg hbud_nn hlog2.le),
      mul_div_cancel_right₀ _ hlog2.ne']
    exact remote_op_distortion_lower_bound hbud_nn μ hSigma_psd _ (hach snrDL hsnr) (hR snrDL hsnr)

/-- **Frequency-Selective OFDM Optimal Rate-Distortion QSE (Sharp Multi-Subcarrier)**:
under `ofdmPilotMeasure M N T_p NpSet 1` with `0 < M`, `0 < r`, `0 < κ`, `Uhᴴ * Uh = 1`, and
multi-subcarrier pilot observability
`r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh` (without requiring
`r ≤ T_p` per subcarrier), both the informational `remoteInfoDistortionRate` and the operational
`remoteOpDistortionRate` at `uplinkBitBudget M κ β_fb snrDL` scale almost surely as
`Θ(snrDL ^ (-rdQSE r (Fintype.card ↥NpSet * T_p) β_fb))` with universal operational converse
across all realizations `Xsub`. -/
theorem thm_rate_asymp_ofdm {M N T_p r β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (NpSet : Finset (Fin N)) {κ : ℝ} (hκ : 0 < κ) (μ : Fin (M * N) → ℂ)
    {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    (hObs : r ≤ Fintype.card ↥NpSet * T_p → HasOFDMPilotObservability NpSet T_p Uh) :
    let β_tr := Fintype.card ↥NpSet * T_p
    let e := channelIndexEquivFin M N
    let eCol := ofdmPilotEquivFin NpSet T_p
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      let d_rd : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2)
      HasAsympScaling d_rd (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_rd (rdQSE r β_tr β_fb)) ∧
    (∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      let d_op : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteOpDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL)
      HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_op (rdQSE r β_tr β_fb)) ∧
    (∀ (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (R D : ℝ → ℝ),
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      (∀ snrDL ≥ (0 : ℝ), R snrDL ≤ uplinkBitBudget M κ β_fb snrDL) →
      (∀ snrDL ≥ (0 : ℝ),
        InformationTheory.IsAchievableRemoteRD
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N)) (R snrDL) (D snrDL)) →
      ∀ snrDL ≥ (0 : ℝ),
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2) ≤ D snrDL) := by
  intro β_tr e eCol Uh' SigmaH
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hUh' : Uh'ᴴ * Uh' = 1 := by
    have hconj : Uh'ᴴ * Uh' = Uhᴴ * Uh := by
      ext i j
      simp only [Uh', e, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
    exact hconj.trans hUh
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh' hlam (rfl : SigmaH = _)
    (0 : Matrix (Fin (M * N)) (Fin β_tr) ℂ)
  refine ⟨?_, ?_, fun Xsub R D hR hach snrDL hsnr ↦ ?_⟩
  · by_cases hle : r ≤ β_tr
    · filter_upwards [ae_posDef_ofdmPilotMeasure NpSet Uh (hObs hle)] with Xsub hPos
      have hPos' : ((Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm) *
          (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)ᴴ).PosDef := by
        have heq : (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm) *
            (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)ᴴ =
            (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ := by
          have hmul : Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm =
              (Uhᴴ * ofdmTrainingMatrix NpSet Xsub).submatrix id eCol.symm := by
            ext i j
            simp only [Uh', e, eCol, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.submatrix_apply, id_eq]
            exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
          rw [hmul]
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
          exact Fintype.sum_equiv (ofdmPilotEquivFin NpSet T_p).symm _ _ fun _ ↦ rfl
        rwa [heq]
      exact remoteDistortionRate_scaling_of_posDef hM hr hle hκ μ hUh' hlam rfl _ hPos'
    · refine ae_of_all _ fun Xsub ↦ ?_
      have hres := remoteDistortionRate_scaling_of_lt (M := M) (β_fb := β_fb) hr
        (Nat.lt_of_not_le hle) hκ.le μ hUh' hlam (rfl : SigmaH = _)
        ((ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)
      simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hres
  · by_cases hle : r ≤ β_tr
    · filter_upwards [ae_posDef_ofdmPilotMeasure NpSet Uh (hObs hle)] with Xsub hPos
      have hPos' : ((Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm) *
          (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)ᴴ).PosDef := by
        have heq : (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm) *
            (Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)ᴴ =
            (Uhᴴ * ofdmTrainingMatrix NpSet Xsub) * (Uhᴴ * ofdmTrainingMatrix NpSet Xsub)ᴴ := by
          have hmul : Uh'ᴴ * (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm =
              (Uhᴴ * ofdmTrainingMatrix NpSet Xsub).submatrix id eCol.symm := by
            ext i j
            simp only [Uh', e, eCol, Matrix.mul_apply, Matrix.conjTranspose_apply,
              Matrix.submatrix_apply, id_eq]
            exact Fintype.sum_equiv (channelIndexEquivFin M N).symm _ _ fun _ ↦ rfl
          rw [hmul]
          ext i j
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
          exact Fintype.sum_equiv (ofdmPilotEquivFin NpSet T_p).symm _ _ fun _ ↦ rfl
        rwa [heq]
      exact remoteOpDistortionRate_scaling_of_posDef hM hr hle hκ μ hUh' hlam rfl _ hPos'
    · refine ae_of_all _ fun Xsub ↦ ?_
      have hres := remoteOpDistortionRate_scaling_of_lt (M := M) (β_fb := β_fb) hr
        (Nat.lt_of_not_le hle) hκ.le μ hUh' hlam (rfl : SigmaH = _)
        ((ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm)
      simpa only [rdQSE_def, hle, ↓reduceIte, neg_zero, Real.rpow_zero] using hres
  · have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le hsnr)
    rw [lem_remoteInfoDistortionRate_eq μ hSigma_psd _ (mul_nonneg hbud_nn hlog2.le),
      mul_div_cancel_right₀ _ hlog2.ne']
    exact remote_op_distortion_lower_bound hbud_nn μ hSigma_psd _ (hach snrDL hsnr) (hR snrDL hsnr)

/-- **OFDM Rate-Distortion QSE Corollary under `r ≤ T_p` and Sum-Gram Positivity**: when `r ≤ T_p`
and `(∑ n : ↥NpSet, (subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1).PosDef`,
`hasOFDMPilotObservability_of_posDef_le` discharges the observability premise of
`thm_rate_asymp_ofdm`. -/
theorem thm_rate_asymp_ofdm_of_posDef_le {M N T_p r β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (hrTp : r ≤ T_p) (NpSet : Finset (Fin N)) {κ : ℝ} (hκ : 0 < κ) (μ : Fin (M * N) → ℂ)
    {lam : Fin r → ℝ} {Uh : Matrix (ChannelIndex M N) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    (hObs : (∑ n : ↥NpSet, (subcarrierSlice Uh n.1)ᴴ * subcarrierSlice Uh n.1).PosDef) :
    let β_tr := Fintype.card ↥NpSet * T_p
    let e := channelIndexEquivFin M N
    let eCol := ofdmPilotEquivFin NpSet T_p
    let Uh' : Matrix (Fin (M * N)) (Fin r) ℂ := Uh.submatrix e.symm id
    let SigmaH : Matrix (Fin (M * N)) (Fin (M * N)) ℂ :=
      Uh' * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uh'ᴴ
    (∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      let d_rd : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2)
      HasAsympScaling d_rd (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_rd (rdQSE r β_tr β_fb)) ∧
    (∀ᵐ Xsub ∂ofdmPilotMeasure M N T_p NpSet 1,
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      let d_op : ℝ → ℝ := fun snrDL ↦
        InformationTheory.remoteOpDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL)
      HasAsympScaling d_op (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
        HasQualityScalingExponent d_op (rdQSE r β_tr β_fb)) ∧
    (∀ (Xsub : ↥NpSet → Matrix (Fin M) (Fin T_p) ℂ) (R D : ℝ → ℝ),
      let X₀ : Matrix (Fin (M * N)) (Fin β_tr) ℂ :=
        (ofdmTrainingMatrix NpSet Xsub).submatrix e.symm eCol.symm
      (∀ snrDL ≥ (0 : ℝ), R snrDL ≤ uplinkBitBudget M κ β_fb snrDL) →
      (∀ snrDL ≥ (0 : ℝ),
        InformationTheory.IsAchievableRemoteRD
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N)) (R snrDL) (D snrDL)) →
      ∀ snrDL ≥ (0 : ℝ),
        InformationTheory.remoteInfoDistortionRate
          (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
          (InformationTheory.sqEuclideanDist (M * N))
          (uplinkBitBudget M κ β_fb snrDL * Real.log 2) ≤ D snrDL) :=
  thm_rate_asymp_ofdm hM hr NpSet hκ μ hUh hlam
    fun _ ↦ hasOFDMPilotObservability_of_posDef_le NpSet Uh hObs hrTp

end Papers.arxiv_2207_10591

end
