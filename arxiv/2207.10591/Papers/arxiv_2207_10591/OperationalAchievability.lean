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

public import Papers.arxiv_2207_10591.ECSQFeedback
public import Papers.arxiv_2207_10591.RateDistortion

import PaperLib.InformationTheory.RateDistortion.BasicExt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Information & Operational Distortion-Rate Scaling and Theorem 1 Helpers

This module proves the asymptotic scaling of both `remoteInfoDistortionRate` and the zero-rate
/ deterministic block-coding operational achievability primitives for Theorem 1 of
`arXiv:2207.10591v1` under standard Lean axioms:

* **Information distortion-rate scaling**: `remoteDistortionRate_scaling_of_posDef` and
  `remoteDistortionRate_scaling_of_lt`.
* **Operational block-coding achievability**:
  `isAchievableRemoteRD_zero_rate` and `isAchievableRemoteRD_ecsq_block`.

The operational `remoteOpDistortionRate` scaling and main theorems `thm_rate_asymp` and
`thm_rate_asymp_ofdm` live in `Papers/arxiv_2207_10591/Theorem1Scaling.lean`.

## Source correspondence

Formalizes Section `\label{sec:RD_LB}` (Theorem `\label{thm:rate_asymp}`) and Appendix A in
`main-one-col.tex` (`arXiv:2207.10591v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder ENNReal

namespace Papers.arxiv_2207_10591

/-! ### 1. Information distortion-rate scaling under isotropic and rank-deficient pilots -/

/-- Rewrite `2 ^ (-uplinkBitBudget / r)` as `(1 + M * κ * snrDL) ^ (-(β_fb / r))`. -/
lemma rpow_neg_uplinkBitBudget_div {M β_fb r : ℕ}
    {κ snrDL : ℝ} (hκ : 0 < κ) (hsnr : 0 ≤ snrDL) :
    (2 : ℝ) ^ (-uplinkBitBudget M κ β_fb snrDL / (r : ℝ)) =
      (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) := by
  have hbase_pos : 0 < 1 + (M : ℝ) * κ * snrDL := by
    have : 0 ≤ (M : ℝ) * κ * snrDL := mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hκ.le) hsnr
    linarith
  have hexp_eq : -uplinkBitBudget M κ β_fb snrDL / (r : ℝ) =
      Real.logb 2 (1 + (M : ℝ) * κ * snrDL) * (-((β_fb : ℝ) / (r : ℝ))) := by
    rw [uplinkBitBudget_def, uplinkCapacity_def]
    ring
  rw [hexp_eq, Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hbase_pos]

/-- Sum of Hermitian eigenvalues of a positive semidefinite matrix equals `(C.trace).re`. -/
lemma sum_eigenvalues_eq_trace_re_op {n : ℕ} {C : Matrix (Fin n) (Fin n) ℂ} (hC : C.PosSemidef) :
    ∑ i : Fin n, hC.isHermitian.eigenvalues i = C.trace.re := by
  let U : Matrix (Fin n) (Fin n) ℂ :=
    (hC.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  have hU_left : Uᴴ * U = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hC.isHermitian.eigenvectorUnitary.2
  have hspec : C = U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) * Uᴴ :=
    hC.isHermitian.spectral_theorem
  have htr : C.trace =
      (Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
    calc
      C.trace = (U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)) * Uᴴ).trace := by
        rw [← hspec]
      _ = (Uᴴ * (U * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ)))).trace :=
        Matrix.trace_mul_comm _ Uᴴ
      _ = ((Uᴴ * U) * Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
        simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i ↦ (hC.isHermitian.eigenvalues i : ℂ))).trace := by
        rw [hU_left, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

private lemma sum_subtype_pos_eq_sum_op {n : ℕ} {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i) :
    (∑ i : { i : Fin n // 0 < f i }, f i.1) = ∑ i : Fin n, f i := by
  have hzero : (∑ i : { i : Fin n // ¬ 0 < f i }, f i.1) = 0 :=
    Fintype.sum_eq_zero _ fun i ↦ le_antisymm (not_lt.mp i.2) (hf i.1)
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < f i) f, hzero, add_zero]

private lemma gaussianDistortionRate_anti_nonneg_op {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) :
    InformationTheory.gaussianDistortionRate lam R₂ ≤
      InformationTheory.gaussianDistortionRate lam R₁ := by
  let ιPos := { i : ι // 0 < lam i }
  rw [← InformationTheory.gaussianDistortionRate_subtype_pos hlam R₂,
    ← InformationTheory.gaussianDistortionRate_subtype_pos hlam R₁]
  rcases isEmpty_or_nonempty ιPos with hE | hNE
  · simp [InformationTheory.gaussianDistortionRate_of_isEmpty]
  · let lamPos : ιPos → ℝ := fun i ↦ lam i.1
    have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
    rcases eq_or_lt_of_le hR₁ with rfl | hR₁_pos
    · rw [InformationTheory.gaussianDistortionRate_nonpos lamPos le_rfl,
        InformationTheory.gaussianDistortionRate_def]
      split_ifs with hR₂
      · exact le_rfl
      · refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [max_eq_right (hlamPos i).le]
        exact min_le_right _ _
    · have hR₂_pos : 0 < R₂ := lt_of_lt_of_le hR₁_pos hR
      rw [InformationTheory.gaussianDistortionRate_def,
        InformationTheory.gaussianDistortionRate_def,
        ite_eq_right (not_le.mpr hR₂_pos), ite_eq_right (not_le.mpr hR₁_pos)]
      refine InformationTheory.reverseWaterfillDist_mono lamPos
        (csInf_le_csInf ⟨0, fun _ h ↦ h.1.le⟩ ?_ ?_)
      · obtain ⟨γ₁, ⟨hγ₁, hγ₁_eq⟩, _⟩ :=
          InformationTheory.existsUnique_reverseWaterfillRate_eq hlamPos hR₁_pos
        exact ⟨γ₁, hγ₁, hγ₁_eq.le⟩
      · exact fun γ ⟨hγ0, hγle⟩ ↦ ⟨hγ0, hγle.trans hR⟩

/-- Full-rank deterministic QSE achievability for `remoteInfoDistortionRate` at
`R = uplinkBitBudget`: when `r ≤ β_tr` and `((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef`, the remote
information distortion-rate scales as `Θ(snrDL ^ (-min 1 (β_fb / r)))` with QSE
`rdQSE r β_tr β_fb`. -/
theorem remoteDistortionRate_scaling_of_posDef {M n r β_tr β_fb : ℕ} (hM : 0 < M) (hr : 0 < r)
    (hle : r ≤ β_tr) {κ : ℝ} (hκ : 0 < κ) (μ : Fin n → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) (hfull : ((Uhᴴ * X₀) * (Uhᴴ * X₀)ᴴ).PosDef) :
    let d_rd : ℝ → ℝ := fun snrDL ↦
      InformationTheory.remoteInfoDistortionRate
        (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (InformationTheory.sqEuclideanDist n)
        (uplinkBitBudget M κ β_fb snrDL * Real.log 2)
    HasAsympScaling d_rd (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) ∧
      HasQualityScalingExponent d_rd (rdQSE r β_tr β_fb) := by
  intro d_rd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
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
  obtain ⟨hmmse_asymp, _⟩ := mmseDistortion_scaling_of_posDef hr hUh hlam hSigma X₀ hfull
  obtain ⟨c₀, hc₀, hgrd_ge⟩ :=
    gaussianDistortionRate_mmseCovariance_ge_of_posDef hr hUh hlam hSigma X₀ hfull
  let g₁ : ℝ → ℝ := fun snrDL ↦ mmseDistortion SigmaH ((Real.sqrt snrDL : ℂ) • X₀)
  let g₂ : ℝ → ℝ := fun snrDL ↦
    InformationTheory.gaussianDistortionRate
      (mmseCovariance_posSemidef hSigma_psd
        ((Real.sqrt snrDL : ℂ) • X₀)).isHermitian.eigenvalues
      (uplinkBitBudget M κ β_fb snrDL)
  have hg₂_asymp : HasAsympScaling g₂ (fun snrDL ↦ snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))) := by
    have hbase := (hasAsympScaling_one_add_mul_rpow (mul_pos (Nat.cast_pos.mpr hM) hκ)
      ((β_fb : ℝ) / (r : ℝ))).const_mul (mul_pos (Nat.cast_pos.mpr hr) hc₀)
    obtain ⟨a₁, a₂, x₀, ha₁, ha₂, hx₀, hb⟩ := hbase
    refine ⟨a₁, ((r : ℝ) * SigmaH.trace.re) / ((r : ℝ) * c₀) * a₂, max x₀ 1,
      ha₁, by positivity, lt_of_lt_of_le hx₀ (le_max_left _ _), fun snrDL hsnr ↦ ?_⟩
    have hx₀_le : x₀ ≤ snrDL := le_trans (le_max_left _ _) hsnr
    have h1_le : 1 ≤ snrDL := le_trans (le_max_right _ _) hsnr
    have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le (by linarith))
    have hpow := rpow_neg_uplinkBitBudget_div (M := M) (snrDL := snrDL) (r := r) (β_fb := β_fb)
      hκ (by linarith)
    obtain ⟨hlo, hhi⟩ := hb snrDL hx₀_le
    constructor
    · refine hlo.trans ?_
      dsimp only [g₂]
      rw [← hpow]
      exact hgrd_ge snrDL h1_le _ hbud_nn
    · have hup := gaussianDistortionRate_mmseCovariance_le hr hlam hSigma
        ((Real.sqrt snrDL : ℂ) • X₀) hbud_nn
      dsimp only [g₂]
      rw [hpow] at hup
      have hscale :
          (r : ℝ) * SigmaH.trace.re * (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ))) ≤
            ((r : ℝ) * SigmaH.trace.re) / ((r : ℝ) * c₀) * a₂ *
              snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) := by
        have hpos_r : 0 < (r : ℝ) * c₀ := mul_pos (Nat.cast_pos.mpr hr) hc₀
        calc
          (r : ℝ) * SigmaH.trace.re * (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ)))
              = ((r : ℝ) * SigmaH.trace.re) / ((r : ℝ) * c₀) *
                  ((r : ℝ) * c₀ * (1 + (M : ℝ) * κ * snrDL) ^ (-((β_fb : ℝ) / (r : ℝ)))) := by
                field_simp [hpos_r.ne']
          _ ≤ ((r : ℝ) * SigmaH.trace.re) / ((r : ℝ) * c₀) *
                (a₂ * snrDL ^ (-((β_fb : ℝ) / (r : ℝ)))) :=
              mul_le_mul_of_nonneg_left hhi (by positivity)
          _ = ((r : ℝ) * SigmaH.trace.re) / ((r : ℝ) * c₀) * a₂ *
                snrDL ^ (-((β_fb : ℝ) / (r : ℝ))) := by ring
      exact hup.trans hscale
  have hg₁_asymp : HasAsympScaling g₁ (fun snrDL ↦ snrDL ^ (-1 : ℝ)) := by
    simpa only [Real.rpow_neg_one] using hmmse_asymp
  have hsum_asymp : HasAsympScaling (fun snrDL ↦ g₁ snrDL + g₂ snrDL)
      (fun snrDL ↦ snrDL ^ (-min 1 ((β_fb : ℝ) / (r : ℝ)))) :=
    hg₁_asymp.min_rpow_neg hg₂_asymp
  have hev_eq : ∀ᶠ snrDL in Filter.atTop, g₁ snrDL + g₂ snrDL = d_rd snrDL := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with snrDL hsnr
    have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ.le (by linarith))
    dsimp only [d_rd, g₁, g₂]
    rw [lem_remoteInfoDistortionRate_eq μ hSigma_psd _ (mul_nonneg hbud_nn hlog2.le),
      mul_div_cancel_right₀ _ hlog2.ne']
  have hasymp : HasAsympScaling d_rd (fun snrDL ↦ snrDL ^ (-rdQSE r β_tr β_fb)) := by
    simpa only [rdQSE_def, hle, ↓reduceIte] using hsum_asymp.congr_eventually hev_eq
  exact ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling hasymp⟩

/-- Rank-deficient training converse for `remoteInfoDistortionRate`: whenever `β_tr < r`, for
EVERY normalized pilot matrix `X₀`, `remoteInfoDistortionRate` scales as `Θ(1)` with QSE `0`. -/
theorem remoteDistortionRate_scaling_of_lt {M n r β_tr β_fb : ℕ} (hr : 0 < r) (hlt : β_tr < r)
    {κ : ℝ} (hκ : 0 ≤ κ) (μ : Fin n → ℂ) {lam : Fin r → ℝ} {Uh : Matrix (Fin n) (Fin r) ℂ}
    (hUh : Uhᴴ * Uh = 1) (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (X₀ : Matrix (Fin n) (Fin β_tr) ℂ) :
    let d_rd : ℝ → ℝ := fun snrDL ↦
      InformationTheory.remoteInfoDistortionRate
        (channelPilotJointMeasure μ SigmaH ((Real.sqrt snrDL : ℂ) • X₀))
        (InformationTheory.sqEuclideanDist n)
        (uplinkBitBudget M κ β_fb snrDL * Real.log 2)
    HasAsympScaling d_rd (fun _ ↦ 1) ∧ HasQualityScalingExponent d_rd 0 := by
  intro d_rd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hSigma_psd, _, _⟩ := mmseDistortion_eq_trace_diagonal_mul_inv hUh hlam hSigma
    (0 : Matrix (Fin n) (Fin β_tr) ℂ)
  have htr_nn : 0 ≤ SigmaH.trace.re := (Complex.nonneg_iff.mp hSigma_psd.trace_nonneg).1
  obtain ⟨hmmse_asymp, _⟩ := mmseDistortion_scaling_of_lt hr hlt hUh hlam hSigma X₀
  obtain ⟨c₁, c₂, x₀, hc₁, hc₂, hx₀, hb⟩ := hmmse_asymp
  have hasymp : HasAsympScaling d_rd (fun _ ↦ 1) := by
    refine ⟨c₁, c₂ + SigmaH.trace.re, max x₀ 1, hc₁, by positivity,
      lt_of_lt_of_le hx₀ (le_max_left _ _), fun snrDL hsnr ↦ ?_⟩
    have hx₀_le : x₀ ≤ snrDL := le_trans (le_max_left _ _) hsnr
    have h1_le : 1 ≤ snrDL := le_trans (le_max_right _ _) hsnr
    have hbud_nn : 0 ≤ uplinkBitBudget M κ β_fb snrDL :=
      mul_nonneg (Nat.cast_nonneg _) (uplinkCapacity_nonneg M hκ (by linarith))
    let Xtr := (Real.sqrt snrDL : ℂ) • X₀
    let Chat := mmseCovariance SigmaH Xtr
    have hChat_psd : Chat.PosSemidef := mmseCovariance_posSemidef hSigma_psd Xtr
    have hgrd_nn : 0 ≤ InformationTheory.gaussianDistortionRate
        hChat_psd.isHermitian.eigenvalues (uplinkBitBudget M κ β_fb snrDL) := by
      rw [InformationTheory.gaussianDistortionRate_def]
      split_ifs
      · exact Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
      · refine Finset.sum_nonneg fun j _ ↦ le_min (Real.sInf_nonneg fun _ h ↦ h.1.le)
          (hChat_psd.eigenvalues_nonneg j)
    have hgrd_le : InformationTheory.gaussianDistortionRate
        hChat_psd.isHermitian.eigenvalues (uplinkBitBudget M κ β_fb snrDL) ≤ SigmaH.trace.re := by
      refine (gaussianDistortionRate_anti_nonneg_op hChat_psd.eigenvalues_nonneg le_rfl hbud_nn
        ).trans ?_
      rw [InformationTheory.gaussianDistortionRate_nonpos _ le_rfl]
      have hsum_eq :
          (∑ i : Fin n, max 0 (hChat_psd.isHermitian.eigenvalues i)) = Chat.trace.re := by
        rw [← sum_eigenvalues_eq_trace_re_op hChat_psd]
        exact Finset.sum_congr rfl fun i _ ↦ max_eq_right (hChat_psd.eigenvalues_nonneg i)
      rw [hsum_eq]
      have hsub_nn : 0 ≤ (SigmaH - Chat).trace.re :=
        (Complex.nonneg_iff.mp (mmseCovariance_le hSigma_psd Xtr).trace_nonneg).1
      rw [Matrix.trace_sub, Complex.sub_re] at hsub_nn
      linarith
    dsimp only [d_rd]
    rw [lem_remoteInfoDistortionRate_eq μ hSigma_psd Xtr (mul_nonneg hbud_nn hlog2.le),
      mul_div_cancel_right₀ _ hlog2.ne']
    obtain ⟨hlo, hhi⟩ := hb snrDL hx₀_le
    simp only [mul_one] at hlo hhi ⊢
    exact ⟨by linarith, by linarith⟩
  refine ⟨hasymp, hasQualityScalingExponent_of_hasAsympScaling ?_⟩
  simpa only [neg_zero, Real.rpow_zero] using hasymp

/-! ### 2. Direct operational block-coding achievability (`IsAchievableRemoteRD`) -/

private lemma measurable_mulVecOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    Measurable (fun v : Fin n → ℂ ↦ A *ᵥ v) :=
  Measurable.of_eval fun i ↦ by
    change Measurable fun v : Fin n → ℂ ↦ ∑ j : Fin n, A i j * v j
    exact Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma memLp_finset_sum_op {α ι : Type*} [MeasurableSpace α] {ρ : Measure α} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p ρ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p ρ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha' := hf a (Finset.mem_insert_self a s)
      have hs' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact ha'.add hs'

private lemma memLp_sqEuclideanDist_const {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n q.1 μ) 2 (channelPilotJointMeasure μ SigmaH Xtr) := by
  let P_base := (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
  have hobs_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVecOp Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hmeas_dist : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n q.1 μ) := by
    change Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ∑ i : Fin n, ‖q.1 i - μ i‖ ^ 2)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_fst).sub measurable_const).norm.pow_const 2
  rw [channelPilotJointMeasure_def]
  change MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n q.1 μ) 2
    (P_base.map (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)))
  rw [memLp_map_measure_iff hmeas_dist.aestronglyMeasurable hobs_meas.aemeasurable]
  change MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ∑ i : Fin n, ‖q.1 i - μ i‖ ^ 2) 2 P_base
  refine memLp_finset_sum_op Finset.univ fun i _ ↦ ?_
  have hmem4 : MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ q.1 i - μ i) 4 P_base :=
    ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ SigmaH i 4 (by simp)).sub
      (memLp_const (μ i))).comp_measurePreserving MeasureTheory.measurePreserving_fst
  have hsq : MemLp (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ‖q.1 i - μ i‖ ^ (2 : ℝ))
      ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) P_base := hmem4.norm_rpow_div 2
  have h42 : ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) = 2 := by
    rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num,
      ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
  rw [h42] at hsq
  simpa only [Real.rpow_two] using hsq

/-- Trivial zero-rate operational achievability with the 1-codeword mean reconstruction `z₀ = μ`,
achieving `(0, Σ_h.trace.re)`. -/
theorem isAchievableRemoteRD_zero_rate {n p : ℕ} (μ : Fin n → ℂ)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ} (hSigma : SigmaH.PosSemidef)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) :
    InformationTheory.IsAchievableRemoteRD (channelPilotJointMeasure μ SigmaH Xtr)
      (InformationTheory.sqEuclideanDist n) 0 SigmaH.trace.re := by
  let P_base := (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
  have hobs_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVecOp Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have : IsProbabilityMeasure (channelPilotJointMeasure μ SigmaH Xtr) :=
    isProbabilityMeasure_channelPilotJointMeasure μ SigmaH Xtr
  refine ⟨le_rfl, fun _ ↦ 1, fun S ↦ ⟨fun _ ↦ 0, fun _ _ ↦ μ, measurable_const⟩,
    fun _ _ ↦ ⟨le_rfl, by simp⟩, fun ε hε ↦ Filter.eventually_atTop.mpr ⟨1, fun S hS1 ↦ ?_⟩⟩
  let P := channelPilotJointMeasure μ SigmaH Xtr
  let μS : Measure (Fin S → (Fin n → ℂ) × (Fin p → ℂ)) := Measure.pi fun _ : Fin S ↦ P
  have hmeas_d : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n q.1 μ) := by
    change Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ ∑ i : Fin n, ‖q.1 i - μ i‖ ^ 2)
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (((measurable_pi_apply i).comp measurable_fst).sub measurable_const).norm.pow_const 2
  have hint_P : Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n q.1 μ) P :=
    (memLp_sqEuclideanDist_const μ Xtr).integrable one_le_two
  have hint_i : ∀ i : Fin S, Integrable (fun z : Fin S → (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n (z i).1 μ) μS := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin S ↦ P) i
    exact (integrable_map_measure hmeas_d.aestronglyMeasurable
      hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ hint_P)
  have hval_P : ∫ q : (Fin n → ℂ) × (Fin p → ℂ),
      InformationTheory.sqEuclideanDist n q.1 μ ∂P = SigmaH.trace.re := by
    rw [show P = P_base.map (fun q ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) from rfl,
      integral_map hobs_meas.aemeasurable hmeas_d.aestronglyMeasurable]
    change ∫ q : (Fin n → ℂ) × (Fin p → ℂ), (∑ i : Fin n, ‖q.1 i - μ i‖ ^ 2) ∂P_base =
      SigmaH.trace.re
    have hmeas_coord : ∀ i : Fin n, Measurable fun h : Fin n → ℂ ↦ ‖h i - μ i‖ ^ 2 := fun i ↦
      ((measurable_pi_apply i).sub measurable_const).norm.pow_const 2
    have hint_coord : ∀ i : Fin n, Integrable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦
        ‖q.1 i - μ i‖ ^ 2) P_base := fun i ↦ by
      have hmp := MeasureTheory.measurePreserving_fst
        (μ := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH)
        (ν := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
      have h1 := TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        μ SigmaH i
      exact (integrable_map_measure (hmeas_coord i).aestronglyMeasurable
        hmp.measurable.aemeasurable).mp (hmp.map_eq.symm ▸ h1)
    rw [integral_finsetSum Finset.univ fun i _ ↦ hint_coord i, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmp := MeasureTheory.measurePreserving_fst
      (μ := TauCeti.Probability.properComplexGaussianMeasure μ SigmaH)
      (ν := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
    have hfst : ∫ q : (Fin n → ℂ) × (Fin p → ℂ), ‖q.1 i - μ i‖ ^ 2 ∂P_base =
        ∫ h : Fin n → ℂ, ‖h i - μ i‖ ^ 2
          ∂TauCeti.Probability.properComplexGaussianMeasure μ SigmaH := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ (hmeas_coord i).aestronglyMeasurable)]
    rw [hfst]
    exact TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure μ hSigma i
  rw [InformationTheory.remoteAvgBlockDistortion_def]
  change (∫ z : Fin S → (Fin n → ℂ) × (Fin p → ℂ),
      (∑ i : Fin S, InformationTheory.sqEuclideanDist n (z i).1 μ) / (S : ℝ) ∂μS) ≤
    SigmaH.trace.re + ε
  rw [integral_div, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  have hterm : ∀ i : Fin S, ∫ z : Fin S → (Fin n → ℂ) × (Fin p → ℂ),
      InformationTheory.sqEuclideanDist n (z i).1 μ ∂μS = SigmaH.trace.re := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin S ↦ P) i
    have hme : ∫ z : Fin S → (Fin n → ℂ) × (Fin p → ℂ),
        InformationTheory.sqEuclideanDist n (z i).1 μ ∂μS =
        ∫ q : (Fin n → ℂ) × (Fin p → ℂ), InformationTheory.sqEuclideanDist n q.1 μ ∂P := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        (hmp.map_eq ▸ hmeas_d.aestronglyMeasurable)]
    rw [hme, hval_P]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS1
  rw [mul_div_cancel_left₀ _ hS_pos.ne']
  linarith

/-- Symmetric two-sided geometric code probability weights `w_int s m = ((1 - e⁻ˢ)/2) * e^{-s|m|}`
on `ℤ`. -/
private def geomIntWeight (s : ℝ) (m : ℤ) : ℝ :=
  ((1 - Real.exp (-s)) / 2) * Real.exp (-(s * |(m : ℝ)|))

private lemma geomIntWeight_pos {s : ℝ} (hs : 0 < s) (m : ℤ) : 0 < geomIntWeight s m := by
  have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (div_pos (by linarith) two_pos) (Real.exp_pos _)

private lemma summable_geomIntWeight {s : ℝ} (hs : 0 < s) : Summable (geomIntWeight s) :=
  (TauCeti.summable_exp_neg_mul_abs_int hs).mul_left _

private lemma tsum_geomIntWeight_le_one {s : ℝ} (hs : 0 < s) :
    ∑' m : ℤ, geomIntWeight s m ≤ 1 := by
  dsimp only [geomIntWeight]
  rw [tsum_mul_left, TauCeti.tsum_int_exp_neg_mul_abs hs]
  have hlt : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-s) := by linarith
  have heq : (1 - Real.exp (-s)) / 2 * ((1 + Real.exp (-s)) / (1 - Real.exp (-s))) =
      (1 + Real.exp (-s)) / 2 := by
    field_simp [hpos.ne']
  rw [heq]
  linarith [Real.exp_pos (-s)]

private lemma summable_prod_of_summable_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (_ : ∀ a, 0 ≤ f a) (_ : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  summable_mul_of_summable_norm hf.norm hg.norm

private lemma tsum_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * ∑' b, g b := by
  have hts : Summable fun p : α × β ↦ f p.1 * g p.2 :=
    summable_prod_of_summable_nonneg hf hg hf0 hg0
  rw [hts.tsum_prod]
  simp_rw [tsum_mul_left, tsum_mul_right]

private lemma summable_pi_fin_mul_le_one :
    ∀ (k : ℕ) (β : Fin k → Type*) (q : ∀ i : Fin k, β i → ℝ),
      (∀ i b, 0 ≤ q i b) → (∀ i, Summable (q i)) → (∀ i, ∑' b, q i b ≤ 1) →
      Summable (fun f : ∀ i, β i ↦ ∏ i, q i (f i)) ∧
        ∑' f : ∀ i, β i, (∏ i, q i (f i)) ≤ 1 := by
  classical
  intro k
  induction k with
  | zero =>
      intro β q _ _ _
      refine ⟨Summable.of_finite, ?_⟩
      rw [tsum_fintype]
      simp
  | succ k ih =>
      intro β q hq0 hqs hq1
      have ih' := ih (fun j : Fin k ↦ β j.succ) (fun j a ↦ q j.succ a)
        (fun j ↦ hq0 j.succ) (fun j ↦ hqs j.succ) (fun j ↦ hq1 j.succ)
      let e : β 0 × (∀ j : Fin k, β j.succ) ≃ ∀ i : Fin (k + 1), β i := Fin.consEquiv β
      have hprod_sum : Summable (fun p : β 0 × (∀ j : Fin k, β j.succ) ↦
          q 0 p.1 * ∏ j : Fin k, q j.succ (p.2 j)) :=
        summable_prod_of_summable_nonneg (hqs 0) ih'.1 (hq0 0)
          fun g ↦ Finset.prod_nonneg fun j _ ↦ hq0 j.succ (g j)
      have hcomp_eq : (fun p : β 0 × (∀ j : Fin k, β j.succ) ↦
          ∏ i : Fin (k + 1), q i (e p i)) =
          fun p ↦ q 0 p.1 * ∏ j : Fin k, q j.succ (p.2 j) := funext fun p ↦ by
        change ∏ i : Fin (k + 1), q i (Fin.consEquiv β p i) = _
        exact Fin.prod_univ_succ _
      have hsum_eq : Summable (fun f : ∀ i : Fin (k + 1), β i ↦ ∏ i, q i (f i)) := by
        rw [← e.summable_iff]
        change Summable (fun p ↦ ∏ i, q i (e p i))
        rw [hcomp_eq]
        exact hprod_sum
      refine ⟨hsum_eq, ?_⟩
      rw [← e.tsum_eq]
      change (∑' p : β 0 × (∀ j : Fin k, β j.succ), ∏ i, q i (e p i)) ≤ 1
      rw [hcomp_eq, tsum_prod_mul (hqs 0) ih'.1 (hq0 0)
        (fun g ↦ Finset.prod_nonneg fun j _ ↦ hq0 j.succ (g j))]
      have h0_nn : 0 ≤ ∑' b, q 0 b := tsum_nonneg (hq0 0)
      have h1_le1 : ∑' b, q 0 b ≤ 1 := hq1 0
      have h2_le1 : ∑' g : (∀ j : Fin k, β j.succ), ∏ j : Fin k, q j.succ (g j) ≤ 1 := ih'.2
      calc
        (∑' b, q 0 b) * ∑' g : (∀ j : Fin k, β j.succ), ∏ j : Fin k, q j.succ (g j)
            ≤ (∑' b, q 0 b) * 1 := mul_le_mul_of_nonneg_left h2_le1 h0_nn
        _ = ∑' b, q 0 b := mul_one _
        _ ≤ 1 := h1_le1

private lemma summable_pi_mul_le_one {ι : Type*} [Fintype ι]
    {α : ι → Type*} (w : ∀ i, α i → ℝ) (hw0 : ∀ i a, 0 ≤ w i a)
    (hws : ∀ i, Summable (w i)) (hw1 : ∀ i, ∑' a, w i a ≤ 1) :
    Summable (fun f : ∀ i, α i ↦ ∏ i, w i (f i)) ∧
      ∑' f : ∀ i, α i, (∏ i, w i (f i)) ≤ 1 := by
  classical
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ev : (∀ j : Fin (Fintype.card ι), α (eι j)) ≃ ∀ i : ι, α i := Equiv.piCongrLeft α eι
  obtain ⟨hs_fin, hle_fin⟩ := summable_pi_fin_mul_le_one (Fintype.card ι) (fun j ↦ α (eι j))
    (fun j ↦ w (eι j)) (fun j ↦ hw0 (eι j)) (fun j ↦ hws (eι j)) (fun j ↦ hw1 (eι j))
  have heq_fn : (fun g : ∀ j : Fin (Fintype.card ι), α (eι j) ↦ ∏ i : ι, w i (ev g i)) =
      fun g ↦ ∏ j, w (eι j) (g j) := funext fun g ↦
    (eι.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
  have hs_w : Summable (fun f : ∀ i : ι, α i ↦ ∏ i, w i (f i)) := by
    rw [← ev.summable_iff]
    change Summable (fun g ↦ ∏ i, w i (ev g i))
    rw [heq_fn]
    exact hs_fin
  refine ⟨hs_w, ?_⟩
  rw [← ev.tsum_eq]
  change (∑' g, ∏ i, w i (ev g i)) ≤ 1
  rw [heq_fn]
  exact hle_fin

private lemma one_sub_exp_neg_ge_half {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s / 2 ≤ 1 - Real.exp (-s) := by
  have h1 := Real.add_one_le_exp s
  have hinv : Real.exp (-s) ≤ (1 + s)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith)
  have hle : (s / 2 : ℝ) ≤ 1 - (1 + s)⁻¹ := by
    rw [← sub_nonneg]
    have hden : 0 < 1 + s := by linarith
    have heq : 1 - (1 + s)⁻¹ - s / 2 = s * (1 - s) / (2 * (1 + s)) := by
      field_simp [hden.ne']
      ring
    rw [heq]
    exact div_nonneg (mul_nonneg hs0 (by linarith)) (by linarith)
  linarith

private lemma neg_logb_geomIntWeight_le {s Δ x : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hΔ : 0 < Δ) :
    -Real.logb 2 (geomIntWeight s (InformationTheory.quantIndex Δ x)) ≤
      Real.logb 2 (4 / s) + (s / Δ * |x| + s / 2) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1exp : s / 2 ≤ 1 - Real.exp (-s) := one_sub_exp_neg_ge_half hs.le hs1
  have hw_lo : (s / 4) * Real.exp (-(s * |(InformationTheory.quantIndex Δ x : ℝ)|)) ≤
      geomIntWeight s (InformationTheory.quantIndex Δ x) := by
    dsimp only [geomIntWeight]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  have hlog_anti :
      -Real.logb 2 (geomIntWeight s (InformationTheory.quantIndex Δ x)) ≤
        -Real.logb 2 ((s / 4) * Real.exp (-(s * |(InformationTheory.quantIndex Δ x : ℝ)|))) := by
    rw [neg_le_neg_iff]
    exact (Real.logb_le_logb one_lt_two (by positivity)
      (geomIntWeight_pos hs _)).mpr hw_lo
  have hlog_eval :
      -Real.logb 2 ((s / 4) * Real.exp (-(s * |(InformationTheory.quantIndex Δ x : ℝ)|))) =
        Real.logb 2 (4 / s) +
          (s * |(InformationTheory.quantIndex Δ x : ℝ)|) / Real.log 2 := by
    rw [Real.logb_mul (by positivity) (Real.exp_pos _).ne', neg_add, ← Real.logb_inv, inv_div]
    have hlog_exp :
        -Real.logb 2 (Real.exp (-(s * |(InformationTheory.quantIndex Δ x : ℝ)|))) =
          (s * |(InformationTheory.quantIndex Δ x : ℝ)|) / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
      ring
    rw [hlog_exp]
  have hcell := (InformationTheory.quantIndex_eq_iff hΔ x (InformationTheory.quantIndex Δ x)).mp rfl
  have habs_m : |(InformationTheory.quantIndex Δ x : ℝ)| ≤ |x| / Δ + 1 / 2 := by
    have h1 : Δ * (InformationTheory.quantIndex Δ x : ℝ) - x ≤ Δ / 2 := by
      have := hcell.1; linarith
    have h2 : x - Δ * (InformationTheory.quantIndex Δ x : ℝ) ≤ Δ / 2 := by
      have := hcell.2; linarith
    have h3 : |Δ * (InformationTheory.quantIndex Δ x : ℝ)| ≤ |x| + Δ / 2 := by
      rw [abs_le]
      have hx1 : -|x| ≤ x := neg_abs_le x
      have hx2 : x ≤ |x| := le_abs_self x
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hΔ] at h3
    calc
      |(InformationTheory.quantIndex Δ x : ℝ)|
          = (Δ * |(InformationTheory.quantIndex Δ x : ℝ)|) / Δ := by
            field_simp [hΔ.ne']
      _ ≤ (|x| + Δ / 2) / Δ := div_le_div_of_nonneg_right h3 hΔ.le
      _ = |x| / Δ + 1 / 2 := by field_simp [hΔ.ne']
  have hs_abs : s * |(InformationTheory.quantIndex Δ x : ℝ)| ≤ s / Δ * |x| + s / 2 := by
    calc
      s * |(InformationTheory.quantIndex Δ x : ℝ)| ≤ s * (|x| / Δ + 1 / 2) :=
        mul_le_mul_of_nonneg_left habs_m hs.le
      _ = s / Δ * |x| + s / 2 := by ring
  refine hlog_anti.trans (hlog_eval.symm ▸ ?_)
  have hdiv : (s * |(InformationTheory.quantIndex Δ x : ℝ)|) / Real.log 2 ≤
      (s / Δ * |x| + s / 2) / Real.log 2 := div_le_div_of_nonneg_right hs_abs hlog2.le
  linarith

/-- Per-mode operational excess-rate constant (`10` bits per active KL mode) used in
`isAchievableRemoteRD_ecsq_block`. -/
def opBlockExcessPerMode : ℝ := 10

/-- Definitional unfolding lemma for `opBlockExcessPerMode`. -/
theorem opBlockExcessPerMode_def : opBlockExcessPerMode = 10 := by unfold opBlockExcessPerMode; rfl

/-- **Deterministic (Zero-Dither) Operational Block-Coding Achievability**: whenever
`10 * r < R_ul` and `0 < (mmseCovariance SigmaH Xtr).trace.re`, reverse-waterfilling uniform complex
scalar quantization in the MMSE Karhunen–Loève eigenbasis with two-sided geometric code weights
operationally achieves `(R_ul, mmseDistortion SigmaH Xtr + 3 * Dq)` on
`channelPilotJointMeasure`, where `Dq = gaussianDistortionRate lam_hat (R_ul - 10 * r)`. -/
theorem isAchievableRemoteRD_ecsq_block {n r p : ℕ} (μ : Fin n → ℂ) {lam : Fin r → ℝ}
    {Uh : Matrix (Fin n) (Fin r) ℂ} (hlam : ∀ i, 0 < lam i)
    {SigmaH : Matrix (Fin n) (Fin n) ℂ}
    (hSigma : SigmaH = Uh * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uhᴴ)
    (Xtr : Matrix (Fin n) (Fin p) ℂ) {R_ul : ℝ} (hR : opBlockExcessPerMode * (r : ℝ) < R_ul)
    (hChat_pos : 0 < (mmseCovariance SigmaH Xtr).trace.re) :
    let hSigma_psd := posSemidef_spectral_cov hlam hSigma
    let lam_hat := (mmseCovariance_posSemidef hSigma_psd Xtr).isHermitian.eigenvalues
    let Dq := InformationTheory.gaussianDistortionRate lam_hat
      (R_ul - opBlockExcessPerMode * (r : ℝ))
    InformationTheory.IsAchievableRemoteRD (channelPilotJointMeasure μ SigmaH Xtr)
      (InformationTheory.sqEuclideanDist n) R_ul (mmseDistortion SigmaH Xtr + 3 * Dq) := by
  intro hSigma_psd lam_hat Dq
  have hChat_psd := mmseCovariance_posSemidef hSigma_psd Xtr
  have hsum_lam : ∑ i : Fin n, lam_hat i = (mmseCovariance SigmaH Xtr).trace.re :=
    sum_eigenvalues_eq_trace_re_op hChat_psd
  let ιPos := { i : Fin n // 0 < lam_hat i }
  have hne_pos : Nonempty ιPos := by
    by_contra hempty
    have h0 : ∀ i, lam_hat i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hChat_psd.eigenvalues_nonneg i)
    simp [h0] at hsum_lam
    linarith
  have hsum_pos : (∑ i : ιPos, lam_hat i.1) = ∑ i : Fin n, lam_hat i :=
    sum_subtype_pos_eq_sum_op hChat_psd.eigenvalues_nonneg
  let R_eff : ℝ := R_ul - opBlockExcessPerMode * (r : ℝ)
  have hR_eff_pos : 0 < R_eff := sub_pos.mpr hR
  have hDq_eq_sub :
      Dq = InformationTheory.gaussianDistortionRate (fun i : ιPos ↦ lam_hat i.1) R_eff :=
    (InformationTheory.gaussianDistortionRate_subtype_pos hChat_psd.eigenvalues_nonneg R_eff).symm
  obtain ⟨γ', ⟨hγ'0, hγ'eq⟩, _⟩ :=
    InformationTheory.existsUnique_reverseWaterfillRate_eq (fun i : ιPos ↦ i.2) hR_eff_pos
  have hsInf_eq : sInf { γ : ℝ | 0 < γ ∧
      InformationTheory.reverseWaterfillRate (fun i : ιPos ↦ lam_hat i.1) γ ≤ R_eff } = γ' :=
    InformationTheory.sInf_reverseWaterfillRate_le_eq (fun i : ιPos ↦ i.2) hγ'0 hγ'eq hR_eff_pos
  have hDq_val : Dq = InformationTheory.reverseWaterfillDist (fun i : ιPos ↦ lam_hat i.1) γ' := by
    rw [hDq_eq_sub, InformationTheory.gaussianDistortionRate_def,
      ite_eq_right (not_le.mpr hR_eff_pos), hsInf_eq]
  have hDq_pos : 0 < Dq := by
    rw [hDq_val, InformationTheory.reverseWaterfillDist_def]
    obtain ⟨i₀⟩ := hne_pos
    exact Finset.sum_pos (fun i _ ↦ lt_min hγ'0 i.2) ⟨i₀, Finset.mem_univ i₀⟩
  have hDq_lt : Dq < (mmseCovariance SigmaH Xtr).trace.re := by
    rw [← hsum_lam, ← hsum_pos, hDq_val]
    let Mmax := Finset.univ.sup' Finset.univ_nonempty (fun i : ιPos ↦ lam_hat i.1)
    have hγ'_lt_M : γ' < Mmax := by
      by_contra hle
      have h0 := InformationTheory.reverseWaterfillRate_of_sup_le (fun i : ιPos ↦ i.2)
        (not_lt.mp hle)
      linarith
    rw [← InformationTheory.reverseWaterfillDist_of_sup_le (fun i : ιPos ↦ lam_hat i.1) le_rfl]
    exact InformationTheory.reverseWaterfillDist_strictMonoOn _ hγ'_lt_M.le le_rfl hγ'_lt_M
  let ξ : ℝ := InformationTheory.reverseWaterfillLevel lam_hat Dq
  have hξ_sub : ξ = InformationTheory.reverseWaterfillLevel (fun i : ιPos ↦ lam_hat i.1) Dq :=
    (InformationTheory.reverseWaterfillLevel_subtype_pos hChat_psd.eigenvalues_nonneg Dq).symm
  have hξ_pos : 0 < ξ := by
    rw [hξ_sub]
    exact InformationTheory.reverseWaterfillLevel_pos (fun i : ιPos ↦ i.2) hDq_pos
      (by rw [hsum_pos, hsum_lam]; exact hDq_lt)
  have hξ_eq_γ' : ξ = γ' := by
    rw [hξ_sub]
    refine InformationTheory.reverseWaterfillLevel_eq_of_eq hγ'0 hDq_val.symm ?_
    rw [hsum_pos, hsum_lam]
    exact hDq_lt
  have hdist_ξ : InformationTheory.reverseWaterfillDist lam_hat ξ = Dq := by
    rw [← InformationTheory.reverseWaterfillDist_subtype_pos hChat_psd.eigenvalues_nonneg hξ_pos.le,
      hξ_eq_γ', hDq_val]
  have hgrd_eq : InformationTheory.gaussianRateDistortion lam_hat Dq = R_eff := by
    rw [← InformationTheory.gaussianRateDistortion_subtype_pos hChat_psd.eigenvalues_nonneg Dq,
      hDq_eq_sub]
    exact InformationTheory.gaussianRateDistortion_gaussianDistortionRate
      (fun i : ιPos ↦ i.2) hR_eff_pos.le
  let S : Finset (Fin n) := ecsqActiveCoords hSigma_psd Xtr Dq
  have hcard_act_le : S.card ≤ r := by
    have hsub : S ⊆ Finset.univ.filter fun j ↦ 0 < lam_hat j := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hξ_pos.trans (Finset.mem_filter.mp hj).2⟩
    have hcard_pos_eq : (Finset.univ.filter fun j ↦ 0 < lam_hat j).card =
        (mmseCovariance SigmaH Xtr).rank := by
      classical
      let U := (hChat_psd.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
      have hUr : U * Uᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hChat_psd.isHermitian.eigenvectorUnitary.2
      have hUl : Uᴴ * U = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp hChat_psd.isHermitian.eigenvectorUnitary.2
      have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUr, hUl⟩, rfl⟩
      have hUh_unit : IsUnit Uᴴ := ⟨⟨Uᴴ, U, hUl, hUr⟩, rfl⟩
      have hspec : mmseCovariance SigmaH Xtr =
          U * Matrix.diagonal (fun i ↦ (lam_hat i : ℂ)) * Uᴴ :=
        hChat_psd.isHermitian.spectral_theorem
      have hrank : (mmseCovariance SigmaH Xtr).rank =
          (Matrix.diagonal fun i ↦ (lam_hat i : ℂ)).rank := by
        rw [hspec,
          Matrix.rank_mul_eq_left_of_isUnit_det Uᴴ _
            ((Matrix.isUnit_iff_isUnit_det Uᴴ).mp hUh_unit),
          Matrix.rank_mul_eq_right_of_isUnit_det U _
            ((Matrix.isUnit_iff_isUnit_det U).mp hU_unit)]
      rw [hrank, Matrix.rank_diagonal, ← Fintype.card_subtype]
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
      simp only [ne_eq, Complex.ofReal_eq_zero]
      exact ⟨fun hpos heq ↦ hpos.ne' heq,
        fun hne ↦ lt_of_le_of_ne (hChat_psd.eigenvalues_nonneg i) (Ne.symm hne)⟩
    have hrank_le : (mmseCovariance SigmaH Xtr).rank ≤ r := by
      let Dlam : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
      have hfac : mmseCovariance SigmaH Xtr =
          Uh * (Dlam * Uhᴴ * Xtr * (Xtrᴴ * SigmaH * Xtr + 1)⁻¹ * Xtrᴴ * Uh * Dlam) * Uhᴴ := by
        rw [mmseCovariance_def]
        conv_lhs => enter [1, 1, 1]; rw [hSigma]
        conv_lhs => enter [2]; rw [hSigma]
        simp only [Dlam, Matrix.mul_assoc]
      rw [hfac]
      exact (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width Uh))
    exact (Finset.card_le_card hsub).trans (hcard_pos_eq.trans_le hrank_le)
  let Δ : ℝ := Real.sqrt (6 * ξ)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  let κIdx := ↥S → ℤ × ℤ
  let sMode : ↥S → ℝ := fun l ↦ Real.sqrt (ξ / lam_hat l.1)
  have hsMode_pos : ∀ l : ↥S, 0 < sMode l := fun l ↦
    Real.sqrt_pos.mpr (div_pos hξ_pos (hξ_pos.trans (Finset.mem_filter.mp l.2).2))
  have hsMode_lt_one : ∀ l : ↥S, sMode l < 1 := fun l ↦ by
    have hlam_gt : ξ < lam_hat l.1 := (Finset.mem_filter.mp l.2).2
    have hdiv_lt : ξ / lam_hat l.1 < 1 := (div_lt_one (hξ_pos.trans hlam_gt)).mpr hlam_gt
    exact Real.sqrt_lt' one_pos |>.mpr (by simpa using hdiv_lt)
  let q : (Fin p → ℂ) → κIdx := fun y l ↦
    InformationTheory.complexQuantIndex Δ
      (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y) l.1)
  let g : κIdx → (Fin n → ℂ) := fun k ↦
    ecsqKLInverse μ hSigma_psd Xtr fun l : Fin n ↦
      if hl : l ∈ S then InformationTheory.complexQuantRecon Δ (k ⟨l, hl⟩) else 0
  let w : κIdx → ℝ := fun k ↦
    ∏ l : ↥S, geomIntWeight (sMode l) (k l).1 * geomIntWeight (sMode l) (k l).2
  have hw_pos : ∀ k : κIdx, 0 < w k := fun k ↦
    Finset.prod_pos fun l _ ↦
      mul_pos (geomIntWeight_pos (hsMode_pos l) _) (geomIntWeight_pos (hsMode_pos l) _)
  let wCoord : ↥S → (ℤ × ℤ) → ℝ := fun l ab ↦
    geomIntWeight (sMode l) ab.1 * geomIntWeight (sMode l) ab.2
  have hwCoord_sum : ∀ l : ↥S, Summable (wCoord l) ∧ ∑' ab : ℤ × ℤ, wCoord l ab ≤ 1 := fun l ↦ by
    have hs1 := summable_geomIntWeight (hsMode_pos l)
    have hp0 : ∀ m : ℤ, 0 ≤ geomIntWeight (sMode l) m := fun m ↦
      (geomIntWeight_pos (hsMode_pos l) m).le
    have hsum := summable_prod_of_summable_nonneg hs1 hs1 hp0 hp0
    have hts := tsum_prod_mul hs1 hs1 hp0 hp0
    have hl1 := tsum_geomIntWeight_le_one (hsMode_pos l)
    refine ⟨hsum, hts.symm ▸ ?_⟩
    have h0 : 0 ≤ ∑' m : ℤ, geomIntWeight (sMode l) m := tsum_nonneg hp0
    calc
      (∑' m, geomIntWeight (sMode l) m) * ∑' m, geomIntWeight (sMode l) m
          ≤ (∑' m, geomIntWeight (sMode l) m) * 1 := mul_le_mul_of_nonneg_left hl1 h0
      _ = ∑' m, geomIntWeight (sMode l) m := mul_one _
      _ ≤ 1 := hl1
  obtain ⟨hw_sum, hw_le⟩ := summable_pi_mul_le_one wCoord
    (fun l ab ↦ mul_nonneg (geomIntWeight_pos (hsMode_pos l) _).le
      (geomIntWeight_pos (hsMode_pos l) _).le)
    (fun l ↦ (hwCoord_sum l).1) (fun l ↦ (hwCoord_sum l).2)
  let P := channelPilotJointMeasure μ SigmaH Xtr
  let P_base := (TauCeti.Probability.properComplexGaussianMeasure μ SigmaH).prod
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin p → ℂ) 1)
  have hobs_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ (q.1, Xtrᴴ *ᵥ q.1 + q.2)) :=
    measurable_fst.prodMk ((measurable_mulVecOp Xtrᴴ).comp measurable_fst |>.add measurable_snd)
  have hy_meas : Measurable (fun q : (Fin n → ℂ) × (Fin p → ℂ) ↦ Xtrᴴ *ᵥ q.1 + q.2) :=
    (measurable_mulVecOp Xtrᴴ).comp measurable_fst |>.add measurable_snd
  have : IsProbabilityMeasure P := isProbabilityMeasure_channelPilotJointMeasure μ SigmaH Xtr
  have hmeas_est : Measurable (mmseEstimate μ SigmaH Xtr) :=
    measurable_const.add
      ((measurable_mulVecOp (mmseGain SigmaH Xtr)).comp (measurable_id.sub measurable_const))
  have hmeas_kl : Measurable (ecsqKLTransform μ hSigma_psd Xtr) :=
    (measurable_mulVecOp (ecsqUnitary hSigma_psd Xtr)ᴴ).comp (measurable_id.sub measurable_const)
  have hmeas_q : Measurable q :=
    Measurable.of_eval fun l ↦
      (InformationTheory.measurable_complexQuantIndex Δ).comp
        ((measurable_pi_apply l.1).comp (hmeas_kl.comp hmeas_est))
  let P_u := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin n → ℂ)
    (Matrix.diagonal fun i ↦ (lam_hat i : ℂ))
  have hlaw_est : P_base.map (fun r ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2)) =
      TauCeti.Probability.properComplexGaussianMeasure μ (mmseCovariance SigmaH Xtr) :=
    law_mmseEstimate μ hSigma_psd Xtr
  have hhhat_meas : Measurable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2)) := hmeas_est.comp hy_meas
  have hlaw_kl : P_base.map (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) = P_u := by
    have hcomp : (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) =
        ecsqKLTransform μ hSigma_psd Xtr ∘
          (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
            mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2)) := rfl
    rw [hcomp, ← Measure.map_map hmeas_kl hhhat_meas, hlaw_est]
    exact law_ecsqKLTransform μ hSigma_psd Xtr
  have hPsnd_eq : P.snd = P_base.map (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ Xtrᴴ *ᵥ r.1 + r.2) := by
    rw [Measure.snd, show P = P_base.map (fun r ↦ (r.1, Xtrᴴ *ᵥ r.1 + r.2)) from rfl,
      Measure.map_map measurable_snd hobs_meas]
    rfl
  have hmeas_kl_est : Measurable (fun y : Fin p → ℂ ↦
      ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) :=
    hmeas_kl.comp hmeas_est
  have hPsnd_kl : P.snd.map (fun y : Fin p → ℂ ↦
      ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) = P_u := by
    have hcomp : (fun y : Fin p → ℂ ↦
        ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) =
        (ecsqKLTransform μ hSigma_psd Xtr ∘ mmseEstimate μ SigmaH Xtr) := rfl
    rw [hPsnd_eq, hcomp, Measure.map_map (hmeas_kl.comp hmeas_est) hy_meas]
    exact hlaw_kl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrate_ptwise : ∀ u : Fin n → ℂ,
      -Real.logb 2 (w fun l : ↥S ↦ InformationTheory.complexQuantIndex Δ (u l.1)) ≤
        ∑ l : ↥S, (2 * Real.logb 2 (4 / sMode l) + sMode l / Real.log 2 +
          (2 * sMode l / (Δ * Real.log 2)) * ‖u l.1‖) := by
    intro u
    have hw_eq : -Real.logb 2 (w fun l : ↥S ↦ InformationTheory.complexQuantIndex Δ (u l.1)) =
        ∑ l : ↥S,
          (-Real.logb 2 (geomIntWeight (sMode l) (InformationTheory.quantIndex Δ (u l.1).re)) +
            -Real.logb 2
              (geomIntWeight (sMode l) (InformationTheory.quantIndex Δ (u l.1).im))) := by
      dsimp only [w]
      rw [Real.logb_prod Finset.univ
        (fun l : ↥S ↦ geomIntWeight (sMode l) (InformationTheory.complexQuantIndex Δ (u l.1)).1 *
          geomIntWeight (sMode l) (InformationTheory.complexQuantIndex Δ (u l.1)).2)
        (fun l _ ↦
          (mul_pos (geomIntWeight_pos (hsMode_pos l) _)
            (geomIntWeight_pos (hsMode_pos l) _)).ne'),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Real.logb_mul (geomIntWeight_pos (hsMode_pos l) _).ne'
        (geomIntWeight_pos (hsMode_pos l) _).ne']
      simp only [InformationTheory.complexQuantIndex_def]
      ring
    rw [hw_eq]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hre := neg_logb_geomIntWeight_le (hsMode_pos l) (hsMode_lt_one l).le hΔ_pos
      (x := (u l.1).re)
    have him := neg_logb_geomIntWeight_le (hsMode_pos l) (hsMode_lt_one l).le hΔ_pos
      (x := (u l.1).im)
    have habs_re : |(u l.1).re| ≤ ‖u l.1‖ := Complex.abs_re_le_norm (u l.1)
    have habs_im : |(u l.1).im| ≤ ‖u l.1‖ := Complex.abs_im_le_norm (u l.1)
    have hcoeff_nn : 0 ≤ sMode l / Δ / Real.log 2 := by positivity
    have h1 : (sMode l / Δ * |(u l.1).re| + sMode l / 2) / Real.log 2 ≤
        (sMode l / Δ * ‖u l.1‖ + sMode l / 2) / Real.log 2 := by gcongr
    have h2 : (sMode l / Δ * |(u l.1).im| + sMode l / 2) / Real.log 2 ≤
        (sMode l / Δ * ‖u l.1‖ + sMode l / 2) / Real.log 2 := by gcongr
    have hadd_eq :
        2 * Real.logb 2 (4 / sMode l) +
          (sMode l / Δ * ‖u l.1‖ + sMode l / 2) / Real.log 2 +
          (sMode l / Δ * ‖u l.1‖ + sMode l / 2) / Real.log 2 =
        2 * Real.logb 2 (4 / sMode l) + sMode l / Real.log 2 +
          (2 * sMode l / (Δ * Real.log 2)) * ‖u l.1‖ := by ring
    linarith
  have hrate_nonneg : ∀ y : Fin p → ℂ, 0 ≤ -Real.logb 2 (w (q y)) := fun y ↦ by
    have hw_le1 : w (q y) ≤ 1 :=
      (hw_sum.le_tsum (q y) fun k _ ↦ (hw_pos k).le).trans hw_le
    rw [neg_nonneg]
    exact Real.logb_nonpos one_lt_two (hw_pos (q y)).le hw_le1
  let B : (Fin n → ℂ) → ℝ := fun u ↦ ∑ l : ↥S,
    (2 * Real.logb 2 (4 / sMode l) + sMode l / Real.log 2 +
      (2 * sMode l / (Δ * Real.log 2)) * ‖u l.1‖)
  have hB_meas : Measurable B :=
    Finset.measurable_sum Finset.univ fun l _ ↦
      measurable_const.add (measurable_const.mul (measurable_pi_apply l.1).norm)
  have hrate_memLp : MemLp (fun y : Fin p → ℂ ↦ -Real.logb 2 (w (q y))) 2 P.snd := by
    have hmeas_rate : Measurable (fun y : Fin p → ℂ ↦ -Real.logb 2 (w (q y))) :=
      (((measurable_of_countable w).comp hmeas_q).log.div_const (Real.log 2)).neg
    have hB_mem : MemLp B 2 P_u := by
      refine memLp_finset_sum_op Finset.univ fun l _ ↦ (memLp_const _).add ?_
      have hu2 : MemLp (fun u : Fin n → ℂ ↦ u l.1) 2 P_u :=
        TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l.1 2 (by simp)
      exact (hu2.norm).const_mul (2 * sMode l / (Δ * Real.log 2))
    have hB_snd : MemLp (fun y : Fin p → ℂ ↦
        B (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))) 2 P.snd := by
      have hcomp_eq : (fun y : Fin p → ℂ ↦
          B (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))) =
          B ∘ (fun y : Fin p → ℂ ↦
            ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) := rfl
      rw [hcomp_eq, ← memLp_map_measure_iff (hPsnd_kl.symm ▸ hB_mem.aestronglyMeasurable)
        hmeas_kl_est.aemeasurable, hPsnd_kl]
      exact hB_mem
    refine hB_snd.mono hmeas_rate.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hrate_nonneg y)]
    exact (hrate_ptwise (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))).trans
      (le_abs_self _)
  have hrate_int_le : ∫ y : Fin p → ℂ, -Real.logb 2 (w (q y)) ∂P.snd ≤ R_ul := by
    have hB_int_u : Integrable B P_u := by
      refine integrable_finsetSum Finset.univ fun l _ ↦ (integrable_const _).add ?_
      have hu2 : MemLp (fun u : Fin n → ℂ ↦ u l.1) 2 P_u :=
        TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l.1 2 (by simp)
      exact (hu2.integrable one_le_two).norm.const_mul _
    have hB_int_snd : Integrable (fun y : Fin p → ℂ ↦
        B (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))) P.snd := by
      have hcomp_eq : (fun y : Fin p → ℂ ↦
          B (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))) =
          B ∘ (fun y : Fin p → ℂ ↦
            ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) := rfl
      rw [hcomp_eq, ← integrable_map_measure (hPsnd_kl.symm ▸ hB_int_u.aestronglyMeasurable)
        hmeas_kl_est.aemeasurable, hPsnd_kl]
      exact hB_int_u
    have hrate_le_B :
        ∫ y : Fin p → ℂ, -Real.logb 2 (w (q y)) ∂P.snd ≤
          ∫ u : Fin n → ℂ, B u ∂P_u := by
      calc
        ∫ y : Fin p → ℂ, -Real.logb 2 (w (q y)) ∂P.snd
            ≤ ∫ y : Fin p → ℂ,
                B (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) ∂P.snd :=
              integral_mono (hrate_memLp.integrable one_le_two) hB_int_snd fun y ↦ hrate_ptwise _
        _ = ∫ u : Fin n → ℂ, B u ∂(P.snd.map fun y : Fin p → ℂ ↦
              ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y)) := by
              rw [integral_map hmeas_kl_est.aemeasurable
                (hPsnd_kl.symm ▸ hB_meas.aestronglyMeasurable)]
        _ = ∫ u : Fin n → ℂ, B u ∂P_u := by rw [hPsnd_kl]
    have hu_sq_int : ∀ l : ↥S,
        ∫ u : Fin n → ℂ, ‖u l.1‖ ^ 2 ∂P_u = lam_hat l.1 := fun l ↦ by
      have hval := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin n → ℂ) (Matrix.PosSemidef.diagonal fun i ↦
          Complex.zero_le_real.mpr (hChat_psd.eigenvalues_nonneg i)) l.1
      simpa [Matrix.diagonal_apply, P_u] using hval
    have hu_norm_le : ∀ l : ↥S,
        ∫ u : Fin n → ℂ, ‖u l.1‖ ∂P_u ≤ Real.sqrt (lam_hat l.1) := fun l ↦ by
      have hlam_pos : 0 < lam_hat l.1 := hξ_pos.trans (Finset.mem_filter.mp l.2).2
      have hu2 : Integrable (fun u : Fin n → ℂ ↦ ‖u l.1‖ ^ 2) P_u := by
        simpa [P_u] using
          TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ l.1
      have hu1 : Integrable (fun u : Fin n → ℂ ↦ ‖u l.1‖) P_u :=
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l.1 2
          (by simp)).integrable one_le_two |>.norm
      have hpt : ∀ u : Fin n → ℂ,
          (2 * Real.sqrt (lam_hat l.1)) * ‖u l.1‖ ≤ ‖u l.1‖ ^ 2 + lam_hat l.1 := fun u ↦ by
        have hsq : 0 ≤ (‖u l.1‖ - Real.sqrt (lam_hat l.1)) ^ 2 := sq_nonneg _
        have hsqrt_sq : Real.sqrt (lam_hat l.1) ^ 2 = lam_hat l.1 := Real.sq_sqrt hlam_pos.le
        linarith
      have hint_rhs : Integrable (fun u : Fin n → ℂ ↦ ‖u l.1‖ ^ 2 + lam_hat l.1) P_u :=
        hu2.add (integrable_const _)
      have hmono := integral_mono (hu1.const_mul _) hint_rhs hpt
      rw [integral_const_mul, integral_add hu2 (integrable_const _), integral_const,
        probReal_univ, one_smul, hu_sq_int l] at hmono
      have hmul_le : (2 * Real.sqrt (lam_hat l.1)) * ∫ u : Fin n → ℂ, ‖u l.1‖ ∂P_u ≤
          (2 * Real.sqrt (lam_hat l.1)) * Real.sqrt (lam_hat l.1) := by
        have : Real.sqrt (lam_hat l.1) * Real.sqrt (lam_hat l.1) = lam_hat l.1 :=
          Real.mul_self_sqrt hlam_pos.le
        linarith
      exact le_of_mul_le_mul_left hmul_le (by positivity)
    have hB_le_sum : ∫ u : Fin n → ℂ, B u ∂P_u ≤
        ∑ l : ↥S, (Real.logb 2 (lam_hat l.1 / ξ) + opBlockExcessPerMode) := by
      have hterm_int : ∀ l : ↥S, Integrable (fun u : Fin n → ℂ ↦
          2 * Real.logb 2 (4 / sMode l) + sMode l / Real.log 2 +
            (2 * sMode l / (Δ * Real.log 2)) * ‖u l.1‖) P_u := fun l ↦
        (integrable_const _).add
          (((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l.1 2
            (by simp)).integrable one_le_two).norm.const_mul _)
      rw [show B = fun u ↦ ∑ l : ↥S,
          (2 * Real.logb 2 (4 / sMode l) + sMode l / Real.log 2 +
            (2 * sMode l / (Δ * Real.log 2)) * ‖u l.1‖) from rfl,
        integral_finsetSum Finset.univ fun l _ ↦ hterm_int l]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      have hlam_pos : 0 < lam_hat l.1 := hξ_pos.trans (Finset.mem_filter.mp l.2).2
      have hhu1 : Integrable (fun u : Fin n → ℂ ↦ ‖u l.1‖) P_u :=
        ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l.1 2
          (by simp)).integrable one_le_two).norm
      rw [integral_add (integrable_const _) (hhu1.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul]
      have hnorm_bnd : (2 * sMode l / (Δ * Real.log 2)) * ∫ u, ‖u l.1‖ ∂P_u ≤
          (2 * sMode l / (Δ * Real.log 2)) * Real.sqrt (lam_hat l.1) :=
        mul_le_mul_of_nonneg_left (hu_norm_le l) (by positivity)
      have hprod_eq : (2 * sMode l / (Δ * Real.log 2)) * Real.sqrt (lam_hat l.1) =
          (2 / (Real.sqrt 6 * Real.log 2)) := by
        dsimp only [sMode, Δ]
        rw [Real.sqrt_div hξ_pos.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
        have hsqrt_lam_ne : Real.sqrt (lam_hat l.1) ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
        have hsqrt_xi_ne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ_pos).ne'
        field_simp [hsqrt_lam_ne, hsqrt_xi_ne, hlog2.ne']
      have hsqrt6_gt_one : (1 : ℝ) < Real.sqrt 6 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hlog2_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
        linarith [Real.log_two_gt_d9]
      have hterm2_le : (2 / (Real.sqrt 6 * Real.log 2)) ≤ 4 := by
        have hden : (1 / 2 : ℝ) < Real.sqrt 6 * Real.log 2 := by nlinarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hs_div_log2 : sMode l / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ hlog2]
        linarith [(hsMode_lt_one l).le]
      have hlog_id : 2 * Real.logb 2 (4 / sMode l) = 4 + Real.logb 2 (lam_hat l.1 / ξ) := by
        have hs0 : sMode l ≠ 0 := (hsMode_pos l).ne'
        rw [Real.logb_div (by norm_num) hs0, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one, Nat.cast_ofNat]
        have hsq : Real.logb 2 (sMode l) * 2 = Real.logb 2 (ξ / lam_hat l.1) := by
          rw [mul_comm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.logb_pow]
          dsimp only [sMode]
          rw [Real.sq_sqrt (div_pos hξ_pos hlam_pos).le]
        have hinv : -Real.logb 2 (ξ / lam_hat l.1) = Real.logb 2 (lam_hat l.1 / ξ) := by
          rw [← Real.logb_inv, inv_div]
        linarith
      dsimp only [opBlockExcessPerMode]
      linarith
    have hsum_active_le : (∑ l : ↥S, Real.logb 2 (lam_hat l.1 / ξ)) ≤
        InformationTheory.gaussianRateDistortion lam_hat Dq := by
      have hsub1 : (∑ l : ↥S, Real.logb 2 (lam_hat l.1 / ξ)) =
          ∑ l ∈ S, max 0 (Real.logb 2 (lam_hat l / ξ)) := by
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hlam_gt : ξ < lam_hat l.1 := (Finset.mem_filter.mp l.2).2
        have hge : 1 ≤ lam_hat l.1 / ξ := (one_le_div hξ_pos).mpr hlam_gt.le
        have hlog_nn : 0 ≤ Real.logb 2 (lam_hat l.1 / ξ) := by
          rw [← Real.logb_one (b := 2)]
          exact Real.logb_le_logb_of_le one_lt_two zero_lt_one hge
        exact (max_eq_right hlog_nn).symm
      rw [hsub1, InformationTheory.gaussianRateDistortion_def,
        InformationTheory.reverseWaterfillRate_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ le_max_left 0 _
    have hcard_le_real : (S.card : ℝ) * opBlockExcessPerMode ≤ opBlockExcessPerMode * (r : ℝ) := by
      rw [mul_comm (S.card : ℝ)]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_act_le)
        (by norm_num [opBlockExcessPerMode])
    calc
      ∫ y : Fin p → ℂ, -Real.logb 2 (w (q y)) ∂P.snd
          ≤ ∫ u : Fin n → ℂ, B u ∂P_u := hrate_le_B
      _ ≤ ∑ l : ↥S, (Real.logb 2 (lam_hat l.1 / ξ) + opBlockExcessPerMode) := hB_le_sum
      _ = (∑ l : ↥S, Real.logb 2 (lam_hat l.1 / ξ)) + (S.card : ℝ) * opBlockExcessPerMode := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
              nsmul_eq_mul]
      _ ≤ InformationTheory.gaussianRateDistortion lam_hat Dq +
            opBlockExcessPerMode * (r : ℝ) := add_le_add hsum_active_le hcard_le_real
      _ = R_ul := by rw [hgrd_eq]; dsimp only [R_eff]; ring
  -- Now prove `MemLp 2` and expectation bound for distortion `sqEuclideanDist n h (g (q y))`.
  let q_kl : (Fin n → ℂ) → (Fin n → ℂ) := fun u l ↦
    if l ∈ S then InformationTheory.complexScalarQuantizer Δ (u l) else 0
  have hgq_eq : ∀ y : Fin p → ℂ,
      g (q y) = ecsqKLInverse μ hSigma_psd Xtr
        (q_kl (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr y))) := fun y ↦ by
    dsimp only [g, q, q_kl]
    congr 1
  have hkl_diff_sq : ∀ h_hat : Fin n → ℂ,
      ∑ i : Fin n, ‖h_hat i - ecsqKLInverse μ hSigma_psd Xtr
        (q_kl (ecsqKLTransform μ hSigma_psd Xtr h_hat)) i‖ ^ 2 =
      ∑ l : Fin n, ‖ecsqKLTransform μ hSigma_psd Xtr h_hat l -
        q_kl (ecsqKLTransform μ hSigma_psd Xtr h_hat) l‖ ^ 2 := fun h_hat ↦
    ecsqKLInverse_norm_sq_sub μ hSigma_psd Xtr h_hat
      (q_kl (ecsqKLTransform μ hSigma_psd Xtr h_hat))
  have hkl_err_ptwise : ∀ u : Fin n → ℂ,
      ∑ l : Fin n, ‖u l - q_kl u l‖ ^ 2 ≤ (S.card : ℝ) * (Δ ^ 2 / 2) + ∑ l ∈ Sᶜ, ‖u l‖ ^ 2 := by
    intro u
    rw [← Finset.sum_add_sum_compl S]
    refine add_le_add ?_ (Finset.sum_le_sum fun l hl ↦ ?_)
    · calc
        ∑ l ∈ S, ‖u l - q_kl u l‖ ^ 2
            ≤ ∑ _l ∈ S, (Δ ^ 2 / 2) := Finset.sum_le_sum fun l hl ↦ by
                have hle := InformationTheory.norm_complexScalarQuantizer_sub_sq_le hΔ_pos (u l)
                simpa only [q_kl, hl, ↓reduceIte, norm_sub_rev] using hle
        _ = (S.card : ℝ) * (Δ ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    · have hl_not : l ∉ S := Finset.mem_compl.mp hl
      simp [q_kl, hl_not]
  have hmeas_gq : Measurable (fun y : Fin p → ℂ ↦ g (q y)) :=
    (measurable_of_countable g).comp hmeas_q
  let B_kl : (Fin n → ℂ) → ℝ := fun u ↦ (S.card : ℝ) * (Δ ^ 2 / 2) + ∑ l ∈ Sᶜ, ‖u l‖ ^ 2
  have hkl_obs_meas : Measurable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) :=
    hmeas_kl.comp hhhat_meas
  have hdiff_meas : Measurable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ∑ j : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) j -
        g (q (Xtrᴴ *ᵥ r.1 + r.2)) j‖ ^ 2) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (((measurable_pi_apply j).comp hhhat_meas).sub
        ((measurable_pi_apply j).comp (hmeas_gq.comp hy_meas))).norm.pow_const 2
  have hdiff_mem2 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      ∑ j : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) j -
        g (q (Xtrᴴ *ᵥ r.1 + r.2)) j‖ ^ 2) 2 P_base := by
    have hBkl_mem : MemLp B_kl 2 P_u := by
      refine (memLp_const _).add (memLp_finset_sum_op Sᶜ fun l _ ↦ ?_)
      have hu4 : MemLp (fun u : Fin n → ℂ ↦ u l) 4 P_u :=
        TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 _ l 4 (by simp)
      have h42 : ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) = 2 := by
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      have hsq := hu4.norm_rpow_div 2
      rw [h42] at hsq
      simpa using hsq
    have hBkl_base : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ B_kl
        (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2)))) 2
        P_base := by
      change MemLp (B_kl ∘ fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) 2
          P_base
      rw [← memLp_map_measure_iff (hlaw_kl.symm ▸ hBkl_mem.aestronglyMeasurable)
        hkl_obs_meas.aemeasurable, hlaw_kl]
      exact hBkl_mem
    refine hBkl_base.mono hdiff_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), hgq_eq, hkl_diff_sq]
    exact (hkl_err_ptwise _).trans (le_abs_self _)
  have hdist_memLp : MemLp (fun p : (Fin n → ℂ) × (Fin p → ℂ) ↦
      InformationTheory.sqEuclideanDist n p.1 (g (q p.2))) 2 P := by
    have hmeas_d : Measurable (fun p : (Fin n → ℂ) × (Fin p → ℂ) ↦
        InformationTheory.sqEuclideanDist n p.1 (g (q p.2))) :=
      (InformationTheory.measurable_sqEuclideanDist n).comp
        (measurable_fst.prodMk (hmeas_gq.comp measurable_snd))
    change MemLp (fun p : (Fin n → ℂ) × (Fin p → ℂ) ↦
        InformationTheory.sqEuclideanDist n p.1 (g (q p.2))) 2
      (P_base.map (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ (r.1, Xtrᴴ *ᵥ r.1 + r.2)))
    rw [memLp_map_measure_iff hmeas_d.aestronglyMeasurable hobs_meas.aemeasurable]
    change MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        ∑ i : Fin n, ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) 2 P_base
    have h1_mem2 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        2 * ∑ i : Fin n, ‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ ^ 2 +
          2 * ∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
            g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) 2 P_base := by
      refine ((memLp_finset_sum_op Finset.univ fun i _ ↦ ?_).const_mul 2).add
        (hdiff_mem2.const_mul 2)
      have hq1_4 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ r.1 i) 4 P_base :=
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ SigmaH i 4
          (by simp)).comp_measurePreserving MeasureTheory.measurePreserving_fst
      have hhat_4 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i) 4 P_base := by
        have hmap : MemLp (fun x : Fin n → ℂ ↦ x i) 4
            (P_base.map (fun r ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) := by
          rw [hlaw_est]
          exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ _ i 4 (by simp)
        exact (memLp_map_measure_iff hmap.aestronglyMeasurable hhhat_meas.aemeasurable).mp hmap
      have hsq : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          ‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ ^ (2 : ℝ))
          ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) P_base := (hq1_4.sub hhat_4).norm_rpow_div 2
      have h42 : ((4 : ℝ≥0∞) / (2 : ℝ≥0∞)) = 2 := by
        rw [show (4 : ℝ≥0∞) = (2 : ℝ≥0∞) * 2 by norm_num,
          ENNReal.mul_div_cancel_right (by norm_num) (by norm_num)]
      rw [h42] at hsq
      simpa only [Real.rpow_two] using hsq
    have hsum_meas : Measurable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        ∑ i : Fin n, ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        (((measurable_pi_apply i).comp measurable_fst).sub
          ((measurable_pi_apply i).comp (hmeas_gq.comp hy_meas))).norm.pow_const 2
    refine h1_mem2.mono hsum_meas.aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Real.norm_of_nonneg
      (add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))]
    calc
      ∑ i : Fin n, ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2
          ≤ ∑ i : Fin n, (2 * ‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ ^ 2 +
              2 * ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
                g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htri : ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ≤
                ‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ +
                  ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
                    g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ := by
              rw [show r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i =
                  (r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i) +
                    (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
                      g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) by ring]
              exact norm_add_le _ _
            have hsq : ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2 ≤
                (‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ +
                  ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
                    g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            linarith [sq_nonneg (‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ -
              ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖)]
      _ = 2 * ∑ i : Fin n, ‖r.1 i - mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i‖ ^ 2 +
            2 * ∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
              g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hgq_mem2 : ∀ i : Fin n, MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
      g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) 2 P_base := fun i ↦ by
    have hhhat_2 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i) 2 P_base := by
      have hmap : MemLp (fun x : Fin n → ℂ ↦ x i) 2
          (P_base.map (fun r ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) := by
        rw [hlaw_est]
        exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure μ _ i 2 (by simp)
      exact (memLp_map_measure_iff hmap.aestronglyMeasurable hhhat_meas.aemeasurable).mp hmap
    have hdiff_2 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
        mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
          g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) 2 P_base := by
      have hmeas_di : Measurable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) :=
        ((measurable_pi_apply i).comp hhhat_meas).sub
          ((measurable_pi_apply i).comp (hmeas_gq.comp hy_meas))
      have hsq_mem1 : MemLp (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
            g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) 1 P_base :=
        (hdiff_mem2.mono_exponent one_le_two).mono (hmeas_di.norm.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun r ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact Finset.single_le_sum (f := fun j : Fin n ↦
              ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) j -
                g (q (Xtrᴴ *ᵥ r.1 + r.2)) j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
      have h_int : Integrable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
          ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
            g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ (2 : ℝ)) P_base := by
        simpa only [Real.rpow_two] using hsq_mem1.integrable le_rfl
      rw [← memLp_norm_rpow_iff (q := (2 : ℝ≥0∞)) hmeas_di.aestronglyMeasurable
        (by norm_num) (by norm_num)]
      have h22 : ((2 : ℝ≥0∞) / (2 : ℝ≥0∞)) = 1 :=
        ENNReal.div_self (by norm_num) (by norm_num)
      rw [h22]
      simpa only [ENNReal.toReal_ofNat, memLp_one_iff_integrable] using h_int
    have heq_sub : (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) =
        fun r ↦ mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
          (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i) := by
      ext r; ring
    rw [heq_sub]
    exact hhhat_2.sub hdiff_2
  have hdist_int_le :
      ∫ p : (Fin n → ℂ) × (Fin p → ℂ),
        InformationTheory.sqEuclideanDist n p.1 (g (q p.2)) ∂P ≤
      mmseDistortion SigmaH Xtr + 3 * Dq := by
    have hmeas_d : Measurable (fun p : (Fin n → ℂ) × (Fin p → ℂ) ↦
        InformationTheory.sqEuclideanDist n p.1 (g (q p.2))) :=
      (InformationTheory.measurable_sqEuclideanDist n).comp
        (measurable_fst.prodMk (hmeas_gq.comp measurable_snd))
    rw [show P = P_base.map (fun r ↦ (r.1, Xtrᴴ *ᵥ r.1 + r.2)) from rfl,
      integral_map hobs_meas.aemeasurable hmeas_d.aestronglyMeasurable]
    change ∫ r : (Fin n → ℂ) × (Fin p → ℂ),
        (∑ i : Fin n, ‖r.1 i - g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) ∂P_base ≤
      mmseDistortion SigmaH Xtr + 3 * Dq
    rw [mse_eq_mmseDistortion_add μ hSigma_psd Xtr hmeas_gq hgq_mem2]
    refine add_le_add le_rfl ?_
    have hB_kl_int_u : Integrable B_kl P_u := by
      refine (integrable_const _).add (integrable_finsetSum Sᶜ fun l _ ↦ ?_)
      simpa [P_u] using
        TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ l
    have hB_kl_val : ∫ u : Fin n → ℂ, B_kl u ∂P_u ≤ 3 * Dq := by
      have hint_inact : ∀ l : Fin n, Integrable (fun u : Fin n → ℂ ↦ ‖u l‖ ^ 2) P_u := fun l ↦ by
        simpa [P_u] using
          TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure 0 _ l
      rw [show B_kl = fun u ↦ (S.card : ℝ) * (Δ ^ 2 / 2) + ∑ l ∈ Sᶜ, ‖u l‖ ^ 2 from rfl,
        integral_add (integrable_const _) (integrable_finsetSum Sᶜ fun l _ ↦ hint_inact l),
        integral_const, probReal_univ, one_smul, integral_finsetSum Sᶜ fun l _ ↦ hint_inact l]
      have hterm_eq : ∀ l : Fin n, ∫ u : Fin n → ℂ, ‖u l‖ ^ 2 ∂P_u = lam_hat l := fun l ↦ by
        have hval := TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
          (0 : Fin n → ℂ) (Matrix.PosSemidef.diagonal fun i ↦
            Complex.zero_le_real.mpr (hChat_psd.eigenvalues_nonneg i)) l
        simpa [Matrix.diagonal_apply, P_u] using hval
      simp_rw [hterm_eq]
      have hΔ_sq : Δ ^ 2 / 2 = 3 * ξ := by
        dsimp only [Δ]; rw [Real.sq_sqrt (by positivity)]; ring
      rw [hΔ_sq, ← hdist_ξ, InformationTheory.reverseWaterfillDist_def,
        ← Finset.sum_add_sum_compl S]
      have hsum_act_eq : (∑ l ∈ S, min ξ (lam_hat l)) = (S.card : ℝ) * ξ := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun l hl ↦ min_eq_left (Finset.mem_filter.mp hl).2.le
      have hsum_inact_eq : (∑ l ∈ Sᶜ, min ξ (lam_hat l)) = ∑ l ∈ Sᶜ, lam_hat l :=
        Finset.sum_congr rfl fun l hl ↦ min_eq_right
          (not_lt.mp fun hlt ↦ Finset.mem_compl.mp hl
            (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlt⟩))
      rw [hsum_act_eq, hsum_inact_eq, mul_add]
      have hsum_nn : 0 ≤ ∑ l ∈ Sᶜ, lam_hat l :=
        Finset.sum_nonneg fun l _ ↦ hChat_psd.eigenvalues_nonneg l
      linarith
    have hdiff_int_le :
        ∫ r : (Fin n → ℂ) × (Fin p → ℂ),
          (∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
            g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) ∂P_base ≤
        ∫ u : Fin n → ℂ, B_kl u ∂P_u := by
      have hBkl_base : Integrable (fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦ B_kl
          (ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))))
          P_base := by
        change Integrable (B_kl ∘ fun r : (Fin n → ℂ) × (Fin p → ℂ) ↦
            ecsqKLTransform μ hSigma_psd Xtr (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2)))
            P_base
        rw [← integrable_map_measure (hlaw_kl.symm ▸ hB_kl_int_u.aestronglyMeasurable)
          hkl_obs_meas.aemeasurable, hlaw_kl]
        exact hB_kl_int_u
      have hmono :
          ∫ r : (Fin n → ℂ) × (Fin p → ℂ),
            (∑ i : Fin n, ‖mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2) i -
              g (q (Xtrᴴ *ᵥ r.1 + r.2)) i‖ ^ 2) ∂P_base ≤
          ∫ r : (Fin n → ℂ) × (Fin p → ℂ),
            B_kl (ecsqKLTransform μ hSigma_psd Xtr
              (mmseEstimate μ SigmaH Xtr (Xtrᴴ *ᵥ r.1 + r.2))) ∂P_base := by
        refine integral_mono (hdiff_mem2.integrable one_le_two) hBkl_base fun r ↦ ?_
        rw [hgq_eq, hkl_diff_sq]
        exact hkl_err_ptwise _
      refine hmono.trans_eq ?_
      have hB_kl_meas : Measurable B_kl :=
        measurable_const.add
          (Finset.measurable_sum Sᶜ fun l _ ↦ (measurable_pi_apply l).norm.pow_const 2)
      rw [← hlaw_kl, integral_map hkl_obs_meas.aemeasurable
        (hlaw_kl.symm ▸ hB_kl_meas.aestronglyMeasurable)]
    exact hdiff_int_le.trans hB_kl_val
  refine InformationTheory.isAchievableRemoteRD_of_typicalSet
    P (InformationTheory.sqEuclideanDist n) (InformationTheory.measurable_sqEuclideanDist n)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) q hmeas_q g w hw_pos hw_sum hw_le μ
    (memLp_sqEuclideanDist_const μ Xtr) ?_ hrate_memLp
    hdist_memLp hrate_int_le hdist_int_le
  have h0 : 0 ≤ opBlockExcessPerMode * (r : ℝ) :=
    mul_nonneg (by norm_num [opBlockExcessPerMode_def]) (Nat.cast_nonneg r)
  exact h0.trans hR.le

end Papers.arxiv_2207_10591

end
