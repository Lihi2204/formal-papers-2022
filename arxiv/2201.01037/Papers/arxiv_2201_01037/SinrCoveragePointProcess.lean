module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenwu Zhang, Hancheng Lu, Zhuojia Gu,
   "Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
   Backhaul", arXiv:2201.01037 (v1), https://arxiv.org/abs/2201.01037. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01037.SinrCoverageMaster
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Sub

/-!
# Marked-PPP Campbell–Slivnyak–Mecke Derivation of SINR Coverage

Specializes the two-tier master theorem `markedPpp_twoTier_sinrCoverage_sub_eq` to derive the
analytical SBS access, MBS access, and wireless backhaul SINR coverage integrals of Proposition 1
and Appendix C of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of
Cache-Enabled mmWave HetNets with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».markedPpp_sbsAccessSubCoverage_eq`,
  `Papers.«arxiv-2201.01037».markedPpp_sbsAccessCoverage_eq`: exact Campbell–Slivnyak–Mecke
  derivation of downlink SBS access SINR coverage (`P_{s,k}^{cov}`, `P_s^{cov}`).
* `Papers.«arxiv-2201.01037».markedPpp_mbsAccessSubCoverage_eq`,
  `Papers.«arxiv-2201.01037».markedPpp_mbsAccessCoverage_eq`: exact Campbell–Slivnyak–Mecke
  derivation of downlink MBS access SINR coverage (`P_{m,k}^{cov}`, `P_m^{cov}`).
* `Papers.«arxiv-2201.01037».markedPpp_backhaulSubCoverage_eq`,
  `Papers.«arxiv-2201.01037».markedPpp_backhaulCoverage_eq`: exact Campbell–Slivnyak–Mecke
  derivation of wireless backhaul SINR coverage (`P_{bh,k}^{cov}`, `P_{bh}^{cov}`).

## Source correspondence

* Section III-C, Proposition 1 & Appendix C (`Alter_APT1211revise.tex:662-742, 1388-1443`,
  `\label{ProUserSINRCoverageProbability}`, `\label{UserSBSSINRCoverageProbability}`,
  `\label{UserMBSSINRCoverageProbability}`, `\label{BHSINRCoverageProbability}`).
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

private theorem isPoissonRandomMeasure_zero_marked {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β θ : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure P
      (fun _ ↦ (0 : Measure MarkedBsPoint)) (tierMarkedIntensity 0 β θ) := by
  rw [show tierMarkedIntensity 0 β θ = 0 by simp [tierMarkedIntensity_def, planarPppIntensity_def],
    TauCeti.Probability.isPoissonRandomMeasure_iff]
  refine ⟨measurable_const, ⟨fun n A _ _ ↦ ⟨?_, fun i ↦ ⟨aemeasurable_const, ?_⟩⟩,
    fun A _ hinf ↦ by simp at hinf⟩⟩
  · simp only [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _; classical
    by_cases hall : ∀ i ∈ S, (0 : ℝ≥0∞) ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) =
          univ := by
        ext ω; simp only [mem_iInter, mem_preimage, mem_univ, iff_true]; exact hall
      rw [Finset.prod_eq_one fun i hi ↦ by
        rw [show ((fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) = univ by
          ext ω; simp [hall i hi], measure_univ], hinter, measure_univ]
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      rw [show (⋂ i ∈ S, (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) ⁻¹' sets i) = ∅ by
        ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false]
        exact fun h ↦ hnot (by simpa using h i₀ hi₀), measure_empty, eq_comm]
      exact Finset.prod_eq_zero hi₀ (by
        rw [show ((fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i₀)) ⁻¹' sets i₀) = ∅ by
          ext ω; simp [hnot], measure_empty])
  · have hmap : P.map (fun _ : Ω ↦ (0 : Measure MarkedBsPoint) (A i)) = Measure.dirac 0 := by
      ext s hs; by_cases h0s : (0 : ℝ≥0∞) ∈ s <;> simp [h0s]
    rw [hmap]; simp [TauCeti.Probability.poissonMeasure_zero]

private theorem tierAssocSubDensity_mbs_lam_s_zero_local
    {lam_m β w_s w_m A_L α_L A_NL α_NL r : ℝ} (hwm : w_m ≠ 0) (k : LinkState) :
    tierAssocSubDensity 0 lam_m β w_s w_m A_L α_L A_NL α_NL .mbs k r =
      tierAssocSubDensity 0 lam_m β 1 1 A_L α_L A_NL α_NL .mbs k r := by
  have hrad (k' : LinkState) :
      associationExclusionRadius w_m (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 w_m
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r =
        associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 1
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r := by
    simp only [associationExclusionRadius_def]
    congr 2; field_simp [hwm]
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  rw [tierAssocSubDensity_def, tierAssocSubDensity_def, hT, Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_mbs, thinnedStateVoidProb_zero_left,
    Finset.prod_const_one, one_mul, hrad]

/-- Exact Campbell–Slivnyak–Mecke derivation of `sbsAccessSubCoverage` for a marked SBS/MBS
Poisson point process pair in link state `k`. -/
theorem markedPpp_sbsAccessSubCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_s M_m : Ω → Measure MarkedBsPoint}
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P'_s ω'_ca_s P_m_tr B_s B_m N₀ γ : ℝ} {C : ℕ}
    (hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s (tierMarkedIntensity lam_s β θ))
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hIndep : IndepFun M_s M_m P)
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 < P'_s - ω'_ca_s * (C : ℝ)) (hPm : 0 < P_m_tr)
    (hBs : 0 < B_s) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ) (k : LinkState) :
    let P_s_tr := P'_s - ω'_ca_s * (C : ℝ)
    let G_s := beamGainValue M m .mainMain
    let R (t' : NetworkTier) (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius (P_s_tr * B_s) (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∫⁻ ω, (M_s ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_s ω - Measure.dirac p) (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_m ω (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < sbsAccessSinrPointProcess M_s M_m P'_s ω'_ca_s C P_m_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P).toReal =
      sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s N₀ γ k := by
  intro P_s_tr G_s R
  have hPs' : 0 < P_s_tr := hPs
  have hGs : 0 < G_s := by simp only [G_s, beamGainValue_mainMain]; exact mul_pos hM hM
  have hMaster := markedPpp_twoTier_sinrCoverage_sub_eq hMs hMm hIndep hlams hlamm hβ hθ0 hθ2π
    hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hαL_exp hαNL_exp (mul_pos hPs' hBs) (mul_pos hPm hBm)
    hGs hN0 hγ k
  have hEq_lhs : (∫⁻ ω, (M_s ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_s ω - Measure.dirac p) (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_m ω (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < sbsAccessSinrPointProcess M_s M_m P'_s ω'_ca_s C P_m_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (
        Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs k r) := by
    have hLhs_congr : (∫⁻ ω, (M_s ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState,
            (M_s ω - Measure.dirac p) (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState,
            M_m ω (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < sbsAccessSinrPointProcess M_s M_m P'_s ω'_ca_s C P_m_tr B_s B_m
            M m A_L α_L A_NL α_NL N₀ p ω} ∂P) =
        ∫⁻ ω, (M_s ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState, (M_s ω - Measure.dirac p)
            (Metric.ball 0 (associationExclusionRadius (P_s_tr * B_s)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (P_s_tr * B_s) (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState, M_m ω
            (Metric.ball 0 (associationExclusionRadius (P_s_tr * B_s)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < ((P_s_tr * B_s) * G_s * p.2.2.2 * pathLossGain A_L α_L A_NL α_NL k ‖p.1‖) /
                (tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac p) (P_s_tr * B_s) 1
                    M m A_L α_L A_NL α_NL ω +
                 tierShotNoiseInterference M_m (P_m_tr * B_m) 1 M m A_L α_L A_NL α_NL ω +
                 N₀)} ∂P := by
      refine lintegral_congr fun ω ↦ congrArg (M_s ω) (Set.ext fun p ↦ ?_)
      simp only [Set.mem_ofPred_eq, R, tierWeight_sbs, tierWeight_mbs]
      refine and_congr_right fun hk ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ?_
      have hIs : tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac p)
            (P'_s - ω'_ca_s * (C : ℝ)) B_s M m A_L α_L A_NL α_NL ω =
          tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac p) (P_s_tr * B_s) 1
            M m A_L α_L A_NL α_NL ω := by
        simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp only [interferingSignalPower_def, P_s_tr]; ring
      have hIm : tierShotNoiseInterference M_m P_m_tr B_m M m A_L α_L A_NL α_NL ω =
          tierShotNoiseInterference M_m (P_m_tr * B_m) 1 M m A_L α_L A_NL α_NL ω := by
        simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp only [interferingSignalPower_def]; ring
      simp only [sbsAccessSinrPointProcess_def, sbsAccessSinr_apply, hk, G_s, hIs, hIm]
      rw [show P'_s - ω'_ca_s * (C : ℝ) = P_s_tr from rfl]
    rw [hLhs_congr, hMaster]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg ENNReal.ofReal ?_
    have hs₀ : sinrLaplaceArg γ (P_s_tr * B_s) 1 G_s
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r =
        sinrLaplaceArg γ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r := by
      simp only [sinrLaplaceArg_def]; ring
    have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
    rw [hs₀, sbsAccessLaplace_def, twoTierAccessLaplace_def, tierAssocSubDensity_def]
    dsimp only
    rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
      tierPathParams_los, tierPathParams_nlos]
    ring
  have hint := integrableOn_sbsAccessSubCoverageIntegrand hlams hlamm hβ hθ0 hθ2π hM.le hm
    hAL hαL hANL hαNL hPs' hPm.le hBs hBm.le hGs hN0.le hγ k
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r ↦
      Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .sbs k r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ mul_nonneg (mul_nonneg
      (Real.exp_pos _).le (by
        rw [sbsAccessLaplace_def]
        exact (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le))
      (tierAssocSubDensity_nonneg .sbs k (by simpa) hβ hr.le)
  rw [hEq_lhs, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  rcases eq_or_lt_of_le hlams with rfl | hlams_pos
  · simp [sbsAccessSubCoverage_def, tierAssocSubDensity_def]
  · simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hPs', not_le.mpr hBs,
      not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPm.le, not_lt.mpr hBm.le, or_self, ↓reduceIte]

/-- Exact Campbell–Slivnyak–Mecke derivation of `sbsAccessCoverage` over all link states `k`. -/
theorem markedPpp_sbsAccessCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_s M_m : Ω → Measure MarkedBsPoint}
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P'_s ω'_ca_s P_m_tr B_s B_m N₀ γ : ℝ} {C : ℕ}
    (hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s (tierMarkedIntensity lam_s β θ))
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hIndep : IndepFun M_s M_m P)
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 < P'_s - ω'_ca_s * (C : ℝ)) (hPm : 0 < P_m_tr)
    (hBs : 0 < B_s) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ) :
    let P_s_tr := P'_s - ω'_ca_s * (C : ℝ)
    let G_s := beamGainValue M m .mainMain
    let R (t' : NetworkTier) (k k' : LinkState) (r : ℝ) :=
      associationExclusionRadius (P_s_tr * B_s) (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∑ k : LinkState,
      (∫⁻ ω, (M_s ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_s ω - Measure.dirac p) (Metric.ball 0 (R .sbs k k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_m ω (Metric.ball 0 (R .mbs k k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < sbsAccessSinrPointProcess M_s M_m P'_s ω'_ca_s C P_m_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P).toReal) =
      sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s N₀ γ := by
  intro P_s_tr G_s R
  rw [sbsAccessCoverage_def]
  exact Finset.sum_congr rfl fun k _ ↦ markedPpp_sbsAccessSubCoverage_eq hMs hMm hIndep hlams hlamm
    hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPs hPm hBs hBm hN0 hγ k

/-- Exact Campbell–Slivnyak–Mecke derivation of `mbsAccessSubCoverage` for a marked SBS/MBS
Poisson point process pair in link state `k`. -/
theorem markedPpp_mbsAccessSubCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_s M_m : Ω → Measure MarkedBsPoint}
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P'_m ω'_ca_m B_s B_m N₀ γ : ℝ} {F : ℕ}
    (hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s (tierMarkedIntensity lam_s β θ))
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hIndep : IndepFun M_s M_m P)
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 < P_s_tr) (hPm : 0 < P'_m - ω'_ca_m * (F : ℝ))
    (hBs : 0 < B_s) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ) (k : LinkState) :
    let P_m_tr := P'_m - ω'_ca_m * (F : ℝ)
    let G_m := beamGainValue M m .mainMain
    let R (t' : NetworkTier) (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_s ω (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < mbsAccessSinrPointProcess M_s M_m P'_m ω'_ca_m F P_s_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P).toReal =
      mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_m N₀ γ k := by
  intro P_m_tr G_m R
  have hPm' : 0 < P_m_tr := hPm
  have hGm : 0 < G_m := by simp only [G_m, beamGainValue_mainMain]; exact mul_pos hM hM
  have hMaster := markedPpp_twoTier_sinrCoverage_sub_eq hMm hMs hIndep.symm hlamm hlams hβ hθ0 hθ2π
    hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hαL_exp hαNL_exp (mul_pos hPm' hBm) (mul_pos hPs hBs)
    hGm hN0 hγ k
  have hEq_lhs : (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_s ω (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < mbsAccessSinrPointProcess M_s M_m P'_m ω'_ca_m F P_s_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs k r) := by
    have hLhs_congr : (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState,
            (M_m ω - Measure.dirac p) (Metric.ball 0 (R .mbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState,
            M_s ω (Metric.ball 0 (R .sbs k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < mbsAccessSinrPointProcess M_s M_m P'_m ω'_ca_m F P_s_tr B_s B_m
            M m A_L α_L A_NL α_NL N₀ p ω} ∂P) =
        ∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState, (M_m ω - Measure.dirac p)
            (Metric.ball 0 (associationExclusionRadius (P_m_tr * B_m)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState, M_s ω
            (Metric.ball 0 (associationExclusionRadius (P_m_tr * B_m)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (P_s_tr * B_s) (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < ((P_m_tr * B_m) * G_m * p.2.2.2 * pathLossGain A_L α_L A_NL α_NL k ‖p.1‖) /
                (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p) (P_m_tr * B_m) 1
                    M m A_L α_L A_NL α_NL ω +
                 tierShotNoiseInterference M_s (P_s_tr * B_s) 1 M m A_L α_L A_NL α_NL ω +
                 N₀)} ∂P := by
      refine lintegral_congr fun ω ↦ congrArg (M_m ω) (Set.ext fun p ↦ ?_)
      simp only [Set.mem_ofPred_eq, R, tierWeight_sbs, tierWeight_mbs]
      refine and_congr_right fun hk ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ ?_
      have hIm : tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p)
            (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω =
          tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p) (P_m_tr * B_m) 1
            M m A_L α_L A_NL α_NL ω := by
        simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp only [interferingSignalPower_def, P_m_tr]; ring
      have hIs : tierShotNoiseInterference M_s P_s_tr B_s M m A_L α_L A_NL α_NL ω =
          tierShotNoiseInterference M_s (P_s_tr * B_s) 1 M m A_L α_L A_NL α_NL ω := by
        simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp only [interferingSignalPower_def]; ring
      simp only [mbsAccessSinrPointProcess_def, mbsAccessSinr_apply, hk, G_m, hIs, hIm]
      rw [show P'_m - ω'_ca_m * (F : ℝ) = P_m_tr from rfl,
        add_comm (tierShotNoiseInterference M_s (P_s_tr * B_s) 1 M m A_L α_L A_NL α_NL ω)]
    rw [hLhs_congr, hMaster]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg ENNReal.ofReal ?_
    have hs₀ : sinrLaplaceArg γ (P_m_tr * B_m) 1 G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r =
        sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r := by
      simp only [sinrLaplaceArg_def]; ring
    have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
    rw [hs₀, mbsAccessLaplace_def, twoTierAccessLaplace_def, tierAssocSubDensity_def]
    dsimp only
    rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
      tierPathParams_los, tierPathParams_nlos]
    ring
  have hint := integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm hβ hθ0 hθ2π hM.le hm
    hAL hαL hANL hαNL hPs.le hPm' hBs.le hBm hGm hN0.le hγ k
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r ↦
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .mbs k r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ mul_nonneg (mul_nonneg
      (Real.exp_pos _).le (by
        rw [mbsAccessLaplace_def]
        exact (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le))
      (tierAssocSubDensity_nonneg .mbs k (by simpa) hβ hr.le)
  rw [hEq_lhs, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  rcases eq_or_lt_of_le hlamm with rfl | hlamm_pos
  · simp [mbsAccessSubCoverage_def, tierAssocSubDensity_def]
  · simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm_pos, not_le.mpr hPm', not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs.le, not_lt.mpr hBs.le, or_self, ↓reduceIte]

/-- Exact Campbell–Slivnyak–Mecke derivation of `mbsAccessCoverage` over all link states `k`. -/
theorem markedPpp_mbsAccessCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_s M_m : Ω → Measure MarkedBsPoint}
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P'_m ω'_ca_m B_s B_m N₀ γ : ℝ} {F : ℕ}
    (hMs : TauCeti.Probability.IsPoissonRandomMeasure P M_s (tierMarkedIntensity lam_s β θ))
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hIndep : IndepFun M_s M_m P)
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 < P_s_tr) (hPm : 0 < P'_m - ω'_ca_m * (F : ℝ))
    (hBs : 0 < B_s) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ) :
    let P_m_tr := P'_m - ω'_ca_m * (F : ℝ)
    let G_m := beamGainValue M m .mainMain
    let R (t' : NetworkTier) (k k' : LinkState) (r : ℝ) :=
      associationExclusionRadius (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∑ k : LinkState,
      (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R .mbs k k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        (∀ k' : LinkState,
          M_s ω (Metric.ball 0 (R .sbs k k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < mbsAccessSinrPointProcess M_s M_m P'_m ω'_ca_m F P_s_tr B_s B_m
          M m A_L α_L A_NL α_NL N₀ p ω} ∂P).toReal) =
      mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_m N₀ γ := by
  intro P_m_tr G_m R
  rw [mbsAccessCoverage_def]
  exact Finset.sum_congr rfl fun k _ ↦ markedPpp_mbsAccessSubCoverage_eq hMs hMm hIndep hlams hlamm
    hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPs hPm hBs hBm hN0 hγ k

/-- Exact Campbell–Slivnyak–Mecke derivation of `backhaulSubCoverage` for a marked MBS Poisson
point process in link state `k`. -/
theorem markedPpp_backhaulSubCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_m : Ω → Measure MarkedBsPoint}
    {lam_m β θ M m A_L α_L A_NL α_NL P'_m ω'_ca_m B_m N₀ γ : ℝ} {F : ℕ}
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 < P'_m - ω'_ca_m * (F : ℝ)) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ)
    (k : LinkState) :
    let P_m_tr := P'_m - ω'_ca_m * (F : ℝ)
    let G_m := beamGainValue M m .mainMain
    let R (k' : LinkState) (r : ℝ) :=
      associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 1
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < backhaulSinrPointProcess M_m P'_m ω'_ca_m F B_m M m A_L α_L A_NL α_NL N₀ p ω}
        ∂P).toReal =
      backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k := by
  intro P_m_tr G_m R
  have : IsProbabilityMeasure P := hMm.isProbabilityMeasure
  have hPm' : 0 < P_m_tr := hPm
  have hGm : 0 < G_m := by simp only [G_m, beamGainValue_mainMain]; exact mul_pos hM hM
  have hMaster := markedPpp_twoTier_sinrCoverage_sub_eq hMm
    (isPoissonRandomMeasure_zero_marked P β θ) (indepFun_const_right M_m _)
    hlamm le_rfl hβ hθ0 hθ2π hθ0 hθ2π hM.le hm hAL hαL hANL hαNL hαL_exp hαNL_exp
    (mul_pos hPm' hBm) one_pos hGm hN0 hγ k
  have hrad (k' : LinkState) (r : ℝ) :
      associationExclusionRadius (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 (P_m_tr * B_m)
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r =
        associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 1
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r := by
    simp only [associationExclusionRadius_def]
    congr 2; field_simp [(mul_pos hPm' hBm).ne']
  have hEq_lhs : (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < backhaulSinrPointProcess M_m P'_m ω'_ca_m F B_m M m A_L α_L A_NL α_NL N₀ p ω}
        ∂P) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r) := by
    have hLhs_congr : (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState,
            (M_m ω - Measure.dirac p) (Metric.ball 0 (R k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < backhaulSinrPointProcess M_m P'_m ω'_ca_m F B_m M m A_L α_L A_NL α_NL N₀ p ω}
          ∂P) =
        ∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
          (∀ k' : LinkState, (M_m ω - Measure.dirac p)
            (Metric.ball 0 (associationExclusionRadius (P_m_tr * B_m)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          (∀ k' : LinkState, (0 : Measure MarkedBsPoint)
            (Metric.ball 0 (associationExclusionRadius (P_m_tr * B_m)
              (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
              1 (tierPathParams A_L α_L A_NL α_NL k').1
              (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
          γ < ((P_m_tr * B_m) * G_m * p.2.2.2 * pathLossGain A_L α_L A_NL α_NL k ‖p.1‖) /
                (tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p) (P_m_tr * B_m) 1
                    M m A_L α_L A_NL α_NL ω +
                 tierShotNoiseInterference (fun _ ↦ 0) 1 1 M m A_L α_L A_NL α_NL ω +
                 N₀)} ∂P := by
      refine lintegral_congr fun ω ↦ congrArg (M_m ω) (Set.ext fun p ↦ ?_)
      have h0 : ∀ k' : LinkState, (0 : Measure MarkedBsPoint)
          (Metric.ball 0 (associationExclusionRadius (P_m_tr * B_m)
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
            1 (tierPathParams A_L α_L A_NL α_NL k').1
            (tierPathParams A_L α_L A_NL α_NL k').2 ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0 :=
        fun _ ↦ rfl
      simp only [Set.mem_ofPred_eq, R, hrad]
      refine and_congr_right fun hk ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [iff_true_intro h0, true_and]
      have hIm : tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p)
            (P'_m - ω'_ca_m * (F : ℝ)) B_m M m A_L α_L A_NL α_NL ω =
          tierShotNoiseInterference (fun ω' ↦ M_m ω' - Measure.dirac p) (P_m_tr * B_m) 1
            M m A_L α_L A_NL α_NL ω := by
        simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
        simp only [interferingSignalPower_def, P_m_tr]; ring
      have hI0 : tierShotNoiseInterference (fun _ : Ω ↦ (0 : Measure MarkedBsPoint)) 1 1
            M m A_L α_L A_NL α_NL ω = 0 := by
        simp [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def]
      simp only [backhaulSinrPointProcess_def, backhaulSinr_apply, hk, G_m, hIm, hI0, add_zero]
      rw [show P'_m - ω'_ca_m * (F : ℝ) = P_m_tr from rfl]
    rw [hLhs_congr, hMaster]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg ENNReal.ofReal ?_
    have hs₀ : sinrLaplaceArg γ (P_m_tr * B_m) 1 G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r =
        sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r := by
      simp only [sinrLaplaceArg_def]; ring
    rw [hs₀, backhaulLaplace_def, backhaulAssocSubDensity_def]
    simp_rw [hrad]
    simp only [tierPathParams_los, tierPathParams_nlos,
      tierExteriorShotNoiseLaplace_zero_lam, thinnedStateVoidProb_zero_left,
      Finset.prod_const_one, mul_one]
  have hint := integrableOn_backhaulSubCoverageIntegrand hlamm hβ hθ0 hθ2π hM.le hm
    hAL hαL hANL hαNL hPm' hBm hGm hN0.le hγ k
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun r ↦
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
      backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r :=
    (ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ mul_nonneg (mul_nonneg
      (Real.exp_pos _).le (backhaulLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le)
      (by
        rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
        exact tierAssocSubDensity_nonneg .mbs k (by simpa) hβ hr.le)
  rw [hEq_lhs, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  rcases eq_or_lt_of_le hlamm with rfl | hlamm_pos
  · simp [backhaulSubCoverage_def, backhaulAssocSubDensity_def]
  · simp only [backhaulSubCoverage_def, not_le.mpr hlamm_pos, not_le.mpr hPm', not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL, or_self,
      ↓reduceIte]

/-- Exact Campbell–Slivnyak–Mecke derivation of `backhaulCoverage` over all link states `k`. -/
theorem markedPpp_backhaulCoverage_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M_m : Ω → Measure MarkedBsPoint}
    {lam_m β θ M m A_L α_L A_NL α_NL P'_m ω'_ca_m B_m N₀ γ : ℝ} {F : ℕ}
    (hMm : TauCeti.Probability.IsPoissonRandomMeasure P M_m (tierMarkedIntensity lam_m β θ))
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 < M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 < P'_m - ω'_ca_m * (F : ℝ)) (hBm : 0 < B_m) (hN0 : 0 < N₀) (hγ : 0 ≤ γ) :
    let P_m_tr := P'_m - ω'_ca_m * (F : ℝ)
    let G_m := beamGainValue M m .mainMain
    let R (k k' : LinkState) (r : ℝ) :=
      associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
        (tierPathParams A_L α_L A_NL α_NL k).2 1
        (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r
    (∑ k : LinkState,
      (∫⁻ ω, (M_m ω) {p : MarkedBsPoint | p.2.1 = k ∧ 0 < ‖p.1‖ ∧
        (∀ k' : LinkState,
          (M_m ω - Measure.dirac p) (Metric.ball 0 (R k k' ‖p.1‖) ×ˢ ({k'} ×ˢ univ)) = 0) ∧
        γ < backhaulSinrPointProcess M_m P'_m ω'_ca_m F B_m M m A_L α_L A_NL α_NL N₀ p ω}
        ∂P).toReal) =
      backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ := by
  intro P_m_tr G_m R
  rw [backhaulCoverage_def]
  exact Finset.sum_congr rfl fun k _ ↦ markedPpp_backhaulSubCoverage_eq hMm hlamm hβ hθ0 hθ2π
    hM hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPm hBm hN0 hγ k

end Papers.arxiv_2201_01037
