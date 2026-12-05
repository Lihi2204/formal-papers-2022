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

public import Papers.arxiv_2201_01037.SinrCoverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SINR Power Monotonicity and Threshold Antitonicity

Formalizes Remark 3 (`Alter_APT1211revise.tex:688-690`) and threshold antitonicity of the two-tier
and backhaul SINR coverage probabilities used in Section V-C of Chenwu Zhang, Hancheng Lu, and
Zhuojia Gu, *Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and
Backhaul* (`arXiv:2201.01037v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».sbsAccessLaplace_sbsFactor_indep_power`: exact invariance of the
  SBS-tier factor in `sbsAccessLaplace` with respect to positive SBS transmit power `P_s_tr` (and
  association bias `B_s`).
* `Papers.«arxiv-2201.01037».sbsAccessSinr_strictMonoOn_power`,
  `Papers.«arxiv-2201.01037».sbsAccessSinrPointProcess_strictMonoOn_power`: strict monotonicity of
  SBS-access SINR in `P_s_tr > 0`.
* `Papers.«arxiv-2201.01037».sbsAccessSubCoverage_monoOn_power`,
  `Papers.«arxiv-2201.01037».sbsAccessSubCoverage_los_strictMonoOn_power`,
  `Papers.«arxiv-2201.01037».sbsAccessCoverage_monoOn_power`,
  `Papers.«arxiv-2201.01037».sbsAccessCoverage_strictMonoOn_power`: monotonicity and strict
  monotonicity of SBS-access coverage probability `P_s^{cov}(P_s_tr)` on `[0, ∞)`.
* `Papers.«arxiv-2201.01037».sbsAccessCoverage_antiOn_threshold`,
  `Papers.«arxiv-2201.01037».mbsAccessCoverage_antiOn_threshold`,
  `Papers.«arxiv-2201.01037».backhaulCoverage_antiOn_threshold`: antitonicity of SINR coverage in
  the demodulation threshold `γ ≥ 0`.

## Source correspondence

* Section III-C, Remark 3 (`Alter_APT1211revise.tex:688-690`). Note that while Remark 3 writes
  informally that MBS-layer interference is decreasing in `P_s^{tr}`, increasing `P_s^{tr}` shrinks
  the SBS-to-MBS association exclusion radius `R_m(P_s^{tr})` and adds closer interferers;
  `sbsCoverageIntegrand_mbsBlock_monoOn_power` proves that the combined MBS-tier association void
  probability times MBS Laplace factor is monotonically increasing in `P_s^{tr}`, yielding
  `sbsAccessCoverage_strictMonoOn_power`.
* Section V-C (`Alter_APT1211revise.tex:1196-1200`): demodulation-threshold coverage antitonicity.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Remark 3: SBS-Tier Independence and Power Monotonicity -/

private theorem associationExclusionRadius_same_weight
    {w A_serv α_serv A_int α_int : ℝ} (hw : 0 < w) (r : ℝ) :
    associationExclusionRadius w A_serv α_serv w A_int α_int r =
      associationExclusionRadius 1 A_serv α_serv 1 A_int α_int r := by
  simp only [associationExclusionRadius_def]
  congr 2; field_simp [hw.ne']

private theorem exteriorLaplaceIntegrand_mul_weight
    (s w_int G A_j α_j β : ℝ) (j : LinkState) (u : ℝ) :
    exteriorLaplaceIntegrand s w_int G A_j α_j β j u =
      exteriorLaplaceIntegrand (s * w_int) 1 G A_j α_j β j u := by
  simp only [exteriorLaplaceIntegrand_def, mul_one]

/-- The SBS-tier Laplace factor in `sbsAccessLaplace` is independent of positive SBS transmit power
`P_s_tr` (and association bias `B_s`). -/
theorem sbsAccessLaplace_sbsFactor_eq
    {lam_s β θ M m A_L α_L A_NL α_NL P_s_tr B_s G_s γ r : ℝ}
    (hPs : 0 < P_s_tr) (hBs : 0 < B_s) (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    let R_sL := associationExclusionRadius (P_s_tr * B_s) (pp k).1 (pp k).2
      (P_s_tr * B_s) A_L α_L r
    let R_sNL := associationExclusionRadius (P_s_tr * B_s) (pp k).1 (pp k).2
      (P_s_tr * B_s) A_NL α_NL r
    let s₀ := sinrLaplaceArg γ P_s_tr B_s G_s (pp k).1 (pp k).2 r
    tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P_s_tr * B_s) R_sL R_sNL s₀ =
      tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL 1
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r)
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r)
        (sinrLaplaceArg γ 1 1 G_s (pp k).1 (pp k).2 r) := by
  intro pp R_sL R_sNL s₀
  have hw : 0 < P_s_tr * B_s := mul_pos hPs hBs
  have hRL : R_sL = associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r :=
    associationExclusionRadius_same_weight hw r
  have hRNL : R_sNL = associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r :=
    associationExclusionRadius_same_weight hw r
  have hs_mul : s₀ * (P_s_tr * B_s) = sinrLaplaceArg γ 1 1 G_s (pp k).1 (pp k).2 r * 1 := by
    simp only [s₀, sinrLaplaceArg_def]; field_simp [hw.ne']
  rw [hRL, hRNL, tierExteriorShotNoiseLaplace_def, tierExteriorShotNoiseLaplace_def]
  refine Finset.prod_congr rfl fun g _ ↦
    congrArg Real.exp (congrArg ((-2 * π * lam_s * beamGainProb θ g) * ·) ?_)
  congr 1 <;> refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_ <;>
    rw [exteriorLaplaceIntegrand_mul_weight, hs_mul, ← exteriorLaplaceIntegrand_mul_weight]

/-- Exact invariance of the SBS-tier interference Laplace factor between any two positive SBS
transmit powers `P₁, P₂ > 0`. -/
theorem sbsAccessLaplace_sbsFactor_indep_power
    {lam_s β θ M m A_L α_L A_NL α_NL P₁ P₂ B_s G_s γ r : ℝ}
    (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (hBs : 0 < B_s) (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P₁ * B_s)
        (associationExclusionRadius (P₁ * B_s) (pp k).1 (pp k).2 (P₁ * B_s) A_L α_L r)
        (associationExclusionRadius (P₁ * B_s) (pp k).1 (pp k).2 (P₁ * B_s) A_NL α_NL r)
        (sinrLaplaceArg γ P₁ B_s G_s (pp k).1 (pp k).2 r) =
      tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P₂ * B_s)
        (associationExclusionRadius (P₂ * B_s) (pp k).1 (pp k).2 (P₂ * B_s) A_L α_L r)
        (associationExclusionRadius (P₂ * B_s) (pp k).1 (pp k).2 (P₂ * B_s) A_NL α_NL r)
        (sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r) :=
  (sbsAccessLaplace_sbsFactor_eq hP₁ hBs k).trans (sbsAccessLaplace_sbsFactor_eq hP₂ hBs k).symm

/-- Normalized downlink SBS-access SINR `(P * S₀) / (P * I_s₀ + I_m + N₀)` is strictly increasing
in transmit power `P > 0` whenever `S₀ > 0`, `I_s₀ ≥ 0`, `I_m + N₀ > 0`. -/
theorem sbsAccessSinr_strictMonoOn_power
    {B_s G_s h_s L_s I_s₀ I_m N₀ : ℝ}
    (hBs : 0 < B_s) (hGs : 0 < G_s) (hh : 0 < h_s) (hL : 0 < L_s)
    (hIs : 0 ≤ I_s₀) (hImN0 : 0 < I_m + N₀) :
    StrictMonoOn (fun P ↦ (P * B_s * G_s * h_s * L_s) / (P * I_s₀ + I_m + N₀)) (Ioi 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  dsimp only
  have hp1 : 0 < P₁ := hP₁
  have hp2 : 0 < P₂ := hP₂
  have hd1 : 0 < P₁ * I_s₀ + I_m + N₀ := by nlinarith
  have hd2 : 0 < P₂ * I_s₀ + I_m + N₀ := by nlinarith
  rw [div_lt_div_iff₀ hd1 hd2]
  have hS : 0 < B_s * G_s * h_s * L_s := by positivity
  have hdiff :
      P₂ * B_s * G_s * h_s * L_s * (P₁ * I_s₀ + I_m + N₀) -
        P₁ * B_s * G_s * h_s * L_s * (P₂ * I_s₀ + I_m + N₀) =
      (B_s * G_s * h_s * L_s) * (I_m + N₀) * (P₂ - P₁) := by ring
  nlinarith [mul_pos (mul_pos hS hImN0) (sub_pos.mpr hlt)]

/-- Sample-path downlink SBS-access SINR `sbsAccessSinrPointProcess` is strictly increasing with
respect to effective SBS transmit power `P_s_tr := P'_s - ω'_ca_s * C > 0` for any realization
with positive serving fading `0 < b_s0.2.2.2`, nonnegative shot-noise interference, and `N₀ > 0`. -/
theorem sbsAccessSinrPointProcess_strictMonoOn_power {Ω : Type*}
    {M_s M_m : Ω → Measure MarkedBsPoint}
    {P_m_tr B_s B_m M m A_L α_L A_NL α_NL N₀ : ℝ}
    (hBs : 0 < B_s) (hM : 0 < M) (hAL : 0 < A_L) (hANL : 0 < A_NL) (hN₀ : 0 < N₀)
    {b_s0 : MarkedBsPoint} (hr : 0 < ‖b_s0.1‖) (hh : 0 < b_s0.2.2.2) (ω : Ω)
    (hIs_nn : 0 ≤ tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac b_s0)
      1 B_s M m A_L α_L A_NL α_NL ω)
    (hIm_nn : 0 ≤ tierShotNoiseInterference M_m P_m_tr B_m M m A_L α_L A_NL α_NL ω) :
    StrictMonoOn (fun P_s_tr ↦
        sbsAccessSinrPointProcess M_s M_m P_s_tr 0 0 P_m_tr B_s B_m M m A_L α_L A_NL α_NL
          N₀ b_s0 ω)
      (Ioi 0) := by
  have hL : 0 < pathLossGain A_L α_L A_NL α_NL b_s0.2.1 ‖b_s0.1‖ :=
    pathLossGain_pos hAL hANL hr _
  have hG : 0 < beamGainValue M m .mainMain := by
    simp only [beamGainValue_mainMain]; exact mul_pos hM hM
  have hBase := sbsAccessSinr_strictMonoOn_power hBs hG hh hL hIs_nn
    (add_pos_of_nonneg_of_pos hIm_nn hN₀)
  refine hBase.congr fun P _ ↦ ?_
  simp only [sbsAccessSinrPointProcess_def, sbsAccessSinr_apply, Nat.cast_zero, mul_zero, sub_zero]
  have hscale :
      tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac b_s0) P B_s M m A_L α_L A_NL
          α_NL ω =
        P * tierShotNoiseInterference (fun ω' ↦ M_s ω' - Measure.dirac b_s0) 1 B_s M m A_L α_L
          A_NL α_NL ω := by
    simp only [tierShotNoiseInterference_def, ProbabilityTheory.shotNoise_def,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
    simp only [interferingSignalPower_def]; ring
  rw [hscale]

private theorem continuous_mul_linkStateProb' (β : ℝ) (k : LinkState) :
    Continuous fun u : ℝ ↦ u * linkStateProb β k u := by
  refine continuous_id.mul ?_
  cases k
  · rw [show linkStateProb β .los = fun u : ℝ ↦ Real.exp (-β * u) from
      funext (linkStateProb_los β)]
    fun_prop
  · rw [show linkStateProb β .nlos = fun u : ℝ ↦ 1 - Real.exp (-β * u) from
      funext (linkStateProb_nlos β)]
    fun_prop

private theorem exteriorLaplaceIntegrand_le_rad
    {s w_int G A_j α_j β u : ℝ}
    (hs : 0 ≤ s) (hw : 0 ≤ w_int) (hG : 0 ≤ G) (hA : 0 ≤ A_j) (hβ : 0 ≤ β) (hu : 0 ≤ u)
    (j : LinkState) :
    exteriorLaplaceIntegrand s w_int G A_j α_j β j u ≤ u * linkStateProb β j u := by
  rw [exteriorLaplaceIntegrand_def]
  have hx : 0 ≤ s * w_int * G * A_j * u ^ (-α_j) := by positivity
  have hfrac : (s * w_int * G * A_j * u ^ (-α_j)) /
      (1 + s * w_int * G * A_j * u ^ (-α_j)) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by linarith)
  have hPu : 0 ≤ linkStateProb β j u * u := mul_nonneg (linkStateProb_nonneg hβ hu j) hu
  calc (s * w_int * G * A_j * u ^ (-α_j)) / (1 + s * w_int * G * A_j * u ^ (-α_j)) *
        linkStateProb β j u * u
      = ((s * w_int * G * A_j * u ^ (-α_j)) / (1 + s * w_int * G * A_j * u ^ (-α_j))) *
        (linkStateProb β j u * u) := by ring
    _ ≤ 1 * (linkStateProb β j u * u) := mul_le_mul_of_nonneg_right hfrac hPu
    _ = u * linkStateProb β j u := by ring

private theorem void_add_exteriorLaplace_mono
    {w_int G A_j α_j β R₁ R₂ s₁ s₂ : ℝ}
    (hw : 0 ≤ w_int) (hG : 0 ≤ G) (hA : 0 ≤ A_j) (hβ : 0 ≤ β)
    (hR₂ : 0 < R₂) (hR₂₁ : R₂ ≤ R₁) (hs₂ : 0 ≤ s₂) (hs₂₁ : s₂ ≤ s₁) (j : LinkState)
    (hExp : match j with | .los => 0 < β ∨ 2 < α_j | .nlos => 2 < α_j) :
    thinnedStateVoidIntegral β j R₂ +
        ∫ u in Ioi R₂, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u ≤
      thinnedStateVoidIntegral β j R₁ +
        ∫ u in Ioi R₁, exteriorLaplaceIntegrand s₁ w_int G A_j α_j β j u := by
  have hR₁ : 0 < R₁ := hR₂.trans_le hR₂₁
  have hs₁ : 0 ≤ s₁ := hs₂.trans hs₂₁
  have hc := continuous_mul_linkStateProb' β j
  have hV_split : thinnedStateVoidIntegral β j R₁ =
      thinnedStateVoidIntegral β j R₂ + ∫ u in R₂..R₁, u * linkStateProb β j u := by
    simp only [thinnedStateVoidIntegral_def]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 R₂) (hc.intervalIntegrable R₂ R₁)).symm
  have hV_set : ∫ u in R₂..R₁, u * linkStateProb β j u =
      ∫ u in Ioc R₂ R₁, u * linkStateProb β j u :=
    intervalIntegral.integral_of_le hR₂₁
  have hInt2 : IntegrableOn (exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j) (Ioi R₂) :=
    integrableOn_exteriorLaplaceIntegrand hs₂ hw hG hA hβ hR₂ j hExp
  have hInt1 : IntegrableOn (exteriorLaplaceIntegrand s₁ w_int G A_j α_j β j) (Ioi R₁) :=
    integrableOn_exteriorLaplaceIntegrand hs₁ hw hG hA hβ hR₁ j hExp
  have hUnion : Ioc R₂ R₁ ∪ Ioi R₁ = Ioi R₂ := by
    ext u; simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨h1, _⟩ | h2)
      · exact h1
      · exact hR₂₁.trans_lt h2
    · intro h
      rcases le_or_gt u R₁ with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr h2
  have hDisj : Disjoint (Ioc R₂ R₁) (Ioi R₁) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ absurd h₂ (not_lt.mpr h₁.2)
  have hInt2_Ioc : IntegrableOn (exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j) (Ioc R₂ R₁) :=
    hInt2.mono_set Ioc_subset_Ioi_self
  have hInt2_Ioi1 : IntegrableOn (exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j) (Ioi R₁) :=
    hInt2.mono_set (Ioi_subset_Ioi hR₂₁)
  have hLap_split : (∫ u in Ioi R₂, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u) =
      (∫ u in Ioc R₂ R₁, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u) +
        ∫ u in Ioi R₁, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u := by
    rw [← hUnion, setIntegral_union hDisj measurableSet_Ioi hInt2_Ioc hInt2_Ioi1]
  have hMid : (∫ u in Ioc R₂ R₁, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u) ≤
      ∫ u in Ioc R₂ R₁, u * linkStateProb β j u :=
    setIntegral_mono_on hInt2_Ioc (hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      measurableSet_Ioc fun u hu ↦
        exteriorLaplaceIntegrand_le_rad hs₂ hw hG hA hβ (hR₂.le.trans hu.1.le) j
  have hTail : (∫ u in Ioi R₁, exteriorLaplaceIntegrand s₂ w_int G A_j α_j β j u) ≤
      ∫ u in Ioi R₁, exteriorLaplaceIntegrand s₁ w_int G A_j α_j β j u :=
    setIntegral_mono_on hInt2_Ioi1 hInt1 measurableSet_Ioi fun u hu ↦
      exteriorLaplaceIntegrand_monoOn_s hw hG hA hβ (hR₁.le.trans hu.out.le) j hs₂ hs₁ hs₂₁
  linarith

private theorem associationExclusionRadius_antiOn_weight
    {A_serv α_serv w_int A_int α_int r : ℝ}
    (hAs : 0 < A_serv) (hwi : 0 ≤ w_int) (hAi : 0 ≤ A_int) (hαi : 0 < α_int) (hr : 0 ≤ r) :
    AntitoneOn (fun w_serv ↦ associationExclusionRadius w_serv A_serv α_serv w_int A_int α_int r)
      (Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hle
  dsimp only
  simp only [associationExclusionRadius_def]
  have hw1 : 0 < w₁ := hw₁
  have hw2 : 0 < w₂ := hw₂
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ?_ ?_ ?_) (Real.rpow_nonneg hr _)
  · exact div_nonneg (mul_nonneg hwi hAi) (mul_nonneg hw2.le hAs.le)
  · exact div_le_div_of_nonneg_left (mul_nonneg hwi hAi) (mul_pos hw1 hAs) (by nlinarith)
  · exact one_div_nonneg.mpr hαi.le

private theorem sinrLaplaceArg_antiOn_power
    {γ B_serv G_serv A_k α_k r : ℝ}
    (hγ : 0 ≤ γ) (hB : 0 < B_serv) (hG : 0 < G_serv) (hA : 0 < A_k) (hr : 0 ≤ r) :
    AntitoneOn (fun P_serv ↦ sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r) (Ioi 0) := by
  intro P₁ hP₁ P₂ _ hle
  dsimp only
  simp only [sinrLaplaceArg_def]
  have hp1 : 0 < P₁ := hP₁
  refine div_le_div_of_nonneg_left (mul_nonneg hγ (Real.rpow_nonneg hr _)) (by positivity) ?_
  nlinarith [mul_pos (mul_pos hB hG) hA]

private theorem thinnedVoid_mul_exteriorLaplace_eq_prod
    (lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s : ℝ) :
    (thinnedStateVoidProb lam_int β .los R_L * thinnedStateVoidProb lam_int β .nlos R_NL) *
        tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL s =
      ∏ g : BeamGainPair, Real.exp (-2 * π * lam_int * beamGainProb θ g *
        ((thinnedStateVoidIntegral β .los R_L +
            ∫ u in Ioi R_L,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_L α_L β .los u) +
         (thinnedStateVoidIntegral β .nlos R_NL +
            ∫ u in Ioi R_NL,
              exteriorLaplaceIntegrand s w_int (beamGainValue M m g) A_NL α_NL β .nlos u))) := by
  have hV : thinnedStateVoidProb lam_int β .los R_L * thinnedStateVoidProb lam_int β .nlos R_NL =
      ∏ g : BeamGainPair, Real.exp (-2 * π * lam_int * beamGainProb θ g *
        (thinnedStateVoidIntegral β .los R_L + thinnedStateVoidIntegral β .nlos R_NL)) := by
    rw [thinnedStateVoidProb_def, thinnedStateVoidProb_def, ← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_beamGainProb]
    ring
  rw [hV, tierExteriorShotNoiseLaplace_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun g _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  ring

private theorem prod_beamGainPair_le {f g : BeamGainPair → ℝ}
    (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ g x) :
    (∏ x : BeamGainPair, f x) ≤ ∏ x : BeamGainPair, g x := by
  have hG : (Finset.univ : Finset BeamGainPair) = {.mainMain, .mainSide, .sideSide} := rfl
  rw [hG, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  exact mul_le_mul (hfg .mainMain)
    (mul_le_mul (hfg .mainSide) (hfg .sideSide) (hf .sideSide)
      ((hf .mainSide).trans (hfg .mainSide)))
    (mul_nonneg (hf .mainSide) (hf .sideSide)) ((hf .mainMain).trans (hfg .mainMain))

private theorem sbsCoverageIntegrand_mbsBlock_monoOn_power
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s γ r : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hγ : 0 ≤ γ)
    (hr : 0 < r) (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    let R_m (P_s_tr : ℝ) (j : LinkState) :=
      associationExclusionRadius (P_s_tr * B_s) (pp k).1 (pp k).2
        (P_m_tr * B_m) (pp j).1 (pp j).2 r
    MonotoneOn (fun P_s_tr ↦
        (∏ j : LinkState, thinnedStateVoidProb lam_m β j (R_m P_s_tr j)) *
          tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
            (R_m P_s_tr .los) (R_m P_s_tr .nlos)
            (sinrLaplaceArg γ P_s_tr B_s G_s (pp k).1 (pp k).2 r))
      (Ioi 0) := by
  intro pp R_m P₁ hP₁ P₂ hP₂ hle
  dsimp only
  have hp1 : 0 < P₁ := hP₁
  have hp2 : 0 < P₂ := hP₂
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hL, Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  rcases eq_or_lt_of_le (mul_nonneg hPm hBm) with hwm0 | hwm_pos
  · have hRm0 (P : ℝ) (j : LinkState) : R_m P j = 0 := by
      simp only [R_m, associationExclusionRadius_def, hwm0.symm, zero_mul, zero_div]
      have hαj : (pp j).2 ≠ 0 := by cases j <;> simp [pp, hαL.ne', hαNL.ne']
      rw [Real.zero_rpow (one_div_ne_zero hαj), zero_mul]
    simp only [hRm0, hwm0.symm, thinnedStateVoidProb_zero_right,
      tierExteriorShotNoiseLaplace_zero_weight, mul_one, le_rfl]
  have hAk : 0 < (pp k).1 := by cases k <;> simp [pp, hAL, hANL]
  have hs_le : sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r ≤
      sinrLaplaceArg γ P₁ B_s G_s (pp k).1 (pp k).2 r :=
    sinrLaplaceArg_antiOn_power hγ hBs hGs hAk hr.le hP₁ hP₂ hle
  have hs2_nn : 0 ≤ sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r :=
    sinrLaplaceArg_nonneg hγ hp2 hBs hGs hAk hr.le
  have hRL_pos : 0 < R_m P₂ .los := by
    simpa [R_m, pp] using associationExclusionRadius_pos (mul_pos hp2 hBs) hAk hwm_pos hAL hr
  have hRNL_pos : 0 < R_m P₂ .nlos := by
    simpa [R_m, pp] using associationExclusionRadius_pos (mul_pos hp2 hBs) hAk hwm_pos hANL hr
  have hRL_le : R_m P₂ .los ≤ R_m P₁ .los := by
    simpa [R_m, pp] using associationExclusionRadius_antiOn_weight hAk hwm_pos.le hAL.le hαL hr.le
      (show P₁ * B_s ∈ Ioi 0 from mul_pos hp1 hBs)
      (show P₂ * B_s ∈ Ioi 0 from mul_pos hp2 hBs) (mul_le_mul_of_nonneg_right hle hBs.le)
  have hRNL_le : R_m P₂ .nlos ≤ R_m P₁ .nlos := by
    simpa [R_m, pp] using associationExclusionRadius_antiOn_weight hAk hwm_pos.le hANL.le hαNL hr.le
      (show P₁ * B_s ∈ Ioi 0 from mul_pos hp1 hBs)
      (show P₂ * B_s ∈ Ioi 0 from mul_pos hp2 hBs) (mul_le_mul_of_nonneg_right hle hBs.le)
  rw [thinnedVoid_mul_exteriorLaplace_eq_prod, thinnedVoid_mul_exteriorLaplace_eq_prod]
  refine prod_beamGainPair_le (fun _ ↦ (Real.exp_pos _).le) fun g ↦ Real.exp_le_exp.mpr ?_
  have hG : 0 ≤ beamGainValue M m g := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> positivity
  have hp_g : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
  have hL := void_add_exteriorLaplace_mono hwm_pos.le hG hAL.le hβ hRL_pos hRL_le hs2_nn hs_le
    .los hαL_exp
  have hNL := void_add_exteriorLaplace_mono hwm_pos.le hG hANL.le hβ hRNL_pos hRNL_le hs2_nn hs_le
    .nlos hαNL_exp
  have hc_nn : 0 ≤ 2 * π * lam_m * beamGainProb θ g := by positivity
  nlinarith

private theorem sbsCoverageIntegrand_factor_eq
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P P_m_tr B_s B_m G_s N₀ γ r : ℝ)
    (hP : 0 < P) (hBs : 0 < B_s) (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    Real.exp (-sinrLaplaceArg γ P B_s G_s (pp k).1 (pp k).2 r * N₀) *
      sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P P_m_tr B_s B_m G_s γ k r *
      tierAssocSubDensity lam_s lam_m β (P * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .sbs k r =
      ((2 * π * lam_s * r * linkStateProb β k r *
          (∏ j : LinkState, thinnedStateVoidProb lam_s β j
            (associationExclusionRadius 1 (pp k).1 (pp k).2 1 (pp j).1 (pp j).2 r)) *
          tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P * B_s)
            (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P * B_s) A_L α_L r)
            (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P * B_s) A_NL α_NL r)
            (sinrLaplaceArg γ P B_s G_s (pp k).1 (pp k).2 r)) *
        Real.exp (-sinrLaplaceArg γ P B_s G_s (pp k).1 (pp k).2 r * N₀)) *
        ((∏ j : LinkState, thinnedStateVoidProb lam_m β j
            (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m)
              (pp j).1 (pp j).2 r)) *
          tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
            (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m) A_L α_L r)
            (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m) A_NL α_NL r)
            (sinrLaplaceArg γ P B_s G_s (pp k).1 (pp k).2 r)) := by
  intro pp
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hsbs_void :
      (∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius (P * B_s) (pp k).1 (pp k).2 (P * B_s)
            (pp j).1 (pp j).2 r)) =
        ∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius 1 (pp k).1 (pp k).2 1 (pp j).1 (pp j).2 r) :=
    Finset.prod_congr rfl fun j _ ↦
      congrArg (thinnedStateVoidProb lam_s β j)
        (associationExclusionRadius_same_weight (mul_pos hP hBs) r)
  rw [sbsAccessLaplace_def, twoTierAccessLaplace_def, tierAssocSubDensity_def]
  dsimp only
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs]
  rw [hsbs_void]
  ring

private theorem sbsCoverageIntegrand_monoOn_power
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ r : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 ≤ N₀)
    (hγ : 0 ≤ γ) (hr : 0 < r) (k : LinkState) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    MonotoneOn (fun P_s_tr ↦
        Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s (pp k).1 (pp k).2 r * N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs k r)
      (Ioi 0) := by
  intro pp P₁ hP₁ P₂ hP₂ hle
  dsimp only
  have hp1 : 0 < P₁ := hP₁
  have hp2 : 0 < P₂ := hP₂
  have hAk : 0 < (pp k).1 := by cases k <;> simp [pp, hAL, hANL]
  have hs_le : sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r ≤
      sinrLaplaceArg γ P₁ B_s G_s (pp k).1 (pp k).2 r :=
    sinrLaplaceArg_antiOn_power hγ hBs hGs hAk hr.le hP₁ hP₂ hle
  have hexp_le : Real.exp (-sinrLaplaceArg γ P₁ B_s G_s (pp k).1 (pp k).2 r * N₀) ≤
      Real.exp (-sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r * N₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hMbs := sbsCoverageIntegrand_mbsBlock_monoOn_power hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
    hαL_exp hαNL_exp hPm hBs hBm hGs hγ hr k hP₁ hP₂ hle
  have hsbs_lap := sbsAccessLaplace_sbsFactor_indep_power (lam_s := lam_s) (β := β) (θ := θ)
    (M := M) (m := m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL)
    (G_s := G_s) (γ := γ) (r := r) hp1 hp2 hBs k
  rw [sbsCoverageIntegrand_factor_eq lam_s lam_m β θ M m A_L α_L A_NL α_NL P₁ P_m_tr B_s B_m G_s
      N₀ γ r hp1 hBs k,
    sbsCoverageIntegrand_factor_eq lam_s lam_m β θ M m A_L α_L A_NL α_NL P₂ P_m_tr B_s B_m G_s
      N₀ γ r hp2 hBs k,
    hsbs_lap]
  have hfront_nn : 0 ≤ 2 * π * lam_s * r * linkStateProb β k r *
      (∏ j : LinkState, thinnedStateVoidProb lam_s β j
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 (pp j).1 (pp j).2 r)) *
      tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P₂ * B_s)
        (associationExclusionRadius (P₂ * B_s) (pp k).1 (pp k).2 (P₂ * B_s) A_L α_L r)
        (associationExclusionRadius (P₂ * B_s) (pp k).1 (pp k).2 (P₂ * B_s) A_NL α_NL r)
        (sinrLaplaceArg γ P₂ B_s G_s (pp k).1 (pp k).2 r) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (linkStateProb_nonneg hβ hr.le k))
      (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le))
      (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
  have hmbs_nn : 0 ≤ (∏ j : LinkState, thinnedStateVoidProb lam_m β j
      (associationExclusionRadius (P₁ * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m)
        (pp j).1 (pp j).2 r)) *
      tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
        (associationExclusionRadius (P₁ * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m) A_L α_L r)
        (associationExclusionRadius (P₁ * B_s) (pp k).1 (pp k).2 (P_m_tr * B_m) A_NL α_NL r)
        (sinrLaplaceArg γ P₁ B_s G_s (pp k).1 (pp k).2 r) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le)
      (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hfront_nn) (by simpa [pp] using hMbs)
    hmbs_nn (mul_nonneg hfront_nn (Real.exp_pos _).le)

/-- Monotonicity of `P_s_tr ↦ sbsAccessSubCoverage ... P_s_tr ... k` on `[0, ∞)` (Remark 3). -/
theorem sbsAccessSubCoverage_monoOn_power
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 ≤ N₀)
    (hγ : 0 ≤ γ) (k : LinkState) :
    MonotoneOn (fun P_s_tr ↦
        sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ
          k)
      (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hle
  dsimp only
  rcases eq_or_lt_of_le hlams with rfl | hlams_pos
  · simp [sbsAccessSubCoverage_def]
  rcases eq_or_lt_of_le hP₁ with rfl | hp1
  · rw [show sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr B_s B_m G_s
      N₀ γ k = 0 by simp [sbsAccessSubCoverage_def]]
    exact sbsAccessSubCoverage_nonneg hlams_pos.le hβ k
  · have hp2_pos : 0 < P₂ := hp1.trans_le hle
    simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hp1, not_le.mpr hp2_pos,
      not_le.mpr hBs, not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL,
      not_le.mpr hαNL, not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
    refine setIntegral_mono_on
      (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hp1 hPm hBs hBm hGs hN0 hγ k)
      (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hp2_pos hPm hBs hBm hGs hN0 hγ k)
      measurableSet_Ioi fun r hr ↦ ?_
    exact sbsCoverageIntegrand_monoOn_power hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL
      hαNL hαL_exp hαNL_exp hPm hBs hBm hGs hN0 hγ hr.out k hp1 hp2_pos hle

/-- Monotonicity of `P_s_tr ↦ sbsAccessCoverage ... P_s_tr ...` on `[0, ∞)` (Remark 3). -/
theorem sbsAccessCoverage_monoOn_power
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 ≤ N₀)
    (hγ : 0 ≤ γ) :
    MonotoneOn (fun P_s_tr ↦
        sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ)
      (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hle
  dsimp only
  rw [sbsAccessCoverage_def, sbsAccessCoverage_def]
  exact Finset.sum_le_sum fun k _ ↦ sbsAccessSubCoverage_monoOn_power hlams hlamm hβ hθ0 hθ2π hM
    hm hAL hαL hANL hαNL hαL_exp hαNL_exp hPm hBs hBm hGs hN0 hγ k hP₁ hP₂ hle

private theorem sbsAccessSubCoverage_los_pos
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 < lam_s) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hlamm : 0 ≤ lam_m) (hPs : 0 < P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m)
    (hGs : 0 < G_s) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) :
    0 < sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s N₀ γ .los := by
  have hint := integrableOn_sbsAccessSubCoverageIntegrand hlams.le hlamm hβ hθ0 hθ2π hM hm
    hAL hαL hANL hαNL hPs hPm hBs hBm hGs hN0 hγ .los
  have hpos (r : ℝ) (hr : 0 < r) :
      0 < Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
        (tierPathParams A_L α_L A_NL α_NL .los).1 (tierPathParams A_L α_L A_NL α_NL .los).2 r *
          N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .los r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .los r := by
    have hLap : 0 < sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s γ .los r := by
      rw [sbsAccessLaplace_def]
      exact twoTierAccessLaplace_pos lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s γ .sbs .los r
    have hdens : 0 < tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
        A_L α_L A_NL α_NL .sbs .los r := by
      rw [tierAssocSubDensity_def]
      exact mul_pos (by simp only [tierDensity_sbs, linkStateProb_los]; positivity)
        (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
    exact mul_pos (mul_pos (Real.exp_pos _) hLap) hdens
  simp only [sbsAccessSubCoverage_def, not_le.mpr hlams, not_le.mpr hPs, not_le.mpr hBs,
    not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
    not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
  rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ (hpos r hr).le) hint,
    inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (hpos r hr), Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Strict monotonicity of the LOS SBS-access coverage `P_{s,L}^{cov}(P_s_tr)` wrt `P_s_tr` on
`[0, ∞)` when `0 < lam_s`, `0 < G_s`, `0 < N₀`, `0 < γ` (Remark 3). -/
theorem sbsAccessSubCoverage_los_strictMonoOn_power
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 < N₀)
    (hγ : 0 < γ) :
    StrictMonoOn (fun P_s_tr ↦
        sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ
          .los)
      (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  dsimp only
  have hp2_pos : 0 < P₂ := lt_of_le_of_lt hP₁ hlt
  rcases eq_or_lt_of_le hP₁ with rfl | hp1_pos
  · rw [show sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr B_s B_m G_s
      N₀ γ .los = 0 by simp [sbsAccessSubCoverage_def]]
    exact sbsAccessSubCoverage_los_pos hlams hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL hlamm hp2_pos
      hPm hBs hBm hGs hN0.le hγ.le
  · simp only [sbsAccessSubCoverage_def, not_le.mpr hlams, not_le.mpr hp1_pos,
      not_le.mpr hp2_pos, not_le.mpr hBs, not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL,
      not_le.mpr hANL, not_le.mpr hαNL, not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
    have hint1 := integrableOn_sbsAccessSubCoverageIntegrand hlams.le hlamm hβ hθ0 hθ2π hM hm
      hAL hαL hANL hαNL hp1_pos hPm hBs hBm hGs hN0.le hγ.le .los
    have hint2 := integrableOn_sbsAccessSubCoverageIntegrand hlams.le hlamm hβ hθ0 hθ2π hM hm
      hAL hαL hANL hαNL hp2_pos hPm hBs hBm hGs hN0.le hγ.le .los
    have hpt_lt (r : ℝ) (hr : 0 < r) :
        Real.exp (-sinrLaplaceArg γ P₁ B_s G_s A_L α_L r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P₁ P_m_tr B_s B_m G_s γ .los r *
          tierAssocSubDensity lam_s lam_m β (P₁ * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs .los r <
        Real.exp (-sinrLaplaceArg γ P₂ B_s G_s A_L α_L r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P₂ P_m_tr B_s B_m G_s γ .los r *
          tierAssocSubDensity lam_s lam_m β (P₂ * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs .los r := by
      have hs_lt : sinrLaplaceArg γ P₂ B_s G_s A_L α_L r <
          sinrLaplaceArg γ P₁ B_s G_s A_L α_L r :=
        sinrLaplaceArg_strictAntiOn_power hγ hBs hGs hAL hr hp1_pos hp2_pos hlt
      have hexp_lt : Real.exp (-sinrLaplaceArg γ P₁ B_s G_s A_L α_L r * N₀) <
          Real.exp (-sinrLaplaceArg γ P₂ B_s G_s A_L α_L r * N₀) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      have hMbs := sbsCoverageIntegrand_mbsBlock_monoOn_power hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL
        hαNL hαL_exp hαNL_exp hPm hBs hBm hGs hγ.le hr .los hp1_pos hp2_pos hlt.le
      have hsbs_lap := sbsAccessLaplace_sbsFactor_indep_power (lam_s := lam_s) (β := β) (θ := θ)
        (M := M) (m := m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL)
        (G_s := G_s) (γ := γ) (r := r) hp1_pos hp2_pos hBs .los
      have hrew1 := sbsCoverageIntegrand_factor_eq lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P₁ P_m_tr B_s B_m G_s N₀ γ r hp1_pos hBs .los
      have hrew2 := sbsCoverageIntegrand_factor_eq lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P₂ P_m_tr B_s B_m G_s N₀ γ r hp2_pos hBs .los
      simp only [tierPathParams_los, tierPathParams_nlos] at hrew1 hrew2 hsbs_lap hMbs
      rw [hrew1, hrew2, hsbs_lap]
      have hP_pos : 0 < linkStateProb β .los r := by rw [linkStateProb_los]; exact Real.exp_pos _
      have hfront_pos : 0 < 2 * π * lam_s * r * linkStateProb β .los r *
          (∏ j : LinkState, thinnedStateVoidProb lam_s β j
            (associationExclusionRadius 1 A_L α_L 1
              (tierPathParams A_L α_L A_NL α_NL j).1
              (tierPathParams A_L α_L A_NL α_NL j).2 r)) *
          tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P₂ * B_s)
            (associationExclusionRadius (P₂ * B_s) A_L α_L (P₂ * B_s) A_L α_L r)
            (associationExclusionRadius (P₂ * B_s) A_L α_L (P₂ * B_s) A_NL α_NL r)
            (sinrLaplaceArg γ P₂ B_s G_s A_L α_L r) :=
        mul_pos (mul_pos (mul_pos (by positivity) hP_pos)
          (Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _))
          (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _)
      have hmbs_pos : 0 < (∏ j : LinkState, thinnedStateVoidProb lam_m β j
          (associationExclusionRadius (P₁ * B_s) A_L α_L (P_m_tr * B_m)
            (tierPathParams A_L α_L A_NL α_NL j).1
            (tierPathParams A_L α_L A_NL α_NL j).2 r)) *
          tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
            (associationExclusionRadius (P₁ * B_s) A_L α_L (P_m_tr * B_m) A_L α_L r)
            (associationExclusionRadius (P₁ * B_s) A_L α_L (P_m_tr * B_m) A_NL α_NL r)
            (sinrLaplaceArg γ P₁ B_s G_s A_L α_L r) :=
        mul_pos (Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
          (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _)
      have hleft_lt := mul_lt_mul_of_pos_left hexp_lt hfront_pos
      calc _ < (_ * Real.exp (-sinrLaplaceArg γ P₂ B_s G_s A_L α_L r * N₀)) * _ :=
            mul_lt_mul_of_pos_right hleft_lt hmbs_pos
        _ ≤ _ := mul_le_mul_of_nonneg_left hMbs (mul_nonneg hfront_pos.le (Real.exp_pos _).le)
    have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
        ((Real.exp (-sinrLaplaceArg γ P₂ B_s G_s
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P₂ P_m_tr B_s B_m G_s γ .los r *
          tierAssocSubDensity lam_s lam_m β (P₂ * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs .los r) -
         (Real.exp (-sinrLaplaceArg γ P₁ B_s G_s
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P₁ P_m_tr B_s B_m G_s γ .los r *
          tierAssocSubDensity lam_s lam_m β (P₁ * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs .los r)) := by
      simp only [tierPathParams_los]
      simp only [tierPathParams_los] at hint1 hint2
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ sub_nonneg.mpr
          (hpt_lt r hr).le)
        (hint2.sub hint1)]
      rw [inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (sub_pos.mpr (hpt_lt r hr)),
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    rw [integral_sub hint2 hint1] at hdiff_pos
    linarith

/-- Strict monotonicity of the total SBS-access coverage probability `P_s^{cov}(P_s_tr)` on
`[0, ∞)` when `0 < lam_s`, `0 < G_s`, `0 < N₀`, `0 < γ` (Remark 3), enabling strict Proposition 3
instantiation for the interference-aware SINR model. -/
theorem sbsAccessCoverage_strictMonoOn_power
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 < N₀)
    (hγ : 0 < γ) :
    StrictMonoOn (fun P_s_tr ↦
        sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ)
      (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt
  dsimp only
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [sbsAccessCoverage_def, sbsAccessCoverage_def, hL,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hlos := sbsAccessSubCoverage_los_strictMonoOn_power hlams hlamm hβ hθ0 hθ2π hM hm hAL hαL
    hANL hαNL hαL_exp hαNL_exp hPm hBs hBm hGs hN0 hγ hP₁ hP₂ hlt
  have hnlos := sbsAccessSubCoverage_monoOn_power hlams.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL
    hαNL hαL_exp hαNL_exp hPm hBs hBm hGs hN0.le hγ.le .nlos hP₁ hP₂ hlt.le
  linarith

/-! ### 2. Threshold Antitonicity of SINR Coverage Probabilities -/

private theorem sinrLaplaceArg_monoOn_threshold
    {P_serv B_serv G_serv A_k α_k r : ℝ}
    (hP : 0 < P_serv) (hB : 0 < B_serv) (hG : 0 < G_serv) (hA : 0 < A_k) (hr : 0 ≤ r) :
    MonotoneOn (fun γ ↦ sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r) (Ici 0) := by
  intro γ₁ _ γ₂ _ hle
  dsimp only; simp only [sinrLaplaceArg_def]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr _))
    (by positivity)

private theorem tierExteriorShotNoiseLaplace_antiOn_s
    {lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL : ℝ}
    (hlam : 0 ≤ lam_int) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 < A_NL) (hw : 0 ≤ w_int)
    (hRL : 0 < R_L) (hRNL : 0 < R_NL) (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL : 2 < α_NL) :
    AntitoneOn (tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int R_L R_NL)
      (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hle
  have hs1 : 0 ≤ s₁ := hs₁
  have hs2 : 0 ≤ s₂ := hs₂
  rw [tierExteriorShotNoiseLaplace_def, tierExteriorShotNoiseLaplace_def]
  refine prod_beamGainPair_le (fun _ ↦ (Real.exp_pos _).le) fun g ↦ Real.exp_le_exp.mpr ?_
  have hG : 0 ≤ beamGainValue M m g := by
    cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
      beamGainValue_sideSide] <;> positivity
  have hp : 0 ≤ beamGainProb θ g := beamGainProb_nonneg hθ0 hθ2π g
  have hL := setIntegral_mono_on
    (integrableOn_exteriorLaplaceIntegrand hs1 hw hG hAL.le hβ hRL .los hαL_exp)
    (integrableOn_exteriorLaplaceIntegrand hs2 hw hG hAL.le hβ hRL .los hαL_exp)
    measurableSet_Ioi fun u hu ↦
      exteriorLaplaceIntegrand_monoOn_s hw hG hAL.le hβ (hRL.trans hu.out).le .los hs1 hs2 hle
  have hNL := setIntegral_mono_on
    (integrableOn_exteriorLaplaceIntegrand hs1 hw hG hANL.le hβ hRNL .nlos hαNL)
    (integrableOn_exteriorLaplaceIntegrand hs2 hw hG hANL.le hβ hRNL .nlos hαNL)
    measurableSet_Ioi fun u hu ↦
      exteriorLaplaceIntegrand_monoOn_s hw hG hANL.le hβ (hRNL.trans hu.out).le .nlos hs1 hs2 hle
  nlinarith [show 0 ≤ 2 * π * lam_int * beamGainProb θ g by positivity]

private theorem twoTierAccessLaplace_antiOn_threshold
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv r : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 < A_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 ≤ B_m)
    (hG : 0 < G_serv) (hr : 0 < r) (t : NetworkTier) (k : LinkState)
    (ht : match t with | .sbs => 0 < P_s_tr * B_s | .mbs => 0 < P_m_tr * B_m) :
    AntitoneOn (fun γ ↦ twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_serv γ t k r) (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  dsimp only
  have hwt_pos : 0 < tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t := by
    cases t <;> simpa [tierWeight_sbs, tierWeight_mbs] using ht
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
    cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
  have hPt : 0 < tierDensity P_s_tr P_m_tr t := by
    cases t <;> simp only [tierDensity_sbs, tierDensity_mbs]
    · exact pos_of_mul_pos_left ht hBs
    · exact pos_of_mul_pos_left ht hBm
  have hBt : 0 < tierWeight B_s B_m t := by
    cases t <;> simp only [tierWeight_sbs, tierWeight_mbs]
    · exact pos_of_mul_pos_right ht hPs
    · exact pos_of_mul_pos_right ht hPm
  have hs_le := sinrLaplaceArg_monoOn_threshold (α_k := (tierPathParams A_L α_L A_NL α_NL k).2)
    hPt hBt hG hAk hr.le hγ₁ hγ₂ hle
  have hs1_nn := sinrLaplaceArg_nonneg (α_k := (tierPathParams A_L α_L A_NL α_NL k).2)
    hγ₁ hPt hBt hG hAk hr.le
  have hs2_nn := sinrLaplaceArg_nonneg (α_k := (tierPathParams A_L α_L A_NL α_NL k).2)
    hγ₂ hPt hBt hG hAk hr.le
  have hpt (t' : NetworkTier) :
      tierExteriorShotNoiseLaplace (tierDensity lam_s lam_m t') β θ M m A_L α_L A_NL α_NL
          (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
          (associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
            (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_L α_L r)
          (associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
            (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_NL α_NL r)
          (sinrLaplaceArg γ₂ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t) G_serv
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r) ≤
        tierExteriorShotNoiseLaplace (tierDensity lam_s lam_m t') β θ M m A_L α_L A_NL α_NL
          (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t')
          (associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
            (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_L α_L r)
          (associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
            (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_NL α_NL r)
          (sinrLaplaceArg γ₁ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t) G_serv
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 r) := by
    have hwt'_nn : 0 ≤ tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t' := by
      cases t' <;> simp only [tierWeight_sbs, tierWeight_mbs] <;> positivity
    rcases eq_or_lt_of_le hwt'_nn with h0 | hwt'_pos
    · simp [← h0, tierExteriorShotNoiseLaplace_zero_weight]
    · have hRL : 0 < associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
          (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_L α_L r :=
        associationExclusionRadius_pos hwt_pos hAk hwt'_pos hAL hr
      have hRNL : 0 < associationExclusionRadius (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t)
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2
          (tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t') A_NL α_NL r :=
        associationExclusionRadius_pos hwt_pos hAk hwt'_pos hANL hr
      have hlamt : 0 ≤ tierDensity lam_s lam_m t' := by cases t' <;> simp [hlams, hlamm]
      exact tierExteriorShotNoiseLaplace_antiOn_s hlamt hβ hθ0 hθ2π hM hm hAL hANL hwt'_pos.le
        hRL hRNL hαL_exp hαNL_exp hs1_nn hs2_nn hs_le
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  rw [twoTierAccessLaplace_def, twoTierAccessLaplace_def, hT,
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  exact mul_le_mul (hpt .sbs) (hpt .mbs)
    (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le
    (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _).le

/-- Antitonicity of SBS-access SINR coverage `sbsAccessCoverage` wrt SINR threshold `γ ≥ 0`. -/
theorem sbsAccessCoverage_antiOn_threshold
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 ≤ N₀) :
    AntitoneOn (fun γ ↦
        sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ)
      (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  dsimp only
  rcases eq_or_lt_of_le hlams with rfl | hlams_pos
  · simp [sbsAccessCoverage_def, sbsAccessSubCoverage_def]
  rcases le_or_gt P_s_tr 0 with hPs | hPs
  · rw [sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPs,
      sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPs]
  · rw [sbsAccessCoverage_def, sbsAccessCoverage_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hPs, not_le.mpr hBs,
      not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
    refine setIntegral_mono_on
      (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hPs hPm hBs hBm hGs hN0 hγ₂ k)
      (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hPs hPm hBs hBm hGs hN0 hγ₁ k)
      measurableSet_Ioi fun r hr ↦ ?_
    have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
      cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
    have hs := sinrLaplaceArg_monoOn_threshold
      (α_k := (tierPathParams A_L α_L A_NL α_NL k).2) hPs hBs hGs hAk hr.out.le
      hγ₁ hγ₂ hle
    have hexp : Real.exp (-sinrLaplaceArg γ₂ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) ≤
        Real.exp (-sinrLaplaceArg γ₁ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hLap : sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_s γ₂ k r ≤
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_s γ₁ k r := by
      rw [sbsAccessLaplace_def, sbsAccessLaplace_def]
      exact twoTierAccessLaplace_antiOn_threshold hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hANL
        hαL_exp hαNL_exp hPs.le hPm hBs.le hBm hGs hr.out .sbs k (mul_pos hPs hBs) hγ₁ hγ₂ hle
    have hLap_nn : 0 ≤ sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s γ₂ k r := by
      rw [sbsAccessLaplace_def]
      exact (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
    have hdens := tierAssocSubDensity_nonneg (lam_s := lam_s) (lam_m := lam_m)
      (w_s := P_s_tr * B_s) (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL)
      (α_NL := α_NL) .sbs k (by simp [tierDensity_sbs, hlams_pos.le]) hβ hr.out.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul hexp hLap hLap_nn (Real.exp_pos _).le) hdens

/-- Antitonicity of MBS-access SINR coverage `mbsAccessCoverage` wrt SINR threshold `γ ≥ 0`. -/
theorem mbsAccessCoverage_antiOn_threshold
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hBs : 0 ≤ B_s) (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) :
    AntitoneOn (fun γ ↦
        mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ)
      (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  dsimp only
  rcases eq_or_lt_of_le hlamm with rfl | hlamm_pos
  · simp [mbsAccessCoverage_def, mbsAccessSubCoverage_def]
  rcases le_or_gt P_m_tr 0 with hPm | hPm
  · rw [mbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPm,
      mbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPm]
  · rw [mbsAccessCoverage_def, mbsAccessCoverage_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm_pos, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs, not_lt.mpr hBs, or_self, ↓reduceIte]
    refine setIntegral_mono_on
      (integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hPs hPm hBs hBm hGm hN0 hγ₂ k)
      (integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hαL
        hANL hαNL hPs hPm hBs hBm hGm hN0 hγ₁ k)
      measurableSet_Ioi fun r hr ↦ ?_
    have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
      cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
    have hs := sinrLaplaceArg_monoOn_threshold
      (α_k := (tierPathParams A_L α_L A_NL α_NL k).2) hPm hBm hGm hAk hr.out.le
      hγ₁ hγ₂ hle
    have hexp : Real.exp (-sinrLaplaceArg γ₂ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) ≤
        Real.exp (-sinrLaplaceArg γ₁ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hLap : mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_m γ₂ k r ≤
        mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_m γ₁ k r := by
      rw [mbsAccessLaplace_def, mbsAccessLaplace_def]
      exact twoTierAccessLaplace_antiOn_threshold hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hANL
        hαL_exp hαNL_exp hPs hPm.le hBs hBm.le hGm hr.out .mbs k (mul_pos hPm hBm) hγ₁ hγ₂ hle
    have hLap_nn : 0 ≤ mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_m γ₂ k r := by
      rw [mbsAccessLaplace_def]
      exact (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
    have hdens := tierAssocSubDensity_nonneg (lam_s := lam_s) (lam_m := lam_m)
      (w_s := P_s_tr * B_s) (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL)
      (α_NL := α_NL) .mbs k (by simp [tierDensity_mbs, hlamm_pos.le]) hβ hr.out.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul hexp hLap hLap_nn (Real.exp_pos _).le) hdens

/-- Antitonicity of wireless backhaul SINR coverage `backhaulCoverage` wrt threshold `γ ≥ 0`. -/
theorem backhaulCoverage_antiOn_threshold
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hαL_exp : 0 < β ∨ 2 < α_L) (hαNL_exp : 2 < α_NL)
    (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) :
    AntitoneOn (fun γ ↦
        backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ)
      (Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hle
  dsimp only
  rcases le_or_gt P_m_tr 0 with hPm | hPm
  · rw [backhaulCoverage_zero_power (hP := hPm), backhaulCoverage_zero_power (hP := hPm)]
  · rw [backhaulCoverage_eq_mbsAccessCoverage hPm hBm,
      backhaulCoverage_eq_mbsAccessCoverage hPm hBm]
    exact mbsAccessCoverage_antiOn_threshold le_rfl hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
      hαL_exp hαNL_exp le_rfl zero_le_one hBm hGm hN0 hγ₁ hγ₂ hle

end Papers.arxiv_2201_01037
