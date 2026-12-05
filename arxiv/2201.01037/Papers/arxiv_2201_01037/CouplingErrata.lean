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

public import Papers.arxiv_2201_01037.AptOptimization
public import Papers.arxiv_2201_01037.SinrCoverage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Power-Coupling Erratum for MBS Access Coverage and Coupled SINR Proposition 3

Formalizes the discrepancy between the coupled Section II-D / III-C MBS access SINR coverage
probability (`mbsAccessCoverage`, eqs. (6) and (17)) and the Section III-D / IV-A decoupling
assumption (`P_m^{cov}` independent of `(C, η, P_s^{tr})`, `Alter_APT1211revise.tex:795, 869,
901`), in Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and Optimization of Cache-Enabled
mmWave HetNets with Integrated Access and Backhaul* (`arXiv:2201.01037v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2201.01037».mbsAccessCoverage_zero_sbsPower_eq_backhaulCoverage`: at zero SBS
  transmit power `P_s_tr = 0`, `mbsAccessCoverage` collapses to `backhaulCoverage`.
* `Papers.«arxiv-2201.01037».mbsAccessCoverage_lt_at_zero_sbsPower`: for every positive parameter
  tuple (`0 < lam_s`, `0 < P_s_tr`, `0 < B_s`, ...), `mbsAccessCoverage` at `P_s_tr > 0` is
  strictly less than `mbsAccessCoverage` at `P_s_tr = 0`.
* `Papers.«arxiv-2201.01037».coupledSinr_proposition3_counterexample`: explicit physical parameter
  instance under the exact coupled SINR objective (`P_m^{cov}(P_s_tr) = mbsAccessCoverage ...`)
  where `(0, 1, 0)` (with zero SBS transmit power, strictly below `P_s_max = 2`) strictly beats
  every full-budget feasible point, refuting Proposition 3 without the fixed-`P_s_ref`
  reparameterization.

## Source correspondence

* Section II-D eq. (6), Appendix B (`Alter_APT1211revise.tex:508-514, 1356-1371`), Section III-C
  Proposition 1 (`Alter_APT1211revise.tex:709-716`) vs. Section III-D Corollary 1 & Section IV-A
  Proposition 3 (`Alter_APT1211revise.tex:795, 867-903`).
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Exact Dependence of `mbsAccessCoverage` on SBS Transmit Power `P_s_tr` -/

private theorem assocRadius_same_weight {w A_serv α_serv A_int α_int : ℝ}
    (hw : 0 < w) (r : ℝ) :
    associationExclusionRadius w A_serv α_serv w A_int α_int r =
      associationExclusionRadius 1 A_serv α_serv 1 A_int α_int r := by
  simp only [associationExclusionRadius_def]
  congr 2; field_simp [hw.ne']

private theorem assocRadius_zero_int_weight
    {w_serv A_serv α_serv A_int α_int r : ℝ} (hαi : α_int ≠ 0) :
    associationExclusionRadius w_serv A_serv α_serv 0 A_int α_int r = 0 := by
  simp only [associationExclusionRadius_def, zero_mul, zero_div]
  rw [Real.zero_rpow (one_div_ne_zero hαi), zero_mul]

private theorem tierAssocSubDensity_mbs_zero_sbsWeight
    {lam_s lam_m β w_m A_L α_L A_NL α_NL r : ℝ}
    (hwm : w_m ≠ 0) (hαL : α_L ≠ 0) (hαNL : α_NL ≠ 0) (k : LinkState) :
    tierAssocSubDensity lam_s lam_m β 0 w_m A_L α_L A_NL α_NL .mbs k r =
      backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hw_mbs (k' : LinkState) :
      associationExclusionRadius w_m (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 w_m
          (tierPathParams A_L α_L A_NL α_NL k').1
          (tierPathParams A_L α_L A_NL α_NL k').2 r =
        associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 1
          (tierPathParams A_L α_L A_NL α_NL k').1
          (tierPathParams A_L α_L A_NL α_NL k').2 r := by
    simp only [associationExclusionRadius_def]
    congr 2; field_simp [hwm]
  have hw_sbs (k' : LinkState) :
      associationExclusionRadius w_m (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 0
          (tierPathParams A_L α_L A_NL α_NL k').1
          (tierPathParams A_L α_L A_NL α_NL k').2 r = 0 := by
    refine assocRadius_zero_int_weight ?_
    cases k' <;> simp [tierPathParams_los, tierPathParams_nlos, hαL, hαNL]
  rw [tierAssocSubDensity_def, backhaulAssocSubDensity_def, hT, Finset.prod_insert (by decide),
    Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs, hw_sbs,
    thinnedStateVoidProb_zero_right, Finset.prod_const_one, one_mul, hw_mbs]

/-- At zero SBS transmit power (`P_s_tr = 0`), MBS downlink access SINR coverage reduces identically
to wireless backhaul SINR coverage `backhaulCoverage`, because inactive SBSs neither capture users
nor radiate interference. -/
theorem mbsAccessCoverage_zero_sbsPower_eq_backhaulCoverage
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hPm : 0 < P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 < B_m) :
    mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr B_s B_m G_m N₀ γ =
      backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ := by
  rw [mbsAccessCoverage_def, backhaulCoverage_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mbsAccessSubCoverage_def, backhaulSubCoverage_def]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; simp only [lt_self_iff_false, not_lt.mpr hBs, or_false] at h1; exact h2 h1
  · exfalso; simp only [lt_self_iff_false, not_lt.mpr hBs, or_false] at h1; exact h1 h2
  · have hαL : α_L ≠ 0 := by intro h; apply h2; right; right; right; right; right; left; exact h.le
    have hαNL : α_NL ≠ 0 := by
      intro h; apply h2; right; right; right; right; right; right; right; exact h.le
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
    have hLap : mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr B_s B_m G_m γ k r =
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r := by
      rw [mbsAccessLaplace_def, twoTierAccessLaplace_def, backhaulLaplace_def]
      dsimp only
      rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs, zero_mul,
        tierExteriorShotNoiseLaplace_zero_weight, one_mul,
        assocRadius_same_weight (mul_pos hPm hBm)]
    rw [hLap, zero_mul,
      tierAssocSubDensity_mbs_zero_sbsWeight (mul_pos hPm hBm).ne' hαL hαNL k]

private theorem thinnedStateVoidIntegral_los_pos {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R) :
    0 < thinnedStateVoidIntegral β .los R := by
  have hcont : Continuous fun u : ℝ ↦ u * linkStateProb β .los u := by
    rw [show (fun u : ℝ ↦ u * linkStateProb β .los u) = fun u ↦ u * Real.exp (-β * u) from
      funext fun u ↦ by rw [linkStateProb_los]]
    fun_prop
  have hpos : 0 < (R / 2) * linkStateProb β .los (R / 2) := by
    rw [linkStateProb_los]; positivity
  simpa [thinnedStateVoidIntegral_def] using
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hR continuousOn_const
      hcont.continuousOn
      (fun _ hu ↦ mul_nonneg hu.1.le (linkStateProb_nonneg hβ hu.1.le .los))
      ⟨R / 2, ⟨by linarith, by linarith⟩, hpos⟩

private theorem mbsIntegrand_eq_sbsFactor_mul_backhaulIntegrand
    {P_s_tr P_m_tr B_s B_m A_L α_L A_NL α_NL : ℝ}
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m)
    (lam_s lam_m β θ M m G_m N₀ γ : ℝ) (k : LinkState) (r : ℝ) :
    let pp := tierPathParams A_L α_L A_NL α_NL
    let R_L := associationExclusionRadius (P_m_tr * B_m) (pp k).1 (pp k).2
      (P_s_tr * B_s) A_L α_L r
    let R_NL := associationExclusionRadius (P_m_tr * B_m) (pp k).1 (pp k).2
      (P_s_tr * B_s) A_NL α_NL r
    let s₀ := sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (pp k).2 r
    Real.exp (-s₀ * N₀) *
      mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .mbs k r =
      ((∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius (P_m_tr * B_m) (pp k).1 (pp k).2
            (P_s_tr * B_s) (pp j).1 (pp j).2 r)) *
        tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P_s_tr * B_s)
          R_L R_NL s₀) *
      (Real.exp (-s₀ * N₀) *
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r) := by
  intro pp R_L R_NL s₀
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hwb : 0 < P_m_tr * B_m := mul_pos hPm hBm
  have hLap_eq :
      mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r =
        tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P_s_tr * B_s)
            R_L R_NL s₀ *
          backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r := by
    rw [mbsAccessLaplace_def, twoTierAccessLaplace_def, backhaulLaplace_def]
    dsimp only
    rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
      assocRadius_same_weight hwb]
    rfl
  have hdens_eq :
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .mbs k r =
        (∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius (P_m_tr * B_m) (pp k).1 (pp k).2
            (P_s_tr * B_s) (pp j).1 (pp j).2 r)) *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
    rw [tierAssocSubDensity_def, backhaulAssocSubDensity_def, hT, Finset.prod_insert (by decide),
      Finset.prod_singleton]
    simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
      assocRadius_same_weight hwb]
    ring
  rw [hLap_eq, hdens_eq]
  ring

/-- Strictly positive SBS transmit power strictly lowers `mbsAccessCoverage` relative to zero SBS
transmit power (`P_s_tr = 0`), refuting the Section III-D/IV-A assumption that `P_m^{cov}` is
constant wrt `P_s_tr` under exact eqs. (6) and (17). -/
theorem mbsAccessCoverage_lt_at_zero_sbsPower
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 < P_s_tr) (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m) (hGm : 0 < G_m)
    (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) :
    mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ <
      mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr B_s B_m G_m N₀ γ := by
  rw [mbsAccessCoverage_zero_sbsPower_eq_backhaulCoverage hPm hBs.le hBm,
    mbsAccessCoverage_def, backhaulCoverage_def]
  have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hK, Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hws : 0 < P_s_tr * B_s := mul_pos hPs hBs
  have hwm : 0 < P_m_tr * B_m := mul_pos hPm hBm
  have hsbs_le (k : LinkState) (r : ℝ) (hr : 0 < r) :
      (∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius (P_m_tr * B_m)
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 (P_s_tr * B_s)
            (tierPathParams A_L α_L A_NL α_NL j).1
            (tierPathParams A_L α_L A_NL α_NL j).2 r)) *
        tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P_s_tr * B_s)
          (associationExclusionRadius (P_m_tr * B_m)
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 (P_s_tr * B_s) A_L α_L r)
          (associationExclusionRadius (P_m_tr * B_m)
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 (P_s_tr * B_s) A_NL α_NL r)
          (sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 r) ≤ 1 := by
    have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
      cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
    have hV_le : (∏ j : LinkState, thinnedStateVoidProb lam_s β j
        (associationExclusionRadius (P_m_tr * B_m)
          (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 (P_s_tr * B_s)
          (tierPathParams A_L α_L A_NL α_NL j).1
          (tierPathParams A_L α_L A_NL α_NL j).2 r)) ≤ 1 := by
      refine Finset.prod_le_one₀ (fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le) fun j _ ↦ ?_
      have hAj : 0 ≤ (tierPathParams A_L α_L A_NL α_NL j).1 := by
        cases j <;> simp [tierPathParams_los, tierPathParams_nlos, hAL.le, hANL.le]
      exact thinnedStateVoidProb_le_one hlams.le hβ
        (associationExclusionRadius_nonneg hwm.le hAk.le hws.le hAj hr.le) j
    refine (mul_le_of_le_one_right
      (Finset.prod_nonneg fun _ _ ↦ (thinnedStateVoidProb_pos _ _ _ _).le) ?_).trans hV_le
    exact tierExteriorShotNoiseLaplace_le_one hlams.le hβ hθ0 hθ2π hM hm hAL.le hANL.le
      (associationExclusionRadius_nonneg hwm.le hAk.le hws.le hAL.le hr.le)
      (associationExclusionRadius_nonneg hwm.le hAk.le hws.le hANL.le hr.le)
      hws.le (sinrLaplaceArg_nonneg hγ hPm hBm hGm hAk hr.le)
  have hsbs_lt_los (r : ℝ) (hr : 0 < r) :
      (∏ j : LinkState, thinnedStateVoidProb lam_s β j
          (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s)
            (tierPathParams A_L α_L A_NL α_NL j).1
            (tierPathParams A_L α_L A_NL α_NL j).2 r)) *
        tierExteriorShotNoiseLaplace lam_s β θ M m A_L α_L A_NL α_NL (P_s_tr * B_s)
          (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_L α_L r)
          (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_NL α_NL r)
          (sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r) < 1 := by
    have hRL : 0 < associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_L α_L r :=
      associationExclusionRadius_pos hwm hAL hws hAL hr
    have hVL_lt : thinnedStateVoidProb lam_s β .los
        (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_L α_L r) < 1 := by
      rw [thinnedStateVoidProb_def, Real.exp_lt_one_iff]
      nlinarith [thinnedStateVoidIntegral_los_pos hβ hRL, show 0 < 2 * π * lam_s by positivity]
    have hVNL_le : thinnedStateVoidProb lam_s β .nlos
        (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_NL α_NL r) ≤ 1 :=
      thinnedStateVoidProb_le_one hlams.le hβ
        (associationExclusionRadius_nonneg hwm.le hAL.le hws.le hANL.le hr.le) .nlos
    rw [hK, Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [tierPathParams_los, tierPathParams_nlos]
    have hV_lt : thinnedStateVoidProb lam_s β .los
        (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_L α_L r) *
        thinnedStateVoidProb lam_s β .nlos
        (associationExclusionRadius (P_m_tr * B_m) A_L α_L (P_s_tr * B_s) A_NL α_NL r) < 1 :=
      (mul_le_of_le_one_right (thinnedStateVoidProb_pos _ _ _ _).le hVNL_le).trans_lt hVL_lt
    refine (mul_le_of_le_one_right (mul_pos (thinnedStateVoidProb_pos _ _ _ _)
      (thinnedStateVoidProb_pos _ _ _ _)).le ?_).trans_lt hV_lt
    exact tierExteriorShotNoiseLaplace_le_one hlams.le hβ hθ0 hθ2π hM hm hAL.le hANL.le
      hRL.le (associationExclusionRadius_nonneg hwm.le hAL.le hws.le hANL.le hr.le)
      hws.le (sinrLaplaceArg_nonneg hγ hPm hBm hGm hAL hr.le)
  have hB_nn (k : LinkState) (r : ℝ) (hr : 0 < r) :
      0 ≤ Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
    refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (backhaulLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _).le) ?_
    rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
    exact tierAssocSubDensity_nonneg .mbs k (by simpa using hlamm.le) hβ hr.le
  have hB_pos_los (r : ℝ) (hr : 0 < r) :
      0 < Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) *
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ .los r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .los r := by
    refine mul_pos (mul_pos (Real.exp_pos _) (backhaulLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
      ?_
    rw [backhaulAssocSubDensity_def, linkStateProb_los]
    exact mul_pos (by positivity)
      (Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
  have hint_m (k : LinkState) := integrableOn_mbsAccessSubCoverageIntegrand hlams.le hlamm.le hβ
    hθ0 hθ2π hM hm hAL hαL hANL hαNL hPs.le hPm hBs.le hBm hGm hN0 hγ k
  have hint_bh (k : LinkState) := integrableOn_backhaulSubCoverageIntegrand hlamm.le hβ hθ0 hθ2π
    hM hm hAL hαL hANL hαNL hPm hBm hGm hN0 hγ k
  have hmbs_sub (k : LinkState) :
      mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ k =
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .mbs k r := by
    simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs.le, not_lt.mpr hBs.le, or_self, ↓reduceIte]
  have hbh_sub (k : LinkState) :
      backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k =
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1
            (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
          backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
    simp only [backhaulSubCoverage_def, not_le.mpr hlamm, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      or_self, ↓reduceIte]
  have hnlos_le :
      mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_m N₀ γ .nlos ≤
        backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ .nlos := by
    rw [hmbs_sub .nlos, hbh_sub .nlos]
    refine setIntegral_mono_on (hint_m .nlos) (hint_bh .nlos) measurableSet_Ioi fun r hr ↦ ?_
    rw [mbsIntegrand_eq_sbsFactor_mul_backhaulIntegrand hPm hBm]
    exact mul_le_of_le_one_left (hB_nn .nlos r hr.out) (hsbs_le .nlos r hr.out)
  have hlos_lt :
      mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
          P_s_tr P_m_tr B_s B_m G_m N₀ γ .los <
        backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ .los := by
    rw [hmbs_sub .los, hbh_sub .los]
    have hpt (r : ℝ) (hr : 0 < r) :
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
            P_s_tr P_m_tr B_s B_m G_m γ .los r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .mbs .los r <
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ .los r *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .los r := by
      rw [mbsIntegrand_eq_sbsFactor_mul_backhaulIntegrand hPm hBm]
      simp only [tierPathParams_los]
      exact mul_lt_of_lt_one_left (hB_pos_los r hr) (hsbs_lt_los r hr)
    have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
        ((Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ .los r *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL .los r) -
         (Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL .los).1
            (tierPathParams A_L α_L A_NL α_NL .los).2 r * N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
            P_s_tr P_m_tr B_s B_m G_m γ .los r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .mbs .los r)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ sub_nonneg.mpr (hpt r hr).le)
        ((hint_bh .los).sub (hint_m .los))]
      rw [inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (sub_pos.mpr (hpt r hr)),
        Real.volume_Ioi]
      exact ENNReal.zero_lt_top
    rw [integral_sub (hint_bh .los) (hint_m .los)] at hdiff_pos
    linarith
  linarith

/-! ### 2. Coupled SINR Counterexample to Decoupled Proposition 3 Power Saturation -/

private theorem beamGain_weighted_sum_theta_pi6 :
    ∑ g : BeamGainPair, beamGainProb (π / 6) g * beamGainValue 10 (1 / 10) g ≤ 1 := by
  have hG : (Finset.univ : Finset BeamGainPair) = {.mainMain, .mainSide, .sideSide} := rfl
  rw [hG, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : beamGainProb (π / 6) .mainMain = 1 / 144 := by
    simp only [beamGainProb_mainMain]; field_simp [Real.pi_ne_zero]; ring
  have h2 : beamGainProb (π / 6) .mainSide = 11 / 72 := by
    simp only [beamGainProb_mainSide]; field_simp [Real.pi_ne_zero]; ring
  have h3 : beamGainProb (π / 6) .sideSide = 121 / 144 := by
    simp only [beamGainProb_sideSide]; field_simp [Real.pi_ne_zero]; ring
  rw [h1, h2, h3, beamGainValue_mainMain, beamGainValue_mainSide, beamGainValue_sideSide]
  norm_num

private theorem counterexample_backhaulCoverage_gt :
    (1 / 2 : ℝ) < backhaulCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1 := by
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hnlos : backhaulSubCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1 .nlos =
      0 := by
    simp [backhaulSubCoverage_def, backhaulAssocSubDensity_def, linkStateProb_nlos]
  have hbh_eq : backhaulCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1 =
      ∫ r in Ioi (0 : ℝ),
        Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        backhaulLaplace 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 1 .los r *
        backhaulAssocSubDensity 10 0 1 4 1 4 .los r := by
    have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
    rw [backhaulCoverage_def, hL, Finset.sum_insert (by decide), Finset.sum_singleton, hnlos,
      add_zero]
    simp [backhaulSubCoverage_def, not_le.mpr (by norm_num : (0 : ℝ) < 10),
      not_le.mpr (by norm_num : (0 : ℝ) < 100), not_le.mpr (by norm_num : (0 : ℝ) < 4),
      not_le.mpr zero_lt_one]
  have hint_full :
      IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        backhaulLaplace 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 1 .los r *
        backhaulAssocSubDensity 10 0 1 4 1 4 .los r) (Ioi 0) := by
    simpa only [tierPathParams_los] using
      integrableOn_backhaulSubCoverageIntegrand (lam_m := 10) (β := 0) (θ := π / 6) (M := 10)
        (m := 1 / 10) (A_L := 1) (α_L := 4) (A_NL := 1) (α_NL := 4) (P_m_tr := 1) (B_m := 1)
        (G_m := 100) (N₀ := 1 / 100) (γ := 1) (by norm_num) le_rfl (by positivity) hθ2π
        (by norm_num) (by norm_num) one_pos (by norm_num) one_pos (by norm_num) one_pos one_pos
        (by norm_num) (by norm_num) zero_le_one .los
  have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hr ↦ hr.1
  have hmono_set :
      (∫ r in Ioc (0 : ℝ) 1,
        Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        backhaulLaplace 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 1 .los r *
        backhaulAssocSubDensity 10 0 1 4 1 4 .los r) ≤
      backhaulCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1 := by
    rw [hbh_eq]
    refine setIntegral_mono_set hint_full ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
      (Filter.Eventually.of_forall hsub)
    have hdens : 0 ≤ backhaulAssocSubDensity 10 0 1 4 1 4 .los r := by
      rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
      exact tierAssocSubDensity_nonneg .mbs .los (by norm_num) le_rfl hr.out.le
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (backhaulLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _).le) hdens
  have hpt (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      (18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2) : ℝ) ≤
        Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        backhaulLaplace 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 1 .los r *
        backhaulAssocSubDensity 10 0 1 4 1 4 .los r := by
    have hr0 : 0 < r := hr.1
    have hR_eq : associationExclusionRadius 1 1 4 1 1 4 r = r :=
      associationExclusionRadius_self (α := 4) one_pos one_pos (by norm_num) r
    have hV_los (R : ℝ) : thinnedStateVoidIntegral 0 .los R = R ^ 2 / 2 := by
      simp only [thinnedStateVoidIntegral_def, linkStateProb_los, neg_zero, zero_mul, Real.exp_zero,
        mul_one, integral_id]
      ring
    have hV_nlos (R : ℝ) : thinnedStateVoidIntegral 0 .nlos R = 0 := by
      simp [thinnedStateVoidIntegral_def, linkStateProb_nlos]
    have hdens_eq : backhaulAssocSubDensity 10 0 1 4 1 4 .los r =
        20 * π * r * Real.exp (-10 * π * r ^ 2) := by
      have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
      rw [backhaulAssocSubDensity_def, hK, Finset.prod_insert (by decide), Finset.prod_singleton,
        tierPathParams_los, tierPathParams_nlos, hR_eq, linkStateProb_los, thinnedStateVoidProb_def,
        thinnedStateVoidProb_def, hV_los, hV_nlos]
      simp only [zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [show (-2 * π * 10 * (r ^ 2 / 2) : ℝ) = -10 * π * r ^ 2 by ring]
      ring
    have hexp_ge : (9 / 10 : ℝ) ≤ Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) := by
      rw [sinrLaplaceArg_def]
      have hr4 : r ^ (4 : ℝ) ≤ 1 := Real.rpow_le_one hr0.le hr.2 (by norm_num)
      have harg : (9 / 10 : ℝ) ≤ -(1 * r ^ (4 : ℝ) / (1 * 1 * 100 * 1)) * (1 / 100) + 1 := by
        linarith
      exact harg.trans (Real.add_one_le_exp _)
    have hLap_ge : Real.exp (-(π / 10) * r ^ 2) ≤
        backhaulLaplace 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 1 .los r := by
      rw [backhaulLaplace_def, tierExteriorShotNoiseLaplace_def]
      simp only [tierPathParams_los, hR_eq, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hI_nlos (g : BeamGainPair) :
          (∫ u in Ioi r, exteriorLaplaceIntegrand (sinrLaplaceArg 1 1 1 100 1 4 r)
              (1 * 1) (beamGainValue 10 (1 / 10) g) 1 4 0 .nlos u) = 0 := by
        simp [exteriorLaplaceIntegrand_def, linkStateProb_nlos]
      have hI_los (g : BeamGainPair) :
          (∫ u in Ioi r, exteriorLaplaceIntegrand (sinrLaplaceArg 1 1 1 100 1 4 r)
              (1 * 1) (beamGainValue 10 (1 / 10) g) 1 4 0 .los u) ≤
            (beamGainValue 10 (1 / 10) g / 200) * r ^ 2 := by
        have hs0 : 0 ≤ sinrLaplaceArg 1 1 1 100 1 4 r :=
          sinrLaplaceArg_nonneg zero_le_one one_pos one_pos (by norm_num) one_pos hr0.le
        have hG : 0 ≤ beamGainValue 10 (1 / 10) g := by
          cases g <;> simp only [beamGainValue_mainMain, beamGainValue_mainSide,
            beamGainValue_sideSide] <;> norm_num
        have hIntL := integrableOn_exteriorLaplaceIntegrand (α_j := 4) hs0
          (by norm_num : (0 : ℝ) ≤ 1 * 1) hG zero_le_one le_rfl hr0 .los (Or.inr (by norm_num))
        have hmaj : IntegrableOn (fun u : ℝ ↦ ((beamGainValue 10 (1 / 10) g / 100) * r ^ 4) *
            u ^ (-3 : ℝ)) (Ioi r) :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num) hr0).const_mul _
        have hptL (u : ℝ) (hu : u ∈ Ioi r) :
            exteriorLaplaceIntegrand (sinrLaplaceArg 1 1 1 100 1 4 r)
                (1 * 1) (beamGainValue 10 (1 / 10) g) 1 4 0 .los u ≤
              ((beamGainValue 10 (1 / 10) g / 100) * r ^ 4) * u ^ (-3 : ℝ) := by
          have hu0 : 0 < u := hr0.trans hu
          rw [exteriorLaplaceIntegrand_def, linkStateProb_los, sinrLaplaceArg_def]
          have hx_nn : 0 ≤ (1 * r ^ (4 : ℝ)) / (1 * 1 * 100 * 1) * (1 * 1) *
              beamGainValue 10 (1 / 10) g * 1 * u ^ (-4 : ℝ) := by positivity
          have hdiv := div_le_self hx_nn (le_add_of_nonneg_right hx_nn)
          have hmul1 : (1 * r ^ (4 : ℝ)) / (1 * 1 * 100 * 1) * (1 * 1) *
              beamGainValue 10 (1 / 10) g * 1 * u ^ (-4 : ℝ) =
              ((beamGainValue 10 (1 / 10) g / 100) * r ^ 4) * u ^ (-4 : ℝ) := by
            norm_cast; ring
          have hu3 : u ^ (-4 : ℝ) * u = u ^ (-3 : ℝ) := by
            rw [show (-3 : ℝ) = -4 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
          rw [neg_zero, zero_mul, Real.exp_zero, mul_one]
          calc _ ≤ (((beamGainValue 10 (1 / 10) g / 100) * r ^ 4) * u ^ (-4 : ℝ)) * u :=
                mul_le_mul_of_nonneg_right (hdiv.trans_eq hmul1) hu0.le
            _ = _ := by rw [mul_assoc, hu3]
        have hle := setIntegral_mono_on hIntL hmaj measurableSet_Ioi hptL
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hr0] at hle
        have hr_pow : r ^ (4 : ℕ) * (-r ^ (-3 + 1 : ℝ) / (-3 + 1)) = r ^ 2 / 2 := by
          rw [show (-3 + 1 : ℝ) = -2 by norm_num, Real.rpow_neg hr0.le,
            show r ^ (2 : ℝ) = r ^ (2 : ℕ) by norm_cast]
          field_simp [hr0.ne']
        nlinarith [hle, show ((beamGainValue 10 (1 / 10) g / 100) * r ^ (4 : ℕ)) *
            (-r ^ (-3 + 1 : ℝ) / (-3 + 1)) = (beamGainValue 10 (1 / 10) g / 200) * r ^ 2 by
          calc _ = (beamGainValue 10 (1 / 10) g / 100) * (r ^ (4 : ℕ) *
              (-r ^ (-3 + 1 : ℝ) / (-3 + 1))) := by ring
            _ = (beamGainValue 10 (1 / 10) g / 100) * (r ^ 2 / 2) := by rw [hr_pow]
            _ = _ := by ring]
      have hterm (g : BeamGainPair) :
          -(π / 10 * r ^ 2 * (beamGainProb (π / 6) g * beamGainValue 10 (1 / 10) g)) ≤
            -2 * π * 10 * beamGainProb (π / 6) g *
              ((∫ u in Ioi r, exteriorLaplaceIntegrand (sinrLaplaceArg 1 1 1 100 1 4 r)
                  (1 * 1) (beamGainValue 10 (1 / 10) g) 1 4 0 .los u) +
               ∫ u in Ioi r, exteriorLaplaceIntegrand (sinrLaplaceArg 1 1 1 100 1 4 r)
                  (1 * 1) (beamGainValue 10 (1 / 10) g) 1 4 0 .nlos u) := by
        rw [hI_nlos, add_zero]
        have hco : 0 ≤ 2 * π * 10 * beamGainProb (π / 6) g :=
          mul_nonneg (by positivity) (beamGainProb_nonneg (by positivity) hθ2π g)
        have hmul := mul_le_mul_of_nonneg_left (hI_los g) hco
        linarith
      calc -(π / 10) * r ^ 2
          = -(π / 10 * r ^ 2 * 1) := by ring
        _ ≤ -(π / 10 * r ^ 2 *
              ∑ g : BeamGainPair, beamGainProb (π / 6) g * beamGainValue 10 (1 / 10) g) := by
            have hnn : 0 ≤ π / 10 * r ^ 2 := by positivity
            linarith [mul_le_mul_of_nonneg_left beamGain_weighted_sum_theta_pi6 hnn]
        _ = ∑ g : BeamGainPair,
              -(π / 10 * r ^ 2 * (beamGainProb (π / 6) g * beamGainValue 10 (1 / 10) g)) := by
            rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ _ := Finset.sum_le_sum fun g _ ↦ hterm g
    have hmul := mul_le_mul hexp_ge hLap_ge (Real.exp_pos (-(π / 10) * r ^ 2)).le
      (Real.exp_pos _).le
    rw [hdens_eq]
    have hdens_nn : 0 ≤ 20 * π * r * Real.exp (-10 * π * r ^ 2) := by positivity
    have hprod := mul_le_mul_of_nonneg_right hmul hdens_nn
    have hexp_comb : Real.exp (-(π / 10) * r ^ 2) * Real.exp (-10 * π * r ^ 2) =
        Real.exp (-(101 / 10 * π) * r ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hleft : (9 / 10 : ℝ) * Real.exp (-(π / 10) * r ^ 2) *
        (20 * π * r * Real.exp (-10 * π * r ^ 2)) =
        18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2) := by
      calc (9 / 10 : ℝ) * Real.exp (-(π / 10) * r ^ 2) *
            (20 * π * r * Real.exp (-10 * π * r ^ 2))
          = 18 * π * r * (Real.exp (-(π / 10) * r ^ 2) * Real.exp (-10 * π * r ^ 2)) := by ring
        _ = 18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2) := by rw [hexp_comb]
    linarith
  have hcont : Continuous fun r : ℝ ↦ (18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2) : ℝ) := by
    fun_prop
  have hlow_int := setIntegral_mono_on (hcont.continuousOn.integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) (hint_full.mono_set hsub) measurableSet_Ioc hpt
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ -(90 / 101 : ℝ) * Real.exp (-(101 / 10 * π) * x ^ 2))
        (18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2)) r := by
    intro r _
    have h1 := ((hasDerivAt_pow 2 r).const_mul (-(101 / 10 * π))).exp.const_mul (-(90 / 101 : ℝ))
    convert h1 using 1; norm_cast; ring
  have hftc : (∫ r in Ioc (0 : ℝ) 1, (18 * π * r * Real.exp (-(101 / 10 * π) * r ^ 2) : ℝ)) =
      (90 / 101 : ℝ) * (1 - Real.exp (-(101 / 10 * π))) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
    simp; ring
  have hexp3 : Real.exp (-(101 / 10 * π)) ≤ 1 / 8 := by
    have hpi : 3 ≤ π := Real.pi_gt_three.le
    have hexp_le : Real.exp (-(101 / 10 * π)) ≤ Real.exp (-3) :=
      Real.exp_le_exp.mpr (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he3 : (8 : ℝ) ≤ Real.exp 3 := by
      calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he1 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (-(101 / 10 * π)) ≤ Real.exp (-3) := hexp_le
      _ = 1 / Real.exp 3 := by rw [Real.exp_neg, inv_eq_one_div]
      _ ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) he3
  linarith

private theorem counterexample_mbsAccessCoverage_le (P_s_tr : ℝ) (hPs : 1 ≤ P_s_tr) :
    mbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100 (1 / 100) 1 ≤
      1 / 11 := by
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hnlos : mbsAccessSubCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100
      (1 / 100) 1 .nlos = 0 := by
    simp [mbsAccessSubCoverage_def, tierAssocSubDensity_def, linkStateProb_nlos]
  rw [mbsAccessCoverage_def]
  have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [hK, Finset.sum_insert (by decide), Finset.sum_singleton, hnlos, add_zero]
  have hPs0 : 0 < P_s_tr := by linarith
  simp only [mbsAccessSubCoverage_def, not_le.mpr (by norm_num : (0 : ℝ) < 10),
    not_le.mpr (by norm_num : (0 : ℝ) < 100), not_le.mpr (by norm_num : (0 : ℝ) < 4),
    not_le.mpr one_pos, not_lt.mpr hPs0.le, not_lt.mpr (by norm_num : (0 : ℝ) ≤ 10000),
    or_self, ↓reduceIte, tierPathParams_los]
  have hint :
      IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        mbsAccessLaplace 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100 1 .los r *
        tierAssocSubDensity 1 10 0 (P_s_tr * 10000) (1 * 1) 1 4 1 4 .mbs .los r) (Ioi 0) := by
    simpa only [tierPathParams_los] using
      integrableOn_mbsAccessSubCoverageIntegrand (lam_s := 1) (lam_m := 10) (β := 0) (θ := π / 6)
        (M := 10) (m := 1 / 10) (A_L := 1) (α_L := 4) (A_NL := 1) (α_NL := 4) (P_s_tr := P_s_tr)
        (P_m_tr := 1) (B_s := 10000) (B_m := 1) (G_m := 100) (N₀ := 1 / 100) (γ := 1) one_pos.le
        (by norm_num) le_rfl (by positivity) hθ2π (by norm_num) (by norm_num) one_pos (by norm_num)
        one_pos (by norm_num) hPs0.le one_pos (by norm_num) one_pos (by norm_num) (by norm_num)
        zero_le_one .los
  have hmaj_int : IntegrableOn (fun r : ℝ ↦ (20 * π : ℝ) * (r ^ (1 : ℝ) *
      Real.exp (-(110 * π) * r ^ (2 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) two_pos
      (by positivity : (0 : ℝ) < 110 * π)).const_mul (20 * π)
  have hpt (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        mbsAccessLaplace 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100 1 .los r *
        tierAssocSubDensity 1 10 0 (P_s_tr * 10000) (1 * 1) 1 4 1 4 .mbs .los r ≤
      (20 * π : ℝ) * (r ^ (1 : ℝ) * Real.exp (-(110 * π) * r ^ (2 : ℝ))) := by
    have hr0 : 0 < r := hr
    have hexp1 : Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sinrLaplaceArg_nonneg (α_k := 4) zero_le_one one_pos one_pos (by norm_num) one_pos
          hr0.le))
        (by norm_num))
    have hLap1 := twoTierAccessLaplace_le_one (lam_s := 1) (lam_m := 10) (β := 0) (θ := π / 6)
      (M := 10) (m := 1 / 10) (A_L := 1) (α_L := 4) (A_NL := 1) (α_NL := 4)
      (P_s_tr := P_s_tr) (P_m_tr := 1) (B_s := 10000) (B_m := 1) (G_serv := 100) (γ := 1)
      one_pos.le (by norm_num) le_rfl (by positivity) hθ2π (by norm_num) (by norm_num) one_pos
      one_pos hPs0.le one_pos.le (by norm_num) one_pos.le (by norm_num) zero_le_one hr0.le
      .mbs .los ⟨one_pos, one_pos⟩
    have hdens_nn := tierAssocSubDensity_nonneg (lam_s := 1) (lam_m := 10) (β := 0)
      (w_s := P_s_tr * 10000) (w_m := 1 * 1) (A_L := 1) (α_L := 4) (A_NL := 1) (α_NL := 4)
      .mbs .los (by norm_num) le_rfl hr0.le
    have hR_m : associationExclusionRadius 1 1 4 1 1 4 r = r :=
      associationExclusionRadius_self (α := 4) one_pos one_pos (by norm_num) r
    have hR_ms_ge : 10 * r ≤ associationExclusionRadius 1 1 4 (P_s_tr * 10000) 1 4 r := by
      rw [associationExclusionRadius_def, div_self (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]
      have hbase : (10 : ℝ) ≤ (P_s_tr * 10000 * 1 / (1 * 1)) ^ (1 / (4 : ℝ)) := by
        rw [show (10 : ℝ) = ((10 : ℝ) ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) by
          rw [← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_right hbase hr0.le
    have hV_los (R : ℝ) : thinnedStateVoidIntegral 0 .los R = R ^ 2 / 2 := by
      simp only [thinnedStateVoidIntegral_def, linkStateProb_los, neg_zero, zero_mul, Real.exp_zero,
        mul_one, integral_id]
      ring
    have hV_nlos (R : ℝ) : thinnedStateVoidIntegral 0 .nlos R = 0 := by
      simp [thinnedStateVoidIntegral_def, linkStateProb_nlos]
    have hdens_le :
        tierAssocSubDensity 1 10 0 (P_s_tr * 10000) (1 * 1) 1 4 1 4 .mbs .los r ≤
          (20 * π : ℝ) * (r ^ (1 : ℝ) * Real.exp (-(110 * π) * r ^ (2 : ℝ))) := by
      have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
      have hK : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
      rw [tierAssocSubDensity_def, hT, Finset.prod_insert (by decide), Finset.prod_singleton,
        hK, Finset.prod_insert (by decide), Finset.prod_singleton,
        Finset.prod_insert (by decide), Finset.prod_singleton]
      simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
        tierPathParams_los, tierPathParams_nlos, hR_m, linkStateProb_los, thinnedStateVoidProb_def,
        hV_los, hV_nlos, zero_mul, mul_zero, neg_zero, Real.exp_zero, mul_one]
      have hR_sq : 100 * r ^ 2 ≤
          (associationExclusionRadius 1 1 4 (P_s_tr * 10000) 1 4 r) ^ 2 := by
        nlinarith [hR_ms_ge]
      have hexp_sbs : Real.exp (-2 * π *
            ((associationExclusionRadius 1 1 4 (P_s_tr * 10000) 1 4 r) ^ 2 / 2)) ≤
          Real.exp (-100 * π * r ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hR_sq])
      have hexp_mbs : Real.exp (-2 * π * 10 * (r ^ 2 / 2)) = Real.exp (-10 * π * r ^ 2) := by
        congr 1; ring
      rw [hexp_mbs, Real.rpow_one, Real.rpow_two]
      have hcomb : Real.exp (-100 * π * r ^ 2) * Real.exp (-10 * π * r ^ 2) =
          Real.exp (-(110 * π) * r ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfac := mul_le_mul_of_nonneg_right hexp_sbs (Real.exp_pos (-10 * π * r ^ 2)).le
      rw [hcomb] at hfac
      have hmul2 : 2 * π * 10 * r * (Real.exp (-2 * π *
            ((associationExclusionRadius 1 1 4 (P_s_tr * 10000) 1 4 r) ^ 2 / 2)) *
            Real.exp (-10 * π * r ^ 2)) ≤
          (20 * π * r) * Real.exp (-(110 * π) * r ^ 2) := by
        calc _ = (20 * π * r) * _ := by ring
          _ ≤ (20 * π * r) * Real.exp (-(110 * π) * r ^ 2) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
      linarith
    have hLap1' : mbsAccessLaplace 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4
        P_s_tr 1 10000 1 100 1 .los r ≤ 1 := by
      simpa only [mbsAccessLaplace_def, tierPathParams_los] using hLap1
    have hprod : Real.exp (-sinrLaplaceArg 1 1 1 100 1 4 r * (1 / 100)) *
        mbsAccessLaplace 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100 1 .los r *
        tierAssocSubDensity 1 10 0 (P_s_tr * 10000) (1 * 1) 1 4 1 4 .mbs .los r ≤
        tierAssocSubDensity 1 10 0 (P_s_tr * 10000) (1 * 1) 1 4 1 4 .mbs .los r :=
      (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le hLap1').trans
        hexp1) hdens_nn).trans_eq (one_mul _)
    exact hprod.trans hdens_le
  have hmono := setIntegral_mono_on hint hmaj_int measurableSet_Ioi hpt
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num)
    (by positivity : (0 : ℝ) < 110 * π)] at hmono
  have heval : 20 * π * ((1 / 2 : ℝ) * (110 * π) ^ (-(1 + 1 : ℝ) / 2) *
      Real.Gamma ((1 + 1 : ℝ) / 2)) = 1 / 11 := by
    rw [show (-(1 + 1 : ℝ) / 2) = -1 by norm_num, show ((1 + 1 : ℝ) / 2) = 1 by norm_num,
      Real.rpow_neg_one, Real.Gamma_one]
    field_simp [Real.pi_ne_zero]; ring
  linarith

/-- Explicit counterexample showing that under the exact coupled SINR model (`P_m^{cov}(P_s_tr) :=
mbsAccessCoverage ... P_s_tr ...`), Proposition 3's full-budget necessity fails: `(0, 1, 0)` is
strictly inside the power budget (`bsTotalPower = 0 < 2`), yet strictly outperforms every
full-budget feasible `(C, η, P_s_tr)` (`bsTotalPower = 2`), so no full-budget feasible point can
maximize the coupled SINR objective. -/
theorem coupledSinr_proposition3_counterexample :
    let coupledApt (z : ℕ × ℝ × ℝ) : ℝ :=
      hetNetApt 2 1 1 10 1 1
        (backhaulCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1)
        (mbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 z.2.2 1 10000 1 100 (1 / 100) 1)
        (fun P_s_tr ↦
          sbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100 (1 / 100) 1)
        z.2.1 z.1 z.2.2
    FeasibleJointDecision 1 0 1 1 2 1 (0, 1, 0) ∧
      bsTotalPower 1 0 0 1 1 0 < 2 ∧
      (∀ z : ℕ × ℝ × ℝ, FeasibleJointDecision 1 0 1 1 2 1 z →
        bsTotalPower 1 z.2.2 0 1 1 z.1 = 2 → coupledApt z < coupledApt (0, 1, 0)) ∧
      ¬ ∃ x_opt : ℕ × ℝ × ℝ,
        FeasibleJointDecision 1 0 1 1 2 1 x_opt ∧
        IsMaxOn coupledApt {z | FeasibleJointDecision 1 0 1 1 2 1 z} x_opt ∧
        bsTotalPower 1 x_opt.2.2 0 1 1 x_opt.1 = 2 := by
  intro coupledApt
  have hθ2π : π / 6 ≤ 2 * π := by linarith [Real.pi_pos]
  have hfeas0 : FeasibleJointDecision 1 0 1 1 2 1 (0, 1, 0) := by
    simp only [feasibleJointDecision_iff, bsTotalPower_apply, mem_Icc]; norm_num
  have hlog2 : Real.logb 2 (1 + (1 : ℝ)) = 1 := by norm_num [Real.logb_self_eq_one]
  have hval0 :
      coupledApt (0, 1, 0) =
        10 * backhaulCoverage 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 1 1 100 (1 / 100) 1 := by
    dsimp only [coupledApt]
    rw [mbsAccessCoverage_zero_sbsPower_eq_backhaulCoverage one_pos (by norm_num) one_pos,
      hetNetApt_eq_min_branches]
    simp only [aptBackhaulBranch_def, aptBackhaulBranchWithHitRatio_def, aptAccessBranch_def,
      aptCoeffA1_apply, aptCoeffA2_apply, aptCoeffA3_apply, cacheHitRatio_zero, hlog2,
      sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ le_rfl]
    norm_num
  have hgt5 : 5 < coupledApt (0, 1, 0) := by
    rw [hval0]; linarith [counterexample_backhaulCoverage_gt]
  have hdom : ∀ z : ℕ × ℝ × ℝ, FeasibleJointDecision 1 0 1 1 2 1 z →
      bsTotalPower 1 z.2.2 0 1 1 z.1 = 2 → coupledApt z < coupledApt (0, 1, 0) := by
    rintro ⟨C, η, P_s_tr⟩ hfeas hfull
    rw [feasibleJointDecision_iff] at hfeas
    rcases hfeas with ⟨_, hPtr0, hC, hη⟩
    dsimp only at hPtr0 hC hη hfull
    rw [bsTotalPower_apply] at hfull
    have hC1 : (C : ℝ) ≤ 1 := by exact_mod_cast hC
    have hPtr1 : 1 ≤ P_s_tr := by linarith
    have hPs_le : sbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100
        (1 / 100) 1 ≤ 1 :=
      sbsAccessCoverage_le_one one_pos.le (by norm_num) le_rfl (by positivity) hθ2π (by norm_num)
        (by norm_num) one_pos (by norm_num) one_pos (by norm_num) one_pos.le (by norm_num)
        one_pos.le (by norm_num) (by norm_num) zero_le_one
    have hPs_nn : 0 ≤ sbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4 P_s_tr 1 10000 1 100
        (1 / 100) 1 :=
      sbsAccessCoverage_nonneg one_pos.le le_rfl
    have hPm_le := counterexample_mbsAccessCoverage_le P_s_tr hPtr1
    have hPm_nn := mbsAccessCoverage_nonneg (lam_s := 1) (lam_m := 10) (β := 0) (θ := π / 6)
      (M := 10) (m := 1 / 10) (A_L := 1) (α_L := 4) (A_NL := 1) (α_NL := 4) (P_s_tr := P_s_tr)
      (P_m_tr := 1) (B_s := 10000) (B_m := 1) (G_m := 100) (N₀ := 1 / 100) (γ := 1)
      (by norm_num) le_rfl
    have hapt_le : coupledApt (C, η, P_s_tr) ≤ 21 / 11 := by
      dsimp only [coupledApt]
      rw [hetNetApt_eq_min_branches]
      refine (min_le_right _ _).trans ?_
      simp only [aptAccessBranch_def, aptCoeffA2_apply, aptCoeffA3_apply, hlog2]
      have h1 : 1 * 1 * 1 * η * sbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4
          P_s_tr 1 10000 1 100 (1 / 100) 1 ≤ 1 := by
        nlinarith [hη.1, hη.2, hPs_le, hPs_nn]
      have h2 : 10 * 1 * 1 * η * mbsAccessCoverage 1 10 0 (π / 6) 10 (1 / 10) 1 4 1 4
          P_s_tr 1 10000 1 100 (1 / 100) 1 ≤ 10 / 11 := by
        nlinarith [hη.1, hη.2, hPm_le, hPm_nn]
      linarith
    linarith
  refine ⟨hfeas0, by simp [bsTotalPower_apply], hdom, ?_⟩
  rintro ⟨x_opt, hx_feas, hx_max, hx_full⟩
  have h1 := hdom x_opt hx_feas hx_full
  have h2 : coupledApt (0, 1, 0) ≤ coupledApt x_opt := hx_max hfeas0
  linarith

end Papers.arxiv_2201_01037
