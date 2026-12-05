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

public import Papers.arxiv_2201_01037.SinrLaplace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Sub
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Two-Tier and Backhaul SINR Coverage Integrals

Formalizes the analytical interference Laplace transforms and SINR coverage integrals of
Proposition 1 and Appendix C of Chenwu Zhang, Hancheng Lu, and Zhuojia Gu, *Analysis and
Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms. Point-process derivations via
Campbell–Slivnyak–Mecke appear in `SinrCoveragePointProcess`, Remark 3 monotonicity in
`SinrMonotonicity`, and the Eq. (27) backhaul exponent counterexample in `BackhaulErrata`.

## Main declarations

* `Papers.«arxiv-2201.01037».sinrLaplaceArg`, `Papers.«arxiv-2201.01037».twoTierAccessLaplace`,
  `Papers.«arxiv-2201.01037».sbsAccessLaplace`, `Papers.«arxiv-2201.01037».mbsAccessLaplace`,
  `Papers.«arxiv-2201.01037».backhaulLaplace`,
  `Papers.«arxiv-2201.01037».sbsAccessLaplace_los_eq_eq16`: Laplace transform of two-tier and
  wireless-backhaul interference, and exact equivalence with the printed Proposition 1 LOS SBS
  Laplace transform.
* `Papers.«arxiv-2201.01037».sbsAccessSubCoverage`, `Papers.«arxiv-2201.01037».sbsAccessCoverage`,
  `Papers.«arxiv-2201.01037».mbsAccessSubCoverage`, `Papers.«arxiv-2201.01037».mbsAccessCoverage`,
  `Papers.«arxiv-2201.01037».backhaulSubCoverage`, `Papers.«arxiv-2201.01037».backhaulCoverage`:
  downlink SBS access, MBS access, and wireless backhaul SINR coverage integrals, integrability,
  `[0, 1)` bounds, and strict positivity.
* `Papers.«arxiv-2201.01037».backhaulLaplace_eq_twoTierAccessLaplace`,
  `Papers.«arxiv-2201.01037».backhaulCoverage_eq_mbsAccessCoverage`: exact specialization of
  inter-MBS backhaul coverage as zero-SBS-density MBS access coverage.

## Source correspondence

* Section III-C, Proposition 1 & Appendix C (`Alter_APT1211revise.tex:662-742, 1388-1443`,
  `\label{ProUserSINRCoverageProbability}`, `\label{UserSBSSINRCoverageProbability}`,
  `\label{UserMBSSINRCoverageProbability}`, `\label{BHSINRCoverageProbability}`). Note that
  Eq. (27) (`Alter_APT1211revise.tex:732`, `\label{BHSINRCoverageProbabilityLoS}`) prints
  `\mathcal{L}_{I_{bh}}^i(γ r^{-α_i})` instead of `\mathcal{L}_{I_{bh}}^i(γ r^{α_i})`
  (Appendix C lines 1437–1441 use `r^{α_L}`, `r^{α_{NL}}`); here `backhaulLaplace` uses the
  corrected `r^{α_k}` exponent, and the Table-II counterexample to the negative-exponent form is
  formalized in `BackhaulErrata`.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Analytical Laplace Transforms and SINR Coverage Probabilities -/

/-- Laplace evaluation argument `s_0 = γ * r ^ α_k / (P_serv * B_serv * G_serv * A_k)` for
Rayleigh-fading SINR conditioning at serving distance `r`. -/
noncomputable def sinrLaplaceArg (γ P_serv B_serv G_serv A_k α_k r : ℝ) : ℝ :=
  (γ * r ^ α_k) / (P_serv * B_serv * G_serv * A_k)

theorem sinrLaplaceArg_def (γ P_serv B_serv G_serv A_k α_k r : ℝ) :
    sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r =
      (γ * r ^ α_k) / (P_serv * B_serv * G_serv * A_k) := by rfl

theorem sinrLaplaceArg_nonneg {γ P_serv B_serv G_serv A_k α_k r : ℝ}
    (hγ : 0 ≤ γ) (hP : 0 < P_serv) (hB : 0 < B_serv) (hG : 0 < G_serv) (hA : 0 < A_k)
    (hr : 0 ≤ r) :
    0 ≤ sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r := by
  rw [sinrLaplaceArg_def]
  exact div_nonneg (mul_nonneg hγ (Real.rpow_nonneg hr _)) (by positivity)

theorem sinrLaplaceArg_pos {γ P_serv B_serv G_serv A_k α_k r : ℝ}
    (hγ : 0 < γ) (hP : 0 < P_serv) (hB : 0 < B_serv) (hG : 0 < G_serv) (hA : 0 < A_k)
    (hr : 0 < r) :
    0 < sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r := by
  rw [sinrLaplaceArg_def]
  exact div_pos (mul_pos hγ (Real.rpow_pos_of_pos hr _)) (by positivity)

theorem sinrLaplaceArg_strictAntiOn_power {γ B_serv G_serv A_k α_k r : ℝ}
    (hγ : 0 < γ) (hB : 0 < B_serv) (hG : 0 < G_serv) (hA : 0 < A_k) (hr : 0 < r) :
    StrictAntiOn (fun P_serv ↦ sinrLaplaceArg γ P_serv B_serv G_serv A_k α_k r) (Ioi 0) := by
  intro P₁ hP₁ P₂ _ hlt
  dsimp only
  simp only [sinrLaplaceArg_def]
  have hp1 : 0 < P₁ := hP₁
  have hnum : 0 < γ * r ^ α_k := mul_pos hγ (Real.rpow_pos_of_pos hr _)
  exact div_lt_div_of_pos_left hnum (by positivity) (by nlinarith [mul_pos (mul_pos hB hG) hA])

/-- Combined two-tier exterior shot-noise Laplace transform `L_{I_{s,m}}^k` (when `t = .sbs`) or
`L_{I'_{s,m}}^k` (when `t = .mbs`) at serving distance `r`. -/
noncomputable def twoTierAccessLaplace
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) : ℝ :=
  let wt := tierWeight (P_s_tr * B_s) (P_m_tr * B_m)
  let pp := tierPathParams A_L α_L A_NL α_NL
  let s₀ := sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t)
    G_serv (pp k).1 (pp k).2 r
  ∏ t' : NetworkTier,
    tierExteriorShotNoiseLaplace (tierDensity lam_s lam_m t') β θ M m A_L α_L A_NL α_NL
      (wt t')
      (associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt t') A_L α_L r)
      (associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt t') A_NL α_NL r) s₀

theorem twoTierAccessLaplace_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) :
    twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ t
        k r =
      let wt := tierWeight (P_s_tr * B_s) (P_m_tr * B_m)
      let pp := tierPathParams A_L α_L A_NL α_NL
      let s₀ := sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t)
        G_serv (pp k).1 (pp k).2 r
      ∏ t' : NetworkTier,
        tierExteriorShotNoiseLaplace (tierDensity lam_s lam_m t') β θ M m A_L α_L A_NL α_NL
          (wt t')
          (associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt t') A_L α_L r)
          (associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt t') A_NL α_NL r) s₀ := by
  rfl

/-- Two-tier interference Laplace transform `L_{I_{s,m}}^k` for SBS-associated user access. -/
noncomputable def sbsAccessLaplace
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ : ℝ)
    (k : LinkState) (r : ℝ) : ℝ :=
  twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .sbs k r

theorem sbsAccessLaplace_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ : ℝ)
    (k : LinkState) (r : ℝ) :
    sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r =
      twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ
        .sbs k r := by
  rfl

/-- Two-tier interference Laplace transform `L_{I'_{s,m}}^k` for MBS-associated user access. -/
noncomputable def mbsAccessLaplace
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) : ℝ :=
  twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ .mbs k r

theorem mbsAccessLaplace_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) :
    mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r =
      twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ
        .mbs k r := by
  rfl

/-- Inter-MBS backhaul interference Laplace transform `L_{I_{bh}}^k(γ r^{α_k})`. -/
noncomputable def backhaulLaplace
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) : ℝ :=
  let pp := tierPathParams A_L α_L A_NL α_NL
  tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
    (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r)
    (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r)
    (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (pp k).2 r)

theorem backhaulLaplace_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ : ℝ)
    (k : LinkState) (r : ℝ) :
    backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r =
      let pp := tierPathParams A_L α_L A_NL α_NL
      tierExteriorShotNoiseLaplace lam_m β θ M m A_L α_L A_NL α_NL (P_m_tr * B_m)
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_L α_L r)
        (associationExclusionRadius 1 (pp k).1 (pp k).2 1 A_NL α_NL r)
        (sinrLaplaceArg γ P_m_tr B_m G_m (pp k).1 (pp k).2 r) := by
  rfl

theorem backhaulLaplace_eq_twoTierAccessLaplace
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ r : ℝ}
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (k : LinkState) :
    backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r =
      twoTierAccessLaplace 0 lam_m β θ M m A_L α_L A_NL α_NL 1 P_m_tr 1 B_m G_m γ .mbs k r := by
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hwb : 0 < P_m_tr * B_m := mul_pos hPm hBm
  have hrad (A_j α_j : ℝ) :
      associationExclusionRadius (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 (P_m_tr * B_m) A_j α_j r =
        associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 1 A_j α_j r := by
    simp only [associationExclusionRadius_def]
    congr 2; field_simp [hwb.ne']
  rw [backhaulLaplace_def, twoTierAccessLaplace_def]
  dsimp only
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs,
    tierExteriorShotNoiseLaplace_zero_lam, one_mul, hrad A_L α_L, hrad A_NL α_NL]

theorem backhaulLaplace_eq_mbsAccessLaplace
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ r : ℝ}
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (P_s_tr B_s : ℝ) (k : LinkState) :
    backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r =
      mbsAccessLaplace 0 lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r := by
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hwb : 0 < P_m_tr * B_m := mul_pos hPm hBm
  have hrad (A_j α_j : ℝ) :
      associationExclusionRadius (P_m_tr * B_m) (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 (P_m_tr * B_m) A_j α_j r =
        associationExclusionRadius 1 (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 1 A_j α_j r := by
    simp only [associationExclusionRadius_def]
    congr 2; field_simp [hwb.ne']
  rw [backhaulLaplace_def, mbsAccessLaplace_def, twoTierAccessLaplace_def]
  dsimp only
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_mbs,
    tierExteriorShotNoiseLaplace_zero_lam, one_mul, hrad A_L α_L, hrad A_NL α_NL]

/-- Exact algebraic equivalence between `sbsAccessLaplace ... .los r` and printed eq. (16)
(`Alter_APT1211revise.tex:678-684`), matching the 4-factor `1 / (1 + ...)` integrand form and the
threshold factors `d_1 = (P_s_tr * B_s) / (P_m_tr * B_m)` and
`d_2 = (P_s_tr * B_s * A_L) / (P_m_tr * B_m * A_NL)`. -/
theorem sbsAccessLaplace_los_eq_eq16
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ r : ℝ}
    (hPs : 0 < P_s_tr) (hPm : 0 < P_m_tr) (hBs : 0 < B_s) (hBm : 0 < B_m) (hGs : 0 < G_s)
    (hM : 0 < M) (hm : 0 < m) (hAL : 0 < A_L) (hANL : 0 < A_NL) (hαL : α_L ≠ 0)
    (hγ : 0 < γ) (hr : 0 < r) :
    let d₁ := (P_s_tr * B_s) / (P_m_tr * B_m)
    let d₂ := (P_s_tr * B_s * A_L) / (P_m_tr * B_m * A_NL)
    let num := P_s_tr * B_s * G_s * A_L * r ^ (-α_L)
    sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .los r =
      (∏ g : BeamGainPair, Real.exp (-2 * π * lam_s * beamGainProb θ g *
          ((∫ u in Ioi r, linkStateProb β .los u * u /
              (1 + num / (γ * P_s_tr * B_s * beamGainValue M m g * A_L * u ^ (-α_L)))) +
           ∫ u in Ioi ((A_L / A_NL) ^ (-1 / α_NL) * r ^ (α_L / α_NL)),
              linkStateProb β .nlos u * u /
              (1 + num / (γ * P_s_tr * B_s * beamGainValue M m g * A_NL * u ^ (-α_NL)))))) *
      (∏ g : BeamGainPair, Real.exp (-2 * π * lam_m * beamGainProb θ g *
          ((∫ u in Ioi (d₁ ^ (-1 / α_L) * r), linkStateProb β .los u * u /
              (1 + num / (γ * P_m_tr * B_m * beamGainValue M m g * A_L * u ^ (-α_L)))) +
           ∫ u in Ioi (d₂ ^ (-1 / α_NL) * r ^ (α_L / α_NL)), linkStateProb β .nlos u * u /
              (1 + num / (γ * P_m_tr * B_m * beamGainValue M m g * A_NL * u ^ (-α_NL)))))) := by
  intro d₁ d₂ num
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  have hws : 0 < P_s_tr * B_s := mul_pos hPs hBs
  have hwm : 0 < P_m_tr * B_m := mul_pos hPm hBm
  have hs₀ : 0 < sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r :=
    sinrLaplaceArg_pos hγ hPs hBs hGs hAL hr
  have hRatio (w_int : ℝ) (hw : 0 < w_int) (G A_j α_j : ℝ) (hG : 0 < G) (hA : 0 < A_j)
      (j : LinkState) {R : ℝ} (hR : 0 < R) :
      (∫ u in Ioi R,
          exteriorLaplaceIntegrand (sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r)
            w_int G A_j α_j β j u) =
        ∫ u in Ioi R, linkStateProb β j u * u /
          (1 + num / (γ * w_int * G * A_j * u ^ (-α_j))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : R < u) ↦ ?_
    have hu0 : 0 < u := hR.trans hu
    rw [exteriorLaplaceIntegrand_eq_paper_ratio hs₀ hw hG hA hu0 j]
    congr 2
    rw [sinrLaplaceArg_def]
    dsimp only [num]
    rw [Real.rpow_neg hu0.le, Real.rpow_neg hr.le]
    field_simp [hPs.ne', hBs.ne', hGs.ne', hAL.ne', hγ.ne', hw.ne', hG.ne', hA.ne',
      (Real.rpow_pos_of_pos hr α_L).ne', (Real.rpow_pos_of_pos hu0 α_j).ne']
  have hR_sL : associationExclusionRadius (P_s_tr * B_s) A_L α_L (P_s_tr * B_s) A_L α_L r = r :=
    associationExclusionRadius_self hws hAL hαL r
  have hR_sNL : associationExclusionRadius (P_s_tr * B_s) A_L α_L (P_s_tr * B_s) A_NL α_NL r =
      (A_L / A_NL) ^ (-1 / α_NL) * r ^ (α_L / α_NL) := by
    rw [associationExclusionRadius_def]
    congr 1
    rw [show (P_s_tr * B_s * A_NL) / (P_s_tr * B_s * A_L) = (A_L / A_NL)⁻¹ by
      field_simp [hws.ne', hAL.ne', hANL.ne'],
      Real.inv_rpow (div_pos hAL hANL).le, ← Real.rpow_neg (div_pos hAL hANL).le, neg_div]
  have hR_mL : associationExclusionRadius (P_s_tr * B_s) A_L α_L (P_m_tr * B_m) A_L α_L r =
      d₁ ^ (-1 / α_L) * r := by
    rw [associationExclusionRadius_def, div_self hαL, Real.rpow_one]
    congr 1
    rw [show (P_m_tr * B_m * A_L) / (P_s_tr * B_s * A_L) = d₁⁻¹ by
      dsimp only [d₁]; field_simp [hws.ne', hwm.ne', hAL.ne'],
      Real.inv_rpow (div_pos hws hwm).le, ← Real.rpow_neg (div_pos hws hwm).le, neg_div]
  have hR_mNL : associationExclusionRadius (P_s_tr * B_s) A_L α_L (P_m_tr * B_m) A_NL α_NL r =
      d₂ ^ (-1 / α_NL) * r ^ (α_L / α_NL) := by
    rw [associationExclusionRadius_def]
    congr 1
    rw [show (P_m_tr * B_m * A_NL) / (P_s_tr * B_s * A_L) = d₂⁻¹ by
      dsimp only [d₂]; field_simp [hws.ne', hwm.ne', hAL.ne', hANL.ne'],
      Real.inv_rpow (div_pos (mul_pos hws hAL) (mul_pos hwm hANL)).le,
      ← Real.rpow_neg (div_pos (mul_pos hws hAL) (mul_pos hwm hANL)).le, neg_div]
  have hR_sNL_pos : 0 < (A_L / A_NL) ^ (-1 / α_NL) * r ^ (α_L / α_NL) := by positivity
  have hR_mL_pos : 0 < d₁ ^ (-1 / α_L) * r := by positivity
  have hR_mNL_pos : 0 < d₂ ^ (-1 / α_NL) * r ^ (α_L / α_NL) := by positivity
  rw [sbsAccessLaplace_def, twoTierAccessLaplace_def]
  dsimp only
  rw [hT, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs, tierPathParams_los,
    tierExteriorShotNoiseLaplace_def, hR_sL, hR_sNL, hR_mL, hR_mNL]
  congr 1
  · refine Finset.prod_congr rfl fun g _ ↦ ?_
    have hG := beamGainValue_pos hM hm g
    rw [hRatio (P_s_tr * B_s) hws (beamGainValue M m g) A_L α_L hG hAL .los hr,
      hRatio (P_s_tr * B_s) hws (beamGainValue M m g) A_NL α_NL hG hANL .nlos hR_sNL_pos]
    congr 2; congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; congr 2; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; congr 2; ring
  · refine Finset.prod_congr rfl fun g _ ↦ ?_
    have hG := beamGainValue_pos hM hm g
    rw [hRatio (P_m_tr * B_m) hwm (beamGainValue M m g) A_L α_L hG hAL .los hR_mL_pos,
      hRatio (P_m_tr * B_m) hwm (beamGainValue M m g) A_NL α_NL hG hANL .nlos hR_mNL_pos]
    congr 2; congr 1
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; congr 2; ring
    · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; congr 2; ring

theorem twoTierAccessLaplace_pos
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) :
    0 < twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ
      t k r :=
  Finset.prod_pos fun _ _ ↦ tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _

theorem twoTierAccessLaplace_le_one
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ r : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 < A_NL)
    (hPs : 0 ≤ P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 ≤ B_m) (hG : 0 < G_serv)
    (hγ : 0 ≤ γ) (hr : 0 ≤ r) (t : NetworkTier) (k : LinkState)
    (ht : match t with | .sbs => 0 < P_s_tr ∧ 0 < B_s | .mbs => 0 < P_m_tr ∧ 0 < B_m) :
    twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ t k
        r ≤ 1 := by
  rw [twoTierAccessLaplace_def]
  refine Finset.prod_le_one₀ (fun _ _ ↦ (tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _
    _).le) fun t' _ ↦ ?_
  have hlam : 0 ≤ tierDensity lam_s lam_m t' := by cases t' <;> simpa
  have hwt : 0 ≤ tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t' := by
    cases t' <;> simp only [tierWeight_sbs, tierWeight_mbs] <;> positivity
  have hwts : 0 ≤ tierWeight (P_s_tr * B_s) (P_m_tr * B_m) t := by
    cases t <;> simp only [tierWeight_sbs, tierWeight_mbs] <;> positivity
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by cases k <;> simpa
  have hPt : 0 < tierDensity P_s_tr P_m_tr t := by cases t <;> simpa using ht.1
  have hBt : 0 < tierWeight B_s B_m t := by cases t <;> simpa using ht.2
  exact tierExteriorShotNoiseLaplace_le_one hlam hβ hθ0 hθ2π hM hm hAL.le hANL.le
    (associationExclusionRadius_nonneg hwts hAk.le hwt hAL.le hr)
    (associationExclusionRadius_nonneg hwts hAk.le hwt hANL.le hr)
    hwt (sinrLaplaceArg_nonneg hγ hPt hBt hG hAk hr)

theorem backhaulLaplace_pos
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ : ℝ) (k : LinkState) (r : ℝ) :
    0 < backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r :=
  tierExteriorShotNoiseLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _

theorem backhaulLaplace_le_one
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ r : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hANL : 0 < A_NL)
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (hG : 0 < G_m) (hγ : 0 ≤ γ) (hr : 0 ≤ r)
    (k : LinkState) :
    backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r ≤ 1 := by
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by cases k <;> simpa
  exact tierExteriorShotNoiseLaplace_le_one hlamm hβ hθ0 hθ2π hM hm hAL.le hANL.le
    (associationExclusionRadius_nonneg zero_le_one hAk.le zero_le_one hAL.le hr)
    (associationExclusionRadius_nonneg zero_le_one hAk.le zero_le_one hANL.le hr)
    (mul_nonneg hPm.le hBm.le) (sinrLaplaceArg_nonneg hγ hPm hBm hG hAk hr)

/-- Conditional downlink SBS-access SINR coverage contribution `P_{s,k}^{cov}(γ)` on link state
`k ∈ {LOS, NLOS}`, guarded to `0` off the valid physical parameter domain. -/
noncomputable def sbsAccessSubCoverage
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ)
    (k : LinkState) : ℝ :=
  if lam_s ≤ 0 ∨ P_s_tr ≤ 0 ∨ B_s ≤ 0 ∨ G_s ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
      A_NL ≤ 0 ∨ α_NL ≤ 0 ∨ P_m_tr < 0 ∨ B_m < 0 then 0 else
    ∫ r in Ioi (0 : ℝ),
      Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .sbs k r

theorem sbsAccessSubCoverage_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ)
    (k : LinkState) :
    sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ k =
      if lam_s ≤ 0 ∨ P_s_tr ≤ 0 ∨ B_s ≤ 0 ∨ G_s ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
          A_NL ≤ 0 ∨ α_NL ≤ 0 ∨ P_m_tr < 0 ∨ B_m < 0 then 0 else
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r *
              N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs k r := by
  rfl

/-- Total downlink SBS-access SINR coverage probability
`P_s^{cov}(γ) = P_{s,L}^{cov} + P_{s,NL}^{cov}`. -/
noncomputable def sbsAccessCoverage
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ) : ℝ :=
  ∑ k : LinkState,
    sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ k

theorem sbsAccessCoverage_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ) :
    sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ =
      ∑ k : LinkState,
        sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ
          k := by
  rfl

theorem sbsAccessCoverage_zero_power
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL : ℝ) {P_s_tr : ℝ}
    (P_m_tr B_s B_m G_s N₀ γ : ℝ) (hP : P_s_tr ≤ 0) :
    sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ = 0 := by
  simp [sbsAccessCoverage_def, sbsAccessSubCoverage_def, hP]

/-- Conditional downlink MBS-access SINR coverage contribution `P_{m,k}^{cov}(γ)` on link state
`k ∈ {LOS, NLOS}`, guarded to `0` off the valid physical parameter domain. -/
noncomputable def mbsAccessSubCoverage
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ)
    (k : LinkState) : ℝ :=
  if lam_m ≤ 0 ∨ P_m_tr ≤ 0 ∨ B_m ≤ 0 ∨ G_m ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
      A_NL ≤ 0 ∨ α_NL ≤ 0 ∨ P_s_tr < 0 ∨ B_s < 0 then 0 else
    ∫ r in Ioi (0 : ℝ),
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .mbs k r

theorem mbsAccessSubCoverage_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ)
    (k : LinkState) :
    mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ k =
      if lam_m ≤ 0 ∨ P_m_tr ≤ 0 ∨ B_m ≤ 0 ∨ G_m ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
          A_NL ≤ 0 ∨ α_NL ≤ 0 ∨ P_s_tr < 0 ∨ B_s < 0 then 0 else
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r *
              N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .mbs k r := by
  rfl

/-- Total downlink MBS-access SINR coverage probability
`P_m^{cov}(γ) = P_{m,L}^{cov} + P_{m,NL}^{cov}`. -/
noncomputable def mbsAccessCoverage
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ) : ℝ :=
  ∑ k : LinkState,
    mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ k

theorem mbsAccessCoverage_def
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ) :
    mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ =
      ∑ k : LinkState,
        mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ
          k := by
  rfl

theorem mbsAccessCoverage_zero_power
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr : ℝ) {P_m_tr : ℝ}
    (B_s B_m G_m N₀ γ : ℝ) (hP : P_m_tr ≤ 0) :
    mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ = 0 := by
  simp [mbsAccessCoverage_def, mbsAccessSubCoverage_def, hP]

/-- Conditional wireless backhaul SINR coverage contribution `P_{bh,k}^{cov}(γ)` on link state
`k ∈ {LOS, NLOS}`, guarded to `0` off the valid physical parameter domain. -/
noncomputable def backhaulSubCoverage
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) (k : LinkState) : ℝ :=
  if lam_m ≤ 0 ∨ P_m_tr ≤ 0 ∨ B_m ≤ 0 ∨ G_m ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
      A_NL ≤ 0 ∨ α_NL ≤ 0 then 0 else
    ∫ r in Ioi (0 : ℝ),
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
      backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
      backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r

theorem backhaulSubCoverage_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) (k : LinkState) :
    backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k =
      if lam_m ≤ 0 ∨ P_m_tr ≤ 0 ∨ B_m ≤ 0 ∨ G_m ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨
          A_NL ≤ 0 ∨ α_NL ≤ 0 then 0 else
        ∫ r in Ioi (0 : ℝ),
          Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
            (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r *
              N₀) *
          backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
          backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
  rfl

/-- Total wireless backhaul SINR coverage probability
`P_{bh}^{cov}(γ) = P_{bh,L}^{cov} + P_{bh,NL}^{cov}`. -/
noncomputable def backhaulCoverage
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) : ℝ :=
  ∑ k : LinkState, backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k

theorem backhaulCoverage_def
    (lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ) :
    backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ =
      ∑ k : LinkState,
        backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k := by
  rfl

theorem backhaulCoverage_zero_power
    (lam_m β θ M m A_L α_L A_NL α_NL : ℝ) {P_m_tr : ℝ} (B_m G_m N₀ γ : ℝ) (hP : P_m_tr ≤ 0) :
    backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ = 0 := by
  simp [backhaulCoverage_def, backhaulSubCoverage_def, hP]

/-! ### 2. Measurability, Integrability, and Coverage Probability Bounds -/

private theorem tierAssocSubDensity_sbs_zero_wm
    {lam_s lam_m β w_s A_L α_L A_NL α_NL r : ℝ}
    (hαL : α_L ≠ 0) (hαNL : α_NL ≠ 0) (k : LinkState) :
    tierAssocSubDensity lam_s lam_m β w_s 0 A_L α_L A_NL α_NL .sbs k r =
      tierAssocSubDensity lam_s 0 β w_s 1 A_L α_L A_NL α_NL .sbs k r := by
  have hrad (k' : LinkState) :
      associationExclusionRadius w_s (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 0
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r =
        0 := by
    simp only [associationExclusionRadius_def, zero_mul, zero_div]
    have hαk' : (tierPathParams A_L α_L A_NL α_NL k').2 ≠ 0 := by
      cases k' <;> simp [tierPathParams_los, tierPathParams_nlos, hαL, hαNL]
    rw [Real.zero_rpow (one_div_ne_zero hαk'), zero_mul]
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  rw [tierAssocSubDensity_def, tierAssocSubDensity_def, hT, Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs]
  congr 2
  refine Finset.prod_congr rfl fun k' _ ↦ ?_
  rw [hrad k', thinnedStateVoidProb_zero_right, thinnedStateVoidProb_zero_left]

private theorem tierAssocSubDensity_mbs_zero_ws
    {lam_s lam_m β w_m A_L α_L A_NL α_NL r : ℝ}
    (hαL : α_L ≠ 0) (hαNL : α_NL ≠ 0) (k : LinkState) :
    tierAssocSubDensity lam_s lam_m β 0 w_m A_L α_L A_NL α_NL .mbs k r =
      tierAssocSubDensity 0 lam_m β 1 w_m A_L α_L A_NL α_NL .mbs k r := by
  have hrad (k' : LinkState) :
      associationExclusionRadius w_m (tierPathParams A_L α_L A_NL α_NL k).1
          (tierPathParams A_L α_L A_NL α_NL k).2 0
          (tierPathParams A_L α_L A_NL α_NL k').1 (tierPathParams A_L α_L A_NL α_NL k').2 r =
        0 := by
    simp only [associationExclusionRadius_def, zero_mul, zero_div]
    have hαk' : (tierPathParams A_L α_L A_NL α_NL k').2 ≠ 0 := by
      cases k' <;> simp [tierPathParams_los, tierPathParams_nlos, hαL, hαNL]
    rw [Real.zero_rpow (one_div_ne_zero hαk'), zero_mul]
  have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
  rw [tierAssocSubDensity_def, tierAssocSubDensity_def, hT, Finset.prod_insert (by decide),
    Finset.prod_singleton, Finset.prod_insert (by decide), Finset.prod_singleton]
  simp only [tierDensity_sbs, tierDensity_mbs, tierWeight_sbs, tierWeight_mbs]
  congr 1; congr 1
  refine Finset.prod_congr rfl fun k' _ ↦ ?_
  rw [hrad k', thinnedStateVoidProb_zero_right, thinnedStateVoidProb_zero_left]

private theorem tierAssocSubDensity_mbs_lam_s_zero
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

private theorem integrableOn_tierAssocSubDensity_sbs_nonneg
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hws : 0 < w_s) (hwm : 0 ≤ w_m)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (k : LinkState) :
    IntegrableOn (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL .sbs k) (Ioi 0) ∧
      (∑ k' : LinkState,
        ∫ r in Ioi (0 : ℝ), tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL .sbs k' r) ≤
        1 := by
  have hsub {ls lm ws wm : ℝ} (hls : 0 ≤ ls) (hlm : 0 ≤ lm) (hws' : 0 < ws) (hwm' : 0 < wm) :
      (∑ k' : LinkState,
        ∫ r in Ioi (0 : ℝ), tierAssocSubDensity ls lm β ws wm A_L α_L A_NL α_NL .sbs k' r) ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg hls hlm) with h0 | hpos
    · have hl0 : ls = 0 := by linarith
      have hm0 : lm = 0 := by linarith
      simp [hl0, hm0, tierAssocSubDensity_def]
    · have hsum := integral_tierAssocSubDensity_sum_eq_one hls hlm hpos hβ hws' hwm'
        hAL hαL hANL hαNL
      have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
      rw [hT, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
      have hm_nn : 0 ≤ ∑ k' : LinkState,
          ∫ r in Ioi (0 : ℝ), tierAssocSubDensity ls lm β ws wm A_L α_L A_NL α_NL .mbs k' r :=
        Finset.sum_nonneg fun k' _ ↦ setIntegral_nonneg measurableSet_Ioi fun r hr ↦
          tierAssocSubDensity_nonneg .mbs k' (by simpa) hβ hr.out.le
      linarith
  rcases eq_or_lt_of_le hwm with rfl | hwm_pos
  · have hfn : tierAssocSubDensity lam_s lam_m β w_s 0 A_L α_L A_NL α_NL .sbs k =
        tierAssocSubDensity lam_s 0 β w_s 1 A_L α_L A_NL α_NL .sbs k :=
      funext fun _ ↦ tierAssocSubDensity_sbs_zero_wm hαL.ne' hαNL.ne' k
    refine ⟨hfn ▸ integrableOn_tierAssocSubDensity hlams le_rfl hβ hws one_pos hAL hαL hANL hαNL
      .sbs k, ?_⟩
    simp_rw [tierAssocSubDensity_sbs_zero_wm hαL.ne' hαNL.ne']
    exact hsub hlams le_rfl hws one_pos
  · exact ⟨integrableOn_tierAssocSubDensity hlams hlamm hβ hws hwm_pos hAL hαL hANL hαNL .sbs k,
      hsub hlams hlamm hws hwm_pos⟩

private theorem integrableOn_tierAssocSubDensity_mbs_nonneg
    {lam_s lam_m β w_s w_m A_L α_L A_NL α_NL : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hws : 0 ≤ w_s) (hwm : 0 < w_m)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (k : LinkState) :
    IntegrableOn (tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL .mbs k) (Ioi 0) ∧
      (∑ k' : LinkState,
        ∫ r in Ioi (0 : ℝ), tierAssocSubDensity lam_s lam_m β w_s w_m A_L α_L A_NL α_NL .mbs k' r) ≤
        1 := by
  have hsub {ls lm ws wm : ℝ} (hls : 0 ≤ ls) (hlm : 0 ≤ lm) (hws' : 0 < ws) (hwm' : 0 < wm) :
      (∑ k' : LinkState,
        ∫ r in Ioi (0 : ℝ), tierAssocSubDensity ls lm β ws wm A_L α_L A_NL α_NL .mbs k' r) ≤ 1 := by
    rcases eq_or_lt_of_le (add_nonneg hls hlm) with h0 | hpos
    · have hl0 : ls = 0 := by linarith
      have hm0 : lm = 0 := by linarith
      simp [hl0, hm0, tierAssocSubDensity_def]
    · have hsum := integral_tierAssocSubDensity_sum_eq_one hls hlm hpos hβ hws' hwm'
        hAL hαL hANL hαNL
      have hT : (Finset.univ : Finset NetworkTier) = {.sbs, .mbs} := rfl
      rw [hT, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
      have hs_nn : 0 ≤ ∑ k' : LinkState,
          ∫ r in Ioi (0 : ℝ), tierAssocSubDensity ls lm β ws wm A_L α_L A_NL α_NL .sbs k' r :=
        Finset.sum_nonneg fun k' _ ↦ setIntegral_nonneg measurableSet_Ioi fun r hr ↦
          tierAssocSubDensity_nonneg .sbs k' (by simpa) hβ hr.out.le
      linarith
  rcases eq_or_lt_of_le hws with rfl | hws_pos
  · have hfn : tierAssocSubDensity lam_s lam_m β 0 w_m A_L α_L A_NL α_NL .mbs k =
        tierAssocSubDensity 0 lam_m β 1 w_m A_L α_L A_NL α_NL .mbs k :=
      funext fun _ ↦ tierAssocSubDensity_mbs_zero_ws hαL.ne' hαNL.ne' k
    refine ⟨hfn ▸ integrableOn_tierAssocSubDensity le_rfl hlamm hβ one_pos hwm hAL hαL hANL hαNL
      .mbs k, ?_⟩
    simp_rw [tierAssocSubDensity_mbs_zero_ws hαL.ne' hαNL.ne']
    exact hsub le_rfl hlamm one_pos hwm
  · exact ⟨integrableOn_tierAssocSubDensity hlams hlamm hβ hws_pos hwm hAL hαL hANL hαNL .mbs k,
      hsub hlams hlamm hws_pos hwm⟩

private noncomputable def twoTierCoverageIntegrand
    (lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv N₀ γ : ℝ)
    (t : NetworkTier) (k : LinkState) (r : ℝ) : ℝ :=
  let pp := tierPathParams A_L α_L A_NL α_NL
  Real.exp (-sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t)
    G_serv (pp k).1 (pp k).2 r * N₀) *
  twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ t k r *
  tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL t k r

private theorem aestronglyMeasurable_tierExteriorShotNoiseLaplace_Ioi
    (lam_int β θ M m A_L α_L A_NL α_NL w_int : ℝ) {R_L R_NL s : ℝ → ℝ}
    (hRLm : Measurable R_L) (hRNLm : Measurable R_NL) (hsm : Measurable s)
    (hRL0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ R_L r) (hRNL0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ R_NL r) :
    AEStronglyMeasurable (fun r ↦
        tierExteriorShotNoiseLaplace lam_int β θ M m A_L α_L A_NL α_NL w_int (R_L r) (R_NL r) (s r))
      (volume.restrict (Ioi 0)) := by
  have hint_ae (G A_j α_j : ℝ) (j : LinkState) {R : ℝ → ℝ} (hRm : Measurable R)
      (hR0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ R r) :
      AEStronglyMeasurable
        (fun r ↦ ∫ u in Ioi (R r), exteriorLaplaceIntegrand (s r) w_int G A_j α_j β j u)
        (volume.restrict (Ioi 0)) := by
    let F : ℝ × ℝ → ℝ := fun z ↦
      if 0 < z.2 ∧ R z.1 < z.2 then
        exteriorLaplaceIntegrand (s z.1) w_int G A_j α_j β j z.2
      else 0
    have hs_snd : Measurable fun z : ℝ × ℝ ↦
        exteriorLaplaceIntegrand (s z.1) w_int G A_j α_j β j z.2 := by
      simp_rw [exteriorLaplaceIntegrand_def]
      have hx : Measurable fun z : ℝ × ℝ ↦ s z.1 * w_int * G * A_j * z.2 ^ (-α_j) :=
        (((hsm.comp measurable_fst).mul_const _).mul_const _).mul_const _ |>.mul
          (measurable_snd.pow_const _)
      exact ((hx.div (measurable_const.add hx)).mul
        ((measurable_linkStateProb β j).comp measurable_snd)).mul measurable_snd
    have hFm : Measurable F := Measurable.ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (hRm.comp measurable_fst) measurable_snd)) hs_snd measurable_const
    have hsm_int : AEStronglyMeasurable (fun r : ℝ ↦ ∫ u : ℝ, F (r, u))
        (volume.restrict (Ioi 0)) :=
      (hFm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable
    refine hsm_int.congr ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ ?_)
    have heq_ind : (fun u : ℝ ↦ F (r, u)) =
        (Ioi (R r)).indicator (exteriorLaplaceIntegrand (s r) w_int G A_j α_j β j) := by
      ext u
      by_cases hu : R r < u
      · have hu0 : 0 < u := (hR0 r hr).trans_lt hu
        simp [F, hu, hu0]
      · simp [F, hu]
    dsimp only
    rw [heq_ind, integral_indicator measurableSet_Ioi]
  simp_rw [tierExteriorShotNoiseLaplace_def]
  refine Finset.aestronglyMeasurable_fun_prod _ fun g _ ↦
    Real.continuous_exp.comp_aestronglyMeasurable (AEStronglyMeasurable.const_mul ?_ _)
  exact (hint_ae _ _ _ .los hRLm hRL0).add (hint_ae _ _ _ .nlos hRNLm hRNL0)

private theorem continuous_linkStateProb_local (β : ℝ) (k : LinkState) :
    Continuous (linkStateProb β k) := by
  cases k
  · rw [show linkStateProb β .los = fun u : ℝ ↦ Real.exp (-β * u) from funext (linkStateProb_los β)]
    fun_prop
  · rw [show linkStateProb β .nlos = fun u : ℝ ↦ 1 - Real.exp (-β * u) from
      funext (linkStateProb_nlos β)]
    fun_prop

private theorem aestronglyMeasurable_twoTierCoverageIntegrand
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv N₀ γ : ℝ}
    (hAL : 0 ≤ A_L) (hANL : 0 ≤ A_NL) (hPs : 0 ≤ P_s_tr) (hPm : 0 ≤ P_m_tr)
    (hBs : 0 ≤ B_s) (hBm : 0 ≤ B_m) (t : NetworkTier) (k : LinkState) :
    AEStronglyMeasurable
      (twoTierCoverageIntegrand lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_serv N₀ γ t k) (volume.restrict (Ioi 0)) := by
  let pp := tierPathParams A_L α_L A_NL α_NL
  let wt := tierWeight (P_s_tr * B_s) (P_m_tr * B_m)
  have hwt0 (t' : NetworkTier) : 0 ≤ wt t' := by
    cases t' <;> simp only [wt, tierWeight_sbs, tierWeight_mbs] <;> positivity
  have hAk0 (k' : LinkState) : 0 ≤ (pp k').1 := by cases k' <;> simp [pp, hAL, hANL]
  let s₀ : ℝ → ℝ := fun r ↦
    sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t) (tierWeight B_s B_m t) G_serv (pp k).1 (pp k).2 r
  have hs₀m : Measurable s₀ := by
    simp only [s₀, sinrLaplaceArg_def]
    exact (measurable_const.mul (measurable_id.pow_const _)).div_const _
  have hexp_m : Measurable fun r ↦ Real.exp (-s₀ r * N₀) :=
    Real.continuous_exp.measurable.comp (hs₀m.neg.mul_const N₀)
  have hRm (t' : NetworkTier) (A_j α_j : ℝ) : Measurable (fun r ↦
      associationExclusionRadius (wt t) (pp k).1 (pp k).2 (wt t') A_j α_j r) := by
    simp_rw [associationExclusionRadius_def]
    exact measurable_const.mul (measurable_id.pow_const _)
  have hLap_ae : AEStronglyMeasurable (fun r ↦
      twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv γ t
        k r) (volume.restrict (Ioi 0)) := by
    simp_rw [twoTierAccessLaplace_def]
    refine Finset.aestronglyMeasurable_fun_prod _ fun t' _ ↦ ?_
    exact aestronglyMeasurable_tierExteriorShotNoiseLaplace_Ioi _ _ _ _ _ _ _ _ _ _
      (hRm t' A_L α_L) (hRm t' A_NL α_NL) hs₀m
      (fun r hr ↦ associationExclusionRadius_nonneg (hwt0 t) (hAk0 k) (hwt0 t') hAL hr.out.le)
      (fun r hr ↦ associationExclusionRadius_nonneg (hwt0 t) (hAk0 k) (hwt0 t') hANL hr.out.le)
  have hdens_m : Measurable fun r ↦ tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
      A_L α_L A_NL α_NL t k r := by
    simp_rw [tierAssocSubDensity_def, thinnedStateVoidProb_def, thinnedStateVoidIntegral_def]
    have hV (t' : NetworkTier) (k' : LinkState) : Measurable fun r : ℝ ↦
        Real.exp (-2 * π * tierDensity lam_s lam_m t' * ∫ u in (0 : ℝ)..associationExclusionRadius
          (wt t) (pp k).1 (pp k).2 (wt t') (pp k').1 (pp k').2 r, u * linkStateProb β k' u) := by
      refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
      have hI : Measurable fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * linkStateProb β k' u :=
        (intervalIntegral.continuous_primitive (fun a b ↦
          (continuous_id.mul (continuous_linkStateProb_local β k')).intervalIntegrable a b)
          0).measurable
      exact hI.comp (hRm t' (pp k').1 (pp k').2)
    exact (((measurable_const.mul measurable_id).mul (measurable_linkStateProb β k)).mul
      (Finset.measurable_prod _ fun t' _ ↦ Finset.measurable_prod _ fun k' _ ↦ hV t' k'))
  change AEStronglyMeasurable (fun r ↦ twoTierCoverageIntegrand lam_s lam_m β θ M m A_L α_L A_NL
      α_NL P_s_tr P_m_tr B_s B_m G_serv N₀ γ t k r) (volume.restrict (Ioi 0))
  simp_rw [twoTierCoverageIntegrand]
  exact (hexp_m.aestronglyMeasurable.mul hLap_ae).mul hdens_m.aestronglyMeasurable

private theorem integrableOn_twoTierCoverageIntegrand
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_serv N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 ≤ B_m)
    (hG : 0 < G_serv) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) (t : NetworkTier)
    (ht : match t with | .sbs => 0 < P_s_tr * B_s | .mbs => 0 < P_m_tr * B_m)
    (k : LinkState) :
    IntegrableOn
      (twoTierCoverageIntegrand lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_serv N₀ γ t k) (Ioi 0) := by
  have hdens : IntegrableOn
      (tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL t k)
      (Ioi 0) := by
    cases t with
    | sbs => exact (integrableOn_tierAssocSubDensity_sbs_nonneg hlams hlamm hβ ht
        (mul_nonneg hPm hBm) hAL hαL hANL hαNL k).1
    | mbs => exact (integrableOn_tierAssocSubDensity_mbs_nonneg hlams hlamm hβ
        (mul_nonneg hPs hBs) ht hAL hαL hANL hαNL k).1
  refine hdens.mono'
    (aestronglyMeasurable_twoTierCoverageIntegrand hAL.le hANL.le hPs hPm hBs hBm t k)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)
  have hPt : 0 < tierDensity P_s_tr P_m_tr t := by
    cases t <;> simp only [tierDensity_sbs, tierDensity_mbs]
    · exact pos_of_mul_pos_left ht hBs
    · exact pos_of_mul_pos_left ht hBm
  have hBt : 0 < tierWeight B_s B_m t := by
    cases t <;> simp only [tierWeight_sbs, tierWeight_mbs]
    · exact pos_of_mul_pos_right ht hPs
    · exact pos_of_mul_pos_right ht hPm
  have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
    cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
  have hlamt : 0 ≤ tierDensity lam_s lam_m t := by cases t <;> simpa
  have hexp0 : 0 ≤ Real.exp (-sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t)
      (tierWeight B_s B_m t) G_serv (tierPathParams A_L α_L A_NL α_NL k).1
      (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-sinrLaplaceArg γ (tierDensity P_s_tr P_m_tr t)
      (tierWeight B_s B_m t) G_serv (tierPathParams A_L α_L A_NL α_NL k).1
      (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sinrLaplaceArg_nonneg hγ hPt hBt hG hAk hr.le)) hN0)
  have hLap0 : 0 ≤ twoTierAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_serv γ t k r :=
    (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
  have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
    hlams hlamm hβ hθ0 hθ2π hM hm hAL hANL hPs hPm hBs hBm hG hγ hr.le t k
    (by cases t <;> exact ⟨by simpa using hPt, by simpa using hBt⟩)
  have hdens0 := tierAssocSubDensity_nonneg (w_s := P_s_tr * B_s) (w_m := P_m_tr * B_m)
    (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) t k hlamt hβ hr.le
  rw [twoTierCoverageIntegrand, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hexp0 hLap0) hdens0)]
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_right hexp0 hLap1).trans hexp1) hdens0).trans_eq (one_mul _)

theorem integrableOn_sbsAccessSubCoverageIntegrand
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 < P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m)
    (hGs : 0 < G_s) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) (k : LinkState) :
    IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ k r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .sbs k r)
      (Ioi 0) :=
  (integrableOn_twoTierCoverageIntegrand hlams hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
    hPs.le hPm hBs.le hBm hGs hN0 hγ .sbs (mul_pos hPs hBs) k).congr_fun
    (fun r _ ↦ by simp only [twoTierCoverageIntegrand, sbsAccessLaplace_def, tierDensity_sbs,
      tierWeight_sbs])
    measurableSet_Ioi

theorem integrableOn_mbsAccessSubCoverageIntegrand
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hPm : 0 < P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 < B_m)
    (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) (k : LinkState) :
    IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ k r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL .mbs k r)
      (Ioi 0) :=
  (integrableOn_twoTierCoverageIntegrand hlams hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
    hPs hPm.le hBs hBm.le hGm hN0 hγ .mbs (mul_pos hPm hBm) k).congr_fun
    (fun r _ ↦ by simp only [twoTierCoverageIntegrand, mbsAccessLaplace_def, tierDensity_mbs,
      tierWeight_mbs])
    measurableSet_Ioi

theorem integrableOn_backhaulSubCoverageIntegrand
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ)
    (k : LinkState) :
    IntegrableOn (fun r ↦
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) *
        backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r *
        backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r)
      (Ioi 0) := by
  refine (integrableOn_twoTierCoverageIntegrand le_rfl hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL
    zero_le_one hPm.le zero_le_one hBm.le hGm hN0 hγ .mbs (mul_pos hPm hBm) k).congr_fun
    (fun r _ ↦ ?_) measurableSet_Ioi
  simp only [twoTierCoverageIntegrand, backhaulLaplace_eq_twoTierAccessLaplace hPm hBm k,
    tierDensity_mbs, tierWeight_mbs, backhaulAssocSubDensity_eq_tierAssocSubDensity, one_mul,
    tierAssocSubDensity_mbs_lam_s_zero (mul_pos hPm hBm).ne' k]

theorem sbsAccessSubCoverage_nonneg
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hβ : 0 ≤ β) (k : LinkState) :
    0 ≤ sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ
      k := by
  rw [sbsAccessSubCoverage_def]
  split_ifs
  · exact le_rfl
  · refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
    have hexp : 0 ≤ Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
      (Real.exp_pos _).le
    have hLap : 0 ≤ sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_s γ k r :=
      (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
    have hdens := tierAssocSubDensity_nonneg (lam_m := lam_m) (w_s := P_s_tr * B_s)
      (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) .sbs k
      (by simpa using hlams) hβ hr.le
    positivity

theorem sbsAccessCoverage_nonneg
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hβ : 0 ≤ β) :
    0 ≤ sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ :=
  Finset.sum_nonneg fun k _ ↦ sbsAccessSubCoverage_nonneg hlams hβ k

theorem sbsAccessCoverage_le_one
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 ≤ N₀)
    (hγ : 0 ≤ γ) :
    sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ ≤ 1 := by
  rcases eq_or_lt_of_le hlams with rfl | hlams_pos
  · simp [sbsAccessCoverage_def, sbsAccessSubCoverage_def]
  rcases le_or_gt P_s_tr 0 with hPs | hPs
  · rw [sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPs]; exact zero_le_one
  · have hle (k : LinkState) :
        sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ
            k ≤
          ∫ r in Ioi (0 : ℝ),
            tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
              .sbs k r := by
      simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hPs, not_le.mpr hBs,
        not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
        not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
      refine setIntegral_mono_on
        (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL
          hANL hαNL hPs hPm hBs hBm hGs hN0 hγ k)
        (integrableOn_tierAssocSubDensity_sbs_nonneg hlams_pos.le hlamm hβ (mul_pos hPs hBs)
          (mul_nonneg hPm hBm) hAL hαL hANL hαNL k).1
        measurableSet_Ioi fun r hr ↦ ?_
      have hAk : 0 < (tierPathParams A_L α_L A_NL α_NL k).1 := by
        cases k <;> simp [tierPathParams_los, tierPathParams_nlos, hAL, hANL]
      have hexp1 : Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
          (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) ≤
          1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
          (sinrLaplaceArg_nonneg (α_k := (tierPathParams A_L α_L A_NL α_NL k).2)
            hγ hPs hBs hGs hAk hr.out.le)) hN0)
      have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
        hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hANL hPs.le hPm hBs.le hBm hGs hγ hr.out.le
        .sbs k ⟨hPs, hBs⟩
      have hdens0 := tierAssocSubDensity_nonneg (lam_m := lam_m) (w_s := P_s_tr * B_s)
        (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) .sbs k
        (by simpa using hlams_pos.le) hβ hr.out.le
      exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans
        hexp1) hdens0).trans_eq (one_mul _)
    exact (Finset.sum_le_sum fun k _ ↦ hle k).trans
      (integrableOn_tierAssocSubDensity_sbs_nonneg hlams_pos.le hlamm hβ (mul_pos hPs hBs)
        (mul_nonneg hPm hBm) hAL hαL hANL hαNL .los).2

theorem sbsAccessCoverage_lt_one
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m) (hGs : 0 < G_s) (hN0 : 0 < N₀)
    (hγ : 0 < γ) :
    sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ < 1 := by
  rcases le_or_gt P_s_tr 0 with hPs | hPs
  · rw [sbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPs]; exact zero_lt_one
  rcases eq_or_lt_of_le hlams with rfl | hlams_pos
  · simp [sbsAccessCoverage_def, sbsAccessSubCoverage_def]
  have hle_nlos : sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_s N₀ γ .nlos ≤
      ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .nlos r := by
    simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hPs, not_le.mpr hBs,
      not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
    refine setIntegral_mono_on
      (integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL
        hαNL hPs hPm hBs hBm hGs hN0.le hγ.le .nlos)
      (integrableOn_tierAssocSubDensity_sbs_nonneg hlams_pos.le hlamm hβ (mul_pos hPs hBs)
        (mul_nonneg hPm hBm) hAL hαL hANL hαNL .nlos).1
      measurableSet_Ioi fun r hr ↦ ?_
    have hexp1 : Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_NL α_NL r * N₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sinrLaplaceArg_nonneg (α_k := α_NL) hγ.le hPs hBs hGs hANL hr.out.le))
        hN0.le)
    have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
      hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hANL hPs.le hPm hBs.le hBm hGs hγ.le
      hr.out.le .sbs .nlos ⟨hPs, hBs⟩
    have hdens0 := tierAssocSubDensity_nonneg (lam_m := lam_m) (w_s := P_s_tr * B_s)
      (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) .sbs .nlos
      (by simpa using hlams_pos.le) hβ hr.out.le
    simp only [tierPathParams_nlos]
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans
      hexp1) hdens0).trans_eq (one_mul _)
  have hint_cov : IntegrableOn (fun r ↦
      Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r * N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .los r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .los r) (Ioi 0) := by
    simpa only [tierPathParams_los] using
      integrableOn_sbsAccessSubCoverageIntegrand hlams_pos.le hlamm hβ hθ0 hθ2π hM hm
        hAL hαL hANL hαNL hPs hPm hBs hBm hGs hN0.le hγ.le .los
  have hint_dens := (integrableOn_tierAssocSubDensity_sbs_nonneg hlams_pos.le hlamm hβ
    (mul_pos hPs hBs) (mul_nonneg hPm hBm) hAL hαL hANL hαNL .los).1
  have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
      (tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .sbs .los r -
      (Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r * N₀) *
      sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .los r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .sbs .los r)) := by
    have hpt (r : ℝ) (hr : 0 < r) :
        Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
            P_s_tr P_m_tr B_s B_m G_s γ .los r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .sbs .los r <
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .los r := by
      have hs0 := sinrLaplaceArg_pos hγ hPs hBs hGs hAL hr (α_k := α_L)
      have hexp_lt : Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r * N₀) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
        hlams_pos.le hlamm hβ hθ0 hθ2π hM hm hAL hANL hPs.le hPm hBs.le hBm hGs hγ.le
        hr.le .sbs .los ⟨hPs, hBs⟩
      have hdens_pos : 0 < tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
          A_L α_L A_NL α_NL .sbs .los r := by
        rw [tierAssocSubDensity_def]
        exact mul_pos (by simp only [tierDensity_sbs, linkStateProb_los]; positivity)
          (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
      have hprod_lt : Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s A_L α_L r * N₀) *
          sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ
            .los r < 1 :=
        (mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans_lt hexp_lt
      nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ sub_nonneg.mpr (hpt r hr).le)
      (hint_dens.sub hint_cov)]
    rw [inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (sub_pos.mpr (hpt r hr)),
      Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hint_dens hint_cov] at hdiff_pos
  have hlt_los : sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_s N₀ γ .los <
      ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .los r := by
    simp only [sbsAccessSubCoverage_def, not_le.mpr hlams_pos, not_le.mpr hPs, not_le.mpr hBs,
      not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte, tierPathParams_los]
    linarith
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  have hsum_le := (integrableOn_tierAssocSubDensity_sbs_nonneg hlams_pos.le hlamm hβ
    (mul_pos hPs hBs) (mul_nonneg hPm hBm) hAL hαL hANL hαNL .los).2
  rw [sbsAccessCoverage_def, hL, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hL, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_le
  linarith

theorem sbsAccessCoverage_pos
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ : ℝ}
    (hlams : 0 < lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 < P_s_tr) (hPm : 0 ≤ P_m_tr) (hBs : 0 < B_s) (hBm : 0 ≤ B_m)
    (hGs : 0 < G_s) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) :
    0 < sbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s N₀ γ := by
  have hint := integrableOn_sbsAccessSubCoverageIntegrand hlams.le hlamm hβ hθ0 hθ2π hM hm
    hAL hαL hANL hαNL hPs hPm hBs hBm hGs hN0 hγ .los
  have hpos_r (r : ℝ) (hr : 0 < r) :
      0 < Real.exp (-sinrLaplaceArg γ P_s_tr B_s G_s
        (tierPathParams A_L α_L A_NL α_NL .los).1 (tierPathParams A_L α_L A_NL α_NL .los).2 r *
          N₀) *
        sbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_s γ .los r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .sbs .los r := by
    have hLap := twoTierAccessLaplace_pos lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_s γ .sbs .los r
    have hdens : 0 < tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
        A_L α_L A_NL α_NL .sbs .los r := by
      rw [tierAssocSubDensity_def]
      exact mul_pos (by simp only [tierDensity_sbs, linkStateProb_los]; positivity)
        (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
    exact mul_pos (mul_pos (Real.exp_pos _) hLap) hdens
  have hlos_pos : 0 < sbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_s N₀ γ .los := by
    simp only [sbsAccessSubCoverage_def, not_le.mpr hlams, not_le.mpr hPs, not_le.mpr hBs,
      not_le.mpr hGs, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPm, not_lt.mpr hBm, or_self, ↓reduceIte]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ (hpos_r r hr).le) hint,
      inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (hpos_r r hr), Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [sbsAccessCoverage_def, hL, Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith [sbsAccessSubCoverage_nonneg (lam_s := lam_s) (lam_m := lam_m) (β := β) (θ := θ)
    (M := M) (m := m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL)
    (P_s_tr := P_s_tr) (P_m_tr := P_m_tr) (B_s := B_s) (B_m := B_m) (G_s := G_s)
    (N₀ := N₀) (γ := γ) hlams.le hβ .nlos]

theorem mbsAccessSubCoverage_nonneg
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (k : LinkState) :
    0 ≤ mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ
      k := by
  rw [mbsAccessSubCoverage_def]
  split_ifs
  · exact le_rfl
  · refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
    have hexp : 0 ≤ Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
      (Real.exp_pos _).le
    have hLap : 0 ≤ mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
        P_s_tr P_m_tr B_s B_m G_m γ k r :=
      (twoTierAccessLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
    have hdens := tierAssocSubDensity_nonneg (lam_s := lam_s) (w_s := P_s_tr * B_s)
      (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) .mbs k
      (by simpa using hlamm) hβ hr.le
    positivity

theorem mbsAccessCoverage_nonneg
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) :
    0 ≤ mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ :=
  Finset.sum_nonneg fun k _ ↦ mbsAccessSubCoverage_nonneg hlamm hβ k

theorem mbsAccessCoverage_lt_one
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hBs : 0 ≤ B_s) (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 < N₀)
    (hγ : 0 < γ) :
    mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ < 1 := by
  rcases le_or_gt P_m_tr 0 with hPm | hPm
  · rw [mbsAccessCoverage_zero_power _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hPm]; exact zero_lt_one
  rcases eq_or_lt_of_le hlamm with rfl | hlamm_pos
  · simp [mbsAccessCoverage_def, mbsAccessSubCoverage_def]
  have hle_nlos : mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_m N₀ γ .nlos ≤
      ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs .nlos r := by
    simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm_pos, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs, not_lt.mpr hBs, or_self, ↓reduceIte]
    refine setIntegral_mono_on
      (integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hαL hANL
        hαNL hPs hPm hBs hBm hGm hN0.le hγ.le .nlos)
      (integrableOn_tierAssocSubDensity_mbs_nonneg hlams hlamm_pos.le hβ (mul_nonneg hPs hBs)
        (mul_pos hPm hBm) hAL hαL hANL hαNL .nlos).1
      measurableSet_Ioi fun r hr ↦ ?_
    have hexp1 : Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_NL α_NL r * N₀) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sinrLaplaceArg_nonneg (α_k := α_NL) hγ.le hPm hBm hGm hANL hr.out.le))
        hN0.le)
    have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
      hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hANL hPs hPm.le hBs hBm.le hGm hγ.le
      hr.out.le .mbs .nlos ⟨hPm, hBm⟩
    have hdens0 := tierAssocSubDensity_nonneg (lam_s := lam_s) (w_s := P_s_tr * B_s)
      (w_m := P_m_tr * B_m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL) .mbs .nlos
      (by simpa using hlamm_pos.le) hβ hr.out.le
    simp only [tierPathParams_nlos]
    exact (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans
      hexp1) hdens0).trans_eq (one_mul _)
  have hint_cov : IntegrableOn (fun r ↦
      Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) *
        mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ .los r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs .los r) (Ioi 0) := by
    simpa only [tierPathParams_los] using
      integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm_pos.le hβ hθ0 hθ2π hM hm
        hAL hαL hANL hαNL hPs hPm hBs hBm hGm hN0.le hγ.le .los
  have hint_dens := (integrableOn_tierAssocSubDensity_mbs_nonneg hlams hlamm_pos.le hβ
    (mul_nonneg hPs hBs) (mul_pos hPm hBm) hAL hαL hANL hαNL .los).1
  have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ),
      (tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .mbs .los r -
      (Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) *
      mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ .los r *
      tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
        .mbs .los r)) := by
    have hpt (r : ℝ) (hr : 0 < r) :
        Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL
            P_s_tr P_m_tr B_s B_m G_m γ .los r *
          tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
            .mbs .los r <
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs .los r := by
      have hs0 := sinrLaplaceArg_pos hγ hPm hBm hGm hAL hr (α_k := α_L)
      have hexp_lt : Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith)
      have hLap1 := twoTierAccessLaplace_le_one (α_L := α_L) (α_NL := α_NL)
        hlams hlamm_pos.le hβ hθ0 hθ2π hM hm hAL hANL hPs hPm.le hBs hBm.le hGm hγ.le
        hr.le .mbs .los ⟨hPm, hBm⟩
      have hdens_pos : 0 < tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
          A_L α_L A_NL α_NL .mbs .los r := by
        rw [tierAssocSubDensity_def]
        exact mul_pos (by simp only [tierDensity_mbs, linkStateProb_los]; positivity)
          (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
      have hprod_lt : Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m A_L α_L r * N₀) *
          mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ
            .los r < 1 :=
        (mul_le_of_le_one_right (Real.exp_pos _).le hLap1).trans_lt hexp_lt
      nlinarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ sub_nonneg.mpr (hpt r hr).le)
      (hint_dens.sub hint_cov)]
    rw [inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (sub_pos.mpr (hpt r hr)),
      Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [integral_sub hint_dens hint_cov] at hdiff_pos
  have hlt_los : mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_m N₀ γ .los <
      ∫ r in Ioi (0 : ℝ),
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs .los r := by
    simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm_pos, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs, not_lt.mpr hBs, or_self, ↓reduceIte, tierPathParams_los]
    linarith
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  have hsum_le := (integrableOn_tierAssocSubDensity_mbs_nonneg hlams hlamm_pos.le hβ
    (mul_nonneg hPs hBs) (mul_pos hPm hBm) hAL hαL hANL hαNL .los).2
  rw [mbsAccessCoverage_def, hL, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hL, Finset.sum_insert (by decide), Finset.sum_singleton] at hsum_le
  linarith

theorem mbsAccessCoverage_pos
    {lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ : ℝ}
    (hlams : 0 ≤ lam_s) (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPs : 0 ≤ P_s_tr) (hPm : 0 < P_m_tr) (hBs : 0 ≤ B_s) (hBm : 0 < B_m)
    (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) :
    0 < mbsAccessCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m N₀ γ := by
  have hint := integrableOn_mbsAccessSubCoverageIntegrand hlams hlamm.le hβ hθ0 hθ2π hM hm
    hAL hαL hANL hαNL hPs hPm hBs hBm hGm hN0 hγ .los
  have hpos_r (r : ℝ) (hr : 0 < r) :
      0 < Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL .los).1 (tierPathParams A_L α_L A_NL α_NL .los).2 r *
          N₀) *
        mbsAccessLaplace lam_s lam_m β θ M m A_L α_L A_NL α_NL P_s_tr P_m_tr B_s B_m G_m γ .los r *
        tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m) A_L α_L A_NL α_NL
          .mbs .los r := by
    have hLap := twoTierAccessLaplace_pos lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_m γ .mbs .los r
    have hdens : 0 < tierAssocSubDensity lam_s lam_m β (P_s_tr * B_s) (P_m_tr * B_m)
        A_L α_L A_NL α_NL .mbs .los r := by
      rw [tierAssocSubDensity_def]
      exact mul_pos (by simp only [tierDensity_mbs, linkStateProb_los]; positivity)
        (Finset.prod_pos fun _ _ ↦ Finset.prod_pos fun _ _ ↦ thinnedStateVoidProb_pos _ _ _ _)
    exact mul_pos (mul_pos (Real.exp_pos _) hLap) hdens
  have hlos_pos : 0 < mbsAccessSubCoverage lam_s lam_m β θ M m A_L α_L A_NL α_NL
      P_s_tr P_m_tr B_s B_m G_m N₀ γ .los := by
    simp only [mbsAccessSubCoverage_def, not_le.mpr hlamm, not_le.mpr hPm, not_le.mpr hBm,
      not_le.mpr hGm, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
      not_lt.mpr hPs, not_lt.mpr hBs, or_self, ↓reduceIte]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
        ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ (hpos_r r hr).le) hint,
      inter_eq_right.mpr fun r (hr : r ∈ Ioi 0) ↦ ne_of_gt (hpos_r r hr), Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  have hL : (Finset.univ : Finset LinkState) = {.los, .nlos} := rfl
  rw [mbsAccessCoverage_def, hL, Finset.sum_insert (by decide), Finset.sum_singleton]
  linarith [mbsAccessSubCoverage_nonneg (lam_s := lam_s) (lam_m := lam_m) (β := β) (θ := θ)
    (M := M) (m := m) (A_L := A_L) (α_L := α_L) (A_NL := A_NL) (α_NL := α_NL)
    (P_s_tr := P_s_tr) (P_m_tr := P_m_tr) (B_s := B_s) (B_m := B_m) (G_m := G_m)
    (N₀ := N₀) (γ := γ) hlamm.le hβ .nlos]

theorem backhaulSubCoverage_eq_mbsAccessSubCoverage
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (k : LinkState) :
    backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k =
      mbsAccessSubCoverage 0 lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr 1 B_m G_m N₀ γ k := by
  rw [backhaulSubCoverage_def, mbsAccessSubCoverage_def]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; simp only [lt_self_iff_false, not_lt.mpr zero_le_one, or_false] at h2; exact h2 h1
  · exfalso; simp only [lt_self_iff_false, not_lt.mpr zero_le_one, or_false] at h2; exact h1 h2
  · refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [backhaulLaplace_eq_mbsAccessLaplace hPm hBm 0 1 k,
      backhaulAssocSubDensity_eq_tierAssocSubDensity, zero_mul,
      tierAssocSubDensity_mbs_lam_s_zero (mul_pos hPm hBm).ne' k]

theorem backhaulCoverage_eq_mbsAccessCoverage
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) :
    backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ =
      mbsAccessCoverage 0 lam_m β θ M m A_L α_L A_NL α_NL 0 P_m_tr 1 B_m G_m N₀ γ := by
  simp only [backhaulCoverage_def, mbsAccessCoverage_def]
  exact Finset.sum_congr rfl fun k _ ↦ backhaulSubCoverage_eq_mbsAccessSubCoverage hPm hBm k

theorem backhaulSubCoverage_nonneg
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (k : LinkState) :
    0 ≤ backhaulSubCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ k := by
  rw [backhaulSubCoverage_def]
  split_ifs
  · exact le_rfl
  · refine setIntegral_nonneg measurableSet_Ioi fun r hr ↦ ?_
    have hexp : 0 ≤ Real.exp (-sinrLaplaceArg γ P_m_tr B_m G_m
        (tierPathParams A_L α_L A_NL α_NL k).1 (tierPathParams A_L α_L A_NL α_NL k).2 r * N₀) :=
      (Real.exp_pos _).le
    have hLap : 0 ≤ backhaulLaplace lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m γ k r :=
      (backhaulLaplace_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).le
    have hdens : 0 ≤ backhaulAssocSubDensity lam_m β A_L α_L A_NL α_NL k r := by
      rw [backhaulAssocSubDensity_eq_tierAssocSubDensity]
      exact tierAssocSubDensity_nonneg .mbs k (by simpa using hlamm) hβ hr.le
    positivity

theorem backhaulCoverage_nonneg
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) :
    0 ≤ backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ :=
  Finset.sum_nonneg fun k _ ↦ backhaulSubCoverage_nonneg hlamm hβ k

theorem backhaulCoverage_lt_one
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 ≤ lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 < N₀) (hγ : 0 < γ) :
    backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ < 1 := by
  rcases le_or_gt P_m_tr 0 with hPm | hPm
  · rw [backhaulCoverage_zero_power (hP := hPm)]; exact zero_lt_one
  · rw [backhaulCoverage_eq_mbsAccessCoverage hPm hBm]
    exact mbsAccessCoverage_lt_one le_rfl hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL le_rfl
      zero_le_one hBm hGm hN0 hγ

theorem backhaulCoverage_pos
    {lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ : ℝ}
    (hlamm : 0 < lam_m) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hM : 0 ≤ M) (hm : 0 ≤ m) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hPm : 0 < P_m_tr) (hBm : 0 < B_m) (hGm : 0 < G_m) (hN0 : 0 ≤ N₀) (hγ : 0 ≤ γ) :
    0 < backhaulCoverage lam_m β θ M m A_L α_L A_NL α_NL P_m_tr B_m G_m N₀ γ := by
  rw [backhaulCoverage_eq_mbsAccessCoverage hPm hBm]
  exact mbsAccessCoverage_pos le_rfl hlamm hβ hθ0 hθ2π hM hm hAL hαL hANL hαNL le_rfl hPm
    zero_le_one hBm hGm hN0 hγ

end Papers.arxiv_2201_01037
