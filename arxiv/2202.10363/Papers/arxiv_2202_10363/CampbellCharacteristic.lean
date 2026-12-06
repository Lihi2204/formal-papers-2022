module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.IncompleteGammaIntegral
public import PaperLib.Probability.PointProcess.KingmanCharacteristic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Campbell Characteristic Functional & Radial Change of Variables (`arXiv:2202.10363v1`)

This module formalizes unconditional and area-averaged service probabilities (`SystemModel.tex`,
`NumericalResults.tex`, `NLOS_Noise_Blockage.tex`), truncation monotonicity (`CF.tex:4`),
Kingman `min |I| 1` integrability and Campbell's characteristic functional for the planar marked
PPP interference model (`eq:Campbell`), and the radial substitutions on finite annuli and the
positive half-line (`CF.tex:28-30`).

## Main declarations

- `Papers.arxiv_2202_10363.unconditionalServiceProb`,
  `Papers.arxiv_2202_10363.serviceProb_losInterference_ge_infinite`,
  `Papers.arxiv_2202_10363.avgServiceProb_eq_ball_average`,
  `Papers.arxiv_2202_10363.servedUsersCount`: unconditional service probability, truncation-radius
  antitonicity, disk-average equality, and expected served users.
- `Papers.arxiv_2202_10363.planarMarkedIntensity`,
  `Papers.arxiv_2202_10363.sigmaFinite_planarMarkedIntensity`,
  `Papers.arxiv_2202_10363.integrable_min_pathLossKernel`,
  `Papers.arxiv_2202_10363.ae_integrable_pathLossKernel`,
  `Papers.arxiv_2202_10363.integrable_campbell_kernel`,
  `Papers.arxiv_2202_10363.charFun_losInterference_eq_campbell`,
  `Papers.arxiv_2202_10363.charFun_losInterference_disk_eq_polar`,
  `Papers.arxiv_2202_10363.charFun_losInterference_top_eq_polar`,
  `Papers.arxiv_2202_10363.charFun_losInterference_sector_eq_campbell`: marked-PPP
  `min |I| 1` integrability for all `h : ℝ` and Campbell characteristic function formulas.
- `Papers.arxiv_2202_10363.radial_substitution_annulus`,
  `Papers.arxiv_2202_10363.radial_substitution_Ioi`: radial change of variables
  `t = |ω| / (r² + h²)^b` on finite annuli and on `Ioi 0`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/SystemModel.tex`: `eq:Aggregated-Service-Probability-equation`.
- `Content/CF.tex`, `subsec:UcylA`: monotonicity in `R_max`, `eq:Campbell`, radial change of
  variables `t = |ω| / (r² + h²)^b`.
- `Content/NumericalResults.tex`: `eq:averaged_Ps`.
- `Content/NLOS_Noise_Blockage.tex`: `M_s = λ Δ² P̄_s`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Unconditional service probability, monotonicity in `Rmax`, and disk averaging -/

/-- Unconditional service probability `\tilde{P}_s = \mathbb{E}_{|\beta_0|^2}[P_s]` from
`SystemModel.tex:146` (`eq:Aggregated-Service-Probability-equation`). -/
def unconditionalServiceProb {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (P : Measure Ω) (P₀ : Measure Ω₀) (I : Ω → ℝ) (β₀Sq : Ω₀ → ℝ)
    (G₀Sq T R₀ h b : ℝ) : ℝ :=
  ∫ ω₀, serviceProb P I (β₀Sq ω₀) G₀Sq T R₀ h b ∂P₀

theorem unconditionalServiceProb_def {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    (P : Measure Ω) (P₀ : Measure Ω₀) (I : Ω → ℝ) (β₀Sq : Ω₀ → ℝ)
    (G₀Sq T R₀ h b : ℝ) :
    unconditionalServiceProb P P₀ I β₀Sq G₀Sq T R₀ h b =
      ∫ ω₀, serviceProb P I (β₀Sq ω₀) G₀Sq T R₀ h b ∂P₀ := by
  rfl

/-- Under unit-amplitude fading `|β₀|² = 1` on a probability space, the unconditional service
probability reduces to `serviceProb P I 1 G₀Sq T R₀ h b`. -/
theorem unconditionalServiceProb_unit_circle {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] (P : Measure Ω) (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (I : Ω → ℝ) (ε : Ω₀ → ℝ) (G₀Sq T R₀ h b : ℝ) :
    unconditionalServiceProb P P₀ I (fun ω₀ ↦ ‖Complex.exp (Complex.I * (ε ω₀ : ℂ))‖ ^ 2)
        G₀Sq T R₀ h b =
      serviceProb P I 1 G₀Sq T R₀ h b := by
  rw [unconditionalServiceProb_def]
  have hconst : (fun ω₀ : Ω₀ ↦
      serviceProb P I (‖Complex.exp (Complex.I * (ε ω₀ : ℂ))‖ ^ 2) G₀Sq T R₀ h b) =
      fun _ ↦ serviceProb P I 1 G₀Sq T R₀ h b := by
    ext ω₀
    have hn : ‖Complex.exp (Complex.I * (ε ω₀ : ℂ))‖ = 1 := by
      simp
    rw [hn, one_pow]
  rw [hconst, integral_const]
  simp

/-- Monotonicity of `losInterferenceENNReal` in the truncation radius `Rmax`. -/
theorem losInterferenceENNReal_mono_Rmax {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) {b h : ℝ}
    {G : ℂ → ℝ} {R₁ R₂ : ℝ≥0∞} (hR : R₁ ≤ R₂) (ω : Ω) :
    losInterferenceENNReal M b h G R₁ ω ≤ losInterferenceENNReal M b h G R₂ ω := by
  rw [losInterferenceENNReal_def, losInterferenceENNReal_def,
    ProbabilityTheory.ennrealShotNoise_def, ProbabilityTheory.ennrealShotNoise_def]
  exact lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (pathLossKernel_mono_Rmax hR p)

/-- Since `pathLossKernel` is nonnegative, `losInterference` equals
`(losInterferenceENNReal).toReal` whenever `G` is measurable. -/
theorem losInterference_eq_ennreal_toReal {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) {b h : ℝ}
    {G : ℂ → ℝ} (hG : Measurable G) (Rmax : ℝ≥0∞) (ω : Ω) :
    losInterference M b h G Rmax ω = (losInterferenceENNReal M b h G Rmax ω).toReal := by
  rw [losInterference_def, ProbabilityTheory.shotNoise_def, losInterferenceENNReal_def,
    ProbabilityTheory.ennrealShotNoise_def]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun p ↦ pathLossKernel_nonneg b h G Rmax p)
    (measurable_pathLossKernel hG Rmax).aestronglyMeasurable

@[fun_prop]
theorem measurable_losInterference {Ω : Type*} [MeasurableSpace Ω] {M : Ω → Measure (ℂ × ℝ)}
    (hM : Measurable M) (b h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) (Rmax : ℝ≥0∞) :
    Measurable (losInterference M b h G Rmax) := by
  have heq : losInterference M b h G Rmax =
      fun ω ↦ (losInterferenceENNReal M b h G Rmax ω).toReal :=
    funext (losInterference_eq_ennreal_toReal M hG Rmax)
  rw [heq]
  exact (measurable_losInterferenceENNReal hM b h hG Rmax).ennreal_toReal

/-- Monotonicity of `losInterference` in `Rmax` whenever `G` is measurable and the larger
truncation kernel is integrable under `M ω`. -/
theorem losInterference_mono_Rmax {Ω : Type*} (M : Ω → Measure (ℂ × ℝ)) {b h : ℝ}
    {G : ℂ → ℝ} (hG : Measurable G) {R₁ R₂ : ℝ≥0∞} (hR : R₁ ≤ R₂) {ω : Ω}
    (hint : Integrable (fun p ↦ pathLossKernel b h G R₂ p) (M ω)) :
    losInterference M b h G R₁ ω ≤ losInterference M b h G R₂ ω := by
  rw [losInterference_def, losInterference_def, ProbabilityTheory.shotNoise_def,
    ProbabilityTheory.shotNoise_def]
  have hint₁ : Integrable (fun p ↦ pathLossKernel b h G R₁ p) (M ω) := by
    refine hint.mono' (measurable_pathLossKernel hG R₁).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pathLossKernel_nonneg b h G R₁ p)]
    exact pathLossKernel_mono_Rmax hR p
  exact integral_mono hint₁ hint (pathLossKernel_mono_Rmax hR)

/-- Service probability lower bound `P_s(R₀ | Rmax) ≥ P_s(R₀ | ∞)` from `CF.tex:4` whenever
the full-plane kernel is almost surely integrable under `M ω`. -/
theorem serviceProb_losInterference_ge_infinite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (M : Ω → Measure (ℂ × ℝ)) {b h : ℝ} {G : ℂ → ℝ}
    (hG : Measurable G) (Rmax : ℝ≥0∞)
    (hae : ∀ᵐ ω ∂P, Integrable (fun p ↦ pathLossKernel b h G ⊤ p) (M ω))
    (β₀Sq G₀Sq T R₀ : ℝ) :
    serviceProb P (losInterference M b h G ⊤) β₀Sq G₀Sq T R₀ h b ≤
      serviceProb P (losInterference M b h G Rmax) β₀Sq G₀Sq T R₀ h b := by
  rw [serviceProb_def, serviceProb_def, measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
  filter_upwards [hae] with ω hω
  exact fun hlt ↦ (losInterference_mono_Rmax M hG le_top hω).trans_lt hlt

/-- Area-averaged service probability `eq:averaged_Ps` (`NumericalResults.tex:50`) equals the
Lebesgue disk average over `Metric.closedBall (0 : ℂ) Rbar`. -/
theorem avgServiceProb_eq_ball_average {Ps : ℝ → ℝ} {Rbar : ℝ} (hR : 0 < Rbar)
    (hPs : ContinuousOn Ps (Icc 0 Rbar)) :
    (∫ z in Metric.closedBall (0 : ℂ) Rbar, Ps ‖z‖) / (Real.pi * Rbar ^ 2) =
      avgServiceProb Ps Rbar := by
  have hball : Metric.closedBall (0 : ℂ) Rbar = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ Rbar} := by
    ext z
    simp [Metric.mem_closedBall, dist_zero_right, norm_nonneg]
  have hcont_z : ContinuousOn (fun z : ℂ ↦ Ps ‖z‖) {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ Rbar} := by
    refine hPs.comp continuous_norm.continuousOn fun z hz ↦ ?_
    simpa [sub_zero] using hz
  rw [hball, TauCeti.integral_annulus_eq_integral_circleMap le_rfl hR.le hcont_z]
  have h_inner : ∀ r ∈ uIcc (0 : ℝ) Rbar,
      r • (∫ θ in -Real.pi..Real.pi, Ps ‖circleMap 0 r θ‖) =
        (2 * Real.pi) * (Ps r * r) := by
    intro r hr
    rw [uIcc_of_le hR.le] at hr
    have h_eq : ∀ θ, Ps ‖circleMap 0 r θ‖ = Ps r := fun θ ↦ by
      simp [circleMap, abs_of_nonneg hr.1]
    simp_rw [h_eq, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_congr h_inner, intervalIntegral.integral_const_mul,
    avgServiceProb_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi, hR.ne']

/-- Average number of served users `M_s = λ Δ² P̄_s` in a `Δ × Δ` square
(`NLOS_Noise_Blockage.tex:79`). -/
def servedUsersCount (lam Δ : ℝ) (Ps : ℝ → ℝ) (Rbar : ℝ) : ℝ :=
  lam * Δ ^ 2 * avgServiceProb Ps Rbar

theorem servedUsersCount_def (lam Δ : ℝ) (Ps : ℝ → ℝ) (Rbar : ℝ) :
    servedUsersCount lam Δ Ps Rbar = lam * Δ ^ 2 * avgServiceProb Ps Rbar := by
  rfl

theorem servedUsersCount_eq_integral (lam Δ : ℝ) (Ps : ℝ → ℝ) (Rbar : ℝ) :
    servedUsersCount lam Δ Ps Rbar =
      lam * Δ ^ 2 * ((2 / Rbar ^ 2) * ∫ r in (0 : ℝ)..Rbar, Ps r * r) := by
  rw [servedUsersCount_def, avgServiceProb_def]

/-! ### Marked PPP intensity, Kingman integrability (`h ≥ 0`), and Campbell's theorem -/

/-- Homogeneous marked Poisson point process intensity `(ENNReal.ofReal lam • volume).prod μβ`
on `ℂ × ℝ`. -/
def planarMarkedIntensity (lam : ℝ) (μβ : Measure ℝ) : Measure (ℂ × ℝ) :=
  (ENNReal.ofReal lam • (volume : Measure ℂ)).prod μβ

theorem planarMarkedIntensity_def (lam : ℝ) (μβ : Measure ℝ) :
    planarMarkedIntensity lam μβ = (ENNReal.ofReal lam • (volume : Measure ℂ)).prod μβ := by
  rfl

/-- Sigma-finiteness of `planarMarkedIntensity lam μβ` when `μβ` is a probability measure. -/
theorem sigmaFinite_planarMarkedIntensity (lam : ℝ) (μβ : Measure ℝ) [IsProbabilityMeasure μβ] :
    SigmaFinite (planarMarkedIntensity lam μβ) := by
  rw [planarMarkedIntensity_def]
  have : IsFiniteMeasureOnCompacts (ENNReal.ofReal lam • (volume : Measure ℂ)) :=
    ⟨fun K hK ↦ by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top⟩
  infer_instance

/-- Kingman `L¹` integrability of `min |pathLossKernel b h G Rmax ·| 1` under
`planarMarkedIntensity lam μβ` for all `h : ℝ` (including `h = 0`), `Rmax : ℝ≥0∞` (including
`⊤`), `1 < b`, bounded measurable `G`, and finite `b⁻¹`-moment of `(max u 0)`. -/
theorem integrable_min_pathLossKernel {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (Rmax : ℝ≥0∞) :
    Integrable (fun p : ℂ × ℝ ↦ min |pathLossKernel b h G Rmax p| 1)
      (planarMarkedIntensity lam μβ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hMG0 : 0 ≤ MG := (abs_nonneg (G 0)).trans (hMG 0)
  have hmeas : Measurable (fun p : ℂ × ℝ ↦ min |pathLossKernel b h G Rmax p| 1) :=
    (continuous_abs.measurable.comp (measurable_pathLossKernel hG Rmax)).min measurable_const
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnn : ∀ p : ℂ × ℝ, 0 ≤ min |pathLossKernel b h G Rmax p| 1 := fun p ↦
    le_min (abs_nonneg _) zero_le_one
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), planarMarkedIntensity_def]
  have hmeas_enn : Measurable fun p : ℂ × ℝ ↦
      ENNReal.ofReal (min |pathLossKernel b h G Rmax p| 1) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [lintegral_prod_symm _ hmeas_enn.aemeasurable]
  let C₀ : ℝ := 2 * Real.pi * MG ^ (2 * b⁻¹) * (1 + (2 * b - 2)⁻¹)
  have hC₀_nonneg : 0 ≤ C₀ := by
    have h2b : 0 < 2 * b - 2 := by linarith
    positivity
  have h_inner_bound : ∀ u : ℝ,
      ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G Rmax (z, u)| 1)
          ∂(ENNReal.ofReal lam • volume) ≤
        ENNReal.ofReal (lam * C₀ * (max u 0) ^ b⁻¹) := by
    intro u
    rw [lintegral_smul_measure]
    have h_le : ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G Rmax (z, u)| 1) ∂volume ≤
        ENNReal.ofReal (C₀ * (max u 0) ^ b⁻¹) := by
      let c : ℝ := MG ^ 2 * max u 0
      have hc0 : 0 ≤ c := by positivity
      rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
      · have hz0 : ∀ z : ℂ, min |pathLossKernel b h G Rmax (z, u)| 1 = 0 := by
          intro z
          have hpl : pathLossKernel b h G Rmax (z, u) = 0 := by
            rw [pathLossKernel_def]
            split_ifs
            · have h_nonneg : 0 ≤ max u 0 * G z ^ 2 := by positivity
              have h_le0 : max u 0 * G z ^ 2 ≤ c := by
                have hGsq : G z ^ 2 ≤ MG ^ 2 := by
                  rw [← sq_abs (G z)]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hMG z) 2
                dsimp only [c]
                nlinarith [le_max_right u 0]
              have hnum0 : max u 0 * G z ^ 2 = 0 :=
                le_antisymm (h_le0.trans hc_zero.symm.le) h_nonneg
              rw [hnum0, zero_div]
            · rfl
          simp [hpl]
        simp [hz0]
      · have h_z_bound : ∀ z : ℂ, z ≠ 0 →
            min |pathLossKernel b h G Rmax (z, u)| 1 ≤ min (c / ‖z‖ ^ (2 * b)) 1 := by
          intro z hz
          refine min_le_min_right 1 ?_
          rw [abs_of_nonneg (pathLossKernel_nonneg b h G Rmax (z, u)), pathLossKernel_def]
          split_ifs
          · have hGsq : G z ^ 2 ≤ MG ^ 2 := by
              rw [← sq_abs (G z)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hMG z) 2
            have hnum : max u 0 * G z ^ 2 ≤ c := by
              dsimp only [c]
              nlinarith [le_max_right u 0]
            have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
            have hden : ‖z‖ ^ (2 * b) ≤ (‖z‖ ^ 2 + h ^ 2) ^ b := by
              calc
                ‖z‖ ^ (2 * b) = (‖z‖ ^ 2) ^ b := by
                  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hnorm_pos.le]
                  simp
                _ ≤ (‖z‖ ^ 2 + h ^ 2) ^ b :=
                  Real.rpow_le_rpow (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _)) hb0.le
            exact div_le_div₀ hc0 hnum (Real.rpow_pos_of_pos hnorm_pos _) hden
          · positivity
        have h_polar :
            ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G Rmax (z, u)| 1) ∂volume ≤
              ∫⁻ z : ℂ, ENNReal.ofReal (min (c / ‖z‖ ^ (2 * b)) 1) ∂volume := by
          refine lintegral_mono_ae ?_
          have hne0 : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by
            rw [ae_iff]
            simp only [not_not, Set.ofPred_eq_eq_singleton]
            exact measure_singleton (0 : ℂ)
          filter_upwards [hne0] with z hz
          exact ENNReal.ofReal_le_ofReal (h_z_bound z hz)
        refine h_polar.trans ?_
        rw [← Complex.lintegral_comp_polarCoord_symm]
        simp only [smul_eq_mul, Complex.norm_polarCoord_symm]
        rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · have h_ang : ∀ r ∈ Ioi (0 : ℝ),
              ∫⁻ _ in Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal r * ENNReal.ofReal (min (c / |r| ^ (2 * b)) 1) ∂volume =
                ENNReal.ofReal (2 * Real.pi) *
                  (ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1)) := by
            intro r (hr : 0 < r)
            rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul, abs_of_pos hr]
            ring
          rw [setLIntegral_congr_fun measurableSet_Ioi h_ang,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          let r₀ : ℝ := c ^ (2 * b)⁻¹
          have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hc_pos _
          have h_split : Ioi (0 : ℝ) = Ioc 0 r₀ ∪ Ioi r₀ :=
            (Ioc_union_Ioi_eq_Ioi hr₀_pos.le).symm
          have h_disj : Disjoint (Ioc (0 : ℝ) r₀) (Ioi r₀) := Ioc_disjoint_Ioi_same
          rw [h_split, lintegral_union measurableSet_Ioi h_disj]
          have h1 : ∫⁻ r in Ioc (0 : ℝ) r₀,
                ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume ≤
              ENNReal.ofReal (r₀ ^ 2) := by
            calc
              ∫⁻ r in Ioc (0 : ℝ) r₀,
                  ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume
                  ≤ ∫⁻ _ in Ioc (0 : ℝ) r₀, ENNReal.ofReal r₀ ∂volume := by
                refine lintegral_mono_ae ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
                have hmin_le : ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ≤ 1 := by
                  simp
                calc
                  ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1)
                      ≤ ENNReal.ofReal r * 1 := by gcongr
                  _ = ENNReal.ofReal r := mul_one _
                  _ ≤ ENNReal.ofReal r₀ := ENNReal.ofReal_le_ofReal hr.2
              _ = ENNReal.ofReal (r₀ ^ 2) := by
                rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
                  ← ENNReal.ofReal_mul hr₀_pos.le, ← sq]
          have h2 : ∫⁻ r in Ioi r₀,
                ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume ≤
              ENNReal.ofReal (r₀ ^ 2 * (2 * b - 2)⁻¹) := by
            have h_dom : ∫⁻ r in Ioi r₀,
                  ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume ≤
                ∫⁻ r in Ioi r₀, ENNReal.ofReal (c * r ^ (1 - 2 * b)) ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : r₀ < r)
              have hr_pos : 0 < r := hr₀_pos.trans hr
              rw [← ENNReal.ofReal_mul hr_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              calc
                r * min (c / r ^ (2 * b)) 1 ≤ r * (c / r ^ (2 * b)) :=
                  mul_le_mul_of_nonneg_left (min_le_left _ _) hr_pos.le
                _ = c * (r ^ (1 : ℝ) * r ^ (-(2 * b))) := by
                  rw [div_eq_mul_inv, Real.rpow_neg hr_pos.le, Real.rpow_one]
                  ring
                _ = c * r ^ (1 - 2 * b) := by
                  rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
            have h_eval : ∫⁻ r in Ioi r₀, ENNReal.ofReal (c * r ^ (1 - 2 * b)) ∂volume =
                ENNReal.ofReal (r₀ ^ 2 * (2 * b - 2)⁻¹) := by
              have hint_rpow : IntegrableOn (fun r : ℝ ↦ c * r ^ (1 - 2 * b)) (Ioi r₀) :=
                (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1) hr₀_pos).const_mul c
              have hnn_rpow : 0 ≤ᵐ[volume.restrict (Ioi r₀)]
                  fun r : ℝ ↦ c * r ^ (1 - 2 * b) := by
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : r₀ < r)
                exact mul_nonneg hc0 (Real.rpow_nonneg (hr₀_pos.trans hr).le _)
              rw [← ofReal_integral_eq_lintegral_ofReal hint_rpow hnn_rpow, integral_const_mul,
                integral_Ioi_rpow_of_lt (by linarith : 1 - 2 * b < -1) hr₀_pos]
              have h_alg : c * (-r₀ ^ (1 - 2 * b + 1) / (1 - 2 * b + 1)) =
                  r₀ ^ 2 * (2 * b - 2)⁻¹ := by
                have hc_pow : c = r₀ ^ (2 * b) := by
                  dsimp only [r₀]
                  rw [← Real.rpow_mul hc0, inv_mul_cancel₀ (by positivity), Real.rpow_one]
                have hr_prod : r₀ ^ (2 * b) * r₀ ^ (1 - 2 * b + 1) = r₀ ^ 2 := by
                  rw [← Real.rpow_add hr₀_pos, show 2 * b + (1 - 2 * b + 1) = (2 : ℕ) by ring,
                    Real.rpow_natCast]
                calc
                  c * (-r₀ ^ (1 - 2 * b + 1) / (1 - 2 * b + 1))
                      = (r₀ ^ (2 * b) * r₀ ^ (1 - 2 * b + 1)) * (2 * b - 2)⁻¹ := by
                    rw [hc_pow]
                    have h2b'' : 2 * b - 2 ≠ 0 := by linarith
                    rw [show 1 - 2 * b + 1 = -(2 * b - 2) by ring]
                    field_simp [h2b'']
                  _ = r₀ ^ 2 * (2 * b - 2)⁻¹ := by rw [hr_prod]
              rw [h_alg]
            exact h_dom.trans h_eval.le
          have hr₀_sq : r₀ ^ 2 = MG ^ (2 * b⁻¹) * (max u 0) ^ b⁻¹ := by
            have hu_pos : 0 < max u 0 := by
              by_contra hle
              push Not at hle
              have hc_le0 : c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg MG) hle
              exact not_lt_of_ge hc_le0 hc_pos
            have hMG_pos : 0 < MG := by
              by_contra hle
              push Not at hle
              have hMG0' : MG = 0 := le_antisymm hle hMG0
              have hc0' : c = 0 := by simp [c, hMG0']
              exact hc_pos.ne' hc0'
            dsimp only [r₀, c]
            rw [Real.mul_rpow (sq_nonneg MG) hu_pos.le, mul_pow,
              ← Real.rpow_natCast ((MG ^ 2) ^ (2 * b)⁻¹) 2,
              ← Real.rpow_natCast (max u 0 ^ (2 * b)⁻¹) 2,
              ← Real.rpow_natCast MG 2, ← Real.rpow_mul hMG_pos.le,
              ← Real.rpow_mul hMG_pos.le, ← Real.rpow_mul hu_pos.le]
            congr 2 <;> norm_cast <;> field_simp [hb0.ne']
          calc
            ENNReal.ofReal (2 * Real.pi) *
                (∫⁻ r in Ioc (0 : ℝ) r₀,
                    ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume +
                  ∫⁻ r in Ioi r₀,
                    ENNReal.ofReal r * ENNReal.ofReal (min (c / r ^ (2 * b)) 1) ∂volume)
                ≤ ENNReal.ofReal (2 * Real.pi) *
                    (ENNReal.ofReal (r₀ ^ 2) + ENNReal.ofReal (r₀ ^ 2 * (2 * b - 2)⁻¹)) := by
                  gcongr
            _ = ENNReal.ofReal (C₀ * (max u 0) ^ b⁻¹) := by
              have h2b_pos : 0 ≤ 2 * b - 2 := by linarith
              rw [← ENNReal.ofReal_add (sq_nonneg _)
                  (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr h2b_pos)),
                ← ENNReal.ofReal_mul (mul_nonneg zero_le_two Real.pi_pos.le)]
              congr 1
              rw [← mul_one_add (r₀ ^ 2), hr₀_sq]
              dsimp only [C₀]
              ring
        · exact ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
            (ENNReal.measurable_ofReal.comp (((measurable_const.div
              ((continuous_fst.abs.measurable).pow_const (2 * b))).min
              measurable_const)))).aemeasurable
    calc
      ENNReal.ofReal lam *
          ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G Rmax (z, u)| 1) ∂volume
          ≤ ENNReal.ofReal lam * ENNReal.ofReal (C₀ * (max u 0) ^ b⁻¹) := by gcongr
      _ = ENNReal.ofReal (lam * C₀ * (max u 0) ^ b⁻¹) := by
        rw [← ENNReal.ofReal_mul hlam]
        dsimp only [C₀]
        ring_nf
  have hint_const : ∫⁻ u : ℝ, ENNReal.ofReal (lam * C₀ * (max u 0) ^ b⁻¹) ∂μβ < ∞ := by
    have hint' : Integrable (fun u : ℝ ↦ lam * C₀ * (max u 0) ^ b⁻¹) μβ :=
      hint_β.const_mul (lam * C₀)
    have hnn' : ∀ u : ℝ, 0 ≤ lam * C₀ * (max u 0) ^ b⁻¹ := fun u ↦
      mul_nonneg (mul_nonneg hlam hC₀_nonneg) (Real.rpow_nonneg (le_max_right u 0) _)
    simpa only [← hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn')] using hint'.hasFiniteIntegral
  exact (lintegral_mono h_inner_bound).trans_lt hint_const

/-- Almost-sure sample-path integrability of `pathLossKernel b h G Rmax` under a Poisson random
measure with intensity `planarMarkedIntensity lam μβ` (for all `h : ℝ` and `Rmax : ℝ≥0∞`). -/
theorem ae_integrable_pathLossKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (Rmax : ℝ≥0∞) :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ pathLossKernel b h G Rmax p) (M ω) :=
  hM.ae_integrable_of_integrable_min (measurable_pathLossKernel hG Rmax)
    (integrable_min_pathLossKernel hlam hb hint_β h hG hMG Rmax)

/-- For a Poisson random measure with intensity `planarMarkedIntensity lam μβ`, the finite-horizon
service probability lower-bounds the infinite-horizon service probability (`CF.tex:4`). -/
theorem serviceProb_losInterference_ge_infinite_of_prm {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (Rmax : ℝ≥0∞) (β₀Sq G₀Sq T R₀ : ℝ) :
    serviceProb P (losInterference M b h G ⊤) β₀Sq G₀Sq T R₀ h b ≤
      serviceProb P (losInterference M b h G Rmax) β₀Sq G₀Sq T R₀ h b := by
  let _ := hM.isProbabilityMeasure
  exact serviceProb_losInterference_ge_infinite P M hG Rmax
    (ae_integrable_pathLossKernel hlam hb hM hint_β h hG hMG ⊤) β₀Sq G₀Sq T R₀

/-- Product-measure `L¹` integrability of Campbell's exponential kernel `exp(i ω K(z, u)) - 1`
under `(volume : Measure ℂ).prod μβ` for `1 < b`, bounded `G`, and `E[(max u 0)^(1/b)] < ∞`. -/
theorem integrable_campbell_kernel {b : ℝ} (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (Rmax : ℝ≥0∞) (ω : ℝ) :
    Integrable (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * ((pathLossKernel b h G Rmax p : ℝ) : ℂ)) - 1)
      ((volume : Measure ℂ).prod μβ) := by
  have hk_meas : Measurable (pathLossKernel b h G Rmax) := measurable_pathLossKernel hG Rmax
  have hk_int : Integrable (fun p ↦ min |pathLossKernel b h G Rmax p| 1)
      (planarMarkedIntensity 1 μβ) :=
    integrable_min_pathLossKernel zero_le_one hb hint_β h hG hMG Rmax
  have hF_meas : Measurable (fun p : ℂ × ℝ ↦
      -Complex.I * (ω : ℂ) * (pathLossKernel b h G Rmax p : ℂ)) :=
    measurable_const.mul hk_meas.complex_ofReal
  have hF_int_min : Integrable (fun p : ℂ × ℝ ↦
      min ‖-Complex.I * (ω : ℂ) * (pathLossKernel b h G Rmax p : ℂ)‖ 1)
      (planarMarkedIntensity 1 μβ) := by
    refine (hk_int.const_mul (max |ω| 1)).mono'
      (hF_meas.norm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one),
      show ‖-Complex.I * (ω : ℂ) * (pathLossKernel b h G Rmax p : ℂ)‖ =
        |ω| * |pathLossKernel b h G Rmax p| by simp [Complex.norm_real, Real.norm_eq_abs]]
    rcases le_total |pathLossKernel b h G Rmax p| 1 with hp | hp
    · rw [min_eq_left hp]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left |ω| 1) (abs_nonneg _))
    · rw [min_eq_right hp, mul_one]
      exact (min_le_right _ _).trans (le_max_right |ω| 1)
  have hF_int : Integrable (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) * ((pathLossKernel b h G Rmax p : ℝ) : ℂ)) - 1)
      (planarMarkedIntensity 1 μβ) := by
    refine (integrable_cexp_neg_sub_one_of_integrable_min hF_meas (fun _ ↦ by simp)
      hF_int_min).congr (ae_of_all _ fun p ↦ ?_)
    simp only [neg_mul, neg_neg]
  rw [planarMarkedIntensity_def, Measure.prod_smul_left] at hF_int
  have hpos : (ENNReal.ofReal (1 : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.mpr one_pos).ne'
  exact (integrable_smul_measure hpos ENNReal.ofReal_ne_top).mp hF_int

/-- Campbell's characteristic function formula (`CF.tex:25`, `eq:Campbell`) for planar marked-PPP
shot-noise interference `losInterference M b h G Rmax`. -/
theorem charFun_losInterference_eq_campbell {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (Rmax : ℝ≥0∞) (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M b h G Rmax)) ω =
      Complex.exp ((lam : ℂ) * ∫ z : ℂ, (∫ u : ℝ,
        (Complex.exp (Complex.I * (ω : ℂ) * ((pathLossKernel b h G Rmax (z, u) : ℝ) : ℂ)) - 1)
          ∂μβ) ∂volume) := by
  let _ := hM.isProbabilityMeasure
  have hI_meas : Measurable (losInterference M b h G Rmax) :=
    measurable_losInterference hM.measurable b h hG Rmax
  have hk_meas : Measurable (pathLossKernel b h G Rmax) := measurable_pathLossKernel hG Rmax
  have hk_int : Integrable (fun p ↦ min |pathLossKernel b h G Rmax p| 1)
      (planarMarkedIntensity lam μβ) :=
    integrable_min_pathLossKernel hlam hb hint_β h hG hMG Rmax
  have h_map : MeasureTheory.charFun (P.map (losInterference M b h G Rmax)) ω =
      ∫ ω', Complex.exp (Complex.I * (ω : ℂ) * ((losInterference M b h G Rmax ω' : ℝ) : ℂ)) ∂P := by
    rw [MeasureTheory.charFun_apply_real, integral_map hI_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I))
        (P.map (losInterference M b h G Rmax)))]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    exact congrArg Complex.exp (by ring)
  have hcamp := hM.charFun_integral_eq hk_meas hk_int ω
  have hlhs_eq : ∫ ω', Complex.exp (Complex.I * (ω : ℂ) *
      ((losInterference M b h G Rmax ω' : ℝ) : ℂ)) ∂P =
      ∫ ω', Complex.exp (Complex.I * (ω : ℂ) *
        ((∫ p, pathLossKernel b h G Rmax p ∂M ω' : ℝ) : ℂ)) ∂P := by
    simp only [losInterference_def, ProbabilityTheory.shotNoise_def]
  rw [h_map, hlhs_eq, hcamp]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp [planarMarkedIntensity_def]
  · have hint_vol := integrable_campbell_kernel hb hint_β h hG hMG Rmax ω
    rw [planarMarkedIntensity_def, Measure.prod_smul_left, integral_smul_measure,
      ENNReal.toReal_ofReal hlam, Complex.real_smul, integral_prod _ hint_vol]

/-- Polar-coordinate decomposition of Campbell's characteristic function on a finite disk
`Rmax = ENNReal.ofReal R_max` (`0 ≤ R_max`), using `u` outermost and `(r, φ)` innermost. -/
theorem charFun_losInterference_disk_eq_polar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    {R_max : ℝ} (hR : 0 ≤ R_max) (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M b h G (ENNReal.ofReal R_max))) ω =
      Complex.exp ((lam : ℂ) * ∫ u : ℝ, (∫ r in (0 : ℝ)..R_max,
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∂μβ) := by
  rw [charFun_losInterference_eq_campbell hlam hb hM hint_β h hG hMG (ENNReal.ofReal R_max) ω]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  · have hint_vol := integrable_campbell_kernel hb hint_β h hG hMG (ENNReal.ofReal R_max) ω
    rw [← integral_prod _ hint_vol, integral_prod_symm _ hint_vol]
    congr 1
    refine integral_congr_ae (hint_vol.prod_left_ae.mono fun u hu ↦ ?_)
    dsimp only
    have h_polar := hu.integral_eq_integral_circleMap 0
    rw [h_polar]
    have h_vanish : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioc 0 R_max →
        r • (∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1)) =
          0 := by
      intro r hr hr_not
      have hr_gt : R_max < r := by
        by_contra hle
        exact hr_not ⟨hr, not_lt.mp hle⟩
      have h0 : ∀ φ, pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) = 0 := by
        intro φ
        rw [pathLossKernel_def, ite_eq_right]
        intro hle
        simp only [norm_circleMap_zero, abs_of_pos hr] at hle
        exact False.elim (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr_gt) hle)
      simp [h0]
    have h_Ioi : (∫ r in Ioi (0 : ℝ), r • ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1)) =
        ∫ r in Ioc (0 : ℝ) R_max, r • ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases h0 : 0 < r
      · by_cases hmem : r ∈ Ioc 0 R_max
        · simp [mem_Ioi.mpr h0, hmem]
        · simp only [indicator_of_mem (mem_Ioi.mpr h0), indicator_of_notMem hmem,
            h_vanish r h0 hmem]
      · have hmem : r ∉ Ioc 0 R_max := fun h ↦ h0 h.1
        simp [show r ∉ Ioi (0 : ℝ) from h0, hmem]
    rw [h_Ioi, ← intervalIntegral.integral_of_le hR]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hR] at hr
    rw [Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hle : ENNReal.ofReal r ≤ ENNReal.ofReal R_max := ENNReal.ofReal_le_ofReal hr.2
    simp only [pathLossKernel_def, norm_circleMap_zero, abs_of_pos hr.1, hle, ↓reduceIte]

/-- Polar-coordinate decomposition of Campbell's characteristic function on the full plane
`Rmax = ⊤`. -/
theorem charFun_losInterference_top_eq_polar {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {G : ℂ → ℝ} (hG : Measurable G) {MG : ℝ} (hMG : ∀ z, |G z| ≤ MG)
    (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M b h G ⊤)) ω =
      Complex.exp ((lam : ℂ) * ∫ u : ℝ, (∫ r in Ioi (0 : ℝ),
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∂μβ) := by
  rw [charFun_losInterference_eq_campbell hlam hb hM hint_β h hG hMG ⊤ ω]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  · have hint_vol := integrable_campbell_kernel hb hint_β h hG hMG ⊤ ω
    rw [← integral_prod _ hint_vol, integral_prod_symm _ hint_vol]
    congr 1
    refine integral_congr_ae (hint_vol.prod_left_ae.mono fun u hu ↦ ?_)
    dsimp only
    rw [hu.integral_eq_integral_circleMap 0]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    simp [pathLossKernel_def, norm_circleMap_zero, abs_of_pos hr]

/-- Sector Campbell characteristic function (`CF.tex:25`, `eq:Campbell`): when interference is
restricted to an angular sector `S ⊆ Ioc (-π) π` of Lebesgue measure `Δφ` and depends radially on
`G_sec r`, `Ψ_{I_k}(ω) = exp(-Δφ λ ∫_{r > 0} [1 - Ψ_{|β|²}(ω G_sec(r)² / (r²+h²)^b)] r dr)`. -/
theorem charFun_losInterference_sector_eq_campbell {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    (h : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (hS_sub : S ⊆ Ioc (-Real.pi) Real.pi)
    {G_sec : ℝ → ℝ} (hG_sec : Measurable G_sec) {MG : ℝ} (hMG : ∀ r, |G_sec r| ≤ MG)
    (ω : ℝ) :
    let _ := Classical.propDecidable
    let G : ℂ → ℝ := fun z ↦ if Complex.arg z ∈ S then G_sec ‖z‖ else 0
    MeasureTheory.charFun (P.map (losInterference M b h G ⊤)) ω =
      Complex.exp (-((volume.real S * lam : ℝ) : ℂ) * ∫ r in Ioi (0 : ℝ),
        (r : ℂ) * (1 - ∫ u : ℝ,
          Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)) := by
  intro _ G
  have hG_meas : Measurable G := by
    dsimp only [G]
    exact Measurable.ite (hS.preimage Complex.measurable_arg)
      (hG_sec.comp continuous_norm.measurable) measurable_const
  have hG_bd : ∀ z, |G z| ≤ max MG 0 := fun z ↦ by
    dsimp only [G]
    split_ifs
    · exact (hMG ‖z‖).trans (le_max_left _ _)
    · simp
  rw [charFun_losInterference_eq_campbell hlam hb hM hint_β h hG_meas hG_bd ⊤ ω]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  · have hint_vol := integrable_campbell_kernel hb hint_β h hG_meas hG_bd ⊤ ω
    have h_polar := hint_vol.integral_prod_left.integral_eq_integral_circleMap 0
    have h_fub :
        (∫ z : ℂ, ∫ u : ℝ,
          (Complex.exp (Complex.I * (ω : ℂ) * ((pathLossKernel b h G ⊤ (z, u) : ℝ) : ℂ)) - 1)
            ∂μβ ∂volume) =
          ∫ r in Ioi (0 : ℝ), (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi, ∫ u : ℝ,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) ∂μβ := by
      rw [h_polar]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [Complex.real_smul]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp [pathLossKernel_def, norm_circleMap_zero, abs_of_pos hr]
    rw [h_fub]
    have h_in : EqOn
        (fun r : ℝ ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi, ∫ u : ℝ,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) ∂μβ)
        (fun r : ℝ ↦ -((volume.real S : ℝ) : ℂ) * ((r : ℂ) * (1 - ∫ u : ℝ,
          Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ)))
        (Ioi 0) := by
      intro r (hr : 0 < r)
      let c_r : ℂ := ∫ u : ℝ,
        Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) ∂μβ
      have hint_exp : Integrable (fun u : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
          ((max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))) μβ := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
        rw [show Complex.I * (ω : ℂ) *
              ((max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
            ((ω * (max u 0 * G_sec r ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I by
              push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      have h_u_eq : ∀ φ ∈ Ioo (-Real.pi) Real.pi,
          (∫ u : ℝ, (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) ∂μβ) =
          if φ ∈ S then -(1 - c_r) else 0 := by
        intro φ hφ
        have harg : Complex.arg (circleMap 0 r φ) = φ := by
          simpa [circleMap, Complex.exp_mul_I] using
            Complex.arg_mul_cos_add_sin_mul_I hr ⟨hφ.1, hφ.2.le⟩
        have hnorm : ‖circleMap 0 r φ‖ = r := by
          simp [norm_circleMap_zero, abs_of_pos hr]
        dsimp only [G]
        rw [harg, hnorm]
        split_ifs
        · rw [integral_sub hint_exp (integrable_const 1), integral_const, Complex.real_smul,
            measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one, one_mul]
          dsimp only [c_r]
          ring
        · simp
      have h_ang :
          (∫ φ in (-Real.pi)..Real.pi, ∫ u : ℝ,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) ∂μβ) =
          ((volume.real S : ℝ) : ℂ) * -(1 - c_r) := by
        rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
          integral_Ioc_eq_integral_Ioo]
        have h_congr :
            (∫ φ in Ioo (-Real.pi) Real.pi, ∫ u : ℝ,
              (Complex.exp (Complex.I * (ω : ℂ) *
                ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) ∂μβ) =
            ∫ φ in Ioo (-Real.pi) Real.pi, if φ ∈ S then -(1 - c_r) else 0 :=
          setIntegral_congr_fun measurableSet_Ioo h_u_eq
        rw [h_congr, ← integral_indicator measurableSet_Ioo]
        have h_ite : (fun φ : ℝ ↦ (Ioo (-Real.pi) Real.pi).indicator
            (fun φ' ↦ if φ' ∈ S then -(1 - c_r) else 0) φ) =
            fun φ ↦ (S ∩ Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ -(1 - c_r)) φ := by
          ext φ
          by_cases h1 : φ ∈ Ioo (-Real.pi) Real.pi <;> by_cases h2 : φ ∈ S <;>
            simp [h1, h2]
        rw [h_ite, integral_indicator (hS.inter measurableSet_Ioo), setIntegral_const,
          Complex.real_smul]
        have h_vol : volume.real (S ∩ Ioo (-Real.pi) Real.pi) = volume.real S := by
          have h_ae : (S ∩ Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume] S := by
            have hsub_ae : Ioo (-Real.pi) Real.pi =ᵐ[volume] Ioc (-Real.pi) Real.pi :=
              Ioo_ae_eq_Ioc
            filter_upwards [hsub_ae] with φ hφ
            by_cases hφS : φ ∈ S
            · have hφ_ioc : φ ∈ Ioc (-Real.pi) Real.pi := hS_sub hφS
              simp [hφS, hφ, hφ_ioc]
            · simp [hφS]
          exact measureReal_congr h_ae
        rw [h_vol]
      dsimp only
      rw [h_ang]
      dsimp only [c_r]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h_in, integral_const_mul]
    push_cast
    ring

/-! ### Radial substitution `t = |ω| / (r^2 + h^2)^b` (`CF.tex:28-30`) -/

/-- Radial substitution `t = |ω| / (r^2 + h^2)^b` (`CF.tex:28-30`) over a finite annulus `[ρ₁, ρ₂]`
with `h ≠ 0 ∨ 0 < ρ₁`. Works for arbitrary `H : ℝ → ℂ` with no continuity assumption. -/
theorem radial_substitution_annulus {b h ω ρ₁ ρ₂ : ℝ} (hb : 1 < b) (hω : ω ≠ 0)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) (hh : h ≠ 0 ∨ 0 < ρ₁) (H : ℝ → ℂ) :
    ∫ r in ρ₁..ρ₂, (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b) =
      ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        ∫ t in (|ω| / (ρ₂ ^ 2 + h ^ 2) ^ b)..(|ω| / (ρ₁ ^ 2 + h ^ 2) ^ b),
          H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hω_pos : 0 < |ω| := abs_pos.mpr hω
  let f : ℝ → ℝ := fun r ↦ |ω| * (r ^ 2 + h ^ 2) ^ (-b)
  let f' : ℝ → ℝ := fun r ↦ -2 * b * |ω| * r * (r ^ 2 + h ^ 2) ^ (-b - 1)
  have hden_pos : ∀ r ∈ Icc ρ₁ ρ₂, 0 < r ^ 2 + h ^ 2 := by
    intro r hr
    rcases hh with hh_ne | hρ_pos
    · positivity
    · have hr_pos : 0 < r := hρ_pos.trans_le hr.1
      positivity
  have hf_cont : ContinuousOn f (uIcc ρ₁ ρ₂) := by
    rw [uIcc_of_le hρ]
    refine continuousOn_const.mul (ContinuousOn.rpow (by fun_prop) continuousOn_const ?_)
    intro r hr
    exact Or.inl (hden_pos r hr).ne'
  have hf_deriv : ∀ r ∈ Ioo (min ρ₁ ρ₂) (max ρ₁ ρ₂), HasDerivAt f (f' r) r := by
    intro r hr
    rw [min_eq_left hρ, max_eq_right hρ] at hr
    have hr_pos : 0 < r ^ 2 + h ^ 2 := hden_pos r (Ioo_subset_Icc_self hr)
    have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 + h ^ 2) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).add_const (h ^ 2))
    have hpow := (HasDerivAt.rpow_const hinner (p := -b) (Or.inl hr_pos.ne')).const_mul |ω|
    refine hpow.congr_deriv ?_
    dsimp only [f']
    ring
  have hf'_nonpos : ∀ r ∈ Ioo (min ρ₁ ρ₂) (max ρ₁ ρ₂), f' r ≤ 0 := by
    intro r hr
    rw [min_eq_left hρ, max_eq_right hρ] at hr
    have hr_nonneg : 0 ≤ r := hρ₁.trans hr.1.le
    have hd_nonneg : 0 ≤ (r ^ 2 + h ^ 2) ^ (-b - 1) :=
      Real.rpow_nonneg (hden_pos r (Ioo_subset_Icc_self hr)).le _
    dsimp only [f']
    nlinarith [mul_nonneg (mul_nonneg hb0.le hω_pos.le) (mul_nonneg hr_nonneg hd_nonneg)]
  let g : ℝ → ℂ := fun t ↦ H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ)
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos (g := g) hf_cont hf_deriv
    hf'_nonpos
  have hfρ₁ : f ρ₁ = |ω| / (ρ₁ ^ 2 + h ^ 2) ^ b := by
    dsimp only [f]
    rw [Real.rpow_neg (hden_pos ρ₁ (left_mem_Icc.mpr hρ)).le, div_eq_mul_inv]
  have hfρ₂ : f ρ₂ = |ω| / (ρ₂ ^ 2 + h ^ 2) ^ b := by
    dsimp only [f]
    rw [Real.rpow_neg (hden_pos ρ₂ (right_mem_Icc.mpr hρ)).le, div_eq_mul_inv]
  rw [hfρ₁, hfρ₂] at hsub
  have h_eq : EqOn (fun r : ℝ ↦ (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b))
      (fun r : ℝ ↦ ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) * (-(f' r • g (f r)))) (Ioc ρ₁ ρ₂) := by
    intro r hr
    dsimp only
    have hr_pos : 0 < r := hρ₁.trans_lt hr.1
    have hsq_pos : 0 < r ^ 2 + h ^ 2 := hden_pos r (Ioc_subset_Icc_self hr)
    have hfr_pos : 0 < f r := mul_pos hω_pos (Real.rpow_pos_of_pos hsq_pos _)
    have hf_div : |ω| / (r ^ 2 + h ^ 2) ^ b = f r := by
      dsimp only [f]
      rw [Real.rpow_neg hsq_pos.le, div_eq_mul_inv]
    rw [hf_div, Complex.real_smul]
    dsimp only [g]
    have hcpow : (f r : ℂ) ^ (b⁻¹ + 1 : ℂ) = ((f r ^ (b⁻¹ + 1) : ℝ) : ℂ) := by
      rw [show (b⁻¹ + 1 : ℂ) = ((b⁻¹ + 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow hfr_pos.le]
    rw [hcpow]
    have hfr_pow : f r ^ (b⁻¹ + 1) = |ω| ^ (b⁻¹ + 1) * (r ^ 2 + h ^ 2) ^ (-b - 1) := by
      dsimp only [f]
      rw [Real.mul_rpow hω_pos.le (Real.rpow_nonneg hsq_pos.le _),
        ← Real.rpow_mul hsq_pos.le]
      congr 1
      congr 1
      field_simp [hb0.ne']
      ring
    have hcoeff : (b⁻¹ / 2 * |ω| ^ b⁻¹) * (-f' r) / f r ^ (b⁻¹ + 1) = r := by
      rw [hfr_pow]
      have hω_split : |ω| ^ (b⁻¹ + 1) = |ω| ^ b⁻¹ * |ω| := by
        rw [Real.rpow_add hω_pos, Real.rpow_one]
      have hω_ne : |ω| ^ b⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hω_pos _).ne'
      have hd_ne : (r ^ 2 + h ^ 2) ^ (-b - 1) ≠ 0 := (Real.rpow_pos_of_pos hsq_pos _).ne'
      rw [hω_split]
      dsimp only [f']
      field_simp [hb0.ne', hω_pos.ne', hω_ne, hd_ne]
    have hcoeffC : ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) * (-((f' r : ℝ) : ℂ)) /
        ((f r ^ (b⁻¹ + 1) : ℝ) : ℂ) = (r : ℂ) := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_div]
      exact congrArg Complex.ofReal hcoeff
    calc
      (r : ℂ) * H (f r) =
          (((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) * (-((f' r : ℝ) : ℂ)) /
            ((f r ^ (b⁻¹ + 1) : ℝ) : ℂ)) * H (f r) := by rw [hcoeffC]
      _ = ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
            -((f' r : ℂ) * (H (f r) / ((f r ^ (b⁻¹ + 1) : ℝ) : ℂ))) := by ring
  have h_congr :
      ∫ r in ρ₁..ρ₂, (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b) =
        ∫ r in ρ₁..ρ₂, ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) * (-(f' r • g (f r))) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hρ] at hr
    exact h_eq hr
  rw [h_congr, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    show (∫ r in ρ₁..ρ₂, f' r • g (f r)) = ∫ u in (|ω| / (ρ₁ ^ 2 + h ^ 2) ^ b)..
      (|ω| / (ρ₂ ^ 2 + h ^ 2) ^ b), g u from hsub,
    intervalIntegral.integral_symm, neg_neg]

/-- Half-line radial substitution `t = |ω| / (r^2 + h^2)^b` on `Ioi 0` when `h ≠ 0`. -/
theorem radial_substitution_Ioi {b h ω : ℝ} (hb : 1 < b) (hω : ω ≠ 0) (hh : h ≠ 0)
    {H : ℝ → ℂ} (hH_int : IntegrableOn (fun r : ℝ ↦ (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b))
      (Ioi 0))
    (hHt_int : IntervalIntegrable (fun t : ℝ ↦ H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ)) volume 0
      (|ω| / (h ^ 2) ^ b)) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b) =
      ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(|ω| / (h ^ 2) ^ b), H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ) := by
  have h_lhs : Tendsto
      (fun R : ℝ ↦ ∫ r in (0 : ℝ)..R, (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b))
      atTop (𝓝 (∫ r in Ioi (0 : ℝ), (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hH_int tendsto_id
  have h_rhs_tend : Tendsto
      (fun R : ℝ ↦ ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        ∫ t in (|ω| / (R ^ 2 + h ^ 2) ^ b)..(|ω| / (h ^ 2) ^ b),
          H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))
      atTop (𝓝 (((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(|ω| / (h ^ 2) ^ b), H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))) := by
    have h_end : Tendsto (fun R : ℝ ↦ |ω| / (R ^ 2 + h ^ 2) ^ b) atTop (𝓝 0) := by
      have h_pow : Tendsto (fun R : ℝ ↦ (R ^ 2 + h ^ 2) ^ b) atTop atTop :=
        (tendsto_rpow_atTop (zero_lt_one.trans hb)).comp
          (((tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.div_atTop h_pow
    have h_prim : ContinuousOn
        (fun a : ℝ ↦ ∫ t in a..(|ω| / (h ^ 2) ^ b), H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))
        (Icc 0 (|ω| / (h ^ 2) ^ b)) := by
      have h_sub : ContinuousOn
          (fun a : ℝ ↦ (∫ t in (0 : ℝ)..(|ω| / (h ^ 2) ^ b), H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ)) -
            ∫ t in (0 : ℝ)..a, H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))
          (Icc 0 (|ω| / (h ^ 2) ^ b)) := by
        refine continuousOn_const.sub ?_
        simpa [uIcc_of_le (by positivity : 0 ≤ |ω| / (h ^ 2) ^ b)] using
          intervalIntegral.continuousOn_primitive_interval' hHt_int
            (left_mem_uIcc (a := (0 : ℝ)) (b := |ω| / (h ^ 2) ^ b))
      refine h_sub.congr fun a ha ↦ ?_
      dsimp only
      have h1 := hHt_int.mono_set (uIcc_subset_uIcc (left_mem_uIcc)
        (by rw [uIcc_of_le (by positivity : 0 ≤ |ω| / (h ^ 2) ^ b)]; exact ha))
      have h2 := hHt_int.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le (by positivity : 0 ≤ |ω| / (h ^ 2) ^ b)]; exact ha) right_mem_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_sub_cancel_left]
    have h_ev : ∀ᶠ R : ℝ in atTop, |ω| / (R ^ 2 + h ^ 2) ^ b ∈ Icc 0 (|ω| / (h ^ 2) ^ b) := by
      filter_upwards with R
      refine ⟨by positivity, div_le_div_of_nonneg_left (abs_nonneg ω)
        (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hh) _)
        (Real.rpow_le_rpow (sq_nonneg h) (le_add_of_nonneg_left (sq_nonneg R))
          (zero_lt_one.trans hb).le)⟩
    have h_int_lim : Tendsto
        (fun R : ℝ ↦ ∫ t in (|ω| / (R ^ 2 + h ^ 2) ^ b)..(|ω| / (h ^ 2) ^ b),
          H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))
        atTop (𝓝 (∫ t in (0 : ℝ)..(|ω| / (h ^ 2) ^ b), H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ))) := by
      refine (h_prim.continuousWithinAt (left_mem_Icc.mpr (by positivity))).tendsto.comp ?_
      exact tendsto_nhdsWithin_iff.mpr ⟨h_end, h_ev⟩
    exact tendsto_const_nhds.mul h_int_lim
  have h_eq : ∀ᶠ R : ℝ in atTop,
      (∫ r in (0 : ℝ)..R, (r : ℂ) * H (|ω| / (r ^ 2 + h ^ 2) ^ b)) =
        ((b⁻¹ / 2 * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          ∫ t in (|ω| / (R ^ 2 + h ^ 2) ^ b)..(|ω| / (h ^ 2) ^ b),
            H t / (t : ℂ) ^ (b⁻¹ + 1 : ℂ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    simpa using radial_substitution_annulus hb hω le_rfl hR (Or.inl hh) H
  exact tendsto_nhds_unique (h_lhs.congr' h_eq) h_rhs_tend

/-! ### Finite-disk Campbell validity for all `b` and `b = 1` full-plane divergence -/

/-- Kingman `L¹` integrability of `min |pathLossKernel b h G (ENNReal.ofReal R_max) ·| 1` on any
finite disk `‖z‖ ≤ R_max` (`0 ≤ R_max`) for **arbitrary** path-loss exponent `b : ℝ` (including
`b = 1` in `SystemModel.tex:14`), arbitrary height `h : ℝ`, any measurable `G`, and any
probability measure `μβ` (with no moment or bounded-gain assumption). -/
theorem integrable_min_pathLossKernel_finiteDisk {lam : ℝ} (_hlam : 0 ≤ lam) (b h : ℝ)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] {G : ℂ → ℝ} (hG : Measurable G)
    {R_max : ℝ} (hR : 0 ≤ R_max) :
    Integrable (fun p : ℂ × ℝ ↦ min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1)
      (planarMarkedIntensity lam μβ) := by
  have hmeas : Measurable (fun p : ℂ × ℝ ↦
      min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1) :=
    (continuous_abs.measurable.comp
      (measurable_pathLossKernel hG (ENNReal.ofReal R_max))).min measurable_const
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hnn : ∀ p : ℂ × ℝ, 0 ≤ min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1 :=
    fun _ ↦ le_min (abs_nonneg _) zero_le_one
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), planarMarkedIntensity_def]
  have hmeas_enn : Measurable fun p : ℂ × ℝ ↦
      ENNReal.ofReal (min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1) :=
    ENNReal.measurable_ofReal.comp hmeas
  rw [lintegral_prod_symm _ hmeas_enn.aemeasurable]
  have h_inner : ∀ u : ℝ,
      ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G (ENNReal.ofReal R_max) (z, u)| 1)
          ∂(ENNReal.ofReal lam • volume) ≤
        ENNReal.ofReal lam * volume (Metric.closedBall (0 : ℂ) R_max) := by
    intro u
    rw [lintegral_smul_measure, smul_eq_mul]
    gcongr
    calc
      ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel b h G (ENNReal.ofReal R_max) (z, u)| 1)
          ∂volume
          ≤ ∫⁻ z : ℂ, (Metric.closedBall (0 : ℂ) R_max).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
              ∂volume := by
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R_max
        · rw [Set.indicator_of_mem hz]
          exact ENNReal.ofReal_le_one.mpr (min_le_right _ _)
        · rw [Set.indicator_of_notMem hz]
          have hgt : R_max < ‖z‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hz
          have hlt : ENNReal.ofReal R_max < ENNReal.ofReal ‖z‖ :=
            (ENNReal.ofReal_lt_ofReal_iff (hR.trans_lt hgt)).mpr hgt
          have h0 : pathLossKernel b h G (ENNReal.ofReal R_max) (z, u) = 0 := by
            rw [pathLossKernel_def, ite_eq_right]
            exact fun hle ↦ False.elim (not_le_of_gt hlt hle)
          simp [h0]
      _ = volume (Metric.closedBall (0 : ℂ) R_max) := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
  have hfin : ENNReal.ofReal lam * volume (Metric.closedBall (0 : ℂ) R_max) < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall (0 : ℂ) R_max).measure_lt_top
  calc
    ∫⁻ u : ℝ, ∫⁻ z : ℂ,
        ENNReal.ofReal (min |pathLossKernel b h G (ENNReal.ofReal R_max) (z, u)| 1)
          ∂(ENNReal.ofReal lam • volume) ∂μβ
        ≤ ∫⁻ _ : ℝ, ENNReal.ofReal lam * volume (Metric.closedBall (0 : ℂ) R_max) ∂μβ :=
      lintegral_mono h_inner
    _ = ENNReal.ofReal lam * volume (Metric.closedBall (0 : ℂ) R_max) := by
      simp [measure_univ]
    _ < ⊤ := hfin

/-- Almost-sure sample-path integrability of `pathLossKernel` on any finite disk `‖z‖ ≤ R_max`
(`0 ≤ R_max`) for **arbitrary** `b : ℝ` (including `b = 1`). -/
theorem ae_integrable_pathLossKernel_finiteDisk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℂ × ℝ)} {lam : ℝ} (hlam : 0 ≤ lam) (b h : ℝ)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    {G : ℂ → ℝ} (hG : Measurable G) {R_max : ℝ} (hR : 0 ≤ R_max) :
    ∀ᵐ ω ∂P, Integrable (fun p ↦ pathLossKernel b h G (ENNReal.ofReal R_max) p) (M ω) :=
  hM.ae_integrable_of_integrable_min (measurable_pathLossKernel hG (ENNReal.ofReal R_max))
    (integrable_min_pathLossKernel_finiteDisk hlam b h hG hR)

/-- Product-measure `L¹` integrability of Campbell's exponential kernel `exp(i ω K(z, u)) - 1`
under `(volume : Measure ℂ).prod μβ` on any finite disk `‖z‖ ≤ R_max` (`0 ≤ R_max`) for
**arbitrary** `b : ℝ` (including `b = 1`), any measurable `G`, and any `IsProbabilityMeasure μβ`. -/
theorem integrable_campbell_kernel_finiteDisk (b h : ℝ) {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    {G : ℂ → ℝ} (hG : Measurable G) {R_max : ℝ} (hR : 0 ≤ R_max) (ω : ℝ) :
    Integrable (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) *
        ((pathLossKernel b h G (ENNReal.ofReal R_max) p : ℝ) : ℂ)) - 1)
      ((volume : Measure ℂ).prod μβ) := by
  have hk_meas : Measurable (pathLossKernel b h G (ENNReal.ofReal R_max)) :=
    measurable_pathLossKernel hG (ENNReal.ofReal R_max)
  have hk_int : Integrable (fun p ↦ min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1)
      (planarMarkedIntensity 1 μβ) :=
    integrable_min_pathLossKernel_finiteDisk zero_le_one b h hG hR
  have hF_meas : Measurable (fun p : ℂ × ℝ ↦
      -Complex.I * (ω : ℂ) * (pathLossKernel b h G (ENNReal.ofReal R_max) p : ℂ)) :=
    measurable_const.mul hk_meas.complex_ofReal
  have hF_int_min : Integrable (fun p : ℂ × ℝ ↦
      min ‖-Complex.I * (ω : ℂ) * (pathLossKernel b h G (ENNReal.ofReal R_max) p : ℂ)‖ 1)
      (planarMarkedIntensity 1 μβ) := by
    refine (hk_int.const_mul (max |ω| 1)).mono'
      (hF_meas.norm.min measurable_const).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one),
      show ‖-Complex.I * (ω : ℂ) * (pathLossKernel b h G (ENNReal.ofReal R_max) p : ℂ)‖ =
        |ω| * |pathLossKernel b h G (ENNReal.ofReal R_max) p| by
        simp [Complex.norm_real, Real.norm_eq_abs]]
    rcases le_total |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1 with hp | hp
    · rw [min_eq_left hp]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right (le_max_left |ω| 1) (abs_nonneg _))
    · rw [min_eq_right hp, mul_one]
      exact (min_le_right _ _).trans (le_max_right |ω| 1)
  have hF_int : Integrable (fun p : ℂ × ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) *
        ((pathLossKernel b h G (ENNReal.ofReal R_max) p : ℝ) : ℂ)) - 1)
      (planarMarkedIntensity 1 μβ) := by
    refine (integrable_cexp_neg_sub_one_of_integrable_min hF_meas (fun _ ↦ by simp)
      hF_int_min).congr (ae_of_all _ fun p ↦ ?_)
    simp only [neg_mul, neg_neg]
  simpa [planarMarkedIntensity_def] using hF_int

/-- Finite-disk Campbell characteristic function formula (`CF.tex:25`, `eq:Campbell`) holding for
**arbitrary** `b : ℝ` (including `b = 1` in `SystemModel.tex:14`), any measurable `G`, and any
probability measure `μβ`. -/
theorem charFun_losInterference_disk_eq_campbell_of_finiteDisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam : ℝ} (hlam : 0 ≤ lam) (b h : ℝ)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    {G : ℂ → ℝ} (hG : Measurable G) {R_max : ℝ} (hR : 0 ≤ R_max) (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M b h G (ENNReal.ofReal R_max))) ω =
      Complex.exp ((lam : ℂ) * ∫ z : ℂ, (∫ u : ℝ,
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((pathLossKernel b h G (ENNReal.ofReal R_max) (z, u) : ℝ) : ℂ)) - 1)
          ∂μβ) ∂volume) := by
  let _ := hM.isProbabilityMeasure
  have hI_meas : Measurable (losInterference M b h G (ENNReal.ofReal R_max)) :=
    measurable_losInterference hM.measurable b h hG (ENNReal.ofReal R_max)
  have hk_meas : Measurable (pathLossKernel b h G (ENNReal.ofReal R_max)) :=
    measurable_pathLossKernel hG (ENNReal.ofReal R_max)
  have hk_int : Integrable (fun p ↦ min |pathLossKernel b h G (ENNReal.ofReal R_max) p| 1)
      (planarMarkedIntensity lam μβ) :=
    integrable_min_pathLossKernel_finiteDisk hlam b h hG hR
  have h_map : MeasureTheory.charFun (P.map (losInterference M b h G (ENNReal.ofReal R_max))) ω =
      ∫ ω', Complex.exp (Complex.I * (ω : ℂ) *
        ((losInterference M b h G (ENNReal.ofReal R_max) ω' : ℝ) : ℂ)) ∂P := by
    rw [MeasureTheory.charFun_apply_real, integral_map hI_meas.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp ((ω : ℂ) * (x : ℂ) * Complex.I))
        (P.map (losInterference M b h G (ENNReal.ofReal R_max))))]
    refine integral_congr_ae (ae_of_all _ fun ω' ↦ ?_)
    exact congrArg Complex.exp (by ring)
  have hcamp := hM.charFun_integral_eq hk_meas hk_int ω
  have hlhs_eq : ∫ ω', Complex.exp (Complex.I * (ω : ℂ) *
      ((losInterference M b h G (ENNReal.ofReal R_max) ω' : ℝ) : ℂ)) ∂P =
      ∫ ω', Complex.exp (Complex.I * (ω : ℂ) *
        ((∫ p, pathLossKernel b h G (ENNReal.ofReal R_max) p ∂M ω' : ℝ) : ℂ)) ∂P := by
    simp only [losInterference_def, ProbabilityTheory.shotNoise_def]
  rw [h_map, hlhs_eq, hcamp]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp [planarMarkedIntensity_def]
  · have hint_vol := integrable_campbell_kernel_finiteDisk b h (μβ := μβ) hG hR ω
    rw [planarMarkedIntensity_def, Measure.prod_smul_left, integral_smul_measure,
      ENNReal.toReal_ofReal hlam, Complex.real_smul, integral_prod _ hint_vol]

/-- Finite-disk polar-coordinate decomposition of Campbell's characteristic function holding for
**arbitrary** `b : ℝ` (including `b = 1`), any measurable `G`, and any `IsProbabilityMeasure μβ`. -/
theorem charFun_losInterference_disk_eq_polar_of_finiteDisk {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam : ℝ} (hlam : 0 ≤ lam) (b h : ℝ)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ]
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam μβ))
    {G : ℂ → ℝ} (hG : Measurable G) {R_max : ℝ} (hR : 0 ≤ R_max) (ω : ℝ) :
    MeasureTheory.charFun (P.map (losInterference M b h G (ENNReal.ofReal R_max))) ω =
      Complex.exp ((lam : ℂ) * ∫ u : ℝ, (∫ r in (0 : ℝ)..R_max,
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * G (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) ∂μβ) := by
  rw [charFun_losInterference_disk_eq_campbell_of_finiteDisk hlam b h hM hG hR ω]
  congr 1
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  · have hint_vol := integrable_campbell_kernel_finiteDisk b h (μβ := μβ) hG hR ω
    rw [← integral_prod _ hint_vol, integral_prod_symm _ hint_vol]
    congr 1
    refine integral_congr_ae (hint_vol.prod_left_ae.mono fun u hu ↦ ?_)
    dsimp only
    rw [hu.integral_eq_integral_circleMap 0]
    have h_vanish : ∀ r ∈ Ioi (0 : ℝ), r ∉ Ioc 0 R_max →
        r • (∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1)) =
          0 := by
      intro r hr hr_not
      have hr_gt : R_max < r := by
        by_contra hle
        exact hr_not ⟨hr, not_lt.mp hle⟩
      have h0 : ∀ φ, pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) = 0 := by
        intro φ
        rw [pathLossKernel_def, ite_eq_right]
        intro hle
        simp only [norm_circleMap_zero, abs_of_pos hr] at hle
        exact False.elim (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hr_gt) hle)
      simp [h0]
    have h_Ioi : (∫ r in Ioi (0 : ℝ), r • ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1)) =
        ∫ r in Ioc (0 : ℝ) R_max, r • ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((pathLossKernel b h G (ENNReal.ofReal R_max) (circleMap 0 r φ, u) : ℝ) : ℂ)) - 1) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      by_cases h0 : 0 < r
      · by_cases hmem : r ∈ Ioc 0 R_max
        · simp [mem_Ioi.mpr h0, hmem]
        · simp only [indicator_of_mem (mem_Ioi.mpr h0), indicator_of_notMem hmem,
            h_vanish r h0 hmem]
      · have hmem : r ∉ Ioc 0 R_max := fun h ↦ h0 h.1
        simp [show r ∉ Ioi (0 : ℝ) from h0, hmem]
    rw [h_Ioi, ← intervalIntegral.integral_of_le hR]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
    rw [uIoc_of_le hR] at hr
    rw [Complex.real_smul]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    have hle : ENNReal.ofReal r ≤ ENNReal.ofReal R_max := ENNReal.ofReal_le_ofReal hr.2
    simp only [pathLossKernel_def, norm_circleMap_zero, abs_of_pos hr.1, hle, ↓reduceIte]

private lemma lintegral_Ioi_r_inv_eq_top {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∫⁻ r in Ioi R₀, ENNReal.ofReal r⁻¹ ∂volume = ⊤ := by
  by_contra hne
  have hfin : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioi R₀) := by
    refine ⟨measurable_inv.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
      inv_nonneg.mpr (hR₀.le.trans (le_of_lt hr)))]
    exact lt_top_iff_ne_top.mpr hne
  have hpow : IntegrableOn (fun r : ℝ ↦ r ^ (-1 : ℝ)) (Ioi R₀) :=
    hfin.congr_fun (fun r _ ↦ (Real.rpow_neg_one r).symm) measurableSet_Ioi
  rw [integrableOn_Ioi_rpow_iff hR₀] at hpow
  linarith

/-- Full-plane divergence at `b = 1`: when `Rmax = ⊤`, `0 < lam`, `0 < βSq`, and `G ≡ 1`,
the Kingman integrand `min |pathLossKernel 1 h G ⊤ p| 1` fails to be integrable under
`planarMarkedIntensity lam (Measure.dirac βSq)`, demonstrating why `1 < b` is required for
untruncated planar shot-noise interference. -/
theorem not_integrable_min_pathLossKernel_one_top {lam h βSq : ℝ} (hlam : 0 < lam)
    (hβ : 0 < βSq) :
    ¬ Integrable (fun p : ℂ × ℝ ↦ min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ p| 1)
      (planarMarkedIntensity lam (Measure.dirac βSq)) := by
  intro hint
  have hmeas_enn : Measurable fun p : ℂ × ℝ ↦
      ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ p| 1) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp (measurable_pathLossKernel measurable_const ⊤)).min
        measurable_const)
  have hfin : ∫⁻ p : ℂ × ℝ, ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ p| 1)
      ∂planarMarkedIntensity lam (Measure.dirac βSq) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦
      le_min (abs_nonneg _) zero_le_one)).mp hint.hasFiniteIntegral
  rw [planarMarkedIntensity_def, lintegral_prod_symm _ hmeas_enn.aemeasurable,
    lintegral_dirac' _ hmeas_enn.lintegral_prod_left', lintegral_smul_measure, smul_eq_mul] at hfin
  have hvol_fin : ∫⁻ z : ℂ, ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (z, βSq)| 1)
      ∂volume < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne'] at hfin
    exact lt_irrefl ⊤ hfin
  rw [← Complex.lintegral_comp_polarCoord_symm] at hvol_fin
  simp only [smul_eq_mul] at hvol_fin
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    at hvol_fin
  · have hpc_eq : ∀ r φ : ℝ, (Complex.polarCoord.symm (r, φ) : ℂ) = circleMap 0 r φ := fun r φ ↦ by
      simp [circleMap, Complex.exp_mul_I]
    let R₀ : ℝ := max 1 (max |h| (Real.sqrt βSq))
    have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h_ang : ∀ r ∈ Ioi R₀,
        ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
            ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq)| 1)
            ∂volume ≥
          ENNReal.ofReal (2 * Real.pi * (βSq / 2)) * ENNReal.ofReal r⁻¹ := by
      intro r (hr : R₀ < r)
      have hr0 : 0 < r := hR₀.trans hr
      have hh_le : h ^ 2 ≤ r ^ 2 := by
        have h1 : |h| ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
        rw [← sq_abs h]
        exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hr.le) 2
      have hβ_le : βSq ≤ r ^ 2 := by
        have h1 : Real.sqrt βSq ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
        calc
          βSq = (Real.sqrt βSq) ^ 2 := (Real.sq_sqrt hβ.le).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans hr.le) 2
      have hden_pos : 0 < r ^ 2 + h ^ 2 := by positivity
      have hle_one : βSq / (r ^ 2 + h ^ 2) ≤ 1 :=
        (div_le_one hden_pos).mpr (hβ_le.trans (le_add_of_nonneg_right (sq_nonneg _)))
      have h_lb : βSq / (2 * r ^ 2) ≤ βSq / (r ^ 2 + h ^ 2) :=
        div_le_div_of_nonneg_left hβ.le hden_pos (by linarith)
      have hmin_ge : βSq / (2 * r ^ 2) ≤
          min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r 0, βSq)| 1 := by
        have hnn : 0 ≤ βSq / (r ^ 2 + h ^ 2) := by positivity
        simp only [pathLossKernel_def, le_top, ↓reduceIte, max_eq_left hβ.le,
          norm_circleMap_zero, abs_of_pos hr0, one_pow, mul_one, Real.rpow_one,
          abs_of_nonneg hnn]
        exact le_min h_lb (h_lb.trans hle_one)
      have h_cst : ∀ φ : ℝ,
          ENNReal.ofReal r *
              ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq)| 1) ≥
            ENNReal.ofReal ((βSq / 2) * r⁻¹) := by
        intro φ
        rw [← ENNReal.ofReal_mul hr0.le]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_eq : pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq) =
            pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r 0, βSq) := by
          simp [pathLossKernel_def, norm_circleMap_zero]
        rw [h_eq]
        calc
          (βSq / 2) * r⁻¹ = r * (βSq / (2 * r ^ 2)) := by field_simp [hr0.ne']
          _ ≤ r * min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r 0, βSq)| 1 :=
            mul_le_mul_of_nonneg_left hmin_ge hr0.le
      calc
        ENNReal.ofReal (2 * Real.pi * (βSq / 2)) * ENNReal.ofReal r⁻¹
            = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((βSq / 2) * r⁻¹) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
        _ = ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((βSq / 2) * r⁻¹) ∂volume := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul, mul_comm]
        _ ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
            ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq)| 1)
            ∂volume := lintegral_mono (fun φ ↦ h_cst φ)
    have h_top : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r *
          ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq)| 1)
        ∂volume = ⊤ := by
      have h_sub : ∫⁻ r in Ioi R₀, ENNReal.ofReal (2 * Real.pi * (βSq / 2)) * ENNReal.ofReal r⁻¹
          ∂volume ≤
          ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
            ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq)| 1)
            ∂volume := by
        calc
          ∫⁻ r in Ioi R₀, ENNReal.ofReal (2 * Real.pi * (βSq / 2)) * ENNReal.ofReal r⁻¹ ∂volume
              ≤ ∫⁻ r in Ioi R₀, ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
                  ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤
                    (circleMap 0 r φ, βSq)| 1) ∂volume :=
            lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ h_ang r hr)
          _ ≤ ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
                ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤
                  (circleMap 0 r φ, βSq)| 1) ∂volume :=
            lintegral_mono_set (Ioi_subset_Ioi hR₀.le)
      rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal, lintegral_Ioi_r_inv_eq_top hR₀,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h_sub
      exact top_unique h_sub
    have h_top_p : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * ENNReal.ofReal (min |pathLossKernel 1 h (fun _ ↦ 1) ⊤
          (Complex.polarCoord.symm (r, φ), βSq)| 1) ∂volume = ⊤ := by
      simpa only [hpc_eq] using h_top
    rw [h_top_p] at hvol_fin
    exact lt_irrefl ⊤ hvol_fin
  · refine ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
      (ENNReal.measurable_ofReal.comp ?_)).aemeasurable
    have hpc_eq : ∀ q : ℝ × ℝ, (Complex.polarCoord.symm q : ℂ) = circleMap 0 q.1 q.2 :=
      fun q ↦ by simp [circleMap, Complex.exp_mul_I]
    have hcirc : Measurable fun q : ℝ × ℝ ↦ ((Complex.polarCoord.symm q : ℂ), βSq) := by
      simp_rw [hpc_eq, circleMap]
      have hm_c : Measurable fun q : ℝ × ℝ ↦
          0 + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
        fun_prop
      exact hm_c.prodMk measurable_const
    exact ((continuous_abs.measurable.comp
      ((measurable_pathLossKernel measurable_const ⊤).comp hcirc)).min measurable_const)

/-- Full-plane divergence at `b = 1`: on the untruncated plane `Rmax = ⊤` with `0 < lam`,
`0 < βSq`, and `G ≡ 1`, `losInterferenceENNReal` equals `⊤` almost surely. -/
theorem ae_losInterferenceENNReal_eq_top_of_b_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (ℂ × ℝ)} {lam h βSq : ℝ} (hlam : 0 < lam) (hβ : 0 < βSq)
    (hM : IsPoissonRandomMeasure P M (planarMarkedIntensity lam (Measure.dirac βSq))) :
    ∀ᵐ ω ∂P, losInterferenceENNReal M 1 h (fun _ ↦ 1) ⊤ ω = ⊤ := by
  let _ := hM.isProbabilityMeasure
  have hk_meas : Measurable (fun p : ℂ × ℝ ↦
      ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤ p)) :=
    ENNReal.measurable_ofReal.comp (measurable_pathLossKernel measurable_const ⊤)
  have hlap := hM.lintegral_expNeg_ennrealShotNoise
    (h := fun p (_ : Unit) ↦ ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤ p))
    (y := ()) hk_meas 1
  simp only [one_mul, ← losInterferenceENNReal_def] at hlap
  have h_top : ∫⁻ p : ℂ × ℝ,
      1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤ p)) : ℝ≥0∞)
      ∂planarMarkedIntensity lam (Measure.dirac βSq) = ⊤ := by
    have h_meas_lap : Measurable fun p : ℂ × ℝ ↦
        1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤ p)) : ℝ≥0∞) :=
      measurable_const.sub (ENNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp hk_meas))
    rw [planarMarkedIntensity_def, lintegral_prod_symm _ h_meas_lap.aemeasurable,
      lintegral_dirac' _ h_meas_lap.lintegral_prod_left', lintegral_smul_measure, smul_eq_mul]
    have hvol_top : ∫⁻ z : ℂ,
        1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤ (z, βSq))) :
          ℝ≥0∞) ∂volume = ⊤ := by
      rw [← Complex.lintegral_comp_polarCoord_symm]
      simp only [smul_eq_mul]
      rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
      · have hpc_eq : ∀ r φ : ℝ, (Complex.polarCoord.symm (r, φ) : ℂ) = circleMap 0 r φ :=
          fun r φ ↦ by simp [circleMap, Complex.exp_mul_I]
        let R₀ : ℝ := max 1 (max |h| (Real.sqrt βSq))
        have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        have h_ang : ∀ r ∈ Ioi R₀,
            ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * (1 - (ENNReal.expNeg
                (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤
                  (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ∂volume ≥
              ENNReal.ofReal (2 * Real.pi * (βSq / 4)) * ENNReal.ofReal r⁻¹ := by
          intro r (hr : R₀ < r)
          have hr0 : 0 < r := hR₀.trans hr
          have hh_le : h ^ 2 ≤ r ^ 2 := by
            have h1 : |h| ≤ R₀ := (le_max_left _ _).trans (le_max_right _ _)
            rw [← sq_abs h]
            exact pow_le_pow_left₀ (abs_nonneg _) (h1.trans hr.le) 2
          have hβ_le : βSq ≤ r ^ 2 := by
            have h1 : Real.sqrt βSq ≤ R₀ := (le_max_right _ _).trans (le_max_right _ _)
            calc
              βSq = (Real.sqrt βSq) ^ 2 := (Real.sq_sqrt hβ.le).symm
              _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans hr.le) 2
          have hden_pos : 0 < r ^ 2 + h ^ 2 := by positivity
          have hx_nn : 0 ≤ βSq / (r ^ 2 + h ^ 2) := by positivity
          have hx_le1 : βSq / (r ^ 2 + h ^ 2) ≤ 1 :=
            (div_le_one hden_pos).mpr (hβ_le.trans (le_add_of_nonneg_right (sq_nonneg _)))
          have h_exp_le : Real.exp (-(βSq / (r ^ 2 + h ^ 2))) ≤
              1 - (βSq / (r ^ 2 + h ^ 2)) / 2 := by
            have h1x : 1 + βSq / (r ^ 2 + h ^ 2) ≤ Real.exp (βSq / (r ^ 2 + h ^ 2)) := by
              linarith [Real.add_one_le_exp (βSq / (r ^ 2 + h ^ 2))]
            have hinv : Real.exp (-(βSq / (r ^ 2 + h ^ 2))) ≤
                (1 + βSq / (r ^ 2 + h ^ 2))⁻¹ := by
              rw [Real.exp_neg]
              exact inv_anti₀ (by linarith) h1x
            have hfrac : (1 + βSq / (r ^ 2 + h ^ 2))⁻¹ ≤ 1 - (βSq / (r ^ 2 + h ^ 2)) / 2 := by
              have hpos1 : 0 < 1 + βSq / (r ^ 2 + h ^ 2) := by linarith
              rw [inv_le_iff_one_le_mul₀ hpos1]
              nlinarith
            exact hinv.trans hfrac
          have h_one_sub : (βSq / (r ^ 2 + h ^ 2)) / 2 ≤
              1 - Real.exp (-(βSq / (r ^ 2 + h ^ 2))) := by linarith
          have h_lb : βSq / (4 * r ^ 2) ≤ 1 - Real.exp (-(βSq / (r ^ 2 + h ^ 2))) := by
            calc
              βSq / (4 * r ^ 2) = (βSq / (2 * r ^ 2)) / 2 := by ring
              _ ≤ (βSq / (r ^ 2 + h ^ 2)) / 2 := by
                gcongr
                linarith
              _ ≤ 1 - Real.exp (-(βSq / (r ^ 2 + h ^ 2))) := h_one_sub
          have h_cst : ∀ φ : ℝ,
              ENNReal.ofReal r * (1 - (ENNReal.expNeg (ENNReal.ofReal
                  (pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ≥
                ENNReal.ofReal ((βSq / 4) * r⁻¹) := by
            intro φ
            have hker : pathLossKernel 1 h (fun _ ↦ 1) ⊤ (circleMap 0 r φ, βSq) =
                βSq / (r ^ 2 + h ^ 2) := by
              simp [pathLossKernel_def, max_eq_left hβ.le, norm_circleMap_zero]
            rw [hker]
            have h_enn : (ENNReal.expNeg (ENNReal.ofReal (βSq / (r ^ 2 + h ^ 2))) : ℝ≥0∞) =
                ENNReal.ofReal (Real.exp (-(βSq / (r ^ 2 + h ^ 2)))) := by
              rw [ENNReal.ofReal_eq_coe_nnreal hx_nn, ENNReal.expNeg_coe]
              rfl
            rw [h_enn, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_sub _ (Real.exp_pos _).le, ← ENNReal.ofReal_mul hr0.le]
            refine ENNReal.ofReal_le_ofReal ?_
            calc
              (βSq / 4) * r⁻¹ = r * (βSq / (4 * r ^ 2)) := by field_simp [hr0.ne']
              _ ≤ r * (1 - Real.exp (-(βSq / (r ^ 2 + h ^ 2)))) :=
                mul_le_mul_of_nonneg_left h_lb hr0.le
          calc
            ENNReal.ofReal (2 * Real.pi * (βSq / 4)) * ENNReal.ofReal r⁻¹
                = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal ((βSq / 4) * r⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
            _ = ∫⁻ _ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((βSq / 4) * r⁻¹) ∂volume := by
              rw [setLIntegral_const, Real.volume_Ioo, sub_neg_eq_add, two_mul, mul_comm]
            _ ≤ ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * (1 - (ENNReal.expNeg
                (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤
                  (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ∂volume :=
              lintegral_mono (fun φ ↦ h_cst φ)
        have h_sub : ∫⁻ r in Ioi R₀, ENNReal.ofReal (2 * Real.pi * (βSq / 4)) * ENNReal.ofReal r⁻¹
            ∂volume ≤
            ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
              (1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤
                (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ∂volume := by
          calc
            ∫⁻ r in Ioi R₀, ENNReal.ofReal (2 * Real.pi * (βSq / 4)) * ENNReal.ofReal r⁻¹ ∂volume
                ≤ ∫⁻ r in Ioi R₀, ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
                    (1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤
                      (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ∂volume :=
              lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ h_ang r hr)
            _ ≤ ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r *
                  (1 - (ENNReal.expNeg (ENNReal.ofReal (pathLossKernel 1 h (fun _ ↦ 1) ⊤
                    (circleMap 0 r φ, βSq))) : ℝ≥0∞)) ∂volume :=
              lintegral_mono_set (Ioi_subset_Ioi hR₀.le)
        rw [lintegral_const_mul _ measurable_inv.ennreal_ofReal, lintegral_Ioi_r_inv_eq_top hR₀,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at h_sub
        simpa only [hpc_eq] using top_unique h_sub
      · refine ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
          (measurable_const.sub (ENNReal.continuous_coe.measurable.comp
            (ENNReal.measurable_expNeg.comp (hk_meas.comp ?_))))).aemeasurable
        have hpc_eq : ∀ q : ℝ × ℝ, (Complex.polarCoord.symm q : ℂ) = circleMap 0 q.1 q.2 :=
          fun q ↦ by simp [circleMap, Complex.exp_mul_I]
        simp_rw [hpc_eq, circleMap]
        have hm_c : Measurable fun q : ℝ × ℝ ↦
            0 + (q.1 : ℂ) * Complex.exp ((q.2 : ℂ) * Complex.I) := by
          fun_prop
        exact hm_c.prodMk measurable_const
    rw [hvol_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam).ne']
  rw [h_top, ENNReal.expNeg_top, ENNReal.coe_zero] at hlap
  have h_meas_lhs : Measurable fun ω : Ω ↦
      (ENNReal.expNeg (losInterferenceENNReal M 1 h (fun _ ↦ 1) ⊤ ω) : ℝ≥0∞) :=
    ENNReal.continuous_coe.measurable.comp (ENNReal.measurable_expNeg.comp
      (measurable_losInterferenceENNReal hM.measurable 1 h measurable_const ⊤))
  have h_ae0 := (lintegral_eq_zero_iff h_meas_lhs).mp hlap
  filter_upwards [h_ae0] with ω hω
  rw [Pi.zero_apply, ENNReal.coe_eq_zero, ENNReal.expNeg_eq_zero_iff] at hω
  exact hω

end Papers.arxiv_2202_10363
