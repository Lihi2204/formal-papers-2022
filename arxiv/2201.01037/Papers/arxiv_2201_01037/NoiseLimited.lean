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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2201_01037.SinrRateModel
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Noise-Limited SINR Coverage Analysis

Formalizes Proposition 2 (Section III-C) and Appendix D of Chenwu Zhang, Hancheng Lu, and Zhuojia
Gu, *Analysis and Optimization of Cache-Enabled mmWave HetNets with Integrated Access and Backhaul*
(`arXiv:2201.01037v1`), under standard Lean axioms.

## Source correspondence & formalization notes

* Section III-C, Proposition 2 (Eq. (28), `Alter_APT1211revise.tex:744-754`),
  Appendix D (`Alter_APT1211revise.tex:1445-1491`), and Table II (`\label{parameters}`).
* In `arXiv:2201.01037v1`, Proposition 2 (Eq. (28)) and Appendix D
  (`Alter_APT1211revise.tex:1477-1490`)
  omit `A_i` in the prefactor (`A_i^(2/α_i - 1)` vs `A_i^(2/α_i)`) and inside
  `exp(-β (A_i φ)^(1/α_i))`, and write `Γ(1/α_NL + 1)` instead of `Γ(2/α_NL + 1)`;
  `printedNoiseLimitedCoverageProb_tableII_neg` shows `< 0` under Table II.
-/

public section

namespace Papers.arxiv_2201_01037

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology

/-! ### Section 1: Noise-Limited Atom SNR & Inverse-Path-Loss Process -/

/-- Noise-limited received SNR `(P_k * h * B_k * G_k * L_k(‖x‖)) / σ_sq` from a marked BS atom. -/
noncomputable def noiseLimitedAtomSnr (P_k B_k G_k A_L α_L A_NL α_NL σ_sq : ℝ)
    (p : MarkedBsPoint) : ℝ :=
  (P_k * p.2.2.2 * B_k * G_k * pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖) / σ_sq

@[simp] theorem noiseLimitedAtomSnr_apply (P_k B_k G_k A_L α_L A_NL α_NL σ_sq : ℝ)
    (p : MarkedBsPoint) : noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq p =
      (P_k * p.2.2.2 * B_k * G_k * pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖) / σ_sq := by rfl

/-- Measurability of `noiseLimitedAtomSnr` on `MarkedBsPoint`. -/
theorem measurable_noiseLimitedAtomSnr (P_k B_k G_k A_L α_L A_NL α_NL σ_sq : ℝ) :
    Measurable (noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq) := by
  unfold noiseLimitedAtomSnr
  have hfun : Measurable fun q : LinkState × ℝ ↦ pathLossGain A_L α_L A_NL α_NL q.1 q.2 :=
    measurable_from_prod_countable_right fun k ↦ by
      cases k <;> simp only [pathLossGain_los, pathLossGain_nlos] <;>
        exact measurable_const.mul (measurable_id.pow_const _)
  exact ((measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_snd))).mul_const
    B_k |>.mul_const G_k |>.mul (hfun.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_norm.comp measurable_fst)))).div_const σ_sq

/-- Inverse-path-loss variable `φ_k(r) = r ^ α_k / A_k` for link state `k`. -/
noncomputable def inversePathLossPhi (A_L α_L A_NL α_NL : ℝ) (k : LinkState) (r : ℝ) : ℝ :=
  match k with | .los => r ^ α_L / A_L | .nlos => r ^ α_NL / A_NL

@[simp] theorem inversePathLossPhi_los (A_L α_L A_NL α_NL r : ℝ) :
    inversePathLossPhi A_L α_L A_NL α_NL .los r = r ^ α_L / A_L := by rfl

@[simp] theorem inversePathLossPhi_nlos (A_L α_L A_NL α_NL r : ℝ) :
    inversePathLossPhi A_L α_L A_NL α_NL .nlos r = r ^ α_NL / A_NL := by rfl

private theorem pathLossGain_mul_inversePathLossPhi (α_L α_NL : ℝ)
    {A_L A_NL r : ℝ} (hAL : 0 < A_L) (hANL : 0 < A_NL) (hr : 0 < r) (k : LinkState) :
    pathLossGain A_L α_L A_NL α_NL k r * inversePathLossPhi A_L α_L A_NL α_NL k r = 1 := by
  cases k <;> simp only [pathLossGain_los, pathLossGain_nlos, inversePathLossPhi_los,
    inversePathLossPhi_nlos, mul_div_assoc', mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
    Real.rpow_zero, mul_one, div_self hAL.ne', div_self hANL.ne']

/-- Equivalence between `noiseLimitedAtomSnr > γ` and `φ_k(‖x‖) / h < P_k B_k G_k / (σ_sq γ)`. -/
theorem noiseLimitedAtomSnr_gt_iff_inversePathLossPhi_div_lt (P_k B_k G_k : ℝ)
    {A_L α_L A_NL α_NL σ_sq γ : ℝ} {p : MarkedBsPoint} (hAL : 0 < A_L) (hANL : 0 < A_NL)
    (hσ : 0 < σ_sq) (hγ : 0 < γ) (hr : 0 < ‖p.1‖) (hh : 0 < p.2.2.2) :
    noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq p > γ ↔
      inversePathLossPhi A_L α_L A_NL α_NL p.2.1 ‖p.1‖ / p.2.2.2 <
        (P_k * B_k * G_k) / (σ_sq * γ) := by
  let L := pathLossGain A_L α_L A_NL α_NL p.2.1 ‖p.1‖
  let φ := inversePathLossPhi A_L α_L A_NL α_NL p.2.1 ‖p.1‖
  have hL : 0 < L := pathLossGain_pos (α_L := α_L) (α_NL := α_NL) hAL hANL hr p.2.1
  have hmul : L * φ = 1 := pathLossGain_mul_inversePathLossPhi α_L α_NL hAL hANL hr p.2.1
  have hφ : 0 < φ := by nlinarith
  rw [gt_iff_lt, noiseLimitedAtomSnr_apply, lt_div_iff₀ hσ, div_lt_div_iff₀ hh (mul_pos hσ hγ)]
  refine ⟨fun h ↦ lt_of_eq_of_lt (by ring) ((mul_lt_mul_of_pos_left h hφ).trans_eq ?_),
    fun h ↦ lt_of_eq_of_lt ?_ ((mul_lt_mul_of_pos_left h hL).trans_eq (by ring))⟩
  · linear_combination (P_k * p.2.2.2 * B_k * G_k) * hmul
  · linear_combination -(σ_sq * γ) * hmul

/-- Cumulative intensity `Λ(φ)` of the inverse-path-loss point process over `(0, φ)`. -/
noncomputable def inversePathLossCumIntensity (lam_k β A_L α_L A_NL α_NL φ : ℝ) : ℝ :=
  (∫ u in Ioo (0 : ℝ) ((A_L * φ) ^ (1 / α_L)), 2 * π * lam_k * u * Real.exp (-β * u)) +
    ∫ u in Ioo (0 : ℝ) ((A_NL * φ) ^ (1 / α_NL)), 2 * π * lam_k * u * (1 - Real.exp (-β * u))

theorem inversePathLossCumIntensity_def (lam_k β A_L α_L A_NL α_NL φ : ℝ) :
    inversePathLossCumIntensity lam_k β A_L α_L A_NL α_NL φ =
      (∫ u in Ioo (0 : ℝ) ((A_L * φ) ^ (1 / α_L)), 2 * π * lam_k * u * Real.exp (-β * u)) +
        ∫ u in Ioo (0 : ℝ) ((A_NL * φ) ^ (1 / α_NL)),
          2 * π * lam_k * u * (1 - Real.exp (-β * u)) := by rfl

/-- Repaired chain-rule intensity density `λ(φ) = dΛ(φ)/dφ` for `0 < φ`. -/
noncomputable def repairedInversePathLossDensity (lam_k β A_L α_L A_NL α_NL φ : ℝ) : ℝ :=
  (2 * π * lam_k * A_NL / α_NL) * (A_NL * φ) ^ (2 / α_NL - 1) + (2 * π * lam_k * A_L / α_L) *
    (A_L * φ) ^ (2 / α_L - 1) * Real.exp (-β * (A_L * φ) ^ (1 / α_L)) - (2 * π * lam_k * A_NL /
      α_NL) * (A_NL * φ) ^ (2 / α_NL - 1) * Real.exp (-β * (A_NL * φ) ^ (1 / α_NL))

theorem repairedInversePathLossDensity_def (lam_k β A_L α_L A_NL α_NL φ : ℝ) :
    repairedInversePathLossDensity lam_k β A_L α_L A_NL α_NL φ =
      (2 * π * lam_k * A_NL / α_NL) * (A_NL * φ) ^ (2 / α_NL - 1) + (2 * π * lam_k * A_L / α_L) *
        (A_L * φ) ^ (2 / α_L - 1) * Real.exp (-β * (A_L * φ) ^ (1 / α_L)) - (2 * π * lam_k *
          A_NL / α_NL) * (A_NL * φ) ^ (2 / α_NL - 1) * Real.exp (-β * (A_NL * φ) ^ (1 / α_NL)) := by
  rfl

/-- Fundamental-theorem-of-calculus identity `dΛ(φ)/dφ = repairedInversePathLossDensity`. -/
theorem hasDerivAt_inversePathLossCumIntensity
    (lam_k β α_L α_NL : ℝ) {A_L A_NL φ : ℝ} (hAL : 0 < A_L) (hANL : 0 < A_NL) (hφ : 0 < φ) :
    HasDerivAt (inversePathLossCumIntensity lam_k β A_L α_L A_NL α_NL)
      (repairedInversePathLossDensity lam_k β A_L α_L A_NL α_NL φ) φ := by
  let gL : ℝ → ℝ := fun u ↦ 2 * π * lam_k * u * Real.exp (-β * u)
  let gNL : ℝ → ℝ := fun u ↦ 2 * π * lam_k * u * (1 - Real.exp (-β * u))
  have heq : inversePathLossCumIntensity lam_k β A_L α_L A_NL α_NL =ᶠ[𝓝 φ]
      fun t ↦ (∫ u in (0 : ℝ)..((A_L * t) ^ (1 / α_L)), gL u) +
        ∫ u in (0 : ℝ)..((A_NL * t) ^ (1 / α_NL)), gNL u := by
    filter_upwards [Ioi_mem_nhds hφ] with t ht
    simp only [inversePathLossCumIntensity_def, integral_Ioc_eq_integral_Ioo, gL, gNL,
      intervalIntegral.integral_of_le (Real.rpow_nonneg (mul_pos hAL ht).le _),
      intervalIntegral.integral_of_le (Real.rpow_nonneg (mul_pos hANL ht).le _)]
  have hd (g : ℝ → ℝ) (A α : ℝ) (hg : Continuous g) (hA : 0 < A) :
      HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..((A * t) ^ (1 / α)), g u)
        (g ((A * φ) ^ (1 / α)) * ((A * φ) ^ (1 / α - 1) * (A / α))) φ :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).comp φ
      ((((hasDerivAt_id φ).const_mul A).rpow_const (Or.inl (mul_pos hA hφ).ne')).congr_deriv
        (by dsimp only [id]; ring))
  refine ((hd gL A_L α_L (by fun_prop) hAL).add
    (hd gNL A_NL α_NL (by fun_prop) hANL)).congr_of_eventuallyEq heq |>.congr_deriv ?_
  have hrpow {A α : ℝ} (hA : 0 < A) : (A * φ) ^ (1 / α) * (A * φ) ^ (1 / α - 1) =
      (A * φ) ^ (2 / α - 1) := by rw [← Real.rpow_add (mul_pos hA hφ)]; congr 1; ring
  simp only [gL, gNL, repairedInversePathLossDensity_def]
  linear_combination 2 * π * lam_k * (A_L / α_L) * Real.exp (-β * (A_L * φ) ^ (1 / α_L)) *
    hrpow hAL + 2 * π * lam_k * (A_NL / α_NL) * (1 - Real.exp (-β * (A_NL * φ) ^ (1 / α_NL))) *
    hrpow hANL

/-! ### Section 2: Repaired Closed-Form Noise-Limited Coverage (`noiseLimitedCoverageProb`) -/

/-- Single-integral blockage functional for propagation state `i ∈ {L, NL}`. -/
noncomputable def noiseLimitedBlockageTerm (β A_i α_i ξ_0 : ℝ) : ℝ := (A_i ^ (2 / α_i) / α_i) *
  ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_i - 1) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ_0)

theorem noiseLimitedBlockageTerm_def (β A_i α_i ξ_0 : ℝ) :
    noiseLimitedBlockageTerm β A_i α_i ξ_0 = (A_i ^ (2 / α_i) / α_i) *
      ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_i - 1) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ_0) := by
  rfl

/-- Double-integral blockage functional over `(ξ, φ) ∈ (0, ξ_0) × (0, ∞)`. -/
noncomputable def noiseLimitedBlockageDoubleIntegral (β A_i α_i ξ_0 : ℝ) : ℝ :=
  ∫ ξ in Ioo (0 : ℝ) ξ_0, (A_i ^ (2 / α_i) / (α_i * ξ ^ 2)) *
    ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_i) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ)

theorem noiseLimitedBlockageDoubleIntegral_def (β A_i α_i ξ_0 : ℝ) :
    noiseLimitedBlockageDoubleIntegral β A_i α_i ξ_0 =
      ∫ ξ in Ioo (0 : ℝ) ξ_0, (A_i ^ (2 / α_i) / (α_i * ξ ^ 2)) *
        ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_i) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ) := by rfl

private theorem integrableOn_blockageIntegrand
    {s β A_i α_i ξ : ℝ} (hs : -1 < s) (hβ : 0 ≤ β) (hA : 0 ≤ A_i) (hξ : 0 < ξ) :
    IntegrableOn (fun φ : ℝ ↦ φ ^ s * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ)) (Ioi 0) := by
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (show 0 < s + 1 by linarith)
    (inv_pos.mpr hξ)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun φ (hφ : 0 < φ) ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), add_sub_cancel_right, show -(ξ⁻¹ * φ) = -(φ / ξ) by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith [show 0 ≤ β * (A_i * φ) ^ (1 / α_i) by positivity])) (by positivity)

private theorem lintegral_inv_sq_exp_neg_div_Ioo {φ ξ_0 : ℝ} (hφ : 0 < φ) (hξ : 0 < ξ_0) :
    (∫⁻ ξ in Ioo (0 : ℝ) ξ_0, ENNReal.ofReal ((φ / ξ ^ 2) * Real.exp (-φ / ξ))) =
      ENNReal.ofReal (Real.exp (-φ / ξ_0)) := by
  let F : ℝ → ℝ := fun ξ ↦ if 0 < ξ then Real.exp (-φ * ξ⁻¹) else 0
  have hF_eq {ξ : ℝ} (h : 0 < ξ) : F =ᶠ[𝓝 ξ] fun t ↦ Real.exp (-φ * t⁻¹) := by
    filter_upwards [Ioi_mem_nhds h] with t (ht : 0 < t); simp only [F, ht, ↓reduceIte]
  have hF_cont : ContinuousOn F (Icc 0 ξ_0) := fun ξ hξ_m ↦ by
    rcases eq_or_lt_of_le hξ_m.1 with rfl | hξ_p
    · refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show F 0 = 0 by simp [F]]
      exact (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hφ tendsto_inv_nhdsGT_zero))).congr'
        (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by simp [F, ht, neg_mul])
    · exact ((Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (continuousAt_inv₀ hξ_p.ne'))).congr (hF_eq hξ_p).symm).continuousWithinAt
  have hF_d : ∀ ξ ∈ Ioo 0 ξ_0, HasDerivAt F ((φ / ξ ^ 2) * Real.exp (-φ / ξ)) ξ := fun ξ h ↦
    (((hasDerivAt_inv h.1.ne').const_mul (-φ)).exp.congr_of_eventuallyEq (hF_eq h.1)).congr_deriv
      (by rw [show -φ * ξ⁻¹ = -φ / ξ by ring]; field_simp [h.1.ne'])
  have hf_nn : ∀ ξ ∈ Ioo 0 ξ_0, 0 ≤ (φ / ξ ^ 2) * Real.exp (-φ / ξ) := fun _ _ ↦ by positivity
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hF_cont hF_d hf_nn
  have hval : (∫ ξ in Ioo 0 ξ_0, (φ / ξ ^ 2) * Real.exp (-φ / ξ)) = Real.exp (-φ / ξ_0) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hξ.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ.le hF_cont hF_d
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξ.le).mpr hint)]
    simp only [F, hξ, lt_irrefl, ↓reduceIte, sub_zero, div_eq_mul_inv]
  rw [← hval, ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_mem measurableSet_Ioo).mono hf_nn)]

/-- Tonelli equivalence between `noiseLimitedBlockageDoubleIntegral` and
`noiseLimitedBlockageTerm`. -/
theorem noiseLimitedBlockageDoubleIntegral_eq
    {β A_i α_i ξ_0 : ℝ} (hβ : 0 ≤ β) (hA : 0 < A_i) (hα : 0 < α_i) (hξ : 0 < ξ_0) :
    noiseLimitedBlockageDoubleIntegral β A_i α_i ξ_0 = noiseLimitedBlockageTerm β A_i α_i ξ_0 := by
  have hcoef : 0 ≤ A_i ^ (2 / α_i) / α_i := by positivity
  let K : ℝ × ℝ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal ((z.2 / z.1 ^ 2) * Real.exp (-z.2 / z.1) *
    (z.2 ^ (2 / α_i - 1) * Real.exp (-β * (A_i * z.2) ^ (1 / α_i))))
  rw [noiseLimitedBlockageDoubleIntegral_def, integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioo).mono fun ξ _ ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ by positivity))]
  · have hlhs : (∫⁻ ξ in Ioo (0 : ℝ) ξ_0, ENNReal.ofReal ((A_i ^ (2 / α_i) / (α_i * ξ ^ 2)) *
          ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_i) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ))) =
        ENNReal.ofReal (A_i ^ (2 / α_i) / α_i) * ∫⁻ z in Ioo (0 : ℝ) ξ_0 ×ˢ Ioi (0 : ℝ), K z := by
      rw [Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ (by fun_prop),
        ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun ξ hξ_m ↦ ?_
      have hξ' : 0 < ξ := hξ_m.1; have hfac : 0 ≤ A_i ^ (2 / α_i) / (α_i * ξ ^ 2) := by positivity
      rw [ENNReal.ofReal_mul hfac, ofReal_integral_eq_lintegral_ofReal
          (integrableOn_blockageIntegrand (by linarith [div_pos two_pos hα]) hβ hA.le hξ')
          ((ae_restrict_mem measurableSet_Ioi).mono fun φ (hφ : 0 < φ) ↦ by positivity),
        ← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ ?_
      rw [← ENNReal.ofReal_mul hfac, ← ENNReal.ofReal_mul hcoef]; congr 1
      have hrpow : φ ^ (2 / α_i) = φ * φ ^ (2 / α_i - 1) := by
        rw [← Real.rpow_one_add' hφ.le (by linarith [div_pos two_pos hα] : 1 + (2 / α_i - 1) ≠ 0)]
        ring_nf
      rw [hrpow, show -β * (A_i * φ) ^ (1 / α_i) - φ / ξ = -φ / ξ + (-β * (A_i * φ) ^ (1 / α_i))
        by ring, Real.exp_add]; field_simp [hα.ne', hξ'.ne']
    rw [hlhs, Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod_symm _ (by fun_prop)]
    have hrhs : (∫⁻ φ in Ioi (0 : ℝ), ∫⁻ ξ in Ioo (0 : ℝ) ξ_0, K (ξ, φ)) =
        ∫⁻ φ in Ioi (0 : ℝ), ENNReal.ofReal
          (φ ^ (2 / α_i - 1) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ_0)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ ?_
      have hK : (∫⁻ ξ in Ioo (0 : ℝ) ξ_0, K (ξ, φ)) = ∫⁻ ξ in Ioo (0 : ℝ) ξ_0,
          ENNReal.ofReal ((φ / ξ ^ 2) * Real.exp (-φ / ξ)) *
            ENNReal.ofReal (φ ^ (2 / α_i - 1) * Real.exp (-β * (A_i * φ) ^ (1 / α_i))) :=
        setLIntegral_congr_fun measurableSet_Ioo fun ξ h ↦ by
          dsimp only [K]; have := h.1; exact ENNReal.ofReal_mul (by positivity)
      rw [hK, lintegral_mul_const _ (by fun_prop), lintegral_inv_sq_exp_neg_div_Ioo hφ hξ,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1; rw [mul_left_comm, ← Real.exp_add]; ring_nf
    rw [hrhs, ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef, noiseLimitedBlockageTerm_def]
    exact congrArg _ (integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
      fun φ (hφ : 0 < φ) ↦ by positivity) (by fun_prop : Measurable _).aestronglyMeasurable).symm
  · have hm : Measurable fun z : ℝ × ℝ ↦
        z.2 ^ (2 / α_i) * Real.exp (-β * (A_i * z.2) ^ (1 / α_i) - z.2 / z.1) := by fun_prop
    exact (by fun_prop : Measurable _).aestronglyMeasurable.mul
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable

/-- Repaired LOS-minus-NLOS blockage functional `Y(ξ_0)`. -/
noncomputable def noiseLimitedBlockageY (β A_L α_L A_NL α_NL ξ_0 : ℝ) : ℝ :=
  noiseLimitedBlockageDoubleIntegral β A_L α_L ξ_0 -
    noiseLimitedBlockageDoubleIntegral β A_NL α_NL ξ_0

theorem noiseLimitedBlockageY_def (β A_L α_L A_NL α_NL ξ_0 : ℝ) :
    noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0 =
      noiseLimitedBlockageDoubleIntegral β A_L α_L ξ_0 -
        noiseLimitedBlockageDoubleIntegral β A_NL α_NL ξ_0 := by rfl

/-- Single-integral difference representation of `noiseLimitedBlockageY`. -/
theorem noiseLimitedBlockageY_eq_sub_term {β A_L α_L A_NL α_NL ξ_0 : ℝ}
    (hβ : 0 ≤ β) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hξ : 0 < ξ_0) : noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0 =
      noiseLimitedBlockageTerm β A_L α_L ξ_0 - noiseLimitedBlockageTerm β A_NL α_NL ξ_0 := by
  rw [noiseLimitedBlockageY_def, noiseLimitedBlockageDoubleIntegral_eq hβ hAL hαL hξ,
    noiseLimitedBlockageDoubleIntegral_eq hβ hANL hαNL hξ]

/-- Repaired closed-form noise-limited SINR coverage probability `P_k^{cov}(γ)`. -/
noncomputable def noiseLimitedCoverageProb
    (lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ) : ℝ :=
  if lam_k ≤ 0 ∨ P_k ≤ 0 ∨ B_k ≤ 0 ∨ G_k ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨ A_NL ≤ 0 ∨ α_NL ≤ 0 then 0
  else if σ_sq ≤ 0 ∨ γ ≤ 0 then 1
  else let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ)
    1 - Real.exp (-π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (2 / α_NL + 1) * ξ_0 ^ (2 / α_NL) -
      2 * π * lam_k * noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0)

theorem noiseLimitedCoverageProb_def (lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ) :
    noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ =
      if lam_k ≤ 0 ∨ P_k ≤ 0 ∨ B_k ≤ 0 ∨ G_k ≤ 0 ∨ A_L ≤ 0 ∨ α_L ≤ 0 ∨ A_NL ≤ 0 ∨ α_NL ≤ 0
      then 0
      else if σ_sq ≤ 0 ∨ γ ≤ 0 then 1
      else let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ)
        1 - Real.exp (-π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (2 / α_NL + 1) *
          ξ_0 ^ (2 / α_NL) - 2 * π * lam_k * noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0) := by
  rfl

/-- Zero or nonpositive transmit power yields zero noise-limited coverage probability. -/
theorem noiseLimitedCoverageProb_zero_power
    (lam_k β A_L α_L A_NL α_NL : ℝ) {P_k : ℝ} (B_k G_k σ_sq γ : ℝ) (hP : P_k ≤ 0) :
    noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ = 0 := by
  simp [noiseLimitedCoverageProb_def, hP]

/-- Closed-form expression of `noiseLimitedCoverageProb` on the positive physical domain. -/
theorem noiseLimitedCoverageProb_of_pos
    {lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ} (hlam : 0 < lam_k)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hP : 0 < P_k) (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ =
      let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ)
      1 - Real.exp (-π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (2 / α_NL + 1) * ξ_0 ^ (2 / α_NL) -
        2 * π * lam_k * noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0) := by
  simp [noiseLimitedCoverageProb_def, not_le.mpr hlam, not_le.mpr hP, not_le.mpr hB,
    not_le.mpr hG, not_le.mpr hAL, not_le.mpr hαL, not_le.mpr hANL, not_le.mpr hαNL,
    not_le.mpr hσ, not_le.mpr hγ]

/-! ### Section 3: Exact Marked-PPP Derivation & Structural Properties -/

private theorem radial_blockage_integral_eq (β ξ_0 : ℝ) {A_i α_i : ℝ}
    (hA : 0 < A_i) (hα : 0 < α_i) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-β * r) * Real.exp (-r ^ α_i / (A_i * ξ_0))) =
      noiseLimitedBlockageTerm β A_i α_i ξ_0 := by
  let g : ℝ → ℝ := fun φ ↦ φ ^ (2 / α_i - 1) * Real.exp (-β * (A_i * φ) ^ (1 / α_i) - φ / ξ_0)
  have h1 := integral_comp_mul_left_Ioi g 0 (inv_pos.mpr hA)
  have h2 := integral_comp_rpow_Ioi_of_pos (g := fun y ↦ g (A_i⁻¹ * y)) hα
  simp only [mul_zero, smul_eq_mul, inv_inv] at h1 h2
  have hcongr : (∫ r in Ioi (0 : ℝ), α_i * r ^ (α_i - 1) * g (A_i⁻¹ * r ^ α_i)) =
      (α_i * A_i ^ (1 - 2 / α_i)) *
        ∫ r in Ioi (0 : ℝ), r * Real.exp (-β * r) * Real.exp (-r ^ α_i / (A_i * ξ_0)) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr1 : (A_i * (A_i⁻¹ * r ^ α_i)) ^ (1 / α_i) = r := by
      rw [mul_inv_cancel_left₀ hA.ne', ← Real.rpow_mul hr.le, mul_one_div_cancel hα.ne',
        Real.rpow_one]
    have hr2 : r ^ (α_i - 1) * (A_i⁻¹ * r ^ α_i) ^ (2 / α_i - 1) = A_i ^ (1 - 2 / α_i) * r := by
      rw [Real.mul_rpow (inv_nonneg.mpr hA.le) (Real.rpow_nonneg hr.le _), Real.inv_rpow hA.le,
        ← Real.rpow_neg hA.le, show -(2 / α_i - 1) = 1 - 2 / α_i by ring, mul_left_comm,
        ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
        show α_i - 1 + α_i * (2 / α_i - 1) = 1 by field_simp [hα.ne']; ring, Real.rpow_one]
    dsimp only [g]
    rw [hr1, show -β * r - A_i⁻¹ * r ^ α_i / ξ_0 = -β * r + (-r ^ α_i / (A_i * ξ_0)) by
      field_simp [hA.ne']; ring, Real.exp_add]
    linear_combination α_i * Real.exp (-β * r) * Real.exp (-r ^ α_i / (A_i * ξ_0)) * hr2
  have hpow : A_i ^ (2 / α_i) * A_i ^ (1 - 2 / α_i) = A_i := by
    rw [← Real.rpow_add hA, show 2 / α_i + (1 - 2 / α_i) = 1 by ring, Real.rpow_one]
  have hcoef : (A_i ^ (2 / α_i) / α_i) * (A_i⁻¹ * (α_i * A_i ^ (1 - 2 / α_i))) = 1 := by
    calc _ = (A_i ^ (2 / α_i) * A_i ^ (1 - 2 / α_i)) * A_i⁻¹ * (α_i / α_i) := by ring
      _ = 1 := by rw [hpow, mul_inv_cancel₀ hA.ne', div_self hα.ne', mul_one]
  rw [noiseLimitedBlockageTerm_def, show (∫ φ in Ioi (0 : ℝ), g φ) = (A_i⁻¹ * (α_i *
    A_i ^ (1 - 2 / α_i))) * ∫ r in Ioi (0 : ℝ), r * Real.exp (-β * r) *
      Real.exp (-r ^ α_i / (A_i * ξ_0)) from by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ hA.ne', ← h1, ← h2, hcongr], ← mul_assoc, hcoef, one_mul]

private noncomputable def noiseLimitedRadialIntegrand (β A_L α_L A_NL α_NL ξ_0 r : ℝ) : ℝ :=
  r * Real.exp (-β * r) * Real.exp (-r ^ α_L / (A_L * ξ_0)) +
    r * (1 - Real.exp (-β * r)) * Real.exp (-r ^ α_NL / (A_NL * ξ_0))

private theorem noiseLimitedRadialIntegrand_pos
    {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) (A_L α_L A_NL α_NL ξ_0 : ℝ) :
    0 < noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ_0 r :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by nlinarith)))) (Real.exp_nonneg _))

private theorem integrableOn_noiseLimitedRadialTerm
    {β A_i α_i ξ_0 : ℝ} (hβ : 0 ≤ β) (hA : 0 < A_i) (hα : 0 < α_i) (hξ : 0 < ξ_0) :
    IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ α_i / (A_i * ξ_0))) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r * Real.exp (-β * r) * Real.exp (-r ^ α_i / (A_i * ξ_0)))
        (Ioi 0) := by
  have hbase : IntegrableOn (fun r : ℝ ↦ r * Real.exp (-r ^ α_i / (A_i * ξ_0))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (by norm_num) hα
      (inv_pos.mpr (mul_pos hA hξ))).congr_fun
      (fun r _ ↦ by dsimp only; rw [Real.rpow_one]; congr 2; ring) measurableSet_Ioi
  refine ⟨hbase, hbase.mono' (by fun_prop : Measurable _).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : 0 < r) ↦ ?_)⟩
  rw [Real.norm_of_nonneg (by positivity), show r * Real.exp (-r ^ α_i / (A_i * ξ_0)) =
    r * 1 * Real.exp (-r ^ α_i / (A_i * ξ_0)) by ring]
  gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)

private theorem integrableOn_noiseLimitedRadialIntegrand {β A_L α_L A_NL α_NL ξ_0 : ℝ}
    (hβ : 0 ≤ β) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hξ : 0 < ξ_0) :
    IntegrableOn (noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ_0) (Ioi 0) :=
  (integrableOn_noiseLimitedRadialTerm hβ hAL hαL hξ).2.add
    (((integrableOn_noiseLimitedRadialTerm hβ hANL hαNL hξ).1.sub
      (integrableOn_noiseLimitedRadialTerm hβ hANL hαNL hξ).2).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi)

private theorem integral_noiseLimitedRadialIntegrand_eq (lam_k : ℝ) {β A_L α_L A_NL α_NL ξ_0 : ℝ}
    (hβ : 0 ≤ β) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hξ : 0 < ξ_0) : 2 * π * lam_k *
      (∫ r in Ioi (0 : ℝ), noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ_0 r) =
      π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (2 / α_NL + 1) * ξ_0 ^ (2 / α_NL) +
        2 * π * lam_k * noiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0 := by
  obtain ⟨_, hL⟩ := integrableOn_noiseLimitedRadialTerm hβ hAL hαL hξ
  obtain ⟨hNL0, hNLb⟩ := integrableOn_noiseLimitedRadialTerm hβ hANL hαNL hξ
  have hbase : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ α_NL / (A_NL * ξ_0))) =
      (1 / 2) * A_NL ^ (2 / α_NL) * Real.Gamma (2 / α_NL + 1) * ξ_0 ^ (2 / α_NL) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun r _ ↦
        show r * Real.exp (-r ^ α_NL / (A_NL * ξ_0)) =
          r ^ (1 : ℝ) * Real.exp (-(A_NL * ξ_0)⁻¹ * r ^ α_NL) by rw [Real.rpow_one]; congr 2; ring),
      integral_rpow_mul_exp_neg_mul_rpow hαNL (by norm_num) (inv_pos.mpr (mul_pos hANL hξ)),
      Real.inv_rpow (mul_pos hANL hξ).le, ← Real.rpow_neg (mul_pos hANL hξ).le,
      show -(-(1 + 1 : ℝ) / α_NL) = 2 / α_NL by ring, Real.mul_rpow hANL.le hξ.le,
      show (1 + 1 : ℝ) / α_NL = 2 / α_NL by ring,
      Real.Gamma_add_one (div_ne_zero two_ne_zero hαNL.ne')]; field_simp [hαNL.ne']
  have hsub_eq : (∫ r in Ioi (0 : ℝ),
        r * (1 - Real.exp (-β * r)) * Real.exp (-r ^ α_NL / (A_NL * ξ_0))) =
      (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ α_NL / (A_NL * ξ_0))) -
        ∫ r in Ioi (0 : ℝ), r * Real.exp (-β * r) * Real.exp (-r ^ α_NL / (A_NL * ξ_0)) := by
    rw [← integral_sub hNL0 hNLb]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  unfold noiseLimitedRadialIntegrand
  rw [integral_add hL ((hNL0.sub hNLb).congr_fun (fun _ _ ↦ by dsimp only [Pi.sub_apply]; ring)
      measurableSet_Ioi), hsub_eq, hbase, radial_blockage_integral_eq β ξ_0 hAL hαL,
    radial_blockage_integral_eq β ξ_0 hANL hαNL,
    noiseLimitedBlockageY_eq_sub_term hβ hAL hαL hANL hαNL hξ]; ring

private theorem noiseLimitedCoverageProb_of_pos_eq_radial
    {lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ} (hlam : 0 < lam_k)
    (hβ : 0 ≤ β) (hAL : 0 < A_L)
    (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (hP : 0 < P_k) (hB : 0 < B_k)
    (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ =
      1 - Real.exp (-(2 * π * lam_k * ∫ r in Ioi (0 : ℝ),
        noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ((P_k * B_k * G_k) / (σ_sq * γ)) r)) := by
  rw [noiseLimitedCoverageProb_of_pos hlam hAL hαL hANL hαNL hP hB hG hσ hγ,
    integral_noiseLimitedRadialIntegrand_eq lam_k hβ hAL hαL hANL hαNL (by positivity)]
  dsimp only; congr 2; ring

private theorem setIntegral_Ioi_pos_of_forall_pos {f : ℝ → ℝ}
    (hf_int : IntegrableOn f (Ioi 0)) (hf_pos : ∀ r > 0, 0 < f r) :
    0 < ∫ r in Ioi (0 : ℝ), f r := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ (hf_pos r hr).le) hf_int,
    show Function.support f ∩ Ioi (0 : ℝ) = Ioi (0 : ℝ) from inter_eq_right.mpr
      fun r hr ↦ (hf_pos r hr).ne', Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- Exact marked-PPP noise-limited SINR coverage probability across all `P_k : ℝ`. -/
theorem markedPpp_noiseLimitedCoverage_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure MarkedBsPoint}
    {lam_k β θ A_L α_L A_NL α_NL B_k G_k σ_sq γ : ℝ} (P_k : ℝ)
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M (tierMarkedIntensity lam_k β θ))
    (hlam : 0 ≤ lam_k) (hβ : 0 ≤ β) (hθ0 : 0 ≤ θ) (hθ2π : θ ≤ 2 * π)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    1 - (P.voidProb M {p : MarkedBsPoint |
          noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq p > γ}).toReal =
      noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ := by
  let S : Set MarkedBsPoint :=
    {p : MarkedBsPoint | noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq p > γ}
  have hS : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_noiseLimitedAtomSnr P_k B_k G_k A_L α_L A_NL α_NL σ_sq)
  rw [hM.voidProb_eq hS, tierMarkedIntensity_def, Measure.compProd_apply hS, planarPppIntensity_def,
    lintegral_smul_measure, smul_eq_mul]
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [ENNReal.ofReal_zero, zero_mul, ← ENNReal.ofReal_zero, toReal_expNeg_ofReal le_rfl]
    simp [noiseLimitedCoverageProb_def]
  have hmark (x : EuclideanSpace ℝ (Fin 2)) : tierMarkKernel β θ x (Prod.mk x ⁻¹' S) =
      ∑ k : LinkState, ENNReal.ofReal (linkStateProb β k ‖x‖) * ∑ g : BeamGainPair,
        ENNReal.ofReal (beamGainProb θ g) * expMeasure 1 {h : ℝ | (x, (k, (g, h))) ∈ S} := by
    have hmx := measurable_prodMk_left (x := x) hS
    rw [← lintegral_indicator_one hmx,
      lintegral_tierMarkKernel β θ x (measurable_one.indicator hmx)]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ (Finset.sum_congr rfl fun g _ ↦ congrArg _ ?_)
    have hmh : MeasurableSet {h : ℝ | (x, (k, (g, h))) ∈ S} := (measurable_const.prodMk
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hS
    rw [← lintegral_indicator_one hmh]
    exact lintegral_congr fun h ↦ by by_cases hh : (x, (k, (g, h))) ∈ S <;> simp [hh]
  simp_rw [hmark]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hae_pos : ∀ᵐ h : ℝ ∂expMeasure 1, 0 < h := by
    rw [ae_iff]; refine measure_mono_null (t := (Ioi (0 : ℝ))ᶜ) (fun _ hh ↦ hh) ?_
    rw [measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ,
      TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one 0]; simp
  rcases le_or_gt P_k 0 with hP | hP
  · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ hP]
    have hzero (x k g) : expMeasure 1 {h : ℝ | (x, (k, (g, h))) ∈ S} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr (hae_pos.mono fun h hh ↦ by
        have hpl : 0 ≤ pathLossGain A_L α_L A_NL α_NL k ‖x‖ := by
          cases k <;> simp only [pathLossGain_los, pathLossGain_nlos] <;> positivity
        have hpos : 0 ≤ h * B_k * G_k * pathLossGain A_L α_L A_NL α_NL k ‖x‖ := by positivity
        exact not_lt.mpr ((div_nonpos_of_nonpos_of_nonneg (by nlinarith) hσ.le).trans hγ.le))
    simp only [hzero, mul_zero, Finset.sum_const_zero, lintegral_zero]
    rw [← ENNReal.ofReal_zero, toReal_expNeg_ofReal le_rfl]; simp
  · rw [noiseLimitedCoverageProb_of_pos_eq_radial hlam_pos hβ hAL hαL hANL hαNL hP hB hG hσ hγ]
    let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ); have hξ : 0 < ξ_0 := by positivity
    have hbg : (∑ g : BeamGainPair, ENNReal.ofReal (beamGainProb θ g)) = 1 := by
      simp [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ beamGainProb_nonneg hθ0 hθ2π g),
        sum_beamGainProb]
    let f_rad : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (-β * r) *
      Real.exp (-r ^ α_L / (A_L * ξ_0)) + (1 - Real.exp (-β * r)) *
        Real.exp (-r ^ α_NL / (A_NL * ξ_0)))
    let rad : ℝ → ℝ≥0∞ := fun r ↦ if 0 < r then f_rad r else
      ∑ k : LinkState, ENNReal.ofReal (linkStateProb β k 0) * ∑ g : BeamGainPair,
        ENNReal.ofReal (beamGainProb θ g) *
          expMeasure 1 {h : ℝ | ((0 : EuclideanSpace ℝ (Fin 2)), (k, (g, h))) ∈ S}
    have hcx : (∫⁻ x : EuclideanSpace ℝ (Fin 2), ∑ k : LinkState,
          ENNReal.ofReal (linkStateProb β k ‖x‖) * ∑ g : BeamGainPair,
            ENNReal.ofReal (beamGainProb θ g) * expMeasure 1 {h : ℝ | (x, (k, (g, h))) ∈ S}) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), rad ‖x‖ := by
      refine lintegral_congr fun x ↦ ?_; by_cases hx0 : x = 0
      · subst hx0; simp [rad]
      · have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hexp_k (k : LinkState) (g : BeamGainPair) :
            expMeasure 1 {h : ℝ | (x, (k, (g, h))) ∈ S} =
              ENNReal.ofReal (Real.exp (-inversePathLossPhi A_L α_L A_NL α_NL k ‖x‖ / ξ_0)) := by
          let c := inversePathLossPhi A_L α_L A_NL α_NL k ‖x‖ / ξ_0
          have hc : 0 < c := by
            cases k <;> simp only [c, inversePathLossPhi_los, inversePathLossPhi_nlos] <;>
              positivity
          have hae_eq : {h : ℝ | (x, (k, (g, h))) ∈ S} =ᵐ[expMeasure 1] Ioi c := by
            filter_upwards [hae_pos] with h hh
            simp only [Set.mem_ofPred_eq, mem_Ioi, S]
            have hiff := noiseLimitedAtomSnr_gt_iff_inversePathLossPhi_div_lt P_k B_k G_k
              (α_L := α_L) (α_NL := α_NL) (p := (x, (k, (g, h)))) hAL hANL hσ hγ hr hh
            change _ ↔ _ / h < ξ_0 at hiff; rw [hiff, div_lt_iff₀ hh, div_lt_iff₀ hξ]
            exact ⟨fun h1 ↦ by linarith, fun h2 ↦ by linarith⟩
          rw [measure_congr hae_eq, TauCeti.Probability.measure_Ioi_expMeasure zero_lt_one c]
          simp [c, hc.le, neg_div]
        have hnlos : 0 ≤ 1 - Real.exp (-β * ‖x‖) :=
          sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
        rw [show (Finset.univ : Finset LinkState) = {.los, .nlos} from rfl]
        simp only [rad, f_rad, hr, ↓reduceIte, hexp_k, ← Finset.sum_mul, hbg, one_mul,
          Finset.mem_singleton, reduceCtorEq, not_false_eq_true, Finset.sum_insert,
          Finset.sum_singleton, linkStateProb_los, linkStateProb_nlos, inversePathLossPhi_los,
          inversePathLossPhi_nlos, div_div, neg_div]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul hnlos,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hnlos (Real.exp_nonneg _))]
    have hrad_m : Measurable rad := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
    have hrad_eq : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * rad r) = ENNReal.ofReal
        (∫ r in Ioi (0 : ℝ), noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ_0 r) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrableOn_noiseLimitedRadialIntegrand hβ hAL hαL hANL hαNL hξ)
        ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦
          (noiseLimitedRadialIntegrand_pos hβ hr _ _ _ _ _).le)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      simp only [rad, f_rad, hr, ↓reduceIte, ← ENNReal.ofReal_mul hr.le]
      congr 1; unfold noiseLimitedRadialIntegrand; ring
    rw [hcx, lintegral_radial_euclideanFinTwo hrad_m, ← mul_assoc, ← ENNReal.ofReal_mul hlam,
      show lam_k * (2 * π) = 2 * π * lam_k by ring, hrad_eq, ← ENNReal.ofReal_mul (by positivity),
      toReal_expNeg_ofReal (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi
        fun r hr ↦ (noiseLimitedRadialIntegrand_pos hβ hr _ _ _ _ _).le))]

/-- `noiseLimitedCoverageProb` is nonnegative across all `P_k : ℝ` in the physical regime. -/
theorem noiseLimitedCoverageProb_nonneg
    {lam_k β A_L α_L A_NL α_NL B_k G_k σ_sq γ : ℝ} (P_k : ℝ) (hlam : 0 ≤ lam_k) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    0 ≤ noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [noiseLimitedCoverageProb_def]
  rcases le_or_gt P_k 0 with hP | hP
  · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ hP]
  · rw [noiseLimitedCoverageProb_of_pos_eq_radial hlam_pos hβ hAL hαL hANL hαNL hP hB hG hσ hγ]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        (noiseLimitedRadialIntegrand_pos hβ hr _ _ _ _ _).le))))

/-- `noiseLimitedCoverageProb` is strictly less than `1` on the physical parameter domain. -/
theorem noiseLimitedCoverageProb_lt_one {lam_k β A_L α_L A_NL α_NL B_k G_k σ_sq γ : ℝ}
    (P_k : ℝ) (_hlam : 0 ≤ lam_k) (_hβ : 0 ≤ β)
    (_hAL : 0 < A_L) (_hαL : 0 < α_L) (_hANL : 0 < A_NL) (_hαNL : 0 < α_NL)
    (_hB : 0 < B_k) (_hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ < 1 := by
  rw [noiseLimitedCoverageProb_def]
  split_ifs with h1 h2
  · exact zero_lt_one
  · rcases h2 with hσ0 | hγ0 <;> linarith
  · exact sub_lt_self 1 (Real.exp_pos _)

/-- Strictly positive `lam_k` and `P_k` yield strictly positive noise-limited coverage. -/
theorem noiseLimitedCoverageProb_pos {lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ}
    (hlam : 0 < lam_k) (hβ : 0 ≤ β) (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL)
    (hαNL : 0 < α_NL) (hP : 0 < P_k) (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    0 < noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ := by
  rw [noiseLimitedCoverageProb_of_pos_eq_radial hlam hβ hAL hαL hANL hαNL hP hB hG hσ hγ]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos (by positivity)
    (setIntegral_Ioi_pos_of_forall_pos
      (integrableOn_noiseLimitedRadialIntegrand hβ hAL hαL hANL hαNL (by positivity))
      fun r hr ↦ noiseLimitedRadialIntegrand_pos hβ hr _ _ _ _ _))))

/-- Strict monotonicity of `P_k ↦ noiseLimitedCoverageProb ... P_k ...` on `[0, ∞)`. -/
theorem noiseLimitedCoverageProb_strictMonoOn_power
    {lam_k β A_L α_L A_NL α_NL B_k G_k σ_sq γ : ℝ} (hlam : 0 < lam_k) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) : StrictMonoOn
      (fun P_k ↦ noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ)
      (Ici 0) := by
  intro P₁ hP₁ P₂ hP₂ hlt; dsimp only; have hP₂_pos : 0 < P₂ := lt_of_le_of_lt hP₁ hlt
  rcases eq_or_lt_of_le hP₁ with rfl | hP₁_pos
  · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ le_rfl]
    exact noiseLimitedCoverageProb_pos hlam hβ hAL hαL hANL hαNL hP₂_pos hB hG hσ hγ
  · rw [noiseLimitedCoverageProb_of_pos_eq_radial hlam hβ hAL hαL hANL hαNL hP₁_pos hB hG hσ hγ,
      noiseLimitedCoverageProb_of_pos_eq_radial hlam hβ hAL hαL hANL hαNL hP₂_pos hB hG hσ hγ]
    let ξ₁ := (P₁ * B_k * G_k) / (σ_sq * γ); let ξ₂ := (P₂ * B_k * G_k) / (σ_sq * γ)
    have hξ₁ : 0 < ξ₁ := by positivity
    have hξ_lt : ξ₁ < ξ₂ := by dsimp [ξ₁, ξ₂]; gcongr
    have hint₁ := integrableOn_noiseLimitedRadialIntegrand hβ hAL hαL hANL hαNL hξ₁
    have hint₂ := integrableOn_noiseLimitedRadialIntegrand hβ hAL hαL hANL hαNL
      (show 0 < ξ₂ by positivity)
    have hdiff_pos : 0 < ∫ r in Ioi (0 : ℝ), (noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ₂ r -
        noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ₁ r) := by
      refine setIntegral_Ioi_pos_of_forall_pos (hint₂.sub hint₁) fun r hr ↦ ?_
      have hexpL : Real.exp (-r ^ α_L / (A_L * ξ₁)) < Real.exp (-r ^ α_L / (A_L * ξ₂)) := by
        rw [Real.exp_lt_exp, neg_div, neg_div, neg_lt_neg_iff]
        exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos hr _) (mul_pos hAL hξ₁) (by gcongr)
      have hexpNL : Real.exp (-r ^ α_NL / (A_NL * ξ₁)) ≤ Real.exp (-r ^ α_NL / (A_NL * ξ₂)) := by
        rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr.le _) (mul_pos hANL hξ₁) (by gcongr)
      rw [show noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ₂ r -
            noiseLimitedRadialIntegrand β A_L α_L A_NL α_NL ξ₁ r = r * Real.exp (-β * r) *
              (Real.exp (-r ^ α_L / (A_L * ξ₂)) - Real.exp (-r ^ α_L / (A_L * ξ₁))) +
            r * (1 - Real.exp (-β * r)) *
              (Real.exp (-r ^ α_NL / (A_NL * ξ₂)) - Real.exp (-r ^ α_NL / (A_NL * ξ₁))) by
        unfold noiseLimitedRadialIntegrand; ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos hr (Real.exp_pos _)) (sub_pos.mpr hexpL))
        (mul_nonneg (mul_nonneg hr.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
          (sub_nonneg.mpr hexpNL))
    rw [integral_sub hint₂ hint₁] at hdiff_pos
    simp only [sub_lt_sub_iff_left, Real.exp_lt_exp, neg_lt_neg_iff]
    exact mul_lt_mul_of_pos_left (sub_pos.mp hdiff_pos) (by positivity)

/-- Global monotonicity of `P_k ↦ noiseLimitedCoverageProb ... P_k ...` on `ℝ` for `0 ≤ lam_k`. -/
theorem noiseLimitedCoverageProb_monotone_power
    {lam_k β A_L α_L A_NL α_NL B_k G_k σ_sq γ : ℝ} (hlam : 0 ≤ lam_k) (hβ : 0 ≤ β)
    (hAL : 0 < A_L) (hαL : 0 < α_L) (hANL : 0 < A_NL) (hαNL : 0 < α_NL)
    (hB : 0 < B_k) (hG : 0 < G_k) (hσ : 0 < σ_sq) (hγ : 0 < γ) : Monotone
      (fun P_k ↦ noiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ) := by
  intro P₁ P₂ hle; dsimp only
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [noiseLimitedCoverageProb_def]
  · rcases le_or_gt P₂ 0 with hP₂ | hP₂
    · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ (hle.trans hP₂),
        noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ hP₂]
    · rcases le_or_gt P₁ 0 with hP₁ | hP₁
      · rw [noiseLimitedCoverageProb_zero_power _ _ _ _ _ _ _ _ _ _ hP₁]
        exact noiseLimitedCoverageProb_nonneg P₂ hlam_pos.le hβ hAL hαL hANL hαNL hB hG hσ hγ
      · exact hle.eq_or_lt.elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
          (noiseLimitedCoverageProb_strictMonoOn_power hlam_pos hβ hAL hαL hANL hαNL
            hB hG hσ hγ hP₁.le hP₂.le hlt).le

/-- Unblocked free-space specialization (`β = 0`, `α_L = 2`) for `0 ≤ lam_k` and `0 ≤ P_k`. -/
theorem noiseLimitedCoverageProb_zero_blockage_alpha_two
    {lam_k A_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ} (hlam : 0 ≤ lam_k) (hAL : 0 < A_L)
    (hANL : 0 < A_NL) (hαNL : 0 < α_NL) (hP : 0 ≤ P_k) (hB : 0 < B_k) (hG : 0 < G_k)
    (hσ : 0 < σ_sq) (hγ : 0 < γ) :
    noiseLimitedCoverageProb lam_k 0 A_L 2 A_NL α_NL P_k B_k G_k σ_sq γ =
      1 - Real.exp (-π * lam_k * A_L * (P_k * B_k * G_k / (σ_sq * γ))) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp [noiseLimitedCoverageProb_def]
  rcases eq_or_lt_of_le hP with rfl | hP_pos
  · simp [noiseLimitedCoverageProb_def]
  · rw [noiseLimitedCoverageProb_of_pos_eq_radial hlam_pos le_rfl hAL two_pos hANL hαNL hP_pos hB hG
      hσ hγ]
    set ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ); have hξ : 0 < ξ_0 := by positivity
    have hcongr : (∫ r in Ioi (0 : ℝ), noiseLimitedRadialIntegrand 0 A_L 2 A_NL α_NL ξ_0 r) =
        ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * Real.exp (-(A_L * ξ_0)⁻¹ * r ^ (2 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        simp only [noiseLimitedRadialIntegrand, neg_zero, zero_mul, Real.exp_zero, mul_one,
          sub_self, mul_zero, add_zero, Real.rpow_one, Real.rpow_two]; congr 2; ring
    rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (inv_pos.mpr (mul_pos hAL
      hξ)), show (-(1 + 1 : ℝ) / 2) = -1 by norm_num, show ((1 + 1 : ℝ) / 2) = 1 by norm_num,
      Real.rpow_neg_one, inv_inv, Real.Gamma_one]
    congr 2; ring

/-! ### Section 4: Errata Counterexample for Printed Closed-Form Coverage -/

/-- Printed blockage functional `Y(ξ_0)` with `A_i ^ (2 / α_i - 1)` and unscaled `φ ^ (1 / α_i)`. -/
noncomputable def printedNoiseLimitedBlockageY (β A_L α_L A_NL α_NL ξ_0 : ℝ) : ℝ :=
  (∫ ξ in Ioo (0 : ℝ) ξ_0, (A_L ^ (2 / α_L - 1) / (α_L * ξ ^ 2)) *
      ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_L) * Real.exp (-β * φ ^ (1 / α_L) - φ / ξ)) -
    ∫ ξ in Ioo (0 : ℝ) ξ_0, (A_NL ^ (2 / α_NL - 1) / (α_NL * ξ ^ 2)) *
      ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_NL) * Real.exp (-β * φ ^ (1 / α_NL) - φ / ξ)

theorem printedNoiseLimitedBlockageY_def (β A_L α_L A_NL α_NL ξ_0 : ℝ) :
    printedNoiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0 =
      (∫ ξ in Ioo (0 : ℝ) ξ_0, (A_L ^ (2 / α_L - 1) / (α_L * ξ ^ 2)) *
          ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_L) * Real.exp (-β * φ ^ (1 / α_L) - φ / ξ)) -
        ∫ ξ in Ioo (0 : ℝ) ξ_0, (A_NL ^ (2 / α_NL - 1) / (α_NL * ξ ^ 2)) *
          ∫ φ in Ioi (0 : ℝ), φ ^ (2 / α_NL) * Real.exp (-β * φ ^ (1 / α_NL) - φ / ξ) := by rfl

/-- Printed closed-form expression `P_k^{cov}(γ)` using `Γ(1 / α_NL + 1)` and
`printedNoiseLimitedBlockageY`. -/
noncomputable def printedNoiseLimitedCoverageProb
    (lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ) : ℝ :=
  let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ)
  1 - Real.exp (-π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (1 / α_NL + 1) * ξ_0 ^ (2 / α_NL) -
    2 * π * lam_k * printedNoiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0)

theorem printedNoiseLimitedCoverageProb_def
    (lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ : ℝ) :
    printedNoiseLimitedCoverageProb lam_k β A_L α_L A_NL α_NL P_k B_k G_k σ_sq γ =
      let ξ_0 := (P_k * B_k * G_k) / (σ_sq * γ)
      1 - Real.exp (-π * lam_k * A_NL ^ (2 / α_NL) * Real.Gamma (1 / α_NL + 1) * ξ_0 ^ (2 / α_NL) -
        2 * π * lam_k * printedNoiseLimitedBlockageY β A_L α_L A_NL α_NL ξ_0) := by rfl

private theorem gamma_five_quarters_le_one : Real.Gamma (1 / 4 + 1) ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num) (show (2 : ℝ) ∈ Ioi 0 by
    norm_num) (show (0 : ℝ) ≤ 3 / 4 by norm_num) (show (0 : ℝ) ≤ 1 / 4 by norm_num) (by norm_num)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at h
  rwa [show (3 / 4 : ℝ) * 1 + 1 / 4 * 2 = 1 / 4 + 1 by norm_num,
    show (3 / 4 : ℝ) * 1 + 1 / 4 * 1 = 1 by norm_num] at h

/-- Concrete counterexample (`P_s = 6` W): `printedNoiseLimitedCoverageProb < 0`, while
`noiseLimitedCoverageProb ∈ (0, 1)`. -/
theorem printedNoiseLimitedCoverageProb_tableII_neg :
    printedNoiseLimitedCoverageProb 1e-4 2e-3 1e-10 2 1e-14 4 6 10 100 1e-12 10 < 0 ∧
      0 < noiseLimitedCoverageProb 1e-4 2e-3 1e-10 2 1e-14 4 6 10 100 1e-12 10 ∧
      noiseLimitedCoverageProb 1e-4 2e-3 1e-10 2 1e-14 4 6 10 100 1e-12 10 < 1 := by
  refine ⟨?_, noiseLimitedCoverageProb_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), noiseLimitedCoverageProb_lt_one _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩
  rw [printedNoiseLimitedCoverageProb_def]; dsimp only
  set ξ_0 : ℝ := (6 * 10 * 100) / (1e-12 * 10); have hξ_pos : 0 < ξ_0 := by dsimp [ξ_0]; norm_num
  have hrpow14 (s : ℝ) : (1e-14 : ℝ) ^ s = (10 : ℝ) ^ (-14 * s) := by
    rw [show (1e-14 : ℝ) = (10 : ℝ) ^ (-14 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
  have hY_eq : printedNoiseLimitedBlockageY 2e-3 1e-10 2 1e-14 4 ξ_0 =
      noiseLimitedBlockageTerm 2e-3 1 2 ξ_0 -
        (1e7 : ℝ) * noiseLimitedBlockageTerm 2e-3 1 4 ξ_0 := by
    rw [printedNoiseLimitedBlockageY_def, ← noiseLimitedBlockageDoubleIntegral_eq (by norm_num)
      zero_lt_one two_pos hξ_pos, ← noiseLimitedBlockageDoubleIntegral_eq (by norm_num) zero_lt_one
      (by norm_num) hξ_pos, noiseLimitedBlockageDoubleIntegral_def,
      noiseLimitedBlockageDoubleIntegral_def, ← integral_const_mul]
    refine congrArg₂ (· - ·) (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_)
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ?_)
    · rw [show (1e-10 : ℝ) ^ (2 / (2 : ℝ) - 1) = 1 by norm_num, Real.one_rpow]; simp only [one_mul]
    · rw [show (1e-14 : ℝ) ^ (2 / (4 : ℝ) - 1) = (1e7 : ℝ) by rw [hrpow14]; norm_num,
        Real.one_rpow]; simp only [one_mul]; ring
  have hL_le : noiseLimitedBlockageTerm 2e-3 1 2 ξ_0 ≤ (2.5e5 : ℝ) := by
    rw [noiseLimitedBlockageTerm_def, Real.one_rpow]
    have hmaj : IntegrableOn (fun φ : ℝ ↦ Real.exp (-(2e-3 : ℝ) * φ ^ (1 / 2 : ℝ))) (Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) (by norm_num)
        (b := 2e-3) (by norm_num)
    have hint_le := setIntegral_mono_on (integrableOn_blockageIntegrand (s := 2 / (2 : ℝ) - 1)
      (β := 2e-3) (A_i := 1) (α_i := 2) (by norm_num) (by norm_num) zero_le_one hξ_pos)
      hmaj measurableSet_Ioi fun φ (hφ : 0 < φ) ↦ by
        rw [show (2 / (2 : ℝ) - 1) = 0 by norm_num, Real.rpow_zero, one_mul, one_mul]
        exact Real.exp_le_exp.mpr (by linarith [div_pos hφ hξ_pos])
    rw [integral_exp_neg_mul_rpow (by norm_num) (by norm_num),
      show -(1 : ℝ) / (1 / 2) = -((2 : ℕ) : ℝ) by norm_num,
      show (1 : ℝ) / (1 / 2) + 1 = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero,
      Real.Gamma_two, Real.rpow_neg (by norm_num), Real.rpow_natCast] at hint_le; linarith
  have hNL_ge : (1.25e6 : ℝ) ≤ (1e7 : ℝ) * noiseLimitedBlockageTerm 2e-3 1 4 ξ_0 := by
    rw [noiseLimitedBlockageTerm_def, Real.one_rpow]
    have hint_NL := integrableOn_blockageIntegrand (s := 2 / (4 : ℝ) - 1) (β := 2e-3)
      (A_i := 1) (α_i := 4) (by norm_num) (by norm_num) zero_le_one hξ_pos
    have hconst_le : (1 / 2 : ℝ) ≤ ∫ φ in Ioo (0 : ℝ) 1,
        φ ^ (2 / (4 : ℝ) - 1) * Real.exp (-(2e-3 : ℝ) * (1 * φ) ^ (1 / (4 : ℝ)) - φ / ξ_0) := by
      rw [show (1 / 2 : ℝ) = ∫ _φ in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) by simp]
      refine setIntegral_mono_on (integrableOn_const (hs := by simp))
        (hint_NL.mono_set fun _ (hφ : _ ∈ Ioo (0 : ℝ) 1) ↦ hφ.1) measurableSet_Ioo fun φ hφ ↦ ?_
      have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hφ.1 hφ.2.le
        (by norm_num : 2 / (4 : ℝ) - 1 ≤ 0)
      have h2 : φ ^ (1 / (4 : ℝ)) ≤ 1 := Real.rpow_le_one hφ.1.le hφ.2.le (by norm_num)
      have h3 : φ / ξ_0 ≤ 1 / 4 := by rw [div_le_iff₀ hξ_pos]; dsimp [ξ_0]; linarith [hφ.2]
      have h4 : (1 / 2 : ℝ) ≤ Real.exp (-(2e-3 : ℝ) * (1 * φ) ^ (1 / (4 : ℝ)) - φ / ξ_0) :=
        (show (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) by linarith [Real.add_one_le_exp (-1 / 2)]).trans
          (Real.exp_le_exp.mpr (by rw [one_mul]; linarith))
      nlinarith
    linarith [setIntegral_mono_set hint_NL ((ae_restrict_mem measurableSet_Ioi).mono
      fun φ (hφ : 0 < φ) ↦ mul_nonneg (Real.rpow_nonneg hφ.le _) (Real.exp_nonneg _))
      (Filter.Eventually.of_forall fun _ (hφ : _ ∈ Ioo (0 : ℝ) 1) ↦ hφ.1)]
  have hξ_half : ξ_0 ^ (2 / (4 : ℝ)) ≤ (1e8 : ℝ) := by
    rw [show (2 / (4 : ℝ)) = 1 / 2 by norm_num, show (1e8 : ℝ) = ((1e8 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      by rw [← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow hξ_pos.le (by dsimp [ξ_0]; norm_num) (by norm_num)
  have hT0_le : π * 1e-4 * (1e-14 : ℝ) ^ (2 / (4 : ℝ)) * Real.Gamma (1 / 4 + 1) *
      ξ_0 ^ (2 / (4 : ℝ)) ≤ 1 := by
    rw [show (1e-14 : ℝ) ^ (2 / (4 : ℝ)) = (1e-7 : ℝ) by rw [hrpow14]; norm_num]
    have hstep1 : π * 1e-4 * 1e-7 * Real.Gamma (1 / 4 + 1) ≤ 4 * 1e-4 * 1e-7 * 1 :=
      mul_le_mul (by linarith [Real.pi_le_four]) gamma_five_quarters_le_one
        (Real.Gamma_pos_of_pos (by norm_num)).le (by norm_num)
    exact (mul_le_mul hstep1 hξ_half (Real.rpow_nonneg hξ_pos.le _) (by norm_num)).trans
      (by norm_num)
  have hexp_gt : 0 < -π * 1e-4 * (1e-14 : ℝ) ^ (2 / (4 : ℝ)) * Real.Gamma (1 / 4 + 1) *
      ξ_0 ^ (2 / (4 : ℝ)) -
      2 * π * 1e-4 * printedNoiseLimitedBlockageY 2e-3 1e-10 2 1e-14 4 ξ_0 := by
    rw [hY_eq]; nlinarith [Real.two_le_pi]
  linarith [Real.one_lt_exp_iff.mpr hexp_gt]

end Papers.arxiv_2201_01037
