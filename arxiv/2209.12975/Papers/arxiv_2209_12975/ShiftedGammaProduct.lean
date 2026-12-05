module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12975.SystemModel

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Shifted-Gamma Product Density and General-`K` CDF Integral Identity

This module defines the general-`K` shifted-Gamma product probability density function
`harqShiftedGammaProdPDF` for `A_l = ∏ k, (1 + R_{l, k})` (`R_{l, k} ~ Gamma(1 + l_k, Ω_k⁻¹)`),
proves uniform upper bounds and measurability, proves that the pushforward of
`harqGammaProdMeasure Ω l` under `harqProductGain` has density `harqShiftedGammaProdPDF Ω l` for
all `1 ≤ K`, and deduces integrability of `harqShiftedGammaProdPDF`, the general-`K` integral
identity `harqShiftedGammaProdCDF Ω l x = ∫ t in Ioc 0 x, harqShiftedGammaProdPDF Ω l t`, and
continuity of `harqShiftedGammaProdCDF`.

## Main declarations

* `Papers.arxiv_2209_12975.harqShiftedGammaProdPDF`: PDF `f_{A_l}(x)` of `∏ k, (1 + R_{l, k})`.
* `Papers.arxiv_2209_12975.harqShiftedGammaProdPDF_le_inv_scale`: uniform upper bound
  `f_{A_l}(x) ≤ (Ω 0)⁻¹` for `K = m + 1`.
* `Papers.arxiv_2209_12975.harqGammaProdMeasure_map_productGain_eq_withDensity`: pushforward law
  of `A_l` equals `volume.withDensity (ENNReal.ofReal ∘ harqShiftedGammaProdPDF Ω l)` for `1 ≤ K`.
* `Papers.arxiv_2209_12975.harqShiftedGammaProdCDF_eq_integral_PDF`: general-`K` CDF-from-PDF
  integral identity `F_{A_l}(x) = ∫ t in Ioc 0 x, f_{A_l}(t)`.
* `Papers.arxiv_2209_12975.continuous_harqShiftedGammaProdCDF`: continuity of `F_{A_l}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology

namespace Papers.arxiv_2209_12975

/-! ### Shifted-Gamma Product Density `f_{A_l}(x)` and General-`K` Integral Identity -/

/-- The PDF `f_{A_l}(x)` of `A_l = ∏ k, (1 + R_{l, k})` for `R_{l, k} ~ Gamma(1 + l_k, Ω_k⁻¹)`. -/
def harqShiftedGammaProdPDF : {K : ℕ} → (Fin K → ℝ) → (Fin K → ℕ) → ℝ → ℝ
  | 0, _, _, _ => 0
  | m + 1, Ω, l, x =>
    if 0 ≤ x then
      ∫ r' : Fin m → ℝ, (harqProductGain r')⁻¹ *
        gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1)
        ∂(harqGammaProdMeasure (fun j ↦ Ω j.succ) (fun j ↦ l j.succ))
    else 0

/-- At `K = 0` rounds, `harqShiftedGammaProdPDF` is zero. -/
@[simp] theorem harqShiftedGammaProdPDF_zero (Ω : Fin 0 → ℝ) (l : Fin 0 → ℕ) (x : ℝ) :
    harqShiftedGammaProdPDF Ω l x = 0 := by
  simp [harqShiftedGammaProdPDF]

/-- Unfolds `harqShiftedGammaProdPDF` for `K = m + 1` rounds. -/
theorem harqShiftedGammaProdPDF_succ {m : ℕ} (Ω : Fin (m + 1) → ℝ) (l : Fin (m + 1) → ℕ)
    (x : ℝ) :
    harqShiftedGammaProdPDF Ω l x = if 0 ≤ x then ∫ r' : Fin m → ℝ, (harqProductGain r')⁻¹ *
        gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1)
        ∂(harqGammaProdMeasure (fun j ↦ Ω j.succ) (fun j ↦ l j.succ)) else 0 := by
  simp [harqShiftedGammaProdPDF]

/-- Unfolds `harqShiftedGammaProdPDF` for `K = m + 1` on `0 ≤ x`. -/
theorem harqShiftedGammaProdPDF_def {m : ℕ} (Ω : Fin (m + 1) → ℝ) (l : Fin (m + 1) → ℕ)
    {x : ℝ} (hx : 0 ≤ x) : harqShiftedGammaProdPDF Ω l x = ∫ r' : Fin m → ℝ,
      (harqProductGain r')⁻¹ * gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1)
      ∂(harqGammaProdMeasure (fun j ↦ Ω j.succ) (fun j ↦ l j.succ)) := by
  rw [harqShiftedGammaProdPDF_succ, ite_eq_left hx]

/-- `harqShiftedGammaProdPDF` vanishes for `x < 0`. -/
@[simp] theorem harqShiftedGammaProdPDF_of_neg {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) {x : ℝ}
    (hx : x < 0) : harqShiftedGammaProdPDF Ω l x = 0 := by
  cases K with
  | zero => rfl
  | succ m => rw [harqShiftedGammaProdPDF_succ, ite_eq_right (not_le.mpr hx)]

/-- Every coordinate `r k` is positive almost surely under `harqGammaProdMeasure Ω l`. -/
lemma ae_pos_harqGammaProdMeasure {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) :
    ∀ᵐ r ∂harqGammaProdMeasure Ω l, ∀ k : Fin K, 0 < r k := by
  rw [harqGammaProdMeasure_def]; exact TauCeti.Probability.ae_pos_pi_gammaMeasure _ _

/-- The shifted product gain satisfies `1 ≤ harqProductGain r` almost surely under
`harqGammaProdMeasure Ω l`. -/
lemma ae_one_le_harqProductGain {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) :
    ∀ᵐ r ∂harqGammaProdMeasure Ω l, 1 ≤ harqProductGain r :=
  (ae_pos_harqGammaProdMeasure Ω l).mono fun _ hr ↦ one_le_harqProductGain fun k ↦ (hr k).le

/-- For positive scales `∀ k, 0 < Ω k`, `harqShiftedGammaProdPDF Ω l x` is nonnegative. -/
theorem harqShiftedGammaProdPDF_nonneg {K : ℕ} {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin K → ℕ) (x : ℝ) : 0 ≤ harqShiftedGammaProdPDF Ω l x := by
  cases K with
  | zero => exact le_rfl
  | succ m =>
    rcases le_or_gt 0 x with hx | hx
    · rw [harqShiftedGammaProdPDF_def Ω l hx]; refine integral_nonneg_of_ae ?_
      filter_upwards [ae_one_le_harqProductGain _ _] with _ hG
      exact mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans_le hG).le)
        (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ 0)) _)
    · rw [harqShiftedGammaProdPDF_of_neg Ω l hx]

/-- `harqShiftedGammaProdPDF Ω l x = 0` for `x < 1`. -/
theorem harqShiftedGammaProdPDF_of_lt_one {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) {x : ℝ}
    (hx : x < 1) : harqShiftedGammaProdPDF Ω l x = 0 := by
  cases K with
  | zero => rfl
  | succ m =>
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact harqShiftedGammaProdPDF_of_neg Ω l hx0
    · rw [harqShiftedGammaProdPDF_def Ω l hx0]; refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_one_le_harqProductGain _ _] with r' hG
      rw [gammaPDFReal, ite_eq_right (not_le.mpr (by linarith [div_le_self hx0 hG])), mul_zero]; rfl

/-- For `K = 1` and `0 ≤ x`, `harqShiftedGammaProdPDF` is `gammaPDFReal (1 + l 0) (Ω 0)⁻¹ (x - 1)`.
-/
theorem harqShiftedGammaProdPDF_fin_one (Ω : Fin 1 → ℝ) (l : Fin 1 → ℕ) {x : ℝ} (hx : 0 ≤ x) :
    harqShiftedGammaProdPDF Ω l x = gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x - 1) := by
  rw [harqShiftedGammaProdPDF_def Ω l hx]
  have : IsProbabilityMeasure
      (harqGammaProdMeasure (fun j : Fin 0 ↦ Ω j.succ) (fun j : Fin 0 ↦ l j.succ)) :=
    isProbabilityMeasure_harqGammaProdMeasure (fun j : Fin 0 ↦ Fin.elim0 j) _
  rw [show (fun r' : Fin 0 → ℝ ↦ (harqProductGain r')⁻¹ * gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹
        (x / harqProductGain r' - 1)) = fun _ ↦ gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x - 1) from
      funext fun r' ↦ by rw [Subsingleton.elim r' 0, harqProductGain_zero, inv_one, one_mul,
        div_one],
    integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private lemma gammaPDFReal_le_rate {n : ℕ} {r : ℝ} (hr : 0 < r) (y : ℝ) :
    gammaPDFReal (1 + (n : ℝ)) r y ≤ r := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hy)]; exact hr.le
  · rw [show (1 : ℝ) + (n : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      TauCeti.Probability.gammaPDFReal_nat_eq (k := n + 1) (by omega) hy, Nat.add_sub_cancel,
      show r ^ (n + 1) / (n.factorial : ℝ) * y ^ n * Real.exp (-(r * y)) =
        r * ((r * y) ^ n / (n.factorial : ℝ) * Real.exp (-(r * y))) by rw [pow_succ, mul_pow]; ring]
    refine mul_le_of_le_one_right hr.le ?_
    calc (r * y) ^ n / (n.factorial : ℝ) * Real.exp (-(r * y))
        ≤ Real.exp (r * y) * Real.exp (-(r * y)) := mul_le_mul_of_nonneg_right
          (Real.pow_div_factorial_le_exp (x := r * y) (mul_nonneg hr.le hy) n) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma harqShiftedPDFKernel_spec {m : ℕ} {Ω : Fin (m + 1) → ℝ} (hΩ : ∀ k, 0 < Ω k)
    (l : Fin (m + 1) → ℕ) (x : ℝ) :
    let μ' := harqGammaProdMeasure (fun j : Fin m ↦ Ω j.succ) (fun j ↦ l j.succ)
    let f : (Fin m → ℝ) → ℝ := fun r' ↦
      (harqProductGain r')⁻¹ * gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1)
    Measurable f ∧ ∀ᵐ r' ∂μ', 0 ≤ f r' ∧ ‖f r'‖ ≤ (Ω 0)⁻¹ := by
  refine ⟨(measurable_inv.comp measurable_harqProductGain).mul ((measurable_gammaPDFReal _ _).comp
    ((measurable_const.div measurable_harqProductGain).sub_const 1)), ?_⟩
  filter_upwards [ae_one_le_harqProductGain _ _] with r' hG
  have hnn : 0 ≤ (harqProductGain r')⁻¹ *
      gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1) :=
    mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans_le hG).le)
      (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ 0)) _)
  refine ⟨hnn, ?_⟩
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (mul_le_mul (inv_le_one_of_one_le₀ hG) (gammaPDFReal_le_rate (inv_pos.mpr (hΩ 0)) _)
    (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr (hΩ 0)) _) zero_le_one).trans_eq (one_mul _)

/-- Uniform upper bound `harqShiftedGammaProdPDF Ω l x ≤ (Ω 0)⁻¹` for `K = m + 1` rounds. -/
theorem harqShiftedGammaProdPDF_le_inv_scale {m : ℕ} {Ω : Fin (m + 1) → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin (m + 1) → ℕ) (x : ℝ) :
    harqShiftedGammaProdPDF Ω l x ≤ (Ω 0)⁻¹ := by
  rcases lt_or_ge x 0 with hx | hx
  · rw [harqShiftedGammaProdPDF_of_neg Ω l hx]; exact (inv_pos.mpr (hΩ 0)).le
  · rw [harqShiftedGammaProdPDF_def Ω l hx]
    have : IsProbabilityMeasure
        (harqGammaProdMeasure (fun j : Fin m ↦ Ω j.succ) (fun j ↦ l j.succ)) :=
      isProbabilityMeasure_harqGammaProdMeasure (fun j ↦ hΩ j.succ) _
    obtain ⟨hf_meas, hbound⟩ := harqShiftedPDFKernel_spec hΩ l x
    exact (integral_mono_ae ((integrable_const ((Ω 0)⁻¹)).mono' hf_meas.aestronglyMeasurable
      (hbound.mono fun _ h ↦ h.2)) (integrable_const _)
      (hbound.mono fun _ h ↦ (le_abs_self _).trans h.2)).trans_eq (by simp)

/-- `harqShiftedGammaProdPDF Ω l` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_harqShiftedGammaProdPDF {K : ℕ} (Ω : Fin K → ℝ) (l : Fin K → ℕ) :
    Measurable (harqShiftedGammaProdPDF Ω l) := by
  cases K with
  | zero => exact measurable_const
  | succ m =>
    have : SFinite (harqGammaProdMeasure (fun j : Fin m ↦ Ω j.succ) (fun j ↦ l j.succ)) := by
      rw [harqGammaProdMeasure_def]; infer_instance
    have hF : StronglyMeasurable (fun p : ℝ × (Fin m → ℝ) ↦ (harqProductGain p.2)⁻¹ *
        gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (p.1 / harqProductGain p.2 - 1)) :=
      ((measurable_inv.comp (measurable_harqProductGain.comp measurable_snd)).mul
        ((measurable_gammaPDFReal _ _).comp ((measurable_fst.div
          (measurable_harqProductGain.comp measurable_snd)).sub_const 1))).stronglyMeasurable
    rw [show harqShiftedGammaProdPDF Ω l = fun x ↦ if 0 ≤ x then ∫ r', _ ∂_ else 0 from
      funext (harqShiftedGammaProdPDF_succ Ω l)]
    exact Measurable.ite measurableSet_Ici (StronglyMeasurable.integral_prod_right' hF).measurable
      measurable_const

private lemma volume_withDensity_gammaPDF_affine {a r c : ℝ} (hc : 0 < c)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (volume.withDensity (fun r₀ : ℝ ↦ ENNReal.ofReal (gammaPDFReal a r r₀)))
        {r₀ : ℝ | (1 + r₀) * c ∈ s} =
      ∫⁻ x in s, ENNReal.ofReal (c⁻¹ * gammaPDFReal a r (x / c - 1)) ∂volume := by
  let A : Set ℝ := {r₀ : ℝ | (1 + r₀) * c ∈ s}
  have hA : MeasurableSet A := hs.preimage ((measurable_const.add measurable_id).mul_const c)
  let g : ℝ → ℝ≥0∞ :=
    fun x ↦ s.indicator (fun y : ℝ ↦ ENNReal.ofReal (gammaPDFReal a r (y / c - 1))) x
  have hg_meas : Measurable g := (Measurable.ennreal_ofReal ((measurable_gammaPDFReal a r).comp
    ((measurable_id.div_const c).sub_const 1))).indicator hs
  rw [withDensity_apply _ hA, ← lintegral_indicator hA, show A.indicator
      (fun r₀ : ℝ ↦ ENNReal.ofReal (gammaPDFReal a r r₀)) = fun r₀ ↦ g (c * (r₀ + 1)) from by
    ext r₀
    dsimp only [g]
    by_cases hr₀ : r₀ ∈ A
    · have hr₀' : c * (r₀ + 1) ∈ s := by
        simpa only [A, Set.mem_ofPred_eq, mul_comm, add_comm] using hr₀
      rw [indicator_of_mem hr₀, indicator_of_mem hr₀', mul_div_cancel_left₀ _ hc.ne',
        add_sub_cancel_right]
    · have hr₀' : c * (r₀ + 1) ∉ s := by
        simpa only [A, Set.mem_ofPred_eq, mul_comm, add_comm] using hr₀
      rw [indicator_of_notMem hr₀, indicator_of_notMem hr₀']]
  rw [lintegral_add_right_eq_self (fun u ↦ g (c * u)) 1, show ∫⁻ u : ℝ, g (c * u) ∂volume =
      ENNReal.ofReal c⁻¹ * ∫⁻ x : ℝ, g x ∂volume from by
    simp_rw [← smul_eq_mul (a := c)]
    rw [← lintegral_map hg_meas (measurable_const_smul c), Measure.map_addHaar_smul volume hc.ne',
      Module.finrank_self, pow_one, abs_inv, abs_of_pos hc, lintegral_smul_measure, smul_eq_mul],
    ← lintegral_const_mul _ hg_meas]; dsimp [g]; rw [← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (inv_pos.mpr hc).le]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- For `1 ≤ K` and `∀ k, 0 < Ω k`, `(harqGammaProdMeasure Ω l).map harqProductGain` has density
`harqShiftedGammaProdPDF Ω l` with respect to Lebesgue measure. -/
theorem harqGammaProdMeasure_map_productGain_eq_withDensity {K : ℕ} (hK : 1 ≤ K)
    {Ω : Fin K → ℝ} (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) :
    (harqGammaProdMeasure Ω l).map harqProductGain =
      volume.withDensity (fun x ↦ ENNReal.ofReal (harqShiftedGammaProdPDF Ω l x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  let μ₀ := gammaMeasure (1 + (l 0 : ℝ)) (Ω 0)⁻¹
  let μ' := harqGammaProdMeasure (fun j : Fin m ↦ Ω j.succ) (fun j ↦ l j.succ)
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_gammaMeasure (by positivity) (inv_pos.mpr (hΩ 0))
  have : IsProbabilityMeasure μ' := isProbabilityMeasure_harqGammaProdMeasure (fun j ↦ hΩ j.succ) _
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have he : MeasurePreserving e (harqGammaProdMeasure Ω l) (μ₀.prod μ') := by
    dsimp only [μ₀, μ']
    rw [harqGammaProdMeasure_def, harqGammaProdMeasure_def]
    simpa only [Fin.succAbove_zero] using measurePreserving_piFinSuccAbove
      (fun k : Fin (m + 1) ↦ gammaMeasure (1 + (l k : ℝ)) (Ω k)⁻¹) 0
  let Φ : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ (1 + p.1) * harqProductGain p.2
  have hΦ_meas : Measurable Φ :=
    (measurable_const.add measurable_fst).mul (measurable_harqProductGain.comp measurable_snd)
  rw [show harqProductGain (K := m + 1) = Φ ∘ e from by
      ext r
      dsimp only [Function.comp_apply, Φ, e]
      rw [harqProductGain_def, Fin.prod_univ_succ, harqProductGain_def,
        MeasurableEquiv.piFinSuccAbove_apply]
      simp only [Fin.insertNthEquiv_zero, Fin.consEquiv_symm_apply]
      rfl,
    ← Measure.map_map hΦ_meas e.measurable, he.map_eq]
  ext s hs; rw [Measure.map_apply hΦ_meas hs, Measure.prod_apply_symm (hs.preimage hΦ_meas)]
  rw [lintegral_congr_ae (by
    filter_upwards [ae_pos_harqGammaProdMeasure _ _] with r' hr'
    exact volume_withDensity_gammaPDF_affine (harqProductGain_pos fun j ↦ (hr' j).le) hs)]
  let F : ℝ → (Fin m → ℝ) → ℝ≥0∞ := fun x r' ↦ ENNReal.ofReal
    ((harqProductGain r')⁻¹ * gammaPDFReal (1 + (l 0 : ℝ)) (Ω 0)⁻¹ (x / harqProductGain r' - 1))
  have hF_meas : Measurable (Function.uncurry F) := Measurable.ennreal_ofReal
    ((measurable_inv.comp (measurable_harqProductGain.comp measurable_snd)).mul
      ((measurable_gammaPDFReal _ _).comp
        ((measurable_fst.div (measurable_harqProductGain.comp measurable_snd)).sub_const 1)))
  rw [lintegral_lintegral_swap (μ := μ') (ν := volume.restrict s) (f := fun r' x ↦ F x r')
    (hF_meas.comp measurable_swap).aemeasurable, withDensity_apply _ hs]
  refine lintegral_congr fun x ↦ ?_
  rcases lt_or_ge x 0 with hx | hx
  · rw [harqShiftedGammaProdPDF_of_neg Ω l hx, ENNReal.ofReal_zero]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_one_le_harqProductGain _ _] with r' hG
    have hneg : x / harqProductGain r' - 1 < 0 := by
      linarith [div_nonpos_of_nonpos_of_nonneg hx.le (by positivity : 0 ≤ harqProductGain r')]
    dsimp [F]; rw [gammaPDFReal, ite_eq_right (not_le.mpr hneg), mul_zero, ENNReal.ofReal_zero]
  · rw [harqShiftedGammaProdPDF_def Ω l hx]
    obtain ⟨hf₀_meas, h_ae⟩ := harqShiftedPDFKernel_spec hΩ l x
    exact (ofReal_integral_eq_lintegral_ofReal
      ((integrable_const ((Ω 0)⁻¹)).mono' hf₀_meas.aestronglyMeasurable
        (h_ae.mono fun _ h ↦ h.2)) (h_ae.mono fun _ h ↦ h.1)).symm

/-- For `1 ≤ K` and `∀ k, 0 < Ω k`, `harqShiftedGammaProdPDF Ω l` is integrable on `ℝ`. -/
theorem integrable_harqShiftedGammaProdPDF {K : ℕ} (hK : 1 ≤ K) {Ω : Fin K → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) : Integrable (harqShiftedGammaProdPDF Ω l) := by
  have : IsProbabilityMeasure (harqGammaProdMeasure Ω l) :=
    isProbabilityMeasure_harqGammaProdMeasure hΩ l
  have : IsProbabilityMeasure ((harqGammaProdMeasure Ω l).map harqProductGain) :=
    (Measure.isProbabilityMeasure_map_iff measurable_harqProductGain.aemeasurable).mpr inferInstance
  exact TauCeti.Probability.integrable_of_eq_withDensity
    (harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l)
    (measurable_harqShiftedGammaProdPDF Ω l).aemeasurable
    (ae_of_all _ (harqShiftedGammaProdPDF_nonneg hΩ l))

/-- For `1 ≤ K` and `∀ k, 0 < Ω k`, `harqShiftedGammaProdCDF Ω l x` equals
`∫ t in Ioc 0 x, harqShiftedGammaProdPDF Ω l t`. -/
theorem harqShiftedGammaProdCDF_eq_integral_PDF {K : ℕ} (hK : 1 ≤ K) {Ω : Fin K → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) (x : ℝ) :
    harqShiftedGammaProdCDF Ω l x = ∫ t in Ioc 0 x, harqShiftedGammaProdPDF Ω l t := by
  have : IsProbabilityMeasure (harqGammaProdMeasure Ω l) :=
    isProbabilityMeasure_harqGammaProdMeasure hΩ l
  rw [harqShiftedGammaProdCDF_def,
    show {r : Fin K → ℝ | harqProductGain r ≤ x} = harqProductGain ⁻¹' Iic x from rfl,
    ← map_measureReal_apply measurable_harqProductGain measurableSet_Iic,
    harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l,
    TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (harqShiftedGammaProdPDF_nonneg hΩ l)) measurableSet_Iic
      (measurable_harqShiftedGammaProdPDF Ω l).aemeasurable.restrict]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Iic
    Ioc_subset_Iic_self fun t ht ↦ harqShiftedGammaProdPDF_of_lt_one Ω l ?_
  have ht0 : t ≤ 0 := by
    by_contra hgt
    push Not at hgt
    exact ht.2 ⟨hgt, ht.1⟩
  linarith

/-- For `1 ≤ K` and positive scales `∀ k, 0 < Ω k`, `harqShiftedGammaProdCDF Ω l` is continuous. -/
theorem continuous_harqShiftedGammaProdCDF {K : ℕ} (hK : 1 ≤ K) {Ω : Fin K → ℝ}
    (hΩ : ∀ k, 0 < Ω k) (l : Fin K → ℕ) : Continuous (harqShiftedGammaProdCDF Ω l) := by
  have : IsProbabilityMeasure (harqGammaProdMeasure Ω l) :=
    isProbabilityMeasure_harqGammaProdMeasure hΩ l
  let ν := (harqGammaProdMeasure Ω l).map harqProductGain
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_harqProductGain.aemeasurable).mpr inferInstance
  have hno : NullSingletonClass ν := by
    change NullSingletonClass ((harqGammaProdMeasure Ω l).map harqProductGain)
    rw [harqGammaProdMeasure_map_productGain_eq_withDensity hK hΩ l]; infer_instance
  rw [show harqShiftedGammaProdCDF Ω l = cdf ν from funext fun x ↦ by
    rw [harqShiftedGammaProdCDF_def, cdf_eq_real]
    exact (map_measureReal_apply measurable_harqProductGain measurableSet_Iic).symm]
  exact Measure.continuous_cdf_of_noAtoms ν

end Papers.arxiv_2209_12975

end
