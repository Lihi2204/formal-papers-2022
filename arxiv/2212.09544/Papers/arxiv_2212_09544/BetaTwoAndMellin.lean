module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2212_09544.TwoF0Mixture

import PaperLib.Probability.Distributions.MonotonePushforward
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Measurability

/-!
# Beta Distribution of the Second Kind, Mellin Transforms, and the `₂ℱ₀` Mixture Law

Re-exports `B2Distribution`, `BetaTwoMellin`, and `TwoF0Mixture` and formalizes the Proposition
3.1 counterexample witness, `₂ℱ₀` Mellin transform, scale invariance, first
moment, and quantile uniqueness (Section 3.4) from Gardini, Greco, and Trivisano
(`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `b2PDFReal_eq_paper`, `b2PDFReal_pos`, `isProbabilityMeasure_b2Measure`,
  `integral_b2PDFReal_eq_one` (via `B2Distribution`): normalizing constant and probability
  properties of `B2(b, p, q)`.
* `tendsto_rpow_mul_b2PDFReal_nhdsGT`, `tendsto_b2PDFReal_nhdsGT_atTop_of_lt_one`,
  `tendsto_b2PDFReal_nhdsGT_of_eq_one`, `tendsto_b2PDFReal_nhdsGT_zero_of_one_lt`,
  `tendsto_rpow_mul_b2PDFReal_atTop`, `b2Measure_map_sqrt`, `studentTMeasure_map_mul_sq`
  (via `B2Distribution`): zero-boundary and tail asymptotics, induced prior on `σ = √(σ²)`, and
  Half-`t` equivalence.
* `mellin_gammaPDFReal`, `mellin_b2PDFReal`, `mellin_mulConv_eq_mul` (via `BetaTwoMellin`):
  Mellin transforms of the Gamma and B2 densities and multiplicative convolution identity.
* `twoF0PDFReal_eq_hypergeometric2F0`, `twoF0PDFReal_eq_integral_gamma_mul_b2`,
  `b2Measure_bind_gammaMeasure_eq_twoF0Measure` (via `TwoF0Mixture`),
  `prop2f0_erratum_integrates_half`, `mellin_twoF0PDFReal`, `map_mul_twoF0Measure`,
  `integrable_id_twoF0Measure_iff`, `integral_id_twoF0Measure`,
  `existsUnique_scale_cdf_twoF0Measure`: Proposition 3.1, counterexample
  witness, mixture law, Mellin transform, moments, and calibration.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Section 3.2 & 3.4: Proposition 3.1, Counterexample, Calibration -/

private lemma prop2f0_erratum_pointwise (x : ℝ) (hx : 0 < x) :
    ((1 : ℝ) / 1) ^ (2 : ℝ) *
        (Real.Gamma (1 + 2 - 1) / (Real.Gamma 1 * ProbabilityTheory.beta 2 2)) *
        x ^ (-(2 : ℝ) - 1) * hypergeometric2F0Neg (2 + 2) (1 + 2) (-(1 / (x * 1))) =
      (1 / 2 : ℝ) * twoF0PDFReal 2 1 1 2 x := by
  have htrue := twoF0PDFReal_eq_hypergeometric2F0 (α := 2) (β := 1) (b := 1) (p := 1) (q := 2)
    two_pos one_pos one_pos one_pos two_pos hx
  rw [div_one] at htrue
  rw [htrue]
  norm_num [show (1 + 2 - 1 : ℝ) = 2 by ring, show (1 + 2 : ℝ) = 3 by ring,
    Real.Gamma_two, show (3 : ℝ) = 2 + 1 by ring, Real.Gamma_add_one two_pos.ne']
  ring

/-- Counterexample witness for Proposition 3.1 (`3_Balanced_priors.tex` lines 63–74,
`README.md#formalization-notes`): at `α = 2, β = 1, b = 1, p = 1, q = 2`, the paper's
`Γ(1 + α - p)` variant of Eq. (6) equals `(1 / 2) * twoF0PDFReal 2 1 1 2 x` on `(0, ∞)`
and integrates to `1 / 2 ≠ 1`. -/
theorem prop2f0_erratum_integrates_half :
    (∀ x > (0 : ℝ),
      ((1 : ℝ) / 1) ^ (2 : ℝ) *
          (Real.Gamma (1 + 2 - 1) / (Real.Gamma 1 * ProbabilityTheory.beta 2 2)) *
          x ^ (-(2 : ℝ) - 1) * hypergeometric2F0Neg (2 + 2) (1 + 2) (-(1 / (x * 1))) =
        (1 / 2 : ℝ) * twoF0PDFReal 2 1 1 2 x) ∧
    (∫ x in Ioi (0 : ℝ),
      ((1 : ℝ) / 1) ^ (2 : ℝ) *
          (Real.Gamma (1 + 2 - 1) / (Real.Gamma 1 * ProbabilityTheory.beta 2 2)) *
          x ^ (-(2 : ℝ) - 1) *
            hypergeometric2F0Neg (2 + 2) (1 + 2) (-(1 / (x * 1)))) = 1 / 2 := by
  refine ⟨prop2f0_erratum_pointwise, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ prop2f0_erratum_pointwise x hx,
    integral_const_mul]
  have hzero : ∫ x in (Ioi (0 : ℝ))ᶜ, twoF0PDFReal 2 1 1 2 x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦
      twoF0PDFReal_of_nonpos (not_lt.mp hx) 2 1 1 2
  have hint_Ioi : ∫ x in Ioi (0 : ℝ), twoF0PDFReal 2 1 1 2 x = ∫ x, twoF0PDFReal 2 1 1 2 x := by
    rw [← integral_add_compl measurableSet_Ioi
      (integrable_twoF0PDFReal two_pos one_pos one_pos two_pos), hzero, add_zero]
  rw [hint_Ioi, integral_twoF0PDFReal_eq_one two_pos one_pos one_pos two_pos, mul_one]

/-- Mellin transform convergence of `twoF0PDFReal α (β / b) p q` on the strip
`max (1 - p) (1 - α) < Re(z) < 1 + q`. -/
theorem mellinConvergent_twoF0PDFReal {α β b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {z : ℂ} (hz1 : max (1 - p) (1 - α) < z.re) (hz2 : z.re < 1 + q) :
    MellinConvergent (fun x ↦ (twoF0PDFReal α (β / b) p q x : ℂ)) z := by
  have hz_p : 1 - p < z.re := (le_max_left _ _).trans_lt hz1
  have hz_α : 1 - α < z.re := (le_max_right _ _).trans_lt hz1
  have hm := (mellinConvergent_gammaPDFReal hα hβ hz_α).mellinMulConv
    (mellinConvergent_b2PDFReal hb hp hq hz_p hz2)
  rw [MellinConvergent] at hm ⊢
  refine hm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [mellinMulConv_gamma_b2_eq_twoF0PDFReal hα hβ hb hp hq hx]

/-- Closed-form Mellin transform of the `₂ℱ₀` density on `max (1 - p) (1 - α) < Re(z) < 1 + q`. -/
theorem mellin_twoF0PDFReal {α β b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    {z : ℂ} (hz1 : max (1 - p) (1 - α) < z.re) (hz2 : z.re < 1 + q) :
    mellin (fun x ↦ (twoF0PDFReal α (β / b) p q x : ℂ)) z =
      ((b / β : ℝ) : ℂ) ^ (z - 1) * Complex.Gamma (α + z - 1) *
        Complex.Gamma (p + z - 1) * Complex.Gamma (q - z + 1) /
        (Complex.Gamma α * Complex.Gamma p * Complex.Gamma q) := by
  have hz_p : 1 - p < z.re := (le_max_left _ _).trans_lt hz1
  have hz_α : 1 - α < z.re := (le_max_right _ _).trans_lt hz1
  have hm_eq : mellin (fun x ↦ (twoF0PDFReal α (β / b) p q x : ℂ)) z =
      mellin (MeasureTheory.mellinMulConv (fun u ↦ (ProbabilityTheory.gammaPDFReal α β u : ℂ))
        (fun y ↦ (b2PDFReal b p q y : ℂ))) z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [smul_eq_mul, mellinMulConv_gamma_b2_eq_twoF0PDFReal hα hβ hb hp hq hx]
  rw [hm_eq, mellin_mulConv_eq_mul (mellinConvergent_gammaPDFReal hα hβ hz_α)
      (mellinConvergent_b2PDFReal hb hp hq hz_p hz2),
    mellin_gammaPDFReal hβ hz_α, mellin_b2PDFReal hb hp hq hz_p hz2]
  have hcpow : ((β : ℂ)⁻¹) ^ (z - 1) * (b : ℂ) ^ (z - 1) = ((b / β : ℝ) : ℂ) ^ (z - 1) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hb.le (inv_nonneg.mpr hβ.le), Complex.ofReal_inv, mul_comm]
  rw [← hcpow]
  ring

/-- Positive scaling of `twoF0Measure`: `(twoF0Measure α scale p q).map (c * ·) =
twoF0Measure α (scale / c) p q`. -/
theorem map_mul_twoF0Measure {c : ℝ} (hc : 0 < c) (α scale p q : ℝ) :
    (twoF0Measure α scale p q).map (c * ·) = twoF0Measure α (scale / c) p q := by
  by_cases h : 0 < α ∧ 0 < scale ∧ 0 < p ∧ 0 < q
  · obtain ⟨hα, hs, hp, hq⟩ := h
    have h2f0_eq : ∀ s', twoF0PDF α s' p q = fun x ↦ ENNReal.ofReal (twoF0PDFReal α s' p q x) :=
      fun s' ↦ funext (twoF0PDF_eq_ofReal α s' p q)
    rw [twoF0Measure_of_pos hα hs hp hq, twoF0Measure_of_pos hα (div_pos hs hc) hp hq,
      h2f0_eq, h2f0_eq]
    have hmap := ProbabilityTheory.map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := twoF0PDFReal α scale p q) (g := fun x : ℝ ↦ c * x) (h := fun y : ℝ ↦ y / c)
      (h' := fun _ : ℝ ↦ c⁻¹)
      (by fun_prop)
      (fun x hx ↦ ⟨mul_pos hc hx, mul_div_cancel_left₀ x hc.ne'⟩)
      (fun y hy ↦ ⟨div_pos hy hc, mul_div_cancel₀ y hc.ne'⟩)
      (fun y _ ↦ ((hasDerivAt_id y).div_const c).congr_deriv (one_div c))
      (fun _ _ ↦ (inv_pos.mpr hc).le)
      (fun x hx ↦ twoF0PDFReal_of_nonpos hx.le α scale p q)
    rw [hmap]
    congr 1
    funext y
    by_cases hy : 0 < y
    · rw [ite_eq_left hy, twoF0PDFReal_of_pos hα hs hp hq (div_pos hy hc),
        twoF0PDFReal_of_pos hα (div_pos hs hc) hp hq hy]
      have harg : (y / c) * scale = y * (scale / c) := by ring
      rw [harg]
      congr 1
      ring
    · rw [ite_eq_right hy, twoF0PDFReal_of_nonpos (not_lt.mp hy)]
  · have h' : ¬ (0 < α ∧ 0 < scale / c ∧ 0 < p ∧ 0 < q) := by
      simpa only [div_pos_iff_of_pos_right hc] using h
    rw [twoF0Measure_of_not_pos h, twoF0Measure_of_not_pos h', Measure.map_zero]

/-- Scale invariance of the `₂ℱ₀` CDF (Eq. (20), `3_Balanced_priors.tex` line 255). -/
theorem cdf_twoF0Measure_div_eq {α β b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (c : ℝ) :
    cdf (twoF0Measure α (β / b) p q) c = cdf (twoF0Measure α β p q) (c / b) := by
  let _ := isProbabilityMeasure_twoF0Measure hα hβ hp hq
  let _ := isProbabilityMeasure_twoF0Measure hα (div_pos hβ hb) hp hq
  have hm_mul : Measurable (fun x : ℝ ↦ b * x) := measurable_const_mul b
  rw [← map_mul_twoF0Measure hb α β p q, ProbabilityTheory.cdf_eq_real,
    ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply hm_mul measurableSet_Iic]
  have hpre : ((b * ·) ⁻¹' Iic c) = Iic (c / b) := by
    ext x
    simp only [mem_preimage, mem_Iic, le_div_iff₀' hb]
  rw [hpre, measureReal_def]

/-- Almost sure positivity of a `twoF0Measure` random variable. -/
lemma ae_mem_Ioi_twoF0Measure {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    ∀ᵐ x ∂twoF0Measure α scale p q, x ∈ Ioi 0 := by
  rw [twoF0Measure_of_pos hα hs hp hq, ae_withDensity_iff (measurable_twoF0PDF α scale p q)]
  refine Eventually.of_forall fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [twoF0PDF_of_nonpos (not_lt.mp hnot)]

private lemma lintegral_ofReal_twoF0Measure_eq {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    ∫⁻ x, ENNReal.ofReal (max x 0) ∂twoF0Measure α scale p q =
      ENNReal.ofReal (α / scale) *
        ∫⁻ y, ENNReal.ofReal (max y 0)
          ∂ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 1 := by
  have hm_max : Measurable (fun x : ℝ ↦ ENNReal.ofReal (max x 0)) :=
    (measurable_id.max measurable_const).ennreal_ofReal
  have hm_κ : Measurable (fun y : ℝ ↦ ProbabilityTheory.gammaMeasure α (scale / y)) := by
    fun_prop
  have hbind := b2Measure_bind_gammaMeasure_eq_twoF0Measure hα hs one_pos hp hq
  rw [div_one] at hbind
  rw [← hbind, MeasureTheory.Measure.lintegral_bind hm_κ.aemeasurable hm_max.aemeasurable]
  have hae : (fun y : ℝ ↦
        ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂ProbabilityTheory.gammaMeasure α (scale / y)) =ᵐ[
      b2Measure 1 p q]
      fun y : ℝ ↦ ENNReal.ofReal (α / scale) * ENNReal.ofReal (max y 0) := by
    filter_upwards [ae_mem_Ioi_b2Measure 1 p q] with y (hy : 0 < y)
    have hsy : 0 < scale / y := div_pos hs hy
    let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hα hsy
    have hint : Integrable (fun x : ℝ ↦ max x 0)
        (ProbabilityTheory.gammaMeasure α (scale / y)) := by
      refine (TauCeti.Probability.integrable_rpow_gammaMeasure_iff hα hsy 1 |>.mpr
        (by linarith)).congr ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α (scale / y)] with x hx
      rw [Real.rpow_one, max_eq_left hx.le]
    have hnn : 0 ≤ᵐ[ProbabilityTheory.gammaMeasure α (scale / y)] fun x : ℝ ↦ max x 0 :=
      Eventually.of_forall fun x ↦ le_max_right x 0
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    have heq_int : ∫ x, max x 0 ∂ProbabilityTheory.gammaMeasure α (scale / y) =
        ∫ x, x ∂ProbabilityTheory.gammaMeasure α (scale / y) := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure α (scale / y)] with x hx
      exact max_eq_left hx.le
    rw [heq_int, TauCeti.Probability.integral_id_gammaMeasure hα hsy,
      div_div_eq_mul_div, ← div_mul_eq_mul_div, max_eq_left hy.le,
      ENNReal.ofReal_mul (div_pos hα hs).le]
  rw [lintegral_congr_ae hae, lintegral_const_mul _ hm_max, b2Measure_def]

/-- The first moment of `twoF0Measure α scale p q` exists iff `1 < q`. -/
theorem integrable_id_twoF0Measure_iff {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    Integrable id (twoF0Measure α scale p q) ↔ 1 < q := by
  let μtwo := twoF0Measure α scale p q
  let μgb2 := ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 1
  have hint_iff : ∀ (μ : Measure ℝ), (∀ᵐ x ∂μ, x ∈ Ioi 0) →
      (Integrable id μ ↔ ∫⁻ x, ENNReal.ofReal (max x 0) ∂μ < ⊤) := by
    intro μ hpos
    have heq : ∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ = ∫⁻ x, ENNReal.ofReal (max x 0) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with x (hx : 0 < x)
      rw [Real.norm_of_nonneg hx.le, max_eq_left hx.le]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨aestronglyMeasurable_id, ?_⟩⟩
    · have hf := h.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_norm] at hf
      change ∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ < ⊤ at hf
      rwa [heq] at hf
    · rw [hasFiniteIntegral_iff_norm]
      change ∫⁻ x, ENNReal.ofReal ‖x‖ ∂μ < ⊤
      rwa [heq]
  rw [hint_iff μtwo (ae_mem_Ioi_twoF0Measure hα hs hp hq),
    lintegral_ofReal_twoF0Measure_eq hα hs hp hq, ENNReal.mul_lt_top_iff]
  have hc0 : ENNReal.ofReal (α / scale) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (div_pos hα hs)
  have hctop : ENNReal.ofReal (α / scale) < ⊤ := ENNReal.ofReal_lt_top
  have hgb2_iff : Integrable id μgb2 ↔ 1 < q := by
    simpa only [mul_one] using
      ProbabilityTheory.integrable_id_generalizedBetaPrimeMeasure_iff hp hq one_pos one_pos
  rw [← hgb2_iff, hint_iff μgb2
    (ProbabilityTheory.ae_mem_Ioi_generalizedBetaPrimeMeasure p q 1 1)]
  constructor
  · rintro (⟨_, hlt⟩ | h0 | h0)
    · exact hlt
    · exact absurd h0 hc0
    · rw [h0]; exact ENNReal.zero_lt_top
  · intro hlt
    exact Or.inl ⟨hctop, hlt⟩

/-- Boundary sharpness: at `q = 1`, the first moment of `twoF0Measure α scale p 1` diverges. -/
theorem not_integrable_id_twoF0Measure_one {α scale p : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) :
    ¬ Integrable id (twoF0Measure α scale p 1) := by
  rw [integrable_id_twoF0Measure_iff hα hs hp one_pos]
  exact lt_irrefl 1

/-- Mean of `twoF0Measure α scale p q` when `1 < q`: `α * p / (scale * (q - 1))`. -/
theorem integral_id_twoF0Measure {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 1 < q) :
    ∫ x, x ∂twoF0Measure α scale p q = α * p / (scale * (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hnn_two : 0 ≤ᵐ[twoF0Measure α scale p q] fun x : ℝ ↦ x := by
    filter_upwards [ae_mem_Ioi_twoF0Measure hα hs hp hq0] with x (hx : 0 < x)
    exact hx.le
  have heq_two : (fun x : ℝ ↦ ENNReal.ofReal x) =ᵐ[twoF0Measure α scale p q]
      fun x : ℝ ↦ ENNReal.ofReal (max x 0) := by
    filter_upwards [ae_mem_Ioi_twoF0Measure hα hs hp hq0] with x (hx : 0 < x)
    rw [max_eq_left hx.le]
  have hnn_gb2 : 0 ≤ᵐ[ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 1] fun y : ℝ ↦ y := by
    filter_upwards [ProbabilityTheory.ae_mem_Ioi_generalizedBetaPrimeMeasure p q 1 1]
      with y (hy : 0 < y)
    exact hy.le
  have heq_gb2 :
      (fun y : ℝ ↦ ENNReal.ofReal y) =ᵐ[ProbabilityTheory.generalizedBetaPrimeMeasure p q 1 1]
        fun y : ℝ ↦ ENNReal.ofReal (max y 0) := by
    filter_upwards [ProbabilityTheory.ae_mem_Ioi_generalizedBetaPrimeMeasure p q 1 1]
      with y (hy : 0 < y)
    rw [max_eq_left hy.le]
  rw [integral_eq_lintegral_of_nonneg_ae hnn_two aestronglyMeasurable_id,
    lintegral_congr_ae heq_two, lintegral_ofReal_twoF0Measure_eq hα hs hp hq0,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_pos hα hs).le,
    ← lintegral_congr_ae heq_gb2,
    ← integral_eq_lintegral_of_nonneg_ae hnn_gb2 aestronglyMeasurable_id,
    ProbabilityTheory.integral_id_generalizedBetaPrimeMeasure_eq_Gamma hp one_pos one_pos
      (by linarith)]
  have hGp : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hGq1 : Real.Gamma (q - 1) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hq)).ne'
  have hGq : Real.Gamma q = (q - 1) * Real.Gamma (q - 1) := by
    have h := Real.Gamma_add_one (sub_pos.mpr hq).ne'
    rwa [sub_add_cancel] at h
  rw [inv_one, Real.Gamma_add_one hp.ne', hGq]
  simp only [one_mul]
  field_simp

/-- At `α = β` and `scale = β / b`, the mean of `twoF0Measure β (β / b) p q` simplifies to
`b * p / (q - 1)` whenever `1 < q`. -/
theorem integral_id_twoF0Measure_eq_scale_mul {β b p q : ℝ}
    (hβ : 0 < β) (hb : 0 < b) (hp : 0 < p) (hq : 1 < q) :
    ∫ x, x ∂twoF0Measure β (β / b) p q = b * p / (q - 1) := by
  rw [integral_id_twoF0Measure hβ (div_pos hβ hb) hp hq]
  field_simp

/-- The CDF of `twoF0Measure α scale p q` is everywhere continuous. -/
theorem continuous_cdf_twoF0Measure {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    Continuous (cdf (twoF0Measure α scale p q)) := by
  let _ := isProbabilityMeasure_twoF0Measure hα hs hp hq
  have hnull : NullSingletonClass (twoF0Measure α scale p q) := by
    rw [twoF0Measure_of_pos hα hs hp hq]
    infer_instance
  exact Measure.continuous_cdf_of_noAtoms _

/-- The CDF of `twoF0Measure α scale p q` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_cdf_twoF0Measure_Ici {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    StrictMonoOn (cdf (twoF0Measure α scale p q)) (Ici 0) := by
  let _ := isProbabilityMeasure_twoF0Measure hα hs hp hq
  intro a (ha : 0 ≤ a) b _ hab
  rw [← Measure.measure_Ioc_pos_iff_cdf_lt, twoF0Measure_of_pos hα hs hp hq,
    withDensity_apply _ measurableSet_Ioc]
  rw [setLIntegral_pos_iff (measurable_twoF0PDF α scale p q)]
  have hsub : Ioc a b ⊆ {x | twoF0PDF α scale p q x ≠ 0} ∩ Ioc a b := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx0 : 0 < x := lt_of_le_of_lt ha hx.1
    change twoF0PDF α scale p q x ≠ 0
    rw [twoF0PDF_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact twoF0PDFReal_pos hα hs hp hq hx0
  have hpos_vol : 0 < volume (Ioc a b) := by
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    exact sub_pos.mpr hab
  exact lt_of_lt_of_le hpos_vol (measure_mono hsub)

/-- Quantile calibration uniqueness (Eq. (20), Section 3.4): for every `c > 0` and
target probability `π₀ ∈ (0, 1)`, there is a unique scale `b > 0` such that
`ℙ_{₂ℱ₀(α, β / b, p, q)}[V ≤ c] = π₀`. -/
theorem existsUnique_scale_cdf_twoF0Measure {α β p q c π₀ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hq : 0 < q) (hc : 0 < c) (hπ : π₀ ∈ Ioo 0 1) :
    ∃! b : ℝ, 0 < b ∧ cdf (twoF0Measure α (β / b) p q) c = π₀ := by
  let μ := twoF0Measure α β p q
  let _ := isProbabilityMeasure_twoF0Measure hα hβ hp hq
  have hcont : Continuous (cdf μ) := continuous_cdf_twoF0Measure hα hβ hp hq
  have hmono : StrictMonoOn (cdf μ) (Ici 0) := strictMonoOn_cdf_twoF0Measure_Ici hα hβ hp hq
  have hnull : NullSingletonClass μ := by
    dsimp only [μ]; rw [twoF0Measure_of_pos hα hβ hp hq]; infer_instance
  have hIio0 : μ (Iio 0) = 0 :=
    measure_mono_null (fun _ hx ↦ not_lt.mpr (mem_Iio.mp hx).le)
      (ae_iff.mp (ae_mem_Ioi_twoF0Measure hα hβ hp hq))
  have hcdf0 : cdf μ 0 = 0 := Measure.cdf_eq_zero_of_measure_Iio_eq_zero μ hIio0
  have htend := ProbabilityTheory.tendsto_cdf_atTop μ
  obtain ⟨M0, hM0⟩ := (htend.eventually (eventually_gt_nhds hπ.2)).exists_forall_of_atTop
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_gt : π₀ < cdf μ M := hM0 M (le_max_left _ _)
  have hmem : π₀ ∈ Icc (cdf μ 0) (cdf μ M) := ⟨hcdf0.symm ▸ hπ.1.le, hM_gt.le⟩
  obtain ⟨u, huIcc, hu_eq⟩ := intermediate_value_Icc hM_pos.le hcont.continuousOn hmem
  have hu_pos : 0 < u := by
    refine lt_of_le_of_ne huIcc.1 ?_
    intro h0
    rw [← h0, hcdf0] at hu_eq
    linarith [hπ.1]
  refine ⟨c / u, ⟨div_pos hc hu_pos, ?_⟩, ?_⟩
  · have hcu : c / (c / u) = u := by field_simp [hc.ne', hu_pos.ne']
    rw [cdf_twoF0Measure_div_eq hα hβ (div_pos hc hu_pos) hp hq c, hcu]
    exact hu_eq
  · rintro b' ⟨hb', hcdf'⟩
    rw [cdf_twoF0Measure_div_eq hα hβ hb' hp hq c] at hcdf'
    have hcb' : c / b' ∈ Ici (0 : ℝ) := (div_pos hc hb').le
    have hu_mem : u ∈ Ici (0 : ℝ) := hu_pos.le
    have hcb_eq : c / b' = u := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hmono hcb' hu_mem hlt).ne (hcdf'.trans hu_eq.symm)
      · exact (hmono hu_mem hcb' hlt).ne (hu_eq.trans hcdf'.symm)
    field_simp [hb'.ne', hu_pos.ne'] at hcb_eq ⊢
    exact hcb_eq.symm

/-- Continuity of the `₂ℱ₀` density on `(0, ∞)`. -/
theorem continuousOn_twoF0PDFReal_Ioi {α scale p q : ℝ}
    (hα : 0 < α) (hs : 0 < scale) (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (twoF0PDFReal α scale p q) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦
      scale * (Real.Gamma (α + q) * Real.Gamma (p + q) /
        (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
        (x * scale) ^ (α - 1) *
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ) ((x * scale : ℝ) : ℂ)).re)
      (Ioi 0) := by
    intro x (hx : 0 < x)
    have hmul : ContinuousAt (fun y : ℝ ↦ y * scale) x :=
      continuousAt_id.mul continuousAt_const
    have hrpow : ContinuousAt (fun y : ℝ ↦ (y * scale) ^ (α - 1)) x :=
      hmul.rpow_const (Or.inl (mul_pos hx hs).ne')
    have hkU : ContinuousAt (fun y : ℝ ↦
        (Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ)
          ((y * scale : ℝ) : ℂ)).re) x := by
      have hd := Complex.hasDerivAt_kummerU (a := ((α + q : ℝ) : ℂ))
        (by simp [add_pos hα hq]) ((1 + α - p : ℝ) : ℂ)
        (z := ((x * scale : ℝ) : ℂ)) (by simp [mul_pos hx hs])
      have hof : ContinuousAt (fun y : ℝ ↦ ((y * scale : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp hmul
      exact Complex.continuous_re.continuousAt.comp
        (ContinuousAt.comp (g := Complex.kummerU ((α + q : ℝ) : ℂ) ((1 + α - p : ℝ) : ℂ))
          hd.continuousAt hof)
    exact ((continuousAt_const.mul hrpow).mul hkU).continuousWithinAt
  exact hcont.congr fun x hx ↦ twoF0PDFReal_of_pos hα hs hp hq hx

end Papers.arxiv_2212_09544

