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

public import Papers.arxiv_2212_09544.Defs
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Probability.Distributions.MonotonePushforward
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Beta Distribution of the Second Kind (Section 2.1)

Formalizes the B2 distribution density, normalization, zero-boundary and tail asymptotics,
induced square-root law, and Half-`t` equivalence (Section 2.1 of Gardini, Greco, and Trivisano,
`arXiv:2212.09544v1`) under standard Lean axioms.

## Main results

* `b2PDFReal_eq_paper`, `b2PDFReal_pos`, `isProbabilityMeasure_b2Measure`,
  `integral_b2PDFReal_eq_one`: normalizing constant and probability properties of `B2(b, p, q)`.
* `tendsto_rpow_mul_b2PDFReal_nhdsGT`, `tendsto_b2PDFReal_nhdsGT_atTop_of_lt_one`,
  `tendsto_b2PDFReal_nhdsGT_of_eq_one`, `tendsto_b2PDFReal_nhdsGT_zero_of_one_lt`,
  `tendsto_rpow_mul_b2PDFReal_atTop`, `b2Measure_map_sqrt`, `studentTMeasure_map_mul_sq`:
  zero-boundary and tail asymptotics, induced prior on `σ = √(σ²)`, and Half-`t` equivalence.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_09544

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### Section 2.1: Beta Distribution of the Second Kind (B2) -/

/-- Closed-form `generalizedBetaPrime` evaluation of `b2PDFReal` on `0 < s`. -/
lemma b2PDFReal_of_pos {b p q s : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    b2PDFReal b p q s =
      (1 / (b * ProbabilityTheory.beta p q)) * (s / b) ^ (p - 1) / (1 + s / b) ^ (p + q) := by
  rw [b2PDFReal_def, ProbabilityTheory.generalizedBetaPrimePDFReal_of_pos hp hq one_pos hb hs]
  simp only [mul_one, Real.rpow_one]

/-- Paper density formula (`\eqref{eq:b2}`) for `B2(b, p, q)`. -/
theorem b2PDFReal_eq_paper {b p q s : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    b2PDFReal b p q s =
      (b ^ q / ProbabilityTheory.beta p q) * s ^ (-q - 1) * (1 + b / s) ^ (-p - q) := by
  rw [b2PDFReal_of_pos hb hp hq hs]
  have hsb : 0 < s / b := div_pos hs hb
  have hbs : 0 < b / s := div_pos hb hs
  have h1sb : 0 < 1 + s / b := by linarith
  have h1bs : 0 < 1 + b / s := by linarith
  have hsum : 1 + b / s = (b / s) * (1 + s / b) := by field_simp; ring
  have hrpow : (b / s * (1 + s / b)) ^ (-p - q) =
      ((b / s) ^ (p + q))⁻¹ * ((1 + s / b) ^ (p + q))⁻¹ := by
    rw [show -p - q = -(p + q) by ring, Real.mul_rpow hbs.le h1sb.le,
      Real.rpow_neg hbs.le, Real.rpow_neg h1sb.le]
  rw [hsum, hrpow, Real.div_rpow hs.le hb.le, Real.div_rpow hb.le hs.le]
  have hp_split : s ^ (p - 1) = s ^ (p + q) * s ^ (-q - 1) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hbp_split : b ^ (p + q) = b * b ^ (p - 1) * b ^ q := by
    have hb1 : b * b ^ (p - 1) = b ^ p := by
      nth_rw 1 [← Real.rpow_one b]
      rw [← Real.rpow_add hb, show 1 + (p - 1) = p by ring]
    rw [hb1, ← Real.rpow_add hb]
  have hbeta : ProbabilityTheory.beta p q ≠ 0 := (ProbabilityTheory.beta_pos hp hq).ne'
  have hs_ne : s ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have hb_ne : b ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have hbpq_ne : b ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
  have h1sb_ne : (1 + s / b) ^ (p + q) ≠ 0 := (Real.rpow_pos_of_pos h1sb _).ne'
  rw [hp_split, hbp_split]
  field_simp

/-- Strict positivity of `b2PDFReal b p q s` on `(0, ∞)`. -/
theorem b2PDFReal_pos {b p q s : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) :
    0 < b2PDFReal b p q s := by
  rw [b2PDFReal_of_pos hb hp hq hs]
  have hbeta := ProbabilityTheory.beta_pos hp hq
  have hsb : 0 < s / b := div_pos hs hb
  have h1sb : 0 < 1 + s / b := by linarith
  positivity

/-- For positive parameters `0 < b, p, q`, `b2Measure b p q` is a probability measure. -/
theorem isProbabilityMeasure_b2Measure {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    IsProbabilityMeasure (b2Measure b p q) := by
  rw [b2Measure_def]
  exact ProbabilityTheory.isProbabilityMeasure_generalizedBetaPrimeMeasure hp hq one_pos hb

/-- A `B2(b, p, q)` random variable is almost surely strictly positive. -/
lemma ae_mem_Ioi_b2Measure (b p q : ℝ) : ∀ᵐ s ∂b2Measure b p q, s ∈ Ioi 0 := by
  rw [b2Measure_def]
  exact ProbabilityTheory.ae_mem_Ioi_generalizedBetaPrimeMeasure p q 1 b

/-- `b2PDFReal b p q` is Lebesgue integrable for positive parameters. -/
theorem integrable_b2PDFReal {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    Integrable (b2PDFReal b p q) := by
  let _ := isProbabilityMeasure_b2Measure hb hp hq
  have hlint : ∫⁻ s, ENNReal.ofReal (b2PDFReal b p q s) = 1 := by
    have h := measure_univ (μ := b2Measure b p q)
    rw [b2Measure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    simpa only [b2PDF_eq_ofReal] using h
  refine ⟨(measurable_b2PDFReal b p q).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hnorm : ∫⁻ s, ENNReal.ofReal ‖b2PDFReal b p q s‖ =
      ∫⁻ s, ENNReal.ofReal (b2PDFReal b p q s) :=
    lintegral_congr fun s ↦ by
      rw [Real.norm_of_nonneg (b2PDFReal_nonneg b p q s)]
  rw [hnorm, hlint]
  exact ENNReal.one_lt_top

/-- The B2 probability density integrates to `1` over `ℝ`. -/
theorem integral_b2PDFReal_eq_one {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    ∫ s, b2PDFReal b p q s = 1 := by
  let _ := isProbabilityMeasure_b2Measure hb hp hq
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (b2PDFReal_nonneg b p q))
    (measurable_b2PDFReal b p q).aestronglyMeasurable]
  have h := measure_univ (μ := b2Measure b p q)
  rw [b2Measure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h
  simp only [b2PDF_eq_ofReal] at h
  rw [h, ENNReal.toReal_one]

/-- Zero-boundary scaling limit: `s ^ (1 - p) * b2PDFReal b p q s → b ^ (-p) / B(p, q)` as
`s → 0⁺`. -/
theorem tendsto_rpow_mul_b2PDFReal_nhdsGT {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun s ↦ s ^ (1 - p) * b2PDFReal b p q s) (𝓝[>] 0)
      (𝓝 (b ^ (-p) / ProbabilityTheory.beta p q)) := by
  have heq : (fun s : ℝ ↦ s ^ (1 - p) * b2PDFReal b p q s) =ᶠ[𝓝[>] 0]
      fun s ↦ (b ^ (-p) / ProbabilityTheory.beta p q) * (1 + s / b) ^ (-(p + q)) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [b2PDFReal_of_pos hb hp hq hs, Real.div_rpow hs.le hb.le,
      Real.rpow_neg (by positivity : 0 ≤ 1 + s / b)]
    have hsp : s ^ (1 - p) * s ^ (p - 1) = 1 := by
      rw [← Real.rpow_add hs, show (1 - p) + (p - 1) = 0 by ring, Real.rpow_zero]
    have hbp : b⁻¹ * (b ^ (p - 1))⁻¹ = b ^ (-p) := by
      rw [← Real.rpow_neg hb.le, ← Real.rpow_neg_one, ← Real.rpow_add hb]
      congr 1; ring
    calc
      s ^ (1 - p) * ((1 / (b * ProbabilityTheory.beta p q)) *
          (s ^ (p - 1) / b ^ (p - 1)) / (1 + s / b) ^ (p + q))
        = (b⁻¹ * (b ^ (p - 1))⁻¹ / ProbabilityTheory.beta p q) *
            (s ^ (1 - p) * s ^ (p - 1)) * ((1 + s / b) ^ (p + q))⁻¹ := by ring
      _ = (b ^ (-p) / ProbabilityTheory.beta p q) * ((1 + s / b) ^ (p + q))⁻¹ := by
        rw [hbp, hsp, mul_one]
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun s : ℝ ↦ 1 + s / b) (𝓝[>] 0) (𝓝 1) := by
    have hlim : Tendsto (fun s : ℝ ↦ 1 + s / b) (𝓝 0) (𝓝 (1 + 0 / b)) :=
      (continuous_const.add (continuous_id.div_const b)).continuousAt
    simpa only [zero_div, add_zero] using hlim.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ ↦ (1 + s / b) ^ (-(p + q))) (𝓝[>] 0) (𝓝 ((1 : ℝ) ^ (-(p + q)))) :=
    h1.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  simpa only [mul_one] using h2.const_mul (b ^ (-p) / ProbabilityTheory.beta p q)

/-- For `p < 1`, the B2 density diverges to `+∞` as `s → 0⁺`. -/
theorem tendsto_b2PDFReal_nhdsGT_atTop_of_lt_one {b p q : ℝ} (hb : 0 < b) (hp0 : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) :
    Tendsto (b2PDFReal b p q) (𝓝[>] 0) atTop := by
  have heq : b2PDFReal b p q =ᶠ[𝓝[>] 0]
      fun s ↦ s ^ (p - 1) * (s ^ (1 - p) * b2PDFReal b p q s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [← mul_assoc, ← Real.rpow_add hs, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero,
      one_mul]
  refine Tendsto.congr' heq.symm ?_
  have hinv_top : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hpow : Tendsto (fun s : ℝ ↦ s ^ (p - 1)) (𝓝[>] 0) atTop := by
    have hpow_inv : Tendsto (fun s : ℝ ↦ (s⁻¹) ^ (1 - p)) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - p)).comp hinv_top
    refine Tendsto.congr' ?_ hpow_inv
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_sub]
  have hlim := tendsto_rpow_mul_b2PDFReal_nhdsGT hb hp0 hq
  have hpos : 0 < b ^ (-p) / ProbabilityTheory.beta p q :=
    div_pos (Real.rpow_pos_of_pos hb _) (ProbabilityTheory.beta_pos hp0 hq)
  exact hpow.atTop_mul_pos hpos hlim

/-- For `p = 1`, the B2 density has finite positive right limit `q / b` at `0`. -/
theorem tendsto_b2PDFReal_nhdsGT_of_eq_one {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    Tendsto (b2PDFReal b 1 q) (𝓝[>] 0) (𝓝 (q / b)) := by
  have h := tendsto_rpow_mul_b2PDFReal_nhdsGT hb zero_lt_one hq
  have heq : (fun s : ℝ ↦ s ^ (1 - (1 : ℝ)) * b2PDFReal b 1 q s) = b2PDFReal b 1 q := by
    ext s; simp only [sub_self, Real.rpow_zero, one_mul]
  rw [heq, Real.rpow_neg_one, ProbabilityTheory.beta_one_left hq] at h
  convert h using 2
  field_simp

/-- For `1 < p`, the B2 density vanishes as `s → 0⁺`. -/
theorem tendsto_b2PDFReal_nhdsGT_zero_of_one_lt {b p q : ℝ} (hb : 0 < b) (hp : 1 < p)
    (hq : 0 < q) :
    Tendsto (b2PDFReal b p q) (𝓝[>] 0) (𝓝 0) := by
  have heq : b2PDFReal b p q =ᶠ[𝓝[>] 0]
      fun s ↦ s ^ (p - 1) * (s ^ (1 - p) * b2PDFReal b p q s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [← mul_assoc, ← Real.rpow_add hs, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero,
      one_mul]
  refine Tendsto.congr' heq.symm ?_
  have hc : Continuous (fun s : ℝ ↦ s ^ (p - 1)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith : 0 ≤ p - 1))
  have hpow : Tendsto (fun s : ℝ ↦ s ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ s ^ (p - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
      (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using h0
  simpa only [zero_mul] using
    hpow.mul (tendsto_rpow_mul_b2PDFReal_nhdsGT hb (zero_lt_one.trans hp) hq)

/-- Right-tail polynomial decay: `s ^ (q + 1) * b2PDFReal b p q s → b ^ q / B(p, q)` as
`s → +∞`. -/
theorem tendsto_rpow_mul_b2PDFReal_atTop {b p q : ℝ} (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun s ↦ s ^ (q + 1) * b2PDFReal b p q s) atTop
      (𝓝 (b ^ q / ProbabilityTheory.beta p q)) := by
  have heq : (fun s : ℝ ↦ s ^ (q + 1) * b2PDFReal b p q s) =ᶠ[atTop]
      fun s ↦ (b ^ q / ProbabilityTheory.beta p q) * (1 + b / s) ^ (-p - q) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [b2PDFReal_eq_paper hb hp hq hs]
    have hsq : s ^ (q + 1) * s ^ (-q - 1) = 1 := by
      rw [← Real.rpow_add hs, show (q + 1) + (-q - 1) = 0 by ring, Real.rpow_zero]
    calc
      s ^ (q + 1) * ((b ^ q / ProbabilityTheory.beta p q) * s ^ (-q - 1) * (1 + b / s) ^ (-p - q))
        = (b ^ q / ProbabilityTheory.beta p q) * (s ^ (q + 1) * s ^ (-q - 1)) *
            (1 + b / s) ^ (-p - q) := by ring
      _ = (b ^ q / ProbabilityTheory.beta p q) * (1 + b / s) ^ (-p - q) := by rw [hsq, mul_one]
  refine Tendsto.congr' heq.symm ?_
  have h1 : Tendsto (fun s : ℝ ↦ 1 + b / s) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun s : ℝ ↦ b / s) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  have h2 : Tendsto (fun s : ℝ ↦ (1 + b / s) ^ (-p - q)) atTop (𝓝 ((1 : ℝ) ^ (-p - q))) :=
    h1.rpow_const (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h2
  simpa only [mul_one] using h2.const_mul (b ^ q / ProbabilityTheory.beta p q)

/-- Induced Lebesgue density of `σ = √(σ²)` when `σ² ~ B2(b, p, q)`. -/
theorem b2Measure_map_sqrt (b p q : ℝ) :
    (b2Measure b p q).map Real.sqrt =
      volume.withDensity
        (fun σ ↦ ENNReal.ofReal (if 0 < σ then 2 * σ * b2PDFReal b p q (σ ^ 2) else 0)) := by
  have hb2_eq : b2PDF b p q = fun s ↦ ENNReal.ofReal (b2PDFReal b p q s) :=
    funext (b2PDF_eq_ofReal b p q)
  rw [b2Measure_eq_withDensity, hb2_eq]
  have hmap := ProbabilityTheory.map_withDensity_eq_withDensity_of_hasDerivAt_nonneg_Ioi
    (f := b2PDFReal b p q) (g := Real.sqrt) (h := fun σ : ℝ ↦ σ ^ 2)
    (h' := fun σ : ℝ ↦ 2 * σ)
    (by fun_prop)
    (fun s hs ↦ ⟨Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩)
    (fun σ hσ ↦ ⟨sq_pos_of_pos hσ, Real.sqrt_sq hσ.le⟩)
    (fun σ _ ↦ (hasDerivAt_pow 2 σ).congr_deriv (by ring))
    (fun σ hσ ↦ by linarith)
    (fun s hs ↦ b2PDFReal_of_nonpos hs.le b p q)
  rw [hmap]
  congr 1
  funext σ
  by_cases hσ : 0 < σ
  · simp only [hσ, ↓reduceIte, mul_comm]
  · simp only [hσ, ↓reduceIte]

/-- For `p = 1 / 2`, the induced prior density for `σ = √(σ²)` has a finite strictly positive
right limit at `0`. -/
theorem tendsto_sqrt_density_b2_half_nhdsGT {b q : ℝ} (hb : 0 < b) (hq : 0 < q) :
    Tendsto (fun σ ↦ 2 * σ * b2PDFReal b (1 / 2) q (σ ^ 2)) (𝓝[>] 0)
      (𝓝 (2 * b ^ (-(1 / 2 : ℝ)) / ProbabilityTheory.beta (1 / 2) q)) := by
  have heq : (fun σ : ℝ ↦ 2 * σ * b2PDFReal b (1 / 2) q (σ ^ 2)) =ᶠ[𝓝[>] 0]
      fun σ ↦ 2 * ((σ ^ 2) ^ (1 - (1 / 2 : ℝ)) * b2PDFReal b (1 / 2) q (σ ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have hsqrt : (σ ^ 2) ^ (1 - (1 / 2 : ℝ)) = σ := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hσ.le]
    rw [hsqrt, mul_assoc]
  refine Tendsto.congr' heq.symm ?_
  have hsq_tend : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun σ : ℝ ↦ σ ^ 2) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
      exact sq_pos_of_pos hσ
  have hbase := tendsto_rpow_mul_b2PDFReal_nhdsGT hb (by norm_num : (0 : ℝ) < 1 / 2) hq
  have hlim := hbase.comp hsq_tend
  simpa only [Function.comp_def, mul_div_assoc'] using hlim.const_mul 2

/-- Half-`t` equivalence: if `T ~ t_d` and `c > 0`, then
`(c * T) ^ 2 ~ B2(c ^ 2 * d, 1 / 2, d / 2)`. -/
theorem studentTMeasure_map_mul_sq {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    (TauCeti.Probability.studentTMeasure d).map (fun t ↦ (c * t) ^ 2) =
      b2Measure (c ^ 2 * d) (1 / 2) (d / 2) := by
  let g : ℝ → ℝ := fun t ↦ (c * t) ^ 2
  let μpos : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity
      (fun t ↦ ENNReal.ofReal (2 * TauCeti.Probability.studentTPDFReal d t))
  have hg_meas : Measurable g := by fun_prop
  have hsymm : (TauCeti.Probability.studentTMeasure d).map g = μpos.map g := by
    ext s hs
    rw [Measure.map_apply hg_meas hs, Measure.map_apply hg_meas hs,
      TauCeti.Probability.studentTMeasure_def, withDensity_apply _ (hg_meas hs),
      withDensity_apply _ (hg_meas hs), Measure.restrict_restrict (hg_meas hs)]
    have hsplit : ∫⁻ t in g ⁻¹' s, TauCeti.Probability.studentTPDF d t =
        (∫⁻ t in (g ⁻¹' s) ∩ Ioi 0, TauCeti.Probability.studentTPDF d t) +
          ∫⁻ t in (g ⁻¹' s) ∩ Iic 0, TauCeti.Probability.studentTPDF d t := by
      have hunion : g ⁻¹' s = ((g ⁻¹' s) ∩ Ioi 0) ∪ ((g ⁻¹' s) ∩ Iic 0) := by
        ext t; constructor
        · intro ht; by_cases h0 : 0 < t
          · exact Or.inl ⟨ht, h0⟩
          · exact Or.inr ⟨ht, not_lt.mp h0⟩
        · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      nth_rw 1 [hunion]
      exact lintegral_union ((hg_meas hs).inter measurableSet_Iic)
        (disjoint_left.mpr fun t ht1 ht2 ↦ not_le_of_gt ht1.2 ht2.2)
    have hneg_part : ∫⁻ t in (g ⁻¹' s) ∩ Iic 0, TauCeti.Probability.studentTPDF d t =
        ∫⁻ t in (g ⁻¹' s) ∩ Ioi 0, TauCeti.Probability.studentTPDF d t := by
      have hIio : (g ⁻¹' s) ∩ Iic 0 =ᵐ[volume] (g ⁻¹' s) ∩ Iio 0 := by
        have hdiff : ((g ⁻¹' s) ∩ Iic 0) \ ((g ⁻¹' s) ∩ Iio 0) ⊆ {0} := by
          rintro t ⟨⟨_, ht1⟩, ht2⟩
          simp only [mem_inter_iff, mem_Iio, not_and, not_lt] at ht2
          exact mem_singleton_iff.mpr (le_antisymm ht1 (ht2 ‹_›))
        have hsub : ((g ⁻¹' s) ∩ Iio 0) \ ((g ⁻¹' s) ∩ Iic 0) = ∅ :=
          sdiff_eq_empty.mpr (inter_subset_inter_right _ Iio_subset_Iic_self)
        exact MeasureTheory.ae_eq_set.mpr
          ⟨measure_mono_null hdiff Real.volume_singleton, by rw [hsub]; simp⟩
      rw [setLIntegral_congr hIio]
      have hmap_neg : (volume : Measure ℝ).map Neg.neg = volume :=
        Measure.map_neg_eq_self volume
      have hpre : Neg.neg ⁻¹' ((g ⁻¹' s) ∩ Iio 0) = (g ⁻¹' s) ∩ Ioi 0 := by
        ext t; simp [g, mul_neg]
      calc
        ∫⁻ t in (g ⁻¹' s) ∩ Iio 0, TauCeti.Probability.studentTPDF d t
          = ∫⁻ t in (g ⁻¹' s) ∩ Iio 0,
              TauCeti.Probability.studentTPDF d t ∂(volume.map Neg.neg) := by
            rw [hmap_neg]
        _ = ∫⁻ t in Neg.neg ⁻¹' ((g ⁻¹' s) ∩ Iio 0), TauCeti.Probability.studentTPDF d (-t) := by
            rw [Measure.restrict_map measurable_neg ((hg_meas hs).inter measurableSet_Iio),
              lintegral_map (TauCeti.Probability.measurable_studentTPDF d) measurable_neg]
        _ = ∫⁻ t in (g ⁻¹' s) ∩ Ioi 0, TauCeti.Probability.studentTPDF d t := by
            rw [hpre]
            exact setLIntegral_congr_fun ((hg_meas hs).inter measurableSet_Ioi)
              fun t _ ↦ TauCeti.Probability.studentTPDF_neg d t
    rw [hsplit, hneg_part, ← two_mul]
    rw [← lintegral_const_mul _ (TauCeti.Probability.measurable_studentTPDF d)]
    exact setLIntegral_congr_fun ((hg_meas hs).inter measurableSet_Ioi) fun t _ ↦ by
      rw [TauCeti.Probability.studentTPDF_eq_ofReal, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
  rw [hsymm]
  have hjac :=
    ProbabilityTheory.map_withDensity_restrict_Ioi_eq_withDensity_of_hasDerivAt_nonneg_Ioi
      (f := fun t ↦ 2 * TauCeti.Probability.studentTPDFReal d t)
      (g := g) (h := fun y ↦ √y / c) (h' := fun y ↦ (2 * c * √y)⁻¹)
    hg_meas
    (fun t ht ↦ ⟨sq_pos_of_pos (mul_pos hc ht), by
      dsimp only [g]; rw [Real.sqrt_sq (mul_pos hc ht).le, mul_div_cancel_left₀ _ hc.ne']⟩)
    (fun y hy ↦ ⟨div_pos (Real.sqrt_pos.mpr hy) hc, by
      dsimp only [g]; rw [mul_div_cancel₀ _ hc.ne', Real.sq_sqrt hy.le]⟩)
    (fun y hy ↦ ((Real.hasDerivAt_sqrt hy.ne').div_const c).congr_deriv (by ring))
    (fun y hy ↦ by positivity)
  rw [hjac, b2Measure_eq_withDensity]
  congr 1
  funext y
  rw [b2PDF_eq_ofReal]
  by_cases hy : 0 < y
  · rw [ite_eq_left hy, b2PDFReal_of_pos (mul_pos (sq_pos_of_pos hc) hd) (by norm_num)
      (half_pos hd) hy]
    rw [TauCeti.Probability.studentTPDFReal_of_pos hd (√y / c)]
    have hsq : (√y / c) ^ 2 / d = y / (c ^ 2 * d) := by
      rw [div_pow, Real.sq_sqrt hy.le]; ring
    have hbeta : ProbabilityTheory.beta (1 / 2) (d / 2) =
        √π * Real.Gamma (d / 2) / Real.Gamma ((d + 1) / 2) := by
      rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
        show (1 / 2 : ℝ) + d / 2 = (d + 1) / 2 by ring]
    have hpow : (y / (c ^ 2 * d)) ^ ((1 / 2 : ℝ) - 1) = c * √d / √y := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity : 0 ≤ y / (c ^ 2 * d)),
        ← Real.sqrt_eq_rpow, Real.sqrt_div hy.le, Real.sqrt_mul (sq_nonneg c),
        Real.sqrt_sq hc.le]
      field_simp
    have hG1 : Real.Gamma ((d + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hd)).ne'
    have hsqrt_pi : √(d * π) = √d * √π := Real.sqrt_mul hd.le π
    have hcd : c ^ 2 * d = (c * √d) ^ 2 := by rw [mul_pow, Real.sq_sqrt hd.le]
    have hysqrt : √y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hdsqrt : √d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
    have hpisqrt : √π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [hsq, hbeta, hpow, hsqrt_pi]
    congr 1
    calc
      2 * (Real.Gamma ((d + 1) / 2) / (√d * √π * Real.Gamma (d / 2)) *
          (1 + y / (c ^ 2 * d)) ^ (-((d + 1) / 2))) * (2 * c * √y)⁻¹
        = (1 / ((c * √d) ^ 2 * (√π * Real.Gamma (d / 2) / Real.Gamma ((d + 1) / 2)))) *
            (c * √d / √y) * (1 + y / (c ^ 2 * d)) ^ (-((d + 1) / 2)) := by
          field_simp
      _ = (1 / (c ^ 2 * d * (√π * Real.Gamma (d / 2) / Real.Gamma ((d + 1) / 2)))) *
            (c * √d / √y) / (1 + y / (c ^ 2 * d)) ^ (1 / 2 + d / 2) := by
          rw [← hcd, show -((d + 1) / 2) = -(1 / 2 + d / 2) by ring,
            Real.rpow_neg (by positivity : 0 ≤ 1 + y / (c ^ 2 * d))]
          ring
  · rw [ite_eq_right hy, b2PDFReal_of_nonpos (not_lt.mp hy)]

end Papers.arxiv_2212_09544
