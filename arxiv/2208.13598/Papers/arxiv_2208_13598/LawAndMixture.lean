module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Onorati, Brunero Liseo, "A Random
   Number Generator for the Kolmogorov Distribution", arXiv:2208.13598 (v1),
   https://arxiv.org/abs/2208.13598. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2208_13598.Density
public import TauCeti.Probability.Distributions.Logistic.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Logistic.Transforms

/-!
# The Kolmogorov Law, Brownian Bridge Density, and Normal Scale Mixture of the Logistic Law

This file completes the probabilistic characterization of the Kolmogorov distribution in Sections 1
and 2 of Onorati & Liseo (`arXiv:2208.13598v1`):

1. **Global regularity and integrability of `kolmogorovPDF`**:
   right-hand limit `kolmogorovPDF x → 0` as `x → 0⁺`, global continuity on `ℝ`, integrability,
   unit total mass `∫ x, kolmogorovPDF x = 1`, and CDF recovery `∫ t in Iic x, kolmogorovPDF t`.
2. **Canonical `kolmogorovMeasure` and Brownian bridge law (`\label{subsec1.1}`, Perman & Wellner
   2014)**: identification `kolmogorovMeasure = stdBrownianBridgeMeasure.map norm`, `HasPDF` and
   Lebesgue density of `‖B‖_∞` and of `sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` for any
   `IsBrownianReal W P`.
3. **Andrews–Mallows (1974) / Stefanski (1991) scale-mixture theorem (`\label{sec1}`)**:
   if `W ~ Λ` and `Y | W ~ N(0, 4 W²)`, then `Y ~ Logis(0, 1)`, proved via integration by parts,
   Fubini termwise integration, Mittag-Leffler cotangent/cosecant series, and characteristic
   functions.

## Main declarations

* `tendsto_kolmogorovPDF_nhdsGT_zero`, `continuous_kolmogorovPDF`, `measurable_kolmogorovPDF`,
  `integrableOn_Ioi_kolmogorovPDF`, `integral_Ioi_kolmogorovPDF`, `integrable_kolmogorovPDF`,
  `integral_kolmogorovPDF_eq_one`, `integral_Iic_kolmogorovPDF`.
* `kolmogorovMeasure`, `kolmogorovMeasure_def`, `isProbabilityMeasure_kolmogorovMeasure`,
  `kolmogorovMeasure_Iic_zero`, `ae_pos_kolmogorovMeasure`, `kolmogorovMeasure_real_Iic`,
  `kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure`, `hasPDF_norm_stdBrownianBridgeMeasure`,
  `pdf_norm_stdBrownianBridgeMeasure`, `hasLaw_sSup_abs_brownianBridge_kolmogorovMeasure`,
  `hasPDF_sSup_abs_brownianBridge`, `pdf_sSup_abs_brownianBridge`.
* `integral_exp_neg_mul_sq_kolmogorovMeasure`, `pi_mul_div_sinh_eq_one_sub_two_tsum`,
  `kolmogorovMeasure_bind_gaussianReal_eq_logisticMeasure`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{sec1}`, lines 114–132): Andrews–Mallows / Stefanski scale mixture
    `Y | W ~ N(0, 4 W²)`, `W ~ Λ`, `Y ~ Logis(0, 1)`.
  * Subsection 1.1 (`\label{subsec1.1}`, line 136): Brownian bridge supremum representation
    `X = sup |B(t)| ~ Λ`.
  * Section 2 (`\label{sec2}`, lines 287–291): density `λ` of `Λ`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_13598

/-! ### 1. Right-Limit at Zero, Global Continuity, and Integrability of `kolmogorovPDF` -/

private lemma summable_kolmogorovPDF₂_terms {x : ℝ} (hx : 0 < x) :
    Summable fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
  have h1 : Summable fun k : ℕ ↦
      ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2)) *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine ((summable_odd_pow_mul_exp_neg_sq 2 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).mul_left (Real.pi ^ 2 / (4 * x ^ 2))).congr fun k ↦ ?_
    ring_nf
  have h2 : Summable fun k : ℕ ↦
      Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) := by
    refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / (8 * x ^ 2))
      (by positivity)).congr fun k ↦ ?_
    simp only [pow_zero, one_mul]
    congr 1
    ring
  exact (h1.sub h2).congr fun k ↦ by ring

private lemma cube_mul_exp_neg_le_six {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-u) ≤ 6 := by
  have hsum := Real.sum_le_exp_of_nonneg hu 4
  have hterm :
      u ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, u ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num : 3 < 4))
  have hle : u ^ 3 / 6 ≤ Real.exp u := by
    simpa [show (Nat.factorial 3 : ℝ) = 6 by norm_num] using hterm.trans hsum
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-u)).le
  rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos u).ne', ← Real.exp_neg] at hmul
  linarith

/-- Right-hand limit at zero: `kolmogorovPDF x → 0` as `x → 0⁺`. -/
theorem tendsto_kolmogorovPDF_nhdsGT_zero :
    Tendsto kolmogorovPDF (𝓝[>] 0) (𝓝 0) := by
  let S : ℝ := ∑' k : ℕ, Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16))
  let C : ℝ := √(2 * Real.pi) * (6 * (16 / (Real.pi ^ 2 / 8) ^ 2)) * S
  have hS_sum : Summable fun k : ℕ ↦ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16)) := by
    refine (summable_odd_pow_mul_exp_neg_sq 0 (c := Real.pi ^ 2 / 16) (by positivity)).congr
      fun k ↦ ?_
    simp only [pow_zero, one_mul]
    congr 1
    ring
  have hbd : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ kolmogorovPDF x ∧ kolmogorovPDF x ≤ C * x ^ 2 := by
    intro x hx
    refine ⟨kolmogorovPDF_nonneg x, ?_⟩
    rw [kolmogorovPDF_eq_kolmogorovPDF₂, kolmogorovPDF₂_of_pos hx.1]
    have hx_pos : 0 < x := hx.1
    have hx_le : x ≤ 1 := hx.2
    have hx_sq_le : x ^ 2 ≤ 1 := by nlinarith
    let rhs : ℕ → ℝ := fun k ↦
      (6 * (16 / (Real.pi ^ 2 / 8) ^ 2)) * x ^ 4 *
        Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16))
    have hrhs_sum : Summable rhs := hS_sum.mul_left _
    have hterm_le : ∀ k : ℕ,
        ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
          Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) ≤ rhs k := by
      intro k
      let c : ℝ := (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8
      let u : ℝ := c / (2 * x ^ 2)
      have hc_ge : Real.pi ^ 2 / 8 ≤ c := by
        have hk1 : (1 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
          have : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
          nlinarith
        dsimp only [c]
        nlinarith [sq_pos_of_pos Real.pi_pos]
      have hc_pos : 0 < c := lt_of_lt_of_le (by positivity) hc_ge
      have hu_pos : 0 < u := by positivity
      have h1 :
          ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) ≤
          (2 * c / x ^ 2) * (Real.exp (-u) * Real.exp (-u)) := by
        have hfac : (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1 ≤ 2 * c / x ^ 2 := by
          dsimp only [c]
          have : (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) =
              2 * ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) / x ^ 2 := by ring
          linarith
        have hexp :
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2)) =
              Real.exp (-u) * Real.exp (-u) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [u, c]
          ring
        rw [hexp]
        exact mul_le_mul_of_nonneg_right hfac (by positivity)
      have h2 : 2 * c / x ^ 2 * Real.exp (-u) =
          (u ^ 3 * Real.exp (-u)) * (16 / c ^ 2) * x ^ 4 := by
        dsimp only [u]
        field_simp [hc_pos.ne', hx_pos.ne']
        ring
      have hc_inv : 16 / c ^ 2 ≤ 16 / (Real.pi ^ 2 / 8) ^ 2 := by gcongr
      have hexp2 : Real.exp (-u) ≤ Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16)) := by
        refine Real.exp_le_exp.mpr ?_
        have hle_u : (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 ≤ u := by
          dsimp only [u, c]
          rw [show (2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 16 =
              ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / 8) / (2 * 1) by ring]
          exact div_le_div_of_nonneg_left hc_pos.le (by positivity) (by linarith)
        linarith
      have h3 : (u ^ 3 * Real.exp (-u)) * (16 / c ^ 2) * x ^ 4 ≤
          6 * (16 / (Real.pi ^ 2 / 8) ^ 2) * x ^ 4 := by
        have hcu := cube_mul_exp_neg_le_six hu_pos.le
        have hm := mul_le_mul hcu hc_inv (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      calc ((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2 / (4 * x ^ 2) - 1) *
            Real.exp (-((2 * (k : ℝ) + 1) ^ 2 * Real.pi ^ 2) / (8 * x ^ 2))
          ≤ (2 * c / x ^ 2 * Real.exp (-u)) * Real.exp (-u) := by
            rw [mul_assoc]; exact h1
        _ = ((u ^ 3 * Real.exp (-u)) * (16 / c ^ 2) * x ^ 4) * Real.exp (-u) := by rw [h2]
        _ ≤ rhs k := by
            dsimp only [rhs]
            exact mul_le_mul h3 hexp2 (Real.exp_pos _).le (by positivity)
    have htsum := (summable_kolmogorovPDF₂_terms hx_pos).tsum_le_tsum hterm_le hrhs_sum
    have htsum_rhs : (∑' k : ℕ, rhs k) = (6 * (16 / (Real.pi ^ 2 / 8) ^ 2)) * x ^ 4 * S := by
      dsimp only [rhs, S]
      rw [tsum_mul_left]
    rw [htsum_rhs] at htsum
    have hmul := mul_le_mul_of_nonneg_left htsum (by positivity : 0 ≤ √(2 * Real.pi) / x ^ 2)
    refine hmul.trans_eq ?_
    dsimp only [C]
    field_simp [hx_pos.ne']
  have hlim : Tendsto (fun x : ℝ ↦ C * x ^ 2) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_const (y := C)).mul (continuous_pow 2)).tendsto' 0 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds
  exact squeeze_zero'
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun x hx ↦ (hbd x hx).1)
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) fun x hx ↦ (hbd x hx).2)
    hlim

/-- Global continuity of `kolmogorovPDF` on all of `ℝ`. -/
theorem continuous_kolmogorovPDF : Continuous kolmogorovPDF := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦ (kolmogorovPDF_of_nonpos hy.le).symm)
  · rw [continuousAt_iff_continuous_left'_right']
    refine ⟨?_, ?_⟩
    · rw [ContinuousWithinAt, kolmogorovPDF_of_nonpos le_rfl]
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦
        (kolmogorovPDF_of_nonpos hy.le).symm)
    · rw [ContinuousWithinAt, kolmogorovPDF_of_nonpos le_rfl]
      exact tendsto_kolmogorovPDF_nhdsGT_zero
  · exact continuousOn_kolmogorovPDF_Ioi.continuousAt (Ioi_mem_nhds hx)

/-- Measurability of `kolmogorovPDF`. -/
@[fun_prop]
theorem measurable_kolmogorovPDF : Measurable kolmogorovPDF :=
  continuous_kolmogorovPDF.measurable

/-- `kolmogorovPDF` is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_kolmogorovPDF : IntegrableOn kolmogorovPDF (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg continuous_kolmogorovSmirnovCdf.continuousWithinAt
    (fun _ hx ↦ hasDerivAt_kolmogorovSmirnovCdf hx) (fun x _ ↦ kolmogorovPDF_nonneg x)
    tendsto_kolmogorovSmirnovCdf_atTop

/-- `∫ x in Ioi 0, kolmogorovPDF x = 1`. -/
theorem integral_Ioi_kolmogorovPDF : ∫ x in Ioi (0 : ℝ), kolmogorovPDF x = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg continuous_kolmogorovSmirnovCdf.continuousWithinAt
    (fun _ hx ↦ hasDerivAt_kolmogorovSmirnovCdf hx) (fun x _ ↦ kolmogorovPDF_nonneg x)
    tendsto_kolmogorovSmirnovCdf_atTop
  simpa [kolmogorovSmirnovCdf_zero] using h

/-- Global Lebesgue integrability of `kolmogorovPDF` on `ℝ`. -/
theorem integrable_kolmogorovPDF : Integrable kolmogorovPDF := by
  have hnonpos : IntegrableOn kolmogorovPDF (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun x hx ↦ (kolmogorovPDF_of_nonpos hx).symm) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hnonpos.union integrableOn_Ioi_kolmogorovPDF

/-- Total mass one: `∫ x, kolmogorovPDF x = 1`. -/
theorem integral_kolmogorovPDF_eq_one : ∫ x : ℝ, kolmogorovPDF x = 1 := by
  have hnonpos : ∫ x in Iic (0 : ℝ), kolmogorovPDF x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ kolmogorovPDF_of_nonpos hx
  have hnonpos_int : IntegrableOn kolmogorovPDF (Iic 0) :=
    (integrableOn_zero (μ := volume) (s := Iic 0)).congr_fun
      (fun x hx ↦ (kolmogorovPDF_of_nonpos hx).symm) measurableSet_Iic
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hnonpos_int
      integrableOn_Ioi_kolmogorovPDF, hnonpos, zero_add, integral_Ioi_kolmogorovPDF]

/-- Integrating `kolmogorovPDF` over `(-∞, x]` recovers `kolmogorovSmirnovCdf x`. -/
theorem integral_Iic_kolmogorovPDF (x : ℝ) :
    ∫ t in Iic x, kolmogorovPDF t = kolmogorovSmirnovCdf x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [kolmogorovSmirnovCdf_of_nonpos hx]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ kolmogorovPDF_of_nonpos (ht.trans hx)
  · have hsplit : Set.Iic x = Set.Iic 0 ∪ Set.Ioc 0 x := by
      ext t
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht
        rcases le_or_gt t 0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨h0, ht⟩
      · rintro (h0 | ⟨_, ht⟩)
        · exact h0.trans hx.le
        · exact ht
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 x) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1 ht2.1
    have hnonpos_int : IntegrableOn kolmogorovPDF (Iic 0) :=
      integrable_kolmogorovPDF.integrableOn
    have hIoc_int : IntegrableOn kolmogorovPDF (Ioc 0 x) :=
      integrable_kolmogorovPDF.integrableOn
    have hnonpos : ∫ t in Iic (0 : ℝ), kolmogorovPDF t = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ kolmogorovPDF_of_nonpos ht
    have hIoc : ∫ t in Ioc 0 x, kolmogorovPDF t = kolmogorovSmirnovCdf x := by
      rw [← intervalIntegral.integral_of_le hx.le]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
        continuous_kolmogorovSmirnovCdf.continuousOn
        (fun y hy ↦ hasDerivAt_kolmogorovSmirnovCdf hy.1)
        (continuous_kolmogorovPDF.intervalIntegrable 0 x)
      simpa [kolmogorovSmirnovCdf_zero] using hftc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hnonpos_int hIoc_int, hnonpos, zero_add,
      hIoc]

/-! ### 2. Canonical `kolmogorovMeasure` and Brownian Bridge Density -/

/-- The canonical Kolmogorov probability measure on `ℝ`, presented by `kolmogorovPDF` against
Lebesgue measure. -/
noncomputable def kolmogorovMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (kolmogorovPDF x)

/-- Definitional unfolding of `kolmogorovMeasure`. -/
theorem kolmogorovMeasure_def :
    kolmogorovMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (kolmogorovPDF x) := by
  rw [kolmogorovMeasure]

/-- `kolmogorovMeasure` is a probability measure. -/
instance isProbabilityMeasure_kolmogorovMeasure : IsProbabilityMeasure kolmogorovMeasure := by
  refine ⟨?_⟩
  rw [kolmogorovMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_kolmogorovPDF
      (ae_of_all _ kolmogorovPDF_nonneg),
    integral_kolmogorovPDF_eq_one, ENNReal.ofReal_one]

/-- `kolmogorovMeasure` assigns measure zero to `(-∞, 0]`. -/
@[simp]
theorem kolmogorovMeasure_Iic_zero : kolmogorovMeasure (Iic 0) = 0 := by
  rw [kolmogorovMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hae :
      (fun x ↦ ENNReal.ofReal (kolmogorovPDF x)) =ᵐ[volume.restrict (Iic 0)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp [kolmogorovPDF_of_nonpos hx]
  rw [lintegral_congr_ae hae, lintegral_zero]

/-- `kolmogorovMeasure` is almost everywhere strictly positive. -/
theorem ae_pos_kolmogorovMeasure : ∀ᵐ x ∂kolmogorovMeasure, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using kolmogorovMeasure_Iic_zero

/-- The real CDF of `kolmogorovMeasure` equals `ProbabilityTheory.kolmogorovSmirnovCdf`. -/
theorem kolmogorovMeasure_real_Iic (x : ℝ) :
    kolmogorovMeasure.real (Iic x) = kolmogorovSmirnovCdf x := by
  rw [measureReal_def, kolmogorovMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal integrable_kolmogorovPDF.integrableOn
      (ae_of_all _ fun _ ↦ kolmogorovPDF_nonneg _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun _ _ ↦ kolmogorovPDF_nonneg _),
    integral_Iic_kolmogorovPDF]

/-- **Brownian bridge supremum density (`\label{subsec1.1}`, Perman & Wellner 2014)**:
`kolmogorovMeasure` equals the pushforward of `stdBrownianBridgeMeasure` by the supremum norm
`‖·‖`. -/
theorem kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure :
    kolmogorovMeasure = (stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm := by
  have hprob_map : IsProbabilityMeasure
      ((stdBrownianBridgeMeasure : Measure C(unitInterval, ℝ)).map norm) :=
    (Measure.isProbabilityMeasure_map_iff continuous_norm.aemeasurable).mpr inferInstance
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top kolmogorovMeasure (Iic x)), ← measureReal_def,
    kolmogorovMeasure_real_Iic x,
    ← ENNReal.ofReal_toReal (measure_ne_top _ (Iic x)), ← measureReal_def,
    measureReal_def, Measure.map_apply continuous_norm.measurable measurableSet_Iic,
    ← measureReal_def, show norm ⁻¹' Iic x = {γ : C(unitInterval, ℝ) | ‖γ‖ ≤ x} from rfl,
    stdBrownianBridgeMeasure_norm_le_eq_kolmogorovSmirnovCdf]

/-- `‖·‖` under `stdBrownianBridgeMeasure` has a Lebesgue density (`HasPDF`). -/
theorem hasPDF_norm_stdBrownianBridgeMeasure :
    HasPDF (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖) stdBrownianBridgeMeasure volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    measurable_kolmogorovPDF.ennreal_ofReal.aemeasurable
    ⟨continuous_norm.aemeasurable, kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure.symm⟩

/-- The Lebesgue density of `‖·‖` under `stdBrownianBridgeMeasure` is
`ENNReal.ofReal ∘ kolmogorovPDF`. -/
theorem pdf_norm_stdBrownianBridgeMeasure :
    pdf (fun γ : C(unitInterval, ℝ) ↦ ‖γ‖) stdBrownianBridgeMeasure volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (kolmogorovPDF x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    measurable_kolmogorovPDF.ennreal_ofReal.aemeasurable
    ⟨continuous_norm.aemeasurable, kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure.symm⟩

/-- For any continuous real Brownian motion `IsBrownianReal W P`,
`sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` has law `kolmogorovMeasure`. -/
theorem hasLaw_sSup_abs_brownianBridge_kolmogorovMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    HasLaw
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|) '' Set.univ))
      kolmogorovMeasure P :=
  kolmogorovMeasure_eq_map_norm_stdBrownianBridgeMeasure ▸ hW.hasLaw_sSup_abs_brownianBridge

/-- For any continuous real Brownian motion `IsBrownianReal W P`,
`sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` has a Lebesgue density (`HasPDF`). -/
theorem hasPDF_sSup_abs_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    HasPDF
      (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|) '' Set.univ))
      P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    measurable_kolmogorovPDF.ennreal_ofReal.aemeasurable
    (hasLaw_sSup_abs_brownianBridge_kolmogorovMeasure hW)

/-- The Lebesgue density of `sup_{t ∈ [0, 1]} |brownianBridge 1 W t|` is
`ENNReal.ofReal ∘ kolmogorovPDF`. -/
theorem pdf_sSup_abs_brownianBridge
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    pdf (fun ω ↦ sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦
        |brownianBridge 1 W ⟨t.1, t.2.1⟩ ω|) '' Set.univ)) P volume =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (kolmogorovPDF x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    measurable_kolmogorovPDF.ennreal_ofReal.aemeasurable
    (hasLaw_sSup_abs_brownianBridge_kolmogorovMeasure hW)

/-! ### 3. Andrews–Mallows (1974) / Stefanski (1991) Normal Scale Mixture of `Logis(0, 1)` -/

private lemma summable_one_div_succ_sq :
    Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
  have h := (Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective
  refine h.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  push_cast
  rfl

private lemma sinh_ne_zero_of_ne_zero {y : ℝ} (hy : y ≠ 0) : Real.sinh y ≠ 0 := by
  intro h
  rw [Real.sinh_eq, div_eq_zero_iff, sub_eq_zero] at h
  rcases h with hexp | h2
  · have h_eq := Real.exp_injective hexp
    exact hy (by linarith)
  · norm_num at h2

private lemma hasDerivAt_neg_exp_neg_mul_sq (a w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -Real.exp (-a * y ^ 2)) (2 * a * w * Real.exp (-a * w ^ 2)) w := by
  have harg : HasDerivAt (fun y : ℝ ↦ -a * y ^ 2) (-2 * a * w) w := by
    convert (hasDerivAt_pow 2 w).const_mul (-a) using 1
    ring
  convert harg.exp.neg using 1
  ring

private lemma tendsto_neg_exp_neg_mul_sq_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun y : ℝ ↦ -Real.exp (-a * y ^ 2)) atTop (𝓝 0) := by
  have hp : Tendsto (fun y : ℝ ↦ a * y ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ha
  have hneg : Tendsto (fun y : ℝ ↦ -a * y ^ 2) atTop atBot := by
    simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hp
  simpa using (Real.tendsto_exp_atBot.comp hneg).neg

private lemma integrableOn_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun w : ℝ ↦ 2 * a * w * Real.exp (-a * w ^ 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (by fun_prop) (fun w _ ↦ hasDerivAt_neg_exp_neg_mul_sq a w)
    (fun w (hw : 0 < w) ↦ by positivity) (tendsto_neg_exp_neg_mul_sq_atTop ha)

private lemma integral_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    ∫ w in Ioi (0 : ℝ), 2 * a * w * Real.exp (-a * w ^ 2) = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop)
    (fun w _ ↦ hasDerivAt_neg_exp_neg_mul_sq a w) (fun w (hw : 0 < w) ↦ by positivity)
    (tendsto_neg_exp_neg_mul_sq_atTop ha)
  simpa using h

private lemma integral_exp_neg_mul_sq_kolmogorovMeasure_ibp {t : ℝ} (ht : t ≠ 0) :
    ∫ w : ℝ, Real.exp (-2 * w ^ 2 * t ^ 2) ∂kolmogorovMeasure =
      ∫ w in Ioi (0 : ℝ),
        (4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)) * kolmogorovSmirnovCdf w := by
  have ht2_pos : 0 < 2 * t ^ 2 := by positivity
  rw [kolmogorovMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal measurable_kolmogorovPDF.aemeasurable
      (ae_of_all _ kolmogorovPDF_nonneg)]
  have hcompl : ∀ w ∉ Ioi (0 : ℝ), kolmogorovPDF w • Real.exp (-2 * w ^ 2 * t ^ 2) = 0 := by
    intro w hw
    have hw_le : w ≤ 0 := by simpa [Set.mem_Ioi, not_lt] using hw
    rw [smul_eq_mul, kolmogorovPDF_of_nonpos hw_le, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
  have hcomm : (∫ w in Ioi (0 : ℝ), kolmogorovPDF w • Real.exp (-2 * w ^ 2 * t ^ 2)) =
      ∫ w in Ioi (0 : ℝ), Real.exp (-2 * t ^ 2 * w ^ 2) * kolmogorovPDF w := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    ring_nf
  rw [hcomm]
  let u : ℝ → ℝ := fun w ↦ Real.exp (-2 * t ^ 2 * w ^ 2)
  let u' : ℝ → ℝ := fun w ↦ -4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)
  have hu : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt u (u' w) w := fun w _ ↦ by
    have harg : HasDerivAt (fun y : ℝ ↦ -2 * t ^ 2 * y ^ 2) (-4 * t ^ 2 * w) w := by
      convert (hasDerivAt_pow 2 w).const_mul (-2 * t ^ 2) using 1
      ring
    convert harg.exp using 1
    dsimp only [u']
    ring
  have hv : ∀ w ∈ Ioi (0 : ℝ), HasDerivAt kolmogorovSmirnovCdf (kolmogorovPDF w) w :=
    fun _ hw ↦ hasDerivAt_kolmogorovSmirnovCdf hw
  have huv' : IntegrableOn (u * kolmogorovPDF) (Ioi 0) := by
    refine integrableOn_Ioi_kolmogorovPDF.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
    dsimp only [Pi.mul_apply, u]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (kolmogorovPDF_nonneg w)]
    have hexp : Real.exp (-2 * t ^ 2 * w ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t, sq_nonneg w])
    exact mul_le_of_le_one_left (kolmogorovPDF_nonneg w) hexp
  have hu'v : IntegrableOn (u' * kolmogorovSmirnovCdf) (Ioi 0) := by
    have hdom : IntegrableOn (fun w : ℝ ↦ 2 * (2 * t ^ 2) * w * Real.exp (-(2 * t ^ 2) * w ^ 2))
        (Ioi 0) := integrableOn_mul_exp_neg_sq ht2_pos
    have hu'_cont : Continuous u' := by fun_prop
    refine hdom.mono' (hu'_cont.mul continuous_kolmogorovSmirnovCdf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    dsimp only [Pi.mul_apply, u']
    have hnonpos : -4 * t ^ 2 * w ≤ 0 := by nlinarith [sq_nonneg t]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonpos hnonpos,
      abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg (kolmogorovSmirnovCdf_nonneg w)]
    calc -(-4 * t ^ 2 * w) * Real.exp (-2 * t ^ 2 * w ^ 2) * kolmogorovSmirnovCdf w
        ≤ (4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)) * 1 := by
          have h1 : 0 ≤ 4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2) := by positivity
          nlinarith [kolmogorovSmirnovCdf_le_one w]
      _ = 2 * (2 * t ^ 2) * w * Real.exp (-(2 * t ^ 2) * w ^ 2) := by ring_nf
  have hzero : Tendsto (fun w ↦ u w * kolmogorovSmirnovCdf w) (𝓝[>] 0) (𝓝 0) := by
    have hu0 : Tendsto u (𝓝[>] 0) (𝓝 1) := by
      have h : ContinuousWithinAt u (Ioi 0) 0 := by fun_prop
      simpa [u] using h.tendsto
    simpa using hu0.mul tendsto_kolmogorovSmirnovCdf_nhdsGT_zero
  have htop : Tendsto (fun w ↦ u w * kolmogorovSmirnovCdf w) atTop (𝓝 0) := by
    have hutop : Tendsto u atTop (𝓝 0) := by
      have hp : Tendsto (fun w : ℝ ↦ 2 * t ^ 2 * w ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop ht2_pos
      have hneg : Tendsto (fun w : ℝ ↦ -2 * t ^ 2 * w ^ 2) atTop atBot := by
        simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp hp
      exact Real.tendsto_exp_atBot.comp hneg
    simpa using hutop.mul tendsto_kolmogorovSmirnovCdf_atTop
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero htop
  rw [hibp, sub_zero, zero_sub, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
  dsimp only [u']
  ring

/-- Closed series formula for the Gaussian-scale Laplace transform `E[exp(-2 t² W²)]` under
`W ~ kolmogorovMeasure` for `t ≠ 0`. -/
theorem integral_exp_neg_mul_sq_kolmogorovMeasure {t : ℝ} (ht : t ≠ 0) :
    ∫ w : ℝ, Real.exp (-2 * w ^ 2 * t ^ 2) ∂kolmogorovMeasure =
      1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
  have ht2_pos : 0 < 2 * t ^ 2 := by positivity
  rw [integral_exp_neg_mul_sq_kolmogorovMeasure_ibp ht]
  let g : ℝ → ℝ := fun w ↦ 4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)
  let F : ℕ → ℝ → ℝ := fun k w ↦
    (-1 : ℝ) ^ k * (4 * t ^ 2 * w * Real.exp (-2 * (((k : ℝ) + 1) ^ 2 + t ^ 2) * w ^ 2))
  have hg_int : IntegrableOn g (Ioi 0) := by
    refine (integrableOn_mul_exp_neg_sq ht2_pos).congr_fun (fun w _ ↦ ?_) measurableSet_Ioi
    dsimp only [g]
    ring_nf
  have hg_eq : ∫ w in Ioi (0 : ℝ), g w = 1 := by
    have h1 := integral_mul_exp_neg_sq ht2_pos
    refine (setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_).trans h1
    dsimp only [g]
    ring_nf
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Ioi 0)) := fun k ↦ by
    have ha : 0 < 2 * (((k : ℝ) + 1) ^ 2 + t ^ 2) := by positivity
    have hden : ((k : ℝ) + 1) ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hbase : Integrable (fun w : ℝ ↦
        ((-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2))) *
          (2 * (2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w *
            Real.exp (-(2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w ^ 2)))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_mul_exp_neg_sq ha).const_mul _
    refine hbase.congr (ae_of_all _ fun w ↦ ?_)
    dsimp only [F]
    field_simp [hden]
    ring
  have hF_val : ∀ k : ℕ,
      ∫ w in Ioi (0 : ℝ), F k w = (-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
    intro k
    have ha : 0 < 2 * (((k : ℝ) + 1) ^ 2 + t ^ 2) := by positivity
    have hden : ((k : ℝ) + 1) ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hcong : ∀ w ∈ Ioi (0 : ℝ), F k w =
        ((-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2))) *
          (2 * (2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w *
            Real.exp (-(2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w ^ 2)) := fun w _ ↦ by
      dsimp only [F]
      field_simp [hden]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
      integral_mul_exp_neg_sq ha, mul_one]
  have hF_norm : ∀ k : ℕ,
      ∫ w in Ioi (0 : ℝ), ‖F k w‖ = t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2) := fun k ↦ by
    have ha : 0 < 2 * (((k : ℝ) + 1) ^ 2 + t ^ 2) := by positivity
    have hden : ((k : ℝ) + 1) ^ 2 + t ^ 2 ≠ 0 := by positivity
    have hcong : ∀ w ∈ Ioi (0 : ℝ), ‖F k w‖ =
        (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) *
          (2 * (2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w *
            Real.exp (-(2 * (((k : ℝ) + 1) ^ 2 + t ^ 2)) * w ^ 2)) := fun w (hw : 0 < w) ↦ by
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
        abs_of_nonneg (Real.exp_pos _).le]
      field_simp [hden]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcong, integral_const_mul,
      integral_mul_exp_neg_sq ha, mul_one]
  have hF_sum : Summable fun k : ℕ ↦ ∫ w in Ioi (0 : ℝ), ‖F k w‖ := by
    simp_rw [hF_norm]
    have hp : Summable fun k : ℕ ↦ t ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) :=
      summable_one_div_succ_sq.mul_left (t ^ 2)
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith [sq_nonneg t])
  have htsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hg_ks_int : IntegrableOn (fun w ↦ g w * kolmogorovSmirnovCdf w) (Ioi 0) := by
    refine hg_int.mono' ((by fun_prop : Continuous g).mul
      continuous_kolmogorovSmirnovCdf).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    dsimp only [g]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (kolmogorovSmirnovCdf_nonneg w)]
    exact mul_le_of_le_one_right (by positivity) (kolmogorovSmirnovCdf_le_one w)
  have hsplit : ∀ w ∈ Ioi (0 : ℝ),
      g w * kolmogorovSmirnovCdf w = g w - 2 * ∑' k : ℕ, F k w := fun w hw ↦ by
    rw [← kolmogorovCDF₁_eq_kolmogorovSmirnovCdf, kolmogorovCDF₁_of_pos hw]
    dsimp only [g]
    rw [show (4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)) *
        (1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * w ^ 2)) =
        (4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)) -
          2 * ((4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2)) *
            ∑' k : ℕ, (-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * w ^ 2)) by ring,
      ← tsum_mul_left]
    refine congrArg (g w - 2 * ·) (tsum_congr fun k ↦ ?_)
    dsimp only [g, F]
    calc 4 * t ^ 2 * w * Real.exp (-2 * t ^ 2 * w ^ 2) *
          ((-1 : ℝ) ^ k * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * w ^ 2))
        = (-1 : ℝ) ^ k * (4 * t ^ 2 * w *
            (Real.exp (-2 * t ^ 2 * w ^ 2) * Real.exp (-2 * ((k : ℝ) + 1) ^ 2 * w ^ 2))) := by
          ring
      _ = (-1 : ℝ) ^ k * (4 * t ^ 2 * w *
            Real.exp (-2 * (((k : ℝ) + 1) ^ 2 + t ^ 2) * w ^ 2)) := by
          rw [← Real.exp_add]
          congr 3
          ring
  have hF_full_int : IntegrableOn (fun w ↦ ∑' k : ℕ, F k w) (Ioi 0) := by
    refine ((hg_int.sub hg_ks_int).div_const 2).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    simp only [Pi.sub_apply]
    linarith [hsplit w hw]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_sub hg_int (hF_full_int.const_mul 2),
    hg_eq, integral_const_mul, ← htsum_int]
  refine congrArg (1 - 2 * ·) (tsum_congr hF_val)

private lemma mul_I_mem_integerComplement {u : ℝ} (hu : u ≠ 0) :
    ((u : ℂ) * Complex.I) ∈ Complex.integerComplement := by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n, hn⟩
  have him := congrArg Complex.im hn
  simp only [Complex.intCast_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
    Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
  exact hu him.symm

private lemma pi_mul_coth_eq {u : ℝ} (hu : u ≠ 0) :
    Real.pi * u * Real.cosh (Real.pi * u) / Real.sinh (Real.pi * u) =
      1 + ∑' n : ℕ, 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) := by
  have hx : ((u : ℂ) * Complex.I) ∈ Complex.integerComplement := mul_I_mem_integerComplement hu
  have hrep := cot_series_rep' hx
  have hu_c : (u : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
  have hmul := congrArg (fun z : ℂ ↦ ((u : ℂ) * Complex.I) * z) hrep
  rw [mul_sub, mul_one_div_cancel hu_c, ← tsum_mul_left] at hmul
  have hcot : ((u : ℂ) * Complex.I) *
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * ((u : ℂ) * Complex.I))) =
      ((Real.pi * u * Real.cosh (Real.pi * u) / Real.sinh (Real.pi * u) : ℝ) : ℂ) := by
    have hsinh_ne : Real.sinh (Real.pi * u) ≠ 0 :=
      sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_ne_zero hu)
    rw [Complex.cot, show (Real.pi : ℂ) * ((u : ℂ) * Complex.I) =
        ((Real.pi * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hsinh_ne]
  have hrhs_c :
      (∑' n : ℕ, ((u : ℂ) * Complex.I) *
        (1 / ((u : ℂ) * Complex.I - ((n : ℂ) + 1)) +
          1 / ((u : ℂ) * Complex.I + ((n : ℂ) + 1)))) =
      ((∑' n : ℕ, 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    have hd1 : (u : ℂ) * Complex.I - ((n : ℂ) + 1) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.add_im, Complex.natCast_im,
        Complex.one_im, sub_zero, Complex.zero_im] at him
      exact hu him
    have hd2 : (u : ℂ) * Complex.I + ((n : ℂ) + 1) ≠ 0 := by
      intro h
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, Complex.natCast_im, Complex.one_im,
        Complex.zero_im] at him
      exact hu him
    have hd3 : (((n : ℂ) + 1) ^ 2 + (u : ℂ) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : 0 < ((n : ℝ) + 1) ^ 2 + u ^ 2).ne'
    push_cast
    field_simp [hd1, hd2, hd3]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hcot, hrhs_c] at hmul
  have hreal : Real.pi * u * Real.cosh (Real.pi * u) / Real.sinh (Real.pi * u) - 1 =
      ∑' n : ℕ, 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hmul
  linarith

/-- Partial-fraction expansion of `π t / sinh(π t)` (`t ≠ 0`), matching the Laplace transform of
`kolmogorovMeasure`. -/
theorem pi_mul_div_sinh_eq_one_sub_two_tsum {t : ℝ} (ht : t ≠ 0) :
    Real.pi * t / Real.sinh (Real.pi * t) =
      1 - 2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
  have h1 := pi_mul_coth_eq ht
  have h2 := pi_mul_coth_eq (div_ne_zero ht two_ne_zero)
  have hsinh2 : Real.sinh (Real.pi * (t / 2)) ≠ 0 :=
    sinh_ne_zero_of_ne_zero (mul_ne_zero Real.pi_ne_zero (div_ne_zero ht two_ne_zero))
  have hcosh2 : Real.cosh (Real.pi * (t / 2)) ≠ 0 := (Real.cosh_pos _).ne'
  have htrig :
      Real.pi * t / Real.sinh (Real.pi * t) =
        2 * (Real.pi * (t / 2) * Real.cosh (Real.pi * (t / 2)) / Real.sinh (Real.pi * (t / 2))) -
          Real.pi * t * Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) := by
    have hid : Real.cosh (Real.pi * t / 2) ^ 2 = 1 + Real.sinh (Real.pi * t / 2) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t / 2)]
    rw [show Real.pi * t = 2 * (Real.pi * (t / 2)) by ring,
      Real.sinh_two_mul, Real.cosh_two_mul]
    field_simp [hsinh2, hcosh2]
    rw [hid]
    ring
  let a : ℕ → ℝ := fun k ↦ 2 * t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2)
  have ha_sum : Summable a := by
    have hp : Summable fun k : ℕ ↦ 2 * t ^ 2 * (1 / ((k : ℝ) + 1) ^ 2) :=
      summable_one_div_succ_sq.mul_left (2 * t ^ 2)
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    dsimp only [a]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [sq_nonneg t])
  have heven : Summable (fun m : ℕ ↦ a (2 * m)) :=
    ha_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hodd : Summable (fun m : ℕ ↦ a (2 * m + 1)) :=
    ha_sum.comp_injective fun _ _ h ↦ by omega
  have hsplit_a : (∑' n : ℕ, a n) = (∑' m : ℕ, a (2 * m)) + ∑' m : ℕ, a (2 * m + 1) := by
    have hall := heven.hasSum.even_add_odd hodd.hasSum
    have hadd := heven.hasSum.add hodd.hasSum
    rw [hall.tsum_eq, ← hadd.tsum_eq]
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * a k
  have hf_sum : Summable f := by
    refine ha_sum.of_norm_bounded fun k ↦ ?_
    dsimp only [f, a]
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  have hfeven : Summable (fun m : ℕ ↦ f (2 * m)) :=
    hf_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have hfodd : Summable (fun m : ℕ ↦ f (2 * m + 1)) :=
    hf_sum.comp_injective fun _ _ h ↦ by omega
  have hsplit_f : (∑' k : ℕ, f k) = (∑' m : ℕ, a (2 * m)) - ∑' m : ℕ, a (2 * m + 1) := by
    have hall := hfeven.hasSum.even_add_odd hfodd.hasSum
    have hadd := hfeven.hasSum.add hfodd.hasSum
    rw [hall.tsum_eq, ← hadd.tsum_eq]
    have hcongr : ∀ m : ℕ, f (2 * m) + f (2 * m + 1) = a (2 * m) - a (2 * m + 1) := fun m ↦ by
      dsimp only [f]
      have he : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, two_mul m⟩
      have ho : (-1 : ℝ) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [he, ho]
      ring
    rw [tsum_congr hcongr, heven.tsum_sub hodd]
  have hhalf : (∑' n : ℕ, 2 * (t / 2) ^ 2 / (((n : ℝ) + 1) ^ 2 + (t / 2) ^ 2)) =
      ∑' m : ℕ, a (2 * m + 1) := by
    refine tsum_congr fun m ↦ ?_
    dsimp only [a]
    push_cast
    have h1 : (2 * (m : ℝ) + 1 + 1) ^ 2 + t ^ 2 ≠ 0 := by positivity
    have h2 : ((m : ℝ) + 1) ^ 2 + (t / 2) ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  have hf_two : (2 * ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ 2 / (((k : ℝ) + 1) ^ 2 + t ^ 2))) =
      ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [f, a]
    ring
  rw [htrig, h2, h1, hhalf, hsplit_a, hf_two, hsplit_f]
  ring

/-- **Andrews–Mallows (1974) / Stefanski (1991) scale-mixture theorem (`\label{sec1}`,
`main.tex:117-125`)**: mixing `Y | W ~ N(0, 4 W²)` over `W ~ kolmogorovMeasure` yields the
standard logistic distribution `Logis(0, 1)`. -/
theorem kolmogorovMeasure_bind_gaussianReal_eq_logisticMeasure :
    kolmogorovMeasure.bind (fun w : ℝ ↦ gaussianReal 0 (4 * w ^ 2).toNNReal) =
      logisticMeasure 0 1 := by
  let K : ℝ → Measure ℝ := fun w ↦ gaussianReal 0 (4 * w ^ 2).toNNReal
  have hK_meas : Measurable K :=
    measurable_gaussianReal.comp (measurable_const.prodMk (by fun_prop))
  have hprob_bind : IsProbabilityMeasure (kolmogorovMeasure.bind K) :=
    isProbabilityMeasure_bind hK_meas.aemeasurable
      (ae_of_all _ fun w ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 _)
  have hprob_logis : IsProbabilityMeasure (logisticMeasure 0 1) :=
    isProbabilityMeasure_logisticMeasure one_pos 0
  refine Measure.ext_of_charFun ?_
  ext t
  rcases eq_or_ne t 0 with rfl | ht
  · simp [charFun_zero]
  · rw [TauCeti.Probability.charFun_logisticMeasure one_pos ht, charFun_apply_real]
    have hint_bind : Integrable (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
        (kolmogorovMeasure.bind K) := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun y ↦ ?_)
      rw [show (t : ℂ) * (y : ℂ) * Complex.I = ((t * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [Measure.integral_bind hK_meas.aemeasurable hint_bind]
    have hinner : (fun w : ℝ ↦ ∫ y : ℝ, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂K w) =
        fun w : ℝ ↦ Complex.ofRealCLM (Real.exp (-2 * w ^ 2 * t ^ 2)) := by
      ext w
      dsimp only [K, Complex.ofRealCLM_apply]
      rw [← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal (4 * w ^ 2) (by positivity)]
      rw [show (t : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((4 * w ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 =
          ((-2 * w ^ 2 * t ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    have hint_exp : Integrable (fun w : ℝ ↦ Real.exp (-2 * w ^ 2 * t ^ 2)) kolmogorovMeasure := by
      refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg w, sq_nonneg t]
    rw [hinner, Complex.ofRealCLM.integral_comp_comm hint_exp, Complex.ofRealCLM_apply,
      integral_exp_neg_mul_sq_kolmogorovMeasure ht, ← pi_mul_div_sinh_eq_one_sub_two_tsum ht]
    simp

end Papers.arxiv_2208_13598
