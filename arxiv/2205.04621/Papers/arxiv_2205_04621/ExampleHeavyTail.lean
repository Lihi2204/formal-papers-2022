module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Cardone, Alex Dytso, Cynthia Rush,
   "Entropic CLT for Order Statistics", arXiv:2205.04621 (v1), https://arxiv.org/abs/2205.04621.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Cauchy
public import Papers.arxiv_2205_04621.Defs
public import TauCeti.Probability.Distributions.OrderStatistic.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Cauchy Distribution Remark and Heavy-Tail Example 1 (`eq:Den2`)

Formalizes the two distributional examples from `arXiv:2205.04621v1`
(*Entropic CLT for Order Statistics* by Martina Cardone, Alex Dytso, and Cynthia Rush)
illustrating the scope and necessity of Theorem 1 (`thm:EntroVers`):

1. **Cauchy distribution** (`ISIT_2021_Extended_v4.tex:336`): `cauchyMeasure 0 1` satisfies
   Conditions (1)--(3) (`0 < r < 1`) while `¬ Integrable id` (`E[|X|] = ∞`).
2. **Heavy-tail density `f₁(x) = 2 / (x * (log x) ^ 3)` on `(e, ∞)`** (`eq:Den2`,
   `ISIT_2021_Extended_v4.tex:524-530, 1580-1615`): satisfies Conditions (1) and (2), fails
   Condition (3) for every `r > 0`, has `E[X_{(k)}] = ∞` and `K₂ = ∞`, and satisfies
   `D(X_{(k)} ‖ G_{n,p}) = ∞` for all `1 ≤ k ≤ n` and `p ∈ (0, 1)`.

## Main declarations

- Cauchy checks: `memLp_top_cauchyPDFReal_zero_one`, `memLp_cauchyPDFReal_zero_one`,
  `hasRegularQuantileDensity_cauchyMeasure_zero_one`,
  `integrable_abs_rpow_cauchyMeasure_zero_one`, `not_integrable_id_cauchyMeasure_zero_one`,
  `not_integrable_abs_cauchyMeasure_zero_one`.
- Heavy-tail construction & properties: `heavyTailDensity`, `heavyTailMeasure`,
  `isProbabilityMeasure_heavyTailMeasure`, `cdf_heavyTailMeasure_eq`, `quantile_heavyTailMeasure`,
  `memLp_heavyTailDensity`, `hasRegularQuantileDensity_heavyTailMeasure`,
  `not_integrable_abs_rpow_heavyTailMeasure`.
- Order-statistic divergence: `lintegral_quantile_heavyTailMeasure_eq_top`,
  `not_integrable_quantile_heavyTailMeasure`, `lintegral_quantile_sub_sq_heavyTailMeasure_eq_top`,
  `not_integrable_quantile_sub_sq_heavyTailMeasure`, `klDiv_heavyTailMeasure_orderStat_eq_top`,
  `klDiv_iIndepFun_orderStatistic_heavyTailMeasure_eq_top`.

Corresponds to `ISIT_2021_Extended_v4.tex` (`arXiv:2205.04621v1`),
Section 2 (L336), Section 5 (`eq:Den2`, L524--530), and Appendix H.1 (L1580--1615).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2205_04621

private theorem memLp_of_integrable_of_bound {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_nn : ∀ x, 0 ≤ f x) {C : ℝ} (hf_le : ∀ x, f x ≤ C) {m : ℝ≥0∞} (hm : 1 ≤ m) :
    MemLp f m volume := by
  by_cases hm_top : m = ⊤
  · subst hm_top
    exact memLp_top_of_bound hf_int.aestronglyMeasurable C (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hf_nn x)] using hf_le x)
  have hm1 : 1 ≤ m.toReal := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hm_top hm
  rw [← integrable_norm_rpow_iff hf_int.aestronglyMeasurable (zero_lt_one.trans_le hm).ne' hm_top]
  refine (hf_int.const_mul (C ^ (m.toReal - 1))).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have hfx := hf_nn x
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_of_nonneg hfx]
  rcases eq_or_lt_of_le hfx with h0 | hpos
  · rw [← h0, Real.zero_rpow (zero_lt_one.trans_le hm1).ne', mul_zero]
  · calc f x ^ m.toReal = f x ^ ((m.toReal - 1) + 1) := by ring_nf
      _ = f x ^ (m.toReal - 1) * f x := by rw [Real.rpow_add hpos, Real.rpow_one]
      _ ≤ C ^ (m.toReal - 1) * f x :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hfx (hf_le x) (sub_nonneg.mpr hm1)) hfx

/-! ### 1. Cauchy Distribution Remark (L336) -/

private theorem cauchyPDFReal_zero_one_le (x : ℝ) : cauchyPDFReal 0 1 x ≤ Real.pi⁻¹ := by
  rw [cauchyPDFReal_def]; simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
  have hden : 1 ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg x]
  calc Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ ≤ Real.pi⁻¹ * 1⁻¹ := by gcongr
    _ = Real.pi⁻¹ := by norm_num

/-- Standard Cauchy density satisfies Theorem 1 Condition (1) (`‖f‖_m < ∞`) for `m ∈ [1, ∞]`. -/
theorem memLp_cauchyPDFReal_zero_one {m : ℝ≥0∞} (hm : 1 ≤ m) :
    MemLp (cauchyPDFReal 0 1) m volume :=
  memLp_of_integrable_of_bound (integrable_cauchyPDFReal 0)
    (fun x ↦ (cauchyPDF_pos 0 one_ne_zero x).le) cauchyPDFReal_zero_one_le hm

/-- The standard Cauchy density belongs to `L^∞(volume)`, bounded by `π⁻¹`. -/
theorem memLp_top_cauchyPDFReal_zero_one : MemLp (cauchyPDFReal 0 1) ⊤ volume :=
  memLp_cauchyPDFReal_zero_one le_top

/-- The standard Cauchy distribution satisfies Theorem 1 Condition (2) at every `p ∈ (0, 1)`. -/
theorem hasRegularQuantileDensity_cauchyMeasure_zero_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasRegularQuantileDensity (cauchyMeasure 0 1) (cauchyPDFReal 0 1) p := by
  have hcd : ContDiff ℝ 2 (cauchyPDFReal 0 1) := contDiff_cauchyPDFReal 0 1
  have hmono : StrictMonoOn (cdf (cauchyMeasure 0 1)) (cdf (cauchyMeasure 0 1) ⁻¹' Ioo 0 1) := by
    intro x _ y _ hxy
    simp only [cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero, sub_zero, NNReal.coe_one, div_one]
    have harc := Real.arctan_strictMono hxy; gcongr
  refine ⟨inferInstance, fun x ↦ (cauchyPDF_pos 0 one_ne_zero x).le, ?_,
    (cauchyPDF_pos 0 one_ne_zero _).ne',
    ⟨univ, univ_mem, fun x _ ↦ hcd.differentiable (by norm_num) x⟩,
    (hcd.continuous_deriv (by norm_num)).continuousAt.comp
      ((Measure.continuousOn_quantile (cauchyMeasure 0 1) hmono).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩))⟩
  rw [cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]; rfl

/-- Standard Cauchy has finite `r`-th absolute moment for `0 < r < 1` (Condition (3)). -/
theorem integrable_abs_rpow_cauchyMeasure_zero_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Integrable (fun x : ℝ ↦ |x| ^ r) (cauchyMeasure 0 1) := by
  rw [integrable_cauchyMeasure_iff 0 one_ne_zero]; simp only [smul_eq_mul]
  let h : ℝ → ℝ := fun x ↦ cauchyPDFReal 0 1 x * |x| ^ r
  have h_pos : IntegrableOn h (Ioi 1) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : r - 2 < -1) zero_lt_one).const_mul
      Real.pi⁻¹).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans hx
    rw [Real.norm_of_nonneg (mul_nonneg (cauchyPDF_pos 0 one_ne_zero x).le
      (Real.rpow_nonneg (abs_nonneg x) r)), cauchyPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, one_pow]
    have hinv : (x ^ 2 + 1)⁻¹ ≤ x ^ (-2 : ℝ) := by
      calc (x ^ 2 + 1)⁻¹ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        _ = x ^ (-2 : ℝ) := by rw [Real.rpow_neg hx_pos.le, Real.rpow_two]
    calc Real.pi⁻¹ * (x ^ 2 + 1)⁻¹ * |x| ^ r ≤ Real.pi⁻¹ * x ^ (-2 : ℝ) * x ^ r := by
          rw [abs_of_pos hx_pos]; gcongr
      _ = Real.pi⁻¹ * x ^ (r - 2) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; ring_nf
  have h_neg : IntegrableOn h (Iio (-1)) volume := by
    have hpre : (Neg.neg ⁻¹' Iio (-1 : ℝ)) = Ioi (1 : ℝ) := by
      ext x; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro hx <;> linarith
    refine ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      measurableEmbedding_neg).mp (hpre ▸ h_pos.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi)
    simp only [Function.comp_apply, h, cauchyPDFReal_def, abs_neg, NNReal.coe_one, mul_one,
      sub_zero, one_pow, neg_sq]
  have h_mid : IntegrableOn h (Icc (-1) 1) volume := by
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := Real.pi⁻¹)).mono'
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (cauchyPDF_pos 0 one_ne_zero x).le
      (Real.rpow_nonneg (abs_nonneg x) r))]
    calc cauchyPDFReal 0 1 x * |x| ^ r ≤ Real.pi⁻¹ * 1 :=
          mul_le_mul (cauchyPDFReal_zero_one_le x)
            (Real.rpow_le_one (abs_nonneg x) (abs_le.mpr hx) hr0.le)
            (Real.rpow_nonneg (abs_nonneg x) r) (by positivity)
      _ = Real.pi⁻¹ := mul_one _
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)),
    ← Iio_union_Icc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 1)]
  exact (h_neg.union h_mid).union h_pos

/-- The standard Cauchy distribution has no finite mean (sample-mean CLT fails). -/
theorem not_integrable_id_cauchyMeasure_zero_one :
    ¬ Integrable (id : ℝ → ℝ) (cauchyMeasure 0 1) :=
  TauCeti.Probability.not_integrable_id_cauchyMeasure 0 one_ne_zero

/-- The first absolute moment of the standard Cauchy distribution diverges (`E[|X|] = ∞`). -/
theorem not_integrable_abs_cauchyMeasure_zero_one :
    ¬ Integrable (fun x : ℝ ↦ |x|) (cauchyMeasure 0 1) := fun h ↦
  not_integrable_id_cauchyMeasure_zero_one
    ((integrable_norm_iff measurable_id.aestronglyMeasurable).mp h)

/-! ### 2. Heavy-Tail Example 1 (`eq:Den2`, L524-530, L1580-1615) -/

/-- Heavy-tail density `f₁(x) = 2 / (x * (log x) ^ 3)` on `(e, ∞)` and `0` elsewhere (`eq:Den2`). -/
noncomputable def heavyTailDensity (x : ℝ) : ℝ :=
  if Real.exp 1 < x then 2 / (x * (Real.log x) ^ 3) else 0

/-- Definitional unfolding of `heavyTailDensity`. -/
theorem heavyTailDensity_def :
    heavyTailDensity = fun x ↦ if Real.exp 1 < x then 2 / (x * (Real.log x) ^ 3) else 0 := by
  unfold heavyTailDensity; rfl

/-- Value of `heavyTailDensity` on its support `(e, ∞)`. -/
@[simp]
theorem heavyTailDensity_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) :
    heavyTailDensity x = 2 / (x * (Real.log x) ^ 3) := by
  rw [heavyTailDensity_def]; dsimp only; exact ite_eq_left hx

/-- `heavyTailDensity` vanishes on `(-∞, e]`. -/
@[simp]
theorem heavyTailDensity_of_le_exp_one {x : ℝ} (hx : x ≤ Real.exp 1) :
    heavyTailDensity x = 0 := by
  rw [heavyTailDensity_def]; dsimp only; exact ite_eq_right (not_lt.mpr hx)

private theorem one_lt_log_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) : 1 < Real.log x := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hx

private theorem one_le_log_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) : 1 ≤ Real.log x := by
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hx

/-- `heavyTailDensity` is strictly positive on `(e, ∞)`. -/
theorem heavyTailDensity_pos {x : ℝ} (hx : Real.exp 1 < x) : 0 < heavyTailDensity x := by
  rw [heavyTailDensity_of_exp_one_lt hx]
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans (one_lt_log_of_exp_one_lt hx)
  positivity

/-- `heavyTailDensity` is everywhere nonnegative. -/
theorem heavyTailDensity_nonneg (x : ℝ) : 0 ≤ heavyTailDensity x := by
  by_cases hx : Real.exp 1 < x
  · exact (heavyTailDensity_pos hx).le
  · rw [heavyTailDensity_of_le_exp_one (not_lt.mp hx)]

private theorem heavyTailDensity_le (x : ℝ) : heavyTailDensity x ≤ 2 / Real.exp 1 := by
  by_cases hx : Real.exp 1 < x
  · rw [heavyTailDensity_of_exp_one_lt hx]
    have hlog3 : 1 ≤ (Real.log x) ^ 3 := one_le_pow₀ (one_le_log_of_exp_one_le hx.le)
    exact div_le_div_of_nonneg_left zero_le_two (Real.exp_pos 1) (by nlinarith [Real.exp_pos 1])
  · rw [heavyTailDensity_of_le_exp_one (not_lt.mp hx)]; positivity

/-- Measurability of `heavyTailDensity`. -/
@[fun_prop]
theorem measurable_heavyTailDensity : Measurable heavyTailDensity := by
  rw [heavyTailDensity_def]; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Heavy-tail probability measure with density `heavyTailDensity` (`eq:Den2`). -/
noncomputable def heavyTailMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (heavyTailDensity x))

/-- Definitional unfolding of `heavyTailMeasure`. -/
theorem heavyTailMeasure_def :
    heavyTailMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (heavyTailDensity x)) := by
  unfold heavyTailMeasure; rfl

private theorem hasDerivAt_heavyTailCdfBody {x : ℝ} (hx : Real.exp 1 ≤ x) :
    HasDerivAt (fun t ↦ 1 - 1 / (Real.log t) ^ 2) (2 / (x * (Real.log x) ^ 3)) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog_ne : Real.log x ≠ 0 := (zero_lt_one.trans_le (one_le_log_of_exp_one_le hx)).ne'
  have hd := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_const x (1 : ℝ)).div
    ((Real.hasDerivAt_log hx_pos.ne').pow 2) (pow_ne_zero 2 hlog_ne))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  simp only [Pi.pow_apply, Nat.cast_ofNat, zero_mul, zero_sub, one_mul]
  field_simp [hx_pos.ne', hlog_ne]; ring

private theorem lintegral_heavyTailDensity_Ioc {b : ℝ} (hb : Real.exp 1 ≤ b) :
    ∫⁻ x in Ioc (Real.exp 1) b, ENNReal.ofReal (heavyTailDensity x) =
      ENNReal.ofReal (1 - 1 / (Real.log b) ^ 2) := by
  have hcont : ContinuousOn (fun x ↦ 2 / (x * (Real.log x) ^ 3)) (uIcc (Real.exp 1) b) := by
    rw [uIcc_of_le hb]; intro x hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx.1
    exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log hx_pos.ne').pow 3))
      (mul_ne_zero hx_pos.ne' (pow_ne_zero 3
        (zero_lt_one.trans_le (one_le_log_of_exp_one_le hx.1)).ne'))).continuousWithinAt
  have hint_ii : IntervalIntegrable (fun x ↦ 2 / (x * (Real.log x) ^ 3)) volume (Real.exp 1) b :=
    hcont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hasDerivAt_heavyTailCdfBody ((uIcc_of_le hb ▸ hx).1)) hint_ii
  simp only [Real.log_exp, one_pow, div_one, sub_self, sub_zero] at hftc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (Real.exp 1) b)]
      fun x ↦ 2 / (x * (Real.log x) ^ 3) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [← heavyTailDensity_of_exp_one_lt hx.1]; exact heavyTailDensity_nonneg x
  have hcongr : ∫⁻ x in Ioc (Real.exp 1) b, ENNReal.ofReal (heavyTailDensity x) =
      ∫⁻ x in Ioc (Real.exp 1) b, ENNReal.ofReal (2 / (x * (Real.log x) ^ 3)) :=
    setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by rw [heavyTailDensity_of_exp_one_lt hx.1]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mp hint_ii) hnn,
    ← intervalIntegral.integral_of_le hb, hftc]

/-- `heavyTailMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_heavyTailMeasure : IsProbabilityMeasure heavyTailMeasure := by
  refine ⟨?_⟩
  rw [heavyTailMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_add_compl _ (measurableSet_Iic (a := Real.exp 1)), compl_Iic]
  have hleft : ∫⁻ x in Iic (Real.exp 1), ENNReal.ofReal (heavyTailDensity x) = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [heavyTailDensity_of_le_exp_one hx, ENNReal.ofReal_zero], lintegral_zero]
  let fN : ℕ → ℝ → ℝ≥0∞ := fun N ↦ (Ioc (Real.exp 1) (Real.exp 1 + (N : ℝ))).indicator
    (fun x ↦ ENNReal.ofReal (heavyTailDensity x))
  have hfN_meas : ∀ N, Measurable (fN N) := fun N ↦
    (ENNReal.measurable_ofReal.comp measurable_heavyTailDensity).indicator measurableSet_Ioc
  have hfN_mono : Monotone fN := fun _ _ hMN ↦
    indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by gcongr)) (fun _ ↦ zero_le)
  have hsup_eq : ∀ x, (⨆ N : ℕ, fN N x) =
      (Ioi (Real.exp 1)).indicator (fun x ↦ ENNReal.ofReal (heavyTailDensity x)) x := fun x ↦ by
    dsimp only [fN]
    by_cases hx : x ∈ Ioi (Real.exp 1)
    · rw [indicator_of_mem hx]
      obtain ⟨N, hN⟩ := exists_nat_gt (x - Real.exp 1)
      have hxN : x ∈ Ioc (Real.exp 1) (Real.exp 1 + (N : ℝ)) := ⟨hx, by linarith⟩
      refine le_antisymm (iSup_le fun M ↦ ?_) (le_iSup_of_le N (by rw [indicator_of_mem hxN]))
      by_cases hM : x ∈ Ioc (Real.exp 1) (Real.exp 1 + (M : ℝ))
      · rw [indicator_of_mem hM]
      · rw [indicator_of_notMem hM]; exact zero_le
    · rw [indicator_of_notMem hx]
      have h0 : ∀ M : ℕ, (Ioc (Real.exp 1) (Real.exp 1 + (M : ℝ))).indicator
          (fun x ↦ ENNReal.ofReal (heavyTailDensity x)) x = 0 := fun M ↦
        indicator_of_notMem (fun (h : x ∈ Ioc (Real.exp 1) (Real.exp 1 + (M : ℝ))) ↦ hx h.1) _
      simp only [h0, iSup_const]
  have hlim_int : ∀ N : ℕ,
      ∫⁻ x, fN N x = ENNReal.ofReal (1 - 1 / (Real.log (Real.exp 1 + (N : ℝ))) ^ 2) := fun N ↦ by
    rw [lintegral_indicator measurableSet_Ioc]
    exact lintegral_heavyTailDensity_Ioc (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have htend_real :
      Tendsto (fun N : ℕ ↦ 1 - 1 / (Real.log (Real.exp 1 + (N : ℝ))) ^ 2) atTop (𝓝 1) := by
    have hsq : Tendsto (fun N : ℕ ↦ (Real.log (Real.exp 1 + (N : ℝ))) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_log_atTop.comp
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
    simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsq)
  have htend_enn : Tendsto (fun N : ℕ ↦ ∫⁻ x, fN N x) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simp_rw [hlim_int]
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_real
  rw [hleft, zero_add, ← lintegral_indicator measurableSet_Ioi]
  simp_rw [← hsup_eq]
  rw [lintegral_iSup hfN_meas hfN_mono]
  exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h ↦ lintegral_mono (hfN_mono h)) htend_enn

/-- Exact cdf of `heavyTailMeasure`: `1 - 1 / (log x) ^ 2` for `x > e` and `0` for `x ≤ e`. -/
theorem cdf_heavyTailMeasure_eq (x : ℝ) :
    cdf heavyTailMeasure x = if Real.exp 1 < x then 1 - 1 / (Real.log x) ^ 2 else 0 := by
  let _ : IsProbabilityMeasure heavyTailMeasure := isProbabilityMeasure_heavyTailMeasure
  rw [cdf_eq_real, heavyTailMeasure_def, Measure.real, withDensity_apply _ measurableSet_Iic]
  by_cases hx : Real.exp 1 < x
  · rw [ite_eq_left hx, ← Iic_union_Ioc_eq_Iic hx.le,
      lintegral_union measurableSet_Ioc (Iic_disjoint_Ioc le_rfl)]
    have hleft : ∫⁻ y in Iic (Real.exp 1), ENNReal.ofReal (heavyTailDensity y) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        rw [heavyTailDensity_of_le_exp_one hy, ENNReal.ofReal_zero], lintegral_zero]
    rw [hleft, zero_add, lintegral_heavyTailDensity_Ioc hx.le]
    have hlog_gt := one_lt_log_of_exp_one_lt hx
    exact ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity)))
  · rw [ite_eq_right hx]
    have hzero : ∫⁻ y in Iic x, ENNReal.ofReal (heavyTailDensity y) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic fun y hy ↦ by
        rw [heavyTailDensity_of_le_exp_one (hy.trans (not_lt.mp hx)), ENNReal.ofReal_zero],
        lintegral_zero]
    rw [hzero, ENNReal.toReal_zero]

/-- Value of `cdf heavyTailMeasure` on `(e, ∞)`. -/
@[simp]
theorem cdf_heavyTailMeasure_of_exp_one_lt {x : ℝ} (hx : Real.exp 1 < x) :
    cdf heavyTailMeasure x = 1 - 1 / (Real.log x) ^ 2 := by
  rw [cdf_heavyTailMeasure_eq, ite_eq_left hx]

/-- `cdf heavyTailMeasure` vanishes on `(-∞, e]`. -/
@[simp]
theorem cdf_heavyTailMeasure_of_le_exp_one {x : ℝ} (hx : x ≤ Real.exp 1) :
    cdf heavyTailMeasure x = 0 := by
  rw [cdf_heavyTailMeasure_eq, ite_eq_right (not_lt.mpr hx)]

private theorem exp_one_lt_exp_inv_sqrt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.exp 1 < Real.exp (1 / Real.sqrt (1 - u)) := by
  have hsqrt_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (sub_pos.mpr hu1)
  have hsqrt_lt : Real.sqrt (1 - u) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num; linarith)
  exact Real.exp_lt_exp.mpr ((one_lt_div hsqrt_pos).mpr hsqrt_lt)

/-- Exact quantile function of `heavyTailMeasure`: `F⁻¹(u) = exp (1 / sqrt (1 - u))` on `(0, 1)`.
-/
theorem quantile_heavyTailMeasure {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    heavyTailMeasure.quantile u = Real.exp (1 / Real.sqrt (1 - u)) := by
  have hmono : StrictMonoOn (cdf heavyTailMeasure) (cdf heavyTailMeasure ⁻¹' Ioo 0 1) := by
    intro x hx y _ hxy
    have hx_gt : Real.exp 1 < x := by
      by_contra hle; have hc := hx.1
      rw [cdf_heavyTailMeasure_of_le_exp_one (not_lt.mp hle)] at hc; exact lt_irrefl 0 hc
    have hy_gt : Real.exp 1 < y := hx_gt.trans hxy
    rw [cdf_heavyTailMeasure_of_exp_one_lt hx_gt, cdf_heavyTailMeasure_of_exp_one_lt hy_gt]
    have hlog_x := one_lt_log_of_exp_one_lt hx_gt
    have hlog_lt : Real.log x < Real.log y := Real.log_lt_log ((Real.exp_pos 1).trans hx_gt) hxy
    have hinv_lt : 1 / (Real.log y) ^ 2 < 1 / (Real.log x) ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  have hcdf_eq : cdf heavyTailMeasure (Real.exp (1 / Real.sqrt (1 - u))) = u := by
    rw [cdf_heavyTailMeasure_of_exp_one_lt (exp_one_lt_exp_inv_sqrt hu0 hu1), Real.log_exp, div_pow,
      one_pow, Real.sq_sqrt (sub_pos.mpr hu1).le, one_div_one_div]; ring
  exact Measure.quantile_eq_of_cdf_eq heavyTailMeasure hmono hcdf_eq ⟨hu0, hu1⟩

/-- Every interior quantile of `heavyTailMeasure` lies strictly above `e`. -/
theorem exp_one_lt_quantile_heavyTailMeasure {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.exp 1 < heavyTailMeasure.quantile u := by
  rw [quantile_heavyTailMeasure hu0 hu1]; exact exp_one_lt_exp_inv_sqrt hu0 hu1

/-- `heavyTailDensity` is Lebesgue integrable on `ℝ`. -/
theorem integrable_heavyTailDensity : Integrable heavyTailDensity volume := by
  let _ : IsProbabilityMeasure heavyTailMeasure := isProbabilityMeasure_heavyTailMeasure
  exact TauCeti.Probability.integrable_of_eq_withDensity heavyTailMeasure_def
    measurable_heavyTailDensity.aemeasurable (ae_of_all _ heavyTailDensity_nonneg)

/-- `heavyTailDensity` satisfies Theorem 1 Condition (1) (`‖f₁‖_m < ∞`) for `m ∈ [1, ∞]`. -/
theorem memLp_heavyTailDensity {m : ℝ≥0∞} (hm : 1 ≤ m) :
    MemLp heavyTailDensity m volume :=
  memLp_of_integrable_of_bound integrable_heavyTailDensity heavyTailDensity_nonneg
    heavyTailDensity_le hm

/-- `heavyTailDensity` belongs to `L^∞(volume)`, bounded by `2 / e`. -/
theorem memLp_top_heavyTailDensity : MemLp heavyTailDensity ⊤ volume :=
  memLp_heavyTailDensity le_top

private theorem hasDerivAt_heavyTailDensity {x : ℝ} (hx : Real.exp 1 < x) :
    HasDerivAt heavyTailDensity ((-2 * (Real.log x + 3)) / (x ^ 2 * (Real.log x) ^ 4)) x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
  have hlog_ne : Real.log x ≠ 0 := (zero_lt_one.trans (one_lt_log_of_exp_one_lt hx)).ne'
  have hd := (hasDerivAt_const x (2 : ℝ)).div ((hasDerivAt_id x).mul
    ((Real.hasDerivAt_log hx_pos.ne').pow 3)) (mul_ne_zero hx_pos.ne' (pow_ne_zero 3 hlog_ne))
  have hd' : HasDerivAt (fun t ↦ 2 / (t * (Real.log t) ^ 3))
      ((-2 * (Real.log x + 3)) / (x ^ 2 * (Real.log x) ^ 4)) x := by
    refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, zero_mul, zero_sub, one_mul]
    field_simp [hx_pos.ne', hlog_ne]; ring
  refine hd'.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  exact heavyTailDensity_of_exp_one_lt hy

/-- `heavyTailMeasure` satisfies Theorem 1 Condition (2) at every `p ∈ (0, 1)`. -/
theorem hasRegularQuantileDensity_heavyTailMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasRegularQuantileDensity heavyTailMeasure heavyTailDensity p := by
  have hqp := exp_one_lt_quantile_heavyTailMeasure hp0 hp1
  have hq_pos : 0 < heavyTailMeasure.quantile p := (Real.exp_pos 1).trans hqp
  have hlog_ne : Real.log (heavyTailMeasure.quantile p) ≠ 0 :=
    (zero_lt_one.trans (one_lt_log_of_exp_one_lt hqp)).ne'
  have hcont_deriv : ContinuousAt (deriv heavyTailDensity) (heavyTailMeasure.quantile p) := by
    have hev : deriv heavyTailDensity =ᶠ[nhds (heavyTailMeasure.quantile p)]
        fun x ↦ (-2 * (Real.log x + 3)) / (x ^ 2 * (Real.log x) ^ 4) := by
      filter_upwards [isOpen_Ioi.mem_nhds hqp] with x hx
      exact (hasDerivAt_heavyTailDensity hx).deriv
    exact ((continuousAt_const.mul ((Real.continuousAt_log hq_pos.ne').add continuousAt_const)).div
      ((continuousAt_id.pow 2).mul ((Real.continuousAt_log hq_pos.ne').pow 4))
      (mul_ne_zero (pow_ne_zero 2 hq_pos.ne') (pow_ne_zero 4 hlog_ne))).congr hev.symm
  have hcont_q : ContinuousAt heavyTailMeasure.quantile p := by
    have hev : heavyTailMeasure.quantile =ᶠ[nhds p]
        fun t ↦ Real.exp (1 / Real.sqrt (1 - t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩] with t ht
      exact quantile_heavyTailMeasure ht.1 ht.2
    have hsqrt_ne : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp1)).ne'
    exact ((continuousAt_const.div (Real.continuous_sqrt.comp
      (continuous_const.sub continuous_id)).continuousAt hsqrt_ne).rexp).congr hev.symm
  exact ⟨isProbabilityMeasure_heavyTailMeasure, heavyTailDensity_nonneg, heavyTailMeasure_def,
    (heavyTailDensity_pos hqp).ne',
    ⟨Ioi (Real.exp 1), isOpen_Ioi.mem_nhds hqp, fun x hx ↦
      (hasDerivAt_heavyTailDensity hx).differentiableAt⟩,
    hcont_deriv.comp hcont_q⟩

/-- `heavyTailMeasure` fails Theorem 1 Condition (3) for every `r > 0`: `E[|X|^r] = ∞`. -/
theorem not_integrable_abs_rpow_heavyTailMeasure {r : ℝ} (hr : 0 < r) :
    ¬ Integrable (fun x : ℝ ↦ |x| ^ r) heavyTailMeasure := by
  rw [heavyTailMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    measurable_heavyTailDensity.aemeasurable (ae_of_all _ heavyTailDensity_nonneg)]
  simp only [smul_eq_mul]; intro hint
  have hbound_log : ∀ᶠ x : ℝ in atTop, ‖Real.log x‖ ≤ 1 * ‖x ^ (r / 3)‖ :=
    (isLittleO_log_rpow_atTop (by positivity : 0 < r / 3)).bound zero_lt_one
  have hcomp : ∀ᶠ x : ℝ in atTop, ‖x⁻¹‖ ≤ heavyTailDensity x * |x| ^ r := by
    filter_upwards [hbound_log, eventually_gt_atTop (Real.exp 1)] with x hlog hx
    have hx_pos : 0 < x := (Real.exp_pos 1).trans hx
    have hlog_pos : 0 < Real.log x := zero_lt_one.trans (one_lt_log_of_exp_one_lt hx)
    have hlog_le : Real.log x ≤ x ^ (r / 3) := by
      simpa only [one_mul, Real.norm_eq_abs, abs_of_pos hlog_pos,
        abs_of_pos (Real.rpow_pos_of_pos hx_pos _)] using hlog
    have hcube : (Real.log x) ^ 3 ≤ x ^ r := by
      calc (Real.log x) ^ 3 ≤ (x ^ (r / 3)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
        _ = x ^ (r / 3 * (3 : ℕ)) := (Real.rpow_mul_natCast hx_pos.le _ 3).symm
        _ = x ^ r := by congr 1; norm_num
    rw [heavyTailDensity_of_exp_one_lt hx, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos),
      abs_of_pos hx_pos]
    have hxpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx_pos r
    calc x⁻¹ = 1 / x := (one_div x).symm
      _ ≤ 2 / x := by gcongr; norm_num
      _ = (2 * (x ^ r / x ^ r)) / x := by rw [div_self hxpow_pos.ne', mul_one]
      _ ≤ (2 * (x ^ r / (Real.log x) ^ 3)) / x := by gcongr
      _ = 2 / (x * (Real.log x) ^ 3) * x ^ r := by ring
  obtain ⟨a, ha⟩ := eventually_atTop.mp hcomp
  exact not_integrableOn_Ioi_inv (hint.integrableOn.mono' (by fun_prop)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact ha x hx.le))

/-- Divergence of `∫⁻ u, (1 - u)^(-s) d(Beta(α, β))` for `s ≥ β > 0` (`eq:Moment_is_infiinte`). -/
private theorem lintegral_inv_one_sub_rpow_betaMeasure_eq_top {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : β ≤ s) :
    ∫⁻ u, ENNReal.ofReal ((1 - u) ^ (-s)) ∂betaMeasure α β = ⊤ := by
  have hnn : 0 ≤ᵐ[betaMeasure α β] fun u : ℝ ↦ (1 - u) ^ (-s) := by
    filter_upwards [ae_mem_Ioo_betaMeasure α β] with u hu
    exact Real.rpow_nonneg (sub_pos.mpr hu.2).le (-s)
  have hae : (fun u : ℝ ↦ u ^ (0 : ℝ) * (1 - u) ^ (-s)) =ᵐ[betaMeasure α β]
      fun u ↦ (1 - u) ^ (-s) := Eventually.of_forall fun u ↦ by simp only [Real.rpow_zero, one_mul]
  have hnot : ¬ Integrable (fun u : ℝ ↦ (1 - u) ^ (-s)) (betaMeasure α β) := by
    rw [← integrable_congr hae, integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hα hβ]
    rintro ⟨_, h⟩; linarith
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ (1 - u) ^ (-s)) (betaMeasure α β) :=
    ((measurable_const.sub measurable_id).pow_const (-s)).aestronglyMeasurable
  by_contra hne
  exact hnot ((lintegral_ofReal_ne_top_iff_integrable hm hnn).1 hne)

/-- Divergence of the order-statistic mean `E[X_{(k)}] = ∞` (`eq:afterTaylorSeries`,
`ISIT_2021_Extended_v4.tex:1600-1607`). -/
theorem lintegral_quantile_heavyTailMeasure_eq_top {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∫⁻ u, ENNReal.ofReal (heavyTailMeasure.quantile u)
      ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) = ⊤ := by
  let a : ℕ := n + 1 - k; let m : ℕ := 2 * a
  have ha_pos : 0 < a := by dsimp [a]; omega
  have hdiv := lintegral_inv_one_sub_rpow_betaMeasure_eq_top (by positivity : (0 : ℝ) < k)
    (by positivity : (0 : ℝ) < a) (s := (a : ℝ)) le_rfl
  have hae : (fun u : ℝ ↦ ENNReal.ofReal ((1 - u) ^ (-(a : ℝ)))) ≤ᵐ[betaMeasure (k : ℝ) (a : ℝ)]
      fun u ↦ ENNReal.ofReal ((m.factorial : ℝ) * heavyTailMeasure.quantile u) := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) (a : ℝ)] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hexp := Real.pow_div_factorial_le_exp (1 / Real.sqrt (1 - u)) (by positivity) m
    have hpow_eq : (1 / Real.sqrt (1 - u)) ^ m = (1 - u) ^ (-(a : ℝ)) := by
      dsimp [m]; rw [pow_mul, one_div, inv_pow, Real.sq_sqrt h1u.le, inv_pow,
        ← Real.rpow_natCast, ← Real.rpow_neg h1u.le]
    rw [hpow_eq, div_le_iff₀ (by positivity : (0 : ℝ) < m.factorial), mul_comm] at hexp
    rw [quantile_heavyTailMeasure hu.1 hu.2]; exact ENNReal.ofReal_le_ofReal hexp
  have hle : ⊤ ≤ ENNReal.ofReal (m.factorial : ℝ) *
      ∫⁻ u, ENNReal.ofReal (heavyTailMeasure.quantile u) ∂betaMeasure (k : ℝ) (a : ℝ) := by
    calc ⊤ = ∫⁻ u, ENNReal.ofReal ((1 - u) ^ (-(a : ℝ))) ∂betaMeasure (k : ℝ) (a : ℝ) := hdiv.symm
      _ ≤ ∫⁻ u, ENNReal.ofReal ((m.factorial : ℝ) * heavyTailMeasure.quantile u)
            ∂betaMeasure (k : ℝ) (a : ℝ) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (m.factorial : ℝ) *
            ∫⁻ u, ENNReal.ofReal (heavyTailMeasure.quantile u) ∂betaMeasure (k : ℝ) (a : ℝ) := by
        simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg m.factorial)]
        exact lintegral_const_mul _ (by fun_prop)
  by_contra hne
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hne)).not_ge hle

/-- Non-integrability of `heavyTailMeasure.quantile` under `betaMeasure k (n + 1 - k)`. -/
theorem not_integrable_quantile_heavyTailMeasure {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ¬ Integrable heavyTailMeasure.quantile (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  intro hint
  have hnn : 0 ≤ᵐ[betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] heavyTailMeasure.quantile := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    exact ((Real.exp_pos 1).trans (exp_one_lt_quantile_heavyTailMeasure hu.1 hu.2)).le
  exact ((lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable hnn).2 hint)
    (lintegral_quantile_heavyTailMeasure_eq_top hk hkn)

/-- Divergence of the quadratic quantile discrepancy (`K₂ = ∞`, `ISIT_2021_Extended_v4.tex:1608`).
-/
theorem lintegral_quantile_sub_sq_heavyTailMeasure_eq_top {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ) :
    ∫⁻ u, ENNReal.ofReal ((heavyTailMeasure.quantile u - heavyTailMeasure.quantile p) ^ 2)
      ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) = ⊤ := by
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  let _ : IsProbabilityMeasure (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
    isProbabilityMeasureBeta (by positivity) hnk_pos
  set c : ℝ := heavyTailMeasure.quantile p; set M : ℝ := max (2 * c + 1) 0
  have hpt : ∀ x : ℝ, x ≤ (x - c) ^ 2 + M := fun x ↦ by
    rcases le_or_gt x M with hxM | hMx
    · linarith [sq_nonneg (x - c)]
    · have hx_pos : 0 < x := (le_max_right _ _).trans_lt hMx
      have hx_gt : 2 * c + 1 < x := (le_max_left _ _).trans_lt hMx
      have hprod : 0 < x * (x - (2 * c + 1)) := mul_pos hx_pos (sub_pos.mpr hx_gt)
      have hM_nn : 0 ≤ M := le_max_right _ _
      nlinarith [sq_nonneg c]
  have hmono :
      ∫⁻ u, ENNReal.ofReal (heavyTailMeasure.quantile u)
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
        (∫⁻ u, ENNReal.ofReal ((heavyTailMeasure.quantile u - c) ^ 2)
          ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) + ENNReal.ofReal M := by
    calc ∫⁻ u, ENNReal.ofReal (heavyTailMeasure.quantile u)
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
        ≤ ∫⁻ u, (ENNReal.ofReal ((heavyTailMeasure.quantile u - c) ^ 2) + ENNReal.ofReal M)
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) :=
          lintegral_mono fun u ↦ (ENNReal.ofReal_le_ofReal
            (hpt (heavyTailMeasure.quantile u))).trans ENNReal.ofReal_add_le
      _ = (∫⁻ u, ENNReal.ofReal ((heavyTailMeasure.quantile u - c) ^ 2)
            ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) + ENNReal.ofReal M := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_quantile_heavyTailMeasure_eq_top hk hkn] at hmono
  by_contra hne
  exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.ofReal_lt_top⟩).not_ge hmono

/-- Non-integrability of the squared quantile error under `betaMeasure k (n + 1 - k)`. -/
theorem not_integrable_quantile_sub_sq_heavyTailMeasure {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ) :
    ¬ Integrable (fun u ↦ (heavyTailMeasure.quantile u - heavyTailMeasure.quantile p) ^ 2)
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  intro hint
  have hnn : 0 ≤ᵐ[betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)]
      fun u ↦ (heavyTailMeasure.quantile u - heavyTailMeasure.quantile p) ^ 2 :=
    ae_of_all _ fun _ ↦ sq_nonneg _
  exact ((lintegral_ofReal_ne_top_iff_integrable hint.aestronglyMeasurable hnn).2 hint)
    (lintegral_quantile_sub_sq_heavyTailMeasure_eq_top hk hkn p)

private theorem integral_exp_min_sub_sq_le (m : ℝ) {v : ℝ} (hv : 0 < v) (M : ℕ) :
    ∫ x, Real.exp (min ((x - m) ^ 2) (M : ℝ) / (4 * v))
      ∂gaussianReal m (Real.toNNReal v) ≤ Real.sqrt 2 := by
  let v₀ : ℝ≥0 := Real.toNNReal v
  have hv₀ : (v₀ : ℝ) = v := Real.coe_toNNReal v hv.le
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hv.ne' (hv₀ ▸ congrArg ((↑) : ℝ≥0 → ℝ) h0)
  let v₂ : ℝ≥0 := 2 * v₀
  have hv₂_ne : v₂ ≠ 0 := mul_ne_zero two_ne_zero hv₀_ne
  have hv₂ : (v₂ : ℝ) = 2 * v := by simp [v₂, hv₀]
  rw [integral_gaussianReal_eq_integral_smul hv₀_ne]; simp only [smul_eq_mul]
  have hpt : ∀ x : ℝ, gaussianPDFReal m v₀ x * Real.exp (min ((x - m) ^ 2) (M : ℝ) / (4 * v)) ≤
      Real.sqrt 2 * gaussianPDFReal m v₂ x := fun x ↦ by
    have hsqrt_eq : Real.sqrt (2 * Real.pi * (2 * v)) =
        Real.sqrt 2 * Real.sqrt (2 * Real.pi * v) := by
      rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring, Real.sqrt_mul zero_le_two]
    calc gaussianPDFReal m v₀ x * Real.exp (min ((x - m) ^ 2) (M : ℝ) / (4 * v))
        ≤ gaussianPDFReal m v₀ x * Real.exp ((x - m) ^ 2 / (4 * v)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
            (gaussianPDFReal_nonneg m v₀ x)
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ *
            (Real.exp (-(x - m) ^ 2 / (2 * v)) * Real.exp ((x - m) ^ 2 / (4 * v))) := by
          rw [gaussianPDFReal_def, hv₀]; ring
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (4 * v)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.sqrt 2 * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ *
            Real.exp (-(x - m) ^ 2 / (2 * (2 * v)))) := by
          rw [hsqrt_eq]
          have hmul : (Real.sqrt (2 * Real.pi * v))⁻¹ =
              Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (2 * Real.pi * v))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne',
              (Real.sqrt_pos.mpr (by positivity)).ne']
          rw [hmul, mul_assoc]; congr 2; ring
      _ = Real.sqrt 2 * gaussianPDFReal m v₂ x := by rw [gaussianPDFReal_def, hv₂]
  have hrhs : Integrable (fun x ↦ Real.sqrt 2 * gaussianPDFReal m v₂ x) volume :=
    (integrable_gaussianPDFReal m v₂).const_mul (Real.sqrt 2)
  have hlhs : Integrable (fun x ↦
      gaussianPDFReal m v₀ x * Real.exp (min ((x - m) ^ 2) (M : ℝ) / (4 * v))) volume := by
    refine hrhs.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg m v₀ x) (Real.exp_pos _).le)]
    exact hpt x
  calc ∫ x, gaussianPDFReal m v₀ x * Real.exp (min ((x - m) ^ 2) (M : ℝ) / (4 * v))
      ≤ ∫ x, Real.sqrt 2 * gaussianPDFReal m v₂ x := integral_mono hlhs hrhs hpt
    _ = Real.sqrt 2 * ∫ x, gaussianPDFReal m v₂ x := integral_const_mul _ _
    _ = Real.sqrt 2 := by rw [integral_gaussianPDFReal_eq_one m hv₂_ne, mul_one]

/-- Divergence of the KL divergence `D(X_{(k)} ‖ G_{n,p}) = ∞` for `heavyTailMeasure`
(`eq:Den2`, `ISIT_2021_Extended_v4.tex:529, 1591`). -/
theorem klDiv_heavyTailMeasure_orderStat_eq_top {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klDiv ((betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)).map heavyTailMeasure.quantile)
      (gaussianApprox heavyTailDensity heavyTailMeasure n p) = ⊤ := by
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by
    have : 0 < n + 1 - k := by omega
    positivity
  let β : Measure ℝ := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  let P : Measure ℝ := β.map heavyTailMeasure.quantile
  let G : Measure ℝ := gaussianApprox heavyTailDensity heavyTailMeasure n p
  let _ : IsProbabilityMeasure β := isProbabilityMeasureBeta (by positivity) hnk_pos
  let _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff heavyTailMeasure.measurable_quantile.aemeasurable).mpr
      inferInstance
  let m : ℝ := gaussianApproxMean heavyTailMeasure p
  let v : ℝ := gaussianApproxVar heavyTailDensity heavyTailMeasure n p
  have hv_pos : 0 < v := gaussianApproxVar_pos hn hp0 hp1
    (heavyTailDensity_pos (exp_one_lt_quantile_heavyTailMeasure hp0 hp1)).ne'
  have hG_eq : G = gaussianReal m (Real.toNNReal v) :=
    gaussianApprox_def heavyTailDensity heavyTailMeasure n p
  let _ : IsProbabilityMeasure G := by rw [hG_eq]; infer_instance
  let g : ℕ → ℝ → ℝ := fun M x ↦ min ((x - m) ^ 2) (M : ℝ) / (4 * v)
  have hg_cont : ∀ M, Continuous (g M) := fun M ↦
    (((continuous_id.sub continuous_const).pow 2).min continuous_const).div_const (4 * v)
  have hg_nn : ∀ M x, 0 ≤ g M x := fun M x ↦
    div_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg M)) (by positivity)
  have hg_le_M : ∀ M x, g M x ≤ (M : ℝ) / (4 * v) := fun M x ↦
    div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have hdv : ∀ M : ℕ, ENNReal.ofReal (∫ x, g M x ∂P) ≤
      klDiv P G + ENNReal.ofReal (Real.log (Real.sqrt 2)) := fun M ↦ by
    have hg_int_P : Integrable (g M) P :=
      Integrable.of_bound (hg_cont M).aestronglyMeasurable ((M : ℝ) / (4 * v))
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hg_nn M x)]; exact hg_le_M M x)
    have hexp_int_G : Integrable (fun x ↦ Real.exp (g M x)) G :=
      Integrable.of_bound (Real.continuous_exp.comp (hg_cont M)).aestronglyMeasurable
        (Real.exp ((M : ℝ) / (4 * v))) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (hg_le_M M x))
    have hexp_ge_one : 1 ≤ ∫ x, Real.exp (g M x) ∂G := by
      calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂G := by simp
        _ ≤ ∫ x, Real.exp (g M x) ∂G :=
          integral_mono (integrable_const 1) hexp_int_G fun x ↦ Real.one_le_exp (hg_nn M x)
    have hlog_le : Real.log (∫ x, Real.exp (g M x) ∂G) ≤ Real.log (Real.sqrt 2) :=
      Real.log_le_log (zero_lt_one.trans_le hexp_ge_one)
        (hG_eq ▸ integral_exp_min_sub_sq_le m hv_pos M)
    have hkl := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_int_P hexp_int_G
    calc ENNReal.ofReal (∫ x, g M x ∂P)
        = ENNReal.ofReal ((∫ x, g M x ∂P - Real.log (Real.sqrt 2)) + Real.log (Real.sqrt 2)) := by
          ring_nf
      _ ≤ ENNReal.ofReal (∫ x, g M x ∂P - Real.log (Real.sqrt 2)) +
            ENNReal.ofReal (Real.log (Real.sqrt 2)) := ENNReal.ofReal_add_le
      _ ≤ ENNReal.ofReal (∫ x, g M x ∂P - Real.log (∫ x, Real.exp (g M x) ∂G)) +
            ENNReal.ofReal (Real.log (Real.sqrt 2)) := by gcongr
      _ ≤ klDiv P G + ENNReal.ofReal (Real.log (Real.sqrt 2)) := by gcongr
  have hsup_eq_top : ⨆ M : ℕ, ENNReal.ofReal (∫ x, g M x ∂P) = ⊤ := by
    let F : ℕ → ℝ → ℝ≥0∞ := fun M u ↦ ENNReal.ofReal (g M (heavyTailMeasure.quantile u))
    have hF_meas : ∀ M, Measurable (F M) := fun M ↦
      ENNReal.measurable_ofReal.comp ((hg_cont M).measurable.comp
        heavyTailMeasure.measurable_quantile)
    have hF_mono : Monotone F := fun _ _ hM u ↦ by dsimp [F, g]; gcongr
    have hF_sup : ∀ u, (⨆ M : ℕ, F M u) =
        ENNReal.ofReal ((4 * v)⁻¹ * (heavyTailMeasure.quantile u - m) ^ 2) := fun u ↦ by
      refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_) ?_
      · rw [← div_eq_inv_mul]; exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      · refine le_iSup_of_le (Nat.ceil ((heavyTailMeasure.quantile u - m) ^ 2)) ?_
        dsimp [F, g]; rw [min_eq_left (Nat.le_ceil _), div_eq_inv_mul]
    have hstep : ∀ M : ℕ, ENNReal.ofReal (∫ x, g M x ∂P) = ∫⁻ u, F M u ∂β := fun M ↦ by
      rw [integral_map heavyTailMeasure.measurable_quantile.aemeasurable
        (hg_cont M).aestronglyMeasurable, ← ofReal_integral_eq_lintegral_ofReal _
          (ae_of_all _ fun u ↦ hg_nn M _)]
      refine Integrable.of_bound ((hg_cont M).measurable.comp
        heavyTailMeasure.measurable_quantile).aestronglyMeasurable ((M : ℝ) / (4 * v))
        (Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg (hg_nn M _)]; exact hg_le_M M _)
    simp_rw [hstep]; rw [← lintegral_iSup hF_meas hF_mono]
    simp_rw [hF_sup, ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity : 0 ≤ 4 * v))]
    rw [lintegral_const_mul _ (by fun_prop)]; dsimp only [m]
    rw [gaussianApproxMean_def heavyTailMeasure p,
      lintegral_quantile_sub_sq_heavyTailMeasure_eq_top hk hkn p,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr (by positivity))).ne']
  have hle_top : ⊤ ≤ klDiv P G + ENNReal.ofReal (Real.log (Real.sqrt 2)) :=
    hsup_eq_top ▸ iSup_le hdv
  by_contra hne
  exact (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hne, ENNReal.ofReal_lt_top⟩).not_ge hle_top

/-- i.i.d. order-statistic form of `klDiv_heavyTailMeasure_orderStat_eq_top`: for `n` i.i.d.
random variables with law `heavyTailMeasure`, `D(X_{(k)} ‖ G_{n,p}) = ∞`. -/
theorem klDiv_iIndepFun_orderStatistic_heavyTailMeasure_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) heavyTailMeasure P)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klDiv (P.map (fun ω ↦ orderStatistic ⟨k - 1, by omega⟩ (fun i ↦ X i ω)))
      (gaussianApprox heavyTailDensity heavyTailMeasure n p) = ⊤ := by
  let _ : IsProbabilityMeasure heavyTailMeasure := isProbabilityMeasure_heavyTailMeasure
  have hlaw_os := TauCeti.Probability.hasLaw_orderStatistic_iid_map_betaMeasure_quantile
    hindep hlaw ⟨k - 1, by omega⟩
  have hk1 : ((⟨k - 1, by omega⟩ : Fin n) : ℝ) + 1 = (k : ℝ) := by
    have : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel hk
    exact_mod_cast this
  have hnk : (n : ℝ) - ((⟨k - 1, by omega⟩ : Fin n) : ℝ) = ((n + 1 - k : ℕ) : ℝ) := by
    rw [Fin.val_mk, Nat.cast_sub hk, Nat.cast_one, Nat.cast_sub (hkn.trans (Nat.le_succ n))]
    push_cast; ring
  rw [hlaw_os.map_eq, hk1, hnk]
  exact klDiv_heavyTailMeasure_orderStat_eq_top hn hk hkn hp0 hp1

end Papers.arxiv_2205_04621
