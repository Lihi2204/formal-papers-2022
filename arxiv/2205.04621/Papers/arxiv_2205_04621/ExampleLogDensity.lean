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

public import PaperLib.Analysis.SpecialFunctions.DigammaLogGap
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2205_04621.Defs

import PaperLib.Probability.Distributions.LogBeta
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2205_04621.QuantileCalculus
import Papers.arxiv_2205_04621.UniformEntropy
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Counterexample to Condition (1): `f₂(x) = 1 / (x * log² x)` (`eq:Den1`)

Formalizes Example 2 (`eq:Den1`, `ISIT_2021_Extended_v4.tex:532-547,1616-1643`): the probability
density $f_2(x) = 1 / (x \log^2 x)$ on $(0, e^{-1})$ satisfies Conditions (2) and (3) of Theorem 1
while violating Condition (1) (`‖f₂‖_m = ∞` for all `m ∈ (1, ∞]`), yet still achieves
$K_1 + K_2 + K_3 = \Theta(1 / n)$ along rational sequences $k = m a, n = m b$ ($0 < a < b$).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Nat NNReal Topology

namespace Papers.arxiv_2205_04621

/-! ### 1. Definition, CDF, Quantile, and Conditions (1)–(3) -/

/-- The density `f₂(x) = 1 / (x * (log x)^2)` supported on `(0, exp (-1))` (`eq:Den1`). -/
noncomputable def logDensityEx (x : ℝ) : ℝ :=
  if 0 < x ∧ x < Real.exp (-1) then 1 / (x * (Real.log x) ^ 2) else 0

/-- Definitional unfolding of `logDensityEx`. -/
theorem logDensityEx_def (x : ℝ) : logDensityEx x =
    if 0 < x ∧ x < Real.exp (-1) then 1 / (x * (Real.log x) ^ 2) else 0 := by
  unfold logDensityEx; rfl

/-- Value of `logDensityEx` inside `(0, exp (-1))`. -/
@[simp] theorem logDensityEx_of_mem {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.exp (-1)) :
    logDensityEx x = 1 / (x * (Real.log x) ^ 2) := by
  rw [logDensityEx_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx0, hx1⟩ h]

/-- Value of `logDensityEx` outside `(0, exp (-1))`. -/
@[simp] theorem logDensityEx_of_notMem {x : ℝ} (hx : ¬ (0 < x ∧ x < Real.exp (-1))) :
    logDensityEx x = 0 := by rw [logDensityEx_def, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Nonnegativity of `logDensityEx`. -/
theorem logDensityEx_nonneg (x : ℝ) : 0 ≤ logDensityEx x := by
  rw [logDensityEx_def]; split_ifs with hx
  exacts [div_nonneg zero_le_one (mul_nonneg hx.1.le (sq_nonneg _)), le_rfl]

/-- Measurability of `logDensityEx`. -/
theorem measurable_logDensityEx : Measurable logDensityEx :=
  (show logDensityEx = (Ioo (0 : ℝ) (Real.exp (-1))).indicator
      fun x : ℝ ↦ 1 / (x * (Real.log x) ^ 2) by
    ext x; by_cases hx : 0 < x ∧ x < Real.exp (-1) <;> simp [hx]).symm ▸
    (measurable_const.div (measurable_id.mul (Real.measurable_log.pow_const 2))).indicator
      measurableSet_Ioo

/-- The probability measure associated with `logDensityEx`. -/
noncomputable def logDensityExMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (logDensityEx x))

/-- Definitional unfolding of `logDensityExMeasure`. -/
theorem logDensityExMeasure_def : logDensityExMeasure =
    volume.withDensity (fun x ↦ ENNReal.ofReal (logDensityEx x)) := by
  unfold logDensityExMeasure; rfl

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)

private lemma neg_inv_lt_neg_one {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : -u⁻¹ < -1 := by
  linarith [(one_lt_inv₀ hu0).mpr hu1]

private lemma logDensityExMeasure_Ioc_compl_eq_zero :
    logDensityExMeasure (Ioc (0 : ℝ) (Real.exp (-1)))ᶜ = 0 := by
  rw [logDensityExMeasure_def, withDensity_apply _ measurableSet_Ioc.compl]
  exact setLIntegral_eq_zero measurableSet_Ioc.compl fun _ hx ↦ by
    simp [logDensityEx_of_notMem (fun h ↦ hx ⟨h.1, h.2.le⟩)]

private theorem logDensityExMeasure_Ioc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b ≤ Real.exp (-1)) :
    logDensityExMeasure (Ioc a b) = ENNReal.ofReal (-1 / Real.log b - (-1 / Real.log a)) := by
  have hlog {t : ℝ} (ht : t ∈ Icc a b) : Real.log t < 0 :=
    Real.log_neg (lt_of_lt_of_le ha ht.1) ((ht.2.trans hb).trans_lt exp_neg_one_lt_one)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.mul ((Real.continuousOn_log.mono fun _
      (hx : _ ∈ Icc a b) hx0 ↦ (lt_of_lt_of_le ha hx.1).ne' hx0).pow 2))
      fun _ ht ↦ mul_ne_zero (lt_of_lt_of_le ha ht.1).ne' (pow_ne_zero 2 (hlog ht).ne)
  have hderiv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x : ℝ ↦ -1 / Real.log x) (1 / (t * (Real.log t) ^ 2)) t := by
    rw [uIcc_of_le hab] at ht
    have ht0 := (lt_of_lt_of_le ha ht.1).ne'; have hl0 := (hlog ht).ne
    exact (((Real.hasDerivAt_log ht0).inv hl0).neg.congr_of_eventuallyEq (Eventually.of_forall
      fun _ ↦ by simp [div_eq_mul_inv])).congr_deriv (by field_simp [ht0, hl0])
  have hae : EqOn logDensityEx (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) (Ioo a b) :=
    fun _ ht ↦ logDensityEx_of_mem (lt_trans ha ht.1) (lt_of_lt_of_le ht.2 hb)
  have hint : IntegrableOn logDensityEx (Ioc a b) volume := ((hcont.integrableOn_Icc.mono_set
    Ioo_subset_Icc_self).congr_fun (fun _ ht ↦ (hae ht).symm) measurableSet_Ioo).congr_set_ae
    Ioo_ae_eq_Ioc.symm
  rw [logDensityExMeasure_def, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ logDensityEx_nonneg),
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hae,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (uIcc_of_le hab ▸ hcont).intervalIntegrable]

/-- `logDensityExMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_logDensityExMeasure : IsProbabilityMeasure logDensityExMeasure := by
  refine ⟨?_⟩
  let s : ℕ → Set ℝ := fun N ↦ Ioc (Real.exp (-((N + 1 : ℕ) : ℝ))) (Real.exp (-1))
  have hs_union : (⋃ N : ℕ, s N) = Ioc (0 : ℝ) (Real.exp (-1)) := by
    ext x; refine ⟨fun h ↦ let ⟨_, h⟩ := mem_iUnion.mp h; ⟨lt_trans (Real.exp_pos _) h.1, h.2⟩,
      fun ⟨hx0, hx1⟩ ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log x)
    exact mem_iUnion.mpr ⟨N, (Real.exp_lt_exp.mpr (by push_cast; linarith)).trans_eq
      (Real.exp_log hx0), hx1⟩
  have hmeas_s (N : ℕ) :
      logDensityExMeasure (s N) = ENNReal.ofReal (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    rw [logDensityExMeasure_Ioc (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) le_rfl]
    congr 1; simp only [Real.log_exp]; field_simp
  have htend_s : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - 1 / ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 (logDensityExMeasure (Ioc (0 : ℝ) (Real.exp (-1))))) := by
    simp_rw [← hmeas_s]
    exact hs_union ▸ tendsto_measure_iUnion_atTop (μ := logDensityExMeasure) (s := s)
      fun _ _ hmn _ hx ↦ ⟨lt_of_le_of_lt (Real.exp_le_exp.mpr (by gcongr)) hx.1, hx.2⟩
  have htend_rhs : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (1 - 1 / ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    simpa only [ENNReal.ofReal_one, sub_zero, one_div, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 1))))
  rw [← union_compl_self (Ioc (0 : ℝ) (Real.exp (-1))),
    measure_union disjoint_compl_right measurableSet_Ioc.compl,
    tendsto_nhds_unique htend_s htend_rhs, logDensityExMeasure_Ioc_compl_eq_zero, add_zero]

private theorem ae_mem_Ioo_logDensityExMeasure :
    ∀ᵐ x ∂logDensityExMeasure, x ∈ Ioo (0 : ℝ) (Real.exp (-1)) :=
  ae_iff.mpr (measure_mono_null (fun x hx ↦ by_cases (fun (h : x = Real.exp (-1)) ↦ Or.inr h)
      fun h ↦ Or.inl fun hm ↦ hx ⟨hm.1, lt_of_le_of_ne hm.2 h⟩)
    (measure_union_null logDensityExMeasure_Ioc_compl_eq_zero
      ((logDensityExMeasure_def ▸ withDensity_absolutelyContinuous _ _) Real.volume_singleton)))

/-- Exact CDF of `logDensityExMeasure`: `0` on `x ≤ 0`, `-1 / log x` on `(0, exp (-1))`, and `1`
on `exp (-1) ≤ x`. -/
theorem cdf_logDensityExMeasure_eq (x : ℝ) : cdf logDensityExMeasure x =
    if x ≤ 0 then 0 else if x < Real.exp (-1) then -1 / Real.log x else 1 := by
  have := isProbabilityMeasure_logDensityExMeasure
  split_ifs with hx0 hx1
  · exact Measure.cdf_eq_zero_of_ae_lt _
      (ae_mem_Ioo_logDensityExMeasure.mono fun _ hy ↦ hx0.trans_lt hy.1)
  · have hpos := lt_of_not_ge hx0
    have hlog_lt : Real.log x < -1 := by simpa using Real.log_lt_log hpos hx1
    have hinv_le : (-Real.log x)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
    have hreal : logDensityExMeasure.real (Ioc x (Real.exp (-1))) = 1 + 1 / Real.log x := by
      have hpos_val : 0 ≤ 1 + 1 / Real.log x := by
        rw [show (1 : ℝ) / Real.log x = -(-Real.log x)⁻¹ by ring]
        linarith
      rw [Measure.real, logDensityExMeasure_Ioc hpos hx1.le le_rfl, Real.log_exp,
        show -1 / -1 - -1 / Real.log x = 1 + 1 / Real.log x by ring,
        ENNReal.toReal_ofReal hpos_val]
    have hsub := Measure.measureReal_Ioc_eq_cdf_sub logDensityExMeasure hx1.le
    rw [Measure.cdf_eq_one_of_ae_le _ (ae_mem_Ioo_logDensityExMeasure.mono fun _ hy ↦ hy.2.le),
      hreal] at hsub; rw [neg_div]; linarith
  · exact Measure.cdf_eq_one_of_ae_le _
      (ae_mem_Ioo_logDensityExMeasure.mono fun _ hy ↦ hy.2.le.trans (not_lt.mp hx1))

/-- Quantile function of `logDensityExMeasure` on `(0, 1)`: `F⁻¹(u) = exp (-u⁻¹)`. -/
theorem quantile_logDensityExMeasure {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logDensityExMeasure.quantile u = Real.exp (-u⁻¹) := by
  have := isProbabilityMeasure_logDensityExMeasure
  have hcdf {z : ℝ} (hz0 : 0 < z) (hz1 : z < Real.exp (-1)) :
      cdf logDensityExMeasure z = -1 / Real.log z := by
    rw [cdf_logDensityExMeasure_eq]; split_ifs <;> linarith
  have hmono : StrictMonoOn (cdf logDensityExMeasure) (cdf logDensityExMeasure ⁻¹' Ioo 0 1) := by
    intro x hx y hy hxy
    have hmem {z : ℝ} (hz : z ∈ cdf logDensityExMeasure ⁻¹' Ioo 0 1) :
        0 < z ∧ z < Real.exp (-1) := by
      rw [mem_preimage, cdf_logDensityExMeasure_eq] at hz
      split_ifs at hz with h0 h1 <;> first | linarith [hz.1, hz.2] | exact ⟨lt_of_not_ge h0, h1⟩
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := And.intro (hmem hx) (hmem hy)
    rw [hcdf hx0 hx1, hcdf hy0 hy1, show -1 / Real.log x = 1 / (-Real.log x) by ring,
      show -1 / Real.log y = 1 / (-Real.log y) by ring]
    exact one_div_lt_one_div_of_lt
      (by linarith [Real.log_neg hy0 (hy1.trans exp_neg_one_lt_one)])
      (by linarith [Real.log_lt_log hx0 hxy])
  refine Measure.quantile_eq_of_cdf_eq logDensityExMeasure hmono ?_ ⟨hu0, hu1⟩
  rw [hcdf (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_inv_lt_neg_one hu0 hu1)), Real.log_exp]
  field_simp [hu0.ne']

/-- Evaluation of `logDensityEx` at the quantile `u ∈ (0, 1)`: `f₂(F⁻¹(u)) = u² * exp(u⁻¹)`. -/
theorem logDensityEx_comp_quantile {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    logDensityEx (logDensityExMeasure.quantile u) = u ^ 2 * Real.exp (u⁻¹) := by
  rw [quantile_logDensityExMeasure hu0 hu1,
    logDensityEx_of_mem (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_inv_lt_neg_one hu0 hu1)),
    Real.log_exp, Real.exp_neg, neg_sq, inv_pow, one_div, mul_inv, inv_inv, inv_inv]; ring

private theorem hasDerivAt_logDensityEx_of_mem {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < Real.exp (-1)) :
    HasDerivAt logDensityEx (-(Real.log x + 2) / (x ^ 2 * (Real.log x) ^ 3)) x := by
  have hlog_ne : Real.log x ≠ 0 := (Real.log_neg hx0 (hx1.trans exp_neg_one_lt_one)).ne
  exact ((((hasDerivAt_id' x).mul ((Real.hasDerivAt_log hx0.ne').fun_pow 2)).inv
    (mul_ne_zero hx0.ne' (pow_ne_zero 2 hlog_ne))).congr_deriv (by
      simp only [Pi.mul_apply]; field_simp [hx0.ne', hlog_ne]; ring)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx0, hx1⟩) fun _ hy ↦ by
      simp only [Pi.inv_apply, Pi.mul_apply]; rw [logDensityEx_of_mem hy.1 hy.2, one_div])

/-- Condition (2) holds for `logDensityExMeasure` and `logDensityEx` at every `p ∈ (0, 1)`. -/
theorem hasRegularQuantileDensity_logDensityExMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasRegularQuantileDensity logDensityExMeasure logDensityEx p := by
  refine ⟨isProbabilityMeasure_logDensityExMeasure, logDensityEx_nonneg, logDensityExMeasure_def,
    by rw [logDensityEx_comp_quantile hp0 hp1]; positivity, ?_, ?_⟩
  · refine ⟨Ioo 0 (Real.exp (-1)), isOpen_Ioo.mem_nhds ?_, fun x hx ↦
      (hasDerivAt_logDensityEx_of_mem hx.1 hx.2).differentiableAt⟩
    rw [quantile_logDensityExMeasure hp0 hp1]
    exact ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (neg_inv_lt_neg_one hp0 hp1)⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ t ^ 2 * (2 * t - 1) * Real.exp (2 * t⁻¹)) p :=
      ((continuousAt_id.pow 2).mul ((continuousAt_const.mul continuousAt_id).sub
        continuousAt_const)).mul (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_inv₀ hp0.ne')))
    refine hcont.congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hp0, hp1⟩) fun t ht ↦ ?_)
    dsimp only; rw [quantile_logDensityExMeasure ht.1 ht.2, (hasDerivAt_logDensityEx_of_mem
      (Real.exp_pos _) (Real.exp_lt_exp.mpr (neg_inv_lt_neg_one ht.1 ht.2))).deriv, Real.log_exp,
      show (Real.exp (-t⁻¹)) ^ 2 = (Real.exp (2 * t⁻¹))⁻¹ by
        rw [Real.exp_neg, inv_pow, ← Real.exp_nat_mul]; ring_nf]
    field_simp [ht.1.ne', (Real.exp_pos (2 * t⁻¹)).ne']; ring

/-- Condition (3) holds for `logDensityExMeasure` for every `r > 0`. -/
theorem integrable_abs_rpow_logDensityExMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ ↦ |x| ^ r) logDensityExMeasure := by
  have := isProbabilityMeasure_logDensityExMeasure
  refine Integrable.of_bound
    ((continuous_abs.rpow_const fun _ ↦ Or.inr hr.le).aestronglyMeasurable) 1 ?_
  filter_upwards [ae_mem_Ioo_logDensityExMeasure] with x hx
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos hx.1]
  exact Real.rpow_le_one hx.1.le (hx.2.le.trans exp_neg_one_lt_one.le) hr.le

/-- Condition (1) fails for every finite `m > 1`: `logDensityEx ∉ Lᵐ(volume)`. -/
theorem not_memLp_logDensityEx {m : ℝ} (hm : 1 < m) :
    ¬ MemLp logDensityEx (ENNReal.ofReal m) volume := by
  intro hmem; have hm_pos : 0 < m := by linarith
  have hint := hmem.integrable_norm_rpow (by simp [hm_pos]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hm_pos.le] at hint
  set α : ℝ := (m - 1) / (2 * m); have hα : 0 < α := by positivity
  have hinv_int : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 (Real.exp (-1))) volume := by
    refine ((hint.integrableOn (s := Ioo 0 (Real.exp (-1)))).const_mul
      (α ^ (-(2 * m)))).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hlog_neg := Real.log_neg hx.1 (hx.2.trans exp_neg_one_lt_one)
    have hrpow2m : (α * (-Real.log x)) ^ (2 * m) ≤ x ^ (-(m - 1)) := by
      have hexp : α * (-Real.log x) ≤ x ^ (-α) := by
        rw [Real.rpow_def_of_pos hx.1, show Real.log x * -α = α * (-Real.log x) by ring]
        linarith [Real.add_one_le_exp (α * (-Real.log x))]
      exact (Real.rpow_le_rpow (mul_nonneg hα.le (neg_nonneg.mpr hlog_neg.le)) hexp
        (by positivity : 0 ≤ 2 * m)).trans_eq (by
          rw [← Real.rpow_mul hx.1.le, show -α * (2 * m) = -(m - 1) by
            dsimp [α]; field_simp [hm_pos.ne']])
    have hden_pos : 0 < x * (Real.log x) ^ 2 := mul_pos hx.1 (sq_pos_of_neg hlog_neg)
    have hle : α ^ (2 * m) * (x * (Real.log x) ^ 2) ^ m ≤ x := by
      rw [Real.mul_rpow hx.1.le (sq_nonneg _), show (Real.log x) ^ 2 = (-Real.log x) ^ (2 : ℝ) by
        rw [← neg_sq (Real.log x), ← Real.rpow_natCast]; norm_num,
        ← Real.rpow_mul (neg_pos.mpr hlog_neg).le, mul_left_comm,
        ← Real.mul_rpow hα.le (neg_pos.mpr hlog_neg).le]
      exact (mul_le_mul_of_nonneg_left hrpow2m (Real.rpow_nonneg hx.1.le _)).trans_eq
        (by rw [← Real.rpow_add hx.1, show m + -(m - 1) = (1 : ℝ) by ring, Real.rpow_one])
    have hinv_le := inv_anti₀ (mul_pos (Real.rpow_pos_of_pos hα _)
      (Real.rpow_pos_of_pos hden_pos _)) hle
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le),
      Real.norm_of_nonneg (logDensityEx_nonneg x), logDensityEx_of_mem hx.1 hx.2,
      one_div, Real.inv_rpow hden_pos.le]
    rw [mul_inv, ← Real.rpow_neg hα.le] at hinv_le
    exact hinv_le
  have hinterval := (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.exp_pos _).le).mpr
    (hinv_int.congr_set_ae Ioo_ae_eq_Ioc.symm)
  rw [intervalIntegrable_inv_iff] at hinterval
  exact hinterval.elim (fun h ↦ (Real.exp_pos (-1)).ne' h.symm) fun h ↦ h left_mem_uIcc

private lemma div_pow_le_exp {y : ℝ} (hy : 0 ≤ y) (m : ℕ) (hm : 0 < m) :
    (y / (m : ℝ)) ^ m ≤ Real.exp y := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ y / (m : ℝ))
    (by linarith [Real.add_one_le_exp (y / (m : ℝ))] : y / (m : ℝ) ≤ Real.exp (y / (m : ℝ))) m
  rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at h

/-- Condition (1) also fails at the endpoint `m = ⊤`: `logDensityEx ∉ L^∞(volume)`. -/
theorem not_memLp_top_logDensityEx : ¬ MemLp logDensityEx ⊤ volume := by
  intro hmem; have htop := eLpNormEssSup_le_eLpNorm_top.trans_lt hmem.eLpNorm_lt_top
  set C : ℝ := (eLpNormEssSup logDensityEx volume).toReal
  have hae : ∀ᵐ x ∂volume, logDensityEx x ≤ C := by
    filter_upwards [ae_le_eLpNormEssSup (f := logDensityEx) (μ := volume)] with x hx
    simpa [Real.eNorm_of_nonneg (logDensityEx_nonneg x),
      ENNReal.toReal_ofReal (logDensityEx_nonneg x)] using ENNReal.toReal_mono htop.ne hx
  let k : ℕ := Nat.ceil (108 * C) + 1
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  let S : Set ℝ := Ioo (Real.exp (-((k : ℝ) + 1))) (Real.exp (-(k : ℝ)))
  have hS_val (x : ℝ) (hx : x ∈ S) :
      Real.exp (k : ℝ) / ((k : ℝ) + 1) ^ 2 < logDensityEx x := by
    have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx.1
    have hlog1 : -((k : ℝ) + 1) < Real.log x := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hx.1
    have hlog2 : Real.log x < -(k : ℝ) := by simpa [Real.log_exp] using Real.log_lt_log hx0 hx.2
    rw [logDensityEx_of_mem hx0 (hx.2.trans_le (Real.exp_le_exp.mpr (by linarith))), one_div,
      show Real.exp (k : ℝ) / ((k : ℝ) + 1) ^ 2 =
        (Real.exp (-(k : ℝ)) * ((k : ℝ) + 1) ^ 2)⁻¹ by
        rw [Real.exp_neg, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]]
    exact inv_strictAnti₀ (mul_pos hx0 (sq_pos_of_neg (by linarith)))
      (mul_lt_mul hx.2 (by nlinarith) (sq_pos_of_neg (by linarith)) (Real.exp_pos _).le)
  have hC_ge : Real.exp (k : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ C := by
    by_contra hnot; push Not at hnot
    exact (Real.volume_Ioo.symm ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr
      (Real.exp_lt_exp.mpr (by linarith)))).ne' (measure_mono_null (fun x hx ↦
        not_le.mpr (hnot.trans (hS_val x hx))) (ae_iff.mp hae))
  have hdiv : (k : ℝ) / 108 ≤ Real.exp (k : ℝ) / ((k : ℝ) + 1) ^ 2 :=
    (show (k : ℝ) / 108 = ((k : ℝ) / 3) ^ 3 / (2 * (k : ℝ)) ^ 2 by
      field_simp [(by positivity : (0 : ℝ) < k).ne']; ring) ▸ div_le_div₀ (by positivity)
      (by simpa using div_pow_le_exp (by positivity : 0 ≤ (k : ℝ)) 3 (by decide))
      (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hk_gt : 108 * C < (k : ℝ) := by dsimp [k]; push_cast; linarith [Nat.le_ceil (108 * C)]
  linarith [hdiv.trans hC_ge]

/-! ### 2. Exact `K₃`, `O(1 / x²)` Digamma Bound, and L1640 Asymptotic -/

private lemma rat_p_mem {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    0 < (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) < 1 :=
  ⟨div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr (lt_trans ha hab)),
    (div_lt_one (Nat.cast_pos.mpr (lt_trans ha hab))).mpr (Nat.cast_lt.mpr hab)⟩

private lemma mul_rat_eq {a b : ℕ} (hb : 0 < b) (m : ℕ) :
    ((m * a : ℕ) : ℝ) = ((a : ℝ) / (b : ℝ)) * ((m * b : ℕ) : ℝ) := by
  push_cast; field_simp [(Nat.cast_pos.mpr hb).ne']

private lemma beta_nk_pos {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (0 : ℝ) < (k : ℝ) ∧ (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) :=
  ⟨Nat.cast_pos.mpr hk, Nat.cast_pos.mpr (by omega)⟩

private lemma beta_nk_sum {n k : ℕ} (hkn : k ≤ n) :
    (k : ℝ) + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 := by
  rw [Nat.cast_sub (by omega : k ≤ n + 1)]; push_cast; ring

private lemma isProb_beta_nk {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsProbabilityMeasure (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) :=
  isProbabilityMeasureBeta (beta_nk_pos hk hkn).1 (beta_nk_pos hk hkn).2

private lemma integrable_inv_betaMeasure {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    Integrable (fun u : ℝ ↦ u⁻¹) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  obtain ⟨hk_pos, hnk_pos⟩ := beta_nk_pos (by omega : 1 ≤ k) hkn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine ((integrable_rpow_mul_one_sub_rpow_betaMeasure_iff hk_pos hnk_pos (q := -1)
    (s := 0)).mpr ⟨by linarith, by linarith⟩).congr ((ae_mem_Ioo_betaMeasure _ _).mono
    fun _ _ ↦ by dsimp only; rw [Real.rpow_zero, mul_one, Real.rpow_neg_one])

private lemma log_logDensityEx_quantile_div {u c : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (hc : 0 < c) :
    Real.log (logDensityEx (logDensityExMeasure.quantile u) / c) =
      2 * Real.log u + u⁻¹ - Real.log c := by
  rw [logDensityEx_comp_quantile hu0 hu1,
    Real.log_div (mul_ne_zero (pow_ne_zero 2 hu0.ne') (Real.exp_pos _).ne') hc.ne',
    Real.log_mul (pow_pos hu0 2).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
  push_cast; ring

/-- Integrability of `log (f₂(F⁻¹(u)) / f₂(F⁻¹(p)))` under `Beta(k, n + 1 - k)` (`2 ≤ k ≤ n`). -/
theorem integrable_log_density_quantile_logDensityEx {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (p : ℝ) :
    Integrable (fun u ↦ Real.log (logDensityEx (logDensityExMeasure.quantile u) /
        logDensityEx (logDensityExMeasure.quantile p)))
      (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  set c : ℝ := logDensityEx (logDensityExMeasure.quantile p)
  rcases eq_or_lt_of_le (logDensityEx_nonneg (logDensityExMeasure.quantile p)) with hc0 | hc_pos
  · exact (show (fun u ↦ Real.log (logDensityEx (logDensityExMeasure.quantile u) / c)) =
      fun _ ↦ 0 by ext u; dsimp [c]; rw [← hc0, div_zero, Real.log_zero]) ▸ integrable_zero _ _ _
  · obtain ⟨hk_pos, hnk_pos⟩ := beta_nk_pos (by omega : 1 ≤ k) hkn
    have := isProb_beta_nk (by omega) hkn
    have hlog := integrable_of_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_log_betaMeasure hk_pos hnk_pos)
    refine (((hlog.const_mul 2).add (integrable_inv_betaMeasure hk hkn)).sub
      (integrable_const (Real.log c))).congr ((ae_mem_Ioo_betaMeasure _ _).mono fun u hu ↦ ?_)
    simpa [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, sub_eq_add_neg, add_assoc] using
      (log_logDensityEx_quantile_div hu.1 hu.2 hc_pos).symm

/-- Exact closed-form expression for `klGapK3` of `logDensityExMeasure`
(`ISIT_2021_Extended_v4.tex:1635`): `K₃ = 2 (ψ(k) - ψ(n + 1)) + n / (k - 1) - 2 log p - 1 / p`. -/
theorem klGapK3_logDensityEx_eq {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    klGapK3 logDensityExMeasure logDensityEx n k p =
      2 * (Real.digamma (k : ℝ) - Real.digamma ((n : ℝ) + 1)) +
        (n : ℝ) / ((k : ℝ) - 1) - 2 * Real.log p - 1 / p := by
  obtain ⟨hk_pos, hnk_pos⟩ := beta_nk_pos (by omega : 1 ≤ k) hkn
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsum := beta_nk_sum hkn; let ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have := isProb_beta_nk (by omega) hkn
  have hlog := integrable_of_mem_interior_integrableExpSet
    (zero_mem_interior_integrableExpSet_log_betaMeasure hk_pos hnk_pos)
  have hinv_eq : ∫ u : ℝ, u⁻¹ ∂ν = (n : ℝ) / ((k : ℝ) - 1) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    rw [show (fun u : ℝ ↦ u⁻¹) = fun u ↦ u ^ (-1 : ℝ) * (1 - u) ^ (0 : ℝ) by
        ext u; rw [Real.rpow_zero, mul_one, Real.rpow_neg_one],
      integral_rpow_mul_one_sub_rpow_betaMeasure hk_pos hnk_pos (by linarith) (by linarith),
      beta, beta, show (k : ℝ) + -1 = (k : ℝ) - 1 by ring, add_zero,
      show (k : ℝ) - 1 + ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) by linarith, hsum,
      show Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) by
        simpa [sub_add_cancel] using Real.Gamma_add_one hkm1.ne', Real.Gamma_add_one hn_pos.ne']
    field_simp [hkm1.ne', hn_pos.ne', (Real.Gamma_pos_of_pos hn_pos).ne',
      (Real.Gamma_pos_of_pos hkm1).ne', (Real.Gamma_pos_of_pos hnk_pos).ne']
  have hc_pos : 0 < logDensityEx (logDensityExMeasure.quantile p) := by
    rw [logDensityEx_comp_quantile hp0 hp1]; positivity
  have hae : (fun u : ℝ ↦ Real.log (logDensityEx (logDensityExMeasure.quantile u) /
        logDensityEx (logDensityExMeasure.quantile p)))
      =ᵐ[ν] fun u : ℝ ↦ 2 * Real.log u + u⁻¹ - (2 * Real.log p + 1 / p) := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    rw [log_logDensityEx_quantile_div hu.1 hu.2 hc_pos, logDensityEx_comp_quantile hp0 hp1,
      Real.log_mul (pow_pos hp0 2).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp, one_div]
    push_cast; ring
  have hadd := integral_add (hlog.const_mul 2) (integrable_inv_betaMeasure hk hkn)
  have hsub := integral_sub ((hlog.const_mul 2).add (integrable_inv_betaMeasure hk hkn))
    (integrable_const (2 * Real.log p + 1 / p))
  have hlog_int := integral_log_betaMeasure hk_pos hnk_pos; rw [hsum] at hlog_int
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul]
    at hadd hsub
  rw [klGapK3_def, integral_congr_ae hae]
  change ∫ u : ℝ, (2 * Real.log u + u⁻¹ - (2 * Real.log p + 1 / p)) ∂ν = _
  linarith only [hadd, hsub, hinv_eq, hlog_int]

private theorem abs_digamma_sub_log_add_half_inv_le {x : ℝ} (hx : 2 ≤ x) :
    |Real.digamma x - (Real.log x - 1 / (2 * x))| ≤ 8 / x ^ 2 := by
  let g : ℝ → ℝ := fun y ↦ Real.digammaLogGap y - 1 / (2 * y)
  have hstep (y : ℝ) (hy : 2 ≤ y) : |g y - g (y + 1)| ≤ 2 / (y - 1) ^ 2 - 2 / y ^ 2 := by
    have hy0 : 0 < y := by linarith
    have hy1 : 0 < y - 1 := by linarith
    have hlt : |-(1 / y)| < 1 := by
      rw [abs_neg, abs_of_pos (by positivity), one_div]; exact inv_lt_one_of_one_lt₀ (by linarith)
    have hrem := Real.abs_log_sub_add_sum_range_le hlt 2
    have heq : ∑ i ∈ Finset.range 2, (-(1 / y)) ^ (i + 1) / ((i : ℝ) + 1) +
        Real.log (1 - -(1 / y)) = -(1 / y) + (1 / y) ^ 2 / 2 + Real.log (1 + 1 / y) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [heq, abs_neg, abs_of_pos (one_div_pos.mpr hy0)] at hrem
    have hlog_bd : |-(1 / y) + (1 / y) ^ 2 / 2 + Real.log (1 + 1 / y)| ≤ 2 / y ^ 3 := by
      have h1y : 0 < 1 - 1 / y := by rw [sub_pos, div_lt_one hy0]; linarith
      refine hrem.trans ?_
      rw [show (1 / y) ^ (2 + 1) = 1 / y ^ 3 by ring, div_div,
        div_le_div_iff₀ (mul_pos (pow_pos hy0 3) h1y) (by positivity)]
      nlinarith [show (1 - 1 / y) * y ^ 3 = y ^ 3 - y ^ 2 by field_simp [hy0.ne'],
        mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ y - 2)]
    have h2 : |1 / (2 * y ^ 2 * (y + 1))| ≤ 1 / (2 * y ^ 3) := by
      rw [abs_of_pos (by positivity)]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have htri : |g y - g (y + 1)| ≤ 5 / (2 * y ^ 3) := by
      rw [show g y - g (y + 1) = -(-(1 / y) + (1 / y) ^ 2 / 2 + Real.log (1 + 1 / y)) +
          1 / (2 * y ^ 2 * (y + 1)) by
        dsimp [g]; rw [Real.digammaLogGap_add_one hy0]
        field_simp [hy0.ne', (by linarith : y + 1 ≠ 0)]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      exact (add_le_add hlog_bd h2).trans_eq (by ring)
    refine htri.trans ?_
    rw [show 2 / (y - 1) ^ 2 - 2 / y ^ 2 = (4 * y - 2) / ((y - 1) ^ 2 * y ^ 2) by
      field_simp [hy1.ne', hy0.ne']; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : 5 * (y - 1) ^ 2 ≤ 2 * y * (4 * y - 2))
      (sq_nonneg y)]
  have hM (M : ℕ) : |g x - g (x + (M : ℝ))| ≤ 2 / (x - 1) ^ 2 := by
    have htel := (Finset.sum_range_sub' (fun j : ℕ ↦ g (x + (j : ℝ))) M).symm
    have htel2 := Finset.sum_range_sub' (fun j : ℕ ↦ 2 / (x - 1 + (j : ℝ)) ^ 2) M
    simp only [Nat.cast_zero, add_zero] at htel htel2
    refine (htel ▸ Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (by rw [htel2]; linarith [show 0 ≤ 2 / (x - 1 + (M : ℝ)) ^ 2 by positivity]))
    rw [show x - 1 + (j : ℝ) = (x + (j : ℝ)) - 1 by ring,
      show x - 1 + ((j + 1 : ℕ) : ℝ) = x + (j : ℝ) by push_cast; ring,
      show x + ((j + 1 : ℕ) : ℝ) = (x + (j : ℝ)) + 1 by push_cast; ring]
    exact hstep (x + (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have htend_g : Tendsto (fun M : ℕ ↦ |g x - g (x + (M : ℝ))|) atTop (𝓝 |g x|) := by
    have ht_xM := tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop
    have ht1 : Tendsto (fun M : ℕ ↦ g (x + (M : ℝ))) atTop (𝓝 0) := by
      simpa only [g, sub_zero, zero_mul, one_div, div_eq_mul_inv, mul_inv_rev, one_mul,
          Function.comp_apply] using (Real.tendsto_digammaLogGap_atTop.comp ht_xM).sub
        ((tendsto_inv_atTop_zero.comp ht_xM).div_const (2 : ℝ))
    simpa only [sub_zero, Function.comp_def] using
      continuous_abs.continuousAt.tendsto.comp ((tendsto_const_nhds (x := g x)).sub ht1)
  rw [show Real.digamma x - (Real.log x - 1 / (2 * x)) = -g x by
    dsimp [g]; rw [Real.digammaLogGap_def]; ring, abs_neg]
  exact (le_of_tendsto htend_g (Eventually.of_forall hM)).trans
    (by rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith)

/-- Asymptotics of `klGapK3` for `logDensityExMeasure` along rational sequences `n = m * b`,
`k = m * a` (`0 < a < b`): both the `ISIT_2021_Extended_v4.tex` line 1640 formula and the
simplified `-(p² + p - 1) / (p² * n)` form hold up to `O(1 / n²)`. -/
theorem klGapK3_logDensityEx_asymptotic_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦ let n : ℕ := m * b; let k : ℕ := m * a
        klGapK3 logDensityExMeasure logDensityEx n k p -
          ((n : ℝ) + 1 - p * (n : ℝ) - p ^ 2 * (n : ℝ) + p) /
            (p * (n : ℝ) * (p * (n : ℝ) - 1))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) ∧
    (fun m : ℕ ↦ klGapK3 logDensityExMeasure logDensityEx (m * b) (m * a) p -
        (-(p ^ 2 + p - 1) / p ^ 2) / ((m * b : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
  intro p; have hb : 0 < b := lt_trans ha hab
  obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  let d : ℝ → ℝ := fun x ↦ Real.digamma x - (Real.log x - 1 / (2 * x))
  have hL1640 : (fun m : ℕ ↦ let n : ℕ := m * b; let k : ℕ := m * a
      klGapK3 logDensityExMeasure logDensityEx n k p -
        ((n : ℝ) + 1 - p * (n : ℝ) - p ^ 2 * (n : ℝ) + p) /
          (p * (n : ℝ) * (p * (n : ℝ) - 1))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
    refine IsBigO.of_bound (16 * (1 / p ^ 2 + 1)) ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    set n : ℕ := m * b; set k : ℕ := m * a
    have hk2 : 2 ≤ k := Nat.mul_le_mul hm ha; have hkn : k ≤ n := Nat.mul_le_mul_left m hab.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkn_eq : (k : ℝ) = p * (n : ℝ) := mul_rat_eq hb m
    have hdiff_eq : klGapK3 logDensityExMeasure logDensityEx n k p -
        ((n : ℝ) + 1 - p * (n : ℝ) - p ^ 2 * (n : ℝ) + p) /
          (p * (n : ℝ) * (p * (n : ℝ) - 1)) = 2 * (d (k : ℝ) - d (n : ℝ)) := by
      have hdig : Real.digamma ((n : ℝ) + 1) = Real.digamma (n : ℝ) + 1 / (n : ℝ) :=
        Real.digamma_apply_add_one fun r _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) r]
      have hlog : Real.log p = Real.log (k : ℝ) - Real.log (n : ℝ) := by
        rw [hkn_eq, Real.log_mul hp0.ne' hn_pos.ne']; ring
      have hpn1 : p * (n : ℝ) - 1 ≠ 0 := by
        linarith [show (2 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk2]
      rw [klGapK3_logDensityEx_eq hk2 hkn hp0 hp1, hdig, hlog]
      dsimp [d]; rw [hkn_eq]; field_simp [hp0.ne', hn_pos.ne', hpn1]; ring
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), hdiff_eq, abs_mul,
      abs_of_pos zero_lt_two]
    refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      (abs_digamma_sub_log_add_half_inv_le (by exact_mod_cast hk2))
      (abs_digamma_sub_log_add_half_inv_le (by exact_mod_cast hk2.trans hkn))))
      zero_le_two).trans_eq ?_
    rw [hkn_eq]; field_simp [hp0.ne', hn_pos.ne']; ring
  have hdiff_tail : (fun m : ℕ ↦
      (((m * b : ℕ) : ℝ) + 1 - p * ((m * b : ℕ) : ℝ) - p ^ 2 * ((m * b : ℕ) : ℝ) + p) /
        (p * ((m * b : ℕ) : ℝ) * (p * ((m * b : ℕ) : ℝ) - 1)) -
      (-(p ^ 2 + p - 1) / p ^ 2) / ((m * b : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
    refine IsBigO.of_bound (2 / p ^ 3) ((eventually_ge_atTop 2).mono fun m hm ↦ ?_)
    set n : ℝ := ((m * b : ℕ) : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hb)
    have hpn2 : 2 ≤ p * n := by
      rw [← mul_rat_eq hb m]; exact_mod_cast Nat.mul_le_mul hm ha
    have hpn1 : 0 < p * n - 1 := by linarith
    have heq : (n + 1 - p * n - p ^ 2 * n + p) / (p * n * (p * n - 1)) -
        (-(p ^ 2 + p - 1) / p ^ 2) / n = 1 / (p ^ 2 * n * (p * n - 1)) := by
      rw [div_div, div_sub_div _ _ (by positivity) (by positivity),
        div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), heq,
      abs_of_pos (div_pos one_pos (by positivity))]
    exact (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (by linarith : p * n / 2 ≤ p * n - 1) (by positivity))).trans_eq
      (by field_simp [hp0.ne', hn_pos.ne'])
  exact ⟨hL1640, (hL1640.add hdiff_tail).congr'
    (Eventually.of_forall fun _ ↦ by dsimp only; ring) .rfl⟩

/-! ### 3. `K₁`, `K₂`, and Positivity of the Total `1 / n` Coefficient -/

private lemma isBigO_one_div_mul_pow_rpow {b k : ℕ} (hb : 0 < b) {d : ℝ} (hd : d ≤ (k : ℝ)) :
    (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ k) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ d) := by
  refine IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  have hx : (1 : ℝ) ≤ ((m * b : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hm hb)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    ← Real.rpow_natCast ((m * b : ℕ) : ℝ) k]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hx hd)

/-- Asymptotics of `klGapK1` along rational sequences `n = m * b`, `k = m * a` (`0 < a < b`)
with explicit `1 / n` coefficient `(4 p² - p - 2) / (6 p (p - 1))`. -/
theorem klGapK1_logDensityEx_asymptotic_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦ klGapK1 (m * b) (m * a) p -
        ((4 * p ^ 2 - p - 2) / (6 * p * (p - 1))) / ((m * b : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
  intro p; have hb := lt_trans ha hab; obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  have hrep := (betaDiffEntropy_asymptotic_repaired ha hab).trans (by
    simpa only [Real.rpow_natCast] using
      isBigO_one_div_mul_pow_rpow hb (k := 3) (d := (2 : ℕ)) (by norm_num))
  have hquad : (fun m : ℕ ↦ ((1 - 1 / p ^ 2) / 12) * (1 / ((m * b : ℕ) : ℝ) ^ 2)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := (isBigO_refl _ atTop).const_mul_left _
  have halg : -(-1 / (3 * p) + 1 / (6 * (1 - p)) - 2 / 3) =
      (4 * p ^ 2 - p - 2) / (6 * p * (p - 1)) := by
    field_simp [hp0.ne', (sub_pos.mpr hp1).ne', (by linarith : p - 1 ≠ 0)]; ring
  refine (hrep.neg_left.sub hquad).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [klGapK1_def, ← halg]; dsimp only [p]
  field_simp [(Nat.cast_pos.mpr (Nat.mul_pos hm hb)).ne']; ring

private noncomputable def exG (p u : ℝ) : ℝ := p ^ 2 * (Real.exp (1 / p - 1 / u) - 1)

private noncomputable def exP (p u : ℝ) : ℝ :=
  (u - p) ^ 2 + ((1 - 2 * p) / p ^ 2) * (u - p) ^ 3 +
    ((7 - 36 * p + 36 * p ^ 2) / (12 * p ^ 4)) * (u - p) ^ 4

private theorem g_ex_contDiffOn (p : ℝ) : ContDiffOn ℝ 4 (exG p) (Ioi 0) :=
  contDiffOn_const.mul (((contDiffOn_const.sub
    (contDiffOn_const.div contDiffOn_id fun _ (hu : 0 < _) ↦ hu.ne')).exp).sub contDiffOn_const)

private theorem g_ex_iteratedDeriv_vals {p : ℝ} (hp0 : 0 < p) :
    iteratedDeriv 0 (exG p) p = 0 ∧ iteratedDeriv 1 (exG p) p = 1 ∧
      iteratedDeriv 2 (exG p) p = (1 - 2 * p) / p ^ 2 ∧
      iteratedDeriv 3 (exG p) p = (1 - 6 * p + 6 * p ^ 2) / p ^ 4 := by
  let h : ℝ → ℝ := fun u ↦ Real.exp (1 / p - 1 / u)
  let d1 : ℝ → ℝ := fun u ↦ p ^ 2 * h u / u ^ 2
  let d2 : ℝ → ℝ := fun u ↦ p ^ 2 * h u * (1 - 2 * u) / u ^ 4
  let d3 : ℝ → ℝ := fun u ↦ p ^ 2 * h u * (1 - 6 * u + 6 * u ^ 2) / u ^ 6
  have hh {u : ℝ} (hu : 0 < u) : HasDerivAt h (h u / u ^ 2) u :=
    ((by simpa [one_div, sub_eq_add_neg] using (hasDerivAt_inv hu.ne').neg.const_add (1 / p) :
      HasDerivAt (fun x : ℝ ↦ 1 / p - 1 / x) (1 / u ^ 2) u)).exp.congr_deriv (by dsimp [h]; ring)
  have hev1 {u : ℝ} (hu : 0 < u) : deriv (exG p) =ᶠ[𝓝 u] d1 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦
      ((((hh hv).sub_const 1).const_mul (p ^ 2)).congr_deriv (by dsimp [d1]; ring)).deriv
  have hev2 {u : ℝ} (hu : 0 < u) : deriv (deriv (exG p)) =ᶠ[𝓝 u] d2 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu) fun v hv ↦ by
      have hd2 : HasDerivAt d1 (d2 v) v :=
        (((hh hv).const_mul (p ^ 2)).div ((hasDerivAt_id v).fun_pow 2)
          (pow_ne_zero 2 hv.ne')).congr_deriv (by dsimp [d2]; field_simp [hv.ne'])
      rw [(hev1 hv).deriv_eq, hd2.deriv]
  have hev3 : deriv (deriv (deriv (exG p))) =ᶠ[𝓝 p] d3 :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hp0) fun v hv ↦ by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x) (-2) v := by
        simpa using ((hasDerivAt_id v).const_mul 2).const_sub (1 : ℝ)
      have hd3 : HasDerivAt d2 (d3 v) v :=
        ((((hh hv).const_mul (p ^ 2)).mul hlin).div ((hasDerivAt_id v).fun_pow 4)
          (pow_ne_zero 4 hv.ne')).congr_deriv (by dsimp [d3]; field_simp [hv.ne']; ring)
      rw [(hev2 hv).deriv_eq, hd3.deriv]
  have hhp : h p = 1 := by simp [h]
  refine ⟨by simp [exG], ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, (hev1 hp0).eq_of_nhds]; dsimp [d1]; rw [hhp]; field_simp [hp0.ne']
  · rw [iteratedDeriv_succ, iteratedDeriv_one, (hev2 hp0).eq_of_nhds]
    dsimp [d2]; rw [hhp]; field_simp [hp0.ne']
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hev3.eq_of_nhds]
    dsimp [d3]; rw [hhp]; field_simp [hp0.ne']

private theorem g_ex_sq_taylor_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ C₅ ≥ 0, ∀ u ∈ Icc (p / 2) ((1 + p) / 2), |exG p u ^ 2 - exP p u| ≤ C₅ * |u - p| ^ 5 := by
  set g₂ : ℝ := (1 - 2 * p) / p ^ 2; set g₃ : ℝ := (1 - 6 * p + 6 * p ^ 2) / p ^ 4
  let T₃ : ℝ → ℝ := fun u ↦ (u - p) + (g₂ / 2) * (u - p) ^ 2 + (g₃ / 6) * (u - p) ^ 3
  have hcd := g_ex_contDiffOn p
  have hcont4 : ContinuousOn (iteratedDeriv 4 (exG p)) (Icc (p / 2) ((1 + p) / 2)) :=
    ((hcd.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Ioi 0)).congr fun x hx ↦
      (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioi 0)
        (hcd.contDiffAt (isOpen_Ioi.mem_nhds hx)) hx).symm).mono
      fun _ hx ↦ lt_of_lt_of_le (half_pos hp0) hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont4
  set M₄ : ℝ := max (|M| / 24) 0; obtain ⟨h0, h1, h2, h3⟩ := g_ex_iteratedDeriv_vals hp0
  have hrem {u : ℝ} (hu : u ∈ Icc (p / 2) ((1 + p) / 2)) : |exG p u - T₃ u| ≤ M₄ * |u - p| ^ 4 := by
    rcases eq_or_ne p u with rfl | hpu
    · simp [T₃, exG]
    · have huIcc : uIcc p u ⊆ Icc (p / 2) ((1 + p) / 2) :=
        ordConnected_Icc.uIcc_subset ⟨by linarith, by linarith⟩ hu
      obtain ⟨x', hx'_mem, hx'_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hpu
        (hcd.mono (huIcc.trans fun _ hx ↦ lt_of_lt_of_le (half_pos hp0) hx.1))
      have heq (k : ℕ) (hk : k ≤ 3) := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hpu)
        ((hcd.contDiffAt (isOpen_Ioi.mem_nhds hp0)).of_le
          (by exact_mod_cast hk.trans (by decide : 3 ≤ 4))) left_mem_uIcc
      have hT₃_eq : taylorWithinEval (exG p) 3 (uIcc p u) p u = T₃ u := by
        rw [taylor_within_apply]; iterate 3 rw [Finset.sum_range_succ]
        rw [Finset.sum_range_one, heq 0 (by decide), heq 1 (by decide), heq 2 (by decide),
          heq 3 (by decide), h0, h1, h2, h3]; dsimp [T₃, g₂, g₃]; norm_num [Nat.factorial]; ring
      rw [← hT₃_eq, hx'_eq, show (3 + 1 : ℕ) ! = (24 : ℕ) by decide, Nat.cast_ofNat, abs_div,
        abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        show (3 + 1 : ℕ) = 4 by rfl, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right ((hM x' (huIcc
        (Ioo_subset_Icc_self hx'_mem))).trans (le_abs_self M)) (by norm_num)).trans
        (le_max_left _ _)) (by positivity)
  set K₁ : ℝ := 1 + |g₂ / 2| + |g₃ / 6|; set K₂ : ℝ := |g₂ * g₃ / 6| + g₃ ^ 2 / 36
  refine ⟨K₂ + (2 * K₁ + M₄) * M₄, by dsimp [K₁, K₂]; positivity, fun u hu ↦ ?_⟩
  have hd1 : |u - p| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT₃_bd : |T₃ u| ≤ K₁ * |u - p| := by
    rw [show T₃ u = (u - p) * (1 + (g₂ / 2) * (u - p) + (g₃ / 6) * (u - p) ^ 2) by
      dsimp [T₃]; ring, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right (((abs_add_le _ _).trans (add_le_add
      (by simpa [abs_mul] using abs_add_le 1 ((g₂ / 2) * (u - p)))
      (by rw [abs_mul, abs_pow]))).trans ?_) (abs_nonneg _)
    dsimp [K₁]; nlinarith [abs_nonneg (g₂ / 2), abs_nonneg (g₃ / 6),
      pow_le_one₀ (abs_nonneg (u - p)) hd1 (n := 2)]
  have hT₃_sq : |T₃ u ^ 2 - exP p u| ≤ K₂ * |u - p| ^ 5 := by
    rw [show T₃ u ^ 2 - exP p u = (g₂ * g₃ / 6 + (g₃ ^ 2 / 36) * (u - p)) * (u - p) ^ 5 by
      dsimp [T₃, exP, g₂, g₃]; field_simp [hp0.ne']; ring, abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ g₃ ^ 2 / 36)]
    dsimp [K₂]; nlinarith [show 0 ≤ g₃ ^ 2 / 36 by positivity]
  set r : ℝ := exG p u - T₃ u
  have hr4 : |r| ≤ M₄ * |u - p| ^ 4 := hrem hu
  have hr1 : |r| ≤ M₄ * |u - p| := hr4.trans (mul_le_mul_of_nonneg_left
    ((show |u - p| ^ 4 = |u - p| * |u - p| ^ 3 by ring) ▸ mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) hd1)) (le_max_right _ _))
  have hcross : |(2 * T₃ u + r) * r| ≤ ((2 * K₁ + M₄) * M₄) * |u - p| ^ 5 := by
    have hsum_bd : |2 * T₃ u + r| ≤ (2 * K₁ + M₄) * |u - p| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos zero_lt_two]; linarith [hT₃_bd, hr1])
    rw [abs_mul]
    exact (mul_le_mul hsum_bd hr4 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show exG p u ^ 2 - exP p u = (T₃ u ^ 2 - exP p u) + (2 * T₃ u + r) * r by dsimp [r]; ring]
  exact ((abs_add_le _ _).trans (add_le_add hT₃_sq hcross)).trans_eq (by ring)

private lemma integrable_abs_sub_pow_five_beta {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (c : ℝ) :
    Integrable (fun u : ℝ ↦ |u - c| ^ 5) (betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) := by
  have := isProb_beta_nk hk hkn
  refine Integrable.of_bound (Continuous.aestronglyMeasurable (by continuity)) ((1 + |c|) ^ 5) ?_
  filter_upwards [ae_mem_Icc_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub u c).trans (by gcongr; rw [abs_of_nonneg hu.1]; exact hu.2)) 5

private theorem integral_abs_sub_pow_five_betaMeasure_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : ℝ) :
    ∫ u : ℝ, |u - p| ^ 5 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ) ≤
      32 * (6250 * Real.exp (1 / 8) / (n : ℝ) ^ (5 / 2 : ℝ) +
        |((k : ℝ) / ((n : ℝ) + 1) - p)| ^ 5) := by
  obtain ⟨hk_pos, hnk_pos⟩ := beta_nk_pos hk hkn; have hsum := beta_nk_sum hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk hkn)
  let ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ); have := isProb_beta_nk hk hkn
  set μ : ℝ := (k : ℝ) / ((n : ℝ) + 1)
  have hX_int (t : ℝ) : Integrable (fun u : ℝ ↦ Real.exp (t * (u - μ))) ν :=
    integrable_exp_mul_of_mem_Icc (a := -μ) (b := 1 - μ)
      (measurable_id.sub measurable_const).aemeasurable ((ae_mem_Icc_betaMeasure _ _).mono
      fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmgf (t : ℝ) (ht : t ^ 2 = (n : ℝ)) :
      ∫ u : ℝ, Real.exp (t * (u - μ)) ∂ν ≤ Real.exp (1 / 8) := by
    have h1 := mgf_sub_mean_betaMeasure_le hk_pos hnk_pos t
    rw [hsum] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    rw [ht, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hpow5_exp (u : ℝ) : (n : ℝ) ^ (5 / 2 : ℝ) * |u - μ| ^ 5 ≤ 3125 *
      (Real.exp (Real.sqrt (n : ℝ) * (u - μ)) + Real.exp (-Real.sqrt (n : ℝ) * (u - μ))) := by
    set y : ℝ := Real.sqrt (n : ℝ) * |u - μ|
    have hsq : Real.sqrt (n : ℝ) ^ 5 = (n : ℝ) ^ (5 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have h5 : (y / 5) ^ 5 ≤ Real.exp y := by
      simpa using div_pow_le_exp (by positivity : 0 ≤ y) 5 (by decide)
    rw [show (n : ℝ) ^ (5 / 2 : ℝ) * |u - μ| ^ 5 = 3125 * (y / 5) ^ 5 by
      dsimp [y]; rw [div_pow, mul_pow, hsq]; ring]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by norm_num)
    rcases abs_cases (u - μ) with ⟨h1, _⟩ | ⟨h1, _⟩
    · simp only [y, h1]; linarith [Real.exp_pos (-Real.sqrt (n : ℝ) * (u - μ))]
    · simp only [y, h1, mul_neg, neg_mul]; linarith [Real.exp_pos (Real.sqrt (n : ℝ) * (u - μ))]
  have hmean : ∫ u : ℝ, |u - μ| ^ 5 ∂ν ≤ 6250 * Real.exp (1 / 8) / (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hmul := integral_mono ((integrable_abs_sub_pow_five_beta hk hkn μ).const_mul _)
      (((hX_int (Real.sqrt (n : ℝ))).add (hX_int (-Real.sqrt (n : ℝ)))).const_mul 3125) hpow5_exp
    have hadd1 := integral_add (hX_int (Real.sqrt (n : ℝ))) (hX_int (-Real.sqrt (n : ℝ)))
    simp only [Pi.add_apply, integral_const_mul] at hadd1 hmul
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
    linarith [hmgf (Real.sqrt (n : ℝ)) (Real.sq_sqrt hn_pos.le),
      hmgf (-Real.sqrt (n : ℝ)) (by rw [neg_sq, Real.sq_sqrt hn_pos.le])]
  have hpt_p (u : ℝ) : |u - p| ^ 5 ≤ 32 * (|u - μ| ^ 5 + |μ - p| ^ 5) := by
    rcases le_total |u - μ| |μ - p| with h | h
    · have h1 : |u - p| ^ 5 ≤ (|μ - p| + |μ - p|) ^ 5 :=
        pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le u μ p).trans (by linarith)) 5
      rw [show (|μ - p| + |μ - p|) ^ 5 = 32 * |μ - p| ^ 5 by ring] at h1
      linarith [pow_nonneg (abs_nonneg (u - μ)) 5]
    · have h1 : |u - p| ^ 5 ≤ (|u - μ| + |u - μ|) ^ 5 :=
        pow_le_pow_left₀ (abs_nonneg _) ((abs_sub_le u μ p).trans (by linarith)) 5
      rw [show (|u - μ| + |u - μ|) ^ 5 = 32 * |u - μ| ^ 5 by ring] at h1
      linarith [pow_nonneg (abs_nonneg (μ - p)) 5]
  have hmono := integral_mono (integrable_abs_sub_pow_five_beta hk hkn p)
    (((integrable_abs_sub_pow_five_beta hk hkn μ).add
      (integrable_const (|μ - p| ^ 5))).const_mul 32) hpt_p
  have hadd2 := integral_add (integrable_abs_sub_pow_five_beta hk hkn μ)
    (integrable_const (|μ - p| ^ 5))
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul, integral_const_mul]
    at hadd2 hmono
  dsimp only [ν] at hmean hmono hadd2
  linarith only [hmono, hadd2, hmean]

private lemma exP_moments_alg {p x : ℝ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) (hp1' : p - 1 ≠ 0)
    (hx : 0 < x) :
    let g₂ := (1 - 2 * p) / p ^ 2; let c₄ := (7 - 36 * p + 36 * p ^ 2) / (12 * p ^ 4)
    let c₂ := (20 * p ^ 3 - 63 * p ^ 2 + 42 * p - 7) / (8 * p ^ 3 * (p - 1))
    let q₀ := -504 * p ^ 2 + 3024 * p ^ 3 - 4536 * p ^ 4 + 1440 * p ^ 5
    let q₁ := -1050 * p ^ 2 + 6300 * p ^ 3 - 9450 * p ^ 4 + 2712 * p ^ 5 + 288 * p ^ 6
    let q₂ := -735 * p ^ 2 + 4410 * p ^ 3 - 6447 * p ^ 4 + 348 * p ^ 5 + 2328 * p ^ 6
    let q₃ := 42 * p - 650 * p ^ 2 + 3228 * p ^ 3 - 6580 * p ^ 4 + 5700 * p ^ 5 - 1740 * p ^ 6
    let m1 := p * x / (x + 1); let m2 := m1 * ((p * x + 1) / (x + 2))
    let m3 := m2 * ((p * x + 2) / (x + 3)); let m4 := m3 * ((p * x + 3) / (x + 4))
    x / (2 * p * (1 - p)) * ((p ^ 2 - g₂ * p ^ 3 + c₄ * p ^ 4) +
      (-2 * p + 3 * g₂ * p ^ 2 - 4 * c₄ * p ^ 3) * m1 +
      (1 - 3 * g₂ * p + 6 * c₄ * p ^ 2) * m2 + (g₂ - 4 * c₄ * p) * m3 + c₄ * m4) -
      1 / 2 - c₂ / x = (q₃ * x ^ 3 + q₂ * x ^ 2 + q₁ * x + q₀) /
        (24 * p ^ 5 * (1 - p) * x * (x + 1) * (x + 2) * (x + 3) * (x + 4)) := by
  intro g₂ c₄ c₂ q₀ q₁ q₂ q₃ m1 m2 m3 m4
  dsimp [g₂, c₄, c₂, q₀, q₁, q₂, q₃, m1, m2, m3, m4]
  field_simp [hp0, hp1, hp1', hx.ne', (by linarith : x + 1 ≠ 0), (by linarith : x + 2 ≠ 0),
    (by linarith : x + 3 ≠ 0), (by linarith : x + 4 ≠ 0)]
  ring

private theorem poly_P_integral_asymp {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    let c₂ : ℝ := (20 * p ^ 3 - 63 * p ^ 2 + 42 * p - 7) / (8 * p ^ 3 * (p - 1))
    (fun m : ℕ ↦ ((m * b : ℕ) : ℝ) / (2 * p * (1 - p)) *
        (∫ u : ℝ, exP p u ∂betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)) -
      1 / 2 - c₂ / ((m * b : ℕ) : ℝ)) =O[atTop] (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ 2) := by
  intro p c₂; have hb := lt_trans ha hab; obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  set g₂ : ℝ := (1 - 2 * p) / p ^ 2; set c₄ : ℝ := (7 - 36 * p + 36 * p ^ 2) / (12 * p ^ 4)
  set q₀ : ℝ := -504 * p ^ 2 + 3024 * p ^ 3 - 4536 * p ^ 4 + 1440 * p ^ 5
  set q₁ : ℝ := -1050 * p ^ 2 + 6300 * p ^ 3 - 9450 * p ^ 4 + 2712 * p ^ 5 + 288 * p ^ 6
  set q₂ : ℝ := -735 * p ^ 2 + 4410 * p ^ 3 - 6447 * p ^ 4 + 348 * p ^ 5 + 2328 * p ^ 6
  set q₃ : ℝ := 42 * p - 650 * p ^ 2 + 3228 * p ^ 3 - 6580 * p ^ 4 + 5700 * p ^ 5 - 1740 * p ^ 6
  set B : ℝ := (|q₃| + |q₂| + |q₁| + |q₀|) / (24 * p ^ 5 * (1 - p))
  refine IsBigO.of_bound B ((eventually_ge_atTop 1).mono fun m hm ↦ ?_)
  set n : ℕ := m * b; set k : ℕ := m * a; have hk_le : k ≤ n := Nat.mul_le_mul_left m hab.le
  obtain ⟨hk_pos, hnk_pos⟩ := beta_nk_pos (Nat.mul_pos hm ha) hk_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hb)
  have hsum := beta_nk_sum hk_le; let ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)
  have := isProb_beta_nk (Nat.mul_pos hm ha) hk_le
  have hi (j : ℕ) := integrable_pow_betaMeasure hk_pos hnk_pos j
  have hkn_eq : (k : ℝ) = p * (n : ℝ) := mul_rat_eq hb m
  have hM (j : ℕ) : ∫ u : ℝ, u ^ j ∂ν =
      ∏ i ∈ Finset.range j, (p * (n : ℝ) + i) / ((n : ℝ) + 1 + i) := by
    rw [integral_pow_betaMeasure_eq_prod hk_pos hnk_pos j, hsum, hkn_eq]
  set A₀ : ℝ := p ^ 2 - g₂ * p ^ 3 + c₄ * p ^ 4
  set A₁ : ℝ := -2 * p + 3 * g₂ * p ^ 2 - 4 * c₄ * p ^ 3
  set A₂ : ℝ := 1 - 3 * g₂ * p + 6 * c₄ * p ^ 2; set A₃ : ℝ := g₂ - 4 * c₄ * p; set A₄ : ℝ := c₄
  have hP_int : ∫ u : ℝ, exP p u ∂ν = A₀ + A₁ * (∫ u, u ^ 1 ∂ν) + A₂ * (∫ u, u ^ 2 ∂ν) +
      A₃ * (∫ u, u ^ 3 ∂ν) + A₄ * (∫ u, u ^ 4 ∂ν) := by
    have hP_exp : exP p = fun u : ℝ ↦ A₀ + A₁ * u ^ 1 + A₂ * u ^ 2 + A₃ * u ^ 3 + A₄ * u ^ 4 :=
      funext fun u ↦ by dsimp [exP, A₀, A₁, A₂, A₃, A₄, g₂, c₄]; ring
    have hc (c : ℝ) (j : ℕ) := (hi j).const_mul c
    have h4 := integral_add ((((integrable_const A₀).add (hc A₁ 1)).add (hc A₂ 2)).add
      (hc A₃ 3)) (hc A₄ 4)
    have h3 := integral_add (((integrable_const A₀).add (hc A₁ 1)).add (hc A₂ 2)) (hc A₃ 3)
    have h2 := integral_add ((integrable_const A₀).add (hc A₁ 1)) (hc A₂ 2)
    have h1 := integral_add (integrable_const A₀) (hc A₁ 1)
    simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, one_smul]
      at h1 h2 h3 h4
    rw [hP_exp]; linarith only [h1, h2, h3, h4]
  have hexact : (n : ℝ) / (2 * p * (1 - p)) * (∫ u : ℝ, exP p u ∂ν) - 1 / 2 - c₂ / (n : ℝ) =
      (q₃ * (n : ℝ) ^ 3 + q₂ * (n : ℝ) ^ 2 + q₁ * (n : ℝ) + q₀) / (24 * p ^ 5 * (1 - p) *
        (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    rw [hP_int, hM 1, hM 2, hM 3, hM 4]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, add_zero]
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring, show (n : ℝ) + 1 + 2 = (n : ℝ) + 3 by ring,
      show (n : ℝ) + 1 + 3 = (n : ℝ) + 4 by ring]
    dsimp only [A₀, A₁, A₂, A₃, A₄]
    exact exP_moments_alg hp0.ne' h1p.ne' (by linarith) hn_pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hm hb)
  have hnum_le : |q₃ * (n : ℝ) ^ 3 + q₂ * (n : ℝ) ^ 2 + q₁ * (n : ℝ) + q₀| ≤
      (|q₃| + |q₂| + |q₁| + |q₀|) * (n : ℝ) ^ 3 := by
    have h1 := (abs_add_le _ q₀).trans (add_le_add ((abs_add_le _ (q₁ * (n : ℝ))).trans
      (add_le_add (abs_add_le (q₃ * (n : ℝ) ^ 3) (q₂ * (n : ℝ) ^ 2)) le_rfl)) le_rfl)
    simp only [abs_mul, abs_pow, abs_of_pos hn_pos] at h1
    have hpj (j : ℕ) (hj : j ≤ 3) : (n : ℝ) ^ j ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hn1 hj
    linarith [mul_le_mul_of_nonneg_left (hpj 2 (by decide)) (abs_nonneg q₂),
      mul_le_mul_of_nonneg_left (hpj 1 (by decide)) (abs_nonneg q₁),
      mul_le_mul_of_nonneg_left (hpj 0 (by decide)) (abs_nonneg q₀)]
  have hden_ge : 24 * p ^ 5 * (1 - p) * (n : ℝ) ^ 5 ≤ 24 * p ^ 5 * (1 - p) *
      (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) := by
    rw [show (n : ℝ) ^ 5 = (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) * (n : ℝ) by ring]
    simp only [mul_assoc]; gcongr <;> linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  change |(n : ℝ) / (2 * p * (1 - p)) * (∫ u : ℝ, exP p u ∂ν) - 1 / 2 - c₂ / (n : ℝ)| ≤
    B * (1 / (n : ℝ) ^ 2)
  rw [hexact, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hden_ge)]
  exact (div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge).trans_eq
    (by dsimp [B]; field_simp [hp0.ne', h1p.ne', hn_pos.ne'])

private theorem klGapK2_logDensityEx_eq {n k : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    klGapK2 logDensityExMeasure logDensityEx n k p = (n : ℝ) / (2 * p * (1 - p)) *
      (∫ u : ℝ, exG p u ^ 2 ∂betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)) - 1 / 2 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [klGapK2_def, gaussianApproxVar_def, logDensityEx_comp_quantile hp0 hp1,
    show 1 / (2 * (p * (1 - p) / ((n : ℝ) * (p ^ 2 * Real.exp p⁻¹) ^ 2))) =
        (n : ℝ) / (2 * p * (1 - p)) * (p ^ 2 * Real.exp p⁻¹) ^ 2 by
      field_simp [hp0.ne', h1p.ne', hn_pos.ne'], mul_assoc, ← integral_const_mul]
  refine congrArg (fun x ↦ (n : ℝ) / (2 * p * (1 - p)) * x - 1 / 2) (integral_congr_ae ?_)
  filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
  rw [quantile_logDensityExMeasure hu.1 hu.2, quantile_logDensityExMeasure hp0 hp1, ← mul_pow,
    exG, show (p ^ 2 * Real.exp p⁻¹) * (Real.exp (-u⁻¹) - Real.exp (-p⁻¹)) =
      p ^ 2 * (Real.exp (-u⁻¹) * Real.exp p⁻¹ - Real.exp (-p⁻¹) * Real.exp p⁻¹) by ring,
    ← Real.exp_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
    show -u⁻¹ + p⁻¹ = 1 / p - 1 / u by simp [one_div]; ring]

private lemma two_exp_neg_le_div_rpow {ε : ℝ} (hε : 0 < ε) {n : ℝ} (hn1 : 1 ≤ n) :
    2 * Real.exp (-(ε ^ 2 / 2 * n)) ≤ 2 * (216 / ε ^ 6) / n ^ (5 / 2 : ℝ) := by
  have hn_pos : 0 < n := by linarith
  set y : ℝ := ε ^ 2 / 2 * n
  have hy3 : (y / 3) ^ 3 ≤ Real.exp y := by simpa using div_pow_le_exp (by positivity) 3 (by decide)
  have hexp_y : Real.exp (-y) ≤ 27 / y ^ 3 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]; linarith
  have h32 : 27 / y ^ 3 ≤ (216 / ε ^ 6) / n ^ (5 / 2 : ℝ) := by
    rw [show 27 / y ^ 3 = (216 / ε ^ 6) / n ^ (3 : ℝ) by
      rw [show (n : ℝ) ^ (3 : ℝ) = n ^ (3 : ℕ) by norm_cast]
      dsimp [y]; field_simp [hε.ne', hn_pos.ne']; ring]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  exact (mul_le_mul_of_nonneg_left (hexp_y.trans h32) zero_le_two).trans_eq (by ring)

private theorem klGapK2_g_sq_sub_P_integral_asymp {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦ ((m * b : ℕ) : ℝ) / (2 * p * (1 - p)) *
      ((∫ u : ℝ, exG p u ^ 2 ∂betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)) -
       (∫ u : ℝ, exP p u ∂betaMeasure ((m * a : ℕ) : ℝ) ((m * b + 1 - m * a : ℕ) : ℝ)))) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro p; have hb := lt_trans ha hab; obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  obtain ⟨C₅, hC₅_nn, hC₅⟩ := g_ex_sq_taylor_bound hp0 hp1
  set ε : ℝ := min (p / 2) ((1 - p) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hp0) (half_pos h1p)
  set g₂ : ℝ := (1 - 2 * p) / p ^ 2; set c₄ : ℝ := (7 - 36 * p + 36 * p ^ 2) / (12 * p ^ 4)
  set M_g : ℝ := p ^ 2 * (Real.exp (1 / p) + 1); set B₀ : ℝ := M_g ^ 2 + (1 + |g₂| + |c₄|)
  set C_tot : ℝ := C₅ * 32 * (6250 * Real.exp (1 / 8) + 1) + 2 * B₀ * (216 / ε ^ 6)
  have hg_bd {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : |exG p u| ≤ M_g := by
    dsimp [exG, M_g]; rw [abs_mul, abs_of_pos (sq_pos_of_pos hp0)]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ 1).trans ?_) (sq_nonneg p)
    rw [abs_of_pos (Real.exp_pos _), abs_one]
    linarith [Real.exp_le_exp.mpr (by linarith only [one_div_pos.mpr hu.1] : 1 / p - 1 / u ≤ 1 / p)]
  have hP_bd {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : |exP p u| ≤ 1 + |g₂| + |c₄| := by
    have hpj (j : ℕ) : |u - p| ^ j ≤ 1 := pow_le_one₀ (abs_nonneg _)
      (abs_le.mpr ⟨by linarith only [hu.1, hp1], by linarith only [hu.2, hp0]⟩)
    have h1 : |exP p u| ≤ |u - p| ^ 2 + |g₂| * |u - p| ^ 3 + |c₄| * |u - p| ^ 4 := by
      dsimp only [exP]
      refine (abs_add_le ((u - p) ^ 2 + g₂ * (u - p) ^ 3) (c₄ * (u - p) ^ 4)).trans ?_
      have h12 := abs_add_le ((u - p) ^ 2) (g₂ * (u - p) ^ 3)
      rw [abs_pow, abs_mul, abs_pow] at h12; rw [abs_mul, abs_pow]; linarith
    nlinarith [hpj 2, hpj 3, hpj 4, abs_nonneg g₂, abs_nonneg c₄]
  refine IsBigO.of_bound (C_tot / (2 * p * (1 - p))) ?_
  filter_upwards [eventually_ge_atTop (max 1 (Nat.ceil (2 / (ε * (b : ℝ))) + 1))] with m hm
  have hm1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  set n : ℕ := m * b; set k : ℕ := m * a
  have hk : 1 ≤ k := Nat.mul_pos hm1 ha; have hkn : k ≤ n := Nat.mul_le_mul_left m hab.le
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos hm1 hb)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hkn_eq : (k : ℝ) = p * (n : ℝ) := mul_rat_eq hb m
  have hM_ge : 2 / ε ≤ (n : ℝ) := by
    have h2 : 2 / (ε * (b : ℝ)) ≤ (m : ℝ) := (Nat.le_ceil _).trans
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hm))
    exact (show 2 / ε = (2 / (ε * (b : ℝ))) * (b : ℝ) by
      field_simp [hε_pos.ne', (Nat.cast_pos.mpr hb).ne']).symm ▸ (by dsimp [n]; push_cast; gcongr)
  let ν := betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ); have := isProb_beta_nk hk hkn
  have hg_int : Integrable (fun u : ℝ ↦ exG p u ^ 2) ν := Integrable.of_bound
    (((measurable_const.mul ((Real.measurable_exp.comp (measurable_const.sub
      (measurable_const.div measurable_id))).sub measurable_const)).pow_const
      2).aestronglyMeasurable) (M_g ^ 2) ((ae_mem_Ioo_betaMeasure _ _).mono fun u hu ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
        (hg_bd hu) 2)
  have hP_int : Integrable (exP p) ν := Integrable.of_bound
    (Continuous.aestronglyMeasurable (by unfold exP; continuity)) (1 + |g₂| + |c₄|)
    ((ae_mem_Ioo_betaMeasure _ _).mono fun u hu ↦ by rw [Real.norm_eq_abs]; exact hP_bd hu)
  let A : Set ℝ := Icc (p - ε) (p + ε)
  have hpt_ae : ∀ᵐ u ∂ν, |exG p u ^ 2 - exP p u| ≤
      C₅ * |u - p| ^ 5 + Aᶜ.indicator (fun _ ↦ B₀) u := by
    filter_upwards [ae_mem_Ioo_betaMeasure (k : ℝ) ((n + 1 - k : ℕ) : ℝ)] with u hu
    by_cases huA : u ∈ A
    · linarith only [hC₅ u ⟨by linarith only [huA.1, min_le_left (p / 2) ((1 - p) / 2)],
        by linarith only [huA.2, min_le_right (p / 2) ((1 - p) / 2)]⟩,
        show Aᶜ.indicator (fun _ ↦ B₀) u = 0 by simp [huA]]
    · have h1 : |exG p u ^ 2 - exP p u| ≤ B₀ := (abs_sub _ _).trans (by
        rw [abs_pow]; exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) (hg_bd hu) 2) (hP_bd hu))
      linarith only [h1, show 0 ≤ C₅ * |u - p| ^ 5 by positivity,
        indicator_of_mem (mem_compl huA) (fun _ ↦ B₀)]
  have hint_diff : |∫ u : ℝ, exG p u ^ 2 ∂ν - ∫ u : ℝ, exP p u ∂ν| ≤
      C₅ * (∫ u : ℝ, |u - p| ^ 5 ∂ν) + B₀ * ν.real Aᶜ := by
    have hind := (integrable_const (μ := ν) B₀).indicator (s := Aᶜ) measurableSet_Icc.compl
    have h2 := integral_mono_ae (hg_int.sub hP_int).abs
      (((integrable_abs_sub_pow_five_beta hk hkn p).const_mul C₅).add hind) hpt_ae
    have hadd := integral_add ((integrable_abs_sub_pow_five_beta hk hkn p).const_mul C₅) hind
    have hnorm := norm_integral_le_integral_norm (fun u ↦ exG p u ^ 2 - exP p u) (μ := ν)
    rw [integral_sub hg_int hP_int] at hnorm
    simp only [Pi.sub_apply, Pi.add_apply, Real.norm_eq_abs, integral_const_mul] at hnorm h2 hadd
    have hind_val : ∫ u : ℝ, Aᶜ.indicator (fun _ ↦ B₀) u ∂ν = B₀ * ν.real Aᶜ := by
      rw [integral_indicator measurableSet_Icc.compl, setIntegral_const, smul_eq_mul, mul_comm]
    dsimp only [ν] at hnorm h2 hadd hind_val; linarith only [hnorm, h2, hadd, hind_val]
  have hbias : |(k : ℝ) / ((n : ℝ) + 1) - p| ≤ 1 / (n : ℝ) := by
    rw [show (k : ℝ) / ((n : ℝ) + 1) - p = -(p / ((n : ℝ) + 1)) by
      rw [hkn_eq]; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]; ring, abs_neg,
      abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_right hp1.le (by positivity)).trans
      (one_div_le_one_div_of_le hn_pos (by linarith only))
  have hpow5 : |(k : ℝ) / ((n : ℝ) + 1) - p| ^ 5 ≤ 1 / (n : ℝ) ^ (5 / 2 : ℝ) := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hbias 5).trans ?_
    rw [div_pow, one_pow, ← Real.rpow_natCast (n : ℝ) 5]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _)
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have hmom5 : ∫ u : ℝ, |u - p| ^ 5 ∂ν ≤
      32 * (6250 * Real.exp (1 / 8) + 1) / (n : ℝ) ^ (5 / 2 : ℝ) :=
    ((integral_abs_sub_pow_five_betaMeasure_le hk hkn p).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hpow5 _) (by norm_num))).trans_eq (by ring)
  have hp_sub_le : p - (k : ℝ) / ((n : ℝ) + 1) ≤ ε / 2 := by
    have h1 : p - (k : ℝ) / ((n : ℝ) + 1) ≤ |(k : ℝ) / ((n : ℝ) + 1) - p| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith only [h1, hbias, (one_div_le hn_pos (half_pos hε_pos)).mpr (by linarith only [hM_ge])]
  have hexp_tail : ν.real Aᶜ ≤ 2 * (216 / ε ^ 6) / (n : ℝ) ^ (5 / 2 : ℝ) := by
    have hconc := betaMeasure_orderStat_compl_Icc_le (ε := ε) hk hkn hp0 hp1
      (by rw [hkn_eq]; nlinarith) (lt_of_le_of_lt hp_sub_le (by linarith only [hε_pos]))
    have hsq := pow_le_pow_left₀ (half_pos hε_pos).le
      (by linarith only [hp_sub_le] : ε / 2 ≤ ε - (p - (k : ℝ) / ((n : ℝ) + 1))) 2
    exact hconc.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonpos_left hsq (by linarith only [hn_pos] :
        -2 * ((n : ℝ) + 2) ≤ 0), sq_nonneg ε])) zero_le_two).trans
      (two_exp_neg_le_div_rpow hε_pos hn1))
  have hcomb : |∫ u : ℝ, exG p u ^ 2 ∂ν - ∫ u : ℝ, exP p u ∂ν| ≤ C_tot / (n : ℝ) ^ (5 / 2 : ℝ) :=
    hint_diff.trans ((add_le_add (mul_le_mul_of_nonneg_left hmom5 hC₅_nn)
      (mul_le_mul_of_nonneg_left hexp_tail (by positivity))).trans_eq (by dsimp [C_tot]; ring))
  have h52 : (n : ℝ) / (n : ℝ) ^ (5 / 2 : ℝ) = 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 1 + 3 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (3 / 2 : ℝ)).ne']
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq (by rw [← h52]; ring)

/-- Second-order asymptotics of `klGapK2` for `logDensityExMeasure` along rational sequences
`n = m * b`, `k = m * a` (`0 < a < b`), with exact `1 / n` coefficient
`(20 p³ - 63 p² + 42 p - 7) / (8 p³ (p - 1))` and `O(1 / n^(3/2))` remainder. -/
theorem klGapK2_logDensityEx_asymptotic_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦ klGapK2 logDensityExMeasure logDensityEx (m * b) (m * a) p -
        ((20 * p ^ 3 - 63 * p ^ 2 + 42 * p - 7) / (8 * p ^ 3 * (p - 1))) /
          ((m * b : ℕ) : ℝ)) =O[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro p; have hb := lt_trans ha hab; obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  refine ((klGapK2_g_sq_sub_P_integral_asymp ha hab).add ((poly_P_integral_asymp ha hab).trans
    (isBigO_one_div_mul_pow_rpow hb (k := 2) (d := 3 / 2) (by norm_num)))).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [klGapK2_logDensityEx_eq (Nat.mul_pos hm hb) hp0 hp1]; ring

/-- Exact `1 / n` leading coefficient `c > 0` and `O(1 / n^(3/2))` expansion for the total gap
`K₁ + K₂ + K₃` of `logDensityExMeasure` along rational sequences `n = m * b`, `k = m * a`. -/
theorem klGap_sum_logDensityEx_asymptotic_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    let c : ℝ :=
      (8 * p ^ 4 - 56 * p ^ 3 + 149 * p ^ 2 - 102 * p + 21) / (24 * p ^ 3 * (1 - p))
    0 < c ∧ (fun m : ℕ ↦ klGapK1 (m * b) (m * a) p +
        klGapK2 logDensityExMeasure logDensityEx (m * b) (m * a) p +
        klGapK3 logDensityExMeasure logDensityEx (m * b) (m * a) p -
        c / ((m * b : ℕ) : ℝ)) =O[atTop] (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  intro p c; have hb := lt_trans ha hab; obtain ⟨hp0, hp1⟩ : 0 < p ∧ p < 1 := rat_p_mem ha hab
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hnum_pos : 0 < 8 * p ^ 4 - 56 * p ^ 3 + 149 * p ^ 2 - 102 * p + 21 := by
    rw [show 8 * p ^ 4 - 56 * p ^ 3 + 149 * p ^ 2 - 102 * p + 21 =
      8 * (p - 1 / 2) ^ 2 * (p - 3) ^ 2 + 3 * (3 * p - 1) ^ 2 by ring]
    rcases eq_or_ne p (1 / 3) with h3 | h3
    · rw [h3]; norm_num
    · exact add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (by norm_num) (sq_pos_of_ne_zero fun h ↦ h3 (by linarith)))
  have hpow := isBigO_one_div_mul_pow_rpow hb (k := 2) (d := 3 / 2) (by norm_num)
  have hcsum : (4 * p ^ 2 - p - 2) / (6 * p * (p - 1)) +
      (20 * p ^ 3 - 63 * p ^ 2 + 42 * p - 7) / (8 * p ^ 3 * (p - 1)) +
      (-(p ^ 2 + p - 1) / p ^ 2) = c := by
    dsimp [c]; field_simp [hp0.ne', h1p.ne', (by linarith : p - 1 ≠ 0)]; ring
  refine ⟨div_pos hnum_pos (by positivity),
    ((((klGapK1_logDensityEx_asymptotic_rational ha hab).trans hpow).add
      (klGapK2_logDensityEx_asymptotic_rational ha hab)).add
      ((klGapK3_logDensityEx_asymptotic_rational ha hab).2.trans hpow)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [← hcsum]; ring) .rfl⟩

/-- The KL divergence gap `K₁ + K₂ + K₃` for `logDensityExMeasure` satisfies
`K₁ + K₂ + K₃ = Θ(1 / n)` along rational sequences `n = m * b`, `k = m * a` (`0 < a < b`),
matching `ISIT_2021_Extended_v4.tex:544,1643`. -/
theorem klGap_sum_logDensityEx_isTheta_rational {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    let p : ℝ := (a : ℝ) / (b : ℝ)
    (fun m : ℕ ↦ klGapK1 (m * b) (m * a) p +
        klGapK2 logDensityExMeasure logDensityEx (m * b) (m * a) p +
        klGapK3 logDensityExMeasure logDensityEx (m * b) (m * a) p) =Θ[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
  intro p; obtain ⟨hc_pos, hrem⟩ := klGap_sum_logDensityEx_asymptotic_rational ha hab
  set c : ℝ := (8 * p ^ 4 - 56 * p ^ 3 + 149 * p ^ 2 - 102 * p + 21) / (24 * p ^ 3 * (1 - p))
  have hb := lt_trans ha hab
  have hmain : (fun m : ℕ ↦ c / ((m * b : ℕ) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
    simpa [div_eq_mul_inv] using
      (isTheta_refl (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) atTop).const_mul_left hc_pos.ne'
  have ho : (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ) ^ (3 / 2 : ℝ)) =o[atTop]
      (fun m : ℕ ↦ 1 / ((m * b : ℕ) : ℝ)) := by
    have hnat : Tendsto (fun m : ℕ ↦ ((m * b : ℕ) : ℝ)) atTop atTop := by
      simpa using tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : (0 : ℝ) < b)
    refine isLittleO_of_tendsto' ((eventually_ge_atTop 1).mono fun m hm h ↦
      absurd h (one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.mul_pos hm hb).ne')))
      ((tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
        hnat)).congr' ((eventually_ge_atTop 1).mono fun m hm ↦ ?_))
    have hn : (0 : ℝ) < ((m * b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm hb)
    dsimp only [Function.comp_def]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn, Real.rpow_one]
    field_simp [hn.ne', (Real.rpow_pos_of_pos hn (1 / 2)).ne']
  have hsum := hmain.add_isLittleO (hrem.trans_isLittleO ho)
  exact ⟨hsum.1.congr' (Eventually.of_forall fun _ ↦ by
      dsimp only; simp only [Pi.add_apply]; ring) .rfl,
    hsum.2.congr' .rfl (Eventually.of_forall fun _ ↦ by
      dsimp only; simp only [Pi.add_apply]; ring)⟩

end Papers.arxiv_2205_04621
