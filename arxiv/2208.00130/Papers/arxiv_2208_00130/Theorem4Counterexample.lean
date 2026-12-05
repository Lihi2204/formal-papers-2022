module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00130.Counterexamples

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample to Literal Theorem 4 at `p = 1` and Non-Vacuity Witness

This module constructs:
1. A genuine real-carrier counterexample
   (`thm_sufficiency_for_stochastic_domination_5_counterexample_p_eq_one`) showing that literal
   Theorem 4 (`\label{thm.sufficiency.for.stochastic.domination.5}`, Section 1, lines 249–309)
   fails at `p = 1` when `L` is decaying (`L(x) = (paperLog x)⁻¹`, `Ltilde(x) = paperLog x`),
   even though `(L, Ltilde)` is a de Bruijn conjugate pair, both `IsRegularSlowlyVarying L 1` and
   `IsRegularSlowlyVarying Ltilde 1` hold, `{X_n}` are mutually independent, and
   `{|X_n| * L(|X_n|)}` is uniformly integrable (`IsTailUniformIntegrable` and
   `UniformIntegrable`).
2. A non-trivial non-vacuity witness (`thm_sufficiency_for_stochastic_domination_5_nonvacuous`)
   satisfying all hypotheses of the repaired `p = 1` Theorem 4
   (`thm_sufficiency_for_stochastic_domination_5_of_p_eq_one`) with i.i.d. symmetric Rademacher
   random variables.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

/-! ## Section 1: Regular slow variation of `paperLog` and `(paperLog)⁻¹` at exponent `1` -/

theorem isRegularSlowlyVarying_paperLog : IsRegularSlowlyVarying paperLog 1 := by
  rw [isRegularSlowlyVarying_iff]
  refine ⟨isSlowlyVarying_paperLog, continuous_paperLog.continuousOn,
    fun x _ ↦ paperLog_pos x, ⟨Real.exp 1, (Real.exp_pos 1).le, ?_⟩, ?_⟩
  · have hdiff_log : DifferentiableOn ℝ Real.log (Set.Ici (Real.exp 1)) :=
      Real.differentiableOn_log.mono fun x (hx : Real.exp 1 ≤ x) ↦
        (lt_of_lt_of_le (Real.exp_pos 1) hx).ne'
    exact hdiff_log.congr fun x hx ↦ paperLog_of_exp_one_le hx
  · intro x hx y hy hxy
    simp only [Real.rpow_one]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have h1 : 1 ≤ paperLog x := one_le_paperLog x
    have h2 : paperLog x ≤ paperLog y := paperLog_monotone hxy.le
    calc x * paperLog x
        < y * paperLog x := mul_lt_mul_of_pos_right hxy (paperLog_pos x)
      _ ≤ y * paperLog y := mul_le_mul_of_nonneg_left h2 hy0

theorem isSlowlyVarying_inv_paperLog :
    IsSlowlyVarying (fun x : ℝ ↦ (paperLog x)⁻¹) := by
  simpa only [Real.rpow_neg_one] using isSlowlyVarying_paperLog_rpow (-1)

theorem isRegularSlowlyVarying_inv_paperLog :
    IsRegularSlowlyVarying (fun x : ℝ ↦ (paperLog x)⁻¹) 1 := by
  rw [isRegularSlowlyVarying_iff]
  refine ⟨isSlowlyVarying_inv_paperLog,
    (continuous_paperLog.inv₀ fun x ↦ (paperLog_pos x).ne').continuousOn,
    fun x _ ↦ inv_pos.mpr (paperLog_pos x), ⟨Real.exp 1, (Real.exp_pos 1).le, ?_⟩, ?_⟩
  · have hdiff_log : DifferentiableOn ℝ Real.log (Set.Ici (Real.exp 1)) :=
      Real.differentiableOn_log.mono fun x (hx : Real.exp 1 ≤ x) ↦
        ((Real.exp_pos 1).trans_le hx).ne'
    have hdiff_inv : DifferentiableOn ℝ (fun x ↦ (Real.log x)⁻¹) (Set.Ici (Real.exp 1)) := by
      refine hdiff_log.inv fun x (hx : Real.exp 1 ≤ x) ↦ ?_
      have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
      exact (Real.log_pos (he1.trans_le hx)).ne'
    exact hdiff_inv.congr fun x (hx : Real.exp 1 ≤ x) ↦ by rw [paperLog_of_exp_one_le hx]
  · have hmono_hi : StrictMonoOn (fun x : ℝ ↦ x * (paperLog x)⁻¹) (Set.Ici (Real.exp 1)) := by
      let f : ℝ → ℝ := fun x ↦ x / Real.log x
      let f' : ℝ → ℝ := fun x ↦ (Real.log x - 1) / (Real.log x) ^ 2
      have hf_cont : ContinuousOn f (Set.Ici (Real.exp 1)) := by
        refine continuousOn_id.div (Real.continuousOn_log.mono fun x (hx : Real.exp 1 ≤ x) ↦
          ((Real.exp_pos 1).trans_le hx).ne') fun x (hx : Real.exp 1 ≤ x) ↦ ?_
        have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
        exact (Real.log_pos (he1.trans_le hx)).ne'
      have hf_mono : StrictMonoOn f (Set.Ici (Real.exp 1)) := by
        refine strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Ici (Real.exp 1))
          hf_cont ?_ ?_
        · intro x hx
          rw [interior_Ici] at hx
          have hx_gt_e : Real.exp 1 < x := hx
          have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
          have hlog_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt_e
          have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog_gt1
          have hd : HasDerivAt f (f' x) x := by
            have h1 := (hasDerivAt_id x).div (Real.hasDerivAt_log hx_pos.ne') hlog_pos.ne'
            refine h1.congr_deriv ?_
            dsimp [f']
            field_simp [hx_pos.ne', hlog_pos.ne']
          exact hd.hasDerivWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx_gt_e : Real.exp 1 < x := hx
          have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
          have hlog_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt hx_pos).mpr hx_gt_e
          have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog_gt1
          dsimp [f']
          exact div_pos (sub_pos.mpr hlog_gt1) (sq_pos_of_pos hlog_pos)
      intro x hx y hy hxy
      have hfx : f x = x ^ (1 : ℝ) * (paperLog x)⁻¹ := by
        simp [f, paperLog_of_exp_one_le hx, div_eq_mul_inv]
      have hfy : f y = y ^ (1 : ℝ) * (paperLog y)⁻¹ := by
        simp [f, paperLog_of_exp_one_le hy, div_eq_mul_inv]
      simpa only [Real.rpow_one, hfx, hfy] using hf_mono hx hy hxy
    have hlog_le_one : ∀ x, x ≤ Real.exp 1 → paperLog x = 1 := by
      intro x hx
      rw [paperLog_apply, max_eq_right hx, Real.log_exp]
    intro x hx y hy hxy
    simp only [Real.rpow_one]
    rcases le_or_gt x (Real.exp 1) with hxe | hxe
    · rcases le_or_gt y (Real.exp 1) with hye | hye
      · rw [hlog_le_one x hxe, hlog_le_one y hye]
        simpa only [inv_one, mul_one] using hxy
      · have h1 : x * (paperLog x)⁻¹ ≤ Real.exp 1 * (paperLog (Real.exp 1))⁻¹ := by
          rw [hlog_le_one x hxe, hlog_le_one (Real.exp 1) le_rfl]
          simpa only [inv_one, mul_one] using hxe
        have h2 : Real.exp 1 * (paperLog (Real.exp 1))⁻¹ < y * (paperLog y)⁻¹ :=
          hmono_hi le_rfl hye.le hye
        exact h1.trans_lt h2
    · exact hmono_hi hxe.le (hxe.le.trans hxy.le) hxy

theorem isDeBruijnConjugate_inv_paperLog_paperLog :
    IsDeBruijnConjugate (fun x : ℝ ↦ (paperLog x)⁻¹) paperLog := by
  have h := isDeBruijnConjugate_paperLog_rpow (-1)
  have heq1 : (fun x : ℝ ↦ (paperLog x) ^ (-1 : ℝ)) = fun x : ℝ ↦ (paperLog x)⁻¹ := by
    ext x; rw [Real.rpow_neg_one]
  have heq2 : (fun x : ℝ ↦ (paperLog x) ^ (-(-1 : ℝ))) = paperLog := by
    ext x; simp [Real.rpow_one]
  rwa [heq1, heq2] at h

/-! ## Section 2: Counterexample to literal Theorem 4 at `p = 1` -/

/-- Marginal distribution for the `p = 1` counterexample to literal Theorem 4:
for `n ≥ 2`, `P(X_n = exp(n^2)) = n / exp(n^2)` and `P(X_n = 0) = 1 - n / exp(n^2)`;
for `n < 2`, `Measure.dirac 0`. -/
noncomputable def thm4CEWeight (n : ℕ) : ℝ :=
  (n : ℝ) / Real.exp ((n : ℝ) ^ 2)

private lemma thm4CEWeight_nonneg (n : ℕ) : 0 ≤ thm4CEWeight n := by
  dsimp [thm4CEWeight]
  positivity

private lemma exp_ge_two_pow {n : ℕ} : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h2 : (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h1 n
  simpa only [← Real.exp_nat_mul, mul_one] using h2

private lemma thm4CEWeight_le_quarter {n : ℕ} (hn : 2 ≤ n) :
    thm4CEWeight n ≤ 1 / 4 := by
  have h2 : 4 * (n : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by
    have hnat : 4 * n ≤ 2 ^ (n ^ 2) := by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hk2 : 2 ≤ k ^ 2 := by nlinarith
        have hpow_ge : 4 ≤ 2 ^ (k ^ 2) :=
          (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk2
        have hstep : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        have hpow_step : 2 ^ (2 * k + 1) ≥ 2 ^ 5 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 4 * (k + 1)
            = 4 * k + 4 := by ring
          _ ≤ 2 ^ (k ^ 2) + 2 ^ (k ^ 2) := Nat.add_le_add ih hpow_ge
          _ = 2 * 2 ^ (k ^ 2) := by ring
          _ ≤ 2 ^ (2 * k + 1) * 2 ^ (k ^ 2) :=
              Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (k ^ 2 + (2 * k + 1)) := by rw [← pow_add, add_comm]
          _ = 2 ^ ((k + 1) ^ 2) := by rw [hstep]
    exact_mod_cast hnat
  have hexp : (2 : ℝ) ^ (n ^ 2) ≤ Real.exp ((n : ℝ) ^ 2) := by
    have h := exp_ge_two_pow (n := n ^ 2)
    simpa only [Nat.cast_pow] using h
  have hn_le : 4 * (n : ℝ) ≤ Real.exp ((n : ℝ) ^ 2) := h2.trans hexp
  dsimp [thm4CEWeight]
  rw [div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma thm4CEWeight_le_one {n : ℕ} (hn : 2 ≤ n) : thm4CEWeight n ≤ 1 :=
  (thm4CEWeight_le_quarter hn).trans (by norm_num)

/-- The 1-dimensional marginal law of `X_n` in the `p = 1` counterexample to literal Theorem 4. -/
noncomputable def thm4CEMarginal (n : ℕ) : Measure ℝ :=
  if n < 2 then
    Measure.dirac (0 : ℝ)
  else
    ENNReal.ofReal (1 - thm4CEWeight n) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (thm4CEWeight n) • Measure.dirac (Real.exp ((n : ℝ) ^ 2))

theorem thm4CEMarginal_def (n : ℕ) :
    thm4CEMarginal n =
      if n < 2 then
        Measure.dirac (0 : ℝ)
      else
        ENNReal.ofReal (1 - thm4CEWeight n) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (thm4CEWeight n) • Measure.dirac (Real.exp ((n : ℝ) ^ 2)) := by rfl

theorem thm4CEMarginal_of_lt_two {n : ℕ} (hn : n < 2) :
    thm4CEMarginal n = Measure.dirac (0 : ℝ) := by
  simp [thm4CEMarginal, hn]

theorem thm4CEMarginal_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    thm4CEMarginal n =
      ENNReal.ofReal (1 - thm4CEWeight n) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (thm4CEWeight n) • Measure.dirac (Real.exp ((n : ℝ) ^ 2)) := by
  have hnot : ¬ n < 2 := by omega
  simp [thm4CEMarginal, hnot]

scoped instance instIsProbabilityMeasureThm4CEMarginal (n : ℕ) :
    IsProbabilityMeasure (thm4CEMarginal n) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [thm4CEMarginal_of_lt_two hn]
    infer_instance
  · refine ⟨?_⟩
    rw [thm4CEMarginal_of_two_le hn]
    have h1 : 0 ≤ 1 - thm4CEWeight n := sub_nonneg.mpr (thm4CEWeight_le_one hn)
    have h2 : 0 ≤ thm4CEWeight n := thm4CEWeight_nonneg n
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add h1 h2]
    ring_nf
    exact ENNReal.ofReal_one

/-- The product probability measure on `ℕ → ℝ` for the `p = 1` counterexample to literal
Theorem 4. -/
noncomputable def thm4CEMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi thm4CEMarginal

theorem thm4CEMeasure_def :
    thm4CEMeasure = Measure.infinitePi thm4CEMarginal := by rfl

scoped instance instIsProbabilityMeasureThm4CEMeasure :
    IsProbabilityMeasure thm4CEMeasure := by
  rw [thm4CEMeasure_def]
  infer_instance

/-- Coordinate random variables `X_n(ω) = ω n` on `(ℕ → ℝ, thm4CEMeasure)`. -/
def thm4CERV (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω n

@[simp]
theorem thm4CERV_apply (n : ℕ) (ω : ℕ → ℝ) : thm4CERV n ω = ω n := by rfl

theorem thm4CERV_def (n : ℕ) : thm4CERV n = fun ω : ℕ → ℝ ↦ ω n := by rfl

theorem measurable_thm4CERV (n : ℕ) : Measurable (thm4CERV n) :=
  measurable_pi_apply n

theorem thm4CE_iIndepFun : iIndepFun thm4CERV thm4CEMeasure := by
  rw [thm4CEMeasure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi thm4CEMarginal

theorem thm4CE_pairwise_indepFun :
    Pairwise fun i j ↦ IndepFun (thm4CERV i) (thm4CERV j) thm4CEMeasure :=
  fun _ _ hij ↦ thm4CE_iIndepFun.indepFun hij

private lemma thm4CEMeasure_real_preimage_two_le {n : ℕ} (hn : 2 ≤ n)
    {s : Set ℝ} (hs : MeasurableSet s) :
    thm4CEMeasure.real (thm4CERV n ⁻¹' s) =
      (1 - thm4CEWeight n) * s.indicator (fun _ ↦ (1 : ℝ)) 0 +
        thm4CEWeight n * s.indicator (fun _ ↦ (1 : ℝ)) (Real.exp ((n : ℝ) ^ 2)) := by
  have hmp := measurePreserving_eval_infinitePi thm4CEMarginal n
  have hpre : thm4CEMeasure (thm4CERV n ⁻¹' s) = thm4CEMarginal n s :=
    hmp.measure_preimage hs.nullMeasurableSet
  have h1 : 0 ≤ 1 - thm4CEWeight n := sub_nonneg.mpr (thm4CEWeight_le_one hn)
  have h2 : 0 ≤ thm4CEWeight n := thm4CEWeight_nonneg n
  simp only [Measure.real, hpre, thm4CEMarginal_of_two_le hn, add_apply, smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  have hne : ∀ (c x : ℝ), ENNReal.ofReal c * s.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ := by
    intro c x
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [ENNReal.toReal_add (hne _ _) (hne _ _)]
  have hind_toReal : ∀ x : ℝ, (s.indicator (1 : ℝ → ℝ≥0∞) x).toReal =
      s.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, hind_toReal]

private lemma integrable_thm4CEMarginal_comp (n : ℕ) {f : ℝ → ℝ} (_hf : Measurable f) :
    Integrable f (thm4CEMarginal n) := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [thm4CEMarginal_of_lt_two hn]
    exact integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  · have hd0 : Integrable f (Measure.dirac (0 : ℝ)) :=
      integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
    have hd1 : Integrable f (Measure.dirac (Real.exp ((n : ℝ) ^ 2))) :=
      integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
    rw [thm4CEMarginal_of_two_le hn]
    exact (hd0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hd1.smul_measure ENNReal.ofReal_ne_top)

private lemma thm4CE_integrable_comp (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ f (thm4CERV n ω)) thm4CEMeasure := by
  have hmp := measurePreserving_eval_infinitePi thm4CEMarginal n
  exact hmp.integrable_comp_of_integrable (integrable_thm4CEMarginal_comp n hf)

private lemma integral_thm4CE_comp_lt_two {n : ℕ} (hn : n < 2)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (thm4CERV n ω) ∂thm4CEMeasure = f 0 := by
  have hmp := measurePreserving_eval_infinitePi thm4CEMarginal n
  have heq : ∫ ω, f (thm4CERV n ω) ∂thm4CEMeasure = ∫ x, f x ∂(thm4CEMarginal n) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable]
    rfl
  rw [heq, thm4CEMarginal_of_lt_two hn, integral_dirac]

private lemma integral_thm4CE_comp_two_le {n : ℕ} (hn : 2 ≤ n)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (thm4CERV n ω) ∂thm4CEMeasure =
      (1 - thm4CEWeight n) * f 0 + thm4CEWeight n * f (Real.exp ((n : ℝ) ^ 2)) := by
  have hmp := measurePreserving_eval_infinitePi thm4CEMarginal n
  have heq : ∫ ω, f (thm4CERV n ω) ∂thm4CEMeasure = ∫ x, f x ∂(thm4CEMarginal n) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable]
    rfl
  rw [heq, thm4CEMarginal_of_two_le hn]
  have hd0 : Integrable f (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hd1 : Integrable f (Measure.dirac (Real.exp ((n : ℝ) ^ 2))) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have h1 : 0 ≤ 1 - thm4CEWeight n := sub_nonneg.mpr (thm4CEWeight_le_one hn)
  have h2 : 0 ≤ thm4CEWeight n := thm4CEWeight_nonneg n
  rw [integral_add_measure (hd0.smul_measure ENNReal.ofReal_ne_top)
    (hd1.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]

theorem thm4CE_integrable (n : ℕ) : Integrable (thm4CERV n) thm4CEMeasure :=
  thm4CE_integrable_comp n measurable_id

theorem thm4CE_mean_eq {n : ℕ} :
    ∫ ω, thm4CERV n ω ∂thm4CEMeasure = if n < 2 then (0 : ℝ) else (n : ℝ) := by
  rcases lt_or_ge n 2 with hn | hn
  · simp only [hn, ↓reduceIte]
    have heq := integral_thm4CE_comp_lt_two hn measurable_id
    simpa only [id_eq] using heq
  · have hnot : ¬ n < 2 := by omega
    simp only [hnot, ↓reduceIte]
    have heq := integral_thm4CE_comp_two_le hn measurable_id
    simp only [id_eq, mul_zero, zero_add] at heq
    rw [heq, thm4CEWeight]
    field_simp [(Real.exp_pos ((n : ℝ) ^ 2)).ne']

private lemma thm4CE_weight_moment_eq {n : ℕ} (hn : 2 ≤ n) :
    ∫ ω, |thm4CERV n ω| * (paperLog |thm4CERV n ω|)⁻¹ ∂thm4CEMeasure = 1 / (n : ℝ) := by
  let φ : ℝ → ℝ := fun x ↦ |x| * (paperLog |x|)⁻¹
  have hφ_meas : Measurable φ :=
    continuous_abs.measurable.mul (measurable_paperLog.comp continuous_abs.measurable).inv
  have heq := integral_thm4CE_comp_two_le hn hφ_meas
  change ∫ ω, φ (thm4CERV n ω) ∂thm4CEMeasure = 1 / (n : ℝ)
  rw [heq]
  have h0 : φ 0 = 0 := by simp [φ]
  have hn2_ge_1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    nlinarith
  have hexp_ge_e : Real.exp 1 ≤ Real.exp ((n : ℝ) ^ 2) := Real.exp_le_exp.mpr hn2_ge_1
  have hexp_pos : 0 < Real.exp ((n : ℝ) ^ 2) := Real.exp_pos _
  have hlog : paperLog |Real.exp ((n : ℝ) ^ 2)| = (n : ℝ) ^ 2 := by
    rw [abs_of_pos hexp_pos, paperLog_of_exp_one_le hexp_ge_e, Real.log_exp]
  have hval : φ (Real.exp ((n : ℝ) ^ 2)) = Real.exp ((n : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
    dsimp [φ]
    rw [hlog, abs_of_pos hexp_pos, div_eq_mul_inv]
  rw [h0, mul_zero, zero_add, hval, thm4CEWeight]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  field_simp [hn_pos.ne', hexp_pos.ne']

private lemma thm4CE_weight_moment_lt_two {n : ℕ} (hn : n < 2) :
    ∫ ω, |thm4CERV n ω| * (paperLog |thm4CERV n ω|)⁻¹ ∂thm4CEMeasure = 0 := by
  let φ : ℝ → ℝ := fun x ↦ |x| * (paperLog |x|)⁻¹
  have hφ_meas : Measurable φ :=
    continuous_abs.measurable.mul (measurable_paperLog.comp continuous_abs.measurable).inv
  have heq := integral_thm4CE_comp_lt_two hn hφ_meas
  change ∫ ω, φ (thm4CERV n ω) ∂thm4CEMeasure = 0
  rw [heq]
  simp [φ]

theorem thm4CE_isTailUniformIntegrable :
    IsTailUniformIntegrable
      (fun n ω ↦ |thm4CERV n ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n ω| ^ (1 : ℝ)))⁻¹)
      thm4CEMeasure := by
  have hsim : (fun n ω ↦ |thm4CERV n ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n ω| ^ (1 : ℝ)))⁻¹) =
      fun n ω ↦ |thm4CERV n ω| * (paperLog |thm4CERV n ω|)⁻¹ := by
    ext n ω
    simp only [Real.rpow_one]
  rw [hsim, isTailUniformIntegrable_iff]
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ |thm4CERV n ω| * (paperLog |thm4CERV n ω|)⁻¹
  have hZ_meas : ∀ n : ℕ, Measurable (fun x : ℝ ↦ |x| * (paperLog |x|)⁻¹) := fun _ ↦
    continuous_abs.measurable.mul (measurable_paperLog.comp continuous_abs.measurable).inv
  have hZ_int : ∀ n ≥ 1, Integrable (Z n) thm4CEMeasure := fun n _ ↦
    thm4CE_integrable_comp n (hZ_meas n)
  have hZ_nn : ∀ n ω, 0 ≤ Z n ω := fun n ω ↦
    mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (paperLog_pos _).le)
  have hint_le_one : ∀ n : ℕ, ∫ ω, |Z n ω| ∂thm4CEMeasure ≤ 1 := by
    intro n
    have hZ_abs : (fun ω ↦ |Z n ω|) = Z n := funext fun ω ↦ abs_of_nonneg (hZ_nn n ω)
    rw [hZ_abs]
    rcases lt_or_ge n 2 with hn | hn
    · rw [thm4CE_weight_moment_lt_two hn]
      exact zero_le_one
    · rw [thm4CE_weight_moment_eq hn]
      have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
      exact div_le_one_of_le₀ hn_ge_one (zero_le_one.trans hn_ge_one)
  have hbdd : BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂thm4CEMeasure) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hint_le_one n.1⟩
  refine ⟨hZ_int, hbdd, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let M : ℕ := max N 1
  let A : ℝ := Real.exp ((M : ℝ) ^ 2)
  refine ⟨A, fun a ha ↦ ?_⟩
  have htail_bdd : BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦
      ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure ≤
        ∫ ω, |Z n.1 ω| ∂thm4CEMeasure :=
      setIntegral_le_integral (hZ_int n.1 n.2).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
    exact h1.trans (hint_le_one n.1)
  have htail_le : ⨆ n : {k : ℕ // 1 ≤ k},
      ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure ≤ 1 / ((N : ℝ) + 1) := by
    refine ciSup_le fun n ↦ ?_
    rcases lt_or_ge n.1 2 with hn2 | hn2
    · have h0 : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure ≤ 0 := by
        have h1 : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure ≤
            ∫ ω, |Z n.1 ω| ∂thm4CEMeasure :=
          setIntegral_le_integral (hZ_int n.1 n.2).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        have hZ_eq : ∫ ω, |Z n.1 ω| ∂thm4CEMeasure = 0 := by
          have hZ_abs : (fun ω ↦ |Z n.1 ω|) = Z n.1 :=
            funext fun ω ↦ abs_of_nonneg (hZ_nn n.1 ω)
          rw [hZ_abs, thm4CE_weight_moment_lt_two hn2]
        exact h1.trans_eq hZ_eq
      exact h0.trans (by positivity)
    · rcases le_or_gt n.1 M with hnM | hMn
      · have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos _) ha
        have hnull : thm4CEMeasure {ω | a < |Z n.1 ω|} = 0 := by
          have hs_meas : MeasurableSet {x : ℝ | a < |x| * (paperLog |x|)⁻¹} :=
            (isOpen_lt continuous_const
              (continuous_abs.mul ((continuous_paperLog.comp continuous_abs).inv₀
                fun x ↦ (paperLog_pos _).ne'))).measurableSet
          have hpre : {ω | a < |Z n.1 ω|} =
              thm4CERV n.1 ⁻¹' {x : ℝ | a < |x| * (paperLog |x|)⁻¹} := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Z,
              abs_of_nonneg (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (paperLog_pos _).le))]
          have hreal0 : thm4CEMeasure.real {ω | a < |Z n.1 ω|} = 0 := by
            rw [hpre, thm4CEMeasure_real_preimage_two_le hn2 hs_meas]
            have h0 : (0 : ℝ) ∉ {x : ℝ | a < |x| * (paperLog |x|)⁻¹} := by
              simp only [Set.mem_ofPred_eq, abs_zero, zero_mul, not_lt]
              exact ha_pos.le
            have h1 : Real.exp ((n.1 : ℝ) ^ 2) ∉ {x : ℝ | a < |x| * (paperLog |x|)⁻¹} := by
              simp only [Set.mem_ofPred_eq, abs_of_pos (Real.exp_pos _), not_lt]
              have hexp_le : Real.exp ((n.1 : ℝ) ^ 2) ≤ A := by
                refine Real.exp_le_exp.mpr ?_
                have hcast : (n.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
                have hn0 : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg n.1
                exact sq_le_sq' (by linarith only [hn0, hcast]) hcast
              have hinv_le : (paperLog (Real.exp ((n.1 : ℝ) ^ 2)))⁻¹ ≤ 1 := by
                rw [inv_le_one₀ (paperLog_pos _)]
                exact one_le_paperLog _
              calc Real.exp ((n.1 : ℝ) ^ 2) * (paperLog (Real.exp ((n.1 : ℝ) ^ 2)))⁻¹
                  ≤ Real.exp ((n.1 : ℝ) ^ 2) * 1 :=
                    mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
                _ = Real.exp ((n.1 : ℝ) ^ 2) := mul_one _
                _ ≤ A := hexp_le
                _ ≤ a := ha
            simp [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1]
          have hne_top : thm4CEMeasure {ω | a < |Z n.1 ω|} ≠ ⊤ := measure_ne_top _ _
          exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right hne_top
        rw [setIntegral_measure_zero _ hnull]
        positivity
      · have hn_ge_N1 : N + 1 ≤ n.1 := lt_of_le_of_lt (le_max_left N 1) hMn
        have h1 : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure ≤
            ∫ ω, |Z n.1 ω| ∂thm4CEMeasure :=
          setIntegral_le_integral (hZ_int n.1 n.2).abs
            (Eventually.of_forall fun _ ↦ abs_nonneg _)
        have hZ_eq : ∫ ω, |Z n.1 ω| ∂thm4CEMeasure = 1 / (n.1 : ℝ) := by
          have hZ_abs : (fun ω ↦ |Z n.1 ω|) = Z n.1 :=
            funext fun ω ↦ abs_of_nonneg (hZ_nn n.1 ω)
          rw [hZ_abs, thm4CE_weight_moment_eq hn2]
        have hdiv : 1 / (n.1 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast hn_ge_N1
        exact h1.trans (hZ_eq.le.trans hdiv)
  have hnonneg : 0 ≤ ⨆ n : {k : ℕ // 1 ≤ k},
      ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂thm4CEMeasure := by
    have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
    refine le_ciSup_of_le htail_bdd ⟨1, le_rfl⟩ ?_
    exact setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦ abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact htail_le.trans_lt hN

theorem thm4CE_uniformIntegrable :
    UniformIntegrable (fun n : {k : ℕ // 1 ≤ k} ↦ fun ω ↦
      |thm4CERV n.1 ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n.1 ω| ^ (1 : ℝ)))⁻¹) 1 thm4CEMeasure :=
  (uniformIntegrable_iff_isTailUniformIntegrable
    (fun n ω ↦ |thm4CERV n ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n ω| ^ (1 : ℝ)))⁻¹)).mpr
    thm4CE_isTailUniformIntegrable

private lemma thm4CE_sum_weights_le :
    ∀ n : ℕ, ∑ i ∈ Finset.Icc 2 n, thm4CEWeight i ≤ (1 / 2 : ℝ) := by
  intro n
  have hbound : ∀ k : ℕ, 2 ≤ k → thm4CEWeight k ≤ (1 / 2 : ℝ) ^ k := by
    intro k hk
    have hpow_le : (k : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k ^ 2) := by
      have hnat : k * 2 ^ k ≤ 2 ^ (k ^ 2) := by
        have h1 : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have h2 : k * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h1
        have h3 : 2 ^ k * 2 ^ k = 2 ^ (k + k) := (pow_add 2 k k).symm
        have h4 : k + k ≤ k ^ 2 := by
          have : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
          rw [sq]
          omega
        exact h2.trans (h3 ▸ Nat.pow_le_pow_right (by norm_num) h4)
      exact_mod_cast hnat
    have hexp : (2 : ℝ) ^ (k ^ 2) ≤ Real.exp ((k : ℝ) ^ 2) := by
      have h := exp_ge_two_pow (n := k ^ 2)
      simpa only [Nat.cast_pow] using h
    dsimp [thm4CEWeight]
    rw [one_div, inv_pow]
    have hpos1 : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two _
    have hpos2 : 0 < Real.exp ((k : ℝ) ^ 2) := Real.exp_pos _
    rw [← one_div, div_le_div_iff₀ hpos2 hpos1, one_mul]
    exact hpow_le.trans hexp
  have h1 : ∑ i ∈ Finset.Icc 2 n, thm4CEWeight i ≤
      ∑ i ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ i :=
    Finset.sum_le_sum fun i hi ↦ hbound i (Finset.mem_Icc.mp hi).1
  have h2 : ∑ i ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) := by
    rcases lt_or_ge n 2 with hn | hn
    · have hemp : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      norm_num
    · have hsum_geom : ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ (j + 2) =
          (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n - 1)) / (1 - 1 / 2) := by
        have h := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (n - 1)
        calc ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ (j + 2)
            = ∑ j ∈ Finset.range (n - 1), (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [pow_add]
                norm_num [mul_comm]
          _ = (1 / 4 : ℝ) * ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ j := by
                rw [← Finset.mul_sum]
          _ = (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (n - 1) - 1) / (1 / 2 - 1)) := by rw [h]
          _ = (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n - 1)) / (1 - 1 / 2) := by ring
      have hreidx : ∑ i ∈ Finset.Icc 2 n, (1 / 2 : ℝ) ^ i =
          ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ (j + 2) := by
        refine Finset.sum_bij (fun i _ ↦ i - 2) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range]
          have := Finset.mem_Icc.mp hi
          omega
        · intro a ha b hb hab
          have := Finset.mem_Icc.mp ha
          have := Finset.mem_Icc.mp hb
          omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have := (Finset.mem_Icc.mp hi).1
          congr 1; omega
      rw [hreidx, hsum_geom]
      have hsimp : (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n - 1)) / (1 - 1 / 2) =
          (1 / 2 : ℝ) - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by ring
      rw [hsimp]
      have hp_pos : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (n - 1) := by positivity
      linarith only [hp_pos]
  exact h1.trans h2

/-- **Counterexample to literal Theorem 4 at `p = 1`**:
with `p = 1`, `L(x) = (paperLog x)⁻¹`, `Ltilde(x) = paperLog x`, `(L, Ltilde)` is a de Bruijn
conjugate pair, both `IsRegularSlowlyVarying L 1` and `IsRegularSlowlyVarying Ltilde 1` hold,
`thm4CERV` are mutually independent on `thm4CEMeasure`, and `{|X_n| * L(|X_n|)}` is uniformly
integrable (`IsTailUniformIntegrable` and `UniformIntegrable`), yet the normalized maximal partial
sums `maximalCenteredMeanPartialSum / (n * paperLog n)` do not converge in probability to `0`. -/
theorem thm_sufficiency_for_stochastic_domination_5_counterexample_p_eq_one :
    IsDeBruijnConjugate (fun x : ℝ ↦ (paperLog x)⁻¹) paperLog ∧
    IsRegularSlowlyVarying (fun x : ℝ ↦ (paperLog x)⁻¹) 1 ∧
    IsRegularSlowlyVarying paperLog 1 ∧
    iIndepFun thm4CERV thm4CEMeasure ∧
    IsTailUniformIntegrable
      (fun n ω ↦ |thm4CERV n ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n ω| ^ (1 : ℝ)))⁻¹)
      thm4CEMeasure ∧
    UniformIntegrable (fun n : {k : ℕ // 1 ≤ k} ↦ fun ω ↦
      |thm4CERV n.1 ω| ^ (1 : ℝ) * (paperLog (|thm4CERV n.1 ω| ^ (1 : ℝ)))⁻¹) 1 thm4CEMeasure ∧
    ¬ TendstoInMeasure thm4CEMeasure
      (fun n ω ↦ maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω /
        ((n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  refine ⟨isDeBruijnConjugate_inv_paperLog_paperLog, isRegularSlowlyVarying_inv_paperLog,
    isRegularSlowlyVarying_paperLog, thm4CE_iIndepFun, thm4CE_isTailUniformIntegrable,
    thm4CE_uniformIntegrable, ?_⟩
  intro hlim
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hlim
  have hlim1 := hlim 1 zero_lt_one
  have hge_half : ∀ n ≥ 32, (1 / 2 : ℝ) ≤ thm4CEMeasure.real
      {ω | (1 : ℝ) < |maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω /
        ((n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ))|} := by
    intro n hn
    let E : Set (ℕ → ℝ) := ⋂ i ∈ Finset.Icc 2 n, {ω | thm4CERV i ω = 0}
    let B : Set (ℕ → ℝ) := ⋃ i ∈ Finset.Icc 2 n, {ω | thm4CERV i ω ≠ 0}
    have hB_meas : MeasurableSet B :=
      Finset.measurableSet_biUnion _ fun i _ ↦
        ((measurable_thm4CERV i) (MeasurableSet.singleton 0)).compl
    have hE_eq_compl : E = Bᶜ := by
      ext ω
      simp [E, B]
    have hB_le : thm4CEMeasure.real B ≤ 1 / 2 := by
      have h1 : thm4CEMeasure B ≤ ∑ i ∈ Finset.Icc 2 n, thm4CEMeasure {ω | thm4CERV i ω ≠ 0} :=
        measure_biUnion_finset_le _ _
      have h2 : thm4CEMeasure.real B ≤
          ∑ i ∈ Finset.Icc 2 n, thm4CEMeasure.real {ω | thm4CERV i ω ≠ 0} := by
        calc thm4CEMeasure.real B
            ≤ (∑ i ∈ Finset.Icc 2 n, thm4CEMeasure {ω | thm4CERV i ω ≠ 0}).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) h1
          _ = ∑ i ∈ Finset.Icc 2 n, thm4CEMeasure.real {ω | thm4CERV i ω ≠ 0} :=
              ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
      have h3 : ∀ i ∈ Finset.Icc 2 n,
          thm4CEMeasure.real {ω | thm4CERV i ω ≠ 0} = thm4CEWeight i := by
        intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hs : MeasurableSet {x : ℝ | x ≠ 0} := (MeasurableSet.singleton (0 : ℝ)).compl
        have hpre : {ω | thm4CERV i ω ≠ 0} = thm4CERV i ⁻¹' {x : ℝ | x ≠ 0} := rfl
        rw [hpre, thm4CEMeasure_real_preimage_two_le hi2 hs]
        have h0 : (0 : ℝ) ∉ {x : ℝ | x ≠ 0} := by simp
        have h1' : Real.exp ((i : ℝ) ^ 2) ∈ {x : ℝ | x ≠ 0} := (Real.exp_pos _).ne'
        rw [Set.indicator_of_notMem h0, Set.indicator_of_mem h1']
        ring
      calc thm4CEMeasure.real B
          ≤ ∑ i ∈ Finset.Icc 2 n, thm4CEMeasure.real {ω | thm4CERV i ω ≠ 0} := h2
        _ = ∑ i ∈ Finset.Icc 2 n, thm4CEWeight i := Finset.sum_congr rfl h3
        _ ≤ 1 / 2 := thm4CE_sum_weights_le n
    have hE_ge : 1 / 2 ≤ thm4CEMeasure.real E := by
      have hcomp : thm4CEMeasure.real E + thm4CEMeasure.real B = 1 := by
        rw [hE_eq_compl]
        have heq := measureReal_add_measureReal_compl (μ := thm4CEMeasure) hB_meas
        rw [probReal_univ] at heq
        linarith only [heq]
      linarith only [hcomp, hB_le]
    have hX1_ae : thm4CEMeasure {ω | thm4CERV 1 ω ≠ 0} = 0 := by
      have hmp := measurePreserving_eval_infinitePi thm4CEMarginal 1
      have hs : MeasurableSet {x : ℝ | x ≠ 0} := (MeasurableSet.singleton (0 : ℝ)).compl
      have hpre : {ω | thm4CERV 1 ω ≠ 0} = thm4CERV 1 ⁻¹' {x : ℝ | x ≠ 0} := rfl
      rw [hpre]
      change (Measure.infinitePi thm4CEMarginal) (Function.eval 1 ⁻¹' {x : ℝ | x ≠ 0}) = 0
      rw [hmp.measure_preimage hs.nullMeasurableSet, thm4CEMarginal_of_lt_two (by decide),
        Measure.dirac_apply' _ hs]
      simp
    let E0 : Set (ℕ → ℝ) := E ∩ {ω | thm4CERV 1 ω = 0}
    have hE0_ge : 1 / 2 ≤ thm4CEMeasure.real E0 := by
      have hsub_union : E ⊆ E0 ∪ {ω | thm4CERV 1 ω ≠ 0} := fun ω hω ↦ by
        by_cases h1 : thm4CERV 1 ω = 0
        · exact Or.inl ⟨hω, h1⟩
        · exact Or.inr h1
      have hmono : thm4CEMeasure.real E ≤
          thm4CEMeasure.real E0 + thm4CEMeasure.real {ω | thm4CERV 1 ω ≠ 0} :=
        (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
      have hreal_X1 : thm4CEMeasure.real {ω | thm4CERV 1 ω ≠ 0} = 0 := by
        change (thm4CEMeasure {ω | thm4CERV 1 ω ≠ 0}).toReal = 0
        rw [hX1_ae, ENNReal.toReal_zero]
      linarith only [hE_ge, hmono, hreal_X1]
    have hsub : E0 ⊆ {ω | (1 : ℝ) < |maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω /
        ((n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ))|} := by
      intro ω hω
      simp only [E0, E, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hω
      have hS_eq : centeredMeanPartialSum thm4CERV thm4CEMeasure n ω =
          -(∑ i ∈ Finset.Icc 2 n, (i : ℝ)) := by
        rw [centeredMeanPartialSum_apply]
        have hterm : ∀ i ∈ Finset.Icc 1 n,
            thm4CERV i ω - ∫ ω', thm4CERV i ω' ∂thm4CEMeasure =
              if i = 1 then 0 else -(i : ℝ) := by
          intro i hi
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
          rw [thm4CE_mean_eq]
          by_cases h1 : i = 1
          · subst h1
            rw [hω.2]
            simp
          · have hi2 : 2 ≤ i := by omega
            have hnot : ¬ i < 2 := by omega
            have hXi : thm4CERV i ω = 0 := hω.1 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1, hXi, zero_sub]
        rw [Finset.sum_congr rfl hterm]
        have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot1 : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
        rw [hIcc, Finset.sum_insert hnot1]
        simp only [↓reduceIte, zero_add]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hne1 : i ≠ 1 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
      have hsum_ge : (n : ℝ) ^ 2 / 4 ≤ ∑ i ∈ Finset.Icc 2 n, (i : ℝ) := by
        have hnat : n * (n + 1) = 2 * (∑ i ∈ Finset.Icc 1 n, i) := by
          have h := Finset.sum_range_id_mul_two (n + 1)
          have hIcc : ∑ i ∈ Finset.Icc 1 n, i = ∑ i ∈ Finset.range (n + 1), i := by
            have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
              ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
            rw [hsplit, Finset.sum_insert (by simp), zero_add]
          rw [hIcc]
          have hsub1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
          rw [hsub1] at h
          linarith only [h]
        have hcast : (n : ℝ) * ((n : ℝ) + 1) / 2 = ∑ i ∈ Finset.Icc 1 n, (i : ℝ) := by
          have h1 : ((n * (n + 1) : ℕ) : ℝ) = ((2 * ∑ i ∈ Finset.Icc 1 n, i : ℕ) : ℝ) :=
            congrArg Nat.cast hnat
          push_cast at h1
          linarith only [h1]
        have hsplit1 : ∑ i ∈ Finset.Icc 1 n, (i : ℝ) = 1 + ∑ i ∈ Finset.Icc 2 n, (i : ℝ) := by
          have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), Nat.cast_one]
        have hn32 : (32 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        have hn2 : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
        have hquad : (n : ℝ) ^ 2 / 4 ≤ (n : ℝ) * ((n : ℝ) + 1) / 2 - 1 := by
          have hsq : 4 ≤ (n : ℝ) * ((n : ℝ) + 2) := by
            have h1 : (32 : ℝ) * (32 + 2) ≤ (n : ℝ) * ((n : ℝ) + 2) :=
              mul_le_mul hn32 (by linarith only [hn32]) (by norm_num) (by linarith only [hn32])
            linarith only [h1]
          linarith only [hn2, hsq]
        linarith only [hquad, hcast, hsplit1]
      have hmax_ge : |centeredMeanPartialSum thm4CERV thm4CEMeasure n ω| ≤
          maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω := by
        rw [maximalCenteredMeanPartialSum_apply]
        exact abs_le_finsetMaxAbs (f := fun k ↦ centeredMeanPartialSum thm4CERV thm4CEMeasure k ω)
          (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < (n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ) := by
        simp only [Real.rpow_one]
        exact mul_pos hn_pos (paperLog_pos _)
      have hlog_lt : 4 * paperLog (n : ℝ) < (n : ℝ) := by
        have hne : Real.exp 1 ≤ (n : ℝ) := by
          have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
          have hn32 : (32 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith only [he, hn32]
        rw [paperLog_of_exp_one_le hne]
        have h4 : 4 * Real.log (n : ℝ) < (n : ℝ) := by
          have hexp : (n : ℝ) < Real.exp ((n : ℝ) / 4) := by
            have hn32 : (32 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have hquad : 1 + (n : ℝ) / 4 + ((n : ℝ) / 4) ^ 2 / 2 < Real.exp ((n : ℝ) / 4) := by
              have hexp_pos : 0 < (n : ℝ) / 4 := by linarith only [hn32]
              have hseries := Real.sum_le_exp_of_nonneg hexp_pos.le 4
              have hterm : ∑ i ∈ Finset.range 4, ((n : ℝ) / 4) ^ i / i.factorial =
                  1 + (n : ℝ) / 4 + ((n : ℝ) / 4) ^ 2 / 2 + ((n : ℝ) / 4) ^ 3 / 6 := by
                simp [Finset.sum_range_succ, Nat.factorial]
              rw [hterm] at hseries
              have h3_pos : 0 < ((n : ℝ) / 4) ^ 3 / 6 := by positivity
              linarith only [hseries, h3_pos]
            have hlin : (n : ℝ) ≤ 1 + (n : ℝ) / 4 + ((n : ℝ) / 4) ^ 2 / 2 := by
              have hm : (32 : ℝ) * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right hn32 hn_pos.le
              have hsq2 : ((n : ℝ) / 4) ^ 2 / 2 = (n : ℝ) * (n : ℝ) / 32 := by ring
              linarith only [hm, hsq2, hn_pos]
            exact hlin.trans_lt hquad
          have hlog := Real.log_lt_log hn_pos hexp
          rw [Real.log_exp] at hlog
          linarith only [hlog]
        exact h4
      have habs_S : (n : ℝ) ^ 2 / 4 ≤ |centeredMeanPartialSum thm4CERV thm4CEMeasure n ω| := by
        rw [hS_eq, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg i)]
        exact hsum_ge
      have hquot : 1 < maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω /
          ((n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ)) := by
        rw [one_lt_div hden_pos]
        simp only [Real.rpow_one]
        have h1 : (n : ℝ) * paperLog (n : ℝ) < (n : ℝ) ^ 2 / 4 := by
          have hmul := mul_lt_mul_of_pos_left hlog_lt hn_pos
          have hn2 : (n : ℝ) ^ 2 = (n : ℝ) * (n : ℝ) := sq (n : ℝ)
          linarith only [hmul, hn2]
        exact h1.trans_le (habs_S.trans hmax_ge)
      have hmax_nn : 0 ≤ maximalCenteredMeanPartialSum thm4CERV thm4CEMeasure n ω /
          ((n : ℝ) ^ (1 : ℝ) * (paperLog (n : ℝ)) ^ (1 : ℝ)) := by
        rw [maximalCenteredMeanPartialSum_apply]
        exact div_nonneg (finsetMaxAbs_nonneg _ _) hden_pos.le
      simp only [Set.mem_ofPred_eq, abs_of_nonneg hmax_nn]
      exact hquot
    exact hE0_ge.trans (measureReal_mono hsub)
  have h12 : (1 / 2 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hlim1 ?_
    filter_upwards [eventually_ge_atTop 32] with n hn
    exact hge_half n hn
  linarith only [h12]

/-! ## Section 3: Non-vacuity witness for repaired `p = 1` Theorem 4 -/

/-- Marginal distribution of a symmetric Rademacher random variable taking values `±1` with
probability `1 / 2` each. -/
noncomputable def rademacherMarginal (_n : ℕ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)

theorem rademacherMarginal_def (n : ℕ) :
    rademacherMarginal n =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) := by
  rfl

scoped instance instIsProbabilityMeasureRademacher (n : ℕ) :
    IsProbabilityMeasure (rademacherMarginal n) := by
  refine ⟨?_⟩
  simp only [rademacherMarginal, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [one_div, ENNReal.inv_two_add_inv_two]

/-- Product probability measure of i.i.d. symmetric Rademacher random variables on `ℕ → ℝ`. -/
noncomputable def rademacherMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi rademacherMarginal

theorem rademacherMeasure_def :
    rademacherMeasure = Measure.infinitePi rademacherMarginal := by rfl

scoped instance instIsProbabilityMeasureRademacherMeasure :
    IsProbabilityMeasure rademacherMeasure := by
  rw [rademacherMeasure_def]
  infer_instance

/-- Coordinate random variables `ω ↦ ω n` on `(ℕ → ℝ, rademacherMeasure)`. -/
def rademacherRV (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω n

@[simp]
theorem rademacherRV_apply (n : ℕ) (ω : ℕ → ℝ) : rademacherRV n ω = ω n := by rfl

theorem rademacherRV_def (n : ℕ) : rademacherRV n = fun ω : ℕ → ℝ ↦ ω n := by rfl

/-- **Non-vacuity witness for `thm_sufficiency_for_stochastic_domination_5_of_p_eq_one`**:
i.i.d. symmetric Rademacher random variables with `L = Ltilde = 1` jointly satisfy all hypotheses
of the repaired `p = 1` theorem, and its normalized maximal partial sums converge in probability
to `0`. -/
theorem thm_sufficiency_for_stochastic_domination_5_nonvacuous :
    IsDeBruijnConjugate (fun _ : ℝ ↦ (1 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
    IsRegularSlowlyVarying (fun _ : ℝ ↦ (1 : ℝ)) 1 ∧
    MonotoneOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) ∧
    (Pairwise fun i j ↦ IndepFun (rademacherRV i) (rademacherRV j) rademacherMeasure) ∧
    (∀ i, Measurable (rademacherRV i)) ∧
    IsTailUniformIntegrable (fun n ω ↦ |rademacherRV n ω| * (1 : ℝ)) rademacherMeasure ∧
    TendstoInMeasure rademacherMeasure
      (fun n ω ↦ maximalCenteredMeanPartialSum rademacherRV rademacherMeasure n ω /
        ((n : ℝ) * (1 : ℝ)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hind : Pairwise fun i j ↦ IndepFun (rademacherRV i) (rademacherRV j) rademacherMeasure :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi rademacherMarginal).indepFun hij
  have hmeas : ∀ i, Measurable (rademacherRV i) := fun i ↦ measurable_pi_apply i
  have hrad_int : ∀ n : ℕ,
      Integrable (fun ω ↦ |rademacherRV n ω| * (1 : ℝ)) rademacherMeasure := by
    intro n
    have hmp := measurePreserving_eval_infinitePi rademacherMarginal n
    have hm : Integrable (fun x : ℝ ↦ |x| * (1 : ℝ)) (rademacherMarginal n) := by
      have hd1 : Integrable (fun x : ℝ ↦ |x| * (1 : ℝ)) (Measure.dirac (1 : ℝ)) :=
        integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
      have hd2 : Integrable (fun x : ℝ ↦ |x| * (1 : ℝ)) (Measure.dirac (-1 : ℝ)) :=
        integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
      rw [rademacherMarginal]
      exact (hd1.smul_measure (by norm_num)).add_measure (hd2.smul_measure (by norm_num))
    exact hmp.integrable_comp_of_integrable hm
  have hae_le : ∀ n : ℕ, ∀ᵐ ω ∂rademacherMeasure, |rademacherRV n ω| * (1 : ℝ) ≤ 1 := by
    intro n
    have hmp := measurePreserving_eval_infinitePi rademacherMarginal n
    have hnull : rademacherMeasure {ω | ¬ (|rademacherRV n ω| * (1 : ℝ) ≤ 1)} = 0 := by
      have hs : MeasurableSet {x : ℝ | ¬ (|x| * (1 : ℝ) ≤ 1)} :=
        (isClosed_le (continuous_abs.mul continuous_const) continuous_const).measurableSet.compl
      have hpre : {ω | ¬ (|rademacherRV n ω| * (1 : ℝ) ≤ 1)} =
          rademacherRV n ⁻¹' {x : ℝ | ¬ (|x| * (1 : ℝ) ≤ 1)} := rfl
      rw [hpre]
      change (Measure.infinitePi rademacherMarginal)
        (Function.eval n ⁻¹' {x : ℝ | ¬ (|x| * (1 : ℝ) ≤ 1)}) = 0
      rw [hmp.measure_preimage hs.nullMeasurableSet, rademacherMarginal,
        add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
      have h1 : (1 : ℝ) ∉ {x : ℝ | ¬ (|x| * (1 : ℝ) ≤ 1)} := by simp
      have h2 : (-1 : ℝ) ∉ {x : ℝ | ¬ (|x| * (1 : ℝ) ≤ 1)} := by simp
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp
    exact ae_iff.mpr hnull
  have hui :
      IsTailUniformIntegrable (fun n ω ↦ |rademacherRV n ω| * (1 : ℝ)) rademacherMeasure := by
    rw [isTailUniformIntegrable_iff]
    refine ⟨fun n _ ↦ hrad_int n, ⟨1, ?_⟩, ?_⟩
    · rintro _ ⟨n, rfl⟩
      have h1 : ∫ ω, |(|rademacherRV n.1 ω| * (1 : ℝ))| ∂rademacherMeasure ≤
          ∫ _ω : ℕ → ℝ, (1 : ℝ) ∂rademacherMeasure := by
        refine integral_mono_ae (hrad_int n.1).abs (integrable_const 1) ?_
        filter_upwards [hae_le n.1] with ω hω
        rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) zero_le_one)]
      simpa using h1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
      symm
      have hzero : ∀ n : {k : ℕ // 1 ≤ k},
          ∫ ω in {ω | a < |(|rademacherRV n.1 ω| * (1 : ℝ))|},
            |(|rademacherRV n.1 ω| * (1 : ℝ))| ∂rademacherMeasure = 0 := by
        intro n
        have hsub : {ω | a < |(|rademacherRV n.1 ω| * (1 : ℝ))|} ⊆
            {ω | ¬ (|rademacherRV n.1 ω| * (1 : ℝ) ≤ 1)} := by
          intro ω hω
          have hnn : 0 ≤ |rademacherRV n.1 ω| * (1 : ℝ) :=
            mul_nonneg (abs_nonneg _) zero_le_one
          simp only [Set.mem_ofPred_eq, abs_of_nonneg hnn] at hω ⊢
          linarith only [ha, hω]
        have hnull : rademacherMeasure {ω | a < |(|rademacherRV n.1 ω| * (1 : ℝ))|} = 0 :=
          measure_mono_null hsub (ae_iff.mp (hae_le n.1))
        exact setIntegral_measure_zero _ hnull
      have heq0 : (fun n : {k : ℕ // 1 ≤ k} ↦
          ∫ ω in {ω | a < |(|rademacherRV n.1 ω| * (1 : ℝ))|},
            |(|rademacherRV n.1 ω| * (1 : ℝ))| ∂rademacherMeasure) = fun _ ↦ 0 :=
        funext hzero
      rw [heq0, ciSup_const]
  exact ⟨isDeBruijnConjugate_one_one, isRegularSlowlyVarying_const_one zero_lt_one,
    monotoneOn_const, hind, hmeas, hui,
    thm_sufficiency_for_stochastic_domination_5_of_p_eq_one isDeBruijnConjugate_one_one
      (isRegularSlowlyVarying_const_one zero_lt_one)
      (isRegularSlowlyVarying_const_one zero_lt_one)
      monotoneOn_const hind hmeas hui⟩

end Papers.arxiv_2208_00130
