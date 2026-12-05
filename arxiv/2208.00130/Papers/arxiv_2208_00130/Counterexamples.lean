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

public import Papers.arxiv_2208_00130.UniformIntegrability

/-!
# Logarithmic de Bruijn Conjugates and Example 5 (Moment-Bounded Counterexample)

This module formalizes the logarithmic de Bruijn conjugate calculation and Example 5 from Section 1
of Lê Văn Thành, *On weak laws of large numbers for maximal partial sums of pairwise independent
random variables* (`arXiv:2208.00130`):

1. `isDeBruijnConjugate_paperLog_rpow` and `isDeBruijnConjugate_paperLog_paperLog_rpow`
   (Section 1, lines 95–99): for every `γ : ℝ`, `x ↦ (paperLog x) ^ (-γ)` is a de Bruijn
   conjugate of `x ↦ (paperLog x) ^ γ`, and `x ↦ (paperLog (paperLog x)) ^ (-γ)` is a de Bruijn
   conjugate of `x ↦ (paperLog (paperLog x)) ^ γ`.
2. Example 5 (`example_moment_bounded_not_wlln`, Section 1, lines 317–338, Equations (1.17) and
   (1.18)): a concrete sequence of independent symmetric random variables on
   `(ℕ → ℝ, example5Measure p)` with uniformly bounded `p`-th moments (`1 ≤ p`, in particular
   `1 ≤ p < 2`) that is not uniformly integrable and fails the maximal weak law of large numbers.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

/-! ## Section 1: De Bruijn conjugate of `paperLog ^ γ` (Section 1, lines 95–99) -/

theorem continuous_paperLog : Continuous paperLog := by
  rw [show paperLog = fun x ↦ Real.log (max x (Real.exp 1)) from funext paperLog_apply]
  refine Continuous.log (continuous_id.max continuous_const) fun x ↦ ?_
  exact (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right x (Real.exp 1))).ne'

theorem measurable_paperLog : Measurable paperLog :=
  continuous_paperLog.measurable

private lemma tendsto_mul_paperLog_rpow_atTop (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (paperLog x) ^ γ) atTop atTop := by
  have hmeas : Measurable (fun x : ℝ ↦ (paperLog x) ^ γ) :=
    measurable_paperLog.pow_const γ
  have h1 := (isSlowlyVarying_paperLog_rpow γ).tendsto_rpow_mul_atTop hmeas zero_lt_one
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.rpow_one]

private lemma tendsto_log_log_div_log :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ y ^ (-1 : ℝ) * Real.log y) atTop (𝓝 0) :=
    isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log zero_lt_one
  have h2 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [Real.rpow_neg_one, inv_mul_eq_div]
  exact h2.comp Real.tendsto_log_atTop

private lemma tendsto_paperLog_mul_div (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ paperLog (x * (paperLog x) ^ γ) / paperLog x) atTop (𝓝 1) := by
  have hlim : Tendsto (fun x : ℝ ↦ 1 + γ * (Real.log (Real.log x) / Real.log x))
      atTop (𝓝 (1 + γ * 0)) :=
    tendsto_const_nhds.add (tendsto_log_log_div_log.const_mul γ)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    (tendsto_mul_paperLog_rpow_atTop γ).eventually_ge_atTop (Real.exp 1)] with x hx hmul
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog_ge : 1 ≤ Real.log x := by
    rw [← paperLog_of_exp_one_le hx]
    exact one_le_paperLog x
  have hlog_pos : 0 < Real.log x := zero_lt_one.trans_le hlog_ge
  rw [paperLog_of_exp_one_le hmul, paperLog_of_exp_one_le hx,
    Real.log_mul hx_pos.ne' (Real.rpow_pos_of_pos hlog_pos γ).ne',
    Real.log_rpow hlog_pos]
  field_simp [hlog_pos.ne']

private lemma tendsto_paperLog_rpow_mul_neg (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ (paperLog x) ^ γ * (paperLog (x * (paperLog x) ^ γ)) ^ (-γ))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ ↦ (paperLog (x * (paperLog x) ^ γ) / paperLog x) ^ (-γ))
      atTop (𝓝 ((1 : ℝ) ^ (-γ))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).tendsto.comp
      (tendsto_paperLog_mul_div γ)
  rw [Real.one_rpow] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  have h1 : 0 < paperLog x := paperLog_pos x
  have h2 : 0 < paperLog (x * (paperLog x) ^ γ) := paperLog_pos _
  rw [Real.div_rpow h2.le h1.le, div_eq_inv_mul, ← Real.rpow_neg h1.le, neg_neg]

/-- For every `γ : ℝ`, `x ↦ (paperLog x) ^ (-γ)` is a de Bruijn conjugate of
`x ↦ (paperLog x) ^ γ` (Section 1, lines 95–99). -/
theorem isDeBruijnConjugate_paperLog_rpow (γ : ℝ) :
    IsDeBruijnConjugate (fun x : ℝ ↦ (paperLog x) ^ γ)
      (fun x : ℝ ↦ (paperLog x) ^ (-γ)) := by
  rw [isDeBruijnConjugate_iff]
  refine ⟨isSlowlyVarying_paperLog_rpow γ, isSlowlyVarying_paperLog_rpow (-γ),
    tendsto_paperLog_rpow_mul_neg γ, ?_⟩
  simpa only [neg_neg] using tendsto_paperLog_rpow_mul_neg (-γ)

theorem isSlowlyVarying_paperLog_paperLog_rpow (γ : ℝ) :
    IsSlowlyVarying (fun x : ℝ ↦ (paperLog (paperLog x)) ^ γ) := by
  have hp_top : Tendsto paperLog atTop atTop := by
    rw [show paperLog = fun x ↦ Real.log (max x (Real.exp 1)) from funext paperLog_apply]
    exact Real.tendsto_log_atTop.comp (tendsto_atTop_mono (fun x ↦ le_max_left x _) tendsto_id)
  have h1 : IsSlowlyVarying (fun x : ℝ ↦ paperLog (paperLog x)) := by
    refine ⟨Eventually.of_forall fun x ↦ paperLog_pos _, fun c hc ↦ ?_⟩
    have hlog_div : Tendsto (fun x : ℝ ↦ paperLog (c * x) / paperLog x) atTop (𝓝 1) :=
      isSlowlyVarying_paperLog.tendsto_div hc
    have hnum : Tendsto (fun x : ℝ ↦ Real.log (paperLog (c * x) / paperLog x))
        atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hlog_div
    rw [Real.log_one] at hnum
    have hden : Tendsto (fun x : ℝ ↦ Real.log (paperLog x)) atTop atTop :=
      Real.tendsto_log_atTop.comp hp_top
    have hlim : Tendsto (fun x : ℝ ↦
        1 + Real.log (paperLog (c * x) / paperLog x) / Real.log (paperLog x))
        atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (hnum.div_atTop hden)
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    have hpc_top : Tendsto (fun x : ℝ ↦ paperLog (c * x)) atTop atTop :=
      hp_top.comp (tendsto_id.const_mul_atTop hc)
    filter_upwards [hp_top.eventually_ge_atTop (Real.exp 1),
      hpc_top.eventually_ge_atTop (Real.exp 1)] with x hpx hpcx
    have hpx_pos : 0 < paperLog x := paperLog_pos x
    have hpcx_pos : 0 < paperLog (c * x) := paperLog_pos (c * x)
    have hlog_ge : 1 ≤ Real.log (paperLog x) := by
      rw [← paperLog_of_exp_one_le hpx]
      exact one_le_paperLog _
    have hlog_pos : 0 < Real.log (paperLog x) := zero_lt_one.trans_le hlog_ge
    rw [paperLog_of_exp_one_le hpcx, paperLog_of_exp_one_le hpx]
    have hlog_div_eq : Real.log (paperLog (c * x) / paperLog x) =
        Real.log (paperLog (c * x)) - Real.log (paperLog x) :=
      Real.log_div hpcx_pos.ne' hpx_pos.ne'
    rw [hlog_div_eq]
    field_simp [hlog_pos.ne']
    ring
  exact h1.rpow_const γ

private lemma tendsto_mul_paperLog_paperLog_rpow_atTop (γ : ℝ) :
    Tendsto (fun x : ℝ ↦ x * (paperLog (paperLog x)) ^ γ) atTop atTop := by
  have hmeas : Measurable (fun x : ℝ ↦ (paperLog (paperLog x)) ^ γ) :=
    (measurable_paperLog.comp measurable_paperLog).pow_const γ
  have h1 := (isSlowlyVarying_paperLog_paperLog_rpow γ).tendsto_rpow_mul_atTop hmeas zero_lt_one
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  rw [Real.rpow_one]

private lemma tendsto_paperLog_paperLog_mul_div (γ : ℝ) :
    Tendsto (fun x : ℝ ↦
      paperLog (paperLog (x * (paperLog (paperLog x)) ^ γ)) / paperLog (paperLog x))
      atTop (𝓝 1) := by
  have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlog2_top : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    hlog_top.comp hlog_top
  have hlog_div : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y ^ (-1 : ℝ) * Real.log y) atTop (𝓝 0) :=
      isSlowlyVarying_log.tendsto_rpow_neg_mul_nhds_zero Real.measurable_log zero_lt_one
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    rw [Real.rpow_neg_one, inv_mul_eq_div]
  have hterm : Tendsto
      (fun x : ℝ ↦ γ * Real.log (Real.log (Real.log x)) / Real.log x) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦
        γ * (Real.log (Real.log (Real.log x)) / Real.log (Real.log x)) *
          (Real.log (Real.log x) / Real.log x))
        atTop (𝓝 (γ * 0 * 0)) :=
      ((tendsto_const_nhds.mul (hlog_div.comp hlog2_top)).mul (hlog_div.comp hlog_top))
    simp only [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with x hx
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hx_gt_e : Real.exp 1 < x := (Real.exp_lt_exp.mpr he1).trans hx
    have hlog_gt_e : Real.exp 1 < Real.log x :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx_gt_e)).mpr hx
    have hlog_pos : 0 < Real.log x := (Real.exp_pos 1).trans hlog_gt_e
    have hlog2_pos : 0 < Real.log (Real.log x) := by
      have h1 : 1 < Real.log (Real.log x) := (Real.lt_log_iff_exp_lt hlog_pos).mpr hlog_gt_e
      exact zero_lt_one.trans h1
    field_simp [hlog_pos.ne', hlog2_pos.ne']
  have hinner : Tendsto
      (fun x : ℝ ↦ 1 + γ * Real.log (Real.log (Real.log x)) / Real.log x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hterm
  rw [add_zero] at hinner
  have hlog_inner : Tendsto
      (fun x : ℝ ↦ Real.log (1 + γ * Real.log (Real.log (Real.log x)) / Real.log x))
      atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  rw [Real.log_one] at hlog_inner
  have hres : Tendsto
      (fun x : ℝ ↦ 1 + Real.log (1 + γ * Real.log (Real.log (Real.log x)) / Real.log x) /
        Real.log (Real.log x))
      atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (hlog_inner.div_atTop hlog2_top)
  rw [add_zero] at hres
  have hlim_aux : Tendsto
      (fun x : ℝ ↦ Real.log (Real.log x + γ * Real.log (Real.log (Real.log x))) /
        Real.log (Real.log x))
      atTop (𝓝 1) := by
    refine hres.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1),
      hinner.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hx hhalf
    have hlog_gt1 : 1 < Real.log x := (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hx)).mpr hx
    have hlog_pos : 0 < Real.log x := zero_lt_one.trans hlog_gt1
    have hlog2_pos : 0 < Real.log (Real.log x) := Real.log_pos hlog_gt1
    have hpos_arg : 0 < 1 + γ * Real.log (Real.log (Real.log x)) / Real.log x :=
      (by norm_num : (0 : ℝ) < 1 / 2).trans hhalf
    have heq_arg : Real.log x + γ * Real.log (Real.log (Real.log x)) =
        Real.log x * (1 + γ * Real.log (Real.log (Real.log x)) / Real.log x) := by
      field_simp [hlog_pos.ne']
    have hfac : Real.log (Real.log x + γ * Real.log (Real.log (Real.log x))) =
        Real.log (Real.log x) +
          Real.log (1 + γ * Real.log (Real.log (Real.log x)) / Real.log x) := by
      rw [heq_arg, Real.log_mul hlog_pos.ne' hpos_arg.ne']
    rw [hfac, add_div, div_self hlog2_pos.ne']
  have hmul_top := tendsto_mul_paperLog_paperLog_rpow_atTop γ
  refine hlim_aux.congr' ?_
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp (Real.exp 1))),
    hmul_top.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx hmul
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he2 : Real.exp 1 < Real.exp (Real.exp 1) := Real.exp_lt_exp.mpr he1
  have he3 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp 1)) := Real.exp_lt_exp.mpr he2
  have hx_e1 : Real.exp 1 ≤ x := (he2.trans he3).le.trans hx
  have hlog_x_ge : Real.exp (Real.exp 1) ≤ Real.log x := by
    rw [← Real.log_exp (Real.exp (Real.exp 1))]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hlog_x_ge_e : Real.exp 1 ≤ Real.log x := he2.le.trans hlog_x_ge
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx_e1
  have hlog2_ge : Real.exp 1 ≤ Real.log (Real.log x) := by
    rw [← Real.log_exp (Real.exp 1)]
    exact Real.log_le_log (Real.exp_pos _) hlog_x_ge
  have hlog2_pos : 0 < Real.log (Real.log x) := (Real.exp_pos 1).trans_le hlog2_ge
  have hpp : paperLog (paperLog x) = Real.log (Real.log x) := by
    rw [paperLog_of_exp_one_le hx_e1, paperLog_of_exp_one_le hlog_x_ge_e]
  have hmul_e1 : Real.exp 1 ≤ x * (Real.log (Real.log x)) ^ γ := by
    rw [← hpp]
    exact he2.le.trans hmul
  have hlog_mul_ge : Real.exp 1 ≤ Real.log (x * (Real.log (Real.log x)) ^ γ) := by
    rw [← Real.log_exp (Real.exp 1)]
    refine Real.log_le_log (Real.exp_pos _) ?_
    rw [← hpp]
    exact hmul
  rw [hpp, paperLog_of_exp_one_le hmul_e1, paperLog_of_exp_one_le hlog_mul_ge]
  have hrpow_pos : 0 < (Real.log (Real.log x)) ^ γ := Real.rpow_pos_of_pos hlog2_pos γ
  rw [Real.log_mul hx_pos.ne' hrpow_pos.ne', Real.log_rpow hlog2_pos]

private lemma tendsto_paperLog_paperLog_rpow_mul_neg (γ : ℝ) :
    Tendsto (fun x : ℝ ↦
      (paperLog (paperLog x)) ^ γ *
        (paperLog (paperLog (x * (paperLog (paperLog x)) ^ γ))) ^ (-γ))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun x : ℝ ↦
      (paperLog (paperLog (x * (paperLog (paperLog x)) ^ γ)) / paperLog (paperLog x)) ^ (-γ))
      atTop (𝓝 ((1 : ℝ) ^ (-γ))) :=
    (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero)).tendsto.comp
      (tendsto_paperLog_paperLog_mul_div γ)
  rw [Real.one_rpow] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
  have h1 : 0 < paperLog (paperLog x) := paperLog_pos _
  have h2 : 0 < paperLog (paperLog (x * (paperLog (paperLog x)) ^ γ)) := paperLog_pos _
  rw [Real.div_rpow h2.le h1.le, div_eq_inv_mul, ← Real.rpow_neg h1.le, neg_neg]

/-- For every `γ : ℝ`, `x ↦ (paperLog (paperLog x)) ^ (-γ)` is a de Bruijn conjugate of
`x ↦ (paperLog (paperLog x)) ^ γ` (Section 1, lines 95–99). -/
theorem isDeBruijnConjugate_paperLog_paperLog_rpow (γ : ℝ) :
    IsDeBruijnConjugate (fun x : ℝ ↦ (paperLog (paperLog x)) ^ γ)
      (fun x : ℝ ↦ (paperLog (paperLog x)) ^ (-γ)) := by
  rw [isDeBruijnConjugate_iff]
  refine ⟨isSlowlyVarying_paperLog_paperLog_rpow γ,
    isSlowlyVarying_paperLog_paperLog_rpow (-γ),
    tendsto_paperLog_paperLog_rpow_mul_neg γ, ?_⟩
  simpa only [neg_neg] using tendsto_paperLog_paperLog_rpow_mul_neg (-γ)

/-! ## Section 2: Pairwise-independent Paley-Zygmund lower bound for maxima -/

private lemma measureReal_sum_div_one_add_le_finsetMaxAbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i))
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (s : Finset ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i ∈ s, P.real {ω | c < |X i ω|}) / (1 + ∑ i ∈ s, P.real {ω | c < |X i ω|}) ≤
      P.real {ω | c < finsetMaxAbs s (fun i ↦ X i ω)} := by
  let t : Set ℝ := {x : ℝ | c < |x|}
  have ht : MeasurableSet t := (isOpen_lt continuous_const continuous_abs).measurableSet
  let A : ℕ → Set Ω := fun i ↦ X i ⁻¹' t
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ ht.preimage (hX i)
  let U : Set Ω := {ω | c < finsetMaxAbs s (fun i ↦ X i ω)}
  have hU_meas : MeasurableSet U :=
    (isOpen_lt continuous_const continuous_id).measurableSet.preimage
      (measurable_finsetMaxAbs s fun i _ ↦ hX i)
  have hU_eq : ∀ ω, ω ∈ U ↔ ∃ i ∈ s, ω ∈ A i := fun ω ↦ lt_finsetMaxAbs_iff hc
  let f : ℕ → Ω → ℝ := fun i ↦ (A i).indicator (fun _ ↦ (1 : ℝ))
  let N : Ω → ℝ := fun ω ↦ ∑ i ∈ s, f i ω
  let S : ℝ := ∑ i ∈ s, P.real (A i)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hf_int : ∀ i, Integrable (f i) P := fun i ↦
    (integrable_const (1 : ℝ)).indicator (hA i)
  have hN_int : Integrable N P := integrable_finsetSum s fun i _ ↦ hf_int i
  have hint_f : ∀ i, ∫ ω, f i ω ∂P = P.real (A i) := fun i ↦
    integral_indicator_one (hA i)
  have hint_N : ∫ ω, N ω ∂P = S := by
    dsimp [N, S]
    rw [integral_finsetSum s fun i _ ↦ hf_int i]
    exact Finset.sum_congr rfl fun i _ ↦ hint_f i
  have hprod_eq : ∀ i j ω, f i ω * f j ω = (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro i j ω
    dsimp [f]
    by_cases hi : ω ∈ A i <;> by_cases hj : ω ∈ A j <;> simp [hi, hj]
  have hN2_eq : ∀ ω, (N ω) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    dsimp [N]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hprod_eq i j ω
  have hN2_int : Integrable (fun ω ↦ (N ω) ^ 2) P := by
    rw [show (fun ω ↦ (N ω) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) ω from funext hN2_eq]
    exact integrable_finsetSum s fun i _ ↦ integrable_finsetSum s fun j _ ↦
      (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))
  have hint_N2_le : ∫ ω, (N ω) ^ 2 ∂P ≤ S + S ^ 2 := by
    have heq : ∫ ω, (N ω) ^ 2 ∂P = ∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j) := by
      rw [show (fun ω ↦ (N ω) ^ 2) =
        fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).indicator (fun _ ↦ (1 : ℝ)) ω from funext hN2_eq]
      rw [integral_finsetSum s fun i _ ↦ integrable_finsetSum s fun j _ ↦
        (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum s fun j _ ↦
        (integrable_const (1 : ℝ)).indicator ((hA i).inter (hA j))]
      refine Finset.sum_congr rfl fun j _ ↦ integral_indicator_one ((hA i).inter (hA j))
    rw [heq]
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        P.real (A i ∩ A j) ≤ (if j = i then P.real (A i) else 0) + P.real (A i) * P.real (A j) := by
      intro i _ j _
      by_cases hji : j = i
      · subst hji
        simp only [Set.inter_self, ↓reduceIte]
        exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg measureReal_nonneg)
      · simp only [hji, ↓reduceIte, zero_add]
        have hind_ij : IndepFun (X i) (X j) P := hind (Ne.symm hji)
        have hmeas_eq :=
          (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_ij) t t ht ht
        exact le_of_eq (by simp [A, Measure.real, hmeas_eq, ENNReal.toReal_mul])
    calc ∑ i ∈ s, ∑ j ∈ s, P.real (A i ∩ A j)
        ≤ ∑ i ∈ s, ∑ j ∈ s, ((if j = i then P.real (A i) else 0) + P.real (A i) * P.real (A j)) :=
          Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj
      _ = S + S ^ 2 := by
          dsimp [S]
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul]
  have hN_zero_of_notMem : ∀ ω, ω ∉ U → N ω = 0 := by
    intro ω hω
    rw [hU_eq] at hω
    push Not at hω
    exact Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hω i hi) _
  have hsq_id : ∀ ω,
      (P.real U * N ω - U.indicator (fun _ ↦ S) ω) ^ 2 =
        ((P.real U) ^ 2 * (N ω) ^ 2 - 2 * P.real U * S * N ω) +
          U.indicator (fun _ ↦ S ^ 2) ω := by
    intro ω
    by_cases hω : ω ∈ U
    · simp only [Set.indicator_of_mem hω]
      ring
    · have hN0 : N ω = 0 := hN_zero_of_notMem ω hω
      simp [Set.indicator_of_notMem hω, hN0]
  have hcs_nonneg : 0 ≤ P.real U * (P.real U * (∫ ω, (N ω) ^ 2 ∂P) - S ^ 2) := by
    have h1 : 0 ≤ ∫ ω, (P.real U * N ω - U.indicator (fun _ ↦ S) ω) ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hint_diff :
        Integrable (fun ω ↦ (P.real U) ^ 2 * (N ω) ^ 2 - 2 * P.real U * S * N ω) P :=
      (hN2_int.const_mul _).sub (hN_int.const_mul _)
    have hint_ind : Integrable (U.indicator (fun _ ↦ S ^ 2)) P :=
      (integrable_const (S ^ 2)).indicator hU_meas
    have h2 : ∫ ω, (P.real U * N ω - U.indicator (fun _ ↦ S) ω) ^ 2 ∂P =
        (P.real U) ^ 2 * (∫ ω, (N ω) ^ 2 ∂P) - 2 * P.real U * S * (∫ ω, N ω ∂P) +
          S ^ 2 * P.real U := by
      rw [show (fun ω ↦ (P.real U * N ω - U.indicator (fun _ ↦ S) ω) ^ 2) =
        fun ω ↦ ((P.real U) ^ 2 * (N ω) ^ 2 - 2 * P.real U * S * N ω) +
          U.indicator (fun _ ↦ S ^ 2) ω from funext hsq_id]
      rw [integral_add hint_diff hint_ind,
        integral_sub (hN2_int.const_mul _) (hN_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_indicator_const _ hU_meas, smul_eq_mul, mul_comm (P.real U) (S ^ 2)]
    rw [h2, hint_N] at h1
    linarith
  change S / (1 + S) ≤ P.real U
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
  · rw [← hS0, zero_div]
    exact measureReal_nonneg
  · have hPU_pos : 0 < P.real U := by
      by_contra hle
      have hPU0 : P.real U = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
      have hS_le : S ≤ ∑ _i ∈ s, P.real U := by
        refine Finset.sum_le_sum fun i hi ↦ measureReal_mono fun ω hω ↦ ?_
        rw [hU_eq]
        exact ⟨i, hi, hω⟩
      rw [hPU0, Finset.sum_const_zero] at hS_le
      linarith
    have hS2_le : S ^ 2 ≤ P.real U * (∫ ω, (N ω) ^ 2 ∂P) := by
      nlinarith
    have hS2_le' : S * S ≤ S * (P.real U * (1 + S)) := by
      calc S * S
          = S ^ 2 := by ring
        _ ≤ P.real U * (∫ ω, (N ω) ^ 2 ∂P) := hS2_le
        _ ≤ P.real U * (S + S ^ 2) :=
            mul_le_mul_of_nonneg_left hint_N2_le hPU_pos.le
        _ = S * (P.real U * (1 + S)) := by ring
    rw [div_le_iff₀ (by linarith)]
    exact le_of_mul_le_mul_left hS2_le' hS_pos

private lemma finsetMaxAbs_le_two_mul_maximalCenteredMeanPartialSum {Ω : Type*}
    [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hmean : ∀ i ≥ 1, ∫ ω', X i ω' ∂P = 0) (n : ℕ) (ω : Ω) :
    finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ X i ω) ≤
      2 * maximalCenteredMeanPartialSum X P n ω := by
  have hnonneg : 0 ≤ 2 * maximalCenteredMeanPartialSum X P n ω := by
    rw [maximalCenteredMeanPartialSum_apply]
    exact mul_nonneg zero_le_two (finsetMaxAbs_nonneg _ _)
  rw [finsetMaxAbs_le_iff hnonneg]
  intro j hj
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  have hpartial : ∀ k, centeredMeanPartialSum X P k ω = ∑ i ∈ Finset.Icc 1 k, X i ω := by
    intro k
    rw [centeredMeanPartialSum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hmean i (Finset.mem_Icc.mp hi).1, sub_zero]
  have hsplit : centeredMeanPartialSum X P j ω =
      centeredMeanPartialSum X P (j - 1) ω + X j ω := by
    rw [hpartial j, hpartial (j - 1)]
    have hIcc : Finset.Icc 1 j = insert j (Finset.Icc 1 (j - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : j ∉ Finset.Icc 1 (j - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, add_comm]
  have hj_le : |centeredMeanPartialSum X P j ω| ≤ maximalCenteredMeanPartialSum X P n ω := by
    rw [maximalCenteredMeanPartialSum_apply]
    exact abs_le_finsetMaxAbs (f := fun k ↦ centeredMeanPartialSum X P k ω) hj
  have hj1_le : |centeredMeanPartialSum X P (j - 1) ω| ≤
      maximalCenteredMeanPartialSum X P n ω := by
    rcases eq_or_lt_of_le hj1 with rfl | hj2
    · have h0 : centeredMeanPartialSum X P 0 ω = 0 := by
        rw [hpartial 0]
        rfl
      simp only [Nat.sub_self, h0, abs_zero]
      rw [maximalCenteredMeanPartialSum_apply]
      exact finsetMaxAbs_nonneg _ _
    · rw [maximalCenteredMeanPartialSum_apply]
      have hj1_ge : 1 ≤ j - 1 := by omega
      have hj1_le_n : j - 1 ≤ n := by omega
      exact abs_le_finsetMaxAbs (f := fun k ↦ centeredMeanPartialSum X P k ω)
        (Finset.mem_Icc.mpr ⟨hj1_ge, hj1_le_n⟩)
  have hX_eq : X j ω = centeredMeanPartialSum X P j ω -
      centeredMeanPartialSum X P (j - 1) ω := by linarith
  calc |X j ω|
      = |centeredMeanPartialSum X P j ω - centeredMeanPartialSum X P (j - 1) ω| := by rw [hX_eq]
    _ ≤ |centeredMeanPartialSum X P j ω| + |centeredMeanPartialSum X P (j - 1) ω| :=
        abs_sub _ _
    _ ≤ 2 * maximalCenteredMeanPartialSum X P n ω := by linarith

/-! ## Section 3: Example 5 (Section 1, lines 317–338, Equations (1.17) and (1.18)) -/

/-- The 1-dimensional marginal law of `X_n` in Example 5 (Section 1, line 321):
for `n ≥ 1`, `P(X_n = 0) = 1 - 1 / n` and `P(X_n = n ^ (1 / p)) = P(X_n = -n ^ (1 / p)) = 1 / (2 n)`
(with `Measure.dirac 0` at index `n = 0`). -/
noncomputable def example5Marginal (p : ℝ) (n : ℕ) : Measure ℝ :=
  if n = 0 then
    Measure.dirac (0 : ℝ)
  else
    ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac ((n : ℝ) ^ (1 / p)) +
      ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-((n : ℝ) ^ (1 / p)))

theorem example5Marginal_def (p : ℝ) (n : ℕ) :
    example5Marginal p n =
      if n = 0 then
        Measure.dirac (0 : ℝ)
      else
        ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac ((n : ℝ) ^ (1 / p)) +
          ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-((n : ℝ) ^ (1 / p))) := by
  rfl

@[simp]
theorem example5Marginal_zero (p : ℝ) :
    example5Marginal p 0 = Measure.dirac (0 : ℝ) := by
  simp [example5Marginal]

theorem example5Marginal_of_one_le (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    example5Marginal p n =
      ENNReal.ofReal (1 - 1 / (n : ℝ)) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac ((n : ℝ) ^ (1 / p)) +
        ENNReal.ofReal (1 / (2 * (n : ℝ))) • Measure.dirac (-((n : ℝ) ^ (1 / p))) := by
  have hne : n ≠ 0 := by omega
  simp [example5Marginal, hne]

scoped instance instIsProbabilityMeasureExample5Marginal (p : ℝ) (n : ℕ) :
    IsProbabilityMeasure (example5Marginal p n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [example5Marginal_zero]
    infer_instance
  · refine ⟨?_⟩
    rw [example5Marginal_of_one_le p hn]
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge
    have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_ge hn_pos.le)
    have h2 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h2]
    have hsum : 1 - 1 / (n : ℝ) + 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) = 1 := by
      field_simp [hn_pos.ne']
      ring
    rw [hsum, ENNReal.ofReal_one]

/-- The product probability measure `P = ⨂_{n : ℕ} example5Marginal p n` on `ℕ → ℝ`
for Example 5. -/
noncomputable def example5Measure (p : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (example5Marginal p)

theorem example5Measure_def (p : ℝ) :
    example5Measure p = Measure.infinitePi (example5Marginal p) := by rfl

scoped instance instIsProbabilityMeasureExample5Measure (p : ℝ) :
    IsProbabilityMeasure (example5Measure p) := by
  rw [example5Measure_def]
  infer_instance

/-- The coordinate random variables `X_n(ω) = ω n` on `(ℕ → ℝ, example5Measure p)` for
Example 5. -/
def example5RV (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω n

@[simp]
theorem example5RV_apply (n : ℕ) (ω : ℕ → ℝ) :
    example5RV n ω = ω n := by rfl

theorem example5RV_def (n : ℕ) :
    example5RV n = fun ω : ℕ → ℝ ↦ ω n := by rfl

theorem measurable_example5RV (n : ℕ) : Measurable (example5RV n) :=
  measurable_pi_apply n

theorem example5_iIndepFun (p : ℝ) :
    iIndepFun example5RV (example5Measure p) := by
  rw [example5Measure_def]
  exact TauCeti.Probability.iIndepFun_eval_infinitePi (example5Marginal p)

theorem example5_pairwise_indepFun (p : ℝ) :
    Pairwise fun i j ↦ IndepFun (example5RV i) (example5RV j) (example5Measure p) :=
  fun _ _ hij ↦ (example5_iIndepFun p).indepFun hij

private lemma example5Measure_real_preimage (p : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (example5Measure p).real (example5RV n ⁻¹' s) =
      (1 - 1 / (n : ℝ)) * s.indicator (fun _ ↦ (1 : ℝ)) 0 +
        (1 / (2 * (n : ℝ))) * s.indicator (fun _ ↦ (1 : ℝ)) ((n : ℝ) ^ (1 / p)) +
        (1 / (2 * (n : ℝ))) * s.indicator (fun _ ↦ (1 : ℝ)) (-((n : ℝ) ^ (1 / p))) := by
  have hmp := measurePreserving_eval_infinitePi (example5Marginal p) n
  have hpre : (example5Measure p) (example5RV n ⁻¹' s) = example5Marginal p n s :=
    hmp.measure_preimage hs.nullMeasurableSet
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge
  have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_ge hn_pos.le)
  have h2 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  simp only [Measure.real, hpre, example5Marginal_of_one_le p hn, add_apply,
    smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  have hne : ∀ (c : ℝ) (x : ℝ), ENNReal.ofReal c * s.indicator (1 : ℝ → ℝ≥0∞) x ≠ ⊤ := by
    intro c x
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    by_cases hx : x ∈ s <;> simp [hx]
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hne _ _, hne _ _⟩) (hne _ _),
    ENNReal.toReal_add (hne _ _) (hne _ _)]
  have hind_toReal : ∀ x : ℝ, (s.indicator (1 : ℝ → ℝ≥0∞) x).toReal =
      s.indicator (fun _ ↦ (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ s <;> simp [hx]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, hind_toReal]

private lemma integrable_example5Marginal_comp (p : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (_hf : Measurable f) :
    Integrable f (example5Marginal p n) := by
  have hd0 : Integrable f (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hd1 : Integrable f (Measure.dirac ((n : ℝ) ^ (1 / p))) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hd2 : Integrable f (Measure.dirac (-((n : ℝ) ^ (1 / p)))) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  rw [example5Marginal_of_one_le p hn]
  exact ((hd0.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hd1.smul_measure ENNReal.ofReal_ne_top)).add_measure
    (hd2.smul_measure ENNReal.ofReal_ne_top)

private lemma example5_integrable_comp (p : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun ω ↦ f (example5RV n ω)) (example5Measure p) := by
  have hmp := measurePreserving_eval_infinitePi (example5Marginal p) n
  exact hmp.integrable_comp_of_integrable (integrable_example5Marginal_comp p hn hf)

private lemma integral_example5_comp (p : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (example5RV n ω) ∂(example5Measure p) =
      (1 - 1 / (n : ℝ)) * f 0 +
        (1 / (2 * (n : ℝ))) * f ((n : ℝ) ^ (1 / p)) +
        (1 / (2 * (n : ℝ))) * f (-((n : ℝ) ^ (1 / p))) := by
  have hmp := measurePreserving_eval_infinitePi (example5Marginal p) n
  have heq : ∫ ω, f (example5RV n ω) ∂(example5Measure p) =
      ∫ x, f x ∂(example5Marginal p n) := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply n).aemeasurable
      hf.aestronglyMeasurable]
    rfl
  rw [heq, example5Marginal_of_one_le p hn]
  have hd0 : Integrable f (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hd1 : Integrable f (Measure.dirac ((n : ℝ) ^ (1 / p))) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hd2 : Integrable f (Measure.dirac (-((n : ℝ) ^ (1 / p)))) :=
    integrable_dirac (lt_top_iff_ne_top.mpr (by simp))
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_ge
  have h1 : 0 ≤ 1 - 1 / (n : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hn_ge hn_pos.le)
  have h2 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
  rw [integral_add_measure
    ((hd0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hd1.smul_measure ENNReal.ofReal_ne_top))
    (hd2.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hd0.smul_measure ENNReal.ofReal_ne_top)
      (hd1.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- Every `X_n` (`n ≥ 1`) in Example 5 is integrable. -/
theorem example5_integrable (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (example5RV n) (example5Measure p) :=
  example5_integrable_comp p hn measurable_id

/-- Every `X_n` (`n ≥ 1`) in Example 5 has zero expectation. -/
theorem example5_mean_zero (p : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, example5RV n ω ∂(example5Measure p) = 0 := by
  have heq := integral_example5_comp p hn measurable_id
  simp only [id_eq] at heq
  rw [heq]
  ring

/-- Every `|X_n| ^ p` (`n ≥ 1`, `0 < p`) in Example 5 has expectation `1` (Equation (1.17)). -/
theorem example5_moment_rpow_eq_one {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, |example5RV n ω| ^ p ∂(example5Measure p) = 1 := by
  have hmeas : Measurable (fun x : ℝ ↦ |x| ^ p) := continuous_abs.measurable.pow_const p
  have heq := integral_example5_comp p hn hmeas
  rw [heq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hrpow_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_p : ((n : ℝ) ^ (1 / p)) ^ p = (n : ℝ) := by
    rw [← Real.rpow_mul hn_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [abs_zero, Real.zero_rpow hp.ne', mul_zero, zero_add, abs_neg,
    abs_of_pos hrpow_pos, hrpow_p]
  field_simp [hn_pos.ne']
  ring

/-- Equation (1.17): `sup_{n ≥ 1} E[|X_n| ^ p] = 1 < ∞` for Example 5. -/
theorem example5_sup_moment_eq_one {p : ℝ} (hp : 0 < p) :
    (⨆ n : {k : ℕ // 1 ≤ k}, ∫ ω, |example5RV n.1 ω| ^ p ∂(example5Measure p)) = 1 := by
  have hconst : (fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |example5RV n.1 ω| ^ p ∂(example5Measure p)) =
      fun _ ↦ 1 := funext fun n ↦ example5_moment_rpow_eq_one hp n.2
  rw [hconst, ciSup_const]

/-- For every `a > 0`, `sup_{n ≥ 1} E[|X_n| ^ p 1(|X_n| ^ p > a)] = 1` in Example 5,
so `{|X_n| ^ p}` is neither tail uniformly integrable nor uniformly integrable. -/
theorem example5_sup_tail_moment_eq_one {p : ℝ} (hp : 0 < p) {a : ℝ} (ha : 0 < a) :
    (⨆ n : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | a < |example5RV n.1 ω| ^ p},
      |example5RV n.1 ω| ^ p ∂(example5Measure p)) = 1 := by
  have hle : ∀ n : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | a < |example5RV n.1 ω| ^ p},
      |example5RV n.1 ω| ^ p ∂(example5Measure p) ≤ 1 := by
    intro n
    have hint : Integrable (fun ω ↦ |example5RV n.1 ω| ^ p) (example5Measure p) :=
      example5_integrable_comp p n.2 (continuous_abs.measurable.pow_const p)
    have hset := setIntegral_le_integral (s := {ω | a < |example5RV n.1 ω| ^ p}) hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    exact hset.trans (le_of_eq (example5_moment_rpow_eq_one hp n.2))
  refine le_antisymm (ciSup_le hle) ?_
  obtain ⟨N, hN⟩ := exists_nat_gt a
  let n₀ : {k : ℕ // 1 ≤ k} := ⟨max N 1, le_max_right N 1⟩
  have ha_lt_n₀ : a < (n₀.1 : ℝ) := hN.trans_le (Nat.cast_le.mpr (le_max_left N 1))
  have hn₀_pos : (0 : ℝ) < (n₀.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hmeas_s : MeasurableSet {ω : ℕ → ℝ | a < |example5RV n₀.1 ω| ^ p} :=
    (isOpen_lt continuous_const continuous_id).measurableSet.preimage
      ((continuous_abs.measurable.pow_const p).comp (measurable_example5RV n₀.1))
  have hint_ind :
      ∫ ω in {ω | a < |example5RV n₀.1 ω| ^ p}, |example5RV n₀.1 ω| ^ p ∂(example5Measure p) =
        1 := by
    rw [← integral_indicator hmeas_s]
    have hfun : {ω : ℕ → ℝ | a < |example5RV n₀.1 ω| ^ p}.indicator
        (fun ω ↦ |example5RV n₀.1 ω| ^ p) =
        fun ω ↦ ({x : ℝ | a < |x| ^ p}.indicator (fun x ↦ |x| ^ p)) (example5RV n₀.1 ω) := by
      ext ω
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [hfun]
    have hf_meas : Measurable ({x : ℝ | a < |x| ^ p}.indicator (fun x : ℝ ↦ |x| ^ p)) :=
      (continuous_abs.measurable.pow_const p).indicator
        ((isOpen_lt continuous_const continuous_id).measurableSet.preimage
          (continuous_abs.measurable.pow_const p))
    rw [integral_example5_comp p n₀.2 hf_meas]
    have hrpow_pos : 0 < (n₀.1 : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn₀_pos _
    have hrpow_p : ((n₀.1 : ℝ) ^ (1 / p)) ^ p = (n₀.1 : ℝ) := by
      rw [← Real.rpow_mul hn₀_pos.le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hnot0 : (0 : ℝ) ∉ {x : ℝ | a < |x| ^ p} := by
      simp only [Set.mem_ofPred_eq, abs_zero, Real.zero_rpow hp.ne', not_lt]
      exact ha.le
    have hmem1 : (n₀.1 : ℝ) ^ (1 / p) ∈ {x : ℝ | a < |x| ^ p} := by
      simp only [Set.mem_ofPred_eq, abs_of_pos hrpow_pos, hrpow_p]
      exact ha_lt_n₀
    have hmem2 : -((n₀.1 : ℝ) ^ (1 / p)) ∈ {x : ℝ | a < |x| ^ p} := by
      simp only [Set.mem_ofPred_eq, abs_neg, abs_of_pos hrpow_pos, hrpow_p]
      exact ha_lt_n₀
    simp only [Set.indicator_of_notMem hnot0, Set.indicator_of_mem hmem1,
      Set.indicator_of_mem hmem2, mul_zero, zero_add, abs_neg, abs_of_pos hrpow_pos, hrpow_p]
    field_simp [hn₀_pos.ne']
    ring
  rw [← hint_ind]
  have hbdd : BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦
      ∫ ω in {ω | a < |example5RV n.1 ω| ^ p}, |example5RV n.1 ω| ^ p ∂(example5Measure p)) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact hle m⟩
  exact le_ciSup hbdd n₀

theorem example5_not_isTailUniformIntegrable {p : ℝ} (hp : 0 < p) :
    ¬ IsTailUniformIntegrable (fun n ω ↦ |example5RV n ω| ^ p) (example5Measure p) := by
  intro hui
  rw [isTailUniformIntegrable_iff] at hui
  have hconst : Tendsto (fun a : ℝ ↦ ⨆ n : {k : ℕ // 1 ≤ k},
      ∫ ω in {ω | a < |example5RV n.1 ω| ^ p}, |example5RV n.1 ω| ^ p ∂(example5Measure p))
      atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    exact (example5_sup_tail_moment_eq_one hp ha).symm
  have hlim : Tendsto (fun a : ℝ ↦ ⨆ n : {k : ℕ // 1 ≤ k},
      ∫ ω in {ω | a < |example5RV n.1 ω| ^ p}, |example5RV n.1 ω| ^ p ∂(example5Measure p))
      atTop (𝓝 0) := by
    simpa only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)] using hui.2.2
  exact one_ne_zero (tendsto_nhds_unique hconst hlim)

theorem example5_not_uniformIntegrable {p : ℝ} (hp : 0 < p) :
    ¬ UniformIntegrable
      (fun n : {k : ℕ // 1 ≤ k} ↦ fun ω ↦ |example5RV n.1 ω| ^ p) 1 (example5Measure p) := by
  intro hui
  have h1 := (uniformIntegrable_iff_isTailUniformIntegrable
    (fun n ω ↦ |example5RV n ω| ^ p)).mp hui
  exact example5_not_isTailUniformIntegrable hp h1

/-- **Equation (1.18)** of Example 5 (Section 1, lines 331–333): for `1 ≤ p` (in particular
`1 ≤ p < 2`), `0 < ε < 1 / 4`, and all `n ≥ 2`, `∑_{i=1}^n P(|X_i| > ε n^{1/p}) ≥ 1 / 2`. -/
theorem example5_sum_tail_ge_half {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {n : ℕ} (hn : 2 ≤ n) :
    (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n,
      (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let m : ℕ := Nat.ceil ((n : ℝ) / 2)
  have hm_ge : (n : ℝ) / 2 ≤ (m : ℝ) := Nat.le_ceil ((n : ℝ) / 2)
  have hm_le_n : m ≤ n := by
    refine Nat.ceil_le.mpr ?_
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hm1 : 1 ≤ m := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    exact Nat.one_le_cast.mp (hn1.trans hm_ge)
  have hterm : ∀ i ∈ Finset.Icc m n,
      (1 : ℝ) / (n : ℝ) ≤
        (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi_lo, hi_hi⟩
    have hi_ge_half : (n : ℝ) / 2 ≤ (i : ℝ) := hm_ge.trans (Nat.cast_le.mpr hi_lo)
    have hi1 : 1 ≤ i := hm1.trans hi_lo
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr hi1
    have hs : MeasurableSet {x : ℝ | ε * (n : ℝ) ^ (1 / p) < |x|} :=
      (isOpen_lt continuous_const continuous_abs).measurableSet
    have hpre : {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} =
        example5RV i ⁻¹' {x : ℝ | ε * (n : ℝ) ^ (1 / p) < |x|} := rfl
    rw [hpre, example5Measure_real_preimage p hi1 hs]
    have hpow_lt : ε * (n : ℝ) ^ (1 / p) < (i : ℝ) ^ (1 / p) := by
      have hn_le_2i : (n : ℝ) ≤ 2 * (i : ℝ) := by linarith
      have hr1 : (n : ℝ) ^ (1 / p) ≤ (2 * (i : ℝ)) ^ (1 / p) :=
        Real.rpow_le_rpow hn_pos.le hn_le_2i (one_div_nonneg.mpr hp_pos.le)
      have hr2 : (2 * (i : ℝ)) ^ (1 / p) = (2 : ℝ) ^ (1 / p) * (i : ℝ) ^ (1 / p) :=
        Real.mul_rpow zero_le_two hi_pos.le
      have h2_le_2 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
        have : (1 / p : ℝ) ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
        have h := Real.rpow_le_rpow_of_exponent_le one_le_two this
        rwa [Real.rpow_one] at h
      have hi_rpow_pos : 0 < (i : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hi_pos _
      calc ε * (n : ℝ) ^ (1 / p)
          ≤ ε * (2 * (i : ℝ) ^ (1 / p)) := by
            refine mul_le_mul_of_nonneg_left ?_ hε0.le
            calc (n : ℝ) ^ (1 / p)
                ≤ (2 : ℝ) ^ (1 / p) * (i : ℝ) ^ (1 / p) := by rw [← hr2]; exact hr1
              _ ≤ 2 * (i : ℝ) ^ (1 / p) := mul_le_mul_of_nonneg_right h2_le_2 hi_rpow_pos.le
        _ = (2 * ε) * (i : ℝ) ^ (1 / p) := by ring
        _ < 1 * (i : ℝ) ^ (1 / p) := mul_lt_mul_of_pos_right (by linarith) hi_rpow_pos
        _ = (i : ℝ) ^ (1 / p) := one_mul _
    have hnot0 : (0 : ℝ) ∉ {x : ℝ | ε * (n : ℝ) ^ (1 / p) < |x|} := by
      simp only [Set.mem_ofPred_eq, abs_zero, not_lt]
      exact mul_nonneg hε0.le (Real.rpow_nonneg hn_pos.le _)
    have hrpow_pos : 0 < (i : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hi_pos _
    have hmem1 : (i : ℝ) ^ (1 / p) ∈ {x : ℝ | ε * (n : ℝ) ^ (1 / p) < |x|} := by
      simp only [Set.mem_ofPred_eq, abs_of_pos hrpow_pos]
      exact hpow_lt
    have hmem2 : -((i : ℝ) ^ (1 / p)) ∈ {x : ℝ | ε * (n : ℝ) ^ (1 / p) < |x|} := by
      simp only [Set.mem_ofPred_eq, abs_neg, abs_of_pos hrpow_pos]
      exact hpow_lt
    simp only [Set.indicator_of_notMem hnot0, Set.indicator_of_mem hmem1,
      Set.indicator_of_mem hmem2, mul_zero, zero_add]
    have hsum_i : 1 / (2 * (i : ℝ)) * 1 + 1 / (2 * (i : ℝ)) * 1 = 1 / (i : ℝ) := by
      field_simp [hi_pos.ne']
      ring
    rw [hsum_i]
    exact one_div_le_one_div_of_le hi_pos (Nat.cast_le.mpr hi_hi)
  have hsub : Finset.Icc m n ⊆ Finset.Icc 1 n := by
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hi2⟩
    exact Finset.mem_Icc.mpr ⟨hm1.trans hi1, hi2⟩
  have hsum1 : ∑ i ∈ Finset.Icc m n, ((1 : ℝ) / (n : ℝ)) ≤
      ∑ i ∈ Finset.Icc 1 n,
        (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} := by
    calc ∑ i ∈ Finset.Icc m n, ((1 : ℝ) / (n : ℝ))
        ≤ ∑ i ∈ Finset.Icc m n,
            (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ i ∈ Finset.Icc 1 n,
            (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
  have hcard : (n : ℝ) / 2 ≤ ((Finset.Icc m n).card : ℝ) := by
    rw [Nat.card_Icc]
    have hle_cast : (n : ℝ) - (m : ℝ) + 1 ≤ ((n + 1 - m : ℕ) : ℝ) := by
      have h1 : m ≤ n + 1 := hm_le_n.trans (Nat.le_succ n)
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_one]
      linarith
    have hm_lt : (m : ℝ) < (n : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc (1 / 2 : ℝ)
      = ((n : ℝ) / 2) * (1 / (n : ℝ)) := by field_simp [hn_pos.ne']
    _ ≤ ((Finset.Icc m n).card : ℝ) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ∑ _i ∈ Finset.Icc m n, ((1 : ℝ) / (n : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.Icc 1 n,
          (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|} := hsum1

theorem example5_not_tendstoInMeasure_finsetMaxAbs {p : ℝ} (hp : 1 ≤ p) :
    ¬ TendstoInMeasure (example5Measure p)
      (fun n ω ↦ finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p))
      atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt]
  push Not
  refine ⟨(1 / 8 : ℝ), by norm_num, ?_⟩
  intro hlim
  have hge : ∀ n ≥ 2, (1 / 3 : ℝ) ≤
      (example5Measure p).real
        {ω | (1 / 8 : ℝ) <
          |finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p)|} := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnp_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn_pos _
    have hpz := measureReal_sum_div_one_add_le_finsetMaxAbs (fun i ↦ measurable_example5RV i)
      (example5_pairwise_indepFun p) (Finset.Icc 1 n)
      (c := (1 / 8 : ℝ) * (n : ℝ) ^ (1 / p)) (by positivity)
    have hsum := example5_sum_tail_ge_half hp (ε := (1 / 8 : ℝ)) (by norm_num) (by norm_num) hn
    have hset : {ω | (1 / 8 : ℝ) * (n : ℝ) ^ (1 / p) <
          finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω)} =
        {ω | (1 / 8 : ℝ) <
          |finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p)|} := by
      ext ω
      have hnn : 0 ≤ finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p) :=
        div_nonneg (finsetMaxAbs_nonneg _ _) hnp_pos.le
      simp only [Set.mem_ofPred_eq, abs_of_nonneg hnn, lt_div_iff₀ hnp_pos]
    rw [← hset]
    let S : ℝ := ∑ i ∈ Finset.Icc 1 n,
      (example5Measure p).real {ω | (1 / 8 : ℝ) * (n : ℝ) ^ (1 / p) < |example5RV i ω|}
    have hS13 : (1 / 3 : ℝ) ≤ S / (1 + S) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact hS13.trans hpz
  have h13 : (1 / 3 : ℝ) ≤ 0 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact hge n hn
  linarith

/-- **Example 5 (`example_moment_bounded_not_wlln`, Section 1, lines 317–338, Equations (1.17) and
(1.18))**: for every `1 ≤ p` (in particular `1 ≤ p < 2`), `(ℕ → ℝ, example5Measure p, example5RV)`
is a sequence of independent (hence pairwise independent) mean-zero random variables satisfying
`sup_{n ≥ 1} E[|X_n| ^ p] = 1 < ∞` (Equation (1.17)), for which `{|X_n| ^ p}` is not uniformly
integrable, Equation (1.18) holds, and the normalized maximal partial sums
`max_{1 ≤ j ≤ n} |∑_{i=1}^j X_i| / n^{1/p}` do not converge in probability to `0`. -/
theorem example_moment_bounded_not_wlln {p : ℝ} (hp1 : 1 ≤ p) :
    iIndepFun example5RV (example5Measure p) ∧
    (∀ n ≥ 1, Integrable (example5RV n) (example5Measure p)) ∧
    (∀ n ≥ 1, ∫ ω, example5RV n ω ∂(example5Measure p) = 0) ∧
    (⨆ n : {k : ℕ // 1 ≤ k}, ∫ ω, |example5RV n.1 ω| ^ p ∂(example5Measure p)) = 1 ∧
    ¬ UniformIntegrable
      (fun n : {k : ℕ // 1 ≤ k} ↦ fun ω ↦ |example5RV n.1 ω| ^ p) 1 (example5Measure p) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ n : ℕ, n ≥ 2 →
      (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.Icc 1 n,
        (example5Measure p).real {ω | ε * (n : ℝ) ^ (1 / p) < |example5RV i ω|}) ∧
    ¬ TendstoInMeasure (example5Measure p)
      (fun n ω ↦ maximalCenteredMeanPartialSum example5RV (example5Measure p) n ω /
        (n : ℝ) ^ (1 / p))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  refine ⟨example5_iIndepFun p, fun n hn ↦ example5_integrable p hn,
    fun n hn ↦ example5_mean_zero p hn, example5_sup_moment_eq_one hp_pos,
    example5_not_uniformIntegrable hp_pos,
    fun ε hε0 hε1 n hn ↦ example5_sum_tail_ge_half hp1 hε0 hε1 hn, ?_⟩
  intro hmax
  apply example5_not_tendstoInMeasure_finsetMaxAbs hp1
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hmax ⊢
  intro ε hε
  have hmax2 := hmax (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmax2
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnp_pos : 0 < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos hn_pos _
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hbound := finsetMaxAbs_le_two_mul_maximalCenteredMeanPartialSum
    (P := example5Measure p) (fun i hi ↦ example5_mean_zero p hi) n ω
  have hnn1 : 0 ≤ finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p) :=
    div_nonneg (finsetMaxAbs_nonneg _ _) hnp_pos.le
  have hnn2 : 0 ≤ maximalCenteredMeanPartialSum example5RV (example5Measure p) n ω /
      (n : ℝ) ^ (1 / p) := by
    rw [maximalCenteredMeanPartialSum_apply]
    exact div_nonneg (finsetMaxAbs_nonneg _ _) hnp_pos.le
  rw [abs_of_nonneg hnn1] at hω
  rw [abs_of_nonneg hnn2]
  have hdiv : finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p) ≤
      2 * (maximalCenteredMeanPartialSum example5RV (example5Measure p) n ω /
        (n : ℝ) ^ (1 / p)) := by
    calc finsetMaxAbs (Finset.Icc 1 n) (fun i ↦ example5RV i ω) / (n : ℝ) ^ (1 / p)
        ≤ (2 * maximalCenteredMeanPartialSum example5RV (example5Measure p) n ω) /
            (n : ℝ) ^ (1 / p) := div_le_div_of_nonneg_right hbound hnp_pos.le
      _ = 2 * (maximalCenteredMeanPartialSum example5RV (example5Measure p) n ω /
            (n : ℝ) ^ (1 / p)) := by ring
  linarith

end Papers.arxiv_2208_00130
