module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Layercake

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tail Integrals and Layer-Cake Bounds for Online Regenerative Learning

Tail-integration identities, source-statement counterexamples, and parametric upper bounds for
Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`).

## Main declarations
- `Papers.«arxiv-2209.08657».integral_sq_le_integral_tail`,
  `Papers.«arxiv-2209.08657».integral_le_sqrt_integral_sq`: layer-cake second-moment identity and
  `L¹ ≤ L²` bound on a probability space.
- `Papers.«arxiv-2209.08657».integral_exp_log_sub_mul_min_one_eq`,
  `Papers.«arxiv-2209.08657».not_lemma_A10_natural_log_at_two`,
  `Papers.«arxiv-2209.08657».lemma_A10_natural_log_le_three`,
  `Papers.«arxiv-2209.08657».lemma_A10_natural_log_le_two_of_three_le`,
  `Papers.«arxiv-2209.08657».lemma_A10_log2`: exact evaluation (`1 + 1 / log m`), counterexample
  at `m = 2`, and repaired bounds for natural and base-2 logarithms.
- `Papers.«arxiv-2209.08657».not_lemma_A11_natural_log_at_two_ten`,
  `Papers.«arxiv-2209.08657».lemma_A11_integral_le`,
  `Papers.«arxiv-2209.08657».lemma_A11_log2_integral_le`: counterexample at `(m, n) = (2, 10)`
  and uniform bounds (`≤ 4` for `Real.log`, `≤ 2` for `Real.logb 2`).
- `Papers.«arxiv-2209.08657».prop_B1_integral_le`,
  `Papers.«arxiv-2209.08657».prop_B3_integral_le`,
  `Papers.«arxiv-2209.08657».prop_B2_integral_le`,
  `Papers.«arxiv-2209.08657».prop_B4_integral_le`: onion-partition tail-integral propositions.
- `Papers.«arxiv-2209.08657».integral_min_one_exp_const_le`,
  `Papers.«arxiv-2209.08657».integral_min_one_mul_exp_div_le`,
  `Papers.«arxiv-2209.08657».integral_min_one_exp_mul_log_pow_le`,
  `Papers.«arxiv-2209.08657».integral_min_one_exp_mul_log_div_pow_le`: parametric master bounds
  scaling as `m * log m * log (log n) / n` with constants independent of `m, n`.

## Source correspondence

- First Appendix (`\label{A 10}`, `\label{A 11}`, lines 1806–1819), Second Appendix
  (`\label{B 1}`–`\label{B 4}`, lines 1839–1895), and Dual Convergence (lines 1465–1486).

## Formalization notes

- Under `Real.log`, `\label{A 10}` equals `1 + 1 / Real.log m`, exceeding `2` at `m = 2`; it is
  `≤ 3` for `m ≥ 2`, `≤ 2` for `m ≥ 3`, and `≤ 2` for all `m ≥ 2` under `Real.logb 2`.
- In `\label{A 11}`, for `x ≥ n` the inner argument `√m * log(n / x) ≤ 0` places
  `log(√m * log(n / x))` outside `(0, ∞)`, and even restricted to `(0, n)` where the inner
  logarithm is everywhere positive-argumented, the natural-log integral strictly exceeds `2` at
  `m = 2, n = 10` (`not_lemma_A11_natural_log_at_two_ten`); truncating to `Set.Ioo 0 n` gives
  `≤ 4` for `Real.log` and `≤ 2` for `Real.logb 2`.
-/

public section

open MeasureTheory Set Filter Topology Real

namespace Papers.arxiv_2209_08657

private lemma log_three_gt_109 : (109 : ℝ) / 100 < Real.log 3 := by
  have h3 : Real.log (3 : ℝ) = Real.log 2 + Real.log (1 + 1 / 2) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; norm_num
  linarith [Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 1 / 2), Real.log_two_gt_d9]

private lemma log_m_gt {m : ℕ} (hm : 2 ≤ m) : (2 : ℝ) / 3 < Real.log m :=
  (by linarith [Real.log_two_gt_d9] : (2 : ℝ) / 3 < Real.log 2).trans_le
    (Real.log_le_log (by positivity) (by exact_mod_cast hm))

private lemma mn_facts {m n : ℕ} (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    (2 : ℝ) ≤ m ∧ (3 : ℝ) ≤ n ∧ (m : ℝ) ≤ n ∧ (2 : ℝ) / 3 < Real.log m ∧
      (109 : ℝ) / 100 < Real.log n ∧ (1 : ℝ) / 12 < Real.log (Real.log n) ∧
      (1 : ℝ) / 18 < Real.log m * Real.log (Real.log n) ∧
      (1 : ℝ) / 9 ≤ (m : ℝ) * Real.log m * Real.log (Real.log n) := by
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left m 3) hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right m 3) hn
  have hlm := log_m_gt hm
  have hln := log_three_gt_109.trans_le (Real.log_le_log (by positivity) hn3)
  have hll3 : (1 : ℝ) / 12 < Real.log (Real.log 3) := lt_trans (by norm_num) (lt_trans
    (by linarith [Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 9 / 100)] :
      (18 : ℝ) / 209 < Real.log (1 + 9 / 100))
    (Real.log_lt_log (by positivity) (by linarith [log_three_gt_109])))
  have hlln : (1 : ℝ) / 12 < Real.log (Real.log n) := hll3.trans_le
    (Real.log_le_log (by linarith [log_three_gt_109]) (Real.log_le_log (by positivity) hn3))
  have h12 : (1 : ℝ) / 18 < Real.log m * Real.log (Real.log n) := by nlinarith
  exact ⟨hm2, hn3, hmn, hlm, hln, hlln, h12, by nlinarith⟩

private lemma log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1; linarith

private lemma integrableOn_Ioc_bound {f : ℝ → ℝ} {a b B : ℝ}
    (hf : Measurable f) (h0 : ∀ x ∈ Ioc a b, 0 ≤ f x) (hB : ∀ x ∈ Ioc a b, f x ≤ B) :
    IntegrableOn f (Ioc a b) := by
  refine Integrable.mono' (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne))
    hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (h0 x hx)]; exact hB x hx

private lemma setIntegral_Ioc_le_const {f : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b)
    (hf : Measurable f) (h0 : ∀ x ∈ Ioc a b, 0 ≤ f x) (hB : ∀ x ∈ Ioc a b, f x ≤ B) :
    ∫ x in Ioc a b, f x ≤ B * (b - a) := calc
  ∫ x in Ioc a b, f x ≤ ∫ _ in Ioc a b, B := setIntegral_mono_on (integrableOn_Ioc_bound hf h0 hB)
    (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hB
  _ = B * (b - a) := by
    rw [setIntegral_const, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_comm]

private lemma setIntegral_Ioc_split_gen {f : ℝ → ℝ} {M u₀ tail : ℝ}
    (hM : 0 ≤ M) (hu₀ : 0 ≤ u₀) (htail_nn : 0 ≤ tail) (hf : Measurable f)
    (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (h1 : ∀ u ∈ Ioc 0 M, f u ≤ 1)
    (hdom : u₀ < M → ∫ u in Ioc u₀ M, f u ≤ tail) :
    ∫ u in Ioc 0 M, f u ≤ u₀ + tail := by
  by_cases hMu : M ≤ u₀
  · exact (setIntegral_Ioc_le_const hM hf h0 h1).trans (by linarith)
  · push Not at hMu
    have hint := integrableOn_Ioc_bound hf h0 h1
    rw [(Ioc_union_Ioc_eq_Ioc hu₀ hMu.le).symm, setIntegral_union
      (disjoint_left.mpr fun _ hx hy ↦ (hx.2.trans_lt hy.1).false) measurableSet_Ioc
      (hint.mono_set (Ioc_subset_Ioc_right hMu.le)) (hint.mono_set (Ioc_subset_Ioc_left hu₀))]
    have hleft := setIntegral_Ioc_le_const hu₀ hf
      (fun u hu ↦ h0 u ⟨hu.1, hu.2.trans hMu.le⟩) (fun u hu ↦ h1 u ⟨hu.1, hu.2.trans hMu.le⟩)
    linarith [hdom hMu]

private lemma setIntegral_Ioc_split_bound {f g : ℝ → ℝ} {M u₀ tail : ℝ}
    (hM : 0 ≤ M) (hu₀ : 0 ≤ u₀) (htail_nn : 0 ≤ tail) (hf : Measurable f)
    (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (h1 : ∀ u ∈ Ioc 0 M, f u ≤ 1)
    (hg_int : IntegrableOn g (Ioi u₀)) (hg_nn : ∀ u, 0 ≤ g u)
    (hdom : ∀ u ∈ Ioc u₀ M, f u ≤ g u) (hg_eval : ∫ u in Ioi u₀, g u = tail) :
    ∫ u in Ioc 0 M, f u ≤ u₀ + tail :=
  setIntegral_Ioc_split_gen hM hu₀ htail_nn hf h0 h1 fun _ ↦ calc
    ∫ u in Ioc u₀ M, f u ≤ ∫ u in Ioc u₀ M, g u :=
      setIntegral_mono_on ((integrableOn_Ioc_bound hf h0 h1).mono_set (Ioc_subset_Ioc_left hu₀))
        (hg_int.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc hdom
    _ ≤ ∫ u in Ioi u₀, g u := setIntegral_mono_set hg_int
        (Eventually.of_forall hg_nn) Ioc_subset_Ioi_self.eventuallySubset
    _ = tail := hg_eval

private lemma setIntegral_Ioc_split_exp_le {f : ℝ → ℝ} {M u₀ B r : ℝ}
    (hM : 0 ≤ M) (hu₀ : 0 ≤ u₀) (hB : 0 ≤ B) (hr : 0 < r) (hf : Measurable f)
    (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (h1 : ∀ u ∈ Ioc 0 M, f u ≤ 1)
    (hdom : ∀ u ∈ Ioc u₀ M, f u ≤ B * Real.exp (-r * u)) :
    ∫ u in Ioc 0 M, f u ≤ u₀ + B * Real.exp (-r * u₀) / r := by
  have hderiv : ∀ x ∈ Ici u₀,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-r * y) / r) (Real.exp (-r * x)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul (-r)).exp.neg.div_const r).congr_deriv (by simp [hr.ne'])
  have htend : Tendsto (fun y : ℝ ↦ -Real.exp (-r * y) / r) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))).neg.div_const r
  have heval : ∫ x in Ioi u₀, Real.exp (-r * x) = Real.exp (-r * u₀) / r := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend]; ring
  exact setIntegral_Ioc_split_bound hM hu₀ (by positivity) hf h0 h1
    ((exp_neg_integrableOn_Ioi u₀ hr).const_mul B) (fun _ ↦ mul_nonneg hB (Real.exp_pos _).le)
    hdom (by rw [integral_const_mul, heval, mul_div_assoc])

private lemma setIntegral_Ioc_split_exp_sqrt_le {f : ℝ → ℝ} {M u₀ B r : ℝ}
    (hM : 0 ≤ M) (hu₀ : 0 ≤ u₀) (hB : 0 ≤ B) (hr : 0 < r) (hf : Measurable f)
    (h0 : ∀ u ∈ Ioc 0 M, 0 ≤ f u) (h1 : ∀ u ∈ Ioc 0 M, f u ≤ 1)
    (hdom : ∀ u ∈ Ioc u₀ M, f u ≤ B * Real.exp (-r * Real.sqrt u)) :
    ∫ u in Ioc 0 M, f u ≤
      u₀ + B * (2 * (r * Real.sqrt u₀ + 1) / r ^ 2 * Real.exp (-r * Real.sqrt u₀)) := by
  let F : ℝ → ℝ := fun u ↦ -2 * (r * Real.sqrt u + 1) / r ^ 2 * Real.exp (-r * Real.sqrt u)
  have hderiv : ∀ u ∈ Ioi u₀, HasDerivAt F (Real.exp (-r * Real.sqrt u)) u := fun u hu ↦ by
    have hu_pos : 0 < u := lt_of_le_of_lt hu₀ hu
    have hds := Real.hasDerivAt_sqrt hu_pos.ne'
    refine ((((hds.const_mul r).add_const 1).const_mul (-2) |>.div_const (r ^ 2)).mul
      (hds.const_mul (-r)).exp).congr_deriv ?_
    field_simp [hr.ne', (Real.sqrt_pos.mpr hu_pos).ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have h_lim : Tendsto (fun u : ℝ ↦ (r * Real.sqrt u + 1) * Real.exp (-r * Real.sqrt u))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ -(r / 2) * Real.sqrt u + 1) atTop atBot :=
        (tendsto_sqrt_atTop.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (half_pos hr))).atBot_add tendsto_const_nhds
      refine squeeze_zero_norm' ?_ (Real.tendsto_exp_atBot.comp h1)
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _
      rw [Real.norm_of_nonneg (by positivity)]
      have hmul := mul_le_mul (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1)
        (by linarith [Real.add_one_le_exp (r / 2 * Real.sqrt u)] :
          1 + r / 2 * Real.sqrt u ≤ Real.exp (r / 2 * Real.sqrt u))
        (by positivity) (Real.exp_pos 1).le
      rw [← Real.exp_add, add_comm 1] at hmul
      exact (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    rw [show F = fun u ↦ (-2 / r ^ 2) * ((r * Real.sqrt u + 1) * Real.exp (-r * Real.sqrt u)) by
      ext u; dsimp only [F]; ring]
    simpa using h_lim.const_mul (-2 / r ^ 2)
  have hcont : ContinuousWithinAt F (Ici u₀) u₀ := by dsimp only [F]; fun_prop
  have hg_int : IntegrableOn (fun u ↦ B * Real.exp (-r * Real.sqrt u)) (Ioi u₀) :=
    (integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend).const_mul
      B
  exact setIntegral_Ioc_split_bound hM hu₀ (by positivity) hf h0 h1 hg_int
    (fun _ ↦ mul_nonneg hB (Real.exp_pos _).le) hdom (by
      rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
        (fun _ _ ↦ (Real.exp_pos _).le) htend]; dsimp only [F]; ring)

/-- Layer-cake representation of the second moment of a bounded nonnegative measurable random
variable `X : Ω → ℝ`: `∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc 0 (B ^ 2), μ.real {ω | u < (X ω) ^ 2}`. -/
theorem integral_sq_le_integral_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B : ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω) (hX_le : ∀ ω, X ω ≤ B) :
    ∫ ω, (X ω) ^ 2 ∂μ = ∫ u in Ioc (0 : ℝ) (B ^ 2), μ.real {ω | u < (X ω) ^ 2} := by
  have hsq_le : ∀ ω, (X ω) ^ 2 ≤ B ^ 2 := fun ω ↦ pow_le_pow_left₀ (hX_nn ω) (hX_le ω) 2
  have hint : Integrable (fun ω ↦ (X ω) ^ 2) μ :=
    Integrable.mono' (integrable_const (B ^ 2)) (hX_meas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω)
  rw [hint.integral_eq_integral_Ioc_meas_le (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hsq_le)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (meas_le_ae_eq_meas_lt μ volume (fun ω ↦ (X ω) ^ 2))]
    with u hu
  exact congrArg ENNReal.toReal hu

/-- Second-moment expectation bound (`L¹ ≤ L²`) on a probability space for a bounded
nonnegative measurable random variable `X : Ω → ℝ`. -/
theorem integral_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {B : ℝ}
    (hX_meas : Measurable X) (hX_nn : ∀ ω, 0 ≤ X ω) (hX_le : ∀ ω, X ω ≤ B) :
    ∫ ω, X ω ∂μ ≤ Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) := by
  have hintX : Integrable X μ := Integrable.mono' (integrable_const B) hX_meas.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (hX_nn ω)]; exact hX_le ω)
  have hintX2 : Integrable (fun ω ↦ (X ω) ^ 2) μ := Integrable.mono' (integrable_const (B ^ 2))
    (hX_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hX_nn ω) (hX_le ω) 2)
  set m := ∫ ω, X ω ∂μ
  have hvar_nn : 0 ≤ ∫ ω, (X ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvar_expand : ∫ ω, (X ω - m) ^ 2 ∂μ = (∫ ω, (X ω) ^ 2 ∂μ) - m ^ 2 := by
    have h2m : Integrable (fun ω ↦ 2 * m * X ω) μ := hintX.const_mul (2 * m)
    have hsub : Integrable (fun ω ↦ X ω ^ 2 - 2 * m * X ω) μ := hintX2.sub h2m
    rw [show (fun ω ↦ (X ω - m) ^ 2) = fun ω ↦ (X ω ^ 2 - 2 * m * X ω) + m ^ 2 by ext ω; ring,
      integral_add hsub (integrable_const (m ^ 2)),
      integral_sub hintX2 h2m,
      show (fun ω ↦ 2 * m * X ω) = fun ω ↦ (2 * m) * X ω from rfl,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  exact (Real.le_sqrt (integral_nonneg hX_nn) (integral_nonneg fun _ ↦ sq_nonneg _)).mpr
    (by linarith)

private lemma integral_min_exp_linear_eq {L : ℝ} (hL : 0 < L) :
    ∫ x in Ioi (0 : ℝ), min (Real.exp (L - x * L)) 1 = 1 + 1 / L := by
  have hright_eq : EqOn (fun x : ℝ ↦ min (Real.exp (L - x * L)) 1)
      (fun x : ℝ ↦ Real.exp L * Real.exp (-L * x)) (Ioi 1) := fun x hx ↦ by
    dsimp only; rw [min_eq_left (Real.exp_le_one_iff.mpr
      (by nlinarith [show (1 : ℝ) < x from hx])), ← Real.exp_add]; congr 1; ring
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_Ioc_bound (by fun_prop) (fun _ _ ↦ le_min (Real.exp_pos _).le zero_le_one)
        (fun _ _ ↦ min_le_right _ _))
      (IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 1 hL).const_mul (Real.exp L))
        hright_eq.symm measurableSet_Ioi)]
  have hleft_val : ∫ x in Ioc (0 : ℝ) 1, min (Real.exp (L - x * L)) 1 = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦
        min_eq_right (Real.one_le_exp_iff.mpr (by nlinarith [hx.2]))),
      setIntegral_const, Measure.real, Real.volume_Ioc]; norm_num
  have hright_val : ∫ x in Ioi (1 : ℝ), min (Real.exp (L - x * L)) 1 = 1 / L := by
    have hderiv : ∀ x ∈ Ici (1 : ℝ),
        HasDerivAt (fun y : ℝ ↦ -Real.exp (-L * y) / L) (Real.exp (-L * x)) x := fun x _ ↦
      (((hasDerivAt_id x).const_mul (-L)).exp.neg.div_const L).congr_deriv (by simp [hL.ne'])
    have htend : Tendsto (fun y : ℝ ↦ -Real.exp (-L * y) / L) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hL))).neg.div_const L
    rw [setIntegral_congr_fun measurableSet_Ioi hright_eq, integral_const_mul,
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) htend]
    have hexp : Real.exp L * (0 - -Real.exp (-L * 1) / L) = Real.exp (L + -L * 1) / L := by
      rw [Real.exp_add]; ring
    rw [hexp]; simp
  rw [hleft_val, hright_val]

/-- Exact evaluation of the exponential-minimum tail integral for `m ≥ 2`:
`∫ x in Ioi 0, min (exp (log m - x * log m)) 1 = 1 + 1 / log m`. -/
theorem integral_exp_log_sub_mul_min_one_eq {m : ℕ} (hm : 2 ≤ m) :
    ∫ x in Ioi (0 : ℝ), min (Real.exp (Real.log m - x * Real.log m)) 1 = 1 + 1 / Real.log m :=
  integral_min_exp_linear_eq (Real.log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two hm))

/-- At `m = 2`, the natural-logarithm tail integral `∫_{0}^{∞} (exp(log 2 - x log 2) ∧ 1) dx`
equals `1 + 1 / log 2` and strictly exceeds `2` because `log 2 < 1`. -/
theorem not_lemma_A10_natural_log_at_two :
    2 < ∫ x in Ioi (0 : ℝ), min (Real.exp (Real.log (2 : ℕ) - x * Real.log (2 : ℕ))) 1 := by
  rw [integral_exp_log_sub_mul_min_one_eq (le_refl 2)]; push_cast
  linarith [(one_lt_div (Real.log_pos one_lt_two)).mpr
    (by linarith [Real.log_two_lt_d9] : Real.log 2 < 1)]

/-- Under natural logarithms, the tail integral `∫_{0}^{∞} (exp(log m - x log m) ∧ 1) dx`
is at most `3` for every `m ≥ 2`. -/
theorem lemma_A10_natural_log_le_three {m : ℕ} (hm : 2 ≤ m) :
    ∫ x in Ioi (0 : ℝ), min (Real.exp (Real.log m - x * Real.log m)) 1 ≤ 3 := by
  rw [integral_exp_log_sub_mul_min_one_eq hm]; have hlogm := log_m_gt hm
  linarith [(div_le_iff₀ (by linarith : 0 < Real.log m)).mpr
    (by nlinarith : (1 : ℝ) ≤ 2 * Real.log m)]

/-- Under natural logarithms, the tail integral `∫_{0}^{∞} (exp(log m - x log m) ∧ 1) dx`
is at most `2` for every `m ≥ 3` (since `log 3 > 1`). -/
theorem lemma_A10_natural_log_le_two_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ∫ x in Ioi (0 : ℝ), min (Real.exp (Real.log m - x * Real.log m)) 1 ≤ 2 := by
  rw [integral_exp_log_sub_mul_min_one_eq (by omega)]
  have hlogm := log_three_gt_109.trans_le
    (Real.log_le_log (by positivity) (by exact_mod_cast hm : (3 : ℝ) ≤ m))
  linarith [(div_le_iff₀ (by linarith : 0 < Real.log m)).mpr
    (by nlinarith : (1 : ℝ) ≤ 1 * Real.log m)]

/-- Under base-2 logarithms (`Real.logb 2`), the tail integral
`∫_{0}^{∞} (exp(log₂ m - x log₂ m) ∧ 1) dx` is at most `2` for all `m ≥ 2`. -/
theorem lemma_A10_log2 {m : ℕ} (hm : 2 ≤ m) :
    ∫ x in Ioi (0 : ℝ), min (Real.exp (Real.logb 2 m - x * Real.logb 2 m)) 1 ≤ 2 := by
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_ge_one : 1 ≤ Real.logb 2 m := by
    rw [Real.logb, le_div_iff₀ hl2_pos, one_mul]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hm)
  rw [integral_min_exp_linear_eq (lt_of_lt_of_le zero_lt_one hlogb_ge_one)]
  linarith [div_le_one_of_le₀ hlogb_ge_one (by positivity)]

private lemma lemma_A11_base_le {m n : ℕ} (hm : 2 ≤ m) (hn5 : 5 ≤ n) :
    (Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
      (Real.sqrt m * Real.log ((n : ℝ) / 3))) ^ m ≤
        (m : ℝ) * Real.log m * Real.log (Real.log n) := by
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn5_cast : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_div_pos : 0 < Real.log ((n : ℝ) / 3) := Real.log_pos (by linarith)
  have hlm := log_m_gt hm
  have hlln5 : (2 : ℝ) / 5 < Real.log (Real.log n) := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have h5 : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (1 + 1 / 4) := by
      rw [← h4, ← Real.log_mul (by positivity) (by positivity)]; norm_num
    have h125 := Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 1 / 4)
    have h15 : (2 : ℝ) / 5 < Real.log (1 + 1 / 2) := by
      have := Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 1 / 2); linarith
    exact h15.trans (Real.log_lt_log (by positivity)
      (by linarith [Real.log_le_log (by positivity) hn5_cast, Real.log_two_gt_d9]))
  have hr_ge : (8 : ℝ) / 15 ≤ (m : ℝ) * Real.log m * Real.log (Real.log n) := by
    have h1 : (4 : ℝ) / 3 ≤ (m : ℝ) * Real.log m := by nlinarith
    nlinarith
  by_cases hn8 : n ≤ 8
  · have hn8_cast : (n : ℝ) ≤ 8 := by exact_mod_cast hn8
    have hlog_div : Real.log ((n : ℝ) / 3) ≤ 1 :=
      (Real.log_le_log (div_pos hn_pos (by norm_num)) (by linarith)).trans
        (by rw [Real.log_lt_iff_lt_exp (by positivity)]; linarith [Real.exp_one_gt_d9] :
          Real.log (8 / 3 : ℝ) < 1).le
    have hexp_le : Real.exp (-3 * Real.log m * Real.log (Real.log n)) ≤ (m : ℝ)⁻¹ := by
      conv_rhs => rw [← Real.exp_log hm_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hbase : Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
        (Real.sqrt m * Real.log ((n : ℝ) / 3)) ≤ 1 / Real.sqrt 2 := calc
      _ ≤ (m : ℝ)⁻¹ * (Real.sqrt m * 1) := mul_le_mul hexp_le
          (mul_le_mul_of_nonneg_left hlog_div (Real.sqrt_nonneg _)) (by positivity) (by positivity)
      _ = 1 / Real.sqrt m := by
          have hsq := Real.mul_self_sqrt hm_pos.le
          field_simp [(Real.sqrt_pos.mpr hm_pos).ne']; linarith
      _ ≤ 1 / Real.sqrt 2 :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) (Real.sqrt_le_sqrt hm_cast)
    have hpow2 : (Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
        (Real.sqrt m * Real.log ((n : ℝ) / 3))) ^ m ≤ 1 / 2 := by
      rw [← (by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] :
        (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) / 2)]
      exact (pow_le_pow_left₀ (by positivity) hbase m).trans
        (pow_le_pow_of_le_one (by positivity) ((div_le_one (Real.sqrt_pos.mpr zero_lt_two)).mpr
          (Real.one_le_sqrt.mpr (by norm_num))) hm)
    linarith
  · push Not at hn8
    have hn9_cast : (9 : ℝ) ≤ n := by exact_mod_cast hn8
    have hlln : (3 : ℝ) / 4 < Real.log (Real.log n) := by
      have h_eq : Real.log (9 : ℝ) = 2 * Real.log 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; ring
      have h_decomp : Real.log 2 + Real.log (1 + 9 / 100) < Real.log (Real.log n) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_lt_log (by positivity)
          (by linarith [Real.log_le_log (by positivity) hn9_cast, log_three_gt_109])
      linarith [Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 9 / 100), Real.log_two_gt_d9]
    have hbase1 : Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
        (Real.sqrt m * Real.log ((n : ℝ) / 3)) ≤ 1 := by
      rw [show Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
          (Real.sqrt m * Real.log ((n : ℝ) / 3)) =
          Real.exp (-3 * Real.log m * Real.log (Real.log n) +
            Real.log (Real.sqrt m) + Real.log (Real.log ((n : ℝ) / 3))) by
        rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr hm_pos),
          Real.exp_log hlog_div_pos]; ring, Real.exp_le_one_iff]
      have hll_le := Real.log_le_log hlog_div_pos
        (Real.log_le_log (div_pos hn_pos (by norm_num)) (by linarith : (n : ℝ) / 3 ≤ n))
      have hlsqrt := Real.log_sqrt hm_pos.le
      nlinarith
    have h1_le : (1 : ℝ) ≤ (m : ℝ) * Real.log m * Real.log (Real.log n) := by
      have h1 : (4 : ℝ) / 3 ≤ (m : ℝ) * Real.log m := by nlinarith
      nlinarith
    exact ((pow_le_pow_left₀ (by positivity) hbase1 m).trans (one_pow m).le).trans h1_le

/-- Uniform upper bound (`≤ 4`) on the truncated logarithmic-exponential tail integral
for all `m ≥ 2` and `n ≥ max m 3` under natural logarithms. -/
theorem lemma_A11_integral_le {m n : ℕ} (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    ∫ x in Ioo (0 : ℝ) n,
      min 1 (Real.exp (-x * (m : ℝ) * Real.log m * Real.log (Real.log n)) *
        (Real.sqrt m * max (Real.log ((n : ℝ) / x)) 0) ^ m) ≤ 4 := by
  obtain ⟨_, hn3, _, _, _, _, _, hsc⟩ := mn_facts hm hn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [restrict_Ioo_eq_restrict_Ioc]
  by_cases hn4 : n ≤ 4
  · have hn4_cast : (n : ℝ) ≤ 4 := by exact_mod_cast hn4
    exact (setIntegral_Ioc_le_const hn_pos.le (by fun_prop)
      (fun _ _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) _)))
      (fun _ _ ↦ min_le_left _ _)).trans (by linarith)
  · push Not at hn4
    set r : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n)
    set B : ℝ := (Real.sqrt m * Real.log ((n : ℝ) / 3)) ^ m
    have hn5_cast : (5 : ℝ) ≤ n := by exact_mod_cast hn4
    have hsplit := setIntegral_Ioc_split_exp_le
      (f := fun x ↦ min 1 (Real.exp (-x * (m : ℝ) * Real.log m * Real.log (Real.log n)) *
        (Real.sqrt m * max (Real.log ((n : ℝ) / x)) 0) ^ m))
      (u₀ := 3) (B := B) (r := r) hn_pos.le (by norm_num)
      (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))) _)
      (by linarith) (by fun_prop)
      (fun _ _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) _)))
      (fun _ _ ↦ min_le_left _ _) (fun x hx ↦ by
        refine (min_le_right _ _).trans ?_
        have hx_pos : 0 < x := by linarith [hx.1]
        have hlog_le : max (Real.log ((n : ℝ) / x)) 0 ≤ Real.log ((n : ℝ) / 3) := by
          rw [max_eq_left (Real.log_nonneg ((one_le_div hx_pos).mpr hx.2))]
          exact Real.log_le_log (div_pos hn_pos hx_pos)
            (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hx.1.le)
        rw [show Real.exp (-x * (m : ℝ) * Real.log m * Real.log (Real.log n)) =
          Real.exp (-r * x) by congr 1; dsimp only [r]; ring, mul_comm B]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
          (le_max_right _ _)) (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) m)
          (Real.exp_pos _).le)
    have hB_tail : B * Real.exp (-r * 3) / r ≤ 1 := by
      rw [div_le_one (by linarith), show B * Real.exp (-r * 3) =
        (Real.exp (-3 * Real.log m * Real.log (Real.log n)) *
          (Real.sqrt m * Real.log ((n : ℝ) / 3))) ^ m by
        rw [mul_pow, ← Real.exp_nat_mul]; dsimp only [B, r]; rw [mul_comm]; congr 2; ring]
      exact lemma_A11_base_le hm hn4
    linarith

private lemma two_mul_sub_div_add_le_log {y : ℝ} (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let g : ℝ → ℝ := fun t ↦ Real.log t - 2 * (t - 1) / (t + 1)
  have hcont : ContinuousOn g (Ici (1 : ℝ)) := by
    refine ContinuousOn.sub (Real.continuousOn_log.mono fun t ht ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one ht)) ?_
    refine ContinuousOn.div
      (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
      (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    linarith [Set.mem_Ici.mp ht]
  have hderiv : ∀ t ∈ interior (Ici (1 : ℝ)),
      HasDerivWithinAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) (interior (Ici (1 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have ht_add : t + 1 ≠ 0 := by linarith [Set.mem_Ioi.mp ht]
    have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (s - 1)) 2 t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
    have hfrac := hnum.div ((hasDerivAt_id t).add_const 1) ht_add
    refine (((Real.hasDerivAt_log ht0).sub hfrac).congr_deriv ?_).hasDerivWithinAt
    simp only [id_eq]
    field_simp [ht0, ht_add]; ring
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ)) hcont hderiv
    fun t ht ↦ by
      rw [interior_Ici] at ht
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [Set.mem_Ioi.mp ht]) (sq_nonneg _))
  have hg : g 1 ≤ g y := hmono (by norm_num : (1 : ℝ) ∈ Ici 1) hy hy
  dsimp only [g] at hg
  norm_num at hg
  linarith

private lemma lemma_A11_r_lt : 2 * Real.log 2 * Real.log (Real.log 10) < 1164 / 1000 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h10_pow : (10 : ℝ) ^ 3 < (2 : ℝ) ^ 10 := by norm_num
  have hlog10_lt_mul : Real.log 10 < (10 / 3 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) h10_pow
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlog10_lt : Real.log 10 < 2311 / 1000 := by linarith [Real.log_two_lt_d9]
  have hlog10_gt1 : 1 < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith [Real.exp_one_lt_d9]
  have h2311_pow : (2311 / 1000 : ℝ) ^ 19 < (2 : ℝ) ^ 23 := by norm_num
  have hll10_lt : Real.log (Real.log 10) < (23 / 19 : ℝ) * Real.log 2 := by
    have h_log := Real.log_lt_log (by positivity) hlog10_lt
    have h_pow := Real.log_lt_log (by positivity) h2311_pow
    rw [Real.log_pow, Real.log_pow] at h_pow
    push_cast at h_pow
    linarith
  have hsq : 2 * Real.log 2 * Real.log (Real.log 10) < (46 / 19 : ℝ) * (Real.log 2) ^ 2 := by
    have hmul := mul_lt_mul_of_pos_left hll10_lt (mul_pos zero_lt_two hlog2_pos)
    linarith [show 2 * Real.log 2 * ((23 / 19 : ℝ) * Real.log 2) =
      (46 / 19 : ℝ) * (Real.log 2) ^ 2 by ring]
  nlinarith [Real.log_two_lt_d9]

private def a11LowerBoundQ (x : ℚ) : ℚ :=
  let lg : ℚ := 2 * (693147 / 1000000) + (10 - 4 * x) / (5 + 2 * x)
  min 1 (2 * lg ^ 2 * (1 - (1164 / 1000 : ℚ) * x / 64) ^ 64)

private lemma a11LowerBoundQ_le {x : ℚ} (hx0 : 0 < x) (hx25 : x ≤ 5 / 2) :
    (a11LowerBoundQ x : ℝ) ≤
      min 1 (Real.exp (-(x : ℝ) * (2 * Real.log 2 * Real.log (Real.log 10))) *
        (Real.sqrt 2 * Real.log (10 / (x : ℝ))) ^ 2) := by
  have hx0_r : (0 : ℝ) < x := by exact_mod_cast hx0
  have hx25_r : (x : ℝ) ≤ 5 / 2 := by
    have hq : (x : ℝ) ≤ ((5 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hx25
    norm_num at hq; exact hq
  have hbase_nn : 0 ≤ 1 - (1164 / 1000 : ℝ) * x / 64 := by nlinarith
  have hexp_ge : (1 - (1164 / 1000 : ℝ) * x / 64) ^ 64 ≤
      Real.exp (-(x : ℝ) * (2 * Real.log 2 * Real.log (Real.log 10))) := by
    have hadd : 1 - (1164 / 1000 : ℝ) * x / 64 ≤
        Real.exp (-((1164 / 1000 : ℝ) * x / 64)) := by
      linarith [Real.add_one_le_exp (-((1164 / 1000 : ℝ) * x / 64))]
    have h1 := pow_le_pow_left₀ hbase_nn hadd 64
    rw [← Real.exp_nat_mul] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    have hr := lemma_A11_r_lt
    nlinarith
  have hlog2_gt : (693147 / 1000000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hratio : 1 ≤ 5 / (2 * (x : ℝ)) := (one_le_div (by linarith)).mpr (by linarith)
  have hlog_eq : Real.log (10 / (x : ℝ)) = 2 * Real.log 2 + Real.log (5 / (2 * (x : ℝ))) := by
    rw [show (10 / (x : ℝ)) = 2 ^ 2 * (5 / (2 * (x : ℝ))) by field_simp [hx0_r.ne']; norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hpade : (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ)) ≤ Real.log (5 / (2 * (x : ℝ))) := by
    have h := two_mul_sub_div_add_le_log hratio
    rwa [show 2 * (5 / (2 * (x : ℝ)) - 1) / (5 / (2 * (x : ℝ)) + 1) =
      (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ)) by field_simp [hx0_r.ne']; ring] at h
  have hlg_le : 2 * (693147 / 1000000 : ℝ) + (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ)) ≤
      Real.log (10 / (x : ℝ)) := by linarith
  have hlg_nn : 0 ≤ 2 * (693147 / 1000000 : ℝ) + (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ)) := by
    have : 0 ≤ (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ)) := div_nonneg (by linarith) (by linarith)
    linarith
  have hprod_le :
      2 * (2 * (693147 / 1000000 : ℝ) + (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ))) ^ 2 *
        (1 - (1164 / 1000 : ℝ) * x / 64) ^ 64 ≤
      Real.exp (-(x : ℝ) * (2 * Real.log 2 * Real.log (Real.log 10))) *
        (Real.sqrt 2 * Real.log (10 / (x : ℝ))) ^ 2 := by
    rw [mul_pow, hsq2, mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlg_nn hlg_le 2) (by norm_num))
      hexp_ge (pow_nonneg hbase_nn 64) (by positivity)
  have hcast : ((a11LowerBoundQ x : ℚ) : ℝ) = min 1
      (2 * (2 * (693147 / 1000000 : ℝ) + (10 - 4 * (x : ℝ)) / (5 + 2 * (x : ℝ))) ^ 2 *
        (1 - (1164 / 1000 : ℝ) * x / 64) ^ 64) := by
    dsimp only [a11LowerBoundQ]; push_cast; rfl
  rw [hcast]
  exact min_le_min le_rfl hprod_le

/-- Literal counterexample for Appendix Lemma A.11 (`main.tex:1813-1819`) under natural
logarithms at `m = 2`, `n = 10`: on `(0, 10)` where `√2 * log (10 / x) > 0`, the literal
integrand is positive, well-defined in `ℝ`, and its integral strictly exceeds `2` (in fact
`≈ 2.194 > 2`), while for `x ≥ 10` the argument `√2 * log (10 / x)` falls outside `(0, ∞)`. -/
theorem not_lemma_A11_natural_log_at_two_ten :
    2 < ∫ x in Ioo (0 : ℝ) (10 : ℕ),
      min 1 (Real.exp (-x * (2 : ℕ) * Real.log (2 : ℕ) * Real.log (Real.log (10 : ℕ)) +
        (2 : ℕ) * Real.log (Real.sqrt (2 : ℕ) * Real.log ((10 : ℕ) / x)))) := by
  let r : ℝ := 2 * Real.log 2 * Real.log (Real.log 10)
  let f : ℝ → ℝ := fun x ↦ min 1 (Real.exp (-x * r) * (Real.sqrt 2 * Real.log (10 / x)) ^ 2)
  have hr_nn : 0 ≤ r := by
    have hlog10_gt1 : 1 < Real.log 10 := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]; linarith [Real.exp_one_lt_d9]
    exact mul_nonneg (mul_nonneg zero_le_two (Real.log_pos one_lt_two).le)
      (Real.log_pos hlog10_gt1).le
  have hf_meas : Measurable f := by dsimp only [f]; fun_prop
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hf_le1 : ∀ x, f x ≤ 1 := fun _ ↦ min_le_left _ _
  have hf_int : ∀ a b : ℝ, IntegrableOn f (Ioc a b) := fun a b ↦
    integrableOn_Ioc_bound hf_meas (fun x _ ↦ hf_nn x) (fun x _ ↦ hf_le1 x)
  have hf_anti : ∀ {x y : ℝ}, 0 < x → x ≤ y → y < 10 → f y ≤ f x := fun {x y} hx hxy hy ↦ by
    dsimp only [f]
    refine min_le_min le_rfl (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) ?_
      (sq_nonneg _) (Real.exp_pos _).le)
    have hlog_pos : 0 ≤ Real.log (10 / y) :=
      Real.log_nonneg ((one_le_div (lt_of_lt_of_le hx hxy)).mpr hy.le)
    have hlog_le : Real.log (10 / y) ≤ Real.log (10 / x) :=
      Real.log_le_log (div_pos (by norm_num) (lt_of_lt_of_le hx hxy))
        (div_le_div_of_nonneg_left (by norm_num) hx hxy)
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hlog_pos)
      (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) 2
  have hcongr : ∫ x in Ioo (0 : ℝ) (10 : ℕ),
      min 1 (Real.exp (-x * (2 : ℕ) * Real.log (2 : ℕ) * Real.log (Real.log (10 : ℕ)) +
        (2 : ℕ) * Real.log (Real.sqrt (2 : ℕ) * Real.log ((10 : ℕ) / x)))) =
      ∫ x in Ioc (0 : ℝ) 10, f x := by
    push_cast
    rw [← restrict_Ioo_eq_restrict_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have harg : 0 < Real.sqrt 2 * Real.log (10 / x) := mul_pos (Real.sqrt_pos.mpr zero_lt_two)
      (Real.log_pos ((one_lt_div hx.1).mpr hx.2))
    dsimp only [f, r]
    congr 2
    rw [show -x * 2 * Real.log 2 * Real.log (Real.log 10) +
        2 * Real.log (Real.sqrt 2 * Real.log (10 / x)) =
        -(x * (2 * Real.log 2 * Real.log (Real.log 10))) +
          2 * Real.log (Real.sqrt 2 * Real.log (10 / x)) by ring,
      Real.exp_add, neg_mul, show (2 : ℝ) * Real.log (Real.sqrt 2 * Real.log (10 / x)) =
        ((2 : ℕ) : ℝ) * Real.log (Real.sqrt 2 * Real.log (10 / x)) by norm_num,
      ← Real.log_pow, Real.exp_log (pow_pos harg 2)]
  have hIoc25_le : ∫ x in Ioc (0 : ℝ) (5 / 2), f x ≤ ∫ x in Ioc (0 : ℝ) 10, f x :=
    setIntegral_mono_set (hf_int 0 10) (Eventually.of_forall hf_nn)
      (Ioc_subset_Ioc_right (by norm_num)).eventuallySubset
  have hsplit_half : ∫ x in Ioc (0 : ℝ) (5 / 2), f x =
      (∫ x in Ioc (0 : ℝ) (3 / 2), f x) + ∫ x in Ioc (3 / 2 : ℝ) (5 / 2), f x := by
    rw [← Ioc_union_Ioc_eq_Ioc (show (0 : ℝ) ≤ 3 / 2 by norm_num) (by norm_num),
      setIntegral_union (disjoint_left.mpr fun _ hx hy ↦ (hx.2.trans_lt hy.1).false)
        measurableSet_Ioc (hf_int 0 (3 / 2)) (hf_int (3 / 2) (5 / 2))]
  have hleft_val : (3 / 2 : ℝ) ≤ ∫ x in Ioc (0 : ℝ) (3 / 2), f x := by
    have hq : a11LowerBoundQ (3 / 2) = 1 := by norm_num [a11LowerBoundQ]
    have hf_half : 1 ≤ f (3 / 2) := by
      have h := a11LowerBoundQ_le (x := 3 / 2) (by norm_num) (by norm_num)
      rw [hq, Rat.cast_one] at h
      push_cast at h
      dsimp only [f]; exact h
    calc
      (3 / 2 : ℝ) = ∫ _ in Ioc (0 : ℝ) (3 / 2), (1 : ℝ) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc]; norm_num
      _ ≤ ∫ x in Ioc (0 : ℝ) (3 / 2), f x :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hf_int 0 (3 / 2)) measurableSet_Ioc fun x hx ↦
            hf_half.trans (hf_anti hx.1 hx.2 (by norm_num))
  have hsum_cells : ∀ N : ℕ, N ≤ 10 →
      ∑ k ∈ Finset.range N,
          (1 / 10 : ℝ) * (a11LowerBoundQ (3 / 2 + (k + 1 : ℚ) / 10) : ℝ) ≤
        ∫ x in Ioc (3 / 2 : ℝ) (3 / 2 + (N : ℝ) / 10), f x := by
    intro N
    induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN
      have hN10 : N ≤ 10 := Nat.le_of_succ_le hN
      let a : ℝ := 3 / 2 + (N : ℝ) / 10
      let b : ℝ := 3 / 2 + ((N + 1 : ℕ) : ℝ) / 10
      have hab : a ≤ b := by dsimp only [a, b]; push_cast; linarith
      have h32_a : (3 / 2 : ℝ) ≤ a := by
        dsimp only [a]; linarith [show (0 : ℝ) ≤ (N : ℝ) / 10 by positivity]
      have hb_le25 : b ≤ 5 / 2 := by
        dsimp only [b]; have : ((N + 1 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hN
        linarith
      have hsplit_step : ∫ x in Ioc (3 / 2 : ℝ) b, f x =
          (∫ x in Ioc (3 / 2 : ℝ) a, f x) + ∫ x in Ioc a b, f x := by
        rw [← Ioc_union_Ioc_eq_Ioc h32_a hab,
          setIntegral_union (disjoint_left.mpr fun _ hx hy ↦ (hx.2.trans_lt hy.1).false)
            measurableSet_Ioc (hf_int (3 / 2) a) (hf_int a b)]
      have hcell : (1 / 10 : ℝ) * (a11LowerBoundQ (3 / 2 + (N + 1 : ℚ) / 10) : ℝ) ≤
          ∫ x in Ioc a b, f x := by
        let qx : ℚ := 3 / 2 + (N + 1 : ℚ) / 10
        have hqx_cast : (qx : ℝ) = b := by dsimp only [qx, b]; push_cast; rfl
        have hqx0 : 0 < qx := by dsimp only [qx]; positivity
        have hqx25 : qx ≤ 5 / 2 := by
          dsimp only [qx]; have : (N + 1 : ℚ) ≤ 10 := by exact_mod_cast hN
          linarith
        have hlb := a11LowerBoundQ_le hqx0 hqx25
        rw [hqx_cast] at hlb
        have hconst_eq : (1 / 10 : ℝ) * (a11LowerBoundQ qx : ℝ) =
            ∫ _ in Ioc a b, ((a11LowerBoundQ qx : ℚ) : ℝ) := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, smul_eq_mul,
            show b - a = 1 / 10 by dsimp only [a, b]; push_cast; ring,
            ENNReal.toReal_ofReal (by norm_num)]
        rw [hconst_eq]
        exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hf_int a b) measurableSet_Ioc fun x hx ↦
            hlb.trans (hf_anti ((lt_of_lt_of_le (by norm_num) h32_a).trans hx.1)
              hx.2 (lt_of_le_of_lt hb_le25 (by norm_num)))
      change _ ≤ ∫ x in Ioc (3 / 2 : ℝ) b, f x
      rw [Finset.sum_range_succ, hsplit_step]
      exact (add_le_add (ih hN10) hcell).trans_eq (by dsimp only [a])
  have hsum_q : (2 : ℚ) <
      3 / 2 + ∑ k ∈ Finset.range 10, (1 / 10 : ℚ) * a11LowerBoundQ (3 / 2 + (k + 1 : ℚ) / 10) := by
    norm_num [a11LowerBoundQ, Finset.sum_range_succ]
  have hsum_r : (2 : ℝ) < 3 / 2 +
      ∑ k ∈ Finset.range 10,
        (1 / 10 : ℝ) * (a11LowerBoundQ (3 / 2 + (k + 1 : ℚ) / 10) : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hsum_q
    push_cast at h
    exact h
  have hcells := hsum_cells 10 le_rfl
  rw [show (3 / 2 : ℝ) + ((10 : ℕ) : ℝ) / 10 = 5 / 2 by norm_num] at hcells
  rw [hcongr]
  linarith

private lemma lemma_A11_log2_base_le {m n : ℕ} (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    let L : ℝ := Real.logb 2 n
    (11 : ℝ) / 7 < L ∧ (5 : ℝ) / 8 < Real.logb 2 L ∧
      Real.exp (-(6 / 5) * Real.logb 2 m * Real.logb 2 L) *
        (Real.sqrt m * Real.logb 2 ((n : ℝ) / (6 / 5))) ≤ 1 := by
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hn3_cast : (3 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right m 3) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_m : 1 ≤ Real.logb 2 m := by
    rw [Real.logb, le_div_iff₀ hl2_pos, one_mul]; exact Real.log_le_log (by positivity) hm_cast
  have hlogb_n_gt : (11 : ℝ) / 7 < Real.logb 2 n := by
    have hpow := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 11 < 3 ^ 7)
    rw [Real.log_pow, Real.log_pow] at hpow
    have hlogb_3 : (11 : ℝ) / 7 < Real.logb 2 3 := by
      rw [Real.logb, lt_div_iff₀ hl2_pos]; push_cast at hpow; linarith
    simp only [Real.logb] at hlogb_3 ⊢
    exact hlogb_3.trans_le
      (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hn3_cast) hl2_pos.le)
  have hll2_gt : (5 : ℝ) / 8 < Real.logb 2 (Real.logb 2 n) := by
    rw [Real.logb, lt_div_iff₀ hl2_pos]
    have hpow := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ 5 < (11 / 7 : ℝ) ^ 8)
    rw [Real.log_pow, Real.log_pow] at hpow; push_cast at hpow
    linarith [Real.log_lt_log (by positivity) hlogb_n_gt]
  refine ⟨hlogb_n_gt, hll2_gt, ?_⟩
  have hpos_arg : 0 < Real.logb 2 ((n : ℝ) / (6 / 5)) := by
    rw [Real.logb]; exact div_pos (Real.log_pos (by linarith)) hl2_pos
  have hlogb_le : Real.logb 2 ((n : ℝ) / (6 / 5)) ≤ Real.logb 2 n - 1 / 4 := by
    rw [Real.logb_div hn_pos.ne' (by norm_num)]
    have h65 : (1 : ℝ) / 4 < Real.logb 2 (6 / 5) := by
      rw [Real.logb, lt_div_iff₀ hl2_pos]
      have h := Real.lt_log_one_add_of_pos (by positivity : (0 : ℝ) < 1 / 5)
      norm_num at h; linarith [Real.log_two_lt_d9]
    linarith
  rw [show Real.exp (-(6 / 5) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) *
      (Real.sqrt m * Real.logb 2 ((n : ℝ) / (6 / 5))) =
      Real.exp (-(6 / 5) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n) +
        Real.log (Real.sqrt m) + Real.log (Real.logb 2 ((n : ℝ) / (6 / 5)))) by
    rw [Real.exp_add, Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr (by positivity)),
      Real.exp_log hpos_arg]; ring, Real.exp_le_one_iff]
  have hlsqrt : Real.log (Real.sqrt m) = (Real.log 2 / 2) * Real.logb 2 m := by
    rw [Real.log_sqrt (by positivity), Real.logb]; field_simp [hl2_pos.ne']
  set L : ℝ := Real.logb 2 n
  have hL_pos : 0 < L := by linarith
  have hLm_pos : 0 < L - 1 / 4 := by linarith
  have hlog_sub : Real.log (Real.logb 2 ((n : ℝ) / (6 / 5))) ≤ Real.log L - 1 / (4 * L) := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hLm_pos hL_pos)
    rw [Real.log_div hLm_pos.ne' hL_pos.ne'] at h2
    have h3 : (L - 1 / 4) / L - 1 = -(1 / (4 * L)) := by field_simp [hL_pos.ne']; ring
    linarith [Real.log_le_log hpos_arg hlogb_le]
  have hlogb_L_def : Real.log L = Real.log 2 * Real.logb 2 L := by
    rw [Real.logb]; field_simp [hl2_pos.ne']
  have h_alg : -(6 / 5 : ℝ) * Real.logb 2 m * Real.logb 2 L +
      (Real.log 2 / 2) * Real.logb 2 m + Real.log 2 * Real.logb 2 L =
      -(Real.logb 2 m - 1) * ((6 / 5 : ℝ) * Real.logb 2 L - Real.log 2 / 2) +
      (Real.log 2 - 6 / 5) * Real.logb 2 L + Real.log 2 / 2 := by ring
  have hprod_nn : 0 ≤ (Real.logb 2 m - 1) * ((6 / 5 : ℝ) * Real.logb 2 L - Real.log 2 / 2) :=
    mul_nonneg (by linarith) (by linarith [Real.log_two_lt_d9])
  by_cases hL2 : L ≤ 2
  · have hinv : (1 : ℝ) / 8 ≤ 1 / (4 * L) := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hlin_u : (Real.log 2 - 6 / 5) * Real.logb 2 L ≤ (Real.log 2 - 6 / 5) * (5 / 8) :=
      mul_le_mul_of_nonpos_left hll2_gt.le (by linarith [Real.log_two_lt_d9])
    linarith [Real.log_two_lt_d9]
  · push Not at hL2
    have hu1 : 1 < Real.logb 2 L := by
      rw [Real.logb, one_lt_div hl2_pos]; exact Real.log_lt_log (by positivity) hL2
    have hlin_u : (Real.log 2 - 6 / 5) * Real.logb 2 L ≤ (Real.log 2 - 6 / 5) * 1 :=
      mul_le_mul_of_nonpos_left hu1.le (by linarith [Real.log_two_lt_d9])
    have hinv_nn : 0 ≤ 1 / (4 * L) := by positivity
    linarith [Real.log_two_lt_d9]

/-- Under base-2 logarithms (`Real.logb 2`), the truncated tail integral of Lemma A.11
is at most `2` for all `m ≥ 2` and `n ≥ max m 3`. -/
theorem lemma_A11_log2_integral_le {m n : ℕ} (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    ∫ x in Ioo (0 : ℝ) n,
      min 1 (Real.exp (-x * (m : ℝ) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) *
        (Real.sqrt m * max (Real.logb 2 ((n : ℝ) / x)) 0) ^ m) ≤ 2 := by
  obtain ⟨hm2, hn3, _⟩ := mn_facts hm hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hl2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hlogb_n_gt, hll2_gt, hbase_le⟩ := lemma_A11_log2_base_le hm hn
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hlogb_m : 1 ≤ Real.logb 2 m := by
    rw [Real.logb, le_div_iff₀ hl2_pos, one_mul]; exact Real.log_le_log (by positivity) hm2
  have hlogb_nn : 0 ≤ Real.logb 2 ((n : ℝ) / (6 / 5)) := by
    rw [Real.logb]; exact div_nonneg (Real.log_nonneg (by linarith)) hl2_pos.le
  set r : ℝ := (m : ℝ) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)
  have hr_ge : (5 : ℝ) / 4 ≤ r := by
    dsimp only [r]; have : 2 ≤ (m : ℝ) * Real.logb 2 m := by nlinarith
    nlinarith
  set B : ℝ := (Real.sqrt m * Real.logb 2 ((n : ℝ) / (6 / 5))) ^ m
  have hsplit := setIntegral_Ioc_split_exp_le
    (f := fun x ↦ min 1 (Real.exp (-x * (m : ℝ) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) *
      (Real.sqrt m * max (Real.logb 2 ((n : ℝ) / x)) 0) ^ m))
    (u₀ := 6 / 5) (B := B) (r := r) hn_pos.le (by norm_num) (by positivity) (by linarith)
    (by simp only [Real.logb]; fun_prop)
    (fun _ _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)) _)))
    (fun _ _ ↦ min_le_left _ _) (fun x hx ↦ by
      refine (min_le_right _ _).trans ?_
      have hx_pos : 0 < x := by linarith [hx.1]
      have hlog_nn : 0 ≤ Real.logb 2 ((n : ℝ) / x) := by
        rw [Real.logb]; exact div_nonneg (Real.log_nonneg ((one_le_div hx_pos).mpr hx.2)) hl2_pos.le
      have hlog_le : max (Real.logb 2 ((n : ℝ) / x)) 0 ≤ Real.logb 2 ((n : ℝ) / (6 / 5)) := by
        rw [max_eq_left hlog_nn, Real.logb, Real.logb]
        exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos hn_pos hx_pos)
          (div_le_div_of_nonneg_left hn_pos.le (by norm_num) hx.1.le)) hl2_pos.le
      rw [show Real.exp (-x * (m : ℝ) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) =
        Real.exp (-r * x) by congr 1; dsimp only [r]; ring, mul_comm B]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _)
        (le_max_right _ _)) (mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)) m)
        (Real.exp_pos _).le)
  suffices hB_tail : B * Real.exp (-r * (6 / 5)) / r ≤ 4 / 5 by linarith
  rw [div_le_iff₀ (by linarith : 0 < r), show B * Real.exp (-r * (6 / 5)) =
      (Real.exp (-(6 / 5) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) *
        (Real.sqrt m * Real.logb 2 ((n : ℝ) / (6 / 5)))) ^ m by
    rw [mul_pow, ← Real.exp_nat_mul]; dsimp only [B, r]; rw [mul_comm]; congr 2; ring]
  have hpow1 : (Real.exp (-(6 / 5) * Real.logb 2 m * Real.logb 2 (Real.logb 2 n)) *
      (Real.sqrt m * Real.logb 2 ((n : ℝ) / (6 / 5)))) ^ m ≤ 1 :=
    (pow_le_pow_left₀ (by positivity) hbase_le m).trans (one_pow m).le
  linarith

/-- Proposition B.1: sub-exponential square-root tail integral bound
`∫_{0}^{M_lim} (m exp(-√u · n / √m) ∧ 1) du ≤ 30 · √m log m / n` for `m ≥ 2`, `n ≥ m`,
and `M_lim ≥ 0`. -/
theorem prop_B1_integral_le {m n : ℕ} {M_lim : ℝ}
    (hm : 2 ≤ m) (hn : m ≤ n) (hM : 0 ≤ M_lim) :
    ∫ u in Ioc (0 : ℝ) M_lim,
      min ((m : ℝ) * Real.exp (-Real.sqrt u * (n : ℝ) / Real.sqrt m)) 1 ≤
        30 * (Real.sqrt m * Real.log m / (n : ℝ)) := by
  have hm_cast : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn_cast : (m : ℝ) ≤ n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le hm_pos hmn_cast
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hlm_gt := log_m_gt hm
  set r : ℝ := (n : ℝ) / Real.sqrt m
  set u₀ : ℝ := (Real.sqrt m * Real.log m / (n : ℝ)) ^ 2
  have hsu₀ : Real.sqrt u₀ = Real.sqrt m * Real.log m / (n : ℝ) := Real.sqrt_sq (by positivity)
  have hsplit := setIntegral_Ioc_split_exp_sqrt_le
    (f := fun u ↦ min ((m : ℝ) * Real.exp (-Real.sqrt u * (n : ℝ) / Real.sqrt m)) 1)
    (u₀ := u₀) (B := m) (r := r) hM (sq_nonneg _) hm_pos.le (div_pos hn_pos hsm_pos) (by fun_prop)
    (fun _ _ ↦ le_min (mul_nonneg hm_pos.le (Real.exp_pos _).le) zero_le_one)
    (fun _ _ ↦ min_le_right _ _)
    (fun u _ ↦ (min_le_left _ _).trans_eq (by congr 2; dsimp only [r]; ring))
  have hr_su₀ : r * Real.sqrt u₀ = Real.log m := by
    rw [hsu₀]; dsimp only [r]; field_simp [hn_pos.ne', hsm_pos.ne']
  have hexp_cancel : (m : ℝ) * Real.exp (-r * Real.sqrt u₀) = 1 := by
    rw [show -r * Real.sqrt u₀ = -Real.log m by linarith, Real.exp_neg, Real.exp_log hm_pos,
      mul_inv_cancel₀ hm_pos.ne']
  have htail_eq : (m : ℝ) * (2 * (r * Real.sqrt u₀ + 1) / r ^ 2 * Real.exp (-r * Real.sqrt u₀)) =
      2 * ((m : ℝ) * (Real.log m + 1) / (n : ℝ) ^ 2) := by
    rw [show (m : ℝ) * (2 * (r * Real.sqrt u₀ + 1) / r ^ 2 * Real.exp (-r * Real.sqrt u₀)) =
        2 * (r * Real.sqrt u₀ + 1) / r ^ 2 * ((m : ℝ) * Real.exp (-r * Real.sqrt u₀)) by ring,
      hexp_cancel, mul_one, hr_su₀]
    dsimp only [r]; have hsq_m : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    field_simp [hn_pos.ne', hsm_pos.ne']; nlinarith
  have h_ratio : Real.sqrt m * Real.log m / (n : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hn_pos]
    linarith [mul_le_mul_of_nonneg_left (log_le_two_sqrt hm_pos) (Real.sqrt_nonneg m),
      Real.mul_self_sqrt hm_pos.le]
  have hu₀_le : u₀ ≤ 2 * (Real.sqrt m * Real.log m / (n : ℝ)) := by
    dsimp only [u₀]; rw [sq]; exact mul_le_mul_of_nonneg_right h_ratio (by positivity)
  have h_second_le : 2 * ((m : ℝ) * (Real.log m + 1) / (n : ℝ) ^ 2) ≤
      5 * (Real.sqrt m * Real.log m / (n : ℝ)) := by
    have hm_le_sm_n : (m : ℝ) ≤ Real.sqrt m * (n : ℝ) := by
      have hsq := Real.mul_self_sqrt hm_pos.le
      have hs1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
      nlinarith
    rw [mul_div_assoc', div_le_iff₀ (pow_pos hn_pos 2),
      show 5 * (Real.sqrt m * Real.log m / (n : ℝ)) * (n : ℝ) ^ 2 =
        5 * Real.sqrt m * (n : ℝ) * Real.log m by field_simp [hn_pos.ne']]
    nlinarith
  have h_nonneg_target : 0 ≤ Real.sqrt m * Real.log m / (n : ℝ) := by positivity
  rw [htail_eq] at hsplit; linarith

/-- Proposition B.3: sub-Gaussian linear tail integral bound
`∫_{0}^{M_lim} (m exp(-u · n / √m) ∧ 1) du ≤ 30 · √m log m / n` for `m ≥ 2`, `n ≥ 1`,
and `M_lim ≥ 0`. -/
theorem prop_B3_integral_le {m n : ℕ} {M_lim : ℝ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hM : 0 ≤ M_lim) :
    ∫ u in Ioc (0 : ℝ) M_lim,
      min ((m : ℝ) * Real.exp (-u * (n : ℝ) / Real.sqrt m)) 1 ≤
        30 * (Real.sqrt m * Real.log m / (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast lt_of_lt_of_le zero_lt_two hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hlm_gt := log_m_gt hm
  set r : ℝ := (n : ℝ) / Real.sqrt m
  set u₀ : ℝ := Real.sqrt m * Real.log m / (n : ℝ)
  have hsplit := setIntegral_Ioc_split_exp_le
    (f := fun u ↦ min ((m : ℝ) * Real.exp (-u * (n : ℝ) / Real.sqrt m)) 1)
    (u₀ := u₀) (B := m) (r := r) hM (by positivity) hm_pos.le (div_pos hn_pos hsm_pos) (by fun_prop)
    (fun _ _ ↦ le_min (mul_nonneg hm_pos.le (Real.exp_pos _).le) zero_le_one)
    (fun _ _ ↦ min_le_right _ _)
    (fun u _ ↦ (min_le_left _ _).trans_eq (by congr 2; dsimp only [r]; ring))
  have hru₀ : r * u₀ = Real.log m := by dsimp only [r, u₀]; field_simp [hn_pos.ne', hsm_pos.ne']
  have htail_eq : (m : ℝ) * Real.exp (-r * u₀) / r = Real.sqrt m / (n : ℝ) := by
    rw [show -r * u₀ = -Real.log m by linarith, Real.exp_neg, Real.exp_log hm_pos,
      mul_inv_cancel₀ hm_pos.ne']
    dsimp only [r]; field_simp [hn_pos.ne', hsm_pos.ne']
  have h1_le : Real.sqrt m / (n : ℝ) ≤ (3 / 2 : ℝ) * u₀ := by
    dsimp only [u₀]; rw [mul_div_assoc', div_le_div_iff_of_pos_right hn_pos]
    nlinarith [Real.sqrt_nonneg m]
  have hu₀_nn : 0 ≤ u₀ := by dsimp only [u₀]; positivity
  rw [htail_eq] at hsplit; change _ ≤ 30 * u₀; linarith

/-- Master bound for constant (in `u`) Matrix-Chernoff-type tail terms: for `c > 0` and
`M_lim ≥ 0`, there exists `C > 0` (independent of `m, n`) such that for all `m ≥ 2` and
`n ≥ max m 3`, `M_lim * min 1 (m * exp(-c * n)) ≤ C * (m * log m * log (log n) / n)`. -/
theorem integral_min_one_exp_const_le {c M_lim : ℝ} (hc : 0 < c) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      M_lim * min 1 ((m : ℝ) * Real.exp (-c * (n : ℝ))) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  refine ⟨18 * (M_lim + 1) * (4 / c ^ 2 + 1), by positivity, fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hm2, hn3, _, _, _, _, hprod_gt, _⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hexp_ge : (c * (n : ℝ) / 2) ^ 2 ≤ Real.exp (c * (n : ℝ)) := by
    have hhalf : c * (n : ℝ) / 2 ≤ Real.exp (c * (n : ℝ) / 2) :=
      by linarith [Real.add_one_le_exp (c * (n : ℝ) / 2)]
    simpa [sq, ← Real.exp_add, show c * (n : ℝ) / 2 + c * (n : ℝ) / 2 = c * (n : ℝ) by ring] using
      mul_le_mul hhalf hhalf (by positivity) (Real.exp_pos _).le
  have hexp_le : Real.exp (-c * (n : ℝ)) ≤ 4 / (c ^ 2 * (n : ℝ) ^ 2) := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    nlinarith
  have hmin_le : min 1 ((m : ℝ) * Real.exp (-c * (n : ℝ))) ≤ (4 / c ^ 2) * ((m : ℝ) / (n : ℝ)) := by
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    refine (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hexp_le hm_pos.le).trans ?_)
    rw [mul_div_assoc', div_mul_div_comm, mul_comm (m : ℝ) 4]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (pow_pos hc 2) hn_pos)
      (mul_le_mul_of_nonneg_left hn2 (by positivity))
  have h18 : (1 : ℝ) ≤ 18 * (Real.log m * Real.log (Real.log n)) := by linarith
  calc
    M_lim * min 1 ((m : ℝ) * Real.exp (-c * (n : ℝ)))
      ≤ (M_lim + 1) * ((4 / c ^ 2 + 1) * ((m : ℝ) / (n : ℝ))) := mul_le_mul (by linarith)
          (hmin_le.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
          (le_min zero_le_one (by positivity)) (by positivity)
    _ ≤ (M_lim + 1) * (4 / c ^ 2 + 1) * (18 * (Real.log m * Real.log (Real.log n))) *
        ((m : ℝ) / (n : ℝ)) := by
      rw [show (M_lim + 1) * ((4 / c ^ 2 + 1) * ((m : ℝ) / (n : ℝ))) =
        (M_lim + 1) * (4 / c ^ 2 + 1) * 1 * ((m : ℝ) / (n : ℝ)) by ring]; gcongr
    _ = 18 * (M_lim + 1) * (4 / c ^ 2 + 1) *
        ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by ring

/-- Master bound for first-order gradient concentration tail integrals: for `c > 0`, `A ≥ 1`,
and `M_lim ≥ 0`, there exists `C > 0` (independent of `m, n`) such that for all `m ≥ 2` and
`n ≥ max m 3`,
`∫ u in Ioc 0 M_lim, min 1 ((A * m) * exp(-c * n * u / m)) ≤ C * (m * log m * log (log n) / n)`. -/
theorem integral_min_one_mul_exp_div_le {c A M_lim : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 ((A * (m : ℝ)) * Real.exp (-c * (n : ℝ) * u / (m : ℝ))) ≤
          C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  refine ⟨18 * (Real.log A + 2) / c, by have := Real.log_nonneg hA; positivity,
    fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hm2, hn3, _, hlm_gt, _, _, hprod_gt, _⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA
  set r : ℝ := c * (n : ℝ) / (m : ℝ)
  set u₀ : ℝ := (m : ℝ) * (Real.log A + Real.log m) / (c * (n : ℝ))
  have hsplit := setIntegral_Ioc_split_exp_le
    (f := fun u ↦ min 1 ((A * (m : ℝ)) * Real.exp (-c * (n : ℝ) * u / (m : ℝ))))
    (u₀ := u₀) (B := A * (m : ℝ)) (r := r)
    hM (div_nonneg (mul_nonneg hm_pos.le (by linarith)) (by positivity))
    (by positivity) (div_pos (mul_pos hc hn_pos) hm_pos) (by fun_prop)
    (fun _ _ ↦ le_min zero_le_one (mul_nonneg (by positivity) (Real.exp_pos _).le))
    (fun _ _ ↦ min_le_left _ _)
    (fun u _ ↦ (min_le_right _ _).trans_eq (by congr 2; dsimp only [r]; ring))
  have hru₀ : -r * u₀ = -(Real.log A + Real.log m) := by
    dsimp only [r, u₀]; field_simp [hm_pos.ne', hn_pos.ne', hc.ne']
  have htail_eq : (A * (m : ℝ)) * Real.exp (-r * u₀) / r = (m : ℝ) / (c * (n : ℝ)) := by
    rw [hru₀, Real.exp_neg, Real.exp_add, Real.exp_log (lt_of_lt_of_le zero_lt_one hA),
      Real.exp_log hm_pos, mul_inv_cancel₀ (mul_ne_zero (by positivity) hm_pos.ne')]
    dsimp only [r]; field_simp [hm_pos.ne', hn_pos.ne', hc.ne']
  have hsum_eq : u₀ + (m : ℝ) / (c * (n : ℝ)) =
      ((Real.log A + Real.log m + 1) / c) * ((m : ℝ) / (n : ℝ)) := by
    dsimp only [u₀]; field_simp [hc.ne', hn_pos.ne']
  rw [htail_eq, hsum_eq] at hsplit
  have h1_le : Real.log A + 1 ≤ (Real.log A + 1) * (18 * (Real.log m * Real.log (Real.log n))) :=
    le_mul_of_one_le_right (by linarith) (by linarith)
  have hnum_le : Real.log A + Real.log m + 1 ≤
      18 * (Real.log A + 2) * Real.log m * Real.log (Real.log n) := by nlinarith
  calc
    _ ≤ ((Real.log A + Real.log m + 1) / c) * ((m : ℝ) / (n : ℝ)) := hsplit
    _ ≤ ((18 * (Real.log A + 2) * Real.log m * Real.log (Real.log n)) / c) *
        ((m : ℝ) / (n : ℝ)) := by gcongr
    _ = (18 * (Real.log A + 2) / c) *
        ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by ring

private lemma integral_subgaussian_log_bound {c A K₁ K₂ M_lim : ℝ} {g : ℕ → ℝ → ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hM : 0 ≤ M_lim)
    (hg_meas : ∀ m, Measurable (g m))
    (hg_pos : ∀ {m n : ℕ} {u : ℝ}, 2 ≤ m → max m 3 ≤ n → (m : ℝ) / (n : ℝ) ≤ u → 0 < g m u)
    (hg_le : ∀ {m n : ℕ} {u : ℝ}, 2 ≤ m → max m 3 ≤ n → (m : ℝ) / (n : ℝ) ≤ u →
      g m u ≤ K₂ * (m : ℝ) * (n : ℝ)) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (A * Real.exp (-c * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (g m u)) 0)) ^ m) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  set L₀ : ℝ := Real.log A + Real.log K₁ + Real.log (3 + Real.log K₂) + 3
  set R : ℝ := 18 * L₀ / c + 18
  have hL₀_ge3 : 3 ≤ L₀ := by
    dsimp only [L₀]; linarith [Real.log_nonneg hA, Real.log_nonneg hK₁,
      Real.log_nonneg (by linarith [Real.log_nonneg hK₂] : (1 : ℝ) ≤ 3 + Real.log K₂)]
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_ge18 : 18 ≤ R := by
    dsimp only [R]; linarith [div_nonneg (by linarith : 0 ≤ 18 * L₀) hc.le]
  refine ⟨R + 9 / c, by positivity, fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hm2, hn3, hmn_cast, hlogm_gt, hln_gt1, hlln_gt, hprod_gt, hsc_ge⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set S : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)
  set u₀ : ℝ := R * S
  have hu₀_ge_mn : (m : ℝ) / (n : ℝ) ≤ u₀ := by
    dsimp only [u₀, S]; have hR_prod : 1 ≤ R * (Real.log m * Real.log (Real.log n)) := by nlinarith
    exact (le_mul_of_one_le_left (by positivity) hR_prod).trans_eq (by ring)
  set B : ℝ := A * (K₁ * (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ)))) ^ m
  have hK2mn_gt1 : 1 < K₂ * (m : ℝ) * (n : ℝ) := by
    have : 2 ≤ K₂ * (m : ℝ) := by nlinarith
    nlinarith
  have hlogK2mn_pos : 0 < Real.log (K₂ * (m : ℝ) * (n : ℝ)) := Real.log_pos hK2mn_gt1
  have hsplit := setIntegral_Ioc_split_exp_le
    (f := fun u ↦
      min 1 (A * Real.exp (-c * (n : ℝ) * u) * (K₁ * (1 + max (Real.log (g m u)) 0)) ^ m))
    (u₀ := u₀) (B := B) (r := c * (n : ℝ)) hM (by dsimp only [u₀, S]; positivity)
    (by positivity) (mul_pos hc hn_pos) (by have hgm := hg_meas m; fun_prop)
    (fun u _ ↦ le_min zero_le_one (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
      (pow_nonneg (mul_nonneg (by linarith) (by linarith [le_max_right (Real.log (g m u)) 0])) _)))
    (fun _ _ ↦ min_le_left _ _) (fun u hu ↦ by
      refine (min_le_right _ _).trans ?_
      have hu_ge : (m : ℝ) / (n : ℝ) ≤ u := hu₀_ge_mn.trans hu.1.le
      have hmax_le : max (Real.log (g m u)) 0 ≤ Real.log (K₂ * (m : ℝ) * (n : ℝ)) :=
        max_le (Real.log_le_log (hg_pos hm hn hu_ge) (hg_le hm hn hu_ge)) hlogK2mn_pos.le
      have hpow_le : (K₁ * (1 + max (Real.log (g m u)) 0)) ^ m ≤
          (K₁ * (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ)))) ^ m :=
        pow_le_pow_left₀
          (mul_nonneg (by linarith) (by linarith [le_max_right (Real.log (g m u)) 0]))
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) m
      rw [show Real.exp (-c * (n : ℝ) * u) = Real.exp (-(c * (n : ℝ)) * u) by ring_nf]
      exact (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans_eq (by dsimp only [B]; ring))
  have hB_exp_le1 : B * Real.exp (-(c * (n : ℝ)) * u₀) ≤ 1 := by
    have hpos1 : 0 < K₁ * (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ))) := by positivity
    have hB_eq : B * Real.exp (-(c * (n : ℝ)) * u₀) =
        Real.exp (Real.log A + (m : ℝ) * (Real.log K₁ +
          Real.log (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ)))) - c * (n : ℝ) * u₀) := by
      dsimp only [B]
      conv_lhs =>
        rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hA),
          ← Real.exp_log (pow_pos hpos1 m), Real.log_pow,
          Real.log_mul (by positivity) (by positivity), ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hB_eq, Real.exp_le_one_iff]
    have hlog_arg_le : 1 + Real.log (K₂ * (m : ℝ) * (n : ℝ)) ≤ (3 + Real.log K₂) * Real.log n := by
      rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by positivity) hm_pos.ne']
      nlinarith [Real.log_le_log hm_pos hmn_cast, Real.log_nonneg hK₂]
    have hlog_outer_le : Real.log (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ))) ≤
        Real.log (3 + Real.log K₂) + Real.log (Real.log n) := by
      rw [← Real.log_mul (by linarith [Real.log_nonneg hK₂]) (by linarith)]
      exact Real.log_le_log (by positivity) hlog_arg_le
    have hlA_le : Real.log A ≤ (m : ℝ) * Real.log A := by nlinarith [Real.log_nonneg hA]
    have hcnu₀ : c * (n : ℝ) * u₀ =
        (18 * L₀ + 18 * c) * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by
      dsimp only [u₀, R, S]; field_simp [hc.ne', hn_pos.ne']
    rw [hcnu₀]
    have h_lln_term : (m : ℝ) * Real.log (Real.log n) ≤
        2 * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * Real.log m)
        (mul_nonneg hm_pos.le (by linarith : 0 ≤ Real.log (Real.log n)))]
    have h_18sc : (m : ℝ) ≤ 18 * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by
      linarith [mul_le_mul_of_nonneg_left hprod_gt.le hm_pos.le]
    have h_lhs_le : Real.log A + (m : ℝ) * (Real.log K₁ +
        Real.log (1 + Real.log (K₂ * (m : ℝ) * (n : ℝ)))) ≤
        (m : ℝ) * (L₀ - 3) + (m : ℝ) * Real.log (Real.log n) := by
      rw [show L₀ - 3 = Real.log A + Real.log K₁ + Real.log (3 + Real.log K₂) by
        dsimp only [L₀]; ring]
      linarith [mul_le_mul_of_nonneg_left (add_le_add_left hlog_outer_le (Real.log K₁)) hm_pos.le]
    have h_L0_sharp : (m : ℝ) * (L₀ - 3) + 2 * ((m : ℝ) * Real.log m * Real.log (Real.log n)) ≤
        18 * L₀ * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by
      linarith [mul_le_mul_of_nonneg_right h_18sc (by linarith : 0 ≤ L₀ - 3)]
    have h_extra : 0 ≤ 18 * c * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by positivity
    linarith
  have htail_le : B * Real.exp (-(c * (n : ℝ)) * u₀) / (c * (n : ℝ)) ≤ (9 / c) * S := calc
    _ ≤ 1 / (c * (n : ℝ)) := div_le_div_of_nonneg_right hB_exp_le1 (by positivity)
    _ ≤ (9 / c) * S := by
      dsimp only [S]; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [mul_le_mul_of_nonneg_right hsc_ge (mul_nonneg hc.le hn_pos.le)]
  linarith

/-- Master sub-Gaussian onion-partition tail-integral bound with `K₂ * √m / √u` inside `log`:
for `c > 0`, `A ≥ 1`, `K₁ ≥ 1`, `K₂ ≥ 1`, and `M_lim ≥ 0`, there exists `C > 0`
(independent of `m, n`) such that for all `m ≥ 2` and `n ≥ max m 3`,
`∫ u in Ioc 0 M_lim, min 1 (A * exp(-c * n * u) * (K₁ * (1 + max (log (K₂ * √m / √u)) 0)) ^ m)
  ≤ C * (m * log m * log (log n) / n)`. -/
theorem integral_min_one_exp_mul_log_pow_le {c A K₁ K₂ M_lim : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (A * Real.exp (-c * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / Real.sqrt u)) 0)) ^ m) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  refine integral_subgaussian_log_bound hc hA hK₁ hK₂ hM (fun _ ↦ by fun_prop)
    (fun {m n u} hm hn hu ↦ by
      obtain ⟨hm2, hn3, _⟩ := mn_facts hm hn
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (by positivity) (by positivity)) hu
      positivity)
    (fun {m n u} hm hn hu ↦ by
      obtain ⟨hm2, hn3, _⟩ := mn_facts hm hn
      have hm_pos : (0 : ℝ) < m := by positivity
      have hn_pos : (0 : ℝ) < n := by positivity
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hm_pos hn_pos) hu
      have hsu : Real.sqrt m / Real.sqrt n ≤ Real.sqrt u := by
        rw [← Real.sqrt_div hm_pos.le]; exact Real.sqrt_le_sqrt hu
      have hdiv_le : Real.sqrt m / Real.sqrt u ≤ Real.sqrt n := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hu_pos)]
        simpa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] using
          mul_le_mul_of_nonneg_left hsu (Real.sqrt_nonneg n)
      have hsn_le_mn : Real.sqrt n ≤ (m : ℝ) * (n : ℝ) := by
        have hsq := Real.mul_self_sqrt hn_pos.le
        have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left (hdiv_le.trans hsn_le_mn)
        (by linarith)).trans_eq (by ring))

/-- Variant of `integral_min_one_exp_mul_log_pow_le` with `K₂ * √m / u` inside `log`:
for `c > 0`, `A ≥ 1`, `K₁ ≥ 1`, `K₂ ≥ 1`, and `M_lim ≥ 0`, there exists `C > 0`
(independent of `m, n`) such that for all `m ≥ 2` and `n ≥ max m 3`,
`∫ u in Ioc 0 M_lim, min 1 (A * exp(-c * n * u) * (K₁ * (1 + max (log (K₂ * √m / u)) 0)) ^ m)
  ≤ C * (m * log m * log (log n) / n)`. -/
theorem integral_min_one_exp_mul_log_div_pow_le {c A K₁ K₂ M_lim : ℝ}
    (hc : 0 < c) (hA : 1 ≤ A) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (A * Real.exp (-c * (n : ℝ) * u) *
          (K₁ * (1 + max (Real.log (K₂ * Real.sqrt m / u)) 0)) ^ m) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  refine integral_subgaussian_log_bound hc hA hK₁ hK₂ hM (fun _ ↦ by fun_prop)
    (fun {m n u} hm hn hu ↦ by
      obtain ⟨hm2, hn3, _⟩ := mn_facts hm hn
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos (by positivity) (by positivity)) hu
      positivity)
    (fun {m n u} hm hn hu ↦ by
      obtain ⟨hm2, hn3, _⟩ := mn_facts hm hn
      have hm_pos : (0 : ℝ) < m := by positivity
      have hn_pos : (0 : ℝ) < n := by positivity
      have hu_pos : 0 < u := lt_of_lt_of_le (div_pos hm_pos hn_pos) hu
      have hdiv_le : Real.sqrt m / u ≤ (n : ℝ) := by
        rw [div_le_iff₀ hu_pos]
        have h1 : (m : ℝ) ≤ u * (n : ℝ) := (div_le_iff₀ hn_pos).mp hu
        have hsq := Real.mul_self_sqrt hm_pos.le
        have hs1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      rw [mul_div_assoc]
      exact (mul_le_mul_of_nonneg_left
        (hdiv_le.trans (by nlinarith : (n : ℝ) ≤ (m : ℝ) * (n : ℝ))) (by linarith)).trans_eq
        (by ring))

/-- Proposition B.4: sub-Gaussian onion-partition tail integral bound
`∫_{0}^{M_lim} min 1 (exp(-u * n) * (c₀ * √m * max (log (√m / u)) 1) ^ m) du
  ≤ C * (m * log m * log (log n) / n)` for `c₀ ≥ 1`, `M_lim ≥ 0`, and all `m ≥ 2`,
`n ≥ max m 3`. -/
theorem prop_B4_integral_le {c₀ M_lim : ℝ} (hc₀ : 1 ≤ c₀) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (Real.exp (-u * (n : ℝ)) *
          (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integral_min_one_exp_mul_log_div_pow_le
    (c := 1 / 2) (A := 1) (K₁ := c₀) (K₂ := 1) (M_lim := M_lim) (by norm_num) le_rfl hc₀ le_rfl hM
  refine ⟨18 + C₁, by positivity, fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hm2, hn3, _, hlm, _, hlln, _, hsc⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set S : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)
  have hS_nn : 0 ≤ 18 * S := by dsimp only [S]; positivity
  let f : ℝ → ℝ := fun u ↦
    min 1 (Real.exp (-u * (n : ℝ)) * (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m)
  let g : ℝ → ℝ := fun u ↦
    min 1 (1 * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) *
      (c₀ * (1 + max (Real.log (1 * Real.sqrt m / u)) 0)) ^ m)
  have hf_meas : Measurable f := by dsimp only [f]; fun_prop
  have hg_meas : Measurable g := by dsimp only [g]; fun_prop
  have hf_nn : ∀ u ∈ Ioc (0 : ℝ) M_lim, 0 ≤ f u := fun _ _ ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_right _ _))) _))
  have hf_le1 : ∀ u ∈ Ioc (0 : ℝ) M_lim, f u ≤ 1 := fun _ _ ↦ min_le_left _ _
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    le_min zero_le_one (mul_nonneg (by positivity) (pow_nonneg (mul_nonneg (by linarith)
      (by linarith [le_max_right (Real.log (1 * Real.sqrt m / u)) 0])) _))
  have hg_le1 : ∀ u ∈ Ioc (0 : ℝ) M_lim, g u ≤ 1 := fun _ _ ↦ min_le_left _ _
  refine (setIntegral_Ioc_split_gen (tail := C₁ * S) hM hS_nn
    (mul_nonneg hC₁_pos.le (div_nonneg (by positivity) hn_pos.le))
    hf_meas hf_nn hf_le1 fun _ ↦ ?_).trans_eq (by ring)
  have hint_f := integrableOn_Ioc_bound hf_meas hf_nn hf_le1
  have hint_g := integrableOn_Ioc_bound hg_meas (fun u _ ↦ hg_nn u) hg_le1
  calc
    ∫ u in Ioc (18 * S) M_lim, f u ≤ ∫ u in Ioc (18 * S) M_lim, g u :=
      setIntegral_mono_on (hint_f.mono_set (Ioc_subset_Ioc_left hS_nn))
        (hint_g.mono_set (Ioc_subset_Ioc_left hS_nn)) measurableSet_Ioc fun u hu ↦ by
        refine min_le_min le_rfl ?_
        have hexp_sm : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) * (Real.sqrt m) ^ m ≤ 1 := by
          rw [← Real.exp_log (pow_pos (Real.sqrt_pos.mpr hm_pos) m), Real.log_pow,
            Real.log_sqrt hm_pos.le, ← Real.exp_add, Real.exp_le_one_iff]
          have hnu : 18 * ((m : ℝ) * Real.log m * Real.log (Real.log n)) < (n : ℝ) * u := by
            have h1 := mul_lt_mul_of_pos_left hu.1 hn_pos
            dsimp only [S] at h1
            have h2 : (n : ℝ) * (18 * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ))) =
                18 * ((m : ℝ) * Real.log m * Real.log (Real.log n)) := by field_simp [hn_pos.ne']
            linarith
          have hmlm_nn : 0 ≤ (m : ℝ) * Real.log m := mul_nonneg hm_pos.le (by linarith)
          linarith [mul_le_mul_of_nonneg_left
            (by linarith : (3 / 2 : ℝ) ≤ 18 * Real.log (Real.log n)) hmlm_nn]
        have hmax_le : max (Real.log (Real.sqrt m / u)) 1 ≤
            1 + max (Real.log (1 * Real.sqrt m / u)) 0 := by
          rw [one_mul]
          exact max_le (by linarith [le_max_left (Real.log (Real.sqrt m / u)) 0])
            (by linarith [le_max_right (Real.log (Real.sqrt m / u)) 0])
        have hpow_le : (c₀ * max (Real.log (Real.sqrt m / u)) 1) ^ m ≤
            (c₀ * (1 + max (Real.log (1 * Real.sqrt m / u)) 0)) ^ m :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hmax_le (by linarith)) m
        calc
          _ = Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) *
                (Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) * (Real.sqrt m) ^ m) *
                (c₀ * max (Real.log (Real.sqrt m / u)) 1) ^ m := by
              rw [mul_pow, mul_pow, show Real.exp (-u * (n : ℝ)) =
                Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) by
                rw [← Real.exp_add]; congr 1; ring]; ring
          _ ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) * u) * 1 *
                (c₀ * (1 + max (Real.log (1 * Real.sqrt m / u)) 0)) ^ m :=
              mul_le_mul (mul_le_mul_of_nonneg_left hexp_sm (Real.exp_pos _).le)
                hpow_le (pow_nonneg (by positivity) _) (by positivity)
          _ = _ := by ring
    _ ≤ ∫ u in Ioc 0 M_lim, g u := setIntegral_mono_set hint_g (Eventually.of_forall hg_nn)
        (Ioc_subset_Ioc_left hS_nn).eventuallySubset
    _ ≤ C₁ * S := hC₁ hm hn

private lemma mul_log_log_le_six_mul_log {m n : ℕ} (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    (m : ℝ) * Real.log (Real.log n) ≤ 6 * (n : ℝ) * Real.log m := by
  obtain ⟨_, hn3, hmn_cast, hlm_gt, hln_gt1, _, _, _⟩ := mn_facts hm hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hll_le_ln : Real.log (Real.log n) ≤ Real.log n :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  by_cases hmsqn : (m : ℝ) ≤ Real.sqrt n
  · have hln_le : Real.log (n : ℝ) ≤ 4 * Real.sqrt (Real.sqrt n) := by
      have h1 := log_le_two_sqrt (Real.sqrt_pos.mpr hn_pos)
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt n) := by
        rw [Real.log_sqrt hn_pos.le]; ring
      linarith
    have hprod : (m : ℝ) * Real.log (Real.log n) ≤
        Real.sqrt n * (4 * Real.sqrt (Real.sqrt n)) :=
      mul_le_mul hmsqn (hll_le_ln.trans hln_le) (Real.log_pos (by linarith)).le (Real.sqrt_nonneg _)
    have h4rt_le_sn : Real.sqrt (Real.sqrt n) ≤ Real.sqrt n := by
      have hsq := Real.mul_self_sqrt (Real.sqrt_nonneg n)
      have hs1 : 1 ≤ Real.sqrt (Real.sqrt n) :=
        Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by linarith))
      nlinarith
    have hsn_sq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    nlinarith
  · push Not at hmsqn
    have hln_lt_2lm : Real.log n < 2 * Real.log m := by
      have := Real.log_lt_log (Real.sqrt_pos.mpr hn_pos) hmsqn
      rw [Real.log_sqrt hn_pos.le] at this; linarith
    nlinarith

private lemma prop_B2_exp_le_one {c₀ : ℝ} {m n : ℕ} (hc₀ : 1 ≤ c₀) (hm : 2 ≤ m) (hn : max m 3 ≤ n) :
    let K : ℝ := 2 * Real.log c₀ + 5
    let u₀ : ℝ := (K * ((m : ℝ) * Real.log m + (m : ℝ) * Real.log (Real.log n)) / (n : ℝ)) ^ 2
    let B : ℝ := (c₀ * Real.sqrt m * Real.log (Real.sqrt m * (n : ℝ) ^ 2)) ^ m
    B * Real.exp (-(n : ℝ) * Real.sqrt u₀) ≤ 1 := by
  intro K u₀ B
  obtain ⟨hm2, hn3, hmn_cast, hlm_gt, hln_gt1, hlln_gt, _, _⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hsmn2_gt_e : Real.exp 1 < Real.sqrt m * (n : ℝ) ^ 2 := by
    have hs1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
    nlinarith [Real.exp_one_lt_d9]
  have hlog_smn2_gt1 : 1 < Real.log (Real.sqrt m * (n : ℝ) ^ 2) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hsmn2_gt_e
  have hpos_base : 0 < c₀ * Real.sqrt m * Real.log (Real.sqrt m * (n : ℝ) ^ 2) := by positivity
  have hB_eq : B * Real.exp (-(n : ℝ) * Real.sqrt u₀) =
      Real.exp ((m : ℝ) * Real.log (c₀ * Real.sqrt m * Real.log (Real.sqrt m * (n : ℝ) ^ 2)) -
        (n : ℝ) * Real.sqrt u₀) := by
    dsimp only [B]
    conv_lhs => rw [← Real.exp_log (pow_pos hpos_base m), Real.log_pow, ← Real.exp_add]
    congr 1; ring
  rw [hB_eq, Real.exp_le_one_iff]
  have hlog_base : Real.log (c₀ * Real.sqrt m * Real.log (Real.sqrt m * (n : ℝ) ^ 2)) ≤
      K * (Real.log m + Real.log (Real.log n)) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by positivity) hs.ne', Real.log_sqrt hm_pos.le]
    have harg3 : Real.sqrt m * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hsm_le_n : Real.sqrt m ≤ (n : ℝ) := by
        have hsq := Real.mul_self_sqrt hm_pos.le
        have hs1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
        nlinarith
      rw [show (n : ℝ) ^ 3 = (n : ℝ) * (n : ℝ) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right hsm_le_n (by positivity)
    have hlog3 : Real.log (Real.sqrt m * (n : ℝ) ^ 2) ≤ 3 * Real.log n := by
      have := Real.log_le_log (by positivity) harg3
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hll3 :
        Real.log (Real.log (Real.sqrt m * (n : ℝ) ^ 2)) ≤ 2 + Real.log (Real.log n) := by
      have h1 : Real.log (Real.log (Real.sqrt m * (n : ℝ) ^ 2)) ≤ Real.log (3 * Real.log n) :=
        Real.log_le_log (by linarith) hlog3
      have h3_mul : Real.log (3 * Real.log n) = Real.log 3 + Real.log (Real.log n) :=
        Real.log_mul (by norm_num) (by linarith)
      have hl3_lt2 : Real.log 3 < 2 := by
        rw [Real.log_lt_iff_lt_exp (by positivity)]
        have hexp2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_one_gt_d9]
      linarith
    dsimp only [K]; nlinarith [Real.log_nonneg hc₀]
  have hsu₀ :
      Real.sqrt u₀ = K * ((m : ℝ) * Real.log m + (m : ℝ) * Real.log (Real.log n)) / (n : ℝ) :=
    Real.sqrt_sq (by have := Real.log_nonneg hc₀; dsimp only [K]; positivity)
  have hnu₀ : (n : ℝ) * Real.sqrt u₀ =
      K * ((m : ℝ) * (Real.log m + Real.log (Real.log n))) := by
    rw [hsu₀]; field_simp [hn_pos.ne']
  linarith [mul_le_mul_of_nonneg_left hlog_base hm_pos.le]

private lemma prop_B2_regime2_bound {K : ℝ} {m n : ℕ}
    (hK : 5 ≤ K) (hm : 2 ≤ m) (hn : max m 3 ≤ n) (hreg : (m : ℝ) * Real.log m < n) :
    let S : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)
    let A₁ : ℝ := (m : ℝ) * Real.log m
    let A₂ : ℝ := (m : ℝ) * Real.log (Real.log n)
    let u₀ : ℝ := (K * (A₁ + A₂) / (n : ℝ)) ^ 2
    u₀ ≤ 36 * K ^ 2 * S ∧ 2 * (K * (A₁ + A₂) + 1) / (n : ℝ) ^ 2 ≤ (28 * K + 18) * S := by
  intro S A₁ A₂ u₀
  obtain ⟨hm2, hn3, _, hlm_gt, _, hlln_gt, _, hsc⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hA₁_nn : 0 ≤ A₁ := by dsimp only [A₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
  have hA₂_le : A₂ ≤ 6 * (n : ℝ) * Real.log m := mul_log_log_le_six_mul_log hm hn
  have hA₁_sq : A₁ ^ 2 / (n : ℝ) ^ 2 ≤ 12 * S := by
    rw [div_le_iff₀ (pow_pos hn_pos 2), mul_assoc,
      show S * (n : ℝ) ^ 2 = A₁ * Real.log (Real.log n) * (n : ℝ) by
        dsimp only [S, A₁]; field_simp [hn_pos.ne']]
    have h1 : A₁ ≤ 12 * (A₁ * Real.log (Real.log n)) := by
      linarith [mul_le_mul_of_nonneg_left hlln_gt.le hA₁_nn]
    linarith [mul_le_mul h1 hreg.le (by positivity) (by positivity)]
  have hA₂_sq : A₂ ^ 2 / (n : ℝ) ^ 2 ≤ 6 * S := by
    rw [div_le_iff₀ (pow_pos hn_pos 2), mul_assoc,
      show S * (n : ℝ) ^ 2 = (n : ℝ) * Real.log m * A₂ by
        dsimp only [S, A₂]; field_simp [hn_pos.ne']]
    linarith [mul_le_mul_of_nonneg_right hA₂_le hA₂_nn]
  refine ⟨?_, ?_⟩
  · have h_quad : u₀ = K ^ 2 * ((A₁ + A₂) ^ 2 / (n : ℝ) ^ 2) := by dsimp only [u₀]; ring
    have h_2ab : (A₁ + A₂) ^ 2 / (n : ℝ) ^ 2 ≤
        2 * (A₁ ^ 2 / (n : ℝ) ^ 2) + 2 * (A₂ ^ 2 / (n : ℝ) ^ 2) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (A₁ - A₂)]) (by positivity)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (A₁ + A₂) ^ 2 / (n : ℝ) ^ 2 ≤ 36 * S)
      (sq_nonneg K)]
  · rw [div_le_iff₀ (pow_pos hn_pos 2), mul_assoc]
    set sc : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n)
    have hS_n2 : S * (n : ℝ) ^ 2 = sc * (n : ℝ) := by dsimp only [S, sc]; field_simp [hn_pos.ne']
    have hA₁_sc : A₁ ≤ 12 * sc := by
      have := mul_le_mul_of_nonneg_left hlln_gt.le hA₁_nn
      dsimp only [sc, A₁] at this ⊢; linarith
    have hA₂_sc : A₂ ≤ 2 * sc := by
      have := mul_le_mul_of_nonneg_left hlm_gt.le hA₂_nn
      have hsc_eq : sc = A₂ * Real.log m := by dsimp only [sc, A₂]; ring
      linarith
    have h1_sc : (1 : ℝ) ≤ 9 * sc := by linarith
    have hKA : K * (A₁ + A₂) ≤ K * (14 * sc) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    rw [hS_n2]
    have h1_le_n : (1 : ℝ) ≤ n := by linarith
    calc
      2 * (K * (A₁ + A₂) + 1) ≤ (28 * K + 18) * sc * 1 := by linarith
      _ ≤ (28 * K + 18) * sc * (n : ℝ) := mul_le_mul_of_nonneg_left h1_le_n (by positivity)
      _ = (28 * K + 18) * (sc * (n : ℝ)) := by ring

/-- Proposition B.2: sub-exponential onion-partition tail integral bound
`∫_{0}^{M_lim} min 1 (exp(-√u * n) * (c₀ * √m * max (log (√m / u)) 1) ^ m) du
  ≤ C * (m * log m * log (log n) / n)` for fixed `c₀ ≥ 1`, `M_lim ≥ 0`, and all `m ≥ 2`,
`n ≥ max m 3`. -/
theorem prop_B2_integral_le {c₀ M_lim : ℝ} (hc₀ : 1 ≤ c₀) (hM : 0 ≤ M_lim) :
    ∃ C > 0, ∀ {m n : ℕ}, 2 ≤ m → max m 3 ≤ n →
      ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (Real.exp (-Real.sqrt u * (n : ℝ)) *
          (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m) ≤
        C * ((m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)) := by
  set K : ℝ := 2 * Real.log c₀ + 5
  have hK_ge5 : 5 ≤ K := by dsimp only [K]; linarith [Real.log_nonneg hc₀]
  refine ⟨max (12 * (M_lim + 1)) (96 * K ^ 2 + 12 * K + 36), by positivity, fun {m n} hm hn ↦ ?_⟩
  obtain ⟨hm2, hn3, _, hlm_gt, _, hlln_gt, _, hsc⟩ := mn_facts hm hn
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  set S : ℝ := (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ)
  have hS_pos : 0 < S := div_pos (by linarith) hn_pos
  by_cases hregime : (n : ℝ) ≤ (m : ℝ) * Real.log m
  · have hmlm_div_ge1 : 1 ≤ (m : ℝ) * Real.log m / (n : ℝ) := (one_le_div hn_pos).mpr hregime
    have hS_ge : (1 : ℝ) / 12 ≤ S := by
      dsimp only [S]
      linarith [mul_le_mul hmlm_div_ge1 hlln_gt.le (by positivity) (by positivity),
        show ((m : ℝ) * Real.log m / (n : ℝ)) * Real.log (Real.log n) =
          (m : ℝ) * Real.log m * Real.log (Real.log n) / (n : ℝ) by ring]
    have hint_le := setIntegral_Ioc_le_const
      (f := fun u ↦ min 1 (Real.exp (-Real.sqrt u * (n : ℝ)) *
        (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m))
      hM (by fun_prop)
      (fun _ _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_right _ _))) _)))
      (fun _ _ ↦ min_le_left _ _)
    exact (hint_le.trans (by nlinarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_pos.le)
  · push Not at hregime
    set A₁ : ℝ := (m : ℝ) * Real.log m
    set A₂ : ℝ := (m : ℝ) * Real.log (Real.log n)
    set u₀ : ℝ := (K * (A₁ + A₂) / (n : ℝ)) ^ 2
    have hsu₀ : Real.sqrt u₀ = K * (A₁ + A₂) / (n : ℝ) := Real.sqrt_sq (by positivity)
    have hu₀_ge_inv_n2 : 1 / (n : ℝ) ^ 2 ≤ u₀ := by
      dsimp only [u₀]; rw [div_pow]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hA₁_ge1 : 1 ≤ A₁ := by dsimp only [A₁]; nlinarith
      have hA₂_nn : 0 ≤ A₂ := by dsimp only [A₂]; positivity
      have : 1 ≤ K * (A₁ + A₂) := by nlinarith
      nlinarith
    set B : ℝ := (c₀ * Real.sqrt m * Real.log (Real.sqrt m * (n : ℝ) ^ 2)) ^ m
    have hsmn2_gt_e : Real.exp 1 < Real.sqrt m * (n : ℝ) ^ 2 := by
      have hs1 : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by linarith)
      nlinarith [Real.exp_one_lt_d9]
    have hlog_smn2_gt1 : 1 < Real.log (Real.sqrt m * (n : ℝ) ^ 2) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hsmn2_gt_e
    have hsplit := setIntegral_Ioc_split_exp_sqrt_le
      (f := fun u ↦ min 1 (Real.exp (-Real.sqrt u * (n : ℝ)) *
        (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m))
      (u₀ := u₀) (B := B) (r := (n : ℝ)) hM (sq_nonneg _)
      (pow_nonneg (mul_nonneg (by positivity) (zero_le_one.trans hlog_smn2_gt1.le)) m)
      hn_pos (by fun_prop)
      (fun _ _ ↦ le_min zero_le_one (mul_nonneg (Real.exp_pos _).le
        (pow_nonneg (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_right _ _))) _)))
      (fun _ _ ↦ min_le_left _ _) (fun u hu ↦ by
        refine (min_le_right _ _).trans ?_
        have hu_ge : 1 / (n : ℝ) ^ 2 ≤ u := hu₀_ge_inv_n2.trans hu.1.le
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_ge
        have hdiv_le : Real.sqrt m / u ≤ Real.sqrt m * (n : ℝ) ^ 2 := by
          rw [div_le_iff₀ hu_pos]
          nlinarith [(div_le_iff₀ (by positivity)).mp hu_ge, Real.sqrt_nonneg m]
        have hmax_le : max (Real.log (Real.sqrt m / u)) 1 ≤ Real.log (Real.sqrt m * (n : ℝ) ^ 2) :=
          max_le (Real.log_le_log (by positivity) hdiv_le) hlog_smn2_gt1.le
        have hpow_le : (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m ≤ B :=
          pow_le_pow_left₀ (mul_nonneg (by positivity) (le_trans zero_le_one (le_max_right _ _)))
            (mul_le_mul_of_nonneg_left hmax_le (by positivity)) m
        rw [show Real.exp (-Real.sqrt u * (n : ℝ)) = Real.exp (-(n : ℝ) * Real.sqrt u) by ring_nf,
          mul_comm B]
        exact mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    have hB_exp_le1 : B * Real.exp (-(n : ℝ) * Real.sqrt u₀) ≤ 1 := prop_B2_exp_le_one hc₀ hm hn
    obtain ⟨hu₀_le, h_rhs_bound⟩ := prop_B2_regime2_bound hK_ge5 hm hn hregime
    have htail_le : B * (2 * ((n : ℝ) * Real.sqrt u₀ + 1) / (n : ℝ) ^ 2 *
        Real.exp (-(n : ℝ) * Real.sqrt u₀)) ≤ (28 * K + 18) * S := by
      have hnsu₀ : (n : ℝ) * Real.sqrt u₀ = K * (A₁ + A₂) := by
        rw [hsu₀]; field_simp [hn_pos.ne']
      calc
        _ = (2 * (K * (A₁ + A₂) + 1) / (n : ℝ) ^ 2) *
              (B * Real.exp (-(n : ℝ) * Real.sqrt u₀)) := by rw [hnsu₀]; ring
        _ ≤ 2 * (K * (A₁ + A₂) + 1) / (n : ℝ) ^ 2 :=
            mul_le_of_le_one_right (by positivity) hB_exp_le1
        _ ≤ (28 * K + 18) * S := h_rhs_bound
    have hcoeff_le : 36 * K ^ 2 + (28 * K + 18) ≤ 96 * K ^ 2 + 12 * K + 36 := by
      have hsq : 16 * K ≤ 60 * K ^ 2 := by nlinarith
      linarith
    have htotal : ∫ u in Ioc (0 : ℝ) M_lim,
        min 1 (Real.exp (-Real.sqrt u * (n : ℝ)) *
          (c₀ * Real.sqrt m * max (Real.log (Real.sqrt m / u)) 1) ^ m) ≤
        (96 * K ^ 2 + 12 * K + 36) * S :=
      hsplit.trans (calc
        _ ≤ 36 * K ^ 2 * S + (28 * K + 18) * S := add_le_add hu₀_le htail_le
        _ = (36 * K ^ 2 + (28 * K + 18)) * S := by ring
        _ ≤ (96 * K ^ 2 + 12 * K + 36) * S := mul_le_mul_of_nonneg_right hcoeff_le hS_pos.le)
    exact htotal.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS_pos.le)

end Papers.arxiv_2209_08657

end
