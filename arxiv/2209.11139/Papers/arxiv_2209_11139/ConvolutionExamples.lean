module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yevgeniy Kovchegov, Alex Negrón, Clarice Pertel, and Christopher Wang,
"Extensions of True Skewness for Unimodal Distributions", arXiv:2209.11139 (v1),
https://arxiv.org/abs/2209.11139. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Group.Convolution
public import Papers.arxiv_2209_11139.DominanceCriteria

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2209_11139.Properties
import TauCeti.Probability.Density

/-!
# Convolution Examples for True Skewness

This module formalizes Section 4.1 ("Sums and products of truly skewed random variables") of
Kovchegov, Negrón, Pertel, and Wang (`arXiv:2209.11139v1`) under standard Lean axioms:

1. **Piecewise step counterexample**: for $1/2 < \lambda < 1$, the density
   $\lambda\,\mathbf{1}_{(0, 1]} + (1 - \lambda)\,\mathbf{1}_{(1, 2)}$ is non-increasing on
   $(0, 2)$ and hence truly positively skewed (`isTrulyPositivelySkewed_stepSkewMeasure`).
2. **Self-convolution failure at $\lambda = 3 / 5$**: the self-convolution
   $Z = \mu_{3/5} ∗ \mu_{3/5}$ has unique median $m = -2 + \sqrt{43/3}$ and satisfies
   $\nu_{51/50}(Z) < \nu_1(Z)$ (`pMean_lt_pMean_one_stepSkewConv_three_fifths`), so $Z$ is
   neither truly positively skewed nor truly non-negatively skewed.
3. **Decreasing linear densities**: for every $h > 0$,
   $f_h(x) = (h - h^2 x / 2)\,\mathbf{1}_{(0, 2/h)}$ and its self-convolution are both truly
   positively skewed.

## Source correspondence

`SkewnessJournalARXIV.tex`: Section 4.1, lines 1177–1195
(`\eqref{counterexample density}`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2209_11139

/-! ### 0. General convolution-density and interval-integral helpers -/

/-- Convolution of two measures presented by nonnegative Lebesgue densities equals the
Lebesgue-density measure of the pointwise convolution integral. -/
private lemma withDensity_conv_withDensity_eq {f g h : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf_nn : ∀ x, 0 ≤ f x)
    [SFinite (volume.withDensity fun x ↦ ENNReal.ofReal (g x))]
    (hconv : ∀ z : ℝ, ∫⁻ x, ENNReal.ofReal (f x * g (z - x)) = ENNReal.ofReal (h z)) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) ∗
        (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (h z) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [Measure.lintegral_conv hφ,
    lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ hh.ennreal_ofReal hφ]
  simp only [Pi.mul_apply]
  have hinner : ∀ x : ℝ,
      ∫⁻ y, φ (x + y) ∂(volume.withDensity fun y ↦ ENNReal.ofReal (g y)) =
        ∫⁻ z, ENNReal.ofReal (g (z - x)) * φ z := by
    intro x
    rw [lintegral_withDensity_eq_lintegral_mul _ hg.ennreal_ofReal (by fun_prop)]
    simp only [Pi.mul_apply]
    have hshift := lintegral_add_left_eq_self (μ := volume)
      (fun y : ℝ ↦ ENNReal.ofReal (g y) * φ (x + y)) (-x)
    rw [← hshift]
    refine lintegral_congr fun z ↦ ?_
    rw [neg_add_eq_sub, add_sub_cancel]
  simp_rw [hinner]
  have hmul : ∀ x : ℝ,
      ENNReal.ofReal (f x) * ∫⁻ z, ENNReal.ofReal (g (z - x)) * φ z =
        ∫⁻ z, ENNReal.ofReal (f x) * (ENNReal.ofReal (g (z - x)) * φ z) :=
    fun x ↦ (lintegral_const_mul _ (by fun_prop)).symm
  simp_rw [hmul]
  rw [lintegral_lintegral_swap (by fun_prop)]
  refine lintegral_congr fun z ↦ ?_
  have hrhs : ∫⁻ x, ENNReal.ofReal (f x) * (ENNReal.ofReal (g (z - x)) * φ z) =
      (∫⁻ x, ENNReal.ofReal (f x * g (z - x))) * φ z := by
    rw [← lintegral_mul_const _ (by fun_prop)]
    refine lintegral_congr fun x ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (hf_nn x)]
  rw [hrhs, hconv z]

/-- Integral of `(c * x + d) * (m - x) ^ (p - 1)` over `a..b` with `a ≤ b ≤ m` and `1 < p`. -/
private lemma integral_linear_mul_sub_rpow {c d m a b p : ℝ}
    (hab : a ≤ b) (hbm : b ≤ m) (hp1 : 1 < p) :
    ∫ x in a..b, (c * x + d) * (m - x) ^ (p - 1) =
      ((c * m + d) * ((m - a) ^ p - (m - b) ^ p) / p) -
        c * ((m - a) ^ (p + 1) - (m - b) ^ (p + 1)) / (p + 1) := by
  have hp0 : 0 < p := by linarith
  have hp_add0 : 0 < p + 1 := by linarith
  let G : ℝ → ℝ := fun x ↦
    -((c * m + d) / p) * (m - x) ^ p + (c / (p + 1)) * (m - x) ^ (p + 1)
  have hcont : ContinuousOn G (Icc a b) := Continuous.continuousOn
    ((continuous_const.mul ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hp0.le)).add (continuous_const.mul
        ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp_add0.le)))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt G ((c * x + d) * (m - x) ^ (p - 1)) x := fun x hx ↦ by
    have hmx_pos : 0 < m - x := sub_pos.mpr (lt_of_lt_of_le hx.2 hbm)
    have hlin : HasDerivAt (fun t : ℝ ↦ m - t) (-1) x := by
      simpa using (hasDerivAt_const x m).fun_sub (hasDerivAt_id x)
    have hd1 := (hlin.rpow_const (Or.inl hmx_pos.ne') (p := p)).const_mul (-((c * m + d) / p))
    have hd2 := (hlin.rpow_const (Or.inl hmx_pos.ne') (p := p + 1)).const_mul (c / (p + 1))
    refine (hd1.fun_add hd2).congr_deriv ?_
    have hrp : (m - x) ^ (p + 1 - 1) = (m - x) ^ (p - 1) * (m - x) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one hmx_pos.ne' (p - 1), sub_add_cancel]
    rw [hrp]; field_simp [hp0.ne', hp_add0.ne']; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (c * x + d) * (m - x) ^ (p - 1)) volume a b :=
    Continuous.intervalIntegrable (((continuous_const.mul continuous_id).add continuous_const).mul
      ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp1.le))) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  dsimp [G]; field_simp [hp0.ne', hp_add0.ne']; ring

/-- Integral of `(c * x + d) * (x - m) ^ (p - 1)` over `a..b` with `m ≤ a ≤ b` and `1 < p`. -/
private lemma integral_linear_mul_rpow_sub {c d m a b p : ℝ}
    (hma : m ≤ a) (hab : a ≤ b) (hp1 : 1 < p) :
    ∫ x in a..b, (c * x + d) * (x - m) ^ (p - 1) =
      ((c * m + d) * ((b - m) ^ p - (a - m) ^ p) / p) +
        c * ((b - m) ^ (p + 1) - (a - m) ^ (p + 1)) / (p + 1) := by
  have hp0 : 0 < p := by linarith
  have hp_add0 : 0 < p + 1 := by linarith
  let H : ℝ → ℝ := fun x ↦
    ((c * m + d) / p) * (x - m) ^ p + (c / (p + 1)) * (x - m) ^ (p + 1)
  have hcont : ContinuousOn H (Icc a b) := Continuous.continuousOn
    ((continuous_const.mul ((continuous_id.sub continuous_const).rpow_const
      fun _ ↦ Or.inr hp0.le)).add (continuous_const.mul
        ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr hp_add0.le)))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt H ((c * x + d) * (x - m) ^ (p - 1)) x := fun x hx ↦ by
    have hxm_pos : 0 < x - m := sub_pos.mpr (lt_of_le_of_lt hma hx.1)
    have hlin : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := by
      simpa using (hasDerivAt_id x).fun_sub (hasDerivAt_const x m)
    have hd1 := (hlin.rpow_const (Or.inl hxm_pos.ne') (p := p)).const_mul ((c * m + d) / p)
    have hd2 := (hlin.rpow_const (Or.inl hxm_pos.ne') (p := p + 1)).const_mul (c / (p + 1))
    refine (hd1.fun_add hd2).congr_deriv ?_
    have hrp : (x - m) ^ (p + 1 - 1) = (x - m) ^ (p - 1) * (x - m) := by
      rw [add_sub_cancel_right, ← Real.rpow_add_one hxm_pos.ne' (p - 1), sub_add_cancel]
    rw [hrp]; field_simp [hp0.ne', hp_add0.ne']; ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ (c * x + d) * (x - m) ^ (p - 1)) volume a b :=
    Continuous.intervalIntegrable (((continuous_const.mul continuous_id).add continuous_const).mul
      ((continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp1.le))) a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv hint]
  dsimp [H]; field_simp [hp0.ne', hp_add0.ne']; ring

private lemma intervalIntegrable_of_integrable_max_sub_left {f : ℝ → ℝ} {a b m p : ℝ}
    (hab : a ≤ b) (hbm : b ≤ m)
    (hf : Integrable (fun x ↦ f x * (max (m - x) 0) ^ (p - 1)) volume) :
    IntervalIntegrable (fun x ↦ f x * (m - x) ^ (p - 1)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.integrableOn.congr_fun
      (fun _ hx ↦ by dsimp only; rw [max_eq_left (by linarith [hx.2, hbm])]) measurableSet_Ioc)

private lemma intervalIntegrable_of_integrable_max_sub_right {f : ℝ → ℝ} {a b m p : ℝ}
    (hab : a ≤ b) (hma : m ≤ a)
    (hf : Integrable (fun x ↦ f x * (max (x - m) 0) ^ (p - 1)) volume) :
    IntervalIntegrable (fun x ↦ f x * (x - m) ^ (p - 1)) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hf.integrableOn.congr_fun
      (fun _ hx ↦ by dsimp only; rw [max_eq_left (by linarith [hx.1, hma])]) measurableSet_Ioc)

private lemma rpow_mul_self_add_one {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    x * x ^ p = x ^ (p + 1) := by
  rw [← Real.rpow_one_add' hx.le (by linarith : 1 + p ≠ 0), add_comm]

private lemma integral_mul_max_sub_left_eq_Icc {f : ℝ → ℝ} {m p : ℝ}
    (hm0 : 0 ≤ m) (hp1 : 1 < p) (hf0 : ∀ x ≤ 0, f x = 0)
    (hint : Integrable (fun x : ℝ ↦ f x * (max (m - x) 0) ^ (p - 1)) volume) :
    ∫ x, f x * (max (m - x) 0) ^ (p - 1) = ∫ x in (0 : ℝ)..m, f x * (m - x) ^ (p - 1) := by
  have hz1 : ∫ x in Iic (0 : ℝ), f x * (max (m - x) 0) ^ (p - 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hf0 x hx, zero_mul]
  have hz2 : ∫ x in Ioi m, f x * (max (m - x) 0) ^ (p - 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [max_eq_right (sub_nonpos.mpr (mem_Ioi.mp hx).le),
        Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    ← Ioc_union_Ioi_eq_Ioi hm0,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    hz1, hz2, zero_add, add_zero, ← intervalIntegral.integral_of_le hm0]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hm0] at hx
  rw [max_eq_left (sub_nonneg.mpr hx.2)]

private lemma integral_mul_max_sub_right_eq_Icc {f : ℝ → ℝ} {m b p : ℝ}
    (hmb : m ≤ b) (hp1 : 1 < p) (hfb : ∀ x, b ≤ x → f x = 0)
    (hint : Integrable (fun x : ℝ ↦ f x * (max (x - m) 0) ^ (p - 1)) volume) :
    ∫ x, f x * (max (x - m) 0) ^ (p - 1) = ∫ x in m..b, f x * (x - m) ^ (p - 1) := by
  have hz1 : ∫ x in Iic m, f x * (max (x - m) 0) ^ (p - 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      rw [max_eq_right (sub_nonpos.mpr hx), Real.zero_rpow (sub_pos.mpr hp1).ne', mul_zero]
  have hz2 : ∫ x in Ioi b, f x * (max (x - m) 0) ^ (p - 1) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hfb x (mem_Ioi.mp hx).le, zero_mul]
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := m),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    ← Ioc_union_Ioi_eq_Ioi hmb,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint.integrableOn hint.integrableOn,
    hz1, hz2, zero_add, add_zero, ← intervalIntegral.integral_of_le hmb]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hmb] at hx
  rw [max_eq_left (sub_nonneg.mpr hx.1)]

/-! ### 1. Piecewise step counterexample summand (`\eqref{counterexample density}`) -/

/-- Piecewise step density $f(x) = \lambda\,\mathbf{1}_{(0,1]}(x) +
(1 - \lambda)\,\mathbf{1}_{(1,2)}(x)$. -/
def stepSkewDensity (lam x : ℝ) : ℝ :=
  if 0 < x ∧ x ≤ 1 then lam else if 1 < x ∧ x < 2 then 1 - lam else 0

/-- Defining formula for `stepSkewDensity`. -/
theorem stepSkewDensity_def (lam x : ℝ) :
    stepSkewDensity lam x =
      if 0 < x ∧ x ≤ 1 then lam else if 1 < x ∧ x < 2 then 1 - lam else 0 := by
  rfl

/-- `stepSkewDensity` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem stepSkewDensity_of_nonpos {lam x : ℝ} (hx : x ≤ 0) :
    stepSkewDensity lam x = 0 := by
  rw [stepSkewDensity_def, ite_eq_right_iff.mpr (fun h ↦ absurd (h.1.trans_le hx) (lt_irrefl 0)),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]

/-- `stepSkewDensity` vanishes on $[2, \infty)$. -/
@[simp]
theorem stepSkewDensity_of_ge_two {lam x : ℝ} (hx : 2 ≤ x) :
    stepSkewDensity lam x = 0 := by
  rw [stepSkewDensity_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]

private lemma measurable_stepSkewDensity (lam : ℝ) : Measurable (stepSkewDensity lam) := by
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

private lemma stepSkewDensity_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : ℝ) :
    0 ≤ stepSkewDensity lam x := by
  rw [stepSkewDensity_def]
  split_ifs <;> linarith

/-- Probability law on $\mathbb{R}$ with density `stepSkewDensity lam`. -/
def stepSkewMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (stepSkewDensity lam x)

/-- Defining formula for `stepSkewMeasure`. -/
theorem stepSkewMeasure_def (lam : ℝ) :
    stepSkewMeasure lam = volume.withDensity fun x ↦ ENNReal.ofReal (stepSkewDensity lam x) := by
  rfl

/-- For $\lambda \in [0, 1]$, `stepSkewMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_stepSkewMeasure {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsProbabilityMeasure (stepSkewMeasure lam) := by
  refine ⟨?_⟩
  rw [stepSkewMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x : ℝ ↦ ENNReal.ofReal (stepSkewDensity lam x)) =
      fun x ↦ (Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal lam) x +
        (Ioo (1 : ℝ) 2).indicator (fun _ ↦ ENNReal.ofReal (1 - lam)) x := by
    ext x
    rw [stepSkewDensity_def]
    by_cases hx1 : 0 < x ∧ x ≤ 1
    · have hx2 : x ∉ Ioo (1 : ℝ) 2 := fun h ↦ by linarith [h.1, hx1.2]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx1 h),
        indicator_of_mem hx1, indicator_of_notMem hx2, add_zero]
    · by_cases hx2 : 1 < x ∧ x < 2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hx2 h),
          indicator_of_notMem hx1, indicator_of_mem hx2, zero_add]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hx2),
          indicator_of_notMem hx1, indicator_of_notMem hx2, add_zero, ENNReal.ofReal_zero]
  rw [heq, lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_one, mul_one,
    lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
    show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one]

/-- For $1 / 2 < \lambda < 1$, `stepSkewMeasure lam` has moment domain $[1, \infty)$ and is truly
positively skewed with boundary mode $0$. -/
theorem isTrulyPositivelySkewed_stepSkewMeasure {lam : ℝ} (hlo : 1 / 2 < lam) (hhi : lam < 1) :
    pMeanDomain (stepSkewMeasure lam) = Ici 1 ∧
      IsTrulyPositivelySkewed (stepSkewMeasure lam) 0 := by
  have : IsProbabilityMeasure (stepSkewMeasure lam) :=
    isProbabilityMeasure_stepSkewMeasure (by linarith) hhi.le
  have hstep : ∀ z ∈ Ioo (0 : ℝ) 2, stepSkewDensity lam z = if z ≤ 1 then lam else 1 - lam :=
    fun z hz ↦ by
      rw [stepSkewDensity_def]
      rcases le_or_gt z 1 with h1 | h1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz.1, h1⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, hz.2⟩ h,
          ite_eq_right_iff.mpr fun h ↦ by linarith]
  refine isTrulyPositivelySkewed_of_antitoneOn_Ioo (by norm_num : (0 : ℝ) < 2)
    (stepSkewMeasure_def lam) (measurable_stepSkewDensity lam).aemeasurable
    (fun x hx ↦ by
      rw [stepSkewDensity_def]
      split_ifs with h1 h2
      · exact (hx ⟨h1.1, lt_of_le_of_lt h1.2 (by norm_num)⟩).elim
      · exact (hx ⟨lt_trans (by norm_num) h2.1, h2.2⟩).elim
      · rfl)
    (fun x hx ↦ by rw [hstep x hx]; split_ifs <;> linarith)
    (fun x hx y hy hxy ↦ by rw [hstep x hx, hstep y hy]; split_ifs <;> linarith)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 3 / 2, ⟨by norm_num, by norm_num⟩, by norm_num, by
      rw [hstep _ ⟨by norm_num, by norm_num⟩, hstep _ ⟨by norm_num, by norm_num⟩]
      norm_num; linarith⟩

/-! ### 2. Self-convolution $Z = \mu_\lambda ∗ \mu_\lambda$ and counterexample at $\lambda = 3/5$ -/

/-- Explicit piecewise-linear density of the self-convolution
`stepSkewMeasure lam ∗ stepSkewMeasure lam`. -/
def stepSkewConvDensity (lam z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ 1 then lam ^ 2 * z
  else if 1 < z ∧ z ≤ 2 then lam ^ 2 * (2 - z) + 2 * lam * (1 - lam) * (z - 1)
  else if 2 < z ∧ z ≤ 3 then 2 * lam * (1 - lam) * (3 - z) + (1 - lam) ^ 2 * (z - 2)
  else if 3 < z ∧ z < 4 then (1 - lam) ^ 2 * (4 - z)
  else 0

/-- Defining formula for `stepSkewConvDensity`. -/
theorem stepSkewConvDensity_def (lam z : ℝ) :
    stepSkewConvDensity lam z =
      if 0 < z ∧ z ≤ 1 then lam ^ 2 * z
      else if 1 < z ∧ z ≤ 2 then lam ^ 2 * (2 - z) + 2 * lam * (1 - lam) * (z - 1)
      else if 2 < z ∧ z ≤ 3 then 2 * lam * (1 - lam) * (3 - z) + (1 - lam) ^ 2 * (z - 2)
      else if 3 < z ∧ z < 4 then (1 - lam) ^ 2 * (4 - z)
      else 0 := by
  rfl

/-- `stepSkewConvDensity` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem stepSkewConvDensity_of_nonpos {lam z : ℝ} (hz : z ≤ 0) :
    stepSkewConvDensity lam z = 0 := by
  rw [stepSkewConvDensity_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.1]]

/-- `stepSkewConvDensity` vanishes on $[4, \infty)$. -/
@[simp]
theorem stepSkewConvDensity_of_ge_four {lam z : ℝ} (hz : 4 ≤ z) :
    stepSkewConvDensity lam z = 0 := by
  rw [stepSkewConvDensity_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
    ite_eq_right_iff.mpr fun h ↦ by linarith [h.2]]

private lemma measurable_stepSkewConvDensity (lam : ℝ) : Measurable (stepSkewConvDensity lam) := by
  refine Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ (by fun_prop)
    (Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)))
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

private lemma stepSkewConvDensity_nonneg {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (z : ℝ) :
    0 ≤ stepSkewConvDensity lam z := by
  rw [stepSkewConvDensity_def]
  have h1m : 0 ≤ 1 - lam := sub_nonneg.mpr h1
  split_ifs with hz1 hz2 hz3 hz4
  · exact mul_nonneg (sq_nonneg lam) hz1.1.le
  · exact add_nonneg (mul_nonneg (sq_nonneg lam) (by linarith [hz2.2]))
      (mul_nonneg (by positivity) (by linarith [hz2.1]))
  · exact add_nonneg (mul_nonneg (by positivity) (by linarith [hz3.2]))
      (mul_nonneg (sq_nonneg (1 - lam)) (by linarith [hz3.1]))
  · exact mul_nonneg (sq_nonneg (1 - lam)) (by linarith [hz4.2])
  · exact le_rfl

private lemma stepSkewConvDensity_pos_of_Ioo {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {z : ℝ}
    (hz : z ∈ Ioo 0 4) : 0 < stepSkewConvDensity lam z := by
  rw [stepSkewConvDensity_def]
  have h1m : 0 < 1 - lam := sub_pos.mpr h1
  split_ifs with hz1 hz2 hz3 hz4
  · exact mul_pos (sq_pos_of_pos h0) hz1.1
  · linarith [mul_nonneg (sq_nonneg lam) (by linarith [hz2.2] : 0 ≤ 2 - z),
      mul_pos (by positivity : 0 < 2 * lam * (1 - lam)) (sub_pos.mpr hz2.1)]
  · have h2p : 0 ≤ 2 * lam * (1 - lam) := by positivity
    linarith [mul_nonneg h2p (by linarith [hz3.2] : 0 ≤ 3 - z),
      mul_pos (sq_pos_of_pos h1m) (sub_pos.mpr hz3.1)]
  · exact mul_pos (sq_pos_of_pos h1m) (sub_pos.mpr hz4.2)
  · exfalso
    rcases le_or_gt z 1 with h | h
    · exact hz1 ⟨hz.1, h⟩
    · rcases le_or_gt z 2 with h2 | h2
      · exact hz2 ⟨h, h2⟩
      · rcases le_or_gt z 3 with h3 | h3
        · exact hz3 ⟨h2, h3⟩
        · exact hz4 ⟨h3, hz.2⟩

private lemma lintegral_Ioo_const_ofReal {a b c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x, (Ioo a b).indicator (fun _ ↦ ENNReal.ofReal c) x =
      ENNReal.ofReal (c * max 0 (b - a)) := by
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo]
  rcases le_or_gt a b with hab | hba
  · rw [max_eq_right (sub_nonneg.mpr hab), ← ENNReal.ofReal_mul hc]
  · rw [max_eq_left (sub_nonpos.mpr hba.le), mul_zero,
      ENNReal.ofReal_of_nonpos (sub_nonpos.mpr hba.le), mul_zero, ENNReal.ofReal_zero]

private lemma ite_Ioo_mul_ite_Ioo {a b c d c₁ c₂ z x : ℝ} :
    (if x ∈ Ioo a b then c₁ else 0) * (if z - x ∈ Ioo c d then c₂ else 0) =
      if x ∈ Ioo (max a (z - d)) (min b (z - c)) then c₁ * c₂ else 0 := by
  by_cases h1 : x ∈ Ioo a b <;> by_cases h2 : z - x ∈ Ioo c d
  · have hm : x ∈ Ioo (max a (z - d)) (min b (z - c)) :=
      ⟨max_lt h1.1 (by linarith [h2.2]), lt_min h1.2 (by linarith [h2.1])⟩
    simp [h1, h2, hm]
  · have hm : x ∉ Ioo (max a (z - d)) (min b (z - c)) := fun h ↦
      h2 ⟨by linarith [(lt_min_iff.mp h.2).2], by linarith [(max_lt_iff.mp h.1).2]⟩
    simp [h1, h2, hm]
  · have hm : x ∉ Ioo (max a (z - d)) (min b (z - c)) := fun h ↦
      h1 ⟨by linarith [(max_lt_iff.mp h.1).1], by linarith [(lt_min_iff.mp h.2).1]⟩
    simp [h1, h2, hm]
  · have hm : x ∉ Ioo (max a (z - d)) (min b (z - c)) := fun h ↦
      h1 ⟨by linarith [(max_lt_iff.mp h.1).1], by linarith [(lt_min_iff.mp h.2).1]⟩
    simp [h1, h2, hm]

private lemma stepSkewDensity_eq_Ioo {lam x : ℝ} (hx1 : x ≠ 1) :
    stepSkewDensity lam x =
      (if x ∈ Ioo 0 1 then lam else 0) + (if x ∈ Ioo 1 2 then 1 - lam else 0) := by
  rw [stepSkewDensity_def]
  rcases le_or_gt x 0 with hx0 | hx0
  · split_ifs <;> simp only [mem_Ioo] at * <;> linarith
  · rcases lt_or_gt_of_ne hx1 with hx1_lt | hx1_gt
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx0, hx1_lt.le⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx0, hx1_lt⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]), add_zero]
    · rcases lt_or_ge x 2 with hx2 | hx2
      · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx1_gt, hx2⟩ h),
          ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx1_gt, hx2⟩ h), zero_add]
      · split_ifs <;> simp only [mem_Ioo] at * <;> linarith

/-- Exact self-convolution density for `stepSkewMeasure lam` with `0 ≤ lam ≤ 1`. -/
theorem stepSkewMeasure_conv_self {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    stepSkewMeasure lam ∗ stepSkewMeasure lam =
      volume.withDensity fun z ↦ ENNReal.ofReal (stepSkewConvDensity lam z) := by
  have : IsProbabilityMeasure (stepSkewMeasure lam) := isProbabilityMeasure_stepSkewMeasure h0 h1
  refine withDensity_conv_withDensity_eq (measurable_stepSkewDensity lam)
    (measurable_stepSkewDensity lam) (measurable_stepSkewConvDensity lam)
    (stepSkewDensity_nonneg h0 h1) fun z ↦ ?_
  have hne : ∀ t : ℝ, ∀ᵐ x ∂volume, x ≠ t := fun t ↦ ae_iff.mpr (by
    rw [show {x : ℝ | ¬x ≠ t} = {t} by ext x; simp]; exact measure_singleton t)
  let c₁ := lam ^ 2; let c₂ := lam * (1 - lam); let c₃ := (1 - lam) ^ 2
  have hc₁ : 0 ≤ c₁ := sq_nonneg lam
  have hc₂ : 0 ≤ c₂ := mul_nonneg h0 (sub_nonneg.mpr h1)
  have hc₃ : 0 ≤ c₃ := sq_nonneg (1 - lam)
  have hae : (fun x : ℝ ↦
        ENNReal.ofReal (stepSkewDensity lam x * stepSkewDensity lam (z - x))) =ᵐ[volume]
      fun x ↦ (Ioo (max 0 (z - 1)) (min 1 z)).indicator (fun _ ↦ ENNReal.ofReal c₁) x +
        ((Ioo (max 0 (z - 2)) (min 1 (z - 1))).indicator (fun _ ↦ ENNReal.ofReal c₂) x +
          ((Ioo (max 1 (z - 1)) (min 2 z)).indicator (fun _ ↦ ENNReal.ofReal c₂) x +
            (Ioo (max 1 (z - 2)) (min 2 (z - 1))).indicator (fun _ ↦ ENNReal.ofReal c₃) x)) := by
    filter_upwards [hne 1, hne (z - 1)] with x hx1 hxz1
    rw [stepSkewDensity_eq_Ioo hx1, stepSkewDensity_eq_Ioo (fun h ↦ hxz1 (by linarith))]
    have hmul : ((if x ∈ Ioo (0 : ℝ) 1 then lam else 0) +
          (if x ∈ Ioo (1 : ℝ) 2 then 1 - lam else 0)) *
        ((if z - x ∈ Ioo (0 : ℝ) 1 then lam else 0) +
          (if z - x ∈ Ioo (1 : ℝ) 2 then 1 - lam else 0)) =
        (if x ∈ Ioo (max 0 (z - 1)) (min 1 z) then c₁ else 0) +
          ((if x ∈ Ioo (max 0 (z - 2)) (min 1 (z - 1)) then c₂ else 0) +
            ((if x ∈ Ioo (max 1 (z - 1)) (min 2 z) then c₂ else 0) +
              (if x ∈ Ioo (max 1 (z - 2)) (min 2 (z - 1)) then c₃ else 0))) := by
      rw [add_mul, mul_add, mul_add, ite_Ioo_mul_ite_Ioo, ite_Ioo_mul_ite_Ioo,
        ite_Ioo_mul_ite_Ioo, ite_Ioo_mul_ite_Ioo]
      dsimp [c₁, c₂, c₃]; simp only [sq, mul_comm (1 - lam) lam, add_assoc, sub_zero]
    rw [hmul, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [Set.indicator, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hae,
    lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
    lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
    lintegral_add_left (measurable_const.indicator measurableSet_Ioo),
    lintegral_Ioo_const_ofReal hc₁, lintegral_Ioo_const_ofReal hc₂,
    lintegral_Ioo_const_ofReal hc₂, lintegral_Ioo_const_ofReal hc₃,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; dsimp [c₁, c₂, c₃]
  have hsh : ∀ a b : ℝ, max 0 (min 2 a - max 1 b) = max 0 (min 1 (a - 1) - max 0 (b - 1)) :=
    fun a b ↦ by simp only [min_def, max_def]; split_ifs <;> linarith
  have hle0 : ∀ {u : ℝ}, u ≤ 0 → max 0 (min 1 u - max 0 (u - 1)) = 0 := fun hu ↦ by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have h01 : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 → max 0 (min 1 u - max 0 (u - 1)) = u := fun h0 h1 ↦ by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have h12 : ∀ {u : ℝ}, 1 ≤ u → u ≤ 2 → max 0 (min 1 u - max 0 (u - 1)) = 2 - u := fun h1 h2 ↦ by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have hge2 : ∀ {u : ℝ}, 2 ≤ u → max 0 (min 1 u - max 0 (u - 1)) = 0 := fun hu ↦ by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have ht1 : max 0 (min 1 (z - 1) - max 0 (z - 2)) =
      max 0 (min 1 (z - 1) - max 0 (z - 1 - 1)) := by rw [show z - 1 - 1 = z - 2 by ring]
  have ht2 : max 0 (min 2 (z - 1) - max 1 (z - 2)) =
      max 0 (min 1 (z - 2) - max 0 (z - 2 - 1)) := by
    rw [hsh, show z - 1 - 1 = z - 2 by ring]
  rw [ht1, hsh z (z - 1), ht2, stepSkewConvDensity_def]
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
      ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
      ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
      ite_eq_right_iff.mpr fun h ↦ by linarith [h.1],
      hle0 hz0, hle0 (by linarith), hle0 (by linarith)]; ring
  · rcases le_or_gt z 1 with hz1 | hz1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hz1⟩ h,
        h01 hz0.le hz1, hle0 (by linarith), hle0 (by linarith)]; ring
    · rcases le_or_gt z 2 with hz2 | hz2
      · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz1, hz2⟩ h,
          h12 hz1.le hz2, h01 (by linarith) (by linarith), hle0 (by linarith)]; ring
      · rcases le_or_gt z 3 with hz3 | hz3
        · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
            ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz2, hz3⟩ h,
            hge2 hz2.le, h12 (by linarith) (by linarith), h01 (by linarith) (by linarith)]; ring
        · rcases lt_or_ge z 4 with hz4 | hz4
          · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz3, hz4⟩ h,
              hge2 (by linarith), hge2 (by linarith), h12 (by linarith) (by linarith)]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
              hge2 (by linarith), hge2 (by linarith), hge2 (by linarith)]; ring

private lemma pMeanDomain_eq_Ici_of_withDensity_Ioo {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → ℝ} {L R : ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x))
    (hfm : AEMeasurable f) (hf_out : ∀ x ∉ Ioo L R, f x = 0) :
    pMeanDomain μ = Ici 1 := by
  have hsupp : μ (Ioo L R)ᶜ = 0 := by
    rw [hμ, withDensity_apply _ measurableSet_Ioo.compl,
      lintegral_eq_zero_iff' hfm.ennreal_ofReal.restrict]
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    simp [hf_out x hx]
  ext p
  rw [mem_pMeanDomain_iff, mem_Ici]
  refine ⟨And.left, fun hp1 ↦ ⟨hp1, ?_⟩⟩
  set B : ℝ := max |L| |R|
  have hB_nn : 0 ≤ B := le_max_of_le_left (abs_nonneg L)
  refine (integrable_const (B ^ (p - 1))).mono' (by fun_prop) ?_
  have hae : ∀ᵐ x ∂μ, x ∈ Ioo L R := by
    rwa [ae_iff, show {x : ℝ | x ∉ Ioo L R} = (Ioo L R)ᶜ from rfl]
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]
  have hxB : |x| ≤ B := abs_le.mpr ⟨by linarith [hx.1, neg_le_abs L, le_max_left |L| |R|],
    by linarith [hx.2, le_abs_self R, le_max_right |L| |R|]⟩
  exact Real.rpow_le_rpow (abs_nonneg x) hxB (sub_nonneg.mpr hp1)

private lemma stepSkewConvDensity_eq_zero_of_notMem {lam z : ℝ} (hz : z ∉ Ioo 0 4) :
    stepSkewConvDensity lam z = 0 := by
  rw [stepSkewConvDensity_def]
  split_ifs with h1 h2 h3 h4
  · exact (hz ⟨h1.1, lt_of_le_of_lt h1.2 (by norm_num)⟩).elim
  · exact (hz ⟨lt_trans (by norm_num) h2.1, lt_of_le_of_lt h2.2 (by norm_num)⟩).elim
  · exact (hz ⟨lt_trans (by norm_num) h3.1, lt_of_le_of_lt h3.2 (by norm_num)⟩).elim
  · exact (hz ⟨lt_trans (by norm_num) h4.1, h4.2⟩).elim
  · rfl

/-- Moment domain of `stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)` is `[1, ∞)`. -/
theorem pMeanDomain_stepSkewConv_three_fifths :
    pMeanDomain (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) = Ici 1 := by
  have : IsProbabilityMeasure (stepSkewMeasure (3 / 5)) :=
    isProbabilityMeasure_stepSkewMeasure (by norm_num) (by norm_num)
  exact pMeanDomain_eq_Ici_of_withDensity_Ioo (L := 0) (R := 4)
    (stepSkewMeasure_conv_self (lam := 3 / 5) (by norm_num) (by norm_num))
    (measurable_stepSkewConvDensity (3 / 5)).aemeasurable
    fun _ hz ↦ stepSkewConvDensity_eq_zero_of_notMem hz

private lemma stepSkewConvDensity_three_fifths_Icc01 {z : ℝ} (hz : z ∈ Icc 0 1) :
    stepSkewConvDensity (3 / 5) z = 9 / 25 * z := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [stepSkewConvDensity_of_nonpos le_rfl]; norm_num
  · rw [stepSkewConvDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz0, hz.2⟩ h]; ring

private lemma stepSkewConvDensity_three_fifths_Icc12 {z : ℝ} (hz : z ∈ Icc 1 2) :
    stepSkewConvDensity (3 / 5) z = 3 / 25 * z + 6 / 25 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz1
  · rw [stepSkewConvDensity_three_fifths_Icc01 ⟨zero_le_one, le_rfl⟩]; norm_num
  · rw [stepSkewConvDensity_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz1, hz.2⟩ h]; ring

private lemma stepSkewConvDensity_three_fifths_Icc23 {z : ℝ} (hz : z ∈ Icc 2 3) :
    stepSkewConvDensity (3 / 5) z = -8 / 25 * z + 28 / 25 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz2
  · rw [stepSkewConvDensity_three_fifths_Icc12 ⟨one_le_two, le_rfl⟩]; norm_num
  · rw [stepSkewConvDensity_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
      ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz2, hz.2⟩ h]; ring

private lemma stepSkewConvDensity_three_fifths_Icc34 {z : ℝ} (hz : z ∈ Icc 3 4) :
    stepSkewConvDensity (3 / 5) z = -4 / 25 * z + 16 / 25 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz3
  · rw [stepSkewConvDensity_three_fifths_Icc23 ⟨by norm_num, le_rfl⟩]; norm_num
  · rcases eq_or_lt_of_le hz.2 with rfl | hz4
    · rw [stepSkewConvDensity_of_ge_four le_rfl]; norm_num
    · rw [stepSkewConvDensity_def, ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_right_iff.mpr fun h ↦ by linarith [h.2],
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz3, hz4⟩ h]; ring

private lemma sqrt_forty_three_thirds_bounds :
    1785938 / (10 ^ 6 : ℝ) < -2 + Real.sqrt (43 / 3) ∧
      -2 + Real.sqrt (43 / 3) < 1785939 / (10 ^ 6 : ℝ) := by
  have hs_lo : 3785938 / (10 ^ 6 : ℝ) < Real.sqrt (43 / 3) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs_hi : Real.sqrt (43 / 3) < 3785939 / (10 ^ 6 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- The self-convolution at $\lambda = 3 / 5$ has unique median $m = -2 + \sqrt{43/3}$. -/
theorem hasUniqueMedian_stepSkewConv_three_fifths :
    HasUniqueMedian (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5))
      (-2 + Real.sqrt (43 / 3)) := by
  have : IsProbabilityMeasure (stepSkewMeasure (3 / 5)) :=
    isProbabilityMeasure_stepSkewMeasure (by norm_num) (by norm_num)
  set Z := stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)
  have hZ : Z = volume.withDensity fun z ↦ ENNReal.ofReal (stepSkewConvDensity (3 / 5) z) :=
    stepSkewMeasure_conv_self (lam := 3 / 5) (by norm_num) (by norm_num)
  have hfm : AEMeasurable (stepSkewConvDensity (3 / 5)) :=
    (measurable_stepSkewConvDensity (3 / 5)).aemeasurable
  have hf_out : ∀ z ∉ Ioo (0 : ℝ) 4, stepSkewConvDensity (3 / 5) z = 0 :=
    fun _ hz ↦ stepSkewConvDensity_eq_zero_of_notMem hz
  have hf_pos : ∀ z ∈ Ioo (0 : ℝ) 4, 0 < stepSkewConvDensity (3 / 5) z := fun z hz ↦
    stepSkewConvDensity_pos_of_Ioo (by norm_num) (by norm_num) hz
  obtain ⟨m₀, _, hm₀⟩ := hasUniqueMedian_of_withDensity_pos_Ioo
    (by norm_num : (0 : ℝ) < 4) hZ hfm hf_out hf_pos
  set m : ℝ := -2 + Real.sqrt (43 / 3)
  have hm_bounds := sqrt_forty_three_thirds_bounds
  have hm1 : 1 < m := by linarith [hm_bounds.1]
  have hm2 : m < 2 := by linarith [hm_bounds.2]
  have hm_sq : 3 * m ^ 2 + 12 * m = 31 := by
    have hsq : Real.sqrt (43 / 3) ^ 2 = 43 / 3 := Real.sq_sqrt (by norm_num)
    have hm_eq : m + 2 = Real.sqrt (43 / 3) := by dsimp [m]; ring
    nlinarith [sq_nonneg (m + 2)]
  have hint_Z : Integrable (stepSkewConvDensity (3 / 5)) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hZ hfm
      (ae_of_all _ (stepSkewConvDensity_nonneg (by norm_num) (by norm_num)))
  have hcdf_m : cdf Z m = 1 / 2 := by
    rw [cdf_eq_real, hZ, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (stepSkewConvDensity_nonneg (lam := 3 / 5) (by norm_num) (by norm_num)))
      measurableSet_Iic hfm.restrict]
    rw [(Iic_union_Ioc_eq_Iic (a := (0 : ℝ)) (by linarith : (0 : ℝ) ≤ m)).symm,
      setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hint_Z.integrableOn hint_Z.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero (fun z hz ↦ stepSkewConvDensity_of_nonpos hz),
      zero_add, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ m),
      ← intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
          hint_Z.integrableOn)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hm1.le).mpr hint_Z.integrableOn)]
    have h1 : ∫ z in (0 : ℝ)..1, stepSkewConvDensity (3 / 5) z = 9 / 50 := by
      rw [intervalIntegral.integral_congr (fun _ hz ↦
          stepSkewConvDensity_three_fifths_Icc01 (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hz)),
        intervalIntegral.integral_const_mul, integral_id]; norm_num
    have h2 : ∫ z in (1 : ℝ)..m, stepSkewConvDensity (3 / 5) z =
        (3 * m ^ 2 + 12 * m - 15) / 50 := by
      have hG : ∀ z ∈ uIcc 1 m,
          HasDerivAt (fun t : ℝ ↦ 3 / 50 * t ^ 2 + 6 / 25 * t) (3 / 25 * z + 6 / 25) z :=
        fun z _ ↦ (((by simpa using hasDerivAt_pow 2 z :
          HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z).const_mul (3 / 50 : ℝ)).fun_add
            ((hasDerivAt_id z).const_mul (6 / 25 : ℝ))).congr_deriv (by ring)
      rw [intervalIntegral.integral_congr (fun _ hz ↦
          stepSkewConvDensity_three_fifths_Icc12
            ⟨(uIcc_of_le hm1.le ▸ hz).1, (uIcc_of_le hm1.le ▸ hz).2.trans hm2.le⟩),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hG
          (Continuous.intervalIntegrable (by fun_prop) _ _)]; ring
    rw [h1, h2, hm_sq]; norm_num
  rcases lt_trichotomy m m₀ with hlt | rfl | hgt
  · exfalso; linarith [(hasUniqueMedian_iff.mp hm₀).2.1 m hlt]
  · exact hm₀
  · exfalso; linarith [(hasUniqueMedian_iff.mp hm₀).2.2 m hgt]

/-- Median $\nu_1(Z) = -2 + \sqrt{43/3}$ for $Z = \mu_{3/5} ∗ \mu_{3/5}$. -/
theorem pMean_one_stepSkewConv_three_fifths :
    pMean (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) 1 = -2 + Real.sqrt (43 / 3) :=
  pMean_one_eq_of_hasUniqueMedian hasUniqueMedian_stepSkewConv_three_fifths

/-- Exact algebraic formula for the balance functional $\Phi_Z(p, \nu_1(Z))$ at $p > 1$. -/
theorem pMeanBalance_stepSkewConv_three_fifths {p : ℝ} (hp1 : 1 < p) :
    let Z := stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)
    let m := -2 + Real.sqrt (43 / 3)
    25 * p * (p + 1) * pMeanBalance Z p m =
      9 * m ^ (p + 1) + 11 * (2 - m) ^ (p + 1) - 6 * (m - 1) ^ (p + 1) -
        4 * (3 - m) ^ (p + 1) - 4 * (4 - m) ^ (p + 1) := by
  intro Z m
  have : IsProbabilityMeasure (stepSkewMeasure (3 / 5)) :=
    isProbabilityMeasure_stepSkewMeasure (by norm_num) (by norm_num)
  have hZ : Z = volume.withDensity fun z ↦ ENNReal.ofReal (stepSkewConvDensity (3 / 5) z) :=
    stepSkewMeasure_conv_self (lam := 3 / 5) (by norm_num) (by norm_num)
  have hfm : AEMeasurable (stepSkewConvDensity (3 / 5)) :=
    (measurable_stepSkewConvDensity (3 / 5)).aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] stepSkewConvDensity (3 / 5) :=
    ae_of_all _ (stepSkewConvDensity_nonneg (by norm_num) (by norm_num))
  have hp_dom : p ∈ pMeanDomain Z := by rw [pMeanDomain_stepSkewConv_three_fifths]; exact hp1.le
  have hm_bounds := sqrt_forty_three_thirds_bounds
  have hm1 : 1 < m := by linarith [hm_bounds.1]
  have hm2 : m < 2 := by linarith [hm_bounds.2]
  have hp0 : 0 < p := by linarith
  have hp_add0 : 0 < p + 1 := by linarith
  have hL_vol : Integrable (fun x : ℝ ↦
      stepSkewConvDensity (3 / 5) x * (max (m - x) 0) ^ (p - 1)) volume := by
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
      (hZ ▸ integrable_posPart_sub_left_rpow hp_dom m)
    simpa only [smul_eq_mul] using this
  have hR_vol : Integrable (fun x : ℝ ↦
      stepSkewConvDensity (3 / 5) x * (max (x - m) 0) ^ (p - 1)) volume := by
    have := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
      (hZ ▸ integrable_posPart_sub_rpow hp_dom m)
    simpa only [smul_eq_mul] using this
  have hL_int : ∫ x, (max (m - x) 0) ^ (p - 1) ∂Z =
      (9 * m ^ (p + 1) - 6 * (m - 1) ^ (p + 1)) / (25 * p * (p + 1)) := by
    rw [hZ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    rw [integral_mul_max_sub_left_eq_Icc (by linarith) hp1
        (fun _ hx ↦ stepSkewConvDensity_of_nonpos hx) hL_vol,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrable_max_sub_left zero_le_one hm1.le hL_vol)
        (intervalIntegrable_of_integrable_max_sub_left hm1.le le_rfl hL_vol)]
    have h01 : ∫ x in (0 : ℝ)..1, stepSkewConvDensity (3 / 5) x * (m - x) ^ (p - 1) =
        ∫ x in (0 : ℝ)..1, (9 / 25 * x + 0) * (m - x) ^ (p - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx; rw [stepSkewConvDensity_three_fifths_Icc01 hx, add_zero]
    have h1m : ∫ x in (1 : ℝ)..m, stepSkewConvDensity (3 / 5) x * (m - x) ^ (p - 1) =
        ∫ x in (1 : ℝ)..m, (3 / 25 * x + 6 / 25) * (m - x) ^ (p - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hm1.le] at hx
        rw [stepSkewConvDensity_three_fifths_Icc12 ⟨hx.1, hx.2.trans hm2.le⟩]
    rw [h01, h1m, integral_linear_mul_sub_rpow zero_le_one hm1.le hp1,
      integral_linear_mul_sub_rpow hm1.le le_rfl hp1, sub_zero, sub_self,
      Real.zero_rpow hp0.ne', Real.zero_rpow hp_add0.ne']
    field_simp [hp0.ne', hp_add0.ne']
    linear_combination (9 * p + 9) * rpow_mul_self_add_one (by linarith : 0 < m) hp0 -
      (6 * p + 6) * rpow_mul_self_add_one (by linarith : 0 < m - 1) hp0
  have hR_int : ∫ x, (max (x - m) 0) ^ (p - 1) ∂Z =
      (-11 * (2 - m) ^ (p + 1) + 4 * (3 - m) ^ (p + 1) + 4 * (4 - m) ^ (p + 1)) /
        (25 * p * (p + 1)) := by
    rw [hZ, TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
    simp_rw [smul_eq_mul]
    rw [integral_mul_max_sub_right_eq_Icc (by linarith : m ≤ 4) hp1
        (fun _ hx ↦ stepSkewConvDensity_of_ge_four hx) hR_vol,
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrable_max_sub_right (a := m) (b := 2) hm2.le le_rfl hR_vol)
        (intervalIntegrable_of_integrable_max_sub_right (a := 2) (b := 4)
          (by norm_num) hm2.le hR_vol),
      ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_integrable_max_sub_right (a := 2) (b := 3)
          (by norm_num) hm2.le hR_vol)
        (intervalIntegrable_of_integrable_max_sub_right (a := 3) (b := 4)
          (by norm_num) (by linarith) hR_vol)]
    have hm2_int : ∫ x in m..2, stepSkewConvDensity (3 / 5) x * (x - m) ^ (p - 1) =
        ∫ x in m..2, (3 / 25 * x + 6 / 25) * (x - m) ^ (p - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hm2.le] at hx
        rw [stepSkewConvDensity_three_fifths_Icc12 ⟨hm1.le.trans hx.1, hx.2⟩]
    have h23_int : ∫ x in (2 : ℝ)..3, stepSkewConvDensity (3 / 5) x * (x - m) ^ (p - 1) =
        ∫ x in (2 : ℝ)..3, (-8 / 25 * x + 28 / 25) * (x - m) ^ (p - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx; rw [stepSkewConvDensity_three_fifths_Icc23 hx]
    have h34_int : ∫ x in (3 : ℝ)..4, stepSkewConvDensity (3 / 5) x * (x - m) ^ (p - 1) =
        ∫ x in (3 : ℝ)..4, (-4 / 25 * x + 16 / 25) * (x - m) ^ (p - 1) :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx; rw [stepSkewConvDensity_three_fifths_Icc34 hx]
    rw [hm2_int, h23_int, h34_int, integral_linear_mul_rpow_sub le_rfl hm2.le hp1,
      integral_linear_mul_rpow_sub hm2.le (by norm_num) hp1,
      integral_linear_mul_rpow_sub (by linarith : m ≤ 3) (by norm_num) hp1,
      sub_self, Real.zero_rpow hp0.ne', Real.zero_rpow hp_add0.ne']
    field_simp [hp0.ne', hp_add0.ne']
    linear_combination -(11 * p + 11) * rpow_mul_self_add_one (by linarith : 0 < 2 - m) hp0 +
      (4 * p + 4) * rpow_mul_self_add_one (by linarith : 0 < 3 - m) hp0 +
      (4 * p + 4) * rpow_mul_self_add_one (by linarith : 0 < 4 - m) hp0
  rw [pMeanBalance_def, hL_int, hR_int]; field_simp [hp0.ne', hp_add0.ne']; ring

private lemma lt_rpow_inv50 {r x : ℝ} (hr : 0 ≤ r) (h : r ^ 50 < x) : r < x ^ (1 / 50 : ℝ) := by
  have hpow : (r ^ (50 : ℝ)) ^ (1 / 50 : ℝ) < x ^ (1 / 50 : ℝ) :=
    Real.rpow_lt_rpow (by positivity) (by simpa using h) (by norm_num)
  rwa [← Real.rpow_mul hr, show (50 : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one] at hpow

private lemma rpow_inv50_lt {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (h : x < r ^ 50) :
    x ^ (1 / 50 : ℝ) < r := by
  have hpow : x ^ (1 / 50 : ℝ) < (r ^ (50 : ℝ)) ^ (1 / 50 : ℝ) :=
    Real.rpow_lt_rpow hx (by simpa using h) (by norm_num)
  rwa [← Real.rpow_mul hr, show (50 : ℝ) * (1 / 50) = 1 by norm_num, Real.rpow_one] at hpow

private lemma rpow_fiftyOne_fiftieth_add_one {x : ℝ} (hx : 0 < x) :
    x ^ (51 / 50 + 1 : ℝ) = x ^ 2 * x ^ (1 / 50 : ℝ) := by
  rw [show (51 / 50 + 1 : ℝ) = 2 + 1 / 50 by norm_num, Real.rpow_add hx, Real.rpow_two]

private lemma inv50_rational_bounds :
    (1011666 / (10 ^ 6 : ℝ)) ^ 50 < 1785938 / 10 ^ 6 ∧
      (969640 / (10 ^ 6 : ℝ)) ^ 50 < 2 - 1785939 / 10 ^ 6 ∧
      1785939 / (10 ^ 6 : ℝ) - 1 < (995195 / 10 ^ 6) ^ 50 ∧
      3 - 1785938 / (10 ^ 6 : ℝ) < (1003887 / 10 ^ 6) ^ 50 ∧
      4 - 1785938 / (10 ^ 6 : ℝ) < (1016024 / 10 ^ 6) ^ 50 := by
  norm_num

/-- At $\lambda = 3 / 5$, the self-convolution satisfies $\nu_{51/50}(Z) < \nu_1(Z)$. -/
theorem pMean_lt_pMean_one_stepSkewConv_three_fifths :
    pMean (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) (51 / 50) <
      pMean (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) 1 := by
  have : IsProbabilityMeasure (stepSkewMeasure (3 / 5)) :=
    isProbabilityMeasure_stepSkewMeasure (by norm_num) (by norm_num)
  set Z := stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)
  set m := -2 + Real.sqrt (43 / 3)
  have hm_lo : (1785938 / 10 ^ 6 : ℝ) < m := sqrt_forty_three_thirds_bounds.1
  have hm_hi : m < 1785939 / (10 ^ 6 : ℝ) := sqrt_forty_three_thirds_bounds.2
  have hb := inv50_rational_bounds
  have hr1 : 1011666 / (10 ^ 6 : ℝ) < m ^ (1 / 50 : ℝ) :=
    (lt_rpow_inv50 (by norm_num) hb.1).trans (Real.rpow_lt_rpow (by norm_num) hm_lo (by norm_num))
  have hr2 : 969640 / (10 ^ 6 : ℝ) < (2 - m) ^ (1 / 50 : ℝ) :=
    (lt_rpow_inv50 (by norm_num) hb.2.1).trans
      (Real.rpow_lt_rpow (by norm_num) (by linarith) (by norm_num))
  have hr3 : (m - 1) ^ (1 / 50 : ℝ) < 995195 / (10 ^ 6 : ℝ) :=
    (Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)).trans
      (rpow_inv50_lt (by norm_num) (by norm_num) hb.2.2.1)
  have hr4 : (3 - m) ^ (1 / 50 : ℝ) < 1003887 / (10 ^ 6 : ℝ) :=
    (Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)).trans
      (rpow_inv50_lt (by norm_num) (by norm_num) hb.2.2.2.1)
  have hr5 : (4 - m) ^ (1 / 50 : ℝ) < 1016024 / (10 ^ 6 : ℝ) :=
    (Real.rpow_lt_rpow (by linarith) (by linarith) (by norm_num)).trans
      (rpow_inv50_lt (by norm_num) (by norm_num) hb.2.2.2.2)
  have ht1 : 9 * (1785938 / 10 ^ 6 : ℝ) ^ 2 * (1011666 / 10 ^ 6) <
      9 * m ^ (51 / 50 + 1 : ℝ) := by
    rw [rpow_fiftyOne_fiftieth_add_one (by linarith), ← mul_assoc]; gcongr
  have ht2 : 11 * (2 - 1785939 / 10 ^ 6 : ℝ) ^ 2 * (969640 / 10 ^ 6) <
      11 * (2 - m) ^ (51 / 50 + 1 : ℝ) := by
    rw [rpow_fiftyOne_fiftieth_add_one (by linarith), ← mul_assoc]; gcongr
  have hm1 : 0 ≤ m - 1 := by linarith
  have h3m : 0 ≤ 3 - m := by linarith
  have h4m : 0 ≤ 4 - m := by linarith
  have ht3 : 6 * (m - 1) ^ (51 / 50 + 1 : ℝ) <
      6 * (1785939 / 10 ^ 6 - 1 : ℝ) ^ 2 * (995195 / 10 ^ 6) := by
    rw [rpow_fiftyOne_fiftieth_add_one (by linarith), ← mul_assoc]; gcongr
  have ht4 : 4 * (3 - m) ^ (51 / 50 + 1 : ℝ) <
      4 * (3 - 1785938 / 10 ^ 6 : ℝ) ^ 2 * (1003887 / 10 ^ 6) := by
    rw [rpow_fiftyOne_fiftieth_add_one (by linarith), ← mul_assoc]; gcongr
  have ht5 : 4 * (4 - m) ^ (51 / 50 + 1 : ℝ) <
      4 * (4 - 1785938 / 10 ^ 6 : ℝ) ^ 2 * (1016024 / 10 ^ 6) := by
    rw [rpow_fiftyOne_fiftieth_add_one (by linarith), ← mul_assoc]; gcongr
  have hnum_pos : (0 : ℝ) <
      9 * (1785938 / 10 ^ 6) ^ 2 * (1011666 / 10 ^ 6) +
        11 * (2 - 1785939 / 10 ^ 6) ^ 2 * (969640 / 10 ^ 6) -
        6 * (1785939 / 10 ^ 6 - 1) ^ 2 * (995195 / 10 ^ 6) -
        4 * (3 - 1785938 / 10 ^ 6) ^ 2 * (1003887 / 10 ^ 6) -
        4 * (4 - 1785938 / 10 ^ 6) ^ 2 * (1016024 / 10 ^ 6) := by norm_num
  have hbal_eq := pMeanBalance_stepSkewConv_three_fifths (p := 51 / 50) (by norm_num)
  dsimp only at hbal_eq
  have hbal_pos : 0 < pMeanBalance Z (51 / 50) m := by linarith
  have hp_dom : (51 / 50 : ℝ) ∈ pMeanDomain Z := by
    rw [pMeanDomain_stepSkewConv_three_fifths]; norm_num
  rw [pMean_one_stepSkewConv_three_fifths]
  exact (pMean_lt_iff (by norm_num) hp_dom).mpr hbal_pos

/-- At $\lambda = 3 / 5$, the self-convolution $Z = \mu_{3/5} ∗ \mu_{3/5}$ is not truly
non-negatively skewed. -/
theorem not_isTrulyNonnegativelySkewed_stepSkewConv :
    ¬ IsTrulyNonnegativelySkewed (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) := by
  rw [isTrulyNonnegativelySkewed_iff]
  intro hmono
  have hdom : pMeanDomain (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) = Ici 1 :=
    pMeanDomain_stepSkewConv_three_fifths
  linarith [hmono (by rw [hdom]; norm_num) (by rw [hdom]; norm_num)
    (by norm_num : (1 : ℝ) ≤ 51 / 50), pMean_lt_pMean_one_stepSkewConv_three_fifths]

/-- At $\lambda = 3 / 5$, the self-convolution $Z = \mu_{3/5} ∗ \mu_{3/5}$ is not truly positively
skewed on its moment domain. -/
theorem not_isTrulyPositivelySkewedOnDomain_stepSkewConv :
    ¬ IsTrulyPositivelySkewedOnDomain (stepSkewMeasure (3 / 5) ∗ stepSkewMeasure (3 / 5)) :=
  fun h ↦ not_isTrulyNonnegativelySkewed_stepSkewConv
    (isTrulyNonnegativelySkewed_iff.mpr (isTrulyPositivelySkewedOnDomain_iff.mp h).2.monotoneOn)

/-! ### 3. Decreasing linear densities and their self-convolution -/

/-- Decreasing linear density $f_h(x) = (h - h^2 x / 2)\,\mathbf{1}_{(0, 2 / h)}(x)$ for
$h > 0$. -/
def decreasingLinearDensity (h x : ℝ) : ℝ :=
  if 0 < x ∧ x < 2 / h then h - h ^ 2 * x / 2 else 0

/-- Defining formula for `decreasingLinearDensity`. -/
theorem decreasingLinearDensity_def (h x : ℝ) :
    decreasingLinearDensity h x = if 0 < x ∧ x < 2 / h then h - h ^ 2 * x / 2 else 0 := by
  rfl

/-- `decreasingLinearDensity` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem decreasingLinearDensity_of_nonpos {h x : ℝ} (hx : x ≤ 0) :
    decreasingLinearDensity h x = 0 := by
  rw [decreasingLinearDensity_def, ite_eq_right_iff.mpr (fun h' ↦ by linarith [h'.1])]

/-- `decreasingLinearDensity` vanishes on $[2 / h, \infty)$. -/
@[simp]
theorem decreasingLinearDensity_of_ge {h x : ℝ} (hx : 2 / h ≤ x) :
    decreasingLinearDensity h x = 0 := by
  rw [decreasingLinearDensity_def, ite_eq_right_iff.mpr (fun h' ↦ by linarith [h'.2])]

private lemma measurable_decreasingLinearDensity (h : ℝ) :
    Measurable (decreasingLinearDensity h) :=
  Measurable.ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    (by fun_prop) measurable_const

private lemma decreasingLinearDensity_nonneg {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 ≤ decreasingLinearDensity h x := by
  rw [decreasingLinearDensity_def]
  split_ifs with hx
  · have hlt : h * x < 2 := (lt_div_iff₀' hh).mp hx.2
    nlinarith
  · exact le_rfl

/-- Probability law on $\mathbb{R}$ with decreasing linear density `decreasingLinearDensity h`. -/
def decreasingLinearMeasure (h : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (decreasingLinearDensity h x)

/-- Defining formula for `decreasingLinearMeasure`. -/
theorem decreasingLinearMeasure_def (h : ℝ) :
    decreasingLinearMeasure h =
      volume.withDensity fun x ↦ ENNReal.ofReal (decreasingLinearDensity h x) := by
  rfl

/-- For every $h > 0$, `decreasingLinearMeasure h` is a probability measure. -/
theorem isProbabilityMeasure_decreasingLinearMeasure {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (decreasingLinearMeasure h) := by
  refine ⟨?_⟩
  rw [decreasingLinearMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hbound : 0 ≤ 2 / h := by positivity
  have hind : (fun x : ℝ ↦ ENNReal.ofReal (decreasingLinearDensity h x)) =
      (Ioo (0 : ℝ) (2 / h)).indicator fun x ↦ ENNReal.ofReal (h - h ^ 2 * x / 2) := by
    ext x; rw [decreasingLinearDensity_def]
    by_cases hx : x ∈ Ioo 0 (2 / h)
    · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hx.1, hx.2⟩ h'), indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ← ENNReal.ofReal_zero]
      congr 1; exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hx
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioc (0 : ℝ) (2 / h))), 0 ≤ h - h ^ 2 * x / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have : h * x ≤ 2 := (le_div_iff₀' hh).mp hx.2; nlinarith
  have hG : ∀ x ∈ uIcc 0 (2 / h),
      HasDerivAt (fun t : ℝ ↦ h * t - h ^ 2 * t ^ 2 / 4) (h - h ^ 2 * x / 2) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul h).fun_sub (((by simpa using hasDerivAt_pow 2 x :
      HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).const_mul (h ^ 2)).div_const 4)).congr_deriv
      (by ring)
  rw [hind, lintegral_indicator measurableSet_Ioo,
    setLIntegral_congr (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) (2 / h) =ᵐ[volume] Ioc 0 (2 / h)),
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop)) hnn,
    ← intervalIntegral.integral_of_le hbound, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    show h * (2 / h) - h ^ 2 * (2 / h) ^ 2 / 4 - (h * 0 - h ^ 2 * 0 ^ 2 / 4) = 1 by
      field_simp [hh.ne']; ring, ENNReal.ofReal_one]

/-- For every $h > 0$, `decreasingLinearMeasure h` has moment domain $[1, \infty)$ and is truly
positively skewed with boundary mode $0$. -/
theorem isTrulyPositivelySkewed_decreasingLinearMeasure {h : ℝ} (hh : 0 < h) :
    pMeanDomain (decreasingLinearMeasure h) = Ici 1 ∧
      IsTrulyPositivelySkewed (decreasingLinearMeasure h) 0 := by
  have : IsProbabilityMeasure (decreasingLinearMeasure h) :=
    isProbabilityMeasure_decreasingLinearMeasure hh
  refine isTrulyPositivelySkewed_of_strictAntiOn_Ioo (div_pos two_pos hh)
    (decreasingLinearMeasure_def h) (measurable_decreasingLinearDensity h).aemeasurable
    (fun x hx ↦ by
      rw [decreasingLinearDensity_def]
      exact ite_eq_right_iff.mpr fun h' ↦ absurd h' hx)
    (fun x hx ↦ by
      rw [decreasingLinearDensity_def, ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hx.1, hx.2⟩ h')]
      have hlt : h * x < 2 := (lt_div_iff₀' hh).mp hx.2; nlinarith)
    (fun x hx y hy hxy ↦ by
      rw [decreasingLinearDensity_def, decreasingLinearDensity_def,
        ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hy.1, hy.2⟩ h'),
        ite_eq_left_iff.mpr (fun h' ↦ absurd ⟨hx.1, hx.2⟩ h')]
      have hh2 : 0 < h ^ 2 := sq_pos_of_pos hh; nlinarith)

/-- Exact density of the self-convolution of the $h = 1$ decreasing linear law:
$z - z^2 / 2 + z^3 / 24$ on $(0, 2]$ and $(4 - z)^3 / 24$ on $(2, 4)$. -/
def decreasingLinearConvDensity (z : ℝ) : ℝ :=
  if 0 < z ∧ z ≤ 2 then z - z ^ 2 / 2 + z ^ 3 / 24
  else if 2 < z ∧ z < 4 then (4 - z) ^ 3 / 24
  else 0

/-- Defining formula for `decreasingLinearConvDensity`. -/
theorem decreasingLinearConvDensity_def (z : ℝ) :
    decreasingLinearConvDensity z =
      if 0 < z ∧ z ≤ 2 then z - z ^ 2 / 2 + z ^ 3 / 24
      else if 2 < z ∧ z < 4 then (4 - z) ^ 3 / 24
      else 0 := by
  rfl

/-- `decreasingLinearConvDensity` vanishes on $(-\infty, 0]$. -/
@[simp]
theorem decreasingLinearConvDensity_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    decreasingLinearConvDensity z = 0 := by
  rw [decreasingLinearConvDensity_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1]),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [h.1])]

/-- `decreasingLinearConvDensity` vanishes on $[4, \infty)$. -/
@[simp]
theorem decreasingLinearConvDensity_of_ge_four {z : ℝ} (hz : 4 ≤ z) :
    decreasingLinearConvDensity z = 0 := by
  rw [decreasingLinearConvDensity_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
    ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2])]

private lemma decreasingLinearConvDensity_Icc02 {z : ℝ} (hz : z ∈ Icc 0 2) :
    decreasingLinearConvDensity z = z - z ^ 2 / 2 + z ^ 3 / 24 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz0
  · rw [decreasingLinearConvDensity_of_nonpos le_rfl]; norm_num
  · rw [decreasingLinearConvDensity_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz0, hz.2⟩ h)]

private lemma decreasingLinearConvDensity_Icc24 {z : ℝ} (hz : z ∈ Icc 2 4) :
    decreasingLinearConvDensity z = (4 - z) ^ 3 / 24 := by
  rcases eq_or_lt_of_le hz.1 with rfl | hz2
  · rw [decreasingLinearConvDensity_Icc02 ⟨zero_le_two, le_rfl⟩]; norm_num
  · rcases eq_or_lt_of_le hz.2 with rfl | hz4
    · rw [decreasingLinearConvDensity_of_ge_four le_rfl]; norm_num
    · rw [decreasingLinearConvDensity_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2]),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hz2, hz4⟩ h)]

private lemma measurable_decreasingLinearConvDensity :
    Measurable decreasingLinearConvDensity := by
  refine Measurable.ite ?_ (by fun_prop) (Measurable.ite ?_ (by fun_prop) measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  · exact (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)

private lemma continuous_decreasingLinearConvDensity :
    Continuous decreasingLinearConvDensity := by
  have heq : decreasingLinearConvDensity = fun z : ℝ ↦
      if z ≤ 0 then (0 : ℝ) else if z ≤ 2 then z - z ^ 2 / 2 + z ^ 3 / 24
      else if z ≤ 4 then (4 - z) ^ 3 / 24 else 0 := by
    ext z
    rcases le_or_gt z 0 with hz0 | hz0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz0 h), decreasingLinearConvDensity_of_nonpos hz0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz0))]
      rcases le_or_gt z 2 with hz2 | hz2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz2 h),
          decreasingLinearConvDensity_Icc02 ⟨hz0.le, hz2⟩]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz2))]
        rcases le_or_gt z 4 with hz4 | hz4
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hz4 h),
            decreasingLinearConvDensity_Icc24 ⟨hz2.le, hz4⟩]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hz4)),
            decreasingLinearConvDensity_of_ge_four hz4.le]
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const fun z hz ↦ ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun z hz ↦ ?_
    · exact Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        fun z hz ↦ by rw [hz]; norm_num
    · rw [hz]; norm_num
  · rw [hz]; norm_num

private lemma decreasingLinearConvDensity_nonneg (z : ℝ) :
    0 ≤ decreasingLinearConvDensity z := by
  rw [decreasingLinearConvDensity_def]
  split_ifs with h1 h2
  · have hz0 := h1.1; have hz2 := h1.2; nlinarith [sq_nonneg (z - 4)]
  · exact div_nonneg (pow_nonneg (sub_nonneg.mpr h2.2.le) 3) (by norm_num)
  · exact le_rfl

private lemma decreasingLinearConvDensity_pos_of_Ioo {z : ℝ} (hz : z ∈ Ioo 0 4) :
    0 < decreasingLinearConvDensity z := by
  rcases le_or_gt z 2 with hz2 | hz2
  · rw [decreasingLinearConvDensity_Icc02 ⟨hz.1.le, hz2⟩]
    have hpos : 0 < z * (24 - 12 * z + z ^ 2) := by nlinarith [sq_nonneg (z - 4), hz.1]
    linarith
  · rw [decreasingLinearConvDensity_Icc24 ⟨hz2.le, hz.2.le⟩]
    exact div_pos (pow_pos (sub_pos.mpr hz.2) 3) (by norm_num)

/-- For $h = 1$, the self-convolution density has unique mode $4 - \sqrt{8}$ on $(0, 4)$. -/
theorem isUniqueMode_decreasingLinearConvDensity :
    IsUniqueMode decreasingLinearConvDensity (Ioo 0 4) (4 - Real.sqrt 8) := by
  set ν₀ : ℝ := 4 - Real.sqrt 8
  have hsq8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have h8_lo : (11 / 4 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h8_hi : Real.sqrt 8 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hν₀_mem : ν₀ ∈ Ioo 0 2 := ⟨by linarith, by linarith⟩
  have hν₀_sq : ν₀ ^ 2 - 8 * ν₀ + 8 = 0 := by
    have : (4 - ν₀) ^ 2 = 8 := by dsimp [ν₀]; ring_nf; exact hsq8
    linarith
  have hpoly : ∀ w : ℝ, w ≤ 2 → w ≠ ν₀ →
      w - w ^ 2 / 2 + w ^ 3 / 24 < ν₀ - ν₀ ^ 2 / 2 + ν₀ ^ 3 / 24 := fun w hw hne ↦ by
    have hdiff : 24 * ((w - w ^ 2 / 2 + w ^ 3 / 24) - (ν₀ - ν₀ ^ 2 / 2 + ν₀ ^ 3 / 24)) =
        (w - ν₀) ^ 2 * (w + 2 * ν₀ - 12) := by linear_combination 3 * (w - ν₀) * hν₀_sq
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      (by linarith [hν₀_mem.2] : w + 2 * ν₀ - 12 < 0)]
  rw [isUniqueMode_iff]
  refine ⟨⟨hν₀_mem.1, hν₀_mem.2.trans (by norm_num)⟩, fun z hz hne ↦ ?_⟩
  rw [decreasingLinearConvDensity_Icc02 ⟨hν₀_mem.1.le, hν₀_mem.2.le⟩]
  rcases le_or_gt z 2 with hz2 | hz2
  · rw [decreasingLinearConvDensity_Icc02 ⟨hz.1.le, hz2⟩]; exact hpoly z hz2 hne
  · rw [decreasingLinearConvDensity_Icc24 ⟨hz2.le, hz.2.le⟩]
    have hlt13 : (4 - z) ^ 3 / 24 < 1 / 3 := by
      have h2 : 0 < 4 - z := sub_pos.mpr hz.2; nlinarith [pow_pos h2 2]
    have h13 : (1 / 3 : ℝ) = 2 - 2 ^ 2 / 2 + 2 ^ 3 / 24 := by norm_num
    linarith [hpoly 2 le_rfl hν₀_mem.2.ne']

private lemma lintegral_ofReal_one_sub_half_prod {a b z : ℝ} (hab : a ≤ b)
    (hnn : ∀ x ∈ Ioc a b, 0 ≤ (1 - x / 2) * (1 - (z - x) / 2)) :
    ∫⁻ x, (Ioo a b).indicator (fun x ↦ ENNReal.ofReal ((1 - x / 2) * (1 - (z - x) / 2))) x =
      ENNReal.ofReal (((1 - z / 2) * b + z / 8 * b ^ 2 - b ^ 3 / 12) -
        ((1 - z / 2) * a + z / 8 * a ^ 2 - a ^ 3 / 12)) := by
  have hG : ∀ x ∈ uIcc a b, HasDerivAt
      (fun t : ℝ ↦ (1 - z / 2) * t + z / 8 * t ^ 2 - t ^ 3 / 12)
      ((1 - x / 2) * (1 - (z - x) / 2)) x := fun x _ ↦
    ((((hasDerivAt_id x).const_mul (1 - z / 2)).fun_add
      ((by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x).const_mul
        (z / 8))).fun_sub
      ((by simpa using hasDerivAt_pow 3 x : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x).div_const
        12)).congr_deriv (by ring)
  rw [lintegral_indicator measurableSet_Ioo,
    setLIntegral_congr (Ioo_ae_eq_Ioc : Ioo a b =ᵐ[volume] Ioc a b),
    ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx; exact hnn x hx),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      (Continuous.intervalIntegrable (by fun_prop) _ _)]

/-- Self-convolution of `decreasingLinearMeasure 1` has density `decreasingLinearConvDensity`. -/
theorem decreasingLinearMeasure_one_conv_self :
    decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1 =
      volume.withDensity fun z ↦ ENNReal.ofReal (decreasingLinearConvDensity z) := by
  have : IsProbabilityMeasure (decreasingLinearMeasure 1) :=
    isProbabilityMeasure_decreasingLinearMeasure zero_lt_one
  refine withDensity_conv_withDensity_eq (measurable_decreasingLinearDensity 1)
    (measurable_decreasingLinearDensity 1) measurable_decreasingLinearConvDensity
    (decreasingLinearDensity_nonneg zero_lt_one) fun z ↦ ?_
  rw [decreasingLinearConvDensity_def]
  split_ifs with hz1 hz2
  · have hind : (fun x : ℝ ↦ ENNReal.ofReal
        (decreasingLinearDensity 1 x * decreasingLinearDensity 1 (z - x))) =
        (Ioo 0 z).indicator fun x ↦ ENNReal.ofReal ((1 - x / 2) * (1 - (z - x) / 2)) := by
      ext x
      by_cases hx : x ∈ Ioo 0 z
      · rw [indicator_of_mem hx, decreasingLinearDensity_def, decreasingLinearDensity_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx.1, by linarith [hx.2, hz1.2]⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨sub_pos.mpr hx.2, by linarith [hx.1, hz1.2]⟩ h)]
        simp only [one_pow, one_mul]
      · rw [indicator_of_notMem hx]
        rcases le_or_gt x 0 with hx0 | hx0
        · rw [decreasingLinearDensity_of_nonpos hx0, zero_mul, ENNReal.ofReal_zero]
        · have hzx : z ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hx0, hlt⟩
          rw [decreasingLinearDensity_of_nonpos (x := z - x) (sub_nonpos.mpr hzx),
            mul_zero, ENNReal.ofReal_zero]
    rw [hind, lintegral_ofReal_one_sub_half_prod hz1.1.le fun x hx ↦
      mul_nonneg (by linarith [hx.2, hz1.2]) (by linarith [hx.1, hx.2, hz1.2])]
    congr 1; ring
  · have hind : (fun x : ℝ ↦ ENNReal.ofReal
        (decreasingLinearDensity 1 x * decreasingLinearDensity 1 (z - x))) =
        (Ioo (z - 2) 2).indicator fun x ↦ ENNReal.ofReal ((1 - x / 2) * (1 - (z - x) / 2)) := by
      ext x
      by_cases hx : x ∈ Ioo (z - 2) 2
      · rw [indicator_of_mem hx, decreasingLinearDensity_def, decreasingLinearDensity_def,
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by linarith [hx.1, hz2.1], by linarith [hx.2]⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by linarith [hx.2], by linarith [hx.1]⟩ h)]
        simp only [one_pow, one_mul]
      · rw [indicator_of_notMem hx]
        rcases le_or_gt x (z - 2) with hxz | hxz
        · rw [decreasingLinearDensity_of_ge (by linarith : 2 / 1 ≤ z - x), mul_zero,
            ENNReal.ofReal_zero]
        · have hx2 : 2 / 1 ≤ x := by by_contra hlt; push Not at hlt; exact hx ⟨hxz, by linarith⟩
          rw [decreasingLinearDensity_of_ge hx2, zero_mul, ENNReal.ofReal_zero]
    rw [hind, lintegral_ofReal_one_sub_half_prod (by linarith [hz2.2] : z - 2 ≤ 2) fun x hx ↦
      mul_nonneg (by linarith [hx.2]) (by linarith [hx.1])]
    congr 1; ring
  · have hzero : ∀ x : ℝ, decreasingLinearDensity 1 x * decreasingLinearDensity 1 (z - x) = 0 := by
      intro x
      rcases le_or_gt z 0 with hz0 | hz0
      · rcases le_or_gt x 0 with hx0 | hx0
        · rw [decreasingLinearDensity_of_nonpos hx0, zero_mul]
        · rw [decreasingLinearDensity_of_nonpos (x := z - x) (by linarith), mul_zero]
      · have hz4 : 4 ≤ z := by
          by_contra hlt; push Not at hlt
          rcases le_or_gt z 2 with h2' | h2'
          · exact hz1 ⟨hz0, h2'⟩
          · exact hz2 ⟨h2', hlt⟩
        rcases le_or_gt (2 / 1) x with hx2 | hx2
        · rw [decreasingLinearDensity_of_ge hx2, zero_mul]
        · rw [decreasingLinearDensity_of_ge (x := z - x) (by linarith : 2 / 1 ≤ z - x), mul_zero]
    simp_rw [hzero, ENNReal.ofReal_zero, lintegral_zero]

private lemma decreasingLinear_one_conv_pMean_lt_two {p : ℝ} (hp1 : 1 < p) :
    pMean (decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1) p < 2 := by
  have : IsProbabilityMeasure (decreasingLinearMeasure 1) :=
    isProbabilityMeasure_decreasingLinearMeasure zero_lt_one
  set ν₁ := decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1
  have hν₁ : ν₁ = volume.withDensity fun z ↦ ENNReal.ofReal (decreasingLinearConvDensity z) :=
    decreasingLinearMeasure_one_conv_self
  have hfm : AEMeasurable decreasingLinearConvDensity :=
    measurable_decreasingLinearConvDensity.aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] decreasingLinearConvDensity :=
    ae_of_all _ decreasingLinearConvDensity_nonneg
  have hp_dom : p ∈ pMeanDomain ν₁ := by
    rw [pMeanDomain_eq_Ici_of_withDensity_Ioo (L := 0) (R := 4) hν₁ hfm (fun z hz ↦ by
      rw [decreasingLinearConvDensity_def]; split_ifs with h1 h2
      · exact (hz ⟨h1.1, h1.2.trans_lt (by norm_num)⟩).elim
      · exact (hz ⟨lt_trans (by norm_num) h2.1, h2.2⟩).elim
      · rfl)]
    exact hp1.le
  rw [pMean_lt_iff hp1 hp_dom, pMeanBalance_def, hν₁,
    TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn,
    TauCeti.Probability.integral_withDensity_ofReal hfm hf_nn]
  simp_rw [smul_eq_mul]
  have hL_vol : Integrable (fun x : ℝ ↦
      decreasingLinearConvDensity x * (max (2 - x) 0) ^ (p - 1)) volume := by
    have hL := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
      (hν₁ ▸ integrable_posPart_sub_left_rpow hp_dom 2)
    simpa only [smul_eq_mul] using hL
  have hR_vol : Integrable (fun x : ℝ ↦
      decreasingLinearConvDensity x * (max (x - 2) 0) ^ (p - 1)) volume := by
    have hR := (TauCeti.Probability.integrable_withDensity_ofReal_iff hfm hf_nn).mp
      (hν₁ ▸ integrable_posPart_sub_rpow hp_dom 2)
    simpa only [smul_eq_mul] using hR
  have hL_eq : ∫ x : ℝ, decreasingLinearConvDensity x * (max (2 - x) 0) ^ (p - 1) =
      ∫ y in Ioo (0 : ℝ) 2, y ^ (p - 1) * decreasingLinearConvDensity (2 - y) := by
    rw [integral_mul_max_sub_left_eq_Icc zero_le_two hp1
      (fun _ hx ↦ decreasingLinearConvDensity_of_nonpos hx) hL_vol]
    have hs := intervalIntegral.integral_comp_sub_left
      (fun x : ℝ ↦ decreasingLinearConvDensity x * (2 - x) ^ (p - 1)) 2 (a := 0) (b := 2)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hs
    rw [← hs, intervalIntegral.integral_of_le zero_le_two,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 2 =ᵐ[volume] Ioc 0 2)]
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ mul_comm _ _
  have hR_eq : ∫ x : ℝ, decreasingLinearConvDensity x * (max (x - 2) 0) ^ (p - 1) =
      ∫ y in Ioo (0 : ℝ) 2, y ^ (p - 1) * decreasingLinearConvDensity (2 + y) := by
    rw [integral_mul_max_sub_right_eq_Icc (by norm_num : (2 : ℝ) ≤ 4) hp1
      (fun _ hx ↦ decreasingLinearConvDensity_of_ge_four hx) hR_vol]
    have hs := intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ decreasingLinearConvDensity x * (x - 2) ^ (p - 1)) (-2) (a := 0) (b := 2)
    rw [show (0 : ℝ) - (-2) = 2 by norm_num, show (2 : ℝ) - (-2) = 4 by norm_num] at hs
    rw [← hs, intervalIntegral.integral_of_le zero_le_two,
      ← setIntegral_congr_set (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 2 =ᵐ[volume] Ioc 0 2)]
    refine setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
    rw [show y - (-2) = 2 + y by ring, show 2 + y - 2 = y by ring, mul_comm]
  have hrp : Continuous fun y : ℝ ↦ y ^ (p - 1) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp1.le)
  have hiL : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * decreasingLinearConvDensity (2 - y))
      (Ioo 0 2) volume :=
    (hrp.mul (continuous_decreasingLinearConvDensity.comp
      (continuous_const.sub continuous_id))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hiR : IntegrableOn (fun y : ℝ ↦ y ^ (p - 1) * decreasingLinearConvDensity (2 + y))
      (Ioo 0 2) volume :=
    (hrp.mul (continuous_decreasingLinearConvDensity.comp
      (continuous_const.add continuous_id))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsub_id : ∀ y ∈ Ioo (0 : ℝ) 2,
      y ^ (p - 1) * decreasingLinearConvDensity (2 - y) -
        y ^ (p - 1) * decreasingLinearConvDensity (2 + y) =
      y ^ (p - 1) * (y * (2 - y) / 2) := fun y hy ↦ by
    rw [decreasingLinearConvDensity_Icc02 ⟨by linarith [hy.2], by linarith [hy.1]⟩,
      decreasingLinearConvDensity_Icc24 ⟨by linarith [hy.1], by linarith [hy.2]⟩]; ring
  have hi_sub : IntegrableOn (fun y : ℝ ↦
      y ^ (p - 1) * decreasingLinearConvDensity (2 - y) -
        y ^ (p - 1) * decreasingLinearConvDensity (2 + y)) (Ioo 0 2) volume := hiL.sub hiR
  have hsub_int := integral_sub hiL hiR
  rw [hL_eq, hR_eq, sub_pos, ← sub_pos, ← hsub_int,
    setIntegral_pos_iff_support_of_nonneg_ae ?_ hi_sub]
  · have hsupp : Function.support (fun y : ℝ ↦
        y ^ (p - 1) * decreasingLinearConvDensity (2 - y) -
          y ^ (p - 1) * decreasingLinearConvDensity (2 + y)) ∩ Ioo 0 2 = Ioo 0 2 := by
      ext y; simp only [mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
      intro hy; rw [hsub_id y hy]
      exact (mul_pos (Real.rpow_pos_of_pos hy.1 _) (by nlinarith [hy.1, hy.2])).ne'
    rw [hsupp, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by norm_num)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [hsub_id y hy]; exact mul_nonneg (Real.rpow_nonneg hy.1.le _) (by nlinarith [hy.1, hy.2])

private lemma isTrulyPositivelySkewed_decreasingLinear_one_conv :
    pMeanDomain (decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1) = Ici 1 ∧
      IsTrulyPositivelySkewed (decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1)
        (4 - Real.sqrt 8) := by
  have : IsProbabilityMeasure (decreasingLinearMeasure 1) :=
    isProbabilityMeasure_decreasingLinearMeasure zero_lt_one
  set ν₁ := decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1
  have hν₁ : ν₁ = volume.withDensity fun z ↦ ENNReal.ofReal (decreasingLinearConvDensity z) :=
    decreasingLinearMeasure_one_conv_self
  have hfm : AEMeasurable decreasingLinearConvDensity :=
    measurable_decreasingLinearConvDensity.aemeasurable
  have hf_nn : 0 ≤ᵐ[volume] decreasingLinearConvDensity :=
    ae_of_all _ decreasingLinearConvDensity_nonneg
  have hf_out : ∀ z ∉ Ioo (0 : ℝ) 4, decreasingLinearConvDensity z = 0 := fun z hz ↦ by
    rw [decreasingLinearConvDensity_def]; split_ifs with h1 h2
    · exact (hz ⟨h1.1, h1.2.trans_lt (by norm_num)⟩).elim
    · exact (hz ⟨lt_trans (by norm_num) h2.1, h2.2⟩).elim
    · rfl
  have hdom : pMeanDomain ν₁ = Ici 1 :=
    pMeanDomain_eq_Ici_of_withDensity_Ioo (L := 0) (R := 4) hν₁ hfm hf_out
  obtain ⟨m, _, hm⟩ := hasUniqueMedian_of_withDensity_pos_Ioo
    (by norm_num : (0 : ℝ) < 4) hν₁ hfm hf_out
    (fun _ hz ↦ decreasingLinearConvDensity_pos_of_Ioo hz)
  have hint_f : Integrable decreasingLinearConvDensity volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hν₁ hfm hf_nn
  have hcdf_54 : cdf ν₁ (5 / 4) = 11825 / 24576 := by
    rw [cdf_eq_real, hν₁, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ decreasingLinearConvDensity_nonneg) measurableSet_Iic hfm.restrict,
      ← Iic_union_Ioc_eq_Iic (by norm_num : (0 : ℝ) ≤ 5 / 4),
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        hint_f.integrableOn hint_f.integrableOn,
      setIntegral_eq_zero_of_forall_eq_zero (fun z hz ↦ decreasingLinearConvDensity_of_nonpos hz),
      zero_add, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    have hcongr : EqOn decreasingLinearConvDensity (fun z ↦ z - z ^ 2 / 2 + z ^ 3 / 24)
        (uIcc 0 (5 / 4)) := fun z hz ↦ by
      rw [uIcc_of_le (by norm_num)] at hz
      exact decreasingLinearConvDensity_Icc02 ⟨hz.1, hz.2.trans (by norm_num)⟩
    have hG : ∀ z ∈ uIcc (0 : ℝ) (5 / 4), HasDerivAt
        (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 96) (z - z ^ 2 / 2 + z ^ 3 / 24) z :=
      fun z _ ↦ (((((by simpa using hasDerivAt_pow 2 z :
          HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * z) z).div_const 2).fun_sub
        ((by simpa using hasDerivAt_pow 3 z :
          HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * z ^ 2) z).div_const 6)).fun_add
        ((by simpa using hasDerivAt_pow 4 z :
          HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * z ^ 3) z).div_const 96)).congr_deriv (by ring))
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    norm_num
  have h54_lt_p1 : (5 / 4 : ℝ) < pMean ν₁ 1 := by
    rw [pMean_one_eq_of_hasUniqueMedian hm]; by_contra hle; push Not at hle
    have hcdf_le := monotone_cdf ν₁ hle
    rw [(hasUniqueMedian_iff.mp hm).1, hcdf_54] at hcdf_le; norm_num at hcdf_le
  have hboot := strictMonoOn_pMeanDomain_of_gt_threshold hm (one_mem_pMeanDomain ν₁) h54_lt_p1
    fun p hp1 ⟨ε, hε, hpε⟩ hν_gt ↦ by
      set ν := pMean ν₁ p
      have hν_lt2 : ν < 2 := decreasingLinear_one_conv_pMean_lt_two hp1
      have hloc : HasLocalBoundedDensity ν₁ ν := hasLocalBoundedDensity_of_continuousAt hν₁
        continuous_decreasingLinearConvDensity.continuousAt
      refine ⟨(hasStrictDerivAt_pMean hp1 hε hpε hloc).2.2.hasDerivAt.differentiableAt, ?_⟩
      let Q : ℝ → ℝ := fun y ↦
        (ν - y) - (ν - y) ^ 2 / 2 + (ν - y) ^ 3 / 24 - (4 - ν - y) ^ 3 / 24
      have hQ_left : 0 < Q (2 - ν) := by
        dsimp [Q]
        have ht0 : 0 < 2 - ν := by linarith
        have ht34 : 2 - ν < 3 / 4 := by linarith
        rw [show (ν - (2 - ν)) - (ν - (2 - ν)) ^ 2 / 2 + (ν - (2 - ν)) ^ 3 / 24 -
            (4 - ν - (2 - ν)) ^ 3 / 24 = (2 - ν) * (1 - (2 - ν) - (2 - ν) ^ 2 / 3) by ring]
        exact mul_pos ht0 (by nlinarith)
      have hQ_right : Q ν < 0 := by
        dsimp [Q]; have h42 : 0 < 4 - 2 * ν := by linarith
        rw [show (ν - ν) - (ν - ν) ^ 2 / 2 + (ν - ν) ^ 3 / 24 - (4 - ν - ν) ^ 3 / 24 =
            -((4 - 2 * ν) ^ 3 / 24) by ring, neg_lt_zero]
        exact div_pos (pow_pos h42 3) (by norm_num)
      obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_Icc' (by linarith : 2 - ν ≤ ν)
        (by fun_prop : Continuous Q).continuousOn ⟨hQ_right.le, hQ_left.le⟩
      have h2n_lt_c : 2 - ν < c := lt_of_le_of_ne hc_mem.1 fun h ↦ by linarith [h ▸ hc_zero]
      have hc_lt_n : c < ν := lt_of_le_of_ne hc_mem.2 fun h ↦ by linarith [h ▸ hc_zero]
      have hQ_quad : ∀ a b t : ℝ, Q ((1 - t) * a + t * b) - ((1 - t) * Q a + t * Q b) =
          ((4 - ν) / 4) * t * (1 - t) * (b - a) ^ 2 := fun a b t ↦ by dsimp [Q]; ring
      have hQ_pos : ∀ y ∈ Ioo (2 - ν) c, 0 < Q y := fun y hy ↦ by
        set t := (y - (2 - ν)) / (c - (2 - ν))
        have hden : c - (2 - ν) ≠ 0 := (sub_pos.mpr h2n_lt_c).ne'
        have ht0 : 0 < t := div_pos (sub_pos.mpr hy.1) (sub_pos.mpr h2n_lt_c)
        have ht1 : t < 1 := (div_lt_one (sub_pos.mpr h2n_lt_c)).mpr (by linarith [hy.2])
        have hid := hQ_quad (2 - ν) c t
        rw [show (1 - t) * (2 - ν) + t * c = y by dsimp [t]; field_simp [hden]; ring,
          hc_zero, mul_zero, add_zero] at hid
        have h4n : 0 < 4 - ν := by linarith
        nlinarith [mul_pos (sub_pos.mpr ht1) hQ_left,
          show 0 < ((4 - ν) / 4) * t * (1 - t) * (c - (2 - ν)) ^ 2 by positivity]
      have hQ_neg : ∀ y ∈ Ioo c ν, Q y < 0 := fun y hy ↦ by
        set s := (c - (2 - ν)) / (y - (2 - ν))
        have hden : y - (2 - ν) ≠ 0 := (sub_pos.mpr (h2n_lt_c.trans hy.1)).ne'
        have hs0 : 0 < s := div_pos (sub_pos.mpr h2n_lt_c) (sub_pos.mpr (h2n_lt_c.trans hy.1))
        have hs1 : s < 1 :=
          (div_lt_one (sub_pos.mpr (h2n_lt_c.trans hy.1))).mpr (by linarith [hy.1])
        have hid := hQ_quad (2 - ν) y s
        rw [show (1 - s) * (2 - ν) + s * y = c by dsimp [s]; field_simp [hden]; ring,
          hc_zero, zero_sub] at hid
        have h4n : 0 < 4 - ν := by linarith
        have hpos_rhs : 0 < ((4 - ν) / 4) * s * (1 - s) * (y - (2 - ν)) ^ 2 := by positivity
        nlinarith [mul_pos (sub_pos.mpr hs1) hQ_left]
      refine deriv_pMean_pos_of_single_crossing_Ioo (c := c) hν₁ hfm hf_nn hf_out hp1 hε hpε hloc
        (by linarith) (by linarith : 0 < c) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · simp_rw [show pMean ν₁ p = ν from rfl]
        rcases le_or_gt y (2 - ν) with hy_le | hy_gt
        · rw [decreasingLinearConvDensity_Icc02 ⟨by linarith [hy.1, hν_gt], by linarith [hy_le]⟩,
            decreasingLinearConvDensity_Icc02
              ⟨by linarith [hy_le, hν_gt], by linarith [hy.1, hν_lt2]⟩,
            ← sub_pos, show ((ν - y) - (ν - y) ^ 2 / 2 + (ν - y) ^ 3 / 24) -
              ((ν + y) - (ν + y) ^ 2 / 2 + (ν + y) ^ 3 / 24) =
              y * ((8 * ν - ν ^ 2 - 8) / 4 - y ^ 2 / 12) by ring]
          have ht_le : y ^ 2 ≤ (2 - ν) ^ 2 := by nlinarith [hy.1, hy_le]
          have hconst : 0 < (8 * ν - ν ^ 2 - 8) / 4 - (2 - ν) ^ 2 / 12 := by
            rw [show (8 * ν - ν ^ 2 - 8) / 4 - (2 - ν) ^ 2 / 12 =
              1 - (2 - ν) - (2 - ν) ^ 2 / 3 by ring]; nlinarith
          exact mul_pos hy.1 (by linarith)
        · rw [decreasingLinearConvDensity_Icc24
              ⟨by linarith [hy_gt], by linarith [hy.2, hc_lt_n, hν_lt2]⟩,
            decreasingLinearConvDensity_Icc02
              ⟨by linarith [hy.2, hc_lt_n], by linarith [hy_gt, hν_lt2]⟩, ← sub_pos]
          simpa only [Q, show 4 - (ν + y) = 4 - ν - y by ring] using hQ_pos y ⟨hy_gt, hy.2⟩
      · simp_rw [show pMean ν₁ p = ν from rfl]
        rcases le_or_gt y ν with hy_le | hy_gt
        · rw [decreasingLinearConvDensity_Icc02
              ⟨sub_nonneg.mpr hy_le, by linarith [hy.1, h2n_lt_c, hν_lt2]⟩,
            decreasingLinearConvDensity_Icc24
              ⟨by linarith [hy.1, h2n_lt_c], by linarith [hy.2]⟩, ← sub_nonpos]
          simp only [show 4 - (ν + y) = 4 - ν - y by ring]
          rcases eq_or_lt_of_le hy_le with rfl | hy_lt
          · exact hQ_right.le
          · exact (hQ_neg y ⟨hy.1, hy_lt⟩).le
        · rw [decreasingLinearConvDensity_of_nonpos (z := ν - y) (by linarith),
            decreasingLinearConvDensity_Icc24 ⟨by linarith [hy_gt, hν_gt], by linarith [hy.2]⟩]
          exact div_nonneg (pow_nonneg (by linarith [hy.2]) 3) (by norm_num)
  refine ⟨hdom, isTrulyPositivelySkewed_iff.mpr
    ⟨isTrulyPositivelySkewedOnDomain_iff.mpr ⟨?_, ?_⟩, fun p hp ↦ ?_⟩⟩
  · rw [hdom, interior_Ici]; exact ⟨2, by norm_num⟩
  · exact hboot.2.mono fun p hp ↦ ⟨hp, (mem_pMeanDomain_iff.mp hp).1⟩
  · have h8_lo : (11 / 4 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    exact (by linarith : 4 - Real.sqrt 8 < 5 / 4).trans
      (hboot.1 p hp ((mem_pMeanDomain_iff.mp hp).1))

private lemma decreasingLinearMeasure_eq_map {h : ℝ} (hh : 0 < h) :
    decreasingLinearMeasure h = (decreasingLinearMeasure 1).map (fun x ↦ h⁻¹ * x) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hm_f1 : Measurable fun y : ℝ ↦ ENNReal.ofReal (decreasingLinearDensity 1 y) :=
    (measurable_decreasingLinearDensity 1).ennreal_ofReal
  have hm_phi : Measurable fun y : ℝ ↦ φ (h⁻¹ * y) := hφ.comp (measurable_const_mul h⁻¹)
  have hm_prod : Measurable fun y : ℝ ↦
      ENNReal.ofReal (decreasingLinearDensity 1 y) * φ (h⁻¹ * y) := hm_f1.mul hm_phi
  have hm_comp : Measurable fun y : ℝ ↦
      ENNReal.ofReal (decreasingLinearDensity 1 (h * y)) * φ (h⁻¹ * (h * y)) :=
    hm_prod.comp (measurable_const_mul h)
  rw [decreasingLinearMeasure_def, decreasingLinearMeasure_def,
    lintegral_map hφ (measurable_const_mul h⁻¹),
    lintegral_withDensity_eq_lintegral_mul _
      (measurable_decreasingLinearDensity h).ennreal_ofReal hφ,
    lintegral_withDensity_eq_lintegral_mul _ hm_f1 hm_phi]
  simp only [Pi.mul_apply]
  have hmap : volume.map (fun y : ℝ ↦ h * y) = ENNReal.ofReal h⁻¹ • volume := by
    simpa [smul_eq_mul, Module.finrank_self, abs_of_pos (inv_pos.mpr hh)] using
      Measure.map_addHaar_smul (volume : Measure ℝ) hh.ne'
  have hvol : volume = ENNReal.ofReal h • volume.map (fun y : ℝ ↦ h * y) := by
    rw [hmap, smul_smul, ← ENNReal.ofReal_mul hh.le, mul_inv_cancel₀ hh.ne',
      ENNReal.ofReal_one, one_smul]
  conv_rhs => rw [hvol]
  rw [lintegral_smul_measure, lintegral_map hm_prod (measurable_const_mul h),
    smul_eq_mul, ← lintegral_const_mul _ hm_comp]
  refine lintegral_congr fun y ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hh.le, inv_mul_cancel_left₀ hh.ne']
  congr 2; rw [decreasingLinearDensity_def, decreasingLinearDensity_def]
  by_cases hy : 0 < y ∧ y < 2 / h
  · have hy1 : 0 < h * y ∧ h * y < 2 / 1 :=
      ⟨mul_pos hh hy.1, by rw [div_one]; exact (lt_div_iff₀' hh).mp hy.2⟩
    rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hy h'),
      ite_eq_left_iff.mpr (fun h' ↦ absurd hy1 h')]; ring
  · have hy1 : ¬(0 < h * y ∧ h * y < 2 / 1) := fun h' ↦ hy
      ⟨pos_of_mul_pos_right h'.1 hh.le,
        (lt_div_iff₀' hh).mpr (by simpa only [div_one] using h'.2)⟩
    rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hy),
      ite_eq_right_iff.mpr (fun h' ↦ absurd h' hy1), mul_zero]

/-- For every $h > 0$, the self-convolution of `decreasingLinearMeasure h` has moment domain
$[1, \infty)$ and is truly positively skewed with mode $(4 - \sqrt{8}) / h$. -/
theorem isTrulyPositivelySkewed_decreasingLinearMeasure_conv_self {h : ℝ} (hh : 0 < h) :
    pMeanDomain (decreasingLinearMeasure h ∗ decreasingLinearMeasure h) = Ici 1 ∧
      IsTrulyPositivelySkewed (decreasingLinearMeasure h ∗ decreasingLinearMeasure h)
        ((4 - Real.sqrt 8) / h) := by
  have : IsProbabilityMeasure (decreasingLinearMeasure 1) :=
    isProbabilityMeasure_decreasingLinearMeasure zero_lt_one
  have : IsProbabilityMeasure (decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1) :=
    inferInstance
  let L : ℝ →+ ℝ := AddMonoidHom.mulLeft h⁻¹
  have hL : (L : ℝ → ℝ) = fun x ↦ h⁻¹ * x + 0 := by ext x; simp [L]
  have hconv : decreasingLinearMeasure h ∗ decreasingLinearMeasure h =
      (decreasingLinearMeasure 1 ∗ decreasingLinearMeasure 1).map (fun x ↦ h⁻¹ * x + 0) := by
    rw [← hL, Measure.map_conv_addMonoidHom L (by dsimp [L]; exact measurable_const_mul h⁻¹)]
    simp_rw [hL, add_zero, decreasingLinearMeasure_eq_map hh]
  obtain ⟨hdom1, htps1⟩ := isTrulyPositivelySkewed_decreasingLinear_one_conv
  rw [hconv, pMeanDomain_map_affine (inv_pos.mpr hh).ne', hdom1]
  refine ⟨rfl, ?_⟩
  simpa only [inv_mul_eq_div, add_zero] using htps1.map_affine (s := 0) (inv_pos.mpr hh)

end Papers.arxiv_2209_11139

end
