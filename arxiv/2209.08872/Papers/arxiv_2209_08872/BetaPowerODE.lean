module

/- Source paper attribution (adapted work):
   Adapted from: Jacques Peyrière, "Explicit fixed points of the smoothing
   transformation", arXiv:2209.08872 (v1), https://arxiv.org/abs/2209.08872.
   Copyright (c) 2022 Jacques Peyrière, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2209_08872.Kernels
public import Papers.arxiv_2209_08872.Smoothing

/-!
# Beta-Power Smoothing ODE and Implicit Characterization

This file specializes the smoothing transformation on `[0, ∞)` to the beta-power weight measure
`betaPowerWeightMeasure b α γ`, derives the first-order ordinary differential equation satisfied by
the auxiliary Laplace transform `u`, constructs the integrating factor functions `ω` and `Ω`, and
establishes the implicit equation `b (1 - u(t)) Ω(u(t)) = t` together with uniqueness of the
unit-mean fixed point.

## Main declarations

All public declarations live in namespace `Papers.arxiv_2209_08872`:

* `smoothingAuxU_betaPowerWeightMeasure`, `smoothingAuxU_betaPowerWeightMeasure_eq_Ioo`,
  `hasDerivAt_smoothingAuxU_betaPowerWeightMeasure`,
  `deriv_smoothingAuxU_betaPowerWeightMeasure_eq_integral`, `hasDerivAt_smoothingAuxU_ode`,
  `mul_deriv_smoothingAuxU_eq`: beta-power specialization of `smoothingAuxU`, its
  change-of-variables and integration-by-parts derivative identities, and the smoothing ODE.
* `smoothingOmega`, `tendsto_smoothingOmega_raw_nhdsLT_one`, `omega_one_printed_counterexample`,
  `continuousOn_smoothingOmega`, `intervalIntegrable_smoothingOmega`: the auxiliary function `ω`,
  its limit at `1⁻`, a counterexample to the printed value of `ω(1)`, and its continuity and
  integrability on `(u_∞, 1]`.
* `smoothingUInf`, `smoothingUInf_mem_Ico`, `pgfOrderIso_symm_smoothingUInf`,
  `strictConvexOn_pgf_affine_sub`, `pgf_affine_sub_neg_of_mem_Ioo`: the asymptotic limit
  `u_∞ = α * β + 1 - α` and strict convexity sign analysis of `x ↦ α * φ(x) - x + 1 - α`.
* `smoothingCapOmega`, `hasDerivAt_smoothingCapOmega`, `hasDerivAt_one_sub_mul_smoothingCapOmega`,
  `hasDerivWithinAt_one_sub_mul_smoothingCapOmega_one`,
  `strictAntiOn_one_sub_mul_smoothingCapOmega`,
  `tendsto_one_sub_mul_smoothingCapOmega_nhdsGT`: the exponential integrating factor
  `Ω(x) = exp (∫₁ˣ ω(τ) dτ)`, strict antitonicity of `(1 - x) Ω(x)` on `(u_∞, 1]`, and its
  divergence as `x → u_∞⁺`.
* `smoothingAuxU_mem_Ioo_of_pos`, `mul_deriv_smoothingAuxU_separated`,
  `mul_one_sub_smoothingCapOmega_smoothingAuxU`, `eq_smoothingAuxU_iff_implicit_Ioo`,
  `eq_smoothingAuxU_iff_implicit_Ioc`, `unique_unitMean_smoothingFixedPoint_betaPower`,
  `eq_of_betaPower_laplace_recipe`: separation of variables, the global implicit identity
  `b (1 - u(t)) Ω(u(t)) = t` for all `t ≥ 0`, uniqueness of unit-mean fixed points, and a
  verification interface for explicit examples.

## Source correspondence

* `main.tex`, "A particular case" (lines 177–192, `\label{ode}`):
  `smoothingAuxU_betaPowerWeightMeasure`, `smoothingAuxU_betaPowerWeightMeasure_eq_Ioo`,
  `hasDerivAt_smoothingAuxU_betaPowerWeightMeasure`,
  `deriv_smoothingAuxU_betaPowerWeightMeasure_eq_integral`, `hasDerivAt_smoothingAuxU_ode`,
  `mul_deriv_smoothingAuxU_eq`.
* `main.tex`, lines 194–211: `smoothingOmega`,
  `tendsto_smoothingOmega_raw_nhdsLT_one`, `omega_one_printed_counterexample`, `smoothingUInf`,
  `strictConvexOn_pgf_affine_sub`, `pgf_affine_sub_neg_of_mem_Ioo`, `smoothingCapOmega`,
  `hasDerivAt_one_sub_mul_smoothingCapOmega`, `strictAntiOn_one_sub_mul_smoothingCapOmega`,
  `tendsto_one_sub_mul_smoothingCapOmega_nhdsGT`.
* `main.tex`, lines 202 and 212–223:
  `mul_deriv_smoothingAuxU_separated`, `mul_one_sub_smoothingCapOmega_smoothingAuxU`,
  `eq_smoothingAuxU_iff_implicit_Ioo`, `eq_smoothingAuxU_iff_implicit_Ioc`,
  `unique_unitMean_smoothingFixedPoint_betaPower`, `eq_of_betaPower_laplace_recipe`.

## Formalization notes

* `main.tex`, line 199 (`arXiv:2209.08872v1`): the displayed value
  `ω(1) = -E[N(N - 1)] / (2 (α b - 1))` omits the factor `α` in the numerator. The true limit as
  `x → 1⁻` is `-α * E[N(N - 1)] / (2 (α b - 1))` (`tendsto_smoothingOmega_raw_nhdsLT_one`),
  and `omega_one_printed_counterexample` constructs an explicit counterexample satisfying all
  standing assumptions of the paper.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08872

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### 1. Beta-power specialization of `smoothingAuxU` and ODE -/

section BetaPowerODE

private lemma integrableOn_nonnegLaplace_mul_rpow_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {γ s : ℝ} (hγ : γ < 1) (hs : 0 < s) :
    IntegrableOn (fun y : ℝ ↦ nonnegLaplace ν y * y ^ (-γ)) (Ioo 0 s) := by
  have hrpow : IntegrableOn (fun y : ℝ ↦ y ^ (-γ)) (Ioo 0 s) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hs).mpr (by linarith)
  refine hrpow.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((continuousOn_nonnegLaplace hν).mono fun y (hy : y ∈ Ioo 0 s) ↦ hy.1.le).mul ?_
    intro y hy
    exact (Real.continuousAt_rpow_const y (-γ) (Or.inl hy.1.ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hlap_nonneg : 0 ≤ nonnegLaplace ν y := nonnegLaplace_nonneg ν y
    have hlap_le : nonnegLaplace ν y ≤ 1 := by
      simpa using nonnegLaplace_le_univ hν hy.1.le
    have hrpow_nonneg : 0 ≤ y ^ (-γ) := Real.rpow_nonneg hy.1.le (-γ)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hlap_nonneg hrpow_nonneg)]
    exact mul_le_of_le_one_left hrpow_nonneg hlap_le

/-- Beta-power expansion of the auxiliary Laplace integral `smoothingAuxU`: for `t ≥ 0`,
`smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t` equals
`1 - α + α * (1 - γ) * b ^ (γ - 1) * ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ)`. -/
theorem smoothingAuxU_betaPowerWeightMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {b α γ t : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ : γ < 1) (ht : 0 ≤ t) :
    smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t =
      1 - α + α * (1 - γ) * b ^ (γ - 1) *
        ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ nonnegLaplace ν (t * x / b)) (Icc 0 b) :=
    (continuousOn_nonnegLaplace hν).comp (by fun_prop) fun x hx ↦
      div_nonneg (mul_nonneg ht hx.1) hb.le
  rw [smoothingAuxU_def, integral_betaPowerWeightMeasure hb hα0 hα1 hγ hcont,
    mul_zero, zero_div, nonnegLaplace_zero_of_isProbabilityMeasure, mul_one]

/-- Change-of-variables formula for `smoothingAuxU` under `betaPowerWeightMeasure`: for `t > 0`,
`smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t = 1 - α + α * (1 - γ) * t ^ (γ - 1) *
∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ)`. -/
theorem smoothingAuxU_betaPowerWeightMeasure_eq_Ioo {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {b α γ t : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ : γ < 1) (ht : 0 < t) :
    smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t =
      1 - α + α * (1 - γ) * t ^ (γ - 1) *
        ∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ) := by
  rw [smoothingAuxU_betaPowerWeightMeasure hν hb hα0 hα1 hγ ht.le]
  let c : ℝ := t / b
  have hc : 0 < c := div_pos ht hb
  have hcongr : ∀ x ∈ Ioc (0 : ℝ) b,
      nonnegLaplace ν (t * x / b) * x ^ (-γ) =
        c ^ γ * (nonnegLaplace ν (c * x) * (c * x) ^ (-γ)) := fun x hx ↦ by
    have hmul : (c * x) ^ (-γ) = c ^ (-γ) * x ^ (-γ) :=
      Real.mul_rpow hc.le hx.1.le
    have hpow : c ^ γ * c ^ (-γ) = 1 := by
      rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
    rw [show t * x / b = c * x by dsimp [c]; ring, hmul]
    calc nonnegLaplace ν (c * x) * x ^ (-γ)
        = (c ^ γ * c ^ (-γ)) * (nonnegLaplace ν (c * x) * x ^ (-γ)) := by
          rw [hpow, one_mul]
      _ = c ^ γ * (nonnegLaplace ν (c * x) * (c ^ (-γ) * x ^ (-γ))) := by ring
  have hint_eq :
      (∫ x in Ioo (0 : ℝ) b, nonnegLaplace ν (t * x / b) * x ^ (-γ)) =
        c ^ (γ - 1) * ∫ y in Ioo (0 : ℝ) t, nonnegLaplace ν y * y ^ (-γ) := by
    rw [← integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioc hcongr,
      MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hb.le,
      intervalIntegral.integral_comp_mul_left (fun y ↦ nonnegLaplace ν y * y ^ (-γ)) hc.ne',
      mul_zero, show c * b = t by dsimp [c]; field_simp [hb.ne'],
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, smul_eq_mul,
      ← mul_assoc]
    congr 1
    rw [show c ^ (γ - 1) = c ^ γ * c ^ (-1 : ℝ) by rw [← Real.rpow_add hc]; ring_nf,
      Real.rpow_neg_one]
  have hbpow : b ^ (γ - 1) * c ^ (γ - 1) = t ^ (γ - 1) := by
    dsimp [c]
    rw [Real.div_rpow ht.le hb.le]
    field_simp [(Real.rpow_pos_of_pos hb (γ - 1)).ne']
  rw [hint_eq]
  calc 1 - α + α * (1 - γ) * b ^ (γ - 1) *
        (c ^ (γ - 1) * ∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ))
      = 1 - α + α * (1 - γ) * (b ^ (γ - 1) * c ^ (γ - 1)) *
          ∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ) := by ring
    _ = 1 - α + α * (1 - γ) * t ^ (γ - 1) *
          ∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ) := by rw [hbpow]

/-- Differentiability of `smoothingAuxU (betaPowerWeightMeasure b α γ) b ν` on `(0, ∞)` and its
explicit derivative formula. -/
theorem hasDerivAt_smoothingAuxU_betaPowerWeightMeasure {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) {b α γ t : ℝ} (hb : 0 < b) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hγ : γ < 1) (ht : 0 < t) :
    HasDerivAt (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν)
      (α * (1 - γ) / t * nonnegLaplace ν t -
        (1 - γ) / t * (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t - (1 - α))) t := by
  let h : ℝ → ℝ := fun y ↦ nonnegLaplace ν y * y ^ (-γ)
  let t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  have ht₀_lt : t₀ < t := half_lt_self ht
  have hcont_Ioi : ContinuousOn h (Ioi 0) := by
    refine ((continuousOn_nonnegLaplace hν).mono Ioi_subset_Ici_self).mul ?_
    intro y hy
    exact (Real.continuousAt_rpow_const y (-γ) (Or.inl hy.ne')).continuousWithinAt
  have hI_deriv : HasDerivAt (fun s ↦ ∫ y in Ioo 0 s, h y) (h t) t := by
    let g : ℝ → ℝ := fun s ↦ (∫ y in (0 : ℝ)..t₀, h y) + ∫ y in t₀..s, h y
    have hcont_Icc : ContinuousOn h [[t₀, t]] :=
      hcont_Ioi.mono (fun y hy ↦ by
        rw [uIcc_of_le ht₀_lt.le] at hy
        exact ht₀.trans_le hy.1)
    have hmeas : StronglyMeasurableAtFilter h (𝓝 t) :=
      hcont_Ioi.stronglyMeasurableAtFilter isOpen_Ioi t ht
    have hg_deriv : HasDerivAt g (h t) t :=
      (intervalIntegral.integral_hasDerivAt_right hcont_Icc.intervalIntegrable hmeas
        (hcont_Ioi.continuousAt (Ioi_mem_nhds ht))).const_add _
    refine hg_deriv.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht₀_lt] with s hs
    have hs_pos : 0 < s := ht₀.trans hs
    have hi1 : IntervalIntegrable h volume 0 t₀ :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀.le).mpr
        (integrableOn_nonnegLaplace_mul_rpow_Ioo hν hγ ht₀)
    have hi2 : IntervalIntegrable h volume t₀ s :=
      (hcont_Ioi.mono fun y hy ↦ by
        rw [uIcc_of_le hs.le] at hy
        exact ht₀.trans_le hy.1).intervalIntegrable
    dsimp only [g]
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_of_le hs_pos.le, integral_Ioc_eq_integral_Ioo]
  have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ (γ - 1)) ((γ - 1) * t ^ (γ - 1 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have hprod :=
    ((hrpow.const_mul (α * (1 - γ))).mul hI_deriv).const_add (1 - α)
  have hval :
      1 - α + α * (1 - γ) * t ^ (γ - 1) * (∫ y in Ioo 0 t, h y) =
        smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t :=
    (smoothingAuxU_betaPowerWeightMeasure_eq_Ioo hν hb hα0 hα1 hγ ht).symm
  have hrpow_step : t ^ (γ - 1 - 1) = t ^ (γ - 1) * t⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]
  have hrpow_inv : t ^ (γ - 1) * t ^ (-γ) = t⁻¹ := by
    rw [← Real.rpow_add ht, show γ - 1 + (-γ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
  have hderiv_eq :
      α * (1 - γ) * ((γ - 1) * t ^ (γ - 1 - 1)) * (∫ y in Ioo 0 t, h y) +
        α * (1 - γ) * t ^ (γ - 1) * h t =
        α * (1 - γ) / t * nonnegLaplace ν t -
          (1 - γ) / t * (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t - (1 - α)) := by
    rw [← hval, hrpow_step]
    dsimp only [h]
    calc α * (1 - γ) * ((γ - 1) * (t ^ (γ - 1) * t⁻¹)) *
          (∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ)) +
          α * (1 - γ) * t ^ (γ - 1) * (nonnegLaplace ν t * t ^ (-γ))
        = α * (1 - γ) * (t ^ (γ - 1) * t ^ (-γ)) * nonnegLaplace ν t -
            (1 - γ) * t⁻¹ * (α * (1 - γ) * t ^ (γ - 1) *
              ∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ)) := by ring
      _ = α * (1 - γ) / t * nonnegLaplace ν t -
            (1 - γ) / t *
              (1 - α + α * (1 - γ) * t ^ (γ - 1) *
                (∫ y in Ioo 0 t, nonnegLaplace ν y * y ^ (-γ)) - (1 - α)) := by
          rw [hrpow_inv]; ring
  refine (hprod.congr_deriv hderiv_eq).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact smoothingAuxU_betaPowerWeightMeasure_eq_Ioo hν hb hα0 hα1 hγ hs

/-- Integration-by-parts derivative identity for `smoothingAuxU` under `betaPowerWeightMeasure`:
for `t > 0`, `deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t` equals
`α * (1 - γ) * b ^ (γ - 1) * ∫ x in Ioo 0 b, deriv (nonnegLaplace ν) (t * x / b) * b⁻¹ *
x ^ (1 - γ)`. -/
theorem deriv_smoothingAuxU_betaPowerWeightMeasure_eq_integral {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0) {b α γ t : ℝ} (hb : 0 < b) (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hγ : γ < 1) (ht : 0 < t) :
    deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t =
      α * (1 - γ) * b ^ (γ - 1) *
        ∫ x in Ioo 0 b, deriv (nonnegLaplace ν) (t * x / b) * b⁻¹ * x ^ (1 - γ) := by
  let u : ℝ → ℝ := fun x ↦ nonnegLaplace ν (t * x / b)
  let u' : ℝ → ℝ := fun x ↦ deriv (nonnegLaplace ν) (t * x / b) * (t / b)
  let v : ℝ → ℝ := fun x ↦ x ^ (1 - γ)
  let v' : ℝ → ℝ := fun x ↦ (1 - γ) * x ^ (-γ)
  have hu_cont : ContinuousOn u ([[0, b]]) := by
    rw [uIcc_of_le hb.le]
    exact (continuousOn_nonnegLaplace hν).comp (by fun_prop) fun x hx ↦
      div_nonneg (mul_nonneg ht.le hx.1) hb.le
  have hv_cont : ContinuousOn v ([[0, b]]) := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.le
    exact (continuousOn_id.rpow_const fun x _ ↦ Or.inr h1γ)
  have hu_deriv : ∀ x ∈ Ioo (min 0 b) (max 0 b), HasDerivAt u (u' x) x := fun x hx ↦ by
    rw [min_eq_left hb.le, max_eq_right hb.le] at hx
    have hs : 0 < t * x / b := div_pos (mul_pos ht hx.1) hb
    have hlap := (hasDerivAt_nonnegLaplace_Ioi hν hs).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun y : ℝ ↦ t * y / b) (t / b) x := by
      simpa using ((hasDerivAt_id x).const_mul t).div_const b
    exact hlap.comp x hlin
  have hv_deriv : ∀ x ∈ Ioo (min 0 b) (max 0 b), HasDerivAt v (v' x) x := fun x hx ↦ by
    rw [min_eq_left hb.le, max_eq_right hb.le] at hx
    have hr := Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hx.1.ne')
    simpa [v, v', show 1 - γ - 1 = -γ by ring] using hr
  have hu'_nonpos : ∀ x ∈ Ioo 0 b, u' x ≤ 0 := fun x hx ↦ by
    have hs : 0 < t * x / b := div_pos (mul_pos ht hx.1) hb
    have hdlap := hasDerivAt_nonnegLaplace_Ioi hν hs
    have hle : deriv (nonnegLaplace ν) (t * x / b) ≤ 0 := by
      rw [hdlap.deriv]
      refine integral_nonpos_of_ae ?_
      have hae_nn : ∀ᵐ y ∂ν, 0 ≤ y := by
        rw [ae_iff]
        have hset : {y : ℝ | ¬ 0 ≤ y} = Iio 0 := by ext y; simp
        rwa [hset]
      filter_upwards [hae_nn] with y hy
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (Real.exp_pos _).le
    exact mul_nonpos_of_nonpos_of_nonneg hle (div_pos ht hb).le
  have hu'_int : IntervalIntegrable u' volume 0 b := by
    have hi : IntegrableOn (fun x ↦ -u' x) (Ioc 0 b) := by
      refine intervalIntegral.integrableOn_deriv_of_nonneg (uIcc_of_le hb.le ▸ hu_cont.neg)
        (fun x hx ↦ (hu_deriv x (by simpa [hb.le] using hx)).neg)
        (fun x hx ↦ neg_nonneg.mpr (hu'_nonpos x hx))
    have hi_neg : IntervalIntegrable (fun x ↦ -u' x) volume 0 b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
    have hfun : (-fun x ↦ -u' x) = u' := by ext x; simp
    have hi_pos := hi_neg.neg
    rwa [hfun] at hi_pos
  have hv'_int : IntervalIntegrable v' volume 0 b := by
    have hi : IntegrableOn v' (Ioc 0 b) := by
      refine intervalIntegral.integrableOn_deriv_of_nonneg (uIcc_of_le hb.le ▸ hv_cont)
        (fun x hx ↦ hv_deriv x (by simpa [hb.le] using hx))
        (fun x hx ↦ mul_nonneg (sub_nonneg.mpr hγ.le) (Real.rpow_nonneg hx.1.le _))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hv0 : v 0 = 0 := Real.zero_rpow (sub_ne_zero.mpr hγ.ne')
  have hub : u b = nonnegLaplace ν t := by
    dsimp [u]
    rw [mul_div_cancel_right₀ _ hb.ne']
  have hlhs : ∫ x in (0 : ℝ)..b, u x * v' x =
      (1 - γ) * ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ) := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by dsimp [u, v']; ring
  have hrhs_int : ∫ x in (0 : ℝ)..b, u' x * v x =
      t * ∫ x in Ioo 0 b, deriv (nonnegLaplace ν) (t * x / b) * b⁻¹ * x ^ (1 - γ) := by
    rw [intervalIntegral.integral_of_le hb.le, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by dsimp [u', v]; ring
  rw [hlhs, hrhs_int, hv0, mul_zero, sub_zero, hub] at hibp
  have hbpow : b ^ (γ - 1) * b ^ (1 - γ) = 1 := by
    rw [← Real.rpow_add hb, show γ - 1 + (1 - γ) = 0 by ring, Real.rpow_zero]
  have haux := smoothingAuxU_betaPowerWeightMeasure hν hb hα0 hα1 hγ ht.le
  rw [(hasDerivAt_smoothingAuxU_betaPowerWeightMeasure hν hb hα0 hα1 hγ ht).deriv]
  have hj :
      t * (∫ x in Ioo 0 b, deriv (nonnegLaplace ν) (t * x / b) * b⁻¹ * x ^ (1 - γ)) =
        nonnegLaplace ν t * b ^ (1 - γ) -
          (1 - γ) * ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ) := by
    linarith
  have hj_div :
      (∫ x in Ioo 0 b, deriv (nonnegLaplace ν) (t * x / b) * b⁻¹ * x ^ (1 - γ)) =
        (nonnegLaplace ν t * b ^ (1 - γ) -
          (1 - γ) * ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ)) / t := by
    exact (eq_div_iff ht.ne').mpr (by linarith)
  rw [hj_div, haux]
  calc α * (1 - γ) / t * nonnegLaplace ν t -
        (1 - γ) / t *
          (1 - α + α * (1 - γ) * b ^ (γ - 1) *
            (∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ)) - (1 - α))
      = α * (1 - γ) / t * nonnegLaplace ν t * (b ^ (γ - 1) * b ^ (1 - γ)) -
          α * (1 - γ) ^ 2 * b ^ (γ - 1) / t *
            ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ) := by
          rw [hbpow]; ring
    _ = α * (1 - γ) * b ^ (γ - 1) *
          ((nonnegLaplace ν t * b ^ (1 - γ) -
            (1 - γ) * ∫ x in Ioo 0 b, nonnegLaplace ν (t * x / b) * x ^ (-γ)) / t) := by
          ring

/-- Differential equation satisfied by `u = smoothingAuxU (betaPowerWeightMeasure b α γ) b ν`
for a fixed point `ν` of `smoothingTransform κ (betaPowerWeightMeasure b α γ) b` when
`γ = 1 - 1 / (α * b - 1)`. -/
theorem hasDerivAt_smoothingAuxU_ode {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    {b α γ t : ℝ} (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 < t) :
    HasDerivAt (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν)
      ((α * TauCeti.Probability.pgf id κ
          (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) -
        smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t + 1 - α) /
        (t * (α * b - 1))) t := by
  have hb : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb).trans hαb
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb).mp hαb)
  have hγ_lt : γ < 1 := by rw [hγ]; linarith [div_pos one_pos hab1]
  have : IsProbabilityMeasure (betaPowerWeightMeasure b α γ) :=
    isProbabilityMeasure_betaPowerWeightMeasure hb hα0 hα1 hγ_lt
  have hlap := (smoothingTransform_eq_self_iff_nonnegLaplace hb
    (betaPowerWeightMeasure_Iio_zero b α γ) hν).mp hfix t ht.le
  have hderiv := hasDerivAt_smoothingAuxU_betaPowerWeightMeasure hν hb hα0 hα1 hγ_lt ht
  rw [hlap] at hderiv
  refine hderiv.congr_deriv ?_
  have h1γ : 1 - γ = 1 / (α * b - 1) := by rw [hγ]; ring
  rw [h1γ]
  field_simp [ht.ne', hab1.ne']
  ring

/-- Differential equation `(α * b - 1) * u'(t) = t⁻¹ * (α * φ(u(t)) - u(t) + 1 - α)` for
`t > 0`. -/
theorem mul_deriv_smoothingAuxU_eq {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    {b α γ t : ℝ} (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 < t) :
    (α * b - 1) * deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t =
      (1 / t) *
        (α * TauCeti.Probability.pgf id κ
            (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) -
          smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t + 1 - α) := by
  have hb : 0 < b := zero_lt_one.trans hb1
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb).mp hαb)
  rw [(hasDerivAt_smoothingAuxU_ode hν hb1 hαb hα1 hγ hfix ht).deriv]
  field_simp [ht.ne', hab1.ne']

end BetaPowerODE

/-! ### 2. Auxiliary functions `ω` and `Ω`, boundary discrepancy at `1`, and monotonicity -/

section OmegaAndCapOmega

/-- Auxiliary integrand function `ω(x) = (α * b - 1) / (α * φ(x) - x + 1 - α) + 1 / (1 - x)`
away from `x = 1`, extended by continuity at `x = 1` with value
`-α * E[N(N - 1)] / (2 * (α * b - 1))`. -/
def smoothingOmega (κ : Measure ℕ) (b α x : ℝ) : ℝ :=
  if x = 1 then -α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1))
  else (α * b - 1) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α) + 1 / (1 - x)

/-- Defining formula for `smoothingOmega`. -/
theorem smoothingOmega_def (κ : Measure ℕ) (b α x : ℝ) :
    smoothingOmega κ b α x =
      if x = 1 then -α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1))
      else (α * b - 1) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α) + 1 / (1 - x) :=
  (rfl)

/-- Rational-generating-function formula for `smoothingOmega κ b α x` when `x ≠ 1`. -/
theorem smoothingOmega_of_ne_one (κ : Measure ℕ) (b α : ℝ) {x : ℝ} (hx : x ≠ 1) :
    smoothingOmega κ b α x =
      (α * b - 1) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α) + 1 / (1 - x) := by
  simp [smoothingOmega_def, hx]

/-- Value of `smoothingOmega κ b α` at `x = 1`. -/
@[simp, grind =]
theorem smoothingOmega_one (κ : Measure ℕ) (b α : ℝ) :
    smoothingOmega κ b α 1 =
      -α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) := by
  simp [smoothingOmega_def]

private lemma integrable_natCast_of_integrable_sq {κ : Measure ℕ} [IsFiniteMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) κ := by
  refine (hN2.add (integrable_const (1 : ℝ))).mono' (by fun_prop)
    (Eventually.of_forall fun n ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  nlinarith

/-- Left-hand limit of `(α * b - 1) / (α * φ(x) - x + 1 - α) + 1 / (1 - x)` as `x → 1⁻`,
showing the true limit includes the factor `α` in the numerator. -/
theorem tendsto_smoothingOmega_raw_nhdsLT_one {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) :
    Tendsto
      (fun x : ℝ ↦
        (α * b - 1) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α) + 1 / (1 - x))
      (𝓝[<] 1)
      (𝓝 (-α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)))) := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb0).mp hαb)
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ := integrable_natCast_of_integrable_sq hN2
  have hsl_tend :
      Tendsto (fun x : ℝ ↦ α * slope (TauCeti.Probability.pgf id κ) 1 x - 1) (𝓝[<] 1)
        (𝓝 (α * b - 1)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_pgf_Iio_one hN1)
    rw [Set.sdiff_singleton_eq_self self_notMem_Iio, ← hb_eq] at hd
    exact (hd.const_mul α).sub_const 1
  have hquad := tendsto_pgf_quadratic_remainder_nhdsLT_one hN2
  rw [← hb_eq] at hquad
  have hquot :
      Tendsto
        (fun x : ℝ ↦
          (-α *
              ((TauCeti.Probability.pgf id κ x - 1 - b * (x - 1)) / (1 - x) ^ 2)) /
            (α * slope (TauCeti.Probability.pgf id κ) 1 x - 1))
        (𝓝[<] 1)
        (𝓝 ((-α * ((∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / 2)) / (α * b - 1))) :=
    (hquad.const_mul (-α)).div hsl_tend hab1.ne'
  have hlim_eq :
      (-α * ((∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / 2)) / (α * b - 1) =
        -α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) := by
    field_simp [hab1.ne']
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hsl_tend.eventually_ne hab1.ne'] with x (hx : x < 1) hden
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hsl_eq :
      α * slope (TauCeti.Probability.pgf id κ) 1 x - 1 =
        (α * TauCeti.Probability.pgf id κ x - x + 1 - α) / (x - 1) := by
    rw [slope_def_field, TauCeti.Probability.pgf_one, probReal_univ]
    field_simp [hx1]
    ring
  have hden2 : α * TauCeti.Probability.pgf id κ x - x + 1 - α ≠ 0 := by
    intro hzero
    rw [hsl_eq, hzero, zero_div] at hden
    exact hden rfl
  rw [hsl_eq]
  field_simp [hx1, h1x, hden2]
  ring

/-- Counterexample satisfying all standing assumptions of the paper (`E[N^2] < ∞`, `b > 1`,
`E[W] = 1`, `E[W^2] < b`, `α = μ({0}ᶜ) ∈ (1/b, 1]`) for which the true limit of `ω(x)` as
`x → 1⁻` is `-3 / 2`, differing from the printed formula `-E[N(N - 1)] / (2(α b - 1)) = -2`. -/
theorem omega_one_printed_counterexample :
    let κ : Measure ℕ := Measure.dirac 2
    let b : ℝ := 2
    let α : ℝ := 3 / 4
    let γ : ℝ := 1 - 1 / (α * b - 1)
    let μ : Measure ℝ := betaPowerWeightMeasure b α γ
    IsProbabilityMeasure κ ∧
      Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ ∧
      ∫ n : ℕ, (n : ℝ) ∂κ = b ∧
      1 < b ∧
      IsProbabilityMeasure μ ∧
      μ (Iio 0) = 0 ∧
      Integrable (fun x : ℝ ↦ x ^ 2) μ ∧
      ∫ x, x ∂μ = 1 ∧
      ∫ x, x ^ 2 ∂μ < b ∧
      μ.real ({0}ᶜ) = α ∧
      Tendsto
        (fun x : ℝ ↦
          (α * b - 1) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α) + 1 / (1 - x))
        (𝓝[<] 1) (𝓝 (-3 / 2 : ℝ)) ∧
      -(∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) = -2 ∧
      (-3 / 2 : ℝ) ≠ -(∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) := by
  intro κ b α γ μ
  have hκ_prob : IsProbabilityMeasure κ := inferInstance
  have hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ := integrable_dirac (by simp)
  have hb_eq : ∫ n : ℕ, (n : ℝ) ∂κ = b := by dsimp [κ, b]; simp
  have hb1 : 1 < b := by norm_num [b]
  have hαb : 1 / b < α := by norm_num [b, α]
  have hα1 : α ≤ 1 := by norm_num [α]
  have hγ : γ = 1 - 1 / (α * b - 1) := rfl
  have hm := betaPowerWeightMeasure_moments_of_gamma_eq hb1 hαb hα1 hγ
  have hμ_prob : IsProbabilityMeasure μ := hm.2.1
  have hμ_supp : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  have hμ_sq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    integrable_sq_betaPowerWeightMeasure (by norm_num [b]) (by norm_num [α]) hα1 hm.1
  have hμ_compl : μ.real ({0}ᶜ) = α :=
    betaPowerWeightMeasure_real_compl_zero (by norm_num [b]) (by norm_num [α]) hα1 hm.1
  have hfact : ∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ = 2 := by
    dsimp [κ]; rw [integral_dirac]; norm_num
  have hlim := tendsto_smoothingOmega_raw_nhdsLT_one hN2 hb_eq.symm hb1 hαb
  have hlim_val : -α * (∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) = -3 / 2 := by
    rw [hfact]; norm_num [b, α]
  have hprint_val : -(∫ n : ℕ, (n : ℝ) * ((n : ℝ) - 1) ∂κ) / (2 * (α * b - 1)) = -2 := by
    rw [hfact]; norm_num [b, α]
  rw [hlim_val] at hlim
  refine ⟨hκ_prob, hN2, hb_eq, hb1, hμ_prob, hμ_supp, hμ_sq_int, hm.2.2.1, hm.2.2.2, hμ_compl,
    hlim, hprint_val, ?_⟩
  rw [hprint_val]
  norm_num

/-- Asymptotic limit `u_∞ = φ⁻¹(β) = α * β + 1 - α` of `u(t)` as `t → +∞`, where
`β = smoothingZeroAtom κ α`. -/
def smoothingUInf (κ : Measure ℕ) (α : ℝ) : ℝ :=
  α * smoothingZeroAtom κ α + 1 - α

/-- Defining formula for `smoothingUInf`. -/
theorem smoothingUInf_def (κ : Measure ℕ) (α : ℝ) :
    smoothingUInf κ α = α * smoothingZeroAtom κ α + 1 - α := (rfl)

/-- Under `α ∈ [0, 1]` and `1 < α * E[N]`, `smoothingUInf κ α` belongs to `[0, 1)`. -/
theorem smoothingUInf_mem_Ico {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    smoothingUInf κ α ∈ Ico (0 : ℝ) 1 := by
  have hβ := smoothingZeroAtom_mem_Ico hN1 hα hαb
  have hN_nonneg : 0 ≤ ∫ n : ℕ, (n : ℝ) ∂κ := integral_nonneg fun n ↦ Nat.cast_nonneg n
  have hα_pos : 0 < α := by
    by_contra hle
    push Not at hle
    have hα0 : α = 0 := le_antisymm hle hα.1
    rw [hα0, zero_mul] at hαb
    linarith
  rw [smoothingUInf_def]
  exact ⟨by nlinarith [hα.1, hα.2, hβ.1], by nlinarith [hα_pos, hβ.2]⟩

/-- The canonical zero-atom fixed point `smoothingZeroAtom κ α` belongs to `[φ(0), 1]`. -/
theorem smoothingZeroAtom_mem_Icc_pgf_zero_one {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    smoothingZeroAtom κ α ∈ Icc (TauCeti.Probability.pgf id κ 0) 1 := by
  have hb1 : 1 < ∫ n : ℕ, (n : ℝ) ∂κ := by
    have hN_nonneg : 0 ≤ ∫ n : ℕ, (n : ℝ) ∂κ := integral_nonneg fun n ↦ Nat.cast_nonneg n
    nlinarith [hα.1, hα.2]
  have hu := smoothingUInf_mem_Ico hN1 hα hαb
  rw [← pgf_smoothingZeroAtom hN1 hα hαb, ← smoothingUInf_def]
  simpa only [pgfOrderIso_apply_coe] using
    (pgfOrderIso κ hN1 hb1 ⟨smoothingUInf κ α, Ico_subset_Icc_self hu⟩).2

/-- The inverse generating function `pgfOrderIso` maps `smoothingZeroAtom κ α` to
`smoothingUInf κ α`. -/
theorem pgfOrderIso_symm_smoothingUInf {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < ∫ n : ℕ, (n : ℝ) ∂κ) :
    ((pgfOrderIso κ hN1 hb1).symm
      ⟨smoothingZeroAtom κ α, smoothingZeroAtom_mem_Icc_pgf_zero_one hN1 hα hαb⟩ : ℝ) =
      smoothingUInf κ α := by
  have hu := smoothingUInf_mem_Ico hN1 hα hαb
  have heq_pgf : TauCeti.Probability.pgf id κ (smoothingUInf κ α) = smoothingZeroAtom κ α := by
    rw [smoothingUInf_def]
    exact pgf_smoothingZeroAtom hN1 hα hαb
  have happ :
      pgfOrderIso κ hN1 hb1 ⟨smoothingUInf κ α, Ico_subset_Icc_self hu⟩ =
        ⟨smoothingZeroAtom κ α, smoothingZeroAtom_mem_Icc_pgf_zero_one hN1 hα hαb⟩ :=
    Subtype.ext <| (pgfOrderIso_apply_coe κ hN1 hb1 _).trans heq_pgf
  simpa only [← happ] using
    congrArg Subtype.val ((pgfOrderIso κ hN1 hb1).symm_apply_apply ⟨_, Ico_subset_Icc_self hu⟩)

/-- For `E[N] > 1` and `α > 0`, `x ↦ α * φ(x) - x + 1 - α` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_pgf_affine_sub {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) (hb1 : 1 < ∫ n : ℕ, (n : ℝ) ∂κ)
    {α : ℝ} (hα0 : 0 < α) :
    StrictConvexOn ℝ (Icc 0 1)
      (fun x : ℝ ↦ α * TauCeti.Probability.pgf id κ x - x + 1 - α) := by
  have hsc := strictConvexOn_pgf_Icc hN1 hb1
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy p q hp hq hpq ↦ ?_⟩
  have hineq := hsc.2 hx hy hxy hp hq hpq
  simp only [smul_eq_mul] at hineq ⊢
  have hcomb : -(p * x + q * y) + 1 - α = p * (-x + 1 - α) + q * (-y + 1 - α) := by
    linear_combination -(1 - α) * hpq
  have hmul : α * TauCeti.Probability.pgf id κ (p * x + q * y) <
      p * (α * TauCeti.Probability.pgf id κ x) + q * (α * TauCeti.Probability.pgf id κ y) := by
    nlinarith
  linarith

/-- Root at `x = 1` of `x ↦ α * φ(x) - x + 1 - α`. -/
theorem pgf_affine_sub_one (κ : Measure ℕ) [IsProbabilityMeasure κ] (α : ℝ) :
    α * TauCeti.Probability.pgf id κ 1 - 1 + 1 - α = 0 := by
  simp only [TauCeti.Probability.pgf_one, probReal_univ, mul_one]
  ring

/-- Root at `x = smoothingUInf κ α` of `x ↦ α * φ(x) - x + 1 - α`. -/
theorem pgf_affine_sub_smoothingUInf {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) :
    α * TauCeti.Probability.pgf id κ (smoothingUInf κ α) - smoothingUInf κ α + 1 - α = 0 := by
  rw [smoothingUInf_def, pgf_smoothingZeroAtom hN1 hα hαb]
  ring

/-- On the open interval `(smoothingUInf κ α, 1)`, `α * φ(x) - x + 1 - α < 0`. -/
theorem pgf_affine_sub_neg_of_mem_Ioo {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hαb : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ) {x : ℝ}
    (hx : x ∈ Ioo (smoothingUInf κ α) 1) :
    α * TauCeti.Probability.pgf id κ x - x + 1 - α < 0 := by
  have hN_nonneg : 0 ≤ ∫ n : ℕ, (n : ℝ) ∂κ := integral_nonneg fun n ↦ Nat.cast_nonneg n
  have hα0 : 0 < α := by
    by_contra hle
    push Not at hle
    have h0 : α = 0 := le_antisymm hle hα.1
    rw [h0, zero_mul] at hαb
    linarith
  have hb1 : 1 < ∫ n : ℕ, (n : ℝ) ∂κ := by nlinarith [hα.1, hα.2]
  have hu := smoothingUInf_mem_Ico hN1 hα hαb
  have hsc := strictConvexOn_pgf_affine_sub hN1 hb1 hα0
  have hθ0 : 0 < (1 - x) / (1 - smoothingUInf κ α) :=
    div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hu.2)
  have hθ1 : 0 < (x - smoothingUInf κ α) / (1 - smoothingUInf κ α) :=
    div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hu.2)
  have hsum : (1 - x) / (1 - smoothingUInf κ α) +
      (x - smoothingUInf κ α) / (1 - smoothingUInf κ α) = 1 := by
    rw [← add_div, sub_add_sub_cancel, div_self (sub_ne_zero.mpr hu.2.ne')]
  have hcomb : (1 - x) / (1 - smoothingUInf κ α) * smoothingUInf κ α +
      (x - smoothingUInf κ α) / (1 - smoothingUInf κ α) * 1 = x := by
    field_simp [sub_ne_zero.mpr hu.2.ne']
    ring
  have hstrict := hsc.2 (Ico_subset_Icc_self hu) ⟨zero_le_one, le_rfl⟩ hu.2.ne hθ0 hθ1 hsum
  simp only [smul_eq_mul] at hstrict
  rw [hcomb, pgf_affine_sub_smoothingUInf hN1 hα hαb, pgf_affine_sub_one] at hstrict
  linarith

private lemma smoothingParams_aux {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) κ ∧ 0 < b ∧ 0 < α ∧ α ∈ Icc (0 : ℝ) 1 ∧
      1 < α * ∫ n : ℕ, (n : ℝ) ∂κ ∧ 1 < ∫ n : ℕ, (n : ℝ) ∂κ ∧ 0 < α * b - 1 := by
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ := integrable_natCast_of_integrable_sq hN2
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb0).trans hαb
  have hα_Icc : α ∈ Icc (0 : ℝ) 1 := ⟨hα0.le, hα1⟩
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb0).mp hαb)
  have hαb' : 1 < α * ∫ n : ℕ, (n : ℝ) ∂κ := by rw [← hb_eq]; linarith
  have hb1' : 1 < ∫ n : ℕ, (n : ℝ) ∂κ := hb_eq ▸ hb1
  exact ⟨hN1, hb0, hα0, hα_Icc, hαb', hb1', hab1⟩

/-- Continuity of `smoothingOmega κ b α` on `(smoothingUInf κ α, 1]`. -/
theorem continuousOn_smoothingOmega {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    ContinuousOn (smoothingOmega κ b α) (Ioc (smoothingUInf κ α) 1) := by
  obtain ⟨hN1, _, _, hα_Icc, hαb', _, _⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  have hu := smoothingUInf_mem_Ico hN1 hα_Icc hαb'
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · have hraw := tendsto_smoothingOmega_raw_nhdsLT_one hN2 hb_eq hb1 hαb
    have hset : insert 1 (Ioo (smoothingUInf κ α) 1) = Ioc (smoothingUInf κ α) 1 := by
      ext y
      simp only [mem_insert_iff, mem_Ioo, mem_Ioc]
      exact ⟨by rintro (rfl | h); exacts [⟨hu.2, le_rfl⟩, ⟨h.1, h.2.le⟩],
        fun h ↦ h.2.eq_or_lt.imp id fun hlt ↦ ⟨h.1, hlt⟩⟩
    have hwithin : 𝓝[Ioc (smoothingUInf κ α) 1] 1 = 𝓝[Ioo (smoothingUInf κ α) 1] 1 ⊔ pure 1 := by
      rw [← hset, nhdsWithin_insert, sup_comm]
    rw [ContinuousWithinAt, hwithin, tendsto_sup]
    refine ⟨?_, ?_⟩
    · have hsub : Ioo (smoothingUInf κ α) 1 ⊆ Iio 1 := Ioo_subset_Iio_self
      have hcongr :
          Tendsto (smoothingOmega κ b α) (𝓝[Ioo (smoothingUInf κ α) 1] 1)
            (𝓝 (smoothingOmega κ b α 1)) := by
        rw [smoothingOmega_one]
        refine (hraw.mono_left (nhdsWithin_mono _ hsub)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (smoothingOmega_of_ne_one κ b α hy.2.ne).symm
      exact hcongr
    · exact tendsto_pure_nhds _ _
  · have hx_Ioo : x ∈ Ioo (smoothingUInf κ α) 1 := ⟨hx.1, hx_lt⟩
    have hpgf_cont : ContinuousAt (TauCeti.Probability.pgf id κ) x :=
      (continuousOn_pgf_Icc κ).continuousAt
        (Icc_mem_nhds (by linarith [hu.1, hx.1]) hx_lt)
    have hden1 : α * TauCeti.Probability.pgf id κ x - x + 1 - α ≠ 0 :=
      (pgf_affine_sub_neg_of_mem_Ioo hN1 hα_Icc hαb' hx_Ioo).ne
    have hden2 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
    have hraw_cont :
        ContinuousAt
          (fun y : ℝ ↦
            (α * b - 1) / (α * TauCeti.Probability.pgf id κ y - y + 1 - α) + 1 / (1 - y)) x :=
      ((continuousAt_const.div
        ((((continuousAt_const.mul hpgf_cont).sub continuousAt_id).add continuousAt_const).sub
          continuousAt_const) hden1)).add
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hden2)
    have hcongr :
        smoothingOmega κ b α =ᶠ[𝓝 x]
          fun y : ℝ ↦
            (α * b - 1) / (α * TauCeti.Probability.pgf id κ y - y + 1 - α) + 1 / (1 - y) := by
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      exact smoothingOmega_of_ne_one κ b α hy.ne
    exact (hraw_cont.congr_of_eventuallyEq hcongr).continuousWithinAt

/-- Interval integrability of `smoothingOmega κ b α` on `1..x` for every
`x ∈ (smoothingUInf κ α, 1]`. -/
theorem intervalIntegrable_smoothingOmega {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α x : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioc (smoothingUInf κ α) 1) :
    IntervalIntegrable (smoothingOmega κ b α) volume 1 x := by
  have hcont := continuousOn_smoothingOmega hN2 hb_eq hb1 hαb hα1
  have hsub : [[1, x]] ⊆ Ioc (smoothingUInf κ α) 1 := by
    rw [uIcc_of_ge hx.2]
    exact fun y hy ↦ ⟨hx.1.trans_le hy.1, hy.2⟩
  exact (hcont.mono hsub).intervalIntegrable

/-- Exponential integrating factor `Ω(x) = exp (∫ τ in 1..x, ω(τ))`. -/
def smoothingCapOmega (κ : Measure ℕ) (b α x : ℝ) : ℝ :=
  Real.exp (∫ τ in (1 : ℝ)..x, smoothingOmega κ b α τ)

/-- Defining formula for `smoothingCapOmega`. -/
theorem smoothingCapOmega_def (κ : Measure ℕ) (b α x : ℝ) :
    smoothingCapOmega κ b α x = Real.exp (∫ τ in (1 : ℝ)..x, smoothingOmega κ b α τ) :=
  (rfl)

/-- Normalization `Ω(1) = 1`. -/
@[simp, grind =]
theorem smoothingCapOmega_one (κ : Measure ℕ) (b α : ℝ) :
    smoothingCapOmega κ b α 1 = 1 := by
  simp [smoothingCapOmega_def]

/-- Positivity of `smoothingCapOmega`. -/
theorem smoothingCapOmega_pos (κ : Measure ℕ) (b α x : ℝ) :
    0 < smoothingCapOmega κ b α x := by
  rw [smoothingCapOmega_def]
  exact Real.exp_pos _

/-- Derivative `Ω'(x) = ω(x) * Ω(x)` on `(smoothingUInf κ α, 1)`. -/
theorem hasDerivAt_smoothingCapOmega {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α x : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioo (smoothingUInf κ α) 1) :
    HasDerivAt (smoothingCapOmega κ b α)
      (smoothingOmega κ b α x * smoothingCapOmega κ b α x) x := by
  have hint := intervalIntegrable_smoothingOmega hN2 hb_eq hb1 hαb hα1 (Ioo_subset_Ioc_self hx)
  have hcont := continuousOn_smoothingOmega hN2 hb_eq hb1 hαb hα1
  have hnhds : Ioc (smoothingUInf κ α) 1 ∈ 𝓝 x :=
    mem_nhds_iff.mpr ⟨Ioo (smoothingUInf κ α) 1, Ioo_subset_Ioc_self, isOpen_Ioo, hx⟩
  have hcx : ContinuousAt (smoothingOmega κ b α) x := hcont.continuousAt hnhds
  have hmeas : StronglyMeasurableAtFilter (smoothingOmega κ b α) (𝓝 x) :=
    (hcont.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
  have hF : HasDerivAt (fun y : ℝ ↦ ∫ τ in (1 : ℝ)..y, smoothingOmega κ b α τ)
      (smoothingOmega κ b α x) x :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcx
  have hexp := hF.exp
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
    (smoothingCapOmega_def _ _ _ _).symm)).congr_deriv ?_
  rw [← smoothingCapOmega_def, mul_comm]

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x :=
  ((hasDerivAt_id x).neg.const_add 1).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (sub_eq_add_neg 1 y).symm)

/-- Derivative of `x ↦ (1 - x) * Ω(x)` on `(smoothingUInf κ α, 1)`:
`((α * b - 1) * (1 - x) / (α * φ(x) - x + 1 - α)) * Ω(x)`. -/
theorem hasDerivAt_one_sub_mul_smoothingCapOmega {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α x : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioo (smoothingUInf κ α) 1) :
    HasDerivAt (fun y : ℝ ↦ (1 - y) * smoothingCapOmega κ b α y)
      (((α * b - 1) * (1 - x) / (α * TauCeti.Probability.pgf id κ x - x + 1 - α)) *
        smoothingCapOmega κ b α x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := hasDerivAt_one_sub x
  have h2 := hasDerivAt_smoothingCapOmega hN2 hb_eq hb1 hαb hα1 hx
  refine (h1.mul h2).congr_deriv ?_
  rw [smoothingOmega_of_ne_one κ b α hx.2.ne]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  field_simp [h1x]
  ring

/-- The derivative of `x ↦ (1 - x) * Ω(x)` is strictly negative on `(smoothingUInf κ α, 1)`. -/
theorem deriv_one_sub_mul_smoothingCapOmega_neg {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α x : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hx : x ∈ Ioo (smoothingUInf κ α) 1) :
    deriv (fun y : ℝ ↦ (1 - y) * smoothingCapOmega κ b α y) x < 0 := by
  obtain ⟨hN1, _, _, hα_Icc, hαb', _, hab1⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  rw [(hasDerivAt_one_sub_mul_smoothingCapOmega hN2 hb_eq hb1 hαb hα1 hx).deriv]
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hneg := pgf_affine_sub_neg_of_mem_Ioo hN1 hα_Icc hαb' hx
  have hOm := smoothingCapOmega_pos κ b α x
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (mul_pos hab1 h1x) hneg) hOm

private lemma hasDerivWithinAt_smoothingCapOmega_one {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    HasDerivWithinAt (smoothingCapOmega κ b α) (smoothingOmega κ b α 1) (Iic 1) 1 := by
  obtain ⟨hN1, _, _, hα_Icc, hαb', _, _⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  have hu := smoothingUInf_mem_Ico hN1 hα_Icc hαb'
  have hcont := continuousOn_smoothingOmega hN2 hb_eq hb1 hαb hα1
  have hIoc_nhds : Ioc (smoothingUInf κ α) 1 ∈ 𝓝[Iic 1] 1 := by
    rw [← Set.Ioi_inter_Iic]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.2)) self_mem_nhdsWithin
  have hcont_at : ContinuousWithinAt (smoothingOmega κ b α) (Iic 1) 1 :=
    (hcont 1 ⟨hu.2, le_rfl⟩).mono_of_mem_nhdsWithin hIoc_nhds
  have hmeas : StronglyMeasurableAtFilter (smoothingOmega κ b α) (𝓝[Iic 1] 1) :=
    ⟨Ioc (smoothingUInf κ α) 1, hIoc_nhds, hcont.aestronglyMeasurable measurableSet_Ioc⟩
  have hF :
      HasDerivWithinAt (fun x : ℝ ↦ ∫ τ in (1 : ℝ)..x, smoothingOmega κ b α τ)
        (smoothingOmega κ b α 1) (Iic 1) 1 :=
    intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hmeas hcont_at
  have hexp := hF.exp
  refine (hexp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
    (smoothingCapOmega_def _ _ _ _).symm) (smoothingCapOmega_def _ _ _ _).symm).congr_deriv ?_
  simp

/-- Left-hand derivative at `x = 1` of `x ↦ (1 - x) * Ω(x)` within `(-∞, 1]`, equal to `-1`. -/
theorem hasDerivWithinAt_one_sub_mul_smoothingCapOmega_one {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    HasDerivWithinAt (fun x : ℝ ↦ (1 - x) * smoothingCapOmega κ b α x) (-1) (Iic 1) 1 := by
  have hOm := hasDerivWithinAt_smoothingCapOmega_one hN2 hb_eq hb1 hαb hα1
  have h1 : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Iic 1) 1 :=
    (hasDerivAt_one_sub 1).hasDerivWithinAt
  refine (h1.mul hOm).congr_deriv ?_
  rw [smoothingCapOmega_one]
  ring

/-- Strict antitonicity of `x ↦ (1 - x) * smoothingCapOmega κ b α x` on
`(smoothingUInf κ α, 1]`. -/
theorem strictAntiOn_one_sub_mul_smoothingCapOmega {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    StrictAntiOn (fun x : ℝ ↦ (1 - x) * smoothingCapOmega κ b α x)
      (Ioc (smoothingUInf κ α) 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (1 - x) * smoothingCapOmega κ b α x)
      (Ioc (smoothingUInf κ α) 1) := by
    intro x hx
    rcases hx.2.eq_or_lt with rfl | hx_lt
    · exact (hasDerivWithinAt_one_sub_mul_smoothingCapOmega_one hN2 hb_eq hb1 hαb
        hα1).continuousWithinAt.mono Ioc_subset_Iic_self
    · exact (hasDerivAt_one_sub_mul_smoothingCapOmega hN2 hb_eq hb1 hαb hα1
        ⟨hx.1, hx_lt⟩).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) hcont fun x hx ↦ ?_
  rw [interior_Ioc] at hx
  exact deriv_one_sub_mul_smoothingCapOmega_neg hN2 hb_eq hb1 hαb hα1 hx

private lemma intervalIntegrable_one_div_one_sub {x x₀ : ℝ} (hxx₀ : x ≤ x₀) (hx₀ : x₀ < 1) :
    IntervalIntegrable (fun τ : ℝ ↦ 1 / (1 - τ)) volume x x₀ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hxx₀]
  intro τ hτ
  have hne : 1 - τ ≠ 0 := by linarith [hτ.2, hx₀]
  exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) hne).continuousWithinAt

private lemma intervalIntegral_one_div_one_sub {x x₀ : ℝ} (hxx₀ : x ≤ x₀) (hx₀ : x₀ < 1) :
    ∫ τ in x..x₀, 1 / (1 - τ) = Real.log ((1 - x) / (1 - x₀)) := by
  have hd : ∀ τ ∈ [[x, x₀]], HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 / (1 - τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le hxx₀] at hτ
    have h1τ : 1 - τ ≠ 0 := by linarith [hτ.2, hx₀]
    refine ((Real.hasDerivAt_log h1τ).comp τ (hasDerivAt_one_sub τ)).neg.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_one_div_one_sub hxx₀ hx₀),
    Real.log_div (sub_pos.mpr (hxx₀.trans_lt hx₀)).ne' (sub_pos.mpr hx₀).ne']
  ring

private lemma intervalIntegrable_const_div_sub {c u_inf x x₀ : ℝ}
    (hu : u_inf < x) (hxx₀ : x ≤ x₀) :
    IntervalIntegrable (fun τ : ℝ ↦ c / (τ - u_inf)) volume x x₀ := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hxx₀]
  intro τ hτ
  have hne : τ - u_inf ≠ 0 := by linarith [hu, hτ.1]
  exact (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne).continuousWithinAt

private lemma intervalIntegral_const_div_sub {c u_inf x x₀ : ℝ}
    (hu : u_inf < x) (hxx₀ : x ≤ x₀) :
    ∫ τ in x..x₀, c / (τ - u_inf) = c * Real.log ((x₀ - u_inf) / (x - u_inf)) := by
  have hd : ∀ τ ∈ [[x, x₀]],
      HasDerivAt (fun s : ℝ ↦ c * Real.log (s - u_inf)) (c / (τ - u_inf)) τ := by
    intro τ hτ
    rw [uIcc_of_le hxx₀] at hτ
    have hne : τ - u_inf ≠ 0 := by linarith [hu, hτ.1]
    have hlin : HasDerivAt (fun s : ℝ ↦ s - u_inf) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const u_inf
    refine (((Real.hasDerivAt_log hne).comp τ hlin).const_mul c).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const_div_sub hu hxx₀),
    Real.log_div (sub_pos.mpr (hu.trans_le hxx₀)).ne' (sub_pos.mpr hu).ne']
  ring

/-- Divergence `(1 - x) * Ω(x) → +∞` as `x → (smoothingUInf κ α)⁺`. -/
theorem tendsto_one_sub_mul_smoothingCapOmega_nhdsGT {κ : Measure ℕ} [IsProbabilityMeasure κ]
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ) {b α : ℝ}
    (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1) :
    Tendsto (fun x : ℝ ↦ (1 - x) * smoothingCapOmega κ b α x) (𝓝[>] (smoothingUInf κ α))
      atTop := by
  obtain ⟨hN1, _, hα0, hα_Icc, hαb', hb1', hab1⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  let u_inf := smoothingUInf κ α
  have hu := smoothingUInf_mem_Ico hN1 hα_Icc hαb'
  let x₀ : ℝ := (u_inf + 1) / 2
  have hx₀_Ioo : x₀ ∈ Ioo u_inf 1 :=
    ⟨by dsimp [x₀]; linarith [hu.2], by dsimp [x₀]; linarith [hu.2]⟩
  have hc₀_pos : 0 < (1 - x₀) * smoothingCapOmega κ b α x₀ :=
    mul_pos (sub_pos.mpr hx₀_Ioo.2) (smoothingCapOmega_pos κ b α x₀)
  have hω_int₀ : IntervalIntegrable (smoothingOmega κ b α) volume 1 x₀ :=
    intervalIntegrable_smoothingOmega hN2 hb_eq hb1 hαb hα1 (Ioo_subset_Ioc_self hx₀_Ioo)
  have hlog_div : ∀ x ∈ Ioo u_inf x₀,
      (1 - x) * smoothingCapOmega κ b α x =
        ((1 - x₀) * smoothingCapOmega κ b α x₀) *
          Real.exp (∫ τ in x..x₀, (1 / (1 - τ) - smoothingOmega κ b α τ)) := by
    intro x hx
    have h1x_pos : 0 < 1 - x := sub_pos.mpr (hx.2.trans hx₀_Ioo.2)
    have h1x₀_pos : 0 < 1 - x₀ := sub_pos.mpr hx₀_Ioo.2
    have hinv_int := intervalIntegrable_one_div_one_sub hx.2.le hx₀_Ioo.2
    have hω_intx := intervalIntegrable_smoothingOmega hN2 hb_eq hb1 hαb hα1
      ⟨hx.1, (hx.2.trans hx₀_Ioo.2).le⟩
    have hω_intxx₀ : IntervalIntegrable (smoothingOmega κ b α) volume x x₀ :=
      hω_intx.symm.trans hω_int₀
    have hsplit : ∫ τ in (1 : ℝ)..x, smoothingOmega κ b α τ =
        (∫ τ in (1 : ℝ)..x₀, smoothingOmega κ b α τ) -
          ∫ τ in x..x₀, smoothingOmega κ b α τ := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals hω_intx hω_intxx₀
      linarith
    rw [intervalIntegral.integral_sub hinv_int hω_intxx₀,
      intervalIntegral_one_div_one_sub hx.2.le hx₀_Ioo.2, Real.exp_sub,
      Real.exp_log (div_pos h1x_pos h1x₀_pos), smoothingCapOmega_def, smoothingCapOmega_def, hsplit,
      Real.exp_sub]
    field_simp [h1x₀_pos.ne', (Real.exp_pos _).ne']
  have hlower :
      Tendsto (fun x : ℝ ↦ (α * b - 1) * Real.log ((x₀ - u_inf) / (x - u_inf)))
        (𝓝[>] u_inf) atTop := by
    have hsub : Tendsto (fun x : ℝ ↦ x - u_inf) (𝓝[>] u_inf) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_sub_right u_inf).tendsto u_inf).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with x (hx : u_inf < x); exact sub_pos.mpr hx⟩
    have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log (x - u_inf)) (𝓝[>] u_inf) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsub
    have hneg_top : Tendsto (fun x : ℝ ↦ Real.log (x₀ - u_inf) - Real.log (x - u_inf))
        (𝓝[>] u_inf) atTop :=
      ((tendsto_const_nhds (x := Real.log (x₀ - u_inf))).add_atTop
        (tendsto_neg_atBot_atTop.comp hlog_bot)).congr fun _ ↦ by
          dsimp only [Function.comp_apply]; ring
    refine (hneg_top.const_mul_atTop hab1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : u_inf < x)
    rw [Real.log_div (sub_pos.mpr hx₀_Ioo.1).ne' (sub_pos.mpr hx).ne']
  refine tendsto_atTop_mono' (𝓝[>] u_inf) ?_
    ((Real.tendsto_exp_atTop.comp hlower).const_mul_atTop hc₀_pos)
  filter_upwards [Ioo_mem_nhdsGT hx₀_Ioo.1] with x hx
  rw [hlog_div x hx]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc₀_pos.le
  have h1_int := intervalIntegrable_const_div_sub (c := α * b - 1) hx.1 hx.2.le
  have h2_int : IntervalIntegrable (fun τ : ℝ ↦ 1 / (1 - τ) - smoothingOmega κ b α τ)
      volume x x₀ := by
    have hω_intx := intervalIntegrable_smoothingOmega hN2 hb_eq hb1 hαb hα1
      ⟨hx.1, (hx.2.trans hx₀_Ioo.2).le⟩
    exact (intervalIntegrable_one_div_one_sub hx.2.le hx₀_Ioo.2).sub (hω_intx.symm.trans hω_int₀)
  dsimp only
  rw [← intervalIntegral_const_div_sub (c := α * b - 1) hx.1 hx.2.le]
  refine intervalIntegral.integral_mono_on hx.2.le h1_int h2_int fun τ hτ ↦ ?_
  have hτ_Ioo : τ ∈ Ioo u_inf 1 := ⟨hx.1.trans_le hτ.1, hτ.2.trans_lt hx₀_Ioo.2⟩
  rw [smoothingOmega_of_ne_one κ b α hτ_Ioo.2.ne,
    show 1 / (1 - τ) - ((α * b - 1) / (α * TauCeti.Probability.pgf id κ τ - τ + 1 - α) +
      1 / (1 - τ)) = -(α * b - 1) / (α * TauCeti.Probability.pgf id κ τ - τ + 1 - α) by ring]
  have hden_neg : α * TauCeti.Probability.pgf id κ τ - τ + 1 - α < 0 :=
    pgf_affine_sub_neg_of_mem_Ioo hN1 hα_Icc hαb' hτ_Ioo
  have hmono : TauCeti.Probability.pgf id κ u_inf ≤ TauCeti.Probability.pgf id κ τ :=
    (strictMonoOn_pgf_Icc hN1 hb1').monotoneOn (Ico_subset_Icc_self hu)
      (Ioo_subset_Icc_self ⟨hu.1.trans_lt hτ_Ioo.1, hτ_Ioo.2⟩) hτ_Ioo.1.le
  have hroot := pgf_affine_sub_smoothingUInf hN1 hα_Icc hαb'
  have hbd : -(τ - u_inf) ≤ α * TauCeti.Probability.pgf id κ τ - τ + 1 - α := by
    have hmul : α * TauCeti.Probability.pgf id κ u_inf ≤ α * TauCeti.Probability.pgf id κ τ :=
      mul_le_mul_of_nonneg_left hmono hα0.le
    change -(τ - u_inf) ≤ _
    linarith
  have hneg_pos : 0 < -(α * TauCeti.Probability.pgf id κ τ - τ + 1 - α) := neg_pos.mpr hden_neg
  have hneg_le : -(α * TauCeti.Probability.pgf id κ τ - τ + 1 - α) ≤ τ - u_inf := by linarith
  have heq_neg :
      -(α * b - 1) / (α * TauCeti.Probability.pgf id κ τ - τ + 1 - α) =
        (α * b - 1) / (-(α * TauCeti.Probability.pgf id κ τ - τ + 1 - α)) := by
    field_simp [hden_neg.ne, hneg_pos.ne']
  rw [heq_neg]
  exact div_le_div_of_nonneg_left hab1.le hneg_pos hneg_le

end OmegaAndCapOmega

/-! ### 3. Separated ODE, implicit formula `b(1 - u)Ω(u) = t`, and uniqueness -/

section ImplicitAndUniqueness

private lemma betaPower_probParams {b α γ : ℝ} (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hγ : γ = 1 - 1 / (α * b - 1)) :
    0 < b ∧ 0 < α ∧ 0 < α * b - 1 ∧ γ < 1 ∧
      IsProbabilityMeasure (betaPowerWeightMeasure b α γ) := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hα0 : 0 < α := (div_pos one_pos hb0).trans hαb
  have hab1 : 0 < α * b - 1 := sub_pos.mpr ((div_lt_iff₀ hb0).mp hαb)
  have hγ_lt : γ < 1 := by rw [hγ]; linarith [div_pos one_pos hab1]
  exact ⟨hb0, hα0, hab1, hγ_lt, isProbabilityMeasure_betaPowerWeightMeasure hb0 hα0 hα1 hγ_lt⟩

private lemma smoothingAuxU_lt_one_of_pos {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iio 0) = 0) (hν_int : Integrable id ν) (hν_mean : ∫ y, y ∂ν = 1)
    {b α γ t : ℝ} (hb1 : 1 < b) (hαb : 1 / b < α) (hα1 : α ≤ 1)
    (hγ : γ = 1 - 1 / (α * b - 1)) (ht : 0 < t) :
    smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t < 1 := by
  obtain ⟨hb, hα0, _, hγ_lt, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  let μ := betaPowerWeightMeasure b α γ
  have hμ_Iio : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  have hμ_int : Integrable id μ := integrable_id_betaPowerWeightMeasure hb hα0 hα1 hγ_lt
  have hμ_mean : ∫ x, x ∂μ = 1 :=
    integral_id_betaPowerWeightMeasure_eq_one_of_gamma_eq hb1 hαb hα1 hγ
  have hle : smoothingAuxU μ b ν t ≤ 1 :=
    (smoothingAuxU_mem_Icc hb hμ_Iio hν ht.le).2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp
    (hasDerivWithinAt_Ioi_iff_Ici.mpr
      (hasDerivWithinAt_smoothingAuxU_zero hb hμ_Iio hν hμ_int hμ_mean hν_int hν_mean))
  rw [Set.sdiff_singleton_eq_self self_notMem_Ioi] at hd0
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (smoothingAuxU μ b ν) 0 s = 0 := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have hanti := antitoneOn_smoothingAuxU hb hμ_Iio hν
    have hs1 : smoothingAuxU μ b ν s ≤ 1 := (smoothingAuxU_mem_Icc hb hμ_Iio hν hs.1.le).2
    have hs2 : 1 ≤ smoothingAuxU μ b ν s := by
      rw [← heq]
      exact hanti hs.1.le ht.le hs.2.le
    rw [slope_def_field, smoothingAuxU_zero, sub_zero, le_antisymm hs1 hs2, sub_self, zero_div]
  have hlim0 : Tendsto (slope (smoothingAuxU μ b ν) 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hlim_eq : (-1 : ℝ) / b = 0 := tendsto_nhds_unique hd0 hlim0
  linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hb]

private lemma smoothingUInf_le_smoothingAuxU {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hν_mean : ∫ y, y ∂ν = 1) (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 ≤ t) :
    smoothingUInf κ α ≤ smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t := by
  have hN1 : Integrable (fun n : ℕ ↦ (n : ℝ)) κ := integrable_natCast_of_integrable_sq hN2
  obtain ⟨hb0, hα0, _, hγ_lt, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  let μ := betaPowerWeightMeasure b α γ
  have hμ_Iio : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  have hμ_compl : μ.real ({0}ᶜ) = α := betaPowerWeightMeasure_real_compl_zero hb0 hα0 hα1 hγ_lt
  have hαb_μ : 1 < μ.real ({0}ᶜ) * ∫ n : ℕ, (n : ℝ) ∂κ := by
    rw [hμ_compl, ← hb_eq]
    exact sub_pos.mp (sub_pos.mpr ((div_lt_iff₀ hb0).mp hαb))
  have hβ := measureReal_zero_eq_smoothingZeroAtom hN1 hb0 hμ_Iio hν hν_mean hαb_μ hfix
  rw [hμ_compl] at hβ
  have hlim := tendsto_smoothingAuxU_atTop hb0 hμ_Iio hν
  rw [hμ_compl, hβ, ← smoothingUInf_def] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  exact antitoneOn_smoothingAuxU hb0 hμ_Iio hν ht (ht.trans hs) hs

private lemma mul_one_sub_smoothingCapOmega_eq_of_forall_mem_Ioo {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ T : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν)
    (hT : 0 < T) (hmem : ∀ t ∈ Ioo 0 T,
      smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t ∈ Ioo (smoothingUInf κ α) 1) :
    ∀ t ∈ Ioo 0 T,
      (1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) *
        smoothingCapOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) = t / b := by
  obtain ⟨hN1, hb0, hα0, hα_Icc, hαb', _, hab1⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  have hγ_lt : γ < 1 := by rw [hγ]; linarith [div_pos one_pos hab1]
  let μ := betaPowerWeightMeasure b α γ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_betaPowerWeightMeasure hb0 hα0 hα1 hγ_lt
  have hμ_Iio : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  have hμ_int : Integrable id μ := integrable_id_betaPowerWeightMeasure hb0 hα0 hα1 hγ_lt
  have hμ_mean : ∫ x, x ∂μ = 1 :=
    integral_id_betaPowerWeightMeasure_eq_one_of_gamma_eq hb1 hαb hα1 hγ
  let u : ℝ → ℝ := smoothingAuxU μ b ν
  let ψ : ℝ → ℝ := fun x ↦ (1 - x) * smoothingCapOmega κ b α x
  let F : ℝ → ℝ := fun t ↦ ψ (u t) / t
  have hF_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt F 0 t := fun t ht ↦ by
    have hut : u t ∈ Ioo (smoothingUInf κ α) 1 := hmem t ht
    have hu_deriv := hasDerivAt_smoothingAuxU_ode hν hb1 hαb hα1 hγ hfix ht.1
    have hψ_deriv := hasDerivAt_one_sub_mul_smoothingCapOmega hN2 hb_eq hb1 hαb hα1 hut
    have hcomp := (hψ_deriv.comp t hu_deriv).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    have hden_neg : α * TauCeti.Probability.pgf id κ (u t) - u t + 1 - α < 0 :=
      pgf_affine_sub_neg_of_mem_Ioo hN1 hα_Icc hαb' hut
    have hcomp_eq :
        ((α * b - 1) * (1 - u t) /
              (α * TauCeti.Probability.pgf id κ (u t) - u t + 1 - α) *
            smoothingCapOmega κ b α (u t)) *
          ((α * TauCeti.Probability.pgf id κ (u t) - u t + 1 - α) /
            (t * (α * b - 1))) =
          ψ (u t) / t := by
      dsimp only [ψ]
      field_simp [ht.1.ne', hab1.ne', hden_neg.ne]
    have hquot :=
      ((hcomp.congr_deriv hcomp_eq).div (hasDerivAt_id t) ht.1.ne').congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    refine hquot.congr_deriv ?_
    dsimp only [ψ]
    simp only [id_eq, Function.comp_apply]
    field_simp [ht.1.ne']
    ring
  have hF_const : ∀ t₁ ∈ Ioo 0 T, ∀ t₂ ∈ Ioo 0 T, F t₁ = F t₂ := fun t₁ ht₁ t₂ ht₂ ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hF_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hF_deriv t ht).deriv) ht₁ ht₂
  have hslope_u : Tendsto (fun t : ℝ ↦ (1 - u t) / t) (𝓝[>] 0) (𝓝 (1 / b)) := by
    have hd0 := hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_Ioi_iff_Ici.mpr
        (hasDerivWithinAt_smoothingAuxU_zero hb0 hμ_Iio hν hμ_int hμ_mean hint hmean))
    rw [Set.sdiff_singleton_eq_self self_notMem_Ioi] at hd0
    have hneg := hd0.neg
    rw [show -((-1 : ℝ) / b) = 1 / b by ring] at hneg
    refine hneg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    rw [slope_def_field, smoothingAuxU_zero, sub_zero]
    dsimp only [u]
    ring
  have hOm_cont : ContinuousWithinAt (smoothingCapOmega κ b α) (Iic 1) 1 :=
    (hasDerivWithinAt_smoothingCapOmega_one hN2 hb_eq hb1 hαb hα1).continuousWithinAt
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝[≤] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc0 := (continuousOn_smoothingAuxU hb0 hμ_Iio hν 0 (le_refl 0)).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      simpa only [smoothingAuxU_zero] using hc0
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact (smoothingAuxU_mem_Icc hb0 hμ_Iio hν ht.le).2
  have hOm_tend : Tendsto (fun t : ℝ ↦ smoothingCapOmega κ b α (u t)) (𝓝[>] 0) (𝓝 1) := by
    have hc := hOm_cont.tendsto.comp hu_tend
    rw [smoothingCapOmega_one] at hc
    exact hc.congr fun _ ↦ rfl
  have hF_tend : Tendsto F (𝓝[>] 0) (𝓝 (1 / b)) := by
    have hmul := hslope_u.mul hOm_tend
    rw [mul_one] at hmul
    exact hmul.congr fun t ↦ by dsimp [F, ψ]; ring
  intro t ht
  have hF_eq : F t = 1 / b := by
    have hconst_tend : Tendsto F (𝓝[>] 0) (𝓝 (F t)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hT] with s hs
      exact (hF_const s hs t ht).symm
    exact tendsto_nhds_unique hconst_tend hF_tend
  have hFt : ψ (u t) = t * F t := by
    dsimp only [F]
    field_simp [ht.1.ne']
  dsimp only [ψ] at hFt
  rw [hFt, hF_eq]
  ring

/-- For every `t > 0`, `smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t` lies strictly inside
`(smoothingUInf κ α, 1)`. -/
theorem smoothingAuxU_mem_Ioo_of_pos {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 < t) :
    smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t ∈ Ioo (smoothingUInf κ α) 1 := by
  have hlt1 : smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t < 1 :=
    smoothingAuxU_lt_one_of_pos hν hint hmean hb1 hαb hα1 hγ ht
  have hge := smoothingUInf_le_smoothingAuxU hν hmean hN2 hb_eq hb1 hαb hα1 hγ hfix ht.le
  refine ⟨lt_of_le_of_ne hge fun heq ↦ ?_, hlt1⟩
  obtain ⟨hN1, hb0, _, hα_Icc, hαb', _, _⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  obtain ⟨_, _, _, _, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  let μ := betaPowerWeightMeasure b α γ
  have hμ_Iio : μ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  let u : ℝ → ℝ := smoothingAuxU μ b ν
  let E : Set ℝ := {s : ℝ | 0 < s ∧ u s = smoothingUInf κ α}
  have htE : t ∈ E := ⟨ht, heq.symm⟩
  have hE_ne : E.Nonempty := ⟨t, htE⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ hs ↦ hs.1.le⟩
  let T₀ : ℝ := sInf E
  have hu_inf := smoothingUInf_mem_Ico hN1 hα_Icc hαb'
  have hcont_u : ContinuousOn u (Ici 0) := continuousOn_smoothingAuxU hb0 hμ_Iio hν
  have hu0 : u 0 = 1 := smoothingAuxU_zero _ _ _
  have hT₀_pos : 0 < T₀ := by
    have hcont0 : ContinuousWithinAt u (Ici 0) 0 := hcont_u 0 (le_refl 0)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp hcont0 (1 - smoothingUInf κ α) (sub_pos.mpr hu_inf.2)
    have hlow : ∀ s ∈ E, δ / 2 ≤ s := fun s hs ↦ by
      by_contra hlt
      push Not at hlt
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
        linarith
      have hdist := hδ hs.1.le hs_dist
      rw [hu0, hs.2, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_inf.2)] at hdist
      linarith
    exact lt_of_lt_of_le (half_pos hδ_pos) (le_csInf hE_ne hlow)
  have hmem_Ioo : ∀ s ∈ Ioo 0 T₀, u s ∈ Ioo (smoothingUInf κ α) 1 := fun s hs ↦ by
    have hs_lt1 : u s < 1 := smoothingAuxU_lt_one_of_pos hν hint hmean hb1 hαb hα1 hγ hs.1
    have hs_ge : smoothingUInf κ α ≤ u s :=
      smoothingUInf_le_smoothingAuxU hν hmean hN2 hb_eq hb1 hαb hα1 hγ hfix hs.1.le
    refine ⟨lt_of_le_of_ne hs_ge fun hseq ↦ ?_, hs_lt1⟩
    have hsE : s ∈ E := ⟨hs.1, hseq.symm⟩
    exact (csInf_le hE_bdd hsE).not_gt hs.2
  have hT₀_eq : u T₀ = smoothingUInf κ α := by
    have hcontT₀ : ContinuousAt u T₀ := hcont_u.continuousAt (Ici_mem_nhds hT₀_pos)
    have hseq : ∀ n : ℕ, ∃ s ∈ E, s < T₀ + 1 / ((n : ℝ) + 1) := fun n ↦
      exists_lt_of_csInf_lt hE_ne (by linarith [one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1)])
    choose s hsE hslt using hseq
    have hs_tend : Tendsto s atTop (𝓝 T₀) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by
          simpa using tendsto_const_nhds.add
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun n ↦ csInf_le hE_bdd (hsE n)) (fun n ↦ (hslt n).le)
    have hu_tend : Tendsto (fun n : ℕ ↦ u (s n)) atTop (𝓝 (u T₀)) := hcontT₀.tendsto.comp hs_tend
    have hu_const : (fun n : ℕ ↦ u (s n)) = fun _ ↦ smoothingUInf κ α := by
      ext n; exact (hsE n).2
    rw [hu_const] at hu_tend
    exact tendsto_nhds_unique hu_tend tendsto_const_nhds
  have himp := mul_one_sub_smoothingCapOmega_eq_of_forall_mem_Ioo hν hint hmean hN2 hb_eq hb1 hαb
    hα1 hγ hfix hT₀_pos hmem_Ioo
  have hu_left : Tendsto u (𝓝[<] T₀) (𝓝[>] (smoothingUInf κ α)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hT₀_eq]
      exact (hcont_u.continuousAt (Ici_mem_nhds hT₀_pos)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hT₀_pos] with s hs
      exact (hmem_Ioo s hs).1
  have htop := (tendsto_one_sub_mul_smoothingCapOmega_nhdsGT hN2 hb_eq hb1 hαb hα1).comp hu_left
  have hfin : Tendsto (fun s : ℝ ↦ (1 - u s) * smoothingCapOmega κ b α (u s))
      (𝓝[<] T₀) (𝓝 (T₀ / b)) := by
    have hlin : Tendsto (fun s : ℝ ↦ s / b) (𝓝[<] T₀) (𝓝 (T₀ / b)) :=
      (tendsto_id.div_const b).mono_left nhdsWithin_le_nhds
    refine hlin.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT₀_pos] with s hs
    exact (himp s hs).symm
  exact not_tendsto_atTop_of_tendsto_nhds hfin htop

/-- Separated differential equation `(ω(u(t)) - 1 / (1 - u(t))) * u'(t) = 1 / t` for `t > 0`. -/
theorem mul_deriv_smoothingAuxU_separated {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 < t) :
    (smoothingOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) -
        1 / (1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t)) *
      deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t = 1 / t := by
  obtain ⟨hN1, _, _, hα_Icc, hαb', _, _⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  have hu := smoothingAuxU_mem_Ioo_of_pos hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix ht
  have hden := (pgf_affine_sub_neg_of_mem_Ioo hN1 hα_Icc hαb' hu).ne
  have hode := mul_deriv_smoothingAuxU_eq hν hb1 hαb hα1 hγ hfix ht
  rw [smoothingOmega_of_ne_one κ b α hu.2.ne, add_sub_cancel_right]
  calc ((α * b - 1) /
          (α * TauCeti.Probability.pgf id κ
              (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) -
            smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t + 1 - α)) *
        deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t
      = ((α * b - 1) * deriv (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν) t) /
          (α * TauCeti.Probability.pgf id κ
              (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) -
            smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t + 1 - α) := by ring
    _ = 1 / t := by rw [hode]; field_simp [ht.ne', hden]

/-- Global implicit equation `b * (1 - u(t)) * Ω(u(t)) = t` for every `t ≥ 0`. -/
theorem mul_one_sub_smoothingCapOmega_smoothingAuxU {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 ≤ t) :
    b * (1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) *
      smoothingCapOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) = t := by
  obtain ⟨hb0, _, _, _, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · have himp := mul_one_sub_smoothingCapOmega_eq_of_forall_mem_Ioo hν hint hmean hN2 hb_eq hb1
      hαb hα1 hγ hfix (by linarith : 0 < t + 1)
      (fun s hs ↦ smoothingAuxU_mem_Ioo_of_pos hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix hs.1)
      t ⟨ht_pos, by linarith⟩
    calc b * (1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) *
          smoothingCapOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t)
        = b * ((1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) *
            smoothingCapOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t)) := by
          ring
      _ = b * (t / b) := by rw [himp]
      _ = t := mul_div_cancel₀ t hb0.ne'

/-- Unique implicit characterization on `(smoothingUInf κ α, 1)` for `t > 0`. -/
theorem eq_smoothingAuxU_iff_implicit_Ioo {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t u : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 < t) :
    (u ∈ Ioo (smoothingUInf κ α) 1 ∧ b * (1 - u) * smoothingCapOmega κ b α u = t) ↔
      u = smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t := by
  have hb0 : 0 < b := zero_lt_one.trans hb1
  have hu_ref := smoothingAuxU_mem_Ioo_of_pos hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix ht
  have heq_ref :=
    mul_one_sub_smoothingCapOmega_smoothingAuxU hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix ht.le
  refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hanti := strictAntiOn_one_sub_mul_smoothingCapOmega hN2 hb_eq hb1 hαb hα1
    have hψ_eq :
        (1 - u) * smoothingCapOmega κ b α u =
          (1 - smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) *
            smoothingCapOmega κ b α (smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t) := by
      apply mul_left_cancel₀ hb0.ne'
      linarith
    exact hanti.injOn (Ioo_subset_Ioc_self hu) (Ioo_subset_Ioc_self hu_ref) hψ_eq
  · rw [hu]
    exact ⟨hu_ref, heq_ref⟩

/-- Unique implicit characterization on `(smoothingUInf κ α, 1]` for all `t ≥ 0`. -/
theorem eq_smoothingAuxU_iff_implicit_Ioc {κ : Measure ℕ} {ν : Measure ℝ}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ν] (hν : ν (Iio 0) = 0)
    (hint : Integrable id ν) (hmean : ∫ y, y ∂ν = 1)
    (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ t u : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    (hfix : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν = ν) (ht : 0 ≤ t) :
    (u ∈ Ioc (smoothingUInf κ α) 1 ∧ b * (1 - u) * smoothingCapOmega κ b α u = t) ↔
      u = smoothingAuxU (betaPowerWeightMeasure b α γ) b ν t := by
  obtain ⟨hN1, hb0, _, hα_Icc, hαb', _, _⟩ :=
    smoothingParams_aux hN2 hb_eq hb1 hαb hα1
  obtain ⟨_, _, _, _, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hu_inf := smoothingUInf_mem_Ico hN1 hα_Icc hαb'
    refine ⟨fun ⟨_, heq⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rw [smoothingAuxU_zero]
      have hOm : smoothingCapOmega κ b α u ≠ 0 := (smoothingCapOmega_pos κ b α u).ne'
      rcases mul_eq_zero.mp heq with h1 | h2
      · rcases mul_eq_zero.mp h1 with hb_z | h1u
        · exact absurd hb_z hb0.ne'
        · linarith
      · exact absurd h2 hOm
    · rw [hu, smoothingAuxU_zero]
      exact ⟨⟨hu_inf.2, le_rfl⟩, by simp⟩
  · refine ⟨fun ⟨hu, heq⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have hu1 : u ≠ 1 := by
        intro h1
        rw [h1, sub_self, mul_zero, zero_mul] at heq
        linarith
      exact (eq_smoothingAuxU_iff_implicit_Ioo hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix
        ht_pos).mp ⟨⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩, heq⟩
    · have hmem := (eq_smoothingAuxU_iff_implicit_Ioo hν hint hmean hN2 hb_eq hb1 hαb hα1 hγ hfix
        ht_pos).mpr hu
      exact ⟨Ioo_subset_Ioc_self hmem.1, hmem.2⟩

/-- Uniqueness of unit-mean fixed points on `[0, ∞)` for the beta-power smoothing
transformation. -/
theorem unique_unitMean_smoothingFixedPoint_betaPower {κ : Measure ℕ}
    [IsProbabilityMeasure κ] (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hν₁ : ν₁ (Iio 0) = 0) (hν₂ : ν₂ (Iio 0) = 0)
    (hint₁ : Integrable id ν₁) (hint₂ : Integrable id ν₂)
    (hmean₁ : ∫ y, y ∂ν₁ = 1) (hmean₂ : ∫ y, y ∂ν₂ = 1)
    (hfix₁ : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν₁ = ν₁)
    (hfix₂ : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν₂ = ν₂) :
    ν₁ = ν₂ := by
  obtain ⟨hb0, _, _, _, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  have hμ_Iio : betaPowerWeightMeasure b α γ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  refine eq_of_nonnegLaplace_eq hν₁ hν₂ fun t ht ↦ ?_
  have hl1 := (smoothingTransform_eq_self_iff_nonnegLaplace hb0 hμ_Iio hν₁).mp hfix₁ t ht
  have hl2 := (smoothingTransform_eq_self_iff_nonnegLaplace hb0 hμ_Iio hν₂).mp hfix₂ t ht
  have hu2 := (eq_smoothingAuxU_iff_implicit_Ioc hν₂ hint₂ hmean₂ hN2 hb_eq hb1 hαb hα1 hγ
    hfix₂ ht).mpr rfl
  have hu_eq : smoothingAuxU (betaPowerWeightMeasure b α γ) b ν₂ t =
      smoothingAuxU (betaPowerWeightMeasure b α γ) b ν₁ t :=
    (eq_smoothingAuxU_iff_implicit_Ioc hν₁ hint₁ hmean₁ hN2 hb_eq hb1 hαb hα1 hγ
      hfix₁ ht).mp hu2
  rw [hl1, hl2, hu_eq]

/-- Verification recipe for explicit beta-power fixed points: if a candidate transform `u_cand`
solves the implicit equation `b * (1 - u_cand t) * Ω(u_cand t) = t` on `(u_∞, 1)` for `t > 0`
with `u_cand 0 = 1`, and a candidate law `ν_cand` on `[0, ∞)` has Laplace transform `φ ∘ u_cand`,
then `u_cand` coincides with `smoothingAuxU` of any unit-mean fixed point `ν_ref`, `ν_cand = ν_ref`,
and `ν_cand` is itself a fixed point. -/
theorem eq_of_betaPower_laplace_recipe {κ : Measure ℕ}
    [IsProbabilityMeasure κ] (hN2 : Integrable (fun n : ℕ ↦ (n : ℝ) ^ 2) κ)
    {b α γ : ℝ} (hb_eq : b = ∫ n : ℕ, (n : ℝ) ∂κ) (hb1 : 1 < b) (hαb : 1 / b < α)
    (hα1 : α ≤ 1) (hγ : γ = 1 - 1 / (α * b - 1))
    {ν_ref : Measure ℝ} [IsProbabilityMeasure ν_ref] (hν_ref : ν_ref (Iio 0) = 0)
    (hint_ref : Integrable id ν_ref) (hmean_ref : ∫ y, y ∂ν_ref = 1)
    (hfix_ref : smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν_ref = ν_ref)
    (u_cand : ℝ → ℝ) (ν_cand : Measure ℝ) [IsProbabilityMeasure ν_cand]
    (hν_cand : ν_cand (Iio 0) = 0)
    (hu0 : u_cand 0 = 1)
    (hu_imp : ∀ t > 0, u_cand t ∈ Ioo (smoothingUInf κ α) 1 ∧
      b * (1 - u_cand t) * smoothingCapOmega κ b α (u_cand t) = t)
    (hlap : ∀ t ≥ 0, nonnegLaplace ν_cand t = TauCeti.Probability.pgf id κ (u_cand t)) :
    (∀ t ≥ 0, smoothingAuxU (betaPowerWeightMeasure b α γ) b ν_ref t = u_cand t) ∧
      ν_cand = ν_ref ∧
      smoothingTransform κ (betaPowerWeightMeasure b α γ) b ν_cand = ν_cand := by
  obtain ⟨hb0, _, _, _, _⟩ := betaPower_probParams hb1 hαb hα1 hγ
  have hμ_Iio : betaPowerWeightMeasure b α γ (Iio 0) = 0 := betaPowerWeightMeasure_Iio_zero b α γ
  have hu_eq : ∀ t ≥ 0,
      smoothingAuxU (betaPowerWeightMeasure b α γ) b ν_ref t = u_cand t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · rw [smoothingAuxU_zero, hu0]
    · exact ((eq_smoothingAuxU_iff_implicit_Ioo hν_ref hint_ref hmean_ref hN2 hb_eq hb1 hαb hα1
        hγ hfix_ref ht_pos).mp (hu_imp t ht_pos)).symm
  have hν_eq : ν_cand = ν_ref := by
    refine eq_of_nonnegLaplace_eq hν_cand hν_ref fun t ht ↦ ?_
    rw [hlap t ht, ← hu_eq t ht,
      (smoothingTransform_eq_self_iff_nonnegLaplace hb0 hμ_Iio hν_ref).mp hfix_ref t ht]
  refine ⟨hu_eq, hν_eq, ?_⟩
  rwa [hν_eq]

end ImplicitAndUniqueness

end Papers.arxiv_2209_08872

end

end
