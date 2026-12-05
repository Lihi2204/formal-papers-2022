/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. -R. Chazottes, P. Collet, S. Méléard,
   "Large population limit of the spectrum of killed birth-and-death processes",
   arXiv:2204.10748, https://arxiv.org/abs/2204.10748, DOI:
   https://doi.org/10.1016/j.jfa.2023.110092. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2204_10748.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Models Instantiating Standing Assumptions

This module constructs genuine `BirthDeathRates` instances realizing concrete models from
Section 1 (lines 177–178, 263–264, 402–409) of Chazottes–Collet–Méléard (arXiv:2204.10748):

* `Papers.«arxiv-2204.10748».logisticRates`: the logistic model $b(x) = \lambda x$,
  $d(x) = x(\mu + x)$ with $\lambda > \mu > 0$, for which $x_* = \lambda - \mu$ and
  `rate1 = rate2 = λ - μ`, yielding double eigenvalues (`setS1 ∩ setS2 = setS2`);
* `Papers.«arxiv-2204.10748».cubicRates`: a polynomial model $b(x) = \lambda x$,
  $d(x) = x(\mu + x^2)$ with $\lambda > \mu > 0$, for which $x_* = \sqrt{\lambda - \mu}$ and
  `rate1 = 2 * (λ - μ) ≠ λ - μ = rate2`, yielding genuine elements in `setS2 \ setS1`.

Together these witnesses establish joint non-vacuity of the Section 2 standing assumptions
(`BirthDeathRates`) across both the coinciding-spectra and distinct-spectra regimes.

## Main declarations

* `Papers.«arxiv-2204.10748».logisticRates`: concrete `BirthDeathRates` instance for the logistic
  birth-and-death model $b(x) = \lambda x$, $d(x) = x(\mu + x)$.
* `Papers.«arxiv-2204.10748».cubicRates`: concrete `BirthDeathRates` instance for the cubic-death
  birth-and-death model $b(x) = \lambda x$, $d(x) = x(\mu + x^2)$.
* `Papers.«arxiv-2204.10748».logisticRates_rate1`,
  `Papers.«arxiv-2204.10748».logisticRates_rate2`,
  `Papers.«arxiv-2204.10748».cubicRates_rate1`,
  `Papers.«arxiv-2204.10748».cubicRates_rate2`,
  `Papers.«arxiv-2204.10748».cubicRates_rate2_mem_diff`,
  `Papers.«arxiv-2204.10748».logisticRates_setS2_subset_setS1`: exact rate evaluations and
  separation/coincidence of $S_1$ and $S_2$.

## Source correspondence

* Section 1.1 (lines 177–178), Section 1.3 (lines 263–264), Section 1.4 (lines 402–403):
  `logisticRates`, `logisticRates_rate1`, `logisticRates_rate2`, `logisticRates_setS2_subset_setS1`.
* Section 2 (line 496): `logisticRates`, `cubicRates`, `cubicRates_rate2_mem_diff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2204_10748

section HelperLemmas

private lemma slope0_affine {c : ℝ} :
    slope0 (fun x : ℝ ↦ c * x) = fun _ ↦ c := by
  ext x
  by_cases hx : x = 0
  · subst hx
    have hdw : HasDerivWithinAt (fun y : ℝ ↦ c * y) c (Set.Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt
    rw [slope0_zero, hdw.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
  · rw [slope0_of_ne_zero _ hx, mul_div_cancel_right₀ _ hx]

private lemma slope0_mul_add_pow {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    slope0 (fun x : ℝ ↦ x * (μ + x ^ k)) = fun x ↦ μ + x ^ k := by
  ext x
  by_cases hx : x = 0
  · subst hx
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ k) (↑k * (0 : ℝ) ^ (k - 1)) 0 := hasDerivAt_pow k 0
    have hmul : HasDerivWithinAt (fun y : ℝ ↦ y * (μ + y ^ k))
        (1 * (μ + (0 : ℝ) ^ k) + 0 * (0 + ↑k * (0 : ℝ) ^ (k - 1))) (Set.Ici 0) 0 :=
      ((hasDerivAt_id 0).mul ((hasDerivAt_const 0 μ).add hpow)).hasDerivWithinAt
    rw [slope0_zero, hmul.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    simp [Nat.ne_of_gt hk]
  · rw [slope0_of_ne_zero _ hx, mul_div_cancel_left₀ _ hx]

private lemma slope0_mul_add {μ : ℝ} :
    slope0 (fun x : ℝ ↦ x * (μ + x)) = fun x ↦ μ + x := by
  simpa only [pow_one] using slope0_mul_add_pow (μ := μ) (k := 1) le_rfl

private lemma hasDerivAt_mul_const_id (c x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * y) c x := by
  simpa using (hasDerivAt_id x).const_mul c

private lemma hasDerivAt_id_mul_add_pow (μ : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y * (μ + y ^ k)) (μ + (k + 1 : ℝ) * x ^ k) x := by
  have h0 : HasDerivAt (fun y : ℝ ↦ y * (μ + y ^ k))
      (1 * (μ + x ^ k) + x * (0 + (k : ℝ) * x ^ (k - 1))) x :=
    (hasDerivAt_id x).mul ((hasDerivAt_const x μ).add (hasDerivAt_pow k x))
  refine h0.congr_deriv ?_
  have hpow : x * ((k : ℝ) * x ^ (k - 1)) = (k : ℝ) * x ^ k := by
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk]
  linarith

private lemma derivWithin_poly_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) {x : ℝ} (hx : 0 ≤ x) :
    derivWithin f (Set.Ici 0) x = f' x :=
  (hf x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma deriv_poly_eq {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    deriv f x = f' x :=
  (hf x).deriv

private lemma tendsto_log_mul_div_id {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log (c * x) / x) atTop (𝓝 0) := by
  have hlog : ∀ᶠ x in atTop, Real.log (c * x) / x = Real.log c / x + Real.log x / x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.log_mul hc.ne' hx.ne', add_div]
  have h1 : Tendsto (fun x : ℝ ↦ Real.log c / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact (by simpa using h1.add h2 : Tendsto (fun x : ℝ ↦ Real.log c / x + Real.log x / x)
    atTop (𝓝 0)).congr' (EventuallyEq.symm hlog)

private lemma tendsto_log_poly_div_id {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ Real.log (x * (μ + x ^ k)) / x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hupper : ∀ᶠ x in atTop,
      Real.log (x * (μ + x ^ k)) / x ≤ (k + 1 : ℝ) * (Real.log x / x) + Real.log 2 / x := by
    filter_upwards [eventually_ge_atTop (max 1 μ)] with x hx
    have hx1 : 1 ≤ x := (le_max_left 1 μ).trans hx
    have hxμ : μ ≤ x := (le_max_right 1 μ).trans hx
    have hxpow : μ ≤ x ^ k := hxμ.trans (le_self_pow₀ hx1 (Nat.ne_of_gt hk))
    have hprod_pos : 0 < x * (μ + x ^ k) := mul_pos (by linarith) (by positivity)
    have hprod_le : x * (μ + x ^ k) ≤ 2 * x ^ (k + 1) := by
      have : μ + x ^ k ≤ 2 * x ^ k := by linarith
      calc x * (μ + x ^ k) ≤ x * (2 * x ^ k) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = 2 * x ^ (k + 1) := by rw [pow_succ']; ring
    have hlog_le : Real.log (x * (μ + x ^ k)) ≤ (k + 1 : ℝ) * Real.log x + Real.log 2 := by
      calc Real.log (x * (μ + x ^ k)) ≤ Real.log (2 * x ^ (k + 1)) :=
            Real.log_le_log hprod_pos hprod_le
        _ = Real.log 2 + Real.log (x ^ (k + 1)) :=
            Real.log_mul (by norm_num) (pow_pos (by linarith) _).ne'
        _ = Real.log 2 + (k + 1 : ℝ) * Real.log x := by
            rw [Real.log_pow]; push_cast; rfl
        _ = (k + 1 : ℝ) * Real.log x + Real.log 2 := by ring
    calc Real.log (x * (μ + x ^ k)) / x
        ≤ ((k + 1 : ℝ) * Real.log x + Real.log 2) / x :=
          div_le_div_of_nonneg_right hlog_le (by linarith)
      _ = (k + 1 : ℝ) * (Real.log x / x) + Real.log 2 / x := by ring
  have hlower : ∀ᶠ x in atTop,
      Real.log μ / x + Real.log x / x ≤ Real.log (x * (μ + x ^ k)) / x := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := by linarith
    have hle : x * μ ≤ x * (μ + x ^ k) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hx0.le _)) hx0.le
    have hlog_le : Real.log μ + Real.log x ≤ Real.log (x * (μ + x ^ k)) := by
      calc Real.log μ + Real.log x = Real.log (x * μ) := by
            rw [Real.log_mul hx0.ne' hμ.ne', add_comm]
        _ ≤ Real.log (x * (μ + x ^ k)) := Real.log_le_log (mul_pos hx0 hμ) hle
    calc Real.log μ / x + Real.log x / x = (Real.log μ + Real.log x) / x := (add_div _ _ _).symm
      _ ≤ Real.log (x * (μ + x ^ k)) / x := div_le_div_of_nonneg_right hlog_le hx0.le
  have hlo_lim : Tendsto (fun x : ℝ ↦ Real.log μ / x + Real.log x / x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).add h0
  have hhi_lim :
      Tendsto (fun x : ℝ ↦ (k + 1 : ℝ) * (Real.log x / x) + Real.log 2 / x) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul h0).add (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim hlower hupper

private lemma integrableOn_inv_mul_add_pow {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c)
    {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun x : ℝ ↦ (x * (μ + x ^ k))⁻¹) (Set.Ioi c) volume := by
  have hk_gt : (-((k + 1 : ℕ) : ℝ)) < -1 := by
    have : (1 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hk
    linarith
  have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-((k + 1 : ℕ) : ℝ))) (Set.Ioi c) volume :=
    integrableOn_Ioi_rpow_of_lt hk_gt hc
  refine hdom.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := hc.trans hx
    have hden_pos : 0 < μ + x ^ k := add_pos_of_pos_of_nonneg hμ (pow_nonneg hx0.le k)
    exact ((continuousAt_id.mul (continuousAt_const.add ((continuous_pow k).continuousAt))).inv₀
      (mul_pos hx0 hden_pos).ne').continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hc.trans hx
    have hden_pos : 0 < μ + x ^ k := add_pos_of_pos_of_nonneg hμ (pow_nonneg hx0.le k)
    have hpos : 0 < x * (μ + x ^ k) := mul_pos hx0 hden_pos
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    have hpow_le : x ^ (k + 1) ≤ x * (μ + x ^ k) := by
      have : x ^ k ≤ μ + x ^ k := le_add_of_nonneg_left hμ.le
      calc x ^ (k + 1) = x * x ^ k := by rw [pow_succ']
        _ ≤ x * (μ + x ^ k) := mul_le_mul_of_nonneg_left this hx0.le
    calc (x * (μ + x ^ k))⁻¹ ≤ (x ^ (k + 1))⁻¹ := inv_anti₀ (pow_pos hx0 _) hpow_le
      _ = x ^ (-((k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast x (k + 1), Real.rpow_neg hx0.le]

private lemma deriv_potentialH_poly {b d : ℝ → ℝ} {xStar x : ℝ}
    (hxStar : 0 < xStar) (hx : 0 ≤ x)
    (hcont : ContinuousOn (fun s ↦ Real.log (slope0 d s / slope0 b s)) (Set.Ici 0)) :
    HasDerivWithinAt (potentialH b d xStar) (Real.log (slope0 d x / slope0 b x)) (Set.Ici 0) x := by
  have hfun : potentialH b d xStar =
      fun u ↦ ∫ s in xStar..u, Real.log (slope0 d s / slope0 b s) :=
    funext fun u ↦ potentialH_def b d xStar u
  rw [hfun]
  have hint : IntervalIntegrable (fun s ↦ Real.log (slope0 d s / slope0 b s)) volume xStar x :=
    (hcont.mono fun _ (hs : _ ∈ Set.uIcc xStar x) ↦
      le_trans (le_min hxStar.le hx) hs.1).intervalIntegrable
  by_cases hx0 : x = 0
  · subst hx0
    have hmeas : StronglyMeasurableAtFilter
        (fun s ↦ Real.log (slope0 d s / slope0 b s)) (𝓝[>] (0 : ℝ)) volume :=
      ⟨Set.Ioi 0, self_mem_nhdsWithin,
        ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_set
          Set.Subset.rfl⟩
    have hlim : ContinuousWithinAt (fun s ↦ Real.log (slope0 d s / slope0 b s)) (Set.Ioi 0) 0 :=
      (hcont 0 (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self
    exact intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hlim
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hca : ContinuousAt (fun s ↦ Real.log (slope0 d s / slope0 b s)) x :=
      (hcont x hx).continuousAt (Ici_mem_nhds hx_pos)
    have hmeas : StronglyMeasurableAtFilter
        (fun s ↦ Real.log (slope0 d s / slope0 b s)) (𝓝 x) volume :=
      ⟨Set.Ioi 0, IsOpen.mem_nhds isOpen_Ioi hx_pos,
        ((hcont.mono Set.Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mono_set
          Set.Subset.rfl⟩
    exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hca).hasDerivWithinAt

private lemma iteratedDerivWithin_three_eq_of_formula {H g₁ g₂ g₃ : ℝ → ℝ}
    (h1 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt H (g₁ x) (Set.Ici 0) x)
    (h2 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g₁ (g₂ x) (Set.Ici 0) x)
    (h3 : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g₂ (g₃ x) (Set.Ici 0) x)
    {x : ℝ} (hx : 0 ≤ x) :
    iteratedDerivWithin 3 H (Set.Ici 0) x = g₃ x := by
  have hd1 : Set.EqOn (iteratedDerivWithin 1 H (Set.Ici 0)) g₁ (Set.Ici 0) := fun y hy ↦ by
    rw [iteratedDerivWithin_one]
    exact (h1 y hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
  have hd2 : Set.EqOn (iteratedDerivWithin 2 H (Set.Ici 0)) g₂ (Set.Ici 0) := fun y hy ↦ by
    rw [iteratedDerivWithin_succ]
    exact ((h2 y hy).congr hd1 (hd1 hy)).derivWithin (uniqueDiffOn_Ici 0 y hy)
  rw [iteratedDerivWithin_succ]
  exact ((h3 x hx).congr hd2 (hd2 hx)).derivWithin (uniqueDiffOn_Ici 0 x hx)

private lemma bddAbove_dLogDeriv_sub_inv_poly {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k) :
    BddAbove ((fun x : ℝ ↦ deriv (fun y : ℝ ↦ y * (μ + y ^ k)) x / (x * (μ + x ^ k)) - x⁻¹) ''
      Set.Ioi 0) := by
  refine ⟨(k : ℝ) * (min 1 μ)⁻¹, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx0 : 0 < x := hx
  change deriv (fun y : ℝ ↦ y * (μ + y ^ k)) x / (x * (μ + x ^ k)) - x⁻¹ ≤ (k : ℝ) * (min 1 μ)⁻¹
  rw [deriv_poly_eq (hasDerivAt_id_mul_add_pow μ hk) x]
  have hden : μ + x ^ k ≠ 0 := (by positivity : 0 < μ + x ^ k).ne'
  have heq : (μ + (k + 1 : ℝ) * x ^ k) / (x * (μ + x ^ k)) - x⁻¹ =
      (k : ℝ) * x ^ (k - 1) / (μ + x ^ k) := by
    have hpow : x ^ k = x * x ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hpow] at *
    field_simp [hx0.ne', hden]
    ring
  rw [heq]
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  by_cases hx1 : x ≤ 1
  · have hxp : x ^ (k - 1) ≤ 1 := pow_le_one₀ hx0.le hx1
    have hden_ge : μ ≤ μ + x ^ k := le_add_of_nonneg_right (pow_nonneg hx0.le k)
    have hfrac : x ^ (k - 1) / (μ + x ^ k) ≤ μ⁻¹ := by
      rw [div_eq_mul_inv]
      calc x ^ (k - 1) * (μ + x ^ k)⁻¹ ≤ 1 * μ⁻¹ :=
            mul_le_mul hxp (inv_anti₀ hμ hden_ge) (inv_nonneg.mpr (by positivity)) zero_le_one
        _ = μ⁻¹ := one_mul _
    calc (k : ℝ) * x ^ (k - 1) / (μ + x ^ k) = (k : ℝ) * (x ^ (k - 1) / (μ + x ^ k)) := by ring
      _ ≤ (k : ℝ) * μ⁻¹ := mul_le_mul_of_nonneg_left hfrac hk_nonneg
      _ ≤ (k : ℝ) * (min 1 μ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (lt_min one_pos hμ) (min_le_right 1 μ)) hk_nonneg
  · push Not at hx1
    have hxp : x ^ (k - 1) ≤ x ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ]
      conv_lhs => rw [← mul_one (x ^ (k - 1))]
      exact mul_le_mul_of_nonneg_left hx1.le (pow_nonneg hx0.le _)
    have hle1 : x ^ (k - 1) / (μ + x ^ k) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hxp.trans (le_add_of_nonneg_left hμ.le)
    calc (k : ℝ) * x ^ (k - 1) / (μ + x ^ k) = (k : ℝ) * (x ^ (k - 1) / (μ + x ^ k)) := by ring
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hle1 hk_nonneg
      _ = (k : ℝ) * 1⁻¹ := by norm_num
      _ ≤ (k : ℝ) * (min 1 μ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (lt_min one_pos hμ) (min_le_left 1 μ)) hk_nonneg

end HelperLemmas

section LogisticModel

/-- Concrete `BirthDeathRates` instance for the logistic model
$b(x) = \lambda x$, $d(x) = x(\mu + x)$ with $\lambda > \mu > 0$ (`xStar = λ - μ`). -/
def logisticRates {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) : BirthDeathRates :=
  let hb_diff2 : DifferentiableOn ℝ (derivWithin (slope0 (fun x : ℝ ↦ lam * x)) (Set.Ici 0))
      (Set.Ici 0) := by
    have hd : derivWithin (slope0 (fun x : ℝ ↦ lam * x)) (Set.Ici 0) = fun _ ↦ (0 : ℝ) := by
      rw [slope0_affine]
      exact derivWithin_const (Set.Ici 0) lam
    rw [hd]
    exact differentiableOn_const _
  let hinv : IntegrableOn (fun x ↦ (x * (μ + x))⁻¹) (Set.Ioi ((lam - μ) / 2)) volume := by
    have heq : (fun x : ℝ ↦ (x * (μ + x))⁻¹) = (fun x : ℝ ↦ (x * (μ + x ^ 1))⁻¹) := by
      ext x; simp only [pow_one]
    rw [heq]
    exact integrableOn_inv_mul_add_pow hμ (half_pos (sub_pos.mpr hlam)) le_rfl
  let hlogd_sub : BddAbove
      ((fun x ↦ deriv (fun y ↦ y * (μ + y)) x / (x * (μ + x)) - x⁻¹) '' Set.Ioi 0) := by
    have heq :
        (fun x : ℝ ↦ deriv (fun y ↦ y * (μ + y)) x / (x * (μ + x)) - x⁻¹) =
        (fun x : ℝ ↦ deriv (fun y ↦ y * (μ + y ^ 1)) x / (x * (μ + x ^ 1)) - x⁻¹) := by
      ext x; simp only [pow_one]
    rw [heq]
    exact bddAbove_dLogDeriv_sub_inv_poly hμ le_rfl
  let htend_b : Tendsto (fun x ↦ Real.log (lam * x) / x) atTop (𝓝 0) :=
    tendsto_log_mul_div_id (hμ.trans hlam)
  let htend_d : Tendsto (fun x ↦ Real.log (x * (μ + x)) / x) atTop (𝓝 0) := by
    have heq : (fun x : ℝ ↦ Real.log (x * (μ + x)) / x) =
        (fun x : ℝ ↦ Real.log (x * (μ + x ^ 1)) / x) := by
      ext x; simp only [pow_one]
    rw [heq]
    exact tendsto_log_poly_div_id hμ le_rfl
  { b := fun x ↦ lam * x
    d := fun x ↦ x * (μ + x)
    xStar := lam - μ
    b_zero := by ring
    d_zero := by ring
    slope_b_pos := fun _ _ ↦ by rw [slope0_affine]; linarith
    slope_d_pos := fun x hx ↦ by
      rw [slope0_mul_add]
      exact add_pos_of_pos_of_nonneg hμ hx
    slope_b_diff := by
      rw [slope0_affine]
      exact differentiableOn_const _
    slope_b_diff2 := hb_diff2
    slope_d_diff := by
      rw [slope0_mul_add]
      exact (differentiableOn_const _).add differentiableOn_id
    slope_d_diff2 := by
      have hd : Set.EqOn (derivWithin (slope0 (fun x : ℝ ↦ x * (μ + x))) (Set.Ici 0))
          (fun _ ↦ (1 : ℝ)) (Set.Ici 0) := fun x hx ↦ by
        rw [slope0_mul_add]
        exact derivWithin_poly_Ici (fun y ↦ by
          simpa using (hasDerivAt_const y μ).add (hasDerivAt_id y)) hx
      exact (differentiableOn_const (1 : ℝ)).congr hd
    slope_b_mono := by
      rw [slope0_affine]
      exact monotoneOn_const
    slope_d_mono := by
      rw [slope0_mul_add]
      intro x _ y _ hxy
      linarith
    tendsto_b_div_d := by
      have heq : ∀ᶠ x in atTop, (lam * x) / (x * (μ + x)) = lam / (μ + x) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [mul_comm x (μ + x), mul_div_mul_right _ _ hx.ne']
      have hadd : Tendsto (fun x : ℝ ↦ μ + x) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      exact (tendsto_const_nhds.div_atTop hadd).congr' (EventuallyEq.symm heq)
    d_deriv0_lt_b_deriv0 := by
      have hd1 : (fun x : ℝ ↦ x * (μ + x)) = (fun x : ℝ ↦ x * (μ + x ^ 1)) := by
        ext x; ring
      rw [derivWithin_poly_Ici (hasDerivAt_mul_const_id lam) le_rfl, hd1,
        derivWithin_poly_Ici (hasDerivAt_id_mul_add_pow μ le_rfl) le_rfl]
      simp only [Nat.cast_one, pow_one, mul_zero, add_zero]
      linarith
    xStar_pos := sub_pos.mpr hlam
    b_eq_d_xStar := by ring
    xStar_unique := fun x hx0 hbd ↦ by
      have hmul : x * (lam - (μ + x)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with rfl | h
      · exact absurd hx0 (lt_irrefl _)
      · linarith
    b_deriv_xStar_ne_d_deriv_xStar := by
      have hd1 : (fun x : ℝ ↦ x * (μ + x)) = (fun x : ℝ ↦ x * (μ + x ^ 1)) := by
        ext x; ring
      rw [deriv_poly_eq (hasDerivAt_mul_const_id lam), hd1,
        deriv_poly_eq (hasDerivAt_id_mul_add_pow μ le_rfl)]
      simp only [Nat.cast_one, pow_one]
      linarith
    integrable_inv_d := hinv
    bddAbove_dLogDeriv_sub_inv := hlogd_sub
    log_d_div_b_mono := by
      rw [slope0_affine, slope0_mul_add]
      intro x hx y hy hxy
      exact Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg hμ hx) (by linarith))
        (div_le_div_of_nonneg_right (by linarith) (by linarith))
    bddAbove_potentialH_third_deriv := by
      refine ⟨(1 + μ ^ 2) / μ ^ 2, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hx
      have hcont : ContinuousOn
          (fun s ↦ Real.log (slope0 (fun y ↦ y * (μ + y)) s / slope0 (fun y ↦ lam * y) s))
          (Set.Ici 0) := by
        rw [slope0_affine, slope0_mul_add]
        intro s hs
        have hs0 : 0 ≤ s := hs
        exact (((continuousOn_const.add continuousOn_id).div_const lam) s hs).log
          (div_pos (add_pos_of_pos_of_nonneg hμ hs0) (by linarith)).ne'
      have h1 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (potentialH (fun z ↦ lam * z) (fun z ↦ z * (μ + z)) (lam - μ))
            (Real.log ((μ + y) / lam)) (Set.Ici 0) y := fun y hy ↦ by
        have hd := deriv_potentialH_poly (sub_pos.mpr hlam) hy hcont
        rwa [slope0_affine, slope0_mul_add] at hd
      have h2 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun z : ℝ ↦ Real.log ((μ + z) / lam)) ((μ + y)⁻¹) (Set.Ici 0) y := by
        intro y hy
        have hy0 : 0 ≤ y := hy
        have hpos : 0 < (μ + y) / lam := div_pos (add_pos_of_pos_of_nonneg hμ hy0) (by linarith)
        have hdiv : HasDerivAt (fun z : ℝ ↦ (μ + z) / lam) (1 / lam) y := by
          simpa using ((hasDerivAt_const y μ).add (hasDerivAt_id y)).div_const lam
        have hl := hdiv.log hpos.ne'
        refine hl.hasDerivWithinAt.congr_deriv ?_
        have hden : μ + y ≠ 0 := (add_pos_of_pos_of_nonneg hμ hy0).ne'
        have hlam0 : lam ≠ 0 := by linarith
        field_simp [hden, hlam0]
      have h3 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun z : ℝ ↦ (μ + z)⁻¹) (-((μ + y) ^ 2)⁻¹) (Set.Ici 0) y := by
        intro y hy
        have hy0 : 0 ≤ y := hy
        have hden : μ + y ≠ 0 := (add_pos_of_pos_of_nonneg hμ hy0).ne'
        have hi : HasDerivAt (fun z : ℝ ↦ (μ + z)⁻¹) (-((μ + y) ^ 2)⁻¹) y := by
          have h0 := ((hasDerivAt_const y μ).add (hasDerivAt_id y)).inv hden
          refine h0.congr_deriv ?_
          change -(0 + 1) / (μ + y) ^ 2 = -((μ + y) ^ 2)⁻¹
          rw [zero_add, neg_div, one_div]
        exact hi.hasDerivWithinAt
      change (1 + x ^ 2) * |iteratedDerivWithin 3
          (potentialH (fun z ↦ lam * z) (fun z ↦ z * (μ + z)) (lam - μ)) (Set.Ici 0) x| ≤
        (1 + μ ^ 2) / μ ^ 2
      rw [iteratedDerivWithin_three_eq_of_formula h1 h2 h3 hx0]
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
      have hden_sq : μ ^ 2 ≤ (μ + x) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have hx_le : 1 + x ^ 2 ≤ (1 + μ⁻¹ ^ 2) * (μ + x) ^ 2 := by
        have h1_le : 1 ≤ μ⁻¹ ^ 2 * (μ + x) ^ 2 := by
          rw [inv_pow, ← div_eq_inv_mul, one_le_div (pow_pos hμ 2)]
          exact hden_sq
        have hx2_le : x ^ 2 ≤ 1 * (μ + x) ^ 2 := by
          rw [one_mul]
          exact sq_le_sq' (by linarith) (by linarith)
        linarith
      have hpos_sq : 0 < (μ + x) ^ 2 := sq_pos_of_pos (add_pos_of_pos_of_nonneg hμ hx0)
      calc (1 + x ^ 2) * ((μ + x) ^ 2)⁻¹
          = (1 + x ^ 2) / (μ + x) ^ 2 := by rw [div_eq_mul_inv]
        _ ≤ 1 + μ⁻¹ ^ 2 := (div_le_iff₀ hpos_sq).mpr hx_le
        _ = (1 + μ ^ 2) / μ ^ 2 := by field_simp [hμ.ne']; ring
    tendsto_log_b_div := htend_b
    tendsto_log_d_div := htend_d }

@[simp]
lemma logisticRates_b {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).b = fun x ↦ lam * x := by
  simp only [logisticRates]

@[simp]
lemma logisticRates_d {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).d = fun x ↦ x * (μ + x) := by
  simp only [logisticRates]

@[simp]
lemma logisticRates_xStar {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).xStar = lam - μ := by
  simp only [logisticRates]

lemma logisticRates_rate1 {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).rate1 = lam - μ := by
  rw [BirthDeathRates.rate1_def, logisticRates_d, logisticRates_b, logisticRates_xStar]
  have hd1 : (fun x : ℝ ↦ x * (μ + x)) = (fun x : ℝ ↦ x * (μ + x ^ 1)) := by
    ext x; ring
  rw [deriv_poly_eq (hasDerivAt_mul_const_id lam), hd1,
    deriv_poly_eq (hasDerivAt_id_mul_add_pow μ le_rfl)]
  simp only [Nat.cast_one, pow_one]
  ring

lemma logisticRates_rate2 {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).rate2 = lam - μ := by
  rw [BirthDeathRates.rate2_def, logisticRates_d, logisticRates_b]
  have hd1 : (fun x : ℝ ↦ x * (μ + x)) = (fun x : ℝ ↦ x * (μ + x ^ 1)) := by
    ext x; ring
  rw [derivWithin_poly_Ici (hasDerivAt_mul_const_id lam) le_rfl, hd1,
    derivWithin_poly_Ici (hasDerivAt_id_mul_add_pow μ le_rfl) le_rfl]
  simp only [Nat.cast_one, pow_one, mul_zero, add_zero]

end LogisticModel

section CubicModel

/-- Concrete `BirthDeathRates` instance for the cubic-death model
$b(x) = \lambda x$, $d(x) = x(\mu + x^2)$ with $\lambda > \mu > 0$ (`xStar = √(λ - μ)`), for which
`rate1 = 2 * (λ - μ)` and `rate2 = λ - μ` so `setS2 \ setS1` is nonempty. -/
def cubicRates {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) : BirthDeathRates :=
  let hb_diff2 : DifferentiableOn ℝ (derivWithin (slope0 (fun x : ℝ ↦ lam * x)) (Set.Ici 0))
      (Set.Ici 0) := by
    have hd : derivWithin (slope0 (fun x : ℝ ↦ lam * x)) (Set.Ici 0) = fun _ ↦ (0 : ℝ) := by
      rw [slope0_affine]
      exact derivWithin_const (Set.Ici 0) lam
    rw [hd]
    exact differentiableOn_const _
  let hinv : IntegrableOn (fun x ↦ (x * (μ + x ^ 2))⁻¹) (Set.Ioi (Real.sqrt (lam - μ) / 2))
      volume :=
    integrableOn_inv_mul_add_pow hμ (half_pos (Real.sqrt_pos.mpr (sub_pos.mpr hlam)))
      (by omega : 1 ≤ 2)
  let hlogd_sub : BddAbove
      ((fun x ↦ deriv (fun y ↦ y * (μ + y ^ 2)) x / (x * (μ + x ^ 2)) - x⁻¹) '' Set.Ioi 0) :=
    bddAbove_dLogDeriv_sub_inv_poly hμ (by omega : 1 ≤ 2)
  let htend_b : Tendsto (fun x ↦ Real.log (lam * x) / x) atTop (𝓝 0) :=
    tendsto_log_mul_div_id (hμ.trans hlam)
  let htend_d : Tendsto (fun x ↦ Real.log (x * (μ + x ^ 2)) / x) atTop (𝓝 0) :=
    tendsto_log_poly_div_id hμ (by omega : 1 ≤ 2)
  { b := fun x ↦ lam * x
    d := fun x ↦ x * (μ + x ^ 2)
    xStar := Real.sqrt (lam - μ)
    b_zero := by ring
    d_zero := by ring
    slope_b_pos := fun _ _ ↦ by rw [slope0_affine]; linarith
    slope_d_pos := fun x _ ↦ by
      rw [slope0_mul_add_pow (by omega : 1 ≤ 2)]
      exact add_pos_of_pos_of_nonneg hμ (sq_nonneg x)
    slope_b_diff := by
      rw [slope0_affine]
      exact differentiableOn_const _
    slope_b_diff2 := hb_diff2
    slope_d_diff := by
      rw [slope0_mul_add_pow (by omega : 1 ≤ 2)]
      exact (differentiableOn_const _).add (differentiableOn_pow 2)
    slope_d_diff2 := by
      have hd : Set.EqOn (derivWithin (slope0 (fun x : ℝ ↦ x * (μ + x ^ 2))) (Set.Ici 0))
          (fun x : ℝ ↦ 2 * x) (Set.Ici 0) := fun x hx ↦ by
        rw [slope0_mul_add_pow (by omega : 1 ≤ 2)]
        exact derivWithin_poly_Ici (fun y ↦ by
          have h := (hasDerivAt_const y μ).add (hasDerivAt_pow 2 y)
          exact h.congr_deriv (by simp [mul_comm])) hx
      exact ((differentiableOn_const 2).mul differentiableOn_id).congr hd
    slope_b_mono := by
      rw [slope0_affine]
      exact monotoneOn_const
    slope_d_mono := by
      rw [slope0_mul_add_pow (by omega : 1 ≤ 2)]
      intro x hx y hy hxy
      nlinarith [hx.out, hy.out]
    tendsto_b_div_d := by
      have heq : ∀ᶠ x in atTop, (lam * x) / (x * (μ + x ^ 2)) = lam / (μ + x ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [mul_comm x (μ + x ^ 2), mul_div_mul_right _ _ hx.ne']
      have hpow : Tendsto (fun x : ℝ ↦ μ + x ^ 2) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
      exact (tendsto_const_nhds.div_atTop hpow).congr' (EventuallyEq.symm heq)
    d_deriv0_lt_b_deriv0 := by
      rw [derivWithin_poly_Ici (hasDerivAt_mul_const_id lam) le_rfl,
        derivWithin_poly_Ici (hasDerivAt_id_mul_add_pow μ (by omega : 1 ≤ 2)) le_rfl]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      linarith
    xStar_pos := Real.sqrt_pos.mpr (sub_pos.mpr hlam)
    b_eq_d_xStar := by
      have hsq : Real.sqrt (lam - μ) ^ 2 = lam - μ := Real.sq_sqrt (sub_pos.mpr hlam).le
      rw [hsq]
      ring
    xStar_unique := fun x hx0 hbd ↦ by
      have hmul : x * (lam - (μ + x ^ 2)) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with rfl | h
      · exact absurd hx0 (lt_irrefl _)
      · have hsq : x ^ 2 = lam - μ := by linarith
        rw [← hsq, Real.sqrt_sq hx0.le]
    b_deriv_xStar_ne_d_deriv_xStar := by
      rw [deriv_poly_eq (hasDerivAt_mul_const_id lam),
        deriv_poly_eq (hasDerivAt_id_mul_add_pow μ (by omega : 1 ≤ 2)),
        Real.sq_sqrt (sub_pos.mpr hlam).le]
      norm_num
      linarith
    integrable_inv_d := hinv
    bddAbove_dLogDeriv_sub_inv := hlogd_sub
    log_d_div_b_mono := by
      rw [slope0_affine, slope0_mul_add_pow (by omega : 1 ≤ 2)]
      intro x hx y hy hxy
      have hx0 : 0 ≤ x := hx
      have hy0 : 0 ≤ y := hy
      have hle : μ + x ^ 2 ≤ μ + y ^ 2 := by nlinarith
      exact Real.log_le_log (div_pos (add_pos_of_pos_of_nonneg hμ (sq_nonneg x)) (by linarith))
        (div_le_div_of_nonneg_right hle (by linarith))
    bddAbove_potentialH_third_deriv := by
      refine ⟨2 * (1 + μ⁻¹), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 ≤ x := hx
      have hcont : ContinuousOn
          (fun s ↦ Real.log (slope0 (fun y ↦ y * (μ + y ^ 2)) s / slope0 (fun y ↦ lam * y) s))
          (Set.Ici 0) := by
        rw [slope0_affine, slope0_mul_add_pow (by omega : 1 ≤ 2)]
        intro s hs
        have hden_pos : 0 < μ + s ^ 2 := add_pos_of_pos_of_nonneg hμ (sq_nonneg s)
        exact (((continuousOn_const.add (continuousOn_pow 2)).div_const lam) s hs).log
          (div_pos hden_pos (by linarith)).ne'
      have h1 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt
            (potentialH (fun z ↦ lam * z) (fun z ↦ z * (μ + z ^ 2)) (Real.sqrt (lam - μ)))
            (Real.log ((μ + y ^ 2) / lam)) (Set.Ici 0) y := fun y hy ↦ by
        have hd := deriv_potentialH_poly (Real.sqrt_pos.mpr (sub_pos.mpr hlam)) hy hcont
        rwa [slope0_affine, slope0_mul_add_pow (by omega : 1 ≤ 2)] at hd
      have h2 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun z : ℝ ↦ Real.log ((μ + z ^ 2) / lam))
            (2 * y / (μ + y ^ 2)) (Set.Ici 0) y := fun y _ ↦ by
        have hden_pos : 0 < μ + y ^ 2 := add_pos_of_pos_of_nonneg hμ (sq_nonneg y)
        have hpos : 0 < (μ + y ^ 2) / lam := div_pos hden_pos (by linarith)
        have hdiv : HasDerivAt (fun z : ℝ ↦ (μ + z ^ 2) / lam) (2 * y / lam) y := by
          have hp : HasDerivAt (fun z : ℝ ↦ μ + z ^ 2) (2 * y) y :=
            ((hasDerivAt_const y μ).add (hasDerivAt_pow 2 y)).congr_deriv (by simp [mul_comm])
          exact hp.div_const lam
        have hl := hdiv.log hpos.ne'
        refine hl.hasDerivWithinAt.congr_deriv ?_
        have hlam0 : lam ≠ 0 := by linarith
        field_simp [hden_pos.ne', hlam0]
      have h3 : ∀ y ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun z : ℝ ↦ 2 * z / (μ + z ^ 2))
            ((2 * μ - 2 * y ^ 2) / (μ + y ^ 2) ^ 2) (Set.Ici 0) y := fun y _ ↦ by
        have hden_pos : 0 < μ + y ^ 2 := add_pos_of_pos_of_nonneg hμ (sq_nonneg y)
        have hnum : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by
          simpa using (hasDerivAt_id y).const_mul 2
        have hq : HasDerivAt (fun z : ℝ ↦ μ + z ^ 2) (2 * y) y :=
          ((hasDerivAt_const y μ).add (hasDerivAt_pow 2 y)).congr_deriv (by simp [mul_comm])
        have hd := hnum.div hq hden_pos.ne'
        refine hd.hasDerivWithinAt.congr_deriv ?_
        field_simp [hden_pos.ne']
        ring
      change (1 + x ^ 2) * |iteratedDerivWithin 3
          (potentialH (fun z ↦ lam * z) (fun z ↦ z * (μ + z ^ 2)) (Real.sqrt (lam - μ)))
            (Set.Ici 0) x| ≤
        2 * (1 + μ⁻¹)
      rw [iteratedDerivWithin_three_eq_of_formula h1 h2 h3 hx0]
      have hden_pos : 0 < μ + x ^ 2 := add_pos_of_pos_of_nonneg hμ (sq_nonneg x)
      have hden_ge_mu : μ ≤ μ + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
      have h1x2 : 1 + x ^ 2 ≤ (1 + μ⁻¹) * (μ + x ^ 2) := by
        have h1_le : 1 ≤ μ⁻¹ * (μ + x ^ 2) := by
          rw [← div_eq_inv_mul, one_le_div hμ]; exact hden_ge_mu
        linarith [sq_nonneg x]
      have hnum_abs : |2 * μ - 2 * x ^ 2| ≤ 2 * (μ + x ^ 2) := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg x, hμ]
      rw [abs_div, abs_of_pos (sq_pos_of_pos hden_pos), ← mul_div_assoc,
        div_le_iff₀ (sq_pos_of_pos hden_pos)]
      calc (1 + x ^ 2) * |2 * μ - 2 * x ^ 2|
          ≤ ((1 + μ⁻¹) * (μ + x ^ 2)) * (2 * (μ + x ^ 2)) :=
            mul_le_mul h1x2 hnum_abs (abs_nonneg _) (by positivity)
        _ = 2 * (1 + μ⁻¹) * (μ + x ^ 2) ^ 2 := by ring
    tendsto_log_b_div := htend_b
    tendsto_log_d_div := htend_d }

@[simp]
lemma cubicRates_b {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).b = fun x ↦ lam * x := by
  simp only [cubicRates]

@[simp]
lemma cubicRates_d {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).d = fun x ↦ x * (μ + x ^ 2) := by
  simp only [cubicRates]

@[simp]
lemma cubicRates_xStar {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).xStar = Real.sqrt (lam - μ) := by
  simp only [cubicRates]

lemma cubicRates_rate1 {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).rate1 = 2 * (lam - μ) := by
  rw [BirthDeathRates.rate1_def, cubicRates_d, cubicRates_b, cubicRates_xStar]
  rw [deriv_poly_eq (hasDerivAt_mul_const_id lam),
    deriv_poly_eq (hasDerivAt_id_mul_add_pow μ (by omega : 1 ≤ 2)),
    Real.sq_sqrt (sub_pos.mpr hlam).le]
  norm_num
  ring

lemma cubicRates_rate2 {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).rate2 = lam - μ := by
  rw [BirthDeathRates.rate2_def, cubicRates_d, cubicRates_b]
  rw [derivWithin_poly_Ici (hasDerivAt_mul_const_id lam) le_rfl,
    derivWithin_poly_Ici (hasDerivAt_id_mul_add_pow μ (by omega : 1 ≤ 2)) le_rfl]
  simp

/-- In `cubicRates`, `rate2 = λ - μ` belongs to `setS2 \ setS1`, proving `setS2 \ setS1` can be
nonempty on genuine `BirthDeathRates` models. -/
lemma cubicRates_rate2_mem_diff {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (cubicRates hμ hlam).rate2 ∈ (cubicRates hμ hlam).setS2 \ (cubicRates hμ hlam).setS1 := by
  refine ⟨(BirthDeathRates.mem_setS2 _).mpr ⟨1, by simp⟩, ?_⟩
  rw [BirthDeathRates.mem_setS1]
  rintro ⟨k, hk⟩
  rw [cubicRates_rate1, cubicRates_rate2] at hk
  have hpos : 0 < lam - μ := sub_pos.mpr hlam
  have hk2 : (k : ℝ) * 2 = 1 := by
    have hmul : (lam - μ) * ((k : ℝ) * 2) = (lam - μ) * 1 := by linarith
    exact mul_left_cancel₀ hpos.ne' hmul
  have hnat : 2 * k = 1 := by
    have : ((2 * k : ℕ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  omega

/-- In `logisticRates`, `setS2 ⊆ setS1` (coinciding excited eigenvalues with double asymptotic
multiplicity). -/
lemma logisticRates_setS2_subset_setS1 {lam μ : ℝ} (hμ : 0 < μ) (hlam : μ < lam) :
    (logisticRates hμ hlam).setS2 ⊆ (logisticRates hμ hlam).setS1 := by
  intro x hx
  rw [BirthDeathRates.mem_setS2] at hx
  rcases hx with ⟨k, rfl⟩
  rw [BirthDeathRates.mem_setS1]
  refine ⟨(k : ℕ), ?_⟩
  rw [logisticRates_rate1, logisticRates_rate2]

end CubicModel

end Papers.arxiv_2204_10748

end
