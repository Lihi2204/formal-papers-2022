/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihua Wang, "A potential system with
   infinitely many critical periods", arXiv:2210.10245v2, https://arxiv.org/abs/2210.10245v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarHamiltonian.GorniZampieri
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2210_10245.CoreDefs

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Nonsingular Angular Quadrature and Real-Analyticity on `(0, ∞)`

Formalization of the nonsingular angular quadrature representation and real-analyticity on
`(0, ∞)` of the period function $T(h)$ for the planar potential system $x' = -y$,
$y' = x + \lambda \sin x$ from Jihua Wang,
*"A potential system with infinitely many critical periods"*.

## Main declarations

* **Nonsingular angular quadrature & analyticity**:
  `Papers.arxiv_2210_10245.evenCenterPeriod_eq_angular_integral`,
  `Papers.arxiv_2210_10245.analyticOnNhd_evenCenterPeriod_potentialSystem`,
  `Papers.arxiv_2210_10245.differentiableOn_evenCenterPeriod_potentialSystem`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2210.10245v2`):
  - Nonsingular angular representation and analyticity of `T(h)` on `(0, ∞)`:
    `evenCenterPeriod_eq_angular_integral`, `analyticOnNhd_evenCenterPeriod_potentialSystem`,
    `differentiableOn_evenCenterPeriod_potentialSystem`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2210_10245

/-! ### Parametric interval integral helpers -/

/-- Differentiation under a complex-parameter interval integral over `[a, b]`. -/
lemma hasDerivAt_paramIntegral_complex {a b : ℝ} (hab : a ≤ b) {z₀ : ℂ} {r : ℝ}
    (hr : 0 < r) (F F' : ℂ → ℝ → ℂ)
    (hF : ContinuousOn (fun p : ℂ × ℝ ↦ F p.1 p.2) (Metric.closedBall z₀ r ×ˢ Icc a b))
    (hF' : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (Metric.closedBall z₀ r ×ˢ Icc a b))
    (hdiff : ∀ z ∈ Metric.ball z₀ r, ∀ t ∈ Icc a b, HasDerivAt (fun w ↦ F w t) (F' z t) z) :
    HasDerivAt (fun z ↦ ∫ t in a..b, F z t) (∫ t in a..b, F' z₀ t) z₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ r).prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hcF : ∀ z ∈ Metric.ball z₀ r, ContinuousOn (fun t ↦ F z t) (Icc a b) := fun z hz ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨Metric.ball_subset_closedBall hz, ht⟩
  have hcF' : ContinuousOn (fun t ↦ F' z₀ t) (Icc a b) :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨Metric.mem_closedBall_self hr.le, ht⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact ((hcF z hz).mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_uIoc)
    ((hcF z₀ (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc hab)
    ((hcF'.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [uIoc_of_le hab] at ht
      exact (hM (z, t) ⟨Metric.ball_subset_closedBall hz, Ioc_subset_Icc_self ht⟩).trans
        (le_max_left M 0))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht z hz ↦ by
      rw [uIoc_of_le hab] at ht
      exact hdiff z hz t (Ioc_subset_Icc_self ht))).2

/-- Differentiation under a real-parameter interval integral over `[a, b]`. -/
lemma hasDerivAt_paramIntegral_real {a b x₀ r : ℝ} (hab : a ≤ b) (hr : 0 < r)
    (F F' : ℝ → ℝ → ℝ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Metric.closedBall x₀ r ×ˢ Icc a b))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Metric.closedBall x₀ r ×ˢ Icc a b))
    (hdiff : ∀ x ∈ Metric.ball x₀ r, ∀ t ∈ Icc a b, HasDerivAt (fun w ↦ F w t) (F' x t) x) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall x₀ r).prod isCompact_Icc).exists_bound_of_continuousOn hF'
  have hcF : ∀ x ∈ Metric.ball x₀ r, ContinuousOn (fun t ↦ F x t) (Icc a b) := fun x hx ↦
    hF.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨Metric.ball_subset_closedBall hx, ht⟩
  have hcF' : ContinuousOn (fun t ↦ F' x₀ t) (Icc a b) :=
    hF'.comp (continuousOn_const.prodMk continuousOn_id)
      fun t ht ↦ ⟨Metric.mem_closedBall_self hr.le, ht⟩
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
    (by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with x hx
      exact ((hcF x hx).mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self))
        |>.aestronglyMeasurable measurableSet_uIoc)
    ((hcF x₀ (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc hab)
    ((hcF'.mono (by rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun t ht x hx ↦ by
      rw [uIoc_of_le hab] at ht
      exact (hM (x, t) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self ht⟩).trans
        (le_max_left M 0))
    intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx ↦ by
      rw [uIoc_of_le hab] at ht
      exact hdiff x hx t (Ioc_subset_Icc_self ht))).2

/-! ### Section 1: Nonsingular angular period formula and real-analyticity on `(0, ∞)` -/

private noncomputable def angularAvgForce (lam a θ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ)))

private lemma continuous_potentialSystemForce (lam : ℝ) :
    Continuous (potentialSystemForce lam) :=
  continuous_id.add (continuous_const.mul Real.continuous_sin)

private lemma angularAvgForce_eq_sub_div {lam a θ : ℝ} (ha : 0 < a) (hθ : Real.sin θ < 1) :
    angularAvgForce lam a θ =
      (potentialSystemEnergy lam a - potentialSystemEnergy lam (a * Real.sin θ)) /
        (a * (1 - Real.sin θ)) := by
  have hden_pos : 0 < a * (1 - Real.sin θ) := mul_pos ha (sub_pos.mpr hθ)
  let γ : ℝ → ℝ := fun t ↦ a * (Real.sin θ + t * (1 - Real.sin θ))
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt γ (a * (1 - Real.sin θ)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin θ + s * (1 - Real.sin θ)) (1 - Real.sin θ) t := by
      simpa using ((hasDerivAt_id t).mul_const (1 - Real.sin θ)).const_add (Real.sin θ)
    exact (h1.const_mul a).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hasDerivAt_potentialSystemEnergy lam (γ t)).comp t (hγ_deriv t ht))
    (((continuous_potentialSystemForce lam).comp (by fun_prop)).continuousOn.mul
      continuousOn_const).intervalIntegrable
  simp only [γ, Function.comp_apply, zero_mul, add_zero, one_mul, add_sub_cancel, mul_one] at hftc
  rw [angularAvgForce, ← mul_div_cancel_right₀ (∫ t in (0 : ℝ)..1,
      potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ)))) hden_pos.ne',
    ← intervalIntegral.integral_mul_const, hftc]

private lemma angularAvgForce_pos {lam a θ : ℝ} (hlam : IsGlobalPotentialParam lam)
    (ha : 0 < a) (hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    0 < angularAvgForce lam a θ := by
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin θ ≤ 1 := Real.sin_le_one θ
  have hcont : ContinuousOn
      (fun t ↦ potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ))))
      (Icc 0 1) :=
    ((continuous_potentialSystemForce lam).comp (by fun_prop)).continuousOn
  rw [angularAvgForce, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hlam _ (mul_pos ha (by nlinarith [ht.1, ht.2]))).le)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (hcont.intervalIntegrable_of_Icc zero_le_one))).mpr ?_
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
      (fun t ↦ potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ)))) ∩
        Ioo 0 1 :=
    fun t ht ↦ ⟨(hlam _ (mul_pos ha (by nlinarith [ht.1, ht.2]))).ne', ht⟩
  exact (by simp : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1)).trans_le (measure_mono hsub)

/-- Nonsingular angular quadrature representation of the period function for `\eqref{SP}`:
for `h > 0` and `a = turningPoint (potentialSystemEnergy lam) h`,
`T(h) = 2 * √2 * ∫ θ in 0..(π / 2), √((a * (1 + sin θ)) / angularAvgForce lam a θ)`.
-/
theorem evenCenterPeriod_eq_angular_integral {lam h : ℝ}
    (hlam : IsGlobalPotentialParam lam) (hh : 0 < h) :
    let a := turningPoint (potentialSystemEnergy lam) h
    evenCenterPeriod (potentialSystemEnergy lam) h =
      2 * Real.sqrt 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt ((a * (1 + Real.sin θ)) /
          ∫ t in (0 : ℝ)..1,
            potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ)))) := by
  dsimp only
  have hc := isGlobalEvenCenter_potentialSystem hlam
  set a := turningPoint (potentialSystemEnergy lam) h
  have ha : 0 < a := turningPoint_pos hc hh
  have hGa : potentialSystemEnergy lam a = h := energy_turningPoint hc hh
  rw [evenCenterPeriod_eq_two_sqrt_two_mul_integral hc hh]
  congr 1
  have hpi2_pos : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := hpi2_pos.le
  let φ : ℝ → ℝ := fun θ ↦ Real.sqrt ((a * (1 + Real.sin θ)) / angularAvgForce lam a θ)
  let ψ : ℝ → ℝ := fun x ↦ (Real.sqrt (h - potentialSystemEnergy lam x))⁻¹
  have havg_cont : Continuous (angularAvgForce lam a) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ t ↦ potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ))))
      ((continuous_potentialSystemForce lam).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦
          a * (Real.sin p.1 + p.2 * (1 - Real.sin p.1)))) 0 1
  have hφ_cont : ContinuousOn φ (Icc 0 (Real.pi / 2)) :=
    (((continuous_const.mul (continuous_const.add Real.continuous_sin)).continuousOn).div
      havg_cont.continuousOn fun θ hθ ↦ (angularAvgForce_pos hlam ha hθ).ne').sqrt
  have hψ_int : IntervalIntegrable ψ volume 0 a := by
    have h2 := ODE.intervalIntegrable_inv_sqrt_right_turning
      (Q := fun x ↦ -potentialSystemForce lam x)
      (U := fun x ↦ 2 * potentialSystemEnergy lam x) (E := 2 * h) ha
      (fun x ↦ ((hc.hasDerivAt_energy x).const_mul 2).congr_deriv (by ring))
      (fun x hx ↦ by have hlt := hc.strictMonoOn_energy hx.1 ha.le hx.2; linarith)
      (by linarith [hGa]) (by linarith [hc.force_pos a ha])
    refine (h2.const_mul (Real.sqrt 2)).congr fun x _ ↦ ?_
    change Real.sqrt 2 * (Real.sqrt (2 * h - 2 * potentialSystemEnergy lam x))⁻¹ = ψ x
    dsimp only [ψ]
    rw [show 2 * h - 2 * potentialSystemEnergy lam x = 2 * (h - potentialSystemEnergy lam x) by
        ring,
      Real.sqrt_mul two_pos.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']
  have hcont_ψ : ContinuousOn ψ (Ico 0 a) :=
    ContinuousOn.inv₀ (continuous_const.sub hc.continuous_energy).sqrt.continuousOn
      fun x hx ↦ (Real.sqrt_pos.mpr (by
        have hlt := hc.strictMonoOn_energy hx.1 ha.le hx.2; linarith)).ne'
  have hsub_eq : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 2),
      ∫ x in (0 : ℝ)..(a * Real.sin b), ψ x = ∫ θ in (0 : ℝ)..b, φ θ := fun b hb ↦ by
    have himg : (fun θ ↦ a * Real.sin θ) '' uIcc 0 b ⊆ Ico 0 a := by
      rintro _ ⟨θ, hθ, rfl⟩
      rw [uIcc_of_le hb.1.le] at hθ
      have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (hθ.2.trans (hb.2.le.trans (by linarith [Real.pi_pos])))
      have hcos_θ : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hb.2⟩
      have hsin_lt : Real.sin θ < 1 := by
        have h1 := Real.sin_sq_add_cos_sq θ; nlinarith [sq_pos_of_pos hcos_θ]
      exact ⟨mul_nonneg ha.le hs0, (mul_lt_mul_of_pos_left hsin_lt ha).trans_eq (mul_one a)⟩
    have hcomp := intervalIntegral.integral_comp_mul_deriv'
      (f := fun θ ↦ a * Real.sin θ) (f' := fun θ ↦ a * Real.cos θ) (g := ψ)
      (a := (0 : ℝ)) (b := b)
      (fun θ _ ↦ (Real.hasDerivAt_sin θ).const_mul a)
      (continuous_const.mul Real.continuous_cos).continuousOn
      (hcont_ψ.mono himg)
    simp only [Real.sin_zero, mul_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hb.1.le] at hθ
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.trans_lt hb.2⟩
    have hsin_lt : Real.sin θ < 1 := by
      have h1 := Real.sin_sq_add_cos_sq θ; nlinarith [sq_pos_of_pos hcos_pos]
    have havg_pos : 0 < angularAvgForce lam a θ :=
      angularAvgForce_pos hlam ha ⟨hθ.1, hθ.2.trans hb.2.le⟩
    have hdiff_eq : h - potentialSystemEnergy lam (a * Real.sin θ) =
        a * (1 - Real.sin θ) * angularAvgForce lam a θ := by
      rw [← hGa, angularAvgForce_eq_sub_div (lam := lam) ha hsin_lt,
        mul_div_cancel₀ _ (mul_pos ha (sub_pos.mpr hsin_lt)).ne']
    have hcos_sq : Real.cos θ ^ 2 = (1 - Real.sin θ) * (1 + Real.sin θ) := by
      linear_combination Real.sin_sq_add_cos_sq θ
    have hden_pos : 0 < a * (1 - Real.sin θ) * angularAvgForce lam a θ :=
      mul_pos (mul_pos ha (sub_pos.mpr hsin_lt)) havg_pos
    have hratio_eq : (a * Real.cos θ) ^ 2 / (a * (1 - Real.sin θ) * angularAvgForce lam a θ) =
        (a * (1 + Real.sin θ)) / angularAvgForce lam a θ := by
      calc (a * Real.cos θ) ^ 2 / (a * (1 - Real.sin θ) * angularAvgForce lam a θ)
            = (a ^ 2 * ((1 - Real.sin θ) * (1 + Real.sin θ))) /
                (a * (1 - Real.sin θ) * angularAvgForce lam a θ) := by rw [mul_pow, hcos_sq]
        _ = (a * (1 + Real.sin θ)) / angularAvgForce lam a θ := by
            field_simp [ha.ne', (sub_pos.mpr hsin_lt).ne', havg_pos.ne']
    change ψ (a * Real.sin θ) * (a * Real.cos θ) = φ θ
    dsimp only [ψ, φ]
    rw [hdiff_eq, ← hratio_eq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos ha hcos_pos).le]
    field_simp [(Real.sqrt_pos.mpr hden_pos).ne']
  have hprim_φ : ContinuousOn (fun c ↦ ∫ θ in (0 : ℝ)..c, φ θ) (Icc 0 (Real.pi / 2)) := by
    have hint : IntegrableOn φ (uIcc 0 (Real.pi / 2)) volume := by
      rw [uIcc_of_le hpi2]; exact hφ_cont.integrableOn_Icc
    simpa [uIcc_of_le hpi2] using intervalIntegral.continuousOn_primitive_interval hint
  have hprim_ψ : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, ψ t) (Icc 0 a) := by
    have hint : IntegrableOn ψ (uIcc 0 a) volume := by
      rw [uIcc_of_le ha.le]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mp hψ_int
    simpa [uIcc_of_le ha.le] using intervalIntegral.continuousOn_primitive_interval hint
  have hlim_φ : Tendsto (fun b ↦ ∫ θ in (0 : ℝ)..b, φ θ) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), φ θ)) :=
    (hprim_φ (Real.pi / 2) ⟨hpi2, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT hpi2_pos) fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩))
  have hlim_ψ : Tendsto (fun b ↦ ∫ x in (0 : ℝ)..(a * Real.sin b), ψ x) (𝓝[<] (Real.pi / 2))
      (𝓝 (∫ x in (0 : ℝ)..a, ψ x)) := by
    have hsin_lim : Tendsto (fun b ↦ a * Real.sin b) (𝓝[<] (Real.pi / 2))
        (𝓝[Icc 0 a] a) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hca : ContinuousAt (fun b : ℝ ↦ a * Real.sin b) (Real.pi / 2) :=
          (continuous_const.mul Real.continuous_sin).continuousAt
        have hlim :=
          hca.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] (Real.pi / 2) ≤ 𝓝 (Real.pi / 2))
        rwa [Real.sin_pi_div_two, mul_one] at hlim
      · filter_upwards [Ioo_mem_nhdsLT hpi2_pos] with b hb
        have hs0 := Real.sin_nonneg_of_nonneg_of_le_pi hb.1.le
          (hb.2.le.trans (by linarith [Real.pi_pos]))
        exact ⟨mul_nonneg ha.le hs0, mul_le_of_le_one_right ha.le (Real.sin_le_one b)⟩
    exact (hprim_ψ a ⟨ha.le, le_rfl⟩).tendsto.comp hsin_lim
  exact tendsto_nhds_unique hlim_ψ (hlim_φ.congr' (Filter.Eventually.mono (Ioo_mem_nhdsLT hpi2_pos)
    fun b hb ↦ (hsub_eq b hb).symm))

/-- Complexification of the restoring force `g_λ(z) = z + λ sin z`. -/
@[expose] noncomputable def potentialSystemForceC (lam : ℝ) (z : ℂ) : ℂ :=
  z + (lam : ℂ) * Complex.sin z

/-- Definition of `potentialSystemForceC`. -/
theorem potentialSystemForceC_def (lam : ℝ) :
    potentialSystemForceC lam = fun z ↦ z + (lam : ℂ) * Complex.sin z := rfl

/-- Evaluation formula for `potentialSystemForceC`. -/
@[simp] theorem potentialSystemForceC_apply (lam : ℝ) (z : ℂ) :
    potentialSystemForceC lam z = z + (lam : ℂ) * Complex.sin z := rfl

/-- Complexification of the potential energy `G_λ(z) = z^2 / 2 + λ (1 - cos z)`. -/
@[expose] noncomputable def potentialSystemEnergyC (lam : ℝ) (z : ℂ) : ℂ :=
  z ^ 2 / 2 + (lam : ℂ) * (1 - Complex.cos z)

/-- Definition of `potentialSystemEnergyC`. -/
theorem potentialSystemEnergyC_def (lam : ℝ) :
    potentialSystemEnergyC lam = fun z ↦ z ^ 2 / 2 + (lam : ℂ) * (1 - Complex.cos z) := rfl

/-- Evaluation formula for `potentialSystemEnergyC`. -/
@[simp] theorem potentialSystemEnergyC_apply (lam : ℝ) (z : ℂ) :
    potentialSystemEnergyC lam z = z ^ 2 / 2 + (lam : ℂ) * (1 - Complex.cos z) := rfl

/-- Complex derivative of `potentialSystemForceC`. -/
lemma hasDerivAt_potentialSystemForceC (lam : ℝ) (z : ℂ) :
    HasDerivAt (potentialSystemForceC lam) (1 + (lam : ℂ) * Complex.cos z) z :=
  (hasDerivAt_id z).fun_add ((Complex.hasDerivAt_sin z).const_mul (lam : ℂ))

/-- Complex derivative of `potentialSystemEnergyC` equals `potentialSystemForceC`. -/
lemma hasDerivAt_potentialSystemEnergyC (lam : ℝ) (z : ℂ) :
    HasDerivAt (potentialSystemEnergyC lam) (potentialSystemForceC lam z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z :=
    (((hasDerivAt_id z).pow 2).div_const 2).congr_deriv (by simp)
  have h2 : HasDerivAt (fun w : ℂ ↦ (lam : ℂ) * (1 - Complex.cos w))
      ((lam : ℂ) * Complex.sin z) z :=
    (((Complex.hasDerivAt_cos z).const_sub (1 : ℂ)).const_mul (lam : ℂ)).congr_deriv (by ring)
  exact h1.fun_add h2

/-- Real restriction of `potentialSystemEnergyC` matches `potentialSystemEnergy`. -/
lemma potentialSystemEnergyC_ofReal (lam x : ℝ) :
    potentialSystemEnergyC lam (x : ℂ) = (potentialSystemEnergy lam x : ℂ) := by
  simp [potentialSystemEnergyC, potentialSystemEnergy_apply]

/-- Real restriction of `potentialSystemForceC` matches `potentialSystemForce`. -/
lemma potentialSystemForceC_ofReal (lam x : ℝ) :
    potentialSystemForceC lam (x : ℂ) = (potentialSystemForce lam x : ℂ) := by
  simp [potentialSystemForceC, potentialSystemForce_apply]

/-- Continuity of the right turning point `h ↦ turningPoint G h` on `(0, ∞)`. -/
lemma tendsto_turningPoint_nhds {g G : ℝ → ℝ} (hc : IsGlobalEvenCenter g G)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    Tendsto (turningPoint G) (𝓝 h₀) (𝓝 (turningPoint G h₀)) := by
  set a₀ := turningPoint G h₀
  have ha₀ : 0 < a₀ := turningPoint_pos hc hh₀
  have hGa₀ : G a₀ = h₀ := energy_turningPoint hc hh₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [gt_iff_lt] at hε
  let δ := min (ε / 2) (a₀ / 2)
  have hδ : 0 < δ := lt_min (half_pos hε) (half_pos ha₀)
  have hδ_le_a : δ ≤ a₀ / 2 := min_le_right _ _
  have h0_le : 0 ≤ a₀ - δ := by linarith
  have h0_le_plus : 0 ≤ a₀ + δ := by linarith
  have hlo_lt : G (a₀ - δ) < h₀ := by
    rw [← hGa₀]; exact hc.strictMonoOn_energy h0_le ha₀.le (sub_lt_self a₀ hδ)
  have hhi_gt : h₀ < G (a₀ + δ) := by
    rw [← hGa₀]; exact hc.strictMonoOn_energy ha₀.le h0_le_plus (lt_add_of_pos_right a₀ hδ)
  filter_upwards [Ioo_mem_nhds hlo_lt hhi_gt, Ioi_mem_nhds hh₀] with h hh_int (hh_pos : 0 < h)
  have htp := turningPoint_spec hc hh_pos
  have h1 : a₀ - δ < turningPoint G h := by
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at htp; linarith [hh_int.1, htp.2]
    · have := hc.strictMonoOn_energy htp.1.le h0_le hlt
      linarith [hh_int.1, htp.2]
  have h2 : turningPoint G h < a₀ + δ := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at htp; linarith [hh_int.2, htp.2]
    · have := hc.strictMonoOn_energy h0_le_plus htp.1.le hlt
      linarith [hh_int.2, htp.2]
  rw [Real.dist_eq, abs_lt]
  have hδ_le : δ ≤ ε / 2 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private noncomputable def angularWeightC (θ t : ℝ) : ℂ :=
  (Real.sin θ : ℂ) + (t : ℂ) * (1 - (Real.sin θ : ℂ))

private lemma continuous_angularWeightC :
    Continuous (fun p : ℝ × ℝ ↦ angularWeightC p.1 p.2) :=
  (Complex.continuous_ofReal.comp Real.continuous_sin).fst'.add
    ((Complex.continuous_ofReal.snd').mul
      (continuous_const.sub (Complex.continuous_ofReal.comp Real.continuous_sin).fst'))

private noncomputable def angularForceC (lam : ℝ) (aC : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, potentialSystemForceC lam (aC w * angularWeightC θ t)

private noncomputable def angularForceC' (lam : ℝ) (aC : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1,
    (1 + (lam : ℂ) * Complex.cos (aC w * angularWeightC θ t)) * deriv aC w * angularWeightC θ t

private noncomputable def angularQuotC (lam : ℝ) (aC : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  (aC w * (1 + (Real.sin θ : ℂ))) / angularForceC lam aC w θ

private noncomputable def angularQuotC' (lam : ℝ) (aC : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  ((deriv aC w * (1 + (Real.sin θ : ℂ))) * angularForceC lam aC w θ -
    (aC w * (1 + (Real.sin θ : ℂ))) * angularForceC' lam aC w θ) /
      (angularForceC lam aC w θ) ^ 2

private lemma exists_tube_radius_re_pos {z₀ : ℂ} {r₂ : ℝ} (hr₂ : 0 < r₂)
    {N D : ℂ → ℝ → ℂ}
    (hN_cont : ContinuousOn (fun p : ℂ × ℝ ↦ N p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hD_cont : ContinuousOn (fun p : ℂ × ℝ ↦ D p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hD_ne : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), D z₀ θ ≠ 0)
    (hQ_pos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < (N z₀ θ / D z₀ θ).re) :
    ∃ r₃ ∈ Ioo 0 r₂, ∀ z ∈ Metric.closedBall z₀ r₃,
      ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < (N z θ / D z θ).re := by
  let K2 := Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hstep : ∀ θ : ℝ, ∃ δ > 0, θ ∈ Icc (0 : ℝ) (Real.pi / 2) →
      ∀ p ∈ K2, dist p (z₀, θ) < δ → 0 < (N p.1 p.2 / D p.1 p.2).re := fun θ ↦ by
    by_cases hθ : θ ∈ Icc (0 : ℝ) (Real.pi / 2)
    · have hc : ContinuousWithinAt (fun p : ℂ × ℝ ↦ (N p.1 p.2 / D p.1 p.2).re) K2 (z₀, θ) :=
        Complex.continuous_re.continuousAt.comp_continuousWithinAt
          ((hN_cont.continuousWithinAt ⟨Metric.mem_closedBall_self hr₂.le, hθ⟩).div
            (hD_cont.continuousWithinAt ⟨Metric.mem_closedBall_self hr₂.le, hθ⟩) (hD_ne θ hθ))
      rcases Metric.continuousWithinAt_iff.mp hc (N z₀ θ / D z₀ θ).re (hQ_pos θ hθ) with
        ⟨δ, hδ, hclose⟩
      refine ⟨δ, hδ, fun _ p hp hd ↦ ?_⟩
      have h1 := hclose hp hd; rw [Real.dist_eq, abs_lt] at h1; linarith [h1.1]
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hθ⟩
  choose δ hδ hclose using hstep
  obtain ⟨t : Finset ℝ, ht_sub, ht_cov⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).elim_nhds_subcover
      (fun θ : ℝ ↦ Metric.ball θ (δ θ / 2))
      (fun θ _ ↦ Metric.ball_mem_nhds θ (half_pos (hδ θ)))
  have ht_ne : t.Nonempty := by
    obtain ⟨θ, hθt, _⟩ := Set.mem_iUnion₂.mp (ht_cov ⟨le_rfl, by linarith [Real.pi_pos]⟩)
    exact ⟨θ, hθt⟩
  let r₃ := min (r₂ / 2) (t.inf' ht_ne fun θ ↦ δ θ / 2)
  have hr₃_pos : 0 < r₃ := lt_min (half_pos hr₂)
    ((Finset.lt_inf'_iff ht_ne).mpr fun θ _ ↦ half_pos (hδ θ))
  have hr₃_lt : r₃ < r₂ := (min_le_left _ _).trans_lt (half_lt_self hr₂)
  refine ⟨r₃, ⟨hr₃_pos, hr₃_lt⟩, fun z hz θ hθ ↦ ?_⟩
  obtain ⟨θ₁, hθ₁t, hθ_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hθ)
  have hd_z : dist z z₀ < δ θ₁ :=
    lt_of_le_of_lt ((Metric.mem_closedBall.mp hz).trans
      ((min_le_right _ _).trans (Finset.inf'_le (fun θ ↦ δ θ / 2) hθ₁t))) (half_lt_self (hδ θ₁))
  have hd_prod : dist (z, θ) (z₀, θ₁) < δ θ₁ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hd_z, (Metric.mem_ball.mp hθ_ball).trans (half_lt_self (hδ θ₁))⟩
  exact hclose θ₁ (ht_sub θ₁ hθ₁t) (z, θ)
    ⟨Metric.closedBall_subset_closedBall hr₃_lt.le hz, hθ⟩ hd_prod

private lemma hasDerivAt_angularForceC {lam : ℝ} {z₀ : ℂ} {r₂ : ℝ} {aC : ℂ → ℂ}
    (haC_diff : ∀ y, dist y z₀ < r₂ → DifferentiableAt ℂ aC y)
    (hdaC_cont : ContinuousOn (deriv aC) (Metric.closedBall z₀ r₂))
    (haC_cont : ContinuousOn aC (Metric.closedBall z₀ r₂))
    {w : ℂ} (hw : w ∈ Metric.ball z₀ r₂) {θ : ℝ} :
    HasDerivAt (fun z ↦ angularForceC lam aC z θ) (angularForceC' lam aC w θ) w := by
  let ρ := (r₂ - dist w z₀) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr (Metric.mem_ball.mp hw))
  have hρ_sub : Metric.closedBall w ρ ⊆ Metric.ball z₀ r₂ := fun z hz ↦ by
    have h1 := Metric.mem_closedBall.mp hz
    dsimp only [ρ] at h1
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle z w z₀)
      (by linarith [Metric.mem_ball.mp hw]))
  let K : Set (ℂ × ℝ) := Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) 1
  have harg_K : ContinuousOn (fun p : ℂ × ℝ ↦ aC p.1 * angularWeightC θ p.2) K :=
    (haC_cont.comp (s := K) (t := Metric.closedBall z₀ r₂) continuous_fst.continuousOn
      (fun {p} hp ↦ hp.1)).mul
      ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const)).continuousOn)
  have hF_K : ContinuousOn (fun p : ℂ × ℝ ↦
      potentialSystemForceC lam (aC p.1 * angularWeightC θ p.2)) K :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_potentialSystemForceC lam z).continuousAt).comp_continuousOn harg_K
  have hF'_K : ContinuousOn (fun p : ℂ × ℝ ↦
      (1 + (lam : ℂ) * Complex.cos (aC p.1 * angularWeightC θ p.2)) *
        deriv aC p.1 * angularWeightC θ p.2) K :=
    (((continuousOn_const.add
      (continuousOn_const.mul (Complex.continuous_cos.comp_continuousOn harg_K))).mul
      (hdaC_cont.comp (s := K) (t := Metric.closedBall z₀ r₂) continuous_fst.continuousOn
        (fun {p} hp ↦ hp.1))).mul
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        continuous_const)).continuousOn)
  refine hasDerivAt_paramIntegral_complex zero_le_one hρ
    (fun z t ↦ potentialSystemForceC lam (aC z * angularWeightC θ t))
    (fun z t ↦ (1 + (lam : ℂ) * Complex.cos (aC z * angularWeightC θ t)) *
      deriv aC z * angularWeightC θ t)
    (hF_K.mono (t := Metric.closedBall w ρ ×ˢ Icc (0 : ℝ) 1)
      (fun {p} hp ↦ ⟨Metric.ball_subset_closedBall (hρ_sub hp.1), hp.2⟩))
    (hF'_K.mono (t := Metric.closedBall w ρ ×ˢ Icc (0 : ℝ) 1)
      (fun {p} hp ↦ ⟨Metric.ball_subset_closedBall (hρ_sub hp.1), hp.2⟩))
    fun z hz t _ ↦ ?_
  have hz_r₂ : z ∈ Metric.ball z₀ r₂ := hρ_sub (Metric.ball_subset_closedBall hz)
  have hda : HasDerivAt aC (deriv aC z) z := (haC_diff z (Metric.mem_ball.mp hz_r₂)).hasDerivAt
  exact ((hasDerivAt_potentialSystemForceC lam _).comp z (hda.mul_const _)).congr_deriv (by ring)

private lemma continuousOn_angularForceC {lam : ℝ} {z₀ : ℂ} {r₂ : ℝ} {aC : ℂ → ℂ}
    (haC_cont : ContinuousOn aC (Metric.closedBall z₀ r₂)) :
    ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC lam aC p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) := by
  let K2 : Set (ℂ × ℝ) := Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  rw [continuousOn_iff_continuous_domRestrict]
  have ha_dom : Continuous (fun p : K2 ↦ aC p.1.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (haC_cont.comp (s := K2) continuous_fst.continuousOn (fun _ hp ↦ hp.1))
  have harg : Continuous (fun q : K2 × ℝ ↦ aC q.1.1.1 * angularWeightC q.1.1.2 q.2) :=
    (ha_dom.comp continuous_fst).mul
      (continuous_angularWeightC.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))
  have hF : Continuous (fun q : K2 × ℝ ↦
      potentialSystemForceC lam (aC q.1.1.1 * angularWeightC q.1.1.2 q.2)) :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_potentialSystemForceC lam z).continuousAt).comp harg
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1

private lemma continuousOn_angularForceC' {lam : ℝ} {z₀ : ℂ} {r₂ : ℝ} {aC : ℂ → ℂ}
    (haC_cont : ContinuousOn aC (Metric.closedBall z₀ r₂))
    (hdaC_cont : ContinuousOn (deriv aC) (Metric.closedBall z₀ r₂)) :
    ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC' lam aC p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) := by
  let K2 : Set (ℂ × ℝ) := Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  rw [continuousOn_iff_continuous_domRestrict]
  have ha_dom : Continuous (fun p : K2 ↦ aC p.1.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (haC_cont.comp (s := K2) continuous_fst.continuousOn (fun _ hp ↦ hp.1))
  have hda_dom : Continuous (fun p : K2 ↦ deriv aC p.1.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hdaC_cont.comp (s := K2) continuous_fst.continuousOn (fun _ hp ↦ hp.1))
  have hw_cont : Continuous (fun q : K2 × ℝ ↦ angularWeightC q.1.1.2 q.2) :=
    continuous_angularWeightC.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
  have harg : Continuous (fun q : K2 × ℝ ↦ aC q.1.1.1 * angularWeightC q.1.1.2 q.2) :=
    (ha_dom.comp continuous_fst).mul hw_cont
  have hF' : Continuous (fun q : K2 × ℝ ↦
      (1 + (lam : ℂ) * Complex.cos (aC q.1.1.1 * angularWeightC q.1.1.2 q.2)) *
        deriv aC q.1.1.1 * angularWeightC q.1.1.2 q.2) :=
    (((continuous_const.add (continuous_const.mul (Complex.continuous_cos.comp harg))).mul
      (hda_dom.comp continuous_fst)).mul hw_cont)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF' 0 1

private lemma continuousOn_angularQuotC_pair {lam : ℝ} {z₀ : ℂ} {r₂ r₃ : ℝ} (hr₃ : r₃ ≤ r₂)
    {aC : ℂ → ℂ}
    (haC_cont : ContinuousOn aC (Metric.closedBall z₀ r₂))
    (hdaC_cont : ContinuousOn (deriv aC) (Metric.closedBall z₀ r₂))
    (hIC_cont : ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC lam aC p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hIC'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC' lam aC p.1 p.2)
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hIC_ne : ∀ p ∈ Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      angularForceC lam aC p.1 p.2 ≠ 0) :
    ContinuousOn (fun p : ℂ × ℝ ↦ angularQuotC lam aC p.1 p.2)
        (Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) ∧
      ContinuousOn (fun p : ℂ × ℝ ↦ angularQuotC' lam aC p.1 p.2)
        (Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) := by
  let K2' : Set (ℂ × ℝ) := Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2)
  have hsin1 : ContinuousOn (fun p : ℂ × ℝ ↦ (1 : ℂ) + (Real.sin p.2 : ℂ)) K2' :=
    (continuous_const.add (Complex.continuous_ofReal.comp Real.continuous_sin).snd').continuousOn
  have ha_c : ContinuousOn (fun p : ℂ × ℝ ↦ aC p.1) K2' :=
    haC_cont.comp (s := K2') continuous_fst.continuousOn
      (fun {p} hp ↦ Metric.closedBall_subset_closedBall hr₃ hp.1)
  have hda_c : ContinuousOn (fun p : ℂ × ℝ ↦ deriv aC p.1) K2' :=
    hdaC_cont.comp (s := K2') continuous_fst.continuousOn
      (fun {p} hp ↦ Metric.closedBall_subset_closedBall hr₃ hp.1)
  have hIC_c : ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC lam aC p.1 p.2) K2' :=
    hIC_cont.mono fun _ hp ↦ ⟨Metric.closedBall_subset_closedBall hr₃ hp.1, hp.2⟩
  have hIC'_c : ContinuousOn (fun p : ℂ × ℝ ↦ angularForceC' lam aC p.1 p.2) K2' :=
    hIC'_cont.mono fun _ hp ↦ ⟨Metric.closedBall_subset_closedBall hr₃ hp.1, hp.2⟩
  refine ⟨(ha_c.mul hsin1).div hIC_c hIC_ne, ?_⟩
  exact (((hda_c.mul hsin1).mul hIC_c).sub ((ha_c.mul hsin1).mul hIC'_c)).div
    (hIC_c.pow 2) fun p hp ↦ pow_ne_zero 2 (hIC_ne p hp)

private lemma differentiableAt_angularPeriodIntegralC {lam : ℝ} {z₀ : ℂ} {r₂ r₃ : ℝ}
    (hr₃ : r₃ ≤ r₂) {aC : ℂ → ℂ}
    (haC_diff : ∀ y, dist y z₀ < r₂ → DifferentiableAt ℂ aC y)
    (haC_cball : ContinuousOn aC (Metric.closedBall z₀ r₂))
    (hdaC_cont : ContinuousOn (deriv aC) (Metric.closedBall z₀ r₂))
    (hQC_cont : ContinuousOn (fun p : ℂ × ℝ ↦ angularQuotC lam aC p.1 p.2)
      (Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hQC'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ angularQuotC' lam aC p.1 p.2)
      (Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2)))
    (hQC_slit : ∀ p ∈ Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      angularQuotC lam aC p.1 p.2 ∈ Complex.slitPlane)
    (hIC_ne : ∀ p ∈ Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      angularForceC lam aC p.1 p.2 ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball z₀ r₃) :
    DifferentiableAt ℂ (fun u ↦ ((2 * Real.sqrt 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (angularQuotC lam aC u θ) ^ ((1 / 2 : ℝ) : ℂ)) w := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  let ρ := (r₃ - dist w z₀) / 2
  have hρ : 0 < ρ := half_pos (sub_pos.mpr (Metric.mem_ball.mp hw))
  have hρ_sub : Metric.closedBall w ρ ⊆ Metric.ball z₀ r₃ := fun z hz ↦ by
    have h1 := Metric.mem_closedBall.mp hz
    dsimp only [ρ] at h1
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (dist_triangle z w z₀)
      (by linarith [Metric.mem_ball.mp hw]))
  let F : ℂ → ℝ → ℂ := fun z θ ↦ (angularQuotC lam aC z θ) ^ ((1 / 2 : ℝ) : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z θ ↦
    ((1 / 2 : ℝ) : ℂ) * (angularQuotC lam aC z θ) ^ (((1 / 2 : ℝ) : ℂ) - 1) *
      angularQuotC' lam aC z θ
  have hF_c : ContinuousOn (fun p : ℂ × ℝ ↦ F p.1 p.2)
      (Metric.closedBall w ρ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) :=
    (hQC_cont.cpow_const hQC_slit).mono
      fun _ hp ↦ ⟨Metric.ball_subset_closedBall (hρ_sub hp.1), hp.2⟩
  have hF'_c : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall w ρ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) :=
    ((continuousOn_const.mul
      (hQC_cont.cpow_const (b := (((1 / 2 : ℝ) : ℂ) - 1)) hQC_slit)).mul hQC'_cont).mono
      fun _ hp ↦ ⟨Metric.ball_subset_closedBall (hρ_sub hp.1), hp.2⟩
  have hint_deriv := hasDerivAt_paramIntegral_complex hpi2 hρ F F' hF_c hF'_c fun z hz θ hθ ↦ by
    have hz_r₃ : z ∈ Metric.ball z₀ r₃ := hρ_sub (Metric.ball_subset_closedBall hz)
    have hz_r₂ : z ∈ Metric.ball z₀ r₂ := Metric.ball_subset_ball hr₃ hz_r₃
    have hda : HasDerivAt aC (deriv aC z) z :=
      (haC_diff z (Metric.mem_ball.mp hz_r₂)).hasDerivAt
    have hQC_d : HasDerivAt (fun u ↦ angularQuotC lam aC u θ) (angularQuotC' lam aC z θ) z :=
      (hda.mul_const (1 + (Real.sin θ : ℂ))).div
        (hasDerivAt_angularForceC haC_diff hdaC_cont haC_cball hz_r₂)
        (hIC_ne (z, θ) ⟨Metric.ball_subset_closedBall hz_r₃, hθ⟩)
    exact ((Complex.hasStrictDerivAt_cpow_const
      (hQC_slit (z, θ) ⟨Metric.ball_subset_closedBall hz_r₃, hθ⟩)
      (c := ((1 / 2 : ℝ) : ℂ))).hasDerivAt).comp z hQC_d
  exact (hint_deriv.const_mul ((2 * Real.sqrt 2 : ℝ) : ℂ)).differentiableAt

private lemma analyticAt_angularPeriodIntegralC {lam : ℝ} {z₀ : ℂ} {aC : ℂ → ℂ}
    (haC_an : AnalyticAt ℂ aC z₀)
    (hQ_re_pos : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), 0 < (angularQuotC lam aC z₀ θ).re)
    (hIC_ne : ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2), angularForceC lam aC z₀ θ ≠ 0) :
    AnalyticAt ℂ (fun w ↦ ((2 * Real.sqrt 2 : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (angularQuotC lam aC w θ) ^ ((1 / 2 : ℝ) : ℂ)) z₀ := by
  obtain ⟨r₁, hr₁_pos, hr₁_diff⟩ :=
    Metric.eventually_nhds_iff.mp (Complex.analyticAt_iff_eventually_differentiableAt.mp haC_an)
  let r₂ := r₁ / 2
  have hr₂_pos : 0 < r₂ := half_pos hr₁_pos
  have haC_ball_diff : ∀ y, dist y z₀ < r₂ → DifferentiableAt ℂ aC y := fun y hy ↦
    hr₁_diff (lt_of_lt_of_le hy (half_le_self hr₁_pos.le))
  have haC_cball : ContinuousOn aC (Metric.closedBall z₀ r₂) := fun w hw ↦
    (hr₁_diff (lt_of_le_of_lt (Metric.mem_closedBall.mp hw)
      (half_lt_self hr₁_pos))).continuousAt.continuousWithinAt
  have hdaC_cont : ContinuousOn (deriv aC) (Metric.closedBall z₀ r₂) := by
    have hopen : DifferentiableOn ℂ aC (Metric.ball z₀ r₁) := fun w hw ↦
      (hr₁_diff (Metric.mem_ball.mp hw)).differentiableWithinAt
    exact ((hopen.analyticOnNhd Metric.isOpen_ball).deriv.continuousOn).mono
      (Metric.closedBall_subset_ball (half_lt_self hr₁_pos))
  have hIC_cont := continuousOn_angularForceC (lam := lam) haC_cball
  have hIC'_cont := continuousOn_angularForceC' (lam := lam) haC_cball hdaC_cont
  have hsin1 : Continuous (fun p : ℂ × ℝ ↦ (1 : ℂ) + (Real.sin p.2 : ℂ)) :=
    continuous_const.add (Complex.continuous_ofReal.comp Real.continuous_sin).snd'
  have hN_cont : ContinuousOn (fun p : ℂ × ℝ ↦ aC p.1 * (1 + (Real.sin p.2 : ℂ)))
      (Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) :=
    (haC_cball.comp (s := Metric.closedBall z₀ r₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2))
      continuous_fst.continuousOn (fun _ hq ↦ hq.1)).mul hsin1.continuousOn
  obtain ⟨r₃, hr₃, hQC_re_pos⟩ := exists_tube_radius_re_pos hr₂_pos
    (N := fun w θ ↦ aC w * (1 + (Real.sin θ : ℂ))) (D := angularForceC lam aC)
    hN_cont hIC_cont hIC_ne hQ_re_pos
  have hQC_slit : ∀ p ∈ Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      angularQuotC lam aC p.1 p.2 ∈ Complex.slitPlane :=
    fun p hp ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (hQC_re_pos p.1 hp.1 p.2 hp.2))
  have hIC_ne_K2' : ∀ p ∈ Metric.closedBall z₀ r₃ ×ˢ Icc (0 : ℝ) (Real.pi / 2),
      angularForceC lam aC p.1 p.2 ≠ 0 := fun p hp h0 ↦ by
    have hre := hQC_re_pos p.1 hp.1 p.2 hp.2; simp [h0] at hre
  obtain ⟨hQC_cont, hQC'_cont⟩ := continuousOn_angularQuotC_pair hr₃.2.le haC_cball hdaC_cont
    hIC_cont hIC'_cont hIC_ne_K2'
  have hΦ_diff : DifferentiableOn ℂ (fun w ↦ ((2 * Real.sqrt 2 : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (angularQuotC lam aC w θ) ^ ((1 / 2 : ℝ) : ℂ))
      (Metric.ball z₀ r₃) := fun w hw ↦
    (differentiableAt_angularPeriodIntegralC hr₃.2.le haC_ball_diff haC_cball hdaC_cont
      hQC_cont hQC'_cont hQC_slit hIC_ne_K2' hw).differentiableWithinAt
  exact (hΦ_diff.analyticOnNhd Metric.isOpen_ball) z₀ (Metric.mem_ball_self hr₃.1)

/-- Real-analyticity of the period function `T(h)` of `\eqref{SP}` on `(0, ∞)` for every
global-center parameter `λ ∈ IsGlobalPotentialParam` (including the nilpotent case `λ = -1`). -/
theorem analyticOnNhd_evenCenterPeriod_potentialSystem {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) :
    AnalyticOnNhd ℝ (evenCenterPeriod (potentialSystemEnergy lam)) (Ioi 0) := by
  intro h₀ (hh₀ : 0 < h₀)
  have hc := isGlobalEvenCenter_potentialSystem hlam
  set a₀ := turningPoint (potentialSystemEnergy lam) h₀
  have ha₀ : 0 < a₀ := turningPoint_pos hc hh₀
  have hGa₀ : potentialSystemEnergy lam a₀ = h₀ := energy_turningPoint hc hh₀
  have hGC_an : AnalyticAt ℂ (potentialSystemEnergyC lam) (a₀ : ℂ) :=
    (show Differentiable ℂ (potentialSystemEnergyC lam) from
      fun z ↦ (hasDerivAt_potentialSystemEnergyC lam z).differentiableAt).analyticAt _
  have hd_eq : deriv (potentialSystemEnergyC lam) (a₀ : ℂ) =
      (potentialSystemForce lam a₀ : ℂ) := by
    rw [(hasDerivAt_potentialSystemEnergyC lam (a₀ : ℂ)).deriv, potentialSystemForceC_ofReal]
  have hd_ne : deriv (potentialSystemEnergyC lam) (a₀ : ℂ) ≠ 0 := by
    rw [hd_eq]; exact Complex.ofReal_ne_zero.mpr (hlam a₀ ha₀).ne'
  let aC : ℂ → ℂ := hGC_an.hasStrictDerivAt.localInverse _ _ _ hd_ne
  have haC_an : AnalyticAt ℂ aC (potentialSystemEnergyC lam (a₀ : ℂ)) :=
    hGC_an.analyticAt_localInverse hd_ne
  rw [potentialSystemEnergyC_ofReal, hGa₀] at haC_an
  have haC_h₀ : aC (h₀ : ℂ) = (a₀ : ℂ) := by
    have h1 := (hGC_an.hasStrictDerivAt.eventually_left_inverse hd_ne).self_of_nhds
    rw [potentialSystemEnergyC_ofReal, hGa₀] at h1
    exact h1
  have haC_real : ∀ᶠ h : ℝ in 𝓝 h₀,
      aC (h : ℂ) = (turningPoint (potentialSystemEnergy lam) h : ℂ) := by
    have hev := hGC_an.hasStrictDerivAt.eventually_left_inverse hd_ne
    have htend : Tendsto (fun h : ℝ ↦ (turningPoint (potentialSystemEnergy lam) h : ℂ))
        (𝓝 h₀) (𝓝 (a₀ : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_turningPoint_nhds hc hh₀)
    filter_upwards [htend.eventually hev, Ioi_mem_nhds hh₀] with h hh_inv (hh_pos : 0 < h)
    have hGtp : potentialSystemEnergyC lam (turningPoint (potentialSystemEnergy lam) h : ℂ) =
        (h : ℂ) := by
      rw [potentialSystemEnergyC_ofReal, energy_turningPoint hc hh_pos]
    rw [hGtp] at hh_inv
    exact hh_inv
  have hIC_h₀ : ∀ θ : ℝ, angularForceC lam aC (h₀ : ℂ) θ =
      (angularAvgForce lam a₀ θ : ℂ) := fun θ ↦ by
    dsimp only [angularForceC, angularWeightC]
    rw [haC_h₀, angularAvgForce, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← potentialSystemForceC_ofReal]; congr 1; push_cast; ring
  have hΦ_an := analyticAt_angularPeriodIntegralC haC_an
    (fun θ hθ ↦ by
      have havg_pos := angularAvgForce_pos hlam ha₀ hθ
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1
        (hθ.2.trans (by linarith [Real.pi_pos]))
      have hq_eq : angularQuotC lam aC (h₀ : ℂ) θ =
          (((a₀ * (1 + Real.sin θ)) / angularAvgForce lam a₀ θ : ℝ) : ℂ) := by
        dsimp only [angularQuotC]
        rw [hIC_h₀ θ, haC_h₀]; push_cast; ring
      rw [hq_eq, Complex.ofReal_re]; exact div_pos (mul_pos ha₀ (by linarith)) havg_pos)
    (fun θ hθ ↦ by
      rw [hIC_h₀ θ]; exact Complex.ofReal_ne_zero.mpr (angularAvgForce_pos hlam ha₀ hθ).ne')
  refine hΦ_an.re_ofReal.congr ?_
  filter_upwards [haC_real, Ioi_mem_nhds hh₀] with h haC_eq (hh_pos : 0 < h)
  set a := turningPoint (potentialSystemEnergy lam) h
  have ha : 0 < a := turningPoint_pos hc hh_pos
  rw [evenCenterPeriod_eq_angular_integral hlam hh_pos]
  have hcongr : (∫ θ in (0 : ℝ)..(Real.pi / 2),
      (angularQuotC lam aC (h : ℂ) θ) ^ ((1 / 2 : ℝ) : ℂ)) =
      ((∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt ((a * (1 + Real.sin θ)) /
          ∫ t in (0 : ℝ)..1,
            potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ))))) : ℂ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans (by linarith [Real.pi_pos]))
    dsimp only [angularQuotC, angularForceC, angularWeightC]
    rw [haC_eq]
    have hinner : (∫ t in (0 : ℝ)..1, potentialSystemForceC lam
        ((a : ℂ) * ((Real.sin θ : ℂ) + (t : ℂ) * (1 - (Real.sin θ : ℂ))))) =
        ((∫ t in (0 : ℝ)..1,
          potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ)))) : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [← potentialSystemForceC_ofReal]; congr 1; push_cast; ring
    rw [hinner]
    have hnum_nn : 0 ≤ a * (1 + Real.sin θ) := mul_nonneg ha.le (by linarith)
    have hden_nn : 0 ≤ ∫ t in (0 : ℝ)..1,
        potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ))) :=
      intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ by
        have hw_nn : 0 ≤ Real.sin θ + t * (1 - Real.sin θ) := by
          have := mul_nonneg ht.1 (sub_nonneg.mpr (Real.sin_le_one θ)); linarith
        rcases eq_or_lt_of_le (mul_nonneg ha.le hw_nn) with h0 | hpos
        · rw [← h0]; simp [potentialSystemForce_apply]
        · exact (hlam _ hpos).le
    have hquot_nn : 0 ≤ (a * (1 + Real.sin θ)) /
        ∫ t in (0 : ℝ)..1, potentialSystemForce lam (a * (Real.sin θ + t * (1 - Real.sin θ))) :=
      div_nonneg hnum_nn hden_nn
    rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_cpow hquot_nn (1 / 2 : ℝ),
      ← Real.sqrt_eq_rpow]
  rw [hcongr, Complex.re_ofReal_mul, intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- Differentiability of `evenCenterPeriod (potentialSystemEnergy lam)` on `(0, ∞)` for every
global-center parameter `λ ∈ IsGlobalPotentialParam`. -/
theorem differentiableOn_evenCenterPeriod_potentialSystem {lam : ℝ}
    (hlam : IsGlobalPotentialParam lam) :
    DifferentiableOn ℝ (evenCenterPeriod (potentialSystemEnergy lam)) (Ioi 0) :=
  (analyticOnNhd_evenCenterPeriod_potentialSystem hlam).differentiableOn

end Papers.arxiv_2210_10245
