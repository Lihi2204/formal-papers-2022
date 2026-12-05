/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Hu, Zhengce Zhang, "Liouville--type
   Theorems for Steady MHD and Hall--MHD Equations in $\R^2 \times \T$", arXiv:2212.05809,
   https://arxiv.org/abs/2212.05809. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Saint--Venant Differential Inequalities and Exponential Growth Dichotomy

Formalizes the two Saint--Venant ordinary differential inequality vanishing theorems of Section 3.1
of `arXiv:2212.05809`:
* `\eqref{eq: differential_inequality4}`: `Y(R) ≤ C R^{1/2} (Y'(R))^{1/2}` forces `Y(R) = 0`.
* `\eqref{eq: differential_inequality}`: `Y(R) ≤ C₁ Y'(R) + C₂ R^{1/2} (Y'(R))^{1/2}` together
  with `Y'(R) ≤ Y(R + 2)` and polynomial growth `Y(R) ≤ C₀ R^α` forces `Y(R) = 0`.

## Main declarations

* `Papers.arxiv_2212_05809.saintVenant_sublinear_eq_zero`:
  vanishing under `\eqref{eq: differential_inequality4}`.
* `Papers.arxiv_2212_05809.saintVenant_sublinear_add_inv_eq_zero`:
  vanishing under `Y(R) ≤ C₁ R^{1/2} (Y'(R))^{1/2} + C₂ R⁻¹`.
* `Papers.arxiv_2212_05809.saintVenant_polyGrowth_eq_zero`:
  vanishing under `\eqref{eq: differential_inequality}` and polynomial growth.

## Source correspondence

Corresponds to `main.tex` (arXiv:2212.05809) Section 3.1:
* Equations `\eqref{eq: differential_inequality4}`--`\eqref{eq: differential_inequality3}` and
  lines 437--478: `saintVenant_sublinear_eq_zero`, `saintVenant_sublinear_add_inv_eq_zero`,
  `saintVenant_polyGrowth_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_05809

open MeasureTheory Set Filter
open scoped Real Topology

section SaintVenantODE

private lemma monotoneOn_of_hasDerivAt_nonneg_Ici {Y Y' : ℝ → ℝ} {a : ℝ}
    (hY'_nonneg : ∀ R : ℝ, a ≤ R → 0 ≤ Y' R)
    (hderiv : ∀ R : ℝ, a ≤ R → HasDerivAt Y (Y' R) R) :
    MonotoneOn Y (Ici a) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici a) ?_ ?_ ?_
  · intro x hx
    exact (hderiv x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hderiv x (le_of_lt hx)).deriv]
    exact hY'_nonneg x (le_of_lt hx)

private lemma sublinear_ode_contra {Y Y' : ℝ → ℝ} {a C : ℝ} (ha : 2 ≤ a) (hC : 0 < C)
    (hYa : 0 < Y a) (hY_mono : MonotoneOn Y (Ici a))
    (hY'_nonneg : ∀ R : ℝ, a ≤ R → 0 ≤ Y' R)
    (hderiv : ∀ R : ℝ, a ≤ R → HasDerivAt Y (Y' R) R)
    (hineq : ∀ R : ℝ, a ≤ R → Y R ≤ C * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R)) : False := by
  have hY_pos : ∀ t : ℝ, a ≤ t → 0 < Y t := fun t ht ↦ lt_of_lt_of_le hYa (hY_mono le_rfl ht ht)
  have hstep : ∀ t : ℝ, a ≤ t → 1 / (C ^ 2 * t) ≤ Y' t / (Y t) ^ 2 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht
    have hYt_pos : 0 < Y t := hY_pos t ht
    have hsq : (Y t) ^ 2 ≤ C ^ 2 * t * Y' t := by
      calc (Y t) ^ 2 ≤ (C * t ^ ((1 : ℝ) / 2) * Real.sqrt (Y' t)) ^ 2 := by
            gcongr
            exact hineq t ht
        _ = C ^ 2 * (t ^ ((1 : ℝ) / 2)) ^ 2 * (Real.sqrt (Y' t)) ^ 2 := by ring
        _ = C ^ 2 * t * Y' t := by
            rw [Real.sq_sqrt (hY'_nonneg t ht), ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) 2,
              ← Real.rpow_mul (le_of_lt ht_pos)]
            norm_num
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hC) ht_pos) (sq_pos_of_pos hYt_pos)]
    linarith
  let g : ℝ → ℝ := fun t ↦ -(1 / Y t)
  have hg_deriv : ∀ t : ℝ, a ≤ t → HasDerivAt g (Y' t / (Y t) ^ 2) t := by
    intro t ht
    convert ((hderiv t ht).inv (ne_of_gt (hY_pos t ht))).neg using 1
    · ext s; simp [g]
    · simp [div_eq_mul_inv]
  have hint_bound : ∀ R : ℝ, a < R → C ^ (-2 : ℝ) * (Real.log R - Real.log a) ≤ 1 / Y a := by
    intro R hR
    have ha_pos : 0 < a := by linarith
    have hR_pos : 0 < R := lt_trans ha_pos hR
    have hcont_g : ContinuousOn g (Icc a R) := fun t ht ↦
      (hg_deriv t ht.1).continuousAt.continuousWithinAt
    have hint_rhs : IntervalIntegrable (fun t ↦ Y' t / (Y t) ^ 2) volume a R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt hR)]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hcont_g
        (fun t ht ↦ hg_deriv t (le_of_lt ht.1))
        (fun t ht ↦ div_nonneg (hY'_nonneg t (le_of_lt ht.1)) (sq_nonneg _))
    have hftc : ∫ t in a..R, Y' t / (Y t) ^ 2 = g R - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hR) hcont_g
        (fun t ht ↦ hg_deriv t (le_of_lt ht.1)) hint_rhs
    have hint_lhs : IntervalIntegrable (fun t ↦ 1 / (C ^ 2 * t)) volume a R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (le_of_lt hR)]
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
      exact (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (ne_of_gt (mul_pos (sq_pos_of_pos hC) ht_pos))).continuousWithinAt
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a R := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (le_of_lt hR)]
      intro t ht
      exact (continuousAt_inv₀ (ne_of_gt (lt_of_lt_of_le ha_pos ht.1))).continuousWithinAt
    have hlhs_val : ∫ t in a..R, 1 / (C ^ 2 * t) = C ^ (-2 : ℝ) * (Real.log R - Real.log a) := by
      have hrew : (fun t ↦ 1 / (C ^ 2 * t)) = (fun t ↦ C ^ (-2 : ℝ) * t⁻¹) := by
        ext t
        rw [Real.rpow_neg (le_of_lt hC)]
        norm_num
        field_simp
      have hlog_ftc : ∫ t in a..R, t⁻¹ = Real.log R - Real.log a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (le_of_lt hR)
          (fun t ht ↦ (Real.continuousAt_log
            (ne_of_gt (lt_of_lt_of_le ha_pos ht.1))).continuousWithinAt)
          (fun t ht ↦ Real.hasDerivAt_log (ne_of_gt (lt_trans ha_pos ht.1))) hint_inv
      rw [hrew, intervalIntegral.integral_const_mul, hlog_ftc]
    have hmono_int : ∫ t in a..R, 1 / (C ^ 2 * t) ≤ ∫ t in a..R, Y' t / (Y t) ^ 2 :=
      intervalIntegral.integral_mono_on (le_of_lt hR) hint_lhs hint_rhs fun t ht ↦ hstep t ht.1
    rw [hlhs_val, hftc] at hmono_int
    have hYR_neg : -(1 / Y R) ≤ 0 :=
      neg_nonpos.mpr (one_div_nonneg.mpr (le_of_lt (hY_pos R (le_of_lt hR))))
    dsimp [g] at hmono_int
    linarith
  have ha_pos : 0 < a := by linarith
  let R : ℝ := max (a + 1) (a * Real.exp (C ^ 2 / Y a + 1))
  have hR_gt : a < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_ge : a * Real.exp (C ^ 2 / Y a + 1) ≤ R := le_max_right _ _
  have hlog : Real.log a + (C ^ 2 / Y a + 1) ≤ Real.log R := by
    calc Real.log a + (C ^ 2 / Y a + 1)
        = Real.log (a * Real.exp (C ^ 2 / Y a + 1)) := by
          rw [Real.log_mul (ne_of_gt ha_pos) (Real.exp_ne_zero _), Real.log_exp]
      _ ≤ Real.log R := Real.log_le_log (mul_pos ha_pos (Real.exp_pos _)) hR_ge
  have hcontra := hint_bound R hR_gt
  have hC2_pos : 0 < C ^ (-2 : ℝ) := Real.rpow_pos_of_pos hC _
  have hprod : C ^ (-2 : ℝ) * (C ^ 2 / Y a + 1) ≤ C ^ (-2 : ℝ) * (Real.log R - Real.log a) := by
    gcongr
    linarith
  have hcalc : C ^ (-2 : ℝ) * (C ^ 2 / Y a + 1) = 1 / Y a + C ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (le_of_lt hC)]
    norm_num
    field_simp
  linarith

/-- Saint--Venant ODE vanishing for sublinear growth `\eqref{eq: differential_inequality4}`:
if `Y(R) ≤ C R^{1/2} (Y'(R))^{1/2}` for all `R ≥ 2`, then `Y(R) = 0` for all `R ≥ 2`. -/
theorem saintVenant_sublinear_eq_zero {Y Y' : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hY_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y R)
    (hY'_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y' R)
    (hderiv : ∀ R : ℝ, 2 ≤ R → HasDerivAt Y (Y' R) R)
    (hineq : ∀ R : ℝ, 2 ≤ R → Y R ≤ C * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R)) :
    ∀ R : ℝ, 2 ≤ R → Y R = 0 := by
  by_contra! hne
  rcases hne with ⟨R₀, hR₀2, hYR₀_ne⟩
  have hYR₀_pos : 0 < Y R₀ := lt_of_le_of_ne (hY_nonneg R₀ hR₀2) (Ne.symm hYR₀_ne)
  have hY_mono : MonotoneOn Y (Ici R₀) :=
    (monotoneOn_of_hasDerivAt_nonneg_Ici hY'_nonneg hderiv).mono (Ici_subset_Ici.mpr hR₀2)
  exact sublinear_ode_contra hR₀2 hC hYR₀_pos hY_mono
    (fun R hR ↦ hY'_nonneg R (le_trans hR₀2 hR))
    (fun R hR ↦ hderiv R (le_trans hR₀2 hR))
    (fun R hR ↦ hineq R (le_trans hR₀2 hR))

/-- Saint--Venant ODE vanishing with lower-order `R⁻¹` tail:
if `Y(R) ≤ C₁ R^{1/2} (Y'(R))^{1/2} + C₂ R⁻¹` for all `R ≥ 2`, then `Y(R) = 0` for all `R ≥ 2`. -/
theorem saintVenant_sublinear_add_inv_eq_zero {Y Y' : ℝ → ℝ} {C₁ C₂ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hY_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y R)
    (hY'_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y' R)
    (hderiv : ∀ R : ℝ, 2 ≤ R → HasDerivAt Y (Y' R) R)
    (hineq : ∀ R : ℝ, 2 ≤ R →
      Y R ≤ C₁ * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) + C₂ * R⁻¹) :
    ∀ R : ℝ, 2 ≤ R → Y R = 0 := by
  by_contra! hne
  rcases hne with ⟨R₀, hR₀2, hYR₀_ne⟩
  have hYR₀_pos : 0 < Y R₀ := lt_of_le_of_ne (hY_nonneg R₀ hR₀2) (Ne.symm hYR₀_ne)
  have hY_mono2 : MonotoneOn Y (Ici 2) :=
    monotoneOn_of_hasDerivAt_nonneg_Ici hY'_nonneg hderiv
  set R₁ : ℝ := max R₀ (2 * C₂ / Y R₀ + 1)
  have hR₁_ge_R₀ : R₀ ≤ R₁ := le_max_left _ _
  have hR₁2 : 2 ≤ R₁ := le_trans hR₀2 hR₁_ge_R₀
  have hYR₁_ge : Y R₀ ≤ Y R₁ := hY_mono2 hR₀2 hR₁2 hR₁_ge_R₀
  have hYR₁_pos : 0 < Y R₁ := lt_of_lt_of_le hYR₀_pos hYR₁_ge
  have h2C₂_nn : 0 ≤ 2 * C₂ := mul_nonneg zero_le_two hC₂
  have hR₁_ge_one : 1 ≤ R₁ :=
    le_trans (by linarith [div_nonneg h2C₂_nn (le_of_lt hYR₀_pos)]) (le_max_right R₀ _)
  have hsub : ∀ R : ℝ, R₁ ≤ R →
      Y R ≤ (2 * C₁) * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) := by
    intro R hR
    have hR2 : 2 ≤ R := le_trans hR₁2 hR
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans hR₁_ge_one hR)
    have hYR_ge : Y R₀ ≤ Y R := hY_mono2 hR₀2 hR2 (le_trans hR₁_ge_R₀ hR)
    have hR_ge_div : 2 * C₂ / Y R₀ ≤ R := by linarith [le_max_right R₀ (2 * C₂ / Y R₀ + 1)]
    have h2C₂_le : 2 * C₂ ≤ R * Y R₀ := by
      have hmul := (div_le_iff₀ hYR₀_pos).mp hR_ge_div
      linarith
    have hC₂_inv : C₂ * R⁻¹ ≤ Y R / 2 := by
      rw [mul_inv_le_iff₀ hR_pos]
      have hRYR : R * Y R₀ ≤ R * Y R := mul_le_mul_of_nonneg_left hYR_ge (le_of_lt hR_pos)
      linarith
    have h1 := hineq R hR2
    linarith
  exact sublinear_ode_contra hR₁2 (by positivity) hYR₁_pos
    (hY_mono2.mono (Ici_subset_Ici.mpr hR₁2))
    (fun R hR ↦ hY'_nonneg R (le_trans hR₁2 hR))
    (fun R hR ↦ hderiv R (le_trans hR₁2 hR))
    hsub

private lemma quadratic_ode_pointwise {C₁ C₂ R y dy : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hR : 0 < R) (hy : 0 < y) (hdy : 0 ≤ dy)
    (hineq : y ≤ C₁ * dy + C₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt dy) :
    1 ≤ (C₂ ^ 2 * R / y ^ 2 + 4 * C₁ / y) * dy := by
  set x : ℝ := Real.sqrt dy
  set b : ℝ := C₂ * R ^ ((1 : ℝ) / 2)
  set D : ℝ := Real.sqrt (b ^ 2 + 4 * C₁ * y)
  have hx : 0 ≤ x := Real.sqrt_nonneg dy
  have hb : 0 ≤ b := mul_nonneg (le_of_lt hC₂) (Real.rpow_nonneg (le_of_lt hR) _)
  have hD_nonneg : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : D ^ 2 = b ^ 2 + 4 * C₁ * y :=
    Real.sq_sqrt (add_nonneg (sq_nonneg b)
      (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hC₁)) (le_of_lt hy)))
  have hquad : y ≤ C₁ * x ^ 2 + b * x := by
    simpa [x, b, Real.sq_sqrt hdy, mul_assoc] using hineq
  have hD_le : D ≤ 2 * C₁ * x + b := by
    have hsq_le : D ^ 2 ≤ (2 * C₁ * x + b) ^ 2 := by
      rw [hD_sq]
      nlinarith
    exact (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  have hb_le_D : b ≤ D := by
    have hsq_le : b ^ 2 ≤ D ^ 2 := by
      rw [hD_sq]
      linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hC₁) hy]
    exact (abs_le_of_sq_le_sq' (by nlinarith) hD_nonneg).2
  have hy_le_xD : y ≤ x * D := by
    have h4C1_pos : 0 < 4 * C₁ := by positivity
    have h1 : 4 * C₁ * y = (D - b) * (D + b) := by linarith [hD_sq]
    have h2 : (D - b) * (D + b) ≤ (2 * C₁ * x) * (2 * D) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    nlinarith
  have hy2_le : y ^ 2 ≤ dy * (b ^ 2 + 4 * C₁ * y) := by
    calc y ^ 2 ≤ (x * D) ^ 2 := by gcongr
      _ = x ^ 2 * D ^ 2 := by ring
      _ = dy * (b ^ 2 + 4 * C₁ * y) := by rw [Real.sq_sqrt hdy, hD_sq]
  have hb2 : b ^ 2 = C₂ ^ 2 * R := by
    dsimp [b]
    rw [mul_pow, ← Real.rpow_natCast (R ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (le_of_lt hR)]
    norm_num
  rw [hb2] at hy2_le
  have hrew : (C₂ ^ 2 * R / y ^ 2 + 4 * C₁ / y) * dy =
      (dy * (C₂ ^ 2 * R + 4 * C₁ * y)) / y ^ 2 := by
    field_simp
  rw [hrew, one_le_div (sq_pos_of_pos hy)]
  exact hy2_le

/-- Saint--Venant ODE vanishing for polynomial growth `\eqref{eq: differential_inequality}`:
if `Y(R) ≤ C₁ Y'(R) + C₂ R^{1/2} (Y'(R))^{1/2}`, `Y'(R) ≤ Y(R + 2)`, and `Y(R) ≤ C₀ R^α`
for all `R ≥ 2`, then `Y(R) = 0` for all `R ≥ 2`. -/
theorem saintVenant_polyGrowth_eq_zero {Y Y' : ℝ → ℝ} {C₁ C₂ C₀ α : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₀ : 0 < C₀)
    (hY_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y R)
    (hY'_nonneg : ∀ R : ℝ, 2 ≤ R → 0 ≤ Y' R)
    (hderiv : ∀ R : ℝ, 2 ≤ R → HasDerivAt Y (Y' R) R)
    (hY'_le : ∀ R : ℝ, 2 ≤ R → Y' R ≤ Y (R + 2))
    (hineq : ∀ R : ℝ, 2 ≤ R →
      Y R ≤ C₁ * Y' R + C₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R))
    (hpoly : ∀ R : ℝ, 2 ≤ R → Y R ≤ C₀ * R ^ α) :
    ∀ R : ℝ, 2 ≤ R → Y R = 0 := by
  by_contra! hne
  rcases hne with ⟨R₁, hR₁2, hYR₁_ne⟩
  have hYR₁_pos : 0 < Y R₁ := lt_of_le_of_ne (hY_nonneg R₁ hR₁2) (Ne.symm hYR₁_ne)
  have hY_mono2 : MonotoneOn Y (Ici 2) :=
    monotoneOn_of_hasDerivAt_nonneg_Ici hY'_nonneg hderiv
  have hY_unbdd : ∀ M : ℝ, ∃ R : ℝ, R₁ ≤ R ∧ M ≤ Y R := by
    intro M
    by_contra! hbdd
    set B : ℝ := max 1 M
    have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hY_le_B : ∀ R : ℝ, R₁ ≤ R → Y R ≤ B := fun R hR ↦
      le_trans (le_of_lt (hbdd R hR)) (le_max_right _ _)
    have hsub : ∀ R : ℝ, R₁ ≤ R →
        Y R ≤ (C₁ * Real.sqrt B + C₂) * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) := by
      intro R hR
      have hR2 : 2 ≤ R := le_trans hR₁2 hR
      have hR_ge1 : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
      have hdy_le_B : Y' R ≤ B := le_trans (hY'_le R hR2) (hY_le_B (R + 2) (by linarith))
      have hdy_sqrt : Y' R ≤ Real.sqrt B * Real.sqrt (Y' R) := by
        calc Y' R = Real.sqrt (Y' R) * Real.sqrt (Y' R) :=
              (Real.mul_self_sqrt (hY'_nonneg R hR2)).symm
          _ ≤ Real.sqrt B * Real.sqrt (Y' R) := by gcongr
      calc Y R ≤ C₁ * Y' R + C₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) := hineq R hR2
        _ ≤ C₁ * (Real.sqrt B * Real.sqrt (Y' R)) * R ^ ((1 : ℝ) / 2) +
              C₂ * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) := by
            have h1 : C₁ * Y' R ≤ C₁ * (Real.sqrt B * Real.sqrt (Y' R)) * R ^ ((1 : ℝ) / 2) := by
              calc C₁ * Y' R ≤ C₁ * (Real.sqrt B * Real.sqrt (Y' R)) := by gcongr
                _ ≤ C₁ * (Real.sqrt B * Real.sqrt (Y' R)) * R ^ ((1 : ℝ) / 2) :=
                  le_mul_of_one_le_right (by positivity) hR_ge1
            linarith
        _ = (C₁ * Real.sqrt B + C₂) * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) := by ring
    exact sublinear_ode_contra hR₁2 (by positivity) hYR₁_pos
      (hY_mono2.mono (Ici_subset_Ici.mpr hR₁2))
      (fun R hR ↦ hY'_nonneg R (le_trans hR₁2 hR))
      (fun R hR ↦ hderiv R (le_trans hR₁2 hR))
      hsub
  set M : ℝ := max 1 (4 * C₂ ^ 2)
  rcases hY_unbdd M with ⟨R₀, hR₀_ge, hYR₀_ge⟩
  have hR₀2 : 2 ≤ R₀ := le_trans hR₁2 hR₀_ge
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdouble : ∀ R : ℝ, R₀ ≤ R → Real.exp (R / (8 * C₁)) * Y R ≤ Y (2 * R) := by
    intro R hR
    have hR2 : 2 ≤ R := le_trans hR₀2 hR
    have hR_pos : 0 < R := by linarith
    have hYR_ge_M : M ≤ Y R := le_trans hYR₀_ge (hY_mono2 hR₀2 hR2 hR)
    have hY_ge_M : ∀ s : ℝ, R ≤ s → M ≤ Y s := fun s hs ↦
      le_trans hYR_ge_M (hY_mono2 hR2 (le_trans hR2 hs) hs)
    have hY_pos_s : ∀ s : ℝ, R ≤ s → 0 < Y s := fun s hs ↦ lt_of_lt_of_le hM_pos (hY_ge_M s hs)
    let H : ℝ → ℝ := fun s ↦ -(2 * C₂ ^ 2 * R / Y s) + 4 * C₁ * Real.log (Y s)
    let H' : ℝ → ℝ := fun s ↦ (2 * C₂ ^ 2 * R / (Y s) ^ 2 + 4 * C₁ / Y s) * Y' s
    have hH_deriv : ∀ s : ℝ, R ≤ s → HasDerivAt H (H' s) s := by
      intro s hs
      have hs2 : 2 ≤ s := le_trans hR2 hs
      have hYs_ne : Y s ≠ 0 := ne_of_gt (hY_pos_s s hs)
      have h1 : HasDerivAt (fun t ↦ -(2 * C₂ ^ 2 * R / Y t))
          (2 * C₂ ^ 2 * R / (Y s) ^ 2 * Y' s) s := by
        have hinv := ((hderiv s hs2).inv hYs_ne).const_mul (-(2 * C₂ ^ 2 * R))
        convert hinv using 1
        · ext t; simp [div_eq_mul_inv]
        · field_simp
      have h2 : HasDerivAt (fun t ↦ 4 * C₁ * Real.log (Y t)) (4 * C₁ / Y s * Y' s) s := by
        convert ((hderiv s hs2).log hYs_ne).const_mul (4 * C₁) using 1
        field_simp
      convert h1.add h2 using 1
      dsimp [H']; ring
    have hH'_ge_one : ∀ s ∈ Icc R (2 * R), 1 ≤ H' s := by
      intro s hs
      have hs2 : 2 ≤ s := le_trans hR2 hs.1
      have hs_pos : 0 < s := by linarith
      have hYs_pos : 0 < Y s := hY_pos_s s hs.1
      have hdy_nonneg : 0 ≤ Y' s := hY'_nonneg s hs2
      have hpt := quadratic_ode_pointwise hC₁ hC₂ hs_pos hYs_pos hdy_nonneg (hineq s hs2)
      have hle : C₂ ^ 2 * s / (Y s) ^ 2 + 4 * C₁ / Y s ≤
          2 * C₂ ^ 2 * R / (Y s) ^ 2 + 4 * C₁ / Y s := by
        have hnum : C₂ ^ 2 * s ≤ 2 * C₂ ^ 2 * R := by
          calc C₂ ^ 2 * s ≤ C₂ ^ 2 * (2 * R) := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg C₂)
            _ = 2 * C₂ ^ 2 * R := by ring
        have hdiv : C₂ ^ 2 * s / (Y s) ^ 2 ≤ 2 * C₂ ^ 2 * R / (Y s) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
        linarith
      calc (1 : ℝ) ≤ (C₂ ^ 2 * s / (Y s) ^ 2 + 4 * C₁ / Y s) * Y' s := hpt
        _ ≤ H' s := mul_le_mul_of_nonneg_right hle hdy_nonneg
    have hR_le_2R : R ≤ 2 * R := by linarith
    have hcont_H : ContinuousOn H (Icc R (2 * R)) := fun s hs ↦
      (hH_deriv s hs.1).continuousAt.continuousWithinAt
    have hint_H' : IntervalIntegrable H' volume R (2 * R) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR_le_2R]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hcont_H
        (fun s hs ↦ hH_deriv s (le_of_lt hs.1))
        (fun s hs ↦ le_trans zero_le_one (hH'_ge_one s ⟨le_of_lt hs.1, le_of_lt hs.2⟩))
    have hftc : ∫ s in R..(2 * R), H' s = H (2 * R) - H R :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_le_2R hcont_H
        (fun s hs ↦ hH_deriv s (le_of_lt hs.1)) hint_H'
    have hmono_int : ∫ s in R..(2 * R), (1 : ℝ) ≤ ∫ s in R..(2 * R), H' s :=
      intervalIntegral.integral_mono_on hR_le_2R intervalIntegrable_const hint_H' hH'_ge_one
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, hftc] at hmono_int
    have h2R_sub_R : 2 * R - R = R := by ring
    rw [h2R_sub_R] at hmono_int
    have hinv_diff : 2 * C₂ ^ 2 * R * (1 / Y R - 1 / Y (2 * R)) ≤ R / 2 := by
      have h2R_pos : 0 < Y (2 * R) := hY_pos_s (2 * R) hR_le_2R
      have hYR_ge_4C2 : 4 * C₂ ^ 2 ≤ Y R := le_trans (le_max_right _ _) hYR_ge_M
      have h1_le : 1 / Y R - 1 / Y (2 * R) ≤ 1 / (4 * C₂ ^ 2) := by
        have h1 : 1 / Y R ≤ 1 / (4 * C₂ ^ 2) := one_div_le_one_div_of_le (by positivity) hYR_ge_4C2
        have h2 : 0 ≤ 1 / Y (2 * R) := one_div_nonneg.mpr (le_of_lt h2R_pos)
        linarith
      calc 2 * C₂ ^ 2 * R * (1 / Y R - 1 / Y (2 * R))
          ≤ 2 * C₂ ^ 2 * R * (1 / (4 * C₂ ^ 2)) := by gcongr
        _ = R / 2 := by field_simp; ring
    have hH_diff : H (2 * R) - H R = 2 * C₂ ^ 2 * R * (1 / Y R - 1 / Y (2 * R)) +
        4 * C₁ * (Real.log (Y (2 * R)) - Real.log (Y R)) := by
      dsimp [H]; ring
    rw [hH_diff] at hmono_int
    have hlog_ge : R / (8 * C₁) ≤ Real.log (Y (2 * R)) - Real.log (Y R) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hexp_le : Real.exp (R / (8 * C₁)) ≤ Y (2 * R) / Y R := by
      rw [← Real.log_div (ne_of_gt (hY_pos_s (2 * R) hR_le_2R))
        (ne_of_gt (hY_pos_s R le_rfl))] at hlog_ge
      calc Real.exp (R / (8 * C₁)) ≤ Real.exp (Real.log (Y (2 * R) / Y R)) :=
            Real.exp_le_exp.mpr hlog_ge
        _ = Y (2 * R) / Y R :=
            Real.exp_log (div_pos (hY_pos_s (2 * R) hR_le_2R) (hY_pos_s R le_rfl))
    exact (le_div_iff₀ (hY_pos_s R le_rfl)).mp hexp_le
  set S : ℝ := max R₀ (8 * C₁)
  have hS_ge_R₀ : R₀ ≤ S := le_max_left _ _
  have hS2 : 2 ≤ S := le_trans hR₀2 hS_ge_R₀
  have hS_div : 1 ≤ S / (8 * C₁) := (one_le_div (by positivity)).mpr (le_max_right _ _)
  have hYS_pos : 0 < Y S := lt_of_lt_of_le hM_pos (le_trans hYR₀_ge (hY_mono2 hR₀2 hS2 hS_ge_R₀))
  have hind : ∀ k : ℕ, Real.exp ((2 : ℝ) ^ k - 1) * Y S ≤ Y ((2 : ℝ) ^ k * S) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hRk_ge_R₀ : R₀ ≤ (2 : ℝ) ^ k * S := by nlinarith
      have hstep_k := hdouble ((2 : ℝ) ^ k * S) hRk_ge_R₀
      have hexp_ge : Real.exp ((2 : ℝ) ^ k) ≤ Real.exp ((2 : ℝ) ^ k * S / (8 * C₁)) := by
        apply Real.exp_le_exp.mpr
        calc (2 : ℝ) ^ k = (2 : ℝ) ^ k * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ k * (S / (8 * C₁)) := by gcongr
          _ = (2 : ℝ) ^ k * S / (8 * C₁) := by ring
      have h2_succ : (2 : ℝ) ^ (k + 1) * S = 2 * ((2 : ℝ) ^ k * S) := by ring
      rw [h2_succ]
      calc Real.exp ((2 : ℝ) ^ (k + 1) - 1) * Y S
          = Real.exp ((2 : ℝ) ^ k) * (Real.exp ((2 : ℝ) ^ k - 1) * Y S) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; ring
        _ ≤ Real.exp ((2 : ℝ) ^ k * S / (8 * C₁)) * Y ((2 : ℝ) ^ k * S) := by
            apply mul_le_mul hexp_ge ih (by positivity) (Real.exp_nonneg _)
        _ ≤ Y (2 * ((2 : ℝ) ^ k * S)) := hstep_k
  set N : ℕ := Nat.ceil (max α 0)
  have hα_le_N : α ≤ (N : ℝ) := le_trans (le_max_left α 0) (Nat.le_ceil _)
  have hlimit := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N
  have hC_pos : 0 < (Y S * Real.exp (-1)) / (C₀ * S ^ (N : ℝ)) := by positivity
  rw [Metric.tendsto_atTop] at hlimit
  rcases hlimit ((Y S * Real.exp (-1)) / (C₀ * S ^ (N : ℝ))) hC_pos with ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
  have h2k_gt_B : B ≤ (2 : ℝ) ^ k := by
    have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast Nat.lt_two_pow_self.le
    linarith [le_max_left B 0]
  have hdist := hB ((2 : ℝ) ^ k) h2k_gt_B
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have h2kS_ge2 : 2 ≤ (2 : ℝ) ^ k * S := by nlinarith
  have hpoly_k := hpoly ((2 : ℝ) ^ k * S) h2kS_ge2
  have hpow_le : ((2 : ℝ) ^ k * S) ^ α ≤ ((2 : ℝ) ^ k * S) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hα_le_N
  have hcomb : Real.exp ((2 : ℝ) ^ k - 1) * Y S ≤ C₀ * ((2 : ℝ) ^ k) ^ N * S ^ (N : ℝ) := by
    calc Real.exp ((2 : ℝ) ^ k - 1) * Y S ≤ Y ((2 : ℝ) ^ k * S) := hind k
      _ ≤ C₀ * ((2 : ℝ) ^ k * S) ^ α := hpoly_k
      _ ≤ C₀ * ((2 : ℝ) ^ k * S) ^ (N : ℝ) := by gcongr
      _ = C₀ * ((2 : ℝ) ^ k) ^ N * S ^ (N : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast, Real.rpow_natCast]
          ring
  have hexp_split : Real.exp ((2 : ℝ) ^ k - 1) * Y S =
      (Y S * Real.exp (-1)) * Real.exp ((2 : ℝ) ^ k) := by
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [hexp_split] at hcomb
  have hlt : ((2 : ℝ) ^ k) ^ N * Real.exp (-((2 : ℝ) ^ k)) * (C₀ * S ^ (N : ℝ)) <
      Y S * Real.exp (-1) :=
    (lt_div_iff₀ (by positivity)).mp hdist
  have hcancel : (Y S * Real.exp (-1)) * Real.exp ((2 : ℝ) ^ k) * Real.exp (-((2 : ℝ) ^ k)) =
      Y S * Real.exp (-1) := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hcomb2 : Y S * Real.exp (-1) ≤
      ((2 : ℝ) ^ k) ^ N * Real.exp (-((2 : ℝ) ^ k)) * (C₀ * S ^ (N : ℝ)) := by
    calc Y S * Real.exp (-1)
        = (Y S * Real.exp (-1)) * Real.exp ((2 : ℝ) ^ k) * Real.exp (-((2 : ℝ) ^ k)) := hcancel.symm
      _ ≤ (C₀ * ((2 : ℝ) ^ k) ^ N * S ^ (N : ℝ)) * Real.exp (-((2 : ℝ) ^ k)) := by gcongr
      _ = ((2 : ℝ) ^ k) ^ N * Real.exp (-((2 : ℝ) ^ k)) * (C₀ * S ^ (N : ℝ)) := by ring
  linarith

/-- Non-vanishing counterexample when an additive `O(1)` constant `C'` enters the
differential inequality (`\eqref{eq: I2_estimate_case3}`--
`\eqref{eq: differential_inequality_case3}` in `arXiv:2212.05809`): for any `C : ℝ` and `C' > 0`,
the positive constant function `Y(R) = C'` has derivative `Y'(R) = 0`, satisfies polynomial growth
`Y(R) ≤ C' R^1`, and satisfies `Y(R) ≤ C R^{1/2} (Y'(R))^{1/2} + C'` for all `R ≥ 2`, yet
`Y(R) > 0`. -/
theorem exists_nonzero_const_solution_ode_with_additive_const (C : ℝ) {C' : ℝ}
    (hC' : 0 < C') :
    ∃ Y Y' : ℝ → ℝ,
      (∀ R : ℝ, 2 ≤ R → 0 < Y R) ∧
      (∀ R : ℝ, 2 ≤ R → 0 ≤ Y' R) ∧
      (∀ R : ℝ, 2 ≤ R → HasDerivAt Y (Y' R) R) ∧
      (∀ R : ℝ, 2 ≤ R → Y R ≤ C' * R ^ (1 : ℝ)) ∧
      (∀ R : ℝ, 2 ≤ R →
        Y R ≤ C * R ^ ((1 : ℝ) / 2) * Real.sqrt (Y' R) + C') := by
  refine ⟨fun _ ↦ C', fun _ ↦ 0, fun _ _ ↦ hC', fun _ _ ↦ le_rfl,
    fun R _ ↦ hasDerivAt_const R C', fun R hR ↦ ?_, fun R _ ↦ ?_⟩
  · rw [Real.rpow_one]
    nlinarith
  · simp

end SaintVenantODE

end Papers.arxiv_2212_05809
