/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Z. E. Musielak, "New Role of
   Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems",
   arXiv:2210.09105 (v2), https://arxiv.org/abs/2210.09105, DOI:
   https://doi.org/10.1088/1402-4896/acbdcf. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09105.Oscillators

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Duffing and Sine-Duffing Non-Standard Lagrangians and Erratum 4

Formalization of Section 4.4 of R. Das and Z. E. Musielak, *New Role of Null Lagrangians in
Derivation of Equations of Motion for Dynamical Systems* (`arXiv:2210.09105v2`,
`HO_rd_zm_v12.tex`, lines 633–641), covering the classical and sine-Duffing gauges, null
Lagrangians, damped zeroth-order Bateman reduction bounds, the undamped exact reduction, and the
counterexample/repair for Erratum 4.

## Main declarations

* **Classical Duffing oscillator**: `Papers.arxiv_2210_09105.duffingNullLagrangian`,
  `Papers.arxiv_2210_09105.duffingGauge`,
  `Papers.arxiv_2210_09105.duffingGauge_totalTimeDeriv_eq`,
  `Papers.arxiv_2210_09105.duffingGauge_solves_ode`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_duffingNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.dampedDuffing_zeroth_order_residual_le`,
  `Papers.arxiv_2210_09105.dampedDuffing_undamped_eq_zero_iff`.
* **Erratum 4 & repaired sine-Duffing oscillator**:
  `Papers.arxiv_2210_09105.sineDuffingErratumDeriv`,
  `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_ode`,
  `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_fails`,
  `Papers.arxiv_2210_09105.erratum_sineDuffing_extra_gamma_witness`,
  `Papers.arxiv_2210_09105.sineDuffingNullLagrangian`,
  `Papers.arxiv_2210_09105.sineDuffingGauge`,
  `Papers.arxiv_2210_09105.sineDuffingGauge_totalTimeDeriv_eq`,
  `Papers.arxiv_2210_09105.sineDuffingGauge_solves_ode`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_sineDuffingNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.dampedSineDuffing_zeroth_order_residual_le`,
  `Papers.arxiv_2210_09105.dampedSineDuffing_undamped_eq_zero_iff`.

## Source correspondence & errata

`HO_rd_zm_v12.tex` (`arXiv:2210.09105v2`, Section 4.4,
lines 633–641):
* **Erratum 4 (line 639)**: The sine-Duffing null Lagrangian is printed with radicand
  `-4 γ₀ cos(a x) + γ₀ β x^4 + a c₁`, carrying a spurious factor `γ₀` on `β x^4`. The gauge
  derivative `sineDuffingErratumDeriv` satisfies `-ψ'/ψ^3 = γ₀ sin(ax) + (γ₀ β / a) x^3`, failing
  `γ₀ sin(ax) + β x^3` whenever `(γ₀ - a) β x^3 ≠ 0` (`erratum_sineDuffing_extra_gamma_fails`,
  `erratum_sineDuffing_extra_gamma_witness`). Replacing `γ₀ β x^4` with `a β x^4` recovers the
  exact gauge ODE and zeroth-order Bateman reduction bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2210_09105

section DuffingOscillators

private lemma duffing_gauge_sqrt_inv_ode {D : ℝ → ℝ} {c d x : ℝ} (hc : c ≠ 0)
    (hD : HasDerivAt D d x) (hD_pos : 0 < D x) :
    -deriv (fun y ↦ c / Real.sqrt (D y)) x / (c / Real.sqrt (D x)) ^ 3 = d / (2 * c ^ 2) := by
  have hSne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hd : HasDerivAt (fun y ↦ c / Real.sqrt (D y))
      (-c * d / (2 * D x * Real.sqrt (D x))) x := by
    refine ((hasDerivAt_const x c).fun_div (hD.sqrt hD_pos.ne') hSne).congr_deriv ?_
    field_simp; rw [Real.sq_sqrt hD_pos.le]; ring
  rw [hd.deriv]; field_simp; rw [Real.sq_sqrt hD_pos.le]

/-- Null Lagrangian `√2 * v / √(2 * γ₀ * x^2 + β * x^4 + c₁)` for the Duffing oscillator. -/
noncomputable def duffingNullLagrangian (γ₀ β c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt 2 * p.1 / Real.sqrt (2 * γ₀ * p.2.1 ^ 2 + β * p.2.1 ^ 4 + c₁)

/-- Integral gauge `∫ ξ in x₀..q, √2 / √(2 * γ₀ * ξ^2 + β * ξ^4 + c₁)` for Duffing. -/
noncomputable def duffingGauge (x₀ γ₀ β c₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ξ in x₀..p.1, Real.sqrt 2 / Real.sqrt (2 * γ₀ * ξ ^ 2 + β * ξ ^ 4 + c₁)

/-- Definitional unfolding of `duffingNullLagrangian`. -/
theorem duffingNullLagrangian_def (γ₀ β c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    duffingNullLagrangian γ₀ β c₁ p =
      Real.sqrt 2 * p.1 / Real.sqrt (2 * γ₀ * p.2.1 ^ 2 + β * p.2.1 ^ 4 + c₁) := rfl

/-- Definitional unfolding of `duffingGauge`. -/
theorem duffingGauge_def (x₀ γ₀ β c₁ : ℝ) (p : ℝ × ℝ) :
    duffingGauge x₀ γ₀ β c₁ p =
      ∫ ξ in x₀..p.1, Real.sqrt 2 / Real.sqrt (2 * γ₀ * ξ ^ 2 + β * ξ ^ 4 + c₁) := rfl

@[simp] theorem duffingNullLagrangian_zero_vel (γ₀ β c₁ x t : ℝ) :
    duffingNullLagrangian γ₀ β c₁ (0, x, t) = 0 := by simp [duffingNullLagrangian_def]

@[simp] theorem duffingGauge_base (x₀ γ₀ β c₁ s : ℝ) :
    duffingGauge x₀ γ₀ β c₁ (x₀, s) = 0 := by simp [duffingGauge_def]

@[simp] theorem partialSnd_duffingGauge (x₀ γ₀ β c₁ : ℝ) (p : ℝ × ℝ) :
    partialSnd (duffingGauge x₀ γ₀ β c₁) p = 0 := by rw [partialSnd_def]; simp [duffingGauge_def]

private lemma duffingD_hasDerivAt (γ₀ β c₁ q : ℝ) :
    HasDerivAt (fun y ↦ 2 * γ₀ * y ^ 2 + β * y ^ 4 + c₁) (4 * γ₀ * q + 4 * β * q ^ 3) q :=
  ((((hasDerivAt_pow 2 q).const_mul (2 * γ₀)).add
    ((hasDerivAt_pow 4 q).const_mul β)).add_const c₁).congr_deriv (by ring)

/-- `duffingGauge` is `C³` in position with total time derivative `duffingNullLagrangian`. -/
theorem duffingGauge_totalTimeDeriv_eq {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ β c₁ : ℝ} (hx₀ : x₀ ∈ I) (hpos : ∀ ξ ∈ I, 0 < 2 * γ₀ * ξ ^ 2 + β * ξ ^ 4 + c₁) :
    ContDiffOn ℝ 3 (fun q ↦ duffingGauge x₀ γ₀ β c₁ (q, 0)) I ∧
      ∀ v q s : ℝ, q ∈ I →
        TauCeti.totalTimeDeriv (duffingGauge x₀ γ₀ β c₁) v q s =
          duffingNullLagrangian γ₀ β c₁ (v, q, s) := by
  have hD : ContDiffOn ℝ 2 (fun q ↦ 2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁) I :=
    (((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 4))).add contDiff_const).contDiffOn
  have h := invSqrtGauge_totalTimeDeriv_eq hI hIc hD hpos (c := Real.sqrt 2) hx₀
  have hG : duffingGauge x₀ γ₀ β c₁ = fun p : ℝ × ℝ ↦
      ∫ ξ in x₀..p.1, Real.sqrt 2 / Real.sqrt (2 * γ₀ * ξ ^ 2 + β * ξ ^ 4 + c₁) :=
    funext fun p ↦ duffingGauge_def x₀ γ₀ β c₁ p
  refine ⟨by simpa [duffingGauge_def] using h.1, fun v q s hq ↦ ?_⟩
  rw [hG, h.2 v q s hq, duffingNullLagrangian_def]

/-- Pointwise Duffing gauge ODE `-ψ'(q) / ψ(q)^3 = γ₀ * q + β * q^3`. -/
theorem duffingGauge_solves_ode {γ₀ β c₁ q : ℝ} (hq : 0 < 2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁) :
    -deriv (fun y ↦ Real.sqrt 2 / Real.sqrt (2 * γ₀ * y ^ 2 + β * y ^ 4 + c₁)) q /
        (Real.sqrt 2 / Real.sqrt (2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁)) ^ 3 =
      γ₀ * q + β * q ^ 3 := by
  rw [duffing_gauge_sqrt_inv_ode (by positivity) (duffingD_hasDerivAt γ₀ β c₁ q) hq,
    Real.sq_sqrt (by norm_num)]; ring

/-- Nullity of `duffingNullLagrangian γ₀ β c₁` along differentiable trajectories. -/
theorem eulerLagrange1D_duffingNullLagrangian_eq_zero {γ₀ β c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hpos : 0 < 2 * γ₀ * x t ^ 2 + β * x t ^ 4 + c₁) :
    TauCeti.eulerLagrange1D (duffingNullLagrangian γ₀ β c₁) x t = 0 := by
  have heq : duffingNullLagrangian γ₀ β c₁ =
      fun (v, q, _) ↦ Real.sqrt 2 * v / Real.sqrt (2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁) := by
    ext ⟨v, q, s⟩; rfl
  rw [heq]; exact eulerLagrange1D_vel_mul_div_sqrt (duffingD_hasDerivAt γ₀ β c₁ (x t)) hpos hx

/-- Damped Duffing oscillator zeroth-order reduction bound for `duffingGauge`. -/
theorem dampedDuffing_zeroth_order_residual_le {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ β c₁ b : ℝ} (hx₀ : x₀ ∈ I)
    (hpos : ∀ q ∈ I, 0 < 2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    let Φ₀ : ℝ → ℝ := fun q ↦ duffingGauge x₀ γ₀ β c₁ (q, 0)
    let r : ℝ := Real.sqrt 2 / Real.sqrt (2 * γ₀ * x t ^ 2 + β * x t ^ 4 + c₁)
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + (γ₀ * x t + β * x t ^ 3))| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  have h := dampedNSLagrangian_invSqrtGauge_zeroth_order_le hI hIc
    ((((contDiff_const.mul (contDiff_id.pow 2)).add
      (contDiff_const.mul (contDiff_id.pow 4))).add contDiff_const).contDiffOn)
    hpos (c := Real.sqrt 2) (by positivity) hx₀ (f := fun q ↦ γ₀ * q + β * q ^ 3) (γ₀ := 1)
    (b := b) hx hxt (duffingD_hasDerivAt γ₀ β c₁ (x t))
    (by rw [Real.sq_sqrt (by norm_num)]; field_simp; ring)
  simpa [duffingGauge_def] using h

/-- Undamped (`b = 0`) Duffing specialization: `eulerLagrange1D (dampedNSLagrangian Φ₀ 0) x t = 0`
is equivalent to `x'' t + (γ₀ * x t + β * x t ^ 3) = 0`. -/
theorem dampedDuffing_undamped_eq_zero_iff {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ β c₁ : ℝ} (hx₀ : x₀ ∈ I)
    (hpos : ∀ q ∈ I, 0 < 2 * γ₀ * q ^ 2 + β * q ^ 4 + c₁)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D (dampedNSLagrangian (fun q ↦ duffingGauge x₀ γ₀ β c₁ (q, 0)) 0) x t =
        0 ↔
      deriv (deriv x) t + (γ₀ * x t + β * x t ^ 3) = 0 := by
  have hbd := dampedDuffing_zeroth_order_residual_le hI hIc hx₀ hpos (b := 0) hx hxt
  dsimp only at hbd
  simp only [abs_zero, zero_mul, abs_nonpos_iff, sub_eq_zero, add_zero] at hbd
  set r : ℝ := Real.sqrt 2 / Real.sqrt (2 * γ₀ * x t ^ 2 + β * x t ^ 4 + c₁)
  have hr_ne : r ≠ 0 := div_ne_zero (by positivity) (Real.sqrt_pos.mpr (hpos (x t) hxt)).ne'
  have hfac_ne : Real.sqrt (1 + (r * deriv x t) ^ 2) / (Real.exp 0 * r) ≠ 0 :=
    div_ne_zero (by positivity) (mul_ne_zero (Real.exp_ne_zero _) hr_ne)
  rw [← hbd]
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hfac_ne⟩

/-- Erroneous sine-Duffing gauge derivative carrying a spurious `γ₀` on `β * x^4`. -/
noncomputable def sineDuffingErratumDeriv (a γ₀ β c₁ x : ℝ) : ℝ :=
  Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * x) + γ₀ * β * x ^ 4 + a * c₁)

/-- Definitional unfolding of `sineDuffingErratumDeriv`. -/
theorem sineDuffingErratumDeriv_def (a γ₀ β c₁ x : ℝ) :
    sineDuffingErratumDeriv a γ₀ β c₁ x =
      Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * x) + γ₀ * β * x ^ 4 + a * c₁) :=
  rfl

private lemma sineDuffingErratumD_hasDerivAt (a γ₀ β c₁ q : ℝ) :
    HasDerivAt (fun y ↦ -4 * γ₀ * Real.cos (a * y) + γ₀ * β * y ^ 4 + a * c₁)
      (4 * a * γ₀ * Real.sin (a * q) + 4 * γ₀ * β * q ^ 3) q := by
  have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * q)) q := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (a * q)).comp q ((hasDerivAt_id q).const_mul a)
  exact (((hcos.const_mul (-4 * γ₀)).add
    ((hasDerivAt_pow 4 q).const_mul (γ₀ * β))).add_const (a * c₁)).congr_deriv (by ring)

/-- Exact gauge ODE satisfied by `sineDuffingErratumDeriv`. -/
theorem erratum_sineDuffing_extra_gamma_ode {a γ₀ β c₁ x : ℝ} (ha : 0 < a)
    (hpos : 0 < -4 * γ₀ * Real.cos (a * x) + γ₀ * β * x ^ 4 + a * c₁) :
    -deriv (sineDuffingErratumDeriv a γ₀ β c₁) x / sineDuffingErratumDeriv a γ₀ β c₁ x ^ 3 =
      γ₀ * Real.sin (a * x) + (γ₀ * β / a) * x ^ 3 := by
  have heq : sineDuffingErratumDeriv a γ₀ β c₁ = fun y ↦ Real.sqrt (2 * a) /
      Real.sqrt (-4 * γ₀ * Real.cos (a * y) + γ₀ * β * y ^ 4 + a * c₁) := funext fun y ↦ rfl
  rw [heq, duffing_gauge_sqrt_inv_ode (Real.sqrt_pos.mpr (by linarith)).ne'
    (sineDuffingErratumD_hasDerivAt a γ₀ β c₁ x) hpos, Real.sq_sqrt (by linarith)]
  field_simp; ring

/-- Disproof of the sine-Duffing radicand with extraneous `γ₀` when `(γ₀ - a) * β * x ^ 3 ≠ 0`. -/
theorem erratum_sineDuffing_extra_gamma_fails {a γ₀ β c₁ x : ℝ} (ha : 0 < a)
    (hpos : 0 < -4 * γ₀ * Real.cos (a * x) + γ₀ * β * x ^ 4 + a * c₁)
    (hne : (γ₀ - a) * β * x ^ 3 ≠ 0) :
    -deriv (sineDuffingErratumDeriv a γ₀ β c₁) x / sineDuffingErratumDeriv a γ₀ β c₁ x ^ 3 ≠
      γ₀ * Real.sin (a * x) + β * x ^ 3 := by
  rw [erratum_sineDuffing_extra_gamma_ode ha hpos]; intro h
  have hdiff : (γ₀ - a) * β * x ^ 3 / a = 0 := by
    have h1 : (γ₀ * β / a) * x ^ 3 = β * x ^ 3 := by linarith
    field_simp at h1 ⊢; linarith
  exact hne (div_eq_zero_iff.mp hdiff |>.resolve_right ha.ne')

/-- Witness for `erratum_sineDuffing_extra_gamma_fails` at `a=1, γ₀=2, β=1, c₁=10, x=1`. -/
theorem erratum_sineDuffing_extra_gamma_witness :
    0 < -4 * 2 * Real.cos (1 * 1) + 2 * 1 * (1 : ℝ) ^ 4 + 1 * 10 ∧
      -deriv (sineDuffingErratumDeriv 1 2 1 10) 1 / sineDuffingErratumDeriv 1 2 1 10 1 ^ 3 ≠
        2 * Real.sin (1 * 1) + 1 * (1 : ℝ) ^ 3 := by
  have hpos : (0 : ℝ) < -4 * 2 * Real.cos (1 * 1) + 2 * 1 * (1 : ℝ) ^ 4 + 1 * 10 := by
    linarith [Real.cos_le_one (1 * 1)]
  exact ⟨hpos, erratum_sineDuffing_extra_gamma_fails one_pos hpos (by norm_num)⟩

/-- Repaired null Lagrangian `√(2a) * v / √(-4 γ₀ cos(ax) + a β x^4 + a c₁)` for sine-Duffing. -/
noncomputable def sineDuffingNullLagrangian (a γ₀ β c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * a) * p.1 /
    Real.sqrt (-4 * γ₀ * Real.cos (a * p.2.1) + a * β * p.2.1 ^ 4 + a * c₁)

/-- Repaired integral gauge for the sine-Duffing oscillator. -/
noncomputable def sineDuffingGauge (x₀ a γ₀ β c₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ξ in x₀..p.1,
    Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * ξ) + a * β * ξ ^ 4 + a * c₁)

/-- Definitional unfolding of `sineDuffingNullLagrangian`. -/
theorem sineDuffingNullLagrangian_def (a γ₀ β c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    sineDuffingNullLagrangian a γ₀ β c₁ p =
      Real.sqrt (2 * a) * p.1 /
        Real.sqrt (-4 * γ₀ * Real.cos (a * p.2.1) + a * β * p.2.1 ^ 4 + a * c₁) := rfl

/-- Definitional unfolding of `sineDuffingGauge`. -/
theorem sineDuffingGauge_def (x₀ a γ₀ β c₁ : ℝ) (p : ℝ × ℝ) :
    sineDuffingGauge x₀ a γ₀ β c₁ p =
      ∫ ξ in x₀..p.1,
        Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * ξ) + a * β * ξ ^ 4 + a * c₁) :=
  rfl

@[simp] theorem sineDuffingNullLagrangian_zero_vel (a γ₀ β c₁ x t : ℝ) :
    sineDuffingNullLagrangian a γ₀ β c₁ (0, x, t) = 0 := by simp [sineDuffingNullLagrangian_def]

@[simp] theorem sineDuffingGauge_base (x₀ a γ₀ β c₁ s : ℝ) :
    sineDuffingGauge x₀ a γ₀ β c₁ (x₀, s) = 0 := by simp [sineDuffingGauge_def]

@[simp] theorem partialSnd_sineDuffingGauge (x₀ a γ₀ β c₁ : ℝ) (p : ℝ × ℝ) :
    partialSnd (sineDuffingGauge x₀ a γ₀ β c₁) p = 0 := by
  rw [partialSnd_def]; simp [sineDuffingGauge_def]

private lemma sineDuffingD_hasDerivAt (a γ₀ β c₁ q : ℝ) :
    HasDerivAt (fun y ↦ -4 * γ₀ * Real.cos (a * y) + a * β * y ^ 4 + a * c₁)
      (4 * a * γ₀ * Real.sin (a * q) + 4 * a * β * q ^ 3) q := by
  have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * q)) q := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (a * q)).comp q ((hasDerivAt_id q).const_mul a)
  exact (((hcos.const_mul (-4 * γ₀)).add
    ((hasDerivAt_pow 4 q).const_mul (a * β))).add_const (a * c₁)).congr_deriv (by ring)

/-- `sineDuffingGauge` is `C³` in position with total time derivative `sineDuffingNullLagrangian`.
-/
theorem sineDuffingGauge_totalTimeDeriv_eq {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ a γ₀ β c₁ : ℝ} (hx₀ : x₀ ∈ I)
    (hpos : ∀ ξ ∈ I, 0 < -4 * γ₀ * Real.cos (a * ξ) + a * β * ξ ^ 4 + a * c₁) :
    ContDiffOn ℝ 3 (fun q ↦ sineDuffingGauge x₀ a γ₀ β c₁ (q, 0)) I ∧
      ∀ v q s : ℝ, q ∈ I →
        TauCeti.totalTimeDeriv (sineDuffingGauge x₀ a γ₀ β c₁) v q s =
          sineDuffingNullLagrangian a γ₀ β c₁ (v, q, s) := by
  have hD : ContDiffOn ℝ 2 (fun q ↦ -4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁) I :=
    (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (contDiff_id.pow 4))).add contDiff_const).contDiffOn
  have h := invSqrtGauge_totalTimeDeriv_eq hI hIc hD hpos (c := Real.sqrt (2 * a)) hx₀
  have hG : sineDuffingGauge x₀ a γ₀ β c₁ = fun p : ℝ × ℝ ↦ ∫ ξ in x₀..p.1,
      Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * ξ) + a * β * ξ ^ 4 + a * c₁) :=
    funext fun p ↦ sineDuffingGauge_def x₀ a γ₀ β c₁ p
  refine ⟨by simpa [sineDuffingGauge_def] using h.1, fun v q s hq ↦ ?_⟩
  rw [hG, h.2 v q s hq, sineDuffingNullLagrangian_def]

/-- Repaired pointwise sine-Duffing gauge ODE `-ψ'(q) / ψ(q)^3 = γ₀ * sin(a * q) + β * q^3`. -/
theorem sineDuffingGauge_solves_ode {a γ₀ β c₁ q : ℝ} (ha : 0 < a)
    (hpos : 0 < -4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁) :
    -deriv (fun y ↦ Real.sqrt (2 * a) /
          Real.sqrt (-4 * γ₀ * Real.cos (a * y) + a * β * y ^ 4 + a * c₁)) q /
        (Real.sqrt (2 * a) /
          Real.sqrt (-4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁)) ^ 3 =
      γ₀ * Real.sin (a * q) + β * q ^ 3 := by
  rw [duffing_gauge_sqrt_inv_ode (Real.sqrt_pos.mpr (by linarith)).ne'
    (sineDuffingD_hasDerivAt a γ₀ β c₁ q) hpos, Real.sq_sqrt (by linarith)]; field_simp; ring

/-- Nullity of `sineDuffingNullLagrangian a γ₀ β c₁` along differentiable trajectories. -/
theorem eulerLagrange1D_sineDuffingNullLagrangian_eq_zero {a γ₀ β c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t)
    (hpos : 0 < -4 * γ₀ * Real.cos (a * x t) + a * β * x t ^ 4 + a * c₁) :
    TauCeti.eulerLagrange1D (sineDuffingNullLagrangian a γ₀ β c₁) x t = 0 := by
  have heq : sineDuffingNullLagrangian a γ₀ β c₁ = fun (v, q, _) ↦
      Real.sqrt (2 * a) * v / Real.sqrt (-4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁) := by
    ext ⟨v, q, s⟩; rfl
  rw [heq]
  exact eulerLagrange1D_vel_mul_div_sqrt (sineDuffingD_hasDerivAt a γ₀ β c₁ (x t)) hpos hx

/-- Damped sine-Duffing oscillator zeroth-order reduction bound for `sineDuffingGauge`. -/
theorem dampedSineDuffing_zeroth_order_residual_le {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ a γ₀ β c₁ b : ℝ} (ha : 0 < a) (hx₀ : x₀ ∈ I)
    (hpos : ∀ q ∈ I, 0 < -4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    let Φ₀ : ℝ → ℝ := fun q ↦ sineDuffingGauge x₀ a γ₀ β c₁ (q, 0)
    let r : ℝ :=
      Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * x t) + a * β * x t ^ 4 + a * c₁)
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + (γ₀ * Real.sin (a * x t) + β * x t ^ 3))| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  have h := dampedNSLagrangian_invSqrtGauge_zeroth_order_le hI hIc
    ((((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (contDiff_id.pow 4))).add contDiff_const).contDiffOn)
    hpos (c := Real.sqrt (2 * a)) (Real.sqrt_pos.mpr (by linarith)).ne' hx₀
    (f := fun q ↦ γ₀ * Real.sin (a * q) + β * q ^ 3) (γ₀ := 1) (b := b) hx hxt
    (sineDuffingD_hasDerivAt a γ₀ β c₁ (x t))
    (by rw [Real.sq_sqrt (by linarith)]; field_simp; ring)
  simpa [sineDuffingGauge_def] using h

/-- Undamped (`b = 0`) sine-Duffing specialization:
`eulerLagrange1D (dampedNSLagrangian Φ₀ 0) x t = 0` is equivalent to
`x'' t + (γ₀ * Real.sin (a * x t) + β * x t ^ 3) = 0`. -/
theorem dampedSineDuffing_undamped_eq_zero_iff {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ a γ₀ β c₁ : ℝ} (ha : 0 < a) (hx₀ : x₀ ∈ I)
    (hpos : ∀ q ∈ I, 0 < -4 * γ₀ * Real.cos (a * q) + a * β * q ^ 4 + a * c₁)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D
        (dampedNSLagrangian (fun q ↦ sineDuffingGauge x₀ a γ₀ β c₁ (q, 0)) 0) x t = 0 ↔
      deriv (deriv x) t + (γ₀ * Real.sin (a * x t) + β * x t ^ 3) = 0 := by
  have hbd := dampedSineDuffing_zeroth_order_residual_le hI hIc ha hx₀ hpos (b := 0) hx hxt
  dsimp only at hbd
  simp only [abs_zero, zero_mul, abs_nonpos_iff, sub_eq_zero, add_zero] at hbd
  set r : ℝ :=
    Real.sqrt (2 * a) / Real.sqrt (-4 * γ₀ * Real.cos (a * x t) + a * β * x t ^ 4 + a * c₁)
  have hr_ne : r ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (Real.sqrt_pos.mpr (hpos (x t) hxt)).ne'
  have hfac_ne : Real.sqrt (1 + (r * deriv x t) ^ 2) / (Real.exp 0 * r) ≠ 0 :=
    div_ne_zero (by positivity) (mul_ne_zero (Real.exp_ne_zero _) hr_ne)
  rw [← hbd]
  exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hfac_ne⟩

end DuffingOscillators

end Papers.arxiv_2210_09105
