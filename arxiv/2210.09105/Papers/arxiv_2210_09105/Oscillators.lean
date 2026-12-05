/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Z. E. Musielak, "New Role of
   Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems",
   arXiv:2210.09105 (v1), https://arxiv.org/abs/2210.09105, DOI:
   https://doi.org/10.1088/1402-4896/acbdcf. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09105.NonStandardConstruction

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Standard Lagrangians for Harmonic, Sine, and Bateman Oscillators

Formalization of Sections 4.2 and 4.3 of R. Das and Z. E. Musielak, *New Role of Null Lagrangians
in Derivation of Equations of Motion for Dynamical Systems* (`arXiv:2210.09105v1`,
`HO_rd_zm_v12.tex`, lines 564–630), built on `Papers.arxiv_2210_09105.NonStandardConstruction`
and `PaperLib.Analysis.Variational.NullLagrangian` (`TauCeti` namespace).

## Main declarations

* **Integral-gauge & inverse-square-root helpers**:
  `Papers.arxiv_2210_09105.invSqrtGauge_totalTimeDeriv_eq`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_vel_mul_div_sqrt`,
  `Papers.arxiv_2210_09105.dampedNSLagrangian_invSqrtGauge_zeroth_order_le`.
* **Harmonic oscillator & Erratum 3b**:
  `Papers.arxiv_2210_09105.shoGauge`, `Papers.arxiv_2210_09105.shoNullLagrangian`,
  `Papers.arxiv_2210_09105.shoNSLagrangian`,
  `Papers.arxiv_2210_09105.shoNSLagrangianWithConst`,
  `Papers.arxiv_2210_09105.shoGauge_totalTimeDeriv_eq`,
  `Papers.arxiv_2210_09105.shoGauge_solves_ode`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_shoNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_shoNSLagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_shoNSLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.shoNSLagrangian_proposition1_compat`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_shoNSLagrangianWithConst`,
  `Papers.arxiv_2210_09105.erratum_sho_G_additive_const_breaks_el`,
  `Papers.arxiv_2210_09105.erratum_sho_G_additive_const_witness`.
* **Sine oscillator & Erratum 3c**:
  `Papers.arxiv_2210_09105.sineNullLagrangian`, `Papers.arxiv_2210_09105.sineNSLagrangian`,
  `Papers.arxiv_2210_09105.sineGauge`, `Papers.arxiv_2210_09105.sineGauge_totalTimeDeriv_eq`,
  `Papers.arxiv_2210_09105.sineGauge_solves_ode`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_sineNullLagrangian_eq_zero`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_sineNSLagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_sineNSLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.sineNSLagrangian_proposition1_compat`,
  `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_zero_trivial`,
  `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_nonpos_fails`,
  `Papers.arxiv_2210_09105.erratum_sineNSLagrangian_a_neg_witness`.
* **Linear & nonlinear Bateman oscillators (`\label{damped-HOf}`–`\label{taylor-expansion}`)**:
  `Papers.arxiv_2210_09105.dampedNSLagrangian`,
  `Papers.arxiv_2210_09105.dampedNullLagrangian_timeShift_eq`,
  `Papers.arxiv_2210_09105.dampedNullLagrangian_timeShift_general_eq`,
  `Papers.arxiv_2210_09105.dampedNSLagrangian_proposition1_compat`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_dampedNSLagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_dampedNSLagrangian_simplified`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_dampedNSLagrangian_eq_zero_iff`,
  `Papers.arxiv_2210_09105.damped_taylor5_remainder_le`,
  `Papers.arxiv_2210_09105.damped_taylor5_isBigO`,
  `Papers.arxiv_2210_09105.damped_eom_taylor5_remainder_le`,
  `Papers.arxiv_2210_09105.damped_eom_zeroth_order_residual_le`,
  `Papers.arxiv_2210_09105.damped_eom_zeroth_order_isBigO`,
  `Papers.arxiv_2210_09105.linearBateman_zeroth_order_residual_le`,
  `Papers.arxiv_2210_09105.nonlinearBateman_zeroth_order_residual_le`.

## Source correspondence & errata

`HO_rd_zm_v12.tex` (`arXiv:2210.09105v1`, lines 564–630):
`\label{HO}`, and `\label{expanded-eom-damped-oscillator}`.
* **Erratum 3b (line 573)**: Claiming `G = -√(1 + u^2) + c₀` for `\label{HO}` breaks E–L vanishing
  along nontrivial harmonic motions whenever `c₀ ≠ 0` (`erratum_sho_G_additive_const_breaks_el`).
* **Erratum 3c (line 575)**: Stating `a ∈ ℝ` in `\label{HOf}` fails for all `a ≤ 0` over `ℝ`
  since `√a = 0` strips velocity dependence (`erratum_sineNSLagrangian_a_zero_trivial`,
  `erratum_sineNSLagrangian_a_nonpos_fails`).
* Minor typo (line 618): `\phi'` for `\Phi'`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2210_09105

/-! ### 0. Shared Calculus and Integral-Gauge Helpers -/

section SharedHelpers

private lemma hasDerivAt_c_div_sqrt {D : ℝ → ℝ} {c d x : ℝ} (hD : HasDerivAt D d x)
    (hD_pos : 0 < D x) :
    HasDerivAt (fun y ↦ c / Real.sqrt (D y)) (-c * d / (2 * D x * Real.sqrt (D x))) x := by
  have hSne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  refine ((hasDerivAt_const x c).fun_div (hD.sqrt hD_pos.ne') hSne).congr_deriv ?_
  field_simp; rw [Real.sq_sqrt hD_pos.le]; ring

private lemma gauge_sqrt_inv_ode {D : ℝ → ℝ} {c d x : ℝ} (hc : c ≠ 0)
    (hD : HasDerivAt D d x) (hD_pos : 0 < D x) :
    -deriv (fun y ↦ c / Real.sqrt (D y)) x / (c / Real.sqrt (D x)) ^ 3 = d / (2 * c ^ 2) := by
  have hSne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  rw [(hasDerivAt_c_div_sqrt hD hD_pos).deriv]; field_simp; rw [Real.sq_sqrt hD_pos.le]

private lemma eulerLagrange1D_vel_mul_eq_zero {g : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g (x t)) (hx : DifferentiableAt ℝ x t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ v * g q) x t = 0 := by
  have hm_fun : TauCeti.lagrangianMomentum (fun (v, q, _) ↦ v * g q) x = fun s ↦ g (x s) :=
    funext fun s ↦ by
      rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
      exact (by simpa using (hasDerivAt_id (deriv x s)).mul_const (g (x s)) :
        HasDerivAt (fun w ↦ w * g (x s)) (g (x s)) (deriv x s)).deriv
  have hm : HasDerivAt (TauCeti.lagrangianMomentum (fun (v, q, _) ↦ v * g q) x)
      (deriv g (x t) * deriv x t) t := by rw [hm_fun]; exact hg.hasDerivAt.comp t hx.hasDerivAt
  have hp : HasDerivAt (fun q ↦ deriv x t * g q) (deriv x t * deriv g (x t)) (x t) :=
    hg.hasDerivAt.const_mul (deriv x t)
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm.deriv, hp.deriv]; ring

/-- Pointwise Euler–Lagrange nullity of `(v, q, _) ↦ c * v / √(D q)` when `D` is differentiable
and strictly positive at `x t`. -/
theorem eulerLagrange1D_vel_mul_div_sqrt {D : ℝ → ℝ} {c d : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hD : HasDerivAt D d (x t)) (hpos : 0 < D (x t)) (hx : DifferentiableAt ℝ x t) :
    TauCeti.eulerLagrange1D (fun (v, q, _) ↦ c * v / Real.sqrt (D q)) x t = 0 := by
  have heq : (fun (v, q, (_ : ℝ)) ↦ c * v / Real.sqrt (D q)) =
      fun (v, q, _) ↦ v * (c / Real.sqrt (D q)) := by ext ⟨v, q, s⟩; dsimp only; ring
  rw [heq]
  exact eulerLagrange1D_vel_mul_eq_zero (hasDerivAt_c_div_sqrt hD hpos).differentiableAt hx

private lemma contDiffOn_deriv_of_two {n : ℕ} {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ (n + 1 : ℕ) Φ₀ I) : ContDiffOn ℝ n (deriv Φ₀) I := by
  have heq : deriv Φ₀ = fun q ↦ fderiv ℝ Φ₀ q 1 := funext fun q ↦ by simp
  rw [heq]; exact ((hΦ₀.fderiv_of_isOpen hI le_rfl).clm_apply contDiffOn_const).congr fun _ _ ↦ rfl

private lemma gauge_integral_contDiffOn {n : ℕ} {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ n ψ I) {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun q ↦ ∫ ξ in x₀..q, ψ ξ) I ∧
      ∀ q ∈ I, deriv (fun r ↦ ∫ ξ in x₀..r, ψ ξ) q = ψ q := by
  have hcont : ContinuousOn ψ I := hψ.continuousOn
  have hderiv : ∀ q ∈ I, HasDerivAt (fun r ↦ ∫ ξ in x₀..r, ψ ξ) (ψ q) q := fun q hq ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (hIc.ordConnected.uIcc_subset hx₀ hq)).intervalIntegrable)
      (hcont.stronglyMeasurableAtFilter hI q hq) (hcont.continuousAt (hI.mem_nhds hq))
  have hfderiv : ∀ q ∈ I,
      HasFDerivAt (fun r ↦ ∫ ξ in x₀..r, ψ ξ) (ψ q • ContinuousLinearMap.id ℝ ℝ) q :=
    fun q hq ↦ by convert (hderiv q hq).hasFDerivAt using 1; ext; simp
  have hcd : ContDiffOn ℝ (n + 1 : ℕ) (fun q ↦ ∫ ξ in x₀..q, ψ ξ) I := by
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = ((n : ℕ∞) : WithTop ℕ∞) + 1 by simp,
      contDiffOn_succ_iff_fderiv_of_isOpen hI]
    exact ⟨fun q hq ↦ (hfderiv q hq).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top,
      (hψ.smul contDiffOn_const).congr fun q hq ↦ (hfderiv q hq).fderiv⟩
  exact ⟨hcd, fun q hq ↦ (hderiv q hq).deriv⟩

/-- Regularity and total-time-derivative identity for time-independent integral gauges
`Φ(q, s) = ∫ ξ in x₀..q, c / √(D ξ)` over a strictly positive `C^n` denominator `D` on a convex
open interval `I` containing `x₀`. -/
theorem invSqrtGauge_totalTimeDeriv_eq {n : ℕ} {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {D : ℝ → ℝ} (hD : ContDiffOn ℝ n D I) (hD_pos : ∀ ξ ∈ I, 0 < D ξ)
    {x₀ c : ℝ} (hx₀ : x₀ ∈ I) :
    ContDiffOn ℝ (n + 1 : ℕ) (fun q ↦ ∫ ξ in x₀..q, c / Real.sqrt (D ξ)) I ∧
      ∀ v q s : ℝ, q ∈ I →
        TauCeti.totalTimeDeriv
          (fun p : ℝ × ℝ ↦ ∫ ξ in x₀..p.1, c / Real.sqrt (D ξ)) v q s =
          c * v / Real.sqrt (D q) := by
  have hψ : ContDiffOn ℝ n (fun q ↦ c / Real.sqrt (D q)) I :=
    (contDiffOn_const (c := c)).div (hD.sqrt fun ξ hξ ↦ (hD_pos ξ hξ).ne')
      fun ξ hξ ↦ (Real.sqrt_pos.mpr (hD_pos ξ hξ)).ne'
  have hcd := gauge_integral_contDiffOn hI hIc hψ hx₀
  refine ⟨hcd.1, fun v q s hq ↦ ?_⟩
  have hfst : partialFst (fun p : ℝ × ℝ ↦ ∫ ξ in x₀..p.1, c / Real.sqrt (D ξ)) (q, s) =
      c / Real.sqrt (D q) := by
    rw [partialFst_def]; exact hcd.2 q hq
  have hsnd : partialSnd (fun p : ℝ × ℝ ↦ ∫ ξ in x₀..p.1, c / Real.sqrt (D ξ)) (q, s) = 0 := by
    rw [partialSnd_def]; simp
  rw [TauCeti.totalTimeDeriv_def, hfst, hsnd, add_zero, div_mul_eq_mul_div, mul_comm]

private lemma isOpen_pos_locus {f : ℝ → ℝ} (hf : Continuous f) : IsOpen {q : ℝ | 0 < f q} :=
  isOpen_lt continuous_const hf

private lemma hasDerivAt_arsinh_sub_sqrt (u : ℝ) :
    HasDerivAt (fun y ↦ y * Real.arsinh y - Real.sqrt (1 + y ^ 2)) (Real.arsinh u) u := by
  have hS : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  have hsq : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * u) u :=
    ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by simp)
  refine (((hasDerivAt_id u).fun_mul (Real.hasDerivAt_arsinh u)).fun_sub
    (hsq.sqrt (by positivity))).congr_deriv ?_
  simp only [id_eq, one_mul]; field_simp; ring

end SharedHelpers

/-! ### 1. Harmonic and Sine Oscillators -/

section HarmonicAndSineOscillators

/-- Integral gauge `∫ ξ in x₀..q, (√(γ₀ * ξ^2 + c₁))⁻¹` for the harmonic oscillator. -/
noncomputable def shoGauge (x₀ γ₀ c₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ξ in x₀..p.1, (Real.sqrt (γ₀ * ξ ^ 2 + c₁))⁻¹

/-- Null Lagrangian `v / √(γ₀ * x^2 + c₁)` for the simple harmonic oscillator. -/
noncomputable def shoNullLagrangian (γ₀ c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 / Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁)

/-- Non-standard Lagrangian for the simple harmonic oscillator. -/
noncomputable def shoNSLagrangian (γ₀ c₁ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * Real.arsinh (shoNullLagrangian γ₀ c₁ p) -
    Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁) * Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2)

/-- Variant of `shoNSLagrangian` adding a constant `c₀` to `u ↦ -√(1 + u^2)`. -/
noncomputable def shoNSLagrangianWithConst (γ₀ c₁ c₀ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  shoNSLagrangian γ₀ c₁ p + c₀ * Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁)

/-- Definitional unfolding of `shoGauge`. -/
theorem shoGauge_def (x₀ γ₀ c₁ : ℝ) (p : ℝ × ℝ) :
    shoGauge x₀ γ₀ c₁ p = ∫ ξ in x₀..p.1, (Real.sqrt (γ₀ * ξ ^ 2 + c₁))⁻¹ := rfl

/-- Definitional unfolding of `shoNullLagrangian`. -/
theorem shoNullLagrangian_def (γ₀ c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    shoNullLagrangian γ₀ c₁ p = p.1 / Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁) := rfl

/-- Definitional unfolding of `shoNSLagrangian`. -/
theorem shoNSLagrangian_def (γ₀ c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    shoNSLagrangian γ₀ c₁ p = p.1 * Real.arsinh (shoNullLagrangian γ₀ c₁ p) -
      Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁) * Real.sqrt (1 + shoNullLagrangian γ₀ c₁ p ^ 2) := rfl

/-- Definitional unfolding of `shoNSLagrangianWithConst`. -/
theorem shoNSLagrangianWithConst_def (γ₀ c₁ c₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    shoNSLagrangianWithConst γ₀ c₁ c₀ p =
      shoNSLagrangian γ₀ c₁ p + c₀ * Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁) := rfl

@[simp] theorem shoGauge_base (x₀ γ₀ c₁ s : ℝ) : shoGauge x₀ γ₀ c₁ (x₀, s) = 0 := by
  simp [shoGauge_def]

@[simp] theorem partialSnd_shoGauge (x₀ γ₀ c₁ : ℝ) (p : ℝ × ℝ) :
    partialSnd (shoGauge x₀ γ₀ c₁) p = 0 := by rw [partialSnd_def]; simp [shoGauge_def]

@[simp] theorem shoNullLagrangian_zero_vel (γ₀ c₁ x t : ℝ) :
    shoNullLagrangian γ₀ c₁ (0, x, t) = 0 := by simp [shoNullLagrangian_def]

@[simp] theorem lagrangianVelDeriv_shoNullLagrangian (γ₀ c₁ v x t : ℝ) :
    TauCeti.lagrangianVelDeriv (shoNullLagrangian γ₀ c₁) v x t =
      (Real.sqrt (γ₀ * x ^ 2 + c₁))⁻¹ := by
  rw [TauCeti.lagrangianVelDeriv_def]
  exact (((hasDerivAt_id v).mul_const (Real.sqrt (γ₀ * x ^ 2 + c₁))⁻¹).congr_deriv
    (by simp) |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp [shoNullLagrangian_def, div_eq_mul_inv])).deriv

@[simp] theorem shoNSLagrangian_zero_vel (γ₀ c₁ x t : ℝ) :
    shoNSLagrangian γ₀ c₁ (0, x, t) = -Real.sqrt (γ₀ * x ^ 2 + c₁) := by simp [shoNSLagrangian_def]

@[simp] theorem shoNSLagrangianWithConst_zero_const (γ₀ c₁ : ℝ) (p : ℝ × ℝ × ℝ) :
    shoNSLagrangianWithConst γ₀ c₁ 0 p = shoNSLagrangian γ₀ c₁ p := by
  simp [shoNSLagrangianWithConst_def]

private lemma shoD_hasDerivAt (γ₀ c₁ q : ℝ) :
    HasDerivAt (fun y ↦ γ₀ * y ^ 2 + c₁) (2 * γ₀ * q) q :=
  (((hasDerivAt_pow 2 q).const_mul γ₀).add_const c₁).congr_deriv (by ring)

/-- `shoGauge` is `C³` in position with total time derivative `shoNullLagrangian γ₀ c₁`. -/
theorem shoGauge_totalTimeDeriv_eq {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ c₁ : ℝ} (hx₀ : x₀ ∈ I) (hpos : ∀ ξ ∈ I, 0 < γ₀ * ξ ^ 2 + c₁) :
    ContDiffOn ℝ 3 (fun q ↦ shoGauge x₀ γ₀ c₁ (q, 0)) I ∧
      ∀ v q s : ℝ, q ∈ I →
        TauCeti.totalTimeDeriv (shoGauge x₀ γ₀ c₁) v q s = shoNullLagrangian γ₀ c₁ (v, q, s) := by
  have hD : ContDiffOn ℝ 2 (fun q ↦ γ₀ * q ^ 2 + c₁) I :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffOn
  have h := invSqrtGauge_totalTimeDeriv_eq hI hIc hD hpos (c := 1) hx₀
  have hG : shoGauge x₀ γ₀ c₁ =
      fun p : ℝ × ℝ ↦ ∫ ξ in x₀..p.1, 1 / Real.sqrt (γ₀ * ξ ^ 2 + c₁) :=
    funext fun p ↦ by simp [shoGauge_def, one_div]
  refine ⟨by simpa [shoGauge_def, one_div] using h.1, fun v q s hq ↦ ?_⟩
  rw [hG, h.2 v q s hq, shoNullLagrangian_def, one_mul]

/-- Pointwise harmonic gauge ODE `-ψ'(q) / ψ(q)^3 = γ₀ * q` for `ψ(q) = (√(γ₀ q^2 + c₁))⁻¹`. -/
theorem shoGauge_solves_ode {γ₀ c₁ q : ℝ} (hq : 0 < γ₀ * q ^ 2 + c₁) :
    -deriv (fun y ↦ (Real.sqrt (γ₀ * y ^ 2 + c₁))⁻¹) q /
        ((Real.sqrt (γ₀ * q ^ 2 + c₁))⁻¹) ^ 3 = γ₀ * q := by
  have heq : (fun y ↦ (Real.sqrt (γ₀ * y ^ 2 + c₁))⁻¹) =
      fun y ↦ (1 : ℝ) / Real.sqrt (γ₀ * y ^ 2 + c₁) :=
    funext fun y ↦ (one_div (Real.sqrt (γ₀ * y ^ 2 + c₁))).symm
  have hq1 : (Real.sqrt (γ₀ * q ^ 2 + c₁))⁻¹ = (1 : ℝ) / Real.sqrt (γ₀ * q ^ 2 + c₁) :=
    (one_div (Real.sqrt (γ₀ * q ^ 2 + c₁))).symm
  rw [heq, hq1, gauge_sqrt_inv_ode one_ne_zero (shoD_hasDerivAt γ₀ c₁ q) hq]; ring

/-- Nullity of `shoNullLagrangian γ₀ c₁` along differentiable trajectories. -/
theorem eulerLagrange1D_shoNullLagrangian_eq_zero {γ₀ c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoNullLagrangian γ₀ c₁) x t = 0 := by
  have heq : shoNullLagrangian γ₀ c₁ = fun (v, q, _) ↦ 1 * v / Real.sqrt (γ₀ * q ^ 2 + c₁) := by
    ext ⟨v, q, s⟩; simp [shoNullLagrangian_def]
  rw [heq]; exact eulerLagrange1D_vel_mul_div_sqrt (shoD_hasDerivAt γ₀ c₁ (x t)) hpos hx

/-- Exact Euler–Lagrange formula for `shoNSLagrangian γ₀ c₁` along `C²` `x`. -/
theorem eulerLagrange1D_shoNSLagrangian {γ₀ c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoNSLagrangian γ₀ c₁) x t =
      (deriv (deriv x) t + γ₀ * x t) / Real.sqrt (γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2) := by
  let I : Set ℝ := {q : ℝ | 0 < γ₀ * q ^ 2 + c₁}
  have hI : IsOpen I :=
    isOpen_pos_locus ((continuous_const.mul (continuous_pow 2)).add continuous_const)
  let p : ℝ → ℝ := fun q ↦ Real.sqrt (γ₀ * q ^ 2 + c₁)
  have hp_cd : ContDiffOn ℝ 1 p I :=
    ((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffOn.sqrt
      fun q hq ↦ ne_of_gt hq
  have heq : shoNSLagrangian γ₀ c₁ =
      fun (v, q, _) ↦ v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2) := by
    ext ⟨v, q, s⟩; simp [shoNSLagrangian_def, shoNullLagrangian_def, p]
  have hp_prod : p (x t) * deriv p (x t) = γ₀ * x t := by
    have hSne : p (x t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [((shoD_hasDerivAt γ₀ c₁ (x t)).sqrt hpos.ne').deriv]; dsimp only [p]; field_simp
  rw [heq, TauCeti.eulerLagrange1D_arsinh_sub_sqrt hI hp_cd (fun q hq ↦ Real.sqrt_pos.mpr hq)
    hx hpos, hp_prod, show p (x t) ^ 2 = γ₀ * x t ^ 2 + c₁ from Real.sq_sqrt hpos.le]

/-- Equivalence of `eulerLagrange1D (shoNSLagrangian γ₀ c₁) x t = 0` with `x'' t + γ₀ * x t = 0`. -/
theorem eulerLagrange1D_shoNSLagrangian_eq_zero_iff {γ₀ c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoNSLagrangian γ₀ c₁) x t = 0 ↔
      deriv (deriv x) t + γ₀ * x t = 0 := by
  have hden : Real.sqrt (γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by linarith [sq_nonneg (deriv x t)])).ne'
  rw [eulerLagrange1D_shoNSLagrangian hx hpos, div_eq_zero_iff]; simp [hden]

/-- Compatibility of `shoNSLagrangian γ₀ c₁` with `nonStandardLagrangian`. -/
theorem shoNSLagrangian_proposition1_compat {γ₀ c₁ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, _) ↦ v
    let R : ℝ × ℝ × ℝ → ℝ := fun (_, q, _) ↦ Real.sqrt (γ₀ * q ^ 2 + c₁)
    let Lnull : ℝ × ℝ × ℝ → ℝ := shoNullLagrangian γ₀ c₁
    let F : ℝ → ℝ := Real.arsinh
    let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
    shoNSLagrangian γ₀ c₁ = nonStandardLagrangian Q R 0 Lnull F G 0 ∧
      (∀ p : ℝ × ℝ × ℝ, 0 < γ₀ * p.2.1 ^ 2 + c₁ → Q p = R p * Lnull p ∧
        Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0) ∧
      (TauCeti.eulerLagrange1D (nonStandardLagrangian Q R 0 Lnull F G 0) x t = 0 ↔
        deriv (deriv x) t + γ₀ * x t = 0) := by
  dsimp only
  let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, _) ↦ v
  let R : ℝ × ℝ × ℝ → ℝ := fun (_, q, _) ↦ Real.sqrt (γ₀ * q ^ 2 + c₁)
  let Lnull : ℝ × ℝ × ℝ → ℝ := shoNullLagrangian γ₀ c₁
  let F : ℝ → ℝ := Real.arsinh
  let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
  have hL_eq : shoNSLagrangian γ₀ c₁ = nonStandardLagrangian Q R 0 Lnull F G 0 := by
    ext ⟨v, q, s⟩; simp only [shoNSLagrangian_def, nonStandardLagrangian_U_zero, Q, R, Lnull, F, G]
    ring
  refine ⟨hL_eq, fun ⟨v, q, s⟩ hq ↦ ?_, by rw [← hL_eq]; exact
    eulerLagrange1D_shoNSLagrangian_eq_zero_iff hx hpos⟩
  have hQ : Q (v, q, s) = R (v, q, s) * Lnull (v, q, s) := by
    have hSne : Real.sqrt (γ₀ * q ^ 2 + c₁) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
    simp only [Q, R, Lnull, shoNullLagrangian_def]; field_simp
  exact ⟨hQ, by simpa using arsinh_neg_sqrt_satisfies_constraint 0 hQ⟩

/-- Exact Euler–Lagrange shift from adding a constant `c₀` to `G(u) = -√(1 + u^2)`. -/
theorem eulerLagrange1D_shoNSLagrangianWithConst {γ₀ c₁ c₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < γ₀ * x t ^ 2 + c₁) :
    TauCeti.eulerLagrange1D (shoNSLagrangianWithConst γ₀ c₁ c₀) x t =
      (deriv (deriv x) t + γ₀ * x t) / Real.sqrt (γ₀ * x t ^ 2 + c₁ + deriv x t ^ 2) -
        c₀ * γ₀ * x t / Real.sqrt (γ₀ * x t ^ 2 + c₁) := by
  have heq : shoNSLagrangianWithConst γ₀ c₁ c₀ =
      fun p ↦ shoNSLagrangian γ₀ c₁ p + (fun (_, q, _) ↦ c₀ * Real.sqrt (γ₀ * q ^ 2 + c₁)) p :=
    funext fun p ↦ shoNSLagrangianWithConst_def γ₀ c₁ c₀ p
  have hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Real.sqrt (γ₀ * p.2.1 ^ 2 + c₁))
      (deriv x t, x t, t) :=
    ((contDiff_const.mul (contDiff_snd.fst.pow 2)).add contDiff_const).contDiffAt.sqrt hpos.ne'
  have hL : ContDiffAt ℝ 2 (shoNullLagrangian γ₀ c₁) (deriv x t, x t, t) :=
    (contDiffAt_fst.div hR (Real.sqrt_pos.mpr hpos).ne').congr_of_eventuallyEq
      (Eventually.of_forall fun ⟨_, _, _⟩ ↦ rfl)
  have h1 : ContDiffAt ℝ 2 (shoNSLagrangian γ₀ c₁) (deriv x t, x t, t) :=
    ((contDiffAt_fst.mul (Real.contDiff_arsinh.contDiffAt.comp _ hL)).sub
      (hR.mul ((contDiffAt_const.add (hL.pow 2)).sqrt (by positivity)))).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ (shoNSLagrangian_def γ₀ c₁ p).symm)
  have hpos_deriv : HasDerivAt (fun q ↦ c₀ * Real.sqrt (γ₀ * q ^ 2 + c₁))
      (c₀ * γ₀ * x t / Real.sqrt (γ₀ * x t ^ 2 + c₁)) (x t) :=
    (((shoD_hasDerivAt γ₀ c₁ (x t)).sqrt hpos.ne').const_mul c₀).congr_deriv (by ring)
  rw [heq, TauCeti.eulerLagrange1D_add h1 (contDiffAt_const.mul hR) hx,
    eulerLagrange1D_shoNSLagrangian hx hpos,
    TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst
      (fun p : ℝ × ℝ ↦ c₀ * Real.sqrt (γ₀ * p.1 ^ 2 + c₁)),
    partialFst_comp_fst (fun q ↦ c₀ * Real.sqrt (γ₀ * q ^ 2 + c₁)) (x t, t),
    hpos_deriv.deriv, sub_eq_add_neg]

/-- Disproof of adding a nonzero constant `c₀` to `G` in `shoNSLagrangian` (Erratum 3b). -/
theorem erratum_sho_G_additive_const_breaks_el {γ₀ c₁ c₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hc₀ : c₀ ≠ 0) (hγ₀ : γ₀ ≠ 0) (hx₀ : x t ≠ 0) (hpos : 0 < γ₀ * x t ^ 2 + c₁)
    (hx : ContDiffAt ℝ 2 x t) (hsho : deriv (deriv x) t + γ₀ * x t = 0) :
    TauCeti.eulerLagrange1D (shoNSLagrangianWithConst γ₀ c₁ c₀) x t ≠ 0 := by
  rw [eulerLagrange1D_shoNSLagrangianWithConst hx hpos, hsho, zero_div, zero_sub, neg_ne_zero]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hc₀ hγ₀) hx₀) (Real.sqrt_pos.mpr hpos).ne'

/-- Witness for `erratum_sho_G_additive_const_breaks_el` at `γ₀=1, c₁=1, c₀=1` along `Real.cos`. -/
theorem erratum_sho_G_additive_const_witness :
    deriv (deriv Real.cos) 0 + 1 * Real.cos 0 = 0 ∧
      TauCeti.eulerLagrange1D (shoNSLagrangianWithConst 1 1 1) Real.cos 0 = -1 / Real.sqrt 2 ∧
      TauCeti.eulerLagrange1D (shoNSLagrangianWithConst 1 1 1) Real.cos 0 ≠ 0 := by
  have hcos : deriv (deriv Real.cos) 0 + 1 * Real.cos 0 = 0 := by
    have hd : deriv Real.cos = fun s ↦ -Real.sin s := funext fun _ ↦ Real.deriv_cos
    rw [hd, (Real.hasDerivAt_sin 0).fun_neg.deriv]; simp
  have hel : TauCeti.eulerLagrange1D (shoNSLagrangianWithConst 1 1 1) Real.cos 0 =
      -1 / Real.sqrt 2 := by
    rw [eulerLagrange1D_shoNSLagrangianWithConst Real.contDiff_cos.contDiffAt (by simp),
      hcos, zero_div, zero_sub]; norm_num; rw [neg_div, one_div]
  exact ⟨hcos, hel, by rw [hel]; positivity⟩

/-- Null Lagrangian `√a * v / (√2 * √(a * c₂ - γ₀ * cos(a * x)))` for the sine oscillator. -/
noncomputable def sineNullLagrangian (a γ₀ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt a * p.1 / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1)))

/-- Non-standard Lagrangian for the sine/pendulum oscillator. -/
noncomputable def sineNSLagrangian (a γ₀ c₂ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.sqrt a * p.1 * Real.arsinh (sineNullLagrangian a γ₀ c₂ p) -
    Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1)) *
      Real.sqrt (1 + sineNullLagrangian a γ₀ c₂ p ^ 2)

/-- Integral gauge for the sine/pendulum oscillator. -/
noncomputable def sineGauge (x₀ a γ₀ c₂ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ ξ in x₀..p.1, Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * ξ)))

/-- Definitional unfolding of `sineNullLagrangian`. -/
theorem sineNullLagrangian_def (a γ₀ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    sineNullLagrangian a γ₀ c₂ p =
      Real.sqrt a * p.1 / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1))) := rfl

/-- Definitional unfolding of `sineNSLagrangian`. -/
theorem sineNSLagrangian_def (a γ₀ c₂ : ℝ) (p : ℝ × ℝ × ℝ) :
    sineNSLagrangian a γ₀ c₂ p =
      Real.sqrt a * p.1 * Real.arsinh (sineNullLagrangian a γ₀ c₂ p) -
        Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1)) *
          Real.sqrt (1 + sineNullLagrangian a γ₀ c₂ p ^ 2) := rfl

/-- Definitional unfolding of `sineGauge`. -/
theorem sineGauge_def (x₀ a γ₀ c₂ : ℝ) (p : ℝ × ℝ) :
    sineGauge x₀ a γ₀ c₂ p =
      ∫ ξ in x₀..p.1, Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * ξ))) :=
  rfl

@[simp] theorem sineNullLagrangian_zero_vel (a γ₀ c₂ x t : ℝ) :
    sineNullLagrangian a γ₀ c₂ (0, x, t) = 0 := by simp [sineNullLagrangian_def]

@[simp] theorem sineNSLagrangian_zero_vel (a γ₀ c₂ x t : ℝ) :
    sineNSLagrangian a γ₀ c₂ (0, x, t) =
      -(Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * x))) := by simp [sineNSLagrangian_def]

@[simp] theorem sineGauge_base (x₀ a γ₀ c₂ s : ℝ) : sineGauge x₀ a γ₀ c₂ (x₀, s) = 0 := by
  simp [sineGauge_def]

@[simp] theorem partialSnd_sineGauge (x₀ a γ₀ c₂ : ℝ) (p : ℝ × ℝ) :
    partialSnd (sineGauge x₀ a γ₀ c₂) p = 0 := by rw [partialSnd_def]; simp [sineGauge_def]

private lemma sineD_hasDerivAt (a γ₀ c₂ q : ℝ) :
    HasDerivAt (fun y ↦ 2 * (a * c₂ - γ₀ * Real.cos (a * y)))
      (2 * a * γ₀ * Real.sin (a * q)) q := by
  have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * q)) q := by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_cos (a * q)).comp q ((hasDerivAt_id q).const_mul a)
  exact (((hcos.const_mul γ₀).const_sub (a * c₂)).const_mul 2).congr_deriv (by ring)

/-- `sineGauge` is `C³` in position with total time derivative `sineNullLagrangian a γ₀ c₂`. -/
theorem sineGauge_totalTimeDeriv_eq {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ a γ₀ c₂ : ℝ} (hx₀ : x₀ ∈ I) (hpos : ∀ ξ ∈ I, 0 < a * c₂ - γ₀ * Real.cos (a * ξ)) :
    ContDiffOn ℝ 3 (fun q ↦ sineGauge x₀ a γ₀ c₂ (q, 0)) I ∧
      ∀ v q s : ℝ, q ∈ I →
        TauCeti.totalTimeDeriv (sineGauge x₀ a γ₀ c₂) v q s =
          sineNullLagrangian a γ₀ c₂ (v, q, s) := by
  have hD : ContDiffOn ℝ 2 (fun q ↦ 2 * (a * c₂ - γ₀ * Real.cos (a * q))) I :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))).contDiffOn
  have h := invSqrtGauge_totalTimeDeriv_eq hI hIc hD
    (fun ξ hξ ↦ by linarith [hpos ξ hξ]) (c := Real.sqrt a) hx₀
  have hsq2 : ∀ ξ : ℝ, Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * ξ))) =
      Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * ξ)) := fun ξ ↦
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) _
  have hG : sineGauge x₀ a γ₀ c₂ =
      fun p : ℝ × ℝ ↦
        ∫ ξ in x₀..p.1, Real.sqrt a / Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * ξ))) :=
    funext fun p ↦ by simp [sineGauge_def, hsq2]
  refine ⟨by simpa [sineGauge_def, hsq2] using h.1, fun v q s hq ↦ ?_⟩
  rw [hG, h.2 v q s hq, sineNullLagrangian_def, hsq2]

/-- Pointwise sine/pendulum gauge ODE `-ψ'(q) / ψ(q)^3 = γ₀ * sin(a * q)`. -/
theorem sineGauge_solves_ode {a γ₀ c₂ q : ℝ} (ha : 0 < a)
    (hpos : 0 < a * c₂ - γ₀ * Real.cos (a * q)) :
    -deriv (fun y ↦ Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * y)))) q /
        (Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q)))) ^ 3 =
      γ₀ * Real.sin (a * q) := by
  have heq : (fun y ↦ Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * y)))) =
      fun y ↦ Real.sqrt a / Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * y))) :=
    funext fun y ↦ by rw [Real.sqrt_mul (by norm_num)]
  have heq0 : Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q))) =
      Real.sqrt a / Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * q))) := by
    rw [Real.sqrt_mul (by norm_num)]
  rw [heq, heq0, gauge_sqrt_inv_ode (Real.sqrt_pos.mpr ha).ne' (sineD_hasDerivAt a γ₀ c₂ q)
    (by positivity), Real.sq_sqrt ha.le]; field_simp

/-- Nullity of `sineNullLagrangian a γ₀ c₂` along differentiable trajectories. -/
theorem eulerLagrange1D_sineNullLagrangian_eq_zero {a γ₀ c₂ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hpos : 0 < a * c₂ - γ₀ * Real.cos (a * x t)) :
    TauCeti.eulerLagrange1D (sineNullLagrangian a γ₀ c₂) x t = 0 := by
  have heq : sineNullLagrangian a γ₀ c₂ =
      fun (v, q, _) ↦ Real.sqrt a * v / Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * q))) := by
    ext ⟨v, q, s⟩; simp [sineNullLagrangian_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  exact eulerLagrange1D_vel_mul_div_sqrt (sineD_hasDerivAt a γ₀ c₂ (x t)) (by positivity) hx

/-- Exact Euler–Lagrange formula for `sineNSLagrangian a γ₀ c₂` along `C²` `x` with `0 < a`. -/
theorem eulerLagrange1D_sineNSLagrangian {a γ₀ c₂ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (ha : 0 < a) (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < a * c₂ - γ₀ * Real.cos (a * x t)) :
    TauCeti.eulerLagrange1D (sineNSLagrangian a γ₀ c₂) x t =
      a * (deriv (deriv x) t + γ₀ * Real.sin (a * x t)) /
        Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) + a * deriv x t ^ 2) := by
  let D : ℝ → ℝ := fun q ↦ 2 * (a * c₂ - γ₀ * Real.cos (a * q)) / a
  let I : Set ℝ := {q : ℝ | 0 < a * c₂ - γ₀ * Real.cos (a * q)}
  have hI : IsOpen I := isOpen_pos_locus (continuous_const.sub
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
  let p : ℝ → ℝ := fun q ↦ Real.sqrt (D q)
  have hD_pos : ∀ q ∈ I, 0 < D q := fun q (hq : 0 < a * c₂ - γ₀ * Real.cos (a * q)) ↦
    div_pos (by linarith) ha
  have hp_cd : ContDiffOn ℝ 1 p I :=
    ((contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffOn))).div_const a).sqrt
      fun q hq ↦ (hD_pos q hq).ne'
  have hp_eq : ∀ q, Real.sqrt a * p q =
      Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q)) := fun q ↦ by
    dsimp only [p, D]
    rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne', Real.sqrt_mul (by norm_num)]
  have heq : sineNSLagrangian a γ₀ c₂ = fun (v, q, _) ↦
      Real.sqrt a * (v * Real.arsinh (v / p q) - p q * Real.sqrt (1 + (v / p q) ^ 2)) := by
    ext ⟨v, q, s⟩; have hSa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hdiv : v / p q = sineNullLagrangian a γ₀ c₂ (v, q, s) := by
      rw [sineNullLagrangian_def, ← hp_eq q]; field_simp
    rw [sineNSLagrangian_def, ← hdiv, ← hp_eq q]; ring
  have hp_prod : p (x t) * deriv p (x t) = γ₀ * Real.sin (a * x t) := by
    have hD_d : HasDerivAt D (2 * γ₀ * Real.sin (a * x t)) (x t) :=
      ((sineD_hasDerivAt a γ₀ c₂ (x t)).div_const a).congr_deriv (by field_simp)
    have hSne : Real.sqrt (D (x t)) ≠ 0 := (Real.sqrt_pos.mpr (hD_pos (x t) hpos)).ne'
    rw [(hD_d.sqrt (hD_pos (x t) hpos).ne').deriv]; dsimp only [p]; field_simp
  rw [heq, TauCeti.eulerLagrange1D_const_smul,
    TauCeti.eulerLagrange1D_arsinh_sub_sqrt hI hp_cd (fun q hq ↦ Real.sqrt_pos.mpr (hD_pos q hq))
      hx hpos, hp_prod, show p (x t) ^ 2 = 2 * (a * c₂ - γ₀ * Real.cos (a * x t)) / a from
        Real.sq_sqrt (hD_pos (x t) hpos).le]
  have hsqrt_eq : Real.sqrt a * Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) / a +
      deriv x t ^ 2) = Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) + a * deriv x t ^ 2) := by
    rw [← Real.sqrt_mul ha.le, mul_add, mul_div_cancel₀ _ ha.ne']
  have hS1 : Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) / a + deriv x t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hD_pos (x t) hpos) (sq_nonneg _))).ne'
  have hS2 : Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) + a * deriv x t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (deriv x t)])).ne'
  rw [← hsqrt_eq]; field_simp; rw [Real.sq_sqrt ha.le]

/-- Equivalence of `eulerLagrange1D (sineNSLagrangian a γ₀ c₂) x t = 0` with
`x'' t + γ₀ * sin(a * x t) = 0`. -/
theorem eulerLagrange1D_sineNSLagrangian_eq_zero_iff {a γ₀ c₂ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (ha : 0 < a) (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < a * c₂ - γ₀ * Real.cos (a * x t)) :
    TauCeti.eulerLagrange1D (sineNSLagrangian a γ₀ c₂) x t = 0 ↔
      deriv (deriv x) t + γ₀ * Real.sin (a * x t) = 0 := by
  have hden : Real.sqrt (2 * (a * c₂ - γ₀ * Real.cos (a * x t)) + a * deriv x t ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg (deriv x t)])).ne'
  rw [eulerLagrange1D_sineNSLagrangian ha hx hpos, div_eq_zero_iff, mul_eq_zero]
  simp [ha.ne', hden]

/-- `√a`-scaled non-standard Lagrangian compatibility for `sineNSLagrangian a γ₀ c₂`. -/
theorem sineNSLagrangian_proposition1_compat {a γ₀ c₂ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (ha : 0 < a) (hx : ContDiffAt ℝ 2 x t) (hpos : 0 < a * c₂ - γ₀ * Real.cos (a * x t)) :
    let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, _) ↦ Real.sqrt a * v
    let R : ℝ × ℝ × ℝ → ℝ :=
      fun (_, q, _) ↦ Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q))
    let Lnull : ℝ × ℝ × ℝ → ℝ := sineNullLagrangian a γ₀ c₂
    let F : ℝ → ℝ := Real.arsinh
    let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
    sineNSLagrangian a γ₀ c₂ = nonStandardLagrangian Q R 0 Lnull F G 0 ∧
      (∀ p : ℝ × ℝ × ℝ, 0 < a * c₂ - γ₀ * Real.cos (a * p.2.1) →
        Q p = R p * Lnull p ∧ Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0) ∧
      (TauCeti.eulerLagrange1D (nonStandardLagrangian Q R 0 Lnull F G 0) x t = 0 ↔
        deriv (deriv x) t + γ₀ * Real.sin (a * x t) = 0) := by
  dsimp only
  let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, _) ↦ Real.sqrt a * v
  let R : ℝ × ℝ × ℝ → ℝ :=
    fun (_, q, _) ↦ Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q))
  let Lnull : ℝ × ℝ × ℝ → ℝ := sineNullLagrangian a γ₀ c₂
  let F : ℝ → ℝ := Real.arsinh
  let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
  have heq : sineNSLagrangian a γ₀ c₂ = nonStandardLagrangian Q R 0 Lnull F G 0 := by
    ext ⟨v, q, s⟩; simp only [sineNSLagrangian_def, nonStandardLagrangian_U_zero, Q, R, Lnull, F, G]
    ring
  refine ⟨heq, fun ⟨v, q, s⟩ hq ↦ ?_, by rw [← heq]; exact
    eulerLagrange1D_sineNSLagrangian_eq_zero_iff ha hx hpos⟩
  have hQ : Q (v, q, s) = R (v, q, s) * Lnull (v, q, s) := by
    have hRne : Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q)) ≠ 0 :=
      mul_ne_zero (by positivity) (Real.sqrt_pos.mpr hq).ne'
    simp only [Q, R, Lnull, sineNullLagrangian_def]; field_simp
  exact ⟨hQ, by simpa using arsinh_neg_sqrt_satisfies_constraint 0 hQ⟩

/-- Sharpness of `0 < a` for `sineNSLagrangian`: at `a = 0`, the Lagrangian is constant. -/
theorem erratum_sineNSLagrangian_a_zero_trivial (γ₀ c₂ : ℝ) :
    (∀ p : ℝ × ℝ × ℝ, sineNSLagrangian 0 γ₀ c₂ p = -(Real.sqrt 2 * Real.sqrt (-γ₀))) ∧
      (∀ x : ℝ → ℝ, ∀ t : ℝ, TauCeti.eulerLagrange1D (sineNSLagrangian 0 γ₀ c₂) x t = 0) ∧
      (TauCeti.eulerLagrange1D (sineNSLagrangian 0 γ₀ c₂) (fun s ↦ s ^ 2) 0 = 0 ∧
        deriv (deriv (fun s : ℝ ↦ s ^ 2)) 0 + γ₀ * Real.sin (0 * (0 : ℝ) ^ 2) ≠ 0) := by
  have hconst : ∀ p : ℝ × ℝ × ℝ,
      sineNSLagrangian 0 γ₀ c₂ p = -(Real.sqrt 2 * Real.sqrt (-γ₀)) := fun ⟨v, q, s⟩ ↦ by
    simp [sineNSLagrangian_def, sineNullLagrangian_def]
  have hel : ∀ x : ℝ → ℝ, ∀ t : ℝ,
      TauCeti.eulerLagrange1D (sineNSLagrangian 0 γ₀ c₂) x t = 0 := fun x t ↦ by
    rw [show sineNSLagrangian 0 γ₀ c₂ = fun _ ↦ -(Real.sqrt 2 * Real.sqrt (-γ₀)) from
      funext hconst, TauCeti.eulerLagrange1D_const]
  have hd : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := funext fun s ↦ by
    simp [(hasDerivAt_pow 2 s).deriv]
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  refine ⟨hconst, hel, hel _ 0, by rw [hd, h2.deriv]; simp⟩

/-- Disproof of the `a ∈ ℝ` generality claim in `\label{HOf}` (Erratum 3c): for every `a ≤ 0`
over `ℝ`, `Real.sqrt a = 0`, so `sineNullLagrangian a γ₀ c₂` vanishes identically,
`sineNSLagrangian a γ₀ c₂` is completely independent of velocity, and when `0 < a * c₂ - γ₀`
its Euler–Lagrange equation holds at `t = 0` along `s ↦ s^2` while `(s^2)''(0) + γ₀ sin(a·0) ≠ 0`.
-/
theorem erratum_sineNSLagrangian_a_nonpos_fails {a : ℝ} (ha : a ≤ 0) (γ₀ c₂ : ℝ) :
    (∀ p : ℝ × ℝ × ℝ, sineNullLagrangian a γ₀ c₂ p = 0) ∧
      (∀ p : ℝ × ℝ × ℝ,
        sineNSLagrangian a γ₀ c₂ p =
          -(Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1)))) ∧
      (0 < a * c₂ - γ₀ →
        TauCeti.eulerLagrange1D (sineNSLagrangian a γ₀ c₂) (fun s ↦ s ^ 2) 0 = 0 ∧
        deriv (deriv (fun s : ℝ ↦ s ^ 2)) 0 + γ₀ * Real.sin (a * (0 : ℝ) ^ 2) ≠ 0) := by
  have hsqa : Real.sqrt a = 0 := Real.sqrt_eq_zero_of_nonpos ha
  have hnull : ∀ p : ℝ × ℝ × ℝ, sineNullLagrangian a γ₀ c₂ p = 0 := fun ⟨v, q, s⟩ ↦ by
    simp [sineNullLagrangian_def, hsqa]
  have hlag : ∀ p : ℝ × ℝ × ℝ,
      sineNSLagrangian a γ₀ c₂ p =
        -(Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * p.2.1))) := fun ⟨v, q, s⟩ ↦ by
    simp [sineNSLagrangian_def, hnull, hsqa]
  refine ⟨hnull, hlag, fun hpos ↦ ?_⟩
  have hel : TauCeti.eulerLagrange1D (sineNSLagrangian a γ₀ c₂) (fun s ↦ s ^ 2) 0 = 0 := by
    let U : ℝ × ℝ → ℝ := fun (q, _) ↦ -(Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * q)))
    have hL : sineNSLagrangian a γ₀ c₂ = fun (_, q, s) ↦ U (q, s) := funext fun ⟨v, q, s⟩ ↦ hlag _
    have hd_pos : HasDerivAt (fun q ↦ a * c₂ - γ₀ * Real.cos (a * q)) 0 0 := by
      have hcos : HasDerivAt (fun y ↦ Real.cos (a * y)) (-a * Real.sin (a * 0)) 0 := by
        simpa [Function.comp_def, mul_comm] using
          (Real.hasDerivAt_cos (a * 0)).comp 0 ((hasDerivAt_id 0).const_mul a)
      simpa using (hcos.const_mul γ₀).const_sub (a * c₂)
    have hU_der : HasDerivAt (fun q ↦ U (q, 0)) 0 0 := by
      have h0 : 0 < a * c₂ - γ₀ * Real.cos (a * 0) := by simpa using hpos
      simpa [U] using ((hd_pos.sqrt h0.ne').const_mul (Real.sqrt 2)).fun_neg
    rw [hL, TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst U, partialFst_def]
    simp [hU_der.deriv]
  have hd : deriv (fun s : ℝ ↦ s ^ 2) = fun s ↦ 2 * s := funext fun s ↦ by
    simp [(hasDerivAt_pow 2 s).deriv]
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  exact ⟨hel, by rw [hd, h2.deriv]; simp⟩

/-- Concrete negative-`a` counterexample for `erratum_sineNSLagrangian_a_nonpos_fails` at
`a = -1, γ₀ = 1, c₂ = -2`. -/
theorem erratum_sineNSLagrangian_a_neg_witness :
    (∀ p : ℝ × ℝ × ℝ, sineNullLagrangian (-1) 1 (-2) p = 0) ∧
      TauCeti.eulerLagrange1D (sineNSLagrangian (-1) 1 (-2)) (fun s ↦ s ^ 2) 0 = 0 ∧
      deriv (deriv (fun s : ℝ ↦ s ^ 2)) 0 + 1 * Real.sin (-1 * (0 : ℝ) ^ 2) ≠ 0 := by
  have h := erratum_sineNSLagrangian_a_nonpos_fails (a := -1) (by norm_num) 1 (-2)
  exact ⟨h.1, (h.2.2 (by norm_num)).1, (h.2.2 (by norm_num)).2⟩

end HarmonicAndSineOscillators

/-! ### 2. Linear and Nonlinear Bateman Oscillators -/

section BatemanOscillators

/-- Exponentially time-weighted non-standard Lagrangian for a damped oscillator. -/
noncomputable def dampedNSLagrangian (Φ₀ : ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Real.exp (b * p.2.2) * p.1 * Real.arsinh (deriv Φ₀ p.2.1 * p.1) -
    (deriv Φ₀ p.2.1 * Real.exp (-b * p.2.2))⁻¹ * Real.sqrt (1 + (deriv Φ₀ p.2.1 * p.1) ^ 2)

/-- Definitional unfolding of `dampedNSLagrangian`. -/
theorem dampedNSLagrangian_def (Φ₀ : ℝ → ℝ) (b : ℝ) (p : ℝ × ℝ × ℝ) :
    dampedNSLagrangian Φ₀ b p =
      Real.exp (b * p.2.2) * p.1 * Real.arsinh (deriv Φ₀ p.2.1 * p.1) -
        (deriv Φ₀ p.2.1 * Real.exp (-b * p.2.2))⁻¹ *
          Real.sqrt (1 + (deriv Φ₀ p.2.1 * p.1) ^ 2) := rfl

@[simp] theorem dampedNSLagrangian_zero_vel (Φ₀ : ℝ → ℝ) (b x t : ℝ) :
    dampedNSLagrangian Φ₀ b (0, x, t) = -(deriv Φ₀ x * Real.exp (-b * t))⁻¹ := by
  simp [dampedNSLagrangian_def]

@[simp] theorem dampedNSLagrangian_b_zero (Φ₀ : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    dampedNSLagrangian Φ₀ 0 p =
      p.1 * Real.arsinh (deriv Φ₀ p.2.1 * p.1) -
        (deriv Φ₀ p.2.1)⁻¹ * Real.sqrt (1 + (deriv Φ₀ p.2.1 * p.1) ^ 2) := by
  simp [dampedNSLagrangian_def]

private lemma dampedNSLagrangian_eq_mul (Φ₀ : ℝ → ℝ) {b v q s : ℝ} (hq : deriv Φ₀ q ≠ 0) :
    dampedNSLagrangian Φ₀ b (v, q, s) = Real.exp (b * s) * (deriv Φ₀ q)⁻¹ *
      ((deriv Φ₀ q * v) * Real.arsinh (deriv Φ₀ q * v) - Real.sqrt (1 + (deriv Φ₀ q * v) ^ 2)) := by
  rw [dampedNSLagrangian_def, mul_inv, show -b * s = -(b * s) by ring, Real.exp_neg, inv_inv]
  field_simp

@[simp] theorem lagrangianVelDeriv_dampedNSLagrangian (Φ₀ : ℝ → ℝ) (b v x t : ℝ) :
    TauCeti.lagrangianVelDeriv (dampedNSLagrangian Φ₀ b) v x t =
      Real.exp (b * t) * Real.arsinh (deriv Φ₀ x * v) := by
  rw [TauCeti.lagrangianVelDeriv_def]
  by_cases hr : deriv Φ₀ x = 0
  · have h : (fun w ↦ dampedNSLagrangian Φ₀ b (w, x, t)) = fun _ ↦ 0 := funext fun w ↦ by
      simp [dampedNSLagrangian_def, hr]
    rw [h, deriv_const, hr, zero_mul, Real.arsinh_zero, mul_zero]
  · have hu : HasDerivAt (fun w ↦ deriv Φ₀ x * w) (deriv Φ₀ x) v := by
      simpa using (hasDerivAt_id v).const_mul (deriv Φ₀ x)
    exact (((((hasDerivAt_arsinh_sub_sqrt (deriv Φ₀ x * v)).comp v hu).const_mul
      (Real.exp (b * t) * (deriv Φ₀ x)⁻¹)).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        exact dampedNSLagrangian_eq_mul Φ₀ hr)).congr_deriv (by field_simp)).deriv

/-- Time-transfer cancellation `exp(b * t) * (v + 0) * (Φ₀'(x) * exp(-b * t)) = Φ₀'(x) * v`. -/
theorem dampedNullLagrangian_timeShift_eq (Φ₀ : ℝ → ℝ) (b v x t : ℝ) :
    Real.exp (b * t) * (v + 0) * (deriv Φ₀ x * Real.exp (-b * t)) = deriv Φ₀ x * v := by
  rw [add_zero, show -b * t = -(b * t) by ring, Real.exp_neg]
  have hexp : Real.exp (b * t) ≠ 0 := Real.exp_ne_zero _; field_simp

/-- General time-transfer cancellation for `Φ(x, t)` with `∂ₓΦ(x, t) ≠ 0` (Eq. (592)). -/
theorem dampedNullLagrangian_timeShift_general_eq (Φ : ℝ × ℝ → ℝ) (b v x t : ℝ)
    (hΦ : partialFst Φ (x, t) ≠ 0) :
    Real.exp (b * t) * (v + partialSnd Φ (x, t) / partialFst Φ (x, t)) *
        (partialFst Φ (x, t) * Real.exp (-b * t)) = TauCeti.totalTimeDeriv Φ v x t := by
  rw [TauCeti.totalTimeDeriv_def, show -b * t = -(b * t) by ring, Real.exp_neg]
  have hexp : Real.exp (b * t) ≠ 0 := Real.exp_ne_zero _; field_simp

/-- Compatibility of `dampedNSLagrangian Φ₀ b` with `nonStandardLagrangian` under time-shifted
multipliers `Q(v, q, s) = exp(b * s) * v`, `R(v, q, s) = exp(b * s) / Φ₀'(q)`, and
time-independent null Lagrangian `Lnull(v, q, s) = Φ₀'(q) * v`. -/
theorem dampedNSLagrangian_proposition1_compat (Φ₀ : ℝ → ℝ) (b : ℝ) :
    let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, s) ↦ Real.exp (b * s) * v
    let R : ℝ × ℝ × ℝ → ℝ := fun (_, q, s) ↦ Real.exp (b * s) / deriv Φ₀ q
    let Lnull : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ deriv Φ₀ q * v
    let F : ℝ → ℝ := Real.arsinh
    let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
    dampedNSLagrangian Φ₀ b = nonStandardLagrangian Q R 0 Lnull F G 0 ∧
      ∀ p : ℝ × ℝ × ℝ, deriv Φ₀ p.2.1 ≠ 0 →
        Q p = R p * Lnull p ∧ Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0 := by
  dsimp only
  let Q : ℝ × ℝ × ℝ → ℝ := fun (v, _, s) ↦ Real.exp (b * s) * v
  let R : ℝ × ℝ × ℝ → ℝ := fun (_, q, s) ↦ Real.exp (b * s) / deriv Φ₀ q
  let Lnull : ℝ × ℝ × ℝ → ℝ := fun (v, q, _) ↦ deriv Φ₀ q * v
  let F : ℝ → ℝ := Real.arsinh
  let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
  refine ⟨?_, fun ⟨v, q, s⟩ hq ↦ ?_⟩
  · ext ⟨v, q, s⟩
    simp only [dampedNSLagrangian_def, nonStandardLagrangian_U_zero, mul_inv,
      show -b * s = -(b * s) by ring, Real.exp_neg, inv_inv]
    ring
  · have hQ : Q (v, q, s) = R (v, q, s) * Lnull (v, q, s) := by
      simp only [Q, R, Lnull]; field_simp
    exact ⟨hQ, by simpa using arsinh_neg_sqrt_satisfies_constraint 0 hQ⟩

/-- Exact Euler–Lagrange expansion for `dampedNSLagrangian Φ₀ b` along `C²` `x` with `x t ∈ I`. -/
theorem eulerLagrange1D_dampedNSLagrangian {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) (b : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t =
      Real.exp (b * t) * deriv Φ₀ (x t) / Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) *
        (deriv (deriv x) t +
          b / deriv Φ₀ (x t) * Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
            Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) +
          deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 -
          deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 *
            (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2)) := by
  have hr_ne : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) hxt
  have hr_at : HasDerivAt (deriv Φ₀) (deriv (deriv Φ₀) (x t)) (x t) :=
    (((contDiffOn_deriv_of_two (n := 1) hI hΦ₀).contDiffAt
      (hI.mem_nhds hxt)).differentiableAt one_ne_zero).hasDerivAt
  have hu_t : HasDerivAt (fun s ↦ deriv Φ₀ (x s) * deriv x s)
      (deriv (deriv Φ₀) (x t) * deriv x t ^ 2 + deriv Φ₀ (x t) * deriv (deriv x) t) t :=
    ((hr_at.comp t (hx.differentiableAt two_ne_zero).hasDerivAt).fun_mul
      ((hx.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt).congr_deriv
      (by dsimp [Function.comp_def]; ring)
  have hm_fun : TauCeti.lagrangianMomentum (dampedNSLagrangian Φ₀ b) x =
      fun s ↦ Real.exp (b * s) * Real.arsinh (deriv Φ₀ (x s) * deriv x s) :=
    funext fun s ↦ by rw [TauCeti.lagrangianMomentum_def, lagrangianVelDeriv_dampedNSLagrangian]
  have hS : Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) ≠ 0 := by positivity
  have hm_deriv : HasDerivAt (TauCeti.lagrangianMomentum (dampedNSLagrangian Φ₀ b) x)
      (b * Real.exp (b * t) * Real.arsinh (deriv Φ₀ (x t) * deriv x t) +
        Real.exp (b * t) * (deriv (deriv Φ₀) (x t) * deriv x t ^ 2 +
          deriv Φ₀ (x t) * deriv (deriv x) t) /
          Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2)) t := by
    rw [hm_fun]
    refine ((by simpa [mul_comm] using ((hasDerivAt_id t).const_mul b).exp :
      HasDerivAt (fun s ↦ Real.exp (b * s)) (b * Real.exp (b * t)) t).fun_mul
      hu_t.arsinh).congr_deriv (by dsimp [Function.comp_def]; field_simp)
  have hpos_deriv : HasDerivAt (fun q ↦ dampedNSLagrangian Φ₀ b (deriv x t, q, t))
      (Real.exp (b * t) * deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 2 *
        Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2)) (x t) := by
    set v : ℝ := deriv x t
    have hK := (hasDerivAt_arsinh_sub_sqrt (deriv Φ₀ (x t) * v)).comp (x t) (hr_at.mul_const v)
    have hev : (fun q ↦ dampedNSLagrangian Φ₀ b (v, q, t)) =ᶠ[𝓝 (x t)] fun q ↦
        Real.exp (b * t) * (deriv Φ₀ q)⁻¹ *
          ((deriv Φ₀ q * v) * Real.arsinh (deriv Φ₀ q * v) -
            Real.sqrt (1 + (deriv Φ₀ q * v) ^ 2)) :=
      Filter.eventually_of_mem (hI.mem_nhds hxt) fun q hq ↦
        dampedNSLagrangian_eq_mul Φ₀ (hΦ₀' q hq)
    refine (((hr_at.fun_inv hr_ne).const_mul (Real.exp (b * t))).fun_mul
      hK).congr_of_eventuallyEq hev |>.congr_deriv ?_
    dsimp [Function.comp_def]; field_simp; ring
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_deriv.deriv, hpos_deriv.deriv]
  field_simp; rw [Real.sq_sqrt (by positivity)]; ring

/-- Simplified Euler–Lagrange expansion for `dampedNSLagrangian Φ₀ b`. -/
theorem eulerLagrange1D_dampedNSLagrangian_simplified {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) (b : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t =
      Real.exp (b * t) * deriv Φ₀ (x t) / Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) *
        (deriv (deriv x) t +
          b / deriv Φ₀ (x t) * Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
            Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) -
          deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3) := by
  rw [eulerLagrange1D_dampedNSLagrangian hI hΦ₀ hΦ₀' b hx hxt]
  have hr_ne : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) hxt; congr 1; field_simp; ring

/-- Equivalence of `eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t = 0` with the damped E-L ODE. -/
theorem eulerLagrange1D_dampedNSLagrangian_eq_zero_iff {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) (b : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t = 0 ↔
      deriv (deriv x) t +
        b / deriv Φ₀ (x t) * Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
          Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) +
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 -
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 *
          (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) = 0 := by
  have hfac : Real.exp (b * t) * deriv Φ₀ (x t) /
      Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) ≠ 0 :=
    div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (hΦ₀' (x t) hxt)) (by positivity)
  rw [eulerLagrange1D_dampedNSLagrangian hI hΦ₀ hΦ₀' b hx hxt, mul_eq_zero]; simp [hfac]

/-- Global fifth-order Taylor remainder bound for `(b / r) * arsinh(r * v) * √(1 + (r * v)^2)`. -/
theorem damped_taylor5_remainder_le (b r v : ℝ) (hr : r ≠ 0) :
    |b / r * Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) -
        (b * v + (1 / 3 : ℝ) * b * r ^ 2 * v ^ 3 - (2 / 15 : ℝ) * b * r ^ 4 * v ^ 5)| ≤
      (8 / 15 : ℝ) * |b| * |r| ^ 6 * |v| ^ 7 * Real.sqrt (1 + (r * v) ^ 2) := by
  have hid : b / r * Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) -
      (b * v + (1 / 3 : ℝ) * b * r ^ 2 * v ^ 3 - (2 / 15 : ℝ) * b * r ^ 4 * v ^ 5) =
      (b / r) * (Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) -
        (r * v + (r * v) ^ 3 / 3 - (2 / 15 : ℝ) * (r * v) ^ 5)) := by field_simp
  rw [hid, abs_mul]
  refine (mul_le_mul_of_nonneg_left (TauCeti.abs_arsinh_mul_sqrt_sub_poly5_le (r * v))
    (abs_nonneg (b / r))).trans_eq ?_
  rw [abs_div, abs_mul, mul_pow]; have har : |r| ≠ 0 := abs_ne_zero.mpr hr; field_simp

/-- Asymptotic `O(v ^ 7)` decay at `v = 0` for the fifth-order Taylor remainder. -/
theorem damped_taylor5_isBigO (b r : ℝ) (hr : r ≠ 0) :
    (fun v : ℝ ↦ b / r * Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) -
        (b * v + (1 / 3 : ℝ) * b * r ^ 2 * v ^ 3 - (2 / 15 : ℝ) * b * r ^ 4 * v ^ 5))
      =O[𝓝 0] (fun v ↦ v ^ 7) := by
  have ht : Tendsto (fun v : ℝ ↦ r * v) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul r
  have hcomp := (TauCeti.arsinh_mul_sqrt_taylor5_isBigO.comp_tendsto ht).const_mul_left (b / r)
  have hpow : (fun v : ℝ ↦ (r * v) ^ 7) =O[𝓝 0] (fun v ↦ v ^ 7) :=
    Asymptotics.IsBigO.of_bound (|r| ^ 7) (Eventually.of_forall fun v ↦ by
      simp only [Real.norm_eq_abs, abs_pow, abs_mul, mul_pow, le_refl])
  refine (hcomp.trans hpow).congr' (Eventually.of_forall fun v ↦ ?_) EventuallyEq.rfl
  dsimp [Function.comp_def]; field_simp

private lemma damped_rescaled_eom {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) (b : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) / (Real.exp (b * t) * deriv Φ₀ (x t)) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t =
      deriv (deriv x) t + b / deriv Φ₀ (x t) * Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
        Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) -
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 := by
  have hr : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) hxt
  have hS : Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) ≠ 0 := by positivity
  have he : Real.exp (b * t) ≠ 0 := Real.exp_ne_zero _
  rw [eulerLagrange1D_dampedNSLagrangian_simplified hI hΦ₀ hΦ₀' b hx hxt, ← mul_assoc]; field_simp

/-- Fifth-order Taylor expansion remainder bound for the damped Euler–Lagrange expression. -/
theorem damped_eom_taylor5_remainder_le {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) (b : ℝ)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    let r : ℝ := deriv Φ₀ (x t)
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + (b * v + (1 / 3 : ℝ) * b * r ^ 2 * v ^ 3 -
        (2 / 15 : ℝ) * b * r ^ 4 * v ^ 5) - deriv (deriv Φ₀) (x t) / r ^ 3)| ≤
      (8 / 15 : ℝ) * |b| * |r| ^ 6 * |v| ^ 7 * Real.sqrt (1 + (r * v) ^ 2) := by
  dsimp only; rw [damped_rescaled_eom hI hΦ₀ hΦ₀' b hx hxt]
  convert damped_taylor5_remainder_le b (deriv Φ₀ (x t)) (deriv x t) (hΦ₀' (x t) hxt) using 2
  ring

private lemma abs_arsinh_mul_sqrt_sub_id_le (u : ℝ) :
    |Real.arsinh u * Real.sqrt (1 + u ^ 2) - u| ≤ |u| ^ 3 * Real.sqrt (1 + u ^ 2) := by
  let g : ℝ → ℝ := fun y ↦ Real.arsinh y - y / Real.sqrt (1 + y ^ 2)
  let g' : ℝ → ℝ := fun y ↦ y ^ 2 / ((1 + y ^ 2) * Real.sqrt (1 + y ^ 2))
  have hgd : ∀ y : ℝ, HasDerivAt g (g' y) y := fun y ↦ by
    have hSne : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
    have hsq : HasDerivAt (fun z ↦ 1 + z ^ 2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).const_add 1).congr_deriv (by simp)
    refine ((Real.hasDerivAt_arsinh y).fun_sub
      ((hasDerivAt_id y).fun_div (hsq.sqrt (by positivity)) hSne)).congr_deriv ?_
    dsimp only [g', id_eq]; field_simp; rw [Real.sq_sqrt (by positivity)]; ring
  have hgb : ∀ y : ℝ, |y| ≤ |u| → ‖g' y‖ ≤ |u| ^ 2 := fun y hy ↦ by
    have hSy : (1 : ℝ) ≤ Real.sqrt (1 + y ^ 2) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [sq_nonneg y] : 1 ≤ 1 + y ^ 2)
    have hden : (1 : ℝ) ≤ (1 + y ^ 2) * Real.sqrt (1 + y ^ 2) := by nlinarith [sq_nonneg y]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_self (by positivity) hden).trans
      (by nlinarith [sq_abs y, sq_abs u, abs_nonneg y, abs_nonneg u])
  have hmvt : ∀ {a b : ℝ}, a ≤ b → (∀ y ∈ Ico a b, |y| ≤ |u|) →
      |g b - g a| ≤ |u| ^ 2 * (b - a) := fun hab hbd ↦
    norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g')
      (fun y _ ↦ (hgd y).hasDerivWithinAt) (fun y hy ↦ hgb y (hbd y hy)) _ (right_mem_Icc.mpr hab)
  have hgu : |g u| ≤ |u| ^ 3 := by
    have hg0 : g 0 = 0 := by simp [g]
    rcases le_total 0 u with hu | hu
    · have h := hmvt hu fun y hy ↦ by rw [abs_of_nonneg hu, abs_of_nonneg hy.1]; exact hy.2.le
      rw [hg0, sub_zero, sub_zero] at h; rw [abs_of_nonneg hu] at h ⊢
      simpa [pow_succ, mul_assoc] using h
    · have h := hmvt hu fun y hy ↦ by rw [abs_of_nonpos hu, abs_of_nonpos hy.2.le]; linarith [hy.1]
      rw [hg0, zero_sub, abs_neg, zero_sub, ← abs_of_nonpos hu] at h
      simpa [pow_succ, mul_assoc] using h
  have hSu : 0 < Real.sqrt (1 + u ^ 2) := by positivity
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := hSu.ne'
  rw [show Real.arsinh u * Real.sqrt (1 + u ^ 2) - u = g u * Real.sqrt (1 + u ^ 2) by
    dsimp only [g]; field_simp, abs_mul, abs_of_pos hSu]
  exact mul_le_mul_of_nonneg_right hgu hSu.le

/-- Global cubic zeroth-order Bateman reduction bound under `Φ₀'' + γ₀ f Φ₀'^3 = 0`. -/
theorem damped_eom_zeroth_order_residual_le {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 2 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {f : ℝ → ℝ} {γ₀ b : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I)
    (hgauge : deriv (deriv Φ₀) (x t) + γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0) :
    let r : ℝ := deriv Φ₀ (x t)
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + γ₀ * f (x t))| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  dsimp only
  have hr : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) hxt
  have hg : -(deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3) = γ₀ * f (x t) := by
    rw [show deriv (deriv Φ₀) (x t) = -(γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3) by linarith]
    field_simp
  rw [damped_rescaled_eom hI hΦ₀ hΦ₀' b hx hxt, show deriv (deriv x) t + b / deriv Φ₀ (x t) *
      Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
        Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) -
      deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 -
      (deriv (deriv x) t + b * deriv x t + γ₀ * f (x t)) =
      (b / deriv Φ₀ (x t)) * (Real.arsinh (deriv Φ₀ (x t) * deriv x t) *
        Real.sqrt (1 + (deriv Φ₀ (x t) * deriv x t) ^ 2) - deriv Φ₀ (x t) * deriv x t) by
      rw [sub_eq_add_neg (deriv (deriv x) t + _), hg]; field_simp; ring, abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_arsinh_mul_sqrt_sub_id_le _) (abs_nonneg _)).trans_eq ?_
  rw [abs_div, abs_mul, mul_pow]
  have har : |deriv Φ₀ (x t)| ≠ 0 := abs_ne_zero.mpr hr
  have hsq : |deriv Φ₀ (x t)| ^ 2 = deriv Φ₀ (x t) ^ 2 := sq_abs _
  field_simp; rw [hsq]; ring

/-- Asymptotic `O(v ^ 3)` decay at `v = 0` for the zeroth-order Bateman damping error. -/
theorem damped_eom_zeroth_order_isBigO (b r : ℝ) (hr : r ≠ 0) :
    (fun v : ℝ ↦ b / r * Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) - b * v)
      =O[𝓝 0] (fun v ↦ v ^ 3) := by
  refine Asymptotics.IsBigO.of_bound (2 * |b| * r ^ 2) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos one_pos (abs_pos.mpr hr))] with v hv
  have hrv : |r * v| < 1 := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
    rw [abs_mul, ← lt_div_iff₀' (abs_pos.mpr hr)]; exact hv
  have hS : Real.sqrt (1 + (r * v) ^ 2) ≤ 2 := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using Real.sqrt_le_sqrt
      (by nlinarith [sq_abs (r * v), abs_nonneg (r * v)] : 1 + (r * v) ^ 2 ≤ 4)
  have hid : b / r * Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) - b * v =
      (b / r) * (Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) - r * v) := by field_simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, hid, abs_mul]
  calc |b / r| * |Real.arsinh (r * v) * Real.sqrt (1 + (r * v) ^ 2) - r * v|
      ≤ |b / r| * (|r * v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2)) :=
        mul_le_mul_of_nonneg_left (abs_arsinh_mul_sqrt_sub_id_le _) (abs_nonneg _)
    _ ≤ |b / r| * (|r * v| ^ 3 * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (by positivity)) (abs_nonneg _)
    _ = 2 * |b| * r ^ 2 * |v| ^ 3 := by
        rw [abs_div, abs_mul, mul_pow]
        have har : |r| ≠ 0 := abs_ne_zero.mpr hr; have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
        field_simp; rw [hsq]; ring

/-- Unified zeroth-order Bateman reduction bound for `dampedNSLagrangian` built from an integral
gauge `Φ₀(q) = ∫ ξ in x₀..q, c / √(D ξ)` solving `D'(x t) / (2 * c^2) = γ₀ * f (x t)`. -/
theorem dampedNSLagrangian_invSqrtGauge_zeroth_order_le {I : Set ℝ}
    (hI : IsOpen I) (hIc : Convex ℝ I)
    {D : ℝ → ℝ} (hD_cd : ContDiffOn ℝ 1 D I) (hD_pos : ∀ q ∈ I, 0 < D q)
    {c d : ℝ} (hc : c ≠ 0) {x₀ γ₀ b : ℝ} (hx₀ : x₀ ∈ I) {f : ℝ → ℝ}
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I)
    (hD_der : HasDerivAt D d (x t)) (hode : d / (2 * c ^ 2) = γ₀ * f (x t)) :
    let Φ₀ : ℝ → ℝ := fun q ↦ ∫ ξ in x₀..q, c / Real.sqrt (D ξ)
    let r : ℝ := c / Real.sqrt (D (x t))
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + γ₀ * f (x t))| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  dsimp only
  let ψ : ℝ → ℝ := fun q ↦ c / Real.sqrt (D q)
  have hψ_cd : ContDiffOn ℝ 1 ψ I :=
    (contDiffOn_const (c := c)).div (hD_cd.sqrt fun q hq ↦ (hD_pos q hq).ne')
      fun q hq ↦ (Real.sqrt_pos.mpr (hD_pos q hq)).ne'
  have hG := gauge_integral_contDiffOn hI hIc hψ_cd hx₀
  let Φ₀ : ℝ → ℝ := fun q ↦ ∫ ξ in x₀..q, ψ ξ
  have hΦ₀_ne : ∀ q ∈ I, deriv Φ₀ q ≠ 0 := fun q hq ↦ by
    rw [hG.2 q hq]; exact div_ne_zero hc (Real.sqrt_pos.mpr (hD_pos q hq)).ne'
  have hgauge : deriv (deriv Φ₀) (x t) + γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0 := by
    have hev : deriv Φ₀ =ᶠ[𝓝 (x t)] ψ := Filter.eventually_of_mem (hI.mem_nhds hxt) hG.2
    rw [hev.deriv_eq, hG.2 (x t) hxt]
    have hsol := gauge_sqrt_inv_ode hc hD_der (hD_pos (x t) hxt)
    have hp3 : ψ (x t) ^ 3 ≠ 0 :=
      pow_ne_zero 3 (div_ne_zero hc (Real.sqrt_pos.mpr (hD_pos _ hxt)).ne')
    rw [hode] at hsol; change -deriv ψ (x t) / ψ (x t) ^ 3 = _ at hsol
    rw [div_eq_iff hp3] at hsol; linarith
  simpa [Φ₀, hG.2 (x t) hxt] using
    damped_eom_zeroth_order_residual_le hI hG.1 hΦ₀_ne (b := b) hx hxt hgauge

/-- Linear Bateman oscillator (`f = id`) zeroth-order damped reduction bound for `shoGauge`. -/
theorem linearBateman_zeroth_order_residual_le {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ γ₀ c₁ b : ℝ} (hx₀ : x₀ ∈ I) (hpos : ∀ q ∈ I, 0 < γ₀ * q ^ 2 + c₁)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    let Φ₀ : ℝ → ℝ := fun q ↦ shoGauge x₀ γ₀ c₁ (q, 0)
    let r : ℝ := (Real.sqrt (γ₀ * x t ^ 2 + c₁))⁻¹
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + γ₀ * x t)| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  have h := dampedNSLagrangian_invSqrtGauge_zeroth_order_le hI hIc
    (((contDiff_const.mul (contDiff_id.pow 2)).add contDiff_const).contDiffOn) hpos
    (c := (1 : ℝ)) one_ne_zero hx₀ (f := id) (γ₀ := γ₀) (b := b) hx hxt
    (shoD_hasDerivAt γ₀ c₁ (x t)) (by simp; ring)
  simpa [shoGauge_def, one_div] using h

/-- Nonlinear Bateman oscillator (`f(x) = sin(a * x)`, `0 < a`) zeroth-order reduction bound. -/
theorem nonlinearBateman_zeroth_order_residual_le {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {x₀ a γ₀ c₂ b : ℝ} (ha : 0 < a) (hx₀ : x₀ ∈ I)
    (hpos : ∀ q ∈ I, 0 < a * c₂ - γ₀ * Real.cos (a * q))
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : x t ∈ I) :
    let Φ₀ : ℝ → ℝ := fun q ↦ sineGauge x₀ a γ₀ c₂ (q, 0)
    let r : ℝ := Real.sqrt a / (Real.sqrt 2 * Real.sqrt (a * c₂ - γ₀ * Real.cos (a * x t)))
    let v : ℝ := deriv x t
    |Real.sqrt (1 + (r * v) ^ 2) / (Real.exp (b * t) * r) *
        TauCeti.eulerLagrange1D (dampedNSLagrangian Φ₀ b) x t -
      (deriv (deriv x) t + b * v + γ₀ * Real.sin (a * x t))| ≤
      |b| * r ^ 2 * |v| ^ 3 * Real.sqrt (1 + (r * v) ^ 2) := by
  have h := dampedNSLagrangian_invSqrtGauge_zeroth_order_le hI hIc
    ((contDiff_const.mul (contDiff_const.sub (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))))).contDiffOn)
    (fun q hq ↦ by dsimp [Function.comp_def]; linarith [hpos q hq])
    (Real.sqrt_pos.mpr ha).ne' hx₀ (f := fun q ↦ Real.sin (a * q)) (γ₀ := γ₀) (b := b)
    hx hxt (sineD_hasDerivAt a γ₀ c₂ (x t)) (by rw [Real.sq_sqrt ha.le]; field_simp)
  simpa [sineGauge_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using h

end BatemanOscillators

end Papers.arxiv_2210_09105
