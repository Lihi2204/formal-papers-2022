module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akif Ibragimov, Ernest Zakirov, Ilya
   Indrupskiy, Daniil Anikeev, "Fundamentals in Peaceman Model for Well-Block radius For
   Non-Linear Flows Near Well", arXiv:2203.10140, https://arxiv.org/abs/2203.10140. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DiscreteGreenConvergence
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2203_10140.DiscreteBalance
public import Papers.arxiv_2203_10140.RadialFlow

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Compiled-Source Discrepancy Counterexamples and Repaired Identities

This module formalizes compiling counterexamples on genuine mathematical carriers (the unit disk
Dirichlet Green's function `NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1)`, the exact
`M = 2` finite-difference solution `fdWellMatrix`, and radial Darcy and Forchheimer ODE profiles)
for the five discrepancies in `AAPeaceman_Find_Arch.tex`
(`arXiv:2203.10140`), together with their sharp repaired identities.

All declarations compile strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without invoking any `megatheorem`.

## Main declarations

* `erratum_peaceman_for_green_peaceman_radius_neg_one`,
  `erratum_peaceman_for_green_inverted_radius`, `peaceman_for_green_disk_repaired`:
  Green's function well-block asymptotic sign-reversal counterexamples and repaired equivalence.
* `erratum_darcy_radial_positive_sign_discrepancy`, `erratum_darcy_radial_positive_sign_witness`:
  radial Darcy ODE sign discrepancy and inhabited witness.
* `erratum_assumption_symmetry_diag_vs_axial`:
  `M = 2` five-point stencil counterexample for diagonal vs. axial symmetry.
* `erratum_forchheimer_linear_rate_exponent`, `erratum_forchheimer_linear_rate_exponent_of_ode`:
  Forchheimer quadratic-vs-linear flow-rate exponent counterexample on `(1, 2)`.
* `erratum_dake_derivation1_sign`, `dake_derivation1_repaired`:
  intended-domain counterexample and general repaired derivation for the Forchheimer Dake formula.

## Source correspondence (`AAPeaceman_Find_Arch.tex`)

* Theorem `\ref{Peaceman-for-Green}`, `\eqref{G-Delta-G-R0}` (lines 482–508):
  `erratum_peaceman_for_green_peaceman_radius_neg_one`,
  `erratum_peaceman_for_green_inverted_radius`, `peaceman_for_green_disk_repaired`.
* Equations `\eqref{Darcy-Radial}`, `\eqref{closed-form-pressure-drop-Darcy-q}` (lines 525–532):
  `erratum_darcy_radial_positive_sign_discrepancy`, `erratum_darcy_radial_positive_sign_witness`.
* Assumption `\ref{symmetry}`, `\eqref{a-1}`, `\eqref{p_1-p_0-1}` (lines 543–585):
  `erratum_assumption_symmetry_diag_vs_axial`.
* Equations `\eqref{Radial-Two-Term}`, `\eqref{Radial-grad-pressure-vs-v-r}`,
  `\eqref{closed-form-pressure-drop-two-terms-Forch}` (lines 702–727):
  `erratum_forchheimer_linear_rate_exponent`, `erratum_forchheimer_linear_rate_exponent_of_ode`.
* Equations `\eqref{p_0-p_w-F}`, `\eqref{R_0-for-Forch}`, `\eqref{delta-factor-Forch}`,
  `\eqref{Dake_correct_derivation1}`, `\eqref{Dake_correct}` (lines 748–765, 849–866):
  `erratum_dake_derivation1_sign`, `dake_derivation1_repaired`.

## Formalization Notes

Each item above documents a compiled-source sign or exponent discrepancy on genuine carriers
satisfying all standing assumptions of `arXiv:2203.10140`.
-/

public section

noncomputable section

open Asymptotics Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2203_10140

/-! ### 1. Green's Function Well-Block Asymptotic Sign Discrepancy -/

private lemma not_isBigO_id_of_eventually_const {f : ℝ → ℝ} {c : ℝ}
    (hc : c ≠ 0) (hf : f =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ c) :
    ¬ (f =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) := by
  intro hO
  have hlim0 : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hO.trans_tendsto continuous_id.continuousWithinAt
  have hlimc : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 c) := tendsto_const_nhds.congr' hf.symm
  exact hc (tendsto_nhds_unique hlimc hlim0)

private lemma disk_green_four_sub {x y : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1)
    (hr₂ : 0 < r₂) (hr₂' : r₂ ≤ 1) (hx : ‖x‖ = r₁) (hy : ‖y‖ = r₂) :
    4 * (NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) x -
      NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) y) =
      (2 / Real.pi) * Real.log (r₂ / r₁) := by
  have hx_cb : x ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall, hx] using hr₁'
  have hy_cb : y ∈ Metric.closedBall (0 : ℂ) 1 := by simpa [Metric.mem_closedBall, hy] using hr₂'
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx ▸ hr₁.ne')
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ hr₂.ne')
  rw [NumericalAnalysis.planarDirichletGreen_ball one_pos hx_cb hx0,
    NumericalAnalysis.planarDirichletGreen_ball one_pos hy_cb hy0, hx, hy]
  have hsub : Real.log (1 / r₁) - Real.log (1 / r₂) = Real.log (r₂ / r₁) := by
    rw [Real.log_div one_ne_zero hr₁.ne', Real.log_div one_ne_zero hr₂.ne',
      Real.log_div hr₂.ne' hr₁.ne']
    ring
  rw [← mul_sub, hsub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; norm_num

private lemma disk_green_four_sub_exp {c Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ < 1)
    (hR1 : Δ * Real.exp c < 1) :
    ((Δ : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0}) ∧
      (((Δ * Real.exp c : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0}) ∧
      ‖(Δ : ℂ)‖ = Δ ∧ ‖((Δ * Real.exp c : ℝ) : ℂ)‖ = Δ * Real.exp c ∧
      4 * (NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) (Δ : ℂ) -
        NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) ((Δ * Real.exp c : ℝ) : ℂ)) =
        (2 / Real.pi) * c := by
  have hR_pos : 0 < Δ * Real.exp c := mul_pos hΔ (Real.exp_pos c)
  have hx_norm : ‖(Δ : ℂ)‖ = Δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
  have hy_norm : ‖((Δ * Real.exp c : ℝ) : ℂ)‖ = Δ * Real.exp c := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
  have hx_mem : (Δ : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, hx_norm]; exact hΔ1,
      Complex.ofReal_ne_zero.mpr hΔ.ne'⟩
  have hy_mem : ((Δ * Real.exp c : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
    ⟨by rw [Metric.mem_ball, dist_zero_right, hy_norm]; exact hR1,
      Complex.ofReal_ne_zero.mpr hR_pos.ne'⟩
  have hdiff := disk_green_four_sub hΔ hΔ1.le hR_pos hR1.le hx_norm hy_norm
  have hdiv : Δ * Real.exp c / Δ = Real.exp c := by field_simp [hΔ.ne']
  rw [hdiv, Real.log_exp] at hdiff
  exact ⟨hx_mem, hy_mem, hx_norm, hy_norm, hdiff⟩

private lemma ball_one_standing_props :
    IsOpen (Metric.ball (0 : ℂ) 1) ∧ Bornology.IsBounded (Metric.ball (0 : ℂ) 1) ∧
      IsConnected (Metric.ball (0 : ℂ) 1) ∧ (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧
      NumericalAnalysis.HasPlanarExteriorSphere (Metric.ball (0 : ℂ) 1) :=
  ⟨Metric.isOpen_ball, Metric.isBounded_ball,
    (convex_ball (0 : ℂ) 1).isConnected ⟨0, Metric.mem_ball_self one_pos⟩,
    Metric.mem_ball_self one_pos, NumericalAnalysis.hasPlanarExteriorSphere_ball 0 one_pos⟩

/-- Counterexample on the unit disk Dirichlet Green's function showing that choosing the Peaceman
well-block radius `R₀(Δ) = Δ exp(-π / 2)` gives `4 (G(x) - G(y)) = -1` for `‖x‖ = Δ` and
`‖y‖ = R₀(Δ)` on `(0, 1)`, refuting `4 (G(x) - G(y)) = 1 + O(Δ)` as `Δ → 0⁺`. -/
theorem erratum_peaceman_for_green_peaceman_radius_neg_one :
    let U : Set ℂ := Metric.ball 0 1
    let G := NumericalAnalysis.planarDirichletGreen U
    let R₀ : ℝ → ℝ := fun Δ ↦ Δ * Real.exp (-(Real.pi / 2))
    let x : ℝ → ℂ := fun Δ ↦ (Δ : ℂ)
    let y : ℝ → ℂ := fun Δ ↦ (R₀ Δ : ℂ)
    IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧ (0 : ℂ) ∈ U ∧
      NumericalAnalysis.HasPlanarExteriorSphere U ∧
      (∀ Δ ∈ Ioo (0 : ℝ) 1,
        x Δ ∈ U \ {0} ∧ y Δ ∈ U \ {0} ∧ ‖x Δ‖ = Δ ∧ ‖y Δ‖ = R₀ Δ ∧
          4 * (G (x Δ) - G (y Δ)) = -1) ∧
      ¬ ((fun Δ ↦ 4 * (G (x Δ) - G (y Δ)) - 1) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) := by
  intro U G R₀ x y
  have hexp_pos : 0 < Real.exp (-(Real.pi / 2)) := Real.exp_pos _
  have hexp_lt : Real.exp (-(Real.pi / 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos])
  have hval : ∀ Δ ∈ Ioo (0 : ℝ) 1,
      x Δ ∈ U \ {0} ∧ y Δ ∈ U \ {0} ∧ ‖x Δ‖ = Δ ∧ ‖y Δ‖ = R₀ Δ ∧
        4 * (G (x Δ) - G (y Δ)) = -1 := by
    rintro Δ ⟨hΔ0, hΔ1⟩
    have hR1 : Δ * Real.exp (-(Real.pi / 2)) < 1 :=
      (mul_lt_mul hΔ1 hexp_lt.le hexp_pos zero_le_one).trans_eq (one_mul 1)
    obtain ⟨hx_mem, hy_mem, hx_norm, hy_norm, hdiff⟩ := disk_green_four_sub_exp hΔ0 hΔ1 hR1
    have h4 : 4 * (G (x Δ) - G (y Δ)) = -1 := by
      dsimp only [G, x, y, R₀]; rw [hdiff]; have := Real.pi_ne_zero; field_simp
    exact ⟨hx_mem, hy_mem, hx_norm, hy_norm, h4⟩
  have hnotO : ¬ ((fun Δ ↦ 4 * (G (x Δ) - G (y Δ)) - 1) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) := by
    refine not_isBigO_id_of_eventually_const (c := (-2 : ℝ)) (by norm_num) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with Δ hΔ
    rw [(hval Δ hΔ).2.2.2.2]; norm_num
  obtain ⟨h1, h2, h3, h4, h5⟩ := ball_one_standing_props
  exact ⟨h1, h2, h3, h4, h5, hval, hnotO⟩

/-- Counterexample on the unit disk Dirichlet Green's function showing that `R₀(Δ) = Δ exp(π / 2)`
solves `4 (G(x) - G(y)) = 1` identically for small `Δ > 0` (hence `1 + O(Δ)`), while
`log(Δ / R₀(Δ)) = -π / 2`, refuting `log(Δ / R₀(Δ)) = π / 2 + O(Δ)`. -/
theorem erratum_peaceman_for_green_inverted_radius :
    let U : Set ℂ := Metric.ball 0 1
    let G := NumericalAnalysis.planarDirichletGreen U
    let R₀ : ℝ → ℝ := fun Δ ↦ Δ * Real.exp (Real.pi / 2)
    let x : ℝ → ℂ := fun Δ ↦ (Δ : ℂ)
    let y : ℝ → ℂ := fun Δ ↦ (R₀ Δ : ℂ)
    IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧ (0 : ℂ) ∈ U ∧
      NumericalAnalysis.HasPlanarExteriorSphere U ∧
      (∀ Δ ∈ Ioo (0 : ℝ) (Real.exp (-(Real.pi / 2))),
        x Δ ∈ U \ {0} ∧ y Δ ∈ U \ {0} ∧ ‖x Δ‖ = Δ ∧ ‖y Δ‖ = R₀ Δ ∧
          4 * (G (x Δ) - G (y Δ)) = 1) ∧
      ((fun Δ ↦ 4 * (G (x Δ) - G (y Δ)) - 1) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) ∧
      (∀ Δ : ℝ, 0 < Δ → Real.log (Δ / R₀ Δ) = -(Real.pi / 2)) ∧
      ¬ ((fun Δ ↦ Real.log (Δ / R₀ Δ) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) := by
  intro U G R₀ x y
  have hcut_pos : 0 < Real.exp (-(Real.pi / 2)) := Real.exp_pos _
  have hcut_le : Real.exp (-(Real.pi / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])
  have hval : ∀ Δ ∈ Ioo (0 : ℝ) (Real.exp (-(Real.pi / 2))),
      x Δ ∈ U \ {0} ∧ y Δ ∈ U \ {0} ∧ ‖x Δ‖ = Δ ∧ ‖y Δ‖ = R₀ Δ ∧
        4 * (G (x Δ) - G (y Δ)) = 1 := by
    rintro Δ ⟨hΔ0, hΔ_cut⟩
    have hR1 : Δ * Real.exp (Real.pi / 2) < 1 := by
      have h1 : Real.exp (-(Real.pi / 2)) * Real.exp (Real.pi / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact (mul_lt_mul_of_pos_right hΔ_cut (Real.exp_pos _)).trans_eq h1
    obtain ⟨hx_mem, hy_mem, hx_norm, hy_norm, hdiff⟩ :=
      disk_green_four_sub_exp hΔ0 (lt_of_lt_of_le hΔ_cut hcut_le) hR1
    have h4 : 4 * (G (x Δ) - G (y Δ)) = 1 := by
      dsimp only [G, x, y, R₀]; rw [hdiff]; have := Real.pi_ne_zero; field_simp
    exact ⟨hx_mem, hy_mem, hx_norm, hy_norm, h4⟩
  have hO : (fun Δ ↦ 4 * (G (x Δ) - G (y Δ)) - 1) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ) := by
    refine (isBigO_zero (id : ℝ → ℝ) (𝓝[>] (0 : ℝ))).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT hcut_pos] with Δ hΔ; rw [(hval Δ hΔ).2.2.2.2, sub_self]
  have hlog : ∀ Δ : ℝ, 0 < Δ → Real.log (Δ / R₀ Δ) = -(Real.pi / 2) := fun Δ hΔ ↦ by
    have hdiv : Δ / R₀ Δ = Real.exp (-(Real.pi / 2)) := by
      dsimp only [R₀]; rw [Real.exp_neg]; field_simp [hΔ.ne']
    rw [hdiv, Real.log_exp]
  have hnotO : ¬ ((fun Δ ↦ Real.log (Δ / R₀ Δ) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ)) := by
    refine not_isBigO_id_of_eventually_const (c := -Real.pi) (neg_ne_zero.mpr Real.pi_ne_zero) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with Δ hΔ; rw [hlog Δ hΔ.1]; ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := ball_one_standing_props
  exact ⟨h1, h2, h3, h4, h5, hval, hO, hlog, hnotO⟩

/-- Repaired sign-consistent disk identity: on `Metric.ball 0 1`, if `‖x(Δ)‖ = Δ` and
`‖y(Δ)‖ = R₀(Δ)` remain inside the unit disk for small `Δ > 0`, then
`4 (G(y(Δ)) - G(x(Δ))) = 1 + O(Δ)` holds if and only if `log(Δ / R₀(Δ)) = π / 2 + O(Δ)`. -/
theorem peaceman_for_green_disk_repaired {R₀ : ℝ → ℝ} {x y : ℝ → ℂ}
    (hx_norm : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖x Δ‖ = Δ)
    (hy_norm : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ‖y Δ‖ = R₀ Δ)
    (hx_mem : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), Δ ≤ 1)
    (hy_pos : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 0 < R₀ Δ)
    (hy_mem : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), R₀ Δ ≤ 1) :
    (fun Δ ↦ 4 * (NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) (y Δ) -
        NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) (x Δ)) - 1) =O[𝓝[>] (0 : ℝ)]
        (id : ℝ → ℝ) ↔
      (fun Δ ↦ Real.log (Δ / R₀ Δ) - Real.pi / 2) =O[𝓝[>] (0 : ℝ)] (id : ℝ → ℝ) := by
  have heq : (fun Δ ↦ 4 * (NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) (y Δ) -
        NumericalAnalysis.planarDirichletGreen (Metric.ball 0 1) (x Δ)) - 1) =ᶠ[𝓝[>] (0 : ℝ)]
      fun Δ ↦ (2 / Real.pi) * (Real.log (Δ / R₀ Δ) - Real.pi / 2) := by
    filter_upwards [self_mem_nhdsWithin, hx_norm, hy_norm, hx_mem, hy_pos, hy_mem]
      with Δ hΔ0 hx hy hx1 hy0 hy1
    rw [disk_green_four_sub hy0 hy1 (mem_Ioi.mp hΔ0) hx1 hy hx]
    have hpi := Real.pi_ne_zero; field_simp
  refine ⟨fun h ↦ ?_, fun h ↦ (h.const_mul_left (2 / Real.pi)).congr' heq.symm EventuallyEq.rfl⟩
  refine ((h.congr' heq EventuallyEq.rfl).const_mul_left (Real.pi / 2)).congr' ?_ EventuallyEq.rfl
  filter_upwards with Δ
  field_simp [Real.pi_ne_zero]

/-! ### 2. Radial Darcy ODE Sign Convention Discrepancy -/

/-- Counterexample for the radial Darcy sign convention: any differentiable profile `p` on
`(0, ∞)` solving `-p'(s) = α q / (2π s)` satisfies `p(r) - p(R_e) = -(α q / (2π)) log(r / R_e)`,
strictly differing from `+(α q / (2π)) log(r / R_e)` whenever `α q ≠ 0` and `r ≠ R_e`. -/
theorem erratum_darcy_radial_positive_sign_discrepancy {α q R_e r : ℝ}
    (hαq : α * q ≠ 0) (hRe : 0 < R_e) (hr : 0 < r) (hne : r ≠ R_e)
    {p : ℝ → ℝ} (hp : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt p (-(α * (q / (2 * Real.pi * s)))) s) :
    (∀ s ∈ Ioi (0 : ℝ), -deriv p s = α * (q / (2 * Real.pi * s))) ∧
      p r - p R_e = -(α * q / (2 * Real.pi)) * Real.log (r / R_e) ∧
      p r - p R_e ≠ (α * q / (2 * Real.pi)) * Real.log (r / R_e) := by
  have hp' : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt p (α * (-q) / (2 * Real.pi * s)) s := fun s hs ↦ by
    have heq : -(α * (q / (2 * Real.pi * s))) = α * (-q) / (2 * Real.pi * s) := by ring
    exact heq ▸ hp s hs
  have hdrop' : p r - p R_e = -(α * q / (2 * Real.pi)) * Real.log (r / R_e) := by
    rw [darcy_pressure_drop hRe hr hp']; ring
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), -deriv p s = α * (q / (2 * Real.pi * s)) := fun s hs ↦ by
    rw [(hp s hs).deriv, neg_neg]
  have hlog : Real.log (r / R_e) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (div_pos hr hRe)
    (by rw [ne_eq, div_eq_one_iff_eq hRe.ne']; exact hne)
  have hne_rhs : p r - p R_e ≠ (α * q / (2 * Real.pi)) * Real.log (r / R_e) := by
    rw [hdrop']; intro heq
    have hzero : (α * q / (2 * Real.pi)) * Real.log (r / R_e) = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact hαq ((div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero two_ne_zero Real.pi_ne_zero))
    · exact hlog h2
  exact ⟨hderiv, hdrop', hne_rhs⟩

/-- Concrete inhabited witness (`α = 1`, `q = 1`, `R_e = 1`, `r = 2`) for the radial Darcy ODE sign
discrepancy. -/
theorem erratum_darcy_radial_positive_sign_witness :
    let p : ℝ → ℝ := darcyRadialPressure 1 (-1) 1 0
    (∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt p (-(1 * (1 / (2 * Real.pi * s)))) s ∧
        -deriv p s = 1 * (1 / (2 * Real.pi * s))) ∧
      p 2 - p 1 = -(1 * 1 / (2 * Real.pi)) * Real.log (2 / 1) ∧
      p 2 - p 1 ≠ (1 * 1 / (2 * Real.pi)) * Real.log (2 / 1) := by
  intro p
  have hp : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt p (-(1 * (1 / (2 * Real.pi * s)))) s := fun s hs ↦ by
    have heq : 1 * (-1 : ℝ) / (2 * Real.pi * s) = -(1 * (1 / (2 * Real.pi * s))) := by ring
    exact heq ▸ hasDerivAt_darcyRadialPressure one_ne_zero (mem_Ioi.mp hs).ne'
  obtain ⟨hder, hdrop, hne⟩ := erratum_darcy_radial_positive_sign_discrepancy
    (α := 1) (q := 1) (R_e := 1) (r := 2) (by norm_num) one_pos (by norm_num) (by norm_num) hp
  exact ⟨fun s hs ↦ ⟨hp s hs, hder s hs⟩, hdrop, hne⟩

/-! ### 3. Diagonal vs. Axial Symmetry Slip in the Five-Point Balance -/

/-- Counterexample on the genuine `M = 2` finite-difference solution (`L = 2`, `Δ = 1`,
`k = h = μ = q = 1`): all four diagonal neighbors equal `-1 / 16` and the five-point system holds
throughout the interior with zero boundary data, yet `p(1, 1) - p(0, 0) = 5 / 16 ≠ 1 / 4` whereas
the axial neighbor `(1, 0)` satisfies `p(1, 0) - p(0, 0) = (α / 4) q = 1 / 4`. -/
theorem erratum_assumption_symmetry_diag_vs_axial :
    let p : ℤ × ℤ → ℝ := fdWellMatrix 1 1 1 1 2 2
    (∀ i j : ℤ, |i| < (2 : ℤ) → |j| < (2 : ℤ) →
      (1 * 1 / 1) * ((p (i + 1, j) - 2 * p (i, j) + p (i - 1, j)) +
        (p (i, j + 1) - 2 * p (i, j) + p (i, j - 1))) = if (i, j) = (0, 0) then 1 else 0) ∧
      (∀ i j : ℤ, p (-2, j) = 0 ∧ p (2, j) = 0 ∧ p (i, -2) = 0 ∧ p (i, 2) = 0) ∧
      (p (-1, 1) = -1 / 16 ∧ p (1, -1) = -1 / 16 ∧
        p (-1, -1) = -1 / 16 ∧ p (1, 1) = -1 / 16) ∧
      p (0, 0) = -3 / 8 ∧ p (1, 0) = -1 / 8 ∧ p (1, 1) - p (0, 0) = 5 / 16 ∧
      (peacemanAlpha 1 1 1 / 4) * 1 = 1 / 4 ∧
      p (1, 1) - p (0, 0) ≠ (peacemanAlpha 1 1 1 / 4) * 1 ∧
      p (1, 0) - p (0, 0) = (peacemanAlpha 1 1 1 / 4) * 1 := by
  intro p
  have hpde : ∀ i j : ℤ, |i| < (2 : ℤ) → |j| < (2 : ℤ) →
      (1 * 1 / 1) * ((p (i + 1, j) - 2 * p (i, j) + p (i - 1, j)) +
        (p (i, j + 1) - 2 * p (i, j) + p (i, j - 1))) = if (i, j) = (0, 0) then 1 else 0 :=
    fun i j hi hj ↦ fdWellMatrix_solves_a1 one_ne_zero one_ne_zero one_ne_zero
      (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < 2) hi hj
  have hbdy : ∀ i j : ℤ, p (-2, j) = 0 ∧ p (2, j) = 0 ∧ p (i, -2) = 0 ∧ p (i, 2) = 0 := by
    intro i j
    simpa using fdWellMatrix_boundary_eq_zero 1 1 1 1 (by norm_num : (0 : ℝ) < 2)
      (by norm_num : 0 < 2) i j
  obtain ⟨hp00, hp10, hp11, hax, hdiag, hne⟩ := fdWellMatrix_m2_witness
    (k := 1) (h := 1) (μ := 1) (q := 1) (L := 2)
    one_ne_zero one_ne_zero one_ne_zero (by norm_num)
  have hα : peacemanAlpha 1 1 1 = 1 := by rw [peacemanAlpha_def]; norm_num
  obtain ⟨hd1, hd2, hd3⟩ :
      p (1, 1) = p (-1, 1) ∧ p (-1, 1) = p (-1, -1) ∧ p (-1, -1) = p (1, -1) :=
    fdWellMatrix_diag_eq 1 1 1 1 (by norm_num : (0 : ℝ) < 2) (by norm_num : 0 < 2)
  have hp11' : p (1, 1) = -1 / 16 := by dsimp only [p]; rw [hp11, hα]; norm_num
  have hp00' : p (0, 0) = -3 / 8 := by dsimp only [p]; rw [hp00, hα]; norm_num
  have hp10' : p (1, 0) = -1 / 8 := by dsimp only [p]; rw [hp10, hα]; norm_num
  have hdiag_vals : p (-1, 1) = -1 / 16 ∧ p (1, -1) = -1 / 16 ∧
      p (-1, -1) = -1 / 16 ∧ p (1, 1) = -1 / 16 :=
    ⟨by rw [← hd1, hp11'], by rw [← hd3, ← hd2, ← hd1, hp11'], by rw [← hd2, ← hd1, hp11'], hp11'⟩
  have hdiff : p (1, 1) - p (0, 0) = 5 / 16 := by dsimp only [p]; rw [hdiag, hα]; norm_num
  have hrhs : (peacemanAlpha 1 1 1 / 4) * 1 = 1 / 4 := by rw [hα]; norm_num
  exact ⟨hpde, hbdy, hdiag_vals, hp00', hp10', hdiff, hrhs, (hne one_ne_zero).2, hax⟩

/-! ### 4. Missing Rate-Squared Exponent in the Forchheimer Radial Equations -/

/-- Any solution `p` on `(0, ∞)` of the radial two-term Forchheimer ODE
`-p'(r) = v_r(r) + v_r(r) |v_r(r)|` with `2π r v_r(r) = -2` (`α = β = h = 1`, `q = 2`) satisfies
`p(2) - p(1) = (2 / (2π)) log 2 + (4 / (4π²)) (1 - 1 / 2)`, strictly disagreeing with the
linear-in-`q` pressure drop formula. -/
theorem erratum_forchheimer_linear_rate_exponent_of_ode {v_r p : ℝ → ℝ}
    (hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * 1 * v_r r = -2)
    (hp : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt p (-(1 * v_r r + 1 * (v_r r * |v_r r|))) r) :
    p 2 - p 1 = (2 / (2 * Real.pi)) * Real.log 2 + (4 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) ∧
      p 2 - p 1 ≠ (2 / (2 * Real.pi)) * Real.log 2 + (2 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) := by
  have huniq := forchheimer_radial_ode_signed_unique (α₁ := 1) (β₁ := 1) (h := 1) (q := 2)
    (R₁ := 1) one_pos one_pos v_r hv hp 2 (by norm_num)
  have hsigned : forchheimerRadialPressureSigned (1 / 1) (1 / 1 ^ 2) 2 1 (p 1) 2 =
      forchheimerRadialPressure 1 1 2 1 (p 1) 2 := by
    simpa using forchheimerRadialPressureSigned_eq_of_nonneg (α := 1) (β := 1) (R₁ := 1)
      (p₁ := p 1) (r := 2) (by norm_num : (0 : ℝ) ≤ 2)
  have hdrop : p 2 - p 1 =
      (2 / (2 * Real.pi)) * Real.log 2 + (4 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) := by
    rw [huniq, hsigned, forchheimerRadialPressure_def]; norm_num
  have hne : p 2 - p 1 ≠
      (2 / (2 * Real.pi)) * Real.log 2 + (2 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) := by
    rw [hdrop]; intro heq
    have hsub : 1 / (4 * Real.pi ^ 2) = 0 := by
      have h0 : (4 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) -
          (2 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) = 0 := by linarith
      rwa [show (4 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) -
          (2 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) = 1 / (4 * Real.pi ^ 2) by ring] at h0
    exact div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero)) hsub
  exact ⟨hdrop, hne⟩

/-- Explicit inhabited witness (`α = β = h = 1`, `q = 2`, `R₁ = 1`, `R₂ = 2`) for the missing `q²`
exponent in the Forchheimer gradient and annular pressure-drop equations. -/
theorem erratum_forchheimer_linear_rate_exponent :
    let v_r : ℝ → ℝ := fun r ↦ -2 / (2 * Real.pi * r)
    let p : ℝ → ℝ := forchheimerRadialPressure 1 1 2 1 0
    (∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * v_r r = -2) ∧
      (∀ r ∈ Ioi (0 : ℝ),
        HasDerivAt p (-(v_r r + v_r r * |v_r r|)) r ∧
          -deriv p r = v_r r + v_r r * |v_r r| ∧
          deriv p r ≠ 2 / (2 * Real.pi * r) + 2 / (4 * Real.pi ^ 2 * r ^ 2)) ∧
      p 2 - p 1 = (2 / (2 * Real.pi)) * Real.log 2 + (4 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) ∧
      p 2 - p 1 ≠ (2 / (2 * Real.pi)) * Real.log 2 + (2 / (4 * Real.pi ^ 2)) * (1 - 1 / 2) := by
  intro v_r p
  have hv : ∀ r ∈ Ioi (0 : ℝ), 2 * Real.pi * r * 1 * v_r r = -2 := fun r hr ↦ by
    have hr_ne := (mem_Ioi.mp hr).ne'; have := Real.pi_ne_zero; dsimp only [v_r]; field_simp
  have hsol := forchheimer_radial_ode_solution (α₁ := 1) (β₁ := 1) (h := 1) (q := 2)
    (R₁ := 1) (p₁ := 0) one_pos one_ne_zero v_r hv
  have hp_eq : forchheimerRadialPressureSigned (1 / 1) (1 / 1 ^ 2) 2 1 0 = p := by
    ext r
    simpa [p] using forchheimerRadialPressureSigned_eq_of_nonneg (α := 1) (β := 1) (R₁ := 1)
      (p₁ := 0) (r := r) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hp_eq] at hsol
  have hode : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivAt p (-(v_r r + v_r r * |v_r r|)) r ∧ -deriv p r = v_r r + v_r r * |v_r r| ∧
        deriv p r ≠ 2 / (2 * Real.pi * r) + 2 / (4 * Real.pi ^ 2 * r ^ 2) := fun r hr ↦ by
    obtain ⟨hhas, hneg⟩ := hsol.2 r hr
    have hder : deriv p r = 2 / (2 * Real.pi * r) + 4 / (4 * Real.pi ^ 2 * r ^ 2) := by
      have h1 := forchheimerRadialPressure_deriv (α := 1) (β := 1) (q := 2) (R₁ := 1) (p₁ := 0)
        one_ne_zero (mem_Ioi.mp hr).ne'
      dsimp only [p]; rw [h1]; ring
    have hne_der : deriv p r ≠ 2 / (2 * Real.pi * r) + 2 / (4 * Real.pi ^ 2 * r ^ 2) := by
      rw [hder]; intro heq
      have hsub : 2 / (4 * Real.pi ^ 2 * r ^ 2) = 0 := by
        have h0 : 4 / (4 * Real.pi ^ 2 * r ^ 2) - 2 / (4 * Real.pi ^ 2 * r ^ 2) = 0 := by linarith
        rwa [show 4 / (4 * Real.pi ^ 2 * r ^ 2) - 2 / (4 * Real.pi ^ 2 * r ^ 2) =
          2 / (4 * Real.pi ^ 2 * r ^ 2) by ring] at h0
      exact div_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (by norm_num)
        (pow_ne_zero 2 Real.pi_ne_zero)) (pow_ne_zero 2 (mem_Ioi.mp hr).ne')) hsub
    exact ⟨by simpa using hhas, by simpa using hneg, hne_der⟩
  obtain ⟨hdrop, hne_drop⟩ := erratum_forchheimer_linear_rate_exponent_of_ode hv
    (fun r hr ↦ by simpa using (hode r hr).1)
  exact ⟨fun r hr ↦ by simpa using hv r hr, hode, hdrop, hne_drop⟩

/-! ### 5. Sign Error in the Dake Correction Derivation -/

/-- General repaired identity for the Forchheimer Dake derivation: whenever `α ≠ 0`, `0 < Δ`,
`0 < R_w`, and `δ` satisfies the Forchheimer well-block equation
`δ + (β q / (α π²)) (exp(δ π / 2) / Δ - 1 / Δ) = 1`, the pressure drop at `R₀ = Δ exp(-δ π / 2)`
equals the `+`-signed intermediate expansion and simplifies to the corrected Dake formula. -/
theorem dake_derivation1_repaired {α β q Δ R_w δ p_w : ℝ} (hα : α ≠ 0) (hΔ : 0 < Δ)
    (hRw : 0 < R_w)
    (hδ : δ + β * (q / (α * Real.pi ^ 2)) * (Real.exp (δ * Real.pi / 2) / Δ - 1 / Δ) = 1) :
    let R₀ := Δ * Real.exp (-δ * Real.pi / 2)
    forchheimerRadialPressure α β q R_w p_w R₀ - p_w =
        (α / (2 * Real.pi)) * q * (Real.log (Δ / R_w) - Real.pi / 2 +
          β * q / (2 * α * Real.pi) * (1 / R₀ - 1 / Δ)) +
          β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / R₀) ∧
      forchheimerRadialPressure α β q R_w p_w R₀ - p_w =
        (α / (2 * Real.pi)) * q * Real.log (Δ * Real.exp (-(Real.pi / 2)) / R_w) +
          β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / Δ) := by
  intro R₀
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hinv_R0 : 1 / R₀ = Real.exp (δ * Real.pi / 2) / Δ := by
    dsimp only [R₀]
    rw [show -δ * Real.pi / 2 = -(δ * Real.pi / 2) by ring, Real.exp_neg]
    field_simp [hΔ.ne', (Real.exp_pos (δ * Real.pi / 2)).ne']
  have hδ_solve : -δ * Real.pi / 2 =
      -Real.pi / 2 + β * q / (2 * α * Real.pi) * (1 / R₀ - 1 / Δ) := by
    rw [hinv_R0]
    have hδ' : δ = 1 - β * (q / (α * Real.pi ^ 2)) * (Real.exp (δ * Real.pi / 2) / Δ - 1 / Δ) :=
      eq_sub_of_add_eq hδ
    conv_lhs => rw [hδ']
    field_simp; ring
  have hlog1 : Real.log (R₀ / R_w) = Real.log (Δ / R_w) + (-δ * Real.pi / 2) := by
    dsimp only [R₀]
    rw [mul_div_right_comm, Real.log_mul (div_pos hΔ hRw).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlog2 : Real.log (Δ * Real.exp (-(Real.pi / 2)) / R_w) =
      Real.log (Δ / R_w) - Real.pi / 2 := by
    rw [mul_div_right_comm, Real.log_mul (div_pos hΔ hRw).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have h1 : forchheimerRadialPressure α β q R_w p_w R₀ - p_w =
      (α / (2 * Real.pi)) * q * (Real.log (Δ / R_w) - Real.pi / 2 +
        β * q / (2 * α * Real.pi) * (1 / R₀ - 1 / Δ)) +
        β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / R₀) := by
    rw [forchheimerRadialPressure_def, hlog1, hδ_solve]; ring
  have h2 : forchheimerRadialPressure α β q R_w p_w R₀ - p_w =
      (α / (2 * Real.pi)) * q * Real.log (Δ * Real.exp (-(Real.pi / 2)) / R_w) +
        β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / Δ) := by
    rw [h1, hlog2]; field_simp; ring
  exact ⟨h1, h2⟩

/-- Explicit intended-domain counterexample (`Δ = 1`, `R_w = 1 / 10`, `α = 1`, `β = π² / 2`,
`δ = (2 / π) log 2 ∈ (0, 1)`, `q = 2 (1 - δ) > 0`, `R₀ = 1 / 2`) satisfying all standing
assumptions and Forchheimer sewing equations simultaneously, showing that the `-`-signed
intermediate formula strictly differs from `p₀ - p_w` and from the corrected Dake formula. -/
theorem erratum_dake_derivation1_sign (p_w : ℝ) :
    let Δ : ℝ := 1
    let R_w : ℝ := 1 / 10
    let α : ℝ := 1
    let β : ℝ := Real.pi ^ 2 / 2
    let δ : ℝ := (2 / Real.pi) * Real.log 2
    let q : ℝ := (1 - δ) * 2
    let R₀ : ℝ := Δ * Real.exp (-δ * Real.pi / 2)
    let p₀ : ℝ := forchheimerRadialPressure α β q R_w p_w R₀
    let p₁ : ℝ := p₀ + (α / 4) * q
    let rhsCompiled : ℝ :=
      (α / (2 * Real.pi)) * q * (Real.log (Δ / R_w) - Real.pi / 2 -
        β * q / (2 * α * Real.pi) * (1 / R₀ - 1 / Δ)) +
        β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / R₀)
    let rhsDakeCorrect : ℝ :=
      (α / (2 * Real.pi)) * q * Real.log (Δ * Real.exp (-(Real.pi / 2)) / R_w) +
        β * q ^ 2 / (4 * Real.pi ^ 2) * (1 / R_w - 1 / Δ)
    (0 < Δ ∧ 0 < R_w ∧ R_w < R₀ ∧ R₀ < Δ ∧ Real.exp (Real.pi / 2) * R_w < Δ ∧
        0 < α ∧ 0 < β ∧ 0 < δ ∧ δ < 1 ∧ 0 < q) ∧
      R₀ = 1 / 2 ∧
      δ + β * (q / (α * Real.pi ^ 2)) * (Real.exp (δ * Real.pi / 2) / Δ - 1 / Δ) = 1 ∧
      p₁ - p₀ = (α / 4) * q ∧ p₁ - p_w = forchheimerRadialPressure α β q R_w p_w Δ - p_w ∧
      rhsCompiled ≠ p₀ - p_w ∧ rhsCompiled ≠ rhsDakeCorrect ∧ p₀ - p_w = rhsDakeCorrect := by
  intro Δ R_w α β δ q R₀ p₀ p₁ rhsCompiled rhsDakeCorrect
  have hexp_pi2_gt : 2 < Real.exp (Real.pi / 2) :=
    lt_trans (by linarith [Real.add_one_lt_exp one_ne_zero])
      (Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three]))
  have hexp_pi2_lt : Real.exp (Real.pi / 2) < 9 := by
    have hexp2 : Real.exp 2 < 9 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    exact lt_trans (Real.exp_lt_exp.mpr (by linarith [Real.pi_lt_four])) hexp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < Real.pi / 2 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_pi2_gt
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt : δ < 1 := by
    have hmul := mul_lt_mul_of_pos_left hlog2_lt (by positivity : 0 < 2 / Real.pi)
    exact hmul.trans_eq (by field_simp [Real.pi_ne_zero])
  have hq_pos : 0 < q := by dsimp only [q]; linarith
  have hexp_δ : Real.exp (δ * Real.pi / 2) = 2 := by
    rw [show δ * Real.pi / 2 = Real.log 2 by dsimp only [δ]; field_simp [Real.pi_ne_zero],
      Real.exp_log (by norm_num)]
  have hR0_val : R₀ = 1 / 2 := by
    dsimp only [R₀, Δ]
    rw [one_mul, show (-δ * Real.pi / 2) = -(δ * Real.pi / 2) by ring, Real.exp_neg, hexp_δ]
    norm_num
  have hδ_eq : δ + β * (q / (α * Real.pi ^ 2)) * (Real.exp (δ * Real.pi / 2) / Δ - 1 / Δ) = 1 := by
    rw [hexp_δ]; dsimp only [Δ, α, β, q]; field_simp [Real.pi_ne_zero]; ring
  have hparams : 0 < Δ ∧ 0 < R_w ∧ R_w < R₀ ∧ R₀ < Δ ∧ Real.exp (Real.pi / 2) * R_w < Δ ∧
      0 < α ∧ 0 < β ∧ 0 < δ ∧ δ < 1 ∧ 0 < q := by
    refine ⟨one_pos, by norm_num, ?_, ?_, ?_, one_pos, by positivity, hδ_pos, hδ_lt, hq_pos⟩
    · rw [hR0_val]; norm_num [R_w]
    · rw [hR0_val]; norm_num [Δ]
    · dsimp only [R_w, Δ]; linarith
  have hp1_p0 : p₁ - p₀ = (α / 4) * q := by dsimp only [p₁]; ring
  have hrep := dake_derivation1_repaired (α := α) (β := β) (q := q) (Δ := Δ) (R_w := R_w)
    (δ := δ) (p_w := p_w) one_ne_zero one_pos (by norm_num) hδ_eq
  dsimp only at hrep
  have hp1_pw : p₁ - p_w = forchheimerRadialPressure α β q R_w p_w Δ - p_w := by
    have hstep1 : p₁ - p_w = (p₀ - p_w) + (α / 4) * q := by dsimp only [p₁]; ring
    rw [hstep1, hrep.2, mul_div_right_comm, Real.log_mul (by norm_num [Δ, R_w])
      (Real.exp_pos _).ne', Real.log_exp, forchheimerRadialPressure_def]
    field_simp [Real.pi_ne_zero]; ring
  have hgap : (forchheimerRadialPressure α β q R_w p_w R₀ - p_w) - rhsCompiled =
      (β * q ^ 2 / (2 * Real.pi ^ 2)) * (1 / R₀ - 1 / Δ) := by
    rw [hrep.1]; dsimp only [rhsCompiled]; field_simp [Real.pi_ne_zero]; ring
  have hgap_pos : 0 < (β * q ^ 2 / (2 * Real.pi ^ 2)) * (1 / R₀ - 1 / Δ) := by
    rw [hR0_val]; exact mul_pos (by positivity) (by norm_num [Δ])
  have hne1 : rhsCompiled ≠ p₀ - p_w := fun heq ↦ by
    have h0 : (p₀ - p_w) - rhsCompiled = 0 := sub_eq_zero.mpr heq.symm
    change (forchheimerRadialPressure α β q R_w p_w R₀ - p_w) - rhsCompiled = 0 at h0; linarith
  have hne2 : rhsCompiled ≠ rhsDakeCorrect := fun heq ↦ by
    have h0 : (p₀ - p_w) - rhsCompiled = 0 := by dsimp only [p₀]; rw [hrep.2, heq, sub_self]
    change (forchheimerRadialPressure α β q R_w p_w R₀ - p_w) - rhsCompiled = 0 at h0; linarith
  exact ⟨hparams, hR0_val, hδ_eq, hp1_p0, hp1_pw, hne1, hne2, hrep.2⟩

end Papers.arxiv_2203_10140

end
