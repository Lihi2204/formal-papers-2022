module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# First-Principles Circle $S_1$ Green Function and Circle Shell Theorem

Formalizes the first-principles $S_1$ circle Green function on $[-\pi, \pi]$, its distributional
second derivative, its relation to the $N = 1$ radial Green function, and the $N = 1$ circle shell
theorem from Curtright and Alshal, *Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`,
Section "The Shell Theorem" and Appendix, lines 555–572).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `circleGreen`, `circleGreen_def`, `circleGreen_zero`, `circleGreen_neg`, `circleGreen_pi`,
  `circleGreen_neg_pi`: first-principles $S_1$ Green function
  $G(\theta) = \frac{1}{2}|\theta| - \frac{1}{4\pi}\theta^2$ on $[-\pi, \pi]$, even symmetry, and
  south-pole values $G(\pm\pi) = \pi/4$.
* `continuous_circleGreen`, `hasDerivAt_circleGreen_of_pos`, `hasDerivAt_circleGreen_of_neg`,
  `hasDerivWithinAt_circleGreen_Ioi_zero`, `hasDerivWithinAt_circleGreen_Iio_zero`,
  `tendsto_deriv_circleGreen_zero_right`, `tendsto_deriv_circleGreen_zero_left`,
  `circleGreen_north_pole_slope_jump`: continuity on $\mathbb{R}$, derivatives on $(0, \infty)$ and
  $(-\infty, 0)$, one-sided north-pole limits $\pm 1/2$, and unit slope jump
  $\partial_+ G(0) - \partial_- G(0) = 1$ at the north pole $\theta = 0$.
* `hasDerivAt_circleGreen_pi`, `hasDerivAt_circleGreen_neg_pi`, `tendsto_deriv_circleGreen_pi`,
  `tendsto_deriv_circleGreen_neg_pi`, `secondDeriv_circleGreen_of_ne_zero`,
  `circleGreen_distributional_secondDeriv`: smooth vanishing slope at the south pole
  $\theta = \pm\pi$, constant second derivative $-1/(2\pi)$ away from $\theta = 0$, and the
  distributional identity $G''(\theta) = \delta(\theta) - 1/(2\pi)$ against $2\pi$-periodic
  $C^2$ test functions on $[-\pi, \pi]$.
* `nsphereGreenRadial_one_eq_circleGreen`, `nsphereRepulsiveForce_one`: agreement of the $N = 1$
  general radial Green function $G_{\mathrm{radial}}(\theta, 1)$ with $G(\theta) - G(\pi/2)$ on
  $(0, \pi)$ and closed-form $N = 1$ repulsive polar force $F(\theta, 1) = 1/2 - \theta/(2\pi)$.
* `circleShellPotential`, `circleShellPotential_def`, `hasDerivAt_circleShellPotential_of_lt`,
  `hasDerivAt_circleShellPotential_of_gt`, `new_shell_theorem_circle`: $N = 1$ circle shell
  theorem for a uniform charge $Q$ on $S_0 = \{+\vartheta, -\vartheta\} \subset S_1$, equating
  the shell potential derivative to a point charge $Q$ at the opposing Faraday pole ($\pi$ for
  $\theta < \vartheta$ and $0$ for $\vartheta < \theta$).

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Section "Appendix", $S_1$ circle Green function (lines 555–572): `circleGreen`,
    `tendsto_deriv_circleGreen_zero_right`, `tendsto_deriv_circleGreen_zero_left`,
    `circleGreen_north_pole_slope_jump`, `circleGreen_distributional_secondDeriv`,
    `nsphereGreenRadial_one_eq_circleGreen`.
  - Section "The Shell Theorem" ($N = 1$ case, lines 248–263): `circleShellPotential`,
    `hasDerivAt_circleShellPotential_of_lt`, `hasDerivAt_circleShellPotential_of_gt`,
    `new_shell_theorem_circle`.

## Formalization Notes

None for this section.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2211_08236

/-! ### Circle $S_1$ Green Function (`N = 1`, `θ ∈ [-π, π]`) -/

/-- First-principles Green function on the circle `S_1` for `θ ∈ [-π, π]`:
`G(θ) = (1 / 2) |θ| - (1 / (4π)) θ²`. -/
@[expose] def circleGreen (θ : ℝ) : ℝ :=
  (1 / 2) * |θ| - (1 / (4 * Real.pi)) * θ ^ 2

/-- Definitional unfolding of `circleGreen`. -/
theorem circleGreen_def (θ : ℝ) :
    circleGreen θ = (1 / 2) * |θ| - (1 / (4 * Real.pi)) * θ ^ 2 := rfl

@[simp]
theorem circleGreen_zero : circleGreen 0 = 0 := by
  simp [circleGreen_def]

@[simp]
theorem circleGreen_neg (θ : ℝ) : circleGreen (-θ) = circleGreen θ := by
  simp [circleGreen_def]

/-- South-pole value `G(π) = π / 4`. -/
theorem circleGreen_pi : circleGreen Real.pi = Real.pi / 4 := by
  rw [circleGreen_def, abs_of_pos Real.pi_pos]
  field_simp [Real.pi_ne_zero]
  ring

/-- South-pole value `G(-π) = π / 4`. -/
theorem circleGreen_neg_pi : circleGreen (-Real.pi) = Real.pi / 4 := by
  rw [circleGreen_neg, circleGreen_pi]

/-- Continuity of `circleGreen` on `ℝ`. -/
theorem continuous_circleGreen : Continuous circleGreen := by
  have h : circleGreen = fun θ : ℝ ↦ (1 / 2) * |θ| - (1 / (4 * Real.pi)) * θ ^ 2 := by
    ext θ; exact circleGreen_def θ
  rw [h]
  fun_prop

private def circleGreenPolyPos (t : ℝ) : ℝ :=
  (1 / 2) * t - (1 / (4 * Real.pi)) * t ^ 2

private def circleGreenPolyPosDeriv (t : ℝ) : ℝ :=
  1 / 2 - t / (2 * Real.pi)

private def circleGreenPolyNeg (t : ℝ) : ℝ :=
  -(1 / 2) * t - (1 / (4 * Real.pi)) * t ^ 2

private def circleGreenPolyNegDeriv (t : ℝ) : ℝ :=
  -(1 / 2) - t / (2 * Real.pi)

private lemma circleGreen_eq_polyPos_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    circleGreen t = circleGreenPolyPos t := by
  rw [circleGreen_def, abs_of_nonneg ht, circleGreenPolyPos]

private lemma circleGreen_eq_polyNeg_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    circleGreen t = circleGreenPolyNeg t := by
  rw [circleGreen_def, abs_of_nonpos ht, circleGreenPolyNeg]
  ring

private lemma hasDerivAt_circleGreenPolyPos (θ : ℝ) :
    HasDerivAt circleGreenPolyPos (circleGreenPolyPosDeriv θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) (1 / 2) θ := by
    simpa using (hasDerivAt_id θ).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * t ^ 2)
      ((1 / (4 * Real.pi)) * (2 * θ)) θ := by
    simpa using ((hasDerivAt_id θ).fun_pow 2).const_mul (1 / (4 * Real.pi))
  refine (h1.sub h2).congr_deriv ?_
  change 1 / 2 - 1 / (4 * Real.pi) * (2 * θ) = 1 / 2 - θ / (2 * Real.pi)
  ring

private lemma hasDerivAt_circleGreenPolyNeg (θ : ℝ) :
    HasDerivAt circleGreenPolyNeg (circleGreenPolyNegDeriv θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * t) (-(1 / 2)) θ := by
    simpa using (hasDerivAt_id θ).const_mul (-(1 / 2 : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Real.pi)) * t ^ 2)
      ((1 / (4 * Real.pi)) * (2 * θ)) θ := by
    simpa using ((hasDerivAt_id θ).fun_pow 2).const_mul (1 / (4 * Real.pi))
  refine (h1.sub h2).congr_deriv ?_
  change -(1 / 2) - 1 / (4 * Real.pi) * (2 * θ) = -(1 / 2) - θ / (2 * Real.pi)
  ring

private lemma hasDerivAt_circleGreenPolyPosDeriv (θ : ℝ) :
    HasDerivAt circleGreenPolyPosDeriv (-(1 / (2 * Real.pi))) θ :=
  (((hasDerivAt_id θ).div_const (2 * Real.pi)).const_sub (1 / 2)).congr_deriv (by ring)

private lemma hasDerivAt_circleGreenPolyNegDeriv (θ : ℝ) :
    HasDerivAt circleGreenPolyNegDeriv (-(1 / (2 * Real.pi))) θ :=
  (((hasDerivAt_id θ).div_const (2 * Real.pi)).const_sub (-(1 / 2))).congr_deriv (by ring)

/-- Derivative of `circleGreen` for `θ > 0`: `G'(θ) = 1 / 2 - θ / (2π)`. -/
theorem hasDerivAt_circleGreen_of_pos {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt circleGreen (1 / 2 - θ / (2 * Real.pi)) θ := by
  have hev : circleGreen =ᶠ[𝓝 θ] circleGreenPolyPos := by
    filter_upwards [Ioi_mem_nhds hθ] with t ht
    exact circleGreen_eq_polyPos_of_nonneg ht.le
  exact (hasDerivAt_circleGreenPolyPos θ).congr_of_eventuallyEq hev

/-- Derivative of `circleGreen` for `θ < 0`: `G'(θ) = -1 / 2 - θ / (2π)`. -/
theorem hasDerivAt_circleGreen_of_neg {θ : ℝ} (hθ : θ < 0) :
    HasDerivAt circleGreen (-(1 / 2) - θ / (2 * Real.pi)) θ := by
  have hev : circleGreen =ᶠ[𝓝 θ] circleGreenPolyNeg := by
    filter_upwards [Iio_mem_nhds hθ] with t ht
    exact circleGreen_eq_polyNeg_of_nonpos ht.le
  exact (hasDerivAt_circleGreenPolyNeg θ).congr_of_eventuallyEq hev

/-- Right-hand derivative of `circleGreen` at the north pole `θ = 0` equals `1 / 2`. -/
theorem hasDerivWithinAt_circleGreen_Ioi_zero :
    HasDerivWithinAt circleGreen (1 / 2) (Ioi 0) 0 := by
  have hd : HasDerivWithinAt circleGreenPolyPos (1 / 2) (Ioi 0) 0 := by
    convert (hasDerivAt_circleGreenPolyPos 0).hasDerivWithinAt using 1
    change (1 / 2 : ℝ) = 1 / 2 - 0 / (2 * Real.pi)
    ring
  refine hd.congr (fun t ht ↦ circleGreen_eq_polyPos_of_nonneg ht.le) ?_
  rw [circleGreen_zero, circleGreenPolyPos]
  ring

/-- Left-hand derivative of `circleGreen` at the north pole `θ = 0` equals `-1 / 2`. -/
theorem hasDerivWithinAt_circleGreen_Iio_zero :
    HasDerivWithinAt circleGreen (-1 / 2) (Iio 0) 0 := by
  have hd : HasDerivWithinAt circleGreenPolyNeg (-1 / 2) (Iio 0) 0 := by
    convert (hasDerivAt_circleGreenPolyNeg 0).hasDerivWithinAt using 1
    change (-1 / 2 : ℝ) = -(1 / 2) - 0 / (2 * Real.pi)
    ring
  refine hd.congr (fun t ht ↦ circleGreen_eq_polyNeg_of_nonpos ht.le) ?_
  rw [circleGreen_zero, circleGreenPolyNeg]
  ring

/-- Right-hand limit of `G'(θ)` at the north pole: `lim_{θ → 0⁺} G'(θ) = 1 / 2`. -/
theorem tendsto_deriv_circleGreen_zero_right :
    Tendsto (deriv circleGreen) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hev : deriv circleGreen =ᶠ[𝓝[>] 0] circleGreenPolyPosDeriv := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_circleGreen_of_pos ht).deriv
  refine (Filter.tendsto_congr' hev).mpr ?_
  have h0 : circleGreenPolyPosDeriv 0 = 1 / 2 := by
    change 1 / 2 - (0 : ℝ) / (2 * Real.pi) = 1 / 2
    ring
  rw [← h0]
  have hc : Continuous circleGreenPolyPosDeriv := by
    change Continuous (fun t : ℝ ↦ 1 / 2 - t / (2 * Real.pi))
    fun_prop
  exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Left-hand limit of `G'(θ)` at the north pole: `lim_{θ → 0⁻} G'(θ) = -1 / 2`. -/
theorem tendsto_deriv_circleGreen_zero_left :
    Tendsto (deriv circleGreen) (𝓝[<] 0) (𝓝 (-1 / 2)) := by
  have hev : deriv circleGreen =ᶠ[𝓝[<] 0] circleGreenPolyNegDeriv := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hasDerivAt_circleGreen_of_neg ht).deriv
  refine (Filter.tendsto_congr' hev).mpr ?_
  have h0 : circleGreenPolyNegDeriv 0 = -1 / 2 := by
    change -(1 / 2 : ℝ) - 0 / (2 * Real.pi) = -1 / 2
    ring
  rw [← h0]
  have hc : Continuous circleGreenPolyNegDeriv := by
    change Continuous (fun t : ℝ ↦ -(1 / 2) - t / (2 * Real.pi))
    fun_prop
  exact (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Unit slope jump `∂₊ G(0) - ∂₋ G(0) = 1` across the north pole `θ = 0`, producing the
unit Dirac delta `δ(θ)` in `G''(θ) = δ(θ) - 1 / (2π)`. -/
theorem circleGreen_north_pole_slope_jump :
    derivWithin circleGreen (Ioi 0) 0 - derivWithin circleGreen (Iio 0) 0 = 1 := by
  rw [hasDerivWithinAt_circleGreen_Ioi_zero.derivWithin (uniqueDiffWithinAt_Ioi 0),
    hasDerivWithinAt_circleGreen_Iio_zero.derivWithin (uniqueDiffWithinAt_Iio 0)]
  norm_num

/-- At the south pole `θ = π`, the `θ²` term cancels the slope of `(1/2)|θ|`: `G'(π) = 0`. -/
theorem hasDerivAt_circleGreen_pi : HasDerivAt circleGreen 0 Real.pi := by
  convert hasDerivAt_circleGreen_of_pos Real.pi_pos using 1
  field_simp [Real.pi_ne_zero]
  ring

/-- At the south pole `θ = -π`, `G'(-π) = 0`. -/
theorem hasDerivAt_circleGreen_neg_pi : HasDerivAt circleGreen 0 (-Real.pi) := by
  convert hasDerivAt_circleGreen_of_neg (neg_lt_zero.mpr Real.pi_pos) using 1
  field_simp [Real.pi_ne_zero]
  ring

/-- Continuity of the derivative at the south pole: `lim_{θ → π} G'(θ) = 0`. -/
theorem tendsto_deriv_circleGreen_pi :
    Tendsto (deriv circleGreen) (𝓝[≠] Real.pi) (𝓝 0) := by
  have hev : deriv circleGreen =ᶠ[𝓝[≠] Real.pi] circleGreenPolyPosDeriv := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds Real.pi_pos)] with t ht
    exact (hasDerivAt_circleGreen_of_pos ht).deriv
  refine (Filter.tendsto_congr' hev).mpr ?_
  have h0 : circleGreenPolyPosDeriv Real.pi = 0 := by
    change 1 / 2 - Real.pi / (2 * Real.pi) = 0
    field_simp [Real.pi_ne_zero]
    ring
  rw [← h0]
  have hc : Continuous circleGreenPolyPosDeriv := by
    change Continuous (fun t : ℝ ↦ 1 / 2 - t / (2 * Real.pi))
    fun_prop
  exact (hc.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds

/-- Continuity of the derivative at the south pole: `lim_{θ → -π} G'(θ) = 0`. -/
theorem tendsto_deriv_circleGreen_neg_pi :
    Tendsto (deriv circleGreen) (𝓝[≠] (-Real.pi)) (𝓝 0) := by
  have hev : deriv circleGreen =ᶠ[𝓝[≠] (-Real.pi)] circleGreenPolyNegDeriv := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (neg_lt_zero.mpr Real.pi_pos))] with t ht
    exact (hasDerivAt_circleGreen_of_neg ht).deriv
  refine (Filter.tendsto_congr' hev).mpr ?_
  have h0 : circleGreenPolyNegDeriv (-Real.pi) = 0 := by
    change -(1 / 2) - (-Real.pi) / (2 * Real.pi) = 0
    field_simp [Real.pi_ne_zero]
    ring
  rw [← h0]
  have hc : Continuous circleGreenPolyNegDeriv := by
    change Continuous (fun t : ℝ ↦ -(1 / 2) - t / (2 * Real.pi))
    fun_prop
  exact (hc.continuousAt (x := -Real.pi)).tendsto.mono_left nhdsWithin_le_nhds

/-- Away from `θ = 0`, `G''(θ) = -1 / (2π)`. -/
theorem secondDeriv_circleGreen_of_ne_zero {θ : ℝ} (hθ : θ ≠ 0) :
    deriv (deriv circleGreen) θ = -(1 / (2 * Real.pi)) := by
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · have hev : deriv circleGreen =ᶠ[𝓝 θ] circleGreenPolyNegDeriv := by
      filter_upwards [Iio_mem_nhds hneg] with t ht
      exact (hasDerivAt_circleGreen_of_neg ht).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_circleGreenPolyNegDeriv θ).deriv
  · have hev : deriv circleGreen =ᶠ[𝓝 θ] circleGreenPolyPosDeriv := by
      filter_upwards [Ioi_mem_nhds hpos] with t ht
      exact (hasDerivAt_circleGreen_of_pos ht).deriv
    rw [hev.deriv_eq]
    exact (hasDerivAt_circleGreenPolyPosDeriv θ).deriv

/-! ### Distributional Second Derivative on the Circle -/

/-- Distributional second-derivative identity on `S_1` (`d²G / dθ² = δ(θ) - 1 / (2π)`):
for every `2π`-periodic `C²` test function `φ` on `[-π, π]`,
`∫_{-π}^{π} G(θ) φ''(θ) dθ = φ(0) - (1 / (2π)) ∫_{-π}^{π} φ(θ) dθ`. -/
theorem circleGreen_distributional_secondDeriv {φ : ℝ → ℝ}
    (hφ1 : ∀ x ∈ Icc (-Real.pi) Real.pi, DifferentiableAt ℝ φ x)
    (hφ2 : ∀ x ∈ Icc (-Real.pi) Real.pi, DifferentiableAt ℝ (deriv φ) x)
    (hcont : ContinuousOn (deriv (deriv φ)) (Icc (-Real.pi) Real.pi))
    (hper0 : φ (-Real.pi) = φ Real.pi)
    (hper1 : deriv φ (-Real.pi) = deriv φ Real.pi) :
    (∫ θ in (-Real.pi)..Real.pi, circleGreen θ * deriv (deriv φ) θ) =
      φ 0 - (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, φ θ := by
  have hneg_pi_le : -Real.pi ≤ 0 := by linarith [Real.pi_pos]
  have hpi_ge : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hIccL : uIcc (-Real.pi) 0 ⊆ Icc (-Real.pi) Real.pi := by
    rw [uIcc_of_le hneg_pi_le]
    exact Icc_subset_Icc_right hpi_ge
  have hIccR : uIcc 0 Real.pi ⊆ Icc (-Real.pi) Real.pi := by
    rw [uIcc_of_le hpi_ge]
    exact Icc_subset_Icc_left hneg_pi_le
  have hφ_cont : ContinuousOn φ (Icc (-Real.pi) Real.pi) :=
    fun x hx ↦ (hφ1 x hx).continuousAt.continuousWithinAt
  have hdφ_cont : ContinuousOn (deriv φ) (Icc (-Real.pi) Real.pi) :=
    fun x hx ↦ (hφ2 x hx).continuousAt.continuousWithinAt
  have hprod_cont : ContinuousOn (fun θ ↦ circleGreen θ * deriv (deriv φ) θ)
      (Icc (-Real.pi) Real.pi) :=
    continuous_circleGreen.continuousOn.mul hcont
  have hint_prod_L : IntervalIntegrable (fun θ ↦ circleGreen θ * deriv (deriv φ) θ)
      volume (-Real.pi) 0 :=
    (hprod_cont.mono hIccL).intervalIntegrable
  have hint_prod_R : IntervalIntegrable (fun θ ↦ circleGreen θ * deriv (deriv φ) θ)
      volume 0 Real.pi :=
    (hprod_cont.mono hIccR).intervalIntegrable
  have hint_φ_L : IntervalIntegrable φ volume (-Real.pi) 0 :=
    (hφ_cont.mono hIccL).intervalIntegrable
  have hint_φ_R : IntervalIntegrable φ volume 0 Real.pi :=
    (hφ_cont.mono hIccR).intervalIntegrable
  have hint_dφ_L : IntervalIntegrable (deriv φ) volume (-Real.pi) 0 :=
    (hdφ_cont.mono hIccL).intervalIntegrable
  have hint_dφ_R : IntervalIntegrable (deriv φ) volume 0 Real.pi :=
    (hdφ_cont.mono hIccR).intervalIntegrable
  have hint_ddφ_L : IntervalIntegrable (deriv (deriv φ)) volume (-Real.pi) 0 :=
    (hcont.mono hIccL).intervalIntegrable
  have hint_ddφ_R : IntervalIntegrable (deriv (deriv φ)) volume 0 Real.pi :=
    (hcont.mono hIccR).intervalIntegrable
  have hcongr_L : (∫ θ in (-Real.pi)..0, circleGreen θ * deriv (deriv φ) θ) =
      ∫ θ in (-Real.pi)..0, circleGreenPolyNeg θ * deriv (deriv φ) θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hneg_pi_le] at hθ
    rw [circleGreen_eq_polyNeg_of_nonpos hθ.2]
  have hcongr_R : (∫ θ in 0..Real.pi, circleGreen θ * deriv (deriv φ) θ) =
      ∫ θ in 0..Real.pi, circleGreenPolyPos θ * deriv (deriv φ) θ := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [uIcc_of_le hpi_ge] at hθ
    rw [circleGreen_eq_polyPos_of_nonneg hθ.1]
  have hcont_neg_deriv : Continuous circleGreenPolyNegDeriv := by
    change Continuous (fun t : ℝ ↦ -(1 / 2) - t / (2 * Real.pi))
    fun_prop
  have hcont_pos_deriv : Continuous circleGreenPolyPosDeriv := by
    change Continuous (fun t : ℝ ↦ 1 / 2 - t / (2 * Real.pi))
    fun_prop
  have hibp_L1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := circleGreenPolyNeg) (u' := circleGreenPolyNegDeriv)
    (v := deriv φ) (v' := deriv (deriv φ))
    (fun x _ ↦ hasDerivAt_circleGreenPolyNeg x)
    (fun x hx ↦ (hφ2 x (hIccL hx)).hasDerivAt)
    (hcont_neg_deriv.intervalIntegrable _ _) hint_ddφ_L
  have hibp_L2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := circleGreenPolyNegDeriv) (u' := fun _ ↦ -(1 / (2 * Real.pi)))
    (v := φ) (v' := deriv φ)
    (fun x _ ↦ hasDerivAt_circleGreenPolyNegDeriv x)
    (fun x hx ↦ (hφ1 x (hIccL hx)).hasDerivAt)
    intervalIntegrable_const hint_dφ_L
  have hibp_R1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := circleGreenPolyPos) (u' := circleGreenPolyPosDeriv)
    (v := deriv φ) (v' := deriv (deriv φ))
    (fun x _ ↦ hasDerivAt_circleGreenPolyPos x)
    (fun x hx ↦ (hφ2 x (hIccR hx)).hasDerivAt)
    (hcont_pos_deriv.intervalIntegrable _ _) hint_ddφ_R
  have hibp_R2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := circleGreenPolyPosDeriv) (u' := fun _ ↦ -(1 / (2 * Real.pi)))
    (v := φ) (v' := deriv φ)
    (fun x _ ↦ hasDerivAt_circleGreenPolyPosDeriv x)
    (fun x hx ↦ (hφ1 x (hIccR hx)).hasDerivAt)
    intervalIntegrable_const hint_dφ_R
  have hcm_L : (∫ x in (-Real.pi)..0, -(1 / (2 * Real.pi)) * φ x) =
      -(1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..0, φ x :=
    intervalIntegral.integral_const_mul _ _
  have hcm_R : (∫ x in 0..Real.pi, -(1 / (2 * Real.pi)) * φ x) =
      -(1 / (2 * Real.pi)) * ∫ x in 0..Real.pi, φ x :=
    intervalIntegral.integral_const_mul _ _
  have hsplit_lhs := intervalIntegral.integral_add_adjacent_intervals hint_prod_L hint_prod_R
  have hsplit_rhs := intervalIntegral.integral_add_adjacent_intervals hint_φ_L hint_φ_R
  have hvN0 : circleGreenPolyNeg 0 = 0 := by rw [circleGreenPolyNeg]; ring
  have hvNpi : circleGreenPolyNeg (-Real.pi) = Real.pi / 4 := by
    rw [circleGreenPolyNeg]
    field_simp [Real.pi_ne_zero]
    ring
  have hdN0 : circleGreenPolyNegDeriv 0 = -(1 / 2) := by rw [circleGreenPolyNegDeriv]; ring
  have hdNpi : circleGreenPolyNegDeriv (-Real.pi) = 0 := by
    rw [circleGreenPolyNegDeriv]
    field_simp [Real.pi_ne_zero]
    ring
  have hvP0 : circleGreenPolyPos 0 = 0 := by rw [circleGreenPolyPos]; ring
  have hvPpi : circleGreenPolyPos Real.pi = Real.pi / 4 := by
    rw [circleGreenPolyPos]
    field_simp [Real.pi_ne_zero]
    ring
  have hdP0 : circleGreenPolyPosDeriv 0 = 1 / 2 := by rw [circleGreenPolyPosDeriv]; ring
  have hdPpi : circleGreenPolyPosDeriv Real.pi = 0 := by
    rw [circleGreenPolyPosDeriv]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hper0] at hibp_L2
  rw [hper1] at hibp_L1
  rw [hvN0, hvNpi] at hibp_L1
  rw [hdN0, hdNpi, hcm_L] at hibp_L2
  rw [hvP0, hvPpi] at hibp_R1
  rw [hdP0, hdPpi, hcm_R] at hibp_R2
  simp only [zero_mul, sub_zero, zero_sub] at hibp_L1 hibp_L2 hibp_R1 hibp_R2
  calc
    (∫ θ in (-Real.pi)..Real.pi, circleGreen θ * deriv (deriv φ) θ)
        = (∫ θ in (-Real.pi)..0, circleGreen θ * deriv (deriv φ) θ) +
            ∫ θ in 0..Real.pi, circleGreen θ * deriv (deriv φ) θ := hsplit_lhs.symm
    _ = (∫ θ in (-Real.pi)..0, circleGreenPolyNeg θ * deriv (deriv φ) θ) +
            ∫ θ in 0..Real.pi, circleGreenPolyPos θ * deriv (deriv φ) θ := by
          rw [hcongr_L, hcongr_R]
    _ = (-(Real.pi / 4 * deriv φ Real.pi) -
            (-(1 / 2) * φ 0 - -(1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..0, φ x)) +
          (Real.pi / 4 * deriv φ Real.pi -
            (-(1 / 2 * φ 0) - -(1 / (2 * Real.pi)) * ∫ x in 0..Real.pi, φ x)) := by
          rw [hibp_L1, hibp_L2, hibp_R1, hibp_R2]
    _ = φ 0 - (1 / (2 * Real.pi)) *
          ((∫ x in (-Real.pi)..0, φ x) + ∫ x in 0..Real.pi, φ x) := by ring
    _ = φ 0 - (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, φ θ := by
          rw [hsplit_rhs]

/-! ### Comparison with the N = 1 Radial Green Function and Circle Shell Theorem -/

/-- On `(0, π)`, the general `N`-sphere radial Green function specialized to `N = 1` agrees with
`circleGreen` up to an additive constant:
`G_radial(θ, 1) = G(θ) - G(π / 2)`. -/
theorem nsphereGreenRadial_one_eq_circleGreen {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 1 = circleGreen θ - circleGreen (Real.pi / 2) := by
  have hhom : greenHomIntegral θ 1 = θ - Real.pi / 2 := by
    rw [greenHomIntegral_def]
    simp only [Nat.sub_self, pow_zero, inv_one, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  have hsinpow : ∀ ϑ : ℝ, sinPowIntegral ϑ 1 = ϑ - Real.pi / 2 := by
    intro ϑ
    rw [sinPowIntegral_def]
    simp only [Nat.sub_self, pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hinhom : greenInhomIntegral θ 1 =
      (θ ^ 2 - (Real.pi / 2) ^ 2) / 2 - (Real.pi / 2) * (θ - Real.pi / 2) := by
    rw [greenInhomIntegral_def]
    have hpt : (fun ϑ : ℝ ↦ ((Real.sin ϑ) ^ (1 - 1))⁻¹ * sinPowIntegral ϑ 1) =
        fun ϑ : ℝ ↦ ϑ - Real.pi / 2 := by
      ext ϑ
      simp [hsinpow ϑ]
    have hsub : (∫ ϑ in (Real.pi / 2)..θ, ϑ - Real.pi / 2) =
        (∫ ϑ in (Real.pi / 2)..θ, ϑ) - ∫ _ϑ in (Real.pi / 2)..θ, Real.pi / 2 :=
      intervalIntegral.integral_sub (continuous_id.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
    rw [hpt, hsub, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hA1 : Metric.unitSphereArea 1 = 2 := by
    simp [Metric.unitSphereArea_def, Metric.unitBallVolume_one]
  have hA2 : Metric.unitSphereArea 2 = 2 * Real.pi := by
    simp [Metric.unitSphereArea_def, Metric.unitBallVolume_two]
  rw [nsphereGreenRadial_def, hhom, hinhom, hA1, hA2,
    circleGreen_eq_polyPos_of_nonneg hθ.1.le,
    circleGreen_eq_polyPos_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi / 2),
    circleGreenPolyPos, circleGreenPolyPos]
  field_simp [Real.pi_ne_zero]
  ring

/-- Closed-form repulsive polar force on the circle (`N = 1`):
`F(θ, 1) = 1 / 2 - θ / (2π)`. -/
theorem nsphereRepulsiveForce_one (θ : ℝ) :
    nsphereRepulsiveForce θ 1 = 1 / 2 - θ / (2 * Real.pi) := by
  have hA1 : Metric.unitSphereArea 1 = 2 := by
    simp [Metric.unitSphereArea_def, Metric.unitBallVolume_one]
  have hA2 : Metric.unitSphereArea 2 = 2 * Real.pi := by
    simp [Metric.unitSphereArea_def, Metric.unitBallVolume_two]
  rw [nsphereRepulsiveForce_def, sinPowIntegral_def]
  simp only [Nat.sub_self, pow_zero, inv_one, mul_one, intervalIntegral.integral_const,
    smul_eq_mul]
  rw [show (1 : ℕ) + 1 = 2 from rfl, hA1, hA2]
  field_simp [Real.pi_ne_zero]
  ring

/-- Potential `V_shell(θ, ϑ, Q)` of a uniform `S_0 = {+ϑ, -ϑ}` shell of total charge `Q` on `S_1`
at polar angle `θ`:
`V_shell(θ, ϑ, Q) = (Q / 2) (G(θ - ϑ) + G(wrap(θ + ϑ)))`. -/
@[expose] def circleShellPotential (θ ϑ Q : ℝ) : ℝ :=
  (Q / 2) * (circleGreen (θ - ϑ) +
    circleGreen (if θ + ϑ ≤ Real.pi then θ + ϑ else θ + ϑ - 2 * Real.pi))

/-- Definitional unfolding of `circleShellPotential`. -/
theorem circleShellPotential_def (θ ϑ Q : ℝ) :
    circleShellPotential θ ϑ Q =
      (Q / 2) * (circleGreen (θ - ϑ) +
        circleGreen (if θ + ϑ ≤ Real.pi then θ + ϑ else θ + ϑ - 2 * Real.pi)) := rfl

private lemma circleGreen_wrap_eq_polyPos {u : ℝ} (hu0 : 0 ≤ u) (hu2pi : u ≤ 2 * Real.pi) :
    circleGreen (if u ≤ Real.pi then u else u - 2 * Real.pi) = circleGreenPolyPos u := by
  split_ifs with hle
  · exact circleGreen_eq_polyPos_of_nonneg hu0
  · rw [circleGreen_eq_polyNeg_of_nonpos (by linarith), circleGreenPolyNeg, circleGreenPolyPos]
    field_simp [Real.pi_ne_zero]
    ring

/-- Derivative of the `S_1` shell potential in the northern arc `θ ∈ (0, ϑ)`:
`∂_θ V_shell(θ, ϑ, Q) = -Q (1 / 2 - (π - θ) / (2π)) = -Q F(π - θ, 1)`, matching a point charge `Q`
relocated to the opposing south Faraday pole `π`. -/
theorem hasDerivAt_circleShellPotential_of_lt {θ ϑ : ℝ} (hθ : θ ∈ Ioo 0 ϑ)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ) :
    HasDerivAt (fun t ↦ circleShellPotential t ϑ Q)
      (-Q * (1 / 2 - (Real.pi - θ) / (2 * Real.pi))) θ := by
  have hev : (fun t ↦ circleShellPotential t ϑ Q) =ᶠ[𝓝 θ]
      fun t ↦ (Q / 2) * (ϑ - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [circleShellPotential_def,
      circleGreen_eq_polyNeg_of_nonpos (by linarith [ht.2]),
      circleGreen_wrap_eq_polyPos (by linarith [ht.1, hϑ.1]) (by linarith [ht.2, hϑ.1, hϑ.2]),
      circleGreenPolyNeg, circleGreenPolyPos]
    field_simp [Real.pi_ne_zero]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ (Q / 2) * (ϑ - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi)))
      ((Q / 2) * (-(2 * θ) / (2 * Real.pi))) θ := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ϑ ^ 2) (2 * θ) θ := by
      simpa using ((hasDerivAt_id θ).fun_pow 2).add_const (ϑ ^ 2)
    have hsub : HasDerivAt (fun t : ℝ ↦ ϑ - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi))
        (-(2 * θ / (2 * Real.pi))) θ :=
      (hnum.div_const (2 * Real.pi)).const_sub ϑ
    convert hsub.const_mul (Q / 2) using 1
    ring
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [Real.pi_ne_zero]
  ring

/-- Derivative of the `S_1` shell potential in the southern arc `θ ∈ (ϑ, π)`:
`∂_θ V_shell(θ, ϑ, Q) = Q (1 / 2 - θ / (2π)) = Q F(θ, 1)`, matching a point charge `Q` relocated
to the opposing north Faraday pole `0`. -/
theorem hasDerivAt_circleShellPotential_of_gt {θ ϑ : ℝ} (hθ : θ ∈ Ioo ϑ Real.pi)
    (hϑ : ϑ ∈ Ioo 0 Real.pi) (Q : ℝ) :
    HasDerivAt (fun t ↦ circleShellPotential t ϑ Q)
      (Q * (1 / 2 - θ / (2 * Real.pi))) θ := by
  have hev : (fun t ↦ circleShellPotential t ϑ Q) =ᶠ[𝓝 θ]
      fun t ↦ (Q / 2) * (t - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi)) := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [circleShellPotential_def,
      circleGreen_eq_polyPos_of_nonneg (by linarith [ht.1]),
      circleGreen_wrap_eq_polyPos (by linarith [ht.1, hϑ.1]) (by linarith [ht.2, hϑ.2]),
      circleGreenPolyPos, circleGreenPolyPos]
    field_simp [Real.pi_ne_zero]
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ (Q / 2) * (t - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi)))
      ((Q / 2) * (1 - 2 * θ / (2 * Real.pi))) θ := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ϑ ^ 2) (2 * θ) θ := by
      simpa using ((hasDerivAt_id θ).fun_pow 2).add_const (ϑ ^ 2)
    have hsub : HasDerivAt (fun t : ℝ ↦ t - (t ^ 2 + ϑ ^ 2) / (2 * Real.pi))
        (1 - 2 * θ / (2 * Real.pi)) θ :=
      (hasDerivAt_id θ).sub (hnum.div_const (2 * Real.pi))
    exact hsub.const_mul (Q / 2)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [Real.pi_ne_zero]

/-- **New Shell Theorem on the Circle `S_1`**: for a uniform charge `Q` on
`S_0 = {+ϑ, -ϑ} ⊂ S_1` (`ϑ ∈ (0, π)`) and any test particle at `θ ∈ (0, π) \ {ϑ}`, the shell
potential derivative `∂_θ V_shell(θ, ϑ, Q)` equals `-Q F(π - θ, 1)` for `θ < ϑ` (a point charge `Q`
at the opposing south Faraday point `π`) and `Q F(θ, 1)` for `ϑ < θ` (a point charge `Q` at the
opposing north Faraday point `0`). -/
theorem new_shell_theorem_circle {θ ϑ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi)
    (hϑ : ϑ ∈ Ioo (0 : ℝ) Real.pi) (hne : θ ≠ ϑ) (Q : ℝ) :
    deriv (fun t ↦ circleShellPotential t ϑ Q) θ =
      if θ < ϑ then -Q * nsphereRepulsiveForce (Real.pi - θ) 1
      else Q * nsphereRepulsiveForce θ 1 := by
  by_cases hlt : θ < ϑ
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn,
      (hasDerivAt_circleShellPotential_of_lt ⟨hθ.1, hlt⟩ hϑ Q).deriv,
      nsphereRepulsiveForce_one (Real.pi - θ)]
  · have hgt : ϑ < θ := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
      (hasDerivAt_circleShellPotential_of_gt ⟨hgt, hθ.2⟩ hϑ Q).deriv,
      nsphereRepulsiveForce_one θ]

end Papers.arxiv_2211_08236
