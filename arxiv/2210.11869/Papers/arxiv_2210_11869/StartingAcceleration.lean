module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Alexander Gasnikov,
   and Martin Takáč, "Effects of momentum scaling for SGD", arXiv:2210.11869 (v1),
   https://arxiv.org/abs/2210.11869. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2210_11869.OneStepDescent

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Starting Cubic-Regularization Acceleration

Formalization of the starting cubic-regularization acceleration regime, step-size lower bounds,
Lyapunov decrease, $O(1 / T)$ large-gradient convergence rate for $\|\nabla f(x_t)\|_{P_t}^{* 3/2}$
($O(T^{-2/3})$ for $\|\nabla f(x_t)\|_{P_t}^*$; correcting the printed $O(1 / T^{3/2})$ slip),
monotonicity and extrema of the curvature parameter $A(\beta_t)$, and an explicit `Fin 2` witness
from Appendix A (`short_sections/additional_theory.tex`, lines 19–41) of Dmitry A. Pasechnyuk,
Alexander Gasnikov, and Martin Takáč, *"Effects of momentum scaling for SGD"*
(`arXiv:2210.11869v1`).

## Main declarations

* `accelParamA`, `accelQuadRoot`,
  `accelQuadRoot_quad_eq`, `div_four_max_le_accelQuadRoot`,
  `step_ge_scaled_div_four_max`: curvature parameter $A$, quadratic root of
  $(1 + A g) x^2 + x - 1/2 = 0$, and lower bounds on $x$ and $\eta_t$.
* `accel_sq_norm_step_lower_bounds`, `accel_velocity_lower_bounds`,
  `exists_accel_printed_velocity_counterexample`,
  `exists_accel_scaling_and_extremum_counterexample`,
  `accel_lyapunov_decrease`:
  squared-norm step lower bounds, counterexamples to the printed velocity exponent, step-size
  scaling, and extremum of $A$, and Lyapunov decrease.
* `accel_cubic_reduction_le_neg_half`,
  `scaledSgdStep_le_of_le_accelQuadRoot`,
  `accel_scaledSgdStep_decrease_small_grad`,
  `accel_scaledSgdStep_decrease_large_grad`,
  `inf_precondDualNorm_rpow_three_halves_le`,
  `inf_precondDualNorm_le_rpow_two_thirds`: one-step cubic-regularized descent in both small- and
  large-gradient regimes and $O(1 / T)$ / $O(T^{-2/3})$ large-gradient convergence bounds.
* `antitoneOn_accelParamA_Icc`, `isGreatest_accelParamA_Icc`,
  `isLeast_accelParamA_Icc`, `exists_starting_acceleration_witness`:
  monotonicity and extrema of $A(\beta_t)$ on $[0, 1]$ and `Fin 2` benchmark witness.

## Source correspondence

* `short_sections/additional_theory.tex` (lines 19–41): `accelParamA`, `accelQuadRoot`,
  `div_four_max_le_accelQuadRoot`, `accel_sq_norm_step_lower_bounds`,
  `accel_velocity_lower_bounds`, `exists_accel_scaling_and_extremum_counterexample`,
  `accel_lyapunov_decrease`, `accel_cubic_reduction_le_neg_half`,
  `scaledSgdStep_le_of_le_accelQuadRoot`, `accel_scaledSgdStep_decrease_small_grad`,
  `accel_scaledSgdStep_decrease_large_grad`,
  `inf_precondDualNorm_rpow_three_halves_le`, `inf_precondDualNorm_le_rpow_two_thirds`,
  `antitoneOn_accelParamA_Icc`, `isGreatest_accelParamA_Icc`, `isLeast_accelParamA_Icc`,
  `exists_starting_acceleration_witness`.

## Formalization notes

One group of statement discrepancies in `arXiv:2210.11869v1` is documented with verified
counterexamples and repaired theorems (see `Papers/arxiv_2210_11869/README.md`):

* **Starting-acceleration scaling, velocity exponent, rate exponent, and extremum of $A$**
  (`short_sections/additional_theory.tex`, lines 21–41): $x = \eta_t (1 + \sigma)/(1 - \beta_t
  \chi_t)$ scales line 25 by $(1 - \beta_t \chi_t)/(1 + \sigma)$ (`step_ge_scaled_div_four_max`,
  `exists_accel_scaling_and_extremum_counterexample`); line 29 holds for the squared-norm product
  $\eta_t \|g_t\|_{P_t}^{* 2}$ (`accel_sq_norm_step_lower_bounds`,
  `exists_accel_printed_velocity_counterexample`); telescoping bounds
  $\min_t \|\nabla f(x_t)\|_{P_t}^{* 3/2}$ by $O(1 / T)$ ($O(T^{-2/3})$ for
  $\|\nabla f(x_t)\|_{P_t}^*$, `inf_precondDualNorm_rpow_three_halves_le`); and $A(\beta_t)$ is
  antitone on $[0, 1]$ with maximum $\frac{M'}{3\sqrt{1 + \sigma}}$ at $\beta_t = 0$
  (`isGreatest_accelParamA_Icc`, `exists_accel_scaling_and_extremum_counterexample`).
-/

@[expose] public section

open Filter InnerProductSpace Set Topology
open scoped Matrix

namespace Papers.arxiv_2210_11869

open Optimization

/-! ### Starting Cubic-Regularization Acceleration -/

section StartingAcceleration

/-- Starting-acceleration curvature parameter
$A = \frac{M'}{3} \sqrt{\frac{1 - \beta \chi}{1 + \sigma}}$
(`short_sections/omitted_proofs.tex`, line 140; `short_sections/additional_theory.tex`, line 41). -/
noncomputable def accelParamA (M' σ β χ : ℝ) : ℝ :=
  (M' / 3) * √((1 - β * χ) / (1 + σ))

theorem accelParamA_def (M' σ β χ : ℝ) :
    accelParamA M' σ β χ = (M' / 3) * √((1 - β * χ) / (1 + σ)) := rfl

/-- Positive root $\frac{-1 + \sqrt{3 + 2 A g}}{2 (1 + A g)}$ of the starting-acceleration
quadratic equation `(1 + A g) x^2 + x - 1 / 2 = 0` (`short_sections/additional_theory.tex`,
lines 21, 23). -/
noncomputable def accelQuadRoot (A g : ℝ) : ℝ :=
  (-1 + √(3 + 2 * A * g)) / (2 * (1 + A * g))

theorem accelQuadRoot_def (A g : ℝ) :
    accelQuadRoot A g = (-1 + √(3 + 2 * A * g)) / (2 * (1 + A * g)) := rfl

/-- `accelQuadRoot A g` solves `(1 + A * g) * x ^ 2 + x - 1 / 2 = 0` when `0 ≤ A` and
`0 ≤ g` (`short_sections/additional_theory.tex`, line 23). -/
theorem accelQuadRoot_quad_eq {A g : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) :
    (1 + A * g) * accelQuadRoot A g ^ 2 + accelQuadRoot A g - 1 / 2 = 0 := by
  have hu : 0 ≤ A * g := mul_nonneg hA hg
  have hden : 2 * (1 + A * g) ≠ 0 := by positivity
  let r : ℝ := √(3 + 2 * A * g)
  have hr : r ^ 2 = 3 + 2 * A * g := Real.sq_sqrt (by linarith)
  rw [accelQuadRoot_def]
  change (1 + A * g) * ((-1 + r) / (2 * (1 + A * g))) ^ 2 +
    (-1 + r) / (2 * (1 + A * g)) - 1 / 2 = 0
  field_simp [hden]
  nlinarith [hr]

/-- **Damped-Newton lower bound on `accelQuadRoot`**
(`short_sections/additional_theory.tex`, lines 21, 25): for `0 ≤ A` and `0 ≤ g`,
`1 / (4 * max 1 √(A * g)) ≤ accelQuadRoot A g`. -/
theorem div_four_max_le_accelQuadRoot {A g : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g) :
    1 / (4 * max 1 √(A * g)) ≤ accelQuadRoot A g := by
  rw [accelQuadRoot_def, mul_assoc 2 A g]
  let u : ℝ := A * g
  have hu : 0 ≤ u := mul_nonneg hA hg
  let s : ℝ := √u
  have hs0 : 0 ≤ s := Real.sqrt_nonneg u
  have hs_sq : s ^ 2 = u := Real.sq_sqrt hu
  change 1 / (4 * max 1 s) ≤ (-1 + √(3 + 2 * u)) / (2 * (1 + u))
  rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_left hs1, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hu1 : u ≤ 1 := by nlinarith [hs_sq, hs0]
    have hsqrt_le : 3 + u ≤ 2 * √(3 + 2 * u) := by
      calc 3 + u
          = √((3 + u) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ √(4 * (3 + 2 * u)) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * √(3 + 2 * u) := by
          have hsq4 : √(4 : ℝ) = 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [Real.sqrt_mul (by norm_num), hsq4]
    linarith
  · rw [max_eq_right hs1]
    have hs_pos : 0 < s := zero_lt_one.trans_le hs1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsqrt_le : (1 + s) ^ 2 ≤ 2 * s * √(3 + 2 * u) := by
      calc (1 + s) ^ 2
          = √(((1 + s) ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √((2 * s) ^ 2 * (3 + 2 * u)) := by
          refine Real.sqrt_le_sqrt ?_
          rw [← hs_sq]
          have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs1
          have hs3 : 0 ≤ s ^ 3 * (s - 1) := mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.mpr hs1)
          nlinarith
        _ = 2 * s * √(3 + 2 * u) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    nlinarith [hs_sq]

/-- **Scaled starting-acceleration step-size lower bound**
(`short_sections/additional_theory.tex`, lines 21, 25; `short_sections/omitted_proofs.tex`,
line 140): if `x = η * (1 + σ) / (1 - β * χ) ≥ accelQuadRoot A g` with `0 ≤ A`, `0 ≤ g`, `0 ≤ σ`,
and `0 < 1 - β * χ`, then `((1 - β * χ) / (1 + σ)) * (1 / (4 * max 1 √(A * g))) ≤ η`, coinciding
with `1 / (4 * max 1 √(A * g)) ≤ η` when `(1 - β * χ) / (1 + σ) = 1`. -/
theorem step_ge_scaled_div_four_max {A g η σ β χ : ℝ}
    (hA : 0 ≤ A) (hg : 0 ≤ g) (hσ : 0 ≤ σ) (hβχ : 0 < 1 - β * χ)
    (hx : accelQuadRoot A g ≤ η * (1 + σ) / (1 - β * χ)) :
    ((1 - β * χ) / (1 + σ)) * (1 / (4 * max 1 √(A * g))) ≤ η ∧
      ((1 - β * χ) / (1 + σ) = 1 → 1 / (4 * max 1 √(A * g)) ≤ η) := by
  have h1σ : 0 < 1 + σ := by linarith
  have hlo := (div_four_max_le_accelQuadRoot hA hg).trans hx
  have hscaled : ((1 - β * χ) / (1 + σ)) * (1 / (4 * max 1 √(A * g))) ≤ η := by
    have hmul := mul_le_mul_of_nonneg_left hlo (div_nonneg hβχ.le h1σ.le)
    have hrhs : ((1 - β * χ) / (1 + σ)) * (η * (1 + σ) / (1 - β * χ)) = η := by
      field_simp [h1σ.ne', hβχ.ne']
    rwa [hrhs] at hmul
  refine ⟨hscaled, fun hunit ↦ ?_⟩
  rwa [hunit, one_mul] at hscaled

private lemma rpow_three_halves_eq_mul_sqrt {g : ℝ} (hg : 0 < g) :
    g ^ (3 / 2 : ℝ) = g * √g := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hg, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

private lemma eta_quarter_of_lt_inv {A g η : ℝ}
    (hA : 0 < A) (hη : 1 / (4 * max 1 √(A * g)) ≤ η) (hlt : g < 1 / A) :
    A * g < 1 ∧ 1 / 4 ≤ η := by
  have hAg : A * g < 1 := (lt_div_iff₀' hA).mp hlt
  have hsqrt_le : √(A * g) ≤ 1 := (Real.sqrt_le_sqrt hAg.le).trans_eq Real.sqrt_one
  exact ⟨hAg, by simpa only [max_eq_left hsqrt_le, mul_one] using hη⟩

private lemma eta_inv_sqrt_of_inv_le {A g η : ℝ}
    (hA : 0 < A) (hη : 1 / (4 * max 1 √(A * g)) ≤ η) (hge : 1 / A ≤ g) :
    0 < g ∧ 1 / (4 * (√A * √g)) ≤ η := by
  have hg_pos : 0 < g := (one_div_pos.mpr hA).trans_le hge
  have hAg : 1 ≤ A * g := (div_le_iff₀' hA).mp hge
  have hsqrt_ge : 1 ≤ √(A * g) := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt hAg)
  have hmax : max 1 √(A * g) = √A * √g :=
    (max_eq_right hsqrt_ge).trans (Real.sqrt_mul hA.le _)
  exact ⟨hg_pos, hmax ▸ hη⟩

/-- **Repaired piecewise squared-norm step lower bounds**
(`short_sections/additional_theory.tex`, lines 29–32): for `0 < A`, `0 ≤ g`, and
`1 / (4 * max 1 √(A * g)) ≤ η`, the squared-norm product `η * g ^ 2` satisfies:
* `g < 1 / A → g ^ 2 / 4 ≤ η * g ^ 2`;
* `1 / A ≤ g → g ^ (3 / 2 : ℝ) / (4 * √A) ≤ η * g ^ 2`. -/
theorem accel_sq_norm_step_lower_bounds {A g η : ℝ}
    (hA : 0 < A) (hg : 0 ≤ g) (hη : 1 / (4 * max 1 √(A * g)) ≤ η) :
    (g < 1 / A → g ^ 2 / 4 ≤ η * g ^ 2) ∧
      (1 / A ≤ g → g ^ (3 / 2 : ℝ) / (4 * √A) ≤ η * g ^ 2) := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨_, hη_quarter⟩ := eta_quarter_of_lt_inv hA hη hlt
    nlinarith [sq_nonneg g]
  · obtain ⟨hg_pos, hη_lo⟩ := eta_inv_sqrt_of_inv_le hA hη hge
    have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
    have hsqg : 0 < √g := Real.sqrt_pos.mpr hg_pos
    rw [rpow_three_halves_eq_mul_sqrt hg_pos]
    calc g * √g / (4 * √A)
        = (1 / (4 * (√A * √g))) * g ^ 2 := by
          have hg_eq : √g ^ 2 = g := Real.sq_sqrt hg
          field_simp [hsqA.ne', hsqg.ne']
          nlinarith [hg_eq]
      _ ≤ η * g ^ 2 := mul_le_mul_of_nonneg_right hη_lo (sq_nonneg g)

/-- **Piecewise linear-velocity lower bounds** (`short_sections/additional_theory.tex`,
lines 29–32): for `0 < A`, `0 ≤ g`, and `1 / (4 * max 1 √(A * g)) ≤ η`, the unsquared product
`η * g` satisfies:
* when `g < 1 / A`, `g / 4 ≤ η * g`, `A * g ^ 2 / 4 ≤ η * g`, and `(g ≤ 1 → g ^ 2 / 4 ≤ η * g)`
  (in particular when `1 ≤ A`);
* when `1 / A ≤ g`, `√g / (4 * √A) ≤ η * g` (and `g ≤ 1 → g ^ (3 / 2 : ℝ) / (4 * √A) ≤ η * g`).
-/
theorem accel_velocity_lower_bounds {A g η : ℝ}
    (hA : 0 < A) (hg : 0 ≤ g) (hη : 1 / (4 * max 1 √(A * g)) ≤ η) :
    (g < 1 / A →
      g / 4 ≤ η * g ∧
        A * g ^ 2 / 4 ≤ η * g ∧
        (g ≤ 1 → g ^ 2 / 4 ≤ η * g) ∧
        (1 ≤ A → g ^ 2 / 4 ≤ η * g)) ∧
    (1 / A ≤ g →
      √g / (4 * √A) ≤ η * g ∧
        (g ≤ 1 → g ^ (3 / 2 : ℝ) / (4 * √A) ≤ η * g)) := by
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨hAg, hη_quarter⟩ := eta_quarter_of_lt_inv hA hη hlt
    have hg4 : g / 4 ≤ η * g := by nlinarith
    have hAg2 : A * g ^ 2 / 4 ≤ η * g := by nlinarith [hAg.le]
    have hg1 : g ≤ 1 → g ^ 2 / 4 ≤ η * g := fun h1 ↦ by nlinarith
    refine ⟨hg4, hAg2, hg1, fun hA1 ↦ hg1 ?_⟩
    have hinv_le : 1 / A ≤ 1 := (div_le_one hA).mpr hA1
    linarith
  · obtain ⟨hg_pos, hη_lo⟩ := eta_inv_sqrt_of_inv_le hA hη hge
    have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
    have hsqg : 0 < √g := Real.sqrt_pos.mpr hg_pos
    have hvel : √g / (4 * √A) ≤ η * g := by
      calc √g / (4 * √A)
          = (1 / (4 * (√A * √g))) * g := by
            have hg_eq : √g ^ 2 = g := Real.sq_sqrt hg
            field_simp [hsqA.ne', hsqg.ne']
            nlinarith [hg_eq]
        _ ≤ η * g := mul_le_mul_of_nonneg_right hη_lo hg
    refine ⟨hvel, fun hg1 ↦ ?_⟩
    rw [rpow_three_halves_eq_mul_sqrt hg_pos]
    have hle_num : g * √g ≤ √g := by nlinarith
    exact (div_le_div_of_nonneg_right hle_num (by positivity)).trans hvel

/-- **Counterexamples to the unsquared left-hand side on line 29**
(`short_sections/additional_theory.tex`, lines 29–32): for `(A, g, η) = (1 / 4, 2, 1 / 4)` in the
small-gradient regime `g < 1 / A` and `(A, g, η) = (1, 4, 1 / 8)` in the large-gradient regime
`1 / A ≤ g`, `η = 1 / (4 * max 1 √(A * g))` holds while `η * g < g ^ 2 / 4` and
`η * g < g ^ (3 / 2 : ℝ) / (4 * √A)` respectively. -/
theorem exists_accel_printed_velocity_counterexample :
    (let A : ℝ := 1 / 4
      let g : ℝ := 2
      let η : ℝ := 1 / 4
      0 < A ∧ g < 1 / A ∧ 1 / (4 * max 1 √(A * g)) ≤ η ∧ η * g < g ^ 2 / 4) ∧
    (let A : ℝ := 1
      let g : ℝ := 4
      let η : ℝ := 1 / 8
      0 < A ∧ 1 / A ≤ g ∧ 1 / (4 * max 1 √(A * g)) ≤ η ∧
        η * g < g ^ (3 / 2 : ℝ) / (4 * √A)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hsq : √((1 / 4 : ℝ) * 2) ≤ 1 := by
      calc √((1 / 4 : ℝ) * 2) ≤ √1 := Real.sqrt_le_sqrt (by norm_num)
        _ = 1 := Real.sqrt_one
    rw [max_eq_left hsq]
    norm_num
  · dsimp only
    have hsq4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h4_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [rpow_three_halves_eq_mul_sqrt (by norm_num), hsq4]
      norm_num
    rw [one_mul, hsq4, h4_rpow, Real.sqrt_one]
    norm_num

/-- **Counterexamples to the unscaled step-size bound on line 25 and the minimum claim for $A$ on
line 41** (`short_sections/additional_theory.tex`, lines 25, 41):
* for `(M', σ, β, χ, g) = (3, 1, 1 / 2, 1 / 2, 0)`, setting `x = accelQuadRoot A g` and
  `η = ((1 - β * χ) / (1 + σ)) * x` satisfies `accelQuadRoot A g ≤ η * (1 + σ) / (1 - β * χ)`
  while `η < 1 / (4 * max 1 √(A * g))`, demonstrating the missing `(1 - β * χ) / (1 + σ)` factor;
* for `(M', σ, χ) = (3, 0, 1 / 2)`, `accelParamA M' σ 1 χ < accelParamA M' σ 0 χ =
  M' / (3 * √(1 + σ))`, refuting `\min_{\beta_t} A = M' / (3 \sqrt{1 + \sigma})`. -/
theorem exists_accel_scaling_and_extremum_counterexample :
    (let M' : ℝ := 3
      let σ : ℝ := 1
      let β : ℝ := 1 / 2
      let χ : ℝ := 1 / 2
      let g : ℝ := 0
      let A : ℝ := accelParamA M' σ β χ
      let x : ℝ := accelQuadRoot A g
      let η : ℝ := ((1 - β * χ) / (1 + σ)) * x
      0 < A ∧ 0 < 1 - β * χ ∧
        accelQuadRoot A g ≤ η * (1 + σ) / (1 - β * χ) ∧
        η < 1 / (4 * max 1 √(A * g))) ∧
    (let M' : ℝ := 3
      let σ : ℝ := 0
      let χ : ℝ := 1 / 2
      accelParamA M' σ 1 χ < accelParamA M' σ 0 χ ∧
        accelParamA M' σ 0 χ = M' / (3 * √(1 + σ))) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hA_pos : 0 < accelParamA 3 1 (1 / 2) (1 / 2) := by
      rw [accelParamA_def]
      refine mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hβχ : (0 : ℝ) < 1 - (1 / 2 : ℝ) * (1 / 2) := by norm_num
    have h1σ : (0 : ℝ) < 1 + (1 : ℝ) := by norm_num
    refine ⟨hA_pos, hβχ, ?_, ?_⟩
    · have hcancel :
          ((1 - (1 / 2 : ℝ) * (1 / 2)) / (1 + 1)) * accelQuadRoot (accelParamA 3 1 (1 / 2) (1 / 2))
            0 * (1 + 1) / (1 - (1 / 2 : ℝ) * (1 / 2)) =
            accelQuadRoot (accelParamA 3 1 (1 / 2) (1 / 2)) 0 := by
        field_simp [hβχ.ne', h1σ.ne']
      rw [hcancel]
    · rw [accelQuadRoot_def]
      simp only [mul_zero, add_zero, mul_one, Real.sqrt_zero]
      have hmax : max (1 : ℝ) 0 = 1 := max_eq_left zero_le_one
      rw [hmax]
      have hsq3 : √(3 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
  · dsimp only
    rw [accelParamA_def, accelParamA_def]
    refine ⟨?_, by norm_num⟩
    norm_num
    exact inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt zero_le_one]; norm_num)

/-- **Two-regime Lyapunov decrease under starting acceleration**
(`short_sections/additional_theory.tex`, lines 36–39): if
`V_next ≤ V_t - (η / 4) * (2 * grad_sq + g ^ 2)` with `0 < A`, `0 ≤ grad_sq`, `0 < g`, and
`1 / (4 * max 1 √(A * g)) ≤ η`, then:
* when `g < 1 / A`, `V_next ≤ V_t - (1 / 16) * (2 * grad_sq + g ^ 2)`;
* when `1 / A ≤ g`, `V_next ≤ V_t - (1 / (16 * √A)) * (2 * grad_sq / √g + g ^ (3 / 2 : ℝ))`. -/
theorem accel_lyapunov_decrease {V_next V_t η grad_sq g A : ℝ}
    (hA : 0 < A) (hgrad : 0 ≤ grad_sq) (hg : 0 < g)
    (hη : 1 / (4 * max 1 √(A * g)) ≤ η)
    (hV : V_next ≤ V_t - (η / 4) * (2 * grad_sq + g ^ 2)) :
    (g < 1 / A → V_next ≤ V_t - (1 / 16) * (2 * grad_sq + g ^ 2)) ∧
      (1 / A ≤ g →
        V_next ≤ V_t - (1 / (16 * √A)) * (2 * grad_sq / √g + g ^ (3 / 2 : ℝ))) := by
  have hsum_nonneg : 0 ≤ 2 * grad_sq + g ^ 2 := by positivity
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨_, hη_quarter⟩ := eta_quarter_of_lt_inv hA hη hlt
    have hdec : (1 / 16) * (2 * grad_sq + g ^ 2) ≤ (η / 4) * (2 * grad_sq + g ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum_nonneg
    linarith
  · obtain ⟨_, hη_lo⟩ := eta_inv_sqrt_of_inv_le hA hη hge
    have hsqA : 0 < √A := Real.sqrt_pos.mpr hA
    have hsqg : 0 < √g := Real.sqrt_pos.mpr hg
    have hrhs_eq : (1 / (16 * √A)) * (2 * grad_sq / √g + g ^ (3 / 2 : ℝ)) =
        (1 / (16 * (√A * √g))) * (2 * grad_sq + g ^ 2) := by
      rw [rpow_three_halves_eq_mul_sqrt hg]
      have hg_eq : √g ^ 2 = g := Real.sq_sqrt hg.le
      field_simp [hsqA.ne', hsqg.ne']
      nlinarith [hg_eq]
    rw [hrhs_eq]
    have hcoeff : 1 / (16 * (√A * √g)) ≤ η / 4 := by
      calc 1 / (16 * (√A * √g)) = (1 / (4 * (√A * √g))) / 4 := by ring
        _ ≤ η / 4 := by linarith
    have hdec : (1 / (16 * (√A * √g))) * (2 * grad_sq + g ^ 2) ≤
        (η / 4) * (2 * grad_sq + g ^ 2) :=
      mul_le_mul_of_nonneg_right hcoeff hsum_nonneg
    linarith

/-- **Starting-acceleration gradient-norm threshold equivalence**
(`short_sections/additional_theory.tex`, line 41): for `0 < M'`, `0 ≤ σ`, and `0 < 1 - β * χ`,
`1 / accelParamA M' σ β χ ≤ g ↔ (3 / M') * √((1 + σ) / (1 - β * χ)) ≤ g`. -/
theorem one_div_accelParamA_le_iff {M' σ β χ g : ℝ}
    (hM' : 0 < M') (hσ : 0 ≤ σ) (hβχ : 0 < 1 - β * χ) :
    1 / accelParamA M' σ β χ ≤ g ↔ (3 / M') * √((1 + σ) / (1 - β * χ)) ≤ g := by
  have h1σ : 0 < 1 + σ := by linarith
  have hrecip : 1 / accelParamA M' σ β χ = (3 / M') * √((1 + σ) / (1 - β * χ)) := by
    rw [accelParamA_def, Real.sqrt_div hβχ.le, Real.sqrt_div h1σ.le]
    have hsq1 : √(1 - β * χ) ≠ 0 := (Real.sqrt_pos.mpr hβχ).ne'
    have hsq2 : √(1 + σ) ≠ 0 := (Real.sqrt_pos.mpr h1σ).ne'
    field_simp [hM'.ne', hsq1, hsq2]
  rw [hrecip]

/-- Value of `accelParamA` at `β = 0`:
`accelParamA M' σ 0 χ = M' / (3 * √(1 + σ))` (`short_sections/additional_theory.tex`, line 41). -/
@[simp, grind =]
theorem accelParamA_zero_beta (M' σ χ : ℝ) :
    accelParamA M' σ 0 χ = M' / (3 * √(1 + σ)) := by
  rw [accelParamA_def, zero_mul, sub_zero, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring

/-- Value of `accelParamA` at `β = 1`:
`accelParamA M' σ 1 χ = (M' / 3) * √((1 - χ) / (1 + σ))`. -/
@[simp, grind =]
theorem accelParamA_one_beta (M' σ χ : ℝ) :
    accelParamA M' σ 1 χ = (M' / 3) * √((1 - χ) / (1 + σ)) := by simp [accelParamA_def]

/-- **Antitonicity of `accelParamA` on `[0, 1]`**
(`short_sections/additional_theory.tex`, line 41): for `0 ≤ M'`, `0 ≤ σ`, and `0 ≤ χ`,
`β ↦ accelParamA M' σ β χ` is antitone on `[0, 1]`. -/
theorem antitoneOn_accelParamA_Icc {M' σ χ : ℝ} (hM' : 0 ≤ M') (hσ : 0 ≤ σ) (hχ : 0 ≤ χ) :
    AntitoneOn (fun β ↦ accelParamA M' σ β χ) (Set.Icc 0 1) := by
  refine Antitone.antitoneOn (fun β₁ β₂ hle ↦ ?_) _
  rw [accelParamA_def, accelParamA_def]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith) (by linarith))) (by positivity)

/-- **Strict antitonicity of `accelParamA` on `[0, 1]`**: when `0 < M'`, `0 ≤ σ`, and
`0 < χ ≤ 1`, `β ↦ accelParamA M' σ β χ` is strictly decreasing on `[0, 1]`. -/
theorem strictAntiOn_accelParamA_Icc {M' σ χ : ℝ}
    (hM' : 0 < M') (hσ : 0 ≤ σ) (hχ0 : 0 < χ) (hχ1 : χ ≤ 1) :
    StrictAntiOn (fun β ↦ accelParamA M' σ β χ) (Set.Icc 0 1) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt; dsimp only; rw [accelParamA_def, accelParamA_def]
  have h1σ : 0 < 1 + σ := by linarith
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt
    (div_nonneg (by nlinarith [hβ₁.1, hβ₂.2]) h1σ.le) ?_) (by positivity)
  exact div_lt_div_of_pos_right (by nlinarith) h1σ

/-- **Maximum of `accelParamA` on `[0, 1]`**
(`short_sections/additional_theory.tex`, line 41): for `0 ≤ M'`, `0 ≤ σ`, and `0 ≤ χ`, the
maximum of `β ↦ accelParamA M' σ β χ` on `[0, 1]` is `M' / (3 * √(1 + σ))`, attained at `β = 0`. -/
theorem isGreatest_accelParamA_Icc {M' σ χ : ℝ} (hM' : 0 ≤ M') (hσ : 0 ≤ σ) (hχ : 0 ≤ χ) :
    IsGreatest ((fun β ↦ accelParamA M' σ β χ) '' Set.Icc 0 1) (M' / (3 * √(1 + σ))) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨⟨0, h0_mem, accelParamA_zero_beta M' σ χ⟩, fun _ ⟨β, hβ, h⟩ ↦ ?_⟩
  rw [← h, ← accelParamA_zero_beta M' σ χ]
  exact antitoneOn_accelParamA_Icc hM' hσ hχ h0_mem hβ hβ.1

/-- **Minimum of `accelParamA` on `[0, 1]`**: for `0 ≤ M'`, `0 ≤ σ`, and `0 ≤ χ`, the
minimum of `β ↦ accelParamA M' σ β χ` on `[0, 1]` is `(M' / 3) * √((1 - χ) / (1 + σ))`, attained
at `β = 1`. -/
theorem isLeast_accelParamA_Icc {M' σ χ : ℝ} (hM' : 0 ≤ M') (hσ : 0 ≤ σ) (hχ : 0 ≤ χ) :
    IsLeast ((fun β ↦ accelParamA M' σ β χ) '' Set.Icc 0 1)
      ((M' / 3) * √((1 - χ) / (1 + σ))) := by
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨⟨1, h1_mem, accelParamA_one_beta M' σ χ⟩, fun _ ⟨β, hβ, h⟩ ↦ ?_⟩
  rw [← h, ← accelParamA_one_beta M' σ χ]; exact antitoneOn_accelParamA_Icc hM' hσ hχ hβ h1_mem hβ.2

/-- **Starting-acceleration cubic-reduction bound** (`short_sections/additional_theory.tex`,
lines 21–23): for `0 ≤ A`, `0 ≤ g`, and `0 ≤ x ≤ accelQuadRoot A g`,
`(1 + A * g) * x ^ 2 + x - 1 ≤ -(1 / 2)`. -/
theorem accel_cubic_reduction_le_neg_half {A g x : ℝ}
    (hA : 0 ≤ A) (hg : 0 ≤ g) (hx0 : 0 ≤ x) (hx_hi : x ≤ accelQuadRoot A g) :
    (1 + A * g) * x ^ 2 + x - 1 ≤ -(1 / 2) := by
  have hmono : (1 + A * g) * x ^ 2 + x ≤
      (1 + A * g) * accelQuadRoot A g ^ 2 + accelQuadRoot A g :=
    add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx_hi 2)
      (by linarith [mul_nonneg hA hg])) hx_hi
  linarith [accelQuadRoot_quad_eq hA hg]

/-- **Exact-gradient one-step decrease below `accelQuadRoot`**
(`short_sections/additional_theory.tex`, lines 21–23, 35–39): under the Descent Lemma hypotheses
with `0 ≤ η_t ≤ ((1 - β_t * χ_t) / (1 + σ)) * accelQuadRoot A_t g_t`,
`f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤ f x_t - (η_t / 4) * (2 * g_t ^ 2 + g_t ^ 2)`. -/
theorem scaledSgdStep_le_of_le_accelQuadRoot {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 ≤ M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) (hσ : 0 ≤ σ) (hη0 : 0 ≤ η_t)
    {x_t : EuclideanSpace ℝ (Fin n)}
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag))
    (hη_hi :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      η_t ≤ ((1 - β_t * χ_t) / (1 + σ)) *
        accelQuadRoot (accelParamA M' σ β_t χ_t) (precondDualNorm P_t (gradient f x_t))) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t
    f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
      f x_t - (η_t / 4) * (2 * precondDualNorm P_t (gradient f x_t) ^ 2 +
        precondDualNorm P_t (gradient f x_t) ^ 2) := by
  dsimp only at hη_hi ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  let A_t := accelParamA M' σ β_t χ_t; let g_t := precondDualNorm P_t (gradient f x_t)
  have h1σ : 0 < 1 + σ := by linarith
  have hchi_lt : χ_t < 1 := precondChi_lt_one
    (fun i ↦ by dsimp only [P_prev]; rw [Matrix.diagonal_apply_eq]; exact hp i)
    (fun i ↦ by dsimp only [d_t]; rw [Matrix.diagonal_apply_eq]; exact hd i)
  have hr1 : β_t * χ_t < 1 := by nlinarith [precondChi_nonneg P_prev d_t]
  have h1r : 0 < 1 - β_t * χ_t := sub_pos.mpr hr1
  let c : ℝ := (1 + σ) / (1 - β_t * χ_t); have hc : 0 < c := div_pos h1σ h1r
  have hsh := scaledSgdStep_le_sharp_descent hcd hcub hM' hp hd hβ0 hβ1 h1σ.le hη0
    (gradient f x_t) hH_d
  dsimp only at hsh
  rw [sub_self, precondDualNorm_zero, zero_pow (by omega), mul_zero, add_zero] at hsh
  have hc_cub : A_t * c ^ 2 = (M' / 3) * c ^ (3 / 2 : ℝ) := by
    dsimp only [A_t]
    rw [accelParamA_def, show (1 - β_t * χ_t) / (1 + σ) = c⁻¹ from (inv_div _ _).symm,
      Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hc.le, mul_assoc, ← Real.rpow_natCast c 2,
      ← Real.rpow_add hc]; norm_num
  have hA0 : 0 ≤ A_t := by
    dsimp only [A_t]; rw [accelParamA_def]; exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hxs_hi : η_t * c ≤ accelQuadRoot A_t g_t := by
    have hm := mul_le_mul_of_nonneg_right hη_hi hc.le
    have hrhs : ((1 - β_t * χ_t) / (1 + σ)) * accelQuadRoot A_t g_t * c =
        accelQuadRoot A_t g_t := by dsimp only [c]; field_simp [h1r.ne', h1σ.ne']
    rwa [hrhs] at hm
  have hred := accel_cubic_reduction_le_neg_half hA0 (precondDualNorm_nonneg _ _)
    (mul_nonneg hη0 hc.le) hxs_hi
  have hmul : (η_t / 2) * ((1 + A_t * g_t) * (η_t * c) ^ 2 + η_t * c - 1) * g_t ^ 2 ≤
      -(η_t / 4) * g_t ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hred (by positivity : 0 ≤ η_t / 2)) (sq_nonneg g_t)
    linarith
  have hcx : η_t * (1 + σ) / (1 - β_t * χ_t) = η_t * c := by dsimp only [c]; ring
  have hid : (η_t / 2) * ((1 + A_t * g_t) * (η_t * c) ^ 2 + η_t * c - 1) * g_t ^ 2 -
      ((η_t / 2) * (η_t * c - 1) * g_t ^ 2 + (η_t ^ 3 / 2) * (A_t * c ^ 2) * g_t ^ 3) =
      (η_t / 2) * (η_t * c) ^ 2 * g_t ^ 2 := by ring
  have hcub_eq : (η_t ^ 3 / 2) * ((M' / 3) * c ^ (3 / 2 : ℝ)) * g_t ^ 3 =
      (M' * η_t ^ 3 / 6) * c ^ (3 / 2 : ℝ) * g_t ^ 3 := by ring
  have hex : 0 ≤ (η_t / 2) * (η_t * (1 + σ) / (1 - β_t * χ_t)) ^ 2 * g_t ^ 2 := by positivity
  rw [hc_cub, hcub_eq, ← hcx] at hid; rw [← hcx] at hmul
  dsimp only [P_prev, d_t, P_t, χ_t, c, g_t] at hsh hid hmul hex ⊢; linarith

/-- **One-step starting-acceleration decrease in the small-gradient regime**
(`short_sections/additional_theory.tex`, line 37): under the Descent Lemma hypotheses with
`0 < M'`, `g_t < 1 / A_t`, and `η_t` in the starting-acceleration step-size window,
`f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
  f x_t - (3 / 16) * ((1 - β_t * χ_t) / (1 + σ)) * g_t ^ 2`. -/
theorem accel_scaledSgdStep_decrease_small_grad {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 < M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) (hσ : 0 ≤ σ) {x_t : EuclideanSpace ℝ (Fin n)}
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag))
    (hsmall :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      precondDualNorm (momentumPrecondStep β_t P_prev d_t) (gradient f x_t) <
        1 / accelParamA M' σ β_t (precondChi P_prev d_t))
    (hη_lo :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      ((1 - β_t * χ_t) / (1 + σ)) *
        (1 / (4 * max 1 √(accelParamA M' σ β_t χ_t * precondDualNorm P_t (gradient f x_t)))) ≤ η_t)
    (hη_hi :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      η_t ≤ ((1 - β_t * χ_t) / (1 + σ)) *
        accelQuadRoot (accelParamA M' σ β_t χ_t) (precondDualNorm P_t (gradient f x_t))) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
    f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
      f x_t - (3 / 16) * ((1 - β_t * χ_t) / (1 + σ)) *
        precondDualNorm P_t (gradient f x_t) ^ 2 := by
  dsimp only at hsmall hη_lo hη_hi ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  let A_t := accelParamA M' σ β_t χ_t; let g_t := precondDualNorm P_t (gradient f x_t)
  let r_t := (1 - β_t * χ_t) / (1 + σ)
  have hchi_lt : χ_t < 1 := precondChi_lt_one
    (fun i ↦ by dsimp only [P_prev]; rw [Matrix.diagonal_apply_eq]; exact hp i)
    (fun i ↦ by dsimp only [d_t]; rw [Matrix.diagonal_apply_eq]; exact hd i)
  have hr_pos : 0 < r_t :=
    div_pos (sub_pos.mpr (by nlinarith [precondChi_nonneg P_prev d_t])) (by linarith)
  have hA_pos : 0 < A_t := by
    dsimp only [A_t]; rw [accelParamA_def]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hr_pos)
  have hη0 : 0 ≤ η_t :=
    (mul_pos hr_pos (one_div_pos.mpr (mul_pos (by norm_num) (lt_max_of_lt_left one_pos)))).le.trans
      hη_lo
  have hstep := scaledSgdStep_le_of_le_accelQuadRoot hcd hcub hM'.le hp hd hβ0 hβ1 hσ hη0 hH_d hη_hi
  dsimp only at hstep
  obtain ⟨_, hηu_lo⟩ := eta_quarter_of_lt_inv hA_pos ((le_div_iff₀' hr_pos).mpr hη_lo) hsmall
  have hη_quarter : r_t / 4 ≤ η_t := by
    simpa only [mul_one_div, mul_div_cancel₀ _ hr_pos.ne'] using
      mul_le_mul_of_nonneg_left hηu_lo hr_pos.le
  have hdec : (3 / 16) * r_t * g_t ^ 2 ≤ (η_t / 4) * (2 * g_t ^ 2 + g_t ^ 2) := by
    nlinarith [sq_nonneg g_t]
  dsimp only [P_prev, d_t, P_t, χ_t, A_t, g_t, r_t] at hstep hdec ⊢; linarith

/-- **One-step starting-acceleration decrease for `scaledSgdStep`**
(`short_sections/additional_theory.tex`, line 38): under the Descent Lemma hypotheses with `0 < M'`,
`1 / A_t ≤ g_t`, and `η_t` in the starting-acceleration step-size window,
`f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
  f x_t - (3 / 16) * (((1 - β_t * χ_t) / (1 + σ)) / √A_t) * g_t ^ (3 / 2 : ℝ)`. -/
theorem accel_scaledSgdStep_decrease_large_grad {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 < M')
    {p_prev d_diag : Fin n → ℝ} (hp : ∀ i, 0 < p_prev i) (hd : ∀ i, 0 < d_diag i)
    {β_t σ η_t : ℝ} (hβ0 : 0 ≤ β_t) (hβ1 : β_t ≤ 1) (hσ : 0 ≤ σ) {x_t : EuclideanSpace ℝ (Fin n)}
    (hH_d : LoewnerLE (hessianMatrix f x_t) ((1 + σ) • Matrix.diagonal d_diag))
    (hlarge :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      1 / accelParamA M' σ β_t (precondChi P_prev d_t) ≤
        precondDualNorm (momentumPrecondStep β_t P_prev d_t) (gradient f x_t))
    (hη_lo :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      ((1 - β_t * χ_t) / (1 + σ)) *
        (1 / (4 * max 1 √(accelParamA M' σ β_t χ_t * precondDualNorm P_t (gradient f x_t)))) ≤ η_t)
    (hη_hi :
      let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
      let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
      η_t ≤ ((1 - β_t * χ_t) / (1 + σ)) *
        accelQuadRoot (accelParamA M' σ β_t χ_t) (precondDualNorm P_t (gradient f x_t))) :
    let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
    let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
    f (scaledSgdStep x_t η_t P_t (gradient f x_t)) ≤
      f x_t - (3 / 16) * (((1 - β_t * χ_t) / (1 + σ)) / √(accelParamA M' σ β_t χ_t)) *
        precondDualNorm P_t (gradient f x_t) ^ (3 / 2 : ℝ) := by
  dsimp only at hlarge hη_lo hη_hi ⊢
  let P_prev := Matrix.diagonal p_prev; let d_t := Matrix.diagonal d_diag
  let P_t := momentumPrecondStep β_t P_prev d_t; let χ_t := precondChi P_prev d_t
  let A_t := accelParamA M' σ β_t χ_t; let g_t := precondDualNorm P_t (gradient f x_t)
  let r_t := (1 - β_t * χ_t) / (1 + σ)
  have hchi_lt : χ_t < 1 := precondChi_lt_one
    (fun i ↦ by dsimp only [P_prev]; rw [Matrix.diagonal_apply_eq]; exact hp i)
    (fun i ↦ by dsimp only [d_t]; rw [Matrix.diagonal_apply_eq]; exact hd i)
  have hr_pos : 0 < r_t :=
    div_pos (sub_pos.mpr (by nlinarith [precondChi_nonneg P_prev d_t])) (by linarith)
  have hA_pos : 0 < A_t := by
    dsimp only [A_t]; rw [accelParamA_def]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hr_pos)
  have hη0 : 0 ≤ η_t :=
    (mul_pos hr_pos (one_div_pos.mpr (mul_pos (by norm_num) (lt_max_of_lt_left one_pos)))).le.trans
      hη_lo
  have hstep := scaledSgdStep_le_of_le_accelQuadRoot hcd hcub hM'.le hp hd hβ0 hβ1 hσ hη0 hH_d hη_hi
  dsimp only at hstep
  obtain ⟨hg_pos, hηu_lo⟩ := eta_inv_sqrt_of_inv_le hA_pos ((le_div_iff₀' hr_pos).mpr hη_lo) hlarge
  have hsqA : 0 < √A_t := Real.sqrt_pos.mpr hA_pos; have hsqg : 0 < √g_t := Real.sqrt_pos.mpr hg_pos
  have hη_sqrt : r_t / (4 * (√A_t * √g_t)) ≤ η_t := by
    simpa only [mul_one_div, mul_div_cancel₀ _ hr_pos.ne'] using
      mul_le_mul_of_nonneg_left hηu_lo hr_pos.le
  have heq : (3 / 16) * (r_t / √A_t) * g_t ^ (3 / 2 : ℝ) =
      ((r_t / (4 * (√A_t * √g_t))) / 4) * (2 * g_t ^ 2 + g_t ^ 2) := by
    rw [rpow_three_halves_eq_mul_sqrt hg_pos]
    field_simp [hsqA.ne', hsqg.ne']; nlinarith [Real.sq_sqrt hg_pos.le]
  have hdec : (3 / 16) * (r_t / √A_t) * g_t ^ (3 / 2 : ℝ) ≤ (η_t / 4) * (2 * g_t ^ 2 + g_t ^ 2) :=
    heq ▸ mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  dsimp only [P_prev, d_t, P_t, χ_t, A_t, g_t, r_t] at hstep hdec ⊢; linarith

/-- **Large-gradient starting-acceleration telescoping rate**
(`short_sections/additional_theory.tex`, line 41): along a `T`-step `scaledSgdStep` trajectory
(`T ≠ 0`) under the Descent Lemma hypotheses with `0 < M'`, `0 ≤ β t ≤ β_max < 1`, `∀ y, f x_star ≤
f y`, `1 / A_t ≤ ‖∇f(x_t)‖_{P_t}^*`, and `η t` in the starting-acceleration step-size window, for
`A_max := M' / (3 * √(1 + σ))`, `min_{t < T} ‖∇f(x_t)‖_{P_t}^{* 3/2} ≤
  (16 * √A_max / 3) * ((1 + σ) / (1 - β_max)) * ((f (x 0) - f x_star) / T)`. -/
theorem inf_precondDualNorm_rpow_three_halves_le {n T : ℕ} [NeZero n] [NeZero T]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' σ β_max : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 < M') (hσ : 0 ≤ σ) (hβ_max : β_max < 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ y, f x_star ≤ f y) {p_prev d_diag : ℕ → Fin n → ℝ} {β η : ℕ → ℝ}
    (hp : ∀ t < T, ∀ i, 0 < p_prev t i) (hd : ∀ t < T, ∀ i, 0 < d_diag t i)
    (hβ : ∀ t < T, 0 ≤ β t ∧ β t ≤ β_max)
    (hH_d : ∀ t < T, LoewnerLE (hessianMatrix f (x t)) ((1 + σ) • Matrix.diagonal
      (d_diag t)))
    (hlarge : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      1 / accelParamA M' σ (β t) (precondChi P_prev d_t) ≤
        precondDualNorm (momentumPrecondStep (β t) P_prev d_t) (gradient f (x t)))
    (hη : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      let P_t := momentumPrecondStep (β t) P_prev d_t; let χ_t := precondChi P_prev d_t
      let A_t := accelParamA M' σ (β t) χ_t; let g_t := precondDualNorm P_t (gradient f (x t))
      ((1 - β t * χ_t) / (1 + σ)) * (1 / (4 * max 1 √(A_t * g_t))) ≤ η t ∧
        η t ≤ ((1 - β t * χ_t) / (1 + σ)) * accelQuadRoot A_t g_t)
    (htraj : ∀ t < T, x (t + 1) = scaledSgdStep (x t) (η t)
      (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)))
      (gradient f (x t))) :
    let P := fun t ↦
      momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
    let A_max := M' / (3 * √(1 + σ))
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ)) ≤
        (16 * √A_max / 3) * ((1 + σ) / (1 - β_max)) * ((f (x 0) - f x_star) / (T : ℝ)) := by
  dsimp only; let P := fun t ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
  let A_max : ℝ := M' / (3 * √(1 + σ))
  have h1σ : 0 < 1 + σ := by linarith
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_max
  have hsqA_max : 0 < √A_max :=
    Real.sqrt_pos.mpr (div_pos hM' (mul_pos (by norm_num) (Real.sqrt_pos.mpr h1σ)))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (NeZero.pos T)
  let c : ℝ := (3 / 16) * (((1 - β_max) / (1 + σ)) / √A_max)
  have hc_pos : 0 < c := by positivity
  have hone_step : ∀ t ∈ Finset.range T,
      c * precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ) ≤ f (x t) - f (x (t + 1)) := by
    intro t ht; have ht_lt : t < T := Finset.mem_range.mp ht
    have hβt1 : β t ≤ 1 := (hβ t ht_lt).2.trans hβ_max.le
    have hdec := accel_scaledSgdStep_decrease_large_grad hcd hcub hM' (hp t ht_lt) (hd t ht_lt)
      (hβ t ht_lt).1 hβt1 hσ (hH_d t ht_lt) (hlarge t ht_lt) (hη t ht_lt).1 (hη t ht_lt).2
    dsimp only at hdec; rw [← htraj t ht_lt] at hdec
    let χ_t := precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
    let A_t := accelParamA M' σ (β t) χ_t
    have hchi_lt : χ_t < 1 := precondChi_lt_one
      (fun i ↦ (Matrix.diagonal_apply_eq (p_prev t) i).symm ▸ hp t ht_lt i)
      (fun i ↦ (Matrix.diagonal_apply_eq (d_diag t) i).symm ▸ hd t ht_lt i)
    have hr_ge : (1 - β_max) / (1 + σ) ≤ (1 - β t * χ_t) / (1 + σ) :=
      div_le_div_of_nonneg_right (by nlinarith [(hβ t ht_lt).1, (hβ t ht_lt).2, hchi_lt.le]) h1σ.le
    have hAt_pos : 0 < A_t := by
      dsimp only [A_t]; rw [accelParamA_def]
      exact mul_pos (by positivity) (Real.sqrt_pos.mpr ((div_pos h1β h1σ).trans_le hr_ge))
    have hAt_le : A_t ≤ A_max := (isGreatest_accelParamA_Icc hM'.le hσ
      (precondChi_nonneg _ _)).2 ⟨β t, ⟨(hβ t ht_lt).1, hβt1⟩, rfl⟩
    have hc_le : c ≤ (3 / 16) * (((1 - β t * χ_t) / (1 + σ)) / √A_t) :=
      mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (div_pos h1β h1σ).le
        (Real.sqrt_pos.mpr hAt_pos) (Real.sqrt_le_sqrt hAt_le)).trans
        (div_le_div_of_nonneg_right hr_ge (Real.sqrt_nonneg _))) (by norm_num)
    have hm := mul_le_mul_of_nonneg_right hc_le
      (Real.rpow_nonneg (precondDualNorm_nonneg (P t) (gradient f (x t))) (3 / 2 : ℝ))
    dsimp only [P, χ_t, A_t] at hdec hm ⊢; linarith
  have hsum_le : ∑ t ∈ Finset.range T,
      c * precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ) ≤ f (x 0) - f x_star := by
    linarith [Finset.sum_range_sub' (fun t ↦ f (x t)) T, Finset.sum_le_sum hone_step, hx_star (x T)]
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ))
  have hsum_fin := Fin.sum_univ_eq_sum_range
    (fun t ↦ c * precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ)) T
  have hm_sum : (T : ℝ) * (c * m) ≤
      ∑ t : Fin T, c * precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ) := by
    have hle_each : ∀ t ∈ (Finset.univ : Finset (Fin T)),
        c * m ≤ c * precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ) := fun t _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le
        (fun s : Fin T ↦ precondDualNorm (P s) (gradient f (x s)) ^ (3 / 2 : ℝ))
        (Finset.mem_univ t)) hc_pos.le
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum hle_each
  have hm_div : m ≤ (f (x 0) - f x_star) / ((T : ℝ) * c) :=
    (le_div_iff₀' (mul_pos hT_pos hc_pos)).mpr (by linarith [hsum_fin])
  change m ≤ (16 * √A_max / 3) * ((1 + σ) / (1 - β_max)) * ((f (x 0) - f x_star) / (T : ℝ))
  refine hm_div.trans_eq ?_
  dsimp only [c]; field_simp [hT_pos.ne', hsqA_max.ne', h1σ.ne', h1β.ne']

/-- **$O(T^{-2/3})$ preconditioned gradient-norm bound in the starting regime**
(`short_sections/additional_theory.tex`, line 41): under the hypotheses of
`inf_precondDualNorm_rpow_three_halves_le`, setting `A_max := M' / (3 * √(1 + σ))`,
`min_{t < T} ‖∇f(x_t)‖_{P_t}^* ≤
  (((16 * √A_max / 3) * ((1 + σ) / (1 - β_max))) * (f (x 0) - f x_star)) ^ (2 / 3) /
    T ^ (2 / 3)`. -/
theorem inf_precondDualNorm_le_rpow_two_thirds {n T : ℕ} [NeZero n] [NeZero T]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcd : ContDiff ℝ 2 f) {M' σ β_max : ℝ}
    (hcub : IsLocalHessianCubicBounded f M') (hM' : 0 < M') (hσ : 0 ≤ σ) (hβ_max : β_max < 1)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {x_star : EuclideanSpace ℝ (Fin n)}
    (hx_star : ∀ y, f x_star ≤ f y) {p_prev d_diag : ℕ → Fin n → ℝ} {β η : ℕ → ℝ}
    (hp : ∀ t < T, ∀ i, 0 < p_prev t i) (hd : ∀ t < T, ∀ i, 0 < d_diag t i)
    (hβ : ∀ t < T, 0 ≤ β t ∧ β t ≤ β_max)
    (hH_d : ∀ t < T, LoewnerLE (hessianMatrix f (x t)) ((1 + σ) • Matrix.diagonal
      (d_diag t)))
    (hlarge : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      1 / accelParamA M' σ (β t) (precondChi P_prev d_t) ≤
        precondDualNorm (momentumPrecondStep (β t) P_prev d_t) (gradient f (x t)))
    (hη : ∀ t < T,
      let P_prev := Matrix.diagonal (p_prev t); let d_t := Matrix.diagonal (d_diag t)
      let P_t := momentumPrecondStep (β t) P_prev d_t; let χ_t := precondChi P_prev d_t
      let A_t := accelParamA M' σ (β t) χ_t; let g_t := precondDualNorm P_t (gradient f (x t))
      ((1 - β t * χ_t) / (1 + σ)) * (1 / (4 * max 1 √(A_t * g_t))) ≤ η t ∧
        η t ≤ ((1 - β t * χ_t) / (1 + σ)) * accelQuadRoot A_t g_t)
    (htraj : ∀ t < T, x (t + 1) = scaledSgdStep (x t) (η t)
      (momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)))
      (gradient f (x t))) :
    let P := fun t ↦
      momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
    let A_max := M' / (3 * √(1 + σ))
    Finset.univ.inf' Finset.univ_nonempty
      (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t))) ≤
        (((16 * √A_max / 3) * ((1 + σ) / (1 - β_max))) * (f (x 0) - f x_star)) ^ (2 / 3 : ℝ) /
          (T : ℝ) ^ (2 / 3 : ℝ) := by
  dsimp only; let P := fun t ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
  let C : ℝ := (16 * √(M' / (3 * √(1 + σ))) / 3) * ((1 + σ) / (1 - β_max))
  have h1σ : 0 < 1 + σ := by linarith
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_max
  have h32 := inf_precondDualNorm_rpow_three_halves_le hcd hcub hM' hσ hβ_max hx_star hp hd hβ hH_d
    hlarge hη htraj
  dsimp only at h32
  obtain ⟨t₀, _, ht₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ))
  let g₀ := precondDualNorm (P t₀) (gradient f (x t₀))
  have hg₀_nonneg : 0 ≤ g₀ := precondDualNorm_nonneg _ _
  have hg₀_le : g₀ ≤ (C * ((f (x 0) - f x_star) / (T : ℝ))) ^ (2 / 3 : ℝ) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hg₀_nonneg _) (ht₀ ▸ h32)
      (by norm_num : (0 : ℝ) ≤ 2 / 3)
    rwa [← Real.rpow_mul hg₀_nonneg, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
      Real.rpow_one] at hpow
  calc Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin T ↦ precondDualNorm (P t) (gradient f (x t)))
      ≤ (C * ((f (x 0) - f x_star) / (T : ℝ))) ^ (2 / 3 : ℝ) :=
        (Finset.inf'_le _ (Finset.mem_univ t₀)).trans hg₀_le
    _ = (C * (f (x 0) - f x_star)) ^ (2 / 3 : ℝ) / (T : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← mul_div_assoc C]
        exact Real.div_rpow (mul_nonneg (by positivity) (sub_nonneg.mpr (hx_star (x 0))))
          (Nat.cast_nonneg T) _

private lemma planar_aniso_quad_derivs (a : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (a / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
    ContDiff ℝ ⊤ f ∧
      (∀ x, gradient f x = (a * x.ofLp 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * x.ofLp 1) • EuclideanSpace.single 1 (1 : ℝ)) ∧
      (∀ x, hessianMatrix f x = Matrix.diagonal ![a, 2]) := by
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 (1 : ℝ))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (a / 2) * (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2
  have hf_eq : f = fun x ↦ (a / 2) * (c₀ x) ^ 2 + (c₁ x) ^ 2 := by
    ext x; simp [f, c₀, c₁, EuclideanSpace.inner_single_left]
  let L₂ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (a • c₀).smulRight c₀ + ((2 : ℝ) • c₁).smulRight c₁
  have hsq : ∀ (c : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      HasFDerivAt (fun y ↦ c y * c y) ((2 * c x) • c) x := fun c x ↦ by
    have hd := (isBoundedBilinearMap_mul.hasFDerivAt (c x, c x)).comp x
      (c.hasFDerivAt.prodMk c.hasFDerivAt)
    exact hd.congr_fderiv (by ext v; change c x * c v + c v * c x = (2 * c x) * c v; ring)
  have hf1 : ∀ x, HasFDerivAt f (L₂ x) x := fun x ↦ by
    have hf_alt : f = fun y ↦ (a / 2) • (c₀ y * c₀ y) + c₁ y * c₁ y := by
      rw [hf_eq]; ext y; simp only [sq, smul_eq_mul]
    rw [hf_alt]
    exact (((hsq c₀ x).fun_const_smul (a / 2)).add (hsq c₁ x)).congr_fderiv
      (by ext v; change (a / 2) * ((2 * c₀ x) * c₀ v) + (2 * c₁ x) * c₁ v =
        (a * c₀ x) * c₀ v + (2 * c₁ x) * c₁ v; ring)
  have hfderiv_eq : fderiv ℝ f = ⇑L₂ := funext fun x ↦ (hf1 x).fderiv
  refine ⟨by change ContDiff ℝ ⊤ f; rw [hf_eq]
             exact (contDiff_const.mul (c₀.contDiff.pow 2)).add (c₁.contDiff.pow 2),
    fun x ↦ ?_, fun x ↦ ?_⟩
  · apply (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
    rw [toDual_gradient, (hf1 x).fderiv]; ext v; simp [L₂, c₀, c₁, EuclideanSpace.inner_single_left]
  · have hfd2 : HasFDerivAt (fderiv ℝ f) L₂ x := hfderiv_eq ▸ L₂.hasFDerivAt
    ext i j; rw [hessianMatrix_apply, iteratedFDeriv_two_apply, hfd2.fderiv]
    fin_cases i <;> fin_cases j <;> simp [L₂, c₀, c₁, EuclideanSpace.inner_single_left]

/-- **Non-vacuity witness for starting acceleration on `EuclideanSpace ℝ (Fin 2)`**: an explicit
anisotropic smooth objective `f`, momentum preconditioner trajectory `P` with `χ_t ∈ (0, 1)`, and
multi-step `scaledSgdStep` sequence in the large-gradient regime `1 / A_t ≤ ‖∇f(x_t)‖_{P_t}^*`
instantiating `inf_precondDualNorm_rpow_three_halves_le`. -/
theorem exists_starting_acceleration_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (p_prev d_diag : ℕ → Fin 2 → ℝ) (β η : ℕ → ℝ),
      let P := fun t ↦
        momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
      let A_max : ℝ := 6 / (3 * √(1 + (0 : ℝ)))
      ContDiff ℝ ⊤ f ∧ IsLocalHessianCubicBounded f 6 ∧
      (∀ y, f 0 ≤ f y ∧ hessianDiag f y 0 0 ≠ hessianDiag f y 1 1) ∧
      (∀ t < 2, Matrix.diagonal (p_prev (t + 1)) = P t ∧
        precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)) ∈ Set.Ioo 0 1 ∧
        1 / accelParamA 6 0 (β t)
          (precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))) ≤
          precondDualNorm (P t) (gradient f (x t)) ∧
        x (t + 1) = scaledSgdStep (x t) (η t) (P t) (gradient f (x t))) ∧
      Finset.univ.inf' Finset.univ_nonempty
        (fun t : Fin 2 ↦ precondDualNorm (P t) (gradient f (x t)) ^ (3 / 2 : ℝ)) ≤
          (16 * √A_max / 3) * ((1 + 0) / (1 - 1 / 2)) * ((f (x 0) - f 0) / 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let q : Fin 2 → ℝ := ![1, 2]
  obtain ⟨hf_cd, hgrad, hhess⟩ := planar_aniso_quad_derivs 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y.ofLp 0) ^ 2 + (y.ofLp 1) ^ 2
  have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
  have hf_quad : f = fun y ↦
      (1 / 2) * precondQuad (Matrix.diagonal q) y + ⟪(0 : EuclideanSpace ℝ (Fin 2)), y⟫_ℝ + 0 := by
    ext y; rw [precondQuad_def]
    simp only [f, q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal_apply,
      Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_left, add_zero]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte]; ring
  have hcub : IsLocalHessianCubicBounded f 6 := hf_quad ▸
    isLocalHessianCubicBounded_quadratic_of_nonneg
      (Matrix.posDef_diagonal_iff.mpr hq_pos).posSemidef 0 0 (by norm_num)
  have hgrad_e0 : ∀ s : ℝ, gradient f (s • e₀) = s • e₀ := fun s ↦ by
    rw [hgrad]; ext i; fin_cases i <;> simp [e₀]
  have hnorm_diag : ∀ {w : Fin 2 → ℝ}, w 0 = 1 → 0 < w 1 → ∀ {s : ℝ}, 0 ≤ s →
      precondDualNorm (Matrix.diagonal w) (s • e₀) = s ∧
        ∀ ηt : ℝ, scaledSgdStep (s • e₀) ηt (Matrix.diagonal w) (s • e₀) = ((1 - ηt) * s) • e₀ := by
    intro w hw0 hw1 s hs
    have hinv : (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ :=
      Matrix.inv_eq_left_inv (by ext i j; fin_cases i <;> fin_cases j <;> simp [hw0, hw1.ne'])
    have hinv_v : (Matrix.diagonal w)⁻¹ *ᵥ (s • e₀).ofLp = (s • e₀).ofLp := by
      rw [hinv]; ext i; fin_cases i <;> simp [e₀, hw0, Matrix.mulVec, dotProduct]
    refine ⟨?_, fun ηt ↦ ?_⟩
    · rw [precondDualNorm_def, precondQuad_def, hinv_v]
      simp [e₀, dotProduct, Real.sqrt_mul_self hs]
    · rw [scaledSgdStep_def, hinv_v, WithLp.toLp_ofLp, smul_smul, ← sub_smul, sub_mul, one_mul]
  let β : ℕ → ℝ := fun _ ↦ 1 / 2; let d_diag : ℕ → Fin 2 → ℝ := fun _ ↦ q
  let p_prev : ℕ → Fin 2 → ℝ := fun | 0 => ![1, 1] | 1 => ![1, 3 / 2] | _ => ![1, 7 / 4]
  let P := fun t ↦
    momentumPrecondStep (β t) (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
  have hP_eq : ∀ t < 2, P t = Matrix.diagonal (p_prev (t + 1)) := fun t ht ↦ by
    dsimp only [P]; interval_cases t
    · rw [momentumPrecondStep_diagonal]; congr 1; ext i
      fin_cases i <;> simp [β, p_prev, d_diag, q]; norm_num
    · rw [momentumPrecondStep_diagonal]; congr 1; ext i
      fin_cases i <;> simp [β, p_prev, d_diag, q]; norm_num
  have hchi : ∀ t < 2,
      precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t)) = 1 / 2 := fun t ht ↦ by
    have hmin : diagMin (Matrix.diagonal (p_prev t)) = 1 := by
      refine le_antisymm ((diagMin_le _ 0).trans (by interval_cases t <;> simp [p_prev])) ?_
      rw [le_diagMin_iff]; intro i; interval_cases t <;> fin_cases i <;> simp [p_prev]; norm_num
    have hmax : diagMax (Matrix.diagonal (d_diag t)) = 2 := by
      refine le_antisymm ?_ ((by simp [d_diag, q] : (2 : ℝ) ≤ _).trans (le_diagMax _ 1))
      rw [diagMax_le_iff]; intro i; fin_cases i <;> simp [d_diag, q]
    rw [precondChi_def, hmin, hmax]; norm_num
  let A₀ : ℝ := accelParamA 6 0 (1 / 2) (1 / 2)
  have hA₀_ge1 : 1 ≤ A₀ := by
    dsimp only [A₀]; rw [accelParamA_def]
    have hsq : (1 / 2 : ℝ) ≤ √((1 - (1 / 2 : ℝ) * (1 / 2)) / (1 + 0)) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  have hroot_le_half : ∀ g : ℝ, 0 ≤ g → accelQuadRoot A₀ g ≤ 1 / 2 := fun g hg ↦ by
    linarith [accelQuadRoot_quad_eq (zero_le_one.trans hA₀_ge1) hg,
      mul_nonneg (by positivity : 0 ≤ 1 + A₀ * g) (sq_nonneg (accelQuadRoot A₀ g))]
  let η₀ : ℝ := (3 / 4 : ℝ) * accelQuadRoot A₀ 10; let s₁ : ℝ := (1 - η₀) * 10
  let η₁ : ℝ := (3 / 4 : ℝ) * accelQuadRoot A₀ s₁
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun
    | 0 => (10 : ℝ) • e₀ | 1 => s₁ • e₀ | _ => ((1 - η₁) * s₁) • e₀
  let η : ℕ → ℝ := fun | 0 => η₀ | _ => η₁
  have hs₁_ge : 5 ≤ s₁ := by dsimp only [s₁, η₀]; linarith [hroot_le_half 10 (by norm_num)]
  have hp_pos : ∀ t < 2, ∀ i, 0 < p_prev t i := fun t ht i ↦ by
    interval_cases t <;> fin_cases i <;> norm_num [p_prev]
  have hgn : ∀ t < 2, precondDualNorm (P t) (gradient f (x t)) = if t = 0 then 10 else s₁ := by
    intro t ht; interval_cases t
    · rw [hP_eq 0 (by omega)]; change precondDualNorm _ (gradient f ((10 : ℝ) • e₀)) = 10
      rw [hgrad_e0]; exact (hnorm_diag rfl (by norm_num [p_prev]) (by norm_num)).1
    · rw [hP_eq 1 (by omega)]; change precondDualNorm _ (gradient f (s₁ • e₀)) = s₁
      rw [hgrad_e0]; exact (hnorm_diag rfl (by norm_num [p_prev]) (by linarith)).1
  have htraj : ∀ t < 2, x (t + 1) = scaledSgdStep (x t) (η t) (P t) (gradient f (x t)) := by
    intro t ht; interval_cases t
    · rw [hP_eq 0 (by omega)]
      change s₁ • e₀ = scaledSgdStep ((10 : ℝ) • e₀) η₀ _ (gradient f ((10 : ℝ) • e₀))
      rw [hgrad_e0, (hnorm_diag rfl (by norm_num [p_prev]) (by norm_num)).2]
    · rw [hP_eq 1 (by omega)]
      change ((1 - η₁) * s₁) • e₀ = scaledSgdStep (s₁ • e₀) η₁ _ (gradient f (s₁ • e₀))
      rw [hgrad_e0, (hnorm_diag rfl (by norm_num [p_prev]) (by linarith)).2]
  have hlarge : ∀ t < 2, 1 / accelParamA 6 0 (β t)
      (precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))) ≤
      precondDualNorm (P t) (gradient f (x t)) := fun t ht ↦ by
    rw [hchi t ht, hgn t ht]; change 1 / A₀ ≤ _
    have hinv_le1 : 1 / A₀ ≤ 1 := (div_le_one (zero_lt_one.trans_le hA₀_ge1)).mpr hA₀_ge1
    interval_cases t
    · simp only [↓reduceIte]; linarith
    · simp only [Nat.one_ne_zero, ↓reduceIte]; linarith
  have hη_win : ∀ t < 2,
      let χ_t := precondChi (Matrix.diagonal (p_prev t)) (Matrix.diagonal (d_diag t))
      let A_t := accelParamA 6 0 (β t) χ_t; let g_t := precondDualNorm (P t) (gradient f (x t))
      ((1 - β t * χ_t) / (1 + 0)) * (1 / (4 * max 1 √(A_t * g_t))) ≤ η t ∧
        η t ≤ ((1 - β t * χ_t) / (1 + 0)) * accelQuadRoot A_t g_t := fun t ht ↦ by
    dsimp only; rw [hchi t ht, hgn t ht]
    have h34 : (1 - β t * (1 / 2 : ℝ)) / (1 + 0) = 3 / 4 := by norm_num [β]
    rw [h34]; change (3 / 4 : ℝ) * (1 / (4 * max 1 √(A₀ * _))) ≤ _ ∧ _
    interval_cases t
    · simp only [↓reduceIte]; exact ⟨mul_le_mul_of_nonneg_left
        (div_four_max_le_accelQuadRoot (zero_le_one.trans hA₀_ge1) (by norm_num)) (by norm_num),
        le_rfl⟩
    · simp only [Nat.one_ne_zero, ↓reduceIte]; exact ⟨mul_le_mul_of_nonneg_left
        (div_four_max_le_accelQuadRoot (zero_le_one.trans hA₀_ge1) (by linarith)) (by norm_num),
        le_rfl⟩
  have hf_min : ∀ y, f 0 ≤ f y := fun y ↦ by
    have h0 : f 0 = 0 := by simp [f]
    rw [h0]; exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  have hH_d : ∀ t < 2, LoewnerLE (hessianMatrix f (x t))
      (((1 : ℝ) + 0) • Matrix.diagonal (d_diag t)) := fun t _ ↦ by
    dsimp only [d_diag, q]; rw [hhess, add_zero, one_smul]; exact LoewnerLE.refl _
  refine ⟨f, x, p_prev, d_diag, β, η, hf_cd, hcub, fun y ↦ ⟨hf_min y, ?_⟩,
    fun t ht ↦ ⟨(hP_eq t ht).symm, by rw [hchi t ht]; constructor <;> norm_num,
      hlarge t ht, htraj t ht⟩, ?_⟩
  · rw [hessianDiag_apply_self, hessianDiag_apply_self, hhess]; norm_num
  · simpa only [Nat.cast_ofNat] using inf_precondDualNorm_rpow_three_halves_le (T := 2)
      (hf_cd.of_le (by simp)) hcub (by norm_num) le_rfl (by norm_num : (1 / 2 : ℝ) < 1) hf_min
      hp_pos (fun _ _ ↦ hq_pos) (fun _ _ ↦ ⟨by norm_num [β], le_rfl⟩) hH_d hlarge hη_win htraj

end StartingAcceleration

end Papers.arxiv_2210_11869
