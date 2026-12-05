

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Albouy, Antonio J. Ureña, "An
   antimaximum principle for periodic solutions of a forced oscillator", arXiv:2201.09272,
   https://arxiv.org/abs/2201.09272, DOI: https://doi.org/10.1142/S0219199722500419. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09272.OscillatorODE
public import Papers.arxiv_2201_09272.PolarCorrespondence
public import Papers.arxiv_2201_09272.SupportingLinearForms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Antimaximum Principle for the Forced Linear Oscillator at Frequency $\omega = 1$

This module combines the supporting-linear-form theorem
(`Convex.exists_isStrictlySupportingLinearForm`), the Fredholm alternative
(`Oscillator.isNonresonant_iff_exists_periodic_oscillatorSolution`), and the planar polar
correspondence (`Oscillator.polarToPeriodic`, `Oscillator.convexOn_iff_deriv2_add_nonneg`,
`Oscillator.exists_linearMap_eq_iff_deriv2_add_eq_zero`) to prove the main theorem of Alain Albouy
and Antonio J. Ureña, *An antimaximum principle for periodic solutions of a forced oscillator*
(`arXiv:2201.09272`):

* `Oscillator.exists_pos_oscillatorSolution_of_nonresonant`: if `h : ℝ → ℝ` is continuous,
  `2π`-periodic, nonresonant at `ω = 1`, nonnegative, and not identically zero, then
  `u'' + u = h` admits an everywhere-positive (`2π`-periodic `C^2`) solution `u`.
* `Oscillator.exists_pos_oscillatorSolution_of_exists_periodic`: equivalent periodic-solution
  restatement from Remark (i).
* `Oscillator.antimaximum_one_nonvacuity_witness`: explicit non-degenerate witness on `h(θ) = 1 +
  cos(2θ)` showing that all hypotheses of the main theorem are jointly satisfiable.

## Main declarations

* `Oscillator.exists_pos_oscillatorSolution_of_nonresonant`.
* `Oscillator.exists_pos_oscillatorSolution_of_exists_periodic`.
* `Oscillator.antimaximum_one_nonvacuity_witness`.

## Source correspondence

Corresponds to Theorem 1 (`\label{th}`) and Remark (i) in Section 1, together with the proof of
Theorem 1 in Section 3, of `main.tex` (`arXiv:2201.09272`).
-/

@[expose] public section

namespace Papers.arxiv_2201_09272.Oscillator

/-- Antimaximum principle at frequency $\omega = 1$: if $h : \mathbb{R} \to \mathbb{R}$ is
continuous, $2\pi$-periodic, nonresonant ($\int_0^{2\pi} h(\theta)\cos\theta\,d\theta =
\int_0^{2\pi} h(\theta)\sin\theta\,d\theta = 0$), nonnegative everywhere, and not identically zero,
then $u'' + u = h$ admits an everywhere-positive $2\pi$-periodic $C^2$ solution
$u : \mathbb{R} \to \mathbb{R}$. -/
theorem exists_pos_oscillatorSolution_of_nonresonant {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h (2 * Real.pi)) (hh_nonres : IsNonresonant 1 h)
    (hh_nonneg : ∀ θ : ℝ, 0 ≤ h θ) (hh_ne_zero : h ≠ 0) :
    ∃ u : ℝ → ℝ, IsOscillatorSolution 1 h u ∧ Function.Periodic u (2 * Real.pi) ∧
      ∀ θ : ℝ, 0 < u θ := by
  have hk1 : (1 : ℤ) ≠ 0 := one_ne_zero
  obtain ⟨f₀, hf₀_sol, hf₀_per⟩ :=
    (isNonresonant_iff_exists_periodic_oscillatorSolution hk1 hh_cont hh_per).mp
      (by simpa using hh_nonres)
  let u₀ : PeriodicC2Fun := ⟨f₀, hf₀_sol.1, hf₀_per⟩
  let ρ : PosHomC2Plane := polarToPeriodic.symm u₀
  have hΦρ : (polarToPeriodic ρ).1 = f₀ := by
    change (polarToPeriodic (polarToPeriodic.symm u₀)).1 = f₀
    rw [polarToPeriodic.apply_symm_apply u₀]
  have hode_nonneg : ∀ θ : ℝ, 0 ≤ deriv (deriv (polarToPeriodic ρ).1) θ +
      (polarToPeriodic ρ).1 θ := fun θ ↦ by
    rw [hΦρ]
    have heq := hf₀_sol.2 θ
    norm_num at heq
    rw [heq]
    exact hh_nonneg θ
  have hρ_conv : ConvexOn ℝ Set.univ ρ.1 :=
    (convexOn_iff_deriv2_add_nonneg ρ).mpr hode_nonneg
  have hρ_nonlin : ¬ ∃ L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ, ∀ z, ρ.1 z = L z := by
    rw [exists_linearMap_eq_iff_deriv2_add_eq_zero ρ]
    intro hzero
    apply hh_ne_zero
    ext θ
    have h1 := hf₀_sol.2 θ
    norm_num at h1
    have h2 := hzero θ
    rw [hΦρ] at h2
    simp only [Pi.zero_apply]
    linarith
  have hρ_diff : ∀ z : EuclideanSpace ℝ (Fin 2), z ≠ 0 → DifferentiableAt ℝ ρ.1 z := fun z hz ↦
    (ρ.2.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by norm_num)
  obtain ⟨e, he_strict⟩ := Convex.exists_isStrictlySupportingLinearForm ρ.2.2.2 hρ_conv
    hρ_diff hρ_nonlin
  set a : ℝ := e (EuclideanSpace.single 0 1)
  set b : ℝ := e (EuclideanSpace.single 1 1)
  have he_eval : ∀ z : EuclideanSpace ℝ (Fin 2), e z = a * z 0 + b * z 1 := fun z ↦ by
    have hz : z = z 0 • EuclideanSpace.single 0 (1 : ℝ) +
        z 1 • EuclideanSpace.single 1 (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  let u : ℝ → ℝ := fun θ ↦ f₀ θ - a * Real.cos θ - b * Real.sin θ
  refine ⟨u, ⟨?_, fun θ ↦ ?_⟩, fun θ ↦ ?_, fun θ ↦ ?_⟩
  · have hcos : ContDiff ℝ 2 (fun θ : ℝ ↦ a * Real.cos θ) :=
      contDiff_const.mul Real.contDiff_cos
    have hsin : ContDiff ℝ 2 (fun θ : ℝ ↦ b * Real.sin θ) :=
      contDiff_const.mul Real.contDiff_sin
    exact (hf₀_sol.1.sub hcos).sub hsin
  · have hdiff_f₀ : Differentiable ℝ f₀ := hf₀_sol.1.differentiable (by norm_num)
    have hdiff_f₀' : Differentiable ℝ (deriv f₀) := by
      have h1 := hf₀_sol.1
      rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
        at h1
      exact h1.2.2.differentiable (by norm_num)
    have hd1 : ∀ t, deriv u t = deriv f₀ t + a * Real.sin t - b * Real.cos t := fun t ↦ by
      have h1 := (hdiff_f₀ t).hasDerivAt
      have h2 := (Real.hasDerivAt_cos t).const_mul a
      have h3 := (Real.hasDerivAt_sin t).const_mul b
      have h4 := (h1.sub h2).sub h3
      convert h4.deriv using 1
      ring
    have hd1_eq : deriv u = fun t ↦ deriv f₀ t + a * Real.sin t - b * Real.cos t :=
      funext hd1
    have hd2 : HasDerivAt (deriv u) (deriv (deriv f₀) θ + a * Real.cos θ + b * Real.sin θ) θ := by
      rw [hd1_eq]
      have h1 := (hdiff_f₀' θ).hasDerivAt
      have h2 := (Real.hasDerivAt_sin θ).const_mul a
      have h3 := (Real.hasDerivAt_cos θ).const_mul b
      have h4 := (h1.add h2).sub h3
      convert h4 using 1
      ring
    have hode := hf₀_sol.2 θ
    norm_num at hode
    rw [hd2.deriv]
    dsimp only [u]
    linarith
  · simp only [u, hf₀_per θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hstrict := he_strict (unitCircleVec θ) (unitCircleVec_ne_zero θ)
    have he_uc : e (unitCircleVec θ) = a * Real.cos θ + b * Real.sin θ := by
      rw [he_eval, unitCircleVec_apply_zero, unitCircleVec_apply_one]
    have hρ_uc : ρ.1 (unitCircleVec θ) = f₀ θ := by
      rw [← polarToPeriodic_apply ρ θ, hΦρ]
    dsimp only [u]
    linarith

/-- Periodic-existence formulation of the antimaximum principle at $\omega = 1$: if
$h : \mathbb{R} \to \mathbb{R}$ is continuous, $2\pi$-periodic, nonnegative, and not identically
zero, and $u'' + u = h$ admits a $2\pi$-periodic $C^2$ solution, then it admits an
everywhere-positive $2\pi$-periodic $C^2$ solution. -/
theorem exists_pos_oscillatorSolution_of_exists_periodic {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_per : Function.Periodic h (2 * Real.pi)) (hh_nonneg : ∀ θ : ℝ, 0 ≤ h θ)
    (hh_ne_zero : h ≠ 0)
    (hex : ∃ u : ℝ → ℝ, IsOscillatorSolution 1 h u ∧ Function.Periodic u (2 * Real.pi)) :
    ∃ u : ℝ → ℝ, IsOscillatorSolution 1 h u ∧ Function.Periodic u (2 * Real.pi) ∧
      ∀ θ : ℝ, 0 < u θ := by
  have hh_nonres : IsNonresonant 1 h := by
    have hk1 : (1 : ℤ) ≠ 0 := one_ne_zero
    have hex' : ∃ u : ℝ → ℝ, IsOscillatorSolution ((1 : ℤ) : ℝ) h u ∧
        Function.Periodic u (2 * Real.pi) := by simpa using hex
    simpa using (isNonresonant_iff_exists_periodic_oscillatorSolution hk1 hh_cont hh_per).mpr hex'
  exact exists_pos_oscillatorSolution_of_nonresonant hh_cont hh_per hh_nonres hh_nonneg hh_ne_zero

/-- Concrete non-vacuity witness on `h(θ) = 1 + cos (2 * θ)`: satisfies all hypotheses of
`Oscillator.exists_pos_oscillatorSolution_of_nonresonant` (with explicit positive solution
`u(θ) = 1 - (1 / 3) * cos (2 * θ) ≥ 2 / 3 > 0`). -/
theorem antimaximum_one_nonvacuity_witness :
    let h : ℝ → ℝ := fun θ ↦ 1 + Real.cos (2 * θ)
    let u : ℝ → ℝ := fun θ ↦ 1 - (1 / 3) * Real.cos (2 * θ)
    Continuous h ∧ Function.Periodic h (2 * Real.pi) ∧ IsNonresonant 1 h ∧
      (∀ θ, 0 ≤ h θ) ∧ h ≠ 0 ∧
      IsOscillatorSolution 1 h u ∧ Function.Periodic u (2 * Real.pi) ∧ ∀ θ, 0 < u θ := by
  intro h u
  have hcont_h : Continuous h :=
    continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hper_h : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    dsimp only [h]
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hu_c2 : ContDiff ℝ 2 u :=
    contDiff_const.sub (contDiff_const.mul (Real.contDiff_cos.comp
      (contDiff_const.mul contDiff_id)))
  have hper_u : Function.Periodic u (2 * Real.pi) := fun θ ↦ by
    dsimp only [u]
    rw [show 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  have hu_sol : IsOscillatorSolution 1 h u := by
    refine ⟨hu_c2, fun θ ↦ ?_⟩
    have hd1 : ∀ t : ℝ, deriv u t = (2 / 3) * Real.sin (2 * t) := fun t ↦ by
      have hc := (((hasDerivAt_id' t).const_mul 2).cos).const_mul (1 / 3 : ℝ)
      exact ((hasDerivAt_const t (1 : ℝ)).sub hc).congr_deriv (by ring) |>.deriv
    have hfun : deriv u = fun t ↦ (2 / 3) * Real.sin (2 * t) := funext hd1
    have hd2 : HasDerivAt (deriv u) ((4 / 3) * Real.cos (2 * θ)) θ := by
      rw [hfun]
      have hs := (((hasDerivAt_id' θ).const_mul 2).sin).const_mul (2 / 3 : ℝ)
      exact hs.congr_deriv (by ring)
    rw [hd2.deriv]
    dsimp only [u, h]
    ring
  have hnonres : IsNonresonant 1 h := by
    have hsol1 : IsOscillatorSolution ((1 : ℤ) : ℝ) h u := by simpa using hu_sol
    simpa using isNonresonant_of_isOscillatorSolution_of_periodic hsol1 hper_u
  refine ⟨hcont_h, hper_h, hnonres, fun θ ↦ ?_, ?_, hu_sol, hper_u, fun θ ↦ ?_⟩
  · dsimp only [h]
    linarith [Real.neg_one_le_cos (2 * θ)]
  · intro h0
    have hval := congrFun h0 0
    norm_num [h] at hval
  · dsimp only [u]
    linarith [Real.cos_le_one (2 * θ)]

end Papers.arxiv_2201_09272.Oscillator
