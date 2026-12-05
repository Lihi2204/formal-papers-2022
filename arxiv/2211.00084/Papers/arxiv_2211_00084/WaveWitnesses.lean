module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando V. Ravelo, Pedro S. Peixoto,
   Martin Schreiber, "An explicit exponential time integrator based on Faber polynomials and its
   application to seismic wave modelling", arXiv:2211.00084, https://arxiv.org/abs/2211.00084.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00084.WaveEquations

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Wave & Damped-Mode Witnesses (Section 3.1 & Appendix A.1)

Exact analytical solution witnesses and negative mismatch-speed counterexamples for the continuous
1D/2D acoustic and 2D elastic wave PDE systems with PML from Section 3.1 and Appendix A.1 of
Ravelo, Peixoto, and Schreiber (`arXiv:2211.00084`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_00084.isAcousticWave1D2SDPML_travelingWave`,
  `Papers.arxiv_2211_00084.isAcousticWave1D1SDPML_travelingWave`,
  `Papers.arxiv_2211_00084.isAcousticWave2D2SDPML_travelingWave`,
  `Papers.arxiv_2211_00084.isAcousticWave2D1SDPML_travelingWave`,
  `Papers.arxiv_2211_00084.isElasticWave2DPML_pWave`:
  exact traveling plane-wave and elastic P-wave solutions.
* `Papers.arxiv_2211_00084.isAcousticWave1D1SDPML_dampedMode`,
  `Papers.arxiv_2211_00084.isAcousticWave1D2SDPML_dampedMode`:
  exact exponentially damped traveling-wave modes with nonzero PML damping `β₀`.
* `Papers.arxiv_2211_00084.not_isAcousticWave1D2SDPML_mismatched_speed`,
  `Papers.arxiv_2211_00084.not_isAcousticWave1D1SDPML_mismatched_speed`:
  negative witnesses verifying non-vacuity of the PDE predicates.

## Source correspondence

* `manuscript_Faber_polynomials.tex`:
  Section 3.1 (`\label{eq_2SD_1D}`, 2D 2SD and 1SD systems) and
  Appendix A.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_00084

/-! ### Exact traveling-wave and damped PML mode witnesses -/

section Witnesses

private theorem hasDerivAt_plane_t (kx ky ω x y t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (kx * x + ky * y - ω * s))
      (-ω * Real.cos (kx * x + ky * y - ω * t)) t ∧
    HasDerivAt (fun s ↦ Real.cos (kx * x + ky * y - ω * s))
      (ω * Real.sin (kx * x + ky * y - ω * t)) t := by
  have h : HasDerivAt (fun s ↦ kx * x + ky * y - ω * s) (-ω) t := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id t).const_mul (-ω)).const_add (kx * x + ky * y)
  refine ⟨?_, ?_⟩
  · convert h.sin using 1; ring
  · convert h.cos using 1; ring

private theorem hasDerivAt_plane_x (kx ky ω x y t : ℝ) :
    HasDerivAt (fun x' ↦ Real.sin (kx * x' + ky * y - ω * t))
      (kx * Real.cos (kx * x + ky * y - ω * t)) x ∧
    HasDerivAt (fun x' ↦ Real.cos (kx * x' + ky * y - ω * t))
      (-kx * Real.sin (kx * x + ky * y - ω * t)) x := by
  have h : HasDerivAt (fun x' ↦ kx * x' + ky * y - ω * t) kx x := by
    simpa [add_sub_assoc] using ((hasDerivAt_id x).const_mul kx).add_const (ky * y - ω * t)
  refine ⟨?_, ?_⟩
  · convert h.sin using 1; ring
  · convert h.cos using 1; ring

private theorem hasDerivAt_plane_y (kx ky ω x y t : ℝ) :
    HasDerivAt (fun y' ↦ Real.sin (kx * x + ky * y' - ω * t))
      (ky * Real.cos (kx * x + ky * y - ω * t)) y ∧
    HasDerivAt (fun y' ↦ Real.cos (kx * x + ky * y' - ω * t))
      (-ky * Real.sin (kx * x + ky * y - ω * t)) y := by
  have h : HasDerivAt (fun y' ↦ kx * x + ky * y' - ω * t) ky y := by
    simpa using (((hasDerivAt_id y).const_mul ky).const_add (kx * x)).sub_const (ω * t)
  refine ⟨?_, ?_⟩
  · convert h.sin using 1; ring
  · convert h.cos using 1; ring

private theorem hasDerivAt_sin_phase_t (k ω x t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (k * x - ω * s)) (-ω * Real.cos (k * x - ω * t)) t := by
  simpa using (hasDerivAt_plane_t k 0 ω x 0 t).1

private theorem hasDerivAt_cos_phase_t (k ω x t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (k * x - ω * s)) (ω * Real.sin (k * x - ω * t)) t := by
  simpa using (hasDerivAt_plane_t k 0 ω x 0 t).2

private theorem hasDerivAt_sin_phase_x (k ω x t : ℝ) :
    HasDerivAt (fun x' ↦ Real.sin (k * x' - ω * t)) (k * Real.cos (k * x - ω * t)) x := by
  simpa using (hasDerivAt_plane_x k 0 ω x 0 t).1

private theorem hasDerivAt_cos_phase_x (k ω x t : ℝ) :
    HasDerivAt (fun x' ↦ Real.cos (k * x' - ω * t)) (-k * Real.sin (k * x - ω * t)) x := by
  simpa using (hasDerivAt_plane_x k 0 ω x 0 t).2

private theorem hasDerivAt_exp_neg_mul (β₀ t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-β₀ * s)) (-β₀ * Real.exp (-β₀ * t)) t := by
  have h : HasDerivAt (fun s ↦ -β₀ * s) (-β₀) t := by
    simpa using (hasDerivAt_id t).const_mul (-β₀)
  convert h.exp using 1; ring

/-- Exact traveling plane-wave solution `u(x, t) = sin (k * (x - c₀ * t))` of the 1D 2SD
acoustic wave equation with zero damping and zero forcing. -/
theorem isAcousticWave1D2SDPML_travelingWave (Ω : Set ℝ) (t₀ c₀ k : ℝ) :
    IsAcousticWave1D2SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ Real.sin (k * (q.1 - c₀ * q.2)))
      (fun q ↦ -(k * c₀) * Real.cos (k * (q.1 - c₀ * q.2)))
      (fun _ ↦ 0) := by
  intro x _ t _
  have heq (a b : ℝ) : k * (a - c₀ * b) = k * a - k * c₀ * b := by ring
  have hdu_t : HasDerivAt (fun s ↦ Real.sin (k * (x - c₀ * s)))
      (-(k * c₀) * Real.cos (k * (x - c₀ * t))) t := by
    simp only [heq]
    exact hasDerivAt_sin_phase_t k (k * c₀) x t
  have hdv_t : HasDerivAt (fun s ↦ -(k * c₀) * Real.cos (k * (x - c₀ * s)))
      (-(k * c₀) ^ 2 * Real.sin (k * (x - c₀ * t))) t := by
    simp only [heq]
    have h := (hasDerivAt_cos_phase_t k (k * c₀) x t).const_mul (-(k * c₀))
    convert h using 1
    ring
  have hdu_x : ∀ x', HasDerivAt (fun x'' ↦ Real.sin (k * (x'' - c₀ * t)))
      (k * Real.cos (k * (x' - c₀ * t))) x' := fun x' ↦ by
    simp only [heq]
    exact hasDerivAt_sin_phase_x k (k * c₀) x' t
  have hd2u_x : HasDerivAt (fun x' ↦ deriv (fun x'' ↦ Real.sin (k * (x'' - c₀ * t))) x')
      (-k ^ 2 * Real.sin (k * (x - c₀ * t))) x := by
    have hfn : (fun x' ↦ deriv (fun x'' ↦ Real.sin (k * (x'' - c₀ * t))) x') =
        fun x' ↦ k * Real.cos (k * x' - k * c₀ * t) := by
      ext x'
      rw [(hdu_x x').deriv, heq]
    rw [hfn, heq]
    have h := (hasDerivAt_cos_phase_x k (k * c₀) x t).const_mul k
    convert h using 1
    ring
  refine ⟨hdu_t.differentiableAt, hdv_t.differentiableAt, differentiableAt_const _,
    (hdu_x x).differentiableAt, hd2u_x.differentiableAt, differentiableAt_const _,
    hdu_t.deriv, ?_, by simp⟩
  rw [hdv_t.deriv, hd2u_x.deriv]
  simp only [deriv_const', neg_zero, zero_mul, zero_add, add_zero]
  ring

/-- Exact traveling plane-wave solution of the 1D 1SD acoustic wave system with zero damping and
zero forcing. -/
theorem isAcousticWave1D1SDPML_travelingWave (Ω : Set ℝ) (t₀ c₀ k : ℝ) :
    IsAcousticWave1D1SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ c₀ * Real.sin (k * (q.1 - c₀ * q.2)))
      (fun q ↦ -Real.sin (k * (q.1 - c₀ * q.2)))
      (fun _ ↦ 0) := by
  intro x _ t _
  have heq (a b : ℝ) : k * (a - c₀ * b) = k * a - k * c₀ * b := by ring
  have hdu_t : HasDerivAt (fun s ↦ c₀ * Real.sin (k * (x - c₀ * s)))
      (-(c₀ ^ 2 * k) * Real.cos (k * (x - c₀ * t))) t := by
    simp only [heq]
    have h := (hasDerivAt_sin_phase_t k (k * c₀) x t).const_mul c₀
    convert h using 1
    ring
  have hdv_t : HasDerivAt (fun s ↦ -Real.sin (k * (x - c₀ * s)))
      (k * c₀ * Real.cos (k * (x - c₀ * t))) t := by
    simp only [heq]
    have h := (hasDerivAt_sin_phase_t k (k * c₀) x t).const_mul (-1 : ℝ)
    convert h using 1
    · ext s; ring
    · ring
  have hdu_x : HasDerivAt (fun x' ↦ c₀ * Real.sin (k * (x' - c₀ * t)))
      (c₀ * k * Real.cos (k * (x - c₀ * t))) x := by
    simp only [heq]
    have h := (hasDerivAt_sin_phase_x k (k * c₀) x t).const_mul c₀
    convert h using 1
    ring
  have hdv_x : HasDerivAt (fun x' ↦ -Real.sin (k * (x' - c₀ * t)))
      (-k * Real.cos (k * (x - c₀ * t))) x := by
    simp only [heq]
    have h := (hasDerivAt_sin_phase_x k (k * c₀) x t).const_mul (-1 : ℝ)
    convert h using 1
    · ext x'; ring
    · ring
  refine ⟨hdu_t.differentiableAt, hdv_t.differentiableAt, differentiableAt_const _,
    hdu_x.differentiableAt, hdv_x.differentiableAt, intervalIntegrable_const, ?_, ?_, by simp⟩
  · rw [hdu_t.deriv, hdv_x.deriv]
    simp only [sub_zero, intervalIntegral.integral_zero, add_zero]
    ring
  · rw [hdv_t.deriv, hdu_x.deriv]
    simp only [neg_zero, zero_mul, zero_add]
    ring

/-- Exact exponentially damped traveling-wave mode for the 1D 1SD system with constant damping
`β₀` (`c₀ ≠ 0`). -/
theorem isAcousticWave1D1SDPML_dampedMode (Ω : Set ℝ) (t₀ c₀ β₀ k : ℝ) (hc : c₀ ≠ 0) :
    IsAcousticWave1D1SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ β₀) (fun _ ↦ 0)
      (fun q ↦ c₀ * Real.exp (-β₀ * q.2) * Real.sin (k * (q.1 - c₀ * q.2)))
      (fun q ↦ -Real.exp (-β₀ * q.2) * Real.sin (k * (q.1 - c₀ * q.2)))
      (fun q ↦ (β₀ / c₀) * Real.exp (-β₀ * q.2) * Real.sin (k * (q.1 - c₀ * q.2))) := by
  intro x _ t _
  have heq (a b : ℝ) : k * (a - c₀ * b) = k * a - k * c₀ * b := by ring
  have hd_exp := hasDerivAt_exp_neg_mul β₀ t
  have hd_sin_t : HasDerivAt (fun s ↦ Real.sin (k * (x - c₀ * s)))
      (-(k * c₀) * Real.cos (k * (x - c₀ * t))) t := by
    simp only [heq]
    exact hasDerivAt_sin_phase_t k (k * c₀) x t
  have hd_prod : HasDerivAt (fun s ↦ Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      (-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t)))) t :=
    hd_exp.mul hd_sin_t
  have hdu_t : HasDerivAt
      (fun s ↦ c₀ * Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      (c₀ * (-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t))))) t := by
    simpa [mul_assoc] using hd_prod.const_mul c₀
  have hdv_t : HasDerivAt
      (fun s ↦ -Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      (-(-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t))))) t := by
    have h := hd_prod.const_mul (-1 : ℝ)
    convert h using 1
    · ext s; ring
    · ring
  have hdw_t : HasDerivAt
      (fun s ↦ (β₀ / c₀) * Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      ((β₀ / c₀) * (-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t))))) t := by
    simpa [mul_assoc] using hd_prod.const_mul (β₀ / c₀)
  have hd_sin_x : HasDerivAt (fun x' ↦ Real.sin (k * (x' - c₀ * t)))
      (k * Real.cos (k * (x - c₀ * t))) x := by
    simp only [heq]
    exact hasDerivAt_sin_phase_x k (k * c₀) x t
  have hdu_x : HasDerivAt
      (fun x' ↦ c₀ * Real.exp (-β₀ * t) * Real.sin (k * (x' - c₀ * t)))
      (c₀ * Real.exp (-β₀ * t) * (k * Real.cos (k * (x - c₀ * t)))) x :=
    hd_sin_x.const_mul (c₀ * Real.exp (-β₀ * t))
  have hdv_x : HasDerivAt
      (fun x' ↦ -Real.exp (-β₀ * t) * Real.sin (k * (x' - c₀ * t)))
      (-Real.exp (-β₀ * t) * (k * Real.cos (k * (x - c₀ * t)))) x :=
    hd_sin_x.const_mul (-Real.exp (-β₀ * t))
  refine ⟨hdu_t.differentiableAt, hdv_t.differentiableAt, hdw_t.differentiableAt,
    hdu_x.differentiableAt, hdv_x.differentiableAt, intervalIntegrable_const, ?_, ?_, ?_⟩
  · rw [hdu_t.deriv, hdv_x.deriv]
    simp only [intervalIntegral.integral_zero, add_zero]
    field_simp
    ring
  · rw [hdv_t.deriv, hdu_x.deriv]
    ring
  · rw [hdw_t.deriv, hdv_x.deriv]
    field_simp

/-- Exact exponentially damped traveling-wave mode for the 1D 2SD system with constant damping
`β₀` (`c₀ ≠ 0`). -/
theorem isAcousticWave1D2SDPML_dampedMode (Ω : Set ℝ) (t₀ c₀ β₀ k : ℝ) (hc : c₀ ≠ 0) :
    IsAcousticWave1D2SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ β₀) (fun _ ↦ 0)
      (fun q ↦ Real.exp (-β₀ * q.2) * Real.sin (k * (q.1 - c₀ * q.2)))
      (fun q ↦ Real.exp (-β₀ * q.2) *
        (-β₀ * Real.sin (k * (q.1 - c₀ * q.2)) - k * c₀ * Real.cos (k * (q.1 - c₀ * q.2))))
      (fun q ↦ (β₀ / c₀) * Real.exp (-β₀ * q.2) * Real.sin (k * (q.1 - c₀ * q.2))) := by
  intro x _ t _
  have heq (a b : ℝ) : k * (a - c₀ * b) = k * a - k * c₀ * b := by ring
  have hd_exp := hasDerivAt_exp_neg_mul β₀ t
  have hd_sin_t : HasDerivAt (fun s ↦ Real.sin (k * (x - c₀ * s)))
      (-(k * c₀) * Real.cos (k * (x - c₀ * t))) t := by
    simp only [heq]
    exact hasDerivAt_sin_phase_t k (k * c₀) x t
  have hd_cos_t : HasDerivAt (fun s ↦ Real.cos (k * (x - c₀ * s)))
      (k * c₀ * Real.sin (k * (x - c₀ * t))) t := by
    simp only [heq]
    exact hasDerivAt_cos_phase_t k (k * c₀) x t
  have hdu_t : HasDerivAt
      (fun s ↦ Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      (-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t)))) t :=
    hd_exp.mul hd_sin_t
  have hdv_t : HasDerivAt
      (fun s ↦ Real.exp (-β₀ * s) *
        (-β₀ * Real.sin (k * (x - c₀ * s)) - k * c₀ * Real.cos (k * (x - c₀ * s))))
      (-β₀ * Real.exp (-β₀ * t) *
          (-β₀ * Real.sin (k * (x - c₀ * t)) - k * c₀ * Real.cos (k * (x - c₀ * t))) +
        Real.exp (-β₀ * t) *
          (-β₀ * (-(k * c₀) * Real.cos (k * (x - c₀ * t))) -
            k * c₀ * (k * c₀ * Real.sin (k * (x - c₀ * t))))) t :=
    hd_exp.mul ((hd_sin_t.const_mul (-β₀)).sub (hd_cos_t.const_mul (k * c₀)))
  have hdw_t : HasDerivAt
      (fun s ↦ (β₀ / c₀) * Real.exp (-β₀ * s) * Real.sin (k * (x - c₀ * s)))
      ((β₀ / c₀) * (-β₀ * Real.exp (-β₀ * t) * Real.sin (k * (x - c₀ * t)) +
        Real.exp (-β₀ * t) * (-(k * c₀) * Real.cos (k * (x - c₀ * t))))) t := by
    simpa [mul_assoc] using hdu_t.const_mul (β₀ / c₀)
  have hd_sin_x : ∀ x', HasDerivAt (fun x'' ↦ Real.sin (k * (x'' - c₀ * t)))
      (k * Real.cos (k * (x' - c₀ * t))) x' := fun x' ↦ by
    simp only [heq]
    exact hasDerivAt_sin_phase_x k (k * c₀) x' t
  have hdu_x := (hd_sin_x x).const_mul (Real.exp (-β₀ * t))
  have hdw_x : HasDerivAt
      (fun x' ↦ (β₀ / c₀) * Real.exp (-β₀ * t) * Real.sin (k * (x' - c₀ * t)))
      ((β₀ / c₀) * Real.exp (-β₀ * t) * (k * Real.cos (k * (x - c₀ * t)))) x := by
    simpa [mul_assoc] using (hd_sin_x x).const_mul ((β₀ / c₀) * Real.exp (-β₀ * t))
  have hd2u_x : HasDerivAt
      (fun x' ↦ deriv (fun x'' ↦ Real.exp (-β₀ * t) * Real.sin (k * (x'' - c₀ * t))) x')
      (Real.exp (-β₀ * t) * k * (-k * Real.sin (k * (x - c₀ * t)))) x := by
    have hfn :
        (fun x' ↦ deriv (fun x'' ↦ Real.exp (-β₀ * t) * Real.sin (k * (x'' - c₀ * t))) x') =
          fun x' ↦ Real.exp (-β₀ * t) * k * Real.cos (k * x' - k * c₀ * t) := by
      ext x'
      rw [((hd_sin_x x').const_mul (Real.exp (-β₀ * t))).deriv, heq]
      ring
    rw [hfn, heq]
    have h := (hasDerivAt_cos_phase_x k (k * c₀) x t).const_mul (Real.exp (-β₀ * t) * k)
    convert h using 1
  refine ⟨hdu_t.differentiableAt, hdv_t.differentiableAt, hdw_t.differentiableAt,
    hdu_x.differentiableAt, hd2u_x.differentiableAt, hdw_x.differentiableAt, ?_, ?_, ?_⟩
  · rw [hdu_t.deriv]
    ring
  · rw [hdv_t.deriv, hd2u_x.deriv, hdw_x.deriv]
    field_simp
    ring
  · rw [hdw_t.deriv, hdu_x.deriv]
    field_simp
    ring

/-- Exact 2D traveling plane-wave solution `u(x, y, t) = sin (kx * x + ky * y - ω * t)` of
`IsAcousticWave2D2SDPML` with zero damping and zero forcing when
`ω ^ 2 = c₀ ^ 2 * (kx ^ 2 + ky ^ 2)`. -/
theorem isAcousticWave2D2SDPML_travelingWave (Ω : Set (ℝ × ℝ)) (t₀ c₀ kx ky ω : ℝ)
    (hω : ω ^ 2 = c₀ ^ 2 * (kx ^ 2 + ky ^ 2)) :
    IsAcousticWave2D2SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ Real.sin (kx * q.1 + ky * q.2.1 - ω * q.2.2))
      (fun q ↦ -ω * Real.cos (kx * q.1 + ky * q.2.1 - ω * q.2.2))
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro p _ t _
  let x := p.1
  let y := p.2
  have hd_u_t : HasDerivAt (fun s ↦ Real.sin (kx * x + ky * y - ω * s))
      (-ω * Real.cos (kx * x + ky * y - ω * t)) t := (hasDerivAt_plane_t kx ky ω x y t).1
  have hd_v_t : HasDerivAt (fun s ↦ -ω * Real.cos (kx * x + ky * y - ω * s))
      (-ω ^ 2 * Real.sin (kx * x + ky * y - ω * t)) t := by
    have h := (hasDerivAt_plane_t kx ky ω x y t).2.const_mul (-ω)
    convert h using 1
    ring
  have hd2_u_x : HasDerivAt
      (fun x' ↦ deriv (fun x'' ↦ Real.sin (kx * x'' + ky * y - ω * t)) x')
      (-kx ^ 2 * Real.sin (kx * x + ky * y - ω * t)) x := by
    have hfn : (fun x' ↦ deriv (fun x'' ↦ Real.sin (kx * x'' + ky * y - ω * t)) x') =
        fun x' ↦ kx * Real.cos (kx * x' + ky * y - ω * t) := by
      ext x'
      exact (hasDerivAt_plane_x kx ky ω x' y t).1.deriv
    rw [hfn]
    have h := (hasDerivAt_plane_x kx ky ω x y t).2.const_mul kx
    convert h using 1
    ring
  have hd2_u_y : HasDerivAt
      (fun y' ↦ deriv (fun y'' ↦ Real.sin (kx * x + ky * y'' - ω * t)) y')
      (-ky ^ 2 * Real.sin (kx * x + ky * y - ω * t)) y := by
    have hfn : (fun y' ↦ deriv (fun y'' ↦ Real.sin (kx * x + ky * y'' - ω * t)) y') =
        fun y' ↦ ky * Real.cos (kx * x + ky * y' - ω * t) := by
      ext y'
      exact (hasDerivAt_plane_y kx ky ω x y' t).1.deriv
    rw [hfn]
    have h := (hasDerivAt_plane_y kx ky ω x y t).2.const_mul ky
    convert h using 1
    ring
  refine ⟨hd_u_t.differentiableAt, hd_v_t.differentiableAt, differentiableAt_const _,
    differentiableAt_const _, (hasDerivAt_plane_x kx ky ω x y t).1.differentiableAt,
    (hasDerivAt_plane_y kx ky ω x y t).1.differentiableAt,
    hd2_u_x.differentiableAt, hd2_u_y.differentiableAt, differentiableAt_const _,
    differentiableAt_const _, hd_u_t.deriv, ?_, by simp, by simp⟩
  rw [hd_v_t.deriv, hd2_u_x.deriv, hd2_u_y.deriv]
  simp only [deriv_const', add_zero, zero_mul, sub_zero, neg_zero, zero_add]
  calc
    -ω ^ 2 * Real.sin (kx * x + ky * y - ω * t)
        = -(c₀ ^ 2 * (kx ^ 2 + ky ^ 2)) * Real.sin (kx * x + ky * y - ω * t) := by rw [hω]
    _ = c₀ ^ 2 * (-kx ^ 2 * Real.sin (kx * x + ky * y - ω * t) +
          -ky ^ 2 * Real.sin (kx * x + ky * y - ω * t)) := by ring

/-- Exact 2D traveling plane-wave solution of `IsAcousticWave2D1SDPML` with zero damping and
zero forcing when `ω ^ 2 = c₀ ^ 2 * (kx ^ 2 + ky ^ 2)`. -/
theorem isAcousticWave2D1SDPML_travelingWave (Ω : Set (ℝ × ℝ)) (t₀ c₀ kx ky ω : ℝ)
    (hω : ω ^ 2 = c₀ ^ 2 * (kx ^ 2 + ky ^ 2)) :
    IsAcousticWave2D1SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ ω * Real.sin (kx * q.1 + ky * q.2.1 - ω * q.2.2))
      (fun q ↦ -kx * Real.sin (kx * q.1 + ky * q.2.1 - ω * q.2.2))
      (fun q ↦ -ky * Real.sin (kx * q.1 + ky * q.2.1 - ω * q.2.2))
      (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro p _ t _
  let x := p.1
  let y := p.2
  have hst := (hasDerivAt_plane_t kx ky ω x y t).1
  have hsx := (hasDerivAt_plane_x kx ky ω x y t).1
  have hsy := (hasDerivAt_plane_y kx ky ω x y t).1
  have hdu_t := hst.const_mul ω
  have hdvx_t := hst.const_mul (-kx)
  have hdvy_t := hst.const_mul (-ky)
  have hdu_x := hsx.const_mul ω
  have hdu_y := hsy.const_mul ω
  have hdvx_x := hsx.const_mul (-kx)
  have hdvy_y := hsy.const_mul (-ky)
  refine ⟨hdu_t.differentiableAt, hdvx_t.differentiableAt, hdvy_t.differentiableAt,
    differentiableAt_const _, differentiableAt_const _, hdu_x.differentiableAt,
    hdu_y.differentiableAt, hdvx_x.differentiableAt, hdvy_y.differentiableAt,
    intervalIntegrable_const, ?_, ?_, ?_, by simp, by simp⟩
  · rw [hdu_t.deriv, hdvx_x.deriv, hdvy_y.deriv]
    simp only [sub_zero, intervalIntegral.integral_zero, add_zero]
    calc
      ω * (-ω * Real.cos (kx * x + ky * y - ω * t))
          = -(ω ^ 2) * Real.cos (kx * x + ky * y - ω * t) := by ring
      _ = -(c₀ ^ 2 * (kx ^ 2 + ky ^ 2)) * Real.cos (kx * x + ky * y - ω * t) := by rw [hω]
      _ = c₀ ^ 2 * (-kx * (kx * Real.cos (kx * x + ky * y - ω * t)) +
            -ky * (ky * Real.cos (kx * x + ky * y - ω * t))) := by ring
  · rw [hdvx_t.deriv, hdu_x.deriv]
    simp only [neg_zero, zero_mul, zero_add]
    ring
  · rw [hdvy_t.deriv, hdu_y.deriv]
    simp only [neg_zero, zero_mul, zero_add]
    ring

/-- Exact `x`-propagating elastic P-wave solution of `IsElasticWave2DPML` on a homogeneous
medium `(ρ₀, μ₀, λ₀)` with `ρ₀ ≠ 0` and wave speed `cP ^ 2 = (2 * μ₀ + λ₀) / ρ₀`. -/
theorem isElasticWave2DPML_pWave (Ω : Set (ℝ × ℝ)) (t₀ ρ₀ μ₀ lam₀ k cP : ℝ)
    (hρ : ρ₀ ≠ 0) (hcP : cP ^ 2 = (2 * μ₀ + lam₀) / ρ₀) :
    IsElasticWave2DPML Ω t₀ (fun _ ↦ ρ₀) (fun _ ↦ μ₀) (fun _ ↦ lam₀)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ Real.sin (k * (q.1 - cP * q.2.2))) (fun _ ↦ 0)
      (fun q ↦ -(k * cP) * Real.cos (k * (q.1 - cP * q.2.2))) (fun _ ↦ 0)
      (fun q ↦ (2 * μ₀ + lam₀) * k * Real.cos (k * (q.1 - cP * q.2.2)))
      (fun _ ↦ 0)
      (fun q ↦ lam₀ * k * Real.cos (k * (q.1 - cP * q.2.2)))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro p _ t _
  let x := p.1
  have heq (a b : ℝ) : k * (a - cP * b) = k * a - k * cP * b := by ring
  have hst : HasDerivAt (fun s ↦ Real.sin (k * (x - cP * s)))
      (-(k * cP) * Real.cos (k * (x - cP * t))) t := by
    simp only [heq]
    exact hasDerivAt_sin_phase_t k (k * cP) x t
  have hct : HasDerivAt (fun s ↦ Real.cos (k * (x - cP * s)))
      (k * cP * Real.sin (k * (x - cP * t))) t := by
    simp only [heq]
    exact hasDerivAt_cos_phase_t k (k * cP) x t
  have hsx : HasDerivAt (fun x' ↦ Real.sin (k * (x' - cP * t)))
      (k * Real.cos (k * (x - cP * t))) x := by
    simp only [heq]
    exact hasDerivAt_sin_phase_x k (k * cP) x t
  have hcx : HasDerivAt (fun x' ↦ Real.cos (k * (x' - cP * t)))
      (-k * Real.sin (k * (x - cP * t))) x := by
    simp only [heq]
    exact hasDerivAt_cos_phase_x k (k * cP) x t
  have hdvx_t := hct.const_mul (-(k * cP))
  have hdTxx_t := hct.const_mul ((2 * μ₀ + lam₀) * k)
  have hdTyy_t := hct.const_mul (lam₀ * k)
  have hdTxx_x := hcx.const_mul ((2 * μ₀ + lam₀) * k)
  have hdvx_x := hcx.const_mul (-(k * cP))
  have hux_y : DifferentiableAt ℝ (fun _ : ℝ ↦ Real.sin (k * (x - cP * t))) p.2 :=
    differentiableAt_const _
  have hvx_y : DifferentiableAt ℝ
      (fun _ : ℝ ↦ -(k * cP) * Real.cos (k * (x - cP * t))) p.2 :=
    differentiableAt_const _
  have hTxy_y : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) p.2 := differentiableAt_const _
  have hTyy_y : DifferentiableAt ℝ
      (fun _ : ℝ ↦ lam₀ * k * Real.cos (k * (x - cP * t))) p.2 :=
    differentiableAt_const _
  refine ⟨hρ, hst.differentiableAt, differentiableAt_const (0 : ℝ), hdvx_t.differentiableAt,
    differentiableAt_const (0 : ℝ), hdTxx_t.differentiableAt, differentiableAt_const (0 : ℝ),
    hdTyy_t.differentiableAt, differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ),
    differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ), hdTxx_x.differentiableAt,
    hTxy_y, differentiableAt_const (0 : ℝ), hTyy_y,
    differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ),
    differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ), hdvx_x.differentiableAt,
    hvx_y, differentiableAt_const (0 : ℝ), differentiableAt_const (0 : ℝ),
    hsx.differentiableAt, hux_y, differentiableAt_const (0 : ℝ),
    differentiableAt_const (0 : ℝ),
    hst.deriv, by simp, ?_, by simp, ?_, by simp, ?_, by simp, by simp, by simp, by simp⟩
  · have hsum : (fun x' ↦ (2 * μ₀ + lam₀) * k * Real.cos (k * (x' - cP * t)) + (0 : ℝ)) =
        fun x' ↦ (2 * μ₀ + lam₀) * k * Real.cos (k * (x' - cP * t)) := funext fun _ ↦ add_zero _
    rw [hdvx_t.deriv, hsum, hdTxx_x.deriv]
    simp only [add_zero, deriv_const', zero_add, neg_zero, zero_mul, sub_zero]
    have hmul : cP ^ 2 * ρ₀ = 2 * μ₀ + lam₀ := (eq_div_iff hρ).mp hcP
    calc
      -(k * cP) * (k * cP * Real.sin (k * (x - cP * t)))
          = -(cP ^ 2 * ρ₀) * ρ₀⁻¹ * (k ^ 2 * Real.sin (k * (x - cP * t))) := by
            field_simp
      _ = -(2 * μ₀ + lam₀) * ρ₀⁻¹ * (k ^ 2 * Real.sin (k * (x - cP * t))) := by rw [hmul]
      _ = ρ₀⁻¹ * ((2 * μ₀ + lam₀) * k * (-k * Real.sin (k * (x - cP * t)))) := by ring
  · rw [hdTxx_t.deriv, hdvx_x.deriv]
    simp only [deriv_const', mul_zero, add_zero]
    ring
  · rw [hdTyy_t.deriv, hdvx_x.deriv]
    simp only [deriv_const', mul_zero]
    ring

/-- Negative witness: a smooth plane wave of unit speed fails `IsAcousticWave1D2SDPML` on any
spatial domain containing `0` whenever `c₀ ^ 2 ≠ 1` and `k ≠ 0`. -/
theorem not_isAcousticWave1D2SDPML_mismatched_speed {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    {t₀ c₀ k : ℝ} (hc : c₀ ^ 2 ≠ 1) (hk : k ≠ 0) :
    ¬ IsAcousticWave1D2SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ Real.sin (k * (q.1 - q.2)))
      (fun q ↦ -k * Real.cos (k * (q.1 - q.2)))
      (fun _ ↦ 0) := by
  intro h
  obtain ⟨t, ht₀, hsin⟩ : ∃ t > t₀, Real.sin (k * (0 - t)) ≠ 0 := by
    by_cases h1 : Real.sin (k * (0 - (t₀ + 1))) = 0
    · refine ⟨t₀ + 1 + |Real.pi / (2 * k)|, ?_, ?_⟩
      · linarith [abs_pos.mpr (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hk))]
      · have hcase : k * (0 - (t₀ + 1 + |Real.pi / (2 * k)|)) =
            k * (0 - (t₀ + 1)) - Real.pi / 2 ∨
            k * (0 - (t₀ + 1 + |Real.pi / (2 * k)|)) =
            k * (0 - (t₀ + 1)) + Real.pi / 2 := by
          rcases abs_choice (Real.pi / (2 * k)) with he | he <;> rw [he]
          · left; field_simp; ring
          · right; field_simp; ring
        have hcos : Real.cos (k * (0 - (t₀ + 1))) ≠ 0 := by
          intro hcos0
          have := Real.sin_sq_add_cos_sq (k * (0 - (t₀ + 1)))
          rw [h1, hcos0] at this
          norm_num at this
        rcases hcase with hc1 | hc2
        · rw [hc1, Real.sin_sub_pi_div_two]
          exact neg_ne_zero.mpr hcos
        · rw [hc2, Real.sin_add_pi_div_two]
          exact hcos
    · exact ⟨t₀ + 1, lt_add_one t₀, h1⟩
  have hpt := h 0 h0 t ht₀
  have hdv_t : HasDerivAt (fun s ↦ -k * Real.cos (k * (0 - s)))
      (-k ^ 2 * Real.sin (k * (0 - t))) t := by
    have heq (s : ℝ) : k * (0 - s) = k * 0 - k * s := by ring
    simp only [heq]
    have hd := (hasDerivAt_cos_phase_t k k 0 t).const_mul (-k)
    convert hd using 1
    ring
  have hdu_x : ∀ x', HasDerivAt (fun x'' ↦ Real.sin (k * (x'' - t)))
      (k * Real.cos (k * (x' - t))) x' := fun x' ↦ by
    have heq (x'' : ℝ) : k * (x'' - t) = k * x'' - k * t := by ring
    simp only [heq]
    exact hasDerivAt_sin_phase_x k k x' t
  have hd2u_x : HasDerivAt (fun x' ↦ deriv (fun x'' ↦ Real.sin (k * (x'' - t))) x')
      (-k ^ 2 * Real.sin (k * (0 - t))) 0 := by
    have hfn : (fun x' ↦ deriv (fun x'' ↦ Real.sin (k * (x'' - t))) x') =
        fun x' ↦ k * Real.cos (k * x' - k * t) := by
      ext x'
      rw [(hdu_x x').deriv]
      ring_nf
    rw [hfn]
    have heq : k * (0 - t) = k * 0 - k * t := by ring
    rw [heq]
    have hd := (hasDerivAt_cos_phase_x k k 0 t).const_mul k
    convert hd using 1
    ring
  have hv := hpt.2.2.2.2.2.2.2.1
  rw [hdv_t.deriv, hd2u_x.deriv] at hv
  simp only [deriv_const', neg_zero, zero_mul, zero_add, add_zero] at hv
  have hdiff : (c₀ ^ 2 - 1) * (k * k) * Real.sin (k * (0 - t)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · exact hc (sub_eq_zero.mp h3)
    · rcases mul_eq_zero.mp h4 with hk0 | hk0 <;> exact hk hk0
  · exact hsin h2

/-- Negative witness: a smooth plane wave of unit speed fails `IsAcousticWave1D1SDPML` on any
spatial domain containing `0` whenever `c₀ ^ 2 ≠ 1` and `k ≠ 0`. -/
theorem not_isAcousticWave1D1SDPML_mismatched_speed {Ω : Set ℝ} (h0 : (0 : ℝ) ∈ Ω)
    {t₀ c₀ k : ℝ} (hc : c₀ ^ 2 ≠ 1) (hk : k ≠ 0) :
    ¬ IsAcousticWave1D1SDPML Ω t₀ (fun _ ↦ c₀) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun q ↦ Real.sin (k * (q.1 - q.2)))
      (fun q ↦ -Real.sin (k * (q.1 - q.2)))
      (fun _ ↦ 0) := by
  intro h
  obtain ⟨t, ht₀, hcos⟩ : ∃ t > t₀, Real.cos (k * (0 - t)) ≠ 0 := by
    by_cases h1 : Real.cos (k * (0 - (t₀ + 1))) = 0
    · refine ⟨t₀ + 1 + |Real.pi / (2 * k)|, ?_, ?_⟩
      · linarith [abs_pos.mpr (div_ne_zero Real.pi_ne_zero (mul_ne_zero two_ne_zero hk))]
      · have hcase : k * (0 - (t₀ + 1 + |Real.pi / (2 * k)|)) =
            k * (0 - (t₀ + 1)) - Real.pi / 2 ∨
            k * (0 - (t₀ + 1 + |Real.pi / (2 * k)|)) =
            k * (0 - (t₀ + 1)) + Real.pi / 2 := by
          rcases abs_choice (Real.pi / (2 * k)) with he | he <;> rw [he]
          · left; field_simp; ring
          · right; field_simp; ring
        have hsin : Real.sin (k * (0 - (t₀ + 1))) ≠ 0 := by
          intro hsin0
          have := Real.sin_sq_add_cos_sq (k * (0 - (t₀ + 1)))
          rw [h1, hsin0] at this
          norm_num at this
        rcases hcase with hc1 | hc2
        · rw [hc1, Real.cos_sub_pi_div_two]
          exact hsin
        · rw [hc2, Real.cos_add_pi_div_two]
          exact neg_ne_zero.mpr hsin
    · exact ⟨t₀ + 1, lt_add_one t₀, h1⟩
  have hpt := h 0 h0 t ht₀
  have hdu_t : HasDerivAt (fun s ↦ Real.sin (k * (0 - s)))
      (-k * Real.cos (k * (0 - t))) t := by
    have heq (s : ℝ) : k * (0 - s) = k * 0 - k * s := by ring
    simp only [heq]
    exact hasDerivAt_sin_phase_t k k 0 t
  have hdv_x : HasDerivAt (fun x' ↦ -Real.sin (k * (x' - t)))
      (-k * Real.cos (k * (0 - t))) 0 := by
    have heq (x' : ℝ) : k * (x' - t) = k * x' - k * t := by ring
    simp only [heq]
    have hd := (hasDerivAt_sin_phase_x k k 0 t).const_mul (-1 : ℝ)
    convert hd using 1
    · ext x'; ring
    · ring
  have hu := hpt.2.2.2.2.2.2.1
  rw [hdu_t.deriv, hdv_x.deriv] at hu
  simp only [sub_zero, intervalIntegral.integral_zero, add_zero] at hu
  have hdiff : (c₀ ^ 2 - 1) * k * Real.cos (k * (0 - t)) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · exact hc (sub_eq_zero.mp h3)
    · exact hk h4
  · exact hcos h2

end Witnesses

end Papers.arxiv_2211_00084
