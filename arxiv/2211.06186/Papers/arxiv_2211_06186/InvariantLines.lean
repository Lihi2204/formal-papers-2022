module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasulov Xaydar Raupovich, "Qualitative
   analysis of strictly non-Volterra quadratic dynamical systems with continuous time",
   arXiv:2211.06186v2, https://arxiv.org/abs/2211.06186, DOI: https://doi.org/10.46298/cm.10528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06186.System

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Invariant-Line Dynamics, Closed-Form Trajectories (12)–(13), and Full Diagonal (14)–(15)

This module formalizes the second half of Section 3 (equations (10)–(15) and the numerical
comparison benchmarks of Figures 1–6) of `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`):

1. **System `(10)` and invariant-line ODE `(11)`**: `invariantLineSystemField`,
   `invariantLineOdeField`, invariance of $x_1 = x_2$, and the five phase curves of `(11)`
   (`-1`, `1/3`, `(-∞, -1)`, `(-1, 1/3)`, `(1/3, +∞)`).
2. **Stability labels for equation `(11)` ($v = 1/3$ vs. $v = -1$)**: proof that
   $v = 1/3$ is locally asymptotically stable
   (`isLocallyAsymptoticallyStable_invariantLineOdeField_one_third`) and $v = -1$ is unstable
   (`not_isLyapunovStable_invariantLineOdeField_neg_one`), reversing the swapped stability labels
   in Section 3 of `CiM-798-Rasulov.tex`.
3. **Closed-form solutions `(12)` and `(13)`, Cauchy-problem uniqueness, and exponential
   convergence**: `invariantLineSolLower` (on $0 < x_1, x_2 < 1/3$), `invariantLineSolUpper`
   (on $1/3 < x_1, x_2 < 1$), exact differential equation verification, uniqueness and exact
   representation of all trajectories on $x_1 = x_2$, simplex invariance when $C_2 = 0$
   (respectively $C_3 = 0$), quantitative exponential convergence of the coordinate sum
   $x_0 + x_1 + x_2 \to 1$ and of the trajectory $(x_0, x_1, x_2) \to M_2$, and explicit
   evaluation and proximity bounds at the initial conditions of Figures 1–6
   (`(0.5, 0.25, 0.25)` and `(0.2, 0.4, 0.4)`).
4. **Full diagonal $x_0 = x_1 = x_2 = X$, ODE `(14)`, and solution `(15)`**: `diagonalOdeField`,
   `diagonalSol`, the five phase curves of `(14)`, local asymptotic stability of `0`, instability
   of `1/3` (`not_isLyapunovStable_diagonalOdeField_one_third`), and uniqueness of the rest state
   $x_0 = x_1 = x_2 = 1/3$ on `Dynamics.simplex (Fin 3)`.

## Main declarations

* `Papers.arxiv_2211_06186.invariantLineSystemField`,
  `Papers.arxiv_2211_06186.invariantLineOdeField`,
  `Papers.arxiv_2211_06186.isLocallyAsymptoticallyStable_invariantLineOdeField_one_third`,
  `Papers.arxiv_2211_06186.not_isLyapunovStable_invariantLineOdeField_neg_one`.
* `Papers.arxiv_2211_06186.invariantLineSolLower`,
  `Papers.arxiv_2211_06186.invariantLineSolUpper`,
  `Papers.arxiv_2211_06186.hasDerivAt_invariantLineSolLower`,
  `Papers.arxiv_2211_06186.hasDerivAt_invariantLineSolUpper`,
  `Papers.arxiv_2211_06186.invariantLineSolLower_mem_simplex`,
  `Papers.arxiv_2211_06186.invariantLineSolUpper_mem_simplex`,
  `Papers.arxiv_2211_06186.invariantLineSolUpper_mem_upperStrip`,
  `Papers.arxiv_2211_06186.eq_invariantLineSolLower_of_isLocalForwardODESol`,
  `Papers.arxiv_2211_06186.eq_invariantLineSolUpper_of_isLocalForwardODESol`,
  `Papers.arxiv_2211_06186.norm_invariantLineSolLower_sub_eqM2_le`,
  `Papers.arxiv_2211_06186.norm_invariantLineSolUpper_sub_eqM2_le`,
  `Papers.arxiv_2211_06186.tendsto_invariantLineSol_atTop`.
* `Papers.arxiv_2211_06186.diagonalOdeField`, `Papers.arxiv_2211_06186.diagonalSol`,
  `Papers.arxiv_2211_06186.hasDerivAt_diagonalSol`,
  `Papers.arxiv_2211_06186.not_isLyapunovStable_diagonalOdeField_one_third`,
  `Papers.arxiv_2211_06186.eq_const_eqM2_of_isGlobalForwardODESol_diagonal_simplex`.

## Source correspondence

* `CiM-798-Rasulov.tex`, Section 3:
  * System `(10)` and ODE `(11)`: `invariantLineSystemField`, `invariantLineOdeField`,
    `rasulovField_eq_invariantLineSystemField_of_sum_eq_one`,
    `invariantLineSystemField_eq_of_coord_eq`.
  * Closed-form solutions `(12)` and `(13)`, Cauchy representation, and exponential convergence:
    `invariantLineSolLower`, `invariantLineSolUpper`, `hasDerivAt_invariantLineSolLower`,
    `hasDerivAt_invariantLineSolUpper`, `eq_invariantLineSolLower_of_isLocalForwardODESol`,
    `eq_invariantLineSolUpper_of_isLocalForwardODESol`, `sum_invariantLineSolLower`,
    `sum_invariantLineSolUpper`, `norm_invariantLineSolLower_sub_eqM2_le`,
    `norm_invariantLineSolUpper_sub_eqM2_le`, `tendsto_invariantLineSol_atTop`.
  * Diagonal ODE `(14)` and solution `(15)`: `diagonalOdeField`, `diagonalSol`,
    `diagonalSol_zero`, `hasDerivAt_diagonalSol`, `diagonalOdeField_sign_cases`,
    `not_isLyapunovStable_diagonalOdeField_one_third`, `eq_eqM2_of_mem_simplex_of_diagonal`,
    `eq_const_eqM2_of_isGlobalForwardODESol_diagonal_simplex`.
  * Numerical benchmarks (Figures 1–6): `invariantLineSol_benchmarks`,
    `invariantLineSolLower_fig1_close_to_eqM2`, `invariantLineSolUpper_fig2_close_to_eqM2`.

## Formalization notes

* In Section 3 of `CiM-798-Rasulov.tex`, the discussion of equation `(11)`
  ($v' = -\frac{3}{2}v^2 - v + \frac{1}{2}$) states that "$v = -1$ is stable, and the point
  $v = \frac{1}{3}$ is an unstable equilibrium." In fact, $v = 1/3$ is locally asymptotically
  stable (`isLocallyAsymptoticallyStable_invariantLineOdeField_one_third`) and $v = -1$ is
  unstable (`not_isLyapunovStable_invariantLineOdeField_neg_one`).
-/

public section

namespace Papers.arxiv_2211_06186

open Dynamics Filter Function Set
open scoped Topology

/-! ### 1. System (10), Invariant-Line ODE (11), and Stability Labels -/

section InvariantLineODE

/-- Vector field of system `(10)` obtained by substituting `x₀ = 1 - x₁ - x₂` into the second
and third equations of system `(1)`. -/
@[expose] noncomputable def invariantLineSystemField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
    (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - 2 * x 1 + x 2 + 1 / 2,
    -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 + x 1 - 2 * x 2 + 1 / 2]

theorem invariantLineSystemField_def :
    invariantLineSystemField = fun x : Fin 3 → ℝ ↦
      ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - 2 * x 1 + x 2 + 1 / 2,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 + x 1 - 2 * x 2 + 1 / 2] :=
  rfl

@[simp, grind =]
theorem invariantLineSystemField_apply (x : Fin 3 → ℝ) :
    invariantLineSystemField x =
      ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - 2 * x 1 + x 2 + 1 / 2,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 + x 1 - 2 * x 2 + 1 / 2] :=
  rfl

/-- On the simplex plane `x 0 + x 1 + x 2 = 1`, `rasulovField x` coincides with
`invariantLineSystemField x`. -/
theorem rasulovField_eq_invariantLineSystemField_of_sum_eq_one {x : Fin 3 → ℝ}
    (hsum : x 0 + x 1 + x 2 = 1) :
    rasulovField x = invariantLineSystemField x := by
  have hx0 : x 0 = 1 - x 1 - x 2 := by linarith
  ext i
  fin_cases i
  · change rasulovField x 0 = invariantLineSystemField x 0
    rw [rasulovField_zero]
    simp [invariantLineSystemField_apply]
  · change rasulovField x 1 = invariantLineSystemField x 1
    rw [rasulovField_one, hx0]
    simp [invariantLineSystemField_apply]
    ring
  · change rasulovField x 2 = invariantLineSystemField x 2
    rw [rasulovField_two, hx0]
    simp [invariantLineSystemField_apply]
    ring

/-- Scalar vector field `v ↦ -(3/2) * v^2 - v + 1/2` of equation `(11)` along `x₁ = x₂ = v`. -/
@[expose] noncomputable def invariantLineOdeField (v : ℝ) : ℝ :=
  -(3 / 2 : ℝ) * v ^ 2 - v + 1 / 2

theorem invariantLineOdeField_def :
    invariantLineOdeField = fun v : ℝ ↦ -(3 / 2 : ℝ) * v ^ 2 - v + 1 / 2 :=
  rfl

@[simp, grind =]
theorem invariantLineOdeField_apply (v : ℝ) :
    invariantLineOdeField v = -(3 / 2 : ℝ) * v ^ 2 - v + 1 / 2 :=
  rfl

/-- Along `x 1 = x 2`, the second and third components of `invariantLineSystemField` both reduce
to `invariantLineOdeField (x 1)`. -/
theorem invariantLineSystemField_eq_of_coord_eq {x : Fin 3 → ℝ} (h12 : x 1 = x 2) :
    invariantLineSystemField x 1 = invariantLineOdeField (x 1) ∧
      invariantLineSystemField x 2 = invariantLineOdeField (x 1) := by
  refine ⟨?_, ?_⟩
  · simp [invariantLineSystemField_apply, invariantLineOdeField_apply, h12]; ring
  · simp [invariantLineSystemField_apply, invariantLineOdeField_apply, h12]; ring

/-- The equilibria of equation `(11)` are `v = -1` and `v = 1/3`. -/
theorem invariantLineOdeField_eq_zero_iff (v : ℝ) :
    invariantLineOdeField v = 0 ↔ v = -1 ∨ v = 1 / 3 := by
  rw [invariantLineOdeField_apply,
    show -(3 / 2 : ℝ) * v ^ 2 - v + 1 / 2 = -(1 / 2 : ℝ) * (v + 1) * (3 * v - 1) by ring]
  simp only [mul_eq_zero, neg_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (by norm_num)

/-- Sign decomposition of `invariantLineOdeField` across the five phase curves of `(11)`:
negative on `(-∞, -1)` and `(1/3, +∞)`, and strictly positive on `(-1, 1/3)`. -/
theorem invariantLineOdeField_sign_cases (v : ℝ) :
    (v < -1 → invariantLineOdeField v < 0) ∧
      (-1 < v → v < 1 / 3 → 0 < invariantLineOdeField v) ∧
      (1 / 3 < v → invariantLineOdeField v < 0) := by
  have hfac : invariantLineOdeField v = -(1 / 2 : ℝ) * (v + 1) * (3 * v - 1) := by
    rw [invariantLineOdeField_apply]; ring
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩
  · rw [hfac]; nlinarith
  · rw [hfac]; nlinarith
  · rw [hfac]; nlinarith

/-- **Stability of `v = 1/3` in equation `(11)`**: the equilibrium `v = 1/3` of equation `(11)` is
locally asymptotically stable (reversing the swapped label in Section 3 of `CiM-798-Rasulov.tex`,
which describes it as unstable). -/
theorem isLocallyAsymptoticallyStable_invariantLineOdeField_one_third :
    ODE.IsLocallyAsymptoticallyStable invariantLineOdeField (1 / 3) :=
  isLocallyAsymptoticallyStable_real_of_quad_decay (r := 1 / 3) (μ := 3)
    (by norm_num [invariantLineOdeField_apply]) (by norm_num) (by norm_num) fun v hv ↦ by
      have hlo : 0 ≤ v := by linarith [(abs_le.mp hv).1]
      rw [show 2 * (v - 1 / 3) * invariantLineOdeField v =
        -(3 * (v + 1)) * (v - 1 / 3) ^ 2 by rw [invariantLineOdeField_apply]; ring]
      nlinarith [sq_nonneg (v - 1 / 3)]

/-- **Instability of `v = -1` in equation `(11)`**: the equilibrium `v = -1` of equation `(11)` is
unstable (reversing the swapped label in Section 3 of `CiM-798-Rasulov.tex`, which describes it as
stable). -/
theorem not_isLyapunovStable_invariantLineOdeField_neg_one :
    ¬ ODE.IsLyapunovStable invariantLineOdeField (-1) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 (1 / 2) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt : s < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let C : ℝ := (4 - 3 * s) / s
  have hC_pos : 0 < C := div_pos (by linarith) hs
  let T : ℝ := (1 / 2) * Real.log C
  have hC_gt_1 : 1 < C := by
    dsimp [C]
    rw [lt_div_iff₀ hs]
    linarith
  have hT_pos : 0 < T := mul_pos (by norm_num) (Real.log_pos hC_gt_1)
  let v : ℝ → ℝ := fun t ↦ (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))
  have hden : ∀ t : ℝ, 3 + C * Real.exp (-2 * t) ≠ 0 := fun t ↦ by
    have : 0 < C * Real.exp (-2 * t) := mul_pos hC_pos (Real.exp_pos _)
    linarith
  have hv_sol : ODE.IsLocalForwardODESol invariantLineOdeField Set.univ (v 0) T v := by
    refine ⟨hT_pos.le, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ ?_⟩
    have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
    have hnum_d : HasDerivAt (fun r : ℝ ↦ 1 - C * Real.exp (-2 * r))
        (2 * C * Real.exp (-2 * t)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub (hexp_d.const_mul C)).congr_deriv ?_
      ring
    have hden_d : HasDerivAt (fun r : ℝ ↦ 3 + C * Real.exp (-2 * r))
        (-2 * C * Real.exp (-2 * t)) t := by
      refine ((hasDerivAt_const t (3 : ℝ)).add (hexp_d.const_mul C)).congr_deriv ?_
      ring
    refine ((hnum_d.div hden_d (hden t)).congr_deriv ?_).hasDerivWithinAt
    simp only [invariantLineOdeField_apply, v]
    field_simp [hden t]
    ring
  have hv0 : v 0 = -1 + s := by
    simp only [v, mul_zero, Real.exp_zero, mul_one, C]
    field_simp [hs.ne']
    ring
  have hinit_norm : ‖v 0 - (-1)‖ < δ := by
    rw [hv0, Real.norm_eq_abs]
    have hdiff : |-1 + s - -1| = s := by
      rw [show -1 + s - -1 = s by ring, abs_of_pos hs]
    rw [hdiff]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hT_norm := hδ_stab T hT_pos.le v hv_sol hinit_norm T ⟨hT_pos.le, le_rfl⟩
  have hexp_T : Real.exp (-2 * T) = C⁻¹ := by
    have h2T : -2 * T = -Real.log C := by dsimp [T]; ring
    rw [h2T, Real.exp_neg, Real.exp_log hC_pos]
  have hvT : v T = 0 := by
    simp only [v, hexp_T, mul_inv_cancel₀ hC_pos.ne']
    norm_num
  rw [hvT, Real.norm_eq_abs] at hT_norm
  norm_num at hT_norm

end InvariantLineODE

/-! ### 2. Closed-Form Solutions (12) and (13), Uniqueness, Convergence, and Benchmarks -/

section ClosedFormSolutions

/-- Closed-form family `(12)` on the invariant line `x₁ = x₂` in the lower strip
`0 < x₁, x₂ < 1/3`. -/
@[expose] noncomputable def invariantLineSolLower (C C₂ t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
      C₂ * Real.exp (-t),
    (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)),
    (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))]

theorem invariantLineSolLower_def :
    invariantLineSolLower = fun C C₂ t : ℝ ↦
      ![1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          C₂ * Real.exp (-t),
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)),
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))] :=
  rfl

@[simp, grind =]
theorem invariantLineSolLower_apply (C C₂ t : ℝ) :
    invariantLineSolLower C C₂ t =
      ![1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          C₂ * Real.exp (-t),
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)),
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))] :=
  rfl

/-- Closed-form family `(13)` on the invariant line `x₁ = x₂` in the upper strip
`1/3 < x₁, x₂ < 1`. -/
@[expose] noncomputable def invariantLineSolUpper (C C₃ t : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 - (8 * C * Real.exp (-2 * t)) / (3 * (3 - C * Real.exp (-2 * t))) +
      C₃ * Real.exp (-t),
    (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t)),
    (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t))]

theorem invariantLineSolUpper_def :
    invariantLineSolUpper = fun C C₃ t : ℝ ↦
      ![1 / 3 - (8 * C * Real.exp (-2 * t)) / (3 * (3 - C * Real.exp (-2 * t))) +
          C₃ * Real.exp (-t),
        (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t)),
        (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t))] :=
  rfl

@[simp, grind =]
theorem invariantLineSolUpper_apply (C C₃ t : ℝ) :
    invariantLineSolUpper C C₃ t =
      ![1 / 3 - (8 * C * Real.exp (-2 * t)) / (3 * (3 - C * Real.exp (-2 * t))) +
          C₃ * Real.exp (-t),
        (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t)),
        (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t))] :=
  rfl

/-- Relationship between `(12)` and `(13)`:
`invariantLineSolUpper C C₃ = invariantLineSolLower (-C) C₃`. -/
theorem invariantLineSolUpper_eq_lower_neg (C C₃ t : ℝ) :
    invariantLineSolUpper C C₃ t = invariantLineSolLower (-C) C₃ t := by
  ext i
  fin_cases i
  · change 1 / 3 - (8 * C * Real.exp (-2 * t)) / (3 * (3 - C * Real.exp (-2 * t))) +
        C₃ * Real.exp (-t) =
      1 / 3 + (8 * (-C) * Real.exp (-2 * t)) / (3 * (3 + (-C) * Real.exp (-2 * t))) +
        C₃ * Real.exp (-t)
    ring
  · change (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t)) =
      (1 - (-C) * Real.exp (-2 * t)) / (3 + (-C) * Real.exp (-2 * t))
    ring
  · change (1 + C * Real.exp (-2 * t)) / (3 - C * Real.exp (-2 * t)) =
      (1 - (-C) * Real.exp (-2 * t)) / (3 + (-C) * Real.exp (-2 * t))
    ring

/-- Sum of coordinates along `(12)` equals `1 + C₂ * exp (-t)`. -/
theorem sum_invariantLineSolLower (C C₂ t : ℝ) (hden : 3 + C * Real.exp (-2 * t) ≠ 0) :
    ∑ i, invariantLineSolLower C C₂ t i = 1 + C₂ * Real.exp (-t) := by
  rw [Fin.sum_univ_three]
  change (1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
        C₂ * Real.exp (-t)) +
      (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) +
      (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) = 1 + C₂ * Real.exp (-t)
  set E : ℝ := Real.exp (-2 * t)
  set u : ℝ := 3 + C * E
  have hu : u ≠ 0 := hden
  field_simp [hu]
  dsimp [u]
  ring

/-- Sum of coordinates along `(13)` equals `1 + C₃ * exp (-t)`. -/
theorem sum_invariantLineSolUpper (C C₃ t : ℝ) (hden : 3 - C * Real.exp (-2 * t) ≠ 0) :
    ∑ i, invariantLineSolUpper C C₃ t i = 1 + C₃ * Real.exp (-t) := by
  rw [invariantLineSolUpper_eq_lower_neg]
  exact sum_invariantLineSolLower (-C) C₃ t (fun h ↦ hden (by linarith))

/-- `invariantLineSolLower C C₂` is an exact solution of system `(10)` wherever
`3 + C * exp (-2t) ≠ 0`. -/
theorem hasDerivAt_invariantLineSolLower (C C₂ t : ℝ) (hden : 3 + C * Real.exp (-2 * t) ≠ 0) :
    HasDerivAt (invariantLineSolLower C C₂)
      (invariantLineSystemField (invariantLineSolLower C C₂ t)) t := by
  rw [hasDerivAt_pi]
  have he2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have he1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).fun_neg.exp
  have hden_d : HasDerivAt (fun r : ℝ ↦ 3 + C * Real.exp (-2 * r))
      (-2 * C * Real.exp (-2 * t)) t := by
    refine ((hasDerivAt_const t (3 : ℝ)).add (he2.const_mul C)).congr_deriv ?_
    ring
  have hv_d : HasDerivAt (fun r : ℝ ↦ (1 - C * Real.exp (-2 * r)) / (3 + C * Real.exp (-2 * r)))
      ((8 * C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) ^ 2) t := by
    have hnum_d : HasDerivAt (fun r : ℝ ↦ 1 - C * Real.exp (-2 * r))
        (2 * C * Real.exp (-2 * t)) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).sub (he2.const_mul C)).congr_deriv ?_
      ring
    refine (hnum_d.div hden_d hden).congr_deriv ?_
    set E : ℝ := Real.exp (-2 * t)
    set u : ℝ := 3 + C * E
    have hu : u ≠ 0 := hden
    field_simp [hu]
    dsimp [u]
    ring
  intro k
  fin_cases k
  · have hq_d : HasDerivAt
        (fun r : ℝ ↦ (8 * C * Real.exp (-2 * r)) / (3 * (3 + C * Real.exp (-2 * r))))
        ((-144 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) ^ 2) t := by
      have hnum0 : HasDerivAt (fun r : ℝ ↦ 8 * C * Real.exp (-2 * r))
          (-16 * C * Real.exp (-2 * t)) t := by
        refine (he2.const_mul (8 * C)).congr_deriv ?_; ring
      have hden0 : HasDerivAt (fun r : ℝ ↦ 3 * (3 + C * Real.exp (-2 * r)))
          (-6 * C * Real.exp (-2 * t)) t := by
        refine (hden_d.const_mul 3).congr_deriv ?_; ring
      refine (hnum0.div hden0 (mul_ne_zero (by norm_num) hden)).congr_deriv ?_
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 + C * E
      have hu : u ≠ 0 := hden
      field_simp [hu]
      dsimp [u]
      ring
    have h0 := ((hasDerivAt_const t (1 / 3 : ℝ)).add hq_d).add (he1.const_mul C₂)
    refine h0.congr_deriv ?_
    change (0 : ℝ) + (-144 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) ^ 2 +
        C₂ * -Real.exp (-t) =
      (1 / 2 : ℝ) * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 +
        (1 / 2 : ℝ) * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 +
        2 * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) *
          ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) -
        (1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          C₂ * Real.exp (-t))
    set E : ℝ := Real.exp (-2 * t)
    set u : ℝ := 3 + C * E
    have hu : u ≠ 0 := hden
    field_simp [hu]
    dsimp [u]
    ring
  · refine hv_d.congr_deriv ?_
    change (8 * C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) ^ 2 =
      (1 / 2 : ℝ) * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 -
        ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 -
        ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) *
          ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) -
        2 * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) +
        ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) + 1 / 2
    set E : ℝ := Real.exp (-2 * t)
    set u : ℝ := 3 + C * E
    have hu : u ≠ 0 := hden
    field_simp [hu]
    dsimp [u]
    ring
  · refine hv_d.congr_deriv ?_
    change (8 * C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) ^ 2 =
      -((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 +
        (1 / 2 : ℝ) * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) ^ 2 -
        ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) *
          ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) +
        ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) -
        2 * ((1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))) + 1 / 2
    set E : ℝ := Real.exp (-2 * t)
    set u : ℝ := 3 + C * E
    have hu : u ≠ 0 := hden
    field_simp [hu]
    dsimp [u]
    ring

/-- `invariantLineSolUpper C C₃` is an exact solution of system `(10)` wherever
`3 - C * exp (-2t) ≠ 0`. -/
theorem hasDerivAt_invariantLineSolUpper (C C₃ t : ℝ) (hden : 3 - C * Real.exp (-2 * t) ≠ 0) :
    HasDerivAt (invariantLineSolUpper C C₃)
      (invariantLineSystemField (invariantLineSolUpper C C₃ t)) t := by
  have h := hasDerivAt_invariantLineSolLower (-C) C₃ t (fun h ↦ hden (by linarith))
  have heq : invariantLineSolUpper C C₃ = invariantLineSolLower (-C) C₃ :=
    funext fun s ↦ invariantLineSolUpper_eq_lower_neg C C₃ s
  rw [heq]
  exact h

/-- For `0 < C ≤ 1` and `C₂ = 0`, `invariantLineSolLower C 0 t` stays inside
`Dynamics.simplex (Fin 3)` for all `t ≥ 0` with `0 ≤ x₁(t) = x₂(t) < 1/3` (and strictly positive
when `C < 1`) and solves system `(1)`. -/
theorem invariantLineSolLower_mem_simplex {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    invariantLineSolLower C 0 t ∈ Dynamics.simplex (Fin 3) ∧
      (C < 1 → 0 < invariantLineSolLower C 0 t 1) ∧
      invariantLineSolLower C 0 t 1 < 1 / 3 ∧
      HasDerivAt (invariantLineSolLower C 0)
        (rasulovField (invariantLineSolLower C 0 t)) t := by
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hce_pos : 0 < C * Real.exp (-2 * t) := mul_pos hC0 hexp_pos
  have hce_le : C * Real.exp (-2 * t) ≤ 1 := by nlinarith
  have hden_pos : 0 < 3 + C * Real.exp (-2 * t) := by linarith
  have hv_nonneg : 0 ≤ invariantLineSolLower C 0 t 1 := by
    simp only [invariantLineSolLower_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_nonneg (by linarith) hden_pos.le
  have hv_pos : C < 1 → 0 < invariantLineSolLower C 0 t 1 := fun hClt ↦ by
    have hce_lt : C * Real.exp (-2 * t) < 1 := by nlinarith
    simp only [invariantLineSolLower_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact div_pos (by linarith) hden_pos
  have hv_lt : invariantLineSolLower C 0 t 1 < 1 / 3 := by
    simp only [invariantLineSolLower_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hx0_nonneg : 0 ≤ invariantLineSolLower C 0 t 0 := by
    simp only [invariantLineSolLower_apply, Matrix.cons_val_zero, zero_mul, add_zero]
    positivity
  have hsum : ∑ i, invariantLineSolLower C 0 t i = 1 := by
    simpa using sum_invariantLineSolLower C 0 t hden_pos.ne'
  have hmem : invariantLineSolLower C 0 t ∈ Dynamics.simplex (Fin 3) := by
    rw [mem_simplex_fin_three]
    refine ⟨hx0_nonneg, hv_nonneg, ?_, ?_⟩
    · have h12 : invariantLineSolLower C 0 t 2 = invariantLineSolLower C 0 t 1 := rfl
      rw [h12]; exact hv_nonneg
    · simpa [Fin.sum_univ_three] using hsum
  refine ⟨hmem, hv_pos, hv_lt, ?_⟩
  rw [rasulovField_eq_invariantLineSystemField_of_sum_eq_one
    (by simpa [Fin.sum_univ_three] using hsum)]
  exact hasDerivAt_invariantLineSolLower C 0 t hden_pos.ne'

/-- For `0 < C ≤ 1/3` and `C₃ = 0`, `invariantLineSolUpper C 0 t` stays inside
`Dynamics.simplex (Fin 3)` for all `t ≥ 0` with `1/3 < x₁(t) = x₂(t) ≤ 1/2` and solves
system `(1)`. -/
theorem invariantLineSolUpper_mem_simplex {C : ℝ} (hC0 : 0 < C) (hC1 : C ≤ 1 / 3) {t : ℝ}
    (ht : 0 ≤ t) :
    invariantLineSolUpper C 0 t ∈ Dynamics.simplex (Fin 3) ∧
      1 / 3 < invariantLineSolUpper C 0 t 1 ∧
      invariantLineSolUpper C 0 t 1 ≤ 1 / 2 ∧
      HasDerivAt (invariantLineSolUpper C 0)
        (rasulovField (invariantLineSolUpper C 0 t)) t := by
  have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hce_pos : 0 < C * Real.exp (-2 * t) := mul_pos hC0 hexp_pos
  have hce_le : C * Real.exp (-2 * t) ≤ 1 / 3 := by nlinarith
  have hden_pos : 0 < 3 - C * Real.exp (-2 * t) := by linarith
  have hv_gt : 1 / 3 < invariantLineSolUpper C 0 t 1 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hv_le : invariantLineSolUpper C 0 t 1 ≤ 1 / 2 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_le_div_iff₀ hden_pos (by norm_num)]
    linarith
  have hx0_nonneg : 0 ≤ invariantLineSolUpper C 0 t 0 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_zero, zero_mul, add_zero]
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos (by norm_num) hden_pos) (by norm_num)]
    linarith
  have hsum : ∑ i, invariantLineSolUpper C 0 t i = 1 := by
    simpa using sum_invariantLineSolUpper C 0 t hden_pos.ne'
  have hmem : invariantLineSolUpper C 0 t ∈ Dynamics.simplex (Fin 3) := by
    rw [mem_simplex_fin_three]
    refine ⟨hx0_nonneg, by linarith, ?_, ?_⟩
    · have h12 : invariantLineSolUpper C 0 t 2 = invariantLineSolUpper C 0 t 1 := rfl
      rw [h12]; linarith
    · simpa [Fin.sum_univ_three] using hsum
  refine ⟨hmem, hv_gt, hv_le, ?_⟩
  rw [rasulovField_eq_invariantLineSystemField_of_sum_eq_one
    (by simpa [Fin.sum_univ_three] using hsum)]
  exact hasDerivAt_invariantLineSolUpper C 0 t hden_pos.ne'

/-- In the upper invariant strip `0 < C < 1`, any `C₃ ≥ 8 * C / (3 * (3 - C)) - 1 / 3` keeps
`0 ≤ x₀(t)` and `1 / 3 < x₁(t) = x₂(t) < 1` for all `t ≥ 0` along system `(10)`. -/
theorem invariantLineSolUpper_mem_upperStrip {C C₃ : ℝ} (hC0 : 0 < C) (hC1 : C < 1)
    (hC3 : 8 * C / (3 * (3 - C)) - 1 / 3 ≤ C₃) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ invariantLineSolUpper C C₃ t 0 ∧
      1 / 3 < invariantLineSolUpper C C₃ t 1 ∧
      invariantLineSolUpper C C₃ t 1 < 1 ∧
      HasDerivAt (invariantLineSolUpper C C₃)
        (invariantLineSystemField (invariantLineSolUpper C C₃ t)) t := by
  have he1_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have he1_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2_eq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [show -2 * t = (2 : ℕ) * (-t) by push_cast; ring, Real.exp_nat_mul]
  have he2_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have he2_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hce_pos : 0 < C * Real.exp (-2 * t) := mul_pos hC0 he2_pos
  have hce_lt : C * Real.exp (-2 * t) < 1 := by nlinarith
  have hden_pos : 0 < 3 - C * Real.exp (-2 * t) := by linarith
  have hv_gt : 1 / 3 < invariantLineSolUpper C C₃ t 1 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    linarith
  have hv_lt : invariantLineSolUpper C C₃ t 1 < 1 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_one hden_pos]
    linarith
  have hx0_nonneg : 0 ≤ invariantLineSolUpper C C₃ t 0 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_zero]
    have hc3_mul : (8 * C / (3 * (3 - C)) - 1 / 3) * Real.exp (-t) ≤ C₃ * Real.exp (-t) :=
      mul_le_mul_of_nonneg_right hC3 he1_pos.le
    have hbase : 0 ≤ 1 / 3 - (8 * C * Real.exp (-2 * t)) / (3 * (3 - C * Real.exp (-2 * t))) +
        (8 * C / (3 * (3 - C)) - 1 / 3) * Real.exp (-t) := by
      rw [he2_eq]
      set e : ℝ := Real.exp (-t)
      have hden1 : 0 < 3 - C * e ^ 2 := by
        rw [← he2_eq]; exact hden_pos
      have hden2 : 0 < 3 - C := by linarith
      have hden3 : 0 < 3 + C * e := by positivity
      have hnum_nonneg :
          0 ≤ (1 - e) * ((3 - C * e ^ 2) * (3 - C) + 8 * C * e * (3 + C * e)) := by
        have h1e : 0 ≤ 1 - e := by linarith
        have hpos_br : 0 < (3 - C * e ^ 2) * (3 - C) + 8 * C * e * (3 + C * e) := by
          positivity
        exact mul_nonneg h1e hpos_br.le
      have hdiff_eq :
          1 / 3 - (8 * C * e ^ 2) / (3 * (3 - C * e ^ 2)) +
            (8 * C / (3 * (3 - C)) - 1 / 3) * e =
          ((1 - e) * ((3 - C * e ^ 2) * (3 - C) + 8 * C * e * (3 + C * e))) /
            (3 * (3 - C * e ^ 2) * (3 - C)) := by
        field_simp [hden1.ne', hden2.ne']
        ring
      rw [hdiff_eq]
      exact div_nonneg hnum_nonneg (by positivity)
    linarith
  exact ⟨hx0_nonneg, hv_gt, hv_lt, hasDerivAt_invariantLineSolUpper C C₃ t hden_pos.ne'⟩

private lemma contDiff_coord_finThree (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin 3 → ℝ ↦ x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).contDiff

private lemma locallyLipschitzOn_invariantLineSystemField :
    LocallyLipschitzOn Set.univ invariantLineSystemField := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) invariantLineSystemField := by
    refine contDiff_pi.mpr fun k ↦ ?_
    have h0 := contDiff_coord_finThree 0
    have h1 := contDiff_coord_finThree 1
    have h2 := contDiff_coord_finThree 2
    fin_cases k
    · change ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 3 → ℝ ↦
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - 2 * x 1 + x 2 + 1 / 2
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) fun x : Fin 3 → ℝ ↦
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 + x 1 - 2 * x 2 + 1 / 2
      fun_prop
  intro x _
  have h1 : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  obtain ⟨K, U, hU, hK⟩ := (hcd.of_le h1).contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Invariance of the diagonal plane `x₁ = x₂` under system `(10)`: any local forward ODE
solution starting with `x₀ 1 = x₀ 2` satisfies `x t 1 = x t 2` on `[0, T]`. -/
theorem coord_one_eq_two_of_isLocalForwardODESol_invariantLineSystemField {x₀ : Fin 3 → ℝ}
    {T : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T x)
    (h12 : x₀ 1 = x₀ 2) :
    ∀ t ∈ Set.Icc 0 T, x t 1 = x t 2 := by
  let y : ℝ → Fin 3 → ℝ := fun t ↦ ![x t 0, x t 2, x t 1]
  have hy0 : y 0 = x₀ := by
    ext i
    fin_cases i
    · simp [y, hx.apply_zero]
    · simp [y, hx.apply_zero, h12]
    · simp [y, hx.apply_zero, h12]
  have hy : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T y := by
    refine ⟨hx.nonneg, hy0, fun _ _ ↦ Set.mem_univ _, fun t ht ↦ ?_⟩
    rw [hasDerivWithinAt_pi]
    have hx_i := hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt ht)
    intro k
    fin_cases k
    · refine (hx_i 0).congr_deriv ?_
      change (1 / 2 : ℝ) * x t 1 ^ 2 + (1 / 2 : ℝ) * x t 2 ^ 2 + 2 * x t 1 * x t 2 - x t 0 =
        (1 / 2 : ℝ) * x t 2 ^ 2 + (1 / 2 : ℝ) * x t 1 ^ 2 + 2 * x t 2 * x t 1 - x t 0
      ring
    · refine (hx_i 2).congr_deriv ?_
      change -x t 1 ^ 2 + (1 / 2 : ℝ) * x t 2 ^ 2 - x t 1 * x t 2 + x t 1 - 2 * x t 2 + 1 / 2 =
        (1 / 2 : ℝ) * x t 2 ^ 2 - x t 1 ^ 2 - x t 2 * x t 1 - 2 * x t 2 + x t 1 + 1 / 2
      ring
    · refine (hx_i 1).congr_deriv ?_
      change (1 / 2 : ℝ) * x t 1 ^ 2 - x t 2 ^ 2 - x t 1 * x t 2 - 2 * x t 1 + x t 2 + 1 / 2 =
        -x t 2 ^ 2 + (1 / 2 : ℝ) * x t 1 ^ 2 - x t 2 * x t 1 + x t 2 - 2 * x t 1 + 1 / 2
      ring
  intro t ht
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_invariantLineSystemField
    hx hy ht
  have h1 := congrFun heq 1
  simpa [y] using h1

/-- Cauchy-problem uniqueness and representation in the lower invariant strip: every local forward
ODE solution of system `(10)` starting at `x₀` with `x₀ 1 = x₀ 2` and `0 < x₀ 1 < 1/3` coincides
on `[0, T]` with `invariantLineSolLower ((1 - 3 * x₀ 1) / (1 + x₀ 1)) (x₀ 0 + 2 * x₀ 1 - 1)`. -/
theorem eq_invariantLineSolLower_of_isLocalForwardODESol {x₀ : Fin 3 → ℝ} {T : ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T x)
    (h12 : x₀ 1 = x₀ 2) (hpos : 0 < x₀ 1) (hlt : x₀ 1 < 1 / 3) :
    ∀ t ∈ Set.Icc 0 T,
      x t = invariantLineSolLower ((1 - 3 * x₀ 1) / (1 + x₀ 1)) (x₀ 0 + 2 * x₀ 1 - 1) t := by
  let C : ℝ := (1 - 3 * x₀ 1) / (1 + x₀ 1)
  let C₂ : ℝ := x₀ 0 + 2 * x₀ 1 - 1
  have h1x : 0 < 1 + x₀ 1 := by linarith
  have hC_pos : 0 < C := div_pos (by linarith) h1x
  have hC_lt : C < 1 := by
    dsimp [C]
    rw [div_lt_one h1x]
    linarith
  have hden : ∀ t : ℝ, 0 ≤ t → 3 + C * Real.exp (-2 * t) ≠ 0 := fun t ht ↦ by
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hce_pos : 0 < C * Real.exp (-2 * t) := mul_pos hC_pos hexp_pos
    linarith
  have hy1 : invariantLineSolLower C C₂ 0 1 = x₀ 1 := by
    simp only [invariantLineSolLower_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
      Real.exp_zero, mul_one, C]
    field_simp [h1x.ne']
    ring
  have hy0 : invariantLineSolLower C C₂ 0 = x₀ := by
    have hsum0 := sum_invariantLineSolLower C C₂ 0 (hden 0 le_rfl)
    rw [Fin.sum_univ_three] at hsum0
    have hy2 : invariantLineSolLower C C₂ 0 2 = x₀ 1 := hy1
    have hy0_coord : invariantLineSolLower C C₂ 0 0 = x₀ 0 := by
      have hC2 : C₂ = x₀ 0 + 2 * x₀ 1 - 1 := rfl
      rw [neg_zero, Real.exp_zero, mul_one, hC2] at hsum0
      linarith
    ext i
    fin_cases i
    · exact hy0_coord
    · exact hy1
    · exact hy2.trans h12
  have hy : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T
      (invariantLineSolLower C C₂) :=
    ⟨hx.nonneg, hy0, fun _ _ ↦ Set.mem_univ _,
      fun t ht ↦ (hasDerivAt_invariantLineSolLower C C₂ t (hden t ht.1)).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_invariantLineSystemField hx hy

/-- Cauchy-problem uniqueness and representation in the upper invariant strip: every local forward
ODE solution of system `(10)` starting at `x₀` with `x₀ 1 = x₀ 2` and `1/3 < x₀ 1 < 1` coincides
on `[0, T]` with `invariantLineSolUpper ((3 * x₀ 1 - 1) / (1 + x₀ 1)) (x₀ 0 + 2 * x₀ 1 - 1)`. -/
theorem eq_invariantLineSolUpper_of_isLocalForwardODESol {x₀ : Fin 3 → ℝ} {T : ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T x)
    (h12 : x₀ 1 = x₀ 2) (hgt : 1 / 3 < x₀ 1) (hlt : x₀ 1 < 1) :
    ∀ t ∈ Set.Icc 0 T,
      x t = invariantLineSolUpper ((3 * x₀ 1 - 1) / (1 + x₀ 1)) (x₀ 0 + 2 * x₀ 1 - 1) t := by
  let C : ℝ := (3 * x₀ 1 - 1) / (1 + x₀ 1)
  let C₃ : ℝ := x₀ 0 + 2 * x₀ 1 - 1
  have h1x : 0 < 1 + x₀ 1 := by linarith
  have hC_pos : 0 < C := div_pos (by linarith) h1x
  have hC_lt : C < 1 := by
    dsimp [C]
    rw [div_lt_one h1x]
    linarith
  have hden : ∀ t : ℝ, 0 ≤ t → 3 - C * Real.exp (-2 * t) ≠ 0 := fun t ht ↦ by
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hce_lt : C * Real.exp (-2 * t) < 1 := by nlinarith
    linarith
  have hy1 : invariantLineSolUpper C C₃ 0 1 = x₀ 1 := by
    simp only [invariantLineSolUpper_apply, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero,
      Real.exp_zero, mul_one, C]
    field_simp [h1x.ne']
    ring
  have hy0 : invariantLineSolUpper C C₃ 0 = x₀ := by
    have hsum0 := sum_invariantLineSolUpper C C₃ 0 (hden 0 le_rfl)
    rw [Fin.sum_univ_three] at hsum0
    have hy2 : invariantLineSolUpper C C₃ 0 2 = x₀ 1 := hy1
    have hy0_coord : invariantLineSolUpper C C₃ 0 0 = x₀ 0 := by
      have hC3 : C₃ = x₀ 0 + 2 * x₀ 1 - 1 := rfl
      rw [neg_zero, Real.exp_zero, mul_one, hC3] at hsum0
      linarith
    ext i
    fin_cases i
    · exact hy0_coord
    · exact hy1
    · exact hy2.trans h12
  have hy : ODE.IsLocalForwardODESol invariantLineSystemField Set.univ x₀ T
      (invariantLineSolUpper C C₃) :=
    ⟨hx.nonneg, hy0, fun _ _ ↦ Set.mem_univ _,
      fun t ht ↦ (hasDerivAt_invariantLineSolUpper C C₃ t (hden t ht.1)).hasDerivWithinAt⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_invariantLineSystemField hx hy

/-- Exact exponential decay of the off-simplex deviation along `(12)`:
`‖invariantLineSolLower C C₂ t - invariantLineSolLower C 0 t‖ = |C₂| * exp (-t)`. -/
theorem norm_invariantLineSolLower_sub_simplex_eq (C C₂ t : ℝ) :
    ‖invariantLineSolLower C C₂ t - invariantLineSolLower C 0 t‖ = |C₂| * Real.exp (-t) := by
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg C₂) hexp_pos.le)]
    intro i
    fin_cases i
    · change |(1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          C₂ * Real.exp (-t)) -
        (1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          0 * Real.exp (-t))| ≤ |C₂| * Real.exp (-t)
      rw [zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_pos hexp_pos]
    · change |(1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) -
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))| ≤ |C₂| * Real.exp (-t)
      rw [sub_self, abs_zero]
      positivity
    · change |(1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) -
        (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t))| ≤ |C₂| * Real.exp (-t)
      rw [sub_self, abs_zero]
      positivity
  · have h0 := norm_le_pi_norm (invariantLineSolLower C C₂ t - invariantLineSolLower C 0 t) 0
    have heq : ‖(invariantLineSolLower C C₂ t - invariantLineSolLower C 0 t) 0‖ =
        |C₂| * Real.exp (-t) := by
      change |(1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          C₂ * Real.exp (-t)) -
        (1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
          0 * Real.exp (-t))| = |C₂| * Real.exp (-t)
      rw [zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_pos hexp_pos]
    rwa [heq] at h0

/-- Exact exponential decay of the off-simplex deviation along `(13)`:
`‖invariantLineSolUpper C C₃ t - invariantLineSolUpper C 0 t‖ = |C₃| * exp (-t)`. -/
theorem norm_invariantLineSolUpper_sub_simplex_eq (C C₃ t : ℝ) :
    ‖invariantLineSolUpper C C₃ t - invariantLineSolUpper C 0 t‖ = |C₃| * Real.exp (-t) := by
  rw [invariantLineSolUpper_eq_lower_neg, invariantLineSolUpper_eq_lower_neg]
  exact norm_invariantLineSolLower_sub_simplex_eq (-C) C₃ t

/-- Explicit exponential convergence bound toward `eqM2` along `(12)` for `|C| < 3` and `t ≥ 0`. -/
theorem norm_invariantLineSolLower_sub_eqM2_le {C : ℝ} (hC : |C| < 3) (C₂ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖invariantLineSolLower C C₂ t - eqM2‖ ≤
      (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t) := by
  have he1_pos : 0 < Real.exp (-t) := Real.exp_pos _
  have he1_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2_eq : Real.exp (-2 * t) = Real.exp (-t) ^ 2 := by
    rw [show -2 * t = (2 : ℕ) * (-t) by push_cast; ring, Real.exp_nat_mul]
  have he2_le_e1 : Real.exp (-2 * t) ≤ Real.exp (-t) := by
    rw [he2_eq]; nlinarith
  have he2_le : Real.exp (-2 * t) ≤ 1 := he2_le_e1.trans he1_le
  have hden_ge : 3 - |C| ≤ |3 + C * Real.exp (-2 * t)| := by
    have htri := abs_sub_abs_le_abs_sub (3 : ℝ) (-(C * Real.exp (-2 * t)))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_neg, abs_mul,
      abs_of_pos (Real.exp_pos _), sub_neg_eq_add] at htri
    have hce : |C| * Real.exp (-2 * t) ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) he2_le
    linarith
  have hden_pos : 0 < 3 - |C| := by linarith
  have hden_ne : 3 + C * Real.exp (-2 * t) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hden_ge
    linarith
  have hbound_nonneg : 0 ≤ (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t) := by
    positivity
  rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
  intro i
  fin_cases i
  · change |(1 / 3 + (8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) +
        C₂ * Real.exp (-t)) - 1 / 3| ≤
      (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t)
    rw [add_assoc, add_sub_cancel_left]
    have htri := abs_add_le
      ((8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t)))) (C₂ * Real.exp (-t))
    have hterm1 : |(8 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t)))| ≤
        (8 * |C| / (3 * (3 - |C|))) * Real.exp (-t) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc 8 * |C| * Real.exp (-2 * t) / (3 * |3 + C * Real.exp (-2 * t)|)
          ≤ 8 * |C| * Real.exp (-t) / (3 * |3 + C * Real.exp (-2 * t)|) := by
            gcongr
        _ ≤ 8 * |C| * Real.exp (-t) / (3 * (3 - |C|)) := by
            gcongr
        _ = (8 * |C| / (3 * (3 - |C|))) * Real.exp (-t) := by ring
    have hterm2 : |C₂ * Real.exp (-t)| = |C₂| * Real.exp (-t) := by
      rw [abs_mul, abs_of_pos he1_pos]
    linarith
  · change |(1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) - 1 / 3| ≤
      (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t)
    have hdiff : (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) - 1 / 3 =
        -(4 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 + C * E
      have hu : u ≠ 0 := hden_ne
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, neg_div, abs_neg, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 4 * |C| * Real.exp (-2 * t) / (3 * |3 + C * Real.exp (-2 * t)|)
        ≤ 8 * |C| * Real.exp (-t) / (3 * |3 + C * Real.exp (-2 * t)|) := by
          gcongr
          linarith [abs_nonneg C]
      _ ≤ 8 * |C| * Real.exp (-t) / (3 * (3 - |C|)) := by
          gcongr
      _ = (8 * |C| / (3 * (3 - |C|))) * Real.exp (-t) := by ring
      _ ≤ (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg C₂)) he1_pos.le
  · change |(1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) - 1 / 3| ≤
      (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t)
    have hdiff : (1 - C * Real.exp (-2 * t)) / (3 + C * Real.exp (-2 * t)) - 1 / 3 =
        -(4 * C * Real.exp (-2 * t)) / (3 * (3 + C * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 + C * E
      have hu : u ≠ 0 := hden_ne
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, neg_div, abs_neg, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (Real.exp_pos _),
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    calc 4 * |C| * Real.exp (-2 * t) / (3 * |3 + C * Real.exp (-2 * t)|)
        ≤ 8 * |C| * Real.exp (-t) / (3 * |3 + C * Real.exp (-2 * t)|) := by
          gcongr
          linarith [abs_nonneg C]
      _ ≤ 8 * |C| * Real.exp (-t) / (3 * (3 - |C|)) := by
          gcongr
      _ = (8 * |C| / (3 * (3 - |C|))) * Real.exp (-t) := by ring
      _ ≤ (8 * |C| / (3 * (3 - |C|)) + |C₂|) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg C₂)) he1_pos.le

/-- Explicit exponential convergence bound toward `eqM2` along `(13)` for `|C| < 3` and `t ≥ 0`. -/
theorem norm_invariantLineSolUpper_sub_eqM2_le {C : ℝ} (hC : |C| < 3) (C₃ : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    ‖invariantLineSolUpper C C₃ t - eqM2‖ ≤
      (8 * |C| / (3 * (3 - |C|)) + |C₃|) * Real.exp (-t) := by
  rw [invariantLineSolUpper_eq_lower_neg]
  have hC' : |-C| < 3 := by rwa [abs_neg]
  have h := norm_invariantLineSolLower_sub_eqM2_le hC' C₃ ht
  rwa [abs_neg] at h

/-- Both closed-form families `(12)` and `(13)` converge exponentially fast to `eqM2` as `t → +∞`
for all `C, C₂, C₃ : ℝ`. -/
theorem tendsto_invariantLineSol_atTop (C C₂ C₃ : ℝ) :
    Tendsto (invariantLineSolLower C C₂) atTop (𝓝 eqM2) ∧
      Tendsto (invariantLineSolUpper C C₃) atTop (𝓝 eqM2) := by
  have hlow : ∀ C' C₂' : ℝ, Tendsto (invariantLineSolLower C' C₂') atTop (𝓝 eqM2) := by
    intro C' C₂'
    have he2 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    have he1 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hden : Tendsto (fun t : ℝ ↦ 3 + C' * Real.exp (-2 * t)) atTop (𝓝 3) := by
      simpa using tendsto_const_nhds.add (he2.const_mul C')
    have hv : Tendsto (fun t : ℝ ↦ (1 - C' * Real.exp (-2 * t)) / (3 + C' * Real.exp (-2 * t)))
        atTop (𝓝 (1 / 3)) := by
      have hnum1 : Tendsto (fun t : ℝ ↦ 1 - C' * Real.exp (-2 * t)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (he2.const_mul C')
      exact hnum1.div hden (by norm_num)
    have hq : Tendsto
        (fun t : ℝ ↦ (8 * C' * Real.exp (-2 * t)) / (3 * (3 + C' * Real.exp (-2 * t))))
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun t : ℝ ↦ 8 * C' * Real.exp (-2 * t)) atTop (𝓝 0) := by
        simpa using he2.const_mul (8 * C')
      have hden3 : Tendsto (fun t : ℝ ↦ 3 * (3 + C' * Real.exp (-2 * t))) atTop (𝓝 9) := by
        simpa [show (3 : ℝ) * 3 = 9 by norm_num] using hden.const_mul 3
      convert hnum.div hden3 (by norm_num) using 1
      simp
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · simpa [invariantLineSolLower_apply, eqM2_apply] using
        (tendsto_const_nhds.add hq).add (he1.const_mul C₂')
    · simpa [invariantLineSolLower_apply, eqM2_apply] using hv
    · simpa [invariantLineSolLower_apply, eqM2_apply] using hv
  refine ⟨hlow C C₂, ?_⟩
  have hup : invariantLineSolUpper C C₃ = invariantLineSolLower (-C) C₃ :=
    funext fun t ↦ invariantLineSolUpper_eq_lower_neg C C₃ t
  rw [hup]
  exact hlow (-C) C₃

/-- Exact parameter specialization of `(12)` at `C = 1/5, C₂ = 0` matching the initial condition
`(0.5, 0.25, 0.25)` of Figures 1 and 3–6, and of `(13)` at `C = 1/7, C₃ = 0` matching the
initial condition `(0.2, 0.4, 0.4)` of Figure 2. -/
theorem invariantLineSol_benchmarks :
    invariantLineSolLower (1 / 5) 0 0 = ![1 / 2, 1 / 4, 1 / 4] ∧
      invariantLineSolUpper (1 / 7) 0 0 = ![1 / 5, 2 / 5, 2 / 5] := by
  refine ⟨?_, ?_⟩
  · ext i; fin_cases i <;> simp [invariantLineSolLower_apply] <;> norm_num
  · ext i; fin_cases i <;> simp [invariantLineSolUpper_apply] <;> norm_num

private lemma exp_neg_two_mul_le_inv256 {t : ℝ} (ht : 4 ≤ t) :
    Real.exp (-2 * t) ≤ 1 / 256 := by
  have hpow : (256 : ℝ) ≤ Real.exp (2 * t) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have h8 : (256 : ℝ) ≤ Real.exp 8 := by
      calc (256 : ℝ) = 2 ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := by gcongr
        _ = Real.exp (8 * (1 : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
        _ = Real.exp 8 := by norm_num
    exact h8.trans (Real.exp_le_exp.mpr (by linarith))
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

/-- Rigorous analytical bound matching the numerical comparison in Figures 1 and 3–6: for `t ≥ 4`,
the closed-form solution `(12)` with `C = 1/5, C₂ = 0` stays within `1 / 1000` of `eqM2`. -/
theorem invariantLineSolLower_fig1_close_to_eqM2 {t : ℝ} (ht : 4 ≤ t) :
    ‖invariantLineSolLower (1 / 5) 0 t - eqM2‖ < 1 / 1000 := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 / 256 := exp_neg_two_mul_le_inv256 ht
  have hden_ge9 : (9 : ℝ) ≤ 3 * (3 + (1 / 5) * Real.exp (-2 * t)) := by linarith
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 1000)]
  intro i
  fin_cases i
  · change |(1 / 3 + (8 * (1 / 5 : ℝ) * Real.exp (-2 * t)) /
        (3 * (3 + (1 / 5) * Real.exp (-2 * t))) + 0 * Real.exp (-t)) - 1 / 3| < 1 / 1000
    rw [zero_mul, add_zero, add_sub_cancel_left, abs_of_pos (by positivity)]
    have hnum_le : 8 * (1 / 5 : ℝ) * Real.exp (-2 * t) ≤ 8 / 1280 := by linarith
    calc 8 * (1 / 5 : ℝ) * Real.exp (-2 * t) / (3 * (3 + (1 / 5) * Real.exp (-2 * t)))
        ≤ (8 / 1280) / (3 * (3 + (1 / 5) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (8 / 1280) / 9 :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 / 1280 by norm_num)
            (show (0 : ℝ) < 9 by norm_num) hden_ge9
      _ < 1 / 1000 := by norm_num
  · change |(1 - (1 / 5 : ℝ) * Real.exp (-2 * t)) /
        (3 + (1 / 5) * Real.exp (-2 * t)) - 1 / 3| < 1 / 1000
    have hdiff : (1 - (1 / 5 : ℝ) * Real.exp (-2 * t)) / (3 + (1 / 5) * Real.exp (-2 * t)) - 1 / 3 =
        -(4 * (1 / 5 : ℝ) * Real.exp (-2 * t)) / (3 * (3 + (1 / 5) * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 + (1 / 5) * E
      have hu : u ≠ 0 := by linarith
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, neg_div, abs_neg, abs_of_pos (by positivity)]
    have hnum_le : 4 * (1 / 5 : ℝ) * Real.exp (-2 * t) ≤ 4 / 1280 := by linarith
    calc 4 * (1 / 5 : ℝ) * Real.exp (-2 * t) / (3 * (3 + (1 / 5) * Real.exp (-2 * t)))
        ≤ (4 / 1280) / (3 * (3 + (1 / 5) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (4 / 1280) / 9 :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 / 1280 by norm_num)
            (show (0 : ℝ) < 9 by norm_num) hden_ge9
      _ < 1 / 1000 := by norm_num
  · change |(1 - (1 / 5 : ℝ) * Real.exp (-2 * t)) /
        (3 + (1 / 5) * Real.exp (-2 * t)) - 1 / 3| < 1 / 1000
    have hdiff : (1 - (1 / 5 : ℝ) * Real.exp (-2 * t)) / (3 + (1 / 5) * Real.exp (-2 * t)) - 1 / 3 =
        -(4 * (1 / 5 : ℝ) * Real.exp (-2 * t)) / (3 * (3 + (1 / 5) * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 + (1 / 5) * E
      have hu : u ≠ 0 := by linarith
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, neg_div, abs_neg, abs_of_pos (by positivity)]
    have hnum_le : 4 * (1 / 5 : ℝ) * Real.exp (-2 * t) ≤ 4 / 1280 := by linarith
    calc 4 * (1 / 5 : ℝ) * Real.exp (-2 * t) / (3 * (3 + (1 / 5) * Real.exp (-2 * t)))
        ≤ (4 / 1280) / (3 * (3 + (1 / 5) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (4 / 1280) / 9 :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 / 1280 by norm_num)
            (show (0 : ℝ) < 9 by norm_num) hden_ge9
      _ < 1 / 1000 := by norm_num

/-- Rigorous analytical bound matching the numerical comparison in Figure 2: for `t ≥ 4`,
the closed-form solution `(13)` with `C = 1/7, C₃ = 0` stays within `1 / 1000` of `eqM2`. -/
theorem invariantLineSolUpper_fig2_close_to_eqM2 {t : ℝ} (ht : 4 ≤ t) :
    ‖invariantLineSolUpper (1 / 7) 0 t - eqM2‖ < 1 / 1000 := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-2 * t) ≤ 1 / 256 := exp_neg_two_mul_le_inv256 ht
  have hden_pos : 0 < 3 - (1 / 7) * Real.exp (-2 * t) := by linarith
  have hden_ge : (60 / 7 : ℝ) ≤ 3 * (3 - (1 / 7) * Real.exp (-2 * t)) := by linarith
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 1000)]
  intro i
  fin_cases i
  · change |(1 / 3 - (8 * (1 / 7 : ℝ) * Real.exp (-2 * t)) /
        (3 * (3 - (1 / 7) * Real.exp (-2 * t))) + 0 * Real.exp (-t)) - 1 / 3| < 1 / 1000
    rw [zero_mul, add_zero, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
    have hnum_le : 8 * (1 / 7 : ℝ) * Real.exp (-2 * t) ≤ 8 / (7 * 256) := by linarith
    calc 8 * (1 / 7 : ℝ) * Real.exp (-2 * t) / (3 * (3 - (1 / 7) * Real.exp (-2 * t)))
        ≤ (8 / (7 * 256)) / (3 * (3 - (1 / 7) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (8 / (7 * 256)) / (60 / 7) :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 / (7 * 256) by norm_num)
            (show (0 : ℝ) < 60 / 7 by norm_num) hden_ge
      _ < 1 / 1000 := by norm_num
  · change |(1 + (1 / 7 : ℝ) * Real.exp (-2 * t)) /
        (3 - (1 / 7) * Real.exp (-2 * t)) - 1 / 3| < 1 / 1000
    have hdiff : (1 + (1 / 7 : ℝ) * Real.exp (-2 * t)) / (3 - (1 / 7) * Real.exp (-2 * t)) - 1 / 3 =
        (4 * (1 / 7 : ℝ) * Real.exp (-2 * t)) / (3 * (3 - (1 / 7) * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 - (1 / 7) * E
      have hu : u ≠ 0 := by linarith
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, abs_of_pos (by positivity)]
    have hnum_le : 4 * (1 / 7 : ℝ) * Real.exp (-2 * t) ≤ 4 / (7 * 256) := by linarith
    calc 4 * (1 / 7 : ℝ) * Real.exp (-2 * t) / (3 * (3 - (1 / 7) * Real.exp (-2 * t)))
        ≤ (4 / (7 * 256)) / (3 * (3 - (1 / 7) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (4 / (7 * 256)) / (60 / 7) :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 / (7 * 256) by norm_num)
            (show (0 : ℝ) < 60 / 7 by norm_num) hden_ge
      _ < 1 / 1000 := by norm_num
  · change |(1 + (1 / 7 : ℝ) * Real.exp (-2 * t)) /
        (3 - (1 / 7) * Real.exp (-2 * t)) - 1 / 3| < 1 / 1000
    have hdiff : (1 + (1 / 7 : ℝ) * Real.exp (-2 * t)) / (3 - (1 / 7) * Real.exp (-2 * t)) - 1 / 3 =
        (4 * (1 / 7 : ℝ) * Real.exp (-2 * t)) / (3 * (3 - (1 / 7) * Real.exp (-2 * t))) := by
      set E : ℝ := Real.exp (-2 * t)
      set u : ℝ := 3 - (1 / 7) * E
      have hu : u ≠ 0 := by linarith
      field_simp [hu]
      dsimp [u]
      ring
    rw [hdiff, abs_of_pos (by positivity)]
    have hnum_le : 4 * (1 / 7 : ℝ) * Real.exp (-2 * t) ≤ 4 / (7 * 256) := by linarith
    calc 4 * (1 / 7 : ℝ) * Real.exp (-2 * t) / (3 * (3 - (1 / 7) * Real.exp (-2 * t)))
        ≤ (4 / (7 * 256)) / (3 * (3 - (1 / 7) * Real.exp (-2 * t))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (4 / (7 * 256)) / (60 / 7) :=
          div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 4 / (7 * 256) by norm_num)
            (show (0 : ℝ) < 60 / 7 by norm_num) hden_ge
      _ < 1 / 1000 := by norm_num

end ClosedFormSolutions

/-! ### 3. Full Diagonal x₀ = x₁ = x₂ = X, ODE (14), and Solution (15) -/

section FullDiagonal

/-- Vector field `X ↦ 3 * X^2 - X` of the diagonal ODE `(14)` along `x₀ = x₁ = x₂ = X`. -/
@[expose] def diagonalOdeField (X : ℝ) : ℝ := 3 * X ^ 2 - X

theorem diagonalOdeField_def : diagonalOdeField = fun X : ℝ ↦ 3 * X ^ 2 - X := rfl

@[simp, grind =]
theorem diagonalOdeField_apply (X : ℝ) : diagonalOdeField X = 3 * X ^ 2 - X := rfl

/-- Closed-form family `X(t) = 1 / (3 - C * exp t)` of solutions `(15)` to equation `(14)`. -/
@[expose] noncomputable def diagonalSol (C t : ℝ) : ℝ := 1 / (3 - C * Real.exp t)

theorem diagonalSol_def : diagonalSol = fun C t : ℝ ↦ 1 / (3 - C * Real.exp t) := rfl

@[simp, grind =]
theorem diagonalSol_apply (C t : ℝ) : diagonalSol C t = 1 / (3 - C * Real.exp t) := rfl

/-- Setting `C = 0` in `diagonalSol` produces the constant equilibrium `X ≡ 1 / 3`. -/
theorem diagonalSol_zero (t : ℝ) : diagonalSol 0 t = 1 / 3 := by
  simp [diagonalSol_apply]

/-- Wherever `3 - C * exp t ≠ 0`, `diagonalSol C` solves `X' = 3 * X^2 - X`. -/
theorem hasDerivAt_diagonalSol {C t : ℝ} (hden : 3 - C * Real.exp t ≠ 0) :
    HasDerivAt (diagonalSol C) (diagonalOdeField (diagonalSol C t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 3 - C * Real.exp s) (-C * Real.exp t) t :=
    ((hasDerivAt_const t (3 : ℝ)).sub ((Real.hasDerivAt_exp t).const_mul C)).congr_deriv
      (by ring)
  refine ((hasDerivAt_const t (1 : ℝ)).div hd hden).congr_deriv ?_
  simp only [diagonalOdeField_apply, diagonalSol_apply]
  field_simp [hden]
  ring

/-- The equilibria of equation `(14)` are `X = 0` and `X = 1/3`. -/
theorem diagonalOdeField_eq_zero_iff (X : ℝ) : diagonalOdeField X = 0 ↔ X = 0 ∨ X = 1 / 3 := by
  rw [diagonalOdeField_apply, show 3 * X ^ 2 - X = X * (3 * X - 1) by ring, mul_eq_zero,
    sub_eq_zero]
  constructor
  · rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (by norm_num)

/-- Sign decomposition of `diagonalOdeField` across the five phase curves of `(14)`:
strictly positive on `(-∞, 0)` and `(1/3, +∞)`, and strictly negative on `(0, 1/3)`. -/
theorem diagonalOdeField_sign_cases (X : ℝ) :
    (X < 0 → 0 < diagonalOdeField X) ∧
      (0 < X → X < 1 / 3 → diagonalOdeField X < 0) ∧
      (1 / 3 < X → 0 < diagonalOdeField X) := by
  have hfac : diagonalOdeField X = X * (3 * X - 1) := by
    rw [diagonalOdeField_apply]; ring
  refine ⟨fun h ↦ ?_, fun h1 h2 ↦ ?_, fun h ↦ ?_⟩
  · rw [hfac]; nlinarith
  · rw [hfac]; nlinarith
  · rw [hfac]; nlinarith

/-- Phase-curve interval bounds for `(15)`: `0 < X(t) < 1/3` for `C < 0`, `1/3 < X(t)` for
`C > 0` and `t < Real.log (3 / C)`, and `X(t) < 0` for `C > 0` and `Real.log (3 / C) < t`. -/
theorem diagonalSol_phase_bounds :
    (∀ {C : ℝ}, C < 0 → ∀ t : ℝ, 0 < diagonalSol C t ∧ diagonalSol C t < 1 / 3) ∧
      (∀ {C t : ℝ}, 0 < C → t < Real.log (3 / C) → 1 / 3 < diagonalSol C t) ∧
      (∀ {C t : ℝ}, 0 < C → Real.log (3 / C) < t → diagonalSol C t < 0) := by
  refine ⟨fun {C} hC t ↦ ?_, fun {C t} hC ht ↦ ?_, fun {C t} hC ht ↦ ?_⟩
  · have hce : C * Real.exp t < 0 := mul_neg_of_neg_of_pos hC (Real.exp_pos t)
    refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
    rw [diagonalSol_apply, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · have hlt : Real.exp t < 3 / C := by
      rw [← Real.exp_log (div_pos (by norm_num) hC)]
      exact Real.exp_lt_exp.mpr ht
    have hce : C * Real.exp t < 3 := (lt_div_iff₀' hC).mp hlt
    have hce_pos : 0 < C * Real.exp t := mul_pos hC (Real.exp_pos t)
    rw [diagonalSol_apply, div_lt_div_iff₀ (by norm_num) (by linarith)]
    linarith
  · have hgt : 3 / C < Real.exp t := by
      rw [← Real.exp_log (div_pos (by norm_num) hC)]
      exact Real.exp_lt_exp.mpr ht
    have hce : 3 < C * Real.exp t := (div_lt_iff₀' hC).mp hgt
    rw [diagonalSol_apply]
    exact div_neg_of_pos_of_neg zero_lt_one (by linarith)

/-- `X = 0` is a locally asymptotically stable equilibrium of equation `(14)`. -/
theorem isLocallyAsymptoticallyStable_diagonalOdeField_zero :
    ODE.IsLocallyAsymptoticallyStable diagonalOdeField 0 :=
  isLocallyAsymptoticallyStable_real_of_quad_decay (r := 1 / 6) (μ := 1)
    (by norm_num [diagonalOdeField_apply]) (by norm_num) (by norm_num) fun u hu ↦ by
      rw [sub_zero] at hu ⊢
      have hle := (abs_le.mp hu).2
      rw [diagonalOdeField_apply]
      nlinarith [sq_nonneg u]

/-- `X = 1 / 3` is an unstable equilibrium of equation `(14)`. -/
theorem not_isLyapunovStable_diagonalOdeField_one_third :
    ¬ ODE.IsLyapunovStable diagonalOdeField (1 / 3) := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 (1 / 6) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 12)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_le : s ≤ 1 / 12 := min_le_right _ _
  let C : ℝ := -(9 * s) / (1 - 3 * s)
  have h13s : 0 < 1 - 3 * s := by linarith
  have hC_neg : C < 0 := div_neg_of_neg_of_pos (by linarith) h13s
  let T : ℝ := Real.log ((1 - 3 * s) / (3 * s))
  have hratio_gt_1 : 1 < (1 - 3 * s) / (3 * s) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hT_pos : 0 < T := Real.log_pos hratio_gt_1
  have hden : ∀ t : ℝ, 3 - C * Real.exp t ≠ 0 := fun t ↦ by
    have hce : C * Real.exp t < 0 := mul_neg_of_neg_of_pos hC_neg (Real.exp_pos t)
    linarith
  have hsol : ODE.IsLocalForwardODESol diagonalOdeField Set.univ (diagonalSol C 0) T
      (diagonalSol C) :=
    ⟨hT_pos.le, rfl, fun _ _ ↦ Set.mem_univ _,
      fun t _ ↦ (hasDerivAt_diagonalSol (hden t)).hasDerivWithinAt⟩
  have hX0 : diagonalSol C 0 = 1 / 3 - s := by
    simp only [diagonalSol_apply, Real.exp_zero, mul_one, C]
    field_simp [h13s.ne']
    ring
  have hinit_norm : ‖diagonalSol C 0 - 1 / 3‖ < δ := by
    rw [hX0, Real.norm_eq_abs]
    have hdiff : |1 / 3 - s - 1 / 3| = s := by
      rw [show 1 / 3 - s - 1 / 3 = -s by ring, abs_neg, abs_of_pos hs]
    rw [hdiff]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hT_norm := hδ_stab T hT_pos.le (diagonalSol C) hsol hinit_norm T ⟨hT_pos.le, le_rfl⟩
  have hexp_T : Real.exp T = (1 - 3 * s) / (3 * s) :=
    Real.exp_log (div_pos h13s (by linarith))
  have hXT : diagonalSol C T = 1 / 6 := by
    simp only [diagonalSol_apply, hexp_T, C]
    field_simp [h13s.ne', hs.ne']
    ring
  rw [hXT, Real.norm_eq_abs] at hT_norm
  norm_num at hT_norm

/-- Along the full diagonal `x 0 = x 1 ∧ x 1 = x 2`, any point `x ∈ Dynamics.simplex (Fin 3)` is
identically equal to the equilibrium `eqM2 = (1/3, 1/3, 1/3)`. -/
theorem eq_eqM2_of_mem_simplex_of_diagonal {x : Fin 3 → ℝ} (hx : x ∈ Dynamics.simplex (Fin 3))
    (h01 : x 0 = x 1) (h12 : x 1 = x 2) : x = eqM2 := by
  rw [mem_simplex_fin_three] at hx
  rcases hx with ⟨_, _, _, hsum⟩
  ext i
  fin_cases i <;> simp [eqM2_apply] <;> linarith

/-- Any global forward ODE solution of `rasulovField` starting on the full diagonal
`x₀ 0 = x₀ 1 = x₀ 2` inside `Dynamics.simplex (Fin 3)` starts at `eqM2` and remains identically
at rest (`x t = eqM2` for all `t ≥ 0`). -/
theorem eq_const_eqM2_of_isGlobalForwardODESol_diagonal_simplex {x₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x)
    (hx₀ : x₀ ∈ Dynamics.simplex (Fin 3)) (h01 : x₀ 0 = x₀ 1) (h12 : x₀ 1 = x₀ 2) :
    x₀ = eqM2 ∧ ∀ t ≥ 0, x t = eqM2 := by
  have hx₀_eq : x₀ = eqM2 := eq_eqM2_of_mem_simplex_of_diagonal hx₀ h01 h12
  refine ⟨hx₀_eq, fun t ht ↦ ?_⟩
  have hx_loc : ODE.IsLocalForwardODESol rasulovField Set.univ eqM2 t x := by
    rw [← hx₀_eq]
    exact hx.restrict_Icc ht
  have hconst : ODE.IsLocalForwardODESol rasulovField Set.univ eqM2 t (fun _ ↦ eqM2) :=
    ⟨ht, rfl, fun _ _ ↦ Set.mem_univ _, fun s _ ↦ by
      simpa [rasulovField_equilibria.2.1] using
        hasDerivWithinAt_const s (Set.Icc 0 t) eqM2⟩
  exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_rasulovField hx_loc hconst
    ⟨ht, le_rfl⟩

end FullDiagonal

end Papers.arxiv_2211_06186
