module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.Pontryagin
public import Papers.arxiv_2201_02021.PendulumLoops
public import Papers.arxiv_2201_02021.Symmetries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Optimality Conditions and Geometric Properties of Optimal Controls

This module formalizes the geometric optimality conditions of Section 3.1 and Appendix A
together with
the time-reversed identification between Pontryagin extremals and the parameterized system
Eq.--Eq. of Kun Wang, Zheng Chen, Han Wang, and Jun Li,
*Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target* (`arXiv:2201.02021v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02021.eq_zero_of_isExtremal_of_zero_deriv_zero`,
  `Papers.arxiv_2201_02021.not_zero_and_deriv_zero_of_isExtremal_of_dist_lt`:
  exponential uniqueness along Pontryagin extremals from a joint zero `(u(t̄), u'(t̄)) = (0, 0)`.
* `Papers.arxiv_2201_02021.lemma1_counterexample_on_boundary`,
  `Papers.arxiv_2201_02021.isFeasibleControl_reflect_collinear`,
  `Papers.arxiv_2201_02021.interior_velocity_not_collinear_of_optimal`,
  `Papers.arxiv_2201_02021.lemma1_repaired_interior_polar`,
  `Papers.arxiv_2201_02021.polarRadius_pos_on_Ico_of_optimal`,
  `Papers.arxiv_2201_02021.lemma1_repaired`:
  boundary counterexample and repaired forms of  under `r₀ < t_f`.
* `Papers.arxiv_2201_02021.IsExtremal.rotate`, `Papers.arxiv_2201_02021.IsExtremal.neg`,
  `Papers.arxiv_2201_02021.extremal_eq_paramTriple_rev`:
  symmetry closure of extremals and exact reversed correspondence with `paramTriple` / `paramU`.
* `Papers.arxiv_2201_02021.lemma2_counterexample_on_boundary`,
  `Papers.arxiv_2201_02021.lemma2_repaired`:
  boundary counterexample and repaired proof of  under `r₀ < t_f`.

## Source correspondence

* `main.tex`:
  * Section 3.1 (, Eq. , lines 226--235) and
    Appendix A (, lines 879--894):
    `lemma1_counterexample_on_boundary`, `isFeasibleControl_reflect_collinear`,
    `interior_velocity_not_collinear_of_optimal`, `lemma1_repaired_interior_polar`,
    `polarRadius_pos_on_Ico_of_optimal`, `lemma1_repaired`.
  * Section 3.1 (, lines 237--240) and Appendix A (lines 896--898):
    `lemma2_counterexample_on_boundary`, `extremal_eq_paramTriple_rev`, `lemma2_repaired`.
  * Section 3.3 (line 361): constant strict sign of `sinLookAngle` on `(0, t_f)` in
    `lemma1_repaired_interior_polar`.

## Formalization Notes

*  and  omit the strict interior-reachability
  assumption `r₀ < t_f` (when `r₀ = t_f`, the straight-line extremal `u ≡ 0` is optimal yet
  satisfies `|cos σ| = 1` and `u = 0` everywhere; see `lemma1_counterexample_on_boundary` and
  `lemma2_counterexample_on_boundary`).
* Appendix A's proof of  reflects `û = -u` without verifying
  collinearity-based target hit or excluding the boundary case `p_x' sin θ(t̄) - p_y' cos θ(t̄) = 0`
  where `û` can still be smooth; `interior_velocity_not_collinear_of_optimal` supplies the full
  exponential-uniqueness proof.
* Appendix A's proof of  asserts by collinearity of `(x(t₁), y(t₁))`,
  `(x(t₂), y(t₂))`, `(0, 0)` that `cos σ = ±1` at some `t̄ ∈ (t₁, t₂)`, which fails when one of
  the points hits `(0, 0)` (where `g(k s₁) = (-1)^(k+1) k ξ(s₁) sin β` has `ξ(s₁) = 0`). The
  repaired proof in `lemma2_repaired` handles both `ξ(s₁) = 0` and `ξ(s₁) ≠ 0` via the pendulum
  half-period `s₁` and intermediate value theorem for `paramD`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Exponential Uniqueness Along Extremals -/

/-- If a feasible control vanishes on all of `[0, t_f]`, then the initial polar radius equals
the fixed horizon `t_f`. -/
theorem polarRadius_eq_time_of_isFeasibleControl_of_eq_zero {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleControl t_f x₀ y₀ θ₀ u) (hu0 : ∀ t ∈ Icc 0 t_f, u t = 0) :
    polarRadius x₀ y₀ = t_f := by
  have hθ0 : ∀ s ∈ Icc 0 t_f, headingOf θ₀ u s = θ₀ := fun s hs ↦ by
    rw [headingOf_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr' ↦ by
      rw [uIcc_of_le hs.1] at hr'; exact hu0 r ⟨hr'.1, hr'.2.trans hs.2⟩,
      intervalIntegral.integral_zero, add_zero]
  have hx_eq : x₀ = -t_f * Real.cos θ₀ := by
    have hx := hu.posX
    rw [posXOf_def, intervalIntegral.integral_congr (g := fun _ ↦ Real.cos θ₀) fun s hs ↦ by
        rw [uIcc_of_le hu.pos.le] at hs; rw [hθ0 s hs],
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hx
    linarith
  have hy_eq : y₀ = -t_f * Real.sin θ₀ := by
    have hy := hu.posY
    rw [posYOf_def, intervalIntegral.integral_congr (g := fun _ ↦ Real.sin θ₀) fun s hs ↦ by
        rw [uIcc_of_le hu.pos.le] at hs; rw [hθ0 s hs],
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hy
    linarith
  rw [polarRadius_def, hx_eq, hy_eq,
    show (-t_f * Real.cos θ₀) ^ 2 + (-t_f * Real.sin θ₀) ^ 2 =
      t_f ^ 2 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) by ring,
    Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hu.pos.le]

/-- Exponential uniqueness for the costate ODE: if an extremal satisfies `u(t̄) = 0` and
`p_x sin θ(t̄) - p_y cos θ(t̄) = 0` at some `t̄ ∈ [0, t_f]`, then `u ≡ 0` on `[0, t_f]`. -/
theorem eq_zero_of_isExtremal_of_zero_deriv_zero {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) {tBar : ℝ} (htBar : tBar ∈ Icc 0 t_f)
    (hu0 : u tBar = 0)
    (hm0 : p_x * Real.sin (headingOf θ₀ u tBar) - p_y * Real.cos (headingOf θ₀ u tBar) = 0) :
    ∀ t ∈ Icc 0 t_f, u t = 0 := by
  have htf := hu.pos
  have hl2 : IsL2Control t_f u := isL2Control_of_continuousOn hu.cont
  let L : ℝ → ℝ := fun t ↦ p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t
  let M : ℝ → ℝ := fun t ↦ p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t)
  let f : ℝ → ℝ := fun t ↦ L t ^ 2 + M t ^ 2
  let K : ℝ → ℝ :=
    fun t ↦ 1 + p_x * Real.cos (headingOf θ₀ u t) + p_y * Real.sin (headingOf θ₀ u t)
  let C : ℝ := 1 + |p_x| + |p_y|
  have hL_eq : ∀ t ∈ Icc 0 t_f, L t = u t := fun t ht ↦ (hu.eq_control ht).symm
  have hθ_cont : ContinuousOn (headingOf θ₀ u) (Icc 0 t_f) :=
    continuousOn_headingOf htf.le θ₀ hl2
  have hL_cont : ContinuousOn L (Icc 0 t_f) :=
    (continuousOn_const.mul (continuousOn_posYOf htf.le y₀ θ₀ hl2)).sub
      (continuousOn_const.mul (continuousOn_posXOf htf.le x₀ θ₀ hl2))
  have hM_cont : ContinuousOn M (Icc 0 t_f) :=
    (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_cont)).sub
      (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_cont))
  have hf_cont : ContinuousOn f (Icc 0 t_f) := (hL_cont.pow 2).add (hM_cont.pow 2)
  have hf_deriv : ∀ t ∈ Ioo 0 t_f, HasDerivAt f (2 * L t * M t * K t) t := fun t ht ↦ by
    have hdL : HasDerivAt L (M t) t :=
      ((posYOf_hasDerivAt htf y₀ θ₀ hl2 ht).const_mul p_x).sub
        ((posXOf_hasDerivAt htf x₀ θ₀ hl2 ht).const_mul p_y)
    have hdθ : HasDerivAt (headingOf θ₀ u) (u t) t :=
      headingOf_hasDerivAt_of_continuousOn htf θ₀ hu.cont ht
    have hdM : HasDerivAt M
        ((p_x * Real.cos (headingOf θ₀ u t) + p_y * Real.sin (headingOf θ₀ u t)) * u t) t :=
      ((hdθ.sin.const_mul p_x).sub (hdθ.cos.const_mul p_y)).congr_deriv (by ring)
    have hsum := (hdL.fun_pow 2).add (hdM.fun_pow 2)
    refine hsum.congr_deriv ?_
    have hLt := hL_eq t (Ioo_subset_Icc_self ht)
    dsimp only [K]
    rw [← hLt]
    ring
  have hf_bound : ∀ t : ℝ, |2 * L t * M t * K t| ≤ C * f t := fun t ↦ by
    have hLM : |2 * L t * M t| ≤ f t := by
      rw [abs_mul, abs_mul, abs_two]
      dsimp only [f]
      nlinarith [sq_nonneg (|L t| - |M t|), sq_abs (L t), sq_abs (M t)]
    have hK : |K t| ≤ C := by
      dsimp only [K, C]
      calc |1 + p_x * Real.cos (headingOf θ₀ u t) + p_y * Real.sin (headingOf θ₀ u t)|
          ≤ |1 + p_x * Real.cos (headingOf θ₀ u t)| + |p_y * Real.sin (headingOf θ₀ u t)| :=
            abs_add_le _ _
        _ ≤ 1 + |p_x * Real.cos (headingOf θ₀ u t)| + |p_y * Real.sin (headingOf θ₀ u t)| := by
            have h1 := abs_add_le (1 : ℝ) (p_x * Real.cos (headingOf θ₀ u t))
            rw [abs_one] at h1
            linarith
        _ = 1 + |p_x| * |Real.cos (headingOf θ₀ u t)| +
              |p_y| * |Real.sin (headingOf θ₀ u t)| := by
            rw [abs_mul, abs_mul]
        _ ≤ 1 + |p_x| * 1 + |p_y| * 1 := by
            have hc := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (headingOf θ₀ u t))
              (abs_nonneg p_x)
            have hs := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (headingOf θ₀ u t))
              (abs_nonneg p_y)
            linarith
        _ = 1 + |p_x| + |p_y| := by ring
    rw [abs_mul]
    calc |2 * L t * M t| * |K t|
        ≤ f t * C := mul_le_mul hLM hK (abs_nonneg _) (by positivity)
      _ = C * f t := mul_comm _ _
  have hf_bar : f tBar = 0 := by
    have hLb : L tBar = 0 := by rw [hL_eq tBar htBar, hu0]
    have hMb : M tBar = 0 := hm0
    simp [f, hLb, hMb]
  have hf_right : ∀ t ∈ Icc tBar t_f, f t = 0 := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * f t
    have hg_cont : ContinuousOn g (Icc tBar t_f) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hf_cont.mono (Icc_subset_Icc_left htBar.1))
    have hg_deriv : ∀ t ∈ interior (Icc tBar t_f),
        HasDerivAt g (Real.exp (-C * t) * (-C * f t + 2 * L t * M t * K t)) t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have htIoo : t ∈ Ioo 0 t_f := ⟨htBar.1.trans_lt ht.1, ht.2⟩
      have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-C)).exp
      exact (hexp.mul (hf_deriv t htIoo)).congr_deriv (by ring)
    have hg_anti : AntitoneOn g (Icc tBar t_f) :=
      antitoneOn_of_deriv_nonpos (convex_Icc tBar t_f) hg_cont
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hg_deriv t ht).deriv]
        rw [interior_Icc] at ht
        have hb := (abs_le.mp (hf_bound t)).2
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    intro t ht
    have hle : g t ≤ g tBar := hg_anti (left_mem_Icc.mpr htBar.2) ht ht.1
    have hbar0 : g tBar = 0 := by simp [g, hf_bar]
    have hgnn : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (by dsimp only [f]; positivity)
    have hg0 : g t = 0 := le_antisymm (hle.trans_eq hbar0) hgnn
    exact (mul_eq_zero.mp hg0).resolve_left (Real.exp_pos _).ne'
  have hf_left : ∀ t ∈ Icc 0 tBar, f t = 0 := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (C * t) * f t
    have hg_cont : ContinuousOn g (Icc 0 tBar) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
        (hf_cont.mono (Icc_subset_Icc_right htBar.2))
    have hg_deriv : ∀ t ∈ interior (Icc 0 tBar),
        HasDerivAt g (Real.exp (C * t) * (C * f t + 2 * L t * M t * K t)) t := fun t ht ↦ by
      rw [interior_Icc] at ht
      have htIoo : t ∈ Ioo 0 t_f := ⟨ht.1, ht.2.trans_le htBar.2⟩
      have hexp : HasDerivAt (fun s ↦ Real.exp (C * s)) (Real.exp (C * t) * C) t := by
        simpa using ((hasDerivAt_id t).const_mul C).exp
      exact (hexp.mul (hf_deriv t htIoo)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Icc 0 tBar) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 tBar) hg_cont
        (fun t ht ↦ (hg_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hg_deriv t ht).deriv]
        have hb := (abs_le.mp (hf_bound t)).1
        exact mul_nonneg (Real.exp_pos _).le (by linarith)
    intro t ht
    have hle : g t ≤ g tBar := hg_mono ht (right_mem_Icc.mpr htBar.1) ht.2
    have hbar0 : g tBar = 0 := by simp [g, hf_bar]
    have hgnn : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (by dsimp only [f]; positivity)
    have hg0 : g t = 0 := le_antisymm (hle.trans_eq hbar0) hgnn
    exact (mul_eq_zero.mp hg0).resolve_left (Real.exp_pos _).ne'
  intro t ht
  have hf0 : f t = 0 := by
    rcases le_total t tBar with hle | hge
    · exact hf_left t ⟨ht.1, hle⟩
    · exact hf_right t ⟨hge, ht.2⟩
  have hL0 : L t = 0 := by
    dsimp only [f] at hf0
    nlinarith [sq_nonneg (L t), sq_nonneg (M t)]
  rw [← hL_eq t ht, hL0]

/-- When `r₀ < t_f`, no Pontryagin extremal can satisfy both `u(t̄) = 0` and
`p_x sin θ(t̄) - p_y cos θ(t̄) = 0` at any `t̄ ∈ [0, t_f]`. -/
theorem not_zero_and_deriv_zero_of_isExtremal_of_dist_lt {t_f x₀ y₀ θ₀ p_x p_y : ℝ}
    {u : ℝ → ℝ} (hr : polarRadius x₀ y₀ < t_f) (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u)
    {tBar : ℝ} (htBar : tBar ∈ Icc 0 t_f) :
    ¬ (u tBar = 0 ∧
      p_x * Real.sin (headingOf θ₀ u tBar) - p_y * Real.cos (headingOf θ₀ u tBar) = 0) := by
  rintro ⟨hu0, hm0⟩
  have hu_zero := eq_zero_of_isExtremal_of_zero_deriv_zero hu htBar hu0 hm0
  have hr_eq := polarRadius_eq_time_of_isFeasibleControl_of_eq_zero hu.isFeasibleControl hu_zero
  linarith

/-! ### Velocity-LOS Non-Collinearity and Repaired Lemma 1 -/

/-- Boundary counterexample to literal Lemma 1: when `r₀ = t_f = 2`, the straight-line
trajectory `u ≡ 0` from
`(-2, 0, 0)` is both an extremal and globally optimal while satisfying `|cos σ(1)| = 1` at the
interior time `t̄ = 1 ∈ (0, 2)`. -/
theorem lemma1_counterexample_on_boundary :
    let u : ℝ → ℝ := fun _ ↦ 0
    IsExtremal 2 (-2) 0 0 0 0 u ∧ IsOptimalControl 2 (-2) 0 0 u ∧
      ∃ tBar ∈ Ioo (0 : ℝ) 2,
        |cosLookAngle (posXOf (-2) 0 u tBar) (posYOf 0 0 u tBar) (headingOf 0 u tBar)| = 1 := by
  intro u
  have hopt : IsOptimalControl 2 (-2) 0 0 u := by
    dsimp only [u]
    simpa [Real.cos_zero, Real.sin_zero] using
      isOptimalControl_zero_of_collinear (t_f := (2 : ℝ)) (θ₀ := 0) (by norm_num)
  have hext : IsExtremal 2 (-2) 0 0 0 0 u :=
    isExtremal_mk (by norm_num) continuousOn_const hopt.feasible.posX hopt.feasible.posY
      (fun _ _ ↦ by simp [u])
  refine ⟨hext, hopt, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hθ : headingOf 0 u 1 = 0 := by simp [headingOf_def, u]
  have hx : posXOf (-2) 0 u 1 = -1 := by
    simp [posXOf_def, headingOf_def, u]; norm_num
  have hy : posYOf 0 0 u 1 = 0 := by
    simp [posYOf_def, headingOf_def, u]
  rw [hx, hy, hθ, cosLookAngle_def, polarRadius_def]
  norm_num

/-- Reflecting a feasible control `u` across an interior velocity-collinear point
`x(t̄) sin θ(t̄) - y(t̄) cos θ(t̄) = 0` (`t̄ ∈ (0, t_f)`) preserves terminal feasibility at `(0, 0)`
and leaves the control effort invariant. -/
theorem isFeasibleControl_reflect_collinear {t_f x₀ y₀ θ₀ tBar : ℝ} {u : ℝ → ℝ}
    (hu : IsFeasibleControl t_f x₀ y₀ θ₀ u) (htBar : tBar ∈ Ioo 0 t_f)
    (hcol : posXOf x₀ θ₀ u tBar * Real.sin (headingOf θ₀ u tBar) -
      posYOf y₀ θ₀ u tBar * Real.cos (headingOf θ₀ u tBar) = 0) :
    let u_hat : ℝ → ℝ := fun t ↦ if t ≤ tBar then u t else -u t
    IsFeasibleControl t_f x₀ y₀ θ₀ u_hat ∧
      controlEffort t_f u_hat = controlEffort t_f u := by
  intro u_hat
  have htf := hu.pos
  have huL2 := hu.l2
  have hu_hat_l2 : IsL2Control t_f u_hat := huL2.piecewise htBar.1.le htBar.2.le huL2.neg
  have heff : controlEffort t_f u_hat = controlEffort t_f u := by
    simp only [controlEffort_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u_hat]
    split_ifs <;> ring
  have htBar_mem : tBar ∈ Icc 0 t_f := Ioo_subset_Icc_self htBar
  have h0_mem : (0 : ℝ) ∈ Icc 0 t_f := left_mem_Icc.mpr htf.le
  have htf_mem : t_f ∈ Icc 0 t_f := right_mem_Icc.mpr htf.le
  let x_b := posXOf x₀ θ₀ u tBar
  let y_b := posYOf y₀ θ₀ u tBar
  let θ_b := headingOf θ₀ u tBar
  have hθ_le : ∀ t ∈ Icc 0 tBar, headingOf θ₀ u_hat t = headingOf θ₀ u t := fun t ht ↦ by
    simp only [headingOf_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    simp [u_hat, hs.2.trans ht.2]
  have hθ_ge : ∀ t ∈ Icc tBar t_f, headingOf θ₀ u_hat t = 2 * θ_b - headingOf θ₀ u t :=
    fun t ht ↦ by
      have htI : t ∈ Icc 0 t_f := ⟨htBar.1.le.trans ht.1, ht.2⟩
      have hadj_hat := intervalIntegral.integral_add_adjacent_intervals
        (hu_hat_l2.intervalIntegrable h0_mem htBar_mem)
        (hu_hat_l2.intervalIntegrable htBar_mem htI)
      have hadj_u := intervalIntegral.integral_add_adjacent_intervals
        (huL2.intervalIntegrable h0_mem htBar_mem)
        (huL2.intervalIntegrable htBar_mem htI)
      have hl : ∫ s in (0 : ℝ)..tBar, u_hat s = ∫ s in (0 : ℝ)..tBar, u s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le htBar.1.le] at hs; simp [u_hat, hs.2]
      have hr : ∫ s in tBar..t, u_hat s = -∫ s in tBar..t, u s := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht.1]
        exact ae_of_all _ fun s hs ↦ by simp [u_hat, not_le.mpr hs.1]
      simp only [headingOf_def, θ_b] at hadj_hat hadj_u ⊢
      linarith
  have hc_hat : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u_hat s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu_hat_l2)
  have hs_hat : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u_hat s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf.le θ₀ hu_hat_l2)
  have hc_u : ContinuousOn (fun s ↦ Real.cos (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf htf.le θ₀ huL2)
  have hs_u : ContinuousOn (fun s ↦ Real.sin (headingOf θ₀ u s)) (Icc 0 t_f) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf htf.le θ₀ huL2)
  have hci : IntervalIntegrable (fun s ↦ Real.cos (headingOf θ₀ u s)) volume tBar t_f :=
    (hc_u.mono (Icc_subset_Icc_left htBar.1.le)).intervalIntegrable_of_Icc htBar.2.le
  have hsi : IntervalIntegrable (fun s ↦ Real.sin (headingOf θ₀ u s)) volume tBar t_f :=
    (hs_u.mono (Icc_subset_Icc_left htBar.1.le)).intervalIntegrable_of_Icc htBar.2.le
  have hIx : ∫ s in tBar..t_f, Real.cos (headingOf θ₀ u s) = -x_b := by
    have hx_adj := intervalIntegral.integral_add_adjacent_intervals
      ((hc_u.mono (Icc_subset_Icc_right htBar.2.le)).intervalIntegrable_of_Icc htBar.1.le) hci
    have hx_tf := hu.posX
    have hx_b_eq : x_b = x₀ + ∫ s in (0 : ℝ)..tBar, Real.cos (headingOf θ₀ u s) :=
      posXOf_def x₀ θ₀ u tBar
    rw [posXOf_def] at hx_tf
    linarith
  have hIy : ∫ s in tBar..t_f, Real.sin (headingOf θ₀ u s) = -y_b := by
    have hy_adj := intervalIntegral.integral_add_adjacent_intervals
      ((hs_u.mono (Icc_subset_Icc_right htBar.2.le)).intervalIntegrable_of_Icc htBar.1.le) hsi
    have hy_tf := hu.posY
    have hy_b_eq : y_b = y₀ + ∫ s in (0 : ℝ)..tBar, Real.sin (headingOf θ₀ u s) :=
      posYOf_def y₀ θ₀ u tBar
    rw [posYOf_def] at hy_tf
    linarith
  have hx_hat : posXOf x₀ θ₀ u_hat t_f = 0 := by
    rw [posXOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((hc_hat.mono (Icc_subset_Icc_right htBar.2.le)).intervalIntegrable_of_Icc htBar.1.le)
      ((hc_hat.mono (Icc_subset_Icc_left htBar.1.le)).intervalIntegrable_of_Icc htBar.2.le)]
    have hl : ∫ s in (0 : ℝ)..tBar, Real.cos (headingOf θ₀ u_hat s) =
        ∫ s in (0 : ℝ)..tBar, Real.cos (headingOf θ₀ u s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htBar.1.le] at hs; rw [hθ_le s hs]
    have hr : ∫ s in tBar..t_f, Real.cos (headingOf θ₀ u_hat s) =
        Real.cos (2 * θ_b) * (-x_b) + Real.sin (2 * θ_b) * (-y_b) := by
      have hcongr : ∫ s in tBar..t_f, Real.cos (headingOf θ₀ u_hat s) =
          ∫ s in tBar..t_f, (Real.cos (2 * θ_b) * Real.cos (headingOf θ₀ u s) +
            Real.sin (2 * θ_b) * Real.sin (headingOf θ₀ u s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le htBar.2.le] at hs; rw [hθ_ge s hs, Real.cos_sub]
      rw [hcongr, intervalIntegral.integral_add (hci.const_mul _) (hsi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIx, hIy]
    rw [← add_assoc, hl, ← posXOf_def x₀ θ₀ u tBar, hr, Real.cos_two_mul, Real.sin_two_mul]
    have hcs := Real.cos_sq_add_sin_sq (headingOf θ₀ u tBar)
    dsimp only [x_b, y_b, θ_b] at hcol ⊢
    linear_combination -2 * posXOf x₀ θ₀ u tBar * hcs + 2 * Real.sin (headingOf θ₀ u tBar) * hcol
  have hy_hat : posYOf y₀ θ₀ u_hat t_f = 0 := by
    rw [posYOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((hs_hat.mono (Icc_subset_Icc_right htBar.2.le)).intervalIntegrable_of_Icc htBar.1.le)
      ((hs_hat.mono (Icc_subset_Icc_left htBar.1.le)).intervalIntegrable_of_Icc htBar.2.le)]
    have hl : ∫ s in (0 : ℝ)..tBar, Real.sin (headingOf θ₀ u_hat s) =
        ∫ s in (0 : ℝ)..tBar, Real.sin (headingOf θ₀ u s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le htBar.1.le] at hs; rw [hθ_le s hs]
    have hr : ∫ s in tBar..t_f, Real.sin (headingOf θ₀ u_hat s) =
        Real.sin (2 * θ_b) * (-x_b) - Real.cos (2 * θ_b) * (-y_b) := by
      have hcongr : ∫ s in tBar..t_f, Real.sin (headingOf θ₀ u_hat s) =
          ∫ s in tBar..t_f, (Real.sin (2 * θ_b) * Real.cos (headingOf θ₀ u s) -
            Real.cos (2 * θ_b) * Real.sin (headingOf θ₀ u s)) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le htBar.2.le] at hs; rw [hθ_ge s hs, Real.sin_sub]
      rw [hcongr, intervalIntegral.integral_sub (hci.const_mul _) (hsi.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hIx, hIy]
    rw [← add_assoc, hl, ← posYOf_def y₀ θ₀ u tBar, hr, Real.cos_two_mul, Real.sin_two_mul]
    dsimp only [x_b, y_b, θ_b] at hcol ⊢
    linear_combination -2 * Real.cos (headingOf θ₀ u tBar) * hcol
  exact ⟨isFeasibleControl_mk htf hu_hat_l2 hx_hat hy_hat, heff⟩

/-- Along any continuous optimal control with `r₀ < t_f`, the velocity vector is never collinear
with the line of sight at any interior time `t̄ ∈ (0, t_f)`, and in particular the trajectory
never visits `(0, 0)` on `(0, t_f)`. -/
theorem interior_velocity_not_collinear_of_optimal {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_f) (hopt : IsOptimalControl t_f x₀ y₀ θ₀ u)
    (hu_cont : ContinuousOn u (Icc 0 t_f)) :
    ∀ tBar ∈ Ioo 0 t_f,
      posXOf x₀ θ₀ u tBar * Real.sin (headingOf θ₀ u tBar) -
        posYOf y₀ θ₀ u tBar * Real.cos (headingOf θ₀ u tBar) ≠ 0 := by
  intro tBar htBar hcol
  obtain ⟨p_x, p_y, hext⟩ := isOptimalControl_continuous_implies_isExtremal hu_cont hopt
  let u_hat : ℝ → ℝ := fun t ↦ if t ≤ tBar then u t else -u t
  have href := isFeasibleControl_reflect_collinear hopt.feasible htBar hcol
  have hopt_hat : IsOptimalControl t_f x₀ y₀ θ₀ u_hat := by
    refine isOptimalControl_mk href.1 fun v hv ↦ ?_
    rw [href.2]
    exact hopt.effort_le hv
  obtain ⟨p_x', p_y', hext', _, hae'⟩ := isOptimalControl_exists_extremal hopt_hat
  have htf := hopt.feasible.pos
  have huL2 := hopt.feasible.l2
  have hu_hat_l2 := href.1.l2
  have hae_uhat_u : u_hat =ᵐ[volume.restrict (Icc 0 tBar)] u := by
    change ∀ᵐ s ∂volume.restrict (Icc 0 tBar), u_hat s = u s
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun s hs ↦ by simp [u_hat, hs.2]
  have hx_eq_le : ∀ t ∈ Icc 0 tBar, posXOf x₀ θ₀ u_hat t = posXOf x₀ θ₀ u t :=
    fun _ ht ↦ posXOf_congr_ae hae_uhat_u ht
  have hy_eq_le : ∀ t ∈ Icc 0 tBar, posYOf y₀ θ₀ u_hat t = posYOf y₀ θ₀ u t :=
    fun _ ht ↦ posYOf_congr_ae hae_uhat_u ht
  let rhs_u : ℝ → ℝ := fun t ↦ p_x' * posYOf y₀ θ₀ u t - p_y' * posXOf x₀ θ₀ u t
  let rhs_hat : ℝ → ℝ := fun t ↦ p_x' * posYOf y₀ θ₀ u_hat t - p_y' * posXOf x₀ θ₀ u_hat t
  have hrhs_u_cont : ContinuousOn rhs_u (Icc 0 t_f) :=
    (continuousOn_const.mul (continuousOn_posYOf htf.le y₀ θ₀ huL2)).sub
      (continuousOn_const.mul (continuousOn_posXOf htf.le x₀ θ₀ huL2))
  have hrhs_hat_cont : ContinuousOn rhs_hat (Icc 0 t_f) :=
    (continuousOn_const.mul (continuousOn_posYOf htf.le y₀ θ₀ hu_hat_l2)).sub
      (continuousOn_const.mul (continuousOn_posXOf htf.le x₀ θ₀ hu_hat_l2))
  have hae_le : u =ᵐ[volume.restrict (Icc 0 tBar)] rhs_u := by
    have hsub : volume.restrict (Icc 0 tBar) ≤ volume.restrict (Icc 0 t_f) :=
      Measure.restrict_mono (Icc_subset_Icc_right htBar.2.le) le_rfl
    have h1 : ∀ᵐ t ∂volume.restrict (Icc 0 tBar),
        u_hat t = p_x' * posYOf y₀ θ₀ u_hat t - p_y' * posXOf x₀ θ₀ u_hat t :=
      ae_mono hsub hae'
    change ∀ᵐ t ∂volume.restrict (Icc 0 tBar), u t = rhs_u t
    rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
    filter_upwards [h1] with t ht htI
    have hts := ht htI
    dsimp only [rhs_u]
    simpa [u_hat, htI.2, hx_eq_le t htI, hy_eq_le t htI] using hts
  have heq_le : EqOn u rhs_u (Icc 0 tBar) :=
    Measure.eqOn_Icc_of_ae_eq volume htBar.1.ne hae_le
      (hu_cont.mono (Icc_subset_Icc_right htBar.2.le))
      (hrhs_u_cont.mono (Icc_subset_Icc_right htBar.2.le))
  have hae_ge : (fun t ↦ -u t) =ᵐ[volume.restrict (Icc tBar t_f)] rhs_hat := by
    have hsub : volume.restrict (Icc tBar t_f) ≤ volume.restrict (Icc 0 t_f) :=
      Measure.restrict_mono (Icc_subset_Icc_left htBar.1.le) le_rfl
    have h1 : ∀ᵐ t ∂volume.restrict (Icc tBar t_f),
        u_hat t = p_x' * posYOf y₀ θ₀ u_hat t - p_y' * posXOf x₀ θ₀ u_hat t :=
      ae_mono hsub hae'
    have hne_tBar : ∀ᵐ t ∂volume, t ≠ tBar := by simp [ae_iff, measure_singleton]
    change ∀ᵐ t ∂volume.restrict (Icc tBar t_f), -u t = rhs_hat t
    rw [ae_restrict_iff' measurableSet_Icc] at h1 ⊢
    filter_upwards [h1, hne_tBar] with t ht hne htI
    have hts := ht htI
    have hgt : ¬ t ≤ tBar := not_le.mpr (lt_of_le_of_ne htI.1 hne.symm)
    simpa [u_hat, hgt, rhs_hat] using hts
  have heq_ge : EqOn (fun t ↦ -u t) rhs_hat (Icc tBar t_f) :=
    Measure.eqOn_Icc_of_ae_eq volume htBar.2.ne hae_ge
      (hu_cont.neg.mono (Icc_subset_Icc_left htBar.1.le))
      (hrhs_hat_cont.mono (Icc_subset_Icc_left htBar.1.le))
  have huBar0 : u tBar = 0 := by
    have h1 := heq_le (right_mem_Icc.mpr htBar.1.le)
    have h2 := heq_ge (left_mem_Icc.mpr htBar.2.le)
    have hxb := hx_eq_le tBar (right_mem_Icc.mpr htBar.1.le)
    have hyb := hy_eq_le tBar (right_mem_Icc.mpr htBar.1.le)
    dsimp only [rhs_u, rhs_hat] at h1 h2
    rw [hxb, hyb] at h2
    linarith
  have htBar_mem : tBar ∈ Icc 0 t_f := Ioo_subset_Icc_self htBar
  by_cases hp : p_x = p_x' ∧ p_y = p_y'
  · rcases hp with ⟨rfl, rfl⟩
    have hderiv_eq : EqOn
        (fun t ↦ -(p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t)))
        (fun t ↦
          p_x * Real.sin (headingOf θ₀ u_hat t) - p_y * Real.cos (headingOf θ₀ u_hat t))
        (Ioo tBar t_f) := fun t ht ↦ by
      have ht0f : t ∈ Ioo 0 t_f := ⟨htBar.1.trans ht.1, ht.2⟩
      have hd1 : HasDerivAt (fun s ↦ -u s)
          (-(p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t))) t :=
        (hext.hasDerivAt_control ht0f).neg
      have hd2 : HasDerivAt rhs_hat
          (p_x * Real.sin (headingOf θ₀ u_hat t) - p_y * Real.cos (headingOf θ₀ u_hat t)) t :=
        ((posYOf_hasDerivAt htf y₀ θ₀ hu_hat_l2 ht0f).const_mul p_x).sub
          ((posXOf_hasDerivAt htf x₀ θ₀ hu_hat_l2 ht0f).const_mul p_y)
      have hd1' : HasDerivAt rhs_hat
          (-(p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t))) t :=
        hd1.congr_of_eventuallyEq (Eventually.mono (Icc_mem_nhds ht.1 ht.2) fun s hs ↦
          (heq_ge hs).symm)
      exact hd1'.unique hd2
    have hθ_cont := continuousOn_headingOf htf.le θ₀ huL2
    have hθ_hat_cont := continuousOn_headingOf htf.le θ₀ hu_hat_l2
    have h_lhs_cont : ContinuousOn
        (fun t ↦ -(p_x * Real.sin (headingOf θ₀ u t) - p_y * Real.cos (headingOf θ₀ u t)))
        (Icc tBar t_f) :=
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_cont)).sub
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_cont))).neg.mono
        (Icc_subset_Icc_left htBar.1.le)
    have h_rhs_cont : ContinuousOn
        (fun t ↦ p_x * Real.sin (headingOf θ₀ u_hat t) - p_y * Real.cos (headingOf θ₀ u_hat t))
        (Icc tBar t_f) :=
      ((continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_hat_cont)).sub
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_hat_cont))).mono
        (Icc_subset_Icc_left htBar.1.le)
    have heq_bar := Set.EqOn.of_subset_closure hderiv_eq h_lhs_cont h_rhs_cont Ioo_subset_Icc_self
      (by rw [closure_Ioo htBar.2.ne]) (left_mem_Icc.mpr htBar.2.le)
    have hθ_b : headingOf θ₀ u_hat tBar = headingOf θ₀ u tBar :=
      headingOf_congr_ae hae_uhat_u (right_mem_Icc.mpr htBar.1.le)
    dsimp only at heq_bar
    rw [hθ_b] at heq_bar
    have hmBar0 : p_x * Real.sin (headingOf θ₀ u tBar) -
        p_y * Real.cos (headingOf θ₀ u tBar) = 0 := by linarith
    exact not_zero_and_deriv_zero_of_isExtremal_of_dist_lt hr hext htBar_mem ⟨huBar0, hmBar0⟩
  · have hcp : (p_x - p_x') ^ 2 + (p_y - p_y') ^ 2 ≠ 0 := by
      intro h0
      apply hp
      exact ⟨by nlinarith [sq_nonneg (p_x - p_x'), sq_nonneg (p_y - p_y')],
        by nlinarith [sq_nonneg (p_x - p_x'), sq_nonneg (p_y - p_y')]⟩
    have hdiff_zero : ∀ t ∈ Icc 0 tBar,
        (p_x - p_x') * posYOf y₀ θ₀ u t - (p_y - p_y') * posXOf x₀ θ₀ u t = 0 := fun t ht ↦ by
      have h1 := hext.eq_control ⟨ht.1, ht.2.trans htBar.2.le⟩
      have h2 := heq_le ht
      dsimp only [rhs_u] at h2
      linarith
    have hlin_oo : ∀ t ∈ Ioo 0 tBar,
        (p_x - p_x') * Real.sin (headingOf θ₀ u t) -
          (p_y - p_y') * Real.cos (headingOf θ₀ u t) = 0 := fun t ht ↦ by
      have ht0f : t ∈ Ioo 0 t_f := ⟨ht.1, ht.2.trans htBar.2⟩
      have hd : HasDerivAt
          (fun s ↦ (p_x - p_x') * posYOf y₀ θ₀ u s - (p_y - p_y') * posXOf x₀ θ₀ u s)
          ((p_x - p_x') * Real.sin (headingOf θ₀ u t) -
            (p_y - p_y') * Real.cos (headingOf θ₀ u t)) t :=
        ((posYOf_hasDerivAt htf y₀ θ₀ huL2 ht0f).const_mul (p_x - p_x')).sub
          ((posXOf_hasDerivAt htf x₀ θ₀ huL2 ht0f).const_mul (p_y - p_y'))
      exact hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds ht.1 ht.2) hdiff_zero))
    have hθ_cont_sub : ContinuousOn (headingOf θ₀ u) (Icc 0 tBar) :=
      (continuousOn_headingOf htf.le θ₀ huL2).mono (Icc_subset_Icc_right htBar.2.le)
    have hψ_cont : ContinuousOn
        (fun t ↦ (p_x - p_x') * Real.sin (headingOf θ₀ u t) -
          (p_y - p_y') * Real.cos (headingOf θ₀ u t)) (Icc 0 tBar) :=
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn hθ_cont_sub)).sub
        (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn hθ_cont_sub))
    have hθ_const := continuousOn_const_of_sin_cos_linear_eq_zero htBar.1.le hcp hθ_cont_sub
      (fun t ht ↦ (Set.EqOn.of_subset_closure hlin_oo hψ_cont continuousOn_const
        Ioo_subset_Icc_self (by rw [closure_Ioo htBar.1.ne])) ht)
    have hae_u0 := ae_zero_of_headingOf_eq_const htBar.1.le (huL2.mono htBar.2.le)
      (fun t ht ↦ by simpa [headingOf_zero] using hθ_const t ht)
    have hu_sub0 : EqOn u 0 (Icc 0 tBar) :=
      Measure.eqOn_Icc_of_ae_eq volume htBar.1.ne hae_u0
        (hu_cont.mono (Icc_subset_Icc_right htBar.2.le)) continuousOn_const
    let t_mid := tBar / 2
    have ht_mid_mem : t_mid ∈ Ioo 0 tBar := ⟨half_pos htBar.1, half_lt_self htBar.1⟩
    have ht_mid_0f : t_mid ∈ Ioo 0 t_f := ⟨ht_mid_mem.1, ht_mid_mem.2.trans htBar.2⟩
    have hd_zero : HasDerivAt u 0 t_mid :=
      (hasDerivAt_const t_mid (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.mono (Icc_mem_nhds ht_mid_mem.1 ht_mid_mem.2) hu_sub0)
    have hm_mid : p_x * Real.sin (headingOf θ₀ u t_mid) -
        p_y * Real.cos (headingOf θ₀ u t_mid) = 0 :=
      (hext.hasDerivAt_control ht_mid_0f).unique hd_zero
    have hθ_eq : headingOf θ₀ u tBar = headingOf θ₀ u t_mid := by
      have h1 := hθ_const tBar (right_mem_Icc.mpr htBar.1.le)
      have h2 := hθ_const t_mid (Ioo_subset_Icc_self ht_mid_mem)
      linarith
    rw [← hθ_eq] at hm_mid
    exact not_zero_and_deriv_zero_of_isExtremal_of_dist_lt hr hext htBar_mem ⟨huBar0, hm_mid⟩

/-- Polar consequences of `interior_velocity_not_collinear_of_optimal`: along any continuous optimal
control with `r₀ < t_f`, for every interior time `t ∈ (0, t_f)`, the range `polarRadius` is
strictly positive, `|cosLookAngle| < 1`, and `sinLookAngle` maintains one strict sign across all
of `(0, t_f)`. -/
theorem lemma1_repaired_interior_polar {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_f) (hopt : IsOptimalControl t_f x₀ y₀ θ₀ u)
    (hu_cont : ContinuousOn u (Icc 0 t_f)) :
    (∀ t ∈ Ioo 0 t_f, 0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)) ∧
      (∀ t ∈ Ioo 0 t_f,
        |cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)| < 1) ∧
      ((∀ t ∈ Ioo 0 t_f,
          0 < sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)) ∨
        (∀ t ∈ Ioo 0 t_f,
          sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) < 0)) := by
  have hncol := interior_velocity_not_collinear_of_optimal hr hopt hu_cont
  have hr_pos : ∀ t ∈ Ioo 0 t_f,
      0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) := by
    intro t ht
    rcases eq_or_lt_of_le (polarRadius_nonneg (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)) with
      hr0 | hr_gt
    · exfalso
      have hsq := polarRadius_sq (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)
      rw [← hr0, zero_pow two_ne_zero] at hsq
      have hx0 : posXOf x₀ θ₀ u t = 0 := by
        nlinarith [sq_nonneg (posXOf x₀ θ₀ u t), sq_nonneg (posYOf y₀ θ₀ u t)]
      have hy0 : posYOf y₀ θ₀ u t = 0 := by
        nlinarith [sq_nonneg (posXOf x₀ θ₀ u t), sq_nonneg (posYOf y₀ θ₀ u t)]
      exact hncol t ht (by simp [hx0, hy0])
    · exact hr_gt
  have hsin_ne : ∀ t ∈ Ioo 0 t_f,
      sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ≠ 0 := by
    intro t ht h0
    rw [sinLookAngle_def] at h0
    rcases div_eq_zero_iff.mp h0 with hnum | hden
    · exact hncol t ht hnum
    · exact (hr_pos t ht).ne' hden
  have hcos_lt : ∀ t ∈ Ioo 0 t_f,
      |cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)| < 1 := by
    intro t ht
    have hsq := cosLookAngle_sq_add_sinLookAngle_sq (hr_pos t ht).ne' (headingOf θ₀ u t)
    have hsin2 :
        0 < sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ^ 2 :=
      sq_pos_of_ne_zero (hsin_ne t ht)
    have hcos2 :
        cosLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t) ^ 2 < 1 := by
      linarith
    exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have htf := hopt.feasible.pos
  have huL2 := hopt.feasible.l2
  let s : ℝ → ℝ :=
    fun t ↦ sinLookAngle (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) (headingOf θ₀ u t)
  have hs_cont : ContinuousOn s (Ioo 0 t_f) := by
    have hx := (continuousOn_posXOf htf.le x₀ θ₀ huL2).mono Ioo_subset_Icc_self
    have hy := (continuousOn_posYOf htf.le y₀ θ₀ huL2).mono Ioo_subset_Icc_self
    have hθ := (continuousOn_headingOf htf.le θ₀ huL2).mono Ioo_subset_Icc_self
    have hr_cont : ContinuousOn
        (fun t ↦ polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)) (Ioo 0 t_f) := by
      have hr_eq : (fun t ↦ polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t)) =
          fun t ↦ Real.sqrt (posXOf x₀ θ₀ u t ^ 2 + posYOf y₀ θ₀ u t ^ 2) := by
        ext t; exact polarRadius_def _ _
      rw [hr_eq]
      exact ((hx.pow 2).add (hy.pow 2)).sqrt
    have hs_eq : s = fun t ↦
        (posXOf x₀ θ₀ u t * Real.sin (headingOf θ₀ u t) -
          posYOf y₀ θ₀ u t * Real.cos (headingOf θ₀ u t)) /
          polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) := by
      ext t; exact sinLookAngle_def _ _ _
    rw [hs_eq]
    exact ((hx.mul (Real.continuous_sin.comp_continuousOn hθ)).sub
      (hy.mul (Real.continuous_cos.comp_continuousOn hθ))).div hr_cont
      (fun t ht ↦ (hr_pos t ht).ne')
  have hsign : (∀ t ∈ Ioo 0 t_f, 0 < s t) ∨ (∀ t ∈ Ioo 0 t_f, s t < 0) := by
    let t_mid := t_f / 2
    have hm : t_mid ∈ Ioo 0 t_f := ⟨half_pos htf, half_lt_self htf⟩
    rcases lt_or_gt_of_ne (hsin_ne t_mid hm) with hneg | hpos
    · right
      intro t ht
      by_contra! hge
      rcases le_total t_mid t with hmt | htm
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc hmt
          (hs_cont.mono fun z hz ↦ ⟨hm.1.trans_le hz.1, hz.2.trans_lt ht.2⟩) ⟨hneg.le, hge⟩
        exact hsin_ne τ ⟨hm.1.trans_le hτ.1, hτ.2.trans_lt ht.2⟩ hτ0
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' htm
          (hs_cont.mono fun z hz ↦ ⟨ht.1.trans_le hz.1, hz.2.trans_lt hm.2⟩) ⟨hneg.le, hge⟩
        exact hsin_ne τ ⟨ht.1.trans_le hτ.1, hτ.2.trans_lt hm.2⟩ hτ0
    · left
      intro t ht
      by_contra! hle
      rcases le_total t_mid t with hmt | htm
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc' hmt
          (hs_cont.mono fun z hz ↦ ⟨hm.1.trans_le hz.1, hz.2.trans_lt ht.2⟩) ⟨hle, hpos.le⟩
        exact hsin_ne τ ⟨hm.1.trans_le hτ.1, hτ.2.trans_lt ht.2⟩ hτ0
      · obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc htm
          (hs_cont.mono fun z hz ↦ ⟨ht.1.trans_le hz.1, hz.2.trans_lt hm.2⟩) ⟨hle, hpos.le⟩
        exact hsin_ne τ ⟨ht.1.trans_le hτ.1, hτ.2.trans_lt hm.2⟩ hτ0
  exact ⟨hr_pos, hcos_lt, hsign⟩

/-- When `0 < r₀ < t_f`, any continuous optimal control has strictly positive range `polarRadius`
on all of `[0, t_f)`. -/
theorem polarRadius_pos_on_Ico_of_optimal {t_f x₀ y₀ θ₀ : ℝ} {u : ℝ → ℝ}
    (hr0 : 0 < polarRadius x₀ y₀) (hr : polarRadius x₀ y₀ < t_f)
    (hopt : IsOptimalControl t_f x₀ y₀ θ₀ u) (hu_cont : ContinuousOn u (Icc 0 t_f)) :
    ∀ t ∈ Ico 0 t_f, 0 < polarRadius (posXOf x₀ θ₀ u t) (posYOf y₀ θ₀ u t) := by
  have hint := (lemma1_repaired_interior_polar hr hopt hu_cont).1
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · simpa using hr0
  · exact hint t ⟨hpos, ht.2⟩

/-- Repaired Lemma 1 (, Eq. ): under `r₀ < t_f`,
if an extremal trajectory reaches `0 < polarRadius (x(t̄)) (y(t̄))` and `|cosLookAngle ...| = 1`
at some interior time `t̄ ∈ (0, t_f)`, then `u` is not optimal. -/
theorem lemma1_repaired {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_f) (hext : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u)
    (hcol : ∃ tBar ∈ Ioo 0 t_f,
      0 < polarRadius (posXOf x₀ θ₀ u tBar) (posYOf y₀ θ₀ u tBar) ∧
        |cosLookAngle (posXOf x₀ θ₀ u tBar) (posYOf y₀ θ₀ u tBar) (headingOf θ₀ u tBar)| = 1) :
    ¬ IsOptimalControl t_f x₀ y₀ θ₀ u := by
  intro hopt
  obtain ⟨tBar, htBar, _, habs⟩ := hcol
  have hlt := (lemma1_repaired_interior_polar hr hopt hext.cont).2.1 tBar htBar
  linarith

/-! ### Parameterized Extremal Correspondence and Repaired Lemma 2 -/

/-- Planar rotation invariance of `IsExtremal`: rotating `(x₀, y₀, θ₀)` and costates `(p_x, p_y)`
by `φ` preserves the extremal property. -/
theorem IsExtremal.rotate {t_f x₀ y₀ θ₀ p_x p_y : ℝ} (φ : ℝ) {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) :
    IsExtremal t_f (x₀ * Real.cos φ - y₀ * Real.sin φ) (x₀ * Real.sin φ + y₀ * Real.cos φ)
      (θ₀ + φ) (p_x * Real.cos φ - p_y * Real.sin φ)
      (p_x * Real.sin φ + p_y * Real.cos φ) u := by
  have huL2 := isL2Control_of_continuousOn hu.cont
  refine isExtremal_mk hu.pos hu.cont ?_ ?_ fun t ht ↦ ?_
  · rw [posXOf_rotate hu.pos.le x₀ y₀ θ₀ φ huL2 (right_mem_Icc.mpr hu.pos.le),
      hu.posX, hu.posY]
    ring
  · rw [posYOf_rotate hu.pos.le x₀ y₀ θ₀ φ huL2 (right_mem_Icc.mpr hu.pos.le),
      hu.posX, hu.posY]
    ring
  · rw [posXOf_rotate hu.pos.le x₀ y₀ θ₀ φ huL2 ht,
      posYOf_rotate hu.pos.le x₀ y₀ θ₀ φ huL2 ht]
    have heq := hu.eq_control ht
    have hcs := Real.cos_sq_add_sin_sq φ
    linear_combination heq - (p_x * posYOf y₀ θ₀ u t - p_y * posXOf x₀ θ₀ u t) * hcs

/-- Horizontal-axis reflection invariance of `IsExtremal`: reflecting `(x₀, y₀, θ₀, u)` to
`(x₀, -y₀, -θ₀, -u)` reflects `(p_x, p_y)` to `(p_x, -p_y)`. -/
theorem IsExtremal.neg {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) :
    IsExtremal t_f x₀ (-y₀) (-θ₀) p_x (-p_y) (fun s ↦ -u s) := by
  refine isExtremal_mk hu.pos hu.cont.neg ?_ ?_ fun t ht ↦ ?_
  · rw [posXOf_neg]; exact hu.posX
  · rw [posYOf_neg, hu.posY, neg_zero]
  · rw [posXOf_neg, posYOf_neg, hu.eq_control ht]
    ring

private lemma exists_polar_of_ne_zero {p_x p_y : ℝ} (hp : p_x ≠ 0 ∨ p_y ≠ 0) (hpy : 0 ≤ p_y) :
    let α := Real.sqrt (p_x ^ 2 + p_y ^ 2)
    ∃ β ∈ Icc 0 Real.pi, 0 < α ∧ p_x = α * Real.cos β ∧ p_y = α * Real.sin β := by
  intro α
  have hα_pos : 0 < α := by
    dsimp only [α]
    rw [Real.sqrt_pos]
    rcases hp with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hα2 : α ^ 2 = p_x ^ 2 + p_y ^ 2 := Real.sq_sqrt (by positivity)
  let c : ℝ := p_x / α
  have hc_abs : |c| ≤ 1 := by
    have hc2 : c ^ 2 ≤ 1 := by
      dsimp only [c]
      rw [div_pow, div_le_one (sq_pos_of_pos hα_pos)]
      nlinarith [sq_nonneg p_y]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let β := Real.arccos c
  have hβ_mem : β ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
  have hcos : Real.cos β = c := Real.cos_arccos (abs_le.mp hc_abs).1 (abs_le.mp hc_abs).2
  have hsin : Real.sin β = p_y / α := by
    rw [show β = Real.arccos c from rfl, Real.sin_arccos]
    have h1mc : 1 - c ^ 2 = (p_y / α) ^ 2 := by
      dsimp only [c]
      field_simp [hα_pos.ne']
      linarith
    rw [h1mc, Real.sqrt_sq (div_nonneg hpy hα_pos.le)]
  refine ⟨β, hβ_mem, hα_pos, ?_, ?_⟩
  · rw [hcos]; dsimp only [c]; field_simp [hα_pos.ne']
  · rw [hsin]; field_simp [hα_pos.ne']

/-- Exact time-reversed correspondence between a terminal-heading-zero Pontryagin extremal
`(x, y, θ, u)` (`θ(t_f) = 0`, `p_x = α cos β`, `p_y = α sin β`) and the parameterized system
`(paramX, paramY, paramTheta, paramU)` on `[0, t_f]`. -/
theorem extremal_eq_paramTriple_rev {t_f x₀ y₀ θ₀ p_x p_y α β : ℝ} {u : ℝ → ℝ}
    (hu : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u) (hθf : headingOf θ₀ u t_f = 0)
    (hpx : p_x = α * Real.cos β) (hpy : p_y = α * Real.sin β) :
    ∀ s ∈ Icc 0 t_f,
      posXOf x₀ θ₀ u (t_f - s) = paramX α β s ∧
      posYOf y₀ θ₀ u (t_f - s) = paramY α β s ∧
      headingOf θ₀ u (t_f - s) = paramTheta α β s ∧
      u (t_f - s) = paramU α β s := by
  have htf := hu.pos
  have huL2 := isL2Control_of_continuousOn hu.cont
  let x_rev : ℝ → ℝ := fun s ↦ posXOf x₀ θ₀ u (t_f - s)
  let y_rev : ℝ → ℝ := fun s ↦ posYOf y₀ θ₀ u (t_f - s)
  let θ_rev : ℝ → ℝ := fun s ↦ headingOf θ₀ u (t_f - s)
  have hmaps : MapsTo (fun s ↦ t_f - s) (Icc 0 t_f) (Icc 0 t_f) := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, sub_le_self t_f hs.1⟩
  have hx_cont : ContinuousOn x_rev (Icc 0 t_f) :=
    (continuousOn_posXOf htf.le x₀ θ₀ huL2).comp (continuous_const.sub continuous_id).continuousOn
      hmaps
  have hy_cont : ContinuousOn y_rev (Icc 0 t_f) :=
    (continuousOn_posYOf htf.le y₀ θ₀ huL2).comp (continuous_const.sub continuous_id).continuousOn
      hmaps
  have hθ_cont : ContinuousOn θ_rev (Icc 0 t_f) :=
    (continuousOn_headingOf htf.le θ₀ huL2).comp (continuous_const.sub continuous_id).continuousOn
      hmaps
  have huniq := paramTriple_unique (α := α) (β := β) htf.le hx_cont hy_cont hθ_cont
    (by simp [x_rev, hu.posX]) (by simp [y_rev, hu.posY]) (by simp [θ_rev, hθf])
    (fun s hs ↦ by
      have ht : t_f - s ∈ Ioo 0 t_f := ⟨sub_pos.mpr hs.2, sub_lt_self t_f hs.1⟩
      exact ((posXOf_hasDerivAt htf x₀ θ₀ huL2 ht).comp s
        ((hasDerivAt_id s).const_sub t_f)).congr_deriv (by ring))
    (fun s hs ↦ by
      have ht : t_f - s ∈ Ioo 0 t_f := ⟨sub_pos.mpr hs.2, sub_lt_self t_f hs.1⟩
      exact ((posYOf_hasDerivAt htf y₀ θ₀ huL2 ht).comp s
        ((hasDerivAt_id s).const_sub t_f)).congr_deriv (by ring))
    (fun s hs ↦ by
      have ht : t_f - s ∈ Ioo 0 t_f := ⟨sub_pos.mpr hs.2, sub_lt_self t_f hs.1⟩
      have hd := ((headingOf_hasDerivAt_of_continuousOn htf θ₀ hu.cont ht).comp s
        ((hasDerivAt_id s).const_sub t_f))
      refine hd.congr_deriv ?_
      rw [hu.eq_control (Ioo_subset_Icc_self ht), hpx, hpy]
      dsimp only [x_rev, y_rev]
      ring)
  intro s hs
  obtain ⟨hx_s, hy_s, hθ_s⟩ := huniq s hs
  have hu_s : u (t_f - s) = paramU α β s := by
    rw [hu.eq_control (hmaps hs), hpx, hpy]
    change α * Real.cos β * y_rev s - α * Real.sin β * x_rev s = paramU α β s
    rw [hx_s, hy_s, paramU_def]
    ring
  exact ⟨hx_s, hy_s, hθ_s, hu_s⟩

/-- Boundary counterexample to literal Lemma 2: at `r₀ = t_f = 2`,
the straight-line extremal `u ≡ 0` from `(-2, 0, 0)` is optimal yet vanishes at two distinct
interior times `1/2, 1 ∈ (0, 2)`. -/
theorem lemma2_counterexample_on_boundary :
    let u : ℝ → ℝ := fun _ ↦ 0
    IsExtremal 2 (-2) 0 0 0 0 u ∧ IsOptimalControl 2 (-2) 0 0 u ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧ (1 : ℝ) ∈ Ioo (0 : ℝ) 2 ∧ (1 / 2 : ℝ) ≠ 1 ∧
      u (1 / 2) = 0 ∧ u 1 = 0 := by
  intro u
  have h1 := lemma1_counterexample_on_boundary
  exact ⟨h1.1, h1.2.1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, rfl, rfl⟩

private lemma two_mul_halfPeriod_le_of_two_interior_paramEta_eq_zero {α β s_a s_b : ℝ}
    (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) (hsa : 0 < s_a) (hsab : s_a < s_b)
    (hηa : paramEta α β s_a = 0) (hηb : paramEta α β s_b = 0) :
    2 * halfPeriod α β ≤ s_b := by
  let s₁ := halfPeriod α β
  have hs₁_le_a : s₁ ≤ s_a := by
    by_contra! hlt
    exact (paramEta_pos_on_Ioo_halfPeriod hα hβ ⟨hsa, hlt⟩).ne' hηa
  have hs₁_lt_b : s₁ < s_b := lt_of_le_of_lt hs₁_le_a hsab
  by_contra! hlt
  have hmem : s_b - s₁ ∈ Ioo 0 s₁ := ⟨sub_pos.mpr hs₁_lt_b, by linarith⟩
  have heq := paramEta_halfPeriod_add hα hβ hmem.1.le
  rw [show s₁ + (s_b - s₁) = s_b by ring] at heq
  have hpos := paramEta_pos_on_Ioo_halfPeriod hα hβ hmem
  linarith

/-- Repaired Lemma 2: under `r₀ < t_f`, any Pontryagin extremal
control vanishing at two distinct interior times `t₁ ≠ t₂ ∈ (0, t_f)` cannot be optimal. -/
theorem lemma2_repaired {t_f x₀ y₀ θ₀ p_x p_y : ℝ} {u : ℝ → ℝ}
    (hr : polarRadius x₀ y₀ < t_f) (hext : IsExtremal t_f x₀ y₀ θ₀ p_x p_y u)
    (hzeros : ∃ t₁ ∈ Ioo 0 t_f, ∃ t₂ ∈ Ioo 0 t_f, t₁ ≠ t₂ ∧ u t₁ = 0 ∧ u t₂ = 0) :
    ¬ IsOptimalControl t_f x₀ y₀ θ₀ u := by
  intro hopt
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, hu1, hu2⟩ := hzeros
  let φ := -headingOf θ₀ u t_f
  let x₀' := x₀ * Real.cos φ - y₀ * Real.sin φ
  let y₀' := x₀ * Real.sin φ + y₀ * Real.cos φ
  let θ₀' := θ₀ + φ
  let p_x' := p_x * Real.cos φ - p_y * Real.sin φ
  let p_y' := p_x * Real.sin φ + p_y * Real.cos φ
  have hext_rot : IsExtremal t_f x₀' y₀' θ₀' p_x' p_y' u := hext.rotate φ
  have hopt_rot : IsOptimalControl t_f x₀' y₀' θ₀' u :=
    (isOptimalControl_rotate_iff φ).mpr hopt
  have hr_rot : polarRadius x₀' y₀' < t_f := by
    rw [show polarRadius x₀' y₀' = polarRadius x₀ y₀ from polarRadius_rotate x₀ y₀ φ]
    exact hr
  have hθf_rot : headingOf θ₀' u t_f = 0 := by
    dsimp only [θ₀', φ]
    rw [headingOf_add_const]
    ring
  have hred : ∃ x₁ y₁ θ₁ q_x q_y : ℝ, ∃ v : ℝ → ℝ,
      polarRadius x₁ y₁ < t_f ∧
      IsExtremal t_f x₁ y₁ θ₁ q_x q_y v ∧
      IsOptimalControl t_f x₁ y₁ θ₁ v ∧
      headingOf θ₁ v t_f = 0 ∧
      0 ≤ q_y ∧
      v t₁ = 0 ∧ v t₂ = 0 := by
    rcases le_or_gt 0 p_y' with hpy_nn | hpy_neg
    · exact ⟨x₀', y₀', θ₀', p_x', p_y', u,
        hr_rot, hext_rot, hopt_rot, hθf_rot, hpy_nn, hu1, hu2⟩
    · refine ⟨x₀', -y₀', -θ₀', p_x', -p_y', fun s ↦ -u s, ?_, hext_rot.neg,
        isOptimalControl_neg_iff.mpr hopt_rot, ?_, by linarith, ?_, ?_⟩
      · rw [polarRadius_neg_y]; exact hr_rot
      · rw [headingOf_neg, hθf_rot, neg_zero]
      · simp [hu1]
      · simp [hu2]
  obtain ⟨x₁, y₁, θ₁, q_x, q_y, v, hr1, hext1, hopt1, hθf1, hqy_nn, hv1, hv2⟩ := hred
  let α := Real.sqrt (q_x ^ 2 + q_y ^ 2)
  obtain ⟨β, hβ_mem, hα_pos, hqx, hqy⟩ :=
    exists_polar_of_ne_zero (hext1.ne_zero_of_dist_lt hr1) hqy_nn
  change 0 < α at hα_pos
  change q_x = α * Real.cos β at hqx
  change q_y = α * Real.sin β at hqy
  have hcorr := extremal_eq_paramTriple_rev hext1 hθf1 hqx hqy
  have hβ_Ioo : β ∈ Ioo 0 Real.pi := by
    have hne0 : β ≠ 0 := by
      rintro rfl
      have hv0 : ∀ t ∈ Icc 0 t_f, v t = 0 := fun t ht ↦ by
        have hts : t_f - t ∈ Icc 0 t_f := ⟨sub_nonneg.mpr ht.2, sub_le_self t_f ht.1⟩
        have hveq := (hcorr (t_f - t) hts).2.2.2
        rw [sub_sub_cancel] at hveq
        rcases eq_or_lt_of_le hts.1 with hs0 | hs_pos
        · rw [← hs0, paramU_zero] at hveq; exact hveq
        · rw [(param_at_zero_obs α hs_pos).2.2.2.2] at hveq; exact hveq
      have hr_eq := polarRadius_eq_time_of_isFeasibleControl_of_eq_zero
        hext1.isFeasibleControl hv0
      linarith
    have hne_pi : β ≠ Real.pi := by
      rintro rfl
      have hv0 : ∀ t ∈ Icc 0 t_f, v t = 0 := fun t ht ↦ by
        have hts : t_f - t ∈ Icc 0 t_f := ⟨sub_nonneg.mpr ht.2, sub_le_self t_f ht.1⟩
        have hveq := (hcorr (t_f - t) hts).2.2.2
        rw [sub_sub_cancel] at hveq
        rcases eq_or_lt_of_le hts.1 with hs0 | hs_pos
        · rw [← hs0, paramU_zero] at hveq; exact hveq
        · rw [(param_at_pi_obs α hs_pos).2.2.2.2] at hveq; exact hveq
      have hr_eq := polarRadius_eq_time_of_isFeasibleControl_of_eq_zero
        hext1.isFeasibleControl hv0
      linarith
    exact ⟨lt_of_le_of_ne hβ_mem.1 hne0.symm, lt_of_le_of_ne hβ_mem.2 hne_pi⟩
  have h_pair : ∃ a ∈ Ioo 0 t_f, ∃ b ∈ Ioo 0 t_f, a < b ∧ v a = 0 ∧ v b = 0 := by
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact ⟨t₁, ht₁, t₂, ht₂, h12, hv1, hv2⟩
    · exact ⟨t₂, ht₂, t₁, ht₁, h21, hv2, hv1⟩
  obtain ⟨a, ha, b, hb, hab, hva, hvb⟩ := h_pair
  let s_a := t_f - b
  let s_b := t_f - a
  have hsa_mem : s_a ∈ Ioo 0 t_f := ⟨sub_pos.mpr hb.2, sub_lt_self t_f hb.1⟩
  have hsb_mem : s_b ∈ Ioo 0 t_f := ⟨sub_pos.mpr ha.2, sub_lt_self t_f ha.1⟩
  have hsab : s_a < s_b := by dsimp only [s_a, s_b]; linarith
  have hηa : paramEta α β s_a = 0 := by
    have hveq := (hcorr s_a (Ioo_subset_Icc_self hsa_mem)).2.2.2
    rw [show t_f - s_a = b by dsimp only [s_a]; ring, hvb, paramU_eq_mul_paramEta] at hveq
    exact (mul_eq_zero.mp hveq.symm).resolve_left hα_pos.ne'
  have hηb : paramEta α β s_b = 0 := by
    have hveq := (hcorr s_b (Ioo_subset_Icc_self hsb_mem)).2.2.2
    rw [show t_f - s_b = a by dsimp only [s_b]; ring, hva, paramU_eq_mul_paramEta] at hveq
    exact (mul_eq_zero.mp hveq.symm).resolve_left hα_pos.ne'
  let s₁ := halfPeriod α β
  have hs₁_pos : 0 < s₁ := halfPeriod_pos hα_pos hβ_Ioo
  have h2s₁_le : 2 * s₁ ≤ s_b :=
    two_mul_halfPeriod_le_of_two_interior_paramEta_eq_zero hα_pos hβ_Ioo hsa_mem.1 hsab hηa hηb
  have h2s₁_lt : 2 * s₁ < t_f := lt_of_le_of_lt h2s₁_le hsb_mem.2
  have hs₁_Ioo : s₁ ∈ Ioo 0 t_f := ⟨hs₁_pos, by linarith⟩
  have h2s₁_Ioo : 2 * s₁ ∈ Ioo 0 t_f := ⟨by linarith, h2s₁_lt⟩
  have hncol := interior_velocity_not_collinear_of_optimal hr1 hopt1 hext1.cont
  by_cases hxi0 : paramXi α β s₁ = 0
  · have hR0 : paramR α β s₁ = 0 := by
      rw [paramR_eq_sqrt_xi_eta, hxi0, paramEta_halfPeriod hα_pos hβ_Ioo]; simp
    have ht_star : t_f - s₁ ∈ Ioo 0 t_f := ⟨sub_pos.mpr hs₁_Ioo.2, sub_lt_self t_f hs₁_Ioo.1⟩
    obtain ⟨hx_eq, hy_eq, _, _⟩ := hcorr s₁ (Ioo_subset_Icc_self hs₁_Ioo)
    have hr_pos := (lemma1_repaired_interior_polar hr1 hopt1 hext1.cont).1 (t_f - s₁) ht_star
    rw [hx_eq, hy_eq, ← paramR_def, hR0] at hr_pos
    exact lt_irrefl 0 hr_pos
  · have hDs1 : paramD α β s₁ = paramXi α β s₁ * Real.sin β := by
      rw [paramD_def, paramPsi_halfPeriod hα_pos hβ_Ioo, paramEta_halfPeriod hα_pos hβ_Ioo,
        Real.sin_sub_two_pi, zero_mul, sub_zero]
    have hD2s1 : paramD α β (2 * s₁) = -2 * (paramXi α β s₁ * Real.sin β) := by
      have hxi2 : paramXi α β (2 * s₁) = 2 * paramXi α β s₁ := by
        simpa using paramXi_nat_mul_halfPeriod hα_pos hβ_Ioo 2
      have heta2 : paramEta α β (2 * s₁) = 0 := by
        simpa using paramEta_nat_mul_halfPeriod hα_pos hβ_Ioo 2
      have hpsi2 : paramPsi α β (2 * s₁) = -β := by
        have h := paramPsi_two_mul_halfPeriod_add hα_pos hβ_Ioo le_rfl
        simpa [paramPsi_zero] using h
      rw [paramD_def, hxi2, heta2, hpsi2, Real.sin_neg, zero_mul, sub_zero]
      ring
    have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_Ioo.1 hβ_Ioo.2
    have hprod_ne : paramXi α β s₁ * Real.sin β ≠ 0 := mul_ne_zero hxi0 hsin_pos.ne'
    have hs_star_ex : ∃ s_star ∈ Ioo s₁ (2 * s₁), paramD α β s_star = 0 := by
      have hcD : ContinuousOn (paramD α β) (Icc s₁ (2 * s₁)) :=
        (continuousOn_paramD α β).mono (fun s hs ↦ hs₁_pos.le.trans hs.1)
      rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
      · have h0_mem : (0 : ℝ) ∈ Icc (paramD α β s₁) (paramD α β (2 * s₁)) := by
          rw [hDs1, hD2s1]; exact ⟨hneg.le, by linarith⟩
        obtain ⟨s_star, hs_mem, hD0⟩ := intermediate_value_Icc (by linarith) hcD h0_mem
        refine ⟨s_star, ⟨lt_of_le_of_ne hs_mem.1 ?_, lt_of_le_of_ne hs_mem.2 ?_⟩, hD0⟩
        · intro heq; rw [← heq, hDs1] at hD0; exact hneg.ne hD0
        · intro heq; rw [heq, hD2s1] at hD0; linarith
      · have h0_mem : (0 : ℝ) ∈ Icc (paramD α β (2 * s₁)) (paramD α β s₁) := by
          rw [hDs1, hD2s1]; exact ⟨by linarith, hpos.le⟩
        obtain ⟨s_star, hs_mem, hD0⟩ := intermediate_value_Icc' (by linarith) hcD h0_mem
        refine ⟨s_star, ⟨lt_of_le_of_ne hs_mem.1 ?_, lt_of_le_of_ne hs_mem.2 ?_⟩, hD0⟩
        · intro heq; rw [← heq, hDs1] at hD0; exact hpos.ne' hD0
        · intro heq; rw [heq, hD2s1] at hD0; linarith
    obtain ⟨s_star, hs_star, hD0⟩ := hs_star_ex
    have hs_star_Ioo : s_star ∈ Ioo 0 t_f := ⟨hs₁_pos.trans hs_star.1, hs_star.2.trans h2s₁_lt⟩
    have ht_star_Ioo : t_f - s_star ∈ Ioo 0 t_f :=
      ⟨sub_pos.mpr hs_star_Ioo.2, sub_lt_self t_f hs_star_Ioo.1⟩
    obtain ⟨hx_eq, hy_eq, hθ_eq, _⟩ := hcorr s_star (Ioo_subset_Icc_self hs_star_Ioo)
    have hcol_star :
        posXOf x₁ θ₁ v (t_f - s_star) * Real.sin (headingOf θ₁ v (t_f - s_star)) -
          posYOf y₁ θ₁ v (t_f - s_star) * Real.cos (headingOf θ₁ v (t_f - s_star)) = 0 := by
      rw [hx_eq, hy_eq, hθ_eq, ← paramD_eq_cartesian, hD0]
    exact hncol (t_f - s_star) ht_star_Ioo hcol_star

end Papers.arxiv_2201_02021
