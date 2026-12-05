/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2210_06119.PolarCenterGraph

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.Analytic.Complexification.Neighborhood

/-!
# Cauchy Bounds and Trigonometric Polynomial Taylor Coefficients of the Polar Cylinder

Cauchy bounds via complexification and Cauchy integral estimates, and homogeneous
trigonometric-polynomial degree bounds (`IsTrigPoly n (c_ext n)`) for the Taylor coefficients
of the `2π`-periodic invariant cylinder `h_pol(ρ, θ)` for Murad Banaji, Balázs Boros, and Josef
Hofbauer, *The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation*
(`arXiv:2210.06119`), formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_06119.exists_cauchy_bound_h_pol`: uniform Cauchy estimates and power-series
  convergence in `ρ` for `h_pol(ρ, θ)` on `θ ∈ [0, 2π]`.
- `Papers.arxiv_2210_06119.isTrigPoly_taylor_h_pol`: inductive trigonometric-polynomial degree
  bound (`IsTrigPoly n (c_ext n)`) for the `n`-th Taylor coefficient of `h_pol(ρ, θ)` at `ρ = 0`.

## Source correspondence

- `sections/3_analysis.tex`:
  - Cauchy bounds and homogeneous trigonometric polynomial degree of the Taylor coefficients of
    `h_pol(ρ, θ)` (`lines 126–138`): `exists_cauchy_bound_h_pol`, `isTrigPoly_taylor_h_pol`.
-/

@[expose] public section

open Filter Function Metric ODE Set
open scoped ContDiff Topology

namespace Papers.arxiv_2210_06119

/-! ## 1. Complexification, Cauchy Bounds, and Taylor Series of `h_pol(ρ, θ)` -/

private lemma iteratedDeriv_ofReal_comp_eq {f : ℝ → ℝ} {F : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 δ))
    (hmatch : ∀ x ∈ Metric.ball (0 : ℝ) δ, F (x : ℂ) = (f x : ℂ)) (n : ℕ) :
    iteratedDeriv n F 0 = ((iteratedDeriv n f 0 : ℝ) : ℂ) := by
  have hFk_diffOn : ∀ k : ℕ, DifferentiableOn ℂ (iteratedDeriv k F) (Metric.ball 0 δ) := by
    intro k
    induction k with
    | zero => simpa using hF
    | succ m ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv Metric.isOpen_ball
  have hgen : ∀ m : ℕ, ∀ x ∈ Metric.ball (0 : ℝ) δ,
      iteratedDeriv m F (x : ℂ) = ((iteratedDeriv m f x : ℝ) : ℂ) := by
    intro m
    induction m with
    | zero =>
        intro x hx; simpa using hmatch x hx
    | succ k ih =>
        intro x hx
        rw [iteratedDeriv_succ, iteratedDeriv_succ]
        have hxC : (x : ℂ) ∈ Metric.ball 0 δ := by
          simpa [Metric.mem_ball, dist_zero_right] using hx
        have hF_diff : DifferentiableAt ℂ (iteratedDeriv k F) (x : ℂ) :=
          (hFk_diffOn k).differentiableAt (Metric.isOpen_ball.mem_nhds hxC)
        have hF_real : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ))
            (deriv (iteratedDeriv k F) (x : ℂ)) x := by
          convert HasDerivAt.scomp (𝕜 := ℝ) x hF_diff.hasDerivAt
            Complex.ofRealCLM.hasDerivAt using 1
          · ext t; rfl
          · simp [Complex.ofRealCLM_apply]
        have hf_anal : AnalyticAt ℝ (fun t : ℝ ↦ iteratedDeriv k f t) x := by
          have hFk_real : AnalyticAt ℝ (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ)) x :=
            (((hFk_diffOn k).analyticAt (Metric.isOpen_ball.mem_nhds hxC)).restrictScalars
              (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt x)
          have h1 : AnalyticAt ℝ (fun t : ℝ ↦ (iteratedDeriv k F (t : ℂ)).re) x :=
            (Complex.reCLM.analyticAt _).comp hFk_real
          refine h1.congr
            (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun t ht ↦ ?_)
          rw [ih t ht, Complex.ofReal_re]
        have hf_deriv : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ))
            ((deriv (iteratedDeriv k f) x : ℝ) : ℂ) x := by
          convert ((Complex.ofRealCLM.hasFDerivAt).comp x
            hf_anal.differentiableAt.hasFDerivAt).hasDerivAt using 1
          · ext t; rfl
          · simp [Complex.ofRealCLM_apply, ContinuousLinearMap.comp_apply]
        have hev : (fun t : ℝ ↦ iteratedDeriv k F (t : ℂ)) =ᶠ[𝓝 x]
            fun t : ℝ ↦ ((iteratedDeriv k f t : ℝ) : ℂ) :=
          Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun t ht ↦ ih t ht
        exact (hF_real.congr_of_eventuallyEq hev.symm).unique hf_deriv
  simpa using hgen n 0 (Metric.mem_ball_self hδ)

theorem exists_cauchy_bound_h_pol {δ₁ ε : ℝ} (hδ₁ : 0 < δ₁) (hε : 0 < ε)
    {h_pol : ℝ → ℝ → ℝ}
    (hh_an : AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ ↦ h_pol (u 0) (u 1))
      {u : Fin 2 → ℝ | u 0 ∈ Metric.ball (0 : ℝ) δ₁ ∧ u 1 ∈ Ioo (-ε) (2 * Real.pi + ε)}) :
    ∃ (δ₂ M : ℝ), 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ 0 ≤ M ∧
      (∀ n : ℕ, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        |iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0 / (n.factorial : ℝ)| ≤ M / δ₂ ^ n) ∧
      (∀ ρ ∈ Metric.ball (0 : ℝ) δ₂, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        HasSum (fun n : ℕ ↦
          (iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0 / (n.factorial : ℝ)) * ρ ^ n) (h_pol ρ θ)) := by
  have hU_open : IsOpen
      {u : Fin 2 → ℝ | u 0 ∈ Metric.ball (0 : ℝ) δ₁ ∧ u 1 ∈ Ioo (-ε) (2 * Real.pi + ε)} :=
    IsOpen.and (Metric.isOpen_ball.preimage (continuous_apply 0))
      (isOpen_Ioo.preimage (continuous_apply 1))
  obtain ⟨W, hW_open, hW_real, _, H, hH_an, hH_real, _⟩ := hh_an.exists_complexification hU_open
  have hmem_W : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), (![(0 : ℂ), (θ : ℂ)] : Fin 2 → ℂ) ∈ W := by
    intro θ hθ
    have hvec : (fun i : Fin 2 ↦ ((![(0 : ℝ), θ] i : ℝ) : ℂ)) = ![(0 : ℂ), (θ : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rw [← hvec, hW_real]
    exact ⟨by simp [Metric.mem_ball, hδ₁], ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩⟩
  have hloc : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ∃ r : ℝ, 0 < r ∧ r ≤ δ₁ ∧
        Metric.closedBall (![(0 : ℂ), (θ : ℂ)] : Fin 2 → ℂ) r ⊆ W ∧
        ∀ z ∈ Metric.closedBall (![(0 : ℂ), (θ : ℂ)] : Fin 2 → ℂ) r,
          ‖H z‖ ≤ ‖H ![(0 : ℂ), (θ : ℂ)]‖ + 1 := by
    intro θ hθ
    let p : Fin 2 → ℂ := ![(0 : ℂ), (θ : ℂ)]
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds (hmem_W θ hθ))
    have hcont : ContinuousAt H p := (hH_an p (hmem_W θ hθ)).continuousAt
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (Metric.ball_mem_nhds (H p) zero_lt_one))
    let r : ℝ := min (min r₁ r₂) δ₁ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    have hr_lt1 : r < r₁ := by
      have : r ≤ r₁ / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two
      linarith
    have hr_lt2 : r < r₂ := by
      have : r ≤ r₂ / 2 := div_le_div_of_nonneg_right
        ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two
      linarith
    have hr_le_δ₁ : r ≤ δ₁ := by
      have : r ≤ δ₁ / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      linarith
    refine ⟨r, hr, hr_le_δ₁,
      (Metric.closedBall_subset_ball hr_lt1).trans hr₁_sub, fun z hz ↦ ?_⟩
    have hz2 : H z ∈ Metric.ball (H p) 1 := hr₂_sub (Metric.closedBall_subset_ball hr_lt2 hz)
    rw [Metric.mem_ball, dist_eq_norm] at hz2
    have htri : ‖H z‖ ≤ ‖H z - H p‖ + ‖H p‖ := by
      simpa [sub_add_cancel] using norm_add_le (H z - H p) (H p)
    linarith
  choose r_cov hr_pos hr_le hball_W hball_bd using hloc
  let r_fn : ℝ → ℝ := fun θ ↦ if hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi) then r_cov θ hθ else 1
  have hr_fn_pos : ∀ θ : ℝ, 0 < r_fn θ := fun θ ↦ by
    dsimp [r_fn]; split_ifs with hθ
    · exact hr_pos θ hθ
    · exact zero_lt_one
  obtain ⟨s, hs_sub, hs_cov⟩ := isCompact_Icc.elim_nhds_subcover
    (fun θ : ℝ ↦ Metric.ball θ (r_fn θ)) (fun θ _ ↦ Metric.ball_mem_nhds θ (hr_fn_pos θ))
  have hs_ne : s.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨le_rfl, by positivity⟩
    obtain ⟨θ, hθs, _⟩ := mem_iUnion₂.mp (hs_cov h0_mem)
    exact ⟨θ, hθs⟩
  let δ₂ : ℝ := min δ₁ (s.inf' hs_ne r_fn)
  let M : ℝ := s.sup' hs_ne fun θ ↦ ‖H ![(0 : ℂ), (θ : ℂ)]‖ + 1
  have hδ₂ : 0 < δ₂ := lt_min hδ₁ ((Finset.lt_inf'_iff hs_ne).mpr fun θ _ ↦ hr_fn_pos θ)
  have hδ₂_le : δ₂ ≤ δ₁ := min_le_left _ _
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨θ₀, hθ₀s⟩ := hs_ne
    have hle := Finset.le_sup' (s := s) (fun θ ↦ ‖H ![(0 : ℂ), (θ : ℂ)]‖ + 1) hθ₀s
    have hpos : (0 : ℝ) ≤ ‖H ![(0 : ℂ), (θ₀ : ℂ)]‖ + 1 := by positivity
    exact hpos.trans hle
  have hunif : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ z ∈ Metric.closedBall (0 : ℂ) δ₂,
      (![z, (θ : ℂ)] : Fin 2 → ℂ) ∈ W ∧ ‖H ![z, (θ : ℂ)]‖ ≤ M := by
    intro θ hθ z hz
    obtain ⟨θ₀, hθ₀s, hθ_ball⟩ := mem_iUnion₂.mp (hs_cov hθ)
    have hθ₀_icc := hs_sub θ₀ hθ₀s
    have hδ₂_le_r : δ₂ ≤ r_cov θ₀ hθ₀_icc := by
      have h1 := (min_le_right δ₁ (s.inf' hs_ne r_fn)).trans (Finset.inf'_le r_fn hθ₀s)
      have hr_eq : r_fn θ₀ = r_cov θ₀ hθ₀_icc := by
        dsimp [r_fn]; simp only [hθ₀_icc, ↓reduceDIte]
      rwa [hr_eq] at h1
    have hz_mem : (![z, (θ : ℂ)] : Fin 2 → ℂ) ∈
        Metric.closedBall (![(0 : ℂ), (θ₀ : ℂ)] : Fin 2 → ℂ) (r_cov θ₀ hθ₀_icc) := by
      rw [Metric.mem_closedBall, dist_pi_le_iff (hr_pos θ₀ hθ₀_icc).le]
      intro i; fin_cases i
      · rw [Metric.mem_closedBall, dist_zero_right] at hz
        simpa [dist_zero_right] using hz.trans hδ₂_le_r
      · rw [Metric.mem_ball, Real.dist_eq] at hθ_ball
        have hr_eq : r_fn θ₀ = r_cov θ₀ hθ₀_icc := by
          dsimp [r_fn]; simp only [hθ₀_icc, ↓reduceDIte]
        have hθ_ball' : |θ - θ₀| < r_cov θ₀ hθ₀_icc := by rwa [hr_eq] at hθ_ball
        have hd : dist (θ : ℂ) (θ₀ : ℂ) = |θ - θ₀| := by
          rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        simpa [hd] using hθ_ball'.le
    exact ⟨hball_W θ₀ hθ₀_icc hz_mem,
      (hball_bd θ₀ hθ₀_icc _ hz_mem).trans
        (Finset.le_sup' (s := s) (fun t ↦ ‖H ![(0 : ℂ), (t : ℂ)]‖ + 1) hθ₀s)⟩
  refine ⟨δ₂, M, hδ₂, hδ₂_le, hM_nonneg, ?_, ?_⟩
  · intro n θ hθ
    let f_θ : ℂ → ℂ := fun z ↦ H ![z, (θ : ℂ)]
    have hf_diff : DifferentiableOn ℂ f_θ (Metric.closedBall 0 δ₂) := by
      intro z hz
      have hmap : AnalyticAt ℂ (fun w : ℂ ↦ (![w, (θ : ℂ)] : Fin 2 → ℂ)) z := by
        refine analyticAt_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact analyticAt_id
        · exact analyticAt_const
      have hcomp := AnalyticAt.comp (g := H) (f := fun w : ℂ ↦ (![w, (θ : ℂ)] : Fin 2 → ℂ))
        (hH_an ![z, (θ : ℂ)] (hunif θ hθ z hz).1) hmap
      exact hcomp.differentiableAt.differentiableWithinAt
    have hmatch : ∀ x ∈ Metric.ball (0 : ℝ) δ₂, f_θ (x : ℂ) = (h_pol x θ : ℂ) := by
      intro x hx
      have hx1 : x ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball hδ₂_le hx
      have hvec : (fun i : Fin 2 ↦ ((![x, θ] i : ℝ) : ℂ)) = ![(x : ℂ), (θ : ℂ)] := by
        ext i; fin_cases i <;> rfl
      dsimp [f_θ]
      rw [← hvec]
      exact hH_real ![x, θ]
        ⟨by simp [hx1], ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩⟩
    have hid_deriv : iteratedDeriv n f_θ 0 =
        ((iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0 : ℝ) : ℂ) :=
      iteratedDeriv_ofReal_comp_eq hδ₂ (hf_diff.mono Metric.ball_subset_closedBall) hmatch n
    have hcauchy_int := hf_diff.circleIntegral_one_div_sub_center_pow_smul hδ₂ n
    have hnorm_le : ‖∮ z in C(0, δ₂), (1 / (z - 0) ^ (n + 1)) • f_θ z‖ ≤
        2 * Real.pi * δ₂ * ((δ₂⁻¹) ^ (n + 1) * M) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hδ₂.le fun z hz ↦ ?_
      have hz_sph : z ∈ Metric.sphere (0 : ℂ) δ₂ := hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      rw [smul_eq_mul, norm_mul, one_div, norm_inv, norm_pow, sub_zero, hz, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (hunif θ hθ z (Metric.sphere_subset_closedBall hz_sph)).2
        (by positivity)
    rw [hcauchy_int, hid_deriv, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs] at hnorm_le
    have h2pi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hδ₂_ne : δ₂ ≠ 0 := hδ₂.ne'
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    rw [abs_div, abs_of_pos hfac_pos]
    have hmul : 2 * Real.pi * (|iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0| / (n.factorial : ℝ)) ≤
        2 * Real.pi * (M / δ₂ ^ n) := by
      calc 2 * Real.pi * (|iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0| / (n.factorial : ℝ))
        _ = 2 * Real.pi / (n.factorial : ℝ) * |iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0| := by ring
        _ ≤ 2 * Real.pi * δ₂ * ((δ₂⁻¹) ^ (n + 1) * M) := hnorm_le
        _ = 2 * Real.pi * (M / δ₂ ^ n) := by
            rw [pow_succ, inv_pow]; field_simp [hδ₂_ne]
    exact le_of_mul_le_mul_left hmul Real.two_pi_pos
  · intro ρ hρ θ hθ
    let f_θ : ℂ → ℂ := fun z ↦ H ![z, (θ : ℂ)]
    have hf_diff : DifferentiableOn ℂ f_θ (Metric.ball 0 δ₂) := by
      intro z hz
      have hmap : AnalyticAt ℂ (fun w : ℂ ↦ (![w, (θ : ℂ)] : Fin 2 → ℂ)) z := by
        refine analyticAt_pi_iff.mpr fun i ↦ ?_
        fin_cases i
        · exact analyticAt_id
        · exact analyticAt_const
      have hcomp := AnalyticAt.comp (g := H) (f := fun w : ℂ ↦ (![w, (θ : ℂ)] : Fin 2 → ℂ))
        (hH_an ![z, (θ : ℂ)] (hunif θ hθ z (Metric.ball_subset_closedBall hz)).1) hmap
      exact hcomp.differentiableAt.differentiableWithinAt
    have hmatch : ∀ x ∈ Metric.ball (0 : ℝ) δ₂, f_θ (x : ℂ) = (h_pol x θ : ℂ) := by
      intro x hx
      have hx1 : x ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball hδ₂_le hx
      have hvec : (fun i : Fin 2 ↦ ((![x, θ] i : ℝ) : ℂ)) = ![(x : ℂ), (θ : ℂ)] := by
        ext i; fin_cases i <;> rfl
      dsimp [f_θ]
      rw [← hvec]
      exact hH_real ![x, θ]
        ⟨by simp [hx1], ⟨by simp; linarith [hθ.1], by simp; linarith [hθ.2]⟩⟩
    have hρC : (ρ : ℂ) ∈ Metric.ball 0 δ₂ := by
      simpa [Metric.mem_ball, dist_zero_right] using hρ
    have hsumC := Complex.hasSum_taylorSeries_on_ball hf_diff hρC
    have hsum_re := Complex.reCLM.hasSum hsumC
    rw [hmatch ρ hρ, Complex.reCLM_apply, Complex.ofReal_re] at hsum_re
    refine hsum_re.congr_fun fun n ↦ ?_
    rw [iteratedDeriv_ofReal_comp_eq hδ₂ hf_diff hmatch n]
    simp only [Complex.reCLM_apply, smul_eq_mul, sub_zero, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

/-! ## 2. Homogeneous Trigonometric Polynomial Recurrence for the Taylor Coefficients -/

private lemma isTrigPoly_deriv {n : ℕ} {f : ℝ → ℝ} (hf : IsTrigPoly n f) :
    IsTrigPoly n (deriv f) := by
  obtain ⟨a, b, hf_eq⟩ := hf
  refine ⟨fun m ↦ (m : ℝ) * b m, fun m ↦ -(m : ℝ) * a m, fun θ ↦ ?_⟩
  have hd : HasDerivAt
      (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 1),
        if Even (n - m) then a m * Real.cos (m * s) + b m * Real.sin (m * s) else 0)
      (∑ m ∈ Finset.range (n + 1),
        if Even (n - m) then
          ((m : ℝ) * b m) * Real.cos (m * θ) + (-(m : ℝ) * a m) * Real.sin (m * θ)
        else 0) θ := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    by_cases hev : Even (n - m)
    · simp only [hev, ↓reduceIte]
      have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * s) (m : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul (m : ℝ)
      have hcos := ((Real.hasDerivAt_cos ((m : ℝ) * θ)).comp θ hlin).const_mul (a m)
      have hsin := ((Real.hasDerivAt_sin ((m : ℝ) * θ)).comp θ hlin).const_mul (b m)
      refine (hcos.add hsin).congr_deriv ?_
      ring
    · simp only [hev, ↓reduceIte]; exact hasDerivAt_const θ 0
  have hfun : (fun s : ℝ ↦ ∑ m ∈ Finset.range (n + 1),
      if Even (n - m) then a m * Real.cos (m * s) + b m * Real.sin (m * s) else 0) = f := by
    ext s; exact (hf_eq s).symm
  rw [hfun] at hd
  exact hd.deriv

private lemma isTrigPoly_pow_sin (α : ℝ) (n : ℕ) :
    IsTrigPoly n (fun θ ↦ (α * Real.sin θ) ^ n) := by
  induction n with
  | zero => simpa using isTrigPoly_zero_const 1
  | succ k ih =>
      obtain ⟨a, b, heq⟩ := (ih.mul_cos_sin.2).const_mul α
      refine ⟨a, b, fun θ ↦ ?_⟩
      have hterm : α * (Real.sin θ * (α * Real.sin θ) ^ k) = (α * Real.sin θ) ^ (k + 1) := by
        rw [pow_succ]; ring
      dsimp only
      rw [← hterm]
      exact heq θ

private lemma iteratedDeriv_comp_mul_right (g : ℝ → ℝ) (s : ℝ) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun ρ ↦ g (ρ * s)) x = iteratedDeriv n g (x * s) * s ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ k ih =>
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hfun : (iteratedDeriv k fun ρ ↦ g (ρ * s)) =
          fun ρ ↦ iteratedDeriv k g (ρ * s) * s ^ k := by
        ext ρ; exact ih ρ
      rw [hfun, deriv_mul_const_field]
      have hcomp : deriv (fun ρ ↦ iteratedDeriv k g (ρ * s)) x =
          deriv (iteratedDeriv k g) (x * s) * s := by
        by_cases hs : s = 0
        · subst hs; simp
        · by_cases hd : DifferentiableAt ℝ (iteratedDeriv k g) (x * s)
          · have hlin : HasDerivAt (fun ρ : ℝ ↦ ρ * s) s x := by
              simpa using (hasDerivAt_id x).mul_const s
            exact (hd.hasDerivAt.comp x hlin).deriv
          · have hnot : ¬ DifferentiableAt ℝ (fun ρ ↦ iteratedDeriv k g (ρ * s)) x := by
              intro hdiff
              have hdiff' : DifferentiableAt ℝ (fun ρ ↦ iteratedDeriv k g (ρ * s))
                  ((x * s) * s⁻¹) := by
                rwa [mul_assoc, mul_inv_cancel₀ hs, mul_one]
              have hinv : DifferentiableAt ℝ
                  (fun u ↦ (fun ρ ↦ iteratedDeriv k g (ρ * s)) (u * s⁻¹)) (x * s) :=
                DifferentiableAt.comp (g := fun ρ ↦ iteratedDeriv k g (ρ * s))
                  (f := fun u : ℝ ↦ u * s⁻¹) (x * s) hdiff'
                  (differentiableAt_id.mul_const s⁻¹)
              have heq : (fun u ↦ iteratedDeriv k g ((u * s⁻¹) * s)) = iteratedDeriv k g := by
                ext u; simp [hs]
              rw [heq] at hinv
              exact hd hinv
            rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hd,
              zero_mul]
      rw [hcomp, pow_succ]
      ring

private lemma isTrigPoly_iteratedDeriv_comp_sin (g : ℝ → ℝ) (α : ℝ) (n : ℕ) :
    IsTrigPoly n (fun θ ↦
      iteratedDeriv n (fun ρ ↦ g (ρ * (α * Real.sin θ))) 0 / (n.factorial : ℝ)) := by
  have hfun : (fun θ : ℝ ↦
      iteratedDeriv n (fun ρ ↦ g (ρ * (α * Real.sin θ))) 0 / (n.factorial : ℝ)) =
      fun θ : ℝ ↦ (iteratedDeriv n g 0 / (n.factorial : ℝ)) * (α * Real.sin θ) ^ n := by
    ext θ
    rw [iteratedDeriv_comp_mul_right, zero_mul]
    ring
  rw [hfun]
  exact (isTrigPoly_pow_sin α n).const_mul _

private lemma isTrigPoly_iteratedDeriv_exp_comp {ε : ℝ} {u : ℝ → ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hu_an : ∀ θ : ℝ, AnalyticAt ℝ (fun ρ ↦ u ρ θ) 0)
    (hu0 : ∀ θ : ℝ, u 0 θ = 0)
    {u_model : ℕ → ℝ → ℝ}
    (hu_mod_trig : ∀ k : ℕ, 1 ≤ k → k < n → IsTrigPoly k (u_model k))
    (hu_mod_eq : ∀ k : ℕ, 1 ≤ k → k < n → ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
      u_model k θ = iteratedDeriv k (fun ρ ↦ u ρ θ) 0 / (k.factorial : ℝ)) :
    ∃ R : ℝ → ℝ, IsTrigPoly n R ∧
      ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
        iteratedDeriv n (fun ρ ↦ Real.exp (u ρ θ)) 0 / (n.factorial : ℝ) =
          iteratedDeriv n (fun ρ ↦ u ρ θ) 0 / (n.factorial : ℝ) + R θ := by
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (∀ k : ℕ, 1 ≤ k → k < m →
        ∃ ek : ℝ → ℝ, IsTrigPoly k ek ∧ ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
          ek θ = iteratedDeriv k (fun ρ ↦ Real.exp (u ρ θ)) 0 / (k.factorial : ℝ)) →
      (∀ k : ℕ, 1 ≤ k → k < m →
        ∃ uk : ℝ → ℝ, IsTrigPoly k uk ∧ ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
          uk θ = iteratedDeriv k (fun ρ ↦ u ρ θ) 0 / (k.factorial : ℝ)) →
      ∃ R : ℝ → ℝ, IsTrigPoly m R ∧
        ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
          iteratedDeriv m (fun ρ ↦ Real.exp (u ρ θ)) 0 / (m.factorial : ℝ) =
            iteratedDeriv m (fun ρ ↦ u ρ θ) 0 / (m.factorial : ℝ) + R θ := by
    intro m hm1 he_lt hu_lt
    choose ek hek_trig hek_eq using he_lt
    choose uk huk_trig huk_eq using hu_lt
    let m₁ : ℕ := m - 1
    have hm_eq : m₁ + 1 = m := Nat.sub_add_cancel hm1
    let coeff : ℕ → ℝ := fun j ↦
      (((m₁.choose j * j.factorial * (m - j).factorial : ℕ) : ℝ) / (m.factorial : ℝ))
    let term_mod : ℕ → ℝ → ℝ := fun k θ ↦
      if hk : k < m₁ then
        coeff (k + 1) *
          (ek (k + 1) (Nat.succ_pos k) (by omega) θ *
            uk (m - (k + 1)) (by omega) (by omega) θ)
      else 0
    have hsum_trig : ∀ s : Finset ℕ, (∀ k ∈ s, k < m₁) →
        IsTrigPoly m (fun θ ↦ ∑ k ∈ s, term_mod k θ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro _; simpa using isTrigPoly_zero_fun m
      | insert k s hnot ih =>
          intro hs_lt
          have ih' := ih fun j hj ↦ hs_lt j (Finset.mem_insert_of_mem hj)
          have hk_lt : k < m₁ := hs_lt k (Finset.mem_insert_self k s)
          have hmul := (hek_trig (k + 1) (Nat.succ_pos k) (by omega)).mul
            (huk_trig (m - (k + 1)) (by omega) (by omega))
          have hdeg : (k + 1) + (m - (k + 1)) = m := by omega
          rw [hdeg] at hmul
          have hterm_trig : IsTrigPoly m (term_mod k) := by
            have heq : term_mod k = fun θ ↦ coeff (k + 1) *
                (ek (k + 1) (Nat.succ_pos k) (by omega) θ *
                  uk (m - (k + 1)) (by omega) (by omega) θ) := by
              ext θ; simp [term_mod, hk_lt]
            rw [heq]; exact hmul.const_mul (coeff (k + 1))
          convert hterm_trig.add ih' using 1
          ext θ; simp [Finset.sum_insert hnot]
    refine ⟨fun θ ↦ ∑ k ∈ Finset.range m₁, term_mod k θ,
      hsum_trig (Finset.range m₁) fun k hk ↦ Finset.mem_range.mp hk, fun θ hθ ↦ ?_⟩
    have hexp_an : AnalyticAt ℝ (fun ρ ↦ Real.exp (u ρ θ)) 0 := (hu_an θ).rexp'
    have hdu_an : AnalyticAt ℝ (fun ρ ↦ deriv (fun s ↦ u s θ) ρ) 0 := by
      have hfun : (fun ρ ↦ deriv (fun s ↦ u s θ) ρ) =
          fun ρ ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ (fun s ↦ u s θ) ρ) := by
        ext ρ; rfl
      rw [hfun]
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt _).comp (hu_an θ).fderiv
    have hev_deriv : deriv (fun ρ ↦ Real.exp (u ρ θ)) =ᶠ[𝓝 (0 : ℝ)]
        fun ρ ↦ Real.exp (u ρ θ) * deriv (fun s ↦ u s θ) ρ := by
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
        ((isOpen_analyticAt ℝ (fun ρ ↦ u ρ θ)).mem_nhds (hu_an θ))
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ρ hρ
      have hd_u : HasDerivAt (fun s ↦ u s θ) (deriv (fun s ↦ u s θ) ρ) ρ :=
        (hball hρ).differentiableAt.hasDerivAt
      exact ((Real.hasDerivAt_exp (u ρ θ)).comp ρ hd_u).deriv
    have hleib : iteratedDeriv m (fun ρ ↦ Real.exp (u ρ θ)) 0 =
        ∑ j ∈ Finset.range (m₁ + 1),
          (m₁.choose j : ℝ) * iteratedDeriv j (fun ρ ↦ Real.exp (u ρ θ)) 0 *
            iteratedDeriv (m₁ - j) (fun ρ ↦ deriv (fun s ↦ u s θ) ρ) 0 := by
      rw [← hm_eq, iteratedDeriv_succ', hev_deriv.iteratedDeriv_eq]
      exact iteratedDeriv_mul (hexp_an.contDiffAt.of_le le_top) (hdu_an.contDiffAt.of_le le_top)
    rw [hleib, Finset.sum_range_succ']
    have h0_term : (m₁.choose 0 : ℝ) * iteratedDeriv 0 (fun ρ ↦ Real.exp (u ρ θ)) 0 *
        iteratedDeriv (m₁ - 0) (fun ρ ↦ deriv (fun s ↦ u s θ) ρ) 0 =
        iteratedDeriv m (fun ρ ↦ u ρ θ) 0 := by
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, hu0 θ,
        Real.exp_zero, Nat.sub_zero]
      rw [← iteratedDeriv_succ', hm_eq]
    rw [h0_term, add_comm, add_div]
    congr 1
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < m₁ := Finset.mem_range.mp hk
    have hsub_eq : m₁ - (k + 1) + 1 = m - (k + 1) := by omega
    have hdu_k : iteratedDeriv (m₁ - (k + 1)) (fun ρ ↦ deriv (fun s ↦ u s θ) ρ) 0 =
        iteratedDeriv (m - (k + 1)) (fun ρ ↦ u ρ θ) 0 := by
      rw [← iteratedDeriv_succ', hsub_eq]
    rw [hdu_k]
    have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have hfac2 : ((m - (k + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hfacm : (m.factorial : ℝ) ≠ 0 := by positivity
    simp only [term_mod, hk_lt, ↓reduceDIte]
    rw [hek_eq (k + 1) (Nat.succ_pos k) (by omega) θ hθ,
      huk_eq (m - (k + 1)) (by omega) (by omega) θ hθ]
    dsimp [coeff]
    push_cast
    field_simp [hfac1, hfac2, hfacm]
  have he_lt : ∀ j : ℕ, 1 ≤ j → j < n →
      ∃ ej : ℝ → ℝ, IsTrigPoly j ej ∧ ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
        ej θ = iteratedDeriv j (fun ρ ↦ Real.exp (u ρ θ)) 0 / (j.factorial : ℝ) := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind m ihm =>
        intro hm1 hmn
        obtain ⟨R, hR_trig, hR_eq⟩ := hstep m hm1
          (fun k hk1 hkm ↦ ihm k hkm hk1 (lt_trans hkm hmn))
          (fun k hk1 hkm ↦ ⟨u_model k, hu_mod_trig k hk1 (lt_trans hkm hmn),
            hu_mod_eq k hk1 (lt_trans hkm hmn)⟩)
        refine ⟨fun θ ↦ u_model m θ + R θ, (hu_mod_trig m hm1 hmn).add hR_trig, fun θ hθ ↦ ?_⟩
        dsimp only
        rw [hR_eq θ hθ, hu_mod_eq m hm1 hmn θ hθ]
  exact hstep n hn he_lt
    (fun k hk1 hkn ↦ ⟨u_model k, hu_mod_trig k hk1 hkn, hu_mod_eq k hk1 hkn⟩)

private lemma deriv_iteratedDeriv_fst_eq {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f U) :
    ∀ (k : ℕ) {θ : ℝ}, ((0 : ℝ), θ) ∈ U →
      HasDerivAt (fun s ↦ iteratedDeriv k (fun ρ ↦ f (ρ, s)) 0)
        (iteratedDeriv k (fun ρ ↦ deriv (fun s ↦ f (ρ, s)) θ) 0) θ := by
  intro k
  induction k generalizing f with
  | zero =>
      intro θ hθ
      simp only [iteratedDeriv_zero]
      have hd := ((hf (0, θ) hθ).differentiableAt.hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) θ)).hasDerivAt
      change HasDerivAt (fun s ↦ f (0, s)) (fderiv ℝ f (0, θ) (0, 1)) θ at hd
      simpa [hd.deriv] using hd
  | succ m ih =>
      intro θ hθ
      let f₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (1, 0)
      have hf₁ : AnalyticOnNhd ℝ f₁ U := by
        intro p hp
        exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp
          (hf p hp).fderiv
      have hf₁_eq : ∀ p ∈ U, f₁ p = deriv (fun ρ ↦ f (ρ, p.2)) p.1 := by
        intro p hp
        have hd := ((hf p hp).differentiableAt.hasFDerivAt.comp p.1
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) p.1 p.2)).hasDerivAt
        change HasDerivAt (fun ρ ↦ f (ρ, p.2)) (fderiv ℝ f p (1, 0)) p.1 at hd
        exact hd.deriv.symm
      obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hθ)
      have h_slice_eq : ∀ s ∈ Metric.ball θ (r / 2),
          iteratedDeriv (m + 1) (fun ρ ↦ f (ρ, s)) 0 =
            iteratedDeriv m (fun ρ ↦ f₁ (ρ, s)) 0 := by
        intro s hs
        rw [iteratedDeriv_succ']
        refine Filter.EventuallyEq.iteratedDeriv_eq (n := m) ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr)] with ρ hρ
        have hmem : (ρ, s) ∈ Metric.ball ((0 : ℝ), θ) r := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hρ
          rw [Metric.mem_ball, Real.dist_eq] at hs
          refine ⟨?_, ?_⟩
          · dsimp only [dist, sub_zero, Real.norm_eq_abs]; rw [sub_zero]; linarith
          · dsimp only [dist, Real.norm_eq_abs]; linarith
        exact (hf₁_eq (ρ, s) (hr_sub hmem)).symm
      have h_rhs_eq : iteratedDeriv (m + 1) (fun ρ ↦ deriv (fun s ↦ f (ρ, s)) θ) 0 =
          iteratedDeriv m (fun ρ ↦ deriv (fun s ↦ f₁ (ρ, s)) θ) 0 := by
        rw [iteratedDeriv_succ']
        refine Filter.EventuallyEq.iteratedDeriv_eq (n := m) ?_
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hr)] with ρ hρ
        have hmem : (ρ, θ) ∈ Metric.ball ((0 : ℝ), θ) r := by
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hρ
          refine ⟨?_, by simp [hr]⟩
          dsimp only [dist, sub_zero, Real.norm_eq_abs]; rw [sub_zero]; linarith
        have hc2 : ContDiffAt ℝ 2 f (ρ, θ) := (hf (ρ, θ) (hr_sub hmem)).contDiffAt.of_le le_top
        have h2 := ContDiffAt.isSymmSndFDerivAt hc2 (by norm_num : minSmoothness ℝ 2 ≤ 2)
        have hf_der : DifferentiableAt ℝ (fderiv ℝ f) (ρ, θ) :=
          (ContDiffAt.fderiv_right hc2 (m := 1) le_rfl).differentiableAt one_ne_zero
        have hd_s : HasFDerivAt (fun s ↦ f₁ (ρ, s))
            (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ f) (ρ, θ))).comp
              (ContinuousLinearMap.inr ℝ ℝ ℝ)) θ := by
          have hcomp := hf_der.hasFDerivAt.comp θ (hasFDerivAt_prodMk_right (𝕜 := ℝ) ρ θ)
          exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp θ hcomp
        have hd_r : HasFDerivAt (fun r' ↦ fderiv ℝ f (r', θ) (0, 1))
            (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ f) (ρ, θ))).comp
              (ContinuousLinearMap.inl ℝ ℝ ℝ)) ρ := by
          have hcomp := hf_der.hasFDerivAt.comp ρ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ρ θ)
          exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp ρ hcomp
        have hopen_slice : IsOpen {r' : ℝ | (r', θ) ∈ U} :=
          hU.preimage (continuous_id.prodMk continuous_const)
        have hev_r : (fun r' ↦ deriv (fun s ↦ f (r', s)) θ) =ᶠ[𝓝 ρ]
            fun r' ↦ fderiv ℝ f (r', θ) (0, 1) := by
          filter_upwards [hopen_slice.mem_nhds (hr_sub hmem)] with r' hr'
          have hd := ((hf (r', θ) hr').differentiableAt.hasFDerivAt.comp θ
            (hasFDerivAt_prodMk_right (𝕜 := ℝ) r' θ)).hasDerivAt
          change HasDerivAt (fun s ↦ f (r', s)) (fderiv ℝ f (r', θ) (0, 1)) θ at hd
          exact hd.deriv
        rw [hd_s.hasDerivAt.deriv, hev_r.deriv_eq, hd_r.hasDerivAt.deriv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearMap.inl_apply, ContinuousLinearMap.apply_apply]
        exact h2.eq (1, 0) (0, 1)
      rw [h_rhs_eq]
      exact (ih hf₁ hθ).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds θ (half_pos hr)) fun s hs ↦
          h_slice_eq s hs)

private lemma isTrigPoly_extend_periodic {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {ε : ℝ} (hε : 0 < ε) {P c : ℝ → ℝ} (hP : IsTrigPoly n P)
    (hc_ode : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε), HasDerivAt c (P θ - lam * c θ) θ)
    (hc_per : c (2 * Real.pi) = c 0) :
    ∃ c_ext : ℝ → ℝ, IsTrigPoly n c_ext ∧ EqOn c_ext c (Icc 0 (2 * Real.pi)) := by
  have h2pi := Real.two_pi_pos
  let c_ext : ℝ → ℝ := fun θ ↦ c (θ - 2 * Real.pi * (⌊θ / (2 * Real.pi)⌋ : ℝ))
  have hP_per : ∀ θ : ℝ, P (θ + 2 * Real.pi) = P θ := by
    obtain ⟨a, b, hP_eq⟩ := hP
    intro θ
    rw [hP_eq (θ + 2 * Real.pi), hP_eq θ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs
    · have h1 : (m : ℝ) * (θ + 2 * Real.pi) = (m : ℝ) * θ + (m : ℕ) * (2 * Real.pi) := by ring
      rw [h1, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    · rfl
  have hP_int_per : ∀ (θ : ℝ) (m : ℤ), P (θ - 2 * Real.pi * (m : ℝ)) = P θ := by
    intro θ m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
        simp only [Int.cast_add, Int.cast_one]
        have heq : θ - 2 * Real.pi * ((k : ℝ) + 1) + 2 * Real.pi =
            θ - 2 * Real.pi * (k : ℝ) := by ring
        calc P (θ - 2 * Real.pi * ((k : ℝ) + 1))
            = P (θ - 2 * Real.pi * ((k : ℝ) + 1) + 2 * Real.pi) := (hP_per _).symm
          _ = P (θ - 2 * Real.pi * (k : ℝ)) := by rw [heq]
          _ = P θ := ih
    | pred k ih =>
        simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
        have heq : θ - 2 * Real.pi * (-((k : ℝ)) - 1) =
            (θ - 2 * Real.pi * (-((k : ℝ)))) + 2 * Real.pi := by ring
        rw [heq, hP_per, ih]
  have hc_ext_shift : ∀ (θ : ℝ) (m : ℤ),
      c_ext (θ + 2 * Real.pi * (m : ℝ)) = c_ext θ := by
    intro θ m
    dsimp [c_ext]
    have hdiv : (θ + 2 * Real.pi * (m : ℝ)) / (2 * Real.pi) = θ / (2 * Real.pi) + (m : ℝ) := by
      field_simp [h2pi.ne']
    rw [hdiv, Int.floor_add_intCast, Int.cast_add]
    congr 1; ring
  have hc_ext_eq_Ico : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi), c_ext θ = c θ := by
    intro θ hθ
    have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨div_nonneg hθ.1 h2pi.le, (div_lt_one h2pi).mpr hθ.2⟩
    simp [c_ext, hfl]
  have hc_ext_eq_Icc : EqOn c_ext c (Icc 0 (2 * Real.pi)) := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · have h0 : c_ext (0 + 2 * Real.pi * (1 : ℤ)) = c_ext 0 := hc_ext_shift 0 1
      simp only [Int.cast_one, mul_one, zero_add] at h0
      rw [h0, hc_ext_eq_Ico 0 ⟨le_rfl, h2pi⟩, hc_per]
    · exact hc_ext_eq_Ico θ ⟨hθ.1, hlt⟩
  have h_ode_all : ∀ θ : ℝ, HasDerivAt c_ext (P θ - lam * c_ext θ) θ := by
    intro θ
    let m : ℤ := ⌊θ / (2 * Real.pi)⌋
    let r : ℝ := θ - 2 * Real.pi * (m : ℝ)
    have hr_mem : r ∈ Ico (0 : ℝ) (2 * Real.pi) := by
      have hfl := Int.floor_le (θ / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (θ / (2 * Real.pi))
      refine ⟨?_, ?_⟩
      · dsimp [r, m]; linarith [(le_div_iff₀ h2pi).mp hfl]
      · dsimp [r, m]; have := (div_lt_iff₀ h2pi).mp hlt; linarith
    rcases lt_or_eq_of_le hr_mem.1 with hr_pos | hr_zero
    · have hev : c_ext =ᶠ[𝓝 θ] fun s ↦ c (s - 2 * Real.pi * (m : ℝ)) := by
        have hopen : IsOpen {s : ℝ | s - 2 * Real.pi * (m : ℝ) ∈ Ioo (0 : ℝ) (2 * Real.pi)} :=
          isOpen_Ioo.preimage (continuous_id.sub continuous_const)
        filter_upwards [hopen.mem_nhds ⟨hr_pos, hr_mem.2⟩] with s hs
        have hshift : s = (s - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ) := by ring
        rw [hshift, hc_ext_shift, hc_ext_eq_Ico _ ⟨hs.1.le, hs.2⟩]
        congr 1; ring
      have hd_shift : HasDerivAt (fun s ↦ c (s - 2 * Real.pi * (m : ℝ)))
          (P θ - lam * c_ext θ) θ := by
        have hsub_d : HasDerivAt (fun s : ℝ ↦ s - 2 * Real.pi * (m : ℝ)) 1 θ :=
          (hasDerivAt_id θ).sub_const (2 * Real.pi * (m : ℝ))
        have hd0 := (hc_ode r ⟨by linarith [hr_pos], by linarith [hr_mem.2]⟩).comp θ hsub_d
        refine hd0.congr_deriv ?_
        have hcext_r : c_ext r = c_ext θ := by
          have h1 : θ = r + 2 * Real.pi * (m : ℝ) := by dsimp [r]; ring
          conv_rhs => rw [h1]
          exact (hc_ext_shift r m).symm
        have hc_eq : c r = c_ext θ := (hc_ext_eq_Icc ⟨hr_mem.1, hr_mem.2.le⟩).symm.trans hcext_r
        rw [mul_one, hc_eq, hP_int_per θ m]
      exact hd_shift.congr_of_eventuallyEq hev
    · have hθ_eq : θ = 2 * Real.pi * (m : ℝ) := by dsimp [r, m] at hr_zero; linarith
      have hd_right : HasDerivWithinAt c_ext (P θ - lam * c_ext θ) (Ici θ) θ := by
        have hev : EqOn c_ext (fun s ↦ c (s - 2 * Real.pi * (m : ℝ)))
            (Ico θ (θ + 2 * Real.pi)) := by
          intro s hs
          have hs_ico : s - 2 * Real.pi * (m : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
            ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hshift : s = (s - 2 * Real.pi * (m : ℝ)) + 2 * Real.pi * (m : ℝ) := by ring
          rw [hshift, hc_ext_shift, hc_ext_eq_Ico _ hs_ico]
          congr 1; ring
        have hsub_d : HasDerivAt (fun s : ℝ ↦ s - 2 * Real.pi * (m : ℝ)) 1 θ :=
          (hasDerivAt_id θ).sub_const (2 * Real.pi * (m : ℝ))
        have hsub_0 : θ - 2 * Real.pi * (m : ℝ) = 0 := by linarith
        have hc0 : HasDerivAt c
            (P (θ - 2 * Real.pi * (m : ℝ)) - lam * c (θ - 2 * Real.pi * (m : ℝ)))
            (θ - 2 * Real.pi * (m : ℝ)) := by
          rw [hsub_0]
          exact hc_ode 0 ⟨by linarith, by positivity⟩
        have hd0 := (hc0.comp θ hsub_d).hasDerivWithinAt (s := Ici θ)
        rw [hsub_0] at hd0
        have hd1 := hd0.congr_of_eventuallyEq_of_mem
          (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE (by linarith)) fun s hs ↦ hev hs)
          self_mem_Ici
        refine hd1.congr_deriv ?_
        have hc_eq : c 0 = c_ext θ := by
          rw [hθ_eq]; have := hc_ext_shift 0 m; rw [zero_add] at this; rw [this]
          exact (hc_ext_eq_Ico 0 ⟨le_rfl, h2pi⟩).symm
        rw [mul_one, hc_eq, hθ_eq]
        have hP0 : P 0 = P (2 * Real.pi * (m : ℝ)) := by
          have := hP_int_per (2 * Real.pi * (m : ℝ)) m
          simpa using this
        rw [hP0]
      have hd_left : HasDerivWithinAt c_ext (P θ - lam * c_ext θ) (Iic θ) θ := by
        have hev : EqOn c_ext (fun s ↦ c (s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)))
            (Ioc (θ - 2 * Real.pi) θ) := by
          intro s hs
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · rw [hθ_eq]
            have h0 := hc_ext_shift 0 m
            rw [zero_add] at h0
            rw [h0, hc_ext_eq_Ico 0 ⟨le_rfl, h2pi⟩, ← hc_per]
            congr 1; push_cast; ring
          · have hs_ico : s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := by
              push_cast; refine ⟨by linarith [hs.1], by linarith⟩
            have hshift : s = (s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)) +
                2 * Real.pi * ((m - 1 : ℤ) : ℝ) := by ring
            rw [hshift, hc_ext_shift, hc_ext_eq_Ico _ hs_ico]
            congr 1; ring
        have hsub_d : HasDerivAt (fun s : ℝ ↦ s - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)) 1 θ :=
          (hasDerivAt_id θ).sub_const (2 * Real.pi * ((m - 1 : ℤ) : ℝ))
        have hsub_2pi : θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ) = 2 * Real.pi := by
          rw [hθ_eq]; push_cast; ring
        have hc2pi : HasDerivAt c
            (P (θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)) -
              lam * c (θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)))
            (θ - 2 * Real.pi * ((m - 1 : ℤ) : ℝ)) := by
          rw [hsub_2pi]
          exact hc_ode (2 * Real.pi) ⟨by linarith, by linarith⟩
        have hd0 := (hc2pi.comp θ hsub_d).hasDerivWithinAt (s := Iic θ)
        rw [hsub_2pi] at hd0
        have hd1 := hd0.congr_of_eventuallyEq_of_mem
          (Filter.eventuallyEq_of_mem (Ioc_mem_nhdsLE (by linarith)) fun s hs ↦ hev hs)
          self_mem_Iic
        refine hd1.congr_deriv ?_
        have hc_eq : c (2 * Real.pi) = c_ext θ := by
          rw [hc_per, hθ_eq]; have := hc_ext_shift 0 m; rw [zero_add] at this; rw [this]
          exact (hc_ext_eq_Ico 0 ⟨le_rfl, h2pi⟩).symm
        rw [mul_one, hc_eq, hθ_eq]
        have hP2pi : P (2 * Real.pi) = P (2 * Real.pi * (m : ℝ)) := by
          rw [← hP_int_per (2 * Real.pi * (m : ℝ)) (m - 1)]
          congr 1; push_cast; ring
        rw [hP2pi]
      have hall := hd_left.union hd_right
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hall
      exact hall
  exact ⟨c_ext, exists_isTrigPoly_periodic_ode_sol hlam hP h_ode_all
    (by rw [hc_ext_eq_Icc ⟨by positivity, le_rfl⟩, hc_ext_eq_Icc ⟨le_rfl, by positivity⟩, hc_per]),
    hc_ext_eq_Icc⟩

theorem isTrigPoly_taylor_h_pol {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {r_w δ₁ ε : ℝ} (hr_w : 0 < r_w) (hδ₁ : 0 < δ₁) (hε : 0 < ε)
    {morseQInv : ℝ → ℝ}
    (hm_an : AnalyticOnNhd ℝ morseQInv (Metric.ball 0 r_w))
    (hm0 : morseQInv 0 = 0)
    (hm_spec : ∀ w ∈ Metric.ball 0 r_w,
      morseQ (morseQInv w) = w ∧
      0 < potFactor (morseQInv w) ∧ (1 / 2 : ℝ) < deriv morseQ (morseQInv w))
    {h_pol : ℝ → ℝ → ℝ}
    (hh_an : AnalyticOnNhd ℝ (fun u : Fin 2 → ℝ ↦ h_pol (u 0) (u 1))
      {u : Fin 2 → ℝ | u 0 ∈ Metric.ball (0 : ℝ) δ₁ ∧ u 1 ∈ Ioo (-ε) (2 * Real.pi + ε)})
    (hh_zero : ∀ θ ∈ Ico (0 : ℝ) (2 * Real.pi + ε), h_pol 0 θ = 0)
    (hh_per : ∀ ρ ∈ Metric.ball (0 : ℝ) δ₁, h_pol ρ (2 * Real.pi) = h_pol ρ 0)
    (hh_ode : ∀ ρ ∈ Metric.ball (0 : ℝ) δ₁, ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
      HasDerivAt (fun s ↦ h_pol ρ s) (polarFieldR κ morseQInv ρ θ (h_pol ρ θ)) θ) :
    ∃ c_ext : ℕ → ℝ → ℝ,
      (∀ n ≥ 1, IsTrigPoly n (c_ext n)) ∧
      (∀ n ≥ 1, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
        c_ext n θ = iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0 / (n.factorial : ℝ)) := by
  have h1 := hκ 1; have h3 := hκ 3; have ha := hopfAlpha_pos hκ
  let ω₀ : ℝ := Real.sqrt (2 * κ 1 * κ 3)
  have hω₀ : 0 < ω₀ := by dsimp [ω₀]; positivity
  let lam : ℝ := 2 * hopfAlpha κ / ω₀
  have hlam : 0 < lam := by dsimp [lam]; positivity
  let c : ℕ → ℝ → ℝ := fun n θ ↦
    iteratedDeriv n (fun ρ ↦ h_pol ρ θ) 0 / (n.factorial : ℝ)
  have hh0_ioo : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε), h_pol 0 θ = 0 := by
    intro θ hθ
    by_cases hθ0 : 0 ≤ θ
    · exact hh_zero θ ⟨hθ0, hθ.2⟩
    · have hθ_neg : θ < 0 := lt_of_not_ge hθ0
      have h_id0 : h_pol 0 0 = 0 := hh_zero 0 ⟨le_rfl, by positivity⟩
      have hd_r0 : ∀ s ∈ Ioo (-ε) (2 * Real.pi + ε),
          HasDerivAt (fun τ ↦ h_pol 0 τ)
            (-(hopfAlpha κ / ω₀) * (Real.exp (h_pol 0 s) - Real.exp (-h_pol 0 s))) s := by
        intro s hs
        refine (hh_ode 0 (Metric.mem_ball_self hδ₁) s hs).congr_deriv ?_
        have hq0 : polarQ κ morseQInv 0 s = 0 := by rw [polarQ_def, zero_mul, zero_div, hm0]
        have hfreq0 : polarFreq κ (polarQ κ morseQInv 0 s) = ω₀ := by
          rw [polarFreq_def, hq0, hasDerivAt_morseQ_zero.deriv, mul_one]
        rw [polarFieldR_def, hfreq0, transformedField_apply_two, polarP_def, zero_mul, zero_div,
          hq0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
          Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, zero_add]
        ring
      let ε₀ : ℝ := (-θ) / 2 + ε / 2
      have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith [hθ.1]
      have hε₀_lt : ε₀ < ε := by dsimp [ε₀]; linarith [hθ.1]
      have hsub_ioo : ∀ t ∈ Icc (0 : ℝ) ε₀, -t ∈ Ioo (-ε) (2 * Real.pi + ε) := by
        intro t ht
        exact ⟨by linarith [ht.1, ht.2], by linarith [ht.1, Real.pi_pos]⟩
      have hcont_seg : ContinuousOn (fun t : ℝ ↦ h_pol 0 (-t)) (Icc (0 : ℝ) ε₀) := fun t ht ↦
        ((hd_r0 (-t) (hsub_ioo t ht)).continuousAt.comp continuousAt_neg).continuousWithinAt
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_seg
      let M₀ : ℝ := max M 0
      have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
      let L : ℝ := 2 * (hopfAlpha κ / ω₀) * Real.exp M₀ + 1
      have hL_pos : 0 < L := by dsimp [L]; positivity
      let Φ : ℝ → ℝ := fun t ↦ Real.exp (-2 * L * t) * (h_pol 0 (-t)) ^ 2
      have hΦ_der : ∀ t ∈ Icc (0 : ℝ) ε₀,
          HasDerivAt Φ
            (Real.exp (-2 * L * t) *
              (2 * h_pol 0 (-t) *
                ((hopfAlpha κ / ω₀) * (Real.exp (h_pol 0 (-t)) - Real.exp (-h_pol 0 (-t)))) -
                2 * L * (h_pol 0 (-t)) ^ 2)) t := by
        intro t ht
        have hd_neg : HasDerivAt (fun τ : ℝ ↦ -τ) (-1) t := (hasDerivAt_id t).neg
        have hd_h : HasDerivAt (fun τ : ℝ ↦ h_pol 0 (-τ))
            ((hopfAlpha κ / ω₀) * (Real.exp (h_pol 0 (-t)) - Real.exp (-h_pol 0 (-t)))) t := by
          refine ((hd_r0 (-t) (hsub_ioo t ht)).comp t hd_neg).congr_deriv ?_
          ring
        have hd_sq : HasDerivAt (fun τ : ℝ ↦ (h_pol 0 (-τ)) ^ 2)
            (2 * h_pol 0 (-t) *
              ((hopfAlpha κ / ω₀) * (Real.exp (h_pol 0 (-t)) - Real.exp (-h_pol 0 (-t))))) t :=
          (hd_h.pow 2).congr_deriv (by ring)
        have hd_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-2 * L * τ))
            (Real.exp (-2 * L * t) * (-2 * L)) t := by
          have hl : HasDerivAt (fun τ : ℝ ↦ -2 * L * τ) (-2 * L) t := by
            simpa using (hasDerivAt_id t).const_mul (-2 * L)
          exact (Real.hasDerivAt_exp (-2 * L * t)).comp t hl
        refine (hd_exp.mul hd_sq).congr_deriv ?_
        ring
      have hexp_sub_one_bound : ∀ x : ℝ, |x| ≤ M₀ → |Real.exp x - 1| ≤ Real.exp M₀ * |x| := by
        intro x hx
        have h_up : Real.exp x - 1 ≤ Real.exp M₀ * |x| := by
          have h1' : (1 - x) * Real.exp x ≤ 1 := by
            calc (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x :=
                  mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)])
                    (Real.exp_pos _).le
              _ = Real.exp (-x + x) := (Real.exp_add _ _).symm
              _ = 1 := by simp
          have h2' : Real.exp x - 1 ≤ x * Real.exp x := by linarith
          have h3' : x * Real.exp x ≤ |x| * Real.exp M₀ :=
            mul_le_mul (le_abs_self x) (Real.exp_le_exp.mpr ((le_abs_self x).trans hx))
              (Real.exp_pos _).le (abs_nonneg x)
          linarith [mul_comm |x| (Real.exp M₀)]
        have h_lo : -(Real.exp M₀ * |x|) ≤ Real.exp x - 1 := by
          have h1' : 1 - Real.exp x ≤ -x := by linarith [Real.add_one_le_exp x]
          have h2' : -x ≤ |x| := neg_le_abs x
          have h3' : |x| ≤ Real.exp M₀ * |x| := by
            nlinarith [Real.add_one_le_exp M₀, abs_nonneg x]
          linarith
        exact abs_le.mpr ⟨h_lo, h_up⟩
      have hΦ_anti : AntitoneOn Φ (Icc (0 : ℝ) ε₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 ε₀)
          (fun t ht ↦ (hΦ_der t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hΦ_der t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht' := interior_subset ht
        rw [(hΦ_der t ht').deriv]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        set u : ℝ := h_pol 0 (-t)
        have hu_le : |u| ≤ M₀ :=
          le_trans (by simpa [Real.norm_eq_abs] using hM t ht') (le_max_left _ _)
        have hexp_lip : |Real.exp u - Real.exp (-u)| ≤ 2 * Real.exp M₀ * |u| := by
          have h1' := hexp_sub_one_bound u hu_le
          have h2' : |Real.exp (-u) - 1| ≤ Real.exp M₀ * |u| := by
            simpa [abs_neg] using hexp_sub_one_bound (-u) (by simpa [abs_neg] using hu_le)
          calc |Real.exp u - Real.exp (-u)|
              = |(Real.exp u - 1) - (Real.exp (-u) - 1)| := by ring_nf
            _ ≤ |Real.exp u - 1| + |Real.exp (-u) - 1| := abs_sub _ _
            _ ≤ Real.exp M₀ * |u| + Real.exp M₀ * |u| := add_le_add h1' h2'
            _ = 2 * Real.exp M₀ * |u| := by ring
        have hterm1 : 2 * u * ((hopfAlpha κ / ω₀) * (Real.exp u - Real.exp (-u))) ≤
            2 * L * u ^ 2 := by
          have habs : 2 * u * ((hopfAlpha κ / ω₀) * (Real.exp u - Real.exp (-u))) ≤
              2 * |u| * ((hopfAlpha κ / ω₀) * |Real.exp u - Real.exp (-u)|) := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
              abs_of_pos (by positivity : 0 < hopfAlpha κ / ω₀)]
          calc 2 * u * ((hopfAlpha κ / ω₀) * (Real.exp u - Real.exp (-u)))
              ≤ 2 * |u| * ((hopfAlpha κ / ω₀) * |Real.exp u - Real.exp (-u)|) := habs
            _ ≤ 2 * |u| * ((hopfAlpha κ / ω₀) * (2 * Real.exp M₀ * |u|)) := by
                gcongr
            _ = 2 * (2 * (hopfAlpha κ / ω₀) * Real.exp M₀) * |u| ^ 2 := by ring
            _ ≤ 2 * L * |u| ^ 2 := by
                have : 2 * (hopfAlpha κ / ω₀) * Real.exp M₀ ≤ L := by dsimp [L]; linarith
                gcongr
            _ = 2 * L * u ^ 2 := by rw [sq_abs]
        linarith
      have hneg_mem : -θ ∈ Icc (0 : ℝ) ε₀ := ⟨by linarith, by dsimp [ε₀]; linarith [hθ.1]⟩
      have hle0 := hΦ_anti ⟨le_rfl, hε₀_pos.le⟩ hneg_mem (by linarith)
      have hΦ0 : Φ 0 = 0 := by simp [Φ, h_id0]
      rw [hΦ0] at hle0
      have hsq_nonpos : (h_pol 0 (-(-θ))) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hle0 (Real.exp_pos _)
      rw [neg_neg] at hsq_nonpos
      exact sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _))
  have hc0 : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε), c 0 θ = 0 := fun θ hθ ↦ by
    simp [c, hh0_ioo θ hθ]
  have hc_per : ∀ n : ℕ, c n (2 * Real.pi) = c n 0 := by
    intro n
    dsimp [c]
    congr 1
    exact (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 hδ₁) hh_per).iteratedDeriv_eq n
  let δ_ode : ℝ := min δ₁ (Real.sqrt (2 * κ 3) * r_w)
  have hδ_ode : 0 < δ_ode := by dsimp [δ_ode]; positivity
  let U_pair : Set (ℝ × ℝ) := Metric.ball 0 δ_ode ×ˢ Ioo (-ε) (2 * Real.pi + ε)
  have hU_pair_open : IsOpen U_pair := Metric.isOpen_ball.prod isOpen_Ioo
  let h_pair : ℝ × ℝ → ℝ := fun p ↦ h_pol p.1 p.2
  have hh_pair_an : AnalyticOnNhd ℝ h_pair U_pair := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    have hmap : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ)) (ρ, θ) := by
      refine analyticAt_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact analyticAt_fst
      · exact analyticAt_snd
    have hcomp := AnalyticAt.comp (g := fun u : Fin 2 → ℝ ↦ h_pol (u 0) (u 1))
      (f := fun p : ℝ × ℝ ↦ (![p.1, p.2] : Fin 2 → ℝ))
      (hh_an ![ρ, θ] ⟨Metric.ball_subset_ball (min_le_left _ _) hρ, hθ⟩) hmap
    exact hcomp.congr (Filter.Eventually.of_forall fun p ↦ by simp [h_pair])
  let α_q : ℝ := (Real.sqrt (2 * κ 3))⁻¹
  let q_fn : ℝ → ℝ → ℝ := fun ρ θ ↦ polarQ κ morseQInv ρ θ
  let ω_fn : ℝ → ℝ → ℝ := fun ρ θ ↦ polarFreq κ (q_fn ρ θ)
  have hq_form : ∀ ρ θ : ℝ, q_fn ρ θ = morseQInv (ρ * (α_q * Real.sin θ)) := by
    intro ρ θ; dsimp [q_fn, α_q]; rw [polarQ_def]; congr 1; ring
  have hω_form : ∀ ρ θ : ℝ,
      ω_fn ρ θ = (fun w ↦ ω₀ * deriv morseQ (morseQInv w)) (ρ * (α_q * Real.sin θ)) := by
    intro ρ θ; dsimp [ω_fn, ω₀]; rw [polarFreq_def, hq_form ρ θ]
  have hq_an : ∀ θ : ℝ, AnalyticAt ℝ (fun ρ ↦ q_fn ρ θ) 0 := by
    intro θ
    have hlin : AnalyticAt ℝ (fun ρ : ℝ ↦ ρ * (α_q * Real.sin θ)) 0 :=
      analyticAt_id.mul analyticAt_const
    have h0_mem : (0 : ℝ) * (α_q * Real.sin θ) ∈ Metric.ball (0 : ℝ) r_w := by
      rw [zero_mul]; exact Metric.mem_ball_self hr_w
    have hcomp := AnalyticAt.comp (g := morseQInv) (f := fun ρ : ℝ ↦ ρ * (α_q * Real.sin θ))
      (hm_an _ h0_mem) hlin
    exact hcomp.congr (Filter.Eventually.of_forall fun ρ ↦ (hq_form ρ θ).symm)
  have hω_an : ∀ θ : ℝ, AnalyticAt ℝ (fun ρ ↦ ω_fn ρ θ) 0 := by
    intro θ
    have hlin : AnalyticAt ℝ (fun ρ : ℝ ↦ ρ * (α_q * Real.sin θ)) 0 :=
      analyticAt_id.mul analyticAt_const
    have hdm_an : AnalyticAt ℝ (fun w ↦ ω₀ * deriv morseQ (morseQInv w)) 0 := by
      have hfun : deriv morseQ = fun q ↦ (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
          (fderiv ℝ morseQ q) := by ext q; rfl
      rw [hfun]
      refine analyticAt_const.mul (((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).analyticAt _).comp ?_)
      have hm0_an : AnalyticAt ℝ morseQ (morseQInv 0) := by
        rw [hm0]; exact analyticAt_morseQ_of_potFactor_pos (by simp [potFactor_zero])
      exact AnalyticAt.comp (g := fderiv ℝ morseQ) (f := morseQInv)
        hm0_an.fderiv (hm_an 0 (Metric.mem_ball_self hr_w))
    have hdm_at : AnalyticAt ℝ (fun w ↦ ω₀ * deriv morseQ (morseQInv w))
        ((0 : ℝ) * (α_q * Real.sin θ)) := by
      simpa using hdm_an
    have hcomp := AnalyticAt.comp (g := fun w ↦ ω₀ * deriv morseQ (morseQInv w))
      (f := fun ρ : ℝ ↦ ρ * (α_q * Real.sin θ)) hdm_at hlin
    exact hcomp.congr (Filter.Eventually.of_forall fun ρ ↦ (hω_form ρ θ).symm)
  have hh_ρ_an : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε), AnalyticAt ℝ (fun ρ ↦ h_pol ρ θ) 0 := by
    intro θ hθ
    have hmap : AnalyticAt ℝ (fun ρ : ℝ ↦ (ρ, θ)) 0 := analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := h_pair) (f := fun ρ : ℝ ↦ (ρ, θ))
      (hh_pair_an (0, θ) ⟨Metric.mem_ball_self hδ_ode, hθ⟩) hmap
  have h_ode_mul : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε), ∀ ρ ∈ Metric.ball (0 : ℝ) δ_ode,
      ω_fn ρ θ * deriv (fun s ↦ h_pol ρ s) θ =
        -κ 0 * polarP κ ρ θ +
          hopfAlpha κ * (Real.exp (-h_pol ρ θ) - Real.exp (q_fn ρ θ + h_pol ρ θ)) := by
    intro θ hθ ρ hρ
    have hρ1 : ρ ∈ Metric.ball 0 δ₁ := Metric.ball_subset_ball (min_le_left _ _) hρ
    have hρw : |ρ| < Real.sqrt (2 * κ 3) * r_w := by
      have hlt := Metric.ball_subset_ball (min_le_right _ _) hρ
      rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hlt
    have hw_mem : (ρ * Real.sin θ) / Real.sqrt (2 * κ 3) ∈ Metric.ball 0 r_w := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)), div_lt_iff₀ (by positivity)]
      calc |ρ * Real.sin θ| = |ρ| * |Real.sin θ| := abs_mul _ _
        _ ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
        _ = |ρ| := mul_one _
        _ < Real.sqrt (2 * κ 3) * r_w := hρw
        _ = r_w * Real.sqrt (2 * κ 3) := mul_comm _ _
    obtain ⟨_, _, hder_pos⟩ := hm_spec _ hw_mem
    have hfreq_ne : ω_fn ρ θ ≠ 0 := by
      have hlo : (1 / 2 : ℝ) * ω₀ < ω_fn ρ θ := polarFreq_pos hκ hder_pos
      have hbase : (0 : ℝ) < (1 / 2 : ℝ) * ω₀ := by positivity
      linarith
    rw [(hh_ode ρ hρ1 θ hθ).deriv]
    dsimp [ω_fn, q_fn]
    rw [polarFieldR_def, mul_div_cancel₀ _ hfreq_ne, transformedField_apply_two]
    rfl
  have h_c_an : ∀ k : ℕ, AnalyticOnNhd ℝ (c k) (Ioo (-ε) (2 * Real.pi + ε)) := by
    intro k θ hθ
    have h_it : ∀ m : ℕ, ∀ f : ℝ × ℝ → ℝ, AnalyticOnNhd ℝ f U_pair →
        ∀ s ∈ Ioo (-ε) (2 * Real.pi + ε),
          AnalyticAt ℝ (fun τ ↦ iteratedDeriv m (fun ρ ↦ f (ρ, τ)) 0) s := by
      intro m
      induction m with
      | zero =>
          intro f hf s hs
          simp only [iteratedDeriv_zero]
          exact AnalyticAt.comp (g := f) (f := fun τ : ℝ ↦ (0, τ))
            (hf (0, s) ⟨Metric.mem_ball_self hδ_ode, hs⟩) (analyticAt_const.prod analyticAt_id)
      | succ r ih =>
          intro f hf s hs
          let f₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (1, 0)
          have hf₁ : AnalyticOnNhd ℝ f₁ U_pair := fun p hp ↦
            ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).analyticAt _).comp
              (hf p hp).fderiv
          have hev : (fun τ ↦ iteratedDeriv (r + 1) (fun ρ ↦ f (ρ, τ)) 0) =ᶠ[𝓝 s]
              fun τ ↦ iteratedDeriv r (fun ρ ↦ f₁ (ρ, τ)) 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds hs] with τ hτ
            rw [iteratedDeriv_succ']
            refine Filter.EventuallyEq.iteratedDeriv_eq (n := r) ?_
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_ode] with ρ hρ
            have hd := ((hf (ρ, τ) ⟨hρ, hτ⟩).differentiableAt.hasFDerivAt.comp ρ
              (hasFDerivAt_prodMk_left (𝕜 := ℝ) ρ τ)).hasDerivAt
            change HasDerivAt (fun r' ↦ f (r', τ)) (fderiv ℝ f (ρ, τ) (1, 0)) ρ at hd
            exact hd.deriv
          exact (ih f₁ hf₁ s hs).congr hev.symm
    exact (h_it k h_pair hh_pair_an θ hθ).mul analyticAt_const
  have hIsTrig_an : ∀ (k : ℕ) (f : ℝ → ℝ), IsTrigPoly k f → AnalyticOnNhd ℝ f univ := by
    intro k f ⟨a, b, hf_eq⟩ θ _
    have hsum_an : ∀ S : Finset ℕ, AnalyticAt ℝ
        (fun s : ℝ ↦ ∑ m ∈ S,
          if Even (k - m) then a m * Real.cos (m * s) + b m * Real.sin (m * s) else 0) θ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using analyticAt_const
      | insert m S hnot ih =>
          have hterm : AnalyticAt ℝ
              (fun s : ℝ ↦ if Even (k - m) then a m * Real.cos (m * s) + b m * Real.sin (m * s)
                else 0) θ := by
            by_cases hev : Even (k - m)
            · simp only [hev, ↓reduceIte]
              have hlin : AnalyticAt ℝ (fun s : ℝ ↦ (m : ℝ) * s) θ :=
                analyticAt_const.mul analyticAt_id
              exact (analyticAt_const.mul (Real.analyticAt_cos.comp hlin)).add
                (analyticAt_const.mul (Real.analyticAt_sin.comp hlin))
            · simp only [hev, ↓reduceIte]; exact analyticAt_const
          exact (hterm.add ih).congr
            (Filter.Eventually.of_forall fun s ↦ by simp [Finset.sum_insert hnot])
    exact (hsum_an (Finset.range (k + 1))).congr
      (Filter.Eventually.of_forall fun s ↦ (hf_eq s).symm)
  let q_coeff : ℕ → ℝ → ℝ := fun k θ ↦
    iteratedDeriv k (fun ρ ↦ q_fn ρ θ) 0 / (k.factorial : ℝ)
  let ω_coeff : ℕ → ℝ → ℝ := fun k θ ↦
    iteratedDeriv k (fun ρ ↦ ω_fn ρ θ) 0 / (k.factorial : ℝ)
  have hq_trig : ∀ k : ℕ, IsTrigPoly k (q_coeff k) := fun k ↦ by
    simpa only [q_coeff, hq_form] using isTrigPoly_iteratedDeriv_comp_sin morseQInv α_q k
  have hω_trig : ∀ k : ℕ, IsTrigPoly k (ω_coeff k) := fun k ↦ by
    simpa only [ω_coeff, hω_form] using
      isTrigPoly_iteratedDeriv_comp_sin (fun w ↦ ω₀ * deriv morseQ (morseQInv w)) α_q k
  have h_ind : ∀ n : ℕ, 1 ≤ n →
      ∃ c_n : ℝ → ℝ, IsTrigPoly n c_n ∧ EqOn c_n (c n) (Icc 0 (2 * Real.pi)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind m ihm =>
        intro hm1
        have h_prev_ex : ∀ k : ℕ, 1 ≤ k → k < m →
            ∃ ck : ℝ → ℝ, IsTrigPoly k ck ∧ EqOn ck (c k) (Ioo (-ε) (2 * Real.pi + ε)) := by
          intro k hk1 hkm
          obtain ⟨ck, hck_trig, hck_icc⟩ := ihm k hkm hk1
          refine ⟨ck, hck_trig, ?_⟩
          have hpi_mem : Real.pi ∈ Ioo (-ε) (2 * Real.pi + ε) :=
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          have hev_pi : ck =ᶠ[𝓝 Real.pi] c k := by
            have hnhds : Icc (0 : ℝ) (2 * Real.pi) ∈ 𝓝 Real.pi :=
              Icc_mem_nhds Real.pi_pos (by linarith [Real.pi_pos])
            exact Filter.eventuallyEq_of_mem hnhds fun s hs ↦ hck_icc hs
          exact (hIsTrig_an k ck hck_trig).mono (subset_univ _)
            |>.eqOn_of_preconnected_of_eventuallyEq (h_c_an k)
              (convex_Ioo (-ε) (2 * Real.pi + ε)).isPreconnected hpi_mem hev_pi
        choose ck_prev hck_prev_trig hck_prev_eq using h_prev_ex
        let h_cut : ℝ → ℝ → ℝ := fun ρ θ ↦
          if θ ∈ Ioo (-ε) (2 * Real.pi + ε) then h_pol ρ θ else 0
        let u₁ : ℝ → ℝ → ℝ := fun ρ θ ↦ -h_cut ρ θ
        let u₂ : ℝ → ℝ → ℝ := fun ρ θ ↦ q_fn ρ θ + h_cut ρ θ
        have hu₁_an : ∀ θ : ℝ, AnalyticAt ℝ (fun ρ ↦ u₁ ρ θ) 0 := by
          intro θ; dsimp [u₁, h_cut]; split_ifs with hθ
          · exact (hh_ρ_an θ hθ).neg
          · exact analyticAt_const
        have hu₂_an : ∀ θ : ℝ, AnalyticAt ℝ (fun ρ ↦ u₂ ρ θ) 0 := by
          intro θ; dsimp [u₂, h_cut]; split_ifs with hθ
          · exact (hq_an θ).add (hh_ρ_an θ hθ)
          · exact (hq_an θ).add analyticAt_const
        have hu₁_0 : ∀ θ : ℝ, u₁ 0 θ = 0 := by
          intro θ; dsimp [u₁, h_cut]; split_ifs with hθ
          · simp [hh0_ioo θ hθ]
          · simp
        have hu₂_0 : ∀ θ : ℝ, u₂ 0 θ = 0 := by
          intro θ; dsimp [u₂, h_cut]; split_ifs with hθ
          · rw [add_eq_zero_iff_eq_neg]; dsimp [q_fn]; rw [polarQ_def, zero_mul, zero_div, hm0,
              hh0_ioo θ hθ, neg_zero]
          · dsimp [q_fn]; rw [polarQ_def, zero_mul, zero_div, hm0, add_zero]
        obtain ⟨R₁, hR₁_trig, hR₁_eq⟩ := isTrigPoly_iteratedDeriv_exp_comp hm1 hu₁_an hu₁_0
          (u_model := fun k θ ↦ if hk : 1 ≤ k ∧ k < m then -ck_prev k hk.1 hk.2 θ else 0)
          (fun k hk1 hkm ↦ by
            have h1 := (hck_prev_trig k hk1 hkm).const_mul (-1)
            convert h1 using 1; ext θ; simp [hk1, hkm])
          (fun k hk1 hkm θ hθ ↦ by
            have heq_f : (fun ρ ↦ u₁ ρ θ) = fun ρ ↦ -h_pol ρ θ := by
              ext ρ; dsimp [u₁, h_cut]; split_ifs with hnot
              · rfl
              · exact absurd hθ hnot
            rw [heq_f, iteratedDeriv_fun_neg, neg_div]
            simp only [hk1, hkm, and_self, ↓reduceDIte, hck_prev_eq k hk1 hkm hθ]; rfl)
        obtain ⟨R₂, hR₂_trig, hR₂_eq⟩ := isTrigPoly_iteratedDeriv_exp_comp hm1 hu₂_an hu₂_0
          (u_model := fun k θ ↦
            if hk : 1 ≤ k ∧ k < m then q_coeff k θ + ck_prev k hk.1 hk.2 θ else 0)
          (fun k hk1 hkm ↦ by
            have h1 := (hq_trig k).add (hck_prev_trig k hk1 hkm)
            convert h1 using 1; ext θ; simp [hk1, hkm])
          (fun k hk1 hkm θ hθ ↦ by
            have heq_f : (fun ρ ↦ u₂ ρ θ) = fun ρ ↦ q_fn ρ θ + h_pol ρ θ := by
              ext ρ; dsimp [u₂, h_cut]; split_ifs with hnot
              · rfl
              · exact absurd hθ hnot
            have h_addk := iteratedDeriv_add ((hq_an θ).contDiffAt.of_le le_top)
              ((hh_ρ_an θ hθ).contDiffAt.of_le le_top) (n := k) (x := 0)
            rw [heq_f]
            simp only [hk1, hkm, and_self, ↓reduceDIte]
            change q_coeff k θ + ck_prev k hk1 hkm θ =
              iteratedDeriv k ((fun ρ ↦ q_fn ρ θ) + (fun ρ ↦ h_pol ρ θ)) 0 / (k.factorial : ℝ)
            rw [h_addk, add_div, hck_prev_eq k hk1 hkm hθ])
        let m₁ : ℕ := m - 1
        have hm_eq : m₁ + 1 = m := Nat.sub_add_cancel hm1
        let lhs_rem : ℕ → ℝ → ℝ := fun k θ ↦
          if hk : k < m₁ then
            ω_coeff (k + 1) θ *
              deriv (ck_prev (m - (k + 1)) (by omega) (by omega)) θ
          else 0
        have hlhs_rem_trig : ∀ s : Finset ℕ, (∀ k ∈ s, k < m₁) →
            IsTrigPoly m (fun θ ↦ ∑ k ∈ s, lhs_rem k θ) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using isTrigPoly_zero_fun m
          | insert k s hnot ih =>
              intro hs_lt
              have ih' := ih fun j hj ↦ hs_lt j (Finset.mem_insert_of_mem hj)
              have hk_lt : k < m₁ := hs_lt k (Finset.mem_insert_self k s)
              have hmul := (hω_trig (k + 1)).mul
                (isTrigPoly_deriv (hck_prev_trig (m - (k + 1)) (by omega) (by omega)))
              have hdeg : (k + 1) + (m - (k + 1)) = m := by omega
              rw [hdeg] at hmul
              have hterm : IsTrigPoly m (lhs_rem k) := by
                have heq : lhs_rem k = fun θ ↦ ω_coeff (k + 1) θ *
                    deriv (ck_prev (m - (k + 1)) (by omega) (by omega)) θ := by
                  ext θ; simp [lhs_rem, hk_lt]
                rw [heq]; exact hmul
              convert hterm.add ih' using 1
              ext θ; simp [Finset.sum_insert hnot]
        let lin_p : ℝ → ℝ := fun θ ↦
          if m = 1 then -κ 0 * (Real.cos θ / Real.sqrt (κ 1)) else 0
        have hlin_p_trig : IsTrigPoly m lin_p := by
          by_cases hm_one : m = 1
          · subst hm_one
            have hcos1 : IsTrigPoly 1 (fun θ ↦ (-κ 0 / Real.sqrt (κ 1)) * Real.cos θ) := by
              have h0 := (isTrigPoly_zero_const (-κ 0 / Real.sqrt (κ 1))).mul_cos_sin.1
              convert h0 using 1; ext θ; ring
            convert hcos1 using 1; ext θ; simp [lin_p]; ring
          · have heq : lin_p = fun _ ↦ 0 := by ext θ; simp [lin_p, hm_one]
            rw [heq]; exact isTrigPoly_zero_fun m
        let P_m : ℝ → ℝ := fun θ ↦
          (ω₀)⁻¹ * (lin_p θ + hopfAlpha κ * (R₁ θ - q_coeff m θ - R₂ θ) -
            ∑ k ∈ Finset.range m₁, lhs_rem k θ)
        have hP_m_trig : IsTrigPoly m P_m := by
          have h1' := hlin_p_trig.add
            (((hR₁_trig.add ((hq_trig m).const_mul (-1))).add (hR₂_trig.const_mul (-1))).const_mul
              (hopfAlpha κ))
          have h2' := h1'.add
            ((hlhs_rem_trig (Finset.range m₁) fun k hk ↦ Finset.mem_range.mp hk).const_mul (-1))
          convert h2'.const_mul ω₀⁻¹ using 1
          ext θ; dsimp [P_m]; ring
        have hc_m_ode : ∀ θ ∈ Ioo (-ε) (2 * Real.pi + ε),
            HasDerivAt (c m) (P_m θ - lam * c m θ) θ := by
          intro θ hθ
          have h_it_an : ∀ r : ℕ, AnalyticAt ℝ (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 := by
            intro _
            have h_dh : (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) =ᶠ[𝓝 (0 : ℝ)]
                fun ρ ↦ fderiv ℝ h_pair (ρ, θ) (0, 1) := by
              filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_ode] with ρ hρ
              have hd := ((hh_pair_an (ρ, θ) ⟨hρ, hθ⟩).differentiableAt.hasFDerivAt.comp θ
                (hasFDerivAt_prodMk_right (𝕜 := ℝ) ρ θ)).hasDerivAt
              change HasDerivAt (fun s ↦ h_pol ρ s) (fderiv ℝ h_pair (ρ, θ) (0, 1)) θ at hd
              exact hd.deriv
            have hpair_at : AnalyticAt ℝ (fun ρ : ℝ ↦ (ρ, θ)) 0 :=
              analyticAt_id.prod analyticAt_const
            have hfd_comp : AnalyticAt ℝ (fun ρ : ℝ ↦ fderiv ℝ h_pair (ρ, θ)) 0 :=
              AnalyticAt.comp (g := fderiv ℝ h_pair) (f := fun ρ : ℝ ↦ (ρ, θ))
                (hh_pair_an (0, θ) ⟨Metric.mem_ball_self hδ_ode, hθ⟩).fderiv hpair_at
            exact (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).analyticAt _).comp
              hfd_comp).congr h_dh.symm
          have h_lhs_leib : iteratedDeriv m (fun ρ ↦ ω_fn ρ θ * deriv (fun s ↦ h_pol ρ s) θ) 0 =
              ∑ j ∈ Finset.range (m + 1),
                (m.choose j : ℝ) * iteratedDeriv j (fun ρ ↦ ω_fn ρ θ) 0 *
                  iteratedDeriv (m - j) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 :=
            iteratedDeriv_mul ((hω_an θ).contDiffAt.of_le le_top)
              ((h_it_an 0).contDiffAt.of_le le_top)
          have h_rhs_ev : (fun ρ ↦ ω_fn ρ θ * deriv (fun s ↦ h_pol ρ s) θ) =ᶠ[𝓝 (0 : ℝ)]
              fun ρ ↦ -κ 0 * polarP κ ρ θ +
                hopfAlpha κ * (Real.exp (u₁ ρ θ) - Real.exp (u₂ ρ θ)) := by
            filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_ode] with ρ hρ
            rw [h_ode_mul θ hθ ρ hρ]
            dsimp [u₁, u₂, h_cut]
            split_ifs
            rfl
          have h_eq_it := h_rhs_ev.iteratedDeriv_eq
          have hp_it : iteratedDeriv m (fun ρ ↦ -κ 0 * polarP κ ρ θ) 0 / (m.factorial : ℝ) =
              lin_p θ := by
            have hlin_f : (fun ρ ↦ -κ 0 * polarP κ ρ θ) =
                fun ρ ↦ (-κ 0 * (Real.cos θ / Real.sqrt (κ 1))) * ρ := by
              ext ρ; rw [polarP_def]; ring
            rw [hlin_f]
            by_cases hm_one : m = 1
            · subst hm_one; simp [lin_p]
            · obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
              subst hr
              rw [iteratedDeriv_succ', iteratedDeriv_succ']
              have hd1 : deriv (fun ρ : ℝ ↦ (-κ 0 * (Real.cos θ / Real.sqrt (κ 1))) * ρ) =
                  fun _ ↦ -κ 0 * (Real.cos θ / Real.sqrt (κ 1)) := by
                ext ρ; simp
              rw [hd1, deriv_const']
              simp [lin_p, hm_one]
          have hd_cm : HasDerivAt (c m) (deriv (c m) θ) θ :=
            (h_c_an m θ hθ).differentiableAt.hasDerivAt
          refine hd_cm.congr_deriv ?_
          have h_deriv_cm : deriv (c m) θ =
              iteratedDeriv m (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 / (m.factorial : ℝ) := by
            have hd_raw := deriv_iteratedDeriv_fst_eq hU_pair_open hh_pair_an m
              ⟨Metric.mem_ball_self hδ_ode, hθ⟩
            have hd_div := hd_raw.div_const (m.factorial : ℝ)
            exact hd_div.deriv
          have h_lhs_div :
              iteratedDeriv m (fun ρ ↦ ω_fn ρ θ * deriv (fun s ↦ h_pol ρ s) θ) 0 /
                (m.factorial : ℝ) =
              ω₀ * deriv (c m) θ + ∑ k ∈ Finset.range m₁, lhs_rem k θ := by
            rw [h_lhs_leib, Finset.sum_range_succ, ← hm_eq, Finset.sum_range_succ']
            have h0_t : ((m₁ + 1).choose 0 : ℝ) * iteratedDeriv 0 (fun ρ ↦ ω_fn ρ θ) 0 *
                iteratedDeriv ((m₁ + 1) - 0) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                ((m₁ + 1).factorial : ℝ) = ω₀ * deriv (c (m₁ + 1)) θ := by
              simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
                Nat.sub_zero]
              dsimp [ω_fn, q_fn]
              rw [polarFreq_def, polarQ_def, zero_mul, zero_div, hm0,
                hasDerivAt_morseQ_zero.deriv, mul_one, hm_eq, h_deriv_cm]
              dsimp [ω₀]; ring
            have hm_t : ((m₁ + 1).choose (m₁ + 1) : ℝ) *
                iteratedDeriv (m₁ + 1) (fun ρ ↦ ω_fn ρ θ) 0 *
                iteratedDeriv ((m₁ + 1) - (m₁ + 1)) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                ((m₁ + 1).factorial : ℝ) = 0 := by
              have h0_der : iteratedDeriv 0 (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 = 0 := by
                simp only [iteratedDeriv_zero]
                have hd0 : HasDerivAt (fun s ↦ h_pol 0 s) 0 θ := by
                  simpa [hh0_ioo θ hθ, polarFieldR_zero hm0 θ] using
                    hh_ode 0 (Metric.mem_ball_self hδ₁) θ hθ
                exact hd0.deriv
              simp [h0_der]
            rw [add_div, add_div, hm_t, add_zero, h0_t, add_comm]
            congr 1
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_lt : k < m₁ := Finset.mem_range.mp hk
            have h_der_k : deriv (ck_prev (m - (k + 1)) (by omega) (by omega)) θ =
                iteratedDeriv (m - (k + 1)) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                  ((m - (k + 1)).factorial : ℝ) := by
              have hev_k : ck_prev (m - (k + 1)) (by omega) (by omega) =ᶠ[𝓝 θ]
                  c (m - (k + 1)) :=
                Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθ) fun s hs ↦
                  hck_prev_eq (m - (k + 1)) (by omega) (by omega) hs
              rw [hev_k.deriv_eq]
              have hd_raw := deriv_iteratedDeriv_fst_eq hU_pair_open hh_pair_an (m - (k + 1))
                ⟨Metric.mem_ball_self hδ_ode, hθ⟩
              exact (hd_raw.div_const _).deriv
            simp only [lhs_rem, hk_lt, ↓reduceDIte]
            rw [h_der_k]
            dsimp [ω_coeff]
            rw [hm_eq]
            have hchoose : (m.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
                ((m - (k + 1)).factorial : ℝ) = (m.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ m)
            have hfac1 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
            have hfac2 : ((m - (k + 1)).factorial : ℝ) ≠ 0 := by positivity
            have hfacm : (m.factorial : ℝ) ≠ 0 := by positivity
            calc (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) (fun ρ ↦ ω_fn ρ θ) 0 *
                  iteratedDeriv (m - (k + 1)) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                  (m.factorial : ℝ)
              _ = ((m.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
                    ((m - (k + 1)).factorial : ℝ) / (m.factorial : ℝ)) *
                  ((iteratedDeriv (k + 1) (fun ρ ↦ ω_fn ρ θ) 0 / ((k + 1).factorial : ℝ)) *
                    (iteratedDeriv (m - (k + 1)) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                      ((m - (k + 1)).factorial : ℝ))) := by
                  field_simp [hfac1, hfac2, hfacm]
              _ = (iteratedDeriv (k + 1) (fun ρ ↦ ω_fn ρ θ) 0 / ((k + 1).factorial : ℝ)) *
                    (iteratedDeriv (m - (k + 1)) (fun ρ ↦ deriv (fun s ↦ h_pol ρ s) θ) 0 /
                      ((m - (k + 1)).factorial : ℝ)) := by
                  rw [hchoose, div_self hfacm, one_mul]
          have h_rhs_div :
              iteratedDeriv m (fun ρ ↦ -κ 0 * polarP κ ρ θ +
                hopfAlpha κ * (Real.exp (u₁ ρ θ) - Real.exp (u₂ ρ θ))) 0 / (m.factorial : ℝ) =
              lin_p θ + hopfAlpha κ * (R₁ θ - q_coeff m θ - R₂ θ) - 2 * hopfAlpha κ * c m θ := by
            have h_add := iteratedDeriv_add
              (f := fun ρ ↦ -κ 0 * polarP κ ρ θ)
              (g := fun ρ ↦ hopfAlpha κ * (Real.exp (u₁ ρ θ) - Real.exp (u₂ ρ θ)))
              (n := m) (x := 0)
              (((contDiffAt_const (c := -κ 0 * (Real.cos θ / Real.sqrt (κ 1)))).mul
                  contDiffAt_id).congr_of_eventuallyEq
                (Eventually.of_forall fun ρ ↦ by dsimp; rw [polarP_def]; ring))
              ((analyticAt_const.mul ((hu₁_an θ).rexp'.sub (hu₂_an θ).rexp')).contDiffAt.of_le
                le_top)
            have h_sub := iteratedDeriv_sub
              (f := fun ρ ↦ Real.exp (u₁ ρ θ))
              (g := fun ρ ↦ Real.exp (u₂ ρ θ))
              (n := m) (x := 0)
              ((hu₁_an θ).rexp'.contDiffAt.of_le le_top)
              ((hu₂_an θ).rexp'.contDiffAt.of_le le_top)
            change iteratedDeriv m ((fun ρ ↦ -κ 0 * polarP κ ρ θ) +
              (fun ρ ↦ hopfAlpha κ * (Real.exp (u₁ ρ θ) - Real.exp (u₂ ρ θ)))) 0 /
              (m.factorial : ℝ) = _
            rw [h_add, add_div, hp_it, iteratedDeriv_const_mul_field]
            change lin_p θ + hopfAlpha κ *
              iteratedDeriv m ((fun s ↦ Real.exp (u₁ s θ)) - (fun s ↦ Real.exp (u₂ s θ))) 0 /
              (m.factorial : ℝ) = _
            rw [h_sub, mul_div_assoc, sub_div, hR₁_eq θ hθ, hR₂_eq θ hθ]
            have hu₁_m : iteratedDeriv m (fun ρ ↦ u₁ ρ θ) 0 / (m.factorial : ℝ) = -c m θ := by
              have heq_f : (fun ρ ↦ u₁ ρ θ) = fun ρ ↦ -h_pol ρ θ := by
                ext ρ; dsimp [u₁, h_cut]; split_ifs; rfl
              rw [heq_f, iteratedDeriv_fun_neg, neg_div]
            have hu₂_m : iteratedDeriv m (fun ρ ↦ u₂ ρ θ) 0 / (m.factorial : ℝ) =
                q_coeff m θ + c m θ := by
              have heq_f : (fun ρ ↦ u₂ ρ θ) = fun ρ ↦ q_fn ρ θ + h_pol ρ θ := by
                ext ρ; dsimp [u₂, h_cut]; split_ifs; rfl
              have h_add2 := iteratedDeriv_add ((hq_an θ).contDiffAt.of_le le_top)
                ((hh_ρ_an θ hθ).contDiffAt.of_le le_top) (n := m) (x := 0)
              rw [heq_f]
              change iteratedDeriv m ((fun ρ ↦ q_fn ρ θ) + (fun ρ ↦ h_pol ρ θ)) 0 /
                (m.factorial : ℝ) = _
              rw [h_add2, add_div]
            rw [hu₁_m, hu₂_m]
            ring
          have h_comb : ω₀ * deriv (c m) θ + ∑ k ∈ Finset.range m₁, lhs_rem k θ =
              lin_p θ + hopfAlpha κ * (R₁ θ - q_coeff m θ - R₂ θ) - 2 * hopfAlpha κ * c m θ := by
            rw [← h_lhs_div, ← h_rhs_div, h_eq_it]
          have hω₀_ne : ω₀ ≠ 0 := hω₀.ne'
          dsimp [P_m, lam]
          calc deriv (c m) θ = ω₀⁻¹ * (ω₀ * deriv (c m) θ) := by field_simp [hω₀_ne]
            _ = ω₀⁻¹ * (lin_p θ + hopfAlpha κ * (R₁ θ - q_coeff m θ - R₂ θ) -
                  ∑ k ∈ Finset.range m₁, lhs_rem k θ) -
                2 * hopfAlpha κ / ω₀ * c m θ := by
                have : ω₀ * deriv (c m) θ =
                    lin_p θ + hopfAlpha κ * (R₁ θ - q_coeff m θ - R₂ θ) -
                      ∑ k ∈ Finset.range m₁, lhs_rem k θ - 2 * hopfAlpha κ * c m θ := by linarith
                rw [this]; field_simp [hω₀_ne]
        exact isTrigPoly_extend_periodic hlam hε hP_m_trig hc_m_ode (hc_per m)
  choose c_ext hc_ext_trig hc_ext_eq using h_ind
  exact ⟨fun n ↦ if hn : 1 ≤ n then c_ext n hn else fun _ ↦ 0,
    fun n hn ↦ by simp only [hn, ↓reduceDIte]; exact hc_ext_trig n hn,
    fun n hn θ hθ ↦ by simp only [hn, ↓reduceDIte]; exact hc_ext_eq n hn hθ⟩

end Papers.arxiv_2210_06119

