module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianBounds
public import Papers.arxiv_2208_06934.SchwarzianNorm

import all Papers.arxiv_2208_06934.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.DiscDerivBounds
import Papers.arxiv_2208_06934.SchwarzianIntegrability
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Refined Small-Norm Slice Operator and Vector Bounds (`2 ≤ n`, `n √n α ≤ 1 / 6.1`)

This module establishes the refined one-dimensional `(1 - |z|^2)⁻¹`-weighted Cauchy derivative
estimate with constant `10 / 3` and the resulting small-norm PDE slice bounds (`a₀ + b₀ ≤ 1` when
`2 ≤ n` and `n √n α ≤ 1 / 6.1`) needed to prove Theorem 3.8 of Martin Chuaqui and Rodrigo
Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.disc_deriv_le_ten_thirds_of_one_sub_sq_inv`: refined Cauchy integral
  bound `‖deriv g z‖ ≤ (10 / 3) * C / (1 - ‖z‖^2)^2` on the unit disc under
  `‖g w‖ ≤ C / (1 - ‖w‖^2)`.
* `Papers.arxiv_2208_06934.pde_slice_bounds_small`: existence of nonnegative constants `a₀, b₀`
  with `a₀ + b₀ ≤ 1` bounding `(pdeSliceMat S ζ z)ᵀ` and `√n * pdeSliceVec S ζ z` whenever
  `2 ≤ n` and `n √n α ≤ 1 / 6.1`.

## Source correspondence

* Section 2, Lemma 2.3(ii) refinement and Lemma 2.5 small-`α` regime (`(2.11)`, `(2.14)`), as
  invoked in the proof of Theorem 3.8 (`main.tex`, lines 772–776).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2208_06934

/-! ### 1. Refined One-Dimensional Inverse-Weight Derivative Bound (`10 / 3`) -/

/-- Refined one-dimensional weighted derivative bound on the unit disc: if `g` is holomorphic on
`ball 0 1` and `‖g w‖ ≤ C / (1 - ‖w‖^2)` for all `w ∈ ball 0 1`, integrating `(g ∘ ψ_z)'(0)` over
the circle `|s| = 1 / 2` yields `‖deriv g z‖ ≤ (10 / 3) * C / (1 - ‖z‖^2)^2`. -/
theorem disc_deriv_le_ten_thirds_of_one_sub_sq_inv {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    {C : ℝ} (hbd : ∀ w ∈ Metric.ball (0 : ℂ) 1, ‖g w‖ ≤ C / (1 - ‖w‖ ^ 2))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv g z‖ ≤ (10 / 3) * C / (1 - ‖z‖ ^ 2) ^ 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hC0 : 0 ≤ C := by
    have h0 := hbd 0 (mem_ball_self zero_lt_one)
    simpa using (norm_nonneg (g 0)).trans h0
  let a : ℂ := -z
  have ha : ‖a‖ < 1 := by simpa [a] using hz1
  let ψ : ℂ → ℂ := fun s ↦ (s - a) / (1 - starRingEnd ℂ a * s)
  have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) 1) :=
    TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ha
  have hψ0 : ψ 0 = z := by simp [ψ, a]
  have hψ_deriv0 : HasDerivAt ψ ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) 0 := by
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula a 0 (by simp)
    refine hd.congr_deriv ?_
    have hconj : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; push_cast; ring
    simp only [a, map_neg, neg_mul_neg, mul_zero, sub_zero, one_pow, div_one, hconj]
    push_cast; ring
  let h : ℂ → ℂ := g ∘ ψ
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := hg.comp hψ_diff hψ_maps
  have hg_at : DifferentiableAt ℂ g (ψ 0) :=
    hg.differentiableAt (isOpen_ball.mem_nhds (hψ0.symm ▸ hz))
  have hh_deriv0 : deriv h 0 = deriv g z * ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    have hc := (hg_at.hasDerivAt.comp 0 hψ_deriv0).deriv
    simpa [h, hψ0] using hc
  have hnorm_dh0 : ‖deriv h 0‖ = (1 - ‖z‖ ^ 2) * ‖deriv g z‖ := by
    rw [hh_deriv0, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden_pos, mul_comm]
  set r : ℝ := 1 / 2
  have hr_pos : 0 < r := by norm_num [r]
  have hcb_sub : closedBall (0 : ℂ) r ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num [r])
  have hcif : ∮ ζ in C((0 : ℂ), r), (1 / (ζ - 0) ^ 2) • h ζ =
      (2 * Real.pi * Complex.I) • deriv h 0 :=
    (hh_diff.mono hcb_sub).deriv_eq_smul_circleIntegral hr_pos
  let B : ℝ → ℝ := fun θ ↦
    (8 / 3) * C / (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 / 4 + z.re * Real.cos θ + z.im * Real.sin θ)
  have hint_bd : ∀ θ : ℝ,
      ‖deriv (circleMap (0 : ℂ) r) θ •
          ((1 / (circleMap (0 : ℂ) r θ - 0) ^ 2) • h (circleMap (0 : ℂ) r θ))‖ ≤ B θ := by
    intro θ
    set s : ℂ := circleMap (0 : ℂ) r θ
    have hs_norm : ‖s‖ = 1 / 2 := by
      simp [s, r, norm_circleMap_zero]
    have hs_ball : s ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hs_norm]; norm_num
    have hden_s : 1 - starRingEnd ℂ a * s ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hs_ball (mem_ball_zero_iff.mpr ha)
    have hden_s_pos : 0 < ‖1 - starRingEnd ℂ a * s‖ := norm_pos_iff.mpr hden_s
    have hden_eq : 1 - starRingEnd ℂ a * s = 1 + starRingEnd ℂ z * s := by
      simp [a, sub_eq_add_neg]
    have hden_z_pos : 0 < ‖1 + starRingEnd ℂ z * s‖ := hden_eq ▸ hden_s_pos
    have h1_sub_ψ : 1 - ‖ψ s‖ ^ 2 =
        (3 / 4) * (1 - ‖z‖ ^ 2) / ‖1 + starRingEnd ℂ z * s‖ ^ 2 := by
      have h1 : 1 - ‖ψ s‖ ^ 2 =
          ((1 - ‖s‖ ^ 2) * (1 - ‖a‖ ^ 2)) / ‖1 - starRingEnd ℂ a * s‖ ^ 2 := by
        dsimp only [ψ]
        rw [norm_div, div_pow, one_sub_div (pow_ne_zero 2 hden_s_pos.ne'),
          TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub s a]
      rw [h1, hs_norm]
      have ha_n : ‖a‖ = ‖z‖ := norm_neg z
      rw [ha_n, hden_eq]
      ring
    have hhs_le : ‖h s‖ ≤
        C / ((3 / 4) * (1 - ‖z‖ ^ 2)) * ‖1 + starRingEnd ℂ z * s‖ ^ 2 := by
      calc ‖h s‖ = ‖g (ψ s)‖ := rfl
        _ ≤ C / (1 - ‖ψ s‖ ^ 2) := hbd (ψ s) (hψ_maps hs_ball)
        _ = C / ((3 / 4) * (1 - ‖z‖ ^ 2)) * ‖1 + starRingEnd ℂ z * s‖ ^ 2 := by
            rw [h1_sub_ψ]; field_simp [hden_pos.ne', hden_z_pos.ne']
    have hs_re : s.re = (1 / 2) * Real.cos θ := by
      simp [s, r, circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hs_im : s.im = (1 / 2) * Real.sin θ := by
      simp [s, r, circleMap, Complex.exp_ofReal_mul_I, -Complex.ofReal_cos, -Complex.ofReal_sin]
    have hker_sq : ‖1 + starRingEnd ℂ z * s‖ ^ 2 =
        1 + ‖z‖ ^ 2 / 4 + z.re * Real.cos θ + z.im * Real.sin θ := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, one_re, mul_re, conj_re, conj_im, hs_re, hs_im,
        add_im, one_im, mul_im]
      have hz_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hz_sq]
      linear_combination (z.re ^ 2 + z.im ^ 2) / 4 * Real.cos_sq_add_sin_sq θ
    have hlhs : ‖deriv (circleMap (0 : ℂ) r) θ • ((1 / (s - 0) ^ 2) • h s)‖ = 2 * ‖h s‖ := by
      rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
        mul_one, sub_zero, norm_div, norm_one, norm_pow, norm_circleMap_zero, abs_of_pos hr_pos]
      norm_num [r]
      ring
    rw [hlhs]
    calc 2 * ‖h s‖
        ≤ 2 * (C / ((3 / 4) * (1 - ‖z‖ ^ 2)) * ‖1 + starRingEnd ℂ z * s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hhs_le zero_le_two
      _ = B θ := by rw [hker_sq]; dsimp only [B]; field_simp [hden_pos.ne']; ring
  have hh_cont : ContinuousOn h (closedBall (0 : ℂ) r) := (hh_diff.mono hcb_sub).continuousOn
  have hint1 : IntervalIntegrable
      (fun θ ↦ ‖deriv (circleMap (0 : ℂ) r) θ •
          ((1 / (circleMap (0 : ℂ) r θ - 0) ^ 2) • h (circleMap (0 : ℂ) r θ))‖)
      volume 0 (2 * Real.pi) := by
    have hcont : Continuous fun θ : ℝ ↦
        deriv (circleMap (0 : ℂ) r) θ •
          ((1 / (circleMap (0 : ℂ) r θ - 0) ^ 2) • h (circleMap (0 : ℂ) r θ)) := by
      have hh_c : Continuous fun θ : ℝ ↦ h (circleMap (0 : ℂ) r θ) :=
        hh_cont.comp_continuous (continuous_circleMap (0 : ℂ) r) fun θ ↦ by
          rw [mem_closedBall, dist_eq_norm, sub_zero, norm_circleMap_zero, abs_of_pos hr_pos]
      have hne : ∀ θ : ℝ, (circleMap (0 : ℂ) r θ - 0) ^ 2 ≠ 0 := fun θ ↦ by
        rw [sub_zero]
        refine pow_ne_zero 2 (norm_ne_zero_iff.mp ?_)
        rw [norm_circleMap_zero, abs_of_pos hr_pos]
        exact hr_pos.ne'
      simp_rw [deriv_circleMap, smul_eq_mul]
      refine ((continuous_circleMap 0 r).mul continuous_const).mul
        ((continuous_const.div (((continuous_circleMap 0 r).sub continuous_const).pow 2)
          hne).mul hh_c)
    exact hcont.norm.intervalIntegrable 0 (2 * Real.pi)
  have hB_cont : Continuous B := by dsimp only [B]; fun_prop
  have hint2 : IntervalIntegrable B volume 0 (2 * Real.pi) :=
    hB_cont.intervalIntegrable 0 (2 * Real.pi)
  have hint_B_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), B θ =
      2 * Real.pi * ((8 / 3) * C / (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 / 4)) := by
    let F : ℝ → ℝ := fun θ ↦
      (8 / 3) * C / (1 - ‖z‖ ^ 2) *
        ((1 + ‖z‖ ^ 2 / 4) * θ + z.re * Real.sin θ - z.im * Real.cos θ)
    have hF_deriv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (B θ) θ := fun θ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + ‖z‖ ^ 2 / 4) * t) (1 + ‖z‖ ^ 2 / 4) θ := by
        simpa using (hasDerivAt_id θ).const_mul (1 + ‖z‖ ^ 2 / 4)
      have hd2 : HasDerivAt (fun t : ℝ ↦ z.re * Real.sin t) (z.re * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul z.re
      have hd3 : HasDerivAt (fun t : ℝ ↦ z.im * Real.cos t) (z.im * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul z.im
      refine (((hd1.add hd2).sub hd3).const_mul ((8 / 3) * C / (1 - ‖z‖ ^ 2))).congr_deriv ?_
      dsimp only [B]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint2]
    dsimp only [F]
    rw [Real.sin_two_pi, Real.sin_zero, Real.cos_two_pi, Real.cos_zero]
    ring
  have h2pi_norm : ‖(2 * Real.pi * Complex.I) • deriv h 0‖ =
      2 * Real.pi * ((1 - ‖z‖ ^ 2) * ‖deriv g z‖) := by
    rw [smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos, hnorm_dh0]
  have hmain_ineq : 2 * Real.pi * ((1 - ‖z‖ ^ 2) * ‖deriv g z‖) ≤
      2 * Real.pi * ((8 / 3) * C / (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 / 4)) := by
    calc 2 * Real.pi * ((1 - ‖z‖ ^ 2) * ‖deriv g z‖)
        = ‖∮ ζ in C((0 : ℂ), r), (1 / (ζ - 0) ^ 2) • h ζ‖ := by rw [hcif, h2pi_norm]
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖deriv (circleMap (0 : ℂ) r) θ •
              ((1 / (circleMap (0 : ℂ) r θ - 0) ^ 2) • h (circleMap (0 : ℂ) r θ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), B θ :=
          intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun θ _ ↦ hint_bd θ
      _ = 2 * Real.pi * ((8 / 3) * C / (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 / 4)) := hint_B_eval
  have hstep1 : (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤
      (8 / 3) * C / (1 - ‖z‖ ^ 2) * (5 / 4) := by
    have h1 : (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤
        (8 / 3) * C / (1 - ‖z‖ ^ 2) * (1 + ‖z‖ ^ 2 / 4) :=
      (mul_le_mul_iff_right₀ Real.two_pi_pos).mp hmain_ineq
    have h2 : 1 + ‖z‖ ^ 2 / 4 ≤ 5 / 4 := by nlinarith [norm_nonneg z]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hden_pos.le
  have hrhs : (1 - ‖z‖ ^ 2) * ((8 / 3) * C / (1 - ‖z‖ ^ 2) * (5 / 4)) = (10 / 3) * C := by
    field_simp [hden_pos.ne']; ring
  linarith

/-! ### 2. Small-Norm Slice Operator and Vector Bounds (`3 ≤ n` and `n = 2`) -/

private lemma update_mem_polydisk' {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k : Fin n)
    {s : ℂ} (hs : s ∈ Metric.ball (0 : ℂ) 1) : Function.update z k s ∈ polydisk n := by
  rw [mem_polydisk_iff]
  intro i
  by_cases hik : i = k
  · subst hik; simpa [Function.update_self, mem_ball_zero_iff] using hs
  · simpa [Function.update_of_ne hik] using mem_polydisk_iff.mp hz i

private lemma differentiable_update' {n : ℕ} (z : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (fun s : ℂ ↦ Function.update z k s) := fun s ↦
  (hasFDerivAt_update z (i := k) s).differentiableAt

private lemma one_sub_pi_norm_sq_pos' {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    0 < 1 - ‖z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
  exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz1 two_ne_zero)

private lemma one_sub_pi_norm_sq_le_coord' {n : ℕ} {z : Fin n → ℂ} (i : Fin n) :
    1 - ‖z‖ ^ 2 ≤ 1 - ‖z i‖ ^ 2 := by
  have hle : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
  nlinarith [norm_nonneg (z i)]

private lemma pde_slice_bounds_ge_three {n : ℕ} (hn : 3 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1) :
    ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ 0 ≤ b₀ ∧ a₀ + b₀ ≤ 1 ∧
      (∀ z ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ ≤ 1 → ∀ v : Fin n → ℂ,
        (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v) ≤ a₀ * euclidNorm v) ∧
      (∀ z ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ ≤ 1 →
        Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ b₀) := by
  have hn2 : 2 ≤ n := by omega
  have hS' := hS
  rw [polydiskPDEBounded_def] at hS'
  have hα : 0 ≤ α := (hasPDEBound_iff S α).mp hS'.2 |>.1
  let a₀ : ℝ := 1.6 * (n : ℝ) * Real.sqrt n * α
  let b₀ : ℝ := (n : ℝ) *
    ((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
      2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2)
  have hn_real : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have ha₀_nn : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  have hb₀_nn : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hab : a₀ + b₀ ≤ 1 := by
    set c : ℝ := (n : ℝ) * Real.sqrt n * α
    have hc_nn : 0 ≤ c := by positivity
    have hc_le : c ≤ 10 / 61 := by norm_num at hsmall ⊢; exact hsmall
    have hn_pos : (0 : ℝ) < n := by linarith
    have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    have hsqrt_le : Real.sqrt 2 / Real.sqrt n ≤ 5 / 6 := by
      rw [← Real.sqrt_div zero_le_two]
      calc Real.sqrt (2 / (n : ℝ))
          ≤ Real.sqrt (2 / 3) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left zero_le_two
            (by norm_num) hn_real)
        _ ≤ Real.sqrt ((5 / 6 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 5 / 6 := Real.sqrt_sq (by norm_num)
    have hna : (n : ℝ) * α = c / Real.sqrt n := by
      dsimp only [c]; field_simp [hsqrtn_pos.ne']
    have hna2 : (n : ℝ) ^ 2 * α ^ 2 = c ^ 2 / (n : ℝ) := by
      have hsqn : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      dsimp only [c]; field_simp [hn_pos.ne']; rw [hsqn]; ring
    have ht1 : (n : ℝ) * (4 * Real.sqrt 2 * α / ((n : ℝ) - 1)) ≤ (5 / 3) * c := by
      have h2_le : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      calc (n : ℝ) * (4 * Real.sqrt 2 * α / ((n : ℝ) - 1))
          = 4 * (Real.sqrt 2 / Real.sqrt n) * c / ((n : ℝ) - 1) := by
            rw [← mul_div_assoc ((n : ℝ)), show (n : ℝ) * (4 * Real.sqrt 2 * α) =
              4 * Real.sqrt 2 * ((n : ℝ) * α) by ring, hna]
            field_simp [hsqrtn_pos.ne', hn1_pos.ne']
        _ ≤ 4 * (5 / 6) * c / 2 := by
            refine div_le_div₀ (by positivity) ?_ zero_lt_two h2_le
            nlinarith
        _ = (5 / 3) * c := by ring
    have ht2 : (n : ℝ) * (2 * (n : ℝ) * α ^ 2 / ((n : ℝ) - 1)) ≤ (1 / 3) * c ^ 2 := by
      calc (n : ℝ) * (2 * (n : ℝ) * α ^ 2 / ((n : ℝ) - 1))
          = 2 * ((n : ℝ) ^ 2 * α ^ 2) / ((n : ℝ) - 1) := by ring
        _ = 2 * c ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [hna2]; field_simp [hn_pos.ne', hn1_pos.ne']
        _ ≤ 2 * c ^ 2 / 6 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
        _ = (1 / 3) * c ^ 2 := by ring
    have ht3 : (n : ℝ) * (2 * Real.sqrt 2 * α) ≤ (5 / 3) * c := by
      calc (n : ℝ) * (2 * Real.sqrt 2 * α)
          = 2 * (Real.sqrt 2 / Real.sqrt n) * c := by
            rw [show (n : ℝ) * (2 * Real.sqrt 2 * α) = 2 * Real.sqrt 2 * ((n : ℝ) * α) by ring,
              hna]
            ring
        _ ≤ 2 * (5 / 6) * c := by nlinarith
        _ = (5 / 3) * c := by ring
    have ht4 : (n : ℝ) * (2 * ((n : ℝ) + 1) * α ^ 2) ≤ (8 / 9) * c ^ 2 := by
      calc (n : ℝ) * (2 * ((n : ℝ) + 1) * α ^ 2)
          = 2 * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 * α ^ 2) / (n : ℝ) := by
            field_simp [hn_pos.ne']
        _ = 2 * ((n : ℝ) + 1) / (n : ℝ) ^ 2 * c ^ 2 := by
            rw [hna2]; field_simp [hn_pos.ne']
        _ ≤ (8 / 9) * c ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg c)
            rw [div_le_iff₀ (sq_pos_of_pos hn_pos)]
            nlinarith
    have hb₀_expand : b₀ =
        (n : ℝ) * (4 * Real.sqrt 2 * α / ((n : ℝ) - 1)) +
          (n : ℝ) * (2 * (n : ℝ) * α ^ 2 / ((n : ℝ) - 1)) +
          (n : ℝ) * (2 * Real.sqrt 2 * α) +
          (n : ℝ) * (2 * ((n : ℝ) + 1) * α ^ 2) := by
      dsimp only [b₀]; ring
    have ha₀_eq : a₀ = (8 / 5) * c := by dsimp only [a₀, c]; norm_num; ring
    have hc2_le : c ^ 2 ≤ (10 / 61) ^ 2 := pow_le_pow_left₀ hc_nn hc_le 2
    linarith
  have hoff_P0 : ∀ z ∈ polydisk n, ∀ {i j : Fin n}, i ≠ j →
      ‖S.P0 i j z‖ ≤
        (2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) /
          (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
    intro z hz i j hij
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos' hz
    have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical hn2 (isOpen_polydisk n)
      (convex_polydisk n).isPreconnected hS'.1 hz i j
    have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsum_d : ∑ r : Fin n, cPartial r (S.P r i j) z =
        cPartial i (S.P i i j) z + cPartial j (S.P j i j) z := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_eq_single j (fun r hr hrj ↦ ?_) (fun h ↦ absurd hj_er h)
      have hri : r ≠ i := Finset.ne_of_mem_erase hr
      have hev : S.P r i j =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isOpen_polydisk n).mem_nhds hz] with w hw
        exact hS.P_eq_zero_of_ne hw hri hrj
      rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply]
    have hd_single : ∀ a b : Fin n, a ≠ b →
        ‖cPartial a (S.P a a b) z‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro a b hab_ne
      have hzb_pos : 0 < 1 - ‖z b‖ ^ 2 := lt_of_lt_of_le hden_pos (one_sub_pi_norm_sq_le_coord' b)
      let g : ℂ → ℂ := fun s ↦ S.P a a b (Function.update z a s)
      have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
        (hS'.1.2.1.1 a a b).comp (differentiable_update' z a).differentiableOn
          fun _ hs ↦ update_mem_polydisk' hz a hs
      let C : ℝ := Real.sqrt 2 * α / (1 - ‖z b‖ ^ 2)
      have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ C := by
        intro s hs
        let w : Fin n → ℂ := Function.update z a s
        have hw : w ∈ polydisk n := update_mem_polydisk' hz a hs
        have h1 := hS.one_sub_norm_sq_mul_norm_P_le hw a b
        rw [hS'.1.1.2.1 w hw a b a, show w b = z b by simp [w, Function.update_of_ne hab_ne.symm]]
          at h1
        exact (le_div_iff₀ hzb_pos).mpr (by simpa [g, w, mul_comm] using h1)
      have hza_ball : z a ∈ Metric.ball (0 : ℂ) 1 := by
        simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz a
      have hderiv := disc_deriv_le_of_norm_le hg_diff hg_bd hza_ball
      have hc_eq : cPartial a (S.P a a b) z = deriv g (z a) :=
        cPartial_eq_deriv_update
          ((hS'.1.2.1.1 a a b).differentiableAt ((isOpen_polydisk n).mem_nhds hz)) a
      rw [← hc_eq] at hderiv
      calc ‖cPartial a (S.P a a b) z‖
          ≤ Real.sqrt 2 * α / ((1 - ‖z b‖ ^ 2) * (1 - ‖z a‖ ^ 2)) := by
            simpa [C, div_div] using hderiv
        _ ≤ Real.sqrt 2 * α / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hden_pos)
              (mul_le_mul (one_sub_pi_norm_sq_le_coord' b) (one_sub_pi_norm_sq_le_coord' a)
                hden_pos.le hzb_pos.le)
        _ = Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hd_bd : ‖∑ r : Fin n, cPartial r (S.P r i j) z‖ ≤
        2 * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by
      rw [hsum_d]
      have hev_j : S.P j i j =ᶠ[𝓝 z] S.P j j i := by
        filter_upwards [(isOpen_polydisk n).mem_nhds hz] with w hw
        exact hS'.1.1.2.1 w hw j i j
      have hcj : cPartial j (S.P j i j) z = cPartial j (S.P j j i) z := by
        rw [cPartial_def, hev_j.fderiv_eq, ← cPartial_def]
      calc ‖cPartial i (S.P i i j) z + cPartial j (S.P j i j) z‖
          ≤ ‖cPartial i (S.P i i j) z‖ + ‖cPartial j (S.P j i j) z‖ := norm_add_le _ _
        _ = ‖cPartial i (S.P i i j) z‖ + ‖cPartial j (S.P j j i) z‖ := by rw [hcj]
        _ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 + Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 :=
            add_le_add (hd_single i j hij) (hd_single j i hij.symm)
        _ = 2 * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hP_entry : ∀ k a : Fin n, ‖S.P k a k z‖ ≤ Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) := fun k a ↦ by
      rw [le_div_iff₀ hden_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right (one_sub_pi_norm_sq_le_coord' a) (norm_nonneg _)).trans
        (hS.one_sub_norm_sq_mul_norm_P_le hz k a)
    have hq_i : ‖∑ k : Fin n, S.P k i j z * S.P i i k z‖ ≤ 4 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
      have hsplit : ∑ k : Fin n, S.P k i j z * S.P i i k z =
          S.P i i j z * S.P i i i z + S.P j i j z * S.P i i j z := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        congr 1
        exact Finset.sum_eq_single j
          (fun k hk hkj ↦ by
            rw [hS.P_eq_zero_of_ne hz (Finset.ne_of_mem_erase hk) hkj, zero_mul])
          (fun h ↦ absurd hj_er h)
      rw [hsplit]
      have hp1 : ‖S.P i i j z * S.P i i i z‖ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [norm_mul, hS'.1.1.2.1 z hz i i j]
        calc ‖S.P i j i z‖ * ‖S.P i i i z‖
            ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) * (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) :=
              mul_le_mul (hP_entry i j) (hP_entry i i) (norm_nonneg _) (by positivity)
          _ = 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
              rw [← sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      have hp2 : ‖S.P j i j z * S.P i i j z‖ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [norm_mul, hS'.1.1.2.1 z hz i i j]
        calc ‖S.P j i j z‖ * ‖S.P i j i z‖
            ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) * (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) :=
              mul_le_mul (hP_entry j i) (hP_entry i j) (norm_nonneg _) (by positivity)
          _ = 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
              rw [← sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
      calc ‖S.P i i j z * S.P i i i z + S.P j i j z * S.P i i j z‖
          ≤ ‖S.P i i j z * S.P i i i z‖ + ‖S.P j i j z * S.P i i j z‖ := norm_add_le _ _
        _ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 + 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := add_le_add hp1 hp2
        _ = 4 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hq_ne : ∀ r ∈ Finset.univ.erase i,
        ‖∑ k : Fin n, S.P k r j z * S.P r i k z‖ ≤ 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro r hr
      have hri : r ≠ i := Finset.ne_of_mem_erase hr
      have hsingle : ∑ k : Fin n, S.P k r j z * S.P r i k z = S.P r r j z * S.P r i r z :=
        Finset.sum_eq_single r
          (fun k _ hkr ↦ by rw [hS.P_eq_zero_of_ne hz hri hkr.symm, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ r) h)
      rw [hsingle, norm_mul, hS'.1.1.2.1 z hz r r j]
      calc ‖S.P r j r z‖ * ‖S.P r i r z‖
          ≤ (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) * (Real.sqrt 2 * α / (1 - ‖z‖ ^ 2)) :=
            mul_le_mul (hP_entry r j) (hP_entry r i) (norm_nonneg _) (by positivity)
        _ = 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
            rw [← sq, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hcard_er : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hq_bd : ‖∑ r : Fin n, ∑ k : Fin n, S.P k r j z * S.P r i k z‖ ≤
        2 * ((n : ℝ) + 1) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      calc ‖(∑ k, S.P k i j z * S.P i i k z) +
              ∑ r ∈ Finset.univ.erase i, ∑ k, S.P k r j z * S.P r i k z‖
          ≤ ‖∑ k, S.P k i j z * S.P i i k z‖ +
              ∑ r ∈ Finset.univ.erase i, ‖∑ k, S.P k r j z * S.P r i k z‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ 4 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 +
              ∑ _r ∈ Finset.univ.erase i, 2 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 :=
            add_le_add hq_i (Finset.sum_le_sum hq_ne)
        _ = 2 * ((n : ℝ) + 1) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_er]; ring
    have hnc_norm : ‖((n : ℂ) - 1)‖ = (n : ℝ) - 1 := by
      have heq : ((n : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
    rw [hP0]
    calc ‖-(1 / ((n : ℂ) - 1)) * ∑ r, cPartial r (S.P r i j) z +
            1 / ((n : ℂ) - 1) * ∑ r, ∑ k, S.P k r j z * S.P r i k z‖
        ≤ ‖-(1 / ((n : ℂ) - 1)) * ∑ r, cPartial r (S.P r i j) z‖ +
            ‖1 / ((n : ℂ) - 1) * ∑ r, ∑ k, S.P k r j z * S.P r i k z‖ := norm_add_le _ _
      _ = ((n : ℝ) - 1)⁻¹ * ‖∑ r, cPartial r (S.P r i j) z‖ +
            ((n : ℝ) - 1)⁻¹ * ‖∑ r, ∑ k, S.P k r j z * S.P r i k z‖ := by
          simp only [one_div, norm_mul, norm_neg, norm_inv, hnc_norm]
      _ ≤ ((n : ℝ) - 1)⁻¹ * (2 * Real.sqrt 2 * α / (1 - ‖z‖ ^ 2) ^ 2) +
            ((n : ℝ) - 1)⁻¹ * (2 * ((n : ℝ) + 1) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hd_bd (inv_nonneg.mpr hn1_pos.le))
            (mul_le_mul_of_nonneg_left hq_bd (inv_nonneg.mpr hn1_pos.le))
      _ = (2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) /
            (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) := by
          field_simp [hn1_pos.ne', hden_pos.ne']
  refine ⟨a₀, b₀, ha₀_nn, hb₀_nn, hab, ?_, ?_⟩
  · intro z hz ζ hζ v
    exact euclidNorm_pdeSliceMat_transpose_mulVec_le hS hz hζ v
  · intro z hz ζ hζ
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos' hz
    have hcoord : ∀ j : Fin n, ‖pdeSliceVec S ζ z j‖ ≤
        ((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
          2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro j
      have hcard_er : ((Finset.univ.erase j).card : ℝ) = (n : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [pdeSliceVec_apply]
      calc ‖∑ i, ζ i * S.P0 i j z‖
          ≤ ∑ i, ‖ζ i * S.P0 i j z‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖S.P0 i j z‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ)
        _ = ‖S.P0 j j z‖ + ∑ i ∈ Finset.univ.erase j, ‖S.P0 i j z‖ :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
        _ ≤ (4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) /
              (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) +
            ∑ _i ∈ Finset.univ.erase j,
              (2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) /
                (((n : ℝ) - 1) * (1 - ‖z‖ ^ 2) ^ 2) :=
            add_le_add (norm_pde_P0_diag_le hn2 hS hz j)
              (Finset.sum_le_sum fun i hi ↦ hoff_P0 z hz (Finset.ne_of_mem_erase hi))
        _ = ((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
              2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
            field_simp [hn1_pos.ne', hden_pos.ne']
            ring
    have hpi : ‖pdeSliceVec S ζ z‖ ≤
        ((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
          2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord
    have hsqn : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z)
        ≤ Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 * (Real.sqrt n * ‖pdeSliceVec S ζ z‖) :=
          mul_le_mul_of_nonneg_left (euclidNorm_le_sqrt_mul_norm _) (by positivity)
      _ ≤ Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 *
            (Real.sqrt n * (((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
              2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))
            (by positivity)
      _ = b₀ := by
          dsimp only [b₀]
          have hmul : Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 *
              (Real.sqrt n * (((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
                2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) =
              (Real.sqrt n * Real.sqrt n) *
                (((4 * Real.sqrt 2 * α + 2 * (n : ℝ) * α ^ 2) / ((n : ℝ) - 1) +
                  2 * Real.sqrt 2 * α + 2 * ((n : ℝ) + 1) * α ^ 2)) := by
            field_simp [hden_pos.ne']
          rw [hmul, hsqn]

private lemma pde_slice_bounds_two {S : SchwarzianPDE 2} {α : ℝ}
    (hS : polydiskPDEBounded S α) (hsmall : (2 : ℝ) * Real.sqrt 2 * α ≤ 1 / 6.1) :
    ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ 0 ≤ b₀ ∧ a₀ + b₀ ≤ 1 ∧
      (∀ z ∈ polydisk 2, ∀ ζ : Fin 2 → ℂ, ‖ζ‖ ≤ 1 → ∀ v : Fin 2 → ℂ,
        (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v) ≤ a₀ * euclidNorm v) ∧
      (∀ z ∈ polydisk 2, ∀ ζ : Fin 2 → ℂ, ‖ζ‖ ≤ 1 →
        Real.sqrt 2 * (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ b₀) := by
  have hS' := hS
  rw [polydiskPDEBounded_def] at hS'
  obtain ⟨hα, hbound⟩ := (hasPDEBound_iff S α).mp hS'.2
  have hcan := hS'.1.1
  let a₀ : ℝ := 2 * Real.sqrt 2 * α
  let b₀ : ℝ := 2 * ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2)
  have ha₀_nn : 0 ≤ a₀ := by dsimp only [a₀]; positivity
  have hb₀_nn : 0 ≤ b₀ := by dsimp only [b₀]; positivity
  have hab : a₀ + b₀ ≤ 1 := by
    set c : ℝ := 2 * Real.sqrt 2 * α
    have hc_nn : 0 ≤ c := ha₀_nn
    have hc_le : c ≤ 10 / 61 := by dsimp only [c]; norm_num at hsmall ⊢; exact hsmall
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hc_alpha : α ^ 2 = c ^ 2 / 8 := by
      dsimp only [c]; field_simp; rw [hsq2]; ring
    have hlin_c : 2 * ((16 / 3) * Real.sqrt (3 / 2) * α) ≤ (14 / 3) * c := by
      have hsqrt_le : Real.sqrt (3 / 2) * Real.sqrt 2 ≤ 7 / 4 := by
        rw [← Real.sqrt_mul (by norm_num)]
        calc Real.sqrt (3 / 2 * 2)
            = Real.sqrt 3 := by norm_num
          _ ≤ Real.sqrt ((7 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
          _ = 7 / 4 := Real.sqrt_sq (by norm_num)
      have hid : 2 * ((16 / 3) * Real.sqrt (3 / 2) * α) =
          (8 / 3) * (Real.sqrt (3 / 2) * Real.sqrt 2) * c := by
        dsimp only [c]
        calc 2 * ((16 / 3) * Real.sqrt (3 / 2) * α)
            = (8 / 3) * Real.sqrt (3 / 2) * (Real.sqrt 2 ^ 2) * 2 * α := by rw [hsq2]; ring
          _ = (8 / 3) * (Real.sqrt (3 / 2) * Real.sqrt 2) * (2 * Real.sqrt 2 * α) := by ring
      rw [hid]
      nlinarith
    have hc2_le : c ^ 2 ≤ (10 / 61) ^ 2 := pow_le_pow_left₀ hc_nn hc_le 2
    have hb₀_le : b₀ ≤ (14 / 3) * c + (9 / 8) * c ^ 2 := by
      dsimp only [b₀]; linarith [hc_alpha]
    dsimp only [a₀] at *
    linarith
  have hmaster : ∀ z ∈ polydisk 2, ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → 0 ≤ c₁ →
      c₀ ^ 2 * (c₀ ^ 2 + 4 * c₁ ^ 2) * ((1 - ‖z 0‖ ^ 2) ^ 2 * ‖S.P 1 0 1 z‖ ^ 2) +
        c₁ ^ 2 * (4 * c₀ ^ 2 + c₁ ^ 2) * ((1 - ‖z 1‖ ^ 2) ^ 2 * ‖S.P 0 0 1 z‖ ^ 2) ≤
        2 * α ^ 2 * (c₀ ^ 2 + c₁ ^ 2) ^ 2 := by
    intro z hz c₀ c₁ hc₀ hc₁
    let d₀ : ℝ := 1 - ‖z 0‖ ^ 2
    let d₁ : ℝ := 1 - ‖z 1‖ ^ 2
    have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (one_sub_pi_norm_sq_pos' hz)
      (one_sub_pi_norm_sq_le_coord' 0)
    have hd₁_pos : 0 < d₁ := lt_of_lt_of_le (one_sub_pi_norm_sq_pos' hz)
      (one_sub_pi_norm_sq_le_coord' 1)
    let p : ℂ := S.P 1 0 1 z
    let q : ℂ := S.P 0 0 1 z
    have hP000 : S.P 0 0 0 z = -p := by
      have ht := hcan.1 z hz 0
      rw [Fin.sum_univ_two] at ht
      linear_combination ht
    have hP111 : S.P 1 1 1 z = -q := by
      have ht := hcan.1 z hz 1
      rw [Fin.sum_univ_two, hcan.2.1 z hz 0 1 0] at ht
      linear_combination ht
    have hP011 : S.P 0 1 1 z = 0 := hS.P_eq_zero_of_ne hz (by decide) (by decide)
    have hP100 : S.P 1 0 0 z = 0 := hS.P_eq_zero_of_ne hz (by decide) (by decide)
    have hP010 : S.P 0 1 0 z = q := hcan.2.1 z hz 0 1 0
    have hP110 : S.P 1 1 0 z = p := hcan.2.1 z hz 1 1 0
    let vp : Fin 2 → ℂ := ![((c₀ * d₀ : ℝ) : ℂ), ((c₁ * d₁ : ℝ) : ℂ)]
    let vm : Fin 2 → ℂ := ![((c₀ * d₀ : ℝ) : ℂ), ((-(c₁ * d₁) : ℝ) : ℂ)]
    have hvp_b : bergmanNorm z vp ^ 2 = 2 * (c₀ ^ 2 + c₁ ^ 2) := by
      rw [bergmanNorm_sq, bergmanNormSq_def, Fin.sum_univ_two]
      simp only [vp, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg hc₁,
        abs_of_pos hd₀_pos, abs_of_pos hd₁_pos]
      change 2 * ((c₀ * d₀) ^ 2 / d₀ ^ 2 + (c₁ * d₁) ^ 2 / d₁ ^ 2) = _
      field_simp [hd₀_pos.ne', hd₁_pos.ne']
    have hvm_b : bergmanNorm z vm ^ 2 = 2 * (c₀ ^ 2 + c₁ ^ 2) := by
      rw [bergmanNorm_sq, bergmanNormSq_def, Fin.sum_univ_two]
      simp only [vm, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_neg, norm_neg,
        Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc₀, abs_of_nonneg hc₁,
        abs_of_pos hd₀_pos, abs_of_pos hd₁_pos]
      change 2 * ((c₀ * d₀) ^ 2 / d₀ ^ 2 + (c₁ * d₁) ^ 2 / d₁ ^ 2) = _
      field_simp [hd₀_pos.ne', hd₁_pos.ne']
    have hquad_eval : ∀ v : Fin 2 → ℂ,
        pdeQuad S z v 0 = -(v 0 ^ 2 * p) + 2 * v 0 * v 1 * q ∧
          pdeQuad S z v 1 = 2 * v 0 * v 1 * p - v 1 ^ 2 * q := fun v ↦ by
      refine ⟨?_, ?_⟩ <;>
        · rw [pdeQuad_apply_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
          simp only [hP000, hP111, hP011, hP100, hP010, hP110]
          ring
    have hbp : bergmanNormSq z (pdeQuad S z vp) ≤ α ^ 2 * (2 * (c₀ ^ 2 + c₁ ^ 2)) ^ 2 := by
      rw [← bergmanNorm_sq, ← hvp_b, ← mul_pow]
      exact pow_le_pow_left₀ (bergmanNorm_nonneg _ _) (hbound z hz vp) 2
    have hbm : bergmanNormSq z (pdeQuad S z vm) ≤ α ^ 2 * (2 * (c₀ ^ 2 + c₁ ^ 2)) ^ 2 := by
      rw [← bergmanNorm_sq, ← hvm_b, ← mul_pow]
      exact pow_le_pow_left₀ (bergmanNorm_nonneg _ _) (hbound z hz vm) 2
    have hpar : ∀ x y : ℂ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have hsum_b : bergmanNormSq z (pdeQuad S z vp) + bergmanNormSq z (pdeQuad S z vm) =
        4 * (c₀ ^ 2 * (c₀ ^ 2 + 4 * c₁ ^ 2) * (d₀ ^ 2 * ‖p‖ ^ 2) +
          c₁ ^ 2 * (4 * c₀ ^ 2 + c₁ ^ 2) * (d₁ ^ 2 * ‖q‖ ^ 2)) := by
      rw [bergmanNormSq_def, bergmanNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [(hquad_eval vp).1, (hquad_eval vp).2, (hquad_eval vm).1, (hquad_eval vm).2]
      simp only [vp, vm, Matrix.cons_val_zero, Matrix.cons_val_one]
      let X₀ : ℂ := -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p)
      let Y₀ : ℂ := 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * q
      let X₁ : ℂ := -(((c₁ * d₁ : ℝ) : ℂ) ^ 2 * q)
      let Y₁ : ℂ := 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * p
      have he0 : ‖X₀ + Y₀‖ ^ 2 + ‖X₀ - Y₀‖ ^ 2 = 2 * ‖X₀‖ ^ 2 + 2 * ‖Y₀‖ ^ 2 := hpar X₀ Y₀
      have he1 : ‖X₁ + Y₁‖ ^ 2 + ‖X₁ - Y₁‖ ^ 2 = 2 * ‖X₁‖ ^ 2 + 2 * ‖Y₁‖ ^ 2 := hpar X₁ Y₁
      have hrw0p : -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p) +
          2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * q = X₀ + Y₀ := rfl
      have hrw0m : -(((c₀ * d₀ : ℝ) : ℂ) ^ 2 * p) +
          2 * ((c₀ * d₀ : ℝ) : ℂ) * ((-(c₁ * d₁) : ℝ) : ℂ) * q = X₀ - Y₀ := by
        dsimp only [X₀, Y₀]; push_cast; ring
      have hrw1p : 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((c₁ * d₁ : ℝ) : ℂ) * p -
          ((c₁ * d₁ : ℝ) : ℂ) ^ 2 * q = X₁ + Y₁ := by dsimp only [X₁, Y₁]; ring
      have hrw1m : 2 * ((c₀ * d₀ : ℝ) : ℂ) * ((-(c₁ * d₁) : ℝ) : ℂ) * p -
          ((-(c₁ * d₁) : ℝ) : ℂ) ^ 2 * q = X₁ - Y₁ := by
        dsimp only [X₁, Y₁]; push_cast; ring
      rw [hrw0p, hrw0m, hrw1p, hrw1m]
      have hnX₀ : ‖X₀‖ ^ 2 = c₀ ^ 4 * d₀ ^ 4 * ‖p‖ ^ 2 := by
        dsimp only [X₀]
        rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc₀ hd₀_pos.le)]
        ring
      have hnY₀ : ‖Y₀‖ ^ 2 = 4 * c₀ ^ 2 * c₁ ^ 2 * d₀ ^ 2 * d₁ ^ 2 * ‖q‖ ^ 2 := by
        dsimp only [Y₀]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc₀ hd₀_pos.le),
          abs_of_nonneg (mul_nonneg hc₁ hd₁_pos.le)]
        ring
      have hnX₁ : ‖X₁‖ ^ 2 = c₁ ^ 4 * d₁ ^ 4 * ‖q‖ ^ 2 := by
        dsimp only [X₁]
        rw [norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hc₁ hd₁_pos.le)]
        ring
      have hnY₁ : ‖Y₁‖ ^ 2 = 4 * c₀ ^ 2 * c₁ ^ 2 * d₀ ^ 2 * d₁ ^ 2 * ‖p‖ ^ 2 := by
        dsimp only [Y₁]
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc₀ hd₀_pos.le),
          abs_of_nonneg (mul_nonneg hc₁ hd₁_pos.le)]
        ring
      change 2 * (‖X₀ + Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ + Y₁‖ ^ 2 / d₁ ^ 2) +
          2 * (‖X₀ - Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ - Y₁‖ ^ 2 / d₁ ^ 2) = _
      have hcomb : 2 * (‖X₀ + Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ + Y₁‖ ^ 2 / d₁ ^ 2) +
          2 * (‖X₀ - Y₀‖ ^ 2 / d₀ ^ 2 + ‖X₁ - Y₁‖ ^ 2 / d₁ ^ 2) =
          2 * ((‖X₀ + Y₀‖ ^ 2 + ‖X₀ - Y₀‖ ^ 2) / d₀ ^ 2 +
            (‖X₁ + Y₁‖ ^ 2 + ‖X₁ - Y₁‖ ^ 2) / d₁ ^ 2) := by ring
      rw [hcomb, he0, he1, hnX₀, hnY₀, hnX₁, hnY₁]
      field_simp [hd₀_pos.ne', hd₁_pos.ne']
      ring
    linarith
  have hp_bd : ∀ z ∈ polydisk 2,
      (1 - ‖z 0‖ ^ 2) * ‖S.P 1 0 1 z‖ ≤ Real.sqrt (3 / 2) * α := by
    intro z hz
    have hd₀_pos : 0 < 1 - ‖z 0‖ ^ 2 := lt_of_lt_of_le (one_sub_pi_norm_sq_pos' hz)
      (one_sub_pi_norm_sq_le_coord' 0)
    have hm := hmaster z hz (Real.sqrt 2) 1 (Real.sqrt_nonneg 2) zero_le_one
    rw [Real.sq_sqrt zero_le_two] at hm
    have hnn_q : 0 ≤ (1 - ‖z 1‖ ^ 2) ^ 2 * ‖S.P 0 0 1 z‖ ^ 2 := by positivity
    have hsq : ((1 - ‖z 0‖ ^ 2) * ‖S.P 1 0 1 z‖) ^ 2 ≤ (Real.sqrt (3 / 2) * α) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hq_bd : ∀ z ∈ polydisk 2,
      (1 - ‖z 1‖ ^ 2) * ‖S.P 0 0 1 z‖ ≤ Real.sqrt (3 / 2) * α := by
    intro z hz
    have hd₁_pos : 0 < 1 - ‖z 1‖ ^ 2 := lt_of_lt_of_le (one_sub_pi_norm_sq_pos' hz)
      (one_sub_pi_norm_sq_le_coord' 1)
    have hm := hmaster z hz 1 (Real.sqrt 2) zero_le_one (Real.sqrt_nonneg 2)
    rw [Real.sq_sqrt zero_le_two] at hm
    have hnn_p : 0 ≤ (1 - ‖z 0‖ ^ 2) ^ 2 * ‖S.P 1 0 1 z‖ ^ 2 := by positivity
    have hsq : ((1 - ‖z 1‖ ^ 2) * ‖S.P 0 0 1 z‖) ^ 2 ≤ (Real.sqrt (3 / 2) * α) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hpq_sum : ∀ z ∈ polydisk 2,
      (1 - ‖z‖ ^ 2) ^ 2 * (‖S.P 1 0 1 z‖ ^ 2 + ‖S.P 0 0 1 z‖ ^ 2) ≤ (8 / 5) * α ^ 2 := by
    intro z hz
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos' hz
    have hm := hmaster z hz 1 1 zero_le_one zero_le_one
    have h0_le : (1 - ‖z‖ ^ 2) ^ 2 ≤ (1 - ‖z 0‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord' 0) 2
    have h1_le : (1 - ‖z‖ ^ 2) ^ 2 ≤ (1 - ‖z 1‖ ^ 2) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord' 1) 2
    have h5 : 5 * ((1 - ‖z‖ ^ 2) ^ 2 * (‖S.P 1 0 1 z‖ ^ 2 + ‖S.P 0 0 1 z‖ ^ 2)) ≤ 8 * α ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h0_le (sq_nonneg ‖S.P 1 0 1 z‖),
        mul_le_mul_of_nonneg_right h1_le (sq_nonneg ‖S.P 0 0 1 z‖)]
    linarith
  refine ⟨a₀, b₀, ha₀_nn, hb₀_nn, hab, ?_, ?_⟩
  · intro z hz ζ hζ v
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos' hz
    let p : ℂ := S.P 1 0 1 z
    let q : ℂ := S.P 0 0 1 z
    have hP000 : S.P 0 0 0 z = -p := by
      have ht := hcan.1 z hz 0; rw [Fin.sum_univ_two] at ht; linear_combination ht
    have hP111 : S.P 1 1 1 z = -q := by
      have ht := hcan.1 z hz 1
      rw [Fin.sum_univ_two, hcan.2.1 z hz 0 1 0] at ht
      linear_combination ht
    have hP011 : S.P 0 1 1 z = 0 := hS.P_eq_zero_of_ne hz (by decide) (by decide)
    have hP100 : S.P 1 0 0 z = 0 := hS.P_eq_zero_of_ne hz (by decide) (by decide)
    have hP010 : S.P 0 1 0 z = q := hcan.2.1 z hz 0 1 0
    have hP110 : S.P 1 1 0 z = p := hcan.2.1 z hz 1 1 0
    have hζ0 : ‖ζ 0‖ ≤ 1 := (norm_le_pi_norm ζ 0).trans hζ
    have hζ1 : ‖ζ 1‖ ≤ 1 := (norm_le_pi_norm ζ 1).trans hζ
    have hfrob_sq : ∑ j : Fin 2, ∑ k : Fin 2, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2 ≤
        5 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.transpose_apply, pdeSliceMat_apply, Fin.sum_univ_two,
        hP000, hP111, hP011, hP100, hP010, hP110, mul_zero, add_zero, zero_add]
      have he00 : ‖ζ 0 * -p + ζ 1 * q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
        have htri : ‖ζ 0 * -p + ζ 1 * q‖ ≤ ‖p‖ + ‖q‖ := by
          calc ‖ζ 0 * -p + ζ 1 * q‖ ≤ ‖ζ 0 * -p‖ + ‖ζ 1 * q‖ := norm_add_le _ _
            _ = ‖ζ 0‖ * ‖p‖ + ‖ζ 1‖ * ‖q‖ := by simp
            _ ≤ 1 * ‖p‖ + 1 * ‖q‖ := add_le_add
                (mul_le_mul_of_nonneg_right hζ0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hζ1 (norm_nonneg _))
            _ = ‖p‖ + ‖q‖ := by ring
        have hsq : ‖ζ 0 * -p + ζ 1 * q‖ ^ 2 ≤ (‖p‖ + ‖q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
      have he11 : ‖ζ 0 * p + ζ 1 * -q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
        have htri : ‖ζ 0 * p + ζ 1 * -q‖ ≤ ‖p‖ + ‖q‖ := by
          calc ‖ζ 0 * p + ζ 1 * -q‖ ≤ ‖ζ 0 * p‖ + ‖ζ 1 * -q‖ := norm_add_le _ _
            _ = ‖ζ 0‖ * ‖p‖ + ‖ζ 1‖ * ‖q‖ := by simp
            _ ≤ 1 * ‖p‖ + 1 * ‖q‖ := add_le_add
                (mul_le_mul_of_nonneg_right hζ0 (norm_nonneg _))
                (mul_le_mul_of_nonneg_right hζ1 (norm_nonneg _))
            _ = ‖p‖ + ‖q‖ := by ring
        have hsq : ‖ζ 0 * p + ζ 1 * -q‖ ^ 2 ≤ (‖p‖ + ‖q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
      have he01 : ‖ζ 0 * q‖ ^ 2 ≤ ‖q‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ0)
      have he10 : ‖ζ 1 * p‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hζ1)
      linarith
    have hfrob_le : (1 - ‖z‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2) ≤
        a₀ := by
      have hsq : ((1 - ‖z‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2)) ^ 2 ≤
          a₀ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc (1 - ‖z‖ ^ 2) ^ 2 * ∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2
            ≤ (1 - ‖z‖ ^ 2) ^ 2 * (5 * (‖p‖ ^ 2 + ‖q‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hfrob_sq (sq_nonneg _)
          _ = 5 * ((1 - ‖z‖ ^ 2) ^ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2)) := by ring
          _ ≤ 5 * ((8 / 5) * α ^ 2) := mul_le_mul_of_nonneg_left (hpq_sum z hz) (by norm_num)
          _ = a₀ ^ 2 := by
              dsimp only [a₀]; rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring
      exact (sq_le_sq₀ (by positivity) ha₀_nn).mp hsq
    calc (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v)
        ≤ (1 - ‖z‖ ^ 2) *
            (Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2) * euclidNorm v) :=
          mul_le_mul_of_nonneg_left (euclidNorm_mulVec_le_frobenius _ _) hden_pos.le
      _ = ((1 - ‖z‖ ^ 2) * Real.sqrt (∑ j, ∑ k, ‖(pdeSliceMat S ζ z)ᵀ j k‖ ^ 2)) *
            euclidNorm v := by ring
      _ ≤ a₀ * euclidNorm v := mul_le_mul_of_nonneg_right hfrob_le (euclidNorm_nonneg v)
  · intro z hz ζ hζ
    have hden_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_pi_norm_sq_pos' hz
    have hPii_bound : ∀ i : Fin 2, ∀ w ∈ polydisk 2,
        (1 - ‖w i‖ ^ 2) * ‖S.P i i i w‖ ≤ Real.sqrt (3 / 2) * α := by
      intro i w hw
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have ht := hcan.1 w hw 0; rw [Fin.sum_univ_two] at ht
        have heq : S.P 0 0 0 w = -S.P 1 0 1 w := by linear_combination ht
        rw [heq, norm_neg]; exact hp_bd w hw
      · have ht := hcan.1 w hw 1
        rw [Fin.sum_univ_two, hcan.2.1 w hw 0 1 0] at ht
        have heq : S.P 1 1 1 w = -S.P 0 0 1 w := by linear_combination ht
        rw [heq, norm_neg]; exact hq_bd w hw
    have hP0_diag : ∀ i : Fin 2,
        ‖S.P0 i i z‖ ≤
          ((10 / 3) * Real.sqrt (3 / 2) * α + 3 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro i
      have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical (n := 2) (by decide)
        (isOpen_polydisk 2) (convex_polydisk 2).isPreconnected hS'.1 hz i i
      have hsum_d : ∑ r : Fin 2, cPartial r (S.P r i i) z = cPartial i (S.P i i i) z := by
        refine Finset.sum_eq_single i (fun r _ hri ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
        have hev : S.P r i i =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
          filter_upwards [(isOpen_polydisk 2).mem_nhds hz] with w hw
          exact hS.P_eq_zero_of_ne hw hri hri
        rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply]
      have hsum_q : ∑ r : Fin 2, ∑ k : Fin 2, S.P k r i z * S.P r i k z =
          ∑ k : Fin 2, S.P k i k z * S.P k i k z := by
        have hinner : ∀ r : Fin 2, ∑ k : Fin 2, S.P k r i z * S.P r i k z =
            S.P r i r z * S.P r i r z := fun r ↦ by
          rw [Finset.sum_eq_single r]
          · rw [hcan.2.1 z hz r r i]
          · intro k _ hkr
            by_cases hki : k = i
            · have hri : r ≠ i := by rw [← hki]; exact hkr.symm
              rw [hki, hS.P_eq_zero_of_ne hz hri hri, mul_zero]
            · rw [hS.P_eq_zero_of_ne hz hkr hki, zero_mul]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        simp_rw [hinner]
      rw [hsum_d, hsum_q] at hP0
      have hd_bd : ‖cPartial i (S.P i i i) z‖ ≤
          (10 / 3) * (Real.sqrt (3 / 2) * α) / (1 - ‖z‖ ^ 2) ^ 2 := by
        let g : ℂ → ℂ := fun s ↦ S.P i i i (Function.update z i s)
        have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
          (hS'.1.2.1.1 i i i).comp (differentiable_update' z i).differentiableOn
            fun _ hs ↦ update_mem_polydisk' hz i hs
        have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1,
            ‖g s‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖s‖ ^ 2) := by
          intro s hs
          let w : Fin 2 → ℂ := Function.update z i s
          have hw : w ∈ polydisk 2 := update_mem_polydisk' hz i hs
          have hs_pos : 0 < 1 - ‖s‖ ^ 2 :=
            sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hs) two_ne_zero)
          have h1 := hPii_bound i w hw
          rw [show w i = s by simp [w]] at h1
          exact (le_div_iff₀ hs_pos).mpr (by simpa [g, w, mul_comm] using h1)
        have hzi_ball : z i ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz i
        have hderiv := disc_deriv_le_ten_thirds_of_one_sub_sq_inv hg_diff hg_bd hzi_ball
        have hc_eq : cPartial i (S.P i i i) z = deriv g (z i) :=
          cPartial_eq_deriv_update
            ((hS'.1.2.1.1 i i i).differentiableAt ((isOpen_polydisk 2).mem_nhds hz)) i
        rw [← hc_eq] at hderiv
        exact hderiv.trans (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos)
          (pow_le_pow_left₀ hden_pos.le (one_sub_pi_norm_sq_le_coord' i) 2))
      have hkik_bd : ∀ k : Fin 2, ‖S.P k i k z‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) := by
        intro k
        rw [le_div_iff₀ hden_pos, mul_comm]
        refine (mul_le_mul_of_nonneg_right (one_sub_pi_norm_sq_le_coord' i)
          (norm_nonneg _)).trans ?_
        fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one]
        · exact hPii_bound 0 z hz
        · exact hp_bd z hz
        · rw [hcan.2.1 z hz 0 1 0]; exact hq_bd z hz
        · exact hPii_bound 1 z hz
      have hq_sum_bd : ‖∑ k : Fin 2, S.P k i k z * S.P k i k z‖ ≤
          3 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
        have hterm : ∀ k : Fin 2,
            ‖S.P k i k z * S.P k i k z‖ ≤ (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := fun k ↦ by
          rw [norm_mul, ← sq]
          calc ‖S.P k i k z‖ ^ 2
              ≤ (Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (hkik_bd k) 2
            _ = (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
                rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        rw [Fin.sum_univ_two]
        calc ‖S.P 0 i 0 z * S.P 0 i 0 z + S.P 1 i 1 z * S.P 1 i 1 z‖
            ≤ ‖S.P 0 i 0 z * S.P 0 i 0 z‖ + ‖S.P 1 i 1 z * S.P 1 i 1 z‖ := norm_add_le _ _
          _ ≤ (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 + (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 :=
              add_le_add (hterm 0) (hterm 1)
          _ = 3 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by ring
      have hP0_simp : S.P0 i i z =
          -cPartial i (S.P i i i) z + ∑ k : Fin 2, S.P k i k z * S.P k i k z := by
        rw [hP0]; norm_num
      rw [hP0_simp]
      calc ‖-cPartial i (S.P i i i) z + ∑ k : Fin 2, S.P k i k z * S.P k i k z‖
          ≤ ‖cPartial i (S.P i i i) z‖ + ‖∑ k : Fin 2, S.P k i k z * S.P k i k z‖ := by
            simpa only [norm_neg] using norm_add_le (-cPartial i (S.P i i i) z) _
        _ ≤ (10 / 3) * (Real.sqrt (3 / 2) * α) / (1 - ‖z‖ ^ 2) ^ 2 +
              3 * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := add_le_add hd_bd hq_sum_bd
        _ = ((10 / 3) * Real.sqrt (3 / 2) * α + 3 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hP0_01 : ‖S.P0 0 1 z‖ ≤
        (2 * Real.sqrt (3 / 2) * α + (3 / 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
      have h01_ne : (0 : Fin 2) ≠ 1 := by decide
      have hP0 := SchwarzianPDE.P0_eq_of_ne_of_isCompletelyIntegrableCanonical (isOpen_polydisk 2)
        (convex_polydisk 2).isPreconnected hS'.1 hz h01_ne
      have hP100 : S.P 1 0 0 z = 0 := hS.P_eq_zero_of_ne hz (by decide) (by decide)
      have hs1 : ∑ k : Fin 2, S.P k 0 0 z * S.P 0 k 1 z = S.P 0 0 0 z * S.P 0 0 1 z := by
        rw [Fin.sum_univ_two, hP100, zero_mul, add_zero]
      have hs2 : ∑ k : Fin 2, S.P k 0 1 z * S.P 0 k 0 z =
          S.P 0 0 1 z * S.P 0 0 0 z + S.P 1 0 1 z * S.P 0 1 0 z := by
        rw [Fin.sum_univ_two]
      rw [hs1, hs2] at hP0
      have hP0' : S.P0 0 1 z =
          cPartial 1 (S.P 0 0 0) z - cPartial 0 (S.P 0 0 1) z - S.P 1 0 1 z * S.P 0 1 0 z := by
        rw [hP0]; ring
      have hz0_pos : 0 < 1 - ‖z 0‖ ^ 2 := lt_of_lt_of_le hden_pos (one_sub_pi_norm_sq_le_coord' 0)
      have hz1_pos : 0 < 1 - ‖z 1‖ ^ 2 := lt_of_lt_of_le hden_pos (one_sub_pi_norm_sq_le_coord' 1)
      have hd1 : ‖cPartial 1 (S.P 0 0 0) z‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2 := by
        let g : ℂ → ℂ := fun s ↦ S.P 0 0 0 (Function.update z 1 s)
        have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
          (hS'.1.2.1.1 0 0 0).comp (differentiable_update' z 1).differentiableOn
            fun _ hs ↦ update_mem_polydisk' hz 1 hs
        let C : ℝ := Real.sqrt (3 / 2) * α / (1 - ‖z 0‖ ^ 2)
        have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ C := by
          intro s hs
          let w : Fin 2 → ℂ := Function.update z 1 s
          have hw : w ∈ polydisk 2 := update_mem_polydisk' hz 1 hs
          have h1 := hPii_bound 0 w hw
          rw [show w 0 = z 0 by simp [w]] at h1
          exact (le_div_iff₀ hz0_pos).mpr (by simpa [g, w, mul_comm] using h1)
        have hz1_ball : z 1 ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz 1
        have hderiv := disc_deriv_le_of_norm_le hg_diff hg_bd hz1_ball
        have hc_eq : cPartial 1 (S.P 0 0 0) z = deriv g (z 1) :=
          cPartial_eq_deriv_update
            ((hS'.1.2.1.1 0 0 0).differentiableAt ((isOpen_polydisk 2).mem_nhds hz)) 1
        rw [← hc_eq] at hderiv
        calc ‖cPartial 1 (S.P 0 0 0) z‖
            ≤ Real.sqrt (3 / 2) * α / ((1 - ‖z 0‖ ^ 2) * (1 - ‖z 1‖ ^ 2)) := by
              simpa [C, div_div] using hderiv
          _ ≤ Real.sqrt (3 / 2) * α / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hden_pos)
                (mul_le_mul (one_sub_pi_norm_sq_le_coord' 0) (one_sub_pi_norm_sq_le_coord' 1)
                  hden_pos.le hz0_pos.le)
          _ = Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
      have hd2 : ‖cPartial 0 (S.P 0 0 1) z‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2 := by
        let g : ℂ → ℂ := fun s ↦ S.P 0 0 1 (Function.update z 0 s)
        have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
          (hS'.1.2.1.1 0 0 1).comp (differentiable_update' z 0).differentiableOn
            fun _ hs ↦ update_mem_polydisk' hz 0 hs
        let C : ℝ := Real.sqrt (3 / 2) * α / (1 - ‖z 1‖ ^ 2)
        have hg_bd : ∀ s ∈ Metric.ball (0 : ℂ) 1, ‖g s‖ ≤ C := by
          intro s hs
          let w : Fin 2 → ℂ := Function.update z 0 s
          have hw : w ∈ polydisk 2 := update_mem_polydisk' hz 0 hs
          have h1 := hq_bd w hw
          rw [show w 1 = z 1 by simp [w]] at h1
          exact (le_div_iff₀ hz1_pos).mpr (by simpa [g, w, mul_comm] using h1)
        have hz0_ball : z 0 ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [mem_ball_zero_iff] using mem_polydisk_iff.mp hz 0
        have hderiv := disc_deriv_le_of_norm_le hg_diff hg_bd hz0_ball
        have hc_eq : cPartial 0 (S.P 0 0 1) z = deriv g (z 0) :=
          cPartial_eq_deriv_update
            ((hS'.1.2.1.1 0 0 1).differentiableAt ((isOpen_polydisk 2).mem_nhds hz)) 0
        rw [← hc_eq] at hderiv
        calc ‖cPartial 0 (S.P 0 0 1) z‖
            ≤ Real.sqrt (3 / 2) * α / ((1 - ‖z 1‖ ^ 2) * (1 - ‖z 0‖ ^ 2)) := by
              simpa [C, div_div] using hderiv
          _ ≤ Real.sqrt (3 / 2) * α / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hden_pos hden_pos)
                (mul_le_mul (one_sub_pi_norm_sq_le_coord' 1) (one_sub_pi_norm_sq_le_coord' 0)
                  hden_pos.le hz1_pos.le)
          _ = Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2 := by ring
      have hprod : ‖S.P 1 0 1 z * S.P 0 1 0 z‖ ≤ (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
        rw [norm_mul, hcan.2.1 z hz 0 1 0]
        have hp' : ‖S.P 1 0 1 z‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) := by
          rw [le_div_iff₀ hden_pos, mul_comm]
          exact (mul_le_mul_of_nonneg_right (one_sub_pi_norm_sq_le_coord' 0)
            (norm_nonneg _)).trans (hp_bd z hz)
        have hq' : ‖S.P 0 0 1 z‖ ≤ Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) := by
          rw [le_div_iff₀ hden_pos, mul_comm]
          exact (mul_le_mul_of_nonneg_right (one_sub_pi_norm_sq_le_coord' 1)
            (norm_nonneg _)).trans (hq_bd z hz)
        calc ‖S.P 1 0 1 z‖ * ‖S.P 0 0 1 z‖
            ≤ (Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2)) *
                (Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2)) :=
              mul_le_mul hp' hq' (norm_nonneg _) (by positivity)
          _ = (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by
              rw [← sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hP0']
      calc ‖cPartial 1 (S.P 0 0 0) z - cPartial 0 (S.P 0 0 1) z - S.P 1 0 1 z * S.P 0 1 0 z‖
          ≤ (‖cPartial 1 (S.P 0 0 0) z‖ + ‖cPartial 0 (S.P 0 0 1) z‖) +
              ‖S.P 1 0 1 z * S.P 0 1 0 z‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ (Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2 +
              Real.sqrt (3 / 2) * α / (1 - ‖z‖ ^ 2) ^ 2) +
              (3 / 2) * α ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := add_le_add (add_le_add hd1 hd2) hprod
        _ = (2 * Real.sqrt (3 / 2) * α + (3 / 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hcoord : ∀ j : Fin 2, ‖pdeSliceVec S ζ z j‖ ≤
        ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
      intro j
      rw [pdeSliceVec_apply, Fin.sum_univ_two]
      have h0_bd : ‖ζ 0 * S.P0 0 j z‖ ≤ ‖S.P0 0 j z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm ζ 0).trans hζ)
      have h1_bd : ‖ζ 1 * S.P0 1 j z‖ ≤ ‖S.P0 1 j z‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm ζ 1).trans hζ)
      have htri : ‖ζ 0 * S.P0 0 j z + ζ 1 * S.P0 1 j z‖ ≤ ‖S.P0 0 j z‖ + ‖S.P0 1 j z‖ :=
        (norm_add_le _ _).trans (add_le_add h0_bd h1_bd)
      refine htri.trans ?_
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
      · rw [hcan.2.2 z hz 1 0]
        calc ‖S.P0 0 0 z‖ + ‖S.P0 0 1 z‖
            ≤ ((10 / 3) * Real.sqrt (3 / 2) * α + 3 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 +
                (2 * Real.sqrt (3 / 2) * α + (3 / 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
              add_le_add (hP0_diag 0) hP0_01
          _ = ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by ring
      · calc ‖S.P0 0 1 z‖ + ‖S.P0 1 1 z‖
            ≤ (2 * Real.sqrt (3 / 2) * α + (3 / 2) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 +
                ((10 / 3) * Real.sqrt (3 / 2) * α + 3 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
              add_le_add hP0_01 (hP0_diag 1)
          _ = ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by ring
    have hpi : ‖pdeSliceVec S ζ z‖ ≤
        ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    calc Real.sqrt 2 * (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z)
        ≤ Real.sqrt 2 * (1 - ‖z‖ ^ 2) ^ 2 * (Real.sqrt 2 * ‖pdeSliceVec S ζ z‖) :=
          mul_le_mul_of_nonneg_left
            (by simpa using euclidNorm_le_sqrt_mul_norm (pdeSliceVec S ζ z)) (by positivity)
      _ ≤ Real.sqrt 2 * (1 - ‖z‖ ^ 2) ^ 2 *
            (Real.sqrt 2 *
              (((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpi (Real.sqrt_nonneg _))
            (by positivity)
      _ = b₀ := by
          dsimp only [b₀]
          have hmul : Real.sqrt 2 * (1 - ‖z‖ ^ 2) ^ 2 *
              (Real.sqrt 2 *
                (((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2)) =
              (Real.sqrt 2 * Real.sqrt 2) *
                ((16 / 3) * Real.sqrt (3 / 2) * α + 4.5 * α ^ 2) := by
            field_simp [hden_pos.ne']
          rw [hmul, hsq2]

/-- **Small-norm PDE slice bounds for `2 ≤ n` and `n √n α ≤ 1 / 6.1`**: there exist nonnegative
constants `a₀, b₀` satisfying `a₀ + b₀ ≤ 1` such that
`(1 - ‖z‖^2) |(pdeSliceMat S ζ z)ᵀ v| ≤ a₀ |v|` and
`√n * (1 - ‖z‖^2)^2 |pdeSliceVec S ζ z| ≤ b₀` across `polydisk n`. -/
theorem pde_slice_bounds_small {n : ℕ} (hn : 2 ≤ n) {S : SchwarzianPDE n} {α : ℝ}
    (hS : polydiskPDEBounded S α) (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1) :
    ∃ a₀ b₀ : ℝ, 0 ≤ a₀ ∧ 0 ≤ b₀ ∧ a₀ + b₀ ≤ 1 ∧
      (∀ z ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ ≤ 1 → ∀ v : Fin n → ℂ,
        (1 - ‖z‖ ^ 2) * euclidNorm ((pdeSliceMat S ζ z)ᵀ *ᵥ v) ≤ a₀ * euclidNorm v) ∧
      (∀ z ∈ polydisk n, ∀ ζ : Fin n → ℂ, ‖ζ‖ ≤ 1 →
        Real.sqrt n * (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ b₀) := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · exact pde_slice_bounds_two hS (by simpa using hsmall)
  · exact pde_slice_bounds_ge_three hn3 hS hsmall

end Papers.arxiv_2208_06934

end
