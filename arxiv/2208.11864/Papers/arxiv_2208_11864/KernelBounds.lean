/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Navas, Ebner Pineda, Wilfredo O.
   Urbina, "Boundedness of the Gaussian Riesz Potentials on Gaussian variable Lebesgue spaces",
   arXiv:2208.11864, https://arxiv.org/abs/2208.11864. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11864.GammaIntegrals

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Local and Global ($b \le 0$) Kernel Estimates for Gaussian Riesz Potentials

Formalizes the local hyperbolic-ball kernel bounds and the global nonpositive-inner-product
($b = 2\langle x, y\rangle \le 0$) kernel and modular estimates from Section 2 of Navas,
Pineda, and Urbina (`arXiv:2208.11864`):

- **Local hyperbolic-ball geometry** (`\label{ineqlocpart}`, lines 370–375):
  `norm_mul_norm_sub_le_of_mem_hyperbolicBall` and `local_hyperbolic_norm_sq_lower_bound`,
  proving $\|y - \sqrt{1 - u}\,x\|^2 \ge \|y - x\|^2 - 2 d u$ for $y \in B_h(x)$ and
  $u \in [0, 1]$.
- **Local kernel integrand bounds** (lines 382–476):
  `local_integrand_I_bound`, `local_integrand_II_bound`, and `local_integrand_III_bound`.
- **Global negative-inner-product ($b \le 0$) kernel bounds** (lines 623–782):
  `global_neg_inner_a_ge_half_dim`, `global_neg_inner_norm_sq_ge`,
  `global_neg_inner_I_integrand_bound`, and `global_neg_inner_II_integrand_bound`.
- **Global negative-inner-product ($b \le 0$) modular estimate** (lines 783–807):
  `global_neg_inner_modular_bound`.

## Main declarations

- `Papers.«arxiv-2208.11864».norm_mul_norm_sub_le_of_mem_hyperbolicBall`,
  `Papers.«arxiv-2208.11864».local_hyperbolic_norm_sq_lower_bound`.
- `Papers.«arxiv-2208.11864».local_integrand_I_bound`,
  `Papers.«arxiv-2208.11864».local_integrand_II_bound`,
  `Papers.«arxiv-2208.11864».local_integrand_III_bound`.
- `Papers.«arxiv-2208.11864».global_neg_inner_a_ge_half_dim`,
  `Papers.«arxiv-2208.11864».global_neg_inner_norm_sq_ge`,
  `Papers.«arxiv-2208.11864».global_neg_inner_I_integrand_bound`,
  `Papers.«arxiv-2208.11864».global_neg_inner_II_integrand_bound`.
- `Papers.«arxiv-2208.11864».global_neg_inner_modular_bound`.

## Source correspondence

- `main.tex`:
  - `\label{ineqlocpart}` (lines 370–375): `norm_mul_norm_sub_le_of_mem_hyperbolicBall`,
    `local_hyperbolic_norm_sq_lower_bound`.
  - Lines 382–476 (local $I, II, III$ bounds): `local_integrand_I_bound`,
    `local_integrand_II_bound`, `local_integrand_III_bound`.
  - Lines 623–782 (global $b \le 0$ kernel bounds): `global_neg_inner_a_ge_half_dim`,
    `global_neg_inner_norm_sq_ge`, `global_neg_inner_I_integrand_bound`,
    `global_neg_inner_II_integrand_bound`.
  - Lines 783–807 (global $b \le 0$ modular estimate): `global_neg_inner_modular_bound`.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Local hyperbolic-ball geometry and integrand bounds -/

section LocalKernelBounds

variable {d : ℕ}

/-- On the hyperbolic ball $y \in B_h(x)$, we have $\|x\| \|x - y\| \le d$ (line 371). -/
theorem norm_mul_norm_sub_le_of_mem_hyperbolicBall {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ hyperbolicBall d x) :
    ‖x‖ * ‖x - y‖ ≤ (d : ℝ) := by
  rw [hyperbolicBall_def, Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  by_cases hx0 : x = 0
  · subst hx0; simp
  · rw [hyperbolicRadius_of_ne_zero hx0] at hy
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle : ‖x - y‖ ≤ (d : ℝ) * (1 / ‖x‖) :=
      hy.le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg d))
    calc ‖x‖ * ‖x - y‖ ≤ ‖x‖ * ((d : ℝ) * (1 / ‖x‖)) :=
          mul_le_mul_of_nonneg_left hle hx_pos.le
      _ = (d : ℝ) := by field_simp [hx_pos.ne']

/-- **Local hyperbolic-ball quadratic lower bound** (`\label{ineqlocpart}`, lines 372–375):
for $y \in B_h(x)$ and $u \in [0, 1]$,
$\|y - \sqrt{1 - u}\,x\|^2 \ge \|y - x\|^2 - 2 d u$. -/
theorem local_hyperbolic_norm_sq_lower_bound {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ hyperbolicBall d x) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖y - x‖ ^ 2 - 2 * (d : ℝ) * u ≤ ‖y - Real.sqrt (1 - u) • x‖ ^ 2 := by
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hsqrt_le1 : Real.sqrt (1 - u) ≤ 1 := by
    rw [Real.sqrt_le_left zero_le_one]; linarith
  have hcoeff_nn : 0 ≤ 1 - Real.sqrt (1 - u) := by linarith
  have hcoeff_le_u : 1 - Real.sqrt (1 - u) ≤ u := by
    have hsq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u_nn
    have hge1 : 1 ≤ 1 + Real.sqrt (1 - u) := by linarith [Real.sqrt_nonneg (1 - u)]
    nlinarith
  have htri : ‖y - x‖ - (1 - Real.sqrt (1 - u)) * ‖x‖ ≤ ‖y - Real.sqrt (1 - u) • x‖ := by
    have h1 := norm_le_norm_add_norm_sub' (y - x) (y - Real.sqrt (1 - u) • x)
    have h2 : (y - x) - (y - Real.sqrt (1 - u) • x) = -(1 - Real.sqrt (1 - u)) • x := by
      rw [neg_smul, sub_smul, one_smul]; abel
    rw [h2, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hcoeff_nn] at h1
    linarith
  have hsq_lower : ‖y - x‖ ^ 2 - 2 * (1 - Real.sqrt (1 - u)) * (‖x‖ * ‖y - x‖) ≤
      ‖y - Real.sqrt (1 - u) • x‖ ^ 2 := by
    by_cases hnonneg : 0 ≤ ‖y - x‖ - (1 - Real.sqrt (1 - u)) * ‖x‖
    · have hpow := pow_le_pow_left₀ hnonneg htri 2
      have hsq_nn : 0 ≤ ((1 - Real.sqrt (1 - u)) * ‖x‖) ^ 2 := sq_nonneg _
      nlinarith
    · push Not at hnonneg
      have hsq_rhs : 0 ≤ ‖y - Real.sqrt (1 - u) • x‖ ^ 2 := sq_nonneg _
      nlinarith [norm_nonneg (y - x)]
  have hprod_le : ‖x‖ * ‖y - x‖ ≤ (d : ℝ) := by
    rw [norm_sub_rev]
    exact norm_mul_norm_sub_le_of_mem_hyperbolicBall hy
  nlinarith

/-- **Local integrand bound for term $I$** (lines 382–398):
for $d \ge 1$, $\beta > 0$, $y \in B_h(x)$, $x \ne y$, and $u \in (0, 1)$, there exists a
constant $C > 0$ (depending only on $d$) such that the integrand of $I$ is bounded by
$C \frac{\|x\|}{\|x - y\|^{d - 1}} \frac{(-\log\sqrt{1 - u})^{\beta/2}}{u\sqrt{1 - u}}$. -/
theorem local_integrand_I_bound [NeZero d] {β : ℝ} (_hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)), y ∈ hyperbolicBall d x → x ≠ y →
      ∀ u : ℝ, 0 < u → u < 1 →
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u)) ≤
        C * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u))) := by
  obtain ⟨C₁, hC₁, hdecay₁⟩ := exp_rpow_mul_exp_neg_sq_le (α := 1) (c := 1 / 2)
    zero_le_one (by norm_num)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  obtain ⟨C₂, hC₂, hdecay₂⟩ := exp_rpow_mul_exp_neg_sq_le (α := (d : ℝ) - 1) (c := 1 / 2)
    (sub_nonneg.mpr hd_ge1) (by norm_num)
  let C : ℝ := Real.exp (d : ℝ) * C₁ * C₂
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x y hy hxy u hu0 hu1 ↦ ?_⟩
  have h1u_pos : 0 < 1 - u := by linarith
  have hsqrt_u : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hsqrt_1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u_pos
  have hsqrt_lt1 : Real.sqrt (1 - u) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hL_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) := by
    refine Real.rpow_nonneg ?_ _
    linarith [Real.log_neg hsqrt_1u hsqrt_lt1]
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hloc := local_hyperbolic_norm_sq_lower_bound hy hu0.le hu1.le
  have hexp_half : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) ≤
      Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
    have harg : -‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u) ≤
        (d : ℝ) + -‖x - y‖ ^ 2 / (2 * u) := by
      rw [norm_sub_rev x y]
      rw [div_le_iff₀ (by positivity)]
      have hmul : (d : ℝ) + -‖y - x‖ ^ 2 / (2 * u) =
          (2 * (d : ℝ) * u - ‖y - x‖ ^ 2) / (2 * u) := by
        field_simp [hu0.ne']
        ring
      rw [hmul, div_mul_cancel₀ _ (by positivity)]
      linarith
    calc Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))
        ≤ Real.exp ((d : ℝ) + -‖x - y‖ ^ 2 / (2 * u)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := Real.exp_add _ _
  have hstep1 : (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) ≤ C₁ := by
    have h1 := hdecay₁ (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) (by positivity)
    have hsq : (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) ^ 2 =
        ‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u := by
      rw [div_pow, Real.sq_sqrt hu0.le]
    rw [Real.rpow_one, hsq] at h1
    have harg2 : -(1 / 2 : ℝ) * (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) =
        -‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u) := by ring
    rwa [harg2] at h1
  have hstep2 : (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * u)) ≤ C₂ := by
    have h2 := hdecay₂ (‖x - y‖ / Real.sqrt u) (by positivity)
    have hsq : (‖x - y‖ / Real.sqrt u) ^ 2 = ‖x - y‖ ^ 2 / u := by
      rw [div_pow, Real.sq_sqrt hu0.le]
    rw [hsq] at h2
    have harg2 : -(1 / 2 : ℝ) * (‖x - y‖ ^ 2 / u) = -‖x - y‖ ^ 2 / (2 * u) := by ring
    rwa [harg2] at h2
  have hexp_split : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) =
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hupow : u ^ ((d : ℝ) / 2 + 1) =
      u ^ (((d : ℝ) - 1) / 2) * (Real.sqrt u * u) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hu0.ne', ← Real.rpow_add hu0]
    congr 1; ring
  have hnum_rpow : (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) =
      ‖x - y‖ ^ ((d : ℝ) - 1) / u ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.div_rpow hxy_pos.le hsqrt_u.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hu0.le]
    congr 2; ring
  have hprod_bound :
      (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) ≤
      C₁ * (Real.exp (d : ℝ) * C₂) := by
    have hA : 0 ≤ (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) := by positivity
    have hB : 0 ≤ Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) := by positivity
    have hB_le : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) ≤ Real.exp (d : ℝ) * C₂ := by
      calc Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
              (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1)
          ≤ (Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u))) *
              (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) :=
            mul_le_mul_of_nonneg_right hexp_half (Real.rpow_nonneg (by positivity) _)
        _ = Real.exp (d : ℝ) * ((‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1) *
              Real.exp (-‖x - y‖ ^ 2 / (2 * u))) := by ring
        _ ≤ Real.exp (d : ℝ) * C₂ :=
            mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
    calc (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
            Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
            Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
            (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1)
        = ((‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
            Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))) *
            (Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
            (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1)) := by ring
      _ ≤ C₁ * (Real.exp (d : ℝ) * C₂) := mul_le_mul hstep1 hB_le hB hC₁.le
  have hpos_scale : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
      (‖x‖ / (‖x - y‖ ^ ((d : ℝ) - 1) * (u * Real.sqrt (1 - u)))) := by
    have : 0 < ‖x - y‖ ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hxy_pos _
    positivity
  have hlhs_eq :
      ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
        (‖y - Real.sqrt (1 - u) • x‖ * ‖x‖ / Real.sqrt (1 - u)) =
      ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
        (‖x‖ / (‖x - y‖ ^ ((d : ℝ) - 1) * (u * Real.sqrt (1 - u))))) *
      ((‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
        (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1)) := by
    rw [hexp_split, hupow, hnum_rpow]
    have h1 : 0 < ‖x - y‖ ^ ((d : ℝ) - 1) := Real.rpow_pos_of_pos hxy_pos _
    have h2 : 0 < u ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hu0 _
    field_simp [h1.ne', h2.ne', hu0.ne', hsqrt_u.ne', hsqrt_1u.ne']
  rw [hlhs_eq]
  calc ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (‖x‖ / (‖x - y‖ ^ ((d : ℝ) - 1) * (u * Real.sqrt (1 - u))))) *
        ((‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
          (‖x - y‖ / Real.sqrt u) ^ ((d : ℝ) - 1))
      ≤ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) *
          (‖x‖ / (‖x - y‖ ^ ((d : ℝ) - 1) * (u * Real.sqrt (1 - u))))) *
        (C₁ * (Real.exp (d : ℝ) * C₂)) :=
        mul_le_mul_of_nonneg_left hprod_bound hpos_scale
    _ = C * (‖x‖ / ‖x - y‖ ^ ((d : ℝ) - 1)) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / (u * Real.sqrt (1 - u))) := by
        dsimp [C]; ring

/-- **Local integrand bound for term $II$** (lines 417–424):
for $d \ge 1$, $\beta > 0$, $y \in B_h(x)$, and $u \in (0, 1)$, there exists a constant $C > 0$
(depending only on $d$) such that the integrand of $II$ is bounded by
$C \frac{(-\log\sqrt{1 - u})^{\beta/2}}{u^{d/2 + 1}} e^{-\|x - y\|^2 / (2u)}$. -/
theorem local_integrand_II_bound {β : ℝ} (_hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)), y ∈ hyperbolicBall d x →
      ∀ u : ℝ, 0 < u → u < 1 →
        ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) ≤
        C * ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
  obtain ⟨C₁, hC₁, hdecay₁⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2) (c := 1 / 2)
    (by norm_num) (by norm_num)
  let C : ℝ := (1 / 2) * C₁ * Real.exp (d : ℝ)
  refine ⟨C, by positivity, fun x y hy u hu0 hu1 ↦ ?_⟩
  have h1u_pos : 0 < 1 - u := by linarith
  have hsqrt_1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u_pos
  have hsqrt_lt1 : Real.sqrt (1 - u) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hL_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) :=
    Real.rpow_nonneg (by linarith [Real.log_neg hsqrt_1u hsqrt_lt1]) _
  have hloc := local_hyperbolic_norm_sq_lower_bound hy hu0.le hu1.le
  have hexp_half : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) ≤
      Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
    have harg : -‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u) ≤
        (d : ℝ) + -‖x - y‖ ^ 2 / (2 * u) := by
      rw [norm_sub_rev x y, div_le_iff₀ (by positivity)]
      have hmul : (d : ℝ) + -‖y - x‖ ^ 2 / (2 * u) =
          (2 * (d : ℝ) * u - ‖y - x‖ ^ 2) / (2 * u) := by
        field_simp [hu0.ne']; ring
      rw [hmul, div_mul_cancel₀ _ (by positivity)]
      linarith
    calc Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))
        ≤ Real.exp ((d : ℝ) + -‖x - y‖ ^ 2 / (2 * u)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := Real.exp_add _ _
  have hstep1 : (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) ≤ C₁ := by
    have h1 := hdecay₁ (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) (by positivity)
    have hsq : (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) ^ 2 =
        ‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u := by
      rw [div_pow, Real.sq_sqrt hu0.le]
    have hrpow2 : (‖y - Real.sqrt (1 - u) • x‖ / Real.sqrt u) ^ (2 : ℝ) =
        ‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u := by
      rw [Real.rpow_two, hsq]
    rw [hrpow2, hsq] at h1
    have harg2 : -(1 / 2 : ℝ) * (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) =
        -‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u) := by ring
    rwa [harg2] at h1
  have hexp_split : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) =
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hscale_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1) :=
    div_nonneg hL_nn (Real.rpow_nonneg hu0.le _)
  calc ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
          (‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))
      = ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          ((1 / 2) *
            ((‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) *
              Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))) *
            Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / (2 * u))) := by
          rw [hexp_split]; ring
    _ ≤ ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          ((1 / 2) * C₁ * (Real.exp (d : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hscale_nn
          exact mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) hexp_half
            (Real.exp_pos _).le (by positivity)
    _ = C * ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
          dsimp [C]; ring

/-- **Local integrand bound for term $III$** (lines 464–467):
for $d \ge 1$, $\beta > 0$, $y \in B_h(x)$, and $u \in (0, 1)$, the integrand of $III$ is
bounded by $\frac{d}{2} e^{2 d} \frac{(-\log\sqrt{1 - u})^{\beta/2}}{u^{d/2 + 1}}
e^{-\|x - y\|^2 / (2u)}$. -/
theorem local_integrand_III_bound {β : ℝ} (_hβ : 0 < β)
    {x y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ hyperbolicBall d x)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
      Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u)) ≤
    ((d : ℝ) / 2 * Real.exp (2 * (d : ℝ))) *
      ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
      Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hsqrt_1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u_pos
  have hsqrt_lt1 : Real.sqrt (1 - u) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hL_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) :=
    Real.rpow_nonneg (by linarith [Real.log_neg hsqrt_1u hsqrt_lt1]) _
  have hloc := local_hyperbolic_norm_sq_lower_bound hy hu0.le hu1.le
  have hexp_le : Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) ≤
      Real.exp (2 * (d : ℝ)) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by
    have harg : -‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u ≤
        2 * (d : ℝ) + -‖x - y‖ ^ 2 / (2 * u) := by
      rw [norm_sub_rev x y, div_le_iff₀ hu0]
      have hmul : (2 * (d : ℝ) + -‖y - x‖ ^ 2 / (2 * u)) * u =
          2 * (d : ℝ) * u - ‖y - x‖ ^ 2 / 2 := by
        field_simp [hu0.ne']; ring
      rw [hmul]
      have hsq_nn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
      linarith
    calc Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u)
        ≤ Real.exp (2 * (d : ℝ) + -‖x - y‖ ^ 2 / (2 * u)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (2 * (d : ℝ)) * Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := Real.exp_add _ _
  have hupow : u ^ ((d : ℝ) / 2 + 1) = u ^ ((d : ℝ) / 2) * u := Real.rpow_add_one hu0.ne' _
  have hscale_nn : 0 ≤ (-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1) :=
    div_nonneg hL_nn (Real.rpow_nonneg hu0.le _)
  calc ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) * ((d : ℝ) / (2 * u))
      = ((d : ℝ) / 2) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖y - Real.sqrt (1 - u) • x‖ ^ 2 / u) := by
          rw [hupow]
          have h1 : 0 < u ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hu0 _
          field_simp [h1.ne', hu0.ne']
    _ ≤ ((d : ℝ) / 2) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          (Real.exp (2 * (d : ℝ)) * Real.exp (-‖x - y‖ ^ 2 / (2 * u))) := by
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = ((d : ℝ) / 2 * Real.exp (2 * (d : ℝ))) *
          ((-Real.log (Real.sqrt (1 - u))) ^ (β / 2) / u ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * u)) := by ring

end LocalKernelBounds

/-! ### Global nonpositive-inner-product ($b = 2\langle x, y\rangle \le 0$) estimates -/

section GlobalNegativeInner

variable {d : ℕ}

/-- **Lower bound on $a(x, y) = \|x\|^2 + \|y\|^2$ outside $B_h(x)$ when
$\langle x, y\rangle \le 0$** (lines 705 and 756 of `main.tex`): for $d \ge 1$, if $y \notin B_h(x)$
and $\langle x, y\rangle \le 0$, then $\frac{d}{2} \le \|x\|^2 + \|y\|^2$. -/
theorem global_neg_inner_a_ge_half_dim [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∉ hyperbolicBall d x) (_hinner : inner ℝ x y ≤ 0) :
    (d : ℝ) / 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [hyperbolicBall_def, Metric.mem_ball, dist_comm, dist_eq_norm] at hy
  push Not at hy
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  by_cases hx0 : x = 0
  · subst hx0
    simp only [hyperbolicRadius_zero, mul_one, zero_sub, norm_neg] at hy
    have hdsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hpow : (d : ℝ) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    linarith
  · rw [hyperbolicRadius_of_ne_zero hx0] at hy
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    have hamgm : 2 * (‖x‖ * ‖y‖) ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    by_cases hx1 : ‖x‖ ≤ 1
    · have hmin : min (1 : ℝ) (1 / ‖x‖) = 1 :=
        min_eq_left ((one_le_div hx_pos).mpr hx1)
      rw [hmin, mul_one] at hy
      have hdsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hpow : (d : ℝ) ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hy.trans htri) 2
      linarith [show (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) by linarith]
    · push Not at hx1
      have hmin : min (1 : ℝ) (1 / ‖x‖) = 1 / ‖x‖ :=
        min_eq_right ((div_le_one hx_pos).mpr hx1.le)
      rw [hmin] at hy
      have hmul : (d : ℝ) ≤ ‖x‖ * ‖x - y‖ := by
        have h1 := mul_le_mul_of_nonneg_left hy hx_pos.le
        have h2 : ‖x‖ * ((d : ℝ) * (1 / ‖x‖)) = (d : ℝ) := by field_simp [hx_pos.ne']
        linarith
      have hmul2 : ‖x‖ * ‖x - y‖ ≤ ‖x‖ ^ 2 + ‖x‖ * ‖y‖ := by nlinarith
      have hsq_nn : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
      have hsqy_nn : 0 ≤ ‖y‖ ^ 2 := sq_nonneg _
      linarith

/-- **Quadratic lower bound when $\langle x, y\rangle \le 0$**:
for $u \in [0, 1]$ and $\langle x, y\rangle \le 0$,
$\|y\|^2 + (1 - u)\|x\|^2 \le \|y - \sqrt{1 - u}\,x\|^2$. -/
theorem global_neg_inner_norm_sq_ge {x y : EuclideanSpace ℝ (Fin d)}
    (hinner : inner ℝ x y ≤ 0) {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖y‖ ^ 2 + (1 - u) * ‖x‖ ^ 2 ≤ ‖y - Real.sqrt (1 - u) • x‖ ^ 2 := by
  have h1u_nn : 0 ≤ 1 - u := by linarith
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - u) := Real.sqrt_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hsqrt_nn, inner_smul_right,
    real_inner_comm]
  have hsq : (Real.sqrt (1 - u) * ‖x‖) ^ 2 = (1 - u) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1u_nn]
  rw [hsq]
  nlinarith

/-- **Global nonpositive-inner-product integrand bound for term $I$** (lines 626–634):
for $\langle x, y\rangle \le 0$, $0 < \epsilon < 1$, and $t \in (0, 1)$,
$\frac{(-\log\sqrt{1 - t})^{\beta/2}}{t^{d/2}} e^{-u(t)}
\frac{\|y - \sqrt{1 - t}\,x\| \|x\|}{t \sqrt{1 - t}} \le
C_\epsilon \|x\| e^{(1 - \epsilon)\|x\|^2}
\frac{(-\log\sqrt{1 - t})^{\beta/2}}{t^{(d + 1)/2} \sqrt{1 - t}}
e^{-(1 - \epsilon)(\|x\|^2 + \|y\|^2)/t}$. -/
theorem global_neg_inner_I_integrand_bound {β ε : ℝ} (_hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)), inner ℝ x y ≤ 0 →
      ∀ t : ℝ, 0 < t → t < 1 →
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t))) ≤
        C * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
            (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by
  obtain ⟨C, hC, hdecay⟩ := exp_rpow_mul_exp_neg_sq_le (α := 1) (c := ε) zero_le_one hε0
  refine ⟨C, hC, fun x y hinner t ht0 ht1 ↦ ?_⟩
  have h1t_pos : 0 < 1 - t := by linarith
  have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsqrt_1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t_pos
  have hsqrt_lt1 : Real.sqrt (1 - t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hL_nn : 0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) :=
    Real.rpow_nonneg (by linarith [Real.log_neg hsqrt_1t hsqrt_lt1]) _
  have hstep1 : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) *
      Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) ≤ C := by
    have h1 := hdecay (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) (by positivity)
    have hsq : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) ^ 2 =
        ‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t := by
      rw [div_pow, Real.sq_sqrt ht0.le]
    rwa [Real.rpow_one, hsq] at h1
  have hnorm_ge := global_neg_inner_norm_sq_ge hinner ht0.le ht1.le
  have hexp_rem : Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) ≤
      Real.exp ((1 - ε) * ‖x‖ ^ 2) * Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have harg : -(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) ≤
        (1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t := by
      rw [← mul_div_assoc, div_le_iff₀ ht0]
      have hmul2 : ((1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) * t =
          -(1 - ε) * (‖y‖ ^ 2 + (1 - t) * ‖x‖ ^ 2) := by
        field_simp [ht0.ne']; ring
      rw [hmul2]
      nlinarith
    calc Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))
        ≤ Real.exp ((1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp ((1 - ε) * ‖x‖ ^ 2) * Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) :=
          Real.exp_add _ _
  have hexp_split : Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) =
      Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) *
      Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht_pow : t ^ (((d : ℝ) + 1) / 2) = t ^ ((d : ℝ) / 2) * Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht0]; congr 1; ring
  have hscale_nn : 0 ≤ ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
      (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) := by
    have h1 : 0 < t ^ (((d : ℝ) + 1) / 2) := Real.rpow_pos_of_pos ht0 _
    positivity
  calc ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
          (‖y - Real.sqrt (1 - t) • x‖ * ‖x‖ / (t * Real.sqrt (1 - t)))
      = ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
          (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
        (((‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) *
            Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))) *
          Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))) := by
        rw [hexp_split, ht_pow]
        have h1 : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
        field_simp [h1.ne', ht0.ne', hsqrt_t.ne', hsqrt_1t.ne']
        rw [Real.sq_sqrt ht0.le]; ring
    _ ≤ ‖x‖ * ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
          (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
        (C * (Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t))) := by
        refine mul_le_mul_of_nonneg_left ?_ hscale_nn
        exact mul_le_mul hstep1 hexp_rem (Real.exp_pos _).le hC.le
    _ = C * ‖x‖ * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) /
            (t ^ (((d : ℝ) + 1) / 2) * Real.sqrt (1 - t))) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by ring

/-- **Global nonpositive-inner-product integrand bound for term $II$** (lines 674–684):
for $\langle x, y\rangle \le 0$, $0 < \epsilon < 1$, and $t \in (0, 1)$,
$\frac{(-\log\sqrt{1 - t})^{\beta/2}}{t^{d/2}} e^{-u(t)}
\frac{\|y - \sqrt{1 - t}\,x\|^2}{2 t^2} \le
C_\epsilon e^{(1 - \epsilon)\|x\|^2}
\frac{(-\log\sqrt{1 - t})^{\beta/2}}{t^{d/2 + 1}}
e^{-(1 - \epsilon)(\|x\|^2 + \|y\|^2)/t}$. -/
theorem global_neg_inner_II_integrand_bound {β ε : ℝ} (_hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)), inner ℝ x y ≤ 0 →
      ∀ t : ℝ, 0 < t → t < 1 →
        ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
          (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2)) ≤
        C * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := exp_rpow_mul_exp_neg_sq_le (α := 2) (c := ε) (by norm_num) hε0
  refine ⟨(1 / 2) * C₁, by positivity, fun x y hinner t ht0 ht1 ↦ ?_⟩
  have h1t_pos : 0 < 1 - t := by linarith
  have hsqrt_t : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hsqrt_1t : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t_pos
  have hsqrt_lt1 : Real.sqrt (1 - t) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one]; linarith
  have hL_nn : 0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) :=
    Real.rpow_nonneg (by linarith [Real.log_neg hsqrt_1t hsqrt_lt1]) _
  have hstep1 : (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
      Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) ≤ C₁ := by
    have h1 := hdecay (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) (by positivity)
    have hsq : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) ^ 2 =
        ‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t := by
      rw [div_pow, Real.sq_sqrt ht0.le]
    have hrpow2 : (‖y - Real.sqrt (1 - t) • x‖ / Real.sqrt t) ^ (2 : ℝ) =
        ‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t := by
      rw [Real.rpow_two, hsq]
    rwa [hrpow2, hsq] at h1
  have hnorm_ge := global_neg_inner_norm_sq_ge hinner ht0.le ht1.le
  have hexp_rem : Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) ≤
      Real.exp ((1 - ε) * ‖x‖ ^ 2) * Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by
    have h1e : 0 < 1 - ε := sub_pos.mpr hε1
    have harg : -(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) ≤
        (1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t := by
      rw [← mul_div_assoc, div_le_iff₀ ht0]
      have hmul2 : ((1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) * t =
          -(1 - ε) * (‖y‖ ^ 2 + (1 - t) * ‖x‖ ^ 2) := by
        field_simp [ht0.ne']; ring
      rw [hmul2]
      nlinarith
    calc Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))
        ≤ Real.exp ((1 - ε) * ‖x‖ ^ 2 + -(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) :=
          Real.exp_le_exp.mpr harg
      _ = Real.exp ((1 - ε) * ‖x‖ ^ 2) * Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) :=
          Real.exp_add _ _
  have hexp_split : Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) =
      Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) *
      Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have ht_pow : t ^ ((d : ℝ) / 2 + 1) = t ^ ((d : ℝ) / 2) * t := Real.rpow_add_one ht0.ne' _
  have hscale_nn : 0 ≤ (-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1) :=
    div_nonneg hL_nn (Real.rpow_nonneg ht0.le _)
  calc ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2)) *
          Real.exp (-‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
          (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / (2 * t ^ 2))
      = ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
        ((1 / 2) *
          ((‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t) *
            Real.exp (-ε * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))) *
          Real.exp (-(1 - ε) * (‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t))) := by
        rw [hexp_split, ht_pow]
        have h1 : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
        field_simp [h1.ne', ht0.ne']
    _ ≤ ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
        ((1 / 2) * C₁ * (Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t))) := by
        refine mul_le_mul_of_nonneg_left ?_ hscale_nn
        exact mul_le_mul (mul_le_mul_of_nonneg_left hstep1 (by norm_num)) hexp_rem
          (Real.exp_pos _).le (by positivity)
    _ = ((1 / 2) * C₁) * Real.exp ((1 - ε) * ‖x‖ ^ 2) *
          ((-Real.log (Real.sqrt (1 - t))) ^ (β / 2) / t ^ ((d : ℝ) / 2 + 1)) *
          Real.exp (-(1 - ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) / t) := by ring

private lemma integrable_exp_neg_mul_norm_sq {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖y‖ ^ 2)) volume := by
  have hnorm_sq : ∀ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 2 = ∑ i : Fin d, (y i) ^ 2 := by
    intro y
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Real.norm_eq_abs, sq_abs]
  have hprod : Integrable (fun y : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-c * (y i) ^ 2)) volume :=
    Integrable.fintype_prod (fun (_ : Fin d) ↦ integrable_exp_neg_mul_sq hc)
  have hmp := (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖y‖ ^ 2))
  refine hmp.mp (hprod.congr (Filter.Eventually.of_forall fun y ↦ ?_))
  dsimp only [Function.comp_def, MeasurableEquiv.coe_toLp]
  rw [hnorm_sq, Finset.mul_sum, Real.exp_sum]

private lemma holder_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {A B : α → ℝ}
    (hA_nn : ∀ x, 0 ≤ A x) (hB_nn : ∀ x, 0 ≤ B x)
    (hAB_meas : AEStronglyMeasurable (fun x ↦ A x * B x) μ)
    (hAp_int : Integrable (fun x ↦ A x ^ p) μ)
    (hBq_int : Integrable (fun x ↦ B x ^ q) μ)
    (M_A M_B : ℝ) (hMA : 0 < M_A) (hMB : 0 < M_B)
    (hAp_le : (∫ x, A x ^ p ∂μ) ≤ M_A) (hBq_le : (∫ x, B x ^ q ∂μ) ≤ M_B) :
    Integrable (fun x ↦ A x * B x) μ ∧
      (∫ x, A x * B x ∂μ) ≤ M_A ^ (1 / p) * M_B ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  let a : ℝ := M_A ^ (1 / p)
  let b : ℝ := M_B ^ (1 / q)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hMA _
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hMB _
  have hap : a ^ p = M_A := by
    dsimp [a]; rw [← Real.rpow_mul hMA.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  have hbq : b ^ q = M_B := by
    dsimp [b]; rw [← Real.rpow_mul hMB.le, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
  have hpt : ∀ x, A x * B x ≤ (a * b) * (A x ^ p / (p * M_A) + B x ^ q / (q * M_B)) := by
    intro x
    have hyoung := hpq.mul_le_rpow_div_add_rpow_div
      (div_nonneg (hA_nn x) ha_pos.le) (div_nonneg (hB_nn x) hb_pos.le)
    rw [Real.div_rpow (hA_nn x) ha_pos.le, hap,
      Real.div_rpow (hB_nn x) hb_pos.le, hbq] at hyoung
    have hdivA : A x ^ p / M_A / p = A x ^ p / (p * M_A) := by ring
    have hdivB : B x ^ q / M_B / q = B x ^ q / (q * M_B) := by ring
    rw [hdivA, hdivB] at hyoung
    have hmul_ab := mul_le_mul_of_nonneg_left hyoung (mul_pos ha_pos hb_pos).le
    have hcancel : (a * b) * (A x / a * (B x / b)) = A x * B x := by
      field_simp [ha_pos.ne', hb_pos.ne']
    rwa [hcancel] at hmul_ab
  have hrhs_int : Integrable
      (fun x ↦ (a * b) * (A x ^ p / (p * M_A) + B x ^ q / (q * M_B))) μ :=
    ((hAp_int.div_const _).add (hBq_int.div_const _)).const_mul _
  have hab_int : Integrable (fun x ↦ A x * B x) μ := by
    refine hrhs_int.mono' hAB_meas (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hA_nn x) (hB_nn x))]
    exact hpt x
  refine ⟨hab_int, ?_⟩
  calc ∫ x, A x * B x ∂μ
      ≤ ∫ x, (a * b) * (A x ^ p / (p * M_A) + B x ^ q / (q * M_B)) ∂μ :=
        integral_mono hab_int hrhs_int hpt
    _ = (a * b) * ((∫ x, A x ^ p ∂μ) / (p * M_A) + (∫ x, B x ^ q ∂μ) / (q * M_B)) := by
        rw [integral_const_mul, integral_add (hAp_int.div_const _) (hBq_int.div_const _),
          integral_div, integral_div]
    _ ≤ (a * b) * (M_A / (p * M_A) + M_B / (q * M_B)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos ha_pos hb_pos).le
        exact add_le_add (div_le_div_of_nonneg_right hAp_le (by positivity))
          (div_le_div_of_nonneg_right hBq_le (by positivity))
    _ = (a * b) * (p⁻¹ + q⁻¹) := by
        congr 1
        have h1 : M_A / (p * M_A) = p⁻¹ := by field_simp [hp_pos.ne', hMA.ne']
        have h2 : M_B / (q * M_B) = q⁻¹ := by field_simp [hq_pos.ne', hMB.ne']
        rw [h1, h2]
    _ = a * b := by rw [hpq.inv_add_inv_eq_one, mul_one]

/-- **Global negative-inner-product modular bound** (lines 783–807):
for $1 < p_{\min} \le p(x) \le p_{\max} < \infty$, $0 < \epsilon < 1 - 1 / p_{\min}$,
and any Borel measurable $f : \mathbb{R}^d \to \mathbb{R}$ with
$\int_{\mathbb{R}^d} |f(y)|^{p(y)} \gamma_d(dy) \le 1$, the global negative-inner-product
majorant satisfies
$\int_{\mathbb{R}^d} \bigl(\int_{\mathbb{R}^d} (\|x\| + 1) e^{-(1 - \epsilon)\|y\|^2}
|f(y)|\,dy\bigr)^{p(x)} \gamma_d(dx) \le C_{d, p, \epsilon}$. -/
theorem global_neg_inner_modular_bound (d : ℕ) {pMin pMax ε : ℝ}
    (hpMin : 1 < pMin) (hpMax : pMin ≤ pMax) (_hε0 : 0 < ε) (hε1 : ε < 1 - 1 / pMin) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : EuclideanSpace ℝ (Fin d) → ℝ),
        AEStronglyMeasurable p volume → (∀ x, p x ∈ Set.Icc pMin pMax) →
        ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
          AEStronglyMeasurable f volume →
          Integrable (fun y ↦ |f y| ^ p y * gaussianDensity d y) volume →
          (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) ≤ 1 →
          Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
            (∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x *
              gaussianDensity d x) volume ∧
          (∫ x : EuclideanSpace ℝ (Fin d),
            (∫ y : EuclideanSpace ℝ (Fin d),
              (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x *
              gaussianDensity d x) ≤ C := by
  let qMin : ℝ := pMin / (pMin - 1)
  have hpMin_pos : 0 < pMin := zero_lt_one.trans hpMin
  have hpMax_pos : 0 < pMax := hpMin_pos.trans_le hpMax
  have hpMin_sub : 0 < pMin - 1 := sub_pos.mpr hpMin
  have hqMin_pos : 0 < qMin := div_pos hpMin_pos hpMin_sub
  have hconj : pMin.HolderConjugate qMin :=
    (Real.holderConjugate_iff_eq_conjExponent hpMin).mpr rfl
  let epsTilde : ℝ := 1 - ε - 1 / pMin
  have hepsTilde_pos : 0 < epsTilde := by dsimp [epsTilde]; linarith
  have hexp_split : 1 - ε = epsTilde + 1 / pMin := by dsimp [epsTilde]; ring
  let I_tail : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), Real.exp (-epsTilde * qMin * ‖y‖ ^ 2)
  have hint_tail : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.exp (-epsTilde * qMin * ‖y‖ ^ 2)) volume := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-epsTilde * qMin * ‖y‖ ^ 2)) =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(epsTilde * qMin) * ‖y‖ ^ 2)) := by
      ext y; congr 1; ring
    rw [hrew]
    exact integrable_exp_neg_mul_norm_sq (mul_pos hepsTilde_pos hqMin_pos)
  have hI_tail_nn : 0 ≤ I_tail := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let M_tail : ℝ := max 1 I_tail
  have hM_tail_pos : 0 < M_tail := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let I_mom : ℝ := ∫ x : EuclideanSpace ℝ (Fin d), (‖x‖ + 1) ^ pMax * gaussianDensity d x
  have hint_mom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (‖x‖ + 1) ^ pMax * gaussianDensity d x) volume := by
    obtain ⟨C_m, hC_m, hdec_m⟩ := exp_rpow_mul_exp_neg_sq_le (α := pMax) (c := 1 / 2)
      hpMax_pos.le (by norm_num)
    have hint_g2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax * (1 + C_m) *
          Real.exp (-(1 / 2) * ‖x‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_norm_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    refine hint_g2.mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact (((continuous_norm.add continuous_const).measurable.pow_const pMax).mul
        (measurable_gaussianDensity d)).aestronglyMeasurable
    · have hnn : 0 ≤ (‖x‖ + 1) ^ pMax * gaussianDensity d x :=
        mul_nonneg (Real.rpow_nonneg (by positivity) _) (gaussianDensity_pos d x).le
      rw [Real.norm_of_nonneg hnn, gaussianDensity_def]
      have hpow_le : (‖x‖ + 1) ^ pMax ≤ (2 : ℝ) ^ pMax * (1 + ‖x‖ ^ pMax) := by
        have hbase : ‖x‖ + 1 ≤ 2 * max 1 ‖x‖ := by
          linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
        have h1 : (‖x‖ + 1) ^ pMax ≤ (2 * max 1 ‖x‖) ^ pMax :=
          Real.rpow_le_rpow (by positivity) hbase hpMax_pos.le
        rw [Real.mul_rpow zero_le_two (by positivity)] at h1
        have hmax : (max 1 ‖x‖) ^ pMax ≤ 1 + ‖x‖ ^ pMax := by
          rcases le_total 1 ‖x‖ with hx1 | hx1
          · rw [max_eq_right hx1]; linarith [Real.rpow_nonneg (norm_nonneg x) pMax]
          · rw [max_eq_left hx1, Real.one_rpow]; linarith [Real.rpow_nonneg (norm_nonneg x) pMax]
        nlinarith [Real.rpow_pos_of_pos zero_lt_two pMax]
      have hexp_half : Real.exp (-‖x‖ ^ 2) =
          Real.exp (-(1 / 2) * ‖x‖ ^ 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_le1 : Real.exp (-(1 / 2) * ‖x‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])
      have hdec_x := hdec_m ‖x‖ (norm_nonneg x)
      calc (‖x‖ + 1) ^ pMax * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2))
          ≤ ((2 : ℝ) ^ pMax * (1 + ‖x‖ ^ pMax)) *
              (Real.pi ^ (-(d : ℝ) / 2) *
                (Real.exp (-(1 / 2) * ‖x‖ ^ 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2))) := by
            rw [hexp_half]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
        _ = Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax *
              (Real.exp (-(1 / 2) * ‖x‖ ^ 2) + ‖x‖ ^ pMax * Real.exp (-(1 / 2) * ‖x‖ ^ 2)) *
              Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by ring
        _ ≤ Real.pi ^ (-(d : ℝ) / 2) * (2 : ℝ) ^ pMax * (1 + C_m) *
              Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (add_le_add hexp_le1 hdec_x) (by positivity)
  have hI_mom_nn : 0 ≤ I_mom := integral_nonneg fun x ↦
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (gaussianDensity_pos d x).le
  let B_const : ℝ := (2 * Real.pi ^ ((d : ℝ) / 2)) ^ (1 / pMin) * M_tail ^ (1 / qMin)
  have hB_pos : 0 < B_const := by positivity
  let C : ℝ := max 1 (B_const ^ pMax) * max 1 I_mom
  refine ⟨C, by positivity, fun p hp_meas hp_bd f hf_meas hf_int hf_mod ↦ ?_⟩
  have hpt_f : ∀ y : EuclideanSpace ℝ (Fin d),
      |f y| ^ pMin * Real.exp (-‖y‖ ^ 2) ≤
      Real.pi ^ ((d : ℝ) / 2) * (|f y| ^ p y * gaussianDensity d y + gaussianDensity d y) := by
    intro y
    rw [gaussianDensity_def]
    have hpi_cancel : Real.pi ^ ((d : ℝ) / 2) *
        (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2)) = Real.exp (-‖y‖ ^ 2) := by
      rw [← mul_assoc, ← Real.rpow_add Real.pi_pos]
      have hzero : (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero, one_mul]
    have hpow_le : |f y| ^ pMin ≤ |f y| ^ p y + 1 := by
      by_cases hfy1 : 1 ≤ |f y|
      · linarith [Real.rpow_le_rpow_of_exponent_le hfy1 (hp_bd y).1]
      · push Not at hfy1
        linarith [Real.rpow_le_one (abs_nonneg _) hfy1.le hpMin_pos.le,
          Real.rpow_nonneg (abs_nonneg (f y)) (p y)]
    calc |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)
        ≤ (|f y| ^ p y + 1) * Real.exp (-‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = (|f y| ^ p y + 1) *
            (Real.pi ^ ((d : ℝ) / 2) * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2))) := by
          rw [hpi_cancel]
      _ = Real.pi ^ ((d : ℝ) / 2) *
            (|f y| ^ p y * (Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2)) +
              Real.pi ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2)) := by ring
  have hint_g : Integrable (gaussianDensity d) volume :=
    integrable_of_integral_eq_one (integral_gaussianDensity_eq_one d)
  have hint_rhs : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.pi ^ ((d : ℝ) / 2) * (|f y| ^ p y * gaussianDensity d y + gaussianDensity d y))
      volume :=
    (hf_int.add hint_g).const_mul _
  have hint_lhs : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)) volume := by
    refine hint_rhs.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · have hf_abs : AEMeasurable (fun y ↦ |f y|) volume := by
        simpa only [Real.norm_eq_abs] using hf_meas.aemeasurable.norm
      exact ((hf_abs.pow aemeasurable_const).aestronglyMeasurable).mul
        (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
      exact hpt_f y
  have hstep1 : (∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)) ≤
      2 * Real.pi ^ ((d : ℝ) / 2) := by
    calc ∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)
        ≤ ∫ y : EuclideanSpace ℝ (Fin d),
            Real.pi ^ ((d : ℝ) / 2) * (|f y| ^ p y * gaussianDensity d y + gaussianDensity d y) :=
          integral_mono hint_lhs hint_rhs hpt_f
      _ = Real.pi ^ ((d : ℝ) / 2) *
            ((∫ y : EuclideanSpace ℝ (Fin d), |f y| ^ p y * gaussianDensity d y) +
              (∫ y : EuclideanSpace ℝ (Fin d), gaussianDensity d y)) := by
          rw [integral_const_mul, integral_add hf_int hint_g]
      _ ≤ Real.pi ^ ((d : ℝ) / 2) * (1 + 1) := by
          rw [integral_gaussianDensity_eq_one d]
          exact mul_le_mul_of_nonneg_left (add_le_add hf_mod le_rfl) (by positivity)
      _ = 2 * Real.pi ^ ((d : ℝ) / 2) := by ring
  let A_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ |f y| * Real.exp (-‖y‖ ^ 2 / pMin)
  let B_fn : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ Real.exp (-epsTilde * ‖y‖ ^ 2)
  have hAp_eq : (fun y ↦ A_fn y ^ pMin) = (fun y ↦ |f y| ^ pMin * Real.exp (-‖y‖ ^ 2)) := by
    ext y
    dsimp [A_fn]
    rw [Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; field_simp [hpMin_pos.ne']
  have hBq_eq : (fun y ↦ B_fn y ^ qMin) = (fun y ↦ Real.exp (-epsTilde * qMin * ‖y‖ ^ 2)) := by
    ext y
    dsimp [B_fn]
    rw [← Real.exp_mul]; congr 1; ring
  have hAB_meas : AEStronglyMeasurable (fun y ↦ A_fn y * B_fn y) volume := by
    have hf_abs : AEStronglyMeasurable (fun y ↦ |f y|) volume := by
      simpa only [Real.norm_eq_abs] using hf_meas.norm
    have hcontA : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖y‖ ^ 2 / pMin)) :=
      Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const _)
    have hcontB : Continuous B_fn :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
    exact (hf_abs.mul hcontA.measurable.aestronglyMeasurable).mul
      hcontB.measurable.aestronglyMeasurable
  obtain ⟨hAB_int, hAB_le⟩ := holder_integral_mul_le hconj
    (fun y ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (fun y ↦ (Real.exp_pos _).le)
    hAB_meas
    (hAp_eq ▸ hint_lhs)
    (hBq_eq ▸ hint_tail)
    (2 * Real.pi ^ ((d : ℝ) / 2)) M_tail
    (by positivity) hM_tail_pos
    (by rw [hAp_eq]; exact hstep1)
    (by rw [hBq_eq]; exact le_max_right _ _)
  let J_0 : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), A_fn y * B_fn y
  have hJ0_nn : 0 ≤ J_0 := integral_nonneg fun y ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le
  have hJ0_le : J_0 ≤ B_const := hAB_le
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d),
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) =
      (‖x‖ + 1) * J_0 := by
    intro x
    have hfactor : ∀ y : EuclideanSpace ℝ (Fin d),
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y| =
        (‖x‖ + 1) * (A_fn y * B_fn y) := by
      intro y
      dsimp [A_fn, B_fn]
      have harg : -(1 - ε) * ‖y‖ ^ 2 = -‖y‖ ^ 2 / pMin + -epsTilde * ‖y‖ ^ 2 := by
        rw [hexp_split]; ring
      rw [harg, Real.exp_add]; ring
    simp_rw [hfactor]
    exact integral_const_mul _ _
  have houter_pt : ∀ x : EuclideanSpace ℝ (Fin d),
      (∫ y : EuclideanSpace ℝ (Fin d),
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x ≤
      max 1 (B_const ^ pMax) * ((‖x‖ + 1) ^ pMax * gaussianDensity d x) := by
    intro x
    rw [hinner_eq x, Real.mul_rpow (by positivity) hJ0_nn]
    have hx_pow : (‖x‖ + 1) ^ p x ≤ (‖x‖ + 1) ^ pMax :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) (hp_bd x).2
    have hJ_pow : J_0 ^ p x ≤ max 1 (B_const ^ pMax) := by
      have h1 : J_0 ^ p x ≤ B_const ^ p x :=
        Real.rpow_le_rpow hJ0_nn hJ0_le (hpMin_pos.trans_le (hp_bd x).1).le
      by_cases hB1 : 1 ≤ B_const
      · exact h1.trans ((Real.rpow_le_rpow_of_exponent_le hB1 (hp_bd x).2).trans (le_max_right _ _))
      · push Not at hB1
        exact h1.trans ((Real.rpow_le_one hB_pos.le hB1.le
          (hpMin_pos.trans_le (hp_bd x).1).le).trans (le_max_left _ _))
    calc ((‖x‖ + 1) ^ p x * J_0 ^ p x) * gaussianDensity d x
        ≤ ((‖x‖ + 1) ^ pMax * max 1 (B_const ^ pMax)) * gaussianDensity d x := by
          refine mul_le_mul_of_nonneg_right ?_ (gaussianDensity_pos d x).le
          exact mul_le_mul hx_pow hJ_pow (Real.rpow_nonneg hJ0_nn _) (by positivity)
      _ = max 1 (B_const ^ pMax) * ((‖x‖ + 1) ^ pMax * gaussianDensity d x) := by ring
  have houter_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∫ y : EuclideanSpace ℝ (Fin d),
        (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x) volume := by
    refine (hint_mom.const_mul (max 1 (B_const ^ pMax))).mono' ?_
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · simp_rw [hinner_eq]
      have hbase_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ + 1) * J_0) :=
        (continuous_norm.add continuous_const).mul continuous_const
      exact ((hbase_cont.measurable.aemeasurable.pow hp_meas.aemeasurable).aestronglyMeasurable).mul
        (measurable_gaussianDensity d).aestronglyMeasurable
    · have hinner_nn : 0 ≤ (∫ y : EuclideanSpace ℝ (Fin d),
          (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x :=
        Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
      rw [Real.norm_of_nonneg (mul_nonneg hinner_nn (gaussianDensity_pos d x).le)]
      exact houter_pt x
  refine ⟨houter_int, ?_⟩
  calc ∫ x : EuclideanSpace ℝ (Fin d),
          (∫ y : EuclideanSpace ℝ (Fin d),
            (‖x‖ + 1) * Real.exp (-(1 - ε) * ‖y‖ ^ 2) * |f y|) ^ p x * gaussianDensity d x
      ≤ ∫ x : EuclideanSpace ℝ (Fin d),
          max 1 (B_const ^ pMax) * ((‖x‖ + 1) ^ pMax * gaussianDensity d x) :=
        integral_mono houter_int (hint_mom.const_mul _) houter_pt
    _ = max 1 (B_const ^ pMax) * I_mom := integral_const_mul _ _
    _ ≤ max 1 (B_const ^ pMax) * max 1 I_mom :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

end GlobalNegativeInner

end Papers.arxiv_2208_11864
