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

public import Papers.arxiv_2208_11864.KernelBounds

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# S. Pérez's Auxiliary Function $u(t; x, y)$ and Minimum Point $t_0(x, y)$

Formalizes the quadratic radial exponent $u(t; x, y) = \|y - \sqrt{1 - t}\,x\|^2 / t$, its unique
critical minimum point $t_0(x, y) \in (0, 1)$, the sharp quadratic gap outside $B_h(x)$, and
S. Pérez's maximum bound $\frac{e^{-u(t; x, y)}}{t^{d/2}} \le C_d
\frac{e^{-u(t_0; x, y)}}{t_0^{d/2}}$ (`\label{phib0}`) from Section 2 (lines 600–620 and 820)
of Navas, Pineda, and Urbina (`arXiv:2208.11864`).

## Main declarations

- `Papers.«arxiv-2208.11864».perezA`, `Papers.«arxiv-2208.11864».perezB`,
  `Papers.«arxiv-2208.11864».perezU`, `Papers.«arxiv-2208.11864».perezT0`.
- `Papers.«arxiv-2208.11864».perezA_sub_perezB_eq`,
  `Papers.«arxiv-2208.11864».perezA_add_perezB_eq`,
  `Papers.«arxiv-2208.11864».perezA_sq_sub_perezB_sq_eq`,
  `Papers.«arxiv-2208.11864».sqrt_perezA_sq_sub_perezB_sq_eq`.
- `Papers.«arxiv-2208.11864».perezT0_pos`, `Papers.«arxiv-2208.11864».perezT0_lt_one`,
  `Papers.«arxiv-2208.11864».perezU_perezT0_eq`,
  `Papers.«arxiv-2208.11864».perezT0_ge_half_norm_div`,
  `Papers.«arxiv-2208.11864».perezT0_le_four_norm_div`,
  `Papers.«arxiv-2208.11864».norm_le_norm_add_of_perezB_pos`,
  `Papers.«arxiv-2208.11864».norm_add_ge_one_of_not_mem_hyperbolicBall`,
  `Papers.«arxiv-2208.11864».perezT0_rpow_neg_half_le`.
- `Papers.«arxiv-2208.11864».perezU_sub_perezU_perezT0_eq`,
  `Papers.«arxiv-2208.11864».perezU_sub_perezU_perezT0_ge`,
  `Papers.«arxiv-2208.11864».perez_exp_div_rpow_le`.

## Source correspondence

- `main.tex`:
  - Section 2, lines 600–620 and `\label{phib0}` (line 820): `perezA`, `perezB`, `perezU`,
    `perezT0`, `perezU_perezT0_eq`, `perezT0_ge_half_norm_div`, `perezT0_le_four_norm_div`,
    `perezT0_rpow_neg_half_le`, `perezU_sub_perezU_perezT0_ge`, `perez_exp_div_rpow_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_11864

open MeasureTheory Set
open scoped RealInnerProductSpace

section PerezAuxiliary

variable {d : ℕ}

/-- Quadratic sum $a(x, y) = \|x\|^2 + \|y\|^2$ (line 602). -/
@[expose] noncomputable def perezA (x y : EuclideanSpace ℝ (Fin d)) : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2

/-- Definitional unfolding of `perezA`. -/
lemma perezA_def (x y : EuclideanSpace ℝ (Fin d)) : perezA x y = ‖x‖ ^ 2 + ‖y‖ ^ 2 := rfl

/-- Doubled inner product $b(x, y) = 2\langle x, y\rangle$ (line 602). -/
@[expose] noncomputable def perezB (x y : EuclideanSpace ℝ (Fin d)) : ℝ := 2 * inner ℝ x y

/-- Definitional unfolding of `perezB`. -/
lemma perezB_def (x y : EuclideanSpace ℝ (Fin d)) : perezB x y = 2 * inner ℝ x y := rfl

/-- Pérez's radial exponent function $u(t; x, y) = \|y - \sqrt{1 - t}\,x\|^2 / t$ (line 605). -/
@[expose] noncomputable def perezU (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t

/-- Definitional unfolding of `perezU`. -/
lemma perezU_def (x y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    perezU x y t = ‖y - Real.sqrt (1 - t) • x‖ ^ 2 / t := rfl

/-- Minimum point $t_0(x, y) = \frac{2\sqrt{a^2 - b^2}}{a + \sqrt{a^2 - b^2}}$ of $u(\cdot; x, y)$
(line 607). -/
@[expose] noncomputable def perezT0 (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) /
    (perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2))

/-- Definitional unfolding of `perezT0`. -/
lemma perezT0_def (x y : EuclideanSpace ℝ (Fin d)) :
    perezT0 x y = 2 * Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) /
      (perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) := rfl

/-- Polarization identity $a(x, y) - b(x, y) = \|x - y\|^2$. -/
lemma perezA_sub_perezB_eq (x y : EuclideanSpace ℝ (Fin d)) :
    perezA x y - perezB x y = ‖x - y‖ ^ 2 := by rw [perezA_def, perezB_def, norm_sub_sq_real]; ring

/-- Polarization identity $a(x, y) + b(x, y) = \|x + y\|^2$. -/
lemma perezA_add_perezB_eq (x y : EuclideanSpace ℝ (Fin d)) :
    perezA x y + perezB x y = ‖x + y‖ ^ 2 := by rw [perezA_def, perezB_def, norm_add_sq_real]; ring

/-- Factorization $a^2 - b^2 = \|x - y\|^2 \|x + y\|^2$. -/
theorem perezA_sq_sub_perezB_sq_eq (x y : EuclideanSpace ℝ (Fin d)) :
    perezA x y ^ 2 - perezB x y ^ 2 = ‖x - y‖ ^ 2 * ‖x + y‖ ^ 2 := by
  calc perezA x y ^ 2 - perezB x y ^ 2
      = (perezA x y - perezB x y) * (perezA x y + perezB x y) := by ring
    _ = ‖x - y‖ ^ 2 * ‖x + y‖ ^ 2 := by rw [perezA_sub_perezB_eq, perezA_add_perezB_eq]

/-- Square root identity $\sqrt{a^2 - b^2} = \|x - y\| \|x + y\|$. -/
theorem sqrt_perezA_sq_sub_perezB_sq_eq (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) = ‖x - y‖ * ‖x + y‖ := by
  rw [perezA_sq_sub_perezB_sq_eq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma perez_params_pos {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) :
    0 < perezA x y ∧ 0 < Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) ∧
      Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) < perezA x y := by
  have hsub : 0 < perezA x y - perezB x y := by
    rw [perezA_sub_perezB_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have ha : 0 < perezA x y := by linarith
  have hD_sq : 0 < perezA x y ^ 2 - perezB x y ^ 2 := by
    have hf : perezA x y ^ 2 - perezB x y ^ 2 =
        (perezA x y - perezB x y) * (perezA x y + perezB x y) := by ring
    rw [hf]; positivity
  refine ⟨ha, Real.sqrt_pos.mpr hD_sq, ?_⟩
  rw [Real.sqrt_lt' ha]; have : 0 < perezB x y ^ 2 := sq_pos_of_pos hb; linarith

/-- Strict positivity $0 < t_0(x, y)$ when $b(x, y) > 0$ and $x \ne y$. -/
theorem perezT0_pos {x y : EuclideanSpace ℝ (Fin d)} (hb : 0 < perezB x y) (hxy : x ≠ y) :
    0 < perezT0 x y := by
  obtain ⟨ha, hD, _⟩ := perez_params_pos hb hxy; rw [perezT0_def]; positivity

/-- Upper bound $t_0(x, y) < 1$ when $b(x, y) > 0$ and $x \ne y$ (line 616). -/
theorem perezT0_lt_one {x y : EuclideanSpace ℝ (Fin d)} (hb : 0 < perezB x y) (hxy : x ≠ y) :
    perezT0 x y < 1 := by
  obtain ⟨ha, hD, hD_lt⟩ := perez_params_pos hb hxy
  rw [perezT0_def, div_lt_one (by linarith)]; linarith

private lemma perezU_eq_sub_div {x y : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : t ≤ 1) :
    perezU x y t = (perezA x y - Real.sqrt (1 - t) * perezB x y) / t - ‖x‖ ^ 2 := by
  rw [perezU_def, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inner_smul_right, real_inner_comm]
  have hsq : (Real.sqrt (1 - t) * ‖x‖) ^ 2 = (1 - t) * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  rw [hsq, perezA_def, perezB_def]; field_simp [ht0]; ring

private lemma sqrt_one_sub_perezT0_eq {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) :
    Real.sqrt (1 - perezT0 x y) =
      perezB x y / (perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) := by
  obtain ⟨ha, hD, _⟩ := perez_params_pos hb hxy
  set D := Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)
  have hD_sq : D ^ 2 = perezA x y ^ 2 - perezB x y ^ 2 :=
    Real.sq_sqrt (by rw [perezA_sq_sub_perezB_sq_eq]; positivity)
  have h1t0 : 1 - perezT0 x y = (perezB x y / (perezA x y + D)) ^ 2 := by
    rw [perezT0_def]; change 1 - 2 * D / (perezA x y + D) = _
    field_simp [(show perezA x y + D ≠ 0 by linarith)]; linarith
  rw [h1t0, Real.sqrt_sq (by positivity)]

/-- Exact evaluation $u(t_0; x, y) = \frac{\|y\|^2 - \|x\|^2}{2} + \frac{\sqrt{a^2 - b^2}}{2}$
(line 610). -/
theorem perezU_perezT0_eq {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) :
    perezU x y (perezT0 x y) =
      (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) / 2 := by
  obtain ⟨ha, hD, _⟩ := perez_params_pos hb hxy
  set D := Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)
  have hD_sq : D ^ 2 = perezA x y ^ 2 - perezB x y ^ 2 :=
    Real.sq_sqrt (by rw [perezA_sq_sub_perezB_sq_eq]; positivity)
  rw [perezU_eq_sub_div (perezT0_pos hb hxy).ne' (perezT0_lt_one hb hxy).le,
    sqrt_one_sub_perezT0_eq hb hxy, perezT0_def]
  change (perezA x y - perezB x y / (perezA x y + D) * perezB x y) /
    (2 * D / (perezA x y + D)) - ‖x‖ ^ 2 = (‖y‖ ^ 2 - ‖x‖ ^ 2) / 2 + D / 2
  have hfrac : (perezA x y - perezB x y / (perezA x y + D) * perezB x y) /
      (2 * D / (perezA x y + D)) = (perezA x y + D) / 2 := by
    field_simp [(show perezA x y + D ≠ 0 by linarith), hD.ne']; linarith
  rw [hfrac, perezA_def]; ring

private lemma norm_add_pos_of_perezB_pos {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) : 0 < ‖x + y‖ := by
  obtain ⟨ha, _, _⟩ := perez_params_pos hb hxy
  have hsq : ‖x + y‖ ^ 2 = perezA x y + perezB x y := (perezA_add_perezB_eq x y).symm
  exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by rw [← h] at hsq; linarith

private lemma perezT0_ge_norm_div {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) : ‖x - y‖ / ‖x + y‖ ≤ perezT0 x y := by
  obtain ⟨ha, _, _⟩ := perez_params_pos hb hxy
  have hadd_sq : ‖x + y‖ ^ 2 = perezA x y + perezB x y := (perezA_add_perezB_eq x y).symm
  have hadd_pos : 0 < ‖x + y‖ := norm_add_pos_of_perezB_pos hb hxy
  have hsub_le : ‖x - y‖ ≤ ‖x + y‖ := by
    nlinarith [perezA_sub_perezB_eq x y, norm_nonneg (x - y), norm_nonneg (x + y)]
  rw [perezT0_def, sqrt_perezA_sq_sub_perezB_sq_eq]
  calc ‖x - y‖ / ‖x + y‖
      = (2 * (‖x - y‖ * ‖x + y‖)) / (2 * ‖x + y‖ ^ 2) := by field_simp [hadd_pos.ne']
    _ ≤ (2 * (‖x - y‖ * ‖x + y‖)) / (perezA x y + ‖x - y‖ * ‖x + y‖) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by nlinarith [norm_nonneg (x + y)])

/-- Lower comparison $t_0(x, y) \ge \frac{1}{2} \frac{\|x - y\|}{\|x + y\|}$ (line 614). -/
theorem perezT0_ge_half_norm_div {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) :
    (1 / 2) * (‖x - y‖ / ‖x + y‖) ≤ perezT0 x y :=
  (mul_le_of_le_one_left (by positivity) (by norm_num)).trans (perezT0_ge_norm_div hb hxy)

/-- Upper comparison $t_0(x, y) \le 4 \frac{\|x - y\|}{\|x + y\|}$ (line 614). -/
theorem perezT0_le_four_norm_div {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) :
    perezT0 x y ≤ 4 * (‖x - y‖ / ‖x + y‖) := by
  obtain ⟨ha, _, _⟩ := perez_params_pos hb hxy
  have hadd_sq : ‖x + y‖ ^ 2 = perezA x y + perezB x y := (perezA_add_perezB_eq x y).symm
  have hadd_pos : 0 < ‖x + y‖ := norm_add_pos_of_perezB_pos hb hxy
  have ha_ge : (1 / 2) * ‖x + y‖ ^ 2 ≤ perezA x y := by
    linarith [perezA_sub_perezB_eq x y, sq_nonneg ‖x - y‖]
  rw [perezT0_def, sqrt_perezA_sq_sub_perezB_sq_eq]
  calc (2 * (‖x - y‖ * ‖x + y‖)) / (perezA x y + ‖x - y‖ * ‖x + y‖)
      ≤ (2 * (‖x - y‖ * ‖x + y‖)) / ((1 / 2) * ‖x + y‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (by linarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg (x + y))])
    _ = 4 * (‖x - y‖ / ‖x + y‖) := by field_simp [hadd_pos.ne']; ring

/-- Monotonicity $\|x\| \le \|x + y\|$ when $b(x, y) = 2\langle x, y\rangle > 0$. -/
lemma norm_le_norm_add_of_perezB_pos {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) : ‖x‖ ≤ ‖x + y‖ := by
  have hsq : ‖x‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [norm_add_sq_real]; rw [perezB_def] at hb; nlinarith [sq_nonneg ‖y‖]
  nlinarith [norm_nonneg x, norm_nonneg (x + y)]

private lemma norm_sub_mul_norm_add_ge_one {x y : EuclideanSpace ℝ (Fin d)} [NeZero d]
    (hb : 0 < perezB x y) (hy : y ∉ hyperbolicBall d x) : 1 ≤ ‖x - y‖ * ‖x + y‖ := by
  have hx_ne : x ≠ 0 := fun hx_eq0 ↦ by
    rw [perezB_def, hx_eq0, inner_zero_left, mul_zero] at hb
    linarith
  rw [hyperbolicBall_def, Metric.mem_ball, dist_comm, dist_eq_norm,
    hyperbolicRadius_of_ne_zero hx_ne] at hy
  push Not at hy
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have hx_le := norm_le_norm_add_of_perezB_pos hb
  by_cases hx1 : ‖x‖ ≤ 1
  · have hmin : min (1 : ℝ) (1 / ‖x‖) = 1 :=
      min_eq_left ((one_le_div (norm_pos_iff.mpr hx_ne)).mpr hx1)
    rw [hmin, mul_one] at hy
    have hadd_ge1 : 1 ≤ ‖x + y‖ := by
      have : ‖x - y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
        linarith [perezA_sub_perezB_eq x y, perezA_add_perezB_eq x y]
      nlinarith [norm_nonneg (x - y), norm_nonneg (x + y)]
    nlinarith
  · push Not at hx1
    have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx1
    rw [min_eq_right ((div_le_one hx_pos).mpr hx1.le)] at hy
    have h1 : 1 ≤ ‖x‖ * ‖x - y‖ := by
      calc (1 : ℝ) ≤ (d : ℝ) := hd_ge1
        _ = ‖x‖ * ((d : ℝ) * (1 / ‖x‖)) := by field_simp [hx_pos.ne']
        _ ≤ ‖x‖ * ‖x - y‖ := mul_le_mul_of_nonneg_left hy hx_pos.le
    calc (1 : ℝ) ≤ ‖x‖ * ‖x - y‖ := h1
      _ = ‖x - y‖ * ‖x‖ := mul_comm _ _
      _ ≤ ‖x - y‖ * ‖x + y‖ := mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)

/-- Lower bound $1 \le \|x + y\|$ outside the hyperbolic ball when $b(x, y) > 0$. -/
lemma norm_add_ge_one_of_not_mem_hyperbolicBall [NeZero d]
    {x y : EuclideanSpace ℝ (Fin d)} (hb : 0 < perezB x y) (hy : y ∉ hyperbolicBall d x) :
    1 ≤ ‖x + y‖ := by
  have hx_le := norm_le_norm_add_of_perezB_pos hb
  by_cases hx1 : 1 ≤ ‖x‖
  · exact hx1.trans hx_le
  · push Not at hx1
    have hprod := norm_sub_mul_norm_add_ge_one hb hy
    have hsub_le : ‖x - y‖ ≤ ‖x + y‖ := by
      nlinarith [perezA_sub_perezB_eq x y, perezA_add_perezB_eq x y,
        norm_nonneg (x - y), norm_nonneg (x + y)]
    nlinarith [norm_nonneg (x - y), norm_nonneg (x + y)]

/-- Dimension-power bound $t_0(x, y)^{-d/2} \le \|x + y\|^d$ outside the hyperbolic ball
when $b(x, y) > 0$ (line 618). -/
theorem perezT0_rpow_neg_half_le [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) (hy : y ∉ hyperbolicBall d x) :
    perezT0 x y ^ (-(d : ℝ) / 2) ≤ ‖x + y‖ ^ d := by
  have ht0_pos : 0 < perezT0 x y := perezT0_pos hb hxy
  have hprod : 1 ≤ ‖x - y‖ * ‖x + y‖ := norm_sub_mul_norm_add_ge_one hb hy
  have hadd_pos : 0 < ‖x + y‖ := by
    by_contra h0; push Not at h0
    have : ‖x + y‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, mul_zero] at hprod; linarith
  have ht0_inv : (perezT0 x y)⁻¹ ≤ ‖x + y‖ ^ 2 := by
    have h1 : 1 / ‖x + y‖ ^ 2 ≤ perezT0 x y := by
      calc 1 / ‖x + y‖ ^ 2 ≤ (‖x - y‖ * ‖x + y‖) / ‖x + y‖ ^ 2 :=
            div_le_div_of_nonneg_right hprod (sq_nonneg _)
        _ = ‖x - y‖ / ‖x + y‖ := by field_simp [hadd_pos.ne']
        _ ≤ perezT0 x y := perezT0_ge_norm_div hb hxy
    rw [inv_le_comm₀ ht0_pos (sq_pos_of_pos hadd_pos)]; simpa [one_div] using h1
  calc perezT0 x y ^ (-(d : ℝ) / 2)
      = (perezT0 x y)⁻¹ ^ ((d : ℝ) / 2) := by
          rw [Real.inv_rpow ht0_pos.le, ← Real.rpow_neg ht0_pos.le]; congr 1; ring
    _ ≤ (‖x + y‖ ^ 2) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow (inv_nonneg.mpr ht0_pos.le) ht0_inv (by positivity)
    _ = (‖x + y‖ ^ (2 : ℝ)) ^ ((d : ℝ) / 2) := by rw [Real.rpow_two]
    _ = ‖x + y‖ ^ (2 * ((d : ℝ) / 2)) := by rw [← Real.rpow_mul (norm_nonneg _)]
    _ = ‖x + y‖ ^ d := by
          have : 2 * ((d : ℝ) / 2) = (d : ℝ) := by ring
          rw [this, Real.rpow_natCast]

/-- Exact algebraic identity for $u(t; x, y) - u(t_0; x, y)$ on $(0, 1)$. -/
theorem perezU_sub_perezU_perezT0_eq {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    perezU x y t - perezU x y (perezT0 x y) =
      ((perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) / 2) *
        ((Real.sqrt (1 - t) - Real.sqrt (1 - perezT0 x y)) ^ 2 / t) := by
  obtain ⟨ha, hD, _⟩ := perez_params_pos hb hxy
  set a := perezA x y; set b := perezB x y; set D := Real.sqrt (a ^ 2 - b ^ 2)
  set s := Real.sqrt (1 - t); set s₀ := Real.sqrt (1 - perezT0 x y)
  have hD_sq : D ^ 2 = a ^ 2 - b ^ 2 :=
    Real.sq_sqrt (by rw [perezA_sq_sub_perezB_sq_eq]; positivity)
  have hs_sq : s ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hs₀_eq : s₀ = b / (a + D) := sqrt_one_sub_perezT0_eq hb hxy
  have ha_plus_D_ne : a + D ≠ 0 := by linarith
  have hs₀_ne : s₀ ≠ 0 := by rw [hs₀_eq]; positivity
  have ha_id : a = b * (1 + s₀ ^ 2) / (2 * s₀) := by
    rw [hs₀_eq]; field_simp [ha_plus_D_ne, hb.ne']; linarith
  have ht₀_id : perezT0 x y = 1 - s₀ ^ 2 := by
    rw [hs₀_eq, perezT0_def]; change 2 * D / (a + D) = 1 - (b / (a + D)) ^ 2
    field_simp [ha_plus_D_ne]; linarith
  have hs₀_sq_ne : 1 - s₀ ^ 2 ≠ 0 := by
    rw [← ht₀_id]; exact (perezT0_pos hb hxy).ne'
  rw [perezU_eq_sub_div ht0.ne' ht1.le,
    perezU_eq_sub_div (perezT0_pos hb hxy).ne' (perezT0_lt_one hb hxy).le]
  change (a - s * b) / t - ‖x‖ ^ 2 - ((a - s₀ * b) / perezT0 x y - ‖x‖ ^ 2) =
    ((a + D) / 2) * ((s - s₀) ^ 2 / t)
  have hcoeff : (a + D) / 2 = b / (2 * s₀) := by
    rw [hs₀_eq]; field_simp [ha_plus_D_ne, hb.ne']
  rw [hcoeff, (show t = 1 - s ^ 2 by linarith), ht₀_id, ha_id]
  field_simp [(show 1 - s ^ 2 ≠ 0 by linarith), hs₀_sq_ne, hs₀_ne]; ring

/-- Quadratic lower bound on $u(t; x, y) - u(t_0; x, y)$ outside the hyperbolic ball
(Pérez 2001 Lemma 3.1 / Urbina 2019 §4.5). -/
theorem perezU_sub_perezU_perezT0_ge [NeZero d] {x y : EuclideanSpace ℝ (Fin d)}
    (hb : 0 < perezB x y) (hxy : x ≠ y) (hy : y ∉ hyperbolicBall d x)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 / 4) * ((t - perezT0 x y) ^ 2 / (t * perezT0 x y)) ≤
      perezU x y t - perezU x y (perezT0 x y) := by
  obtain ⟨ha, hD, _⟩ := perez_params_pos hb hxy
  have ht₀_pos : 0 < perezT0 x y := perezT0_pos hb hxy
  have ht₀_lt1 : perezT0 x y < 1 := perezT0_lt_one hb hxy
  set s := Real.sqrt (1 - t); set s₀ := Real.sqrt (1 - perezT0 x y)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _; have hs₀_nn : 0 ≤ s₀ := Real.sqrt_nonneg _
  have hs_le1 : s ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; linarith
  have hs₀_le1 : s₀ ≤ 1 := by rw [Real.sqrt_le_left zero_le_one]; linarith
  have hdiff_sq : (t - perezT0 x y) ^ 2 ≤ 4 * (s - s₀) ^ 2 := by
    have hsq_id : s ^ 2 - s₀ ^ 2 = -(t - perezT0 x y) := by
      rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
    have hprod : (s - s₀) * (s + s₀) = -(t - perezT0 x y) := by linarith
    have hsq_prod : (t - perezT0 x y) ^ 2 = (s - s₀) ^ 2 * (s + s₀) ^ 2 := by
      calc (t - perezT0 x y) ^ 2 = (-(t - perezT0 x y)) ^ 2 := by ring
        _ = ((s - s₀) * (s + s₀)) ^ 2 := by rw [hprod]
        _ = (s - s₀) ^ 2 * (s + s₀) ^ 2 := by ring
    have hsum_sq : (s + s₀) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg (s - s₀)]
  have hD_ge1 : 1 ≤ Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) := by
    rw [sqrt_perezA_sq_sub_perezB_sq_eq]; exact norm_sub_mul_norm_add_ge_one hb hy
  have hcoeff_ge : 1 ≤ ((perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) / 2) *
      perezT0 x y := by
    rw [perezT0_def]
    have hden_ne : perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) ≠ 0 := by linarith
    have heq : ((perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) / 2) *
        (2 * Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) /
          (perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2))) =
        Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2) := by field_simp [hden_ne]
    linarith
  rw [perezU_sub_perezU_perezT0_eq hb hxy ht0 ht1]
  have h1 : (1 / 4) * ((t - perezT0 x y) ^ 2 / (t * perezT0 x y)) ≤
      (1 / perezT0 x y) * ((s - s₀) ^ 2 / t) := by
    have heq1 : (1 / 4) * ((t - perezT0 x y) ^ 2 / (t * perezT0 x y)) =
        (t - perezT0 x y) ^ 2 * (1 / (4 * t * perezT0 x y)) := by ring
    have heq2 : (1 / perezT0 x y) * ((s - s₀) ^ 2 / t) =
        (4 * (s - s₀) ^ 2) * (1 / (4 * t * perezT0 x y)) := by
      field_simp [ht0.ne', ht₀_pos.ne']
    rw [heq1, heq2]; exact mul_le_mul_of_nonneg_right hdiff_sq (by positivity)
  have h2 : 1 / perezT0 x y ≤
      (perezA x y + Real.sqrt (perezA x y ^ 2 - perezB x y ^ 2)) / 2 := by
    rw [div_le_iff₀ ht₀_pos]; linarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- **Pérez's exponential-power maximum bound** (`\label{phib0}`, line 820):
for $d \ge 1$, there exists $C_d > 0$ such that for all $x \ne y$ with $b(x, y) > 0$,
$y \notin B_h(x)$, and $t \in (0, 1)$,
$\frac{e^{-u(t; x, y)}}{t^{d/2}} \le C_d \frac{e^{-u(t_0; x, y)}}{t_0^{d/2}}$. -/
theorem perez_exp_div_rpow_le [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : EuclideanSpace ℝ (Fin d)),
      0 < perezB x y → x ≠ y → y ∉ hyperbolicBall d x →
      ∀ t : ℝ, 0 < t → t < 1 →
        Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2) ≤
          C * (Real.exp (-perezU x y (perezT0 x y)) / perezT0 x y ^ ((d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := exp_rpow_mul_exp_neg_sq_le (α := (d : ℝ)) (c := 1 / 16)
    (Nat.cast_nonneg d) (by norm_num)
  let C : ℝ := max ((2 : ℝ) ^ ((d : ℝ) / 2)) C₁
  refine ⟨C, by positivity, fun x y hb hxy hy t ht0 ht1 ↦ ?_⟩
  have ht₀_pos : 0 < perezT0 x y := perezT0_pos hb hxy
  have hquad := perezU_sub_perezU_perezT0_ge hb hxy hy ht0 ht1
  have hu_ge : perezU x y (perezT0 x y) ≤ perezU x y t := by
    have : 0 ≤ (1 / 4) * ((t - perezT0 x y) ^ 2 / (t * perezT0 x y)) := by positivity
    linarith
  by_cases hhalf : perezT0 x y / 2 ≤ t
  · have hexp_le : Real.exp (-perezU x y t) ≤ Real.exp (-perezU x y (perezT0 x y)) :=
      Real.exp_le_exp.mpr (by linarith)
    have ht_pow : perezT0 x y ^ ((d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) := by
      calc perezT0 x y ^ ((d : ℝ) / 2)
          = (2 * (perezT0 x y / 2)) ^ ((d : ℝ) / 2) := by ring_nf
        _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (perezT0 x y / 2) ^ ((d : ℝ) / 2) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hhalf (by positivity)) (by positivity)
    have hdiv_le : Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) *
          (Real.exp (-perezU x y (perezT0 x y)) / perezT0 x y ^ ((d : ℝ) / 2)) := by
      have ht_p : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
      have ht₀_p : 0 < perezT0 x y ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht₀_pos _
      rw [div_le_iff₀ ht_p]
      calc Real.exp (-perezU x y t)
          ≤ Real.exp (-perezU x y (perezT0 x y)) := hexp_le
        _ = (Real.exp (-perezU x y (perezT0 x y)) / perezT0 x y ^ ((d : ℝ) / 2)) *
              perezT0 x y ^ ((d : ℝ) / 2) := by field_simp [ht₀_p.ne']
        _ ≤ (Real.exp (-perezU x y (perezT0 x y)) / perezT0 x y ^ ((d : ℝ) / 2)) *
              ((2 : ℝ) ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left ht_pow (by positivity)
        _ = _ := by ring
    exact hdiv_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · push Not at hhalf
    have hgap : (1 / 16) * (perezT0 x y / t) ≤ perezU x y t - perezU x y (perezT0 x y) := by
      have hsq : (perezT0 x y / 2) ^ 2 ≤ (t - perezT0 x y) ^ 2 := by nlinarith
      have hdiv : (1 / 4) * ((perezT0 x y / 2) ^ 2 / (t * perezT0 x y)) ≤
          (1 / 4) * ((t - perezT0 x y) ^ 2 / (t * perezT0 x y)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq (by positivity)) (by norm_num)
      have hid : (1 / 4) * ((perezT0 x y / 2) ^ 2 / (t * perezT0 x y)) =
          (1 / 16) * (perezT0 x y / t) := by field_simp [ht0.ne', ht₀_pos.ne']; ring
      linarith
    have hdec := hdecay (Real.sqrt (perezT0 x y / t)) (Real.sqrt_nonneg _)
    have hsq_r : Real.sqrt (perezT0 x y / t) ^ 2 = perezT0 x y / t := Real.sq_sqrt (by positivity)
    have hrpow_r : Real.sqrt (perezT0 x y / t) ^ (d : ℝ) =
        (perezT0 x y / t) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    rw [hsq_r, hrpow_r] at hdec
    have hratio : (perezT0 x y / t) ^ ((d : ℝ) / 2) *
        Real.exp (-(perezU x y t - perezU x y (perezT0 x y))) ≤ C₁ :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans hdec
    have hid_eq : Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2) =
        ((perezT0 x y / t) ^ ((d : ℝ) / 2) *
          Real.exp (-(perezU x y t - perezU x y (perezT0 x y)))) *
          (Real.exp (-perezU x y (perezT0 x y)) / perezT0 x y ^ ((d : ℝ) / 2)) := by
      rw [Real.div_rpow ht₀_pos.le ht0.le]
      have ht_p : 0 < t ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht0 _
      have ht₀_p : 0 < perezT0 x y ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht₀_pos _
      calc Real.exp (-perezU x y t) / t ^ ((d : ℝ) / 2)
          = (Real.exp (-(perezU x y t - perezU x y (perezT0 x y))) *
              Real.exp (-perezU x y (perezT0 x y))) / t ^ ((d : ℝ) / 2) := by
            rw [← Real.exp_add]; congr 2; ring
        _ = _ := by field_simp [ht_p.ne', ht₀_p.ne']
    rw [hid_eq]
    exact mul_le_mul_of_nonneg_right (hratio.trans (le_max_right _ _)) (by positivity)

end PerezAuxiliary

end Papers.arxiv_2208_11864
