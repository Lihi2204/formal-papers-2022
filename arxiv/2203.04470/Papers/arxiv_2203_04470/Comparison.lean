/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Zdzislaw E. Musielak, "General
   Null Lagrangians and Their Novel Role in Classical Dynamics", arXiv:2203.04470 (v2),
   https://arxiv.org/abs/2203.04470, DOI: https://doi.org/10.1088/1402-4896/aca2fe. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04470.ConstantDissipative

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Comparison of Standard, Non-Standard, and Null Lagrangians

This module formalizes the three-way comparison between standard Lagrangians, reciprocal
non-standard Lagrangians, and post-composed null Lagrangians across three one-dimensional systems:

1. **Newton's law of inertia (`q'' = 0`)**: `inertiaStandardLagrangian`,
   `inertiaNonstandardLagrangian`, explicit Euler–Lagrange formulas, and
   `inertia_three_lagrangians_eom_iff` alongside `inertiaNullLagrangian`.
2. **Quadratic damping (`q'' + α₀ (q')² = 0`)**: `quadDampingStandardLagrangian`,
   `quadDampingNonstandardLagrangian` (realized as
   `compLagrangian (fun s ↦ (s + 1)⁻¹) (quadDampingNullLagrangian 1 α₀)`), explicit Euler–Lagrange
   formulas, and `quadDamping_three_lagrangians_eom_iff`.
3. **Critically damped harmonic oscillator (`q'' + β₀ q' + (β₀² / 4) q = 0`)**:
   `dampedOscStandardLagrangian`, repaired `dampedOscNonstandardLagrangian` (exact reciprocal of
   `dampedOscNullLagrangian 1 β₀`), explicit Euler–Lagrange formulas,
   `dampedOsc_three_lagrangians_eom_iff`, and
   `printedDampedOscNonstandardLagrangian_erratum_witness`.
4. **Non-vacuity witnesses**: `comparison_witnesses` verifying all three three-way equivalences and
   side conditions simultaneously on explicit smooth solutions.

## Main declarations

* `inertiaStandardLagrangian`, `inertiaNonstandardLagrangian`,
  `eulerLagrangeOp_inertiaStandardLagrangian`, `eulerLagrangeOp_inertiaNonstandardLagrangian`,
  `inertia_three_lagrangians_eom_iff`: law-of-inertia comparison.
* `quadDampingStandardLagrangian`, `quadDampingNonstandardLagrangian`,
  `quadDampingNonstandardLagrangian_eq_compLagrangian`,
  `eulerLagrangeOp_quadDampingStandardLagrangian`,
  `eulerLagrangeOp_quadDampingNonstandardLagrangian`, `quadDamping_three_lagrangians_eom_iff`:
  quadratic-damping comparison.
* `dampedOscStandardLagrangian`, `dampedOscNonstandardLagrangian`,
  `dampedOscNonstandardLagrangian_eq_inv_null`, `dampedOscNonstandardLagrangian_eq_compLagrangian`,
  `eulerLagrangeOp_dampedOscStandardLagrangian`, `eulerLagrangeOp_dampedOscNonstandardLagrangian`,
  `dampedOsc_three_lagrangians_eom_iff`, `printedDampedOscNonstandardLagrangian`,
  `printedDampedOscNonstandardLagrangian_erratum_witness`: damped-oscillator comparison and erratum.
* `comparison_witnesses`: joint non-vacuity trajectory witnesses.

## Source correspondence

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
Section 5.5, `\subsection{Comparison to other Lagrangians}`, lines 1031–1139):

* Law of inertia (–, lines 1042–1078): `inertiaStandardLagrangian`,
  `inertiaNonstandardLagrangian`, `eulerLagrangeOp_inertiaStandardLagrangian`,
  `eulerLagrangeOp_inertiaNonstandardLagrangian`, `inertia_three_lagrangians_eom_iff`.
* Quadratic damping (–, lines 1080–1107):
  `quadDampingStandardLagrangian`, `quadDampingNonstandardLagrangian`,
  `quadDampingNonstandardLagrangian_eq_compLagrangian`,
  `eulerLagrangeOp_quadDampingStandardLagrangian`,
  `eulerLagrangeOp_quadDampingNonstandardLagrangian`, `quadDamping_three_lagrangians_eom_iff`.
* Damped oscillator (–, lines 1109–1138):
  `dampedOscStandardLagrangian`, `dampedOscNonstandardLagrangian`,
  `dampedOscNonstandardLagrangian_eq_inv_null`, `dampedOscNonstandardLagrangian_eq_compLagrangian`,
  `eulerLagrangeOp_dampedOscStandardLagrangian`, `eulerLagrangeOp_dampedOscNonstandardLagrangian`,
  `dampedOsc_three_lagrangians_eom_iff`.

## Formalization Notes

Read against `Paper_rd_zm_v20.tex` (`arXiv:2203.04470v2`,
Section 5.5, , lines 1121–1137):

* In  (lines 1122–1124), the printed numerator exponent uses position `x` instead of
  time `t`, writing `L_nsd[x', x, t] = exp(-β₀ x / 2) / (x' + (1 / 2) β₀ x)`, whereas lines
  1135–1137 state that `L_nsd(x', x, t)` is the reciprocal of
  `L_null(x', x, t) = c₃ (x' + (1 / 2) β₀ x) exp(β₀ t / 2)` for `c₃ = 1` and lines 1110–1112 state
  that `L_nsd` yields `x'' + β₀ x' + (1 / 4) β₀² x = 0`. Both fail for the printed formula at
  `β₀ = 2` (`printedDampedOscNonstandardLagrangian_erratum_witness`), while replacing `x` by `t` in
  the numerator exponent gives `dampedOscNonstandardLagrangian`, which satisfies both claims.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2203_04470

private lemma hasDerivAt_second_of_contDiffAt {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (deriv q) (iteratedDeriv 2 q t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((hq.derivWithin le_rfl).differentiableAt one_ne_zero).hasDerivAt

private lemma iteratedDeriv_two_exp_ne_zero (y : ℝ) : iteratedDeriv 2 Real.exp y ≠ 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]
  exact (Real.exp_pos _).ne'

private lemma iteratedDeriv_two_shift_inv {y : ℝ} (hy : y + 1 ≠ 0) :
    iteratedDeriv 2 (fun s : ℝ ↦ (s + 1)⁻¹) y = 2 / (y + 1) ^ 3 := by
  have hev : deriv (fun s : ℝ ↦ (s + 1)⁻¹) =ᶠ[𝓝 y] fun s : ℝ ↦ -((s + 1) ^ 2)⁻¹ := by
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually_ne hy] with s hs
    exact (((hasDerivAt_id' s).add_const (1 : ℝ)).fun_inv hs).congr_deriv (by ring) |>.deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  have hpow := (((hasDerivAt_id' y).add_const (1 : ℝ)).fun_pow 2).congr_deriv
    (show (2 : ℝ) * (y + 1) ^ (2 - 1) * 1 = 2 * (y + 1) by ring)
  exact ((hpow.fun_inv (pow_ne_zero 2 hy)).fun_neg).congr_deriv (by field_simp [hy]) |>.deriv

/-! ### 1. Law of Inertia: Standard, Non-Standard, and Null Lagrangians -/

section LawOfInertiaComparison

/-- Standard kinetic Lagrangian `(1 / 2) * v ^ 2` for Newton's law of inertia. -/
noncomputable def inertiaStandardLagrangian : ℝ × ℝ × ℝ → ℝ := fun z ↦ (1 / 2) * z.2.2 ^ 2

/-- Definitional unfolding of `inertiaStandardLagrangian`. -/
theorem inertiaStandardLagrangian_def (z : ℝ × ℝ × ℝ) :
    inertiaStandardLagrangian z = (1 / 2) * z.2.2 ^ 2 := (rfl)

@[simp, grind =]
theorem inertiaStandardLagrangian_apply (t x v : ℝ) :
    inertiaStandardLagrangian (t, x, v) = (1 / 2) * v ^ 2 := (rfl)

/-- Smoothness (`C^n`) of `inertiaStandardLagrangian` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_inertiaStandardLagrangian (n : WithTop ℕ∞) :
    ContDiff ℝ n inertiaStandardLagrangian := by
  have heq : inertiaStandardLagrangian = fun z : ℝ × ℝ × ℝ ↦ (1 / 2) * z.2.2 ^ 2 := rfl
  exact heq ▸ contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)

@[simp, grind =]
theorem lagMom_inertiaStandardLagrangian (t x v : ℝ) :
    lagMom inertiaStandardLagrangian t x v = v := by
  rw [lagMom_def]; simp only [inertiaStandardLagrangian_apply]
  exact (((hasDerivAt_id' v).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring) |>.deriv

@[simp, grind =]
theorem lagPosDeriv_inertiaStandardLagrangian (t x v : ℝ) :
    lagPosDeriv inertiaStandardLagrangian t x v = 0 := by simp [lagPosDeriv_def]

/-- Along any `C²` trajectory `q` at `t`, `eulerLagrangeOp inertiaStandardLagrangian q t` equals
`iteratedDeriv 2 q t`. -/
theorem eulerLagrangeOp_inertiaStandardLagrangian {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp inertiaStandardLagrangian q t = iteratedDeriv 2 q t := by
  have hm : HasDerivAt (fun s ↦ lagMom inertiaStandardLagrangian s (q s) (deriv q s))
      (iteratedDeriv 2 q t) t := by
    simpa only [lagMom_inertiaStandardLagrangian] using hasDerivAt_second_of_contDiffAt hq
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_inertiaStandardLagrangian, sub_zero]

/-- Vanishing of `eulerLagrangeOp inertiaStandardLagrangian` along a `C²` curve `q` at `t` is
equivalent to `iteratedDeriv 2 q t = 0`. -/
theorem eulerLagrangeOp_inertiaStandardLagrangian_eq_zero_iff {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp inertiaStandardLagrangian q t = 0 ↔ iteratedDeriv 2 q t = 0 := by
  rw [eulerLagrangeOp_inertiaStandardLagrangian hq]

/-- Reciprocal non-standard Lagrangian
`(C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * v - a₀ * x + C₂))⁻¹` for Newton's law of inertia. -/
noncomputable def inertiaNonstandardLagrangian (C₁ C₂ a₀ v₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂))⁻¹

/-- Definitional unfolding of `inertiaNonstandardLagrangian`. -/
theorem inertiaNonstandardLagrangian_def (C₁ C₂ a₀ v₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    inertiaNonstandardLagrangian C₁ C₂ a₀ v₀ z =
      (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂))⁻¹ := (rfl)

@[simp, grind =]
theorem inertiaNonstandardLagrangian_apply (C₁ C₂ a₀ v₀ t x v : ℝ) :
    inertiaNonstandardLagrangian C₁ C₂ a₀ v₀ (t, x, v) =
      (C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * v - a₀ * x + C₂))⁻¹ := (rfl)

/-- Local `C^n` regularity of `inertiaNonstandardLagrangian` away from denominator zeros. -/
theorem contDiffAt_inertiaNonstandardLagrangian (n : WithTop ℕ∞) {C₁ C₂ a₀ v₀ t x v : ℝ}
    (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0) (hden : (a₀ * t + v₀) * v - a₀ * x + C₂ ≠ 0) :
    ContDiffAt ℝ n (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) (t, x, v) := by
  have heq : inertiaNonstandardLagrangian C₁ C₂ a₀ v₀ = fun z : ℝ × ℝ × ℝ ↦
      (C₁ * (a₀ * z.1 + v₀) ^ 2 * ((a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂))⁻¹ := rfl
  rw [heq]
  have hA : ContDiffAt ℝ n (fun z : ℝ × ℝ × ℝ ↦ a₀ * z.1 + v₀) (t, x, v) :=
    (contDiffAt_const.mul contDiffAt_fst).add contDiffAt_const
  have hD : ContDiffAt ℝ n
      (fun z : ℝ × ℝ × ℝ ↦ (a₀ * z.1 + v₀) * z.2.2 - a₀ * z.2.1 + C₂) (t, x, v) :=
    ((hA.mul (contDiff_snd.comp contDiff_snd).contDiffAt).sub
      (contDiffAt_const.mul (contDiff_fst.comp contDiff_snd).contDiffAt)).add contDiffAt_const
  exact ((contDiffAt_const.mul (hA.pow 2)).mul hD).inv
    (mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hlin)) hden)

/-- Canonical momentum of `inertiaNonstandardLagrangian` away from denominator zeros. -/
theorem lagMom_inertiaNonstandardLagrangian {C₁ C₂ a₀ v₀ t x v : ℝ}
    (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0) (hden : (a₀ * t + v₀) * v - a₀ * x + C₂ ≠ 0) :
    lagMom (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) t x v =
      -(C₁ * (a₀ * t + v₀) * ((a₀ * t + v₀) * v - a₀ * x + C₂) ^ 2)⁻¹ := by
  rw [lagMom_def]; simp only [inertiaNonstandardLagrangian_apply]
  have hD := ((((hasDerivAt_id' v).const_mul (a₀ * t + v₀)).sub_const (a₀ * x)).add_const C₂
    |>.const_mul (C₁ * (a₀ * t + v₀) ^ 2)).fun_inv
    (mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hlin)) hden)
  exact (hD.congr_deriv (by field_simp [hC₁, hlin, hden])).deriv

/-- Position partial derivative of `inertiaNonstandardLagrangian` away from denominator zeros. -/
theorem lagPosDeriv_inertiaNonstandardLagrangian {C₁ C₂ a₀ v₀ t x v : ℝ}
    (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0) (hden : (a₀ * t + v₀) * v - a₀ * x + C₂ ≠ 0) :
    lagPosDeriv (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) t x v =
      a₀ / (C₁ * (a₀ * t + v₀) ^ 2 * ((a₀ * t + v₀) * v - a₀ * x + C₂) ^ 2) := by
  rw [lagPosDeriv_def]; simp only [inertiaNonstandardLagrangian_apply]
  have hD := (((hasDerivAt_const x ((a₀ * t + v₀) * v)).fun_sub
    ((hasDerivAt_id' x).const_mul a₀)).add_const C₂ |>.const_mul (C₁ * (a₀ * t + v₀) ^ 2)).fun_inv
    (mul_ne_zero (mul_ne_zero hC₁ (pow_ne_zero 2 hlin)) hden)
  exact (hD.congr_deriv (by field_simp [hC₁, hlin, hden]; ring)).deriv

/-- Explicit Euler–Lagrange formula for `inertiaNonstandardLagrangian` along a `C²` curve `q` at
`t` with nonzero `C₁`, `a₀ * t + v₀`, and `(a₀ * t + v₀) * deriv q t - a₀ * q t + C₂`. -/
theorem eulerLagrangeOp_inertiaNonstandardLagrangian {C₁ C₂ a₀ v₀ : ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0)
    (hden : (a₀ * t + v₀) * deriv q t - a₀ * q t + C₂ ≠ 0) :
    eulerLagrangeOp (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) q t =
      2 * iteratedDeriv 2 q t / (C₁ * ((a₀ * t + v₀) * deriv q t - a₀ * q t + C₂) ^ 3) := by
  let A : ℝ → ℝ := fun s ↦ a₀ * s + v₀
  let D : ℝ → ℝ := fun s ↦ (a₀ * s + v₀) * deriv q s - a₀ * q s + C₂
  have hA_cont : ContinuousAt A t := (continuousAt_const.mul continuousAt_id).add continuousAt_const
  have hD_cont : ContinuousAt D t :=
    ((hA_cont.mul (hq.derivWithin (m := 1) le_rfl).continuousAt).sub
      (continuousAt_const.mul hq.continuousAt)).add continuousAt_const
  have hmom_ev : (fun s ↦ lagMom (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) s (q s) (deriv q s))
      =ᶠ[𝓝 t] fun s ↦ -(C₁ * A s * D s ^ 2)⁻¹ := by
    filter_upwards [hA_cont.eventually_ne hlin, hD_cont.eventually_ne hden] with s hsA hsD
    exact lagMom_inertiaNonstandardLagrangian hC₁ hsA hsD
  have hA_d : HasDerivAt A a₀ t :=
    (((hasDerivAt_id' t).const_mul a₀).add_const v₀).congr_deriv (by ring)
  have hD_d : HasDerivAt D (A t * iteratedDeriv 2 q t) t :=
    (((hA_d.fun_mul (hasDerivAt_second_of_contDiffAt hq)).fun_sub
      ((hq.differentiableAt two_ne_zero).hasDerivAt.const_mul a₀)).add_const C₂).congr_deriv
      (by ring)
  have hH_d : HasDerivAt (fun s ↦ C₁ * A s * D s ^ 2)
      (C₁ * a₀ * D t ^ 2 + 2 * C₁ * A t ^ 2 * D t * iteratedDeriv 2 q t) t :=
    ((hA_d.const_mul C₁).fun_mul (hD_d.fun_pow 2)).congr_deriv (by ring)
  have hH_ne : C₁ * A t * D t ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero hC₁ hlin) (pow_ne_zero 2 hden)
  have hm_d := ((hH_d.fun_inv hH_ne).fun_neg).congr_deriv
    (show -(-(C₁ * a₀ * D t ^ 2 + 2 * C₁ * A t ^ 2 * D t * iteratedDeriv 2 q t) /
      (C₁ * A t * D t ^ 2) ^ 2) =
      (C₁ * a₀ * D t ^ 2 + 2 * C₁ * A t ^ 2 * D t * iteratedDeriv 2 q t) /
        (C₁ * A t * D t ^ 2) ^ 2 by ring)
  rw [eulerLagrangeOp_def, hmom_ev.deriv_eq, hm_d.deriv,
    lagPosDeriv_inertiaNonstandardLagrangian hC₁ hlin hden]
  dsimp only [A, D]; field_simp [hC₁, hlin, hden]; ring

/-- Vanishing of `eulerLagrangeOp (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀)` along a `C²` curve
`q` at `t` (with nonzero `C₁`, `a₀ * t + v₀`, and denominator) is equivalent to
`iteratedDeriv 2 q t = 0`. -/
theorem eulerLagrangeOp_inertiaNonstandardLagrangian_eq_zero_iff {C₁ C₂ a₀ v₀ : ℝ} {q : ℝ → ℝ}
    {t : ℝ} (hq : ContDiffAt ℝ 2 q t) (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0)
    (hden : (a₀ * t + v₀) * deriv q t - a₀ * q t + C₂ ≠ 0) :
    eulerLagrangeOp (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) q t = 0 ↔
      iteratedDeriv 2 q t = 0 := by
  rw [eulerLagrangeOp_inertiaNonstandardLagrangian hq hC₁ hlin hden, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hC₁ (pow_ne_zero 3 hden)), mul_eq_zero, or_iff_right two_ne_zero]

/-- Three-way Lagrangian comparison for Newton's law of inertia relating
`inertiaStandardLagrangian`, `inertiaNonstandardLagrangian`, and
`compLagrangian F (inertiaNullLagrangian c₁)`. -/
theorem inertia_three_lagrangians_eom_iff {c₁ C₁ C₂ a₀ v₀ : ℝ} {F : ℝ → ℝ} {q : ℝ → ℝ} {t : ℝ}
    (hc₁ : c₁ ≠ 0) (hC₁ : C₁ ≠ 0) (hlin : a₀ * t + v₀ ≠ 0)
    (hden : (a₀ * t + v₀) * deriv q t - a₀ * q t + C₂ ≠ 0) (hq : ContDiffAt ℝ 2 q t)
    (hF : ContDiffAt ℝ 2 F (inertiaNullLagrangian c₁ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (inertiaNullLagrangian c₁ (t, q t, deriv q t)) ≠ 0) :
    (eulerLagrangeOp inertiaStandardLagrangian q t = 0 ↔ iteratedDeriv 2 q t = 0) ∧
      (eulerLagrangeOp (inertiaNonstandardLagrangian C₁ C₂ a₀ v₀) q t = 0 ↔
        iteratedDeriv 2 q t = 0) ∧
      (eulerLagrangeOp (compLagrangian F (inertiaNullLagrangian c₁)) q t = 0 ↔
        iteratedDeriv 2 q t = 0) :=
  ⟨eulerLagrangeOp_inertiaStandardLagrangian_eq_zero_iff hq,
    eulerLagrangeOp_inertiaNonstandardLagrangian_eq_zero_iff hq hC₁ hlin hden,
    eulerLagrangeOp_compLagrangian_inertia_eq_zero_iff hc₁ hq hF hF''⟩

end LawOfInertiaComparison

/-! ### 2. Quadratic Damping: Standard, Non-Standard, and Null Lagrangians -/

section QuadDampingComparison

/-- Standard Jacobi-last-multiplier Lagrangian `(1 / 2) * v ^ 2 * exp(2 * α₀ * x)` for
`q'' + α₀ (q')² = 0`. -/
noncomputable def quadDampingStandardLagrangian (α₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (1 / 2) * z.2.2 ^ 2 * Real.exp (2 * α₀ * z.2.1)

/-- Definitional unfolding of `quadDampingStandardLagrangian`. -/
theorem quadDampingStandardLagrangian_def (α₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    quadDampingStandardLagrangian α₀ z = (1 / 2) * z.2.2 ^ 2 * Real.exp (2 * α₀ * z.2.1) := (rfl)

@[simp, grind =]
theorem quadDampingStandardLagrangian_apply (α₀ t x v : ℝ) :
    quadDampingStandardLagrangian α₀ (t, x, v) = (1 / 2) * v ^ 2 * Real.exp (2 * α₀ * x) := (rfl)

/-- Smoothness (`C^n`) of `quadDampingStandardLagrangian α₀` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_quadDampingStandardLagrangian (n : WithTop ℕ∞) (α₀ : ℝ) :
    ContDiff ℝ n (quadDampingStandardLagrangian α₀) := by
  have heq : quadDampingStandardLagrangian α₀ =
      fun z : ℝ × ℝ × ℝ ↦ (1 / 2) * z.2.2 ^ 2 * Real.exp (2 * α₀ * z.2.1) := rfl
  exact heq ▸ (contDiff_const.mul ((contDiff_snd.comp contDiff_snd).pow 2)).mul
    (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd)))

@[simp, grind =]
theorem lagMom_quadDampingStandardLagrangian (α₀ t x v : ℝ) :
    lagMom (quadDampingStandardLagrangian α₀) t x v = v * Real.exp (2 * α₀ * x) := by
  rw [lagMom_def]; simp only [quadDampingStandardLagrangian_apply]
  exact ((((hasDerivAt_id' v).fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const
    (Real.exp (2 * α₀ * x))).congr_deriv (by ring) |>.deriv

@[simp, grind =]
theorem lagPosDeriv_quadDampingStandardLagrangian (α₀ t x v : ℝ) :
    lagPosDeriv (quadDampingStandardLagrangian α₀) t x v = α₀ * v ^ 2 * Real.exp (2 * α₀ * x) := by
  rw [lagPosDeriv_def]; simp only [quadDampingStandardLagrangian_apply]
  exact ((((hasDerivAt_id' x).const_mul (2 * α₀)).exp).const_mul
    ((1 / 2 : ℝ) * v ^ 2)).congr_deriv (by ring) |>.deriv

/-- Explicit Euler–Lagrange formula for `quadDampingStandardLagrangian` along a `C²` curve `q`. -/
theorem eulerLagrangeOp_quadDampingStandardLagrangian (α₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp (quadDampingStandardLagrangian α₀) q t =
      constCoeffDissipativeOp α₀ 0 0 q t * Real.exp (2 * α₀ * q t) := by
  have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
  have hexp : HasDerivAt (fun s ↦ Real.exp (2 * α₀ * q s))
      (2 * α₀ * deriv q t * Real.exp (2 * α₀ * q t)) t :=
    ((hq1.const_mul (2 * α₀)).exp).congr_deriv (by ring)
  have hm : HasDerivAt (fun s ↦ lagMom (quadDampingStandardLagrangian α₀) s (q s) (deriv q s))
      ((iteratedDeriv 2 q t + 2 * α₀ * (deriv q t) ^ 2) * Real.exp (2 * α₀ * q t)) t := by
    simp only [lagMom_quadDampingStandardLagrangian]
    exact ((hasDerivAt_second_of_contDiffAt hq).fun_mul hexp).congr_deriv (by ring)
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_quadDampingStandardLagrangian,
    constCoeffDissipativeOp_apply]
  ring

/-- Vanishing of `eulerLagrangeOp (quadDampingStandardLagrangian α₀)` along a `C²` curve `q` at `t`
is equivalent to `constCoeffDissipativeOp α₀ 0 0 q t = 0`. -/
theorem eulerLagrangeOp_quadDampingStandardLagrangian_eq_zero_iff (α₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp (quadDampingStandardLagrangian α₀) q t = 0 ↔
      constCoeffDissipativeOp α₀ 0 0 q t = 0 := by
  rw [eulerLagrangeOp_quadDampingStandardLagrangian α₀ hq, mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne']

/-- Reciprocal non-standard Lagrangian `(v * exp(α₀ * x) + 1)⁻¹` for `q'' + α₀ (q')² = 0`. -/
noncomputable def quadDampingNonstandardLagrangian (α₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (z.2.2 * Real.exp (α₀ * z.2.1) + 1)⁻¹

/-- Definitional unfolding of `quadDampingNonstandardLagrangian`. -/
theorem quadDampingNonstandardLagrangian_def (α₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    quadDampingNonstandardLagrangian α₀ z = (z.2.2 * Real.exp (α₀ * z.2.1) + 1)⁻¹ := (rfl)

@[simp, grind =]
theorem quadDampingNonstandardLagrangian_apply (α₀ t x v : ℝ) :
    quadDampingNonstandardLagrangian α₀ (t, x, v) = (v * Real.exp (α₀ * x) + 1)⁻¹ := (rfl)

/-- `quadDampingNonstandardLagrangian α₀` is `quadDampingNullLagrangian 1 α₀` post-composed with
`s ↦ (s + 1)⁻¹`. -/
theorem quadDampingNonstandardLagrangian_eq_compLagrangian (α₀ : ℝ) :
    quadDampingNonstandardLagrangian α₀ =
      compLagrangian (fun s ↦ (s + 1)⁻¹) (quadDampingNullLagrangian 1 α₀) := by
  ext ⟨t, x, v⟩; simp

/-- Local `C^n` regularity of `quadDampingNonstandardLagrangian α₀` away from denominator zero. -/
theorem contDiffAt_quadDampingNonstandardLagrangian (n : WithTop ℕ∞) {α₀ t x v : ℝ}
    (hden : v * Real.exp (α₀ * x) + 1 ≠ 0) :
    ContDiffAt ℝ n (quadDampingNonstandardLagrangian α₀) (t, x, v) := by
  rw [quadDampingNonstandardLagrangian_eq_compLagrangian]
  exact contDiffAt_compLagrangian ((contDiffAt_id.add contDiffAt_const).inv (by simpa using hden))
    (contDiff_quadDampingNullLagrangian n 1 α₀).contDiffAt

/-- Explicit Euler–Lagrange formula for `quadDampingNonstandardLagrangian` along a `C²` curve `q`
away from `deriv q t * Real.exp (α₀ * q t) + 1 = 0`. -/
theorem eulerLagrangeOp_quadDampingNonstandardLagrangian (α₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hden : deriv q t * Real.exp (α₀ * q t) + 1 ≠ 0) :
    eulerLagrangeOp (quadDampingNonstandardLagrangian α₀) q t =
      2 * Real.exp (2 * α₀ * q t) * constCoeffDissipativeOp α₀ 0 0 q t /
        (deriv q t * Real.exp (α₀ * q t) + 1) ^ 3 := by
  have hLz : quadDampingNullLagrangian 1 α₀ (t, q t, deriv q t) =
      deriv q t * Real.exp (α₀ * q t) := by simp
  have hF : ContDiffAt ℝ 2 (fun s : ℝ ↦ (s + 1)⁻¹)
      (quadDampingNullLagrangian 1 α₀ (t, q t, deriv q t)) :=
    (contDiffAt_id.add contDiffAt_const).inv (by simpa [hLz] using hden)
  have hmom : lagMom (quadDampingNullLagrangian 1 α₀) t (q t) (deriv q t) =
      Real.exp (α₀ * q t) := by simp [quadDampingNullLagrangian_eq_genNullLagrangian]
  rw [quadDampingNonstandardLagrangian_eq_compLagrangian,
    eulerLagrangeOp_compLagrangian_of_isNullLagrangianOn hq
      (contDiff_quadDampingNullLagrangian 2 1 α₀).contDiffAt hF
      (isNullLagrangian_quadDampingNullLagrangian 1 α₀) (mem_univ _),
    hmom, iteratedDeriv_two_shift_inv (by simpa [hLz] using hden),
    (hasDerivAt_quadDampingNullLagrangian 1 α₀ hq).deriv, hLz]
  have hexp_sq : Real.exp (α₀ * q t) * Real.exp (α₀ * q t) = Real.exp (2 * α₀ * q t) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination 2 * constCoeffDissipativeOp α₀ 0 0 q t /
    (deriv q t * Real.exp (α₀ * q t) + 1) ^ 3 * hexp_sq

/-- Vanishing of `eulerLagrangeOp (quadDampingNonstandardLagrangian α₀)` along a `C²` curve `q` at
`t` away from denominator zero is equivalent to `constCoeffDissipativeOp α₀ 0 0 q t = 0`. -/
theorem eulerLagrangeOp_quadDampingNonstandardLagrangian_eq_zero_iff (α₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hden : deriv q t * Real.exp (α₀ * q t) + 1 ≠ 0) :
    eulerLagrangeOp (quadDampingNonstandardLagrangian α₀) q t = 0 ↔
      constCoeffDissipativeOp α₀ 0 0 q t = 0 := by
  rw [eulerLagrangeOp_quadDampingNonstandardLagrangian α₀ hq hden, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 3 hden), mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (Real.exp_pos _).ne')]

/-- Three-way Lagrangian comparison for quadratic damping relating `quadDampingStandardLagrangian`,
`quadDampingNonstandardLagrangian`, and `compLagrangian F (quadDampingNullLagrangian c₂ α₀)`. -/
theorem quadDamping_three_lagrangians_eom_iff {c₂ : ℝ} (hc₂ : c₂ ≠ 0) (α₀ : ℝ) {F : ℝ → ℝ}
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hden : deriv q t * Real.exp (α₀ * q t) + 1 ≠ 0)
    (hF : ContDiffAt ℝ 2 F (quadDampingNullLagrangian c₂ α₀ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (quadDampingNullLagrangian c₂ α₀ (t, q t, deriv q t)) ≠ 0) :
    (eulerLagrangeOp (quadDampingStandardLagrangian α₀) q t = 0 ↔
        constCoeffDissipativeOp α₀ 0 0 q t = 0) ∧
      (eulerLagrangeOp (quadDampingNonstandardLagrangian α₀) q t = 0 ↔
        constCoeffDissipativeOp α₀ 0 0 q t = 0) ∧
      (eulerLagrangeOp (compLagrangian F (quadDampingNullLagrangian c₂ α₀)) q t = 0 ↔
        constCoeffDissipativeOp α₀ 0 0 q t = 0) :=
  ⟨eulerLagrangeOp_quadDampingStandardLagrangian_eq_zero_iff α₀ hq,
    eulerLagrangeOp_quadDampingNonstandardLagrangian_eq_zero_iff α₀ hq hden,
    eulerLagrangeOp_compLagrangian_quadDampingNull_eq_zero_iff hc₂ α₀ hq hF hF''⟩

end QuadDampingComparison

/-! ### 3. Damped Harmonic Oscillator: Standard, Non-Standard, Null, and Erratum Disproof -/

section DampedOscComparison

/-- Standard Caldirola–Kanai-type Lagrangian
`(1 / 2) * (v ^ 2 - (1 / 4) * β₀ ^ 2 * x ^ 2) * exp(β₀ * t)`
for `q'' + β₀ q' + (β₀² / 4) q = 0`. -/
noncomputable def dampedOscStandardLagrangian (β₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ (1 / 2) * (z.2.2 ^ 2 - (1 / 4) * β₀ ^ 2 * z.2.1 ^ 2) * Real.exp (β₀ * z.1)

/-- Definitional unfolding of `dampedOscStandardLagrangian`. -/
theorem dampedOscStandardLagrangian_def (β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    dampedOscStandardLagrangian β₀ z =
      (1 / 2) * (z.2.2 ^ 2 - (1 / 4) * β₀ ^ 2 * z.2.1 ^ 2) * Real.exp (β₀ * z.1) := (rfl)

@[simp, grind =]
theorem dampedOscStandardLagrangian_apply (β₀ t x v : ℝ) :
    dampedOscStandardLagrangian β₀ (t, x, v) =
      (1 / 2) * (v ^ 2 - (1 / 4) * β₀ ^ 2 * x ^ 2) * Real.exp (β₀ * t) := (rfl)

/-- Smoothness (`C^n`) of `dampedOscStandardLagrangian β₀` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_dampedOscStandardLagrangian (n : WithTop ℕ∞) (β₀ : ℝ) :
    ContDiff ℝ n (dampedOscStandardLagrangian β₀) := by
  have heq : dampedOscStandardLagrangian β₀ = fun z : ℝ × ℝ × ℝ ↦
      (1 / 2) * (z.2.2 ^ 2 - (1 / 4) * β₀ ^ 2 * z.2.1 ^ 2) * Real.exp (β₀ * z.1) := rfl
  exact heq ▸ (contDiff_const.mul (((contDiff_snd.comp contDiff_snd).pow 2).sub
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2)))).mul
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst))

@[simp, grind =]
theorem lagMom_dampedOscStandardLagrangian (β₀ t x v : ℝ) :
    lagMom (dampedOscStandardLagrangian β₀) t x v = v * Real.exp (β₀ * t) := by
  rw [lagMom_def]; simp only [dampedOscStandardLagrangian_apply]
  exact (((((hasDerivAt_id' v).fun_pow 2).sub_const ((1 / 4 : ℝ) * β₀ ^ 2 * x ^ 2)).const_mul
    (1 / 2 : ℝ)).mul_const (Real.exp (β₀ * t))).congr_deriv (by ring) |>.deriv

@[simp, grind =]
theorem lagPosDeriv_dampedOscStandardLagrangian (β₀ t x v : ℝ) :
    lagPosDeriv (dampedOscStandardLagrangian β₀) t x v =
      -(1 / 4) * β₀ ^ 2 * x * Real.exp (β₀ * t) := by
  rw [lagPosDeriv_def]; simp only [dampedOscStandardLagrangian_apply]
  exact ((((hasDerivAt_const x (v ^ 2)).fun_sub
    (((hasDerivAt_id' x).fun_pow 2).const_mul ((1 / 4 : ℝ) * β₀ ^ 2))).const_mul
    (1 / 2 : ℝ)).mul_const (Real.exp (β₀ * t))).congr_deriv (by ring) |>.deriv

/-- Explicit Euler–Lagrange formula for `dampedOscStandardLagrangian` along a `C²` curve `q`. -/
theorem eulerLagrangeOp_dampedOscStandardLagrangian (β₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp (dampedOscStandardLagrangian β₀) q t =
      constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t * Real.exp (β₀ * t) := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (β₀ * s)) (β₀ * Real.exp (β₀ * t)) t :=
    (((hasDerivAt_id' t).const_mul β₀).exp).congr_deriv (by ring)
  have hm : HasDerivAt (fun s ↦ lagMom (dampedOscStandardLagrangian β₀) s (q s) (deriv q s))
      ((iteratedDeriv 2 q t + β₀ * deriv q t) * Real.exp (β₀ * t)) t := by
    simp only [lagMom_dampedOscStandardLagrangian]
    exact ((hasDerivAt_second_of_contDiffAt hq).fun_mul hexp).congr_deriv (by ring)
  rw [eulerLagrangeOp_eq_of_hasDerivAt hm, lagPosDeriv_dampedOscStandardLagrangian,
    constCoeffDissipativeOp_apply]
  ring

/-- Vanishing of `eulerLagrangeOp (dampedOscStandardLagrangian β₀)` along a `C²` curve `q` at `t`
is equivalent to `constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0`. -/
theorem eulerLagrangeOp_dampedOscStandardLagrangian_eq_zero_iff (β₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) :
    eulerLagrangeOp (dampedOscStandardLagrangian β₀) q t = 0 ↔
      constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0 := by
  rw [eulerLagrangeOp_dampedOscStandardLagrangian β₀ hq, mul_eq_zero,
    or_iff_left (Real.exp_pos _).ne']

/-- Repaired reciprocal non-standard Lagrangian `exp(-(β₀ / 2) * t) / (v + (1 / 2) * β₀ * x)`
for `q'' + β₀ q' + (β₀² / 4) q = 0`. -/
noncomputable def dampedOscNonstandardLagrangian (β₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ Real.exp (-(β₀ / 2) * z.1) / (z.2.2 + (1 / 2) * β₀ * z.2.1)

/-- Definitional unfolding of `dampedOscNonstandardLagrangian`. -/
theorem dampedOscNonstandardLagrangian_def (β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    dampedOscNonstandardLagrangian β₀ z =
      Real.exp (-(β₀ / 2) * z.1) / (z.2.2 + (1 / 2) * β₀ * z.2.1) := (rfl)

@[simp, grind =]
theorem dampedOscNonstandardLagrangian_apply (β₀ t x v : ℝ) :
    dampedOscNonstandardLagrangian β₀ (t, x, v) =
      Real.exp (-(β₀ / 2) * t) / (v + (1 / 2) * β₀ * x) := (rfl)

/-- Pointwise reciprocal identity between `dampedOscNonstandardLagrangian β₀` and
`dampedOscNullLagrangian 1 β₀`. -/
theorem dampedOscNonstandardLagrangian_eq_inv_null (β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    dampedOscNonstandardLagrangian β₀ z = (dampedOscNullLagrangian 1 β₀ z)⁻¹ := by
  rcases z with ⟨t, x, v⟩
  rw [dampedOscNonstandardLagrangian_apply, dampedOscNullLagrangian_apply, one_mul,
    show -(β₀ / 2) * t = -((β₀ / 2) * t) by ring, Real.exp_neg,
    show (1 / 2 : ℝ) * β₀ * x = (β₀ / 2) * x by ring, div_eq_mul_inv, mul_inv, mul_comm]

/-- Function-level composition identity: `dampedOscNonstandardLagrangian β₀` equals
`compLagrangian Inv.inv (dampedOscNullLagrangian 1 β₀)`. -/
theorem dampedOscNonstandardLagrangian_eq_compLagrangian (β₀ : ℝ) :
    dampedOscNonstandardLagrangian β₀ = compLagrangian Inv.inv (dampedOscNullLagrangian 1 β₀) :=
  funext (dampedOscNonstandardLagrangian_eq_inv_null β₀)

/-- Local `C^n` regularity of `dampedOscNonstandardLagrangian β₀` away from denominator zero. -/
theorem contDiffAt_dampedOscNonstandardLagrangian (n : WithTop ℕ∞) {β₀ t x v : ℝ}
    (hden : v + (1 / 2) * β₀ * x ≠ 0) :
    ContDiffAt ℝ n (dampedOscNonstandardLagrangian β₀) (t, x, v) := by
  rw [dampedOscNonstandardLagrangian_eq_compLagrangian]
  have hLz : dampedOscNullLagrangian 1 β₀ (t, x, v) ≠ 0 := by
    rw [dampedOscNullLagrangian_apply, one_mul, show (β₀ / 2) * x = (1 / 2) * β₀ * x by ring]
    exact mul_ne_zero hden (Real.exp_pos _).ne'
  exact contDiffAt_compLagrangian (contDiffAt_inv ℝ hLz)
    (contDiff_dampedOscNullLagrangian n 1 β₀).contDiffAt

/-- Explicit Euler–Lagrange formula for `dampedOscNonstandardLagrangian` along a `C²` curve `q`
away from `deriv q t + (1 / 2) * β₀ * q t = 0`. -/
theorem eulerLagrangeOp_dampedOscNonstandardLagrangian (β₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hden : deriv q t + (1 / 2) * β₀ * q t ≠ 0) :
    eulerLagrangeOp (dampedOscNonstandardLagrangian β₀) q t =
      2 * Real.exp (-(β₀ / 2) * t) * constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t /
        (deriv q t + (1 / 2) * β₀ * q t) ^ 3 := by
  have hA : deriv q t + (β₀ / 2) * q t = deriv q t + (1 / 2) * β₀ * q t := by ring
  have hLz : dampedOscNullLagrangian 1 β₀ (t, q t, deriv q t) =
      (deriv q t + (1 / 2) * β₀ * q t) * Real.exp ((β₀ / 2) * t) := by simp [hA]
  have hL0 : dampedOscNullLagrangian 1 β₀ (t, q t, deriv q t) ≠ 0 :=
    hLz ▸ mul_ne_zero hden (Real.exp_pos _).ne'
  have hmom : lagMom (dampedOscNullLagrangian 1 β₀) t (q t) (deriv q t) =
      Real.exp ((β₀ / 2) * t) := by simp [dampedOscNullLagrangian_eq_genNullLagrangian]
  have hEL0 : eulerLagrangeOp (dampedOscNullLagrangian 1 β₀) q t = 0 :=
    isNullLagrangian_dampedOscNullLagrangian 1 β₀ q t hq (mem_univ _)
  rw [dampedOscNonstandardLagrangian_eq_compLagrangian,
    eulerLagrangeOp_compLagrangian_inv hq (contDiff_dampedOscNullLagrangian 2 1 β₀).contDiffAt hL0,
    hEL0, zero_div, sub_zero, hmom, (hasDerivAt_dampedOscNullLagrangian 1 β₀ hq).deriv, hLz]
  set E := Real.exp ((β₀ / 2) * t)
  have hE_ne : E ≠ 0 := (Real.exp_pos _).ne'
  have hE_inv : Real.exp (-(β₀ / 2) * t) = E⁻¹ := by
    dsimp only [E]; rw [show -(β₀ / 2) * t = -((β₀ / 2) * t) by ring, Real.exp_neg]
  rw [hE_inv]; field_simp [hden, hE_ne]

/-- Vanishing of `eulerLagrangeOp (dampedOscNonstandardLagrangian β₀)` along a `C²` curve `q` at `t`
away from denominator zero is equivalent to `constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0`. -/
theorem eulerLagrangeOp_dampedOscNonstandardLagrangian_eq_zero_iff (β₀ : ℝ) {q : ℝ → ℝ} {t : ℝ}
    (hq : ContDiffAt ℝ 2 q t) (hden : deriv q t + (1 / 2) * β₀ * q t ≠ 0) :
    eulerLagrangeOp (dampedOscNonstandardLagrangian β₀) q t = 0 ↔
      constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0 := by
  rw [dampedOscNonstandardLagrangian_eq_compLagrangian]
  have hLz : dampedOscNullLagrangian 1 β₀ (t, q t, deriv q t) ≠ 0 := by
    rw [dampedOscNullLagrangian_apply, one_mul, show (β₀ / 2) * q t = (1 / 2) * β₀ * q t by ring]
    exact mul_ne_zero hden (Real.exp_pos _).ne'
  have hF'' : iteratedDeriv 2 Inv.inv (dampedOscNullLagrangian 1 β₀ (t, q t, deriv q t)) ≠ 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_inv']
    set y := dampedOscNullLagrangian 1 β₀ (t, q t, deriv q t)
    have hpow := ((hasDerivAt_id' y).fun_pow 2).congr_deriv
      (show (2 : ℝ) * y ^ (2 - 1) * 1 = 2 * y by ring)
    have hd := ((hpow.fun_inv (pow_ne_zero 2 hLz)).fun_neg).congr_deriv
      (show -(-(2 * y) / (y ^ 2) ^ 2) = 2 / y ^ 3 by field_simp [hLz])
    exact hd.deriv ▸ div_ne_zero two_ne_zero (pow_ne_zero 3 hLz)
  exact eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff one_ne_zero β₀ hq
    (contDiffAt_inv ℝ hLz) hF''

/-- Three-way Lagrangian comparison for the damped harmonic oscillator relating
`dampedOscStandardLagrangian`, `dampedOscNonstandardLagrangian`, and
`compLagrangian F (dampedOscNullLagrangian c₃ β₀)`. -/
theorem dampedOsc_three_lagrangians_eom_iff {c₃ : ℝ} (hc₃ : c₃ ≠ 0) (β₀ : ℝ) {F : ℝ → ℝ}
    {q : ℝ → ℝ} {t : ℝ} (hq : ContDiffAt ℝ 2 q t)
    (hden : deriv q t + (1 / 2) * β₀ * q t ≠ 0)
    (hF : ContDiffAt ℝ 2 F (dampedOscNullLagrangian c₃ β₀ (t, q t, deriv q t)))
    (hF'' : iteratedDeriv 2 F (dampedOscNullLagrangian c₃ β₀ (t, q t, deriv q t)) ≠ 0) :
    (eulerLagrangeOp (dampedOscStandardLagrangian β₀) q t = 0 ↔
        constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0) ∧
      (eulerLagrangeOp (dampedOscNonstandardLagrangian β₀) q t = 0 ↔
        constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0) ∧
      (eulerLagrangeOp (compLagrangian F (dampedOscNullLagrangian c₃ β₀)) q t = 0 ↔
        constCoeffDissipativeOp 0 β₀ (β₀ ^ 2 / 4) q t = 0) :=
  ⟨eulerLagrangeOp_dampedOscStandardLagrangian_eq_zero_iff β₀ hq,
    eulerLagrangeOp_dampedOscNonstandardLagrangian_eq_zero_iff β₀ hq hden,
    eulerLagrangeOp_compLagrangian_dampedOscNull_eq_zero_iff hc₃ β₀ hq hF hF''⟩

/-- As-printed damped-oscillator reciprocal expression
`exp(-(β₀ / 2) * x) / (v + (1 / 2) * β₀ * x)` with position `x = z.2.1` in the numerator exponent.
-/
noncomputable def printedDampedOscNonstandardLagrangian (β₀ : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun z ↦ Real.exp (-(β₀ / 2) * z.2.1) / (z.2.2 + (1 / 2) * β₀ * z.2.1)

/-- Definitional unfolding of `printedDampedOscNonstandardLagrangian`. -/
theorem printedDampedOscNonstandardLagrangian_def (β₀ : ℝ) (z : ℝ × ℝ × ℝ) :
    printedDampedOscNonstandardLagrangian β₀ z =
      Real.exp (-(β₀ / 2) * z.2.1) / (z.2.2 + (1 / 2) * β₀ * z.2.1) := (rfl)

@[simp, grind =]
theorem printedDampedOscNonstandardLagrangian_apply (β₀ t x v : ℝ) :
    printedDampedOscNonstandardLagrangian β₀ (t, x, v) =
      Real.exp (-(β₀ / 2) * x) / (v + (1 / 2) * β₀ * x) := (rfl)

/-- Disproof of both stated properties for `printedDampedOscNonstandardLagrangian` at `β₀ = 2`
along the exact damped-oscillator solution `q s = s * Real.exp (-s)`: `q` solves the damped
oscillator equation with nonvanishing denominator everywhere, yet the printed formula disagrees with
`(dampedOscNullLagrangian 1 2)⁻¹` at `(1, 0, 1)` and has `eulerLagrangeOp = 1 ≠ 0` at `t = 0`. -/
theorem printedDampedOscNonstandardLagrangian_erratum_witness :
    let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
    (∀ t : ℝ, constCoeffDissipativeOp 0 2 (2 ^ 2 / 4) q t = 0) ∧
      (∀ t : ℝ, deriv q t + (1 / 2) * 2 * q t ≠ 0) ∧
      printedDampedOscNonstandardLagrangian 2 (1, 0, 1) ≠
        (dampedOscNullLagrangian 1 2 (1, 0, 1))⁻¹ ∧
      eulerLagrangeOp (printedDampedOscNonstandardLagrangian 2) q 0 = 1 ∧
      eulerLagrangeOp (printedDampedOscNonstandardLagrangian 2) q 0 ≠ 0 := by
  dsimp only
  let q : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  have hq1 : ∀ s : ℝ, HasDerivAt q ((1 - s) * Real.exp (-s)) s := fun s ↦
    ((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).fun_neg.exp)).congr_deriv (by ring)
  have hq'_fn : deriv q = fun s ↦ (1 - s) * Real.exp (-s) := funext fun s ↦ (hq1 s).deriv
  have heom : ∀ t : ℝ, constCoeffDissipativeOp 0 2 (2 ^ 2 / 4) q t = 0 := by
    simpa [show (2 : ℝ) ^ 2 / 4 = 1 by norm_num] using dampedOscNull_witness.2.2.1
  have hsum : ∀ s : ℝ, deriv q s + (1 / 2) * 2 * q s = Real.exp (-s) := fun s ↦ by
    rw [hq'_fn]; dsimp only [q]; ring
  have hden : ∀ t : ℝ, deriv q t + (1 / 2) * 2 * q t ≠ 0 := fun t ↦
    hsum t ▸ (Real.exp_pos _).ne'
  have hne_inv : printedDampedOscNonstandardLagrangian 2 (1, 0, 1) ≠
      (dampedOscNullLagrangian 1 2 (1, 0, 1))⁻¹ := by
    rw [printedDampedOscNonstandardLagrangian_apply, dampedOscNullLagrangian_apply]; norm_num
  have hmom_curve : (fun s ↦
        lagMom (printedDampedOscNonstandardLagrangian 2) s (q s) (deriv q s)) =
      fun s ↦ -Real.exp (2 * s - q s) := by
    ext s; rw [lagMom_def]
    have hden_s : deriv q s + q s = Real.exp (-s) := by simpa using hsum s
    have hfun : (fun w ↦ printedDampedOscNonstandardLagrangian 2 (s, q s, w)) =
        fun w ↦ Real.exp (-q s) * (w + q s)⁻¹ := by
      ext w; rw [printedDampedOscNonstandardLagrangian_apply, div_eq_mul_inv]; congr 2 <;> ring
    rw [hfun]
    have hd_w := ((((hasDerivAt_id' (deriv q s)).add_const (q s)).fun_inv
      (hden_s ▸ (Real.exp_pos _).ne')).const_mul (Real.exp (-q s))).congr_deriv
      (show Real.exp (-q s) * (-1 / (deriv q s + q s) ^ 2) =
        -(Real.exp (-q s) / (deriv q s + q s) ^ 2) by ring)
    rw [hd_w.deriv, hden_s, show Real.exp (-s) ^ 2 = Real.exp (-2 * s) by
      rw [sq, ← Real.exp_add]; ring_nf, ← Real.exp_sub]
    congr 2; ring
  have hm0 : HasDerivAt (fun s ↦
        lagMom (printedDampedOscNonstandardLagrangian 2) s (q s) (deriv q s)) (-1) 0 := by
    rw [hmom_curve]
    have harg : HasDerivAt (fun s : ℝ ↦ 2 * s - q s) 1 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).fun_sub
        (by simpa using hq1 0)).congr_deriv (by ring)
    exact (harg.exp.neg).congr_deriv (by simp [q])
  have hpos0 : lagPosDeriv (printedDampedOscNonstandardLagrangian 2) 0 (q 0) (deriv q 0) = -2 := by
    have hq0 : q 0 = 0 := by simp [q]
    have hq'0 : deriv q 0 = 1 := by rw [hq'_fn]; simp
    rw [hq0, hq'0, lagPosDeriv_def]
    have hfun : (fun y ↦ printedDampedOscNonstandardLagrangian 2 (0, y, 1)) =
        fun y ↦ Real.exp (-y) * (1 + y)⁻¹ := by
      ext y; rw [printedDampedOscNonstandardLagrangian_apply, div_eq_mul_inv]; congr 2 <;> ring
    rw [hfun]
    have hexp0 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-1) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp
    have hinv0 : HasDerivAt (fun y : ℝ ↦ (1 + y)⁻¹) (-1) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).const_add (1 : ℝ)).fun_inv (by norm_num)).congr_deriv (by norm_num)
    exact ((hexp0.fun_mul hinv0).congr_deriv (by norm_num)).deriv
  have hel0 : eulerLagrangeOp (printedDampedOscNonstandardLagrangian 2) q 0 = 1 := by
    rw [eulerLagrangeOp_eq_of_hasDerivAt hm0, hpos0]; norm_num
  exact ⟨heom, hden, hne_inv, hel0, hel0 ▸ one_ne_zero⟩

end DampedOscComparison

/-! ### 4. Joint Non-Vacuity Witnesses -/

section ComparisonWitnesses

/-- Joint non-vacuity witness across all three benchmark systems (`F = Real.exp`, unit nonzero
parameters) on explicit smooth solutions `q₁ s = 2 * s + 1`, `q₂ s = Real.log (s + 1)` (`s > -1`),
and `q₃ s = s * Real.exp (-s)`, verifying nonvanishing denominators and simultaneous vanishing of
standard, non-standard, and null-derived Euler–Lagrange operators. -/
theorem comparison_witnesses :
    let q₁ : ℝ → ℝ := fun s ↦ 2 * s + 1
    let q₂ : ℝ → ℝ := fun s ↦ Real.log (s + 1)
    let q₃ : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
    (∀ t : ℝ, -1 < t →
      (1 * t + 1) * deriv q₁ t - 1 * q₁ t + 1 ≠ 0 ∧
      eulerLagrangeOp inertiaStandardLagrangian q₁ t = 0 ∧
      eulerLagrangeOp (inertiaNonstandardLagrangian 1 1 1 1) q₁ t = 0 ∧
      eulerLagrangeOp (compLagrangian Real.exp (inertiaNullLagrangian 1)) q₁ t = 0) ∧
    (∀ t : ℝ, -1 < t →
      deriv q₂ t * Real.exp (1 * q₂ t) + 1 ≠ 0 ∧
      eulerLagrangeOp (quadDampingStandardLagrangian 1) q₂ t = 0 ∧
      eulerLagrangeOp (quadDampingNonstandardLagrangian 1) q₂ t = 0 ∧
      eulerLagrangeOp (compLagrangian Real.exp (quadDampingNullLagrangian 1 1)) q₂ t = 0) ∧
    (∀ t : ℝ,
      deriv q₃ t + (1 / 2) * 2 * q₃ t ≠ 0 ∧
      eulerLagrangeOp (dampedOscStandardLagrangian 2) q₃ t = 0 ∧
      eulerLagrangeOp (dampedOscNonstandardLagrangian 2) q₃ t = 0 ∧
      eulerLagrangeOp (compLagrangian Real.exp (dampedOscNullLagrangian 1 2)) q₃ t = 0) := by
  dsimp only
  let q₁ : ℝ → ℝ := fun s ↦ 2 * s + 1
  let q₂ : ℝ → ℝ := fun s ↦ Real.log (s + 1)
  let q₃ : ℝ → ℝ := fun s ↦ s * Real.exp (-s)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hq₁_cd : ContDiff ℝ 2 q₁ := (contDiff_const.mul contDiff_id).add contDiff_const
    have hq₁'_fn : deriv q₁ = fun _ ↦ (2 : ℝ) := funext fun s ↦
      (((hasDerivAt_id' s).const_mul (2 : ℝ)).add_const (1 : ℝ)).congr_deriv (by ring) |>.deriv
    have hq₁'' : iteratedDeriv 2 q₁ t = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hq₁'_fn, deriv_const]
    have hlin : (1 : ℝ) * t + 1 ≠ 0 := by linarith
    have hden : (1 * t + 1) * deriv q₁ t - 1 * q₁ t + 1 ≠ 0 := by
      rw [hq₁'_fn]; dsimp only [q₁]; linarith
    obtain ⟨h1, h2, h3⟩ := inertia_three_lagrangians_eom_iff (c₁ := 1) (C₁ := 1) (C₂ := 1)
      (a₀ := 1) (v₀ := 1) (F := Real.exp) one_ne_zero one_ne_zero hlin hden hq₁_cd.contDiffAt
      Real.contDiff_exp.contDiffAt (iteratedDeriv_two_exp_ne_zero _)
    exact ⟨hden, h1.2 hq₁'', h2.2 hq₁'', h3.2 hq₁''⟩
  · intro t ht
    have hpos : 0 < t + 1 := by linarith
    have hq₂_cd : ContDiffAt ℝ 2 q₂ t :=
      (Real.contDiffAt_log.2 hpos.ne').comp t (contDiffAt_id.add contDiffAt_const)
    have hq₂' : deriv q₂ t = (t + 1)⁻¹ :=
      (((hasDerivAt_id' t).add_const (1 : ℝ)).log hpos.ne').congr_deriv
        (by field_simp [hpos.ne']) |>.deriv
    have heom₂ : constCoeffDissipativeOp 1 0 0 q₂ t = 0 := quadDampingNull_log_witness.2.2.1 t ht
    have hden₂ : deriv q₂ t * Real.exp (1 * q₂ t) + 1 ≠ 0 := by
      rw [hq₂', one_mul]; dsimp only [q₂]
      rw [Real.exp_log hpos, inv_mul_cancel₀ hpos.ne']; norm_num
    obtain ⟨h1, h2, h3⟩ := quadDamping_three_lagrangians_eom_iff (c₂ := 1) one_ne_zero 1
      (F := Real.exp) hq₂_cd hden₂ Real.contDiff_exp.contDiffAt (iteratedDeriv_two_exp_ne_zero _)
    exact ⟨hden₂, h1.2 heom₂, h2.2 heom₂, h3.2 heom₂⟩
  · intro t
    have hq₃_cd : ContDiff ℝ 2 q₃ := contDiff_id.mul (Real.contDiff_exp.comp contDiff_neg)
    obtain ⟨heom₃, hden₃, _, _, _⟩ := printedDampedOscNonstandardLagrangian_erratum_witness
    obtain ⟨h1, h2, h3⟩ := dampedOsc_three_lagrangians_eom_iff (c₃ := 1) one_ne_zero 2
      (F := Real.exp) hq₃_cd.contDiffAt (hden₃ t) Real.contDiff_exp.contDiffAt
      (iteratedDeriv_two_exp_ne_zero _)
    exact ⟨hden₃ t, h1.2 (heom₃ t), h2.2 (heom₃ t), h3.2 (heom₃ t)⟩

end ComparisonWitnesses

end Papers.arxiv_2203_04470

end
