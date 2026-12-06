module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Bärlin, "Blow-up of solutions to
   relaxed compressible Navier-Stokes equations in divergence form", arXiv:2202.05634,
   https://arxiv.org/abs/2202.05634. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.RealLineH2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Blow-Up Initial Velocity Profile

Formalization of the compactly supported `H²(ℝ) ∩ C¹(ℝ)` initial velocity profile `u_{L,M}`
used in Johannes Bärlin's blow-up theorem for divergence-form relaxed compressible Navier–Stokes
equations, its `L²` bound, initial momentum lower bound, and disproof of continuity for the
misprinted formula in the preprint.

## Main declarations

* `Papers.arxiv_2202_05634.blowUpVelocity`, `blowUpVelocityDeriv`, `blowUpVelocitySecondDeriv`
* `Papers.arxiv_2202_05634.blowUpVelocity_eq_zero_of_abs_ge`, `blowUpVelocity_neg`,
  `mul_blowUpVelocity_nonneg`, `abs_blowUpVelocity_le`
* `Papers.arxiv_2202_05634.hasDerivAt_blowUpVelocity`, `continuous_blowUpVelocityDeriv`,
  `contDiff_one_blowUpVelocity`, `lipschitzWith_blowUpVelocityDeriv`,
  `hasDerivAt_blowUpVelocityDeriv`, `blowUpVelocity_mem_h2`
* `Papers.arxiv_2202_05634.integrable_blowUpVelocity_sq`, `integral_blowUpVelocity_sq_le`,
  `integral_mul_rho0_blowUpVelocity_gt`
* `Papers.arxiv_2202_05634.printedBlowUpVelocity`, `printedBlowUpVelocity_not_continuous`,
  `printedBlowUpVelocity_not_contDiff_one`, `printedBlowUpVelocity_not_mem_h2`

## Source correspondence

* `main.tex` (Lemma 2.3, lines 230–248; Eq. `(2.3)` at lines 244–247; Eq. `(2.21)` at
  lines 375–378): initial velocity profile, `H²(ℝ) ∩ C¹(ℝ)` regularity, `L²` energy bound, and
  initial momentum lower bound.

## Formalization Notes

* `main.tex` (`arXiv:2202.05634v1`, lines 233–241): `L cos(π(x+M))`
  on `(-1, 1]` and `(L/2) cos(π(x+M)) + L/2` on `(M-1, M]` make the printed formula discontinuous
  for all `L > 0, M > 2` (`printedBlowUpVelocity_not_continuous`).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace Papers.arxiv_2202_05634

/-! ### Repaired initial velocity profile and piecewise evaluation -/

/-- Repaired compactly supported `H²(ℝ) ∩ C¹(ℝ)` initial velocity profile `u_{L,M}`, replacing
the misprinted middle and right-ramp branches by `L sin(π x / 2)` and
`(L / 2) cos(π(x - M + 1)) + L / 2`. -/
@[nolint defsWithUnderscore] def blowUpVelocity (L M x : ℝ) : ℝ :=
  if x ≤ -M then 0
  else if x ≤ -M + 1 then L / 2 * Real.cos (Real.pi * (x + M)) - L / 2
  else if x ≤ -1 then -L
  else if x ≤ 1 then L * Real.sin (Real.pi / 2 * x)
  else if x ≤ M - 1 then L
  else if x ≤ M then L / 2 * Real.cos (Real.pi * (x - M + 1)) + L / 2
  else 0

/-- Defining equation for `blowUpVelocity`. -/
theorem blowUpVelocity_def (L M x : ℝ) :
    blowUpVelocity L M x = if x ≤ -M then 0
      else if x ≤ -M + 1 then L / 2 * Real.cos (Real.pi * (x + M)) - L / 2
      else if x ≤ -1 then -L else if x ≤ 1 then L * Real.sin (Real.pi / 2 * x)
      else if x ≤ M - 1 then L
      else if x ≤ M then L / 2 * Real.cos (Real.pi * (x - M + 1)) + L / 2 else 0 := (rfl)

/-- Continuous first derivative of `blowUpVelocity L M`. -/
@[nolint defsWithUnderscore] def blowUpVelocityDeriv (L M x : ℝ) : ℝ :=
  if -M < x ∧ x < -M + 1 then -(L * Real.pi / 2) * Real.sin (Real.pi * (x + M))
  else if -1 < x ∧ x < 1 then (L * Real.pi / 2) * Real.cos (Real.pi / 2 * x)
  else if M - 1 < x ∧ x < M then -(L * Real.pi / 2) * Real.sin (Real.pi * (x - M + 1))
  else 0

/-- Defining equation for `blowUpVelocityDeriv`. -/
theorem blowUpVelocityDeriv_def (L M x : ℝ) : blowUpVelocityDeriv L M x =
    if -M < x ∧ x < -M + 1 then -(L * Real.pi / 2) * Real.sin (Real.pi * (x + M))
    else if -1 < x ∧ x < 1 then (L * Real.pi / 2) * Real.cos (Real.pi / 2 * x)
    else if M - 1 < x ∧ x < M then -(L * Real.pi / 2) * Real.sin (Real.pi * (x - M + 1))
    else 0 := (rfl)

/-- Piecewise continuous second derivative of `blowUpVelocity L M`, vanishing outside `(-M, M)`
and at the six junction points `±M`, `±(M - 1)`, `±1`. -/
@[nolint defsWithUnderscore] def blowUpVelocitySecondDeriv (L M x : ℝ) : ℝ :=
  if -M < x ∧ x < -M + 1 then -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x + M))
  else if -1 < x ∧ x < 1 then -(L * Real.pi ^ 2 / 4) * Real.sin (Real.pi / 2 * x)
  else if M - 1 < x ∧ x < M then -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x - M + 1))
  else 0

/-- Defining equation for `blowUpVelocitySecondDeriv`. -/
theorem blowUpVelocitySecondDeriv_def (L M x : ℝ) : blowUpVelocitySecondDeriv L M x =
    if -M < x ∧ x < -M + 1 then -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x + M))
    else if -1 < x ∧ x < 1 then -(L * Real.pi ^ 2 / 4) * Real.sin (Real.pi / 2 * x)
    else if M - 1 < x ∧ x < M then -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x - M + 1))
    else 0 := (rfl)

private lemma blowUp_le_neg {L M x : ℝ} (hx : x ≤ -M) : blowUpVelocity L M x = 0 := by
  rw [blowUpVelocity_def, ite_eq_left hx]

private lemma blowUp_neg_ramp {L M x : ℝ} (h1 : -M ≤ x) (h2 : x ≤ -M + 1) :
    blowUpVelocity L M x = L / 2 * Real.cos (Real.pi * (x + M)) - L / 2 := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | (rw [show x = -M by linarith]; simp)

private lemma blowUp_neg_plat {L M x : ℝ} (h1 : -M + 1 ≤ x) (h2 : x ≤ -1) :
    blowUpVelocity L M x = -L := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith) |
    (rw [show x = -M + 1 by linarith, show Real.pi * (-M + 1 + M) = Real.pi by ring, Real.cos_pi]
     ring)

private lemma blowUp_mid {L M x : ℝ} (hM : 2 < M) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    blowUpVelocity L M x = L * Real.sin (Real.pi / 2 * x) := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith) |
    (rw [show x = -1 by linarith, show Real.pi / 2 * -1 = -(Real.pi / 2) by ring, Real.sin_neg,
      Real.sin_pi_div_two]; ring)

private lemma blowUp_pos_plat {L M x : ℝ} (hM : 2 < M) (h1 : 1 ≤ x) (h2 : x ≤ M - 1) :
    blowUpVelocity L M x = L := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith) |
    rw [show x = 1 by linarith, mul_one, Real.sin_pi_div_two, mul_one]

private lemma blowUp_pos_ramp {L M x : ℝ} (hM : 2 < M) (h1 : M - 1 ≤ x) (h2 : x ≤ M) :
    blowUpVelocity L M x = L / 2 * Real.cos (Real.pi * (x - M + 1)) + L / 2 := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith) |
    (rw [show x = M - 1 by linarith, show Real.pi * (M - 1 - M + 1) = 0 by ring, Real.cos_zero]
     ring)

private lemma blowUp_ge {L M x : ℝ} (hM : 2 < M) (hx : M ≤ x) : blowUpVelocity L M x = 0 := by
  rw [blowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith) |
    (rw [show x = M by linarith, show Real.pi * (M - M + 1) = Real.pi by ring, Real.cos_pi]; ring)

/-! ### Support, symmetry, sign, and amplitude properties -/

/-- `blowUpVelocity L M` vanishes outside `(-M, M)` when `2 < M`. -/
theorem blowUpVelocity_eq_zero_of_abs_ge {L M x : ℝ} (hM : 2 < M) (hx : M ≤ |x|) :
    blowUpVelocity L M x = 0 := by
  rcases le_abs.mp hx with h | h
  · exact blowUp_ge hM h
  · exact blowUp_le_neg (by linarith)

/-- `blowUpVelocity L M` is odd when `2 < M`. -/
theorem blowUpVelocity_neg {L M : ℝ} (hM : 2 < M) (x : ℝ) :
    blowUpVelocity L M (-x) = -blowUpVelocity L M x := by
  rcases le_or_gt x (-M) with h1 | h1
  · rw [blowUp_le_neg h1, blowUp_ge hM (by linarith), neg_zero]
  · rcases le_or_gt x (-M + 1) with h2 | h2
    · rw [blowUp_neg_ramp h1.le h2, blowUp_pos_ramp hM (by linarith) (by linarith),
        show Real.pi * (-x - M + 1) = Real.pi - Real.pi * (x + M) by ring, Real.cos_pi_sub]; ring
    · rcases le_or_gt x (-1) with h3 | h3
      · rw [blowUp_neg_plat h2.le h3, blowUp_pos_plat hM (by linarith) (by linarith), neg_neg]
      · rcases le_or_gt x 1 with h4 | h4
        · rw [blowUp_mid hM h3.le h4, blowUp_mid hM (by linarith) (by linarith),
            show Real.pi / 2 * (-x) = -(Real.pi / 2 * x) by ring, Real.sin_neg]; ring
        · rcases le_or_gt x (M - 1) with h5 | h5
          · rw [blowUp_pos_plat hM h4.le h5, blowUp_neg_plat (by linarith) (by linarith)]
          · rcases le_or_gt x M with h6 | h6
            · rw [blowUp_pos_ramp hM h5.le h6, blowUp_neg_ramp (by linarith) (by linarith),
                show Real.pi * (-x + M) = Real.pi - Real.pi * (x - M + 1) by ring, Real.cos_pi_sub]
              ring
            · rw [blowUp_ge hM h6.le, blowUp_le_neg (by linarith), neg_zero]

/-- `x * blowUpVelocity L M x ≥ 0` everywhere when `0 < L` and `2 < M`. -/
theorem mul_blowUpVelocity_nonneg {L M x : ℝ} (hL : 0 < L) (hM : 2 < M) :
    0 ≤ x * blowUpVelocity L M x := by
  wlog hx : 0 ≤ x
  · rw [show x * blowUpVelocity L M x = (-x) * blowUpVelocity L M (-x) by
      rw [blowUpVelocity_neg hM x]; ring]
    exact this hL hM (by linarith)
  rcases le_or_gt x 1 with h1 | h1
  · rw [blowUp_mid hM (by linarith) h1]
    exact mul_nonneg hx (mul_nonneg hL.le (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])))
  · rcases le_or_gt x (M - 1) with h2 | h2
    · rw [blowUp_pos_plat hM h1.le h2]; exact mul_nonneg hx hL.le
    · rcases le_or_gt x M with h3 | h3
      · rw [blowUp_pos_ramp hM h2.le h3]
        exact mul_nonneg hx (by nlinarith [Real.neg_one_le_cos (Real.pi * (x - M + 1))])
      · rw [blowUp_ge hM h3.le, mul_zero]

/-- Amplitude bound `|blowUpVelocity L M x| ≤ L` for `0 < L` and `2 < M`. -/
theorem abs_blowUpVelocity_le {L M x : ℝ} (hL : 0 < L) (hM : 2 < M) :
    |blowUpVelocity L M x| ≤ L := by
  wlog hx : 0 ≤ x
  · rw [← abs_neg, ← blowUpVelocity_neg hM x]; exact this hL hM (by linarith)
  rcases le_or_gt x 1 with h1 | h1
  · rw [blowUp_mid hM (by linarith) h1, abs_mul, abs_of_pos hL]
    exact mul_le_of_le_one_right hL.le (Real.abs_sin_le_one _)
  · rcases le_or_gt x (M - 1) with h2 | h2
    · rw [blowUp_pos_plat hM h1.le h2, abs_of_pos hL]
    · rcases le_or_gt x M with h3 | h3
      · rw [blowUp_pos_ramp hM h2.le h3, abs_le]
        constructor <;> nlinarith [Real.neg_one_le_cos (Real.pi * (x - M + 1)),
          Real.cos_le_one (Real.pi * (x - M + 1))]
      · rw [blowUp_ge hM h3.le, abs_zero]; exact hL.le

/-! ### `C¹(ℝ)` regularity -/

private lemma hasDerivAt_open {f g : ℝ → ℝ} {a b x d : ℝ} (hax : a < x) (hxb : x < b)
    (hd : HasDerivAt g d x) (hfg : ∀ y, a ≤ y → y ≤ b → f y = g y) : HasDerivAt f d x :=
  hd.congr_of_eventuallyEq <| Filter.eventuallyEq_of_mem (Ioo_mem_nhds hax hxb)
    fun _ hy ↦ hfg _ hy.1.le hy.2.le

private lemma hasDerivAt_junc {f g₁ g₂ : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (h1 : ∀ y, a ≤ y → y ≤ c → f y = g₁ y) (h2 : ∀ y, c ≤ y → y ≤ b → f y = g₂ y)
    (hd1 : HasDerivAt g₁ 0 c) (hd2 : HasDerivAt g₂ 0 c) : HasDerivAt f 0 c := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
  exact (hd1.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Ioi_mem_nhds hac)))
      fun _ hy ↦ h1 _ hy.2.le hy.1) (h1 c hac.le le_rfl)).union
    (hd2.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hcb)))
      fun _ hy ↦ h2 _ hy.1 hy.2.le) (h2 c le_rfl hcb.le))

private lemma hasDerivAt_mid (L x : ℝ) : HasDerivAt (fun t ↦ L * Real.sin (Real.pi / 2 * t))
    ((L * Real.pi / 2) * Real.cos (Real.pi / 2 * x)) x := by
  convert (((hasDerivAt_id' x).const_mul (Real.pi / 2)).sin.const_mul L) using 1; ring

private lemma hasDerivAt_pos_ramp (L M x : ℝ) : HasDerivAt
    (fun t ↦ L / 2 * Real.cos (Real.pi * (t - M + 1)) + L / 2)
    (-(L * Real.pi / 2) * Real.sin (Real.pi * (x - M + 1))) x := by
  convert ((((((hasDerivAt_id' x).sub_const M).add_const 1).const_mul Real.pi).cos.const_mul
    (L / 2)).add_const (L / 2)) using 1; ring

private lemma hasDerivAt_neg_ramp_deriv (L M x : ℝ) : HasDerivAt
    (fun s ↦ -(L * Real.pi / 2) * Real.sin (Real.pi * (s + M)))
    (-(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x + M))) x := by
  convert ((((hasDerivAt_id' x).add_const M).const_mul Real.pi).sin.const_mul
    (-(L * Real.pi / 2))) using 1; ring

private lemma hasDerivAt_mid_deriv (L x : ℝ) : HasDerivAt
    (fun s ↦ (L * Real.pi / 2) * Real.cos (Real.pi / 2 * s))
    (-(L * Real.pi ^ 2 / 4) * Real.sin (Real.pi / 2 * x)) x := by
  convert (((hasDerivAt_id' x).const_mul (Real.pi / 2)).cos.const_mul
    (L * Real.pi / 2)) using 1; ring

private lemma hasDerivAt_pos_ramp_deriv (L M x : ℝ) : HasDerivAt
    (fun s ↦ -(L * Real.pi / 2) * Real.sin (Real.pi * (s - M + 1)))
    (-(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x - M + 1))) x := by
  convert (((((hasDerivAt_id' x).sub_const M).add_const 1).const_mul Real.pi).sin.const_mul
    (-(L * Real.pi / 2))) using 1; ring

private lemma sin_neg_ramp_r (M : ℝ) : Real.sin (Real.pi * (-M + 1 + M)) = 0 := by
  rw [show Real.pi * (-M + 1 + M) = Real.pi by ring, Real.sin_pi]
private lemma cos_mid_l : Real.cos (Real.pi / 2 * -1) = 0 := by
  rw [show Real.pi / 2 * -1 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
private lemma sin_pos_ramp_l (M : ℝ) : Real.sin (Real.pi * (M - 1 - M + 1)) = 0 := by
  rw [show Real.pi * (M - 1 - M + 1) = 0 by ring, Real.sin_zero]
private lemma sin_pos_ramp_r (M : ℝ) : Real.sin (Real.pi * (M - M + 1)) = 0 := by
  rw [show Real.pi * (M - M + 1) = Real.pi by ring, Real.sin_pi]

private lemma blowUpVelocityDeriv_neg {L M : ℝ} (hM : 2 < M) (x : ℝ) :
    blowUpVelocityDeriv L M (-x) = blowUpVelocityDeriv L M x := by
  rw [blowUpVelocityDeriv_def, blowUpVelocityDeriv_def]
  by_cases h1 : -M < x ∧ x < -M + 1
  · rw [ite_eq_left h1, ite_eq_right fun h ↦ by linarith [h.1, h.2, h1.2],
      ite_eq_right fun h ↦ by linarith [h.1, h.2, h1.2],
      ite_eq_left ⟨by linarith [h1.2], by linarith [h1.1]⟩,
      show Real.pi * (-x - M + 1) = Real.pi - Real.pi * (x + M) by ring, Real.sin_pi_sub]
  · by_cases h2 : -1 < x ∧ x < 1
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right fun h ↦ by linarith [h.1, h.2, h2.2],
        ite_eq_left ⟨by linarith [h2.2], by linarith [h2.1]⟩,
        show Real.pi / 2 * -x = -(Real.pi / 2 * x) by ring, Real.cos_neg]
    · by_cases h3 : M - 1 < x ∧ x < M
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          ite_eq_left ⟨by linarith [h3.2], by linarith [h3.1]⟩,
          show Real.pi * (-x + M) = Real.pi - Real.pi * (x - M + 1) by ring, Real.sin_pi_sub]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          ite_eq_right fun h ↦ h3 ⟨by linarith [h.2], by linarith [h.1]⟩,
          ite_eq_right fun h ↦ h2 ⟨by linarith [h.2], by linarith [h.1]⟩,
          ite_eq_right fun h ↦ h1 ⟨by linarith [h.2], by linarith [h.1]⟩]

private lemma deriv_pos_zeros {L M x : ℝ} (hM : 2 < M) (h2 : 1 ≤ x)
    (h3 : x ≤ M - 1 ∨ M ≤ x) : blowUpVelocityDeriv L M x = 0 := by
  rw [blowUpVelocityDeriv_def]; split_ifs with c1 c2 c3
  · exact False.elim (by linarith [c1.2])
  · exact False.elim (by linarith [c2.2])
  · exact False.elim (by rcases h3 with h | h <;> linarith [c3.1, c3.2])
  · rfl

/-- Everywhere differentiability of `blowUpVelocity L M` with derivative
`blowUpVelocityDeriv L M` when `2 < M`. -/
theorem hasDerivAt_blowUpVelocity {L M : ℝ} (hM : 2 < M) (x : ℝ) :
    HasDerivAt (blowUpVelocity L M) (blowUpVelocityDeriv L M x) x := by
  wlog hx : 0 ≤ x
  · have hneg := (this (L := L) hM (-x) (by linarith)).comp x (hasDerivAt_neg x)
    have heq : blowUpVelocity L M ∘ Neg.neg = -blowUpVelocity L M :=
      funext (blowUpVelocity_neg hM)
    rw [heq, blowUpVelocityDeriv_neg hM] at hneg
    simpa only [neg_neg, mul_neg_one] using hneg.neg
  rcases lt_trichotomy x 1 with h1 | hx1 | h1
  · rw [blowUpVelocityDeriv_def, ite_eq_right fun h ↦ by linarith, ite_eq_left ⟨by linarith, h1⟩]
    exact hasDerivAt_open (by linarith : (-1 : ℝ) < x) h1 (hasDerivAt_mid L x)
      fun _ ↦ blowUp_mid hM
  · rw [hx1, deriv_pos_zeros (L := L) hM le_rfl (.inl (by linarith))]
    refine hasDerivAt_junc (by norm_num : (-1 : ℝ) < 1) (by linarith : (1 : ℝ) < M - 1)
      (fun _ ↦ blowUp_mid hM) (fun _ ↦ blowUp_pos_plat hM) ?_ (hasDerivAt_const 1 L)
    convert hasDerivAt_mid L 1 using 1; rw [mul_one, Real.cos_pi_div_two, mul_zero]
  · rcases lt_trichotomy x (M - 1) with h2 | hx2 | h2
    · rw [deriv_pos_zeros (L := L) hM h1.le (.inl h2.le)]
      exact hasDerivAt_open h1 h2 (hasDerivAt_const x L) fun _ ↦ blowUp_pos_plat hM
    · rw [hx2, deriv_pos_zeros (L := L) hM (by linarith) (.inl le_rfl)]
      refine hasDerivAt_junc (by linarith : (1 : ℝ) < M - 1) (by linarith : M - 1 < M)
        (fun _ ↦ blowUp_pos_plat hM) (fun _ ↦ blowUp_pos_ramp hM) (hasDerivAt_const (M - 1) L) ?_
      convert hasDerivAt_pos_ramp L M (M - 1) using 1; rw [sin_pos_ramp_l, mul_zero]
    · rcases lt_trichotomy x M with h3 | hx3 | h3
      · rw [blowUpVelocityDeriv_def, ite_eq_right fun h ↦ by linarith,
          ite_eq_right fun h ↦ by linarith, ite_eq_left ⟨h2, h3⟩]
        exact hasDerivAt_open h2 h3 (hasDerivAt_pos_ramp L M x) fun _ ↦ blowUp_pos_ramp hM
      · rw [hx3, deriv_pos_zeros (L := L) hM (by linarith) (.inr le_rfl)]
        refine hasDerivAt_junc (by linarith : M - 1 < M) (by linarith : M < M + 1)
          (fun _ ↦ blowUp_pos_ramp hM) (fun _ h _ ↦ blowUp_ge hM h) ?_ (hasDerivAt_const M 0)
        convert hasDerivAt_pos_ramp L M M using 1; rw [sin_pos_ramp_r, mul_zero]
      · rw [deriv_pos_zeros (L := L) hM (by linarith) (.inr h3.le)]
        exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds h3) fun _ hy ↦ blowUp_ge hM (mem_Ioi.mp hy).le

private lemma continuous_blowUpVelocity (L : ℝ) {M : ℝ} (hM : 2 < M) :
    Continuous (blowUpVelocity L M) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_blowUpVelocity hM x).continuousAt

private def clampFun (a b : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (max a (min x b))

private lemma clampFun_eq_ite {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (ha : g a = 0)
    (hb : g b = 0) (x : ℝ) : clampFun a b g x = if a < x ∧ x < b then g x else 0 := by
  dsimp only [clampFun]; split_ifs with h
  · rw [min_eq_left h.2.le, max_eq_right h.1.le]
  · rcases le_or_gt x a with hxa | hxa
    · rw [max_eq_left ((min_le_left x b).trans hxa), ha]
    · rw [min_eq_right (not_lt.mp fun hxb ↦ h ⟨hxa, hxb⟩), max_eq_right hab, hb]

private lemma add_three_ite_disjoint {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {a b c : ℝ} (hPQ : ¬ (P ∧ Q)) (hPR : ¬ (P ∧ R)) (hQR : ¬ (Q ∧ R)) :
    (if P then a else 0) + (if Q then b else 0) + (if R then c else 0) =
      if P then a else if Q then b else if R then c else 0 := by
  split_ifs <;> first | exact False.elim (hPQ ⟨‹_›, ‹_›⟩) | exact False.elim (hPR ⟨‹_›, ‹_›⟩) |
    exact False.elim (hQR ⟨‹_›, ‹_›⟩) | ring

private lemma blowUpVelocityDeriv_eq_sum_clampFun {L M : ℝ} (hM : 2 < M) :
    blowUpVelocityDeriv L M = fun x ↦
      clampFun (-M) (-M + 1) (fun t ↦ -(L * Real.pi / 2) * Real.sin (Real.pi * (t + M))) x +
      clampFun (-1) 1 (fun t ↦ (L * Real.pi / 2) * Real.cos (Real.pi / 2 * t)) x +
      clampFun (M - 1) M (fun t ↦ -(L * Real.pi / 2) * Real.sin (Real.pi * (t - M + 1))) x := by
  ext x
  rw [blowUpVelocityDeriv_def,
    clampFun_eq_ite (by linarith) (by simp) (by rw [sin_neg_ramp_r, mul_zero]),
    clampFun_eq_ite (by norm_num) (by rw [cos_mid_l, mul_zero])
      (by rw [mul_one, Real.cos_pi_div_two, mul_zero]),
    clampFun_eq_ite (by linarith) (by rw [sin_pos_ramp_l, mul_zero])
      (by rw [sin_pos_ramp_r, mul_zero]),
    add_three_ite_disjoint (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1])
      (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1]) (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1])]

/-- `blowUpVelocityDeriv L M` is globally continuous on `ℝ` when `2 < M`. -/
theorem continuous_blowUpVelocityDeriv {L M : ℝ} (hM : 2 < M) :
    Continuous (blowUpVelocityDeriv L M) := by
  rw [blowUpVelocityDeriv_eq_sum_clampFun hM]; dsimp only [clampFun]; fun_prop

/-- `blowUpVelocity L M` is continuously differentiable (`C¹(ℝ)`) when `2 < M`. -/
theorem contDiff_one_blowUpVelocity {L M : ℝ} (hM : 2 < M) :
    ContDiff ℝ 1 (blowUpVelocity L M) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_blowUpVelocity hM x).differentiableAt, ?_⟩
  rw [show deriv (blowUpVelocity L M) = blowUpVelocityDeriv L M from
    funext fun x ↦ (hasDerivAt_blowUpVelocity hM x).deriv]
  exact continuous_blowUpVelocityDeriv hM

/-! ### `H²(ℝ)` regularity via weak derivative of the Lipschitz first derivative -/

private lemma lipschitzWith_clampFun {a b : ℝ} {g g' : ℝ → ℝ} {K : ℝ≥0}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hK : ∀ t, ‖g' t‖₊ ≤ K) :
    LipschitzWith K (clampFun a b g) := by
  have hlip : LipschitzWith K g :=
    lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hg t).differentiableAt) fun t ↦ by
      rw [(hg t).deriv]; exact hK t
  rw [show clampFun a b g = g ∘ fun x ↦ max a (min (id x) b) from rfl, ← mul_one K]
  exact hlip.comp ((LipschitzWith.id.min_const b).const_max a)

private lemma nnnorm_mul_trig_le (c : ℝ) {u : ℝ} (hu : |u| ≤ 1) : ‖c * u‖₊ ≤ ‖c‖₊ := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg c) hu

/-- `blowUpVelocityDeriv L M` is globally Lipschitz on `ℝ` when `2 < M`. -/
theorem lipschitzWith_blowUpVelocityDeriv {L M : ℝ} (hM : 2 < M) :
    ∃ K : ℝ≥0, LipschitzWith K (blowUpVelocityDeriv L M) := by
  rw [blowUpVelocityDeriv_eq_sum_clampFun hM]
  have h1 : LipschitzWith ‖-(L * Real.pi ^ 2 / 2)‖₊ (clampFun (-M) (-M + 1) _) :=
    lipschitzWith_clampFun (hasDerivAt_neg_ramp_deriv L M) fun _ ↦
      nnnorm_mul_trig_le _ (Real.abs_cos_le_one _)
  have h2 : LipschitzWith ‖-(L * Real.pi ^ 2 / 4)‖₊ (clampFun (-1) 1 _) :=
    lipschitzWith_clampFun (hasDerivAt_mid_deriv L) fun _ ↦
      nnnorm_mul_trig_le _ (Real.abs_sin_le_one _)
  have h3 : LipschitzWith ‖-(L * Real.pi ^ 2 / 2)‖₊ (clampFun (M - 1) M _) :=
    lipschitzWith_clampFun (hasDerivAt_pos_ramp_deriv L M) fun _ ↦
      nnnorm_mul_trig_le _ (Real.abs_cos_le_one _)
  exact ⟨_, (h1.add h2).add h3⟩

private lemma hasDerivAt_clampFun {a b d x : ℝ} {g : ℝ → ℝ} (hab : a ≤ b) (ha : g a = 0)
    (hb : g b = 0) (hd : HasDerivAt g d x) (hxa : x ≠ a) (hxb : x ≠ b) :
    HasDerivAt (clampFun a b g) (if a < x ∧ x < b then d else 0) x := by
  rcases lt_or_gt_of_ne hxa with hlt | hgt
  · rw [ite_eq_right fun h ↦ by linarith [h.1]]
    exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy ↦ by
        rw [clampFun_eq_ite hab ha hb, ite_eq_right fun h ↦ by linarith [h.1, mem_Iio.mp hy]]
  · rcases lt_or_gt_of_ne hxb with hlt' | hgt'
    · rw [ite_eq_left ⟨hgt, hlt'⟩]
      exact hd.congr_of_eventuallyEq <| Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt hlt')
        fun y hy ↦ by rw [clampFun_eq_ite hab ha hb, ite_eq_left ⟨hy.1, hy.2⟩]
    · rw [ite_eq_right fun h ↦ by linarith [h.2]]
      exact (hasDerivAt_const x 0).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt') fun y hy ↦ by
          rw [clampFun_eq_ite hab ha hb, ite_eq_right fun h ↦ by linarith [h.2, mem_Ioi.mp hy]]

/-- Classical second derivative away from the six junction points `±M`, `±(M - 1)`, `±1`. -/
theorem hasDerivAt_blowUpVelocityDeriv {L M : ℝ} (hM : 2 < M) {x : ℝ}
    (hx : x ∉ ({-M, -M + 1, -1, 1, M - 1, M} : Finset ℝ)) :
    HasDerivAt (blowUpVelocityDeriv L M) (blowUpVelocitySecondDeriv L M x) x := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  rcases hx with ⟨h1, h2, h3, h4, h5, h6⟩
  have hsum : blowUpVelocitySecondDeriv L M x =
      (if -M < x ∧ x < -M + 1 then -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x + M)) else 0) +
      (if -1 < x ∧ x < 1 then -(L * Real.pi ^ 2 / 4) * Real.sin (Real.pi / 2 * x) else 0) +
      (if M - 1 < x ∧ x < M then
        -(L * Real.pi ^ 2 / 2) * Real.cos (Real.pi * (x - M + 1)) else 0) := by
    rw [blowUpVelocitySecondDeriv_def,
      add_three_ite_disjoint (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1])
        (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1]) (fun ⟨a, b⟩ ↦ by linarith [a.2, b.1])]
  rw [blowUpVelocityDeriv_eq_sum_clampFun hM, hsum]
  refine ((hasDerivAt_clampFun (by linarith) (by simp) (by rw [sin_neg_ramp_r, mul_zero])
    (hasDerivAt_neg_ramp_deriv L M x) h1 h2).add
    (hasDerivAt_clampFun (by norm_num) (by rw [cos_mid_l, mul_zero])
      (by rw [mul_one, Real.cos_pi_div_two, mul_zero]) (hasDerivAt_mid_deriv L x) h3 h4)).add
    (hasDerivAt_clampFun (by linarith) (by rw [sin_pos_ramp_l, mul_zero])
      (by rw [sin_pos_ramp_r, mul_zero]) (hasDerivAt_pos_ramp_deriv L M x) h5 h6)

private lemma memLp_of_bound_on_Icc {f : ℝ → ℝ} (M : ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume : Measure ℝ))
    (hf_supp : ∀ x, x ∉ Icc (-M) M → f x = 0)
    (hf_bound : ∀ x, |f x| ≤ C) : MemLp f 2 (volume : Measure ℝ) := by
  rw [memLp_two_iff_integrable_sq hf_meas]
  have hind : Integrable ((Icc (-M) M).indicator (fun _ ↦ C ^ 2)) (volume : Measure ℝ) :=
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  refine hind.mono' (hf_meas.pow 2) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ Icc (-M) M
  · rw [indicator_of_mem hx]; have hax := hf_bound x; nlinarith [abs_nonneg (f x), sq_abs (f x)]
  · rw [indicator_of_notMem hx, hf_supp x hx, sq, mul_zero]

private lemma memLp_three_intervals {M C : ℝ} (hM : 2 < M) (hC : 0 ≤ C) {f₁ f₂ f₃ : ℝ → ℝ}
    (hc1 : Continuous f₁) (hc2 : Continuous f₂) (hc3 : Continuous f₃)
    (hb1 : ∀ x, |f₁ x| ≤ C) (hb2 : ∀ x, |f₂ x| ≤ C) (hb3 : ∀ x, |f₃ x| ≤ C) :
    MemLp (fun x ↦ if -M < x ∧ x < -M + 1 then f₁ x
      else if -1 < x ∧ x < 1 then f₂ x
      else if M - 1 < x ∧ x < M then f₃ x else 0) 2 (volume : Measure ℝ) := by
  have hm : Measurable (fun x ↦ if -M < x ∧ x < -M + 1 then f₁ x
      else if -1 < x ∧ x < 1 then f₂ x else if M - 1 < x ∧ x < M then f₃ x else 0) :=
    Measurable.ite measurableSet_Ioo hc1.measurable (Measurable.ite measurableSet_Ioo
      hc2.measurable (Measurable.ite measurableSet_Ioo hc3.measurable measurable_const))
  refine memLp_of_bound_on_Icc M hC hm.aestronglyMeasurable (fun x hx ↦ ?_) (fun x ↦ ?_)
  · simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h <;> rw [ite_eq_right fun a ↦ by linarith [a.1, a.2],
      ite_eq_right fun a ↦ by linarith [a.1, a.2], ite_eq_right fun a ↦ by linarith [a.1, a.2]]
  · split_ifs <;> first | exact hb1 x | exact hb2 x | exact hb3 x | (rw [abs_zero]; exact hC)

private lemma abs_mul_trig_le {c u C : ℝ} (hc : |c| ≤ C) (hu : |u| ≤ 1) : |c * u| ≤ C := by
  rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg c) hu).trans hc

private lemma innerSL_apply_eq_smulRight (c : ℝ) :
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c = _root_.innerSL ℝ c := by
  ext; simp [mul_comm]

/-- `blowUpVelocity L M` belongs to `H²(ℝ)` (`TauCeti.Wkp volume ⊤ 2 2`) for `0 < L` and
`2 < M`, witnessed via its canonical continuous representative `TauCeti.Wkp.toZeroAtInfty`. -/
theorem blowUpVelocity_mem_h2 {L M : ℝ} (hL : 0 < L) (hM : 2 < M) :
    ∃ w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
      ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w x =
        blowUpVelocity L M x := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict ((⊤ : Opens ℝ) : Set ℝ)
  have htop : μ = volume := by simp [μ]
  have hcont0 := continuous_blowUpVelocity L hM
  have hcont1 := continuous_blowUpVelocityDeriv (L := L) hM
  have hu0 : MemLp (blowUpVelocity L M) 2 μ := by
    rw [htop]
    exact memLp_of_bound_on_Icc M hL.le hcont0.aestronglyMeasurable
      (fun x hx ↦ blowUpVelocity_eq_zero_of_abs_ge hM (lt_of_not_ge (mt abs_le.mp hx)).le)
      (fun _ ↦ abs_blowUpVelocity_le hL hM)
  have hu1 : MemLp (blowUpVelocityDeriv L M) 2 μ := by
    rw [htop]
    refine memLp_three_intervals hM (by positivity : 0 ≤ |L| * Real.pi / 2) (by fun_prop)
      (by fun_prop) (by fun_prop)
      (fun _ ↦ abs_mul_trig_le (by simp [abs_div, abs_of_pos Real.pi_pos]) (Real.abs_sin_le_one _))
      (fun _ ↦ abs_mul_trig_le (by simp [abs_div, abs_of_pos Real.pi_pos]) (Real.abs_cos_le_one _))
      (fun _ ↦ abs_mul_trig_le (by simp [abs_div, abs_of_pos Real.pi_pos]) (Real.abs_sin_le_one _))
  have hu2 : MemLp (blowUpVelocitySecondDeriv L M) 2 μ := by
    rw [htop]
    refine memLp_three_intervals hM (by positivity : 0 ≤ |L| * Real.pi ^ 2 / 2) (by fun_prop)
      (by fun_prop) (by fun_prop)
      (fun _ ↦ abs_mul_trig_le (by simp [abs_div, abs_of_pos (sq_pos_of_pos Real.pi_pos)])
        (Real.abs_cos_le_one _))
      (fun _ ↦ abs_mul_trig_le (by
        have : 0 ≤ |L| * Real.pi ^ 2 := by positivity
        simp only [abs_neg, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos Real.pi_pos),
          abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith) (Real.abs_sin_le_one _))
      (fun _ ↦ abs_mul_trig_le (by simp [abs_div, abs_of_pos (sq_pos_of_pos Real.pi_pos)])
        (Real.abs_cos_le_one _))
  have hw1 : TauCeti.HasWeakFDerivOn volume ⊤ (hu0.toLp (blowUpVelocity L M))
      (fun x ↦ _root_.innerSL ℝ ((hu1.toLp (blowUpVelocityDeriv L M)) x)) := by
    have hf_eq : fderiv ℝ (blowUpVelocity L M) =
        fun x ↦ _root_.innerSL ℝ (blowUpVelocityDeriv L M x) := by
      ext x; rw [(hasDerivAt_blowUpVelocity hM x).hasFDerivAt.fderiv]; simp
    have hloc : LocallyIntegrableOn (fderiv ℝ (blowUpVelocity L M)) (⊤ : Opens ℝ) volume := by
      rw [hf_eq]
      exact ((_root_.innerSL ℝ).continuous.comp hcont1).locallyIntegrable.locallyIntegrableOn _
    have hbase := TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦
      (hasDerivAt_blowUpVelocity hM x).differentiableAt
    rw [hf_eq] at hbase
    exact (hbase.congr_ae hu0.coeFn_toLp.symm).congr_ae_deriv
      (hu1.coeFn_toLp.mono fun _ hx ↦ congrArg (_root_.innerSL ℝ) hx.symm)
  let u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 :=
    TauCeti.W1p.mk (hu0.toLp (blowUpVelocity L M)) (hu1.toLp (blowUpVelocityDeriv L M)) hw1
  obtain ⟨K, hK⟩ := lipschitzWith_blowUpVelocityDeriv (L := L) hM
  have hw2 : TauCeti.HasWeakFDerivOn volume ⊤ (hu1.toLp (blowUpVelocityDeriv L M))
      (fun x ↦ _root_.innerSL ℝ ((hu2.toLp (blowUpVelocitySecondDeriv L M)) x)) := by
    let S : Finset ℝ := {-M, -M + 1, -1, 1, M - 1, M}
    have hae_not : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ S := by
      rw [ae_iff]; push Not; exact S.finite_toSet.countable.measure_zero volume
    have hlocLip : LocallyLipschitzOn (⊤ : Opens ℝ) (blowUpVelocityDeriv L M) :=
      fun _ _ ↦ ⟨K, univ, univ_mem, hK.lipschitzOnWith⟩
    have hbase : TauCeti.HasWeakFDerivOn volume ⊤ (blowUpVelocityDeriv L M)
        (fun x ↦ _root_.innerSL ℝ (blowUpVelocitySecondDeriv L M x)) :=
      hlocLip.hasWeakFDerivOn <| hae_not.mono fun x hx _ ↦ by
        rw [← innerSL_apply_eq_smulRight]
        exact (hasDerivAt_blowUpVelocityDeriv hM hx).hasFDerivAt
    exact (hbase.congr_ae hu1.coeFn_toLp.symm).congr_ae_deriv
      (hu2.coeFn_toLp.mono fun _ hx ↦ congrArg (_root_.innerSL ℝ) hx.symm)
  let v : TauCeti.W1p (volume : Measure ℝ) ⊤ 2 := TauCeti.W1p.mk
    (hu1.toLp (blowUpVelocityDeriv L M)) (hu2.toLp (blowUpVelocitySecondDeriv L M)) hw2
  have huv : TauCeti.h1ValueL v = TauCeti.h1DerivL u := by
    rw [TauCeti.h1ValueL_def, TauCeti.h1DerivL_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
      TauCeti.W1p.value_mk, TauCeti.W1p.gradient_mk]
  let w : TauCeti.Wkp (volume : Measure ℝ) ⊤ 2 2 := TauCeti.h2MkOfH1Deriv u v huv
  refine ⟨w, fun x ↦ ?_⟩
  have hae : (TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w : ℝ → ℝ) =ᵐ[volume]
      blowUpVelocity L M :=
    (TauCeti.Wkp.value_ae_eq_toZeroAtInfty (E := ℝ) (k := 2) (by simp) w).symm.trans <|
      (hu0.coeFn_toLp.filter_mono (ae_mono htop.ge)).mono fun y hy ↦ by
        rw [← TauCeti.coeFn_h2ValueL w y, TauCeti.h2ValueL_h2MkOfH1Deriv u v huv,
          TauCeti.coeFn_h1ValueL u y, TauCeti.W1p.value_mk, hy]
  exact congrFun ((Continuous.ae_eq_iff_eq (volume : Measure ℝ)
    (TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w).continuous hcont0).mp hae) x

/-! ### `L²(ℝ)` norm bound and initial momentum lower bound -/

private lemma hasCompactSupport_of_vanish_on_blowUp (L : ℝ) {M : ℝ} (hM : 2 < M) {f : ℝ → ℝ}
    (hf : ∀ x, blowUpVelocity L M x = 0 → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun _ hx ↦
    by_contra fun hm ↦ hx (hf _ (blowUpVelocity_eq_zero_of_abs_ge hM
      (lt_of_not_ge (mt abs_le.mp hm)).le))

/-- Square-integrability of `blowUpVelocity L M` on `ℝ` for `2 < M`. -/
theorem integrable_blowUpVelocity_sq (L M : ℝ) (hM : 2 < M) :
    MeasureTheory.Integrable (fun x ↦ (blowUpVelocity L M x) ^ 2) :=
  ((continuous_blowUpVelocity L hM).pow 2).integrable_of_hasCompactSupport
    (hasCompactSupport_of_vanish_on_blowUp L hM fun _ h ↦ by simp [h])

/-- Sharp `L²(ℝ)` energy bound `∫ u_{L,M}² ≤ 2 L² M` for `0 < L` and `2 < M`. -/
theorem integral_blowUpVelocity_sq_le {L M : ℝ} (hL : 0 < L) (hM : 2 < M) :
    ∫ x : ℝ, (blowUpVelocity L M x) ^ 2 ≤ 2 * L ^ 2 * M := by
  have hcompl : ∀ x ∉ Ioc (-M) M, (blowUpVelocity L M x) ^ 2 = 0 := fun x hx ↦ by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with h | h
    · rw [blowUp_le_neg h, sq, mul_zero]
    · rw [blowUp_ge hM h.le, sq, mul_zero]
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hcompl).symm]
  have hle : ∫ x in Ioc (-M) M, (blowUpVelocity L M x) ^ 2 ≤ ∫ _ in Ioc (-M) M, L ^ 2 := by
    refine setIntegral_mono_on (integrable_blowUpVelocity_sq L M hM).integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun x _ ↦ ?_
    have hab := abs_blowUpVelocity_le (x := x) hL hM
    nlinarith [sq_abs (blowUpVelocity L M x), abs_nonneg (blowUpVelocity L M x)]
  refine hle.trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]; ring

private lemma disj_Ioc {a b c d : ℝ} (hbc : b ≤ c) : Disjoint (Ioc a b) (Ioc c d) :=
  Set.disjoint_left.2 fun _ x y ↦ by linarith [x.2, y.1]

/-- Initial momentum lower bound `(L / 2) (inf ρ₀) M² < ∫ x ρ₀(x) u_{L,M}(x) dx` for `0 < L`,
`4 ≤ M`, and any continuous strictly positive density `ρ₀` equal to `1` outside `(-R, R)`. -/
theorem integral_mul_rho0_blowUpVelocity_gt {L M : ℝ} (hL : 0 < L) (hM : 4 ≤ M)
    {ρ₀ : ℝ → ℝ} (hρ₀_cont : Continuous ρ₀) (hρ₀_pos : ∀ x, 0 < ρ₀ x)
    (hρ₀_supp : ∃ R > 0, ∀ x, R ≤ |x| → ρ₀ x = 1) :
    L / 2 * (sInf (Set.range ρ₀)) * M ^ 2 < ∫ x : ℝ, x * ρ₀ x * blowUpVelocity L M x := by
  have hM2 : 2 < M := by linarith
  obtain ⟨R, hR, hsupp⟩ := hρ₀_supp
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : -R ≤ R)) hρ₀_cont.continuousOn
  set m : ℝ := min 1 (ρ₀ x₀)
  have hm_le : ∀ x, m ≤ ρ₀ x := fun x ↦ by
    by_cases hx : R ≤ |x|
    · rw [hsupp x hx]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (hx₀ (abs_le.mp (not_le.mp hx).le))
  have hinf_pos : 0 < sInf (Set.range ρ₀) := lt_of_lt_of_le (lt_min one_pos (hρ₀_pos x₀))
    (le_csInf (Set.range_nonempty ρ₀) fun _ ⟨x, hx⟩ ↦ hx ▸ hm_le x)
  have hinf_le : ∀ x, sInf (Set.range ρ₀) ≤ ρ₀ x := fun x ↦
    csInf_le ⟨m, by rintro _ ⟨y, rfl⟩; exact hm_le y⟩ ⟨x, rfl⟩
  have hcont_u := continuous_blowUpVelocity L hM2
  have hint_u : Integrable (fun x ↦ x * blowUpVelocity L M x) :=
    (continuous_id.mul hcont_u).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_on_blowUp L hM2 fun _ h ↦ by simp [h])
  have hint_rho : Integrable (fun x ↦ x * ρ₀ x * blowUpVelocity L M x) :=
    ((continuous_id.mul hρ₀_cont).mul hcont_u).integrable_of_hasCompactSupport
      (hasCompactSupport_of_vanish_on_blowUp L hM2 fun _ h ↦ by simp [h])
  have hmono_rho : sInf (Set.range ρ₀) * ∫ x : ℝ, x * blowUpVelocity L M x ≤
      ∫ x : ℝ, x * ρ₀ x * blowUpVelocity L M x := by
    rw [← integral_const_mul]
    refine integral_mono (hint_u.const_mul _) hint_rho fun x ↦ ?_
    rw [show x * ρ₀ x * blowUpVelocity L M x = ρ₀ x * (x * blowUpVelocity L M x) by ring]
    exact mul_le_mul_of_nonneg_right (hinf_le x) (mul_blowUpVelocity_nonneg hL hM2)
  let S₁ : Set ℝ := Ioc (-M + 1) (-1)
  let S₂ : Set ℝ := Ioc 0 1
  let S₃ : Set ℝ := Ioc 1 (M - 1)
  have hsub_int : (∫ x in S₁, x * blowUpVelocity L M x) + (∫ x in S₂, x * blowUpVelocity L M x) +
      (∫ x in S₃, x * blowUpVelocity L M x) ≤ ∫ x : ℝ, x * blowUpVelocity L M x := by
    rw [← setIntegral_union (disj_Ioc (by linarith)) measurableSet_Ioc hint_u.integrableOn
        hint_u.integrableOn,
      ← setIntegral_union ((disj_Ioc (by linarith)).union_left (disj_Ioc le_rfl))
        measurableSet_Ioc hint_u.integrableOn hint_u.integrableOn]
    exact setIntegral_le_integral hint_u
      (Eventually.of_forall fun _ ↦ mul_blowUpVelocity_nonneg hL hM2)
  have hint_neg_plat : ∫ x in S₁, x * blowUpVelocity L M x = L / 2 * (M ^ 2 - 2 * M) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ (-L) * x)
        (fun x hx ↦ by rw [blowUp_neg_plat hx.1.le hx.2]; ring),
      ← intervalIntegral.integral_of_le (by linarith : -M + 1 ≤ -1),
      intervalIntegral.integral_const_mul, integral_id]; ring
  have hint_pos_plat : ∫ x in S₃, x * blowUpVelocity L M x = L / 2 * (M ^ 2 - 2 * M) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun x ↦ L * x)
        (fun x hx ↦ by rw [blowUp_pos_plat hM2 hx.1.le hx.2]; ring),
      ← intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ M - 1),
      intervalIntegral.integral_const_mul, integral_id]; ring
  have hint_mid_pos : 0 < ∫ x in S₂, x * blowUpVelocity L M x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_blowUpVelocity_nonneg hL hM2) hint_u.integrableOn]
    refine lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono (fun x hx ↦ ⟨ne_of_gt (by
      dsimp only; rw [blowUp_mid (L := L) hM2 (by linarith [hx.1]) hx.2.le]
      exact mul_pos hx.1 (mul_pos hL (Real.sin_pos_of_pos_of_lt_pi
        (by positivity [hx.1]) (by nlinarith [Real.pi_pos, hx.2])))), ⟨hx.1, hx.2.le⟩⟩ :
      Ioo (0 : ℝ) 1 ⊆ Function.support (fun x ↦ x * blowUpVelocity L M x) ∩ S₂))
  have hlt_u : L / 2 * M ^ 2 < ∫ x : ℝ, x * blowUpVelocity L M x := by
    have hsq : 0 ≤ L / 2 * M * (M - 4) := mul_nonneg (by positivity) (by linarith)
    linarith [hsub_int, hint_neg_plat, hint_pos_plat, hint_mid_pos]
  calc L / 2 * sInf (Set.range ρ₀) * M ^ 2 = sInf (Set.range ρ₀) * (L / 2 * M ^ 2) := by ring
    _ < sInf (Set.range ρ₀) * ∫ x : ℝ, x * blowUpVelocity L M x :=
      mul_lt_mul_of_pos_left hlt_u hinf_pos
    _ ≤ ∫ x : ℝ, x * ρ₀ x * blowUpVelocity L M x := hmono_rho

/-! ### Disproof of the printed formula in the source preprint -/

/-- Verbatim printed initial velocity formula from the source preprint (`main.tex` lines 233–241),
which has `L cos(π(x + M))` on `(-1, 1]` and `(L / 2) cos(π(x + M)) + L / 2` on `(M - 1, M]`. -/
@[nolint defsWithUnderscore] def printedBlowUpVelocity (L M x : ℝ) : ℝ :=
  if x ≤ -M then 0
  else if x ≤ -M + 1 then L / 2 * Real.cos (Real.pi * (x + M)) - L / 2
  else if x ≤ -1 then -L
  else if x ≤ 1 then L * Real.cos (Real.pi * (x + M))
  else if x ≤ M - 1 then L
  else if x ≤ M then L / 2 * Real.cos (Real.pi * (x + M)) + L / 2
  else 0

/-- Defining equation for `printedBlowUpVelocity`. -/
theorem printedBlowUpVelocity_def (L M x : ℝ) :
    printedBlowUpVelocity L M x = if x ≤ -M then 0
      else if x ≤ -M + 1 then L / 2 * Real.cos (Real.pi * (x + M)) - L / 2
      else if x ≤ -1 then -L else if x ≤ 1 then L * Real.cos (Real.pi * (x + M))
      else if x ≤ M - 1 then L
      else if x ≤ M then L / 2 * Real.cos (Real.pi * (x + M)) + L / 2 else 0 := (rfl)

/-- The verbatim printed formula `printedBlowUpVelocity L M` fails to be continuous on `ℝ` for
every `L > 0` and `M > 2`. -/
theorem printedBlowUpVelocity_not_continuous {L M : ℝ} (hL : 0 < L) (hM : 2 < M) :
    ¬ Continuous (printedBlowUpVelocity L M) := by
  intro hc
  have hlim_neg1 : Tendsto (printedBlowUpVelocity L M) (𝓝[>] (-1))
      (𝓝 (L * Real.cos (Real.pi * (-1 + M)))) := by
    have hc0 : Continuous fun x : ℝ ↦ L * Real.cos (Real.pi * (x + M)) := by fun_prop
    refine (hc0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1)))) fun x hx ↦ by
        have h1 := mem_Ioi.mp hx.1; have h2 := mem_Iio.mp hx.2
        rw [printedBlowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith))
  have hlim_pos1 : Tendsto (printedBlowUpVelocity L M) (𝓝[>] 1) (𝓝 L) := by
    refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : (1 : ℝ) < M - 1)))) fun x hx ↦ by
        have h1 := mem_Ioi.mp hx.1; have h2 := mem_Iio.mp hx.2
        rw [printedBlowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith))
  have hm1 : printedBlowUpVelocity L M (-1) = -L := by
    rw [printedBlowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith)
  have hp1 : printedBlowUpVelocity L M 1 = L * Real.cos (Real.pi * (1 + M)) := by
    rw [printedBlowUpVelocity_def]; split_ifs <;> first | rfl | exact False.elim (by linarith)
  have heq_neg1 : L * Real.cos (Real.pi * (-1 + M)) = -L := tendsto_nhds_unique hlim_neg1
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hm1]))
  have heq_pos1 : L = L * Real.cos (Real.pi * (1 + M)) := tendsto_nhds_unique hlim_pos1
    ((hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hp1]))
  rw [show Real.pi * (1 + M) = Real.pi * (-1 + M) + 2 * Real.pi by ring,
    Real.cos_add_two_pi] at heq_pos1
  linarith

/-- Consequently, `printedBlowUpVelocity L M` is not `C¹(ℝ)` for any `L > 0` and `M > 2`. -/
theorem printedBlowUpVelocity_not_contDiff_one {L M : ℝ} (hL : 0 < L) (hM : 2 < M) :
    ¬ ContDiff ℝ 1 (printedBlowUpVelocity L M) :=
  fun h ↦ printedBlowUpVelocity_not_continuous hL hM h.continuous

/-- Consequently, `printedBlowUpVelocity L M` admits no representative in `H²(ℝ)` for any `L > 0`
and `M > 2`. -/
theorem printedBlowUpVelocity_not_mem_h2 {L M : ℝ} (hL : 0 < L) (hM : 2 < M) :
    ¬ ∃ w : TauCeti.Wkp (MeasureTheory.volume : MeasureTheory.Measure ℝ) ⊤ 2 2,
      ∀ x : ℝ, TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w x =
        printedBlowUpVelocity L M x := by
  rintro ⟨w, hw⟩
  have hcont : Continuous (fun x ↦ TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w x) :=
    (TauCeti.Wkp.toZeroAtInfty (E := ℝ) (k := 2) (by simp) w).continuous
  simp only [hw] at hcont
  exact printedBlowUpVelocity_not_continuous hL hM hcont

end Papers.arxiv_2202_05634
