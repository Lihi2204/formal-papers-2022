module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Bertrand's paradox on a
   monitor", arXiv:2211.06749, https://arxiv.org/abs/2211.06749. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 4 Limiting Circle Density and Closed-Form Referee Integral

This module formalizes Section 4 of Martin Klazar, *Bertrand's paradox on a monitor*
(`arXiv:2211.06749`), under standard Lean axioms: the limiting circle probability density
$f(\varphi) = (|\sin\varphi| + |\cos\varphi|)/8$, its normalization on $[0, 2\pi]$, and the exact
closed-form evaluation of the referee's double integral
$\int_0^{2\pi}\int_{2\pi/3}^{4\pi/3} f(x) f(x+y)\,dy\,dx = \frac{1+\sqrt{3}}{8} -
\frac{\pi(2-\sqrt{3})}{96}$.

## Main declarations

* `bertrandMonitorProb`, `bertrandMonitorProb_def`, `bertrandMonitorProb_bounds`,
  `bertrandMonitorProb_ne_one_third`: exact limiting discrete Bertrand probability and decimal
  enclosure showing it differs from $1 / 3$.
* `monitorCircleDensity`, `monitorCircleDensity_def`, `monitorCircleDensity_nonneg`,
  `continuous_monitorCircleDensity`, `monitorCircleDensity_periodic_pi_div_two`,
  `monitorCircleDensity_periodic_two_pi`, `integral_monitorCircleDensity_zero_two_pi`: limiting
  circle probability density $f(\varphi)$.
* `integral_monitorCircleDensity_double`: exact closed-form evaluation of the referee's double
  integral.

## Source correspondence

Maps Section 4 (lines 47, 195, 831–892) of `main.tex` in
`arXiv:2211.06749`:
* `bertrandMonitorProb`, `bertrandMonitorProb_bounds`, `bertrandMonitorProb_ne_one_third` (47, 195,
  831–838).
* `monitorCircleDensity`, `integral_monitorCircleDensity_zero_two_pi`,
  `integral_monitorCircleDensity_double` (845–892).

## Formalization Notes

None in Section 4; see `CoinAndContinuumModels` for Solution 5.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2211_06749

/-- Exact limiting discrete Bertrand probability
$\mathrm{Pr}_{\mathrm{Be},\,\Box} = \frac{1 + \sqrt{3}}{8} - \frac{\pi(2 - \sqrt{3})}{96}$. -/
@[expose] noncomputable def bertrandMonitorProb : ℝ :=
  (1 + Real.sqrt 3) / 8 - Real.pi * (2 - Real.sqrt 3) / 96

/-- Definitional equation for `bertrandMonitorProb`. -/
theorem bertrandMonitorProb_def :
    bertrandMonitorProb = (1 + Real.sqrt 3) / 8 - Real.pi * (2 - Real.sqrt 3) / 96 := rfl

/-- Decimal enclosure $0.33273 < \mathrm{Pr}_{\mathrm{Be},\,\Box} < 0.33274$. -/
theorem bertrandMonitorProb_bounds :
    0.33273 < bertrandMonitorProb ∧ bertrandMonitorProb < 0.33274 := by
  have hs_lo : (1.732050 : ℝ) < Real.sqrt 3 := by
    refine lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 3 < (1.732051 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hprod_lo : (3.141592 : ℝ) * (2 - 1.732051) < Real.pi * (2 - Real.sqrt 3) := by
    nlinarith
  have hprod_hi : Real.pi * (2 - Real.sqrt 3) < (3.141593 : ℝ) * (2 - 1.732050) := by
    nlinarith
  rw [bertrandMonitorProb_def]
  constructor <;> linarith

/-- The limiting monitor Bertrand probability differs from Bertrand's Solution 1 value $1 / 3$. -/
theorem bertrandMonitorProb_ne_one_third : bertrandMonitorProb ≠ 1 / 3 := by
  intro h
  linarith [bertrandMonitorProb_bounds.2]

/-- Limiting circle probability density $f(\varphi) = (|\sin \varphi| + |\cos \varphi|) / 8$ from
Section 4 of Klazar (`arXiv:2211.06749`). -/
@[expose] noncomputable def monitorCircleDensity (φ : ℝ) : ℝ :=
  (|Real.sin φ| + |Real.cos φ|) / 8

/-- Definitional equation for `monitorCircleDensity`. -/
theorem monitorCircleDensity_def (φ : ℝ) :
    monitorCircleDensity φ = (|Real.sin φ| + |Real.cos φ|) / 8 := rfl

/-- The limiting circle density `monitorCircleDensity` is everywhere nonnegative. -/
theorem monitorCircleDensity_nonneg (φ : ℝ) : 0 ≤ monitorCircleDensity φ := by
  rw [monitorCircleDensity_def]; positivity

/-- Continuity of the limiting circle density `monitorCircleDensity`. -/
@[continuity, fun_prop]
theorem continuous_monitorCircleDensity : Continuous monitorCircleDensity := by
  unfold monitorCircleDensity
  exact ((Real.continuous_sin.abs).add (Real.continuous_cos.abs)).div_const 8

/-- The limiting circle density `monitorCircleDensity` has period $\pi / 2$. -/
theorem monitorCircleDensity_periodic_pi_div_two :
    Function.Periodic monitorCircleDensity (Real.pi / 2) := fun φ ↦ by
  rw [monitorCircleDensity_def, monitorCircleDensity_def, Real.sin_add_pi_div_two,
    Real.cos_add_pi_div_two, abs_neg, add_comm]

/-- The limiting circle density `monitorCircleDensity` has period $2 \pi$. -/
theorem monitorCircleDensity_periodic_two_pi :
    Function.Periodic monitorCircleDensity (2 * Real.pi) := fun φ ↦ by
  rw [monitorCircleDensity_def, monitorCircleDensity_def, Real.sin_add_two_pi,
    Real.cos_add_two_pi]

private theorem integral_monitorCircleDensity_quarter :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), monitorCircleDensity φ = 1 / 4 := by
  have hcongr : ∫ φ in (0 : ℝ)..(Real.pi / 2), monitorCircleDensity φ =
      ∫ φ in (0 : ℝ)..(Real.pi / 2), (Real.sin φ + Real.cos φ) / 8 := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hφ
    rw [monitorCircleDensity_def,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])),
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)]
  have hsin_int : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ =
      (-Real.cos (Real.pi / 2)) - (-Real.cos 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ by simpa using (Real.hasDerivAt_cos x).neg)
      (Real.continuous_sin.intervalIntegrable _ _)
  have hcos_int : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ =
      Real.sin (Real.pi / 2) - Real.sin 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _)
  rw [hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _),
    hsin_int, hcos_int]
  simp only [Real.cos_zero, Real.cos_pi_div_two, Real.sin_zero, Real.sin_pi_div_two]
  norm_num

/-- The limiting circle density `monitorCircleDensity` integrates to $1$ over $[0, 2\pi]$. -/
theorem integral_monitorCircleDensity_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), monitorCircleDensity φ = 1 := by
  have h4 := monitorCircleDensity_periodic_pi_div_two.intervalIntegral_add_zsmul_eq (4 : ℤ) 0
    (fun a b ↦ continuous_monitorCircleDensity.intervalIntegrable a b)
  rw [zero_add, zsmul_eq_mul, Int.cast_ofNat, zero_add] at h4
  have h2pi : (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi := by ring
  rw [h2pi, integral_monitorCircleDensity_quarter] at h4
  rw [h4]; norm_num

private noncomputable def circleAutocorr (y : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * Real.pi), monitorCircleDensity x * monitorCircleDensity (x + y)

private theorem circleAutocorr_periodic_pi_div_two :
    Function.Periodic circleAutocorr (Real.pi / 2) := fun y ↦ by
  dsimp only [circleAutocorr]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [show x + (y + Real.pi / 2) = (x + y) + Real.pi / 2 by ring,
    monitorCircleDensity_periodic_pi_div_two (x + y)]

private theorem circleAutocorr_eq_four_mul (y : ℝ) :
    circleAutocorr y =
      4 * ∫ x in (0 : ℝ)..(Real.pi / 2),
        monitorCircleDensity x * monitorCircleDensity (x + y) := by
  dsimp only [circleAutocorr]
  have hper : Function.Periodic (fun x ↦ monitorCircleDensity x * monitorCircleDensity (x + y))
      (Real.pi / 2) := fun x ↦ by
    dsimp only
    rw [monitorCircleDensity_periodic_pi_div_two x,
      add_right_comm, monitorCircleDensity_periodic_pi_div_two (x + y)]
  have h4 := hper.intervalIntegral_add_zsmul_eq (4 : ℤ) 0 (fun a b ↦
    (continuous_monitorCircleDensity.mul
      (continuous_monitorCircleDensity.comp
        (continuous_id.add continuous_const))).intervalIntegrable a b)
  rw [zero_add, zsmul_eq_mul, Int.cast_ofNat, zero_add] at h4
  have h2pi : (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi := by ring
  rw [h2pi] at h4
  simpa [zsmul_eq_mul] using h4

private theorem circleAutocorr_formula_Icc {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ Real.pi / 2) :
    circleAutocorr y =
      ((Real.pi / 2 + 1 - y) * Real.cos y + (y + 1) * Real.sin y) / 16 := by
  rw [circleAutocorr_eq_four_mul]
  let φ := fun x ↦ monitorCircleDensity x * monitorCircleDensity (x + y)
  have hcont : Continuous φ := continuous_monitorCircleDensity.mul
    (continuous_monitorCircleDensity.comp (continuous_id.add continuous_const))
  have hsplit : (∫ x in (0 : ℝ)..(Real.pi / 2 - y), φ x) +
      (∫ x in (Real.pi / 2 - y)..(Real.pi / 2), φ x) =
      ∫ x in (0 : ℝ)..(Real.pi / 2), φ x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (Real.pi / 2 - y))
      (hcont.intervalIntegrable (Real.pi / 2 - y) (Real.pi / 2))
  have hI1 : ∫ x in (0 : ℝ)..(Real.pi / 2 - y), φ x =
      (∫ x in (0 : ℝ)..(Real.pi / 2 - y),
        (Real.sin x + Real.cos x) * (Real.sin (x + y) + Real.cos (x + y))) / 64 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hsinx : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, hy0, Real.pi_pos])
    have hcosx : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, hy0]⟩
    have hsinxy : 0 ≤ Real.sin (x + y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, hy0]) (by linarith [hx.2, Real.pi_pos])
    have hcosxy : 0 ≤ Real.cos (x + y) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, hy0, Real.pi_pos], by linarith [hx.2]⟩
    dsimp only [φ]
    rw [monitorCircleDensity_def, monitorCircleDensity_def, abs_of_nonneg hsinx,
      abs_of_nonneg hcosx, abs_of_nonneg hsinxy, abs_of_nonneg hcosxy]
    ring
  have hI2 : ∫ x in (Real.pi / 2 - y)..(Real.pi / 2), φ x =
      (∫ x in (Real.pi / 2 - y)..(Real.pi / 2),
        (Real.sin x + Real.cos x) * (Real.sin (x + y) - Real.cos (x + y))) / 64 := by
    rw [← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hsinx : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, hy1]) (by linarith [hx.2, Real.pi_pos])
    have hcosx : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, hy1, Real.pi_pos], hx.2⟩
    have hsinxy : 0 ≤ Real.sin (x + y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1, Real.pi_pos]) (by linarith [hx.2, hy1])
    have hcosxy : Real.cos (x + y) ≤ 0 := by
      have h1 : 0 ≤ Real.sin (x + y - Real.pi / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2, hy1, Real.pi_pos])
      rw [Real.sin_sub_pi_div_two] at h1
      linarith
    dsimp only [φ]
    rw [monitorCircleDensity_def, monitorCircleDensity_def, abs_of_nonneg hsinx,
      abs_of_nonneg hcosx, abs_of_nonneg hsinxy, abs_of_nonpos hcosxy]
    ring
  let F₁ : ℝ → ℝ := fun x ↦ x * Real.cos y - Real.cos (2 * x + y) / 2
  have hF₁ : ∀ x ∈ Set.uIcc 0 (Real.pi / 2 - y),
      HasDerivAt F₁ ((Real.sin x + Real.cos x) * (Real.sin (x + y) + Real.cos (x + y))) x := by
    intro x _
    have hd1 : HasDerivAt (fun t ↦ t * Real.cos y) (Real.cos y) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.cos y)
    have hd2 : HasDerivAt (fun t ↦ Real.cos (2 * t + y)) (-Real.sin (2 * x + y) * 2) x := by
      have hc := (Real.hasDerivAt_cos (2 * x + y)).comp x
        (((hasDerivAt_id x).const_mul 2).add_const y)
      have hmul : -Real.sin (2 * x + y) * (2 * 1) = -Real.sin (2 * x + y) * 2 := by ring
      rwa [hmul] at hc
    have hsub : HasDerivAt F₁ (Real.cos y - -Real.sin (2 * x + y) * 2 / 2) x :=
      hd1.sub (hd2.div_const 2)
    have hval : Real.cos y - -Real.sin (2 * x + y) * 2 / 2 =
        (Real.sin x + Real.cos x) * (Real.sin (x + y) + Real.cos (x + y)) := by
      rw [show 2 * x + y = x + (x + y) by ring, Real.sin_add]
      have hcosy : Real.cos y = Real.cos (x + y) * Real.cos x + Real.sin (x + y) * Real.sin x := by
        rw [← Real.cos_sub]; congr 1; ring
      rw [hcosy]; ring
    exact hval ▸ hsub
  let F₂ : ℝ → ℝ := fun x ↦ x * Real.sin y - Real.sin (2 * x + y) / 2
  have hF₂ : ∀ x ∈ Set.uIcc (Real.pi / 2 - y) (Real.pi / 2),
      HasDerivAt F₂ ((Real.sin x + Real.cos x) * (Real.sin (x + y) - Real.cos (x + y))) x := by
    intro x _
    have hd1 : HasDerivAt (fun t ↦ t * Real.sin y) (Real.sin y) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.sin y)
    have hd2 : HasDerivAt (fun t ↦ Real.sin (2 * t + y)) (Real.cos (2 * x + y) * 2) x := by
      have hc := (Real.hasDerivAt_sin (2 * x + y)).comp x
        (((hasDerivAt_id x).const_mul 2).add_const y)
      have hmul : Real.cos (2 * x + y) * (2 * 1) = Real.cos (2 * x + y) * 2 := by ring
      rwa [hmul] at hc
    have hsub : HasDerivAt F₂ (Real.sin y - Real.cos (2 * x + y) * 2 / 2) x :=
      hd1.sub (hd2.div_const 2)
    have hval : Real.sin y - Real.cos (2 * x + y) * 2 / 2 =
        (Real.sin x + Real.cos x) * (Real.sin (x + y) - Real.cos (x + y)) := by
      rw [show 2 * x + y = x + (x + y) by ring, Real.cos_add]
      have hsiny : Real.sin y = Real.sin (x + y) * Real.cos x - Real.cos (x + y) * Real.sin x := by
        rw [← Real.sin_sub]; congr 1; ring
      rw [hsiny]; ring
    exact hval ▸ hsub
  have hc1 : Continuous fun x ↦
      (Real.sin x + Real.cos x) * (Real.sin (x + y) + Real.cos (x + y)) :=
    (Real.continuous_sin.add Real.continuous_cos).mul
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).add
        (Real.continuous_cos.comp (continuous_id.add continuous_const)))
  have hc2 : Continuous fun x ↦
      (Real.sin x + Real.cos x) * (Real.sin (x + y) - Real.cos (x + y)) :=
    (Real.continuous_sin.add Real.continuous_cos).mul
      ((Real.continuous_sin.comp (continuous_id.add continuous_const)).sub
        (Real.continuous_cos.comp (continuous_id.add continuous_const)))
  have hv1 : ∫ x in (0 : ℝ)..(Real.pi / 2 - y),
      (Real.sin x + Real.cos x) * (Real.sin (x + y) + Real.cos (x + y)) =
      F₁ (Real.pi / 2 - y) - F₁ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁ (hc1.intervalIntegrable _ _)
  have hv2 : ∫ x in (Real.pi / 2 - y)..(Real.pi / 2),
      (Real.sin x + Real.cos x) * (Real.sin (x + y) - Real.cos (x + y)) =
      F₂ (Real.pi / 2) - F₂ (Real.pi / 2 - y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂ (hc2.intervalIntegrable _ _)
  have hs_pi_sub : Real.sin (2 * (Real.pi / 2 - y) + y) = Real.sin y := by
    rw [show 2 * (Real.pi / 2 - y) + y = Real.pi - y by ring, Real.sin_pi_sub]
  have hc_pi_sub : Real.cos (2 * (Real.pi / 2 - y) + y) = -Real.cos y := by
    rw [show 2 * (Real.pi / 2 - y) + y = Real.pi - y by ring, Real.cos_pi_sub]
  have hs_pi_add : Real.sin (2 * (Real.pi / 2) + y) = -Real.sin y := by
    rw [show 2 * (Real.pi / 2) + y = y + Real.pi by ring, Real.sin_add_pi]
  rw [← hsplit, hI1, hI2, hv1, hv2]
  simp only [F₁, F₂, zero_mul, mul_zero, zero_add, hs_pi_sub, hc_pi_sub, hs_pi_add]
  ring

private theorem integral_circleAutocorr_formula {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ Real.pi / 2) :
    ∫ y in a..b, circleAutocorr y =
      (((Real.pi / 2 + 2 - b) * Real.sin b - (b + 2) * Real.cos b) -
       ((Real.pi / 2 + 2 - a) * Real.sin a - (a + 2) * Real.cos a)) / 16 := by
  have hcongr : ∫ y in a..b, circleAutocorr y =
      ∫ y in a..b, ((Real.pi / 2 + 1 - y) * Real.cos y + (y + 1) * Real.sin y) / 16 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le hab] at hy
    exact circleAutocorr_formula_Icc (ha.trans hy.1) (hy.2.trans hb)
  let G : ℝ → ℝ := fun y ↦
    ((Real.pi / 2 + 2 - y) * Real.sin y - (y + 2) * Real.cos y) / 16
  have hG : ∀ y ∈ Set.uIcc a b,
      HasDerivAt G (((Real.pi / 2 + 1 - y) * Real.cos y + (y + 1) * Real.sin y) / 16) y := by
    intro y _
    have hlin1 : HasDerivAt (fun t : ℝ ↦ (Real.pi / 2 + 2) - t) (0 - 1) y :=
      (hasDerivAt_const y (Real.pi / 2 + 2)).sub (hasDerivAt_id y)
    have h1 : HasDerivAt (fun t ↦ (Real.pi / 2 + 2 - t) * Real.sin t)
        ((-1) * Real.sin y + (Real.pi / 2 + 2 - y) * Real.cos y) y := by
      convert hlin1.mul (Real.hasDerivAt_sin y) using 1
      ring
    have hlin2 : HasDerivAt (fun t : ℝ ↦ t + 2) (1 + 0) y :=
      (hasDerivAt_id y).add (hasDerivAt_const y 2)
    have h2 : HasDerivAt (fun t ↦ (t + 2) * Real.cos t)
        (1 * Real.cos y + (y + 2) * (-Real.sin y)) y := by
      convert hlin2.mul (Real.hasDerivAt_cos y) using 1
      ring
    convert (h1.sub h2).div_const 16 using 1
    ring
  have hc : Continuous fun y ↦
      ((Real.pi / 2 + 1 - y) * Real.cos y + (y + 1) * Real.sin y) / 16 :=
    (((continuous_const.sub continuous_id).mul Real.continuous_cos).add
      ((continuous_id.add continuous_const).mul Real.continuous_sin)).div_const 16
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hc.intervalIntegrable _ _)]
  simp only [G]
  ring

private theorem integral_circleAutocorr_quarter :
    ∫ y in (0 : ℝ)..(Real.pi / 2), circleAutocorr y = 1 / 4 := by
  rw [integral_circleAutocorr_formula le_rfl (by positivity) le_rfl]
  simp only [Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]
  ring

private theorem continuous_circleAutocorr : Continuous circleAutocorr := by
  rw [Metric.continuous_iff]
  intro y₀ ε hε
  have hunif : UniformContinuousOn monitorCircleDensity
      (Set.Icc (y₀ - 1) (2 * Real.pi + y₀ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous_monitorCircleDensity.continuousOn
  have hMb : ∀ x, |monitorCircleDensity x| ≤ 1 := fun x ↦ by
    rw [abs_of_nonneg (monitorCircleDensity_nonneg x), monitorCircleDensity_def]
    have h1 : |Real.sin x| ≤ 1 := by simpa using Real.abs_sin_le_one x
    have h2 : |Real.cos x| ≤ 1 := by simpa using Real.abs_cos_le_one x
    linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (ε / (2 * (2 * Real.pi))) (by positivity)
  refine ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, fun y hy ↦ ?_⟩
  have hsub : circleAutocorr y - circleAutocorr y₀ =
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        monitorCircleDensity x * (monitorCircleDensity (x + y) - monitorCircleDensity (x + y₀)) :=
    by
      dsimp only [circleAutocorr]
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun x _ ↦ by ring
      · exact (continuous_monitorCircleDensity.mul
          (continuous_monitorCircleDensity.comp
            (continuous_id.add continuous_const))).intervalIntegrable _ _
      · exact (continuous_monitorCircleDensity.mul
          (continuous_monitorCircleDensity.comp
            (continuous_id.add continuous_const))).intervalIntegrable _ _
  rw [Real.dist_eq, hsub]
  have hy_lt1 : |y - y₀| < 1 := by
    rw [← Real.dist_eq]
    exact lt_of_lt_of_le hy (min_le_right _ _)
  have hy_ltδ : dist y y₀ < δ₁ := lt_of_lt_of_le hy (min_le_left _ _)
  have hnorm_le : ‖∫ x in (0 : ℝ)..(2 * Real.pi),
      monitorCircleDensity x * (monitorCircleDensity (x + y) - monitorCircleDensity (x + y₀))‖ ≤
      (1 * (ε / (2 * (2 * Real.pi)))) * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [Set.uIoc_of_le (by positivity)] at hx
    rw [Real.norm_eq_abs, abs_mul]
    have hx_mem0 : x + y₀ ∈ Set.Icc (y₀ - 1) (2 * Real.pi + y₀ + 1) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_mem : x + y ∈ Set.Icc (y₀ - 1) (2 * Real.pi + y₀ + 1) := by
      have h1 : -1 < y - y₀ := (abs_lt.mp hy_lt1).1
      have h2 : y - y₀ < 1 := (abs_lt.mp hy_lt1).2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hd : dist (x + y) (x + y₀) < δ₁ := by
      simpa [Real.dist_eq] using hy_ltδ
    have h1 := hδ₁ (x + y) hx_mem (x + y₀) hx_mem0 hd
    rw [Real.dist_eq] at h1
    exact mul_le_mul (hMb x) h1.le (abs_nonneg _) one_pos.le
  rw [Real.norm_eq_abs] at hnorm_le
  have hval : (1 * (ε / (2 * (2 * Real.pi)))) * |2 * Real.pi - 0| = ε / 2 := by
    rw [sub_zero, abs_of_pos (by positivity)]
    field_simp [Real.pi_pos.ne']
  linarith

private theorem integral_circleAutocorr_middle :
    ∫ y in (Real.pi / 6)..(Real.pi / 3), circleAutocorr y =
      bertrandMonitorProb - 1 / 4 := by
  rw [integral_circleAutocorr_formula (by positivity) (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])]
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six, Real.cos_pi_div_six,
    bertrandMonitorProb_def]
  ring

/-- Exact closed-form evaluation of the referee's double integral from Section 4 of
`arXiv:2211.06749`:
$\int_0^{2\pi} \int_{2\pi/3}^{4\pi/3} f(x) f(x + y)\,dy\,dx = \frac{1 + \sqrt{3}}{8} -
\frac{\pi(2 - \sqrt{3})}{96}$. -/
theorem integral_monitorCircleDensity_double :
    (∫ x in (0 : ℝ)..(2 * Real.pi),
      ∫ y in (2 * Real.pi / 3)..(4 * Real.pi / 3),
        monitorCircleDensity x * monitorCircleDensity (x + y)) = bertrandMonitorProb := by
  have hcont : Continuous fun p : ℝ × ℝ ↦
      monitorCircleDensity p.1 * monitorCircleDensity (p.1 + p.2) :=
    (continuous_monitorCircleDensity.comp continuous_fst).mul
      (continuous_monitorCircleDensity.comp (continuous_fst.add continuous_snd))
  have hint_prod : IntegrableOn
      (fun p : ℝ × ℝ ↦ monitorCircleDensity p.1 * monitorCircleDensity (p.1 + p.2))
      (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (2 * Real.pi / 3) (4 * Real.pi / 3)) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_ioc : IntegrableOn
      (fun p : ℝ × ℝ ↦ monitorCircleDensity p.1 * monitorCircleDensity (p.1 + p.2))
      (Set.Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Ioc (2 * Real.pi / 3) (4 * Real.pi / 3)) :=
    hint_prod.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hfub : (∫ x in (0 : ℝ)..(2 * Real.pi),
        ∫ y in (2 * Real.pi / 3)..(4 * Real.pi / 3),
          monitorCircleDensity x * monitorCircleDensity (x + y)) =
      ∫ y in (2 * Real.pi / 3)..(4 * Real.pi / 3), circleAutocorr y := by
    have h_int_swap : Integrable
        (Function.uncurry fun x y : ℝ ↦ monitorCircleDensity x * monitorCircleDensity (x + y))
        ((volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).prod
          (volume.restrict (Set.Ioc (2 * Real.pi / 3) (4 * Real.pi / 3)))) := by
      rw [Measure.prod_restrict]
      exact hint_ioc
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    simp_rw [intervalIntegral.integral_of_le
      (by linarith [Real.pi_pos] : 2 * Real.pi / 3 ≤ 4 * Real.pi / 3)]
    change (∫ x in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫ y in Set.Ioc (2 * Real.pi / 3) (4 * Real.pi / 3),
          monitorCircleDensity x * monitorCircleDensity (x + y)) =
      ∫ y in Set.Ioc (2 * Real.pi / 3) (4 * Real.pi / 3), circleAutocorr y
    rw [integral_integral_swap h_int_swap]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    dsimp only [circleAutocorr]
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hc := continuous_circleAutocorr
  have hsplit : ∫ y in (2 * Real.pi / 3)..(4 * Real.pi / 3), circleAutocorr y =
      (∫ y in (2 * Real.pi / 3)..(5 * Real.pi / 6), circleAutocorr y) +
      (∫ y in (5 * Real.pi / 6)..(4 * Real.pi / 3), circleAutocorr y) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have hleft : ∫ y in (2 * Real.pi / 3)..(5 * Real.pi / 6), circleAutocorr y =
      ∫ y in (Real.pi / 6)..(Real.pi / 3), circleAutocorr y := by
    have hshift : ∫ y in (Real.pi / 6)..(Real.pi / 3), circleAutocorr (y + Real.pi / 2) =
        ∫ y in (Real.pi / 6 + Real.pi / 2)..(Real.pi / 3 + Real.pi / 2), circleAutocorr y :=
      intervalIntegral.integral_comp_add_right circleAutocorr (Real.pi / 2)
    have hper : ∫ y in (Real.pi / 6)..(Real.pi / 3), circleAutocorr (y + Real.pi / 2) =
        ∫ y in (Real.pi / 6)..(Real.pi / 3), circleAutocorr y :=
      intervalIntegral.integral_congr fun y _ ↦ circleAutocorr_periodic_pi_div_two y
    rw [show Real.pi / 6 + Real.pi / 2 = 2 * Real.pi / 3 by ring,
      show Real.pi / 3 + Real.pi / 2 = 5 * Real.pi / 6 by ring] at hshift
    exact (hper.symm.trans hshift).symm
  have hright : ∫ y in (5 * Real.pi / 6)..(4 * Real.pi / 3), circleAutocorr y =
      ∫ y in (0 : ℝ)..(Real.pi / 2), circleAutocorr y := by
    have hper2 := circleAutocorr_periodic_pi_div_two.intervalIntegral_add_eq
      (5 * Real.pi / 6) (0 : ℝ)
    rw [zero_add, show 5 * Real.pi / 6 + Real.pi / 2 = 4 * Real.pi / 3 by ring] at hper2
    exact hper2
  rw [hfub, hsplit, hleft, hright, integral_circleAutocorr_middle, integral_circleAutocorr_quarter]
  ring

end Papers.arxiv_2211_06749
