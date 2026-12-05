module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Guanghua Shi, "Norm Inequalities Related to
Heinz and Logarithmic Means", arXiv:2206.05632 (v1), https://arxiv.org/abs/2206.05632. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral
public import PaperLib.Analysis.SpecialFunctions.LogarithmicMean

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar Heinz Mean and Generalized Logarithmic Mean

This module formalizes the scalar Heinz mean $H_t(a, b)$ and the generalized logarithmic mean
$L_s(a, b)$ from Sections 1--2 of Guanghua Shi, *"Norm Inequalities Related to Heinz and
Logarithmic Means"* (`arXiv:2206.05632v1`), building on `Real.logMean` from
`PaperLib.Analysis.SpecialFunctions.LogarithmicMean` and `Real.sinhc` from
`PaperLib.Analysis.SpecialFunctions.HyperbolicSineIntegral`.

## Main declarations

* `Papers.arxiv_2206_05632.heinzMean`: the Heinz mean
  $H_t(a, b) = (a^{1 - t} b^t + a^t b^{1 - t}) / 2$, together with symmetry, reflection, endpoint,
  midpoint, homogeneity, positivity, and exponential identities.
* `Papers.arxiv_2206_05632.genLogMean`: the generalized logarithmic mean
  $L_s(a, b) = (1 - 2s)^{-1} \int_s^{1 - s} a^v b^{1 - v} \, dv$ ($s \ne 1 / 2$) and
  $L_{1 / 2}(a, b) = a^{1 / 2} b^{1 / 2}$, together with endpoint reduction to `Real.logMean`,
  symmetry, reflection, homogeneity, quotient, exponential, positivity, and continuity at $1 / 2$.

## Source correspondence

* `main.tex` (`arXiv:2206.05632v1`):
  - Section 1 (Heinz mean $H_t$ and classical logarithmic mean $L$): `heinzMean` and its basic
    identities.
  - Section 2, lines 148--150 (generalized logarithmic mean $L_s$): `genLogMean`, `genLogMean_zero`,
    `genLogMean_eq_div_log_sub`, `tendsto_genLogMean_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_05632

open Filter MeasureTheory Set Real
open scoped Topology

/-! ### Heinz mean -/

/-- The Heinz mean of `a` and `b` at parameter `t`, defined by
`(a ^ (1 - t) * b ^ t + a ^ t * b ^ (1 - t)) / 2`. -/
noncomputable def heinzMean (t a b : ℝ) : ℝ :=
  (a ^ (1 - t) * b ^ t + a ^ t * b ^ (1 - t)) / 2

/-- Definitional unfolding of `heinzMean`. -/
theorem heinzMean_def (t a b : ℝ) :
    heinzMean t a b = (a ^ (1 - t) * b ^ t + a ^ t * b ^ (1 - t)) / 2 :=
  heinzMean.eq_def t a b

/-- Diagonal evaluation `heinzMean t a a = a` for `0 ≤ a`. -/
@[simp, grind =]
theorem heinzMean_self (t : ℝ) {a : ℝ} (ha : 0 ≤ a) : heinzMean t a a = a := by
  rw [heinzMean_def]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hzero : (0 : ℝ) ^ (1 - t) * (0 : ℝ) ^ t = 0 := by
      by_cases ht : t = 0
      · subst ht; simp
      · rw [zero_rpow ht, mul_zero]
    have hzero' : (0 : ℝ) ^ t * (0 : ℝ) ^ (1 - t) = 0 := by
      rw [mul_comm, hzero]
    rw [hzero, hzero', add_zero, zero_div]
  · rw [← rpow_add ha_pos, ← rpow_add ha_pos]
    norm_num

/-- Symmetry of the Heinz mean: `heinzMean t a b = heinzMean t b a`. -/
theorem heinzMean_comm (t a b : ℝ) : heinzMean t a b = heinzMean t b a := by
  simp only [heinzMean_def]
  ring

/-- Reflection symmetry in the parameter: `heinzMean (1 - t) a b = heinzMean t a b`. -/
theorem heinzMean_one_sub (t a b : ℝ) : heinzMean (1 - t) a b = heinzMean t a b := by
  simp only [heinzMean_def, sub_sub_cancel]
  ring

/-- Endpoint evaluation at `t = 0`: `heinzMean 0 a b = (a + b) / 2`. -/
@[simp, grind =]
theorem heinzMean_zero (a b : ℝ) : heinzMean 0 a b = (a + b) / 2 := by
  simp [heinzMean_def]

/-- Endpoint evaluation at `t = 1`: `heinzMean 1 a b = (a + b) / 2`. -/
@[simp, grind =]
theorem heinzMean_one (a b : ℝ) : heinzMean 1 a b = (a + b) / 2 := by
  simp [heinzMean_def, add_comm]

/-- Midpoint evaluation at `t = 1 / 2`: `heinzMean (1 / 2) a b = a ^ (1 / 2) * b ^ (1 / 2)`. -/
theorem heinzMean_half (a b : ℝ) :
    heinzMean (1 / 2) a b = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
  rw [heinzMean_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  ring

/-- Midpoint evaluation as a square root for `0 ≤ a` and `0 ≤ b`:
`heinzMean (1 / 2) a b = √(a * b)`. -/
theorem heinzMean_half_eq_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    heinzMean (1 / 2) a b = √(a * b) := by
  rw [heinzMean_half, ← mul_rpow ha hb, sqrt_eq_rpow]

/-- Positive homogeneity of the Heinz mean on the left for `0 ≤ c`, `0 ≤ a`, `0 ≤ b`. -/
theorem heinzMean_mul_left (t : ℝ) {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    heinzMean t (c * a) (c * b) = c * heinzMean t a b := by
  rw [heinzMean_def, heinzMean_def, mul_rpow hc ha, mul_rpow hc hb, mul_rpow hc ha, mul_rpow hc hb]
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hzero : (0 : ℝ) ^ (1 - t) * a ^ (1 - t) * ((0 : ℝ) ^ t * b ^ t) = 0 := by
      by_cases ht : t = 0
      · subst ht; simp
      · rw [zero_rpow ht, zero_mul, mul_zero]
    have hzero' : (0 : ℝ) ^ t * a ^ t * ((0 : ℝ) ^ (1 - t) * b ^ (1 - t)) = 0 := by
      by_cases ht : t = 0
      · subst ht; simp
      · rw [zero_rpow ht, zero_mul, zero_mul]
    rw [hzero, hzero', add_zero, zero_div, zero_mul]
  · have hc1 : c ^ (1 - t) * c ^ t = c := by
      rw [← rpow_add hc_pos]
      norm_num
    have hc2 : c ^ t * c ^ (1 - t) = c := by
      rw [mul_comm, hc1]
    calc
      (c ^ (1 - t) * a ^ (1 - t) * (c ^ t * b ^ t) +
          c ^ t * a ^ t * (c ^ (1 - t) * b ^ (1 - t))) / 2
        = ((c ^ (1 - t) * c ^ t) * (a ^ (1 - t) * b ^ t) +
            (c ^ t * c ^ (1 - t)) * (a ^ t * b ^ (1 - t))) / 2 := by ring
      _ = c * ((a ^ (1 - t) * b ^ t + a ^ t * b ^ (1 - t)) / 2) := by rw [hc1, hc2]; ring

/-- Strict positivity `0 < heinzMean t a b` for `0 < a` and `0 < b`. -/
theorem heinzMean_pos (t : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < heinzMean t a b := by
  rw [heinzMean_def]
  have h1 : 0 < a ^ (1 - t) * b ^ t := mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
  have h2 : 0 < a ^ t * b ^ (1 - t) := mul_pos (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
  linarith

/-- Exponential evaluation of `heinzMean`:
`heinzMean t (exp x) (exp y) = exp ((x + y) / 2) * cosh ((1 - 2 * t) * ((x - y) / 2))`. -/
theorem heinzMean_exp (t x y : ℝ) :
    heinzMean t (exp x) (exp y) = exp ((x + y) / 2) * cosh ((1 - 2 * t) * ((x - y) / 2)) := by
  have h1 : x * (1 - t) + y * t = (x + y) / 2 + (1 - 2 * t) * ((x - y) / 2) := by ring
  have h2 : x * t + y * (1 - t) = (x + y) / 2 + -((1 - 2 * t) * ((x - y) / 2)) := by ring
  rw [heinzMean_def, ← exp_mul, ← exp_mul, ← exp_mul, ← exp_mul, ← exp_add, ← exp_add, h1, h2,
    cosh_eq, mul_div_assoc' (exp _), mul_add, ← exp_add, ← exp_add]

/-! ### Private logarithmic mean helpers -/

private lemma logMean_eq_integral_symm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.logMean a b = ∫ v in (0 : ℝ)..1, a ^ v * b ^ (1 - v) := by
  rw [logMean_comm, logMean_eq_integral hb ha]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [mul_comm]

private lemma logMean_eq_div_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Real.logMean a b = (a - b) / (log a - log b) := by
  have hlog : log a - log b ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (log_injOn_pos ha hb h)
  exact (eq_div_iff hlog).mpr (by rw [mul_comm, sub_log_mul_logMean ha hb])

/-! ### Generalized logarithmic mean -/

/-- The generalized logarithmic mean of `a` and `b` at parameter `s`, defined by
`(1 - 2 * s)⁻¹ * ∫ v in s..(1 - s), a ^ v * b ^ (1 - v)` for `s ≠ 1 / 2` and
`a ^ (1 / 2) * b ^ (1 / 2)` at `s = 1 / 2`. -/
noncomputable def genLogMean (s a b : ℝ) : ℝ :=
  if s = 1 / 2 then a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)
  else (1 - 2 * s)⁻¹ * ∫ v in s..(1 - s), a ^ v * b ^ (1 - v)

/-- Definitional unfolding of `genLogMean`. -/
theorem genLogMean_def (s a b : ℝ) :
    genLogMean s a b = if s = 1 / 2 then a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)
      else (1 - 2 * s)⁻¹ * ∫ v in s..(1 - s), a ^ v * b ^ (1 - v) :=
  genLogMean.eq_def s a b

/-- Formula for `genLogMean` away from `s = 1 / 2`. -/
theorem genLogMean_of_ne_half {s : ℝ} (hs : s ≠ 1 / 2) (a b : ℝ) :
    genLogMean s a b = (1 - 2 * s)⁻¹ * ∫ v in s..(1 - s), a ^ v * b ^ (1 - v) := by
  rw [genLogMean_def, ite_eq_right]
  intro h
  exact absurd h hs

/-- Midpoint evaluation at `s = 1 / 2`. -/
theorem genLogMean_half (a b : ℝ) :
    genLogMean (1 / 2) a b = a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
  simp [genLogMean_def]

/-- Midpoint evaluation at `s = 2⁻¹` (`simp`-normal form). -/
@[simp, grind =]
theorem genLogMean_inv_two (a b : ℝ) :
    genLogMean (2⁻¹) a b = a ^ (2⁻¹ : ℝ) * b ^ (2⁻¹ : ℝ) := by
  simpa only [one_div] using genLogMean_half a b

/-- Reduction to `Real.logMean` at `s = 0` for `0 < a` and `0 < b`. -/
@[simp, grind =]
theorem genLogMean_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    genLogMean 0 a b = Real.logMean a b := by
  rw [genLogMean_of_ne_half (by norm_num), logMean_eq_integral_symm ha hb]
  simp

/-- Diagonal evaluation `genLogMean s a a = a` for `0 < a`. -/
@[simp, grind =]
theorem genLogMean_self (s : ℝ) {a : ℝ} (ha : 0 < a) : genLogMean s a a = a := by
  by_cases hs : s = 1 / 2
  · subst hs
    rw [genLogMean_half, ← rpow_add ha]
    norm_num
  · rw [genLogMean_of_ne_half hs]
    have hconst : ∫ v in s..(1 - s), a ^ v * a ^ (1 - v) = ∫ _ in s..(1 - s), a := by
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [← rpow_add ha]
      norm_num
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul,
      show (1 - s) - s = 1 - 2 * s by ring, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr fun h ↦ hs (by linarith)), one_mul]

/-- Reflection symmetry in the parameter: `genLogMean (1 - s) a b = genLogMean s a b`. -/
theorem genLogMean_one_sub (s a b : ℝ) : genLogMean (1 - s) a b = genLogMean s a b := by
  by_cases hs : s = 1 / 2
  · subst hs
    norm_num
  · have hs' : 1 - s ≠ 1 / 2 := fun h ↦ hs (by linarith)
    rw [genLogMean_of_ne_half hs', genLogMean_of_ne_half hs, sub_sub_cancel,
      intervalIntegral.integral_symm (1 - s) s,
      show 1 - 2 * (1 - s) = -(1 - 2 * s) by ring, inv_neg]
    ring

/-- Symmetry in `a` and `b`: `genLogMean s a b = genLogMean s b a`. -/
theorem genLogMean_comm (s a b : ℝ) : genLogMean s a b = genLogMean s b a := by
  by_cases hs : s = 1 / 2
  · subst hs
    rw [genLogMean_half, genLogMean_half, mul_comm]
  · rw [genLogMean_of_ne_half hs, genLogMean_of_ne_half hs]
    congr 1
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun v ↦ b ^ v * a ^ (1 - v)) 1 (a := s) (b := 1 - s)
    simp only [sub_sub_cancel] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    rw [mul_comm]

/-- Positive homogeneity of `genLogMean` on the left for `0 ≤ c`, `0 ≤ a`, `0 ≤ b`. -/
theorem genLogMean_mul_left (s : ℝ) {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    genLogMean s (c * a) (c * b) = c * genLogMean s a b := by
  by_cases hs : s = 1 / 2
  · subst hs
    simp only [genLogMean_half, mul_rpow hc ha, mul_rpow hc hb]
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp
    · calc
        c ^ (1 / 2 : ℝ) * a ^ (1 / 2 : ℝ) * (c ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))
          = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by ring
        _ = c * (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
          rw [← rpow_add hc_pos]
          norm_num
  · rw [genLogMean_of_ne_half hs, genLogMean_of_ne_half hs]
    rcases hc.eq_or_lt with rfl | hc_pos
    · have hzero : ∀ v : ℝ, (0 : ℝ) ^ v * (0 : ℝ) ^ (1 - v) = 0 := fun v ↦ by
        by_cases hv : v = 0
        · subst hv; simp
        · rw [zero_rpow hv, zero_mul]
      simp [hzero]
    · have hint :
          ∫ v in s..(1 - s), (c * a) ^ v * (c * b) ^ (1 - v) =
            ∫ v in s..(1 - s), c * (a ^ v * b ^ (1 - v)) := by
        refine intervalIntegral.integral_congr fun v _ ↦ ?_
        rw [mul_rpow hc ha, mul_rpow hc hb]
        have hc1 : c ^ v * c ^ (1 - v) = c := by
          rw [← rpow_add hc_pos]
          norm_num
        calc
          c ^ v * a ^ v * (c ^ (1 - v) * b ^ (1 - v))
            = (c ^ v * c ^ (1 - v)) * (a ^ v * b ^ (1 - v)) := by ring
          _ = c * (a ^ v * b ^ (1 - v)) := by rw [hc1]
      rw [hint, intervalIntegral.integral_const_mul]
      ring

/-- Quotient formula for `genLogMean` away from `s = 1 / 2` and off the diagonal `a = b`:
`genLogMean s a b =`
`(a ^ (1 - s) * b ^ s - a ^ s * b ^ (1 - s)) / ((1 - 2 * s) * (log a - log b))`. -/
theorem genLogMean_eq_div_log_sub {s a b : ℝ} (hs : s ≠ 1 / 2) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    genLogMean s a b =
      (a ^ (1 - s) * b ^ s - a ^ s * b ^ (1 - s)) / ((1 - 2 * s) * (log a - log b)) := by
  let c : ℝ := log a - log b
  have hc : c ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (log_injOn_pos ha hb h)
  have hrew : ∀ v : ℝ, a ^ v * b ^ (1 - v) = b * exp (v * c) := fun v ↦ by
    calc
      a ^ v * b ^ (1 - v) = exp (log a * v + log b * (1 - v)) := by
        rw [rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add]
      _ = exp (log b + v * c) := by
        congr 1
        dsimp only [c]
        ring
      _ = b * exp (v * c) := by rw [exp_add, exp_log hb]
  have hderiv : ∀ v ∈ uIcc s (1 - s),
      HasDerivAt (fun u : ℝ ↦ b * exp (u * c) / c) (a ^ v * b ^ (1 - v)) v := by
    intro v _
    have h1 : HasDerivAt (fun u : ℝ ↦ u * c) c v := by
      simpa using (hasDerivAt_id' v).mul_const c
    have h2 : HasDerivAt (fun u : ℝ ↦ b * exp (u * c) / c) (b * (exp (v * c) * c) / c) v :=
      ((h1.exp).const_mul b).div_const c
    refine h2.congr_deriv ?_
    rw [hrew v]
    field_simp
  have hint : IntervalIntegrable (fun v : ℝ ↦ a ^ v * b ^ (1 - v)) volume s (1 - s) := by
    have heq : (fun v : ℝ ↦ a ^ v * b ^ (1 - v)) = fun v : ℝ ↦ b * exp (v * c) := funext hrew
    rw [heq]
    exact (by fun_prop : Continuous fun v : ℝ ↦ b * exp (v * c)).intervalIntegrable s (1 - s)
  have hs_ne : 1 - 2 * s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (by linarith)
  rw [genLogMean_of_ne_half hs, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    ← hrew (1 - s), ← hrew s, sub_sub_cancel]
  dsimp only [c]
  field_simp

/-- Exponential evaluation of `genLogMean`:
`genLogMean s (exp x) (exp y) = exp ((x + y) / 2) * sinhc ((1 - 2 * s) * ((x - y) / 2))`. -/
theorem genLogMean_exp (s x y : ℝ) :
    genLogMean s (exp x) (exp y) =
      exp ((x + y) / 2) * sinhc ((1 - 2 * s) * ((x - y) / 2)) := by
  by_cases hs : s = 1 / 2
  · subst hs
    rw [genLogMean_half, ← exp_mul, ← exp_mul, ← exp_add]
    have harg : (1 - 2 * (1 / 2 : ℝ)) * ((x - y) / 2) = 0 := by ring
    rw [harg, sinhc_zero, mul_one]
    congr 1
    ring
  · by_cases hxy : x = y
    · subst hxy
      rw [genLogMean_self s (exp_pos x)]
      simp
    · have hexp_ne : exp x ≠ exp y := fun h ↦ hxy (exp_injective h)
      have hs_ne : 1 - 2 * s ≠ 0 := sub_ne_zero.mpr fun h ↦ hs (by linarith)
      have harg_ne : (1 - 2 * s) * ((x - y) / 2) ≠ 0 :=
        mul_ne_zero hs_ne (div_ne_zero (sub_ne_zero.mpr hxy) two_ne_zero)
      rw [genLogMean_eq_div_log_sub hs (exp_pos x) (exp_pos y) hexp_ne, log_exp, log_exp,
        sinhc_of_ne_zero harg_ne, sinh_eq, ← exp_mul, ← exp_mul, ← exp_mul, ← exp_mul,
        ← exp_add, ← exp_add]
      have hmul :
          exp ((x + y) / 2) *
              ((exp ((1 - 2 * s) * ((x - y) / 2)) - exp (-((1 - 2 * s) * ((x - y) / 2)))) / 2) =
            (exp (x * (1 - s) + y * s) - exp (x * s + y * (1 - s))) / 2 := by
        rw [mul_div_assoc', mul_sub, ← exp_add, ← exp_add]
        have h1 : (x + y) / 2 + (1 - 2 * s) * ((x - y) / 2) = x * (1 - s) + y * s := by ring
        have h2 : (x + y) / 2 + -((1 - 2 * s) * ((x - y) / 2)) = x * s + y * (1 - s) := by ring
        rw [h1, h2]
      rw [mul_div_assoc', hmul]
      field_simp

/-- Strict positivity `0 < genLogMean s a b` for all `s : ℝ` and `0 < a`, `0 < b`. -/
theorem genLogMean_pos (s : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < genLogMean s a b := by
  rw [← exp_log ha, ← exp_log hb, genLogMean_exp]
  exact mul_pos (exp_pos _) (sinhc_pos _)

/-- Continuity of `s ↦ genLogMean s a b` at `s = 1 / 2` for `0 < a` and `0 < b`:
`genLogMean s a b → a ^ (1 / 2) * b ^ (1 / 2)` as `s → 1 / 2`. -/
theorem tendsto_genLogMean_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun s ↦ genLogMean s a b) (𝓝 (1 / 2))
      (𝓝 (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ))) := by
  have heq : (fun s ↦ genLogMean s a b) =
      fun s ↦ exp ((log a + log b) / 2) * sinhc ((1 - 2 * s) * ((log a - log b) / 2)) := by
    ext s
    nth_rw 1 [← exp_log ha, ← exp_log hb]
    exact genLogMean_exp s (log a) (log b)
  rw [heq]
  have hcont : Continuous fun s : ℝ ↦
      exp ((log a + log b) / 2) * sinhc ((1 - 2 * s) * ((log a - log b) / 2)) :=
    continuous_const.mul (continuous_sinhc.comp
      ((continuous_const.sub (continuous_const.mul continuous_id)).mul continuous_const))
  have hval :
      exp ((log a + log b) / 2) * sinhc ((1 - 2 * (1 / 2 : ℝ)) * ((log a - log b) / 2)) =
        a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
    have h0 : (1 - 2 * (1 / 2 : ℝ)) * ((log a - log b) / 2) = 0 := by ring
    rw [h0, sinhc_zero, mul_one, rpow_def_of_pos ha, rpow_def_of_pos hb, ← exp_add]
    congr 1
    ring
  rw [← hval]
  exact hcont.continuousAt.tendsto

end Papers.arxiv_2206_05632
