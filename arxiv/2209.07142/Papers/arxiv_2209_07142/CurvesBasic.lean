module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Piecewise

/-!
# Hopf–Lax Exponents, Piecewise Helpers, Case 1 Curves, and Cases 3–5 Coordinates

This module defines the Hopf–Lax interval exponents, two-jump density potentials, reusable
piecewise measurability, continuity, and square-root helpers, all Case 1 (`u_a < 0`, `u_b > 0`)
characteristic/shock curves and velocity profile, and the shared triple-intersection coordinates
`(x*, t*)` for Cases 3–5 (`u_a > 0`, `u_b < 0`) of Abhishek Das's paper `arXiv:2209.07142v2`.

## Main declarations

* `Papers.arxiv_2209_07142.expLeft`, `Papers.arxiv_2209_07142.expMid`,
  `Papers.arxiv_2209_07142.expRight`, `Papers.arxiv_2209_07142.twoJumpPotential`:
  Hopf–Lax interval exponents and two-jump density potential.
* `Papers.arxiv_2209_07142.measurable_sqrt_mul_const`,
  `Papers.arxiv_2209_07142.continuous_sqrt_mul_const`,
  `Papers.arxiv_2209_07142.measurable_pw1`, `Papers.arxiv_2209_07142.measurable_pw2`,
  `Papers.arxiv_2209_07142.measurable_pw3`, `Papers.arxiv_2209_07142.continuousOn_pw_Ici`,
  `Papers.arxiv_2209_07142.sqrt_mul_sq_div_two`,
  `Papers.arxiv_2209_07142.sqrt_mul_sq_div_neg_two`:
  reusable piecewise measurability, continuity on `[0, ∞)`, and square-root helpers.
* Case 1 (`u_a < 0`, `u_b > 0`): `Papers.arxiv_2209_07142.case1GammaA`,
  `Papers.arxiv_2209_07142.case1GammaB`, `Papers.arxiv_2209_07142.case1GammaC`,
  `Papers.arxiv_2209_07142.case1GammaD`, `Papers.arxiv_2209_07142.case1Velocity`,
  `Papers.arxiv_2209_07142.case1GammaC_le_case1GammaD`,
  `Papers.arxiv_2209_07142.continuousOn_case1GammaC`,
  `Papers.arxiv_2209_07142.continuousOn_case1GammaD`,
  `Papers.arxiv_2209_07142.measurable_case1GammaC`,
  `Papers.arxiv_2209_07142.measurable_case1GammaD`.
* Cases 3–5 common intersection coordinates (`u_a > 0`, `u_b < 0`):
  `Papers.arxiv_2209_07142.case34XStar`, `Papers.arxiv_2209_07142.case34TStar`,
  `Papers.arxiv_2209_07142.a_lt_case34XStar`, `Papers.arxiv_2209_07142.case34XStar_lt_b`,
  `Papers.arxiv_2209_07142.case34_pa_eq_pb_at_tStar`,
  `Papers.arxiv_2209_07142.case34_line_eq_xStar_at_tStar`,
  `Papers.arxiv_2209_07142.case34_pa_le_b_of_le_tStar`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v2`):
  Theorem statement, Case 1 curves and limit velocity, and Cases 3–5 triple-intersection
  coordinates `(x*, t*)` (lines 296–801).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2209_07142

/-! ### 1. Hopf–Lax Exponents and Two-Jump Potential -/

section ExponentsAndPotential

/-- Hopf–Lax exponent for `(-∞, a]`: `0` for `x ≤ a` and `(x - a)^2 / (2 * t)` for `x > a`. -/
def expLeft (a x t : ℝ) : ℝ :=
  if x ≤ a then 0 else (x - a) ^ 2 / (2 * t)
/-- Unfolding lemma for `expLeft`. -/
theorem expLeft_def (a x t : ℝ) :
    expLeft a x t = if x ≤ a then 0 else (x - a) ^ 2 / (2 * t) := by rfl
@[simp, grind =]
theorem expLeft_of_le {a x : ℝ} (h : x ≤ a) (t : ℝ) : expLeft a x t = 0 := by simp [expLeft_def, h]
@[simp, grind =]
theorem expLeft_of_lt {a x : ℝ} (h : a < x) (t : ℝ) :
    expLeft a x t = (x - a) ^ 2 / (2 * t) := by simp [expLeft_def, not_le.mpr h]

/-- Hopf–Lax exponent for `[a, b]`: `u_a` plus `(a - x)^2 / (2 * t)` for `x < a`, `0` on
`[a, b]`, and `(x - b)^2 / (2 * t)` for `x > b`. -/
def expMid (a b u_a x t : ℝ) : ℝ :=
  u_a + if x < a then (a - x) ^ 2 / (2 * t) else if x ≤ b then 0 else (x - b) ^ 2 / (2 * t)
/-- Unfolding lemma for `expMid`. -/
theorem expMid_def (a b u_a x t : ℝ) :
    expMid a b u_a x t = u_a + if x < a then (a - x) ^ 2 / (2 * t)
      else if x ≤ b then 0 else (x - b) ^ 2 / (2 * t) := by rfl
@[simp, grind =]
theorem expMid_of_lt {a b u_a x : ℝ} (h : x < a) (t : ℝ) :
    expMid a b u_a x t = u_a + (a - x) ^ 2 / (2 * t) := by simp [expMid_def, h]
@[simp, grind =]
theorem expMid_of_mem_Icc {a b u_a x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (t : ℝ) :
    expMid a b u_a x t = u_a := by simp [expMid_def, not_lt.mpr ha, hb]
@[simp, grind =]
theorem expMid_of_gt {a b u_a x : ℝ} (ha : a ≤ b) (hb : b < x) (t : ℝ) :
    expMid a b u_a x t = u_a + (x - b) ^ 2 / (2 * t) := by
  simp [expMid_def, not_lt.mpr (le_trans ha hb.le), not_le.mpr hb]

/-- Hopf–Lax exponent for `[b, ∞)`: `(u_a + u_b)` plus `(b - x)^2 / (2 * t)` for `x < b`. -/
def expRight (b u_a u_b x t : ℝ) : ℝ :=
  (u_a + u_b) + if x < b then (b - x) ^ 2 / (2 * t) else 0
/-- Unfolding lemma for `expRight`. -/
theorem expRight_def (b u_a u_b x t : ℝ) :
    expRight b u_a u_b x t =
      (u_a + u_b) + if x < b then (b - x) ^ 2 / (2 * t) else 0 := by rfl
@[simp, grind =]
theorem expRight_of_lt {b u_a u_b x : ℝ} (h : x < b) (t : ℝ) :
    expRight b u_a u_b x t = (u_a + u_b) + (b - x) ^ 2 / (2 * t) := by simp [expRight_def, h]
@[simp, grind =]
theorem expRight_of_le {b u_a u_b x : ℝ} (h : b ≤ x) (t : ℝ) :
    expRight b u_a u_b x t = u_a + u_b := by simp [expRight_def, not_lt.mpr h]

/-- Two-jump density potential taking values `0` for `x < γc`, `ρc` for `γc ≤ x < γd`, and
`ρc + ρd` for `γd ≤ x`. -/
def twoJumpPotential (ρc ρd γc γd x : ℝ) : ℝ :=
  if x < γc then 0 else if x < γd then ρc else ρc + ρd
/-- Unfolding lemma for `twoJumpPotential`. -/
theorem twoJumpPotential_def (ρc ρd γc γd x : ℝ) :
    twoJumpPotential ρc ρd γc γd x =
      if x < γc then 0 else if x < γd then ρc else ρc + ρd := by rfl
@[simp, grind =]
theorem twoJumpPotential_of_lt_left {ρc ρd γc γd x : ℝ} (h : x < γc) :
    twoJumpPotential ρc ρd γc γd x = 0 := by simp [twoJumpPotential_def, h]
@[simp, grind =]
theorem twoJumpPotential_of_mem_Ico {ρc ρd γc γd x : ℝ} (hc : γc ≤ x) (hd : x < γd) :
    twoJumpPotential ρc ρd γc γd x = ρc := by simp [twoJumpPotential_def, not_lt.mpr hc, hd]
@[simp, grind =]
theorem twoJumpPotential_of_le_right {ρc ρd γc γd x : ℝ} (hc : γc ≤ γd) (hd : γd ≤ x) :
    twoJumpPotential ρc ρd γc γd x = ρc + ρd := by
  simp [twoJumpPotential_def, not_lt.mpr (le_trans hc hd), not_lt.mpr hd]

end ExponentsAndPotential

/-! ### 2. Helpers for Piecewise Curves -/

section Helpers

/-- Measurability of `t ↦ √(k * t)` on `ℝ`. -/
theorem measurable_sqrt_mul_const (k : ℝ) : Measurable fun t : ℝ ↦ Real.sqrt (k * t) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)

/-- Continuity of `t ↦ √(k * t)` on `ℝ`. -/
theorem continuous_sqrt_mul_const (k : ℝ) : Continuous fun t : ℝ ↦ Real.sqrt (k * t) :=
  Real.continuous_sqrt.comp (continuous_const.mul continuous_id)

/-- Measurability of a two-branch piecewise function with threshold `s`. -/
theorem measurable_pw1 {s : ℝ} {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun t : ℝ ↦ if t ≤ s then f t else g t :=
  Measurable.ite measurableSet_Iic hf hg

/-- Measurability of a three-branch piecewise function with thresholds `s₁`, `s₂`. -/
theorem measurable_pw2 {s₁ s₂ : ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) :
    Measurable fun t : ℝ ↦ if t ≤ s₁ then f₁ t else if t ≤ s₂ then f₂ t else f₃ t :=
  measurable_pw1 h₁ (measurable_pw1 h₂ h₃)

/-- Measurability of a four-branch piecewise function with thresholds `s₁`, `s₂`, `s₃`. -/
theorem measurable_pw3 {s₁ s₂ s₃ : ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) (h₄ : Measurable f₄) :
    Measurable fun t : ℝ ↦
      if t ≤ s₁ then f₁ t else if t ≤ s₂ then f₂ t else if t ≤ s₃ then f₃ t else f₄ t :=
  measurable_pw1 h₁ (measurable_pw2 h₂ h₃ h₄)

/-- Continuity on `[0, ∞)` of a two-branch piecewise function matching at the threshold `s`. -/
theorem continuousOn_pw_Ici {s : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (heq : f s = g s) :
    ContinuousOn (fun t : ℝ ↦ if t ≤ s then f t else g t) (Ici 0) := by
  refine ContinuousOn.if ?_ hf.continuousOn hg.continuousOn
  intro t ht
  have hmem : t = s := by simpa using frontier_Iic_subset (a := s) ht.2
  subst hmem; exact heq

/-- Simplification `√(2 * k * (y^2 / (2 * k))) = y` for `k > 0` and `y ≥ 0`. -/
theorem sqrt_mul_sq_div_two {k y : ℝ} (hk : 0 < k) (hy : 0 ≤ y) :
    Real.sqrt (2 * k * (y ^ 2 / (2 * k))) = y := by
  rw [show 2 * k * (y ^ 2 / (2 * k)) = y ^ 2 by field_simp [hk.ne']]
  exact Real.sqrt_sq hy

/-- Simplification `√(-2 * k * (y^2 / (-2 * k))) = y` for `k < 0` and `y ≥ 0`. -/
theorem sqrt_mul_sq_div_neg_two {k y : ℝ} (hk : k < 0) (hy : 0 ≤ y) :
    Real.sqrt (-2 * k * (y ^ 2 / (-2 * k))) = y := by
  rw [show -2 * k * (y ^ 2 / (-2 * k)) = y ^ 2 by field_simp [hk.ne]]
  exact Real.sqrt_sq hy

end Helpers

/-! ### 3. Case 1: `u_a < 0`, `u_b > 0` -/

section Case1

/-- Left curve `γ_a(t) = a - √(-2 u_a t)` for Case 1 (`u_a < 0`, `u_b > 0`). -/
def case1GammaA (a u_a t : ℝ) : ℝ := a - Real.sqrt (-2 * u_a * t)
/-- Unfolding lemma for `case1GammaA`. -/
theorem case1GammaA_def (a u_a t : ℝ) :
    case1GammaA a u_a t = a - Real.sqrt (-2 * u_a * t) := by rfl

/-- Right curve `γ_b(t) = b + √(2 u_b t)` for Case 1 (`u_a < 0`, `u_b > 0`). -/
def case1GammaB (b u_b t : ℝ) : ℝ := b + Real.sqrt (2 * u_b * t)
/-- Unfolding lemma for `case1GammaB`. -/
theorem case1GammaB_def (b u_b t : ℝ) :
    case1GammaB b u_b t = b + Real.sqrt (2 * u_b * t) := by rfl

/-- Stationary left density curve `γ_c(t) = c` for Case 1 (`u_a < 0`, `u_b > 0`). -/
def case1GammaC (c _t : ℝ) : ℝ := c
/-- Unfolding lemma for `case1GammaC`. -/
theorem case1GammaC_def (c t : ℝ) : case1GammaC c t = c := by rfl

/-- Right density curve `γ_d` for Case 1 (`u_a < 0`, `u_b > 0`). -/
def case1GammaD (b d u_b t : ℝ) : ℝ :=
  if t ≤ (d - b) ^ 2 / (2 * u_b) then d else b + Real.sqrt (2 * u_b * t)
/-- Unfolding lemma for `case1GammaD`. -/
theorem case1GammaD_def (b d u_b t : ℝ) :
    case1GammaD b d u_b t =
      if t ≤ (d - b) ^ 2 / (2 * u_b) then d else b + Real.sqrt (2 * u_b * t) := by rfl
@[simp, grind =]
theorem case1GammaD_of_le {b d u_b t : ℝ} (ht : t ≤ (d - b) ^ 2 / (2 * u_b)) :
    case1GammaD b d u_b t = d := by simp [case1GammaD_def, ht]
@[simp, grind =]
theorem case1GammaD_of_gt {b d u_b t : ℝ} (ht : (d - b) ^ 2 / (2 * u_b) < t) :
    case1GammaD b d u_b t = b + Real.sqrt (2 * u_b * t) := by simp [case1GammaD_def, not_le.mpr ht]

/-- Piecewise limit velocity `u(x, t)` for Case 1 (`u_a < 0`, `u_b > 0`). -/
def case1Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if case1GammaA a u_a t < x ∧ x < a then (x - a) / t else if b < x ∧ x < case1GammaB b u_b t then
    (x - b) / t else 0
/-- Unfolding lemma for `case1Velocity`. -/
theorem case1Velocity_def (a b u_a u_b x t : ℝ) :
    case1Velocity a b u_a u_b x t = if case1GammaA a u_a t < x ∧ x < a then (x - a) / t else if b <
      x ∧ x < case1GammaB b u_b t then (x - b) / t else 0 := by rfl

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 1 (`c < b < d`). -/
theorem case1GammaC_le_case1GammaD {c b d u_b t : ℝ} (hcb : c < b) (hbd : b < d) :
    case1GammaC c t ≤ case1GammaD b d u_b t := by
  rw [case1GammaC_def, case1GammaD_def]
  split_ifs
  · exact le_trans hcb.le hbd.le
  · linarith [Real.sqrt_nonneg (2 * u_b * t)]

/-- Continuity of `case1GammaC` on `[0, ∞)`. -/
theorem continuousOn_case1GammaC (c : ℝ) : ContinuousOn (case1GammaC c) (Ici 0) :=
  continuous_const.continuousOn

/-- Continuity of `case1GammaD` on `[0, ∞)` for `b ≤ d` and `u_b > 0`. -/
theorem continuousOn_case1GammaD {b d u_b : ℝ} (hbd : b ≤ d) (hu_b : 0 < u_b) :
    ContinuousOn (case1GammaD b d u_b) (Ici 0) := by
  refine continuousOn_pw_Ici continuous_const
    (continuous_const.add (continuous_sqrt_mul_const (2 * u_b))) ?_
  rw [sqrt_mul_sq_div_two hu_b (sub_nonneg.mpr hbd)]; ring

/-- Measurability of `case1GammaC`. -/
theorem measurable_case1GammaC (c : ℝ) : Measurable (case1GammaC c) := measurable_const

/-- Measurability of `case1GammaD`. -/
theorem measurable_case1GammaD (b d u_b : ℝ) : Measurable (case1GammaD b d u_b) :=
  measurable_pw1 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))

end Case1

/-! ### 4. Cases 3, 4, and 5 Common Intersection Coordinates -/

section Case345Common

/-- Triple-intersection spatial coordinate `x*` for Cases 3–5 (`u_a > 0`, `u_b < 0`). -/
def case34XStar (a b u_a u_b : ℝ) : ℝ :=
  a + (b - a) * Real.sqrt u_a / (Real.sqrt u_a + Real.sqrt (-u_b))
/-- Unfolding lemma for `case34XStar`. -/
theorem case34XStar_def (a b u_a u_b : ℝ) :
    case34XStar a b u_a u_b =
      a + (b - a) * Real.sqrt u_a / (Real.sqrt u_a + Real.sqrt (-u_b)) := by rfl

/-- Triple-intersection time `t*` for Cases 3–5 (`u_a > 0`, `u_b < 0`). -/
def case34TStar (a b u_a u_b : ℝ) : ℝ :=
  (b - a) ^ 2 / (2 * (Real.sqrt u_a + Real.sqrt (-u_b)) ^ 2)
/-- Unfolding lemma for `case34TStar`. -/
theorem case34TStar_def (a b u_a u_b : ℝ) :
    case34TStar a b u_a u_b =
      (b - a) ^ 2 / (2 * (Real.sqrt u_a + Real.sqrt (-u_b)) ^ 2) := by rfl

/-- Strict inequality `a < x*` in Cases 3–5 (`a < b`, `u_a > 0`, `u_b < 0`). -/
theorem a_lt_case34XStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) : a < case34XStar a b u_a u_b := by
  rw [case34XStar_def]
  have h1 : 0 < (b - a) * Real.sqrt u_a := mul_pos (sub_pos.mpr hab) (Real.sqrt_pos.mpr hu_a)
  have h2 : 0 < Real.sqrt u_a + Real.sqrt (-u_b) :=
    add_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
  linarith [div_pos h1 h2]

/-- Strict inequality `x* < b` in Cases 3–5 (`a < b`, `u_a > 0`, `u_b < 0`). -/
theorem case34XStar_lt_b {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) : case34XStar a b u_a u_b < b := by
  rw [case34XStar_def]
  have hden : 0 < Real.sqrt u_a + Real.sqrt (-u_b) :=
    add_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
  have hfrac : (b - a) * Real.sqrt u_a / (Real.sqrt u_a + Real.sqrt (-u_b)) < b - a := by
    rw [div_lt_iff₀ hden]
    have hneg : 0 < (b - a) * Real.sqrt (-u_b) :=
      mul_pos (sub_pos.mpr hab) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
    linarith
  linarith

/-- Both parabolas `a + √(2 u_a t*)` and `b - √(-2 u_b t*)` meet at `x*` at time `t*`. -/
theorem case34_pa_eq_pb_at_tStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) :
    a + Real.sqrt (2 * u_a * case34TStar a b u_a u_b) = case34XStar a b u_a u_b ∧
    b - Real.sqrt (-2 * u_b * case34TStar a b u_a u_b) = case34XStar a b u_a u_b := by
  rw [case34TStar_def, case34XStar_def]
  set D := Real.sqrt u_a + Real.sqrt (-u_b)
  have hD : 0 < D := add_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨?_, ?_⟩
  · have hmul : 2 * u_a * ((b - a) ^ 2 / (2 * D ^ 2)) =
        ((b - a) * Real.sqrt u_a / D) ^ 2 := by
      field_simp [hD.ne']; rw [Real.sq_sqrt hu_a.le]
    rw [hmul, Real.sqrt_sq (by positivity)]
  · have hmul : -2 * u_b * ((b - a) ^ 2 / (2 * D ^ 2)) =
        ((b - a) * Real.sqrt (-u_b) / D) ^ 2 := by
      field_simp [hD.ne']; rw [Real.sq_sqrt (neg_pos.mpr hu_b).le]
    rw [hmul, Real.sqrt_sq (by positivity)]
    have hD_eq : Real.sqrt u_a + Real.sqrt (-u_b) = D := rfl
    field_simp [hD.ne']; nlinarith [hD_eq]

/-- The intermediate shock line `(a + b)/2 + (u_a + u_b)/(b - a) * t` passes through `x*`
at `t = t*`. -/
theorem case34_line_eq_xStar_at_tStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) :
    (a + b) / 2 + ((u_a + u_b) / (b - a)) * case34TStar a b u_a u_b =
      case34XStar a b u_a u_b := by
  rw [case34TStar_def, case34XStar_def]
  set D := Real.sqrt u_a + Real.sqrt (-u_b)
  have hD : 0 < D := add_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
  have hba0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  have huab : u_a + u_b = (Real.sqrt u_a - Real.sqrt (-u_b)) * D := by
    dsimp only [D]; nlinarith [Real.sq_sqrt hu_a.le, Real.sq_sqrt (neg_pos.mpr hu_b).le]
  rw [huab]
  have hD_eq : Real.sqrt u_a + Real.sqrt (-u_b) = D := rfl
  field_simp [hD.ne', hba0]; nlinarith [hD_eq]

/-- Monotonicity bound `a + √(2 u_a s) ≤ b` for `s ≤ t*` in Cases 3–5 (`a < b`, `u_a > 0`,
`u_b < 0`). -/
theorem case34_pa_le_b_of_le_tStar {a b u_a u_b s : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) (hs : s ≤ case34TStar a b u_a u_b) :
    a + Real.sqrt (2 * u_a * s) ≤ b := by
  have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * u_a))
  linarith [(case34_pa_eq_pb_at_tStar hab hu_a hu_b).1, case34XStar_lt_b hab hu_a hu_b]

end Case345Common

end Papers.arxiv_2209_07142
