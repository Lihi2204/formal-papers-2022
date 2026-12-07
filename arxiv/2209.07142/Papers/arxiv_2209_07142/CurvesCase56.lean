module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.CurvesBasic

/-!
# Cases 5 and 6 Characteristic/Shock Curves and Switching Times

This module defines the switching times, midpoint specializations, characteristic and shock
curves, density curves, and piecewise limit velocity profiles for Case 5 (`u_a > 0`, `u_b < 0`,
`u_a + u_b = 0`) and Case 6 (`u_a < 0`, `u_b < 0`) of Abhishek Das's paper `arXiv:2209.07142v2`,
together with their switching-time ordering, `γ_c ≤ γ_d` ordering, and measurability properties.

## Main declarations

* Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`):
  `Papers.arxiv_2209_07142.case34XStar_eq_midpoint`,
  `Papers.arxiv_2209_07142.case34TStar_eq_div_eight`,
  `Papers.arxiv_2209_07142.case5GammaA`, `Papers.arxiv_2209_07142.case5GammaB`,
  `Papers.arxiv_2209_07142.case5GammaD`, `Papers.arxiv_2209_07142.case5GammaCSub1`,
  `Papers.arxiv_2209_07142.case5GammaCSub2`, `Papers.arxiv_2209_07142.case5GammaCSub3`,
  `Papers.arxiv_2209_07142.case5GammaC`, `Papers.arxiv_2209_07142.case5Velocity`,
  `Papers.arxiv_2209_07142.case5GammaC_le_case5GammaD`,
  `Papers.arxiv_2209_07142.measurable_case5GammaC`,
  `Papers.arxiv_2209_07142.measurable_case5GammaD`.
* Case 6 (`u_a < 0`, `u_b < 0`): `Papers.arxiv_2209_07142.case6Ta1`,
  `Papers.arxiv_2209_07142.case6Ta2`, `Papers.arxiv_2209_07142.case6Ta2_lt_case6Ta1`,
  `Papers.arxiv_2209_07142.case6_curve_eq_at_ta2`,
  `Papers.arxiv_2209_07142.case6_curve_eq_at_ta1`,
  `Papers.arxiv_2209_07142.case6GammaA1`, `Papers.arxiv_2209_07142.case6GammaA2`,
  `Papers.arxiv_2209_07142.case6GammaB`, `Papers.arxiv_2209_07142.case6GammaC`,
  `Papers.arxiv_2209_07142.case6GammaD`, `Papers.arxiv_2209_07142.case6Velocity`,
  `Papers.arxiv_2209_07142.case6GammaC_le_case6GammaD`,
  `Papers.arxiv_2209_07142.measurable_case6GammaC`,
  `Papers.arxiv_2209_07142.measurable_case6GammaD`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`, lines 665–734) and
  Case 6 (`u_a < 0`, `u_b < 0`, lines 736–799).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2209_07142

/-! ### Case 5: `u_a > 0`, `u_b < 0`, `u_a + u_b = 0` -/

section Case5

/-- In Case 5 (`u_a + u_b = 0`, `u_a > 0`), `case34XStar` equals the midpoint `(a + b) / 2`. -/
theorem case34XStar_eq_midpoint {a b u_a u_b : ℝ} (hu_a : 0 < u_a) (hsum : u_a + u_b = 0) :
    case34XStar a b u_a u_b = (a + b) / 2 := by
  rw [case34XStar_def, show -u_b = u_a by linarith]
  have hs : Real.sqrt u_a ≠ 0 := (Real.sqrt_pos.mpr hu_a).ne'
  field_simp [hs]; ring

/-- In Case 5 (`u_a + u_b = 0`, `u_a > 0`), `case34TStar` equals `(b - a)^2 / (8 u_a)`. -/
theorem case34TStar_eq_div_eight {a b u_a u_b : ℝ} (hu_a : 0 < u_a) (hsum : u_a + u_b = 0) :
    case34TStar a b u_a u_b = (b - a) ^ 2 / (8 * u_a) := by
  rw [case34TStar_def, show -u_b = u_a by linarith]
  have hsq : (Real.sqrt u_a + Real.sqrt u_a) ^ 2 = 4 * u_a := by nlinarith [Real.sq_sqrt hu_a.le]
  rw [hsq]; ring

/-- Curve `γ_a` for Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`). -/
def case5GammaA (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t) else (a + b) / 2

/-- Unfolding lemma for `case5GammaA`. -/
theorem case5GammaA_def (a b u_a u_b t : ℝ) :
    case5GammaA a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t) else (a + b) / 2 := by rfl

/-- Curve `γ_b` for Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`). -/
def case5GammaB (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t) else (a + b) / 2

/-- Unfolding lemma for `case5GammaB`. -/
theorem case5GammaB_def (a b u_a u_b t : ℝ) :
    case5GammaB a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t) else (a + b) / 2 := by rfl

/-- Stationary right density curve `γ_d(t) = d` for Case 5. -/
def case5GammaD (d _t : ℝ) : ℝ := d

/-- Unfolding lemma for `case5GammaD`. -/
theorem case5GammaD_def (d t : ℝ) : case5GammaD d t = d := by rfl

/-- Subcase 1 (`c < (a + b) / 2`) density curve `γ_c` for Case 5. -/
def case5GammaCSub1 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (c - a) ^ 2 / (2 * u_a) then c
  else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
  else (a + b) / 2

/-- Unfolding lemma for `case5GammaCSub1`. -/
theorem case5GammaCSub1_def (a c b u_a u_b t : ℝ) :
    case5GammaCSub1 a c b u_a u_b t =
      if t ≤ (c - a) ^ 2 / (2 * u_a) then c
      else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
      else (a + b) / 2 := by rfl

/-- Subcase 2 (`c = (a + b) / 2`) density curve `γ_c` for Case 5. -/
def case5GammaCSub2 (a b _t : ℝ) : ℝ := (a + b) / 2

/-- Unfolding lemma for `case5GammaCSub2`. -/
theorem case5GammaCSub2_def (a b t : ℝ) : case5GammaCSub2 a b t = (a + b) / 2 := by rfl

/-- Subcase 3 (`c > (a + b) / 2`) density curve `γ_c` for Case 5. -/
def case5GammaCSub3 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
  else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
  else (a + b) / 2

/-- Unfolding lemma for `case5GammaCSub3`. -/
theorem case5GammaCSub3_def (a c b u_a u_b t : ℝ) :
    case5GammaCSub3 a c b u_a u_b t =
      if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
      else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
      else (a + b) / 2 := by rfl

/-- Unified density curve `γ_c` for Case 5 across `c < (a + b)/2`, `c = (a + b)/2`, and
`c > (a + b)/2`. -/
def case5GammaC (a c b u_a u_b t : ℝ) : ℝ :=
  if c < (a + b) / 2 then case5GammaCSub1 a c b u_a u_b t
  else if c = (a + b) / 2 then case5GammaCSub2 a b t
  else case5GammaCSub3 a c b u_a u_b t

/-- Unfolding lemma for `case5GammaC`. -/
theorem case5GammaC_def (a c b u_a u_b t : ℝ) :
    case5GammaC a c b u_a u_b t =
      if c < (a + b) / 2 then case5GammaCSub1 a c b u_a u_b t
      else if c = (a + b) / 2 then case5GammaCSub2 a b t
      else case5GammaCSub3 a c b u_a u_b t := by rfl

@[simp, grind =]
theorem case5GammaC_of_lt {a c b u_a u_b : ℝ} (h : c < (a + b) / 2) (t : ℝ) :
    case5GammaC a c b u_a u_b t = case5GammaCSub1 a c b u_a u_b t := by simp [case5GammaC_def, h]

@[simp, grind =]
theorem case5GammaC_of_eq {a c b u_a u_b : ℝ} (h : c = (a + b) / 2) (t : ℝ) :
    case5GammaC a c b u_a u_b t = case5GammaCSub2 a b t := by simp [case5GammaC_def, h]

@[simp, grind =]
theorem case5GammaC_of_gt {a c b u_a u_b : ℝ} (h : (a + b) / 2 < c) (t : ℝ) :
    case5GammaC a c b u_a u_b t = case5GammaCSub3 a c b u_a u_b t := by
  simp [case5GammaC_def, not_lt.mpr h.le, h.ne']

/-- Piecewise limit velocity `u(x, t)` for Case 5. -/
def case5Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if a < x ∧ x < case5GammaA a b u_a u_b t then (x - a) / t
  else if case5GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
  else 0

/-- Unfolding lemma for `case5Velocity`. -/
theorem case5Velocity_def (a b u_a u_b x t : ℝ) :
    case5Velocity a b u_a u_b x t =
      if a < x ∧ x < case5GammaA a b u_a u_b t then (x - a) / t
      else if case5GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
      else 0 := by rfl

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 5 (`a < c < b < d`, `u_a > 0`, `u_b < 0`). -/
theorem case5GammaC_le_case5GammaD {a c b d u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hu_a : 0 < u_a) (hu_b : u_b < 0) :
    case5GammaC a c b u_a u_b t ≤ case5GammaD d t := by
  have hab : a < b := lt_trans hac hcb
  have hle_b : case5GammaC a c b u_a u_b t ≤ b := by
    rw [case5GammaC_def]
    split_ifs
    · rw [case5GammaCSub1_def]
      split_ifs with hc1 hstar
      · exact hcb.le
      · exact case34_pa_le_b_of_le_tStar hab hu_a hu_b hstar
      · linarith
    · rw [case5GammaCSub2_def]; linarith
    · rw [case5GammaCSub3_def]
      split_ifs
      · exact hcb.le
      · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
      · linarith
  rw [case5GammaD_def]
  exact le_trans hle_b hbd.le

/-- Measurability of `case5GammaC`. -/
theorem measurable_case5GammaC (a c b u_a u_b : ℝ) : Measurable (case5GammaC a c b u_a u_b) := by
  rw [show case5GammaC a c b u_a u_b = fun t ↦
      if c < (a + b) / 2 then case5GammaCSub1 a c b u_a u_b t
      else if c = (a + b) / 2 then case5GammaCSub2 a b t
      else case5GammaCSub3 a c b u_a u_b t from funext (case5GammaC_def a c b u_a u_b)]
  split_ifs
  · exact measurable_pw2 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
      measurable_const
  · exact measurable_const
  · exact measurable_pw2 measurable_const (measurable_const.sub (measurable_sqrt_mul_const _))
      measurable_const

/-- Measurability of `case5GammaD`. -/
theorem measurable_case5GammaD (d : ℝ) : Measurable (case5GammaD d) := measurable_const

end Case5

/-! ### Case 6: `u_a < 0`, `u_b < 0` -/

section Case6

/-- Second switching time `t_{a,1} = (b - a)^2 / (2 (√(-(u_a + u_b)) - √(-u_a))^2)` for
Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6Ta1 (a b u_a u_b : ℝ) : ℝ :=
  (b - a) ^ 2 / (2 * (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) ^ 2)

/-- Unfolding lemma for `case6Ta1`. -/
theorem case6Ta1_def (a b u_a u_b : ℝ) :
    case6Ta1 a b u_a u_b =
      (b - a) ^ 2 / (2 * (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) ^ 2) := by rfl

/-- First switching time `t_{a,2} = (b - a)^2 / (-2 u_b)` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6Ta2 (a b u_b : ℝ) : ℝ := (b - a) ^ 2 / (-2 * u_b)

/-- Unfolding lemma for `case6Ta2`. -/
theorem case6Ta2_def (a b u_b : ℝ) : case6Ta2 a b u_b = (b - a) ^ 2 / (-2 * u_b) := by rfl

private lemma case6_den_pos {u_a u_b : ℝ} (hu_a : u_a < 0) (hu_b : u_b < 0) :
    0 < Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a) :=
  sub_pos.mpr (Real.sqrt_lt_sqrt (neg_pos.mpr hu_a).le (by linarith))

private lemma case6_den_sq_lt {u_a u_b : ℝ} (hu_a : u_a < 0) (hu_b : u_b < 0) :
    (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) ^ 2 < -u_b := by
  have h1 : Real.sqrt (-u_a) < Real.sqrt (-(u_a + u_b)) :=
    Real.sqrt_lt_sqrt (neg_pos.mpr hu_a).le (by linarith)
  have h2 : 0 < Real.sqrt (-u_a) := Real.sqrt_pos.mpr (neg_pos.mpr hu_a)
  have hprod : 0 < 2 * Real.sqrt (-u_a) * (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) := by
    positivity
  have hid : (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) ^ 2 +
      2 * Real.sqrt (-u_a) * (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) = -u_b := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -(u_a + u_b)), Real.sq_sqrt (neg_pos.mpr hu_a).le]
  linarith

/-- Strict ordering `t_{a,2} < t_{a,1}` in Case 6 (`a < b`, `u_a < 0`, `u_b < 0`). -/
theorem case6Ta2_lt_case6Ta1 {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : u_a < 0) (hu_b : u_b < 0) :
    case6Ta2 a b u_b < case6Ta1 a b u_a u_b := by
  rw [case6Ta2_def, case6Ta1_def]
  have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hden : 0 < (Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)) ^ 2 :=
    sq_pos_of_pos (case6_den_pos hu_a hu_b)
  exact div_lt_div_of_pos_left hba (by positivity) (by nlinarith [case6_den_sq_lt hu_a hu_b])

/-- Continuity identities at `t = t_{a,2}` in Case 6: both `(a + b)/2 + u_b / (b - a) * t_{a,2}`
and `b - √(-2 u_b t_{a,2})` equal `a`. -/
theorem case6_curve_eq_at_ta2 {a b u_b : ℝ} (hab : a < b) (hu_b : u_b < 0) :
    (a + b) / 2 + (u_b / (b - a)) * case6Ta2 a b u_b = a ∧
    b - Real.sqrt (-2 * u_b * case6Ta2 a b u_b) = a := by
  rw [case6Ta2_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨by field_simp [hba.ne', hu_b.ne]; ring,
    by rw [sqrt_mul_sq_div_neg_two hu_b hba.le]; ring⟩

/-- Triple-intersection identities at `t = t_{a,1}` in Case 6:
`a - √(-2 u_a t_{a,1})`, `(a + b)/2 + u_b/(b - a) * t_{a,1}`, and `b - √(-2(u_a + u_b) t_{a,1})`
all agree. -/
theorem case6_curve_eq_at_ta1 {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : u_a < 0) (hu_b : u_b < 0) :
    a - Real.sqrt (-2 * u_a * case6Ta1 a b u_a u_b) =
      b - Real.sqrt (-2 * (u_a + u_b) * case6Ta1 a b u_a u_b) ∧
    (a + b) / 2 + (u_b / (b - a)) * case6Ta1 a b u_a u_b =
      b - Real.sqrt (-2 * (u_a + u_b) * case6Ta1 a b u_a u_b) := by
  rw [case6Ta1_def]
  set D := Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a)
  have hD : 0 < D := case6_den_pos hu_a hu_b
  have hD0 : D ≠ 0 := hD.ne'
  have hba : 0 < b - a := sub_pos.mpr hab
  have hsqrt_a : Real.sqrt (-2 * u_a * ((b - a) ^ 2 / (2 * D ^ 2))) =
      (b - a) * Real.sqrt (-u_a) / D := by
    have hmul : -2 * u_a * ((b - a) ^ 2 / (2 * D ^ 2)) =
        ((b - a) * Real.sqrt (-u_a) / D) ^ 2 := by
      field_simp [hD0]; rw [Real.sq_sqrt (neg_pos.mpr hu_a).le]
    rw [hmul, Real.sqrt_sq (by positivity)]
  have hsqrt_ab : Real.sqrt (-2 * (u_a + u_b) * ((b - a) ^ 2 / (2 * D ^ 2))) =
      (b - a) * Real.sqrt (-(u_a + u_b)) / D := by
    have hmul : -2 * (u_a + u_b) * ((b - a) ^ 2 / (2 * D ^ 2)) =
        ((b - a) * Real.sqrt (-(u_a + u_b)) / D) ^ 2 := by
      field_simp [hD0]; rw [Real.sq_sqrt (by linarith)]
    rw [hmul, Real.sqrt_sq (by positivity)]
  rw [hsqrt_a, hsqrt_ab]
  have hD_eq : Real.sqrt (-(u_a + u_b)) - Real.sqrt (-u_a) = D := rfl
  refine ⟨by field_simp [hD0]; nlinarith [hD_eq], ?_⟩
  have hu_b_eq : u_b = -(D ^ 2 + 2 * Real.sqrt (-u_a) * D) := by
    dsimp only [D]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ -(u_a + u_b)), Real.sq_sqrt (neg_pos.mpr hu_a).le]
  have hsum : Real.sqrt (-(u_a + u_b)) = D + Real.sqrt (-u_a) := by linarith
  rw [hsum, hu_b_eq]
  field_simp [hD0, hba.ne']; ring

/-- Curve `γ_{a,1}` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6GammaA1 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case6Ta1 a b u_a u_b then a - Real.sqrt (-2 * u_a * t)
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case6GammaA1`. -/
theorem case6GammaA1_def (a b u_a u_b t : ℝ) :
    case6GammaA1 a b u_a u_b t =
      if t ≤ case6Ta1 a b u_a u_b then a - Real.sqrt (-2 * u_a * t)
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_{a,2}` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6GammaA2 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case6Ta2 a b u_b then a
  else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case6GammaA2`. -/
theorem case6GammaA2_def (a b u_a u_b t : ℝ) :
    case6GammaA2 a b u_a u_b t =
      if t ≤ case6Ta2 a b u_b then a
      else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_b` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6GammaB (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case6Ta2 a b u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case6GammaB`. -/
theorem case6GammaB_def (a b u_a u_b t : ℝ) :
    case6GammaB a b u_a u_b t =
      if t ≤ case6Ta2 a b u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Density curve `γ_c` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6GammaC (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
  else if t ≤ case6Ta2 a b u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case6GammaC`. -/
theorem case6GammaC_def (a c b u_a u_b t : ℝ) :
    case6GammaC a c b u_a u_b t =
      if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
      else if t ≤ case6Ta2 a b u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case6Ta1 a b u_a u_b then (a + b) / 2 + (u_b / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Stationary right density curve `γ_d(t) = d` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6GammaD (d _t : ℝ) : ℝ := d

/-- Unfolding lemma for `case6GammaD`. -/
theorem case6GammaD_def (d t : ℝ) : case6GammaD d t = d := by rfl

/-- Piecewise limit velocity `u(x, t)` for Case 6 (`u_a < 0`, `u_b < 0`). -/
def case6Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if case6GammaA1 a b u_a u_b t < x ∧ x < case6GammaA2 a b u_a u_b t then (x - a) / t
  else if case6GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
  else 0

/-- Unfolding lemma for `case6Velocity`. -/
theorem case6Velocity_def (a b u_a u_b x t : ℝ) :
    case6Velocity a b u_a u_b x t =
      if case6GammaA1 a b u_a u_b t < x ∧ x < case6GammaA2 a b u_a u_b t then (x - a) / t
      else if case6GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
      else 0 := by rfl

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 6 (`a < c < b < d`, `u_b < 0`, `t ≥ 0`). -/
theorem case6GammaC_le_case6GammaD {a c b d u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hu_b : u_b < 0) (ht : 0 ≤ t) :
    case6GammaC a c b u_a u_b t ≤ case6GammaD d t := by
  have hab : a < b := lt_trans hac hcb
  have hle_b : case6GammaC a c b u_a u_b t ≤ b := by
    rw [case6GammaC_def]
    split_ifs
    · exact hcb.le
    · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
    · have hba : 0 < b - a := sub_pos.mpr hab
      have hneg : (u_b / (b - a)) * t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hu_b.le hba.le) ht
      linarith
    · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
  rw [case6GammaD_def]
  exact le_trans hle_b hbd.le

/-- Measurability of `case6GammaC`. -/
theorem measurable_case6GammaC (a c b u_a u_b : ℝ) : Measurable (case6GammaC a c b u_a u_b) :=
  measurable_pw3 measurable_const (measurable_const.sub (measurable_sqrt_mul_const _))
    (measurable_const.add (measurable_const.mul measurable_id))
    (measurable_const.sub (measurable_sqrt_mul_const _))

/-- Measurability of `case6GammaD`. -/
theorem measurable_case6GammaD (d : ℝ) : Measurable (case6GammaD d) := measurable_const

end Case6

end Papers.arxiv_2209_07142

end
