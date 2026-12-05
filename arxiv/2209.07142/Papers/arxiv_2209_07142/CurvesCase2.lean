module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.CurvesBasic

/-!
# Case 2 Characteristic/Shock Curves and Switching Coordinates

This module defines the Case 2 (`u_a > 0`, `u_b > 0`) triple-intersection coordinates `(x*, t*)`,
switching time `t_{a,1}`, characteristic and shock curves, piecewise limit velocity profile, and
source-verbatim errata curves (`case2PaperGammaA`, `case2PaperGammaC`, `case2PaperGammaDSub3`)
of Abhishek Das's paper `arXiv:2209.07142v1`, together with their ordering and measurability
properties.

## Main declarations

* Coordinates and switching times: `Papers.arxiv_2209_07142.case2XStar`,
  `Papers.arxiv_2209_07142.case2TStar`, `Papers.arxiv_2209_07142.case2Ta1`,
  `Papers.arxiv_2209_07142.case2Ta1_lt_case2TStar`,
  `Papers.arxiv_2209_07142.b_lt_case2XStar`,
  `Papers.arxiv_2209_07142.case2_line_eq_pa_at_tStar`,
  `Papers.arxiv_2209_07142.case2_line_eq_pa_at_ta1`.
* Repaired curves and velocity: `Papers.arxiv_2209_07142.case2GammaA`,
  `Papers.arxiv_2209_07142.case2GammaB1`, `Papers.arxiv_2209_07142.case2GammaB2`,
  `Papers.arxiv_2209_07142.case2GammaC`, `Papers.arxiv_2209_07142.case2GammaDSub1`,
  `Papers.arxiv_2209_07142.case2GammaDSub2`, `Papers.arxiv_2209_07142.case2GammaDSub3`,
  `Papers.arxiv_2209_07142.case2GammaD`, `Papers.arxiv_2209_07142.case2Velocity`.
* Source-verbatim errata curves: `Papers.arxiv_2209_07142.case2PaperGammaA`,
  `Papers.arxiv_2209_07142.case2PaperGammaC`,
  `Papers.arxiv_2209_07142.case2PaperGammaDSub3`.
* Ordering and measurability: `Papers.arxiv_2209_07142.case2GammaA_le_case2GammaB1`,
  `Papers.arxiv_2209_07142.case2GammaB1_le_case2GammaB2`,
  `Papers.arxiv_2209_07142.case2GammaC_le_case2GammaD`,
  `Papers.arxiv_2209_07142.measurable_case2GammaC`,
  `Papers.arxiv_2209_07142.measurable_case2GammaD`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v1`): Case 2 (`u_a > 0`, `u_b > 0`, lines 354–445).

## Formalization Notes

In Case 2 (`arXiv:2209.07142v1`, lines 358–391 and 431–435), the formulas for `γ_a`, `γ_c`, and
Subcase 3 `γ_d` carry `(d - a)^2` and `(d - b)^2` switching-time numerators instead of `(b - a)^2`
and `(d - a)^2` respectively; the repaired curves are `case2GammaA`, `case2GammaC`, and
`case2GammaDSub3`, while the source-verbatim formulas are `case2PaperGammaA`, `case2PaperGammaC`,
and `case2PaperGammaDSub3`.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2209_07142

/-! ### Case 2: `u_a > 0`, `u_b > 0` -/

section Case2

/-- Triple-intersection spatial coordinate `x*` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2XStar (a b u_a u_b : ℝ) : ℝ :=
  b + (b - a) * Real.sqrt u_b / (Real.sqrt (u_a + u_b) - Real.sqrt u_b)

/-- Unfolding lemma for `case2XStar`. -/
theorem case2XStar_def (a b u_a u_b : ℝ) :
    case2XStar a b u_a u_b =
      b + (b - a) * Real.sqrt u_b / (Real.sqrt (u_a + u_b) - Real.sqrt u_b) := by
  rfl

/-- Triple-intersection time `t*` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2TStar (a b u_a u_b : ℝ) : ℝ :=
  (b - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2)

/-- Unfolding lemma for `case2TStar`. -/
theorem case2TStar_def (a b u_a u_b : ℝ) :
    case2TStar a b u_a u_b =
      (b - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2) := by
  rfl

/-- First switching time `t_{a,1} = (b - a)^2 / (2 u_a)` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2Ta1 (a b u_a : ℝ) : ℝ := (b - a) ^ 2 / (2 * u_a)

/-- Unfolding lemma for `case2Ta1`. -/
theorem case2Ta1_def (a b u_a : ℝ) : case2Ta1 a b u_a = (b - a) ^ 2 / (2 * u_a) := by rfl

private lemma case2_den_pos {u_a u_b : ℝ} (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    0 < Real.sqrt (u_a + u_b) - Real.sqrt u_b :=
  sub_pos.mpr (Real.sqrt_lt_sqrt hu_b.le (by linarith))

private lemma case2_den_sq_lt {u_a u_b : ℝ} (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 < u_a := by
  have h1 : Real.sqrt u_b < Real.sqrt (u_a + u_b) := Real.sqrt_lt_sqrt hu_b.le (by linarith)
  have h2 : 0 < Real.sqrt u_b := Real.sqrt_pos.mpr hu_b
  have hprod : 0 < 2 * Real.sqrt u_b * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) := by positivity
  have hid : (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 +
      2 * Real.sqrt u_b * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) = u_a := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u_a + u_b), Real.sq_sqrt hu_b.le]
  linarith

/-- Strict ordering `t_{a,1} < t*` in Case 2 (`a < b`, `u_a > 0`, `u_b > 0`). -/
theorem case2Ta1_lt_case2TStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    case2Ta1 a b u_a < case2TStar a b u_a u_b := by
  rw [case2Ta1_def, case2TStar_def]
  have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hden : 0 < (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2 :=
    sq_pos_of_pos (case2_den_pos hu_a hu_b)
  exact div_lt_div_of_pos_left hba (by positivity) (by nlinarith [case2_den_sq_lt hu_a hu_b])

/-- Strict ordering `b < x*` in Case 2 (`a < b`, `u_a > 0`, `u_b > 0`). -/
theorem b_lt_case2XStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    b < case2XStar a b u_a u_b := by
  rw [case2XStar_def]
  have hnum : 0 < (b - a) * Real.sqrt u_b := mul_pos (sub_pos.mpr hab) (Real.sqrt_pos.mpr hu_b)
  have hden : 0 < Real.sqrt (u_a + u_b) - Real.sqrt u_b := case2_den_pos hu_a hu_b
  linarith [div_pos hnum hden]

private lemma case2_pb_at_tStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    b + Real.sqrt (2 * u_b * case2TStar a b u_a u_b) = case2XStar a b u_a u_b := by
  rw [case2TStar_def, case2XStar_def]
  set D := Real.sqrt (u_a + u_b) - Real.sqrt u_b
  have hD : 0 < D := case2_den_pos hu_a hu_b
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul : 2 * u_b * ((b - a) ^ 2 / (2 * D ^ 2)) = ((b - a) * Real.sqrt u_b / D) ^ 2 := by
    field_simp [hD.ne']; rw [Real.sq_sqrt hu_b.le]
  rw [hmul, Real.sqrt_sq (by positivity)]

private lemma case2_pa_at_tStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    a + Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) = case2XStar a b u_a u_b := by
  rw [case2TStar_def, case2XStar_def]
  set D := Real.sqrt (u_a + u_b) - Real.sqrt u_b
  have hD : 0 < D := case2_den_pos hu_a hu_b
  have hba : 0 < b - a := sub_pos.mpr hab
  have hmul : 2 * (u_a + u_b) * ((b - a) ^ 2 / (2 * D ^ 2)) =
      ((b - a) * Real.sqrt (u_a + u_b) / D) ^ 2 := by
    field_simp [hD.ne']; rw [Real.sq_sqrt (by linarith)]
  rw [hmul, Real.sqrt_sq (by positivity)]
  have hdiff : Real.sqrt (u_a + u_b) - Real.sqrt u_b = D := rfl
  field_simp [hD.ne']; nlinarith [hdiff]

/-- Exact triple-intersection identity at `t = t*` in Case 2: the midpoint line, outer parabola
`a + √(2 (u_a + u_b) t*)`, and inner parabola `b + √(2 u_b t*)` all meet at `x*`. -/
theorem case2_line_eq_pa_at_tStar {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    (a + b) / 2 + (u_a / (b - a)) * case2TStar a b u_a u_b =
      a + Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) ∧
    a + Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) =
      b + Real.sqrt (2 * u_b * case2TStar a b u_a u_b) ∧
    b + Real.sqrt (2 * u_b * case2TStar a b u_a u_b) = case2XStar a b u_a u_b := by
  have hpb := case2_pb_at_tStar hab hu_a hu_b
  have hpa := case2_pa_at_tStar hab hu_a hu_b
  have hline :
      (a + b) / 2 + (u_a / (b - a)) * case2TStar a b u_a u_b = case2XStar a b u_a u_b := by
    rw [case2TStar_def, case2XStar_def]
    set D := Real.sqrt (u_a + u_b) - Real.sqrt u_b
    have hD0 : D ≠ 0 := (case2_den_pos hu_a hu_b).ne'
    have hu_a_eq : u_a = D ^ 2 + 2 * Real.sqrt u_b * D := by
      dsimp only [D]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u_a + u_b), Real.sq_sqrt hu_b.le]
    rw [hu_a_eq]; field_simp [hD0, (sub_pos.mpr hab).ne']; ring
  exact ⟨hline.trans hpa.symm, hpa.trans hpb.symm, hpb⟩

/-- Continuity identities at `t = t_{a,1}` in Case 2: both `(a + b)/2 + u_a/(b - a) * t_{a,1}`
and `a + √(2 u_a t_{a,1})` equal `b`. -/
theorem case2_line_eq_pa_at_ta1 {a b u_a : ℝ} (hab : a < b) (hu_a : 0 < u_a) :
    (a + b) / 2 + (u_a / (b - a)) * case2Ta1 a b u_a = b ∧
    a + Real.sqrt (2 * u_a * case2Ta1 a b u_a) = b := by
  rw [case2Ta1_def]
  have hba : 0 < b - a := sub_pos.mpr hab
  refine ⟨by field_simp [hba.ne', hu_a.ne']; ring,
    by rw [sqrt_mul_sq_div_two hu_a hba.le]; ring⟩

/-- Repaired curve `γ_a` for Case 2 (`u_a > 0`, `u_b > 0`), switching at `t_{a,1}` and `t*`. -/
def case2GammaA (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaA`. -/
theorem case2GammaA_def (a b u_a u_b t : ℝ) :
    case2GammaA a b u_a u_b t =
      if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Curve `γ_{b,1}` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2GammaB1 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case2Ta1 a b u_a then b
  else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaB1`. -/
theorem case2GammaB1_def (a b u_a u_b t : ℝ) :
    case2GammaB1 a b u_a u_b t =
      if t ≤ case2Ta1 a b u_a then b
      else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Curve `γ_{b,2}` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2GammaB2 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case2TStar a b u_a u_b then b + Real.sqrt (2 * u_b * t)
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaB2`. -/
theorem case2GammaB2_def (a b u_a u_b t : ℝ) :
    case2GammaB2 a b u_a u_b t =
      if t ≤ case2TStar a b u_a u_b then b + Real.sqrt (2 * u_b * t)
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Repaired curve `γ_c` for Case 2 (`u_a > 0`, `u_b > 0`), with switching times
`t_{c,1} = (c - a)^2 / (2 u_a)`, `t_{c,2} = t_{a,1}`, and `t_{c,3} = t*`. -/
def case2GammaC (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (c - a) ^ 2 / (2 * u_a) then c
  else if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaC`. -/
theorem case2GammaC_def (a c b u_a u_b t : ℝ) :
    case2GammaC a c b u_a u_b t =
      if t ≤ (c - a) ^ 2 / (2 * u_a) then c
      else if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case2TStar a b u_a u_b then (a + b) / 2 + (u_a / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Subcase 1 (`d < x*`) density curve `γ_d` for Case 2. -/
def case2GammaDSub1 (a b d u_a u_b t : ℝ) : ℝ :=
  if t ≤ (d - b) ^ 2 / (2 * u_b) then d
  else if t ≤ case2TStar a b u_a u_b then b + Real.sqrt (2 * u_b * t)
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaDSub1`. -/
theorem case2GammaDSub1_def (a b d u_a u_b t : ℝ) :
    case2GammaDSub1 a b d u_a u_b t =
      if t ≤ (d - b) ^ 2 / (2 * u_b) then d
      else if t ≤ case2TStar a b u_a u_b then b + Real.sqrt (2 * u_b * t)
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Subcase 2 (`d = x*`) density curve `γ_d` for Case 2. -/
def case2GammaDSub2 (a b d u_a u_b t : ℝ) : ℝ :=
  if t ≤ case2TStar a b u_a u_b then d else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaDSub2`. -/
theorem case2GammaDSub2_def (a b d u_a u_b t : ℝ) :
    case2GammaDSub2 a b d u_a u_b t =
      if t ≤ case2TStar a b u_a u_b then d else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Repaired Subcase 3 (`d > x*`) density curve `γ_d` for Case 2, with switching time
`t_d = (d - a)^2 / (2 (u_a + u_b))`. -/
def case2GammaDSub3 (a d u_a u_b t : ℝ) : ℝ :=
  if t ≤ (d - a) ^ 2 / (2 * (u_a + u_b)) then d else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2GammaDSub3`. -/
theorem case2GammaDSub3_def (a d u_a u_b t : ℝ) :
    case2GammaDSub3 a d u_a u_b t =
      if t ≤ (d - a) ^ 2 / (2 * (u_a + u_b)) then d
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Unified density curve `γ_d` for Case 2 across `d < x*`, `d = x*`, and `d > x*`. -/
def case2GammaD (a b d u_a u_b t : ℝ) : ℝ :=
  if d < case2XStar a b u_a u_b then case2GammaDSub1 a b d u_a u_b t
  else if d = case2XStar a b u_a u_b then case2GammaDSub2 a b d u_a u_b t
  else case2GammaDSub3 a d u_a u_b t

/-- Unfolding lemma for `case2GammaD`. -/
theorem case2GammaD_def (a b d u_a u_b t : ℝ) :
    case2GammaD a b d u_a u_b t =
      if d < case2XStar a b u_a u_b then case2GammaDSub1 a b d u_a u_b t
      else if d = case2XStar a b u_a u_b then case2GammaDSub2 a b d u_a u_b t
      else case2GammaDSub3 a d u_a u_b t := by
  rfl

/-- Specialization of `case2GammaD` when `d < x*`. -/
@[simp, grind =]
theorem case2GammaD_of_lt {a b d u_a u_b : ℝ} (h : d < case2XStar a b u_a u_b) (t : ℝ) :
    case2GammaD a b d u_a u_b t = case2GammaDSub1 a b d u_a u_b t := by
  simp [case2GammaD_def, h]

/-- Specialization of `case2GammaD` when `d = x*`. -/
@[simp, grind =]
theorem case2GammaD_of_eq {a b d u_a u_b : ℝ} (h : d = case2XStar a b u_a u_b) (t : ℝ) :
    case2GammaD a b d u_a u_b t = case2GammaDSub2 a b d u_a u_b t := by
  simp [case2GammaD_def, h]

/-- Specialization of `case2GammaD` when `d > x*`. -/
@[simp, grind =]
theorem case2GammaD_of_gt {a b d u_a u_b : ℝ} (h : case2XStar a b u_a u_b < d) (t : ℝ) :
    case2GammaD a b d u_a u_b t = case2GammaDSub3 a d u_a u_b t := by
  simp [case2GammaD_def, not_lt.mpr h.le, h.ne']

/-- Piecewise limit velocity `u(x, t)` for Case 2 (`u_a > 0`, `u_b > 0`). -/
def case2Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if a < x ∧ x < case2GammaA a b u_a u_b t then (x - a) / t
  else if case2GammaB1 a b u_a u_b t < x ∧ x < case2GammaB2 a b u_a u_b t then (x - b) / t
  else 0

/-- Unfolding lemma for `case2Velocity`. -/
theorem case2Velocity_def (a b u_a u_b x t : ℝ) :
    case2Velocity a b u_a u_b x t =
      if a < x ∧ x < case2GammaA a b u_a u_b t then (x - a) / t
      else if case2GammaB1 a b u_a u_b t < x ∧ x < case2GammaB2 a b u_a u_b t then (x - b) / t
      else 0 := by
  rfl

/-- Unrepaired Case 2 curve `γ_a` with `(d - a)^2` in the second switching threshold. -/
def case2PaperGammaA (a b d u_a u_b t : ℝ) : ℝ :=
  if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
  else if t ≤ (d - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2) then
    (a + b) / 2 + (u_a / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2PaperGammaA`. -/
theorem case2PaperGammaA_def (a b d u_a u_b t : ℝ) :
    case2PaperGammaA a b d u_a u_b t =
      if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
      else if t ≤ (d - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2) then
        (a + b) / 2 + (u_a / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Unrepaired Case 2 curve `γ_c` with `(d - a)^2` in the third switching threshold. -/
def case2PaperGammaC (a c b d u_a u_b t : ℝ) : ℝ :=
  if t ≤ (c - a) ^ 2 / (2 * u_a) then c
  else if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
  else if t ≤ (d - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2) then
    (a + b) / 2 + (u_a / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2PaperGammaC`. -/
theorem case2PaperGammaC_def (a c b d u_a u_b t : ℝ) :
    case2PaperGammaC a c b d u_a u_b t =
      if t ≤ (c - a) ^ 2 / (2 * u_a) then c
      else if t ≤ case2Ta1 a b u_a then a + Real.sqrt (2 * u_a * t)
      else if t ≤ (d - a) ^ 2 / (2 * (Real.sqrt (u_a + u_b) - Real.sqrt u_b) ^ 2) then
        (a + b) / 2 + (u_a / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Unrepaired Case 2 Subcase 3 (`d > x*`) curve `γ_d` with switching threshold
`(d - b)^2 / (2 u_b)`. -/
def case2PaperGammaDSub3 (a b d u_a u_b t : ℝ) : ℝ :=
  if t ≤ (d - b) ^ 2 / (2 * u_b) then d else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case2PaperGammaDSub3`. -/
theorem case2PaperGammaDSub3_def (a b d u_a u_b t : ℝ) :
    case2PaperGammaDSub3 a b d u_a u_b t =
      if t ≤ (d - b) ^ 2 / (2 * u_b) then d else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rfl

/-- Ordering `γ_a(t) ≤ γ_{b,1}(t)` for Case 2 (`a < b`, `u_a > 0`). -/
theorem case2GammaA_le_case2GammaB1 {a b u_a u_b t : ℝ} (hab : a < b) (hu_a : 0 < u_a) :
    case2GammaA a b u_a u_b t ≤ case2GammaB1 a b u_a u_b t := by
  rw [case2GammaA_def, case2GammaB1_def]
  by_cases h1 : t ≤ case2Ta1 a b u_a
  · simp only [h1, ↓reduceIte]
    have hle : 2 * u_a * t ≤ (b - a) ^ 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * u_a)).mp h1]
    linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hab).le, hle⟩]
  · simp only [h1, ↓reduceIte, le_rfl]

private lemma case2_line_le_pb {a b u_a u_b t : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b)
    (ht0 : 0 ≤ t) (ht : t ≤ case2TStar a b u_a u_b) :
    (a + b) / 2 + (u_a / (b - a)) * t ≤ b + Real.sqrt (2 * u_b * t) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set D := Real.sqrt (u_a + u_b) - Real.sqrt u_b
  set S := Real.sqrt (u_a + u_b) + Real.sqrt u_b
  have hD : 0 < D := case2_den_pos hu_a hu_b
  have hS : 0 < S := by positivity
  have hsqrt_t : Real.sqrt t ≤ (b - a) / (Real.sqrt 2 * D) := by
    rw [case2TStar_def] at ht
    have hrhs_sq : ((b - a) / (Real.sqrt 2 * D)) ^ 2 = (b - a) ^ 2 / (2 * D ^ 2) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hrhs_sq ▸ ht⟩
  have hdiff_sq : D * S = u_a := by
    dsimp only [D, S]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u_a + u_b), Real.sq_sqrt hu_b.le]
  have h2b : Real.sqrt (2 * u_b) = Real.sqrt 2 * Real.sqrt u_b :=
    Real.sqrt_mul (by positivity) u_b
  set A := (b - a) / (Real.sqrt 2 * D)
  set B := (b - a) / (Real.sqrt 2 * S)
  have hAB1 : A - B = (b - a) * Real.sqrt (2 * u_b) / u_a := by
    dsimp only [A, B]
    have hSsubD : S - D = 2 * Real.sqrt u_b := by dsimp only [D, S]; ring
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
    rw [h2b]; field_simp [hD.ne', hS.ne', hu_a.ne']
    calc (S - D) * u_a = (2 * Real.sqrt u_b) * (D * S) := by rw [hSsubD, hdiff_sq]
      _ = Real.sqrt 2 ^ 2 * D * S * Real.sqrt u_b := by rw [hr2]; ring
  have hAB2 : A * B = (b - a) ^ 2 / (2 * u_a) := by
    dsimp only [A, B]; field_simp [hD.ne', hS.ne', hu_a.ne']
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2), hdiff_sq]
  have hprod : (Real.sqrt t - A) * (Real.sqrt t + B) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsqrt_t) (by dsimp only [B]; positivity)
  have hmul_ua : u_a / (b - a) * ((Real.sqrt t - A) * (Real.sqrt t + B)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hprod
  have hre : u_a / (b - a) * ((Real.sqrt t - A) * (Real.sqrt t + B)) =
      u_a / (b - a) * Real.sqrt t ^ 2 - Real.sqrt (2 * u_b) * Real.sqrt t - (b - a) / 2 := by
    calc u_a / (b - a) * ((Real.sqrt t - A) * (Real.sqrt t + B))
        = u_a / (b - a) * Real.sqrt t ^ 2 - u_a / (b - a) * (A - B) * Real.sqrt t -
            u_a / (b - a) * (A * B) := by ring
      _ = u_a / (b - a) * Real.sqrt t ^ 2 - Real.sqrt (2 * u_b) * Real.sqrt t - (b - a) / 2 := by
          rw [hAB1, hAB2]; field_simp [hu_a.ne', hba.ne']
  have hre' : u_a / (b - a) * ((Real.sqrt t - A) * (Real.sqrt t + B)) =
      u_a / (b - a) * t - Real.sqrt (2 * u_b) * Real.sqrt t - (b - a) / 2 := by
    rw [hre, Real.sq_sqrt ht0]
  have hquad : u_a / (b - a) * t - Real.sqrt (2 * u_b) * Real.sqrt t - (b - a) / 2 ≤ 0 := by
    linarith [hre', hmul_ua]
  have h2bt : Real.sqrt (2 * u_b * t) = Real.sqrt (2 * u_b) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  linarith

/-- Ordering `γ_{b,1}(t) ≤ γ_{b,2}(t)` for Case 2 (`a < b`, `u_a > 0`, `u_b > 0`, `t ≥ 0`). -/
theorem case2GammaB1_le_case2GammaB2 {a b u_a u_b t : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : 0 < u_b) (ht : 0 ≤ t) :
    case2GammaB1 a b u_a u_b t ≤ case2GammaB2 a b u_a u_b t := by
  rw [case2GammaB1_def, case2GammaB2_def]
  have ht_ord := case2Ta1_lt_case2TStar hab hu_a hu_b
  by_cases h1 : t ≤ case2Ta1 a b u_a
  · simp only [h1, le_trans h1 ht_ord.le, ↓reduceIte]; linarith [Real.sqrt_nonneg (2 * u_b * t)]
  · by_cases h2 : t ≤ case2TStar a b u_a u_b
    · simp only [h1, h2, ↓reduceIte]; exact case2_line_le_pb hab hu_a hu_b ht h2
    · simp only [h1, h2, ↓reduceIte, le_rfl]

private lemma case2GammaC_le_case2GammaB1 {a c b u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hu_a : 0 < u_a) :
    case2GammaC a c b u_a u_b t ≤ case2GammaB1 a b u_a u_b t := by
  have hab : a < b := lt_trans hac hcb
  have hca_lt_ba : (c - a) ^ 2 / (2 * u_a) < case2Ta1 a b u_a := by
    rw [case2Ta1_def]
    exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by positivity)
  rw [case2GammaC_def]
  by_cases hc1 : t ≤ (c - a) ^ 2 / (2 * u_a)
  · simp only [hc1, ↓reduceIte, case2GammaB1_def, le_trans hc1 hca_lt_ba.le, hcb.le]
  · simp only [hc1, ↓reduceIte]; exact case2GammaA_le_case2GammaB1 hab hu_a

private lemma case2GammaB2_le_case2GammaD {a b d u_a u_b t : ℝ}
    (hab : a < b) (hbd : b < d) (hu_a : 0 < u_a) (hu_b : 0 < u_b) :
    case2GammaB2 a b u_a u_b t ≤ case2GammaD a b d u_a u_b t := by
  have had : a < d := lt_trans hab hbd
  rw [case2GammaD_def, case2GammaB2_def]
  by_cases hsub1 : d < case2XStar a b u_a u_b
  · simp only [hsub1, ↓reduceIte, case2GammaDSub1_def]
    by_cases ht1 : t ≤ case2TStar a b u_a u_b
    · simp only [ht1, ↓reduceIte]
      split_ifs with hd1
      · have hle : 2 * u_b * t ≤ (d - b) ^ 2 := by
          linarith [(le_div_iff₀ (by positivity : 0 < 2 * u_b)).mp hd1]
        linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hbd).le, hle⟩]
      · exact le_rfl
    · have hd1 : ¬ t ≤ (d - b) ^ 2 / (2 * u_b) := by
        have hdx : (d - b) ^ 2 / (2 * u_b) < case2TStar a b u_a u_b := by
          have hx_eq := case2_pb_at_tStar hab hu_a hu_b
          have hsub : d - b < Real.sqrt (2 * u_b * case2TStar a b u_a u_b) := by linarith
          have h1 := sq_lt_sq' (by linarith [sub_pos.mpr hbd]) hsub
          have htstar_nn : 0 ≤ case2TStar a b u_a u_b := by rw [case2TStar_def]; positivity
          rw [Real.sq_sqrt (mul_nonneg (by positivity) htstar_nn)] at h1
          exact (div_lt_iff₀ (by positivity : 0 < 2 * u_b)).mpr (by linarith)
        exact fun hle ↦ ht1 (le_trans hle hdx.le)
      simp only [ht1, hd1, ↓reduceIte, le_rfl]
  · by_cases hsub2 : d = case2XStar a b u_a u_b
    · simp only [hsub2, lt_self_iff_false, ↓reduceIte, case2GammaDSub2_def]
      by_cases ht1 : t ≤ case2TStar a b u_a u_b
      · simp only [ht1, ↓reduceIte]
        have hle := Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * u_b))
        linarith [case2_pb_at_tStar hab hu_a hu_b]
      · simp only [ht1, ↓reduceIte, le_rfl]
    · simp only [hsub1, hsub2, ↓reduceIte, case2GammaDSub3_def]
      have hx_lt_d : case2XStar a b u_a u_b < d :=
        lt_of_le_of_ne (not_lt.mp hsub1) (Ne.symm hsub2)
      have hstar_lt_td : case2TStar a b u_a u_b < (d - a) ^ 2 / (2 * (u_a + u_b)) := by
        have htr := case2_line_eq_pa_at_tStar hab hu_a hu_b
        have hx_eq : a + Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) =
            case2XStar a b u_a u_b := htr.2.1.trans htr.2.2
        have hsub : Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) < d - a := by linarith
        have htstar_nn : 0 ≤ case2TStar a b u_a u_b := by rw [case2TStar_def]; positivity
        have hnn : 0 ≤ Real.sqrt (2 * (u_a + u_b) * case2TStar a b u_a u_b) :=
          Real.sqrt_nonneg _
        have h1 := sq_lt_sq' (by linarith [sub_pos.mpr had]) hsub
        rw [Real.sq_sqrt (mul_nonneg (by positivity) htstar_nn)] at h1
        exact (lt_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mpr (by linarith)
      by_cases ht1 : t ≤ case2TStar a b u_a u_b
      · simp only [ht1, le_trans ht1 hstar_lt_td.le, ↓reduceIte]
        have hle := Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * u_b))
        linarith [case2_pb_at_tStar hab hu_a hu_b]
      · by_cases hd1 : t ≤ (d - a) ^ 2 / (2 * (u_a + u_b))
        · simp only [ht1, hd1, ↓reduceIte]
          have hle : 2 * (u_a + u_b) * t ≤ (d - a) ^ 2 := by
            linarith [(le_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp hd1]
          linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr had).le, hle⟩]
        · simp only [ht1, hd1, ↓reduceIte, le_rfl]

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 2 (`a < c < b < d`, `u_a > 0`, `u_b > 0`, `t ≥ 0`). -/
theorem case2GammaC_le_case2GammaD {a c b d u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hu_a : 0 < u_a) (hu_b : 0 < u_b) (ht : 0 ≤ t) :
    case2GammaC a c b u_a u_b t ≤ case2GammaD a b d u_a u_b t := by
  have hab : a < b := lt_trans hac hcb
  exact (case2GammaC_le_case2GammaB1 hac hcb hu_a).trans
    ((case2GammaB1_le_case2GammaB2 hab hu_a hu_b ht).trans
      (case2GammaB2_le_case2GammaD hab hbd hu_a hu_b))

/-- Measurability of `case2GammaC`. -/
theorem measurable_case2GammaC (a c b u_a u_b : ℝ) : Measurable (case2GammaC a c b u_a u_b) :=
  measurable_pw3 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
    (measurable_const.add (measurable_const.mul measurable_id))
    (measurable_const.add (measurable_sqrt_mul_const _))

/-- Measurability of `case2GammaD`. -/
theorem measurable_case2GammaD (a b d u_a u_b : ℝ) : Measurable (case2GammaD a b d u_a u_b) := by
  rw [show case2GammaD a b d u_a u_b = fun t ↦
      if d < case2XStar a b u_a u_b then case2GammaDSub1 a b d u_a u_b t
      else if d = case2XStar a b u_a u_b then case2GammaDSub2 a b d u_a u_b t
      else case2GammaDSub3 a d u_a u_b t from funext (case2GammaD_def a b d u_a u_b)]
  split_ifs
  · exact measurable_pw2 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
      (measurable_const.add (measurable_sqrt_mul_const _))
  · exact measurable_pw1 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
  · exact measurable_pw1 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))

end Case2

end Papers.arxiv_2209_07142

end
