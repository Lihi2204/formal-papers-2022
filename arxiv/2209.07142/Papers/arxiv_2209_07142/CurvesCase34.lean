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
# Cases 3 and 4 Characteristic/Shock Curves and Switching Times

This module defines the switching times `t_{a,2}`, characteristic and shock curves, density
curves, and piecewise limit velocity profiles for Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`)
and Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`) of Abhishek Das's paper `arXiv:2209.07142v2`,
together with their switching-time ordering, `γ_c ≤ γ_d` ordering, and measurability properties.

## Main declarations

* Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`): `Papers.arxiv_2209_07142.case3Ta2`,
  `Papers.arxiv_2209_07142.case34TStar_lt_case3Ta2`,
  `Papers.arxiv_2209_07142.case3GammaA`, `Papers.arxiv_2209_07142.case3GammaB1`,
  `Papers.arxiv_2209_07142.case3GammaB2`, `Papers.arxiv_2209_07142.case3GammaD`,
  `Papers.arxiv_2209_07142.case3GammaCSub1`, `Papers.arxiv_2209_07142.case3GammaCSub2`,
  `Papers.arxiv_2209_07142.case3GammaCSub3`, `Papers.arxiv_2209_07142.case3GammaC`,
  `Papers.arxiv_2209_07142.case3Velocity`,
  `Papers.arxiv_2209_07142.case3GammaC_le_case3GammaD`,
  `Papers.arxiv_2209_07142.measurable_case3GammaC`,
  `Papers.arxiv_2209_07142.measurable_case3GammaD`.
* Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`): `Papers.arxiv_2209_07142.case4Ta2`,
  `Papers.arxiv_2209_07142.case34TStar_lt_case4Ta2`,
  `Papers.arxiv_2209_07142.case4GammaA1`, `Papers.arxiv_2209_07142.case4GammaA2`,
  `Papers.arxiv_2209_07142.case4GammaB`, `Papers.arxiv_2209_07142.case4GammaD`,
  `Papers.arxiv_2209_07142.case4GammaCSub1`, `Papers.arxiv_2209_07142.case4GammaCSub2`,
  `Papers.arxiv_2209_07142.case4GammaCSub3`, `Papers.arxiv_2209_07142.case4GammaC`,
  `Papers.arxiv_2209_07142.case4Velocity`,
  `Papers.arxiv_2209_07142.case4GammaC_le_case4GammaD`,
  `Papers.arxiv_2209_07142.measurable_case4GammaC`,
  `Papers.arxiv_2209_07142.measurable_case4GammaD`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v2`): Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`, lines 454–559) and
  Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`, lines 561–663).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory

namespace Papers.arxiv_2209_07142

/-! ### Case 3: `u_a > 0`, `u_b < 0`, `u_a + u_b > 0` -/

section Case3

/-- Second switching time `t_{a,2} = (b - a)^2 / (2 (u_a + u_b))` for Case 3. -/
def case3Ta2 (a b u_a u_b : ℝ) : ℝ := (b - a) ^ 2 / (2 * (u_a + u_b))

/-- Unfolding lemma for `case3Ta2`. -/
theorem case3Ta2_def (a b u_a u_b : ℝ) :
    case3Ta2 a b u_a u_b = (b - a) ^ 2 / (2 * (u_a + u_b)) := by rfl

/-- Strict ordering `t* < t_{a,2}` in Case 3 (`a < b`, `u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
theorem case34TStar_lt_case3Ta2 {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) (hu_sum : 0 < u_a + u_b) :
    case34TStar a b u_a u_b < case3Ta2 a b u_a u_b := by
  rw [case34TStar_def, case3Ta2_def]
  have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hlt : u_a + u_b < (Real.sqrt u_a + Real.sqrt (-u_b)) ^ 2 := by
    have hprod : 0 < Real.sqrt u_a * Real.sqrt (-u_b) :=
      mul_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
    nlinarith [Real.sq_sqrt hu_a.le, Real.sq_sqrt (neg_pos.mpr hu_b).le]
  exact div_lt_div_of_pos_left hba (by positivity) (by linarith)

/-- Curve `γ_a` for Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
def case3GammaA (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaA`. -/
theorem case3GammaA_def (a b u_a u_b t : ℝ) :
    case3GammaA a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_{b,1}` for Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
def case3GammaB1 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaB1`. -/
theorem case3GammaB1_def (a b u_a u_b t : ℝ) :
    case3GammaB1 a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_{b,2}` for Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
def case3GammaB2 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case3Ta2 a b u_a u_b then b else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaB2`. -/
theorem case3GammaB2_def (a b u_a u_b t : ℝ) :
    case3GammaB2 a b u_a u_b t =
      if t ≤ case3Ta2 a b u_a u_b then b else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Density curve `γ_d` for Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
def case3GammaD (a d u_a u_b t : ℝ) : ℝ :=
  if t ≤ (d - a) ^ 2 / (2 * (u_a + u_b)) then d else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaD`. -/
theorem case3GammaD_def (a d u_a u_b t : ℝ) :
    case3GammaD a d u_a u_b t =
      if t ≤ (d - a) ^ 2 / (2 * (u_a + u_b)) then d
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Subcase 1 (`c < x*`) density curve `γ_c` for Case 3. -/
def case3GammaCSub1 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (c - a) ^ 2 / (2 * u_a) then c
  else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaCSub1`. -/
theorem case3GammaCSub1_def (a c b u_a u_b t : ℝ) :
    case3GammaCSub1 a c b u_a u_b t =
      if t ≤ (c - a) ^ 2 / (2 * u_a) then c
      else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Subcase 2 (`c = x*`) density curve `γ_c` for Case 3. -/
def case3GammaCSub2 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then c
  else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaCSub2`. -/
theorem case3GammaCSub2_def (a c b u_a u_b t : ℝ) :
    case3GammaCSub2 a c b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then c
      else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Subcase 3 (`c > x*`) density curve `γ_c` for Case 3. -/
def case3GammaCSub3 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
  else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else a + Real.sqrt (2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case3GammaCSub3`. -/
theorem case3GammaCSub3_def (a c b u_a u_b t : ℝ) :
    case3GammaCSub3 a c b u_a u_b t =
      if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
      else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by rfl

/-- Unified density curve `γ_c` for Case 3 across `c < x*`, `c = x*`, and `c > x*`. -/
def case3GammaC (a c b u_a u_b t : ℝ) : ℝ :=
  if c < case34XStar a b u_a u_b then case3GammaCSub1 a c b u_a u_b t
  else if c = case34XStar a b u_a u_b then case3GammaCSub2 a c b u_a u_b t
  else case3GammaCSub3 a c b u_a u_b t

/-- Unfolding lemma for `case3GammaC`. -/
theorem case3GammaC_def (a c b u_a u_b t : ℝ) :
    case3GammaC a c b u_a u_b t =
      if c < case34XStar a b u_a u_b then case3GammaCSub1 a c b u_a u_b t
      else if c = case34XStar a b u_a u_b then case3GammaCSub2 a c b u_a u_b t
      else case3GammaCSub3 a c b u_a u_b t := by rfl

@[simp, grind =]
theorem case3GammaC_of_lt {a c b u_a u_b : ℝ} (h : c < case34XStar a b u_a u_b) (t : ℝ) :
    case3GammaC a c b u_a u_b t = case3GammaCSub1 a c b u_a u_b t := by simp [case3GammaC_def, h]

@[simp, grind =]
theorem case3GammaC_of_eq {a c b u_a u_b : ℝ} (h : c = case34XStar a b u_a u_b) (t : ℝ) :
    case3GammaC a c b u_a u_b t = case3GammaCSub2 a c b u_a u_b t := by simp [case3GammaC_def, h]

@[simp, grind =]
theorem case3GammaC_of_gt {a c b u_a u_b : ℝ} (h : case34XStar a b u_a u_b < c) (t : ℝ) :
    case3GammaC a c b u_a u_b t = case3GammaCSub3 a c b u_a u_b t := by
  simp [case3GammaC_def, not_lt.mpr h.le, h.ne']

/-- Piecewise limit velocity `u(x, t)` for Case 3. -/
def case3Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if a < x ∧ x < case3GammaA a b u_a u_b t then (x - a) / t
  else if case3GammaB1 a b u_a u_b t < x ∧ x < case3GammaB2 a b u_a u_b t then (x - b) / t
  else 0

/-- Unfolding lemma for `case3Velocity`. -/
theorem case3Velocity_def (a b u_a u_b x t : ℝ) :
    case3Velocity a b u_a u_b x t =
      if a < x ∧ x < case3GammaA a b u_a u_b t then (x - a) / t
      else if case3GammaB1 a b u_a u_b t < x ∧ x < case3GammaB2 a b u_a u_b t then (x - b) / t
      else 0 := by rfl

private lemma case3_line_le_b {a b u_a u_b t : ℝ}
    (hab : a < b) (hu_sum : 0 < u_a + u_b) (ht : t ≤ case3Ta2 a b u_a u_b) :
    (a + b) / 2 + ((u_a + u_b) / (b - a)) * t ≤ b := by
  rw [case3Ta2_def] at ht
  have hba : 0 < b - a := sub_pos.mpr hab
  have hprod : ((u_a + u_b) / (b - a)) * t ≤
      ((u_a + u_b) / (b - a)) * ((b - a) ^ 2 / (2 * (u_a + u_b))) :=
    mul_le_mul_of_nonneg_left ht (by positivity)
  have hval : ((u_a + u_b) / (b - a)) * ((b - a) ^ 2 / (2 * (u_a + u_b))) = (b - a) / 2 := by
    field_simp [hba.ne', hu_sum.ne']
  linarith

private lemma case3GammaC_le_case3GammaB2 {a c b u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) (hu_sum : 0 < u_a + u_b) :
    case3GammaC a c b u_a u_b t ≤ case3GammaB2 a b u_a u_b t := by
  have hab : a < b := lt_trans hac hcb
  have hstar_lt := case34TStar_lt_case3Ta2 hab hu_a hu_b hu_sum
  rw [case3GammaC_def, case3GammaB2_def]
  by_cases hta2 : t ≤ case3Ta2 a b u_a u_b
  · simp only [hta2, ↓reduceIte]
    split_ifs
    · rw [case3GammaCSub1_def]
      split_ifs with hc1 hstar
      · exact hcb.le
      · exact case34_pa_le_b_of_le_tStar hab hu_a hu_b hstar
      · exact case3_line_le_b hab hu_sum hta2
    · rw [case3GammaCSub2_def]
      split_ifs
      · exact hcb.le
      · exact case3_line_le_b hab hu_sum hta2
    · rw [case3GammaCSub3_def]
      split_ifs
      · exact hcb.le
      · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
      · exact case3_line_le_b hab hu_sum hta2
  · simp only [hta2, ↓reduceIte]
    have hnot_star : ¬ t ≤ case34TStar a b u_a u_b := fun hs ↦ hta2 (le_trans hs hstar_lt.le)
    have hca_lt : (c - a) ^ 2 / (2 * u_a) < case3Ta2 a b u_a u_b := by
      have h1 : (c - a) ^ 2 / (2 * u_a) < (b - a) ^ 2 / (2 * u_a) :=
        div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by positivity)
      have h2 : (b - a) ^ 2 / (2 * u_a) < case3Ta2 a b u_a u_b := by
        rw [case3Ta2_def]
        exact div_lt_div_of_pos_left (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity)
          (by linarith)
      exact lt_trans h1 h2
    have hnot_c1 : ¬ t ≤ (c - a) ^ 2 / (2 * u_a) := fun hs ↦ hta2 (le_trans hs hca_lt.le)
    split_ifs with hsub1 hsub2
    · rw [case3GammaCSub1_def]; simp only [hnot_c1, hnot_star, hta2, ↓reduceIte, le_rfl]
    · rw [case3GammaCSub2_def]; simp only [hnot_star, hta2, ↓reduceIte, le_rfl]
    · have hcx : case34XStar a b u_a u_b < c := lt_of_le_of_ne (not_lt.mp hsub1) (Ne.symm hsub2)
      have hbc_lt : (b - c) ^ 2 / (-2 * u_b) < case34TStar a b u_a u_b := by
        have hpb := (case34_pa_eq_pb_at_tStar hab hu_a hu_b).2
        have hsub : b - c < Real.sqrt (-2 * u_b * case34TStar a b u_a u_b) := by linarith
        have htstar_nn : 0 ≤ case34TStar a b u_a u_b := by rw [case34TStar_def]; positivity
        have hsq := sq_lt_sq' (by linarith [sub_pos.mpr hcb]) hsub
        rw [Real.sq_sqrt (mul_nonneg (by linarith) htstar_nn)] at hsq
        exact (div_lt_iff₀ (by linarith : 0 < -2 * u_b)).mpr (by linarith)
      have hnot_c3 : ¬ t ≤ (b - c) ^ 2 / (-2 * u_b) :=
        fun hs ↦ hta2 (le_trans hs (lt_trans hbc_lt hstar_lt).le)
      rw [case3GammaCSub3_def]; simp only [hnot_c3, hnot_star, hta2, ↓reduceIte, le_rfl]

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 3 (`a < c < b < d`, `u_a > 0`, `u_b < 0`,
`u_a + u_b > 0`). -/
theorem case3GammaC_le_case3GammaD {a c b d u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hu_a : 0 < u_a) (hu_b : u_b < 0) (hu_sum : 0 < u_a + u_b) :
    case3GammaC a c b u_a u_b t ≤ case3GammaD a d u_a u_b t := by
  have hab : a < b := lt_trans hac hcb
  have had : a < d := lt_trans hab hbd
  have h1 := case3GammaC_le_case3GammaB2 hac hcb hu_a hu_b hu_sum (t := t)
  have h2 : case3GammaB2 a b u_a u_b t ≤ case3GammaD a d u_a u_b t := by
    rw [case3GammaB2_def, case3GammaD_def]
    have hta2_lt : case3Ta2 a b u_a u_b < (d - a) ^ 2 / (2 * (u_a + u_b)) := by
      rw [case3Ta2_def]
      exact div_lt_div_of_pos_right (sq_lt_sq' (by linarith) (by linarith)) (by positivity)
    by_cases hta2 : t ≤ case3Ta2 a b u_a u_b
    · simp only [hta2, le_trans hta2 hta2_lt.le, ↓reduceIte, hbd.le]
    · by_cases hd1 : t ≤ (d - a) ^ 2 / (2 * (u_a + u_b))
      · simp only [hta2, hd1, ↓reduceIte]
        have hle : 2 * (u_a + u_b) * t ≤ (d - a) ^ 2 := by
          linarith [(le_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp hd1]
        linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr had).le, hle⟩]
      · simp only [hta2, hd1, ↓reduceIte, le_rfl]
  exact le_trans h1 h2

/-- Measurability of `case3GammaC`. -/
theorem measurable_case3GammaC (a c b u_a u_b : ℝ) : Measurable (case3GammaC a c b u_a u_b) := by
  rw [show case3GammaC a c b u_a u_b = fun t ↦
      if c < case34XStar a b u_a u_b then case3GammaCSub1 a c b u_a u_b t
      else if c = case34XStar a b u_a u_b then case3GammaCSub2 a c b u_a u_b t
      else case3GammaCSub3 a c b u_a u_b t from funext (case3GammaC_def a c b u_a u_b)]
  split_ifs
  · exact measurable_pw3 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.add (measurable_sqrt_mul_const _))
  · exact measurable_pw2 measurable_const
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.add (measurable_sqrt_mul_const _))
  · exact measurable_pw3 measurable_const (measurable_const.sub (measurable_sqrt_mul_const _))
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.add (measurable_sqrt_mul_const _))

/-- Measurability of `case3GammaD`. -/
theorem measurable_case3GammaD (a d u_a u_b : ℝ) : Measurable (case3GammaD a d u_a u_b) :=
  measurable_pw1 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))

end Case3

/-! ### Case 4: `u_a > 0`, `u_b < 0`, `u_a + u_b < 0` -/

section Case4

/-- Second switching time `t_{a,2} = (b - a)^2 / (-2 (u_a + u_b))` for Case 4. -/
def case4Ta2 (a b u_a u_b : ℝ) : ℝ := (b - a) ^ 2 / (-2 * (u_a + u_b))

/-- Unfolding lemma for `case4Ta2`. -/
theorem case4Ta2_def (a b u_a u_b : ℝ) :
    case4Ta2 a b u_a u_b = (b - a) ^ 2 / (-2 * (u_a + u_b)) := by rfl

/-- Strict ordering `t* < t_{a,2}` in Case 4 (`a < b`, `u_a > 0`, `u_b < 0`, `u_a + u_b < 0`). -/
theorem case34TStar_lt_case4Ta2 {a b u_a u_b : ℝ}
    (hab : a < b) (hu_a : 0 < u_a) (hu_b : u_b < 0) (hu_sum : u_a + u_b < 0) :
    case34TStar a b u_a u_b < case4Ta2 a b u_a u_b := by
  rw [case34TStar_def, case4Ta2_def]
  have hba : 0 < (b - a) ^ 2 := sq_pos_of_pos (sub_pos.mpr hab)
  have hlt : -(u_a + u_b) < (Real.sqrt u_a + Real.sqrt (-u_b)) ^ 2 := by
    have hprod : 0 < Real.sqrt u_a * Real.sqrt (-u_b) :=
      mul_pos (Real.sqrt_pos.mpr hu_a) (Real.sqrt_pos.mpr (neg_pos.mpr hu_b))
    nlinarith [Real.sq_sqrt hu_a.le, Real.sq_sqrt (neg_pos.mpr hu_b).le]
  exact div_lt_div_of_pos_left hba (by linarith) (by linarith)

/-- Curve `γ_{a,1}` for Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`). -/
def case4GammaA1 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case4Ta2 a b u_a u_b then a else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaA1`. -/
theorem case4GammaA1_def (a b u_a u_b t : ℝ) :
    case4GammaA1 a b u_a u_b t =
      if t ≤ case4Ta2 a b u_a u_b then a else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_{a,2}` for Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`). -/
def case4GammaA2 (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaA2`. -/
theorem case4GammaA2_def (a b u_a u_b t : ℝ) :
    case4GammaA2 a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Curve `γ_b` for Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`). -/
def case4GammaB (a b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaB`. -/
theorem case4GammaB_def (a b u_a u_b t : ℝ) :
    case4GammaB a b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Stationary right density curve `γ_d(t) = d` for Case 4 (`u_a > 0`, `u_b < 0`,
`u_a + u_b < 0`). -/
def case4GammaD (d _t : ℝ) : ℝ := d

/-- Unfolding lemma for `case4GammaD`. -/
theorem case4GammaD_def (d t : ℝ) : case4GammaD d t = d := by rfl

/-- Subcase 1 (`c < x*`) density curve `γ_c` for Case 4. -/
def case4GammaCSub1 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (c - a) ^ 2 / (2 * u_a) then c
  else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
  else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaCSub1`. -/
theorem case4GammaCSub1_def (a c b u_a u_b t : ℝ) :
    case4GammaCSub1 a c b u_a u_b t =
      if t ≤ (c - a) ^ 2 / (2 * u_a) then c
      else if t ≤ case34TStar a b u_a u_b then a + Real.sqrt (2 * u_a * t)
      else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Subcase 2 (`c = x*`) density curve `γ_c` for Case 4. -/
def case4GammaCSub2 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ case34TStar a b u_a u_b then c
  else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaCSub2`. -/
theorem case4GammaCSub2_def (a c b u_a u_b t : ℝ) :
    case4GammaCSub2 a c b u_a u_b t =
      if t ≤ case34TStar a b u_a u_b then c
      else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Subcase 3 (`c > x*`) density curve `γ_c` for Case 4. -/
def case4GammaCSub3 (a c b u_a u_b t : ℝ) : ℝ :=
  if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
  else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
  else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  else b - Real.sqrt (-2 * (u_a + u_b) * t)

/-- Unfolding lemma for `case4GammaCSub3`. -/
theorem case4GammaCSub3_def (a c b u_a u_b t : ℝ) :
    case4GammaCSub3 a c b u_a u_b t =
      if t ≤ (b - c) ^ 2 / (-2 * u_b) then c
      else if t ≤ case34TStar a b u_a u_b then b - Real.sqrt (-2 * u_b * t)
      else if t ≤ case4Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else b - Real.sqrt (-2 * (u_a + u_b) * t) := by rfl

/-- Unified density curve `γ_c` for Case 4 across `c < x*`, `c = x*`, and `c > x*`. -/
def case4GammaC (a c b u_a u_b t : ℝ) : ℝ :=
  if c < case34XStar a b u_a u_b then case4GammaCSub1 a c b u_a u_b t
  else if c = case34XStar a b u_a u_b then case4GammaCSub2 a c b u_a u_b t
  else case4GammaCSub3 a c b u_a u_b t

/-- Unfolding lemma for `case4GammaC`. -/
theorem case4GammaC_def (a c b u_a u_b t : ℝ) :
    case4GammaC a c b u_a u_b t =
      if c < case34XStar a b u_a u_b then case4GammaCSub1 a c b u_a u_b t
      else if c = case34XStar a b u_a u_b then case4GammaCSub2 a c b u_a u_b t
      else case4GammaCSub3 a c b u_a u_b t := by rfl

@[simp, grind =]
theorem case4GammaC_of_lt {a c b u_a u_b : ℝ} (h : c < case34XStar a b u_a u_b) (t : ℝ) :
    case4GammaC a c b u_a u_b t = case4GammaCSub1 a c b u_a u_b t := by simp [case4GammaC_def, h]

@[simp, grind =]
theorem case4GammaC_of_eq {a c b u_a u_b : ℝ} (h : c = case34XStar a b u_a u_b) (t : ℝ) :
    case4GammaC a c b u_a u_b t = case4GammaCSub2 a c b u_a u_b t := by simp [case4GammaC_def, h]

@[simp, grind =]
theorem case4GammaC_of_gt {a c b u_a u_b : ℝ} (h : case34XStar a b u_a u_b < c) (t : ℝ) :
    case4GammaC a c b u_a u_b t = case4GammaCSub3 a c b u_a u_b t := by
  simp [case4GammaC_def, not_lt.mpr h.le, h.ne']

/-- Piecewise limit velocity `u(x, t)` for Case 4. -/
def case4Velocity (a b u_a u_b x t : ℝ) : ℝ :=
  if case4GammaA1 a b u_a u_b t < x ∧ x < case4GammaA2 a b u_a u_b t then (x - a) / t
  else if case4GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
  else 0

/-- Unfolding lemma for `case4Velocity`. -/
theorem case4Velocity_def (a b u_a u_b x t : ℝ) :
    case4Velocity a b u_a u_b x t =
      if case4GammaA1 a b u_a u_b t < x ∧ x < case4GammaA2 a b u_a u_b t then (x - a) / t
      else if case4GammaB a b u_a u_b t < x ∧ x < b then (x - b) / t
      else 0 := by rfl

/-- Ordering `γ_c(t) ≤ γ_d(t)` for Case 4 (`a < c < b < d`, `u_a > 0`, `u_b < 0`,
`u_a + u_b < 0`, `t ≥ 0`). -/
theorem case4GammaC_le_case4GammaD {a c b d u_a u_b t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hu_a : 0 < u_a) (hu_b : u_b < 0) (hu_sum : u_a + u_b < 0) (ht : 0 ≤ t) :
    case4GammaC a c b u_a u_b t ≤ case4GammaD d t := by
  have hab : a < b := lt_trans hac hcb
  have hline_le_b : (a + b) / 2 + ((u_a + u_b) / (b - a)) * t ≤ b := by
    have hba : 0 < b - a := sub_pos.mpr hab
    have hneg : ((u_a + u_b) / (b - a)) * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hu_sum.le hba.le) ht
    linarith
  have hle_b : case4GammaC a c b u_a u_b t ≤ b := by
    rw [case4GammaC_def]
    split_ifs
    · rw [case4GammaCSub1_def]
      split_ifs with hc1 hstar
      · exact hcb.le
      · exact case34_pa_le_b_of_le_tStar hab hu_a hu_b hstar
      · exact hline_le_b
      · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
    · rw [case4GammaCSub2_def]
      split_ifs
      · exact hcb.le
      · exact hline_le_b
      · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
    · rw [case4GammaCSub3_def]
      split_ifs
      · exact hcb.le
      · linarith [Real.sqrt_nonneg (-2 * u_b * t)]
      · exact hline_le_b
      · linarith [Real.sqrt_nonneg (-2 * (u_a + u_b) * t)]
  rw [case4GammaD_def]
  exact le_trans hle_b hbd.le

/-- Measurability of `case4GammaC`. -/
theorem measurable_case4GammaC (a c b u_a u_b : ℝ) : Measurable (case4GammaC a c b u_a u_b) := by
  rw [show case4GammaC a c b u_a u_b = fun t ↦
      if c < case34XStar a b u_a u_b then case4GammaCSub1 a c b u_a u_b t
      else if c = case34XStar a b u_a u_b then case4GammaCSub2 a c b u_a u_b t
      else case4GammaCSub3 a c b u_a u_b t from funext (case4GammaC_def a c b u_a u_b)]
  split_ifs
  · exact measurable_pw3 measurable_const (measurable_const.add (measurable_sqrt_mul_const _))
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.sub (measurable_sqrt_mul_const _))
  · exact measurable_pw2 measurable_const
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.sub (measurable_sqrt_mul_const _))
  · exact measurable_pw3 measurable_const (measurable_const.sub (measurable_sqrt_mul_const _))
      (measurable_const.add (measurable_const.mul measurable_id))
      (measurable_const.sub (measurable_sqrt_mul_const _))

/-- Measurability of `case4GammaD`. -/
theorem measurable_case4GammaD (d : ℝ) : Measurable (case4GammaD d) := measurable_const

end Case4

end Papers.arxiv_2209_07142

end
