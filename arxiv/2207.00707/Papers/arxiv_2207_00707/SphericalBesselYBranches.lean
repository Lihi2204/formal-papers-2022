module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David R. Stoutemyer, "Inverse spherical
   Bessel functions generalize Lambert W and solve similar equations containing trigonometric or
   hyperbolic subexpressions or their inverses", arXiv:2207.00707 (v4),
   https://arxiv.org/abs/2207.00707. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00707.SphericalBesselY

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Table 2 Infsupum Abscissas and Canonical Proposition 1 Branches for `y_0(x)`

Formalization of Table 2 (`Table:y0(x)InfimaAndSuprema`) and the canonical maximally monotonic
branch partition of `y_0(x) = -cos x / x` from Section 2 of `arXiv:2207.00707v4`: positive
stationary points `y0ExtremaPos`, signed Table 2 abscissas `y0InfsupumAbscissa`, certified
enclosures at `m = ±1, ±2`, and the canonical Proposition 1 branch partition `y0BranchInterval`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2207_00707

/-! ### All positive stationary points of `y_0(x)` -/

/-- Numerator `x * sin x + cos x` of `y_0'(x) = (x * sin x + cos x) / x^2`. -/
def y0CritNum (x : ℝ) : ℝ := x * Real.sin x + Real.cos x

/-- Definitional unfolding of `y0CritNum`. -/
theorem y0CritNum_def (x : ℝ) : y0CritNum x = x * Real.sin x + Real.cos x := by
  unfold y0CritNum; rfl

/-- Derivative of `y_0(x)` on `x ≠ 0`: `y_0'(x) = (x * sin x + cos x) / x^2`. -/
theorem deriv_realSphericalBesselY_zero {x : ℝ} (hx : x ≠ 0) :
    deriv (realSphericalBesselY 0) x = (x * Real.sin x + Real.cos x) / x ^ 2 := by
  rw [deriv_realSphericalBesselY 0 hx, realSphericalBesselY_one]; push_cast; field_simp [hx]; ring

/-- `y0CritNum` has derivative `x * cos x` everywhere on `ℝ`. -/
theorem hasDerivAt_y0CritNum (x : ℝ) : HasDerivAt y0CritNum (x * Real.cos x) x := by
  have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_sin x)).add (Real.hasDerivAt_cos x)
  exact (h1.congr_of_eventuallyEq (Eventually.of_forall y0CritNum_def)).congr_deriv
    (by simp [id_eq])

/-- `deriv y0CritNum x = x * cos x`. -/
theorem deriv_y0CritNum (x : ℝ) : deriv y0CritNum x = x * Real.cos x :=
  (hasDerivAt_y0CritNum x).deriv

/-- At every nonzero root of `y0CritNum`, the ordinate satisfies `y_0(x) = sin x`. -/
theorem realSphericalBesselY_zero_eq_sin_of_y0CritNum_eq_zero {x : ℝ} (hx : x ≠ 0)
    (hc : y0CritNum x = 0) : realSphericalBesselY 0 x = Real.sin x := by
  rw [y0CritNum_def] at hc
  rw [realSphericalBesselY_zero, show -Real.cos x = x * Real.sin x by linarith]
  exact mul_div_cancel_left₀ (Real.sin x) hx

private lemma cos_add_nat_mul_pi (u : ℝ) :
    ∀ k : ℕ, Real.cos (u + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.cos u
  | 0 => by simp
  | k + 1 => by
      push_cast; rw [show u + ((k : ℝ) + 1) * Real.pi = (u + (k : ℝ) * Real.pi) + Real.pi by ring,
        Real.cos_add_pi, cos_add_nat_mul_pi u k, pow_succ]; ring
private lemma sin_add_nat_mul_pi (u : ℝ) :
    ∀ k : ℕ, Real.sin (u + (k : ℝ) * Real.pi) = (-1 : ℝ) ^ k * Real.sin u
  | 0 => by simp
  | k + 1 => by
      push_cast; rw [show u + ((k : ℝ) + 1) * Real.pi = (u + (k : ℝ) * Real.pi) + Real.pi by ring,
        Real.sin_add_pi, sin_add_nat_mul_pi u k, pow_succ]; ring
private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_pow]; norm_num
private lemma signed_y0CritNum_at_mul_pi (k : ℕ) :
    (-1 : ℝ) ^ k * y0CritNum ((k : ℝ) * Real.pi) = 1 := by
  rw [y0CritNum_def, show (k : ℝ) * Real.pi = 0 + (k : ℝ) * Real.pi by ring,
    sin_add_nat_mul_pi, cos_add_nat_mul_pi, Real.sin_zero, Real.cos_zero]
  linear_combination neg_one_pow_mul_self k
private lemma signed_y0CritNum_ge_one_on_first_half (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1 / 2) * Real.pi)) :
    1 ≤ (-1 : ℝ) ^ k * y0CritNum x := by
  have hmono : MonotoneOn (fun t : ℝ ↦ (-1 : ℝ) ^ k * y0CritNum t)
      (Icc ((k : ℝ) * Real.pi) (((k : ℝ) + 1 / 2) * Real.pi)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ ↦ ((hasDerivAt_y0CritNum t).const_mul _).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hasDerivAt_y0CritNum t).const_mul _).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [((hasDerivAt_y0CritNum t).const_mul ((-1 : ℝ) ^ k)).deriv,
      show (-1 : ℝ) ^ k * (t * Real.cos t) = t * ((-1 : ℝ) ^ k * Real.cos t) by ring]
    refine mul_nonneg (le_trans (by positivity) ht.1.le) ?_
    rw [show t = (t - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring, cos_add_nat_mul_pi,
      ← mul_assoc, neg_one_pow_mul_self, one_mul]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
  simpa [signed_y0CritNum_at_mul_pi] using hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ hx hx.1
private lemma strictAntiOn_signed_y0CritNum_second_half (k : ℕ) :
    StrictAntiOn (fun t : ℝ ↦ (-1 : ℝ) ^ k * y0CritNum t)
      (Icc (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun t _ ↦ ((hasDerivAt_y0CritNum t).const_mul _).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Icc] at ht
  rw [((hasDerivAt_y0CritNum t).const_mul ((-1 : ℝ) ^ k)).deriv,
    show (-1 : ℝ) ^ k * (t * Real.cos t) = t * ((-1 : ℝ) ^ k * Real.cos t) by ring]
  refine mul_neg_of_pos_of_neg (lt_trans (by positivity) ht.1) ?_
  rw [show t = (t - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring, cos_add_nat_mul_pi,
    ← mul_assoc, neg_one_pow_mul_self, one_mul]
  exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])

/-- For every `k : ℕ`, `y0CritNum` has a unique root in `((k + 1 / 2) * π, (k + 1) * π)`. -/
theorem existsUnique_y0CritNum_zero_in_Ioo (k : ℕ) :
    ∃! x : ℝ, x ∈ Ioo (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi) ∧
      y0CritNum x = 0 := by
  let f (t : ℝ) : ℝ := (-1 : ℝ) ^ k * y0CritNum t
  have hfa : 0 < f (((k : ℝ) + 1 / 2) * Real.pi) := by
    have hge := signed_y0CritNum_ge_one_on_first_half k ⟨by linarith [Real.pi_pos], le_rfl⟩
    dsimp only [f]; linarith
  have hfb : f (((k : ℝ) + 1) * Real.pi) < 0 := by
    have h1 := signed_y0CritNum_at_mul_pi (k + 1); push_cast at h1; rw [pow_succ] at h1
    dsimp only [f]; linarith
  have hcont : ContinuousOn f (Icc (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi)) :=
    fun t _ ↦ ((hasDerivAt_y0CritNum t).const_mul _).continuousAt.continuousWithinAt
  obtain ⟨r, hrmem, hreq⟩ :=
    intermediate_value_Icc' (by linarith [Real.pi_pos]) hcont ⟨hfb.le, hfa.le⟩
  refine ⟨r, ⟨⟨lt_of_le_of_ne hrmem.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hrmem.2 (by rintro rfl; linarith)⟩,
    (mul_eq_zero.mp hreq).resolve_left (pow_ne_zero k (by norm_num))⟩,
    fun y hy ↦ (strictAntiOn_signed_y0CritNum_second_half k).injOn ⟨hy.1.1.le, hy.1.2.le⟩ hrmem ?_⟩
  dsimp only [f] at hreq; rw [hy.2, mul_zero, hreq]

/-- The `k`-th positive stationary point (`k : ℕ`) of `y_0(x)` in `((k + 1/2)π, (k + 1)π)`. -/
def y0ExtremaPos (k : ℕ) : ℝ := Classical.choose (existsUnique_y0CritNum_zero_in_Ioo k).exists

/-- Definitional unfolding of `y0ExtremaPos`. -/
theorem y0ExtremaPos_def (k : ℕ) :
    y0ExtremaPos k = Classical.choose (existsUnique_y0CritNum_zero_in_Ioo k).exists := by
  unfold y0ExtremaPos; rfl
/-- `y0ExtremaPos k` lies strictly in `((k + 1 / 2) * π, (k + 1) * π)`. -/
theorem y0ExtremaPos_mem_Ioo (k : ℕ) :
    y0ExtremaPos k ∈ Ioo (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi) :=
  (Classical.choose_spec (existsUnique_y0CritNum_zero_in_Ioo k).exists).1
/-- Every `y0ExtremaPos k` is strictly positive. -/
theorem y0ExtremaPos_pos (k : ℕ) : 0 < y0ExtremaPos k :=
  lt_trans (by positivity) (y0ExtremaPos_mem_Ioo k).1
/-- `y0ExtremaPos k` is a root of `y0CritNum`. -/
theorem y0CritNum_y0ExtremaPos (k : ℕ) : y0CritNum (y0ExtremaPos k) = 0 :=
  (Classical.choose_spec (existsUnique_y0CritNum_zero_in_Ioo k).exists).2
/-- `y0ExtremaPos k` is a stationary point of `y_0(x)`. -/
theorem deriv_realSphericalBesselY_zero_y0ExtremaPos (k : ℕ) :
    deriv (realSphericalBesselY 0) (y0ExtremaPos k) = 0 := by
  rw [deriv_realSphericalBesselY_zero (y0ExtremaPos_pos k).ne', ← y0CritNum_def,
    y0CritNum_y0ExtremaPos, zero_div]
/-- Uniqueness of `y0ExtremaPos k` in `[(k + 1 / 2) * π, (k + 1) * π]`. -/
theorem eq_y0ExtremaPos_of_mem_Icc {k : ℕ} {x : ℝ}
    (hx : x ∈ Icc (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi))
    (h0 : y0CritNum x = 0) : x = y0ExtremaPos k := by
  have hm := y0ExtremaPos_mem_Ioo k
  exact (strictAntiOn_signed_y0CritNum_second_half k).injOn hx ⟨hm.1.le, hm.2.le⟩
    (by simp [h0, y0CritNum_y0ExtremaPos k])
/-- The sequence `y0ExtremaPos` is strictly increasing. -/
theorem strictMono_y0ExtremaPos : StrictMono y0ExtremaPos := fun j k hjk ↦ by
  have hj := (y0ExtremaPos_mem_Ioo j).2; have hk := (y0ExtremaPos_mem_Ioo k).1
  have hnat : ((j : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hjk
  nlinarith [Real.pi_pos]
/-- Positive roots of `y0CritNum`: for `x > 0`, `y0CritNum x = 0 ↔ ∃ k, x = y0ExtremaPos k`. -/
theorem y0CritNum_eq_zero_iff_exists_y0ExtremaPos {x : ℝ} (hx : 0 < x) :
    y0CritNum x = 0 ↔ ∃ k : ℕ, x = y0ExtremaPos k := by
  refine ⟨fun h0 ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ y0CritNum_y0ExtremaPos k⟩
  let k : ℕ := Nat.floor (x / Real.pi)
  have hk_le : (k : ℝ) * Real.pi ≤ x :=
    (le_div_iff₀ Real.pi_pos).mp (Nat.floor_le (div_nonneg hx.le Real.pi_pos.le))
  have hx_lt : x < ((k : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).mp (Nat.lt_floor_add_one (x / Real.pi))
  have hhalf_lt : ((k : ℝ) + 1 / 2) * Real.pi < x := by
    by_contra hle; push Not at hle
    have hge := signed_y0CritNum_ge_one_on_first_half k ⟨hk_le, hle⟩
    rw [h0, mul_zero] at hge; linarith
  exact ⟨k, eq_y0ExtremaPos_of_mem_Icc ⟨hhalf_lt.le, hx_lt.le⟩ h0⟩
/-- Complete classification of positive stationary points of `y_0(x)`. -/
theorem deriv_realSphericalBesselY_zero_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    deriv (realSphericalBesselY 0) x = 0 ↔ ∃ k : ℕ, x = y0ExtremaPos k := by
  rw [deriv_realSphericalBesselY_zero hx.ne', ← y0CritNum_def, div_eq_zero_iff]
  simp [pow_ne_zero 2 hx.ne', y0CritNum_eq_zero_iff_exists_y0ExtremaPos hx]
/-- `y0ExtremaPos 0` coincides with `dottieExtrema1`. -/
theorem y0ExtremaPos_zero : y0ExtremaPos 0 = dottieExtrema1 := by
  have hd := dottieExtrema1_mem_Ioo; have hd_pos : 0 < dottieExtrema1 := by linarith [hd.1]
  have hcrit : y0CritNum dottieExtrema1 = 0 := by
    have h := deriv_realSphericalBesselY_zero_dottieExtrema1
    rw [deriv_realSphericalBesselY_zero hd_pos.ne', ← y0CritNum_def, div_eq_zero_iff] at h
    exact h.resolve_right (pow_ne_zero 2 hd_pos.ne')
  refine (eq_y0ExtremaPos_of_mem_Icc (k := 0) ?_ hcrit).symm
  simp only [Nat.cast_zero, zero_add, one_mul]
  exact ⟨by linarith [hd.1, Real.pi_lt_four], by linarith [hd.2, Real.pi_gt_three]⟩

private lemma signed_y0CritNum_pos_on_Ioo (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (y0ExtremaPos k) (y0ExtremaPos (k + 1))) :
    0 < (-1 : ℝ) ^ (k + 1) * y0CritNum x := by
  have hmk := y0ExtremaPos_mem_Ioo k; have hmk1 := y0ExtremaPos_mem_Ioo (k + 1); push_cast at hmk1
  by_cases h1 : x ≤ ((k : ℝ) + 1) * Real.pi
  · have hlt := strictAntiOn_signed_y0CritNum_second_half k
      ⟨hmk.1.le, hmk.2.le⟩ ⟨(hmk.1.trans hx.1).le, h1⟩ hx.1
    dsimp only at hlt; rw [y0CritNum_y0ExtremaPos k, mul_zero] at hlt; rw [pow_succ]; linarith
  · push Not at h1
    by_cases h2 : x ≤ ((k : ℝ) + 1 + 1 / 2) * Real.pi
    · linarith [signed_y0CritNum_ge_one_on_first_half (k + 1) (by push_cast; exact ⟨h1.le, h2⟩)]
    · push Not at h2
      have hgt := strictAntiOn_signed_y0CritNum_second_half (k + 1)
        (by push_cast; exact ⟨h2.le, (hx.2.trans hmk1.2).le⟩)
        (by push_cast; exact ⟨hmk1.1.le, hmk1.2.le⟩) hx.2
      dsimp only at hgt; rw [y0CritNum_y0ExtremaPos (k + 1), mul_zero] at hgt; exact hgt

/-! ### Signed Table 2 infsupum abscissas `x_{0,m}` -/

/-- **Table 2 (`Table:y0(x)InfimaAndSuprema`)**: signed infsupum abscissas `x_{0,m}` (`m : ℤ`) of
`y_0(x)`: `x_{0,0} = 0`, `x_{0,m} = y0ExtremaPos (m - 1)` (`m > 0`), `-x_{0,-m}` (`m < 0`). -/
def y0InfsupumAbscissa (m : ℤ) : ℝ :=
  if m = 0 then 0 else if 0 < m then y0ExtremaPos (m.toNat - 1) else -y0ExtremaPos ((-m).toNat - 1)

/-- Definitional unfolding of `y0InfsupumAbscissa`. -/
theorem y0InfsupumAbscissa_def (m : ℤ) :
    y0InfsupumAbscissa m = if m = 0 then 0
      else if 0 < m then y0ExtremaPos (m.toNat - 1) else -y0ExtremaPos ((-m).toNat - 1) := by
  unfold y0InfsupumAbscissa; rfl

/-- `x_{0,0} = 0` (Table 2, row `m = 0`). -/
@[simp]
theorem y0InfsupumAbscissa_zero : y0InfsupumAbscissa 0 = 0 := by simp [y0InfsupumAbscissa_def]

private lemma y0InfsupumAbscissa_of_pos {m : ℤ} (hm : 0 < m) :
    y0InfsupumAbscissa m = y0ExtremaPos (m.toNat - 1) := by
  rw [y0InfsupumAbscissa_def]; split_ifs <;> first | rfl | omega
private lemma y0InfsupumAbscissa_of_neg {m : ℤ} (hm : m < 0) :
    y0InfsupumAbscissa m = -y0ExtremaPos ((-m).toNat - 1) := by
  rw [y0InfsupumAbscissa_def]; split_ifs <;> first | rfl | omega
private lemma y0InfsupumAbscissa_pos_of_pos {m : ℤ} (hm : 0 < m) : 0 < y0InfsupumAbscissa m := by
  rw [y0InfsupumAbscissa_of_pos hm]; exact y0ExtremaPos_pos _
private lemma y0InfsupumAbscissa_neg_of_neg {m : ℤ} (hm : m < 0) : y0InfsupumAbscissa m < 0 := by
  rw [y0InfsupumAbscissa_of_neg hm]; exact neg_lt_zero.mpr (y0ExtremaPos_pos _)

/-- `x_{0,1} = dottieExtrema1` (Table 2, row `m = 1`). -/
theorem y0InfsupumAbscissa_one : y0InfsupumAbscissa 1 = dottieExtrema1 := by
  rw [y0InfsupumAbscissa_of_pos (by omega)]; exact y0ExtremaPos_zero

/-- Odd symmetry of the Table 2 infsupum abscissas: `x_{0,-m} = -x_{0,m}`. -/
theorem y0InfsupumAbscissa_neg (m : ℤ) : y0InfsupumAbscissa (-m) = -y0InfsupumAbscissa m := by
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · rw [y0InfsupumAbscissa_of_pos (neg_pos.mpr hlt), y0InfsupumAbscissa_of_neg hlt, neg_neg]
  · simp
  · rw [y0InfsupumAbscissa_of_neg (neg_lt_zero.mpr hgt), y0InfsupumAbscissa_of_pos hgt, neg_neg]

/-- The Table 2 infsupum abscissas `m ↦ x_{0,m}` are strictly increasing on `ℤ`. -/
theorem strictMono_y0InfsupumAbscissa : StrictMono y0InfsupumAbscissa := by
  intro a b hab
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [y0InfsupumAbscissa_of_neg ha, y0InfsupumAbscissa_of_neg hb, neg_lt_neg_iff]
      exact strictMono_y0ExtremaPos (by omega)
    · rw [y0InfsupumAbscissa_zero]; exact y0InfsupumAbscissa_neg_of_neg ha
    · exact (y0InfsupumAbscissa_neg_of_neg ha).trans (y0InfsupumAbscissa_pos_of_pos hb)
  · rw [y0InfsupumAbscissa_zero]; exact y0InfsupumAbscissa_pos_of_pos hab
  · rw [y0InfsupumAbscissa_of_pos ha, y0InfsupumAbscissa_of_pos (ha.trans hab)]
    exact strictMono_y0ExtremaPos (by omega)

/-- `x_{0,m} → +∞` as `m → +∞`. -/
theorem tendsto_y0InfsupumAbscissa_atTop : Tendsto y0InfsupumAbscissa atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  refine ⟨max 1 (Int.ceil (B / Real.pi) + 1), fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := by have := (le_max_left _ _).trans hm; omega
  have hcast : (Int.ceil (B / Real.pi) : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hm
  have hnat : ((m.toNat - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : (1 : ℕ) ≤ m.toNat), Nat.cast_one]
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℝ) - 1) (Int.toNat_of_nonneg hm_pos.le)
  have hlow := (y0ExtremaPos_mem_Ioo (m.toNat - 1)).1; rw [hnat] at hlow
  have hB : B ≤ (Int.ceil (B / Real.pi) : ℝ) * Real.pi :=
    (div_le_iff₀ Real.pi_pos).mp (Int.le_ceil _)
  rw [y0InfsupumAbscissa_of_pos hm_pos]; nlinarith [Real.pi_pos]

/-- `x_{0,m} → -∞` as `m → -∞`. -/
theorem tendsto_y0InfsupumAbscissa_atBot : Tendsto y0InfsupumAbscissa atBot atBot :=
  ((Filter.tendsto_neg_atTop_atBot.comp tendsto_y0InfsupumAbscissa_atTop).comp
    tendsto_neg_atBot_atTop).congr fun m ↦ by simp [y0InfsupumAbscissa_neg]

/-! ### Table 2 numerical enclosures (`m = ±1, ±2`) -/

private lemma pos_of_deriv_pos_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (h0 : g 0 = 0)
    (hd : ∀ t > 0, 0 < deriv g t) {x : ℝ} (hx : 0 < x) : 0 < g x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0) hg fun t ht ↦
    hd t (by rwa [interior_Ici] at ht)
  simpa [h0] using hm (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
private lemma cos_lt_deg4 {x : ℝ} (hx : 0 < x) : Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  linarith [pos_of_deriv_pos_zero (g := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
    (by fun_prop) (by norm_num) (fun t ht ↦ by
      have : deriv (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t =
        Real.sin t - (t - t ^ 3 / 6) := by simp (disch := fun_prop); ring
      linarith [Real.sin_gt_sub_cube ht]) hx]
private lemma sin_lt_deg5 {x : ℝ} (hx : 0 < x) : Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  linarith [pos_of_deriv_pos_zero (g := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t)
    (by fun_prop) (by norm_num) (fun t ht ↦ by
      have : deriv (fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t =
        (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t := by simp (disch := fun_prop); ring
      linarith [cos_lt_deg4 ht]) hx]
private lemma cos_gt_deg6 {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  linarith [pos_of_deriv_pos_zero
    (g := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (by fun_prop)
    (by norm_num) (fun t ht ↦ by
      have : deriv (fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t =
        (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t := by simp (disch := fun_prop); ring
      linarith [sin_lt_deg5 ht]) hx]
private lemma sin_gt_deg7 {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x := by
  linarith [pos_of_deriv_pos_zero
    (g := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (by fun_prop)
    (by norm_num) (fun t ht ↦ by
      have : deriv (fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t =
        Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by simp (disch := fun_prop); ring
      linarith [cos_gt_deg6 ht]) hx]
private lemma sin_lt_of_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Real.sin u < Real.sin v :=
  Real.strictMonoOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ huv
private lemma cos_lt_of_lt_one {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) (huv : u < v) :
    Real.cos v < Real.cos u :=
  Real.strictAntiOn_cos ⟨hu, by linarith [Real.pi_gt_three]⟩
    ⟨hu.trans huv.le, by linarith [Real.pi_gt_three]⟩ huv
private lemma crit_pos_of_lb {a u u0 : ℝ} (ha : 0 < a) (hu0 : 0 < u0) (hu : u ≤ 1) (hlt : u0 < u)
    (hnum : 1 - u0 ^ 2 / 2 + u0 ^ 4 / 24 <
      a * (u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040)) :
    0 < a * Real.sin u - Real.cos u := by
  nlinarith [sin_lt_of_lt_one hu0.le hu hlt, cos_lt_of_lt_one hu0.le hu hlt,
    sin_gt_deg7 hu0, cos_lt_deg4 hu0]
private lemma crit_neg_of_ub {b u u1 : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hu1 : u1 ≤ 1) (hlt : u < u1)
    (hnum : b * (u1 - u1 ^ 3 / 6 + u1 ^ 5 / 120) <
      1 - u1 ^ 2 / 2 + u1 ^ 4 / 24 - u1 ^ 6 / 720) :
    b * Real.sin u - Real.cos u < 0 := by
  have hu1_pos : 0 < u1 := lt_of_le_of_lt hu hlt
  nlinarith [sin_lt_of_lt_one hu hu1 hlt, cos_lt_of_lt_one hu hu1 hlt,
    sin_lt_deg5 hu1_pos, cos_gt_deg6 hu1_pos]
private lemma sin_mem_Ioo_of_bounds {u u0 u1 l r : ℝ} (hu0 : 0 < u0) (hu1 : u1 ≤ 1)
    (h1 : u0 < u) (h2 : u < u1)
    (hl : l < u0 - u0 ^ 3 / 6 + u0 ^ 5 / 120 - u0 ^ 7 / 5040)
    (hr : u1 - u1 ^ 3 / 6 + u1 ^ 5 / 120 < r) : Real.sin u ∈ Ioo l r := by
  have hs1 := sin_lt_of_lt_one hu0.le (h2.le.trans hu1) h1
  have hs2 := sin_lt_of_lt_one (hu0.le.trans h1.le) hu1 h2
  exact ⟨by linarith [sin_gt_deg7 hu0], by linarith [sin_lt_deg5 (hu0.trans (h1.trans h2))]⟩
private lemma y0ExtremaPos_mem_Ioo_of_sign {k : ℕ} {a b : ℝ}
    (ha : a ∈ Icc (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi))
    (hb : b ∈ Icc (((k : ℝ) + 1 / 2) * Real.pi) (((k : ℝ) + 1) * Real.pi))
    (hpa : 0 < (-1 : ℝ) ^ k * y0CritNum a) (hnb : (-1 : ℝ) ^ k * y0CritNum b < 0) :
    y0ExtremaPos k ∈ Ioo a b := by
  have hm := y0ExtremaPos_mem_Ioo k; have hanti := strictAntiOn_signed_y0CritNum_second_half k
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have h := hanti.antitoneOn ⟨hm.1.le, hm.2.le⟩ ha hle
    rw [y0CritNum_y0ExtremaPos k, mul_zero] at h; linarith
  · by_contra hle; push Not at hle
    have h := hanti.antitoneOn hb ⟨hm.1.le, hm.2.le⟩ hle
    rw [y0CritNum_y0ExtremaPos k, mul_zero] at h; linarith
private lemma y0InfsupumAbscissa_one_tight :
    y0InfsupumAbscissa 1 ∈ Ioo (279838 / 100000 : ℝ) (279839 / 100000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  rw [y0InfsupumAbscissa_of_pos (by omega)]
  refine y0ExtremaPos_mem_Ioo_of_sign (k := 0)
    (by simp; constructor <;> linarith) (by simp; constructor <;> linarith) ?_ ?_
  · simp only [pow_zero, one_mul, y0CritNum_def]
    rw [← Real.sin_pi_sub, ← neg_neg (Real.cos _), ← Real.cos_pi_sub, ← sub_eq_add_neg]
    exact crit_pos_of_lb (u0 := 343212 / 1000000) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num)
  · simp only [pow_zero, one_mul, y0CritNum_def]
    rw [← Real.sin_pi_sub, ← neg_neg (Real.cos _), ← Real.cos_pi_sub, ← sub_eq_add_neg]
    exact crit_neg_of_ub (u1 := 343203 / 1000000) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by norm_num)

/-- **Table 2 (`m = 1`, abscissa)**: `2.79838 < x_{0,1} < 2.79840`. -/
theorem y0InfsupumAbscissa_one_mem_Ioo :
    y0InfsupumAbscissa 1 ∈ Ioo (279838 / 100000 : ℝ) (279840 / 100000 : ℝ) :=
  ⟨y0InfsupumAbscissa_one_tight.1, lt_trans y0InfsupumAbscissa_one_tight.2 (by norm_num)⟩

/-- **Table 2 (`m = -1`, abscissa)**: `-2.79840 < x_{0,-1} < -2.79838`. -/
theorem y0InfsupumAbscissa_neg_one_mem_Ioo :
    y0InfsupumAbscissa (-1) ∈ Ioo (-279840 / 100000 : ℝ) (-279838 / 100000 : ℝ) := by
  have h := y0InfsupumAbscissa_one_mem_Ioo; rw [y0InfsupumAbscissa_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Table 2 (`m = 1`, ordinate)**: `0.33650 < y_0(x_{0,1}) < 0.33652`. -/
theorem realSphericalBesselY_zero_at_one_mem_Ioo :
    realSphericalBesselY 0 (y0InfsupumAbscissa 1) ∈
      Ioo (33650 / 100000 : ℝ) (33652 / 100000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6; have ht :=
    y0InfsupumAbscissa_one_tight
  rw [realSphericalBesselY_zero_eq_sin_of_y0CritNum_eq_zero
    (y0InfsupumAbscissa_pos_of_pos (by omega)).ne'
    (by rw [y0InfsupumAbscissa_of_pos (by omega)]; exact y0CritNum_y0ExtremaPos 0),
    ← Real.sin_pi_sub]
  exact sin_mem_Ioo_of_bounds (u0 := 343202 / 1000000) (u1 := 343213 / 1000000)
    (by norm_num) (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])
    (by norm_num) (by norm_num)

/-- **Table 2 (`m = -1`, ordinate)**: `-0.33652 < y_0(x_{0,-1}) < -0.33650`. -/
theorem realSphericalBesselY_zero_at_neg_one_mem_Ioo :
    realSphericalBesselY 0 (y0InfsupumAbscissa (-1)) ∈
      Ioo (-33652 / 100000 : ℝ) (-33650 / 100000 : ℝ) := by
  have h := realSphericalBesselY_zero_at_one_mem_Ioo
  rw [y0InfsupumAbscissa_neg, realSphericalBesselY_neg_of_even Even.zero]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private lemma y0InfsupumAbscissa_two_tight :
    y0InfsupumAbscissa 2 ∈ Ioo (6121245 / 1000000 : ℝ) (6121255 / 1000000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6
  have hrew : ∀ a : ℝ, -y0CritNum a =
      a * Real.sin (2 * Real.pi - a) - Real.cos (2 * Real.pi - a) := fun a ↦ by
    rw [y0CritNum_def, ← neg_neg (Real.sin a), ← Real.sin_two_pi_sub, ← Real.cos_two_pi_sub]; ring
  rw [y0InfsupumAbscissa_of_pos (by omega)]
  refine y0ExtremaPos_mem_Ioo_of_sign (k := 1)
    (by simp; constructor <;> linarith) (by simp; constructor <;> linarith) ?_ ?_
  · rw [pow_one, neg_one_mul, hrew]
    exact crit_pos_of_lb (u0 := 161939 / 1000000) (by norm_num) (by norm_num) (by linarith)
      (by linarith) (by norm_num)
  · rw [pow_one, neg_one_mul, hrew]
    exact crit_neg_of_ub (u1 := 161931 / 1000000) (by norm_num) (by linarith) (by norm_num)
      (by linarith) (by norm_num)

/-- **Table 2 (`m = 2`, abscissa)**: `6.12124 < x_{0,2} < 6.12126`. -/
theorem y0InfsupumAbscissa_two_mem_Ioo :
    y0InfsupumAbscissa 2 ∈ Ioo (612124 / 100000 : ℝ) (612126 / 100000 : ℝ) :=
  ⟨lt_trans (by norm_num) y0InfsupumAbscissa_two_tight.1,
   lt_trans y0InfsupumAbscissa_two_tight.2 (by norm_num)⟩

/-- **Table 2 (`m = -2`, abscissa)**: `-6.12126 < x_{0,-2} < -6.12124`. -/
theorem y0InfsupumAbscissa_neg_two_mem_Ioo :
    y0InfsupumAbscissa (-2) ∈ Ioo (-612126 / 100000 : ℝ) (-612124 / 100000 : ℝ) := by
  have h := y0InfsupumAbscissa_two_mem_Ioo; rw [y0InfsupumAbscissa_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Table 2 (`m = 2`, ordinate)**: `-0.16124 < y_0(x_{0,2}) < -0.16122`. -/
theorem realSphericalBesselY_zero_at_two_mem_Ioo :
    realSphericalBesselY 0 (y0InfsupumAbscissa 2) ∈
      Ioo (-16124 / 100000 : ℝ) (-16122 / 100000 : ℝ) := by
  have hpi_lo := Real.pi_gt_d6; have hpi_hi := Real.pi_lt_d6; have ht :=
    y0InfsupumAbscissa_two_tight
  rw [realSphericalBesselY_zero_eq_sin_of_y0CritNum_eq_zero
    (y0InfsupumAbscissa_pos_of_pos (by omega)).ne'
    (by rw [y0InfsupumAbscissa_of_pos (by omega)]; exact y0CritNum_y0ExtremaPos 1),
    ← neg_neg (Real.sin _), ← Real.sin_two_pi_sub]
  have hs := sin_mem_Ioo_of_bounds (u := 2 * Real.pi - y0InfsupumAbscissa 2)
    (u0 := 161929 / 1000000) (u1 := 161941 / 1000000) (l := 16122 / 100000) (r := 16124 / 100000)
    (by norm_num) (by norm_num) (by linarith [ht.2]) (by linarith [ht.1])
    (by norm_num) (by norm_num)
  exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **Table 2 (`m = -2`, ordinate)**: `0.16122 < y_0(x_{0,-2}) < 0.16124`. -/
theorem realSphericalBesselY_zero_at_neg_two_mem_Ioo :
    realSphericalBesselY 0 (y0InfsupumAbscissa (-2)) ∈
      Ioo (16122 / 100000 : ℝ) (16124 / 100000 : ℝ) := by
  have h := realSphericalBesselY_zero_at_two_mem_Ioo
  rw [y0InfsupumAbscissa_neg, realSphericalBesselY_neg_of_even Even.zero]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-! ### Canonical Proposition 1 branch partition for `y_0(x)` -/

/-- Canonical maximally monotonic branch intervals of `y_0(x)` on `ℝ \ {0}`: `b = 1` is
`(0, x_{0,1})`, `b = 0` is `[x_{0,-1}, 0)`, and otherwise `[x_{0,b-1}, x_{0,b})`. -/
def y0BranchInterval (b : ℤ) : Set ℝ :=
  if b = 1 then Ioo 0 (y0InfsupumAbscissa 1) else if b = 0 then Ico (y0InfsupumAbscissa (-1)) 0
  else Ico (y0InfsupumAbscissa (b - 1)) (y0InfsupumAbscissa b)

/-- Definitional unfolding of `y0BranchInterval`. -/
theorem y0BranchInterval_def (b : ℤ) :
    y0BranchInterval b = if b = 1 then Ioo 0 (y0InfsupumAbscissa 1)
      else if b = 0 then Ico (y0InfsupumAbscissa (-1)) 0
      else Ico (y0InfsupumAbscissa (b - 1)) (y0InfsupumAbscissa b) := by
  unfold y0BranchInterval; rfl

private lemma y0BranchInterval_of_ne {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    y0BranchInterval b = Ico (y0InfsupumAbscissa (b - 1)) (y0InfsupumAbscissa b) := by
  rw [y0BranchInterval_def]; split_ifs <;> first | rfl | contradiction
private lemma y0BranchInterval_subset_Ico (b : ℤ) :
    y0BranchInterval b ⊆ Ico (y0InfsupumAbscissa (b - 1)) (y0InfsupumAbscissa b) := by
  rw [y0BranchInterval_def]; split_ifs with h1 h0
  · subst h1; simp only [sub_self, y0InfsupumAbscissa_zero]; exact Ioo_subset_Ico_self
  · subst h0; simp only [zero_sub, y0InfsupumAbscissa_zero]; exact Subset.rfl
  · exact Subset.rfl

/-- The canonical branch intervals `y0BranchInterval b` (`b : ℤ`) are pairwise disjoint. -/
theorem pairwise_disjoint_y0BranchInterval :
    ∀ ⦃b₁ b₂ : ℤ⦄, b₁ ≠ b₂ → Disjoint (y0BranchInterval b₁) (y0BranchInterval b₂) := fun b₁ b₂ hne ↦
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    have h1 := y0BranchInterval_subset_Ico b₁ hx₁; have h2 := y0BranchInterval_subset_Ico b₂ hx₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [strictMono_y0InfsupumAbscissa.monotone (show b₁ ≤ b₂ - 1 by omega), h1.2, h2.1]
    · linarith [strictMono_y0InfsupumAbscissa.monotone (show b₂ ≤ b₁ - 1 by omega), h2.2, h1.1]

/-- The canonical branch intervals cover `ℝ \ {0}`. -/
theorem iUnion_y0BranchInterval : ({0}ᶜ : Set ℝ) ⊆ ⋃ b : ℤ, y0BranchInterval b := by
  intro x hx; have hx0 : x ≠ 0 := hx
  obtain ⟨M, hM⟩ := (tendsto_atBot.mp tendsto_y0InfsupumAbscissa_atBot x).exists
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp tendsto_y0InfsupumAbscissa_atTop (x + 1)).exists
  have hex : ∃ n : ℕ, x < y0InfsupumAbscissa (M + n) :=
    ⟨(max N M - M).toNat, lt_of_lt_of_le (by linarith)
      (strictMono_y0InfsupumAbscissa.monotone (by omega))⟩
  classical
  let n : ℕ := Nat.find hex
  have hn_spec : x < y0InfsupumAbscissa (M + n) := Nat.find_spec hex
  have hn_pos : 0 < n := by
    by_contra h0; rw [show n = 0 by omega, Nat.cast_zero, add_zero] at hn_spec; linarith
  have hprev : y0InfsupumAbscissa (M + (n : ℤ) - 1) ≤ x := by
    have hnot := Nat.find_min hex (show n - 1 < n by omega); push Not at hnot
    rwa [show M + ((n - 1 : ℕ) : ℤ) = M + (n : ℤ) - 1 by omega] at hnot
  refine mem_iUnion.mpr ⟨M + (n : ℤ), ?_⟩
  rw [y0BranchInterval_def]; split_ifs with h1 h0
  · rw [h1, sub_self, y0InfsupumAbscissa_zero] at hprev; rw [h1] at hn_spec
    exact ⟨lt_of_le_of_ne hprev hx0.symm, hn_spec⟩
  · rw [h0, zero_sub] at hprev; rw [h0, y0InfsupumAbscissa_zero] at hn_spec; exact ⟨hprev, hn_spec⟩
  · exact ⟨hprev, hn_spec⟩

private lemma continuousOn_y0_of_zero_not_mem {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    ContinuousOn (realSphericalBesselY 0) s := fun _ ht ↦
  (hasDerivAt_realSphericalBesselY 0 fun h ↦ hs (h ▸ ht)).continuousAt.continuousWithinAt
private lemma continuousOn_y0_Icc_of_ne {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ContinuousOn (realSphericalBesselY 0)
      (Icc (y0InfsupumAbscissa (b - 1)) (y0InfsupumAbscissa b)) :=
  continuousOn_y0_of_zero_not_mem fun h0 ↦ by
    by_cases hb2 : 2 ≤ b
    · linarith [y0InfsupumAbscissa_pos_of_pos (m := b - 1) (by omega), h0.1]
    · linarith [y0InfsupumAbscissa_neg_of_neg (m := b) (by omega), h0.2]
private lemma strictMonoOn_or_anti_y0_pos_Icc (k : ℕ) :
    StrictMonoOn (realSphericalBesselY 0) (Icc (y0ExtremaPos k) (y0ExtremaPos (k + 1))) ∨
      StrictAntiOn (realSphericalBesselY 0) (Icc (y0ExtremaPos k) (y0ExtremaPos (k + 1))) := by
  have hcont := continuousOn_y0_of_zero_not_mem (s := Icc (y0ExtremaPos k) (y0ExtremaPos (k + 1)))
    fun hz ↦ by linarith [y0ExtremaPos_pos k, hz.1]
  rcases Nat.even_or_odd (k + 1) with he | ho
  · refine Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont fun t ht ↦ ?_)
    rw [interior_Icc] at ht; have ht0 : t ≠ 0 := ((y0ExtremaPos_pos k).trans ht.1).ne'
    have hpos := signed_y0CritNum_pos_on_Ioo k ht; rw [he.neg_one_pow, one_mul] at hpos
    rw [deriv_realSphericalBesselY_zero ht0, ← y0CritNum_def]
    exact div_pos hpos (sq_pos_of_ne_zero ht0)
  · refine Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun t ht ↦ ?_)
    rw [interior_Icc] at ht; have ht0 : t ≠ 0 := ((y0ExtremaPos_pos k).trans ht.1).ne'
    have hpos := signed_y0CritNum_pos_on_Ioo k ht; rw [ho.neg_one_pow, neg_one_mul] at hpos
    rw [deriv_realSphericalBesselY_zero ht0, ← y0CritNum_def]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero ht0)
private lemma strictMonoOn_y0_neg_reflect {s t : Set ℝ}
    (h : StrictMonoOn (realSphericalBesselY 0) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictMonoOn (realSphericalBesselY 0) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_even Even.zero] at hlt; linarith
private lemma strictAntiOn_y0_neg_reflect {s t : Set ℝ}
    (h : StrictAntiOn (realSphericalBesselY 0) s) (hst : ∀ x ∈ t, -x ∈ s) :
    StrictAntiOn (realSphericalBesselY 0) t := fun x hx y hy hxy ↦ by
  have hlt := h (hst y hy) (hst x hx) (neg_lt_neg hxy)
  simp only [realSphericalBesselY_neg_of_even Even.zero] at hlt; linarith

/-- Every canonical branch interval `y0BranchInterval b` is strictly increasing or decreasing. -/
theorem strictMonoOn_or_strictAntiOn_y0BranchInterval (b : ℤ) :
    StrictMonoOn (realSphericalBesselY 0) (y0BranchInterval b) ∨
      StrictAntiOn (realSphericalBesselY 0) (y0BranchInterval b) := by
  by_cases h1 : b = 1
  · subst h1; left; simp only [y0BranchInterval_def, ↓reduceIte, y0InfsupumAbscissa_one]
    exact strictMonoOn_realSphericalBesselY_zero_Ioo
  · by_cases h0 : b = 0
    · subst h0; left; simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte]
      refine strictMonoOn_y0_neg_reflect (s := Ioc 0 (y0InfsupumAbscissa 1))
        (by rw [y0InfsupumAbscissa_one]
            refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
              (continuousOn_y0_of_zero_not_mem fun hz ↦ lt_irrefl (0 : ℝ) hz.1) fun t ht ↦ ?_
            rw [interior_Ioc, dottieExtrema1_def] at ht
            exact (Classical.choose_spec exists_dottieExtrema1).2.2 t ht)
        fun x hx ↦ by rw [y0InfsupumAbscissa_neg] at hx; exact ⟨neg_pos.mpr hx.2,
          by linarith [hx.1]⟩
    · rw [y0BranchInterval_of_ne h0 h1]
      by_cases hb2 : 2 ≤ b
      · let k : ℕ := (b - 2).toNat
        rw [show y0InfsupumAbscissa (b - 1) = y0ExtremaPos k by
            rw [y0InfsupumAbscissa_of_pos (by omega)]; congr 1; omega,
          show y0InfsupumAbscissa b = y0ExtremaPos (k + 1) by
            rw [y0InfsupumAbscissa_of_pos (by omega)]; congr 1; omega]
        exact (strictMonoOn_or_anti_y0_pos_Icc k).imp (·.mono Ico_subset_Icc_self)
          (·.mono Ico_subset_Icc_self)
      · let k : ℕ := (-b - 1).toNat
        rw [show y0InfsupumAbscissa (b - 1) = -y0ExtremaPos (k + 1) by
            rw [y0InfsupumAbscissa_of_neg (by omega)]; congr 2; omega,
          show y0InfsupumAbscissa b = -y0ExtremaPos k by
            rw [y0InfsupumAbscissa_of_neg (by omega)]; congr 2; omega]
        have hneg : ∀ x ∈ Ico (-y0ExtremaPos (k + 1)) (-y0ExtremaPos k),
            -x ∈ Icc (y0ExtremaPos k) (y0ExtremaPos (k + 1)) :=
          fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
        exact (strictMonoOn_or_anti_y0_pos_Icc k).imp
          (strictMonoOn_y0_neg_reflect · hneg) (strictAntiOn_y0_neg_reflect · hneg)

/-- `y_0(x)` is injective on every canonical branch interval `y0BranchInterval b`. -/
theorem injOn_y0BranchInterval (b : ℤ) :
    Set.InjOn (realSphericalBesselY 0) (y0BranchInterval b) :=
  (strictMonoOn_or_strictAntiOn_y0BranchInterval b).elim StrictMonoOn.injOn StrictAntiOn.injOn

/-- Exact image characterization on any strictly increasing finite non-pole branch (`b ≠ 0, 1`),
via `mem_Ico_image_of_strictMonoOn`. -/
theorem mem_image_y0BranchInterval_of_strictMonoOn {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hmono : StrictMonoOn (realSphericalBesselY 0) (y0BranchInterval b)) (c₀ : ℝ) :
    c₀ ∈ realSphericalBesselY 0 '' y0BranchInterval b ↔
      c₀ ∈ Ico (realSphericalBesselY 0 (y0InfsupumAbscissa (b - 1)))
        (realSphericalBesselY 0 (y0InfsupumAbscissa b)) := by
  rw [y0BranchInterval_of_ne hb0 hb1] at hmono ⊢
  exact mem_Ico_image_of_strictMonoOn
    (strictMono_y0InfsupumAbscissa (by omega)).le (continuousOn_y0_Icc_of_ne hb0 hb1) hmono

/-- Exact image characterization on any strictly decreasing finite non-pole branch (`b ≠ 0, 1`),
via `mem_Ioc_image_of_strictAntiOn`. -/
theorem mem_image_y0BranchInterval_of_strictAntiOn {b : ℤ} (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    (hanti : StrictAntiOn (realSphericalBesselY 0) (y0BranchInterval b)) (c₀ : ℝ) :
    c₀ ∈ realSphericalBesselY 0 '' y0BranchInterval b ↔
      c₀ ∈ Ioc (realSphericalBesselY 0 (y0InfsupumAbscissa b))
        (realSphericalBesselY 0 (y0InfsupumAbscissa (b - 1))) := by
  rw [y0BranchInterval_of_ne hb0 hb1] at hanti ⊢
  exact mem_Ioc_image_of_strictAntiOn
    (strictMono_y0InfsupumAbscissa (by omega)).le (continuousOn_y0_Icc_of_ne hb0 hb1) hanti

/-- Exact image characterization on the positive pole-adjacent branch `b = 1` of `y_0(x)`:
`y_0 '' (0, x_{0,1}) = (-∞, y_0(x_{0,1}))`. -/
theorem image_y0BranchInterval_one :
    realSphericalBesselY 0 '' y0BranchInterval 1 =
      Iio (realSphericalBesselY 0 (y0InfsupumAbscissa 1)) := by
  have hx1_pos : 0 < y0InfsupumAbscissa 1 := y0InfsupumAbscissa_pos_of_pos (by omega)
  have hmono_Ioc : StrictMonoOn (realSphericalBesselY 0) (Ioc 0 (y0InfsupumAbscissa 1)) := by
    rw [y0InfsupumAbscissa_one]
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (continuousOn_y0_of_zero_not_mem fun hz ↦ lt_irrefl (0 : ℝ) hz.1) fun t ht ↦ ?_
    rw [interior_Ioc, dottieExtrema1_def] at ht
    exact (Classical.choose_spec exists_dottieExtrema1).2.2 t ht
  ext c₀; simp only [y0BranchInterval_def, ↓reduceIte, mem_image, mem_Ioo, mem_Iio]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hmono_Ioc ⟨hx.1, hx.2.le⟩ ⟨hx1_pos, le_rfl⟩ hx.2
  · obtain ⟨a, ha_lt, ha_mem⟩ := ((tendsto_realSphericalBesselY_nhdsGT_zero 0).eventually
      (eventually_lt_atBot c₀) |>.and (Ioo_mem_nhdsGT hx1_pos)).exists
    have hcont : ContinuousOn (realSphericalBesselY 0) (Icc a (y0InfsupumAbscissa 1)) :=
      continuousOn_y0_of_zero_not_mem fun hz ↦ by linarith [ha_mem.1, hz.1]
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc ha_mem.2.le hcont ⟨ha_lt.le, hc₀.le⟩
    exact ⟨x, ⟨lt_of_lt_of_le ha_mem.1 hx.1,
      lt_of_le_of_ne hx.2 fun h ↦ by subst h; linarith⟩, hxeq⟩

/-- Exact image characterization on the negative pole-adjacent branch `b = 0` of `y_0(x)`:
`y_0 '' [x_{0,-1}, 0) = [y_0(x_{0,-1}), +∞)`. -/
theorem image_y0BranchInterval_zero :
    realSphericalBesselY 0 '' y0BranchInterval 0 =
      Ici (realSphericalBesselY 0 (y0InfsupumAbscissa (-1))) := by
  have hxm1_neg : y0InfsupumAbscissa (-1) < 0 := y0InfsupumAbscissa_neg_of_neg (by omega)
  have hmono : StrictMonoOn (realSphericalBesselY 0) (y0BranchInterval 0) :=
    (strictMonoOn_or_strictAntiOn_y0BranchInterval 0).resolve_right fun hanti ↦ by
      have hx_left : y0InfsupumAbscissa (-1) ∈ y0BranchInterval 0 := by
        simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]
        exact ⟨le_rfl, hxm1_neg⟩
      obtain ⟨b, hb_gt, hb_mem⟩ := (tendsto_atTop.mp tendsto_realSphericalBesselY_zero_nhdsLT_zero
        (realSphericalBesselY 0 (y0InfsupumAbscissa (-1)) + 1) |>.and
        (Ioo_mem_nhdsLT hxm1_neg)).exists
      have hb_in : b ∈ y0BranchInterval 0 := by
        simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]
        exact ⟨hb_mem.1.le, hb_mem.2⟩
      have h2 := hanti hx_left hb_in hb_mem.1
      linarith
  ext c₀; simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte, mem_image, mem_Ico, mem_Ici]
  refine ⟨?_, fun hc₀ ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    have hx_in : x ∈ y0BranchInterval 0 := by
      simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]; exact hx
    have h0_in : y0InfsupumAbscissa (-1) ∈ y0BranchInterval 0 := by
      simp only [y0BranchInterval_def, zero_ne_one, ↓reduceIte, mem_Ico]
      exact ⟨le_rfl, hxm1_neg⟩
    exact hmono.monotoneOn h0_in hx_in hx.1
  · obtain ⟨b, hb_gt, hb_mem⟩ := (tendsto_atTop.mp tendsto_realSphericalBesselY_zero_nhdsLT_zero
      (c₀ + 1) |>.and (Ioo_mem_nhdsLT hxm1_neg)).exists
    have hcont : ContinuousOn (realSphericalBesselY 0) (Icc (y0InfsupumAbscissa (-1)) b) :=
      continuousOn_y0_of_zero_not_mem fun hz ↦ by linarith [hb_mem.2, hz.2]
    obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hb_mem.1.le hcont ⟨hc₀, by linarith⟩
    exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hb_mem.2⟩, hxeq⟩

/-- **Proposition 1 (Canonical `y_0` Branch Instantiation)**: for `x ≠ 0`, the `n = 0` strict
Laurent `cos`–`sin` equation holds iff `x = branchInverse (y_0) (y0BranchInterval b) c₀` for some
canonical branch `b : ℤ` with `c₀ ∈ y_0 '' y0BranchInterval b`. -/
theorem prop1_y0_canonical_solutions {x c₀ : ℝ} (hx : x ≠ 0) :
    evalLaurentReal (yLaurentCosPoly 0) x * Real.cos x +
      evalLaurentReal (yLaurentSinPoly 0) x * Real.sin x = c₀ ↔
    ∃ b : ℤ, c₀ ∈ realSphericalBesselY 0 '' y0BranchInterval b ∧
      x = branchInverse (realSphericalBesselY 0) (y0BranchInterval b) c₀ :=
  laurent_cos_sin_eq_iff_exists_branch 0 iUnion_y0BranchInterval injOn_y0BranchInterval hx

/-- **Proposition 1 (Canonical `y_0` Branch Uniqueness)**: any solution represented via
`branchInverse` on the canonical `y_0` branch partition arises from a unique branch index `b`. -/
theorem prop1_y0_unique_branch {b₁ b₂ : ℤ} {c₀ : ℝ}
    (hc₁ : c₀ ∈ realSphericalBesselY 0 '' y0BranchInterval b₁)
    (hc₂ : c₀ ∈ realSphericalBesselY 0 '' y0BranchInterval b₂)
    (heq : branchInverse (realSphericalBesselY 0) (y0BranchInterval b₁) c₀ =
      branchInverse (realSphericalBesselY 0) (y0BranchInterval b₂) c₀) :
    b₁ = b₂ :=
  prop1_unique_branch_of_pairwise_disjoint 0 pairwise_disjoint_y0BranchInterval hc₁ hc₂ heq

end Papers.arxiv_2207_00707
