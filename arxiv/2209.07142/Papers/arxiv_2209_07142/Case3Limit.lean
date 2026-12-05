module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.HopfLaxLimits
public import Papers.arxiv_2209_07142.CurvesCase34
public import Papers.arxiv_2209_07142.DistributionBridge

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`) Vanishing-Viscosity Limits

This module establishes the Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`) vanishing-viscosity
limits as `ε → 0⁺` for Abhishek Das's paper `arXiv:2209.07142v1` under standard Lean axioms across
all five spatial regions and all three subcases `c < x*`, `c = x*`, and `c > x*`.

## Main declarations

* `Papers.arxiv_2209_07142.case3_limit_region1`–`Papers.arxiv_2209_07142.case3_limit_region5`:
  five-region pointwise vanishing-viscosity limits of `(viscousVelocity, viscousPotentialR)`.
* `Papers.arxiv_2209_07142.case3_tendsto_velocity_ae`,
  `Papers.arxiv_2209_07142.case3_tendsto_potentialR_ae`: global Lebesgue a.e. limits at every
  `t > 0`.
* `Papers.arxiv_2209_07142.case3_tendsto_twoDeltaDensityPairing`,
  `Papers.arxiv_2209_07142.case3_tendsto_twoDeltaDensityDist`: spacetime distributional density
  limits.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v1`):
  Case 3 curves and theorem statement (lines 454–559) and five-region limit proof (lines
  1673–2004).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Square-Root Equivalences and Curve-Ordering Helpers -/

section Helpers

private lemma sq_lt_iff_lt_add_sqrt {a x y : ℝ} (hax : a < x) :
    (x - a) ^ 2 < y ↔ x < a + Real.sqrt y := by
  rw [← Real.lt_sqrt (sub_pos.mpr hax).le]; constructor <;> intro h <;> linarith

private lemma lt_sq_iff_add_sqrt_lt {a x y : ℝ} (hy : 0 ≤ y) (hax : a < x) :
    y < (x - a) ^ 2 ↔ a + Real.sqrt y < x := by
  conv_lhs => rw [← Real.sq_sqrt hy]
  rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg y), abs_of_pos (sub_pos.mpr hax)]
  constructor <;> intro h <;> linarith

private lemma lt_sq_sub_iff_lt_sub_sqrt {b x y : ℝ} (hy : 0 ≤ y) (hxb : x < b) :
    y < (b - x) ^ 2 ↔ x < b - Real.sqrt y := by
  conv_lhs => rw [← Real.sq_sqrt hy]
  rw [sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg y), abs_of_pos (sub_pos.mpr hxb)]
  constructor <;> intro h <;> linarith

private lemma sq_sub_lt_iff_sub_sqrt_lt {b x y : ℝ} (hxb : x < b) :
    (b - x) ^ 2 < y ↔ b - Real.sqrt y < x := by
  rw [← Real.lt_sqrt (sub_pos.mpr hxb).le]; constructor <;> intro h <;> linarith

private lemma pb_sub_pa_eq {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a) (hub : u_b < 0) :
    (b - Real.sqrt (-2 * u_b * t)) - (a + Real.sqrt (2 * u_a * t)) =
      Real.sqrt 2 * (Real.sqrt u_a + Real.sqrt (-u_b)) *
        (Real.sqrt (case34TStar a b u_a u_b) - Real.sqrt t) := by
  set D := Real.sqrt u_a + Real.sqrt (-u_b)
  have hD : 0 < D := add_pos (Real.sqrt_pos.mpr hua) (Real.sqrt_pos.mpr (neg_pos.mpr hub))
  have hpa_mul : Real.sqrt (2 * u_a * t) = Real.sqrt 2 * Real.sqrt u_a * Real.sqrt t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
  have hpb_mul : Real.sqrt (-2 * u_b * t) = Real.sqrt 2 * Real.sqrt (-u_b) * Real.sqrt t := by
    rw [show -2 * u_b * t = 2 * (-u_b) * t by ring,
      Real.sqrt_mul (mul_nonneg zero_le_two (neg_pos.mpr hub).le), Real.sqrt_mul zero_le_two]
  have htstar_sqrt : Real.sqrt (case34TStar a b u_a u_b) = (b - a) / (Real.sqrt 2 * D) := by
    rw [case34TStar_def,
      show (b - a) ^ 2 / (2 * D ^ 2) = ((b - a) / (Real.sqrt 2 * D)) ^ 2 by
        rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two],
      Real.sqrt_sq (div_nonneg (sub_pos.mpr hab).le (mul_nonneg (Real.sqrt_nonneg _) hD.le))]
  have hD_eq : Real.sqrt u_a + Real.sqrt (-u_b) = D := rfl
  rw [hpa_mul, hpb_mul, htstar_sqrt]
  field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hD.ne']; nlinarith [hD_eq]

private lemma pa_le_pb_of_le_tStar {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : u_b < 0) (ht : t ≤ case34TStar a b u_a u_b) :
    a + Real.sqrt (2 * u_a * t) ≤ b - Real.sqrt (-2 * u_b * t) := by
  have hD := add_pos (Real.sqrt_pos.mpr hua) (Real.sqrt_pos.mpr (neg_pos.mpr hub))
  have := mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hD.le)
    (sub_nonneg.mpr (Real.sqrt_le_sqrt ht))
  linarith [pb_sub_pa_eq (t := t) hab hua hub]

private lemma pb_lt_pa_of_tStar_lt {a b u_a u_b t : ℝ} (hab : a < b) (hua : 0 < u_a)
    (hub : u_b < 0) (ht : case34TStar a b u_a u_b < t) :
    b - Real.sqrt (-2 * u_b * t) < a + Real.sqrt (2 * u_a * t) := by
  have hD := add_pos (Real.sqrt_pos.mpr hua) (Real.sqrt_pos.mpr (neg_pos.mpr hub))
  have := mul_neg_of_pos_of_neg (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hD)
    (sub_neg.mpr (Real.sqrt_lt_sqrt (by rw [case34TStar_def]; positivity) ht))
  linarith [pb_sub_pa_eq (t := t) hab hua hub]

private lemma pb_lt_line_and_line_lt_pa_of_mem_Ioo {a b u_a u_b t : ℝ}
    (hab : a < b) (hua : 0 < u_a) (hub : u_b < 0) (ht : case34TStar a b u_a u_b < t)
    (hla : a < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t)
    (hlb : (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < b) :
    b - Real.sqrt (-2 * u_b * t) < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t ∧
      (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < a + Real.sqrt (2 * u_a * t) := by
  set l := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
  have ht_pos : 0 < t := lt_of_le_of_lt (by rw [case34TStar_def]; positivity) ht
  have hpb_pa := pb_lt_pa_of_tStar_lt hab hua hub ht
  have hLR_eq : expLeft a l t = expRight b u_a u_b l t := le_antisymm
    (not_lt.mp fun h ↦ lt_irrefl l ((expRight_lt_expLeft_of_Ioo hla hlb ht_pos).mp h))
    (not_lt.mp fun h ↦ lt_irrefl l ((expLeft_lt_expRight_of_Ioo hla hlb ht_pos).mp h))
  refine ⟨by_contra fun hle ↦ ?_, by_contra fun hle ↦ ?_⟩
  · have hLM := (expLeft_lt_expMid_of_Ioo hla hlb ht_pos).mpr
      ((sq_lt_iff_lt_add_sqrt hla).mpr (lt_of_le_of_lt (not_lt.mp hle) hpb_pa))
    have hMR : expMid a b u_a l t ≤ expRight b u_a u_b l t := by
      rw [← not_lt, expRight_lt_expMid_of_Ioo hla hlb ht_pos, sq_sub_lt_iff_sub_sqrt_lt hlb]
      exact hle
    exact absurd (hLM.trans_le hMR) (by rw [hLR_eq]; exact lt_irrefl _)
  · have hRM : expRight b u_a u_b l t < expMid a b u_a l t :=
      (expRight_lt_expMid_of_Ioo hla hlb ht_pos).mpr
        ((sq_sub_lt_iff_sub_sqrt_lt hlb).mpr (lt_of_lt_of_le hpb_pa (not_lt.mp hle)))
    have hML : expMid a b u_a l t ≤ expLeft a l t := by
      rw [← not_lt, expLeft_lt_expMid_of_Ioo hla hlb ht_pos, sq_lt_iff_lt_add_sqrt hla]
      exact hle
    exact absurd (hRM.trans_le hML) (by rw [hLR_eq]; exact lt_irrefl _)

private lemma third_branch_iff {pa pb l x : ℝ} (hpa : x ≠ pa) (hpb : x ≠ pb) (hl : x ≠ l) :
    (¬ (pa < x ∧ x < pb) ∧ ¬ (max pa pb < x ∨ (max pb l < x ∧ x < pa))) ↔
      (x < min pa pb ∨ (pb < x ∧ x < min pa l)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hpb with hxpb | hpbx
    · exact Or.inl (lt_min ((lt_or_gt_of_ne hpa).resolve_right fun h ↦ h1 ⟨h, hxpb⟩) hxpb)
    · have hxpa := (lt_or_gt_of_ne hpa).resolve_right fun h ↦ h2 (Or.inl (max_lt h hpbx))
      exact Or.inr ⟨hpbx, lt_min hxpa
        ((lt_or_gt_of_ne hl).resolve_right fun h ↦ h2 (Or.inr ⟨max_lt hpbx h, hxpa⟩))⟩
  · rintro (h | ⟨_, h⟩) <;> refine ⟨fun hc ↦ (h.trans_le (min_le_left _ _)).asymm hc.1,
      fun hc ↦ hc.elim (fun hc ↦ (h.trans_le (min_le_left _ _)).asymm
        ((le_max_left _ _).trans_lt hc)) (fun hc ↦ (h.trans_le (min_le_right _ _)).asymm ?_)⟩
    · exact (le_max_left _ _).trans_lt hc.1
    · exact (le_max_right _ _).trans_lt hc.1

private lemma tendsto_viscous_Ioo {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hax : a < x) (hxc : x ≠ c) (hxb : x < b) (ht : 0 < t)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hl : x ≠ (a + b) / 2 + ((u_a + u_b) / (b - a)) * t) :
    let qa := a + Real.sqrt (2 * u_a * t); let qb := b - Real.sqrt (-2 * u_b * t)
    let m := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if qa < x ∧ x < qb then 0
          else if max qa qb < x ∨ (max qb m < x ∧ x < qa) then (x - b) / t else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if qa < x ∧ x < qb then (if x < c then 0 else ρ_c)
          else if max qa qb < x ∨ (max qb m < x ∧ x < qa) then ρ_c else 0)) := by
  intro pa pb l
  have hxa := hax.ne'; have hxb_ne := hxb.ne; have hxd := (hxb.trans hbd).ne
  have hnot_a := not_lt.mpr hax.le
  by_cases h1 : pa < x ∧ x < pb
  · have h10 := (expMid_lt_expLeft_of_Ioo hax hxb ht).mpr
      ((lt_sq_iff_add_sqrt_lt (by positivity : 0 ≤ 2 * u_a * t) hax).mpr h1.1)
    have h12 : expMid a b u_a x t < expRight b u_a u_b x t :=
      (expMid_lt_expRight_of_Ioo hax hxb ht).mpr
        ((lt_sq_sub_iff_lt_sub_sqrt (by nlinarith : 0 ≤ -2 * u_b * t) hxb).mpr h1.2)
    simpa only [h1, hnot_a, hxb, and_self, ↓reduceIte] using tendsto_viscous_of_expMid_lt
      (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht hxa hxc hxb_ne hxd h10 h12
  · by_cases h2 : max pa pb < x ∨ (max pb l < x ∧ x < pa)
    · have hpbx := h2.elim (fun h ↦ (le_max_right _ _).trans_lt h)
        (fun h ↦ (le_max_left _ _).trans_lt h.1)
      have h21 : expRight b u_a u_b x t < expMid a b u_a x t :=
        (expRight_lt_expMid_of_Ioo hax hxb ht).mpr ((sq_sub_lt_iff_sub_sqrt_lt hxb).mpr hpbx)
      have h20 : expRight b u_a u_b x t < expLeft a x t := h2.elim
        (fun h ↦ h21.trans ((expMid_lt_expLeft_of_Ioo hax hxb ht).mpr
          ((lt_sq_iff_add_sqrt_lt (by positivity : 0 ≤ 2 * u_a * t) hax).mpr
            ((le_max_left _ _).trans_lt h))))
        (fun h ↦ (expRight_lt_expLeft_of_Ioo hax hxb ht).mpr ((le_max_right _ _).trans_lt h.1))
      simpa only [h1, h2, hxb, hxb.trans hbd, ↓reduceIte] using tendsto_viscous_of_expRight_lt
        (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht hxa hxc hxb_ne hxd h20 h21
    · have h3 := (third_branch_iff hpa hpb hl).mp ⟨h1, h2⟩
      have hxpa := h3.elim (fun h ↦ h.trans_le (min_le_left _ _))
        (fun h ↦ h.2.trans_le (min_le_left _ _))
      have h01 := (expLeft_lt_expMid_of_Ioo hax hxb ht).mpr ((sq_lt_iff_lt_add_sqrt hax).mpr hxpa)
      have h02 : expLeft a x t < expRight b u_a u_b x t := h3.elim
        (fun h ↦ h01.trans ((expMid_lt_expRight_of_Ioo hax hxb ht).mpr
          ((lt_sq_sub_iff_lt_sub_sqrt (by nlinarith : 0 ≤ -2 * u_b * t) hxb).mpr
            (h.trans_le (min_le_right _ _)))))
        (fun h ↦ (expLeft_lt_expRight_of_Ioo hax hxb ht).mpr (h.2.trans_le (min_le_right _ _)))
      simpa only [h1, h2, hnot_a, ↓reduceIte] using tendsto_viscous_of_expLeft_lt
        (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd ht hxa hxc hxb_ne hxd h01 h02

end Helpers

/-! ### 2. Five-Region Pointwise Vanishing-Viscosity Limits -/

section FiveRegions

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`), Region 1 (`x < a`): `(0, 0)` limit. -/
theorem case3_limit_region1 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hsum : 0 < u_a + u_b) (hxa : x < a) (ht : 0 < t) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 0) := by
  have hab := hac.trans hcb
  have h01 : expLeft a x t < expMid a b u_a x t := by
    rw [expLeft_lt_expMid_of_lt hxa ht]
    exact (by nlinarith : -2 * u_a * t < 0).trans (sq_pos_of_pos (sub_pos.mpr hxa))
  have h02 : expLeft a x t < expRight b u_a u_b x t := by
    rw [expLeft_lt_expRight_of_lt hab hxa ht]
    exact (by nlinarith : -2 * (u_a + u_b) * t < 0).trans
      (sq_pos_of_pos (sub_pos.mpr (hxa.trans hab)))
  simpa only [hxa, ↓reduceIte] using tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd ht hxa.ne (hxa.trans hac).ne (hxa.trans hab).ne (hxa.trans (hab.trans hbd)).ne
    h01 h02

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`), Region 2 (`a < x < c`):
three-branch limit off `p_a(t)`, `p_b(t)`, `l(t)`. -/
theorem case3_limit_region2 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hax : a < x) (hxc : x < c) (ht : 0 < t)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hl : x ≠ (a + b) / 2 + ((u_a + u_b) / (b - a)) * t) :
    let pa := a + Real.sqrt (2 * u_a * t)
    let pb := b - Real.sqrt (-2 * u_b * t)
    let l := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if pa < x ∧ x < pb then 0
          else if max pa pb < x ∨ (max pb l < x ∧ x < pa) then (x - b) / t
          else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if pa < x ∧ x < pb then 0
          else if max pa pb < x ∨ (max pb l < x ∧ x < pa) then ρ_c else 0)) := by
  simpa only [hxc, ↓reduceIte] using tendsto_viscous_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub hax hxc.ne (hxc.trans hcb) ht hpa hpb hl

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`), Region 3 (`c < x < b`):
three-branch limit off `p_a(t)`, `p_b(t)`, `l(t)`. -/
theorem case3_limit_region3 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hcx : c < x) (hxb : x < b) (ht : 0 < t)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t))
    (hl : x ≠ (a + b) / 2 + ((u_a + u_b) / (b - a)) * t) :
    let pa := a + Real.sqrt (2 * u_a * t)
    let pb := b - Real.sqrt (-2 * u_b * t)
    let l := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if pa < x ∧ x < pb then 0
          else if max pa pb < x ∨ (max pb l < x ∧ x < pa) then (x - b) / t
          else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if pa < x ∧ x < pb then ρ_c
          else if max pa pb < x ∨ (max pb l < x ∧ x < pa) then ρ_c else 0)) := by
  simpa only [not_lt.mpr hcx.le, ↓reduceIte] using tendsto_viscous_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hua hub (hac.trans hcx) hcx.ne' hxb ht hpa hpb hl

private lemma tendsto_viscous_region45 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hub : u_b < 0) (hsum : 0 < u_a + u_b) (hbx : b < x) (hxd : x ≠ d) (ht : 0 < t)
    (hq : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t)) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then 0 else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then
          (if x < d then ρ_c else ρ_c + ρ_d) else 0)) := by
  have hab := hac.trans hcb; have hax := hab.trans hbx
  have hRM : expRight b u_a u_b x t < expMid a b u_a x t := by
    rw [expRight_lt_expMid_of_gt hab hbx ht]
    exact (by nlinarith : 2 * u_b * t < 0).trans (sq_pos_of_pos (sub_pos.mpr hbx))
  rcases lt_or_gt_of_ne hq with hxq | hqx
  · have h02 := (expLeft_lt_expRight_of_gt hab hbx ht).mpr ((sq_lt_iff_lt_add_sqrt hax).mpr hxq)
    simpa only [not_lt.mpr hxq.le, not_lt.mpr hax.le, ↓reduceIte] using
      tendsto_viscous_of_expLeft_lt (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd ht hax.ne' (hcb.trans hbx).ne' hbx.ne' hxd (h02.trans hRM) h02
  · have h20 := (expRight_lt_expLeft_of_gt hab hbx ht).mpr
      ((lt_sq_iff_add_sqrt_lt (by positivity : 0 ≤ 2 * (u_a + u_b) * t) hax).mpr hqx)
    simpa only [hqx, not_lt.mpr hbx.le, ↓reduceIte] using
      tendsto_viscous_of_expRight_lt (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd ht hax.ne' (hcb.trans hbx).ne' hbx.ne' hxd h20 hRM

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`), Region 4 (`b < x < d`):
`(0, ρ_c)` for `a + √(2 (u_a + u_b) t) < x` and `((x - a) / t, 0)` below. -/
theorem case3_limit_region4 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hub : u_b < 0) (hsum : 0 < u_a + u_b) (hbx : b < x) (hxd : x < d) (ht : 0 < t)
    (hq : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t)) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then 0 else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then ρ_c else 0)) := by
  simpa only [hxd, ↓reduceIte] using tendsto_viscous_region45 (ρ_c := ρ_c) (ρ_d := ρ_d)
    hac hcb hbd hub hsum hbx hxd.ne ht hq

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`), Region 5 (`d < x`):
`(0, ρ_c + ρ_d)` for `a + √(2 (u_a + u_b) t) < x` and `((x - a) / t, 0)` below. -/
theorem case3_limit_region5 {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hub : u_b < 0) (hsum : 0 < u_a + u_b) (hdx : d < x) (ht : 0 < t)
    (hq : x ≠ a + Real.sqrt (2 * (u_a + u_b) * t)) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then 0 else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if a + Real.sqrt (2 * (u_a + u_b) * t) < x then ρ_c + ρ_d else 0)) := by
  simpa only [not_lt.mpr hdx.le, ↓reduceIte] using tendsto_viscous_region45 (ρ_c := ρ_c)
    (ρ_d := ρ_d) hac hcb hbd hub hsum (hbd.trans hdx) hdx.ne' ht hq

end FiveRegions

/-! ### 3. Global Almost-Everywhere Velocity and Potential Limits -/

section GlobalAE

private lemma case3_a_lt_line {a b u_a u_b t : ℝ} (hab : a < b) (hsum : 0 < u_a + u_b)
    (ht : 0 < t) : a < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t := by
  have := mul_pos (div_pos hsum (sub_pos.mpr hab)) ht; linarith

private lemma case3_line_sub_b {a b u_a u_b t : ℝ} (hab : a < b) (hsum : 0 < u_a + u_b) :
    (a + b) / 2 + ((u_a + u_b) / (b - a)) * t - b =
      ((u_a + u_b) / (b - a)) * (t - case3Ta2 a b u_a u_b) := by
  rw [case3Ta2_def]; field_simp [(sub_pos.mpr hab).ne', hsum.ne']; ring

private lemma case3_line_le_b {a b u_a u_b t : ℝ} (hab : a < b) (hsum : 0 < u_a + u_b)
    (ht : t ≤ case3Ta2 a b u_a u_b) : (a + b) / 2 + ((u_a + u_b) / (b - a)) * t ≤ b := by
  have := mul_nonpos_of_nonneg_of_nonpos (div_pos hsum (sub_pos.mpr hab)).le (sub_nonpos.mpr ht)
  linarith [case3_line_sub_b (t := t) hab hsum]

private lemma case3_q_le_b_of_le_ta2 {a b u_a u_b t : ℝ} (hab : a < b) (hsum : 0 < u_a + u_b)
    (ht : t ≤ case3Ta2 a b u_a u_b) : a + Real.sqrt (2 * (u_a + u_b) * t) ≤ b := by
  rw [case3Ta2_def] at ht
  have hle : 2 * (u_a + u_b) * t ≤ (b - a) ^ 2 := by
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp ht]
  linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hab).le, hle⟩]

private lemma case3_b_lt_q_of_ta2_lt {a b u_a u_b t : ℝ} (hsum : 0 < u_a + u_b)
    (ht : case3Ta2 a b u_a u_b < t) : b < a + Real.sqrt (2 * (u_a + u_b) * t) := by
  rw [case3Ta2_def] at ht
  have hlt : (b - a) ^ 2 < 2 * (u_a + u_b) * t := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp ht]
  linarith [Real.lt_sqrt_of_sq_lt hlt]

private lemma case3_b_lt_pa_of_ta2_le {a b u_a u_b t : ℝ} (hab : a < b) (hub : u_b < 0)
    (hsum : 0 < u_a + u_b) (ht : case3Ta2 a b u_a u_b ≤ t) :
    b < a + Real.sqrt (2 * u_a * t) := by
  rw [case3Ta2_def] at ht
  have h1 : (b - a) ^ 2 ≤ 2 * (u_a + u_b) * t := by
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp ht]
  have ht_pos := lt_of_lt_of_le (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity)) ht
  have h2 : 2 * (u_a + u_b) * t < 2 * u_a * t := by nlinarith
  linarith [Real.lt_sqrt_of_sq_lt (h1.trans_lt h2)]

private lemma case3_pb_lt_line_and_line_lt_pa {a b u_a u_b t : ℝ}
    (hab : a < b) (hua : 0 < u_a) (hub : u_b < 0) (hsum : 0 < u_a + u_b)
    (ht1 : case34TStar a b u_a u_b < t) (ht2 : t ≤ case3Ta2 a b u_a u_b) :
    b - Real.sqrt (-2 * u_b * t) < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t ∧
      (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < a + Real.sqrt (2 * u_a * t) := by
  rcases eq_or_lt_of_le ht2 with rfl | hlt
  · have hl_eq : (a + b) / 2 + ((u_a + u_b) / (b - a)) * case3Ta2 a b u_a u_b = b := by
      linarith [case3_line_sub_b (t := case3Ta2 a b u_a u_b) hab hsum]
    have ht_pos : 0 < case3Ta2 a b u_a u_b := by
      rw [case3Ta2_def]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity)
    rw [hl_eq]
    exact ⟨by linarith [Real.sqrt_pos.mpr (by nlinarith : 0 < -2 * u_b * case3Ta2 a b u_a u_b)],
      case3_b_lt_pa_of_ta2_le hab hub hsum le_rfl⟩
  · have htstar_pos : 0 < case34TStar a b u_a u_b := by
      rw [case34TStar_def]; exact div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (by positivity)
    have hlb : (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < b := by
      have := mul_neg_of_pos_of_neg (div_pos hsum (sub_pos.mpr hab)) (sub_neg.mpr hlt)
      linarith [case3_line_sub_b (t := t) hab hsum]
    exact pb_lt_line_and_line_lt_pa_of_mem_Ioo hab hua hub ht1
      (case3_a_lt_line hab hsum (htstar_pos.trans ht1)) hlb

private lemma region23_cond_false {pa pb l x : ℝ} (hpa : x < pa) (h : x < pb ∨ x < l) :
    ¬ (pa < x ∧ x < pb) ∧ ¬ (max pa pb < x ∨ (max pb l < x ∧ x < pa)) :=
  ⟨fun hc ↦ hpa.asymm hc.1, fun hc ↦ hc.elim
    (fun hc ↦ hpa.asymm ((le_max_left _ _).trans_lt hc))
    (fun hc ↦ h.elim (fun hpb ↦ hpb.asymm ((le_max_left _ _).trans_lt hc.1))
      (fun hl ↦ hl.asymm ((le_max_right _ _).trans_lt hc.1)))⟩

private lemma region23_cond_true_of_gt {pa pb l x : ℝ} (hpb : pb < x) (hl : l < x)
    (hpa : x ≠ pa) : ¬ (pa < x ∧ x < pb) ∧ (max pa pb < x ∨ (max pb l < x ∧ x < pa)) :=
  ⟨fun h ↦ hpb.asymm h.2, (lt_or_gt_of_ne hpa).elim
    (fun hxpa ↦ Or.inr ⟨max_lt hpb hl, hxpa⟩) (fun hpax ↦ Or.inl (max_lt hpax hpb))⟩

/-- Global Lebesgue a.e. vanishing-viscosity convergence of `viscousVelocity` to `case3Velocity`
at every `t > 0` in Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`). -/
theorem case3_tendsto_velocity_ae {a b u_a u_b : ℝ}
    (hab : a < b) (hua : 0 < u_a) (hub : u_b < 0) (hsum : 0 < u_a + u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (case3Velocity a b u_a u_b x t)) := by
  intro t ht
  let c : ℝ := (a + b) / 2; let d : ℝ := b + 1
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  have hbd : b < d := by dsimp only [d]; linarith
  refine ae_of_finite_exceptions (S := ({a, c, b, d, a + Real.sqrt (2 * u_a * t),
      b - Real.sqrt (-2 * u_b * t), (a + b) / 2 + ((u_a + u_b) / (b - a)) * t,
      a + Real.sqrt (2 * (u_a + u_b) * t)} : Set ℝ)) (Set.toFinite _) fun x hx ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hxa, hxc, hxb, hxd, hpa, hpb, hl, hq⟩
  have htstar_lt := case34TStar_lt_case3Ta2 hab hua hub hsum
  rcases lt_or_gt_of_ne hxa with hxa' | hax'
  · suffices h0 : case3Velocity a b u_a u_b x t = 0 from
      h0 ▸ (case3_limit_region1 (ρ_c := 0) (ρ_d := 0) hac hcb hbd hua hsum hxa' ht).1
    rw [case3Velocity_def]
    have hnot1 : ¬ (a < x ∧ x < case3GammaA a b u_a u_b t) := fun h ↦ hxa'.asymm h.1
    have hnot2 : ¬ (case3GammaB1 a b u_a u_b t < x ∧ x < case3GammaB2 a b u_a u_b t) := by
      rw [case3GammaB1_def, case3GammaB2_def]
      by_cases ht1 : t ≤ case34TStar a b u_a u_b
      · have hpa_gt : a < a + Real.sqrt (2 * u_a * t) := by
          linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * u_a * t)]
        simp only [ht1, ht1.trans htstar_lt.le, ↓reduceIte]
        exact fun h ↦ (hxa'.trans (hpa_gt.trans_le
          (pa_le_pb_of_le_tStar hab hua hub ht1))).asymm h.1
      · by_cases ht2 : t ≤ case3Ta2 a b u_a u_b
        · simp only [ht1, ht2, ↓reduceIte]
          exact fun h ↦ (hxa'.trans (case3_a_lt_line hab hsum ht)).asymm h.1
        · simp only [ht1, ht2, ↓reduceIte]; exact fun h ↦ h.1.asymm h.2
    simp only [hnot1, hnot2, ↓reduceIte]
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · convert (tendsto_viscous_Ioo (ρ_c := 0) (ρ_d := 0)
        hac hcb hbd hua hub hax' hxc hxb' ht hpa hpb hl).1 using 2
      rw [case3Velocity_def, case3GammaA_def, case3GammaB1_def, case3GammaB2_def]
      by_cases ht1 : t ≤ case34TStar a b u_a u_b
      · have hpab := pa_le_pb_of_le_tStar hab hua hub ht1
        simp only [ht1, ht1.trans htstar_lt.le, ↓reduceIte]
        rcases lt_or_gt_of_ne hpa with hxpa | hpax
        · have hnot := region23_cond_false hxpa (Or.inl (hxpa.trans_le hpab))
            (l := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t)
          simp only [hnot.1, hnot.2, ↓reduceIte]; simp only [hax', hxpa, and_self, ↓reduceIte]
        · have hnot1 : ¬ (a < x ∧ x < a + Real.sqrt (2 * u_a * t)) := fun h ↦ hpax.asymm h.2
          rcases lt_or_gt_of_ne hpb with hxpb | hpbx
          · have hnot2 : ¬ (b - Real.sqrt (-2 * u_b * t) < x ∧ x < b) := fun h ↦ hxpb.asymm h.1
            simp only [hnot1, hnot2, ↓reduceIte]; simp only [hpax, hxpb, and_self, ↓reduceIte]
          · have hnot_pa_pb : ¬ (a + Real.sqrt (2 * u_a * t) < x ∧
                x < b - Real.sqrt (-2 * u_b * t)) := fun h ↦ hpbx.asymm h.2
            simp only [hnot1, hnot_pa_pb, max_lt hpax hpbx, true_or, ↓reduceIte]
            simp only [hpbx, hxb', and_self, ↓reduceIte]
      · have ht1' := not_le.mp ht1
        by_cases ht2 : t ≤ case3Ta2 a b u_a u_b
        · obtain ⟨hpbl, hlpa⟩ := case3_pb_lt_line_and_line_lt_pa hab hua hub hsum ht1' ht2
          simp only [ht1, ht2, ↓reduceIte]
          rcases lt_or_gt_of_ne hl with hxl | hlx
          · have hnot := region23_cond_false (hxl.trans hlpa) (Or.inr hxl)
              (pb := b - Real.sqrt (-2 * u_b * t))
            simp only [hnot.1, hnot.2, ↓reduceIte]; simp only [hax', hxl, and_self, ↓reduceIte]
          · have hnot := region23_cond_true_of_gt (hpbl.trans hlx) hlx hpa
            have hnot1 : ¬ (a < x ∧ x < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t) :=
              fun h ↦ hlx.asymm h.2
            simp only [hnot1, hnot.1, hnot.2, ↓reduceIte]
            simp only [hlx, hxb', and_self, ↓reduceIte]
        · have ht2' := not_le.mp ht2
          have hbl : b < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t := by
            have := mul_pos (div_pos hsum (sub_pos.mpr hab)) (sub_pos.mpr ht2')
            linarith [case3_line_sub_b (t := t) hab hsum]
          have hnot := region23_cond_false
            (hxb'.trans (case3_b_lt_pa_of_ta2_le hab hub hsum ht2'.le))
            (Or.inr (hxb'.trans hbl)) (pb := b - Real.sqrt (-2 * u_b * t))
          simp only [ht1, ht2, hnot.1, hnot.2, ↓reduceIte]
          simp only [hax', hxb'.trans (case3_b_lt_q_of_ta2_lt hsum ht2'), and_self, ↓reduceIte]
    · convert (tendsto_viscous_region45 (ρ_c := 0) (ρ_d := 0)
        hac hcb hbd hub hsum hbx' hxd ht hq).1 using 2
      rw [case3Velocity_def]
      by_cases ht2 : t ≤ case3Ta2 a b u_a u_b
      · have hnot1 : ¬ (a < x ∧ x < case3GammaA a b u_a u_b t) := by
          rw [case3GammaA_def]
          by_cases ht1 : t ≤ case34TStar a b u_a u_b
          · simp only [ht1, ↓reduceIte]
            exact fun h ↦ ((case34_pa_le_b_of_le_tStar hab hua hub ht1).trans_lt hbx').asymm h.2
          · simp only [ht1, ht2, ↓reduceIte]
            exact fun h ↦ ((case3_line_le_b hab hsum ht2).trans_lt hbx').asymm h.2
        have hnot2 : ¬ (case3GammaB1 a b u_a u_b t < x ∧ x < case3GammaB2 a b u_a u_b t) := by
          rw [case3GammaB2_def]; simp only [ht2, ↓reduceIte]; exact fun h ↦ hbx'.asymm h.2
        simp only [hnot1, hnot2, (case3_q_le_b_of_le_ta2 hab hsum ht2).trans_lt hbx', ↓reduceIte]
      · have ht1 : ¬ t ≤ case34TStar a b u_a u_b :=
          not_le.mpr (htstar_lt.trans (not_le.mp ht2))
        rw [case3GammaA_def, case3GammaB1_def, case3GammaB2_def]; simp only [ht1, ht2, ↓reduceIte]
        rcases lt_or_gt_of_ne hq with hxq | hqx
        · simp only [hab.trans hbx', hxq, not_lt.mpr hxq.le, and_self, ↓reduceIte]
        · have hnot1 : ¬ (a < x ∧ x < a + Real.sqrt (2 * (u_a + u_b) * t)) :=
            fun h ↦ hqx.asymm h.2
          have hnot2 : ¬ (a + Real.sqrt (2 * (u_a + u_b) * t) < x ∧
              x < a + Real.sqrt (2 * (u_a + u_b) * t)) := fun h ↦ h.1.asymm h.2
          simp only [hnot1, hnot2, ↓reduceIte]; simp only [hqx, ↓reduceIte]

private lemma case3_gammaD_eq_max {a d u_a u_b t : ℝ} (had : a < d) (hsum : 0 < u_a + u_b) :
    case3GammaD a d u_a u_b t = max d (a + Real.sqrt (2 * (u_a + u_b) * t)) := by
  rw [case3GammaD_def]
  by_cases ht : t ≤ (d - a) ^ 2 / (2 * (u_a + u_b))
  · have hle : 2 * (u_a + u_b) * t ≤ (d - a) ^ 2 := by
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp ht]
    have hq : a + Real.sqrt (2 * (u_a + u_b) * t) ≤ d := by
      linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr had).le, hle⟩]
    simp only [ht, max_eq_left hq, ↓reduceIte]
  · have hlt : (d - a) ^ 2 < 2 * (u_a + u_b) * t := by
      linarith [(div_lt_iff₀ (by positivity : 0 < 2 * (u_a + u_b))).mp (not_le.mp ht)]
    have hq : d < a + Real.sqrt (2 * (u_a + u_b) * t) := by linarith [Real.lt_sqrt_of_sq_lt hlt]
    simp only [ht, max_eq_right hq.le, ↓reduceIte]

private lemma case3_a_lt_gammaC {a c b u_a u_b t : ℝ} (hac : a < c) (hcb : c < b)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : 0 < u_a + u_b) (ht : 0 < t) :
    a < case3GammaC a c b u_a u_b t := by
  have hab := hac.trans hcb; have hl := case3_a_lt_line hab hsum ht
  have hpa : a < a + Real.sqrt (2 * u_a * t) := by
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * u_a * t)]
  have hq : a < a + Real.sqrt (2 * (u_a + u_b) * t) := by
    linarith [Real.sqrt_pos.mpr (by positivity : 0 < 2 * (u_a + u_b) * t)]
  rw [case3GammaC_def]; split_ifs
  · rw [case3GammaCSub1_def]; split_ifs <;> assumption
  · rw [case3GammaCSub2_def]; split_ifs <;> assumption
  · rw [case3GammaCSub3_def]; split_ifs with _ h2
    · exact hac
    · exact hpa.trans_le (pa_le_pb_of_le_tStar hab hua hub h2)
    · exact hl
    · exact hq

private lemma case3_gammaC_le_b_of_le_ta2 {a c b u_a u_b t : ℝ} (hac : a < c) (hcb : c < b)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : 0 < u_a + u_b)
    (ht : t ≤ case3Ta2 a b u_a u_b) : case3GammaC a c b u_a u_b t ≤ b := by
  have hab := hac.trans hcb; have hline := case3_line_le_b hab hsum ht
  rw [case3GammaC_def]; split_ifs
  · rw [case3GammaCSub1_def]; split_ifs with _ h2
    · exact hcb.le
    · exact case34_pa_le_b_of_le_tStar hab hua hub h2
    · exact hline
  · rw [case3GammaCSub2_def]; split_ifs <;> [exact hcb.le; exact hline]
  · rw [case3GammaCSub3_def]; split_ifs <;>
      [exact hcb.le; linarith [Real.sqrt_nonneg (-2 * u_b * t)]; exact hline]

private lemma case3_gammaC_of_tStar_lt {a c b u_a u_b t : ℝ} (hac : a < c) (hcb : c < b)
    (hua : 0 < u_a) (hub : u_b < 0) (ht : case34TStar a b u_a u_b < t) :
    case3GammaC a c b u_a u_b t =
      if t ≤ case3Ta2 a b u_a u_b then (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
      else a + Real.sqrt (2 * (u_a + u_b) * t) := by
  have hab := hac.trans hcb; have hnot1 : ¬ t ≤ case34TStar a b u_a u_b := not_le.mpr ht
  have htstar_nn : 0 ≤ case34TStar a b u_a u_b := by rw [case34TStar_def]; positivity
  rcases lt_trichotomy c (case34XStar a b u_a u_b) with hsub | hsub | hsub
  · have hca_lt : (c - a) ^ 2 / (2 * u_a) < case34TStar a b u_a u_b := by
      have hlt : c < a + Real.sqrt (2 * u_a * case34TStar a b u_a u_b) := by
        linarith [(case34_pa_eq_pb_at_tStar hab hua hub).1]
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * u_a * case34TStar a b u_a u_b)])
        (by linarith : c - a < _)
      rw [Real.sq_sqrt (mul_nonneg (by positivity) htstar_nn)] at hsq
      exact (div_lt_iff₀ (by positivity : 0 < 2 * u_a)).mpr (by linarith)
    rw [case3GammaC_of_lt hsub, case3GammaCSub1_def]
    simp only [not_le.mpr (hca_lt.trans ht), hnot1, ↓reduceIte]
  · rw [case3GammaC_of_eq hsub, case3GammaCSub2_def]; simp only [hnot1, ↓reduceIte]
  · have hbc_lt : (b - c) ^ 2 / (-2 * u_b) < case34TStar a b u_a u_b := by
      have hlt : b - Real.sqrt (-2 * u_b * case34TStar a b u_a u_b) < c := by
        linarith [(case34_pa_eq_pb_at_tStar hab hua hub).2]
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (-2 * u_b * case34TStar a b u_a u_b)])
        (by linarith : b - c < _)
      rw [Real.sq_sqrt (mul_nonneg (by linarith) htstar_nn)] at hsq
      exact (div_lt_iff₀ (by linarith : 0 < -2 * u_b)).mpr (by linarith)
    rw [case3GammaC_of_gt hsub, case3GammaCSub3_def]
    simp only [not_le.mpr (hbc_lt.trans ht), hnot1, ↓reduceIte]

private lemma case3_pot_region23_le_tStar {a c b u_a u_b ρ_c x t : ℝ}
    (hac : a < c) (hcb : c < b) (hua : 0 < u_a) (hub : u_b < 0)
    (ht1 : t ≤ case34TStar a b u_a u_b) (hxc : x ≠ c)
    (hpa : x ≠ a + Real.sqrt (2 * u_a * t)) (hpb : x ≠ b - Real.sqrt (-2 * u_b * t)) :
    let pa := a + Real.sqrt (2 * u_a * t)
    let pb := b - Real.sqrt (-2 * u_b * t)
    let l := (a + b) / 2 + ((u_a + u_b) / (b - a)) * t
    (if pa < x ∧ x < pb then (if x < c then 0 else ρ_c)
      else if max pa pb < x ∨ (max pb l < x ∧ x < pa) then ρ_c else 0) =
      (if x < case3GammaC a c b u_a u_b t then 0 else ρ_c) := by
  intro pa pb l
  have hab := hac.trans hcb; have hpab := pa_le_pb_of_le_tStar hab hua hub ht1
  have hxstar := case34_pa_eq_pb_at_tStar hab hua hub
  have hpa_le_xs : pa ≤ case34XStar a b u_a u_b := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ 2 * u_a))
    linarith [hxstar.1]
  have hxs_le_pb : case34XStar a b u_a u_b ≤ pb := by
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ht1 (by linarith : 0 ≤ -2 * u_b))
    linarith [hxstar.2]
  set γc := case3GammaC a c b u_a u_b t
  have hγ_bounds : pa ≤ γc ∧ γc ≤ pb ∧
      (x < γc → c < x → γc = pa) ∧ (γc < x → x < c → γc = pb) ∧ x ≠ γc := by
    rcases lt_trichotomy c (case34XStar a b u_a u_b) with hs1 | hs2 | hs3
    · rw [show γc = case3GammaCSub1 a c b u_a u_b t from case3GammaC_of_lt hs1 t,
        case3GammaCSub1_def]
      by_cases hc1 : t ≤ (c - a) ^ 2 / (2 * u_a)
      · have hle : 2 * u_a * t ≤ (c - a) ^ 2 := by
          linarith [(le_div_iff₀ (by positivity : 0 < 2 * u_a)).mp hc1]
        simp only [hc1, ↓reduceIte]
        exact ⟨by linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hac).le, hle⟩],
          hs1.le.trans hxs_le_pb, fun h1 h2 ↦ (h1.asymm h2).elim,
          fun h1 h2 ↦ (h1.asymm h2).elim, hxc⟩
      · have hlt : (c - a) ^ 2 < 2 * u_a * t := by
          linarith [(div_lt_iff₀ (by positivity : 0 < 2 * u_a)).mp (not_le.mp hc1)]
        have hcpa : c < pa := by linarith [Real.lt_sqrt_of_sq_lt hlt]
        simp only [hc1, ht1, ↓reduceIte]
        exact ⟨le_rfl, hpab, fun _ _ ↦ rfl, fun h1 h2 ↦ ((hcpa.trans h1).asymm h2).elim, hpa⟩
    · rw [show γc = case3GammaCSub2 a c b u_a u_b t from case3GammaC_of_eq hs2 t,
        case3GammaCSub2_def]; simp only [ht1, ↓reduceIte]
      exact ⟨hs2 ▸ hpa_le_xs, hs2 ▸ hxs_le_pb, fun h1 h2 ↦ (h1.asymm h2).elim,
        fun h1 h2 ↦ (h1.asymm h2).elim, hxc⟩
    · rw [show γc = case3GammaCSub3 a c b u_a u_b t from case3GammaC_of_gt hs3 t,
        case3GammaCSub3_def]
      by_cases hc1 : t ≤ (b - c) ^ 2 / (-2 * u_b)
      · have hle : -2 * u_b * t ≤ (b - c) ^ 2 := by
          linarith [(le_div_iff₀ (by linarith : 0 < -2 * u_b)).mp hc1]
        simp only [hc1, ↓reduceIte]
        exact ⟨hpa_le_xs.trans hs3.le,
          by linarith [Real.sqrt_le_iff.mpr ⟨(sub_pos.mpr hcb).le, hle⟩],
          fun h1 h2 ↦ (h1.asymm h2).elim, fun h1 h2 ↦ (h1.asymm h2).elim, hxc⟩
      · have hlt : (b - c) ^ 2 < -2 * u_b * t := by
          linarith [(div_lt_iff₀ (by linarith : 0 < -2 * u_b)).mp (not_le.mp hc1)]
        have hpbc : pb < c := by linarith [Real.lt_sqrt_of_sq_lt hlt]
        simp only [hc1, ht1, ↓reduceIte]
        exact ⟨hpab, le_rfl, fun h1 h2 ↦ ((h1.trans hpbc).asymm h2).elim, fun _ _ ↦ rfl, hpb⟩
  rcases hγ_bounds with ⟨hpa_γ, hγ_pb, hlt_imp, hgt_imp, hne_γ⟩
  rcases lt_or_gt_of_ne hne_γ with hxγ | hγx
  · have hnot2 : ¬ (max pa pb < x ∨ (max pb l < x ∧ x < pa)) := fun hc ↦ hc.elim
      (fun h ↦ (hxγ.trans_le hγ_pb).asymm ((le_max_right _ _).trans_lt h))
      (fun h ↦ (hxγ.trans_le hγ_pb).asymm ((le_max_left _ _).trans_lt h.1))
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxγ h]
    by_cases h1 : pa < x ∧ x < pb
    · have hxltc : x < c := (lt_or_gt_of_ne hxc).resolve_right fun hcx ↦
        hxγ.asymm (by rw [hlt_imp hxγ hcx]; exact h1.1)
      simp only [h1.1, h1.2, hxltc, and_self, ↓reduceIte]
    · simp only [h1, hnot2, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hγx.le)]
    have hpax : pa < x := hpa_γ.trans_lt hγx
    rcases lt_or_gt_of_ne hpb with hxpb | hpbx
    · have hnotc : ¬ x < c := fun hxc' ↦
        (show x < pb from hxpb).asymm (by rw [← hgt_imp hγx hxc']; exact hγx)
      simp only [hpax, show x < pb from hxpb, hnotc, and_self, ↓reduceIte]
    · have hnot1 : ¬ (pa < x ∧ x < pb) := fun h ↦ (show pb < x from hpbx).asymm h.2
      simp only [hnot1, max_lt hpax (show pb < x from hpbx), true_or, ↓reduceIte]

/-- Global Lebesgue a.e. vanishing-viscosity convergence of `viscousPotentialR` to
`twoJumpPotential` along `(case3GammaC, case3GammaD)` at every `t > 0` in Case 3, covering all
three subcases `c < x*`, `c = x*`, and `c > x*`. -/
theorem case3_tendsto_potentialR_ae {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hua : 0 < u_a) (hub : u_b < 0) (hsum : 0 < u_a + u_b) :
    ∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (twoJumpPotential ρ_c ρ_d
          (case3GammaC a c b u_a u_b t) (case3GammaD a d u_a u_b t) x)) := by
  intro t ht; have hab := hac.trans hcb
  refine ae_of_finite_exceptions (S := ({a, c, b, d, a + Real.sqrt (2 * u_a * t),
      b - Real.sqrt (-2 * u_b * t), (a + b) / 2 + ((u_a + u_b) / (b - a)) * t,
      a + Real.sqrt (2 * (u_a + u_b) * t)} : Set ℝ)) (Set.toFinite _) fun x hx ↦ ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hx
  rcases hx with ⟨hxa, hxc, hxb, hxd, hpa, hpb, hl, hq⟩
  have hγd_eq := case3_gammaD_eq_max (t := t) (hab.trans hbd) hsum
  have hd_le_γd : d ≤ case3GammaD a d u_a u_b t := by rw [hγd_eq]; exact le_max_left _ _
  rcases lt_or_gt_of_ne hxa with hxa' | hax'
  · rw [twoJumpPotential_of_lt_left (hxa'.trans (case3_a_lt_gammaC hac hcb hua hub hsum ht))]
    exact (case3_limit_region1 (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hua hsum hxa' ht).2
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · convert (tendsto_viscous_Ioo (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hua hub hax' hxc hxb' ht hpa hpb hl).2 using 2
      rw [twoJumpPotential_def]; simp only [(hxb'.trans hbd).trans_le hd_le_γd, ↓reduceIte]
      by_cases ht1 : t ≤ case34TStar a b u_a u_b
      · exact (case3_pot_region23_le_tStar hac hcb hua hub ht1 hxc hpa hpb).symm
      · have ht1' := not_le.mp ht1
        have hγc_eq := case3_gammaC_of_tStar_lt hac hcb hua hub ht1'
        by_cases ht2 : t ≤ case3Ta2 a b u_a u_b
        · obtain ⟨hpbl, hlpa⟩ := case3_pb_lt_line_and_line_lt_pa hab hua hub hsum ht1' ht2
          rw [hγc_eq]; simp only [ht2, ↓reduceIte]
          rcases lt_or_gt_of_ne hl with hxl | hlx
          · have hnot := region23_cond_false (hxl.trans hlpa) (Or.inr hxl)
              (pb := b - Real.sqrt (-2 * u_b * t))
            simp only [hnot.1, hnot.2, ↓reduceIte]; simp only [hxl, ↓reduceIte]
          · have hnot := region23_cond_true_of_gt (hpbl.trans hlx) hlx hpa
            simp only [hnot.1, hnot.2, ↓reduceIte]; simp only [not_lt.mpr hlx.le, ↓reduceIte]
        · have ht2' := not_le.mp ht2
          have hbl : b < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t := by
            have := mul_pos (div_pos hsum (sub_pos.mpr hab)) (sub_pos.mpr ht2')
            linarith [case3_line_sub_b (t := t) hab hsum]
          have hnot := region23_cond_false
            (hxb'.trans (case3_b_lt_pa_of_ta2_le hab hub hsum ht2'.le))
            (Or.inr (hxb'.trans hbl)) (pb := b - Real.sqrt (-2 * u_b * t))
          rw [hγc_eq]; simp only [ht2, hnot.1, hnot.2, ↓reduceIte]
          simp only [hxb'.trans (case3_b_lt_q_of_ta2_lt hsum ht2'), ↓reduceIte]
    · convert (tendsto_viscous_region45 (ρ_c := ρ_c) (ρ_d := ρ_d)
        hac hcb hbd hub hsum hbx' hxd ht hq).2 using 2
      by_cases ht2 : t ≤ case3Ta2 a b u_a u_b
      · have hqb := case3_q_le_b_of_le_ta2 hab hsum ht2
        have hγc_b := case3_gammaC_le_b_of_le_ta2 hac hcb hua hub hsum ht2
        have hγd_d : case3GammaD a d u_a u_b t = d := by
          rw [hγd_eq]; exact max_eq_left (hqb.trans hbd.le)
        rw [twoJumpPotential_def, hγd_d]
        simp only [hqb.trans_lt hbx', not_lt.mpr (hγc_b.trans_lt hbx').le, ↓reduceIte]
      · have ht2' := not_le.mp ht2
        have hγc_q : case3GammaC a c b u_a u_b t = a + Real.sqrt (2 * (u_a + u_b) * t) := by
          rw [case3_gammaC_of_tStar_lt hac hcb hua hub
            ((case34TStar_lt_case3Ta2 hab hua hub hsum).trans ht2')]
          simp only [ht2, ↓reduceIte]
        rw [hγc_q]
        rcases lt_or_gt_of_ne hq with hxq | hqx
        · rw [twoJumpPotential_of_lt_left hxq]; simp only [not_lt.mpr hxq.le, ↓reduceIte]
        · have hxd_iff : x < case3GammaD a d u_a u_b t ↔ x < d := by
            rw [hγd_eq, lt_max_iff]; exact or_iff_left (not_lt.mpr hqx.le)
          simp only [twoJumpPotential_def, hxd_iff, hqx, not_lt.mpr hqx.le, ↓reduceIte]

end GlobalAE

/-! ### 4. Distributional Density Limits -/

section Distributional

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`) spacetime convergence of `viscousDensity` to
`ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}` against compactly supported `C¹` test functions. -/
theorem case3_tendsto_twoDeltaDensityPairing {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : 0 < u_a + u_b) {φ : ℝ → ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityPairing ρ_c ρ_d
        (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b) φ)) := by
  simp_rw [viscousDensity_def]
  exact tendsto_twoDeltaDensity_of_tendsto_potential
    (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b)
    (fun _ _ht ↦ case3GammaC_le_case3GammaD hac hcb hbd hua hub hsum)
    (fun _ hε ↦ aestronglyMeasurable_viscousPotentialR (hac.trans hcb).le hε)
    (contDiff_viscousPotentialR_x (hac.trans hcb).le)
    (fun _ _hε _ _ _ht ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case3_tendsto_potentialR_ae hac hcb hbd hua hub hsum)
    (fun _ _ht ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x) hφ_cd hφ_supp

/-- Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`) convergence of `Distribution.lineDerivCLM`
of `viscousPotentialR` in `𝓓'(upperHalfPlane, ℝ)` to `twoDeltaDensityDist`. -/
theorem case3_tendsto_twoDeltaDensityDist {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : 0 < u_a) (hub : u_b < 0)
    (hsum : 0 < u_a + u_b) (φ : 𝓓(upperHalfPlane, ℝ)) :
    Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
        (Distribution.ofFun upperHalfPlane
          (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
      (𝓝[>] 0) (𝓝 (twoDeltaDensityDist ρ_c ρ_d
        (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b)
        (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b) φ)) :=
  tendsto_lineDeriv_ofFun_twoDeltaDensity
    (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b)
    (fun _ _ht ↦ case3GammaC_le_case3GammaD hac hcb hbd hua hub hsum)
    (fun _ hε ↦ aestronglyMeasurable_viscousPotentialR (hac.trans hcb).le hε)
    (contDiff_viscousPotentialR_x (hac.trans hcb).le)
    (fun _ _hε _ _ _ht ↦ viscousPotentialR_abs_le hac.le hcb.le hbd.le)
    (case3_tendsto_potentialR_ae hac hcb hbd hua hub hsum)
    (fun _ _ht ↦ ae_of_all _ fun x ↦ twoJumpPotential_def _ _ _ _ x) φ

end Distributional

end Papers.arxiv_2209_07142

end
