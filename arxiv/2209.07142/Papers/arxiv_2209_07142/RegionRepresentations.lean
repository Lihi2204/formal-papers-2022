module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ViscousSolution

/-!
# Five-Region Explicit Representations of Viscous Velocity and Density Potential

This module formalizes the sign-flip identities for `paperErfc` and the explicit five-region
algebraic representations of `viscousDenom`, `viscousNumS`, `viscousVelocity`, and
`viscousPotentialR` in terms of the scaled distance variables `|x - p| / √(2tε)` for
`p ∈ {a, b, c, d}`, following Section 2 of Abhishek Das's paper `arXiv:2209.07142v1`.

## Main declarations

* Sign-flip and Gaussian exponent identities:
  `Papers.arxiv_2209_07142.paperErfc_neg_sub_div_of_le`,
  `Papers.arxiv_2209_07142.paperErfc_neg_sub_div_of_ge`,
  `Papers.arxiv_2209_07142.paperErfc_neg_sub_div_sqrt_of_lt`,
  `Papers.arxiv_2209_07142.paperErfc_neg_sub_div_sqrt_of_gt`,
  `Papers.arxiv_2209_07142.sq_div_two_mul_eq_abs_div_sqrt_sq`,
  `Papers.arxiv_2209_07142.exp_neg_sq_div_two_mul_eq`.
* Denominator `viscousDenom` region representations:
  `Papers.arxiv_2209_07142.viscousDenom_region1`,
  `Papers.arxiv_2209_07142.viscousDenom_region23`,
  `Papers.arxiv_2209_07142.viscousDenom_region45`.
* Numerator `viscousNumS` region representations:
  `Papers.arxiv_2209_07142.viscousNumS_region12`,
  `Papers.arxiv_2209_07142.viscousNumS_region3`,
  `Papers.arxiv_2209_07142.viscousNumS_region4`,
  `Papers.arxiv_2209_07142.viscousNumS_region5`.
* Velocity `viscousVelocity` region representations:
  `Papers.arxiv_2209_07142.viscousVelocity_region1`,
  `Papers.arxiv_2209_07142.viscousVelocity_region23`,
  `Papers.arxiv_2209_07142.viscousVelocity_region45`.
* Density potential `viscousPotentialR` five-region representations:
  `Papers.arxiv_2209_07142.viscousPotentialR_region1`,
  `Papers.arxiv_2209_07142.viscousPotentialR_region2`,
  `Papers.arxiv_2209_07142.viscousPotentialR_region3`,
  `Papers.arxiv_2209_07142.viscousPotentialR_region4`,
  `Papers.arxiv_2209_07142.viscousPotentialR_region5`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v1`): Section 2, scaled variables `A_ε, B_ε, C_ε, D_ε` and five-region
  representations `(1) x < a`, `(2) a < x < c`, `(3) c < x < b`, `(4) b < x < d`, and
  `(5) x > d` (lines 976–1124).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_07142

/-! ### 1. Sign-Flip Complementary Error and Gaussian Exponent Identities -/

section SignFlipIdentities

/-- Sign-flip identity for `paperErfc (-(x - p) / S)` when `x ≤ p`:
`paperErfc (-(x - p) / S) = paperErfc (|x - p| / S)`. -/
theorem paperErfc_neg_sub_div_of_le {x p S : ℝ} (hxp : x ≤ p) :
    paperErfc (-(x - p) / S) = paperErfc (|x - p| / S) := by
  rw [abs_of_nonpos (sub_nonpos.mpr hxp)]

/-- Sign-flip identity for `paperErfc (-(x - p) / S)` when `p ≤ x`:
`paperErfc (-(x - p) / S) = √π - paperErfc (|x - p| / S)`. -/
theorem paperErfc_neg_sub_div_of_ge {x p S : ℝ} (hpx : p ≤ x) :
    paperErfc (-(x - p) / S) = Real.sqrt Real.pi - paperErfc (|x - p| / S) := by
  rw [abs_of_nonneg (sub_nonneg.mpr hpx), neg_div, paperErfc_neg]

/-- Sign-flip identity for `paperErfc (-(x - p) / √(2tε))` when `x < p`. -/
theorem paperErfc_neg_sub_div_sqrt_of_lt {x p t ε : ℝ} (hxp : x < p) :
    paperErfc (-(x - p) / Real.sqrt (2 * t * ε)) =
      paperErfc (|x - p| / Real.sqrt (2 * t * ε)) :=
  paperErfc_neg_sub_div_of_le hxp.le

/-- Sign-flip identity for `paperErfc (-(x - p) / √(2tε))` when `p < x`. -/
theorem paperErfc_neg_sub_div_sqrt_of_gt {x p t ε : ℝ} (hpx : p < x) :
    paperErfc (-(x - p) / Real.sqrt (2 * t * ε)) =
      Real.sqrt Real.pi - paperErfc (|x - p| / Real.sqrt (2 * t * ε)) :=
  paperErfc_neg_sub_div_of_ge hpx.le

/-- Scaled square identity `(x - p) ^ 2 / (2 * t * ε) = (|x - p| / √(2tε)) ^ 2` for
`t > 0` and `ε > 0`. -/
theorem sq_div_two_mul_eq_abs_div_sqrt_sq {x p t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    (x - p) ^ 2 / (2 * t * ε) = (|x - p| / Real.sqrt (2 * t * ε)) ^ 2 := by
  rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- Gaussian exponent rewrite `exp (-((x - p) ^ 2 / (2tε))) = exp (-(|x - p| / √(2tε)) ^ 2)`
for `t > 0` and `ε > 0`. -/
theorem exp_neg_sq_div_two_mul_eq {x p t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    Real.exp (-((x - p) ^ 2 / (2 * t * ε))) =
      Real.exp (-(|x - p| / Real.sqrt (2 * t * ε)) ^ 2) := by
  rw [sq_div_two_mul_eq_abs_div_sqrt_sq ht hε]

end SignFlipIdentities

/-! ### 2. Region Representations of the Viscous Denominator `viscousDenom` -/

section ViscousDenomRegions

/-- Explicit representation of `viscousDenom` in Region 1 (`x < a`, with `a < b`). -/
theorem viscousDenom_region1 {a b u_a u_b ε x t : ℝ} (hxa : x < a) (hab : a < b) :
    viscousDenom a b u_a u_b ε x t =
      Real.sqrt Real.pi +
        paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (Real.exp (-u_a / ε) - 1) +
        paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) := by
  have hxb : x < b := hxa.trans hab
  rw [viscousDenom_def, paperErfc_neg_sub_div_sqrt_of_lt hxa,
    paperErfc_neg_sub_div_sqrt_of_lt hxb]
  ring

/-- Explicit representation of `viscousDenom` in Regions 2 and 3 (`a < x < b`). -/
theorem viscousDenom_region23 {a b u_a u_b ε x t : ℝ} (hax : a < x) (hxb : x < b) :
    viscousDenom a b u_a u_b ε x t =
      Real.sqrt Real.pi * Real.exp (-u_a / ε) +
        paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
        paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) := by
  rw [viscousDenom_def, paperErfc_neg_sub_div_sqrt_of_gt hax,
    paperErfc_neg_sub_div_sqrt_of_lt hxb]
  ring

/-- Explicit representation of `viscousDenom` in Regions 4 and 5 (`b < x`, with `a < b`). -/
theorem viscousDenom_region45 {a b u_a u_b ε x t : ℝ} (hab : a < b) (hbx : b < x) :
    viscousDenom a b u_a u_b ε x t =
      Real.sqrt Real.pi * Real.exp (-(u_a + u_b) / ε) +
        paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
        paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)) := by
  have hax : a < x := hab.trans hbx
  rw [viscousDenom_def, paperErfc_neg_sub_div_sqrt_of_gt hax,
    paperErfc_neg_sub_div_sqrt_of_gt hbx]
  ring

end ViscousDenomRegions

/-! ### 3. Region Representations of the Viscous Numerator `viscousNumS` -/

section ViscousNumSRegions

/-- Explicit representation of `viscousNumS` in Regions 1 and 2 (`x < c < b < d`). -/
theorem viscousNumS_region12 {c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hxc : x < c) (hcb : c < b) (hbd : b < d) :
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t =
      ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) +
        ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
        ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε) := by
  have hxb : x < b := hxc.trans hcb
  have hxd : x < d := hxb.trans hbd
  rw [viscousNumS_def, paperErfc_neg_sub_div_sqrt_of_lt hxc,
    paperErfc_neg_sub_div_sqrt_of_lt hxb, paperErfc_neg_sub_div_sqrt_of_lt hxd]
  ring

/-- Explicit representation of `viscousNumS` in Region 3 (`c < x < b < d`). -/
theorem viscousNumS_region3 {c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hcx : c < x) (hxb : x < b) (hbd : b < d) :
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t =
      Real.sqrt Real.pi * ρ_c * Real.exp (-u_a / ε) +
        ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) -
        ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
        ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε) := by
  have hxd : x < d := hxb.trans hbd
  rw [viscousNumS_def, paperErfc_neg_sub_div_sqrt_of_gt hcx,
    paperErfc_neg_sub_div_sqrt_of_lt hxb, paperErfc_neg_sub_div_sqrt_of_lt hxd]
  ring

/-- Explicit representation of `viscousNumS` in Region 4 (`c < b < x < d`). -/
theorem viscousNumS_region4 {c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hcb : c < b) (hbx : b < x) (hxd : x < d) :
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t =
      Real.sqrt Real.pi * ρ_c * Real.exp (-(u_a + u_b) / ε) +
        ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)) -
        ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
        ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε) := by
  have hcx : c < x := hcb.trans hbx
  rw [viscousNumS_def, paperErfc_neg_sub_div_sqrt_of_gt hcx,
    paperErfc_neg_sub_div_sqrt_of_gt hbx, paperErfc_neg_sub_div_sqrt_of_lt hxd]
  ring

/-- Explicit representation of `viscousNumS` in Region 5 (`c < b < d < x`). -/
theorem viscousNumS_region5 {c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hcb : c < b) (hbd : b < d) (hdx : d < x) :
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t =
      Real.sqrt Real.pi * (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) +
        ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
          (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)) -
        ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) -
        ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε) := by
  have hbx : b < x := hbd.trans hdx
  have hcx : c < x := hcb.trans hbx
  rw [viscousNumS_def, paperErfc_neg_sub_div_sqrt_of_gt hcx,
    paperErfc_neg_sub_div_sqrt_of_gt hbx, paperErfc_neg_sub_div_sqrt_of_gt hdx]
  ring

end ViscousNumSRegions

/-! ### 4. Region Representations of the Viscous Velocity `viscousVelocity` -/

section ViscousVelocityRegions

/-- Explicit representation of `viscousVelocity` in Region 1 (`x < a`, with `a < b`) for `t > 0`
and `ε > 0`. -/
theorem viscousVelocity_region1 {a b u_a u_b ε x t : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hxa : x < a) (hab : a < b) :
    viscousVelocity a b u_a u_b ε x t =
      (ε / Real.sqrt (2 * t * ε)) *
        (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
          Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) /
        (Real.sqrt Real.pi +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (Real.exp (-u_a / ε) - 1) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε))) := by
  rw [viscousVelocity_def, exp_neg_sq_div_two_mul_eq (p := a) ht hε,
    exp_neg_sq_div_two_mul_eq (p := b) ht hε, viscousDenom_region1 hxa hab]

/-- Explicit representation of `viscousVelocity` in Regions 2 and 3 (`a < x < b`) for `t > 0`
and `ε > 0`. -/
theorem viscousVelocity_region23 {a b u_a u_b ε x t : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hax : a < x) (hxb : x < b) :
    viscousVelocity a b u_a u_b ε x t =
      (ε / Real.sqrt (2 * t * ε)) *
        (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
          Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) /
        (Real.sqrt Real.pi * Real.exp (-u_a / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε))) := by
  rw [viscousVelocity_def, exp_neg_sq_div_two_mul_eq (p := a) ht hε,
    exp_neg_sq_div_two_mul_eq (p := b) ht hε, viscousDenom_region23 hax hxb]

/-- Explicit representation of `viscousVelocity` in Regions 4 and 5 (`b < x`, with `a < b`) for
`t > 0` and `ε > 0`. -/
theorem viscousVelocity_region45 {a b u_a u_b ε x t : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hab : a < b) (hbx : b < x) :
    viscousVelocity a b u_a u_b ε x t =
      (ε / Real.sqrt (2 * t * ε)) *
        (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
          Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) /
        (Real.sqrt Real.pi * Real.exp (-(u_a + u_b) / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) := by
  rw [viscousVelocity_def, exp_neg_sq_div_two_mul_eq (p := a) ht hε,
    exp_neg_sq_div_two_mul_eq (p := b) ht hε, viscousDenom_region45 hab hbx]

end ViscousVelocityRegions

/-! ### 5. Five-Region Representations of the Density Potential `viscousPotentialR` -/

section ViscousPotentialRRegions

/-- Explicit representation of `viscousPotentialR` in Region 1 (`x < a < c < b < d`). -/
theorem viscousPotentialR_region1 {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hxa : x < a) (hac : a < c) (hcb : c < b) (hbd : b < d) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      (ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) +
          ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
          ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε)) /
        (Real.sqrt Real.pi +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (Real.exp (-u_a / ε) - 1) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε))) := by
  have hxc : x < c := hxa.trans hac
  have hab : a < b := hac.trans hcb
  rw [viscousPotentialR_def, viscousNumS_region12 hxc hcb hbd, viscousDenom_region1 hxa hab]

/-- Explicit representation of `viscousPotentialR` in Region 2 (`a < x < c < b < d`). -/
theorem viscousPotentialR_region2 {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hax : a < x) (hxc : x < c) (hcb : c < b) (hbd : b < d) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      (ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) +
          ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
          ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε)) /
        (Real.sqrt Real.pi * Real.exp (-u_a / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε))) := by
  have hxb : x < b := hxc.trans hcb
  rw [viscousPotentialR_def, viscousNumS_region12 hxc hcb hbd, viscousDenom_region23 hax hxb]

/-- Explicit representation of `viscousPotentialR` in Region 3 (`a < c < x < b < d`). -/
theorem viscousPotentialR_region3 {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hac : a < c) (hcx : c < x) (hxb : x < b) (hbd : b < d) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      (Real.sqrt Real.pi * ρ_c * Real.exp (-u_a / ε) +
          ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε)) -
          ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
          ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε)) /
        (Real.sqrt Real.pi * Real.exp (-u_a / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-(u_a + u_b) / ε) - Real.exp (-u_a / ε))) := by
  have hax : a < x := hac.trans hcx
  rw [viscousPotentialR_def, viscousNumS_region3 hcx hxb hbd, viscousDenom_region23 hax hxb]

/-- Explicit representation of `viscousPotentialR` in Region 4 (`a < c < b < x < d`). -/
theorem viscousPotentialR_region4 {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbx : b < x) (hxd : x < d) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      (Real.sqrt Real.pi * ρ_c * Real.exp (-(u_a + u_b) / ε) +
          ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)) -
          ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) +
          ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε)) /
        (Real.sqrt Real.pi * Real.exp (-(u_a + u_b) / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) := by
  have hab : a < b := hac.trans hcb
  rw [viscousPotentialR_def, viscousNumS_region4 hcb hbx hxd, viscousDenom_region45 hab hbx]

/-- Explicit representation of `viscousPotentialR` in Region 5 (`a < c < b < d < x`). -/
theorem viscousPotentialR_region5 {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hdx : d < x) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      (Real.sqrt Real.pi * (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) +
          ρ_c * paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)) -
          ρ_c * paperErfc (|x - c| / Real.sqrt (2 * t * ε)) * Real.exp (-u_a / ε) -
          ρ_d * paperErfc (|x - d| / Real.sqrt (2 * t * ε)) * Real.exp (-(u_a + u_b) / ε)) /
        (Real.sqrt Real.pi * Real.exp (-(u_a + u_b) / ε) +
          paperErfc (|x - a| / Real.sqrt (2 * t * ε)) * (1 - Real.exp (-u_a / ε)) +
          paperErfc (|x - b| / Real.sqrt (2 * t * ε)) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) := by
  have hab : a < b := hac.trans hcb
  have hbx : b < x := hbd.trans hdx
  rw [viscousPotentialR_def, viscousNumS_region5 hcb hbd hdx, viscousDenom_region45 hab hbx]

end ViscousPotentialRRegions

end Papers.arxiv_2209_07142

end
