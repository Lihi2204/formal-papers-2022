module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Wodecki, Pavel Strachota, Tomáš
   Oberhuber, Kateřina Škardová, Monika Balázsová, "Numerical Optimization of the Dirichlet
   Boundary Condition in the Phase Field Model with an Application to Pure Substance
   Solidification", arXiv:2208.13910, https://arxiv.org/abs/2208.13910, DOI:
   https://doi.org/10.1016/j.camwa.2023.06.007. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Order.IntermediateValue

/-!
# Allen–Cahn Cubic Reaction, Physicality Condition, and Diffuse Interface Profile

Formalization of the linear Allen–Cahn reaction term, the sharp three-root physicality
characterization from Section 3, and the 1D characteristic hyperbolic-tangent diffuse-interface
profile from Section 5 of Wodecki et al. (`PF-Adjoint1.tex`, `arXiv:2208.13910v1`):

- Cubic double-well derivative `doubleWellCubic z = z * (1 - z) * (z - 1 / 2)` and linear reaction
  term `linearReaction β ξ y_mt y ytilde`.
- Necessary and sufficient three-root physicality condition
  `β * ξ * (y - y_mt) ∈ (-√3 / 36, √3 / 36)`.
- One-dimensional diffuse-interface profile `diffuseInterfaceProfile x₀ ξ x =
  (1 / 2) * (1 - tanh ((x - x₀) / (2 * ξ)))`, its
  `(0, 1)` bounds, `±∞` spatial limits, `ξ → 0⁺` sharp-interface limits (`1` on `x < x₀`, `0` on
  `x₀ < x`), and exact stationary Allen–Cahn ODE `ξ² φ'' + 2 φ(1 - φ)(φ - 1/2) = 0`.

## Main declarations

* `Papers.arxiv_2208_13910.doubleWellCubic`: cubic bistable polynomial
  `z ↦ z * (1 - z) * (z - 1 / 2)`.
* `Papers.arxiv_2208_13910.linearReaction`: linear reaction term `f₀`.
* `Papers.arxiv_2208_13910.three_distinct_roots_doubleWellCubic_iff`,
  `Papers.arxiv_2208_13910.three_distinct_roots_linearReaction_iff`: sharp characterization of
  .
* `Papers.arxiv_2208_13910.diffuseInterfaceProfile`: 1D diffuse-interface transition profile.
* `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_sharp_solid`,
  `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_sharp_liquid`: sharp-interface limits
  as `ξ → 0⁺` on the solid (`x < x₀`) and liquid (`x₀ < x`) sides.
* `Papers.arxiv_2208_13910.diffuseInterfaceProfile_ode`: exact second-order stationary ODE
  satisfied by `diffuseInterfaceProfile`.

## Source correspondence

* , :
  `Papers.arxiv_2208_13910.linearReaction`,
  `Papers.arxiv_2208_13910.three_distinct_roots_linearReaction_iff`.
* :
  `Papers.arxiv_2208_13910.diffuseInterfaceProfile`,
  `Papers.arxiv_2208_13910.diffuseInterfaceProfile_mem_Ioo`,
  `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_atTop`,
  `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_atBot`,
  `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_sharp_solid`,
  `Papers.arxiv_2208_13910.tendsto_diffuseInterfaceProfile_sharp_liquid`,
  `Papers.arxiv_2208_13910.diffuseInterfaceProfile_ode`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2208_13910

section LinearReactionAndPhysicality

/-- The cubic double-well derivative `z * (1 - z) * (z - 1 / 2)` appearing in the Allen–Cahn
reaction term. -/
def doubleWellCubic (z : ℝ) : ℝ :=
  z * (1 - z) * (z - 1 / 2)

lemma doubleWellCubic_def :
    doubleWellCubic = fun z ↦ z * (1 - z) * (z - 1 / 2) := by rfl

@[simp, grind =]
lemma doubleWellCubic_apply (z : ℝ) :
    doubleWellCubic z = z * (1 - z) * (z - 1 / 2) := by rfl

/-- Centered form `doubleWellCubic (1 / 2 + w) = w / 4 - w ^ 3`. -/
lemma doubleWellCubic_half_add (w : ℝ) :
    doubleWellCubic (1 / 2 + w) = w / 4 - w ^ 3 := by
  simp only [doubleWellCubic_apply]
  ring

/-- Derivative of `doubleWellCubic` at `z`. -/
lemma hasDerivAt_doubleWellCubic (z : ℝ) :
    HasDerivAt doubleWellCubic (-(3 * z ^ 2 - 3 * z + 1 / 2)) z := by
  have h1 :=
    (((hasDerivAt_id' z).fun_mul ((hasDerivAt_const z 1).fun_sub (hasDerivAt_id' z))).fun_mul
      ((hasDerivAt_id' z).sub_const (1 / 2)))
  refine h1.congr_deriv ?_
  ring

/-- Linear reaction term
`f₀(y, ytilde; ξ) = ytilde * (1 - ytilde) * (ytilde - 1 / 2) - β * ξ * (y - y_mt)`. -/
def linearReaction (β ξ y_mt y ytilde : ℝ) : ℝ :=
  doubleWellCubic ytilde - β * ξ * (y - y_mt)

lemma linearReaction_def (β ξ y_mt : ℝ) :
    linearReaction β ξ y_mt = fun y ytilde ↦ doubleWellCubic ytilde - β * ξ * (y - y_mt) := by rfl

@[simp, grind =]
lemma linearReaction_apply (β ξ y_mt y ytilde : ℝ) :
    linearReaction β ξ y_mt y ytilde =
      ytilde * (1 - ytilde) * (ytilde - 1 / 2) - β * ξ * (y - y_mt) := by rfl

private lemma doubleWellCubic_neg_deriv_sign {z : ℝ}
    (hz : z < 1 / 2 - 1 / (2 * Real.sqrt 3) ∨ 1 / 2 + 1 / (2 * Real.sqrt 3) < z) :
    -(3 * z ^ 2 - 3 * z + 1 / 2) < 0 := by
  have hsq : (1 / (2 * Real.sqrt 3)) ^ 2 = (1 / 12 : ℝ) := by
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hdist : 1 / 12 < (z - 1 / 2) ^ 2 := by
    rw [← hsq]
    rcases hz with h | h
    · have hneg : 1 / (2 * Real.sqrt 3) < 1 / 2 - z := by linarith
      have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
      have hsq_lt : (1 / (2 * Real.sqrt 3)) ^ 2 < (1 / 2 - z) ^ 2 := by nlinarith
      linarith
    · have hpos1 : 1 / (2 * Real.sqrt 3) < z - 1 / 2 := by linarith
      have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
      nlinarith
  linarith

private lemma doubleWellCubic_strictAntiOn_left :
    StrictAntiOn doubleWellCubic (Iic (1 / 2 - 1 / (2 * Real.sqrt 3))) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ ?_
  · exact (continuous_id.mul (continuous_const.sub continuous_id) |>.mul
      (continuous_id.sub continuous_const)).continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_doubleWellCubic x).deriv]
    exact doubleWellCubic_neg_deriv_sign (Or.inl hx)

private lemma doubleWellCubic_strictAntiOn_right :
    StrictAntiOn doubleWellCubic (Ici (1 / 2 + 1 / (2 * Real.sqrt 3))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) ?_ ?_
  · exact (continuous_id.mul (continuous_const.sub continuous_id) |>.mul
      (continuous_id.sub continuous_const)).continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_doubleWellCubic x).deriv]
    exact doubleWellCubic_neg_deriv_sign (Or.inr hx)

private lemma doubleWellCubic_strictMonoOn_mid :
    StrictMonoOn doubleWellCubic
      (Icc (1 / 2 - 1 / (2 * Real.sqrt 3)) (1 / 2 + 1 / (2 * Real.sqrt 3))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact (continuous_id.mul (continuous_const.sub continuous_id) |>.mul
      (continuous_id.sub continuous_const)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_doubleWellCubic x).deriv]
    have hsq : (1 / (2 * Real.sqrt 3)) ^ 2 = (1 / 12 : ℝ) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlt1 : -(1 / (2 * Real.sqrt 3)) < x - 1 / 2 := by linarith [hx.1]
    have hlt2 : x - 1 / 2 < 1 / (2 * Real.sqrt 3) := by linarith [hx.2]
    have hdist : (x - 1 / 2) ^ 2 < 1 / 12 := by
      rw [← hsq]
      nlinarith [abs_lt.mpr ⟨hlt1, hlt2⟩, abs_nonneg (x - 1 / 2)]
    linarith

private lemma doubleWellCubic_crit_minus :
    doubleWellCubic (1 / 2 - 1 / (2 * Real.sqrt 3)) = -(Real.sqrt 3 / 36) := by
  have h1 : 1 / 2 - 1 / (2 * Real.sqrt 3) = 1 / 2 + (-(1 / (2 * Real.sqrt 3))) := by ring
  rw [h1, doubleWellCubic_half_add]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  nlinarith [hsq]

private lemma doubleWellCubic_crit_plus :
    doubleWellCubic (1 / 2 + 1 / (2 * Real.sqrt 3)) = Real.sqrt 3 / 36 := by
  rw [doubleWellCubic_half_add]
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  nlinarith [hsq]

/-- **Physicality three-root equivalence**: the cubic equation `z(1 - z)(z - 1/2) = c` admits
three distinct real roots if and only if `c ∈ (-√3 / 36, √3 / 36)`. -/
theorem three_distinct_roots_doubleWellCubic_iff (c : ℝ) :
    (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      doubleWellCubic r₁ = c ∧ doubleWellCubic r₂ = c ∧ doubleWellCubic r₃ = c) ↔
      c ∈ Ioo (-(Real.sqrt 3 / 36)) (Real.sqrt 3 / 36) := by
  set z_m : ℝ := 1 / 2 - 1 / (2 * Real.sqrt 3)
  set z_p : ℝ := 1 / 2 + 1 / (2 * Real.sqrt 3)
  have hz_lt : z_m < z_p := by
    have hpos : 0 < 1 / (2 * Real.sqrt 3) := by positivity
    linarith
  have hcont : Continuous doubleWellCubic :=
    continuous_id.mul (continuous_const.sub continuous_id) |>.mul
      (continuous_id.sub continuous_const)
  constructor
  · rintro ⟨r₁, r₂, r₃, h12, h23, hr1, hr2, hr3⟩
    have hno_two_in_left : ¬ r₂ ≤ z_m := by
      intro hr2_le
      have hr1_lt : r₁ < z_m := h12.trans_le hr2_le
      exact (doubleWellCubic_strictAntiOn_left hr1_lt.le hr2_le h12).ne (hr1.trans hr2.symm).symm
    have hno_two_in_right : ¬ z_p ≤ r₂ := by
      intro hr2_ge
      have hz_lt3 : z_p < r₃ := hr2_ge.trans_lt h23
      exact (doubleWellCubic_strictAntiOn_right hr2_ge hz_lt3.le h23).ne (hr2.trans hr3.symm).symm
    have hr2_mem : r₂ ∈ Ioo z_m z_p := ⟨not_le.mp hno_two_in_left, not_le.mp hno_two_in_right⟩
    have hlo : -(Real.sqrt 3 / 36) < c := by
      rw [← doubleWellCubic_crit_minus, ← hr2]
      exact doubleWellCubic_strictMonoOn_mid (left_mem_Icc.mpr hz_lt.le)
        ⟨hr2_mem.1.le, hr2_mem.2.le⟩ hr2_mem.1
    have hhi : c < Real.sqrt 3 / 36 := by
      rw [← doubleWellCubic_crit_plus, ← hr2]
      exact doubleWellCubic_strictMonoOn_mid ⟨hr2_mem.1.le, hr2_mem.2.le⟩
        (right_mem_Icc.mpr hz_lt.le) hr2_mem.2
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have hlarge_neg : ∃ a : ℝ, a < z_m ∧ c < doubleWellCubic a := by
      let M : ℝ := max (|c| + 2) 2
      refine ⟨1 / 2 - M, ?_, ?_⟩
      · have hpos : 1 / (2 * Real.sqrt 3) < 1 := by
          have hs : (1 : ℝ) < 2 * Real.sqrt 3 := by
            have : (1 : ℝ) < Real.sqrt 3 := by
              rw [Real.lt_sqrt (by norm_num)]
              norm_num
            linarith
          exact (div_lt_one (by positivity)).mpr hs
        have hM : 2 ≤ M := le_max_right _ _
        dsimp only [z_m]
        linarith
      · have hM2 : 2 ≤ M := le_max_right _ _
        have hMc : |c| + 2 ≤ M := le_max_left _ _
        have heq : doubleWellCubic (1 / 2 - M) = doubleWellCubic (1 / 2 + (-M)) := by ring_nf
        rw [heq, doubleWellCubic_half_add]
        have hcub : M ^ 3 - M / 4 ≥ M := by nlinarith [sq_nonneg M]
        have hcb : c ≤ |c| := le_abs_self c
        linarith
    have hlarge_pos : ∃ b : ℝ, z_p < b ∧ doubleWellCubic b < c := by
      let M : ℝ := max (|c| + 2) 2
      refine ⟨1 / 2 + M, ?_, ?_⟩
      · have hpos : 1 / (2 * Real.sqrt 3) < 1 := by
          have hs : (1 : ℝ) < 2 * Real.sqrt 3 := by
            have : (1 : ℝ) < Real.sqrt 3 := by
              rw [Real.lt_sqrt (by norm_num)]
              norm_num
            linarith
          exact (div_lt_one (by positivity)).mpr hs
        have hM : 2 ≤ M := le_max_right _ _
        dsimp only [z_p]
        linarith
      · have hM2 : 2 ≤ M := le_max_right _ _
        have hMc : |c| + 2 ≤ M := le_max_left _ _
        rw [doubleWellCubic_half_add]
        have hcub : M ^ 3 - M / 4 ≥ M := by nlinarith [sq_nonneg M]
        have hcb : -|c| ≤ c := neg_abs_le c
        linarith
    obtain ⟨a, ha_lt, ha_gt⟩ := hlarge_neg
    obtain ⟨b, hb_gt, hb_lt⟩ := hlarge_pos
    have hc_mem_left : c ∈ Icc (doubleWellCubic z_m) (doubleWellCubic a) := by
      rw [doubleWellCubic_crit_minus]
      exact ⟨hlo.le, ha_gt.le⟩
    obtain ⟨r₁, hr1_mem, hr1_eq⟩ :=
      intermediate_value_Icc' ha_lt.le hcont.continuousOn hc_mem_left
    have hc_mem_mid : c ∈ Icc (doubleWellCubic z_m) (doubleWellCubic z_p) := by
      rw [doubleWellCubic_crit_minus, doubleWellCubic_crit_plus]
      exact ⟨hlo.le, hhi.le⟩
    obtain ⟨r₂, hr2_mem, hr2_eq⟩ :=
      intermediate_value_Icc hz_lt.le hcont.continuousOn hc_mem_mid
    have hc_mem_right : c ∈ Icc (doubleWellCubic b) (doubleWellCubic z_p) := by
      rw [doubleWellCubic_crit_plus]
      exact ⟨hb_lt.le, hhi.le⟩
    obtain ⟨r₃, hr3_mem, hr3_eq⟩ :=
      intermediate_value_Icc' hb_gt.le hcont.continuousOn hc_mem_right
    have hr1_ne_zm : r₁ ≠ z_m := by
      intro h; rw [h, doubleWellCubic_crit_minus] at hr1_eq; linarith
    have hr2_ne_zm : r₂ ≠ z_m := by
      intro h; rw [h, doubleWellCubic_crit_minus] at hr2_eq; linarith
    have hr2_ne_zp : r₂ ≠ z_p := by
      intro h; rw [h, doubleWellCubic_crit_plus] at hr2_eq; linarith
    have hr3_ne_zp : r₃ ≠ z_p := by
      intro h; rw [h, doubleWellCubic_crit_plus] at hr3_eq; linarith
    have h12 : r₁ < r₂ :=
      (lt_of_le_of_ne hr1_mem.2 hr1_ne_zm).trans (lt_of_le_of_ne hr2_mem.1 hr2_ne_zm.symm)
    have h23 : r₂ < r₃ :=
      (lt_of_le_of_ne hr2_mem.2 hr2_ne_zp).trans (lt_of_le_of_ne hr3_mem.1 hr3_ne_zp.symm)
    exact ⟨r₁, r₂, r₃, h12, h23, hr1_eq, hr2_eq, hr3_eq⟩

/-- **Linear reaction physicality condition**:
`linearReaction β ξ y_mt y ytilde = 0` has three distinct real roots in `ytilde` if and only if
`β * ξ * (y - y_mt) ∈ (-√3 / 36, √3 / 36)`. -/
theorem three_distinct_roots_linearReaction_iff (β ξ y_mt y : ℝ) :
    (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      linearReaction β ξ y_mt y r₁ = 0 ∧
      linearReaction β ξ y_mt y r₂ = 0 ∧
      linearReaction β ξ y_mt y r₃ = 0) ↔
      β * ξ * (y - y_mt) ∈ Ioo (-(Real.sqrt 3 / 36)) (Real.sqrt 3 / 36) := by
  have hiff : ∀ r, linearReaction β ξ y_mt y r = 0 ↔
      doubleWellCubic r = β * ξ * (y - y_mt) := fun r ↦ by
    simp only [linearReaction_apply, doubleWellCubic_apply, sub_eq_zero]
  simp_rw [hiff]
  exact three_distinct_roots_doubleWellCubic_iff (β * ξ * (y - y_mt))

end LinearReactionAndPhysicality

section DiffuseInterfaceProfile

/-- Characteristic 1D diffuse-interface transition profile:
`φ(x) = (1 / 2) * (1 - tanh ((x - x₀) / (2 * ξ)))`. -/
def diffuseInterfaceProfile (x₀ ξ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.tanh ((x - x₀) / (2 * ξ)))

lemma diffuseInterfaceProfile_def (x₀ ξ : ℝ) :
    diffuseInterfaceProfile x₀ ξ = fun x ↦ (1 / 2 : ℝ) * (1 - Real.tanh ((x - x₀) / (2 * ξ))) := by
  rfl

@[simp, grind =]
lemma diffuseInterfaceProfile_apply (x₀ ξ x : ℝ) :
    diffuseInterfaceProfile x₀ ξ x = (1 / 2 : ℝ) * (1 - Real.tanh ((x - x₀) / (2 * ξ))) := by rfl

private lemma tanh_eq_sub_div_add (t : ℝ) :
    Real.tanh t = (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

private lemma one_sub_tanh_eq (t : ℝ) :
    1 - Real.tanh t = 2 * Real.exp (-t) / (Real.exp t + Real.exp (-t)) := by
  rw [tanh_eq_sub_div_add]
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  field_simp [hpos.ne']
  ring

private lemma one_add_tanh_eq (t : ℝ) :
    1 + Real.tanh t = 2 * Real.exp t / (Real.exp t + Real.exp (-t)) := by
  rw [tanh_eq_sub_div_add]
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  field_simp [hpos.ne']
  ring

private lemma hasDerivAt_tanh (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh_ne).congr_deriv ?_
  dsimp only
  field_simp [hcosh_ne]

/-- At the interface `x = x₀`, `diffuseInterfaceProfile x₀ ξ x₀ = 1 / 2`. -/
theorem diffuseInterfaceProfile_at_interface (x₀ ξ : ℝ) :
    diffuseInterfaceProfile x₀ ξ x₀ = 1 / 2 := by
  simp [diffuseInterfaceProfile_apply, Real.tanh_zero]

/-- Everywhere on `ℝ`, `diffuseInterfaceProfile x₀ ξ x` takes values strictly inside `(0, 1)`. -/
theorem diffuseInterfaceProfile_mem_Ioo (x₀ ξ x : ℝ) :
    diffuseInterfaceProfile x₀ ξ x ∈ Ioo 0 1 := by
  rw [diffuseInterfaceProfile_apply]
  set t := (x - x₀) / (2 * ξ)
  have h1 : 0 < 1 - Real.tanh t := by
    rw [one_sub_tanh_eq]
    positivity
  have h2 : 1 - Real.tanh t < 2 := by
    have hadd : 0 < 1 + Real.tanh t := by
      rw [one_add_tanh_eq]
      positivity
    linarith
  exact ⟨by linarith, by linarith⟩

/-- On the solid side `x < x₀` (`0 < ξ`), `diffuseInterfaceProfile x₀ ξ x > 1 / 2`. -/
theorem diffuseInterfaceProfile_gt_half_iff {x₀ ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    1 / 2 < diffuseInterfaceProfile x₀ ξ x ↔ x < x₀ := by
  rw [diffuseInterfaceProfile_apply]
  set t := (x - x₀) / (2 * ξ)
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have ht_neg : Real.tanh t < 0 ↔ t < 0 := by
    rw [tanh_eq_sub_div_add, div_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h1, _⟩)
      · linarith
      · have hexp : Real.exp t < Real.exp (-t) := sub_neg.mp h1
        linarith [Real.exp_lt_exp.mp hexp]
    · intro ht
      exact Or.inr ⟨sub_neg.mpr (Real.exp_lt_exp.mpr (by linarith)), hpos⟩
  have hlt : 1 / 2 < (1 / 2 : ℝ) * (1 - Real.tanh t) ↔ Real.tanh t < 0 := by
    constructor <;> intro h <;> linarith
  have hx : t < 0 ↔ x < x₀ := by
    dsimp only [t]
    rw [div_lt_iff₀ (by positivity), zero_mul, sub_neg]
  exact hlt.trans (ht_neg.trans hx)

/-- On the liquid side `x₀ < x` (`0 < ξ`), `diffuseInterfaceProfile x₀ ξ x < 1 / 2`. -/
theorem diffuseInterfaceProfile_lt_half_iff {x₀ ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) :
    diffuseInterfaceProfile x₀ ξ x < 1 / 2 ↔ x₀ < x := by
  rw [diffuseInterfaceProfile_apply]
  set t := (x - x₀) / (2 * ξ)
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have ht_pos : 0 < Real.tanh t ↔ 0 < t := by
    rw [tanh_eq_sub_div_add, div_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h⟩)
      · have hexp : Real.exp (-t) < Real.exp t := sub_pos.mp h1
        linarith [Real.exp_lt_exp.mp hexp]
      · linarith
    · intro ht
      exact Or.inl ⟨sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)), hpos⟩
  have hlt : (1 / 2 : ℝ) * (1 - Real.tanh t) < 1 / 2 ↔ 0 < Real.tanh t := by
    constructor <;> intro h <;> linarith
  have hx : 0 < t ↔ x₀ < x := by
    dsimp only [t]
    rw [lt_div_iff₀ (by positivity), zero_mul, sub_pos]
  exact hlt.trans (ht_pos.trans hx)

private lemma diffuseInterfaceProfile_eq_inv_exp {x₀ ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    diffuseInterfaceProfile x₀ ξ x = 1 / (Real.exp ((x - x₀) / ξ) + 1) := by
  rw [diffuseInterfaceProfile_apply, one_sub_tanh_eq]
  set t := (x - x₀) / (2 * ξ)
  have hpos : 0 < Real.exp t + Real.exp (-t) := by positivity
  have h2t : Real.exp ((x - x₀) / ξ) = Real.exp t * Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [t]
    field_simp [hξ]
    ring
  have hmul : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : Real.exp ((x - x₀) / ξ) + 1 ≠ 0 := by positivity
  field_simp [hpos.ne', hne]
  rw [h2t]
  calc Real.exp (-t) * (Real.exp t * Real.exp t + 1)
      = (Real.exp t * Real.exp (-t)) * Real.exp t + Real.exp (-t) := by ring
    _ = Real.exp t + Real.exp (-t) := by rw [hmul, one_mul]

/-- Far in the liquid region (`x → +∞`, `0 < ξ`), `diffuseInterfaceProfile x₀ ξ x → 0`. -/
theorem tendsto_diffuseInterfaceProfile_atTop {x₀ ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (diffuseInterfaceProfile x₀ ξ) atTop (𝓝 0) := by
  have heq : diffuseInterfaceProfile x₀ ξ =
      fun x ↦ (Real.exp ((x - x₀) / ξ) + 1)⁻¹ := by
    ext x
    rw [diffuseInterfaceProfile_eq_inv_exp hξ.ne', one_div]
  rw [heq]
  have hsub : Tendsto (fun x : ℝ ↦ x - x₀) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_id : Tendsto id atTop atTop).atTop_add tendsto_const_nhds
  have hlin : Tendsto (fun x : ℝ ↦ (x - x₀) / ξ) atTop atTop :=
    hsub.atTop_div_const hξ
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp ((x - x₀) / ξ) + 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds
  exact tendsto_inv_atTop_zero.comp hexp

/-- Far in the solid region (`x → -∞`, `0 < ξ`), `diffuseInterfaceProfile x₀ ξ x → 1`. -/
theorem tendsto_diffuseInterfaceProfile_atBot {x₀ ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (diffuseInterfaceProfile x₀ ξ) atBot (𝓝 1) := by
  have heq : diffuseInterfaceProfile x₀ ξ =
      fun x ↦ (Real.exp ((x - x₀) / ξ) + 1)⁻¹ := by
    ext x
    rw [diffuseInterfaceProfile_eq_inv_exp hξ.ne', one_div]
  rw [heq]
  have hsub : Tendsto (fun x : ℝ ↦ x - x₀) atBot atBot := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_id : Tendsto id atBot atBot).atBot_add tendsto_const_nhds
  have hlin : Tendsto (fun x : ℝ ↦ (x - x₀) / ξ) atBot atBot :=
    hsub.atBot_div_const hξ
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp ((x - x₀) / ξ) + 1) atBot (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp hlin).add tendsto_const_nhds
  simpa only [zero_add, inv_one] using hexp.inv₀ (by norm_num)

/-- Sharp-interface limit on the liquid side (`x₀ < x`): as `ξ → 0⁺`,
`diffuseInterfaceProfile x₀ ξ x → 0`. -/
theorem tendsto_diffuseInterfaceProfile_sharp_liquid {x₀ x : ℝ} (hx : x₀ < x) :
    Tendsto (fun ξ ↦ diffuseInterfaceProfile x₀ ξ x) (𝓝[>] 0) (𝓝 0) := by
  have hev : (fun ξ ↦ diffuseInterfaceProfile x₀ ξ x) =ᶠ[𝓝[>] 0]
      fun ξ ↦ (Real.exp ((x - x₀) * ξ⁻¹) + 1)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
    rw [diffuseInterfaceProfile_eq_inv_exp hξ.ne', one_div, div_eq_mul_inv]
  have hmul : Tendsto (fun ξ : ℝ ↦ (x - x₀) * ξ⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hx) tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp ((x - x₀) * ξ⁻¹) + 1) (𝓝[>] 0) atTop :=
    (Real.tendsto_exp_atTop.comp hmul).atTop_add tendsto_const_nhds
  exact (tendsto_inv_atTop_zero.comp hexp).congr' hev.symm

/-- Sharp-interface limit on the solid side (`x < x₀`): as `ξ → 0⁺`,
`diffuseInterfaceProfile x₀ ξ x → 1`. -/
theorem tendsto_diffuseInterfaceProfile_sharp_solid {x₀ x : ℝ} (hx : x < x₀) :
    Tendsto (fun ξ ↦ diffuseInterfaceProfile x₀ ξ x) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ξ ↦ diffuseInterfaceProfile x₀ ξ x) =ᶠ[𝓝[>] 0]
      fun ξ ↦ (Real.exp (-((x₀ - x) * ξ⁻¹)) + 1)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ξ (hξ : 0 < ξ)
    rw [diffuseInterfaceProfile_eq_inv_exp hξ.ne', one_div, div_eq_mul_inv]
    congr 2; ring
  have hmul : Tendsto (fun ξ : ℝ ↦ (x₀ - x) * ξ⁻¹) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (sub_pos.mpr hx) tendsto_inv_nhdsGT_zero
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (-((x₀ - x) * ξ⁻¹)) + 1) (𝓝[>] 0) (𝓝 (0 + 1)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hmul)).add tendsto_const_nhds
  exact (by simpa only [zero_add, inv_one] using hexp.inv₀ (by norm_num) :
    Tendsto (fun ξ : ℝ ↦ (Real.exp (-((x₀ - x) * ξ⁻¹)) + 1)⁻¹) (𝓝[>] 0) (𝓝 1)).congr' hev.symm

/-- Exact first derivative of `diffuseInterfaceProfile`:
`φ'(x) = -(1 / ξ) * φ(x) * (1 - φ(x))`. -/
theorem hasDerivAt_diffuseInterfaceProfile {x₀ ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    HasDerivAt (diffuseInterfaceProfile x₀ ξ)
      (-(1 / ξ) * diffuseInterfaceProfile x₀ ξ x *
        (1 - diffuseInterfaceProfile x₀ ξ x)) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - x₀) / (2 * ξ)) (1 / (2 * ξ)) x := by
    simpa only [one_div] using ((hasDerivAt_id' x).sub_const x₀).div_const (2 * ξ)
  have htanh : HasDerivAt (fun s : ℝ ↦ Real.tanh ((s - x₀) / (2 * ξ)))
      ((1 - Real.tanh ((x - x₀) / (2 * ξ)) ^ 2) * (1 / (2 * ξ))) x :=
    (hasDerivAt_tanh _).comp x hlin
  have hφ : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - Real.tanh ((s - x₀) / (2 * ξ))))
      ((1 / 2 : ℝ) * -((1 - Real.tanh ((x - x₀) / (2 * ξ)) ^ 2) * (1 / (2 * ξ)))) x :=
    (htanh.const_sub 1).const_mul (1 / 2 : ℝ)
  refine hφ.congr_deriv ?_
  simp only [diffuseInterfaceProfile_apply]
  field_simp [hξ]
  ring

/-- **Exact 1D diffuse-interface stationary ODE**: for any interface position `x₀` and thickness
`ξ ≠ 0`, `φ(x) = (1/2) * (1 - tanh ((x - x₀) / (2 * ξ)))` solves the equilibrium Allen–Cahn
equation `ξ² φ''(x) + 2 φ(x)(1 - φ(x))(φ(x) - 1/2) = 0`. -/
theorem diffuseInterfaceProfile_ode {x₀ ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) :
    ξ ^ 2 * deriv (deriv (diffuseInterfaceProfile x₀ ξ)) x +
      2 * doubleWellCubic (diffuseInterfaceProfile x₀ ξ x) = 0 := by
  have hderiv_eq : deriv (diffuseInterfaceProfile x₀ ξ) =
      fun s ↦ -(1 / ξ) * diffuseInterfaceProfile x₀ ξ s *
        (1 - diffuseInterfaceProfile x₀ ξ s) := by
    ext s
    exact (hasDerivAt_diffuseInterfaceProfile hξ s).deriv
  rw [hderiv_eq]
  have hd : HasDerivAt (diffuseInterfaceProfile x₀ ξ)
      (-(1 / ξ) * diffuseInterfaceProfile x₀ ξ x *
        (1 - diffuseInterfaceProfile x₀ ξ x)) x :=
    hasDerivAt_diffuseInterfaceProfile hξ x
  have h2 : HasDerivAt
      (fun s ↦ -(1 / ξ) * diffuseInterfaceProfile x₀ ξ s *
        (1 - diffuseInterfaceProfile x₀ ξ s))
      ((-(1 / ξ) * (-(1 / ξ) * diffuseInterfaceProfile x₀ ξ x *
        (1 - diffuseInterfaceProfile x₀ ξ x))) * (1 - diffuseInterfaceProfile x₀ ξ x) +
        (-(1 / ξ) * diffuseInterfaceProfile x₀ ξ x) *
          (-( -(1 / ξ) * diffuseInterfaceProfile x₀ ξ x *
            (1 - diffuseInterfaceProfile x₀ ξ x)))) x :=
    (hd.const_mul (-(1 / ξ))).mul (hd.const_sub 1)
  rw [h2.deriv, doubleWellCubic_apply]
  field_simp [hξ]
  ring

end DiffuseInterfaceProfile

end Papers.arxiv_2208_13910
