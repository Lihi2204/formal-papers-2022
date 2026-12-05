module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# The $sG^2$ Model, BPS-Impurity Bound, and Exact `phiAKK` Family

This module formalizes the first part of Section 3 of Adam–Oles–Romanczukiewicz–Wereszczynski,
"Moduli space with a boundary" (`arXiv:2210.09068v1`):

1. **The sine-Gordon squared ($sG^2$) model**: the potential `potentialSG2`, prepotential
   `prepotentialSG2`, static kink `kinkSG2`, antikink `antikinkSG2` (and the signed branch
   `antikinkSG2Neg`), power-law fat-tail asymptotics, kink energy/metric integrals, and a
   sign-branch discrepancy note for the printed kink/antikink formula.
2. **The general BPS-impurity model**: Lagrangian and energy densities, pointwise and integral
   Bogomol'nyi bounds with topological-sector reduction and saturation characterization, the
   second-order Euler–Lagrange equation, implication from Bogomol'nyi to Euler–Lagrange, the
   variational identity, and the unit-impurity reduction.
3. **The exact $sG^2$ BPS-impurity family `phiAKK`**: smoothness, range `(0, 2π)`, evenness,
   monotonicity in `x` and `a`, asymptotic limits at `±∞` and uniform vacuum limit as `a → -∞`,
   Bogomol'nyi and Euler–Lagrange satisfaction, vanishing static energy, vacuum isolation, and
   global ODE uniqueness / exhaustiveness.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace Papers.arxiv_2210_09068

/-! ### Part 1: The Sine-Gordon Squared ($sG^2$) Model -/

/-- The $sG^2$ prepotential `1 - cos φ`. -/
noncomputable def prepotentialSG2 (φ : ℝ) : ℝ :=
  1 - Real.cos φ

/-- Definitional equality for `prepotentialSG2`. -/
theorem prepotentialSG2_def : prepotentialSG2 = fun φ ↦ 1 - Real.cos φ := by rfl

/-- Evaluation of `prepotentialSG2`. -/
@[simp]
theorem prepotentialSG2_apply (φ : ℝ) : prepotentialSG2 φ = 1 - Real.cos φ := by rfl

/-- The $sG^2$ prepotential is everywhere nonnegative. -/
theorem prepotentialSG2_nonneg (φ : ℝ) : 0 ≤ prepotentialSG2 φ := by
  rw [prepotentialSG2_apply]
  linarith [Real.cos_le_one φ]

/-- Half-angle formula `1 - cos φ = 2 * sin (φ / 2) ^ 2` for `prepotentialSG2`. -/
theorem prepotentialSG2_eq_two_mul_sin_sq (φ : ℝ) :
    prepotentialSG2 φ = 2 * Real.sin (φ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (φ / 2)
  have h2 := Real.cos_sq_add_sin_sq (φ / 2)
  have h3 : 2 * (φ / 2) = φ := mul_div_cancel₀ φ two_ne_zero
  rw [prepotentialSG2_apply]
  rw [h3] at h1
  linarith

/-- Periodicity of `prepotentialSG2` under `φ ↦ φ + 2 * π`. -/
theorem prepotentialSG2_add_two_pi (φ : ℝ) :
    prepotentialSG2 (φ + 2 * Real.pi) = prepotentialSG2 φ := by
  simp [Real.cos_add_two_pi]

/-- Zeros of `prepotentialSG2` are the integer multiples of `2 * π`. -/
theorem prepotentialSG2_eq_zero_iff (φ : ℝ) :
    prepotentialSG2 φ = 0 ↔ ∃ k : ℤ, φ = 2 * (k : ℝ) * Real.pi := by
  rw [prepotentialSG2_apply, sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.symm.trans (by ring)⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

/-- Derivative of `prepotentialSG2`. -/
theorem hasDerivAt_prepotentialSG2 (φ : ℝ) :
    HasDerivAt prepotentialSG2 (Real.sin φ) φ := by
  rw [prepotentialSG2_def]
  convert (hasDerivAt_const φ (1 : ℝ)).sub (Real.hasDerivAt_cos φ) using 1
  simp

/-- Continuity of `prepotentialSG2`. -/
@[continuity, fun_prop]
theorem continuous_prepotentialSG2 : Continuous prepotentialSG2 := by
  rw [prepotentialSG2_def]
  fun_prop

/-- Smoothness of `prepotentialSG2`. -/
@[fun_prop]
theorem contDiff_prepotentialSG2 {n : WithTop ℕ∞} : ContDiff ℝ n prepotentialSG2 := by
  rw [prepotentialSG2_def]
  exact contDiff_const.sub Real.contDiff_cos

/-- The $sG^2$ potential `(1 / 2) * (1 - cos φ) ^ 2`. -/
noncomputable def potentialSG2 (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - Real.cos φ) ^ 2

/-- Definitional equality for `potentialSG2`. -/
theorem potentialSG2_def : potentialSG2 = fun φ ↦ (1 / 2 : ℝ) * (1 - Real.cos φ) ^ 2 := by
  rfl

/-- Evaluation of `potentialSG2`. -/
@[simp]
theorem potentialSG2_apply (φ : ℝ) :
    potentialSG2 φ = (1 / 2 : ℝ) * (1 - Real.cos φ) ^ 2 := by rfl

/-- Relation `potentialSG2 φ = (1 / 2) * prepotentialSG2 φ ^ 2`. -/
theorem potentialSG2_eq_half_prepotential_sq (φ : ℝ) :
    potentialSG2 φ = (1 / 2 : ℝ) * prepotentialSG2 φ ^ 2 := by
  simp

/-- The $sG^2$ potential is everywhere nonnegative. -/
theorem potentialSG2_nonneg (φ : ℝ) : 0 ≤ potentialSG2 φ := by
  rw [potentialSG2_apply]
  positivity

/-- Periodicity of `potentialSG2` under `φ ↦ φ + 2 * π`. -/
theorem potentialSG2_add_two_pi (φ : ℝ) :
    potentialSG2 (φ + 2 * Real.pi) = potentialSG2 φ := by
  simp [Real.cos_add_two_pi]

/-- Vacua of `potentialSG2` are the integer multiples of `2 * π`. -/
theorem potentialSG2_eq_zero_iff (φ : ℝ) :
    potentialSG2 φ = 0 ↔ ∃ k : ℤ, φ = 2 * (k : ℝ) * Real.pi := by
  rw [potentialSG2_eq_half_prepotential_sq, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, ne_eq, not_false_eq_true,
    pow_eq_zero_iff]
  exact prepotentialSG2_eq_zero_iff φ

/-- Lagrangian density of the $sG^2$ scalar field theory. -/
noncomputable def lagrangianSG2Density (φt φx φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - potentialSG2 φ

/-- Definitional equality for `lagrangianSG2Density`. -/
theorem lagrangianSG2Density_def :
    lagrangianSG2Density =
      fun φt φx φ ↦ (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - potentialSG2 φ := by rfl

/-- Evaluation of `lagrangianSG2Density`. -/
@[simp]
theorem lagrangianSG2Density_apply (φt φx φ : ℝ) :
    lagrangianSG2Density φt φx φ =
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - potentialSG2 φ := by rfl

/-- The static $sG^2$ kink solution centered at `a`, interpolating from `0` to `2 * π`. -/
noncomputable def kinkSG2 (a x : ℝ) : ℝ :=
  Real.pi + 2 * Real.arctan (x - a)

/-- Definitional equality for `kinkSG2`. -/
theorem kinkSG2_def : kinkSG2 = fun a x ↦ Real.pi + 2 * Real.arctan (x - a) := by rfl

/-- Evaluation of `kinkSG2`. -/
@[simp]
theorem kinkSG2_apply (a x : ℝ) : kinkSG2 a x = Real.pi + 2 * Real.arctan (x - a) := by rfl

/-- The static $sG^2$ antikink solution in the fundamental domain `(0, 2 * π)`. -/
noncomputable def antikinkSG2 (a x : ℝ) : ℝ :=
  Real.pi - 2 * Real.arctan (x - a)

/-- Definitional equality for `antikinkSG2`. -/
theorem antikinkSG2_def : antikinkSG2 = fun a x ↦ Real.pi - 2 * Real.arctan (x - a) := by rfl

/-- Evaluation of `antikinkSG2`. -/
@[simp]
theorem antikinkSG2_apply (a x : ℝ) :
    antikinkSG2 a x = Real.pi - 2 * Real.arctan (x - a) := by rfl

/-- The negated branch `-(π + 2 * arctan (x - a))` from the printed kink/antikink formula. -/
noncomputable def antikinkSG2Neg (a x : ℝ) : ℝ :=
  -(Real.pi + 2 * Real.arctan (x - a))

/-- Definitional equality for `antikinkSG2Neg`. -/
theorem antikinkSG2Neg_def :
    antikinkSG2Neg = fun a x ↦ -(Real.pi + 2 * Real.arctan (x - a)) := by rfl

/-- Evaluation of `antikinkSG2Neg`. -/
@[simp]
theorem antikinkSG2Neg_apply (a x : ℝ) :
    antikinkSG2Neg a x = -(Real.pi + 2 * Real.arctan (x - a)) := by rfl

/-- `kinkSG2 a x` stays strictly in `(0, 2 * π)`. -/
theorem kinkSG2_mem_Ioo (a x : ℝ) : kinkSG2 a x ∈ Ioo 0 (2 * Real.pi) := by
  have h := Real.arctan_mem_Ioo (x - a)
  rw [kinkSG2_apply]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `antikinkSG2 a x` stays strictly in `(0, 2 * π)`. -/
theorem antikinkSG2_mem_Ioo (a x : ℝ) : antikinkSG2 a x ∈ Ioo 0 (2 * Real.pi) := by
  have h := Real.arctan_mem_Ioo (x - a)
  rw [antikinkSG2_apply]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem one_sub_cos_pi_add_two_arctan (u : ℝ) :
    1 - Real.cos (Real.pi + 2 * Real.arctan u) = 2 / (1 + u ^ 2) := by
  rw [add_comm, Real.cos_add_pi, Real.cos_two_mul, Real.cos_sq_arctan u]
  ring

/-- Explicit derivative of `kinkSG2 a`. -/
theorem hasDerivAt_kinkSG2_explicit (a x : ℝ) :
    HasDerivAt (kinkSG2 a) (2 / (1 + (x - a) ^ 2)) x := by
  rw [kinkSG2_def]
  have h : HasDerivAt (fun y ↦ Real.pi + 2 * Real.arctan (y - a))
      (0 + 2 * (1 / (1 + (x - a) ^ 2) * 1)) x :=
    (hasDerivAt_const x Real.pi).add
      ((((hasDerivAt_id x).sub_const a).arctan).const_mul 2)
  convert h using 1
  ring

/-- `kinkSG2 a` satisfies the `+` Bogomol'nyi equation `φ' = 1 - cos φ`. -/
theorem hasDerivAt_kinkSG2 (a x : ℝ) :
    HasDerivAt (kinkSG2 a) (1 - Real.cos (kinkSG2 a x)) x := by
  convert hasDerivAt_kinkSG2_explicit a x using 1
  rw [kinkSG2_apply, one_sub_cos_pi_add_two_arctan]

/-- Derivative of `kinkSG2 a`. -/
theorem deriv_kinkSG2 (a x : ℝ) :
    deriv (kinkSG2 a) x = 1 - Real.cos (kinkSG2 a x) :=
  (hasDerivAt_kinkSG2 a x).deriv

/-- `antikinkSG2 a` satisfies the `-` Bogomol'nyi equation `φ' = -(1 - cos φ)`. -/
theorem hasDerivAt_antikinkSG2 (a x : ℝ) :
    HasDerivAt (antikinkSG2 a) (-(1 - Real.cos (antikinkSG2 a x))) x := by
  rw [antikinkSG2_def]
  have h1 : HasDerivAt (fun y ↦ Real.pi - 2 * Real.arctan (y - a))
      (0 - 2 * (1 / (1 + (x - a) ^ 2) * 1)) x :=
    (hasDerivAt_const x Real.pi).sub
      ((((hasDerivAt_id x).sub_const a).arctan).const_mul 2)
  have hcos : Real.cos (Real.pi - 2 * Real.arctan (x - a)) =
      Real.cos (Real.pi + 2 * Real.arctan (x - a)) := by
    rw [show Real.pi - 2 * Real.arctan (x - a) =
        -(Real.pi + 2 * Real.arctan (x - a)) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_neg]
  convert h1 using 1
  rw [hcos, one_sub_cos_pi_add_two_arctan]
  ring

/-- `antikinkSG2Neg a` satisfies the `-` Bogomol'nyi equation `φ' = -(1 - cos φ)`. -/
theorem hasDerivAt_antikinkSG2Neg (a x : ℝ) :
    HasDerivAt (antikinkSG2Neg a) (-(1 - Real.cos (antikinkSG2Neg a x))) x := by
  rw [antikinkSG2Neg_def]
  have h1 : HasDerivAt (fun y ↦ -(Real.pi + 2 * Real.arctan (y - a)))
      (-(0 + 2 * (1 / (1 + (x - a) ^ 2) * 1))) x :=
    ((hasDerivAt_const x Real.pi).add
      ((((hasDerivAt_id x).sub_const a).arctan).const_mul 2)).neg
  convert h1 using 1
  rw [Real.cos_neg, one_sub_cos_pi_add_two_arctan]
  ring

/-- `kinkSG2 a` tends to `2 * π` as `x → +∞`. -/
theorem tendsto_kinkSG2_atTop (a : ℝ) :
    Tendsto (kinkSG2 a) atTop (𝓝 (2 * Real.pi)) := by
  rw [kinkSG2_def]
  have harc : Tendsto (fun x ↦ Real.arctan (x - a)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
  have hlim : Tendsto (fun x ↦ Real.pi + 2 * Real.arctan (x - a)) atTop
      (𝓝 (Real.pi + 2 * (Real.pi / 2))) :=
    tendsto_const_nhds.add (harc.const_mul 2)
  convert hlim using 2
  ring

/-- `kinkSG2 a` tends to `0` as `x → -∞`. -/
theorem tendsto_kinkSG2_atBot (a : ℝ) :
    Tendsto (kinkSG2 a) atBot (𝓝 0) := by
  rw [kinkSG2_def]
  have harc : Tendsto (fun x ↦ Real.arctan (x - a)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_id.atBot_add (tendsto_const_nhds (x := -a)))
  have hlim : Tendsto (fun x ↦ Real.pi + 2 * Real.arctan (x - a)) atBot
      (𝓝 (Real.pi + 2 * (-(Real.pi / 2)))) :=
    tendsto_const_nhds.add (harc.const_mul 2)
  convert hlim using 2
  ring

/-- `antikinkSG2 a` tends to `0` as `x → +∞`. -/
theorem tendsto_antikinkSG2_atTop (a : ℝ) :
    Tendsto (antikinkSG2 a) atTop (𝓝 0) := by
  have heq : antikinkSG2 a = fun x ↦ 2 * Real.pi - kinkSG2 a x := by
    funext x
    simp [antikinkSG2_apply, kinkSG2_apply]
    ring
  rw [heq]
  have hlim : Tendsto (fun x ↦ 2 * Real.pi - kinkSG2 a x) atTop (𝓝 (2 * Real.pi - 2 * Real.pi)) :=
    tendsto_const_nhds.sub (tendsto_kinkSG2_atTop a)
  simpa using hlim

/-- `antikinkSG2 a` tends to `2 * π` as `x → -∞`. -/
theorem tendsto_antikinkSG2_atBot (a : ℝ) :
    Tendsto (antikinkSG2 a) atBot (𝓝 (2 * Real.pi)) := by
  have heq : antikinkSG2 a = fun x ↦ 2 * Real.pi - kinkSG2 a x := by
    funext x
    simp [antikinkSG2_apply, kinkSG2_apply]
    ring
  rw [heq]
  have hlim : Tendsto (fun x ↦ 2 * Real.pi - kinkSG2 a x) atBot (𝓝 (2 * Real.pi - 0)) :=
    tendsto_const_nhds.sub (tendsto_kinkSG2_atBot a)
  simpa using hlim

/-- `antikinkSG2Neg a` tends to `-2 * π` as `x → +∞`. -/
theorem tendsto_antikinkSG2Neg_atTop (a : ℝ) :
    Tendsto (antikinkSG2Neg a) atTop (𝓝 (-2 * Real.pi)) := by
  have heq : antikinkSG2Neg a = fun x ↦ -kinkSG2 a x := by
    funext x
    simp [antikinkSG2Neg_apply, kinkSG2_apply]
  rw [heq]
  convert (tendsto_kinkSG2_atTop a).neg using 2
  ring

/-- `antikinkSG2Neg a` tends to `0` as `x → -∞`. -/
theorem tendsto_antikinkSG2Neg_atBot (a : ℝ) :
    Tendsto (antikinkSG2Neg a) atBot (𝓝 0) := by
  have heq : antikinkSG2Neg a = fun x ↦ -kinkSG2 a x := by
    funext x
    simp [antikinkSG2Neg_apply, kinkSG2_apply]
  rw [heq]
  simpa using (tendsto_kinkSG2_atBot a).neg

private theorem tendsto_arctan_div_nhdsNE_zero :
    Tendsto (fun u : ℝ ↦ Real.arctan u / u) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.arctan 1 0 := by
    simpa using Real.hasDerivAt_arctan 0
  have hslope := hasDerivAt_iff_tendsto_slope.mp hd
  refine hslope.congr' (Eventually.of_forall fun u ↦ ?_)
  simp [slope_def_field, Real.arctan_zero]

/-- Fat-tail asymptotics of the centered $sG^2$ kink as `x → +∞`:
`x * (kinkSG2 0 x - 2 * π) → -2`. -/
theorem tendsto_kinkSG2_fatTail_atTop :
    Tendsto (fun x : ℝ ↦ x * (kinkSG2 0 x - 2 * Real.pi)) atTop (𝓝 (-2)) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact inv_ne_zero hx.ne'
  have hlim := (tendsto_arctan_div_nhdsNE_zero.comp hinv).const_mul (-2 : ℝ)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have harc := Real.arctan_inv_of_pos hx
  simp only [Function.comp_apply, kinkSG2_apply, sub_zero]
  have hxne : x ≠ 0 := hx.ne'
  have hsub : Real.pi + 2 * Real.arctan x - 2 * Real.pi = -2 * Real.arctan x⁻¹ := by linarith
  rw [hsub]
  field_simp [hxne]

/-- Fat-tail asymptotics of the centered $sG^2$ kink as `x → -∞`:
`x * kinkSG2 0 x → -2`. -/
theorem tendsto_kinkSG2_fatTail_atBot :
    Tendsto (fun x : ℝ ↦ x * kinkSG2 0 x) atBot (𝓝 (-2)) := by
  have hinv : Tendsto (fun x : ℝ ↦ x⁻¹) atBot (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atBot_zero ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    exact inv_ne_zero hx.ne
  have hlim := (tendsto_arctan_div_nhdsNE_zero.comp hinv).const_mul (-2 : ℝ)
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
  have harc := Real.arctan_inv_of_neg hx
  simp only [Function.comp_apply, kinkSG2_apply, sub_zero]
  have hxne : x ≠ 0 := hx.ne
  have hsum : Real.pi + 2 * Real.arctan x = -2 * Real.arctan x⁻¹ := by linarith
  rw [hsum]
  field_simp [hxne]

/-- Discrepancy witness for the printed sign choice: the negated branch `antikinkSG2Neg a`
never solves `+ (1 - cos φ)` because its derivative is strictly negative while `1 - cos φ ≥ 0`. -/
theorem erratum_antikinkSG2Neg_ne_kinkODE (a x : ℝ) :
    deriv (antikinkSG2Neg a) x ≠ 1 - Real.cos (antikinkSG2Neg a x) := by
  rw [(hasDerivAt_antikinkSG2Neg a x).deriv]
  have hpos : 0 < 1 - Real.cos (antikinkSG2Neg a x) := by
    rw [antikinkSG2Neg_apply, Real.cos_neg, one_sub_cos_pi_add_two_arctan]
    positivity
  linarith

/-- Discrepancy witness for the printed sign choice: `antikinkSG2Neg a` tends to `-2 * π` rather
than `2 * π` as `x → +∞`. -/
theorem erratum_antikinkSG2Neg_tendsto_ne_two_pi (a : ℝ) :
    ¬ Tendsto (antikinkSG2Neg a) atTop (𝓝 (2 * Real.pi)) := by
  intro h
  have heq : (-2 : ℝ) * Real.pi = 2 * Real.pi :=
    tendsto_nhds_unique (tendsto_antikinkSG2Neg_atTop a) h
  linarith [Real.pi_pos]

private theorem integrable_inv_one_add_sq_sq :
    Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹ ^ 2) := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) ?_
  filter_upwards with x
  have h1 : 1 ≤ 1 + x ^ 2 := le_add_of_nonneg_right (sq_nonneg x)
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hle : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hnn : 0 ≤ (1 + x ^ 2)⁻¹ := inv_nonneg.mpr hpos.le
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right hnn hle

private theorem integral_inv_one_add_sq_sq :
    ∫ x : ℝ, (1 + x ^ 2)⁻¹ ^ 2 = Real.pi / 2 := by
  let F : ℝ → ℝ := fun x ↦ (Real.arctan x + x / (1 + x ^ 2)) / 2
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1 + x ^ 2)⁻¹ ^ 2) x := by
    intro x
    have hpos : 1 + x ^ 2 ≠ 0 := by positivity
    have hden : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (0 + 2 * x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_pow 2 x) using 1
      ring
    have hq : HasDerivAt (fun y : ℝ ↦ y / (1 + y ^ 2))
        ((1 * (1 + x ^ 2) - x * (0 + 2 * x)) / (1 + x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div hden hpos
    have hsum := ((Real.hasDerivAt_arctan x).add hq).div_const 2
    convert hsum using 1
    field_simp [hpos]
    ring
  have hratio_top : Tendsto (fun x : ℝ ↦ x / (1 + x ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ / (x⁻¹ ^ 2 + 1)) atTop (𝓝 (0 / (0 ^ 2 + 1))) :=
      tendsto_inv_atTop_zero.div ((tendsto_inv_atTop_zero.pow 2).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := hx.ne'
    field_simp [hxne]
  have hratio_bot : Tendsto (fun x : ℝ ↦ x / (1 + x ^ 2)) atBot (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x⁻¹ / (x⁻¹ ^ 2 + 1)) atBot (𝓝 (0 / (0 ^ 2 + 1))) :=
      tendsto_inv_atBot_zero.div ((tendsto_inv_atBot_zero.pow 2).add tendsto_const_nhds)
        (by norm_num)
    rw [zero_div] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    have hxne : x ≠ 0 := hx.ne
    field_simp [hxne]
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 4))) := by
    have ha := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
    convert (ha.add hratio_bot).div_const 2 using 2
    ring
  have htop : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have ha := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    convert (ha.add hratio_top).div_const 2 using 2
    ring
  have hint := integral_of_hasDerivAt_of_tendsto hderiv integrable_inv_one_add_sq_sq hbot htop
  linarith

/-- Total squared derivative (canonical translational metric / kink mass) of `kinkSG2 a` is
`2 * π`. -/
theorem integral_deriv_sq_kinkSG2 (a : ℝ) :
    ∫ x : ℝ, deriv (kinkSG2 a) x ^ 2 = 2 * Real.pi := by
  have heq : (fun x : ℝ ↦ deriv (kinkSG2 a) x ^ 2) =
      fun x ↦ 4 * (1 + (x - a) ^ 2)⁻¹ ^ 2 := by
    funext x
    rw [(hasDerivAt_kinkSG2_explicit a x).deriv]
    ring
  rw [heq, integral_const_mul, integral_sub_right_eq_self (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ ^ 2) a,
    integral_inv_one_add_sq_sq]
  ring

/-- Total potential integral `∫ potentialSG2 (kinkSG2 a x)` is `π` (half the kink mass `2 * π`).
-/
theorem integral_potentialSG2_kinkSG2 (a : ℝ) :
    ∫ x : ℝ, potentialSG2 (kinkSG2 a x) = Real.pi := by
  have heq : (fun x : ℝ ↦ potentialSG2 (kinkSG2 a x)) =
      fun x ↦ (1 / 2 : ℝ) * deriv (kinkSG2 a) x ^ 2 := by
    funext x
    rw [potentialSG2_apply, deriv_kinkSG2]
  rw [heq, integral_const_mul, integral_deriv_sq_kinkSG2 a]
  ring

/-- Total static energy `∫ ((1 / 2) * (kinkSG2 a)' ^ 2 + U_sG2 (kinkSG2 a))` equals `2 * π`. -/
theorem kinkSG2_staticEnergy_eq (a : ℝ) :
    ∫ x : ℝ, ((1 / 2 : ℝ) * deriv (kinkSG2 a) x ^ 2 + potentialSG2 (kinkSG2 a x)) =
      2 * Real.pi := by
  have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (kinkSG2 a) x ^ 2 + potentialSG2 (kinkSG2 a x)) =
      fun x ↦ deriv (kinkSG2 a) x ^ 2 := by
    funext x
    rw [potentialSG2_apply, deriv_kinkSG2]
    ring
  rw [heq, integral_deriv_sq_kinkSG2 a]

/-! ### Part 2: General BPS-Impurity Model -/

/-- Lagrangian density of the general BPS-impurity model with impurity `σ` and prepotential `W`.
-/
noncomputable def impurityLagrangianDensity (σ W : ℝ → ℝ) (φt φx φ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 - φx * W φ

/-- Definitional equality for `impurityLagrangianDensity`. -/
theorem impurityLagrangianDensity_def :
    impurityLagrangianDensity = fun σ W φt φx φ x ↦
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 - φx * W φ := by rfl

/-- Evaluation of `impurityLagrangianDensity`. -/
@[simp]
theorem impurityLagrangianDensity_apply (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityLagrangianDensity σ W φt φx φ x =
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 - φx * W φ := by rfl

/-- Energy density of the general BPS-impurity model. -/
noncomputable def impurityEnergyDensity (σ W : ℝ → ℝ) (φt φx φ x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φt ^ 2 + (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 + φx * W φ

/-- Definitional equality for `impurityEnergyDensity`. -/
theorem impurityEnergyDensity_def :
    impurityEnergyDensity = fun σ W φt φx φ x ↦
      (1 / 2 : ℝ) * φt ^ 2 + (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 + φx * W φ := by rfl

/-- Evaluation of `impurityEnergyDensity`. -/
@[simp]
theorem impurityEnergyDensity_apply (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityEnergyDensity σ W φt φx φ x =
      (1 / 2 : ℝ) * φt ^ 2 + (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 + φx * W φ := by rfl

/-- Total Lagrangian of the general BPS-impurity model. -/
noncomputable def impurityLagrangian (σ W φt φx φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, impurityLagrangianDensity σ W (φt x) (φx x) (φ x) x

/-- Definitional equality for `impurityLagrangian`. -/
theorem impurityLagrangian_def :
    impurityLagrangian =
      fun σ W φt φx φ ↦ ∫ x : ℝ, impurityLagrangianDensity σ W (φt x) (φx x) (φ x) x := by rfl

/-- Evaluation of `impurityLagrangian`. -/
@[simp]
theorem impurityLagrangian_apply (σ W φt φx φ : ℝ → ℝ) :
    impurityLagrangian σ W φt φx φ =
      ∫ x : ℝ, impurityLagrangianDensity σ W (φt x) (φx x) (φ x) x := by rfl

/-- Total energy of the general BPS-impurity model. -/
noncomputable def impurityEnergy (σ W φt φx φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ, impurityEnergyDensity σ W (φt x) (φx x) (φ x) x

/-- Definitional equality for `impurityEnergy`. -/
theorem impurityEnergy_def :
    impurityEnergy =
      fun σ W φt φx φ ↦ ∫ x : ℝ, impurityEnergyDensity σ W (φt x) (φx x) (φ x) x := by rfl

/-- Evaluation of `impurityEnergy`. -/
@[simp]
theorem impurityEnergy_apply (σ W φt φx φ : ℝ → ℝ) :
    impurityEnergy σ W φt φx φ =
      ∫ x : ℝ, impurityEnergyDensity σ W (φt x) (φx x) (φ x) x := by rfl

/-- Difference between the energy density and the topological density `φx * W φ`. -/
theorem impurityEnergyDensity_sub_topological (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityEnergyDensity σ W φt φx φ x - φx * W φ =
      (1 / 2 : ℝ) * φt ^ 2 + (1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 := by
  rw [impurityEnergyDensity_apply]
  ring

/-- Pointwise Bogomol'nyi inequality for the BPS-impurity energy density. -/
theorem bogomolnyi_pointwise (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    φx * W φ ≤ impurityEnergyDensity σ W φt φx φ x := by
  rw [impurityEnergyDensity_apply]
  nlinarith [sq_nonneg φt, sq_nonneg (φx - σ x * W φ)]

/-- Pointwise Bogomol'nyi saturation holds if and only if `φt = 0` and `φx = σ x * W φ`. -/
theorem bogomolnyi_pointwise_eq_iff (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityEnergyDensity σ W φt φx φ x = φx * W φ ↔ φt = 0 ∧ φx = σ x * W φ := by
  rw [impurityEnergyDensity_apply]
  constructor
  · intro h
    have hsq : φt ^ 2 + (φx - σ x * W φ) ^ 2 = 0 := by linarith
    have ht : φt ^ 2 = 0 := by nlinarith [sq_nonneg φt, sq_nonneg (φx - σ x * W φ)]
    have hx : (φx - σ x * W φ) ^ 2 = 0 := by nlinarith [sq_nonneg φt, sq_nonneg (φx - σ x * W φ)]
    exact ⟨sq_eq_zero_iff.mp ht, sub_eq_zero.mp (sq_eq_zero_iff.mp hx)⟩
  · rintro ⟨rfl, h⟩
    rw [h]
    ring

/-- Integral Bogomol'nyi inequality in terms of the topological density integral. -/
theorem bogomolnyi_integral_le {σ W φt φx φ : ℝ → ℝ}
    (hE : Integrable (fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x))
    (hT : Integrable (fun x ↦ φx x * W (φ x))) :
    ∫ x, φx x * W (φ x) ≤ impurityEnergy σ W φt φx φ := by
  rw [impurityEnergy_apply]
  exact integral_mono hT hE (fun x ↦ bogomolnyi_pointwise σ W (φt x) (φx x) (φ x) x)

/-- Topological sector identity: `∫ φx * W(φ) dx = ∫_{φL}^{φR} W(u) du`. -/
theorem topologicalCharge_integral_eq_intervalIntegral
    {W φx φ : ℝ → ℝ} {φL φR : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hW : Continuous W) (hint : Integrable (fun x ↦ φx x * W (φ x))) :
    ∫ x, φx x * W (φ x) = ∫ u in φL..φR, W u := by
  let G : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, W s
  have hG : ∀ u : ℝ, HasDerivAt G (W u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hW.intervalIntegrable 0 u)
      hW.stronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
  have hcomp : ∀ x : ℝ, HasDerivAt (fun y ↦ G (φ y)) (φx x * W (φ x)) x := by
    intro x
    have h := (hG (φ x)).comp x (hφ x)
    rwa [mul_comm] at h
  have hGcont : Continuous G := continuous_iff_continuousAt.mpr fun u ↦ (hG u).continuousAt
  have hGbot : Tendsto (fun x ↦ G (φ x)) atBot (𝓝 (G φL)) := hGcont.continuousAt.tendsto.comp hbot
  have hGtop : Tendsto (fun x ↦ G (φ x)) atTop (𝓝 (G φR)) := hGcont.continuousAt.tendsto.comp htop
  rw [integral_of_hasDerivAt_of_tendsto hcomp hint hGbot hGtop]
  dsimp [G]
  have h1 : (∫ s in φL..0, W s) + (∫ s in 0..φR, W s) = ∫ s in φL..φR, W s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hW.intervalIntegrable φL 0) (hW.intervalIntegrable 0 φR)
  rw [intervalIntegral.integral_symm 0 φL] at h1
  linarith

/-- Integral Bogomol'nyi bound in terms of the asymptotic vacua `φL` and `φR`. -/
theorem bogomolnyi_integral_bound
    {σ W φt φx φ : ℝ → ℝ} {φL φR : ℝ}
    (hφ : ∀ x, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hW : Continuous W)
    (hE : Integrable (fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x))
    (hT : Integrable (fun x ↦ φx x * W (φ x))) :
    ∫ u in φL..φR, W u ≤ impurityEnergy σ W φt φx φ := by
  rw [← topologicalCharge_integral_eq_intervalIntegral hφ hbot htop hW hT]
  exact bogomolnyi_integral_le hE hT

/-- Integral Bogomol'nyi saturation for continuous fields holds if and only if the first-order
Bogomol'nyi equations hold everywhere. -/
theorem bogomolnyi_integral_eq_iff
    {σ W φt φx φ : ℝ → ℝ}
    (hφt : Continuous φt) (hφx : Continuous φx) (hσ : Continuous σ)
    (hW : Continuous W) (hφ : Continuous φ)
    (hE : Integrable (fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x))
    (hT : Integrable (fun x ↦ φx x * W (φ x))) :
    impurityEnergy σ W φt φx φ = ∫ x, φx x * W (φ x) ↔
      ∀ x, φt x = 0 ∧ φx x = σ x * W (φ x) := by
  let g : ℝ → ℝ := fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x - φx x * W (φ x)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦
    sub_nonneg.mpr (bogomolnyi_pointwise σ W (φt x) (φx x) (φ x) x)
  have hg_cont : Continuous g := by
    have : g = fun x ↦ (1 / 2 : ℝ) * φt x ^ 2 + (1 / 2 : ℝ) * (φx x - σ x * W (φ x)) ^ 2 := by
      funext x
      exact impurityEnergyDensity_sub_topological σ W (φt x) (φx x) (φ x) x
    rw [this]
    have hWφ : Continuous (fun x ↦ W (φ x)) := hW.comp hφ
    fun_prop
  have hg_int : Integrable g := hE.sub hT
  have hsub : impurityEnergy σ W φt φx φ - ∫ x, φx x * W (φ x) = ∫ x, g x := by
    rw [impurityEnergy_apply, ← integral_sub hE hT]
  constructor
  · intro heq
    have hint0 : ∫ x, g x = 0 := by rw [← hsub, heq, sub_self]
    have hae : g =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint0
    intro x
    rw [← bogomolnyi_pointwise_eq_iff σ W (φt x) (φx x) (φ x) x, ← sub_eq_zero]
    change g x = 0
    by_contra hne
    have hopen : IsOpen {y : ℝ | g y ≠ 0} := isOpen_ne.preimage hg_cont
    have hpos : 0 < volume {y : ℝ | g y ≠ 0} := hopen.measure_pos volume ⟨x, hne⟩
    rw [EventuallyEq, ae_iff] at hae
    exact hpos.ne' hae
  · intro hsat
    have heq_fn : (fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x) =
        fun x ↦ φx x * W (φ x) := by
      funext x
      exact (bogomolnyi_pointwise_eq_iff σ W (φt x) (φx x) (φ x) x).mpr (hsat x)
    rw [impurityEnergy_apply, heq_fn]

/-- Sector-form Bogomol'nyi saturation for continuous fields: `E = ∫_{φL}^{φR} W(u) du` if
and only if `φt = 0` and `φx = σ * W(φ)` everywhere. -/
theorem bogomolnyi_integral_sector_eq_iff
    {σ W φt φx φ : ℝ → ℝ} {φL φR : ℝ}
    (hφ_deriv : ∀ x, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hφt : Continuous φt) (hφx : Continuous φx) (hσ : Continuous σ)
    (hW : Continuous W)
    (hE : Integrable (fun x ↦ impurityEnergyDensity σ W (φt x) (φx x) (φ x) x))
    (hT : Integrable (fun x ↦ φx x * W (φ x))) :
    impurityEnergy σ W φt φx φ = ∫ u in φL..φR, W u ↔
      ∀ x, φt x = 0 ∧ φx x = σ x * W (φ x) := by
  have hφ : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ_deriv x).continuousAt
  rw [← topologicalCharge_integral_eq_intervalIntegral hφ_deriv hbot htop hW hT]
  exact bogomolnyi_integral_eq_iff hφt hφx hσ hW hφ hE hT

/-- Residual of the second-order Euler–Lagrange equation of the BPS-impurity model. -/
noncomputable def impurityELResidual (σ σ' W W' : ℝ → ℝ) (φtt φxx φ x : ℝ) : ℝ :=
  -φtt + φxx - σ' x * W φ - σ x ^ 2 * W φ * W' φ

/-- Definitional equality for `impurityELResidual`. -/
theorem impurityELResidual_def :
    impurityELResidual = fun σ σ' W W' φtt φxx φ x ↦
      -φtt + φxx - σ' x * W φ - σ x ^ 2 * W φ * W' φ := by rfl

/-- Evaluation of `impurityELResidual`. -/
@[simp]
theorem impurityELResidual_apply (σ σ' W W' : ℝ → ℝ) (φtt φxx φ x : ℝ) :
    impurityELResidual σ σ' W W' φtt φxx φ x =
      -φtt + φxx - σ' x * W φ - σ x ^ 2 * W φ * W' φ := by rfl

/-- Differentiating the local Bogomol'nyi relation `φ' = σ * W(φ)` yields the explicit second
derivative formula. -/
theorem hasDerivAt_of_bogomolnyi
    {σ σ' W W' φ φ' : ℝ → ℝ} {x : ℝ}
    (hσ : HasDerivAt σ (σ' x) x)
    (hW : HasDerivAt W (W' (φ x)) (φ x))
    (hbog : ∀ᶠ y in 𝓝 x, HasDerivAt φ (φ' y) y ∧ φ' y = σ y * W (φ y)) :
    HasDerivAt φ' (σ' x * W (φ x) + σ x ^ 2 * W (φ x) * W' (φ x)) x := by
  have hx : HasDerivAt φ (φ' x) x ∧ φ' x = σ x * W (φ x) := hbog.self_of_nhds
  have hWφ : HasDerivAt (fun y ↦ W (φ y)) (W' (φ x) * φ' x) x := hW.comp x hx.1
  have hprod : HasDerivAt (fun y ↦ σ y * W (φ y))
      (σ' x * W (φ x) + σ x * (W' (φ x) * φ' x)) x :=
    hσ.mul hWφ
  have hcongr : φ' =ᶠ[𝓝 x] fun y ↦ σ y * W (φ y) := hbog.mono fun _ hy ↦ hy.2
  have hres := hprod.congr_of_eventuallyEq hcongr
  convert hres using 1
  rw [hx.2]
  ring

/-- Any differentiable solution of the Bogomol'nyi equation `φ' = σ * W(φ)` near `x` satisfies
the static second-order Euler–Lagrange equation at `x`. -/
theorem bogomolnyi_solves_impurityEL
    {σ σ' W W' φ φ' : ℝ → ℝ} {x : ℝ}
    (hσ : HasDerivAt σ (σ' x) x)
    (hW : HasDerivAt W (W' (φ x)) (φ x))
    (hbog : ∀ᶠ y in 𝓝 x, HasDerivAt φ (φ' y) y ∧ φ' y = σ y * W (φ y)) :
    impurityELResidual σ σ' W W' 0 (deriv φ' x) (φ x) x = 0 := by
  rw [impurityELResidual_apply, (hasDerivAt_of_bogomolnyi hσ hW hbog).deriv]
  ring

/-- Partial derivative of `impurityLagrangianDensity` with respect to `φt`. -/
theorem hasDerivAt_impurityLagrangianDensity_φt (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    HasDerivAt (fun v ↦ impurityLagrangianDensity σ W v φx φ x) φt φt := by
  have h : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 -
      ((1 / 2 : ℝ) * (φx - σ x * W φ) ^ 2 + φx * W φ))
      ((1 / 2 : ℝ) * (↑(2 : ℕ) * φt ^ (2 - 1))) φt :=
    ((hasDerivAt_pow 2 φt).const_mul (1 / 2 : ℝ)).sub_const _
  convert h using 1
  · funext v
    rw [impurityLagrangianDensity_apply]
    ring
  · norm_num
    ring

/-- Partial derivative of `impurityLagrangianDensity` with respect to `φx`. -/
theorem hasDerivAt_impurityLagrangianDensity_φx (σ W : ℝ → ℝ) (φt φx φ x : ℝ) :
    HasDerivAt (fun p ↦ impurityLagrangianDensity σ W φt p φ x)
      (-φx + (σ x - 1) * W φ) φx := by
  have hdiff : HasDerivAt (fun p : ℝ ↦ p - σ x * W φ) 1 φx :=
    (hasDerivAt_id φx).sub_const (σ x * W φ)
  have hsq : HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * (p - σ x * W φ) ^ 2)
      ((1 / 2 : ℝ) * (↑(2 : ℕ) * (φx - σ x * W φ) ^ (2 - 1) * 1)) φx :=
    (hdiff.pow 2).const_mul (1 / 2 : ℝ)
  have hlin : HasDerivAt (fun p : ℝ ↦ p * W φ) (1 * W φ) φx :=
    (hasDerivAt_id φx).mul_const (W φ)
  have hfull : HasDerivAt (fun p : ℝ ↦ (1 / 2 : ℝ) * φt ^ 2 -
      (1 / 2 : ℝ) * (p - σ x * W φ) ^ 2 - p * W φ)
      (0 - (1 / 2 : ℝ) * (↑(2 : ℕ) * (φx - σ x * W φ) ^ (2 - 1) * 1) - 1 * W φ) φx :=
    ((hasDerivAt_const φx _).sub hsq).sub hlin
  convert hfull using 1
  · funext p
    rw [impurityLagrangianDensity_apply]
  · norm_num
    ring

/-- Partial derivative of `impurityLagrangianDensity` with respect to `φ`. -/
theorem hasDerivAt_impurityLagrangianDensity_φ
    {σ W W' : ℝ → ℝ} {φt φx φ x : ℝ} (hW : HasDerivAt W (W' φ) φ) :
    HasDerivAt (fun u ↦ impurityLagrangianDensity σ W φt φx u x)
      ((σ x - 1) * φx * W' φ - σ x ^ 2 * W φ * W' φ) φ := by
  have hdiff : HasDerivAt (fun u ↦ φx - σ x * W u) (0 - σ x * W' φ) φ :=
    (hasDerivAt_const φ φx).sub (hW.const_mul (σ x))
  have hsq : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * (φx - σ x * W u) ^ 2)
      ((1 / 2 : ℝ) * (↑(2 : ℕ) * (φx - σ x * W φ) ^ (2 - 1) * (0 - σ x * W' φ))) φ :=
    (hdiff.pow 2).const_mul (1 / 2 : ℝ)
  have hfull : HasDerivAt (fun u ↦ (1 / 2 : ℝ) * φt ^ 2 -
      (1 / 2 : ℝ) * (φx - σ x * W u) ^ 2 - φx * W u)
      (0 - (1 / 2 : ℝ) * (↑(2 : ℕ) * (φx - σ x * W φ) ^ (2 - 1) * (0 - σ x * W' φ)) -
        φx * W' φ) φ :=
    ((hasDerivAt_const φ _).sub hsq).sub (hW.const_mul φx)
  convert hfull using 1
  · funext u
    rw [impurityLagrangianDensity_apply]
  · norm_num
    ring

/-- Variational identity: the Euler–Lagrange divergence `∂_t(∂_{φt} L) + ∂_x(∂_{φx} L) - ∂_φ L`
of `impurityLagrangianDensity` equals `-impurityELResidual`. -/
theorem eulerLagrange_impurityLagrangianDensity_eq
    {σ σ' W W' : ℝ → ℝ} {φ φt φx φtt φxx : ℝ → ℝ → ℝ} {t x : ℝ}
    (hφtt : HasDerivAt (fun s ↦ φt s x) (φtt t x) t)
    (hφx : HasDerivAt (fun y ↦ φ t y) (φx t x) x)
    (hφxx : HasDerivAt (fun y ↦ φx t y) (φxx t x) x)
    (hσ : HasDerivAt σ (σ' x) x)
    (hW : HasDerivAt W (W' (φ t x)) (φ t x)) :
    deriv (fun s ↦ deriv (fun v ↦
        impurityLagrangianDensity σ W v (φx s x) (φ s x) x) (φt s x)) t +
      deriv (fun y ↦ deriv (fun p ↦
        impurityLagrangianDensity σ W (φt t y) p (φ t y) y) (φx t y)) x -
      deriv (fun u ↦ impurityLagrangianDensity σ W (φt t x) (φx t x) u x) (φ t x) =
      -impurityELResidual σ σ' W W' (φtt t x) (φxx t x) (φ t x) x := by
  have ht_eq : (fun s ↦ deriv (fun v ↦
      impurityLagrangianDensity σ W v (φx s x) (φ s x) x) (φt s x)) = fun s ↦ φt s x := by
    funext s
    exact (hasDerivAt_impurityLagrangianDensity_φt σ W (φt s x) (φx s x) (φ s x) x).deriv
  have hx_eq : (fun y ↦ deriv (fun p ↦
      impurityLagrangianDensity σ W (φt t y) p (φ t y) y) (φx t y)) =
      fun y ↦ -φx t y + (σ y - 1) * W (φ t y) := by
    funext y
    exact (hasDerivAt_impurityLagrangianDensity_φx σ W (φt t y) (φx t y) (φ t y) y).deriv
  have hdt : deriv (fun s ↦ φt s x) t = φtt t x := hφtt.deriv
  have hdx : HasDerivAt (fun y ↦ -φx t y + (σ y - 1) * W (φ t y))
      (-φxx t x + (σ' x * W (φ t x) + (σ x - 1) * (W' (φ t x) * φx t x))) x :=
    hφxx.neg.add ((hσ.sub_const 1).mul (hW.comp x hφx))
  have hdφ := (hasDerivAt_impurityLagrangianDensity_φ (σ := σ) (φt := φt t x)
    (φx := φx t x) (x := x) hW).deriv
  rw [ht_eq, hx_eq, hdt, hdx.deriv, hdφ, impurityELResidual_apply]
  ring

/-- Unit-impurity reduction (`σ ≡ 1`): `impurityLagrangianDensity` reduces to the unperturbed
scalar field Lagrangian density with potential `U = (1 / 2) * W ^ 2`. -/
theorem impurityLagrangianDensity_one (W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityLagrangianDensity (fun _ ↦ 1) W φt φx φ x =
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * W φ ^ 2 := by
  rw [impurityLagrangianDensity_apply]
  ring

/-- Unit-impurity reduction (`σ ≡ 1`) for the energy density. -/
theorem impurityEnergyDensity_one (W : ℝ → ℝ) (φt φx φ x : ℝ) :
    impurityEnergyDensity (fun _ ↦ 1) W φt φx φ x =
      (1 / 2 : ℝ) * φt ^ 2 + (1 / 2 : ℝ) * φx ^ 2 + (1 / 2 : ℝ) * W φ ^ 2 := by
  rw [impurityEnergyDensity_apply]
  ring

/-- For `σ ≡ 1` and `W = prepotentialSG2`, `impurityLagrangianDensity` coincides with
`lagrangianSG2Density`. -/
theorem impurityLagrangianDensity_one_sG2 (φt φx φ x : ℝ) :
    impurityLagrangianDensity (fun _ ↦ 1) prepotentialSG2 φt φx φ x =
      lagrangianSG2Density φt φx φ := by
  rw [impurityLagrangianDensity_one, lagrangianSG2Density_apply,
    potentialSG2_eq_half_prepotential_sq]

/-! ### Part 3: The Exact $sG^2$ Impurity Family `phiAKK` & Global Uniqueness -/

/-- The exact one-parameter family of static BPS antikink–kink solutions of the $sG^2$ model with
impurity `σ(x) = tanh x`. -/
noncomputable def phiAKK (x a : ℝ) : ℝ :=
  Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a)

/-- Definitional equality for `phiAKK`. -/
theorem phiAKK_def :
    phiAKK = fun x a ↦ Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a) := by rfl

/-- Evaluation of `phiAKK`. -/
@[simp]
theorem phiAKK_apply (x a : ℝ) :
    phiAKK x a = Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a) := by rfl

/-- Joint smoothness of `(x, a) ↦ phiAKK x a` of any order. -/
theorem contDiff_phiAKK_withTop {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ phiAKK p.1 p.2) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.log (Real.cosh p.1) - p.2) :=
    ((Real.contDiff_cosh.comp contDiff_fst).log
      fun p ↦ (Real.cosh_pos p.1).ne').sub contDiff_snd
  have harc : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Real.arctan (Real.log (Real.cosh p.1) - p.2)) :=
    Real.contDiff_arctan.comp h1
  have hfull : ContDiff ℝ n (fun p : ℝ × ℝ ↦
      Real.pi + 2 * Real.arctan (Real.log (Real.cosh p.1) - p.2)) :=
    (contDiff_const (n := n)).add ((contDiff_const (n := n)).mul harc)
  simpa only [phiAKK_def] using hfull

/-- Joint `C^∞` smoothness of `(x, a) ↦ phiAKK x a`. -/
@[fun_prop]
theorem contDiff_phiAKK : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ phiAKK p.1 p.2) :=
  contDiff_phiAKK_withTop

/-- `phiAKK x a` lies strictly inside `(0, 2 * π)`. -/
theorem phiAKK_mem_Ioo (x a : ℝ) : phiAKK x a ∈ Ioo 0 (2 * Real.pi) := by
  have h := Real.arctan_mem_Ioo (Real.log (Real.cosh x) - a)
  rw [phiAKK_apply]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Strict positivity of `phiAKK x a`. -/
theorem phiAKK_pos (x a : ℝ) : 0 < phiAKK x a :=
  (phiAKK_mem_Ioo x a).1

/-- Strict upper bound `phiAKK x a < 2 * π`. -/
theorem phiAKK_lt_two_pi (x a : ℝ) : phiAKK x a < 2 * Real.pi :=
  (phiAKK_mem_Ioo x a).2

/-- Evenness in the spatial coordinate `x`. -/
theorem phiAKK_neg_left (x a : ℝ) : phiAKK (-x) a = phiAKK x a := by
  simp [phiAKK_apply, Real.cosh_neg]

/-- Value of `phiAKK` at `x = 0`. -/
theorem phiAKK_zero_left (a : ℝ) : phiAKK 0 a = Real.pi - 2 * Real.arctan a := by
  simp [phiAKK_apply, Real.cosh_zero, Real.log_one, Real.arctan_neg]
  ring

/-- Global minimum at `x = 0`: `phiAKK 0 a ≤ phiAKK x a`. -/
theorem phiAKK_zero_le (x a : ℝ) : phiAKK 0 a ≤ phiAKK x a := by
  rw [phiAKK_apply, phiAKK_apply]
  have hcosh : Real.cosh 0 ≤ Real.cosh x := by
    rw [Real.cosh_zero]
    exact Real.one_le_cosh x
  have hlog : Real.log (Real.cosh 0) ≤ Real.log (Real.cosh x) :=
    Real.log_le_log (Real.cosh_pos 0) hcosh
  have harc : Real.arctan (Real.log (Real.cosh 0) - a) ≤
      Real.arctan (Real.log (Real.cosh x) - a) :=
    Real.arctan_mono (sub_le_sub_right hlog a)
  linarith

/-- Strict monotonicity of `x ↦ phiAKK x a` on `[0, ∞)`. -/
theorem strictMonoOn_phiAKK_Ici (a : ℝ) :
    StrictMonoOn (fun x ↦ phiAKK x a) (Ici 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [phiAKK_apply, phiAKK_apply]
  have hcosh : Real.cosh x < Real.cosh y := Real.cosh_strictMonoOn hx hy hxy
  have hlog : Real.log (Real.cosh x) < Real.log (Real.cosh y) :=
    Real.log_lt_log (Real.cosh_pos x) hcosh
  have harc : Real.arctan (Real.log (Real.cosh x) - a) <
      Real.arctan (Real.log (Real.cosh y) - a) :=
    Real.arctan_strictMono (sub_lt_sub_right hlog a)
  linarith

/-- Strict antimonotonicity of `x ↦ phiAKK x a` on `(-∞, 0]`. -/
theorem strictAntiOn_phiAKK_Iic (a : ℝ) :
    StrictAntiOn (fun x ↦ phiAKK x a) (Iic 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [← phiAKK_neg_left x a, ← phiAKK_neg_left y a]
  exact strictMonoOn_phiAKK_Ici a (neg_nonneg.mpr hy) (neg_nonneg.mpr hx) (neg_lt_neg hxy)

/-- Strict antimonotonicity of `a ↦ phiAKK x a`. -/
theorem strictAnti_phiAKK_right (x : ℝ) : StrictAnti (fun a ↦ phiAKK x a) := by
  intro a b hab
  dsimp only
  rw [phiAKK_apply, phiAKK_apply]
  have harc : Real.arctan (Real.log (Real.cosh x) - b) <
      Real.arctan (Real.log (Real.cosh x) - a) :=
    Real.arctan_strictMono (sub_lt_sub_left hab _)
  linarith

/-- Limit of `phiAKK x a` as `x → +∞`. -/
theorem tendsto_phiAKK_atTop (a : ℝ) :
    Tendsto (fun x ↦ phiAKK x a) atTop (𝓝 (2 * Real.pi)) := by
  have hlog : Tendsto (fun x ↦ Real.log (Real.cosh x) - a) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_cosh_atTop).atTop_add tendsto_const_nhds
  have harc : Tendsto (fun x ↦ Real.arctan (Real.log (Real.cosh x) - a))
      atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hlog
  have hlim : Tendsto (fun x ↦ Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a))
      atTop (𝓝 (Real.pi + 2 * (Real.pi / 2))) :=
    tendsto_const_nhds.add (harc.const_mul 2)
  convert hlim using 2
  · rw [phiAKK_apply]
  · ring

/-- Limit of `phiAKK x a` as `x → -∞`. -/
theorem tendsto_phiAKK_atBot (a : ℝ) :
    Tendsto (fun x ↦ phiAKK x a) atBot (𝓝 (2 * Real.pi)) := by
  have heq : (fun x ↦ phiAKK x a) = fun x ↦ phiAKK (-x) a := by
    funext x
    rw [phiAKK_neg_left]
  rw [heq]
  exact (tendsto_phiAKK_atTop a).comp tendsto_neg_atBot_atTop

/-- Pointwise bound on the distance from `phiAKK x a` to the vacuum `2 * π`. -/
theorem abs_phiAKK_sub_two_pi_le (x a : ℝ) :
    |phiAKK x a - 2 * Real.pi| ≤ 2 * (Real.pi / 2 - Real.arctan (-a)) := by
  have hlt := phiAKK_lt_two_pi x a
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have h0 := phiAKK_zero_le x a
  have hsub : 2 * Real.pi - phiAKK x a ≤ 2 * Real.pi - phiAKK 0 a := sub_le_sub_left h0 _
  rw [phiAKK_zero_left] at hsub
  have heq : 2 * Real.pi - (Real.pi - 2 * Real.arctan a) =
      2 * (Real.pi / 2 - Real.arctan (-a)) := by
    rw [Real.arctan_neg]
    ring
  linarith

/-- Exact supremum deviation of `phiAKK x a` from the vacuum `2 * π`. -/
theorem iSup_abs_phiAKK_sub_two_pi (a : ℝ) :
    ⨆ x : ℝ, |phiAKK x a - 2 * Real.pi| = 2 * (Real.pi / 2 - Real.arctan (-a)) := by
  have hbdd : BddAbove (range fun x : ℝ ↦ |phiAKK x a - 2 * Real.pi|) :=
    ⟨2 * (Real.pi / 2 - Real.arctan (-a)), by
      rintro _ ⟨x, rfl⟩
      exact abs_phiAKK_sub_two_pi_le x a⟩
  apply le_antisymm
  · exact ciSup_le fun x ↦ abs_phiAKK_sub_two_pi_le x a
  · refine le_trans ?_ (le_ciSup hbdd 0)
    have hlt := phiAKK_lt_two_pi 0 a
    rw [abs_of_neg (sub_neg.mpr hlt), neg_sub, phiAKK_zero_left, Real.arctan_neg]
    ring_nf
    exact le_rfl

/-- Uniform convergence of `phiAKK · a` to `2 * π` as `a → -∞`. -/
theorem tendsto_iSup_abs_phiAKK_sub_two_pi_atBot :
    Tendsto (fun a : ℝ ↦ ⨆ x : ℝ, |phiAKK x a - 2 * Real.pi|) atBot (𝓝 0) := by
  simp_rw [iSup_abs_phiAKK_sub_two_pi]
  have harc : Tendsto (fun a : ℝ ↦ Real.arctan (-a)) atBot (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp tendsto_neg_atBot_atTop
  have hlim : Tendsto (fun a : ℝ ↦ 2 * (Real.pi / 2 - Real.arctan (-a)))
      atBot (𝓝 (2 * (Real.pi / 2 - Real.pi / 2))) :=
    (tendsto_const_nhds.sub harc).const_mul 2
  simpa using hlim

/-- Pointwise limit of `phiAKK x a` as `a → +∞` (line 205): for fixed `x`, `phiAKK x a → 0`. -/
theorem tendsto_phiAKK_right_atTop (x : ℝ) :
    Tendsto (fun a : ℝ ↦ phiAKK x a) atTop (𝓝 0) := by
  have hsub : Tendsto (fun a : ℝ ↦ Real.log (Real.cosh x) - a) atTop atBot := by
    simpa [sub_eq_add_neg, add_comm] using
      tendsto_neg_atTop_atBot.atBot_add (tendsto_const_nhds (x := Real.log (Real.cosh x)))
  have harc : Tendsto (fun a : ℝ ↦ Real.arctan (Real.log (Real.cosh x) - a))
      atTop (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hsub
  have hlim : Tendsto (fun a : ℝ ↦ Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a))
      atTop (𝓝 (Real.pi + 2 * -(Real.pi / 2))) :=
    tendsto_const_nhds.add (harc.const_mul 2)
  convert hlim using 2
  · rw [phiAKK_def]
  · ring

/-- Separated right kink limit as `a → +∞` (line 205): shifting `x = a + log 2 + y` converges to
the centered $sG^2$ kink `kinkSG2 0 y`. -/
theorem tendsto_phiAKK_separated_kink_atTop (y : ℝ) :
    Tendsto (fun a : ℝ ↦ phiAKK (a + Real.log 2 + y) a) atTop (𝓝 (kinkSG2 0 y)) := by
  have harg_rew : ∀ a : ℝ, Real.log (Real.cosh (a + Real.log 2 + y)) - a =
      y + Real.log (1 + Real.exp (-2 * (a + Real.log 2 + y))) := fun a ↦ by
    set u : ℝ := a + Real.log 2 + y
    have hlog2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have hexp_u : Real.exp u = 2 * Real.exp (a + y) := by
      rw [show u = Real.log 2 + (a + y) by dsimp [u]; ring, Real.exp_add, hlog2]
    have hexp_neg : Real.exp (-u) = 2 * Real.exp (a + y) * Real.exp (-2 * u) := by
      rw [← hexp_u, ← Real.exp_add]
      congr 1
      ring
    have hcosh : Real.cosh u = Real.exp (a + y) * (1 + Real.exp (-2 * u)) := by
      rw [Real.cosh_eq, hexp_u, hexp_neg]
      ring
    rw [hcosh, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    ring
  have hlin : Tendsto (fun a : ℝ ↦ -2 * (a + Real.log 2 + y)) atTop atBot := by
    convert tendsto_neg_atTop_atBot.comp
      (((tendsto_id.atTop_add (tendsto_const_nhds (x := Real.log 2))).atTop_add
        (tendsto_const_nhds (x := y))).const_mul_atTop (by norm_num : (0 : ℝ) < 2)) using 1
    ext a
    simp only [Function.comp_apply, id_eq]
    ring
  have hexp : Tendsto (fun a : ℝ ↦ Real.exp (-2 * (a + Real.log 2 + y))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have hlog_err :
      Tendsto (fun a : ℝ ↦ Real.log (1 + Real.exp (-2 * (a + Real.log 2 + y)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun a : ℝ ↦ 1 + Real.exp (-2 * (a + Real.log 2 + y))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have harg : Tendsto (fun a : ℝ ↦ Real.log (Real.cosh (a + Real.log 2 + y)) - a) atTop (𝓝 y) := by
    simp_rw [harg_rew]
    simpa using (tendsto_const_nhds (x := y)).add hlog_err
  have hfull : Tendsto (fun a : ℝ ↦
      Real.pi + 2 * Real.arctan (Real.log (Real.cosh (a + Real.log 2 + y)) - a))
      atTop (𝓝 (Real.pi + 2 * Real.arctan y)) :=
    tendsto_const_nhds.add ((Real.continuous_arctan.continuousAt.tendsto.comp harg).const_mul 2)
  simpa [phiAKK_def, kinkSG2_def, sub_zero] using hfull

/-- Separated left antikink limit as `a → +∞` (line 205): shifting `x = -(a + log 2) + y`
converges to the centered $sG^2$ antikink `antikinkSG2 0 y`. -/
theorem tendsto_phiAKK_separated_antikink_atTop (y : ℝ) :
    Tendsto (fun a : ℝ ↦ phiAKK (-(a + Real.log 2) + y) a) atTop (𝓝 (antikinkSG2 0 y)) := by
  have heq : (fun a : ℝ ↦ phiAKK (-(a + Real.log 2) + y) a) =
      fun a ↦ phiAKK (a + Real.log 2 + (-y)) a := by
    funext a
    rw [← phiAKK_neg_left (-(a + Real.log 2) + y) a]
    ring_nf
  have hlim : kinkSG2 0 (-y) = antikinkSG2 0 y := by
    simp [kinkSG2_apply, antikinkSG2_apply, Real.arctan_neg]
    ring
  rw [heq, ← hlim]
  exact tendsto_phiAKK_separated_kink_atTop (-y)

/-- Explicit spatial derivative of `x ↦ phiAKK x a`. -/
theorem hasDerivAt_phiAKK_x_explicit (x a : ℝ) :
    HasDerivAt (fun y ↦ phiAKK y a) (2 * Real.tanh x / (1 + (Real.log (Real.cosh x) - a) ^ 2))
      x := by
  have h1 : HasDerivAt (fun y ↦ Real.log (Real.cosh y) - a) (Real.tanh x) x :=
    (Real.hasDerivAt_log_cosh x).sub_const a
  have h2 : HasDerivAt (fun y ↦ Real.pi + 2 * Real.arctan (Real.log (Real.cosh y) - a))
      (0 + 2 * (1 / (1 + (Real.log (Real.cosh x) - a) ^ 2) * Real.tanh x)) x :=
    (hasDerivAt_const x Real.pi).add (h1.arctan.const_mul 2)
  convert h2 using 1
  · funext y
    rw [phiAKK_apply]
  · ring

/-- Spatial Bogomol'nyi derivative identity `∂_x Φ_AKK = 2 * tanh x * sin (Φ_AKK / 2) ^ 2`. -/
theorem hasDerivAt_phiAKK_x (x a : ℝ) :
    HasDerivAt (fun y ↦ phiAKK y a)
      (2 * Real.tanh x * Real.sin (phiAKK x a / 2) ^ 2) x := by
  convert hasDerivAt_phiAKK_x_explicit x a using 1
  rw [phiAKK_apply]
  have hhalf : (Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - a)) / 2 =
      Real.arctan (Real.log (Real.cosh x) - a) + Real.pi / 2 := by ring
  rw [hhalf, Real.sin_add_pi_div_two, Real.cos_sq_arctan]
  ring

/-- Spatial Bogomol'nyi derivative identity in terms of `prepotentialSG2`. -/
theorem hasDerivAt_phiAKK_x_prepotential (x a : ℝ) :
    HasDerivAt (fun y ↦ phiAKK y a)
      (Real.tanh x * prepotentialSG2 (phiAKK x a)) x := by
  convert hasDerivAt_phiAKK_x x a using 1
  rw [prepotentialSG2_eq_two_mul_sin_sq]
  ring

/-- Spatial derivative `deriv (fun y ↦ phiAKK y a) x`. -/
theorem deriv_phiAKK_x (x a : ℝ) :
    deriv (fun y ↦ phiAKK y a) x = 2 * Real.tanh x * Real.sin (phiAKK x a / 2) ^ 2 :=
  (hasDerivAt_phiAKK_x x a).deriv

/-- Derivative of `phiAKK` with respect to the modulus `a`. -/
theorem hasDerivAt_phiAKK_a (x a : ℝ) :
    HasDerivAt (fun b ↦ phiAKK x b) (-2 / (1 + (Real.log (Real.cosh x) - a) ^ 2)) a := by
  have h1 : HasDerivAt (fun b ↦ Real.log (Real.cosh x) - b) (0 - 1) a :=
    (hasDerivAt_const a _).sub (hasDerivAt_id a)
  have h2 : HasDerivAt (fun b ↦ Real.pi + 2 * Real.arctan (Real.log (Real.cosh x) - b))
      (0 + 2 * (1 / (1 + (Real.log (Real.cosh x) - a) ^ 2) * (0 - 1))) a :=
    (hasDerivAt_const a Real.pi).add (h1.arctan.const_mul 2)
  convert h2 using 1
  · funext b
    rw [phiAKK_apply]
  · ring

/-- Modulus derivative `deriv (fun b ↦ phiAKK x b) a`. -/
theorem deriv_phiAKK_a (x a : ℝ) :
    deriv (fun b ↦ phiAKK x b) a = -2 / (1 + (Real.log (Real.cosh x) - a) ^ 2) :=
  (hasDerivAt_phiAKK_a x a).deriv

/-- `phiAKK · a` satisfies the static second-order Euler–Lagrange equation for `σ = tanh` and
`W = prepotentialSG2`. -/
theorem phiAKK_solves_impurityEL (x a : ℝ) :
    impurityELResidual Real.tanh (fun y ↦ 1 / Real.cosh y ^ 2) prepotentialSG2 Real.sin
      0 (deriv (deriv (fun y ↦ phiAKK y a)) x) (phiAKK x a) x = 0 := by
  have hderiv_eq : (deriv fun y ↦ phiAKK y a) =
      fun y ↦ Real.tanh y * prepotentialSG2 (phiAKK y a) := by
    funext y
    exact (hasDerivAt_phiAKK_x_prepotential y a).deriv
  rw [hderiv_eq]
  refine bogomolnyi_solves_impurityEL (φ := fun y ↦ phiAKK y a)
    (φ' := fun y ↦ Real.tanh y * prepotentialSG2 (phiAKK y a)) (x := x)
    (Real.hasDerivAt_tanh x) (hasDerivAt_prepotentialSG2 (phiAKK x a)) ?_
  filter_upwards with y
  exact ⟨hasDerivAt_phiAKK_x_prepotential y a, rfl⟩

private theorem continuous_inv_one_add_log_cosh_sub_sq (a : ℝ) :
    Continuous fun x : ℝ ↦ (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ := by
  have hlog : Continuous fun x : ℝ ↦ Real.log (Real.cosh x) - a :=
    (Real.continuous_cosh.log fun x ↦ (Real.cosh_pos x).ne').sub continuous_const
  have hden : Continuous fun x : ℝ ↦ 1 + (Real.log (Real.cosh x) - a) ^ 2 :=
    continuous_const.add (hlog.pow 2)
  exact hden.inv₀ fun x ↦ by positivity

/-- Integrability of `(1 + (log (cosh x) - a) ^ 2)⁻¹` on `ℝ`. -/
theorem integrable_inv_one_add_log_cosh_sub_sq (a : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹) := by
  let B : ℝ := 2 * (Real.log 2 + |a|) + 1
  let C : ℝ := max (1 + B ^ 2) 4
  have hB_pos : 0 < B := by positivity
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (continuous_inv_one_add_log_cosh_sub_sq a).aestronglyMeasurable ?_
  filter_upwards with x
  have hnn : 0 ≤ (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hnn]
  rcases le_or_gt |x| B with hx | hx
  · have h1 : (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : 1 + x ^ 2 ≤ 1 + B ^ 2 := by
      have : x ^ 2 ≤ B ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      linarith
    have h3 : 1 ≤ (1 + B ^ 2) * (1 + x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact h2
    have h4 : (1 + B ^ 2) * (1 + x ^ 2)⁻¹ ≤ C * (1 + x ^ 2)⁻¹ := by
      gcongr
      exact le_max_left _ _
    linarith
  · have hlog := Real.abs_sub_log_two_le_log_cosh x
    have ha_le : a ≤ |a| := le_abs_self a
    have hlin : |x| / 2 ≤ Real.log (Real.cosh x) - a := by
      dsimp [B] at hx
      linarith
    have hsq : x ^ 2 / 4 ≤ (Real.log (Real.cosh x) - a) ^ 2 := by
      have habs : (|x| / 2) ^ 2 ≤ (Real.log (Real.cosh x) - a) ^ 2 := by
        nlinarith [abs_nonneg x]
      have : (|x| / 2) ^ 2 = x ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        ring
      linarith
    have hden : (1 + x ^ 2) / 4 ≤ 1 + (Real.log (Real.cosh x) - a) ^ 2 := by linarith
    have hinv : (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤ 4 * (1 + x ^ 2)⁻¹ := by
      have := inv_anti₀ (by positivity : 0 < (1 + x ^ 2) / 4) hden
      simpa [inv_div, div_eq_mul_inv, mul_comm] using this
    have hC : 4 * (1 + x ^ 2)⁻¹ ≤ C * (1 + x ^ 2)⁻¹ := by
      gcongr
      exact le_max_right _ _
    linarith

/-- Integrability of `(1 + (log (cosh x) - a) ^ 2)⁻¹ ^ 2` on `ℝ`. -/
theorem integrable_inv_one_add_log_cosh_sub_sq_sq (a : ℝ) :
    Integrable (fun x : ℝ ↦ (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2) := by
  refine (integrable_inv_one_add_log_cosh_sub_sq a).mono'
    ((continuous_inv_one_add_log_cosh_sub_sq a).pow 2).aestronglyMeasurable ?_
  filter_upwards with x
  have h1 : (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  have hnn : 0 ≤ (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right hnn h1

/-- Integrability of the static energy density of `phiAKK · a`. -/
theorem integrable_phiAKK_energyDensity (a : ℝ) :
    Integrable (fun x : ℝ ↦ impurityEnergyDensity Real.tanh prepotentialSG2 0
      (deriv (fun y ↦ phiAKK y a) x) (phiAKK x a) x) := by
  have heq : (fun x : ℝ ↦ impurityEnergyDensity Real.tanh prepotentialSG2 0
      (deriv (fun y ↦ phiAKK y a) x) (phiAKK x a) x) =
      fun x : ℝ ↦ 4 * Real.tanh x * (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 := by
    funext x
    have hd : deriv (fun y ↦ phiAKK y a) x = Real.tanh x * prepotentialSG2 (phiAKK x a) :=
      (hasDerivAt_phiAKK_x_prepotential x a).deriv
    have hp : prepotentialSG2 (phiAKK x a) = 2 * (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ := by
      rw [prepotentialSG2_apply, phiAKK_apply, one_sub_cos_pi_add_two_arctan, div_eq_mul_inv]
    rw [impurityEnergyDensity_apply, hd, hp]
    ring
  rw [heq]
  refine ((integrable_inv_one_add_log_cosh_sub_sq_sq a).const_mul 4).mono' ?_ ?_
  · have hcont : Continuous fun x : ℝ ↦
        4 * Real.tanh x * (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 :=
      (continuous_const.mul Real.continuous_tanh).mul
        ((continuous_inv_one_add_log_cosh_sub_sq a).pow 2)
    exact hcont.aestronglyMeasurable
  · filter_upwards with x
    have htanh : |Real.tanh x| ≤ 1 :=
      (abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩).le
    have h4 : |(4 : ℝ)| = 4 := by norm_num
    have habs : |(1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2| =
        (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹ ^ 2 := abs_of_nonneg (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, h4, habs]
    nlinarith [sq_nonneg (1 + (Real.log (Real.cosh x) - a) ^ 2)⁻¹]

/-- Total static energy of `phiAKK · a` vanishes identically. -/
theorem phiAKK_energy_eq_zero (a : ℝ) :
    ∫ x : ℝ, impurityEnergyDensity Real.tanh prepotentialSG2 0
      (deriv (fun y ↦ phiAKK y a) x) (phiAKK x a) x = 0 := by
  have heq : (fun x : ℝ ↦ impurityEnergyDensity Real.tanh prepotentialSG2 0
      (deriv (fun y ↦ phiAKK y a) x) (phiAKK x a) x) =
      fun x : ℝ ↦ (Real.tanh x * prepotentialSG2 (phiAKK x a)) *
        prepotentialSG2 (phiAKK x a) := by
    funext x
    have hd : deriv (fun y ↦ phiAKK y a) x = Real.tanh x * prepotentialSG2 (phiAKK x a) :=
      (hasDerivAt_phiAKK_x_prepotential x a).deriv
    rw [impurityEnergyDensity_apply, hd]
    ring
  have hint : Integrable (fun x : ℝ ↦
      (Real.tanh x * prepotentialSG2 (phiAKK x a)) * prepotentialSG2 (phiAKK x a)) := by
    rw [← heq]
    exact integrable_phiAKK_energyDensity a
  rw [heq, topologicalCharge_integral_eq_intervalIntegral
    (fun x ↦ hasDerivAt_phiAKK_x_prepotential x a)
    (tendsto_phiAKK_atBot a) (tendsto_phiAKK_atTop a) continuous_prepotentialSG2 hint,
    intervalIntegral.integral_same]

private theorem lipschitzWith_tanh_mul_one_sub_cos (x : ℝ) :
    LipschitzWith 1 (fun y : ℝ ↦ Real.tanh x * (1 - Real.cos y)) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : Real.tanh x * (1 - Real.cos y₁) - Real.tanh x * (1 - Real.cos y₂) =
      Real.tanh x * (Real.cos y₂ - Real.cos y₁) := by ring
  rw [h1, abs_mul]
  have htanh : |Real.tanh x| ≤ 1 :=
    (abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩).le
  have hcos : |Real.cos y₂ - Real.cos y₁| ≤ |y₁ - y₂| := by
    simpa [abs_sub_comm] using Real.abs_cos_sub_cos_le y₁ y₂
  calc |Real.tanh x| * |Real.cos y₂ - Real.cos y₁|
      ≤ 1 * |y₁ - y₂| := mul_le_mul htanh hcos (abs_nonneg _) zero_le_one
    _ = |y₁ - y₂| := one_mul _

private theorem ode_unique_of_bogomolnyiSG2 {φ ψ : ℝ → ℝ} {x₀ : ℝ}
    (hφ : ∀ x, HasDerivAt φ (Real.tanh x * (1 - Real.cos (φ x))) x)
    (hψ : ∀ x, HasDerivAt ψ (Real.tanh x * (1 - Real.cos (ψ x))) x)
    (hx₀ : φ x₀ = ψ x₀) : ∀ x, φ x = ψ x := by
  intro x
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun y ↦ (hφ y).continuousAt
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦ (hψ y).continuousAt
  rcases le_or_gt x₀ x with hle | hlt
  · have hbound := dist_le_of_trajectories_ODE (v := fun t y ↦ Real.tanh t * (1 - Real.cos y))
      (K := 1) (δ := 0) lipschitzWith_tanh_mul_one_sub_cos
      hφ_cont.continuousOn (fun t _ ↦ (hφ t).hasDerivWithinAt)
      hψ_cont.continuousOn (fun t _ ↦ (hψ t).hasDerivWithinAt)
      (by simp [hx₀]) x ⟨hle, le_rfl⟩
    rw [zero_mul] at hbound
    exact dist_le_zero.mp hbound
  · let φ₁ : ℝ → ℝ := fun t ↦ φ (-t)
    let ψ₁ : ℝ → ℝ := fun t ↦ ψ (-t)
    let v₁ : ℝ → ℝ → ℝ := fun t y ↦ -(Real.tanh (-t) * (1 - Real.cos y))
    have hv₁ : ∀ t, LipschitzWith 1 (v₁ t) :=
      fun t ↦ (lipschitzWith_tanh_mul_one_sub_cos (-t)).neg
    have hφ₁ : ∀ t, HasDerivAt φ₁ (v₁ t (φ₁ t)) t := by
      intro t
      have h := (hφ (-t)).comp t (hasDerivAt_neg t)
      rwa [show Real.tanh (-t) * (1 - Real.cos (φ (-t))) * -1 = v₁ t (φ₁ t) by
        dsimp [v₁, φ₁]; ring] at h
    have hψ₁ : ∀ t, HasDerivAt ψ₁ (v₁ t (ψ₁ t)) t := by
      intro t
      have h := (hψ (-t)).comp t (hasDerivAt_neg t)
      rwa [show Real.tanh (-t) * (1 - Real.cos (ψ (-t))) * -1 = v₁ t (ψ₁ t) by
        dsimp [v₁, ψ₁]; ring] at h
    have hbound := dist_le_of_trajectories_ODE (v := v₁) (K := 1) (δ := 0) hv₁
      (hφ_cont.comp continuous_neg).continuousOn (fun t _ ↦ (hφ₁ t).hasDerivWithinAt)
      (hψ_cont.comp continuous_neg).continuousOn (fun t _ ↦ (hψ₁ t).hasDerivWithinAt)
      (by simp [hx₀]) (-x) ⟨neg_le_neg hlt.le, le_rfl⟩
    rw [zero_mul] at hbound
    exact dist_le_zero.mp (by simpa using hbound)

/-- Vacuum isolation: any global solution of `φ' = tanh x * (1 - cos φ)` touching a vacuum
`2 * k * π` is identically equal to `2 * k * π`. -/
theorem eq_const_two_mul_pi_of_bogomolnyi_eq {φ : ℝ → ℝ} {x₀ : ℝ} {k : ℤ}
    (hφ : ∀ x, HasDerivAt φ (Real.tanh x * (1 - Real.cos (φ x))) x)
    (hx₀ : φ x₀ = 2 * (k : ℝ) * Real.pi) :
    ∀ x, φ x = 2 * (k : ℝ) * Real.pi := by
  let ψ : ℝ → ℝ := fun _ ↦ 2 * (k : ℝ) * Real.pi
  have hψ : ∀ x, HasDerivAt ψ (Real.tanh x * (1 - Real.cos (ψ x))) x := by
    intro x
    have hzero : 1 - Real.cos (ψ x) = 0 :=
      (prepotentialSG2_eq_zero_iff (ψ x)).mpr ⟨k, rfl⟩
    rw [hzero, mul_zero]
    exact hasDerivAt_const x _
  exact ode_unique_of_bogomolnyiSG2 hφ hψ hx₀

/-- Vacuum isolation in `2 * tanh x * sin (φ / 2) ^ 2` form. -/
theorem eq_const_two_mul_pi_of_bogomolnyi_sin_eq {φ : ℝ → ℝ} {x₀ : ℝ} {k : ℤ}
    (hφ : ∀ x, HasDerivAt φ (2 * Real.tanh x * Real.sin (φ x / 2) ^ 2) x)
    (hx₀ : φ x₀ = 2 * (k : ℝ) * Real.pi) :
    ∀ x, φ x = 2 * (k : ℝ) * Real.pi := by
  refine eq_const_two_mul_pi_of_bogomolnyi_eq (fun x ↦ ?_) hx₀
  convert hφ x using 1
  rw [← prepotentialSG2_apply, prepotentialSG2_eq_two_mul_sin_sq]
  ring

/-- Global uniqueness / exhaustiveness inside `(0, 2 * π)`: every global solution of
`φ' = 2 * tanh x * sin (φ / 2) ^ 2` attaining a value in `(0, 2 * π)` equals `phiAKK · a` for a
unique modulus `a : ℝ`. -/
theorem bogomolnyiSG2_mem_Ioo_eq_phiAKK {φ : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (2 * Real.tanh x * Real.sin (φ x / 2) ^ 2) x)
    (hex : ∃ x₀, φ x₀ ∈ Ioo 0 (2 * Real.pi)) :
    ∃! a : ℝ, ∀ x, φ x = phiAKK x a := by
  rcases hex with ⟨x₀, hx₀0, hx₀2pi⟩
  let a : ℝ := Real.log (Real.cosh x₀) - Real.tan ((φ x₀ - Real.pi) / 2)
  have hmem : (φ x₀ - Real.pi) / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hmatch : phiAKK x₀ a = φ x₀ := by
    rw [phiAKK_apply]
    have hsub : Real.log (Real.cosh x₀) - a = Real.tan ((φ x₀ - Real.pi) / 2) := by
      dsimp [a]
      ring
    rw [hsub, Real.arctan_tan hmem.1 hmem.2]
    ring
  have hφ_cos : ∀ x, HasDerivAt φ (Real.tanh x * (1 - Real.cos (φ x))) x := by
    intro x
    convert hφ x using 1
    rw [← prepotentialSG2_apply, prepotentialSG2_eq_two_mul_sin_sq]
    ring
  have hψ_cos : ∀ x, HasDerivAt (fun y ↦ phiAKK y a)
      (Real.tanh x * (1 - Real.cos (phiAKK x a))) x :=
    fun x ↦ hasDerivAt_phiAKK_x_prepotential x a
  refine ⟨a, ode_unique_of_bogomolnyiSG2 hφ_cos hψ_cos hmatch.symm, fun b hb ↦ ?_⟩
  have h0 : phiAKK 0 b = phiAKK 0 a := by
    rw [← hb 0, ode_unique_of_bogomolnyiSG2 hφ_cos hψ_cos hmatch.symm 0]
  exact (strictAnti_phiAKK_right 0).injective h0

/-- Complete classification of global solutions to the $sG^2$ Bogomol'nyi-impurity ODE:
every solution `φ` is either a constant vacuum `2 * k * π` or a shifted `2 * k * π + phiAKK · a`
for unique `k : ℤ` and `a : ℝ`. -/
theorem bogomolnyiSG2_exhaustive {φ : ℝ → ℝ}
    (hφ : ∀ x, HasDerivAt φ (2 * Real.tanh x * Real.sin (φ x / 2) ^ 2) x) :
    (∃! k : ℤ, ∀ x, φ x = 2 * (k : ℝ) * Real.pi) ∨
      ∃! p : ℤ × ℝ, ∀ x, φ x = 2 * (p.1 : ℝ) * Real.pi + phiAKK x p.2 := by
  let k : ℤ := ⌊φ 0 / (2 * Real.pi)⌋
  have hk_le : (k : ℝ) ≤ φ 0 / (2 * Real.pi) := Int.floor_le _
  have hk_lt : φ 0 / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hlow : 2 * (k : ℝ) * Real.pi ≤ φ 0 := by
    have := (le_div_iff₀ h2pi).mp hk_le
    linarith
  have hhigh : φ 0 < 2 * ((k : ℝ) + 1) * Real.pi := by
    have := (div_lt_iff₀ h2pi).mp hk_lt
    linarith
  rcases eq_or_lt_of_le hlow with heq | hlt
  · left
    refine ⟨k, eq_const_two_mul_pi_of_bogomolnyi_sin_eq hφ heq.symm, fun k' hk' ↦ ?_⟩
    have hval : 2 * (k' : ℝ) * Real.pi = 2 * (k : ℝ) * Real.pi := by
      rw [← hk' 0, ← heq]
    have hreal : (k' : ℝ) = (k : ℝ) := by
      nlinarith [Real.pi_pos]
    exact Int.cast_injective hreal
  · right
    let ψ : ℝ → ℝ := fun x ↦ φ x - 2 * (k : ℝ) * Real.pi
    have hψ : ∀ x, HasDerivAt ψ (2 * Real.tanh x * Real.sin (ψ x / 2) ^ 2) x := by
      intro x
      have hd := (hφ x).sub_const (2 * (k : ℝ) * Real.pi)
      convert hd using 1
      have harg : φ x / 2 = ψ x / 2 + (k : ℝ) * Real.pi := by
        dsimp [ψ]
        ring
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
        norm_num
      rw [harg, Real.sin_add_int_mul_pi, mul_pow, hsq, one_mul]
    have hex : ∃ x₀, ψ x₀ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨0, by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
    rcases bogomolnyiSG2_mem_Ioo_eq_phiAKK hψ hex with ⟨a, ha, _⟩
    refine ⟨(k, a), fun x ↦ ?_, fun p hp ↦ ?_⟩
    · have := ha x
      dsimp [ψ] at this
      linarith
    · rcases p with ⟨k', a'⟩
      have h0' : φ 0 = 2 * (k' : ℝ) * Real.pi + phiAKK 0 a' := hp 0
      have hmem' := phiAKK_mem_Ioo 0 a'
      have hlow' : 2 * (k' : ℝ) * Real.pi < φ 0 := by linarith [hmem'.1]
      have hhigh' : φ 0 < 2 * ((k' : ℝ) + 1) * Real.pi := by linarith [hmem'.2]
      have hk'_le : (k' : ℝ) ≤ φ 0 / (2 * Real.pi) := (le_div_iff₀ h2pi).mpr (by linarith)
      have hk'_lt : φ 0 / (2 * Real.pi) < (k' : ℝ) + 1 := (div_lt_iff₀ h2pi).mpr (by linarith)
      have hk' : k' = k := (Int.floor_eq_iff.mpr ⟨hk'_le, hk'_lt⟩).symm
      have h0 : φ 0 = 2 * (k : ℝ) * Real.pi + phiAKK 0 a := by
        have := ha 0
        dsimp [ψ] at this
        linarith
      have ha_eq : phiAKK 0 a' = phiAKK 0 a := by
        rw [hk'] at h0'
        linarith
      exact Prod.ext hk' ((strictAnti_phiAKK_right 0).injective ha_eq)

end Papers.arxiv_2210_09068
