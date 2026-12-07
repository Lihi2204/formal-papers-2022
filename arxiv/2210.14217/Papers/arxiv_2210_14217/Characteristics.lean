module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_14217.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Linear, Separable, and Reciprocal Characteristic Solutions

Formalization in Lean with standard Lean axioms of the characteristic map constructions and
reciprocal Bernoulli ODE reduction in Section 2.2.1 of Ayensa-Jiménez, Doweidar, Doblaré, and
Gaffney (`arXiv:2210.14217`):
1. Linear advection characteristic map `linearCharMap`, inverse `linearCharInv`, wavefront
   `linearCharFront`, and time/space/Fréchet derivatives.
2. Separable characteristic implicit relation `separableCharCond`, time-reversal symmetry
   `s = F(-t; x)` for even `g`, uniqueness of initial coordinate `s`, and forward/converse ODE
   equivalence.
3. Reciprocal linear ODE `IsReciprocalCharODE`, derivation from `IsFirstFamilyCharSol` via
   `r = 1 / u`, integrating-factor solution `reciprocalCharSol`, uniqueness, and explicit
   characteristic cell density `charDensitySol`.

## Main declarations

* `linearCharMap`, `linearCharInv`, `linearCharFront`, `linearCharInv_linearCharMap`,
  `linearCharMap_linearCharInv`, `linearCharInv_eq_sub_integral`,
  `hasDerivAt_linearCharMap_time`, `hasDerivAt_linearCharMap_space`,
  `hasDerivAt_linearCharInv_space`, `hasDerivAt_linearCharInv_time`,
  `differentiableAt_uncurry_linearCharInv`.
* `separableCharCond`, `separableCharCond_symm_iff`, `separableCharCond_unique_init`,
  `eq_time_reverse_of_separableCharCond`, `separableCharCond_of_hasDerivAt`,
  `hasDerivAt_of_separableCharCond`.
* `IsReciprocalCharODE`, `isReciprocalCharODE_inv_of_isFirstFamilyCharSol`,
  `reciprocalCharSol`, `charDensitySol`, `charDensitySol_eq_inv_reciprocalCharSol`,
  `charDensitySol_pos`, `reciprocalCharSol_solves`, `eq_reciprocalCharSol_of_sol`,
  `hasDerivWithinAt_charDensitySol`, `hasDerivAt_charDensitySol`,
  `hasDerivWithinAt_charDensitySol_characteristic`.

## Source correspondence

* `template_v1.2.tex`: Section 2.2.1 (`sollin`, `eq:x_sol`,
  `eq:edo`, `eq:edo_sol`, `eq:u_sol_prev`, `eq:u_sol`).

## Formalization Notes

None for the declarations in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

/-! ### 1. Linear and separable characteristic maps (Section 2.2.1) -/

section LinearAndSeparableCharacteristics

/-- Explicit characteristic map `F(t; s)` (`sollin`) for linear advection
`α(t, x) = a(t) x + b(t)`. -/
noncomputable def linearCharMap (a b : ℝ → ℝ) (t s : ℝ) : ℝ :=
  s * Real.exp (∫ η in (0 : ℝ)..t, a η) + ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)

/-- Defining equation for `linearCharMap`. -/
theorem linearCharMap_def (a b : ℝ → ℝ) :
    linearCharMap a b = fun t s ↦ s * Real.exp (∫ η in (0 : ℝ)..t, a η) +
      ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ) := by rfl

/-- Pointwise evaluation of `linearCharMap`. -/
@[simp, grind =] theorem linearCharMap_apply (a b : ℝ → ℝ) (t s : ℝ) :
    linearCharMap a b t s = s * Real.exp (∫ η in (0 : ℝ)..t, a η) +
      ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ) := by rfl

/-- Spatial inverse `G(t; x)` of `linearCharMap a b t`. -/
noncomputable def linearCharInv (a b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (x - ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)) * Real.exp (-∫ η in (0 : ℝ)..t, a η)

/-- Defining equation for `linearCharInv`. -/
theorem linearCharInv_def (a b : ℝ → ℝ) :
    linearCharInv a b = fun t x ↦
      (x - ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)) *
        Real.exp (-∫ η in (0 : ℝ)..t, a η) := by rfl

/-- Pointwise evaluation of `linearCharInv`. -/
@[simp, grind =] theorem linearCharInv_apply (a b : ℝ → ℝ) (t x : ℝ) :
    linearCharInv a b t x =
      (x - ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)) *
        Real.exp (-∫ η in (0 : ℝ)..t, a η) := by rfl

/-- Transition wavefront coordinate `x*(t) = F(t; 0)` for linear advection. -/
noncomputable def linearCharFront (a b : ℝ → ℝ) (t : ℝ) : ℝ := linearCharMap a b t 0

/-- Defining equation for `linearCharFront`. -/
theorem linearCharFront_def (a b : ℝ → ℝ) :
    linearCharFront a b = fun t ↦ linearCharMap a b t 0 := by rfl

/-- Pointwise evaluation of `linearCharFront`. -/
@[simp, grind =] theorem linearCharFront_apply (a b : ℝ → ℝ) (t : ℝ) :
    linearCharFront a b t = linearCharMap a b t 0 := by rfl

theorem linearCharMap_zero (a b : ℝ → ℝ) (s : ℝ) : linearCharMap a b 0 s = s := by simp
theorem linearCharInv_zero (a b : ℝ → ℝ) (x : ℝ) : linearCharInv a b 0 x = x := by simp

theorem linearCharInv_linearCharMap (a b : ℝ → ℝ) (t s : ℝ) :
    linearCharInv a b t (linearCharMap a b t s) = s := by
  simp only [linearCharInv_apply, linearCharMap_apply, add_sub_cancel_right, mul_assoc,
    ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem linearCharMap_linearCharInv (a b : ℝ → ℝ) (t x : ℝ) :
    linearCharMap a b t (linearCharInv a b t x) = x := by
  simp only [linearCharMap_apply, linearCharInv_apply, mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, mul_one, sub_add_cancel]

private lemma integral_b_exp_split {a : ℝ → ℝ} (ha : Continuous a) (b : ℝ → ℝ) (t : ℝ) :
    ∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ) =
      Real.exp (∫ ξ in (0 : ℝ)..t, a ξ) *
        ∫ η in (0 : ℝ)..t, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun η _ ↦ ?_
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (ha.intervalIntegrable (μ := volume) 0 η) (ha.intervalIntegrable (μ := volume) η t)
  rw [show ∫ ξ in η..t, a ξ = (∫ ξ in (0 : ℝ)..t, a ξ) + (-∫ ξ in (0 : ℝ)..η, a ξ) by linarith,
    Real.exp_add]; ring

/-- Factored form `G(t; x) = x exp(-∫₀ᵗ a) - ∫₀ᵗ b(η) exp(-∫₀^η a) dη`. -/
theorem linearCharInv_eq_sub_integral {a b : ℝ → ℝ} (ha : Continuous a) (_hb : Continuous b)
    (t x : ℝ) :
    linearCharInv a b t x = x * Real.exp (-∫ η in (0 : ℝ)..t, a η) -
      ∫ η in (0 : ℝ)..t, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) := by
  rw [linearCharInv_apply, integral_b_exp_split ha b t, sub_mul,
    mul_assoc (Real.exp (∫ ξ in (0 : ℝ)..t, a ξ)),
    mul_comm (∫ y in (0 : ℝ)..t, b y * Real.exp (-∫ ξ in (0 : ℝ)..y, a ξ)),
    ← mul_assoc (Real.exp (∫ ξ in (0 : ℝ)..t, a ξ)), ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_mul]

/-- Time derivative of `linearCharMap a b · s`: `d/dt F(t; s) = a(t) F(t; s) + b(t)`. -/
theorem hasDerivAt_linearCharMap_time {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (t s : ℝ) :
    HasDerivAt (fun τ ↦ linearCharMap a b τ s) (a t * linearCharMap a b t s + b t) t := by
  let E : ℝ → ℝ := fun τ ↦ Real.exp (∫ ξ in (0 : ℝ)..τ, a ξ)
  let I : ℝ → ℝ := fun τ ↦ s + ∫ η in (0 : ℝ)..τ, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ)
  have hE : HasDerivAt E (a t * E t) t := by
    simpa only [E, mul_comm] using (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have hI_cont : Continuous fun η ↦ b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) :=
    hb.mul (Real.continuous_exp.comp (Continuous.neg
      (intervalIntegral.continuous_primitive (fun x y ↦ ha.intervalIntegrable x y) 0)))
  have hI : HasDerivAt I (b t * Real.exp (-∫ ξ in (0 : ℝ)..t, a ξ)) t := by
    simpa only [I, zero_add] using
      (hasDerivAt_const t s).fun_add ((hI_cont.integral_hasStrictDerivAt 0 t).hasDerivAt)
  rw [show (fun τ ↦ linearCharMap a b τ s) = fun τ ↦ E τ * I τ by
    ext τ; simp only [linearCharMap_apply, E, I, integral_b_exp_split ha b τ]; ring]
  refine (hE.fun_mul hI).congr_deriv ?_
  have hmul : Real.exp (∫ ξ in (0 : ℝ)..t, a ξ) *
      (b t * Real.exp (-∫ ξ in (0 : ℝ)..t, a ξ)) = b t := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  dsimp only [E, I]
  rw [show a t * Real.exp (∫ ξ in (0 : ℝ)..t, a ξ) *
        (s + ∫ η in (0 : ℝ)..t, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ)) +
      Real.exp (∫ ξ in (0 : ℝ)..t, a ξ) * (b t * Real.exp (-∫ ξ in (0 : ℝ)..t, a ξ)) =
    a t * linearCharMap a b t s + b t by
      rw [hmul, linearCharMap_apply, integral_b_exp_split ha b t]; ring]

/-- Spatial derivative of `linearCharMap a b t` with respect to `s`. -/
theorem hasDerivAt_linearCharMap_space (a b : ℝ → ℝ) (t s : ℝ) :
    HasDerivAt (linearCharMap a b t) (Real.exp (∫ η in (0 : ℝ)..t, a η)) s := by
  simpa only [one_mul, add_zero, linearCharMap_def] using
    ((hasDerivAt_id' s).mul_const (Real.exp (∫ η in (0 : ℝ)..t, a η))).fun_add
      (hasDerivAt_const s (∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)))

/-- Spatial derivative of `linearCharInv a b t` with respect to `x`. -/
theorem hasDerivAt_linearCharInv_space (a b : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (linearCharInv a b t) (Real.exp (-∫ η in (0 : ℝ)..t, a η)) x := by
  simpa only [sub_zero, one_mul, linearCharInv_def] using
    ((hasDerivAt_id' x).fun_sub (hasDerivAt_const x
      (∫ η in (0 : ℝ)..t, b η * Real.exp (∫ ξ in η..t, a ξ)))).mul_const
      (Real.exp (-∫ η in (0 : ℝ)..t, a η))

/-- Time derivative of `linearCharInv a b · x`. -/
theorem hasDerivAt_linearCharInv_time {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (t x : ℝ) :
    HasDerivAt (fun τ ↦ linearCharInv a b τ x)
      (-(a t * x + b t) * Real.exp (-∫ η in (0 : ℝ)..t, a η)) t := by
  have hE : HasDerivAt (fun τ ↦ Real.exp (-∫ η in (0 : ℝ)..τ, a η))
      ((-a t) * Real.exp (-∫ η in (0 : ℝ)..t, a η)) t := by
    simpa only [mul_comm] using (ha.integral_hasStrictDerivAt 0 t).hasDerivAt.fun_neg.exp
  have hI_cont : Continuous fun η ↦ b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) :=
    hb.mul (Real.continuous_exp.comp (Continuous.neg
      (intervalIntegral.continuous_primitive (fun u v ↦ ha.intervalIntegrable u v) 0)))
  rw [show (fun τ ↦ linearCharInv a b τ x) = fun τ ↦
      x * Real.exp (-∫ η in (0 : ℝ)..τ, a η) -
        ∫ η in (0 : ℝ)..τ, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) by
    ext τ; exact linearCharInv_eq_sub_integral ha hb τ x]
  exact ((hE.const_mul x).fun_sub (hI_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv
    (by ring)

/-- Full Fréchet differentiability of `Function.uncurry (linearCharInv a b)` on `ℝ × ℝ`. -/
theorem differentiableAt_uncurry_linearCharInv {a b : ℝ → ℝ} (ha : Continuous a)
    (hb : Continuous b) (p : ℝ × ℝ) :
    DifferentiableAt ℝ (Function.uncurry (linearCharInv a b)) p := by
  have hE_cont : Continuous fun τ ↦ Real.exp (-∫ η in (0 : ℝ)..τ, a η) :=
    Real.continuous_exp.comp (Continuous.neg
      (intervalIntegral.continuous_primitive (fun u v ↦ ha.intervalIntegrable u v) 0))
  have hE : DifferentiableAt ℝ (fun τ ↦ Real.exp (-∫ η in (0 : ℝ)..τ, a η)) p.1 :=
    (ha.integral_hasStrictDerivAt 0 p.1).hasDerivAt.fun_neg.exp.differentiableAt
  have hI : DifferentiableAt ℝ
      (fun τ ↦ ∫ η in (0 : ℝ)..τ, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ)) p.1 :=
    ((hb.mul hE_cont).integral_hasStrictDerivAt 0 p.1).hasDerivAt.differentiableAt
  rw [show Function.uncurry (linearCharInv a b) = fun q : ℝ × ℝ ↦
      q.2 * Real.exp (-∫ η in (0 : ℝ)..q.1, a η) -
        ∫ η in (0 : ℝ)..q.1, b η * Real.exp (-∫ ξ in (0 : ℝ)..η, a ξ) by
    ext q; exact linearCharInv_eq_sub_integral ha hb q.1 q.2]
  exact (differentiableAt_snd.mul (hE.comp p differentiableAt_fst)).sub
    (hI.comp p differentiableAt_fst)

/-- Separable characteristic implicit relation (`eq:x_sol`):
`∫_s^x (f z)⁻¹ dz = ∫₀^t g(η) dη`. -/
def separableCharCond (f g : ℝ → ℝ) (s x t : ℝ) : Prop :=
  ∫ z in s..x, (f z)⁻¹ = ∫ η in (0 : ℝ)..t, g η

/-- Characterization of `separableCharCond`. -/
@[simp, grind =] theorem separableCharCond_iff (f g : ℝ → ℝ) (s x t : ℝ) :
    separableCharCond f g s x t ↔ ∫ z in s..x, (f z)⁻¹ = ∫ η in (0 : ℝ)..t, g η := by rfl

/-- Symmetry of `separableCharCond` under `(s, x, t) ↦ (x, s, -t)` when `g` is even. -/
theorem separableCharCond_symm_iff {f g : ℝ → ℝ} (hg : Function.Even g) (s x t : ℝ) :
    separableCharCond f g x s (-t) ↔ separableCharCond f g s x t := by
  simp only [separableCharCond_iff]
  have h1 : ∫ z in x..s, (f z)⁻¹ = -∫ z in s..x, (f z)⁻¹ := intervalIntegral.integral_symm s x
  have h2 : ∫ η in (0 : ℝ)..(-t), g η = -∫ η in (0 : ℝ)..t, g η := by
    rw [intervalIntegral.integral_symm (-t) 0]
    have hcomp := intervalIntegral.integral_comp_neg g (a := 0) (b := t)
    simp only [neg_zero] at hcomp
    rw [show ∫ η in (0 : ℝ)..t, g (-η) = ∫ η in (0 : ℝ)..t, g η from
      intervalIntegral.integral_congr fun η _ ↦ hg η] at hcomp
    linarith
  rw [h1, h2]; exact neg_inj

private lemma integral_inv_eq_zero_imp_eq {f : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    (hf : ContinuousOn f Ω) (hf_nz : ∀ z ∈ Ω, f z ≠ 0) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Ω) (hs₂ : s₂ ∈ Ω) (hz : ∫ z in s₁..s₂, (f z)⁻¹ = 0) : s₁ = s₂ := by
  wlog hlt : s₁ < s₂ generalizing s₁ s₂
  · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hgt
    · rfl
    · rw [intervalIntegral.integral_symm s₂ s₁, neg_eq_zero] at hz
      exact (this hs₂ hs₁ hz hgt).symm
  have hsub : Icc s₁ s₂ ⊆ Ω := hΩ.out hs₁ hs₂
  have hcont : ContinuousOn (fun z ↦ (f z)⁻¹) (Icc s₁ s₂) :=
    (hf.mono hsub).inv₀ fun z hz' ↦ hf_nz z (hsub hz')
  have hsign : (∀ z ∈ Icc s₁ s₂, 0 < (f z)⁻¹) ∨ (∀ z ∈ Icc s₁ s₂, (f z)⁻¹ < 0) := by
    have hne : ∀ z ∈ Icc s₁ s₂, (f z)⁻¹ ≠ 0 := fun z hz' ↦ inv_ne_zero (hf_nz z (hsub hz'))
    by_contra hnot; rw [not_or] at hnot; rcases hnot with ⟨hnp, hnn⟩; push Not at hnp hnn
    obtain ⟨z₁, hz₁, hz₁_le⟩ := hnp; obtain ⟨z₂, hz₂, hz₂_ge⟩ := hnn
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := intermediate_value_uIcc
      (hcont.mono ((convex_Icc s₁ s₂).ordConnected.uIcc_subset hz₁ hz₂))
      ⟨(min_le_left _ _).trans hz₁_le, hz₂_ge.trans (le_max_right _ _)⟩
    exact hne z₀ ((convex_Icc s₁ s₂).ordConnected.uIcc_subset hz₁ hz₂ hz₀) hz₀_eq
  rcases hsign with hpos | hneg
  · linarith [intervalIntegral.intervalIntegral_pos_of_pos_on
      (hcont.mono (by rw [uIcc_of_le hlt.le])).intervalIntegrable
      (fun z hz' ↦ hpos z (Ioo_subset_Icc_self hz')) hlt]
  · have hneg_cont : ContinuousOn (fun z ↦ -(f z)⁻¹) (uIcc s₁ s₂) := by
      rw [uIcc_of_le hlt.le]; exact continuous_neg.comp_continuousOn hcont
    have := intervalIntegral.intervalIntegral_pos_of_pos_on hneg_cont.intervalIntegrable
      (fun z hz' ↦ neg_pos.mpr (hneg z (Ioo_subset_Icc_self hz'))) hlt
    rw [intervalIntegral.integral_neg] at this; linarith

/-- Uniqueness of the initial coordinate `s` solving `separableCharCond`. -/
theorem separableCharCond_unique_init {f g : ℝ → ℝ} {Ω : Set ℝ} (hΩ : Ω.OrdConnected)
    (hf : ContinuousOn f Ω) (hf_nz : ∀ z ∈ Ω, f z ≠ 0) {s₁ s₂ x t : ℝ}
    (hs₁ : s₁ ∈ Ω) (hs₂ : s₂ ∈ Ω) (hx : x ∈ Ω)
    (h1 : separableCharCond f g s₁ x t) (h2 : separableCharCond f g s₂ x t) :
    s₁ = s₂ := by
  have hi₁ : IntervalIntegrable (fun z ↦ (f z)⁻¹) volume s₁ x :=
    ((hf.mono (hΩ.uIcc_subset hs₁ hx)).inv₀ fun z hz ↦
      hf_nz z (hΩ.uIcc_subset hs₁ hx hz)).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun z ↦ (f z)⁻¹) volume x s₂ :=
    ((hf.mono (hΩ.uIcc_subset hx hs₂)).inv₀ fun z hz ↦
      hf_nz z (hΩ.uIcc_subset hx hs₂ hz)).intervalIntegrable
  have h1' : ∫ z in s₁..x, (f z)⁻¹ = ∫ η in (0 : ℝ)..t, g η := h1
  have h2' : ∫ z in x..s₂, (f z)⁻¹ = -∫ η in (0 : ℝ)..t, g η := by
    rw [intervalIntegral.integral_symm s₂ x]; linarith [h2.symm]
  exact integral_inv_eq_zero_imp_eq hΩ hf hf_nz hs₁ hs₂ (by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, h1', h2', add_neg_cancel])

/-- Time-reversal identity `s = F(-t; x)` for separable characteristics with even `g`. -/
theorem eq_time_reverse_of_separableCharCond {f g : ℝ → ℝ} {F G : ℝ → ℝ → ℝ} {Ω : Set ℝ}
    (hΩ : Ω.OrdConnected) (hf : ContinuousOn f Ω) (hf_nz : ∀ z ∈ Ω, f z ≠ 0)
    (hg : Function.Even g) {t x : ℝ} (hx : x ∈ Ω) (hG : G t x ∈ Ω) (hF : F (-t) x ∈ Ω)
    (hsolG : separableCharCond f g (G t x) x t)
    (hsolF : separableCharCond f g x (F (-t) x) (-t)) :
    G t x = F (-t) x :=
  separableCharCond_unique_init hΩ hf hf_nz hG hF hx hsolG
    ((separableCharCond_symm_iff hg (F (-t) x) x t).mp hsolF)

/-- Any differentiable curve `x(τ)` with `x(0) = s` and `x'(τ) = f(x(τ)) g(τ)` satisfies
`separableCharCond f g s (x t) t`. -/
theorem separableCharCond_of_hasDerivAt {f g x : ℝ → ℝ} {s t : ℝ} {Ω : Set ℝ}
    (hf : ContinuousOn f Ω) (hf_nz : ∀ z ∈ Ω, f z ≠ 0)
    (hg : ContinuousOn g (uIcc 0 t)) (hx0 : x 0 = s)
    (hx_mem : ∀ η ∈ uIcc 0 t, x η ∈ Ω)
    (hx_deriv : ∀ η ∈ uIcc 0 t, HasDerivAt x (f (x η) * g η) η) :
    separableCharCond f g s (x t) t := by
  rw [separableCharCond_iff, ← hx0]
  have hf_comp : ContinuousOn (fun z ↦ (f z)⁻¹) (x '' uIcc 0 t) :=
    (hf.mono (image_subset_iff.mpr hx_mem)).inv₀ fun z hz ↦
      by rcases hz with ⟨η, hη, rfl⟩; exact hf_nz (x η) (hx_mem η hη)
  have hx'_cont : ContinuousOn (fun η ↦ f (x η) * g η) (uIcc 0 t) :=
    (hf.comp (fun η hη ↦ (hx_deriv η hη).continuousAt.continuousWithinAt) hx_mem).mul hg
  rw [← intervalIntegral.integral_comp_mul_deriv' hx_deriv hx'_cont hf_comp]
  refine intervalIntegral.integral_congr fun η hη ↦ ?_
  simp only [Function.comp_def, inv_mul_cancel_left₀ (hf_nz (x η) (hx_mem η hη))]

/-- Conversely, a differentiable trajectory `x(τ)` satisfying `separableCharCond f g s (x τ) τ`
locally near `τ` solves `x'(τ) = f(x(τ)) g(τ)`. -/
theorem hasDerivAt_of_separableCharCond {f g x : ℝ → ℝ} {s τ : ℝ} {Ω J : Set ℝ}
    (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) (hf_nz : ∀ z ∈ Ω, f z ≠ 0)
    (hJ : IsOpen J) (hτJ : τ ∈ J) (hg : ContinuousOn g J)
    (hx_mem : x τ ∈ Ω) (hx_deriv : DifferentiableAt ℝ x τ)
    (hcond : ∀ᶠ σ in 𝓝 τ, separableCharCond f g s (x σ) σ)
    (hInt_x : IntervalIntegrable (fun z ↦ (f z)⁻¹) volume s (x τ))
    (hInt_g : IntervalIntegrable g volume 0 τ) :
    HasDerivAt x (f (x τ) * g τ) τ := by
  have hfinv_cont : ContinuousAt (fun z ↦ (f z)⁻¹) (x τ) :=
    ((hf (x τ) hx_mem).inv₀ (hf_nz (x τ) hx_mem)).continuousAt (hΩ.mem_nhds hx_mem)
  have hfinv_meas : StronglyMeasurableAtFilter (fun z ↦ (f z)⁻¹) (𝓝 (x τ)) volume :=
    (ContinuousAt.stronglyMeasurableAtFilter hΩ fun z hz ↦
      ((hf z hz).inv₀ (hf_nz z hz)).continuousAt (hΩ.mem_nhds hz)) (x τ) hx_mem
  have hg_at : ContinuousAt g τ := (hg τ hτJ).continuousAt (hJ.mem_nhds hτJ)
  have hg_meas : StronglyMeasurableAtFilter g (𝓝 τ) volume :=
    (ContinuousAt.stronglyMeasurableAtFilter hJ fun σ hσ ↦
      (hg σ hσ).continuousAt (hJ.mem_nhds hσ)) τ hτJ
  have hLHS : HasDerivAt (fun σ ↦ ∫ w in s..(x σ), (f w)⁻¹) ((f (x τ))⁻¹ * deriv x τ) τ :=
    (intervalIntegral.integral_hasDerivAt_right hInt_x hfinv_meas hfinv_cont).comp τ
      hx_deriv.hasDerivAt
  have hRHS : HasDerivAt (fun σ ↦ ∫ w in s..(x σ), (f w)⁻¹) (g τ) τ :=
    (intervalIntegral.integral_hasDerivAt_right hInt_g hg_meas hg_at).congr_of_eventuallyEq
      (hcond.mono fun σ hσ ↦ hσ)
  have hdx : deriv x τ = f (x τ) * g τ := by
    rw [← one_mul (deriv x τ), ← mul_inv_cancel₀ (hf_nz (x τ) hx_mem), mul_assoc, hLHS.unique hRHS]
  exact hdx ▸ hx_deriv.hasDerivAt

end LinearAndSeparableCharacteristics

/-! ### 2. Reciprocal linear ODE and characteristic density (Section 2.2.1) -/

section ReciprocalODE

/-- Reciprocal linear characteristic ODE (`eq:edo`): `r'(τ) + p(τ) r(τ) = q(τ)`. -/
def IsReciprocalCharODE (p q : ℝ → ℝ) (u₀ : ℝ) (I : Set ℝ) (r : ℝ → ℝ) : Prop :=
  0 ∈ I ∧ r 0 = u₀⁻¹ ∧ ∀ τ ∈ I, HasDerivWithinAt r (q τ - p τ * r τ) I τ

/-- Characterization of `IsReciprocalCharODE`. -/
@[simp, grind =] theorem isReciprocalCharODE_iff (p q : ℝ → ℝ) (u₀ : ℝ) (I : Set ℝ)
    (r : ℝ → ℝ) :
    IsReciprocalCharODE p q u₀ I r ↔
      0 ∈ I ∧ r 0 = u₀⁻¹ ∧ ∀ τ ∈ I, HasDerivWithinAt r (q τ - p τ * r τ) I τ := by rfl

/-- Change of variables `r = 1 / u` along a nonvanishing first-family characteristic yields
`IsReciprocalCharODE` (`eq:edo`). -/
theorem isReciprocalCharODE_inv_of_isFirstFamilyCharSol {α β : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {s : ℝ}
    {I : Set ℝ} {t x u : ℝ → ℝ} (hsol : IsFirstFamilyCharSol α β u₀ s I t x u)
    (hu_nz : ∀ τ ∈ I, u τ ≠ 0) :
    IsReciprocalCharODE (fun τ ↦ β (t τ) (x τ) - deriv (α (t τ)) (x τ))
      (fun τ ↦ β (t τ) (x τ)) (u₀ s) I (fun τ ↦ (u τ)⁻¹) := by
  rcases (isFirstFamilyCharSol_iff α β u₀ s I t x u).mp hsol with ⟨h0, _, _, hu0, hder⟩
  refine ⟨h0, by simp [hu0], fun τ hτ ↦ ?_⟩
  have hu' := (hder τ hτ).2.2.2
  have hinv := hu'.inv (hu_nz τ hτ)
  refine hinv.congr_deriv ?_
  have hnz := hu_nz τ hτ
  field_simp [hnz]; ring

/-- Explicit integrating-factor solution (`eq:edo_sol`). -/
noncomputable def reciprocalCharSol (p q : ℝ → ℝ) (u₀ τ : ℝ) : ℝ :=
  Real.exp (-∫ η in (0 : ℝ)..τ, p η) *
    (u₀⁻¹ + ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ))

/-- Defining equation for `reciprocalCharSol`. -/
theorem reciprocalCharSol_def (p q : ℝ → ℝ) (u₀ : ℝ) :
    reciprocalCharSol p q u₀ = fun τ ↦ Real.exp (-∫ η in (0 : ℝ)..τ, p η) *
      (u₀⁻¹ + ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) := by rfl

/-- Pointwise evaluation of `reciprocalCharSol`. -/
@[simp, grind =] theorem reciprocalCharSol_apply (p q : ℝ → ℝ) (u₀ τ : ℝ) :
    reciprocalCharSol p q u₀ τ = Real.exp (-∫ η in (0 : ℝ)..τ, p η) *
      (u₀⁻¹ + ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) := by rfl

/-- Explicit characteristic cell-density formula (`eq:u_sol_prev` / `eq:u_sol`). -/
noncomputable def charDensitySol (u₀ : ℝ) (p q : ℝ → ℝ) (τ : ℝ) : ℝ :=
  (u₀ * Real.exp (∫ η in (0 : ℝ)..τ, p η)) /
    (1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ))

/-- Defining equation for `charDensitySol`. -/
theorem charDensitySol_def (u₀ : ℝ) (p q : ℝ → ℝ) :
    charDensitySol u₀ p q = fun τ ↦ (u₀ * Real.exp (∫ η in (0 : ℝ)..τ, p η)) /
      (1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) := by rfl

/-- Pointwise evaluation of `charDensitySol`. -/
@[simp, grind =] theorem charDensitySol_apply (u₀ : ℝ) (p q : ℝ → ℝ) (τ : ℝ) :
    charDensitySol u₀ p q τ = (u₀ * Real.exp (∫ η in (0 : ℝ)..τ, p η)) /
      (1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) := by rfl

theorem reciprocalCharSol_zero (p q : ℝ → ℝ) (u₀ : ℝ) :
    reciprocalCharSol p q u₀ 0 = u₀⁻¹ := by simp

theorem charDensitySol_zero_time (u₀ : ℝ) (p q : ℝ → ℝ) :
    charDensitySol u₀ p q 0 = u₀ := by simp

theorem charDensitySol_zero_init (p q : ℝ → ℝ) (τ : ℝ) :
    charDensitySol 0 p q τ = 0 := by simp

/-- When `u₀ ≠ 0`, `charDensitySol u₀ p q τ = (reciprocalCharSol p q u₀ τ)⁻¹`. -/
theorem charDensitySol_eq_inv_reciprocalCharSol {u₀ : ℝ} (hu₀ : u₀ ≠ 0) (p q : ℝ → ℝ) (τ : ℝ) :
    charDensitySol u₀ p q τ = (reciprocalCharSol p q u₀ τ)⁻¹ := by
  simp only [charDensitySol_apply, reciprocalCharSol_apply, mul_inv_rev, Real.exp_neg, inv_inv]
  field_simp [hu₀]

/-- Positivity of `charDensitySol` whenever `0 < u₀` and the denominator is positive. -/
theorem charDensitySol_pos {u₀ : ℝ} {p q : ℝ → ℝ} {τ : ℝ} (hu₀ : 0 < u₀)
    (hden : 0 < 1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) :
    0 < charDensitySol u₀ p q τ :=
  div_pos (mul_pos hu₀ (Real.exp_pos _)) hden

private lemma hasDerivWithinAt_integral_of_Icc {I : Set ℝ} (h0 : 0 ∈ I) (hIc : I.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {a b τ : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (hτ : τ ∈ Icc a b) (hab : a ≤ b) :
    HasDerivWithinAt (fun x ↦ ∫ η in (0 : ℝ)..x, f η) (f τ) (Icc a b) τ := by
  let f' : ℝ → ℝ := fun x ↦ f (projIcc a b hab x)
  have hf' : Continuous f' :=
    (hf.mono (hIc.out ha hb)).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.mem _
  have hder := (hf'.integral_hasStrictDerivAt 0 τ).hasDerivAt.hasDerivWithinAt (s := Icc a b)
  rw [show f' τ = f τ by simp [f', projIcc_of_mem hab hτ]] at hder
  let c : ℝ := (∫ η in (0 : ℝ)..a, f η) - ∫ η in (0 : ℝ)..a, f' η
  have heq : ∀ x ∈ Icc a b, ∫ η in (0 : ℝ)..x, f η = c + ∫ η in (0 : ℝ)..x, f' η := by
    intro x hx
    have h_ax : ∫ η in a..x, f η = ∫ η in a..x, f' η :=
      intervalIntegral.integral_congr fun η hη ↦ by
        simp [f', projIcc_of_mem hab
          ((convex_Icc a b).ordConnected.uIcc_subset (left_mem_Icc.mpr hab) hx hη)]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      ((hf.mono (hIc.uIcc_subset h0 ha)).intervalIntegrable (μ := volume))
      ((hf.mono (hIc.out ha hb)).mono ((convex_Icc a b).ordConnected.uIcc_subset
        (left_mem_Icc.mpr hab) hx) |>.intervalIntegrable (μ := volume))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf'.intervalIntegrable (μ := volume) 0 a) (hf'.intervalIntegrable (μ := volume) a x)
    dsimp only [c]; linarith
  simpa using ((hasDerivWithinAt_const τ (Icc a b) c).fun_add hder).congr_of_eventuallyEq
    (eventually_of_mem self_mem_nhdsWithin heq) (heq τ hτ)

private lemma hasDerivWithinAt_intervalIntegral_of_continuousOn {I : Set ℝ}
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) {f : ℝ → ℝ} (hf : ContinuousOn f I) {τ : ℝ}
    (hτ : τ ∈ I) :
    HasDerivWithinAt (fun x ↦ ∫ η in (0 : ℝ)..x, f η) (f τ) I τ := by
  by_cases hlt : ∃ a ∈ I, a < τ
  · obtain ⟨a, ha, haτ⟩ := hlt
    by_cases hgt : ∃ b ∈ I, τ < b
    · obtain ⟨b, hb, hτb⟩ := hgt
      exact ((hasDerivWithinAt_integral_of_Icc h0 hIc hf ha hb ⟨haτ.le, hτb.le⟩
        (haτ.trans hτb).le).hasDerivAt (mem_nhds_iff.mpr ⟨Ioo a b, Ioo_subset_Icc_self,
        isOpen_Ioo, ⟨haτ, hτb⟩⟩)).hasDerivWithinAt
    · push Not at hgt
      exact (hasDerivWithinAt_integral_of_Icc h0 hIc hf ha hτ (right_mem_Icc.mpr haτ.le)
        haτ.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Ici a, Ici_mem_nhds haτ, fun y hy ↦ ⟨hy.1, hgt y hy.2⟩⟩)
  · push Not at hlt
    by_cases hgt : ∃ b ∈ I, τ < b
    · obtain ⟨b, hb, hτb⟩ := hgt
      exact (hasDerivWithinAt_integral_of_Icc h0 hIc hf hτ hb (left_mem_Icc.mpr hτb.le)
        hτb.le).mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iic b, Iic_mem_nhds hτb, fun y hy ↦ ⟨hlt y hy.2, hy.1⟩⟩)
    · push Not at hgt
      rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      exact fun _ _ ↦ Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        obtain rfl : x = τ := le_antisymm (hgt x hx) (hlt x hx); simp

/-- On any order-connected set `I` containing `0` on which `p, q` are continuous,
`reciprocalCharSol p q u₀` solves `IsReciprocalCharODE p q u₀ I`. -/
theorem reciprocalCharSol_solves {p q : ℝ → ℝ} {u₀ : ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) (hp : ContinuousOn p I) (hq : ContinuousOn q I) :
    IsReciprocalCharODE p q u₀ I (reciprocalCharSol p q u₀) := by
  refine ⟨h0, reciprocalCharSol_zero p q u₀, fun τ hτ ↦ ?_⟩
  have hP : ∀ σ ∈ I, HasDerivWithinAt (fun x ↦ ∫ η in (0 : ℝ)..x, p η) (p σ) I σ :=
    fun σ hσ ↦ hasDerivWithinAt_intervalIntegral_of_continuousOn hIc h0 hp hσ
  have hQ_cont : ContinuousOn (fun η ↦ q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) I :=
    hq.mul fun σ hσ ↦ (hP σ hσ).exp.continuousWithinAt
  have hprod := (hP τ hτ).fun_neg.exp.fun_mul
    ((hasDerivWithinAt_const τ I u₀⁻¹).fun_add
      (hasDerivWithinAt_intervalIntegral_of_continuousOn hIc h0 hQ_cont hτ))
  refine hprod.congr_deriv ?_
  have hcancel : Real.exp (-∫ η in (0 : ℝ)..τ, p η) *
      (q τ * Real.exp (∫ ξ in (0 : ℝ)..τ, p ξ)) = q τ := by
    rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  simp only [reciprocalCharSol_apply, zero_add]; linarith [hcancel]

/-- Global uniqueness of `IsReciprocalCharODE` on any order-connected set `I` containing `0`. -/
theorem eq_reciprocalCharSol_of_sol {p q r : ℝ → ℝ} {u₀ : ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    (hr : IsReciprocalCharODE p q u₀ I r) :
    ∀ τ ∈ I, r τ = reciprocalCharSol p q u₀ τ := by
  rcases hr with ⟨h0, hr0, hr'⟩
  have hsol := reciprocalCharSol_solves (u₀ := u₀) hIc h0 hp hq
  let d : ℝ → ℝ := fun τ ↦ r τ - reciprocalCharSol p q u₀ τ
  have hd : ∀ τ ∈ I, HasDerivWithinAt d ((-p τ) • d τ) I τ := fun τ hτ ↦
    ((hr' τ hτ).fun_sub (hsol.2.2 τ hτ)).congr_deriv (by simp only [d, smul_eq_mul]; ring)
  intro τ hτ
  have hid := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul hIc hp.neg hd h0 hτ
  rw [show d 0 = 0 by simp [d, hr0], smul_zero] at hid
  exact sub_eq_zero.mp hid

/-- Derivative of `charDensitySol u₀ p q` within an order-connected set `I` containing `0`. -/
theorem hasDerivWithinAt_charDensitySol {u₀ : ℝ} {p q : ℝ → ℝ} {I : Set ℝ}
    (hIc : I.OrdConnected) (h0 : 0 ∈ I) (hp : ContinuousOn p I) (hq : ContinuousOn q I)
    {τ : ℝ} (hτ : τ ∈ I)
    (hden : 1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ) ≠ 0) :
    HasDerivWithinAt (charDensitySol u₀ p q)
      (charDensitySol u₀ p q τ * (p τ - q τ * charDensitySol u₀ p q τ)) I τ := by
  let E : ℝ → ℝ := fun x ↦ Real.exp (∫ η in (0 : ℝ)..x, p η)
  have hP : ∀ σ ∈ I, HasDerivWithinAt (fun x ↦ ∫ η in (0 : ℝ)..x, p η) (p σ) I σ :=
    fun σ hσ ↦ hasDerivWithinAt_intervalIntegral_of_continuousOn hIc h0 hp hσ
  have hE : ∀ σ ∈ I, HasDerivWithinAt E (E σ * p σ) I σ := fun σ hσ ↦ (hP σ hσ).exp
  have hQ_cont : ContinuousOn (fun η ↦ q η * E η) I :=
    hq.mul fun σ hσ ↦ (hE σ hσ).continuousWithinAt
  have hdiv := ((hE τ hτ).const_mul u₀).fun_div
    ((hasDerivWithinAt_const τ I (1 : ℝ)).fun_add
      ((hasDerivWithinAt_intervalIntegral_of_continuousOn hIc h0 hQ_cont hτ).const_mul u₀)) hden
  rw [show (fun x ↦ u₀ * E x / (1 + u₀ * ∫ η in (0 : ℝ)..x, q η * E η)) =
    charDensitySol u₀ p q from rfl] at hdiv
  refine hdiv.congr_deriv ?_
  set D₀ : ℝ := 1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * E η
  have hD₀ : D₀ ≠ 0 := hden
  simp only [charDensitySol_apply, zero_add]
  change (u₀ * (E τ * p τ) * D₀ - u₀ * E τ * (u₀ * (q τ * E τ))) / D₀ ^ 2 =
    (u₀ * E τ / D₀) * (p τ - q τ * (u₀ * E τ / D₀))
  field_simp [hD₀]

/-- Open-neighborhood `HasDerivAt` version of `hasDerivWithinAt_charDensitySol`. -/
theorem hasDerivAt_charDensitySol {u₀ : ℝ} {p q : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hp : ContinuousOn p I) (hq : ContinuousOn q I) {τ : ℝ} (hτ : τ ∈ I)
    (hden : 1 + u₀ * ∫ η in (0 : ℝ)..τ, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ) ≠ 0) :
    HasDerivAt (charDensitySol u₀ p q)
      (charDensitySol u₀ p q τ * (p τ - q τ * charDensitySol u₀ p q τ)) τ :=
  (hasDerivWithinAt_charDensitySol hIc h0 hp hq hτ hden).hasDerivAt (hI.mem_nhds hτ)

/-- Along `x(τ)`, `charDensitySol u₀ (β - H) β` solves `eq:cF1c_general`. -/
theorem hasDerivWithinAt_charDensitySol_characteristic {u₀ : ℝ} {β : ℝ → ℝ → ℝ}
    {x H : ℝ → ℝ} {I : Set ℝ} (hIc : I.OrdConnected) (h0 : 0 ∈ I)
    (hβ : ContinuousOn (fun η ↦ β η (x η)) I) (hH : ContinuousOn H I)
    {τ : ℝ} (hτ : τ ∈ I)
    (hden : 1 + u₀ * ∫ η in (0 : ℝ)..τ,
      β η (x η) * Real.exp (∫ ξ in (0 : ℝ)..η, (β ξ (x ξ) - H ξ)) ≠ 0) :
    HasDerivWithinAt (charDensitySol u₀ (fun η ↦ β η (x η) - H η) (fun η ↦ β η (x η)))
      (charDensitySol u₀ (fun η ↦ β η (x η) - H η) (fun η ↦ β η (x η)) τ *
        (β τ (x τ) * (1 - charDensitySol u₀ (fun η ↦ β η (x η) - H η) (fun η ↦ β η (x η)) τ) -
          H τ)) I τ :=
  (hasDerivWithinAt_charDensitySol hIc h0 (hβ.fun_sub hH) hβ hτ hden).congr_deriv (by ring)

end ReciprocalODE

end Papers.arxiv_2210_14217
