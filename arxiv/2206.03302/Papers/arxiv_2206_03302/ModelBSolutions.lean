module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronikos Paliathanasis, "Analytic
   solution and Noether symmetries for the hyperbolic inflationary model in the Jordan frame",
   arXiv:2206.03302 (v1), https://arxiv.org/abs/2206.03302, DOI:
   https://doi.org/10.3390/universe8060325. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03302.Defs
public import Papers.arxiv_2206_03302.FieldEquations
public import Papers.arxiv_2206_03302.ModelB
public import Papers.arxiv_2206_03302.NoetherFramework
public import Papers.arxiv_2206_03302.NoetherSymmetries

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Model B: Conservation Law, Power-Law Solution, and Acceleration

Formalizes the second half of Section 4.2 (`Model B`) of `arXiv:2206.03302v1`: the first integral
`\tilde{I}_1` from `\label{s11}` and its exact proportionality `\tilde{I}_1 \simeq I(\bar{X}_3)`
via `noetherIntegral`, the closed-form power-law solution `(a(t), Ξ(t), ψ₀)` (verified against
both the repaired Model B equations and the Section 2 cosmological / Euler–Lagrange equations),
the Hubble function and effective equation of state `w_eff`, the exact cosmic acceleration
characterization, and Case-1 counterexamples for the literal power-law, `w_eff`, and acceleration
interval formulas.

## Main declarations

* `Papers.arxiv_2206_03302.modelBTildeI1`,
  `Papers.arxiv_2206_03302.modelB_xiConservation`,
  `Papers.arxiv_2206_03302.modelBTildeI1_eq_neg_div_I_X3Bar`: Conservation law `\tilde{I}_1`
  and Noether relation `I(\bar{X}_3) = -√(3(3 + 2 ω_BD)) \tilde{I}_1`.
* `Papers.arxiv_2206_03302.modelBP`, `Papers.arxiv_2206_03302.modelBQ`,
  `Papers.arxiv_2206_03302.modelBASol`, `Papers.arxiv_2206_03302.modelBXiSol`,
  `Papers.arxiv_2206_03302.modelBV0`,
  `Papers.arxiv_2206_03302.modelB_powerLaw_solves_all`: Closed-form Model B power-law solution.
* `Papers.arxiv_2206_03302.modelB_hubble_sol`,
  `Papers.arxiv_2206_03302.modelB_effEoS_repaired`,
  `Papers.arxiv_2206_03302.modelB_weff_lt_neg_one_third_iff`,
  `Papers.arxiv_2206_03302.modelB_expanding_accel_iff`,
  `Papers.arxiv_2206_03302.modelB_contracting_phantom_branch`: Hubble, `w_eff`, and exact
  branch/acceleration classification.
* `Papers.arxiv_2206_03302.erratum_modelB_powerLaw_literal_false`,
  `Papers.arxiv_2206_03302.erratum_modelB_effEoS_literal_false`,
  `Papers.arxiv_2206_03302.erratum_modelB_accel_literal_false`: Case-1 errata for the literal
  power-law, `w_eff`, and acceleration interval formulas.

## Source correspondence

* `main.tex`, Section 4.2 (`Model B`, lines 629–675):
  - Conservation law `\tilde{I}_1` and `I(\bar{X}_3)` (629–638): `modelBTildeI1`,
    `modelB_xiConservation`, `modelB_xiConservation_const`, `modelBTildeI1_eq_neg_div_I_X3Bar`.
  - Power-law solution (639–657): `modelBP`, `modelBQ`, `modelBASol`, `modelBXiSol`, `modelBV0`,
    `modelB_powerLaw_solves_all`, `erratum_modelB_powerLaw_literal_false`.
  - Hubble, `w_eff`, and acceleration (658–675): `modelB_hubble_sol`,
    `modelB_effEoS_repaired`, `modelB_weff_lt_neg_one_third_iff`, `modelB_expanding_accel_iff`,
    `modelB_expanding_accel_deriv_iff`, `modelB_contracting_phantom_branch`,
    `erratum_modelB_effEoS_literal_false`, `erratum_modelB_accel_literal_false`.

## Formalization Notes

* Section 4.2 (lines 642–656): literal `Ξ(t)` uses the affine base
  `3 + s + ω(2 + √(3+2ω)) t` (evaluating to constant `6 Ξ₀` at `ω = 0`) and omits the factor
  `3` under `√(3(3+2ω))`, while literal `V₀` misplaces the right parenthesis inside
  `Ξ₀^{-(1+s)/2}` (`erratum_modelB_powerLaw_literal_false`).
* Section 4.2 (line 665): literal `w_eff` prints `22` instead of `2`
  (`erratum_modelB_effEoS_literal_false`).
* Section 4.2 (lines 672–673): literal acceleration interval `(-(√33+17)/16, (6/841)(√22-188))`
  excludes `(-3/2, 2 - 2√3) ∪ [(6/841)(√22-188), ∞)` while including `-4/3` and the
  contracting branch `(-(17+√33)/16, -4/3)` (`erratum_modelB_accel_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

/-! ### 1. Model B Conservation Law `\tilde{I}_1` and Noether Relation -/

/-- First integral `\tilde{I}_1 = Ξ^{modelBXiExponent ω_BD} Ξ'` of the repaired `Ξ` equation. -/
def modelBTildeI1 (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Ξ t ^ modelBXiExponent ωBD * deriv Ξ t

lemma modelBTildeI1_def (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) :
    modelBTildeI1 ωBD Ξ t = Ξ t ^ modelBXiExponent ωBD * deriv Ξ t := by
  rfl

@[simp]
lemma modelBTildeI1_apply (ωBD : ℝ) (Ξ : ℝ → ℝ) (t : ℝ) :
    modelBTildeI1 ωBD Ξ t = Ξ t ^ modelBXiExponent ωBD * deriv Ξ t := by
  rfl

/-- Along any positive solution of `modelBXiEqRepaired`, `\tilde{I}_1` has zero derivative. -/
theorem modelB_xiConservation (ωBD : ℝ) {Ξ : ℝ → ℝ} {t : ℝ}
    (hΞ_pos : 0 < Ξ t) (hΞ1 : DifferentiableAt ℝ Ξ t)
    (hΞ2 : DifferentiableAt ℝ (deriv Ξ) t) (heq : modelBXiEqRepaired ωBD Ξ t) :
    HasDerivAt (modelBTildeI1 ωBD Ξ) 0 t := by
  let α := modelBXiExponent ωBD
  have hr : HasDerivAt (fun r ↦ Ξ r ^ α) (α * Ξ t ^ (α - 1) * deriv Ξ t) t :=
    (Real.hasDerivAt_rpow_const (p := α) (Or.inl hΞ_pos.ne')).comp t hΞ1.hasDerivAt
  have hp : HasDerivAt (modelBTildeI1 ωBD Ξ)
      ((α * Ξ t ^ (α - 1) * deriv Ξ t) * deriv Ξ t + Ξ t ^ α * deriv (deriv Ξ) t) t :=
    (hr.mul hΞ2.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ (modelBTildeI1_apply ωBD Ξ r).symm)
  refine hp.congr_deriv ?_
  rw [modelBXiEqRepaired_def] at heq
  rw [heq, Real.rpow_sub_one hΞ_pos.ne']
  field_simp [hΞ_pos.ne']
  ring

/-- Conservation of `\tilde{I}_1` on any open preconnected interval of positive `Ξ`. -/
theorem modelB_xiConservation_const (ωBD : ℝ) {Ξ : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hs' : IsPreconnected s)
    (hΞ_pos : ∀ t ∈ s, 0 < Ξ t) (hΞ1 : ∀ t ∈ s, DifferentiableAt ℝ Ξ t)
    (hΞ2 : ∀ t ∈ s, DifferentiableAt ℝ (deriv Ξ) t)
    (heq : ∀ t ∈ s, modelBXiEqRepaired ωBD Ξ t)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ s) (ht₁ : t₁ ∈ s) :
    modelBTildeI1 ωBD Ξ t₀ = modelBTildeI1 ωBD Ξ t₁ := by
  have hd (t : ℝ) (ht : t ∈ s) : HasDerivAt (modelBTildeI1 ωBD Ξ) 0 t :=
    modelB_xiConservation ωBD (hΞ_pos t ht) (hΞ1 t ht) (hΞ2 t ht) (heq t ht)
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t ht).deriv) ht₀ ht₁

private lemma smul_mkConfig (s a φ ψ : ℝ) :
    s • mkConfig a φ ψ = mkConfig (s * a) (s * φ) (s * ψ) := by
  ext i
  fin_cases i <;> simp [mkConfig_apply]

private lemma modelBSq_zero : modelBSq 0 = 3 := by
  rw [modelBSq_def, show (3 : ℝ) * (3 + 2 * 0) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma modelB_s_params {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) :
    let s := modelBSq ωBD
    0 < s ∧ s ^ 2 = 3 * (3 + 2 * ωBD) ∧
      ωBD = (s ^ 2 - 9) / 6 ∧
      3 + 2 * ωBD = s ^ 2 / 3 ∧
      4 + 3 * ωBD = (s - 1) * (s + 1) / 2 ∧
      5 + 4 * ωBD + s =
        2 * (s - (Real.sqrt 33 - 3) / 4) * (s + (Real.sqrt 33 + 3) / 4) / 3 ∧
      1 + ωBD + s = (s - (2 * Real.sqrt 3 - 3)) * (s + (2 * Real.sqrt 3 + 3)) / 6 ∧
      modelBGamma ωBD = 6 / (3 + s) ∧
      beta1 ωBD = (s ^ 2 - 2 * s - 3) / (4 * s) ∧
      beta2 ωBD = -(s + 3) / (2 * s) ∧
      modelBXiExponent ωBD = (s ^ 2 - 2 * s - 3) / (4 * s) := by
  intro s
  have hs_pos : 0 < s := modelBSq_pos hω
  have hs_sq : s ^ 2 = 3 * (3 + 2 * ωBD) := modelBSq_sq hω.le
  have hω_eq : ωBD = (s ^ 2 - 9) / 6 := by linarith
  have h32 : 3 + 2 * ωBD = s ^ 2 / 3 := by linarith
  have h43 : 4 + 3 * ωBD = (s - 1) * (s + 1) / 2 := by rw [hω_eq]; ring
  have h33_sq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h54 : 5 + 4 * ωBD + s =
      2 * (s - (Real.sqrt 33 - 3) / 4) * (s + (Real.sqrt 33 + 3) / 4) / 3 := by
    rw [hω_eq]
    apply sub_eq_zero.mp
    linear_combination (1 / 24 : ℝ) * h33_sq
  have h1s : 1 + ωBD + s =
      (s - (2 * Real.sqrt 3 - 3)) * (s + (2 * Real.sqrt 3 + 3)) / 6 := by
    rw [hω_eq]
    apply sub_eq_zero.mp
    linear_combination (2 / 3 : ℝ) * h3_sq
  set r := Real.sqrt (3 + 2 * ωBD)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hω
  have hr_sq : r ^ 2 = 3 + 2 * ωBD := Real.sq_sqrt hω.le
  have h3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul : Real.sqrt 3 * r = s := by
    rw [show s = Real.sqrt (3 * (3 + 2 * ωBD)) from modelBSq_def ωBD]
    exact (Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) _).symm
  have hω_r : ωBD = (r ^ 2 - 3) / 2 := by linarith
  have hβ1 : beta1 ωBD = (s ^ 2 - 2 * s - 3) / (4 * s) := by
    rw [beta1_apply]
    change Real.sqrt 3 * (ωBD + 1) / (2 * r) - 1 / 2 = (s ^ 2 - 2 * s - 3) / (4 * s)
    rw [← hmul, hω_r]
    field_simp [hr_pos.ne', h3_pos.ne']
    linear_combination -4 * h3_sq
  have hβ2 : beta2 ωBD = -(s + 3) / (2 * s) := by
    rw [beta2_apply, ← modelBSq_def ωBD]
    change -1 / 2 - 3 / (2 * s) = -(s + 3) / (2 * s)
    field_simp [hs_pos.ne']
    ring
  have hxi : modelBXiExponent ωBD = (s ^ 2 - 2 * s - 3) / (4 * s) := by
    rw [modelBXiExponent_def, h32]
    change (s - 3 + ωBD * (s - 2)) / (2 * (s ^ 2 / 3)) = (s ^ 2 - 2 * s - 3) / (4 * s)
    rw [hω_eq]
    field_simp [hs_pos.ne']
    ring
  exact ⟨hs_pos, hs_sq, hω_eq, h32, h43, h54, h1s, modelBGamma_def ωBD, hβ1, hβ2, hxi⟩

/-- Exact relation `\tilde{I}_1 \simeq I(\bar{X}_3)`: along `φ = Ξ a^{-γ}`, the Noether
integral of the repaired generator `\bar{X}_3` equals `-√(3(3 + 2 ω_BD)) \tilde{I}_1`. -/
theorem modelBTildeI1_eq_neg_div_I_X3Bar (ωBD F₀ V₀ : ℝ) (hω : 0 < 3 + 2 * ωBD)
    {a Ξ ψ : ℝ → ℝ} {t : ℝ} (ha_pos : 0 < a t) (hΞ_pos : 0 < Ξ t)
    (ha_d : DifferentiableAt ℝ a t) (hΞ_d : DifferentiableAt ℝ Ξ t) :
    let φ := fun r ↦ Ξ r * a r ^ (-modelBGamma ωBD)
    noetherIntegral
        (fun _ ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD))
        0 (symX3BarRepaired_q ωBD) 0 t
        (curveOf a φ ψ t, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) =
      -modelBSq ωBD * modelBTildeI1 ωBD Ξ t := by
  intro φ
  obtain ⟨hs_pos, _, hω_eq, _, _, _, _, hγ, hβ1, hβ2, hxi_exp⟩ := modelB_s_params hω
  have hs3 : 3 + modelBSq ωBD ≠ 0 := three_add_modelBSq_ne_zero ωBD
  have harp : HasDerivAt (fun r ↦ a r ^ (-modelBGamma ωBD))
      ((-modelBGamma ωBD) * a t ^ (-modelBGamma ωBD - 1) * deriv a t) t :=
    (Real.hasDerivAt_rpow_const (p := -modelBGamma ωBD) (Or.inl ha_pos.ne')).comp t
      ha_d.hasDerivAt
  have hφ_hd : HasDerivAt φ
      (deriv Ξ t * a t ^ (-modelBGamma ωBD) +
        Ξ t * (-modelBGamma ωBD * a t ^ (-modelBGamma ωBD - 1) * deriv a t)) t :=
    (hΞ_d.hasDerivAt.mul harp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hφ_d : deriv φ t =
      a t ^ (-modelBGamma ωBD) * (deriv Ξ t - modelBGamma ωBD * Ξ t * (deriv a t / a t)) := by
    rw [hφ_hd.deriv, Real.rpow_sub_one ha_pos.ne']
    field_simp [ha_pos.ne']
    ring
  rw [noetherIntegral_apply, Pi.zero_apply, zero_mul, zero_sub, add_zero, modelBTildeI1_apply]
  have hvel : fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
        (modelBLam ωBD) (curveOf a φ ψ t, u)) (mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) =
      jordanVelDerivLM ωBD (powerCoupling F₀ (modelBKappa ωBD))
        (curveOf a φ ψ t) (mkConfig (deriv a t) (deriv φ t) (deriv ψ t)) := by
    have hfun : (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD) (modelBLam ωBD)
          (curveOf a φ ψ t, u)) =
        fun u ↦ jordanLagrangian ωBD (powerCoupling F₀ (modelBKappa ωBD))
          (powerPotential V₀ (modelBLam ωBD)) (curveOf a φ ψ t, u) :=
      funext fun u ↦ jordanPowerLagrangian_def _ _ _ _ _ _
    rw [hfun]
    exact fderiv_jordanLagrangian_vel _ _ _ _ _
  rw [hvel, jordanVelDerivLM_apply, symX3BarRepaired_q_apply, smul_mkConfig]
  simp only [curveOf_zero, curveOf_one, mkConfig_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_zero, sub_zero]
  rw [← modelBSq_def ωBD, ← modelBGamma_def ωBD, hφ_d]
  set A2 := a t ^ (2 - modelBGamma ωBD)
  set Ap := a t ^ (-modelBGamma ωBD * beta1 ωBD + beta2 ωBD)
  have hA2_pos : 0 < A2 := Real.rpow_pos_of_pos ha_pos _
  have hAp_pos : 0 < Ap := Real.rpow_pos_of_pos ha_pos _
  have ha_exp : (2 - modelBGamma ωBD) + (-modelBGamma ωBD * beta1 ωBD + beta2 ωBD) = 0 := by
    rw [hγ, hβ1, hβ2]
    field_simp [hs_pos.ne', hs3]
    ring
  have hA2Ap : A2 * Ap = 1 := by
    dsimp only [A2, Ap]
    rw [← Real.rpow_add ha_pos, ha_exp, Real.rpow_zero]
  have hA2_inv : A2 = Ap⁻¹ := eq_inv_of_mul_eq_one_left hA2Ap
  have hP : φ t ^ beta1 ωBD * a t ^ beta2 ωBD = Ξ t ^ beta1 ωBD * Ap := by
    dsimp only [φ, Ap]
    rw [Real.mul_rpow hΞ_pos.le (Real.rpow_pos_of_pos ha_pos _).le,
      ← Real.rpow_mul ha_pos.le, mul_assoc, ← Real.rpow_add ha_pos]
  have hAγ : a t ^ (-modelBGamma ωBD) = A2 * (a t ^ 2)⁻¹ := by
    dsimp only [A2]
    rw [sub_eq_add_neg, Real.rpow_add ha_pos, ← Real.rpow_natCast (a t) 2, Nat.cast_ofNat]
    field_simp [ha_pos.ne']
  have hφ_val : φ t = Ξ t * (A2 * (a t ^ 2)⁻¹) := by dsimp only [φ]; rw [hAγ]
  have hβ1_eq : Ξ t ^ beta1 ωBD = Ξ t ^ modelBXiExponent ωBD := by rw [hβ1, hxi_exp]
  rw [hP, hφ_val, hAγ, hβ1_eq, hA2_inv, hγ]
  generalize modelBSq ωBD = s at hω_eq hs_pos hs3 ⊢
  rw [hω_eq]
  field_simp [ha_pos.ne', hΞ_pos.ne', hAp_pos.ne', hs3]
  ring

/-! ### 2. Closed-Form Power-Law Solution -/

/-- Power-law exponent `p = (5 + 4 ω_BD + √(3(3 + 2 ω_BD))) / (4 + 3 ω_BD)` of `a(t)`. -/
def modelBP (ωBD : ℝ) : ℝ :=
  (5 + 4 * ωBD + modelBSq ωBD) / (4 + 3 * ωBD)

lemma modelBP_def (ωBD : ℝ) :
    modelBP ωBD = (5 + 4 * ωBD + modelBSq ωBD) / (4 + 3 * ωBD) := by
  rfl

/-- Power-law exponent `q = 2(3 + 2 ω_BD) / (3 + sq + ω_BD (2 + sq))` of `Ξ(t)`. -/
def modelBQ (ωBD : ℝ) : ℝ :=
  2 * (3 + 2 * ωBD) / (3 + modelBSq ωBD + ωBD * (2 + modelBSq ωBD))

lemma modelBQ_def (ωBD : ℝ) :
    modelBQ ωBD = 2 * (3 + 2 * ωBD) / (3 + modelBSq ωBD + ωBD * (2 + modelBSq ωBD)) := by
  rfl

/-- Exact power-law scale factor `a(t) = t^p`. -/
def modelBASol (ωBD t : ℝ) : ℝ :=
  t ^ modelBP ωBD

@[simp]
lemma modelBASol_apply (ωBD t : ℝ) : modelBASol ωBD t = t ^ modelBP ωBD := by
  rfl

/-- Repaired normal-coordinate scalar field `Ξ(t) = Ξ₀ t^q`. -/
def modelBXiSol (ωBD Ξ₀ t : ℝ) : ℝ :=
  Ξ₀ * t ^ modelBQ ωBD

@[simp]
lemma modelBXiSol_apply (ωBD Ξ₀ t : ℝ) : modelBXiSol ωBD Ξ₀ t = Ξ₀ * t ^ modelBQ ωBD := by
  rfl

/-- Repaired potential amplitude `V₀` matching `(modelBASol, modelBXiSol)`. -/
def modelBV0 (ωBD Ξ₀ : ℝ) : ℝ :=
  2 * (3 + 2 * ωBD) / (4 + 3 * ωBD) ^ 2 * (13 + 9 * ωBD + modelBSq ωBD) *
    Ξ₀ ^ (-(1 + modelBSq ωBD) / 2)

lemma modelBV0_def (ωBD Ξ₀ : ℝ) :
    modelBV0 ωBD Ξ₀ =
      2 * (3 + 2 * ωBD) / (4 + 3 * ωBD) ^ 2 * (13 + 9 * ωBD + modelBSq ωBD) *
        Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) := by
  rfl

/-- Factorization of the `modelBQ` denominator `3 + s + ω_BD (2 + s) = s(s + 3)(s - 1) / 6`. -/
lemma modelBQ_denom_eq {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) :
    3 + modelBSq ωBD + ωBD * (2 + modelBSq ωBD) =
      modelBSq ωBD * (modelBSq ωBD + 3) * (modelBSq ωBD - 1) / 6 := by
  obtain ⟨_, _, hω_eq, _, _, _, _, _, _, _, _⟩ := modelB_s_params hω
  generalize modelBSq ωBD = s at hω_eq ⊢
  rw [hω_eq]
  ring

/-- Nonvanishing of `4 + 3 ω_BD` (with `0 < 3 + 2 ω_BD`) automatically implies nonvanishing of
the `modelBQ` denominator `3 + s + ω_BD (2 + s)`. -/
lemma modelBQ_denom_ne_zero {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0) :
    3 + modelBSq ωBD + ωBD * (2 + modelBSq ωBD) ≠ 0 := by
  obtain ⟨hs_pos, _, _, _, h43, _, _, _, _, _, _⟩ := modelB_s_params hω
  have hs3 : modelBSq ωBD + 3 ≠ 0 := by linarith
  have hs1 : modelBSq ωBD - 1 ≠ 0 := by
    intro hzero
    apply hω4
    rw [h43, hzero]
    ring
  rw [modelBQ_denom_eq hω]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hs_pos.ne' hs3) hs1) (by norm_num)

private lemma rpow_fun_derivs (c r : ℝ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    ContDiffOn ℝ ∞ (fun s : ℝ ↦ c * s ^ r) (Ioi 0) ∧
      (∀ᶠ s in 𝓝 t, deriv (fun u : ℝ ↦ c * u ^ r) s = c * r * s ^ (r - 1)) ∧
      deriv (fun u : ℝ ↦ c * u ^ r) t = c * r * t ^ (r - 1) ∧
      deriv (deriv (fun u : ℝ ↦ c * u ^ r)) t = c * r * (r - 1) * t ^ (r - 2) := by
  have hcd : ContDiffOn ℝ ∞ (fun s : ℝ ↦ c * s ^ r) (Ioi 0) :=
    contDiffOn_const.mul fun _ hx ↦
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hx)).contDiffWithinAt
  have hd_ev : ∀ᶠ s in 𝓝 t, deriv (fun u : ℝ ↦ c * u ^ r) s = c * r * s ^ (r - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hpos : (0 : ℝ) < s := hs
    rw [((Real.hasDerivAt_rpow_const (p := r) (Or.inl hpos.ne')).const_mul c).deriv]
    ring
  have hd : deriv (fun u : ℝ ↦ c * u ^ r) t = c * r * t ^ (r - 1) := hd_ev.self_of_nhds
  have hdd : deriv (deriv (fun u : ℝ ↦ c * u ^ r)) t = c * r * (r - 1) * t ^ (r - 2) := by
    have ht_pos : (0 : ℝ) < t := ht
    rw [Filter.EventuallyEq.deriv_eq hd_ev,
      ((Real.hasDerivAt_rpow_const (p := r - 1) (Or.inl ht_pos.ne')).const_mul (c * r)).deriv,
      show r - 1 - 1 = r - 2 by ring]
    ring
  exact ⟨hcd, hd_ev, hd, hdd⟩

private lemma modelB_sol_params {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0) :
    let s := modelBSq ωBD
    let γ := modelBGamma ωBD
    let p := modelBP ωBD
    let q := modelBQ ωBD
    s ≠ 0 ∧ s - 1 ≠ 0 ∧ s + 1 ≠ 0 ∧ s + 3 ≠ 0 ∧
      p = 2 * (2 * s ^ 2 + 3 * s - 3) / (3 * (s - 1) * (s + 1)) ∧
      q = 4 * s / ((s + 3) * (s - 1)) ∧
      (∀ Ξ₀ : ℝ, modelBV0 ωBD Ξ₀ =
        4 * s ^ 2 * (3 * s - 1) / (3 * (s - 1) ^ 2 * (s + 1)) * Ξ₀ ^ (-(1 + s) / 2)) ∧
      (2 - γ) * p + (p - 1) + (q - 1) = (3 + s) / 2 * q ∧
      (2 - γ) * p + p - q + 2 * (q - 1) = (3 + s) / 2 * q ∧
      (-2 + γ) * p + (1 + s) / 2 * q = p - 2 := by
  dsimp only
  obtain ⟨hs_pos, _, hω_eq, h32, h43, _, _, hγ, _, _, _⟩ := modelB_s_params hω
  have hs3 : modelBSq ωBD + 3 ≠ 0 := by linarith
  have hs1p : modelBSq ωBD + 1 ≠ 0 := by linarith
  have hs1m : modelBSq ωBD - 1 ≠ 0 := by
    intro hzero
    apply hω4
    rw [h43, hzero]
    ring
  have hp : modelBP ωBD =
      2 * (2 * modelBSq ωBD ^ 2 + 3 * modelBSq ωBD - 3) /
        (3 * (modelBSq ωBD - 1) * (modelBSq ωBD + 1)) := by
    rw [modelBP_def, h43]
    generalize modelBSq ωBD = s at hω_eq hs1m hs1p ⊢
    rw [hω_eq]
    field_simp [hs1m, hs1p]
    ring
  have hq : modelBQ ωBD = 4 * modelBSq ωBD / ((modelBSq ωBD + 3) * (modelBSq ωBD - 1)) := by
    rw [modelBQ_def, modelBQ_denom_eq hω, h32]
    field_simp [hs_pos.ne', hs3, hs1m]
    ring
  have hv0 : ∀ Ξ₀ : ℝ, modelBV0 ωBD Ξ₀ =
      4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
        (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) * Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) := by
    intro Ξ₀
    rw [modelBV0_def, h32, h43]
    generalize modelBSq ωBD = s at hω_eq hs1m hs1p ⊢
    rw [hω_eq]
    field_simp [hs1m, hs1p]
    ring
  have he1 : (2 - modelBGamma ωBD) * modelBP ωBD + (modelBP ωBD - 1) + (modelBQ ωBD - 1) =
      (3 + modelBSq ωBD) / 2 * modelBQ ωBD := by
    rw [hγ, hp, hq]
    field_simp [hs3, hs1m, hs1p]
    ring
  have he2 : (2 - modelBGamma ωBD) * modelBP ωBD + modelBP ωBD - modelBQ ωBD +
      2 * (modelBQ ωBD - 1) = (3 + modelBSq ωBD) / 2 * modelBQ ωBD := by
    linear_combination he1
  have he3 : (-2 + modelBGamma ωBD) * modelBP ωBD + (1 + modelBSq ωBD) / 2 * modelBQ ωBD =
      modelBP ωBD - 2 := by
    rw [hγ, hp, hq]
    field_simp [hs3, hs1m, hs1p]
    ring
  exact ⟨hs_pos.ne', hs1m, hs1p, hs3, hp, hq, hv0, he1, he2, he3⟩

/-- Complete verification of the closed-form Model B power-law solution `(a, Ξ, ψ)`:
smoothness on `Ioi 0`, positivity, all four repaired Model B equations, all four Section 2
cosmological field equations (with `φ = Ξ a^{-γ}`), and the vector Euler–Lagrange equation. -/
theorem modelB_powerLaw_solves_all {ωBD F₀ Ξ₀ ψ₀ : ℝ}
    (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0) (hΞ₀ : 0 < Ξ₀) :
    let a := modelBASol ωBD
    let Ξ := modelBXiSol ωBD Ξ₀
    let ψ : ℝ → ℝ := fun _ ↦ ψ₀
    let V₀ := modelBV0 ωBD Ξ₀
    let φ := fun t ↦ Ξ t * a t ^ (-modelBGamma ωBD)
    let F := powerCoupling F₀ (modelBKappa ωBD)
    let V := powerPotential V₀ ((3 + modelBSq ωBD) / 2)
    let F2' := fun y ↦ 2 * modelBKappa ωBD * F₀ ^ 2 * y ^ (2 * modelBKappa ωBD - 1)
    let V' := fun y ↦ V₀ * ((3 + modelBSq ωBD) / 2) * y ^ ((3 + modelBSq ωBD) / 2 - 1)
    (ContDiffOn ℝ ∞ a (Ioi 0) ∧ ContDiffOn ℝ ∞ Ξ (Ioi 0) ∧ ContDiffOn ℝ ∞ ψ (Ioi 0)) ∧
    (∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < Ξ t) ∧
    (∀ t ∈ Ioi (0 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBPsiEq ωBD Ξ ψ t) ∧
    (∀ t ∈ Ioi (0 : ℝ), hamiltonianConstraintEq ωBD F V a φ ψ t ∧
      scaleFactorFieldEq ωBD F V a φ ψ t ∧
      scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ∧
      scalarPsiFieldEq F F2' a φ ψ t) ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt
      (fun r ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
          (2 * modelBKappa ωBD) (curveOf a φ ψ r, u))
        (mkConfig (deriv a r) (deriv φ r) (deriv ψ r)))
      (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
        (2 * modelBKappa ωBD) (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)))
        (curveOf a φ ψ t)) t) := by
  intro a Ξ ψ V₀ φ F V F2' V'
  have ha_eq : a = fun t : ℝ ↦ 1 * t ^ modelBP ωBD := funext fun t ↦ by
    dsimp only [a]
    rw [modelBASol_apply, one_mul]
  have ha_cd : ContDiffOn ℝ ∞ a (Ioi 0) := by
    rw [ha_eq]
    exact (rpow_fun_derivs 1 (modelBP ωBD) (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))).1
  have hΞ_cd : ContDiffOn ℝ ∞ Ξ (Ioi 0) :=
    (rpow_fun_derivs Ξ₀ (modelBQ ωBD) (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))).1
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Ioi 0) := contDiffOn_const
  have hpos : ∀ t ∈ Ioi (0 : ℝ), 0 < a t ∧ 0 < Ξ t := fun t ht ↦
    ⟨Real.rpow_pos_of_pos ht _, mul_pos hΞ₀ (Real.rpow_pos_of_pos ht _)⟩
  have hmb : ∀ t ∈ Ioi (0 : ℝ), modelBConstraintRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBXiEqRepaired ωBD Ξ t ∧ modelBAEqRepaired ωBD F₀ V₀ a Ξ ψ t ∧
      modelBPsiEq ωBD Ξ ψ t := by
    intro t ht
    have ht_pos : 0 < t := ht
    obtain ⟨_, _, ha_d_raw, ha_dd_raw⟩ := rpow_fun_derivs 1 (modelBP ωBD) ht
    obtain ⟨_, _, hΞ_d_raw, hΞ_dd_raw⟩ := rpow_fun_derivs Ξ₀ (modelBQ ωBD) ht
    have ha_d : deriv a t = modelBP ωBD * t ^ (modelBP ωBD - 1) := by
      rw [ha_eq, ha_d_raw, one_mul]
    have ha_dd : deriv (deriv a) t = modelBP ωBD * (modelBP ωBD - 1) * t ^ (modelBP ωBD - 2) := by
      rw [ha_eq, ha_dd_raw, one_mul]
    have hΞ_d : deriv Ξ t = Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1) := hΞ_d_raw
    have hΞ_dd : deriv (deriv Ξ) t =
        Ξ₀ * modelBQ ωBD * (modelBQ ωBD - 1) * t ^ (modelBQ ωBD - 2) := hΞ_dd_raw
    have hψ_d : deriv ψ t = 0 := by simp [ψ]
    have hψ_dd : deriv (deriv ψ) t = 0 := by
      have hfun : deriv ψ = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp [ψ]
      rw [hfun, deriv_const']
    obtain ⟨_, _, hω_eq, h32, _, _, _, hγ, _, _, hxi_exp⟩ := modelB_s_params hω
    obtain ⟨hs0, hs1m, hs1p, hs3, hp, hq, hv0, he1, he2, he3⟩ := modelB_sol_params hω hω4
    have hv0_eq := hv0 Ξ₀
    have ha_cd_p : a t ^ (2 - modelBGamma ωBD) = t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) := by
      dsimp only [a]
      rw [modelBASol_apply, ← Real.rpow_mul ht_pos.le, mul_comm]
    have ha_cd_m :
        a t ^ (-2 + modelBGamma ωBD) = t ^ ((-2 + modelBGamma ωBD) * modelBP ωBD) := by
      dsimp only [a]
      rw [modelBASol_apply, ← Real.rpow_mul ht_pos.le, mul_comm]
    have hΞ_lam : Ξ t ^ ((3 + modelBSq ωBD) / 2) =
        Ξ₀ ^ ((3 + modelBSq ωBD) / 2) * t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
      dsimp only [Ξ]
      rw [modelBXiSol_apply, Real.mul_rpow hΞ₀.le (Real.rpow_pos_of_pos ht_pos _).le,
        ← Real.rpow_mul ht_pos.le, mul_comm (modelBQ ωBD)]
    have hΞ_1s : Ξ t ^ ((1 + modelBSq ωBD) / 2) =
        Ξ₀ ^ ((1 + modelBSq ωBD) / 2) * t ^ ((1 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
      dsimp only [Ξ]
      rw [modelBXiSol_apply, Real.mul_rpow hΞ₀.le (Real.rpow_pos_of_pos ht_pos _).le,
        ← Real.rpow_mul ht_pos.le, mul_comm (modelBQ ωBD)]
    have hΞ₀_3s : Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) * Ξ₀ ^ ((3 + modelBSq ωBD) / 2) = Ξ₀ := by
      rw [← Real.rpow_add hΞ₀, show -(1 + modelBSq ωBD) / 2 + (3 + modelBSq ωBD) / 2 = 1 by ring,
        Real.rpow_one]
    have hΞ₀_1s : Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) * Ξ₀ ^ ((1 + modelBSq ωBD) / 2) = 1 := by
      rw [← Real.rpow_add hΞ₀, neg_div, neg_add_cancel, Real.rpow_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [modelBConstraintRepaired_def, ha_d, hΞ_d, hψ_d]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
      rw [ha_cd_p, hΞ_lam]
      dsimp only [a, Ξ, V₀]
      simp only [modelBASol_apply, modelBXiSol_apply]
      have ht1 : t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) * t ^ (modelBP ωBD - 1) *
            t ^ (modelBQ ωBD - 1) =
          t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos, he1]
      have ht2 : t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) *
            (t ^ modelBP ωBD / t ^ modelBQ ωBD) * (t ^ (modelBQ ωBD - 1)) ^ 2 =
          t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
        have hexp : (2 - modelBGamma ωBD) * modelBP ωBD + (modelBP ωBD - modelBQ ωBD) +
            (modelBQ ωBD - 1) * 2 = (3 + modelBSq ωBD) / 2 * modelBQ ωBD := by
          linear_combination he2
        rw [← Real.rpow_natCast (t ^ (modelBQ ωBD - 1)) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_sub ht_pos, ← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos,
          Nat.cast_ofNat, hexp]
      have hlhs : t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) *
            (modelBSq ωBD * (modelBP ωBD * t ^ (modelBP ωBD - 1)) *
                (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) -
              ωBD / 2 * (t ^ modelBP ωBD / (Ξ₀ * t ^ modelBQ ωBD)) *
                (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) ^ 2) =
          (modelBSq ωBD * modelBP ωBD * modelBQ ωBD - ωBD / 2 * modelBQ ωBD ^ 2) * Ξ₀ *
            t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
        calc t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) *
              (modelBSq ωBD * (modelBP ωBD * t ^ (modelBP ωBD - 1)) *
                  (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) -
                ωBD / 2 * (t ^ modelBP ωBD / (Ξ₀ * t ^ modelBQ ωBD)) *
                  (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) ^ 2)
            = (modelBSq ωBD * modelBP ωBD * modelBQ ωBD) * Ξ₀ *
                  (t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) * t ^ (modelBP ωBD - 1) *
                    t ^ (modelBQ ωBD - 1)) -
                (ωBD / 2 * modelBQ ωBD ^ 2) * Ξ₀ *
                  (t ^ ((2 - modelBGamma ωBD) * modelBP ωBD) *
                    (t ^ modelBP ωBD / t ^ modelBQ ωBD) * (t ^ (modelBQ ωBD - 1)) ^ 2) := by
                field_simp [hΞ₀.ne']
          _ = (modelBSq ωBD * modelBP ωBD * modelBQ ωBD - ωBD / 2 * modelBQ ωBD ^ 2) * Ξ₀ *
                t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
                rw [ht1, ht2]; ring
      have hrhs : modelBV0 ωBD Ξ₀ *
            (Ξ₀ ^ ((3 + modelBSq ωBD) / 2) * t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD)) =
          4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
            (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) * Ξ₀ *
            t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by
        rw [hv0_eq]
        calc 4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
                (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
                Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) *
              (Ξ₀ ^ ((3 + modelBSq ωBD) / 2) * t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD))
            = 4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
                (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
                (Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) * Ξ₀ ^ ((3 + modelBSq ωBD) / 2)) *
                t ^ ((3 + modelBSq ωBD) / 2 * modelBQ ωBD) := by ring
          _ = _ := by rw [hΞ₀_3s]
      rw [hlhs, hrhs]
      have hcoeff : modelBSq ωBD * modelBP ωBD * modelBQ ωBD - ωBD / 2 * modelBQ ωBD ^ 2 =
          4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
            (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) := by
        rw [hp, hq]
        generalize modelBSq ωBD = s at hω_eq hs0 hs3 hs1m hs1p ⊢
        rw [hω_eq]
        field_simp [hs0, hs3, hs1m, hs1p]
        ring
      rw [hcoeff, sub_self]
    · rw [modelBXiEqRepaired_def, hΞ_dd, hΞ_d]
      dsimp only [Ξ]
      rw [modelBXiSol_apply]
      have ht_exp : (t ^ (modelBQ ωBD - 1)) ^ 2 / t ^ modelBQ ωBD = t ^ (modelBQ ωBD - 2) := by
        rw [← Real.rpow_natCast (t ^ (modelBQ ωBD - 1)) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_sub ht_pos, Nat.cast_ofNat]
        congr 1
        ring
      have hrhs : -modelBXiExponent ωBD *
            ((Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) ^ 2 / (Ξ₀ * t ^ modelBQ ωBD)) =
          (-modelBXiExponent ωBD * modelBQ ωBD ^ 2) * Ξ₀ * t ^ (modelBQ ωBD - 2) := by
        calc -modelBXiExponent ωBD *
              ((Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1)) ^ 2 / (Ξ₀ * t ^ modelBQ ωBD))
            = (-modelBXiExponent ωBD * modelBQ ωBD ^ 2) * Ξ₀ *
                ((t ^ (modelBQ ωBD - 1)) ^ 2 / t ^ modelBQ ωBD) := by
                field_simp [hΞ₀.ne']
          _ = _ := by rw [ht_exp]
      rw [hrhs]
      have hq1 : modelBQ ωBD * (modelBQ ωBD - 1) = -modelBXiExponent ωBD * modelBQ ωBD ^ 2 := by
        rw [hq, hxi_exp]
        field_simp [hs0, hs3, hs1m]
        ring
      linear_combination (Ξ₀ * t ^ (modelBQ ωBD - 2)) * hq1
    · rw [modelBAEqRepaired_def, ha_dd, ha_d, hΞ_d, hψ_d, ha_cd_m, hΞ_1s]
      simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]
      dsimp only [a, Ξ, V₀]
      simp only [modelBASol_apply, modelBXiSol_apply]
      have ht1 : t ^ ((-2 + modelBGamma ωBD) * modelBP ωBD) *
            t ^ ((1 + modelBSq ωBD) / 2 * modelBQ ωBD) =
          t ^ (modelBP ωBD - 2) := by
        rw [← Real.rpow_add ht_pos, he3]
      have ht2 : (t ^ (modelBP ωBD - 1)) ^ 2 / t ^ modelBP ωBD = t ^ (modelBP ωBD - 2) := by
        rw [← Real.rpow_natCast (t ^ (modelBP ωBD - 1)) 2, ← Real.rpow_mul ht_pos.le,
          ← Real.rpow_sub ht_pos, Nat.cast_ofNat]
        congr 1
        ring
      have ht3 : t ^ (modelBP ωBD - 1) * (t ^ (modelBQ ωBD - 1) / t ^ modelBQ ωBD) =
          t ^ (modelBP ωBD - 2) := by
        rw [← Real.rpow_sub ht_pos, ← Real.rpow_add ht_pos]
        congr 1
        ring
      have ht4 : t ^ modelBP ωBD * (t ^ (modelBQ ωBD - 1) / t ^ modelBQ ωBD) ^ 2 =
          t ^ (modelBP ωBD - 2) := by
        rw [← Real.rpow_sub ht_pos, ← Real.rpow_natCast (t ^ (modelBQ ωBD - 1 - modelBQ ωBD)) 2,
          ← Real.rpow_mul ht_pos.le, ← Real.rpow_add ht_pos, Nat.cast_ofNat]
        congr 1
        ring
      have hv_term : modelBV0 ωBD Ξ₀ * (3 + modelBSq ωBD) / (2 * modelBSq ωBD) *
            t ^ ((-2 + modelBGamma ωBD) * modelBP ωBD) *
            (Ξ₀ ^ ((1 + modelBSq ωBD) / 2) * t ^ ((1 + modelBSq ωBD) / 2 * modelBQ ωBD)) =
          4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
            (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
            (3 + modelBSq ωBD) / (2 * modelBSq ωBD) * t ^ (modelBP ωBD - 2) := by
        rw [hv0_eq]
        calc 4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
                (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
                Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) * (3 + modelBSq ωBD) / (2 * modelBSq ωBD) *
                t ^ ((-2 + modelBGamma ωBD) * modelBP ωBD) *
                (Ξ₀ ^ ((1 + modelBSq ωBD) / 2) * t ^ ((1 + modelBSq ωBD) / 2 * modelBQ ωBD))
            = 4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
                  (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
                  (3 + modelBSq ωBD) / (2 * modelBSq ωBD) *
                (Ξ₀ ^ (-(1 + modelBSq ωBD) / 2) * Ξ₀ ^ ((1 + modelBSq ωBD) / 2)) *
                (t ^ ((-2 + modelBGamma ωBD) * modelBP ωBD) *
                  t ^ ((1 + modelBSq ωBD) / 2 * modelBQ ωBD)) := by ring
          _ = _ := by rw [hΞ₀_1s, ht1, mul_one]
      have hterm2 : 2 * modelBSq ωBD / (3 + modelBSq ωBD) *
            ((modelBP ωBD * t ^ (modelBP ωBD - 1)) ^ 2 / t ^ modelBP ωBD) =
          2 * modelBSq ωBD / (3 + modelBSq ωBD) * modelBP ωBD ^ 2 * t ^ (modelBP ωBD - 2) := by
        calc 2 * modelBSq ωBD / (3 + modelBSq ωBD) *
              ((modelBP ωBD * t ^ (modelBP ωBD - 1)) ^ 2 / t ^ modelBP ωBD)
            = 2 * modelBSq ωBD / (3 + modelBSq ωBD) * modelBP ωBD ^ 2 *
                ((t ^ (modelBP ωBD - 1)) ^ 2 / t ^ modelBP ωBD) := by ring
          _ = _ := by rw [ht2]
      have hterm3 : 3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
            (modelBP ωBD * t ^ (modelBP ωBD - 1)) *
            (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1) / (Ξ₀ * t ^ modelBQ ωBD)) =
          3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
            modelBP ωBD * modelBQ ωBD * t ^ (modelBP ωBD - 2) := by
        calc 3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
              (modelBP ωBD * t ^ (modelBP ωBD - 1)) *
              (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1) / (Ξ₀ * t ^ modelBQ ωBD))
            = 3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
                modelBP ωBD * modelBQ ωBD *
                (t ^ (modelBP ωBD - 1) * (t ^ (modelBQ ωBD - 1) / t ^ modelBQ ωBD)) := by
                field_simp [hΞ₀.ne']
          _ = _ := by rw [ht3]
      have hterm4 : ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * t ^ modelBP ωBD *
            (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1) / (Ξ₀ * t ^ modelBQ ωBD)) ^ 2 =
          ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * modelBQ ωBD ^ 2 * t ^ (modelBP ωBD - 2) := by
        calc ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * t ^ modelBP ωBD *
              (Ξ₀ * modelBQ ωBD * t ^ (modelBQ ωBD - 1) / (Ξ₀ * t ^ modelBQ ωBD)) ^ 2
            = ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * modelBQ ωBD ^ 2 *
                (t ^ modelBP ωBD * (t ^ (modelBQ ωBD - 1) / t ^ modelBQ ωBD) ^ 2) := by
                field_simp [hΞ₀.ne']
          _ = _ := by rw [ht4]
      rw [hv_term, hterm2, hterm3, hterm4]
      have hcoeff : modelBP ωBD * (modelBP ωBD - 1) =
          4 * modelBSq ωBD ^ 2 * (3 * modelBSq ωBD - 1) /
              (3 * (modelBSq ωBD - 1) ^ 2 * (modelBSq ωBD + 1)) *
              (3 + modelBSq ωBD) / (2 * modelBSq ωBD) -
            2 * modelBSq ωBD / (3 + modelBSq ωBD) * modelBP ωBD ^ 2 +
            3 * ωBD * (modelBSq ωBD + 1) / (modelBSq ωBD * (3 + modelBSq ωBD)) *
              modelBP ωBD * modelBQ ωBD -
            ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * modelBQ ωBD ^ 2 := by
        have hq4 : ωBD * (1 + ωBD) / (2 * (3 + 2 * ωBD)) * modelBQ ωBD ^ 2 =
            24 * ωBD * (1 + ωBD) / ((modelBSq ωBD + 3) ^ 2 * (modelBSq ωBD - 1) ^ 2) := by
          rw [hq, h32, div_pow, mul_pow]
          have hs0' : modelBSq ωBD ^ 2 ≠ 0 := pow_ne_zero 2 hs0
          calc ωBD * (1 + ωBD) / (2 * (modelBSq ωBD ^ 2 / 3)) *
                (4 ^ 2 * modelBSq ωBD ^ 2 / ((modelBSq ωBD + 3) * (modelBSq ωBD - 1)) ^ 2)
              = 24 * ωBD * (1 + ωBD) / ((modelBSq ωBD + 3) ^ 2 * (modelBSq ωBD - 1) ^ 2) *
                  (modelBSq ωBD ^ 2 / modelBSq ωBD ^ 2) := by ring
            _ = _ := by rw [div_self hs0', mul_one]
        rw [hq4, hp, hq]
        have hs3' : 3 + modelBSq ωBD ≠ 0 := three_add_modelBSq_ne_zero ωBD
        generalize modelBSq ωBD = s at hω_eq hs0 hs3 hs3' hs1m hs1p ⊢
        rw [hω_eq]
        field_simp [hs0, hs3, hs3', hs1m, hs1p]
        ring
      linear_combination t ^ (modelBP ωBD - 2) * hcoeff
    · rw [modelBPsiEq_def, hψ_d, hψ_dd]
      ring
  have hsec2 : ∀ t ∈ Ioi (0 : ℝ), hamiltonianConstraintEq ωBD F V a φ ψ t ∧
      scaleFactorFieldEq ωBD F V a φ ψ t ∧
      scalarPhiFieldEqRepaired ωBD F2' V' a φ ψ t ∧
      scalarPsiFieldEq F F2' a φ ψ t := by
    intro t ht
    have ha2 : ContDiffAt ℝ 2 a t := (ha_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
    have hΞ2 : ContDiffAt ℝ 2 Ξ t := (hΞ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
    obtain ⟨ha_pos, hΞ_pos⟩ := hpos t ht
    exact (modelB_fieldEqs_iff_original ωBD F₀ V₀ hω hF₀ ha2 hΞ2 ha_pos hΞ_pos).mp (hmb t ht)
  have hφ_cd : ContDiffOn ℝ ∞ φ (Ioi 0) :=
    hΞ_cd.mul (ha_cd.rpow_const_of_ne fun t ht ↦ (hpos t ht).1.ne')
  have hEL : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt
      (fun r ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
          (2 * modelBKappa ωBD) (curveOf a φ ψ r, u))
        (mkConfig (deriv a r) (deriv φ r) (deriv ψ r)))
      (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ (modelBKappa ωBD)
        (2 * modelBKappa ωBD) (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t)))
        (curveOf a φ ψ t)) t := by
    intro t ht
    have ha2 : ContDiffAt ℝ 2 a t := (ha_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
    have hφ2 : ContDiffAt ℝ 2 φ t := (hφ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
    have hψ2 : ContDiffAt ℝ 2 ψ t := (hψ_cd.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (by simp)
    obtain ⟨ha_pos, hΞ_pos⟩ := hpos t ht
    have hφ_pos : 0 < φ t := mul_pos hΞ_pos (Real.rpow_pos_of_pos ha_pos _)
    obtain ⟨_, hsf, hphi, hpsi⟩ := hsec2 t ht
    exact modelB_eulerLagrange_of_fieldEqs hF₀ ha2 hφ2 hψ2 ha_pos hφ_pos hsf hphi hpsi
  exact ⟨⟨ha_cd, hΞ_cd, hψ_cd⟩, hpos, hmb, hsec2, hEL⟩

/-! ### 3. Hubble Parameter, Effective EoS, Cosmic Acceleration, and Errata -/

/-- Hubble parameter along the Model B power-law solution: `H(t) = p / t` on `Ioi 0`. -/
theorem modelB_hubble_sol (ωBD : ℝ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    hubble (modelBASol ωBD) t = modelBP ωBD / t := by
  have ht_pos : 0 < t := ht
  obtain ⟨_, _, ha_d, _⟩ := rpow_fun_derivs 1 (modelBP ωBD) ht
  have ha_eq : (fun u : ℝ ↦ 1 * u ^ modelBP ωBD) = modelBASol ωBD :=
    funext fun u ↦ by simp
  rw [ha_eq, one_mul] at ha_d
  rw [hubble_apply, ha_d, modelBASol_apply, Real.rpow_sub_one ht_pos.ne']
  field_simp [ht_pos.ne', (Real.rpow_pos_of_pos ht_pos (modelBP ωBD)).ne']

/-- Effective equation of state along the Model B power-law solution:
`w_eff = -1 + 2(4 + 3 ω_BD) / (3 (5 + 4 ω_BD + √(3(3 + 2 ω_BD))))`. -/
theorem modelB_effEoS_repaired (ωBD : ℝ) (hω4 : 4 + 3 * ωBD ≠ 0)
    (hp0 : 5 + 4 * ωBD + modelBSq ωBD ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    effEoSOfScale (modelBASol ωBD) t =
      -1 + 2 * (4 + 3 * ωBD) / (3 * (5 + 4 * ωBD + modelBSq ωBD)) := by
  have ht_pos : 0 < t := ht
  have hp_ne : modelBP ωBD ≠ 0 := by
    rw [modelBP_def]
    exact div_ne_zero hp0 hω4
  have hH_ev : hubble (modelBASol ωBD) =ᶠ[𝓝 t] fun r ↦ modelBP ωBD / r := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with r hr
    exact modelB_hubble_sol ωBD hr
  have hdH : deriv (hubble (modelBASol ωBD)) t = -modelBP ωBD / t ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hH_ev]
    have hd : HasDerivAt (fun r ↦ modelBP ωBD * r⁻¹) (modelBP ωBD * (-((t ^ 2)⁻¹))) t :=
      (hasDerivAt_inv ht_pos.ne').const_mul (modelBP ωBD)
    have hfun : (fun r : ℝ ↦ modelBP ωBD / r) = fun r ↦ modelBP ωBD * r⁻¹ :=
      funext fun r ↦ div_eq_mul_inv _ _
    rw [hfun, hd.deriv]
    ring
  rw [effEoSOfScale_apply, hdH, modelB_hubble_sol ωBD ht, modelBP_def]
  field_simp [ht_pos.ne', hp_ne, hω4, hp0]
  ring

private lemma mul_neg_iff_of_pos_right' {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 := by
  rw [← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hb, neg_pos]

private lemma modelBSq_lt_iff {ωBD c : ℝ} (hc : 0 < c) :
    modelBSq ωBD < c ↔ 3 * (3 + 2 * ωBD) < c ^ 2 := by
  rw [modelBSq_def, Real.sqrt_lt' hc]

private lemma lt_modelBSq_iff {ωBD c : ℝ} (hc : 0 ≤ c) :
    c < modelBSq ωBD ↔ c ^ 2 < 3 * (3 + 2 * ωBD) := by
  rw [modelBSq_def, Real.lt_sqrt hc]

private lemma modelB_crit_ord :
    2 - 2 * Real.sqrt 3 < -(17 + Real.sqrt 33) / 16 ∧
      -(17 + Real.sqrt 33) / 16 < -4 / 3 := by
  have h3_lo : (173 / 100 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h33_lo : (5 : ℝ) < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h33_hi : Real.sqrt 33 < 6 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith⟩

private lemma modelB_sign_iff {ωBD : ℝ} (hω : 0 < 3 + 2 * ωBD) :
    (0 < 4 + 3 * ωBD ↔ -4 / 3 < ωBD) ∧
      (4 + 3 * ωBD < 0 ↔ ωBD < -4 / 3) ∧
      (0 < 5 + 4 * ωBD + modelBSq ωBD ↔ -(17 + Real.sqrt 33) / 16 < ωBD) ∧
      (5 + 4 * ωBD + modelBSq ωBD < 0 ↔ ωBD < -(17 + Real.sqrt 33) / 16) ∧
      (0 < 1 + ωBD + modelBSq ωBD ↔ 2 - 2 * Real.sqrt 3 < ωBD) ∧
      (1 + ωBD + modelBSq ωBD < 0 ↔ ωBD < 2 - 2 * Real.sqrt 3) := by
  obtain ⟨_, _, _, _, h43, h54, h1s, _, _, _, _⟩ := modelB_s_params hω
  set s := modelBSq ωBD
  have hs_nn : 0 ≤ s := modelBSq_nonneg ωBD
  have ht43 : (1 < s ↔ -4 / 3 < ωBD) ∧ (s < 1 ↔ ωBD < -4 / 3) := by
    rw [lt_modelBSq_iff (by norm_num), modelBSq_lt_iff (by norm_num)]
    constructor <;> constructor <;> intro h <;> linarith
  have ht33 : ((Real.sqrt 33 - 3) / 4 < s ↔ -(17 + Real.sqrt 33) / 16 < ωBD) ∧
      (s < (Real.sqrt 33 - 3) / 4 ↔ ωBD < -(17 + Real.sqrt 33) / 16) := by
    have hc_pos : 0 < (Real.sqrt 33 - 3) / 4 := by
      have : (3 : ℝ) < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hc_sq : ((Real.sqrt 33 - 3) / 4) ^ 2 = (21 - 3 * Real.sqrt 33) / 8 := by
      have h33 : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
      apply sub_eq_zero.mp
      linear_combination (1 / 16 : ℝ) * h33
    rw [lt_modelBSq_iff hc_pos.le, modelBSq_lt_iff hc_pos, hc_sq]
    constructor <;> constructor <;> intro h <;> linarith
  have ht3 : (2 * Real.sqrt 3 - 3 < s ↔ 2 - 2 * Real.sqrt 3 < ωBD) ∧
      (s < 2 * Real.sqrt 3 - 3 ↔ ωBD < 2 - 2 * Real.sqrt 3) := by
    have hc_pos : 0 < 2 * Real.sqrt 3 - 3 := by
      have : (3 / 2 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
      linarith
    have hc_sq : (2 * Real.sqrt 3 - 3) ^ 2 = 21 - 12 * Real.sqrt 3 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply sub_eq_zero.mp
      linear_combination 4 * h3
    rw [lt_modelBSq_iff hc_pos.le, modelBSq_lt_iff hc_pos, hc_sq]
    constructor <;> constructor <;> intro h <;> linarith
  have hs1 : 0 < (s + 1) / 2 := by linarith
  have hf33 : 0 < 2 * (s + (Real.sqrt 33 + 3) / 4) / 3 := by
    have : 0 < Real.sqrt 33 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have hf3 : 0 < (s + (2 * Real.sqrt 3 + 3)) / 6 := by
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h43, show (s - 1) * (s + 1) / 2 = (s - 1) * ((s + 1) / 2) by ring,
      mul_pos_iff_of_pos_right hs1, sub_pos, ht43.1]
  · rw [h43, show (s - 1) * (s + 1) / 2 = (s - 1) * ((s + 1) / 2) by ring,
      mul_neg_iff_of_pos_right' hs1, sub_neg, ht43.2]
  · rw [h54, show 2 * (s - (Real.sqrt 33 - 3) / 4) * (s + (Real.sqrt 33 + 3) / 4) / 3 =
        (s - (Real.sqrt 33 - 3) / 4) * (2 * (s + (Real.sqrt 33 + 3) / 4) / 3) by ring,
      mul_pos_iff_of_pos_right hf33, sub_pos, ht33.1]
  · rw [h54, show 2 * (s - (Real.sqrt 33 - 3) / 4) * (s + (Real.sqrt 33 + 3) / 4) / 3 =
        (s - (Real.sqrt 33 - 3) / 4) * (2 * (s + (Real.sqrt 33 + 3) / 4) / 3) by ring,
      mul_neg_iff_of_pos_right' hf33, sub_neg, ht33.2]
  · rw [h1s, show (s - (2 * Real.sqrt 3 - 3)) * (s + (2 * Real.sqrt 3 + 3)) / 6 =
        (s - (2 * Real.sqrt 3 - 3)) * ((s + (2 * Real.sqrt 3 + 3)) / 6) by ring,
      mul_pos_iff_of_pos_right hf3, sub_pos, ht3.1]
  · rw [h1s, show (s - (2 * Real.sqrt 3 - 3)) * (s + (2 * Real.sqrt 3 + 3)) / 6 =
        (s - (2 * Real.sqrt 3 - 3)) * ((s + (2 * Real.sqrt 3 + 3)) / 6) by ring,
      mul_neg_iff_of_pos_right' hf3, sub_neg, ht3.2]

/-- Exact domain where `w_eff < -1 / 3` along the Model B power-law solution, including both
the expanding accelerating branches and the contracting phantom branch. -/
theorem modelB_weff_lt_neg_one_third_iff {ωBD : ℝ}
    (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0)
    (hp0 : 5 + 4 * ωBD + modelBSq ωBD ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    effEoSOfScale (modelBASol ωBD) t < -1 / 3 ↔
      (-3 / 2 < ωBD ∧ ωBD < 2 - 2 * Real.sqrt 3) ∨
        (-(17 + Real.sqrt 33) / 16 < ωBD ∧ ωBD < -4 / 3) ∨
        -4 / 3 < ωBD := by
  set s := modelBSq ωBD
  rw [modelB_effEoS_repaired ωBD hω4 hp0 ht]
  have hiff : -1 + 2 * (4 + 3 * ωBD) / (3 * (5 + 4 * ωBD + s)) < -1 / 3 ↔
      0 < (1 + ωBD + s) / (5 + 4 * ωBD + s) := by
    have hdiff : -1 / 3 - (-1 + 2 * (4 + 3 * ωBD) / (3 * (5 + 4 * ωBD + s))) =
        2 / 3 * ((1 + ωBD + s) / (5 + 4 * ωBD + s)) := by
      field_simp [hp0]
      ring
    constructor <;> intro h <;> nlinarith
  obtain ⟨_, _, h54_pos, h54_neg, h1s_pos, h1s_neg⟩ := modelB_sign_iff hω
  obtain ⟨hord1, hord2⟩ := modelB_crit_ord
  have hne43 : ωBD ≠ -4 / 3 := by intro h; apply hω4; rw [h]; norm_num
  rw [hiff, div_pos_iff, h1s_pos, h54_pos, h1s_neg, h54_neg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases lt_or_gt_of_ne hne43 with hlt | hgt
      · exact Or.inr (Or.inl ⟨h2, hlt⟩)
      · exact Or.inr (Or.inr hgt)
    · exact Or.inl ⟨by linarith, h1⟩
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩ | h1)
    · exact Or.inr ⟨h2, by linarith⟩
    · exact Or.inl ⟨by linarith, h1⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-- Exact expanding cosmic acceleration characterization (`H > 0 ∧ w_eff < -1 / 3`) along
the Model B power-law solution: `(-3 / 2, 2 - 2√3) ∪ (-4 / 3, ∞)`. -/
theorem modelB_expanding_accel_iff {ωBD : ℝ}
    (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0)
    (hp0 : 5 + 4 * ωBD + modelBSq ωBD ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    (0 < hubble (modelBASol ωBD) t ∧ effEoSOfScale (modelBASol ωBD) t < -1 / 3) ↔
      (-3 / 2 < ωBD ∧ ωBD < 2 - 2 * Real.sqrt 3) ∨ -4 / 3 < ωBD := by
  have ht_pos : 0 < t := ht
  have hH_pos : 0 < hubble (modelBASol ωBD) t ↔ 0 < modelBP ωBD := by
    rw [modelB_hubble_sol ωBD ht, div_pos_iff]
    constructor
    · rintro (⟨hp, _⟩ | ⟨_, ht_neg⟩)
      · exact hp
      · linarith
    · intro hp
      exact Or.inl ⟨hp, ht_pos⟩
  obtain ⟨h43_pos, h43_neg, h54_pos, h54_neg, _, _⟩ := modelB_sign_iff hω
  obtain ⟨hord1, hord2⟩ := modelB_crit_ord
  have hp_pos : 0 < modelBP ωBD ↔
      ωBD < -(17 + Real.sqrt 33) / 16 ∨ -4 / 3 < ωBD := by
    rw [modelBP_def, div_pos_iff, h54_pos, h43_pos, h54_neg, h43_neg]
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact Or.inr h2
      · exact Or.inl h1
    · rintro (h1 | h2)
      · exact Or.inr ⟨h1, by linarith⟩
      · exact Or.inl ⟨by linarith, h2⟩
  rw [hH_pos, hp_pos, modelB_weff_lt_neg_one_third_iff hω hω4 hp0 ht]
  constructor
  · rintro ⟨hp | hp, hw | hw | hw⟩
    · exact Or.inl hw
    · linarith
    · exact Or.inr hw
    · linarith
    · linarith
    · exact Or.inr hw
  · rintro (⟨h1, h2⟩ | h1)
    · exact ⟨Or.inl (by linarith), Or.inl ⟨h1, h2⟩⟩
    · exact ⟨Or.inr h1, Or.inr (Or.inr h1)⟩

/-- Direct derivative characterization of expanding acceleration (`a' > 0 ∧ a'' > 0`) on
`Ioi 0`: equivalent to `(-3 / 2, 2 - 2√3) ∪ (-4 / 3, ∞)`. -/
theorem modelB_expanding_accel_deriv_iff {ωBD : ℝ}
    (hω : 0 < 3 + 2 * ωBD) (hω4 : 4 + 3 * ωBD ≠ 0)
    (hp0 : 5 + 4 * ωBD + modelBSq ωBD ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    (0 < deriv (modelBASol ωBD) t ∧ 0 < deriv (deriv (modelBASol ωBD)) t) ↔
      (-3 / 2 < ωBD ∧ ωBD < 2 - 2 * Real.sqrt 3) ∨ -4 / 3 < ωBD := by
  have ht_pos : 0 < t := ht
  obtain ⟨_, _, ha_d, ha_dd⟩ := rpow_fun_derivs 1 (modelBP ωBD) ht
  have ha_eq : (fun u : ℝ ↦ 1 * u ^ modelBP ωBD) = modelBASol ωBD :=
    funext fun u ↦ by simp
  rw [ha_eq, one_mul] at ha_d ha_dd
  have hiff : (0 < deriv (modelBASol ωBD) t ∧ 0 < deriv (deriv (modelBASol ωBD)) t) ↔
      (0 < hubble (modelBASol ωBD) t ∧ effEoSOfScale (modelBASol ωBD) t < -1 / 3) := by
    have hH : hubble (modelBASol ωBD) t = modelBP ωBD / t := modelB_hubble_sol ωBD ht
    have hweff : effEoSOfScale (modelBASol ωBD) t = -1 + 2 / (3 * modelBP ωBD) := by
      have hrep := modelB_effEoS_repaired ωBD hω4 hp0 ht
      rw [hrep, modelBP_def]
      field_simp [hω4, hp0]
    have ht1 : 0 < t ^ (modelBP ωBD - 1) := Real.rpow_pos_of_pos ht_pos _
    have ht2 : 0 < t ^ (modelBP ωBD - 2) := Real.rpow_pos_of_pos ht_pos _
    rw [ha_d, ha_dd, hH, hweff]
    constructor
    · rintro ⟨hd1, hd2⟩
      have hp_pos : 0 < modelBP ωBD := (mul_pos_iff_of_pos_right ht1).mp hd1
      have hp_gt1 : 1 < modelBP ωBD := by
        have hmul : 0 < modelBP ωBD * (modelBP ωBD - 1) := (mul_pos_iff_of_pos_right ht2).mp hd2
        nlinarith
      refine ⟨div_pos hp_pos ht_pos, ?_⟩
      have hfrac : 2 / (3 * modelBP ωBD) < 2 / 3 := by
        have : 3 < 3 * modelBP ωBD := by linarith
        exact div_lt_div_of_pos_left (by norm_num) (by norm_num) this
      linarith
    · rintro ⟨hH_pos, hw_lt⟩
      have hp_pos : 0 < modelBP ωBD := (div_pos_iff_of_pos_right ht_pos).mp hH_pos
      have hfrac : 2 / (3 * modelBP ωBD) < 2 / 3 := by linarith
      have hp_gt1 : 1 < modelBP ωBD := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at hfrac
        linarith
      exact ⟨mul_pos hp_pos ht1, mul_pos (mul_pos hp_pos (by linarith)) ht2⟩
  exact hiff.trans (modelB_expanding_accel_iff hω hω4 hp0 ht)

/-- On the open interval `(-(17 + √33)/16, -4/3)`, the power-law solution is a contracting
phantom branch: `p < 0`, `H(t) < 0`, and `w_eff < -1`. -/
theorem modelB_contracting_phantom_branch {ωBD : ℝ}
    (hlo : -(17 + Real.sqrt 33) / 16 < ωBD) (hhi : ωBD < -4 / 3)
    {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    modelBP ωBD < 0 ∧ hubble (modelBASol ωBD) t < 0 ∧
      effEoSOfScale (modelBASol ωBD) t < -1 := by
  have hω : 0 < 3 + 2 * ωBD := by
    have : Real.sqrt 33 < 7 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hω4 : 4 + 3 * ωBD ≠ 0 := by linarith
  obtain ⟨_, _, h54_pos, _, _, _⟩ := modelB_sign_iff hω
  have h54 : 0 < 5 + 4 * ωBD + modelBSq ωBD := h54_pos.mpr hlo
  have h43_neg : 4 + 3 * ωBD < 0 := by linarith
  have hp_neg : modelBP ωBD < 0 := by
    rw [modelBP_def]
    exact div_neg_of_pos_of_neg h54 h43_neg
  have ht_pos : 0 < t := ht
  have hH_neg : hubble (modelBASol ωBD) t < 0 := by
    rw [modelB_hubble_sol ωBD ht]
    exact div_neg_of_neg_of_pos hp_neg ht_pos
  have hw_lt : effEoSOfScale (modelBASol ωBD) t < -1 := by
    rw [modelB_effEoS_repaired ωBD hω4 h54.ne' ht]
    have hdiv : 2 * (4 + 3 * ωBD) / (3 * (5 + 4 * ωBD + modelBSq ωBD)) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  exact ⟨hp_neg, hH_neg, hw_lt⟩

/-- Literal compiled `Ξ(t)` formula from Section 4.2: uses the affine base
`3 + s + ω(2 + √(3 + 2 ω)) t` (which collapses to constant `6 Ξ₀` at `ω = 0`) and omits the
factor of `3` under `√(3(3 + 2 ω))` in the `t` coefficient. -/
def modelBXiLiteralSol (ωBD Ξ₀ t : ℝ) : ℝ :=
  Ξ₀ * (3 + modelBSq ωBD + ωBD * (2 + Real.sqrt (3 + 2 * ωBD)) * t) ^ modelBQ ωBD

/-- Literal compiled `V₀` formula from Section 4.2 (misplaced right parenthesis placing
`Ξ₀^{-(1+sq)/2}` inside `(13 + 9 ω_BD + sq * Ξ₀^{-(1+sq)/2})`). -/
def modelBV0Literal (ωBD Ξ₀ : ℝ) : ℝ :=
  2 * (3 + 2 * ωBD) / (4 + 3 * ωBD) ^ 2 *
    (13 + 9 * ωBD + modelBSq ωBD * Ξ₀ ^ (-(1 + modelBSq ωBD) / 2))

/-- Literal compiled `w_eff` formula from Section 4.2 with `22` in place of `2`. -/
def modelBEffEoSLiteral (ωBD : ℝ) : ℝ :=
  -1 + 22 * (4 + 3 * ωBD) / (3 * (5 + 4 * ωBD + modelBSq ωBD))

/-- Literal compiled cosmic acceleration interval `(-(√33 + 17)/16, (6/841)(√22 - 188))`. -/
def modelBAccelIntervalLiteral (ωBD : ℝ) : Prop :=
  -(Real.sqrt 33 + 17) / 16 < ωBD ∧ ωBD < 6 / 841 * (Real.sqrt 22 - 188)

/-- Case-1 erratum: the literal compiled `Ξ(t)` (with affine base `3 + s + ω(2 + √(3 + 2 ω)) t`
collapsing to constant `6 Ξ₀` at `ω = 0` and missing the factor `3` under `√(3 + 2 ω)` at
`ω = -5 / 6`) and literal `V₀` fail `modelBConstraintRepaired` at `t = 1`. -/
theorem erratum_modelB_powerLaw_literal_false :
    (¬ modelBConstraintRepaired 0 1 (modelBV0 0 1) (modelBASol 0) (modelBXiLiteralSol 0 1)
        (fun _ ↦ 0) 1) ∧
      (modelBXiLiteralSol (-5 / 6) 1 1 ≠
          (3 + modelBSq (-5 / 6) + (-5 / 6) * (2 + modelBSq (-5 / 6)) * 1) ^
            modelBQ (-5 / 6) ∧
        ¬ modelBConstraintRepaired (-5 / 6) 1 (modelBV0 (-5 / 6) 1)
          (modelBASol (-5 / 6)) (modelBXiLiteralSol (-5 / 6) 1) (fun _ ↦ 0) 1) ∧
      (modelBV0Literal 0 2 ≠ modelBV0 0 2 ∧
        ¬ modelBConstraintRepaired 0 1 (modelBV0Literal 0 2) (modelBASol 0) (modelBXiSol 0 2)
          (fun _ ↦ 0) 1) := by
  have hsq0 : modelBSq 0 = 3 := modelBSq_zero
  have hv01 : modelBV0 0 1 = 6 := by rw [modelBV0_def, hsq0, Real.one_rpow]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro hlit
    have hξlit_eq : modelBXiLiteralSol 0 1 = fun _ : ℝ ↦ (6 : ℝ) := by
      ext t
      rw [modelBXiLiteralSol, modelBQ_def, hsq0]
      norm_num
    have hderiv_ξ : deriv (modelBXiLiteralSol 0 1) 1 = 0 := by
      rw [hξlit_eq, deriv_const']
    rw [modelBConstraintRepaired_def, hsq0, hv01, hderiv_ξ] at hlit
    have h2 : modelBXiLiteralSol 0 1 1 = 6 := by rw [hξlit_eq]
    have h3 : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by simp
    rw [h2, h3] at hlit
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hlit
    norm_num at hlit
  · have hsq56 : modelBSq (-5 / 6) = 2 := by
      rw [modelBSq_def, show (3 : ℝ) * (3 + 2 * (-5 / 6)) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hq56 : modelBQ (-5 / 6) = 8 / 5 := by rw [modelBQ_def, hsq56]; norm_num
    have hr56 : Real.sqrt (3 + 2 * (-5 / 6 : ℝ)) = 2 / Real.sqrt 3 := by
      rw [show (3 + 2 * (-5 / 6 : ℝ)) = 2 ^ 2 / 3 by norm_num, Real.sqrt_div (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have h3_lo : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    set c : ℝ := (-5 / 6 : ℝ) * (2 + 2 / Real.sqrt 3)
    set B : ℝ := 3 + 2 + c * 1
    have hdiv_lt : 2 / Real.sqrt 3 < 2 := by
      rw [div_lt_iff₀ h3pos]
      linarith
    have hc_neg : c < 0 := by
      dsimp only [c]
      have hpos_f : 0 < 2 + 2 / Real.sqrt 3 := by positivity
      linarith
    have hc_gt : -10 / 3 < c := by
      dsimp only [c]
      linarith
    have hB_gt : (5 / 3 : ℝ) < B := by dsimp only [B]; linarith
    have hB_pos : 0 < B := by linarith
    refine ⟨?_, ?_⟩
    · rw [modelBXiLiteralSol, hsq56, hq56, hr56, one_mul]
      change B ^ (8 / 5 : ℝ) ≠ (3 + 2 + (-5 / 6 : ℝ) * (2 + 2) * 1) ^ (8 / 5 : ℝ)
      have hrhs_eq : (3 + 2 + (-5 / 6 : ℝ) * (2 + 2) * 1) = 5 / 3 := by norm_num
      rw [hrhs_eq]
      exact (Real.rpow_lt_rpow (by norm_num) hB_gt (by norm_num)).ne'
    · intro hlit
      have hξlit_eq : modelBXiLiteralSol (-5 / 6) 1 = fun t : ℝ ↦ (5 + c * t) ^ (8 / 5 : ℝ) := by
        ext t
        rw [modelBXiLiteralSol, hsq56, hq56, hr56]
        dsimp only [c]
        ring_nf
      have hB_eq : (5 + c * (1 : ℝ)) = B := by dsimp only [B]; ring
      have hbase_d : HasDerivAt (fun t : ℝ ↦ 5 + c * t) c 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).const_mul c).const_add 5
      have hξ_hd : HasDerivAt (modelBXiLiteralSol (-5 / 6) 1)
          ((8 / 5 : ℝ) * B ^ (8 / 5 - 1 : ℝ) * c) 1 := by
        rw [hξlit_eq]
        refine ((Real.hasDerivAt_rpow_const (p := (8 / 5 : ℝ))
          (Or.inl (by rw [hB_eq]; exact hB_pos.ne'))).comp 1 hbase_d).congr_deriv ?_
        rw [hB_eq]
      have hξ_d : deriv (modelBXiLiteralSol (-5 / 6) 1) 1 =
          (8 / 5 : ℝ) * c * B ^ (3 / 5 : ℝ) := by
        rw [hξ_hd.deriv, show (8 / 5 : ℝ) - 1 = 3 / 5 by norm_num]
        ring
      have hξ_1 : modelBXiLiteralSol (-5 / 6) 1 1 = B ^ (8 / 5 : ℝ) := by
        rw [hξlit_eq]
        dsimp only
        rw [hB_eq]
      have ha_1 : modelBASol (-5 / 6) 1 = 1 := by simp [modelBASol_apply, Real.one_rpow]
      have ha_d : deriv (modelBASol (-5 / 6)) 1 = 22 / 9 := by
        obtain ⟨_, _, hd, _⟩ := rpow_fun_derivs 1 (modelBP (-5 / 6))
          (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
        have heq : (fun u : ℝ ↦ 1 * u ^ modelBP (-5 / 6)) = modelBASol (-5 / 6) :=
          funext fun u ↦ by simp
        rw [heq, modelBP_def, hsq56, Real.one_rpow] at hd
        linarith
      have hv0_56 : modelBV0 (-5 / 6) 1 = 80 / 9 := by
        rw [modelBV0_def, hsq56, Real.one_rpow]; norm_num
      have hψ_d : deriv (fun _ : ℝ ↦ (0 : ℝ)) 1 = 0 := by simp
      rw [modelBConstraintRepaired_def, hsq56, ha_1, ha_d, hξ_1, hξ_d, hψ_d, hv0_56] at hlit
      simp only [Real.one_rpow, one_mul, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        sub_zero] at hlit
      have hpow52 : (B ^ (8 / 5 : ℝ)) ^ ((3 + (2 : ℝ)) / 2) = B ^ 4 := by
        rw [← Real.rpow_mul hB_pos.le,
          show (8 / 5 : ℝ) * ((3 + 2) / 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hpow_m25 : (B ^ (3 / 5 : ℝ)) ^ 2 / B ^ (8 / 5 : ℝ) = B ^ (-2 / 5 : ℝ) := by
        rw [← Real.rpow_natCast (B ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hB_pos.le,
          ← Real.rpow_sub hB_pos, Nat.cast_ofNat]
        congr 1
        norm_num
      have hterm1 : c * B ^ (3 / 5 : ℝ) < 0 :=
        mul_neg_of_neg_of_pos hc_neg (Real.rpow_pos_of_pos hB_pos _)
      have hcsq : c ^ 2 < 100 / 9 := by nlinarith
      have hBm25 : B ^ (-2 / 5 : ℝ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
      have hterm2 : c ^ 2 * B ^ (-2 / 5 : ℝ) < 100 / 9 := by
        have h1 : c ^ 2 * B ^ (-2 / 5 : ℝ) < (100 / 9 : ℝ) * 1 :=
          mul_lt_mul' hcsq.le hBm25 (Real.rpow_pos_of_pos hB_pos _).le (by norm_num)
        linarith
      have hB4 : (5 / 3 : ℝ) ^ 4 < B ^ 4 := by gcongr
      rw [hpow52] at hlit
      have hterm2' : (-5 / 6 / 2 : ℝ) * (1 / B ^ (8 / 5 : ℝ)) *
          ((8 / 5 : ℝ) * c * B ^ (3 / 5 : ℝ)) ^ 2 =
          (-16 / 15 : ℝ) * (c ^ 2 * B ^ (-2 / 5 : ℝ)) := by
        calc (-5 / 6 / 2 : ℝ) * (1 / B ^ (8 / 5 : ℝ)) * ((8 / 5 : ℝ) * c * B ^ (3 / 5 : ℝ)) ^ 2
            = (-16 / 15 : ℝ) * (c ^ 2 * ((B ^ (3 / 5 : ℝ)) ^ 2 / B ^ (8 / 5 : ℝ))) := by ring
          _ = _ := by rw [hpow_m25]
      rw [hterm2'] at hlit
      linarith
  · have hv_rep : modelBV0 0 2 = 3 / 2 := by
      rw [modelBV0_def, hsq0, show -(1 + (3 : ℝ)) / 2 = -2 by norm_num,
        show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by rw [Real.rpow_neg (by norm_num)]; norm_num]
      norm_num
    have hv_lit : modelBV0Literal 0 2 = 165 / 32 := by
      rw [modelBV0Literal, hsq0, show -(1 + (3 : ℝ)) / 2 = -2 by norm_num,
        show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by rw [Real.rpow_neg (by norm_num)]; norm_num]
      norm_num
    refine ⟨by rw [hv_lit, hv_rep]; norm_num, ?_⟩
    intro hlit
    have hrep := (modelB_powerLaw_solves_all (ωBD := 0) (F₀ := 1) (Ξ₀ := 2) (ψ₀ := 0)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1 1
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
    have hcon := hrep.1
    rw [modelBConstraintRepaired_def] at hcon hlit
    have hdiff : (modelBV0Literal 0 2 - modelBV0 0 2) *
        modelBXiSol 0 2 1 ^ ((3 + modelBSq 0) / 2) = 0 := by
      linear_combination hcon - hlit
    have hξ1 : modelBXiSol 0 2 1 = 2 := by simp [modelBXiSol_apply, Real.one_rpow]
    rw [hv_lit, hv_rep, hξ1, hsq0] at hdiff
    norm_num at hdiff

/-- Case-1 erratum: the literal compiled `w_eff` formula (printing `22` in place of `2`) gives
`8 / 3` instead of `-2 / 3` at `ω_BD = 0, t = 1`. -/
theorem erratum_modelB_effEoS_literal_false :
    modelBEffEoSLiteral 0 ≠ effEoSOfScale (modelBASol 0) 1 := by
  have hsq0 : modelBSq 0 = 3 := modelBSq_zero
  have hlit : modelBEffEoSLiteral 0 = 8 / 3 := by rw [modelBEffEoSLiteral, hsq0]; norm_num
  have hrep : effEoSOfScale (modelBASol 0) 1 = -2 / 3 := by
    rw [modelB_effEoS_repaired 0 (by norm_num) (by rw [hsq0]; norm_num)
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)), hsq0]
    norm_num
  rw [hlit, hrep]
  norm_num

/-- Case-1 erratum: the literal compiled acceleration interval excludes the expanding
accelerating point `ω_BD = 0` (`a(t) = t²`, `H(t) = 2/t > 0`, `w_eff = -2/3 < -1/3`) and
includes the contracting phantom point `ω_BD = -7 / 5` (`p < 0`, `H(t) < 0`). -/
theorem erratum_modelB_accel_literal_false :
    (¬ modelBAccelIntervalLiteral 0 ∧
      0 < hubble (modelBASol 0) 1 ∧ effEoSOfScale (modelBASol 0) 1 < -1 / 3) ∧
    (modelBAccelIntervalLiteral (-7 / 5) ∧
      modelBP (-7 / 5) < 0 ∧ hubble (modelBASol (-7 / 5)) 1 < 0) := by
  have h22 : Real.sqrt 22 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h33 : (27 / 5 : ℝ) < Real.sqrt 33 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h22_pos : 0 < Real.sqrt 22 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    linarith [h.2]
  · have hH : hubble (modelBASol 0) 1 = 2 := by
      rw [modelB_hubble_sol 0 (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)), modelBP_def, modelBSq_zero]
      norm_num
    linarith
  · rw [modelB_effEoS_repaired 0 (by norm_num) (by rw [modelBSq_zero]; norm_num)
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ)), modelBSq_zero]
    norm_num
  · refine ⟨by linarith, by linarith⟩
  · have hlo : -(17 + Real.sqrt 33) / 16 < (-7 / 5 : ℝ) := by linarith
    have hhi : (-7 / 5 : ℝ) < -4 / 3 := by norm_num
    have hbr := modelB_contracting_phantom_branch hlo hhi
      (by norm_num : (1 : ℝ) ∈ Ioi (0 : ℝ))
    exact ⟨hbr.1, hbr.2.1⟩

end Papers.arxiv_2206_03302

end
