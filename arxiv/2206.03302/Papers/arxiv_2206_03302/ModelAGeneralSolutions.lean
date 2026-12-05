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
public import Papers.arxiv_2206_03302.ModelA
public import Papers.arxiv_2206_03302.ModelASpecialSolutions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Model A: General Solutions, Field-Equation Realization, and Asymptotics

Formalizes the general (`Φ₁ Φ₂ ≠ 0`) closed-form solution, full Section 2 / Euler–Lagrange
realizability for both the general and special-case (`Φ₁ Φ₂ = 0`) branches, global and
singular-domain closed-form antiderivatives (`arctan` and `log`), non-vacuity witness with
`ψ' ≠ 0`, asymptotic de Sitter limit (`w_eff → -1`), and the general Hubble erratum in
Section 4.1 (`\label{sec4}`, lines 562–574) of `arXiv:2206.03302v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03302.modelAHSol`: Repaired general-case Hubble function.
* `Papers.arxiv_2206_03302.modelAConservedI0_modelAHSol`,
  `Papers.arxiv_2206_03302.modelA_reducedODE_modelAHSol`: Verification of `Ī₀ = H₀` and
  `\label{sc.01bb}` for `modelAHSol`.
* `Papers.arxiv_2206_03302.modelAFullSystem`: Combined Model A, Section 2, and
  Euler–Lagrange realizability predicate.
* `Papers.arxiv_2206_03302.modelAHSol_satisfies_fieldEqs`: Full verification of all four
  Model A field equations, all four Section 2 field equations, and the vector Euler–Lagrange
  equation for `jordanPowerLagrangian`.
* `Papers.arxiv_2206_03302.modelAAPlus_satisfies_fieldEqs`,
  `Papers.arxiv_2206_03302.modelAAMinus_satisfies_fieldEqs`: Realization of `modelAAPlus`
  and `modelAAMinus` as the `Φ₂ = 0` and `Φ₁ = 0` special cases of `modelAHSol_satisfies_fieldEqs`.
* `Papers.arxiv_2206_03302.modelA_general_solution_exists_pos`,
  `Papers.arxiv_2206_03302.modelA_general_solution_exists_opp`,
  `Papers.arxiv_2206_03302.modelA_general_solution_exists_negPos`: Closed-form existence of
  smooth `(a, ψ)` pairs for `Φ₁ > 0, Φ₂ > 0` (on `ℝ`), `Φ₁ > 0, Φ₂ < 0` (on
  `Ioi (log(-Φ₂ / Φ₁) / (2 Ω))`), and `Φ₁ < 0, Φ₂ > 0` (on `Iio (log(-Φ₂ / Φ₁) / (2 Ω))`).
* `Papers.arxiv_2206_03302.modelA_general_solution_witness`: Non-vacuity witness with
  `ψ' ≠ 0`.
* `Papers.arxiv_2206_03302.tendsto_effEoS_modelAHSol_atTop`: Asymptotic de Sitter limit
  `w_eff → -1` as `t → +∞`.
* `Papers.arxiv_2206_03302.erratum_modelA_generalH_literal_false`: Refutation of the
  literal general Hubble formula (line 564).

## Source correspondence

* `main.tex`, Section 4.1 (lines 562–574).

## Formalization Notes

* Lines 564–567: general `H(t)` omits `(1 + ω_BD)(Φ₁ exp(2Ωt) - Φ₂)` in the first numerator
  and uses `1 + V₀` instead of `2 V₀` (`erratum_modelA_generalH_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open Filter Set
open scoped ContDiff Topology

/-! ### 1. General-Case Hubble Function and Reduced ODE Verification -/

/-- Repaired general-case Hubble function (`Φ₁ Φ₂ ≠ 0`):
`H(t) = (((1+ω_BD)/(4+3ω_BD)) Ω (Φ₁ exp(2Ωt) - Φ₂) + H₀ exp(Ωt)) / (Φ₁ exp(2Ωt) + Φ₂)`. -/
def modelAHSol (ωBD V₀ Φ₁ Φ₂ H₀ t : ℝ) : ℝ :=
  ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ *
      (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) - Φ₂) +
    H₀ * Real.exp (modelAOmega ωBD V₀ * t)) /
    (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂)

@[simp]
lemma modelAHSol_apply (ωBD V₀ Φ₁ Φ₂ H₀ t : ℝ) :
    modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t =
      ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ *
          (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) - Φ₂) +
        H₀ * Real.exp (modelAOmega ωBD V₀ * t)) /
        (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂) := by
  rfl

private lemma exp_two_eq_sq (Ω t : ℝ) :
    Real.exp (2 * Ω * t) = Real.exp (Ω * t) ^ 2 := by
  rw [show 2 * Ω * t = Ω * t + Ω * t by ring, Real.exp_add, sq]

private lemma exp_three_eq_cube (Ω t : ℝ) :
    Real.exp (3 * Ω * t) = Real.exp (Ω * t) ^ 3 := by
  rw [show 3 * Ω * t = Ω * t + Ω * t + Ω * t by ring, Real.exp_add, Real.exp_add]
  ring

private lemma exp_neg_mul_eq_inv (Ω t : ℝ) :
    Real.exp (-Ω * t) = (Real.exp (Ω * t))⁻¹ := by
  rw [neg_mul, Real.exp_neg]

private lemma exp_mul_neg_eq_one (Ω t : ℝ) :
    Real.exp (Ω * t) * Real.exp (-Ω * t) = 1 := by
  rw [← Real.exp_add]
  simp

private lemma modelAPhiSol_eq_exp_mul (Φ₁ Φ₂ Ω t : ℝ) :
    modelAPhiSol Φ₁ Φ₂ Ω t = (Φ₁ * Real.exp (2 * Ω * t) + Φ₂) * Real.exp (-Ω * t) := by
  rw [modelAPhiSol_apply, exp_two_eq_sq, exp_neg_mul_eq_inv]
  field_simp [(Real.exp_pos (Ω * t)).ne']

private lemma deriv_modelAPhiSol_eq_exp_mul (Φ₁ Φ₂ Ω t : ℝ) :
    deriv (modelAPhiSol Φ₁ Φ₂ Ω) t =
      Ω * (Φ₁ * Real.exp (2 * Ω * t) - Φ₂) * Real.exp (-Ω * t) := by
  rw [deriv_modelAPhiSol, exp_two_eq_sq, exp_neg_mul_eq_inv]
  field_simp [(Real.exp_pos (Ω * t)).ne']

/-- `modelAHSol` satisfies the conservation law `Ī₀ = H₀`. -/
theorem modelAConservedI0_modelAHSol {ωBD V₀ Φ₁ Φ₂ H₀ : ℝ} {a : ℝ → ℝ} {t : ℝ}
    (hden : Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂ ≠ 0)
    (ha : hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) :
    modelAConservedI0 ωBD a (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) t = H₀ := by
  rw [modelAConservedI0_apply, ha, modelAHSol_apply, modelAPhiSol_eq_exp_mul,
    deriv_modelAPhiSol_eq_exp_mul]
  set Ω := modelAOmega ωBD V₀
  have hden_sq : Φ₁ * Real.exp (Ω * t) ^ 2 + Φ₂ ≠ 0 := by rwa [← exp_two_eq_sq]
  rw [exp_two_eq_sq, exp_neg_mul_eq_inv]
  field_simp [hden_sq, (Real.exp_pos (Ω * t)).ne']
  ring

private lemma deriv_modelAHSol {ωBD V₀ Φ₁ Φ₂ H₀ t : ℝ}
    (hden : Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂ ≠ 0) :
    let Ω := modelAOmega ωBD V₀
    let C := (1 + ωBD) / (4 + 3 * ωBD) * Ω
    deriv (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀) t =
      (4 * Ω * C * Φ₁ * Φ₂ * Real.exp (2 * Ω * t) -
        Ω * H₀ * Φ₁ * Real.exp (3 * Ω * t) +
        Ω * H₀ * Φ₂ * Real.exp (Ω * t)) /
        (Φ₁ * Real.exp (2 * Ω * t) + Φ₂) ^ 2 := by
  intro Ω C
  have hfun : modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ =
      fun s ↦ (C * (Φ₁ * Real.exp (2 * Ω * s) - Φ₂) + H₀ * Real.exp (Ω * s)) /
        (Φ₁ * Real.exp (2 * Ω * s) + Φ₂) :=
    funext (modelAHSol_apply ωBD V₀ Φ₁ Φ₂ H₀)
  have hdN : HasDerivAt
      (fun s ↦ C * (Φ₁ * Real.exp (2 * Ω * s) - Φ₂) + H₀ * Real.exp (Ω * s))
      (2 * Ω * C * Φ₁ * Real.exp (2 * Ω * t) + Ω * H₀ * Real.exp (Ω * t)) t := by
    have h1 := ((((hasDerivAt_id' t).const_mul (2 * Ω)).exp).const_mul Φ₁).sub_const Φ₂
    have h2 := (((hasDerivAt_id' t).const_mul Ω).exp).const_mul H₀
    exact ((h1.const_mul C).add h2).congr_deriv (by ring)
  have hdD : HasDerivAt (fun s ↦ Φ₁ * Real.exp (2 * Ω * s) + Φ₂)
      (2 * Ω * Φ₁ * Real.exp (2 * Ω * t)) t :=
    (((((hasDerivAt_id' t).const_mul (2 * Ω)).exp).const_mul Φ₁).add_const Φ₂).congr_deriv
      (by ring)
  rw [hfun, (hdN.fun_div hdD hden).deriv]
  have h3 : Real.exp (2 * Ω * t) * Real.exp (Ω * t) = Real.exp (3 * Ω * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [← h3]
  field_simp [hden]
  ring

/-- `modelAHSol` satisfies the repaired reduced Hubble ODE. -/
theorem modelA_reducedODE_modelAHSol {ωBD V₀ Φ₁ Φ₂ H₀ t : ℝ}
    (hΩ_nonneg : 0 ≤ 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0)
    (hden : Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂ ≠ 0) :
    let Ω := modelAOmega ωBD V₀
    let Φ := modelAPhiSol Φ₁ Φ₂ Ω
    deriv (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀) t =
      2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) -
        (deriv Φ t / Φ t) * modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t := by
  intro Ω Φ
  dsimp only [Φ]
  have hΩ_sq : Ω ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) :=
    modelAOmega_sq_of_nonneg hΩ_nonneg
  rw [deriv_modelAHSol hden, modelAHSol_apply, modelAPhiSol_eq_exp_mul,
    deriv_modelAPhiSol_eq_exp_mul]
  dsimp only [Ω] at hden hΩ_sq ⊢
  have hden_sq : Φ₁ * Real.exp (modelAOmega ωBD V₀ * t) ^ 2 + Φ₂ ≠ 0 := by
    rwa [← exp_two_eq_sq]
  have hexp_ne : Real.exp (modelAOmega ωBD V₀ * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [exp_two_eq_sq, exp_three_eq_cube, exp_neg_mul_eq_inv]
  rw [show 2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) =
      (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ ^ 2 by
    rw [hΩ_sq, show (1 + ωBD) / (4 + 3 * ωBD) * (2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) =
        (2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD))) * ((4 + 3 * ωBD) / (4 + 3 * ωBD)) by ring,
      div_self hω43, mul_one]]
  field_simp [hden_sq, hexp_ne, hω43]
  ring

/-! ### 2. Full Field-Equation and Euler–Lagrange Realization -/

private lemma contDiffAt_two_of_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiffAt ℝ 2 f t :=
  (hf.of_le (by simp)).contDiffAt

/-- Full Model A realizability predicate at `t`: all four Model A field equations for `(a, Φ, ψ)`,
all four Section 2 field equations for `(a, Φ / a³, ψ)`, and the vector Euler–Lagrange equation
for `jordanPowerLagrangian` at `(κ, λ) = (1 / 2, 1)`. -/
def modelAFullSystem (ωBD F₀ V₀ : ℝ) (a Φ ψ : ℝ → ℝ) (t : ℝ) : Prop :=
  let φ := fun s ↦ Φ s / a s ^ 3
  let F := powerCoupling F₀ (1 / 2)
  let V := powerPotential V₀ 1
  (modelAConstraintEq ωBD F₀ V₀ a Φ ψ t ∧
    modelAAEq ωBD a Φ t ∧
    modelAPhiEqRepaired ωBD F₀ V₀ a Φ ψ t ∧
    modelAPsiEq Φ ψ t) ∧
  (hamiltonianConstraintEq ωBD F V a φ ψ t ∧
    scaleFactorFieldEq ωBD F V a φ ψ t ∧
    scalarPhiFieldEqRepaired ωBD (fun _ ↦ F₀ ^ 2) (fun _ ↦ V₀) a φ ψ t ∧
    scalarPsiFieldEq F (fun _ ↦ F₀ ^ 2) a φ ψ t) ∧
  HasDerivAt
    (fun s ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1 (curveOf a φ ψ s, u))
      (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
    (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1
      (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t

lemma modelAFullSystem_iff (ωBD F₀ V₀ : ℝ) (a Φ ψ : ℝ → ℝ) (t : ℝ) :
    modelAFullSystem ωBD F₀ V₀ a Φ ψ t ↔
      let φ := fun s ↦ Φ s / a s ^ 3
      let F := powerCoupling F₀ (1 / 2)
      let V := powerPotential V₀ 1
      (modelAConstraintEq ωBD F₀ V₀ a Φ ψ t ∧
        modelAAEq ωBD a Φ t ∧
        modelAPhiEqRepaired ωBD F₀ V₀ a Φ ψ t ∧
        modelAPsiEq Φ ψ t) ∧
      (hamiltonianConstraintEq ωBD F V a φ ψ t ∧
        scaleFactorFieldEq ωBD F V a φ ψ t ∧
        scalarPhiFieldEqRepaired ωBD (fun _ ↦ F₀ ^ 2) (fun _ ↦ V₀) a φ ψ t ∧
        scalarPsiFieldEq F (fun _ ↦ F₀ ^ 2) a φ ψ t) ∧
      HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1
            (curveOf a φ ψ s, u)) (mkConfig (deriv a s) (deriv φ s) (deriv ψ s)))
        (fderiv ℝ (fun y ↦ jordanPowerLagrangian ωBD F₀ V₀ (1 / 2) 1
          (y, mkConfig (deriv a t) (deriv φ t) (deriv ψ t))) (curveOf a φ ψ t)) t := by
  rfl

/-- Any local smooth realization `(a, Φ, ψ)` with `H = modelAHSol`, `Φ = modelAPhiSol`, and
`ψ' = c_ψ / Φ` satisfying `F₀² c_ψ² = -3 (4 + 3 ω_BD) H₀² - 8 V₀ Φ₁ Φ₂` solves all four
repaired Model A field equations, all four Section 2 field equations, and the Euler–Lagrange
equation for `jordanPowerLagrangian`. -/
theorem modelAHSol_satisfies_fieldEqs {ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ}
    {a ψ : ℝ → ℝ} {t : ℝ}
    (hΩ_nonneg : 0 ≤ 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (ha_cd : ContDiffAt ℝ 2 a t) (hψ_cd : ContDiffAt ℝ 2 ψ t)
    (ha_pos : 0 < a t)
    (hΦ_pos : 0 < modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t)
    (ha_H : ∀ᶠ s in 𝓝 t, hubble a s = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ s)
    (hψ_d : ∀ᶠ s in 𝓝 t, deriv ψ s = c_ψ / modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) s)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂) :
    let Ω := modelAOmega ωBD V₀
    let Φ := modelAPhiSol Φ₁ Φ₂ Ω
    modelAFullSystem ωBD F₀ V₀ a Φ ψ t := by
  intro Ω Φ
  rw [modelAFullSystem_iff]
  set φ : ℝ → ℝ := fun s ↦ Φ s / a s ^ 3
  have hΦ_cd2 : ContDiffAt ℝ 2 Φ t := contDiffAt_two_of_infty (contDiff_modelAPhiSol Φ₁ Φ₂ Ω) t
  have hΦ0 : Φ t ≠ 0 := hΦ_pos.ne'
  have ha0 : a t ≠ 0 := ha_pos.ne'
  have hden : Φ₁ * Real.exp (2 * Ω * t) + Φ₂ ≠ 0 := by
    intro hz
    have h0 : Φ t = 0 := by
      change modelAPhiSol Φ₁ Φ₂ Ω t = 0
      rw [modelAPhiSol_eq_exp_mul, hz, zero_mul]
    exact hΦ0 h0
  have ha1 : DifferentiableAt ℝ a t := ha_cd.differentiableAt (by decide)
  have ha2 : DifferentiableAt ℝ (deriv a) t := ha_cd.differentiableAt_deriv_two
  have hΦ1 : DifferentiableAt ℝ Φ t := hΦ_cd2.differentiableAt (by decide)
  have hdH : deriv (hubble a) t = deriv (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀) t :=
    Filter.EventuallyEq.deriv_eq ha_H
  have hH_t : hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t := ha_H.self_of_nhds
  have hψ'_t : deriv ψ t = c_ψ / Φ t := hψ_d.self_of_nhds
  have hdH_eq : deriv (hubble a) t = (deriv (deriv a) t * a t - deriv a t ^ 2) / a t ^ 2 :=
    (hasDerivAt_hubble ha1 ha2 ha0).deriv
  have hdH_ode : deriv (hubble a) t =
      2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) - (deriv Φ t / Φ t) * hubble a t := by
    have h := modelA_reducedODE_modelAHSol (H₀ := H₀) hΩ_nonneg hω43 hden
    dsimp only at h
    rwa [← hdH, ← hH_t] at h
  have hΦdd : deriv (deriv Φ) t = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) * Φ t :=
    modelAPhiSol_satisfies_phiDD Φ₁ Φ₂ t hΩ_nonneg
  have hΦd_sq : deriv Φ t ^ 2 = Ω ^ 2 * (Φ t ^ 2 - 4 * Φ₁ * Φ₂) := by
    dsimp only [Φ]
    rw [deriv_modelAPhiSol, modelAPhiSol_apply]
    have hmul : Real.exp (Ω * t) * Real.exp (-Ω * t) = 1 := exp_mul_neg_eq_one Ω t
    linear_combination -4 * Ω ^ 2 * Φ₁ * Φ₂ * hmul
  have hΩ_sq : Ω ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) :=
    modelAOmega_sq_of_nonneg hΩ_nonneg
  have hI0 := modelAConservedI0_modelAHSol hden hH_t
  rw [modelAConservedI0_apply] at hI0
  have hcon : modelAConstraintEq ωBD F₀ V₀ a Φ ψ t := by
    rw [modelAConstraintEq_def, ← hubble_apply, hψ'_t]
    have hHΦ : hubble a t * Φ t = (1 + ωBD) / (4 + 3 * ωBD) * deriv Φ t + H₀ := by
      linarith
    have h1 : (3 / 2 : ℝ) * (4 + 3 * ωBD) * Φ t * hubble a t ^ 2 -
        3 * (1 + ωBD) * hubble a t * deriv Φ t +
        ωBD / 2 * (deriv Φ t ^ 2 / Φ t) +
        1 / 2 * F₀ ^ 2 * Φ t * (c_ψ / Φ t) ^ 2 + V₀ * Φ t =
      (((3 / 2 : ℝ) * (4 + 3 * ωBD) * (hubble a t * Φ t) ^ 2 -
        3 * (1 + ωBD) * (hubble a t * Φ t) * deriv Φ t +
        ωBD / 2 * deriv Φ t ^ 2 + V₀ * Φ t ^ 2) +
        1 / 2 * F₀ ^ 2 * c_ψ ^ 2) / Φ t := by
      field_simp [hΦ0]
      ring
    rw [h1, hHΦ, mul_assoc (1 / 2 : ℝ), hbal]
    have h2 : (3 / 2 : ℝ) * (4 + 3 * ωBD) * ((1 + ωBD) / (4 + 3 * ωBD) * deriv Φ t + H₀) ^ 2 -
        3 * (1 + ωBD) * ((1 + ωBD) / (4 + 3 * ωBD) * deriv Φ t + H₀) * deriv Φ t +
        ωBD / 2 * deriv Φ t ^ 2 + V₀ * Φ t ^ 2 +
        1 / 2 * (-3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂) =
      (-(3 + 2 * ωBD) / (2 * (4 + 3 * ωBD))) * deriv Φ t ^ 2 + V₀ * Φ t ^ 2 -
        4 * V₀ * Φ₁ * Φ₂ := by
      field_simp [hω43]
      ring
    rw [h2, hΦd_sq, hΩ_sq]
    field_simp [hΦ0, hω43, hω32]
    ring
  have hω_sq : (3 + 2 * ωBD) * deriv (deriv Φ) t = 2 * V₀ * (4 + 3 * ωBD) * Φ t := by
    rw [hΦdd]
    field_simp [hω32]
  have haeq : modelAAEq ωBD a Φ t := by
    rw [modelAAEq_def]
    rw [hubble_apply] at hdH_ode
    field_simp [ha0, hΦ0, hω32] at hdH_ode hdH_eq ⊢
    have haeq_mul : (3 + 2 * ωBD) * ((4 + 3 * ωBD) *
        (a t * (Φ t * deriv (deriv a) t + deriv a t * deriv Φ t) - Φ t * deriv a t ^ 2) -
        a t ^ 2 * (1 + ωBD) * deriv (deriv Φ) t) = 0 := by
      linear_combination (4 + 3 * ωBD) * a t * hdH_ode -
        (4 + 3 * ωBD) * (3 + 2 * ωBD) * Φ t * hdH_eq - (1 + ωBD) * a t ^ 2 * hω_sq
    linear_combination (mul_eq_zero.mp haeq_mul).resolve_left hω32
  have hphieq : modelAPhiEqRepaired ωBD F₀ V₀ a Φ ψ t := by
    rw [modelAPhiEqRepaired_def]
    rw [modelAConstraintEq_def] at hcon
    rw [modelAAEq_def] at haeq
    field_simp [ha0, hΦ0] at hcon haeq ⊢
    have hcomb : (4 + 3 * ωBD) * (3 * (2 + ωBD) * Φ t ^ 2 * deriv a t ^ 2 +
        6 * (1 + ωBD) * Φ t ^ 2 * a t * deriv (deriv a) t +
        ωBD * a t ^ 2 * deriv Φ t ^ 2 - 2 * ωBD * a t ^ 2 * Φ t * deriv (deriv Φ) t +
        F₀ ^ 2 * a t ^ 2 * Φ t ^ 2 * deriv ψ t ^ 2 - 2 * V₀ * a t ^ 2 * Φ t ^ 2) = 0 := by
      linear_combination (4 + 3 * ωBD) * hcon + 6 * (1 + ωBD) * Φ t * haeq +
        2 * a t ^ 2 * Φ t * hω_sq
    linear_combination (mul_eq_zero.mp hcomb).resolve_left hω43
  have hpsieq : modelAPsiEq Φ ψ t := by
    rw [modelAPsiEq_def, hψ'_t]
    have hψ_dd : deriv (deriv ψ) t = -(c_ψ * deriv Φ t / Φ t ^ 2) := by
      rw [Filter.EventuallyEq.deriv_eq hψ_d]
      have hdinv := ((hΦ1.hasDerivAt.inv hΦ0).const_mul c_ψ).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ div_eq_mul_inv c_ψ (Φ s))
      refine (hdinv.congr_deriv ?_).deriv
      ring
    rw [hψ_dd]
    field_simp [hΦ0]
    ring
  have hmod : modelAConstraintEq ωBD F₀ V₀ a Φ ψ t ∧ modelAAEq ωBD a Φ t ∧
      modelAPhiEqRepaired ωBD F₀ V₀ a Φ ψ t ∧ modelAPsiEq Φ ψ t :=
    ⟨hcon, haeq, hphieq, hpsieq⟩
  have horig := (modelA_fieldEqs_iff_original ωBD F₀ V₀ ha_cd hΦ_cd2 ha_pos hΦ_pos hF₀).mp hmod
  refine ⟨hmod, horig, ?_⟩
  have hφ_cd2 : ContDiffAt ℝ 2 φ t := hΦ_cd2.div (ha_cd.pow 3) (pow_ne_zero 3 ha0)
  exact modelA_eulerLagrange_of_fieldEqs hF₀ ha_cd hφ_cd2 hψ_cd ha_pos
    (div_pos hΦ_pos (pow_pos ha_pos 3)) horig.2.1 horig.2.2.1 horig.2.2.2

/-- Realization of the `Φ₂ = 0` special-case solution `(modelAAPlus, modelAPhiSol Φ₁ 0 Ω, ψ)`
as a special case of `modelAHSol_satisfies_fieldEqs`, solving all Model A, Section 2, and
Euler–Lagrange equations. -/
theorem modelAAPlus_satisfies_fieldEqs {ωBD F₀ V₀ Φ₁ a₀ H₀ ψ₀ c_ψ : ℝ} (t : ℝ)
    (hΦ₁ : 0 < Φ₁) (ha₀ : 0 < a₀)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * (H₀ * Φ₁) ^ 2) :
    let Ω := modelAOmega ωBD V₀
    let a := modelAAPlus ωBD V₀ a₀ H₀
    let Φ := modelAPhiSol Φ₁ 0 Ω
    let ψ := fun s ↦ ψ₀ - c_ψ / (Ω * Φ₁) * Real.exp (-Ω * s)
    modelAFullSystem ωBD F₀ V₀ a Φ ψ t := by
  intro Ω a Φ ψ
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  have ha_cd : ContDiffAt ℝ 2 a t := contDiffAt_two_of_infty (contDiff_modelAAPlus ωBD V₀ a₀ H₀) t
  have hψ_cd : ContDiffAt ℝ 2 ψ t :=
    contDiffAt_two_of_infty
      (contDiff_const.sub (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)) t
  have ha_pos : 0 < a t := by
    dsimp only [a]
    rw [modelAAPlus_apply]
    exact mul_pos ha₀ (Real.exp_pos _)
  have hΦ_pos : 0 < Φ t := by
    dsimp only [Φ]
    rw [modelAPhiSol_apply]
    simpa using mul_pos hΦ₁ (Real.exp_pos _)
  have ha_H : ∀ s, hubble a s = modelAHSol ωBD V₀ Φ₁ 0 (H₀ * Φ₁) s := fun s ↦ by
    dsimp only [a]
    rw [hubble_modelAAPlus ha₀.ne' hΩ.ne' s, modelAHPlus_apply, modelAHSol_apply]
    dsimp only [Ω] at *
    have he1 : Real.exp (modelAOmega ωBD V₀ * s) ≠ 0 := (Real.exp_pos _).ne'
    rw [exp_two_eq_sq, exp_neg_mul_eq_inv]
    field_simp [hΦ₁.ne', he1]
    ring
  have hψ_d : ∀ s, deriv ψ s = c_ψ / Φ s := fun s ↦ by
    have hd := ((((hasDerivAt_id' s).const_mul (-Ω)).exp).const_mul
      (c_ψ / (Ω * Φ₁))).const_sub ψ₀
    rw [hd.deriv]
    dsimp only [Φ]
    rw [modelAPhiSol_apply, zero_mul, add_zero, exp_neg_mul_eq_inv]
    have he1 : Real.exp (Ω * s) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hΩ.ne', hΦ₁.ne', he1]
  exact modelAHSol_satisfies_fieldEqs hΩ_pos.le hω43 hω32 hF₀ ha_cd hψ_cd ha_pos hΦ_pos
    (Eventually.of_forall ha_H) (Eventually.of_forall hψ_d) (by simpa using hbal)

/-- Realization of the `Φ₁ = 0` special-case solution `(modelAAMinus, modelAPhiSol 0 Φ₂ Ω, ψ)`
as a special case of `modelAHSol_satisfies_fieldEqs`, solving all Model A, Section 2, and
Euler–Lagrange equations. -/
theorem modelAAMinus_satisfies_fieldEqs {ωBD F₀ V₀ Φ₂ a₀ H₀ ψ₀ c_ψ : ℝ} (t : ℝ)
    (hΦ₂ : 0 < Φ₂) (ha₀ : 0 < a₀)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * (H₀ * Φ₂) ^ 2) :
    let Ω := modelAOmega ωBD V₀
    let a := modelAAMinus ωBD V₀ a₀ H₀
    let Φ := modelAPhiSol 0 Φ₂ Ω
    let ψ := fun s ↦ ψ₀ + c_ψ / (Ω * Φ₂) * Real.exp (Ω * s)
    modelAFullSystem ωBD F₀ V₀ a Φ ψ t := by
  intro Ω a Φ ψ
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  have ha_cd : ContDiffAt ℝ 2 a t := contDiffAt_two_of_infty (contDiff_modelAAMinus ωBD V₀ a₀ H₀) t
  have hψ_cd : ContDiffAt ℝ 2 ψ t :=
    contDiffAt_two_of_infty
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)) t
  have ha_pos : 0 < a t := by
    dsimp only [a]
    rw [modelAAMinus_apply]
    exact mul_pos ha₀ (Real.exp_pos _)
  have hΦ_pos : 0 < Φ t := by
    dsimp only [Φ]
    rw [modelAPhiSol_apply]
    simpa using mul_pos hΦ₂ (Real.exp_pos _)
  have ha_H : ∀ s, hubble a s = modelAHSol ωBD V₀ 0 Φ₂ (H₀ * Φ₂) s := fun s ↦ by
    dsimp only [a]
    rw [hubble_modelAAMinus ha₀.ne' hΩ.ne' s, modelAHMinus_apply, modelAHSol_apply]
    field_simp [hΦ₂.ne']
    ring
  have hψ_d : ∀ s, deriv ψ s = c_ψ / Φ s := fun s ↦ by
    have hd := ((((hasDerivAt_id' s).const_mul Ω).exp).const_mul
      (c_ψ / (Ω * Φ₂))).const_add ψ₀
    rw [hd.deriv]
    dsimp only [Φ]
    rw [modelAPhiSol_apply, zero_mul, zero_add, exp_neg_mul_eq_inv]
    have he1 : Real.exp (Ω * s) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hΩ.ne', hΦ₂.ne', he1]
  exact modelAHSol_satisfies_fieldEqs hΩ_pos.le hω43 hω32 hF₀ ha_cd hψ_cd ha_pos hΦ_pos
    (Eventually.of_forall ha_H) (Eventually.of_forall hψ_d) (by simpa using hbal)

/-! ### 3. General-Case Closed-Form Antiderivatives and Witness -/

private lemma hubble_pow_mul_exp {ωBD V₀ Φ₁ Φ₂ H₀ t : ℝ} {θ : ℝ → ℝ}
    (hΦ_pos : 0 < modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t)
    (hden : Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂ ≠ 0)
    (hθ : HasDerivAt θ
      (H₀ * Real.exp (modelAOmega ωBD V₀ * t) /
        (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂)) t) :
    let Ω := modelAOmega ωBD V₀
    let α := (1 + ωBD) / (4 + 3 * ωBD)
    hubble (fun s ↦ modelAPhiSol Φ₁ Φ₂ Ω s ^ α * Real.exp (θ s)) t =
      modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t := by
  intro Ω α
  have hΦ1 := ((contDiff_modelAPhiSol Φ₁ Φ₂ Ω).differentiable (by simp) t).hasDerivAt
  have hrpow : HasDerivAt (fun s ↦ modelAPhiSol Φ₁ Φ₂ Ω s ^ α)
      (α * modelAPhiSol Φ₁ Φ₂ Ω t ^ (α - 1) * deriv (modelAPhiSol Φ₁ Φ₂ Ω) t) t :=
    (Real.hasDerivAt_rpow_const (Or.inl hΦ_pos.ne')).comp t hΦ1
  have ha_d := hrpow.fun_mul hθ.exp
  rw [hubble_apply, ha_d.deriv]
  have hpow : modelAPhiSol Φ₁ Φ₂ Ω t ^ (α - 1) * modelAPhiSol Φ₁ Φ₂ Ω t =
      modelAPhiSol Φ₁ Φ₂ Ω t ^ α := by
    have h1 : modelAPhiSol Φ₁ Φ₂ Ω t ^ (α - 1) * modelAPhiSol Φ₁ Φ₂ Ω t ^ (1 : ℝ) =
        modelAPhiSol Φ₁ Φ₂ Ω t ^ ((α - 1) + 1) :=
      (Real.rpow_add hΦ_pos _ _).symm
    simpa using h1
  have hpow2 : modelAPhiSol Φ₁ Φ₂ Ω t ^ (α - 1) =
      modelAPhiSol Φ₁ Φ₂ Ω t ^ α / modelAPhiSol Φ₁ Φ₂ Ω t := by
    rw [← hpow]
    exact (mul_div_cancel_right₀ _ hΦ_pos.ne').symm
  have hexp_th : Real.exp (θ t) ≠ 0 := (Real.exp_pos _).ne'
  have hΦα : modelAPhiSol Φ₁ Φ₂ Ω t ^ α ≠ 0 := (Real.rpow_pos_of_pos hΦ_pos α).ne'
  have hdiv_step :
      (α * modelAPhiSol Φ₁ Φ₂ Ω t ^ (α - 1) * deriv (modelAPhiSol Φ₁ Φ₂ Ω) t * Real.exp (θ t) +
        modelAPhiSol Φ₁ Φ₂ Ω t ^ α * (Real.exp (θ t) *
          (H₀ * Real.exp (Ω * t) / (Φ₁ * Real.exp (2 * Ω * t) + Φ₂)))) /
        (modelAPhiSol Φ₁ Φ₂ Ω t ^ α * Real.exp (θ t)) =
      α * (deriv (modelAPhiSol Φ₁ Φ₂ Ω) t / modelAPhiSol Φ₁ Φ₂ Ω t) +
        H₀ * Real.exp (Ω * t) / (Φ₁ * Real.exp (2 * Ω * t) + Φ₂) := by
    rw [hpow2]
    field_simp [hΦα, hexp_th, hΦ_pos.ne', hden]
  rw [hdiv_step, deriv_modelAPhiSol_eq_exp_mul, modelAPhiSol_eq_exp_mul, modelAHSol_apply]
  dsimp only [Ω, α] at hden ⊢
  have hden_sq : Φ₁ * Real.exp (modelAOmega ωBD V₀ * t) ^ 2 + Φ₂ ≠ 0 := by
    rwa [← exp_two_eq_sq]
  have he1 : Real.exp (modelAOmega ωBD V₀ * t) ≠ 0 := (Real.exp_pos _).ne'
  rw [exp_two_eq_sq, exp_neg_mul_eq_inv]
  field_simp [hden_sq, he1]

private lemma hasDerivAt_arctan_antideriv {Φ₁ Φ₂ Ω c : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂) (hΩ : Ω ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ c / (Ω * Real.sqrt (Φ₁ * Φ₂)) *
        Real.arctan (Real.sqrt (Φ₁ / Φ₂) * Real.exp (Ω * s)))
      (c * Real.exp (Ω * t) / (Φ₁ * Real.exp (2 * Ω * t) + Φ₂)) t := by
  have hu : HasDerivAt (fun s ↦ Real.sqrt (Φ₁ / Φ₂) * Real.exp (Ω * s))
      (Real.sqrt (Φ₁ / Φ₂) * (Ω * Real.exp (Ω * t))) t :=
    ((((hasDerivAt_id' t).const_mul Ω).exp).const_mul (Real.sqrt (Φ₁ / Φ₂))).congr_deriv
      (by ring)
  have harctan := (Real.hasDerivAt_arctan _).comp t hu
  refine (harctan.const_mul (c / (Ω * Real.sqrt (Φ₁ * Φ₂)))).congr_deriv ?_
  have hden1 : 1 + (Real.sqrt (Φ₁ / Φ₂) * Real.exp (Ω * t)) ^ 2 =
      (Φ₁ * Real.exp (Ω * t) ^ 2 + Φ₂) / Φ₂ := by
    rw [mul_pow, Real.sq_sqrt (div_pos hΦ₁ hΦ₂).le]
    field_simp [hΦ₂.ne']
    ring
  have hs1 : Real.sqrt Φ₁ ≠ 0 := (Real.sqrt_pos.mpr hΦ₁).ne'
  have hs2 : Real.sqrt Φ₂ ≠ 0 := (Real.sqrt_pos.mpr hΦ₂).ne'
  have hden2 : Φ₁ * Real.exp (Ω * t) ^ 2 + Φ₂ ≠ 0 := by positivity
  rw [hden1, Real.sqrt_div hΦ₁.le, Real.sqrt_mul hΦ₁.le, exp_two_eq_sq]
  field_simp [hΩ, hs1, hs2, hΦ₂.ne', hden2]
  rw [Real.sq_sqrt hΦ₂.le]

private lemma contDiffAt_log_ratio {A B Ω t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hsub : A * Real.exp (Ω * t) - B ≠ 0) :
    ContDiffAt ℝ 2
      (fun s ↦ Real.log ((A * Real.exp (Ω * s) - B) / (A * Real.exp (Ω * s) + B))) t := by
  have hf : ContDiff ℝ ∞ (fun s ↦ (A * Real.exp (Ω * s) - B) / (A * Real.exp (Ω * s) + B)) :=
    ((contDiff_const.mul (contDiff_const.mul contDiff_id).exp).sub contDiff_const).div
      ((contDiff_const.mul (contDiff_const.mul contDiff_id).exp).add contDiff_const)
      (fun s ↦ by positivity)
  have hne : (A * Real.exp (Ω * t) - B) / (A * Real.exp (Ω * t) + B) ≠ 0 :=
    div_ne_zero hsub (by positivity)
  exact (Real.contDiffAt_log.mpr hne).comp t (contDiffAt_two_of_infty hf t)

private lemma hasDerivAt_scaled_log_ratio {A B Ω c t : ℝ}
    (hΩ : Ω ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0)
    (hsub : A * Real.exp (Ω * t) - B ≠ 0) (hadd : A * Real.exp (Ω * t) + B ≠ 0) :
    HasDerivAt
      (fun s ↦ c / (2 * Ω * A * B) *
        Real.log ((A * Real.exp (Ω * s) - B) / (A * Real.exp (Ω * s) + B)))
      (c * Real.exp (Ω * t) / (A ^ 2 * Real.exp (2 * Ω * t) - B ^ 2)) t := by
  have he := ((hasDerivAt_id' t).const_mul Ω).exp
  have hu : HasDerivAt (fun s ↦ A * Real.exp (Ω * s)) (A * Ω * Real.exp (Ω * t)) t :=
    (he.const_mul A).congr_deriv (by ring)
  have hdiv := (hu.sub_const B).fun_div (hu.add_const B) hadd
  have hcomp := (Real.hasDerivAt_log (div_ne_zero hsub hadd)).comp t hdiv
  refine (hcomp.const_mul (c / (2 * Ω * A * B))).congr_deriv ?_
  have hsq_ne : A ^ 2 * Real.exp (Ω * t) ^ 2 - B ^ 2 ≠ 0 := by
    rw [show A ^ 2 * Real.exp (Ω * t) ^ 2 - B ^ 2 =
      (A * Real.exp (Ω * t) - B) * (A * Real.exp (Ω * t) + B) by ring]
    exact mul_ne_zero hsub hadd
  rw [exp_two_eq_sq]
  field_simp [hΩ, hA, hB, hadd, hsub, hsq_ne]
  ring

private lemma log_ratio_neg_eq (A B Ω : ℝ) :
    (fun s ↦ Real.log ((B - A * Real.exp (Ω * s)) / (B + A * Real.exp (Ω * s)))) =
      fun s ↦ Real.log ((A * Real.exp (Ω * s) - B) / (A * Real.exp (Ω * s) + B)) := by
  funext s
  rw [← Real.log_neg_eq_log, ← neg_div, neg_sub, add_comm B]

private lemma modelA_solution_on_open {ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂)
    {θ ψ : ℝ → ℝ}
    (hden_pos : ∀ t ∈ U, 0 < Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂)
    (hθ_cd : ∀ t ∈ U, ContDiffAt ℝ 2 θ t) (hψ_cd : ∀ t ∈ U, ContDiffAt ℝ 2 ψ t)
    (hθ_d : ∀ t ∈ U, HasDerivAt θ
      (H₀ * Real.exp (modelAOmega ωBD V₀ * t) /
        (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂)) t)
    (hψ_d : ∀ t ∈ U, HasDerivAt ψ
      (c_ψ * Real.exp (modelAOmega ωBD V₀ * t) /
        (Φ₁ * Real.exp (2 * modelAOmega ωBD V₀ * t) + Φ₂)) t) :
    let Ω := modelAOmega ωBD V₀
    let α := (1 + ωBD) / (4 + 3 * ωBD)
    let a := fun t ↦ modelAPhiSol Φ₁ Φ₂ Ω t ^ α * Real.exp (θ t)
    (∀ t ∈ U, ContDiffAt ℝ 2 a t ∧ ContDiffAt ℝ 2 ψ t) ∧
    (∀ t ∈ U, 0 < a t ∧ 0 < modelAPhiSol Φ₁ Φ₂ Ω t) ∧
    (∀ t ∈ U, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) ∧
    (∀ t ∈ U, deriv ψ t = c_ψ / modelAPhiSol Φ₁ Φ₂ Ω t) ∧
    (∀ t ∈ U, modelAFullSystem ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ Ω) ψ t) := by
  intro Ω α a
  set Φ := modelAPhiSol Φ₁ Φ₂ Ω
  have hΦ_pos : ∀ t ∈ U, 0 < Φ t := fun t ht ↦ by
    dsimp only [Φ]
    rw [modelAPhiSol_eq_exp_mul]
    exact mul_pos (hden_pos t ht) (Real.exp_pos _)
  have ha_cd : ∀ t ∈ U, ContDiffAt ℝ 2 a t := fun t ht ↦ by
    have h1 := (Real.contDiffAt_rpow_const_of_ne (p := α) (hΦ_pos t ht).ne').comp t
      (contDiffAt_two_of_infty (contDiff_modelAPhiSol Φ₁ Φ₂ Ω) t)
    have h2 := (hθ_cd t ht).exp
    change ContDiffAt ℝ 2 (fun s ↦ Φ s ^ α * Real.exp (θ s)) t
    exact h1.mul h2
  have ha_pos : ∀ t ∈ U, 0 < a t := fun t ht ↦
    mul_pos (Real.rpow_pos_of_pos (hΦ_pos t ht) α) (Real.exp_pos _)
  have hψ_deriv : ∀ t ∈ U, deriv ψ t = c_ψ / Φ t := fun t ht ↦ by
    dsimp only [Φ]
    rw [(hψ_d t ht).deriv, modelAPhiSol_eq_exp_mul]
    dsimp only [Ω] at *
    have hden_sq : Φ₁ * Real.exp (modelAOmega ωBD V₀ * t) ^ 2 + Φ₂ ≠ 0 := by
      rw [← exp_two_eq_sq]
      exact (hden_pos t ht).ne'
    have he1 : Real.exp (modelAOmega ωBD V₀ * t) ≠ 0 := (Real.exp_pos _).ne'
    rw [exp_two_eq_sq, exp_neg_mul_eq_inv]
    field_simp [hden_sq, he1]
  have ha_H : ∀ t ∈ U, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t := fun t ht ↦
    hubble_pow_mul_exp (hΦ_pos t ht) (hden_pos t ht).ne' (hθ_d t ht)
  refine ⟨fun t ht ↦ ⟨ha_cd t ht, hψ_cd t ht⟩, fun t ht ↦ ⟨ha_pos t ht, hΦ_pos t ht⟩,
    ha_H, hψ_deriv, fun t ht ↦ ?_⟩
  have hmem : U ∈ 𝓝 t := hU.mem_nhds ht
  exact modelAHSol_satisfies_fieldEqs hΩ_pos.le hω43 hω32 hF₀
    (ha_cd t ht) (hψ_cd t ht) (ha_pos t ht) (hΦ_pos t ht)
    (Eventually.mono hmem ha_H) (Eventually.mono hmem hψ_deriv) hbal

/-- Global closed-form existence of `(a, ψ)` realizing the general `Φ₁ > 0, Φ₂ > 0` Model A
solution across all of `ℝ` and solving all Model A, Section 2, and Euler–Lagrange equations. -/
theorem modelA_general_solution_exists_pos {ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ₂ : 0 < Φ₂)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂) :
    ∃ (a ψ : ℝ → ℝ),
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 < a t ∧ 0 < modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t) ∧
      (∀ t, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) ∧
      (∀ t, deriv ψ t = c_ψ / modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t) ∧
      (∀ t, modelAFullSystem ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) ψ t) := by
  set Ω := modelAOmega ωBD V₀
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  set α : ℝ := (1 + ωBD) / (4 + 3 * ωBD)
  set θ : ℝ → ℝ := fun t ↦ H₀ / (Ω * Real.sqrt (Φ₁ * Φ₂)) *
    Real.arctan (Real.sqrt (Φ₁ / Φ₂) * Real.exp (Ω * t))
  set ψ : ℝ → ℝ := fun t ↦ c_ψ / (Ω * Real.sqrt (Φ₁ * Φ₂)) *
    Real.arctan (Real.sqrt (Φ₁ / Φ₂) * Real.exp (Ω * t))
  have hθ_cd : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).exp)))
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).exp)))
  have ha_cd : ContDiff ℝ ∞ (fun t ↦ modelAPhiSol Φ₁ Φ₂ Ω t ^ α * Real.exp (θ t)) := by
    refine ContDiff.mul ?_ hθ_cd.exp
    exact contDiff_iff_contDiffAt.mpr fun t ↦
      (Real.contDiffAt_rpow_const_of_ne (by
        rw [modelAPhiSol_apply]; positivity)).comp t (contDiff_modelAPhiSol Φ₁ Φ₂ Ω).contDiffAt
  obtain ⟨_, hpos, ha_H, hψ_d, heqs⟩ :=
    modelA_solution_on_open isOpen_univ hΩ_pos hω43 hω32 hF₀ hbal (θ := θ) (ψ := ψ)
      (fun t _ ↦ by positivity) (fun t _ ↦ contDiffAt_two_of_infty hθ_cd t)
      (fun t _ ↦ contDiffAt_two_of_infty hψ_cd t)
      (fun t _ ↦ hasDerivAt_arctan_antideriv (c := H₀) hΦ₁ hΦ₂ hΩ.ne' t)
      (fun t _ ↦ hasDerivAt_arctan_antideriv (c := c_ψ) hΦ₁ hΦ₂ hΩ.ne' t)
  exact ⟨_, ψ, ha_cd, hψ_cd, fun t ↦ hpos t (mem_univ t), fun t ↦ ha_H t (mem_univ t),
    fun t ↦ hψ_d t (mem_univ t), fun t ↦ heqs t (mem_univ t)⟩

/-- Closed-form existence of `(a, ψ)` realizing the general `Φ₁ > 0, Φ₂ < 0` Model A solution on
`Ioi (log(-Φ₂ / Φ₁) / (2 Ω))` via logarithmic antiderivatives, solving all Model A, Section 2,
and Euler–Lagrange equations. -/
theorem modelA_general_solution_exists_opp {ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ}
    (hΦ₁ : 0 < Φ₁) (hΦ₂ : Φ₂ < 0)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂) :
    let Ω := modelAOmega ωBD V₀
    let t_crit := Real.log (-Φ₂ / Φ₁) / (2 * Ω)
    ∃ (a ψ : ℝ → ℝ),
      (∀ t ∈ Ioi t_crit, ContDiffAt ℝ 2 a t ∧ ContDiffAt ℝ 2 ψ t) ∧
      (∀ t ∈ Ioi t_crit, 0 < a t ∧ 0 < modelAPhiSol Φ₁ Φ₂ Ω t) ∧
      (∀ t ∈ Ioi t_crit, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) ∧
      (∀ t ∈ Ioi t_crit, deriv ψ t = c_ψ / modelAPhiSol Φ₁ Φ₂ Ω t) ∧
      (∀ t ∈ Ioi t_crit, modelAFullSystem ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ Ω) ψ t) := by
  set Ω := modelAOmega ωBD V₀
  set t_crit := Real.log (-Φ₂ / Φ₁) / (2 * Ω)
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  have hden_pos : ∀ t ∈ Ioi t_crit, 0 < Φ₁ * Real.exp (2 * Ω * t) + Φ₂ := fun t ht ↦ by
    have h2 : Real.log (-Φ₂ / Φ₁) < 2 * Ω * t := by
      have := mul_lt_mul_of_pos_left (mem_Ioi.mp ht) (by positivity : 0 < 2 * Ω)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hexp : -Φ₂ / Φ₁ < Real.exp (2 * Ω * t) := by
      rw [← Real.exp_log (div_pos (neg_pos.mpr hΦ₂) hΦ₁)]
      exact Real.exp_lt_exp.mpr h2
    have hmul := mul_lt_mul_of_pos_left hexp hΦ₁
    rw [mul_div_cancel₀ _ hΦ₁.ne'] at hmul
    linarith
  set A : ℝ := Real.sqrt Φ₁
  set B : ℝ := Real.sqrt (-Φ₂)
  have hA : 0 < A := Real.sqrt_pos.mpr hΦ₁
  have hB : 0 < B := Real.sqrt_pos.mpr (neg_pos.mpr hΦ₂)
  have hratio_gt : ∀ t ∈ Ioi t_crit, B < A * Real.exp (Ω * t) := fun t ht ↦ by
    have hp := hden_pos t ht
    have hsq : B ^ 2 < (A * Real.exp (Ω * t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hΦ₁.le, Real.sq_sqrt (neg_pos.mpr hΦ₂).le, ← exp_two_eq_sq]
      linarith
    nlinarith [mul_pos hA (Real.exp_pos (Ω * t))]
  set L : ℝ → ℝ := fun t ↦ Real.log ((A * Real.exp (Ω * t) - B) / (A * Real.exp (Ω * t) + B))
  have hL_cd : ∀ t ∈ Ioi t_crit, ContDiffAt ℝ 2 L t := fun t ht ↦
    contDiffAt_log_ratio hA hB (by linarith [hratio_gt t ht])
  have hmul_d : ∀ (c : ℝ) {t : ℝ}, t ∈ Ioi t_crit →
      HasDerivAt (fun s ↦ c / (2 * Ω * A * B) * L s)
        (c * Real.exp (Ω * t) / (Φ₁ * Real.exp (2 * Ω * t) + Φ₂)) t := fun c {t} ht ↦ by
    have hsq : A ^ 2 * Real.exp (2 * Ω * t) - B ^ 2 = Φ₁ * Real.exp (2 * Ω * t) + Φ₂ := by
      rw [Real.sq_sqrt hΦ₁.le, Real.sq_sqrt (neg_pos.mpr hΦ₂).le]; ring
    have hd := hasDerivAt_scaled_log_ratio (c := c) hΩ.ne' hA.ne' hB.ne'
      (by linarith [hratio_gt t ht]) (by positivity)
    rwa [hsq] at hd
  exact ⟨_, _, modelA_solution_on_open isOpen_Ioi hΩ_pos hω43 hω32 hF₀ hbal hden_pos
    (fun t ht ↦ contDiffAt_const.mul (hL_cd t ht))
    (fun t ht ↦ contDiffAt_const.mul (hL_cd t ht))
    (fun _ ht ↦ hmul_d H₀ ht) (fun _ ht ↦ hmul_d c_ψ ht)⟩

/-- Closed-form existence of `(a, ψ)` realizing the general `Φ₁ < 0, Φ₂ > 0` Model A solution on
`Iio (log(-Φ₂ / Φ₁) / (2 Ω))` via logarithmic antiderivatives, solving all Model A, Section 2,
and Euler–Lagrange equations. -/
theorem modelA_general_solution_exists_negPos {ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ}
    (hΦ₁ : Φ₁ < 0) (hΦ₂ : 0 < Φ₂)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0)
    (hbal : F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂) :
    let Ω := modelAOmega ωBD V₀
    let t_crit := Real.log (-Φ₂ / Φ₁) / (2 * Ω)
    ∃ (a ψ : ℝ → ℝ),
      (∀ t ∈ Iio t_crit, ContDiffAt ℝ 2 a t ∧ ContDiffAt ℝ 2 ψ t) ∧
      (∀ t ∈ Iio t_crit, 0 < a t ∧ 0 < modelAPhiSol Φ₁ Φ₂ Ω t) ∧
      (∀ t ∈ Iio t_crit, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) ∧
      (∀ t ∈ Iio t_crit, deriv ψ t = c_ψ / modelAPhiSol Φ₁ Φ₂ Ω t) ∧
      (∀ t ∈ Iio t_crit, modelAFullSystem ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ Ω) ψ t) := by
  set Ω := modelAOmega ωBD V₀
  set t_crit := Real.log (-Φ₂ / Φ₁) / (2 * Ω)
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  have hden_pos : ∀ t ∈ Iio t_crit, 0 < Φ₁ * Real.exp (2 * Ω * t) + Φ₂ := fun t ht ↦ by
    have h2 : 2 * Ω * t < Real.log (-Φ₂ / Φ₁) := by
      have := mul_lt_mul_of_pos_left (mem_Iio.mp ht) (by positivity : 0 < 2 * Ω)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have hexp : Real.exp (2 * Ω * t) < -Φ₂ / Φ₁ := by
      rw [← Real.exp_log (div_pos_of_neg_of_neg (neg_lt_zero.mpr hΦ₂) hΦ₁)]
      exact Real.exp_lt_exp.mpr h2
    have hmul := mul_lt_mul_of_pos_left hexp (neg_pos.mpr hΦ₁)
    rw [show -Φ₁ * (-Φ₂ / Φ₁) = Φ₂ by
      calc -Φ₁ * (-Φ₂ / Φ₁) = Φ₁ * (Φ₂ / Φ₁) := by ring
      _ = Φ₂ := mul_div_cancel₀ Φ₂ hΦ₁.ne] at hmul
    linarith
  set A : ℝ := Real.sqrt (-Φ₁)
  set B : ℝ := Real.sqrt Φ₂
  have hA : 0 < A := Real.sqrt_pos.mpr (neg_pos.mpr hΦ₁)
  have hB : 0 < B := Real.sqrt_pos.mpr hΦ₂
  have hratio_lt : ∀ t ∈ Iio t_crit, A * Real.exp (Ω * t) < B := fun t ht ↦ by
    have hp := hden_pos t ht
    have hsq : (A * Real.exp (Ω * t)) ^ 2 < B ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (neg_pos.mpr hΦ₁).le, Real.sq_sqrt hΦ₂.le, ← exp_two_eq_sq]
      linarith
    nlinarith [mul_pos hA (Real.exp_pos (Ω * t))]
  set L : ℝ → ℝ := fun t ↦ Real.log ((B - A * Real.exp (Ω * t)) / (B + A * Real.exp (Ω * t)))
  have hL_eq : L = fun t ↦ Real.log ((A * Real.exp (Ω * t) - B) / (A * Real.exp (Ω * t) + B)) :=
    log_ratio_neg_eq A B Ω
  have hL_cd : ∀ t ∈ Iio t_crit, ContDiffAt ℝ 2 L t := fun t ht ↦ by
    rw [hL_eq]
    exact contDiffAt_log_ratio hA hB (by linarith [hratio_lt t ht])
  have hmul_d : ∀ (c : ℝ) {t : ℝ}, t ∈ Iio t_crit →
      HasDerivAt (fun s ↦ -(c / (2 * Ω * A * B)) * L s)
        (c * Real.exp (Ω * t) / (Φ₁ * Real.exp (2 * Ω * t) + Φ₂)) t := fun c {t} ht ↦ by
    have hsq : A ^ 2 * Real.exp (2 * Ω * t) - B ^ 2 = -(Φ₁ * Real.exp (2 * Ω * t) + Φ₂) := by
      rw [Real.sq_sqrt (neg_pos.mpr hΦ₁).le, Real.sq_sqrt hΦ₂.le]; ring
    have hd := hasDerivAt_scaled_log_ratio (c := -c) hΩ.ne' hA.ne' hB.ne'
      (by linarith [hratio_lt t ht]) (by positivity)
    have hfun : (fun s ↦ -(c / (2 * Ω * A * B)) * L s) = fun s ↦ -c / (2 * Ω * A * B) *
        Real.log ((A * Real.exp (Ω * s) - B) / (A * Real.exp (Ω * s) + B)) := by
      funext s
      rw [show L s = _ from congrFun hL_eq s, neg_div]
    rw [hfun]
    refine hd.congr_deriv ?_
    rw [hsq, neg_mul, neg_div_neg_eq]
  exact ⟨_, _, modelA_solution_on_open isOpen_Iio hΩ_pos hω43 hω32 hF₀ hbal hden_pos
    (fun t ht ↦ contDiffAt_const.mul (hL_cd t ht))
    (fun t ht ↦ contDiffAt_const.mul (hL_cd t ht))
    (fun _ ht ↦ hmul_d H₀ ht) (fun _ ht ↦ hmul_d c_ψ ht)⟩

/-- Non-vacuity witness showing that the kinetic balance `-3(4 + 3 ω_BD) H₀² - 8 V₀ Φ₁ Φ₂ > 0`
admits genuine global solutions on `ℝ` with nontrivial `ψ' ≠ 0` (`Φ₁, Φ₂ > 0`, `4 + 3 ω_BD < 0`,
`V₀ > 0`). -/
theorem modelA_general_solution_witness :
    ∃ (ωBD F₀ V₀ Φ₁ Φ₂ H₀ c_ψ : ℝ) (a ψ : ℝ → ℝ),
      0 < Φ₁ ∧ 0 < Φ₂ ∧ 0 < V₀ ∧ 4 + 3 * ωBD < 0 ∧ c_ψ ≠ 0 ∧
      F₀ ^ 2 * c_ψ ^ 2 = -3 * (4 + 3 * ωBD) * H₀ ^ 2 - 8 * V₀ * Φ₁ * Φ₂ ∧
      ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ ψ ∧
      (∀ t, 0 < a t ∧ 0 < modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t) ∧
      (∀ t, hubble a t = modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ t) ∧
      (∀ t, modelAConstraintEq ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) ψ t ∧
        modelAAEq ωBD a (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) t ∧
        modelAPhiEqRepaired ωBD F₀ V₀ a (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) ψ t ∧
        modelAPsiEq (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)) ψ t) := by
  obtain ⟨a, ψ, ha_cd, hψ_cd, hpos, ha_H, _, heqs⟩ :=
    modelA_general_solution_exists_pos (ωBD := -5 / 3) (F₀ := 1) (V₀ := 1)
      (Φ₁ := 1) (Φ₂ := 1) (H₀ := 2) (c_ψ := 2)
      one_pos one_pos (by norm_num) (by norm_num) (by norm_num) one_ne_zero (by norm_num)
  exact ⟨-5 / 3, 1, 1, 1, 1, 2, 2, a, ψ, one_pos, one_pos, one_pos,
    by norm_num, two_ne_zero, by norm_num, ha_cd, hψ_cd, hpos, ha_H,
    fun t ↦ ((modelAFullSystem_iff _ _ _ _ _ _ t).mp (heqs t)).1⟩

/-! ### 4. Asymptotic de Sitter Limit and General-Case Erratum (Lines 564–574) -/

/-- Asymptotic de Sitter behavior `w_eff(H(t)) → -1` as `t → +∞` for the general `Φ₁ Φ₂ ≠ 0`
Hubble function `modelAHSol` whenever `Ω > 0`, `Φ₁ ≠ 0`, and `1 + ω_BD ≠ 0`. -/
theorem tendsto_effEoS_modelAHSol_atTop {ωBD V₀ Φ₁ Φ₂ H₀ : ℝ}
    (hΩ : 0 < modelAOmega ωBD V₀) (hΦ₁ : Φ₁ ≠ 0) (hω : 1 + ωBD ≠ 0) :
    Tendsto (effEoS (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀)) atTop (𝓝 (-1)) := by
  set Ω := modelAOmega ωBD V₀
  have hω43 := four_add_three_mul_ne_zero_of_modelAOmega_pos hΩ
  set C : ℝ := (1 + ωBD) / (4 + 3 * ωBD) * Ω
  have hC : C ≠ 0 := mul_ne_zero (div_ne_zero hω hω43) hΩ.ne'
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-Ω * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΩ))
  have hexp2 : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * Ω) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (mul_pos two_pos hΩ)))
  have hexp3 : Tendsto (fun t : ℝ ↦ Real.exp (-(3 * Ω) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (mul_pos (by norm_num) hΩ)))
  have hden_lim : Tendsto (fun t : ℝ ↦ Φ₁ + Φ₂ * Real.exp (-(2 * Ω) * t)) atTop (𝓝 Φ₁) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp2)
  have hev_den_ne : ∀ᶠ t : ℝ in atTop, Φ₁ + Φ₂ * Real.exp (-(2 * Ω) * t) ≠ 0 :=
    hden_lim.eventually_ne hΦ₁
  have hexp_pos : ∀ t : ℝ, Real.exp (Ω * t) ≠ 0 := fun t ↦ (Real.exp_pos _).ne'
  have hexp2_eq : ∀ t : ℝ, Real.exp (-(2 * Ω) * t) = (Real.exp (Ω * t) ^ 2)⁻¹ := fun t ↦ by
    rw [show -(2 * Ω) * t = -(2 * Ω * t) by ring, Real.exp_neg, exp_two_eq_sq]
  have hexp3_eq : ∀ t : ℝ, Real.exp (-(3 * Ω) * t) = (Real.exp (Ω * t) ^ 3)⁻¹ := fun t ↦ by
    rw [show -(3 * Ω) * t = -(3 * Ω * t) by ring, Real.exp_neg, exp_three_eq_cube]
  have hev_full_ne : ∀ᶠ t : ℝ in atTop, Φ₁ * Real.exp (2 * Ω * t) + Φ₂ ≠ 0 := by
    filter_upwards [hev_den_ne] with t ht h0
    apply ht
    rw [exp_two_eq_sq] at h0
    rw [hexp2_eq]
    field_simp [hexp_pos t]
    rw [h0, mul_zero]
  have hH_ev : (fun t ↦ (C * (Φ₁ - Φ₂ * Real.exp (-(2 * Ω) * t)) +
      H₀ * Real.exp (-Ω * t)) / (Φ₁ + Φ₂ * Real.exp (-(2 * Ω) * t))) =ᶠ[atTop]
      modelAHSol ωBD V₀ Φ₁ Φ₂ H₀ := by
    filter_upwards [hev_den_ne, hev_full_ne] with t hden2 ht
    rw [modelAHSol_apply]
    change _ = (C * (Φ₁ * Real.exp (2 * Ω * t) - Φ₂) + H₀ * Real.exp (Ω * t)) /
      (Φ₁ * Real.exp (2 * Ω * t) + Φ₂)
    rw [hexp2_eq] at hden2 ⊢
    rw [exp_two_eq_sq] at ht ⊢
    rw [exp_neg_mul_eq_inv]
    field_simp [hden2, ht, hexp_pos t]
  have hH_num : Tendsto (fun t : ℝ ↦ C * (Φ₁ - Φ₂ * Real.exp (-(2 * Ω) * t)) +
      H₀ * Real.exp (-Ω * t)) atTop (𝓝 (C * Φ₁)) := by
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul hexp2))).add (tendsto_const_nhds.mul hexp1)
  have hH_lim : Tendsto (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀) atTop (𝓝 C) := by
    have hq := hH_num.div hden_lim hΦ₁
    rw [mul_div_cancel_right₀ C hΦ₁] at hq
    exact hq.congr' hH_ev
  have hH'_ev : (fun t : ℝ ↦ (4 * Ω * C * Φ₁ * Φ₂ * Real.exp (-(2 * Ω) * t) -
      Ω * H₀ * Φ₁ * Real.exp (-Ω * t) + Ω * H₀ * Φ₂ * Real.exp (-(3 * Ω) * t)) /
      (Φ₁ + Φ₂ * Real.exp (-(2 * Ω) * t)) ^ 2) =ᶠ[atTop]
      deriv (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀) := by
    filter_upwards [hev_den_ne, hev_full_ne] with t hden2 ht
    rw [deriv_modelAHSol ht]
    change _ = (4 * Ω * C * Φ₁ * Φ₂ * Real.exp (2 * Ω * t) -
        Ω * H₀ * Φ₁ * Real.exp (3 * Ω * t) + Ω * H₀ * Φ₂ * Real.exp (Ω * t)) /
      (Φ₁ * Real.exp (2 * Ω * t) + Φ₂) ^ 2
    rw [hexp2_eq] at hden2 ⊢
    rw [exp_two_eq_sq] at ht ⊢
    rw [exp_three_eq_cube, exp_neg_mul_eq_inv, hexp3_eq]
    field_simp [hden2, ht, hexp_pos t]
  have hH'_num : Tendsto (fun t : ℝ ↦ 4 * Ω * C * Φ₁ * Φ₂ * Real.exp (-(2 * Ω) * t) -
      Ω * H₀ * Φ₁ * Real.exp (-Ω * t) + Ω * H₀ * Φ₂ * Real.exp (-(3 * Ω) * t))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hexp2).sub
      (tendsto_const_nhds.mul hexp1)).add (tendsto_const_nhds.mul hexp3)
  have hH'_lim : Tendsto (deriv (modelAHSol ωBD V₀ Φ₁ Φ₂ H₀)) atTop (𝓝 0) := by
    have hq := hH'_num.div (hden_lim.pow 2) (pow_ne_zero 2 hΦ₁)
    rw [zero_div] at hq
    exact hq.congr' hH'_ev
  exact tendsto_effEoS_of_tendsto hC hH_lim hH'_lim

/-- Counterexample refuting the literal general-case Hubble formula `(564)` (missing
`(1 + ω_BD)(Φ₁ exp(2Ωt) - Φ₂)` and using `1 + V₀`), showing it fails the reduced Hubble ODE at
`t = 0`. -/
theorem erratum_modelA_generalH_literal_false :
    let ωBD : ℝ := 3 / 10
    let V₀ : ℝ := 8
    let Φ₁ : ℝ := 1
    let Φ₂ : ℝ := 1
    let H₀ : ℝ := 0
    let Ω_lit := Real.sqrt ((1 + V₀) * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    let H_lit := fun t ↦
      Real.sqrt (1 + V₀) / Real.sqrt ((3 + 2 * ωBD) * (4 + 3 * ωBD)) *
        (1 / (Φ₁ * Real.exp (2 * Ω_lit * t) + Φ₂)) +
      H₀ / (Φ₁ * Real.exp (2 * Ω_lit * t) + Φ₂) * Real.exp (Ω_lit * t)
    let Φ := modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀)
    deriv H_lit 0 ≠
      2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) - (deriv Φ 0 / Φ 0) * H_lit 0 := by
  intro ωBD V₀ Φ₁ Φ₂ H₀ Ω_lit H_lit Φ
  have hΩ_lit : Ω_lit = 7 / 2 := by
    change Real.sqrt ((1 + (8 : ℝ)) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10))) = 7 / 2
    rw [show (1 + (8 : ℝ)) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10)) = (7 / 2 : ℝ) ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hpref : Real.sqrt (1 + V₀) / Real.sqrt ((3 + 2 * ωBD) * (4 + 3 * ωBD)) = 5 / 7 := by
    change Real.sqrt (1 + (8 : ℝ)) / Real.sqrt ((3 + 2 * (3 / 10)) * (4 + 3 * (3 / 10))) = 5 / 7
    rw [show (1 + (8 : ℝ)) = (3 : ℝ) ^ 2 by norm_num,
      show (3 + 2 * (3 / 10 : ℝ)) * (4 + 3 * (3 / 10)) = (21 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hfun : H_lit = fun t ↦ (5 / 7 : ℝ) * (Real.exp (7 * t) + 1)⁻¹ := by
    funext t
    simp only [H_lit, hpref, hΩ_lit, Φ₁, Φ₂, H₀, zero_div, zero_mul, add_zero, one_mul, one_div]
    ring_nf
  have hd : HasDerivAt (fun t ↦ (5 / 7 : ℝ) * (Real.exp (7 * t) + 1)⁻¹) (-5 / 4) 0 := by
    have hden : HasDerivAt (fun t : ℝ ↦ Real.exp (7 * t) + 1) 7 0 := by
      have he := ((hasDerivAt_id' (0 : ℝ)).const_mul 7).exp
      refine (he.add_const 1).congr_deriv ?_
      simp
    have hinv := (hden.inv (by norm_num)).const_mul (5 / 7 : ℝ)
    refine hinv.congr_deriv ?_
    norm_num
  dsimp only [Φ]
  rw [hfun, hd.deriv, deriv_modelAPhiSol, modelAPhiSol_apply]
  norm_num [ωBD, V₀, Φ₁, Φ₂]

end Papers.arxiv_2206_03302

end
