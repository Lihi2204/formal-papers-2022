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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Model A: Special-Case Closed-Form Solutions and de Sitter Asymptotics

Formalizes the special-case (`Φ₁ Φ₂ = 0`) closed-form solutions, reduced ODE verification,
exact `H₀ = 0` de Sitter branch, asymptotic de Sitter limits (`w_eff → -1`), and literal formula
erratum in Section 4.1 (`\label{sec4}`, lines 523–560) of `arXiv:2206.03302v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2206_03302.modelAOmega`: Frequency parameter
  `Ω = sqrt(2 V₀ (4 + 3 ω_BD) / (3 + 2 ω_BD))`.
* `Papers.arxiv_2206_03302.modelAPhiSol`: General scalar solution
  `Φ(t) = Φ₁ exp(Ω t) + Φ₂ exp(-Ω t)`, proved to satisfy `\label{sc.01aa}` in
  `modelAPhiSol_satisfies_phiDD`.
* `Papers.arxiv_2206_03302.modelAHPlus`, `Papers.arxiv_2206_03302.modelAAPlus`,
  `Papers.arxiv_2206_03302.modelAHMinus`, `Papers.arxiv_2206_03302.modelAAMinus`:
  Repaired special-case (`Φ₁ Φ₂ = 0`) Hubble functions and scale factors.
* `Papers.arxiv_2206_03302.modelAHPlus_satisfies_reducedODE_and_I0`,
  `Papers.arxiv_2206_03302.modelAHMinus_satisfies_reducedODE_and_I0`: Verification of
  `\label{sc.01bb}` and `Ī₀`.
* `Papers.arxiv_2206_03302.modelADeSitterPlus_satisfies_fieldEqs`: Full Model A, Section 2,
  and Euler–Lagrange verification for the `H₀ = 0` de Sitter branch.
* `Papers.arxiv_2206_03302.effEoS_modelAH_deSitter`,
  `Papers.arxiv_2206_03302.tendsto_effEoS_modelAHPlus_atTop`,
  `Papers.arxiv_2206_03302.tendsto_effEoS_modelAHMinus_atBot`: Exact and asymptotic de Sitter
  limits (`w_eff → -1`).
* `Papers.arxiv_2206_03302.erratum_modelA_specialSol_literal_false`: Refutation of the
  literal special-case formulas (lines 534, 540).

## Source correspondence

* `main.tex`, Section 4.1 (lines 523–560).

## Formalization Notes

* Lines 526, 534, 540: `(1 + V₀)` should be `2 V₀`; `ln a` omits `H₀` and mixes signs/radicals
  relative to `H(t)` (`erratum_modelA_specialSol_literal_false`).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_03302

open Filter
open scoped ContDiff Topology

/-! ### 1. Frequency Parameter and Exponential `Φ` Solution -/

/-- Repaired frequency parameter `Ω = sqrt(2 V₀ (4 + 3 ω_BD) / (3 + 2 ω_BD))`. -/
def modelAOmega (ωBD V₀ : ℝ) : ℝ :=
  Real.sqrt (2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))

lemma modelAOmega_def (ωBD V₀ : ℝ) :
    modelAOmega ωBD V₀ = Real.sqrt (2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) := by
  rfl

lemma modelAOmega_sq_of_nonneg {ωBD V₀ : ℝ}
    (h : 0 ≤ 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) :
    modelAOmega ωBD V₀ ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) := by
  rw [modelAOmega_def]
  exact Real.sq_sqrt h

lemma modelAOmega_pos_of_pos {ωBD V₀ : ℝ}
    (h : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) :
    0 < modelAOmega ωBD V₀ := by
  rw [modelAOmega_def]
  exact Real.sqrt_pos.mpr h

lemma four_add_three_mul_ne_zero_of_modelAOmega_pos {ωBD V₀ : ℝ}
    (hΩ : 0 < modelAOmega ωBD V₀) : 4 + 3 * ωBD ≠ 0 := by
  intro h0
  have hz : modelAOmega ωBD V₀ = 0 := by
    rw [modelAOmega_def, h0]
    simp
  exact hΩ.ne' hz

/-- Closed-form exponential solution `Φ(t) = Φ₁ exp(Ω t) + Φ₂ exp(-Ω t)`. -/
def modelAPhiSol (Φ₁ Φ₂ Ω t : ℝ) : ℝ :=
  Φ₁ * Real.exp (Ω * t) + Φ₂ * Real.exp (-Ω * t)

@[simp]
lemma modelAPhiSol_apply (Φ₁ Φ₂ Ω t : ℝ) :
    modelAPhiSol Φ₁ Φ₂ Ω t = Φ₁ * Real.exp (Ω * t) + Φ₂ * Real.exp (-Ω * t) := by
  rfl

lemma contDiff_modelAPhiSol (Φ₁ Φ₂ Ω : ℝ) :
    ContDiff ℝ ∞ (modelAPhiSol Φ₁ Φ₂ Ω) := by
  have hfun : modelAPhiSol Φ₁ Φ₂ Ω =
      fun s ↦ Φ₁ * Real.exp (Ω * s) + Φ₂ * Real.exp (-Ω * s) :=
    funext (modelAPhiSol_apply Φ₁ Φ₂ Ω)
  rw [hfun]
  exact (contDiff_const.mul (contDiff_const.mul contDiff_id).exp).add
    (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)

lemma deriv_modelAPhiSol (Φ₁ Φ₂ Ω t : ℝ) :
    deriv (modelAPhiSol Φ₁ Φ₂ Ω) t =
      Ω * (Φ₁ * Real.exp (Ω * t) - Φ₂ * Real.exp (-Ω * t)) := by
  have hfun : modelAPhiSol Φ₁ Φ₂ Ω =
      fun s ↦ Φ₁ * Real.exp (Ω * s) + Φ₂ * Real.exp (-Ω * s) :=
    funext (modelAPhiSol_apply Φ₁ Φ₂ Ω)
  rw [hfun]
  have hd1 := (((hasDerivAt_id' t).const_mul Ω).exp).const_mul Φ₁
  have hd2 := (((hasDerivAt_id' t).const_mul (-Ω)).exp).const_mul Φ₂
  refine ((hd1.add hd2).congr_deriv ?_).deriv
  ring

lemma deriv_deriv_modelAPhiSol (Φ₁ Φ₂ Ω t : ℝ) :
    deriv (deriv (modelAPhiSol Φ₁ Φ₂ Ω)) t = Ω ^ 2 * modelAPhiSol Φ₁ Φ₂ Ω t := by
  rw [funext (deriv_modelAPhiSol Φ₁ Φ₂ Ω)]
  have hd1 := (((hasDerivAt_id' t).const_mul Ω).exp).const_mul Φ₁
  have hd2 := (((hasDerivAt_id' t).const_mul (-Ω)).exp).const_mul Φ₂
  have hd := (hd1.sub hd2).const_mul Ω
  refine (hd.congr_deriv ?_).deriv
  rw [modelAPhiSol_apply]
  ring

/-- `modelAPhiSol` satisfies the repaired reduced `Φ''` equation. -/
theorem modelAPhiSol_satisfies_phiDD {ωBD V₀ : ℝ} (Φ₁ Φ₂ t : ℝ)
    (hnonneg : 0 ≤ 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) :
    deriv (deriv (modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀))) t =
      2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) *
        modelAPhiSol Φ₁ Φ₂ (modelAOmega ωBD V₀) t := by
  rw [deriv_deriv_modelAPhiSol, modelAOmega_sq_of_nonneg hnonneg]

/-! ### 2. Special-Case (`Φ₁ Φ₂ = 0`) Hubble and Scale Factor Solutions -/

/-- Repaired special-case Hubble function (`Φ₂ = 0` branch):
`H₊(t) = ((1 + ω_BD)/(4 + 3 ω_BD)) Ω + H₀ exp(-Ω t)`. -/
def modelAHPlus (ωBD V₀ H₀ t : ℝ) : ℝ :=
  (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ +
    H₀ * Real.exp (-modelAOmega ωBD V₀ * t)

@[simp]
lemma modelAHPlus_apply (ωBD V₀ H₀ t : ℝ) :
    modelAHPlus ωBD V₀ H₀ t =
      (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ +
        H₀ * Real.exp (-modelAOmega ωBD V₀ * t) := by
  rfl

/-- Repaired special-case scale factor (`Φ₂ = 0` branch):
`a₊(t) = a₀ exp(((1 + ω_BD)/(4 + 3 ω_BD)) Ω t - (H₀ / Ω) exp(-Ω t))`. -/
def modelAAPlus (ωBD V₀ a₀ H₀ t : ℝ) : ℝ :=
  a₀ * Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * t -
    H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * t))

@[simp]
lemma modelAAPlus_apply (ωBD V₀ a₀ H₀ t : ℝ) :
    modelAAPlus ωBD V₀ a₀ H₀ t =
      a₀ * Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * t -
        H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * t)) := by
  rfl

lemma contDiff_modelAAPlus (ωBD V₀ a₀ H₀ : ℝ) :
    ContDiff ℝ ∞ (modelAAPlus ωBD V₀ a₀ H₀) := by
  have hfun : modelAAPlus ωBD V₀ a₀ H₀ =
      fun s ↦ a₀ * Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * s -
        H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * s)) :=
    funext (modelAAPlus_apply ωBD V₀ a₀ H₀)
  rw [hfun]
  exact contDiff_const.mul
    (((contDiff_const.mul contDiff_id).sub
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).exp)

/-- Repaired special-case Hubble function (`Φ₁ = 0` branch):
`H₋(t) = -((1 + ω_BD)/(4 + 3 ω_BD)) Ω + H₀ exp(Ω t)`. -/
def modelAHMinus (ωBD V₀ H₀ t : ℝ) : ℝ :=
  -((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) +
    H₀ * Real.exp (modelAOmega ωBD V₀ * t)

@[simp]
lemma modelAHMinus_apply (ωBD V₀ H₀ t : ℝ) :
    modelAHMinus ωBD V₀ H₀ t =
      -((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) +
        H₀ * Real.exp (modelAOmega ωBD V₀ * t) := by
  rfl

/-- Repaired special-case scale factor (`Φ₁ = 0` branch):
`a₋(t) = a₀ exp(-((1 + ω_BD)/(4 + 3 ω_BD)) Ω t + (H₀ / Ω) exp(Ω t))`. -/
def modelAAMinus (ωBD V₀ a₀ H₀ t : ℝ) : ℝ :=
  a₀ * Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * t +
    H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * t))

@[simp]
lemma modelAAMinus_apply (ωBD V₀ a₀ H₀ t : ℝ) :
    modelAAMinus ωBD V₀ a₀ H₀ t =
      a₀ * Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * t +
        H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * t)) := by
  rfl

lemma contDiff_modelAAMinus (ωBD V₀ a₀ H₀ : ℝ) :
    ContDiff ℝ ∞ (modelAAMinus ωBD V₀ a₀ H₀) := by
  have hfun : modelAAMinus ωBD V₀ a₀ H₀ =
      fun s ↦ a₀ * Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * s +
        H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * s)) :=
    funext (modelAAMinus_apply ωBD V₀ a₀ H₀)
  rw [hfun]
  exact contDiff_const.mul
    (((contDiff_const.mul contDiff_id).add
      (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)).exp)

lemma deriv_modelAHPlus (ωBD V₀ H₀ t : ℝ) :
    deriv (modelAHPlus ωBD V₀ H₀) t =
      -(modelAOmega ωBD V₀ * H₀ * Real.exp (-modelAOmega ωBD V₀ * t)) := by
  have hfun : modelAHPlus ωBD V₀ H₀ =
      fun s ↦ (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ +
        H₀ * Real.exp (-modelAOmega ωBD V₀ * s) :=
    funext (modelAHPlus_apply ωBD V₀ H₀)
  rw [hfun]
  have hd := ((((hasDerivAt_id' t).const_mul (-modelAOmega ωBD V₀)).exp).const_mul H₀).const_add
    ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀)
  refine (hd.congr_deriv ?_).deriv
  ring

lemma deriv_modelAHMinus (ωBD V₀ H₀ t : ℝ) :
    deriv (modelAHMinus ωBD V₀ H₀) t =
      modelAOmega ωBD V₀ * H₀ * Real.exp (modelAOmega ωBD V₀ * t) := by
  have hfun : modelAHMinus ωBD V₀ H₀ =
      fun s ↦ -((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) +
        H₀ * Real.exp (modelAOmega ωBD V₀ * s) :=
    funext (modelAHMinus_apply ωBD V₀ H₀)
  rw [hfun]
  have hd := ((((hasDerivAt_id' t).const_mul (modelAOmega ωBD V₀)).exp).const_mul H₀).const_add
    (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀))
  refine (hd.congr_deriv ?_).deriv
  ring

/-- `modelAAPlus` realizes Hubble function `modelAHPlus` when `a₀ ≠ 0` and `Ω ≠ 0`. -/
theorem hubble_modelAAPlus {ωBD V₀ a₀ H₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (hΩ : modelAOmega ωBD V₀ ≠ 0) (t : ℝ) :
    hubble (modelAAPlus ωBD V₀ a₀ H₀) t = modelAHPlus ωBD V₀ H₀ t := by
  have hfun : modelAAPlus ωBD V₀ a₀ H₀ =
      fun s ↦ a₀ * Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * s -
        H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * s)) :=
    funext (modelAAPlus_apply ωBD V₀ a₀ H₀)
  have hd_arg : HasDerivAt
      (fun s ↦ (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * s -
        H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * s))
      (modelAHPlus ωBD V₀ H₀ t) t := by
    have h1 := (hasDerivAt_id' t).const_mul
      ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀)
    have h2 := (((hasDerivAt_id' t).const_mul (-modelAOmega ωBD V₀)).exp).const_mul
      (H₀ / modelAOmega ωBD V₀)
    refine (h1.sub h2).congr_deriv ?_
    rw [modelAHPlus_apply]
    field_simp [hΩ]
    ring
  have hd : HasDerivAt (modelAAPlus ωBD V₀ a₀ H₀)
      (a₀ * (Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * t -
        H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * t)) *
        modelAHPlus ωBD V₀ H₀ t)) t := by
    rw [hfun]
    exact (hd_arg.exp).const_mul a₀
  rw [hubble_apply, hd.deriv, modelAAPlus_apply]
  have hexp : Real.exp ((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀ * t -
      H₀ / modelAOmega ωBD V₀ * Real.exp (-modelAOmega ωBD V₀ * t)) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp [ha₀, hexp]

/-- `modelAAMinus` realizes Hubble function `modelAHMinus` when `a₀ ≠ 0` and `Ω ≠ 0`. -/
theorem hubble_modelAAMinus {ωBD V₀ a₀ H₀ : ℝ} (ha₀ : a₀ ≠ 0)
    (hΩ : modelAOmega ωBD V₀ ≠ 0) (t : ℝ) :
    hubble (modelAAMinus ωBD V₀ a₀ H₀) t = modelAHMinus ωBD V₀ H₀ t := by
  have hfun : modelAAMinus ωBD V₀ a₀ H₀ =
      fun s ↦ a₀ * Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * s +
        H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * s)) :=
    funext (modelAAMinus_apply ωBD V₀ a₀ H₀)
  have hd_arg : HasDerivAt
      (fun s ↦ -((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * s +
        H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * s))
      (modelAHMinus ωBD V₀ H₀ t) t := by
    have h1 := (hasDerivAt_id' t).const_mul
      (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀))
    have h2 := (((hasDerivAt_id' t).const_mul (modelAOmega ωBD V₀)).exp).const_mul
      (H₀ / modelAOmega ωBD V₀)
    refine (h1.add h2).congr_deriv ?_
    rw [modelAHMinus_apply]
    field_simp [hΩ]
  have hd : HasDerivAt (modelAAMinus ωBD V₀ a₀ H₀)
      (a₀ * (Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * t +
        H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * t)) *
        modelAHMinus ωBD V₀ H₀ t)) t := by
    rw [hfun]
    exact (hd_arg.exp).const_mul a₀
  rw [hubble_apply, hd.deriv, modelAAMinus_apply]
  have hexp : Real.exp (-((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀) * t +
      H₀ / modelAOmega ωBD V₀ * Real.exp (modelAOmega ωBD V₀ * t)) ≠ 0 :=
    (Real.exp_pos _).ne'
  field_simp [ha₀, hexp]

/-- The `Φ₂ = 0` special-case solution `(modelAAPlus, modelAPhiSol Φ₁ 0 Ω)` satisfies the
repaired reduced Hubble ODE and conservation law `Ī₀ = H₀ Φ₁`. -/
theorem modelAHPlus_satisfies_reducedODE_and_I0 {ωBD V₀ Φ₁ a₀ H₀ : ℝ}
    (hΦ₁ : Φ₁ ≠ 0) (ha₀ : a₀ ≠ 0)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (t : ℝ) :
    let Ω := modelAOmega ωBD V₀
    let Φ := modelAPhiSol Φ₁ 0 Ω
    let a := modelAAPlus ωBD V₀ a₀ H₀
    deriv (modelAHPlus ωBD V₀ H₀) t =
        2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) - (deriv Φ t / Φ t) * modelAHPlus ωBD V₀ H₀ t ∧
      modelAConservedI0 ωBD a Φ t = H₀ * Φ₁ := by
  intro Ω Φ a
  dsimp only [Φ, a]
  have hΩ_ne : Ω ≠ 0 := (modelAOmega_pos_of_pos hΩ_pos).ne'
  have hΩ_sq : Ω ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) :=
    modelAOmega_sq_of_nonneg hΩ_pos.le
  have hexp1 : Real.exp (Ω * t) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (Ω * t) * Real.exp (-Ω * t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine ⟨?_, ?_⟩
  · rw [deriv_modelAHPlus, deriv_modelAPhiSol, modelAPhiSol_apply, modelAHPlus_apply]
    simp only [zero_mul, sub_zero, add_zero]
    rw [show 2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) = ((1 + ωBD) / (4 + 3 * ωBD)) * Ω ^ 2 by
      rw [hΩ_sq, show (1 + ωBD) / (4 + 3 * ωBD) * (2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) =
          (2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD))) * ((4 + 3 * ωBD) / (4 + 3 * ωBD)) by ring,
        div_self hω43, mul_one]]
    field_simp [hΦ₁, hexp1]
    dsimp only [Ω]
    ring
  · rw [modelAConservedI0_apply, hubble_modelAAPlus ha₀ hΩ_ne t, modelAHPlus_apply,
      deriv_modelAPhiSol, modelAPhiSol_apply]
    simp only [zero_mul, sub_zero, add_zero]
    change ((1 + ωBD) / (4 + 3 * ωBD) * Ω + H₀ * Real.exp (-Ω * t)) * (Φ₁ * Real.exp (Ω * t)) -
      (1 + ωBD) / (4 + 3 * ωBD) * (Ω * (Φ₁ * Real.exp (Ω * t))) = H₀ * Φ₁
    linear_combination H₀ * Φ₁ * hmul

/-- The `Φ₁ = 0` special-case solution `(modelAAMinus, modelAPhiSol 0 Φ₂ Ω)` satisfies the
repaired reduced Hubble ODE and conservation law `Ī₀ = H₀ Φ₂`. -/
theorem modelAHMinus_satisfies_reducedODE_and_I0 {ωBD V₀ Φ₂ a₀ H₀ : ℝ}
    (hΦ₂ : Φ₂ ≠ 0) (ha₀ : a₀ ≠ 0)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (t : ℝ) :
    let Ω := modelAOmega ωBD V₀
    let Φ := modelAPhiSol 0 Φ₂ Ω
    let a := modelAAMinus ωBD V₀ a₀ H₀
    deriv (modelAHMinus ωBD V₀ H₀) t =
        2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) - (deriv Φ t / Φ t) * modelAHMinus ωBD V₀ H₀ t ∧
      modelAConservedI0 ωBD a Φ t = H₀ * Φ₂ := by
  intro Ω Φ a
  dsimp only [Φ, a]
  have hΩ_ne : Ω ≠ 0 := (modelAOmega_pos_of_pos hΩ_pos).ne'
  have hΩ_sq : Ω ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) :=
    modelAOmega_sq_of_nonneg hΩ_pos.le
  have hexp2 : Real.exp (-Ω * t) ≠ 0 := (Real.exp_pos _).ne'
  have hmul : Real.exp (Ω * t) * Real.exp (-Ω * t) = 1 := by
    rw [← Real.exp_add]
    simp
  refine ⟨?_, ?_⟩
  · rw [deriv_modelAHMinus, deriv_modelAPhiSol, modelAPhiSol_apply, modelAHMinus_apply]
    simp only [zero_mul, zero_add, zero_sub]
    rw [show 2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) = ((1 + ωBD) / (4 + 3 * ωBD)) * Ω ^ 2 by
      rw [hΩ_sq, show (1 + ωBD) / (4 + 3 * ωBD) * (2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD)) =
          (2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD))) * ((4 + 3 * ωBD) / (4 + 3 * ωBD)) by ring,
        div_self hω43, mul_one]]
    field_simp [hΦ₂, hexp2]
    dsimp only [Ω]
    ring
  · rw [modelAConservedI0_apply, hubble_modelAAMinus ha₀ hΩ_ne t, modelAHMinus_apply,
      deriv_modelAPhiSol, modelAPhiSol_apply]
    simp only [zero_mul, zero_add, zero_sub]
    change (-((1 + ωBD) / (4 + 3 * ωBD) * Ω) + H₀ * Real.exp (Ω * t)) *
        (Φ₂ * Real.exp (-Ω * t)) -
      (1 + ωBD) / (4 + 3 * ωBD) * (Ω * -(Φ₂ * Real.exp (-Ω * t))) = H₀ * Φ₂
    linear_combination H₀ * Φ₂ * hmul

/-- The `H₀ = 0`, `ψ = 0` de Sitter branch `(modelAAPlus ωBD V₀ a₀ 0, modelAPhiSol Φ₁ 0 Ω, 0)`
solves all four Model A field equations, all four Section 2 field equations, and the vector
Euler–Lagrange equation for `jordanPowerLagrangian`. -/
theorem modelADeSitterPlus_satisfies_fieldEqs {ωBD F₀ V₀ Φ₁ a₀ : ℝ}
    (hΦ₁ : 0 < Φ₁) (ha₀ : 0 < a₀)
    (hΩ_pos : 0 < 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    (hω43 : 4 + 3 * ωBD ≠ 0) (hω32 : 3 + 2 * ωBD ≠ 0) (hF₀ : F₀ ≠ 0) (t : ℝ) :
    let Ω := modelAOmega ωBD V₀
    let a := modelAAPlus ωBD V₀ a₀ 0
    let Φ := modelAPhiSol Φ₁ 0 Ω
    let ψ := fun _ : ℝ ↦ (0 : ℝ)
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
  intro Ω a Φ ψ φ F V
  have hΩ : 0 < Ω := modelAOmega_pos_of_pos hΩ_pos
  have hΩ_sq : Ω ^ 2 = 2 * V₀ * (4 + 3 * ωBD) / (3 + 2 * ωBD) :=
    modelAOmega_sq_of_nonneg hΩ_pos.le
  have ha_cd : ContDiffAt ℝ 2 a t := ((contDiff_modelAAPlus ωBD V₀ a₀ 0).of_le (by simp)).contDiffAt
  have hΦ_cd : ContDiffAt ℝ 2 Φ t := ((contDiff_modelAPhiSol Φ₁ 0 Ω).of_le (by simp)).contDiffAt
  have hψ_cd : ContDiffAt ℝ 2 ψ t := contDiffAt_const
  have ha_pos : 0 < a t := mul_pos ha₀ (Real.exp_pos _)
  have hΦ_pos : 0 < Φ t := by
    dsimp only [Φ]
    rw [modelAPhiSol_apply]
    simpa using mul_pos hΦ₁ (Real.exp_pos _)
  have ha1 : DifferentiableAt ℝ a t := ha_cd.differentiableAt (by decide)
  have ha2 : DifferentiableAt ℝ (deriv a) t := ha_cd.differentiableAt_deriv_two
  have hH_ev : hubble a = fun _ ↦ (1 + ωBD) / (4 + 3 * ωBD) * Ω := by
    funext s
    rw [hubble_modelAAPlus ha₀.ne' hΩ.ne' s, modelAHPlus_apply, zero_mul, add_zero]
  have hH_t : deriv a t / a t = (1 + ωBD) / (4 + 3 * ωBD) * Ω := by
    simpa [hubble_apply] using congrFun hH_ev t
  have hH'_t : deriv (hubble a) t = 0 := by
    rw [hH_ev, deriv_const']
  have had_eq : deriv a t = (1 + ωBD) / (4 + 3 * ωBD) * Ω * a t := by
    have := congrArg (· * a t) hH_t
    simpa [div_mul_cancel₀ _ ha_pos.ne'] using this
  have hadd_eq : deriv (deriv a) t = ((1 + ωBD) / (4 + 3 * ωBD) * Ω) ^ 2 * a t := by
    have hdH := (hasDerivAt_hubble ha1 ha2 ha_pos.ne').deriv
    rw [hH'_t] at hdH
    have hnum : deriv (deriv a) t * a t - deriv a t ^ 2 = 0 := by
      have h1 := congrArg (· * a t ^ 2) hdH.symm
      simpa [div_mul_cancel₀ _ (pow_ne_zero 2 ha_pos.ne')] using h1
    rw [had_eq] at hnum
    have h2 : a t * (deriv (deriv a) t - ((1 + ωBD) / (4 + 3 * ωBD) * Ω) ^ 2 * a t) = 0 := by
      linear_combination hnum
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ha_pos.ne')
  have hΦd_eq : deriv Φ t = Ω * Φ t := by
    dsimp only [Φ]
    rw [deriv_modelAPhiSol, modelAPhiSol_apply]
    ring
  have hΦdd_eq : deriv (deriv Φ) t = Ω ^ 2 * Φ t := by
    dsimp only [Φ]
    exact deriv_deriv_modelAPhiSol Φ₁ 0 Ω t
  have hmod : modelAConstraintEq ωBD F₀ V₀ a Φ ψ t ∧ modelAAEq ωBD a Φ t ∧
      modelAPhiEqRepaired ωBD F₀ V₀ a Φ ψ t ∧ modelAPsiEq Φ ψ t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [modelAConstraintEq_def, hH_t, hΦd_eq]
      simp only [ψ, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      field_simp [hΦ_pos.ne', hω43]
      rw [hΩ_sq]
      field_simp [hω32]
      ring
    · rw [modelAAEq_def, had_eq, hadd_eq, hΦd_eq, hΦdd_eq]
      field_simp [ha_pos.ne', hω43]
      ring
    · rw [modelAPhiEqRepaired_def, had_eq, hadd_eq, hΦd_eq, hΦdd_eq]
      simp only [ψ, deriv_const', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_sub]
      rw [show ((1 + ωBD) / (4 + 3 * ωBD) * Ω * a t) ^ 2 =
          ((1 + ωBD) / (4 + 3 * ωBD)) ^ 2 * Ω ^ 2 * a t ^ 2 by ring,
        show ((1 + ωBD) / (4 + 3 * ωBD) * Ω) ^ 2 =
          ((1 + ωBD) / (4 + 3 * ωBD)) ^ 2 * Ω ^ 2 by ring,
        show (Ω * Φ t) ^ 2 = Ω ^ 2 * Φ t ^ 2 by ring,
        hΩ_sq]
      field_simp [hΦ_pos.ne', hω43, hω32]
      ring
    · rw [modelAPsiEq_def]
      simp [ψ, deriv_const']
  have horig := (modelA_fieldEqs_iff_original ωBD F₀ V₀ ha_cd hΦ_cd ha_pos hΦ_pos hF₀).mp hmod
  refine ⟨hmod, horig, ?_⟩
  have hφ_cd : ContDiffAt ℝ 2 φ t := hΦ_cd.div (ha_cd.pow 3) (pow_ne_zero 3 ha_pos.ne')
  exact modelA_eulerLagrange_of_fieldEqs hF₀ ha_cd hφ_cd hψ_cd ha_pos
    (div_pos hΦ_pos (pow_pos ha_pos 3)) horig.2.1 horig.2.2.1 horig.2.2.2

/-! ### 3. Effective Equation of State and de Sitter Limits -/

lemma tendsto_effEoS_of_tendsto {H : ℝ → ℝ} {F : Filter ℝ} {C : ℝ}
    (hC : C ≠ 0) (hH : Tendsto H F (𝓝 C)) (hH' : Tendsto (deriv H) F (𝓝 0)) :
    Tendsto (effEoS H) F (𝓝 (-1)) := by
  have hfun : effEoS H = fun t ↦ -1 - (2 / 3 : ℝ) * (deriv H t / H t ^ 2) :=
    funext (effEoS_apply H)
  rw [hfun]
  have hlim : Tendsto (fun t ↦ -1 - (2 / 3 : ℝ) * (deriv H t / H t ^ 2)) F
      (𝓝 (-1 - (2 / 3 : ℝ) * (0 / C ^ 2))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul (hH'.div (hH.pow 2) (pow_ne_zero 2 hC)))
  simpa using hlim

/-- When `H₀ = 0`, `modelAHPlus` and `modelAHMinus` are exact de Sitter solutions with
`w_eff = -1`. -/
theorem effEoS_modelAH_deSitter (ωBD V₀ t : ℝ) :
    effEoS (modelAHPlus ωBD V₀ 0) t = -1 ∧ effEoS (modelAHMinus ωBD V₀ 0) t = -1 := by
  refine ⟨?_, ?_⟩
  · rw [effEoS_apply, deriv_modelAHPlus]
    simp
  · rw [effEoS_apply, deriv_modelAHMinus]
    simp

/-- Asymptotic de Sitter behavior `w_eff(H₊, t) → -1` as `t → +∞` when `Ω > 0` and
`1 + ω_BD ≠ 0`. -/
theorem tendsto_effEoS_modelAHPlus_atTop {ωBD V₀ H₀ : ℝ}
    (hΩ : 0 < modelAOmega ωBD V₀) (hω : 1 + ωBD ≠ 0) :
    Tendsto (effEoS (modelAHPlus ωBD V₀ H₀)) atTop (𝓝 (-1)) := by
  have hω43 := four_add_three_mul_ne_zero_of_modelAOmega_pos hΩ
  set C : ℝ := (1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀
  have hC : C ≠ 0 := mul_ne_zero (div_ne_zero hω hω43) hΩ.ne'
  have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (-modelAOmega ωBD V₀ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΩ))
  have hH : Tendsto (modelAHPlus ωBD V₀ H₀) atTop (𝓝 C) := by
    have hfun : modelAHPlus ωBD V₀ H₀ =
        fun t ↦ C + H₀ * Real.exp (-modelAOmega ωBD V₀ * t) :=
      funext (modelAHPlus_apply ωBD V₀ H₀)
    rw [hfun]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_bot)
  have hH' : Tendsto (deriv (modelAHPlus ωBD V₀ H₀)) atTop (𝓝 0) := by
    have hfun : deriv (modelAHPlus ωBD V₀ H₀) =
        fun t ↦ -(modelAOmega ωBD V₀ * H₀ * Real.exp (-modelAOmega ωBD V₀ * t)) :=
      funext (deriv_modelAHPlus ωBD V₀ H₀)
    rw [hfun]
    simpa using (tendsto_const_nhds.mul hexp_bot).neg
  exact tendsto_effEoS_of_tendsto hC hH hH'

/-- Asymptotic de Sitter behavior `w_eff(H₋, t) → -1` as `t → -∞` when `Ω > 0` and
`1 + ω_BD ≠ 0`. -/
theorem tendsto_effEoS_modelAHMinus_atBot {ωBD V₀ H₀ : ℝ}
    (hΩ : 0 < modelAOmega ωBD V₀) (hω : 1 + ωBD ≠ 0) :
    Tendsto (effEoS (modelAHMinus ωBD V₀ H₀)) atBot (𝓝 (-1)) := by
  have hω43 := four_add_three_mul_ne_zero_of_modelAOmega_pos hΩ
  set C : ℝ := -((1 + ωBD) / (4 + 3 * ωBD) * modelAOmega ωBD V₀)
  have hC : C ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (div_ne_zero hω hω43) hΩ.ne')
  have hexp_bot : Tendsto (fun t : ℝ ↦ Real.exp (modelAOmega ωBD V₀ * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hΩ)
  have hH : Tendsto (modelAHMinus ωBD V₀ H₀) atBot (𝓝 C) := by
    have hfun : modelAHMinus ωBD V₀ H₀ =
        fun t ↦ C + H₀ * Real.exp (modelAOmega ωBD V₀ * t) :=
      funext (modelAHMinus_apply ωBD V₀ H₀)
    rw [hfun]
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hexp_bot)
  have hH' : Tendsto (deriv (modelAHMinus ωBD V₀ H₀)) atBot (𝓝 0) := by
    have hfun : deriv (modelAHMinus ωBD V₀ H₀) =
        fun t ↦ modelAOmega ωBD V₀ * H₀ * Real.exp (modelAOmega ωBD V₀ * t) :=
      funext (deriv_modelAHMinus ωBD V₀ H₀)
    rw [hfun]
    simpa using tendsto_const_nhds.mul hexp_bot
  exact tendsto_effEoS_of_tendsto hC hH hH'

/-! ### 4. Special-Case Solution Erratum (Lines 534, 540) -/

/-- Counterexample refuting the literal special-case `H` and `ln a` formulas: the literal
`a` formula lacks `H₀` so `a'/a ≠ H` at `t = 0` for `H₀ = 2`, and the literal `H` with
`1 + V₀` fails the repaired reduced Hubble ODE. -/
theorem erratum_modelA_specialSol_literal_false :
    let ωBD : ℝ := 3 / 10
    let V₀ : ℝ := 8
    let H₀ : ℝ := 2
    let Ω_lit := Real.sqrt ((1 + V₀) * (4 + 3 * ωBD) / (3 + 2 * ωBD))
    let C_lit := Real.sqrt (1 + V₀) * (1 + ωBD) / Real.sqrt ((3 + 2 * ωBD) * (4 + 3 * ωBD))
    let H_lit := fun t ↦ -C_lit + H₀ * Real.exp (Ω_lit * t)
    let a_lit := fun t ↦ Real.exp (-C_lit * t + (1 / Ω_lit) * Real.exp (Ω_lit * t))
    let Φ := modelAPhiSol 0 1 (modelAOmega ωBD V₀)
    hubble a_lit 0 ≠ H_lit 0 ∧
      deriv H_lit 0 ≠
        2 * V₀ * ((1 + ωBD) / (3 + 2 * ωBD)) - (deriv Φ 0 / Φ 0) * H_lit 0 := by
  intro ωBD V₀ H₀ Ω_lit C_lit H_lit a_lit Φ
  have hΩ_lit : Ω_lit = 7 / 2 := by
    change Real.sqrt ((1 + (8 : ℝ)) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10))) = 7 / 2
    rw [show (1 + (8 : ℝ)) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10)) = (7 / 2 : ℝ) ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hC_lit : C_lit = 13 / 14 := by
    change Real.sqrt (1 + (8 : ℝ)) * (1 + (3 / 10)) /
        Real.sqrt ((3 + 2 * (3 / 10)) * (4 + 3 * (3 / 10))) = 13 / 14
    rw [show (1 + (8 : ℝ)) = (3 : ℝ) ^ 2 by norm_num,
      show (3 + 2 * (3 / 10 : ℝ)) * (4 + 3 * (3 / 10)) = (21 / 5 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hΩ_rep : modelAOmega ωBD V₀ = 14 / 3 := by
    rw [modelAOmega_def]
    change Real.sqrt (2 * (8 : ℝ) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10))) = 14 / 3
    rw [show 2 * (8 : ℝ) * (4 + 3 * (3 / 10)) / (3 + 2 * (3 / 10)) = (14 / 3 : ℝ) ^ 2 by
      norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine ⟨?_, ?_⟩
  · have hd_a : HasDerivAt a_lit (a_lit 0 * (-C_lit + H₀ * 0 + 1)) 0 := by
      have hd_arg : HasDerivAt (fun t ↦ -C_lit * t + (1 / Ω_lit) * Real.exp (Ω_lit * t))
          (-C_lit + 1) 0 := by
        have h1 := (hasDerivAt_id' (0 : ℝ)).const_mul (-C_lit)
        have h2 := (((hasDerivAt_id' (0 : ℝ)).const_mul Ω_lit).exp).const_mul (1 / Ω_lit)
        refine (h1.add h2).congr_deriv ?_
        rw [hΩ_lit]
        norm_num
      refine (hd_arg.exp).congr_deriv ?_
      simp [a_lit]
    rw [hubble_apply, hd_a.deriv]
    have ha0_ne : a_lit 0 ≠ 0 := (Real.exp_pos _).ne'
    have hh : a_lit 0 * (-C_lit + H₀ * 0 + 1) / a_lit 0 = -C_lit + 1 := by
      field_simp [ha0_ne]
      ring
    rw [hh]
    simp only [H_lit, mul_zero, Real.exp_zero, mul_one, H₀]
    linarith
  · have hd_H : HasDerivAt H_lit (H₀ * Ω_lit) 0 := by
      have h2 := (((hasDerivAt_id' (0 : ℝ)).const_mul Ω_lit).exp).const_mul H₀
      refine (h2.const_add (-C_lit)).congr_deriv ?_
      simp
    dsimp only [Φ, H_lit]
    rw [hd_H.deriv, deriv_modelAPhiSol, modelAPhiSol_apply, hΩ_rep, hΩ_lit, hC_lit]
    simp [ωBD, V₀, H₀]
    norm_num

end Papers.arxiv_2206_03302

end
