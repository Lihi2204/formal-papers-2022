module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Gerald Ozoigbo, Kafayat Elebute, "A sensitivity analysis of a gonorrhoea dynamics and
   control model", arXiv:2209.15419 (v1), https://arxiv.org/abs/2209.15419. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Gonorrhoea Transmission and Control Model: Core Definitions

Core definitions, parameter structures, six-compartment ODE vector fields, invariant feasible
region, equilibria, next-generation matrices, reproduction numbers, Jacobian matrix, Lyapunov
functional, and normalized forward sensitivity index for the gonorrhoea dynamics and control
model (`arXiv:2209.15419v1`).

## Main declarations

* `Papers.arxiv_2209_15419.mkState`, `Papers.arxiv_2209_15419.totalPop`: six-compartment
  state constructor on `EuclideanSpace ℝ (Fin 6)` representing `(Q, S, L, I, R, T)` and total
  population `N = Q + S + L + I + R + T`.
* `Papers.arxiv_2209_15419.GonorrhoeaParams`, `Papers.arxiv_2209_15419.withoutControl`,
  `Papers.arxiv_2209_15419.IsBiologicalParams`, `Papers.arxiv_2209_15419.IsPositiveParams`:
  model parameter tuple `(σ, υ, μ, θ, η, γ, α, β, ω, δ, f, k₁, k₂)`, uncontrolled reduction, and
  admissibility predicates.
* `Papers.arxiv_2209_15419.controlledField`, `Papers.arxiv_2209_15419.uncontrolledField`:
  six-compartment nonlinear ODE vector fields with and without control measures.
* `Papers.arxiv_2209_15419.feasibleRegion`,
  `Papers.arxiv_2209_15419.diseaseFreeEquilibrium`,
  `Papers.arxiv_2209_15419.IsEndemicEquilibrium`: feasible invariant region `D`, disease-free
  equilibrium `E₀`, and positive endemic equilibrium predicate.
* `Papers.arxiv_2209_15419.ngmNewInfections`, `Papers.arxiv_2209_15419.ngmTransition`,
  `Papers.arxiv_2209_15419.effectiveReproductionNumber`,
  `Papers.arxiv_2209_15419.basicReproductionNumber`,
  `Papers.arxiv_2209_15419.effectiveReproductionNumberDFE`,
  `Papers.arxiv_2209_15419.basicReproductionNumberDFE`: next-generation matrices and basic /
  effective reproduction numbers.
* `Papers.arxiv_2209_15419.controlledJacobian`, `Papers.arxiv_2209_15419.lyapunovReduced`,
  `Papers.arxiv_2209_15419.sensitivityIndex`: linearization matrix, reduced Lyapunov function,
  and normalized forward sensitivity index.
* `Papers.arxiv_2209_15419.table1Params`, `Papers.arxiv_2209_15419.subthresholdDFEParams`:
  concrete rational parameter configurations for non-vacuity and numerical verification.

## Source correspondence

* Section 2 (Materials and Methods, `(2.1)`–`(2.2)`): `controlledField`, `uncontrolledField`,
  `totalPop`, `GonorrhoeaParams`.
* Section 3 (Results and discussions, Table 1 & `(3.1)`–`(3.5)`): `feasibleRegion`,
  `diseaseFreeEquilibrium`, `IsEndemicEquilibrium`, `ngmNewInfections`, `ngmTransition`,
  `basicReproductionNumber`, `effectiveReproductionNumber`, `controlledJacobian`,
  `lyapunovReduced`, `sensitivityIndex`, `table1Params`.

## Formalization Notes

* At the disease-free equilibrium `E₀`, `controlledField p E₀ = 0` holds if and only if
  `p.θ * dfeSusceptible p * (1 - p.k₂) = 0` (in particular `p.k₂ = 1` when `p.θ > 0` and
  `dfeSusceptible p > 0`).
* In `(3.1)`, distributing `σ` across `((μ + υ) - μ * f)` gives
  `basicReproductionNumberDFE p =
    p.σ * p.β * p.θ * (p.μ + p.υ - p.μ * p.f) /
      (p.μ * (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ))`.
-/

@[expose] public section

open Filter Finset Matrix Metric Set

namespace Papers.arxiv_2209_15419

/-! ### 1. Six-Compartment State Space and Total Population -/

section StateSpace

/-- Construct a six-compartment state `(Q, S, L, I, R, T)` in `EuclideanSpace ℝ (Fin 6)`. -/
def mkState (Q S L I R T : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![Q, S, L, I, R, T]

/-- Defining equality for `mkState`. -/
theorem mkState_def (Q S L I R T : ℝ) :
    mkState Q S L I R T = WithLp.toLp 2 ![Q, S, L, I, R, T] := rfl

/-- Coordinatewise evaluation of `mkState`. -/
@[simp, grind =]
theorem mkState_apply (Q S L I R T : ℝ) (i : Fin 6) :
    mkState Q S L I R T i = ![Q, S, L, I, R, T] i := rfl

/-- Reconstruct any `x : EuclideanSpace ℝ (Fin 6)` from its six compartment coordinates. -/
@[simp]
theorem mkState_eta (x : EuclideanSpace ℝ (Fin 6)) :
    mkState (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) = x := by
  ext i
  fin_cases i <;> rfl

/-- Total population `N(x) = Q + S + L + I + R + T` across all six compartments. -/
def totalPop (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ i : Fin 6, x i

/-- Defining equality for `totalPop`. -/
theorem totalPop_def (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = ∑ i : Fin 6, x i := rfl

/-- Expanded six-term sum formula for `totalPop x`. -/
theorem totalPop_eq_add (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by
  rw [totalPop_def, Fin.sum_univ_six]

/-- Evaluation of `totalPop` on `mkState Q S L I R T`. -/
@[simp, grind =]
theorem totalPop_mkState (Q S L I R T : ℝ) :
    totalPop (mkState Q S L I R T) = Q + S + L + I + R + T := by
  rw [totalPop_eq_add]
  rfl

/-- Total population is continuous on `EuclideanSpace ℝ (Fin 6)`. -/
theorem continuous_totalPop : Continuous totalPop := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ ∑ i : Fin 6, x i)
  have hproj (i : Fin 6) : Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ x i) :=
    (EuclideanSpace.proj i).continuous
  fun_prop

end StateSpace

/-! ### 2. Epidemiological and Control Parameters -/

section Parameters

/-- Parameter tuple `(σ, υ, μ, θ, η, γ, α, β, ω, δ, f, k₁, k₂)` for the gonorrhoea dynamics and
control model:
* `σ`: population recruitment rate;
* `υ`: waning rate of passive immunity;
* `μ`: natural mortality rate;
* `θ`: direct infectious transmission rate;
* `η`: treatment rate of the latent class;
* `γ`: disease-induced mortality rate;
* `α`: treatment rate of the infectious class;
* `β`: progression rate from latent to infectious;
* `ω`: recovery rate of the treated class;
* `δ`: waning rate of recovered immunity;
* `f`: fraction of recruitment entering the passive immune class;
* `k₁`: control intervention on the latent class;
* `k₂`: control intervention on the infectious class. -/
@[ext]
structure GonorrhoeaParams where
  /-- Population recruitment rate `σ`. -/
  σ : ℝ
  /-- Waning rate of passive immunity `υ`. -/
  υ : ℝ
  /-- Natural mortality rate `μ`. -/
  μ : ℝ
  /-- Direct infectious transmission rate `θ`. -/
  θ : ℝ
  /-- Treatment rate of the latent class `η`. -/
  η : ℝ
  /-- Disease-induced mortality rate `γ`. -/
  γ : ℝ
  /-- Treatment rate of the infectious class `α`. -/
  α : ℝ
  /-- Infectious progression rate of the latent class `β`. -/
  β : ℝ
  /-- Recovery rate of the treated class `ω`. -/
  ω : ℝ
  /-- Rate at which recovered individuals return to susceptible `δ`. -/
  δ : ℝ
  /-- Proportion of recruitment entering passive immunity `f`. -/
  f : ℝ
  /-- Control measure on the latent class `k₁`. -/
  k₁ : ℝ
  /-- Control measure on the infectious class `k₂`. -/
  k₂ : ℝ

/-- Parameter configuration obtained by removing control measures (`k₁ = 0`, `k₂ = 0`). -/
def withoutControl (p : GonorrhoeaParams) : GonorrhoeaParams :=
  { p with k₁ := 0, k₂ := 0 }

/-- Defining equality for `withoutControl`. -/
theorem withoutControl_def (p : GonorrhoeaParams) :
    withoutControl p = { p with k₁ := 0, k₂ := 0 } := rfl

@[simp]
theorem withoutControl_σ (p : GonorrhoeaParams) : (withoutControl p).σ = p.σ := rfl

@[simp]
theorem withoutControl_υ (p : GonorrhoeaParams) : (withoutControl p).υ = p.υ := rfl

@[simp]
theorem withoutControl_μ (p : GonorrhoeaParams) : (withoutControl p).μ = p.μ := rfl

@[simp]
theorem withoutControl_θ (p : GonorrhoeaParams) : (withoutControl p).θ = p.θ := rfl

@[simp]
theorem withoutControl_η (p : GonorrhoeaParams) : (withoutControl p).η = p.η := rfl

@[simp]
theorem withoutControl_γ (p : GonorrhoeaParams) : (withoutControl p).γ = p.γ := rfl

@[simp]
theorem withoutControl_α (p : GonorrhoeaParams) : (withoutControl p).α = p.α := rfl

@[simp]
theorem withoutControl_β (p : GonorrhoeaParams) : (withoutControl p).β = p.β := rfl

@[simp]
theorem withoutControl_ω (p : GonorrhoeaParams) : (withoutControl p).ω = p.ω := rfl

@[simp]
theorem withoutControl_δ (p : GonorrhoeaParams) : (withoutControl p).δ = p.δ := rfl

@[simp]
theorem withoutControl_f (p : GonorrhoeaParams) : (withoutControl p).f = p.f := rfl

@[simp]
theorem withoutControl_k₁ (p : GonorrhoeaParams) : (withoutControl p).k₁ = 0 := rfl

@[simp]
theorem withoutControl_k₂ (p : GonorrhoeaParams) : (withoutControl p).k₂ = 0 := rfl

/-- Biologically admissible parameter regime: all transition/demographic rates are strictly
positive, `f ∈ [0, 1]`, `0 ≤ k₁`, and `k₂ ∈ [0, 1]`. -/
def IsBiologicalParams (p : GonorrhoeaParams) : Prop :=
  0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 < p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
    0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1

/-- Defining equality for `IsBiologicalParams`. -/
theorem isBiologicalParams_def (p : GonorrhoeaParams) :
    IsBiologicalParams p =
      (0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 < p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
        0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1) :=
  rfl

/-- Characterization of `IsBiologicalParams`. -/
@[grind =]
theorem isBiologicalParams_iff (p : GonorrhoeaParams) :
    IsBiologicalParams p ↔
      0 < p.σ ∧ 0 < p.υ ∧ 0 < p.μ ∧ 0 < p.θ ∧ 0 < p.η ∧ 0 < p.γ ∧ 0 < p.α ∧
        0 < p.β ∧ 0 < p.ω ∧ 0 < p.δ ∧ 0 ≤ p.f ∧ p.f ≤ 1 ∧ 0 ≤ p.k₁ ∧ 0 ≤ p.k₂ ∧ p.k₂ ≤ 1 :=
  Iff.rfl

/-- Removing control measures preserves `IsBiologicalParams`. -/
theorem withoutControl_isBiologicalParams {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    IsBiologicalParams (withoutControl p) :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1, le_rfl, le_rfl, zero_le_one⟩

/-- Strictly positive parameter regime (all thirteen parameters strictly positive, with
`f ≤ 1` and `k₂ ≤ 1` for compartment non-negativity). -/
def IsPositiveParams (p : GonorrhoeaParams) : Prop :=
  IsBiologicalParams p ∧ 0 < p.f ∧ 0 < p.k₁ ∧ 0 < p.k₂

/-- Defining equality for `IsPositiveParams`. -/
theorem isPositiveParams_def (p : GonorrhoeaParams) :
    IsPositiveParams p = (IsBiologicalParams p ∧ 0 < p.f ∧ 0 < p.k₁ ∧ 0 < p.k₂) := rfl

/-- Every `IsPositiveParams` configuration satisfies `IsBiologicalParams`. -/
theorem IsPositiveParams.biological {p : GonorrhoeaParams} (hp : IsPositiveParams p) :
    IsBiologicalParams p := hp.1

end Parameters

/-! ### 3. Controlled and Uncontrolled ODE Vector Fields -/

section VectorFields

/-- Controlled six-compartment nonlinear ODE vector field on `(Q, S, L, I, R, T)`:
* `dQ/dt = f * σ - (υ + μ) * Q`
* `dS/dt = υ * Q + (1 - f) * σ - θ * S * (1 - k₂) + δ * R - μ * S - θ * S * I`
* `dL/dt = θ * S * I - (β + μ + η * (1 + k₁)) * L`
* `dI/dt = β * L + θ * S * (1 - k₂) - (μ + γ + α * (1 + k₂)) * I`
* `dR/dt = ω * T - (μ + δ) * R`
* `dT/dt = η * (1 + k₁) * L + α * (1 + k₂) * I - (μ + ω) * T`. -/
def controlledField (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  mkState
    (p.f * p.σ - (p.υ + p.μ) * x 0)
    (p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂) + p.δ * x 4 - p.μ * x 1 -
      p.θ * x 1 * x 3)
    (p.θ * x 1 * x 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * x 2)
    (p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * x 3)
    (p.ω * x 5 - (p.μ + p.δ) * x 4)
    (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3 - (p.μ + p.ω) * x 5)

/-- Defining equality for `controlledField`. -/
theorem controlledField_def (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x =
      mkState
        (p.f * p.σ - (p.υ + p.μ) * x 0)
        (p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂) + p.δ * x 4 - p.μ * x 1 -
          p.θ * x 1 * x 3)
        (p.θ * x 1 * x 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * x 2)
        (p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * x 3)
        (p.ω * x 5 - (p.μ + p.δ) * x 4)
        (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3 - (p.μ + p.ω) * x 5) := rfl

@[simp]
theorem controlledField_zero (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 0 = p.f * p.σ - (p.υ + p.μ) * x 0 := rfl

@[simp]
theorem controlledField_one (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 1 =
      p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂) + p.δ * x 4 - p.μ * x 1 -
        p.θ * x 1 * x 3 := rfl

@[simp]
theorem controlledField_two (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 2 = p.θ * x 1 * x 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * x 2 := rfl

@[simp]
theorem controlledField_three (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 3 =
      p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * x 3 := rfl

@[simp]
theorem controlledField_four (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 4 = p.ω * x 5 - (p.μ + p.δ) * x 4 := rfl

@[simp]
theorem controlledField_five (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledField p x 5 =
      p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3 - (p.μ + p.ω) * x 5 := rfl

/-- Uncontrolled six-compartment nonlinear ODE vector field (`k₁ = 0`, `k₂ = 0`). -/
def uncontrolledField (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) :=
  mkState
    (p.f * p.σ - p.υ * x 0 - p.μ * x 0)
    (p.υ * x 0 + (1 - p.f) * p.σ + p.δ * x 4 - p.μ * x 1 - p.θ * x 1 - p.θ * x 1 * x 3)
    (p.θ * x 1 * x 3 - p.η * x 2 - p.μ * x 2 - p.β * x 2)
    (p.β * x 2 + p.θ * x 1 - p.μ * x 3 - p.γ * x 3 - p.α * x 3)
    (p.ω * x 5 - p.μ * x 4 - p.δ * x 4)
    (p.α * x 3 + p.η * x 2 - p.μ * x 5 - p.ω * x 5)

/-- Defining equality for `uncontrolledField`. -/
theorem uncontrolledField_def (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    uncontrolledField p x =
      mkState
        (p.f * p.σ - p.υ * x 0 - p.μ * x 0)
        (p.υ * x 0 + (1 - p.f) * p.σ + p.δ * x 4 - p.μ * x 1 - p.θ * x 1 - p.θ * x 1 * x 3)
        (p.θ * x 1 * x 3 - p.η * x 2 - p.μ * x 2 - p.β * x 2)
        (p.β * x 2 + p.θ * x 1 - p.μ * x 3 - p.γ * x 3 - p.α * x 3)
        (p.ω * x 5 - p.μ * x 4 - p.δ * x 4)
        (p.α * x 3 + p.η * x 2 - p.μ * x 5 - p.ω * x 5) := rfl

/-- The uncontrolled vector field coincides with `controlledField` at `withoutControl p`. -/
theorem uncontrolledField_eq_controlledField (p : GonorrhoeaParams) :
    uncontrolledField p = controlledField (withoutControl p) := by
  ext x i
  fin_cases i <;>
    (dsimp [uncontrolledField, controlledField, withoutControl, mkState]; ring)

/-- Exact divergence identity for the total population: all internal transfer terms cancel,
leaving `totalPop (controlledField p x) = σ - μ * totalPop x - γ * x 3`. -/
theorem totalPop_controlledField (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    totalPop (controlledField p x) = p.σ - p.μ * totalPop x - p.γ * x 3 := by
  rw [totalPop_eq_add, totalPop_eq_add]
  simp only [controlledField_zero, controlledField_one, controlledField_two,
    controlledField_three, controlledField_four, controlledField_five]
  ring

/-- Continuity of `controlledField p` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem continuous_controlledField (p : GonorrhoeaParams) : Continuous (controlledField p) := by
  have hp0 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 0) :=
    (EuclideanSpace.proj 0).continuous
  have hp1 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 1) :=
    (EuclideanSpace.proj 1).continuous
  have hp2 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 2) :=
    (EuclideanSpace.proj 2).continuous
  have hp3 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 3) :=
    (EuclideanSpace.proj 3).continuous
  have hp4 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 4) :=
    (EuclideanSpace.proj 4).continuous
  have hp5 : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ y 5) :=
    (EuclideanSpace.proj 5).continuous
  have hpi : Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ (controlledField p y).ofLp) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.f * p.σ - (p.υ + p.μ) * y 0)
      fun_prop
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.υ * y 0 + (1 - p.f) * p.σ - p.θ * y 1 * (1 - p.k₂) + p.δ * y 4 - p.μ * y 1 -
          p.θ * y 1 * y 3)
      fun_prop
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.θ * y 1 * y 3 - (p.β + p.μ + p.η * (1 + p.k₁)) * y 2)
      fun_prop
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.β * y 2 + p.θ * y 1 * (1 - p.k₂) - (p.μ + p.γ + p.α * (1 + p.k₂)) * y 3)
      fun_prop
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦ p.ω * y 5 - (p.μ + p.δ) * y 4)
      fun_prop
    · change Continuous (fun y : EuclideanSpace ℝ (Fin 6) ↦
        p.η * (1 + p.k₁) * y 2 + p.α * (1 + p.k₂) * y 3 - (p.μ + p.ω) * y 5)
      fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 6 ↦ ℝ)).comp hpi

end VectorFields

/-! ### 4. Feasible Invariant Region and Equilibria -/

section FeasibleAndEquilibria

/-- Biologically feasible invariant region `D = {x ∈ ℝ≥0⁶ | totalPop x ≤ σ / μ}`. -/
def feasibleRegion (p : GonorrhoeaParams) : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 6) ∧ totalPop x ≤ p.σ / p.μ}

/-- Defining equality for `feasibleRegion`. -/
theorem feasibleRegion_def (p : GonorrhoeaParams) :
    feasibleRegion p =
      {x : EuclideanSpace ℝ (Fin 6) | x ∈ ODE.nonnegOrthant (Fin 6) ∧ totalPop x ≤ p.σ / p.μ} :=
  rfl

/-- Membership characterization for `feasibleRegion p`. -/
@[simp, grind =]
theorem mem_feasibleRegion_iff {p : GonorrhoeaParams} {x : EuclideanSpace ℝ (Fin 6)} :
    x ∈ feasibleRegion p ↔ (∀ i, 0 ≤ x i) ∧ totalPop x ≤ p.σ / p.μ :=
  Iff.rfl

/-- Every point of `feasibleRegion p` lies in `ODE.nonnegOrthant (Fin 6)`. -/
theorem feasibleRegion_subset_nonnegOrthant (p : GonorrhoeaParams) :
    feasibleRegion p ⊆ ODE.nonnegOrthant (Fin 6) :=
  fun _ hx ↦ hx.1

/-- Every point of `feasibleRegion p` lies in the hypercube `ODE.boxCube (Fin 6) 0 (p.σ / p.μ)`. -/
theorem feasibleRegion_subset_boxCube (p : GonorrhoeaParams) :
    feasibleRegion p ⊆ ODE.boxCube (Fin 6) 0 (p.σ / p.μ) := fun _ hx i ↦
  ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩

/-- The feasible region `feasibleRegion p` is closed in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isClosed_feasibleRegion (p : GonorrhoeaParams) : IsClosed (feasibleRegion p) :=
  (ODE.isClosed_nonnegOrthant (Fin 6)).inter
    (isClosed_le continuous_totalPop continuous_const)

/-- The feasible region `feasibleRegion p` is convex. -/
theorem convex_feasibleRegion (p : GonorrhoeaParams) : Convex ℝ (feasibleRegion p) := by
  intro x hx y hy a b ha hb hab
  refine ⟨ODE.convex_nonnegOrthant (Fin 6) hx.1 hy.1 ha hb hab, ?_⟩
  have hsum : totalPop (a • x + b • y) = a * totalPop x + b * totalPop y := by
    simp only [totalPop_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  calc a * totalPop x + b * totalPop y
      ≤ a * (p.σ / p.μ) + b * (p.σ / p.μ) :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = (a + b) * (p.σ / p.μ) := by ring
    _ = p.σ / p.μ := by rw [hab, one_mul]

/-- Euclidean norm bound on `feasibleRegion p`. -/
theorem norm_le_of_mem_feasibleRegion {p : GonorrhoeaParams}
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ feasibleRegion p) : ‖x‖ ≤ p.σ / p.μ := by
  have htot : 0 ≤ totalPop x := Finset.sum_nonneg fun i _ ↦ hx.1 i
  exact (ODE.norm_le_of_mem_massSimplex htot ⟨hx.1, rfl⟩).trans hx.2

/-- The feasible region `feasibleRegion p` is compact when `0 < p.μ`. -/
theorem isCompact_feasibleRegion {p : GonorrhoeaParams} (hμ : 0 < p.μ) :
    IsCompact (feasibleRegion p) := by
  by_cases hσ : 0 ≤ p.σ
  · refine isCompact_of_isClosed_isBounded (isClosed_feasibleRegion p) ?_
    exact isBounded_iff_forall_norm_le.mpr
      ⟨p.σ / p.μ, fun x hx ↦ norm_le_of_mem_feasibleRegion hx⟩
  · push Not at hσ
    have hempty : feasibleRegion p = ∅ := eq_empty_of_forall_notMem fun x hx ↦
      (div_neg_of_neg_of_pos hσ hμ).not_ge
        ((Finset.sum_nonneg fun i _ ↦ hx.1 i).trans hx.2)
    exact hempty ▸ isCompact_empty

/-- Disease-free passive-immune coordinate `Q₀ = f * σ / (μ + υ)`. -/
noncomputable def dfeImmune (p : GonorrhoeaParams) : ℝ :=
  p.f * p.σ / (p.μ + p.υ)

/-- Defining equality for `dfeImmune`. -/
theorem dfeImmune_def (p : GonorrhoeaParams) :
    dfeImmune p = p.f * p.σ / (p.μ + p.υ) := rfl

/-- Disease-free susceptible coordinate `S₀ = σ * (μ + υ - μ * f) / (μ * (μ + υ))`. -/
noncomputable def dfeSusceptible (p : GonorrhoeaParams) : ℝ :=
  p.σ * (p.μ + p.υ - p.μ * p.f) / (p.μ * (p.μ + p.υ))

/-- Defining equality for `dfeSusceptible`. -/
theorem dfeSusceptible_def (p : GonorrhoeaParams) :
    dfeSusceptible p = p.σ * (p.μ + p.υ - p.μ * p.f) / (p.μ * (p.μ + p.υ)) := rfl

/-- Strict positivity of `dfeSusceptible p` under biological parameters. -/
theorem dfeSusceptible_pos {p : GonorrhoeaParams} (hp : IsBiologicalParams p) :
    0 < dfeSusceptible p := by
  have hσ := hp.1
  have hυ := hp.2.1
  have hμ := hp.2.2.1
  have hf1 := hp.2.2.2.2.2.2.2.2.2.2.2.1
  have hnum : 0 < p.μ + p.υ - p.μ * p.f := by nlinarith
  rw [dfeSusceptible_def]
  positivity

/-- Canonical disease-free equilibrium `E₀ = (Q₀, S₀, 0, 0, 0, 0)`. -/
noncomputable def diseaseFreeEquilibrium (p : GonorrhoeaParams) : EuclideanSpace ℝ (Fin 6) :=
  mkState (dfeImmune p) (dfeSusceptible p) 0 0 0 0

/-- Defining equality for `diseaseFreeEquilibrium`. -/
theorem diseaseFreeEquilibrium_def (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p = mkState (dfeImmune p) (dfeSusceptible p) 0 0 0 0 := rfl

@[simp]
theorem diseaseFreeEquilibrium_zero (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 0 = dfeImmune p := rfl

@[simp]
theorem diseaseFreeEquilibrium_one (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 1 = dfeSusceptible p := rfl

@[simp]
theorem diseaseFreeEquilibrium_two (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 2 = 0 := rfl

@[simp]
theorem diseaseFreeEquilibrium_three (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 3 = 0 := rfl

@[simp]
theorem diseaseFreeEquilibrium_four (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 4 = 0 := rfl

@[simp]
theorem diseaseFreeEquilibrium_five (p : GonorrhoeaParams) :
    diseaseFreeEquilibrium p 5 = 0 := rfl

/-- At `E₀`, the total population equals the carrying capacity `σ / μ`. -/
theorem totalPop_diseaseFreeEquilibrium {p : GonorrhoeaParams} (hμ : p.μ ≠ 0)
    (hμυ : p.μ + p.υ ≠ 0) :
    totalPop (diseaseFreeEquilibrium p) = p.σ / p.μ := by
  rw [diseaseFreeEquilibrium_def, totalPop_mkState, dfeImmune_def, dfeSusceptible_def]
  field_simp
  ring

/-- Under biological parameters, `diseaseFreeEquilibrium p` belongs to `feasibleRegion p`. -/
theorem diseaseFreeEquilibrium_mem_feasibleRegion {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    diseaseFreeEquilibrium p ∈ feasibleRegion p := by
  have hσ := hp.1
  have hυ := hp.2.1
  have hμ := hp.2.2.1
  have hf0 := hp.2.2.2.2.2.2.2.2.2.2.1
  have hμυ : 0 < p.μ + p.υ := add_pos hμ hυ
  refine ⟨fun i ↦ ?_, (totalPop_diseaseFreeEquilibrium hμ.ne' hμυ.ne').le⟩
  fin_cases i
  · dsimp [diseaseFreeEquilibrium, mkState, dfeImmune]; positivity
  · exact (dfeSusceptible_pos hp).le
  · simp
  · simp
  · simp
  · simp

/-- Exact value of the vector field `controlledField p` evaluated at `E₀`: all coordinates except
`S` and `I` vanish identically, leaving `∓ θ * S₀ * (1 - k₂)`. -/
theorem controlledField_diseaseFreeEquilibrium {p : GonorrhoeaParams} (hμ : p.μ ≠ 0)
    (hμυ : p.μ + p.υ ≠ 0) :
    controlledField p (diseaseFreeEquilibrium p) =
      mkState 0 (-p.θ * dfeSusceptible p * (1 - p.k₂)) 0
        (p.θ * dfeSusceptible p * (1 - p.k₂)) 0 0 := by
  ext i
  fin_cases i <;>
    (dsimp [controlledField, diseaseFreeEquilibrium, mkState, dfeImmune, dfeSusceptible]
     field_simp
     ring)

/-- Under biological parameters, `diseaseFreeEquilibrium p` is an equilibrium of
`controlledField p` if and only if `p.k₂ = 1`. -/
theorem controlledField_diseaseFreeEquilibrium_eq_zero_iff {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    controlledField p (diseaseFreeEquilibrium p) = 0 ↔ p.k₂ = 1 := by
  have hμ := hp.2.2.1
  have hυ := hp.2.1
  have hθ := hp.2.2.2.1
  have hS := dfeSusceptible_pos hp
  rw [controlledField_diseaseFreeEquilibrium hμ.ne' (add_pos hμ hυ).ne']
  constructor
  · intro h
    have h3 : p.θ * dfeSusceptible p * (1 - p.k₂) = 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v 3) h
      simpa using this
    rcases mul_eq_zero.mp h3 with h12 | hk
    · exact absurd h12 (mul_pos hθ hS).ne'
    · linarith
  · intro hk
    rw [hk]
    ext i
    fin_cases i <;> simp

/-- Under biological parameters, `diseaseFreeEquilibrium p` is not an equilibrium of the
uncontrolled vector field `uncontrolledField p` (since `k₂ = 0 ≠ 1`). -/
theorem uncontrolledField_diseaseFreeEquilibrium_ne_zero {p : GonorrhoeaParams}
    (hp : IsBiologicalParams p) :
    uncontrolledField p (diseaseFreeEquilibrium p) ≠ 0 := by
  rw [uncontrolledField_eq_controlledField]
  intro h
  have hdfe : diseaseFreeEquilibrium (withoutControl p) = diseaseFreeEquilibrium p := rfl
  rw [← hdfe,
    controlledField_diseaseFreeEquilibrium_eq_zero_iff (withoutControl_isBiologicalParams hp)] at h
  simp only [withoutControl_k₂] at h
  exact zero_ne_one h

/-- A point `x : EuclideanSpace ℝ (Fin 6)` is a **positive endemic equilibrium** of
`controlledField p` if `controlledField p x = 0` and all six compartments are strictly
positive. -/
def IsEndemicEquilibrium (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) : Prop :=
  controlledField p x = 0 ∧ ∀ i : Fin 6, 0 < x i

/-- Defining equality for `IsEndemicEquilibrium`. -/
theorem isEndemicEquilibrium_def (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    IsEndemicEquilibrium p x = (controlledField p x = 0 ∧ ∀ i : Fin 6, 0 < x i) := rfl

/-- Characterization of `IsEndemicEquilibrium`. -/
@[grind =]
theorem isEndemicEquilibrium_iff (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    IsEndemicEquilibrium p x ↔ controlledField p x = 0 ∧ ∀ i : Fin 6, 0 < x i :=
  Iff.rfl

end FeasibleAndEquilibria

/-! ### 5. Next-Generation Matrices and Reproduction Numbers -/

section ReproductionNumbers

/-- New-infection Jacobian `F_e(S)` on infected compartments `(L, I, T)` at susceptible count
`S`. -/
def ngmNewInfections (p : GonorrhoeaParams) (S : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => p.θ * S
    | _, _ => 0

/-- Defining equality for `ngmNewInfections`. -/
theorem ngmNewInfections_def (p : GonorrhoeaParams) (S : ℝ) :
    ngmNewInfections p S =
      Matrix.of fun i j ↦ match i, j with | 0, 1 => p.θ * S | _, _ => 0 := rfl

@[simp, grind =]
theorem ngmNewInfections_apply (p : GonorrhoeaParams) (S : ℝ) (i j : Fin 3) :
    ngmNewInfections p S i j = match i, j with | 0, 1 => p.θ * S | _, _ => 0 := rfl

/-- Transition Jacobian `V_e` on infected compartments `(L, I, T)` with control measures. -/
def ngmTransition (p : GonorrhoeaParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => p.β + p.μ + p.η * (1 + p.k₁)
    | 1, 0 => -p.β
    | 1, 1 => p.μ + p.γ + p.α * (1 + p.k₂)
    | 2, 0 => -(p.η * (1 + p.k₁))
    | 2, 1 => -(p.α * (1 + p.k₂))
    | 2, 2 => p.μ + p.ω
    | _, _ => 0

/-- Defining equality for `ngmTransition`. -/
theorem ngmTransition_def (p : GonorrhoeaParams) :
    ngmTransition p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => p.β + p.μ + p.η * (1 + p.k₁)
        | 1, 0 => -p.β
        | 1, 1 => p.μ + p.γ + p.α * (1 + p.k₂)
        | 2, 0 => -(p.η * (1 + p.k₁))
        | 2, 1 => -(p.α * (1 + p.k₂))
        | 2, 2 => p.μ + p.ω
        | _, _ => 0 := rfl

@[simp, grind =]
theorem ngmTransition_apply (p : GonorrhoeaParams) (i j : Fin 3) :
    ngmTransition p i j =
      match i, j with
      | 0, 0 => p.β + p.μ + p.η * (1 + p.k₁)
      | 1, 0 => -p.β
      | 1, 1 => p.μ + p.γ + p.α * (1 + p.k₂)
      | 2, 0 => -(p.η * (1 + p.k₁))
      | 2, 1 => -(p.α * (1 + p.k₂))
      | 2, 2 => p.μ + p.ω
      | _, _ => 0 := rfl

/-- Effective reproduction number `R_e(p, S)` as a function of susceptible population `S`. -/
noncomputable def effectiveReproductionNumber (p : GonorrhoeaParams) (S : ℝ) : ℝ :=
  p.β * p.θ * S /
    ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)))

/-- Defining equality for `effectiveReproductionNumber`. -/
theorem effectiveReproductionNumber_def (p : GonorrhoeaParams) (S : ℝ) :
    effectiveReproductionNumber p S =
      p.β * p.θ * S /
        ((p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂))) := rfl

/-- Basic reproduction number `R₀(p, S)` for the uncontrolled model (`k₁ = 0`, `k₂ = 0`). -/
noncomputable def basicReproductionNumber (p : GonorrhoeaParams) (S : ℝ) : ℝ :=
  p.β * p.θ * S / ((p.β + p.μ + p.η) * (p.μ + p.γ + p.α))

/-- Defining equality for `basicReproductionNumber`. -/
theorem basicReproductionNumber_def (p : GonorrhoeaParams) (S : ℝ) :
    basicReproductionNumber p S =
      p.β * p.θ * S / ((p.β + p.μ + p.η) * (p.μ + p.γ + p.α)) := rfl

/-- `basicReproductionNumber p S` equals `effectiveReproductionNumber (withoutControl p) S`. -/
theorem basicReproductionNumber_eq_withoutControl (p : GonorrhoeaParams) (S : ℝ) :
    basicReproductionNumber p S = effectiveReproductionNumber (withoutControl p) S := by
  simp only [basicReproductionNumber_def, effectiveReproductionNumber_def,
    withoutControl_β, withoutControl_θ, withoutControl_μ, withoutControl_η,
    withoutControl_γ, withoutControl_α, withoutControl_k₁, withoutControl_k₂]
  ring_nf

/-- Effective reproduction number evaluated at the disease-free susceptible level `S₀`. -/
noncomputable def effectiveReproductionNumberDFE (p : GonorrhoeaParams) : ℝ :=
  effectiveReproductionNumber p (dfeSusceptible p)

/-- Defining equality for `effectiveReproductionNumberDFE`. -/
theorem effectiveReproductionNumberDFE_def (p : GonorrhoeaParams) :
    effectiveReproductionNumberDFE p = effectiveReproductionNumber p (dfeSusceptible p) := rfl

/-- Explicit rational formula for `effectiveReproductionNumberDFE p`. -/
theorem effectiveReproductionNumberDFE_eq (p : GonorrhoeaParams) :
    effectiveReproductionNumberDFE p =
      p.σ * p.β * p.θ * (p.μ + p.υ - p.μ * p.f) /
        (p.μ * (p.μ + p.α * (1 + p.k₂) + p.γ) * (p.μ + p.β + p.η * (1 + p.k₁)) *
          (p.μ + p.υ)) := by
  rw [effectiveReproductionNumberDFE_def, effectiveReproductionNumber_def, dfeSusceptible_def,
    mul_div_assoc', div_div]
  congr 1 <;> ring

/-- Basic reproduction number evaluated at the disease-free susceptible level `S₀`. -/
noncomputable def basicReproductionNumberDFE (p : GonorrhoeaParams) : ℝ :=
  basicReproductionNumber p (dfeSusceptible p)

/-- Defining equality for `basicReproductionNumberDFE`. -/
theorem basicReproductionNumberDFE_def (p : GonorrhoeaParams) :
    basicReproductionNumberDFE p = basicReproductionNumber p (dfeSusceptible p) := rfl

/-- Explicit rational formula for `basicReproductionNumberDFE p`. -/
theorem basicReproductionNumberDFE_eq (p : GonorrhoeaParams) :
    basicReproductionNumberDFE p =
      p.σ * p.β * p.θ * (p.μ + p.υ - p.μ * p.f) /
        (p.μ * (p.μ + p.α + p.γ) * (p.μ + p.β + p.η) * (p.μ + p.υ)) := by
  rw [basicReproductionNumberDFE_def, basicReproductionNumber_def, dfeSusceptible_def,
    mul_div_assoc', div_div]
  congr 1 <;> ring

end ReproductionNumbers

/-! ### 6. Jacobian Matrix, Reduced Lyapunov Functional, and Sensitivity Index -/

section JacobianLyapunovSensitivity

/-- Full `6 × 6` Jacobian matrix `J(p, x)` of `controlledField p` at state `x`. -/
def controlledJacobian (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(p.υ + p.μ)
    | 1, 0 => p.υ
    | 1, 1 => -(p.μ + p.θ * (1 - p.k₂) + p.θ * x 3)
    | 1, 3 => -(p.θ * x 1)
    | 1, 4 => p.δ
    | 2, 1 => p.θ * x 3
    | 2, 2 => -(p.β + p.μ + p.η * (1 + p.k₁))
    | 2, 3 => p.θ * x 1
    | 3, 1 => p.θ * (1 - p.k₂)
    | 3, 2 => p.β
    | 3, 3 => -(p.μ + p.γ + p.α * (1 + p.k₂))
    | 4, 4 => -(p.μ + p.δ)
    | 4, 5 => p.ω
    | 5, 2 => p.η * (1 + p.k₁)
    | 5, 3 => p.α * (1 + p.k₂)
    | 5, 5 => -(p.μ + p.ω)
    | _, _ => 0

/-- Defining equality for `controlledJacobian`. -/
theorem controlledJacobian_def (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6)) :
    controlledJacobian p x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -(p.υ + p.μ)
        | 1, 0 => p.υ
        | 1, 1 => -(p.μ + p.θ * (1 - p.k₂) + p.θ * x 3)
        | 1, 3 => -(p.θ * x 1)
        | 1, 4 => p.δ
        | 2, 1 => p.θ * x 3
        | 2, 2 => -(p.β + p.μ + p.η * (1 + p.k₁))
        | 2, 3 => p.θ * x 1
        | 3, 1 => p.θ * (1 - p.k₂)
        | 3, 2 => p.β
        | 3, 3 => -(p.μ + p.γ + p.α * (1 + p.k₂))
        | 4, 4 => -(p.μ + p.δ)
        | 4, 5 => p.ω
        | 5, 2 => p.η * (1 + p.k₁)
        | 5, 3 => p.α * (1 + p.k₂)
        | 5, 5 => -(p.μ + p.ω)
        | _, _ => 0 := rfl

@[simp, grind =]
theorem controlledJacobian_apply (p : GonorrhoeaParams) (x : EuclideanSpace ℝ (Fin 6))
    (i j : Fin 6) :
    controlledJacobian p x i j =
      match i, j with
      | 0, 0 => -(p.υ + p.μ)
      | 1, 0 => p.υ
      | 1, 1 => -(p.μ + p.θ * (1 - p.k₂) + p.θ * x 3)
      | 1, 3 => -(p.θ * x 1)
      | 1, 4 => p.δ
      | 2, 1 => p.θ * x 3
      | 2, 2 => -(p.β + p.μ + p.η * (1 + p.k₁))
      | 2, 3 => p.θ * x 1
      | 3, 1 => p.θ * (1 - p.k₂)
      | 3, 2 => p.β
      | 3, 3 => -(p.μ + p.γ + p.α * (1 + p.k₂))
      | 4, 4 => -(p.μ + p.δ)
      | 4, 5 => p.ω
      | 5, 2 => p.η * (1 + p.k₁)
      | 5, 3 => p.α * (1 + p.k₂)
      | 5, 5 => -(p.μ + p.ω)
      | _, _ => 0 := rfl

/-- Reduced epidemiological Lyapunov function `V(x) = L + w * I` on `EuclideanSpace ℝ (Fin 6)`. -/
def lyapunovReduced (w : ℝ) (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  x 2 + w * x 3

/-- Defining equality for `lyapunovReduced`. -/
theorem lyapunovReduced_def (w : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    lyapunovReduced w x = x 2 + w * x 3 := rfl

@[simp, grind =]
theorem lyapunovReduced_apply (w : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    lyapunovReduced w x = x 2 + w * x 3 := rfl

/-- Continuity of `lyapunovReduced w` on `EuclideanSpace ℝ (Fin 6)`. -/
theorem continuous_lyapunovReduced (w : ℝ) : Continuous (lyapunovReduced w) := by
  have hp2 : Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 2) :=
    (EuclideanSpace.proj 2).continuous
  have hp3 : Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 3) :=
    (EuclideanSpace.proj 3).continuous
  change Continuous (fun x : EuclideanSpace ℝ (Fin 6) ↦ x 2 + w * x 3)
  fun_prop

/-- Normalized forward sensitivity index `γ_g(q) = (dg/dq)(q) * (q / g(q))` defined via
Mathlib's `deriv`. -/
noncomputable def sensitivityIndex (g : ℝ → ℝ) (q : ℝ) : ℝ :=
  deriv g q * (q / g q)

/-- Defining equality for `sensitivityIndex`. -/
theorem sensitivityIndex_def (g : ℝ → ℝ) (q : ℝ) :
    sensitivityIndex g q = deriv g q * (q / g q) := rfl

/-- If `HasDerivAt g g' q`, then `sensitivityIndex g q = g' * (q / g q)`. -/
theorem sensitivityIndex_eq_of_hasDerivAt {g : ℝ → ℝ} {g' q : ℝ} (hg : HasDerivAt g g' q) :
    sensitivityIndex g q = g' * (q / g q) := by
  rw [sensitivityIndex_def, hg.deriv]

end JacobianLyapunovSensitivity

/-! ### 7. Concrete Intended-Domain Parameter Witnesses -/

section Witnesses

/-- Baseline parameter configuration from Table 1 of the paper (`β = 0.01`, `θ = 0.5`, `μ = 0.2`,
`η = 0.1`, `γ = 0.01`, `α = 0.2`, `δ = 0.8`, `υ = 0.4`, `ω = 0.7`, `σ = 0.4`, `k₁ = 0.5`,
`k₂ = 0.8`, `f = 0.91`). -/
noncomputable def table1Params : GonorrhoeaParams where
  σ := 2 / 5
  υ := 2 / 5
  μ := 1 / 5
  θ := 1 / 2
  η := 1 / 10
  γ := 1 / 100
  α := 1 / 5
  β := 1 / 100
  ω := 7 / 10
  δ := 4 / 5
  f := 91 / 100
  k₁ := 1 / 2
  k₂ := 4 / 5

/-- Baseline compartment state from Table 1 (`Q = 1000`, `S = 2000`, `L = 1000`, `I = 500`,
`R = 500`, `T = 1000`). -/
def table1State : EuclideanSpace ℝ (Fin 6) :=
  mkState 1000 2000 1000 500 500 1000

/-- `table1Params` satisfies `IsBiologicalParams`. -/
theorem table1Params_isBiological : IsBiologicalParams table1Params := by
  rw [isBiologicalParams_iff]
  dsimp [table1Params]
  norm_num

/-- `table1Params` satisfies `IsPositiveParams`. -/
theorem table1Params_isPositive : IsPositiveParams table1Params :=
  ⟨table1Params_isBiological, by dsimp [table1Params]; norm_num⟩

/-- Sub-threshold disease-free equilibrium parameter configuration obtained from `table1Params`
by setting `k₂ = 1` (`R_e(E₀) = 209 / 6588 < 1`). -/
noncomputable def subthresholdDFEParams : GonorrhoeaParams :=
  { table1Params with k₂ := 1 }

/-- `subthresholdDFEParams` satisfies `IsBiologicalParams`. -/
theorem subthresholdDFEParams_isBiological : IsBiologicalParams subthresholdDFEParams := by
  rw [isBiologicalParams_iff]
  dsimp [subthresholdDFEParams, table1Params]
  norm_num

/-- `diseaseFreeEquilibrium subthresholdDFEParams` is an equilibrium of `controlledField`. -/
theorem subthresholdDFEParams_dfe_eq :
    controlledField subthresholdDFEParams (diseaseFreeEquilibrium subthresholdDFEParams) = 0 :=
  (controlledField_diseaseFreeEquilibrium_eq_zero_iff subthresholdDFEParams_isBiological).mpr rfl

/-- `effectiveReproductionNumberDFE subthresholdDFEParams = 209 / 6588 < 1`. -/
theorem subthresholdDFEParams_re_lt_one :
    effectiveReproductionNumberDFE subthresholdDFEParams < 1 := by
  rw [effectiveReproductionNumberDFE_eq]
  dsimp [subthresholdDFEParams, table1Params]
  norm_num

end Witnesses

end Papers.arxiv_2209_15419
end
