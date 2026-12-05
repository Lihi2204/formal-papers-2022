module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Friday Oyakhire, Kafayat Elebute, Akachukwu Offia, Monday Ekhator, "Perturbation and
   bifurcation analysis of a gonorrhoea dynamics model with control", arXiv:2210.07937 (v1),
   https://arxiv.org/abs/2210.07937. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gonorrhoea Dynamics Model with Control: Definitions and Standing Hypotheses

This module defines the six-compartment `QSLIRT` gonorrhoea transmission ODE system (equation
`(3.9b)` of `Bifurcation_paper_4.tex`, `arXiv:2210.07937v1`), its standing positivity assumptions,
the paper's equilibrium candidates, the Table 1 parameter values, and the next-generation
matrices `F` and `V` together with the effective reproduction number `R_e`.

## Main declarations

* `Papers.arxiv_2210_07937.Params`: parameter record for the controlled gonorrhoea ODE model
  with all standing positivity assumptions.
* `Papers.arxiv_2210_07937.State`: six-compartment state `(Q, S, L, I, R, T) : Fin 6 → ℝ`.
* `Papers.arxiv_2210_07937.vectorField`: right-hand side of system `(3.9b)`.
* `Papers.arxiv_2210_07937.IsEquilibrium`: steady-state condition `vectorField p x = 0`.
* `Papers.arxiv_2210_07937.IsSolution`: `C^1` solution of `x'(t) = vectorField p (x t)`.
* `Papers.arxiv_2210_07937.totalPopulation`: total population `N = Q + S + L + I + R + T`.
* `Papers.arxiv_2210_07937.table1Params`: the concrete parameters of Table 1.
* `Papers.arxiv_2210_07937.reproductionNumber`: the paper's effective reproduction number `R_e`.
-/

namespace Papers.arxiv_2210_07937

/-- Six-compartment state vector indexed by `Fin 6` in the order `(Q, S, L, I, R, T)`. -/
public abbrev State : Type := Fin 6 → ℝ

/-- Standing parameters of the controlled gonorrhoea dynamics model `(3.9b)`.
All 13 parameters are strictly positive, and the immunized birth fraction `f` satisfies
`0 < f < 1`. -/
@[ext]
public structure Params where
  /-- Recruitment rate `σ > 0`. -/
  σ : ℝ
  /-- Passive immunity waning rate `υ > 0`. -/
  υ : ℝ
  /-- Natural mortality rate `μ > 0`. -/
  μ : ℝ
  /-- Treatment rate of the latent class `η > 0`. -/
  η : ℝ
  /-- Disease-induced mortality rate `γ > 0`. -/
  γ : ℝ
  /-- Treatment rate of the infectious class `α > 0`. -/
  α : ℝ
  /-- Progression rate from latent to infectious class `β > 0`. -/
  β : ℝ
  /-- Recovery rate of the treated class `ω > 0`. -/
  ω : ℝ
  /-- Rate at which recovered individuals become susceptible again `δ > 0`. -/
  δ : ℝ
  /-- Infectious transmission / direct-infection rate `θ > 0`. -/
  θ : ℝ
  /-- Control measure applied to the latent class `k₁ > 0`. -/
  k₁ : ℝ
  /-- Control measure applied to the infectious class `k₂ > 0`. -/
  k₂ : ℝ
  /-- Proportion of new recruits entering the passive-immune class `f ∈ (0, 1)`. -/
  f : ℝ
  /-- Positivity of recruitment `σ`. -/
  hσ : 0 < σ
  /-- Positivity of waning rate `υ`. -/
  hυ : 0 < υ
  /-- Positivity of natural mortality `μ`. -/
  hμ : 0 < μ
  /-- Positivity of latent treatment rate `η`. -/
  hη : 0 < η
  /-- Positivity of disease-induced mortality `γ`. -/
  hγ : 0 < γ
  /-- Positivity of infectious treatment rate `α`. -/
  hα : 0 < α
  /-- Positivity of latent progression rate `β`. -/
  hβ : 0 < β
  /-- Positivity of recovery rate `ω`. -/
  hω : 0 < ω
  /-- Positivity of immunity-loss rate `δ`. -/
  hδ : 0 < δ
  /-- Positivity of transmission rate `θ`. -/
  hθ : 0 < θ
  /-- Positivity of latent control `k₁`. -/
  hk₁ : 0 < k₁
  /-- Positivity of infectious control `k₂`. -/
  hk₂ : 0 < k₂
  /-- Positivity of passive-immunity recruitment fraction `f`. -/
  hf₀ : 0 < f
  /-- Upper bound `f < 1` so `(1 - f) > 0` is a genuine proportion. -/
  hf₁ : f < 1

public section

/-- Passive-immune compartment `Q`. -/
abbrev stateQ (x : State) : ℝ := x 0

/-- Susceptible compartment `S`. -/
abbrev stateS (x : State) : ℝ := x 1

/-- Latent compartment `L`. -/
abbrev stateL (x : State) : ℝ := x 2

/-- Infectious compartment `I`. -/
abbrev stateI (x : State) : ℝ := x 3

/-- Recovered compartment `R`. -/
abbrev stateR (x : State) : ℝ := x 4

/-- Treated compartment `T`. -/
abbrev stateT (x : State) : ℝ := x 5

/-- Construct a six-compartment state `(Q, S, L, I, R, T)`. -/
@[expose] def mkState (Q S L I R T : ℝ) : State :=
  fun i => match i with
    | 0 => Q
    | 1 => S
    | 2 => L
    | 3 => I
    | 4 => R
    | 5 => T

/-- Coordinate evaluation of `stateQ` on `mkState`. -/
theorem stateQ_mk (Q S L I R T : ℝ) : stateQ (mkState Q S L I R T) = Q := rfl
/-- Coordinate evaluation of `stateS` on `mkState`. -/
theorem stateS_mk (Q S L I R T : ℝ) : stateS (mkState Q S L I R T) = S := rfl
/-- Coordinate evaluation of `stateL` on `mkState`. -/
theorem stateL_mk (Q S L I R T : ℝ) : stateL (mkState Q S L I R T) = L := rfl
/-- Coordinate evaluation of `stateI` on `mkState`. -/
theorem stateI_mk (Q S L I R T : ℝ) : stateI (mkState Q S L I R T) = I := rfl
/-- Coordinate evaluation of `stateR` on `mkState`. -/
theorem stateR_mk (Q S L I R T : ℝ) : stateR (mkState Q S L I R T) = R := rfl
/-- Coordinate evaluation of `stateT` on `mkState`. -/
theorem stateT_mk (Q S L I R T : ℝ) : stateT (mkState Q S L I R T) = T := rfl

@[simp] theorem mkState_0 (Q S L I R T : ℝ) : mkState Q S L I R T 0 = Q := rfl
@[simp] theorem mkState_1 (Q S L I R T : ℝ) : mkState Q S L I R T 1 = S := rfl
@[simp] theorem mkState_2 (Q S L I R T : ℝ) : mkState Q S L I R T 2 = L := rfl
@[simp] theorem mkState_3 (Q S L I R T : ℝ) : mkState Q S L I R T 3 = I := rfl
@[simp] theorem mkState_4 (Q S L I R T : ℝ) : mkState Q S L I R T 4 = R := rfl
@[simp] theorem mkState_5 (Q S L I R T : ℝ) : mkState Q S L I R T 5 = T := rfl

/-- Total population `N(t) = Q(t) + S(t) + L(t) + I(t) + R(t) + T(t)`. -/
def totalPopulation (x : State) : ℝ :=
  x 0 + x 1 + x 2 + x 3 + x 4 + x 5

theorem totalPopulation_def (x : State) :
    totalPopulation x = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 := by rfl

@[simp] theorem totalPopulation_mk (Q S L I R T : ℝ) :
    totalPopulation (mkState Q S L I R T) = Q + S + L + I + R + T := by
  rw [totalPopulation_def]
  rfl

/-- Non-negative orthant condition for biologically meaningful compartment states. -/
def IsNonnegState (x : State) : Prop := ∀ i : Fin 6, 0 ≤ x i

@[simp] theorem isNonnegState_iff (x : State) :
    IsNonnegState x ↔ ∀ i : Fin 6, 0 ≤ x i := by rfl

/-- Composite exit rate `A₁ = β + μ + η(1 + k₁)` of the latent compartment `L`. -/
def latentExitRate (p : Params) : ℝ := p.β + p.μ + p.η * (1 + p.k₁)

/-- Composite exit rate `A₂ = μ + γ + α(1 + k₂)` of the infectious compartment `I`. -/
def infectiousExitRate (p : Params) : ℝ := p.μ + p.γ + p.α * (1 + p.k₂)

/-- Uncontrolled infectious exit rate shorthand `μ₀ = μ + α + γ`. -/
def paperMu0 (p : Params) : ℝ := p.μ + p.α + p.γ

/-- Uncontrolled latent exit rate shorthand `μ₁ = μ + β + η`. -/
def paperMu1 (p : Params) : ℝ := p.μ + p.β + p.η

/-- Passive-immune exit rate shorthand `μ₂ = μ + υ`. -/
def paperMu2 (p : Params) : ℝ := p.μ + p.υ

/-- Recovered exit rate shorthand `μ₃ = μ + δ`. -/
def paperMu3 (p : Params) : ℝ := p.μ + p.δ

/-- Treated exit rate shorthand `μ₄ = μ + ω`. -/
def paperMu4 (p : Params) : ℝ := p.μ + p.ω

theorem latentExitRate_def (p : Params) :
    latentExitRate p = p.β + p.μ + p.η * (1 + p.k₁) := by rfl

theorem infectiousExitRate_def (p : Params) :
    infectiousExitRate p = p.μ + p.γ + p.α * (1 + p.k₂) := by rfl

theorem paperMu0_def (p : Params) : paperMu0 p = p.μ + p.α + p.γ := by rfl
theorem paperMu1_def (p : Params) : paperMu1 p = p.μ + p.β + p.η := by rfl
theorem paperMu2_def (p : Params) : paperMu2 p = p.μ + p.υ := by rfl
theorem paperMu3_def (p : Params) : paperMu3 p = p.μ + p.δ := by rfl
theorem paperMu4_def (p : Params) : paperMu4 p = p.μ + p.ω := by rfl

/-- Strict positivity of `latentExitRate p`. -/
theorem latentExitRate_pos (p : Params) : 0 < latentExitRate p := by
  rw [latentExitRate_def]
  have h1 : 0 < p.η * (1 + p.k₁) := mul_pos p.hη (by linarith [p.hk₁])
  linarith [p.hβ, p.hμ]

/-- Strict positivity of `infectiousExitRate p`. -/
theorem infectiousExitRate_pos (p : Params) : 0 < infectiousExitRate p := by
  rw [infectiousExitRate_def]
  have h1 : 0 < p.α * (1 + p.k₂) := mul_pos p.hα (by linarith [p.hk₂])
  linarith [p.hμ, p.hγ]

/-- Strict positivity of `paperMu0 p`. -/
theorem paperMu0_pos (p : Params) : 0 < paperMu0 p := by
  rw [paperMu0_def]; linarith [p.hμ, p.hα, p.hγ]

/-- Strict positivity of `paperMu1 p`. -/
theorem paperMu1_pos (p : Params) : 0 < paperMu1 p := by
  rw [paperMu1_def]; linarith [p.hμ, p.hβ, p.hη]

/-- Strict positivity of `paperMu2 p`. -/
theorem paperMu2_pos (p : Params) : 0 < paperMu2 p := by
  rw [paperMu2_def]; linarith [p.hμ, p.hυ]

/-- Strict positivity of `paperMu3 p`. -/
theorem paperMu3_pos (p : Params) : 0 < paperMu3 p := by
  rw [paperMu3_def]; linarith [p.hμ, p.hδ]

/-- Strict positivity of `paperMu4 p`. -/
theorem paperMu4_pos (p : Params) : 0 < paperMu4 p := by
  rw [paperMu4_def]; linarith [p.hμ, p.hω]

/-- Right-hand side of the controlled gonorrhoea ODE system `(3.9b)`:
- `dQ/dt = f σ - υ Q - μ Q`
- `dS/dt = υ Q + (1 - f) σ - θ S (1 - k₂) + δ R - μ S - θ S I`
- `dL/dt = θ S I - β L - μ L - η (1 + k₁) L`
- `dI/dt = β L + θ S (1 - k₂) - ((μ + γ) + α (1 + k₂)) I`
- `dR/dt = ω T - μ R - δ R`
- `dT/dt = η (1 + k₁) L + α (1 + k₂) I - μ T - ω T`. -/
def vectorField (p : Params) (x : State) : State :=
  mkState
    (p.f * p.σ - p.υ * x 0 - p.μ * x 0)
    (p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂)
      + p.δ * x 4 - p.μ * x 1 - p.θ * x 1 * x 3)
    (p.θ * x 1 * x 3 - p.β * x 2 - p.μ * x 2 - p.η * (1 + p.k₁) * x 2)
    (p.β * x 2 + p.θ * x 1 * (1 - p.k₂) - ((p.μ + p.γ) + p.α * (1 + p.k₂)) * x 3)
    (p.ω * x 5 - p.μ * x 4 - p.δ * x 4)
    (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3 - p.μ * x 5 - p.ω * x 5)

@[simp] theorem vectorField_Q (p : Params) (x : State) :
    vectorField p x 0 = p.f * p.σ - p.υ * x 0 - p.μ * x 0 := by rfl

@[simp] theorem vectorField_S (p : Params) (x : State) :
    vectorField p x 1 = p.υ * x 0 + (1 - p.f) * p.σ - p.θ * x 1 * (1 - p.k₂)
      + p.δ * x 4 - p.μ * x 1 - p.θ * x 1 * x 3 := by rfl

@[simp] theorem vectorField_L (p : Params) (x : State) :
    vectorField p x 2 = p.θ * x 1 * x 3 - p.β * x 2 - p.μ * x 2
      - p.η * (1 + p.k₁) * x 2 := by rfl

@[simp] theorem vectorField_I (p : Params) (x : State) :
    vectorField p x 3 = p.β * x 2 + p.θ * x 1 * (1 - p.k₂)
      - ((p.μ + p.γ) + p.α * (1 + p.k₂)) * x 3 := by rfl

@[simp] theorem vectorField_R (p : Params) (x : State) :
    vectorField p x 4 = p.ω * x 5 - p.μ * x 4 - p.δ * x 4 := by rfl

@[simp] theorem vectorField_T (p : Params) (x : State) :
    vectorField p x 5 = p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3
      - p.μ * x 5 - p.ω * x 5 := by rfl

/-- Steady-state (equilibrium) condition for system `(3.9b)`: `vectorField p x = 0`. -/
def IsEquilibrium (p : Params) (x : State) : Prop := vectorField p x = 0

@[simp] theorem isEquilibrium_iff (p : Params) (x : State) :
    IsEquilibrium p x ↔ vectorField p x = 0 := by rfl

/-- A disease-free state has zero latent, infectious, recovered, and treated compartments
`L = I = R = T = 0`. -/
def IsDiseaseFree (x : State) : Prop :=
  x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0

@[simp] theorem isDiseaseFree_iff (x : State) :
    IsDiseaseFree x ↔ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 := by rfl

/-- A differentiable trajectory `x : ℝ → State` solving `dx/dt = vectorField p (x t)` for all
`t : ℝ`. -/
def IsSolution (p : Params) (x : ℝ → State) : Prop :=
  ∀ t : ℝ, HasDerivAt x (vectorField p (x t)) t

@[simp] theorem isSolution_iff (p : Params) (x : ℝ → State) :
    IsSolution p x ↔ ∀ t : ℝ, HasDerivAt x (vectorField p (x t)) t := by rfl

/-- A trajectory `x : ℝ → State` solving `dx/dt = vectorField p (x t)` on `[0, ∞)`. -/
def IsForwardSolution (p : Params) (x : ℝ → State) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt x (vectorField p (x t)) t

@[simp] theorem isForwardSolution_iff (p : Params) (x : ℝ → State) :
    IsForwardSolution p x ↔ ∀ t : ℝ, 0 ≤ t → HasDerivAt x (vectorField p (x t)) t := by rfl

/-- Candidate disease-free equilibrium formula with `(L⁰, I⁰, R⁰, T⁰) = (0, 0, 0, 0)` and
`S⁰ = (υ f σ + (μ + υ)(1 - f) σ) / ((μ + υ)(θ + μ))`. -/
noncomputable def claimedDFE (p : Params) : State :=
  mkState
    (p.f * p.σ / (p.μ + p.υ))
    ((p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) / ((p.μ + p.υ) * (p.θ + p.μ)))
    0 0 0 0

@[simp] theorem claimedDFE_0 (p : Params) :
    claimedDFE p 0 = p.f * p.σ / (p.μ + p.υ) := by rfl

@[simp] theorem claimedDFE_1 (p : Params) :
    claimedDFE p 1 =
      (p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) / ((p.μ + p.υ) * (p.θ + p.μ)) := by rfl

@[simp] theorem claimedDFE_2 (p : Params) : claimedDFE p 2 = 0 := by rfl
@[simp] theorem claimedDFE_3 (p : Params) : claimedDFE p 3 = 0 := by rfl
@[simp] theorem claimedDFE_4 (p : Params) : claimedDFE p 4 = 0 := by rfl
@[simp] theorem claimedDFE_5 (p : Params) : claimedDFE p 5 = 0 := by rfl

/-- The unique genuine equilibrium of `(3.9b)` when `k₂ = 1` and `L = I = R = T = 0`:
`Q⁰ = f σ / (μ + υ)` and `S⁰ = σ (υ f + (μ + υ)(1 - f)) / (μ (μ + υ))`. -/
noncomputable def trueDFEWhenK2One (p : Params) : State :=
  mkState
    (p.f * p.σ / (p.μ + p.υ))
    ((p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) / ((p.μ + p.υ) * p.μ))
    0 0 0 0

@[simp] theorem trueDFEWhenK2One_0 (p : Params) :
    trueDFEWhenK2One p 0 = p.f * p.σ / (p.μ + p.υ) := by rfl

@[simp] theorem trueDFEWhenK2One_1 (p : Params) :
    trueDFEWhenK2One p 1 =
      (p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) / ((p.μ + p.υ) * p.μ) := by rfl

@[simp] theorem trueDFEWhenK2One_2 (p : Params) : trueDFEWhenK2One p 2 = 0 := by rfl
@[simp] theorem trueDFEWhenK2One_3 (p : Params) : trueDFEWhenK2One p 3 = 0 := by rfl
@[simp] theorem trueDFEWhenK2One_4 (p : Params) : trueDFEWhenK2One p 4 = 0 := by rfl
@[simp] theorem trueDFEWhenK2One_5 (p : Params) : trueDFEWhenK2One p 5 = 0 := by rfl

/-- Build a `3 × 3` real matrix from explicit entries (avoids nested `!![...]` under `module`). -/
@[expose] def mat3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
    | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
    | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22

@[simp] theorem mat3_apply (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ) (i j : Fin 3) :
    mat3 a00 a01 a02 a10 a11 a12 a20 a21 a22 i j = match i, j with
      | 0, 0 => a00 | 0, 1 => a01 | 0, 2 => a02
      | 1, 0 => a10 | 1, 1 => a11 | 1, 2 => a12
      | 2, 0 => a20 | 2, 1 => a21 | 2, 2 => a22 := rfl

/-- The next-generation new-infection Jacobian matrix `F` evaluated at susceptible
population `S`. -/
def nextGenF (p : Params) (S : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 0 (p.θ * S) 0 0 0 0 0 0 0

@[simp] theorem nextGenF_apply (p : Params) (S : ℝ) (i j : Fin 3) :
    nextGenF p S i j = mat3 0 (p.θ * S) 0 0 0 0 0 0 0 i j := by rfl

/-- The next-generation transition Jacobian matrix `V` on compartments `(L, I, T)`. -/
def nextGenV (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 (latentExitRate p) 0 0
    (-p.β) (infectiousExitRate p) 0
    (-p.η * (1 + p.k₁)) (-p.α * (1 + p.k₂)) (p.μ + p.ω)

@[simp] theorem nextGenV_apply (p : Params) (i j : Fin 3) :
    nextGenV p i j = mat3 (latentExitRate p) 0 0
      (-p.β) (infectiousExitRate p) 0
      (-p.η * (1 + p.k₁)) (-p.α * (1 + p.k₂)) (p.μ + p.ω) i j := by rfl

/-- The exact inverse `V⁻¹` of the lower-triangular matrix `nextGenV p`. -/
noncomputable def nextGenVInv (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a₁ := latentExitRate p
  let a₂ := infectiousExitRate p
  let a₃ := p.μ + p.ω
  mat3 (1 / a₁) 0 0
    (p.β / (a₁ * a₂)) (1 / a₂) 0
    ((p.η * (1 + p.k₁) * a₂ + p.α * (1 + p.k₂) * p.β) / (a₁ * a₂ * a₃))
    (p.α * (1 + p.k₂) / (a₂ * a₃)) (1 / a₃)

@[simp] theorem nextGenVInv_apply (p : Params) (i j : Fin 3) :
    nextGenVInv p i j = mat3 (1 / latentExitRate p) 0 0
      (p.β / (latentExitRate p * infectiousExitRate p)) (1 / infectiousExitRate p) 0
      ((p.η * (1 + p.k₁) * infectiousExitRate p + p.α * (1 + p.k₂) * p.β) /
        (latentExitRate p * infectiousExitRate p * (p.μ + p.ω)))
      (p.α * (1 + p.k₂) / (infectiousExitRate p * (p.μ + p.ω))) (1 / (p.μ + p.ω)) i j := by rfl

/-- The candidate inverse matrix written in place of `V⁻¹` for `nextGenV p`. -/
noncomputable def claimedVInv (p : Params) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a₁ := latentExitRate p
  let a₂ := infectiousExitRate p
  let a₃ := p.μ + p.ω
  mat3 (1 / a₁) 0 0
    (p.β / (a₁ * a₂)) (1 / a₂) 0
    ((p.α * p.β * (1 + p.k₂) + p.η * (1 + p.k₁)) / (a₁ * a₃))
    (-(p.α * (1 + p.k₂)) / (a₂ * a₃)) (1 / a₃)

@[simp] theorem claimedVInv_apply (p : Params) (i j : Fin 3) :
    claimedVInv p i j = mat3 (1 / latentExitRate p) 0 0
      (p.β / (latentExitRate p * infectiousExitRate p)) (1 / infectiousExitRate p) 0
      ((p.α * p.β * (1 + p.k₂) + p.η * (1 + p.k₁)) / (latentExitRate p * (p.μ + p.ω)))
      (-(p.α * (1 + p.k₂)) / (infectiousExitRate p * (p.μ + p.ω))) (1 / (p.μ + p.ω)) i j := by rfl

/-- The effective reproduction number `R_e = β θ S / (A₁ A₂)` as a function of `S`. -/
noncomputable def reproductionNumber (p : Params) (S : ℝ) : ℝ :=
  p.β * p.θ * S / (latentExitRate p * infectiousExitRate p)

theorem reproductionNumber_def (p : Params) (S : ℝ) :
    reproductionNumber p S = p.β * p.θ * S / (latentExitRate p * infectiousExitRate p) := by rfl

/-- The uncontrolled reproduction number formula
`σ β θ ((μ + υ) - μ f) / (μ μ₀ μ₁ μ₂)`. -/
noncomputable def uncontrolledReproductionNumber (p : Params) : ℝ :=
  p.σ * p.β * p.θ * ((p.μ + p.υ) - p.μ * p.f) /
    (p.μ * paperMu0 p * paperMu1 p * paperMu2 p)

theorem uncontrolledReproductionNumber_def (p : Params) :
    uncontrolledReproductionNumber p =
      p.σ * p.β * p.θ * ((p.μ + p.υ) - p.μ * p.f) /
        (p.μ * paperMu0 p * paperMu1 p * paperMu2 p) := by rfl

/-- Concrete positive parameter witness matching Table 1:
`β = 0.01`, `θ = 0.5`, `μ = 0.2`, `η = 0.1`, `γ = 0.01`, `α = 0.2`, `δ = 0.8`, `υ = 0.4`,
`ω = 0.7`, `σ = 0.4`, `k₁ = 0.5`, `k₂ = 0.8`, `f = 0.91`. -/
noncomputable def table1Params : Params where
  σ := 2 / 5
  υ := 2 / 5
  μ := 1 / 5
  η := 1 / 10
  γ := 1 / 100
  α := 1 / 5
  β := 1 / 100
  ω := 7 / 10
  δ := 4 / 5
  θ := 1 / 2
  k₁ := 1 / 2
  k₂ := 4 / 5
  f := 91 / 100
  hσ := by norm_num
  hυ := by norm_num
  hμ := by norm_num
  hη := by norm_num
  hγ := by norm_num
  hα := by norm_num
  hβ := by norm_num
  hω := by norm_num
  hδ := by norm_num
  hθ := by norm_num
  hk₁ := by norm_num
  hk₂ := by norm_num
  hf₀ := by norm_num
  hf₁ := by norm_num

/-- Rational value of `table1Params.σ`. -/
theorem table1Params_σ : table1Params.σ = 2 / 5 := by rfl
/-- Rational value of `table1Params.υ`. -/
theorem table1Params_υ : table1Params.υ = 2 / 5 := by rfl
/-- Rational value of `table1Params.μ`. -/
theorem table1Params_μ : table1Params.μ = 1 / 5 := by rfl
/-- Rational value of `table1Params.η`. -/
theorem table1Params_η : table1Params.η = 1 / 10 := by rfl
/-- Rational value of `table1Params.γ`. -/
theorem table1Params_γ : table1Params.γ = 1 / 100 := by rfl
/-- Rational value of `table1Params.α`. -/
theorem table1Params_α : table1Params.α = 1 / 5 := by rfl
/-- Rational value of `table1Params.β`. -/
theorem table1Params_β : table1Params.β = 1 / 100 := by rfl
/-- Rational value of `table1Params.ω`. -/
theorem table1Params_ω : table1Params.ω = 7 / 10 := by rfl
/-- Rational value of `table1Params.δ`. -/
theorem table1Params_δ : table1Params.δ = 4 / 5 := by rfl
/-- Rational value of `table1Params.θ`. -/
theorem table1Params_θ : table1Params.θ = 1 / 2 := by rfl
/-- Rational value of `table1Params.k₁`. -/
theorem table1Params_k₁ : table1Params.k₁ = 1 / 2 := by rfl
/-- Rational value of `table1Params.k₂`. -/
theorem table1Params_k₂ : table1Params.k₂ = 4 / 5 := by rfl
/-- Rational value of `table1Params.f`. -/
theorem table1Params_f : table1Params.f = 91 / 100 := by rfl

/-- Standing-hypothesis non-vacuity witness: `Params` is inhabited by a genuine positive parameter
tuple (`table1Params`), which also satisfies `0 < k₂ < 1`. -/
theorem standing_hypotheses_nonvacuous :
    ∃ p : Params, 0 < p.k₂ ∧ p.k₂ < 1 :=
  ⟨table1Params, by norm_num [table1Params_k₂], by norm_num [table1Params_k₂]⟩

/-- The `6 × 6` Jacobian matrix `J` parametrized by `ψ : ℝ`. -/
def paperJacobian (p : Params) (ψ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => -(p.μ + p.υ)
    | 1, 0 => p.υ
    | 1, 1 => -p.μ
    | 1, 3 => -ψ
    | 1, 5 => p.δ
    | 2, 2 => -latentExitRate p
    | 2, 3 => ψ
    | 3, 2 => p.β
    | 3, 3 => -infectiousExitRate p
    | 4, 2 => p.η * (1 + p.k₁)
    | 4, 3 => p.α * (1 + p.k₂)
    | 4, 4 => -(p.μ + p.ω)
    | 5, 4 => p.ω
    | 5, 5 => -(p.μ + p.δ)
    | _, _ => 0

@[simp] theorem paperJacobian_apply (p : Params) (ψ : ℝ) (i j : Fin 6) :
    paperJacobian p ψ i j = match i, j with
      | 0, 0 => -(p.μ + p.υ)
      | 1, 0 => p.υ
      | 1, 1 => -p.μ
      | 1, 3 => -ψ
      | 1, 5 => p.δ
      | 2, 2 => -latentExitRate p
      | 2, 3 => ψ
      | 3, 2 => p.β
      | 3, 3 => -infectiousExitRate p
      | 4, 2 => p.η * (1 + p.k₁)
      | 4, 3 => p.α * (1 + p.k₂)
      | 4, 4 => -(p.μ + p.ω)
      | 5, 4 => p.ω
      | 5, 5 => -(p.μ + p.δ)
      | _, _ => 0 := by rfl

/-- The critical bifurcation parameter `ψ_crit = A₁ A₂ / β` at which the `2 × 2` infectious block
of `paperJacobian p ψ` has determinant zero (equivalently `R_e = 1` with `ψ = θ S`). -/
noncomputable def criticalPsi (p : Params) : ℝ :=
  latentExitRate p * infectiousExitRate p / p.β

/-- The claimed critical bifurcation parameter `ψ_paper = (μ + γ + α(1 + k₂)) / β` omitting
the factor `A₁`. -/
noncomputable def paperClaimedPsi (p : Params) : ℝ :=
  infectiousExitRate p / p.β

theorem criticalPsi_def (p : Params) :
    criticalPsi p = latentExitRate p * infectiousExitRate p / p.β := by rfl

theorem paperClaimedPsi_def (p : Params) :
    paperClaimedPsi p = infectiousExitRate p / p.β := by rfl

end

end Papers.arxiv_2210_07937
