module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Joseph Baader, Philipp Althaus,
   André Bardow, Manuel Dahmen, "Demand Response for Flat Nonlinear MIMO Processes using Dynamic
   Ramping Constraints", arXiv:2205.14598, https://arxiv.org/abs/2205.14598, DOI:
   https://doi.org/10.1016/j.compchemeng.2023.108171. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2205_14598.Defs

/-!
# Reactor-Separator Process Carriers, Kinetics, and ODE Vector Field

Physical parameter structures, Table S1 and simulation parameter sets, Table S4 state/input box
bounds, flash vapor–liquid equilibrium laws, Arrhenius reaction rates, and the 6-state CSTR–flash
ODE vector field `(S8)`–`(S13)` for Baader, Althaus, Bardow, and Dahmen, *Demand Response for Flat
Nonlinear MIMO Processes using Dynamic Ramping Constraints* (`arXiv:2205.14598v1`), proved under
standard Lean axioms.

## Main declarations

- **Physical parameters & bounds**: `Papers.«arxiv-2205.14598».ReactorProcess`,
  `Papers.«arxiv-2205.14598».tableS1Process`, `Papers.«arxiv-2205.14598».caseStudySimProcess`,
  `Papers.«arxiv-2205.14598».ReactorBounds`, `Papers.«arxiv-2205.14598».tableS4Bounds`,
  `Papers.«arxiv-2205.14598».cA2Nom`, `Papers.«arxiv-2205.14598».cA2Nom_def`,
  `Papers.«arxiv-2205.14598».cB2Nom`, `Papers.«arxiv-2205.14598».cB2Nom_def`,
  `Papers.«arxiv-2205.14598».T2Nom`, `Papers.«arxiv-2205.14598».T2Nom_def`,
  `Papers.«arxiv-2205.14598».ρNom`, `Papers.«arxiv-2205.14598».ρNom_def`.
- **Vapor equilibrium, Arrhenius kinetics & 6-state ODE `(S8)`–`(S13)`**:
  `Papers.«arxiv-2205.14598».flashDenom`, `Papers.«arxiv-2205.14598».vaporCAv`,
  `Papers.«arxiv-2205.14598».vaporCBv`, `Papers.«arxiv-2205.14598».reactionRate₁`,
  `Papers.«arxiv-2205.14598».reactionRate₂`, `Papers.«arxiv-2205.14598».reactorRHS`.

## Source correspondence

- `ms.tex`: reactor-separator process overview (`ll. 549–572`) and
  nominal product-stream specifications (`ll. 564, 591`).
- `supplement.tex`: CSTR–flash component and energy balances
  `(S8)`–`(S13)` (`ll. 216–241`), Table S1 (`ll. 244–271`), and Table S4 (`ll. 326–342`).
-/

public section

namespace Papers.arxiv_2205_14598

open Set

/-- Physical constants of the CSTR–flash reactor-separator process (`supplement.tex`, Table S1). -/
@[ext]
structure ReactorProcess where
  /-- Reactor volume `V₁` (`m³`). -/ V₁ : ℝ
  /-- Flash volume `V₂` (`m³`). -/ V₂ : ℝ
  /-- Feed concentration `c_{A0}`. -/ cA0 : ℝ
  /-- Feed concentration `c_{B0}`. -/ cB0 : ℝ
  /-- Rate constant `k₁` (`1/h`). -/ k₁ : ℝ
  /-- Rate constant `k₂` (`1/h`). -/ k₂ : ℝ
  /-- Activation energy `E₁` (`kJ/kmol`). -/ E₁ : ℝ
  /-- Activation energy `E₂` (`kJ/kmol`). -/ E₂ : ℝ
  /-- Gas constant `R` (`kJ/(kmol·K)`). -/ R : ℝ
  /-- Feed temperature `T₀` (`K`). -/ T₀ : ℝ
  /-- Reaction enthalpy `ΔH₁` (`kJ/kg`). -/ ΔH₁ : ℝ
  /-- Reaction enthalpy `ΔH₂` (`kJ/kg`). -/ ΔH₂ : ℝ
  /-- Heat capacity `Cp` (`kJ/(kg·K)`). -/ Cp : ℝ
  /-- Density `ϱF` (`kg/m³`). -/ ϱF : ℝ
  /-- Relative volatility `α_A`. -/ αA : ℝ
  /-- Relative volatility `α_B`. -/ αB : ℝ
  /-- Relative volatility `α_C`. -/ αC : ℝ
  /-- Vaporization enthalpy `ΔH_V` (`kJ/kg`). -/ ΔHV : ℝ

/-- Literal parameter values from Table S1 (`supplement.tex`, lines 244–271). -/
def tableS1Process : ReactorProcess :=
  ⟨30, 30, 1, 0, 3.21e6, 3.21e6, 5e4, 6e4, 8.314, 300, -261, -304, 4.2, 1000, 0.5, 0.25, 1, 7.2e4⟩

theorem tableS1Process_def :
    tableS1Process = ⟨30, 30, 1, 0, 3.21e6, 3.21e6, 5e4, 6e4, 8.314, 300,
      -261, -304, 4.2, 1000, 0.5, 0.25, 1, 7.2e4⟩ := by rfl

/-- Case-study simulation parameters matching steady-state `(P_s)` and ramping figures
(`k₁ = k₂ = 3.21 × 10⁵ 1/h`, `α_A = 2`, `α_B = 4`, `α_C = 1`). -/
def caseStudySimProcess : ReactorProcess :=
  ⟨30, 30, 1, 0, 3.21e5, 3.21e5, 5e4, 6e4, 8.314, 300, -261, -304, 4.2, 1000, 2, 4, 1, 7.2e4⟩

theorem caseStudySimProcess_def :
    caseStudySimProcess = ⟨30, 30, 1, 0, 3.21e5, 3.21e5, 5e4, 6e4, 8.314, 300,
      -261, -304, 4.2, 1000, 2, 4, 1, 7.2e4⟩ := by rfl

/-- Box bounds on states `(cA1, cB1, T1)`, inputs `(FB, Fp, Q1, Q2)`, and `ρ` (Table S4). -/
@[ext]
structure ReactorBounds where
  /-- Lower bound on `c_{A1}`. -/ cA1Min : ℝ
  /-- Upper bound on `c_{A1}`. -/ cA1Max : ℝ
  /-- Lower bound on `c_{B1}`. -/ cB1Min : ℝ
  /-- Upper bound on `c_{B1}`. -/ cB1Max : ℝ
  /-- Lower bound on `T₁` (`K`). -/ T1Min : ℝ
  /-- Upper bound on `T₁` (`K`). -/ T1Max : ℝ
  /-- Lower bound on `F_B` (`m³/h`). -/ FBMin : ℝ
  /-- Upper bound on `F_B` (`m³/h`). -/ FBMax : ℝ
  /-- Lower bound on `F_p` (`m³/h`). -/ FpMin : ℝ
  /-- Upper bound on `F_p` (`m³/h`). -/ FpMax : ℝ
  /-- Lower bound on `Q₁` (`kJ/h`). -/ Q1Min : ℝ
  /-- Upper bound on `Q₁` (`kJ/h`). -/ Q1Max : ℝ
  /-- Lower bound on `Q₂` (`kJ/h`). -/ Q2Min : ℝ
  /-- Upper bound on `Q₂` (`kJ/h`). -/ Q2Max : ℝ
  /-- Lower bound on `ρ` (`m³/h`). -/ ρMin : ℝ
  /-- Upper bound on `ρ` (`m³/h`). -/ ρMax : ℝ

/-- Membership of `(x, u, ρ)` in `b : ReactorBounds`. -/
def ReactorBounds.Contains (b : ReactorBounds) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) : Prop :=
  x 0 ∈ Set.Icc b.cA1Min b.cA1Max ∧ x 1 ∈ Set.Icc b.cB1Min b.cB1Max ∧
  x 2 ∈ Set.Icc b.T1Min b.T1Max ∧ u 0 ∈ Set.Icc b.FBMin b.FBMax ∧
  u 1 ∈ Set.Icc b.FpMin b.FpMax ∧ u 2 ∈ Set.Icc b.Q1Min b.Q1Max ∧
  u 3 ∈ Set.Icc b.Q2Min b.Q2Max ∧ ρ ∈ Set.Icc b.ρMin b.ρMax

theorem ReactorBounds.contains_def (b : ReactorBounds) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    b.Contains x u ρ = (x 0 ∈ Set.Icc b.cA1Min b.cA1Max ∧
      x 1 ∈ Set.Icc b.cB1Min b.cB1Max ∧ x 2 ∈ Set.Icc b.T1Min b.T1Max ∧
      u 0 ∈ Set.Icc b.FBMin b.FBMax ∧ u 1 ∈ Set.Icc b.FpMin b.FpMax ∧
      u 2 ∈ Set.Icc b.Q1Min b.Q1Max ∧ u 3 ∈ Set.Icc b.Q2Min b.Q2Max ∧
      ρ ∈ Set.Icc b.ρMin b.ρMax) := by rfl

@[simp, grind =]
theorem ReactorBounds.contains_iff {b : ReactorBounds} {x : Fin 6 → ℝ} {u : Fin 4 → ℝ} {ρ : ℝ} :
    b.Contains x u ρ ↔ x 0 ∈ Set.Icc b.cA1Min b.cA1Max ∧
      x 1 ∈ Set.Icc b.cB1Min b.cB1Max ∧ x 2 ∈ Set.Icc b.T1Min b.T1Max ∧
      u 0 ∈ Set.Icc b.FBMin b.FBMax ∧ u 1 ∈ Set.Icc b.FpMin b.FpMax ∧
      u 2 ∈ Set.Icc b.Q1Min b.Q1Max ∧ u 3 ∈ Set.Icc b.Q2Min b.Q2Max ∧
      ρ ∈ Set.Icc b.ρMin b.ρMax := Iff.rfl

/-- Concrete state, input, and production-rate bounds from Table S4 (`supplement.tex:326–342`). -/
def tableS4Bounds : ReactorBounds :=
  ⟨0, 1, 0, 1, 410, 460, 0, 20, 0, 8, 0, 1e7, 0, 4e6, 4.2, 6.3⟩

theorem tableS4Bounds_def :
    tableS4Bounds = ⟨0, 1, 0, 1, 410, 460, 0, 20, 0, 8, 0, 1e7, 0, 4e6, 4.2, 6.3⟩ := by rfl

/-- Vapor–liquid equilibrium denominator `α_A c_{A2} + α_B c_{B2} + α_C (1 - c_{A2} - c_{B2})`. -/
def flashDenom (p : ReactorProcess) (cA2 cB2 : ℝ) : ℝ :=
  p.αA * cA2 + p.αB * cB2 + p.αC * (1 - cA2 - cB2)

theorem flashDenom_def (p : ReactorProcess) (cA2 cB2 : ℝ) :
    flashDenom p cA2 cB2 = p.αA * cA2 + p.αB * cB2 + p.αC * (1 - cA2 - cB2) := by rfl

/-- Vapor-phase equilibrium concentration `c_{Av}` leaving the flash unit (`(S11)`). -/
noncomputable def vaporCAv (p : ReactorProcess) (cA2 cB2 : ℝ) : ℝ :=
  p.αA * cA2 / flashDenom p cA2 cB2

theorem vaporCAv_def (p : ReactorProcess) (cA2 cB2 : ℝ) :
    vaporCAv p cA2 cB2 = p.αA * cA2 / flashDenom p cA2 cB2 := by rfl

/-- Vapor-phase equilibrium concentration `c_{Bv}` leaving the flash unit (`(S12)`). -/
noncomputable def vaporCBv (p : ReactorProcess) (cA2 cB2 : ℝ) : ℝ :=
  p.αB * cB2 / flashDenom p cA2 cB2

theorem vaporCBv_def (p : ReactorProcess) (cA2 cB2 : ℝ) :
    vaporCBv p cA2 cB2 = p.αB * cB2 / flashDenom p cA2 cB2 := by rfl

/-- Arrhenius reaction rate `k₁ c_{A1} exp(-E₁ / (R T₁))` (`(S8)`–`(S10)`). -/
noncomputable def reactionRate₁ (p : ReactorProcess) (cA1 T1 : ℝ) : ℝ :=
  p.k₁ * cA1 * Real.exp (-p.E₁ / (p.R * T1))

theorem reactionRate₁_def (p : ReactorProcess) (cA1 T1 : ℝ) :
    reactionRate₁ p cA1 T1 = p.k₁ * cA1 * Real.exp (-p.E₁ / (p.R * T1)) := by rfl

/-- Arrhenius reaction rate `k₂ c_{B1} exp(-E₂ / (R T₁))` (`(S9)`–`(S10)`). -/
noncomputable def reactionRate₂ (p : ReactorProcess) (cB1 T1 : ℝ) : ℝ :=
  p.k₂ * cB1 * Real.exp (-p.E₂ / (p.R * T1))

theorem reactionRate₂_def (p : ReactorProcess) (cB1 T1 : ℝ) :
    reactionRate₂ p cB1 T1 = p.k₂ * cB1 * Real.exp (-p.E₂ / (p.R * T1)) := by rfl

/-- Right-hand side `f(x, u, ρ)` of the 6-state ODE `(S8)`–`(S13)` with state
`x = ![cA1, cB1, T1, cA2, cB2, T2]`, input `u = ![FB, Fp, Q1, Q2]`, and production rate `ρ`. -/
noncomputable def reactorRHS (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    Fin 6 → ℝ :=
  let r1 := reactionRate₁ p (x 0) (x 2)
  let r2 := reactionRate₂ p (x 1) (x 2)
  ![(ρ + u 1) / p.V₁ * (p.cA0 - x 0) + (u 0 - u 1) / p.V₁ * (x 3 - x 0) - r1,
    (ρ + u 1) / p.V₁ * (p.cB0 - x 1) + (u 0 - u 1) / p.V₁ * (x 4 - x 1) + r1 - r2,
    (ρ + u 1) / p.V₁ * (p.T₀ - x 2) + (u 0 - u 1) / p.V₁ * (x 5 - x 2) -
      p.ΔH₁ / p.Cp * r1 - p.ΔH₂ / p.Cp * r2 + u 2 / (p.ϱF * p.Cp * p.V₁),
    (ρ + u 0) / p.V₂ * (x 0 - x 3) - ρ / p.V₂ * (vaporCAv p (x 3) (x 4) - x 3),
    (ρ + u 0) / p.V₂ * (x 1 - x 4) - ρ / p.V₂ * (vaporCBv p (x 3) (x 4) - x 4),
    (ρ + u 0) / p.V₂ * (x 2 - x 5) - p.ΔHV * (ρ / (p.ϱF * p.Cp * p.V₂)) +
      u 3 / (p.ϱF * p.Cp * p.V₂)]

theorem reactorRHS_def (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ =
      ![(ρ + u 1) / p.V₁ * (p.cA0 - x 0) + (u 0 - u 1) / p.V₁ * (x 3 - x 0) -
          reactionRate₁ p (x 0) (x 2),
        (ρ + u 1) / p.V₁ * (p.cB0 - x 1) + (u 0 - u 1) / p.V₁ * (x 4 - x 1) +
          reactionRate₁ p (x 0) (x 2) - reactionRate₂ p (x 1) (x 2),
        (ρ + u 1) / p.V₁ * (p.T₀ - x 2) + (u 0 - u 1) / p.V₁ * (x 5 - x 2) -
          p.ΔH₁ / p.Cp * reactionRate₁ p (x 0) (x 2) -
          p.ΔH₂ / p.Cp * reactionRate₂ p (x 1) (x 2) + u 2 / (p.ϱF * p.Cp * p.V₁),
        (ρ + u 0) / p.V₂ * (x 0 - x 3) - ρ / p.V₂ * (vaporCAv p (x 3) (x 4) - x 3),
        (ρ + u 0) / p.V₂ * (x 1 - x 4) - ρ / p.V₂ * (vaporCBv p (x 3) (x 4) - x 4),
        (ρ + u 0) / p.V₂ * (x 2 - x 5) - p.ΔHV * (ρ / (p.ϱF * p.Cp * p.V₂)) +
          u 3 / (p.ϱF * p.Cp * p.V₂)] := by rfl

@[simp, grind =]
theorem reactorRHS_apply_zero (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 0 = (ρ + u 1) / p.V₁ * (p.cA0 - x 0) +
      (u 0 - u 1) / p.V₁ * (x 3 - x 0) - reactionRate₁ p (x 0) (x 2) := by rfl

@[simp, grind =]
theorem reactorRHS_apply_one (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 1 = (ρ + u 1) / p.V₁ * (p.cB0 - x 1) +
      (u 0 - u 1) / p.V₁ * (x 4 - x 1) + reactionRate₁ p (x 0) (x 2) -
      reactionRate₂ p (x 1) (x 2) := by rfl

@[simp, grind =]
theorem reactorRHS_apply_two (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 2 = (ρ + u 1) / p.V₁ * (p.T₀ - x 2) +
      (u 0 - u 1) / p.V₁ * (x 5 - x 2) - p.ΔH₁ / p.Cp * reactionRate₁ p (x 0) (x 2) -
      p.ΔH₂ / p.Cp * reactionRate₂ p (x 1) (x 2) + u 2 / (p.ϱF * p.Cp * p.V₁) := by rfl

@[simp, grind =]
theorem reactorRHS_apply_three (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 3 = (ρ + u 0) / p.V₂ * (x 0 - x 3) -
      ρ / p.V₂ * (vaporCAv p (x 3) (x 4) - x 3) := by rfl

@[simp, grind =]
theorem reactorRHS_apply_four (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 4 = (ρ + u 0) / p.V₂ * (x 1 - x 4) -
      ρ / p.V₂ * (vaporCBv p (x 3) (x 4) - x 4) := by rfl

@[simp, grind =]
theorem reactorRHS_apply_five (p : ReactorProcess) (x : Fin 6 → ℝ) (u : Fin 4 → ℝ) (ρ : ℝ) :
    reactorRHS p x u ρ 5 = (ρ + u 0) / p.V₂ * (x 2 - x 5) -
      p.ΔHV * (ρ / (p.ϱF * p.Cp * p.V₂)) + u 3 / (p.ϱF * p.Cp * p.V₂) := by rfl

/-- Nominal flash concentration of component `A` (`ms.tex`, line 591). -/
def cA2Nom : ℝ := 0.4539

theorem cA2Nom_def : cA2Nom = 0.4539 := by rfl

/-- Nominal flash concentration of component `B` (`ms.tex`, line 591). -/
def cB2Nom : ℝ := 0.4610

theorem cB2Nom_def : cB2Nom = 0.4610 := by rfl

/-- Nominal flash temperature in Kelvin (`ms.tex`, line 591). -/
def T2Nom : ℝ := 455

theorem T2Nom_def : T2Nom = 455 := by rfl

/-- Nominal production rate `ρ^{\mathrm{nom}} = 5.25 m³/h` (`ms.tex` line 564 and Table S4). -/
def ρNom : ℝ := 5.25

theorem ρNom_def : ρNom = 5.25 := by rfl

end Papers.arxiv_2205_14598

end
