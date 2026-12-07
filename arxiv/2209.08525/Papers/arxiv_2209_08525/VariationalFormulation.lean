module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Two-Field Variational Formulations for MCV and Guyer-Krumhansl Heat Conduction

This module formalizes under standard Lean axioms Sections 1 and 2.1 of Balázs Tóth, Zsombor
Molnár, and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the
refined theories of thermodynamics* (`arXiv:2209.08525v2`). It covers the classical algebraic
constitutive equations, the strong one-dimensional energy balance and constitutive PDEs for the
Maxwell--Cattaneo--Vernotte (MCV) and Guyer--Krumhansl (GK) heat conduction models, genuine
first-order Sobolev (`TauCeti.W1p`) and square-integrable (`MeasureTheory.Lp`) carriers on
`(0, \ell)`, a reusable primitive-to-`SobolevH1` lifting bridge, and the strong-to-weak and
weak-to-strong equivalence theorems for both two-field mixed variational formulations.

## Main declarations

* Classical constitutive equations: `IsFourierConstitutive`, `IsDynamicPressureConstitutive`,
  `IsHookeConstitutive`.
* Strong 1D PDE formulations and hierarchy: `IsEnergyBalanceOn`, `IsGKConstitutiveOn`,
  `IsMCVConstitutiveOn`, `isGKConstitutiveOn_zero_iff_isMCVConstitutiveOn`,
  `isMCVConstitutiveOn_zero_iff_isFourierConstitutive`, `fourier_elimination_parabolic_heat`.
* Boundary and initial conditions: `HasDirichletTempBC`, `HasNeumannFluxBC`,
  `HasInitialConditions`.
* Sobolev/L² carriers and primitive lift: `omegaOpen`, `SobolevH1`, `LebesgueL2`, `leftTraceL`,
  `rightTraceL`, `homogLeftDirichletSubmodule`, `omegaL2Inner`, `mkSobolevH1OfPrimitive`,
  `continuousOnToLebesgueL2`, `contDiffOnToSobolevH1`.
* MCV two-field variational formulation: `mcvVarEq1`, `mcvVarEq2`,
  `strong_implies_mcv_variational`, `mcv_variational_iff_strong`.
* GK two-field variational formulation and source discrepancy: `gkVarEq1`, `gkVarEq2Literal`,
  `gkVarEq2`, `exists_strong_gk_counterexample_gkVarEq2Literal`,
  `rock_params_counterexample_gkVarEq2Literal`, `strong_implies_gk_variational`,
  `gk_variational_iff_strong`, `gkVarEq2_zero_iff_mcvVarEq2`, `gkVarEq2_homog_rhs`.

## Source correspondence

* Eq. (1): `IsFourierConstitutive`, `IsDynamicPressureConstitutive`, `IsHookeConstitutive`.
* Eq. (2): `IsGKConstitutiveOn` (and `\kappa = 0` specialization `IsMCVConstitutiveOn`).
* Eq. (3): `IsEnergyBalanceOn`.
* Eqs. (4), (5), (6): `HasDirichletTempBC`, `HasNeumannFluxBC`, `HasInitialConditions`.
* Eqs. (7), (8): `mcvVarEq1`, `mcvVarEq2`,
  `strong_implies_mcv_variational`, `mcv_variational_iff_strong`.
* Eqs. (9), (10): `gkVarEq1`, `gkVarEq2Literal`, `gkVarEq2`,
  `strong_implies_gk_variational`, `gk_variational_iff_strong`.

## Formalization Notes

* In Eq. (10) of `arXiv:2209.08525v2`, integrating `-\int_\Omega \kappa^2 q'' v` by
  parts yields `-\kappa^2 (q'(\ell) v(\ell) - q'(0) v(0)) + \int_\Omega \kappa^2 q' v'`, so
  moving the boundary term to the right-hand side introduces a factor `\kappa^2`:
  `\kappa^2 (q'(\ell) v(\ell) - q'(0) v(0))`. The printed equation Eq. (10) omits this
  `\kappa^2` factor (`gkVarEq2Literal`), which fails whenever `\kappa^2 \ne 1` as demonstrated by
  `exists_strong_gk_counterexample_gkVarEq2Literal` and
  `rock_params_counterexample_gkVarEq2Literal`. The repaired form `gkVarEq2` restores exact
  strong-to-weak equivalence (`gk_variational_iff_strong`) and reduces to `mcvVarEq2` at
  `\kappa = 0` (`gkVarEq2_zero_iff_mcvVarEq2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 1: Classical Constitutive Laws and Strong 1D PDE Formulations -/

/-- Classical Fourier heat conduction constitutive law `q(t, x) = -\lambda \partial_x T(t, x)`
at `(t, x)`, guarded by explicit spatial differentiability of `T t` at `x`. -/
def IsFourierConstitutive (lam : ℝ) (T q : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (T t) x ∧ q t x = -lam * deriv (T t) x

/-- Definitional unfolding lemma for `IsFourierConstitutive`. -/
theorem isFourierConstitutive_def (lam : ℝ) (T q : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsFourierConstitutive lam T q t x ↔
      DifferentiableAt ℝ (T t) x ∧ q t x = -lam * deriv (T t) x := Iff.rfl

/-- Characterization of `IsFourierConstitutive`. -/
@[grind =]
theorem isFourierConstitutive_iff (lam : ℝ) (T q : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsFourierConstitutive lam T q t x ↔
      DifferentiableAt ℝ (T t) x ∧ q t x = -lam * deriv (T t) x := Iff.rfl

/-- Classical Navier--Stokes dynamic pressure constitutive law
`\Pi(t, x) = -\nu \partial_x v(t, x)` at `(t, x)`, guarded by spatial differentiability. -/
def IsDynamicPressureConstitutive (ν : ℝ) (v pDyn : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  DifferentiableAt ℝ (v t) x ∧ pDyn t x = -ν * deriv (v t) x

/-- Definitional unfolding lemma for `IsDynamicPressureConstitutive`. -/
theorem isDynamicPressureConstitutive_def (ν : ℝ) (v pDyn : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsDynamicPressureConstitutive ν v pDyn t x ↔
      DifferentiableAt ℝ (v t) x ∧ pDyn t x = -ν * deriv (v t) x := Iff.rfl

/-- Characterization of `IsDynamicPressureConstitutive`. -/
@[grind =]
theorem isDynamicPressureConstitutive_iff (ν : ℝ) (v pDyn : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsDynamicPressureConstitutive ν v pDyn t x ↔
      DifferentiableAt ℝ (v t) x ∧ pDyn t x = -ν * deriv (v t) x := Iff.rfl

/-- Classical Hooke linear elasticity constitutive law `\sigma(t, x) = E \varepsilon(t, x)`
at `(t, x)`. -/
def IsHookeConstitutive (E : ℝ) (ε σ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop := σ t x = E * ε t x

/-- Definitional unfolding lemma for `IsHookeConstitutive`. -/
theorem isHookeConstitutive_def (E : ℝ) (ε σ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsHookeConstitutive E ε σ t x ↔ σ t x = E * ε t x := Iff.rfl

/-- Characterization of `IsHookeConstitutive`. -/
@[simp, grind =]
theorem isHookeConstitutive_iff (E : ℝ) (ε σ : ℝ → ℝ → ℝ) (t x : ℝ) :
    IsHookeConstitutive E ε σ t x ↔ σ t x = E * ε t x := Iff.rfl

/-- Strong 1D balance of internal energy `\rho c_V \partial_t T + \partial_x q = 0` on
`\Omega = (0, \ell)` at time `t`, guarded by time differentiability of `T` and spatial
differentiability of `q t`. -/
def IsEnergyBalanceOn (ρ cV ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t ∧ DifferentiableAt ℝ (q t) x ∧
    ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x = 0

/-- Definitional unfolding lemma for `IsEnergyBalanceOn`. -/
theorem isEnergyBalanceOn_def (ρ cV ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsEnergyBalanceOn ρ cV ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t ∧ DifferentiableAt ℝ (q t) x ∧
        ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x = 0 := Iff.rfl

/-- Characterization of `IsEnergyBalanceOn`. -/
@[grind =]
theorem isEnergyBalanceOn_iff (ρ cV ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsEnergyBalanceOn ρ cV ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t ∧ DifferentiableAt ℝ (q t) x ∧
        ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x = 0 := Iff.rfl

/-- Strong 1D Guyer--Krumhansl constitutive PDE
`\tau \partial_t q + q + \lambda \partial_x T - \kappa^2 \partial_{xx} q = 0` on
`\Omega = (0, \ell)` at time `t`, guarded by the required differentiability conditions. -/
def IsGKConstitutiveOn (τ lam κ ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
    DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (deriv (q t)) x ∧
    τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
      κ ^ 2 * deriv (deriv (q t)) x = 0

/-- Definitional unfolding lemma for `IsGKConstitutiveOn`. -/
theorem isGKConstitutiveOn_def (τ lam κ ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsGKConstitutiveOn τ lam κ ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
        DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (deriv (q t)) x ∧
        τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
          κ ^ 2 * deriv (deriv (q t)) x = 0 := Iff.rfl

/-- Characterization of `IsGKConstitutiveOn`. -/
@[grind =]
theorem isGKConstitutiveOn_iff (τ lam κ ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsGKConstitutiveOn τ lam κ ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
        DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (deriv (q t)) x ∧
        τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
          κ ^ 2 * deriv (deriv (q t)) x = 0 := Iff.rfl

/-- Strong 1D Maxwell--Cattaneo--Vernotte constitutive PDE
`\tau \partial_t q + q + \lambda \partial_x T = 0` on `\Omega = (0, \ell)` at time `t`. -/
def IsMCVConstitutiveOn (τ lam ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
    τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x = 0

/-- Definitional unfolding lemma for `IsMCVConstitutiveOn`. -/
theorem isMCVConstitutiveOn_def (τ lam ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsMCVConstitutiveOn τ lam ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
        τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x = 0 := Iff.rfl

/-- Characterization of `IsMCVConstitutiveOn`. -/
@[grind =]
theorem isMCVConstitutiveOn_iff (τ lam ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (t : ℝ) :
    IsMCVConstitutiveOn τ lam ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t ∧ DifferentiableAt ℝ (T t) x ∧
        τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x = 0 := Iff.rfl

/-- When `q t` is twice differentiable on `(0, \ell)`, the `\kappa = 0` Guyer--Krumhansl
constitutive PDE is equivalent to the Maxwell--Cattaneo--Vernotte constitutive PDE. -/
theorem isGKConstitutiveOn_zero_iff_isMCVConstitutiveOn
    {τ lam ℓ : ℝ} {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hq : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (q t) x ∧ DifferentiableAt ℝ (deriv (q t)) x) :
    IsGKConstitutiveOn τ lam 0 ℓ T q t ↔ IsMCVConstitutiveOn τ lam ℓ T q t := by
  simp only [isGKConstitutiveOn_iff, isMCVConstitutiveOn_iff, sq, mul_zero, zero_mul, sub_zero]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨hqt, hTt, _, _, heq⟩ := h x hx; exact ⟨hqt, hTt, heq⟩
  · obtain ⟨hqt, hTt, heq⟩ := h x hx; obtain ⟨hqx, hqxx⟩ := hq x hx
    exact ⟨hqt, hTt, hqx, hqxx, heq⟩

/-- Specialization of `isGKConstitutiveOn_zero_iff_isMCVConstitutiveOn` when `q t` is `C^2` on
`(0, \ell)`. -/
theorem isGKConstitutiveOn_zero_iff_isMCVConstitutiveOn_of_contDiffOn
    {τ lam ℓ : ℝ} {T q : ℝ → ℝ → ℝ} {t : ℝ} (hq : ContDiffOn ℝ 2 (q t) (Set.Ioo 0 ℓ)) :
    IsGKConstitutiveOn τ lam 0 ℓ T q t ↔ IsMCVConstitutiveOn τ lam ℓ T q t := by
  apply isGKConstitutiveOn_zero_iff_isMCVConstitutiveOn
  intro x hx
  have hderiv : ContDiffOn ℝ 1 (deriv (q t)) (Set.Ioo 0 ℓ) :=
    hq.deriv_of_isOpen isOpen_Ioo (by norm_num)
  exact ⟨(hq.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx),
    (hderiv.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)⟩

/-- Setting `\tau = 0` in the MCV constitutive law implies Fourier's law on `(0, \ell)`. -/
theorem IsMCVConstitutiveOn.isFourierConstitutive_of_tau_eq_zero
    {lam ℓ : ℝ} {T q : ℝ → ℝ → ℝ} {t : ℝ} (h : IsMCVConstitutiveOn 0 lam ℓ T q t) :
    ∀ x ∈ Set.Ioo 0 ℓ, IsFourierConstitutive lam T q t x := fun x hx ↦
  let ⟨_, hTt, heq⟩ := (isMCVConstitutiveOn_iff 0 lam ℓ T q t).mp h x hx
  ⟨hTt, by linarith⟩

/-- For a field `q` time-differentiable at `t` on `(0, \ell)`, the `\tau = 0` MCV constitutive
law is equivalent to Fourier's law on `(0, \ell)`. -/
theorem isMCVConstitutiveOn_zero_iff_isFourierConstitutive
    {lam ℓ : ℝ} {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hqt : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    IsMCVConstitutiveOn 0 lam ℓ T q t ↔
      ∀ x ∈ Set.Ioo 0 ℓ, IsFourierConstitutive lam T q t x := by
  refine ⟨fun h ↦ h.isFourierConstitutive_of_tau_eq_zero, fun h x hx ↦ ?_⟩
  obtain ⟨hTt, heq⟩ := (isFourierConstitutive_iff lam T q t x).mp (h x hx)
  exact ⟨hqt x hx, hTt, by linarith⟩

/-- Eliminating the heat flux `q` between energy balance and Fourier's law yields the classical
parabolic heat equation `\rho c_V \partial_t T - \lambda \partial_{xx} T = 0` on `(0, \ell)`. -/
theorem fourier_elimination_parabolic_heat
    {ρ cV lam ℓ : ℝ} {T q : ℝ → ℝ → ℝ} {t x : ℝ}
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hfourier : ∀ y ∈ Set.Ioo 0 ℓ, IsFourierConstitutive lam T q t y)
    (hx : x ∈ Set.Ioo 0 ℓ) (hTxx : DifferentiableAt ℝ (deriv (T t)) x) :
    ρ * cV * deriv (fun s ↦ T s x) t - lam * deriv (deriv (T t)) x = 0 := by
  obtain ⟨_, _, heq⟩ := (isEnergyBalanceOn_iff ρ cV ℓ T q t).mp heb x hx
  have hev : q t =ᶠ[nhds x] fun y ↦ -lam * deriv (T t) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((isFourierConstitutive_iff lam T q t y).mp (hfourier y hy)).2
  have hderiv : deriv (q t) x = -lam * deriv (deriv (T t)) x := by
    rw [hev.deriv_eq, deriv_const_mul _ hTxx]
  linarith

/-- Dirichlet temperature boundary condition `T(t, 0) = \tilde{T}(t)` at `x = 0`. -/
def HasDirichletTempBC (T : ℝ → ℝ → ℝ) (T_tilde : ℝ → ℝ) (t : ℝ) : Prop := T t 0 = T_tilde t

/-- Definitional unfolding lemma for `HasDirichletTempBC`. -/
theorem hasDirichletTempBC_def (T : ℝ → ℝ → ℝ) (T_tilde : ℝ → ℝ) (t : ℝ) :
    HasDirichletTempBC T T_tilde t ↔ T t 0 = T_tilde t := Iff.rfl

/-- Characterization of `HasDirichletTempBC`. -/
@[simp, grind =]
theorem hasDirichletTempBC_iff (T : ℝ → ℝ → ℝ) (T_tilde : ℝ → ℝ) (t : ℝ) :
    HasDirichletTempBC T T_tilde t ↔ T t 0 = T_tilde t := Iff.rfl

/-- Neumann heat-flux boundary condition `q(t, \ell) = \tilde{q}(t)` at `x = \ell`. -/
def HasNeumannFluxBC (ℓ : ℝ) (q : ℝ → ℝ → ℝ) (q_tilde : ℝ → ℝ) (t : ℝ) : Prop :=
  q t ℓ = q_tilde t

/-- Definitional unfolding lemma for `HasNeumannFluxBC`. -/
theorem hasNeumannFluxBC_def (ℓ : ℝ) (q : ℝ → ℝ → ℝ) (q_tilde : ℝ → ℝ) (t : ℝ) :
    HasNeumannFluxBC ℓ q q_tilde t ↔ q t ℓ = q_tilde t := Iff.rfl

/-- Characterization of `HasNeumannFluxBC`. -/
@[simp, grind =]
theorem hasNeumannFluxBC_iff (ℓ : ℝ) (q : ℝ → ℝ → ℝ) (q_tilde : ℝ → ℝ) (t : ℝ) :
    HasNeumannFluxBC ℓ q q_tilde t ↔ q t ℓ = q_tilde t := Iff.rfl

/-- Initial conditions `T(0, x) = T_0(x)` and `q(0, x) = q_0(x)` on `[0, \ell]`. -/
def HasInitialConditions (ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (T₀ q₀ : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc 0 ℓ, T 0 x = T₀ x ∧ q 0 x = q₀ x

/-- Definitional unfolding lemma for `HasInitialConditions`. -/
theorem hasInitialConditions_def (ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (T₀ q₀ : ℝ → ℝ) :
    HasInitialConditions ℓ T q T₀ q₀ ↔ ∀ x ∈ Set.Icc 0 ℓ, T 0 x = T₀ x ∧ q 0 x = q₀ x := Iff.rfl

/-- Characterization of `HasInitialConditions`. -/
@[grind =]
theorem hasInitialConditions_iff (ℓ : ℝ) (T q : ℝ → ℝ → ℝ) (T₀ q₀ : ℝ → ℝ) :
    HasInitialConditions ℓ T q T₀ q₀ ↔ ∀ x ∈ Set.Icc 0 ℓ, T 0 x = T₀ x ∧ q 0 x = q₀ x := Iff.rfl

/-! ### Section 2.1: Sobolev and `L^2` Carriers and Primitive Lifting Bridge -/

/-- The open spatial domain `\Omega = (0, \ell)` as an element of `TopologicalSpace.Opens ℝ`. -/
abbrev omegaOpen (ℓ : ℝ) : TopologicalSpace.Opens ℝ := ⟨Set.Ioo 0 ℓ, isOpen_Ioo⟩

/-- The first-order Sobolev space `H^1(\Omega) = W^{1,2}(0, \ell)`. -/
abbrev SobolevH1 (ℓ : ℝ) : Type := TauCeti.W1p MeasureTheory.volume (omegaOpen ℓ) 2

/-- The Hilbert space `L^2(\Omega)` on `\Omega = (0, \ell)`. -/
abbrev LebesgueL2 (ℓ : ℝ) : Type :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ))

/-- Left endpoint trace `u \mapsto u(0)` on `H^1(0, \ell)` as a continuous linear functional. -/
def leftTraceL {ℓ : ℝ} (hℓ : 0 < ℓ) : SobolevH1 ℓ →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hℓ)

/-- Definitional unfolding for `leftTraceL`. -/
theorem leftTraceL_def {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    leftTraceL hℓ u = (TauCeti.W1p.intervalTraceL hℓ u).1 := by simp [leftTraceL]

/-- Evaluating `leftTraceL` evaluates the continuous interval representative at `0`. -/
@[simp]
theorem leftTraceL_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    leftTraceL hℓ u = TauCeti.W1p.intervalRepresentativeL hℓ u ⟨0, left_mem_Icc.2 hℓ.le⟩ := by
  rw [leftTraceL_def, TauCeti.W1p.intervalTraceL_apply]

/-- Right endpoint trace `u \mapsto u(\ell)` on `H^1(0, \ell)` as a continuous linear functional. -/
def rightTraceL {ℓ : ℝ} (hℓ : 0 < ℓ) : SobolevH1 ℓ →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL hℓ)

/-- Definitional unfolding for `rightTraceL`. -/
theorem rightTraceL_def {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    rightTraceL hℓ u = (TauCeti.W1p.intervalTraceL hℓ u).2 := by simp [rightTraceL]

/-- Evaluating `rightTraceL` evaluates the continuous interval representative at `\ell`. -/
@[simp]
theorem rightTraceL_apply {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    rightTraceL hℓ u = TauCeti.W1p.intervalRepresentativeL hℓ u ⟨ℓ, right_mem_Icc.2 hℓ.le⟩ := by
  rw [rightTraceL_def, TauCeti.W1p.intervalTraceL_apply]

/-- Subspace of `H^1(0, \ell)` satisfying the homogeneous Dirichlet condition `u(0) = 0`. -/
def homogLeftDirichletSubmodule {ℓ : ℝ} (hℓ : 0 < ℓ) : Submodule ℝ (SobolevH1 ℓ) :=
  LinearMap.ker (leftTraceL hℓ).toLinearMap

/-- Membership in `homogLeftDirichletSubmodule` is equivalent to `leftTraceL hℓ u = 0`. -/
@[simp, grind =]
theorem mem_homogLeftDirichletSubmodule_iff {ℓ : ℝ} (hℓ : 0 < ℓ) (u : SobolevH1 ℓ) :
    u ∈ homogLeftDirichletSubmodule hℓ ↔ leftTraceL hℓ u = 0 := LinearMap.mem_ker

/-- Every function in `W^{1,2}_0(0, \ell)` has zero left and right traces. -/
theorem trace_eq_zero_of_mem_w1p0Submodule {ℓ : ℝ} (hℓ : 0 < ℓ) {u : SobolevH1 ℓ}
    (hu : u ∈ TauCeti.w1p0Submodule MeasureTheory.volume (omegaOpen ℓ) 2) :
    leftTraceL hℓ u = 0 ∧ rightTraceL hℓ u = 0 := by
  have htr : TauCeti.W1p.intervalTraceL hℓ u = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hℓ hu
  exact ⟨(leftTraceL_def hℓ u).trans (congrArg Prod.fst htr),
    (rightTraceL_def hℓ u).trans (congrArg Prod.snd htr)⟩

/-- `W^{1,2}_0(0, \ell)` is contained in `homogLeftDirichletSubmodule`. -/
theorem w1p0Submodule_le_homogLeftDirichletSubmodule {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (TauCeti.w1p0Submodule MeasureTheory.volume (omegaOpen ℓ) 2).toSubmodule ≤
      homogLeftDirichletSubmodule hℓ := fun u hu ↦
  (mem_homogLeftDirichletSubmodule_iff hℓ u).mpr (trace_eq_zero_of_mem_w1p0Submodule hℓ hu).1

/-- The `L^2(\Omega)` inner product pairing `\int_\Omega f(x) g(x) dx`. -/
def omegaL2Inner {ℓ : ℝ} (f g : LebesgueL2 ℓ) : ℝ :=
  ∫ x in (omegaOpen ℓ : Set ℝ), f x * g x

/-- Definitional unfolding for `omegaL2Inner`. -/
theorem omegaL2Inner_def {ℓ : ℝ} (f g : LebesgueL2 ℓ) :
    omegaL2Inner f g = ∫ x in Set.Ioo 0 ℓ, f x * g x := by dsimp only [omegaL2Inner]; rfl

/-- `omegaL2Inner f g` coincides with the Hilbert inner product `⟪f, g⟫_ℝ` on `L^2(\Omega)`. -/
theorem omegaL2Inner_eq_inner {ℓ : ℝ} (f g : LebesgueL2 ℓ) : omegaL2Inner f g = ⟪f, g⟫_ℝ := by
  rw [omegaL2Inner_def, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

private lemma integrableOn_mul_of_L2 {ℓ : ℝ} (f g : LebesgueL2 ℓ) :
    IntegrableOn (fun x ↦ f x * g x) (Set.Ioo 0 ℓ) := by
  simpa [IntegrableOn, mul_comm, RCLike.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f g

private lemma integrableOn_const_mul_L2 {ℓ : ℝ} (c : ℝ) (f g : LebesgueL2 ℓ) :
    IntegrableOn (fun x ↦ c * f x * g x) (Set.Ioo 0 ℓ) := by
  simpa only [IntegrableOn, mul_assoc] using (integrableOn_mul_of_L2 f g).const_mul c

/-- Symmetry of `omegaL2Inner`. -/
theorem omegaL2Inner_symm {ℓ : ℝ} (f g : LebesgueL2 ℓ) :
    omegaL2Inner f g = omegaL2Inner g f := by simp only [omegaL2Inner_eq_inner, real_inner_comm]

/-- Left additivity of `omegaL2Inner`. -/
@[simp] theorem omegaL2Inner_add_left {ℓ : ℝ} (f₁ f₂ g : LebesgueL2 ℓ) :
    omegaL2Inner (f₁ + f₂) g = omegaL2Inner f₁ g + omegaL2Inner f₂ g := by
  simp only [omegaL2Inner_eq_inner, inner_add_left]

/-- Right additivity of `omegaL2Inner`. -/
@[simp] theorem omegaL2Inner_add_right {ℓ : ℝ} (f g₁ g₂ : LebesgueL2 ℓ) :
    omegaL2Inner f (g₁ + g₂) = omegaL2Inner f g₁ + omegaL2Inner f g₂ := by
  simp only [omegaL2Inner_eq_inner, inner_add_right]

/-- Left scalar linearity of `omegaL2Inner`. -/
@[simp] theorem omegaL2Inner_smul_left {ℓ : ℝ} (c : ℝ) (f g : LebesgueL2 ℓ) :
    omegaL2Inner (c • f) g = c * omegaL2Inner f g := by
  simp only [omegaL2Inner_eq_inner, inner_smul_left, RCLike.conj_to_real]

/-- Right scalar linearity of `omegaL2Inner`. -/
@[simp] theorem omegaL2Inner_smul_right {ℓ : ℝ} (c : ℝ) (f g : LebesgueL2 ℓ) :
    omegaL2Inner f (c • g) = c * omegaL2Inner f g := by
  simp only [omegaL2Inner_eq_inner, inner_smul_right]

/-- Self-pairing in `omegaL2Inner` equals the integral of the square. -/
theorem omegaL2Inner_self_eq_integral_sq {ℓ : ℝ} (f : LebesgueL2 ℓ) :
    omegaL2Inner f f = ∫ x in Set.Ioo 0 ℓ, (f x) ^ 2 := by
  rw [omegaL2Inner_def]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)

/-- Self-pairing in `omegaL2Inner` is nonnegative. -/
theorem omegaL2Inner_self_nonneg {ℓ : ℝ} (f : LebesgueL2 ℓ) : 0 ≤ omegaL2Inner f f := by
  rw [omegaL2Inner_eq_inner]; exact real_inner_self_nonneg

/-- Self-pairing in `omegaL2Inner` vanishes iff the `L^2` element is zero. -/
theorem omegaL2Inner_self_eq_zero_iff {ℓ : ℝ} (f : LebesgueL2 ℓ) :
    omegaL2Inner f f = 0 ↔ f = 0 := by rw [omegaL2Inner_eq_inner]; exact inner_self_eq_zero

private lemma continuousOn_of_primitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (g : LebesgueL2 ℓ)
    (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) :
    ContinuousOn f (Set.Icc 0 ℓ) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)) := ⟨by simp⟩
  have hint : IntegrableOn g (Set.Ioo 0 ℓ) := (Lp.memLp g).integrable (by norm_num)
  exact (continuousOn_const.add
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hint
      (left_mem_Icc.2 hℓ.le))).congr fun x hx ↦ hprim x hx

private lemma hasWeakFDerivOn_of_primitive {ℓ : ℝ} (f : ℝ → ℝ) (g : LebesgueL2 ℓ)
    (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s)
    (hf_mem : MemLp f 2 (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ))) :
    TauCeti.HasWeakFDerivOn MeasureTheory.volume (omegaOpen ℓ) (hf_mem.toLp f)
      (fun x ↦ innerSL ℝ (g x)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)) := ⟨by simp⟩
  have hint : IntegrableOn g (Set.Ioo 0 ℓ) := (Lp.memLp g).integrable (by norm_num)
  have hprim_deriv : TauCeti.HasWeakLineDerivOn MeasureTheory.volume (omegaOpen ℓ)
      (fun x ↦ f 0 + ∫ s in (0 : ℝ)..x, g s) (fun x ↦ (0 : ℝ) + g x) 1 :=
    (TauCeti.hasWeakLineDerivOn_const (f 0)).add
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint)
  have hae_f : hf_mem.toLp f =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
      fun x ↦ f 0 + ∫ s in (0 : ℝ)..x, g s := by
    filter_upwards [hf_mem.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    exact hx.trans (hprim x (Ioo_subset_Icc_self hmem))
  have hline : TauCeti.HasWeakLineDerivOn MeasureTheory.volume (omegaOpen ℓ)
      (hf_mem.toLp f) g 1 :=
    (hprim_deriv.congr_ae hae_f.symm).congr_ae_deriv
      (Filter.Eventually.of_forall fun x ↦ zero_add (g x))
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  have hv := hline.smul_direction v
  rw [smul_eq_mul, mul_one] at hv
  refine hv.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [innerSL_apply_apply, Pi.smul_apply, smul_eq_mul]

/-- Reusable primitive-to-`SobolevH1` constructor: any function on `[0, \ell]` equal to `f 0` plus
the interval integral of an `L^2(0, \ell)` function `g` lifts to an element of `H^1(0, \ell)`. -/
def mkSobolevH1OfPrimitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (g : LebesgueL2 ℓ)
    (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) : SobolevH1 ℓ :=
  let hf_cont : ContinuousOn f (Set.Icc 0 ℓ) := continuousOn_of_primitive hℓ f g hprim
  let hf_mem : MemLp f 2 (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)) :=
    hf_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  TauCeti.W1p.mk (hf_mem.toLp f) g (hasWeakFDerivOn_of_primitive f g hprim hf_mem)

/-- The `L^2` value component of `mkSobolevH1OfPrimitive` agrees a.e. on `\Omega` with `f`. -/
theorem value_mkSobolevH1OfPrimitive_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (g : LebesgueL2 ℓ)
    (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) :
    TauCeti.W1p.value (mkSobolevH1OfPrimitive hℓ f g hprim) =ᵐ[
      MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] f := by
  dsimp only [mkSobolevH1OfPrimitive]; rw [TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _

/-- The weak gradient of `mkSobolevH1OfPrimitive` equals `g` in `L^2(0, \ell)`. -/
@[simp] theorem gradient_mkSobolevH1OfPrimitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ) (g : LebesgueL2 ℓ)
    (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) :
    TauCeti.W1p.gradient (mkSobolevH1OfPrimitive hℓ f g hprim) = g := by
  dsimp only [mkSobolevH1OfPrimitive]; exact TauCeti.W1p.gradient_mk _ _ _

/-- The continuous interval representative of `mkSobolevH1OfPrimitive` agrees everywhere on
`[0, \ell]` with `f`. -/
theorem intervalRepresentativeL_mkSobolevH1OfPrimitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (g : LebesgueL2 ℓ) (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s)
    (x : Set.Icc 0 ℓ) :
    TauCeti.W1p.intervalRepresentativeL hℓ (mkSobolevH1OfPrimitive hℓ f g hprim) x = f x.val := by
  have hf_cont : ContinuousOn f (Set.Icc 0 ℓ) := continuousOn_of_primitive hℓ f g hprim
  let w : C(Set.Icc 0 ℓ, ℝ) := ⟨fun y ↦ f y.val, hf_cont.domRestrict⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hℓ (mkSobolevH1OfPrimitive hℓ f g hprim) = w := by
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hℓ _ w).2
    filter_upwards [value_mkSobolevH1OfPrimitive_ae hℓ f g hprim,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hwt : w (projIcc 0 ℓ hℓ.le t) = f t := by
      dsimp only [w]
      change f (projIcc 0 ℓ hℓ.le t : ℝ) = f t
      rw [projIcc_of_mem hℓ.le (Ioo_subset_Icc_self hmem)]
    exact ht.trans hwt.symm
  exact congrArg (fun (c : C(Set.Icc 0 ℓ, ℝ)) ↦ c x) heq

/-- Left trace of `mkSobolevH1OfPrimitive` equals `f 0`. -/
theorem leftTraceL_mkSobolevH1OfPrimitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (g : LebesgueL2 ℓ) (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) :
    leftTraceL hℓ (mkSobolevH1OfPrimitive hℓ f g hprim) = f 0 := by
  simp only [leftTraceL_apply, intervalRepresentativeL_mkSobolevH1OfPrimitive]

/-- Right trace of `mkSobolevH1OfPrimitive` equals `f \ell`. -/
theorem rightTraceL_mkSobolevH1OfPrimitive {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (g : LebesgueL2 ℓ) (hprim : ∀ x ∈ Set.Icc 0 ℓ, f x = f 0 + ∫ s in (0 : ℝ)..x, g s) :
    rightTraceL hℓ (mkSobolevH1OfPrimitive hℓ f g hprim) = f ℓ := by
  simp only [rightTraceL_apply, intervalRepresentativeL_mkSobolevH1OfPrimitive]

/-- Lift a continuous function on `[0, \ell]` into `L^2(0, \ell)`. -/
def continuousOnToLebesgueL2 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 ℓ)) : LebesgueL2 ℓ :=
  let _ : 0 < ℓ := hℓ
  (hf.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
    Set.Ioo_subset_Icc_self 2).toLp f

/-- `continuousOnToLebesgueL2` agrees a.e. on `\Omega` with `f`. -/
theorem continuousOnToLebesgueL2_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 ℓ)) :
    continuousOnToLebesgueL2 hℓ f hf =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
      f := by dsimp only [continuousOnToLebesgueL2]; exact MemLp.coeFn_toLp _

private lemma primitive_of_contDiffOn {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    ∀ x ∈ Set.Icc 0 ℓ,
      f x = f 0 + ∫ s in (0 : ℝ)..x,
        continuousOnToLebesgueL2 hℓ (derivWithin f (Set.Icc 0 ℓ))
          (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl) s := by
  have hd_cont : ContinuousOn (derivWithin f (Set.Icc 0 ℓ)) (Set.Icc 0 ℓ) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl
  let g : LebesgueL2 ℓ := continuousOnToLebesgueL2 hℓ (derivWithin f (Set.Icc 0 ℓ)) hd_cont
  have hg_ae : g =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] derivWithin f (Set.Icc 0 ℓ) :=
    continuousOnToLebesgueL2_ae hℓ _ hd_cont
  intro x hx
  have hint_ftc : IntervalIntegrable (derivWithin f (Set.Icc 0 ℓ)) MeasureTheory.volume 0 x :=
    (hd_cont.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hderiv_open : ∀ s ∈ Set.Ioo 0 x, HasDerivAt f (derivWithin f (Set.Icc 0 ℓ) s) s := by
    intro s hs
    have hs_ioo : s ∈ Set.Ioo 0 ℓ := ⟨hs.1, hs.2.trans_le hx.2⟩
    have hdiff : DifferentiableAt ℝ f s :=
      (hf.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs_ioo)).differentiableAt
        (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_ioo.1 hs_ioo.2)]
    exact hdiff.hasDerivAt
  have hftc : ∫ s in (0 : ℝ)..x, derivWithin f (Set.Icc 0 ℓ) s = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      (hf.continuousOn.mono (Set.Icc_subset_Icc_right hx.2)) hderiv_open hint_ftc
  have hcongr : ∫ s in (0 : ℝ)..x, g s = ∫ s in (0 : ℝ)..x, derivWithin f (Set.Icc 0 ℓ) s := by
    rcases hx.1.eq_or_lt with rfl | hx0
    · simp
    rw [intervalIntegral.integral_of_le hx0.le, intervalIntegral.integral_of_le hx0.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1
      (ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo_right hx.2) hg_ae))
  rw [hcongr, hftc]; ring

/-- Lift a `C^1([0, \ell])` function into `SobolevH1 \ell`. -/
def contDiffOnToSobolevH1 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) : SobolevH1 ℓ :=
  mkSobolevH1OfPrimitive hℓ f
    (continuousOnToLebesgueL2 hℓ (derivWithin f (Set.Icc 0 ℓ))
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl))
    (primitive_of_contDiffOn hℓ f hf)

/-- The `L^2` value component of `contDiffOnToSobolevH1` agrees a.e. on `\Omega` with `f`. -/
theorem value_contDiffOnToSobolevH1_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    TauCeti.W1p.value (contDiffOnToSobolevH1 hℓ f hf) =ᵐ[
      MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] f :=
  value_mkSobolevH1OfPrimitive_ae hℓ f _ _

/-- The weak gradient of `contDiffOnToSobolevH1` equals the `L^2` lift of `derivWithin f`. -/
theorem gradient_contDiffOnToSobolevH1 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    TauCeti.W1p.gradient (contDiffOnToSobolevH1 hℓ f hf) =
      continuousOnToLebesgueL2 hℓ (derivWithin f (Set.Icc 0 ℓ))
        (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl) :=
  gradient_mkSobolevH1OfPrimitive hℓ f _ _

/-- The weak gradient of `contDiffOnToSobolevH1` agrees a.e. on `\Omega` with `deriv f`. -/
theorem gradient_contDiffOnToSobolevH1_ae {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    TauCeti.W1p.gradient (contDiffOnToSobolevH1 hℓ f hf) =ᵐ[
      MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] deriv f := by
  rw [gradient_contDiffOnToSobolevH1]
  filter_upwards [continuousOnToLebesgueL2_ae hℓ (derivWithin f (Set.Icc 0 ℓ))
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl),
    ae_restrict_mem measurableSet_Ioo] with x hx hmem
  rw [hx, derivWithin_of_mem_nhds (Icc_mem_nhds hmem.1 hmem.2)]

/-- The continuous interval representative of `contDiffOnToSobolevH1` equals `f` on `[0, \ell]`. -/
theorem intervalRepresentativeL_contDiffOnToSobolevH1 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) (x : Set.Icc 0 ℓ) :
    TauCeti.W1p.intervalRepresentativeL hℓ (contDiffOnToSobolevH1 hℓ f hf) x = f x.val :=
  intervalRepresentativeL_mkSobolevH1OfPrimitive hℓ f _ _ x

/-- Left trace of `contDiffOnToSobolevH1` equals `f 0`. -/
theorem leftTraceL_contDiffOnToSobolevH1 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    leftTraceL hℓ (contDiffOnToSobolevH1 hℓ f hf) = f 0 :=
  leftTraceL_mkSobolevH1OfPrimitive hℓ f _ _

/-- Right trace of `contDiffOnToSobolevH1` equals `f \ell`. -/
theorem rightTraceL_contDiffOnToSobolevH1 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    rightTraceL hℓ (contDiffOnToSobolevH1 hℓ f hf) = f ℓ :=
  rightTraceL_mkSobolevH1OfPrimitive hℓ f _ _

private lemma integral_mul_gradient_of_sobolev {ℓ : ℝ} (hℓ : 0 < ℓ) (w u : SobolevH1 ℓ) :
    ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value w x * TauCeti.W1p.gradient u x =
      rightTraceL hℓ w * rightTraceL hℓ u - leftTraceL hℓ w * leftTraceL hℓ u -
        ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient w x * TauCeti.W1p.value u x := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hℓ w u
  have hL : ∫ x in (0 : ℝ)..ℓ, TauCeti.W1p.intervalRepresentativeL hℓ w
        (projIcc 0 ℓ hℓ.le x) * TauCeti.W1p.gradient u x =
      ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value w x * TauCeti.W1p.gradient u x := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hℓ w] with x hx; rw [hx]
  have hR : ∫ x in (0 : ℝ)..ℓ, TauCeti.W1p.gradient w x *
        TauCeti.W1p.intervalRepresentativeL hℓ u (projIcc 0 ℓ hℓ.le x) =
      ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient w x * TauCeti.W1p.value u x := by
    rw [intervalIntegral.integral_of_le hℓ.le, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hℓ u] with x hx; rw [hx]
  rw [hL, hR] at hibp
  simpa only [leftTraceL_def, rightTraceL_def] using hibp

/-! ### Section 2.1.1: Maxwell--Cattaneo--Vernotte Two-Field Variational Formulation -/

/-- First MCV mixed variational equation (relaxed energy balance tested against `u \in H^1(\Omega)`
with `u(0) = 0`). -/
def mcvVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ) (q_ell : ℝ)
    (u : SobolevH1 ℓ) : Prop :=
  -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
    (∫ x in Set.Ioo 0 ℓ, q x * TauCeti.W1p.gradient u x) = q_ell * rightTraceL hℓ u

/-- Definitional unfolding lemma for `mcvVarEq1`. -/
theorem mcvVarEq1_def (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ) (q_ell : ℝ)
    (u : SobolevH1 ℓ) :
    mcvVarEq1 ρ cV hℓ T_dot q q_ell u ↔
      -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ, q x * TauCeti.W1p.gradient u x) = q_ell * rightTraceL hℓ u := Iff.rfl

/-- Characterization of `mcvVarEq1` in terms of `omegaL2Inner`. -/
theorem mcvVarEq1_eq_omegaL2Inner (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot q : LebesgueL2 ℓ)
    (q_ell : ℝ) (u : SobolevH1 ℓ) :
    mcvVarEq1 ρ cV hℓ T_dot q q_ell u ↔
      -(ρ * cV) * omegaL2Inner T_dot (TauCeti.W1p.value u) +
        omegaL2Inner q (TauCeti.W1p.gradient u) = q_ell * rightTraceL hℓ u := by
  rw [mcvVarEq1_def, omegaL2Inner_def, omegaL2Inner_def]
  have h1 : ∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x =
      (ρ * cV) * ∫ x in Set.Ioo 0 ℓ, T_dot x * TauCeti.W1p.value u x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1, neg_mul]

/-- Second MCV mixed variational equation (constitutive equation tested against
`v \in L^2(\Omega)`). -/
def mcvVarEq2 (τ lam : ℝ) {ℓ : ℝ} (q_dot q : LebesgueL2 ℓ) (T : SobolevH1 ℓ)
    (v : LebesgueL2 ℓ) : Prop :=
  (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * v x) +
    (∫ x in Set.Ioo 0 ℓ, q x * v x) +
    (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * v x) = 0

/-- Definitional unfolding lemma for `mcvVarEq2`. -/
theorem mcvVarEq2_def (τ lam : ℝ) {ℓ : ℝ} (q_dot q : LebesgueL2 ℓ) (T : SobolevH1 ℓ)
    (v : LebesgueL2 ℓ) :
    mcvVarEq2 τ lam q_dot q T v ↔
      (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * v x) +
        (∫ x in Set.Ioo 0 ℓ, q x * v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * v x) = 0 := Iff.rfl

/-- Characterization of `mcvVarEq2` in terms of `omegaL2Inner`. -/
theorem mcvVarEq2_eq_omegaL2Inner (τ lam : ℝ) {ℓ : ℝ} (q_dot q : LebesgueL2 ℓ)
    (T : SobolevH1 ℓ) (v : LebesgueL2 ℓ) :
    mcvVarEq2 τ lam q_dot q T v ↔
      τ * omegaL2Inner q_dot v + omegaL2Inner q v +
        lam * omegaL2Inner (TauCeti.W1p.gradient T) v = 0 := by
  rw [mcvVarEq2_def, omegaL2Inner_def, omegaL2Inner_def, omegaL2Inner_def]
  have h1 : ∫ x in Set.Ioo 0 ℓ, τ * q_dot x * v x = τ * ∫ x in Set.Ioo 0 ℓ, q_dot x * v x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have h2 : ∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * v x =
      lam * ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient T x * v x := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [h1, h2]

private lemma value_contDiffOn_eq_continuousOnToLebesgueL2 {ℓ : ℝ} (hℓ : 0 < ℓ) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 ℓ)) :
    TauCeti.W1p.value (contDiffOnToSobolevH1 hℓ f hf) =
      continuousOnToLebesgueL2 hℓ f hf.continuousOn :=
  Lp.ext <| (value_contDiffOnToSobolevH1_ae hℓ f hf).trans
    (continuousOnToLebesgueL2_ae hℓ f hf.continuousOn).symm

private lemma mcvVarEq1_residual_identity {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (u : SobolevH1 ℓ) :
    ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x =
      q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
        (-(∫ x in Set.Ioo 0 ℓ,
            ρ * cV * continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont x *
              TauCeti.W1p.value u x) +
          (∫ x in Set.Ioo 0 ℓ,
            continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn x *
              TauCeti.W1p.gradient u x)) := by
  let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
  let q_H1 : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (q t) hq_cd
  have hibp := integral_mul_gradient_of_sobolev hℓ q_H1 u
  rw [value_contDiffOn_eq_continuousOnToLebesgueL2, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hibp
  have hi1 := integrableOn_const_mul_L2 (ρ * cV) T_dot_L2 (TauCeti.W1p.value u)
  have hi2 := integrableOn_mul_of_L2 (TauCeti.W1p.gradient q_H1) (TauCeti.W1p.value u)
  have hae : (fun x ↦
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
      fun x ↦ ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x +
        TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.value u x := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ _ hT_dt_cont,
      gradient_contDiffOnToSobolevH1_ae hℓ (q t) hq_cd] with x hTd hqg
    rw [hTd, hqg]; ring
  rw [integral_congr_ae hae, integral_add hi1 hi2]
  change (∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
      (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.value u x) =
    q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
      (-(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ,
          continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn x * TauCeti.W1p.gradient u x))
  linarith

private lemma strong_implies_mcvVarEq1 {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ}
    {q_tilde : ℝ → ℝ} {t : ℝ}
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hNeu : HasNeumannFluxBC ℓ q q_tilde t) :
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    ∀ u ∈ homogLeftDirichletSubmodule hℓ, mcvVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q_tilde t) u := by
  intro T_dot_L2 q_L2 u hu
  rw [mem_homogLeftDirichletSubmodule_iff] at hu
  rw [mcvVarEq1_def]
  have hres := mcvVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u
  have hzero : ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x = 0 := by
    have hae : (fun x ↦
        (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨_, _, hbal⟩ := (isEnergyBalanceOn_iff ρ cV ℓ T q t).mp heb x hx
      simp [hbal]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [hzero, hu, mul_zero, sub_zero, (hasNeumannFluxBC_iff ℓ q q_tilde t).mp hNeu] at hres
  linarith

/-- Strong-to-weak theorem for the MCV two-field formulation: any `C^1` solution of the energy
balance, MCV constitutive law, and Neumann flux BC satisfies both variational equations. -/
theorem strong_implies_mcv_variational
    {ρ cV τ lam ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hmcv : IsMCVConstitutiveOn τ lam ℓ T q t)
    (hNeu : HasNeumannFluxBC ℓ q q_tilde t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    (∀ u ∈ homogLeftDirichletSubmodule hℓ,
      mcvVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q_tilde t) u) ∧
    (∀ v : LebesgueL2 ℓ, mcvVarEq2 τ lam q_dot_L2 q_L2 T_H1 v) := by
  intro T_H1 q_L2 T_dot_L2 q_dot_L2
  refine ⟨strong_implies_mcvVarEq1 hℓ hq_cd hT_dt_cont heb hNeu, fun v ↦ ?_⟩
  rw [mcvVarEq2_def]
  have hi1 := integrableOn_const_mul_L2 τ q_dot_L2 v
  have hi2 := integrableOn_mul_of_L2 q_L2 v
  have hi3 := integrableOn_const_mul_L2 lam (TauCeti.W1p.gradient T_H1) v
  have hae : (fun x ↦
      τ * q_dot_L2 x * v x + q_L2 x * v x + lam * TauCeti.W1p.gradient T_H1 x * v x) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ _ hq_dt_cont,
      continuousOnToLebesgueL2_ae hℓ (q t) hq_cd.continuousOn,
      gradient_contDiffOnToSobolevH1_ae hℓ (T t) hT_cd,
      ae_restrict_mem measurableSet_Ioo] with x hqd hq hTd hx
    obtain ⟨_, _, heq⟩ := (isMCVConstitutiveOn_iff τ lam ℓ T q t).mp hmcv x hx
    rw [hqd, hq, hTd]
    calc τ * deriv (fun s ↦ q s x) t * v x + q t x * v x + lam * deriv (T t) x * v x
        = (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x) * v x := by ring
      _ = 0 := by rw [heq, zero_mul]
  have hzero := integral_congr_ae hae
  rw [MeasureTheory.integral_zero] at hzero
  have h12 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * v x) + (∫ x in Set.Ioo 0 ℓ, q_L2 x * v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * v x + q_L2 x * v x) :=
    (MeasureTheory.integral_add hi1 hi2).symm
  have h123 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * v x + q_L2 x * v x) +
      (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * v x) =
      ∫ x in Set.Ioo 0 ℓ,
        (τ * q_dot_L2 x * v x + q_L2 x * v x + lam * TauCeti.W1p.gradient T_H1 x * v x) :=
    (MeasureTheory.integral_add (hi1.add hi2) hi3).symm
  linarith

private lemma energyBalance_and_neumann_of_mcvVarEq1
    {ρ cV ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hvar1 : ∀ u ∈ homogLeftDirichletSubmodule hℓ,
      mcvVarEq1 ρ cV hℓ
        (continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont)
        (continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn) (q_tilde t) u) :
    IsEnergyBalanceOn ρ cV ℓ T q t ∧ HasNeumannFluxBC ℓ q q_tilde t := by
  let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
  let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
  let r₁ : ℝ → ℝ := fun x ↦ ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x
  have hr₁_cont : ContinuousOn r₁ (Set.Ioo 0 ℓ) :=
    (continuousOn_const.mul (hT_dt_cont.mono Ioo_subset_Icc_self)).add
      ((hq_cd.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl)
  have heb : IsEnergyBalanceOn ρ cV ℓ T q t := by
    have hzero_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo 0 ℓ → r₁ x = 0 := by
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hr₁_cont.locallyIntegrableOn measurableSet_Ioo) fun g hg hgc hgs ↦ ?_
      let φ : 𝓓(omegaOpen ℓ, ℝ) := ⟨g, hg, hgc, hgs⟩
      let u : SobolevH1 ℓ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume (omegaOpen ℓ) 2 φ
      have htr := trace_eq_zero_of_mem_w1p0Submodule hℓ
        (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
      have hmcv := (mcvVarEq1_def ρ cV hℓ T_dot_L2 q_L2 (q_tilde t) u).mp
        (hvar1 u ((mem_homogLeftDirichletSubmodule_iff hℓ u).mpr htr.1))
      have hres := mcvVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u
      have hres0 : ∫ x in Set.Ioo 0 ℓ,
          (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x = 0 := by
        calc ∫ x in Set.Ioo 0 ℓ,
              (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u x
            = q t ℓ * rightTraceL hℓ u - q t 0 * leftTraceL hℓ u -
                (-(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
                  (∫ x in Set.Ioo 0 ℓ, q_L2 x * TauCeti.W1p.gradient u x)) := hres
          _ = 0 := by rw [htr.1, htr.2, hmcv, htr.2]; ring
      have htrunc : ∫ x, g x • r₁ x = ∫ x in Set.Ioo 0 ℓ, g x • r₁ x := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
        rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgs hmem), zero_smul]
      have hae_u : (fun x ↦ g x • r₁ x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
          fun x ↦ r₁ x * TauCeti.W1p.value u x := by
        filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
            (Omega := omegaOpen ℓ) (p := 2) φ] with x huval
        have hφx : (φ : ℝ → ℝ) x = g x := rfl
        rw [huval, hφx]
        exact mul_comm (g x) (r₁ x)
      rw [htrunc, integral_congr_ae hae_u, hres0]
    have heq_on := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hzero_ae)
      isOpen_Ioo hr₁_cont continuousOn_const
    intro x hx
    exact ⟨hT_dt_diff x hx, (hq_cd.differentiableOn one_ne_zero x
      (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2), heq_on hx⟩
  refine ⟨heb, ?_⟩
  rw [hasNeumannFluxBC_iff]
  let u_lin : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (fun x : ℝ ↦ x) contDiff_id.contDiffOn
  have hu_hom : u_lin ∈ homogLeftDirichletSubmodule hℓ := by
    rw [mem_homogLeftDirichletSubmodule_iff, leftTraceL_contDiffOnToSobolevH1]
  have hvar_lin := (mcvVarEq1_def ρ cV hℓ T_dot_L2 q_L2 (q_tilde t) u_lin).mp (hvar1 u_lin hu_hom)
  have hres := mcvVarEq1_residual_identity (ρ := ρ) (cV := cV) hℓ hq_cd hT_dt_cont u_lin
  have hzero_int : ∫ x in Set.Ioo 0 ℓ,
      (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u_lin x = 0 := by
    have hae : (fun x ↦
        (ρ * cV * deriv (fun s ↦ T s x) t + deriv (q t) x) * TauCeti.W1p.value u_lin x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨_, _, hbal⟩ := (isEnergyBalanceOn_iff ρ cV ℓ T q t).mp heb x hx
      simp [hbal]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [hzero_int, hvar_lin, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hres
  exact mul_right_cancel₀ hℓ.ne' (by linarith : q t ℓ * ℓ = q_tilde t * ℓ)

/-- Weak-to-strong equivalence for the MCV two-field formulation on `C^1([0, \ell])` fields with
continuous time derivatives on `[0, \ell]` and time differentiability on `(0, \ell)`. -/
theorem mcv_variational_iff_strong
    {ρ cV τ lam ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hq_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_L2 := continuousOnToLebesgueL2 hℓ (q t) hq_cd.continuousOn
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ((∀ u ∈ homogLeftDirichletSubmodule hℓ,
        mcvVarEq1 ρ cV hℓ T_dot_L2 q_L2 (q_tilde t) u) ∧
     (∀ v : LebesgueL2 ℓ, mcvVarEq2 τ lam q_dot_L2 q_L2 T_H1 v)) ↔
      (IsEnergyBalanceOn ρ cV ℓ T q t ∧
       IsMCVConstitutiveOn τ lam ℓ T q t ∧
       HasNeumannFluxBC ℓ q q_tilde t) := by
  intro T_H1 q_L2 T_dot_L2 q_dot_L2
  refine ⟨fun ⟨hvar1, hvar2⟩ ↦ ?_, fun ⟨heb, hmcv, hNeu⟩ ↦
    strong_implies_mcv_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont heb hmcv hNeu⟩
  obtain ⟨heb, hNeu⟩ := energyBalance_and_neumann_of_mcvVarEq1 hℓ hq_cd hT_dt_cont hT_dt_diff hvar1
  refine ⟨heb, ?_, hNeu⟩
  let r₂_icc : ℝ → ℝ := fun x ↦
    τ * deriv (fun s ↦ q s x) t + q t x + lam * derivWithin (T t) (Set.Icc 0 ℓ) x
  have hr₂_icc_cont : ContinuousOn r₂_icc (Set.Icc 0 ℓ) :=
    ((continuousOn_const.mul hq_dt_cont).add hq_cd.continuousOn).add
      (continuousOn_const.mul (hT_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl))
  let v : LebesgueL2 ℓ := continuousOnToLebesgueL2 hℓ r₂_icc hr₂_icc_cont
  have hv_eq : v = τ • q_dot_L2 + q_L2 + lam • TauCeti.W1p.gradient T_H1 := by
    apply Lp.ext
    filter_upwards [continuousOnToLebesgueL2_ae hℓ r₂_icc hr₂_icc_cont,
      Lp.coeFn_add (τ • q_dot_L2 + q_L2) (lam • TauCeti.W1p.gradient T_H1),
      Lp.coeFn_add (τ • q_dot_L2) q_L2,
      Lp.coeFn_smul τ q_dot_L2, Lp.coeFn_smul lam (TauCeti.W1p.gradient T_H1),
      continuousOnToLebesgueL2_ae hℓ _ hq_dt_cont,
      continuousOnToLebesgueL2_ae hℓ (q t) hq_cd.continuousOn,
      continuousOnToLebesgueL2_ae hℓ _
        (hT_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl)]
      with x hx ha1 ha2 hs1 hs2 hqd hq hTd
    rw [hx, ha1, Pi.add_apply, ha2, Pi.add_apply, hs1, Pi.smul_apply, hs2, Pi.smul_apply,
      hqd, hq]
    have hgrad : TauCeti.W1p.gradient T_H1 x = derivWithin (T t) (Set.Icc 0 ℓ) x := by
      have hg := gradient_contDiffOnToSobolevH1 hℓ (T t) hT_cd
      rwa [← hg] at hTd
    rw [hgrad]; simp [r₂_icc, smul_eq_mul]
  have h2 := (mcvVarEq2_eq_omegaL2Inner τ lam q_dot_L2 q_L2 T_H1 v).mp (hvar2 v)
  have hinner0 : omegaL2Inner v v = 0 := by
    nth_rw 1 [hv_eq]; simpa only [omegaL2Inner_add_left, omegaL2Inner_smul_left] using h2
  have hv0 : v = 0 := (omegaL2Inner_self_eq_zero_iff v).mp hinner0
  have hv0_ae : (v : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] 0 := by
    rw [hv0]; exact Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ))
  have hae0 : r₂_icc =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ r₂_icc hr₂_icc_cont, hv0_ae] with x hx hz
    exact hx.symm.trans hz
  have heq_on := Measure.eqOn_open_of_ae_eq hae0 isOpen_Ioo (hr₂_icc_cont.mono Ioo_subset_Icc_self)
    continuousOn_const
  intro x hx
  have hTx := (hT_cd.differentiableOn one_ne_zero x
    (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  refine ⟨hq_dt_diff x hx, hTx, ?_⟩
  have h0 := heq_on hx
  dsimp only [r₂_icc] at h0
  rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)] at h0

/-! ### Section 2.1.2: Guyer--Krumhansl Two-Field Variational Formulation and Erratum Proof -/

/-- First GK mixed variational equation (relaxed energy balance tested against `u \in H^1(\Omega)`
with `u(0) = 0`). -/
def gkVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ) (q : SobolevH1 ℓ)
    (q_ell : ℝ) (u : SobolevH1 ℓ) : Prop :=
  -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
    (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.gradient u x) =
      q_ell * rightTraceL hℓ u

/-- Definitional unfolding lemma for `gkVarEq1`. -/
theorem gkVarEq1_def (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ) (q : SobolevH1 ℓ)
    (q_ell : ℝ) (u : SobolevH1 ℓ) :
    gkVarEq1 ρ cV hℓ T_dot q q_ell u ↔
      -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.gradient u x) =
          q_ell * rightTraceL hℓ u := Iff.rfl

/-- `gkVarEq1` agrees with `mcvVarEq1` applied to `TauCeti.W1p.value q`. -/
theorem gkVarEq1_iff_mcvVarEq1 (ρ cV : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (T_dot : LebesgueL2 ℓ)
    (q : SobolevH1 ℓ) (q_ell : ℝ) (u : SobolevH1 ℓ) :
    gkVarEq1 ρ cV hℓ T_dot q q_ell u ↔
      mcvVarEq1 ρ cV hℓ T_dot (TauCeti.W1p.value q) q_ell u := Iff.rfl

/-- Literal second GK variational equation from the printed formula, omitting the `\kappa^2`
coefficient on the boundary flux-gradient term `q'(\ell) v(\ell) - q'(0) v(0)`. -/
def gkVarEq2Literal (τ lam κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q_dot : LebesgueL2 ℓ)
    (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) : Prop :=
  (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) =
      q'_ell * rightTraceL hℓ v - q'_zero * leftTraceL hℓ v

/-- Definitional unfolding lemma for `gkVarEq2Literal`. -/
theorem gkVarEq2Literal_def (τ lam κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q_dot : LebesgueL2 ℓ)
    (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) :
    gkVarEq2Literal τ lam κ hℓ q_dot T q q'_zero q'_ell v ↔
      (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) =
          q'_ell * rightTraceL hℓ v - q'_zero * leftTraceL hℓ v := Iff.rfl

/-- Repaired second GK mixed variational equation with the exact `\kappa^2` factor on the
boundary term `\kappa^2 (q'(\ell) v(\ell) - q'(0) v(0))`. -/
def gkVarEq2 (τ lam κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q_dot : LebesgueL2 ℓ)
    (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) : Prop :=
  (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
    (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) =
      κ ^ 2 * (q'_ell * rightTraceL hℓ v - q'_zero * leftTraceL hℓ v)

/-- Definitional unfolding lemma for `gkVarEq2`. -/
theorem gkVarEq2_def (τ lam κ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (q_dot : LebesgueL2 ℓ)
    (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) :
    gkVarEq2 τ lam κ hℓ q_dot T q q'_zero q'_ell v ↔
      (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) =
          κ ^ 2 * (q'_ell * rightTraceL hℓ v - q'_zero * leftTraceL hℓ v) := Iff.rfl

private lemma gkVarEq2_residual_identity
    {τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (v : SobolevH1 ℓ) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ∫ x in Set.Ioo 0 ℓ,
      (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
        κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x =
      ((∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x)) -
      κ ^ 2 * (derivWithin (q t) (Set.Icc 0 ℓ) ℓ * rightTraceL hℓ v -
        derivWithin (q t) (Set.Icc 0 ℓ) 0 * leftTraceL hℓ v) := by
  intro T_H1 q_H1 q_dot_L2
  have hq1_cd : ContDiffOn ℝ 1 (derivWithin (q t) (Set.Icc 0 ℓ)) (Set.Icc 0 ℓ) :=
    hq_cd.derivWithin (uniqueDiffOn_Icc hℓ) (by norm_num)
  let q'_H1 : SobolevH1 ℓ := contDiffOnToSobolevH1 hℓ (derivWithin (q t) (Set.Icc 0 ℓ)) hq1_cd
  have hq'_val : TauCeti.W1p.value q'_H1 = TauCeti.W1p.gradient q_H1 := by
    apply Lp.ext
    filter_upwards [value_contDiffOnToSobolevH1_ae hℓ _ hq1_cd,
      continuousOnToLebesgueL2_ae hℓ (derivWithin (q t) (Set.Icc 0 ℓ))
        ((hq_cd.of_le (by norm_num)).continuousOn_derivWithin (uniqueDiffOn_Icc hℓ) le_rfl)]
      with x h1 h2
    rw [gradient_contDiffOnToSobolevH1]; exact h1.trans h2.symm
  have hibp := integral_mul_gradient_of_sobolev hℓ q'_H1 v
  rw [hq'_val, leftTraceL_contDiffOnToSobolevH1, rightTraceL_contDiffOnToSobolevH1] at hibp
  have hlhs : ∫ x in Set.Ioo 0 ℓ,
      κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x =
      κ ^ 2 * ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x := by
    rw [← MeasureTheory.integral_const_mul]; simp only [mul_assoc]
  have hrhs : ∫ x in Set.Ioo 0 ℓ,
      κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x =
      κ ^ 2 * ∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x := by
    rw [← MeasureTheory.integral_const_mul]; simp only [mul_assoc]
  have hae_q'' : TauCeti.W1p.gradient q'_H1 =ᵐ[
      MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] deriv (deriv (q t)) := by
    filter_upwards [gradient_contDiffOnToSobolevH1_ae hℓ _ hq1_cd,
      ae_restrict_mem measurableSet_Ioo] with x hgx hx
    rw [hgx]
    have hev : derivWithin (q t) (Set.Icc 0 ℓ) =ᶠ[nhds x] deriv (q t) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
    exact hev.deriv_eq
  have hae : (fun x ↦
      (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
        κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
      fun x ↦ τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x -
        κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x := by
    filter_upwards [continuousOnToLebesgueL2_ae hℓ _ hq_dt_cont,
      value_contDiffOnToSobolevH1_ae hℓ (q t) (hq_cd.of_le (by norm_num)),
      gradient_contDiffOnToSobolevH1_ae hℓ (T t) hT_cd, hae_q''] with x hqd hq hTd hqdd
    rw [hqd, hq, hTd, hqdd]; ring
  have hi1 := integrableOn_const_mul_L2 τ q_dot_L2 (TauCeti.W1p.value v)
  have hi2 := integrableOn_mul_of_L2 (TauCeti.W1p.value q_H1) (TauCeti.W1p.value v)
  have hi3 := integrableOn_const_mul_L2 lam (TauCeti.W1p.gradient T_H1) (TauCeti.W1p.value v)
  have hi4 := integrableOn_const_mul_L2 (κ ^ 2) (TauCeti.W1p.gradient q'_H1) (TauCeti.W1p.value v)
  have h12 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
      (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) :=
    (MeasureTheory.integral_add hi1 hi2).symm
  have h123 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
      (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) := by
    simpa only [Pi.add_apply] using (MeasureTheory.integral_add (hi1.add hi2) hi3).symm
  have h1234 : (∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) -
      (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x) =
      ∫ x in Set.Ioo 0 ℓ, (τ * q_dot_L2 x * TauCeti.W1p.value v x +
        TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x +
        lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x -
        κ ^ 2 * TauCeti.W1p.gradient q'_H1 x * TauCeti.W1p.value v x) := by
    simpa only [Pi.add_apply, Pi.sub_apply] using
      (MeasureTheory.integral_sub ((hi1.add hi2).add hi3) hi4).symm
  have hhibp := congrArg (κ ^ 2 * ·) hibp
  rw [integral_congr_ae hae]
  linarith

private lemma strong_implies_gkVarEq2_within
    {τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hgk : IsGKConstitutiveOn τ lam κ ℓ T q t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ∀ v : SobolevH1 ℓ,
      gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1
        (derivWithin (q t) (Set.Icc 0 ℓ) 0)
        (derivWithin (q t) (Set.Icc 0 ℓ) ℓ) v := by
  intro T_H1 q_H1 q_dot_L2 v
  rw [gkVarEq2_def]
  have hres := gkVarEq2_residual_identity (τ := τ) (lam := lam) (κ := κ) hℓ hT_cd hq_cd
    hq_dt_cont v
  have hzero : ∫ x in Set.Ioo 0 ℓ,
      (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
        κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x = 0 := by
    have hae : (fun x ↦
        (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
          κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x) =ᵐ[
            MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      obtain ⟨_, _, _, _, heq⟩ := (isGKConstitutiveOn_iff τ lam κ ℓ T q t).mp hgk x hx
      simp [heq]
    rw [integral_congr_ae hae, MeasureTheory.integral_zero]
  rw [hzero] at hres
  linarith

/-- Strong-to-weak theorem for the repaired GK two-field variational formulation. -/
theorem strong_implies_gk_variational
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hgk : IsGKConstitutiveOn τ lam κ ℓ T q t)
    (hNeu : HasNeumannFluxBC ℓ q q_tilde t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    (∀ u ∈ homogLeftDirichletSubmodule hℓ,
      gkVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q_tilde t) u) ∧
    (∀ v : SobolevH1 ℓ,
      gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1
        (derivWithin (q t) (Set.Icc 0 ℓ) 0)
        (derivWithin (q t) (Set.Icc 0 ℓ) ℓ) v) := by
  intro T_H1 q_H1 T_dot_L2 q_dot_L2
  refine ⟨fun u hu ↦ ?_, strong_implies_gkVarEq2_within hℓ hT_cd hq_cd hq_dt_cont hgk⟩
  rw [gkVarEq1_iff_mcvVarEq1, value_contDiffOn_eq_continuousOnToLebesgueL2]
  exact strong_implies_mcvVarEq1 hℓ (hq_cd.of_le (by norm_num)) hT_dt_cont heb hNeu u hu

/-- Strong-to-weak theorem for the repaired GK variational formulation with classical endpoint
derivatives `deriv (q t) 0` and `deriv (q t) \ell` when `q t` is differentiable at both
endpoints. -/
theorem strong_implies_gk_variational_of_differentiableAt
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hq0 : DifferentiableAt ℝ (q t) 0) (hqℓ : DifferentiableAt ℝ (q t) ℓ)
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (heb : IsEnergyBalanceOn ρ cV ℓ T q t)
    (hgk : IsGKConstitutiveOn τ lam κ ℓ T q t)
    (hNeu : HasNeumannFluxBC ℓ q q_tilde t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    (∀ u ∈ homogLeftDirichletSubmodule hℓ,
      gkVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q_tilde t) u) ∧
    (∀ v : SobolevH1 ℓ,
      gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v) := by
  have hd0 : derivWithin (q t) (Set.Icc 0 ℓ) 0 = deriv (q t) 0 :=
    hq0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ 0 (left_mem_Icc.2 hℓ.le))
  have hdℓ : derivWithin (q t) (Set.Icc 0 ℓ) ℓ = deriv (q t) ℓ :=
    hqℓ.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ ℓ (right_mem_Icc.2 hℓ.le))
  simpa only [hd0, hdℓ] using
    strong_implies_gk_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont heb hgk hNeu

/-- Weak-to-strong equivalence for the repaired GK two-field variational formulation. -/
theorem gk_variational_iff_strong
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hq_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ((∀ u ∈ homogLeftDirichletSubmodule hℓ,
        gkVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q_tilde t) u) ∧
     (∀ v : SobolevH1 ℓ,
        gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1
          (derivWithin (q t) (Set.Icc 0 ℓ) 0)
          (derivWithin (q t) (Set.Icc 0 ℓ) ℓ) v)) ↔
      (IsEnergyBalanceOn ρ cV ℓ T q t ∧
       IsGKConstitutiveOn τ lam κ ℓ T q t ∧
       HasNeumannFluxBC ℓ q q_tilde t) := by
  intro T_H1 q_H1 T_dot_L2 q_dot_L2
  refine ⟨fun ⟨hvar1, hvar2⟩ ↦ ?_, fun ⟨heb, hgk, hNeu⟩ ↦
    strong_implies_gk_variational hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont heb hgk hNeu⟩
  have hq1_cd : ContDiffOn ℝ 1 (q t) (Set.Icc 0 ℓ) := hq_cd.of_le (by norm_num)
  have hvar1' : ∀ u ∈ homogLeftDirichletSubmodule hℓ,
      mcvVarEq1 ρ cV hℓ T_dot_L2 (continuousOnToLebesgueL2 hℓ (q t) hq1_cd.continuousOn)
        (q_tilde t) u := by
    intro u hu
    have hu1 : -(∫ x in Set.Ioo 0 ℓ, ρ * cV * T_dot_L2 x * TauCeti.W1p.value u x) +
        (∫ x in Set.Ioo 0 ℓ,
          TauCeti.W1p.value q_H1 x * TauCeti.W1p.gradient u x) = q_tilde t * rightTraceL hℓ u :=
      (gkVarEq1_def ρ cV hℓ T_dot_L2 q_H1 (q_tilde t) u).mp (hvar1 u hu)
    have hval : TauCeti.W1p.value q_H1 = continuousOnToLebesgueL2 hℓ (q t) hq1_cd.continuousOn :=
      value_contDiffOn_eq_continuousOnToLebesgueL2 hℓ (q t) hq1_cd
    rw [hval] at hu1
    exact hu1
  obtain ⟨heb, hNeu⟩ := energyBalance_and_neumann_of_mcvVarEq1 hℓ hq1_cd hT_dt_cont
    hT_dt_diff hvar1'
  refine ⟨heb, ?_, hNeu⟩
  have hq'_cd_ioo : ContDiffOn ℝ 1 (deriv (q t)) (Set.Ioo 0 ℓ) :=
    (hq_cd.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hq''_cont : ContinuousOn (deriv (deriv (q t))) (Set.Ioo 0 ℓ) :=
    hq'_cd_ioo.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
  let r₂ : ℝ → ℝ := fun x ↦
    τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x - κ ^ 2 * deriv (deriv (q t)) x
  have hr₂_cont : ContinuousOn r₂ (Set.Ioo 0 ℓ) :=
    (((continuousOn_const.mul (hq_dt_cont.mono Ioo_subset_Icc_self)).add
      (hq_cd.continuousOn.mono Ioo_subset_Icc_self)).add
      (continuousOn_const.mul ((hT_cd.mono Ioo_subset_Icc_self).continuousOn_deriv_of_isOpen
        isOpen_Ioo le_rfl))).sub (continuousOn_const.mul hq''_cont)
  have hzero_ae : ∀ᵐ x ∂MeasureTheory.volume, x ∈ Set.Ioo 0 ℓ → r₂ x = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hr₂_cont.locallyIntegrableOn measurableSet_Ioo) fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(omegaOpen ℓ, ℝ) := ⟨g, hg, hgc, hgs⟩
    let v : SobolevH1 ℓ := TauCeti.W1p.ofTestFunctionₗ MeasureTheory.volume (omegaOpen ℓ) 2 φ
    have htr := trace_eq_zero_of_mem_w1p0Submodule hℓ
      (TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
    have hv2 := (gkVarEq2_def τ lam κ hℓ q_dot_L2 T_H1 q_H1 _ _ v).mp (hvar2 v)
    have hres := gkVarEq2_residual_identity (τ := τ) (lam := lam) (κ := κ) hℓ hT_cd hq_cd
      hq_dt_cont v
    have hres0 : ∫ x in Set.Ioo 0 ℓ,
        (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
          κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x = 0 := by
      calc ∫ x in Set.Ioo 0 ℓ,
            (τ * deriv (fun s ↦ q s x) t + q t x + lam * deriv (T t) x -
              κ ^ 2 * deriv (deriv (q t)) x) * TauCeti.W1p.value v x
          = ((∫ x in Set.Ioo 0 ℓ, τ * q_dot_L2 x * TauCeti.W1p.value v x) +
              (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q_H1 x * TauCeti.W1p.value v x) +
              (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T_H1 x * TauCeti.W1p.value v x) +
              (∫ x in Set.Ioo 0 ℓ,
                κ ^ 2 * TauCeti.W1p.gradient q_H1 x * TauCeti.W1p.gradient v x)) -
            κ ^ 2 * (derivWithin (q t) (Set.Icc 0 ℓ) ℓ * rightTraceL hℓ v -
              derivWithin (q t) (Set.Icc 0 ℓ) 0 * leftTraceL hℓ v) := hres
        _ = 0 := by rw [hv2, htr.1, htr.2]; ring
    have htrunc : ∫ x, g x • r₂ x = ∫ x in Set.Ioo 0 ℓ, g x • r₂ x := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
      rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hgs hmem), zero_smul]
    have hae_v : (fun x ↦ g x • r₂ x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 ℓ)]
        fun x ↦ r₂ x * TauCeti.W1p.value v x := by
      filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := MeasureTheory.volume)
          (Omega := omegaOpen ℓ) (p := 2) φ] with x hvval
      have hφx : (φ : ℝ → ℝ) x = g x := rfl
      rw [hvval, hφx]; exact mul_comm (g x) (r₂ x)
    rw [htrunc, integral_congr_ae hae_v, hres0]
  have heq_on := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hzero_ae)
    isOpen_Ioo hr₂_cont continuousOn_const
  intro x hx
  have hqx := (hq_cd.differentiableOn (by norm_num) x
    (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2)
  have hqxx := (hq'_cd_ioo.differentiableOn one_ne_zero x hx).differentiableAt
    (isOpen_Ioo.mem_nhds hx)
  exact ⟨hq_dt_diff x hx, (hT_cd.differentiableOn one_ne_zero x
    (Ioo_subset_Icc_self hx)).differentiableAt (Icc_mem_nhds hx.1 hx.2), hqx, hqxx, heq_on hx⟩

/-- Weak-to-strong equivalence for the repaired GK formulation with classical endpoint
derivatives when `q t` is differentiable at both `0` and `\ell`. -/
theorem gk_variational_iff_strong_of_differentiableAt
    {ρ cV τ lam κ ℓ : ℝ} (hℓ : 0 < ℓ) {T q : ℝ → ℝ → ℝ} {q_tilde : ℝ → ℝ} {t : ℝ}
    (hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ))
    (hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ))
    (hq0 : DifferentiableAt ℝ (q t) 0) (hqℓ : DifferentiableAt ℝ (q t) ℓ)
    (hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ))
    (hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ))
    (hT_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ T s x) t)
    (hq_dt_diff : ∀ x ∈ Set.Ioo 0 ℓ, DifferentiableAt ℝ (fun s ↦ q s x) t) :
    let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
    let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
    let T_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
    let q_dot_L2 := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
    ((∀ u ∈ homogLeftDirichletSubmodule hℓ,
        gkVarEq1 ρ cV hℓ T_dot_L2 q_H1 (q_tilde t) u) ∧
     (∀ v : SobolevH1 ℓ,
        gkVarEq2 τ lam κ hℓ q_dot_L2 T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v)) ↔
      (IsEnergyBalanceOn ρ cV ℓ T q t ∧
       IsGKConstitutiveOn τ lam κ ℓ T q t ∧
       HasNeumannFluxBC ℓ q q_tilde t) := by
  have hd0 : derivWithin (q t) (Set.Icc 0 ℓ) 0 = deriv (q t) 0 :=
    hq0.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ 0 (left_mem_Icc.2 hℓ.le))
  have hdℓ : derivWithin (q t) (Set.Icc 0 ℓ) ℓ = deriv (q t) ℓ :=
    hqℓ.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hℓ ℓ (right_mem_Icc.2 hℓ.le))
  simpa only [hd0, hdℓ] using
    gk_variational_iff_strong hℓ hT_cd hq_cd hT_dt_cont hq_dt_cont hT_dt_diff hq_dt_diff

/-- At `\kappa = 0`, the repaired GK variational equation `gkVarEq2` reduces identically to
`mcvVarEq2` with zero right-hand side. -/
theorem gkVarEq2_zero_iff_mcvVarEq2 (τ lam : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (q_dot : LebesgueL2 ℓ) (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) (v : SobolevH1 ℓ) :
    gkVarEq2 τ lam 0 hℓ q_dot T q q'_zero q'_ell v ↔
      mcvVarEq2 τ lam q_dot (TauCeti.W1p.value q) T (TauCeti.W1p.value v) := by
  rw [gkVarEq2_def, mcvVarEq2_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    MeasureTheory.integral_zero, add_zero]

/-- When either both endpoint traces of `v` vanish or both endpoint derivatives `q'(0), q'(\ell)`
vanish, the right-hand side of `gkVarEq2` vanishes identically. -/
theorem gkVarEq2_homog_rhs {τ lam κ : ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (q_dot : LebesgueL2 ℓ) (T q : SobolevH1 ℓ) {q'_zero q'_ell : ℝ} {v : SobolevH1 ℓ}
    (hbc : (leftTraceL hℓ v = 0 ∧ rightTraceL hℓ v = 0) ∨ (q'_zero = 0 ∧ q'_ell = 0)) :
    gkVarEq2 τ lam κ hℓ q_dot T q q'_zero q'_ell v ↔
      (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) = 0 := by
  rw [gkVarEq2_def]
  rcases hbc with ⟨hv0, hvℓ⟩ | ⟨hq0, hqℓ⟩
  · simp [hv0, hvℓ]
  · simp [hq0, hqℓ]

/-- For `v \in W^{1,2}_0(0, \ell)`, `gkVarEq2` has zero right-hand side. -/
theorem gkVarEq2_of_mem_w1p0Submodule {τ lam κ : ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (q_dot : LebesgueL2 ℓ) (T q : SobolevH1 ℓ) (q'_zero q'_ell : ℝ) {v : SobolevH1 ℓ}
    (hv : v ∈ TauCeti.w1p0Submodule MeasureTheory.volume (omegaOpen ℓ) 2) :
    gkVarEq2 τ lam κ hℓ q_dot T q q'_zero q'_ell v ↔
      (∫ x in Set.Ioo 0 ℓ, τ * q_dot x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, TauCeti.W1p.value q x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, lam * TauCeti.W1p.gradient T x * TauCeti.W1p.value v x) +
        (∫ x in Set.Ioo 0 ℓ, κ ^ 2 * TauCeti.W1p.gradient q x * TauCeti.W1p.gradient v x) = 0 :=
  gkVarEq2_homog_rhs hℓ q_dot T q (Or.inl (trace_eq_zero_of_mem_w1p0Submodule hℓ hv))

/-- General counterexample demonstrating that the literal printed equation `gkVarEq2Literal`
fails on smooth strong solutions of the GK system whenever `\kappa^2 \ne 1`. -/
theorem exists_strong_gk_counterexample_gkVarEq2Literal
    {ℓ ρ cV τ lam κ T_c : ℝ}
    (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hcV : 0 < cV) (hlam : 0 < lam)
    (hκ : κ ^ 2 ≠ 1) (t : ℝ) :
    let T : ℝ → ℝ → ℝ := fun s x ↦ T_c - s / (ρ * cV) - x ^ 2 / (2 * lam)
    let q : ℝ → ℝ → ℝ := fun _ x ↦ x
    let T_tilde : ℝ → ℝ := fun s ↦ T_c - s / (ρ * cV)
    let q_tilde : ℝ → ℝ := fun _ ↦ ℓ
    let T₀ : ℝ → ℝ := fun x ↦ T_c - x ^ 2 / (2 * lam)
    let q₀ : ℝ → ℝ := fun x ↦ x
    ∃ (T_H1 q_H1 : SobolevH1 ℓ) (T_dot q_dot : LebesgueL2 ℓ),
      TauCeti.W1p.value T_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] T t ∧
      TauCeti.W1p.gradient T_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        deriv (T t) ∧
      TauCeti.W1p.value q_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] q t ∧
      TauCeti.W1p.gradient q_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        deriv (q t) ∧
      T_dot =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        (fun x ↦ deriv (fun s ↦ T s x) t) ∧
      q_dot =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        (fun x ↦ deriv (fun s ↦ q s x) t) ∧
      (∀ s, ContDiff ℝ ⊤ (T s)) ∧ (∀ s, ContDiff ℝ ⊤ (q s)) ∧
      (∀ x, ContDiff ℝ ⊤ (fun s ↦ T s x)) ∧ (∀ x, ContDiff ℝ ⊤ (fun s ↦ q s x)) ∧
      IsEnergyBalanceOn ρ cV ℓ T q t ∧ IsGKConstitutiveOn τ lam κ ℓ T q t ∧
      HasDirichletTempBC T T_tilde t ∧ HasNeumannFluxBC ℓ q q_tilde t ∧
      HasInitialConditions ℓ T q T₀ q₀ ∧
      (∀ u ∈ homogLeftDirichletSubmodule hℓ, gkVarEq1 ρ cV hℓ T_dot q_H1 (q_tilde t) u) ∧
      (∀ v : SobolevH1 ℓ,
        gkVarEq2 τ lam κ hℓ q_dot T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v) ∧
      ∃ v ∈ homogLeftDirichletSubmodule hℓ,
        ¬ gkVarEq2Literal τ lam κ hℓ q_dot T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v := by
  intro T q T_tilde q_tilde T₀ q₀
  have hT_smooth : ∀ s, ContDiff ℝ ⊤ (T s) := fun _ ↦
    contDiff_const.sub ((contDiff_id.pow 2).div_const (2 * lam))
  have hq_smooth : ∀ s, ContDiff ℝ ⊤ (q s) := fun _ ↦ contDiff_id
  have hT_tsmooth : ∀ x, ContDiff ℝ ⊤ (fun s ↦ T s x) := fun _ ↦
    (contDiff_const.sub (contDiff_id.div_const (ρ * cV))).sub contDiff_const
  have hq_tsmooth : ∀ x, ContDiff ℝ ⊤ (fun s ↦ q s x) := fun _ ↦ contDiff_const
  have hT_deriv_x : ∀ s x, deriv (T s) x = -x / lam := fun s x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 2 / (2 * lam)) (2 * x / (2 * lam)) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (2 * lam)
    rw [((hasDerivAt_const x (T_c - s / (ρ * cV))).fun_sub hp).deriv]
    field_simp [hlam.ne']; ring
  have hT_deriv_t : ∀ x, deriv (fun s ↦ T s x) t = -(1 / (ρ * cV)) := fun x ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ s / (ρ * cV)) (1 / (ρ * cV)) t := by
      simpa using (hasDerivAt_id t).div_const (ρ * cV)
    have h1 := ((hasDerivAt_const t T_c).fun_sub hs).sub_const (x ^ 2 / (2 * lam))
    change deriv (fun s ↦ T_c - s / (ρ * cV) - x ^ 2 / (2 * lam)) t = -(1 / (ρ * cV))
    rw [h1.deriv]; ring
  have hq_deriv_x : ∀ s x, deriv (q s) x = 1 := fun _ x ↦ by simp [q]
  have hq_deriv_xx : ∀ s x, deriv (deriv (q s)) x = 0 := fun s x ↦ by
    rw [funext (hq_deriv_x s), deriv_const]
  have hq_deriv_t : ∀ x, deriv (fun s ↦ q s x) t = 0 := fun _ ↦ by simp [q]
  have heb : IsEnergyBalanceOn ρ cV ℓ T q t := fun x _ ↦ by
    refine ⟨(hT_tsmooth x).differentiable (by simp) t,
      (hq_smooth t).differentiable (by simp) x, ?_⟩
    rw [hT_deriv_t x, hq_deriv_x t x]; field_simp [hρ.ne', hcV.ne']; ring
  have hgk : IsGKConstitutiveOn τ lam κ ℓ T q t := fun x _ ↦ by
    refine ⟨(hq_tsmooth x).differentiable (by simp) t,
      (hT_smooth t).differentiable (by simp) x, (hq_smooth t).differentiable (by simp) x,
      by rw [funext (hq_deriv_x t)]; exact differentiableAt_const 1, ?_⟩
    rw [hq_deriv_t x, hT_deriv_x t x, hq_deriv_xx t x]
    simp only [q]; field_simp [hlam.ne']; ring
  have hDir : HasDirichletTempBC T T_tilde t := by simp [HasDirichletTempBC, T, T_tilde]
  have hNeu : HasNeumannFluxBC ℓ q q_tilde t := by simp [HasNeumannFluxBC, q, q_tilde]
  have hInit : HasInitialConditions ℓ T q T₀ q₀ := fun x _ ↦ by simp [T, q, T₀, q₀]
  have hT_cd : ContDiffOn ℝ 1 (T t) (Set.Icc 0 ℓ) := (hT_smooth t).contDiffOn.of_le (by simp)
  have hq_cd : ContDiffOn ℝ 2 (q t) (Set.Icc 0 ℓ) := (hq_smooth t).contDiffOn.of_le (by simp)
  have hT_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ T s x) t) (Set.Icc 0 ℓ) := by
    rw [funext hT_deriv_t]; exact continuousOn_const
  have hq_dt_cont : ContinuousOn (fun x ↦ deriv (fun s ↦ q s x) t) (Set.Icc 0 ℓ) := by
    rw [funext hq_deriv_t]; exact continuousOn_const
  let T_H1 := contDiffOnToSobolevH1 hℓ (T t) hT_cd
  let q_H1 := contDiffOnToSobolevH1 hℓ (q t) (hq_cd.of_le (by norm_num))
  let T_dot := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ T s x) t) hT_dt_cont
  let q_dot := continuousOnToLebesgueL2 hℓ (fun x ↦ deriv (fun s ↦ q s x) t) hq_dt_cont
  obtain ⟨hvar1, hvar2⟩ := strong_implies_gk_variational_of_differentiableAt hℓ hT_cd hq_cd
    ((hq_smooth t).differentiable (by simp) 0) ((hq_smooth t).differentiable (by simp) ℓ)
    hT_dt_cont hq_dt_cont heb hgk hNeu
  refine ⟨T_H1, q_H1, T_dot, q_dot, value_contDiffOnToSobolevH1_ae hℓ (T t) hT_cd,
    gradient_contDiffOnToSobolevH1_ae hℓ (T t) hT_cd,
    value_contDiffOnToSobolevH1_ae hℓ (q t) (hq_cd.of_le (by norm_num)),
    gradient_contDiffOnToSobolevH1_ae hℓ (q t) (hq_cd.of_le (by norm_num)),
    continuousOnToLebesgueL2_ae hℓ _ hT_dt_cont, continuousOnToLebesgueL2_ae hℓ _ hq_dt_cont,
    hT_smooth, hq_smooth, hT_tsmooth, hq_tsmooth, heb, hgk, hDir, hNeu, hInit, hvar1, hvar2, ?_⟩
  have hv_hom : q_H1 ∈ homogLeftDirichletSubmodule hℓ := by
    rw [mem_homogLeftDirichletSubmodule_iff, leftTraceL_contDiffOnToSobolevH1]
  refine ⟨q_H1, hv_hom, fun hlit ↦ ?_⟩
  have hv2 := hvar2 q_H1
  rw [gkVarEq2_def, hq_deriv_x t 0, hq_deriv_x t ℓ, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hv2
  rw [gkVarEq2Literal_def, hq_deriv_x t 0, hq_deriv_x t ℓ, leftTraceL_contDiffOnToSobolevH1,
    rightTraceL_contDiffOnToSobolevH1] at hlit
  simp only [q, one_mul, mul_zero, sub_zero] at hv2 hlit
  exact hκ (mul_right_cancel₀ hℓ.ne' (by linarith : κ ^ 2 * ℓ = 1 * ℓ))

/-- Concrete counterexample specializing `exists_strong_gk_counterexample_gkVarEq2Literal` to the
Section 3 rock-like material parameters (`\ell = 0.005`, `\rho = 2600`, `c_V = 800`, `\tau = 0.3`,
`\lambda = 1`, `T_c = 293`) and both `\kappa^2 = 8 \cdot 10^{-6}` and `\kappa^2 = 0.8`. -/
theorem rock_params_counterexample_gkVarEq2Literal
    (κ : ℝ) (hκ : κ = Real.sqrt (8 / 1000000) ∨ κ = Real.sqrt (4 / 5)) (t : ℝ) :
    let ℓ : ℝ := 5 / 1000; let ρ : ℝ := 2600; let cV : ℝ := 800
    let τ : ℝ := 3 / 10; let lam : ℝ := 1; let T_c : ℝ := 293
    let hℓ : 0 < ℓ := by norm_num
    let T : ℝ → ℝ → ℝ := fun s x ↦ T_c - s / (ρ * cV) - x ^ 2 / (2 * lam)
    let q : ℝ → ℝ → ℝ := fun _ x ↦ x
    let T_tilde : ℝ → ℝ := fun s ↦ T_c - s / (ρ * cV)
    let q_tilde : ℝ → ℝ := fun _ ↦ ℓ
    let T₀ : ℝ → ℝ := fun x ↦ T_c - x ^ 2 / (2 * lam)
    let q₀ : ℝ → ℝ := fun x ↦ x
    ∃ (T_H1 q_H1 : SobolevH1 ℓ) (T_dot q_dot : LebesgueL2 ℓ),
      TauCeti.W1p.value T_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] T t ∧
      TauCeti.W1p.gradient T_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        deriv (T t) ∧
      TauCeti.W1p.value q_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)] q t ∧
      TauCeti.W1p.gradient q_H1 =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        deriv (q t) ∧
      T_dot =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        (fun x ↦ deriv (fun s ↦ T s x) t) ∧
      q_dot =ᵐ[MeasureTheory.volume.restrict (omegaOpen ℓ : Set ℝ)]
        (fun x ↦ deriv (fun s ↦ q s x) t) ∧
      (∀ s, ContDiff ℝ ⊤ (T s)) ∧ (∀ s, ContDiff ℝ ⊤ (q s)) ∧
      (∀ x, ContDiff ℝ ⊤ (fun s ↦ T s x)) ∧ (∀ x, ContDiff ℝ ⊤ (fun s ↦ q s x)) ∧
      IsEnergyBalanceOn ρ cV ℓ T q t ∧ IsGKConstitutiveOn τ lam κ ℓ T q t ∧
      HasDirichletTempBC T T_tilde t ∧ HasNeumannFluxBC ℓ q q_tilde t ∧
      HasInitialConditions ℓ T q T₀ q₀ ∧
      (∀ u ∈ homogLeftDirichletSubmodule hℓ, gkVarEq1 ρ cV hℓ T_dot q_H1 (q_tilde t) u) ∧
      (∀ v : SobolevH1 ℓ,
        gkVarEq2 τ lam κ hℓ q_dot T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v) ∧
      ∃ v ∈ homogLeftDirichletSubmodule hℓ,
        ¬ gkVarEq2Literal τ lam κ hℓ q_dot T_H1 q_H1 (deriv (q t) 0) (deriv (q t) ℓ) v := by
  have hκ_sq : κ ^ 2 ≠ 1 := by
    rcases hκ with rfl | rfl <;> rw [Real.sq_sqrt (by norm_num)] <;> norm_num
  exact exists_strong_gk_counterexample_gkVarEq2Literal
    (ℓ := 5 / 1000) (ρ := 2600) (cV := 800) (τ := 3 / 10) (lam := 1) (T_c := 293)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hκ_sq t

end Papers.arxiv_2209_08525
end
