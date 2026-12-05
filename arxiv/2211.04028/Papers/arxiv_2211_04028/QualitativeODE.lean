module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Sharma, Shilpa Sood, "Impact of
   Radiation and Slip Conditions on MHD Flow of Nanofluid Past an Exponentially Stretched
   Surface", arXiv:2211.04028, https://arxiv.org/abs/2211.04028. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Qualitative Analysis and Equivalence of the Reduced Similarity ODE System

This module formalizes the reduced similarity ordinary differential equation (ODE) boundary value
problem from Sharma and Sood (`arXiv:2211.04028`), proves its equivalence with the 5-component
first-order reformulation used for the `bvp4c` solver, establishes integral and maximum-principle
qualitative properties of solutions on the half-line `[0, ∞)`, and constructs an explicit
closed-form exponential witness.

## Main declarations

* `ODEParams`: dimensionless parameters `(A1, K, Fr, M, Cθ, S, lam, del)` of the reduced
  momentum and energy equations.
* `rayDeriv`, `rayDeriv2`, `rayDeriv3`: first, second, and third derivatives within `[0, ∞)`.
* `momentumODEResidual`, `energyODEResidual`, `IsReducedMomentumSol`, `IsReducedEnergySol`,
  `IsReducedODEBVPSol`: ODE residuals and classical boundary-value solution predicates on `[0, ∞)`.
* `bvp4cVectorField`, `IsBvp4cSol`, `isReducedODEBVPSol_iff_isBvp4cSol`,
  `IsBvp4cSol.isReducedODEBVPSol`: 5-component first-order reformulation and equivalence.
* `paperBvp4cThetaSecond`: literal second-order temperature expression printed in Section 3.1.
* `momentum_integral_identity`: exact integral balance on `[0, R]` for momentum solutions.
* `rayDeriv2_zero_neg_of_momentum`: wall shear-stress sign (`f''(0) < 0`) and velocity bound
  (`f'(η) ≤ 1`) via the maximum principle.
* `theta_nonneg_of_energy`, `theta_pos_of_energy`, `rayDeriv_theta_neg_of_energy`,
  `theta_pos_and_strictAnti_of_energy`: nonnegativity, strict positivity, negative wall
  temperature gradient (`θ'(0) < 0`), and strict monotonicity of `θ` via an integrating factor
  and backward energy uniqueness.
* `exactExpF`, `exactExpTheta`, `exactExpSol_isReducedODEBVPSol`, `concreteExactExpParams`,
  `concreteExactExpSol_isReducedODEBVPSol`: parametric and numeric exponential BVP witnesses.

## Source correspondence

* Eqs. (9)–(10), Section 2.2: `ODEParams`, `momentumODEResidual`, `energyODEResidual`,
  `IsReducedMomentumSol`, `IsReducedEnergySol`, `IsReducedODEBVPSol`.
* Section 3.1 (`bvp4c` algorithm): `bvp4cVectorField`, `IsBvp4cSol`,
  `isReducedODEBVPSol_iff_isBvp4cSol`, `IsBvp4cSol.isReducedODEBVPSol`, `paperBvp4cThetaSecond`.
* Qualitative ODE identities and bounds on `[0, ∞)` (proved under standard Lean axioms):
  `momentum_integral_identity`, `rayDeriv2_zero_neg_of_momentum`, `theta_nonneg_of_energy`,
  `theta_pos_and_strictAnti_of_energy`, and the exact exponential witness
  `exactExpSol_isReducedODEBVPSol`.

## Formalization Notes

* Section 3.1 displays `θ = h(4)` instead of `θ' = h(5)` for the fourth state component and writes
  `(Pr * ((ρCp)_{nf}/(ρCp)_f) / (K_{nf}/K_f) + (3/4) R) * (h(2)h(4) - h(1)h(5))` in place of the
  reciprocal `1 / Cθ` of the bracketed coefficient from Eq. (9). Here `bvp4cVectorField` uses
  `1 / p.Cθ`, while `paperBvp4cThetaSecond` records the printed expression for comparison.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2211_04028

/-! ### Parameters and Half-Line Derivative Operators -/

/-- Dimensionless parameters governing the reduced momentum and energy boundary-value problem on
the half-line `[0, ∞)`. -/
@[ext]
structure ODEParams where
  /-- Dimensionless nanofluid viscosity-to-density ratio `A₁`. -/
  A1 : ℝ
  /-- Local porosity parameter `K`. -/
  K : ℝ
  /-- Forchheimer inertia parameter `Fr`. -/
  Fr : ℝ
  /-- Magnetic field parameter `M`. -/
  M : ℝ
  /-- Combined thermal diffusivity and radiation parameter `C_θ`. -/
  Cθ : ℝ
  /-- Wall suction/blowing parameter `S`. -/
  S : ℝ
  /-- Velocity slip parameter `λ`. -/
  lam : ℝ
  /-- Thermal slip (temperature jump) parameter `δ`. -/
  del : ℝ

/-- First derivative within the non-negative half-line `Set.Ici (0 : ℝ)`. -/
noncomputable def rayDeriv (g : ℝ → ℝ) (η : ℝ) : ℝ := derivWithin g (Set.Ici 0) η

/-- Second derivative within the non-negative half-line `Set.Ici (0 : ℝ)`. -/
noncomputable def rayDeriv2 (g : ℝ → ℝ) (η : ℝ) : ℝ := rayDeriv (rayDeriv g) η

/-- Third derivative within the non-negative half-line `Set.Ici (0 : ℝ)`. -/
noncomputable def rayDeriv3 (g : ℝ → ℝ) (η : ℝ) : ℝ := rayDeriv (rayDeriv2 g) η

/-- Definitional unfolding of `rayDeriv` as a function. -/
theorem rayDeriv_def (g : ℝ → ℝ) : rayDeriv g = derivWithin g (Set.Ici 0) := rfl

/-- Pointwise unfolding of `rayDeriv`. -/
@[simp, grind =]
theorem rayDeriv_apply (g : ℝ → ℝ) (η : ℝ) : rayDeriv g η = derivWithin g (Set.Ici 0) η := rfl

/-- Definitional unfolding of `rayDeriv2` as a function. -/
theorem rayDeriv2_def (g : ℝ → ℝ) : rayDeriv2 g = rayDeriv (rayDeriv g) := rfl

/-- Pointwise unfolding of `rayDeriv2`. -/
@[simp, grind =]
theorem rayDeriv2_apply (g : ℝ → ℝ) (η : ℝ) : rayDeriv2 g η = rayDeriv (rayDeriv g) η := rfl

/-- Definitional unfolding of `rayDeriv3` as a function. -/
theorem rayDeriv3_def (g : ℝ → ℝ) : rayDeriv3 g = rayDeriv (rayDeriv2 g) := rfl

/-- Pointwise unfolding of `rayDeriv3`. -/
@[simp, grind =]
theorem rayDeriv3_apply (g : ℝ → ℝ) (η : ℝ) : rayDeriv3 g η = rayDeriv (rayDeriv2 g) η := rfl

/-- On `[0, ∞)`, a `HasDerivWithinAt` witness determines the value of `rayDeriv`. -/
theorem rayDeriv_eq_of_hasDerivWithinAt {g : ℝ → ℝ} {g' η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ))
    (hg : HasDerivWithinAt g g' (Set.Ici 0) η) : rayDeriv g η = g' :=
  hg.derivWithin (uniqueDiffOn_Ici (0 : ℝ) η hη)

/-- A function differentiable within `[0, ∞)` at `η` has `rayDeriv g η` as its derivative within
`[0, ∞)`. -/
theorem hasDerivWithinAt_rayDeriv {g : ℝ → ℝ} {η : ℝ}
    (hg : DifferentiableWithinAt ℝ g (Set.Ici 0) η) :
    HasDerivWithinAt g (rayDeriv g η) (Set.Ici 0) η :=
  hg.hasDerivWithinAt

/-- At strictly positive points `η > 0`, `rayDeriv` agrees with the two-sided derivative `deriv`. -/
theorem rayDeriv_eq_deriv_of_pos (g : ℝ → ℝ) {η : ℝ} (hη : 0 < η) : rayDeriv g η = deriv g η :=
  derivWithin_of_mem_nhds (Ici_mem_nhds hη)

/-- At strictly positive points `η > 0`, a derivative within `[0, ∞)` promotes to a two-sided
`HasDerivAt`. -/
theorem hasDerivAt_rayDeriv_of_pos {g : ℝ → ℝ} {g' η : ℝ} (hη : 0 < η)
    (hg : HasDerivWithinAt g g' (Set.Ici 0) η) : HasDerivAt g g' η :=
  hg.hasDerivAt (Ici_mem_nhds hη)

/-- A derivative within `[0, ∞)` restricts to `(η, ∞)` for any `η ≥ 0`. -/
theorem hasDerivWithinAt_Ioi_of_Ici {g : ℝ → ℝ} {g' η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ))
    (hg : HasDerivWithinAt g g' (Set.Ici 0) η) : HasDerivWithinAt g g' (Set.Ioi η) η :=
  hg.mono (Ioi_subset_Ici hη)

/-- A derivative within `[0, ∞)` restricts to `[η, ∞)` for any `η ≥ 0`. -/
theorem hasDerivWithinAt_Ici_of_Ici {g : ℝ → ℝ} {g' η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ))
    (hg : HasDerivWithinAt g g' (Set.Ici 0) η) : HasDerivWithinAt g g' (Set.Ici η) η :=
  hg.mono (Ici_subset_Ici.mpr hη)

/-! ### Residuals and Solution Predicates -/

/-- Residual of the reduced third-order momentum ODE on `[0, ∞)`. -/
noncomputable def momentumODEResidual (p : ODEParams) (f : ℝ → ℝ) (η : ℝ) : ℝ :=
  p.A1 * rayDeriv3 f η + f η * rayDeriv2 f η - (2 + p.Fr) * (rayDeriv f η) ^ 2 -
    (p.K + p.M) * rayDeriv f η

/-- Definitional unfolding of `momentumODEResidual`. -/
theorem momentumODEResidual_def (p : ODEParams) (f : ℝ → ℝ) :
    momentumODEResidual p f = fun η ↦ p.A1 * rayDeriv3 f η + f η * rayDeriv2 f η -
      (2 + p.Fr) * (rayDeriv f η) ^ 2 - (p.K + p.M) * rayDeriv f η := rfl

/-- Pointwise unfolding of `momentumODEResidual`. -/
@[simp, grind =]
theorem momentumODEResidual_apply (p : ODEParams) (f : ℝ → ℝ) (η : ℝ) :
    momentumODEResidual p f η = p.A1 * rayDeriv3 f η + f η * rayDeriv2 f η -
      (2 + p.Fr) * (rayDeriv f η) ^ 2 - (p.K + p.M) * rayDeriv f η := rfl

/-- Residual of the reduced second-order energy ODE on `[0, ∞)`. -/
noncomputable def energyODEResidual (p : ODEParams) (f θ : ℝ → ℝ) (η : ℝ) : ℝ :=
  p.Cθ * rayDeriv2 θ η - rayDeriv f η * θ η + f η * rayDeriv θ η

/-- Definitional unfolding of `energyODEResidual`. -/
theorem energyODEResidual_def (p : ODEParams) (f θ : ℝ → ℝ) :
    energyODEResidual p f θ = fun η ↦
      p.Cθ * rayDeriv2 θ η - rayDeriv f η * θ η + f η * rayDeriv θ η := rfl

/-- Pointwise unfolding of `energyODEResidual`. -/
@[simp, grind =]
theorem energyODEResidual_apply (p : ODEParams) (f θ : ℝ → ℝ) (η : ℝ) :
    energyODEResidual p f θ η =
      p.Cθ * rayDeriv2 θ η - rayDeriv f η * θ η + f η * rayDeriv θ η := rfl

/-- Predicate stating that `f` is a classical `C^3` solution of the reduced momentum boundary-value
problem on `[0, ∞)`. -/
def IsReducedMomentumSol (p : ODEParams) (f : ℝ → ℝ) : Prop :=
  (∀ η ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η ∧
    HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η ∧
    HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η ∧
    momentumODEResidual p f η = 0) ∧
  ContinuousOn (rayDeriv3 f) (Set.Ici 0) ∧
  f 0 = p.S ∧
  rayDeriv f 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 ∧
  Tendsto (rayDeriv f) atTop (𝓝 0)

/-- Definitional characterization of `IsReducedMomentumSol`. -/
theorem isReducedMomentumSol_def (p : ODEParams) (f : ℝ → ℝ) :
    IsReducedMomentumSol p f ↔
      (∀ η ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η ∧
        HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η ∧
        HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η ∧
        momentumODEResidual p f η = 0) ∧
      ContinuousOn (rayDeriv3 f) (Set.Ici 0) ∧
      f 0 = p.S ∧ rayDeriv f 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 ∧
      Tendsto (rayDeriv f) atTop (𝓝 0) := Iff.rfl

/-- Componentwise characterization of `IsReducedMomentumSol`. -/
theorem isReducedMomentumSol_iff (p : ODEParams) (f : ℝ → ℝ) :
    IsReducedMomentumSol p f ↔
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), momentumODEResidual p f η = 0) ∧
      ContinuousOn (rayDeriv3 f) (Set.Ici 0) ∧
      f 0 = p.S ∧ rayDeriv f 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 ∧
      Tendsto (rayDeriv f) atTop (𝓝 0) := by
  rw [isReducedMomentumSol_def]
  exact ⟨fun ⟨h_ode, hc, h0, h1, hinf⟩ ↦
      ⟨fun η hη ↦ (h_ode η hη).1, fun η hη ↦ (h_ode η hη).2.1,
        fun η hη ↦ (h_ode η hη).2.2.1, fun η hη ↦ (h_ode η hη).2.2.2, hc, h0, h1, hinf⟩,
    fun ⟨hd1, hd2, hd3, hres, hc, h0, h1, hinf⟩ ↦
      ⟨fun η hη ↦ ⟨hd1 η hη, hd2 η hη, hd3 η hη, hres η hη⟩, hc, h0, h1, hinf⟩⟩

/-- Predicate stating that `θ` is a classical `C^2` solution of the reduced energy boundary-value
problem on `[0, ∞)` coupled to `f`. -/
def IsReducedEnergySol (p : ODEParams) (f θ : ℝ → ℝ) : Prop :=
  (∀ η ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η ∧
    HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η ∧
    energyODEResidual p f θ η = 0) ∧
  ContinuousOn (rayDeriv2 θ) (Set.Ici 0) ∧
  θ 0 = 1 + p.del * rayDeriv θ 0 ∧
  Tendsto θ atTop (𝓝 0)

/-- Definitional characterization of `IsReducedEnergySol`. -/
theorem isReducedEnergySol_def (p : ODEParams) (f θ : ℝ → ℝ) :
    IsReducedEnergySol p f θ ↔
      (∀ η ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η ∧
        HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η ∧
        energyODEResidual p f θ η = 0) ∧
      ContinuousOn (rayDeriv2 θ) (Set.Ici 0) ∧
      θ 0 = 1 + p.del * rayDeriv θ 0 ∧ Tendsto θ atTop (𝓝 0) := Iff.rfl

/-- Componentwise characterization of `IsReducedEnergySol`. -/
theorem isReducedEnergySol_iff (p : ODEParams) (f θ : ℝ → ℝ) :
    IsReducedEnergySol p f θ ↔
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), energyODEResidual p f θ η = 0) ∧
      ContinuousOn (rayDeriv2 θ) (Set.Ici 0) ∧
      θ 0 = 1 + p.del * rayDeriv θ 0 ∧ Tendsto θ atTop (𝓝 0) := by
  rw [isReducedEnergySol_def]
  exact ⟨fun ⟨h_ode, hc, h0, hinf⟩ ↦
      ⟨fun η hη ↦ (h_ode η hη).1, fun η hη ↦ (h_ode η hη).2.1,
        fun η hη ↦ (h_ode η hη).2.2, hc, h0, hinf⟩,
    fun ⟨hd1, hd2, hres, hc, h0, hinf⟩ ↦
      ⟨fun η hη ↦ ⟨hd1 η hη, hd2 η hη, hres η hη⟩, hc, h0, hinf⟩⟩

/-- Coupled classical solution predicate for the reduced momentum-energy boundary-value problem on
`[0, ∞)`. -/
def IsReducedODEBVPSol (p : ODEParams) (f θ : ℝ → ℝ) : Prop :=
  IsReducedMomentumSol p f ∧ IsReducedEnergySol p f θ

/-- Definitional unfolding of `IsReducedODEBVPSol`. -/
theorem isReducedODEBVPSol_def (p : ODEParams) (f θ : ℝ → ℝ) :
    IsReducedODEBVPSol p f θ ↔ IsReducedMomentumSol p f ∧ IsReducedEnergySol p f θ := Iff.rfl

/-- Equivalence unpacking `IsReducedODEBVPSol`. -/
@[simp, grind =]
theorem isReducedODEBVPSol_iff (p : ODEParams) (f θ : ℝ → ℝ) :
    IsReducedODEBVPSol p f θ ↔ IsReducedMomentumSol p f ∧ IsReducedEnergySol p f θ := Iff.rfl

namespace IsReducedMomentumSol

/-- Continuity of `f` on `[0, ∞)` for a reduced momentum solution. -/
theorem continuousOn_f {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    ContinuousOn f (Set.Ici 0) := fun η hη ↦ (hf.1 η hη).1.continuousWithinAt

/-- Continuity of `rayDeriv f` on `[0, ∞)` for a reduced momentum solution. -/
theorem continuousOn_rayDeriv {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    ContinuousOn (rayDeriv f) (Set.Ici 0) := fun η hη ↦ (hf.1 η hη).2.1.continuousWithinAt

/-- Continuity of `rayDeriv2 f` on `[0, ∞)` for a reduced momentum solution. -/
theorem continuousOn_rayDeriv2 {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    ContinuousOn (rayDeriv2 f) (Set.Ici 0) := fun η hη ↦ (hf.1 η hη).2.2.1.continuousWithinAt

/-- Continuity of `rayDeriv3 f` on `[0, ∞)` for a reduced momentum solution. -/
theorem continuousOn_rayDeriv3 {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    ContinuousOn (rayDeriv3 f) (Set.Ici 0) := hf.2.1

/-- First-derivative relation on `[0, ∞)` for a reduced momentum solution. -/
theorem hasDerivWithinAt_f {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) {η : ℝ}
    (hη : η ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η := (hf.1 η hη).1

/-- Second-derivative relation on `[0, ∞)` for a reduced momentum solution. -/
theorem hasDerivWithinAt_rayDeriv {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η := (hf.1 η hη).2.1

/-- Third-derivative relation on `[0, ∞)` for a reduced momentum solution. -/
theorem hasDerivWithinAt_rayDeriv2 {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η := (hf.1 η hη).2.2.1

/-- Pointwise vanishing of the momentum residual on `[0, ∞)`. -/
theorem momentumODEResidual_eq_zero {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) : momentumODEResidual p f η = 0 := (hf.1 η hη).2.2.2

/-- Wall suction/blowing boundary condition `f(0) = S`. -/
theorem f_zero {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) : f 0 = p.S := hf.2.2.1

/-- Wall velocity-slip boundary condition `f'(0) = 1 + A₁ λ f''(0)`. -/
theorem rayDeriv_zero {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    rayDeriv f 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 := hf.2.2.2.1

/-- Far-field decay `f'(η) → 0` as `η → ∞`. -/
theorem tendsto_rayDeriv {p : ODEParams} {f : ℝ → ℝ} (hf : IsReducedMomentumSol p f) :
    Tendsto (rayDeriv f) atTop (𝓝 0) := hf.2.2.2.2

end IsReducedMomentumSol

namespace IsReducedEnergySol

/-- Continuity of `θ` on `[0, ∞)` for a reduced energy solution. -/
theorem continuousOn_theta {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ) :
    ContinuousOn θ (Set.Ici 0) := fun η hη ↦ (hθ.1 η hη).1.continuousWithinAt

/-- Continuity of `rayDeriv θ` on `[0, ∞)` for a reduced energy solution. -/
theorem continuousOn_rayDeriv {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ) :
    ContinuousOn (rayDeriv θ) (Set.Ici 0) := fun η hη ↦ (hθ.1 η hη).2.1.continuousWithinAt

/-- Continuity of `rayDeriv2 θ` on `[0, ∞)` for a reduced energy solution. -/
theorem continuousOn_rayDeriv2 {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ) :
    ContinuousOn (rayDeriv2 θ) (Set.Ici 0) := hθ.2.1

/-- First-derivative relation on `[0, ∞)` for a reduced energy solution. -/
theorem hasDerivWithinAt_theta {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) : HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η :=
  (hθ.1 η hη).1

/-- Second-derivative relation on `[0, ∞)` for a reduced energy solution. -/
theorem hasDerivWithinAt_rayDeriv {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η := (hθ.1 η hη).2.1

/-- Pointwise vanishing of the energy residual on `[0, ∞)`. -/
theorem energyODEResidual_eq_zero {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ)
    {η : ℝ} (hη : η ∈ Set.Ici (0 : ℝ)) : energyODEResidual p f θ η = 0 := (hθ.1 η hη).2.2

/-- Wall thermal-slip boundary condition `θ(0) = 1 + δ θ'(0)`. -/
theorem theta_zero {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ) :
    θ 0 = 1 + p.del * rayDeriv θ 0 := hθ.2.2.1

/-- Far-field decay `θ(η) → 0` as `η → ∞`. -/
theorem tendsto_theta {p : ODEParams} {f θ : ℝ → ℝ} (hθ : IsReducedEnergySol p f θ) :
    Tendsto θ atTop (𝓝 0) := hθ.2.2.2

end IsReducedEnergySol

/-! ### First-Order `bvp4c` Vector Field and Equivalence -/

/-- Five-component first-order ODE vector field for `(f, f', f'', θ, θ')` on `[0, ∞)`. -/
noncomputable def bvp4cVectorField (p : ODEParams) (h : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![h 1, h 2,
    (1 / p.A1) * (2 * (h 1) ^ 2 - h 0 * h 2 + p.K * h 1 + p.Fr * (h 1) ^ 2 + p.M * h 1),
    h 4, (1 / p.Cθ) * (h 1 * h 3 - h 0 * h 4)]

/-- Definitional unfolding of `bvp4cVectorField`. -/
theorem bvp4cVectorField_def (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h = ![h 1, h 2,
      (1 / p.A1) * (2 * (h 1) ^ 2 - h 0 * h 2 + p.K * h 1 + p.Fr * (h 1) ^ 2 + p.M * h 1),
      h 4, (1 / p.Cθ) * (h 1 * h 3 - h 0 * h 4)] := rfl

/-- Pointwise evaluation of `bvp4cVectorField`. -/
theorem bvp4cVectorField_apply (p : ODEParams) (h : Fin 5 → ℝ) (i : Fin 5) :
    bvp4cVectorField p h i = (![h 1, h 2,
      (1 / p.A1) * (2 * (h 1) ^ 2 - h 0 * h 2 + p.K * h 1 + p.Fr * (h 1) ^ 2 + p.M * h 1),
      h 4, (1 / p.Cθ) * (h 1 * h 3 - h 0 * h 4)] : Fin 5 → ℝ) i := rfl

/-- Zeroth component of `bvp4cVectorField`. -/
@[simp, grind =]
theorem bvp4cVectorField_apply_zero (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h 0 = h 1 := rfl

/-- First component of `bvp4cVectorField`. -/
@[simp, grind =]
theorem bvp4cVectorField_apply_one (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h 1 = h 2 := rfl

/-- Second component of `bvp4cVectorField`. -/
@[simp, grind =]
theorem bvp4cVectorField_apply_two (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h 2 =
      (1 / p.A1) * (2 * (h 1) ^ 2 - h 0 * h 2 + p.K * h 1 + p.Fr * (h 1) ^ 2 + p.M * h 1) := rfl

/-- Third component of `bvp4cVectorField`. -/
@[simp, grind =]
theorem bvp4cVectorField_apply_three (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h 3 = h 4 := rfl

/-- Fourth component of `bvp4cVectorField`. -/
@[simp, grind =]
theorem bvp4cVectorField_apply_four (p : ODEParams) (h : Fin 5 → ℝ) :
    bvp4cVectorField p h 4 = (1 / p.Cθ) * (h 1 * h 3 - h 0 * h 4) := rfl

/-- Classical `C^1` solution predicate for the 5-component first-order `bvp4c` ODE boundary-value
problem on `[0, ∞)`. -/
def IsBvp4cSol (p : ODEParams) (h : ℝ → Fin 5 → ℝ) : Prop :=
  (∀ η ∈ Set.Ici (0 : ℝ),
    HasDerivWithinAt h (bvp4cVectorField p (h η)) (Set.Ici 0) η) ∧
  ContinuousOn (fun η ↦ bvp4cVectorField p (h η)) (Set.Ici 0) ∧
  h 0 0 = p.S ∧
  h 0 1 = 1 + p.A1 * p.lam * h 0 2 ∧
  h 0 3 = 1 + p.del * h 0 4 ∧
  Tendsto (fun η ↦ h η 1) atTop (𝓝 0) ∧
  Tendsto (fun η ↦ h η 3) atTop (𝓝 0)

/-- Definitional characterization of `IsBvp4cSol`. -/
theorem isBvp4cSol_def (p : ODEParams) (h : ℝ → Fin 5 → ℝ) :
    IsBvp4cSol p h ↔
      (∀ η ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt h (bvp4cVectorField p (h η)) (Set.Ici 0) η) ∧
      ContinuousOn (fun η ↦ bvp4cVectorField p (h η)) (Set.Ici 0) ∧
      h 0 0 = p.S ∧ h 0 1 = 1 + p.A1 * p.lam * h 0 2 ∧ h 0 3 = 1 + p.del * h 0 4 ∧
      Tendsto (fun η ↦ h η 1) atTop (𝓝 0) ∧ Tendsto (fun η ↦ h η 3) atTop (𝓝 0) := Iff.rfl

/-- Equivalence characterization of `IsBvp4cSol`. -/
@[simp, grind =]
theorem isBvp4cSol_iff (p : ODEParams) (h : ℝ → Fin 5 → ℝ) :
    IsBvp4cSol p h ↔
      (∀ η ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt h (bvp4cVectorField p (h η)) (Set.Ici 0) η) ∧
      ContinuousOn (fun η ↦ bvp4cVectorField p (h η)) (Set.Ici 0) ∧
      h 0 0 = p.S ∧ h 0 1 = 1 + p.A1 * p.lam * h 0 2 ∧ h 0 3 = 1 + p.del * h 0 4 ∧
      Tendsto (fun η ↦ h η 1) atTop (𝓝 0) ∧ Tendsto (fun η ↦ h η 3) atTop (𝓝 0) := Iff.rfl

/-- Literal `θ''` expression printed in the paper's `bvp4c` display, kept separately for errata
comparison. -/
noncomputable def paperBvp4cThetaSecond (pr kRatio rhoCpRatio r h1 h2 h4 h5 : ℝ) : ℝ :=
  (pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) * (h2 * h4 - h1 * h5)

/-- Definitional unfolding of `paperBvp4cThetaSecond`. -/
theorem paperBvp4cThetaSecond_def (pr kRatio rhoCpRatio r h1 h2 h4 h5 : ℝ) :
    paperBvp4cThetaSecond pr kRatio rhoCpRatio r h1 h2 h4 h5 =
      (pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) * (h2 * h4 - h1 * h5) := rfl

/-- Pointwise unfolding of `paperBvp4cThetaSecond`. -/
@[simp, grind =]
theorem paperBvp4cThetaSecond_apply (pr kRatio rhoCpRatio r h1 h2 h4 h5 : ℝ) :
    paperBvp4cThetaSecond pr kRatio rhoCpRatio r h1 h2 h4 h5 =
      (pr * (rhoCpRatio / kRatio) + (3 / 4 : ℝ) * r) * (h2 * h4 - h1 * h5) := rfl

private lemma hasDerivWithinAt_pi_iff {n : ℕ} {h : ℝ → Fin n → ℝ} {v : Fin n → ℝ}
    {s : Set ℝ} {η : ℝ} :
    HasDerivWithinAt h v s η ↔ ∀ i, HasDerivWithinAt (fun x ↦ h x i) (v i) s η := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt]
  have hpi : ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i)) =
      ContinuousLinearMap.toSpanSingleton ℝ v := by ext x; simp
  rw [← hpi]
  exact hasFDerivWithinAt_pi (φ := fun i x ↦ h x i) (φ' := fun i ↦ .toSpanSingleton ℝ (v i))

/-- Any 5-component solution of the first-order `bvp4c` system projects to a classical reduced
momentum-energy BVP solution whenever `p.A1 ≠ 0` and `p.Cθ ≠ 0`. -/
theorem IsBvp4cSol.isReducedODEBVPSol {p : ODEParams} {h : ℝ → Fin 5 → ℝ} (hh : IsBvp4cSol p h)
    (hA1 : p.A1 ≠ 0) (hCθ : p.Cθ ≠ 0) :
    IsReducedODEBVPSol p (fun η ↦ h η 0) (fun η ↦ h η 3) := by
  let f : ℝ → ℝ := fun η ↦ h η 0; let θ : ℝ → ℝ := fun η ↦ h η 3
  have hd : ∀ (i : Fin 5) {η : ℝ}, η ∈ Set.Ici (0 : ℝ) →
      HasDerivWithinAt (fun x ↦ h x i) (bvp4cVectorField p (h η) i) (Set.Ici 0) η :=
    fun i {η} hη ↦ (hasDerivWithinAt_pi_iff.mp (hh.1 η hη)) i
  have hf1 : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv f η = h η 1 :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hd 0 hη)
  have hf1_d : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (h η 2) (Set.Ici 0) η :=
    fun η hη ↦ (hd 1 hη).congr hf1 (hf1 η hη)
  have hf2 : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv2 f η = h η 2 :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hf1_d η hη)
  have hf2_d : ∀ η ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (rayDeriv2 f) (bvp4cVectorField p (h η) 2) (Set.Ici 0) η :=
    fun η hη ↦ (hd 2 hη).congr hf2 (hf2 η hη)
  have hf3 : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv3 f η = bvp4cVectorField p (h η) 2 :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hf2_d η hη)
  have hθ1 : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv θ η = h η 4 :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hd 3 hη)
  have hθ1_d : ∀ η ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (rayDeriv θ) (bvp4cVectorField p (h η) 4) (Set.Ici 0) η :=
    fun η hη ↦ (hd 4 hη).congr hθ1 (hθ1 η hη)
  have hθ2 : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv2 θ η = bvp4cVectorField p (h η) 4 :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hθ1_d η hη)
  have hc_vec : ∀ i : Fin 5, ContinuousOn (fun η ↦ bvp4cVectorField p (h η) i) (Set.Ici 0) :=
    fun i ↦ (continuousOn_pi.mp hh.2.1) i
  refine ⟨⟨fun η hη ↦ ⟨?_, ?_, ?_, ?_⟩, (hc_vec 2).congr hf3, hh.2.2.1, ?_, ?_⟩,
    ⟨fun η hη ↦ ⟨?_, ?_, ?_⟩, (hc_vec 4).congr hθ2, ?_, hh.2.2.2.2.2.2⟩⟩
  · rw [hf1 η hη]; exact hd 0 hη
  · rw [hf2 η hη]; exact hf1_d η hη
  · rw [hf3 η hη]; exact hf2_d η hη
  · rw [momentumODEResidual_apply, hf3 η hη, hf2 η hη, hf1 η hη, bvp4cVectorField_apply_two]
    field_simp [hA1]; ring
  · rw [hf1 0 self_mem_Ici, hf2 0 self_mem_Ici]; exact hh.2.2.2.1
  · exact hh.2.2.2.2.2.1.congr'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη using (hf1 η hη).symm)
  · rw [hθ1 η hη]; exact hd 3 hη
  · rw [hθ2 η hη]; exact hθ1_d η hη
  · rw [energyODEResidual_apply, hθ2 η hη, hθ1 η hη, hf1 η hη, bvp4cVectorField_apply_four]
    field_simp [hCθ]; ring
  · rw [hθ1 0 self_mem_Ici]; exact hh.2.2.2.2.1

/-- Equivalence between classical solutions of the reduced momentum-energy BVP and 5-component
solutions of the `bvp4c` first-order ODE system when `p.A1 ≠ 0` and `p.Cθ ≠ 0`. -/
theorem isReducedODEBVPSol_iff_isBvp4cSol {p : ODEParams} {f θ : ℝ → ℝ}
    (hA1 : p.A1 ≠ 0) (hCθ : p.Cθ ≠ 0) :
    IsReducedODEBVPSol p f θ ↔
      IsBvp4cSol p (fun η ↦ ![f η, rayDeriv f η, rayDeriv2 f η, θ η, rayDeriv θ η]) := by
  let h : ℝ → Fin 5 → ℝ := fun η ↦ ![f η, rayDeriv f η, rayDeriv2 f η, θ η, rayDeriv θ η]
  refine ⟨fun ⟨hf, hθ⟩ ↦ ?_, fun hh ↦ hh.isReducedODEBVPSol hA1 hCθ⟩
  have h_vec2 : ∀ η ∈ Set.Ici (0 : ℝ), bvp4cVectorField p (h η) 2 = rayDeriv3 f η := fun η hη ↦ by
    have hres := hf.momentumODEResidual_eq_zero hη
    simp only [momentumODEResidual_apply, bvp4cVectorField_apply_two, h, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hres ⊢
    field_simp [hA1]; linarith
  have h_vec4 : ∀ η ∈ Set.Ici (0 : ℝ), bvp4cVectorField p (h η) 4 = rayDeriv2 θ η := fun η hη ↦ by
    have hres := hθ.energyODEResidual_eq_zero hη
    simp only [energyODEResidual_apply, bvp4cVectorField_apply_four, h, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hres ⊢
    field_simp [hCθ]; linarith
  refine ⟨fun η hη ↦ hasDerivWithinAt_pi_iff.mpr fun i ↦ ?_,
    continuousOn_pi.mpr fun i ↦ ?_, hf.f_zero, hf.rayDeriv_zero, hθ.theta_zero,
    hf.tendsto_rayDeriv, hθ.tendsto_theta⟩
  · fin_cases i
    · exact hf.hasDerivWithinAt_f hη
    · exact hf.hasDerivWithinAt_rayDeriv hη
    · change HasDerivWithinAt (rayDeriv2 f) (bvp4cVectorField p (h η) 2) (Set.Ici 0) η
      rw [h_vec2 η hη]; exact hf.hasDerivWithinAt_rayDeriv2 hη
    · exact hθ.hasDerivWithinAt_theta hη
    · change HasDerivWithinAt (rayDeriv θ) (bvp4cVectorField p (h η) 4) (Set.Ici 0) η
      rw [h_vec4 η hη]; exact hθ.hasDerivWithinAt_rayDeriv hη
  · fin_cases i
    · exact hf.continuousOn_rayDeriv
    · exact hf.continuousOn_rayDeriv2
    · exact hf.continuousOn_rayDeriv3.congr h_vec2
    · exact hθ.continuousOn_rayDeriv
    · exact hθ.continuousOn_rayDeriv2.congr h_vec4

/-! ### Integral Balance and Maximum-Principle Qualitative Theorems -/

/-- Exact integral identity on `[0, R]` obtained by integrating the momentum equation. -/
theorem momentum_integral_identity {p : ODEParams} {f : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hf : IsReducedMomentumSol p f) :
    -p.A1 * rayDeriv2 f 0 + p.A1 * rayDeriv2 f R + f R * rayDeriv f R -
        p.S * rayDeriv f 0 =
      (3 + p.Fr) * (∫ η in (0 : ℝ)..R, (rayDeriv f η) ^ 2) + (p.K + p.M) * (f R - p.S) := by
  let F : ℝ → ℝ := fun η ↦ p.A1 * rayDeriv2 f η + f η * rayDeriv f η
  let F' : ℝ → ℝ := fun η ↦ (3 + p.Fr) * (rayDeriv f η) ^ 2 + (p.K + p.M) * rayDeriv f η
  have hIcc_sub : Set.Icc (0 : ℝ) R ⊆ Set.Ici 0 := fun _ hη ↦ hη.1
  have h_sq_int : IntervalIntegrable (fun η ↦ (rayDeriv f η) ^ 2) volume 0 R :=
    ((hf.continuousOn_rayDeriv.pow 2).mono hIcc_sub).intervalIntegrable_of_Icc hR
  have h_f'_int : IntervalIntegrable (rayDeriv f) volume 0 R :=
    (hf.continuousOn_rayDeriv.mono hIcc_sub).intervalIntegrable_of_Icc hR
  have hF_deriv : ∀ η ∈ Set.Ioo (0 : ℝ) R, HasDerivAt F (F' η) η := fun η hη ↦ by
    have hsum := ((hasDerivAt_rayDeriv_of_pos hη.1
      (hf.hasDerivWithinAt_rayDeriv2 hη.1.le)).const_mul p.A1).add
      ((hasDerivAt_rayDeriv_of_pos hη.1 (hf.hasDerivWithinAt_f hη.1.le)).mul
        (hasDerivAt_rayDeriv_of_pos hη.1 (hf.hasDerivWithinAt_rayDeriv hη.1.le)))
    have hres := hf.momentumODEResidual_eq_zero hη.1.le
    rw [momentumODEResidual_apply] at hres
    exact hsum.congr_deriv (by dsimp only [F']; linarith)
  have h_ftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
    (((continuousOn_const.mul hf.continuousOn_rayDeriv2).add
      (hf.continuousOn_f.mul hf.continuousOn_rayDeriv)).mono hIcc_sub) hF_deriv
    ((h_sq_int.const_mul (3 + p.Fr)).add (h_f'_int.const_mul (p.K + p.M)))
  have h_ftc_f : ∫ η in (0 : ℝ)..R, rayDeriv f η = f R - p.S := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR (hf.continuousOn_f.mono hIcc_sub)
      (fun η hη ↦ hasDerivAt_rayDeriv_of_pos hη.1 (hf.hasDerivWithinAt_f hη.1.le)) h_f'_int,
      hf.f_zero]
  have h_split : ∫ η in (0 : ℝ)..R, F' η = (3 + p.Fr) * (∫ η in (0 : ℝ)..R, (rayDeriv f η) ^ 2) +
      (p.K + p.M) * (∫ η in (0 : ℝ)..R, rayDeriv f η) := by
    dsimp only [F']
    rw [intervalIntegral.integral_add (h_sq_int.const_mul _) (h_f'_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [h_split, h_ftc_f] at h_ftc_F; rw [h_ftc_F]
  simp only [Pi.add_apply, Pi.mul_apply, hf.f_zero]; ring

private lemma exists_gt_of_hasDerivWithinAt_pos {g : ℝ → ℝ} {g'a a b : ℝ} (hab : a < b)
    (hg : HasDerivWithinAt g g'a (Set.Ici a) a) (hg'a : 0 < g'a) :
    ∃ x ∈ Set.Ioo a b, g a < g x := by
  have hslope : Tendsto (slope g a) (𝓝[>] a) (𝓝 g'a) :=
    (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 hg.Ioi_of_Ici
  obtain ⟨x, hx_pos, hx_mem⟩ :=
    ((hslope.eventually (Ioi_mem_nhds hg'a)).and (Ioo_mem_nhdsGT hab)).exists
  refine ⟨x, hx_mem, ?_⟩
  rwa [slope_def_field, lt_div_iff₀ (sub_pos.mpr hx_mem.1), zero_mul, sub_pos] at hx_pos

private lemma exists_gt_of_deriv_zero_deriv2_pos {g g' : ℝ → ℝ} {g''a a b : ℝ} (hab : a < b)
    (hg : ∀ x ∈ Set.Ici a, HasDerivWithinAt g (g' x) (Set.Ici a) x)
    (hg' : HasDerivWithinAt g' g''a (Set.Ici a) a) (hg'a : g' a = 0) (hg''a : 0 < g''a) :
    ∃ x ∈ Set.Ioo a b, g a < g x := by
  have hslope : Tendsto (slope g' a) (𝓝[>] a) (𝓝 g''a) :=
    (hasDerivWithinAt_iff_tendsto_slope' (notMem_Ioi.2 le_rfl)).1 hg'.Ioi_of_Ici
  have hev := hslope.eventually (Ioi_mem_nhds hg''a)
  rw [(nhdsGT_basis a).eventually_iff] at hev
  obtain ⟨d, had, hd⟩ := hev
  let c : ℝ := (a + min b d) / 2
  have hca : a < c := by simp only [c]; linarith [lt_min hab had]
  have hcb : c < b := by simp only [c]; linarith [lt_min hab had, min_le_left b d]
  have hcd : c < d := by simp only [c]; linarith [lt_min hab had, min_le_right b d]
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' hca
    (fun x hx ↦ (hg x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self)
    (fun x hx ↦ (hg x hx.1.le).hasDerivAt (Ici_mem_nhds hx.1))
  have hξ_pos : 0 < g' ξ := by
    have hs := hd ⟨hξ.1, hξ.2.trans hcd⟩
    rwa [slope_def_field, hg'a, sub_zero, lt_div_iff₀ (sub_pos.mpr hξ.1), zero_mul] at hs
  refine ⟨c, ⟨hca, hcb⟩, ?_⟩
  have hpos : 0 < (g c - g a) / (c - a) := hξ_eq ▸ hξ_pos
  rwa [lt_div_iff₀ (sub_pos.mpr hca), zero_mul, sub_pos] at hpos

/-- For a reduced momentum solution with `A₁ > 0`, `λ ≥ 0`, `2 + Fr > 0`, and `K + M ≥ 0`, the
wall shear stress `f''(0)` is strictly negative and the velocity profile satisfies `f'(η) ≤ 1` for
all `η ≥ 0` (with `f'(0) < 1` when `λ > 0`). -/
theorem rayDeriv2_zero_neg_of_momentum {p : ODEParams} {f : ℝ → ℝ}
    (hA1 : 0 < p.A1) (hlam : 0 ≤ p.lam) (hFr : 0 < 2 + p.Fr) (hKM : 0 ≤ p.K + p.M)
    (hf : IsReducedMomentumSol p f) :
    rayDeriv2 f 0 < 0 ∧ (∀ η ∈ Set.Ici (0 : ℝ), rayDeriv f η ≤ 1) ∧
      (0 < p.lam → rayDeriv f 0 < 1) := by
  let u : ℝ → ℝ := rayDeriv f
  have h_no_bump : ¬ ∃ η₁ ∈ Set.Ici (0 : ℝ), u 0 < u η₁ ∧ 0 < u η₁ := by
    rintro ⟨η₁, hη₁, h_gt0, h_pos⟩
    have hη₁_pos : 0 < η₁ := lt_of_le_of_ne hη₁ (fun h0 ↦ by subst h0; exact lt_irrefl _ h_gt0)
    have hev := hf.tendsto_rayDeriv.eventually (Iio_mem_nhds h_pos)
    rw [eventually_atTop] at hev; obtain ⟨R₀, hR₀⟩ := hev
    let R : ℝ := max (η₁ + 1) R₀
    have hη₁R : η₁ < R := lt_of_lt_of_le (lt_add_one η₁) (le_max_left _ _)
    have huR : u R < u η₁ := hR₀ R (le_max_right _ _)
    obtain ⟨η₀, hη₀_mem, hη₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, left_mem_Icc.mpr (hη₁_pos.trans hη₁R).le⟩
      (hf.continuousOn_rayDeriv.mono (fun _ hx ↦ hx.1))
    have hη₀_pos : 0 < η₀ := lt_of_le_of_ne hη₀_mem.1 fun h0 ↦ by
      have hle : u η₁ ≤ u η₀ := hη₀_max ⟨hη₁, hη₁R.le⟩; rw [← h0] at hle; linarith
    have hη₀_ltR : η₀ < R := lt_of_le_of_ne hη₀_mem.2 fun hR ↦ by
      have hle : u η₁ ≤ u η₀ := hη₀_max ⟨hη₁, hη₁R.le⟩; rw [hR] at hle; linarith
    have hu'_eq0 : rayDeriv2 f η₀ = 0 :=
      (hη₀_max.isLocalMax (Icc_mem_nhds hη₀_pos hη₀_ltR)).hasDerivAt_eq_zero
        (hasDerivAt_rayDeriv_of_pos hη₀_pos (hf.hasDerivWithinAt_rayDeriv hη₀_mem.1))
    have hu''_le0 : rayDeriv3 f η₀ ≤ 0 := by
      by_contra! hu''_pos
      obtain ⟨x, hx_mem, hx_gt⟩ := exists_gt_of_deriv_zero_deriv2_pos hη₀_ltR
        (fun x hx ↦ (hf.hasDerivWithinAt_rayDeriv (hη₀_mem.1.trans hx)).mono
          (Ici_subset_Ici.mpr hη₀_mem.1))
        ((hf.hasDerivWithinAt_rayDeriv2 hη₀_mem.1).mono (Ici_subset_Ici.mpr hη₀_mem.1))
        hu'_eq0 hu''_pos
      have hle : u x ≤ u η₀ := hη₀_max ⟨hη₀_mem.1.trans hx_mem.1.le, hx_mem.2.le⟩; linarith
    have hres := hf.momentumODEResidual_eq_zero hη₀_mem.1
    simp only [momentumODEResidual_apply] at hres
    have hu_pos : 0 < u η₀ := h_pos.trans_le (hη₀_max ⟨hη₁, hη₁R.le⟩)
    have h_lhs : p.A1 * rayDeriv3 f η₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA1.le hu''_le0
    have h_rhs : 0 < (2 + p.Fr) * (u η₀) ^ 2 + (p.K + p.M) * u η₀ :=
      add_pos_of_pos_of_nonneg (mul_pos hFr (sq_pos_of_pos hu_pos)) (mul_nonneg hKM hu_pos.le)
    change p.A1 * rayDeriv3 f η₀ + f η₀ * rayDeriv2 f η₀ - (2 + p.Fr) * u η₀ ^ 2 -
      (p.K + p.M) * u η₀ = 0 at hres
    rw [hu'_eq0, mul_zero, add_zero] at hres; linarith
  have h_wall_neg : rayDeriv2 f 0 < 0 := by
    by_contra! h_ge0
    have hbc0 : u 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 := hf.rayDeriv_zero
    have hu0_pos : 0 < u 0 := zero_lt_one.trans_le (by
      linarith [mul_nonneg (mul_nonneg hA1.le hlam) h_ge0])
    rcases h_ge0.eq_or_lt with h_eq0 | h_gt0
    · have hres0 := hf.momentumODEResidual_eq_zero self_mem_Ici
      simp only [momentumODEResidual_apply] at hres0
      have hu0_eq1 : rayDeriv f 0 = 1 := by
        change u 0 = 1 at *; rw [hbc0, ← h_eq0, mul_zero, add_zero]
      rw [← h_eq0, hu0_eq1, one_pow, mul_one, mul_one, mul_zero, add_zero] at hres0
      have hu''0_pos : 0 < rayDeriv3 f 0 :=
        (pos_iff_pos_of_mul_pos (by linarith : 0 < p.A1 * rayDeriv3 f 0)).mp hA1
      obtain ⟨η₁, hη₁_mem, hη₁_gt⟩ := exists_gt_of_deriv_zero_deriv2_pos zero_lt_one
        (fun x hx ↦ hf.hasDerivWithinAt_rayDeriv hx) (hf.hasDerivWithinAt_rayDeriv2 self_mem_Ici)
        h_eq0.symm hu''0_pos
      exact h_no_bump ⟨η₁, hη₁_mem.1.le, hη₁_gt, hu0_pos.trans hη₁_gt⟩
    · obtain ⟨η₁, hη₁_mem, hη₁_gt⟩ := exists_gt_of_hasDerivWithinAt_pos zero_lt_one
        (hf.hasDerivWithinAt_rayDeriv self_mem_Ici) h_gt0
      exact h_no_bump ⟨η₁, hη₁_mem.1.le, hη₁_gt, hu0_pos.trans hη₁_gt⟩
  have hu_le1 : ∀ η ∈ Set.Ici (0 : ℝ), u η ≤ 1 := by
    have hu0_le1 : u 0 ≤ 1 := by
      have hbc : u 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 := hf.rayDeriv_zero
      linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hA1.le hlam) h_wall_neg.le]
    intro η hη; by_contra! h_gt1
    exact h_no_bump ⟨η, hη, lt_of_le_of_lt hu0_le1 h_gt1, zero_lt_one.trans h_gt1⟩
  refine ⟨h_wall_neg, hu_le1, fun hlam_pos ↦ ?_⟩
  rw [hf.rayDeriv_zero]; linarith [mul_neg_of_pos_of_neg (mul_pos hA1 hlam_pos) h_wall_neg]

private lemma integratingFactor_hasDerivAt {p : ODEParams} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) :
    let E : ℝ → ℝ := fun η ↦ Real.exp ((1 / p.Cθ) * ∫ x in (0 : ℝ)..η, f (max x 0))
    ∀ η ∈ Set.Ici (0 : ℝ), HasDerivAt E ((f η / p.Cθ) * E η) η := by
  intro E η hη
  have hfExt_cont : Continuous (fun x ↦ f (max x 0)) :=
    hf_cont.comp_continuous (continuous_id.max continuous_const) (fun x ↦ le_max_right x 0)
  have h_exp := ((hfExt_cont.integral_hasStrictDerivAt 0 η).hasDerivAt.const_mul (1 / p.Cθ)).exp
  rw [congrArg f (max_eq_left hη)] at h_exp
  exact h_exp.congr_deriv (by ring)

private lemma integratingFactor_mul_deriv_hasDerivWithinAt {p : ODEParams} {f θ : ℝ → ℝ}
    (hCθ : p.Cθ ≠ 0) (hf_cont : ContinuousOn f (Set.Ici 0)) (hθ : IsReducedEnergySol p f θ) :
    let E : ℝ → ℝ := fun η ↦ Real.exp ((1 / p.Cθ) * ∫ x in (0 : ℝ)..η, f (max x 0))
    let G : ℝ → ℝ := fun η ↦ E η * rayDeriv θ η
    ∀ η ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt G ((E η / p.Cθ) * (rayDeriv f η * θ η)) (Set.Ici 0) η := by
  intro E G η hη
  have hE : HasDerivWithinAt E ((f η / p.Cθ) * E η) (Set.Ici 0) η :=
    (integratingFactor_hasDerivAt (p := p) hf_cont η hη).hasDerivWithinAt
  have hres := hθ.energyODEResidual_eq_zero hη; simp only [energyODEResidual_apply] at hres
  have h_eq : f η * rayDeriv θ η + p.Cθ * rayDeriv2 θ η = rayDeriv f η * θ η := by linarith
  exact (hE.mul (hθ.hasDerivWithinAt_rayDeriv hη)).congr_deriv
    (by field_simp [hCθ]; rw [h_eq]; ring)

/-- Nonnegativity of `θ` on `[0, ∞)` for a reduced energy solution with `C_θ > 0`, `δ ≥ 0`,
continuous `f`, and `f' ≥ 0` on `[0, ∞)`. Continuity of `f` guards against totalized jumps of
`rayDeriv f`. -/
theorem theta_nonneg_of_energy {p : ODEParams} {f θ : ℝ → ℝ}
    (hCθ : 0 < p.Cθ) (hdel : 0 ≤ p.del) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf' : ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ rayDeriv f η) (hθ : IsReducedEnergySol p f θ) :
    ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ θ η := by
  intro η₁ hη₁; by_contra! h_neg
  have hev := hθ.tendsto_theta.eventually (Ioi_mem_nhds (by linarith : θ η₁ / 2 < 0))
  rw [eventually_atTop] at hev; obtain ⟨R₀, hR₀⟩ := hev
  let R : ℝ := max (η₁ + 1) R₀
  have hη₁R : η₁ < R := lt_of_lt_of_le (lt_add_one η₁) (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_le_of_lt hη₁ hη₁R
  have hθR : θ η₁ < θ R := by have := hR₀ R (le_max_right _ _); linarith
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hR_pos.le⟩ (hθ.continuousOn_theta.mono (fun _ hx ↦ hx.1))
  have hη₀_neg : θ η₀ < 0 := (hη₀_min ⟨hη₁, hη₁R.le⟩ : θ η₀ ≤ θ η₁).trans_lt h_neg
  have hη₀_ltR : η₀ < R := lt_of_le_of_ne hη₀_mem.2 fun hR ↦ by
    have hle : θ η₀ ≤ θ η₁ := hη₀_min ⟨hη₁, hη₁R.le⟩; rw [hR] at hle; linarith
  rcases hη₀_mem.1.eq_or_lt with h0_eq | hη₀_pos
  · have hθ'_nonneg : 0 ≤ rayDeriv θ 0 := by
      by_contra! hθ'_neg
      obtain ⟨x, hx_mem, hx_gt⟩ := exists_gt_of_hasDerivWithinAt_pos hR_pos
        (hθ.hasDerivWithinAt_theta self_mem_Ici).neg (neg_pos.mpr hθ'_neg)
      have hle : θ η₀ ≤ θ x := hη₀_min ⟨hx_mem.1.le, hx_mem.2.le⟩
      change -θ 0 < -θ x at hx_gt; rw [← h0_eq] at hle; linarith
    have hθ0_ge1 : 1 ≤ θ 0 := by rw [hθ.theta_zero]; linarith [mul_nonneg hdel hθ'_nonneg]
    rw [h0_eq] at hθ0_ge1; linarith
  · have hθ'_eq0 : rayDeriv θ η₀ = 0 :=
      (hη₀_min.isLocalMin (Icc_mem_nhds hη₀_pos hη₀_ltR)).hasDerivAt_eq_zero
        (hasDerivAt_rayDeriv_of_pos hη₀_pos (hθ.hasDerivWithinAt_theta hη₀_mem.1))
    let T : Set ℝ := {η ∈ Set.Icc η₀ R | 0 ≤ θ η}
    have hT_cont : ContinuousOn θ (Set.Icc η₀ R) :=
      hθ.continuousOn_theta.mono (fun _ hx ↦ hη₀_mem.1.trans hx.1)
    have hT_closed : IsClosed T := hT_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨b, hb_mem, hb_le, hb_lt⟩ :
        ∃ b ∈ Set.Ioc η₀ R, (∀ η ∈ Set.Icc η₀ b, θ η ≤ 0) ∧ θ η₀ < θ b := by
      by_cases hT : T.Nonempty
      · let b : ℝ := sInf T
        have hb_bdd : BddBelow T := ⟨η₀, fun _ hx ↦ hx.1.1⟩
        have hbT : b ∈ T := hT_closed.csInf_mem hT hb_bdd
        have hb_gt : η₀ < b := lt_of_le_of_ne hbT.1.1 fun h ↦ by rw [← h] at hbT; linarith [hbT.2]
        refine ⟨b, ⟨hb_gt, hbT.1.2⟩, fun η hη ↦ ?_, hη₀_neg.trans_le hbT.2⟩
        rcases hη.2.eq_or_lt with rfl | hη_lt
        · have hc_at : ContinuousWithinAt θ (Set.Ico η₀ b) b :=
            (hθ.continuousOn_theta b (hη₀_mem.1.trans hbT.1.1)).mono
              (fun _ hx ↦ hη₀_mem.1.trans hx.1)
          have h_ev : ∀ᶠ x in 𝓝[Set.Ico η₀ b] b, θ x ≤ 0 := by
            filter_upwards [self_mem_nhdsWithin] with x hx
            by_contra! hx_pos
            exact not_le.mpr hx.2 (csInf_le hb_bdd ⟨⟨hx.1, hx.2.le.trans hbT.1.2⟩, hx_pos.le⟩)
          have h_neBot : (𝓝[Set.Ico η₀ b] b).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico hb_gt.ne]; exact right_mem_Icc.mpr hb_gt.le)
          exact le_of_tendsto hc_at.tendsto h_ev
        · by_contra! hη_pos
          exact not_lt.mpr (csInf_le hb_bdd ⟨⟨hη.1, hη_lt.le.trans hbT.1.2⟩, hη_pos.le⟩) hη_lt
      · refine ⟨R, ⟨hη₀_ltR, le_rfl⟩, fun η hη ↦ ?_,
            (hη₀_min ⟨hη₁, hη₁R.le⟩ : θ η₀ ≤ θ η₁).trans_lt hθR⟩
        by_contra! hη_pos; exact hT ⟨η, hη, hη_pos.le⟩
    let E : ℝ → ℝ := fun η ↦ Real.exp ((1 / p.Cθ) * ∫ x in (0 : ℝ)..η, f (max x 0))
    let G : ℝ → ℝ := fun η ↦ E η * rayDeriv θ η
    have hE_cont : ContinuousOn E (Set.Icc η₀ b) := fun η hη ↦
      (integratingFactor_hasDerivAt (p := p) hf_cont η
        (hη₀_mem.1.trans hη.1)).continuousAt.continuousWithinAt
    have hG_anti : AntitoneOn G (Set.Icc η₀ b) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc η₀ b)
        (hE_cont.mul (hθ.continuousOn_rayDeriv.mono (fun _ hx ↦ hη₀_mem.1.trans hx.1)))
        (fun η hη ↦ (integratingFactor_mul_deriv_hasDerivWithinAt hCθ.ne' hf_cont hθ η
          (hη₀_mem.1.trans (interior_subset hη).1)).mono
          (fun _ hx ↦ hη₀_mem.1.trans (interior_subset hx).1))
        fun η hη ↦ by
          rw [interior_Icc] at hη
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Real.exp_pos _).le hCθ.le)
            (mul_nonpos_of_nonneg_of_nonpos (hf' η (hη₀_mem.1.trans hη.1.le))
              (hb_le η ⟨hη.1.le, hη.2.le⟩))
    have hG0 : G η₀ = 0 := mul_eq_zero_of_right _ hθ'_eq0
    have hθ'_nonpos : ∀ η ∈ Set.Icc η₀ b, rayDeriv θ η ≤ 0 := fun η hη ↦
      (mul_nonpos_iff.mp
        (hG0 ▸ hG_anti ⟨le_rfl, hb_mem.1.le⟩ hη hη.1 : E η * rayDeriv θ η ≤ 0)).elim
        And.right fun h ↦ absurd (Real.exp_pos _) (not_lt.mpr h.1)
    have hθ_anti : AntitoneOn θ (Set.Icc η₀ b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc η₀ b)
        (hθ.continuousOn_theta.mono (fun _ hx ↦ hη₀_mem.1.trans hx.1))
        (fun η hη ↦ ?_) (fun η hη ↦ hθ'_nonpos η (interior_subset hη))
      rw [interior_Icc] at hη
      exact (hasDerivAt_rayDeriv_of_pos (hη₀_mem.1.trans_lt hη.1)
        (hθ.hasDerivWithinAt_theta (hη₀_mem.1.trans hη.1.le))).hasDerivWithinAt
    have hθb_le : θ b ≤ θ η₀ := hθ_anti ⟨le_rfl, hb_mem.1.le⟩ ⟨hb_mem.1.le, le_rfl⟩ hb_mem.1.le
    linarith

private lemma intervalIntegral_continuousOn_Icc {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (fun t ↦ ∫ s in a..t, g s) (Set.Icc a b) := by
  have hi : IntegrableOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab (by simp)).mp hg
  have hc := intervalIntegral.continuousOn_primitive_interval hi
  rwa [Set.uIcc_of_le hab] at hc

private lemma rayDeriv_intervalIntegrable_of_pos {f : ℝ → ℝ} {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (hf_nonneg : ∀ η ∈ Set.Ici (0 : ℝ), 0 ≤ rayDeriv f η) :
    IntervalIntegrable (rayDeriv f) volume 0 η₁ := by
  have hderiv_Ioo : ∀ x ∈ Set.Ioo (min 0 η₁) (max 0 η₁), HasDerivAt f (deriv f x) x := by
    intro x hx; rw [min_eq_left hη₁, max_eq_right hη₁] at hx
    have h := hasDerivAt_rayDeriv_of_pos hx.1 (hf_deriv x hx.1.le)
    rwa [rayDeriv_eq_deriv_of_pos f hx.1] at h
  have hnonneg_Ioo : ∀ x ∈ Set.Ioo (min 0 η₁) (max 0 η₁), 0 ≤ deriv f x := by
    intro x hx; rw [min_eq_left hη₁, max_eq_right hη₁] at hx
    rw [← rayDeriv_eq_deriv_of_pos f hx.1]; exact hf_nonneg x hx.1.le
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    ((Set.uIcc_of_le hη₁).symm ▸ hf_cont.mono (fun _ hx ↦ hx.1)) hderiv_Ioo hnonneg_Ioo
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hη₁, integrableOn_Ioc_iff_integrableOn_Ioo]
    at hint ⊢
  exact hint.congr_fun (fun x hx ↦ (rayDeriv_eq_deriv_of_pos f hx.1).symm) measurableSet_Ioo

/-- Strict positivity of `θ` on `[0, ∞)` for a reduced energy solution with `C_θ > 0`, `δ ≥ 0`,
and `f' > 0` on `[0, ∞)`. -/
theorem theta_pos_of_energy {p : ODEParams} {f θ : ℝ → ℝ}
    (hCθ : 0 < p.Cθ) (hdel : 0 ≤ p.del)
    (hf' : ∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv f η) (hθ : IsReducedEnergySol p f θ) :
    ∀ η ∈ Set.Ici (0 : ℝ), 0 < θ η := by
  have hf_deriv : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η :=
    fun η hη ↦ (differentiableWithinAt_of_derivWithin_ne_zero (hf' η hη).ne').hasDerivWithinAt
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun η hη ↦ (hf_deriv η hη).continuousWithinAt
  have hθ_nonneg := theta_nonneg_of_energy hCθ hdel hf_cont (fun η hη ↦ (hf' η hη).le) hθ
  intro η₁ hη₁
  by_contra! h_le0
  have hθ_eq0 : θ η₁ = 0 := le_antisymm h_le0 (hθ_nonneg η₁ hη₁)
  rcases hη₁.eq_or_lt with h0_eq | hη₁_pos
  · have hθ0 : θ 0 = 0 := by rwa [← h0_eq] at hθ_eq0
    have hbc := hθ.theta_zero; rw [hθ0] at hbc
    have hθ'0_neg : rayDeriv θ 0 < 0 := by nlinarith
    obtain ⟨x, hx_mem, hx_gt⟩ := exists_gt_of_hasDerivWithinAt_pos zero_lt_one
      (hθ.hasDerivWithinAt_theta self_mem_Ici).neg (neg_pos.mpr hθ'0_neg)
    have hx_neg : θ x < 0 := by change -θ 0 < -θ x at hx_gt; linarith
    exact absurd hx_neg (not_lt.mpr (hθ_nonneg x hx_mem.1.le))
  · have h_lmin : IsLocalMin θ η₁ := Filter.Eventually.mono (Ici_mem_nhds hη₁_pos) fun η hη ↦ by
      rw [hθ_eq0]; exact hθ_nonneg η hη
    have hθ'1_eq0 : rayDeriv θ η₁ = 0 :=
      h_lmin.hasDerivAt_eq_zero (hasDerivAt_rayDeriv_of_pos hη₁_pos (hθ.hasDerivWithinAt_theta hη₁))
    let y₁ : ℝ → ℝ := fun s ↦ θ (η₁ - s)
    let y₂ : ℝ → ℝ := fun s ↦ rayDeriv θ (η₁ - s)
    let W : ℝ → ℝ := fun s ↦ y₁ s ^ 2 + y₂ s ^ 2
    let W' : ℝ → ℝ := fun s ↦ -2 * y₁ s * y₂ s - 2 * y₂ s * rayDeriv2 θ (η₁ - s)
    let K : ℝ → ℝ := fun s ↦ 1 + rayDeriv f (η₁ - s) / p.Cθ + 2 * |f (η₁ - s)| / p.Cθ
    have h_maps : Set.MapsTo (fun s ↦ η₁ - s) (Set.Icc 0 η₁) (Set.Ici 0) :=
      fun _ hs ↦ sub_nonneg.mpr hs.2
    have hW_deriv : ∀ s ∈ Set.Icc 0 η₁, HasDerivWithinAt W (W' s) (Set.Icc 0 η₁) s := by
      intro s hs
      have hsub : HasDerivWithinAt (fun t ↦ η₁ - t) (-1) (Set.Icc 0 η₁) s := by
        simpa using (hasDerivWithinAt_id s (Set.Icc 0 η₁)).const_sub η₁
      have hy₁ : HasDerivWithinAt y₁ (-y₂ s) (Set.Icc 0 η₁) s :=
        ((hθ.hasDerivWithinAt_theta (h_maps hs)).comp s hsub h_maps).congr_deriv
          (by dsimp only [y₂]; ring)
      have hy₂ : HasDerivWithinAt y₂ (-rayDeriv2 θ (η₁ - s)) (Set.Icc 0 η₁) s :=
        ((hθ.hasDerivWithinAt_rayDeriv (h_maps hs)).comp s hsub h_maps).congr_deriv (by ring)
      exact ((hy₁.pow 2).add (hy₂.pow 2)).congr_deriv (by dsimp only [W']; ring)
    have hW_cont : ContinuousOn W (Set.Icc 0 η₁) := fun s hs ↦ (hW_deriv s hs).continuousWithinAt
    have hW'_cont : ContinuousOn W' (Set.Icc 0 η₁) := by
      have hc_sub : ContinuousOn (fun s ↦ η₁ - s) (Set.Icc 0 η₁) :=
        (continuous_const.sub continuous_id).continuousOn
      exact ((continuousOn_const.mul (hθ.continuousOn_theta.comp hc_sub h_maps)).mul
        (hθ.continuousOn_rayDeriv.comp hc_sub h_maps)).sub
        ((continuousOn_const.mul (hθ.continuousOn_rayDeriv.comp hc_sub h_maps)).mul
          (hθ.continuousOn_rayDeriv2.comp hc_sub h_maps))
    have hW_nonneg : ∀ s, 0 ≤ W s := fun s ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hW_bound : ∀ s ∈ Set.Icc 0 η₁, W' s ≤ K s * W s := by
      intro s hs
      have hres := hθ.energyODEResidual_eq_zero (h_maps hs)
      simp only [energyODEResidual_apply] at hres
      have hW'_eq : W' s = -(2 * y₁ s * y₂ s) * (1 + rayDeriv f (η₁ - s) / p.Cθ) +
          (2 * f (η₁ - s) / p.Cθ) * y₂ s ^ 2 := by
        dsimp only [W']
        rw [show rayDeriv2 θ (η₁ - s) = (rayDeriv f (η₁ - s) * y₁ s - f (η₁ - s) * y₂ s) / p.Cθ
          from by field_simp [hCθ.ne']; linarith]
        field_simp [hCθ.ne']; ring
      have h_t1 := mul_le_mul_of_nonneg_left
        (by dsimp only [W]; nlinarith [sq_nonneg (y₁ s + y₂ s)] : -(2 * y₁ s * y₂ s) ≤ W s)
        (add_nonneg zero_le_one (div_nonneg (hf' (η₁ - s) (h_maps hs)).le hCθ.le))
      have h_t2 : (2 * f (η₁ - s) / p.Cθ) * y₂ s ^ 2 ≤ (2 * |f (η₁ - s)| / p.Cθ) * W s :=
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two) hCθ.le) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _))
            (div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hCθ.le))
      rw [hW'_eq, mul_comm (-(2 * y₁ s * y₂ s))]
      exact (add_le_add h_t1 h_t2).trans_eq (by dsimp only [K]; ring)
    have hK_nonneg : ∀ s ∈ Set.Icc 0 η₁, 0 ≤ K s := fun s hs ↦
      add_nonneg (add_nonneg zero_le_one (div_nonneg (hf' (η₁ - s) (h_maps hs)).le hCθ.le))
        (div_nonneg (mul_nonneg zero_le_two (abs_nonneg _)) hCθ.le)
    have hK_int : IntervalIntegrable K volume 0 η₁ := by
      have hf'_rev : IntervalIntegrable (fun s ↦ rayDeriv f (η₁ - s)) volume 0 η₁ := by
        simpa using ((rayDeriv_intervalIntegrable_of_pos hη₁_pos.le hf_cont hf_deriv
          (fun η hη ↦ (hf' η hη).le)).comp_sub_left η₁).symm
      have hf_rev_cont : ContinuousOn (fun s ↦ 2 * |f (η₁ - s)| / p.Cθ) (Set.uIcc 0 η₁) := by
        rw [Set.uIcc_of_le hη₁_pos.le]
        exact (continuousOn_const.mul
          (hf_cont.comp (continuous_const.sub continuous_id).continuousOn h_maps).abs).div_const
          p.Cθ
      exact (intervalIntegrable_const.add (hf'_rev.div_const p.Cθ)).add
        hf_rev_cont.intervalIntegrable
    have hW_int : IntervalIntegrable W volume 0 η₁ :=
      ((Set.uIcc_of_le hη₁_pos.le).symm ▸ hW_cont).intervalIntegrable
    let S : Set ℝ := {t ∈ Set.Icc 0 η₁ | ∫ s in (0 : ℝ)..t, W s = 0}
    have hS_closed : IsClosed S :=
      (intervalIntegral_continuousOn_Icc hη₁_pos.le hW_int).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hη₁_pos.le, intervalIntegral.integral_same⟩
    have hW_zero_of_S : ∀ t ∈ S, W t = 0 := fun t ht ↦ by
      rcases ht.1.1.eq_or_lt with rfl | ht_pos
      · simp only [W, y₁, y₂, sub_zero, hθ_eq0, hθ'1_eq0]; ring
      · by_contra! hWt_ne
        exact absurd ht.2 (intervalIntegral.integral_pos ht_pos
          (hW_cont.mono (Set.Icc_subset_Icc_right ht.1.2)) (fun _ _ ↦ hW_nonneg _)
          ⟨t, right_mem_Icc.mpr ht_pos.le, lt_of_le_of_ne (hW_nonneg t) hWt_ne.symm⟩).ne'
    have h_step : ∀ t ∈ S ∩ Set.Ico 0 η₁, ∀ v, t < v → ∃ u ∈ S, u ∈ Set.Ioc t v := by
      intro t ⟨htS, htIco⟩ v htv
      let FK : ℝ → ℝ := fun u ↦ (∫ r in (0 : ℝ)..u, K r) - ∫ r in (0 : ℝ)..t, K r
      have hFK_cont : ContinuousOn FK (Set.Icc 0 η₁) :=
        (intervalIntegral_continuousOn_Icc hη₁_pos.le hK_int).sub continuousOn_const
      have hFK_tend : Tendsto FK (𝓝[>] t) (𝓝 0) :=
        (sub_self (∫ r in (0 : ℝ)..t, K r)) ▸
          (hFK_cont t (Set.Ico_subset_Icc_self htIco)).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsGT_of_mem htIco))
      obtain ⟨u, hu_lt, hu_mem⟩ :=
        ((hFK_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
          (Ioc_mem_nhdsGT (lt_min htv htIco.2))).exists
      have hu_Icc : u ∈ Set.Icc 0 η₁ :=
        ⟨htIco.1.trans hu_mem.1.le, hu_mem.2.trans (min_le_right _ _)⟩
      have h_uIcc : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ η₁ → Set.uIcc x y ⊆ Set.uIcc 0 η₁ :=
        fun hx hxy hy ↦ by
          rw [Set.uIcc_of_le hxy, Set.uIcc_of_le hη₁_pos.le]; exact Set.Icc_subset_Icc hx hy
      have hK_tu_eq : ∫ r in t..u, K r = FK u :=
        (intervalIntegral.integral_interval_sub_left
          (hK_int.mono_set (h_uIcc le_rfl hu_Icc.1 hu_Icc.2))
          (hK_int.mono_set (h_uIcc le_rfl htIco.1 htIco.2.le))).symm
      obtain ⟨r₀, hr₀_mem, hr₀_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨t, left_mem_Icc.mpr hu_mem.1.le⟩ (hW_cont.mono (Set.Icc_subset_Icc htIco.1 hu_Icc.2))
      have h_sub_Icc : Set.Icc t r₀ ⊆ Set.Icc 0 η₁ :=
        Set.Icc_subset_Icc htIco.1 (hr₀_mem.2.trans hu_Icc.2)
      have h_ftc_W := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr₀_mem.1
        (hW_cont.mono h_sub_Icc)
        (fun r hr ↦ (hW_deriv r (h_sub_Icc ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
          (Icc_mem_nhds (htIco.1.trans_lt hr.1) (hr.2.trans_le (hr₀_mem.2.trans hu_Icc.2))))
        ((Set.uIcc_of_le hr₀_mem.1).symm ▸ (hW'_cont.mono h_sub_Icc)).intervalIntegrable
      have hK_tr0 := hK_int.mono_set (h_uIcc htIco.1 hr₀_mem.1 (hr₀_mem.2.trans hu_Icc.2))
      have hK_tu := hK_int.mono_set (h_uIcc htIco.1 hu_mem.1.le hu_Icc.2)
      have hW_int_tr0 : W r₀ ≤ (1 / 2 : ℝ) * W r₀ := calc
        W r₀ = ∫ r in t..r₀, W' r := by rw [h_ftc_W, hW_zero_of_S t htS, sub_zero]
        _ ≤ ∫ r in t..r₀, K r * W r₀ := intervalIntegral.integral_mono_on hr₀_mem.1
            ((Set.uIcc_of_le hr₀_mem.1).symm ▸ (hW'_cont.mono h_sub_Icc)).intervalIntegrable
            (hK_tr0.mul_const (W r₀)) fun r hr ↦ (hW_bound r (h_sub_Icc hr)).trans
              (mul_le_mul_of_nonneg_left (hr₀_max ⟨hr.1, hr.2.trans hr₀_mem.2⟩)
                (hK_nonneg r (h_sub_Icc hr)))
        _ = (∫ r in t..r₀, K r) * W r₀ := intervalIntegral.integral_mul_const _ _
        _ ≤ (∫ r in t..u, K r) * W r₀ := mul_le_mul_of_nonneg_right
            (intervalIntegral.integral_mono_interval le_rfl hr₀_mem.1 hr₀_mem.2
              (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioc)
                fun r hr ↦ hK_nonneg r ⟨htIco.1.trans hr.1.le, hr.2.trans hu_Icc.2⟩) hK_tu)
            (hW_nonneg r₀)
        _ ≤ (1 / 2 : ℝ) * W r₀ := by
            rw [hK_tu_eq]; exact mul_le_mul_of_nonneg_right hu_lt.le (hW_nonneg r₀)
      have hW_tu_eq0 : ∀ r ∈ Set.Icc t u, W r = 0 := fun r hr ↦
        le_antisymm ((hr₀_max hr).trans_eq (le_antisymm (by linarith) (hW_nonneg r₀)))
          (hW_nonneg r)
      have h_int_0u : ∫ s in (0 : ℝ)..u, W s = 0 := by
        have h_tu : ∫ r in t..u, W r = 0 := by
          rw [intervalIntegral.integral_congr_Ioo_of_le hu_mem.1.le
            (fun r hr ↦ hW_tu_eq0 r ⟨hr.1.le, hr.2.le⟩), intervalIntegral.integral_zero]
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hW_int.mono_set (h_uIcc le_rfl htIco.1 htIco.2.le))
          (hW_int.mono_set (h_uIcc htIco.1 hu_mem.1.le hu_Icc.2)), htS.2, h_tu, add_zero]
      exact ⟨u, ⟨hu_Icc, h_int_0u⟩, hu_mem.1, hu_mem.2.trans (min_le_left _ _)⟩
    have hS_eq : S ∩ Set.Icc 0 η₁ = S := Set.inter_eq_left.mpr fun _ h ↦ h.1
    have hW_end : W η₁ = 0 := hW_zero_of_S η₁
      (((hS_eq ▸ hS_closed).Icc_subset_of_forall_exists_gt h0S
        (fun t ht v htv ↦ h_step t ⟨ht.1, ht.2⟩ v htv)) (right_mem_Icc.mpr hη₁_pos.le))
    have hy1_end : θ 0 = 0 := by
      simpa [y₁] using le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq hW_end)
        (sq_nonneg _)
    have hy2_end : rayDeriv θ 0 = 0 := by
      simpa [y₂] using le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq hW_end)
        (sq_nonneg _)
    have hbc := hθ.theta_zero; rw [hy1_end, hy2_end, mul_zero, add_zero] at hbc; linarith

/-- Negative temperature gradient `θ'(η) < 0` everywhere on `[0, ∞)` for a reduced energy solution
with `C_θ > 0`, `δ ≥ 0`, and `f' > 0` on `[0, ∞)`. -/
theorem rayDeriv_theta_neg_of_energy {p : ODEParams} {f θ : ℝ → ℝ}
    (hCθ : 0 < p.Cθ) (hdel : 0 ≤ p.del)
    (hf' : ∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv f η) (hθ : IsReducedEnergySol p f θ) :
    ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv θ η < 0 := by
  have hf_deriv : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η :=
    fun η hη ↦ (differentiableWithinAt_of_derivWithin_ne_zero (hf' η hη).ne').hasDerivWithinAt
  have hf_cont : ContinuousOn f (Set.Ici 0) := fun η hη ↦ (hf_deriv η hη).continuousWithinAt
  have hθ_pos := theta_pos_of_energy hCθ hdel hf' hθ
  let E : ℝ → ℝ := fun η ↦ Real.exp ((1 / p.Cθ) * ∫ x in (0 : ℝ)..η, f (max x 0))
  let G : ℝ → ℝ := fun η ↦ E η * rayDeriv θ η
  have hE_cont : ContinuousOn E (Set.Ici 0) := fun η hη ↦
    (integratingFactor_hasDerivAt (p := p) hf_cont η hη).continuousAt.continuousWithinAt
  have hG_mono := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (hE_cont.mul hθ.continuousOn_rayDeriv)
    (fun η hη ↦ by
      rw [interior_Ici] at hη
      exact (integratingFactor_mul_deriv_hasDerivWithinAt hCθ.ne' hf_cont hθ η hη.le).mono
        interior_subset)
    (fun η hη ↦ by
      rw [interior_Ici] at hη
      exact mul_pos (div_pos (Real.exp_pos _) hCθ) (mul_pos (hf' η hη.le) (hθ_pos η hη.le)))
  intro η₀ hη₀; by_contra! h_nonneg
  have hG0 : 0 ≤ G η₀ := mul_nonneg (Real.exp_pos _).le h_nonneg
  have hθ_mono : StrictMonoOn θ (Set.Ici η₀) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := rayDeriv θ) (convex_Ici η₀)
      (hθ.continuousOn_theta.mono (Ici_subset_Ici.mpr hη₀)) (fun η hη ↦ ?_) (fun η hη ↦ ?_)
    · rw [interior_Ici] at hη
      exact (hasDerivAt_rayDeriv_of_pos (hη₀.trans_lt hη)
        (hθ.hasDerivWithinAt_theta (hη₀.trans hη.le))).hasDerivWithinAt
    · rw [interior_Ici] at hη
      exact pos_of_mul_pos_right (hG0.trans_lt (hG_mono hη₀ (hη₀.trans hη.le) hη))
        (Real.exp_pos _).le
  have h_lim : θ (η₀ + 1) ≤ 0 := ge_of_tendsto hθ.tendsto_theta
    (eventually_atTop.mpr ⟨η₀ + 1, fun η hη ↦ hθ_mono.monotoneOn
      (by simp : η₀ + 1 ∈ Set.Ici η₀) (by simp only [Set.mem_Ici]; linarith) hη⟩)
  have hη₀' : 0 ≤ η₀ := hη₀
  linarith [hθ_pos (η₀ + 1) (by simp only [Set.mem_Ici]; linarith)]

/-- Strict positivity of `θ`, negative wall temperature gradient `θ'(0) < 0`, and strict
antitonicity of `θ` on `[0, ∞)` for a reduced energy solution with `C_θ > 0`, `δ ≥ 0`, and
`f' > 0` on `[0, ∞)`. -/
theorem theta_pos_and_strictAnti_of_energy {p : ODEParams} {f θ : ℝ → ℝ}
    (hCθ : 0 < p.Cθ) (hdel : 0 ≤ p.del)
    (hf' : ∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv f η) (hθ : IsReducedEnergySol p f θ) :
    rayDeriv θ 0 < 0 ∧ (∀ η ∈ Set.Ici (0 : ℝ), 0 < θ η) ∧ StrictAntiOn θ (Set.Ici 0) :=
  have hneg := rayDeriv_theta_neg_of_energy hCθ hdel hf' hθ
  ⟨hneg 0 self_mem_Ici, theta_pos_of_energy hCθ hdel hf' hθ,
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) hθ.continuousOn_theta
      (fun η hη ↦ by
        rw [interior_Ici] at hη
        exact (hasDerivAt_rayDeriv_of_pos hη (hθ.hasDerivWithinAt_theta hη.le)).hasDerivWithinAt)
      fun η hη ↦ hneg η (interior_subset hη)⟩

/-! ### Explicit Closed-Form Exponential Witness -/

/-- Exact closed-form stream function `f` for the special case `Fr = -1`. -/
noncomputable def exactExpF (p : ODEParams) (c η : ℝ) : ℝ :=
  p.S + (1 / (c * (1 + p.A1 * p.lam * c))) * (1 - Real.exp (-c * η))

/-- Exact closed-form temperature profile `θ` for the special case `Fr = -1`. -/
noncomputable def exactExpTheta (p : ODEParams) (c η : ℝ) : ℝ :=
  (1 / (1 + p.del * c)) * Real.exp (-c * η)

/-- Definitional unfolding of `exactExpF`. -/
theorem exactExpF_def (p : ODEParams) (c : ℝ) : exactExpF p c =
    fun η ↦ p.S + (1 / (c * (1 + p.A1 * p.lam * c))) * (1 - Real.exp (-c * η)) := rfl

/-- Definitional unfolding of `exactExpTheta`. -/
theorem exactExpTheta_def (p : ODEParams) (c : ℝ) :
    exactExpTheta p c = fun η ↦ (1 / (1 + p.del * c)) * Real.exp (-c * η) := rfl

private lemma hasDerivAt_neg_mul (c η : ℝ) : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) η := by
  simpa using (hasDerivAt_id η).const_mul (-c)

private lemma hasDerivWithinAt_const_mul_exp (k c η : ℝ) :
    HasDerivWithinAt (fun x ↦ k * Real.exp (-c * x)) (-k * c * Real.exp (-c * η))
      (Set.Ici 0) η :=
  (((hasDerivAt_neg_mul c η).exp.const_mul k).congr_deriv (by ring)).hasDerivWithinAt

private lemma rayDeriv_const_mul_exp {g : ℝ → ℝ} {k c : ℝ}
    (hg : ∀ x ∈ Set.Ici (0 : ℝ), g x = k * Real.exp (-c * x)) :
    (∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g ((-k * c) * Real.exp (-c * η)) (Set.Ici 0) η) ∧
    (∀ η ∈ Set.Ici (0 : ℝ), rayDeriv g η = (-k * c) * Real.exp (-c * η)) :=
  let hd : ∀ η ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt g ((-k * c) * Real.exp (-c * η)) (Set.Ici 0) η := fun η hη ↦
    ((hasDerivWithinAt_const_mul_exp k c η).congr_deriv (by ring)).congr hg (hg η hη)
  ⟨hd, fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hd η hη)⟩

private lemma hasDerivWithinAt_exactExpF (p : ODEParams) (c η : ℝ) :
    HasDerivWithinAt (exactExpF p c)
      ((1 / (c * (1 + p.A1 * p.lam * c))) * c * Real.exp (-c * η)) (Set.Ici 0) η :=
  (((((hasDerivAt_neg_mul c η).exp.const_sub 1).const_mul
    (1 / (c * (1 + p.A1 * p.lam * c)))).const_add p.S).congr_deriv (by ring)).hasDerivWithinAt

/-- Strictly positive velocity derivative everywhere on `[0, ∞)` for `exactExpF`. -/
theorem exactExpF_rayDeriv_pos {p : ODEParams} {c : ℝ} (hA1 : 0 < p.A1) (hlam : 0 ≤ p.lam)
    (hc : 0 < c) : ∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv (exactExpF p c) η := by
  have ha_pos : 0 < 1 / (c * (1 + p.A1 * p.lam * c)) :=
    one_div_pos.mpr (mul_pos hc (by linarith [mul_nonneg (mul_nonneg hA1.le hlam) hc.le]))
  intro η hη; rw [rayDeriv_eq_of_hasDerivWithinAt hη (hasDerivWithinAt_exactExpF p c η)]
  exact mul_pos (mul_pos ha_pos hc) (Real.exp_pos _)

/-- Exact closed-form verification showing `(exactExpF p c, exactExpTheta p c)` solves the
reduced momentum-energy BVP for `Fr = -1` under the compatibility relations on `S` and `C_θ`. -/
theorem exactExpSol_isReducedODEBVPSol {p : ODEParams} {c : ℝ}
    (hA1 : 0 < p.A1) (hlam : 0 ≤ p.lam) (hdel : 0 ≤ p.del) (hc : 0 < c)
    (hFr : p.Fr = -1)
    (hS : p.S = p.A1 * c - 1 / (c * (1 + p.A1 * p.lam * c)) - (p.K + p.M) / c)
    (hCθ : p.Cθ = p.A1 - (p.K + p.M) / c ^ 2) :
    IsReducedODEBVPSol p (exactExpF p c) (exactExpTheta p c) ∧
      (∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv (exactExpF p c) η) := by
  let a : ℝ := 1 / (c * (1 + p.A1 * p.lam * c)); let B : ℝ := 1 / (1 + p.del * c)
  let f : ℝ → ℝ := exactExpF p c; let θ : ℝ → ℝ := exactExpTheta p c
  have hdenA : 0 < 1 + p.A1 * p.lam * c := by linarith [mul_nonneg (mul_nonneg hA1.le hlam) hc.le]
  have hdenB : 0 < 1 + p.del * c := by linarith [mul_nonneg hdel hc.le]
  have hf1_eq : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv f η = (a * c) * Real.exp (-c * η) :=
    fun η hη ↦ rayDeriv_eq_of_hasDerivWithinAt hη (hasDerivWithinAt_exactExpF p c η)
  obtain ⟨hf2_d, hf2_eq⟩ := rayDeriv_const_mul_exp hf1_eq
  obtain ⟨hf3_d, hf3_eq⟩ := rayDeriv_const_mul_exp hf2_eq
  have hθ1_eq : ∀ η ∈ Set.Ici (0 : ℝ), rayDeriv θ η = (-B * c) * Real.exp (-c * η) := fun η hη ↦ by
    change rayDeriv (fun x ↦ B * Real.exp (-c * x)) η = (-B * c) * Real.exp (-c * η)
    rw [rayDeriv_eq_of_hasDerivWithinAt hη (hasDerivWithinAt_const_mul_exp B c η)]
  obtain ⟨hθ2_d, hθ2_eq⟩ := rayDeriv_const_mul_exp hθ1_eq
  have h_tend_exp : Tendsto (fun η ↦ Real.exp (-c * η)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.const_mul_atTop hc)).congr fun x ↦ by simp [neg_mul])
  have hcont : ∀ k : ℝ, Continuous fun η ↦ k * Real.exp (-c * η) := fun _ ↦ by fun_prop
  refine ⟨⟨?_, ?_⟩, exactExpF_rayDeriv_pos hA1 hlam hc⟩
  · refine ⟨fun η hη ↦ ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hf1_eq η hη]; exact hasDerivWithinAt_exactExpF p c η
    · rw [rayDeriv2_apply, hf2_eq η hη]; exact hf2_d η hη
    · simp only [rayDeriv3_apply, rayDeriv2_def]; rw [hf3_eq η hη]; exact hf3_d η hη
    · simp only [momentumODEResidual_apply, rayDeriv3_apply, rayDeriv2_def]
      rw [hf3_eq η hη, hf2_eq η hη, hf1_eq η hη]
      dsimp only [f, exactExpF, a]; rw [hFr, hS]; field_simp [hc.ne']; ring
    · exact (hcont _).continuousOn.congr hf3_eq
    · simp [exactExpF]
    · rw [rayDeriv2_apply, hf1_eq 0 self_mem_Ici, hf2_eq 0 self_mem_Ici]
      simp only [mul_zero, Real.exp_zero, mul_one, a]; field_simp [hc.ne', hdenA.ne']; ring
    · have h1 := h_tend_exp.const_mul (a * c); rw [mul_zero] at h1; refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with η hη using (hf1_eq η hη).symm
  · refine ⟨fun η hη ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [hθ1_eq η hη]; exact (hasDerivWithinAt_const_mul_exp B c η).congr_deriv (by ring)
    · rw [rayDeriv2_apply, hθ2_eq η hη]; exact hθ2_d η hη
    · simp only [energyODEResidual_apply, rayDeriv2_apply]
      rw [hθ2_eq η hη, hθ1_eq η hη, hf1_eq η hη]
      dsimp only [f, θ, exactExpF, exactExpTheta, a, B]; rw [hS, hCθ]; field_simp [hc.ne']; ring
    · exact (hcont _).continuousOn.congr hθ2_eq
    · rw [hθ1_eq 0 self_mem_Ici]; simp only [exactExpTheta, mul_zero, Real.exp_zero, mul_one, B]
      field_simp [hdenB.ne']; ring
    · have h1 := h_tend_exp.const_mul B; rw [mul_zero] at h1; exact h1

/-- Concrete non-degenerate parameter witness (`A₁ = 1, K = 1, Fr = -1, M = 1, C_θ = 1/2,
S = 3/4, λ = 1/2, δ = 1/2`) matching `c = 2`. -/
noncomputable def concreteExactExpParams : ODEParams where
  A1 := 1; K := 1; Fr := -1; M := 1; Cθ := 1 / 2; S := 3 / 4; lam := 1 / 2; del := 1 / 2

/-- Verification that `(exactExpF concreteExactExpParams 2, exactExpTheta concreteExactExpParams 2)`
solves the coupled reduced BVP and exhibits all qualitative properties on `[0, ∞)`. -/
theorem concreteExactExpSol_isReducedODEBVPSol :
    IsReducedODEBVPSol concreteExactExpParams
      (exactExpF concreteExactExpParams 2) (exactExpTheta concreteExactExpParams 2) ∧
    (∀ η ∈ Set.Ici (0 : ℝ), 0 < rayDeriv (exactExpF concreteExactExpParams 2) η) ∧
    rayDeriv2 (exactExpF concreteExactExpParams 2) 0 < 0 ∧
    rayDeriv (exactExpTheta concreteExactExpParams 2) 0 < 0 ∧
    StrictAntiOn (exactExpTheta concreteExactExpParams 2) (Set.Ici 0) :=
  let hbase := exactExpSol_isReducedODEBVPSol (p := concreteExactExpParams) (c := 2)
    (by norm_num [concreteExactExpParams]) (by norm_num [concreteExactExpParams])
    (by norm_num [concreteExactExpParams]) (by norm_num) (by norm_num [concreteExactExpParams])
    (by norm_num [concreteExactExpParams]) (by norm_num [concreteExactExpParams])
  let heng := theta_pos_and_strictAnti_of_energy (p := concreteExactExpParams)
    (by norm_num [concreteExactExpParams]) (by norm_num [concreteExactExpParams]) hbase.2 hbase.1.2
  ⟨hbase.1, hbase.2, (rayDeriv2_zero_neg_of_momentum (p := concreteExactExpParams)
    (by norm_num [concreteExactExpParams]) (by norm_num [concreteExactExpParams])
    (by norm_num [concreteExactExpParams]) (by norm_num [concreteExactExpParams]) hbase.1.1).1,
    heng.1, heng.2.2⟩

end Papers.arxiv_2211_04028
