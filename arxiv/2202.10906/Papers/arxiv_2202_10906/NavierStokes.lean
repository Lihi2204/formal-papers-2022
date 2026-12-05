module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Mathiaud, Luc Mieussens, Marcel
   Pfeiffer, "An ES-BGK model for diatomic gases with correct relaxation rates for internal
   energies", arXiv:2202.10906 (v1), https://arxiv.org/abs/2202.10906, DOI:
   https://doi.org/10.1016/j.euromechflu.2022.07.003. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2202_10906.Distributions
public import Papers.arxiv_2202_10906.EulerAsymptotics
public import Papers.arxiv_2202_10906.MacroConservation
public import Papers.arxiv_2202_10906.Thermodynamics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2202_10906.MaxwellianTransport

/-!
# Compressible Navier–Stokes Asymptotics and Transport Coefficients

Derives the Appendix C first-order relaxation expansions (`sec:hydrodynamic-limits`), Fourier
heat-flux law, Navier–Stokes viscous stress closure, compressible Navier–Stokes asymptotics
(`sec: NS`, `prop:CNS`), and the Bruno–Giovangigli volume viscosity remark of Mathiaud, Mieussens,
and Pfeiffer (`arXiv:2202.10906v1`, `ms.tex` lines 1344–1387, 1666–1712) directly from
`nonDimEsbgkEquation` (`EulerAsymptotics.lean`) and the local Maxwellian transport identities
(`MaxwellianTransport.lean`) under standard Lean axioms.

## Main declarations
- Appendix C: `firstOrderTempRotRel`, `firstOrderTempVibRel`, `firstOrderTempTrRel`,
  `firstOrderTensorPi`, `firstOrderTempRotRel_expansion`, `firstOrderTempVibRel_expansion`,
  `firstOrderTempTrRel_expansion`, `firstOrderTensorPi_expansion`.
- Regime: `localMaxwellianField`, `eulerResMass`, `eulerResMom`, `eulerResTemp`,
  `IsNavierStokesEsbgkFamily`.
- Navier–Stokes (`prop:CNS`): `shearViscosity`, `thermalConductivity`, `volumeViscosity`,
  `navierStokesViscousStress`, `navierStokesHeatFlux`, `navierStokes_stress_closure`,
  `navierStokes_heatFlux_closure`, `navierStokes_asymptotics`,
  `bruno_giovangigli_volume_viscosity_consistency`.

## Formalization notes
None.
-/

public section
noncomputable section
open MeasureTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace Papers.arxiv_2202_10906

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev e3 (a : Fin 3) : Vec3 := EuclideanSpace.single a 1
private abbrev l0 : Filter ℝ := 𝓝[≠] (0 : ℝ)
private abbrev oneFn : ℝ → ℝ := fun _ ↦ 1
private abbrev sqFn : ℝ → ℝ := fun Kn ↦ Kn ^ 2

/-! ### 1. Appendix C Expansions, Transport Coefficients, and Navier–Stokes Fluxes -/

/-- First-order expansion of rotational relaxation temperature `T_{rot}^{rel}`
(Appendix C, `sec:hydrodynamic-limits`, lines 1681–1686). -/
def firstOrderTempRotRel (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) : ℝ :=
  Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
    (Zrot * (cvRot δ R / cvTot δ R T₀ Teq - 1) +
      Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) + τ / τc) * divU)
@[simp, grind =] theorem firstOrderTempRotRel_apply (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) :
    firstOrderTempRotRel δ R T₀ τ Zrot Zvib τc Teq divU Kn =
      Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
        (Zrot * (cvRot δ R / cvTot δ R T₀ Teq - 1) +
          Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) + τ / τc) * divU) := by rfl

/-- First-order expansion of vibrational relaxation temperature `T_{vib}^{rel}`
(Appendix C, `sec:hydrodynamic-limits`, lines 1687–1691). -/
def firstOrderTempVibRel (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) : ℝ :=
  Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
    (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq - 1) +
      Zrot * (cvRot δ R / cvTot δ R T₀ Teq) + τ / τc) * divU)
@[simp, grind =] theorem firstOrderTempVibRel_apply (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) :
    firstOrderTempVibRel δ R T₀ τ Zrot Zvib τc Teq divU Kn =
      Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
        (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq - 1) +
          Zrot * (cvRot δ R / cvTot δ R T₀ Teq) + τ / τc) * divU) := by rfl

/-- First-order expansion of translational relaxation temperature `T_{tr}^{rel}`
(Appendix C, `sec:hydrodynamic-limits`, lines 1692–1696). -/
def firstOrderTempTrRel (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) : ℝ :=
  Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
    (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) +
      Zrot * (cvRot δ R / cvTot δ R T₀ Teq) + (τ / τc) * (1 - cvTot δ R T₀ Teq / cvTr R)) * divU)
@[simp, grind =] theorem firstOrderTempTrRel_apply (δ R T₀ τ Zrot Zvib τc Teq divU Kn : ℝ) :
    firstOrderTempTrRel δ R T₀ τ Zrot Zvib τc Teq divU Kn =
      Teq * (1 - Kn * τc * (adiabaticIndex δ R T₀ Teq - 1) *
        (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) + Zrot * (cvRot δ R / cvTot δ R T₀ Teq) +
          (τ / τc) * (1 - cvTot δ R T₀ Teq / cvTr R)) * divU) := by rfl

/-- First-order expansion of the ES-BGK relaxation tensor `Pi`
(Appendix C, `sec:hydrodynamic-limits`, lines 1702–1709). -/
def firstOrderTensorPi (δ R T₀ Pr τ Zrot Zvib τc Teq divU Kn : ℝ)
    (Θ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((R * Teq / Pr) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ((Pr - 1) / Pr) • Θ) +
    (Kn * τ * R * (adiabaticIndex δ R T₀ Teq - 1) * Teq * ((cvTot δ R T₀ Teq / cvTr R - 1) -
      (1 / Pr) * (τc / τ) * (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) +
        Zrot * (cvRot δ R / cvTot δ R T₀ Teq))) * divU) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
@[simp, grind =] theorem firstOrderTensorPi_apply (δ R T₀ Pr τ Zrot Zvib τc Teq divU Kn : ℝ)
    (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    firstOrderTensorPi δ R T₀ Pr τ Zrot Zvib τc Teq divU Kn Θ =
      ((R * Teq / Pr) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + ((Pr - 1) / Pr) • Θ) +
        (Kn * τ * R * (adiabaticIndex δ R T₀ Teq - 1) * Teq * ((cvTot δ R T₀ Teq / cvTr R - 1) -
          (1 / Pr) * (τc / τ) * (Zvib * (cvVib R T₀ Teq / cvTot δ R T₀ Teq) +
            Zrot * (cvRot δ R / cvTot δ R T₀ Teq))) * divU) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rfl

/-- Dynamic shear viscosity `μ = τ p Pr` (Prop. `prop:CNS`, line 1361). -/
def shearViscosity (τ p Pr : ℝ) : ℝ := τ * p * Pr
@[simp, grind =] theorem shearViscosity_apply (τ p Pr : ℝ) :
    shearViscosity τ p Pr = τ * p * Pr := by rfl

/-- Thermal conductivity `κ = μ c_p(T_{eq}) / Pr` (Prop. `prop:CNS`, line 1361). -/
def thermalConductivity (δ R T₀ μ Pr Teq : ℝ) : ℝ := μ * cpTot δ R T₀ Teq / Pr
@[simp, grind =] theorem thermalConductivity_apply (δ R T₀ μ Pr Teq : ℝ) :
    thermalConductivity δ R T₀ μ Pr Teq = μ * cpTot δ R T₀ Teq / Pr := by rfl

/-- Volume (bulk) viscosity
`ζ = p R (τ_{rot} c_v^{rot} / c_v(T_{eq})² + τ_{vib} c_v^{vib}(T_{eq}) / c_v(T_{eq})²)`
(Prop. `prop:CNS`, line 1362). -/
def volumeViscosity (δ R T₀ p τrot τvib Teq : ℝ) : ℝ :=
  p * R * (τrot * (cvRot δ R / (cvTot δ R T₀ Teq) ^ 2) +
    τvib * (cvVib R T₀ Teq / (cvTot δ R T₀ Teq) ^ 2))
@[simp, grind =] theorem volumeViscosity_apply (δ R T₀ p τrot τvib Teq : ℝ) :
    volumeViscosity δ R T₀ p τrot τvib Teq =
      p * R * (τrot * (cvRot δ R / (cvTot δ R T₀ Teq) ^ 2) +
        τvib * (cvVib R T₀ Teq / (cvTot δ R T₀ Teq) ^ 2)) := by rfl

/-- Compressible Navier–Stokes viscous stress tensor
`σ = μ (∇u + (∇u)^T - (2/3) (∇ · u) I) + ζ (∇ · u) I` (Prop. `prop:CNS`, line 1356). -/
def navierStokesViscousStress (μ ζ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  μ • (velGrad u x + (velGrad u x)ᵀ -
    ((2 / 3) * spatialDiv u x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
    (ζ * spatialDiv u x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
@[simp, grind =] theorem navierStokesViscousStress_apply (μ ζ : ℝ)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    navierStokesViscousStress μ ζ u x a b =
      μ * (velGrad u x a b + velGrad u x b a -
        (2 / 3) * spatialDiv u x * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) +
        ζ * spatialDiv u x * (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  simp [navierStokesViscousStress, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]

/-- Fourier heat flux `q = -κ ∇T_{eq}` (Prop. `prop:CNS`, line 1357). -/
def navierStokesHeatFlux (κ : ℝ) (Teq : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -κ • spatialGrad Teq x
@[simp, grind =] theorem navierStokesHeatFlux_apply (κ : ℝ) (Teq : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (a : Fin 3) :
    navierStokesHeatFlux κ Teq x a = -κ * spatialGrad Teq x a := by rfl

/-- Consistency of the ES-BGK volume viscosity `ζ` with the Bruno–Giovangigli formula
for a diatomic gas with two independent internal modes (`K^{vib,rot} = 0`,
`τ_{rot} = Z_{rot} τ_C`, `τ_{vib} = Z_{vib} τ_C`) (Remark, lines 1375–1386). -/
theorem bruno_giovangigli_volume_viscosity_consistency (δ R T₀ p Zrot Zvib τc Teq : ℝ) :
    volumeViscosity δ R T₀ p (Zrot * τc) (Zvib * τc) Teq =
      (p * R / (cvTot δ R T₀ Teq) ^ 2) *
        (Zrot * τc * cvRot δ R + Zvib * τc * cvVib R T₀ Teq) := by
  rw [volumeViscosity_apply]; ring

/-! ### 2. Local Maxwellian Field, Euler Residuals, and Navier–Stokes Regime -/

/-- Local Maxwellian distribution field `ℳ[f](t, y, v, ε, i)` determined by the macroscopic
moments `(ρ, u, T_{eq})` of `f(t, y)`. -/
def localMaxwellianField (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  localMaxwellianParam δ R T₀ (massDensity (f t y)) (bulkVelocity (f t y))
    (eqTemp δ R T₀ (f t y)) v ε i
@[simp, grind =] theorem localMaxwellianField_apply (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    localMaxwellianField δ R T₀ f t y v ε i =
      localMaxwellianParam δ R T₀ (massDensity (f t y)) (bulkVelocity (f t y))
        (eqTemp δ R T₀ (f t y)) v ε i := by rfl

/-- Non-conservative mass continuity residual `∂_t ρ + u · ∇ρ + ρ (∇ · u)` of `f` at `(t, y)`. -/
def eulerResMass (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun s ↦ massDensity (f s y)) t +
    ⟪spatialGrad (fun z ↦ massDensity (f t z)) y, bulkVelocity (f t y)⟫ +
    massDensity (f t y) * spatialDiv (fun z ↦ bulkVelocity (f t z)) y
@[simp, grind =] theorem eulerResMass_apply
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    eulerResMass f t y = deriv (fun s ↦ massDensity (f s y)) t +
      ⟪spatialGrad (fun z ↦ massDensity (f t z)) y, bulkVelocity (f t y)⟫ +
      massDensity (f t y) * spatialDiv (fun z ↦ bulkVelocity (f t z)) y := by rfl

/-- Non-conservative Euler momentum residual `∂_t u + (u · ∇) u + ρ⁻¹ ∇p` of `f` at `(t, y)`. -/
def eulerResMom (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f s y) a) t) +
    matrixMulVec (velGrad (fun z ↦ bulkVelocity (f t z)) y) (bulkVelocity (f t y)) +
    (massDensity (f t y))⁻¹ • spatialGrad (fun z ↦
      equilibriumPressure R (massDensity (f t z)) (eqTemp δ R T₀ (f t z))) y
@[simp, grind =] theorem eulerResMom_apply (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    eulerResMom δ R T₀ f t y = WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ bulkVelocity (f s y) a) t) +
      matrixMulVec (velGrad (fun z ↦ bulkVelocity (f t z)) y) (bulkVelocity (f t y)) +
      (massDensity (f t y))⁻¹ • spatialGrad (fun z ↦
        equilibriumPressure R (massDensity (f t z)) (eqTemp δ R T₀ (f t z))) y := by rfl

/-- Non-conservative Euler temperature residual
`∂_t T_{eq} + u · ∇T_{eq} + (γ(T_{eq}) - 1) T_{eq} (∇ · u)` of `f` at `(t, y)`. -/
def eulerResTemp (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  deriv (fun s ↦ eqTemp δ R T₀ (f s y)) t +
    ⟪spatialGrad (fun z ↦ eqTemp δ R T₀ (f t z)) y, bulkVelocity (f t y)⟫ +
    (adiabaticIndex δ R T₀ (eqTemp δ R T₀ (f t y)) - 1) * eqTemp δ R T₀ (f t y) *
      spatialDiv (fun z ↦ bulkVelocity (f t z)) y
@[simp, grind =] theorem eulerResTemp_apply (δ R T₀ : ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    eulerResTemp δ R T₀ f t y = deriv (fun s ↦ eqTemp δ R T₀ (f s y)) t +
      ⟪spatialGrad (fun z ↦ eqTemp δ R T₀ (f t z)) y, bulkVelocity (f t y)⟫ +
      (adiabaticIndex δ R T₀ (eqTemp δ R T₀ (f t y)) - 1) * eqTemp δ R T₀ (f t y) *
        spatialDiv (fun z ↦ bulkVelocity (f t z)) y := by rfl

/-- Navier–Stokes-regime kinetic/Hilbert PDE regularity for a family `f Kn` of solutions to
`nonDimEsbgkEquation` around `(t, x)` as `Kn → 0` (`Kn ≠ 0`). Contains solely hydrodynamic
regularity, time/space differentiability of `(ρ, u, T_{eq})`, second-order gradient bounds,
exact mass continuity in `𝓝 x`, `O(Kn)` spatial derivatives of the Euler residuals, and `O(Kn)`
transport-moment proximity to `localMaxwellianField`. -/
structure IsNavierStokesEsbgkFamily (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : Prop where
  hhydro : IsHydrodynamicEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x
  hdiff_t_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x,
    DifferentiableAt ℝ (fun s ↦ massDensity (f Kn s y)) t ∧
    DifferentiableAt ℝ (fun s ↦ bulkVelocity (f Kn s y)) t ∧
    DifferentiableAt ℝ (fun s ↦ eqTemp δ R T₀ (f Kn s y)) t
  hdiff_x_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x,
    DifferentiableAt ℝ (fun z ↦ massDensity (f Kn t z)) y ∧
    DifferentiableAt ℝ (fun z ↦ bulkVelocity (f Kn t z)) y ∧
    DifferentiableAt ℝ (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y
  ht_int : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ s in 𝓝 t,
    HasKineticIntegrals (f Kn s x) ∧
    (∀ a : Fin 3, HasKineticIntegrals (fun v ε i ↦ v a * f Kn s x v ε i)) ∧
    HasKineticIntegrals (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity (f Kn s x)‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f Kn s x v ε i) ∧
    0 < specificInternalEnergy R T₀ (f Kn s x)
  hres_mass_nhds : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ), ∀ᶠ y in 𝓝 x, eulerResMass (f Kn) t y = 0
  hdiff_res_x : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ),
    (∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ eulerResMom δ R T₀ (f Kn) t y a) x) ∧
    DifferentiableAt ℝ (fun y ↦ eulerResTemp δ R T₀ (f Kn) t y) x
  hO_dres_x :
    (∀ a c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ eulerResMom δ R T₀ (f Kn) t y a) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ eulerResTemp δ R T₀ (f Kn) t y) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id)
  hdiff_grad_x : ∀ᶠ Kn in 𝓝[≠] (0 : ℝ),
    (∀ a b : Fin 3, DifferentiableAt ℝ
      (fun y ↦ velGrad (fun z ↦ bulkVelocity (f Kn t z)) y a b) x) ∧
    (∀ a : Fin 3, DifferentiableAt ℝ
      (fun y ↦ spatialGrad (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y a) x)
  hO_grad2_x :
    (∀ a b c : Fin 3, (fun Kn ↦ fderiv ℝ
      (fun y ↦ velGrad (fun z ↦ bulkVelocity (f Kn t z)) y a b) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ))) ∧
    (∀ a c : Fin 3, (fun Kn ↦ fderiv ℝ
      (fun y ↦ spatialGrad (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y a) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] (fun _ ↦ (1 : ℝ)))
  hO_rem_transport :
    ((fun Kn ↦ transportRotMoment (f Kn) t x -
      transportRotMoment (localMaxwellianField δ R T₀ (f Kn)) t x) =O[𝓝[≠] (0 : ℝ)] id) ∧
    ((fun Kn ↦ transportVibMoment R T₀ (f Kn) t x -
      transportVibMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t x) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ a b : Fin 3, (fun Kn ↦ transportStressMoment (f Kn) t x a b -
      transportStressMoment (localMaxwellianField δ R T₀ (f Kn)) t x a b) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ a : Fin 3, (fun Kn ↦ transportHeatMoment R T₀ (f Kn) t x a -
      transportHeatMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t x a) =O[𝓝[≠] (0 : ℝ)] id)
  hO_drem_transport :
    (∀ c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportRotMoment (f Kn) t y -
      transportRotMoment (localMaxwellianField δ R T₀ (f Kn)) t y) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportVibMoment R T₀ (f Kn) t y -
      transportVibMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t y) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ a b c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportStressMoment (f Kn) t y a b -
      transportStressMoment (localMaxwellianField δ R T₀ (f Kn)) t y a b) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id) ∧
    (∀ a c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ transportHeatMoment R T₀ (f Kn) t y a -
      transportHeatMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t y a) x
      (EuclideanSpace.single c 1)) =O[𝓝[≠] (0 : ℝ)] id)

/-! ### 3. Private Asymptotic, Thermodynamic, and Local Maxwellian Transport Helpers -/

private lemma isBigO_mul_one {α : Type*} {l : Filter α} {u v g : α → ℝ}
    (hu : u =O[l] (fun _ ↦ (1 : ℝ))) (hv : v =O[l] g) : (fun k ↦ u k * v k) =O[l] g := by
  simpa using hu.mul hv
private lemma isBigO_id_mul_id {u v : ℝ → ℝ} (hu : u =O[l0] id) (hv : v =O[l0] id) :
    (fun Kn ↦ u Kn * v Kn) =O[l0] sqFn :=
  (hu.mul hv).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp [sqFn, sq])
private lemma isBigO_kn_mul_id {u : ℝ → ℝ} (hu : u =O[l0] id) :
    (fun Kn ↦ Kn * u Kn) =O[l0] sqFn := isBigO_id_mul_id (Asymptotics.isBigO_refl id l0) hu
private lemma isBigO_inv_of_ge {α : Type*} {l : Filter α} {d : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ᶠ k in l, c ≤ d k) : (fun k ↦ (d k)⁻¹) =O[l] (fun _ ↦ (1 : ℝ)) :=
  Asymptotics.IsBigO.of_bound c⁻¹ <| hge.mono fun _ hk ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hk)), norm_one, mul_one]
    exact inv_anti₀ hc hk
private lemma isBigO_div_of_ge {α : Type*} {l : Filter α} {u d g : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hge : ∀ᶠ k in l, c ≤ d k) (hu : u =O[l] g) : (fun k ↦ u k / d k) =O[l] g :=
  (isBigO_mul_one (isBigO_inv_of_ge hc hge) hu).congr'
    (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
private lemma isBigO_of_continuousOn_Icc {α : Type*} {l : Filter α} {φ : ℝ → ℝ} {T : α → ℝ}
    {a b : ℝ} (hcont : ContinuousOn φ (Icc a b)) (hmem : ∀ᶠ k in l, T k ∈ Icc a b) :
    (fun k ↦ φ (T k)) =O[l] (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Asymptotics.IsBigO.of_bound (max M 0) (hmem.mono fun k hk ↦ ?_)
  rw [norm_one, mul_one]; exact le_trans (hM _ hk) (le_max_left _ _)
private lemma isBigO_vec3_of_coord {α : Type*} {l : Filter α} {F : α → Vec3} {g : α → ℝ}
    (h : ∀ a : Fin 3, (fun k ↦ F k a) =O[l] g) : F =O[l] g := by
  choose C hC using fun a ↦ (h a).bound
  refine Asymptotics.IsBigO.of_bound (|C 0| + |C 1| + |C 2|) ?_
  filter_upwards [hC 0, hC 1, hC 2] with k hk0 hk1 hk2
  have hnorm : ‖F k‖ ≤ |F k 0| + |F k 1| + |F k 2| := le_of_sq_le_sq (by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have := abs_nonneg (F k 0); have := abs_nonneg (F k 1); have := abs_nonneg (F k 2)
    nlinarith [sq_abs (F k 0), sq_abs (F k 1), sq_abs (F k 2)]) (by positivity)
  have hgn := norm_nonneg (g k); rw [Real.norm_eq_abs] at hk0 hk1 hk2
  linarith [le_trans hk0 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn),
    le_trans hk1 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn),
    le_trans hk2 (mul_le_mul_of_nonneg_right (le_abs_self _) hgn)]
private lemma isBigO_mat3_of_entry {α : Type*} {l : Filter α} {M : α → Mat3} {g : α → ℝ}
    (h : ∀ a b : Fin 3, (fun k ↦ M k a b) =O[l] g) : M =O[l] g := by
  choose C hC using fun a b ↦ (h a b).bound
  let Cmax : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, |C a b|
  have hCmax : 0 ≤ Cmax := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine Asymptotics.IsBigO.of_bound Cmax ?_
  filter_upwards [Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ hC a b] with
    k hk
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun a ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg hCmax (norm_nonneg _))).mpr fun b ↦
      le_trans (hk a b) (mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) (le_trans
        (Finset.single_le_sum (f := fun b' ↦ |C a b'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b))
        (Finset.single_le_sum (f := fun a' ↦ ∑ b' : Fin 3, |C a' b'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a))))
        (norm_nonneg _))
private lemma isBigO_fderiv_add {F G : ℝ → Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3} (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x) (hG : ∀ᶠ Kn in l0, DifferentiableAt ℝ (G Kn) x)
    (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] g)
    (hOdG : (fun Kn ↦ fderiv ℝ (G Kn) x (e3 c)) =O[l0] g) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ F Kn y + G Kn y) x (e3 c)) =O[l0] g :=
  (hOdF.add hOdG).congr' (hF.and hG |>.mono fun _ ⟨h1, h2⟩ ↦ by
    dsimp only; rw [fderiv_fun_add h1 h2]; simp only [add_apply]) EventuallyEq.rfl
private lemma isBigO_fderiv_sub {F G : ℝ → Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3} (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x) (hG : ∀ᶠ Kn in l0, DifferentiableAt ℝ (G Kn) x)
    (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] g)
    (hOdG : (fun Kn ↦ fderiv ℝ (G Kn) x (e3 c)) =O[l0] g) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ F Kn y - G Kn y) x (e3 c)) =O[l0] g :=
  (hOdF.sub hOdG).congr' (hF.and hG |>.mono fun _ ⟨h1, h2⟩ ↦ by
    dsimp only; rw [fderiv_fun_sub h1 h2]; simp only [sub_apply]) EventuallyEq.rfl
private lemma isBigO_fderiv_const_add {F : ℝ → Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3} (a : ℝ) (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x)
    (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] g) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ a + F Kn y) x (e3 c)) =O[l0] g :=
  hOdF.congr' (hF.mono fun _ d ↦ by
    dsimp only; rw [fderiv_fun_add (differentiableAt_const a) d, fderiv_const_apply]
    simp only [zero_add]) EventuallyEq.rfl
private lemma isBigO_fderiv_mul {F G : ℝ → Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3} (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x) (hG : ∀ᶠ Kn in l0, DifferentiableAt ℝ (G Kn) x)
    (hOF : (fun Kn ↦ F Kn x) =O[l0] oneFn) (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] oneFn)
    (hOG : (fun Kn ↦ G Kn x) =O[l0] g) (hOdG : (fun Kn ↦ fderiv ℝ (G Kn) x (e3 c)) =O[l0] g) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ F Kn y * G Kn y) x (e3 c)) =O[l0] g :=
  ((isBigO_mul_one hOF hOdG).add (isBigO_mul_one hOdF hOG)).congr'
    (hF.and hG |>.mono fun _ ⟨h1, h2⟩ ↦ by
      dsimp only; rw [fderiv_fun_mul h1 h2]; simp only [add_apply, smul_apply, smul_eq_mul]; ring)
    EventuallyEq.rfl
private lemma isBigO_fderiv_const_mul {F : ℝ → Vec3 → ℝ} {g : ℝ → ℝ} {x : Vec3} (a : ℝ) (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x)
    (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] g) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ a * F Kn y) x (e3 c)) =O[l0] g :=
  (hOdF.const_mul_left a).congr' (hF.mono fun _ d ↦ by
    dsimp only; rw [fderiv_const_mul d]; simp only [smul_apply, smul_eq_mul]) EventuallyEq.rfl
private lemma isBigO_fderiv_kn_mul {F : ℝ → Vec3 → ℝ} {x : Vec3} (c : Fin 3)
    (hF : ∀ᶠ Kn in l0, DifferentiableAt ℝ (F Kn) x)
    (hOdF : (fun Kn ↦ fderiv ℝ (F Kn) x (e3 c)) =O[l0] id) :
    (fun Kn ↦ fderiv ℝ (fun y ↦ Kn * F Kn y) x (e3 c)) =O[l0] sqFn :=
  (isBigO_kn_mul_id hOdF).congr' (hF.mono fun _ d ↦ by
    dsimp only; rw [fderiv_const_mul d]; simp only [smul_apply, smul_eq_mul]) EventuallyEq.rfl
private lemma diff_spatialDiv_of_velGrad {u : Vec3 → Vec3} {x : Vec3}
    (h : ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ velGrad u y a b) x) :
    DifferentiableAt ℝ (fun y ↦ spatialDiv u y) x := by
  rw [show (fun y ↦ spatialDiv u y) = fun y ↦ velGrad u y 0 0 + velGrad u y 1 1 + velGrad u y 2 2
    by ext y; simp [spatialDiv_apply, velGrad_apply, Fin.sum_univ_three]]
  exact ((h 0 0).fun_add (h 1 1)).fun_add (h 2 2)
private lemma hasDerivAt_cvTot {δ R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (cvTot δ R T₀) (deriv (cvVib R T₀) T) T :=
  (((hasDerivAt_const T (cvTr R + cvRot δ R)).add
    (hasDerivAt_cvVib (R := R) hT₀ hT).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [cvTot_apply])).congr_deriv (by ring)
private lemma hasDerivAt_cpTot {δ R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    HasDerivAt (cpTot δ R T₀) (deriv (cvVib R T₀) T) T :=
  ((hasDerivAt_cvTot (δ := δ) (R := R) hT₀ hT).add_const R).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by simp [cpTot_apply])
private lemma continuousOn_deriv_cvVib {R T₀ TMin TMax : ℝ} (hT₀ : 0 < T₀) (hTMin : 0 < TMin) :
    ContinuousOn (deriv (cvVib R T₀)) (Icc TMin TMax) := by
  let g' : ℝ → ℝ := fun T ↦ R * T₀ ^ 2 / T ^ 3 * Real.exp (T₀ / T) / (Real.exp (T₀ / T) - 1) ^ 3 *
    ((T₀ / T) * (Real.exp (T₀ / T) + 1) - 2 * (Real.exp (T₀ / T) - 1))
  exact ContinuousOn.congr (fun T hT ↦ by
    have hTp := lt_of_lt_of_le hTMin hT.1
    have hsub : Real.exp (T₀ / T) - 1 ≠ 0 :=
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hTp))).ne'
    exact (by fun_prop (disch := positivity) : ContinuousAt g' T).continuousWithinAt)
    fun T hT ↦ (hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hT.1)).deriv
private lemma strictMonoOn_eVib {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) :
    StrictMonoOn (eVib R T₀) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_eVib hT₀ hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ by rw [interior_Ioi] at hx; rw [(hasDerivAt_eVib hT₀ hx).deriv]
                   exact cvVib_pos hR hT₀ hx)
private lemma monotoneOn_eVibInv {R T₀ : ℝ} (hR : 0 < R) (hT₀ : 0 < T₀) :
    MonotoneOn (eVibInv R T₀) (Ioi 0) := fun E₁ hE₁ E₂ hE₂ hle ↦ by
  by_contra hlt; push Not at hlt
  have := strictMonoOn_eVib hR hT₀ (eVibInv_pos hR hT₀ hE₂) (eVibInv_pos hR hT₀ hE₁) hlt
  rw [eVib_eVibInv hR hT₀ hE₂, eVib_eVibInv hR hT₀ hE₁] at this; linarith
private lemma kineticIntegral_mul3 (gv : Vec3 → ℝ) (gε : ℝ → ℝ) (gi : ℕ → ℝ) :
    kineticIntegral (fun v ε i ↦ gv v * gε ε * gi i) =
      (∫ v, gv v) * (∫ ε in Ioi (0 : ℝ), gε ε) * (∑' i : ℕ, gi i) := by
  rw [kineticIntegral_apply]
  simp_rw [show ∀ (i : ℕ) (v : Vec3), (∫ ε in Ioi (0 : ℝ), gv v * gε ε * gi i) = (gv v * gi i) *
      ∫ ε in Ioi (0 : ℝ), gε ε from fun i v ↦ by
      rw [show (fun ε ↦ gv v * gε ε * gi i) = fun ε ↦ (gv v * gi i) * gε ε by ext; ring,
        integral_const_mul],
    show ∀ i : ℕ, (∫ v, (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) = ((∫ v, gv v) *
      ∫ ε in Ioi (0 : ℝ), gε ε) * gi i from fun i ↦ by
      rw [show (fun v ↦ (gv v * gi i) * ∫ ε in Ioi (0 : ℝ), gε ε) =
        fun v ↦ (gi i * ∫ ε in Ioi (0 : ℝ), gε ε) * gv v by ext; ring, integral_const_mul]; ring,
    tsum_mul_left]
private lemma bulkVelocity_localMaxwellian {δ R T₀ ρ Teq : ℝ} (u : Vec3)
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hρ : ρ ≠ 0) (hTeq : 0 < Teq) :
    bulkVelocity (localMaxwellianParam δ R T₀ ρ u Teq) = u := by
  have hPi : ((R * Teq) • (1 : Mat3)).PosDef := Matrix.PosDef.one.smul (mul_pos hR hTeq)
  have hmass : massDensity (localMaxwellianParam δ R T₀ ρ u Teq) = ρ := by
    rw [massDensity_apply, show localMaxwellianParam δ R T₀ ρ u Teq = fun v ε i ↦
        esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3)) v * esbgkGaussianRot δ R Teq ε *
        esbgkGaussianVib T₀ Teq i by
      ext v ε i; rw [localMaxwellianParam_apply, esbgkGaussianParam_apply],
      kineticIntegral_mul3, integral_esbgkGaussianTr ρ u hPi,
      integral_esbgkGaussianRot hδ hR hTeq, tsum_esbgkGaussianVib hT₀ hTeq, mul_one, mul_one]
  ext a; rw [bulkVelocity_apply, hmass, momentumDensity_apply,
    show (fun v ε i ↦ v a * localMaxwellianParam δ R T₀ ρ u Teq v ε i) = fun v ε i ↦
      (v a * esbgkGaussianTr ρ u ((R * Teq) • (1 : Mat3)) v) * esbgkGaussianRot δ R Teq ε *
      esbgkGaussianVib T₀ Teq i by
      ext v ε i; rw [localMaxwellianParam_apply, esbgkGaussianParam_apply]; ring,
    kineticIntegral_mul3, integral_coord_esbgkGaussianTr ρ u hPi a,
    integral_esbgkGaussianRot hδ hR hTeq, tsum_esbgkGaussianVib hT₀ hTeq, mul_one, mul_one,
    inv_mul_cancel_left₀ hρ]
private lemma specificInternalEnergy_eq_and_pos {δ R T₀ : ℝ} {g : Vec3 → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < trTemp R g) (hTrot : 0 < rotTemp δ R g)
    (hEvib : 0 < specificVibEnergy R T₀ g)
    (htr : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity g‖ ^ 2 * g v ε i))
    (hrot : HasKineticIntegrals (fun v ε i ↦ ε * g v ε i))
    (hvib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * g v ε i)) :
    specificInternalEnergy R T₀ g = eTr R (trTemp R g) + eRot δ R (rotTemp δ R g) +
      eVib R T₀ (vibTemp R T₀ g) ∧ 0 < specificInternalEnergy R T₀ g := by
  have heq : specificInternalEnergy R T₀ g = eTr R (trTemp R g) + eRot δ R (rotTemp δ R g) +
      eVib R T₀ (vibTemp R T₀ g) := by
    rw [specificInternalEnergy_eq_add htr hrot hvib, trTemp_apply, rotTemp_apply, vibTemp_apply,
      eTr_eTrInv hR.ne', eRot_eRotInv hδ.ne' hR.ne', eVib_eVibInv hR hT₀ hEvib]
  exact ⟨heq, heq ▸ add_pos (add_pos (eTr_pos hR hTtr) (eRot_pos hδ hR hTrot))
    (eVib_pos hR hT₀ (by rw [vibTemp_apply]; exact eVibInv_pos hR hT₀ hEvib))⟩
private lemma kineticIntegral_congr_Ioi {φ ψ : Vec3 → ℝ → ℕ → ℝ}
    (h : ∀ v ε i, 0 < ε → φ v ε i = ψ v ε i) : kineticIntegral φ = kineticIntegral ψ := by
  rw [kineticIntegral_apply, kineticIntegral_apply]
  exact tsum_congr fun i ↦ integral_congr_ae (Eventually.of_forall fun v ↦
    setIntegral_congr_fun measurableSet_Ioi fun ε hε ↦ h v ε i hε)
private lemma localMaxwellianField_transport_moments {δ R T₀ : ℝ}
    {f : ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {y : Vec3}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hρ_pos : 0 < massDensity (f t y)) (hT_pos : 0 < eqTemp δ R T₀ (f t y))
    (hρ_t : DifferentiableAt ℝ (fun s ↦ massDensity (f s y)) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ bulkVelocity (f s y)) t)
    (hT_t : DifferentiableAt ℝ (fun s ↦ eqTemp δ R T₀ (f s y)) t)
    (hρ_x : DifferentiableAt ℝ (fun z ↦ massDensity (f t z)) y)
    (hu_x : DifferentiableAt ℝ (fun z ↦ bulkVelocity (f t z)) y)
    (hT_x : DifferentiableAt ℝ (fun z ↦ eqTemp δ R T₀ (f t z)) y)
    (hres_m : eulerResMass f t y = 0) :
    let M := localMaxwellianField δ R T₀ f
    let ρ := massDensity (f t y); let Teq := eqTemp δ R T₀ (f t y)
    let divU := spatialDiv (fun z ↦ bulkVelocity (f t z)) y
    let γ := adiabaticIndex δ R T₀ Teq
    let rT := eulerResTemp δ R T₀ f t y; let ru := eulerResMom δ R T₀ f t y
    transportRotMoment M t y = ρ * (δ / 2) * R * (-(γ - 1) * Teq * divU + rT) ∧
    transportVibMoment R T₀ M t y = ρ * cvVib R T₀ Teq * (-(γ - 1) * Teq * divU + rT) ∧
    (∀ a b : Fin 3, transportStressMoment M t y a b = ρ * R * Teq * (velGrad (fun z ↦
      bulkVelocity (f t z)) y a b + velGrad (fun z ↦ bulkVelocity (f t z)) y b a -
      (γ - 1) * divU * (1 : Mat3) a b) + ρ * R * rT * (1 : Mat3) a b) ∧
    (∀ a : Fin 3, transportHeatMoment R T₀ M t y a = ρ * R * Teq * cpTot δ R T₀ Teq *
      spatialGrad (fun z ↦ eqTemp δ R T₀ (f t z)) y a + ρ * (eTot δ R T₀ Teq + R * Teq) * ru a)
      := by
  intro M ρ Teq divU γ rT ru
  have htr_div : (velGrad (fun z ↦ bulkVelocity (f t z)) y).trace = divU := by
    simp only [Matrix.trace, Matrix.diag, velGrad_apply, spatialDiv_apply, divU]
  have hbu := bulkVelocity_localMaxwellian (bulkVelocity (f t y)) hδ hR hT₀ hρ_pos.ne' hT_pos
  have hkin (v : Vec3) (ε : ℝ) (i : ℕ) (hε : 0 < ε) :=
    transport_localMaxwellian_eq (δ := δ) (ρ := fun s z ↦ massDensity (f s z))
      (Teq := fun s z ↦ eqTemp δ R T₀ (f s z)) (u := fun s z ↦ bulkVelocity (f s z)) (v := v)
      (i := i) hR hT₀ hρ_pos hT_pos hε hρ_t hu_t hT_t hρ_x hu_x hT_x
  have hkin' (v : Vec3) (ε : ℝ) (i : ℕ) (hε : 0 < ε) : kineticTransportOp M t y v ε i =
      localMaxwellianParam δ R T₀ ρ (bulkVelocity (f t y)) Teq v ε i *
        maxwellianTransportFactor δ R T₀ ρ (bulkVelocity (f t y)) Teq
          (spatialGrad (fun z ↦ eqTemp δ R T₀ (f t z)) y)
          (velGrad (fun z ↦ bulkVelocity (f t z)) y) (eulerResMass f t y) ru rT v ε i := by
    rw [kineticTransportOp_apply]; simp only [M, localMaxwellianField_apply, ru, eulerResMom_apply,
      equilibriumPressure_apply, eulerResMass_apply, rT, eulerResTemp_apply, ρ, Teq]
    exact hkin v ε i hε
  refine ⟨?_, ?_, fun a b ↦ ?_, fun a ↦ ?_⟩
  · rw [transportRotMoment_apply, kineticIntegral_congr_Ioi fun v ε i hε ↦ by rw [hkin' v ε i hε],
      kineticIntegral_rot_maxwellianTransport hδ hR hT₀ hρ_pos hT_pos, htr_div, hres_m]; ring
  · rw [transportVibMoment_apply, kineticIntegral_congr_Ioi fun v ε i hε ↦ by rw [hkin' v ε i hε],
      kineticIntegral_vib_maxwellianTransport hδ hR hT₀ hρ_pos hT_pos, htr_div, hres_m]; ring
  · rw [transportStressMoment_apply, show bulkVelocity (M t y) = bulkVelocity (f t y) from hbu,
      kineticIntegral_congr_Ioi fun v ε i hε ↦ by rw [hkin' v ε i hε],
      kineticIntegral_stress_maxwellianTransport hδ hR hT₀ hρ_pos hT_pos, htr_div, hres_m]; ring
  · rw [transportHeatMoment_apply, show bulkVelocity (M t y) = bulkVelocity (f t y) from hbu,
      kineticIntegral_congr_Ioi fun v ε i hε ↦ by rw [hkin' v ε i hε],
      kineticIntegral_heatFlux_maxwellianTransport hδ hR hT₀ hρ_pos hT_pos]
private lemma euler_residuals_isBigO {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (∀ a : Fin 3, (fun Kn ↦ eulerResMom δ R T₀ (f Kn) t x a) =O[l0] id) ∧
    ((fun Kn ↦ eulerResTemp δ R T₀ (f Kn) t x) =O[l0] id) := by
  obtain ⟨_, hOmom, hOT⟩ := euler_nonconservative_asymptotics_of_esbgk h.hhydro
    (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.1)
    (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.2.1)
    (h.hdiff_t_nhds.mono fun _ hy ↦ hy.self_of_nhds.2.2) h.ht_int
  refine ⟨fun a ↦ ?_, hOT⟩
  obtain ⟨C, hC⟩ := hOmom.bound
  exact Asymptotics.IsBigO.of_bound C (hC.mono fun _ hK ↦ le_trans (PiLp.norm_apply_le _ a) hK)
private lemma isBigO_of_abs_le {F G H : ℝ → ℝ} (c : ℝ) (hG : G =O[l0] H)
    (hle : ∀ᶠ Kn in l0, |F Kn| ≤ c * |G Kn|) : F =O[l0] H :=
  (Asymptotics.IsBigO.of_bound c (hle.mono fun _ hK ↦ by
    simpa only [Real.norm_eq_abs] using hK)).trans hG
private lemma isBigO_abs_sum_mul {A B C : ℝ → ℝ} (hA : A =O[l0] id) (hB : B =O[l0] id)
    (hC : C =O[l0] id) : (fun Kn ↦ (|A Kn| + |B Kn|) * |C Kn|) =O[l0] sqFn :=
  isBigO_id_mul_id ((hA.norm_left.add hB.norm_left).congr'
    (Eventually.of_forall fun _ ↦ by simp only [Real.norm_eq_abs]) EventuallyEq.rfl)
    (hC.norm_left.congr' (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _) EventuallyEq.rfl)
private lemma isBigO_cvVib_eq {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ cvVib R T₀ (eqTemp δ R T₀ (f Kn t x))) =O[l0] oneFn := by
  rcases h.hhydro.hpos_params with ⟨_, _, hT₀, _, _, _, _, _⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  exact isBigO_of_continuousOn_Icc (fun _ hT ↦
    (hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hT.1)).continuousAt.continuousWithinAt)
    (hbd.mono fun _ k ↦ k.2.2.2.2.1)
private lemma isBigO_rho {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ massDensity (f Kn t x)) =O[l0] oneFn := by
  obtain ⟨_, ρMax, _, _, _, hρMin, _, _, _, _, hbd⟩ := h.hhydro.hbounds
  exact Asymptotics.IsBigO.of_bound ρMax <| hbd.mono fun _ k ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hρMin k.1.1), norm_one, mul_one]; exact k.1.2
private lemma eqTemp_pos_of_pos {δ R T₀ : ℝ} {g : Vec3 → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀) (hTtr : 0 < trTemp R g) (hTrot : 0 < rotTemp δ R g)
    (hEvib : 0 < specificVibEnergy R T₀ g)
    (htr : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity g‖ ^ 2 * g v ε i))
    (hrot : HasKineticIntegrals (fun v ε i ↦ ε * g v ε i))
    (hvib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * g v ε i)) :
    0 < eqTemp δ R T₀ g := by
  rw [eqTemp_apply]
  exact eTotInv_pos hδ hR hT₀ (specificInternalEnergy_eq_and_pos hδ hR hT₀ hTtr hTrot hEvib htr
    hrot hvib).2
private def vibRemainder (R T₀ : ℝ) (Ttr Teq : Vec3 → ℝ) (y : Vec3) : ℝ :=
  eVib R T₀ (Ttr y) - eVib R T₀ (Teq y) - cvVib R T₀ (Teq y) * (Ttr y - Teq y)
private lemma vibRemainder_and_fderiv_isBigO {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    let Ttr : ℝ → Vec3 → ℝ := fun Kn y ↦ trTemp R (f Kn t y)
    let Teq : ℝ → Vec3 → ℝ := fun Kn y ↦ eqTemp δ R T₀ (f Kn t y)
    (∀ᶠ Kn in l0, DifferentiableAt ℝ (vibRemainder R T₀ (Ttr Kn) (Teq Kn)) x) ∧
    ((fun Kn ↦ vibRemainder R T₀ (Ttr Kn) (Teq Kn) x) =O[l0] sqFn) ∧
    (∀ c : Fin 3, (fun Kn ↦ fderiv ℝ (vibRemainder R T₀ (Ttr Kn) (Teq Kn)) x (e3 c)) =O[l0] sqFn)
      := by
  intro Ttr Teq
  rcases h.hhydro.hpos_params with ⟨_, _, hT₀, _, _, _, _, _⟩
  obtain ⟨_, _, TMin, TMax, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  obtain ⟨_, _, hO_tr_eq, _, _, _, _, hO_d_tr_eq, _, _⟩ := euler_temp_deviations_isBigO h.hhydro
  obtain ⟨Ce, _, hCe⟩ := eVib_diff_taylor_Icc (R := R) (TMax := TMax) hT₀ hTMin
  obtain ⟨Cc, _, hCc⟩ := cvVib_taylor_Icc (R := R) (TMax := TMax) hT₀ hTMin
  obtain ⟨Lc, _, hLc⟩ := cvVib_lipschitz_Icc (R := R) (TMax := TMax) hT₀ hTMin
  have hdiff : ∀ᶠ Kn in l0, DifferentiableAt ℝ (vibRemainder R T₀ (Ttr Kn) (Teq Kn)) x := by
    filter_upwards [hbd, h.hhydro.hdiff_x] with Kn hKb hKd
    exact (((hasDerivAt_eVib hT₀ (lt_of_lt_of_le hTMin hKb.2.1.1)).differentiableAt.comp x
        hKd.2.2.1).fun_sub ((hasDerivAt_eVib hT₀
        (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.comp x hKd.2.2.2.2.2.1)).fun_sub
      (((hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.comp x
        hKd.2.2.2.2.2.1).fun_mul (hKd.2.2.1.fun_sub hKd.2.2.2.2.2.1))
  have hO_val : (fun Kn ↦ vibRemainder R T₀ (Ttr Kn) (Teq Kn) x) =O[l0] sqFn :=
    isBigO_of_abs_le Ce (isBigO_id_mul_id hO_tr_eq hO_tr_eq) (hbd.mono fun _ hKb ↦ by
      have h1 := hCe _ hKb.2.1 _ hKb.2.2.2.2.1 _ hKb.2.2.2.2.1
      rwa [sub_self, abs_zero, add_zero, mul_assoc, ← abs_mul] at h1)
  have hO_tay : (fun Kn ↦ cvVib R T₀ (Ttr Kn x) - cvVib R T₀ (Teq Kn x) -
      deriv (cvVib R T₀) (Teq Kn x) * (Ttr Kn x - Teq Kn x)) =O[l0] sqFn :=
    isBigO_of_abs_le Cc (isBigO_id_mul_id hO_tr_eq hO_tr_eq) (hbd.mono fun _ hKb ↦ by
      rw [← sq, abs_of_nonneg (sq_nonneg (Ttr _ x - Teq _ x))]; exact hCc _ hKb.2.1 _ hKb.2.2.2.2.1)
  have hO_lip : (fun Kn ↦ cvVib R T₀ (Ttr Kn x) - cvVib R T₀ (Teq Kn x)) =O[l0] id :=
    isBigO_of_abs_le Lc hO_tr_eq (hbd.mono fun _ hKb ↦ hLc _ hKb.2.1 _ hKb.2.2.2.2.1)
  refine ⟨hdiff, hO_val, fun c ↦ ((isBigO_mul_one (h.hhydro.hO_grad_macro.2.2.2.2.2 c) hO_tay).add
    (isBigO_id_mul_id hO_lip (hO_d_tr_eq c))).congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [hbd, h.hhydro.hdiff_x] with Kn hKb hKd
  have h1d := hasDerivAt_eVib (R := R) hT₀ (lt_of_lt_of_le hTMin hKb.2.1.1)
  have h2d := hasDerivAt_eVib (R := R) hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)
  have h3d := (hasDerivAt_cvVib (R := R) hT₀
    (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.hasDerivAt
  have h1 : DifferentiableAt ℝ (fun y ↦ eVib R T₀ (Ttr Kn y)) x :=
    h1d.differentiableAt.comp x hKd.2.2.1
  have h2 : DifferentiableAt ℝ (fun y ↦ eVib R T₀ (Teq Kn y)) x :=
    h2d.differentiableAt.comp x hKd.2.2.2.2.2.1
  have h3 : DifferentiableAt ℝ (fun y ↦ cvVib R T₀ (Teq Kn y)) x :=
    h3d.differentiableAt.comp x hKd.2.2.2.2.2.1
  change _ = fderiv ℝ (fun y ↦ eVib R T₀ (Ttr Kn y) - eVib R T₀ (Teq Kn y) -
    cvVib R T₀ (Teq Kn y) * (Ttr Kn y - Teq Kn y)) x (e3 c)
  rw [fderiv_fun_sub (h1.fun_sub h2) (h3.fun_mul (hKd.2.2.1.fun_sub hKd.2.2.2.2.2.1)),
    fderiv_fun_sub h1 h2, fderiv_fun_mul h3 (hKd.2.2.1.fun_sub hKd.2.2.2.2.2.1)]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_comp_scalar_apply h1d hKd.2.2.1 c, fderiv_comp_scalar_apply h2d hKd.2.2.2.2.2.1 c,
    fderiv_comp_scalar_apply h3d hKd.2.2.2.2.2.1 c, fderiv_fun_sub hKd.2.2.1 hKd.2.2.2.2.2.1]
  simp only [sub_apply]; ring

/-! ### 4. Appendix C First-Order Expansions Derived from `IsNavierStokesEsbgkFamily` -/

private lemma temp_deviations_firstOrder_isBigO {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    let Ttr : ℝ → ℝ := fun Kn ↦ trTemp R (f Kn t x)
    let Trot : ℝ → ℝ := fun Kn ↦ rotTemp δ R (f Kn t x)
    let Tvib : ℝ → ℝ := fun Kn ↦ vibTemp R T₀ (f Kn t x)
    let Teq : ℝ → ℝ := fun Kn ↦ eqTemp δ R T₀ (f Kn t x)
    let divU : ℝ → ℝ := fun Kn ↦ spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x
    let γ : ℝ → ℝ := fun Kn ↦ adiabaticIndex δ R T₀ (Teq Kn)
    ((fun Kn ↦ Ttr Kn - Trot Kn -
      (-Kn * Zrot * τc * (γ Kn - 1) * Teq Kn * divU Kn)) =O[l0] sqFn) ∧
    ((fun Kn ↦ Ttr Kn - Tvib Kn -
      (-Kn * Zvib * τc * (γ Kn - 1) * Teq Kn * divU Kn)) =O[l0] sqFn) ∧
    ((fun Kn ↦ cvTr R * (Ttr Kn - Teq Kn) + cvRot δ R * (Trot Kn - Teq Kn) +
      cvVib R T₀ (Teq Kn) * (Tvib Kn - Teq Kn)) =O[l0] sqFn) ∧
    ((fun Kn ↦ eVib R T₀ (Ttr Kn) - eVib R T₀ (Tvib Kn) -
      cvVib R T₀ (Teq Kn) * (Ttr Kn - Tvib Kn)) =O[l0] sqFn) ∧
    ((fun Kn ↦ Ttr Kn - Teq Kn -
      (-Kn * τc * (γ Kn - 1) * Teq Kn *
        (Zrot * (cvRot δ R / cvTot δ R T₀ (Teq Kn)) +
          Zvib * (cvVib R T₀ (Teq Kn) / cvTot δ R T₀ (Teq Kn))) * divU Kn)) =O[l0] sqFn) := by
  intro Ttr Trot Tvib Teq divU γ
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, _, hτ, hZrot, hZvib, hτc⟩
  obtain ⟨ρMin, _, TMin, TMax, _, hρMin, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨_, hO_vib_O1, hO_tr_eq_O1, _, hO_vib_eq_O1, _, _, _, _, _⟩ :=
    euler_temp_deviations_isBigO h.hhydro
  obtain ⟨_, hO_rT⟩ := euler_residuals_isBigO h
  obtain ⟨Ce, _, hCe⟩ := eVib_diff_taylor_Icc (R := R) (TMax := TMax) hT₀ hTMin
  have hO_invρ := isBigO_inv_of_ge hρMin (hbd.mono fun _ k ↦ k.1.1)
  have hO_cvVib := isBigO_cvVib_eq h
  have hM_x := (hbd.and (h.hdiff_t_nhds.and (h.hdiff_x_nhds.and h.hres_mass_nhds))).mono
    fun Kn ⟨hKb, hdt, hdx, hrm⟩ ↦
      localMaxwellianField_transport_moments (δ := δ) (R := R) (T₀ := T₀) (f := f Kn) (t := t)
        (y := x) hδ hR hT₀ (lt_of_lt_of_le hρMin hKb.1.1) (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)
        hdt.self_of_nhds.1 hdt.self_of_nhds.2.1 hdt.self_of_nhds.2.2 hdx.self_of_nhds.1
        hdx.self_of_nhds.2.1 hdx.self_of_nhds.2.2 hrm.self_of_nhds
  have hO_rot : (fun Kn ↦ Ttr Kn - Trot Kn -
      (-Kn * Zrot * τc * (γ Kn - 1) * Teq Kn * divU Kn)) =O[l0] sqFn := by
    refine (((isBigO_kn_mul_id hO_rT).const_mul_left (Zrot * τc)).add
      ((isBigO_kn_mul_id (isBigO_mul_one hO_invρ h.hO_rem_transport.1)).const_mul_left
        (2 * Zrot * τc / (δ * R)))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds,
      h.hhydro.hint_G_nhds, hM_x] with Kn hKn hkin hpos hintf hintG hMx
    have hpx := hpos.self_of_nhds; have hfx := hintf.self_of_nhds; have hGx := hintG.self_of_nhds
    have hrm := nonDimEsbgk_rot_moment hδ hR hT₀ hτ.ne' hZrot.ne' hτc.ne' hKn hpx.1.ne'
      hpx.2.2.2.2.1 (by rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hpx.2.2.2.2.2.1)
      hpx.2.2.2.2.2.2 hkin.self_of_nhds hGx.1 hfx.2.2.2.1
    have hρ_pos := hpx.1; dsimp only [Ttr, Trot]
    rw [hrm, show transportRotMoment (f Kn) t x =
      transportRotMoment (localMaxwellianField δ R T₀ (f Kn)) t x +
      (transportRotMoment (f Kn) t x -
        transportRotMoment (localMaxwellianField δ R T₀ (f Kn)) t x) by ring, hMx.1]
    field_simp; ring
  have hO_evib_lin : (fun Kn ↦ eVib R T₀ (Ttr Kn) - eVib R T₀ (Tvib Kn) -
      cvVib R T₀ (Teq Kn) * (Ttr Kn - Tvib Kn)) =O[l0] sqFn :=
    isBigO_of_abs_le Ce (isBigO_abs_sum_mul hO_tr_eq_O1 hO_vib_eq_O1 hO_vib_O1)
      (hbd.mono fun _ hKb ↦ by
        have h1 := hCe _ hKb.2.1 _ hKb.2.2.2.1 _ hKb.2.2.2.2.1
        rwa [mul_assoc, ← abs_of_nonneg (by positivity :
          0 ≤ (|Ttr _ - Teq _| + |Tvib _ - Teq _|) * |Ttr _ - Tvib _|)] at h1)
  have hO_vib_cv : (fun Kn ↦ cvVib R T₀ (Teq Kn) * (Ttr Kn - Tvib Kn -
      (-Kn * Zvib * τc * (γ Kn - 1) * Teq Kn * divU Kn))) =O[l0] sqFn := by
    refine ((((isBigO_kn_mul_id (isBigO_mul_one hO_cvVib hO_rT)).const_mul_left (Zvib * τc)).add
      ((isBigO_kn_mul_id (isBigO_mul_one hO_invρ h.hO_rem_transport.2.1)).const_mul_left
        (Zvib * τc))).sub hO_evib_lin).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds,
      h.hhydro.hint_G_nhds, hM_x] with Kn hKn hkin hpos hintf hintG hMx
    have hpx := hpos.self_of_nhds; have hfx := hintf.self_of_nhds; have hGx := hintG.self_of_nhds
    have hvm := nonDimEsbgk_vib_moment hδ hR hT₀ hτ.ne' hZvib.ne' hτc.ne' hKn hpx.1.ne'
      hpx.2.2.2.1 hpx.2.2.2.2.1 hpx.2.2.2.2.2.1 hpx.2.2.2.2.2.2 hkin.self_of_nhds hGx.2.1
      hfx.2.2.2.2.1
    have hρ_pos := hpx.1; dsimp only [Ttr, Tvib]
    rw [hvm, show transportVibMoment R T₀ (f Kn) t x =
      transportVibMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t x +
      (transportVibMoment R T₀ (f Kn) t x -
        transportVibMoment R T₀ (localMaxwellianField δ R T₀ (f Kn)) t x) by ring, hMx.2.1]
    field_simp; ring
  have hO_vib : (fun Kn ↦ Ttr Kn - Tvib Kn -
      (-Kn * Zvib * τc * (γ Kn - 1) * Teq Kn * divU Kn)) =O[l0] sqFn :=
    (isBigO_div_of_ge (cvVib_pos hR hT₀ hTMin) (hbd.mono fun _ hKb ↦
      (strictMonoOn_cvVib hR hT₀).monotoneOn hTMin (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)
        hKb.2.2.2.2.1.1) hO_vib_cv).congr' (hbd.mono fun _ hKb ↦
      mul_div_cancel_left₀ _ (cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne')
      EventuallyEq.rfl
  have hO_tot : (fun Kn ↦ cvTr R * (Ttr Kn - Teq Kn) + cvRot δ R * (Trot Kn - Teq Kn) +
      cvVib R T₀ (Teq Kn) * (Tvib Kn - Teq Kn)) =O[l0] sqFn := by
    refine (isBigO_of_abs_le Ce (isBigO_id_mul_id hO_vib_eq_O1 hO_vib_eq_O1) (hbd.mono fun _ hKb ↦
      by have h1 := hCe _ hKb.2.2.2.1 _ hKb.2.2.2.2.1 _ hKb.2.2.2.2.1
         rwa [sub_self, abs_zero, add_zero, mul_assoc, ← abs_mul] at h1)).neg_left.congr'
      ?_ EventuallyEq.rfl
    filter_upwards [h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds] with Kn hpos hintf
    have hpx := hpos.self_of_nhds; have hfx := hintf.self_of_nhds
    obtain ⟨hE_eq, hE_pos⟩ := specificInternalEnergy_eq_and_pos hδ hR hT₀ hpx.2.1 hpx.2.2.1
      hpx.2.2.2.1 hfx.2.2.1 hfx.2.2.2.1 hfx.2.2.2.2.1
    have hET : eTot δ R T₀ (Teq Kn) = eTr R (Ttr Kn) + eRot δ R (Trot Kn) + eVib R T₀ (Tvib Kn) :=
      by dsimp only [Teq, Ttr, Trot, Tvib]; rw [eqTemp_apply, eTot_eTotInv hδ hR hT₀ hE_pos]
         exact hE_eq
    rw [eTot_apply, eTr_apply, eTr_apply, eRot_apply, eRot_apply] at hET
    rw [cvTr_apply, cvRot_apply]; linarith
  have hO_tr_eq_fo : (fun Kn ↦ Ttr Kn - Teq Kn -
      (-Kn * τc * (γ Kn - 1) * Teq Kn *
        (Zrot * (cvRot δ R / cvTot δ R T₀ (Teq Kn)) +
          Zvib * (cvVib R T₀ (Teq Kn) / cvTot δ R T₀ (Teq Kn))) * divU Kn)) =O[l0] sqFn := by
    refine (isBigO_div_of_ge (d := fun Kn ↦ cvTot δ R T₀ (Teq Kn))
      (by positivity : (0 : ℝ) < (3 / 2) * R) (hbd.mono fun _ hKb ↦ by
        rw [cvTot_apply, cvTr_apply, cvRot_apply]
        have := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1); nlinarith)
      ((hO_tot.add (hO_rot.const_mul_left (cvRot δ R))).add
        (isBigO_mul_one hO_cvVib hO_vib))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hbd] with Kn hKb
    have hcv : cvTot δ R T₀ (Teq Kn) ≠ 0 :=
      (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
    have hlin : cvTot δ R T₀ (Teq Kn) * (Ttr Kn - Teq Kn) =
        (cvTr R * (Ttr Kn - Teq Kn) + cvRot δ R * (Trot Kn - Teq Kn) +
          cvVib R T₀ (Teq Kn) * (Tvib Kn - Teq Kn)) +
        cvRot δ R * (Ttr Kn - Trot Kn) + cvVib R T₀ (Teq Kn) * (Ttr Kn - Tvib Kn) := by
      rw [cvTot_apply]; ring
    field_simp [hcv]; linear_combination -hlin
  exact ⟨hO_rot, hO_vib, hO_tot, hO_evib_lin, hO_tr_eq_fo⟩

/-- First-order expansion of `T_{rot}^{rel}` up to `O(Kn^2)` derived from `nonDimEsbgkEquation`
(Appendix C, `sec:hydrodynamic-limits`, lines 1681–1686). -/
theorem firstOrderTempRotRel_expansion {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ relaxationTempRot δ R τ Zrot τc (trTemp R (f Kn t x)) (rotTemp δ R (f Kn t x)) -
      firstOrderTempRotRel δ R T₀ τ Zrot Zvib τc (eqTemp δ R T₀ (f Kn t x))
        (spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x) Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)
          := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, _, _, hZrot, _, hτc⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  obtain ⟨hO_rot, _, _, _, hO_tr_eq⟩ := temp_deviations_firstOrder_isBigO h
  refine (hO_tr_eq.add (hO_rot.const_mul_left (τ / (Zrot * τc) - 1))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hbd] with Kn hKb
  have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
  rw [relaxationTempRot_apply, eRotInv_apply, relaxationEnergyRot_apply, eRot_apply, eRot_apply,
    firstOrderTempRotRel_apply]
  field_simp [hδ.ne', hR.ne', hZrot.ne', hτc.ne', hcv]; ring

/-- First-order expansion of `T_{vib}^{rel}` up to `O(Kn^2)` derived from `nonDimEsbgkEquation`
(Appendix C, `sec:hydrodynamic-limits`, lines 1687–1691). -/
theorem firstOrderTempVibRel_expansion {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t x)) (vibTemp R T₀ (f Kn t x)) -
      firstOrderTempVibRel δ R T₀ τ Zrot Zvib τc (eqTemp δ R T₀ (f Kn t x))
        (spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x) Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)
          := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, _, _, _, hZvib, hτc⟩
  obtain ⟨_, _, TMin, TMax, _, _, _, hTMin, hTle, _, hbd⟩ := h.hhydro.hbounds
  obtain ⟨_, hO_vib, _, hO_evib_lin, hO_tr_eq⟩ := temp_deviations_firstOrder_isBigO h
  obtain ⟨_, hO_vib_O1, hO_tr_eq_O1, _, hO_vib_eq_O1, _, _, _, _, _⟩ :=
    euler_temp_deviations_isBigO h.hhydro
  have hTMin2 : 0 < TMin / 2 := half_pos hTMin
  have hTMax_pos : 0 < TMax := lt_of_lt_of_le hTMin hTle
  obtain ⟨Cr, _, hCr⟩ :=
    relaxationTempVib_taylor_Icc (R := R) (T₀ := T₀) (τ := τ) (Zvib := Zvib) (τc := τc)
      (TMin := TMin / 2) (TMax := 2 * TMax) hR hT₀ hTMin2
  have hEvib_diff_O1 : (fun Kn ↦ eVib R T₀ (trTemp R (f Kn t x)) -
      eVib R T₀ (vibTemp R T₀ (f Kn t x))) =O[l0] id :=
    ((hO_evib_lin.trans (Asymptotics.IsBigO.of_bound 1 <|
      (eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).mono
        fun _ hKn ↦ by
          rw [Real.dist_eq, sub_zero] at hKn
          simp only [sqFn, id, one_mul, Real.norm_eq_abs, sq, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hKn.le)).add
      (isBigO_mul_one (isBigO_cvVib_eq h) hO_vib_O1)).congr'
        (Eventually.of_forall fun _ ↦ by dsimp only; ring) EventuallyEq.rfl
  have hrel_Icc : ∀ᶠ Kn in l0, relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t x))
      (vibTemp R T₀ (f Kn t x)) ∈ Icc (TMin / 2) (2 * TMax) := by
    have hmono := strictMonoOn_eVib hR hT₀; have h2TMax : 0 < 2 * TMax := by linarith
    have htend := (hEvib_diff_O1.const_mul_left (τ / (Zvib * τc))).trans_tendsto
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    filter_upwards [hbd, htend.eventually (Metric.ball_mem_nhds (0 : ℝ)
      (lt_min (sub_pos.mpr (hmono hTMin2 hTMin (by linarith)))
        (sub_pos.mpr (hmono hTMax_pos h2TMax (by linarith)))))] with Kn hKb hsmall
    rw [Real.dist_eq, sub_zero] at hsmall
    have hlow := hmono.monotoneOn hTMin (lt_of_lt_of_le hTMin hKb.2.2.2.1.1) hKb.2.2.2.1.1
    have hhigh := hmono.monotoneOn (lt_of_lt_of_le hTMin hKb.2.2.2.1.1) hTMax_pos hKb.2.2.2.1.2
    have hΔ := abs_le.mp hsmall.le
    have hElo : eVib R T₀ (TMin / 2) ≤ relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f Kn t x))
        (vibTemp R T₀ (f Kn t x)) := by
      rw [relaxationEnergyVib_apply]; linarith [hΔ.1, min_le_left
        (eVib R T₀ TMin - eVib R T₀ (TMin / 2)) (eVib R T₀ (2 * TMax) - eVib R T₀ TMax)]
    have hEhi : relaxationEnergyVib R T₀ τ Zvib τc (trTemp R (f Kn t x))
        (vibTemp R T₀ (f Kn t x)) ≤ eVib R T₀ (2 * TMax) := by
      rw [relaxationEnergyVib_apply]; linarith [hΔ.2, min_le_right
        (eVib R T₀ TMin - eVib R T₀ (TMin / 2)) (eVib R T₀ (2 * TMax) - eVib R T₀ TMax)]
    have hEpos := lt_of_lt_of_le (eVib_pos hR hT₀ hTMin2) hElo; rw [relaxationTempVib_apply]
    have h1 := monotoneOn_eVibInv hR hT₀ (eVib_pos hR hT₀ hTMin2) hEpos hElo
    have h2 := monotoneOn_eVibInv hR hT₀ hEpos (eVib_pos hR hT₀ h2TMax) hEhi
    rw [eVibInv_eVib hR hT₀ hTMin2] at h1; rw [eVibInv_eVib hR hT₀ h2TMax] at h2; exact ⟨h1, h2⟩
  have hO_rel_lin : (fun Kn ↦ relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t x))
      (vibTemp R T₀ (f Kn t x)) - (vibTemp R T₀ (f Kn t x) + (τ / (Zvib * τc)) *
        (trTemp R (f Kn t x) - vibTemp R T₀ (f Kn t x)))) =O[l0] sqFn :=
    isBigO_of_abs_le Cr (isBigO_abs_sum_mul hO_tr_eq_O1 hO_vib_eq_O1 hO_vib_O1) (by
      filter_upwards [hbd, hrel_Icc, h.hhydro.hpos_nhds] with Kn hKb hIcc hpos
      have hsub : Icc TMin TMax ⊆ Icc (TMin / 2) (2 * TMax) := fun _ hz ↦
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1 := hCr _ (hsub hKb.2.1) _ (hsub hKb.2.2.2.1) _ (hsub hKb.2.2.2.2.1) hIcc
        hpos.self_of_nhds.2.2.2.2.2.1
      rwa [mul_assoc, ← abs_of_nonneg (by positivity :
        0 ≤ (|trTemp R (f Kn t x) - eqTemp δ R T₀ (f Kn t x)| +
          |vibTemp R T₀ (f Kn t x) - eqTemp δ R T₀ (f Kn t x)|) *
          |trTemp R (f Kn t x) - vibTemp R T₀ (f Kn t x)|)] at h1)
  refine ((hO_tr_eq.add (hO_vib.const_mul_left (τ / (Zvib * τc) - 1))).add hO_rel_lin).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hbd] with Kn hKb
  have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
  rw [firstOrderTempVibRel_apply]; field_simp [hZvib.ne', hτc.ne', hcv]; ring

/-- First-order expansion of `T_{tr}^{rel}` up to `O(Kn^2)` derived from `nonDimEsbgkEquation`
(Appendix C, `sec:hydrodynamic-limits`, lines 1692–1696). -/
theorem firstOrderTempTrRel_expansion {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R (f Kn t x))
        (rotTemp δ R (f Kn t x)) (vibTemp R T₀ (f Kn t x)) -
      firstOrderTempTrRel δ R T₀ τ Zrot Zvib τc (eqTemp δ R T₀ (f Kn t x))
        (spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x) Kn) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)
          := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, _, _, hZrot, hZvib, hτc⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  obtain ⟨hO_rot, hO_vib, _, hO_evib_lin, hO_tr_eq⟩ := temp_deviations_firstOrder_isBigO h
  refine (((hO_tr_eq.sub (hO_rot.const_mul_left ((τ / (Zrot * τc)) * (cvRot δ R / cvTr R)))).sub
    ((isBigO_mul_one (isBigO_cvVib_eq h) hO_vib).const_mul_left (τ / (Zvib * τc) / cvTr R))).sub
    (hO_evib_lin.const_mul_left (τ / (Zvib * τc) / cvTr R))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hbd] with Kn hKb
  have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
  rw [relaxationTempTr_apply, eTrInv_apply, relaxationEnergyTr_apply, eTr_apply, eRot_apply,
    eRot_apply, firstOrderTempTrRel_apply,
    show cvVib R T₀ (eqTemp δ R T₀ (f Kn t x)) =
      cvTot δ R T₀ (eqTemp δ R T₀ (f Kn t x)) - cvTr R - cvRot δ R by rw [cvTot_apply]; ring,
    cvRot_apply, cvTr_apply]
  field_simp [hR.ne', hZrot.ne', hZvib.ne', hτc.ne', hcv]; ring

/-- First-order expansion of the relaxation tensor `Π` up to `O(Kn^2)` derived from
`nonDimEsbgkEquation` (Appendix C, `sec:hydrodynamic-limits`, lines 1702–1709). -/
theorem firstOrderTensorPi_expansion {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ relaxationTensorPi R Pr (trTemp R (f Kn t x))
        (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R (f Kn t x))
          (rotTemp δ R (f Kn t x)) (vibTemp R T₀ (f Kn t x))) (tempTensor (f Kn t x)) -
      firstOrderTensorPi δ R T₀ Pr τ Zrot Zvib τc (eqTemp δ R T₀ (f Kn t x))
        (spatialDiv (fun y ↦ bulkVelocity (f Kn t y)) x) Kn (tempTensor (f Kn t x)))
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, _, _, _⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  have hscalar := ((firstOrderTempTrRel_expansion h).sub
    ((temp_deviations_firstOrder_isBigO h).2.2.2.2.const_mul_left ((Pr - 1) / Pr))).const_mul_left R
  refine isBigO_mat3_of_entry fun a b ↦ ?_
  by_cases hab : a = b
  · subst hab
    refine hscalar.congr' ?_ EventuallyEq.rfl
    filter_upwards [hbd] with Kn hKb
    have hcv := (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
    simp only [Matrix.sub_apply, relaxationTensorPi_apply, firstOrderTensorPi_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      firstOrderTempTrRel_apply]
    field_simp [hPr.ne', hτ.ne', hcv]; ring
  · refine (Asymptotics.isBigO_zero _ l0).congr' (Eventually.of_forall fun _ ↦ ?_) EventuallyEq.rfl
    simp [relaxationTensorPi_apply, firstOrderTensorPi_apply, hab]

/-! ### 5. Derived Fourier Heat-Flux Law, Viscous Stress Closure, and Navier–Stokes Limit -/

private lemma heatFlux_closure_value_and_fderiv {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    let qNS : ℝ → Vec3 → Vec3 := fun Kn y ↦ navierStokesHeatFlux (thermalConductivity δ R T₀
      (shearViscosity τ (equilibriumPressure R (massDensity (f Kn t y))
        (eqTemp δ R T₀ (f Kn t y))) Pr) Pr (eqTemp δ R T₀ (f Kn t y)))
      (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y
    (∀ᶠ Kn in l0, ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ qNS Kn y a) x) ∧
    (∀ a : Fin 3, (fun Kn ↦ heatFlux R T₀ (f Kn t x) a - Kn * qNS Kn x a) =O[l0] sqFn) ∧
    (∀ a c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ heatFlux R T₀ (f Kn t y) a - Kn * qNS Kn y a) x
      (e3 c)) =O[l0] sqFn) := by
  intro qNS
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, _, _, _⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨hO_ru, _⟩ := euler_residuals_isBigO h
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let Teq : ℝ → Vec3 → ℝ := fun Kn y ↦ eqTemp δ R T₀ (f Kn t y)
  let M : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun Kn ↦ localMaxwellianField δ R T₀ (f Kn)
  let Φq : ℝ → Vec3 → ℝ := fun Kn y ↦ ρ Kn y * (eTot δ R T₀ (Teq Kn y) + R * Teq Kn y)
  have hdiff_qNS : ∀ᶠ Kn in l0, ∀ a : Fin 3, DifferentiableAt ℝ (fun y ↦ qNS Kn y a) x := by
    filter_upwards [hbd, h.hhydro.hdiff_x, h.hdiff_grad_x] with Kn hKb hKd hKg a
    have hcp : DifferentiableAt ℝ (fun y ↦ cpTot δ R T₀ (Teq Kn y)) x :=
      (hasDerivAt_cpTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le hTMin
        hKb.2.2.2.2.1.1)).differentiableAt.comp x hKd.2.2.2.2.2.1
    rw [show (fun y ↦ qNS Kn y a) = fun y ↦ -(τ * (ρ Kn y * R * Teq Kn y) * Pr *
        cpTot δ R T₀ (Teq Kn y) * Pr⁻¹) * spatialGrad (Teq Kn) y a by
      ext y; simp [qNS, navierStokesHeatFlux_apply, thermalConductivity_apply,
        shearViscosity_apply, equilibriumPressure_apply, ρ, Teq, div_eq_mul_inv]]
    exact (((((((hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1).const_mul τ).mul_const Pr).fun_mul
      hcp).mul_const Pr⁻¹).neg).fun_mul (hKg.2 a)
  have hloc_q : ∀ᶠ Kn in l0, ∀ᶠ y in 𝓝 x, ∀ a : Fin 3,
      heatFlux R T₀ (f Kn t y) a - Kn * qNS Kn y a =
        Kn * (-τ * ((transportHeatMoment R T₀ (f Kn) t y a -
          transportHeatMoment R T₀ (M Kn) t y a) + Φq Kn y * eulerResMom δ R T₀ (f Kn) t y a)) := by
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds,
      h.hhydro.hint_G_nhds, h.hdiff_t_nhds, h.hdiff_x_nhds, h.hres_mass_nhds] with
      Kn hKn hkin hpos hintf hintG hdt hdx hrm
    filter_upwards [hkin, hpos, hintf, hintG, hdt, hdx, hrm] with
      y hky hpy hfy hGy hdty hdxy hrmy a
    have hTpos := eqTemp_pos_of_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1 hpy.2.2.2.1 hfy.2.2.1 hfy.2.2.2.1
      hfy.2.2.2.2.1
    have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t y))
        (vibTemp R T₀ (f Kn t y)) := by
      rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hpy.2.2.2.2.2.1
    have hqm := congrArg (fun w : Vec3 ↦ w a) (nonDimEsbgk_heatFlux_moment hδ hR hT₀ hτ.ne' hKn
      hpy.1.ne' hpy.2.2.2.2.1 hTvibRel hpy.2.2.2.2.2.2 hky hGy.2.2.2 hfy.2.2.2.2.2.2.2)
    have hMm := (localMaxwellianField_transport_moments (δ := δ) (R := R) (T₀ := T₀)
      (f := f Kn) (t := t) (y := y) hδ hR hT₀ hpy.1 hTpos hdty.1 hdty.2.1 hdty.2.2
      hdxy.1 hdxy.2.1 hdxy.2.2 hrmy).2.2.2 a
    simp only [PiLp.smul_apply, smul_eq_mul] at hqm
    rw [hqm, show transportHeatMoment R T₀ (f Kn) t y a = transportHeatMoment R T₀ (M Kn) t y a +
      (transportHeatMoment R T₀ (f Kn) t y a - transportHeatMoment R T₀ (M Kn) t y a) by ring]
    dsimp only [M, Φq, qNS, ρ, Teq] at hMm ⊢
    rw [hMm, navierStokesHeatFlux_apply, thermalConductivity_apply, shearViscosity_apply,
      equilibriumPressure_apply]; field_simp [hPr.ne']; ring
  have hO_ρ := isBigO_rho h
  have hO_eR := isBigO_of_continuousOn_Icc (fun _ hT ↦
    ((hasDerivAt_eTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le hTMin hT.1)).continuousAt.add
      (continuousAt_id.const_mul R)).continuousWithinAt) (hbd.mono fun _ k ↦ k.2.2.2.2.1)
  have hO_cp := isBigO_of_continuousOn_Icc (fun _ hT ↦
    (hasDerivAt_cpTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le hTMin
      hT.1)).continuousAt.continuousWithinAt) (hbd.mono fun _ k ↦ k.2.2.2.2.1)
  have hO_Φq : (fun Kn ↦ Φq Kn x) =O[l0] oneFn := isBigO_mul_one hO_ρ hO_eR
  have hdiff_Φq : ∀ᶠ Kn in l0, DifferentiableAt ℝ (Φq Kn) x :=
    hbd.and h.hhydro.hdiff_x |>.mono fun _ ⟨hKb, hKd⟩ ↦
      hKd.1.fun_mul (((hasDerivAt_eTot (δ := δ) (R := R) hT₀
        (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.comp x
        hKd.2.2.2.2.2.1).fun_add (hKd.2.2.2.2.2.1.const_mul R))
  have hO_dΦq (c : Fin 3) : (fun Kn ↦ fderiv ℝ (Φq Kn) x (e3 c)) =O[l0] oneFn := by
    refine ((isBigO_mul_one (h.hhydro.hO_grad_macro.1 c) hO_eR).add
      (isBigO_mul_one hO_ρ (isBigO_mul_one hO_cp (h.hhydro.hO_grad_macro.2.2.2.2.2 c)))).congr'
      ?_ EventuallyEq.rfl
    filter_upwards [hbd, h.hhydro.hdiff_x] with Kn hKb hKd
    have hd_eR : HasDerivAt (fun T ↦ eTot δ R T₀ T + R * T) (cpTot δ R T₀ (Teq Kn x)) (Teq Kn x) :=
      ((hasDerivAt_eTot (δ := δ) (R := R) hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).add
        ((hasDerivAt_id _).const_mul R)).congr_deriv (by rw [cpTot_apply]; ring)
    have hdiff_eR : DifferentiableAt ℝ (fun y ↦ eTot δ R T₀ (Teq Kn y) + R * Teq Kn y) x :=
      hd_eR.differentiableAt.comp x hKd.2.2.2.2.2.1
    dsimp only [Φq]; rw [fderiv_fun_mul hKd.1 hdiff_eR]
    simp only [add_apply, smul_apply, smul_eq_mul, Pi.add_apply, id_eq]
    rw [fderiv_comp_scalar_apply hd_eR hKd.2.2.2.2.2.1 c]; ring
  have hdiff_rem (a : Fin 3) : ∀ᶠ Kn in l0, DifferentiableAt ℝ (fun y ↦
      transportHeatMoment R T₀ (f Kn) t y a - transportHeatMoment R T₀ (M Kn) t y a) x := by
    filter_upwards [h.hhydro.hdiff_x, hdiff_qNS, hdiff_Φq, h.hdiff_res_x, hloc_q, hKn_ne] with
      Kn hKd hdqNS hdΦ hdr hloc hKn
    have heq : (fun y ↦ transportHeatMoment R T₀ (f Kn) t y a -
        transportHeatMoment R T₀ (M Kn) t y a) =ᶠ[𝓝 x] fun y ↦ (heatFlux R T₀ (f Kn t y) a -
          Kn * qNS Kn y a) * (-(Kn * τ))⁻¹ - Φq Kn y * eulerResMom δ R T₀ (f Kn) t y a :=
      hloc.mono fun y hy ↦ by have h1 := hy a; field_simp [hKn, hτ.ne'] at h1 ⊢; linarith
    exact heq.differentiableAt_iff.mpr ((((hKd.2.2.2.2.2.2.2.2.1 a).fun_sub
      ((hdqNS a).const_mul Kn)).mul_const _).fun_sub (hdΦ.fun_mul (hdr.1 a)))
  refine ⟨hdiff_qNS, fun a ↦ (isBigO_kn_mul_id (((h.hO_rem_transport.2.2.2 a).add
      (isBigO_mul_one hO_Φq (hO_ru a))).const_mul_left (-τ))).congr'
      (hloc_q.mono fun _ hK ↦ (hK.self_of_nhds a).symm) EventuallyEq.rfl, fun a c ↦ ?_⟩
  have hdiff_sum := (hdiff_rem a).and (hdiff_Φq.and h.hdiff_res_x) |>.mono fun _ ⟨h1, h2, h3⟩ ↦
    h1.fun_add (h2.fun_mul (h3.1 a))
  refine (isBigO_fderiv_kn_mul c (hdiff_sum.mono fun _ d ↦ d.const_mul (-τ))
    (isBigO_fderiv_const_mul (-τ) c hdiff_sum (isBigO_fderiv_add c (hdiff_rem a)
      (hdiff_Φq.and h.hdiff_res_x |>.mono fun _ ⟨h1, h2⟩ ↦ h1.fun_mul (h2.1 a))
      (h.hO_drem_transport.2.2.2 a c) (isBigO_fderiv_mul c hdiff_Φq
        (h.hdiff_res_x.mono fun _ d ↦ d.1 a) hO_Φq (hO_dΦq c) (hO_ru a)
        (h.hO_dres_x.1 a c))))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hloc_q] with Kn hK
  rw [Filter.EventuallyEq.fderiv_eq (hK.mono fun y hy ↦ hy a)]

/-- Fourier's heat-flux law `q = -Kn κ ∇T_{eq} + O(Kn^2)` with `κ = μ c_p(T_{eq}) / Pr`
derived directly from `nonDimEsbgkEquation` (Prop. `prop:CNS`, lines 1357–1361). -/
theorem navierStokes_heatFlux_closure {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ heatFlux R T₀ (f Kn t x) - Kn • navierStokesHeatFlux
      (thermalConductivity δ R T₀ (shearViscosity τ (equilibriumPressure R
        (massDensity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x))) Pr) Pr (eqTemp δ R T₀ (f Kn t x)))
      (fun y ↦ eqTemp δ R T₀ (f Kn t y)) x) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) :=
  isBigO_vec3_of_coord fun a ↦ (heatFlux_closure_value_and_fderiv h).2.1 a

private lemma stress_closure_value_and_fderiv {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ} {t : ℝ} {x : Vec3}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    let σ : ℝ → Vec3 → Mat3 := fun Kn y ↦ navierStokesViscousStress
      (shearViscosity τ (equilibriumPressure R (massDensity (f Kn t y))
        (eqTemp δ R T₀ (f Kn t y))) Pr)
      (volumeViscosity δ R T₀ (equilibriumPressure R (massDensity (f Kn t y))
        (eqTemp δ R T₀ (f Kn t y))) (Zrot * τc) (Zvib * τc) (eqTemp δ R T₀ (f Kn t y)))
      (fun z ↦ bulkVelocity (f Kn t z)) y
    (∀ᶠ Kn in l0, ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ σ Kn y a b) x) ∧
    (∀ a b : Fin 3, (fun Kn ↦ pressureTensor (f Kn t x) a b -
      equilibriumPressure R (massDensity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x)) *
        (1 : Mat3) a b + Kn * σ Kn x a b) =O[l0] sqFn) ∧
    (∀ a b c : Fin 3, (fun Kn ↦ fderiv ℝ (fun y ↦ pressureTensor (f Kn t y) a b -
      equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y)) *
        (1 : Mat3) a b + Kn * σ Kn y a b) x (e3 c)) =O[l0] sqFn) := by
  intro σ
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, hτ, hZrot, hZvib, hτc⟩
  obtain ⟨_, _, TMin, _, _, _, _, hTMin, _, _, hbd⟩ := h.hhydro.hbounds
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨_, hO_rT⟩ := euler_residuals_isBigO h
  obtain ⟨hdiff_Rv, hO_Rv, hO_dRv⟩ := vibRemainder_and_fderiv_isBigO h
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let Teq : ℝ → Vec3 → ℝ := fun Kn y ↦ eqTemp δ R T₀ (f Kn t y)
  let M : ℝ → ℝ → Vec3 → Vec3 → ℝ → ℕ → ℝ := fun Kn ↦ localMaxwellianField δ R T₀ (f Kn)
  let invCv : ℝ → Vec3 → ℝ := fun Kn y ↦ (cvTot δ R T₀ (Teq Kn y))⁻¹
  let dMr : ℝ → Vec3 → ℝ := fun Kn y ↦
    transportRotMoment (f Kn) t y - transportRotMoment (M Kn) t y
  let dMv : ℝ → Vec3 → ℝ := fun Kn y ↦
    transportVibMoment R T₀ (f Kn) t y - transportVibMoment R T₀ (M Kn) t y
  let dMs : ℝ → Vec3 → Fin 3 → Fin 3 → ℝ := fun Kn y a b ↦
    transportStressMoment (f Kn) t y a b - transportStressMoment (M Kn) t y a b
  let Acoeff : ℝ → Vec3 → ℝ := fun Kn y ↦
    R * invCv Kn y * ρ Kn y * (Zrot * τc * cvRot δ R + Zvib * τc * cvVib R T₀ (Teq Kn y)) -
      (2 / 3) * Pr * τ * ρ Kn y * (cvRot δ R + cvVib R T₀ (Teq Kn y)) - (Pr * τ * R) * ρ Kn y
  let Bcoeff : ℝ → Vec3 → ℝ := fun Kn y ↦ -R * invCv Kn y * ρ Kn y
  have hdiff_σ : ∀ᶠ Kn in l0, ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ σ Kn y a b) x := by
    filter_upwards [hbd, h.hhydro.hdiff_x, h.hdiff_grad_x] with Kn hKb hKd hKg a b
    have hTpos := lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1
    have hcv_ne := (cvTot_pos hδ hR hT₀ hTpos).ne'
    have hcvv : DifferentiableAt ℝ (fun y ↦ cvVib R T₀ (Teq Kn y)) x :=
      (hasDerivAt_cvVib (R := R) hT₀ hTpos).differentiableAt.comp x hKd.2.2.2.2.2.1
    have hcvt : DifferentiableAt ℝ (fun y ↦ cvTot δ R T₀ (Teq Kn y)) x :=
      (hasDerivAt_cvTot (δ := δ) (R := R) hT₀ hTpos).differentiableAt.comp x hKd.2.2.2.2.2.1
    have hp : DifferentiableAt ℝ (fun y ↦ equilibriumPressure R (ρ Kn y) (Teq Kn y)) x := by
      simp_rw [equilibriumPressure_apply]; exact (hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1
    have hμ : DifferentiableAt ℝ (fun y ↦
        shearViscosity τ (equilibriumPressure R (ρ Kn y) (Teq Kn y)) Pr) x := by
      simp_rw [shearViscosity_apply]; exact (hp.const_mul τ).mul_const Pr
    have hζ : DifferentiableAt ℝ (fun y ↦ volumeViscosity δ R T₀
        (equilibriumPressure R (ρ Kn y) (Teq Kn y)) (Zrot * τc) (Zvib * τc) (Teq Kn y)) x := by
      simp_rw [volumeViscosity_apply, div_eq_mul_inv, sq]
      have hcv2 := (hcvt.fun_mul hcvt).fun_inv (mul_ne_zero hcv_ne hcv_ne)
      exact (hp.mul_const R).fun_mul
        ((((hcv2.const_mul _).const_mul _).fun_add ((hcvv.fun_mul hcv2).const_mul _)))
    have hdiv := diff_spatialDiv_of_velGrad hKg.1; simp_rw [σ, navierStokesViscousStress_apply]
    exact (hμ.fun_mul (((hKg.1 a b).fun_add (hKg.1 b a)).fun_sub
      ((hdiv.const_mul (2 / 3)).mul_const _))).fun_add ((hζ.fun_mul hdiv).mul_const _)
  have hloc_P : ∀ᶠ Kn in l0, ∀ᶠ y in 𝓝 x, ∀ a b : Fin 3,
      pressureTensor (f Kn t y) a b - equilibriumPressure R (ρ Kn y) (Teq Kn y) * (1 : Mat3) a b +
        Kn * σ Kn y a b =
      (1 : Mat3) a b * (Kn * (R * invCv Kn y * (Zrot * τc * dMr Kn y + Zvib * τc * dMv Kn y) -
          (2 / 3) * Pr * τ * (dMr Kn y + dMv Kn y) + Acoeff Kn y * eulerResTemp δ R T₀ (f Kn) t y) +
        Bcoeff Kn y * vibRemainder R T₀ (fun z ↦ trTemp R (f Kn t z)) (Teq Kn) y) -
      Kn * (Pr * τ * dMs Kn y a b) := by
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds,
      h.hhydro.hint_G_nhds, h.hdiff_t_nhds, h.hdiff_x_nhds, h.hres_mass_nhds] with
      Kn hKn hkin hpos hintf hintG hdt hdx hrm
    filter_upwards [hkin, hpos, hintf, hintG, hdt, hdx, hrm] with
      y hky hpy hfy hGy hdty hdxy hrmy a b
    obtain ⟨hE_eq, hEpos⟩ := specificInternalEnergy_eq_and_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1
      hpy.2.2.2.1 hfy.2.2.1 hfy.2.2.2.1 hfy.2.2.2.2.1
    have hTpos := eqTemp_pos_of_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1 hpy.2.2.2.1 hfy.2.2.1 hfy.2.2.2.1
      hfy.2.2.2.2.1
    have hcv_ne : cvTot δ R T₀ (Teq Kn y) ≠ 0 := (cvTot_pos hδ hR hT₀ hTpos).ne'
    have hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R (f Kn t y))
        (vibTemp R T₀ (f Kn t y)) := by
      rw [relaxationTempVib_apply]; exact eVibInv_pos hR hT₀ hpy.2.2.2.2.2.1
    have hPm := congrArg (fun W : Mat3 ↦ W a b) (nonDimEsbgk_pressure_moment hδ hR hT₀ hτ.ne' hKn
      hpy.1.ne' hpy.2.2.2.2.1 hTvibRel hpy.2.2.2.2.2.2 hky hGy.2.2.1 hfy.2.2.2.2.2.2.1)
    have hTrel := nonDimEsbgk_trRel_diff hδ hR hT₀ hτ.ne' hZrot.ne' hZvib.ne' hτc.ne' hKn
      hpy.1.ne' hpy.2.2.2.1 hpy.2.2.2.2.1 hpy.2.2.2.2.2.1 hpy.2.2.2.2.2.2 hky hGy.1 hfy.2.2.2.1
      hGy.2.1 hfy.2.2.2.2.1
    have hrotm := nonDimEsbgk_rot_moment hδ hR hT₀ hτ.ne' hZrot.ne' hτc.ne' hKn hpy.1.ne'
      hpy.2.2.2.2.1 hTvibRel hpy.2.2.2.2.2.2 hky hGy.1 hfy.2.2.2.1
    have hvibm := nonDimEsbgk_vib_moment hδ hR hT₀ hτ.ne' hZvib.ne' hτc.ne' hKn hpy.1.ne'
      hpy.2.2.2.1 hpy.2.2.2.2.1 hpy.2.2.2.2.2.1 hpy.2.2.2.2.2.2 hky hGy.2.1 hfy.2.2.2.2.1
    have hΔP : pressureTensor (f Kn t y) a b - ρ Kn y * R * Teq Kn y * (1 : Mat3) a b =
        (ρ Kn y * R * (trTemp R (f Kn t y) - Teq Kn y) -
          (2 / 3) * Pr * Kn * τ * (transportRotMoment (f Kn) t y +
            transportVibMoment R T₀ (f Kn) t y)) * (1 : Mat3) a b -
          (Pr * Kn * τ) * transportStressMoment (f Kn) t y a b := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, relaxationTensorPi_apply, Matrix.add_apply,
        tempTensor_apply, smul_eq_mul] at hPm
      field_simp [hPr.ne'] at hPm; dsimp only [ρ, Teq]
      linear_combination -hPm + (Pr - 1) * mul_inv_cancel_left₀ hpy.1.ne'
        (pressureTensor (f Kn t y) a b) + Pr * (1 : Mat3) a b * hTrel
    have hρdT : ρ Kn y * (trTemp R (f Kn t y) - Teq Kn y) =
        invCv Kn y * (Kn * (Zrot * τc * transportRotMoment (f Kn) t y +
          Zvib * τc * transportVibMoment R T₀ (f Kn) t y) -
          ρ Kn y * vibRemainder R T₀ (fun z ↦ trTemp R (f Kn t z)) (Teq Kn) y) := by
      have hbal : cvTot δ R T₀ (Teq Kn y) * (trTemp R (f Kn t y) - Teq Kn y) =
          (δ / 2) * R * (trTemp R (f Kn t y) - rotTemp δ R (f Kn t y)) +
          (eVib R T₀ (trTemp R (f Kn t y)) - eVib R T₀ (vibTemp R T₀ (f Kn t y))) -
          vibRemainder R T₀ (fun z ↦ trTemp R (f Kn t z)) (Teq Kn) y := by
        have hET : eTot δ R T₀ (Teq Kn y) = eTr R (trTemp R (f Kn t y)) +
            eRot δ R (rotTemp δ R (f Kn t y)) + eVib R T₀ (vibTemp R T₀ (f Kn t y)) := by
          dsimp only [Teq]; rw [eqTemp_apply, eTot_eTotInv hδ hR hT₀ hEpos]; exact hE_eq
        rw [eTot_apply, eTr_apply, eTr_apply, eRot_apply, eRot_apply] at hET
        dsimp only [vibRemainder]; rw [cvTot_apply, cvTr_apply, cvRot_apply]; linarith
      have hρ_pos := hpy.1
      have hρbal : ρ Kn y * (cvTot δ R T₀ (Teq Kn y) * (trTemp R (f Kn t y) - Teq Kn y)) =
          Kn * (Zrot * τc * transportRotMoment (f Kn) t y +
            Zvib * τc * transportVibMoment R T₀ (f Kn) t y) -
          ρ Kn y * vibRemainder R T₀ (fun z ↦ trTemp R (f Kn t z)) (Teq Kn) y := by
        rw [hbal, hrotm, hvibm]; dsimp only [ρ]; field_simp
      rw [← hρbal]; dsimp only [invCv]; field_simp [hcv_ne]
    have hMm := localMaxwellianField_transport_moments (δ := δ) (R := R) (T₀ := T₀)
      (f := f Kn) (t := t) (y := y) hδ hR hT₀ hpy.1 hTpos hdty.1 hdty.2.1 hdty.2.2
      hdxy.1 hdxy.2.1 hdxy.2.2 hrmy
    rw [equilibriumPressure_apply, show pressureTensor (f Kn t y) a b -
        ρ Kn y * R * Teq Kn y * (1 : Mat3) a b + Kn * σ Kn y a b =
      (pressureTensor (f Kn t y) a b - ρ Kn y * R * Teq Kn y * (1 : Mat3) a b) + Kn * σ Kn y a b
      by ring, hΔP, show ρ Kn y * R * (trTemp R (f Kn t y) - Teq Kn y) =
        R * (ρ Kn y * (trTemp R (f Kn t y) - Teq Kn y)) by ring, hρdT,
      show transportRotMoment (f Kn) t y = transportRotMoment (M Kn) t y + dMr Kn y by
        dsimp only [dMr]; ring,
      show transportVibMoment R T₀ (f Kn) t y = transportVibMoment R T₀ (M Kn) t y + dMv Kn y by
        dsimp only [dMv]; ring,
      show transportStressMoment (f Kn) t y a b =
        transportStressMoment (M Kn) t y a b + dMs Kn y a b by dsimp only [dMs]; ring]
    dsimp only [M, Acoeff, Bcoeff, invCv, σ, ρ, Teq] at hMm ⊢
    rw [hMm.1, hMm.2.1, hMm.2.2.1 a b, navierStokesViscousStress_apply, shearViscosity_apply,
      volumeViscosity_apply, equilibriumPressure_apply, adiabaticIndex_apply, cpTot_apply,
      cvRot_apply, show cvVib R T₀ (eqTemp δ R T₀ (f Kn t y)) =
        cvTot δ R T₀ (eqTemp δ R T₀ (f Kn t y)) - (3 / 2) * R - (δ / 2) * R by
        rw [cvTot_apply, cvTr_apply, cvRot_apply]; ring]
    dsimp only [Teq] at hcv_ne; field_simp; ring
  have hO_ρ := isBigO_rho h; have hO_cvVib := isBigO_cvVib_eq h
  have hO_invCv : (fun Kn ↦ invCv Kn x) =O[l0] oneFn :=
    isBigO_inv_of_ge (by positivity : (0 : ℝ) < (3 / 2) * R) (hbd.mono fun _ k ↦ by
      rw [cvTot_apply, cvTr_apply, cvRot_apply]
      have := cvVib_pos hR hT₀ (lt_of_lt_of_le hTMin k.2.2.2.2.1.1); nlinarith)
  have hO_dcvVib_T := isBigO_of_continuousOn_Icc (continuousOn_deriv_cvVib (R := R) hT₀ hTMin)
    (hbd.mono fun _ k ↦ k.2.2.2.2.1)
  have hdiff_cvv : ∀ᶠ Kn in l0, DifferentiableAt ℝ (fun y ↦ cvVib R T₀ (Teq Kn y)) x :=
    hbd.and h.hhydro.hdiff_x |>.mono fun _ ⟨hKb, hKd⟩ ↦
      (hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.comp x
        hKd.2.2.2.2.2.1
  have hdiff_invCv : ∀ᶠ Kn in l0, DifferentiableAt ℝ (invCv Kn) x :=
    hbd.and h.hhydro.hdiff_x |>.mono fun _ ⟨hKb, hKd⟩ ↦
      ((hasDerivAt_cvTot (δ := δ) (R := R) hT₀
        (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.comp x
        hKd.2.2.2.2.2.1).fun_inv (cvTot_pos hδ hR hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).ne'
  have hO_dcvv (c : Fin 3) :
      (fun Kn ↦ fderiv ℝ (fun y ↦ cvVib R T₀ (Teq Kn y)) x (e3 c)) =O[l0] oneFn :=
    (isBigO_mul_one hO_dcvVib_T (h.hhydro.hO_grad_macro.2.2.2.2.2 c)).congr'
      (hbd.and h.hhydro.hdiff_x |>.mono fun _ ⟨hKb, hKd⟩ ↦ (fderiv_comp_scalar_apply
        ((hasDerivAt_cvVib hT₀ (lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1)).differentiableAt.hasDerivAt)
        hKd.2.2.2.2.2.1 c).symm) EventuallyEq.rfl
  have hO_dinvCv (c : Fin 3) : (fun Kn ↦ fderiv ℝ (invCv Kn) x (e3 c)) =O[l0] oneFn :=
    ((isBigO_mul_one (isBigO_mul_one hO_invCv hO_invCv)
      (isBigO_mul_one hO_dcvVib_T (h.hhydro.hO_grad_macro.2.2.2.2.2 c))).neg_left).congr'
      (hbd.and h.hhydro.hdiff_x |>.mono fun Kn ⟨hKb, hKd⟩ ↦ by
        have hTpos := lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1
        have hd : HasDerivAt (fun T ↦ (cvTot δ R T₀ T)⁻¹) _ _ :=
          (hasDerivAt_cvTot (δ := δ) (R := R) hT₀ hTpos).inv (cvTot_pos hδ hR hT₀ hTpos).ne'
        dsimp only [invCv]; rw [fderiv_comp_scalar_apply hd hKd.2.2.2.2.2.1 c]; ring)
      EventuallyEq.rfl
  have hdiff_ρ : ∀ᶠ Kn in l0, DifferentiableAt ℝ (ρ Kn) x := h.hhydro.hdiff_x.mono fun _ d ↦ d.1
  have hdiff_B : ∀ᶠ Kn in l0, DifferentiableAt ℝ (Bcoeff Kn) x :=
    hdiff_invCv.and hdiff_ρ |>.mono fun _ ⟨h1, h2⟩ ↦ (h1.const_mul (-R)).fun_mul h2
  have hO_B : (fun Kn ↦ Bcoeff Kn x) =O[l0] oneFn :=
    ((isBigO_mul_one hO_invCv hO_ρ).const_mul_left (-R)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp [Bcoeff]; ring) EventuallyEq.rfl
  have hO_dB (c : Fin 3) : (fun Kn ↦ fderiv ℝ (Bcoeff Kn) x (e3 c)) =O[l0] oneFn :=
    isBigO_fderiv_mul c (hdiff_invCv.mono fun _ d ↦ d.const_mul (-R)) hdiff_ρ
      (hO_invCv.const_mul_left (-R)) (isBigO_fderiv_const_mul (-R) c hdiff_invCv (hO_dinvCv c))
      hO_ρ (h.hhydro.hO_grad_macro.1 c)
  have hdiff_A1 := hdiff_invCv.and (hdiff_cvv.and hdiff_ρ) |>.mono fun _ ⟨hdi, hdcv, hdρ⟩ ↦
    ((hdi.const_mul R).fun_mul hdρ).fun_mul
      ((differentiableAt_const (Zrot * τc * cvRot δ R)).fun_add (hdcv.const_mul (Zvib * τc)))
  have hdiff_A2 := hdiff_cvv.and hdiff_ρ |>.mono fun _ ⟨hdcv, hdρ⟩ ↦
    (hdρ.const_mul ((2 / 3) * Pr * τ)).fun_mul ((differentiableAt_const (cvRot δ R)).fun_add hdcv)
  have hdiff_A : ∀ᶠ Kn in l0, DifferentiableAt ℝ (Acoeff Kn) x :=
    hdiff_A1.and (hdiff_A2.and hdiff_ρ) |>.mono fun _ ⟨h1, h2, hdρ⟩ ↦
      (h1.fun_sub h2).fun_sub (hdρ.const_mul (Pr * τ * R))
  have hO_A : (fun Kn ↦ Acoeff Kn x) =O[l0] oneFn :=
    (((isBigO_mul_one (isBigO_mul_one (hO_invCv.const_mul_left R) hO_ρ)
      ((Asymptotics.isBigO_const_one ℝ (Zrot * τc * cvRot δ R) l0).add
        (hO_cvVib.const_mul_left (Zvib * τc)))).sub
      (isBigO_mul_one (hO_ρ.const_mul_left ((2 / 3) * Pr * τ))
        ((Asymptotics.isBigO_const_one ℝ (cvRot δ R) l0).add hO_cvVib))).sub
      (hO_ρ.const_mul_left (Pr * τ * R)))
  have hO_dA (c : Fin 3) : (fun Kn ↦ fderiv ℝ (Acoeff Kn) x (e3 c)) =O[l0] oneFn :=
    isBigO_fderiv_sub c (hdiff_A1.and hdiff_A2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.fun_sub h2)
      (hdiff_ρ.mono fun _ d ↦ d.const_mul (Pr * τ * R))
      (isBigO_fderiv_sub c hdiff_A1 hdiff_A2
        (isBigO_fderiv_mul c (hdiff_invCv.and hdiff_ρ |>.mono fun _ ⟨h1, h2⟩ ↦
            (h1.const_mul R).fun_mul h2)
          (hdiff_cvv.mono fun _ d ↦ (differentiableAt_const _).fun_add (d.const_mul _))
          (isBigO_mul_one (hO_invCv.const_mul_left R) hO_ρ)
          (isBigO_fderiv_mul c (hdiff_invCv.mono fun _ d ↦ d.const_mul R) hdiff_ρ
            (hO_invCv.const_mul_left R) (isBigO_fderiv_const_mul R c hdiff_invCv (hO_dinvCv c))
            hO_ρ (h.hhydro.hO_grad_macro.1 c))
          ((Asymptotics.isBigO_const_one ℝ (Zrot * τc * cvRot δ R) l0).add
            (hO_cvVib.const_mul_left (Zvib * τc)))
          (isBigO_fderiv_const_add (Zrot * τc * cvRot δ R) c
            (hdiff_cvv.mono fun _ d ↦ d.const_mul (Zvib * τc))
            (isBigO_fderiv_const_mul (Zvib * τc) c hdiff_cvv (hO_dcvv c))))
        (isBigO_fderiv_mul c (hdiff_ρ.mono fun _ d ↦ d.const_mul ((2 / 3) * Pr * τ))
          (hdiff_cvv.mono fun _ d ↦ (differentiableAt_const _).fun_add d)
          (hO_ρ.const_mul_left ((2 / 3) * Pr * τ))
          (isBigO_fderiv_const_mul ((2 / 3) * Pr * τ) c hdiff_ρ (h.hhydro.hO_grad_macro.1 c))
          ((Asymptotics.isBigO_const_one ℝ (cvRot δ R) l0).add hO_cvVib)
          (isBigO_fderiv_const_add (cvRot δ R) c hdiff_cvv (hO_dcvv c))))
      (isBigO_fderiv_const_mul (Pr * τ * R) c hdiff_ρ (h.hhydro.hO_grad_macro.1 c))
  have hdiff_dM : ∀ᶠ Kn in l0, DifferentiableAt ℝ (dMr Kn) x ∧ DifferentiableAt ℝ (dMv Kn) x ∧
      ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ dMs Kn y a b) x := by
    filter_upwards [hbd, h.hhydro.hdiff_x, h.hdiff_grad_x, h.hdiff_res_x, h.hdiff_t_nhds,
      h.hdiff_x_nhds, h.hres_mass_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds] with
      Kn hKb hKd hKg hdr hdt hdx hrm hpos hintf
    have hTpos := lt_of_lt_of_le hTMin hKb.2.2.2.2.1.1
    have hcvv : DifferentiableAt ℝ (fun y ↦ cvVib R T₀ (Teq Kn y)) x :=
      (hasDerivAt_cvVib (R := R) hT₀ hTpos).differentiableAt.comp x hKd.2.2.2.2.2.1
    have hγ : DifferentiableAt ℝ (fun y ↦ adiabaticIndex δ R T₀ (Teq Kn y)) x := by
      simp_rw [adiabaticIndex_apply, div_eq_mul_inv]
      exact ((hasDerivAt_cpTot (δ := δ) (R := R) hT₀ hTpos).differentiableAt.comp x
        hKd.2.2.2.2.2.1).fun_mul (((hasDerivAt_cvTot (δ := δ) (R := R) hT₀
        hTpos).differentiableAt.comp x hKd.2.2.2.2.2.1).fun_inv (cvTot_pos hδ hR hT₀ hTpos).ne')
    have hdiv := diff_spatialDiv_of_velGrad hKg.1
    have hMm_nhds := (hpos.and (hintf.and (hdt.and (hdx.and hrm)))).mono fun y ⟨hpy, hfy, hdty,
        hdxy, hrmy⟩ ↦
      localMaxwellianField_transport_moments (δ := δ) (R := R) (T₀ := T₀) (f := f Kn) (t := t)
        (y := y) hδ hR hT₀ hpy.1 (eqTemp_pos_of_pos hδ hR hT₀ hpy.2.1 hpy.2.2.1 hpy.2.2.2.1
          hfy.2.2.1 hfy.2.2.2.1 hfy.2.2.2.2.1) hdty.1 hdty.2.1 hdty.2.2 hdxy.1 hdxy.2.1 hdxy.2.2
        hrmy
    have hfac := (((hγ.sub_const 1).neg.fun_mul hKd.2.2.2.2.2.1).fun_mul hdiv).fun_add hdr.2
    refine ⟨hKd.2.2.2.2.2.2.2.2.2.1.fun_sub
      (Filter.EventuallyEq.differentiableAt_iff (hMm_nhds.mono fun _ m ↦ m.1) |>.mpr
        (((hKd.1.mul_const (δ / 2)).mul_const R).fun_mul hfac)),
      hKd.2.2.2.2.2.2.2.2.2.2.1.fun_sub
      (Filter.EventuallyEq.differentiableAt_iff (hMm_nhds.mono fun _ m ↦ m.2.1) |>.mpr
        ((hKd.1.fun_mul hcvv).fun_mul hfac)),
      fun a b ↦ (hKd.2.2.2.2.2.2.2.2.2.2.2.1 a b).fun_sub
        (Filter.EventuallyEq.differentiableAt_iff (hMm_nhds.mono fun _ m ↦ m.2.2.1 a b) |>.mpr
          ((((hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1).fun_mul
            (((hKg.1 a b).fun_add (hKg.1 b a)).fun_sub
              (((hγ.sub_const 1).fun_mul hdiv).mul_const _))).fun_add
            (((hKd.1.mul_const R).fun_mul hdr.2).mul_const _)))⟩
  have hdiff_t1 := hdiff_invCv.and hdiff_dM |>.mono fun _ ⟨hdi, hdM⟩ ↦
    (hdi.const_mul R).fun_mul
      ((hdM.1.const_mul (Zrot * τc)).fun_add (hdM.2.1.const_mul (Zvib * τc)))
  have hdiff_t2 := hdiff_dM.mono fun _ hdM ↦ (hdM.1.fun_add hdM.2.1).const_mul ((2 / 3) * Pr * τ)
  have hdiff_in := hdiff_t1.and (hdiff_t2.and (hdiff_A.and h.hdiff_res_x)) |>.mono
    fun _ ⟨h1, h2, hdA, hdr⟩ ↦ (h1.fun_sub h2).fun_add (hdA.fun_mul hdr.2)
  have hdiff_diag := hdiff_in.and (hdiff_B.and hdiff_Rv) |>.mono
    fun Kn ⟨h1, h2, h3⟩ ↦ (h1.const_mul Kn).fun_add (h2.fun_mul h3)
  have hO_diag_val := (isBigO_kn_mul_id (((isBigO_mul_one (hO_invCv.const_mul_left R)
      ((h.hO_rem_transport.1.const_mul_left (Zrot * τc)).add
        (h.hO_rem_transport.2.1.const_mul_left (Zvib * τc)))).sub
      ((h.hO_rem_transport.1.add h.hO_rem_transport.2.1).const_mul_left ((2 / 3) * Pr * τ))).add
      (isBigO_mul_one hO_A hO_rT))).add (isBigO_mul_one hO_B hO_Rv)
  have hO_diag_fd (c : Fin 3) :=
    isBigO_fderiv_add c (hdiff_in.mono fun Kn d ↦ d.const_mul Kn)
      (hdiff_B.and hdiff_Rv |>.mono fun _ ⟨h1, h2⟩ ↦ h1.fun_mul h2)
      (isBigO_fderiv_kn_mul c hdiff_in (isBigO_fderiv_add c
        (hdiff_t1.and hdiff_t2 |>.mono fun _ ⟨h1, h2⟩ ↦ h1.fun_sub h2)
        (hdiff_A.and h.hdiff_res_x |>.mono fun _ ⟨h1, h2⟩ ↦ h1.fun_mul h2.2)
        (isBigO_fderiv_sub c hdiff_t1 hdiff_t2
          (isBigO_fderiv_mul c (hdiff_invCv.mono fun _ d ↦ d.const_mul R)
            (hdiff_dM.mono fun _ d ↦ (d.1.const_mul _).fun_add (d.2.1.const_mul _))
            (hO_invCv.const_mul_left R) (isBigO_fderiv_const_mul R c hdiff_invCv (hO_dinvCv c))
            ((h.hO_rem_transport.1.const_mul_left (Zrot * τc)).add
              (h.hO_rem_transport.2.1.const_mul_left (Zvib * τc)))
            (isBigO_fderiv_add c (hdiff_dM.mono fun _ d ↦ d.1.const_mul (Zrot * τc))
              (hdiff_dM.mono fun _ d ↦ d.2.1.const_mul (Zvib * τc))
              (isBigO_fderiv_const_mul (Zrot * τc) c (hdiff_dM.mono fun _ d ↦ d.1)
                (h.hO_drem_transport.1 c))
              (isBigO_fderiv_const_mul (Zvib * τc) c (hdiff_dM.mono fun _ d ↦ d.2.1)
                (h.hO_drem_transport.2.1 c))))
          (isBigO_fderiv_const_mul ((2 / 3) * Pr * τ) c
            (hdiff_dM.mono fun _ d ↦ d.1.fun_add d.2.1)
            (isBigO_fderiv_add c (hdiff_dM.mono fun _ d ↦ d.1) (hdiff_dM.mono fun _ d ↦ d.2.1)
              (h.hO_drem_transport.1 c) (h.hO_drem_transport.2.1 c))))
        (isBigO_fderiv_mul c hdiff_A (h.hdiff_res_x.mono fun _ d ↦ d.2)
          hO_A (hO_dA c) hO_rT (h.hO_dres_x.2 c))))
      (isBigO_fderiv_mul c hdiff_B hdiff_Rv hO_B (hO_dB c) hO_Rv (hO_dRv c))
  refine ⟨hdiff_σ, fun a b ↦ ((hO_diag_val.const_mul_left ((1 : Mat3) a b)).sub
      (isBigO_kn_mul_id ((h.hO_rem_transport.2.2.1 a b).const_mul_left (Pr * τ)))).congr'
      (hloc_P.mono fun _ hK ↦ (hK.self_of_nhds a b).symm) EventuallyEq.rfl, fun a b c ↦ ?_⟩
  refine (isBigO_fderiv_sub c (hdiff_diag.mono fun _ d ↦ d.const_mul ((1 : Mat3) a b))
    (hdiff_dM.mono fun Kn d ↦ ((d.2.2 a b).const_mul (Pr * τ)).const_mul Kn)
    (isBigO_fderiv_const_mul ((1 : Mat3) a b) c hdiff_diag (hO_diag_fd c))
    (isBigO_fderiv_kn_mul c (hdiff_dM.mono fun _ d ↦ (d.2.2 a b).const_mul (Pr * τ))
      (isBigO_fderiv_const_mul (Pr * τ) c (hdiff_dM.mono fun _ d ↦ d.2.2 a b)
        (h.hO_drem_transport.2.2.1 a b c)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [hloc_P] with Kn hK
  rw [Filter.EventuallyEq.fderiv_eq (hK.mono fun y hy ↦ hy a b)]

/-- Chapman–Enskog first-order pressure tensor closure `P = p I - Kn σ + O(Kn^2)` with
`μ = τ p Pr` and `ζ = p R (τ_{rot} c_v^{rot}/c_v^2 + τ_{vib} c_v^{vib}/c_v^2)` derived directly
from `nonDimEsbgkEquation` (Prop. `prop:CNS`, lines 1356–1373). -/
theorem navierStokes_stress_closure {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (fun Kn ↦ pressureTensor (f Kn t x) -
      (equilibriumPressure R (massDensity (f Kn t x)) (eqTemp δ R T₀ (f Kn t x)) •
          (1 : Matrix (Fin 3) (Fin 3) ℝ) -
        Kn • navierStokesViscousStress
          (shearViscosity τ (equilibriumPressure R (massDensity (f Kn t x))
            (eqTemp δ R T₀ (f Kn t x))) Pr)
          (volumeViscosity δ R T₀ (equilibriumPressure R (massDensity (f Kn t x))
            (eqTemp δ R T₀ (f Kn t x))) (Zrot * τc) (Zvib * τc) (eqTemp δ R T₀ (f Kn t x)))
          (fun y ↦ bulkVelocity (f Kn t y)) x)) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2) :=
  isBigO_mat3_of_entry fun a b ↦
    ((stress_closure_value_and_fderiv h).2.1 a b).congr' (Eventually.of_forall fun _ ↦ by
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring) EventuallyEq.rfl

/-- Compressible Navier–Stokes asymptotics up to `O(Kn^2)` derived directly from the
non-dimensional ES-BGK kinetic equation (Prop. `prop:CNS`, lines 1344–1367). -/
theorem navierStokes_asymptotics {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsNavierStokesEsbgkFamily δ R T₀ Pr τ Zrot Zvib τc f t x) :
    (∀ᶠ Kn in 𝓝[≠] (0 : ℝ), deriv (fun s ↦ massDensity (f Kn s x)) t +
      spatialDiv (fun y ↦ massDensity (f Kn t y) • bulkVelocity (f Kn t y)) x = 0) ∧
    ((fun Kn ↦ WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) +
      matrixDiv (fun y ↦ massDensity (f Kn t y) •
        outerProduct (bulkVelocity (f Kn t y)) (bulkVelocity (f Kn t y))) x +
      spatialGrad (fun y ↦
        equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y))) x -
      Kn • matrixDiv (fun y ↦ navierStokesViscousStress
        (shearViscosity τ (equilibriumPressure R (massDensity (f Kn t y))
          (eqTemp δ R T₀ (f Kn t y))) Pr)
        (volumeViscosity δ R T₀ (equilibriumPressure R (massDensity (f Kn t y))
          (eqTemp δ R T₀ (f Kn t y))) (Zrot * τc) (Zvib * τc) (eqTemp δ R T₀ (f Kn t y)))
        (fun z ↦ bulkVelocity (f Kn t z)) y) x) =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)) ∧
    ((fun Kn ↦ deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t +
      spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) +
        equilibriumPressure R (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y))) •
        bulkVelocity (f Kn t y)) x +
      Kn * spatialDiv (fun y ↦ navierStokesHeatFlux
        (thermalConductivity δ R T₀ (shearViscosity τ (equilibriumPressure R
          (massDensity (f Kn t y)) (eqTemp δ R T₀ (f Kn t y))) Pr) Pr (eqTemp δ R T₀ (f Kn t y)))
        (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y) x -
      Kn * spatialDiv (fun y ↦ matrixMulVec (navierStokesViscousStress
        (shearViscosity τ (equilibriumPressure R (massDensity (f Kn t y))
          (eqTemp δ R T₀ (f Kn t y))) Pr)
        (volumeViscosity δ R T₀ (equilibriumPressure R (massDensity (f Kn t y))
          (eqTemp δ R T₀ (f Kn t y))) (Zrot * τc) (Zvib * τc) (eqTemp δ R T₀ (f Kn t y)))
        (fun z ↦ bulkVelocity (f Kn t z)) y) (bulkVelocity (f Kn t y))) x)
      =O[𝓝[≠] (0 : ℝ)] (fun Kn ↦ Kn ^ 2)) := by
  rcases h.hhydro.hpos_params with ⟨hδ, hR, hT₀, hPr, _, _, _, _⟩
  obtain ⟨_, _, _, _, UMax, _, _, _, _, _, hbd⟩ := h.hhydro.hbounds
  have hKn_ne : ∀ᶠ Kn in l0, Kn ≠ 0 := self_mem_nhdsWithin
  obtain ⟨hdiff_σ, hO_Eσ, hO_dEσ⟩ := stress_closure_value_and_fderiv h
  obtain ⟨hdiff_qNS, _, hO_dEq⟩ := heatFlux_closure_value_and_fderiv h
  let ρ : ℝ → Vec3 → ℝ := fun Kn y ↦ massDensity (f Kn t y)
  let u : ℝ → Vec3 → Vec3 := fun Kn y ↦ bulkVelocity (f Kn t y)
  let p : ℝ → Vec3 → ℝ := fun Kn y ↦ equilibriumPressure R (ρ Kn y) (eqTemp δ R T₀ (f Kn t y))
  let σ : ℝ → Vec3 → Mat3 := fun Kn y ↦ navierStokesViscousStress
    (shearViscosity τ (p Kn y) Pr)
    (volumeViscosity δ R T₀ (p Kn y) (Zrot * τc) (Zvib * τc) (eqTemp δ R T₀ (f Kn t y))) (u Kn) y
  let qNS : ℝ → Vec3 → Vec3 := fun Kn y ↦ navierStokesHeatFlux
    (thermalConductivity δ R T₀ (shearViscosity τ (p Kn y) Pr) Pr (eqTemp δ R T₀ (f Kn t y)))
    (fun z ↦ eqTemp δ R T₀ (f Kn t z)) y
  let Eσ : ℝ → Vec3 → Mat3 := fun Kn y ↦
    pressureTensor (f Kn t y) - p Kn y • (1 : Mat3) + Kn • σ Kn y
  let Eq : ℝ → Vec3 → Vec3 := fun Kn y ↦ heatFlux R T₀ (f Kn t y) - Kn • qNS Kn y
  have hcons : ∀ᶠ Kn in l0,
      (deriv (fun s ↦ massDensity (f Kn s x)) t + spatialDiv (fun y ↦ ρ Kn y • u Kn y) x = 0) ∧
      (WithLp.toLp 2 (fun a ↦ deriv (fun s ↦ momentumDensity (f Kn s x) a) t) +
        matrixDiv (fun y ↦ ρ Kn y • outerProduct (u Kn y) (u Kn y)) x + spatialGrad (p Kn) x -
        Kn • matrixDiv (σ Kn) x = -matrixDiv (Eσ Kn) x) ∧
      (deriv (fun s ↦ totalEnergyDensity R T₀ (f Kn s x)) t +
        spatialDiv (fun y ↦ (totalEnergyDensity R T₀ (f Kn t y) + p Kn y) • u Kn y) x +
        Kn * spatialDiv (qNS Kn) x -
        Kn * spatialDiv (fun y ↦ matrixMulVec (σ Kn y) (u Kn y)) x =
        -spatialDiv (fun y ↦ matrixMulVec (Eσ Kn y) (u Kn y) + Eq Kn y) x) := by
    filter_upwards [hKn_ne, h.hhydro.hkin_nhds, h.hhydro.hpos_nhds, h.hhydro.hint_f_nhds,
      h.hhydro.hdiff_x, h.hhydro.hcomm_x, hdiff_σ, hdiff_qNS] with
      Kn hKn hkin hpos hintf hKd hKc hdσ hdq
    have hpx := hpos.self_of_nhds; have hfx := hintf.self_of_nhds
    have hcl := nonDimEsbgk_conservation_laws hδ hR hT₀ hPr.ne' hKn hkin.self_of_nhds
      hpx.2.2.2.1 hpx.2.2.2.2.1 hpx.2.2.2.2.2.1 hpx.2.2.2.2.2.2 hfx.2.2.1 hfx.2.2.2.1 hfx.2.2.2.2.1
      (hpos.and hintf |>.mono fun _ ⟨hpy, hfy⟩ ↦
        ⟨hpy.1.ne', hfy.1, hfy.2.1, hfy.2.2.2.2.2.2.1, hfy.2.2.2.2.2.1, hfy.2.2.2.2.2.2.2⟩)
      hKd.1 hKd.2.1 hKd.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.2.2.1 hKc
    have hdiff_p : DifferentiableAt ℝ (p Kn) x := by
      simp_rw [p, equilibriumPressure_apply]; exact (hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1
    obtain ⟨hmom, hen⟩ := perturbed_conservation_asymptotics
      (P₀ := fun y ↦ -(Kn • σ Kn y)) (q₀ := fun y ↦ Kn • qNS Kn y)
      hdiff_p hKd.2.1 hKd.2.2.2.2.2.2.2.1 hKd.2.2.2.2.2.2.1
      (fun a b ↦ ((hdσ a b).const_mul Kn).neg) hKd.2.2.2.2.2.2.2.2.1
      (fun b ↦ (hdq b).const_mul Kn) hcl.2.1 hcl.2.2
    simp_rw [sub_neg_eq_add] at hmom hen
    rw [show matrixDiv (fun y ↦ -(Kn • σ Kn y)) x = -(Kn • matrixDiv (σ Kn) x) by
      rw [show (fun y ↦ -(Kn • σ Kn y)) = fun y ↦ (-Kn) • σ Kn y by ext y; simp,
        matrixDiv_smul (-Kn) hdσ, neg_smul], ← sub_eq_add_neg] at hmom
    rw [show spatialDiv (fun y ↦ matrixMulVec (-(Kn • σ Kn y)) (u Kn y)) x =
        -(Kn * spatialDiv (fun y ↦ matrixMulVec (σ Kn y) (u Kn y)) x) by
      rw [show (fun y ↦ matrixMulVec (-(Kn • σ Kn y)) (u Kn y)) =
            fun y ↦ (-Kn) • matrixMulVec (σ Kn y) (u Kn y) by
          ext y a; simp only [PiLp.smul_apply, matrixMulVec_apply, Matrix.neg_apply,
            Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]; ring,
        spatialDiv_smul (-Kn) (diff_matVec hdσ hKd.2.1)]; ring, spatialDiv_smul Kn hdq] at hen
    exact ⟨hcl.1, hmom, by linarith⟩
  have hdiff_Eσ : ∀ᶠ Kn in l0, ∀ a b : Fin 3, DifferentiableAt ℝ (fun y ↦ Eσ Kn y a b) x := by
    filter_upwards [h.hhydro.hdiff_x, hdiff_σ] with Kn hKd hdσ a b
    simp only [Eσ, p, ρ, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      equilibriumPressure_apply]
    exact ((hKd.2.2.2.2.2.2.1 a b).fun_sub
      (((hKd.1.mul_const R).fun_mul hKd.2.2.2.2.2.1).mul_const _)).fun_add ((hdσ a b).const_mul Kn)
  have hO_u (b : Fin 3) : (fun Kn ↦ u Kn x b) =O[l0] oneFn := Asymptotics.IsBigO.of_bound UMax <|
    hbd.mono fun _ k ↦ by
      rw [norm_one, mul_one]; exact le_trans (PiLp.norm_apply_le _ b) k.2.2.2.2.2
  have hrow (a : Fin 3) : (fun Kn ↦ fderiv ℝ (fun y ↦ (matrixMulVec (Eσ Kn y) (u Kn y) +
      Eq Kn y) a) x (e3 a)) =O[l0] sqFn := by
    have hterm (b : Fin 3) := isBigO_fderiv_mul a (h.hhydro.hdiff_x.mono fun _ d ↦
        diff_coord d.2.1 b) (hdiff_Eσ.mono fun _ d ↦ d a b) (hO_u b)
      (h.hhydro.hO_grad_macro.2.1 b a) ((hO_Eσ a b).congr' (Eventually.of_forall fun _ ↦ by
        simp only [Eσ, p, σ, ρ, u, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]) EventuallyEq.rfl) ((hO_dEσ a b a).congr' (Eventually.of_forall fun _ ↦ by
        simp only [Eσ, p, σ, ρ, u, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul]) EventuallyEq.rfl)
    have hdm (b : Fin 3) := h.hhydro.hdiff_x.and hdiff_Eσ |>.mono fun _ ⟨hKd, hdE⟩ ↦
      (diff_coord hKd.2.1 b).fun_mul (hdE a b)
    exact (isBigO_fderiv_add a
      ((hdm 0).and ((hdm 1).and (hdm 2)) |>.mono fun _ ⟨h0, h1, h2⟩ ↦ (h0.fun_add h1).fun_add h2)
      (h.hhydro.hdiff_x.and hdiff_qNS |>.mono fun Kn ⟨hKd, hdq⟩ ↦
        (hKd.2.2.2.2.2.2.2.2.1 a).fun_sub ((hdq a).const_mul Kn))
      (isBigO_fderiv_add a ((hdm 0).and (hdm 1) |>.mono fun _ ⟨h0, h1⟩ ↦ h0.fun_add h1) (hdm 2)
        (isBigO_fderiv_add a (hdm 0) (hdm 1) (hterm 0) (hterm 1)) (hterm 2)) (hO_dEq a a)).congr'
      (Eventually.of_forall fun _ ↦ by
        dsimp only; congr 2; ext y
        simp only [PiLp.add_apply, matrixMulVec_apply, Fin.sum_univ_three, Eq, qNS, p, ρ, u,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring) EventuallyEq.rfl
  exact ⟨hcons.mono fun _ hc ↦ hc.1,
    (isBigO_vec3_of_coord fun a ↦ (((hO_dEσ a 0 0).add (hO_dEσ a 1 1)).add (hO_dEσ a 2 2)).congr'
      (Eventually.of_forall fun _ ↦ by
        simp only [matrixDiv_apply, Eσ, p, σ, ρ, u, Fin.sum_univ_three, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]) EventuallyEq.rfl).neg_left.congr'
      (hcons.mono fun _ hc ↦ hc.2.1.symm) EventuallyEq.rfl,
    ((((hrow 0).add (hrow 1)).add (hrow 2)).congr' (Eventually.of_forall fun _ ↦ by
      simp only [spatialDiv_apply, Fin.sum_univ_three]) EventuallyEq.rfl).neg_left.congr'
      (hcons.mono fun _ hc ↦ hc.2.2.symm) EventuallyEq.rfl⟩

end Papers.arxiv_2202_10906
