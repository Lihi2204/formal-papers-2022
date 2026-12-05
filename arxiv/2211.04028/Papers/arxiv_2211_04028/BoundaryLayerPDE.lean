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

public import Papers.arxiv_2211_04028.Thermophysical
public import Papers.arxiv_2211_04028.QualitativeODE
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 2D Boundary-Layer PDEs, Rosseland Linearization, and Similarity Reduction

Formalizes the 2D MHD Darcy--Forchheimer nanofluid boundary-layer equations over an exponentially
stretching sheet with Rosseland radiation and velocity/thermal slip, the exact similarity reduction
to the reduced ODE BVP, skin-friction and Nusselt-number formulas, and an SWCNT--kerosene witness.

## Main declarations

* Rosseland linearization (Eqs. (3)--(4)): `rosselandQuartic`, `rosselandLinearized`,
  `rosselandTaylorRemainder_eq`, `rosselandFluxCoeff`, `hasDerivAt_rosselandLinearized_flux`.
* Physical configuration & dimensionless map (Eqs. (6), (9)--(10)): `BoundaryLayerConfig`,
  `IsPositiveBoundaryConfig`, `stretchingVelocity`, `magneticField`, `wallSuction`,
  `velocitySlipFactor`, `thermalSlipFactor`, `wallTemperature`, `localPorosityParam`,
  `localPorosityParam_expPermeability`, `effectiveODEParams`, `paperForchheimer`, `paperMagnetic`,
  `paperRadiationCoeff`, `paperReynolds`.
* Similarity variables & 2D PDE predicate (Eqs. (1)--(2), (4), (6)--(8)): `etaScale`,
  `similarityEta`, `streamFunction`, `similarityU`, `similarityV`, `similarityTemp`, `pdX`, `pdY`,
  `pdYY`, `momentumPDEResidual`, `energyPDEResidual`, `IsBoundaryLayerPDESol`.
* PDE--ODE bridge & engineering quantities (Eqs. (8), (11)--(13)): `hasDerivAt_streamFunction_y`,
  `hasDerivAt_streamFunction_x`, `continuity_eq_of_similarity`, `momentum_pde_eq_scaled_ode`,
  `energy_pde_eq_scaled_ode`, `similarity_reduction_iff`, `wallShearStress`, `wallHeatFlux`,
  `skinFrictionCoeff`, `localNusseltNumber`, `reynoldsSheet`, `reynoldsLocalX`,
  `sqrt_reynolds_skinFriction_eq`, `inv_sqrt_reynolds_nusselt_eq`.
* Physical witness: `swcntKeroseneConfig`, `swcntKeroseneConfig_isPositive`,
  `swcntKerosenePDE_sol`.

## Source correspondence

* Source: `Second_Paper.tex` (`arXiv:2211.04028`), Section 2, Eqs.--,--.

## Formalization Notes

* Section 2 writes `F = c_b / (\sqrt{K_1} L)` while Section 2.2 prints `Fr = c_b / (2 \sqrt{K_1})`
  instead of `2 L F`, prints `M` with `\rho_f` instead of `\rho_{nf}`, prints `(4/3) R` with
  `R = 4 \sigma^* T_\infty^3 / (K_{nf} K^*)` instead of
  `16 \sigma^* T_\infty^3 / (3 K^* \nu_f (\rho C_p)_{nf})`, and omits `2 L` or `x` in `Re_x`.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace Papers.arxiv_2211_04028

/-! ### 1. Rosseland Thermal Radiation Linearization -/

/-- Exact fourth-power temperature factor `T ^ 4` in the Rosseland radiative heat flux. -/
def rosselandQuartic (T : ℝ) : ℝ := T ^ 4
/-- Definitional unfolding of `rosselandQuartic`. -/
theorem rosselandQuartic_def (T : ℝ) : rosselandQuartic T = T ^ 4 := rfl

/-- Linearization of `T ^ 4` about `TInf`, given by `4 * TInf ^ 3 * T - 3 * TInf ^ 4`. -/
def rosselandLinearized (TInf T : ℝ) : ℝ := 4 * TInf ^ 3 * T - 3 * TInf ^ 4
/-- Definitional unfolding of `rosselandLinearized`. -/
theorem rosselandLinearized_def (TInf T : ℝ) :
    rosselandLinearized TInf T = 4 * TInf ^ 3 * T - 3 * TInf ^ 4 := rfl

/-- Exact algebraic Taylor remainder for the linearization of `T ^ 4` about `TInf`. -/
theorem rosselandTaylorRemainder_eq (TInf T : ℝ) :
    T ^ 4 - rosselandLinearized TInf T =
      (T - TInf) ^ 2 * (T ^ 2 + 2 * TInf * T + 3 * TInf ^ 2) := by
  rw [rosselandLinearized_def]; ring

/-- Effective radiative conductivity coefficient `16 * σStar * TInf ^ 3 / (3 * kStar)`. -/
def rosselandFluxCoeff (σStar kStar TInf : ℝ) : ℝ := 16 * σStar * TInf ^ 3 / (3 * kStar)
/-- Definitional unfolding of `rosselandFluxCoeff`. -/
theorem rosselandFluxCoeff_def (σStar kStar TInf : ℝ) :
    rosselandFluxCoeff σStar kStar TInf = 16 * σStar * TInf ^ 3 / (3 * kStar) := rfl

/-- Derivative of the linearized Rosseland radiative heat flux with respect to `y`. -/
theorem hasDerivAt_rosselandLinearized_flux (σStar kStar TInf : ℝ)
    {T : ℝ → ℝ} {T' y : ℝ} (hT : HasDerivAt T T' y) :
    HasDerivAt (fun t ↦ -4 * σStar / (3 * kStar) * rosselandLinearized TInf (T t))
      (-rosselandFluxCoeff σStar kStar TInf * T') y := by
  have hlin : HasDerivAt (fun t ↦ rosselandLinearized TInf (T t)) (4 * TInf ^ 3 * T') y := by
    simp only [rosselandLinearized_def]
    simpa using ((hT.const_mul (4 * TInf ^ 3)).sub_const (3 * TInf ^ 4))
  refine (hlin.const_mul (-4 * σStar / (3 * kStar))).congr_deriv ?_
  rw [rosselandFluxCoeff_def]; ring

/-! ### 2. Physical Boundary-Layer Configuration and Dimensionless Mapping -/

/-- Physical parameters defining the 2D nanofluid boundary-layer flow over an exponentially
stretching porous surface with radiation and slip boundary conditions. -/
@[ext]
structure BoundaryLayerConfig where
  /-- Base fluid thermophysical specification. -/
  base : BaseFluidSpec
  /-- Suspended nanoparticle thermophysical specification. -/
  cnt : NanoparticleSpec
  /-- Nanoparticle solid volume fraction `φ`. -/
  φ : ℝ
  /-- Reference stretching length scale `L`. -/
  L : ℝ
  /-- Reference stretching velocity `U_0`. -/
  U0 : ℝ
  /-- Reference magnetic field strength `B_0`. -/
  B0 : ℝ
  /-- Electrical conductivity `σ`. -/
  σ : ℝ
  /-- Streamwise porous-medium permeability `K_1(x)`. -/
  K1 : ℝ → ℝ
  /-- Porous drag coefficient `c_b`. -/
  cb : ℝ
  /-- Non-uniform Forchheimer inertia coefficient `F`. -/
  F : ℝ
  /-- Stefan--Boltzmann constant `σ^*`. -/
  σStar : ℝ
  /-- Mean Rosseland absorption coefficient `k^*`. -/
  kStar : ℝ
  /-- Ambient free-stream temperature `T_∞`. -/
  TInf : ℝ
  /-- Reference wall excess temperature `T_0`. -/
  T0 : ℝ
  /-- Reference wall suction/injection velocity `V_0`. -/
  V0 : ℝ
  /-- Reference velocity slip factor `N_1`. -/
  N1 : ℝ
  /-- Reference thermal slip factor `D_1`. -/
  D1 : ℝ

/-- Positivity and non-degeneracy assumptions on a physical boundary-layer configuration. -/
def IsPositiveBoundaryConfig (cfg : BoundaryLayerConfig) : Prop :=
  IsPositiveFluid cfg.base ∧ IsPositiveNanoparticle cfg.cnt ∧ cfg.φ ∈ Set.Ico 0 1 ∧
  0 < cfg.L ∧ 0 < cfg.U0 ∧ 0 < cfg.kStar ∧ 0 < cfg.σStar ∧ 0 < cfg.TInf ∧
  cfg.T0 ≠ 0 ∧ ∀ x, 0 < cfg.K1 x

/-- Definitional characterization of `IsPositiveBoundaryConfig`. -/
theorem isPositiveBoundaryConfig_def (cfg : BoundaryLayerConfig) :
    IsPositiveBoundaryConfig cfg ↔ IsPositiveFluid cfg.base ∧ IsPositiveNanoparticle cfg.cnt ∧
      cfg.φ ∈ Set.Ico 0 1 ∧ 0 < cfg.L ∧ 0 < cfg.U0 ∧ 0 < cfg.kStar ∧ 0 < cfg.σStar ∧
      0 < cfg.TInf ∧ cfg.T0 ≠ 0 ∧ ∀ x, 0 < cfg.K1 x := Iff.rfl

/-- Componentwise characterization of `IsPositiveBoundaryConfig`. -/
theorem isPositiveBoundaryConfig_iff (cfg : BoundaryLayerConfig) :
    IsPositiveBoundaryConfig cfg ↔ IsPositiveFluid cfg.base ∧ IsPositiveNanoparticle cfg.cnt ∧
      cfg.φ ∈ Set.Ico 0 1 ∧ 0 < cfg.L ∧ 0 < cfg.U0 ∧ 0 < cfg.kStar ∧ 0 < cfg.σStar ∧
      0 < cfg.TInf ∧ cfg.T0 ≠ 0 ∧ ∀ x, 0 < cfg.K1 x := Iff.rfl

namespace IsPositiveBoundaryConfig

/-- Base fluid positivity extracted from `IsPositiveBoundaryConfig`. -/
theorem base_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    IsPositiveFluid cfg.base := h.1
/-- Nanoparticle positivity extracted from `IsPositiveBoundaryConfig`. -/
theorem cnt_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    IsPositiveNanoparticle cfg.cnt := h.2.1
/-- Volume fraction membership in `[0, 1)`. -/
theorem φ_mem {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    cfg.φ ∈ Set.Ico 0 1 := h.2.2.1
/-- Positivity of reference length `L`. -/
theorem L_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) : 0 < cfg.L :=
  h.2.2.2.1
/-- Positivity of reference velocity `U_0`. -/
theorem U0_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) : 0 < cfg.U0 :=
  h.2.2.2.2.1
/-- Positivity of absorption coefficient `k^*`. -/
theorem kStar_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) : 0 < cfg.kStar :=
  h.2.2.2.2.2.1
/-- Nonvanishing of reference excess temperature `T_0`. -/
theorem T0_ne {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) : cfg.T0 ≠ 0 :=
  h.2.2.2.2.2.2.2.2.1
/-- Pointwise positivity of porous permeability `K_1(x)`. -/
theorem K1_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) (x : ℝ) :
    0 < cfg.K1 x := h.2.2.2.2.2.2.2.2.2 x
/-- Positivity of base-fluid kinematic viscosity `ν_f`. -/
theorem nuF_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    0 < baseKinematicViscosity cfg.base := baseKinematicViscosity_pos h.base_pos
/-- Positivity of nanofluid effective density `ρ_{nf}`. -/
theorem rhoNF_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    0 < nanoDensity cfg.base cfg.cnt cfg.φ := nanoDensity_pos h.base_pos h.cnt_pos h.φ_mem
/-- Positivity of nanofluid volumetric heat capacity `(ρ C_p)_{nf}`. -/
theorem heatCapNF_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    0 < nanoHeatCapacity cfg.base cfg.cnt cfg.φ := nanoHeatCapacity_pos h.base_pos h.cnt_pos h.φ_mem
/-- Positivity of viscosity-density ratio `A_1`. -/
theorem A1_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    0 < viscDensityRatioA1 cfg.base cfg.cnt cfg.φ :=
  viscDensityRatioA1_pos h.base_pos h.cnt_pos h.φ_mem

end IsPositiveBoundaryConfig

/-- Exponentially stretching sheet velocity `U_w(x) = U_0 e^{x / L}`. -/
def stretchingVelocity (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ := cfg.U0 * Real.exp (x / cfg.L)
/-- Definitional unfolding of `stretchingVelocity`. -/
theorem stretchingVelocity_def (cfg : BoundaryLayerConfig) :
    stretchingVelocity cfg = fun x ↦ cfg.U0 * Real.exp (x / cfg.L) := rfl
/-- Pointwise evaluation of `stretchingVelocity`. -/
@[simp, grind =] theorem stretchingVelocity_apply (cfg : BoundaryLayerConfig) (x : ℝ) :
    stretchingVelocity cfg x = cfg.U0 * Real.exp (x / cfg.L) := rfl

/-- Positivity of `stretchingVelocity` for a positive configuration. -/
theorem stretchingVelocity_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg)
    (x : ℝ) : 0 < stretchingVelocity cfg x := by
  rw [stretchingVelocity_apply]; exact mul_pos h.U0_pos (Real.exp_pos _)

/-- Spatially varying transverse magnetic field `B(x) = B_0 e^{x / (2 L)}`. -/
def magneticField (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ := cfg.B0 * Real.exp (x / (2 * cfg.L))
/-- Definitional unfolding of `magneticField`. -/
theorem magneticField_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    magneticField cfg x = cfg.B0 * Real.exp (x / (2 * cfg.L)) := rfl

/-- Exponentially varying wall suction/injection profile `V(x) = V_0 e^{x / (2 L)}`. -/
def wallSuction (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ := cfg.V0 * Real.exp (x / (2 * cfg.L))
/-- Definitional unfolding of `wallSuction`. -/
theorem wallSuction_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    wallSuction cfg x = cfg.V0 * Real.exp (x / (2 * cfg.L)) := rfl

/-- Spatially varying velocity slip factor `N(x) = N_1 e^{-x / (2 L)}`. -/
def velocitySlipFactor (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  cfg.N1 * Real.exp (-x / (2 * cfg.L))
/-- Definitional unfolding of `velocitySlipFactor`. -/
theorem velocitySlipFactor_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    velocitySlipFactor cfg x = cfg.N1 * Real.exp (-x / (2 * cfg.L)) := rfl

/-- Spatially varying thermal slip factor `D(x) = D_1 e^{-x / (2 L)}`. -/
def thermalSlipFactor (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  cfg.D1 * Real.exp (-x / (2 * cfg.L))
/-- Definitional unfolding of `thermalSlipFactor`. -/
theorem thermalSlipFactor_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    thermalSlipFactor cfg x = cfg.D1 * Real.exp (-x / (2 * cfg.L)) := rfl

/-- Exponentially varying wall temperature `T_w(x) = T_∞ + T_0 e^{x / (2 L)}`. -/
def wallTemperature (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  cfg.TInf + cfg.T0 * Real.exp (x / (2 * cfg.L))
/-- Definitional unfolding of `wallTemperature`. -/
theorem wallTemperature_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    wallTemperature cfg x = cfg.TInf + cfg.T0 * Real.exp (x / (2 * cfg.L)) := rfl

/-- Local porous-medium parameter `K(x) = 2 ν_{nf} L / (K_1(x) U_w(x))`. -/
def localPorosityParam (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  2 * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * cfg.L /
    (cfg.K1 x * stretchingVelocity cfg x)
/-- Definitional unfolding of `localPorosityParam`. -/
theorem localPorosityParam_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    localPorosityParam cfg x = 2 * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * cfg.L /
      (cfg.K1 x * stretchingVelocity cfg x) := rfl

/-- When `K_1(x) = K_{1,0} e^{-x / L}`, the local porosity parameter is constant in `x`. -/
theorem localPorosityParam_expPermeability {cfg : BoundaryLayerConfig} {K10 : ℝ}
    (_hK10 : K10 ≠ 0) (hK1 : ∀ x, cfg.K1 x = K10 * Real.exp (-x / cfg.L)) (x : ℝ) :
    localPorosityParam cfg x =
      2 * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * cfg.L / (K10 * cfg.U0) := by
  rw [localPorosityParam_def, hK1 x, stretchingVelocity_apply]
  have hexp : Real.exp (-x / cfg.L) * Real.exp (x / cfg.L) = 1 := by
    rw [← Real.exp_add, show -x / cfg.L + x / cfg.L = 0 by ring, Real.exp_zero]
  rw [show (K10 * Real.exp (-x / cfg.L)) * (cfg.U0 * Real.exp (x / cfg.L)) =
    (K10 * cfg.U0) * (Real.exp (-x / cfg.L) * Real.exp (x / cfg.L)) by ring, hexp, mul_one]

/-- Exact PDE-consistent dimensionless `ODEParams` determined by a physical configuration and
local porosity parameter `Kval`. -/
def effectiveODEParams (cfg : BoundaryLayerConfig) (Kval : ℝ) : ODEParams where
  A1 := viscDensityRatioA1 cfg.base cfg.cnt cfg.φ
  K := Kval
  Fr := 2 * cfg.L * cfg.F
  M := 2 * cfg.σ * cfg.B0 ^ 2 * cfg.L / (nanoDensity cfg.base cfg.cnt cfg.φ * cfg.U0)
  Cθ := energyDiffusivityCoeff cfg.base cfg.cnt (basePrandtl cfg.base) cfg.φ +
    rosselandFluxCoeff cfg.σStar cfg.kStar cfg.TInf /
      (baseKinematicViscosity cfg.base * nanoHeatCapacity cfg.base cfg.cnt cfg.φ)
  S := cfg.V0 / Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L))
  lam := cfg.N1 * Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L))
  del := cfg.D1 * Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L))

/-- Definitional characterization of `effectiveODEParams`. -/
theorem effectiveODEParams_def (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    effectiveODEParams cfg Kval = {
      A1 := viscDensityRatioA1 cfg.base cfg.cnt cfg.φ, K := Kval, Fr := 2 * cfg.L * cfg.F,
      M := 2 * cfg.σ * cfg.B0 ^ 2 * cfg.L / (nanoDensity cfg.base cfg.cnt cfg.φ * cfg.U0),
      Cθ := energyDiffusivityCoeff cfg.base cfg.cnt (basePrandtl cfg.base) cfg.φ +
        rosselandFluxCoeff cfg.σStar cfg.kStar cfg.TInf /
          (baseKinematicViscosity cfg.base * nanoHeatCapacity cfg.base cfg.cnt cfg.φ),
      S := cfg.V0 / Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L)),
      lam := cfg.N1 * Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L)),
      del := cfg.D1 * Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) } := rfl

/-- `A1` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_A1 (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).A1 = viscDensityRatioA1 cfg.base cfg.cnt cfg.φ := rfl
/-- `K` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_K (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).K = Kval := rfl
/-- `Fr` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_Fr (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).Fr = 2 * cfg.L * cfg.F := rfl
/-- `M` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_M (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).M =
      2 * cfg.σ * cfg.B0 ^ 2 * cfg.L / (nanoDensity cfg.base cfg.cnt cfg.φ * cfg.U0) := rfl
/-- `Cθ` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_Cθ (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).Cθ =
      energyDiffusivityCoeff cfg.base cfg.cnt (basePrandtl cfg.base) cfg.φ +
        rosselandFluxCoeff cfg.σStar cfg.kStar cfg.TInf /
          (baseKinematicViscosity cfg.base * nanoHeatCapacity cfg.base cfg.cnt cfg.φ) := rfl
/-- `S` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_S (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).S =
      cfg.V0 / Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L)) := rfl
/-- `lam` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_lam (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).lam =
      cfg.N1 * Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L)) := rfl
/-- `del` field of `effectiveODEParams`. -/
@[simp, grind =] theorem effectiveODEParams_del (cfg : BoundaryLayerConfig) (Kval : ℝ) :
    (effectiveODEParams cfg Kval).del =
      cfg.D1 * Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) := rfl

/-- Literal Forchheimer formula `c_b / (2 \sqrt{K_1(x)})` written in the source paper. -/
def paperForchheimer (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ := cfg.cb / (2 * Real.sqrt (cfg.K1 x))
/-- Definitional unfolding of `paperForchheimer`. -/
theorem paperForchheimer_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    paperForchheimer cfg x = cfg.cb / (2 * Real.sqrt (cfg.K1 x)) := rfl

/-- Literal magnetic parameter `2 σ B_0^2 L / (ρ_f U_0)` written in the source paper. -/
def paperMagnetic (cfg : BoundaryLayerConfig) : ℝ :=
  2 * cfg.σ * cfg.B0 ^ 2 * cfg.L / (cfg.base.ρf * cfg.U0)
/-- Definitional unfolding of `paperMagnetic`. -/
theorem paperMagnetic_def (cfg : BoundaryLayerConfig) :
    paperMagnetic cfg = 2 * cfg.σ * cfg.B0 ^ 2 * cfg.L / (cfg.base.ρf * cfg.U0) := rfl

/-- Literal radiation coefficient `(4 / 3) (4 σ^* T_∞^3 / (K_{nf} k^*))` from the source. -/
def paperRadiationCoeff (cfg : BoundaryLayerConfig) (_x : ℝ) : ℝ :=
  (4 / 3 : ℝ) *
    (4 * cfg.σStar * cfg.TInf ^ 3 / (nanoThermalConductivity cfg.base cfg.cnt cfg.φ * cfg.kStar))
/-- Definitional unfolding of `paperRadiationCoeff`. -/
theorem paperRadiationCoeff_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    paperRadiationCoeff cfg x = (4 / 3 : ℝ) * (4 * cfg.σStar * cfg.TInf ^ 3 /
      (nanoThermalConductivity cfg.base cfg.cnt cfg.φ * cfg.kStar)) := rfl

/-- Literal local Reynolds formula `U_w(x) / ν_f` written in the source paper. -/
def paperReynolds (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  stretchingVelocity cfg x / baseKinematicViscosity cfg.base
/-- Definitional unfolding of `paperReynolds`. -/
theorem paperReynolds_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    paperReynolds cfg x = stretchingVelocity cfg x / baseKinematicViscosity cfg.base := rfl

/-! ### 3. Similarity Variables, Partial Derivatives, and 2D Boundary-Layer PDE Predicate -/

/-- Streamwise similarity scale factor `√(U_0 / (2 ν_f L)) e^{x / (2 L)}`. -/
def etaScale (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
    Real.exp (x / (2 * cfg.L))
/-- Definitional unfolding of `etaScale`. -/
theorem etaScale_def (cfg : BoundaryLayerConfig) :
    etaScale cfg = fun x ↦ Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
      Real.exp (x / (2 * cfg.L)) := rfl
/-- Pointwise evaluation of `etaScale`. -/
@[simp, grind =] theorem etaScale_apply (cfg : BoundaryLayerConfig) (x : ℝ) :
    etaScale cfg x = Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
      Real.exp (x / (2 * cfg.L)) := rfl

/-- Positivity of `etaScale` for a positive configuration. -/
theorem etaScale_pos {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) (x : ℝ) :
    0 < etaScale cfg x := by
  rw [etaScale_apply]
  exact mul_pos (Real.sqrt_pos.mpr (div_pos h.U0_pos
    (mul_pos (mul_pos two_pos h.nuF_pos) h.L_pos))) (Real.exp_pos _)

/-- Similarity coordinate `η(x, y) = y * etaScale cfg x`. -/
def similarityEta (cfg : BoundaryLayerConfig) (x y : ℝ) : ℝ := y * etaScale cfg x
/-- Definitional unfolding of `similarityEta`. -/
theorem similarityEta_def (cfg : BoundaryLayerConfig) :
    similarityEta cfg = fun x y ↦ y * etaScale cfg x := rfl
/-- Pointwise evaluation of `similarityEta`. -/
@[simp, grind =] theorem similarityEta_apply (cfg : BoundaryLayerConfig) (x y : ℝ) :
    similarityEta cfg x y = y * etaScale cfg x := rfl

/-- Nonnegativity of `similarityEta` on `y ∈ [0, ∞)` for a positive configuration. -/
theorem similarityEta_nonneg {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) : similarityEta cfg x y ∈ Set.Ici (0 : ℝ) := by
  rw [Set.mem_Ici, similarityEta_apply]; exact mul_nonneg hy (etaScale_pos h x).le

/-- Stream function `ψ(x, y) = √(2 ν_f L U_0) e^{x / (2 L)} f(η(x, y))`. -/
def streamFunction (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L * cfg.U0) *
    Real.exp (p.1 / (2 * cfg.L)) * f (similarityEta cfg p.1 p.2)
/-- Definitional unfolding of `streamFunction`. -/
theorem streamFunction_def (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) :
    streamFunction cfg f = fun p ↦ Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L *
      cfg.U0) * Real.exp (p.1 / (2 * cfg.L)) * f (similarityEta cfg p.1 p.2) := rfl
/-- Pointwise evaluation of `streamFunction`. -/
@[simp, grind =] theorem streamFunction_apply (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (x y : ℝ) :
    streamFunction cfg f (x, y) = Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L *
      cfg.U0) * Real.exp (x / (2 * cfg.L)) * f (similarityEta cfg x y) := rfl

/-- Streamwise velocity reconstructed from `f`: `u(x, y) = U_w(x) f'(η(x, y))`. -/
def similarityU (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  stretchingVelocity cfg p.1 * rayDeriv f (similarityEta cfg p.1 p.2)
/-- Definitional unfolding of `similarityU`. -/
theorem similarityU_def (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) :
    similarityU cfg f = fun p ↦ stretchingVelocity cfg p.1 *
      rayDeriv f (similarityEta cfg p.1 p.2) := rfl
/-- Pointwise evaluation of `similarityU`. -/
@[simp, grind =] theorem similarityU_apply (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (x y : ℝ) :
    similarityU cfg f (x, y) = stretchingVelocity cfg x * rayDeriv f (similarityEta cfg x y) :=
  rfl

/-- Wall-normal velocity reconstructed from `f`:
`v(x, y) = -√(ν_f U_0 / (2 L)) e^{x / (2 L)} (f(η) + η f'(η))`. -/
def similarityV (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L)) *
    Real.exp (p.1 / (2 * cfg.L)) * (f (similarityEta cfg p.1 p.2) +
      similarityEta cfg p.1 p.2 * rayDeriv f (similarityEta cfg p.1 p.2))
/-- Definitional unfolding of `similarityV`. -/
theorem similarityV_def (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) :
    similarityV cfg f = fun p ↦ -Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 /
      (2 * cfg.L)) * Real.exp (p.1 / (2 * cfg.L)) * (f (similarityEta cfg p.1 p.2) +
      similarityEta cfg p.1 p.2 * rayDeriv f (similarityEta cfg p.1 p.2)) := rfl
/-- Pointwise evaluation of `similarityV`. -/
@[simp, grind =] theorem similarityV_apply (cfg : BoundaryLayerConfig) (f : ℝ → ℝ) (x y : ℝ) :
    similarityV cfg f (x, y) = -Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 /
      (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) * (f (similarityEta cfg x y) +
      similarityEta cfg x y * rayDeriv f (similarityEta cfg x y)) := rfl

/-- Temperature reconstructed from `θ`: `T(x, y) = T_∞ + T_0 e^{x / (2 L)} θ(η(x, y))`. -/
def similarityTemp (cfg : BoundaryLayerConfig) (θ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  cfg.TInf + cfg.T0 * Real.exp (p.1 / (2 * cfg.L)) * θ (similarityEta cfg p.1 p.2)
/-- Definitional unfolding of `similarityTemp`. -/
theorem similarityTemp_def (cfg : BoundaryLayerConfig) (θ : ℝ → ℝ) :
    similarityTemp cfg θ = fun p ↦
      cfg.TInf + cfg.T0 * Real.exp (p.1 / (2 * cfg.L)) * θ (similarityEta cfg p.1 p.2) := rfl
/-- Pointwise evaluation of `similarityTemp`. -/
@[simp, grind =] theorem similarityTemp_apply (cfg : BoundaryLayerConfig) (θ : ℝ → ℝ) (x y : ℝ) :
    similarityTemp cfg θ (x, y) =
      cfg.TInf + cfg.T0 * Real.exp (x / (2 * cfg.L)) * θ (similarityEta cfg x y) := rfl

/-- Streamwise partial derivative `∂g / ∂x` on `ℝ × ℝ`. -/
def pdX (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := deriv (fun s ↦ g (s, y)) x
/-- Definitional unfolding of `pdX`. -/
theorem pdX_def (g : ℝ × ℝ → ℝ) : pdX g = fun x y ↦ deriv (fun s ↦ g (s, y)) x := rfl
/-- Pointwise evaluation of `pdX`. -/
@[simp, grind =] theorem pdX_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    pdX g x y = deriv (fun s ↦ g (s, y)) x := rfl

/-- Wall-normal partial derivative `∂g / ∂y` within `[0, ∞)` on `ℝ × ℝ`. -/
def pdY (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := derivWithin (fun t ↦ g (x, t)) (Set.Ici 0) y
/-- Definitional unfolding of `pdY`. -/
theorem pdY_def (g : ℝ × ℝ → ℝ) :
    pdY g = fun x y ↦ derivWithin (fun t ↦ g (x, t)) (Set.Ici 0) y := rfl
/-- Pointwise evaluation of `pdY`. -/
@[simp, grind =] theorem pdY_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    pdY g x y = derivWithin (fun t ↦ g (x, t)) (Set.Ici 0) y := rfl

/-- Second wall-normal partial derivative `∂²g / ∂y²` within `[0, ∞)` on `ℝ × ℝ`. -/
def pdYY (g : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ := derivWithin (fun t ↦ pdY g x t) (Set.Ici 0) y
/-- Definitional unfolding of `pdYY`. -/
theorem pdYY_def (g : ℝ × ℝ → ℝ) :
    pdYY g = fun x y ↦ derivWithin (fun t ↦ pdY g x t) (Set.Ici 0) y := rfl
/-- Pointwise evaluation of `pdYY`. -/
@[simp, grind =] theorem pdYY_apply (g : ℝ × ℝ → ℝ) (x y : ℝ) :
    pdYY g x y = derivWithin (fun t ↦ pdY g x t) (Set.Ici 0) y := rfl

/-- Residual of the 2D nanofluid Darcy--Forchheimer MHD boundary-layer momentum equation. -/
def momentumPDEResidual (cfg : BoundaryLayerConfig) (u v : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  u (x, y) * pdX u x y + v (x, y) * pdY u x y -
    ((nanoDynamicViscosity cfg.base cfg.φ / nanoDensity cfg.base cfg.cnt cfg.φ) * pdYY u x y -
      (nanoKinematicViscosity cfg.base cfg.cnt cfg.φ / cfg.K1 x) * u (x, y) -
      cfg.F * u (x, y) ^ 2 -
      (cfg.σ * magneticField cfg x ^ 2 / nanoDensity cfg.base cfg.cnt cfg.φ) * u (x, y))
/-- Definitional unfolding of `momentumPDEResidual`. -/
theorem momentumPDEResidual_def (cfg : BoundaryLayerConfig) (u v : ℝ × ℝ → ℝ) :
    momentumPDEResidual cfg u v = fun x y ↦ u (x, y) * pdX u x y + v (x, y) * pdY u x y -
      ((nanoDynamicViscosity cfg.base cfg.φ / nanoDensity cfg.base cfg.cnt cfg.φ) * pdYY u x y -
        (nanoKinematicViscosity cfg.base cfg.cnt cfg.φ / cfg.K1 x) * u (x, y) -
        cfg.F * u (x, y) ^ 2 -
        (cfg.σ * magneticField cfg x ^ 2 / nanoDensity cfg.base cfg.cnt cfg.φ) * u (x, y)) := rfl
/-- Pointwise evaluation of `momentumPDEResidual`. -/
@[simp, grind =]
theorem momentumPDEResidual_apply (cfg : BoundaryLayerConfig) (u v : ℝ × ℝ → ℝ) (x y : ℝ) :
    momentumPDEResidual cfg u v x y = u (x, y) * pdX u x y + v (x, y) * pdY u x y -
      ((nanoDynamicViscosity cfg.base cfg.φ / nanoDensity cfg.base cfg.cnt cfg.φ) * pdYY u x y -
        (nanoKinematicViscosity cfg.base cfg.cnt cfg.φ / cfg.K1 x) * u (x, y) -
        cfg.F * u (x, y) ^ 2 -
        (cfg.σ * magneticField cfg x ^ 2 / nanoDensity cfg.base cfg.cnt cfg.φ) * u (x, y)) := rfl

/-- Residual of the 2D Rosseland-linearized nanofluid boundary-layer energy equation. -/
def energyPDEResidual (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  u (x, y) * pdX T x y + v (x, y) * pdY T x y -
    (nanoThermalDiffusivity cfg.base cfg.cnt cfg.φ * pdYY T x y +
      (16 * cfg.σStar * cfg.TInf ^ 3 /
          (3 * nanoHeatCapacity cfg.base cfg.cnt cfg.φ * cfg.kStar)) * pdYY T x y)
/-- Definitional unfolding of `energyPDEResidual`. -/
theorem energyPDEResidual_def (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) :
    energyPDEResidual cfg u v T = fun x y ↦ u (x, y) * pdX T x y + v (x, y) * pdY T x y -
      (nanoThermalDiffusivity cfg.base cfg.cnt cfg.φ * pdYY T x y +
        (16 * cfg.σStar * cfg.TInf ^ 3 /
            (3 * nanoHeatCapacity cfg.base cfg.cnt cfg.φ * cfg.kStar)) * pdYY T x y) := rfl
/-- Pointwise evaluation of `energyPDEResidual`. -/
@[simp, grind =]
theorem energyPDEResidual_apply (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) (x y : ℝ) :
    energyPDEResidual cfg u v T x y = u (x, y) * pdX T x y + v (x, y) * pdY T x y -
      (nanoThermalDiffusivity cfg.base cfg.cnt cfg.φ * pdYY T x y +
        (16 * cfg.σStar * cfg.TInf ^ 3 /
            (3 * nanoHeatCapacity cfg.base cfg.cnt cfg.φ * cfg.kStar)) * pdYY T x y) := rfl

/-- Classical solution predicate for the 2D boundary-layer continuity, momentum, and energy
equations on `ℝ × [0, ∞)` with wall slip, suction, and far-field boundary conditions. -/
def IsBoundaryLayerPDESol (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) : Prop :=
  (∀ x : ℝ, ∀ y ∈ Set.Ici (0 : ℝ),
    HasDerivAt (fun s ↦ u (s, y)) (pdX u x y) x ∧
    HasDerivWithinAt (fun t ↦ u (x, t)) (pdY u x y) (Set.Ici 0) y ∧
    HasDerivWithinAt (fun t ↦ pdY u x t) (pdYY u x y) (Set.Ici 0) y ∧
    HasDerivWithinAt (fun t ↦ v (x, t)) (pdY v x y) (Set.Ici 0) y ∧
    HasDerivAt (fun s ↦ T (s, y)) (pdX T x y) x ∧
    HasDerivWithinAt (fun t ↦ T (x, t)) (pdY T x y) (Set.Ici 0) y ∧
    HasDerivWithinAt (fun t ↦ pdY T x t) (pdYY T x y) (Set.Ici 0) y ∧
    pdX u x y + pdY v x y = 0 ∧ momentumPDEResidual cfg u v x y = 0 ∧
    energyPDEResidual cfg u v T x y = 0) ∧
  (∀ x : ℝ, u (x, 0) = stretchingVelocity cfg x + velocitySlipFactor cfg x *
      nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * pdY u x 0 ∧ v (x, 0) = -wallSuction cfg x ∧
    T (x, 0) = wallTemperature cfg x + thermalSlipFactor cfg x * pdY T x 0 ∧
    Tendsto (fun y ↦ u (x, y)) atTop (𝓝 0) ∧ Tendsto (fun y ↦ T (x, y)) atTop (𝓝 cfg.TInf))

/-- Definitional characterization of `IsBoundaryLayerPDESol`. -/
theorem isBoundaryLayerPDESol_def (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) :
    IsBoundaryLayerPDESol cfg u v T ↔ (∀ x : ℝ, ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun s ↦ u (s, y)) (pdX u x y) x ∧
      HasDerivWithinAt (fun t ↦ u (x, t)) (pdY u x y) (Set.Ici 0) y ∧
      HasDerivWithinAt (fun t ↦ pdY u x t) (pdYY u x y) (Set.Ici 0) y ∧
      HasDerivWithinAt (fun t ↦ v (x, t)) (pdY v x y) (Set.Ici 0) y ∧
      HasDerivAt (fun s ↦ T (s, y)) (pdX T x y) x ∧
      HasDerivWithinAt (fun t ↦ T (x, t)) (pdY T x y) (Set.Ici 0) y ∧
      HasDerivWithinAt (fun t ↦ pdY T x t) (pdYY T x y) (Set.Ici 0) y ∧
      pdX u x y + pdY v x y = 0 ∧ momentumPDEResidual cfg u v x y = 0 ∧
      energyPDEResidual cfg u v T x y = 0) ∧
    (∀ x : ℝ, u (x, 0) = stretchingVelocity cfg x + velocitySlipFactor cfg x *
        nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * pdY u x 0 ∧
      v (x, 0) = -wallSuction cfg x ∧
      T (x, 0) = wallTemperature cfg x + thermalSlipFactor cfg x * pdY T x 0 ∧
      Tendsto (fun y ↦ u (x, y)) atTop (𝓝 0) ∧ Tendsto (fun y ↦ T (x, y)) atTop (𝓝 cfg.TInf)) :=
  Iff.rfl

/-- Componentwise characterization of `IsBoundaryLayerPDESol`. -/
theorem isBoundaryLayerPDESol_iff (cfg : BoundaryLayerConfig) (u v T : ℝ × ℝ → ℝ) :
    IsBoundaryLayerPDESol cfg u v T ↔
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ u (s, y)) (pdX u x y) x) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t ↦ u (x, t)) (pdY u x y) (Set.Ici 0) y) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun t ↦ pdY u x t) (pdYY u x y) (Set.Ici 0) y) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t ↦ v (x, t)) (pdY v x y) (Set.Ici 0) y) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s ↦ T (s, y)) (pdX T x y) x) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun t ↦ T (x, t)) (pdY T x y) (Set.Ici 0) y) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun t ↦ pdY T x t) (pdYY T x y) (Set.Ici 0) y) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), pdX u x y + pdY v x y = 0) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), momentumPDEResidual cfg u v x y = 0) ∧
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), energyPDEResidual cfg u v T x y = 0) ∧
      (∀ x, u (x, 0) = stretchingVelocity cfg x +
        velocitySlipFactor cfg x * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * pdY u x 0) ∧
      (∀ x, v (x, 0) = -wallSuction cfg x) ∧
      (∀ x, T (x, 0) = wallTemperature cfg x + thermalSlipFactor cfg x * pdY T x 0) ∧
      (∀ x, Tendsto (fun y ↦ u (x, y)) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun y ↦ T (x, y)) atTop (𝓝 cfg.TInf)) :=
  ⟨fun ⟨hp, hb⟩ ↦ ⟨fun x y h ↦ (hp x y h).1, fun x y h ↦ (hp x y h).2.1,
      fun x y h ↦ (hp x y h).2.2.1, fun x y h ↦ (hp x y h).2.2.2.1,
      fun x y h ↦ (hp x y h).2.2.2.2.1, fun x y h ↦ (hp x y h).2.2.2.2.2.1,
      fun x y h ↦ (hp x y h).2.2.2.2.2.2.1, fun x y h ↦ (hp x y h).2.2.2.2.2.2.2.1,
      fun x y h ↦ (hp x y h).2.2.2.2.2.2.2.2.1, fun x y h ↦ (hp x y h).2.2.2.2.2.2.2.2.2,
      fun x ↦ (hb x).1, fun x ↦ (hb x).2.1, fun x ↦ (hb x).2.2.1, fun x ↦ (hb x).2.2.2.1,
      fun x ↦ (hb x).2.2.2.2⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hb1, hb2, hb3, hb4, hb5⟩ ↦
      ⟨fun x y h ↦ ⟨h1 x y h, h2 x y h, h3 x y h, h4 x y h, h5 x y h, h6 x y h, h7 x y h,
        h8 x y h, h9 x y h, h10 x y h⟩, fun x ↦ ⟨hb1 x, hb2 x, hb3 x, hb4 x, hb5 x⟩⟩⟩

/-! ### 4. Stream Function, Similarity Partial Derivatives, and PDE--ODE Equivalence -/

private lemma hasDerivAt_exp_div (c x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (s / c)) ((1 / c) * Real.exp (x / c)) x := by
  simpa [one_div, mul_comm] using ((hasDerivAt_id x).div_const c).exp

private lemma exp_half_sq (x c : ℝ) :
    Real.exp (x / (2 * c)) * Real.exp (x / (2 * c)) = Real.exp (x / c) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma sqrt_psi_mul_sqrt_etaScale {cfg : BoundaryLayerConfig}
    (h : IsPositiveBoundaryConfig cfg) :
    Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L * cfg.U0) *
      Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) = cfg.U0 := by
  have hν := h.nuF_pos; have hL := h.L_pos; have hU0 := h.U0_pos
  rw [← Real.sqrt_mul (by positivity), show (2 * baseKinematicViscosity cfg.base * cfg.L * cfg.U0) *
    (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) = cfg.U0 ^ 2 by
      field_simp [hν.ne', hL.ne', hU0.ne'], Real.sqrt_sq hU0.le]

private lemma sqrt_psi_div_two_L {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg) :
    Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L * cfg.U0) / (2 * cfg.L) =
      Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L)) := by
  have hν := h.nuF_pos; have hL := h.L_pos; have hU0 := h.U0_pos
  have h2L : 2 * cfg.L = Real.sqrt ((2 * cfg.L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
  conv_lhs => arg 2; rw [h2L]
  rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hL.ne']

private lemma nuF_mul_sqrt_etaScale {cfg : BoundaryLayerConfig}
    (h : IsPositiveBoundaryConfig cfg) :
    baseKinematicViscosity cfg.base *
      Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) =
      Real.sqrt (cfg.U0 * baseKinematicViscosity cfg.base / (2 * cfg.L)) := by
  have hν := h.nuF_pos; have hL := h.L_pos; have hU0 := h.U0_pos
  have hνsq : baseKinematicViscosity cfg.base = Real.sqrt (baseKinematicViscosity cfg.base ^ 2) :=
    (Real.sqrt_sq hν.le).symm
  conv_lhs => arg 1; rw [hνsq]
  rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hν.ne', hL.ne']

private lemma sqrt_v_exp_mul_etaScale {cfg : BoundaryLayerConfig}
    (h : IsPositiveBoundaryConfig cfg) (x : ℝ) :
    Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L)) *
      Real.exp (x / (2 * cfg.L)) * etaScale cfg x = stretchingVelocity cfg x / (2 * cfg.L) := by
  have hν := h.nuF_pos; have hL := h.L_pos; have hU0 := h.U0_pos
  set νf := baseKinematicViscosity cfg.base
  have hrt : Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.sqrt (cfg.U0 / (2 * νf * cfg.L)) =
      cfg.U0 / (2 * cfg.L) := by
    rw [← Real.sqrt_mul (by positivity), show (νf * cfg.U0 / (2 * cfg.L)) *
      (cfg.U0 / (2 * νf * cfg.L)) = (cfg.U0 / (2 * cfg.L)) ^ 2 by field_simp [hν.ne', hL.ne'],
      Real.sqrt_sq (by positivity)]
  rw [etaScale_apply, stretchingVelocity_apply]
  calc Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) *
        (Real.sqrt (cfg.U0 / (2 * νf * cfg.L)) * Real.exp (x / (2 * cfg.L)))
      = (Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.sqrt (cfg.U0 / (2 * νf * cfg.L))) *
          (Real.exp (x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L))) := by ring
    _ = cfg.U0 * Real.exp (x / cfg.L) / (2 * cfg.L) := by rw [hrt, exp_half_sq]; ring

private lemma etaScale_sq {cfg : BoundaryLayerConfig} (h : IsPositiveBoundaryConfig cfg)
    (x : ℝ) : etaScale cfg x ^ 2 =
      stretchingVelocity cfg x / (2 * baseKinematicViscosity cfg.base * cfg.L) := by
  have hν := h.nuF_pos; have hL := h.L_pos; have hU0 := h.U0_pos
  rw [etaScale_apply, mul_pow, Real.sq_sqrt (by positivity), sq, exp_half_sq,
    stretchingVelocity_apply]; ring

private lemma etaScale_eq_sqrt_stretching {cfg : BoundaryLayerConfig}
    (h : IsPositiveBoundaryConfig cfg) (x : ℝ) : etaScale cfg x =
      Real.sqrt (stretchingVelocity cfg x / (2 * baseKinematicViscosity cfg.base * cfg.L)) := by
  rw [← Real.sqrt_sq (etaScale_pos h x).le, etaScale_sq h x]

private lemma hasDerivAt_comp_similarityEta_x {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {g g' : ℝ → ℝ}
    (hg : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (fun s ↦ g (similarityEta cfg s y))
      (g' (similarityEta cfg x y) * (similarityEta cfg x y / (2 * cfg.L))) x := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp only [similarityEta_apply, zero_mul, zero_div, mul_zero]; exact hasDerivAt_const x (g 0)
  · have hη_pos : 0 < similarityEta cfg x y := by
      rw [similarityEta_apply]; exact mul_pos hy_pos (etaScale_pos hcfg x)
    have hη_x : HasDerivAt (fun s ↦ similarityEta cfg s y) (similarityEta cfg x y / (2 * cfg.L))
        x := by
      simp only [similarityEta_def, etaScale_def]
      refine (((hasDerivAt_exp_div (2 * cfg.L) x).const_mul _).const_mul y).congr_deriv ?_; ring
    exact (hasDerivAt_rayDeriv_of_pos hη_pos (hg _ hη_pos.le)).comp x hη_x

private lemma hasDerivWithinAt_comp_similarityEta_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {g : ℝ → ℝ} {g' : ℝ}
    (x : ℝ) {y : ℝ} (hg : HasDerivWithinAt g g' (Set.Ici 0) (similarityEta cfg x y)) :
    HasDerivWithinAt (fun t ↦ g (similarityEta cfg x t)) (g' * etaScale cfg x) (Set.Ici 0) y :=
  hg.comp y (by simp only [similarityEta_def]; simpa using
    ((hasDerivAt_id y).mul_const (etaScale cfg x)).hasDerivWithinAt)
    (fun _ ht ↦ similarityEta_nonneg hcfg x ht)

/-- Stream-function wall-normal derivative `∂ψ / ∂y = u` on `ℝ × [0, ∞)` for any `C^1` profile
`f` on `[0, ∞)`. -/
theorem hasDerivAt_streamFunction_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t ↦ streamFunction cfg f (x, t)) (similarityU cfg f (x, y))
      (Set.Ici 0) y := by
  set νf := baseKinematicViscosity cfg.base
  refine ((hasDerivWithinAt_comp_similarityEta_y hcfg x
    (hf _ (similarityEta_nonneg hcfg x hy))).const_mul (Real.sqrt (2 * νf * cfg.L * cfg.U0) *
      Real.exp (x / (2 * cfg.L)))).congr_deriv ?_
  rw [similarityU_apply, stretchingVelocity_apply, etaScale_apply]
  calc Real.sqrt (2 * νf * cfg.L * cfg.U0) * Real.exp (x / (2 * cfg.L)) *
        (rayDeriv f (similarityEta cfg x y) * (Real.sqrt (cfg.U0 / (2 * νf * cfg.L)) *
          Real.exp (x / (2 * cfg.L))))
      = (Real.sqrt (2 * νf * cfg.L * cfg.U0) * Real.sqrt (cfg.U0 / (2 * νf * cfg.L))) *
          (Real.exp (x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L))) *
          rayDeriv f (similarityEta cfg x y) := by ring
    _ = _ := by rw [sqrt_psi_mul_sqrt_etaScale hcfg, exp_half_sq]

/-- Stream-function streamwise derivative `-∂ψ / ∂x = v` on `ℝ × [0, ∞)` for any `C^1` profile
`f` on `[0, ∞)`. -/
theorem hasDerivAt_streamFunction_x {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (fun s ↦ streamFunction cfg f (s, y)) (-similarityV cfg f (x, y)) x := by
  have hexp := (hasDerivAt_exp_div (2 * cfg.L) x).const_mul
    (Real.sqrt (2 * baseKinematicViscosity cfg.base * cfg.L * cfg.U0))
  refine (hexp.mul (hasDerivAt_comp_similarityEta_x hcfg hf x hy)).congr_deriv ?_
  rw [similarityV_apply, ← sqrt_psi_div_two_L hcfg]; field_simp [hcfg.L_pos.ne']

/-- Partial derivative identity `pdY (streamFunction cfg f) x y = similarityU cfg f (x, y)`. -/
theorem pdY_streamFunction_eq {cfg : BoundaryLayerConfig} (hcfg : IsPositiveBoundaryConfig cfg)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    pdY (streamFunction cfg f) x y = similarityU cfg f (x, y) :=
  (hasDerivAt_streamFunction_y hcfg hf x hy).derivWithin (uniqueDiffOn_Ici (0 : ℝ) y hy)

/-- Partial derivative identity `pdX (streamFunction cfg f) x y = -similarityV cfg f (x, y)`. -/
theorem pdX_streamFunction_eq {cfg : BoundaryLayerConfig} (hcfg : IsPositiveBoundaryConfig cfg)
    {f : ℝ → ℝ} (hf : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    pdX (streamFunction cfg f) x y = -similarityV cfg f (x, y) :=
  (hasDerivAt_streamFunction_x hcfg hf x hy).deriv

private lemma hasDerivAt_similarityU_x {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (fun s ↦ similarityU cfg f (s, y)) ((stretchingVelocity cfg x / (2 * cfg.L)) *
      (2 * rayDeriv f (similarityEta cfg x y) +
        similarityEta cfg x y * rayDeriv2 f (similarityEta cfg x y))) x := by
  have hUw : HasDerivAt (stretchingVelocity cfg) (stretchingVelocity cfg x / cfg.L) x := by
    simp only [stretchingVelocity_def]
    refine ((hasDerivAt_exp_div cfg.L x).const_mul cfg.U0).congr_deriv ?_; ring
  refine (hUw.mul (hasDerivAt_comp_similarityEta_x hcfg hf2 x hy)).congr_deriv ?_
  field_simp [hcfg.L_pos.ne']

private lemma hasDerivWithinAt_similarityU_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ} {x y : ℝ}
    (hf2 : HasDerivWithinAt (rayDeriv f) (rayDeriv2 f (similarityEta cfg x y))
      (Set.Ici 0) (similarityEta cfg x y)) :
    HasDerivWithinAt (fun t ↦ similarityU cfg f (x, t))
      (stretchingVelocity cfg x * etaScale cfg x * rayDeriv2 f (similarityEta cfg x y))
      (Set.Ici 0) y :=
  ((hasDerivWithinAt_comp_similarityEta_y hcfg x hf2).const_mul
    (stretchingVelocity cfg x)).congr_deriv (by ring)

private lemma pdY_similarityU_eq {cfg : BoundaryLayerConfig} (hcfg : IsPositiveBoundaryConfig cfg)
    {f : ℝ → ℝ} {x y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ))
    (hf2 : HasDerivWithinAt (rayDeriv f) (rayDeriv2 f (similarityEta cfg x y))
      (Set.Ici 0) (similarityEta cfg x y)) :
    pdY (similarityU cfg f) x y =
      stretchingVelocity cfg x * etaScale cfg x * rayDeriv2 f (similarityEta cfg x y) :=
  (hasDerivWithinAt_similarityU_y hcfg hf2).derivWithin (uniqueDiffOn_Ici (0 : ℝ) y hy)

private lemma hasDerivWithinAt_pdY_similarityU_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (hf3 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t ↦ pdY (similarityU cfg f) x t)
      ((stretchingVelocity cfg x ^ 2 / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
        rayDeriv3 f (similarityEta cfg x y)) (Set.Ici 0) y := by
  have hcongr : ∀ t ∈ Set.Ici (0 : ℝ), pdY (similarityU cfg f) x t =
      stretchingVelocity cfg x * etaScale cfg x * rayDeriv2 f (similarityEta cfg x t) :=
    fun t ht ↦ pdY_similarityU_eq hcfg ht (hf2 _ (similarityEta_nonneg hcfg x ht))
  have hcomp := (hasDerivWithinAt_comp_similarityEta_y hcfg x
    (hf3 _ (similarityEta_nonneg hcfg x hy))).const_mul (stretchingVelocity cfg x * etaScale cfg x)
  refine (hcomp.congr hcongr (hcongr y hy)).congr_deriv ?_
  calc stretchingVelocity cfg x * etaScale cfg x *
        (rayDeriv3 f (similarityEta cfg x y) * etaScale cfg x)
      = stretchingVelocity cfg x * etaScale cfg x ^ 2 * rayDeriv3 f (similarityEta cfg x y) := by
          ring
    _ = _ := by rw [etaScale_sq hcfg x]; ring

private lemma hasDerivWithinAt_similarityV_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t ↦ similarityV cfg f (x, t))
      (-(stretchingVelocity cfg x / (2 * cfg.L)) * (2 * rayDeriv f (similarityEta cfg x y) +
        similarityEta cfg x y * rayDeriv2 f (similarityEta cfg x y))) (Set.Ici 0) y := by
  have hη_mem := similarityEta_nonneg hcfg x hy
  have hη_y : HasDerivWithinAt (fun t ↦ similarityEta cfg x t) (etaScale cfg x) (Set.Ici 0) y := by
    simp only [similarityEta_def]
    simpa using ((hasDerivAt_id y).mul_const (etaScale cfg x)).hasDerivWithinAt
  have hsum := (hasDerivWithinAt_comp_similarityEta_y hcfg x (hf1 _ hη_mem)).add
    (hη_y.mul (hasDerivWithinAt_comp_similarityEta_y hcfg x (hf2 _ hη_mem)))
  refine (hsum.const_mul (-Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L)) *
    Real.exp (x / (2 * cfg.L)))).congr_deriv ?_
  set r := Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L))
  calc -r * Real.exp (x / (2 * cfg.L)) * (rayDeriv f (similarityEta cfg x y) * etaScale cfg x +
        (etaScale cfg x * rayDeriv f (similarityEta cfg x y) +
          similarityEta cfg x y * (rayDeriv2 f (similarityEta cfg x y) * etaScale cfg x)))
      = -(r * Real.exp (x / (2 * cfg.L)) * etaScale cfg x) *
          (2 * rayDeriv f (similarityEta cfg x y) +
            similarityEta cfg x y * rayDeriv2 f (similarityEta cfg x y)) := by ring
    _ = _ := by rw [sqrt_v_exp_mul_etaScale hcfg x]

private lemma hasDerivAt_similarityTemp_x {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {θ : ℝ → ℝ}
    (hθ1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivAt (fun s ↦ similarityTemp cfg θ (s, y))
      ((cfg.T0 * Real.exp (x / (2 * cfg.L)) / (2 * cfg.L)) * (θ (similarityEta cfg x y) +
        similarityEta cfg x y * rayDeriv θ (similarityEta cfg x y))) x := by
  have hexp := (hasDerivAt_exp_div (2 * cfg.L) x).const_mul cfg.T0
  refine ((hexp.mul (hasDerivAt_comp_similarityEta_x hcfg hθ1 x hy)).const_add
    cfg.TInf).congr_deriv ?_; field_simp [hcfg.L_pos.ne']

private lemma hasDerivWithinAt_similarityTemp_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {θ : ℝ → ℝ} {x y : ℝ}
    (hθ1 : HasDerivWithinAt θ (rayDeriv θ (similarityEta cfg x y))
      (Set.Ici 0) (similarityEta cfg x y)) :
    HasDerivWithinAt (fun t ↦ similarityTemp cfg θ (x, t))
      (cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x *
        rayDeriv θ (similarityEta cfg x y)) (Set.Ici 0) y :=
  (((hasDerivWithinAt_comp_similarityEta_y hcfg x hθ1).const_mul
    (cfg.T0 * Real.exp (x / (2 * cfg.L)))).const_add cfg.TInf).congr_deriv (by ring)

private lemma pdY_similarityTemp_eq {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {θ : ℝ → ℝ} {x y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ))
    (hθ1 : HasDerivWithinAt θ (rayDeriv θ (similarityEta cfg x y))
      (Set.Ici 0) (similarityEta cfg x y)) :
    pdY (similarityTemp cfg θ) x y =
      cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x *
        rayDeriv θ (similarityEta cfg x y) :=
  (hasDerivWithinAt_similarityTemp_y hcfg hθ1).derivWithin (uniqueDiffOn_Ici (0 : ℝ) y hy)

private lemma hasDerivWithinAt_pdY_similarityTemp_y {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {θ : ℝ → ℝ}
    (hθ1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η)
    (hθ2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt (fun t ↦ pdY (similarityTemp cfg θ) x t)
      (cfg.T0 * Real.exp (x / (2 * cfg.L)) *
        (stretchingVelocity cfg x / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
        rayDeriv2 θ (similarityEta cfg x y)) (Set.Ici 0) y := by
  have hcongr : ∀ t ∈ Set.Ici (0 : ℝ), pdY (similarityTemp cfg θ) x t =
      cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x * rayDeriv θ (similarityEta cfg x t) :=
    fun t ht ↦ pdY_similarityTemp_eq hcfg ht (hθ1 _ (similarityEta_nonneg hcfg x ht))
  have hcomp := (hasDerivWithinAt_comp_similarityEta_y hcfg x
    (hθ2 _ (similarityEta_nonneg hcfg x hy))).const_mul
      (cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x)
  refine (hcomp.congr hcongr (hcongr y hy)).congr_deriv ?_
  calc cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x *
        (rayDeriv2 θ (similarityEta cfg x y) * etaScale cfg x)
      = cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x ^ 2 *
          rayDeriv2 θ (similarityEta cfg x y) := by ring
    _ = _ := by rw [etaScale_sq hcfg x]

/-- Exact satisfaction of the 2D continuity equation by `(similarityU cfg f, similarityV cfg f)` on
`ℝ × [0, ∞)` for any `C^2` profile `f` on `[0, ∞)`. -/
theorem continuity_eq_of_similarity {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    pdX (similarityU cfg f) x y + pdY (similarityV cfg f) x y = 0 := by
  rw [pdX_apply, (hasDerivAt_similarityU_x hcfg hf2 x hy).deriv, pdY_apply,
    (hasDerivWithinAt_similarityV_y hcfg hf1 hf2 x hy).derivWithin (uniqueDiffOn_Ici 0 y hy)]; ring

/-- Exact scaled identity equating the 2D momentum PDE residual of `(similarityU cfg f,
similarityV cfg f)` at `(x, y)` to a negative multiple of `momentumODEResidual`. -/
theorem momentum_pde_eq_scaled_ode {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {f : ℝ → ℝ}
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (hf3 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    momentumPDEResidual cfg (similarityU cfg f) (similarityV cfg f) x y =
      -(stretchingVelocity cfg x ^ 2 / (2 * cfg.L)) *
        momentumODEResidual (effectiveODEParams cfg (localPorosityParam cfg x)) f
          (similarityEta cfg x y) := by
  have hν := hcfg.nuF_pos; have hL := hcfg.L_pos; have hU0 := hcfg.U0_pos
  have hρ := hcfg.rhoNF_pos; have hK1 := hcfg.K1_pos x; have hUw := stretchingVelocity_pos hcfg x
  have hA1 : viscDensityRatioA1 cfg.base cfg.cnt cfg.φ =
      nanoKinematicViscosity cfg.base cfg.cnt cfg.φ / baseKinematicViscosity cfg.base :=
    viscDensityRatioA1_eq_kinematic_ratio hcfg.base_pos.μf_pos.ne' hcfg.base_pos.ρf_pos.ne'
      cfg.cnt cfg.φ
  have hpdX : pdX (similarityU cfg f) x y = _ := (hasDerivAt_similarityU_x hcfg hf2 x hy).deriv
  have hpdY : pdY (similarityU cfg f) x y = _ :=
    pdY_similarityU_eq hcfg hy (hf2 _ (similarityEta_nonneg hcfg x hy))
  have hpdYY : pdYY (similarityU cfg f) x y = _ :=
    (hasDerivWithinAt_pdY_similarityU_y hcfg hf2 hf3 x hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
  rw [momentumPDEResidual_apply, hpdX, hpdY, hpdYY, momentumODEResidual_apply,
    effectiveODEParams_A1, effectiveODEParams_K, effectiveODEParams_Fr, effectiveODEParams_M, hA1,
    ← nanoKinematicViscosity_def, localPorosityParam_def, similarityU_apply, similarityV_apply]
  have hmag : magneticField cfg x ^ 2 * stretchingVelocity cfg x =
      cfg.B0 ^ 2 * (stretchingVelocity cfg x ^ 2 / cfg.U0) := by
    rw [magneticField_def, stretchingVelocity_apply, mul_pow, sq (Real.exp _), exp_half_sq]
    field_simp [hU0.ne']
  set η := similarityEta cfg x y; set νf := baseKinematicViscosity cfg.base
  set νnf := nanoKinematicViscosity cfg.base cfg.cnt cfg.φ
  set ρnf := nanoDensity cfg.base cfg.cnt cfg.φ; set Uw := stretchingVelocity cfg x
  set f0 := f η; set f1 := rayDeriv f η; set f2 := rayDeriv2 f η; set f3 := rayDeriv3 f η
  have hvu : (-Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) *
        (f0 + η * f1)) * (Uw * etaScale cfg x * f2) =
      -(Uw ^ 2 / (2 * cfg.L)) * (f0 + η * f1) * f2 := by
    rw [show (-Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) *
        (f0 + η * f1)) * (Uw * etaScale cfg x * f2) =
      -(Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) * etaScale cfg x) *
        Uw * (f0 + η * f1) * f2 by ring, sqrt_v_exp_mul_etaScale hcfg x]; ring
  rw [hvu, show (cfg.σ * magneticField cfg x ^ 2 / ρnf) * (Uw * f1) =
    (cfg.σ * (magneticField cfg x ^ 2 * Uw) / ρnf) * f1 by ring, hmag]
  field_simp [hν.ne', hL.ne', hU0.ne', hρ.ne', hK1.ne', hUw.ne']; ring

/-- Exact scaled identity equating the 2D energy PDE residual of `(similarityU cfg f,
similarityV cfg f, similarityTemp cfg θ)` at `(x, y)` to a negative multiple of
`energyODEResidual`. -/
theorem energy_pde_eq_scaled_ode {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) (f : ℝ → ℝ) {θ : ℝ → ℝ}
    (hθ1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η)
    (hθ2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η)
    (x : ℝ) {y : ℝ} (hy : y ∈ Set.Ici (0 : ℝ)) :
    energyPDEResidual cfg (similarityU cfg f) (similarityV cfg f) (similarityTemp cfg θ) x y =
      -(stretchingVelocity cfg x * cfg.T0 * Real.exp (x / (2 * cfg.L)) / (2 * cfg.L)) *
        energyODEResidual (effectiveODEParams cfg (localPorosityParam cfg x)) f θ
          (similarityEta cfg x y) := by
  have hν := hcfg.nuF_pos; have hL := hcfg.L_pos
  have hkStar := hcfg.kStar_pos; have hcp := hcfg.heatCapNF_pos
  have h_diff : energyDiffusivityCoeff cfg.base cfg.cnt (basePrandtl cfg.base) cfg.φ =
      nanoThermalDiffusivity cfg.base cfg.cnt cfg.φ / baseKinematicViscosity cfg.base :=
    energyDiffusivityCoeff_eq_alpha_div_nu hcfg.base_pos.μf_pos.ne' hcfg.base_pos.ρf_pos.ne'
      hcfg.base_pos.cpF_pos.ne' hcfg.base_pos.kf_pos.ne' cfg.cnt cfg.φ
  have hpdX : pdX (similarityTemp cfg θ) x y = _ :=
    (hasDerivAt_similarityTemp_x hcfg hθ1 x hy).deriv
  have hpdY : pdY (similarityTemp cfg θ) x y = _ :=
    pdY_similarityTemp_eq hcfg hy (hθ1 _ (similarityEta_nonneg hcfg x hy))
  have hpdYY : pdYY (similarityTemp cfg θ) x y = _ :=
    (hasDerivWithinAt_pdY_similarityTemp_y hcfg hθ1 hθ2 x hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
  rw [energyPDEResidual_apply, hpdX, hpdY, hpdYY, energyODEResidual_apply,
    effectiveODEParams_Cθ, h_diff, rosselandFluxCoeff_def, similarityU_apply, similarityV_apply]
  set η := similarityEta cfg x y; set νf := baseKinematicViscosity cfg.base
  set αnf := nanoThermalDiffusivity cfg.base cfg.cnt cfg.φ
  set ρcp := nanoHeatCapacity cfg.base cfg.cnt cfg.φ; set Uw := stretchingVelocity cfg x
  set E := Real.exp (x / (2 * cfg.L)); set f0 := f η; set f1 := rayDeriv f η
  set θ0 := θ η; set θ1 := rayDeriv θ η; set θ2 := rayDeriv2 θ η
  have hvT : (-Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * E * (f0 + η * f1)) *
        (cfg.T0 * E * etaScale cfg x * θ1) =
      -(Uw * cfg.T0 * E / (2 * cfg.L)) * (f0 + η * f1) * θ1 := by
    rw [show (-Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * E * (f0 + η * f1)) *
        (cfg.T0 * E * etaScale cfg x * θ1) =
      -(Real.sqrt (νf * cfg.U0 / (2 * cfg.L)) * E * etaScale cfg x) *
        (cfg.T0 * E) * (f0 + η * f1) * θ1 by ring, sqrt_v_exp_mul_etaScale hcfg x]; ring
  rw [hvT]; field_simp [hν.ne', hL.ne', hcp.ne', hkStar.ne']; ring

private lemma tendsto_similarity_iff {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) (g : ℝ → ℝ) (L : ℝ) :
    Tendsto g atTop (𝓝 0) ↔ Tendsto (fun y ↦ L + a * g (y * b)) atTop (𝓝 L) := by
  refine ⟨fun hg ↦ by simpa [mul_zero, add_zero] using
      ((hg.comp (tendsto_id.atTop_mul_const hb)).const_mul a).const_add L, fun hg ↦ ?_⟩
  have hg_mul : Tendsto (fun y ↦ g (y * b)) atTop (𝓝 0) := by
    simpa [ha] using (hg.sub (tendsto_const_nhds (x := L))).div_const a
  exact (hg_mul.comp (tendsto_id.atTop_div_const hb)).congr
    (fun η ↦ by simp [div_mul_cancel₀ _ hb.ne'])

private lemma wall_u_bc_iff {cfg : BoundaryLayerConfig} (hcfg : IsPositiveBoundaryConfig cfg)
    {Kval : ℝ} {f : ℝ → ℝ} (hf20 : HasDerivWithinAt (rayDeriv f) (rayDeriv2 f 0) (Set.Ici 0) 0) :
    let p := effectiveODEParams cfg Kval
    rayDeriv f 0 = 1 + p.A1 * p.lam * rayDeriv2 f 0 ↔
      ∀ x : ℝ, similarityU cfg f (x, 0) = stretchingVelocity cfg x +
        velocitySlipFactor cfg x * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ *
          pdY (similarityU cfg f) x 0 := by
  intro p; have hν := hcfg.nuF_pos
  have hA1 : p.A1 =
      nanoKinematicViscosity cfg.base cfg.cnt cfg.φ / baseKinematicViscosity cfg.base := by
    rw [effectiveODEParams_A1]
    exact viscDensityRatioA1_eq_kinematic_ratio hcfg.base_pos.μf_pos.ne'
      hcfg.base_pos.ρf_pos.ne' cfg.cnt cfg.φ
  have hcoeff : ∀ x : ℝ, velocitySlipFactor cfg x * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ *
      (stretchingVelocity cfg x * etaScale cfg x) = stretchingVelocity cfg x * (p.A1 * p.lam) :=
    fun x ↦ by
      rw [velocitySlipFactor_def, etaScale_apply, hA1, effectiveODEParams_lam,
        ← nuF_mul_sqrt_etaScale hcfg]
      have hexp : Real.exp (-x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) = 1 := by
        rw [← Real.exp_add, show -x / (2 * cfg.L) + x / (2 * cfg.L) = 0 by ring, Real.exp_zero]
      set r := Real.sqrt (cfg.U0 / (2 * _ * cfg.L)); set νf := baseKinematicViscosity cfg.base
      set νnf := nanoKinematicViscosity cfg.base cfg.cnt cfg.φ
      calc cfg.N1 * Real.exp (-x / (2 * cfg.L)) * νnf *
            (stretchingVelocity cfg x * (r * Real.exp (x / (2 * cfg.L))))
          = stretchingVelocity cfg x * ((νnf / νf) * (cfg.N1 * (νf * r))) *
              (Real.exp (-x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L))) := by field_simp [hν.ne']
        _ = stretchingVelocity cfg x * ((νnf / νf) * (cfg.N1 * (νf * r))) := by rw [hexp, mul_one]
  refine ⟨fun hbc x ↦ ?_, fun hu ↦ ?_⟩
  · rw [similarityU_apply, similarityEta_apply, zero_mul, pdY_similarityU_eq hcfg self_mem_Ici
      (by simpa using hf20), similarityEta_apply, zero_mul, hbc, ← mul_assoc _ _ (rayDeriv2 f 0),
      hcoeff x]; ring
  · have hu0 := hu 0
    rw [similarityU_apply, similarityEta_apply, zero_mul, pdY_similarityU_eq hcfg self_mem_Ici
      (by simpa using hf20), similarityEta_apply, zero_mul] at hu0
    exact mul_left_cancel₀ (stretchingVelocity_pos hcfg 0).ne' (by
      rw [hu0, ← mul_assoc _ _ (rayDeriv2 f 0), hcoeff 0]; ring)

private lemma wall_T_bc_iff {cfg : BoundaryLayerConfig} (hcfg : IsPositiveBoundaryConfig cfg)
    {Kval : ℝ} {θ : ℝ → ℝ} (hθ10 : HasDerivWithinAt θ (rayDeriv θ 0) (Set.Ici 0) 0) :
    let p := effectiveODEParams cfg Kval
    θ 0 = 1 + p.del * rayDeriv θ 0 ↔
      ∀ x : ℝ, similarityTemp cfg θ (x, 0) =
        wallTemperature cfg x + thermalSlipFactor cfg x * pdY (similarityTemp cfg θ) x 0 := by
  intro p
  have hcoeff : ∀ x : ℝ,
      thermalSlipFactor cfg x * (cfg.T0 * Real.exp (x / (2 * cfg.L)) * etaScale cfg x) =
        cfg.T0 * Real.exp (x / (2 * cfg.L)) * p.del := fun x ↦ by
    rw [thermalSlipFactor_def, etaScale_apply, effectiveODEParams_del]
    have hexp : Real.exp (-x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L)) = 1 := by
      rw [← Real.exp_add, show -x / (2 * cfg.L) + x / (2 * cfg.L) = 0 by ring, Real.exp_zero]
    calc cfg.D1 * Real.exp (-x / (2 * cfg.L)) * (cfg.T0 * Real.exp (x / (2 * cfg.L)) *
          (Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L)) *
            Real.exp (x / (2 * cfg.L))))
        = cfg.T0 * Real.exp (x / (2 * cfg.L)) *
            (cfg.D1 * Real.sqrt (cfg.U0 / (2 * baseKinematicViscosity cfg.base * cfg.L))) *
            (Real.exp (-x / (2 * cfg.L)) * Real.exp (x / (2 * cfg.L))) := by ring
      _ = _ := by rw [hexp, mul_one]
  refine ⟨fun hbc x ↦ ?_, fun hT ↦ ?_⟩
  · rw [similarityTemp_apply, similarityEta_apply, zero_mul, wallTemperature_def,
      pdY_similarityTemp_eq hcfg self_mem_Ici (by simpa using hθ10), similarityEta_apply, zero_mul,
      hbc, ← mul_assoc _ _ (rayDeriv θ 0), hcoeff x]; ring
  · have hT0 := hT 0
    rw [similarityTemp_apply, similarityEta_apply, zero_mul, wallTemperature_def,
      pdY_similarityTemp_eq hcfg self_mem_Ici (by simpa using hθ10),
      similarityEta_apply, zero_mul] at hT0
    have hsub : cfg.T0 * Real.exp (0 / (2 * cfg.L)) * θ 0 =
        cfg.T0 * Real.exp (0 / (2 * cfg.L)) + thermalSlipFactor cfg 0 *
          (cfg.T0 * Real.exp (0 / (2 * cfg.L)) * etaScale cfg 0 * rayDeriv θ 0) := by
      linarith [hT0]
    exact mul_left_cancel₀ (mul_ne_zero hcfg.T0_ne (Real.exp_pos (0 / (2 * cfg.L))).ne') (by
      rw [hsub, ← mul_assoc _ _ (rayDeriv θ 0), hcoeff 0]; ring)

/-- Exact equivalence between classical solutions of the reduced ODE boundary-value problem and
classical solutions of the 2D boundary-layer PDEs under exponential permeability. -/
theorem similarity_reduction_iff {cfg : BoundaryLayerConfig} {K10 : ℝ}
    (hcfg : IsPositiveBoundaryConfig cfg) (hK10 : 0 < K10)
    (hK1 : ∀ x, cfg.K1 x = K10 * Real.exp (-x / cfg.L)) {f θ : ℝ → ℝ}
    (hf1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (rayDeriv f η) (Set.Ici 0) η)
    (hf2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv f) (rayDeriv2 f η) (Set.Ici 0) η)
    (hf3 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv2 f) (rayDeriv3 f η) (Set.Ici 0) η)
    (hfc : ContinuousOn (rayDeriv3 f) (Set.Ici 0))
    (hθ1 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt θ (rayDeriv θ η) (Set.Ici 0) η)
    (hθ2 : ∀ η ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (rayDeriv θ) (rayDeriv2 θ η) (Set.Ici 0) η)
    (hθc : ContinuousOn (rayDeriv2 θ) (Set.Ici 0)) :
    IsReducedODEBVPSol (effectiveODEParams cfg
        (2 * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * cfg.L / (K10 * cfg.U0))) f θ ↔
      IsBoundaryLayerPDESol cfg (similarityU cfg f) (similarityV cfg f) (similarityTemp cfg θ) := by
  set Kval := 2 * nanoKinematicViscosity cfg.base cfg.cnt cfg.φ * cfg.L / (K10 * cfg.U0)
  set p := effectiveODEParams cfg Kval
  have hK_const : ∀ x, localPorosityParam cfg x = Kval :=
    fun x ↦ localPorosityParam_expPermeability hK10.ne' hK1 x
  have hν := hcfg.nuF_pos; have hL := hcfg.L_pos; have hU0 := hcfg.U0_pos; have hT0 := hcfg.T0_ne
  have hmom_iff : (∀ η ∈ Set.Ici (0 : ℝ), momentumODEResidual p f η = 0) ↔
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ),
        momentumPDEResidual cfg (similarityU cfg f) (similarityV cfg f) x y = 0) :=
    ⟨fun h x y hy ↦ by rw [momentum_pde_eq_scaled_ode hcfg hf2 hf3 x hy, hK_const x,
        h _ (similarityEta_nonneg hcfg x hy), mul_zero], fun h η hη ↦ by
      have hy : η / etaScale cfg 0 ∈ Set.Ici (0 : ℝ) := div_nonneg hη (etaScale_pos hcfg 0).le
      have h_eq := h 0 (η / etaScale cfg 0) hy
      rw [momentum_pde_eq_scaled_ode hcfg hf2 hf3 0 hy, hK_const 0, similarityEta_apply,
        div_mul_cancel₀ _ (etaScale_pos hcfg 0).ne'] at h_eq
      exact (mul_eq_zero.mp h_eq).resolve_left (neg_ne_zero.mpr (div_pos
        (sq_pos_of_pos (stretchingVelocity_pos hcfg 0)) (by positivity)).ne')⟩
  have hene_iff : (∀ η ∈ Set.Ici (0 : ℝ), energyODEResidual p f θ η = 0) ↔
      (∀ x, ∀ y ∈ Set.Ici (0 : ℝ), energyPDEResidual cfg
        (similarityU cfg f) (similarityV cfg f) (similarityTemp cfg θ) x y = 0) :=
    ⟨fun h x y hy ↦ by rw [energy_pde_eq_scaled_ode hcfg f hθ1 hθ2 x hy, hK_const x,
        h _ (similarityEta_nonneg hcfg x hy), mul_zero], fun h η hη ↦ by
      have hy : η / etaScale cfg 0 ∈ Set.Ici (0 : ℝ) := div_nonneg hη (etaScale_pos hcfg 0).le
      have h_eq := h 0 (η / etaScale cfg 0) hy
      rw [energy_pde_eq_scaled_ode hcfg f hθ1 hθ2 0 hy, hK_const 0, similarityEta_apply,
        div_mul_cancel₀ _ (etaScale_pos hcfg 0).ne'] at h_eq
      exact (mul_eq_zero.mp h_eq).resolve_left (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero
        (mul_ne_zero (stretchingVelocity_pos hcfg 0).ne' hT0) (Real.exp_pos _).ne')
        (by positivity)))⟩
  have hf0_iff : f 0 = p.S ↔ ∀ x : ℝ, similarityV cfg f (x, 0) = -wallSuction cfg x := by
    have hrt : 0 < Real.sqrt (baseKinematicViscosity cfg.base * cfg.U0 / (2 * cfg.L)) :=
      Real.sqrt_pos.mpr (div_pos (mul_pos hν hU0) (by positivity))
    refine ⟨fun hf0 x ↦ ?_, fun hv ↦ ?_⟩
    · rw [similarityV_apply, similarityEta_apply, zero_mul, zero_mul, add_zero, hf0,
        effectiveODEParams_S, wallSuction_def, mul_comm cfg.U0 (baseKinematicViscosity cfg.base)]
      field_simp [hrt.ne']
    · have hv0 := hv 0
      rw [similarityV_apply, similarityEta_apply, zero_mul, zero_mul, add_zero, wallSuction_def,
        zero_div, Real.exp_zero, mul_one, mul_one] at hv0
      rw [effectiveODEParams_S, mul_comm cfg.U0 (baseKinematicViscosity cfg.base)]
      exact (eq_div_iff hrt.ne').mpr (by linarith [hv0])
  have hu0_iff := wall_u_bc_iff hcfg (Kval := Kval) (hf2 0 self_mem_Ici)
  have hT0_iff := wall_T_bc_iff hcfg (Kval := Kval) (hθ1 0 self_mem_Ici)
  have hlim_u : Tendsto (rayDeriv f) atTop (𝓝 0) ↔
      ∀ x : ℝ, Tendsto (fun y ↦ similarityU cfg f (x, y)) atTop (𝓝 0) := by
    simp only [similarityU_def, similarityEta_def]
    exact ⟨fun h x ↦ by simpa using (tendsto_similarity_iff (stretchingVelocity_pos hcfg x).ne'
      (etaScale_pos hcfg x) (rayDeriv f) 0).mp h, fun h ↦ (tendsto_similarity_iff
      (stretchingVelocity_pos hcfg 0).ne' (etaScale_pos hcfg 0) (rayDeriv f) 0).mpr
      (by simpa using h 0)⟩
  have hlim_T : Tendsto θ atTop (𝓝 0) ↔
      ∀ x : ℝ, Tendsto (fun y ↦ similarityTemp cfg θ (x, y)) atTop (𝓝 cfg.TInf) := by
    simp only [similarityTemp_def, similarityEta_def]
    exact ⟨fun h x ↦ (tendsto_similarity_iff (mul_ne_zero hT0 (Real.exp_pos _).ne')
      (etaScale_pos hcfg x) θ cfg.TInf).mp h, fun h ↦ (tendsto_similarity_iff
      (mul_ne_zero hT0 (Real.exp_pos _).ne') (etaScale_pos hcfg 0) θ cfg.TInf).mpr (h 0)⟩
  rw [isReducedODEBVPSol_iff, isReducedMomentumSol_iff, isReducedEnergySol_iff,
    isBoundaryLayerPDESol_def]
  refine ⟨fun ⟨⟨_, _, _, hmom, _, hf0, hfu0, hflim⟩, ⟨_, _, hene, _, hθ0, hθlim⟩⟩ ↦
      ⟨fun x y hy ↦ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
        continuity_eq_of_similarity hcfg hf1 hf2 x hy, hmom_iff.mp hmom x y hy,
        hene_iff.mp hene x y hy⟩, fun x ↦ ⟨hu0_iff.mp hfu0 x, hf0_iff.mp hf0 x,
        hT0_iff.mp hθ0 x, hlim_u.mp hflim x, hlim_T.mp hθlim x⟩⟩,
    fun ⟨hpde, hbc⟩ ↦ ⟨⟨hf1, hf2, hf3, hmom_iff.mpr fun x y hy ↦ (hpde x y hy).2.2.2.2.2.2.2.2.1,
        hfc, hf0_iff.mpr fun x ↦ (hbc x).2.1, hu0_iff.mpr fun x ↦ (hbc x).1,
        hlim_u.mpr fun x ↦ (hbc x).2.2.2.1⟩,
      ⟨hθ1, hθ2, hene_iff.mpr fun x y hy ↦ (hpde x y hy).2.2.2.2.2.2.2.2.2, hθc,
        hT0_iff.mpr fun x ↦ (hbc x).2.2.1, hlim_T.mpr fun x ↦ (hbc x).2.2.2.2⟩⟩⟩
  · rw [pdX_apply, (hasDerivAt_similarityU_x hcfg hf2 x hy).deriv]
    exact hasDerivAt_similarityU_x hcfg hf2 x hy
  · rw [pdY_similarityU_eq hcfg hy (hf2 _ (similarityEta_nonneg hcfg x hy))]
    exact hasDerivWithinAt_similarityU_y hcfg (hf2 _ (similarityEta_nonneg hcfg x hy))
  · rw [pdYY_apply, (hasDerivWithinAt_pdY_similarityU_y hcfg hf2 hf3 x hy).derivWithin
      (uniqueDiffOn_Ici 0 y hy)]; exact hasDerivWithinAt_pdY_similarityU_y hcfg hf2 hf3 x hy
  · rw [pdY_apply, (hasDerivWithinAt_similarityV_y hcfg hf1 hf2 x hy).derivWithin
      (uniqueDiffOn_Ici 0 y hy)]; exact hasDerivWithinAt_similarityV_y hcfg hf1 hf2 x hy
  · rw [pdX_apply, (hasDerivAt_similarityTemp_x hcfg hθ1 x hy).deriv]
    exact hasDerivAt_similarityTemp_x hcfg hθ1 x hy
  · rw [pdY_similarityTemp_eq hcfg hy (hθ1 _ (similarityEta_nonneg hcfg x hy))]
    exact hasDerivWithinAt_similarityTemp_y hcfg (hθ1 _ (similarityEta_nonneg hcfg x hy))
  · rw [pdYY_apply, (hasDerivWithinAt_pdY_similarityTemp_y hcfg hθ1 hθ2 x hy).derivWithin
      (uniqueDiffOn_Ici 0 y hy)]; exact hasDerivWithinAt_pdY_similarityTemp_y hcfg hθ1 hθ2 x hy

/-! ### 5. Wall Shear Stress, Wall Heat Flux, Skin Friction, and Nusselt Number -/

/-- Wall shear stress `τ_w(x) = μ_{nf} (∂u / ∂y)_{y=0}`. -/
def wallShearStress (cfg : BoundaryLayerConfig) (u : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  nanoDynamicViscosity cfg.base cfg.φ * pdY u x 0
/-- Definitional unfolding of `wallShearStress`. -/
theorem wallShearStress_def (cfg : BoundaryLayerConfig) (u : ℝ × ℝ → ℝ) (x : ℝ) :
    wallShearStress cfg u x = nanoDynamicViscosity cfg.base cfg.φ * pdY u x 0 := rfl

/-- Wall surface heat flux `q_w(x) = -K_{nf} (∂T / ∂y)_{y=0}`. -/
def wallHeatFlux (cfg : BoundaryLayerConfig) (T : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -nanoThermalConductivity cfg.base cfg.cnt cfg.φ * pdY T x 0
/-- Definitional unfolding of `wallHeatFlux`. -/
theorem wallHeatFlux_def (cfg : BoundaryLayerConfig) (T : ℝ × ℝ → ℝ) (x : ℝ) :
    wallHeatFlux cfg T x = -nanoThermalConductivity cfg.base cfg.cnt cfg.φ * pdY T x 0 := rfl

/-- Local skin-friction coefficient `C_{fx} = τ_w / (ρ_f U_w^2)`. -/
def skinFrictionCoeff (cfg : BoundaryLayerConfig) (u : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  wallShearStress cfg u x / (cfg.base.ρf * stretchingVelocity cfg x ^ 2)
/-- Definitional unfolding of `skinFrictionCoeff`. -/
theorem skinFrictionCoeff_def (cfg : BoundaryLayerConfig) (u : ℝ × ℝ → ℝ) (x : ℝ) :
    skinFrictionCoeff cfg u x =
      wallShearStress cfg u x / (cfg.base.ρf * stretchingVelocity cfg x ^ 2) := rfl

/-- Local Nusselt number `Nu_x = x q_w / (K_f (T_w - T_∞))`. -/
def localNusseltNumber (cfg : BoundaryLayerConfig) (T : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  x * wallHeatFlux cfg T x / (cfg.base.kf * (wallTemperature cfg x - cfg.TInf))
/-- Definitional unfolding of `localNusseltNumber`. -/
theorem localNusseltNumber_def (cfg : BoundaryLayerConfig) (T : ℝ × ℝ → ℝ) (x : ℝ) :
    localNusseltNumber cfg T x =
      x * wallHeatFlux cfg T x / (cfg.base.kf * (wallTemperature cfg x - cfg.TInf)) := rfl

/-- Sheet Reynolds number `Re = 2 L U_w(x) / ν_f` based on the sheet length scale `2 L`. -/
def reynoldsSheet (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  2 * cfg.L * stretchingVelocity cfg x / baseKinematicViscosity cfg.base
/-- Definitional unfolding of `reynoldsSheet`. -/
theorem reynoldsSheet_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    reynoldsSheet cfg x = 2 * cfg.L * stretchingVelocity cfg x / baseKinematicViscosity cfg.base :=
  rfl

/-- Local streamwise Reynolds number `Re_x = x U_w(x) / ν_f` based on `x`. -/
def reynoldsLocalX (cfg : BoundaryLayerConfig) (x : ℝ) : ℝ :=
  x * stretchingVelocity cfg x / baseKinematicViscosity cfg.base
/-- Definitional unfolding of `reynoldsLocalX`. -/
theorem reynoldsLocalX_def (cfg : BoundaryLayerConfig) (x : ℝ) :
    reynoldsLocalX cfg x = x * stretchingVelocity cfg x / baseKinematicViscosity cfg.base := rfl

/-- Reduced skin-friction formula `√Re C_{fx} = (1 / (1 - φ)^{5/2}) f''(0)`. -/
theorem sqrt_reynolds_skinFriction_eq {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) (x : ℝ) {f : ℝ → ℝ}
    (hf2 : HasDerivWithinAt (rayDeriv f) (rayDeriv2 f 0) (Set.Ici 0) 0) :
    Real.sqrt (reynoldsSheet cfg x) * skinFrictionCoeff cfg (similarityU cfg f) x =
      (1 / (1 - cfg.φ) ^ (5 / 2 : ℝ)) * rayDeriv2 f 0 := by
  have hν := hcfg.nuF_pos; have hL := hcfg.L_pos; have hUw := stretchingVelocity_pos hcfg x
  have hρ := hcfg.base_pos.ρf_pos
  have hφ : (1 - cfg.φ) ^ (5 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hcfg.φ_mem.2) _).ne'
  rw [reynoldsSheet_def, skinFrictionCoeff_def, wallShearStress_def,
    pdY_similarityU_eq hcfg self_mem_Ici (by simpa using hf2), similarityEta_apply, zero_mul,
    nanoDynamicViscosity_def, etaScale_eq_sqrt_stretching hcfg x]
  set Uw := stretchingVelocity cfg x; set νf := baseKinematicViscosity cfg.base
  have h_sqrt : Real.sqrt (2 * cfg.L * Uw / νf) * Real.sqrt (Uw / (2 * νf * cfg.L)) =
      Uw / νf := by
    rw [← Real.sqrt_mul (by positivity), show (2 * cfg.L * Uw / νf) *
      (Uw / (2 * νf * cfg.L)) = (Uw / νf) ^ 2 by field_simp [hν.ne', hL.ne'],
      Real.sqrt_sq (by positivity)]
  calc Real.sqrt (2 * cfg.L * Uw / νf) * ((cfg.base.μf / (1 - cfg.φ) ^ (5 / 2 : ℝ) *
        (Uw * Real.sqrt (Uw / (2 * νf * cfg.L)) * rayDeriv2 f 0)) / (cfg.base.ρf * Uw ^ 2))
      = (cfg.base.μf / cfg.base.ρf) *
          (Real.sqrt (2 * cfg.L * Uw / νf) * Real.sqrt (Uw / (2 * νf * cfg.L))) / Uw *
          (1 / (1 - cfg.φ) ^ (5 / 2 : ℝ)) * rayDeriv2 f 0 := by
            field_simp [hρ.ne', hUw.ne', hφ]
    _ = (1 / (1 - cfg.φ) ^ (5 / 2 : ℝ)) * rayDeriv2 f 0 := by
          rw [← baseKinematicViscosity_def cfg.base, h_sqrt]; dsimp only [νf] at hν ⊢
          field_simp [hν.ne', hUw.ne']

/-- Reduced local Nusselt-number formula
`Re_x^{-1/2} Nu_x = -(K_{nf} / K_f) √(x / (2 L)) θ'(0)` for `x > 0`. -/
theorem inv_sqrt_reynolds_nusselt_eq {cfg : BoundaryLayerConfig}
    (hcfg : IsPositiveBoundaryConfig cfg) {x : ℝ} (hx : 0 < x) {θ : ℝ → ℝ}
    (hθ : HasDerivWithinAt θ (rayDeriv θ 0) (Set.Ici 0) 0) :
    (Real.sqrt (reynoldsLocalX cfg x))⁻¹ * localNusseltNumber cfg (similarityTemp cfg θ) x =
      -(nanoThermalConductivity cfg.base cfg.cnt cfg.φ / cfg.base.kf) *
        Real.sqrt (x / (2 * cfg.L)) * rayDeriv θ 0 := by
  have hν := hcfg.nuF_pos; have hL := hcfg.L_pos; have hUw := stretchingVelocity_pos hcfg x
  have hkf := hcfg.base_pos.kf_pos
  rw [reynoldsLocalX_def, localNusseltNumber_def, wallHeatFlux_def,
    pdY_similarityTemp_eq hcfg self_mem_Ici (by simpa using hθ), similarityEta_apply, zero_mul,
    wallTemperature_def, etaScale_eq_sqrt_stretching hcfg x]
  set Uw := stretchingVelocity cfg x; set νf := baseKinematicViscosity cfg.base
  set knf := nanoThermalConductivity cfg.base cfg.cnt cfg.φ
  have h_sqrt_x : (Real.sqrt (x * Uw / νf))⁻¹ * x * Real.sqrt (Uw / (2 * νf * cfg.L)) =
      Real.sqrt (x / (2 * cfg.L)) := by
    calc (Real.sqrt (x * Uw / νf))⁻¹ * x * Real.sqrt (Uw / (2 * νf * cfg.L))
        = Real.sqrt ((x * Uw / νf)⁻¹) * Real.sqrt (x ^ 2) *
            Real.sqrt (Uw / (2 * νf * cfg.L)) := by rw [Real.sqrt_inv, Real.sqrt_sq hx.le]
      _ = Real.sqrt ((x * Uw / νf)⁻¹ * x ^ 2 * (Uw / (2 * νf * cfg.L))) := by
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (x / (2 * cfg.L)) := by congr 1; field_simp [hx.ne', hUw.ne', hν.ne', hL.ne']
  calc (Real.sqrt (x * Uw / νf))⁻¹ * (x * (-knf * (cfg.T0 * Real.exp (x / (2 * cfg.L)) *
        Real.sqrt (Uw / (2 * νf * cfg.L)) * rayDeriv θ 0)) /
        (cfg.base.kf * (cfg.TInf + cfg.T0 * Real.exp (x / (2 * cfg.L)) - cfg.TInf)))
      = -(knf / cfg.base.kf) * ((Real.sqrt (x * Uw / νf))⁻¹ * x *
          Real.sqrt (Uw / (2 * νf * cfg.L))) * rayDeriv θ 0 := by
            field_simp [hkf.ne', hcfg.T0_ne, (Real.exp_pos _).ne']; ring
    _ = -(knf / cfg.base.kf) * Real.sqrt (x / (2 * cfg.L)) * rayDeriv θ 0 := by rw [h_sqrt_x]

/-! ### 6. Concrete SWCNT--Kerosene-Oil Physical PDE and ODE Witness -/

/-- Excess thermal diffusivity gap `A_1 - (K + M) / 4 - E_0` for the SWCNT--kerosene witness. -/
def swcntKeroseneTarget : ℝ :=
  viscDensityRatioA1 keroseneOilPr21 swcntSpec (1 / 20) -
    (2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec (1 / 20) +
      2 / nanoDensity keroseneOilPr21 swcntSpec (1 / 20)) / 4 -
    energyDiffusivityCoeff keroseneOilPr21 swcntSpec (basePrandtl keroseneOilPr21) (1 / 20)

/-- Definitional unfolding of `swcntKeroseneTarget`. -/
theorem swcntKeroseneTarget_def : swcntKeroseneTarget =
    viscDensityRatioA1 keroseneOilPr21 swcntSpec (1 / 20) -
      (2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec (1 / 20) +
        2 / nanoDensity keroseneOilPr21 swcntSpec (1 / 20)) / 4 -
      energyDiffusivityCoeff keroseneOilPr21 swcntSpec (basePrandtl keroseneOilPr21) (1 / 20) := rfl

private lemma swcntKeroseneTarget_pos : 0 < swcntKeroseneTarget := by
  have hsub : (0 : ℝ) < 1 - 1 / 20 := by norm_num
  have hle : (1 - 1 / 20 : ℝ) ≤ 1 := by norm_num
  have hpow_le : (1 - 1 / 20 : ℝ) ^ (5 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hsub.le hle (by norm_num)
  have hpow_gt : (1 / 2 : ℝ) < (1 - 1 / 20 : ℝ) ^ (5 / 2 : ℝ) := by
    have h3 : (1 - 1 / 20 : ℝ) ^ (3 : ℝ) ≤ (1 - 1 / 20 : ℝ) ^ (5 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hsub hle (by norm_num)
    rw [show (1 - 1 / 20 : ℝ) ^ (3 : ℝ) = (1 - 1 / 20 : ℝ) ^ (3 : ℕ) by norm_cast] at h3
    linarith [show (1 / 2 : ℝ) < (1 - 1 / 20 : ℝ) ^ (3 : ℕ) by norm_num]
  have hA1 : (1 / 2 : ℝ) < viscDensityRatioA1 keroseneOilPr21 swcntSpec (1 / 20) := by
    rw [viscDensityRatioA1_def, swcntSpec_ρs, keroseneOilPr21_ρf]
    have hp : 0 < (1 - 1 / 20 : ℝ) ^ (5 / 2 : ℝ) * (1 - 1 / 20 + 1 / 20 * (2600 / 783)) :=
      mul_pos (Real.rpow_pos_of_pos hsub _) (by norm_num)
    have h2 : (1 - 1 / 20 : ℝ) + 1 / 20 * (2600 / 783) < 2 := by norm_num
    exact (lt_div_iff₀ hp).mpr (by nlinarith)
  have hρ : (783 : ℝ) < nanoDensity keroseneOilPr21 swcntSpec (1 / 20) := by
    rw [nanoDensity_def, keroseneOilPr21_ρf, swcntSpec_ρs]; norm_num
  have hν : nanoKinematicViscosity keroseneOilPr21 swcntSpec (1 / 20) < 1 / 100 := by
    rw [nanoKinematicViscosity_def, nanoDynamicViscosity_def, keroseneOilPr21_μf]
    have hd := div_lt_div₀ (div_lt_div_of_pos_left (a := (21 * 0.145 / 2090 : ℝ))
      (by norm_num) (by norm_num) hpow_gt) hρ.le (by positivity) (by norm_num)
    linarith [show ((21 * 0.145 / 2090 : ℝ) / (1 / 2)) / 783 < 1 / 100 by norm_num]
  have hM : 2 / nanoDensity keroseneOilPr21 swcntSpec (1 / 20) < 1 / 100 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have hC : energyDiffusivityCoeff keroseneOilPr21 swcntSpec (basePrandtl keroseneOilPr21) (1 / 20)
      < 1 / 10 := by
    rw [basePrandtl_keroseneOilPr21, energyDiffusivityCoeff_def, nanoThermalConductivity_def,
      nanoThermalConductivityDenom_def, nanoHeatCapacity_def, keroseneOilPr21_kf,
      keroseneOilPr21_ρf, keroseneOilPr21_cpF, swcntSpec_ks, swcntSpec_ρs, swcntSpec_cpS]; norm_num
  dsimp only [swcntKeroseneTarget]; linarith

/-- Tuned wall suction scale `V_0` for the SWCNT--kerosene exponential witness. -/
def swcntKeroseneV0 : ℝ :=
  (viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 * 2 -
    1 / (2 * (1 + viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 *
      Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2) * 2)) -
    (2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 +
      2 / nanoDensity keroseneOilPr21 swcntSpec 0.05) / 2) *
    Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2)

/-- Definitional unfolding of `swcntKeroseneV0`. -/
theorem swcntKeroseneV0_def : swcntKeroseneV0 =
    (viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 * 2 -
      1 / (2 * (1 + viscDensityRatioA1 keroseneOilPr21 swcntSpec 0.05 *
        Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2) * 2)) -
      (2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 +
        2 / nanoDensity keroseneOilPr21 swcntSpec 0.05) / 2) *
      Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2) := rfl

/-- Non-degenerate physical SWCNT--kerosene-oil boundary-layer configuration with `φ = 0.05`,
exponentially decaying permeability `K_1(x) = e^{-x}`, positive electrical conductivity, positive
velocity and thermal slip, `F = -1 / 2`, and `Pr = 21`. -/
def swcntKeroseneConfig : BoundaryLayerConfig where
  base := keroseneOilPr21; cnt := swcntSpec; φ := 0.05; L := 1; U0 := 1; B0 := 1; σ := 1
  K1 := fun x ↦ Real.exp (-x / 1); cb := 1; F := -1 / 2
  σStar := (3 / 16 : ℝ) * (baseKinematicViscosity keroseneOilPr21 *
    nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05) * swcntKeroseneTarget
  kStar := 1; TInf := 1; T0 := 1; V0 := swcntKeroseneV0; N1 := 1; D1 := 1

/-- Definitional characterization of `swcntKeroseneConfig`. -/
theorem swcntKeroseneConfig_def : swcntKeroseneConfig = {
    base := keroseneOilPr21, cnt := swcntSpec, φ := 0.05, L := 1, U0 := 1, B0 := 1, σ := 1,
    K1 := fun x ↦ Real.exp (-x / 1), cb := 1, F := -1 / 2,
    σStar := (3 / 16 : ℝ) * (baseKinematicViscosity keroseneOilPr21 *
      nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05) * swcntKeroseneTarget,
    kStar := 1, TInf := 1, T0 := 1, V0 := swcntKeroseneV0, N1 := 1, D1 := 1 } := rfl

/-- Verification that `swcntKeroseneConfig` satisfies all physical positivity and non-degeneracy
requirements. -/
theorem swcntKeroseneConfig_isPositive : IsPositiveBoundaryConfig swcntKeroseneConfig := by
  have hbase := isPositiveFluid_keroseneOilPr21; have hcnt := isPositiveNanoparticle_swcntSpec
  have hφ : (0.05 : ℝ) ∈ Set.Ico 0 1 := ⟨by norm_num, by norm_num⟩
  have hν := baseKinematicViscosity_pos hbase; have hcp := nanoHeatCapacity_pos hbase hcnt hφ
  rw [isPositiveBoundaryConfig_iff, swcntKeroseneConfig_def]
  exact ⟨hbase, hcnt, hφ, by norm_num, by norm_num, by norm_num,
    mul_pos (mul_pos (by norm_num) (mul_pos hν hcp)) swcntKeroseneTarget_pos,
    by norm_num, by norm_num, fun _ ↦ Real.exp_pos _⟩

/-- Exact coupled 2D boundary-layer PDE and reduced ODE solution witness on `ℝ × [0, ∞)` for the
SWCNT--kerosene-oil configuration `swcntKeroseneConfig`. -/
theorem swcntKerosenePDE_sol :
    let Kval := 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05 * 1 / (1 * 1)
    let p := effectiveODEParams swcntKeroseneConfig Kval
    IsReducedODEBVPSol p (exactExpF p 2) (exactExpTheta p 2) ∧
    IsBoundaryLayerPDESol swcntKeroseneConfig
      (similarityU swcntKeroseneConfig (exactExpF p 2))
      (similarityV swcntKeroseneConfig (exactExpF p 2))
      (similarityTemp swcntKeroseneConfig (exactExpTheta p 2)) := by
  intro Kval p
  have hcfg := swcntKeroseneConfig_isPositive
  have hA1 : 0 < p.A1 := by rw [effectiveODEParams_A1]; exact hcfg.A1_pos
  have hlam : 0 ≤ p.lam := by rw [effectiveODEParams_lam, swcntKeroseneConfig_def]; positivity
  have hdel : 0 ≤ p.del := by rw [effectiveODEParams_del, swcntKeroseneConfig_def]; positivity
  have hFr : p.Fr = -1 := by rw [effectiveODEParams_Fr, swcntKeroseneConfig_def]; norm_num
  have hS : p.S = p.A1 * 2 - 1 / (2 * (1 + p.A1 * p.lam * 2)) - (p.K + p.M) / 2 := by
    have hrt : 0 < Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2) := Real.sqrt_pos.mpr
      (div_pos (baseKinematicViscosity_pos isPositiveFluid_keroseneOilPr21) two_pos)
    rw [effectiveODEParams_S, effectiveODEParams_A1, effectiveODEParams_lam,
      effectiveODEParams_K, effectiveODEParams_M, swcntKeroseneConfig_def, swcntKeroseneV0_def]
    dsimp only []
    set νnf := nanoKinematicViscosity keroseneOilPr21 swcntSpec 0.05
    set ρnf := nanoDensity keroseneOilPr21 swcntSpec 0.05
    set r := Real.sqrt (baseKinematicViscosity keroseneOilPr21 / 2)
    rw [show (1 * baseKinematicViscosity keroseneOilPr21 / (2 * 1) : ℝ) =
        baseKinematicViscosity keroseneOilPr21 / 2 by ring,
      show Kval = 2 * νnf by dsimp only [Kval]; ring, show 1 * r = r by ring,
      show (2 * 1 * 1 ^ 2 * 1 / (ρnf * 1) : ℝ) = 2 / ρnf by ring, mul_div_cancel_right₀ _ hrt.ne']
  have hCθ : p.Cθ = p.A1 - (p.K + p.M) / 2 ^ 2 := by
    have hν := (baseKinematicViscosity_pos isPositiveFluid_keroseneOilPr21).ne'
    have hcp : (nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05 : ℝ) ≠ 0 :=
      (nanoHeatCapacity_pos isPositiveFluid_keroseneOilPr21 isPositiveNanoparticle_swcntSpec
        (⟨by norm_num, by norm_num⟩ : (0.05 : ℝ) ∈ Set.Ico 0 1)).ne'
    have hφ_eq : (0.05 : ℝ) = 1 / 20 := by norm_num
    rw [effectiveODEParams_Cθ, effectiveODEParams_A1, effectiveODEParams_K,
      effectiveODEParams_M, rosselandFluxCoeff_def, swcntKeroseneConfig_def]
    dsimp only []
    have h_σ : 16 * ((3 / 16 : ℝ) * (baseKinematicViscosity keroseneOilPr21 *
        nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05) * swcntKeroseneTarget) * 1 ^ 3 /
        (3 * 1) / (baseKinematicViscosity keroseneOilPr21 *
          nanoHeatCapacity keroseneOilPr21 swcntSpec 0.05) = swcntKeroseneTarget := by
      field_simp [hν, hcp]
    rw [h_σ, show Kval = 2 * nanoKinematicViscosity keroseneOilPr21 swcntSpec (1 / 20) by
      dsimp only [Kval]; rw [hφ_eq]; ring, hφ_eq]
    dsimp only [swcntKeroseneTarget]; ring
  obtain ⟨hode, _⟩ := exactExpSol_isReducedODEBVPSol hA1 hlam hdel two_pos hFr hS hCθ
  have hK1 : ∀ x, swcntKeroseneConfig.K1 x = 1 * Real.exp (-x / swcntKeroseneConfig.L) :=
    fun x ↦ by rw [swcntKeroseneConfig_def]; simp
  refine ⟨hode, (similarity_reduction_iff hcfg one_pos hK1
    (fun η hη ↦ hode.1.hasDerivWithinAt_f hη) (fun η hη ↦ hode.1.hasDerivWithinAt_rayDeriv hη)
    (fun η hη ↦ hode.1.hasDerivWithinAt_rayDeriv2 hη) hode.1.continuousOn_rayDeriv3
    (fun η hη ↦ hode.2.hasDerivWithinAt_theta hη)
    (fun η hη ↦ hode.2.hasDerivWithinAt_rayDeriv hη) hode.2.continuousOn_rayDeriv2).mp hode⟩

end Papers.arxiv_2211_04028

end
