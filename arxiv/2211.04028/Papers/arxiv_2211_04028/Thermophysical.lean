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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Thermophysical Nanofluid Properties and Carbon Nanotube Comparisons

Formalizes the effective nanofluid thermophysical relations, dimensionless boundary-layer
coefficients, kerosene-oil and carbon-nanotube material parameters, positivity and monotonicity
in the nanoparticle volume fraction `φ`, and strict comparison theorems between single-walled
(SWCNT) and multi-walled (MWCNT) carbon nanotube suspensions under standard Lean axioms.

## Main declarations

* Material specifications and positivity predicates: `BaseFluidSpec`, `NanoparticleSpec`,
  `IsPositiveFluid`, `IsPositiveNanoparticle`, `keroseneOil`, `keroseneOilPr21`,
  `swcntSpec`, `mwcntSpec`.
* Effective nanofluid properties and dimensionless ratios: `nanoDynamicViscosity`,
  `nanoDensity`, `nanoKinematicViscosity`, `nanoHeatCapacity`,
  `nanoThermalConductivityDenom`, `nanoThermalConductivity`, `nanoThermalDiffusivity`,
  `baseKinematicViscosity`, `basePrandtl`, `viscDensityRatioA1`, `energyDiffusivityCoeff`.
* Base-fluid evaluations (`φ = 0`), positivity on `Set.Ico 0 1`, and dimensionless bridge
  identities (`viscDensityRatioA1_eq_ratio`, `viscDensityRatioA1_eq_kinematic_ratio`,
  `basePrandtl_eq`, `basePrandtl_keroseneOilPr21`, `energyDiffusivityCoeff_eq_alpha_div_nu`).
* Strict monotonicity in `φ` (`nanoDynamicViscosity_strictMonoOn`,
  `nanoThermalConductivity_sub_eq`, `nanoThermalConductivity_strictMonoOn`,
  `nanoThermalConductivity_gt_base`) and SWCNT versus MWCNT comparison theorems for
  `φ ∈ Set.Ioo 0 1` (`nanoDensity_swcnt_gt_mwcnt`, `viscDensityRatioA1_swcnt_lt_mwcnt`,
  `nanoKinematicViscosity_swcnt_lt_mwcnt`, `nanoThermalConductivity_swcnt_gt_mwcnt`,
  `nanoHeatCapacity_swcnt_lt_mwcnt`, `energyDiffusivityCoeff_swcnt_gt_mwcnt`).

## Source correspondence

* Source: `Second_Paper.tex` (`arXiv:2211.04028`).
* Section 2, Eq.: Brinkman dynamic viscosity, effective density, kinematic
  viscosity, effective volumetric heat capacity, and Maxwell--Garnett thermal conductivity.
* Section 2, Table 1: thermophysical constants for kerosene oil,
  SWCNT, and MWCNT; Tables 3--4: `Pr = 21` parameter choice.
* Section 2.2, Eqs.--: dimensionless momentum diffusivity ratio
  `A_1`, Prandtl number `Pr`, and dimensionless energy diffusivity coefficient.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_04028

/-! ### 1. Material Specifications, Positivity Predicates, and Benchmark Constants -/

/-- Thermophysical constants of a Newtonian base fluid. -/
@[ext]
structure BaseFluidSpec where
  /-- Dynamic viscosity `μ_f`. -/
  μf : ℝ
  /-- Density `ρ_f`. -/
  ρf : ℝ
  /-- Specific heat capacity at constant pressure `(C_p)_f`. -/
  cpF : ℝ
  /-- Thermal conductivity `K_f`. -/
  kf : ℝ

/-- Thermophysical constants of a suspended solid nanoparticle species. -/
@[ext]
structure NanoparticleSpec where
  /-- Nanoparticle density `ρ_s`. -/
  ρs : ℝ
  /-- Nanoparticle specific heat capacity `(C_p)_s`. -/
  cpS : ℝ
  /-- Nanoparticle thermal conductivity `K_s`. -/
  ks : ℝ

/-- Positivity predicate asserting that all base-fluid thermophysical parameters are strictly
positive. -/
structure IsPositiveFluid (base : BaseFluidSpec) : Prop where
  /-- Dynamic viscosity of the base fluid is strictly positive. -/
  μf_pos : 0 < base.μf
  /-- Density of the base fluid is strictly positive. -/
  ρf_pos : 0 < base.ρf
  /-- Specific heat capacity of the base fluid is strictly positive. -/
  cpF_pos : 0 < base.cpF
  /-- Thermal conductivity of the base fluid is strictly positive. -/
  kf_pos : 0 < base.kf

/-- Equivalence characterizing `IsPositiveFluid` componentwise. -/
@[simp, grind =]
theorem isPositiveFluid_iff (base : BaseFluidSpec) :
    IsPositiveFluid base ↔
      0 < base.μf ∧ 0 < base.ρf ∧ 0 < base.cpF ∧ 0 < base.kf :=
  ⟨fun h ↦ ⟨h.μf_pos, h.ρf_pos, h.cpF_pos, h.kf_pos⟩,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- Positivity predicate asserting that all nanoparticle thermophysical parameters are strictly
positive. -/
structure IsPositiveNanoparticle (cnt : NanoparticleSpec) : Prop where
  /-- Density of the nanoparticle species is strictly positive. -/
  ρs_pos : 0 < cnt.ρs
  /-- Specific heat capacity of the nanoparticle species is strictly positive. -/
  cpS_pos : 0 < cnt.cpS
  /-- Thermal conductivity of the nanoparticle species is strictly positive. -/
  ks_pos : 0 < cnt.ks

/-- Equivalence characterizing `IsPositiveNanoparticle` componentwise. -/
@[simp, grind =]
theorem isPositiveNanoparticle_iff (cnt : NanoparticleSpec) :
    IsPositiveNanoparticle cnt ↔ 0 < cnt.ρs ∧ 0 < cnt.cpS ∧ 0 < cnt.ks :=
  ⟨fun h ↦ ⟨h.ρs_pos, h.cpS_pos, h.ks_pos⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Kerosene-oil base fluid specification parameterized by dynamic viscosity `μf`. -/
def keroseneOil (μf : ℝ) : BaseFluidSpec :=
  ⟨μf, 783, 2090, 0.145⟩

/-- Definitional characterization of `keroseneOil`. -/
theorem keroseneOil_def (μf : ℝ) : keroseneOil μf = ⟨μf, 783, 2090, 0.145⟩ := rfl

/-- Dynamic viscosity of `keroseneOil μf`. -/
@[simp, grind =]
theorem keroseneOil_μf (μf : ℝ) : (keroseneOil μf).μf = μf := rfl

/-- Density of `keroseneOil μf`. -/
@[simp, grind =]
theorem keroseneOil_ρf (μf : ℝ) : (keroseneOil μf).ρf = 783 := rfl

/-- Specific heat capacity of `keroseneOil μf`. -/
@[simp, grind =]
theorem keroseneOil_cpF (μf : ℝ) : (keroseneOil μf).cpF = 2090 := rfl

/-- Thermal conductivity of `keroseneOil μf`. -/
@[simp, grind =]
theorem keroseneOil_kf (μf : ℝ) : (keroseneOil μf).kf = 0.145 := rfl

/-- Kerosene-oil base fluid specification with dynamic viscosity chosen so that the Prandtl
number equals `21`. -/
def keroseneOilPr21 : BaseFluidSpec :=
  ⟨21 * 0.145 / 2090, 783, 2090, 0.145⟩

/-- Definitional characterization of `keroseneOilPr21`. -/
theorem keroseneOilPr21_def : keroseneOilPr21 = ⟨21 * 0.145 / 2090, 783, 2090, 0.145⟩ := rfl

/-- Relation between `keroseneOilPr21` and `keroseneOil`. -/
theorem keroseneOilPr21_eq_keroseneOil :
    keroseneOilPr21 = keroseneOil (21 * 0.145 / 2090) := rfl

/-- Dynamic viscosity of `keroseneOilPr21`. -/
@[simp, grind =]
theorem keroseneOilPr21_μf : keroseneOilPr21.μf = 21 * 0.145 / 2090 := rfl

/-- Density of `keroseneOilPr21`. -/
@[simp, grind =]
theorem keroseneOilPr21_ρf : keroseneOilPr21.ρf = 783 := rfl

/-- Specific heat capacity of `keroseneOilPr21`. -/
@[simp, grind =]
theorem keroseneOilPr21_cpF : keroseneOilPr21.cpF = 2090 := rfl

/-- Thermal conductivity of `keroseneOilPr21`. -/
@[simp, grind =]
theorem keroseneOilPr21_kf : keroseneOilPr21.kf = 0.145 := rfl

/-- Single-walled carbon nanotube (SWCNT) thermophysical specification. -/
def swcntSpec : NanoparticleSpec :=
  ⟨2600, 425, 6600⟩

/-- Definitional characterization of `swcntSpec`. -/
theorem swcntSpec_def : swcntSpec = ⟨2600, 425, 6600⟩ := rfl

/-- Density of `swcntSpec`. -/
@[simp, grind =]
theorem swcntSpec_ρs : swcntSpec.ρs = 2600 := rfl

/-- Specific heat capacity of `swcntSpec`. -/
@[simp, grind =]
theorem swcntSpec_cpS : swcntSpec.cpS = 425 := rfl

/-- Thermal conductivity of `swcntSpec`. -/
@[simp, grind =]
theorem swcntSpec_ks : swcntSpec.ks = 6600 := rfl

/-- Multi-walled carbon nanotube (MWCNT) thermophysical specification. -/
def mwcntSpec : NanoparticleSpec :=
  ⟨1600, 796, 3000⟩

/-- Definitional characterization of `mwcntSpec`. -/
theorem mwcntSpec_def : mwcntSpec = ⟨1600, 796, 3000⟩ := rfl

/-- Density of `mwcntSpec`. -/
@[simp, grind =]
theorem mwcntSpec_ρs : mwcntSpec.ρs = 1600 := rfl

/-- Specific heat capacity of `mwcntSpec`. -/
@[simp, grind =]
theorem mwcntSpec_cpS : mwcntSpec.cpS = 796 := rfl

/-- Thermal conductivity of `mwcntSpec`. -/
@[simp, grind =]
theorem mwcntSpec_ks : mwcntSpec.ks = 3000 := rfl

/-- Kerosene oil with positive dynamic viscosity satisfies `IsPositiveFluid`. -/
theorem isPositiveFluid_keroseneOil {μf : ℝ} (hμ : 0 < μf) :
    IsPositiveFluid (keroseneOil μf) :=
  ⟨hμ, by norm_num, by norm_num, by norm_num⟩

/-- The `Pr = 21` kerosene-oil specification satisfies `IsPositiveFluid`. -/
theorem isPositiveFluid_keroseneOilPr21 : IsPositiveFluid keroseneOilPr21 :=
  ⟨by norm_num [keroseneOilPr21_μf], by norm_num, by norm_num, by norm_num⟩

/-- The SWCNT specification satisfies `IsPositiveNanoparticle`. -/
theorem isPositiveNanoparticle_swcntSpec : IsPositiveNanoparticle swcntSpec :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-- The MWCNT specification satisfies `IsPositiveNanoparticle`. -/
theorem isPositiveNanoparticle_mwcntSpec : IsPositiveNanoparticle mwcntSpec :=
  ⟨by norm_num, by norm_num, by norm_num⟩

/-! ### 2. Effective Nanofluid Properties and Dimensionless Coefficients -/

/-- Brinkman effective dynamic viscosity `μ_{nf} = μ_f / (1 - φ)^{5/2}` at nanoparticle volume
fraction `φ`. -/
def nanoDynamicViscosity (base : BaseFluidSpec) (φ : ℝ) : ℝ :=
  base.μf / (1 - φ) ^ (5 / 2 : ℝ)

/-- Definitional unfolding of `nanoDynamicViscosity`. -/
theorem nanoDynamicViscosity_def (base : BaseFluidSpec) (φ : ℝ) :
    nanoDynamicViscosity base φ = base.μf / (1 - φ) ^ (5 / 2 : ℝ) := rfl

/-- Effective nanofluid density `ρ_{nf} = (1 - φ) ρ_f + φ ρ_s`. -/
def nanoDensity (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  (1 - φ) * base.ρf + φ * cnt.ρs

/-- Definitional unfolding of `nanoDensity`. -/
theorem nanoDensity_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoDensity base cnt φ = (1 - φ) * base.ρf + φ * cnt.ρs := rfl

/-- Effective nanofluid kinematic viscosity `ν_{nf} = μ_{nf} / ρ_{nf}`. -/
def nanoKinematicViscosity (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  nanoDynamicViscosity base φ / nanoDensity base cnt φ

/-- Definitional unfolding of `nanoKinematicViscosity`. -/
theorem nanoKinematicViscosity_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoKinematicViscosity base cnt φ = nanoDynamicViscosity base φ / nanoDensity base cnt φ := rfl

/-- Effective volumetric heat capacity `(ρ C_p)_{nf} = (1 - φ) ρ_f C_{p,f} + φ ρ_s C_{p,s}`. -/
def nanoHeatCapacity (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  (1 - φ) * (base.ρf * base.cpF) + φ * (cnt.ρs * cnt.cpS)

/-- Definitional unfolding of `nanoHeatCapacity`. -/
theorem nanoHeatCapacity_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoHeatCapacity base cnt φ = (1 - φ) * (base.ρf * base.cpF) + φ * (cnt.ρs * cnt.cpS) := rfl

/-- Denominator `(K_s + 2 K_f) + φ (K_f - K_s)` in the effective thermal conductivity ratio. -/
def nanoThermalConductivityDenom (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  (cnt.ks + 2 * base.kf) + φ * (base.kf - cnt.ks)

/-- Definitional unfolding of `nanoThermalConductivityDenom`. -/
theorem nanoThermalConductivityDenom_def
    (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoThermalConductivityDenom base cnt φ = (cnt.ks + 2 * base.kf) + φ * (base.kf - cnt.ks) :=
  rfl

/-- Effective nanofluid thermal conductivity according to the Maxwell--Garnett mixture formula. -/
def nanoThermalConductivity (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  base.kf * (((cnt.ks + 2 * base.kf) - 2 * φ * (base.kf - cnt.ks)) /
    nanoThermalConductivityDenom base cnt φ)

/-- Definitional unfolding of `nanoThermalConductivity`. -/
theorem nanoThermalConductivity_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoThermalConductivity base cnt φ =
      base.kf * (((cnt.ks + 2 * base.kf) - 2 * φ * (base.kf - cnt.ks)) /
        nanoThermalConductivityDenom base cnt φ) := rfl

/-- Effective nanofluid thermal diffusivity `α_{nf} = K_{nf} / (ρ C_p)_{nf}`. -/
def nanoThermalDiffusivity (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  nanoThermalConductivity base cnt φ / nanoHeatCapacity base cnt φ

/-- Definitional unfolding of `nanoThermalDiffusivity`. -/
theorem nanoThermalDiffusivity_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoThermalDiffusivity base cnt φ =
      nanoThermalConductivity base cnt φ / nanoHeatCapacity base cnt φ := rfl

/-- Kinematic viscosity `ν_f = μ_f / ρ_f` of the pure base fluid. -/
def baseKinematicViscosity (base : BaseFluidSpec) : ℝ :=
  base.μf / base.ρf

/-- Definitional unfolding of `baseKinematicViscosity`. -/
theorem baseKinematicViscosity_def (base : BaseFluidSpec) :
    baseKinematicViscosity base = base.μf / base.ρf := rfl

/-- Prandtl number `Pr = ν_f (ρ_f C_{p,f}) / K_f` of the pure base fluid. -/
def basePrandtl (base : BaseFluidSpec) : ℝ :=
  baseKinematicViscosity base * (base.ρf * base.cpF) / base.kf

/-- Definitional unfolding of `basePrandtl`. -/
theorem basePrandtl_def (base : BaseFluidSpec) :
    basePrandtl base = baseKinematicViscosity base * (base.ρf * base.cpF) / base.kf := rfl

/-- Dimensionless viscosity-to-density ratio `1 / ((1 - φ)^{5/2} (1 - φ + φ ρ_s / ρ_f))`
appearing in the reduced momentum equation and velocity-slip boundary condition. -/
def viscDensityRatioA1 (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) : ℝ :=
  1 / ((1 - φ) ^ (5 / 2 : ℝ) * (1 - φ + φ * (cnt.ρs / base.ρf)))

/-- Definitional unfolding of `viscDensityRatioA1`. -/
theorem viscDensityRatioA1_def (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    viscDensityRatioA1 base cnt φ =
      1 / ((1 - φ) ^ (5 / 2 : ℝ) * (1 - φ + φ * (cnt.ρs / base.ρf))) := rfl

/-- Dimensionless conduction coefficient `(1 / pr) ((K_{nf} / K_f) / ((ρ C_p)_{nf} / (ρ C_p)_f))`
in the reduced energy equation. -/
def energyDiffusivityCoeff (base : BaseFluidSpec) (cnt : NanoparticleSpec) (pr φ : ℝ) : ℝ :=
  (1 / pr) * ((nanoThermalConductivity base cnt φ / base.kf) /
    (nanoHeatCapacity base cnt φ / (base.ρf * base.cpF)))

/-- Definitional unfolding of `energyDiffusivityCoeff`. -/
theorem energyDiffusivityCoeff_def
    (base : BaseFluidSpec) (cnt : NanoparticleSpec) (pr φ : ℝ) :
    energyDiffusivityCoeff base cnt pr φ =
      (1 / pr) * ((nanoThermalConductivity base cnt φ / base.kf) /
        (nanoHeatCapacity base cnt φ / (base.ρf * base.cpF))) := rfl

/-! ### 3. Base-Fluid Evaluations (`φ = 0`) and Pure-Nanoparticle Limits (`φ = 1`) -/

/-- At zero nanoparticle volume fraction, dynamic viscosity reduces to `base.μf`. -/
@[simp, grind =]
theorem nanoDynamicViscosity_zero (base : BaseFluidSpec) :
    nanoDynamicViscosity base 0 = base.μf := by
  simp [nanoDynamicViscosity_def]

/-- At zero nanoparticle volume fraction, density reduces to `base.ρf`. -/
@[simp, grind =]
theorem nanoDensity_zero (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoDensity base cnt 0 = base.ρf := by
  simp [nanoDensity_def]

/-- At unit volume fraction, effective density equals `cnt.ρs`. -/
@[simp, grind =]
theorem nanoDensity_one (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoDensity base cnt 1 = cnt.ρs := by
  simp [nanoDensity_def]

/-- At zero nanoparticle volume fraction, kinematic viscosity reduces to
`baseKinematicViscosity base`. -/
@[simp, grind =]
theorem nanoKinematicViscosity_zero (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoKinematicViscosity base cnt 0 = baseKinematicViscosity base := by
  simp [nanoKinematicViscosity_def, baseKinematicViscosity_def]

/-- At zero nanoparticle volume fraction, volumetric heat capacity reduces to
`base.ρf * base.cpF`. -/
@[simp, grind =]
theorem nanoHeatCapacity_zero (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoHeatCapacity base cnt 0 = base.ρf * base.cpF := by
  simp [nanoHeatCapacity_def]

/-- At unit volume fraction, volumetric heat capacity equals `cnt.ρs * cnt.cpS`. -/
@[simp, grind =]
theorem nanoHeatCapacity_one (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoHeatCapacity base cnt 1 = cnt.ρs * cnt.cpS := by
  simp [nanoHeatCapacity_def]

/-- At zero volume fraction, `nanoThermalConductivityDenom` equals `cnt.ks + 2 * base.kf`. -/
@[simp, grind =]
theorem nanoThermalConductivityDenom_zero (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    nanoThermalConductivityDenom base cnt 0 = cnt.ks + 2 * base.kf := by
  simp [nanoThermalConductivityDenom_def]

/-- At zero nanoparticle volume fraction, thermal conductivity reduces to `base.kf` whenever the
mixture denominator `cnt.ks + 2 * base.kf` is nonzero. -/
@[simp, grind =]
theorem nanoThermalConductivity_zero {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hden : cnt.ks + 2 * base.kf ≠ 0) :
    nanoThermalConductivity base cnt 0 = base.kf := by
  rw [nanoThermalConductivity_def, nanoThermalConductivityDenom_zero]
  simp [div_self hden]

/-- Base-fluid thermal conductivity recovery at `φ = 0` under fluid and nanoparticle
positivity. -/
theorem nanoThermalConductivity_zero_of_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt) :
    nanoThermalConductivity base cnt 0 = base.kf :=
  nanoThermalConductivity_zero (by have := hbase.kf_pos; have := hcnt.ks_pos; linarith)

/-- At unit volume fraction and nonzero `base.kf`, effective thermal conductivity equals
`cnt.ks`. -/
@[simp, grind =]
theorem nanoThermalConductivity_one {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hkf : base.kf ≠ 0) :
    nanoThermalConductivity base cnt 1 = cnt.ks := by
  rw [nanoThermalConductivity_def, nanoThermalConductivityDenom_def]
  have h1 : (cnt.ks + 2 * base.kf) - 2 * 1 * (base.kf - cnt.ks) = 3 * cnt.ks := by ring
  have h2 : (cnt.ks + 2 * base.kf) + 1 * (base.kf - cnt.ks) = 3 * base.kf := by ring
  rw [h1, h2, mul_div_mul_left _ _ three_ne_zero, mul_div_cancel₀ _ hkf]

/-- At zero nanoparticle volume fraction, thermal diffusivity reduces to
`base.kf / (base.ρf * base.cpF)` whenever `cnt.ks + 2 * base.kf ≠ 0`. -/
@[simp, grind =]
theorem nanoThermalDiffusivity_zero {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hden : cnt.ks + 2 * base.kf ≠ 0) :
    nanoThermalDiffusivity base cnt 0 = base.kf / (base.ρf * base.cpF) := by
  rw [nanoThermalDiffusivity_def, nanoThermalConductivity_zero hden, nanoHeatCapacity_zero]

/-- At zero nanoparticle volume fraction, the viscosity-density ratio equals `1`. -/
@[simp, grind =]
theorem viscDensityRatioA1_zero (base : BaseFluidSpec) (cnt : NanoparticleSpec) :
    viscDensityRatioA1 base cnt 0 = 1 := by
  simp [viscDensityRatioA1_def]

/-- At zero nanoparticle volume fraction, the dimensionless energy diffusivity coefficient reduces
to `1 / pr` under nonvanishing base-fluid conductivity, heat capacity, and mixture denominator. -/
@[simp, grind =]
theorem energyDiffusivityCoeff_zero {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hkf : base.kf ≠ 0) (hρ : base.ρf ≠ 0) (hcp : base.cpF ≠ 0)
    (hden : cnt.ks + 2 * base.kf ≠ 0) (pr : ℝ) :
    energyDiffusivityCoeff base cnt pr 0 = 1 / pr := by
  have hρcp : base.ρf * base.cpF ≠ 0 := mul_ne_zero hρ hcp
  rw [energyDiffusivityCoeff_def, nanoThermalConductivity_zero hden, nanoHeatCapacity_zero,
    div_self hkf, div_self hρcp, div_one, mul_one]

/-- Base-fluid energy diffusivity coefficient at `φ = 0` under fluid and nanoparticle
positivity. -/
theorem energyDiffusivityCoeff_zero_of_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt) (pr : ℝ) :
    energyDiffusivityCoeff base cnt pr 0 = 1 / pr :=
  energyDiffusivityCoeff_zero hbase.kf_pos.ne' hbase.ρf_pos.ne' hbase.cpF_pos.ne'
    (by have := hbase.kf_pos; have := hcnt.ks_pos; linarith) pr

/-! ### 4. Positivity on `Set.Ico 0 1` -/

private lemma nanoThermalConductivityDenom_eq_convex
    (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    nanoThermalConductivityDenom base cnt φ = (1 - φ) * cnt.ks + (2 + φ) * base.kf := by
  rw [nanoThermalConductivityDenom_def]
  ring

private lemma nanoThermalConductivityNum_eq_convex
    (base : BaseFluidSpec) (cnt : NanoparticleSpec) (φ : ℝ) :
    (cnt.ks + 2 * base.kf) - 2 * φ * (base.kf - cnt.ks) =
      (1 + 2 * φ) * cnt.ks + 2 * (1 - φ) * base.kf := by
  ring

private lemma nanoThermalConductivityDenom_pos_of_nonneg
    {base : BaseFluidSpec} {cnt : NanoparticleSpec} (hkf : 0 < base.kf) (hks : 0 ≤ cnt.ks)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoThermalConductivityDenom base cnt φ := by
  rw [nanoThermalConductivityDenom_eq_convex]
  have h1 : 0 ≤ (1 - φ) * cnt.ks := mul_nonneg (sub_nonneg.mpr hφ.2.le) hks
  have h2 : 0 < (2 + φ) * base.kf := mul_pos (by linarith [hφ.1]) hkf
  linarith

/-- Base-fluid kinematic viscosity is strictly positive for a positive fluid. -/
theorem baseKinematicViscosity_pos {base : BaseFluidSpec} (hbase : IsPositiveFluid base) :
    0 < baseKinematicViscosity base :=
  div_pos hbase.μf_pos hbase.ρf_pos

/-- Base-fluid Prandtl number is strictly positive for a positive fluid. -/
theorem basePrandtl_pos {base : BaseFluidSpec} (hbase : IsPositiveFluid base) :
    0 < basePrandtl base := by
  rw [basePrandtl_def]
  exact div_pos (mul_pos (baseKinematicViscosity_pos hbase)
    (mul_pos hbase.ρf_pos hbase.cpF_pos)) hbase.kf_pos

/-- Effective dynamic viscosity is strictly positive for `φ ∈ Set.Ico 0 1` and a positive base
fluid. -/
theorem nanoDynamicViscosity_pos {base : BaseFluidSpec} (hbase : IsPositiveFluid base)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoDynamicViscosity base φ := by
  rw [nanoDynamicViscosity_def]
  exact div_pos hbase.μf_pos (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _)

/-- Effective density is strictly positive for `φ ∈ Set.Ico 0 1` and positive fluid and
nanoparticle parameters. -/
theorem nanoDensity_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoDensity base cnt φ := by
  rw [nanoDensity_def]
  have h1 : 0 < (1 - φ) * base.ρf := mul_pos (sub_pos.mpr hφ.2) hbase.ρf_pos
  have h2 : 0 ≤ φ * cnt.ρs := mul_nonneg hφ.1 hcnt.ρs_pos.le
  linarith

/-- Effective kinematic viscosity is strictly positive for `φ ∈ Set.Ico 0 1` and positive fluid
and nanoparticle parameters. -/
theorem nanoKinematicViscosity_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoKinematicViscosity base cnt φ :=
  div_pos (nanoDynamicViscosity_pos hbase hφ) (nanoDensity_pos hbase hcnt hφ)

/-- Effective volumetric heat capacity is strictly positive for `φ ∈ Set.Ico 0 1` and positive
fluid and nanoparticle parameters. -/
theorem nanoHeatCapacity_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoHeatCapacity base cnt φ := by
  rw [nanoHeatCapacity_def]
  have h1 : 0 < (1 - φ) * (base.ρf * base.cpF) :=
    mul_pos (sub_pos.mpr hφ.2) (mul_pos hbase.ρf_pos hbase.cpF_pos)
  have h2 : 0 ≤ φ * (cnt.ρs * cnt.cpS) :=
    mul_nonneg hφ.1 (mul_nonneg hcnt.ρs_pos.le hcnt.cpS_pos.le)
  linarith

/-- The denominator of the Maxwell--Garnett thermal conductivity expression is strictly positive
for `φ ∈ Set.Ico 0 1` and positive fluid and nanoparticle parameters. -/
theorem nanoThermalConductivityDenom_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoThermalConductivityDenom base cnt φ :=
  nanoThermalConductivityDenom_pos_of_nonneg hbase.kf_pos hcnt.ks_pos.le hφ

/-- Effective thermal conductivity is strictly positive for `φ ∈ Set.Ico 0 1` and positive fluid
and nanoparticle parameters. -/
theorem nanoThermalConductivity_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoThermalConductivity base cnt φ := by
  rw [nanoThermalConductivity_def, nanoThermalConductivityNum_eq_convex]
  have hnum : 0 < (1 + 2 * φ) * cnt.ks + 2 * (1 - φ) * base.kf := by
    have h1 : 0 < (1 + 2 * φ) * cnt.ks := mul_pos (by linarith [hφ.1]) hcnt.ks_pos
    have h2 : 0 < 2 * (1 - φ) * base.kf := mul_pos (mul_pos two_pos (sub_pos.mpr hφ.2)) hbase.kf_pos
    linarith
  exact mul_pos hbase.kf_pos (div_pos hnum (nanoThermalConductivityDenom_pos hbase hcnt hφ))

/-- Effective thermal diffusivity is strictly positive for `φ ∈ Set.Ico 0 1` and positive fluid
and nanoparticle parameters. -/
theorem nanoThermalDiffusivity_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < nanoThermalDiffusivity base cnt φ :=
  div_pos (nanoThermalConductivity_pos hbase hcnt hφ) (nanoHeatCapacity_pos hbase hcnt hφ)

/-- The dimensionless viscosity-density ratio `viscDensityRatioA1` is strictly positive for
`φ ∈ Set.Ico 0 1` and positive fluid and nanoparticle parameters. -/
theorem viscDensityRatioA1_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {φ : ℝ} (hφ : φ ∈ Set.Ico 0 1) :
    0 < viscDensityRatioA1 base cnt φ := by
  rw [viscDensityRatioA1_def]
  have hp : 0 < (1 - φ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _
  have hr : 0 < 1 - φ + φ * (cnt.ρs / base.ρf) := by
    have h1 : 0 < 1 - φ := sub_pos.mpr hφ.2
    have h2 : 0 ≤ φ * (cnt.ρs / base.ρf) :=
      mul_nonneg hφ.1 (div_nonneg hcnt.ρs_pos.le hbase.ρf_pos.le)
    linarith
  exact one_div_pos.mpr (mul_pos hp hr)

/-- The dimensionless energy diffusivity coefficient is strictly positive for positive Prandtl
number `pr`, `φ ∈ Set.Ico 0 1`, and positive fluid and nanoparticle parameters. -/
theorem energyDiffusivityCoeff_pos {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hbase : IsPositiveFluid base) (hcnt : IsPositiveNanoparticle cnt)
    {pr φ : ℝ} (hpr : 0 < pr) (hφ : φ ∈ Set.Ico 0 1) :
    0 < energyDiffusivityCoeff base cnt pr φ := by
  rw [energyDiffusivityCoeff_def]
  have hk : 0 < nanoThermalConductivity base cnt φ / base.kf :=
    div_pos (nanoThermalConductivity_pos hbase hcnt hφ) hbase.kf_pos
  have hc : 0 < nanoHeatCapacity base cnt φ / (base.ρf * base.cpF) :=
    div_pos (nanoHeatCapacity_pos hbase hcnt hφ) (mul_pos hbase.ρf_pos hbase.cpF_pos)
  exact mul_pos (one_div_pos.mpr hpr) (div_pos hk hc)

/-! ### 5. Dimensionless Bridge Identities -/

/-- Equivalence between `viscDensityRatioA1` and the ratio `(μ_{nf} / μ_f) / (ρ_{nf} / ρ_f)`
for nonvanishing base-fluid dynamic viscosity and density. -/
theorem viscDensityRatioA1_eq_ratio {base : BaseFluidSpec}
    (hμ : base.μf ≠ 0) (hρ : base.ρf ≠ 0) (cnt : NanoparticleSpec) (φ : ℝ) :
    viscDensityRatioA1 base cnt φ =
      (nanoDynamicViscosity base φ / base.μf) / (nanoDensity base cnt φ / base.ρf) := by
  rw [viscDensityRatioA1_def, nanoDynamicViscosity_def, nanoDensity_def]
  have hden : ((1 - φ) * base.ρf + φ * cnt.ρs) / base.ρf =
      1 - φ + φ * (cnt.ρs / base.ρf) := by
    rw [add_div, mul_div_cancel_right₀ _ hρ, mul_div_assoc]
  rw [hden, div_right_comm base.μf, div_self hμ, div_div]

/-- Equivalence between `viscDensityRatioA1` and the kinematic viscosity ratio `ν_{nf} / ν_f`
for nonvanishing base-fluid dynamic viscosity and density. -/
theorem viscDensityRatioA1_eq_kinematic_ratio {base : BaseFluidSpec}
    (hμ : base.μf ≠ 0) (hρ : base.ρf ≠ 0) (cnt : NanoparticleSpec) (φ : ℝ) :
    viscDensityRatioA1 base cnt φ =
      nanoKinematicViscosity base cnt φ / baseKinematicViscosity base := by
  rw [viscDensityRatioA1_eq_ratio hμ hρ cnt φ, nanoKinematicViscosity_def,
    baseKinematicViscosity_def]
  by_cases hd : nanoDensity base cnt φ = 0
  · simp [hd]
  · field_simp [hμ, hρ, hd]

/-- Simplified expression `Pr = μ_f C_{p,f} / K_f` for nonzero base-fluid density. -/
theorem basePrandtl_eq {base : BaseFluidSpec} (hρ : base.ρf ≠ 0) :
    basePrandtl base = base.μf * base.cpF / base.kf := by
  rw [basePrandtl_def, baseKinematicViscosity_def]
  field_simp [hρ]

/-- Verification that the `keroseneOilPr21` benchmark specification has Prandtl number `21`. -/
theorem basePrandtl_keroseneOilPr21 : basePrandtl keroseneOilPr21 = 21 := by
  rw [basePrandtl_eq (by norm_num [keroseneOilPr21_ρf])]
  norm_num [keroseneOilPr21_μf, keroseneOilPr21_cpF, keroseneOilPr21_kf]

/-- Equivalence between the dimensionless energy coefficient at `pr = basePrandtl base` and the
diffusivity-to-kinematic-viscosity ratio `α_{nf} / ν_f` for nonvanishing base-fluid
parameters. -/
theorem energyDiffusivityCoeff_eq_alpha_div_nu {base : BaseFluidSpec}
    (hμ : base.μf ≠ 0) (hρ : base.ρf ≠ 0) (hcp : base.cpF ≠ 0) (hkf : base.kf ≠ 0)
    (cnt : NanoparticleSpec) (φ : ℝ) :
    energyDiffusivityCoeff base cnt (basePrandtl base) φ =
      nanoThermalDiffusivity base cnt φ / baseKinematicViscosity base := by
  rw [energyDiffusivityCoeff_def, nanoThermalDiffusivity_def, basePrandtl_eq hρ,
    baseKinematicViscosity_def]
  by_cases hc : nanoHeatCapacity base cnt φ = 0
  · simp [hc]
  · field_simp [hμ, hρ, hcp, hkf, hc]

/-! ### 6. Strict Monotonicity in Volume Fraction -/

/-- Effective dynamic viscosity is strictly increasing on `Set.Ico 0 1` whenever `0 < base.μf`. -/
theorem nanoDynamicViscosity_strictMonoOn {base : BaseFluidSpec} (hμ : 0 < base.μf) :
    StrictMonoOn (nanoDynamicViscosity base) (Set.Ico 0 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  rw [nanoDynamicViscosity_def, nanoDynamicViscosity_def]
  have hsub_pos : 0 < 1 - φ₂ := sub_pos.mpr hφ₂.2
  have hsub_lt : 1 - φ₂ < 1 - φ₁ := sub_lt_sub_left hlt 1
  have hrpow_lt : (1 - φ₂) ^ (5 / 2 : ℝ) < (1 - φ₁) ^ (5 / 2 : ℝ) :=
    Real.rpow_lt_rpow hsub_pos.le hsub_lt (by norm_num)
  exact div_lt_div_of_pos_left hμ (Real.rpow_pos_of_pos hsub_pos _) hrpow_lt

/-- Exact factored difference formula for `nanoThermalConductivity` at two volume fractions
with nonvanishing denominators. -/
theorem nanoThermalConductivity_sub_eq {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    {φ₁ φ₂ : ℝ}
    (hden₁ : nanoThermalConductivityDenom base cnt φ₁ ≠ 0)
    (hden₂ : nanoThermalConductivityDenom base cnt φ₂ ≠ 0) :
    nanoThermalConductivity base cnt φ₂ - nanoThermalConductivity base cnt φ₁ =
      3 * base.kf * (cnt.ks + 2 * base.kf) * (cnt.ks - base.kf) * (φ₂ - φ₁) /
        (nanoThermalConductivityDenom base cnt φ₁ *
          nanoThermalConductivityDenom base cnt φ₂) := by
  rw [nanoThermalConductivity_def, nanoThermalConductivity_def, ← mul_sub,
    div_sub_div _ _ hden₂ hden₁, mul_div_assoc']
  congr 1
  · rw [nanoThermalConductivityDenom_def, nanoThermalConductivityDenom_def]
    ring
  · exact mul_comm _ _

/-- Effective thermal conductivity is strictly increasing on `Set.Ico 0 1` whenever
`0 < base.kf` and `base.kf < cnt.ks`. -/
theorem nanoThermalConductivity_strictMonoOn {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    (hkf : 0 < base.kf) (hks : base.kf < cnt.ks) :
    StrictMonoOn (nanoThermalConductivity base cnt) (Set.Ico 0 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  have hks_pos : 0 < cnt.ks := lt_trans hkf hks
  have hd₁ : 0 < nanoThermalConductivityDenom base cnt φ₁ :=
    nanoThermalConductivityDenom_pos_of_nonneg hkf hks_pos.le hφ₁
  have hd₂ : 0 < nanoThermalConductivityDenom base cnt φ₂ :=
    nanoThermalConductivityDenom_pos_of_nonneg hkf hks_pos.le hφ₂
  have hdiff :
      0 < nanoThermalConductivity base cnt φ₂ - nanoThermalConductivity base cnt φ₁ := by
    rw [nanoThermalConductivity_sub_eq hd₁.ne' hd₂.ne']
    have hnum : 0 < 3 * base.kf * (cnt.ks + 2 * base.kf) * (cnt.ks - base.kf) * (φ₂ - φ₁) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hkf) (by linarith))
        (sub_pos.mpr hks)) (sub_pos.mpr hlt)
    exact div_pos hnum (mul_pos hd₁ hd₂)
  linarith

/-- Adding nanoparticles with conductivity exceeding `base.kf` strictly increases the effective
thermal conductivity above `base.kf` for every `φ ∈ Set.Ioo 0 1`. -/
theorem nanoThermalConductivity_gt_base {base : BaseFluidSpec} {cnt : NanoparticleSpec}
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) (hkf : 0 < base.kf) (hks : base.kf < cnt.ks) :
    base.kf < nanoThermalConductivity base cnt φ := by
  have hzero : (0 : ℝ) ∈ Set.Ico 0 1 := ⟨le_rfl, one_pos⟩
  have hφ_ico : φ ∈ Set.Ico 0 1 := ⟨hφ.1.le, hφ.2⟩
  have hlt := nanoThermalConductivity_strictMonoOn hkf hks hzero hφ_ico hφ.1
  rwa [nanoThermalConductivity_zero (by linarith)] at hlt

/-! ### 7. SWCNT vs MWCNT Comparisons (`φ ∈ Set.Ioo 0 1`) -/

/-- Exact factored difference formula for `nanoThermalConductivity` comparing two nanoparticle
species at fixed volume fraction `φ`. -/
theorem nanoThermalConductivity_sub_cnt_eq {base : BaseFluidSpec}
    {cnt₁ cnt₂ : NanoparticleSpec} {φ : ℝ}
    (hden₁ : nanoThermalConductivityDenom base cnt₁ φ ≠ 0)
    (hden₂ : nanoThermalConductivityDenom base cnt₂ φ ≠ 0) :
    nanoThermalConductivity base cnt₂ φ - nanoThermalConductivity base cnt₁ φ =
      9 * φ * base.kf ^ 2 * (cnt₂.ks - cnt₁.ks) /
        (nanoThermalConductivityDenom base cnt₁ φ *
          nanoThermalConductivityDenom base cnt₂ φ) := by
  rw [nanoThermalConductivity_def, nanoThermalConductivity_def, ← mul_sub,
    div_sub_div _ _ hden₂ hden₁, mul_div_assoc']
  congr 1
  · rw [nanoThermalConductivityDenom_def, nanoThermalConductivityDenom_def]
    ring
  · exact mul_comm _ _

/-- For every `φ ∈ Set.Ioo 0 1`, an SWCNT nanofluid has strictly greater density than the
corresponding MWCNT nanofluid. -/
theorem nanoDensity_swcnt_gt_mwcnt (base : BaseFluidSpec) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) :
    nanoDensity base mwcntSpec φ < nanoDensity base swcntSpec φ := by
  rw [nanoDensity_def, nanoDensity_def, mwcntSpec_ρs, swcntSpec_ρs]
  linarith [hφ.1]

/-- For every `φ ∈ Set.Ioo 0 1` and positive base-fluid density, an SWCNT nanofluid has
strictly smaller viscosity-density ratio `viscDensityRatioA1` than an MWCNT nanofluid. -/
theorem viscDensityRatioA1_swcnt_lt_mwcnt {base : BaseFluidSpec} (hρ : 0 < base.ρf)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) :
    viscDensityRatioA1 base swcntSpec φ < viscDensityRatioA1 base mwcntSpec φ := by
  rw [viscDensityRatioA1_def, viscDensityRatioA1_def, swcntSpec_ρs, mwcntSpec_ρs]
  have hp : 0 < (1 - φ) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _
  have hm_fac : 0 < 1 - φ + φ * (1600 / base.ρf) := by
    have h1 : 0 < 1 - φ := sub_pos.mpr hφ.2
    have h2 : 0 < φ * (1600 / base.ρf) := mul_pos hφ.1 (div_pos (by norm_num) hρ)
    linarith
  have hfac_lt : 1 - φ + φ * (1600 / base.ρf) < 1 - φ + φ * (2600 / base.ρf) := by
    have hdiv : (1600 : ℝ) / base.ρf < 2600 / base.ρf :=
      div_lt_div_of_pos_right (by norm_num) hρ
    linarith [mul_lt_mul_of_pos_left hdiv hφ.1]
  exact one_div_lt_one_div_of_lt (mul_pos hp hm_fac) (mul_lt_mul_of_pos_left hfac_lt hp)

/-- For every `φ ∈ Set.Ioo 0 1` and positive base-fluid viscosity and density, an SWCNT
nanofluid has strictly smaller kinematic viscosity than an MWCNT nanofluid. -/
theorem nanoKinematicViscosity_swcnt_lt_mwcnt {base : BaseFluidSpec}
    (hμ : 0 < base.μf) (hρ : 0 < base.ρf) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) :
    nanoKinematicViscosity base swcntSpec φ < nanoKinematicViscosity base mwcntSpec φ := by
  rw [nanoKinematicViscosity_def, nanoKinematicViscosity_def]
  have hdyn : 0 < nanoDynamicViscosity base φ := by
    rw [nanoDynamicViscosity_def]
    exact div_pos hμ (Real.rpow_pos_of_pos (sub_pos.mpr hφ.2) _)
  have hmw : 0 < nanoDensity base mwcntSpec φ := by
    rw [nanoDensity_def, mwcntSpec_ρs]
    have h1 : 0 < (1 - φ) * base.ρf := mul_pos (sub_pos.mpr hφ.2) hρ
    have h2 : 0 < φ * 1600 := mul_pos hφ.1 (by norm_num)
    linarith
  exact div_lt_div_of_pos_left hdyn hmw (nanoDensity_swcnt_gt_mwcnt base hφ)

/-- For every `φ ∈ Set.Ioo 0 1` and positive base-fluid thermal conductivity, an SWCNT
nanofluid has strictly greater effective thermal conductivity than an MWCNT nanofluid. -/
theorem nanoThermalConductivity_swcnt_gt_mwcnt {base : BaseFluidSpec} (hkf : 0 < base.kf)
    {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) :
    nanoThermalConductivity base mwcntSpec φ < nanoThermalConductivity base swcntSpec φ := by
  have hφ_ico : φ ∈ Set.Ico 0 1 := ⟨hφ.1.le, hφ.2⟩
  have hdm : 0 < nanoThermalConductivityDenom base mwcntSpec φ :=
    nanoThermalConductivityDenom_pos_of_nonneg hkf (by norm_num [mwcntSpec_ks]) hφ_ico
  have hds : 0 < nanoThermalConductivityDenom base swcntSpec φ :=
    nanoThermalConductivityDenom_pos_of_nonneg hkf (by norm_num [swcntSpec_ks]) hφ_ico
  have hdiff :
      0 < nanoThermalConductivity base swcntSpec φ -
        nanoThermalConductivity base mwcntSpec φ := by
    rw [nanoThermalConductivity_sub_cnt_eq hdm.ne' hds.ne', swcntSpec_ks, mwcntSpec_ks]
    have hnum : 0 < 9 * φ * base.kf ^ 2 * (6600 - 3000) :=
      mul_pos (mul_pos (mul_pos (by norm_num) hφ.1) (sq_pos_of_pos hkf)) (by norm_num)
    exact div_pos hnum (mul_pos hdm hds)
  linarith

/-- For every `φ ∈ Set.Ioo 0 1`, an SWCNT nanofluid has strictly smaller volumetric heat
capacity than the corresponding MWCNT nanofluid. -/
theorem nanoHeatCapacity_swcnt_lt_mwcnt (base : BaseFluidSpec) {φ : ℝ} (hφ : φ ∈ Set.Ioo 0 1) :
    nanoHeatCapacity base swcntSpec φ < nanoHeatCapacity base mwcntSpec φ := by
  rw [nanoHeatCapacity_def, nanoHeatCapacity_def, swcntSpec_ρs, swcntSpec_cpS,
    mwcntSpec_ρs, mwcntSpec_cpS]
  linarith [hφ.1]

/-- For every `φ ∈ Set.Ioo 0 1`, positive Prandtl number `pr`, and positive base-fluid density,
heat capacity, and thermal conductivity, an SWCNT nanofluid has strictly greater dimensionless
energy diffusivity coefficient than an MWCNT nanofluid. -/
theorem energyDiffusivityCoeff_swcnt_gt_mwcnt {base : BaseFluidSpec}
    (hρ : 0 < base.ρf) (hcp : 0 < base.cpF) (hkf : 0 < base.kf)
    {pr φ : ℝ} (hpr : 0 < pr) (hφ : φ ∈ Set.Ioo 0 1) :
    energyDiffusivityCoeff base mwcntSpec pr φ <
      energyDiffusivityCoeff base swcntSpec pr φ := by
  rw [energyDiffusivityCoeff_def, energyDiffusivityCoeff_def]
  have hφ_ico : φ ∈ Set.Ico 0 1 := ⟨hφ.1.le, hφ.2⟩
  have hdm : 0 < nanoThermalConductivityDenom base mwcntSpec φ :=
    nanoThermalConductivityDenom_pos_of_nonneg hkf (by norm_num [mwcntSpec_ks]) hφ_ico
  have hkm_pos : 0 < nanoThermalConductivity base mwcntSpec φ := by
    rw [nanoThermalConductivity_def, nanoThermalConductivityNum_eq_convex, mwcntSpec_ks]
    have h1 : 0 < (1 + 2 * φ) * 3000 := mul_pos (by linarith [hφ.1]) (by norm_num)
    have h2 : 0 < 2 * (1 - φ) * base.kf := mul_pos (mul_pos two_pos (sub_pos.mpr hφ.2)) hkf
    exact mul_pos hkf (div_pos (by linarith) hdm)
  have hcs_pos : 0 < nanoHeatCapacity base swcntSpec φ := by
    rw [nanoHeatCapacity_def, swcntSpec_ρs, swcntSpec_cpS]
    have h1 : 0 < (1 - φ) * (base.ρf * base.cpF) :=
      mul_pos (sub_pos.mpr hφ.2) (mul_pos hρ hcp)
    have h2 : 0 < φ * (2600 * 425) := mul_pos hφ.1 (by norm_num)
    linarith
  have hk_lt : nanoThermalConductivity base mwcntSpec φ / base.kf <
      nanoThermalConductivity base swcntSpec φ / base.kf :=
    div_lt_div_of_pos_right (nanoThermalConductivity_swcnt_gt_mwcnt hkf hφ) hkf
  have hks_pos : 0 < nanoThermalConductivity base swcntSpec φ / base.kf :=
    (div_pos hkm_pos hkf).trans hk_lt
  have hc_lt : nanoHeatCapacity base swcntSpec φ / (base.ρf * base.cpF) <
      nanoHeatCapacity base mwcntSpec φ / (base.ρf * base.cpF) :=
    div_lt_div_of_pos_right (nanoHeatCapacity_swcnt_lt_mwcnt base hφ) (mul_pos hρ hcp)
  have hratio_lt :
      (nanoThermalConductivity base mwcntSpec φ / base.kf) /
        (nanoHeatCapacity base mwcntSpec φ / (base.ρf * base.cpF)) <
      (nanoThermalConductivity base swcntSpec φ / base.kf) /
        (nanoHeatCapacity base swcntSpec φ / (base.ρf * base.cpF)) :=
    div_lt_div₀ hk_lt hc_lt.le hks_pos.le (div_pos hcs_pos (mul_pos hρ hcp))
  exact mul_lt_mul_of_pos_left hratio_lt (one_div_pos.mpr hpr)

end Papers.arxiv_2211_04028

end
