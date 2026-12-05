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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Thermodynamics
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Distribution Functions, Macroscopic Moments, Relaxation Laws, and ES-BGK Distributions

Formalizes Section 3 (`sec:dist_funct`) and Section 4.1 (`subsec:construct`) of Mathiaud,
Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).

## Main declarations

- Kinetic phase-space integral and moments (Section 3.1–3.2): `kineticIntegral`,
  `HasKineticIntegrals`, `massDensity`, `momentumDensity`, `bulkVelocity`,
  `specificInternalEnergy`, `specificTrEnergy`, `specificRotEnergy`, `specificVibEnergy`,
  `totalEnergyDensity`, `pressureTensor`, `tempTensor`, `heatFlux`, `trTemp`, `rotTemp`,
  `vibTemp`, `eqTemp`, `specificInternalEnergy_eq_add`, `trace_tempTensor`.
- Macroscopic Jeans / Landau–Teller relaxation and VSS/VHS/HS collision times (Section 3.3–3.4):
  `IsJeansLandauTellerRelaxation`, `jeansLandauTeller_tr_rate`, `vssCollisionTime`,
  `vhsCollisionTime`, `hsCollisionTime`, `vhsCollisionTime_eq_vss`, `hsCollisionTime_eq_vhs`.
- Local Maxwellian and ES-BGK Gaussian distributions and operator (Section 4.1):
  `esbgkGaussianTr`, `esbgkGaussianRot`, `esbgkGaussianVib`, `esbgkGaussianParam`,
  `localMaxwellianParam`, `relaxationEnergyRot`, `relaxationEnergyVib`, `relaxationEnergyTr`,
  `relaxationTempRot`, `relaxationTempVib`, `relaxationTempTr`, `relaxationTensorPi`,
  `esbgkRelaxationTime`, `esbgkTarget`, `esbgkCollisionOp`, `integral_esbgkGaussianTr`,
  `integral_coord_esbgkGaussianTr`, `integral_vel_esbgkGaussianTr`,
  `integral_outer_esbgkGaussianTr`, `integral_kineticEnergy_esbgkGaussianTr`,
  `integral_esbgkGaussianRot`, `integral_energy_esbgkGaussianRot`, `tsum_esbgkGaussianVib`,
  `tsum_energy_esbgkGaussianVib`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  , , , ,
  , , , ,
  , , , ,
  , , , ,
  , , , ,
  , , , ,
  , , , ,
  , , .

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Phase-Space Integral, Integrability, and Macroscopic Moments (Section 3.1–3.2) -/

/-- Velocity-rotational-vibrational phase-space integral
`⟨φ⟩_{v,ε,i} = ∑'_{i=0}^∞ ∫_{v ∈ ℝ³} ∫_{ε ∈ (0, ∞)} φ(v, ε, i) dε dv` (Section 3.1). -/
def kineticIntegral (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  ∑' i : ℕ, ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ε in Ioi (0 : ℝ), φ v ε i

theorem kineticIntegral_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    kineticIntegral φ =
      ∑' i : ℕ, ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ε in Ioi (0 : ℝ), φ v ε i := by rfl

@[simp, grind =]
theorem kineticIntegral_apply (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    kineticIntegral φ =
      ∑' i : ℕ, ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ε in Ioi (0 : ℝ), φ v ε i := by rfl

/-- Iterated integrability and summability of `φ(v, ε, i)` ensuring linearity of
`kineticIntegral` (Section 3.1 and Eq. `eq-setX`). -/
structure HasKineticIntegrals (φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : Prop where
  /-- Rotational integrability on `(0, ∞)` for every `(v, i)`. -/
  rot_integrable : ∀ (i : ℕ) (v : EuclideanSpace ℝ (Fin 3)),
    IntegrableOn (fun ε ↦ φ v ε i) (Ioi 0)
  /-- Velocity integrability on `ℝ³` for every `i`. -/
  vel_integrable : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), φ v ε i)
  /-- Vibrational summability over `i ∈ ℕ`. -/
  vib_summable : Summable (fun i : ℕ ↦ ∫ v : EuclideanSpace ℝ (Fin 3), ∫ ε in Ioi (0 : ℝ), φ v ε i)

theorem HasKineticIntegrals.const_mul {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ) (c : ℝ) :
    HasKineticIntegrals (fun v ε i ↦ c * φ v ε i) where
  rot_integrable i v := (hφ.rot_integrable i v).const_mul c
  vel_integrable i := by
    simp_rw [integral_const_mul]
    exact (hφ.vel_integrable i).const_mul c
  vib_summable := by
    simp_rw [integral_const_mul]
    exact hφ.vib_summable.mul_left c

theorem HasKineticIntegrals.add {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ) (hψ : HasKineticIntegrals ψ) :
    HasKineticIntegrals (fun v ε i ↦ φ v ε i + ψ v ε i) where
  rot_integrable i v := (hφ.rot_integrable i v).add (hψ.rot_integrable i v)
  vel_integrable i := by
    have h1 : (fun v ↦ ∫ ε in Ioi (0 : ℝ), (φ v ε i + ψ v ε i)) =
        fun v ↦ (∫ ε in Ioi (0 : ℝ), φ v ε i) + (∫ ε in Ioi (0 : ℝ), ψ v ε i) := by
      ext v; exact integral_add (hφ.rot_integrable i v) (hψ.rot_integrable i v)
    rw [h1]
    exact (hφ.vel_integrable i).add (hψ.vel_integrable i)
  vib_summable := by
    have h1 : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ), (φ v ε i + ψ v ε i)) =
        fun i : ℕ ↦ (∫ v, ∫ ε in Ioi (0 : ℝ), φ v ε i) +
          (∫ v, ∫ ε in Ioi (0 : ℝ), ψ v ε i) := by
      ext i
      simp_rw [fun v ↦ integral_add (hφ.rot_integrable i v) (hψ.rot_integrable i v)]
      exact integral_add (hφ.vel_integrable i) (hψ.vel_integrable i)
    rw [h1]
    exact hφ.vib_summable.add hψ.vib_summable

theorem HasKineticIntegrals.sub {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ) (hψ : HasKineticIntegrals ψ) :
    HasKineticIntegrals (fun v ε i ↦ φ v ε i - ψ v ε i) where
  rot_integrable i v := (hφ.rot_integrable i v).sub (hψ.rot_integrable i v)
  vel_integrable i := by
    have h1 : (fun v ↦ ∫ ε in Ioi (0 : ℝ), (φ v ε i - ψ v ε i)) =
        fun v ↦ (∫ ε in Ioi (0 : ℝ), φ v ε i) - (∫ ε in Ioi (0 : ℝ), ψ v ε i) := by
      ext v; exact integral_sub (hφ.rot_integrable i v) (hψ.rot_integrable i v)
    rw [h1]
    exact (hφ.vel_integrable i).sub (hψ.vel_integrable i)
  vib_summable := by
    have h1 : (fun i : ℕ ↦ ∫ v, ∫ ε in Ioi (0 : ℝ), (φ v ε i - ψ v ε i)) =
        fun i : ℕ ↦ (∫ v, ∫ ε in Ioi (0 : ℝ), φ v ε i) -
          (∫ v, ∫ ε in Ioi (0 : ℝ), ψ v ε i) := by
      ext i
      simp_rw [fun v ↦ integral_sub (hφ.rot_integrable i v) (hψ.rot_integrable i v)]
      exact integral_sub (hφ.vel_integrable i) (hψ.vel_integrable i)
    rw [h1]
    exact hφ.vib_summable.sub hψ.vib_summable

theorem kineticIntegral_const_mul {φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ} (c : ℝ) :
    kineticIntegral (fun v ε i ↦ c * φ v ε i) = c * kineticIntegral φ := by
  rw [kineticIntegral_apply, kineticIntegral_apply]
  simp_rw [integral_const_mul]
  exact tsum_mul_left

theorem kineticIntegral_add {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ) (hψ : HasKineticIntegrals ψ) :
    kineticIntegral (fun v ε i ↦ φ v ε i + ψ v ε i) =
      kineticIntegral φ + kineticIntegral ψ := by
  rw [kineticIntegral_apply, kineticIntegral_apply, kineticIntegral_apply]
  simp_rw [fun i v ↦ integral_add (hφ.rot_integrable i v) (hψ.rot_integrable i v),
    fun i ↦ integral_add (hφ.vel_integrable i) (hψ.vel_integrable i)]
  exact hφ.vib_summable.tsum_add hψ.vib_summable

theorem kineticIntegral_sub {φ ψ : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hφ : HasKineticIntegrals φ) (hψ : HasKineticIntegrals ψ) :
    kineticIntegral (fun v ε i ↦ φ v ε i - ψ v ε i) =
      kineticIntegral φ - kineticIntegral ψ := by
  rw [kineticIntegral_apply, kineticIntegral_apply, kineticIntegral_apply]
  simp_rw [fun i v ↦ integral_sub (hφ.rot_integrable i v) (hψ.rot_integrable i v),
    fun i ↦ integral_sub (hφ.vel_integrable i) (hψ.vel_integrable i)]
  exact hφ.vib_summable.tsum_sub hψ.vib_summable

/-- Macroscopic mass density `ρ(f) = ⟨f⟩_{v,ε,i}` (Eq. `eq-mtsf`). -/
def massDensity (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  kineticIntegral f

theorem massDensity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    massDensity f = kineticIntegral f := by rfl

@[simp, grind =]
theorem massDensity_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    massDensity f = kineticIntegral f := by rfl

/-- Macroscopic momentum density `(ρ u)(f)_a = ⟨v_a f⟩_{v,ε,i}` (Eq. `eq-mtsf`). -/
def momentumDensity (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ kineticIntegral (fun v ε i ↦ v a * f v ε i)

theorem momentumDensity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    momentumDensity f = WithLp.toLp 2 fun a ↦ kineticIntegral (fun v ε i ↦ v a * f v ε i) := by
  rfl

@[simp, grind =]
theorem momentumDensity_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (a : Fin 3) :
    momentumDensity f a = kineticIntegral (fun v ε i ↦ v a * f v ε i) := by rfl

/-- Macroscopic bulk velocity `u(f) = ρ(f)⁻¹ • (ρ u)(f)` (Eq. `eq-mtsf`). -/
def bulkVelocity (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (massDensity f)⁻¹ • momentumDensity f

theorem bulkVelocity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    bulkVelocity f = (massDensity f)⁻¹ • momentumDensity f := by rfl

@[simp, grind =]
theorem bulkVelocity_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (a : Fin 3) :
    bulkVelocity f a = (massDensity f)⁻¹ * momentumDensity f a := by rfl

/-- Translational specific internal energy `E_{tr}(f) = ρ⁻¹ ⟨(1/2)|v - u|² f⟩_{v,ε,i}`
(Eq. `eq-Etrrotvib`). -/
def specificTrEnergy (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  (massDensity f)⁻¹ *
    kineticIntegral (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i)

@[simp, grind =]
theorem specificTrEnergy_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    specificTrEnergy f = (massDensity f)⁻¹ *
      kineticIntegral (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i) := by rfl

/-- Rotational specific internal energy `E_{rot}(f) = ρ⁻¹ ⟨ε f⟩_{v,ε,i}` (Eq. `eq-Etrrotvib`). -/
def specificRotEnergy (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  (massDensity f)⁻¹ * kineticIntegral (fun v ε i ↦ ε * f v ε i)

@[simp, grind =]
theorem specificRotEnergy_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    specificRotEnergy f = (massDensity f)⁻¹ * kineticIntegral (fun v ε i ↦ ε * f v ε i) := by rfl

/-- Vibrational specific internal energy `E_{vib}(f) = ρ⁻¹ ⟨i R T₀ f⟩_{v,ε,i}`
(Eq. `eq-Etrrotvib`). -/
def specificVibEnergy (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  (massDensity f)⁻¹ * kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i)

@[simp, grind =]
theorem specificVibEnergy_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    specificVibEnergy R T₀ f =
      (massDensity f)⁻¹ * kineticIntegral (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i) := by rfl

/-- Specific total internal energy
`E(f) = ρ⁻¹ ⟨((1/2)|v - u|² + ε + i R T₀) f⟩_{v,ε,i}` (Eq. `eq-mtsf`). -/
def specificInternalEnergy (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  (massDensity f)⁻¹ *
    kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i)

@[simp, grind =]
theorem specificInternalEnergy_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    specificInternalEnergy R T₀ f = (massDensity f)⁻¹ *
      kineticIntegral (fun v ε i ↦
        ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by rfl

/-- Additive decomposition `E(f) = E_{tr}(f) + E_{rot}(f) + E_{vib}(f)` (Eq. `eq-EEtrErotEvib`). -/
theorem specificInternalEnergy_eq_add {R T₀ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (htr : HasKineticIntegrals (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i))
    (hrot : HasKineticIntegrals (fun v ε i ↦ ε * f v ε i))
    (hvib : HasKineticIntegrals (fun v ε i ↦ (i : ℝ) * R * T₀ * f v ε i)) :
    specificInternalEnergy R T₀ f =
      specificTrEnergy f + specificRotEnergy f + specificVibEnergy R T₀ f := by
  simp only [specificInternalEnergy_apply, specificTrEnergy_apply, specificRotEnergy_apply,
    specificVibEnergy_apply]
  have hfn : (fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) =
      fun (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) ↦
        ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i + ε * f v ε i) +
          (i : ℝ) * R * T₀ * f v ε i := by
    ext v ε i; ring
  rw [hfn, kineticIntegral_add (htr.add hrot) hvib, kineticIntegral_add htr hrot]
  ring

/-- Total energy density `ℰ(f) = ⟨((1/2)|v|² + ε + i R T₀) f⟩_{v,ε,i}` (Section 5, line 1286). -/
def totalEnergyDensity (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i)

@[simp, grind =]
theorem totalEnergyDensity_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    totalEnergyDensity R T₀ f =
      kineticIntegral (fun v ε i ↦ ((1 / 2) * ‖v‖ ^ 2 + ε + (i : ℝ) * R * T₀) * f v ε i) := by rfl

/-- Pressure tensor `P(f)_{a,b} = ⟨(v_a - u_a)(v_b - u_b) f⟩_{v,ε,i}` (Eq. `eq-Theta_q`). -/
def pressureTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    kineticIntegral (fun v ε i ↦ (v a - bulkVelocity f a) * (v b - bulkVelocity f b) * f v ε i)

@[simp, grind =]
theorem pressureTensor_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (a b : Fin 3) :
    pressureTensor f a b =
      kineticIntegral (fun v ε i ↦
        (v a - bulkVelocity f a) * (v b - bulkVelocity f b) * f v ε i) := by rfl

/-- Directional temperature covariance tensor `Θ(f) = ρ(f)⁻¹ • P(f)` (Eq. `eq-Theta_q`). -/
def tempTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (massDensity f)⁻¹ • pressureTensor f

@[simp, grind =]
theorem tempTensor_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (a b : Fin 3) :
    tempTensor f a b = (massDensity f)⁻¹ * pressureTensor f a b := by rfl

/-- Heat flux vector `q(f)_a = ⟨((1/2)|v - u|² + ε + i R T₀)(v_a - u_a) f⟩_{v,ε,i}`
(Eq. `eq-Theta_q`). -/
def heatFlux (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ kineticIntegral (fun v ε i ↦
    ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
      (v a - bulkVelocity f a) * f v ε i)

@[simp, grind =]
theorem heatFlux_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) (a : Fin 3) :
    heatFlux R T₀ f a = kineticIntegral (fun v ε i ↦
      ((1 / 2) * ‖v - bulkVelocity f‖ ^ 2 + ε + (i : ℝ) * R * T₀) *
        (v a - bulkVelocity f a) * f v ε i) := by rfl

/-- Translational temperature `T_{tr}(f) = e_{tr}^{-1}(E_{tr}(f))` (Eq. `eq-T_tr_rot_vib`). -/
def trTemp (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  eTrInv R (specificTrEnergy f)

@[simp, grind =]
theorem trTemp_apply (R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    trTemp R f = eTrInv R (specificTrEnergy f) := by rfl

/-- Rotational temperature `T_{rot}(f) = e_{rot}^{-1}(E_{rot}(f))` (Eq. `eq-T_tr_rot_vib`). -/
def rotTemp (δ R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  eRotInv δ R (specificRotEnergy f)

@[simp, grind =]
theorem rotTemp_apply (δ R : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    rotTemp δ R f = eRotInv δ R (specificRotEnergy f) := by rfl

/-- Vibrational temperature `T_{vib}(f) = e_{vib}^{-1}(E_{vib}(f))` (Eq. `eq-T_tr_rot_vib`). -/
def vibTemp (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  eVibInv R T₀ (specificVibEnergy R T₀ f)

@[simp, grind =]
theorem vibTemp_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    vibTemp R T₀ f = eVibInv R T₀ (specificVibEnergy R T₀ f) := by rfl

/-- Overall equilibrium temperature `T_{eq}(f) = e^{-1}(E(f))` (Eq. `eq-Teq`). -/
def eqTemp (δ R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) : ℝ :=
  eTotInv δ R T₀ (specificInternalEnergy R T₀ f)

@[simp, grind =]
theorem eqTemp_apply (δ R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    eqTemp δ R T₀ f = eTotInv δ R T₀ (specificInternalEnergy R T₀ f) := by rfl

/-- Trace identity `Trace(Θ(f)) = 3 R T_{tr}(f)` (Section 3.2 and Proposition `pipositive`). -/
theorem trace_tempTensor {R : ℝ} (hR : R ≠ 0) {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hcoord : ∀ a : Fin 3, HasKineticIntegrals
      (fun v ε i ↦ (v a - bulkVelocity f a) * (v a - bulkVelocity f a) * f v ε i)) :
    (tempTensor f).trace = 3 * R * trTemp R f := by
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [trTemp_apply, eTrInv_apply, specificTrEnergy_apply]
  have hsum :
      kineticIntegral (fun v ε i ↦ (v 0 - bulkVelocity f 0) * (v 0 - bulkVelocity f 0) * f v ε i) +
      kineticIntegral (fun v ε i ↦ (v 1 - bulkVelocity f 1) * (v 1 - bulkVelocity f 1) * f v ε i) +
      kineticIntegral (fun v ε i ↦ (v 2 - bulkVelocity f 2) * (v 2 - bulkVelocity f 2) * f v ε i) =
      kineticIntegral (fun v ε i ↦ ‖v - bulkVelocity f‖ ^ 2 * f v ε i) := by
    rw [← kineticIntegral_add (hcoord 0) (hcoord 1),
      ← kineticIntegral_add ((hcoord 0).add (hcoord 1)) (hcoord 2)]
    congr 1
    ext v ε i
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply]
    ring
  have hhalf : kineticIntegral (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i) =
      (1 / 2) * kineticIntegral (fun v ε i ↦ ‖v - bulkVelocity f‖ ^ 2 * f v ε i) := by
    rw [← kineticIntegral_const_mul]
    congr 1; ext v ε i; ring
  calc
    tempTensor f 0 0 + tempTensor f 1 1 + tempTensor f 2 2
      = (massDensity f)⁻¹ * (
          kineticIntegral
            (fun v ε i ↦ (v 0 - bulkVelocity f 0) * (v 0 - bulkVelocity f 0) * f v ε i) +
          kineticIntegral
            (fun v ε i ↦ (v 1 - bulkVelocity f 1) * (v 1 - bulkVelocity f 1) * f v ε i) +
          kineticIntegral
            (fun v ε i ↦ (v 2 - bulkVelocity f 2) * (v 2 - bulkVelocity f 2) * f v ε i)) := by
        simp only [tempTensor_apply, pressureTensor_apply]; ring
    _ = (massDensity f)⁻¹ * kineticIntegral (fun v ε i ↦ ‖v - bulkVelocity f‖ ^ 2 * f v ε i) := by
        rw [hsum]
    _ = 3 * R * (2 / (3 * R) * ((massDensity f)⁻¹ *
          ((1 / 2) * kineticIntegral (fun v ε i ↦ ‖v - bulkVelocity f‖ ^ 2 * f v ε i)))) := by
        field_simp [hR]
    _ = 3 * R * (2 / (3 * R) * ((massDensity f)⁻¹ *
          kineticIntegral (fun v ε i ↦ (1 / 2) * ‖v - bulkVelocity f‖ ^ 2 * f v ε i))) := by
        rw [hhalf]

/-! ### 2. Macroscopic Relaxation Phenomena and Collision Time Models (Section 3.3–3.4) -/

/-- Macroscopic Jeans and Landau–Teller internal energy relaxation coupled with conservation of
total specific energy (Eqs. `eq-LTerot`, `eq-LTevib`, `eq-LTetr`). -/
structure IsJeansLandauTellerRelaxation (δ R T₀ Zrot Zvib τc : ℝ)
    (Ttr Trot Tvib : ℝ → ℝ) (t : ℝ) : Prop where
  /-- Jeans rotational relaxation rate. -/
  rot_rate : HasDerivAt (fun s ↦ eRot δ R (Trot s))
    ((eRot δ R (Ttr t) - eRot δ R (Trot t)) / (Zrot * τc)) t
  /-- Landau–Teller vibrational relaxation rate. -/
  vib_rate : HasDerivAt (fun s ↦ eVib R T₀ (Tvib s))
    ((eVib R T₀ (Ttr t) - eVib R T₀ (Tvib t)) / (Zvib * τc)) t
  /-- Conservation of total specific energy. -/
  total_energy_const : HasDerivAt
    (fun s ↦ eTr R (Ttr s) + eRot δ R (Trot s) + eVib R T₀ (Tvib s)) 0 t

/-- Translational energy relaxation rate deduced from Jeans, Landau–Teller, and total energy
conservation (Eq. `eq-LTetr`). -/
theorem jeansLandauTeller_tr_rate {δ R T₀ Zrot Zvib τc : ℝ} {Ttr Trot Tvib : ℝ → ℝ} {t : ℝ}
    (h : IsJeansLandauTellerRelaxation δ R T₀ Zrot Zvib τc Ttr Trot Tvib t) :
    HasDerivAt (fun s ↦ eTr R (Ttr s))
      (-(eRot δ R (Ttr t) - eRot δ R (Trot t)) / (Zrot * τc) -
        (eVib R T₀ (Ttr t) - eVib R T₀ (Tvib t)) / (Zvib * τc)) t := by
  have hsum := h.rot_rate.add h.vib_rate
  have hsub := h.total_energy_const.sub hsum
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp; ring
  · ring

/-- Variable Soft Sphere (VSS) mean collision time `τ_C^{VSS}` (Eq. `eq-taucvss`). -/
def vssCollisionTime (α ω τ Pr : ℝ) : ℝ :=
  (α * (5 - 2 * ω) * (7 - 2 * ω)) / (5 * (α + 1) * (α + 2)) * τ * Pr

@[simp, grind =]
theorem vssCollisionTime_apply (α ω τ Pr : ℝ) :
    vssCollisionTime α ω τ Pr =
      (α * (5 - 2 * ω) * (7 - 2 * ω)) / (5 * (α + 1) * (α + 2)) * τ * Pr := by rfl

/-- Variable Hard Sphere (VHS) mean collision time `τ_C^{VHS}` (Section 3.4, line 484). -/
def vhsCollisionTime (ω τ Pr : ℝ) : ℝ :=
  ((5 - 2 * ω) * (7 - 2 * ω)) / 30 * τ * Pr

@[simp, grind =]
theorem vhsCollisionTime_apply (ω τ Pr : ℝ) :
    vhsCollisionTime ω τ Pr = ((5 - 2 * ω) * (7 - 2 * ω)) / 30 * τ * Pr := by rfl

/-- Hard Sphere (HS) mean collision time `τ_C^{HS} = (4/5) τ Pr` (Section 3.4, line 488). -/
def hsCollisionTime (τ Pr : ℝ) : ℝ := (4 / 5) * τ * Pr

@[simp, grind =]
theorem hsCollisionTime_apply (τ Pr : ℝ) :
    hsCollisionTime τ Pr = (4 / 5) * τ * Pr := by rfl

/-- VHS collision time is recovered from VSS at `α = 1` (Section 3.4). -/
theorem vhsCollisionTime_eq_vss (ω τ Pr : ℝ) :
    vhsCollisionTime ω τ Pr = vssCollisionTime 1 ω τ Pr := by
  rw [vhsCollisionTime_apply, vssCollisionTime_apply]
  ring

/-- HS collision time is recovered from VHS at `ω = 1 / 2` (Section 3.4). -/
theorem hsCollisionTime_eq_vhs (τ Pr : ℝ) :
    hsCollisionTime τ Pr = vhsCollisionTime (1 / 2) τ Pr := by
  rw [hsCollisionTime_apply, vhsCollisionTime_apply]
  ring

/-! ### 3. ES-BGK Gaussian Distributions, Relaxation Variables, and Integral Identities -/

/-- Translational ES-BGK anisotropic Gaussian distribution
`𝒢_{tr}[ρ, u, Pi](v) = ρ / √(det(2 π Pi)) exp(-(1/2) ⟨v - u, Pi⁻¹ (v - u)⟩)`
(Eq. `eq-Gaussalpha`). -/
def esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Pi : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ρ * TauCeti.Probability.multivariateGaussianPDFReal u Pi v

theorem esbgkGaussianTr_def (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Pi : Matrix (Fin 3) (Fin 3) ℝ) :
    esbgkGaussianTr ρ u Pi =
      fun v ↦ ρ * TauCeti.Probability.multivariateGaussianPDFReal u Pi v := by
  rfl

@[simp, grind =]
theorem esbgkGaussianTr_apply (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Pi : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    esbgkGaussianTr ρ u Pi v = ρ * TauCeti.Probability.multivariateGaussianPDFReal u Pi v := by rfl

/-- Equivalence between `esbgkGaussianTr` and the explicit formula
`ρ / √(det(2 π Pi)) exp(-(1/2) (v - u)^T Pi⁻¹ (v - u))` for positive-definite `Pi`
(Eq. `eq-Gaussalpha`). -/
theorem esbgkGaussianTr_eq_formula (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) (v : EuclideanSpace ℝ (Fin 3)) :
    esbgkGaussianTr ρ u Pi v =
      (ρ / Real.sqrt (((2 * Real.pi) • Pi).det)) *
        Real.exp (-(1 / 2) * ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫) := by
  rw [esbgkGaussianTr_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have hdet_pos : 0 < Pi.det := hPi.det_pos
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt : Real.sqrt ((2 * Real.pi) ^ 3 * Pi.det) =
      (2 * Real.pi) ^ ((3 : ℝ) / 2) * Pi.det ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity), ← Real.rpow_natCast (2 * Real.pi) 3,
      Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h2pi_pos.le]
    norm_num
  have hrpow1 : (2 * Real.pi) ^ (-(3 : ℕ) / 2 : ℝ) =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℕ) / 2 = -((3 : ℝ) / 2) by norm_num, Real.rpow_neg h2pi_pos.le]
  have hrpow2 : Pi.det ^ (-(1 : ℝ) / 2) = (Pi.det ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hdet_pos.le]
  rw [hsqrt, hrpow1, hrpow2]
  have hexp : -⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ / 2 =
      -(1 / 2) * ⟪v - u, Pi⁻¹.toEuclideanLin (v - u)⟫ := by ring
  rw [hexp]
  field_simp [(Real.rpow_pos_of_pos h2pi_pos _).ne', (Real.rpow_pos_of_pos hdet_pos _).ne']

/-- Rotational Gamma distribution
`𝒢_{rot}[T](ε) = (1 / Γ(δ/2)) / (R T)^{δ/2} ε^{(δ-2)/2} exp(-ε / (R T))` on `ε > 0`
(Eq. `eq-Gaussalpha`). -/
def esbgkGaussianRot (δ R T ε : ℝ) : ℝ :=
  if 0 < ε then
    (1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2) * ε ^ ((δ - 2) / 2) * Real.exp (-ε / (R * T))
  else 0

theorem esbgkGaussianRot_def (δ R T ε : ℝ) :
    esbgkGaussianRot δ R T ε =
      if 0 < ε then
        (1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2) * ε ^ ((δ - 2) / 2) *
          Real.exp (-ε / (R * T))
      else 0 := by rfl

@[simp, grind =]
theorem esbgkGaussianRot_of_pos {δ R T ε : ℝ} (hε : 0 < ε) :
    esbgkGaussianRot δ R T ε =
      (1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2) * ε ^ ((δ - 2) / 2) *
        Real.exp (-ε / (R * T)) := by
  unfold esbgkGaussianRot
  exact ite_eq_left_iff.mpr fun h ↦ (h hε).elim

/-- Vibrational geometric distribution
`𝒢_{vib}[T₀, T](i) = (1 - exp(-T₀ / T)) exp(-i T₀ / T)` (Eq. `eq-Gaussalpha`). -/
def esbgkGaussianVib (T₀ T : ℝ) (i : ℕ) : ℝ :=
  (1 - Real.exp (-T₀ / T)) * Real.exp (-(i : ℝ) * (T₀ / T))

theorem esbgkGaussianVib_def (T₀ T : ℝ) (i : ℕ) :
    esbgkGaussianVib T₀ T i =
      (1 - Real.exp (-T₀ / T)) * Real.exp (-(i : ℝ) * (T₀ / T)) := by rfl

@[simp, grind =]
theorem esbgkGaussianVib_apply (T₀ T : ℝ) (i : ℕ) :
    esbgkGaussianVib T₀ T i =
      (1 - Real.exp (-T₀ / T)) * Real.exp (-(i : ℝ) * (T₀ / T)) := by rfl

/-- Full factored ES-BGK target Gaussian `𝒢(v, ε, i) = 𝒢_{tr}(v) 𝒢_{rot}(ε) 𝒢_{vib}(i)`
(Eq. `eq-Gaussalpha`). -/
def esbgkGaussianParam (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Pi : Matrix (Fin 3) (Fin 3) ℝ) (TrotRel TvibRel : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε * esbgkGaussianVib T₀ TvibRel i

@[simp, grind =]
theorem esbgkGaussianParam_apply (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    (Pi : Matrix (Fin 3) (Fin 3) ℝ) (TrotRel TvibRel : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    esbgkGaussianParam δ R T₀ ρ u Pi TrotRel TvibRel v ε i =
      esbgkGaussianTr ρ u Pi v * esbgkGaussianRot δ R TrotRel ε *
        esbgkGaussianVib T₀ TvibRel i := by
  rfl

/-- Local Maxwellian distribution `ℳ[ρ, u, T_{eq}]` as the isotropic equilibrium specialization
`Pi = R T_{eq} I`, `T_{rot}^{rel} = T_{vib}^{rel} = T_{eq}` (Eq. `eq-Mf`). -/
def localMaxwellianParam (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  esbgkGaussianParam δ R T₀ ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) Teq Teq v ε i

@[simp, grind =]
theorem localMaxwellianParam_apply (δ R T₀ ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    localMaxwellianParam δ R T₀ ρ u Teq v ε i =
      esbgkGaussianParam δ R T₀ ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) Teq Teq v ε i := by
  rfl

/-- Integral of `𝒢_{tr}` over `ℝ³` equals `ρ` (Eq. `eq-intGtr`, part 1). -/
theorem integral_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) :
    ∫ v, esbgkGaussianTr ρ u Pi v = ρ := by
  simp_rw [esbgkGaussianTr_apply]
  rw [integral_const_mul]
  have hprob : ∫ v, TauCeti.Probability.multivariateGaussianPDFReal u Pi v = 1 := by
    have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
    have huniv : (multivariateGaussian u Pi) Set.univ = 1 := measure_univ
    rw [hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    have hnn := fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg u Pi x
    have hmeas := TauCeti.Probability.measurable_multivariateGaussianPDFReal u Pi
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn)
      hmeas.aestronglyMeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussianPDF_def]
    rw [huniv, ENNReal.toReal_one]
  rw [hprob, mul_one]

/-- Integrability of `𝒢_{tr}` over `ℝ³` for positive-definite `Pi`. -/
theorem integrable_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) :
    Integrable (esbgkGaussianTr ρ u Pi) := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hlt : ∫⁻ v, TauCeti.Probability.multivariateGaussianPDF u Pi v < ⊤ := by
    have huniv : (multivariateGaussian u Pi) Set.univ = 1 := measure_univ
    rw [hm, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    rw [huniv]
    exact ENNReal.one_lt_top
  simp_rw [TauCeti.Probability.multivariateGaussianPDF_def] at hlt
  have hpdf : Integrable (TauCeti.Probability.multivariateGaussianPDFReal u Pi) := by
    refine ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal u Pi).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg u Pi))]
    exact hlt
  simpa [esbgkGaussianTr_def] using hpdf.const_mul ρ

/-- First coordinate velocity moment of `𝒢_{tr}` equals `ρ * u a` (Eq. `eq-intGtr`, part 2). -/
theorem integral_coord_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) (a : Fin 3) :
    ∫ v, v a * esbgkGaussianTr ρ u Pi v = ρ * u a := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hmean := TauCeti.Probability.integral_eval_multivariateGaussian u Pi a
  rw [hm, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at hmean
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hmean
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦ v a * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u Pi v * v a) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt, integral_const_mul, hmean]

/-- First vector velocity moment of `𝒢_{tr}` equals `ρ • u` (Eq. `eq-intGtr`, part 2). -/
theorem integral_vel_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) :
    ∫ v, esbgkGaussianTr ρ u Pi v • v = ρ • u := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hmean : ∫ v, v ∂(multivariateGaussian u Pi) = u := by
    ext i
    rw [eval_integral_piLp (fun j ↦ (IsGaussian.memLp_two_id.integrable one_le_two).eval_piLp j),
      TauCeti.Probability.integral_eval_multivariateGaussian u Pi i]
  have hwd : ∫ v, TauCeti.Probability.multivariateGaussianPDFReal u Pi v • v = u := by
    rw [hm] at hmean
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
      (Filter.Eventually.of_forall
        (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at hmean
    simpa [TauCeti.Probability.toReal_multivariateGaussianPDF] using hmean
  have hpt : (fun v ↦ esbgkGaussianTr ρ u Pi v • v) =
      fun v ↦ ρ • (TauCeti.Probability.multivariateGaussianPDFReal u Pi v • v) := by
    ext v i; simp [esbgkGaussianTr_apply, mul_assoc]
  rw [hpt, integral_smul, hwd]

/-- Centered second moment tensor of `𝒢_{tr}` equals `ρ • Pi` (Eq. `eq-intGtr`, part 3). -/
theorem integral_outer_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) (a b : Fin 3) :
    ∫ v, (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v = ρ * Pi a b := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hcov := TauCeti.Probability.covMatrix_multivariateGaussian u hPi.posSemidef
  have hab : cov[fun z : EuclideanSpace ℝ (Fin 3) ↦ z a, fun z ↦ z b; multivariateGaussian u Pi] =
      Pi a b := by
    rw [← TauCeti.covMatrix_apply, hcov]
  rw [ProbabilityTheory.covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hab
  rw [hm, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at hab
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at hab
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (v a - u a) * (v b - u b) * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ρ * (TauCeti.Probability.multivariateGaussianPDFReal u Pi v *
        ((v a - u a) * (v b - u b))) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt, integral_const_mul, hab]

/-- Centered kinetic-energy integral of `𝒢_{tr}` equals `(1/2) ρ Trace(Pi)` (Eq. `eq-Ttrrel`). -/
theorem integral_kineticEnergy_esbgkGaussianTr (ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3))
    {Pi : Matrix (Fin 3) (Fin 3) ℝ} (hPi : Pi.PosDef) :
    ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u Pi v = (1 / 2) * ρ * Pi.trace := by
  have hm := TauCeti.Probability.multivariateGaussian_eq_withDensity hPi u
  have hcov := TauCeti.Probability.covMatrix_multivariateGaussian u hPi.posSemidef
  have hmean : ∫ v, v ∂(multivariateGaussian u Pi) = u := by
    ext i
    rw [eval_integral_piLp (fun j ↦ (IsGaussian.memLp_two_id.integrable one_le_two).eval_piLp j),
      TauCeti.Probability.integral_eval_multivariateGaussian u Pi i]
  have htr : ∫ v, ‖v - u‖ ^ 2 ∂(multivariateGaussian u Pi) = Pi.trace := by
    have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian u Pi) IsGaussian.memLp_two_id u
    rw [hmean, sub_self, norm_zero, sq, mul_zero, zero_add, hcov] at h2
    exact h2
  rw [hm, integral_withDensity_eq_integral_toReal_smul
    (TauCeti.Probability.measurable_multivariateGaussianPDF u Pi)
    (Filter.Eventually.of_forall
      (TauCeti.Probability.multivariateGaussianPDF_lt_top u Pi))] at htr
  simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul] at htr
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2) * ‖v - u‖ ^ 2 * esbgkGaussianTr ρ u Pi v) =
      fun v ↦ ((1 / 2) * ρ) *
        (TauCeti.Probability.multivariateGaussianPDFReal u Pi v * ‖v - u‖ ^ 2) := by
    ext v; rw [esbgkGaussianTr_apply]; ring
  rw [hpt, integral_const_mul, htr]

/-- Normalization of the rotational Gamma density: `∫_{ε > 0} 𝒢_{rot}[T](ε) dε = 1`
(Eq. `eq-intGrot`, part 1). -/
theorem integral_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    ∫ ε in Ioi (0 : ℝ), esbgkGaussianRot δ R T ε = 1 := by
  have ha : 0 < δ / 2 := half_pos hδ
  have hr : 0 < (R * T)⁻¹ := inv_pos.mpr (mul_pos hR hT)
  have hgam : Real.Gamma (δ / 2) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrt_pos : 0 < (R * T) ^ (δ / 2) := Real.rpow_pos_of_pos (mul_pos hR hT) _
  have hcongr : EqOn (esbgkGaussianRot δ R T)
      (fun ε ↦ ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2)) *
        (ε ^ (δ / 2 - 1) * Real.exp (-((R * T)⁻¹ * ε)))) (Ioi 0) := by
    intro ε hε
    rw [esbgkGaussianRot_of_pos hε]
    have hexp1 : (δ - 2) / 2 = δ / 2 - 1 := by ring
    have hexp2 : -ε / (R * T) = -((R * T)⁻¹ * ε) := by ring
    rw [hexp1, hexp2]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div (R * T)⁻¹, inv_inv]
  field_simp [hgam, hrt_pos.ne']

/-- Mean rotational energy of `𝒢_{rot}[T]`: `∫_{ε > 0} ε 𝒢_{rot}[T](ε) dε = e_{rot}(T)`
(Eq. `eq-intGrot`, part 2). -/
theorem integral_energy_esbgkGaussianRot {δ R T : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T) :
    ∫ ε in Ioi (0 : ℝ), ε * esbgkGaussianRot δ R T ε = eRot δ R T := by
  have ha : 0 < δ / 2 + 1 := by linarith
  have ha0 : δ / 2 ≠ 0 := (half_pos hδ).ne'
  have hr : 0 < (R * T)⁻¹ := inv_pos.mpr (mul_pos hR hT)
  have hgam : Real.Gamma (δ / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hδ)).ne'
  have hrt_pos : 0 < (R * T) ^ (δ / 2) := Real.rpow_pos_of_pos (mul_pos hR hT) _
  have hcongr : EqOn (fun ε ↦ ε * esbgkGaussianRot δ R T ε)
      (fun ε ↦ ((1 / Real.Gamma (δ / 2)) / (R * T) ^ (δ / 2)) *
        (ε ^ (δ / 2 + 1 - 1) * Real.exp (-((R * T)⁻¹ * ε)))) (Ioi 0) := by
    intro ε hε
    have hε_pos : 0 < ε := hε
    dsimp only
    rw [esbgkGaussianRot_of_pos hε_pos]
    have hpow : ε * ε ^ ((δ - 2) / 2) = ε ^ (δ / 2 + 1 - 1) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ε]
      rw [← Real.rpow_add hε_pos]
      congr 1
      ring
    have hexp2 : -ε / (R * T) = -((R * T)⁻¹ * ε) := by ring
    rw [hexp2, ← hpow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr, one_div (R * T)⁻¹, inv_inv,
    Real.Gamma_add_one ha0, Real.rpow_add (mul_pos hR hT), Real.rpow_one, eRot_apply]
  field_simp [hgam, hrt_pos.ne']

/-- Normalization of the vibrational geometric distribution: `∑'_{i=0}^∞ 𝒢_{vib}[T₀, T](i) = 1`
(Eq. `eq-intGvib`, part 1). -/
theorem tsum_esbgkGaussianVib {T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    ∑' i : ℕ, esbgkGaussianVib T₀ T i = 1 := by
  set q := Real.exp (-T₀ / T)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hterm : (fun i : ℕ ↦ esbgkGaussianVib T₀ T i) = fun i : ℕ ↦ (1 - q) * q ^ i := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hterm, tsum_mul_left, (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq]
  field_simp [(sub_pos.mpr hq1).ne']

/-- Mean vibrational energy of `𝒢_{vib}[T₀, T]`:
`∑'_{i=0}^∞ i R T₀ 𝒢_{vib}[T₀, T](i) = e_{vib}(T)` (Eq. `eq-intGvib`, part 2). -/
theorem tsum_energy_esbgkGaussianVib {R T₀ T : ℝ} (hT₀ : 0 < T₀) (hT : 0 < T) :
    ∑' i : ℕ, (i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i = eVib R T₀ T := by
  set q := Real.exp (-T₀ / T)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hT₀) hT)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hterm : (fun i : ℕ ↦ (i : ℝ) * R * T₀ * esbgkGaussianVib T₀ T i) =
      fun i : ℕ ↦ (R * T₀ * (1 - q)) * ((i : ℝ) * q ^ i) := by
    ext i
    rw [esbgkGaussianVib_apply, ← Real.exp_nat_mul]
    have hexp : Real.exp (-(i : ℝ) * (T₀ / T)) = Real.exp ((i : ℝ) * (-T₀ / T)) := by
      congr 1; ring
    rw [hexp]
    ring
  rw [hterm, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm, eVib_apply]
  have hq_inv : q * Real.exp (T₀ / T) = 1 := by
    dsimp [q]
    rw [← Real.exp_add]
    have hzero : -T₀ / T + T₀ / T = 0 := by ring
    rw [hzero, Real.exp_zero]
  have hsub : Real.exp (T₀ / T) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hT₀ hT))).ne'
  have hsubq : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  field_simp [hsub, hsubq]
  calc
    R * q * (Real.exp (T₀ / T) - 1) =
        R * (q * Real.exp (T₀ / T)) - R * q := by ring
    _ = R * (1 - q) := by rw [hq_inv]; ring

/-! ### 4. Relaxation Energies, Temperatures, Tensor `Pi`, and Operator `Q(f)` (Section 4.1) -/

/-- Rotational relaxation energy
`e_{rot}(T_{rot}^{rel}) = e_{rot}(T_{rot}) +
(τ / (Z_{rot} τ_C))(e_{rot}(T_{tr}) - e_{rot}(T_{rot}))` (Eq. `eq-Trotrel`). -/
def relaxationEnergyRot (δ R τ Zrot τc Ttr Trot : ℝ) : ℝ :=
  eRot δ R Trot + (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot)

@[simp, grind =]
theorem relaxationEnergyRot_apply (δ R τ Zrot τc Ttr Trot : ℝ) :
    relaxationEnergyRot δ R τ Zrot τc Ttr Trot =
      eRot δ R Trot + (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot) := by rfl

/-- Vibrational relaxation energy
`e_{vib}(T_{vib}^{rel}) = e_{vib}(T_{vib}) +
(τ / (Z_{vib} τ_C))(e_{vib}(T_{tr}) - e_{vib}(T_{vib}))` (Eq. `eq-Tvibrel`). -/
def relaxationEnergyVib (R T₀ τ Zvib τc Ttr Tvib : ℝ) : ℝ :=
  eVib R T₀ Tvib + (τ / (Zvib * τc)) * (eVib R T₀ Ttr - eVib R T₀ Tvib)

@[simp, grind =]
theorem relaxationEnergyVib_apply (R T₀ τ Zvib τc Ttr Tvib : ℝ) :
    relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib =
      eVib R T₀ Tvib + (τ / (Zvib * τc)) * (eVib R T₀ Ttr - eVib R T₀ Tvib) := by rfl

/-- Translational relaxation energy
`e_{tr}(T_{tr}^{rel}) = e_{tr}(T_{tr}) - (τ / (Z_{rot} τ_C))(e_{rot}(T_{tr}) - e_{rot}(T_{rot}))
- (τ / (Z_{vib} τ_C))(e_{vib}(T_{tr}) - e_{vib}(T_{vib}))` (Eq. `eq-Ttrrel2`). -/
def relaxationEnergyTr (δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib : ℝ) : ℝ :=
  eTr R Ttr - (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot) -
    (τ / (Zvib * τc)) * (eVib R T₀ Ttr - eVib R T₀ Tvib)

@[simp, grind =]
theorem relaxationEnergyTr_apply (δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib : ℝ) :
    relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib =
      eTr R Ttr - (τ / (Zrot * τc)) * (eRot δ R Ttr - eRot δ R Trot) -
        (τ / (Zvib * τc)) * (eVib R T₀ Ttr - eVib R T₀ Tvib) := by rfl

/-- Total relaxation energy equals total initial energy:
`e_{tr}(T_{tr}^{rel}) + e_{rot}(T_{rot}^{rel}) + e_{vib}(T_{vib}^{rel}) =
e_{tr}(T_{tr}) + e_{rot}(T_{rot}) + e_{vib}(T_{vib})`. -/
theorem relaxationEnergy_sum_eq (δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib : ℝ) :
    relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib +
      relaxationEnergyRot δ R τ Zrot τc Ttr Trot +
      relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib =
    eTr R Ttr + eRot δ R Trot + eVib R T₀ Tvib := by
  simp only [relaxationEnergyTr_apply, relaxationEnergyRot_apply, relaxationEnergyVib_apply]
  ring

/-- Rotational relaxation temperature `T_{rot}^{rel}` (Eq. `eq-Trotrel`). -/
def relaxationTempRot (δ R τ Zrot τc Ttr Trot : ℝ) : ℝ :=
  eRotInv δ R (relaxationEnergyRot δ R τ Zrot τc Ttr Trot)

@[simp, grind =]
theorem relaxationTempRot_apply (δ R τ Zrot τc Ttr Trot : ℝ) :
    relaxationTempRot δ R τ Zrot τc Ttr Trot =
      eRotInv δ R (relaxationEnergyRot δ R τ Zrot τc Ttr Trot) := by rfl

/-- Vibrational relaxation temperature `T_{vib}^{rel}` (Eq. `eq-Tvibrel`). -/
def relaxationTempVib (R T₀ τ Zvib τc Ttr Tvib : ℝ) : ℝ :=
  eVibInv R T₀ (relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib)

@[simp, grind =]
theorem relaxationTempVib_apply (R T₀ τ Zvib τc Ttr Tvib : ℝ) :
    relaxationTempVib R T₀ τ Zvib τc Ttr Tvib =
      eVibInv R T₀ (relaxationEnergyVib R T₀ τ Zvib τc Ttr Tvib) := by rfl

/-- Translational relaxation temperature `T_{tr}^{rel}` (Eq. `eq-Ttrrel2`). -/
def relaxationTempTr (δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib : ℝ) : ℝ :=
  eTrInv R (relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib)

@[simp, grind =]
theorem relaxationTempTr_apply (δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib : ℝ) :
    relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib =
      eTrInv R (relaxationEnergyTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib) := by rfl

/-- Relaxation tensor `Pi = R T_{tr}^{rel} I + ((Pr - 1) / Pr) (Θ - R T_{tr} I)`
(Eq. `eq-defPi`). -/
def relaxationTensorPi (R Pr Ttr TtrRel : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (R * TtrRel) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    ((Pr - 1) / Pr) • (Θ - (R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ))

@[simp, grind =]
theorem relaxationTensorPi_apply (R Pr Ttr TtrRel : ℝ) (Θ : Matrix (Fin 3) (Fin 3) ℝ) :
    relaxationTensorPi R Pr Ttr TtrRel Θ =
      (R * TtrRel) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        ((Pr - 1) / Pr) • (Θ - (R * Ttr) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

/-- ES-BGK relaxation time `τ = μ / (ρ R T_{tr} Pr)` (Eq. `eq-deftau`). -/
def esbgkRelaxationTime (μ ρ R Ttr Pr : ℝ) : ℝ :=
  μ / (ρ * R * Ttr * Pr)

@[simp, grind =]
theorem esbgkRelaxationTime_apply (μ ρ R Ttr Pr : ℝ) :
    esbgkRelaxationTime μ ρ R Ttr Pr = μ / (ρ * R * Ttr * Pr) := by rfl

/-- Distribution-dependent ES-BGK Gaussian target `𝒢[f]` (Eq. `eq-Gaussalpha`). -/
def esbgkTarget (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  let Ttr := trTemp R f
  let Trot := rotTemp δ R f
  let Tvib := vibTemp R T₀ f
  let TrotRel := relaxationTempRot δ R τ Zrot τc Ttr Trot
  let TvibRel := relaxationTempVib R T₀ τ Zvib τc Ttr Tvib
  let TtrRel := relaxationTempTr δ R T₀ τ Zrot Zvib τc Ttr Trot Tvib
  let cov := relaxationTensorPi R Pr Ttr TtrRel (tempTensor f)
  esbgkGaussianParam δ R T₀ (massDensity f) (bulkVelocity f) cov TrotRel TvibRel v ε i

@[simp, grind =]
theorem esbgkTarget_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i =
      esbgkGaussianParam δ R T₀ (massDensity f) (bulkVelocity f)
        (relaxationTensorPi R Pr (trTemp R f)
          (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
          (tempTensor f))
        (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
        (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
        v ε i := by rfl

/-- ES-BGK collision operator `Q(f) = (1 / τ)(𝒢[f] - f)` (Eq. `eq: operator`). -/
def esbgkCollisionOp (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) : ℝ :=
  (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - f v ε i)

@[simp, grind =]
theorem esbgkCollisionOp_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (i : ℕ) :
    esbgkCollisionOp δ R T₀ Pr τ Zrot Zvib τc f v ε i =
      (1 / τ) * (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f v ε i - f v ε i) := by rfl

end Papers.arxiv_2202_10906
