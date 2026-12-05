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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_10906.Thermodynamics
public import Papers.arxiv_2202_10906.Distributions

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Reduced ES-BGK Model for Diatomic Gases and Analytical Landau–Teller Solutions

Formalizes the reduced distribution technique (Chu reduction, Section 6 `sec: r_esbgk`) and the
homogeneous exact exponential relaxation step and analytical Landau–Teller solutions (Section 7,
`eq:homESBGK`, `eq:analyLT`) of Mathiaud, Mieussens, and Pfeiffer (`arXiv:2202.10906v1`).
The reduced H-theorem, conservation laws, and equilibrium characterization are formalized in
`ReducedHTheorem.lean`.

## Main declarations

- Reduced marginal distributions and macroscopic moments: `reducedF`, `reducedG`, `reducedH`,
  `reducedMassDensity`, `reducedMomentumDensity`, `reducedBulkVelocity`,
  `reducedSpecificTrEnergy`, `reducedSpecificRotEnergy`, `reducedSpecificVibEnergy`,
  `reducedPressureTensor`, `reducedTempTensor`, `reducedHeatFlux`, `reducedTrTemp`,
  `reducedRotTemp`, `reducedVibTemp`, `reducedEqTemp`, `reducedMaxwellianTr`.
- Kinetic-to-reduced moment equivalences and energy decomposition:
  `reducedMassDensity_reducedF`, `reducedMomentumDensity_reducedF`,
  `reducedBulkVelocity_reducedF`, `reducedSpecificRotEnergy_reducedG`,
  `reducedSpecificVibEnergy_reducedH`, `reduced_kinetic_vs_internal_energy`.
- ES-BGK target reduction and reduced collision operators:
  `reducedF_esbgkTarget`, `reducedG_esbgkTarget`, `reducedH_esbgkTarget`,
  `reducedTargetTr`, `reducedTargetRot`, `reducedTargetVib`,
  `reducedCollisionOpTr`, `reducedCollisionOpRot`, `reducedCollisionOpVib`.
- Homogeneous exact exponential step and analytical Landau–Teller solutions (Section 7):
  `homogeneous_relaxation_exact_step`, `landauTeller_analytical_solution`,
  `landauTeller_analytical_ratio`, `landauTeller_rotational_solution`,
  `landauTeller_vibrational_solution`.

## Source correspondence

- `ms.tex` (`arXiv:2202.10906v1`):
  ,  (lines 1425–1456);
  ,  (lines 1493–1511).

## Formalization notes

- In `ms.tex` (`arXiv:2202.10906v1`), Section 6, line 1442 prints
  `\rho E_{tr}(f) = \langle \frac{1}{2} |v|^2 F \rangle_v` (omitting `- u` in the translational
  internal energy, whereas Eq. `eq-Etrrotvib` in Section 3 and the heat flux in line 1444 use
  `|v - u|^2`). Here `reducedSpecificTrEnergy` uses the centered velocity `v - u` matching
  `specificTrEnergy`, and `reduced_kinetic_vs_internal_energy` proves the exact decomposition
  `∫ v, (1/2) ‖v‖^2 F(v) = (1/2) ρ |u|^2 + ρ E_{tr}(F)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2202_10906

/-! ### 1. Reduced Distribution Functions and Macroscopic Moments (Section 6) -/

/-- First reduced marginal distribution `F(v) = ∑'_{i=0}^∞ ∫_{ε > 0} f(v, ε, i) dε`. -/
def reducedF (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), f v ε i

theorem reducedF_def (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    reducedF f = fun v ↦ ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), f v ε i := by rfl

@[simp, grind =]
theorem reducedF_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedF f v = ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), f v ε i := by rfl

/-- Second reduced marginal distribution `G(v) = ∑'_{i=0}^∞ ∫_{ε > 0} ε f(v, ε, i) dε`. -/
def reducedG (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), ε * f v ε i

theorem reducedG_def (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    reducedG f = fun v ↦ ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), ε * f v ε i := by rfl

@[simp, grind =]
theorem reducedG_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedG f v = ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), ε * f v ε i := by rfl

/-- Third reduced marginal distribution `H(v) = ∑'_{i=0}^∞ ∫_{ε > 0} i R T₀ f(v, ε, i) dε`. -/
def reducedH (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * f v ε i

theorem reducedH_def (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    reducedH R T₀ f = fun v ↦ ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * f v ε i := by rfl

@[simp, grind =]
theorem reducedH_apply (R T₀ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedH R T₀ f v = ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * f v ε i := by rfl

/-- Reduced macroscopic mass density `ρ(F) = ∫_v F(v) dv`. -/
def reducedMassDensity (F : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ v, F v

@[simp, grind =]
theorem reducedMassDensity_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedMassDensity F = ∫ v, F v := by rfl

/-- Reduced macroscopic momentum density `(ρ u)(F)_a = ∫_v v_a F(v) dv`. -/
def reducedMomentumDensity (F : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ ∫ v, v a * F v

@[simp, grind =]
theorem reducedMomentumDensity_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin 3) :
    reducedMomentumDensity F a = ∫ v, v a * F v := by rfl

/-- Reduced macroscopic bulk velocity `u(F) = ρ(F)⁻¹ • (ρ u)(F)`. -/
def reducedBulkVelocity (F : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (reducedMassDensity F)⁻¹ • reducedMomentumDensity F

@[simp, grind =]
theorem reducedBulkVelocity_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin 3) :
    reducedBulkVelocity F a = (reducedMassDensity F)⁻¹ * reducedMomentumDensity F a := by rfl

/-- Reduced translational specific internal energy
`E_{tr}(F) = ρ(F)⁻¹ ∫_v (1/2) |v - u(F)|² F(v) dv`. -/
def reducedSpecificTrEnergy (F : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (reducedMassDensity F)⁻¹ * ∫ v, (1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v

@[simp, grind =]
theorem reducedSpecificTrEnergy_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedSpecificTrEnergy F =
      (reducedMassDensity F)⁻¹ * ∫ v, (1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v := by rfl

/-- Reduced rotational specific internal energy `E_{rot}(F, G) = ρ(F)⁻¹ ∫_v G(v) dv`. -/
def reducedSpecificRotEnergy (F G : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (reducedMassDensity F)⁻¹ * ∫ v, G v

@[simp, grind =]
theorem reducedSpecificRotEnergy_apply (F G : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedSpecificRotEnergy F G = (reducedMassDensity F)⁻¹ * ∫ v, G v := by rfl

/-- Reduced vibrational specific internal energy `E_{vib}(F, H) = ρ(F)⁻¹ ∫_v H(v) dv`. -/
def reducedSpecificVibEnergy (F H : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (reducedMassDensity F)⁻¹ * ∫ v, H v

@[simp, grind =]
theorem reducedSpecificVibEnergy_apply (F H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedSpecificVibEnergy F H = (reducedMassDensity F)⁻¹ * ∫ v, H v := by rfl

/-- Reduced pressure tensor `P(F)_{a,b} = ∫_v (v_a - u_a)(v_b - u_b) F(v) dv`. -/
def reducedPressureTensor (F : EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    ∫ v, (v a - reducedBulkVelocity F a) * (v b - reducedBulkVelocity F b) * F v

@[simp, grind =]
theorem reducedPressureTensor_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) (a b : Fin 3) :
    reducedPressureTensor F a b =
      ∫ v, (v a - reducedBulkVelocity F a) * (v b - reducedBulkVelocity F b) * F v := by rfl

/-- Reduced directional temperature covariance tensor `Θ(F) = ρ(F)⁻¹ • P(F)`. -/
def reducedTempTensor (F : EuclideanSpace ℝ (Fin 3) → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (reducedMassDensity F)⁻¹ • reducedPressureTensor F

@[simp, grind =]
theorem reducedTempTensor_apply (F : EuclideanSpace ℝ (Fin 3) → ℝ) (a b : Fin 3) :
    reducedTempTensor F a b = (reducedMassDensity F)⁻¹ * reducedPressureTensor F a b := by rfl

/-- Reduced heat flux vector `q(F, G, H)_a = ∫_v ((1/2)|v - u|² F + G + H)(v_a - u_a) dv`. -/
def reducedHeatFlux (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦
    ∫ v, ((1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v + G v + H v) *
      (v a - reducedBulkVelocity F a)

@[simp, grind =]
theorem reducedHeatFlux_apply (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (a : Fin 3) :
    reducedHeatFlux F G H a =
      ∫ v, ((1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v + G v + H v) *
        (v a - reducedBulkVelocity F a) := by rfl

/-- Reduced translational temperature `T_{tr}(F) = e_{tr}^{-1}(E_{tr}(F))`. -/
def reducedTrTemp (R : ℝ) (F : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  eTrInv R (reducedSpecificTrEnergy F)

@[simp, grind =]
theorem reducedTrTemp_apply (R : ℝ) (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedTrTemp R F = eTrInv R (reducedSpecificTrEnergy F) := by rfl

/-- Reduced rotational temperature `T_{rot}(F, G) = e_{rot}^{-1}(E_{rot}(F, G))`. -/
def reducedRotTemp (δ R : ℝ) (F G : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  eRotInv δ R (reducedSpecificRotEnergy F G)

@[simp, grind =]
theorem reducedRotTemp_apply (δ R : ℝ) (F G : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedRotTemp δ R F G = eRotInv δ R (reducedSpecificRotEnergy F G) := by rfl

/-- Reduced vibrational temperature `T_{vib}(F, H) = e_{vib}^{-1}(E_{vib}(F, H))`. -/
def reducedVibTemp (R T₀ : ℝ) (F H : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  eVibInv R T₀ (reducedSpecificVibEnergy F H)

@[simp, grind =]
theorem reducedVibTemp_apply (R T₀ : ℝ) (F H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedVibTemp R T₀ F H = eVibInv R T₀ (reducedSpecificVibEnergy F H) := by rfl

/-- Reduced equilibrium temperature `T_{eq}(F, G, H) = e^{-1}(E_{tr} + E_{rot} + E_{vib})`. -/
def reducedEqTemp (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  eTotInv δ R T₀
    (reducedSpecificTrEnergy F + reducedSpecificRotEnergy F G + reducedSpecificVibEnergy F H)

@[simp, grind =]
theorem reducedEqTemp_apply (δ R T₀ : ℝ) (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) :
    reducedEqTemp δ R T₀ F G H = eTotInv δ R T₀
      (reducedSpecificTrEnergy F + reducedSpecificRotEnergy F G +
        reducedSpecificVibEnergy F H) := by rfl

/-- Translational local Maxwellian `ℳ_{tr}[ρ, u, T_{eq}](v) = 𝒢_{tr}[ρ, u, R T_{eq} I](v)`. -/
def reducedMaxwellianTr (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v

theorem reducedMaxwellianTr_def (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ) :
    reducedMaxwellianTr R ρ u Teq =
      esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by rfl

@[simp, grind =]
theorem reducedMaxwellianTr_apply (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) (Teq : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedMaxwellianTr R ρ u Teq v =
      esbgkGaussianTr ρ u ((R * Teq) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) v := by rfl

/-! ### 2. Moment Reduction Equivalences and Kinetic vs. Internal Energy Decomposition -/

private lemma reduced_weighted_integral_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (w : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hvel : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), w v * f v ε i))
    (hsumm : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), w v * f v ε i‖)) :
    ∫ v, w v * reducedF f v = kineticIntegral (fun v ε i ↦ w v * f v ε i) := by
  have hpt : (fun v : EuclideanSpace ℝ (Fin 3) ↦ w v * reducedF f v) =
      fun v ↦ ∑' i : ℕ, ∫ ε in Ioi (0 : ℝ), w v * f v ε i := by
    ext v; rw [reducedF_apply, ← tsum_mul_left]
    congr 1; ext i; rw [← integral_const_mul]
  rw [hpt, kineticIntegral_apply]
  exact (integral_tsum_of_summable_integral_norm hvel hsumm).symm

/-- Mass density of `f` equals `reducedMassDensity (reducedF f)`. -/
theorem reducedMassDensity_reducedF {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hvel : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), f v ε i))
    (hsumm : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), f v ε i‖)) :
    reducedMassDensity (reducedF f) = massDensity f := by
  rw [reducedMassDensity_apply, massDensity_apply]
  simpa using reduced_weighted_integral_eq (fun _ ↦ 1) (by simpa using hvel) (by simpa using hsumm)

/-- Momentum density of `f` equals `reducedMomentumDensity (reducedF f)`. -/
theorem reducedMomentumDensity_reducedF {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hvel : ∀ (a : Fin 3) (i : ℕ), Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), v a * f v ε i))
    (hsumm : ∀ a : Fin 3, Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), v a * f v ε i‖)) :
    reducedMomentumDensity (reducedF f) = momentumDensity f := by
  ext a; rw [reducedMomentumDensity_apply, momentumDensity_apply]
  exact reduced_weighted_integral_eq (fun v ↦ v a) (hvel a) (hsumm a)

/-- Bulk velocity of `f` equals `reducedBulkVelocity (reducedF f)`. -/
theorem reducedBulkVelocity_reducedF {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hvelF : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), f v ε i))
    (hsummF : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), f v ε i‖))
    (hvel : ∀ (a : Fin 3) (i : ℕ), Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), v a * f v ε i))
    (hsumm : ∀ a : Fin 3, Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), v a * f v ε i‖)) :
    reducedBulkVelocity (reducedF f) = bulkVelocity f := by
  ext a; rw [reducedBulkVelocity_apply, bulkVelocity_apply,
    reducedMassDensity_reducedF hvelF hsummF, reducedMomentumDensity_reducedF hvel hsumm]

/-- Rotational specific energy of `f` equals
`reducedSpecificRotEnergy (reducedF f) (reducedG f)`. -/
theorem reducedSpecificRotEnergy_reducedG {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hvelF : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), f v ε i))
    (hsummF : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), f v ε i‖))
    (hvelG : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), ε * f v ε i))
    (hsummG : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), ε * f v ε i‖)) :
    reducedSpecificRotEnergy (reducedF f) (reducedG f) = specificRotEnergy f := by
  rw [reducedSpecificRotEnergy_apply, specificRotEnergy_apply,
    reducedMassDensity_reducedF hvelF hsummF, kineticIntegral_apply]
  congr 1; simpa [reducedG_apply] using (integral_tsum_of_summable_integral_norm hvelG hsummG).symm

/-- Vibrational specific energy of `f` equals
`reducedSpecificVibEnergy (reducedF f) (reducedH R T₀ f)`. -/
theorem reducedSpecificVibEnergy_reducedH (R T₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hvelF : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), f v ε i))
    (hsummF : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), f v ε i‖))
    (hvelH : ∀ i : ℕ, Integrable (fun v ↦ ∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * f v ε i))
    (hsummH : Summable (fun i : ℕ ↦
      ∫ v : EuclideanSpace ℝ (Fin 3), ‖∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * f v ε i‖)) :
    reducedSpecificVibEnergy (reducedF f) (reducedH R T₀ f) = specificVibEnergy R T₀ f := by
  rw [reducedSpecificVibEnergy_apply, specificVibEnergy_apply,
    reducedMassDensity_reducedF hvelF hsummF, kineticIntegral_apply]
  congr 1; simpa [reducedH_apply] using (integral_tsum_of_summable_integral_norm hvelH hsummH).symm

private lemma integrable_fun_add {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f) (hg : Integrable g) : Integrable (fun v ↦ f v + g v) :=
  hf.add hg

/-- Kinetic vs. internal translational energy decomposition for reduced distributions:
`∫_v (1/2) |v|² F(v) dv = (1/2) ρ(F) |u(F)|² + ρ(F) E_{tr}(F)` (cf. `ms.tex:1442`). -/
theorem reduced_kinetic_vs_internal_energy {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : Integrable F)
    (hvel : ∀ a : Fin 3, Integrable (fun v ↦ v a * F v))
    (hkin : Integrable (fun v ↦ (1 / 2) * ‖v - reducedBulkVelocity F‖ ^ 2 * F v))
    (hρ : reducedMassDensity F ≠ 0) :
    ∫ v, (1 / 2) * ‖v‖ ^ 2 * F v =
      (1 / 2) * reducedMassDensity F * ‖reducedBulkVelocity F‖ ^ 2 +
        reducedMassDensity F * reducedSpecificTrEnergy F := by
  set u := reducedBulkVelocity F
  have hcent : ∀ a : Fin 3, Integrable (fun v ↦ (v a - u a) * F v) := fun a ↦ by
    have hpt : (fun v ↦ (v a - u a) * F v) = fun v ↦ v a * F v - u a * F v := by ext v; ring
    rw [hpt]; exact (hvel a).sub (hF.const_mul (u a))
  have hcent_zero : ∀ a : Fin 3, ∫ v, (v a - u a) * F v = 0 := fun a ↦ by
    have hpt : (fun v ↦ (v a - u a) * F v) = fun v ↦ v a * F v - u a * F v := by ext v; ring
    rw [hpt, integral_sub (hvel a) (hF.const_mul (u a)), integral_const_mul]
    have hmom : ∫ v, v a * F v = reducedMassDensity F * u a := by
      dsimp [u]; rw [reducedBulkVelocity_apply, reducedMomentumDensity_apply,
        mul_inv_cancel_left₀ hρ]
    rw [hmom, reducedMassDensity_apply]; ring
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 3), (1 / 2) * ‖v‖ ^ 2 * F v =
      (1 / 2) * ‖v - u‖ ^ 2 * F v + ((1 / 2) * ‖u‖ ^ 2) * F v +
        (u 0 * ((v 0 - u 0) * F v) + u 1 * ((v 1 - u 1) * F v) +
          u 2 * ((v 2 - u 2) * F v)) := fun v ↦ by
    have hsq : ‖v‖ ^ 2 = ‖v - u‖ ^ 2 + ‖u‖ ^ 2 +
        2 * (u 0 * (v 0 - u 0) + u 1 * (v 1 - u 1) + u 2 * (v 2 - u 2)) := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [PiLp.sub_apply]; ring
    rw [hsq]; ring
  have h1 := hF.const_mul ((1 / 2) * ‖u‖ ^ 2)
  have h01 := integrable_fun_add ((hcent 0).const_mul (u 0)) ((hcent 1).const_mul (u 1))
  have h2 := integrable_fun_add h01 ((hcent 2).const_mul (u 2))
  simp_rw [hnorm]
  rw [integral_add (integrable_fun_add hkin h1) h2, integral_add hkin h1,
    integral_add h01 ((hcent 2).const_mul (u 2)),
    integral_add ((hcent 0).const_mul (u 0)) ((hcent 1).const_mul (u 1)),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hcent_zero 0, hcent_zero 1, hcent_zero 2]
  have htr : ∫ v, (1 / 2) * ‖v - u‖ ^ 2 * F v =
      reducedMassDensity F * reducedSpecificTrEnergy F := by
    rw [reducedSpecificTrEnergy_apply, mul_inv_cancel_left₀ hρ]
  rw [htr, ← reducedMassDensity_apply]; ring

/-! ### 3. ES-BGK Target Reduction and Reduced Collision Operators (Section 6) -/

private lemma integral_Ioi_esbgkGaussianParam_eq {δ R T₀ ρ T : ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin 3)) (cov : Matrix (Fin 3) (Fin 3) ℝ) (Tvib : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : ℕ) :
    ∫ ε in Ioi (0 : ℝ), esbgkGaussianParam δ R T₀ ρ u cov T Tvib v ε i =
      esbgkGaussianTr ρ u cov v * esbgkGaussianVib T₀ Tvib i := by
  have hpt : (fun ε ↦ esbgkGaussianParam δ R T₀ ρ u cov T Tvib v ε i) =
      fun ε ↦ (esbgkGaussianTr ρ u cov v * esbgkGaussianVib T₀ Tvib i) *
        esbgkGaussianRot δ R T ε := by
    ext ε; rw [esbgkGaussianParam_apply]; ring
  rw [hpt, integral_const_mul, integral_esbgkGaussianRot hδ hR hT, mul_one]

/-- First reduced marginal of `esbgkGaussianParam` equals `esbgkGaussianTr`. -/
theorem reducedF_esbgkGaussianParam {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (u : EuclideanSpace ℝ (Fin 3)) (cov : Matrix (Fin 3) (Fin 3) ℝ)
    {Trot Tvib : ℝ} (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedF (esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib) v = esbgkGaussianTr ρ u cov v := by
  rw [reducedF_apply]
  simp_rw [integral_Ioi_esbgkGaussianParam_eq hδ hR hTrot u cov Tvib v]
  rw [tsum_mul_left, tsum_esbgkGaussianVib hT₀ hTvib, mul_one]

/-- Second reduced marginal of `esbgkGaussianParam` equals `e_{rot}(T_{rot}) * esbgkGaussianTr`. -/
theorem reducedG_esbgkGaussianParam {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (u : EuclideanSpace ℝ (Fin 3)) (cov : Matrix (Fin 3) (Fin 3) ℝ)
    {Trot Tvib : ℝ} (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedG (esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib) v =
      eRot δ R Trot * esbgkGaussianTr ρ u cov v := by
  rw [reducedG_apply]
  have hinner : ∀ i : ℕ,
      ∫ ε in Ioi (0 : ℝ), ε * esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib v ε i =
        (esbgkGaussianTr ρ u cov v * eRot δ R Trot) * esbgkGaussianVib T₀ Tvib i := fun i ↦ by
    have hpt : (fun ε ↦ ε * esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib v ε i) =
        fun ε ↦ (esbgkGaussianTr ρ u cov v * esbgkGaussianVib T₀ Tvib i) *
          (ε * esbgkGaussianRot δ R Trot ε) := by
      ext ε; rw [esbgkGaussianParam_apply]; ring
    rw [hpt, integral_const_mul, integral_energy_esbgkGaussianRot hδ hR hTrot]; ring
  simp_rw [hinner]; rw [tsum_mul_left, tsum_esbgkGaussianVib hT₀ hTvib]; ring

/-- Third reduced marginal of `esbgkGaussianParam` equals `e_{vib}(T_{vib}) * esbgkGaussianTr`. -/
theorem reducedH_esbgkGaussianParam {δ R T₀ ρ : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (u : EuclideanSpace ℝ (Fin 3)) (cov : Matrix (Fin 3) (Fin 3) ℝ)
    {Trot Tvib : ℝ} (hTrot : 0 < Trot) (hTvib : 0 < Tvib)
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedH R T₀ (esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib) v =
      eVib R T₀ Tvib * esbgkGaussianTr ρ u cov v := by
  rw [reducedH_apply]
  have hinner : ∀ i : ℕ,
      ∫ ε in Ioi (0 : ℝ), (i : ℝ) * R * T₀ * esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib v ε i =
        esbgkGaussianTr ρ u cov v * ((i : ℝ) * R * T₀ * esbgkGaussianVib T₀ Tvib i) := fun i ↦ by
    have hpt : (fun ε ↦ (i : ℝ) * R * T₀ * esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib v ε i) =
        fun ε ↦ ((i : ℝ) * R * T₀) * esbgkGaussianParam δ R T₀ ρ u cov Trot Tvib v ε i := by
      ext ε; ring
    rw [hpt, integral_const_mul, integral_Ioi_esbgkGaussianParam_eq hδ hR hTrot u cov Tvib v]; ring
  simp_rw [hinner]; rw [tsum_mul_left, tsum_energy_esbgkGaussianVib hT₀ hTvib]; ring

private lemma esbgkTarget_eq_esbgkGaussianParam (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ) :
    esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f =
      esbgkGaussianParam δ R T₀ (massDensity f) (bulkVelocity f)
        (relaxationTensorPi R Pr (trTemp R f)
          (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
          (tempTensor f))
        (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
        (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) := by
  ext w ε i; rw [esbgkTarget_apply]

/-- First reduced marginal of `esbgkTarget` equals `𝒢_{tr}[f]` (Section 6, line 1455). -/
theorem reducedF_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedF (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) v =
      esbgkGaussianTr (massDensity f) (bulkVelocity f)
        (relaxationTensorPi R Pr (trTemp R f)
          (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
          (tempTensor f)) v := by
  rw [esbgkTarget_eq_esbgkGaussianParam]
  exact reducedF_esbgkGaussianParam hδ hR hT₀ _ _ hTrotRel hTvibRel v

/-- Second reduced marginal of `esbgkTarget` equals `e_{rot}(T_{rot}^{rel}) 𝒢_{tr}[f]`
(Section 6, line 1455). -/
theorem reducedG_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedG (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) v =
      eRot δ R (relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f)) *
        esbgkGaussianTr (massDensity f) (bulkVelocity f)
          (relaxationTensorPi R Pr (trTemp R f)
            (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
            (tempTensor f)) v := by
  rw [esbgkTarget_eq_esbgkGaussianParam]
  exact reducedG_esbgkGaussianParam hδ hR hT₀ _ _ hTrotRel hTvibRel v

/-- Third reduced marginal of `esbgkTarget` equals `e_{vib}(T_{vib}^{rel}) 𝒢_{tr}[f]`
(Section 6, line 1455). -/
theorem reducedH_esbgkTarget {δ R T₀ Pr τ Zrot Zvib τc : ℝ}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℕ → ℝ}
    (hδ : 0 < δ) (hR : 0 < R) (hT₀ : 0 < T₀)
    (hTrotRel : 0 < relaxationTempRot δ R τ Zrot τc (trTemp R f) (rotTemp δ R f))
    (hTvibRel : 0 < relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f))
    (v : EuclideanSpace ℝ (Fin 3)) :
    reducedH R T₀ (esbgkTarget δ R T₀ Pr τ Zrot Zvib τc f) v =
      eVib R T₀ (relaxationTempVib R T₀ τ Zvib τc (trTemp R f) (vibTemp R T₀ f)) *
        esbgkGaussianTr (massDensity f) (bulkVelocity f)
          (relaxationTensorPi R Pr (trTemp R f)
            (relaxationTempTr δ R T₀ τ Zrot Zvib τc (trTemp R f) (rotTemp δ R f) (vibTemp R T₀ f))
            (tempTensor f)) v := by
  rw [esbgkTarget_eq_esbgkGaussianParam]
  exact reducedH_esbgkGaussianParam hδ hR hT₀ _ _ hTrotRel hTvibRel v

/-- Translational component `𝒢_{tr}[F, G, H]` of the reduced ES-BGK target (Eq. `eq: r_model`). -/
def reducedTargetTr (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F)
    (relaxationTensorPi R Pr (reducedTrTemp R F)
      (relaxationTempTr δ R T₀ τ Zrot Zvib τc
        (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
      (reducedTempTensor F)) v

@[simp, grind =]
theorem reducedTargetTr_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v =
      esbgkGaussianTr (reducedMassDensity F) (reducedBulkVelocity F)
        (relaxationTensorPi R Pr (reducedTrTemp R F)
          (relaxationTempTr δ R T₀ τ Zrot Zvib τc
            (reducedTrTemp R F) (reducedRotTemp δ R F G) (reducedVibTemp R T₀ F H))
          (reducedTempTensor F)) v := by rfl

/-- Rotational component `e_{rot}(T_{rot}^{rel}) 𝒢_{tr}[F, G, H]` of the reduced ES-BGK target. -/
def reducedTargetRot (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  eRot δ R (relaxationTempRot δ R τ Zrot τc (reducedTrTemp R F) (reducedRotTemp δ R F G)) *
    reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v

@[simp, grind =]
theorem reducedTargetRot_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v =
      eRot δ R (relaxationTempRot δ R τ Zrot τc (reducedTrTemp R F) (reducedRotTemp δ R F G)) *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v := by rfl

/-- Vibrational component `e_{vib}(T_{vib}^{rel}) 𝒢_{tr}[F, G, H]` of the reduced ES-BGK target. -/
def reducedTargetVib (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  eVib R T₀ (relaxationTempVib R T₀ τ Zvib τc (reducedTrTemp R F) (reducedVibTemp R T₀ F H)) *
    reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v

@[simp, grind =]
theorem reducedTargetVib_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v =
      eVib R T₀ (relaxationTempVib R T₀ τ Zvib τc (reducedTrTemp R F) (reducedVibTemp R T₀ F H)) *
        reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v := by rfl

/-- Translational component `(1 / τ)(𝒢_{tr}[F, G, H] - F)` of the reduced collision operator. -/
def reducedCollisionOpTr (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / τ) * (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v - F v)

@[simp, grind =]
theorem reducedCollisionOpTr_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedCollisionOpTr δ R T₀ Pr τ Zrot Zvib τc F G H v =
      (1 / τ) * (reducedTargetTr δ R T₀ Pr τ Zrot Zvib τc F G H v - F v) := by rfl

/-- Rotational component `(1 / τ)(e_{rot}(T_{rot}^{rel}) 𝒢_{tr}[F, G, H] - G)` of the reduced
collision operator. -/
def reducedCollisionOpRot (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / τ) * (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v - G v)

@[simp, grind =]
theorem reducedCollisionOpRot_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedCollisionOpRot δ R T₀ Pr τ Zrot Zvib τc F G H v =
      (1 / τ) * (reducedTargetRot δ R T₀ Pr τ Zrot Zvib τc F G H v - G v) := by rfl

/-- Vibrational component `(1 / τ)(e_{vib}(T_{vib}^{rel}) 𝒢_{tr}[F, G, H] - H)` of the reduced
collision operator. -/
def reducedCollisionOpVib (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / τ) * (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v - H v)

@[simp, grind =]
theorem reducedCollisionOpVib_apply (δ R T₀ Pr τ Zrot Zvib τc : ℝ)
    (F G H : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    reducedCollisionOpVib δ R T₀ Pr τ Zrot Zvib τc F G H v =
      (1 / τ) * (reducedTargetVib δ R T₀ Pr τ Zrot Zvib τc F G H v - H v) := by rfl

/-! ### 4. Homogeneous Exact Exponential Step and Analytical Landau–Teller Solutions (Section 7) -/

/-- Exact exponential integration step for homogeneous relaxation `dy/ds = (1/τ)(g - y(s))`:
`y(t₀ + Δt) = (1 - exp(-Δt / τ)) g +
  exp(-Δt / τ) y(t₀)` (Section 7, Eq. `eq:homESBGK`, line 1500). -/
theorem homogeneous_relaxation_exact_step {y : ℝ → ℝ} {g τ : ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt y ((1 / τ) * (g - y s)) s) (t₀ Δt : ℝ) :
    y (t₀ + Δt) = (1 - Real.exp (-Δt / τ)) * g + Real.exp (-Δt / τ) * y t₀ := by
  let φ : ℝ → ℝ := fun s ↦ Real.exp (s / τ) * (y s - g)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ x / τ) (1 / τ) s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const τ⁻¹
    have h2 : HasDerivAt (fun x ↦ Real.exp (x / τ)) (Real.exp (s / τ) * (1 / τ)) s :=
      ((Real.hasDerivAt_exp (s / τ)).comp s h1).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have h3 : HasDerivAt (fun x ↦ y x - g) ((1 / τ) * (g - y s)) s := (hderiv s).sub_const g
    refine (h2.mul h3).congr_deriv ?_; ring
  have hconst : φ (t₀ + Δt) = φ t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv)
      (t₀ + Δt) t₀
  have hmul := congr_arg (Real.exp (-(t₀ + Δt) / τ) * ·) hconst
  dsimp only [φ] at hmul
  have hlhs : Real.exp (-(t₀ + Δt) / τ) * (Real.exp ((t₀ + Δt) / τ) * (y (t₀ + Δt) - g)) =
      y (t₀ + Δt) - g := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -(t₀ + Δt) / τ + (t₀ + Δt) / τ = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-(t₀ + Δt) / τ) * (Real.exp (t₀ / τ) * (y t₀ - g)) =
      Real.exp (-Δt / τ) * (y t₀ - g) := by
    rw [← mul_assoc, ← Real.exp_add]
    have hd : -(t₀ + Δt) / τ + t₀ / τ = -Δt / τ := by ring
    rw [hd]
  rw [hlhs, hrhs] at hmul
  linarith

/-- Analytical Landau–Teller relaxation formula for `dE/dt = (1 / (Z τ_c))(E_{eq} - E(t))`:
`E_{eq} - E(t) = (E_{eq} - E(0)) exp(-t / (Z τ_c))` (Section 7, Eq. `eq:analyLT`). -/
theorem landauTeller_analytical_solution {E : ℝ → ℝ} {E_eq Z τc : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt E ((1 / (Z * τc)) * (E_eq - E t)) t) (t : ℝ) :
    E_eq - E t = (E_eq - E 0) * Real.exp (-t / (Z * τc)) := by
  have hstep := homogeneous_relaxation_exact_step hderiv 0 t
  rw [zero_add] at hstep
  linarith

/-- Normalized analytical Landau–Teller energy difference ratio:
`(E_{eq} - E(t)) / (E_{eq} - E(0)) = exp(-t / (Z τ_c))` (Section 7, Eq. `eq:analyLT`). -/
theorem landauTeller_analytical_ratio {E : ℝ → ℝ} {E_eq Z τc : ℝ} (hne : E_eq ≠ E 0)
    (hderiv : ∀ t : ℝ, HasDerivAt E ((1 / (Z * τc)) * (E_eq - E t)) t) (t : ℝ) :
    (E_eq - E t) / (E_eq - E 0) = Real.exp (-t / (Z * τc)) := by
  rw [landauTeller_analytical_solution hderiv t, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]

/-- Isothermal rotational Landau–Teller analytical solution
`(e_{rot}(T_{tr}) - e_{rot}(T_{rot}(t))) / (e_{rot}(T_{tr}) - e_{rot}(T_{rot}(0))) =
exp(-t / (Z_{rot} τ_c))` (Section 7, Eq. `eq:analyLT`). -/
theorem landauTeller_rotational_solution {δ R Ttr Zrot τc : ℝ} {Trot : ℝ → ℝ}
    (hne : eRot δ R Ttr ≠ eRot δ R (Trot 0))
    (hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ eRot δ R (Trot s)) ((eRot δ R Ttr - eRot δ R (Trot t)) / (Zrot * τc)) t)
    (t : ℝ) :
    (eRot δ R Ttr - eRot δ R (Trot t)) / (eRot δ R Ttr - eRot δ R (Trot 0)) =
      Real.exp (-t / (Zrot * τc)) := by
  refine landauTeller_analytical_ratio (E := fun s ↦ eRot δ R (Trot s)) hne (fun s ↦ ?_) t
  simpa [div_eq_mul_inv, mul_comm] using hderiv s

/-- Isothermal vibrational Landau–Teller analytical solution
`(e_{vib}(T_{tr}) - e_{vib}(T_{vib}(t))) / (e_{vib}(T_{tr}) - e_{vib}(T_{vib}(0))) =
exp(-t / (Z_{vib} τ_c))` (Section 7, Eq. `eq:analyLT`). -/
theorem landauTeller_vibrational_solution {R T₀ Ttr Zvib τc : ℝ} {Tvib : ℝ → ℝ}
    (hne : eVib R T₀ Ttr ≠ eVib R T₀ (Tvib 0))
    (hderiv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ eVib R T₀ (Tvib s))
        ((eVib R T₀ Ttr - eVib R T₀ (Tvib t)) / (Zvib * τc)) t)
    (t : ℝ) :
    (eVib R T₀ Ttr - eVib R T₀ (Tvib t)) / (eVib R T₀ Ttr - eVib R T₀ (Tvib 0)) =
      Real.exp (-t / (Zvib * τc)) := by
  refine landauTeller_analytical_ratio (E := fun s ↦ eVib R T₀ (Tvib s)) hne (fun s ↦ ?_) t
  simpa [div_eq_mul_inv, mul_comm] using hderiv s

end Papers.arxiv_2202_10906
