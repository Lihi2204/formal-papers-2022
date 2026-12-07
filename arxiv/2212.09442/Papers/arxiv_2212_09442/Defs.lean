module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etera R. Livine, "Quantum Uncertainty as an
   Intrinsic Clock", arXiv:2212.09442 (v3), https://arxiv.org/abs/2212.09442, DOI:
   https://doi.org/10.1088/1751-8121/ad06fc. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Ermakov
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import TauCeti.Geometry.Symplectic.Prod.Basic

/-!
# Core Definitions for Quantum Uncertainty as an Intrinsic Clock

Shared definitions and `@[simp]` / `_def` / `_apply` APIs for formalizing Etera R. Livine's
*"Quantum Uncertainty as an Intrinsic Clock"* (`arXiv:2212.09442v3`).

## Main declarations

* Classical harmonic oscillator & time reparametrizations: `harmonicLagrangian`, `harmonicAction`,
  `reparamPos`, `synchroClock`, `conformalVariation`, `noetherBoundaryK`.
* Phase-space Hamiltonians & doubled symplectic structure: `classicalHarmonicHam`,
  `effQuantumHam`, `doubledSymplecticForm`, `doubledEffHam`.
* Schwartz-space quantum moments & Schrödinger field functionals: `normSqIntegral`, `expX`,
  `expX2`, `expP`, `expP2`, `expD`, `expVarX`, `expVarP`, `schwartzWidthAlpha`,
  `schwartzWidthBeta`, `uncertaintyCasimir`, `schrodingerFieldHam`, `schrodingerFieldLag`,
  `IsSchrodingerSolOn`, `gaussianWidthA`, `gaussianNormFactor`.

## Source correspondence

* Section 1 (`QuantumUncertainty-reboot.tex:239-335`): `harmonicLagrangian`, `harmonicAction`,
  `reparamPos`.
* Section 2 (`QuantumUncertainty-reboot.tex:340-396`): `synchroClock`.
* Section 3 (`QuantumUncertainty-reboot.tex:399-580`): `conformalVariation`, `noetherBoundaryK`.
* Section 4 (`QuantumUncertainty-reboot.tex:615-755`): `gaussianWidthA`, `gaussianNormFactor`,
  `IsSchrodingerSolOn`, `expX`, `expX2`, `expP`, `expP2`, `expD`, `expVarX`, `expVarP`,
  `classicalHarmonicHam`, `effQuantumHam`, `doubledSymplecticForm`, `doubledEffHam`.
* Section 5 (`QuantumUncertainty-reboot.tex:759-903`): `normSqIntegral`, `schrodingerFieldHam`,
  `schrodingerFieldLag`, `schwartzWidthAlpha`, `schwartzWidthBeta`, `uncertaintyCasimir`.

## Formalization notes

* Equation `L820` (`QuantumUncertainty-reboot.tex:820`) omits the factor `1 / 2` in the integral
  expression for `⟨D̂⟩`; `expD` uses the symmetrized dilation expectation `(1 / 2) ⟨x̂ p̂ + p̂ x̂⟩`
  from `L665`, and `SchrodingerField.lean` exhibits both the counterexample
  (`erratum_expD_integral_counterexample`) and sharp formula (`expD_eq_symmetrized_integral`).
-/

public section

namespace Papers.arxiv_2212_09442

open MeasureTheory intervalIntegral
open scoped SchwartzMap

/-! ### 1. Classical Time-Dependent Harmonic Oscillator and Reparametrizations -/

/-- Time-dependent 1D harmonic oscillator Lagrangian
`L_ω(t, q, q̇) = (1 / 2) * m * q̇ ^ 2 - (1 / 2) * m * ω(t) ^ 2 * q ^ 2`. -/
noncomputable def harmonicLagrangian (m : ℝ) (ω : ℝ → ℝ) (t q qdot : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * qdot ^ 2 - (1 / 2 : ℝ) * m * (ω t) ^ 2 * q ^ 2

/-- Definitional unfolding of `harmonicLagrangian`. -/
theorem harmonicLagrangian_def (m : ℝ) (ω : ℝ → ℝ) :
    harmonicLagrangian m ω =
      fun t q qdot ↦ (1 / 2 : ℝ) * m * qdot ^ 2 - (1 / 2 : ℝ) * m * (ω t) ^ 2 * q ^ 2 := by
  rfl

/-- Pointwise evaluation of `harmonicLagrangian`. -/
@[simp]
theorem harmonicLagrangian_apply (m : ℝ) (ω : ℝ → ℝ) (t q qdot : ℝ) :
    harmonicLagrangian m ω t q qdot =
      (1 / 2 : ℝ) * m * qdot ^ 2 - (1 / 2 : ℝ) * m * (ω t) ^ 2 * q ^ 2 := by
  rfl

/-- Action functional `s_ω[t₀, t₁; q] = ∫ t in t₀..t₁, L_ω(t, q(t), q̇(t))`. -/
noncomputable def harmonicAction (m : ℝ) (ω q : ℝ → ℝ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, harmonicLagrangian m ω t (q t) (deriv q t)

/-- Definitional unfolding of `harmonicAction`. -/
theorem harmonicAction_def (m : ℝ) (ω q : ℝ → ℝ) :
    harmonicAction m ω q =
      fun t₀ t₁ ↦ ∫ t in t₀..t₁, harmonicLagrangian m ω t (q t) (deriv q t) := by
  rfl

/-- Pointwise evaluation of `harmonicAction`. -/
@[simp]
theorem harmonicAction_apply (m : ℝ) (ω q : ℝ → ℝ) (t₀ t₁ : ℝ) :
    harmonicAction m ω q t₀ t₁ =
      ∫ t in t₀..t₁, harmonicLagrangian m ω t (q t) (deriv q t) := by
  rfl

/-- Reparametrized trajectory `q̃(t̃) = (deriv f (f⁻¹ t̃)) ^ (1 / 2) * q(f⁻¹ t̃)` carrying conformal
weight `1 / 2` along `f` with local inverse `f_inv`. -/
noncomputable def reparamPos (f f_inv q : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (deriv f (f_inv s)) * q (f_inv s)

/-- Definitional unfolding of `reparamPos`. -/
theorem reparamPos_def (f f_inv q : ℝ → ℝ) :
    reparamPos f f_inv q = fun s ↦ Real.sqrt (deriv f (f_inv s)) * q (f_inv s) := by
  rfl

/-- Pointwise evaluation of `reparamPos`. -/
@[simp]
theorem reparamPos_apply (f f_inv q : ℝ → ℝ) (s : ℝ) :
    reparamPos f f_inv q s = Real.sqrt (deriv f (f_inv s)) * q (f_inv s) := by
  rfl

/-- Synchronizing clock `τ(t) = ∫ s in t₀..t, (η s) ^ (-2 : ℤ)` defined from an auxiliary amplitude
`η : ℝ → ℝ` anchored at `t₀`. -/
noncomputable def synchroClock (η : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, (η s) ^ (-2 : ℤ)

/-- Definitional unfolding of `synchroClock`. -/
theorem synchroClock_def (η : ℝ → ℝ) (t₀ : ℝ) :
    synchroClock η t₀ = fun t ↦ ∫ s in t₀..t, (η s) ^ (-2 : ℤ) := by
  rfl

/-- Pointwise evaluation of `synchroClock`. -/
@[simp]
theorem synchroClock_apply (η : ℝ → ℝ) (t₀ t : ℝ) :
    synchroClock η t₀ t = ∫ s in t₀..t, (η s) ^ (-2 : ℤ) := by
  rfl

/-! ### 2. Conformal Variations, Noether Charges, and Phase Space -/

/-- Infinitesimal conformal variation `δ_X q(t) = X(t) * q̇(t) - (1 / 2) * Ẋ(t) * q(t)` along a
vector field `X(t) ∂_t`. -/
noncomputable def conformalVariation (X q : ℝ → ℝ) (t : ℝ) : ℝ :=
  X t * deriv q t - (1 / 2 : ℝ) * deriv X t * q t

/-- Definitional unfolding of `conformalVariation`. -/
theorem conformalVariation_def (X q : ℝ → ℝ) :
    conformalVariation X q = fun t ↦ X t * deriv q t - (1 / 2 : ℝ) * deriv X t * q t := by
  rfl

/-- Pointwise evaluation of `conformalVariation`. -/
@[simp]
theorem conformalVariation_apply (X q : ℝ → ℝ) (t : ℝ) :
    conformalVariation X q t = X t * deriv q t - (1 / 2 : ℝ) * deriv X t * q t := by
  rfl

/-- Boundary term `K_X(t)` in the conformal variation `δ_X L_ω` of the harmonic Lagrangian:
`K_X(t) = (m / 2) * (X(t) * q̇(t)^2 - (1 / 2) * Ẍ(t) * q(t)^2 - ω(t)^2 * X(t) * q(t)^2)`. -/
noncomputable def noetherBoundaryK (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) : ℝ :=
  (m / 2) * (X t * (deriv q t) ^ 2 - (1 / 2 : ℝ) * deriv (deriv X) t * (q t) ^ 2 -
    (ω t) ^ 2 * X t * (q t) ^ 2)

/-- Definitional unfolding of `noetherBoundaryK`. -/
theorem noetherBoundaryK_def (m : ℝ) (ω X q : ℝ → ℝ) :
    noetherBoundaryK m ω X q = fun t ↦ (m / 2) * (X t * (deriv q t) ^ 2 -
      (1 / 2 : ℝ) * deriv (deriv X) t * (q t) ^ 2 - (ω t) ^ 2 * X t * (q t) ^ 2) := by
  rfl

/-- Pointwise evaluation of `noetherBoundaryK`. -/
@[simp]
theorem noetherBoundaryK_apply (m : ℝ) (ω X q : ℝ → ℝ) (t : ℝ) :
    noetherBoundaryK m ω X q t = (m / 2) * (X t * (deriv q t) ^ 2 -
      (1 / 2 : ℝ) * deriv (deriv X) t * (q t) ^ 2 - (ω t) ^ 2 * X t * (q t) ^ 2) := by
  rfl

/-- Classical 1D harmonic oscillator Hamiltonian `H(q, p) = p^2 / (2 m) + (1 / 2) m ω_t^2 q^2`. -/
noncomputable def classicalHarmonicHam (m ω_t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2

/-- Definitional unfolding of `classicalHarmonicHam`. -/
theorem classicalHarmonicHam_def (m ω_t : ℝ) :
    classicalHarmonicHam m ω_t =
      fun z : ℝ × ℝ ↦ z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2 := by
  rfl

/-- Pointwise evaluation of `classicalHarmonicHam`. -/
@[simp]
theorem classicalHarmonicHam_apply (m ω_t : ℝ) (z : ℝ × ℝ) :
    classicalHarmonicHam m ω_t z = z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2 := by
  rfl

/-- Effective conformal-potential Hamiltonian for the uncertainty pair `(α, β)`:
`H_eff^(2)(α, β) = β^2 / (2 m) + (1 / 2) m ω_t^2 α^2 + ħ^2 / (8 m α^2)`. -/
noncomputable def effQuantumHam (ħ m ω_t : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2 + ħ ^ 2 / (8 * m * z.1 ^ 2)

/-- Definitional unfolding of `effQuantumHam`. -/
theorem effQuantumHam_def (ħ m ω_t : ℝ) :
    effQuantumHam ħ m ω_t = fun z : ℝ × ℝ ↦
      z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2 + ħ ^ 2 / (8 * m * z.1 ^ 2) := by
  rfl

/-- Pointwise evaluation of `effQuantumHam`. -/
@[simp]
theorem effQuantumHam_apply (ħ m ω_t : ℝ) (z : ℝ × ℝ) :
    effQuantumHam ħ m ω_t z =
      z.2 ^ 2 / (2 * m) + (1 / 2 : ℝ) * m * ω_t ^ 2 * z.1 ^ 2 + ħ ^ 2 / (8 * m * z.1 ^ 2) := by
  rfl

/-- Canonical product symplectic form on the doubled phase space `(q, p) × (α, β)` built via
`TauCeti.SymplecticForm.prod` on `TauCeti.stdSymplecticForm`. -/
noncomputable def doubledSymplecticForm : TauCeti.SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (TauCeti.stdSymplecticForm (V := ℝ)).prod (TauCeti.stdSymplecticForm (V := ℝ))

/-- Definitional unfolding of `doubledSymplecticForm`. -/
theorem doubledSymplecticForm_def :
    doubledSymplecticForm =
      (TauCeti.stdSymplecticForm (V := ℝ)).prod (TauCeti.stdSymplecticForm (V := ℝ)) := by
  rfl

/-- Coordinate formula for `doubledSymplecticForm`. -/
@[simp]
theorem doubledSymplecticForm_apply (u v : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledSymplecticForm u v =
      (u.1.1 * v.1.2 - u.1.2 * v.1.1) + (u.2.1 * v.2.2 - u.2.2 * v.2.1) := by
  simp only [doubledSymplecticForm_def, TauCeti.SymplecticForm.prod_apply,
    TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Total effective Hamiltonian `H_eff[(q, p), (α, β)] = H[q, p] + H_eff^(2)[α, β]`. -/
noncomputable def doubledEffHam (ħ m ω_t : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  classicalHarmonicHam m ω_t z.1 + effQuantumHam ħ m ω_t z.2

/-- Definitional unfolding of `doubledEffHam`. -/
theorem doubledEffHam_def (ħ m ω_t : ℝ) :
    doubledEffHam ħ m ω_t =
      fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ classicalHarmonicHam m ω_t z.1 + effQuantumHam ħ m ω_t z.2 := by
  rfl

/-- Pointwise evaluation of `doubledEffHam`. -/
@[simp]
theorem doubledEffHam_apply (ħ m ω_t : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) :
    doubledEffHam ħ m ω_t z = classicalHarmonicHam m ω_t z.1 + effQuantumHam ħ m ω_t z.2 := by
  rfl

/-! ### 3. Quantum Wavepackets, Moments, and Schrödinger Field Theory -/

/-- Squared `L²` norm `∫ x, ‖ψ x‖ ^ 2` of a Schwartz wave-function `ψ : 𝓢(ℝ, ℂ)`. -/
noncomputable def normSqIntegral (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  ∫ x : ℝ, ‖ψ x‖ ^ 2

/-- Definitional unfolding of `normSqIntegral`. -/
theorem normSqIntegral_def :
    normSqIntegral = fun ψ : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  rfl

/-- Evaluation formula for `normSqIntegral`. -/
@[simp]
theorem normSqIntegral_apply (ψ : 𝓢(ℝ, ℂ)) :
    normSqIntegral ψ = ∫ x : ℝ, ‖ψ x‖ ^ 2 := by
  rfl

/-- Position expectation value `⟨x̂⟩ = ∫ x, x * ‖ψ x‖ ^ 2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expX (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  ∫ x : ℝ, x * ‖ψ x‖ ^ 2

/-- Definitional unfolding of `expX`. -/
theorem expX_def : expX = fun ψ : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, x * ‖ψ x‖ ^ 2 := by
  rfl

/-- Evaluation formula for `expX`. -/
@[simp]
theorem expX_apply (ψ : 𝓢(ℝ, ℂ)) : expX ψ = ∫ x : ℝ, x * ‖ψ x‖ ^ 2 := by
  rfl

/-- Quadratic position expectation value `⟨x̂²⟩ = ∫ x, x ^ 2 * ‖ψ x‖ ^ 2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expX2 (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2

/-- Definitional unfolding of `expX2`. -/
theorem expX2_def : expX2 = fun ψ : 𝓢(ℝ, ℂ) ↦ ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 := by
  rfl

/-- Evaluation formula for `expX2`. -/
@[simp]
theorem expX2_apply (ψ : 𝓢(ℝ, ℂ)) : expX2 ψ = ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 := by
  rfl

/-- Momentum expectation value `⟨p̂⟩ = (-i ħ ∫ conj(ψ) ∂_x ψ).re` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expP (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv ψ x).re

/-- Definitional unfolding of `expP`. -/
theorem expP_def (ħ : ℝ) :
    expP ħ = fun ψ : 𝓢(ℝ, ℂ) ↦
      (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv ψ x).re := by
  rfl

/-- Evaluation formula for `expP`. -/
@[simp]
theorem expP_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expP ħ ψ = (-Complex.I * (ħ : ℂ) * ∫ x : ℝ, starRingEnd ℂ (ψ x) * deriv ψ x).re := by
  rfl

/-- Quadratic momentum expectation value `⟨p̂²⟩ = ħ ^ 2 ∫ ‖∂_x ψ‖ ^ 2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expP2 (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  ħ ^ 2 * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2

/-- Definitional unfolding of `expP2`. -/
theorem expP2_def (ħ : ℝ) :
    expP2 ħ = fun ψ : 𝓢(ℝ, ℂ) ↦ ħ ^ 2 * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2 := by
  rfl

/-- Evaluation formula for `expP2`. -/
@[simp]
theorem expP2_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expP2 ħ ψ = ħ ^ 2 * ∫ x : ℝ, ‖deriv ψ x‖ ^ 2 := by
  rfl

/-- Dilation expectation value `⟨D̂⟩ = ⟨(x̂ p̂ + p̂ x̂) / 2⟩` evaluated symmetrically as
`((-i ħ / 2) ∫ conj(ψ) (2 x ∂_x ψ + ψ)).re` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expD (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  ((-Complex.I * (ħ : ℂ) / 2) *
    ∫ x : ℝ, starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)).re

/-- Definitional unfolding of `expD`. -/
theorem expD_def (ħ : ℝ) :
    expD ħ = fun ψ : 𝓢(ℝ, ℂ) ↦ ((-Complex.I * (ħ : ℂ) / 2) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)).re := by
  rfl

/-- Evaluation formula for `expD`. -/
@[simp]
theorem expD_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expD ħ ψ = ((-Complex.I * (ħ : ℂ) / 2) *
      ∫ x : ℝ, starRingEnd ℂ (ψ x) * (2 * (x : ℂ) * deriv ψ x + ψ x)).re := by
  rfl

/-- Position variance `⟨x̂²⟩ - ⟨x̂⟩²` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expVarX (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  expX2 ψ - (expX ψ) ^ 2

/-- Definitional unfolding of `expVarX`. -/
theorem expVarX_def : expVarX = fun ψ : 𝓢(ℝ, ℂ) ↦ expX2 ψ - (expX ψ) ^ 2 := by
  rfl

/-- Evaluation formula for `expVarX`. -/
@[simp]
theorem expVarX_apply (ψ : 𝓢(ℝ, ℂ)) : expVarX ψ = expX2 ψ - (expX ψ) ^ 2 := by
  rfl

/-- Momentum variance `⟨p̂²⟩ - ⟨p̂⟩²` on `𝓢(ℝ, ℂ)`. -/
noncomputable def expVarP (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  expP2 ħ ψ - (expP ħ ψ) ^ 2

/-- Definitional unfolding of `expVarP`. -/
theorem expVarP_def (ħ : ℝ) : expVarP ħ = fun ψ : 𝓢(ℝ, ℂ) ↦ expP2 ħ ψ - (expP ħ ψ) ^ 2 := by
  rfl

/-- Evaluation formula for `expVarP`. -/
@[simp]
theorem expVarP_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    expVarP ħ ψ = expP2 ħ ψ - (expP ħ ψ) ^ 2 := by
  rfl

/-- Generalized position spread coordinate `α[ψ] = √(⟨x̂²⟩ - ⟨x̂⟩²)` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzWidthAlpha (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  Real.sqrt (expVarX ψ)

/-- Definitional unfolding of `schwartzWidthAlpha`. -/
theorem schwartzWidthAlpha_def :
    schwartzWidthAlpha = fun ψ : 𝓢(ℝ, ℂ) ↦ Real.sqrt (expVarX ψ) := by
  rfl

/-- Evaluation formula for `schwartzWidthAlpha`. -/
@[simp]
theorem schwartzWidthAlpha_apply (ψ : 𝓢(ℝ, ℂ)) :
    schwartzWidthAlpha ψ = Real.sqrt (expVarX ψ) := by
  rfl

/-- Generalized conjugate spread coordinate `β[ψ] = (⟨D̂⟩ - ⟨x̂⟩⟨p̂⟩) / α[ψ]` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schwartzWidthBeta (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  (expD ħ ψ - expX ψ * expP ħ ψ) / schwartzWidthAlpha ψ

/-- Definitional unfolding of `schwartzWidthBeta`. -/
theorem schwartzWidthBeta_def (ħ : ℝ) :
    schwartzWidthBeta ħ =
      fun ψ : 𝓢(ℝ, ℂ) ↦ (expD ħ ψ - expX ψ * expP ħ ψ) / schwartzWidthAlpha ψ := by
  rfl

/-- Evaluation formula for `schwartzWidthBeta`. -/
@[simp]
theorem schwartzWidthBeta_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schwartzWidthBeta ħ ψ = (expD ħ ψ - expX ψ * expP ħ ψ) / schwartzWidthAlpha ψ := by
  rfl

/-- Quadratic uncertainty Casimir `C[ψ] = ⟨x̂²⟩⟨p̂²⟩ - ⟨D̂⟩²` on `𝓢(ℝ, ℂ)`. -/
noncomputable def uncertaintyCasimir (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  expX2 ψ * expP2 ħ ψ - (expD ħ ψ) ^ 2

/-- Definitional unfolding of `uncertaintyCasimir`. -/
theorem uncertaintyCasimir_def (ħ : ℝ) :
    uncertaintyCasimir ħ = fun ψ : 𝓢(ℝ, ℂ) ↦ expX2 ψ * expP2 ħ ψ - (expD ħ ψ) ^ 2 := by
  rfl

/-- Evaluation formula for `uncertaintyCasimir`. -/
@[simp]
theorem uncertaintyCasimir_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    uncertaintyCasimir ħ ψ = expX2 ψ * expP2 ħ ψ - (expD ħ ψ) ^ 2 := by
  rfl

/-- Schrödinger field Hamiltonian
`H[ψ] = (ħ^2 / (2 m)) ∫ |∂_x ψ|^2 + (1 / 2) m ω_t^2 ∫ x^2 |ψ|^2` on `𝓢(ℝ, ℂ)`. -/
noncomputable def schrodingerFieldHam (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) : ℝ :=
  (ħ ^ 2 / (2 * m)) * (∫ x : ℝ, ‖deriv ψ x‖ ^ 2) +
    (1 / 2 : ℝ) * m * ω_t ^ 2 * ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2

/-- Definitional unfolding of `schrodingerFieldHam`. -/
theorem schrodingerFieldHam_def (ħ m ω_t : ℝ) :
    schrodingerFieldHam ħ m ω_t = fun ψ : 𝓢(ℝ, ℂ) ↦
      (ħ ^ 2 / (2 * m)) * (∫ x : ℝ, ‖deriv ψ x‖ ^ 2) +
        (1 / 2 : ℝ) * m * ω_t ^ 2 * ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 := by
  rfl

/-- Evaluation formula for `schrodingerFieldHam`. -/
@[simp]
theorem schrodingerFieldHam_apply (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerFieldHam ħ m ω_t ψ =
      (ħ ^ 2 / (2 * m)) * (∫ x : ℝ, ‖deriv ψ x‖ ^ 2) +
        (1 / 2 : ℝ) * m * ω_t ^ 2 * ∫ x : ℝ, x ^ 2 * ‖ψ x‖ ^ 2 := by
  rfl

/-- Schrödinger field Lagrangian `L[ψ, ψ̇] = ∫ Re(i ħ conj(ψ) ψ̇) - H[ψ]`. -/
noncomputable def schrodingerFieldLag (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ψ_dot : ℝ → ℂ) : ℝ :=
  (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ x) * ψ_dot x).re) -
    schrodingerFieldHam ħ m ω_t ψ

/-- Definitional unfolding of `schrodingerFieldLag`. -/
theorem schrodingerFieldLag_def (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    schrodingerFieldLag ħ m ω_t ψ = fun ψ_dot : ℝ → ℂ ↦
      (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ x) * ψ_dot x).re) -
        schrodingerFieldHam ħ m ω_t ψ := by
  rfl

/-- Evaluation formula for `schrodingerFieldLag`. -/
@[simp]
theorem schrodingerFieldLag_apply (ħ m ω_t : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ψ_dot : ℝ → ℂ) :
    schrodingerFieldLag ħ m ω_t ψ ψ_dot =
      (∫ x : ℝ, (Complex.I * (ħ : ℂ) * starRingEnd ℂ (ψ x) * ψ_dot x).re) -
        schrodingerFieldHam ħ m ω_t ψ := by
  rfl

/-- Predicate stating that `ψ : ℝ → ℝ → ℂ` is a classical solution on `I ⊆ ℝ` of the 1D
time-dependent harmonic Schrödinger PDE
`i ħ ∂_t ψ = -(ħ^2 / (2 m)) ∂_x^2 ψ + (1 / 2) m ω(t)^2 x^2 ψ`. -/
def IsSchrodingerSolOn (ħ m : ℝ) (ω : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, ∀ x : ℝ,
    DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
      DifferentiableAt ℝ (ψ t) x ∧
      DifferentiableAt ℝ (deriv (ψ t)) x ∧
      Complex.I * (ħ : ℂ) * deriv (fun s ↦ ψ s x) t =
        -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x +
          (1 / 2 : ℂ) * (m : ℂ) * ((ω t : ℂ) ^ 2) * ((x : ℂ) ^ 2) * ψ t x

/-- Definitional unfolding of `IsSchrodingerSolOn`. -/
theorem isSchrodingerSolOn_def (ħ m : ℝ) (ω : ℝ → ℝ) (ψ : ℝ → ℝ → ℂ) (I : Set ℝ) :
    IsSchrodingerSolOn ħ m ω ψ I =
      (∀ t ∈ I, ∀ x : ℝ,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
          DifferentiableAt ℝ (ψ t) x ∧
          DifferentiableAt ℝ (deriv (ψ t)) x ∧
          Complex.I * (ħ : ℂ) * deriv (fun s ↦ ψ s x) t =
            -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x +
              (1 / 2 : ℂ) * (m : ℂ) * ((ω t : ℂ) ^ 2) * ((x : ℂ) ^ 2) * ψ t x) := by
  rfl

/-- Pointwise characterization of `IsSchrodingerSolOn`. -/
@[simp]
theorem isSchrodingerSolOn_iff {ħ m : ℝ} {ω : ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} {I : Set ℝ} :
    IsSchrodingerSolOn ħ m ω ψ I ↔
      ∀ t ∈ I, ∀ x : ℝ,
        DifferentiableAt ℝ (fun s ↦ ψ s x) t ∧
          DifferentiableAt ℝ (ψ t) x ∧
          DifferentiableAt ℝ (deriv (ψ t)) x ∧
          Complex.I * (ħ : ℂ) * deriv (fun s ↦ ψ s x) t =
            -((ħ : ℂ) ^ 2 / (2 * (m : ℂ))) * deriv (deriv (ψ t)) x +
              (1 / 2 : ℂ) * (m : ℂ) * ((ω t : ℂ) ^ 2) * ((x : ℂ) ^ 2) * ψ t x := by
  rfl

/-- Complex Gaussian width parameter `A(α, β) = (1 / (4 α^2)) * (1 - i * (2 α β / ħ))`. -/
noncomputable def gaussianWidthA (ħ α β : ℝ) : ℂ :=
  ((1 / (4 * α ^ 2) : ℝ) : ℂ) * (1 - Complex.I * ((2 * α * β / ħ : ℝ) : ℂ))

/-- Definitional unfolding of `gaussianWidthA`. -/
theorem gaussianWidthA_def (ħ α β : ℝ) :
    gaussianWidthA ħ α β =
      ((1 / (4 * α ^ 2) : ℝ) : ℂ) * (1 - Complex.I * ((2 * α * β / ħ : ℝ) : ℂ)) := by
  rfl

/-- Real part of `gaussianWidthA` equals `1 / (4 * α ^ 2)`. -/
@[simp]
theorem gaussianWidthA_re (ħ α β : ℝ) :
    (gaussianWidthA ħ α β).re = 1 / (4 * α ^ 2) := by
  rw [gaussianWidthA_def]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.one_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.sub_im,
    Complex.one_im]
  ring

/-- Imaginary part of `gaussianWidthA` equals `-β / (2 * ħ * α)` when `α ≠ 0`. -/
@[simp]
theorem gaussianWidthA_im (ħ : ℝ) {α : ℝ} (hα : α ≠ 0) (β : ℝ) :
    (gaussianWidthA ħ α β).im = -β / (2 * ħ * α) := by
  rw [gaussianWidthA_def]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im,
    Complex.one_im, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  field_simp [hα]
  ring

/-- Normalized Gaussian amplitude factor `N(α) = 1 / √(α * √(2 * π))`. -/
noncomputable def gaussianNormFactor (α : ℝ) : ℝ :=
  1 / Real.sqrt (α * Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `gaussianNormFactor`. -/
theorem gaussianNormFactor_def :
    gaussianNormFactor = fun α ↦ 1 / Real.sqrt (α * Real.sqrt (2 * Real.pi)) := by
  rfl

/-- Evaluation formula for `gaussianNormFactor`. -/
@[simp]
theorem gaussianNormFactor_apply (α : ℝ) :
    gaussianNormFactor α = 1 / Real.sqrt (α * Real.sqrt (2 * Real.pi)) := by
  rfl

end Papers.arxiv_2212_09442
