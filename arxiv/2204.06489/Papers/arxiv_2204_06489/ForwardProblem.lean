module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Malovichko, A. Orazbayev, N. Khokhlov,
   "Iterative PDE-constrained optimization for seismic full-waveform inversion",
   arXiv:2204.06489 (v1), https://arxiv.org/abs/2204.06489. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian2D
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Acoustic Helmholtz Forward Problem and Forward-Operator Linearization

Formalizes the continuous and discrete acoustic frequency-domain forward problem and exact Fréchet
linearization of the discrete nonlinear forward map for seismic full-waveform inversion (FWI) from
Sections 1–3 of M. Malovichko, A. Orazbayev, and N. Khokhlov, *Iterative PDE-constrained
optimization for seismic full-waveform inversion* (`arXiv:2204.06489v1`), under standard Lean
axioms:

1. **Reduced-space Tikhonov objective**: `tikhonovObjective d F R γ = ‖d - F γ‖ ^ 2 + R γ`,
   lower bound by `R γ`, nonnegativity, exact data-match reduction, and unregularized case.
2. **Continuous 2D PML Helmholtz forward problem and observation operator**: `squaredSlowness`,
   `pmlHelmholtzOp` (linearity and undamped reduction), classical interior regularity guard
   `IsClassicalPMLReg`, Dirichlet BVP predicates `SatisfiesPMLHelmholtzPrelim`,
   `SatisfiesPMLHelmholtz`, core-support equivalence
   `satisfiesPMLHelmholtzPrelim_iff_of_coreSupport`, superposition (`satisfiesPMLHelmholtz_smul`,
   `satisfiesPMLHelmholtz_add`), multi-source `SatisfiesMultiSourceHelmholtz`, smooth witness
   `satisfiesPMLHelmholtz_standingWave2D` on `unitSquareDomain`, nontrivial complex-PML witness
   `exists_pmlHelmholtz_nontrivialPML_witness`, and receiver sampling `continuousObsOp`.
3. **Discrete multi-source Helmholtz and 2D finite-difference specialization**: block-diagonal
   `multiSourceMatrix` (decoupling, invertibility, block inverse), `discreteMassMatrix`,
   `discreteHelmholtzReal`, `helmholtzComplexBlock`, `fdHelmholtz2DReal`, zero-frequency positive
   definiteness, concrete `2 × 2` oscillatory indefiniteness with explicit left/right half-plane
   eigenvalues (`exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs`), and resonance at `ω = 2`.
4. **Nonlinear discrete forward map and exact Fréchet derivative**: `fieldCouplingBlock`,
   `multiSourceCoupling`, `frechetMatrix`, `frechetCLM`, `helmholtzComplexBlock_perturbation_sub`,
   `discreteForwardOp`, `multiSourceForwardOp`, and exact `HasFDerivAt` over `ℂ` and `ℝ`.

## Main declarations

* `Papers.arxiv_2204_06489.tikhonovObjective`, `Papers.arxiv_2204_06489.squaredSlowness`,
  `Papers.arxiv_2204_06489.pmlHelmholtzOp`, `Papers.arxiv_2204_06489.IsClassicalPMLReg`
* `Papers.arxiv_2204_06489.SatisfiesPMLHelmholtzPrelim`,
  `Papers.arxiv_2204_06489.SatisfiesPMLHelmholtz`,
  `Papers.arxiv_2204_06489.satisfiesPMLHelmholtzPrelim_iff_of_coreSupport`,
  `Papers.arxiv_2204_06489.satisfiesPMLHelmholtz_smul`,
  `Papers.arxiv_2204_06489.satisfiesPMLHelmholtz_add`,
  `Papers.arxiv_2204_06489.SatisfiesMultiSourceHelmholtz`
* `Papers.arxiv_2204_06489.unitSquareDomain`, `Papers.arxiv_2204_06489.standingWave2D`,
  `Papers.arxiv_2204_06489.satisfiesPMLHelmholtz_standingWave2D`,
  `Papers.arxiv_2204_06489.exists_pmlHelmholtz_nontrivialPML_witness`,
  `Papers.arxiv_2204_06489.continuousObsOp`, `Papers.arxiv_2204_06489.card_receiverIndex`
* `Papers.arxiv_2204_06489.multiSourceMatrix`, `Papers.arxiv_2204_06489.discreteMassMatrix`,
  `Papers.arxiv_2204_06489.discreteHelmholtzReal`,
  `Papers.arxiv_2204_06489.helmholtzComplexBlock`, `Papers.arxiv_2204_06489.fdHelmholtz2DReal`,
  `Papers.arxiv_2204_06489.exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs`,
  `Papers.arxiv_2204_06489.indefinite_and_isUnit_fdHelmholtz2DReal_two`
* `Papers.arxiv_2204_06489.fieldCouplingBlock`, `Papers.arxiv_2204_06489.multiSourceCoupling`,
  `Papers.arxiv_2204_06489.frechetMatrix`, `Papers.arxiv_2204_06489.frechetCLM`,
  `Papers.arxiv_2204_06489.helmholtzComplexBlock_perturbation_sub`,
  `Papers.arxiv_2204_06489.discreteForwardOp`, `Papers.arxiv_2204_06489.multiSourceForwardOp`,
  `Papers.arxiv_2204_06489.hasFDerivAt_discreteForwardOp`,
  `Papers.arxiv_2204_06489.hasFDerivAt_discreteForwardOp_real`,
  `Papers.arxiv_2204_06489.hasFDerivAt_multiSourceForwardOp`,
  `Papers.arxiv_2204_06489.hasFDerivAt_multiSourceForwardOp_real`

## Source correspondence

* Section 1 (`fwi-oc.tex`, lines 58–68): `tikhonovObjective`.
* Section 2, continuous forward problem (lines 140–240): `squaredSlowness`, `pmlHelmholtzOp`,
  `IsClassicalPMLReg`, `SatisfiesPMLHelmholtzPrelim`, `SatisfiesPMLHelmholtz`,
  `satisfiesPMLHelmholtzPrelim_iff_of_coreSupport`, `satisfiesPMLHelmholtz_smul`,
  `satisfiesPMLHelmholtz_add`, `SatisfiesMultiSourceHelmholtz`,
  `exists_pmlHelmholtz_nontrivialPML_witness`, `continuousObsOp`, `card_receiverIndex`.
* Section 2, discrete forward problem (lines 246–270; spectral remark, line 609):
  `multiSourceMatrix`, `discreteMassMatrix`, `discreteHelmholtzReal`, `helmholtzComplexBlock`,
  `fdHelmholtz2DReal`, `exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs`, and spectral
  positivity/indefiniteness witnesses.
* Section 3, nonlinear forward map and Fréchet operator (lines 279–284, 308–352; stacked coupling
  partition from Section 5, lines 536–576): `fieldCouplingBlock`, `multiSourceCoupling`,
  `frechetMatrix`, `frechetCLM`, `helmholtzComplexBlock_perturbation_sub`, `discreteForwardOp`,
  `multiSourceForwardOp`, `hasFDerivAt_discreteForwardOp`, `hasFDerivAt_multiSourceForwardOp`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2204_06489

/-! ### 1. Abstract Tikhonov-Type Full-Waveform Inversion Objective -/

section TikhonovObjective

/-- Abstract reduced-space Tikhonov-type full-waveform inversion objective
`‖d - F γ‖ ^ 2 + R γ` for observed data `d`, nonlinear forward operator `F`, and stabilizing
regularization functional `R`. -/
def tikhonovObjective {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (R : Prm → ℝ) (γ : Prm) : ℝ :=
  ‖d - F γ‖ ^ 2 + R γ

/-- Definitional unfolding of `tikhonovObjective`. -/
theorem tikhonovObjective_def {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (R : Prm → ℝ) (γ : Prm) :
    tikhonovObjective d F R γ = ‖d - F γ‖ ^ 2 + R γ := by rfl

/-- `tikhonovObjective d F R γ` is bounded below by the regularization term `R γ`. -/
theorem le_tikhonovObjective {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (R : Prm → ℝ) (γ : Prm) :
    R γ ≤ tikhonovObjective d F R γ := by
  rw [tikhonovObjective_def]
  linarith [sq_nonneg ‖d - F γ‖]

/-- `tikhonovObjective d F R γ` is nonnegative whenever `0 ≤ R γ`. -/
theorem tikhonovObjective_nonneg {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (R : Prm → ℝ) {γ : Prm} (hR : 0 ≤ R γ) :
    0 ≤ tikhonovObjective d F R γ :=
  hR.trans (le_tikhonovObjective d F R γ)

/-- When the predicted data matches the observed data (`F γ = d`), `tikhonovObjective` reduces to
the stabilizing term `R γ`. -/
theorem tikhonovObjective_eq_reg_of_eq {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (R : Prm → ℝ) {γ : Prm} (hF : F γ = d) :
    tikhonovObjective d F R γ = R γ := by simp [tikhonovObjective_def, hF]

/-- Omitting the stabilizing functional (`R = 0`) reduces `tikhonovObjective` to the squared
data-misfit seminorm `‖d - F γ‖ ^ 2`. -/
@[simp, grind =]
theorem tikhonovObjective_zero_reg {Prm Data : Type*} [SeminormedAddCommGroup Data]
    (d : Data) (F : Prm → Data) (γ : Prm) :
    tikhonovObjective d F 0 γ = ‖d - F γ‖ ^ 2 := by simp [tikhonovObjective_def]

end TikhonovObjective

/-! ### 2. Continuous 2D PML Helmholtz Forward Problem and Observation Operator -/

section ContinuousHelmholtz

/-- Squared acoustic P-wave slowness `γ(x, z) = c(x, z)⁻¹ ^ 2` associated with sound-speed field
`c : ℝ × ℝ → ℝ`. -/
noncomputable def squaredSlowness (c : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (c p)⁻¹ ^ 2

/-- Definitional unfolding of `squaredSlowness`. -/
theorem squaredSlowness_def (c : ℝ × ℝ → ℝ) :
    squaredSlowness c = fun p ↦ (c p)⁻¹ ^ 2 := by rfl

/-- Pointwise evaluation of `squaredSlowness`. -/
@[simp, grind =]
theorem squaredSlowness_apply (c : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    squaredSlowness c p = (c p)⁻¹ ^ 2 := by rfl

/-- Squared slowness is everywhere nonnegative. -/
theorem squaredSlowness_nonneg (c : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 ≤ squaredSlowness c p :=
  sq_nonneg _

/-- Squared slowness is strictly positive wherever the sound speed `c p` is nonzero. -/
theorem squaredSlowness_pos {c : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hc : c p ≠ 0) :
    0 < squaredSlowness c p :=
  sq_pos_of_ne_zero (inv_ne_zero hc)

/-- Continuous two-dimensional monochromatic acoustic Helmholtz operator with perfectly matched
layer (PML) profiles `X, Z : ℝ → ℂ`, circular frequency `ω : ℝ`, and squared slowness
`γ : ℝ × ℝ → ℝ`:
`-Z(z) ∂ₓ(X(x)⁻¹ ∂ₓ U) - X(x) ∂_z(Z(z)⁻¹ ∂_z U) - ω² γ(x, z) X(x) Z(z) U(x, z)`. -/
noncomputable def pmlHelmholtzOp (X Z : ℝ → ℂ) (ω : ℝ) (γ : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -Z p.2 * deriv (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U (x', p.2)) x) p.1 -
    X p.1 * deriv (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U (p.1, z')) z) p.2 -
    (ω : ℂ) ^ 2 * (γ p : ℂ) * X p.1 * Z p.2 * U p

/-- Definitional unfolding of `pmlHelmholtzOp`. -/
theorem pmlHelmholtzOp_def (X Z : ℝ → ℂ) (ω : ℝ) (γ : ℝ × ℝ → ℝ)
    (U : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    pmlHelmholtzOp X Z ω γ U p =
      -Z p.2 * deriv (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U (x', p.2)) x) p.1 -
        X p.1 * deriv (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U (p.1, z')) z) p.2 -
        (ω : ℂ) ^ 2 * (γ p : ℂ) * X p.1 * Z p.2 * U p := by rfl

/-- `pmlHelmholtzOp` maps the zero wavefield to zero. -/
@[simp, grind =]
theorem pmlHelmholtzOp_zero (X Z : ℝ → ℂ) (ω : ℝ) (γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    pmlHelmholtzOp X Z ω γ 0 p = 0 := by simp [pmlHelmholtzOp_def]

private lemma pmlFlux_smul_eq (P : ℝ → ℂ) (α : ℂ) (f : ℝ → ℂ) :
    (fun t ↦ (P t)⁻¹ * deriv (fun s ↦ α * f s) t) =
      fun t ↦ α * ((P t)⁻¹ * deriv f t) :=
  funext fun t ↦ by rw [deriv_const_mul_field]; ring

private lemma pmlFlux_add_eventuallyEq (P : ℝ → ℂ) (f₁ f₂ : ℝ → ℂ) (a : ℝ)
    (h₁ : ∀ᶠ t in nhds a, DifferentiableAt ℝ f₁ t)
    (h₂ : ∀ᶠ t in nhds a, DifferentiableAt ℝ f₂ t) :
    (fun t ↦ (P t)⁻¹ * deriv (fun s ↦ f₁ s + f₂ s) t) =ᶠ[nhds a]
      (fun t ↦ (P t)⁻¹ * deriv f₁ t) + fun t ↦ (P t)⁻¹ * deriv f₂ t := by
  filter_upwards [h₁, h₂] with t a₁ a₂
  change (P t)⁻¹ * deriv (f₁ + f₂) t = (P t)⁻¹ * deriv f₁ t + (P t)⁻¹ * deriv f₂ t
  rw [(a₁.hasDerivAt.add a₂.hasDerivAt).deriv, mul_add]

/-- `pmlHelmholtzOp` commutes with complex scalar multiplication. -/
@[simp, grind =]
theorem pmlHelmholtzOp_smul (X Z : ℝ → ℂ) (ω : ℝ) (γ : ℝ × ℝ → ℝ)
    (α : ℂ) (U : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    pmlHelmholtzOp X Z ω γ (α • U) p = α * pmlHelmholtzOp X Z ω γ U p := by
  rw [pmlHelmholtzOp_def, pmlHelmholtzOp_def]
  have hx := pmlFlux_smul_eq X α (fun x' ↦ U (x', p.2))
  have hz := pmlFlux_smul_eq Z α (fun z' ↦ U (p.1, z'))
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx, hz, deriv_const_mul_field, deriv_const_mul_field]
  ring

/-- Additivity of `pmlHelmholtzOp` at `p` under coordinate-slice differentiability of `U₁` and
`U₂` in neighborhoods of `p.1` and `p.2`. -/
theorem pmlHelmholtzOp_add (X Z : ℝ → ℂ) (ω : ℝ) (γ : ℝ × ℝ → ℝ)
    (U₁ U₂ : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (hx₁ : ∀ᶠ x in nhds p.1, DifferentiableAt ℝ (fun x' ↦ U₁ (x', p.2)) x)
    (hx₂ : ∀ᶠ x in nhds p.1, DifferentiableAt ℝ (fun x' ↦ U₂ (x', p.2)) x)
    (hx₁' : DifferentiableAt ℝ (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U₁ (x', p.2)) x) p.1)
    (hx₂' : DifferentiableAt ℝ (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U₂ (x', p.2)) x) p.1)
    (hz₁ : ∀ᶠ z in nhds p.2, DifferentiableAt ℝ (fun z' ↦ U₁ (p.1, z')) z)
    (hz₂ : ∀ᶠ z in nhds p.2, DifferentiableAt ℝ (fun z' ↦ U₂ (p.1, z')) z)
    (hz₁' : DifferentiableAt ℝ (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U₁ (p.1, z')) z) p.2)
    (hz₂' : DifferentiableAt ℝ (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U₂ (p.1, z')) z) p.2) :
    pmlHelmholtzOp X Z ω γ (U₁ + U₂) p =
      pmlHelmholtzOp X Z ω γ U₁ p + pmlHelmholtzOp X Z ω γ U₂ p := by
  have hx_eq := pmlFlux_add_eventuallyEq X _ _ p.1 hx₁ hx₂
  have hz_eq := pmlFlux_add_eventuallyEq Z _ _ p.2 hz₁ hz₂
  rw [pmlHelmholtzOp_def, pmlHelmholtzOp_def, pmlHelmholtzOp_def]
  simp only [Pi.add_apply]
  rw [hx_eq.deriv_eq, hz_eq.deriv_eq, (hx₁'.hasDerivAt.add hx₂'.hasDerivAt).deriv,
    (hz₁'.hasDerivAt.add hz₂'.hasDerivAt).deriv]
  ring

/-- Without PML damping (`X = 1` and `Z = 1`), `pmlHelmholtzOp` reduces to the standard isotropic
2D Helmholtz operator `-∂ₓₓ U - ∂_{zz} U - ω² γ U`. -/
@[simp, grind =]
theorem pmlHelmholtzOp_one_one (ω : ℝ) (γ : ℝ × ℝ → ℝ) (U : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    pmlHelmholtzOp 1 1 ω γ U p =
      -deriv (deriv fun x ↦ U (x, p.2)) p.1 -
        deriv (deriv fun z ↦ U (p.1, z)) p.2 -
        (ω : ℂ) ^ 2 * (γ p : ℂ) * U p := by simp [pmlHelmholtzOp_def]

/-- Classical interior regularity and nonvanishing PML profile guard on `Ω`, preventing `0⁻¹ = 0`
and `deriv = 0` totalization artefacts in `pmlHelmholtzOp`. -/
def IsClassicalPMLReg (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (U : ℝ × ℝ → ℂ) : Prop :=
  ∀ p ∈ Ω,
    X p.1 ≠ 0 ∧ Z p.2 ≠ 0 ∧
    (∀ᶠ x in nhds p.1, DifferentiableAt ℝ (fun x' ↦ U (x', p.2)) x) ∧
    DifferentiableAt ℝ (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U (x', p.2)) x) p.1 ∧
    (∀ᶠ z in nhds p.2, DifferentiableAt ℝ (fun z' ↦ U (p.1, z')) z) ∧
    DifferentiableAt ℝ (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U (p.1, z')) z) p.2

/-- Definitional unfolding of `IsClassicalPMLReg`. -/
theorem isClassicalPMLReg_def (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (U : ℝ × ℝ → ℂ) :
    IsClassicalPMLReg Ω X Z U ↔
      ∀ p ∈ Ω,
        X p.1 ≠ 0 ∧ Z p.2 ≠ 0 ∧
        (∀ᶠ x in nhds p.1, DifferentiableAt ℝ (fun x' ↦ U (x', p.2)) x) ∧
        DifferentiableAt ℝ (fun x ↦ (X x)⁻¹ * deriv (fun x' ↦ U (x', p.2)) x) p.1 ∧
        (∀ᶠ z in nhds p.2, DifferentiableAt ℝ (fun z' ↦ U (p.1, z')) z) ∧
        DifferentiableAt ℝ (fun z ↦ (Z z)⁻¹ * deriv (fun z' ↦ U (p.1, z')) z) p.2 := by rfl

/-- Preliminary continuous 2D PML Helmholtz homogeneous Dirichlet boundary-value problem on `Ω`:
`IsClassicalPMLReg Ω X Z U`, `pmlHelmholtzOp X Z ω γ U p = X p.1 * Z p.2 * F p` on `Ω`, and
`U p = 0` on `frontier Ω`. -/
def SatisfiesPMLHelmholtzPrelim (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : ℝ × ℝ → ℂ) : Prop :=
  IsClassicalPMLReg Ω X Z U ∧
    (∀ p ∈ Ω, pmlHelmholtzOp X Z ω γ U p = X p.1 * Z p.2 * F p) ∧
    ∀ p ∈ frontier Ω, U p = 0

/-- Definitional unfolding of `SatisfiesPMLHelmholtzPrelim`. -/
theorem satisfiesPMLHelmholtzPrelim_def (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : ℝ × ℝ → ℂ) :
    SatisfiesPMLHelmholtzPrelim Ω X Z ω γ F U ↔
      IsClassicalPMLReg Ω X Z U ∧
        (∀ p ∈ Ω, pmlHelmholtzOp X Z ω γ U p = X p.1 * Z p.2 * F p) ∧
        ∀ p ∈ frontier Ω, U p = 0 := by rfl

/-- Compact continuous 2D PML Helmholtz homogeneous Dirichlet boundary-value problem on `Ω`:
`IsClassicalPMLReg Ω X Z U`, `pmlHelmholtzOp X Z ω γ U p = F p` on `Ω`, and `U p = 0` on
`frontier Ω`. -/
def SatisfiesPMLHelmholtz (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : ℝ × ℝ → ℂ) : Prop :=
  IsClassicalPMLReg Ω X Z U ∧
    (∀ p ∈ Ω, pmlHelmholtzOp X Z ω γ U p = F p) ∧
    ∀ p ∈ frontier Ω, U p = 0

/-- Definitional unfolding of `SatisfiesPMLHelmholtz`. -/
theorem satisfiesPMLHelmholtz_def (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : ℝ × ℝ → ℂ) :
    SatisfiesPMLHelmholtz Ω X Z ω γ F U ↔
      IsClassicalPMLReg Ω X Z U ∧
        (∀ p ∈ Ω, pmlHelmholtzOp X Z ω γ U p = F p) ∧
        ∀ p ∈ frontier Ω, U p = 0 := by rfl

/-- Core-domain source-support equivalence: when the PML damping profiles satisfy `X = 1` and
`Z = 1` throughout a core region `Ωcore ⊆ Ω` and the source `F` vanishes on `Ω \ Ωcore`, the
preliminary right-hand side `X Z F` coincides with `F` throughout `Ω`, so
`SatisfiesPMLHelmholtzPrelim` and `SatisfiesPMLHelmholtz` are equivalent. -/
theorem satisfiesPMLHelmholtzPrelim_iff_of_coreSupport
    {Ω Ωcore : Set (ℝ × ℝ)} {X Z : ℝ → ℂ} {ω : ℝ} {γ : ℝ × ℝ → ℝ} {F U : ℝ × ℝ → ℂ}
    (hXZ : ∀ p ∈ Ωcore, X p.1 = 1 ∧ Z p.2 = 1)
    (hsupp : ∀ p ∈ Ω, p ∉ Ωcore → F p = 0) :
    SatisfiesPMLHelmholtzPrelim Ω X Z ω γ F U ↔ SatisfiesPMLHelmholtz Ω X Z ω γ F U := by
  have hrhs : ∀ p ∈ Ω, X p.1 * Z p.2 * F p = F p := fun p hp ↦ by
    by_cases hcore : p ∈ Ωcore
    · obtain ⟨hX, hZ⟩ := hXZ p hcore; simp [hX, hZ]
    · simp [hsupp p hp hcore]
  exact and_congr_right fun _ ↦ and_congr_left'
    ⟨fun h p hp ↦ (h p hp).trans (hrhs p hp), fun h p hp ↦ (h p hp).trans (hrhs p hp).symm⟩

/-- Complex scalar superposition for `SatisfiesPMLHelmholtz`. -/
theorem satisfiesPMLHelmholtz_smul {Ω : Set (ℝ × ℝ)} {X Z : ℝ → ℂ} {ω : ℝ} {γ : ℝ × ℝ → ℝ}
    {F U : ℝ × ℝ → ℂ} (α : ℂ) (h : SatisfiesPMLHelmholtz Ω X Z ω γ F U) :
    SatisfiesPMLHelmholtz Ω X Z ω γ (α • F) (α • U) := by
  rcases h with ⟨hreg, hpde, hbc⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ by simp [hbc p hp]⟩
  · rcases hreg p hp with ⟨hX, hZ, hx, hx', hz, hz'⟩
    exact ⟨hX, hZ, hx.mono fun _ hd ↦ hd.const_mul α,
      (pmlFlux_smul_eq X α _) ▸ hx'.const_mul α,
      hz.mono fun _ hd ↦ hd.const_mul α,
      (pmlFlux_smul_eq Z α _) ▸ hz'.const_mul α⟩
  · rw [pmlHelmholtzOp_smul, hpde p hp]; rfl

/-- Additive superposition for `SatisfiesPMLHelmholtz`. -/
theorem satisfiesPMLHelmholtz_add {Ω : Set (ℝ × ℝ)} {X Z : ℝ → ℂ} {ω : ℝ} {γ : ℝ × ℝ → ℝ}
    {F₁ F₂ U₁ U₂ : ℝ × ℝ → ℂ} (h₁ : SatisfiesPMLHelmholtz Ω X Z ω γ F₁ U₁)
    (h₂ : SatisfiesPMLHelmholtz Ω X Z ω γ F₂ U₂) :
    SatisfiesPMLHelmholtz Ω X Z ω γ (F₁ + F₂) (U₁ + U₂) := by
  rcases h₁ with ⟨hreg₁, hpde₁, hbc₁⟩
  rcases h₂ with ⟨hreg₂, hpde₂, hbc₂⟩
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ by simp [hbc₁ p hp, hbc₂ p hp]⟩
  · rcases hreg₁ p hp with ⟨hX, hZ, hx₁, hx₁', hz₁, hz₁'⟩
    rcases hreg₂ p hp with ⟨_, _, hx₂, hx₂', hz₂, hz₂'⟩
    exact ⟨hX, hZ, (hx₁.and hx₂).mono fun _ ⟨a, b⟩ ↦ a.add b,
      (hx₁'.add hx₂').congr_of_eventuallyEq (pmlFlux_add_eventuallyEq X _ _ p.1 hx₁ hx₂),
      (hz₁.and hz₂).mono fun _ ⟨a, b⟩ ↦ a.add b,
      (hz₁'.add hz₂').congr_of_eventuallyEq (pmlFlux_add_eventuallyEq Z _ _ p.2 hz₁ hz₂)⟩
  · rcases hreg₁ p hp with ⟨_, _, hx₁, hx₁', hz₁, hz₁'⟩
    rcases hreg₂ p hp with ⟨_, _, hx₂, hx₂', hz₂, hz₂'⟩
    rw [pmlHelmholtzOp_add X Z ω γ U₁ U₂ p hx₁ hx₂ hx₁' hx₂' hz₁ hz₂ hz₁' hz₂',
      hpde₁ p hp, hpde₂ p hp]; rfl

/-- Multi-source continuous 2D PML Helmholtz boundary-value problem for `K` independent
monochromatic sources bundled as direct products `F, U : Fin K → ℝ × ℝ → ℂ`. -/
def SatisfiesMultiSourceHelmholtz (K : ℕ) (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : Fin K → ℝ × ℝ → ℂ) : Prop :=
  (∀ k, IsClassicalPMLReg Ω X Z (U k)) ∧
    (∀ p ∈ Ω, (fun k ↦ pmlHelmholtzOp X Z ω γ (U k) p) = fun k ↦ F k p) ∧
    ∀ p ∈ frontier Ω, (fun k ↦ U k p) = 0

/-- Definitional unfolding of `SatisfiesMultiSourceHelmholtz`. -/
theorem satisfiesMultiSourceHelmholtz_def (K : ℕ) (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : Fin K → ℝ × ℝ → ℂ) :
    SatisfiesMultiSourceHelmholtz K Ω X Z ω γ F U ↔
      (∀ k, IsClassicalPMLReg Ω X Z (U k)) ∧
        (∀ p ∈ Ω, (fun k ↦ pmlHelmholtzOp X Z ω γ (U k) p) = fun k ↦ F k p) ∧
        ∀ p ∈ frontier Ω, (fun k ↦ U k p) = 0 := by rfl

/-- The bundled `K`-source continuous Helmholtz system holds iff each individual source `k : Fin K`
satisfies `SatisfiesPMLHelmholtz`. -/
@[simp, grind =]
theorem satisfiesMultiSourceHelmholtz_iff (K : ℕ) (Ω : Set (ℝ × ℝ)) (X Z : ℝ → ℂ) (ω : ℝ)
    (γ : ℝ × ℝ → ℝ) (F U : Fin K → ℝ × ℝ → ℂ) :
    SatisfiesMultiSourceHelmholtz K Ω X Z ω γ F U ↔
      ∀ k : Fin K, SatisfiesPMLHelmholtz Ω X Z ω γ (F k) (U k) := by
  simp only [SatisfiesMultiSourceHelmholtz, SatisfiesPMLHelmholtz, funext_iff, Pi.zero_apply]
  exact ⟨fun ⟨hreg, hpde, hbc⟩ k ↦ ⟨hreg k, fun p hp ↦ hpde p hp k, fun p hp ↦ hbc p hp k⟩,
    fun h ↦ ⟨fun k ↦ (h k).1, fun p hp k ↦ (h k).2.1 p hp, fun p hp k ↦ (h k).2.2 p hp⟩⟩

/-- Canonical bounded open unit-square computational domain `(0, 1) × (0, 1) ⊆ ℝ × ℝ`. -/
def unitSquareDomain : Set (ℝ × ℝ) := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1

/-- Definitional unfolding of `unitSquareDomain`. -/
theorem unitSquareDomain_def :
    unitSquareDomain = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by rfl

/-- Pointwise membership characterization for `unitSquareDomain`. -/
@[simp, grind =]
theorem mem_unitSquareDomain (p : ℝ × ℝ) :
    p ∈ unitSquareDomain ↔ (0 < p.1 ∧ p.1 < 1) ∧ 0 < p.2 ∧ p.2 < 1 := by rfl

/-- `unitSquareDomain` is an open subset of `ℝ × ℝ`. -/
theorem isOpen_unitSquareDomain : IsOpen unitSquareDomain := isOpen_Ioo.prod isOpen_Ioo

/-- `unitSquareDomain` is bounded in `ℝ × ℝ`. -/
theorem isBounded_unitSquareDomain : Bornology.IsBounded unitSquareDomain :=
  (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)

/-- Fundamental smooth Dirichlet standing wave `sin(π x) sin(π z)` on `ℝ × ℝ`, promoted to `ℂ`. -/
noncomputable def standingWave2D (p : ℝ × ℝ) : ℂ :=
  Complex.ofReal (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2))

/-- Definitional unfolding of `standingWave2D`. -/
theorem standingWave2D_def (p : ℝ × ℝ) :
    standingWave2D p = Complex.ofReal (Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2)) := by
  rfl

/-- Pointwise evaluation of `standingWave2D`. -/
@[simp, grind =]
theorem standingWave2D_apply (p : ℝ × ℝ) :
    standingWave2D p = ((Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) : ℝ) : ℂ) := by rfl

/-- `standingWave2D` is nonzero (evaluating to `1` at the domain center `(1 / 2, 1 / 2)`). -/
theorem standingWave2D_ne_zero : standingWave2D ≠ 0 := by
  intro h
  have hmid : standingWave2D (1 / 2, 1 / 2) = 1 := by
    rw [standingWave2D_apply]
    have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]; norm_num
  rw [h, Pi.zero_apply] at hmid
  exact zero_ne_one hmid

/-- `standingWave2D` vanishes identically on `frontier unitSquareDomain`. -/
theorem standingWave2D_eq_zero_on_frontier {p : ℝ × ℝ} (hp : p ∈ frontier unitSquareDomain) :
    standingWave2D p = 0 := by
  rcases p with ⟨x, z⟩
  rw [unitSquareDomain_def, frontier_prod_eq, frontier_Ioo zero_lt_one] at hp
  rcases hp with ⟨_, rfl | rfl⟩ | ⟨rfl | rfl, _⟩ <;> simp [standingWave2D_apply]

private lemma hasDerivAt_sin_pi_mul_const (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Real.sin (Real.pi * s) * c : ℝ) : ℂ))
      ((Real.pi * c * Real.cos (Real.pi * t) : ℝ) : ℂ) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi * r) (Real.pi * 1) t :=
    (hasDerivAt_id t).const_mul Real.pi
  have hsin : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r))
      (Real.cos (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_sin (Real.pi * t)).comp t hlin
  have h : HasDerivAt (fun r : ℝ ↦ Real.sin (Real.pi * r) * c)
      (Real.pi * c * Real.cos (Real.pi * t)) t := by
    convert hsin.mul_const c using 1; ring
  exact h.ofReal_comp

private lemma hasDerivAt_cos_pi_mul_const (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((Real.pi * c * Real.cos (Real.pi * s) : ℝ) : ℂ))
      ((-Real.pi ^ 2 * (Real.sin (Real.pi * t) * c) : ℝ) : ℂ) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ Real.pi * r) (Real.pi * 1) t :=
    (hasDerivAt_id t).const_mul Real.pi
  have hcos : HasDerivAt (fun r : ℝ ↦ Real.cos (Real.pi * r))
      (-Real.sin (Real.pi * t) * (Real.pi * 1)) t :=
    (Real.hasDerivAt_cos (Real.pi * t)).comp t hlin
  have h : HasDerivAt (fun r : ℝ ↦ Real.pi * c * Real.cos (Real.pi * r))
      (-Real.pi ^ 2 * (Real.sin (Real.pi * t) * c)) t := by
    convert hcos.const_mul (Real.pi * c) using 1; ring
  exact h.ofReal_comp

private lemma deriv_deriv_sin_pi_mul_const (c t : ℝ) :
    deriv (deriv fun s : ℝ ↦ ((Real.sin (Real.pi * s) * c : ℝ) : ℂ)) t =
      ((-Real.pi ^ 2 * (Real.sin (Real.pi * t) * c) : ℝ) : ℂ) := by
  have hd1 : (deriv fun s : ℝ ↦ ((Real.sin (Real.pi * s) * c : ℝ) : ℂ)) =
      fun s ↦ ((Real.pi * c * Real.cos (Real.pi * s) : ℝ) : ℂ) :=
    funext fun s ↦ (hasDerivAt_sin_pi_mul_const c s).deriv
  rw [hd1]; exact (hasDerivAt_cos_pi_mul_const c t).deriv

/-- Action of the undamped Helmholtz operator `pmlHelmholtzOp 1 1 ω (fun _ ↦ γ₀)` on
`standingWave2D`. -/
theorem pmlHelmholtzOp_standingWave2D (ω γ₀ : ℝ) (p : ℝ × ℝ) :
    pmlHelmholtzOp 1 1 ω (fun _ ↦ γ₀) standingWave2D p =
      ((2 * Real.pi ^ 2 - ω ^ 2 * γ₀ : ℝ) : ℂ) * standingWave2D p := by
  rw [pmlHelmholtzOp_one_one]
  have hx_eq : (fun x ↦ standingWave2D (x, p.2)) =
      fun x ↦ ((Real.sin (Real.pi * x) * Real.sin (Real.pi * p.2) : ℝ) : ℂ) :=
    funext fun x ↦ standingWave2D_apply (x, p.2)
  have hz_eq : (fun z ↦ standingWave2D (p.1, z)) =
      fun z ↦ ((Real.sin (Real.pi * z) * Real.sin (Real.pi * p.1) : ℝ) : ℂ) :=
    funext fun z ↦ by simp [standingWave2D_apply, mul_comm]
  rw [hx_eq, hz_eq, deriv_deriv_sin_pi_mul_const, deriv_deriv_sin_pi_mul_const,
    standingWave2D_apply]
  push_cast; ring

/-- Non-vacuous continuous Helmholtz witness on the bounded domain `unitSquareDomain`:
`standingWave2D` is nonzero and satisfies `SatisfiesPMLHelmholtz` with `X = 1`, `Z = 1`, constant
squared slowness `γ₀`, and right-hand side `(2 π² - ω² γ₀) U`. -/
theorem satisfiesPMLHelmholtz_standingWave2D (ω γ₀ : ℝ) :
    Bornology.IsBounded unitSquareDomain ∧
      standingWave2D ≠ 0 ∧
      SatisfiesPMLHelmholtz unitSquareDomain 1 1 ω (fun _ ↦ γ₀)
        (fun p ↦ ((2 * Real.pi ^ 2 - ω ^ 2 * γ₀ : ℝ) : ℂ) * standingWave2D p)
        standingWave2D := by
  refine ⟨isBounded_unitSquareDomain, standingWave2D_ne_zero, ?_,
    fun p _ ↦ pmlHelmholtzOp_standingWave2D ω γ₀ p,
    fun _ hp ↦ standingWave2D_eq_zero_on_frontier hp⟩
  intro p _
  have hx_eq : (fun x ↦ standingWave2D (x, p.2)) =
      fun x ↦ ((Real.sin (Real.pi * x) * Real.sin (Real.pi * p.2) : ℝ) : ℂ) :=
    funext fun x ↦ standingWave2D_apply (x, p.2)
  have hz_eq : (fun z ↦ standingWave2D (p.1, z)) =
      fun z ↦ ((Real.sin (Real.pi * z) * Real.sin (Real.pi * p.1) : ℝ) : ℂ) :=
    funext fun z ↦ by simp [standingWave2D_apply, mul_comm]
  have hdx : (fun x ↦ ((1 : ℝ → ℂ) x)⁻¹ * deriv (fun x' ↦ standingWave2D (x', p.2)) x) =
      fun x ↦ ((Real.pi * Real.sin (Real.pi * p.2) * Real.cos (Real.pi * x) : ℝ) : ℂ) :=
    funext fun x ↦ by rw [hx_eq, (hasDerivAt_sin_pi_mul_const _ x).deriv]; simp
  have hdz : (fun z ↦ ((1 : ℝ → ℂ) z)⁻¹ * deriv (fun z' ↦ standingWave2D (p.1, z')) z) =
      fun z ↦ ((Real.pi * Real.sin (Real.pi * p.1) * Real.cos (Real.pi * z) : ℝ) : ℂ) :=
    funext fun z ↦ by rw [hz_eq, (hasDerivAt_sin_pi_mul_const _ z).deriv]; simp
  exact ⟨one_ne_zero, one_ne_zero,
    Filter.Eventually.of_forall fun x ↦
      hx_eq ▸ (hasDerivAt_sin_pi_mul_const (Real.sin (Real.pi * p.2)) x).differentiableAt,
    hdx ▸ (hasDerivAt_cos_pi_mul_const (Real.sin (Real.pi * p.2)) p.1).differentiableAt,
    Filter.Eventually.of_forall fun z ↦
      hz_eq ▸ (hasDerivAt_sin_pi_mul_const (Real.sin (Real.pi * p.1)) z).differentiableAt,
    hdz ▸ (hasDerivAt_cos_pi_mul_const (Real.sin (Real.pi * p.1)) p.2).differentiableAt⟩

private lemma hasDerivAt_ite_Ioo {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (h1 : f (1 / 4) = 0) (h1' : f' (1 / 4) = 0) (h3 : f (3 / 4) = 0) (h3' : f' (3 / 4) = 0)
    (t : ℝ) :
    HasDerivAt (fun s ↦ if 1 / 4 < s ∧ s < 3 / 4 then f s else 0)
      (if 1 / 4 < t ∧ t < 3 / 4 then f' t else 0) t := by
  let g : ℝ → ℝ := fun s ↦ if 1 / 4 < s ∧ s < 3 / 4 then f s else 0
  change HasDerivAt g _ t
  by_cases ht : 1 / 4 < t ∧ t < 3 / 4
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
    refine (hf t).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    rcases lt_or_ge t (1 / 4) with hlt | hge
    · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hs h.1).elim
    · rcases lt_or_ge (3 / 4) t with hgt | hle
      · refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
        exact ite_eq_right_iff.mpr fun h ↦ (not_lt_of_gt hs h.2).elim
      · have hbd : t = 1 / 4 ∨ t = 3 / 4 := by
          rcases eq_or_lt_of_le hge with rfl | h1t; · exact Or.inl rfl
          rcases eq_or_lt_of_le hle with rfl | ht3; · exact Or.inr rfl
          exact (ht ⟨h1t, ht3⟩).elim
        have hft : f t = 0 ∧ f' t = 0 := by rcases hbd with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
        have hgt : g t = 0 := ite_eq_right_iff.mpr fun h ↦ (ht h).elim
        have hfo : f =o[nhds t] fun s ↦ s - t := by
          simpa [hft.1, hft.2] using hasDerivAt_iff_isLittleO.mp (hf t)
        have hleO : g =O[nhds t] f := Asymptotics.IsBigO.of_bound 1
          (Filter.Eventually.of_forall fun s ↦ by
            dsimp [g]; simp only [one_mul]; split_ifs <;> simp)
        exact hasDerivAt_iff_isLittleO.mpr (by simpa [hgt] using hleO.trans_isLittleO hfo)

/-- Nontrivial complex-PML and multi-source (`K = 2`) non-vacuity witness on `unitSquareDomain`
with undamped core `Ωcore = (1 / 4, 3 / 4) × (1 / 4, 3 / 4)`: constructs complex PML profiles
`X = Z` equal to `1` on `Ωcore` and nontrivial in the PML frame, together with a nonzero `C²`
core-supported wavefield `U` and nonzero core-supported source `F` jointly inhabiting
`SatisfiesPMLHelmholtzPrelim`, `SatisfiesPMLHelmholtz`,
`satisfiesPMLHelmholtzPrelim_iff_of_coreSupport`, and `SatisfiesMultiSourceHelmholtz`. -/
theorem exists_pmlHelmholtz_nontrivialPML_witness :
    let Ωcore : Set (ℝ × ℝ) := Set.Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Set.Ioo (1 / 4 : ℝ) (3 / 4)
    ∃ (X Z : ℝ → ℂ) (F U : ℝ × ℝ → ℂ),
      (∀ p ∈ Ωcore, X p.1 = 1 ∧ Z p.2 = 1) ∧
      (∃ p ∈ unitSquareDomain, X p.1 ≠ 1 ∧ Z p.2 ≠ 1) ∧
      U ≠ 0 ∧ F ≠ 0 ∧
      (∀ p ∈ unitSquareDomain, p ∉ Ωcore → F p = 0) ∧
      SatisfiesPMLHelmholtzPrelim unitSquareDomain X Z 0 (fun _ ↦ 1) F U ∧
      SatisfiesPMLHelmholtz unitSquareDomain X Z 0 (fun _ ↦ 1) F U ∧
      SatisfiesMultiSourceHelmholtz 2 unitSquareDomain X Z 0 (fun _ ↦ 1)
        (fun _ ↦ F) (fun _ ↦ U) := by
  intro Ωcore
  let φ : ℝ → ℝ := fun t ↦
    if t ≤ 1 / 4 then (1 / 4 - t) ^ 2 else if 3 / 4 ≤ t then (t - 3 / 4) ^ 2 else 0
  let X : ℝ → ℂ := fun t ↦ 1 + Complex.I * (φ t : ℂ)
  let u : ℝ → ℝ := fun t ↦ 1 / 16 - (t - 1 / 2) * (t - 1 / 2)
  let q : ℝ → ℝ := fun t ↦ u t * u t * u t
  let q' : ℝ → ℝ := fun t ↦ -6 * (t - 1 / 2) * u t * u t
  let q'' : ℝ → ℝ := fun t ↦ -6 * u t * u t + 24 * (t - 1 / 2) * (t - 1 / 2) * u t
  let b : ℝ → ℝ := fun t ↦ if 1 / 4 < t ∧ t < 3 / 4 then q t else 0
  let b' : ℝ → ℝ := fun t ↦ if 1 / 4 < t ∧ t < 3 / 4 then q' t else 0
  let b'' : ℝ → ℝ := fun t ↦ if 1 / 4 < t ∧ t < 3 / 4 then q'' t else 0
  let U : ℝ × ℝ → ℂ := fun p ↦ ((b p.1 * b p.2 : ℝ) : ℂ)
  let F : ℝ × ℝ → ℂ := pmlHelmholtzOp X X 0 (fun _ ↦ 1) U
  have hX_ne : ∀ t, X t ≠ 0 := fun t h ↦ by have := congrArg Complex.re h; simp [X] at this
  have hX_core : ∀ t, 1 / 4 < t → t < 3 / 4 → X t = 1 := fun t h1 h3 ↦ by
    have hφ : φ t = 0 := by
      dsimp only [φ]
      rw [ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt h1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt h3 h).elim]
    simp [X, hφ]
  have hXZ : ∀ p ∈ Ωcore, X p.1 = 1 ∧ X p.2 = 1 := fun p hp ↦
    ⟨hX_core p.1 hp.1.1 hp.1.2, hX_core p.2 hp.2.1 hp.2.2⟩
  have hX_nontriv : ∃ p ∈ unitSquareDomain, X p.1 ≠ 1 ∧ X p.2 ≠ 1 := by
    refine ⟨(1 / 8, 1 / 8), by norm_num [mem_unitSquareDomain], ?_, ?_⟩ <;>
    · intro h; have := congrArg Complex.im h; simp [X, φ] at this; norm_num at this
  have hu : ∀ t, HasDerivAt u (-2 * (t - 1 / 2)) t := fun t ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (1 / 2 : ℝ)
    convert (hl.fun_mul hl).const_sub (1 / 16 : ℝ) using 1; ring
  have hq : ∀ t, HasDerivAt q (q' t) t := fun t ↦ by
    convert ((hu t).fun_mul (hu t)).fun_mul (hu t) using 1; dsimp [q']; ring
  have hq' : ∀ t, HasDerivAt q' (q'' t) t := fun t ↦ by
    have hl : HasDerivAt (fun x : ℝ ↦ -6 * (x - 1 / 2)) (-6 : ℝ) t := by
      simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (-6 : ℝ)
    convert (hl.fun_mul (hu t)).fun_mul (hu t) using 1; dsimp [q'']; ring
  have hb : ∀ t, HasDerivAt b (b' t) t := hasDerivAt_ite_Ioo hq
    (by norm_num [q, u]) (by norm_num [q', u]) (by norm_num [q, u]) (by norm_num [q', u])
  have hb' : ∀ t, HasDerivAt b' (b'' t) t := hasDerivAt_ite_Ioo hq'
    (by norm_num [q', u]) (by norm_num [q'', u]) (by norm_num [q', u]) (by norm_num [q'', u])
  have hdx : ∀ c t, HasDerivAt (fun s ↦ ((b s * c : ℝ) : ℂ)) ((b' t * c : ℝ) : ℂ) t :=
    fun c t ↦ ((hb t).mul_const c).ofReal_comp
  have hinv : ∀ c, (fun s ↦ (X s)⁻¹ * deriv (fun s' ↦ ((b s' * c : ℝ) : ℂ)) s) =
      fun s ↦ ((b' s * c : ℝ) : ℂ) := fun c ↦ funext fun s ↦ by
    rw [(hdx c s).deriv]
    by_cases hs : 1 / 4 < s ∧ s < 3 / 4
    · rw [hX_core s hs.1 hs.2, inv_one, one_mul]
    · have hb'0 : b' s = 0 := ite_eq_right_iff.mpr fun h ↦ (hs h).elim
      simp [hb'0]
  have hdx2 : ∀ c t, HasDerivAt
      (fun s ↦ (X s)⁻¹ * deriv (fun s' ↦ ((b s' * c : ℝ) : ℂ)) s) ((b'' t * c : ℝ) : ℂ) t :=
    fun c t ↦ hinv c ▸ ((hb' t).mul_const c).ofReal_comp
  have hz_eq : ∀ x, (fun z ↦ U (x, z)) = fun z ↦ ((b z * b x : ℝ) : ℂ) :=
    fun x ↦ funext fun z ↦ by simp [U, mul_comm]
  have hF_eq : ∀ p, F p =
      -X p.2 * ((b'' p.1 * b p.2 : ℝ) : ℂ) - X p.1 * ((b'' p.2 * b p.1 : ℝ) : ℂ) := fun p ↦ by
    simp only [F, pmlHelmholtzOp_def, Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul,
      sub_zero, U, (hdx2 (b p.2) p.1).deriv, hz_eq p.1, (hdx2 (b p.1) p.2).deriv]
  have hU_ne : U ≠ 0 := fun h ↦ by
    have := congrFun h (1 / 2, 1 / 2); norm_num [U, b, q, u] at this
  have hF_ne : F ≠ 0 := fun h ↦ by
    have hmid := congrFun h (1 / 2, 1 / 2)
    rw [hF_eq, hX_core (1 / 2) (by norm_num) (by norm_num)] at hmid
    norm_num [b, b'', q, q'', u] at hmid
  have hsupp : ∀ p ∈ unitSquareDomain, p ∉ Ωcore → F p = 0 := fun p _ hp ↦ by
    rw [hF_eq]
    by_cases hx : 1 / 4 < p.1 ∧ p.1 < 3 / 4
    · have hz : ¬ (1 / 4 < p.2 ∧ p.2 < 3 / 4) := fun hz ↦ hp ⟨hx, hz⟩
      have h0 : b p.2 = 0 ∧ b'' p.2 = 0 :=
        ⟨ite_eq_right_iff.mpr fun h ↦ (hz h).elim, ite_eq_right_iff.mpr fun h ↦ (hz h).elim⟩
      simp [h0.1, h0.2]
    · have h0 : b p.1 = 0 ∧ b'' p.1 = 0 :=
        ⟨ite_eq_right_iff.mpr fun h ↦ (hx h).elim, ite_eq_right_iff.mpr fun h ↦ (hx h).elim⟩
      simp [h0.1, h0.2]
  have hsol : SatisfiesPMLHelmholtz unitSquareDomain X X 0 (fun _ ↦ 1) F U := by
    refine ⟨fun p _ ↦ ⟨hX_ne p.1, hX_ne p.2,
      Filter.Eventually.of_forall fun x ↦ (hdx (b p.2) x).differentiableAt,
      (hdx2 (b p.2) p.1).differentiableAt,
      Filter.Eventually.of_forall fun z ↦ hz_eq p.1 ▸ (hdx (b p.1) z).differentiableAt,
      hz_eq p.1 ▸ (hdx2 (b p.1) p.2).differentiableAt⟩, fun _ _ ↦ rfl, fun p hp ↦ ?_⟩
    rcases p with ⟨x, z⟩
    rw [unitSquareDomain_def, frontier_prod_eq, frontier_Ioo zero_lt_one] at hp
    rcases hp with ⟨_, rfl | rfl⟩ | ⟨rfl | rfl, _⟩ <;> norm_num [U, b]
  exact ⟨X, X, F, U, hXZ, hX_nontriv, hU_ne, hF_ne, hsupp,
    (satisfiesPMLHelmholtzPrelim_iff_of_coreSupport hXZ hsupp).mpr hsol, hsol,
    (satisfiesMultiSourceHelmholtz_iff ..).mpr fun _ ↦ hsol⟩

/-- Continuous receiver observation operator `𝒬` evaluating a `K`-source wavefield `U` at receiver
positions `xRec ⟨k, j⟩` (`j : Fin (N k)`), corresponding to Dirac-delta point sampling across all
source-receiver pairs. -/
def continuousObsOp {K : ℕ} {N : Fin K → ℕ}
    (xRec : (Σ k : Fin K, Fin (N k)) → ℝ × ℝ) :
    (Fin K → ℝ × ℝ → ℂ) →ₗ[ℂ] ((Σ k : Fin K, Fin (N k)) → ℂ) where
  toFun U idx := U idx.1 (xRec idx)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `continuousObsOp`. -/
theorem continuousObsOp_def {K : ℕ} {N : Fin K → ℕ}
    (xRec : (Σ k : Fin K, Fin (N k)) → ℝ × ℝ) :
    continuousObsOp xRec =
      { toFun := fun U idx ↦ U idx.1 (xRec idx)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := by rfl

/-- Pointwise evaluation of `continuousObsOp` at source-receiver index `idx = ⟨k, j⟩`. -/
@[simp, grind =]
theorem continuousObsOp_apply {K : ℕ} {N : Fin K → ℕ}
    (xRec : (Σ k : Fin K, Fin (N k)) → ℝ × ℝ)
    (U : Fin K → ℝ × ℝ → ℂ) (idx : Σ k : Fin K, Fin (N k)) :
    continuousObsOp xRec U idx = U idx.1 (xRec idx) := by rfl

/-- Total dimension of the multi-source receiver data vector: the cardinality of
`Σ k : Fin K, Fin (N k)` equals `∑ k : Fin K, N k`. -/
theorem card_receiverIndex (K : ℕ) (N : Fin K → ℕ) :
    Fintype.card (Σ k : Fin K, Fin (N k)) = ∑ k : Fin K, N k := by simp [Fintype.card_sigma]

end ContinuousHelmholtz

/-! ### 3. Discrete Multi-Source Forward Problem and 2D Finite-Difference Helmholtz Matrix -/

section DiscreteHelmholtz

/-- Multi-source block-diagonal forward matrix `diag(A_k)` on `Σ k : KIdx, Grid k`. -/
def multiSourceMatrix {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) :
    Matrix (Σ k, Grid k) (Σ k, Grid k) ℂ :=
  Matrix.blockDiagonal' A

/-- Definitional unfolding of `multiSourceMatrix`. -/
theorem multiSourceMatrix_def {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) :
    multiSourceMatrix A = Matrix.blockDiagonal' A := by rfl

/-- Diagonal-block entry of `multiSourceMatrix`. -/
@[simp, grind =]
theorem multiSourceMatrix_apply_eq {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) (k : KIdx) (x y : Grid k) :
    multiSourceMatrix A ⟨k, x⟩ ⟨k, y⟩ = A k x y :=
  Matrix.blockDiagonal'_apply_eq A k x y

/-- Off-diagonal block entries of `multiSourceMatrix` vanish when `k ≠ k'`. -/
theorem multiSourceMatrix_apply_ne {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) {k k' : KIdx} (x : Grid k) (y : Grid k') (h : k ≠ k') :
    multiSourceMatrix A ⟨k, x⟩ ⟨k', y⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne A x y h

/-- Conjugate transpose of `multiSourceMatrix` acts blockwise. -/
@[simp, grind =]
theorem multiSourceMatrix_conjTranspose {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) :
    (multiSourceMatrix A)ᴴ = multiSourceMatrix fun k ↦ (A k)ᴴ :=
  Matrix.blockDiagonal'_conjTranspose A

/-- Identity blocks assemble to the identity `multiSourceMatrix`. -/
@[simp, grind =]
theorem multiSourceMatrix_one {KIdx : Type*} {Grid : KIdx → Type*}
    [DecidableEq KIdx] [∀ k, DecidableEq (Grid k)] :
    multiSourceMatrix (1 : ∀ k, Matrix (Grid k) (Grid k) ℂ) = 1 :=
  Matrix.blockDiagonal'_one

/-- Multiplication of `multiSourceMatrix` operators reduces to blockwise multiplication. -/
theorem multiSourceMatrix_mul {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    [Fintype KIdx] [∀ k, Fintype (Grid k)]
    (A B : ∀ k, Matrix (Grid k) (Grid k) ℂ) :
    multiSourceMatrix A * multiSourceMatrix B = multiSourceMatrix fun k ↦ A k * B k :=
  (Matrix.blockDiagonal'_mul A B).symm

/-- Matrix-vector action of `multiSourceMatrix A` at source `k` and grid node `x` equals the
single-source action of `A k` on the `k`-th wavefield slice. -/
@[simp, grind =]
theorem multiSourceMatrix_mulVec_apply {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    [Fintype KIdx] [∀ k, Fintype (Grid k)]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) (u : (Σ k, Grid k) → ℂ) (k : KIdx) (x : Grid k) :
    (multiSourceMatrix A *ᵥ u) ⟨k, x⟩ = (A k *ᵥ fun y ↦ u ⟨k, y⟩) x := by
  simp only [multiSourceMatrix_def, Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ,
    Finset.sum_sigma]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro k' hk'
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne A x y hk'.symm, zero_mul]

/-- The bundled multi-source discrete equation `multiSourceMatrix A *ᵥ u = f` holds iff each
source block satisfies `A k *ᵥ u_k = f_k`. -/
theorem multiSourceMatrix_mulVec_eq_iff {KIdx : Type*} {Grid : KIdx → Type*} [DecidableEq KIdx]
    [Fintype KIdx] [∀ k, Fintype (Grid k)]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) (u f : (Σ k, Grid k) → ℂ) :
    multiSourceMatrix A *ᵥ u = f ↔
      ∀ k, A k *ᵥ (fun x ↦ u ⟨k, x⟩) = fun x ↦ f ⟨k, x⟩ := by
  refine ⟨fun h k ↦ funext fun x ↦ ?_, fun h ↦ funext fun ⟨k, x⟩ ↦ ?_⟩
  · simpa [multiSourceMatrix_mulVec_apply] using congrFun h ⟨k, x⟩
  · rw [multiSourceMatrix_mulVec_apply]; exact congrFun (h k) x

/-- `multiSourceMatrix A` is invertible iff every source block `A k` is invertible. -/
@[simp, grind =]
theorem isUnit_multiSourceMatrix_iff {KIdx : Type*} {Grid : KIdx → Type*}
    [Fintype KIdx] [DecidableEq KIdx] [∀ k, Fintype (Grid k)] [∀ k, DecidableEq (Grid k)]
    (A : ∀ k, Matrix (Grid k) (Grid k) ℂ) :
    IsUnit (multiSourceMatrix A) ↔ ∀ k, IsUnit (A k) := by
  refine ⟨fun ⟨u, hu⟩ k ↦ ?_,
    fun h ↦ (Pi.isUnit_iff.mpr h).map (Matrix.blockDiagonal'RingHom Grid ℂ)⟩
  let Uinv : Matrix (Σ k', Grid k') (Σ k', Grid k') ℂ := ↑(u⁻¹)
  let B : Matrix (Grid k) (Grid k) ℂ := Matrix.of fun x y ↦ Uinv ⟨k, x⟩ ⟨k, y⟩
  have hmulR : multiSourceMatrix A * Uinv = 1 := hu ▸ u.mul_inv
  have hmulL : Uinv * multiSourceMatrix A = 1 := hu ▸ u.inv_mul
  refine isUnit_iff_exists.mpr ⟨B, ?_, ?_⟩
  · ext x y
    have hxy := congrFun (congrFun hmulR ⟨k, x⟩) ⟨k, y⟩
    simp only [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma] at hxy
    rw [Fintype.sum_eq_single k] at hxy
    · simpa [B, Uinv, Matrix.mul_apply, Matrix.one_apply] using hxy
    · exact fun k' hk' ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [multiSourceMatrix_apply_ne A x z hk'.symm, zero_mul]
  · ext x y
    have hxy := congrFun (congrFun hmulL ⟨k, x⟩) ⟨k, y⟩
    simp only [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma] at hxy
    rw [Fintype.sum_eq_single k] at hxy
    · simpa [B, Uinv, Matrix.mul_apply, Matrix.one_apply] using hxy
    · exact fun k' hk' ↦ Finset.sum_eq_zero fun z _ ↦ by
        rw [multiSourceMatrix_apply_ne A z y hk', mul_zero]

/-- When every source block `A k` is invertible, the inverse of `multiSourceMatrix A` is the block
diagonal of the individual inverses `(A k)⁻¹`. -/
theorem multiSourceMatrix_inv {KIdx : Type*} {Grid : KIdx → Type*}
    [Fintype KIdx] [DecidableEq KIdx] [∀ k, Fintype (Grid k)] [∀ k, DecidableEq (Grid k)]
    {A : ∀ k, Matrix (Grid k) (Grid k) ℂ} (hA : ∀ k, IsUnit (A k)) :
    (multiSourceMatrix A)⁻¹ = multiSourceMatrix fun k ↦ (A k)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [multiSourceMatrix_mul]
  have hblocks : (fun k ↦ A k * (A k)⁻¹) = 1 := funext fun k ↦
    Matrix.mul_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp (hA k))
  rw [hblocks, multiSourceMatrix_one]

/-- Diagonal discrete mass matrix `M = diag(s)` placing parameter values `s` along the diagonal. -/
def discreteMassMatrix {Grid : Type*} [DecidableEq Grid] {R : Type*} [Zero R]
    (s : Grid → R) : Matrix Grid Grid R :=
  Matrix.diagonal s

/-- Definitional unfolding of `discreteMassMatrix`. -/
theorem discreteMassMatrix_def {Grid : Type*} [DecidableEq Grid] {R : Type*} [Zero R]
    (s : Grid → R) :
    discreteMassMatrix s = Matrix.diagonal s := by rfl

/-- Diagonal entry of `discreteMassMatrix`. -/
@[simp, grind =]
theorem discreteMassMatrix_apply_eq {Grid : Type*} [DecidableEq Grid] {R : Type*} [Zero R]
    (s : Grid → R) (x : Grid) :
    discreteMassMatrix s x x = s x :=
  Matrix.diagonal_apply_eq s x

/-- Off-diagonal entry of `discreteMassMatrix`. -/
theorem discreteMassMatrix_apply_ne {Grid : Type*} [DecidableEq Grid] {R : Type*} [Zero R]
    (s : Grid → R) {x y : Grid} (h : x ≠ y) :
    discreteMassMatrix s x y = 0 :=
  Matrix.diagonal_apply_ne s h

/-- Matrix-vector action of `discreteMassMatrix` scales each grid entry pointwise by `s x`. -/
@[simp, grind =]
theorem discreteMassMatrix_mulVec {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    {R : Type*} [NonUnitalNonAssocSemiring R] (s u : Grid → R) (x : Grid) :
    (discreteMassMatrix s *ᵥ u) x = s x * u x := by
  rw [discreteMassMatrix_def, Matrix.mulVec_diagonal]

/-- `discreteMassMatrix s` is symmetric. -/
theorem isSymm_discreteMassMatrix {Grid : Type*} [DecidableEq Grid] {R : Type*} [Zero R]
    (s : Grid → R) :
    (discreteMassMatrix s).IsSymm :=
  Matrix.isSymm_diagonal s

/-- Real undamped discrete Helmholtz matrix `-lap - ω² diag(s)` built from a discrete second-order
Laplacian `lap` (`Δ`), circular frequency `ω`, and grid slowness-squared `s`. -/
def discreteHelmholtzReal {Grid : Type*} [DecidableEq Grid]
    (lap : Matrix Grid Grid ℝ) (ω : ℝ) (s : Grid → ℝ) : Matrix Grid Grid ℝ :=
  -lap - ω ^ 2 • discreteMassMatrix s

/-- Definitional unfolding of `discreteHelmholtzReal`. -/
theorem discreteHelmholtzReal_def {Grid : Type*} [DecidableEq Grid]
    (lap : Matrix Grid Grid ℝ) (ω : ℝ) (s : Grid → ℝ) :
    discreteHelmholtzReal lap ω s = -lap - ω ^ 2 • discreteMassMatrix s := by rfl

/-- At zero frequency `ω = 0`, `discreteHelmholtzReal lap 0 s` reduces to `-lap`. -/
@[simp, grind =]
theorem discreteHelmholtzReal_zero_freq {Grid : Type*} [DecidableEq Grid]
    (lap : Matrix Grid Grid ℝ) (s : Grid → ℝ) :
    discreteHelmholtzReal lap 0 s = -lap := by simp [discreteHelmholtzReal_def]

/-- `discreteHelmholtzReal lap ω s` is real symmetric whenever `lap` is symmetric. -/
theorem isSymm_discreteHelmholtzReal {Grid : Type*} [DecidableEq Grid]
    {lap : Matrix Grid Grid ℝ} (hlap : lap.IsSymm) (ω : ℝ) (s : Grid → ℝ) :
    (discreteHelmholtzReal lap ω s).IsSymm := by
  rw [discreteHelmholtzReal_def, sub_eq_add_neg]
  exact hlap.neg.add ((isSymm_discreteMassMatrix s).smul (ω ^ 2)).neg

/-- Embedding a symmetric real discrete Helmholtz matrix into `ℂ` produces a Hermitian matrix. -/
theorem isHermitian_map_discreteHelmholtzReal {Grid : Type*} [DecidableEq Grid]
    {lap : Matrix Grid Grid ℝ} (hlap : lap.IsSymm) (ω : ℝ) (s : Grid → ℝ) :
    ((discreteHelmholtzReal lap ω s).map Complex.ofReal).IsHermitian := by
  have hsym := isSymm_discreteHelmholtzReal hlap ω s
  ext x y
  simp [Matrix.conjTranspose_apply, hsym.apply y x]

/-- General complex discrete Helmholtz block `A₀ - ω² diag(s)` combining a parameter-independent
differential block `A₀` (incorporating PML damping when present) with diagonal mass coupling. -/
noncomputable def helmholtzComplexBlock {Grid : Type*} [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (s : Grid → ℂ) : Matrix Grid Grid ℂ :=
  A₀ - ((ω : ℂ) ^ 2) • discreteMassMatrix s

/-- Definitional unfolding of `helmholtzComplexBlock`. -/
theorem helmholtzComplexBlock_def {Grid : Type*} [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (s : Grid → ℂ) :
    helmholtzComplexBlock A₀ ω s = A₀ - ((ω : ℂ) ^ 2) • discreteMassMatrix s := by rfl

/-- At zero frequency `ω = 0`, `helmholtzComplexBlock A₀ 0 s` reduces to `A₀`. -/
@[simp, grind =]
theorem helmholtzComplexBlock_zero_freq {Grid : Type*} [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (s : Grid → ℂ) :
    helmholtzComplexBlock A₀ 0 s = A₀ := by simp [helmholtzComplexBlock_def]

/-- When `A₀ = (-lap).map Complex.ofReal` and `s` is real-valued, `helmholtzComplexBlock` agrees
with the complexification of `discreteHelmholtzReal lap ω s`. -/
theorem helmholtzComplexBlock_of_real {Grid : Type*} [DecidableEq Grid]
    (lap : Matrix Grid Grid ℝ) (ω : ℝ) (s : Grid → ℝ) :
    helmholtzComplexBlock ((-lap).map Complex.ofReal) ω (Complex.ofReal ∘ s) =
      (discreteHelmholtzReal lap ω s).map Complex.ofReal := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [helmholtzComplexBlock_def, discreteHelmholtzReal_def]
  · simp [helmholtzComplexBlock_def, discreteHelmholtzReal_def, discreteMassMatrix_apply_ne _ hxy]

/-- Two-dimensional rectangular five-point finite-difference undamped Helmholtz matrix on
`Fin m₁ × Fin m₂` with grid spacings `h₁, h₂` and circular frequency `ω`, specializing
`discreteHelmholtzReal` to `-NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂`. -/
noncomputable def fdHelmholtz2DReal (m₁ m₂ : ℕ) (h₁ h₂ ω : ℝ)
    (s : Fin m₁ × Fin m₂ → ℝ) : Matrix (Fin m₁ × Fin m₂) (Fin m₁ × Fin m₂) ℝ :=
  discreteHelmholtzReal (-NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) ω s

/-- Definitional unfolding of `fdHelmholtz2DReal`. -/
theorem fdHelmholtz2DReal_def (m₁ m₂ : ℕ) (h₁ h₂ ω : ℝ) (s : Fin m₁ × Fin m₂ → ℝ) :
    fdHelmholtz2DReal m₁ m₂ h₁ h₂ ω s =
      discreteHelmholtzReal (-NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂) ω s := by
  rfl

/-- Explicit difference form `L₂D - ω² diag(s)` of `fdHelmholtz2DReal`. -/
theorem fdHelmholtz2DReal_eq (m₁ m₂ : ℕ) (h₁ h₂ ω : ℝ) (s : Fin m₁ × Fin m₂ → ℝ) :
    fdHelmholtz2DReal m₁ m₂ h₁ h₂ ω s =
      NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ - ω ^ 2 • discreteMassMatrix s := by
  simp [fdHelmholtz2DReal_def, discreteHelmholtzReal_def]

/-- At zero frequency `ω = 0`, `fdHelmholtz2DReal` equals `dirichletLaplacian2DMatrix`. -/
@[simp, grind =]
theorem fdHelmholtz2DReal_zero_freq (m₁ m₂ : ℕ) (h₁ h₂ : ℝ) (s : Fin m₁ × Fin m₂ → ℝ) :
    fdHelmholtz2DReal m₁ m₂ h₁ h₂ 0 s =
      NumericalAnalysis.dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂ := by simp [fdHelmholtz2DReal_eq]

/-- `fdHelmholtz2DReal` is symmetric for all grid dimensions, spacings, frequencies, and slowness
fields. -/
theorem isSymm_fdHelmholtz2DReal (m₁ m₂ : ℕ) (h₁ h₂ ω : ℝ) (s : Fin m₁ × Fin m₂ → ℝ) :
    (fdHelmholtz2DReal m₁ m₂ h₁ h₂ ω s).IsSymm :=
  isSymm_discreteHelmholtzReal
    (NumericalAnalysis.isSymm_dirichletLaplacian2DMatrix m₁ m₂ h₁ h₂).neg ω s

/-- Exact positive-definiteness characterization of `fdHelmholtz2DReal` at `ω = 0` on nonempty
grids (`0 < m₁`, `0 < m₂`). -/
theorem posDef_fdHelmholtz2DReal_zero_freq_iff {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h₁ h₂ : ℝ) (s : Fin m₁ × Fin m₂ → ℝ) :
    (fdHelmholtz2DReal m₁ m₂ h₁ h₂ 0 s).PosDef ↔ h₁ ≠ 0 ∨ h₂ ≠ 0 := by
  have : NeZero m₁ := ⟨hm₁.ne'⟩
  have : NeZero m₂ := ⟨hm₂.ne'⟩
  rw [fdHelmholtz2DReal_zero_freq]
  exact NumericalAnalysis.posDef_dirichletLaplacian2DMatrix_iff m₁ m₂ h₁ h₂

/-- Positive definiteness of `fdHelmholtz2DReal` at `ω = 0` whenever `h₁ ≠ 0` and `h₂ ≠ 0`. -/
theorem posDef_fdHelmholtz2DReal_zero_freq (m₁ m₂ : ℕ) {h₁ h₂ : ℝ} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (s : Fin m₁ × Fin m₂ → ℝ) :
    (fdHelmholtz2DReal m₁ m₂ h₁ h₂ 0 s).PosDef := by
  rw [fdHelmholtz2DReal_zero_freq]
  exact NumericalAnalysis.posDef_dirichletLaplacian2DMatrix m₁ m₂ hh₁ hh₂

/-- Explicit left- and right-half-plane eigenvalue witness on `Fin 2 × Fin 2` (`h₁ = h₂ = 1`,
`ω = 3 / 2`, `s = 1`): `H = fdHelmholtz2DReal 2 2 1 1 (3 / 2) (fun _ ↦ 1)` has nonzero
eigenvectors with negative eigenvalue `-1 / 4` and positive eigenvalue `15 / 4`. -/
theorem exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs :
    let H := fdHelmholtz2DReal 2 2 1 1 (3 / 2) (fun _ ↦ 1)
    ∃ (v₁ v₂ : Fin 2 × Fin 2 → ℝ),
      v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ H *ᵥ v₁ = (-1 / 4 : ℝ) • v₁ ∧ H *ᵥ v₂ = (15 / 4 : ℝ) • v₂ := by
  intro H
  let v₁ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  let v₂ : Fin 2 × Fin 2 → ℝ := fun p ↦
    (if p.1 = 0 then 1 else -1) * (if p.2 = 0 then 1 else -1)
  have hmul : ∀ u p, (H *ᵥ u) p =
      NumericalAnalysis.dirichletLaplacian2DApply 2 2 1 1 u p - (9 / 4 : ℝ) * u p := fun u p ↦ by
    simp only [H, fdHelmholtz2DReal_eq, Matrix.sub_mulVec, Pi.sub_apply,
      NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply,
      Matrix.smul_mulVec, Pi.smul_apply, discreteMassMatrix_mulVec]; ring
  refine ⟨v₁, v₂, fun h ↦ by simpa [v₁] using congrFun h (0, 0),
    fun h ↦ by simpa [v₂] using congrFun h (0, 0), ?_, ?_⟩
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      (simp only [hmul, NumericalAnalysis.dirichletLaplacian2DApply_def, Pi.smul_apply,
        smul_eq_mul, v₁]; norm_num)
  · ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      (simp only [hmul, NumericalAnalysis.dirichletLaplacian2DApply_def, Pi.smul_apply,
        smul_eq_mul, v₂]; norm_num)

/-- Non-singular oscillatory acoustic indefiniteness witness on `Fin 2 × Fin 2` (`h₁ = 1`,
`h₂ = 1`, constant `s = 1`, `ω = 3 / 2`): since `ω ^ 2 = 9 / 4` lies strictly between the smallest
eigenvalue `2` and the upper eigenvalues `4, 6` of `dirichletLaplacian2DMatrix 2 2 1 1`, the real
symmetric Helmholtz matrix `H = fdHelmholtz2DReal 2 2 1 1 (3 / 2) (fun _ ↦ 1)` is neither positive
semidefinite nor negative semidefinite, yet is invertible (`IsUnit H`). -/
theorem indefinite_and_isUnit_fdHelmholtz2DReal_two :
    let H := fdHelmholtz2DReal 2 2 1 1 (3 / 2) (fun _ ↦ 1)
    ¬ H.PosSemidef ∧ ¬ (-H).PosSemidef ∧ IsUnit H := by
  intro H
  obtain ⟨v₁, v₂, hv₁, hv₂, he₁, he₂⟩ := exists_fdHelmholtz2DReal_two_left_right_halfPlane_eigs
  have hsq : ∀ v : Fin 2 × Fin 2 → ℝ, v ≠ 0 → 0 < dotProduct v v := fun v hv ↦ by
    obtain ⟨p, hp⟩ : ∃ p, v p ≠ 0 := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun q _ ↦ mul_self_nonneg (v q))
      ⟨p, Finset.mem_univ p, mul_self_pos.mpr hp⟩
  refine ⟨fun hpsd ↦ ?_, fun hnpsd ↦ ?_, ?_⟩
  · have h0 := hpsd.dotProduct_mulVec_nonneg v₁
    rw [star_trivial, he₁, dotProduct_smul, smul_eq_mul] at h0
    linarith [hsq v₁ hv₁]
  · have h0 := hnpsd.dotProduct_mulVec_nonneg v₂
    rw [star_trivial, Matrix.neg_mulVec, he₂, dotProduct_neg, dotProduct_smul, smul_eq_mul] at h0
    linarith [hsq v₂ hv₂]
  · let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      -(64 / 105 : ℝ) • (H * H - (21 / 4 : ℝ) • H + (83 / 16 : ℝ) • 1)
    have hHB : H * B = 1 := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      · simp only [B, H, fdHelmholtz2DReal_eq, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, NumericalAnalysis.dirichletLaplacian2DMatrix_apply,
          Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply, discreteMassMatrix_def,
          Matrix.diagonal_apply, smul_eq_mul]
        norm_num
    have hcomm : B * H = H * B := by
      simp only [B, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    exact isUnit_iff_exists.mpr ⟨B, hHB, hcomm.trans hHB⟩

/-- Indefiniteness and exact interior Dirichlet resonance on `Fin 2 × Fin 2` at `ω = 2`
(`h₁ = 1`, `h₂ = 1`, constant `s = 1`): `ω ^ 2 = 4` lies strictly between the extreme eigenvalues
`2` and `6` (so neither `H` nor `-H` is positive semidefinite) while hitting the mixed-mode
eigenvalue `1 + 3 = 4`, making `H` singular (`¬ IsUnit H`). -/
theorem indefinite_and_not_isUnit_fdHelmholtz2DReal_two_resonance :
    let H := fdHelmholtz2DReal 2 2 1 1 2 (fun _ ↦ 1)
    ¬ H.PosSemidef ∧ ¬ (-H).PosSemidef ∧ ¬ IsUnit H := by
  intro H
  have hmul : ∀ u p, (H *ᵥ u) p =
      NumericalAnalysis.dirichletLaplacian2DApply 2 2 1 1 u p - 4 * u p := fun u p ↦ by
    simp only [H, fdHelmholtz2DReal_eq, Matrix.sub_mulVec, Pi.sub_apply,
      NumericalAnalysis.mulVec_dirichletLaplacian2DMatrix_eq_dirichletLaplacian2DApply,
      Matrix.smul_mulVec, Pi.smul_apply, discreteMassMatrix_mulVec]; ring
  refine ⟨fun hpsd ↦ ?_, fun hnpsd ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · let vPos : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
    have hnonneg := hpsd.dotProduct_mulVec_nonneg vPos
    have hval : dotProduct (star vPos) (H *ᵥ vPos) = -8 := by
      simp only [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hmul,
        NumericalAnalysis.dirichletLaplacian2DApply_def, vPos]; norm_num
    linarith
  · let vNeg : Fin 2 × Fin 2 → ℝ := fun p ↦
      (if p.1 = 0 then 1 else -1) * (if p.2 = 0 then 1 else -1)
    have hnonneg := hnpsd.dotProduct_mulVec_nonneg vNeg
    have hval : dotProduct (star vNeg) ((-H) *ᵥ vNeg) = -8 := by
      rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hmul,
        NumericalAnalysis.dirichletLaplacian2DApply_def, vNeg]; norm_num
    linarith
  · let w : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 0 then 1 else -1
    have hw_ker : H *ᵥ w = 0 := by
      ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        (simp only [hmul, NumericalAnalysis.dirichletLaplacian2DApply_def, Pi.zero_apply, w]
         norm_num)
    have hw_eq : w = 0 := by
      calc w = (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = ((↑(u⁻¹) : Matrix _ _ ℝ) * H) *ᵥ w := by rw [← hu, u.inv_mul]
        _ = (↑(u⁻¹) : Matrix _ _ ℝ) *ᵥ (H *ᵥ w) := (Matrix.mulVec_mulVec w _ H).symm
        _ = 0 := by rw [hw_ker, Matrix.mulVec_zero]
    simpa [w] using congrFun hw_eq (0, 0)

end DiscreteHelmholtz

/-! ### 4. Nonlinear Forward Operator `S(s)` and Exact `HasFDerivAt` Linearization -/

section ForwardLinearization

/-- Diagonal wavefield-coupling matrix block `P = ω² diag(u)` associated with background discrete
wavefield `u : Grid → ℂ`. -/
noncomputable def fieldCouplingBlock {Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : Grid → ℂ) : Matrix Grid Grid ℂ :=
  ((ω : ℂ) ^ 2) • Matrix.diagonal u

/-- Definitional unfolding of `fieldCouplingBlock`. -/
theorem fieldCouplingBlock_def {Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : Grid → ℂ) :
    fieldCouplingBlock ω u = ((ω : ℂ) ^ 2) • Matrix.diagonal u := by rfl

/-- Diagonal entry of `fieldCouplingBlock`. -/
@[simp, grind =]
theorem fieldCouplingBlock_apply_eq {Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : Grid → ℂ) (x : Grid) :
    fieldCouplingBlock ω u x x = (ω : ℂ) ^ 2 * u x := by simp [fieldCouplingBlock_def]

/-- Off-diagonal entry of `fieldCouplingBlock`. -/
theorem fieldCouplingBlock_apply_ne {Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : Grid → ℂ) {x y : Grid} (h : x ≠ y) :
    fieldCouplingBlock ω u x y = 0 := by
  simp [fieldCouplingBlock_def, Matrix.diagonal_apply_ne u h]

/-- Matrix-vector action of `fieldCouplingBlock ω u` on a slowness perturbation `δs`. -/
@[simp, grind =]
theorem fieldCouplingBlock_mulVec {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (ω : ℝ) (u δs : Grid → ℂ) (x : Grid) :
    (fieldCouplingBlock ω u *ᵥ δs) x = (ω : ℂ) ^ 2 * u x * δs x := by
  rw [fieldCouplingBlock_def, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal,
    smul_eq_mul]
  ring

/-- Commutativity symmetry between mass-perturbation action `(ω² diag(δs)) *ᵥ u` and
wavefield-coupling action `fieldCouplingBlock ω u *ᵥ δs`. -/
theorem smul_discreteMassMatrix_mulVec_eq_fieldCouplingBlock_mulVec
    {Grid : Type*} [Fintype Grid] [DecidableEq Grid] (ω : ℝ) (u δs : Grid → ℂ) :
    (((ω : ℂ) ^ 2) • discreteMassMatrix δs) *ᵥ u = fieldCouplingBlock ω u *ᵥ δs := by
  ext x
  simp only [Matrix.smul_mulVec, Pi.smul_apply, discreteMassMatrix_mulVec,
    fieldCouplingBlock_mulVec, smul_eq_mul]
  ring

/-- Multi-source stacked wavefield-coupling matrix `P = [P₀; …; P_{K-1}]` mapping a shared grid
perturbation `δs : Grid → ℂ` to `(k, x) ↦ ω² u(k, x) δs(x)`. -/
noncomputable def multiSourceCoupling {KIdx Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) : Matrix (Σ _ : KIdx, Grid) Grid ℂ :=
  Matrix.of fun kx y ↦ fieldCouplingBlock ω (fun x ↦ u ⟨kx.1, x⟩) kx.2 y

/-- Definitional unfolding of `multiSourceCoupling`. -/
theorem multiSourceCoupling_def {KIdx Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) :
    multiSourceCoupling ω u =
      Matrix.of fun kx y ↦ fieldCouplingBlock ω (fun x ↦ u ⟨kx.1, x⟩) kx.2 y := by rfl

/-- Matched-grid entry of `multiSourceCoupling`. -/
@[simp, grind =]
theorem multiSourceCoupling_apply_eq {KIdx Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) (k : KIdx) (x : Grid) :
    multiSourceCoupling ω u ⟨k, x⟩ x = (ω : ℂ) ^ 2 * u ⟨k, x⟩ := by simp [multiSourceCoupling_def]

/-- Off-diagonal grid entries of `multiSourceCoupling` vanish when `x ≠ y`. -/
theorem multiSourceCoupling_apply_ne {KIdx Grid : Type*} [DecidableEq Grid]
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) (k : KIdx) {x y : Grid} (h : x ≠ y) :
    multiSourceCoupling ω u ⟨k, x⟩ y = 0 := by
  simp [multiSourceCoupling_def, fieldCouplingBlock_apply_ne ω _ h]

/-- Matrix-vector action of `multiSourceCoupling ω u` on a shared perturbation `δs`. -/
@[simp, grind =]
theorem multiSourceCoupling_mulVec {KIdx Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) (δs : Grid → ℂ) (k : KIdx) (x : Grid) :
    (multiSourceCoupling ω u *ᵥ δs) ⟨k, x⟩ = (ω : ℂ) ^ 2 * u ⟨k, x⟩ * δs x := by
  change (fieldCouplingBlock ω (fun x' ↦ u ⟨k, x'⟩) *ᵥ δs) x = _
  simp

/-- Adjoint action `(multiSourceCoupling ω u)ᴴ *ᵥ lam` sums `ω² conj(u(k, x)) lam(k, x)` across all
sources `k : KIdx` (matching the row block `[-P₀^* … -P_{K-1}^*]` of the partitioned KKT matrix). -/
@[simp, grind =]
theorem multiSourceCoupling_conjTranspose_mulVec {KIdx Grid : Type*}
    [Fintype KIdx] [Fintype Grid] [DecidableEq Grid]
    (ω : ℝ) (u lam : (Σ _ : KIdx, Grid) → ℂ) (x : Grid) :
    ((multiSourceCoupling ω u)ᴴ *ᵥ lam) x =
      ∑ k : KIdx, (ω : ℂ) ^ 2 * star (u ⟨k, x⟩) * lam ⟨k, x⟩ := by
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma,
    Matrix.conjTranspose_apply, multiSourceCoupling_def, Matrix.of_apply, fieldCouplingBlock_def,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single x]
  · simp [mul_assoc]
  · intro y _ hy
    simp [hy]
  · intro hx
    exact (hx (Finset.mem_univ x)).elim

/-- Discrete forward-operator Fréchet matrix `G = A⁻¹ * P` associated with forward system matrix
`A` and wavefield-coupling matrix `P`. -/
noncomputable def frechetMatrix {UIdx SIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) : Matrix UIdx SIdx ℂ :=
  A⁻¹ * P

/-- Definitional unfolding of `frechetMatrix`. -/
theorem frechetMatrix_def {UIdx SIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    frechetMatrix A P = A⁻¹ * P := by rfl

/-- Matrix-vector action of `frechetMatrix A P`. -/
theorem frechetMatrix_mulVec {UIdx SIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) (δs : SIdx → ℂ) :
    frechetMatrix A P *ᵥ δs = A⁻¹ *ᵥ (P *ᵥ δs) := by
  rw [frechetMatrix_def, ← Matrix.mulVec_mulVec]

/-- Left multiplication by an invertible matrix `A` recovers the coupling matrix `P` from
`frechetMatrix A P`. -/
theorem mul_frechetMatrix {UIdx SIdx : Type*} [Fintype UIdx] [DecidableEq UIdx]
    {A : Matrix UIdx UIdx ℂ} (hA : IsUnit A) (P : Matrix UIdx SIdx ℂ) :
    A * frechetMatrix A P = P := by
  rw [frechetMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mul]

/-- Multi-source decoupling of `frechetMatrix`: when every source block `A k` is invertible, the
`k`-th block of `frechetMatrix (multiSourceMatrix A) (multiSourceCoupling ω u) *ᵥ δs` coincides
with the `k`-th single-source Fréchet action. -/
theorem multiSource_frechetMatrix_mulVec_apply {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    {A : KIdx → Matrix Grid Grid ℂ} (hA : ∀ k, IsUnit (A k))
    (ω : ℝ) (u : (Σ _ : KIdx, Grid) → ℂ) (δs : Grid → ℂ) (k : KIdx) (x : Grid) :
    (frechetMatrix (multiSourceMatrix A) (multiSourceCoupling ω u) *ᵥ δs) ⟨k, x⟩ =
      (frechetMatrix (A k) (fieldCouplingBlock ω (fun y ↦ u ⟨k, y⟩)) *ᵥ δs) x := by
  have hslice :
      (fun y ↦ (multiSourceCoupling ω u *ᵥ δs) ⟨k, y⟩) =
        fieldCouplingBlock ω (fun y ↦ u ⟨k, y⟩) *ᵥ δs := by
    ext y
    simp
  rw [frechetMatrix_mulVec, multiSourceMatrix_inv hA, multiSourceMatrix_mulVec_apply, hslice,
    frechetMatrix_mulVec]

/-- Continuous `ℂ`-linear map `(SIdx → ℂ) →L[ℂ] (UIdx → ℂ)` induced by `frechetMatrix A P`. -/
noncomputable def frechetCLM {UIdx SIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    (SIdx → ℂ) →L[ℂ] (UIdx → ℂ) :=
  LinearMap.toContinuousLinearMap (frechetMatrix A P).mulVecLin

/-- Definitional unfolding of `frechetCLM`. -/
theorem frechetCLM_def {UIdx SIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    frechetCLM A P = LinearMap.toContinuousLinearMap (frechetMatrix A P).mulVecLin := by rfl

/-- Evaluation of `frechetCLM A P` on `δs` equals `frechetMatrix A P *ᵥ δs`. -/
@[simp, grind =]
theorem frechetCLM_apply {UIdx SIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx]
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) (δs : SIdx → ℂ) :
    frechetCLM A P δs = frechetMatrix A P *ᵥ δs := by rfl

/-- Exact discrete Helmholtz perturbation subtraction identity: if `(s_n + δs, u_n + δu)` and
`(s_n, u_n)` solve the discrete Helmholtz equation for the same source `f`, then the first-order
linearized residual `A(s_n) δu - P(u_n) δs` equals the bilinear remainder `(ω² diag(δs)) δu`. -/
theorem helmholtzComplexBlock_perturbation_sub {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    {A₀ : Matrix Grid Grid ℂ} {ω : ℝ} {s_n δs u_n δu f : Grid → ℂ}
    (hpert : helmholtzComplexBlock A₀ ω (s_n + δs) *ᵥ (u_n + δu) = f)
    (hbase : helmholtzComplexBlock A₀ ω s_n *ᵥ u_n = f) :
    helmholtzComplexBlock A₀ ω s_n *ᵥ δu - fieldCouplingBlock ω u_n *ᵥ δs =
      (((ω : ℂ) ^ 2) • discreteMassMatrix δs) *ᵥ δu := by
  have hsplit :
      helmholtzComplexBlock A₀ ω (s_n + δs) =
        helmholtzComplexBlock A₀ ω s_n - ((ω : ℂ) ^ 2) • discreteMassMatrix δs := by
    ext x y
    simp only [helmholtzComplexBlock_def, discreteMassMatrix_def, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.diagonal_apply, Pi.add_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hsplit, Matrix.sub_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, hbase,
    smul_discreteMassMatrix_mulVec_eq_fieldCouplingBlock_mulVec] at hpert
  ext x
  have hx := congrFun hpert x
  simp only [Pi.sub_apply, Pi.add_apply] at hx ⊢
  linear_combination hx

/-- Discrete single-source nonlinear Helmholtz forward operator `S(s) = A(s)⁻¹ *ᵥ f`, mapping grid
slowness-squared `s : Grid → ℂ` to the discrete wavefield `(helmholtzComplexBlock A₀ ω s)⁻¹ *ᵥ f`.
-/
noncomputable def discreteForwardOp {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (f : Grid → ℂ) (s : Grid → ℂ) : Grid → ℂ :=
  (helmholtzComplexBlock A₀ ω s)⁻¹ *ᵥ f

/-- Definitional unfolding of `discreteForwardOp`. -/
theorem discreteForwardOp_def {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (f s : Grid → ℂ) :
    discreteForwardOp A₀ ω f s = (helmholtzComplexBlock A₀ ω s)⁻¹ *ᵥ f := by rfl

/-- When `helmholtzComplexBlock A₀ ω s` is invertible, `discreteForwardOp A₀ ω f s` solves the
discrete Helmholtz forward equation `A(s) *ᵥ u = f`. -/
theorem helmholtzComplexBlock_mulVec_discreteForwardOp
    {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    {A₀ : Matrix Grid Grid ℂ} {ω : ℝ} (f : Grid → ℂ) {s : Grid → ℂ}
    (hA : IsUnit (helmholtzComplexBlock A₀ ω s)) :
    helmholtzComplexBlock A₀ ω s *ᵥ discreteForwardOp A₀ ω f s = f := by
  rw [discreteForwardOp_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), Matrix.one_mulVec]

/-- Discrete multi-source nonlinear Helmholtz forward operator `S(s) = A(s)⁻¹ *ᵥ f` across sources
`k : KIdx` sharing grid parameter `s : Grid → ℂ`. -/
noncomputable def multiSourceForwardOp {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ)
    (s : Grid → ℂ) : (Σ _ : KIdx, Grid) → ℂ :=
  (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s)⁻¹ *ᵥ f

/-- Definitional unfolding of `multiSourceForwardOp`. -/
theorem multiSourceForwardOp_def {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ) (s : Grid → ℂ) :
    multiSourceForwardOp A₀ ω f s =
      (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s)⁻¹ *ᵥ f := by rfl

/-- When every source Helmholtz block is invertible, the `k`-th slice of `multiSourceForwardOp`
coincides with the `k`-th single-source `discreteForwardOp`. -/
theorem multiSourceForwardOp_apply {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    {A₀ : KIdx → Matrix Grid Grid ℂ} {ω : ℝ} (f : (Σ _ : KIdx, Grid) → ℂ) {s : Grid → ℂ}
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω s)) (k : KIdx) (x : Grid) :
    multiSourceForwardOp A₀ ω f s ⟨k, x⟩ =
      discreteForwardOp (A₀ k) ω (fun y ↦ f ⟨k, y⟩) s x := by
  rw [multiSourceForwardOp_def, multiSourceMatrix_inv hA, multiSourceMatrix_mulVec_apply,
    discreteForwardOp_def]

/-- When every source Helmholtz block is invertible, `multiSourceForwardOp A₀ ω f s` solves the
bundled discrete multi-source system `multiSourceMatrix A(s) *ᵥ u = f`. -/
theorem multiSourceMatrix_mulVec_multiSourceForwardOp {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    {A₀ : KIdx → Matrix Grid Grid ℂ} {ω : ℝ} (f : (Σ _ : KIdx, Grid) → ℂ) {s : Grid → ℂ}
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω s)) :
    multiSourceMatrix (fun k ↦ helmholtzComplexBlock (A₀ k) ω s) *ᵥ
      multiSourceForwardOp A₀ ω f s = f := by
  have hunit : IsUnit (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s) :=
    (isUnit_multiSourceMatrix_iff _).mpr hA
  rw [multiSourceForwardOp_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

section MatrixInverseChainRule

open scoped Matrix.Norms.Frobenius

private lemma hasFDerivAt_affine_matrixInv_mulVec {UIdx SIdx : Type*}
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx]
    (B₀ : Matrix UIdx UIdx ℂ) (T : (SIdx → ℂ) →ₗ[ℂ] Matrix UIdx UIdx ℂ)
    (f : UIdx → ℂ) (s_n : SIdx → ℂ) (P : Matrix UIdx SIdx ℂ)
    (hB : IsUnit (B₀ - T s_n))
    (hcomm : ∀ δs : SIdx → ℂ, T δs *ᵥ ((B₀ - T s_n)⁻¹ *ᵥ f) = P *ᵥ δs) :
    HasFDerivAt (fun s : SIdx → ℂ ↦ (B₀ - T s)⁻¹ *ᵥ f)
      (frechetCLM (B₀ - T s_n) P) s_n := by
  let Tclm : (SIdx → ℂ) →L[ℂ] Matrix UIdx UIdx ℂ := LinearMap.toContinuousLinearMap T
  let evalCLM : Matrix UIdx UIdx ℂ →L[ℂ] (UIdx → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ f
        map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ f
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M f }
  let u : (Matrix UIdx UIdx ℂ)ˣ := hB.unit
  let Uinv : Matrix UIdx UIdx ℂ := ↑(u⁻¹)
  have hu_coe : (u : Matrix UIdx UIdx ℂ) = B₀ - T s_n := hB.unit_spec
  have hu_inv : Uinv = (B₀ - T s_n)⁻¹ := by
    dsimp only [Uinv]
    rw [← Ring.inverse_unit u, hu_coe, ← Matrix.nonsing_inv_eq_ringInverse]
  have hAff : HasFDerivAt (fun s : SIdx → ℂ ↦ B₀ - Tclm s) (-Tclm) s_n :=
    ((hasFDerivAt_const B₀ s_n).sub Tclm.hasFDerivAt).congr_fderiv (zero_sub Tclm)
  have hInv : HasFDerivAt (fun M : Matrix UIdx UIdx ℂ ↦ M⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℂ (Matrix UIdx UIdx ℂ) Uinv Uinv) (B₀ - T s_n) := by
    have hfn : (fun M : Matrix UIdx UIdx ℂ ↦ M⁻¹) = Ring.inverse :=
      funext fun M ↦ Matrix.nonsing_inv_eq_ringInverse M
    rw [hfn, ← hu_coe]
    exact hasFDerivAt_ringInverse (𝕜 := ℂ) u
  have hComp : HasFDerivAt (fun s : SIdx → ℂ ↦ evalCLM ((B₀ - Tclm s)⁻¹))
      (evalCLM.comp ((-ContinuousLinearMap.mulLeftRight ℂ (Matrix UIdx UIdx ℂ) Uinv Uinv).comp
        (-Tclm))) s_n :=
    (evalCLM.hasFDerivAt).comp s_n (hInv.comp s_n hAff)
  refine hComp.congr_fderiv ?_
  ext δs x
  change ((-(Uinv * (-T δs) * Uinv)) *ᵥ f) x = (frechetMatrix (B₀ - T s_n) P *ᵥ δs) x
  rw [hu_inv, Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hcomm δs, frechetMatrix_mulVec]

end MatrixInverseChainRule

/-- Exact `ℂ`-Fréchet derivative of the single-source nonlinear forward operator
`discreteForwardOp A₀ ω f` at any parameter `s_n` where `helmholtzComplexBlock A₀ ω s_n` is
invertible: `∂S/∂s|_{s_n} = A(s_n)⁻¹ P(u_n)` with `u_n = S(s_n)`. -/
theorem hasFDerivAt_discreteForwardOp {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (f s_n : Grid → ℂ)
    (hA : IsUnit (helmholtzComplexBlock A₀ ω s_n)) :
    HasFDerivAt (discreteForwardOp A₀ ω f)
      (frechetCLM (helmholtzComplexBlock A₀ ω s_n)
        (fieldCouplingBlock ω (discreteForwardOp A₀ ω f s_n))) s_n := by
  let T : (Grid → ℂ) →ₗ[ℂ] Matrix Grid Grid ℂ :=
    { toFun := fun s ↦ ((ω : ℂ) ^ 2) • discreteMassMatrix s
      map_add' := fun s₁ s₂ ↦ by
        ext x y
        simp only [discreteMassMatrix_def, Matrix.add_apply, Matrix.smul_apply,
          Matrix.diagonal_apply, Pi.add_apply, smul_eq_mul]
        split_ifs <;> ring
      map_smul' := fun c s ↦ by
        rw [discreteMassMatrix_def, discreteMassMatrix_def, Matrix.diagonal_smul,
          RingHom.id_apply, smul_comm] }
  exact hasFDerivAt_affine_matrixInv_mulVec A₀ T f s_n
    (fieldCouplingBlock ω (discreteForwardOp A₀ ω f s_n)) hA fun δs ↦
      smul_discreteMassMatrix_mulVec_eq_fieldCouplingBlock_mulVec ω _ δs

/-- Continuous `ℝ`-linear embedding `(Grid → ℝ) →L[ℝ] (Grid → ℂ)` sending a real parameter field
`s` to `Complex.ofReal ∘ s`. -/
noncomputable def ofRealGridCLM (Grid : Type*) [Fintype Grid] :
    (Grid → ℝ) →L[ℝ] (Grid → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun s x ↦ (s x : ℂ)
      map_add' := fun s₁ s₂ ↦ by ext x; simp
      map_smul' := fun r s ↦ by ext x; simp }

/-- Definitional unfolding of `ofRealGridCLM`. -/
theorem ofRealGridCLM_def (Grid : Type*) [Fintype Grid] :
    ofRealGridCLM Grid =
      LinearMap.toContinuousLinearMap
        { toFun := fun s x ↦ (s x : ℂ)
          map_add' := fun s₁ s₂ ↦ by ext x; simp
          map_smul' := fun r s ↦ by ext x; simp } := by rfl

/-- Pointwise evaluation of `ofRealGridCLM`. -/
@[simp, grind =]
theorem ofRealGridCLM_apply {Grid : Type*} [Fintype Grid] (s : Grid → ℝ) (x : Grid) :
    ofRealGridCLM Grid s x = (s x : ℂ) := by rfl

/-- Companion `ℝ`-Fréchet derivative of `s ↦ discreteForwardOp A₀ ω f (Complex.ofReal ∘ s)` for
real-valued grid slowness-squared `s_n : Grid → ℝ`. -/
theorem hasFDerivAt_discreteForwardOp_real {Grid : Type*} [Fintype Grid] [DecidableEq Grid]
    (A₀ : Matrix Grid Grid ℂ) (ω : ℝ) (f : Grid → ℂ) (s_n : Grid → ℝ)
    (hA : IsUnit (helmholtzComplexBlock A₀ ω (Complex.ofReal ∘ s_n))) :
    HasFDerivAt (fun s : Grid → ℝ ↦ discreteForwardOp A₀ ω f (Complex.ofReal ∘ s))
      (((frechetCLM (helmholtzComplexBlock A₀ ω (Complex.ofReal ∘ s_n))
        (fieldCouplingBlock ω (discreteForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))).restrictScalars
          ℝ).comp (ofRealGridCLM Grid)) s_n := by
  exact ((hasFDerivAt_discreteForwardOp A₀ ω f (Complex.ofReal ∘ s_n) hA).restrictScalars
    ℝ).comp s_n (ofRealGridCLM Grid).hasFDerivAt

/-- Exact `ℂ`-Fréchet derivative of the multi-source nonlinear forward operator
`multiSourceForwardOp A₀ ω f` at any shared parameter `s_n` where every source block is invertible:
`∂S/∂s|_{s_n} = A(s_n)⁻¹ P(u_n)` with `A(s_n) = multiSourceMatrix ...` and stacked coupling
`P(u_n) = multiSourceCoupling ω (S(s_n))`. -/
theorem hasFDerivAt_multiSourceForwardOp {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ) (s_n : Grid → ℂ)
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω s_n)) :
    HasFDerivAt (multiSourceForwardOp A₀ ω f)
      (frechetCLM (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s_n)
        (multiSourceCoupling ω (multiSourceForwardOp A₀ ω f s_n))) s_n := by
  let T : (Grid → ℂ) →ₗ[ℂ] Matrix (Σ _ : KIdx, Grid) (Σ _ : KIdx, Grid) ℂ :=
    { toFun := fun s ↦ multiSourceMatrix fun _ ↦ ((ω : ℂ) ^ 2) • discreteMassMatrix s
      map_add' := fun s₁ s₂ ↦ by
        ext ⟨k, x⟩ ⟨k', y⟩
        by_cases hk : k = k'
        · subst hk; simp only [Matrix.add_apply, multiSourceMatrix_apply_eq, Matrix.smul_apply,
            discreteMassMatrix_def, Matrix.diagonal_apply, Pi.add_apply, smul_eq_mul]
          split_ifs <;> ring
        · simp [multiSourceMatrix_apply_ne _ _ _ hk]
      map_smul' := fun c s ↦ by
        ext ⟨k, x⟩ ⟨k', y⟩
        by_cases hk : k = k'
        · subst hk; simp only [RingHom.id_apply, multiSourceMatrix_apply_eq, Matrix.smul_apply,
            discreteMassMatrix_def, Matrix.diagonal_smul]; rw [smul_comm]
        · simp [multiSourceMatrix_apply_ne _ _ _ hk] }
  have hmat : ∀ s : Grid → ℂ,
      (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω s) =
        multiSourceMatrix A₀ - T s := fun s ↦ by
    ext ⟨k, x⟩ ⟨k', y⟩
    by_cases hk : k = k'
    · subst hk; simp [T, helmholtzComplexBlock_def]
    · simp [T, multiSourceMatrix_apply_ne _ _ _ hk]
  have hunit : IsUnit (multiSourceMatrix A₀ - T s_n) :=
    hmat s_n ▸ (isUnit_multiSourceMatrix_iff _).mpr hA
  have hfn : multiSourceForwardOp A₀ ω f = fun s ↦ (multiSourceMatrix A₀ - T s)⁻¹ *ᵥ f :=
    funext fun s ↦ by rw [multiSourceForwardOp_def, hmat s]
  rw [hfn, hmat s_n]
  refine hasFDerivAt_affine_matrixInv_mulVec (multiSourceMatrix A₀) T f s_n
    (multiSourceCoupling ω ((multiSourceMatrix A₀ - T s_n)⁻¹ *ᵥ f)) hunit fun δs ↦ ?_
  ext ⟨k, x⟩
  change ((multiSourceMatrix fun _ ↦ ((ω : ℂ) ^ 2) • discreteMassMatrix δs) *ᵥ
      ((multiSourceMatrix A₀ - T s_n)⁻¹ *ᵥ f)) ⟨k, x⟩ =
    (multiSourceCoupling ω ((multiSourceMatrix A₀ - T s_n)⁻¹ *ᵥ f) *ᵥ δs) ⟨k, x⟩
  rw [multiSourceMatrix_mulVec_apply, Matrix.smul_mulVec, Pi.smul_apply,
    discreteMassMatrix_mulVec, multiSourceCoupling_mulVec, smul_eq_mul]
  ring

/-- Companion `ℝ`-Fréchet derivative of `s ↦ multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s)` for
real-valued shared grid slowness-squared `s_n : Grid → ℝ`. -/
theorem hasFDerivAt_multiSourceForwardOp_real {KIdx Grid : Type*}
    [Fintype KIdx] [DecidableEq KIdx] [Fintype Grid] [DecidableEq Grid]
    (A₀ : KIdx → Matrix Grid Grid ℂ) (ω : ℝ) (f : (Σ _ : KIdx, Grid) → ℂ) (s_n : Grid → ℝ)
    (hA : ∀ k, IsUnit (helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n))) :
    HasFDerivAt (fun s : Grid → ℝ ↦ multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s))
      (((frechetCLM
        (multiSourceMatrix fun k ↦ helmholtzComplexBlock (A₀ k) ω (Complex.ofReal ∘ s_n))
        (multiSourceCoupling ω
          (multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n)))).restrictScalars ℝ).comp
        (ofRealGridCLM Grid)) s_n := by
  exact ((hasFDerivAt_multiSourceForwardOp A₀ ω f (Complex.ofReal ∘ s_n) hA).restrictScalars
    ℝ).comp s_n (ofRealGridCLM Grid).hasFDerivAt

end ForwardLinearization

end Papers.arxiv_2204_06489
