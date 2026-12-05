module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Fernandez de Cordoba, R. Gallego
   Torrome, S. Gavasso, J. M. Isidro, "On the cosmological constant as a quantum operator",
   arXiv:2207.14611 (v1), https://arxiv.org/abs/2207.14611v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Core Definitions for Cosmological-Constant Fluid and FLRW Potentials

This module collects the shared definitions and `@[simp]` / `_def` API lemmas for the
formalization of *On the cosmological constant as a quantum operator* (`arXiv:2207.14611v1`)
under standard Lean axioms:

* Madelung wavefunction, probability density, velocity field, quantum potential, and the
  continuity, Euler, Schrödinger, quantum Hamilton--Jacobi, and Poisson PDE predicates.
* The exponentially expanding FLRW scale factor $a(t) = \exp(H_0 (t - t_0))$.
* The radial cosmological-constant source functions and radial gravitational potentials in flat,
  spherical, and hyperbolic FLRW spaces.

## Main declarations

* `Papers.arxiv_2207_14611.flrwScaleFactor`: exponential FLRW scale factor
  $a(t) = \exp(H_0 (t - t_0))$.
* `Papers.arxiv_2207_14611.madelungWavefunction`,
  `Papers.arxiv_2207_14611.madelungDensity`,
  `Papers.arxiv_2207_14611.madelungVelocity`,
  `Papers.arxiv_2207_14611.quantumPotential`: Madelung polar decomposition variables.
* `Papers.arxiv_2207_14611.IsContinuitySolutionOn`,
  `Papers.arxiv_2207_14611.IsPressureForceEulerSolutionOn`,
  `Papers.arxiv_2207_14611.IsEulerFluidSolutionOn`,
  `Papers.arxiv_2207_14611.IsSchrodingerSolutionOn`,
  `Papers.arxiv_2207_14611.IsQuantumHamiltonJacobiOn`,
  `Papers.arxiv_2207_14611.IsPoissonEquationOn`: hydrodynamic, quantum, and Poisson PDEs.
* `Papers.arxiv_2207_14611.flatLambda`, `Papers.arxiv_2207_14611.flatPotential`,
  `Papers.arxiv_2207_14611.sphericalLambda`, `Papers.arxiv_2207_14611.sphericalPotential`,
  `Papers.arxiv_2207_14611.hyperbolicLambda`,
  `Papers.arxiv_2207_14611.hyperbolicPotential`: radial source terms and potentials.

## Source correspondence

* `main.tex` (compiled lines 1--296):
  - Eq.: `IsContinuitySolutionOn`, `IsPressureForceEulerSolutionOn`,
    `IsEulerFluidSolutionOn`.
  - Eq.: `madelungWavefunction`.
  - Eqs.,: `madelungDensity`, `madelungVelocity`,
    `quantumPotential`.
  - Eq.: `IsPoissonEquationOn`.
  - Eq.: `flrwScaleFactor`.
  - Eqs.,: `flatLambda`, `flatPotential`.
  - Eqs.,: `sphericalLambda`, `sphericalPotential`.
  - Eqs.,: `hyperbolicLambda`, `hyperbolicPotential`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_14611

open IncompressibleNavierStokes
open scoped Gradient Laplacian RealInnerProductSpace

/-! ### Exponential FLRW Scale Factor -/

section ScaleFactor

/-- Exponentially expanding FLRW scale factor $a(t) = \exp(H_0 (t - t_0))$. -/
def flrwScaleFactor (H₀ t₀ t : ℝ) : ℝ :=
  Real.exp (H₀ * (t - t₀))

theorem flrwScaleFactor_def (H₀ t₀ t : ℝ) :
    flrwScaleFactor H₀ t₀ t = Real.exp (H₀ * (t - t₀)) := by
  rw [flrwScaleFactor]

@[simp, grind =]
theorem flrwScaleFactor_apply (H₀ t₀ t : ℝ) :
    flrwScaleFactor H₀ t₀ t = Real.exp (H₀ * (t - t₀)) := by
  rw [flrwScaleFactor]

/-- The exponential FLRW scale factor is strictly positive everywhere. -/
theorem flrwScaleFactor_pos (H₀ t₀ t : ℝ) : 0 < flrwScaleFactor H₀ t₀ t := by
  rw [flrwScaleFactor_apply]
  exact Real.exp_pos _

/-- At the present era $t = t_0$, the FLRW scale factor equals $1$. -/
theorem flrwScaleFactor_present (H₀ t₀ : ℝ) : flrwScaleFactor H₀ t₀ t₀ = 1 := by
  simp

end ScaleFactor

/-! ### Madelung Variables and Fluid / Quantum PDEs -/

section MadelungAndFluid

/-- Madelung polar-form wavefunction $\Psi(t, x) = \exp(S(t, x) + \mathrm{i} I(t, x) / \hbar)$. -/
def madelungWavefunction (ℏ : ℝ) (S I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℂ :=
  Complex.exp ((S (t, x) : ℂ) + Complex.I * ((I (t, x) / ℏ : ℝ) : ℂ))

theorem madelungWavefunction_def (ℏ : ℝ) (S I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungWavefunction ℏ S I t x =
      Complex.exp ((S (t, x) : ℂ) + Complex.I * ((I (t, x) / ℏ : ℝ) : ℂ)) := by
  rw [madelungWavefunction]

@[simp, grind =]
theorem madelungWavefunction_apply (ℏ : ℝ) (S I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungWavefunction ℏ S I t x =
      Complex.exp ((S (t, x) : ℂ) + Complex.I * ((I (t, x) / ℏ : ℝ) : ℂ)) := by
  rw [madelungWavefunction]

/-- Madelung fluid mass/probability density $\rho(t, x) = \exp(2 S(t, x))$. -/
def madelungDensity (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  Real.exp (2 * S (t, x))

theorem madelungDensity_def (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungDensity S t x = Real.exp (2 * S (t, x)) := by
  rw [madelungDensity]

@[simp, grind =]
theorem madelungDensity_apply (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungDensity S t x = Real.exp (2 * S (t, x)) := by
  rw [madelungDensity]

/-- The Madelung density is strictly positive everywhere. -/
theorem madelungDensity_pos (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    0 < madelungDensity S t x := by
  rw [madelungDensity_apply]
  exact Real.exp_pos _

/-- Madelung fluid velocity field $\mathbf{v}(t, x) = M^{-1} \nabla I(t, x)$. -/
def madelungVelocity (M : ℝ) (I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) : Vec3 :=
  M⁻¹ • ∇ (fun y ↦ I (t, y)) x

theorem madelungVelocity_def (M : ℝ) (I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungVelocity M I t x = M⁻¹ • ∇ (fun y ↦ I (t, y)) x := by
  rw [madelungVelocity]

@[simp, grind =]
theorem madelungVelocity_apply (M : ℝ) (I : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    madelungVelocity M I t x = M⁻¹ • ∇ (fun y ↦ I (t, y)) x := by
  rw [madelungVelocity]

/-- Quantum potential
$Q(t, x) = -\frac{\hbar^2}{2M}\bigl(\|\nabla S(t, x)\|^2 + \Delta S(t, x)\bigr)$. -/
def quantumPotential (ℏ M : ℝ) (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) : ℝ :=
  -(ℏ ^ 2 / (2 * M)) *
    (‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 + Δ (fun y ↦ S (t, y)) x)

theorem quantumPotential_def (ℏ M : ℝ) (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    quantumPotential ℏ M S t x =
      -(ℏ ^ 2 / (2 * M)) *
        (‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 + Δ (fun y ↦ S (t, y)) x) := by
  rw [quantumPotential]

@[simp, grind =]
theorem quantumPotential_apply (ℏ M : ℝ) (S : ℝ × Vec3 → ℝ) (t : ℝ) (x : Vec3) :
    quantumPotential ℏ M S t x =
      -(ℏ ^ 2 / (2 * M)) *
        (‖∇ (fun y ↦ S (t, y)) x‖ ^ 2 + Δ (fun y ↦ S (t, y)) x) := by
  rw [quantumPotential]

/-- Classical continuity equation $\partial_t \rho + \nabla \cdot (\rho \mathbf{v}) = 0$
on $T \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^3$. -/
def IsContinuitySolutionOn (T : Set ℝ) (Ω : Set Vec3)
    (ρ : ℝ × Vec3 → ℝ) (v : ℝ × Vec3 → Vec3) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ ρ (t, y) • v (t, y)) x ∧
    deriv (fun s ↦ ρ (s, x)) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ ρ (t, y) • v (t, y)) x = 0

@[simp, grind =]
theorem isContinuitySolutionOn_iff (T : Set ℝ) (Ω : Set Vec3)
    (ρ : ℝ × Vec3 → ℝ) (v : ℝ × Vec3 → Vec3) :
    IsContinuitySolutionOn T Ω ρ v ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ ρ (s, x)) t ∧
        DifferentiableAt ℝ (fun y ↦ ρ (t, y) • v (t, y)) x ∧
        deriv (fun s ↦ ρ (s, x)) t +
          TauCeti.PDE.pointwiseDiv (fun y ↦ ρ (t, y) • v (t, y)) x = 0 :=
  Iff.rfl

/-- Classical Euler velocity equation with specific pressure acceleration term `pressAccel`
(standing for $\rho^{-1} \nabla p$) and external body force `F` on $T \times \Omega$:
$\partial_t \mathbf{v} + (\mathbf{v}\cdot\nabla)\mathbf{v} + \mathrm{pressAccel} - \mathbf{F} = 0$.
-/
def IsPressureForceEulerSolutionOn (T : Set ℝ) (Ω : Set Vec3)
    (v : ℝ × Vec3 → Vec3) (pressAccel F : ℝ × Vec3 → Vec3) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
    DifferentiableAt ℝ (fun y ↦ v (t, y)) x ∧
    deriv (fun s ↦ v (s, x)) t +
      TauCeti.PDE.directionalConvection (fun y ↦ v (t, y)) (fun y ↦ v (t, y)) x +
      pressAccel (t, x) - F (t, x) = 0

@[simp, grind =]
theorem isPressureForceEulerSolutionOn_iff (T : Set ℝ) (Ω : Set Vec3)
    (v pressAccel F : ℝ × Vec3 → Vec3) :
    IsPressureForceEulerSolutionOn T Ω v pressAccel F ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ v (s, x)) t ∧
        DifferentiableAt ℝ (fun y ↦ v (t, y)) x ∧
        deriv (fun s ↦ v (s, x)) t +
          TauCeti.PDE.directionalConvection (fun y ↦ v (t, y)) (fun y ↦ v (t, y)) x +
          pressAccel (t, x) - F (t, x) = 0 :=
  Iff.rfl

/-- Classical Euler fluid equation $\partial_t \mathbf{v} + (\mathbf{v} \cdot \nabla)\mathbf{v} +
\rho^{-1} \nabla p - \mathbf{F} = 0$ with scalar pressure $p$ and nonvanishing density $\rho$. -/
def IsEulerFluidSolutionOn (T : Set ℝ) (Ω : Set Vec3)
    (ρ : ℝ × Vec3 → ℝ) (v : ℝ × Vec3 → Vec3)
    (p : ℝ × Vec3 → ℝ) (F : ℝ × Vec3 → Vec3) : Prop :=
  (∀ t ∈ T, ∀ x ∈ Ω, ρ (t, x) ≠ 0 ∧ DifferentiableAt ℝ (fun y ↦ p (t, y)) x) ∧
  IsPressureForceEulerSolutionOn T Ω v
    (fun z ↦ (ρ z)⁻¹ • ∇ (fun y ↦ p (z.1, y)) z.2) F

@[simp, grind =]
theorem isEulerFluidSolutionOn_iff (T : Set ℝ) (Ω : Set Vec3)
    (ρ : ℝ × Vec3 → ℝ) (v : ℝ × Vec3 → Vec3)
    (p : ℝ × Vec3 → ℝ) (F : ℝ × Vec3 → Vec3) :
    IsEulerFluidSolutionOn T Ω ρ v p F ↔
      (∀ t ∈ T, ∀ x ∈ Ω, ρ (t, x) ≠ 0 ∧ DifferentiableAt ℝ (fun y ↦ p (t, y)) x) ∧
      IsPressureForceEulerSolutionOn T Ω v
        (fun z ↦ (ρ z)⁻¹ • ∇ (fun y ↦ p (z.1, y)) z.2) F :=
  Iff.rfl

/-- Time-dependent nonrelativistic Schrödinger equation
$\mathrm{i}\hbar \partial_t \Psi = -\frac{\hbar^2}{2M}\Delta \Psi + V \Psi$
on $T \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^3$. -/
def IsSchrodingerSolutionOn (ℏ M : ℝ) (T : Set ℝ) (Ω : Set Vec3)
    (Ψ : ℝ × Vec3 → ℂ) (V : ℝ × Vec3 → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ Ψ (s, x)) t ∧
    ContDiffAt ℝ 2 (fun y ↦ Ψ (t, y)) x ∧
    Complex.I * (ℏ : ℂ) * deriv (fun s ↦ Ψ (s, x)) t =
      (-((ℏ ^ 2 / (2 * M) : ℝ) : ℂ)) * Δ (fun y ↦ Ψ (t, y)) x +
        (V (t, x) : ℂ) * Ψ (t, x)

@[simp, grind =]
theorem isSchrodingerSolutionOn_iff (ℏ M : ℝ) (T : Set ℝ) (Ω : Set Vec3)
    (Ψ : ℝ × Vec3 → ℂ) (V : ℝ × Vec3 → ℝ) :
    IsSchrodingerSolutionOn ℏ M T Ω Ψ V ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ Ψ (s, x)) t ∧
        ContDiffAt ℝ 2 (fun y ↦ Ψ (t, y)) x ∧
        Complex.I * (ℏ : ℂ) * deriv (fun s ↦ Ψ (s, x)) t =
          (-((ℏ ^ 2 / (2 * M) : ℝ) : ℂ)) * Δ (fun y ↦ Ψ (t, y)) x +
            (V (t, x) : ℂ) * Ψ (t, x) :=
  Iff.rfl

/-- Quantum Hamilton--Jacobi equation
$\partial_t I + \frac{1}{2M}\|\nabla I\|^2 + Q + V = 0$ on $T \times \Omega$. -/
def IsQuantumHamiltonJacobiOn (ℏ M : ℝ) (T : Set ℝ) (Ω : Set Vec3)
    (S I V : ℝ × Vec3 → ℝ) : Prop :=
  ∀ t ∈ T, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ I (s, x)) t ∧
    ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x ∧
    ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x ∧
    deriv (fun s ↦ I (s, x)) t +
      (2 * M)⁻¹ * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
      quantumPotential ℏ M S t x + V (t, x) = 0

@[simp, grind =]
theorem isQuantumHamiltonJacobiOn_iff (ℏ M : ℝ) (T : Set ℝ) (Ω : Set Vec3)
    (S I V : ℝ × Vec3 → ℝ) :
    IsQuantumHamiltonJacobiOn ℏ M T Ω S I V ↔
      ∀ t ∈ T, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ I (s, x)) t ∧
        ContDiffAt ℝ 2 (fun y ↦ I (t, y)) x ∧
        ContDiffAt ℝ 2 (fun y ↦ S (t, y)) x ∧
        deriv (fun s ↦ I (s, x)) t +
          (2 * M)⁻¹ * ‖∇ (fun y ↦ I (t, y)) x‖ ^ 2 +
          quantumPotential ℏ M S t x + V (t, x) = 0 :=
  Iff.rfl

/-- Classical Poisson equation $\Delta U = \Lambda$ on a spatial domain
$\Omega \subseteq \mathbb{R}^3$. -/
def IsPoissonEquationOn (Ω : Set Vec3) (U Λ : Vec3 → ℝ) : Prop :=
  ∀ x ∈ Ω, ContDiffAt ℝ 2 U x ∧ Δ U x = Λ x

@[simp, grind =]
theorem isPoissonEquationOn_iff (Ω : Set Vec3) (U Λ : Vec3 → ℝ) :
    IsPoissonEquationOn Ω U Λ ↔ ∀ x ∈ Ω, ContDiffAt ℝ 2 U x ∧ Δ U x = Λ x :=
  Iff.rfl

end MadelungAndFluid

/-! ### FLRW Radial Cosmological-Constant Sources and Gravitational Potentials -/

section RadialPotentials

/-- Flat FLRW radial cosmological-constant source $\Lambda_0(r) = C_0 / r^2$. -/
def flatLambda (C₀ r : ℝ) : ℝ :=
  C₀ / r ^ 2

theorem flatLambda_def (C₀ r : ℝ) : flatLambda C₀ r = C₀ / r ^ 2 := by
  rw [flatLambda]

@[simp, grind =]
theorem flatLambda_apply (C₀ r : ℝ) : flatLambda C₀ r = C₀ / r ^ 2 := by
  rw [flatLambda]

/-- Flat FLRW radial gravitational potential $U_0(r) = C_0 \ln(r / r_1) + r_2 / r$. -/
def flatPotential (C₀ r₁ r₂ r : ℝ) : ℝ :=
  C₀ * Real.log (r / r₁) + r₂ / r

theorem flatPotential_def (C₀ r₁ r₂ r : ℝ) :
    flatPotential C₀ r₁ r₂ r = C₀ * Real.log (r / r₁) + r₂ / r := by
  rw [flatPotential]

@[simp, grind =]
theorem flatPotential_apply (C₀ r₁ r₂ r : ℝ) :
    flatPotential C₀ r₁ r₂ r = C₀ * Real.log (r / r₁) + r₂ / r := by
  rw [flatPotential]

/-- Spherical FLRW radial cosmological-constant source
$\Lambda_+(\chi) = C_+ / (R_0^2 \sin^2 \chi)$. -/
def sphericalLambda (C_plus R₀ χ : ℝ) : ℝ :=
  C_plus / (R₀ ^ 2 * Real.sin χ ^ 2)

theorem sphericalLambda_def (C_plus R₀ χ : ℝ) :
    sphericalLambda C_plus R₀ χ = C_plus / (R₀ ^ 2 * Real.sin χ ^ 2) := by
  rw [sphericalLambda]

@[simp, grind =]
theorem sphericalLambda_apply (C_plus R₀ χ : ℝ) :
    sphericalLambda C_plus R₀ χ = C_plus / (R₀ ^ 2 * Real.sin χ ^ 2) := by
  rw [sphericalLambda]

/-- Spherical FLRW radial gravitational potential
$U_+(\chi) = C_+ (\ln \sin \chi - \chi \cot \chi) + \chi_1^+ \cot \chi + \chi_2^+$. -/
def sphericalPotential (C_plus χ₁ χ₂ χ : ℝ) : ℝ :=
  C_plus * (Real.log (Real.sin χ) - χ * Real.cot χ) + χ₁ * Real.cot χ + χ₂

theorem sphericalPotential_def (C_plus χ₁ χ₂ χ : ℝ) :
    sphericalPotential C_plus χ₁ χ₂ χ =
      C_plus * (Real.log (Real.sin χ) - χ * Real.cot χ) + χ₁ * Real.cot χ + χ₂ := by
  rw [sphericalPotential]

@[simp, grind =]
theorem sphericalPotential_apply (C_plus χ₁ χ₂ χ : ℝ) :
    sphericalPotential C_plus χ₁ χ₂ χ =
      C_plus * (Real.log (Real.sin χ) - χ * Real.cot χ) + χ₁ * Real.cot χ + χ₂ := by
  rw [sphericalPotential]

/-- Hyperbolic FLRW radial cosmological-constant source
$\Lambda_-(\chi) = C_- / (R_0^2 \sinh^2 \chi)$. -/
def hyperbolicLambda (C_minus R₀ χ : ℝ) : ℝ :=
  C_minus / (R₀ ^ 2 * Real.sinh χ ^ 2)

theorem hyperbolicLambda_def (C_minus R₀ χ : ℝ) :
    hyperbolicLambda C_minus R₀ χ = C_minus / (R₀ ^ 2 * Real.sinh χ ^ 2) := by
  rw [hyperbolicLambda]

@[simp, grind =]
theorem hyperbolicLambda_apply (C_minus R₀ χ : ℝ) :
    hyperbolicLambda C_minus R₀ χ = C_minus / (R₀ ^ 2 * Real.sinh χ ^ 2) := by
  rw [hyperbolicLambda]

/-- Hyperbolic FLRW radial gravitational potential
$U_-(\chi) = C_- (\ln \sinh \chi - \chi \coth \chi) + \chi_1^- \coth \chi + \chi_2^-$. -/
def hyperbolicPotential (C_minus χ₁ χ₂ χ : ℝ) : ℝ :=
  C_minus * (Real.log (Real.sinh χ) - χ * Real.coth χ) + χ₁ * Real.coth χ + χ₂

theorem hyperbolicPotential_def (C_minus χ₁ χ₂ χ : ℝ) :
    hyperbolicPotential C_minus χ₁ χ₂ χ =
      C_minus * (Real.log (Real.sinh χ) - χ * Real.coth χ) + χ₁ * Real.coth χ + χ₂ := by
  rw [hyperbolicPotential]

@[simp, grind =]
theorem hyperbolicPotential_apply (C_minus χ₁ χ₂ χ : ℝ) :
    hyperbolicPotential C_minus χ₁ χ₂ χ =
      C_minus * (Real.log (Real.sinh χ) - χ * Real.coth χ) + χ₁ * Real.coth χ + χ₂ := by
  rw [hyperbolicPotential]

end RadialPotentials

end Papers.arxiv_2207_14611
