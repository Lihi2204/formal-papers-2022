module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carles Tardío Pi, Jorge A. Castillo Medina, and
Pablo Padilla Longoria, "Synchronization Fronts in a Spatially Extended System of Hybrid
Rayleigh-van der Pol Oscillators", arXiv:2208.09119 (v1), https://arxiv.org/abs/2208.09119.
Original paper copyright (c) 2022 Carles Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla
Longoria, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PaperLib.Analysis.DifferenceEquation.LatticeDifferential.LinearEquation
public import PaperLib.Analysis.Sobolev.BoxBoundaryPoincare.Defs

/-!
# Core Dynamical Equations, Lattice Couplings, and Continuum PDE Predicates

This module defines the dynamical vector fields, discrete Hookean lattice couplings, continuum
partial differential equation predicates, and linearized network oscillator predicates from
Carles Tardío Pi, Jorge A. Castillo Medina, and Pablo Padilla Longoria, *Synchronization Fronts
in a Spatially Extended System of Hybrid Rayleigh-van der Pol Oscillators* (`arXiv:2208.09119v1`):

1. **Classical and hybrid oscillator ODEs** (Section 2, line 181): right-hand sides and global
solution predicates
   for the van der Pol (`vanDerPolRHS`, `IsVanDerPolSol`), Rayleigh (`rayleighRHS`,
   `IsRayleighSol`), and hybrid Rayleigh–van der Pol (`unfactoredHybridRvdPRHS`,
   `line181HybridRvdPRHS`, `hybridRvdPRHS`, `IsHybridRvdPSol`) oscillators.
2. **Rotating-frame ansatz and Stuart–Landau envelope equation** (Section 2,
   lines 116–135): `rotatingFrameWave`, `complexAmplitude`, `stuartLandauRHS`, and
   `IsStuartLandauSol`.
3. **Discrete 1D and 3D Hookean lattice couplings** (Section 2): nearest-neighbor couplings
`discreteCoupling1D` and `discreteCoupling3D`,
   expressed via the canonical discrete Laplacians `Lattice.discreteLaplacian` and
   `DiscreteBox.discreteLaplacian`.
4. **Continuum 1D/3D PDEs, spatially homogeneous ODE, and coupled network ODEs** (Section 2,
lines 248–296; Section 4):
   `IsHybridRvdPPDE1D`, `amplitudeRvdPRHS`, `IsAmplitudeRvdPPDE1D`, `IsHybridRvdPPDE3D`,
   `IsHomogeneousRvdPSol`, `rowDegree`, and `IsLinearCoupledOscillatorSol`.
-/

public section

open InnerProductSpace Laplacian PaperLib

namespace Papers.arxiv_2208_09119

/-! ### 1. Classical and hybrid Rayleigh–van der Pol oscillator ODEs -/

/-- Acceleration right-hand side $-\omega_0^2 u + \varepsilon (1 - u^2) v$ of the classical
second-order van der Pol oscillator $\ddot{u} + \omega_0^2 u - \varepsilon (1 - u^2) \dot{u} = 0$
for position $u$ and velocity $v = \dot{u}$. -/
def vanDerPolRHS (ω₀ ε u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v

/-- Definitional unfolding of `vanDerPolRHS`. -/
theorem vanDerPolRHS_def (ω₀ ε u v : ℝ) :
    vanDerPolRHS ω₀ ε u v = -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v := by
  rfl

/-- At zero damping parameter $\varepsilon = 0$, `vanDerPolRHS` reduces to the linear
harmonic restoring force $-\omega_0^2 u$. -/
@[simp, grind =]
theorem vanDerPolRHS_zero_damping (ω₀ u v : ℝ) :
    vanDerPolRHS ω₀ 0 u v = -ω₀ ^ 2 * u := by
  simp [vanDerPolRHS_def]

/-- At the origin $(u, v) = (0, 0)$, `vanDerPolRHS` vanishes. -/
@[simp, grind =]
theorem vanDerPolRHS_zero_state (ω₀ ε : ℝ) :
    vanDerPolRHS ω₀ ε 0 0 = 0 := by
  simp [vanDerPolRHS_def]

/-- Classical global solution predicate on $\mathbb{R}$ for the second-order van der Pol ODE
$\ddot{u} = -\omega_0^2 u + \varepsilon (1 - u^2) \dot{u}$. -/
def IsVanDerPolSol (ω₀ ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
    ∀ t, HasDerivAt v (vanDerPolRHS ω₀ ε (u t) (v t)) t

/-- Definitional equality for `IsVanDerPolSol`. -/
theorem isVanDerPolSol_def (ω₀ ε : ℝ) (u : ℝ → ℝ) :
    IsVanDerPolSol ω₀ ε u = (∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (vanDerPolRHS ω₀ ε (u t) (v t)) t) := by
  rfl

/-- Equivalence characterizing `IsVanDerPolSol`. -/
@[simp, grind =]
theorem isVanDerPolSol_iff {ω₀ ε : ℝ} {u : ℝ → ℝ} :
    IsVanDerPolSol ω₀ ε u ↔ ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (vanDerPolRHS ω₀ ε (u t) (v t)) t := by
  rfl

/-- The identically zero trajectory is a global solution of the van der Pol ODE. -/
theorem isVanDerPolSol_zero (ω₀ ε : ℝ) :
    IsVanDerPolSol ω₀ ε (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun t ↦ hasDerivAt_const t 0, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- Acceleration right-hand side $-\omega_0^2 u + \varepsilon (1 - v^2) v$ of the classical
second-order Rayleigh oscillator $\ddot{u} + \omega_0^2 u - \varepsilon (1 - \dot{u}^2) \dot{u} = 0$
for position $u$ and velocity $v = \dot{u}$. -/
def rayleighRHS (ω₀ ε u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (1 - v ^ 2) * v

/-- Definitional unfolding of `rayleighRHS`. -/
theorem rayleighRHS_def (ω₀ ε u v : ℝ) :
    rayleighRHS ω₀ ε u v = -ω₀ ^ 2 * u + ε * (1 - v ^ 2) * v := by
  rfl

/-- At zero damping parameter $\varepsilon = 0$, `rayleighRHS` reduces to the linear
harmonic restoring force $-\omega_0^2 u$. -/
@[simp, grind =]
theorem rayleighRHS_zero_damping (ω₀ u v : ℝ) :
    rayleighRHS ω₀ 0 u v = -ω₀ ^ 2 * u := by
  simp [rayleighRHS_def]

/-- At the origin $(u, v) = (0, 0)$, `rayleighRHS` vanishes. -/
@[simp, grind =]
theorem rayleighRHS_zero_state (ω₀ ε : ℝ) :
    rayleighRHS ω₀ ε 0 0 = 0 := by
  simp [rayleighRHS_def]

/-- Classical global solution predicate on $\mathbb{R}$ for the second-order Rayleigh ODE
$\ddot{u} = -\omega_0^2 u + \varepsilon (1 - \dot{u}^2) \dot{u}$. -/
def IsRayleighSol (ω₀ ε : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
    ∀ t, HasDerivAt v (rayleighRHS ω₀ ε (u t) (v t)) t

/-- Definitional equality for `IsRayleighSol`. -/
theorem isRayleighSol_def (ω₀ ε : ℝ) (u : ℝ → ℝ) :
    IsRayleighSol ω₀ ε u = (∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (rayleighRHS ω₀ ε (u t) (v t)) t) := by
  rfl

/-- Equivalence characterizing `IsRayleighSol`. -/
@[simp, grind =]
theorem isRayleighSol_iff {ω₀ ε : ℝ} {u : ℝ → ℝ} :
    IsRayleighSol ω₀ ε u ↔ ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (rayleighRHS ω₀ ε (u t) (v t)) t := by
  rfl

/-- The identically zero trajectory is a global solution of the Rayleigh ODE. -/
theorem isRayleighSol_zero (ω₀ ε : ℝ) :
    IsRayleighSol ω₀ ε (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun t ↦ hasDerivAt_const t 0, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- Unfactored acceleration right-hand side
$-\omega_0^2 u + \varepsilon (1 - u^2) v + \delta v^3$ printed in `\label{equation2}` (line 140)
of `arXiv:2208.09119v1`: $\ddot{u} + \omega_0^2 u - \varepsilon (1 - u^2) \dot{u} -
\delta \dot{u}^3 = 0$. -/
def unfactoredHybridRvdPRHS (ω₀ ε δ u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v + δ * v ^ 3

/-- Definitional unfolding of `unfactoredHybridRvdPRHS`. -/
theorem unfactoredHybridRvdPRHS_def (ω₀ ε δ u v : ℝ) :
    unfactoredHybridRvdPRHS ω₀ ε δ u v = -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v + δ * v ^ 3 := by
  rfl

/-- Unfactored acceleration right-hand side
$-\omega_0^2 u + \varepsilon (1 - u^2) v - \delta v^3$ printed in line 181 of
`arXiv:2208.09119v1` before factoring $\varepsilon$ out in `\label{eq1}`. -/
def line181HybridRvdPRHS (ω₀ ε δ u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v - δ * v ^ 3

/-- Definitional unfolding of `line181HybridRvdPRHS`. -/
theorem line181HybridRvdPRHS_def (ω₀ ε δ u v : ℝ) :
    line181HybridRvdPRHS ω₀ ε δ u v = -ω₀ ^ 2 * u + ε * (1 - u ^ 2) * v - δ * v ^ 3 := by
  rfl

/-- Factored acceleration right-hand side
$-\omega_0^2 u + \varepsilon (1 - u^2 - \delta v^2) v$ of the hybrid Rayleigh–van der Pol
oscillator (`\label{eq1}`, line 186). -/
def hybridRvdPRHS (ω₀ ε δ u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (1 - u ^ 2 - δ * v ^ 2) * v

/-- Definitional unfolding of `hybridRvdPRHS`. -/
theorem hybridRvdPRHS_def (ω₀ ε δ u v : ℝ) :
    hybridRvdPRHS ω₀ ε δ u v = -ω₀ ^ 2 * u + ε * (1 - u ^ 2 - δ * v ^ 2) * v := by
  rfl

/-- Classical global solution predicate on $\mathbb{R}$ for the factored hybrid Rayleigh–van der Pol
ODE $\ddot{u} = -\omega_0^2 u + \varepsilon (1 - u^2 - \delta \dot{u}^2) \dot{u}$. -/
def IsHybridRvdPSol (ω₀ ε δ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
    ∀ t, HasDerivAt v (hybridRvdPRHS ω₀ ε δ (u t) (v t)) t

/-- Definitional equality for `IsHybridRvdPSol`. -/
theorem isHybridRvdPSol_def (ω₀ ε δ : ℝ) (u : ℝ → ℝ) :
    IsHybridRvdPSol ω₀ ε δ u = (∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (hybridRvdPRHS ω₀ ε δ (u t) (v t)) t) := by
  rfl

/-- Equivalence characterizing `IsHybridRvdPSol`. -/
@[simp, grind =]
theorem isHybridRvdPSol_iff {ω₀ ε δ : ℝ} {u : ℝ → ℝ} :
    IsHybridRvdPSol ω₀ ε δ u ↔ ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
      ∀ t, HasDerivAt v (hybridRvdPRHS ω₀ ε δ (u t) (v t)) t := by
  rfl

/-- The identically zero trajectory is a global solution of the hybrid Rayleigh–van der Pol ODE. -/
theorem isHybridRvdPSol_zero (ω₀ ε δ : ℝ) :
    IsHybridRvdPSol ω₀ ε δ (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun t ↦ hasDerivAt_const t 0,
    fun t ↦ by simpa [hybridRvdPRHS_def] using hasDerivAt_const t (0 : ℝ)⟩

/-- Setting $\delta = 0$ in `hybridRvdPRHS` recovers `vanDerPolRHS`. -/
@[simp, grind =]
theorem hybridRvdPRHS_zero_delta (ω₀ ε u v : ℝ) :
    hybridRvdPRHS ω₀ ε 0 u v = vanDerPolRHS ω₀ ε u v := by
  simp [hybridRvdPRHS_def, vanDerPolRHS_def]

/-- Setting $\delta = 0$ in `unfactoredHybridRvdPRHS` recovers `vanDerPolRHS`. -/
@[simp, grind =]
theorem unfactoredHybridRvdPRHS_zero_delta (ω₀ ε u v : ℝ) :
    unfactoredHybridRvdPRHS ω₀ ε 0 u v = vanDerPolRHS ω₀ ε u v := by
  simp [unfactoredHybridRvdPRHS_def, vanDerPolRHS_def]

/-- Setting $\delta = 0$ in `line181HybridRvdPRHS` recovers `vanDerPolRHS`. -/
@[simp, grind =]
theorem line181HybridRvdPRHS_zero_delta (ω₀ ε u v : ℝ) :
    line181HybridRvdPRHS ω₀ ε 0 u v = vanDerPolRHS ω₀ ε u v := by
  simp [line181HybridRvdPRHS_def, vanDerPolRHS_def]

/-- Substituting $-\varepsilon \delta$ for $\delta$ in `unfactoredHybridRvdPRHS` yields
`hybridRvdPRHS`. -/
theorem unfactoredHybridRvdPRHS_neg_mul (ω₀ ε δ u v : ℝ) :
    unfactoredHybridRvdPRHS ω₀ ε (-ε * δ) u v = hybridRvdPRHS ω₀ ε δ u v := by
  simp only [unfactoredHybridRvdPRHS_def, hybridRvdPRHS_def]
  ring

/-- Substituting $\varepsilon \delta$ for $\delta$ in `line181HybridRvdPRHS` yields
`hybridRvdPRHS`. -/
theorem line181HybridRvdPRHS_mul (ω₀ ε δ u v : ℝ) :
    line181HybridRvdPRHS ω₀ ε (ε * δ) u v = hybridRvdPRHS ω₀ ε δ u v := by
  simp only [line181HybridRvdPRHS_def, hybridRvdPRHS_def]
  ring

/-- Setting $\varepsilon = 0$ in `hybridRvdPRHS` reduces the right-hand side to the linear
harmonic restoring force $-\omega_0^2 u$. -/
@[simp, grind =]
theorem hybridRvdPRHS_zero_damping (ω₀ δ u v : ℝ) :
    hybridRvdPRHS ω₀ 0 δ u v = -ω₀ ^ 2 * u := by
  simp [hybridRvdPRHS_def]

/-- At $\delta = 0$, solutions of the hybrid Rayleigh–van der Pol ODE coincide with solutions of the
classical van der Pol ODE. -/
theorem isHybridRvdPSol_zero_delta_iff {ω₀ ε : ℝ} {u : ℝ → ℝ} :
    IsHybridRvdPSol ω₀ ε 0 u ↔ IsVanDerPolSol ω₀ ε u := by
  simp

/-! ### 2. Rotating-frame ansatz and Stuart–Landau envelope equation -/

/-- Real rotating-frame wave representation
$u(t) = \sqrt{2}\,\mathrm{Re}(\alpha(t) e^{i \omega_0 t} + \overline{\alpha(t)} e^{-i \omega_0 t})$
associated to angular frequency $\omega_0$ and slowly varying complex envelope $\alpha$. -/
noncomputable def rotatingFrameWave (ω₀ : ℝ) (α : ℝ → ℂ) (t : ℝ) : ℝ :=
  Real.sqrt 2 *
    (α t * Complex.exp (Complex.I * (ω₀ * t)) +
      starRingEnd ℂ (α t) * Complex.exp (-Complex.I * (ω₀ * t))).re

/-- Definitional unfolding of `rotatingFrameWave`. -/
theorem rotatingFrameWave_def (ω₀ : ℝ) (α : ℝ → ℂ) (t : ℝ) :
    rotatingFrameWave ω₀ α t =
      Real.sqrt 2 *
        (α t * Complex.exp (Complex.I * (ω₀ * t)) +
          starRingEnd ℂ (α t) * Complex.exp (-Complex.I * (ω₀ * t))).re := by
  rfl

/-- Complex phase-space amplitude $\alpha = \sqrt{2}(u + i v)$ associated to position $u$ and
conjugate velocity $v$. -/
noncomputable def complexAmplitude (u v : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ))

/-- Definitional unfolding of `complexAmplitude`. -/
theorem complexAmplitude_def (u v : ℝ) :
    complexAmplitude u v = (Real.sqrt 2 : ℂ) * ((u : ℂ) + Complex.I * (v : ℂ)) := by
  rfl

/-- Real part of `complexAmplitude`. -/
@[simp, grind =]
theorem complexAmplitude_re (u v : ℝ) :
    (complexAmplitude u v).re = Real.sqrt 2 * u := by
  simp [complexAmplitude_def]

/-- Imaginary part of `complexAmplitude`. -/
@[simp, grind =]
theorem complexAmplitude_im (u v : ℝ) :
    (complexAmplitude u v).im = Real.sqrt 2 * v := by
  simp [complexAmplitude_def]

/-- Right-hand side $\frac{\varepsilon}{2}(1 - \|z\|^2) z$ of the Stuart–Landau complex envelope
equation. -/
noncomputable def stuartLandauRHS (ε : ℝ) (z : ℂ) : ℂ :=
  ((ε / 2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * z

/-- Definitional unfolding of `stuartLandauRHS`. -/
theorem stuartLandauRHS_def (ε : ℝ) (z : ℂ) :
    stuartLandauRHS ε z = ((ε / 2 * (1 - ‖z‖ ^ 2) : ℝ) : ℂ) * z := by
  rfl

/-- `stuartLandauRHS` vanishes at $z = 0$. -/
@[simp, grind =]
theorem stuartLandauRHS_zero_right (ε : ℝ) :
    stuartLandauRHS ε 0 = 0 := by
  simp [stuartLandauRHS_def]

/-- `stuartLandauRHS` vanishes when $\varepsilon = 0$. -/
@[simp, grind =]
theorem stuartLandauRHS_zero_left (z : ℂ) :
    stuartLandauRHS 0 z = 0 := by
  simp [stuartLandauRHS_def]

/-- Global solution predicate on $\mathbb{R}$ for the Stuart–Landau envelope ODE
$\dot{\alpha}(t) = \frac{\varepsilon}{2}(1 - \|\alpha(t)\|^2) \alpha(t)$. -/
def IsStuartLandauSol (ε : ℝ) (α : ℝ → ℂ) : Prop :=
  ∀ t, HasDerivAt α (stuartLandauRHS ε (α t)) t

/-- Definitional equality for `IsStuartLandauSol`. -/
theorem isStuartLandauSol_def (ε : ℝ) (α : ℝ → ℂ) :
    IsStuartLandauSol ε α = ∀ t, HasDerivAt α (stuartLandauRHS ε (α t)) t := by
  rfl

/-- Equivalence characterizing `IsStuartLandauSol`. -/
@[simp, grind =]
theorem isStuartLandauSol_iff {ε : ℝ} {α : ℝ → ℂ} :
    IsStuartLandauSol ε α ↔ ∀ t, HasDerivAt α (stuartLandauRHS ε (α t)) t := by
  rfl

/-! ### 3. Discrete 1D and 3D Hookean lattice couplings on canonical discrete Laplacians -/

/-- Nearest-neighbor 1D Hookean lattice acceleration right-hand side
$f(u_i, v_i) + \mu (u_{i+1} + u_{i-1})$. -/
def discreteCoupling1D (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : ℤ → ℝ) (i : ℤ) : ℝ :=
  f (u i) (v i) + μ * (u (i + 1) + u (i - 1))

/-- Definitional unfolding of `discreteCoupling1D`. -/
theorem discreteCoupling1D_def (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    discreteCoupling1D f μ u v i = f (u i) (v i) + μ * (u (i + 1) + u (i - 1)) := by
  rfl

/-- Adding and subtracting $2 \mu u_i$ rewrites `discreteCoupling1D` as the local reaction
term plus $2 \mu u_i$ plus $\mu$ times `Lattice.discreteLaplacian`. -/
theorem discreteCoupling1D_eq_add_discreteLaplacian
    (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : ℤ → ℝ) (i : ℤ) :
    discreteCoupling1D f μ u v i =
      f (u i) (v i) + 2 * μ * u i + μ * Lattice.discreteLaplacian u i := by
  simp only [discreteCoupling1D_def, Lattice.discreteLaplacian_def, zsmul_eq_mul, Int.cast_ofNat]
  ring

/-- Nearest-neighbor 3D Hookean lattice acceleration right-hand side
$f(u_p, v_p) + \sum_{a=0}^{2} \mu (u(p + e_a) + u(p - e_a))$ on $\mathbb{Z}^3$. -/
def discreteCoupling3D (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : (Fin 3 → ℤ) → ℝ) (p : Fin 3 → ℤ) : ℝ :=
  f (u p) (v p) +
    ∑ axis : Fin 3, μ * (u (p + Pi.single axis (1 : ℤ)) + u (p - Pi.single axis (1 : ℤ)))

/-- Definitional unfolding of `discreteCoupling3D`. -/
theorem discreteCoupling3D_def (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : (Fin 3 → ℤ) → ℝ)
    (p : Fin 3 → ℤ) :
    discreteCoupling3D f μ u v p =
      f (u p) (v p) +
        ∑ axis : Fin 3,
          μ * (u (p + Pi.single axis (1 : ℤ)) + u (p - Pi.single axis (1 : ℤ))) := by
  rfl

/-- Adding and subtracting $2 \mu u_p$ along each coordinate axis rewrites `discreteCoupling3D`
as $f(u_p, v_p) + 6 \mu u_p + \mu\,\mathrm{DiscreteBox.discreteLaplacian}\,u(p)$. -/
theorem discreteCoupling3D_eq_add_discreteLaplacian
    (f : ℝ → ℝ → ℝ) (μ : ℝ) (u v : (Fin 3 → ℤ) → ℝ) (p : Fin 3 → ℤ) :
    discreteCoupling3D f μ u v p =
      f (u p) (v p) + 6 * μ * u p + μ * DiscreteBox.discreteLaplacian u p := by
  simp only [discreteCoupling3D_def, DiscreteBox.discreteLaplacian_def, Fin.sum_univ_three]
  norm_num
  ring

/-! ### 4. Continuum 1D and 3D PDEs, spatially homogeneous ODE, and coupled network ODEs -/

/-- Classical global solution predicate on $\mathbb{R} \times \mathbb{R}$ for the 1D continuum
hybrid Rayleigh–van der Pol PDE
$u_{tt} = -\omega_0^2 u + \varepsilon (1 - u^2 - \delta u_t^2) u_t + 2 \mu u + \mu u_{xx}$. -/
def IsHybridRvdPPDE1D (ω₀ ε δ μ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
    (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
    (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
    (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
    (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
    ∀ x t, u_tt x t =
      hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t

/-- Definitional equality for `IsHybridRvdPPDE1D`. -/
theorem isHybridRvdPPDE1D_def (ω₀ ε δ μ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsHybridRvdPPDE1D ω₀ ε δ μ u =
      (∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
        (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
        (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
        (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
        (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
        ∀ x t, u_tt x t =
          hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t) := by
  rfl

/-- Equivalence characterizing `IsHybridRvdPPDE1D`. -/
@[simp, grind =]
theorem isHybridRvdPPDE1D_iff {ω₀ ε δ μ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsHybridRvdPPDE1D ω₀ ε δ μ u ↔
      ∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
        (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
        (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
        (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
        (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
        ∀ x t, u_tt x t =
          hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t := by
  rfl

/-- The identically zero field solves the 1D hybrid Rayleigh–van der Pol PDE. -/
theorem isHybridRvdPPDE1D_zero (ω₀ ε δ μ : ℝ) :
    IsHybridRvdPPDE1D ω₀ ε δ μ (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ t ↦ hasDerivAt_const t 0,
    fun _ t ↦ hasDerivAt_const t 0,
    fun x _ ↦ hasDerivAt_const x 0,
    fun x _ ↦ hasDerivAt_const x 0,
    fun _ _ ↦ by simp [hybridRvdPRHS_def]⟩

/-- Amplitude-parametrized hybrid Rayleigh–van der Pol reaction term
$-\omega_0^2 u + \varepsilon (A - u^2 - v^2 / \omega_0^2) v$. -/
noncomputable def amplitudeRvdPRHS (ω₀ ε A u v : ℝ) : ℝ :=
  -ω₀ ^ 2 * u + ε * (A - u ^ 2 - v ^ 2 / ω₀ ^ 2) * v

/-- Definitional unfolding of `amplitudeRvdPRHS`. -/
theorem amplitudeRvdPRHS_def (ω₀ ε A u v : ℝ) :
    amplitudeRvdPRHS ω₀ ε A u v = -ω₀ ^ 2 * u + ε * (A - u ^ 2 - v ^ 2 / ω₀ ^ 2) * v := by
  rfl

/-- At unit amplitude parameter $A = 1$, `amplitudeRvdPRHS` coincides with
`hybridRvdPRHS` at $\delta = 1 / \omega_0^2$. -/
@[simp, grind =]
theorem amplitudeRvdPRHS_one (ω₀ ε u v : ℝ) :
    amplitudeRvdPRHS ω₀ ε 1 u v = hybridRvdPRHS ω₀ ε (1 / ω₀ ^ 2) u v := by
  simp only [amplitudeRvdPRHS_def, hybridRvdPRHS_def]
  ring

/-- Classical global solution predicate on $\mathbb{R} \times \mathbb{R}$ for the amplitude-
parametrized 1D hybrid Rayleigh–van der Pol PDE
$u_{tt} = -\omega_0^2 u + \varepsilon (A - u^2 - u_t^2 / \omega_0^2) u_t + 2 \mu u + \mu u_{xx}$. -/
def IsAmplitudeRvdPPDE1D (ω₀ ε A μ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
    (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
    (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
    (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
    (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
    ∀ x t, u_tt x t =
      amplitudeRvdPRHS ω₀ ε A (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t

/-- Definitional equality for `IsAmplitudeRvdPPDE1D`. -/
theorem isAmplitudeRvdPPDE1D_def (ω₀ ε A μ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsAmplitudeRvdPPDE1D ω₀ ε A μ u =
      (∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
        (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
        (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
        (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
        (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
        ∀ x t, u_tt x t =
          amplitudeRvdPRHS ω₀ ε A (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t) := by
  rfl

/-- Equivalence characterizing `IsAmplitudeRvdPPDE1D`. -/
theorem isAmplitudeRvdPPDE1D_iff {ω₀ ε A μ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsAmplitudeRvdPPDE1D ω₀ ε A μ u ↔
      ∃ u_t u_tt u_x u_xx : ℝ → ℝ → ℝ,
        (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
        (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
        (∀ x t, HasDerivAt (fun y ↦ u y t) (u_x x t) x) ∧
        (∀ x t, HasDerivAt (fun y ↦ u_x y t) (u_xx x t) x) ∧
        ∀ x t, u_tt x t =
          amplitudeRvdPRHS ω₀ ε A (u x t) (u_t x t) + 2 * μ * u x t + μ * u_xx x t := by
  rfl

/-- At $A = 1$, `IsAmplitudeRvdPPDE1D` is equivalent to `IsHybridRvdPPDE1D` with
$\delta = 1 / \omega_0^2$. -/
@[simp, grind =]
theorem isAmplitudeRvdPPDE1D_one_iff {ω₀ ε μ : ℝ} {u : ℝ → ℝ → ℝ} :
    IsAmplitudeRvdPPDE1D ω₀ ε 1 μ u ↔ IsHybridRvdPPDE1D ω₀ ε (1 / ω₀ ^ 2) μ u := by
  simp [isAmplitudeRvdPPDE1D_iff]

/-- Classical global solution predicate on $\mathbb{R}^3 \times \mathbb{R}$ (modeled on
`EuclideanSpace ℝ (Fin 3)`) for the 3D continuum hybrid Rayleigh–van der Pol PDE
$u_{tt} = -\omega_0^2 u + \varepsilon (1 - u^2 - \delta u_t^2) u_t + 6 \mu u + \mu \Delta u$. -/
def IsHybridRvdPPDE3D (ω₀ ε δ μ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  (∀ t, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
    ∃ u_t u_tt : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
      (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
      ∀ x t, u_tt x t =
        hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) +
          6 * μ * u x t + μ * Laplacian.laplacian (fun y ↦ u y t) x

/-- Definitional equality for `IsHybridRvdPPDE3D`. -/
theorem isHybridRvdPPDE3D_def (ω₀ ε δ μ : ℝ) (u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsHybridRvdPPDE3D ω₀ ε δ μ u =
      ((∀ t, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
        ∃ u_t u_tt : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
          (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
          (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
          ∀ x t, u_tt x t =
            hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) +
              6 * μ * u x t + μ * Laplacian.laplacian (fun y ↦ u y t) x) := by
  rfl

/-- Equivalence characterizing `IsHybridRvdPPDE3D`. -/
@[simp, grind =]
theorem isHybridRvdPPDE3D_iff {ω₀ ε δ μ : ℝ} {u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} :
    IsHybridRvdPPDE3D ω₀ ε δ μ u ↔
      (∀ t, ContDiff ℝ 2 (fun x ↦ u x t)) ∧
        ∃ u_t u_tt : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
          (∀ x t, HasDerivAt (u x) (u_t x t) t) ∧
          (∀ x t, HasDerivAt (u_t x) (u_tt x t) t) ∧
          ∀ x t, u_tt x t =
            hybridRvdPRHS ω₀ ε δ (u x t) (u_t x t) +
              6 * μ * u x t + μ * Laplacian.laplacian (fun y ↦ u y t) x := by
  rfl

/-- The identically zero field on `EuclideanSpace ℝ (Fin 3)` solves the 3D hybrid Rayleigh–van der
Pol PDE. -/
theorem isHybridRvdPPDE3D_zero (ω₀ ε δ μ : ℝ) :
    IsHybridRvdPPDE3D ω₀ ε δ μ (fun _ _ ↦ 0) :=
  ⟨fun _ ↦ contDiff_const, fun _ _ ↦ 0, fun _ _ ↦ 0,
    fun _ t ↦ hasDerivAt_const t 0,
    fun _ t ↦ hasDerivAt_const t 0,
    fun _ _ ↦ by simp [hybridRvdPRHS_def]⟩

/-- Classical global solution predicate on $\mathbb{R}$ for the spatially homogeneous hybrid
Rayleigh–van der Pol ODE
$\ddot{u} = -(\omega_0^2 - 2 \mu) u + \varepsilon (1 - u^2 - \delta \dot{u}^2) \dot{u}$. -/
def IsHomogeneousRvdPSol (ω₀ ε δ μ : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
    ∀ t, HasDerivAt v
      (-(ω₀ ^ 2 - 2 * μ) * u t + ε * (1 - (u t) ^ 2 - δ * (v t) ^ 2) * v t) t

/-- Definitional equality for `IsHomogeneousRvdPSol`. -/
theorem isHomogeneousRvdPSol_def (ω₀ ε δ μ : ℝ) (u : ℝ → ℝ) :
    IsHomogeneousRvdPSol ω₀ ε δ μ u =
      (∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
        ∀ t, HasDerivAt v
          (-(ω₀ ^ 2 - 2 * μ) * u t + ε * (1 - (u t) ^ 2 - δ * (v t) ^ 2) * v t) t) := by
  rfl

/-- Equivalence characterizing `IsHomogeneousRvdPSol`. -/
@[simp, grind =]
theorem isHomogeneousRvdPSol_iff {ω₀ ε δ μ : ℝ} {u : ℝ → ℝ} :
    IsHomogeneousRvdPSol ω₀ ε δ μ u ↔
      ∃ v : ℝ → ℝ, (∀ t, HasDerivAt u (v t) t) ∧
        ∀ t, HasDerivAt v
          (-(ω₀ ^ 2 - 2 * μ) * u t + ε * (1 - (u t) ^ 2 - δ * (v t) ^ 2) * v t) t := by
  rfl

/-- The identically zero trajectory solves the spatially homogeneous ODE. -/
theorem isHomogeneousRvdPSol_zero (ω₀ ε δ μ : ℝ) :
    IsHomogeneousRvdPSol ω₀ ε δ μ (fun _ ↦ 0) :=
  ⟨fun _ ↦ 0, fun t ↦ hasDerivAt_const t 0, fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- Row sum $A_i = \sum_{j=0}^{N-1} a_{ij}$ of a coupling matrix $a \in \mathbb{R}^{N \times N}$ at
node $i$. -/
def rowDegree {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, a i j

/-- Definitional unfolding of `rowDegree`. -/
theorem rowDegree_def {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    rowDegree a i = ∑ j : Fin N, a i j := by
  rfl

/-- The row sum of the zero coupling matrix vanishes at every node. -/
@[simp, grind =]
theorem rowDegree_zero {N : ℕ} (i : Fin N) :
    rowDegree (0 : Matrix (Fin N) (Fin N) ℝ) i = 0 := by
  simp [rowDegree_def]

/-- Classical global solution predicate for the linearized network of $N$ coupled harmonic
oscillators $\ddot{u}_i(t) = -\omega^2 u_i(t) + \mu \sum_{j=0}^{N-1} a_{ij} u_j(t)$. -/
def IsLinearCoupledOscillatorSol {N : ℕ} (ω μ : ℝ) (a : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → Fin N → ℝ) : Prop :=
  ∃ v : ℝ → Fin N → ℝ,
    (∀ i t, HasDerivAt (fun s ↦ u s i) (v t i) t) ∧
    ∀ i t, HasDerivAt (fun s ↦ v s i)
      (-ω ^ 2 * u t i + μ * ∑ j : Fin N, a i j * u t j) t

/-- Definitional equality for `IsLinearCoupledOscillatorSol`. -/
theorem isLinearCoupledOscillatorSol_def {N : ℕ} (ω μ : ℝ) (a : Matrix (Fin N) (Fin N) ℝ)
    (u : ℝ → Fin N → ℝ) :
    IsLinearCoupledOscillatorSol ω μ a u =
      (∃ v : ℝ → Fin N → ℝ,
        (∀ i t, HasDerivAt (fun s ↦ u s i) (v t i) t) ∧
        ∀ i t, HasDerivAt (fun s ↦ v s i)
          (-ω ^ 2 * u t i + μ * ∑ j : Fin N, a i j * u t j) t) := by
  rfl

/-- Equivalence characterizing `IsLinearCoupledOscillatorSol`. -/
@[simp, grind =]
theorem isLinearCoupledOscillatorSol_iff {N : ℕ} {ω μ : ℝ} {a : Matrix (Fin N) (Fin N) ℝ}
    {u : ℝ → Fin N → ℝ} :
    IsLinearCoupledOscillatorSol ω μ a u ↔
      ∃ v : ℝ → Fin N → ℝ,
        (∀ i t, HasDerivAt (fun s ↦ u s i) (v t i) t) ∧
        ∀ i t, HasDerivAt (fun s ↦ v s i)
          (-ω ^ 2 * u t i + μ * ∑ j : Fin N, a i j * u t j) t := by
  rfl

/-- The identically zero network trajectory solves `IsLinearCoupledOscillatorSol`. -/
theorem isLinearCoupledOscillatorSol_zero {N : ℕ} (ω μ : ℝ) (a : Matrix (Fin N) (Fin N) ℝ) :
    IsLinearCoupledOscillatorSol ω μ a (fun _ _ ↦ 0) :=
  ⟨fun _ _ ↦ 0, fun _ t ↦ hasDerivAt_const t 0,
    fun _ t ↦ by simpa using hasDerivAt_const t (0 : ℝ)⟩

end Papers.arxiv_2208_09119
