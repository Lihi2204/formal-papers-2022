module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A Local Macroscopic
   Conservative (LoMaC) low rank tensor method for the Vlasov dynamics", arXiv:2207.00518,
   https://arxiv.org/abs/2207.00518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Kinetic Vlasov–Poisson Model and Macroscopic Conservation Laws

Formalizes Section 2 of Wei Guo and Jing-Mei Qiu, *"A Local Macroscopic Conservative (LoMaC) low
rank tensor method for the Vlasov dynamics"* (`arXiv:2207.00518v1`):

1. **Continuous Vlasov–Poisson operators**: the $d$-dimensional kinetic Vlasov transport residual
   `vlasovResidual` ($\partial_t f + \mathbf{v} \cdot \nabla_{\mathbf{x}} f +
   \mathbf{E}(\mathbf{x}, t) \cdot \nabla_{\mathbf{v}} f$) and self-consistent electrostatic
   Poisson coupling `IsPoissonElectrostatic` ($\mathbf{E} = -\nabla_{\mathbf{x}} \phi$,
   $-\Delta_{\mathbf{x}} \phi = \rho - \rho_0$, implying Gauss's law
   $\nabla_{\mathbf{x}} \cdot \mathbf{E} = \rho - \rho_0$).
2. **Macroscopic velocity moments**: mass density $\rho$ (`massDensity`), current/momentum density
   $\mathbf{J}$ (`currentDensity`), kinetic energy density $\kappa$ (`kineticEnergyDensity`), total
   energy density $e = \kappa + \frac{1}{2}\lVert\mathbf{E}\rVert^2$ (`totalEnergyDensity`),
   momentum flux tensor $\sigma$ (`momentumFluxTensor`), and kinetic energy flux $\mathbf{Q}$
   (`energyFluxDensity`).
3. **Derivation of macroscopic balance laws**: rigorous $d$-dimensional derivation from the Vlasov
   equation via parametric differentiation under the Lebesgue integral and velocity integration by
   parts:
   - Mass conservation (`mass_conservation_law`):
     $\partial_t \rho + \nabla_{\mathbf{x}} \cdot \mathbf{J} = 0$,
   - Momentum balance (`momentum_balance_law`):
     $\partial_t J_p + \sum_q \partial_{x_q} \sigma_{pq} = \rho E_p$,
   - Kinetic energy balance (`kinetic_energy_balance_law`):
     $\partial_t \kappa + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \langle \mathbf{E}, \mathbf{J}
     \rangle$,
   - Total energy balance (`total_energy_balance_law`):
     $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \langle \mathbf{E}, \partial_t
     \mathbf{E} + \mathbf{J} \rangle$, specializing to $\partial_t e + \nabla_{\mathbf{x}} \cdot
     \mathbf{Q} = 0$ whenever $\langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle = 0$
     (`total_energy_conservation_of_orthogonal_ampere`), including 1D periodic solutions with zero
     spatial-mean current (`total_energy_conservation_1D_of_zero_mean_current`), plus unconditional
     global periodic energy conservation (`global_periodic_energy_conservation_1D`).

The smooth Gaussian counterexample `accelGaussianDist` showing that `\label{eq:ener}` has nonzero
right-hand side $\langle \mathbf{E}, \partial_t \mathbf{E} + \mathbf{J} \rangle \neq 0$ when
$\partial_t \mathbf{E} + \mathbf{J} \neq \mathbf{0}$ (and witnessing joint non-vacuity of
`IsClassicalVlasovMomentPoint` + `IsPoissonElectrostatic`) is proved in `Benchmarks.lean` alongside
the Section 5 analytical Gaussian Vlasov–Poisson solutions.

## Main declarations

* `Papers.arxiv_2207_00518.spatialGrad`, `Papers.arxiv_2207_00518.spatialDiv`,
  `Papers.arxiv_2207_00518.spatialLaplacian`
* `Papers.arxiv_2207_00518.vlasovResidual`, `Papers.arxiv_2207_00518.IsPoissonElectrostatic`
* `Papers.arxiv_2207_00518.massDensity`, `Papers.arxiv_2207_00518.currentDensity`,
  `Papers.arxiv_2207_00518.kineticEnergyDensity`, `Papers.arxiv_2207_00518.totalEnergyDensity`,
  `Papers.arxiv_2207_00518.momentumFluxTensor`, `Papers.arxiv_2207_00518.energyFluxDensity`
* `Papers.arxiv_2207_00518.IsClassicalVlasovMomentPoint`
* `Papers.arxiv_2207_00518.mass_conservation_law`,
  `Papers.arxiv_2207_00518.momentum_balance_law`,
  `Papers.arxiv_2207_00518.kinetic_energy_balance_law`,
  `Papers.arxiv_2207_00518.total_energy_balance_law`,
  `Papers.arxiv_2207_00518.total_energy_conservation_of_orthogonal_ampere`
* `Papers.arxiv_2207_00518.ampere_sum_spatial_deriv_eq_zero_1D`,
  `Papers.arxiv_2207_00518.total_energy_conservation_1D_of_zero_mean_current`,
  `Papers.arxiv_2207_00518.global_periodic_energy_conservation_1D`

## Source correspondence

* `algorithm.tex` (`arXiv:2207.00518v1`, Section 2, lines 2–48):
  `\label{vlasov1}`,
  `\label{eq:ener}`.

## Formalization Notes

* In `algorithm.tex:44`, the local energy equation is printed as
  $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = 0$ (with the general identity
  `%\partial_{t} e +\nabla_{\bx} \cdot \mathbf{Q} =\bE \cdot\left(\bE_t +\bJ\right)` commented out
  on line 43). Taking the $\frac{1}{2}\lvert\mathbf{v}\rvert^2$-moment of `\eqref{vlasov1}` yields
  $\partial_t e + \nabla_{\mathbf{x}} \cdot \mathbf{Q} = \mathbf{E} \cdot (\partial_t \mathbf{E} +
  \mathbf{J})$ (`total_energy_balance_law`), which vanishes pointwise whenever
  $\mathbf{E} \cdot (\partial_t \mathbf{E} + \mathbf{J}) = 0$
  (`total_energy_conservation_of_orthogonal_ampere`) and always integrates to zero over a periodic
  spatial interval (`global_periodic_energy_conservation_1D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_00518

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

local notation "Ed(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Differential operators and continuous Vlasov–Poisson equations -/

section DifferentialOperators

/-- Coordinate gradient $\nabla_{\mathbf{x}} \phi(\mathbf{x}) \in \mathbb{R}^d$ on
`EuclideanSpace ℝ (Fin d)`. -/
def spatialGrad (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) : Ed(d) :=
  WithLp.toLp 2 fun m : Fin d ↦ fderiv ℝ φ x (EuclideanSpace.single m 1)

theorem spatialGrad_def (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) :
    spatialGrad d φ x =
      WithLp.toLp 2 fun m : Fin d ↦ fderiv ℝ φ x (EuclideanSpace.single m 1) := by rfl

@[simp]
theorem spatialGrad_ofLp_apply (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) (m : Fin d) :
    (spatialGrad d φ x).ofLp m = fderiv ℝ φ x (EuclideanSpace.single m 1) := by rfl

/-- Divergence $\nabla_{\mathbf{x}} \cdot \mathbf{F}(\mathbf{x}) = \sum_{m=1}^d \partial_{x_m} F_m$
of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
def spatialDiv (d : ℕ) (F : Ed(d) → Ed(d)) (x : Ed(d)) : ℝ :=
  ∑ m : Fin d, (fderiv ℝ F x (EuclideanSpace.single m 1)).ofLp m

theorem spatialDiv_def (d : ℕ) (F : Ed(d) → Ed(d)) (x : Ed(d)) :
    spatialDiv d F x = ∑ m : Fin d, (fderiv ℝ F x (EuclideanSpace.single m 1)).ofLp m := by rfl

/-- Spatial Laplacian $\Delta_{\mathbf{x}} \phi = \nabla_{\mathbf{x}} \cdot \nabla_{\mathbf{x}}
\phi$ on `EuclideanSpace ℝ (Fin d)`. -/
def spatialLaplacian (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) : ℝ :=
  spatialDiv d (spatialGrad d φ) x

theorem spatialLaplacian_def (d : ℕ) (φ : Ed(d) → ℝ) (x : Ed(d)) :
    spatialLaplacian d φ x = spatialDiv d (spatialGrad d φ) x := by rfl

private theorem euclideanSpace_eq_sum_single {d : ℕ} (w : Ed(d)) :
    w = ∑ m : Fin d, w.ofLp m • EuclideanSpace.single m (1 : ℝ) := by
  ext m
  simp [Pi.single_apply]

/-- The inner product with `spatialGrad d φ x` equals `fderiv ℝ φ x w`. -/
theorem inner_spatialGrad_eq_fderiv {d : ℕ} {φ : Ed(d) → ℝ} {x : Ed(d)} (w : Ed(d)) :
    ⟪w, spatialGrad d φ x⟫ = fderiv ℝ φ x w := by
  conv_rhs => rw [euclideanSpace_eq_sum_single w, map_sum]
  simp [PiLp.inner_apply, spatialGrad_def, mul_comm]

@[simp]
theorem spatialDiv_neg (d : ℕ) (F : Ed(d) → Ed(d)) (x : Ed(d)) :
    spatialDiv d (fun y ↦ -F y) x = -spatialDiv d F x := by
  simp [spatialDiv_def, Finset.sum_neg_distrib]

/-- Pointwise kinetic Vlasov transport residual
$\partial_t f + \mathbf{v} \cdot \nabla_{\mathbf{x}} f + \mathbf{E}(\mathbf{x}, t) \cdot
\nabla_{\mathbf{v}} f$ corresponding to `\label{vlasov1}`. -/
def vlasovResidual (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x v : Ed(d)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ f x v s) t + fderiv ℝ (fun y ↦ f y v t) x v +
    fderiv ℝ (fun u ↦ f x u t) v (E x t)

theorem vlasovResidual_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x v : Ed(d)) (t : ℝ) :
    vlasovResidual d f E x v t =
      deriv (fun s ↦ f x v s) t + fderiv ℝ (fun y ↦ f y v t) x v +
        fderiv ℝ (fun u ↦ f x u t) v (E x t) := by rfl

/-- Equivalent gradient-inner-product form of `vlasovResidual`. -/
theorem vlasovResidual_eq_inner_spatialGrad (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x v : Ed(d)) (t : ℝ) :
    vlasovResidual d f E x v t =
      deriv (fun s ↦ f x v s) t + ⟪v, spatialGrad d (fun y ↦ f y v t) x⟫ +
        ⟪E x t, spatialGrad d (fun u ↦ f x u t) v⟫ := by
  rw [vlasovResidual_def, inner_spatialGrad_eq_fderiv, inner_spatialGrad_eq_fderiv]

/-- Self-consistent electrostatic Poisson coupling `\label{poisson}`:
$\mathbf{E}(\mathbf{x}, t) = -\nabla_{\mathbf{x}} \phi(\mathbf{x}, t)$ and
$-\Delta_{\mathbf{x}} \phi(\mathbf{x}, t) = \rho(\mathbf{x}, t) - \rho_0$. -/
def IsPoissonElectrostatic (d : ℕ) (ρ₀ : ℝ) (ρ : Ed(d) → ℝ → ℝ)
    (φ : Ed(d) → ℝ → ℝ) (E : Ed(d) → ℝ → Ed(d)) : Prop :=
  (∀ x t, E x t = -spatialGrad d (fun y ↦ φ y t) x) ∧
    (∀ x t, -spatialLaplacian d (fun y ↦ φ y t) x = ρ x t - ρ₀)

@[simp]
theorem isPoissonElectrostatic_iff {d : ℕ} {ρ₀ : ℝ} {ρ : Ed(d) → ℝ → ℝ}
    {φ : Ed(d) → ℝ → ℝ} {E : Ed(d) → ℝ → Ed(d)} :
    IsPoissonElectrostatic d ρ₀ ρ φ E ↔
      (∀ x t, E x t = -spatialGrad d (fun y ↦ φ y t) x) ∧
        (∀ x t, -spatialLaplacian d (fun y ↦ φ y t) x = ρ x t - ρ₀) := Iff.rfl

/-- Gauss's law $\nabla_{\mathbf{x}} \cdot \mathbf{E}(\mathbf{x}, t) = \rho(\mathbf{x}, t) -
\rho_0$ follows immediately from `IsPoissonElectrostatic`. -/
theorem IsPoissonElectrostatic.spatialDiv_eq {d : ℕ} {ρ₀ : ℝ} {ρ : Ed(d) → ℝ → ℝ}
    {φ : Ed(d) → ℝ → ℝ} {E : Ed(d) → ℝ → Ed(d)}
    (hP : IsPoissonElectrostatic d ρ₀ ρ φ E) (x : Ed(d)) (t : ℝ) :
    spatialDiv d (fun y ↦ E y t) x = ρ x t - ρ₀ := by
  have hE : (fun y ↦ E y t) = fun y ↦ -spatialGrad d (fun z ↦ φ z t) y :=
    funext fun y ↦ hP.1 y t
  rw [hE, spatialDiv_neg, ← spatialLaplacian_def, hP.2 x t]

end DifferentialOperators

/-! ### 2. Macroscopic velocity moments -/

section MacroscopicMoments

/-- Macroscopic mass (charge) density $\rho(\mathbf{x}, t) = \int_{\mathbb{R}^d}
f(\mathbf{x}, \mathbf{v}, t)\,d\mathbf{v}$. -/
def massDensity (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) : ℝ :=
  ∫ v : Ed(d), f x v t

theorem massDensity_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) :
    massDensity d f = fun x t ↦ ∫ v : Ed(d), f x v t := by rfl

@[simp]
theorem massDensity_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) :
    massDensity d f x t = ∫ v : Ed(d), f x v t := by rfl

/-- Macroscopic current (momentum) density $\mathbf{J}(\mathbf{x}, t) = \int_{\mathbb{R}^d}
f(\mathbf{x}, \mathbf{v}, t)\mathbf{v}\,d\mathbf{v}$. -/
def currentDensity (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) : Ed(d) :=
  ∫ v : Ed(d), f x v t • v

theorem currentDensity_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) :
    currentDensity d f = fun x t ↦ ∫ v : Ed(d), f x v t • v := by rfl

@[simp]
theorem currentDensity_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) :
    currentDensity d f x t = ∫ v : Ed(d), f x v t • v := by rfl

/-- Coordinate evaluation of `currentDensity`: $J_p(\mathbf{x}, t) = \int_{\mathbb{R}^d} v_p
f(\mathbf{x}, \mathbf{v}, t)\,d\mathbf{v}$. -/
theorem currentDensity_ofLp {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ} {x : Ed(d)} {t : ℝ}
    (hint : Integrable (fun v : Ed(d) ↦ f x v t • v) volume) (p : Fin d) :
    (currentDensity d f x t).ofLp p = ∫ v : Ed(d), v.ofLp p * f x v t := by
  let proj : Ed(d) →L[ℝ] ℝ := EuclideanSpace.proj p
  have h := proj.integral_comp_comm hint
  simpa [proj, currentDensity_apply, mul_comm] using h.symm

/-- Macroscopic kinetic energy density $\kappa(\mathbf{x}, t) = \frac{1}{2}\int_{\mathbb{R}^d}
\lVert\mathbf{v}\rVert^2 f(\mathbf{x}, \mathbf{v}, t)\,d\mathbf{v}$. -/
def kineticEnergyDensity (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f x v t

theorem kineticEnergyDensity_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) :
    kineticEnergyDensity d f = fun x t ↦ (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f x v t := by rfl

@[simp]
theorem kineticEnergyDensity_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) :
    kineticEnergyDensity d f x t = (1 / 2 : ℝ) * ∫ v : Ed(d), ‖v‖ ^ 2 * f x v t := by rfl

/-- Macroscopic total energy density $e(\mathbf{x}, t) = \kappa(\mathbf{x}, t) +
\frac{1}{2}\lVert\mathbf{E}(\mathbf{x}, t)\rVert^2$. -/
def totalEnergyDensity (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x : Ed(d)) (t : ℝ) : ℝ :=
  kineticEnergyDensity d f x t + (1 / 2 : ℝ) * ‖E x t‖ ^ 2

theorem totalEnergyDensity_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (E : Ed(d) → ℝ → Ed(d)) :
    totalEnergyDensity d f E =
      fun x t ↦ kineticEnergyDensity d f x t + (1 / 2 : ℝ) * ‖E x t‖ ^ 2 := by rfl

@[simp]
theorem totalEnergyDensity_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x : Ed(d)) (t : ℝ) :
    totalEnergyDensity d f E x t =
      kineticEnergyDensity d f x t + (1 / 2 : ℝ) * ‖E x t‖ ^ 2 := by rfl

/-- Macroscopic momentum flux tensor $\sigma_{pq}(\mathbf{x}, t) = \int_{\mathbb{R}^d} v_p v_q
f(\mathbf{x}, \mathbf{v}, t)\,d\mathbf{v}$. -/
def momentumFluxTensor (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (x : Ed(d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun p q ↦ ∫ v : Ed(d), v.ofLp p * v.ofLp q * f x v t

theorem momentumFluxTensor_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) :
    momentumFluxTensor d f x t =
      Matrix.of fun p q ↦ ∫ v : Ed(d), v.ofLp p * v.ofLp q * f x v t := by rfl

@[simp]
theorem momentumFluxTensor_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (x : Ed(d)) (t : ℝ) (p q : Fin d) :
    momentumFluxTensor d f x t p q = ∫ v : Ed(d), v.ofLp p * v.ofLp q * f x v t := by rfl

/-- Macroscopic kinetic energy flux $\mathbf{Q}(\mathbf{x}, t) = \frac{1}{2}\int_{\mathbb{R}^d}
\lVert\mathbf{v}\rVert^2 f(\mathbf{x}, \mathbf{v}, t)\mathbf{v}\,d\mathbf{v}$. -/
def energyFluxDensity (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) : Ed(d) :=
  (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f x v t) • v

theorem energyFluxDensity_def (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) :
    energyFluxDensity d f = fun x t ↦ (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f x v t) • v := by rfl

@[simp]
theorem energyFluxDensity_apply (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ) (x : Ed(d)) (t : ℝ) :
    energyFluxDensity d f x t = (1 / 2 : ℝ) • ∫ v : Ed(d), (‖v‖ ^ 2 * f x v t) • v := by rfl

/-- Coordinate evaluation of `energyFluxDensity`. -/
theorem energyFluxDensity_ofLp {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ} {x : Ed(d)} {t : ℝ}
    (hint : Integrable (fun v : Ed(d) ↦ (‖v‖ ^ 2 * f x v t) • v) volume) (p : Fin d) :
    (energyFluxDensity d f x t).ofLp p =
      (1 / 2 : ℝ) * ∫ v : Ed(d), v.ofLp p * ‖v‖ ^ 2 * f x v t := by
  let proj : Ed(d) →L[ℝ] ℝ := EuclideanSpace.proj p
  have h := proj.integral_comp_comm hint
  simp only [energyFluxDensity_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  simpa [proj, mul_comm, mul_left_comm, mul_assoc] using h.symm

end MacroscopicMoments

/-! ### 3. Coordinate integration by parts on velocity space and moment derivations -/

section MomentConservationLaws

private theorem integrable_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {g : ι → α → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, g i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    exact (hg j (Finset.mem_insert_self j t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_sum_finset {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {g : ι → α → E}
    (hg : ∀ i ∈ s, Integrable (g i) μ) :
    (∫ a, (∑ i ∈ s, g i a) ∂μ) = ∑ i ∈ s, ∫ a, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hjt ih =>
    simp_rw [Finset.sum_insert hjt]
    have hj : Integrable (g j) μ := hg j (Finset.mem_insert_self j t)
    have ht : Integrable (fun a ↦ ∑ i ∈ t, g i a) μ :=
      integrable_sum_finset t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    rw [integral_add hj ht, ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem toLp_insertNth_eq_add_smul {n : ℕ} (m : Fin (n + 1)) (s : ℝ)
    (w : Fin n → ℝ) :
    (WithLp.toLp 2 (m.insertNth s w) : Ed(n + 1)) =
      WithLp.toLp 2 (m.insertNth 0 w) + s • EuclideanSpace.single m (1 : ℝ) := by
  ext i
  rcases eq_or_ne i m with rfl | him
  · simp
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq him
    simp [Fin.insertNth_apply_succAbove, (Fin.succAbove_ne m j)]

private theorem integral_mul_fderiv_single_eq_neg {d : ℕ} (m : Fin d)
    {u w : Ed(d) → ℝ} (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (huw' : Integrable (fun v : Ed(d) ↦ u v * fderiv ℝ w v (EuclideanSpace.single m 1)) volume)
    (hu'w : Integrable (fun v : Ed(d) ↦ fderiv ℝ u v (EuclideanSpace.single m 1) * w v) volume)
    (huw : Integrable (fun v : Ed(d) ↦ u v * w v) volume) :
    (∫ v : Ed(d), u v * fderiv ℝ w v (EuclideanSpace.single m 1)) =
      -∫ v : Ed(d), fderiv ℝ u v (EuclideanSpace.single m 1) * w v := by
  cases d with
  | zero => exact m.elim0
  | succ n =>
    let eLp : (Fin (n + 1) → ℝ) ≃ᵐ Ed(n + 1) := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
    let eSplit : (ℝ × (Fin n → ℝ)) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) m).symm
    let e : (ℝ × (Fin n → ℝ)) ≃ᵐ Ed(n + 1) := eSplit.trans eLp
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      ((volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) m).symm).trans
        (PiLp.volume_preserving_toLp (Fin (n + 1)))
    have he_apply : ∀ s (y : Fin n → ℝ),
        e (s, y) = WithLp.toLp 2 (m.insertNth 0 y) + s • EuclideanSpace.single m (1 : ℝ) :=
      fun s y ↦ toLp_insertNth_eq_add_smul m s y
    have hInt1 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        u (e p) * fderiv ℝ w (e p) (EuclideanSpace.single m 1)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr huw'
    have hInt2 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        fderiv ℝ u (e p) (EuclideanSpace.single m 1) * w (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr hu'w
    have hInt3 : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ u (e p) * w (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr huw
    rw [← hmp.integral_comp e.measurableEmbedding, ← hmp.integral_comp e.measurableEmbedding,
      integral_prod_symm _ hInt1, integral_prod_symm _ hInt2, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hInt1.prod_left_ae, hInt2.prod_left_ae, hInt3.prod_left_ae] with y hy1 hy2 hy3
    have hline : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ e (r, y))
        (EuclideanSpace.single m (1 : ℝ)) s := by
      intro s
      simp_rw [he_apply]
      have hsmul : HasDerivAt (fun r : ℝ ↦ r • EuclideanSpace.single m (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single m (1 : ℝ)) s :=
        (hasDerivAt_id s).smul_const (EuclideanSpace.single m (1 : ℝ))
      rw [one_smul] at hsmul
      have hadd := (hasDerivAt_const s (WithLp.toLp 2 (m.insertNth 0 y))).add hsmul
      rw [zero_add] at hadd
      exact hadd
    have hdu : ∀ s : ℝ, HasDerivAt (fun r ↦ u (e (r, y)))
        (fderiv ℝ u (e (s, y)) (EuclideanSpace.single m 1)) s :=
      fun s ↦ (hu (e (s, y))).hasFDerivAt.comp_hasDerivAt s (hline s)
    have hdw : ∀ s : ℝ, HasDerivAt (fun r ↦ w (e (r, y)))
        (fderiv ℝ w (e (s, y)) (EuclideanSpace.single m 1)) s :=
      fun s ↦ (hw (e (s, y))).hasFDerivAt.comp_hasDerivAt s (hline s)
    exact integral_mul_deriv_eq_deriv_mul_of_integrable
      (fun s _ ↦ hdu s) (fun s _ ↦ hdw s) hy1 hy2 hy3

private theorem integral_mul_fderiv_vec_eq_neg {d : ℕ} (E₀ : Ed(d))
    {u w : Ed(d) → ℝ} (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (huw' : ∀ m : Fin d,
      Integrable (fun v : Ed(d) ↦ u v * fderiv ℝ w v (EuclideanSpace.single m 1)) volume)
    (hu'w : ∀ m : Fin d,
      Integrable (fun v : Ed(d) ↦ fderiv ℝ u v (EuclideanSpace.single m 1) * w v) volume)
    (huw : Integrable (fun v : Ed(d) ↦ u v * w v) volume) :
    (∫ v : Ed(d), u v * fderiv ℝ w v E₀) = -∫ v : Ed(d), fderiv ℝ u v E₀ * w v := by
  have hexp_w : ∀ v : Ed(d), u v * fderiv ℝ w v E₀ =
      ∑ m : Fin d, E₀.ofLp m * (u v * fderiv ℝ w v (EuclideanSpace.single m 1)) := by
    intro v
    conv_lhs => rw [euclideanSpace_eq_sum_single E₀, map_sum]
    simp [Finset.mul_sum, mul_left_comm]
  have hexp_u : ∀ v : Ed(d), fderiv ℝ u v E₀ * w v =
      ∑ m : Fin d, E₀.ofLp m * (fderiv ℝ u v (EuclideanSpace.single m 1) * w v) := by
    intro v
    conv_lhs => rw [euclideanSpace_eq_sum_single E₀, map_sum]
    simp [Finset.sum_mul, mul_assoc]
  simp_rw [hexp_w, hexp_u]
  rw [integral_sum_finset _ (fun m _ ↦ (huw' m).const_mul _),
    integral_sum_finset _ (fun m _ ↦ (hu'w m).const_mul _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, integral_const_mul,
    integral_mul_fderiv_single_eq_neg m hu hw (huw' m) (hu'w m) huw, mul_neg]

/-- Local regularity and decay hypotheses at $(\mathbf{x}_0, t_0) \in \mathbb{R}^d \times
\mathbb{R}$ justifying differentiation under the velocity integral and velocity integration by
parts up to third-order polynomial moments ($1, \mathbf{v}, \mathbf{v}\otimes\mathbf{v},
\frac{1}{2}\lVert\mathbf{v}\rVert^2\mathbf{v}$). -/
structure IsClassicalVlasovMomentPoint (d : ℕ) (f : Ed(d) → Ed(d) → ℝ → ℝ)
    (E : Ed(d) → ℝ → Ed(d)) (x₀ : Ed(d)) (t₀ : ℝ) : Prop where
  /-- Pointwise satisfaction of the kinetic Vlasov equation `\label{vlasov1}` at $(x_0, v, t_0)$. -/
  vlasov_eq : ∀ v : Ed(d), vlasovResidual d f E x₀ v t₀ = 0
  /-- Radius $\delta > 0$ of a neighborhood around $(x_0, t_0)$ with dominated derivatives. -/
  radius_pos : ∃ δ > 0, ∃ B : Ed(d) → ℝ,
    (∀ v, 0 ≤ B v) ∧
    Integrable (fun v ↦ (1 + ‖v‖ ^ 3) * B v) volume ∧
    (∀ t ∈ ball t₀ δ, AEStronglyMeasurable (fun v ↦ f x₀ v t) volume) ∧
    (∀ y ∈ ball x₀ δ, AEStronglyMeasurable (fun v ↦ f y v t₀) volume) ∧
    AEStronglyMeasurable (fun v ↦ deriv (fun s ↦ f x₀ v s) t₀) volume ∧
    (∀ m : Fin d,
      AEStronglyMeasurable (fun v ↦ fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1))
        volume) ∧
    (∀ v : Ed(d), ∀ t ∈ ball t₀ δ,
      HasDerivAt (fun s ↦ f x₀ v s) (deriv (fun s ↦ f x₀ v s) t) t ∧
      |deriv (fun s ↦ f x₀ v s) t| ≤ B v) ∧
    (∀ v : Ed(d), ∀ y ∈ ball x₀ δ,
      DifferentiableAt ℝ (fun z ↦ f z v t₀) y ∧
      ‖fderiv ℝ (fun z ↦ f z v t₀) y‖ ≤ B v)
  /-- $C^1$ regularity in velocity $\mathbf{v}$ at $(x_0, t_0)$. -/
  contDiff_vel : ContDiff ℝ 1 (fun v ↦ f x₀ v t₀)
  /-- Polynomial velocity moment integrability up to degree $3$ at $(x_0, t_0)$. -/
  integrable_vel_moments :
    Integrable (fun v ↦ (1 + ‖v‖ ^ 3) * |f x₀ v t₀|) volume
  /-- Velocity-gradient polynomial moment integrability up to degree $2$ at $(x_0, t_0)$. -/
  integrable_vel_grad : ∀ m : Fin d,
    Integrable (fun v ↦ (1 + ‖v‖ ^ 2) *
      |fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)|) volume

private theorem norm_pow_bounds (r : ℝ) (hr : 0 ≤ r) :
    r ≤ 1 + r ^ 3 ∧ r ^ 2 ≤ 1 + r ^ 3 ∧ r ^ 3 ≤ 1 + r ^ 3 ∧ (1 : ℝ) ≤ 1 + r ^ 3 := by
  rcases le_or_gt r 1 with h1 | h1
  · have hc : 0 ≤ r ^ 3 := pow_nonneg hr 3
    have hsq : r ^ 2 ≤ 1 := by nlinarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · have hc : 0 ≤ r ^ 3 := pow_nonneg hr 3
    have hr2 : r ^ 2 ≤ r ^ 3 := by nlinarith
    have hr1 : r ≤ r ^ 2 := by nlinarith
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem abs_coord_le_norm {d : ℕ} (v : Ed(d)) (p : Fin d) : |v.ofLp p| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v p

private theorem integrable_psi_mul_f {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    {ψ : Ed(d) → ℝ} (hψ_meas : Continuous ψ)
    {C : ℝ} (hψ_bound : ∀ v : Ed(d), |ψ v| ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun v ↦ ψ v * f x₀ v t₀) volume := by
  obtain ⟨δ, hδ, _, _, _, hf_t_meas, _, _, _, _, _⟩ := hM.radius_pos
  refine (hM.integrable_vel_moments.const_mul C).mono'
    (hψ_meas.aestronglyMeasurable.mul (hf_t_meas t₀ (mem_ball_self hδ))) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |ψ v| * |f x₀ v t₀| ≤ C * (1 + ‖v‖ ^ 3) * |f x₀ v t₀| :=
        mul_le_mul_of_nonneg_right (hψ_bound v) (abs_nonneg _)
    _ = C * ((1 + ‖v‖ ^ 3) * |f x₀ v t₀|) := by ring

private theorem integrable_psi_mul_fderiv_vel {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    {ψ : Ed(d) → ℝ} (hψ_meas : Continuous ψ)
    {C : ℝ} (hψ_bound : ∀ v : Ed(d), |ψ v| ≤ C * (1 + ‖v‖ ^ 2)) (m : Fin d) :
    Integrable (fun v ↦
      ψ v * fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)) volume := by
  have hdf_cont : Continuous (fun v ↦
      fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m 1)).continuous.comp
      (hM.contDiff_vel.continuous_fderiv one_ne_zero)
  refine ((hM.integrable_vel_grad m).const_mul C).mono'
    (hψ_meas.aestronglyMeasurable.mul hdf_cont.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [Real.norm_eq_abs, abs_mul]
  calc |ψ v| * |fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)|
      ≤ C * (1 + ‖v‖ ^ 2) * |fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)| :=
        mul_le_mul_of_nonneg_right (hψ_bound v) (abs_nonneg _)
    _ = C * ((1 + ‖v‖ ^ 2) *
        |fderiv ℝ (fun u ↦ f x₀ u t₀) v (EuclideanSpace.single m 1)|) := by ring

private theorem hasDerivAt_time_moment {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    {ψ : Ed(d) → ℝ} (hψ_meas : Continuous ψ)
    {C : ℝ} (hC : 0 ≤ C) (hψ_bound : ∀ v : Ed(d), |ψ v| ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun v ↦ ψ v * deriv (fun s ↦ f x₀ v s) t₀) volume ∧
      HasDerivAt (fun t ↦ ∫ v : Ed(d), ψ v * f x₀ v t)
        (∫ v : Ed(d), ψ v * deriv (fun s ↦ f x₀ v s) t₀) t₀ := by
  obtain ⟨δ, hδ, B, _, hB_int, hf_t_meas, _, hft_meas, _, ht_deriv, _⟩ := hM.radius_pos
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := ball t₀ δ) (bound := fun v ↦ C * ((1 + ‖v‖ ^ 3) * B v))
    (F := fun t v ↦ ψ v * f x₀ v t)
    (F' := fun t v ↦ ψ v * deriv (fun s ↦ f x₀ v s) t)
    (ball_mem_nhds t₀ hδ)
    (Filter.eventually_of_mem (ball_mem_nhds t₀ hδ) fun t ht ↦
      hψ_meas.aestronglyMeasurable.mul (hf_t_meas t ht))
    (integrable_psi_mul_f hM hψ_meas hψ_bound)
    (hψ_meas.aestronglyMeasurable.mul hft_meas)
    (Filter.Eventually.of_forall fun v t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have h13 : 0 ≤ C * (1 + ‖v‖ ^ 3) := mul_nonneg hC (by positivity)
      calc |ψ v| * |deriv (fun s ↦ f x₀ v s) t|
          ≤ (C * (1 + ‖v‖ ^ 3)) * B v :=
            mul_le_mul (hψ_bound v) (ht_deriv v t ht).2 (abs_nonneg _) h13
        _ = C * ((1 + ‖v‖ ^ 3) * B v) := by ring)
    (hB_int.const_mul C)
    (Filter.Eventually.of_forall fun v t ht ↦ (ht_deriv v t ht).1.const_mul (ψ v))

private theorem hasFDerivAt_space_moment {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    {ψ : Ed(d) → ℝ} (hψ_meas : Continuous ψ)
    {C : ℝ} (hC : 0 ≤ C) (hψ_bound : ∀ v : Ed(d), |ψ v| ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun v ↦ ψ v • fderiv ℝ (fun y ↦ f y v t₀) x₀) volume ∧
      HasFDerivAt (fun y ↦ ∫ v : Ed(d), ψ v * f y v t₀)
        (∫ v : Ed(d), ψ v • fderiv ℝ (fun y ↦ f y v t₀) x₀) x₀ := by
  obtain ⟨δ, hδ, B, _, hB_int, _, hf_x_meas, _, hfx_meas, _, hx_diff⟩ := hM.radius_pos
  have hF'_meas : AEStronglyMeasurable (fun v ↦ ψ v • fderiv ℝ (fun y ↦ f y v t₀) x₀) volume := by
    have hsum : (fun v ↦ ψ v • fderiv ℝ (fun y ↦ f y v t₀) x₀) =
        fun v ↦ ∑ m : Fin d,
          (ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1)) •
            (EuclideanSpace.proj m : StrongDual ℝ Ed(d)) := by
      ext v w
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      conv_lhs => rw [euclideanSpace_eq_sum_single w, map_sum]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      change _ = _ * w.ofLp m
      ring
    rw [hsum]
    exact Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      (hψ_meas.aestronglyMeasurable.mul (hfx_meas m)).smul_const _
  have h13 : ∀ v : Ed(d), 0 ≤ C * (1 + ‖v‖ ^ 3) := fun v ↦ mul_nonneg hC (by positivity)
  have h_res := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜 := ℝ) (s := ball x₀ δ) (bound := fun v ↦ C * ((1 + ‖v‖ ^ 3) * B v))
    (F := fun y v ↦ ψ v * f y v t₀)
    (F' := fun y v ↦ ψ v • fderiv ℝ (fun z ↦ f z v t₀) y)
    (ball_mem_nhds x₀ hδ)
    (Filter.eventually_of_mem (ball_mem_nhds x₀ hδ) fun y hy ↦
      hψ_meas.aestronglyMeasurable.mul (hf_x_meas y hy))
    (integrable_psi_mul_f hM hψ_meas hψ_bound) hF'_meas
    (Filter.Eventually.of_forall fun v y hy ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      calc |ψ v| * ‖fderiv ℝ (fun z ↦ f z v t₀) y‖
          ≤ (C * (1 + ‖v‖ ^ 3)) * B v :=
            mul_le_mul (hψ_bound v) (hx_diff v y hy).2 (norm_nonneg _) (h13 v)
        _ = C * ((1 + ‖v‖ ^ 3) * B v) := by ring)
    (hB_int.const_mul C)
    (Filter.Eventually.of_forall fun v y hy ↦ by
      simpa [smul_eq_mul] using ((hx_diff v y hy).1.hasFDerivAt.const_mul (ψ v)))
  refine ⟨?_, h_res⟩
  refine (hB_int.const_mul C).mono' hF'_meas ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs]
  calc |ψ v| * ‖fderiv ℝ (fun y ↦ f y v t₀) x₀‖
      ≤ (C * (1 + ‖v‖ ^ 3)) * B v :=
        mul_le_mul (hψ_bound v) (hx_diff v x₀ (mem_ball_self hδ)).2 (norm_nonneg _) (h13 v)
    _ = C * ((1 + ‖v‖ ^ 3) * B v) := by ring

private theorem hasFDerivAt_space_vec_moment {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    {ψ : Ed(d) → ℝ} (hψ_meas : Continuous ψ)
    {C : ℝ} (hC : 0 ≤ C) (hψ_bound : ∀ v : Ed(d), |ψ v| * ‖v‖ ≤ C * (1 + ‖v‖ ^ 3)) :
    Integrable (fun v ↦ ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) volume ∧
      spatialDiv d (fun y ↦ ∫ v : Ed(d), (ψ v * f y v t₀) • v) x₀ =
        ∫ v : Ed(d), ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ v := by
  obtain ⟨δ, hδ, B, _, hB_int, hf_t_meas, hf_x_meas, _, hfx_meas, _, hx_diff⟩ := hM.radius_pos
  have hf0_int : Integrable (fun v : Ed(d) ↦ (ψ v * f x₀ v t₀) • v) volume := by
    refine (hM.integrable_vel_moments.const_mul C).mono'
      ((hψ_meas.aestronglyMeasurable.mul (hf_t_meas t₀ (mem_ball_self hδ))).smul
        measurable_id.aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |ψ v| * |f x₀ v t₀| * ‖v‖ = (|ψ v| * ‖v‖) * |f x₀ v t₀| := by ring
      _ ≤ (C * (1 + ‖v‖ ^ 3)) * |f x₀ v t₀| :=
          mul_le_mul_of_nonneg_right (hψ_bound v) (abs_nonneg _)
      _ = C * ((1 + ‖v‖ ^ 3) * |f x₀ v t₀|) := by ring
  let L : Ed(d) → Ed(d) → Ed(d) →L[ℝ] Ed(d) := fun y v ↦
    ContinuousLinearMap.smulRight (ψ v • fderiv ℝ (fun z ↦ f z v t₀) y) v
  have hL_meas : AEStronglyMeasurable (L x₀) volume := by
    have hsum : L x₀ = fun v ↦ ∑ m : Fin d,
        (ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1)) •
          ContinuousLinearMap.smulRight (EuclideanSpace.proj m : StrongDual ℝ Ed(d)) v := by
      ext v w p
      simp only [L, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsum_ofLp : (∑ m : Fin d,
          (ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1)) •
            (((EuclideanSpace.proj m : StrongDual ℝ Ed(d)) w) • v)).ofLp p =
          ∑ m : Fin d, ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1) *
            w.ofLp m * v.ofLp p := by
        simp [smul_smul, mul_assoc]
      rw [hsum_ofLp]
      conv_lhs => rw [euclideanSpace_eq_sum_single w, map_sum]
      simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      ring
    rw [hsum]
    refine Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦ ?_
    have hop_cont : Continuous (fun v : Ed(d) ↦
        ContinuousLinearMap.smulRight (EuclideanSpace.proj m : StrongDual ℝ Ed(d)) v) :=
      (ContinuousLinearMap.smulRightL ℝ Ed(d) Ed(d)
        (EuclideanSpace.proj m : StrongDual ℝ Ed(d))).continuous
    exact (hψ_meas.aestronglyMeasurable.mul (hfx_meas m)).smul hop_cont.aestronglyMeasurable
  have h13 : ∀ v : Ed(d), 0 ≤ C * (1 + ‖v‖ ^ 3) := fun v ↦ mul_nonneg hC (by positivity)
  have hnorm_bound : ∀ y v, ‖L y v‖ ≤ (|ψ v| * ‖v‖) * ‖fderiv ℝ (fun z ↦ f z v t₀) y‖ := by
    intro y v
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    simp only [L, ContinuousLinearMap.smulRight_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_mul]
    calc |ψ v| * |fderiv ℝ (fun z ↦ f z v t₀) y w| * ‖v‖
        = (|ψ v| * ‖v‖) * ‖fderiv ℝ (fun z ↦ f z v t₀) y w‖ := by
          rw [Real.norm_eq_abs]; ring
      _ ≤ (|ψ v| * ‖v‖) * (‖fderiv ℝ (fun z ↦ f z v t₀) y‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (by positivity)
      _ = (|ψ v| * ‖v‖) * ‖fderiv ℝ (fun z ↦ f z v t₀) y‖ * ‖w‖ := by ring
  have hFDeriv : HasFDerivAt (fun y ↦ ∫ v : Ed(d), (ψ v * f y v t₀) • v)
      (∫ v : Ed(d), L x₀ v) x₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (𝕜 := ℝ) (s := ball x₀ δ) (bound := fun v ↦ C * ((1 + ‖v‖ ^ 3) * B v))
      (F := fun y v ↦ (ψ v * f y v t₀) • v) (F' := L)
      (ball_mem_nhds x₀ hδ)
      (Filter.eventually_of_mem (ball_mem_nhds x₀ hδ) fun y hy ↦
        ((hψ_meas.aestronglyMeasurable.mul (hf_x_meas y hy)).smul
          measurable_id.aestronglyMeasurable))
      hf0_int hL_meas
      (Filter.Eventually.of_forall fun v y hy ↦
        (hnorm_bound y v).trans <|
          (mul_le_mul (hψ_bound v) (hx_diff v y hy).2 (norm_nonneg _) (h13 v)).trans_eq (by ring))
      (hB_int.const_mul C)
      (Filter.Eventually.of_forall fun v y hy ↦ by
        simpa [L, smul_eq_mul] using
          (((hx_diff v y hy).1.hasFDerivAt.const_mul (ψ v)).smul_const v))
  have hL_int : Integrable (L x₀) volume := by
    refine (hB_int.const_mul C).mono' hL_meas ?_
    filter_upwards with v
    exact (hnorm_bound x₀ v).trans <|
      (mul_le_mul (hψ_bound v) (hx_diff v x₀ (mem_ball_self hδ)).2 (norm_nonneg _)
        (h13 v)).trans_eq (by ring)
  have hm_int : ∀ m : Fin d, Integrable (fun v ↦
      (ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1)) • v) volume := by
    intro m
    simpa [L] using hL_int.apply_continuousLinearMap (EuclideanSpace.single m 1)
  have hm_real_int : ∀ m : Fin d, Integrable (fun v ↦
      ψ v * (v.ofLp m * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1))) volume := by
    intro m
    let pm : Ed(d) →L[ℝ] ℝ := EuclideanSpace.proj m
    simpa [pm, mul_assoc, mul_left_comm, mul_comm] using pm.integrable_comp (hm_int m)
  have hsum_eq : (fun v : Ed(d) ↦ ψ v * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) =
      fun v ↦ ∑ m : Fin d,
        ψ v * (v.ofLp m * fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single m 1)) := by
    ext v
    let Lx : Ed(d) →L[ℝ] ℝ := fderiv ℝ (fun y ↦ f y v t₀) x₀
    have hv_apply : Lx v = ∑ m : Fin d, v.ofLp m * Lx (EuclideanSpace.single m 1) := by
      conv_lhs => rw [euclideanSpace_eq_sum_single v, map_sum]
      simp [map_smul, smul_eq_mul]
    change ψ v * Lx v = _
    rw [hv_apply, Finset.mul_sum]
  refine ⟨by rw [hsum_eq]; exact integrable_sum_finset _ fun m _ ↦ hm_real_int m, ?_⟩
  rw [spatialDiv_def, hFDeriv.fderiv, hsum_eq, integral_sum_finset _ fun m _ ↦ hm_real_int m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hL_int]
  let pm : Ed(d) →L[ℝ] ℝ := EuclideanSpace.proj m
  have hpm := pm.integral_comp_comm (hm_int m)
  simpa [L, pm, mul_assoc, mul_left_comm, mul_comm] using hpm.symm

/-- `IsClassicalVlasovMomentPoint` guarantees vector velocity integrability of `f x₀ · t` on a
neighborhood of `t₀`. -/
theorem IsClassicalVlasovMomentPoint.eventually_integrable_vel_vec {d : ℕ}
    {f : Ed(d) → Ed(d) → ℝ → ℝ} {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀) :
    ∀ᶠ t in 𝓝 t₀, Integrable (fun v : Ed(d) ↦ f x₀ v t • v) volume := by
  obtain ⟨δ, hδ, B, hB_nn, hB_int, hf_t_meas, _, _, _, ht_deriv, _⟩ := hM.radius_pos
  filter_upwards [ball_mem_nhds t₀ hδ] with t ht
  have hdiff_bound : ∀ v : Ed(d), |f x₀ v t - f x₀ v t₀| ≤ δ * B v := by
    intro v
    have hlip := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (ht_deriv v s hs).1.hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using (ht_deriv v s hs).2)
      (mem_ball_self hδ) ht
    have hdist : ‖t - t₀‖ ≤ δ := (mem_ball.mp ht).le
    simpa [Real.norm_eq_abs, mul_comm] using
      hlip.trans (mul_le_mul_of_nonneg_left hdist (hB_nn v))
  refine ((hM.integrable_vel_moments).add (hB_int.const_mul δ)).mono'
    ((hf_t_meas t ht).smul measurable_id.aestronglyMeasurable) ?_
  filter_upwards with v
  rw [norm_smul, Real.norm_eq_abs]
  have htri : |f x₀ v t| ≤ |f x₀ v t₀| + δ * B v := by
    have := abs_sub_abs_le_abs_sub (f x₀ v t) (f x₀ v t₀)
    linarith [hdiff_bound v]
  have hv13 : ‖v‖ ≤ 1 + ‖v‖ ^ 3 := (norm_pow_bounds ‖v‖ (norm_nonneg v)).1
  have hnonneg : 0 ≤ |f x₀ v t₀| + δ * B v :=
    add_nonneg (abs_nonneg _) (mul_nonneg hδ.le (hB_nn v))
  calc |f x₀ v t| * ‖v‖ ≤ (|f x₀ v t₀| + δ * B v) * (1 + ‖v‖ ^ 3) :=
        mul_le_mul htri hv13 (norm_nonneg v) hnonneg
    _ = (1 + ‖v‖ ^ 3) * |f x₀ v t₀| + δ * ((1 + ‖v‖ ^ 3) * B v) := by ring

/-- **Continuous Mass Conservation Law**:
$\partial_t \rho(\mathbf{x}_0, t_0) + \nabla_{\mathbf{x}} \cdot \mathbf{J}(\mathbf{x}_0, t_0) =
0$. -/
theorem mass_conservation_law {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀) :
    deriv (fun t ↦ massDensity d f x₀ t) t₀ +
      spatialDiv d (fun x ↦ currentDensity d f x t₀) x₀ = 0 := by
  have ht := hasDerivAt_time_moment hM (ψ := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one fun v ↦
    by rw [abs_one, one_mul]; exact (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.2.2
  have hx := hasFDerivAt_space_vec_moment hM (ψ := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one
    fun v ↦ by rw [abs_one, one_mul, one_mul]; exact (norm_pow_bounds ‖v‖ (norm_nonneg v)).1
  have ht_eq : deriv (fun t ↦ massDensity d f x₀ t) t₀ =
      ∫ v : Ed(d), deriv (fun s ↦ f x₀ v s) t₀ := by
    simpa [massDensity_def] using ht.2.deriv
  have hx_eq : spatialDiv d (fun x ↦ currentDensity d f x t₀) x₀ =
      ∫ v : Ed(d), fderiv ℝ (fun y ↦ f y v t₀) x₀ v := by
    simpa [currentDensity_def] using hx.2
  have hv_zero : (∫ v : Ed(d), fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀)) = 0 := by
    have h := integral_mul_fderiv_vec_eq_neg (E x₀ t₀)
      (u := fun _ ↦ (1 : ℝ)) (w := fun v ↦ f x₀ v t₀)
      (differentiable_const 1) (hM.contDiff_vel.differentiable one_ne_zero)
      (fun m ↦ integrable_psi_mul_fderiv_vel hM continuous_const (C := 1)
        (fun v ↦ by rw [abs_one, one_mul]; linarith [sq_nonneg ‖v‖]) m)
      (fun _ ↦ by simp)
      (integrable_psi_mul_f hM continuous_const (C := 1)
        (fun v ↦ by rw [abs_one, one_mul]; exact (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.2.2))
    simpa using h
  rw [ht_eq, hx_eq, ← integral_add (by simpa using ht.1) (by simpa using hx.1)]
  have hvlas : (fun v : Ed(d) ↦ deriv (fun s ↦ f x₀ v s) t₀ +
      fderiv ℝ (fun y ↦ f y v t₀) x₀ v) =
      fun v ↦ -fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀) := by
    ext v
    linarith [hM.vlasov_eq v, vlasovResidual_def d f E x₀ v t₀]
  rw [hvlas, integral_neg, hv_zero, neg_zero]

/-- **Continuous Momentum Balance Law**:
$\partial_t J_p(\mathbf{x}_0, t_0) + \sum_{q=1}^d \partial_{x_q} \sigma_{pq}(\mathbf{x}_0, t_0) =
\rho(\mathbf{x}_0, t_0) E_p(\mathbf{x}_0, t_0)$. -/
theorem momentum_balance_law {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀) (p : Fin d) :
    deriv (fun t ↦ (currentDensity d f x₀ t).ofLp p) t₀ +
      (∑ q : Fin d,
        fderiv ℝ (fun x ↦ momentumFluxTensor d f x t₀ p q) x₀ (EuclideanSpace.single q 1)) =
      massDensity d f x₀ t₀ * (E x₀ t₀).ofLp p := by
  let ψp : Ed(d) → ℝ := fun v ↦ v.ofLp p
  have hψp_cont : Continuous ψp := (EuclideanSpace.proj p : StrongDual ℝ Ed(d)).continuous
  have ht := hasDerivAt_time_moment hM (ψ := ψp) hψp_cont zero_le_one fun v ↦ by
    simpa [ψp] using (abs_coord_le_norm v p).trans (norm_pow_bounds ‖v‖ (norm_nonneg v)).1
  have ht_congr : HasDerivAt (fun t ↦ (currentDensity d f x₀ t).ofLp p)
      (∫ v : Ed(d), v.ofLp p * deriv (fun s ↦ f x₀ v s) t₀) t₀ := by
    refine ht.2.congr_of_eventuallyEq ?_
    filter_upwards [hM.eventually_integrable_vel_vec] with t ht_int
    exact currentDensity_ofLp ht_int p
  have hxq : ∀ q : Fin d,
      Integrable (fun v : Ed(d) ↦
        (v.ofLp p * v.ofLp q) • fderiv ℝ (fun y ↦ f y v t₀) x₀) volume ∧
      fderiv ℝ (fun x ↦ momentumFluxTensor d f x t₀ p q) x₀ (EuclideanSpace.single q 1) =
        ∫ v : Ed(d), v.ofLp p * (v.ofLp q *
          fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single q 1)) := by
    intro q
    have hq := hasFDerivAt_space_moment hM (ψ := fun v ↦ v.ofLp p * v.ofLp q)
      (hψp_cont.mul (EuclideanSpace.proj q : StrongDual ℝ Ed(d)).continuous) zero_le_one fun v ↦ by
        rw [abs_mul, one_mul]
        calc |v.ofLp p| * |v.ofLp q| ≤ ‖v‖ * ‖v‖ :=
              mul_le_mul (abs_coord_le_norm v p) (abs_coord_le_norm v q)
                (abs_nonneg _) (norm_nonneg v)
          _ = ‖v‖ ^ 2 := (sq ‖v‖).symm
          _ ≤ 1 + ‖v‖ ^ 3 := (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.1
    refine ⟨hq.1, ?_⟩
    have hfderiv_eq := congrArg (fun L : Ed(d) →L[ℝ] ℝ ↦ L (EuclideanSpace.single q 1)) hq.2.fderiv
    simp only [momentumFluxTensor_apply]
    rw [hfderiv_eq, ContinuousLinearMap.integral_apply hq.1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    simp [mul_assoc]
  have hsum_int : ∀ q : Fin d, Integrable (fun v : Ed(d) ↦
      v.ofLp p * (v.ofLp q *
        fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single q 1))) volume := by
    intro q
    simpa [mul_assoc] using (hxq q).1.apply_continuousLinearMap (EuclideanSpace.single q 1)
  have hv_expand : ∀ v : Ed(d),
      ∑ q : Fin d, v.ofLp p * (v.ofLp q *
        fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single q 1)) =
      v.ofLp p * fderiv ℝ (fun y ↦ f y v t₀) x₀ v := by
    intro v
    rw [← Finset.mul_sum]
    congr 1
    let Lx : Ed(d) →L[ℝ] ℝ := fderiv ℝ (fun y ↦ f y v t₀) x₀
    change ∑ q : Fin d, v.ofLp q * Lx (EuclideanSpace.single q 1) = Lx v
    conv_rhs => rw [euclideanSpace_eq_sum_single v, map_sum]
    simp [map_smul, smul_eq_mul]
  have hx_sum : (∑ q : Fin d,
      fderiv ℝ (fun x ↦ momentumFluxTensor d f x t₀ p q) x₀ (EuclideanSpace.single q 1)) =
      ∫ v : Ed(d), v.ofLp p * fderiv ℝ (fun y ↦ f y v t₀) x₀ v := by
    simp_rw [fun q ↦ (hxq q).2]
    rw [← integral_sum_finset _ fun q _ ↦ hsum_int q]
    exact integral_congr_ae (Filter.Eventually.of_forall hv_expand)
  have hx_int : Integrable (fun v : Ed(d) ↦
      v.ofLp p * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) volume := by
    have heq : (fun v : Ed(d) ↦ v.ofLp p * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) =
        fun v ↦ ∑ q : Fin d,
          v.ofLp p * (v.ofLp q *
            fderiv ℝ (fun y ↦ f y v t₀) x₀ (EuclideanSpace.single q 1)) :=
      funext fun v ↦ (hv_expand v).symm
    rw [heq]
    exact integrable_sum_finset _ fun q _ ↦ hsum_int q
  have hv_ibp : (∫ v : Ed(d), v.ofLp p * fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀)) =
      -(massDensity d f x₀ t₀ * (E x₀ t₀).ofLp p) := by
    let projp : StrongDual ℝ Ed(d) := EuclideanSpace.proj p
    have hf_int := integrable_psi_mul_f hM continuous_const (C := 1)
      (fun v ↦ by rw [abs_one, one_mul]; exact (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.2.2)
    have h := integral_mul_fderiv_vec_eq_neg (E x₀ t₀)
      (u := (projp : Ed(d) → ℝ)) (w := fun v ↦ f x₀ v t₀)
      projp.differentiable (hM.contDiff_vel.differentiable one_ne_zero)
      (fun m ↦ integrable_psi_mul_fderiv_vel hM hψp_cont (C := 1)
        (fun v ↦ by
          rw [one_mul]
          exact (abs_coord_le_norm v p).trans (by nlinarith [sq_nonneg (‖v‖ - 1)])) m)
      (fun m ↦ by
        have hproj_fderiv : ∀ v : Ed(d), fderiv ℝ (projp : Ed(d) → ℝ) v = projp :=
          fun v ↦ projp.fderiv
        simp_rw [hproj_fderiv]
        simpa [one_mul] using hf_int.const_mul (projp (EuclideanSpace.single m 1)))
      (integrable_psi_mul_f hM hψp_cont (C := 1) fun v ↦ by
        rw [one_mul]
        exact (abs_coord_le_norm v p).trans (norm_pow_bounds ‖v‖ (norm_nonneg v)).1)
    have hproj_E : ∀ v : Ed(d),
        fderiv ℝ (projp : Ed(d) → ℝ) v (E x₀ t₀) = (E x₀ t₀).ofLp p := by
      intro v
      rw [projp.fderiv]
      rfl
    simp_rw [hproj_E] at h
    rw [integral_const_mul] at h
    simpa [projp, massDensity_apply, mul_comm] using h
  rw [ht_congr.deriv, hx_sum, ← integral_add ht.1 hx_int]
  have hvlas : (fun v : Ed(d) ↦ v.ofLp p * deriv (fun s ↦ f x₀ v s) t₀ +
      v.ofLp p * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) =
      fun v ↦ -(v.ofLp p * fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀)) := by
    ext v
    have hlin : deriv (fun s ↦ f x₀ v s) t₀ + fderiv ℝ (fun y ↦ f y v t₀) x₀ v =
        -fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀) := by
      linarith [hM.vlasov_eq v, vlasovResidual_def d f E x₀ v t₀]
    change v.ofLp p * _ + v.ofLp p * _ = -(v.ofLp p * _)
    rw [← mul_add, hlin, mul_neg]
  rw [hvlas, integral_neg, hv_ibp, neg_neg]

private theorem hasFDerivAt_half_norm_sq {d : ℕ} (v : Ed(d)) :
    HasFDerivAt (fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) v := by
  have hsum : HasFDerivAt
      (∑ m : Fin d,
        fun u : Ed(d) ↦ (1 / 2 : ℝ) * (EuclideanSpace.proj m : StrongDual ℝ Ed(d)) u ^ 2)
      (∑ m : Fin d, v.ofLp m • (EuclideanSpace.proj m : StrongDual ℝ Ed(d))) v :=
    HasFDerivAt.sum fun m _ ↦ by
      let pm : StrongDual ℝ Ed(d) := EuclideanSpace.proj m
      convert ((pm.hasFDerivAt (x := v)).pow 2).const_mul (1 / 2 : ℝ) using 1
      ext w
      simp [pm]
      ring
  have hf : (∑ m : Fin d,
      fun u : Ed(d) ↦ (1 / 2 : ℝ) * (EuclideanSpace.proj m : StrongDual ℝ Ed(d)) u ^ 2) =
      fun u : Ed(d) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
    ext u
    simp [Finset.sum_apply, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  have hd : (∑ m : Fin d, v.ofLp m • (EuclideanSpace.proj m : StrongDual ℝ Ed(d))) =
      innerSL ℝ v := by
    ext w
    simp [PiLp.inner_apply, mul_comm]
  rwa [hf, hd] at hsum

/-- **Continuous Kinetic Energy Balance Law**:
$\partial_t \kappa(\mathbf{x}_0, t_0) + \nabla_{\mathbf{x}} \cdot \mathbf{Q}(\mathbf{x}_0, t_0) =
\langle \mathbf{E}(\mathbf{x}_0, t_0), \mathbf{J}(\mathbf{x}_0, t_0) \rangle$. -/
theorem kinetic_energy_balance_law {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀) :
    deriv (fun t ↦ kineticEnergyDensity d f x₀ t) t₀ +
      spatialDiv d (fun x ↦ energyFluxDensity d f x t₀) x₀ =
      ⟪E x₀ t₀, currentDensity d f x₀ t₀⟫ := by
  let ψk : Ed(d) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  have hψk_cont : Continuous ψk := continuous_const.mul (continuous_norm.pow 2)
  have ht := hasDerivAt_time_moment hM (ψ := ψk) hψk_cont (by positivity : (0 : ℝ) ≤ 1 / 2)
    fun v ↦ by
      simp only [ψk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, abs_norm]
      exact mul_le_mul_of_nonneg_left (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.1 (by positivity)
  have ht_eq : deriv (fun t ↦ kineticEnergyDensity d f x₀ t) t₀ =
      ∫ v : Ed(d), ψk v * deriv (fun s ↦ f x₀ v s) t₀ := by
    have hcongr : (fun t ↦ kineticEnergyDensity d f x₀ t) =
        fun t ↦ ∫ v : Ed(d), ψk v * f x₀ v t := by
      ext t
      simp only [kineticEnergyDensity_apply, ← integral_const_mul, ψk, mul_assoc]
    rw [hcongr]
    exact ht.2.deriv
  have hx := hasFDerivAt_space_vec_moment hM (ψ := ψk) hψk_cont (by positivity : (0 : ℝ) ≤ 1 / 2)
    fun v ↦ by
      simp only [ψk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, abs_norm]
      calc (1 / 2 : ℝ) * ‖v‖ ^ 2 * ‖v‖ = (1 / 2 : ℝ) * ‖v‖ ^ 3 := by ring
        _ ≤ (1 / 2 : ℝ) * (1 + ‖v‖ ^ 3) :=
            mul_le_mul_of_nonneg_left (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.2.1 (by positivity)
  have hx_eq : spatialDiv d (fun x ↦ energyFluxDensity d f x t₀) x₀ =
      ∫ v : Ed(d), ψk v * fderiv ℝ (fun y ↦ f y v t₀) x₀ v := by
    have hcongr : (fun x ↦ energyFluxDensity d f x t₀) =
        fun x ↦ ∫ v : Ed(d), (ψk v * f x v t₀) • v := by
      ext x p
      simp only [energyFluxDensity_apply, ← integral_smul, smul_smul, ψk, mul_assoc]
    rw [hcongr]
    exact hx.2
  have hψk_diff : Differentiable ℝ ψk := fun v ↦ (hasFDerivAt_half_norm_sq v).differentiableAt
  have hψk_fderiv : ∀ v w : Ed(d), fderiv ℝ ψk v w = ⟪v, w⟫ := by
    intro v w
    rw [(hasFDerivAt_half_norm_sq v).fderiv]
    simp
  have hv_ibp : (∫ v : Ed(d), ψk v * fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀)) =
      -⟪E x₀ t₀, currentDensity d f x₀ t₀⟫ := by
    have h := integral_mul_fderiv_vec_eq_neg (E x₀ t₀)
      (u := ψk) (w := fun v ↦ f x₀ v t₀)
      hψk_diff (hM.contDiff_vel.differentiable one_ne_zero)
      (fun m ↦ integrable_psi_mul_fderiv_vel hM hψk_cont (C := 1 / 2) (fun v ↦ by
        simp only [ψk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, abs_norm]
        linarith) m)
      (fun m ↦ by
        simp_rw [hψk_fderiv]
        have heq : (fun v : Ed(d) ↦ ⟪v, EuclideanSpace.single m 1⟫ * f x₀ v t₀) =
            fun v ↦ v.ofLp m * f x₀ v t₀ := by
          ext v; simp [EuclideanSpace.inner_single_right]
        rw [heq]
        exact integrable_psi_mul_f hM (EuclideanSpace.proj m : StrongDual ℝ Ed(d)).continuous
          (C := 1) fun v ↦ by
            rw [one_mul]
            exact (abs_coord_le_norm v m).trans (norm_pow_bounds ‖v‖ (norm_nonneg v)).1)
      (integrable_psi_mul_f hM hψk_cont (C := 1 / 2) fun v ↦ by
        simp only [ψk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, abs_norm]
        exact mul_le_mul_of_nonneg_left (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.1 (by positivity))
    simp_rw [hψk_fderiv] at h
    rw [h]
    congr 1
    have hvec_int : Integrable (fun v : Ed(d) ↦ f x₀ v t₀ • v) volume :=
      hM.eventually_integrable_vel_vec.self_of_nhds
    have hcomm := (innerSL ℝ (E x₀ t₀)).integral_comp_comm hvec_int
    simp only [innerSL_apply_apply] at hcomm
    rw [currentDensity_apply, ← hcomm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by
      dsimp only
      rw [inner_smul_right, real_inner_comm, mul_comm])
  rw [ht_eq, hx_eq, ← integral_add ht.1 hx.1]
  have hvlas : (fun v : Ed(d) ↦ ψk v * deriv (fun s ↦ f x₀ v s) t₀ +
      ψk v * fderiv ℝ (fun y ↦ f y v t₀) x₀ v) =
      fun v ↦ -(ψk v * fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀)) := by
    ext v
    have hlin : deriv (fun s ↦ f x₀ v s) t₀ + fderiv ℝ (fun y ↦ f y v t₀) x₀ v =
        -fderiv ℝ (fun u ↦ f x₀ u t₀) v (E x₀ t₀) := by
      linarith [hM.vlasov_eq v, vlasovResidual_def d f E x₀ v t₀]
    change ψk v * _ + ψk v * _ = -(ψk v * _)
    rw [← mul_add, hlin, mul_neg]
  rw [hvlas, integral_neg, hv_ibp, neg_neg]

/-- **Continuous Total Energy Balance Law** (repaired `\label{eq:ener}`, matching commented line 43
of `algorithm.tex`):
$\partial_t e(\mathbf{x}_0, t_0) + \nabla_{\mathbf{x}} \cdot \mathbf{Q}(\mathbf{x}_0, t_0) =
\langle \mathbf{E}(\mathbf{x}_0, t_0), \partial_t \mathbf{E}(\mathbf{x}_0, t_0) +
\mathbf{J}(\mathbf{x}_0, t_0) \rangle$. -/
theorem total_energy_balance_law {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ} {Et : Ed(d)}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    (hE_deriv : HasDerivAt (fun t ↦ E x₀ t) Et t₀) :
    deriv (fun t ↦ totalEnergyDensity d f E x₀ t) t₀ +
      spatialDiv d (fun x ↦ energyFluxDensity d f x t₀) x₀ =
      ⟪E x₀ t₀, Et + currentDensity d f x₀ t₀⟫ := by
  let ψk : Ed(d) → ℝ := fun v ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2
  have hψk_cont : Continuous ψk := continuous_const.mul (continuous_norm.pow 2)
  have ht_kap : DifferentiableAt ℝ (fun t ↦ kineticEnergyDensity d f x₀ t) t₀ := by
    have ht := hasDerivAt_time_moment hM (ψ := ψk) hψk_cont (by positivity : (0 : ℝ) ≤ 1 / 2)
      fun v ↦ by
        simp only [ψk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, abs_norm]
        exact mul_le_mul_of_nonneg_left (norm_pow_bounds ‖v‖ (norm_nonneg v)).2.1 (by positivity)
    have hcongr : (fun t ↦ kineticEnergyDensity d f x₀ t) =
        fun t ↦ ∫ v : Ed(d), ψk v * f x₀ v t := by
      ext t
      simp only [kineticEnergyDensity_apply, ← integral_const_mul, ψk, mul_assoc]
    rw [hcongr]
    exact ht.2.differentiableAt
  have hE_norm_deriv : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ‖E x₀ t‖ ^ 2) ⟪E x₀ t₀, Et⟫ t₀ := by
    have h := (hasFDerivAt_half_norm_sq (E x₀ t₀)).comp_hasDerivAt t₀ hE_deriv
    rwa [innerSL_apply_apply] at h
  have htot_deriv : deriv (fun t ↦ totalEnergyDensity d f E x₀ t) t₀ =
      deriv (fun t ↦ kineticEnergyDensity d f x₀ t) t₀ + ⟪E x₀ t₀, Et⟫ := by
    have hadd : HasDerivAt (fun t ↦ totalEnergyDensity d f E x₀ t)
        (deriv (fun t ↦ kineticEnergyDensity d f x₀ t) t₀ + ⟪E x₀ t₀, Et⟫) t₀ :=
      ht_kap.hasDerivAt.add hE_norm_deriv
    exact hadd.deriv
  rw [htot_deriv, inner_add_right]
  linarith [kinetic_energy_balance_law hM]

/-- **Continuous Local Total Energy Conservation**:
whenever $\langle \mathbf{E}(\mathbf{x}_0, t_0), \partial_t \mathbf{E}(\mathbf{x}_0, t_0) +
\mathbf{J}(\mathbf{x}_0, t_0) \rangle = 0$,
$\partial_t e(\mathbf{x}_0, t_0) + \nabla_{\mathbf{x}} \cdot \mathbf{Q}(\mathbf{x}_0, t_0) =
0$. -/
theorem total_energy_conservation_of_orthogonal_ampere {d : ℕ} {f : Ed(d) → Ed(d) → ℝ → ℝ}
    {E : Ed(d) → ℝ → Ed(d)} {x₀ : Ed(d)} {t₀ : ℝ} {Et : Ed(d)}
    (hM : IsClassicalVlasovMomentPoint d f E x₀ t₀)
    (hE_deriv : HasDerivAt (fun t ↦ E x₀ t) Et t₀)
    (hAmp : ⟪E x₀ t₀, Et + currentDensity d f x₀ t₀⟫ = 0) :
    deriv (fun t ↦ totalEnergyDensity d f E x₀ t) t₀ +
      spatialDiv d (fun x ↦ energyFluxDensity d f x t₀) x₀ = 0 := by
  rw [total_energy_balance_law hM hE_deriv, hAmp]

/-! ### 4. 1D electrostatic Ampère identity and unconditional periodic global conservation -/

/-- In 1D Vlasov–Poisson, Gauss's law $\partial_x E = \rho - \rho_0$ and mass conservation
$\partial_t \rho + \partial_x J = 0$ imply $\partial_x (\partial_t E + J) = 0$ whenever the mixed
partials of $E$ commute. -/
theorem ampere_sum_spatial_deriv_eq_zero_1D {ρ J E : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hmass : ∀ x, deriv (fun t ↦ ρ x t) t₀ + deriv (fun y ↦ J y t₀) x = 0)
    (hcomm : ∀ x, HasDerivAt (fun y ↦ deriv (fun t ↦ E y t) t₀)
      (deriv (fun t ↦ ρ x t) t₀) x)
    (hJ_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ J y t₀) x) (x : ℝ) :
    deriv (fun y ↦ deriv (fun t ↦ E y t) t₀ + J y t₀) x = 0 := by
  have hadd : HasDerivAt (fun y ↦ deriv (fun t ↦ E y t) t₀ + J y t₀)
      (deriv (fun t ↦ ρ x t) t₀ + deriv (fun y ↦ J y t₀) x) x :=
    (hcomm x).add (hJ_diff x).hasDerivAt
  rw [hmass x] at hadd
  exact hadd.deriv

/-- In 1D periodic Vlasov–Poisson on $[a, b]$ ($a < b$), if $\partial_x(\partial_t E + J) = 0$,
$\int_a^b \partial_t E(x, t_0)\,dx = 0$, and the spatial-mean current vanishes
($\int_a^b J(x, t_0)\,dx = 0$), then $\partial_t E(x, t_0) + J(x, t_0) = 0$ identically on
$\mathbb{R}$. -/
theorem total_energy_conservation_1D_of_zero_mean_current {J Et : ℝ → ℝ} {a b : ℝ}
    (hab : a < b)
    (hconst : ∀ x, HasDerivAt (fun y ↦ Et y + J y) 0 x)
    (hEt_int : IntervalIntegrable Et volume a b)
    (hJ_int : IntervalIntegrable J volume a b)
    (hEt_mean : ∫ x in a..b, Et x = 0)
    (hJ_mean : ∫ x in a..b, J x = 0) (x : ℝ) :
    Et x + J x = 0 := by
  have heq : ∀ y, Et y + J y = Et a + J a := fun y ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hconst z).differentiableAt)
      (fun z ↦ (hconst z).deriv) y a
  have hint_sum : ∫ y in a..b, (Et y + J y) = 0 := by
    rw [intervalIntegral.integral_add hEt_int hJ_int, hEt_mean, hJ_mean, add_zero]
  have hint_const : ∫ y in a..b, (Et y + J y) = (b - a) * (Et a + J a) := by
    simp_rw [heq]
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have ha0 : Et a + J a = 0 := (mul_eq_zero.mp (hint_const.symm.trans hint_sum)).resolve_left hba
  rw [heq x, ha0]

/-- **Unconditional Global Periodic Energy Conservation in 1D**: on $[a, b]$ with periodic
electrostatic potential $\phi(a) = \phi(b)$ ($E = -\partial_x \phi$) and periodic energy flux
$Q(a) = Q(b)$, if $\partial_t e + \partial_x Q = E (\partial_t E + J)$ and
$\partial_x(\partial_t E + J) = 0$, then $\int_a^b \partial_t e(x)\,dx = 0$ even when the spatial
mean of $J$ is nonzero. -/
theorem global_periodic_energy_conservation_1D {et Q φ E Et J : ℝ → ℝ} {a b : ℝ}
    (hbalance : ∀ x, et x + deriv Q x = E x * (Et x + J x))
    (hE_pot : ∀ x, HasDerivAt φ (-E x) x)
    (hQ_deriv : ∀ x, HasDerivAt Q (deriv Q x) x)
    (hamp_const : ∀ x, HasDerivAt (fun y ↦ Et y + J y) 0 x)
    (hφ_per : φ a = φ b) (hQ_per : Q a = Q b)
    (het_int : IntervalIntegrable et volume a b)
    (hdQ_int : IntervalIntegrable (deriv Q) volume a b)
    (hE_int : IntervalIntegrable E volume a b) :
    ∫ x in a..b, et x = 0 := by
  have hconst : ∀ x, Et x + J x = Et a + J a := fun x ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hamp_const z).differentiableAt)
      (fun z ↦ (hamp_const z).deriv) x a
  have hdQ_zero : ∫ x in a..b, deriv Q x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hQ_deriv x) hdQ_int,
      hQ_per, sub_self]
  have hE_zero : ∫ x in a..b, E x = 0 := by
    have hneg : ∫ x in a..b, (-E x) = φ b - φ a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hE_pot x) hE_int.neg
    rw [hφ_per, sub_self, intervalIntegral.integral_neg, neg_eq_zero] at hneg
    exact hneg
  have hsum : ∫ x in a..b, (et x + deriv Q x) = 0 := by
    have hcongr : (fun x ↦ et x + deriv Q x) = fun x ↦ (Et a + J a) * E x := by
      ext x
      rw [hbalance x, hconst x, mul_comm]
    rw [hcongr, intervalIntegral.integral_const_mul, hE_zero, mul_zero]
  rw [intervalIntegral.integral_add het_int hdQ_int, hdQ_zero, add_zero] at hsum
  exact hsum

end MomentConservationLaws

end Papers.arxiv_2207_00518

end
