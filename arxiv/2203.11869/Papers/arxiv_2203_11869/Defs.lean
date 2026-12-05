/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.Probability.HasLaw

/-!
# Core Definitions for Optimal Transport Bayes' Law and Nonlinear Filtering

This module defines the canonical mathematical objects of Taghvaei and Hosseini
(`arXiv:2203.11869v2`):

1. **Triangular transport maps and Monge problem (`eq:OT-S`)**:
   `triangularMap`, `IsTriangularTransportMap`, `triangularQuadCost`,
   `triangularMongeCost`, and `IsTriangularMongeMinimizer`.
2. **Partial convex conjugate and Monge–Kantorovich dual problem (`eq:OT-f`)**:
   `partialFenchelConjugate`, `realPartialFenchelConjugate`, `IsDualPotential`,
   `mkDualObj`, `IsDualIntegrable`, and `IsMKDualMinimizer`.
3. **Empirical dual objective and U-statistic (`sec:computational`)**:
   `empiricalDualObj` and `uStatDualObj`.
4. **Quadratic potentials, EnKF objective, and Kalman updates (`sec:EnKF`)**:
   `quadPotential`, `quadTransportMap`, `enkfQuadObj`, `optimalEnkFGain`,
   `optimalEnkFA`, `otEnkFUpdate`, `perturbedEnkFUpdate`, `empMean`, `empCrossCov`,
   `empCovX`, `empCovY`, and `empCovXY`.
5. **Feedback particle filter asymptotic functionals (`sec:FPF`)**:
   `fpfPotential`, `fpfUpdateMap`, `fpfJ1`, `fpfDriftTarget`,
   `fpfGeneralDriftTarget`, `fpfJ2Excess`, and `SolvesWeightedPoisson`.

## Source correspondence

Read against `main.tex` (`arXiv:2203.11869v2`):

* Section 1.1 (, lines 190–210):
  `partialFenchelConjugate`, `realPartialFenchelConjugate`, `IsDualPotential`.
* Section 2 (, , , lines 238–311):
  `triangularMap`, `IsTriangularTransportMap`, `triangularQuadCost`,
  `triangularMongeCost`, `IsTriangularMongeMinimizer`, `mkDualObj`,
  `IsDualIntegrable`, `IsMKDualMinimizer`.
* Section 3 (, lines 337–373):
  `empiricalDualObj`, `uStatDualObj`.
* Section 3.1 (, , ,
  , , ,
  , , lines 378–460):
  `quadPotential`, `quadTransportMap`, `enkfQuadObj`, `optimalEnkFGain`,
  `optimalEnkFA`, `otEnkFUpdate`, `perturbedEnkFUpdate`.
* Section 4 (, , ,
  , lines 519–625):
  `fpfPotential`, `fpfUpdateMap`, `fpfJ1`, `fpfDriftTarget`,
  `fpfGeneralDriftTarget`, `fpfJ2Excess`, `SolvesWeightedPoisson`.

## Formalization notes

* In Section 3.1 (, line 401), the centered bias variable is defined as
  `bTilde = A *ᵥ mx + K *ᵥ my + b` so that `bTilde = mx` corresponds to
  `b = mx - A *ᵥ mx - K *ᵥ my` in  (line 432).
* In Section 4 (, lines 595–596, 606), `fpfDriftTarget` equals the general
  Euler–Lagrange drift `fpfGeneralDriftTarget` when `SolvesWeightedPoisson` holds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Triangular Transport Maps and Quadratic Monge Problem -/

section TriangularTransport

variable {E F : Type*}

/-- Block-triangular transport map `(x, y) ↦ (T x y, y)` on `E × F` (`main.tex` line 255). -/
@[expose] def triangularMap (T : E → F → E) (p : E × F) : E × F := (T p.1 p.2, p.2)

/-- Definitional unfolding of `triangularMap`. -/
theorem triangularMap_def (T : E → F → E) :
    triangularMap T = fun p : E × F ↦ (T p.1 p.2, p.2) := by
  funext p; rw [triangularMap]

/-- Pointwise evaluation of `triangularMap`. -/
@[simp, grind =]
theorem triangularMap_apply (T : E → F → E) (p : E × F) :
    triangularMap T p = (T p.1 p.2, p.2) := by rw [triangularMap]

/-- `T : E → F → E` is an admissible triangular transport map from `μ ⊗ ν` to `π` if
`Function.uncurry T` is measurable and `(x, y) ↦ (T x y, y)` pushes `μ.prod ν` to `π`. -/
@[expose] def IsTriangularTransportMap [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (T : E → F → E) : Prop :=
  Measurable (Function.uncurry T) ∧ HasLaw (triangularMap T) π (μ.prod ν)

/-- Definitional unfolding of `IsTriangularTransportMap`. -/
theorem isTriangularTransportMap_def [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (T : E → F → E) :
    IsTriangularTransportMap μ ν π T =
      (Measurable (Function.uncurry T) ∧ HasLaw (triangularMap T) π (μ.prod ν)) := rfl

/-- Logical characterization of `IsTriangularTransportMap`. -/
@[simp, grind =]
theorem isTriangularTransportMap_iff [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {π : Measure (E × F)} {T : E → F → E} :
    IsTriangularTransportMap μ ν π T ↔
      Measurable (Function.uncurry T) ∧ HasLaw (triangularMap T) π (μ.prod ν) := Iff.rfl

/-- Expected squared transport cost `∫⁻ (x, y), ‖T x y - x‖ ^ 2 ∂(μ ⊗ ν)` (`eq:OT-S`). -/
def triangularQuadCost [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (T : E → F → E) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖T p.1 p.2 - p.1‖ ^ 2) ∂(μ.prod ν)

/-- Definitional unfolding of `triangularQuadCost`. -/
theorem triangularQuadCost_def [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (T : E → F → E) :
    triangularQuadCost μ ν T =
      ∫⁻ p, ENNReal.ofReal (‖T p.1 p.2 - p.1‖ ^ 2) ∂(μ.prod ν) := by rw [triangularQuadCost]

/-- Infimum of `triangularQuadCost` over all admissible triangular transport maps (`eq:OT-S`). -/
def triangularMongeCost [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) : ℝ≥0∞ :=
  ⨅ (T : E → F → E) (_ : IsTriangularTransportMap μ ν π T), triangularQuadCost μ ν T

/-- Definitional unfolding of `triangularMongeCost`. -/
theorem triangularMongeCost_def [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) :
    triangularMongeCost μ ν π =
      ⨅ (T : E → F → E) (_ : IsTriangularTransportMap μ ν π T), triangularQuadCost μ ν T := by
  rw [triangularMongeCost]

/-- An admissible triangular transport map `T` is a Monge minimizer if its quadratic cost attains
`triangularMongeCost μ ν π`. -/
@[expose] def IsTriangularMongeMinimizer [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace F] (μ : Measure E) (ν : Measure F) (π : Measure (E × F))
    (T : E → F → E) : Prop :=
  IsTriangularTransportMap μ ν π T ∧ triangularQuadCost μ ν T = triangularMongeCost μ ν π

/-- Definitional unfolding of `IsTriangularMongeMinimizer`. -/
theorem isTriangularMongeMinimizer_def [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace F] (μ : Measure E) (ν : Measure F) (π : Measure (E × F))
    (T : E → F → E) :
    IsTriangularMongeMinimizer μ ν π T =
      (IsTriangularTransportMap μ ν π T ∧ triangularQuadCost μ ν T = triangularMongeCost μ ν π) :=
  rfl

/-- Logical characterization of `IsTriangularMongeMinimizer`. -/
@[simp, grind =]
theorem isTriangularMongeMinimizer_iff [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {π : Measure (E × F)}
    {T : E → F → E} :
    IsTriangularMongeMinimizer μ ν π T ↔
      IsTriangularTransportMap μ ν π T ∧ triangularQuadCost μ ν T = triangularMongeCost μ ν π :=
  Iff.rfl

/-- Any admissible triangular transport map has cost at least `triangularMongeCost`. -/
theorem triangularMongeCost_le_triangularQuadCost [NormedAddCommGroup E] [MeasurableSpace E]
    [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {π : Measure (E × F)}
    {T : E → F → E} (hT : IsTriangularTransportMap μ ν π T) :
    triangularMongeCost μ ν π ≤ triangularQuadCost μ ν T := by
  rw [triangularMongeCost_def]
  exact iInf₂_le T hT

/-- Lower bound criterion for `triangularMongeCost`. -/
theorem le_triangularMongeCost [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {π : Measure (E × F)} {a : ℝ≥0∞}
    (h : ∀ T, IsTriangularTransportMap μ ν π T → a ≤ triangularQuadCost μ ν T) :
    a ≤ triangularMongeCost μ ν π := by
  rw [triangularMongeCost_def]
  exact le_iInf₂ h

/-- A triangular Monge minimizer achieves cost less than or equal to every admissible map. -/
theorem IsTriangularMongeMinimizer.triangularQuadCost_le [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableSpace F] {μ : Measure E} {ν : Measure F}
    {π : Measure (E × F)} {T S : E → F → E} (hT : IsTriangularMongeMinimizer μ ν π T)
    (hS : IsTriangularTransportMap μ ν π S) :
    triangularQuadCost μ ν T ≤ triangularQuadCost μ ν S := by
  rw [hT.2]
  exact triangularMongeCost_le_triangularQuadCost hS

end TriangularTransport

/-! ### 2. Partial Fenchel Conjugate and Monge–Kantorovich Dual Problem -/

section MKDual

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Partial Fenchel conjugate `f^*(x, y) = sup_z (⟪z, x⟫ - f z y)` in the first variable
for an `EReal`-valued potential (`main.tex` lines 207, 281). -/
@[expose] def partialFenchelConjugate (f : E → F → EReal) (x : E) (y : F) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ f z y) x

/-- Definitional unfolding of `partialFenchelConjugate`. -/
theorem partialFenchelConjugate_def (f : E → F → EReal) (x : E) (y : F) :
    partialFenchelConjugate f x y =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ f z y) x := by rw [partialFenchelConjugate]

/-- Partial Fenchel conjugate of a real-valued potential `f : E → F → ℝ`. -/
@[expose] def realPartialFenchelConjugate (f : E → F → ℝ) (x : E) (y : F) : EReal :=
  partialFenchelConjugate (fun z w ↦ (f z w : EReal)) x y

/-- Definitional unfolding of `realPartialFenchelConjugate`. -/
theorem realPartialFenchelConjugate_def (f : E → F → ℝ) (x : E) (y : F) :
    realPartialFenchelConjugate f x y =
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z y : EReal)) x := by
  rw [realPartialFenchelConjugate, partialFenchelConjugate]

/-- Admissibility `f(·, y) ∈ CVX(μ)` of a jointly measurable real-valued potential `f : E → F → ℝ`
that is convex on `E` and `μ`-integrable for every `y : F` (`main.tex` lines 207, 280). -/
@[expose] def IsDualPotential [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (f : E → F → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧
    (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
    (∀ y, Integrable (fun x ↦ f x y) μ)

/-- Definitional unfolding of `IsDualPotential`. -/
theorem isDualPotential_def [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (f : E → F → ℝ) :
    IsDualPotential μ f =
      (Measurable (Function.uncurry f) ∧
        (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ y, Integrable (fun x ↦ f x y) μ)) := rfl

/-- Logical characterization of `IsDualPotential`. -/
@[simp, grind =]
theorem isDualPotential_iff [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {f : E → F → ℝ} :
    IsDualPotential μ f ↔
      Measurable (Function.uncurry f) ∧
        (∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y)) ∧
        (∀ y, Integrable (fun x ↦ f x y) μ) := Iff.rfl

/-- Integrability and `π`-almost-everywhere finiteness guard for the Monge–Kantorovich dual
objective `mkDualObj μ ν π f`. -/
@[expose] def IsDualIntegrable [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) : Prop :=
  Integrable (fun p : E × F ↦ f p.1 p.2) (μ.prod ν) ∧
    (∀ᵐ p ∂π, realPartialFenchelConjugate f p.1 p.2 ≠ ⊤ ∧
      realPartialFenchelConjugate f p.1 p.2 ≠ ⊥) ∧
    Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) π

/-- Definitional unfolding of `IsDualIntegrable`. -/
theorem isDualIntegrable_def [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) :
    IsDualIntegrable μ ν π f =
      (Integrable (fun p : E × F ↦ f p.1 p.2) (μ.prod ν) ∧
        (∀ᵐ p ∂π, realPartialFenchelConjugate f p.1 p.2 ≠ ⊤ ∧
          realPartialFenchelConjugate f p.1 p.2 ≠ ⊥) ∧
        Integrable (fun p : E × F ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) π) := rfl

/-- Monge–Kantorovich dual objective
`J(f) = 𝔼_{(X,Y) ∼ μ ⊗ ν}[f(X,Y)] + 𝔼_{(X,Y) ∼ π}[f^*(X,Y)]` (`eq:OT-f`, line 341). -/
def mkDualObj [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) : ℝ :=
  (∫ p, f p.1 p.2 ∂(μ.prod ν)) +
    (∫ p, (realPartialFenchelConjugate f p.1 p.2).toReal ∂π)

/-- Definitional unfolding of `mkDualObj`. -/
theorem mkDualObj_def [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) :
    mkDualObj μ ν π f =
      (∫ p, f p.1 p.2 ∂(μ.prod ν)) +
        (∫ p, (realPartialFenchelConjugate f p.1 p.2).toReal ∂π) := by rw [mkDualObj]

/-- Global minimizer of the Monge–Kantorovich dual problem (`eq:OT-f`) among integrable
admissible dual potentials. -/
@[expose] def IsMKDualMinimizer [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) : Prop :=
  IsDualPotential μ f ∧ IsDualIntegrable μ ν π f ∧
    ∀ g, IsDualPotential μ g → IsDualIntegrable μ ν π g → mkDualObj μ ν π f ≤ mkDualObj μ ν π g

/-- Definitional unfolding of `IsMKDualMinimizer`. -/
theorem isMKDualMinimizer_def [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (π : Measure (E × F)) (f : E → F → ℝ) :
    IsMKDualMinimizer μ ν π f =
      (IsDualPotential μ f ∧ IsDualIntegrable μ ν π f ∧
        ∀ g, IsDualPotential μ g → IsDualIntegrable μ ν π g →
          mkDualObj μ ν π f ≤ mkDualObj μ ν π g) := rfl

/-- Logical characterization of `IsMKDualMinimizer`. -/
@[simp, grind =]
theorem isMKDualMinimizer_iff [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} {π : Measure (E × F)} {f : E → F → ℝ} :
    IsMKDualMinimizer μ ν π f ↔
      IsDualPotential μ f ∧ IsDualIntegrable μ ν π f ∧
        ∀ g, IsDualPotential μ g → IsDualIntegrable μ ν π g →
          mkDualObj μ ν π f ≤ mkDualObj μ ν π g := Iff.rfl

end MKDual

/-! ### 3. Empirical Objective and U-Statistic Estimator -/

section Empirical

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- V-statistic empirical dual objective `J^{(N)}(f)` (`main.tex` line 348). -/
def empiricalDualObj (N : ℕ) (f : E → F → ℝ) (X : Fin N → E) (Y : Fin N → F) : ℝ :=
  (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, f (X i) (Y j) +
    (1 / (N : ℝ)) * ∑ i : Fin N, (realPartialFenchelConjugate f (X i) (Y i)).toReal

/-- Definitional unfolding of `empiricalDualObj`. -/
theorem empiricalDualObj_def (N : ℕ) (f : E → F → ℝ) (X : Fin N → E) (Y : Fin N → F) :
    empiricalDualObj N f X Y =
      (1 / (N : ℝ) ^ 2) * ∑ i : Fin N, ∑ j : Fin N, f (X i) (Y j) +
        (1 / (N : ℝ)) * ∑ i : Fin N, (realPartialFenchelConjugate f (X i) (Y i)).toReal := by
  rw [empiricalDualObj]

/-- Off-diagonal U-statistic empirical dual objective (strictly unbiased for `N ≥ 2`). -/
def uStatDualObj (N : ℕ) (f : E → F → ℝ) (X : Fin N → E) (Y : Fin N → F) : ℝ :=
  (1 / ((N : ℝ) * ((N : ℝ) - 1))) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (X i) (Y j) +
    (1 / (N : ℝ)) * ∑ i : Fin N, (realPartialFenchelConjugate f (X i) (Y i)).toReal

/-- Definitional unfolding of `uStatDualObj`. -/
theorem uStatDualObj_def (N : ℕ) (f : E → F → ℝ) (X : Fin N → E) (Y : Fin N → F) :
    uStatDualObj N f X Y =
      (1 / ((N : ℝ) * ((N : ℝ) - 1))) * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f (X i) (Y j) +
        (1 / (N : ℝ)) * ∑ i : Fin N, (realPartialFenchelConjugate f (X i) (Y i)).toReal := by
  rw [uStatDualObj]

end Empirical

/-! ### 4. Quadratic Potentials and Optimal Transport EnKF -/

section EnKF

/-- Quadratic potential `f(x, y) = (1/2) ⟪x, A x⟫ + ⟪x, K y + b⟫` in `ℱ_Q` (`eq:FQ`). -/
def quadPotential {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, K.toEuclideanLin y + b⟫

/-- Definitional unfolding of `quadPotential`. -/
theorem quadPotential_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    quadPotential A K b x y =
      (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫ + ⟪x, K.toEuclideanLin y + b⟫ := by rw [quadPotential]

/-- Affine transport map `∇_x f(x, y) = A x + K y + b` generated by `quadPotential` (`line 387`). -/
def quadTransportMap {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  A.toEuclideanLin x + K.toEuclideanLin y + b

/-- Definitional unfolding of `quadTransportMap`. -/
theorem quadTransportMap_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ) (b : EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    quadTransportMap A K b x y =
      A.toEuclideanLin x + K.toEuclideanLin y + b := by rw [quadTransportMap]

/-- Reduced quadratic EnKF objective `J_FQ(A, K, bTilde)` (`eq:J-FQ`, lines 396–400). -/
def enkfQuadObj {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ)
    (mx : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    (bTilde : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * (A * covX).trace +
    (1 / 2 : ℝ) * (A⁻¹ * covX).trace +
    (1 / 2 : ℝ) * (A⁻¹ * K * covY * Kᵀ).trace -
    (A⁻¹ * covXY * Kᵀ).trace +
    (1 / 2 : ℝ) * ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫

/-- Definitional unfolding of `enkfQuadObj`. -/
theorem enkfQuadObj_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ)
    (mx : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    (bTilde : EuclideanSpace ℝ ι) :
    enkfQuadObj covX covY covXY mx A K bTilde =
      (1 / 2 : ℝ) * (A * covX).trace +
        (1 / 2 : ℝ) * (A⁻¹ * covX).trace +
        (1 / 2 : ℝ) * (A⁻¹ * K * covY * Kᵀ).trace -
        (A⁻¹ * covXY * Kᵀ).trace +
        (1 / 2 : ℝ) * ⟪bTilde - mx, A⁻¹.toEuclideanLin (bTilde - mx)⟫ := by rw [enkfQuadObj]

/-- Optimal Kalman gain `K = Σ_{xy} Σ_y⁻¹` (`eq:optimal-K`, line 426). -/
def optimalEnkFGain {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (covXY : Matrix ι κ ℝ) (covY : Matrix κ κ ℝ) : Matrix ι κ ℝ :=
  covXY * covY⁻¹

/-- Definitional unfolding of `optimalEnkFGain`. -/
theorem optimalEnkFGain_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (covXY : Matrix ι κ ℝ) (covY : Matrix κ κ ℝ) :
    optimalEnkFGain covXY covY = covXY * covY⁻¹ := by rw [optimalEnkFGain]

/-- Optimal symmetric transport gain
`A = Σ_x^{-1/2} (Σ_x^{1/2} (Σ_x - Σ_{xy} Σ_y⁻¹ Σ_{xy}ᵀ) Σ_x^{1/2})^{1/2} Σ_x^{-1/2}`
(`eq:optimal-A`, line 427). -/
@[expose] def optimalEnkFA {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ) :
    Matrix ι ι ℝ :=
  (CFC.sqrt covX)⁻¹ * CFC.sqrt (CFC.sqrt covX * (covX - covXY * covY⁻¹ * covXYᵀ) * CFC.sqrt covX) *
    (CFC.sqrt covX)⁻¹

/-- Definitional unfolding of `optimalEnkFA`. -/
theorem optimalEnkFA_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (covX : Matrix ι ι ℝ) (covY : Matrix κ κ ℝ) (covXY : Matrix ι κ ℝ) :
    optimalEnkFA covX covY covXY =
      (CFC.sqrt covX)⁻¹ *
        CFC.sqrt (CFC.sqrt covX * (covX - covXY * covY⁻¹ * covXYᵀ) * CFC.sqrt covX) *
        (CFC.sqrt covX)⁻¹ := by rw [optimalEnkFA]

/-- Deterministic optimal-transport EnKF particle update (`eq:OT-EnKF`, lines 444–446). -/
def otEnkFUpdate {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (mX : EuclideanSpace ℝ ι) (mY : EuclideanSpace ℝ κ)
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  mX + A.toEuclideanLin (x - mX) + K.toEuclideanLin (y - mY)

/-- Definitional unfolding of `otEnkFUpdate`. -/
theorem otEnkFUpdate_def {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (mX : EuclideanSpace ℝ ι) (mY : EuclideanSpace ℝ κ)
    (A : Matrix ι ι ℝ) (K : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    otEnkFUpdate mX mY A K x y =
      mX + A.toEuclideanLin (x - mX) + K.toEuclideanLin (y - mY) := by rw [otEnkFUpdate]

/-- Classical perturbed-observation EnKF particle update (`eq:EnKF`, lines 454–456). -/
def perturbedEnkFUpdate {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (ySim yObs : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  x + K.toEuclideanLin (yObs - ySim)

/-- Definitional unfolding of `perturbedEnkFUpdate`. -/
theorem perturbedEnkFUpdate_def {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (K : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (ySim yObs : EuclideanSpace ℝ κ) :
    perturbedEnkFUpdate K x ySim yObs =
      x + K.toEuclideanLin (yObs - ySim) := by rw [perturbedEnkFUpdate]

/-- Empirical ensemble mean `m^{(N)} = N^{-1} ∑_{i=1}^N X_i` (`main.tex` lines 448–449). -/
def empMean {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, X i

/-- Definitional unfolding of `empMean`. -/
theorem empMean_def {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) :
    empMean N X = ((N : ℝ)⁻¹) • ∑ i : Fin N, X i := by rw [empMean]

/-- Coordinatewise evaluation of `empMean`. -/
@[simp]
theorem empMean_apply {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) (a : ι) :
    empMean N X a = ((N : ℝ)⁻¹) * ∑ i : Fin N, X i a := by
  simp [empMean_def]

/-- Empirical cross-covariance matrix `N^{-1} ∑_{i=1}^N (X_i - m_X)(Y_i - m_Y)ᵀ`. -/
def empCrossCov {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  Matrix.of fun a b ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i a - empMean N X a) * (Y i b - empMean N Y b)

/-- Definitional unfolding of `empCrossCov`. -/
theorem empCrossCov_def {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) :
    empCrossCov N X Y =
      Matrix.of fun a b ↦
        ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i a - empMean N X a) * (Y i b - empMean N Y b) := by
  rw [empCrossCov]

/-- Entrywise evaluation of `empCrossCov`. -/
@[simp]
theorem empCrossCov_apply {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) (a : ι) (b : κ) :
    empCrossCov N X Y a b =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i a - empMean N X a) * (Y i b - empMean N Y b) := by
  rw [empCrossCov, Matrix.of_apply]

/-- Empirical state covariance matrix `Σ_x^{(N)}` (`main.tex` line 450). -/
def empCovX {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  empCrossCov N X X

/-- Definitional unfolding of `empCovX`. -/
theorem empCovX_def {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) :
    empCovX N X = empCrossCov N X X := by rw [empCovX]

/-- Entrywise evaluation of `empCovX`. -/
@[simp]
theorem empCovX_apply {ι : Type*} (N : ℕ) (X : Fin N → EuclideanSpace ℝ ι) (a b : ι) :
    empCovX N X a b =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i a - empMean N X a) * (X i b - empMean N X b) := by
  rw [empCovX, empCrossCov_apply]

/-- Empirical observation covariance matrix `Σ_y^{(N)}` (`main.tex` line 450). -/
def empCovY {κ : Type*} (N : ℕ) (Y : Fin N → EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  empCrossCov N Y Y

/-- Definitional unfolding of `empCovY`. -/
theorem empCovY_def {κ : Type*} (N : ℕ) (Y : Fin N → EuclideanSpace ℝ κ) :
    empCovY N Y = empCrossCov N Y Y := by rw [empCovY]

/-- Entrywise evaluation of `empCovY`. -/
@[simp]
theorem empCovY_apply {κ : Type*} (N : ℕ) (Y : Fin N → EuclideanSpace ℝ κ) (a b : κ) :
    empCovY N Y a b =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (Y i a - empMean N Y a) * (Y i b - empMean N Y b) := by
  rw [empCovY, empCrossCov_apply]

/-- Empirical cross-covariance matrix `Σ_{xy}^{(N)}` (`main.tex` line 450). -/
def empCovXY {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  empCrossCov N X Y

/-- Definitional unfolding of `empCovXY`. -/
theorem empCovXY_def {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) :
    empCovXY N X Y = empCrossCov N X Y := by rw [empCovXY]

/-- Entrywise evaluation of `empCovXY`. -/
@[simp]
theorem empCovXY_apply {ι κ : Type*} (N : ℕ)
    (X : Fin N → EuclideanSpace ℝ ι) (Y : Fin N → EuclideanSpace ℝ κ) (a : ι) (b : κ) :
    empCovXY N X Y a b =
      ((N : ℝ)⁻¹) * ∑ i : Fin N, (X i a - empMean N X a) * (Y i b - empMean N Y b) := by
  rw [empCovXY, empCrossCov_apply]

end EnKF

/-! ### 5. Feedback Particle Filter Asymptotic Functionals -/

section FPF

variable {E : Type*} [NormedAddCommGroup E]

/-- Continuous-time FPF potential ansatz `f(x; y) = (1/2) ‖x‖^2 + ϕ(x) y + ψ(x) Δt`
(`eq:f-FPF`, lines 571–574). -/
@[expose] def fpfPotential (ϕ ψ : E → ℝ) (dt : ℝ) (x : E) (y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + ϕ x * y + ψ x * dt

/-- Definitional unfolding of `fpfPotential`. -/
theorem fpfPotential_def (ϕ ψ : E → ℝ) (dt : ℝ) (x : E) (y : ℝ) :
    fpfPotential ϕ ψ dt x y = (1 / 2 : ℝ) * ‖x‖ ^ 2 + ϕ x * y + ψ x * dt := by rw [fpfPotential]

/-- Discrete-time FPF transport map `x + y • ∇ϕ(x) + Δt • ∇ψ(x)` (`eq:dX`, lines 576–578). -/
def fpfUpdateMap [InnerProductSpace ℝ E] [CompleteSpace E]
    (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) : E :=
  x + y • gradient ϕ x + dt • gradient ψ x

/-- Definitional unfolding of `fpfUpdateMap`. -/
theorem fpfUpdateMap_def [InnerProductSpace ℝ E] [CompleteSpace E]
    (ϕ ψ : E → ℝ) (x : E) (y dt : ℝ) :
    fpfUpdateMap ϕ ψ x y dt = x + y • gradient ϕ x + dt • gradient ψ x := by rw [fpfUpdateMap]

/-- First-order FPF variational functional
`J_1(ϕ) = 𝔼[(σ_w^2 / 2) ‖∇ϕ(X)‖^2 - ϕ(X)(h(X) - ĥ)]` (`eq:J-FPF`, line 594). -/
def fpfJ1 [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ : E → ℝ) (σw : ℝ) : ℝ :=
  ∫ x, ((σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 - ϕ x * (h x - ∫ z, h z ∂μ)) ∂μ

/-- Definitional unfolding of `fpfJ1`. -/
theorem fpfJ1_def [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ : E → ℝ) (σw : ℝ) :
    fpfJ1 μ h ϕ σw =
      ∫ x, ((σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 -
        ϕ x * (h x - ∫ z, h z ∂μ)) ∂μ := by rw [fpfJ1]

/-- FPF drift vector field `v = -((h + ĥ)/2) ∇ϕ + (σ_w^2/2) ∇^2 ϕ ∇ϕ` (`eq:J-FPF`, line 596). -/
def fpfDriftTarget [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ : E → ℝ) (σw : ℝ) (x : E) : E :=
  -((h x + ∫ z, h z ∂μ) / 2) • gradient ϕ x +
    (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)

/-- Definitional unfolding of `fpfDriftTarget`. -/
theorem fpfDriftTarget_def [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ : E → ℝ) (σw : ℝ) (x : E) :
    fpfDriftTarget μ h ϕ σw x =
      -((h x + ∫ z, h z ∂μ) / 2) • gradient ϕ x +
        (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x) := by rw [fpfDriftTarget]

/-- General Euler–Lagrange FPF drift vector field for a smooth positive density `p`, prior to
substituting the weighted Poisson equation. -/
def fpfGeneralDriftTarget [InnerProductSpace ℝ E] [CompleteSpace E]
    (p h ϕ : E → ℝ) (σw : ℝ) (x : E) : E :=
  -(h x + (σw ^ 2 / 2) *
    (LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x)) •
      gradient ϕ x +
    (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x)

/-- Definitional unfolding of `fpfGeneralDriftTarget`. -/
theorem fpfGeneralDriftTarget_def [InnerProductSpace ℝ E] [CompleteSpace E]
    (p h ϕ : E → ℝ) (σw : ℝ) (x : E) :
    fpfGeneralDriftTarget p h ϕ σw x =
      -(h x + (σw ^ 2 / 2) *
        (LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x)) •
          gradient ϕ x +
        (σw ^ 2 / 2) • fderiv ℝ (gradient ϕ) x (gradient ϕ x) := by rw [fpfGeneralDriftTarget]

/-- Second-order FPF excess functional `(1/2) 𝔼[‖∇ψ(X) - v(X)‖^2]` (`eq:J-FPF`, line 595). -/
def fpfJ2Excess [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ ψ : E → ℝ) (σw : ℝ) : ℝ :=
  ∫ x, (1 / 2 : ℝ) * ‖gradient ψ x - fpfDriftTarget μ h ϕ σw x‖ ^ 2 ∂μ

/-- Definitional unfolding of `fpfJ2Excess`. -/
theorem fpfJ2Excess_def [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    (μ : Measure E) (h ϕ ψ : E → ℝ) (σw : ℝ) :
    fpfJ2Excess μ h ϕ ψ σw =
      ∫ x, (1 / 2 : ℝ) * ‖gradient ψ x - fpfDriftTarget μ h ϕ σw x‖ ^ 2 ∂μ := by rw [fpfJ2Excess]

/-- Weighted Poisson equation `-(1 / p(x)) ∇·(p(x) ∇ϕ(x)) = (1 / σ_w^2) (h(x) - ĥ)`
(`main.tex` line 606). -/
@[expose] def SolvesWeightedPoisson [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (p h ϕ : E → ℝ) (σw : ℝ) : Prop :=
  ∀ x, p x ≠ 0 →
    -(LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) =
      (1 / σw ^ 2) * (h x - ∫ z, h z ∂μ)

/-- Definitional unfolding of `SolvesWeightedPoisson`. -/
theorem solvesWeightedPoisson_def [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] (μ : Measure E) (p h ϕ : E → ℝ) (σw : ℝ) :
    SolvesWeightedPoisson μ p h ϕ σw =
      (∀ x, p x ≠ 0 →
        -(LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) =
          (1 / σw ^ 2) * (h x - ∫ z, h z ∂μ)) := rfl

/-- Logical characterization of `SolvesWeightedPoisson`. -/
@[simp, grind =]
theorem solvesWeightedPoisson_iff [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] {μ : Measure E} {p h ϕ : E → ℝ} {σw : ℝ} :
    SolvesWeightedPoisson μ p h ϕ σw ↔
      ∀ x, p x ≠ 0 →
        -(LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) / p x) =
          (1 / σw ^ 2) * (h x - ∫ z, h z ∂μ) := Iff.rfl

end FPF

end Papers.arxiv_2203_11869
