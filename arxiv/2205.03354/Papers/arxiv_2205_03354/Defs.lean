module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Mishra, David Salac, Matthew G.
   Knepley, "On the order of accuracy for finite difference approximations of partial
   differential equations using stencil composition", arXiv:2205.03354,
   https://arxiv.org/abs/2205.03354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for Finite-Difference Stencil Composition

This module defines the core discrete lattice stencils, stencil composition (convolution),
re-targeting, formal Taylor-series representations `(T, β)`, accuracy-order predicates, and
standard 1D and 2D finite-difference stencils from Mishra, Salac, and Knepley
(`arXiv:2205.03354`, Sections 2–4).

## Main declarations

* `Papers.«arxiv-2205.03354».Stencil1D`, `Papers.«arxiv-2205.03354».StencilND`: discrete
  finitely supported finite-difference stencils on regular 1D and `d`-dimensional lattices.
* `Papers.«arxiv-2205.03354».apply1D`, `Papers.«arxiv-2205.03354».applyND`: evaluation of a
  stencil with lattice spacing `h` on functions `ℝ → ℝ` and `(Fin d → ℝ) → ℝ`.
* `Papers.«arxiv-2205.03354».comp1D`, `Papers.«arxiv-2205.03354».compND`,
  `Papers.«arxiv-2205.03354».outerProduct`: stencil composition and multidimensional outer
  product.
* `Papers.«arxiv-2205.03354».rawTaylor1D`, `Papers.«arxiv-2205.03354».taylorSeries1D`,
  `Papers.«arxiv-2205.03354».rawTaylorND`, `Papers.«arxiv-2205.03354».taylorSeriesND`:
  formal Taylor-series representations `(T, β)`.
* `Papers.«arxiv-2205.03354».IsConsistent1D`, `Papers.«arxiv-2205.03354».HasAccuracyOrder1D`,
  `Papers.«arxiv-2205.03354».leadingErrorCoeff1D`, `Papers.«arxiv-2205.03354».IsConsistentND`,
  `Papers.«arxiv-2205.03354».HasAccuracyOrderND`: consistency and order-of-accuracy rules.
* `Papers.«arxiv-2205.03354».retarget1D`, `Papers.«arxiv-2205.03354».retargetND`: stencil
  re-targeting operators.
* Canonical stencils: `idStencil1D`, `forwardDiff1`, `backwardDiff1`, `centeredDiff1_2`,
  `centeredDiff1_4`, `forwardDiff2_1`, `centeredDiff2_2`, `centeredDiff2_4`,
  `laplacian2DStencil`, `biharmonic2DStencil`.

## Source correspondence

`main.tex` (`arXiv:2205.03354`):
* Section 2.1 (`\label{sec:FDS}`, Definition at lines 150–157, `\label{def:StencilRules}` at
  lines 165–174): `Stencil1D`, `apply1D`, `rawTaylor1D`, `taylorSeries1D`, `IsConsistent1D`,
  `HasAccuracyOrder1D`, `leadingErrorCoeff1D`, `centeredDiff1_2`, `centeredDiff2_2`.
* Section 2.2 (`\label{sec:composition}`, lines 236–475): `comp1D`, `retarget1D`,
  `centeredDiff1_4`, `forwardDiff1`, `backwardDiff1`, `forwardDiff2_1`.
* Section 2.3 (`\label{sec:2dcomp}`, lines 533–596): `StencilND`, `applyND`, `compND`,
  `outerProduct`, `rawTaylorND`, `taylorSeriesND`, `IsConsistentND`, `HasAccuracyOrderND`.
* Section 3.3 & Section 4.6 (`\label{sec:biharmonic}`, lines 940–961): `laplacian2DStencil`,
  `biharmonic2DStencil`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2205_03354

/-! ### 1. Discrete 1D Stencils, Evaluation, and Composition -/

/-- A one-dimensional discrete finite-difference stencil on a regular lattice, given by
finitely supported dimensionless weights `weights : ℤ →₀ ℝ` at integer offsets and a nominal
derivative order `derivOrder : ℕ` (so grid weights scale as `h ^ (-derivOrder)`). -/
@[ext]
structure Stencil1D where
  /-- Dimensionless weights indexed by integer lattice shifts `u ∈ ℤ`. -/
  weights : ℤ →₀ ℝ
  /-- Nominal derivative order `p` approximated by the stencil. -/
  derivOrder : ℕ

/-- Discrete evaluation of a 1D stencil `S` with lattice spacing `h : ℝ` on `f : ℝ → ℝ` at `x₀`:
`h ^ (-(S.derivOrder : ℤ)) * ∑ u ∈ S.weights.support, S.weights u * f (x₀ + u * h)`. -/
noncomputable def apply1D (S : Stencil1D) (h : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  h ^ (-(S.derivOrder : ℤ)) *
    ∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h)

theorem apply1D_def (S : Stencil1D) (h : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) :
    apply1D S h f x₀ =
      h ^ (-(S.derivOrder : ℤ)) *
        ∑ u ∈ S.weights.support, S.weights u * f (x₀ + (u : ℝ) * h) := by
  unfold apply1D; rfl

/-- Composition `B(A)` of two 1D stencils: the outer stencil `B` applied to the inner stencil
`A` produces the convolution of their lattice weights with derivative order
`B.derivOrder + A.derivOrder`. -/
@[expose] noncomputable def comp1D (B A : Stencil1D) : Stencil1D where
  weights :=
    (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff
  derivOrder := B.derivOrder + A.derivOrder

theorem comp1D_weights_def (B A : Stencil1D) :
    (comp1D B A).weights =
      (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff :=
  rfl

@[simp]
theorem comp1D_derivOrder (B A : Stencil1D) :
    (comp1D B A).derivOrder = B.derivOrder + A.derivOrder :=
  rfl

/-- Re-targeting a 1D stencil by a lattice offset `δ : ℤ` (evaluating at `y₀ = x₀ + δ * h`
instead of `x₀`). -/
@[expose] noncomputable def retarget1D (S : Stencil1D) (δ : ℤ) : Stencil1D where
  weights := S.weights.mapDomain (· + δ)
  derivOrder := S.derivOrder

@[simp]
theorem retarget1D_weights (S : Stencil1D) (δ : ℤ) :
    (retarget1D S δ).weights = S.weights.mapDomain (· + δ) :=
  rfl

@[simp]
theorem retarget1D_derivOrder (S : Stencil1D) (δ : ℤ) :
    (retarget1D S δ).derivOrder = S.derivOrder :=
  rfl

/-! ### 2. Formal Taylor-Series Representation `(T, β)` and Accuracy Order in 1D -/

/-- Raw exponential generating series `∑_u w(u) ∑_n (u^n / n!) X^n` of a 1D stencil `S` in
`PowerSeries ℝ`. -/
@[expose] noncomputable def rawTaylor1D (S : Stencil1D) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    ∑ u ∈ S.weights.support, S.weights u * ((u : ℝ) ^ n / (n.factorial : ℝ))

@[simp]
theorem coeff_rawTaylor1D (S : Stencil1D) (n : ℕ) :
    PowerSeries.coeff n (rawTaylor1D S) =
      ∑ u ∈ S.weights.support, S.weights u * ((u : ℝ) ^ n / (n.factorial : ℝ)) := by
  simp [rawTaylor1D]

/-- Derivative-shifted Taylor-series vector `T` of a 1D stencil `S` of nominal derivative
order `p = S.derivOrder`: `T_α = coeff (p + α) (rawTaylor1D S)`. -/
@[expose] noncomputable def taylorSeries1D (S : Stencil1D) : PowerSeries ℝ :=
  PowerSeries.mk fun α ↦ PowerSeries.coeff (S.derivOrder + α) (rawTaylor1D S)

@[simp]
theorem coeff_taylorSeries1D (S : Stencil1D) (α : ℕ) :
    PowerSeries.coeff α (taylorSeries1D S) =
      PowerSeries.coeff (S.derivOrder + α) (rawTaylor1D S) := by
  simp [taylorSeries1D]

/-- Consistency of a 1D stencil `S` with derivative order `S.derivOrder`: all Taylor
coefficients of order `< S.derivOrder` vanish, and the `S.derivOrder`-th coefficient equals `1`.
-/
def IsConsistent1D (S : Stencil1D) : Prop :=
  (∀ k < S.derivOrder, PowerSeries.coeff k (rawTaylor1D S) = 0) ∧
    PowerSeries.coeff S.derivOrder (rawTaylor1D S) = 1

theorem isConsistent1D_iff (S : Stencil1D) :
    IsConsistent1D S ↔
      (∀ k < S.derivOrder, PowerSeries.coeff k (rawTaylor1D S) = 0) ∧
        PowerSeries.coeff S.derivOrder (rawTaylor1D S) = 1 := by
  unfold IsConsistent1D; exact Iff.rfl

/-- Definition (`\label{def:StencilRules}`): a shifted Taylor series `T : PowerSeries ℝ` has
order of accuracy `q` (`1 ≤ q`) iff `T_0 = 1`, `T_k = 0` for all `1 ≤ k < q`, and `T_q ≠ 0`.
-/
def HasAccuracyOrder1D (T : PowerSeries ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ PowerSeries.coeff 0 T = 1 ∧ (∀ k, 1 ≤ k → k < q → PowerSeries.coeff k T = 0) ∧
    PowerSeries.coeff q T ≠ 0

theorem hasAccuracyOrder1D_iff (T : PowerSeries ℝ) (q : ℕ) :
    HasAccuracyOrder1D T q ↔
      1 ≤ q ∧ PowerSeries.coeff 0 T = 1 ∧
        (∀ k, 1 ≤ k → k < q → PowerSeries.coeff k T = 0) ∧ PowerSeries.coeff q T ≠ 0 := by
  unfold HasAccuracyOrder1D; exact Iff.rfl

/-- Leading-order error coefficient `t_q` associated with order of accuracy `q`. -/
@[expose] noncomputable def leadingErrorCoeff1D (T : PowerSeries ℝ) (q : ℕ) : ℝ :=
  PowerSeries.coeff q T

@[simp]
theorem leadingErrorCoeff1D_apply (T : PowerSeries ℝ) (q : ℕ) :
    leadingErrorCoeff1D T q = PowerSeries.coeff q T :=
  rfl

/-! ### 3. Higher-Dimensional Discrete Stencils, Composition, and Outer Product -/

/-- A `d`-dimensional discrete finite-difference stencil on a regular Cartesian lattice
`Fin d → ℤ`, with dimensionless weights `weights : (Fin d → ℤ) →₀ ℝ` and multi-index
derivative order `derivOrder : Fin d → ℕ`. -/
@[ext]
structure StencilND (d : ℕ) where
  /-- Dimensionless weights indexed by integer lattice offsets `u : Fin d → ℤ`. -/
  weights : (Fin d → ℤ) →₀ ℝ
  /-- Multi-index derivative order `(p_1, ..., p_d)` approximated by the stencil. -/
  derivOrder : Fin d → ℕ

/-- Discrete evaluation of a `d`-dimensional stencil `S` with anisotropic lattice spacing
`h : Fin d → ℝ` on `f : (Fin d → ℝ) → ℝ` at `x₀`. -/
noncomputable def applyND {d : ℕ} (S : StencilND d) (h : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) : ℝ :=
  (∏ i : Fin d, h i ^ (-(S.derivOrder i : ℤ))) *
    ∑ u ∈ S.weights.support, S.weights u * f (fun i ↦ x₀ i + (u i : ℝ) * h i)

theorem applyND_def {d : ℕ} (S : StencilND d) (h : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    applyND S h f x₀ =
      (∏ i : Fin d, h i ^ (-(S.derivOrder i : ℤ))) *
        ∑ u ∈ S.weights.support, S.weights u * f (fun i ↦ x₀ i + (u i : ℝ) * h i) := by
  unfold applyND; rfl

/-- Composition `B(A)` of two `d`-dimensional stencils via lattice convolution and multi-index
derivative-order addition. -/
@[expose] noncomputable def compND {d : ℕ} (B A : StencilND d) : StencilND d where
  weights :=
    (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff
  derivOrder := B.derivOrder + A.derivOrder

theorem compND_weights_def {d : ℕ} (B A : StencilND d) :
    (compND B A).weights =
      (AddMonoidAlgebra.ofCoeff B.weights * AddMonoidAlgebra.ofCoeff A.weights).coeff :=
  rfl

@[simp]
theorem compND_derivOrder {d : ℕ} (B A : StencilND d) :
    (compND B A).derivOrder = B.derivOrder + A.derivOrder :=
  rfl

/-- Re-targeting a `d`-dimensional stencil by a lattice offset `δ : Fin d → ℤ`. -/
@[expose] noncomputable def retargetND {d : ℕ} (S : StencilND d) (δ : Fin d → ℤ) : StencilND d where
  weights := S.weights.mapDomain (· + δ)
  derivOrder := S.derivOrder

@[simp]
theorem retargetND_weights {d : ℕ} (S : StencilND d) (δ : Fin d → ℤ) :
    (retargetND S δ).weights = S.weights.mapDomain (· + δ) :=
  rfl

@[simp]
theorem retargetND_derivOrder {d : ℕ} (S : StencilND d) (δ : Fin d → ℤ) :
    (retargetND S δ).derivOrder = S.derivOrder :=
  rfl

/-- Outer product of two 1D stencils `Sx` (in `x`) and `Sy` (in `y`) forming a 2D stencil
approximating the mixed partial derivative `(Sx.derivOrder, Sy.derivOrder)`. -/
@[expose] noncomputable def outerProduct (Sx Sy : Stencil1D) : StencilND 2 where
  weights :=
    Sx.weights.sum fun u wu ↦
      Sy.weights.sum fun v wv ↦
        Finsupp.single (![u, v]) (wu * wv)
  derivOrder := ![Sx.derivOrder, Sy.derivOrder]

@[simp]
theorem outerProduct_weights (Sx Sy : Stencil1D) :
    (outerProduct Sx Sy).weights =
      Sx.weights.sum fun u wu ↦
        Sy.weights.sum fun v wv ↦
          Finsupp.single (![u, v]) (wu * wv) :=
  rfl

@[simp]
theorem outerProduct_derivOrder (Sx Sy : Stencil1D) :
    (outerProduct Sx Sy).derivOrder = ![Sx.derivOrder, Sy.derivOrder] :=
  rfl

/-- Raw multivariate exponential generating series of a `d`-dimensional stencil `S` in
`MvPowerSeries (Fin d) ℝ`. -/
@[expose] noncomputable def rawTaylorND {d : ℕ} (S : StencilND d) : MvPowerSeries (Fin d) ℝ :=
  fun α ↦
    ∑ u ∈ S.weights.support,
      S.weights u * ∏ i : Fin d, ((u i : ℝ) ^ (α i) / ((α i).factorial : ℝ))

@[simp]
theorem coeff_rawTaylorND {d : ℕ} (S : StencilND d) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (rawTaylorND S) =
      ∑ u ∈ S.weights.support,
        S.weights u * ∏ i : Fin d, ((u i : ℝ) ^ (α i) / ((α i).factorial : ℝ)) :=
  rfl

/-- Multi-index derivative-shifted Taylor series `T` of a `d`-dimensional stencil `S`. -/
@[expose] noncomputable def taylorSeriesND {d : ℕ} (S : StencilND d) : MvPowerSeries (Fin d) ℝ :=
  fun α ↦ MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm S.derivOrder + α) (rawTaylorND S)

@[simp]
theorem coeff_taylorSeriesND {d : ℕ} (S : StencilND d) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (taylorSeriesND S) =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm S.derivOrder + α) (rawTaylorND S) :=
  rfl

/-- Multi-index consistency of a `d`-dimensional stencil `S`: all coefficients strictly below
`S.derivOrder` in the product order vanish, and the `S.derivOrder` coefficient equals `1`. -/
def IsConsistentND {d : ℕ} (S : StencilND d) : Prop :=
  (∀ α : Fin d →₀ ℕ,
      (∃ i : Fin d, α i < S.derivOrder i) → MvPowerSeries.coeff α (rawTaylorND S) = 0) ∧
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm S.derivOrder) (rawTaylorND S) = 1

theorem isConsistentND_iff {d : ℕ} (S : StencilND d) :
    IsConsistentND S ↔
      (∀ α : Fin d →₀ ℕ,
          (∃ i : Fin d, α i < S.derivOrder i) → MvPowerSeries.coeff α (rawTaylorND S) = 0) ∧
        MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm S.derivOrder) (rawTaylorND S) = 1 := by
  unfold IsConsistentND; exact Iff.rfl

/-- Total-degree order of accuracy `q` for a multivariate shifted Taylor series `T`. -/
def HasAccuracyOrderND {d : ℕ} (T : MvPowerSeries (Fin d) ℝ) (q : ℕ) : Prop :=
  1 ≤ q ∧ MvPowerSeries.coeff 0 T = 1 ∧
    (∀ α : Fin d →₀ ℕ, 1 ≤ α.sum (fun _ k ↦ k) → α.sum (fun _ k ↦ k) < q →
      MvPowerSeries.coeff α T = 0) ∧
    ∃ α : Fin d →₀ ℕ, α.sum (fun _ k ↦ k) = q ∧ MvPowerSeries.coeff α T ≠ 0

theorem hasAccuracyOrderND_iff {d : ℕ} (T : MvPowerSeries (Fin d) ℝ) (q : ℕ) :
    HasAccuracyOrderND T q ↔
      1 ≤ q ∧ MvPowerSeries.coeff 0 T = 1 ∧
        (∀ α : Fin d →₀ ℕ, 1 ≤ α.sum (fun _ k ↦ k) → α.sum (fun _ k ↦ k) < q →
          MvPowerSeries.coeff α T = 0) ∧
        ∃ α : Fin d →₀ ℕ, α.sum (fun _ k ↦ k) = q ∧ MvPowerSeries.coeff α T ≠ 0 := by
  unfold HasAccuracyOrderND; exact Iff.rfl

/-! ### 4. Standard Finite-Difference Stencils from the Paper -/

/-- Identity (point-evaluation) 1D stencil `f(x₀)` of derivative order `0`. -/
@[expose] noncomputable def idStencil1D : Stencil1D where
  weights := Finsupp.single 0 1
  derivOrder := 0

theorem idStencil1D_weights_def : idStencil1D.weights = Finsupp.single 0 1 := by
  unfold idStencil1D; rfl

@[simp]
theorem idStencil1D_derivOrder : idStencil1D.derivOrder = 0 := by
  unfold idStencil1D; rfl

/-- First-order forward first-derivative stencil `(f(x₁) - f(x₀)) / h`. -/
@[expose] noncomputable def forwardDiff1 : Stencil1D where
  weights := Finsupp.single 1 1 + Finsupp.single 0 (-1)
  derivOrder := 1

theorem forwardDiff1_weights_def :
    forwardDiff1.weights = Finsupp.single 1 1 + Finsupp.single 0 (-1) := by
  unfold forwardDiff1; rfl

@[simp]
theorem forwardDiff1_derivOrder : forwardDiff1.derivOrder = 1 := by
  unfold forwardDiff1; rfl

/-- First-order backward first-derivative stencil `(f(x₀) - f(x_{-1})) / h`. -/
@[expose] noncomputable def backwardDiff1 : Stencil1D where
  weights := Finsupp.single 0 1 + Finsupp.single (-1) (-1)
  derivOrder := 1

theorem backwardDiff1_weights_def :
    backwardDiff1.weights = Finsupp.single 0 1 + Finsupp.single (-1) (-1) := by
  unfold backwardDiff1; rfl

@[simp]
theorem backwardDiff1_derivOrder : backwardDiff1.derivOrder = 1 := by
  unfold backwardDiff1; rfl

/-- Second-order centered first-derivative stencil `(f(x₁) - f(x_{-1})) / (2h)`. -/
@[expose] noncomputable def centeredDiff1_2 : Stencil1D where
  weights := Finsupp.single 1 (1 / 2) + Finsupp.single (-1) (-1 / 2)
  derivOrder := 1

theorem centeredDiff1_2_weights_def :
    centeredDiff1_2.weights = Finsupp.single 1 (1 / 2) + Finsupp.single (-1) (-1 / 2) := by
  unfold centeredDiff1_2; rfl

@[simp]
theorem centeredDiff1_2_derivOrder : centeredDiff1_2.derivOrder = 1 := by
  unfold centeredDiff1_2; rfl

/-- Fourth-order centered first-derivative stencil
`(-f(x₂) + 8 f(x₁) - 8 f(x_{-1}) + f(x_{-2})) / (12h)`. -/
@[expose] noncomputable def centeredDiff1_4 : Stencil1D where
  weights :=
    Finsupp.single 2 (-1 / 12) + Finsupp.single 1 (8 / 12) +
      Finsupp.single (-1) (-8 / 12) + Finsupp.single (-2) (1 / 12)
  derivOrder := 1

theorem centeredDiff1_4_weights_def :
    centeredDiff1_4.weights =
      Finsupp.single 2 (-1 / 12) + Finsupp.single 1 (8 / 12) +
        Finsupp.single (-1) (-8 / 12) + Finsupp.single (-2) (1 / 12) := by
  unfold centeredDiff1_4; rfl

@[simp]
theorem centeredDiff1_4_derivOrder : centeredDiff1_4.derivOrder = 1 := by
  unfold centeredDiff1_4; rfl

/-- First-order forward second-derivative stencil `(f(x₂) - 2 f(x₁) + f(x₀)) / h²`. -/
@[expose] noncomputable def forwardDiff2_1 : Stencil1D where
  weights := Finsupp.single 2 1 + Finsupp.single 1 (-2) + Finsupp.single 0 1
  derivOrder := 2

theorem forwardDiff2_1_weights_def :
    forwardDiff2_1.weights = Finsupp.single 2 1 + Finsupp.single 1 (-2) + Finsupp.single 0 1 := by
  unfold forwardDiff2_1; rfl

@[simp]
theorem forwardDiff2_1_derivOrder : forwardDiff2_1.derivOrder = 2 := by
  unfold forwardDiff2_1; rfl

/-- Second-order centered second-derivative stencil `(f(x₁) - 2 f(x₀) + f(x_{-1})) / h²`. -/
@[expose] noncomputable def centeredDiff2_2 : Stencil1D where
  weights := Finsupp.single 1 1 + Finsupp.single 0 (-2) + Finsupp.single (-1) 1
  derivOrder := 2

theorem centeredDiff2_2_weights_def :
    centeredDiff2_2.weights =
      Finsupp.single 1 1 + Finsupp.single 0 (-2) + Finsupp.single (-1) 1 := by
  unfold centeredDiff2_2; rfl

@[simp]
theorem centeredDiff2_2_derivOrder : centeredDiff2_2.derivOrder = 2 := by
  unfold centeredDiff2_2; rfl

/-- Fourth-order centered second-derivative stencil
`(-f(x₂) + 16 f(x₁) - 30 f(x₀) + 16 f(x_{-1}) - f(x_{-2})) / (12h²)`. -/
@[expose] noncomputable def centeredDiff2_4 : Stencil1D where
  weights :=
    Finsupp.single 2 (-1 / 12) + Finsupp.single 1 (16 / 12) + Finsupp.single 0 (-30 / 12) +
      Finsupp.single (-1) (16 / 12) + Finsupp.single (-2) (-1 / 12)
  derivOrder := 2

theorem centeredDiff2_4_weights_def :
    centeredDiff2_4.weights =
      Finsupp.single 2 (-1 / 12) + Finsupp.single 1 (16 / 12) + Finsupp.single 0 (-30 / 12) +
        Finsupp.single (-1) (16 / 12) + Finsupp.single (-2) (-1 / 12) := by
  unfold centeredDiff2_4; rfl

@[simp]
theorem centeredDiff2_4_derivOrder : centeredDiff2_4.derivOrder = 2 := by
  unfold centeredDiff2_4; rfl

/-- Standard 5-point 2D Laplacian stencil `Δ_h` (Section 4.6, eq. (942)).

Note on `StencilND` representation: `StencilND 2` models a single mixed partial derivative
`(p_0, p_1)` whose `applyND` scales by `h₀ ^ (-p₀) * h₁ ^ (-p₁)` and whose `IsConsistentND`
checks a single multi-index target, whereas the Laplacian `Δ = ∂_x² + ∂_y²` is a sum of two
second-order derivatives. Here `derivOrder := ![2, 2]` is a nominal placeholder used solely to
record the 2D lattice weight convolution (`compND_laplacian2DStencil`), which causes `applyND` to
scale by `h⁻⁴` rather than `h⁻²` and makes `IsConsistentND` inapplicable; the matrix PDE
operators in `CahnHilliardAndErrata.lean` do not use this definition. -/
@[expose] noncomputable def laplacian2DStencil : StencilND 2 where
  weights :=
    Finsupp.single ![0, 0] (-4) +
      Finsupp.single ![1, 0] 1 + Finsupp.single ![-1, 0] 1 +
      Finsupp.single ![0, 1] 1 + Finsupp.single ![0, -1] 1
  derivOrder := ![2, 2]

theorem laplacian2DStencil_weights_def :
    laplacian2DStencil.weights =
      Finsupp.single ![0, 0] (-4) +
        Finsupp.single ![1, 0] 1 + Finsupp.single ![-1, 0] 1 +
        Finsupp.single ![0, 1] 1 + Finsupp.single ![0, -1] 1 := by
  unfold laplacian2DStencil; rfl

@[simp]
theorem laplacian2DStencil_derivOrder : laplacian2DStencil.derivOrder = ![2, 2] := by
  unfold laplacian2DStencil; rfl

/-- Standard 13-point 2D bi-Laplacian stencil `Δ_h²` obtained by composing `laplacian2DStencil`
with itself (Section 4.6, eq. (952)).

Note on `StencilND` representation: as with `laplacian2DStencil`, `derivOrder := ![4, 4]` is a
nominal placeholder for the 2D weight-convolution identity `compND_laplacian2DStencil` (since
`Δ² = ∂_x⁴ + 2 ∂_x² ∂_y² + ∂_y⁴` is a sum of fourth-order derivatives rather than a single mixed
partial), which causes `applyND` to scale by `h⁻⁸` rather than `h⁻⁴` and makes `IsConsistentND`
inapplicable. -/
@[expose] noncomputable def biharmonic2DStencil : StencilND 2 where
  weights :=
    Finsupp.single ![0, 0] 20 +
      Finsupp.single ![1, 0] (-8) + Finsupp.single ![-1, 0] (-8) +
      Finsupp.single ![0, 1] (-8) + Finsupp.single ![0, -1] (-8) +
      Finsupp.single ![2, 0] 1 + Finsupp.single ![-2, 0] 1 +
      Finsupp.single ![0, 2] 1 + Finsupp.single ![0, -2] 1 +
      Finsupp.single ![1, 1] 2 + Finsupp.single ![-1, 1] 2 +
      Finsupp.single ![1, -1] 2 + Finsupp.single ![-1, -1] 2
  derivOrder := ![4, 4]

theorem biharmonic2DStencil_weights_def :
    biharmonic2DStencil.weights =
      Finsupp.single ![0, 0] 20 +
        Finsupp.single ![1, 0] (-8) + Finsupp.single ![-1, 0] (-8) +
        Finsupp.single ![0, 1] (-8) + Finsupp.single ![0, -1] (-8) +
        Finsupp.single ![2, 0] 1 + Finsupp.single ![-2, 0] 1 +
        Finsupp.single ![0, 2] 1 + Finsupp.single ![0, -2] 1 +
        Finsupp.single ![1, 1] 2 + Finsupp.single ![-1, 1] 2 +
        Finsupp.single ![1, -1] 2 + Finsupp.single ![-1, -1] 2 := by
  unfold biharmonic2DStencil; rfl

@[simp]
theorem biharmonic2DStencil_derivOrder : biharmonic2DStencil.derivOrder = ![4, 4] := by
  unfold biharmonic2DStencil; rfl

end Papers.arxiv_2205_03354
