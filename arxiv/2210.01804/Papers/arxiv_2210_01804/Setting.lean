/-
Copyright 2026 Google LLC
SPDX-License-Identifier: Apache-2.0

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arzu Ahmadova, Nazim I. Mahmudov,
   "Mean-field type discrete stochastic linear quadratic optimal control problems",
   arXiv:2210.01804 (v1), https://arxiv.org/abs/2210.01804. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.MeasureTheory.Function.L2Space

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Stochastic Setting and Mean-Field Discrete Linear-Quadratic Problem Formulation

Probabilistic, algebraic, and control-theoretic framework for discrete-time mean-field stochastic
linear-quadratic optimal control on canonical `EuclideanSpace`, `Matrix`, `Filtration`, and
`MeasureTheory` carriers (`arXiv:2210.01804v1`):

- Symmetric bilinear and quadratic forms `symmBilinForm` ($A[y_1, y_2] = y_1^{\intercal} A y_2$)
  and `symmQuadForm` ($A[y]^2 = y^{\intercal} A y$) on `EuclideanSpace ℝ (Fin n)`.
- Discrete time grid `timeGrid`, noise increments `noiseIncrement`, generated forward filtration
  `generatedFiltration`, future increment $\sigma$-fields `futureSigmaField`, independence of
  $\mathfrak{F}_k$ and $\widehat{\mathfrak{F}}_k$, coordinate independence `(wi)`, martingale
  difference and conditional moment conditions `(wii)`, perturbation operator `controlPerturbation`,
  $\mathbb{F}$-predictability `IsPredictable`, and square-integrable filtered spaces `InFilteredL2`.
- Controlled mean-field linear stochastic difference equation `stateTrajectory`, quadratic cost
  functionals `costFunctional` and `extendedCostFunctional`, weighting positivity condition
  `AssumptionJ`, and Problem `(MF-LQ)` optimality predicate `IsOptimalControl`.

## Main declarations

- `Papers.arxiv_2210_01804.symmBilinForm`, `Papers.arxiv_2210_01804.symmQuadForm`.
- `Papers.arxiv_2210_01804.timeGrid`, `Papers.arxiv_2210_01804.noiseIncrement`,
  `Papers.arxiv_2210_01804.generatedSigmaField`, `Papers.arxiv_2210_01804.generatedFiltration`,
  `Papers.arxiv_2210_01804.futureSigmaField`,
  `Papers.arxiv_2210_01804.indep_generatedFiltration_futureSigmaField`.
- `Papers.arxiv_2210_01804.IsCoordIndepNoise`,
  `Papers.arxiv_2210_01804.IsMartingaleDiffNoise`,
  `Papers.arxiv_2210_01804.IsScalarNoiseSequence`,
  `Papers.arxiv_2210_01804.controlPerturbation`,
  `Papers.arxiv_2210_01804.IsPredictable`,
  `Papers.arxiv_2210_01804.InFilteredL2`,
  `Papers.arxiv_2210_01804.IsAdmissibleControl`.
- `Papers.arxiv_2210_01804.stateTrajectory`,
  `Papers.arxiv_2210_01804.inFilteredL2_stateTrajectory`,
  `Papers.arxiv_2210_01804.isPredictable_stateTrajectory`,
  `Papers.arxiv_2210_01804.costFunctional`,
  `Papers.arxiv_2210_01804.extendedCostFunctional`,
  `Papers.arxiv_2210_01804.AssumptionJ`,
  `Papers.arxiv_2210_01804.IsOptimalControl`,
  `Papers.arxiv_2210_01804.IsExtendedOptimalControl`.

## Source correspondence

- `\label{secmath}`, Setting 1 (`\label{setting}`, `main.tex:69-92`): `symmBilinForm`,
  `symmQuadForm`, `timeGrid`, `noiseIncrement`, `generatedSigmaField`, `generatedFiltration`,
  `futureSigmaField`, `indep_generatedFiltration_futureSigmaField`, `IsCoordIndepNoise`,
  `IsMartingaleDiffNoise`, `covariance_of_coordIndep_and_condMoments`, `controlPerturbation`,
  `IsPredictable`, `InFilteredL2`.
- `\label{sec:6}`, state equation `\label{lq}` (`main.tex:97-108`), cost functional `\label{lq1}`
  (`main.tex:110-113`), Assumption `(J)` (`main.tex:119-123`), and Problem `(MF-LQ)`
  (`main.tex:125-132`): `IsScalarNoiseSequence`, `scalarDisturbance`,
  `isScalarNoiseSequence_scalarDisturbance`, `IsAdmissibleControl`, `stateTrajectory`,
  `costFunctional`, `extendedCostFunctional`, `AssumptionJ`, `IsOptimalControl`,
  `IsExtendedOptimalControl`.

## Formalization Notes

In `main.tex:103-104`, the prose following `\eqref{lq}` writes $A_k, B_k \in
\mathbb{R}^{n \times n}$ and $C_k, D_k \in \mathbb{R}^{n \times r}$, transposing the roles of
$B_k$ and $C_k$ relative to $x_k \in \mathbb{R}^n$, $u_k \in \mathbb{R}^r$, and the products
$B_k^{\intercal} P_{k+1} B_k \in \mathbb{R}^{r \times r}$ and $C_k^{\intercal} P_{k+1} C_k \in
\mathbb{R}^{n \times n}$ in `\eqref{ricc}`; `stateTrajectory` uses the consistent dimensions
$A_k, \overline{A}_k, C_k, \overline{C}_k \in \mathbb{R}^{n \times n}$ and
$B_k, D_k \in \mathbb{R}^{n \times r}$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2210_01804

/-! ### Euclidean bilinear and quadratic forms -/

/-- The bilinear form $A[y_1, y_2] = y_1^{\intercal} A y_2$ associated with a real $n \times n$
matrix $A$ on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def symmBilinForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  y₁.ofLp ⬝ᵥ (A *ᵥ y₂.ofLp)

theorem symmBilinForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A y₁ y₂ = y₁.ofLp ⬝ᵥ (A *ᵥ y₂.ofLp) :=
  rfl

/-- Representation of `symmBilinForm` via the Euclidean inner product and
`Matrix.toEuclideanLin`. -/
theorem symmBilinForm_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A y₁ y₂ = ⟪y₁, A.toEuclideanLin y₂⟫_ℝ := by
  rw [symmBilinForm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

@[simp]
theorem symmBilinForm_zero_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A 0 y = 0 := by
  simp [symmBilinForm_eq_inner]

@[simp]
theorem symmBilinForm_zero_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A y 0 = 0 := by
  simp [symmBilinForm_eq_inner]

@[simp]
theorem symmBilinForm_zero_matrix {n : ℕ} (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm (0 : Matrix (Fin n) (Fin n) ℝ) y₁ y₂ = 0 := by
  simp [symmBilinForm_eq_inner]

theorem symmBilinForm_add_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A (x₁ + x₂) y = symmBilinForm A x₁ y + symmBilinForm A x₂ y := by
  simp [symmBilinForm_eq_inner, inner_add_left]

theorem symmBilinForm_add_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A x (y₁ + y₂) = symmBilinForm A x y₁ + symmBilinForm A x y₂ := by
  simp [symmBilinForm_eq_inner, map_add, inner_add_right]

theorem symmBilinForm_sub_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₁ x₂ y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A (x₁ - x₂) y = symmBilinForm A x₁ y - symmBilinForm A x₂ y := by
  simp [symmBilinForm_eq_inner, inner_sub_left]

theorem symmBilinForm_sub_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A x (y₁ - y₂) = symmBilinForm A x y₁ - symmBilinForm A x y₂ := by
  simp [symmBilinForm_eq_inner, map_sub, inner_sub_right]

theorem symmBilinForm_smul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A (c • x) y = c * symmBilinForm A x y := by
  simp [symmBilinForm_eq_inner, inner_smul_left]

theorem symmBilinForm_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A x (c • y) = c * symmBilinForm A x y := by
  simp [symmBilinForm_eq_inner, map_smul, inner_smul_right]

/-- Symmetry of `symmBilinForm A` when `A` is a symmetric real matrix. -/
theorem symmBilinForm_comm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    symmBilinForm A y₁ y₂ = symmBilinForm A y₂ y₁ := by
  rw [symmBilinForm, symmBilinForm, dotProduct_comm, ← Matrix.vecMul_transpose, hA.eq,
    Matrix.dotProduct_mulVec]

/-- Adjoint identity `symmBilinForm A (M x) y = ⟪x, (Mᵀ * A) y⟫` for rectangular `M`. -/
theorem symmBilinForm_toEuclideanLin_left {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m)) :
    symmBilinForm A (M.toEuclideanLin x) y =
      ⟪x, (Mᵀ * A).toEuclideanLin y⟫_ℝ := by
  rw [symmBilinForm_eq_inner, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp [Matrix.toEuclideanLin, LinearMap.comp_apply]

/-- The quadratic form $A[y]^2 = y^{\intercal} A y$ associated with a real $n \times n$ matrix $A$
on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def symmQuadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  y.ofLp ⬝ᵥ (A *ᵥ y.ofLp)

theorem symmQuadForm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A y = y.ofLp ⬝ᵥ (A *ᵥ y.ofLp) :=
  rfl

theorem symmQuadForm_eq_symmBilinForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A y = symmBilinForm A y y :=
  rfl

theorem symmQuadForm_eq_inner {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A y = ⟪y, A.toEuclideanLin y⟫_ℝ :=
  symmBilinForm_eq_inner A y y

@[simp]
theorem symmQuadForm_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    symmQuadForm A 0 = 0 := by
  simp [symmQuadForm_eq_inner]

@[simp]
theorem symmQuadForm_zero_matrix {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm (0 : Matrix (Fin n) (Fin n) ℝ) y = 0 := by
  simp [symmQuadForm_eq_inner]

@[simp]
theorem symmQuadForm_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A (-y) = symmQuadForm A y := by
  simp [symmQuadForm_eq_inner]

theorem symmQuadForm_add_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm (A + B) y = symmQuadForm A y + symmQuadForm B y := by
  simp [symmQuadForm_eq_inner, map_add, inner_add_right]

theorem symmQuadForm_sub_matrix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm (A - B) y = symmQuadForm A y - symmQuadForm B y := by
  simp [symmQuadForm_eq_inner, map_sub, inner_sub_right]

theorem symmQuadForm_smul_matrix {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm (c • A) y = c * symmQuadForm A y := by
  simp [symmQuadForm_eq_inner, map_smul, inner_smul_right]

theorem symmQuadForm_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A (c • y) = c ^ 2 * symmQuadForm A y := by
  simp only [symmQuadForm_eq_inner, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  ring

/-- Expansion of $(x + y)^{\intercal} A (x + y)$ for a symmetric real matrix $A$. -/
theorem symmQuadForm_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A (x + y) =
      symmQuadForm A x + 2 * symmBilinForm A x y + symmQuadForm A y := by
  simp only [symmQuadForm_eq_symmBilinForm, symmBilinForm_add_left, symmBilinForm_add_right,
    symmBilinForm_comm hA y x]
  ring

/-- Expansion of $(x - y)^{\intercal} A (x - y)$ for a symmetric real matrix $A$. -/
theorem symmQuadForm_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (x y : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm A (x - y) =
      symmQuadForm A x - 2 * symmBilinForm A x y + symmQuadForm A y := by
  simp only [symmQuadForm_eq_symmBilinForm, symmBilinForm_sub_left, symmBilinForm_sub_right,
    symmBilinForm_comm hA y x]
  ring

/-- Pulling `symmQuadForm B` back along `M.toEuclideanLin` yields `symmQuadForm (Mᵀ * B * M)`. -/
theorem symmQuadForm_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    symmQuadForm B (M.toEuclideanLin x) = symmQuadForm (Mᵀ * B * M) x := by
  rw [symmQuadForm_eq_inner, symmQuadForm_eq_inner,
    Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Nonnegativity of `symmQuadForm A y` when `A` is positive semidefinite. -/
theorem symmQuadForm_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ symmQuadForm A y := by
  simpa [symmQuadForm] using hA.dotProduct_mulVec_nonneg y.ofLp

/-- Strict positivity of `symmQuadForm A y` for nonzero `y` when `A` is positive definite. -/
theorem symmQuadForm_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    0 < symmQuadForm A y := by
  have hy' : y.ofLp ≠ 0 := by
    intro h0
    exact hy (WithLp.ofLp_injective 2 h0)
  simpa [symmQuadForm] using hA.dotProduct_mulVec_pos hy'

/-- For positive definite `A`, `symmQuadForm A y = 0` holds if and only if `y = 0`. -/
theorem symmQuadForm_eq_zero_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {y : EuclideanSpace ℝ (Fin n)} :
    symmQuadForm A y = 0 ↔ y = 0 := by
  constructor
  · intro h0
    by_contra hy
    exact (symmQuadForm_pos hA hy).ne' h0
  · rintro rfl
    exact symmQuadForm_zero A

/-! ### Discrete time grid, noise increments, filtrations, and conditions `(wi)`–`(wii)` -/

/-- Uniform discrete time grid $t_k = t_0 + k h$ for step size $h$ and index $k \in \mathbb{N}$. -/
def timeGrid (t₀ h : ℝ) (k : ℕ) : ℝ :=
  t₀ + (k : ℝ) * h

theorem timeGrid_def (t₀ h : ℝ) (k : ℕ) : timeGrid t₀ h k = t₀ + (k : ℝ) * h := rfl

@[simp]
theorem timeGrid_zero (t₀ h : ℝ) : timeGrid t₀ h 0 = t₀ := by
  simp [timeGrid]

@[simp]
theorem timeGrid_succ_sub (t₀ h : ℝ) (k : ℕ) :
    timeGrid t₀ h (k + 1) - timeGrid t₀ h k = h := by
  simp only [timeGrid, Nat.cast_add, Nat.cast_one]
  ring

/-- Forward increment $w_h(t_k) = w(t_{k+1}) - w(t_k)$ of a discrete-time $\mathbb{R}^d$-valued
process $w$. -/
def noiseIncrement {Ω : Type*} {d : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  w (k + 1) ω - w k ω

theorem noiseIncrement_def {Ω : Type*} {d : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    noiseIncrement w k ω = w (k + 1) ω - w k ω :=
  rfl

@[simp]
theorem noiseIncrement_apply {Ω : Type*} {d : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) (j : Fin d) :
    noiseIncrement w k ω j = w (k + 1) ω j - w k ω j :=
  rfl

/-- Natural $\sigma$-field $\mathfrak{F}_k$ generated by $w(t_1), \ldots, w(t_k)$, with trivial
initial $\sigma$-field $\mathfrak{F}_0 = \bot = \{\emptyset, \Omega\}$. -/
@[instance_reducible]
def generatedSigmaField {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) : MeasurableSpace Ω :=
  if k = 0 then ⊥
  else ⨆ j ∈ Finset.Icc 1 k,
    MeasurableSpace.comap (fun ω ↦ (w j ω).ofLp) inferInstance

theorem generatedSigmaField_def {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    generatedSigmaField w k =
      if k = 0 then ⊥
      else ⨆ j ∈ Finset.Icc 1 k,
        MeasurableSpace.comap (fun ω ↦ (w j ω).ofLp) inferInstance :=
  rfl

@[simp]
theorem generatedSigmaField_zero {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    generatedSigmaField w 0 = ⊥ :=
  rfl

theorem generatedSigmaField_of_pos {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 0 < k) :
    generatedSigmaField w k =
      ⨆ j ∈ Finset.Icc 1 k,
        MeasurableSpace.comap (fun ω ↦ (w j ω).ofLp) inferInstance := by
  simp [generatedSigmaField, hk.ne']

theorem generatedSigmaField_mono {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    Monotone (generatedSigmaField w) := by
  intro k₁ k₂ hk
  by_cases hk₁ : k₁ = 0
  · subst hk₁
    simp
  · have hk₂ : k₂ ≠ 0 := by omega
    simp only [generatedSigmaField, hk₁, hk₂, ↓reduceIte]
    exact biSup_mono (Finset.Icc_subset_Icc_right hk)

theorem generatedSigmaField_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp)) (k : ℕ) :
    generatedSigmaField w k ≤ mΩ := by
  by_cases hk : k = 0
  · subst hk
    exact bot_le
  · simp only [generatedSigmaField, hk, ↓reduceIte, iSup_le_iff]
    intro j _
    exact measurable_iff_comap_le.mp (hw j)

/-- The filtration $\mathbb{F} = \{\mathfrak{F}_k\}_{k \in \mathbb{N}}$ generated by
$w(t_1), \ldots, w(t_k)$ with $\mathfrak{F}_0 = \bot$. -/
def generatedFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp)) :
    Filtration ℕ mΩ where
  seq := generatedSigmaField w
  mono' := generatedSigmaField_mono w
  le' := generatedSigmaField_le w hw

@[simp]
theorem generatedFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp)) (k : ℕ) :
    generatedFiltration w hw k = generatedSigmaField w k :=
  rfl

/-- Each $w(t_k)$ for $k \ge 1$ has $\mathfrak{F}_k$-measurable coordinate representation with
respect to `generatedFiltration w hw`. -/
theorem measurable_generatedFiltration_self {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp)) {k : ℕ} (hk : 1 ≤ k) :
    Measurable[generatedFiltration w hw k] (fun ω ↦ (w k ω).ofLp) := by
  have hk0 : 0 < k := by omega
  rw [measurable_iff_comap_le, generatedFiltration_apply, generatedSigmaField_of_pos w hk0]
  exact le_biSup (fun j ↦ MeasurableSpace.comap (fun ω ↦ (w j ω).ofLp) inferInstance)
    (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)

/-- Future increment $\sigma$-field $\widehat{\mathfrak{F}}_k =
\sigma\{w_h(t_{k+1}), \ldots, w_h(t_N)\}$. -/
@[instance_reducible]
def futureSigmaField {Ω : Type*} {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.Icc (k + 1) N,
    MeasurableSpace.comap (fun ω ↦ (noiseIncrement w j ω).ofLp) inferInstance

theorem futureSigmaField_def {Ω : Type*} {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    futureSigmaField N w k =
      ⨆ j ∈ Finset.Icc (k + 1) N,
        MeasurableSpace.comap (fun ω ↦ (noiseIncrement w j ω).ofLp) inferInstance :=
  rfl

theorem futureSigmaField_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp)) (k : ℕ) :
    futureSigmaField N w k ≤ mΩ := by
  simp only [futureSigmaField, iSup_le_iff]
  intro j _
  exact measurable_iff_comap_le.mp ((hw (j + 1)).sub (hw j))

private lemma telescoping_sum_noiseIncrement {Ω : Type*} {d : ℕ}
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ) (ω : Ω) :
    w m ω = w 0 ω + ∑ i ∈ Finset.range m, noiseIncrement w i ω := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih, noiseIncrement]
    abel

/-- Independence of $\mathfrak{F}_k$ and $\widehat{\mathfrak{F}}_k$ when $w(t_0)$ is deterministic
and the increments $w_h(t_0), \ldots, w_h(t_N)$ are mutually independent. -/
theorem indep_generatedFiltration_futureSigmaField {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hw : ∀ k, Measurable (fun ω ↦ (w k ω).ofLp))
    (c₀ : EuclideanSpace ℝ (Fin d)) (hw₀ : w 0 = fun _ ↦ c₀)
    (hindep : iIndepFun (fun (i : Fin (N + 1)) (ω : Ω) ↦ (noiseIncrement w i.1 ω).ofLp) P)
    {k : ℕ} (hk : k ≤ N) :
    Indep (generatedFiltration w hw k) (futureSigmaField N w k) P := by
  let mInc : Fin (N + 1) → MeasurableSpace Ω :=
    fun i ↦ MeasurableSpace.comap (fun ω ↦ (noiseIncrement w i.1 ω).ofLp) inferInstance
  have hmInc_le : ∀ i : Fin (N + 1), mInc i ≤ mΩ := fun i ↦
    measurable_iff_comap_le.mp ((hw (i.1 + 1)).sub (hw i.1))
  let S : Set (Fin (N + 1)) := {i | i.1 < k}
  let T : Set (Fin (N + 1)) := {i | k + 1 ≤ i.1}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hiS hiT
    simp only [S, T, Set.mem_ofPred_eq] at hiS hiT
    omega
  have hIndepST : Indep (⨆ i ∈ S, mInc i) (⨆ i ∈ T, mInc i) P :=
    indep_iSup_of_disjoint hmInc_le hindep hST
  have hle_left : generatedFiltration w hw k ≤ ⨆ i ∈ S, mInc i := by
    rw [generatedFiltration_apply]
    by_cases hk0 : k = 0
    · subst hk0
      exact bot_le
    · rw [generatedSigmaField_of_pos w (Nat.pos_of_ne_zero hk0)]
      refine iSup₂_le fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hwm_eq : (fun ω ↦ (w m ω).ofLp) =
          fun ω ↦ c₀.ofLp + ∑ i ∈ Finset.range m, (noiseIncrement w i ω).ofLp := by
        ext ω j
        have htel := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
          (telescoping_sum_noiseIncrement w m ω)
        simpa [hw₀] using htel
      have hmeas_sum : Measurable[⨆ i ∈ S, mInc i] (fun ω ↦ (w m ω).ofLp) := by
        rw [hwm_eq]
        refine measurable_const.add (Finset.measurable_sum (Finset.range m) fun i hi ↦ ?_)
        rw [Finset.mem_range] at hi
        have hiN : i < N + 1 := by omega
        let idx : Fin (N + 1) := ⟨i, hiN⟩
        have hidxS : idx ∈ S := by
          change i < k
          omega
        rw [measurable_iff_comap_le]
        exact le_biSup mInc hidxS
      exact measurable_iff_comap_le.mp hmeas_sum
  have hle_right : futureSigmaField N w k ≤ ⨆ i ∈ T, mInc i := by
    simp only [futureSigmaField, iSup_le_iff]
    intro j hj
    rw [Finset.mem_Icc] at hj
    let idx : Fin (N + 1) := ⟨j, by omega⟩
    have hidxT : idx ∈ T := hj.1
    exact le_biSup mInc hidxT
  rw [Indep_iff] at hIndepST ⊢
  intro t₁ t₂ ht₁ ht₂
  exact hIndepST t₁ t₂ (hle_left t₁ ht₁) (hle_right t₂ ht₂)

/-- Noise coordinate-independence condition `(wi)`: for each step $k \le N$, the scalar components
$w_h^1(t_k), \ldots, w_h^d(t_k)$ of $w_h(t_k)$ are mutually independent real random variables. -/
def IsCoordIndepNoise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (N : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k ≤ N, iIndepFun (fun (j : Fin d) (ω : Ω) ↦ noiseIncrement w k ω j) P

@[simp]
theorem isCoordIndepNoise_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {d : ℕ}
    (N : ℕ) (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsCoordIndepNoise P N w ↔
      ∀ k ≤ N, iIndepFun (fun (j : Fin d) (ω : Ω) ↦ noiseIncrement w k ω j) P :=
  Iff.rfl

/-- Noise martingale-difference and moment condition `(wii)`: zero conditional mean given
$\mathfrak{F}_k$, conditional second moment $h$, finite fourth moment, and pairwise covariance
$(t_{k+1} - t_k) \delta_{ml}$. -/
def IsMartingaleDiffNoise {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (t₀ h : ℝ) {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k ≤ N, StronglyMeasurable[ℱ (k + 1)] (noiseIncrement w k)) ∧
  (∀ k ≤ N, P[noiseIncrement w k | ℱ k] =ᵐ[P] 0) ∧
  (∀ k ≤ N, ∀ j : Fin d,
    P[fun ω ↦ (noiseIncrement w k ω j) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ h) ∧
  (∀ k ≤ N, ∀ j : Fin d, MemLp (fun ω ↦ noiseIncrement w k ω j) 4 P) ∧
  (∀ k ≤ N, ∀ m l : Fin d,
    ∫ ω, noiseIncrement w k ω m * noiseIncrement w k ω l ∂P =
      if m = l then timeGrid t₀ h (k + 1) - timeGrid t₀ h k else 0)

theorem isMartingaleDiffNoise_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (t₀ h : ℝ) {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsMartingaleDiffNoise P ℱ t₀ h N w ↔
      (∀ k ≤ N, StronglyMeasurable[ℱ (k + 1)] (noiseIncrement w k)) ∧
      (∀ k ≤ N, P[noiseIncrement w k | ℱ k] =ᵐ[P] 0) ∧
      (∀ k ≤ N, ∀ j : Fin d,
        P[fun ω ↦ (noiseIncrement w k ω j) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ h) ∧
      (∀ k ≤ N, ∀ j : Fin d, MemLp (fun ω ↦ noiseIncrement w k ω j) 4 P) ∧
      (∀ k ≤ N, ∀ m l : Fin d,
        ∫ ω, noiseIncrement w k ω m * noiseIncrement w k ω l ∂P =
          if m = l then timeGrid t₀ h (k + 1) - timeGrid t₀ h k else 0) :=
  Iff.rfl

/-- Derivation of the covariance formula $\mathbf{E}[w_h^m(t_k) w_h^l(t_k)] =
(t_{k+1} - t_k) \delta_{ml}$ from coordinate independence `(wi)`, zero conditional mean, conditional
second moment $h$, and finite fourth moments. -/
theorem covariance_of_coordIndep_and_condMoments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (t₀ h : ℝ) {d : ℕ} (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hwi : IsCoordIndepNoise P N w)
    (hmean : ∀ k ≤ N, P[noiseIncrement w k | ℱ k] =ᵐ[P] 0)
    (hvar : ∀ k ≤ N, ∀ j : Fin d,
      P[fun ω ↦ (noiseIncrement w k ω j) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ h)
    (hlp4 : ∀ k ≤ N, ∀ j : Fin d, MemLp (fun ω ↦ noiseIncrement w k ω j) 4 P)
    {k : ℕ} (hk : k ≤ N) (m l : Fin d) :
    ∫ ω, noiseIncrement w k ω m * noiseIncrement w k ω l ∂P =
      if m = l then timeGrid t₀ h (k + 1) - timeGrid t₀ h k else 0 := by
  by_cases hml : m = l
  · subst hml
    simp only [↓reduceIte, timeGrid_succ_sub, ← sq]
    have h1 := integral_condExp (ℱ.le k) (μ := P)
      (f := fun ω ↦ (noiseIncrement w k ω m) ^ 2)
    have h2 : ∫ ω, P[fun ω' ↦ (noiseIncrement w k ω' m) ^ 2 | ℱ k] ω ∂P =
        ∫ _ : Ω, h ∂P := integral_congr_ae (hvar k hk m)
    rw [← h1, h2, integral_const, probReal_univ, one_smul]
  · simp only [hml, ↓reduceIte]
    have hind : IndepFun (fun ω ↦ noiseIncrement w k ω m)
        (fun ω ↦ noiseIncrement w k ω l) P := (hwi k hk).indepFun hml
    have hm2 : MemLp (fun ω ↦ noiseIncrement w k ω m) 2 P :=
      (hlp4 k hk m).mono_exponent (by norm_num)
    have hl2 : MemLp (fun ω ↦ noiseIncrement w k ω l) 2 P :=
      (hlp4 k hk l).mono_exponent (by norm_num)
    change ∫ x, ((fun ω ↦ noiseIncrement w k ω m) * (fun ω ↦ noiseIncrement w k ω l)) x ∂P = 0
    rw [hind.integral_mul_eq_mul_integral hm2.aestronglyMeasurable hl2.aestronglyMeasurable]
    have hint_vec : Integrable (noiseIncrement w k) P := by
      have hcoord : ∀ j : Fin d, Integrable (fun ω ↦ noiseIncrement w k ω j) P := fun j ↦
        ((hlp4 k hk j).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).integrable le_rfl
      have hpi : Integrable (fun ω ↦ (noiseIncrement w k ω).ofLp) P :=
        integrable_pi_iff.mpr hcoord
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.integrable_comp_iff.mpr hpi
    have hexp_zero : ∫ ω, noiseIncrement w k ω ∂P = 0 := by
      rw [← integral_condExp (ℱ.le k), integral_congr_ae (hmean k hk)]
      simp
    let evalCLM (j : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap
    have hm_zero : ∫ ω, noiseIncrement w k ω m ∂P = 0 := by
      change ∫ ω, evalCLM m (noiseIncrement w k ω) ∂P = 0
      rw [(evalCLM m).integral_comp_comm hint_vec, hexp_zero, map_zero]
    rw [hm_zero, zero_mul]

/-- Control perturbation operator $\Delta f(t_k, v) = f(t_k, \widehat{x}_k, \mathbf{E}\widehat{x}_k,
v) - f(t_k, \widehat{x}_k, \mathbf{E}\widehat{x}_k, \widehat{u}_k)$. -/
def controlPerturbation {Ω α : Type*} [AddGroup α] {n r : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin r) → α)
    (xhat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (exhat : ℕ → EuclideanSpace ℝ (Fin n))
    (uhat : ℕ → Ω → EuclideanSpace ℝ (Fin r))
    (k : ℕ) (v : EuclideanSpace ℝ (Fin r)) (ω : Ω) : α :=
  f k (xhat k ω) (exhat k) v - f k (xhat k ω) (exhat k) (uhat k ω)

theorem controlPerturbation_def {Ω α : Type*} [AddGroup α] {n r : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin r) → α)
    (xhat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (exhat : ℕ → EuclideanSpace ℝ (Fin n))
    (uhat : ℕ → Ω → EuclideanSpace ℝ (Fin r))
    (k : ℕ) (v : EuclideanSpace ℝ (Fin r)) (ω : Ω) :
    controlPerturbation f xhat exhat uhat k v ω =
      f k (xhat k ω) (exhat k) v - f k (xhat k ω) (exhat k) (uhat k ω) :=
  rfl

@[simp]
theorem controlPerturbation_self {Ω α : Type*} [AddGroup α] {n r : ℕ}
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin r) → α)
    (xhat : ℕ → Ω → EuclideanSpace ℝ (Fin n))
    (exhat : ℕ → EuclideanSpace ℝ (Fin n))
    (uhat : ℕ → Ω → EuclideanSpace ℝ (Fin r))
    (k : ℕ) (ω : Ω) :
    controlPerturbation f xhat exhat uhat k (uhat k ω) ω = 0 :=
  sub_self _

/-- A finite-horizon process $z = \{z_k\}_{k=0}^N$ is $\mathbb{F}$-predictable (in the convention of
the source paper) if $z_k$ is strongly $\mathfrak{F}_k$-measurable for every $k \le N$. -/
def IsPredictable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace E]
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (z : ℕ → Ω → E) : Prop :=
  ∀ k ≤ N, StronglyMeasurable[ℱ k] (z k)

@[simp]
theorem isPredictable_iff {Ω E : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace E]
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (z : ℕ → Ω → E) :
    IsPredictable ℱ N z ↔ ∀ k ≤ N, StronglyMeasurable[ℱ k] (z k) :=
  Iff.rfl

/-- Constant deterministic processes are $\mathbb{F}$-predictable. -/
theorem isPredictable_const {Ω E : Type*} [mΩ : MeasurableSpace Ω] [TopologicalSpace E]
    (ℱ : Filtration ℕ mΩ) (N : ℕ) (c : ℕ → E) :
    IsPredictable ℱ N (fun k _ ↦ c k) :=
  fun _ _ ↦ stronglyMeasurable_const

/-- Membership in $L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^n)$: strong $\mathfrak{F}_k$-measurability
together with finite second moment $\mathbf{E}\|y\|^2 < \infty$ (`MemLp y 2 P`). -/
def InFilteredL2 {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {n : ℕ} (k : ℕ) (y : Ω → EuclideanSpace ℝ (Fin n)) : Prop :=
  StronglyMeasurable[ℱ k] y ∧ MemLp y 2 P

@[simp]
theorem inFilteredL2_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {n : ℕ} (k : ℕ) (y : Ω → EuclideanSpace ℝ (Fin n)) :
    InFilteredL2 P ℱ k y ↔ StronglyMeasurable[ℱ k] y ∧ MemLp y 2 P :=
  Iff.rfl

theorem inFilteredL2_const {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) {n : ℕ} (k : ℕ)
    (c : EuclideanSpace ℝ (Fin n)) :
    InFilteredL2 P ℱ k (fun _ ↦ c) :=
  ⟨stronglyMeasurable_const, memLp_const c⟩

theorem InFilteredL2.integrable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {n : ℕ} {k : ℕ}
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : InFilteredL2 P ℱ k y) :
    Integrable y P :=
  hy.2.integrable one_le_two

theorem InFilteredL2.add {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {k : ℕ}
    {y₁ y₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hy₁ : InFilteredL2 P ℱ k y₁) (hy₂ : InFilteredL2 P ℱ k y₂) :
    InFilteredL2 P ℱ k (y₁ + y₂) :=
  ⟨hy₁.1.add hy₂.1, hy₁.2.add hy₂.2⟩

theorem InFilteredL2.sub {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {k : ℕ}
    {y₁ y₂ : Ω → EuclideanSpace ℝ (Fin n)}
    (hy₁ : InFilteredL2 P ℱ k y₁) (hy₂ : InFilteredL2 P ℱ k y₂) :
    InFilteredL2 P ℱ k (y₁ - y₂) :=
  ⟨hy₁.1.sub hy₂.1, hy₁.2.sub hy₂.2⟩

theorem InFilteredL2.toEuclideanLin {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {m n : ℕ} {k : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {y : Ω → EuclideanSpace ℝ (Fin n)} (hy : InFilteredL2 P ℱ k y) :
    InFilteredL2 P ℱ k (fun ω ↦ M.toEuclideanLin (y ω)) :=
  ⟨M.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable hy.1,
    hy.2.continuousLinearMap_comp M.toEuclideanLin.toContinuousLinearMap⟩

/-! ### Conditional expectation pull-out and $L^2$ multiplication under conditional variance -/

/-- If `f` is strongly `m`-measurable and integrable and `g ≥ 0` is integrable with constant
conditional expectation `P[g | m] =ᵐ[P] c`, then `f * g` is integrable. -/
theorem integrable_mul_of_condExp_const {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf_meas : StronglyMeasurable[m] f) (hf_int : Integrable f P)
    (hg_nonneg : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P) {c : ℝ}
    (hcg : P[g | m] =ᵐ[P] fun _ ↦ c) :
    Integrable (fun ω ↦ f ω * g ω) P := by
  have hc_nonneg : 0 ≤ c := by
    have h1 := integral_condExp hm (μ := P) (f := g)
    have h2 : ∫ ω, P[g | m] ω ∂P = c := by
      rw [integral_congr_ae hcg, integral_const, probReal_univ, one_smul]
    rw [h2] at h1
    exact h1 ▸ integral_nonneg hg_nonneg
  have hf_ae : AEStronglyMeasurable f P := (hf_meas.mono hm).aestronglyMeasurable
  refine ⟨hf_ae.mul hg_int.aestronglyMeasurable, ?_⟩
  have hnorm_eq : ∀ ω, ‖f ω * g ω‖ = |f ω| * g ω := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg ω)]
  have habs_meas : StronglyMeasurable[m] (fun ω ↦ |f ω|) :=
    continuous_abs.comp_stronglyMeasurable hf_meas
  have habs_int : Integrable (fun ω ↦ |f ω|) P := hf_int.abs
  let trunc : ℕ → Ω → ℝ := fun M ω ↦ min (|f ω|) (M : ℝ)
  have htrunc_meas : ∀ M, StronglyMeasurable[m] (trunc M) := fun M ↦
    continuous_min.comp_stronglyMeasurable (habs_meas.prodMk stronglyMeasurable_const)
  have htrunc_bdd : ∀ M, ∀ᵐ ω ∂P, ‖trunc M ω‖ ≤ (M : ℝ) := fun M ↦
    Filter.Eventually.of_forall fun ω ↦ by
      have h0 : 0 ≤ trunc M ω := le_min (abs_nonneg _) (Nat.cast_nonneg M)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_right _ _
  have htrunc_int : ∀ M, Integrable (fun ω ↦ trunc M ω * g ω) P := fun M ↦
    hg_int.bdd_mul ((htrunc_meas M).mono hm).aestronglyMeasurable (htrunc_bdd M)
  have htrunc_bound : ∀ M,
      ∫⁻ ω, ENNReal.ofReal (trunc M ω * g ω) ∂P ≤
        ENNReal.ofReal (c * ∫ ω, |f ω| ∂P) := by
    intro M
    have hnn : 0 ≤ᵐ[P] fun ω ↦ trunc M ω * g ω :=
      Filter.Eventually.of_forall fun ω ↦
        mul_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg M)) (hg_nonneg ω)
    rw [← ofReal_integral_eq_lintegral_ofReal (htrunc_int M) hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpull := condExp_mul_of_stronglyMeasurable_left (htrunc_meas M) (htrunc_int M) hg_int
    have hcond : P[fun ω ↦ trunc M ω * g ω | m] =ᵐ[P] fun ω ↦ c * trunc M ω := by
      filter_upwards [hpull, hcg] with ω h₁ h₂
      change P[trunc M * g | m] ω = c * trunc M ω
      rw [h₁, Pi.mul_apply, h₂, mul_comm]
    have hint_M : Integrable (trunc M) P :=
      (integrable_const (M : ℝ)).mono' ((htrunc_meas M).mono hm).aestronglyMeasurable
        (htrunc_bdd M)
    rw [← integral_condExp hm, integral_congr_ae hcond, integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono hint_M habs_int fun ω ↦ min_le_left _ _)
      hc_nonneg
  have hmono : Monotone (fun M ω ↦ ENNReal.ofReal (trunc M ω * g ω)) := by
    intro M₁ M₂ hM ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hg_nonneg ω))
    exact min_le_min_left _ (Nat.cast_le.mpr hM)
  have hsup : ∀ ω, (⨆ M : ℕ, ENNReal.ofReal (trunc M ω * g ω)) =
      ENNReal.ofReal (|f ω| * g ω) := by
    intro ω
    apply le_antisymm
    · refine iSup_le fun M ↦ ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (hg_nonneg ω)
    · obtain ⟨M, hM⟩ := exists_nat_ge |f ω|
      have heq : trunc M ω = |f ω| := min_eq_left hM
      exact le_iSup_of_le M (by rw [heq])
  change (∫⁻ ω, ‖f ω * g ω‖ₑ ∂P) < ∞
  have hlint : (∫⁻ ω, ‖f ω * g ω‖ₑ ∂P) =
      ∫⁻ ω, ENNReal.ofReal (|f ω| * g ω) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rw [← ofReal_norm, hnorm_eq]
  rw [hlint]
  have hsup_eq : (∫⁻ ω, ENNReal.ofReal (|f ω| * g ω) ∂P) =
      ∫⁻ ω, (⨆ M : ℕ, ENNReal.ofReal (trunc M ω * g ω)) ∂P :=
    lintegral_congr fun ω ↦ (hsup ω).symm
  have haemeas : ∀ M : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (trunc M ω * g ω)) P :=
    fun M ↦ (htrunc_int M).aemeasurable.ennreal_ofReal
  have hae_mono : ∀ᵐ ω ∂P, Monotone (fun M : ℕ ↦ ENNReal.ofReal (trunc M ω * g ω)) :=
    Filter.Eventually.of_forall fun ω M₁ M₂ hM ↦ hmono hM ω
  rw [hsup_eq, lintegral_iSup' haemeas hae_mono]
  exact lt_of_le_of_lt (iSup_le htrunc_bound) ENNReal.ofReal_lt_top

/-- One-dimensional martingale-difference disturbance conditions:
for each $k < N$, $w_{k+1}$ is strongly $\mathfrak{F}_{k+1}$-measurable, has finite fourth moment,
zero conditional mean $\mathbf{E}[w_{k+1} \mid \mathfrak{F}_k] = 0$, and constant conditional
variance $\mathbf{E}[w_{k+1}^2 \mid \mathfrak{F}_k] = h$. -/
def IsScalarNoiseSequence {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (h : ℝ) (N : ℕ) (w : ℕ → Ω → ℝ) : Prop :=
  (∀ k < N, StronglyMeasurable[ℱ (k + 1)] (w (k + 1))) ∧
  (∀ k < N, MemLp (w (k + 1)) 4 P) ∧
  (∀ k < N, P[w (k + 1) | ℱ k] =ᵐ[P] 0) ∧
  (∀ k < N, P[fun ω ↦ (w (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ h)

@[simp]
theorem isScalarNoiseSequence_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (h : ℝ) (N : ℕ) (w : ℕ → Ω → ℝ) :
    IsScalarNoiseSequence P ℱ h N w ↔
      (∀ k < N, StronglyMeasurable[ℱ (k + 1)] (w (k + 1))) ∧
      (∀ k < N, MemLp (w (k + 1)) 4 P) ∧
      (∀ k < N, P[w (k + 1) | ℱ k] =ᵐ[P] 0) ∧
      (∀ k < N, P[fun ω ↦ (w (k + 1) ω) ^ 2 | ℱ k] =ᵐ[P] fun _ ↦ h) :=
  Iff.rfl

/-- Scalar disturbance sequence $k + 1 \mapsto w_h^1(t_k)$ extracted from a one-dimensional
increment process $w : \mathbb{N} \to \Omega \to \mathbb{R}^1$. -/
def scalarDisturbance {Ω : Type*} (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun ω ↦ noiseIncrement w k ω 0

@[simp]
theorem scalarDisturbance_zero {Ω : Type*} (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1)) :
    scalarDisturbance w 0 = fun _ ↦ 0 :=
  rfl

@[simp]
theorem scalarDisturbance_succ {Ω : Type*} (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (k : ℕ) (ω : Ω) :
    scalarDisturbance w (k + 1) ω = noiseIncrement w k ω 0 :=
  rfl

/-- Every one-dimensional process satisfying `IsMartingaleDiffNoise` induces a scalar disturbance
sequence satisfying `IsScalarNoiseSequence`. -/
theorem isScalarNoiseSequence_scalarDisturbance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (t₀ h : ℝ) (N : ℕ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (hw : IsMartingaleDiffNoise P ℱ t₀ h N w) :
    IsScalarNoiseSequence P ℱ h N (scalarDisturbance w) := by
  rcases hw with ⟨hmeas, hmean, hvar, hlp4, _⟩
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ eval0 (noiseIncrement w k ω))
    exact eval0.continuous.comp_stronglyMeasurable (hmeas k hk.le)
  · exact hlp4 k hk.le 0
  · let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap
    have hint_vec : Integrable (noiseIncrement w k) P := by
      have hcoord : ∀ j : Fin 1, Integrable (fun ω ↦ noiseIncrement w k ω j) P := fun j ↦
        ((hlp4 k hk.le j).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 4)).integrable le_rfl
      have hpi : Integrable (fun ω ↦ (noiseIncrement w k ω).ofLp) P :=
        integrable_pi_iff.mpr hcoord
      exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.integrable_comp_iff.mpr hpi
    have hcomp := eval0.comp_condExp_comm hint_vec (m := ℱ k)
    filter_upwards [hcomp.symm, hmean k hk.le] with ω h₁ h₂
    change P[eval0 ∘ noiseIncrement w k | ℱ k] ω = 0
    rw [h₁, Function.comp_apply, h₂, Pi.zero_apply, map_zero]
  · exact hvar k hk.le 0

/-- If `z ∈ L²(Ω, ℱ_k, ℝⁿ)` and `w` satisfies `IsScalarNoiseSequence`, then
`ω ↦ w (k + 1) ω • z ω` belongs to `L²(Ω, ℱ_{k+1}, ℝⁿ)`. -/
theorem inFilteredL2_smul_scalarNoise {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {h : ℝ} {N n : ℕ}
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w) {k : ℕ} (hk : k < N)
    {z : Ω → EuclideanSpace ℝ (Fin n)} (hz : InFilteredL2 P ℱ k z) :
    InFilteredL2 P ℱ (k + 1) (fun ω ↦ w (k + 1) ω • z ω) := by
  rcases hw with ⟨hw_meas, hw_lp4, _, hw_var⟩
  have hz_meas_succ : StronglyMeasurable[ℱ (k + 1)] z :=
    hz.1.mono (ℱ.mono (Nat.le_succ k))
  have hsm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ w (k + 1) ω • z ω) :=
    (hw_meas k hk).smul hz_meas_succ
  refine ⟨hsm, ?_⟩
  have hw2 : MemLp (w (k + 1)) 2 P := (hw_lp4 k hk).mono_exponent (by norm_num)
  have hw_sq_int : Integrable (fun ω ↦ (w (k + 1) ω) ^ 2) P := hw2.integrable_sq
  have hz_sq_meas : StronglyMeasurable[ℱ k] (fun ω ↦ ‖z ω‖ ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable hz.1.norm
  have hz_sq_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2) P := hz.2.integrable_norm_pow two_ne_zero
  have hprod_int : Integrable (fun ω ↦ ‖z ω‖ ^ 2 * (w (k + 1) ω) ^ 2) P :=
    integrable_mul_of_condExp_const (ℱ.le k) hz_sq_meas hz_sq_int (fun ω ↦ sq_nonneg _)
      hw_sq_int (hw_var k hk)
  refine (memLp_two_iff_integrable_sq_norm (hsm.mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr ?_
  refine hprod_int.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]

/-! ### Controlled state equation, cost functional, Assumption `(J)`, and Problem `(MF-LQ)` -/

/-- An admissible control $u = (u_0, \ldots, u_{N-1})$ satisfies
$u_k \in L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^r)$ for every $k \in \mathrm{Fin}\ N$. -/
def IsAdmissibleControl {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (N r : ℕ) (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : Prop :=
  ∀ k : Fin N, InFilteredL2 P ℱ k.1 (u k)

@[simp]
theorem isAdmissibleControl_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (N r : ℕ) (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsAdmissibleControl P ℱ N r u ↔ ∀ k : Fin N, InFilteredL2 P ℱ k.1 (u k) :=
  Iff.rfl

/-- The zero control process is admissible. -/
theorem isAdmissibleControl_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (ℱ : Filtration ℕ mΩ) (N r : ℕ) :
    IsAdmissibleControl P ℱ N r (fun _ _ ↦ 0) :=
  fun k ↦ inFilteredL2_const P ℱ k.1 0

/-- Controlled state trajectory $x_0, \ldots, x_N$ of the linear mean-field stochastic difference
equation
$$x_{k+1} = A_k x_k + \overline{A}_k \mathbf{E}x_k + B_k u_k +
(C_k x_k + \overline{C}_k \mathbf{E}x_k + D_k u_k) w_{k+1}, \qquad x_0 = \xi.$$ -/
noncomputable def stateTrajectory {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n)
  | 0 => fun _ ↦ ξ
  | k + 1 =>
    if hk : k < N then
      let xk := stateTrajectory P A Abar B C Cbar D w ξ u k
      let exk := ∫ ω', xk ω' ∂P
      let idx : Fin N := ⟨k, hk⟩
      fun ω ↦
        (A idx).toEuclideanLin (xk ω) +
        (Abar idx).toEuclideanLin exk +
        (B idx).toEuclideanLin (u idx ω) +
        w (k + 1) ω •
          ((C idx).toEuclideanLin (xk ω) +
           (Cbar idx).toEuclideanLin exk +
           (D idx).toEuclideanLin (u idx ω))
    else
      stateTrajectory P A Abar B C Cbar D w ξ u k

@[simp]
theorem stateTrajectory_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    stateTrajectory P A Abar B C Cbar D w ξ u 0 = fun _ ↦ ξ :=
  rfl

theorem stateTrajectory_succ_of_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : k < N) (ω : Ω) :
    stateTrajectory P A Abar B C Cbar D w ξ u (k + 1) ω =
      (A ⟨k, hk⟩).toEuclideanLin (stateTrajectory P A Abar B C Cbar D w ξ u k ω) +
      (Abar ⟨k, hk⟩).toEuclideanLin (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k ω' ∂P) +
      (B ⟨k, hk⟩).toEuclideanLin (u ⟨k, hk⟩ ω) +
      w (k + 1) ω •
        ((C ⟨k, hk⟩).toEuclideanLin (stateTrajectory P A Abar B C Cbar D w ξ u k ω) +
         (Cbar ⟨k, hk⟩).toEuclideanLin (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k ω' ∂P) +
         (D ⟨k, hk⟩).toEuclideanLin (u ⟨k, hk⟩ ω)) := by
  simp [stateTrajectory, hk]

theorem stateTrajectory_succ_of_not_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r))
    {k : ℕ} (hk : ¬ k < N) :
    stateTrajectory P A Abar B C Cbar D w ξ u (k + 1) =
      stateTrajectory P A Abar B C Cbar D w ξ u k := by
  simp [stateTrajectory, hk]

/-- Every state $x_k$ ($k \le N$) along an admissible control belongs to
$L^2(\Omega, \mathfrak{F}_k, \mathbb{R}^n)$. -/
theorem inFilteredL2_stateTrajectory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u)
    {k : ℕ} (hk : k ≤ N) :
    InFilteredL2 P ℱ k (stateTrajectory P A Abar B C Cbar D w ξ u k) := by
  induction k with
  | zero =>
    simpa using inFilteredL2_const P ℱ 0 ξ
  | succ k ih =>
    have hk_lt : k < N := Nat.lt_of_succ_le hk
    have hxk : InFilteredL2 P ℱ k (stateTrajectory P A Abar B C Cbar D w ξ u k) :=
      ih hk_lt.le
    let idx : Fin N := ⟨k, hk_lt⟩
    let xk := stateTrajectory P A Abar B C Cbar D w ξ u k
    let exk := ∫ ω', xk ω' ∂P
    have huk : InFilteredL2 P ℱ k (u idx) := hu idx
    have hdrift_k : InFilteredL2 P ℱ k
        (fun ω ↦ (A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin (u idx ω)) :=
      ((hxk.toEuclideanLin (A idx)).add
        (inFilteredL2_const P ℱ k ((Abar idx).toEuclideanLin exk))).add
        (huk.toEuclideanLin (B idx))
    have hdrift_succ : InFilteredL2 P ℱ (k + 1)
        (fun ω ↦ (A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin (u idx ω)) :=
      ⟨hdrift_k.1.mono (ℱ.mono (Nat.le_succ k)), hdrift_k.2⟩
    have hdiff_k : InFilteredL2 P ℱ k
        (fun ω ↦ (C idx).toEuclideanLin (xk ω) + (Cbar idx).toEuclideanLin exk +
          (D idx).toEuclideanLin (u idx ω)) :=
      ((hxk.toEuclideanLin (C idx)).add
        (inFilteredL2_const P ℱ k ((Cbar idx).toEuclideanLin exk))).add
        (huk.toEuclideanLin (D idx))
    have hdiff_succ := inFilteredL2_smul_scalarNoise hw hk_lt hdiff_k
    have heq : stateTrajectory P A Abar B C Cbar D w ξ u (k + 1) =
        fun ω ↦ ((A idx).toEuclideanLin (xk ω) + (Abar idx).toEuclideanLin exk +
          (B idx).toEuclideanLin (u idx ω)) +
          w (k + 1) ω • ((C idx).toEuclideanLin (xk ω) + (Cbar idx).toEuclideanLin exk +
            (D idx).toEuclideanLin (u idx ω)) := by
      ext ω j
      rw [stateTrajectory_succ_of_lt P A Abar B C Cbar D w ξ u hk_lt ω]
    rw [heq]
    exact hdrift_succ.add hdiff_succ

/-- The controlled state trajectory $x = \{x_k\}_{k=0}^N$ is $\mathbb{F}$-predictable for every
admissible control $u$. -/
theorem isPredictable_stateTrajectory {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {h : ℝ} {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    {w : ℕ → Ω → ℝ} (hw : IsScalarNoiseSequence P ℱ h N w)
    (ξ : EuclideanSpace ℝ (Fin n))
    {u : Fin N → Ω → EuclideanSpace ℝ (Fin r)} (hu : IsAdmissibleControl P ℱ N r u) :
    IsPredictable ℱ N (stateTrajectory P A Abar B C Cbar D w ξ u) :=
  fun _ hk ↦ (inFilteredL2_stateTrajectory P ℱ A Abar B C Cbar D hw ξ hu hk).1

/-- Quadratic cost functional
$$J(u) = \mathbf{E}[x_N^{\intercal} Q_N x_N] + \mathbf{E}\sum_{k=0}^{N-1}
\left(x_k^{\intercal} Q_k x_k + (\mathbf{E}x_k)^{\intercal} \overline{Q}_k \mathbf{E}x_k +
u_k^{\intercal} R_k u_k\right).$$ -/
noncomputable def costFunctional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : ℝ :=
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  (∫ ω, symmQuadForm QN (x N ω) ∂P) +
    ∫ ω, (∑ k : Fin N,
      (symmQuadForm (Q k) (x k.1 ω) +
       symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
       symmQuadForm (R k) (u k ω))) ∂P

theorem costFunctional_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u =
      (∫ ω, symmQuadForm QN (stateTrajectory P A Abar B C Cbar D w ξ u N ω) ∂P) +
        ∫ ω, (∑ k : Fin N,
          (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω) +
           symmQuadForm (Qbar k)
             (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω' ∂P) +
           symmQuadForm (R k) (u k ω))) ∂P :=
  rfl

/-- Extended mean-field quadratic cost functional incorporating terminal mean-state weight
$\overline{Q}_N$ and running mean-control weights $\overline{R}_k$. -/
noncomputable def extendedCostFunctional {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : ℝ :=
  let x := stateTrajectory P A Abar B C Cbar D w ξ u
  (∫ ω, symmQuadForm QN (x N ω) ∂P) +
    symmQuadForm QbarN (∫ ω, x N ω ∂P) +
    ∫ ω, (∑ k : Fin N,
      (symmQuadForm (Q k) (x k.1 ω) +
       symmQuadForm (Qbar k) (∫ ω', x k.1 ω' ∂P) +
       symmQuadForm (R k) (u k ω) +
       symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P))) ∂P

theorem extendedCostFunctional_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u =
      (∫ ω, symmQuadForm QN (stateTrajectory P A Abar B C Cbar D w ξ u N ω) ∂P) +
        symmQuadForm QbarN (∫ ω, stateTrajectory P A Abar B C Cbar D w ξ u N ω ∂P) +
        ∫ ω, (∑ k : Fin N,
          (symmQuadForm (Q k) (stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω) +
           symmQuadForm (Qbar k)
             (∫ ω', stateTrajectory P A Abar B C Cbar D w ξ u k.1 ω' ∂P) +
           symmQuadForm (R k) (u k ω) +
           symmQuadForm (Rbar k) (∫ ω', u k ω' ∂P))) ∂P :=
  rfl

/-- `costFunctional` is the exact specialization of `extendedCostFunctional` with
$\overline{Q}_N = 0$ and $\overline{R}_k = 0$. -/
@[simp]
theorem extendedCostFunctional_zero_mean_terminal_control {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (u : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    extendedCostFunctional P A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) w ξ u =
      costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u := by
  simp [extendedCostFunctional, costFunctional]

/-- Weighting positivity condition `(J)`: symmetry and positive semidefiniteness of $Q_N$,
$Q_N + \overline{Q}_N$, $Q_k$, $Q_k + \overline{Q}_k$, together with strict positive definiteness
of $R_k$ and $R_k + \overline{R}_k$. -/
def AssumptionJ {N n r : ℕ}
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ) : Prop :=
  QN.PosSemidef ∧
  (QN + QbarN).PosSemidef ∧
  (∀ k : Fin N, (Q k).PosSemidef) ∧
  (∀ k : Fin N, (Q k + Qbar k).PosSemidef) ∧
  (∀ k : Fin N, (R k).PosDef) ∧
  (∀ k : Fin N, (R k + Rbar k).PosDef)

@[simp]
theorem assumptionJ_iff {N n r : ℕ}
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ) :
    AssumptionJ Q Qbar QN QbarN R Rbar ↔
      QN.PosSemidef ∧
      (QN + QbarN).PosSemidef ∧
      (∀ k : Fin N, (Q k).PosSemidef) ∧
      (∀ k : Fin N, (Q k + Qbar k).PosSemidef) ∧
      (∀ k : Fin N, (R k).PosDef) ∧
      (∀ k : Fin N, (R k + Rbar k).PosDef) :=
  Iff.rfl

/-- Under `AssumptionJ`, each mean-state weight $\overline{Q}_k$ is symmetric ($S^n$). -/
theorem AssumptionJ.isSymm_Qbar {N n r : ℕ}
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar) (k : Fin N) :
    (Qbar k).IsSymm := by
  have hQ : (Q k).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.1 k).isHermitian
  have hQQ : (Q k + Qbar k).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.2.1 k).isHermitian
  have hsub : Qbar k = Q k + Qbar k - Q k := (add_sub_cancel_left (Q k) (Qbar k)).symm
  rw [hsub, Matrix.IsSymm, Matrix.transpose_sub, hQQ.eq, hQ.eq]

/-- Under `AssumptionJ`, each mean-control weight $\overline{R}_k$ is symmetric ($S^r$). -/
theorem AssumptionJ.isSymm_Rbar {N n r : ℕ}
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN QbarN : Matrix (Fin n) (Fin n) ℝ}
    {R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hJ : AssumptionJ Q Qbar QN QbarN R Rbar) (k : Fin N) :
    (Rbar k).IsSymm := by
  have hR : (R k).IsSymm := Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.2.2.1 k).isHermitian
  have hRR : (R k + Rbar k).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (hJ.2.2.2.2.2 k).isHermitian
  have hsub : Rbar k = R k + Rbar k - R k := (add_sub_cancel_left (R k) (Rbar k)).symm
  rw [hsub, Matrix.IsSymm, Matrix.transpose_sub, hRR.eq, hR.eq]

/-- Constructing `AssumptionJ` with $\overline{Q}_N = 0$ and $\overline{R}_k = 0$ from $Q_N \ge 0$,
$Q_k \ge 0$, $Q_k + \overline{Q}_k \ge 0$, and $R_k > 0$. -/
theorem assumptionJ_of_zero_terminal_and_control_mean {N n r : ℕ}
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Matrix (Fin r) (Fin r) ℝ}
    (hQN : QN.PosSemidef)
    (hQ : ∀ k : Fin N, (Q k).PosSemidef)
    (hQQbar : ∀ k : Fin N, (Q k + Qbar k).PosSemidef)
    (hR : ∀ k : Fin N, (R k).PosDef) :
    AssumptionJ Q Qbar QN 0 R (fun _ ↦ 0) :=
  ⟨hQN, by simpa using hQN, hQ, hQQbar, hR, fun k ↦ by simpa using hR k⟩

/-- Global optimality predicate for Problem `(MF-LQ)` with respect to `costFunctional`. -/
def IsOptimalControl {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : Prop :=
  IsAdmissibleControl P ℱ N r uhat ∧
  ∀ u : Fin N → Ω → EuclideanSpace ℝ (Fin r),
    IsAdmissibleControl P ℱ N r u →
      costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ uhat ≤
        costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u

@[simp]
theorem isOptimalControl_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat ↔
      IsAdmissibleControl P ℱ N r uhat ∧
      ∀ u : Fin N → Ω → EuclideanSpace ℝ (Fin r),
        IsAdmissibleControl P ℱ N r u →
          costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ uhat ≤
            costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u :=
  Iff.rfl

/-- Characterization of `IsOptimalControl` via the infimum
$J(\widehat{u}) = \inf\{J(u) : u \in \mathcal{L}^2(\Omega, \mathfrak{F}_k, \mathbb{R}^r)\}$. -/
theorem IsOptimalControl.cost_eq_sInf {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {N n r : ℕ}
    {A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin N → Matrix (Fin n) (Fin r) ℝ}
    {C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {D : Fin N → Matrix (Fin n) (Fin r) ℝ}
    {Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {QN : Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Matrix (Fin r) (Fin r) ℝ}
    {w : ℕ → Ω → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)}
    {uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r)}
    (hopt : IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat) :
    costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ uhat =
      sInf {val : ℝ | ∃ u, IsAdmissibleControl P ℱ N r u ∧
        costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ u = val} := by
  apply le_antisymm
  · refine le_csInf ⟨_, uhat, hopt.1, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hopt.2 u hu
  · refine csInf_le ⟨costFunctional P A Abar B C Cbar D Q Qbar QN R w ξ uhat, ?_⟩
      ⟨uhat, hopt.1, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hopt.2 u hu

/-- Global optimality predicate for `extendedCostFunctional`. -/
def IsExtendedOptimalControl {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN QbarN : Matrix (Fin n) (Fin n) ℝ)
    (R Rbar : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r)) : Prop :=
  IsAdmissibleControl P ℱ N r uhat ∧
  ∀ u : Fin N → Ω → EuclideanSpace ℝ (Fin r),
    IsAdmissibleControl P ℱ N r u →
      extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ uhat ≤
        extendedCostFunctional P A Abar B C Cbar D Q Qbar QN QbarN R Rbar w ξ u

@[simp]
theorem isExtendedOptimalControl_zero_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) {N n r : ℕ}
    (A Abar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (C Cbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (D : Fin N → Matrix (Fin n) (Fin r) ℝ)
    (Q Qbar : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (QN : Matrix (Fin n) (Fin n) ℝ)
    (R : Fin N → Matrix (Fin r) (Fin r) ℝ)
    (w : ℕ → Ω → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n))
    (uhat : Fin N → Ω → EuclideanSpace ℝ (Fin r)) :
    IsExtendedOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN 0 R (fun _ ↦ 0) w ξ uhat ↔
      IsOptimalControl P ℱ A Abar B C Cbar D Q Qbar QN R w ξ uhat := by
  simp [IsExtendedOptimalControl, IsOptimalControl]

end Papers.arxiv_2210_01804
