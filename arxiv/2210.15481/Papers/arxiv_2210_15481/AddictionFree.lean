module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, Jorge Arroyo-Esquivel, and
   Juan Gabriel Calvo, "A mathematical model with nonlinear relapse: conditions for a
   forward-backward bifurcation", arXiv:2210.15481 (2022-10-17),
   https://arxiv.org/abs/2210.15481. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2210_15481.Model

import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Addiction-Free Equilibrium and Linearized/Nonlinear Stability (`R₀ < 1` vs `R₀ > 1`)

This module formalizes Section 3.1 of *A mathematical model with nonlinear relapse: conditions for
a forward-backward bifurcation* (`arXiv:2210.15481`), establishing the local stability trichotomy
at the addiction-free equilibrium `afe = (1, 0, 0)`:

- **Addiction-free equilibrium**: `Papers.arxiv_2210_15481.afe`, its membership in
  `ODE.massSimplex (Fin 3) 1`, vanishing of `rescaledRHS` and `unscaledRHS`, and uniqueness of
  addiction-free equilibria
  (`Papers.arxiv_2210_15481.eq_afe_of_rescaledRHS_eq_zero_of_apply_one_eq_zero`).
- **Jacobian matrix and Fréchet differentiability**: `Papers.arxiv_2210_15481.jacobianMatrix`,
  `Papers.arxiv_2210_15481.jacobianAFE`, the continuous linear operator
  `Papers.arxiv_2210_15481.jacobianCLM`, equivalence of Hurwitz stability
  (`Papers.arxiv_2210_15481.isHurwitzStable_jacobianCLM_iff`), and `HasFDerivAt` for `rescaledRHS`
  away from the denominator singularity `1 + ν * x₂ = 0`.
- **Characteristic polynomial and eigenvalues at `afe`**: exact factorization
  `(jacobianAFE p).charpoly = (X + C p.μ) ^ 2 * (X - C (p.β * p.κ - (p.μ + p.γ)))`,
  spectrum characterization `Papers.arxiv_2210_15481.aeval_charpoly_jacobianAFE_eq_zero_iff`,
  and explicit eigenvectors for `-p.μ` and `p.β * p.κ - (p.μ + p.γ)`.
- **Local asymptotic stability and instability**: Hurwitz equivalence
  `(jacobianAFE p).IsHurwitzStable ↔ R0 p < 1`, Poincaré–Lyapunov local exponential decay of both
  general solutions and `relapseFlow` inside `ODE.massSimplex (Fin 3) 1` when `R₀ < 1`, explicit
  Lyapunov instability on `ODE.massSimplex (Fin 3) 1` when `R₀ > 1`, and benchmark witnesses on
  `Papers.arxiv_2210_15481.paperFig2Params`.

## Main declarations

- `Papers.arxiv_2210_15481.afe`, `Papers.arxiv_2210_15481.afe_mem_massSimplex`,
  `Papers.arxiv_2210_15481.rescaledRHS_afe`, `Papers.arxiv_2210_15481.unscaledRHS_afe`,
  `Papers.arxiv_2210_15481.eq_afe_of_rescaledRHS_eq_zero_of_apply_one_eq_zero`.
- `Papers.arxiv_2210_15481.jacobianMatrix`, `Papers.arxiv_2210_15481.jacobianAFE`,
  `Papers.arxiv_2210_15481.jacobianMatrix_afe`, `Papers.arxiv_2210_15481.jacobianCLM`,
  `Papers.arxiv_2210_15481.isHurwitzStable_jacobianCLM_iff`,
  `Papers.arxiv_2210_15481.hasFDerivAt_rescaledRHS`,
  `Papers.arxiv_2210_15481.hasFDerivAt_rescaledRHS_afe`.
- `Papers.arxiv_2210_15481.charpoly_jacobianAFE`,
  `Papers.arxiv_2210_15481.aeval_charpoly_jacobianAFE_eq_zero_iff`,
  `Papers.arxiv_2210_15481.jacobianAFE_mulVec_basis_zero`,
  `Papers.arxiv_2210_15481.jacobianAFE_mulVec_basis_two`,
  `Papers.arxiv_2210_15481.jacobianAFE_mulVec_eigenvector`,
  `Papers.arxiv_2210_15481.exists_eigenvector_third_eigenvalue`.
- `Papers.arxiv_2210_15481.isHurwitzStable_jacobianAFE_iff`,
  `Papers.arxiv_2210_15481.exists_ball_localExpDecay_afe_of_R0_lt_one`,
  `Papers.arxiv_2210_15481.exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one`,
  `Papers.arxiv_2210_15481.tendsto_relapseFlow_afe_of_R0_lt_one`,
  `Papers.arxiv_2210_15481.not_lyapunovStable_afe_of_one_lt_R0`.
- `Papers.arxiv_2210_15481.paperFig2_afe_stable_witness`,
  `Papers.arxiv_2210_15481.paperFig2_afe_unstable_witness`.

## Source correspondence

- `JBD.tex`, Section  (lines 153–204):
  - Addiction-free equilibrium `(s₀*, a₀*, s̃₀*) = (1, 0, 0)` (lines 153, 173, 184):
    `Papers.arxiv_2210_15481.afe`, `Papers.arxiv_2210_15481.rescaledRHS_afe`,
    `Papers.arxiv_2210_15481.unscaledRHS_afe`,
    `Papers.arxiv_2210_15481.eq_afe_of_rescaledRHS_eq_zero_of_apply_one_eq_zero`.
  - Jacobian `J(s, a, s̃)` and `J(1, 0, 0)` (lines 174–190):
    `Papers.arxiv_2210_15481.jacobianMatrix`, `Papers.arxiv_2210_15481.jacobianAFE`,
    `Papers.arxiv_2210_15481.jacobianMatrix_afe`, `Papers.arxiv_2210_15481.jacobianCLM`,
    `Papers.arxiv_2210_15481.hasFDerivAt_rescaledRHS`.
  - Eigenvalues `λ₁, λ₂ = -μ` and `λ₃ = β κ - (μ + γ)` (lines 192–196):
    `Papers.arxiv_2210_15481.charpoly_jacobianAFE`,
    `Papers.arxiv_2210_15481.aeval_charpoly_jacobianAFE_eq_zero_iff`.
  - Local stability theorem (lines 168–170, 200):
    `Papers.arxiv_2210_15481.isHurwitzStable_jacobianAFE_iff`,
    `Papers.arxiv_2210_15481.exists_ball_localExpDecay_afe_of_R0_lt_one`,
    `Papers.arxiv_2210_15481.exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one`,
    `Papers.arxiv_2210_15481.tendsto_relapseFlow_afe_of_R0_lt_one`,
    `Papers.arxiv_2210_15481.not_lyapunovStable_afe_of_one_lt_R0`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Topology

noncomputable section

namespace Papers.arxiv_2210_15481

/-! ### 1. Addiction-Free Equilibrium -/

/-- The addiction-free equilibrium `(1, 0, 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
def afe : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Definitional unfolding of `Papers.arxiv_2210_15481.afe`. -/
theorem afe_def : afe = WithLp.toLp 2 ![1, 0, 0] := rfl

/-- Zeroth (`s`) coordinate of `afe`. -/
@[simp, grind =]
theorem afe_apply_zero : afe 0 = 1 := rfl

/-- First (`a`) coordinate of `afe`. -/
@[simp, grind =]
theorem afe_apply_one : afe 1 = 0 := rfl

/-- Second (`s̃`) coordinate of `afe`. -/
@[simp, grind =]
theorem afe_apply_two : afe 2 = 0 := rfl

/-- The addiction-free equilibrium `afe` lies in the unit mass simplex
`ODE.massSimplex (Fin 3) 1`. -/
theorem afe_mem_massSimplex : afe ∈ ODE.massSimplex (Fin 3) 1 := by
  rw [ODE.mem_massSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> simp
  · rw [Fin.sum_univ_three]
    simp

/-- `afe` is an equilibrium of the rescaled ODE `x' = rescaledRHS p x`. -/
@[simp, grind =]
theorem rescaledRHS_afe (p : RelapseParams) : rescaledRHS p afe = 0 := by
  ext i
  fin_cases i
  · simp [rescaledRHS_apply_zero]
  · simp [rescaledRHS_apply_one]
  · simp [rescaledRHS_apply_two]

/-- `N • afe` is an equilibrium of the unscaled ODE `X' = unscaledRHS p N X`. -/
@[simp, grind =]
theorem unscaledRHS_afe (p : RelapseParams) (N : ℝ) : unscaledRHS p N (N • afe) = 0 := by
  ext i
  fin_cases i
  · simp [unscaledRHS_apply_zero]
  · simp [unscaledRHS_apply_one]
  · simp [unscaledRHS_apply_two]

/-- When `p.μ ≠ 0`, any equilibrium of `rescaledRHS p` with zero addicted proportion (`x 1 = 0`)
coincides with `afe`. -/
theorem eq_afe_of_rescaledRHS_eq_zero_of_apply_one_eq_zero {p : RelapseParams} (hμ : p.μ ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : x 1 = 0) (hrhs : rescaledRHS p x = 0) :
    x = afe := by
  have h0 : p.μ - p.β * rescaledReducingFactor p (x 2) * x 0 * x 1 - p.μ * x 0 = 0 := by
    simpa [rescaledRHS_apply_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hrhs
  have h2 : p.γ * x 1 - p.φ * x 2 * x 1 - p.μ * x 2 = 0 := by
    simpa [rescaledRHS_apply_two] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hrhs
  rw [hx1, mul_zero, sub_zero] at h0
  rw [hx1, mul_zero, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h2
  have hx0 : x 0 = 1 := by
    have hmul : p.μ * (1 - x 0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd h hμ
    · linarith
  have hx2 : x 2 = 0 := (mul_eq_zero.mp h2).resolve_left hμ
  ext i
  fin_cases i
  · simpa using hx0
  · simpa using hx1
  · simpa using hx2

/-! ### 2. Jacobian Matrix, Operator, and Fréchet Differentiability -/

/-- Jacobian matrix `J(s, a, s̃)` of the rescaled vector field `rescaledRHS p` at
`x = (s, a, s̃)`. -/
def jacobianMatrix (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -(p.β * p.κ) / (1 + p.ν * x 2) * x 1 - p.μ
    | 0, 1 => -(p.β * p.κ) / (1 + p.ν * x 2) * x 0
    | 0, 2 => (p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν
    | 1, 0 => (p.β * p.κ) / (1 + p.ν * x 2) * x 1
    | 1, 1 => (p.β * p.κ) / (1 + p.ν * x 2) * x 0 + p.φ * x 2 - (p.μ + p.γ)
    | 1, 2 => -(p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν + p.φ * x 1
    | 2, 0 => 0
    | 2, 1 => p.γ - p.φ * x 2
    | 2, 2 => -p.φ * x 1 - p.μ

/-- Definitional unfolding of `Papers.arxiv_2210_15481.jacobianMatrix`. -/
theorem jacobianMatrix_def (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -(p.β * p.κ) / (1 + p.ν * x 2) * x 1 - p.μ
        | 0, 1 => -(p.β * p.κ) / (1 + p.ν * x 2) * x 0
        | 0, 2 => (p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν
        | 1, 0 => (p.β * p.κ) / (1 + p.ν * x 2) * x 1
        | 1, 1 => (p.β * p.κ) / (1 + p.ν * x 2) * x 0 + p.φ * x 2 - (p.μ + p.γ)
        | 1, 2 => -(p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν + p.φ * x 1
        | 2, 0 => 0
        | 2, 1 => p.γ - p.φ * x 2
        | 2, 2 => -p.φ * x 1 - p.μ := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_zero_zero (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 0 0 = -(p.β * p.κ) / (1 + p.ν * x 2) * x 1 - p.μ := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_zero_one (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 0 1 = -(p.β * p.κ) / (1 + p.ν * x 2) * x 0 := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_zero_two (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 0 2 = (p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_one_zero (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 1 0 = (p.β * p.κ) / (1 + p.ν * x 2) * x 1 := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_one_one (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 1 1 =
      (p.β * p.κ) / (1 + p.ν * x 2) * x 0 + p.φ * x 2 - (p.μ + p.γ) := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_one_two (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 1 2 =
      -(p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν + p.φ * x 1 := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_two_zero (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 2 0 = 0 := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_two_one (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 2 1 = p.γ - p.φ * x 2 := rfl

@[simp, grind =]
theorem jacobianMatrix_apply_two_two (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix p x 2 2 = -p.φ * x 1 - p.μ := rfl

/-- Jacobian matrix `J(1, 0, 0)` evaluated at the addiction-free equilibrium `afe`. -/
def jacobianAFE (p : RelapseParams) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.μ
    | 0, 1 => -(p.β * p.κ)
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => p.β * p.κ - (p.μ + p.γ)
    | 1, 2 => 0
    | 2, 0 => 0
    | 2, 1 => p.γ
    | 2, 2 => -p.μ

/-- Definitional unfolding of `Papers.arxiv_2210_15481.jacobianAFE`. -/
theorem jacobianAFE_def (p : RelapseParams) :
    jacobianAFE p =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => -p.μ
        | 0, 1 => -(p.β * p.κ)
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => p.β * p.κ - (p.μ + p.γ)
        | 1, 2 => 0
        | 2, 0 => 0
        | 2, 1 => p.γ
        | 2, 2 => -p.μ := rfl

@[simp, grind =]
theorem jacobianAFE_apply_zero_zero (p : RelapseParams) : jacobianAFE p 0 0 = -p.μ := rfl

@[simp, grind =]
theorem jacobianAFE_apply_zero_one (p : RelapseParams) :
    jacobianAFE p 0 1 = -(p.β * p.κ) := rfl

@[simp, grind =]
theorem jacobianAFE_apply_zero_two (p : RelapseParams) : jacobianAFE p 0 2 = 0 := rfl

@[simp, grind =]
theorem jacobianAFE_apply_one_zero (p : RelapseParams) : jacobianAFE p 1 0 = 0 := rfl

@[simp, grind =]
theorem jacobianAFE_apply_one_one (p : RelapseParams) :
    jacobianAFE p 1 1 = p.β * p.κ - (p.μ + p.γ) := rfl

@[simp, grind =]
theorem jacobianAFE_apply_one_two (p : RelapseParams) : jacobianAFE p 1 2 = 0 := rfl

@[simp, grind =]
theorem jacobianAFE_apply_two_zero (p : RelapseParams) : jacobianAFE p 2 0 = 0 := rfl

@[simp, grind =]
theorem jacobianAFE_apply_two_one (p : RelapseParams) : jacobianAFE p 2 1 = p.γ := rfl

@[simp, grind =]
theorem jacobianAFE_apply_two_two (p : RelapseParams) : jacobianAFE p 2 2 = -p.μ := rfl

/-- Evaluating `jacobianMatrix p` at `afe` yields `jacobianAFE p`. -/
@[simp, grind =]
theorem jacobianMatrix_afe (p : RelapseParams) : jacobianMatrix p afe = jacobianAFE p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Continuous linear map on `EuclideanSpace ℝ (Fin 3)` induced by `jacobianMatrix p x`. -/
def jacobianCLM (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  e.symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (jacobianMatrix p x).mulVecLin).comp
      e.toContinuousLinearMap)

/-- Definitional unfolding of `Papers.arxiv_2210_15481.jacobianCLM`. -/
theorem jacobianCLM_def (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianCLM p x =
      let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
        PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
      e.symm.toContinuousLinearMap.comp
        ((LinearMap.toContinuousLinearMap (jacobianMatrix p x).mulVecLin).comp
          e.toContinuousLinearMap) := rfl

/-- Coordinatewise action of `jacobianCLM p x` on a vector `v : EuclideanSpace ℝ (Fin 3)`. -/
@[simp, grind =]
theorem jacobianCLM_apply (p : RelapseParams) (x v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    jacobianCLM p x v i = ∑ j : Fin 3, jacobianMatrix p x i j * v j := by
  rw [jacobianCLM_def]
  rfl

/-- `jacobianCLM p x` is Hurwitz stable if and only if `jacobianMatrix p x` is Hurwitz stable. -/
theorem isHurwitzStable_jacobianCLM_iff (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    (jacobianCLM p x).IsHurwitzStable ↔ (jacobianMatrix p x).IsHurwitzStable := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hconj := ContinuousLinearMap.isHurwitzStable_conj_iff e.symm
    (LinearMap.toContinuousLinearMap (jacobianMatrix p x).mulVecLin)
  have heq : (e.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
      ((LinearMap.toContinuousLinearMap (jacobianMatrix p x).mulVecLin).comp
        (e.symm.symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ))) = jacobianCLM p x := by
    rw [jacobianCLM_def]
    rfl
  rw [heq, Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff] at hconj
  exact hconj

private lemma hasFDerivAt_rescaledReducingFactor_coord (p : RelapseParams)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 1 + p.ν * x 2 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledReducingFactor p (y 2))
      ((-(p.κ * p.ν) / (1 + p.ν * x 2) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + p.ν * s) p.ν (x 2) :=
    ((hasDerivAt_const (x 2) (1 : ℝ)).add ((hasDerivAt_id (x 2)).const_mul p.ν)).congr_deriv
      (by ring)
  have hdiv : HasDerivAt (rescaledReducingFactor p)
      (-(p.κ * p.ν) / (1 + p.ν * x 2) ^ 2) (x 2) := by
    have hfun : rescaledReducingFactor p = fun s ↦ p.κ / (1 + p.ν * s) :=
      funext (rescaledReducingFactor_def p)
    rw [hfun]
    exact ((hasDerivAt_const (x 2) p.κ).div hden hx).congr_deriv (by ring)
  have hcomp := hdiv.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
  refine hcomp.congr_fderiv ?_
  ext v
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_interaction (p : RelapseParams) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 1 + p.ν * x 2 ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
        p.β * rescaledReducingFactor p (y 2) * y 0 * y 1)
      (((p.β * p.κ) / (1 + p.ν * x 2) * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        ((p.β * p.κ) / (1 + p.ν * x 2) * x 0) • EuclideanSpace.proj (𝕜 := ℝ) 1 -
        ((p.β * p.κ) / (1 + p.ν * x 2) ^ 2 * x 0 * x 1 * p.ν) •
          EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
  have hg := hasFDerivAt_rescaledReducingFactor_coord p hx
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have hprod := (((hg.const_mul p.β).mul h0).mul h1)
  refine hprod.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, Pi.mul_apply, EuclideanSpace.coe_proj ℝ,
    smul_eq_mul, rescaledReducingFactor_def]
  ring

private lemma hasFDerivAt_relapse (p : RelapseParams) (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ p.φ * y 2 * y 1)
      ((p.φ * x 2) • EuclideanSpace.proj (𝕜 := ℝ) 1 +
        (p.φ * x 1) • EuclideanSpace.proj (𝕜 := ℝ) 2) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 2) x := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
  refine ((h2.const_mul p.φ).mul h1).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj ℝ, smul_eq_mul]
  ring

/-- Fréchet differentiability of `rescaledRHS p` at every point `x` where `1 + p.ν * x 2 ≠ 0`,
with derivative `jacobianCLM p x`. -/
theorem hasFDerivAt_rescaledRHS (p : RelapseParams) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : 1 + p.ν * x 2 ≠ 0) :
    HasFDerivAt (rescaledRHS p) (jacobianCLM p x) x := by
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hint := hasFDerivAt_interaction p hx
  have hrel := hasFDerivAt_relapse p x
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) x := (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) x := (EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2)
      (EuclideanSpace.proj (𝕜 := ℝ) 2) x := (EuclideanSpace.proj (𝕜 := ℝ) 2).hasFDerivAt
  have hc0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 0)
      ((EuclideanSpace.proj (𝕜 := ℝ) 0).comp (jacobianCLM p x)) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 0) =
        fun y ↦ p.μ - p.β * rescaledReducingFactor p (y 2) * y 0 * y 1 - p.μ * y 0 :=
      funext fun y ↦ rescaledRHS_apply_zero p y
    rw [hfun]
    refine (((hasFDerivAt_const p.μ x).sub hint).sub (h0.const_mul p.μ)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply, zero_apply,
      EuclideanSpace.coe_proj ℝ, jacobianCLM_apply, Fin.sum_univ_three,
      jacobianMatrix_apply_zero_zero, jacobianMatrix_apply_zero_one, jacobianMatrix_apply_zero_two,
      smul_eq_mul]
    ring
  have hc1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 1)
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).comp (jacobianCLM p x)) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 1) =
        fun y ↦ p.β * rescaledReducingFactor p (y 2) * y 0 * y 1 + p.φ * y 2 * y 1 -
          (p.μ + p.γ) * y 1 :=
      funext fun y ↦ rescaledRHS_apply_one p y
    rw [hfun]
    refine ((hint.add hrel).sub (h1.const_mul (p.μ + p.γ))).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj ℝ, jacobianCLM_apply, Fin.sum_univ_three,
      jacobianMatrix_apply_one_zero, jacobianMatrix_apply_one_one, jacobianMatrix_apply_one_two,
      smul_eq_mul]
    ring
  have hc2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 2)
      ((EuclideanSpace.proj (𝕜 := ℝ) 2).comp (jacobianCLM p x)) x := by
    have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ rescaledRHS p y 2) =
        fun y ↦ p.γ * y 1 - p.φ * y 2 * y 1 - p.μ * y 2 :=
      funext fun y ↦ rescaledRHS_apply_two p y
    rw [hfun]
    refine (((h1.const_mul p.γ).sub hrel).sub (h2.const_mul p.μ)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply, smul_apply,
      EuclideanSpace.coe_proj ℝ, jacobianCLM_apply, Fin.sum_univ_three,
      jacobianMatrix_apply_two_zero, jacobianMatrix_apply_two_one, jacobianMatrix_apply_two_two,
      smul_eq_mul]
    ring
  have hpi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ fun i : Fin 3 ↦ rescaledRHS p y i)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (jacobianCLM p x)) x :=
    hasFDerivAt_pi.mpr fun i ↦ by
      fin_cases i
      · exact hc0
      · exact hc1
      · exact hc2
  have hcomp := (e.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).hasFDerivAt.comp x hpi
  have hres : ((e.symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
      fun y i ↦ rescaledRHS p y i) = rescaledRHS p := by
    funext y
    ext i
    rfl
  rw [hres] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v i
  rfl

/-- Unconditional Fréchet differentiability of `rescaledRHS p` at the addiction-free equilibrium
`afe`. -/
theorem hasFDerivAt_rescaledRHS_afe (p : RelapseParams) :
    HasFDerivAt (rescaledRHS p) (jacobianCLM p afe) afe :=
  hasFDerivAt_rescaledRHS p (by simp)

/-! ### 3. Characteristic Polynomial and Eigenvalues of `jacobianAFE` -/

/-- Exact factored characteristic polynomial of `jacobianAFE p`:
`(X + C p.μ) ^ 2 * (X - C (p.β * p.κ - (p.μ + p.γ)))`. -/
theorem charpoly_jacobianAFE (p : RelapseParams) :
    (jacobianAFE p).charpoly =
      (X + C p.μ) ^ 2 * (X - C (p.β * p.κ - (p.μ + p.γ))) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [jacobianAFE_apply_zero_zero, jacobianAFE_apply_zero_one, jacobianAFE_apply_zero_two,
    jacobianAFE_apply_one_zero, jacobianAFE_apply_one_one, jacobianAFE_apply_one_two,
    jacobianAFE_apply_two_zero, jacobianAFE_apply_two_one, jacobianAFE_apply_two_two,
    map_add, map_sub, map_mul, map_neg, C_0]
  ring

/-- Complex root characterization of `(jacobianAFE p).charpoly`: its eigenvalues are `-p.μ` and
`p.β * p.κ - (p.μ + p.γ)`. -/
theorem aeval_charpoly_jacobianAFE_eq_zero_iff (p : RelapseParams) (z : ℂ) :
    aeval z (jacobianAFE p).charpoly = 0 ↔
      z = -(p.μ : ℂ) ∨ z = ((p.β * p.κ - (p.μ + p.γ) : ℝ) : ℂ) := by
  rw [charpoly_jacobianAFE, map_mul, map_pow, map_add, map_sub, aeval_X, aeval_C, aeval_C]
  simp only [mul_eq_zero, pow_eq_zero_iff two_ne_zero, Complex.coe_algebraMap]
  rw [add_eq_zero_iff_eq_neg, sub_eq_zero]

/-- Explicit eigenvector `![1, 0, 0]` of `jacobianAFE p` for eigenvalue `-p.μ`. -/
theorem jacobianAFE_mulVec_basis_zero (p : RelapseParams) :
    (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 ∧ jacobianAFE p *ᵥ ![1, 0, 0] = (-p.μ) • ![1, 0, 0] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit eigenvector `![0, 0, 1]` of `jacobianAFE p` for eigenvalue `-p.μ`. -/
theorem jacobianAFE_mulVec_basis_two (p : RelapseParams) :
    (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 ∧ jacobianAFE p *ᵥ ![0, 0, 1] = (-p.μ) • ![0, 0, 1] := by
  refine ⟨fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit eigenvector relation for `jacobianAFE p` at eigenvalue `p.β * p.κ - (p.μ + p.γ)`. -/
theorem jacobianAFE_mulVec_eigenvector (p : RelapseParams) :
    jacobianAFE p *ᵥ ![-(p.β * p.κ), p.β * p.κ - p.γ, p.γ] =
      (p.β * p.κ - (p.μ + p.γ)) • ![-(p.β * p.κ), p.β * p.κ - p.γ, p.γ] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Existence of a nonzero real eigenvector of `jacobianAFE p` for `p.β * p.κ - (p.μ + p.γ)`. -/
theorem exists_eigenvector_third_eigenvalue (p : RelapseParams) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ jacobianAFE p *ᵥ v = (p.β * p.κ - (p.μ + p.γ)) • v := by
  by_cases h : p.β * p.κ = 0 ∧ p.γ = 0
  · refine ⟨![0, 1, 0], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h.1, h.2]
  · refine ⟨![-(p.β * p.κ), p.β * p.κ - p.γ, p.γ], fun h0 ↦ h ?_,
      jacobianAFE_mulVec_eigenvector p⟩
    exact ⟨neg_eq_zero.mp (congrFun h0 0), congrFun h0 2⟩

/-! ### 4. Theorem 3.1: Spectral Stability, Nonlinear Decay, and Instability -/

/-- Spectral characterization of stability at `afe`: `jacobianAFE p` is Hurwitz stable if and
only if `R0 p < 1` (assuming `0 < p.μ` and `0 ≤ p.γ`). -/
theorem isHurwitzStable_jacobianAFE_iff {p : RelapseParams} (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) :
    (jacobianAFE p).IsHurwitzStable ↔ R0 p < 1 := by
  rw [Matrix.isHurwitzStable_iff]
  have hμγ : 0 < p.μ + p.γ := by linarith
  have hspec : (∀ z : ℂ, aeval z (jacobianAFE p).charpoly = 0 → z.re < 0) ↔
      p.β * p.κ - (p.μ + p.γ) < 0 := by
    constructor
    · intro h
      have h3 := h ((p.β * p.κ - (p.μ + p.γ) : ℝ) : ℂ)
        ((aeval_charpoly_jacobianAFE_eq_zero_iff p _).mpr (Or.inr rfl))
      simpa using h3
    · intro hlt z hz
      rcases (aeval_charpoly_jacobianAFE_eq_zero_iff p z).mp hz with rfl | rfl
      · simpa using hμ
      · simpa using hlt
  rw [hspec, R0_def, div_lt_one hμγ, sub_neg]

/-- **Local exponential stability of `afe` for general solutions of `rescaledRHS p`** when
`0 < p.μ`, `0 ≤ p.γ`, and `R0 p < 1`. -/
theorem exists_ball_localExpDecay_afe_of_R0_lt_one {p : RelapseParams}
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hR0 : R0 p < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (rescaledRHS p (x t)) (Ici 0) t) →
        ‖x 0 - afe‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - afe‖ < r ∧
          ‖x t - afe‖ ≤ K * Real.exp (-α * t) * ‖x 0 - afe‖ := by
  have hJ : (jacobianAFE p).IsHurwitzStable :=
    (isHurwitzStable_jacobianAFE_iff hμ hγ).mpr hR0
  have hCLM : (jacobianCLM p afe).IsHurwitzStable :=
    (isHurwitzStable_jacobianCLM_iff p afe).mpr (by rwa [jacobianMatrix_afe])
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (rescaledRHS_afe p) (hasFDerivAt_rescaledRHS_afe p) hCLM

/-- **Local exponential stability of `afe` along `relapseFlow hν`** inside
`ODE.massSimplex (Fin 3) 1` when `0 < p.μ`, `0 ≤ p.γ`, `0 ≤ p.ν`, and `R0 p < 1`. -/
theorem exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one {p : RelapseParams}
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hν : 0 ≤ p.ν) (hR0 : R0 p < 1) {r : ℝ} (hr : 0 < r) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ →
        ∀ t ≥ (0 : ℝ),
          relapseFlow hν t x₀ ∈ ODE.massSimplex (Fin 3) 1 ∧
          ‖relapseFlow hν t x₀ - afe‖ < r ∧
          ‖relapseFlow hν t x₀ - afe‖ ≤ K * Real.exp (-α * t) * ‖x₀ - afe‖ := by
  obtain ⟨δ, hδ, K, hK, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_afe_of_R0_lt_one hμ hγ hR0 hr
  refine ⟨δ, hδ, K, hK, α, hα, fun x₀ hx₀ hx₀_ball t ht ↦ ?_⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ relapseFlow hν s x₀
  have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (rescaledRHS p (u s)) (Ici 0) s :=
    fun s hs ↦ hasDerivWithinAt_relapseFlow hμ.le hγ hν hx₀ hs
  have hu_cont : ContinuousOn u (Ici 0) := fun s hs ↦ (hu_deriv s hs).continuousWithinAt
  have hu0 : u 0 = x₀ := by simp only [u, Flow.map_zero_apply]
  have hres := hdec u hu_cont hu_deriv (by simpa only [hu0] using hx₀_ball) t ht
  rw [hu0] at hres
  exact ⟨relapseFlow_mem_massSimplex hμ.le hγ hν hx₀ ht, hres.1, hres.2⟩

/-- **Local asymptotic convergence of `relapseFlow hν` to `afe`** inside
`ODE.massSimplex (Fin 3) 1` when `0 < p.μ`, `0 ≤ p.γ`, `0 ≤ p.ν`, and `R0 p < 1`. -/
theorem tendsto_relapseFlow_afe_of_R0_lt_one {p : RelapseParams}
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hν : 0 ≤ p.ν) (hR0 : R0 p < 1) :
    ∃ δ > (0 : ℝ), ∀ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ →
      Tendsto (fun t ↦ relapseFlow hν t x₀) atTop (𝓝 afe) := by
  obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
    exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one hμ hγ hν hR0 one_pos
  refine ⟨δ, hδ.1, fun x₀ hx₀ hx₀_ball ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x₀ - afe‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hdec x₀ hx₀ hx₀_ball t ht).2.2
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x₀ - afe‖

/-- **Lyapunov instability of `afe` on `ODE.massSimplex (Fin 3) 1`** along `relapseFlow hν` when
`0 < p.μ`, `0 ≤ p.γ, p.φ, p.ν`, and `1 < R0 p`. -/
theorem not_lyapunovStable_afe_of_one_lt_R0 {p : RelapseParams}
    (hμ : 0 < p.μ) (hγ : 0 ≤ p.γ) (hφ : 0 ≤ p.φ) (hν : 0 ≤ p.ν) (hR0 : 1 < R0 p) :
    ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ),
      ∃ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ ∧
        ∃ t ≥ (0 : ℝ), r ≤ ‖relapseFlow hν t x₀ - afe‖ := by
  have hμγ : 0 < p.μ + p.γ := by linarith
  have hβκ_gt : p.μ + p.γ < p.β * p.κ := by
    rw [R0_def, one_lt_div hμγ] at hR0
    exact hR0
  set lam : ℝ := p.β * p.κ - (p.μ + p.γ)
  have hlam : 0 < lam := sub_pos.mpr hβκ_gt
  have hβκ_pos : 0 < p.β * p.κ := by linarith
  have h1ν : 0 < 1 + p.ν := by linarith
  let η : ℝ := lam / 2
  have hη : 0 < η := half_pos hlam
  let r : ℝ := min (1 / 2) (lam / (2 * (p.β * p.κ) * (1 + p.ν)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_bound : (p.β * p.κ) * (1 + p.ν) * r ≤ η := by
    have hle : r ≤ lam / (2 * (p.β * p.κ) * (1 + p.ν)) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (p.β * p.κ) * (1 + p.ν))
    refine hmul.trans_eq ?_
    have hβ : p.β ≠ 0 := left_ne_zero_of_mul hβκ_pos.ne'
    have hκ : p.κ ≠ 0 := right_ne_zero_of_mul hβκ_pos.ne'
    dsimp [η]
    field_simp [hβ, hκ, h1ν.ne']
  refine ⟨r, hr, fun δ hδ ↦ ?_⟩
  let a₀ : ℝ := min (δ / 4) (r / 2)
  have ha₀_pos : 0 < a₀ := lt_min (by positivity) (half_pos hr)
  have ha₀_le_r : a₀ ≤ r / 2 := min_le_right _ _
  have ha₀_lt_one : a₀ < 1 := by
    have hr_half : r ≤ 1 / 2 := min_le_left _ _
    linarith
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 - a₀, a₀, 0]
  have hx₀_simp : x₀ ∈ ODE.massSimplex (Fin 3) 1 := by
    rw [ODE.mem_massSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - a₀; linarith
      · change 0 ≤ a₀; exact ha₀_pos.le
      · change (0 : ℝ) ≤ 0; exact le_rfl
    · rw [Fin.sum_univ_three]
      change (1 - a₀) + a₀ + 0 = 1
      ring
  have hx₀_dist : ‖x₀ - afe‖ < δ := by
    have hsq : ‖x₀ - afe‖ ^ 2 < δ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, afe_apply_zero, afe_apply_one, afe_apply_two]
      change (1 - a₀ - 1) ^ 2 + (a₀ - 0) ^ 2 + (0 - 0) ^ 2 < δ ^ 2
      have h2a : 2 * a₀ ^ 2 < δ ^ 2 := by
        have haδ : a₀ ≤ δ / 4 := min_le_left _ _
        nlinarith [sq_nonneg a₀, sq_nonneg δ]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq
  refine ⟨x₀, hx₀_simp, hx₀_dist, ?_⟩
  by_contra hstay
  push Not at hstay
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ relapseFlow hν s x₀
  have hineq : ∀ s ≥ (0 : ℝ), η * u s 1 ≤ rescaledRHS p (u s) 1 := fun s hs ↦ by
    have hus_simp : u s ∈ ODE.massSimplex (Fin 3) 1 :=
      relapseFlow_mem_massSimplex hμ.le hγ hν hx₀_simp hs
    have hus_ball : ‖u s - afe‖ < r := hstay s hs
    have hy0 : 1 - r ≤ u s 0 := by
      have h0 : |u s 0 - 1| ≤ ‖u s - afe‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs, afe_apply_zero] using
          PiLp.norm_apply_le (u s - afe) 0
      linarith [(abs_le.mp (h0.trans hus_ball.le)).1]
    have hy2 : u s 2 ≤ r := by
      have h2 : |u s 2| ≤ ‖u s - afe‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs, afe_apply_two] using
          PiLp.norm_apply_le (u s - afe) 2
      exact (abs_le.mp (h2.trans hus_ball.le)).2
    have hy_nn := (ODE.mem_massSimplex_iff.mp hus_simp).1
    have hden_pos : 0 < 1 + p.ν * u s 2 := by nlinarith [hy_nn 2]
    have hrate : η ≤ p.β * rescaledReducingFactor p (u s 2) * u s 0 + p.φ * u s 2 -
        (p.μ + p.γ) := by
      rw [rescaledReducingFactor_def]
      have hφ_nn : 0 ≤ p.φ * u s 2 := mul_nonneg hφ (hy_nn 2)
      have hdiv_ge : p.μ + p.γ + η ≤ (p.β * p.κ) * u s 0 / (1 + p.ν * u s 2) := by
        rw [le_div_iff₀ hden_pos]
        have h1 : (p.μ + p.γ + η) * p.ν * u s 2 ≤ (p.β * p.κ) * p.ν * r := by
          have hle1 : p.μ + p.γ + η ≤ p.β * p.κ := by dsimp [η, lam]; linarith
          exact mul_le_mul (mul_le_mul_of_nonneg_right hle1 hν) hy2 (hy_nn 2) (by positivity)
        have h2 : (p.β * p.κ) * (1 - r) ≤ (p.β * p.κ) * u s 0 :=
          mul_le_mul_of_nonneg_left hy0 hβκ_pos.le
        have h3 : (p.μ + p.γ + η) + η = p.β * p.κ := by dsimp [η, lam]; ring
        nlinarith
      linarith [show p.β * (p.κ / (1 + p.ν * u s 2)) * u s 0 =
        (p.β * p.κ) * u s 0 / (1 + p.ν * u s 2) by ring]
    rw [rescaledRHS_apply_one]
    have hmul := mul_le_mul_of_nonneg_right hrate (hy_nn 1)
    linarith
  let T : ℝ := (Real.log (r / a₀) + 1) / η
  have hr_div_a₀ : 2 ≤ r / a₀ := by
    rw [le_div_iff₀ ha₀_pos]
    linarith
  have hlog_pos : 0 < Real.log (r / a₀) := Real.log_pos (by linarith)
  have hT_pos : 0 < T := div_pos (by linarith) hη
  have hcont : ContinuousOn (fun s ↦ u s 1) (Icc 0 T) := by
    have hu_cont : ContinuousOn u (Ici 0) := fun s hs ↦
      (hasDerivWithinAt_relapseFlow hμ.le hγ hν hx₀_simp hs).continuousWithinAt
    exact (EuclideanSpace.proj 1).continuous.comp_continuousOn
      (hu_cont.mono Icc_subset_Ici_self)
  have hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt (fun τ ↦ u τ 1) (rescaledRHS p (u s) 1) s :=
    fun s hs ↦ by
      change HasDerivAt ((EuclideanSpace.proj 1) ∘ u)
        ((EuclideanSpace.proj 1) (rescaledRHS p (u s))) s
      exact (EuclideanSpace.proj 1).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_relapseFlow hμ.le hγ hν hx₀_simp hs.1)
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ -η)
    hT_pos.le hcont continuousOn_const intervalIntegrable_const hderiv
    (fun s hs ↦ by linarith [hineq s hs.1.le])
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_neg, neg_neg, mul_comm] at hcomp
  have hu0_1 : u 0 1 = a₀ := by
    simp only [u, Flow.map_zero_apply]
    rfl
  rw [hu0_1] at hcomp
  have hexp_gt : r / a₀ < Real.exp (T * η) := by
    have hmul : T * η = Real.log (r / a₀) + 1 := div_mul_cancel₀ _ hη.ne'
    calc r / a₀ = Real.exp (Real.log (r / a₀)) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (T * η) := Real.exp_lt_exp.mpr (by rw [hmul]; exact lt_add_one _)
  have ha₀_exp : r < a₀ * Real.exp (T * η) := by
    have h := mul_lt_mul_of_pos_left hexp_gt ha₀_pos
    rwa [mul_div_cancel₀ _ ha₀_pos.ne'] at h
  have huT_le : u T 1 ≤ ‖u T - afe‖ := by
    have hle : |u T 1| ≤ ‖u T - afe‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs, afe_apply_one] using
        PiLp.norm_apply_le (u T - afe) 1
    exact (le_abs_self (u T 1)).trans hle
  linarith [hstay T hT_pos.le]

/-! ### 5. Benchmark Non-Vacuity Witnesses on `paperFig2Params` -/

/-- Exact basic reproductive number formula on `paperFig2Params κ`: `R₀ = (60 / 19) * κ`. -/
theorem paperFig2_R0_eq (κ : ℝ) : R0 (paperFig2Params κ) = 60 / 19 * κ := by
  simp only [R0_def, paperFig2Params_def]
  ring

/-- Non-vacuity stability witness on `paperFig2Params (1 / 5)` (`R₀ = 12 / 19 < 1`):
`jacobianAFE` is Hurwitz stable and `relapseFlow` enjoys local exponential decay toward `afe` on
`ODE.massSimplex (Fin 3) 1`. -/
theorem paperFig2_afe_stable_witness {r : ℝ} (hr : 0 < r) :
    let p := paperFig2Params (1 / 5)
    let hν : 0 ≤ p.ν := by norm_num [p, paperFig2Params_def]
    p.IsNonneg ∧ R0 p = 12 / 19 ∧ R0 p < 1 ∧ (jacobianAFE p).IsHurwitzStable ∧
      ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ →
          ∀ t ≥ (0 : ℝ),
            relapseFlow hν t x₀ ∈ ODE.massSimplex (Fin 3) 1 ∧
            ‖relapseFlow hν t x₀ - afe‖ < r ∧
            ‖relapseFlow hν t x₀ - afe‖ ≤ K * Real.exp (-α * t) * ‖x₀ - afe‖ := by
  dsimp only
  set p := paperFig2Params (1 / 5)
  have hspec := paperFig2Params_spec (κ := 1 / 5) (by norm_num)
  have hR0_eq : R0 p = 12 / 19 := by
    rw [paperFig2_R0_eq]
    norm_num
  have hR0 : R0 p < 1 := by linarith
  have hμ : 0 < p.μ := hspec.1.2.1
  have hγ : 0 ≤ p.γ := hspec.1.2.2.1
  have hν : 0 ≤ p.ν := hspec.1.2.2.2.2.2.1
  exact ⟨hspec.1, hR0_eq, hR0, (isHurwitzStable_jacobianAFE_iff hμ hγ).mpr hR0,
    exists_ball_localExpDecay_relapseFlow_afe_of_R0_lt_one hμ hγ hν hR0 hr⟩

/-- Non-vacuity instability witness on `paperFig2Params (1 / 3)` (`R₀ = 20 / 19 > 1`):
`jacobianAFE` is not Hurwitz stable and `afe` is Lyapunov unstable for `relapseFlow` on
`ODE.massSimplex (Fin 3) 1`. -/
theorem paperFig2_afe_unstable_witness :
    let p := paperFig2Params (1 / 3)
    let hν : 0 ≤ p.ν := by norm_num [p, paperFig2Params_def]
    p.IsNonneg ∧ R0 p = 20 / 19 ∧ 1 < R0 p ∧ ¬ (jacobianAFE p).IsHurwitzStable ∧
      ∃ r > (0 : ℝ), ∀ δ > (0 : ℝ),
        ∃ x₀ ∈ ODE.massSimplex (Fin 3) 1, ‖x₀ - afe‖ < δ ∧
          ∃ t ≥ (0 : ℝ), r ≤ ‖relapseFlow hν t x₀ - afe‖ := by
  dsimp only
  set p := paperFig2Params (1 / 3)
  have hspec := paperFig2Params_spec (κ := 1 / 3) (by norm_num)
  have hR0_eq : R0 p = 20 / 19 := by
    rw [paperFig2_R0_eq]
    norm_num
  have hR0 : 1 < R0 p := by linarith
  have hμ : 0 < p.μ := hspec.1.2.1
  have hγ : 0 ≤ p.γ := hspec.1.2.2.1
  have hφ : 0 ≤ p.φ := hspec.1.2.2.2.1
  have hν : 0 ≤ p.ν := hspec.1.2.2.2.2.2.1
  have hnot : ¬ (jacobianAFE p).IsHurwitzStable := by
    rw [isHurwitzStable_jacobianAFE_iff hμ hγ]
    linarith
  exact ⟨hspec.1, hR0_eq, hR0, hnot,
    not_lyapunovStable_afe_of_one_lt_R0 hμ hγ hφ hν hR0⟩

end Papers.arxiv_2210_15481

end
