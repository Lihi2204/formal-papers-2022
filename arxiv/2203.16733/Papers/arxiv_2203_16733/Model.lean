module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Neuron Growth PDE-ODE Model, Moving-Domain Calculus, and Lyapunov Infrastructure

This module formalizes the mathematical model, parameter structures, finite-dimensional system
matrices, exact `2 × 2` Lyapunov-equation solver, moving-domain regularity and asymmetric
Schwarz–Clairaut calculus, and PDE/ODE solution predicates for `arXiv:2203.16733` ("Neuron Growth
Output-Feedback Control by PDE Backstepping" by Cenk Demir, Shumon Koga, and Miroslav Krstic).

All results are proved under standard Lean axioms.

## Main declarations

* `AxonParams`, `biologicalParams`: biological and linearized plant parameters with positivity
  hypotheses and the benchmark values from Table 1.
* `plantA`, `plantB`, `plantH`, `measC`, `observerGainVec`, `controllerGainVec`,
  `observerErrorMat`, `closedLoopMat`, `isHurwitzStable_observerErrorMat_iff`,
  `isHurwitzStable_closedLoopMat_iff`: `2 × 2` ODE system matrices and Routh–Hurwitz criteria.
* `exists_posDef_lyapunov_finTwo`: exact `2 × 2` Cayley–Hamilton continuous Lyapunov solver (used
  with `Matrix.IsHermitian.{minEigenvalue,maxEigenvalue}` from
  `PaperLib.Analysis.Matrix.HermitianInverse`).
* `movingDomain`, `halfPlanePos`, `spaceDeriv`, `spaceDeriv2`, `timeDeriv`, `IsMovingDomainReg`,
  `spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv`, `isMovingDomainReg_volterra_add`,
  `isMovingDomainReg_volterra_sub`, `isMovingDomainReg_sub_dotProduct`: moving-domain calculus,
  asymmetric Schwarz symmetry on `U ∩ halfPlanePos`, and `IsMovingDomainReg` closure laws.
* `HasBoundedAxonLength`, `HasBoundedGrowthSpeed`, `IsNonlinearPlantSol`, `refErrorPDE`,
  `refErrorState`, `refErrorInput`, `IsLinearizedPlantSol`, `IsObserverSol`, `IsObserverErrorSol`,
  `isObserverErrorSol_sub`, `IsObserverTargetSol`, `IsControllerTargetSol`, `spatialH1NormSq`,
  `spatialH1Norm`: assumptions, PDE/ODE solution predicates, and spatial `H¹` norm.

## Source correspondence

* Section 2 (Modeling of Axon Growth): `AxonParams`, `IsNonlinearPlantSol`, `refErrorPDE`,
  `refErrorState`, `refErrorInput`, `IsLinearizedPlantSol`, `plantA`, `plantB`, `plantH`.
* Section 3 (State Estimation Design): `HasBoundedAxonLength`, `HasBoundedGrowthSpeed`,
  `spatialH1NormSq`, `spatialH1Norm`, `measC`, `observerGainVec`, `IsObserverSol`,
  `IsObserverErrorSol`, `isObserverErrorSol_sub`, `IsObserverTargetSol`,
  `isHurwitzStable_observerErrorMat_iff`, `exists_posDef_lyapunov_finTwo`.
* Section 4 (Observer-Based Output-Feedback Control): `controllerGainVec`, `closedLoopMat`,
  `isHurwitzStable_closedLoopMat_iff`, `IsControllerTargetSol`.
* Section 5 (Numerical Simulation, Table 1): `biologicalParams`.

## Source discrepancy notes

* In Section 3, the moving-boundary reaction term in the observer
  target PDE is stated with coefficient `\dot{l}(t)(Q(x, l(t)) - P(x, l(t)))`; direct
  differentiation of `\tilde{w}(x, t) = \tilde{u}(x, t) - \int_x^{l(t)} Q(x, y) \tilde{u}(y, t) dy`
  yields `(D Q_y(x, l(t)) + (a - \dot{l}(t)) Q(x, l(t))) \tilde{w}(l(t), t)`.
* In Section 4, the observer-injection terms
  `-\phi(x - l(t))^\top (B \tilde{u}_x(l(t), t) + L C \tilde{X}(t))` arising from
  `-\phi(x - l(t))^\top \dot{\hat{X}}(t)` are included in `IsControllerTargetSol`, and the typo
  `x - \hat{X}(t) - l_s` / `\hat{X}(t) + l_s` in the definition of `E` is corrected to
  `x - l(t)` / `l(t)`.
-/

@[expose] public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### 1. Parameters, System Matrices, and `2 × 2` Routh–Hurwitz Criteria -/

section ParamsAndMatrices

/-- Biological and linearized parameters for the coupled PDE-ODE axon growth model. -/
structure AxonParams where
  /-- Diffusivity constant `D > 0`. -/
  D : ℝ
  /-- Axonal transport velocity `a > 0`. -/
  a : ℝ
  /-- Degradation rate `g > 0`. -/
  g : ℝ
  /-- Growth cone ratio `l_c > 0`. -/
  l_c : ℝ
  /-- Tubulin growth rate constant `r_g > 0`. -/
  r_g : ℝ
  /-- Microtubule polymerization rate constant `\tilde{r}_g > 0`. -/
  r_g_tilde : ℝ
  /-- Equilibrium tubulin concentration `c_\infty > 0`. -/
  c_inf : ℝ
  /-- Desired setpoint axon length `l_s > 0`. -/
  l_s : ℝ
  /-- Linearized growth-cone feedback coefficient `\tilde{a}`. -/
  a_tilde : ℝ
  /-- Boundary diffusivity-to-cone ratio `\beta = D / l_c > 0`. -/
  beta : ℝ
  hD : 0 < D
  ha : 0 < a
  hg : 0 < g
  hl_c : 0 < l_c
  hr_g : 0 < r_g
  hr_g_tilde : 0 < r_g_tilde
  hc_inf : 0 < c_inf
  hl_s : 0 < l_s
  hbeta : 0 < beta

/-- Benchmark biological constants from Table 1 (`D`, `a`, `g`, `l_c`, `r_g`, `r_g_tilde`, `c_inf`,
`l_s`), together with the physical linearization coefficients `beta = D / l_c` and
`a_tilde = (a - g * l_c - r_g * c_inf - r_g_tilde * l_c) / l_c`. -/
noncomputable def biologicalParams : AxonParams where
  D := (10 : ℝ) * 10 ^ (-6 : ℤ)
  a := (1 : ℝ) * 10 ^ (-8 : ℤ)
  g := (5 : ℝ) * 10 ^ (-7 : ℤ)
  l_c := (4 : ℝ) * 10 ^ (-6 : ℤ)
  r_g := (1.783 : ℝ) * 10 ^ (-5 : ℤ)
  r_g_tilde := 0.053
  c_inf := 0.0119
  l_s := (12 : ℝ) * 10 ^ (-6 : ℤ)
  a_tilde := ((1 : ℝ) * 10 ^ (-8 : ℤ) - (5 : ℝ) * 10 ^ (-7 : ℤ) * ((4 : ℝ) * 10 ^ (-6 : ℤ)) -
    (1.783 : ℝ) * 10 ^ (-5 : ℤ) * 0.0119 - 0.053 * ((4 : ℝ) * 10 ^ (-6 : ℤ))) /
    ((4 : ℝ) * 10 ^ (-6 : ℤ))
  beta := ((10 : ℝ) * 10 ^ (-6 : ℤ)) / ((4 : ℝ) * 10 ^ (-6 : ℤ))
  hD := by norm_num
  ha := by norm_num
  hg := by norm_num
  hl_c := by norm_num
  hr_g := by norm_num
  hr_g_tilde := by norm_num
  hc_inf := by norm_num
  hl_s := by norm_num
  hbeta := by norm_num

/-- Linearized `2 × 2` ODE state matrix `A = [[a_tilde, 0], [r_g, 0]]`. -/
def plantA (p : AxonParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => p.a_tilde
    | 1, 0 => p.r_g
    | _, _ => 0

/-- Linearized `2 × 1` ODE input vector `B = [-beta, 0]ᵀ`. -/
def plantB (p : AxonParams) : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => -p.beta
    | 1 => 0

/-- Linearized boundary coupling vector `H = [1, -(a - g * l_c) * c_inf / D]ᵀ`. -/
noncomputable def plantH (p : AxonParams) : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => 1
    | 1 => -((p.a - p.g * p.l_c) * p.c_inf / p.D)

/-- Measured ODE output row vector `C = [0, 1]`. -/
def measC : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => 0
    | 1 => 1

/-- Observer gain column vector `L = [l₁, l₂]ᵀ`. -/
def observerGainVec (l₁ l₂ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => l₁
    | 1 => l₂

/-- Controller gain row vector `K = [k₁, k₂]`. -/
def controllerGainVec (k₁ k₂ : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => k₁
    | 1 => k₂

/-- Observer error ODE matrix `A - L C`. -/
def observerErrorMat (p : AxonParams) (l₁ l₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  plantA p - Matrix.vecMulVec (observerGainVec l₁ l₂) measC

/-- Closed-loop ODE matrix `A + B K`. -/
def closedLoopMat (p : AxonParams) (k₁ k₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  plantA p + Matrix.vecMulVec (plantB p) (controllerGainVec k₁ k₂)

@[simp, grind =]
theorem plantA_apply (p : AxonParams) (i j : Fin 2) :
    plantA p i j = match i, j with | 0, 0 => p.a_tilde | 1, 0 => p.r_g | _, _ => 0 := rfl

@[simp, grind =]
theorem plantB_apply (p : AxonParams) (i : Fin 2) :
    plantB p i = match i with | 0 => -p.beta | 1 => 0 := rfl

@[simp, grind =]
theorem plantH_apply (p : AxonParams) (i : Fin 2) :
    plantH p i = match i with | 0 => 1 | 1 => -((p.a - p.g * p.l_c) * p.c_inf / p.D) := rfl

@[simp, grind =]
theorem measC_apply (i : Fin 2) :
    measC i = match i with | 0 => 0 | 1 => 1 := rfl

@[simp, grind =]
theorem observerGainVec_apply (l₁ l₂ : ℝ) (i : Fin 2) :
    observerGainVec l₁ l₂ i = match i with | 0 => l₁ | 1 => l₂ := rfl

@[simp, grind =]
theorem controllerGainVec_apply (k₁ k₂ : ℝ) (i : Fin 2) :
    controllerGainVec k₁ k₂ i = match i with | 0 => k₁ | 1 => k₂ := rfl

theorem observerErrorMat_def (p : AxonParams) (l₁ l₂ : ℝ) :
    observerErrorMat p l₁ l₂ = plantA p - Matrix.vecMulVec (observerGainVec l₁ l₂) measC := rfl

theorem closedLoopMat_def (p : AxonParams) (k₁ k₂ : ℝ) :
    closedLoopMat p k₁ k₂ = plantA p + Matrix.vecMulVec (plantB p) (controllerGainVec k₁ k₂) :=
  rfl

/-- Exact Routh–Hurwitz characterization of `observerErrorMat p l₁ l₂`. -/
theorem isHurwitzStable_observerErrorMat_iff (p : AxonParams) (l₁ l₂ : ℝ) :
    (observerErrorMat p l₁ l₂).IsHurwitzStable ↔ l₁ > p.a_tilde * l₂ / p.r_g ∧ l₂ > p.a_tilde := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  have htr : observerErrorMat p l₁ l₂ 0 0 + observerErrorMat p l₁ l₂ 1 1 = p.a_tilde - l₂ := by
    simp [observerErrorMat, Matrix.vecMulVec_apply]; ring
  have hdet : observerErrorMat p l₁ l₂ 0 0 * observerErrorMat p l₁ l₂ 1 1 -
      observerErrorMat p l₁ l₂ 0 1 * observerErrorMat p l₁ l₂ 1 0 =
      p.r_g * l₁ - p.a_tilde * l₂ := by
    simp [observerErrorMat, Matrix.vecMulVec_apply]; ring
  rw [htr, hdet]
  have hrg : 0 < p.r_g := p.hr_g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    rw [gt_iff_lt, div_lt_iff₀ hrg]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [gt_iff_lt, div_lt_iff₀ hrg] at h1
    linarith

/-- Exact Routh–Hurwitz characterization of `closedLoopMat p k₁ k₂`. -/
theorem isHurwitzStable_closedLoopMat_iff (p : AxonParams) (k₁ k₂ : ℝ) :
    (closedLoopMat p k₁ k₂).IsHurwitzStable ↔ k₁ > p.a_tilde / p.beta ∧ k₂ > 0 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  have htr : closedLoopMat p k₁ k₂ 0 0 + closedLoopMat p k₁ k₂ 1 1 =
      p.a_tilde - p.beta * k₁ := by
    simp [closedLoopMat, Matrix.vecMulVec_apply]; ring
  have hdet : closedLoopMat p k₁ k₂ 0 0 * closedLoopMat p k₁ k₂ 1 1 -
      closedLoopMat p k₁ k₂ 0 1 * closedLoopMat p k₁ k₂ 1 0 = p.beta * p.r_g * k₂ := by
    simp [closedLoopMat, Matrix.vecMulVec_apply]; ring
  rw [htr, hdet]
  have hbeta : 0 < p.beta := p.hbeta
  have hrg : 0 < p.r_g := p.hr_g
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [gt_iff_lt, div_lt_iff₀ hbeta]; linarith
    · exact pos_of_mul_pos_right h2 (mul_pos hbeta hrg).le
  · rintro ⟨h1, h2⟩
    rw [gt_iff_lt, div_lt_iff₀ hbeta] at h1
    exact ⟨by linarith, mul_pos (mul_pos hbeta hrg) h2⟩

end ParamsAndMatrices

/-! ### 2. Exact `2 × 2` Lyapunov Solver and Rayleigh–Ritz Spectral Bounds -/

section LyapunovSolver

private lemma cayley_hamilton_finTwo (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      -(M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply] <;> ring

private lemma cayley_hamilton_finTwo_comm (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (M - M.trace • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * M =
      -(M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply] <;> ring

/-- Exact closed-form continuous-time `2 × 2` Lyapunov equation solver: for any Hurwitz-stable
`M : Matrix (Fin 2) (Fin 2) ℝ` and positive-definite `Q : Matrix (Fin 2) (Fin 2) ℝ`, the matrix
`P = (1 / (2 * (-M.trace) * M.det)) • (M.det • Q + (M - M.trace • 1)ᵀ * Q * (M - M.trace • 1))`
is symmetric, positive definite, and satisfies `Mᵀ * P + P * M = -Q`. -/
theorem exists_posDef_lyapunov_finTwo {M Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : M.IsHurwitzStable) (hQ : Q.PosDef) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.IsSymm ∧ P.PosDef ∧ Mᵀ * P + P * M = -Q := by
  obtain ⟨htr, hdet⟩ := (Matrix.isHurwitzStable_fin_two_iff M).mp hM
  set t : ℝ := M.trace
  set d : ℝ := M.det
  set N : Matrix (Fin 2) (Fin 2) ℝ := M - t • 1
  set c : ℝ := 1 / (2 * (-t) * d)
  set S : Matrix (Fin 2) (Fin 2) ℝ := d • Q + Nᵀ * Q * N
  set P : Matrix (Fin 2) (Fin 2) ℝ := c • S
  have ht_neg : 0 < -t := neg_pos.mpr htr
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hQ_symm : Qᵀ = Q := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian i) j
  have hP_symm : P.IsSymm := by
    change Pᵀ = P
    dsimp [P, S]
    congr 1
    rw [Matrix.transpose_add, Matrix.transpose_smul, hQ_symm,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQ_symm,
      Matrix.mul_assoc]
  have hP_herm : P.IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP_symm i) j
  have hP_pos : P.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hP_herm fun v hv ↦ ?_
    have hvQ : 0 < v ⬝ᵥ Q *ᵥ v := by
      simpa [star_trivial] using hQ.dotProduct_mulVec_pos hv
    have hNvQ : 0 ≤ (N *ᵥ v) ⬝ᵥ Q *ᵥ (N *ᵥ v) := by
      simpa [star_trivial] using hQ.posSemidef.dotProduct_mulVec_nonneg (N *ᵥ v)
    have hquad : v ⬝ᵥ P *ᵥ v = c * (d * (v ⬝ᵥ Q *ᵥ v) + (N *ᵥ v) ⬝ᵥ Q *ᵥ (N *ᵥ v)) := by
      dsimp [P, S]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hcross : v ⬝ᵥ Nᵀ *ᵥ (Q *ᵥ (N *ᵥ v)) = (N *ᵥ v) ⬝ᵥ (Q *ᵥ (N *ᵥ v)) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hcross]
    simpa [star_trivial, hquad] using
      mul_pos hc_pos (add_pos_of_pos_of_nonneg (mul_pos hdet hvQ) hNvQ)
  have hNM : N * M = -(d • 1) := cayley_hamilton_finTwo_comm M
  have hMTN : Mᵀ * Nᵀ = -(d • 1) := by
    rw [← Matrix.transpose_mul, hNM, Matrix.transpose_neg, Matrix.transpose_smul,
      Matrix.transpose_one]
  have hlyap : Mᵀ * P + P * M = -Q := by
    have hS : Mᵀ * S + S * M = (2 * t * d) • Q := by
      dsimp [S]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMTN, Matrix.mul_assoc Nᵀ Q N,
        Matrix.mul_assoc Nᵀ (Q * N) M, Matrix.mul_assoc Q N M, hNM]
      simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, N, Matrix.transpose_sub, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, smul_sub, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    dsimp [P]
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hS, smul_smul]
    have hc_eq : c * (2 * t * d) = -1 := by
      dsimp [c]
      have hden : 2 * (-t) * d ≠ 0 := by nlinarith
      field_simp [hden]
      rw [div_self htr.ne]
    rw [hc_eq, neg_one_smul]
  exact ⟨P, hP_symm, hP_pos, hlyap⟩

end LyapunovSolver

/-! ### 3. Moving-Domain Regularity, Calculus, and Asymmetric Schwarz Symmetry -/

section MovingDomainCalculus

/-- Space-time moving domain `{(x, t) | 0 ≤ t ∧ 0 ≤ x ∧ x ≤ l t}`. -/
def movingDomain (l : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ l p.2}

/-- Closed upper half-plane `ℝ × [0, ∞)`. -/
def halfPlanePos : Set (ℝ × ℝ) :=
  (Set.univ : Set ℝ) ×ˢ Set.Ici (0 : ℝ)

/-- First spatial partial derivative `∂_x u(x, t)`. -/
noncomputable def spaceDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ u y t) x

/-- Second spatial partial derivative `∂_{xx} u(x, t)`. -/
noncomputable def spaceDeriv2 (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun y ↦ spaceDeriv u y t) x

/-- One-sided temporal partial derivative `∂_t u(x, t)` within `[0, ∞)`. -/
noncomputable def timeDeriv (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  derivWithin (fun s ↦ u x s) (Set.Ici 0) t

/-- Moving-domain PDE regularity: on an open neighborhood `U` of `movingDomain l`, both `u` and
its spatial derivative `∂_x u` are `C¹` on `U ∩ halfPlanePos`. -/
def IsMovingDomainReg (u : ℝ → ℝ → ℝ) (l : ℝ → ℝ) : Prop :=
  ∃ U : Set (ℝ × ℝ), IsOpen U ∧ movingDomain l ⊆ U ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos) ∧
    ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos)

theorem movingDomain_subset_halfPlanePos (l : ℝ → ℝ) : movingDomain l ⊆ halfPlanePos :=
  fun _ hp ↦ ⟨trivial, hp.1⟩

theorem mem_movingDomain_iff {l : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ movingDomain l ↔ 0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ l p.2 := Iff.rfl

theorem spaceDeriv_eq_partialFst (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv u x t = partialFst (Function.uncurry u) (x, t) := rfl

theorem spaceDeriv2_eq_partialFst (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    spaceDeriv2 u x t = partialFst (partialFst (Function.uncurry u)) (x, t) := rfl

theorem uniqueDiffOn_inter_halfPlanePos {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    UniqueDiffOn ℝ (U ∩ halfPlanePos) := by
  rw [Set.inter_comm]
  exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter hU

theorem hasDerivAt_fst_of_contDiffOn_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ halfPlanePos) :
    HasDerivAt (fun x ↦ F (x, p.2)) (fderivWithin ℝ F (U ∩ halfPlanePos) p (1, 0)) p.1 := by
  have hfd : HasFDerivWithinAt F (fderivWithin ℝ F (U ∩ halfPlanePos) p) (U ∩ halfPlanePos) p :=
    ((hF p hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hnhd : {x : ℝ | (x, p.2) ∈ U} ∈ 𝓝 p.1 :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)
  have hline : HasDerivAt (fun x : ℝ ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hmap : Set.MapsTo (fun x : ℝ ↦ (x, p.2)) {x : ℝ | (x, p.2) ∈ U} (U ∩ halfPlanePos) :=
    fun _ hx ↦ ⟨hx, trivial, hp.2.2⟩
  have hcomp := hfd.comp_hasDerivWithinAt p.1 (HasDerivAt.hasDerivWithinAt hline) hmap
  exact hcomp.hasDerivAt hnhd

theorem partialFst_eq_fderivWithin_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ halfPlanePos) :
    partialFst F p = fderivWithin ℝ F (U ∩ halfPlanePos) p (1, 0) :=
  (hasDerivAt_fst_of_contDiffOn_halfPlane hU hF hp).deriv

theorem hasDerivWithinAt_snd_of_contDiffOn_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ halfPlanePos) :
    HasDerivWithinAt (fun t ↦ F (p.1, t))
      (fderivWithin ℝ F (U ∩ halfPlanePos) p (0, 1)) (Set.Ici 0) p.2 := by
  have hfd : HasFDerivWithinAt F (fderivWithin ℝ F (U ∩ halfPlanePos) p) (U ∩ halfPlanePos) p :=
    ((hF p hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
  have hnhd : {t : ℝ | (p.1, t) ∈ U} ∈ 𝓝 p.2 :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hU.mem_nhds hp.1)
  have hline : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hmap : Set.MapsTo (fun t : ℝ ↦ (p.1, t))
      (Set.Ici 0 ∩ {t : ℝ | (p.1, t) ∈ U}) (U ∩ halfPlanePos) :=
    fun _ ht ↦ ⟨ht.2, trivial, ht.1⟩
  have hcomp := hfd.comp_hasDerivWithinAt p.2 (HasDerivAt.hasDerivWithinAt hline) hmap
  exact hcomp.mono_of_mem_nhdsWithin (Filter.inter_mem self_mem_nhdsWithin
    (nhdsWithin_le_nhds hnhd))

theorem derivWithin_snd_eq_fderivWithin_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) {p : ℝ × ℝ}
    (hp : p ∈ U ∩ halfPlanePos) :
    derivWithin (fun t ↦ F (p.1, t)) (Set.Ici 0) p.2 =
      fderivWithin ℝ F (U ∩ halfPlanePos) p (0, 1) :=
  (hasDerivWithinAt_snd_of_contDiffOn_halfPlane hU hF hp).derivWithin
    (uniqueDiffOn_Ici 0 p.2 hp.2.2)

theorem continuousOn_partialFst_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) :
    ContinuousOn (partialFst F) (U ∩ halfPlanePos) := by
  have hfd := (hF.continuousOn_fderivWithin (uniqueDiffOn_inter_halfPlanePos hU) le_rfl).clm_apply
    (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
  exact hfd.congr fun _ hp ↦ partialFst_eq_fderivWithin_halfPlane hU hF hp

theorem continuousOn_derivWithin_snd_halfPlane {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 1 F (U ∩ halfPlanePos)) :
    ContinuousOn (fun p ↦ derivWithin (fun t ↦ F (p.1, t)) (Set.Ici 0) p.2)
      (U ∩ halfPlanePos) := by
  have hfd := (hF.continuousOn_fderivWithin (uniqueDiffOn_inter_halfPlanePos hU) le_rfl).clm_apply
    (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
  exact hfd.congr fun _ hp ↦ derivWithin_snd_eq_fderivWithin_halfPlane hU hF hp

theorem hasDerivAt_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos)) {x t : ℝ}
    (hp : (x, t) ∈ U ∩ halfPlanePos) :
    HasDerivAt (fun y ↦ u y t) (spaceDeriv u x t) x := by
  have hd := hasDerivAt_fst_of_contDiffOn_halfPlane hU hu hp
  exact hd.congr_deriv hd.deriv.symm

theorem hasDerivWithinAt_timeDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos)) {x t : ℝ}
    (hp : (x, t) ∈ U ∩ halfPlanePos) :
    HasDerivWithinAt (fun s ↦ u x s) (timeDeriv u x t) (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_snd_of_contDiffOn_halfPlane hU hu hp
  exact hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici 0 t hp.2.2)).symm

theorem hasDerivAt_spaceDeriv2 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos)) {x t : ℝ}
    (hp : (x, t) ∈ U ∩ halfPlanePos) :
    HasDerivAt (fun y ↦ spaceDeriv u y t) (spaceDeriv2 u x t) x := by
  have hd := hasDerivAt_fst_of_contDiffOn_halfPlane hU hux hp
  exact hd.congr_deriv hd.deriv.symm

theorem hasDerivWithinAt_timeDeriv_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos)) {x t : ℝ}
    (hp : (x, t) ∈ U ∩ halfPlanePos) :
    HasDerivWithinAt (fun s ↦ spaceDeriv u x s) (timeDeriv (spaceDeriv u) x t) (Set.Ici 0) t := by
  have hd := hasDerivWithinAt_snd_of_contDiffOn_halfPlane hU hux hp
  exact hd.congr_deriv (hd.derivWithin (uniqueDiffOn_Ici 0 t hp.2.2)).symm

theorem continuousOn_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos)) :
    ContinuousOn (Function.uncurry (spaceDeriv u)) (U ∩ halfPlanePos) :=
  continuousOn_partialFst_halfPlane hU hu

theorem continuousOn_timeDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos)) :
    ContinuousOn (Function.uncurry (timeDeriv u)) (U ∩ halfPlanePos) :=
  continuousOn_derivWithin_snd_halfPlane hU hu

theorem continuousOn_spaceDeriv2 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos)) :
    ContinuousOn (Function.uncurry (spaceDeriv2 u)) (U ∩ halfPlanePos) :=
  continuousOn_partialFst_halfPlane hU hux

theorem continuousOn_timeDeriv_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U) {u : ℝ → ℝ → ℝ}
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos)) :
    ContinuousOn (Function.uncurry (timeDeriv (spaceDeriv u))) (U ∩ halfPlanePos) :=
  continuousOn_derivWithin_snd_halfPlane hU hux

/-- Asymmetric Schwarz–Clairaut mixed-partial derivative lemma on `U ∩ halfPlanePos`:
requiring only `C¹` regularity of `u` and `∂_x u` on `U ∩ halfPlanePos` (with no `∂_{tt} u`
assumed), `y ↦ timeDeriv u y t₀` is differentiable at `x₀` with derivative
`timeDeriv (spaceDeriv u) x₀ t₀` at both `t₀ = 0` and `t₀ > 0`. -/
theorem hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos))
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos))
    {x₀ t₀ : ℝ} (hp : (x₀, t₀) ∈ U ∩ halfPlanePos) :
    HasDerivAt (fun x ↦ timeDeriv u x t₀) (timeDeriv (spaceDeriv u) x₀ t₀) x₀ := by
  have hUxt := continuousOn_timeDeriv_spaceDeriv hU hux
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU (x₀, t₀) hp.1
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousWithinAt_iff.mp (hUxt (x₀, t₀) hp)
    (ε / 2) (half_pos hε)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
  simp only [Real.norm_eq_abs, smul_eq_mul]
  by_cases hx0 : x = x₀
  · subst hx0; simp
  have hmem : ∀ y ∈ uIcc x₀ x, ∀ t ∈ Icc t₀ (t₀ + r / 2), (y, t) ∈ U ∩ halfPlanePos := by
    intro y hy t ht
    have hyd : dist y x₀ < r := by
      rw [Real.dist_eq]
      exact (abs_sub_left_of_mem_uIcc hy).trans_lt (by simpa [Real.dist_eq] using hx)
    have htd : dist t t₀ < r := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    have hpb : (y, t) ∈ Metric.ball (x₀, t₀) r₁ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact (max_lt hyd htd).trans_le (min_le_left _ _)
    exact ⟨hball₁ hpb, trivial, hp.2.2.trans ht.1⟩
  have hmvt : ∀ k ∈ Ioo (0 : ℝ) (r / 2),
      |((u x (t₀ + k) - u x t₀) / k - (u x₀ (t₀ + k) - u x₀ t₀) / k) / (x - x₀) -
        timeDeriv (spaceDeriv u) x₀ t₀| < ε / 2 := by
    intro k hk
    let g : ℝ → ℝ := fun y ↦ u y (t₀ + k) - u y t₀
    have hg_cont : ContinuousOn g (uIcc x₀ x) := fun y hy ↦
      ((hasDerivAt_spaceDeriv hU hu
        (hmem y hy (t₀ + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩)).continuousAt.sub
        (hasDerivAt_spaceDeriv hU hu
          (hmem y hy t₀ ⟨le_rfl, by linarith⟩)).continuousAt).continuousWithinAt
    have hg_deriv : ∀ y ∈ uIcc x₀ x, HasDerivAt g
        (spaceDeriv u y (t₀ + k) - spaceDeriv u y t₀) y := fun y hy ↦
      (hasDerivAt_spaceDeriv hU hu
        (hmem y hy (t₀ + k) ⟨by linarith [hk.1], by linarith [hk.2]⟩)).sub
        (hasDerivAt_spaceDeriv hU hu (hmem y hy t₀ ⟨le_rfl, by linarith⟩))
    obtain ⟨c, hc_mem, hc_eq⟩ : ∃ c ∈ uIcc x₀ x,
        (g x - g x₀) / (x - x₀) = spaceDeriv u c (t₀ + k) - spaceDeriv u c t₀ := by
      rcases lt_or_gt_of_ne hx0 with hlt | hgt
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt
          (by simpa [uIcc_of_ge hlt.le] using hg_cont)
          (fun y hy ↦ (HasDerivAt.differentiableAt (hg_deriv y
            (uIcc_of_ge hlt.le ▸ Ioo_subset_Icc_self hy))).differentiableWithinAt)
        refine ⟨c, uIcc_of_ge hlt.le ▸ Ioo_subset_Icc_self hc, ?_⟩
        rw [← (hg_deriv c (uIcc_of_ge hlt.le ▸ Ioo_subset_Icc_self hc)).deriv, hslope]
        have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hlt.ne
        field_simp [hne]; ring
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hgt
          (by simpa [uIcc_of_le hgt.le] using hg_cont)
          (fun y hy ↦ (HasDerivAt.differentiableAt (hg_deriv y
            (uIcc_of_le hgt.le ▸ Ioo_subset_Icc_self hy))).differentiableWithinAt)
        refine ⟨c, uIcc_of_le hgt.le ▸ Ioo_subset_Icc_self hc, ?_⟩
        rw [← (hg_deriv c (uIcc_of_le hgt.le ▸ Ioo_subset_Icc_self hc)).deriv, hslope]
    have hsc_cont : ContinuousOn (fun t ↦ spaceDeriv u c t) (Icc t₀ (t₀ + k)) := fun t ht ↦
      ((hasDerivWithinAt_timeDeriv_spaceDeriv hU hux
        (hmem c hc_mem t ⟨ht.1, by linarith [ht.2, hk.2]⟩)).continuousWithinAt).mono
        fun _ hs ↦ hp.2.2.trans hs.1
    have hsc_diff : DifferentiableOn ℝ (fun s ↦ spaceDeriv u c s) (Ioo t₀ (t₀ + k)) :=
      fun t ht ↦ (HasDerivAt.differentiableAt
        ((hasDerivWithinAt_timeDeriv_spaceDeriv hU hux
          (hmem c hc_mem t ⟨ht.1.le, by linarith [ht.2, hk.2]⟩)).hasDerivAt
          (Ici_mem_nhds (hp.2.2.trans_lt ht.1)))).differentiableWithinAt
    obtain ⟨τ, hτ, hτ_slope⟩ := exists_deriv_eq_slope (fun t ↦ spaceDeriv u c t)
      (by linarith [hk.1]) hsc_cont hsc_diff
    have hτ_mem : (c, τ) ∈ U ∩ halfPlanePos :=
      hmem c hc_mem τ ⟨hτ.1.le, by linarith [hτ.2, hk.2]⟩
    have hτ_deriv : deriv (fun s ↦ spaceDeriv u c s) τ = timeDeriv (spaceDeriv u) c τ :=
      ((hasDerivWithinAt_timeDeriv_spaceDeriv hU hux hτ_mem).hasDerivAt
        (Ici_mem_nhds (hp.2.2.trans_lt hτ.1))).deriv
    have hident : ((u x (t₀ + k) - u x t₀) / k - (u x₀ (t₀ + k) - u x₀ t₀) / k) / (x - x₀) =
        timeDeriv (spaceDeriv u) c τ := by
      have hk0 : k ≠ 0 := hk.1.ne'
      calc
        ((u x (t₀ + k) - u x t₀) / k - (u x₀ (t₀ + k) - u x₀ t₀) / k) / (x - x₀)
            = ((g x - g x₀) / (x - x₀)) / k := by dsimp [g]; field_simp [hk0]
        _ = (spaceDeriv u c (t₀ + k) - spaceDeriv u c t₀) / k := by rw [hc_eq]
        _ = (spaceDeriv u c (t₀ + k) - spaceDeriv u c t₀) / (t₀ + k - t₀) := by ring_nf
        _ = deriv (fun s ↦ spaceDeriv u c s) τ := hτ_slope.symm
        _ = timeDeriv (spaceDeriv u) c τ := hτ_deriv
    rw [hident]
    have hcdist : dist c x₀ < r₂ := by
      rw [Real.dist_eq]
      exact (lt_of_le_of_lt (abs_sub_left_of_mem_uIcc hc_mem)
        (Real.dist_eq x x₀ ▸ Metric.mem_ball.mp hx)).trans_le (min_le_right _ _)
    have hτdist : dist τ t₀ < r₂ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
      exact (by linarith [hτ.2, hk.2] : τ - t₀ < r).trans_le (min_le_right _ _)
    have hpdist : dist (c, τ) (x₀, t₀) < r₂ := by rw [Prod.dist_eq]; exact max_lt hcdist hτdist
    simpa [Real.dist_eq] using hball₂ hτ_mem hpdist
  have harg : Tendsto (fun k : ℝ ↦ t₀ + k) (𝓝[>] 0) (𝓝[Set.Ici 0 \ {t₀}] t₀) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun k : ℝ ↦ t₀ + k) (𝓝[>] 0) (𝓝 (t₀ + 0)) :=
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
      exact ⟨hp.2.2.trans (by linarith), by simp [hk.ne']⟩
  have htend_x : Tendsto (fun k ↦ (u x (t₀ + k) - u x t₀) / k) (𝓝[>] 0)
      (𝓝 (timeDeriv u x t₀)) := by
    have hdx := hasDerivWithinAt_timeDeriv hU hu (hmem x right_mem_uIcc t₀ ⟨le_rfl, by linarith⟩)
    simpa [Function.comp_def, slope_def_field, add_sub_cancel_left] using
      (hasDerivWithinAt_iff_tendsto_slope.mp hdx).comp harg
  have htend_x₀ : Tendsto (fun k ↦ (u x₀ (t₀ + k) - u x₀ t₀) / k) (𝓝[>] 0)
      (𝓝 (timeDeriv u x₀ t₀)) := by
    have hdx₀ := hasDerivWithinAt_timeDeriv hU hu hp
    simpa [Function.comp_def, slope_def_field, add_sub_cancel_left] using
      (hasDerivWithinAt_iff_tendsto_slope.mp hdx₀).comp harg
  have htend_q : Tendsto (fun k ↦ |((u x (t₀ + k) - u x t₀) / k -
      (u x₀ (t₀ + k) - u x₀ t₀) / k) / (x - x₀) - timeDeriv (spaceDeriv u) x₀ t₀|) (𝓝[>] 0)
      (𝓝 |(timeDeriv u x t₀ - timeDeriv u x₀ t₀) / (x - x₀) -
        timeDeriv (spaceDeriv u) x₀ t₀|) :=
    (((htend_x.sub htend_x₀).div_const (x - x₀)).sub_const _).abs
  have hle_slope : |(timeDeriv u x t₀ - timeDeriv u x₀ t₀) / (x - x₀) -
      timeDeriv (spaceDeriv u) x₀ t₀| ≤ ε / 2 := by
    refine le_of_tendsto htend_q ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr))]
      with k hk0 hkr
    exact (hmvt k ⟨hk0, hkr⟩).le
  have hmul := mul_le_mul_of_nonneg_right hle_slope (abs_nonneg (x - x₀))
  have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx0
  have heq : |(timeDeriv u x t₀ - timeDeriv u x₀ t₀) / (x - x₀) -
      timeDeriv (spaceDeriv u) x₀ t₀| * |x - x₀| =
      |timeDeriv u x t₀ - timeDeriv u x₀ t₀ - (x - x₀) * timeDeriv (spaceDeriv u) x₀ t₀| := by
    rw [← abs_mul]; congr 1; field_simp [hne]
  rw [heq] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) (abs_nonneg _))

/-- Asymmetric Schwarz–Clairaut symmetry `∂_x (∂_t u) = ∂_t (∂_x u)` on `U ∩ halfPlanePos`. -/
theorem spaceDeriv_timeDeriv_eq_timeDeriv_spaceDeriv {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ∩ halfPlanePos))
    (hux : ContDiffOn ℝ 1 (partialFst (Function.uncurry u)) (U ∩ halfPlanePos))
    {x₀ t₀ : ℝ} (hp : (x₀, t₀) ∈ U ∩ halfPlanePos) :
    spaceDeriv (timeDeriv u) x₀ t₀ = timeDeriv (spaceDeriv u) x₀ t₀ :=
  (hasDerivAt_timeDeriv_eq_timeDeriv_spaceDeriv hU hu hux hp).deriv

theorem isMovingDomainReg_add {u v : ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    (hu : IsMovingDomainReg u l) (hv : IsMovingDomainReg v l) :
    IsMovingDomainReg (fun x t ↦ u x t + v x t) l := by
  rcases hu with ⟨U₁, hU₁, hl₁, hu₁, hux₁⟩
  rcases hv with ⟨U₂, hU₂, hl₂, hv₂, hvx₂⟩
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, Set.subset_inter hl₁ hl₂, ?_, ?_⟩
  · have heq : Function.uncurry (fun x t ↦ u x t + v x t) =
        fun p ↦ Function.uncurry u p + Function.uncurry v p := rfl
    rw [heq]
    exact (hu₁.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).add
      (hv₂.mono (Set.inter_subset_inter_left _ Set.inter_subset_right))
  · have hcongr : Set.EqOn (partialFst (Function.uncurry fun x t ↦ u x t + v x t))
        (fun p ↦ partialFst (Function.uncurry u) p + partialFst (Function.uncurry v) p)
        ((U₁ ∩ U₂) ∩ halfPlanePos) := by
      intro p hp
      have h1 := hasDerivAt_fst_of_contDiffOn_halfPlane hU₁ hu₁ ⟨hp.1.1, hp.2⟩
      have h2 := hasDerivAt_fst_of_contDiffOn_halfPlane hU₂ hv₂ ⟨hp.1.2, hp.2⟩
      exact partialFst_add h1.differentiableAt h2.differentiableAt
    exact ((hux₁.mono (Set.inter_subset_inter_left _ Set.inter_subset_left)).add
      (hvx₂.mono (Set.inter_subset_inter_left _ Set.inter_subset_right))).congr hcongr

theorem isMovingDomainReg_neg {u : ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    (hu : IsMovingDomainReg u l) :
    IsMovingDomainReg (fun x t ↦ -u x t) l := by
  rcases hu with ⟨U, hU, hl, hu1, hux1⟩
  refine ⟨U, hU, hl, ?_, ?_⟩
  · have heq : Function.uncurry (fun x t ↦ -u x t) = fun p ↦ -Function.uncurry u p := rfl
    rw [heq]; exact hu1.neg
  · have heq : partialFst (Function.uncurry fun x t ↦ -u x t) =
        fun p ↦ -partialFst (Function.uncurry u) p := by
      ext p; exact partialFst_neg (Function.uncurry u) p
    rw [heq]; exact hux1.neg

theorem isMovingDomainReg_sub {u v : ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    (hu : IsMovingDomainReg u l) (hv : IsMovingDomainReg v l) :
    IsMovingDomainReg (fun x t ↦ u x t - v x t) l := by
  simpa only [sub_eq_add_neg] using isMovingDomainReg_add hu (isMovingDomainReg_neg hv)

theorem isMovingDomainReg_dotProduct_shift {φ : ℝ → Fin 2 → ℝ} {X : ℝ → Fin 2 → ℝ}
    {l : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hl : ContDiffOn ℝ 1 l (Set.Ici 0))
    (hX : ContDiffOn ℝ 1 X (Set.Ici 0)) :
    IsMovingDomainReg (fun x t ↦ dotProduct (φ (x - l t)) (X t)) l := by
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_⟩
  · have harg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - l p.2) (Set.univ ∩ halfPlanePos) :=
      contDiffOn_fst.sub (hl.comp contDiffOn_snd fun _ hp ↦ hp.2.2)
    have hφc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ φ (p.1 - l p.2)) (Set.univ ∩ halfPlanePos) :=
      (hφ.of_le (by norm_num)).comp_contDiffOn harg
    have hXc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ X p.2) (Set.univ ∩ halfPlanePos) :=
      hX.comp contDiffOn_snd fun _ hp ↦ hp.2.2
    have heq : Function.uncurry (fun x t ↦ dotProduct (φ (x - l t)) (X t)) =
        fun p ↦ ∑ i : Fin 2, φ (p.1 - l p.2) i * X p.2 i := by
      ext p; simp [dotProduct]; rfl
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      ((contDiffOn_pi.mp hφc i).mul (contDiffOn_pi.mp hXc i))
  · have hφd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
    have harg : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - l p.2) (Set.univ ∩ halfPlanePos) :=
      contDiffOn_fst.sub (hl.comp contDiffOn_snd fun _ hp ↦ hp.2.2)
    have hdφc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv φ (p.1 - l p.2))
        (Set.univ ∩ halfPlanePos) := hφd.comp_contDiffOn harg
    have hXc : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ X p.2) (Set.univ ∩ halfPlanePos) :=
      hX.comp contDiffOn_snd fun _ hp ↦ hp.2.2
    have heq : partialFst (Function.uncurry fun x t ↦ dotProduct (φ (x - l t)) (X t)) =
        fun p ↦ ∑ i : Fin 2, deriv φ (p.1 - l p.2) i * X p.2 i := by
      ext ⟨x, t⟩
      have hderiv : HasDerivAt (fun y ↦ dotProduct (φ (y - l t)) (X t))
          (∑ i : Fin 2, deriv φ (x - l t) i * X t i) x := by
        have h1 : HasDerivAt (fun y ↦ φ (y - l t)) (deriv φ (x - l t)) x := by
          have hs : HasDerivAt (fun y : ℝ ↦ y - l t) 1 x := (hasDerivAt_id x).sub_const (l t)
          have hf : HasDerivAt φ (deriv φ (x - l t)) (x - l t) :=
            (hφ.differentiable (by norm_num) (x - l t)).hasDerivAt
          simpa [Function.comp_def] using hf.scomp x hs
        have hc : ∀ i : Fin 2, HasDerivAt (fun y ↦ φ (y - l t) i) (deriv φ (x - l t) i) x :=
          fun i ↦ by
            simpa [Function.comp_def] using
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
                i).hasFDerivAt.comp_hasDerivAt x h1
        simpa [dotProduct, Fin.sum_univ_two] using
          ((hc 0).mul_const (X t 0)).fun_add ((hc 1).mul_const (X t 1))
      exact hderiv.deriv
    rw [heq]
    exact ContDiffOn.sum fun i _ ↦
      ((contDiffOn_pi.mp hdφc i).mul (contDiffOn_pi.mp hXc i))

theorem isMovingDomainReg_sub_dotProduct {u : ℝ → ℝ → ℝ} {φ : ℝ → Fin 2 → ℝ}
    {X : ℝ → Fin 2 → ℝ} {l : ℝ → ℝ} (hu : IsMovingDomainReg u l) (hφ : ContDiff ℝ 2 φ)
    (hl : ContDiffOn ℝ 1 l (Set.Ici 0)) (hX : ContDiffOn ℝ 1 X (Set.Ici 0)) :
    IsMovingDomainReg (fun x t ↦ u x t - dotProduct (φ (x - l t)) (X t)) l :=
  isMovingDomainReg_sub hu (isMovingDomainReg_dotProduct_shift hφ hl hX)

private lemma contDiffOn_halfPlane_of_slices {a b c d : ℝ} {G Gx Gt : ℝ × ℝ → ℝ}
    (hGx : ContinuousOn Gx (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)))
    (hGt : ContinuousOn Gt (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)))
    (hdx : ∀ p ∈ Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0),
      HasDerivAt (fun y ↦ G (y, p.2)) (Gx p) p.1)
    (hdt : ∀ p ∈ Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0),
      HasDerivWithinAt (fun s ↦ G (p.1, s)) (Gt p) (Ioo c d ∩ Set.Ici 0) p.2) :
    ContDiffOn ℝ 1 G (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)) ∧
      Set.EqOn (partialFst G) Gx (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)) := by
  let I : Set ℝ := Ioo a b
  let J₀ : Set ℝ := Ioo c d ∩ Set.Ici 0
  let S : Set (ℝ × ℝ) := I ×ˢ J₀
  have hS_uniq : UniqueDiffOn ℝ S := by
    refine isOpen_Ioo.uniqueDiffOn.prod ?_
    dsimp only [J₀]; rw [Set.inter_comm]
    exact (uniqueDiffOn_Ici 0).inter isOpen_Ioo
  have hfd : ∀ p₀ ∈ S, HasFDerivWithinAt G
      (Gx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Gt p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) S p₀ := by
    rintro ⟨x₀, t₀⟩ hp₀
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousWithinAt_iff.mp (hGx (x₀, t₀) hp₀)
      (ε / 2) (half_pos hε)
    have hdt₀ := Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hdt (x₀, t₀) hp₀))
      (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.mp hdt₀
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (x₀, t₀) hδ)]
      with ⟨x, t⟩ hp hpb
    have hpb_norm : ‖(x, t) - (x₀, t₀)‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hpb
    have hxd : |x - x₀| < δ₁ :=
      (norm_fst_le ((x, t) - (x₀, t₀))).trans_lt (hpb_norm.trans_le (min_le_left _ _))
    have htd₁ : |t - t₀| < δ₁ :=
      (norm_snd_le ((x, t) - (x₀, t₀))).trans_lt (hpb_norm.trans_le (min_le_left _ _))
    have htd₂ : t ∈ Metric.ball t₀ δ₂ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_snd_le ((x, t) - (x₀, t₀))).trans_lt (hpb_norm.trans_le (min_le_right _ _))
    have ht_est : |G (x₀, t) - G (x₀, t₀) - (t - t₀) * Gt (x₀, t₀)| ≤ (ε / 2) * |t - t₀| := by
      simpa [Real.norm_eq_abs, smul_eq_mul] using hball₂ ⟨htd₂, hp.2⟩
    let g : ℝ → ℝ := fun y ↦ G (y, t) - y * Gx (x₀, t₀)
    have hg_deriv : ∀ y ∈ uIcc x₀ x,
        HasDerivWithinAt g (Gx (y, t) - Gx (x₀, t₀)) (uIcc x₀ x) y := by
      intro y hy
      have hyI : y ∈ I := convex_Ioo a b |>.ordConnected.uIcc_subset hp₀.1 hp.1 hy
      have hlin : HasDerivAt (fun z : ℝ ↦ z * Gx (x₀, t₀)) (Gx (x₀, t₀)) y := by
        simpa using (hasDerivAt_id y).mul_const (Gx (x₀, t₀))
      exact ((hdx (y, t) ⟨hyI, hp.2⟩).sub hlin).hasDerivWithinAt
    have hg_bound : ∀ y ∈ uIcc x₀ x, ‖Gx (y, t) - Gx (x₀, t₀)‖ ≤ ε / 2 := by
      intro y hy
      have hyI : y ∈ I := convex_Ioo a b |>.ordConnected.uIcc_subset hp₀.1 hp.1 hy
      have hyd : dist y x₀ < δ₁ := Real.dist_eq y x₀ ▸ (abs_sub_left_of_mem_uIcc hy).trans_lt hxd
      have hpd : dist (y, t) (x₀, t₀) < δ₁ := by
        rw [Prod.dist_eq]; exact max_lt hyd (Real.dist_eq t t₀ ▸ htd₁)
      rw [← dist_eq_norm]
      exact (hball₁ (x := (y, t)) ⟨hyI, hp.2⟩ hpd).le
    have hx_est := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
      (convex_uIcc x₀ x) left_mem_uIcc right_mem_uIcc
    have hgx : g x - g x₀ = G (x, t) - G (x₀, t) - (x - x₀) * Gx (x₀, t₀) := by dsimp [g]; ring
    rw [hgx, Real.norm_eq_abs, Real.norm_eq_abs] at hx_est
    have hsplit : G (x, t) - G (x₀, t₀) -
        (Gx (x₀, t₀) * (x - x₀) + Gt (x₀, t₀) * (t - t₀)) =
        (G (x, t) - G (x₀, t) - (x - x₀) * Gx (x₀, t₀)) +
          (G (x₀, t) - G (x₀, t₀) - (t - t₀) * Gt (x₀, t₀)) := by ring
    have hxn : |x - x₀| ≤ ‖(x, t) - (x₀, t₀)‖ := norm_fst_le ((x, t) - (x₀, t₀))
    have htn : |t - t₀| ≤ ‖(x, t) - (x₀, t₀)‖ := norm_snd_le ((x, t) - (x₀, t₀))
    have h1 : |G (x, t) - G (x₀, t) - (x - x₀) * Gx (x₀, t₀)| ≤
        (ε / 2) * ‖(x, t) - (x₀, t₀)‖ :=
      hx_est.trans (mul_le_mul_of_nonneg_left hxn (half_pos hε).le)
    have h2 : |G (x₀, t) - G (x₀, t₀) - (t - t₀) * Gt (x₀, t₀)| ≤
        (ε / 2) * ‖(x, t) - (x₀, t₀)‖ :=
      ht_est.trans (mul_le_mul_of_nonneg_left htn (half_pos hε).le)
    change ‖G (x, t) - G (x₀, t₀) - (Gx (x₀, t₀) * (x - x₀) + Gt (x₀, t₀) * (t - t₀))‖ ≤
      ε * ‖(x, t) - (x₀, t₀)‖
    rw [Real.norm_eq_abs, hsplit]
    linarith [abs_add_le (G (x, t) - G (x₀, t) - (x - x₀) * Gx (x₀, t₀))
      (G (x₀, t) - G (x₀, t₀) - (t - t₀) * Gt (x₀, t₀))]
  refine ⟨?_, fun p hp ↦ (hdx p hp).deriv⟩
  have hdiff : DifferentiableOn ℝ G S := fun p hp ↦ (hfd p hp).differentiableWithinAt
  have hcont : ContinuousOn (fderivWithin ℝ G S) S := by
    have hmap : ContinuousOn
        (fun p : ℝ × ℝ ↦ Gx p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          Gt p • ContinuousLinearMap.snd ℝ ℝ ℝ) S :=
      (hGx.smul continuousOn_const).add (hGt.smul continuousOn_const)
    exact hmap.congr fun p hp ↦ (hfd p hp).fderivWithin (hS_uniq p hp)
  exact contDiffOn_succ_of_fderivWithin hdiff (fun h ↦ by simp at h)
    (contDiffOn_zero.mpr hcont)

private lemma exists_Icc_subinterval_J0 {c d t₀ δ : ℝ} (ht₀ : t₀ ∈ Ioo c d ∩ Set.Ici 0)
    (hδ : 0 < δ) :
    ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ t₀ ∈ Icc t₁ t₂ ∧ Icc t₁ t₂ ⊆ Ioo c d ∩ Set.Ici 0 ∧
      Icc t₁ t₂ ∈ 𝓝[Ioo c d ∩ Set.Ici 0] t₀ ∧ ∀ t ∈ Icc t₁ t₂, |t - t₀| < δ := by
  by_cases ht : t₀ = 0
  · subst ht
    set η : ℝ := min (δ / 2) (d / 2)
    have hη : 0 < η := lt_min (half_pos hδ) (half_pos ht₀.1.2)
    refine ⟨0, η, hη, ⟨le_rfl, hη.le⟩, fun t ht ↦ ⟨⟨by linarith [ht₀.1.1, ht.1],
      by linarith [ht.2, min_le_right (δ / 2) (d / 2), ht₀.1.2]⟩, ht.1⟩, ?_, fun t ht ↦ ?_⟩
    · rw [Metric.mem_nhdsWithin_iff]
      refine ⟨η, hη, fun t ht ↦ ⟨ht.2.2, ?_⟩⟩
      have hle : |t| < η := by simpa [Real.dist_eq] using ht.1
      linarith [(abs_lt.mp hle).2]
    · rw [sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  · have htpos : 0 < t₀ := lt_of_le_of_ne ht₀.2 (Ne.symm ht)
    set η : ℝ := min (δ / 2) (min (t₀ / 2) (min ((t₀ - c) / 2) ((d - t₀) / 2)))
    have hη : 0 < η := lt_min (half_pos hδ)
      (lt_min (half_pos htpos) (lt_min (half_pos (sub_pos.mpr ht₀.1.1))
        (half_pos (sub_pos.mpr ht₀.1.2))))
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ (t₀ - c) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hη4 : η ≤ (d - t₀) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨t₀ - η, t₀ + η, by linarith, ⟨by linarith, by linarith⟩,
      fun t ht ↦ ⟨⟨by linarith [ht.1, ht₀.1.1, hη3], by linarith [ht.2, ht₀.1.2, hη4]⟩,
        by change 0 ≤ t; linarith [ht.1, hη2, htpos]⟩, ?_, fun t ht ↦ ?_⟩
    · rw [Metric.mem_nhdsWithin_iff]
      refine ⟨η, hη, fun t ht ↦ ?_⟩
      have hle : |t - t₀| < η := by simpa [Real.dist_eq] using ht.1
      exact ⟨by linarith [(abs_lt.mp hle).1], by linarith [(abs_lt.mp hle).2]⟩
    · rw [abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma volterra_contDiffOn_rect {a b c d : ℝ} {K u : ℝ → ℝ → ℝ} {l : ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 (Function.uncurry K) (Ioo a b ×ˢ Ioo a b))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)))
    (hl : ContDiffOn ℝ 1 l (Ioo c d ∩ Set.Ici 0))
    (hl_map : Set.MapsTo l (Ioo c d ∩ Set.Ici 0) (Ioo a b)) :
    ContDiffOn ℝ 1 (Function.uncurry fun x t ↦ ∫ y in x..(l t), K x y * u y t)
        (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)) ∧
      Set.EqOn (partialFst (Function.uncurry fun x t ↦ ∫ y in x..(l t), K x y * u y t))
        (fun p ↦ -K p.1 p.1 * u p.1 p.2 +
          ∫ y in p.1..(l p.2), partialFst (Function.uncurry K) (p.1, y) * u y p.2)
        (Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0)) := by
  let I : Set ℝ := Ioo a b
  let J₀ : Set ℝ := Ioo c d ∩ Set.Ici 0
  let S : Set (ℝ × ℝ) := I ×ˢ J₀
  have hJ₀_uniq : UniqueDiffOn ℝ J₀ := by
    dsimp only [J₀]; rw [Set.inter_comm]; exact (uniqueDiffOn_Ici 0).inter isOpen_Ioo
  have hS_uniq : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod hJ₀_uniq
  let Kx : ℝ → ℝ → ℝ := fun x y ↦ partialFst (Function.uncurry K) (x, y)
  have hKx_cont : ContinuousOn (Function.uncurry Kx) (I ×ˢ I) := by
    have hfd := (hK.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) le_rfl).clm_apply
      (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))
    exact hfd.congr fun p hp ↦ hK.partialFst_eq_fderiv (isOpen_Ioo.prod isOpen_Ioo) le_rfl hp
  have hK_deriv : ∀ x ∈ I, ∀ y ∈ I, HasDerivAt (fun z ↦ K z y) (Kx x y) x := fun x hx y hy ↦ by
    have h := (hK.differentiableAt_fst (isOpen_Ioo.prod isOpen_Ioo) le_rfl
      (p := (x, y)) ⟨hx, hy⟩).hasDerivAt
    exact h.congr_deriv rfl
  let ut : ℝ → ℝ → ℝ := fun x t ↦ derivWithin (fun s ↦ u x s) J₀ t
  let lt' : ℝ → ℝ := derivWithin l J₀
  have hut_cont : ContinuousOn (Function.uncurry ut) S := by
    have hfd := (hu.continuousOn_fderivWithin hS_uniq le_rfl).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    refine hfd.congr fun ⟨x, t⟩ hp ↦ ?_
    have hfd_p := ((hu ⟨x, t⟩ hp).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hmap : Set.MapsTo (fun s : ℝ ↦ (x, s)) J₀ S := fun _ hs ↦ ⟨hp.1, hs⟩
    have hcomp := hfd_p.comp_hasDerivWithinAt t (HasDerivAt.hasDerivWithinAt hline) hmap
    exact hcomp.derivWithin (hJ₀_uniq t hp.2)
  have hu_dt : ∀ x ∈ I, ∀ t ∈ J₀, HasDerivWithinAt (fun s ↦ u x s) (ut x t) J₀ t := by
    intro x hx t ht
    have hfd_p := ((hu ⟨x, t⟩ ⟨hx, ht⟩).differentiableWithinAt one_ne_zero).hasFDerivWithinAt
    have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hmap : Set.MapsTo (fun s : ℝ ↦ (x, s)) J₀ S := fun _ hs ↦ ⟨hx, hs⟩
    have hcomp := hfd_p.comp_hasDerivWithinAt t (HasDerivAt.hasDerivWithinAt hline) hmap
    exact hcomp.congr_deriv (hcomp.derivWithin (hJ₀_uniq t ht)).symm
  have hl'_cont : ContinuousOn lt' J₀ := hl.continuousOn_derivWithin hJ₀_uniq le_rfl
  have hl_dt : ∀ t ∈ J₀, HasDerivWithinAt l (lt' t) J₀ t := fun t ht ↦
    ((hl t ht).differentiableWithinAt one_ne_zero).hasDerivWithinAt
  let G : ℝ × ℝ → ℝ := Function.uncurry fun x t ↦ ∫ y in x..(l t), K x y * u y t
  let Gx : ℝ × ℝ → ℝ := fun p ↦ -K p.1 p.1 * u p.1 p.2 +
    ∫ y in p.1..(l p.2), Kx p.1 y * u y p.2
  let Gt : ℝ × ℝ → ℝ := fun p ↦ lt' p.2 * K p.1 (l p.2) * u (l p.2) p.2 +
    ∫ y in p.1..(l p.2), K p.1 y * ut y p.2
  have hbox : ∀ p₀ ∈ S, ∃ A B t₁ t₂ : ℝ, A < B ∧ t₁ < t₂ ∧ p₀.1 ∈ Ioo A B ∧ l p₀.2 ∈ Ioo A B ∧
      Icc A B ⊆ I ∧ p₀.2 ∈ Icc t₁ t₂ ∧ Icc t₁ t₂ ⊆ J₀ ∧
      Icc t₁ t₂ ∈ 𝓝[J₀] p₀.2 ∧ Set.MapsTo l (Icc t₁ t₂) (Icc A B) := by
    rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩
    let A : ℝ := (a + min x₀ (l t₀)) / 2
    let B : ℝ := (b + max x₀ (l t₀)) / 2
    have hlt₀ : l t₀ ∈ Ioo a b := hl_map ht₀
    have hmin : a < min x₀ (l t₀) := lt_min hx₀.1 hlt₀.1
    have hmax : max x₀ (l t₀) < b := max_lt hx₀.2 hlt₀.2
    have hA : A < min x₀ (l t₀) := by dsimp [A]; linarith
    have hB : max x₀ (l t₀) < B := by dsimp [B]; linarith
    have hAB_sub : Icc A B ⊆ Ioo a b := fun y hy ↦
      ⟨by dsimp [A] at hy; linarith [hy.1, hmin],
       by dsimp [B] at hy; linarith [hy.2, hmax]⟩
    obtain ⟨δ, hδ, hlδ⟩ := Metric.continuousWithinAt_iff.mp (hl.continuousOn t₀ ht₀)
      (min (min x₀ (l t₀) - A) (B - max x₀ (l t₀)))
      (lt_min (sub_pos.mpr hA) (sub_pos.mpr hB))
    obtain ⟨t₁, t₂, ht₁₂, ht₀_mem, ht_sub, ht_nhd, ht_close⟩ :=
      exists_Icc_subinterval_J0 ht₀ hδ
    refine ⟨A, B, t₁, t₂, hA.trans ((min_le_left x₀ (l t₀)).trans_lt
      (lt_of_le_of_lt (le_max_left x₀ (l t₀)) hB)), ht₁₂,
      ⟨lt_of_lt_of_le hA (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hB⟩,
      ⟨lt_of_lt_of_le hA (min_le_right _ _), lt_of_le_of_lt (le_max_right _ _) hB⟩,
      hAB_sub, ht₀_mem, ht_sub, ht_nhd, fun t ht ↦ ?_⟩
    have hd : dist (l t) (l t₀) < min (min x₀ (l t₀) - A) (B - max x₀ (l t₀)) :=
      hlδ (ht_sub ht) (Real.dist_eq t t₀ ▸ ht_close t ht)
    rw [Real.dist_eq, abs_lt] at hd
    exact ⟨by linarith [hd.1, min_le_right x₀ (l t₀),
      min_le_left (min x₀ (l t₀) - A) (B - max x₀ (l t₀))],
      by linarith [hd.2, le_max_right x₀ (l t₀),
        min_le_right (min x₀ (l t₀) - A) (B - max x₀ (l t₀))]⟩
  have hGx_cont : ContinuousOn Gx S := by
    intro ⟨x₀, t₀⟩ hp₀
    obtain ⟨A, B, t₁, t₂, _, _, hx₀AB, _, hAB_sub, ht₀_mem, ht_sub, ht_nhd, hl_sub⟩ :=
      hbox (x₀, t₀) hp₀
    have hsub : Icc A B ×ˢ Icc t₁ t₂ ⊆ S := Set.prod_mono hAB_sub ht_sub
    have hrect_nhd : Icc A B ×ˢ Icc t₁ t₂ ∈ 𝓝[S] (x₀, t₀) := by
      change Icc A B ×ˢ Icc t₁ t₂ ∈ 𝓝[I ×ˢ J₀] (x₀, t₀)
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod (nhdsWithin_le_nhds (Icc_mem_nhds hx₀AB.1 hx₀AB.2)) ht_nhd
    have hdiag_K : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.1) (Icc A B ×ˢ Icc t₁ t₂) :=
      hK.continuousOn.comp (continuousOn_fst.prodMk continuousOn_fst)
        fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc t₁ t₂) ↦ ⟨hAB_sub hp.1, hAB_sub hp.1⟩
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ -K p.1 p.1 * u p.1 p.2) (Icc A B ×ˢ Icc t₁ t₂) :=
      hdiag_K.neg.mul (hu.continuousOn.mono hsub)
    have h2 : ContinuousOn
        (Function.uncurry fun x t ↦ ∫ y in x..(l t), Kx x y * u y t)
        (Icc A B ×ˢ Icc t₁ t₂) := by
      simpa only [smul_eq_mul] using intervalIntegral.continuousOn_volterra_kernel_prod
        (hKx_cont.mono (Set.prod_mono hAB_sub hAB_sub)) (hu.continuousOn.mono hsub)
        (hl.continuousOn.mono ht_sub) hl_sub
    exact ((h1.add h2) (x₀, t₀) ⟨Ioo_subset_Icc_self hx₀AB, ht₀_mem⟩).mono_of_mem_nhdsWithin
      hrect_nhd
  have hGt_cont : ContinuousOn Gt S := by
    intro ⟨x₀, t₀⟩ hp₀
    obtain ⟨A, B, t₁, t₂, _, _, hx₀AB, _, hAB_sub, ht₀_mem, ht_sub, ht_nhd, hl_sub⟩ :=
      hbox (x₀, t₀) hp₀
    have hsub : Icc A B ×ˢ Icc t₁ t₂ ⊆ S := Set.prod_mono hAB_sub ht_sub
    have hrect_nhd : Icc A B ×ˢ Icc t₁ t₂ ∈ 𝓝[S] (x₀, t₀) := by
      change Icc A B ×ˢ Icc t₁ t₂ ∈ 𝓝[I ×ˢ J₀] (x₀, t₀)
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mem_prod (nhdsWithin_le_nhds (Icc_mem_nhds hx₀AB.1 hx₀AB.2)) ht_nhd
    have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ lt' p.2 * K p.1 (l p.2) * u (l p.2) p.2)
        (Icc A B ×ˢ Icc t₁ t₂) := by
      have hl_c : ContinuousOn (fun p : ℝ × ℝ ↦ l p.2) (Icc A B ×ˢ Icc t₁ t₂) :=
        (hl.continuousOn.mono ht_sub).comp continuousOn_snd
          fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc t₁ t₂) ↦ hp.2
      have hKL : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 (l p.2)) (Icc A B ×ˢ Icc t₁ t₂) :=
        hK.continuousOn.comp (continuousOn_fst.prodMk hl_c)
          fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc t₁ t₂) ↦ ⟨hAB_sub hp.1, hAB_sub (hl_sub hp.2)⟩
      have huL : ContinuousOn (fun p : ℝ × ℝ ↦ u (l p.2) p.2) (Icc A B ×ˢ Icc t₁ t₂) :=
        hu.continuousOn.comp (hl_c.prodMk continuousOn_snd)
          fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc t₁ t₂) ↦ ⟨hAB_sub (hl_sub hp.2), ht_sub hp.2⟩
      have hltc : ContinuousOn (fun p : ℝ × ℝ ↦ lt' p.2) (Icc A B ×ˢ Icc t₁ t₂) :=
        (hl'_cont.mono ht_sub).comp continuousOn_snd
          fun (p : ℝ × ℝ) (hp : p ∈ Icc A B ×ˢ Icc t₁ t₂) ↦ hp.2
      exact (hltc.mul hKL).mul huL
    have h2 : ContinuousOn
        (Function.uncurry fun x t ↦ ∫ y in x..(l t), K x y * ut y t)
        (Icc A B ×ˢ Icc t₁ t₂) := by
      simpa only [smul_eq_mul] using intervalIntegral.continuousOn_volterra_kernel_prod
        (hK.continuousOn.mono (Set.prod_mono hAB_sub hAB_sub)) (hut_cont.mono hsub)
        (hl.continuousOn.mono ht_sub) hl_sub
    exact ((h1.add h2) (x₀, t₀) ⟨Ioo_subset_Icc_self hx₀AB, ht₀_mem⟩).mono_of_mem_nhdsWithin
      hrect_nhd
  have hdx : ∀ p ∈ S, HasDerivAt (fun y ↦ G (y, p.2)) (Gx p) p.1 := by
    intro ⟨x₀, t₀⟩ hp₀
    obtain ⟨A, B, t₁, t₂, _, _, hx₀AB, hlt₀AB, hAB_sub, ht₀_mem, ht_sub, _, _⟩ :=
      hbox (x₀, t₀) hp₀
    have hsub : Icc A B ×ˢ Icc t₁ t₂ ⊆ S := Set.prod_mono hAB_sub ht_sub
    have hd := intervalIntegral.hasDerivAt_integral_kernel_mul_lower
      (hK.continuousOn.mono (Set.prod_mono hAB_sub hAB_sub))
      (hKx_cont.mono (Set.prod_mono hAB_sub hAB_sub))
      (fun x hx σ hσ ↦ (hK_deriv x (hAB_sub hx) σ (hAB_sub hσ)).hasDerivWithinAt)
      ((hu.continuousOn.mono hsub).comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hy ↦ ⟨hy, ht₀_mem⟩)
      (Ioo_subset_Icc_self hlt₀AB) hx₀AB
    refine hd.congr_deriv ?_
    dsimp [Gx]
  have hdt : ∀ p ∈ S, HasDerivWithinAt (fun s ↦ G (p.1, s)) (Gt p) J₀ p.2 := by
    intro ⟨x₀, t₀⟩ hp₀
    obtain ⟨A, B, t₁, t₂, _, _, hx₀AB, _, hAB_sub, ht₀_mem, ht_sub, ht_nhd, hl_sub⟩ :=
      hbox (x₀, t₀) hp₀
    have hsub : Icc A B ×ˢ Icc t₁ t₂ ⊆ S := Set.prod_mono hAB_sub ht_sub
    have hd := intervalIntegral.hasDerivWithinAt_integral_kernel_mul
      (hK.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun (y : ℝ) (hy : y ∈ Icc A B) ↦ ⟨hAB_sub (Ioo_subset_Icc_self hx₀AB), hAB_sub hy⟩)
      (hu.continuousOn.mono hsub) (hut_cont.mono hsub)
      (fun σ hσ t ht ↦ (hu_dt σ (hAB_sub hσ) t (ht_sub ht)).mono ht_sub)
      (Ioo_subset_Icc_self hx₀AB) ht₀_mem
      (eventually_mem_nhdsWithin.mono fun _ ht ↦ hl_sub ht)
      ((hl_dt t₀ (ht_sub ht₀_mem)).mono ht_sub)
    exact (hd.congr_deriv (by ring)).mono_of_mem_nhdsWithin ht_nhd
  exact contDiffOn_halfPlane_of_slices hGx_cont hGt_cont hdx hdt

theorem isMovingDomainReg_volterra {u K : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hu : IsMovingDomainReg u l) (hl : ContDiffOn ℝ 1 l (Set.Ici 0)) (hV : IsOpen V)
    (hKV : ∀ t ≥ 0, Icc 0 (l t) ×ˢ Icc 0 (l t) ⊆ V)
    (hK : ContDiffOn ℝ 2 (Function.uncurry K) V) :
    IsMovingDomainReg (fun x t ↦ ∫ y in x..(l t), K x y * u y t) l := by
  classical
  rcases hu with ⟨U, hU, hlU, hu1, _⟩
  have hrect : ∀ p₀ ∈ movingDomain l, ∃ a b c d : ℝ,
      p₀ ∈ Ioo a b ×ˢ Ioo c d ∧ Ioo a b ×ˢ (Ioo c d ∩ Set.Ici 0) ⊆ U ∩ halfPlanePos ∧
      Ioo a b ×ˢ Ioo a b ⊆ V ∧ Set.MapsTo l (Ioo c d ∩ Set.Ici 0) (Ioo a b) := by
    rintro ⟨x₀, t₀⟩ ⟨ht₀, hx₀, hxl₀⟩
    have hU_sub : Icc 0 (l t₀) ×ˢ ({t₀} : Set ℝ) ⊆ U := by
      rintro ⟨y, t⟩ ⟨hy, ht⟩
      simp only [Set.mem_singleton_iff] at hy ht
      subst ht
      exact hlU ⟨ht₀, hy⟩
    obtain ⟨I₁, J₁, hI₁, hJ₁, hI₁s, hJ₁s, hI₁J₁⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hU hU_sub
    obtain ⟨I₂, I₃, hI₂, hI₃, hI₂s, hI₃s, hI₂I₃⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_Icc hV (hKV t₀ ht₀)
    have hW : IsOpen (I₁ ∩ (I₂ ∩ I₃)) := hI₁.inter (hI₂.inter hI₃)
    have hIcc_sub : Icc 0 (l t₀) ⊆ I₁ ∩ (I₂ ∩ I₃) := fun y hy ↦
      ⟨hI₁s hy, hI₂s hy, hI₃s hy⟩
    obtain ⟨δ, hδ, hthick⟩ := isCompact_Icc.exists_thickening_subset_open hW hIcc_sub
    have hIoo_sub : Ioo (-δ) (l t₀ + δ) ⊆ I₁ ∩ (I₂ ∩ I₃) := by
      intro y hy
      refine hthick (Metric.mem_thickening_iff.mpr ?_)
      rcases le_total y 0 with hy0 | hy0
      · exact ⟨0, ⟨le_rfl, hx₀.trans hxl₀⟩, by
          rw [Real.dist_eq, sub_zero, abs_of_nonpos hy0]; linarith [hy.1]⟩
      · rcases le_total y (l t₀) with hyl | hyl
        · exact ⟨y, ⟨hy0, hyl⟩, by simpa⟩
        · exact ⟨l t₀, ⟨hx₀.trans hxl₀, le_rfl⟩, by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyl)]; linarith [hy.2]⟩
    obtain ⟨η₁, hη₁, hJ₁_ball⟩ := Metric.isOpen_iff.mp hJ₁ t₀ (hJ₁s rfl)
    obtain ⟨η₂, hη₂, hl_cont⟩ := Metric.continuousWithinAt_iff.mp
      (hl.continuousOn t₀ ht₀) (min (l t₀ + δ - l t₀) (l t₀ - (-δ)))
      (lt_min (by linarith) (by linarith [hx₀, hxl₀]))
    set η : ℝ := min η₁ η₂
    have hη : 0 < η := lt_min hη₁ hη₂
    refine ⟨-δ, l t₀ + δ, t₀ - η, t₀ + η, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ?_, ?_, ?_⟩
    · rintro ⟨x, t⟩ ⟨hx, ht⟩
      have htJ₁ : t ∈ J₁ := hJ₁_ball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1.1, min_le_left η₁ η₂],
          by linarith [ht.1.2, min_le_left η₁ η₂]⟩)
      exact ⟨hI₁J₁ ⟨(hIoo_sub hx).1, htJ₁⟩, trivial, ht.2⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact hI₂I₃ ⟨(hIoo_sub hx).2.1, (hIoo_sub hy).2.2⟩
    · intro t ht
      have hdist : dist t t₀ < η₂ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1.1, min_le_right η₁ η₂],
          by linarith [ht.1.2, min_le_right η₁ η₂]⟩
      have hld := hl_cont ht.2 hdist
      rw [Real.dist_eq, abs_lt] at hld
      exact ⟨by linarith [hld.1, min_le_right (l t₀ + δ - l t₀) (l t₀ - (-δ))],
        by linarith [hld.2, min_le_left (l t₀ + δ - l t₀) (l t₀ - (-δ))]⟩
  choose a b c d hbox_mem hbox_U hbox_V hbox_map using hrect
  let W : ℝ × ℝ → Set (ℝ × ℝ) := fun p ↦
    if hp : p ∈ movingDomain l then Ioo (a p hp) (b p hp) ×ˢ Ioo (c p hp) (d p hp) else ∅
  have hW_open : ∀ p, IsOpen (W p) := fun p ↦ by
    by_cases hp : p ∈ movingDomain l
    · simp [W, hp, isOpen_Ioo.prod isOpen_Ioo]
    · simp [W, hp]
  refine ⟨⋃ p : ℝ × ℝ, W p, isOpen_iUnion hW_open, ?_, ?_, ?_⟩
  · intro p hp
    exact Set.mem_iUnion.mpr ⟨p, by simp [W, hp, hbox_mem p hp]⟩
  · intro q hq
    rcases Set.mem_iUnion.mp hq.1 with ⟨p, hpW⟩
    by_cases hp : p ∈ movingDomain l
    · simp only [W, hp, ↓reduceDIte] at hpW
      have hrect_reg := (volterra_contDiffOn_rect
        ((hK.of_le (by norm_num)).mono (hbox_V p hp))
        (hu1.mono (hbox_U p hp))
        (hl.mono Set.inter_subset_right) (hbox_map p hp)).1
      have hq_rect : q ∈ Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0) :=
        ⟨hpW.1, hpW.2, hq.2.2⟩
      have hcd := hrect_reg q hq_rect
      have hnhd : (Ioo (a p hp) (b p hp) ×ˢ Ioo (c p hp) (d p hp)) ∈ 𝓝 q :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpW
      have hinter : (⋃ r, W r) ∩ halfPlanePos ∩
          (Ioo (a p hp) (b p hp) ×ˢ Ioo (c p hp) (d p hp)) =
          Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0) := by
        ext ⟨x, t⟩
        simp only [Set.mem_inter_iff, Set.mem_prod, halfPlanePos, Set.mem_univ, true_and,
          Set.mem_iUnion]
        refine ⟨fun ⟨⟨_, ht⟩, hx, htc⟩ ↦ ⟨hx, htc, ht⟩, fun ⟨hx, htc, ht⟩ ↦ ⟨⟨⟨p, by
          simp [W, hp, hx, htc]⟩, ht⟩, hx, htc⟩⟩
      rw [← contDiffWithinAt_inter hnhd, hinter]
      exact hcd
    · simp [W, hp] at hpW
  · intro q hq
    rcases Set.mem_iUnion.mp hq.1 with ⟨p, hpW⟩
    by_cases hp : p ∈ movingDomain l
    · simp only [W, hp, ↓reduceDIte] at hpW
      let K₁ : ℝ → ℝ → ℝ := fun x y ↦ partialFst (Function.uncurry K) (x, y)
      have hK_rect : ContDiffOn ℝ 2 (Function.uncurry K) (Ioo (a p hp) (b p hp) ×ˢ
          Ioo (a p hp) (b p hp)) := hK.mono (hbox_V p hp)
      have hK₁_rect : ContDiffOn ℝ 1 (Function.uncurry K₁) (Ioo (a p hp) (b p hp) ×ˢ
          Ioo (a p hp) (b p hp)) :=
        hK_rect.partialFst (isOpen_Ioo.prod isOpen_Ioo)
      have hv1 := volterra_contDiffOn_rect
        (hK_rect.of_le (by norm_num)) (hu1.mono (hbox_U p hp))
        (hl.mono Set.inter_subset_right) (hbox_map p hp)
      have hv2 := (volterra_contDiffOn_rect
        hK₁_rect (hu1.mono (hbox_U p hp))
        (hl.mono Set.inter_subset_right) (hbox_map p hp)).1
      have hdiag_K : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ K r.1 r.1)
          (Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0)) :=
        (hK_rect.of_le (by norm_num)).comp (contDiffOn_fst.prodMk contDiffOn_fst)
          fun (r : ℝ × ℝ) (hr : r ∈ Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0)) ↦
            ⟨hr.1, hr.1⟩
      have hdiag : ContDiffOn ℝ 1 (fun r : ℝ × ℝ ↦ -K r.1 r.1 * u r.1 r.2)
          (Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0)) :=
        hdiag_K.neg.mul (hu1.mono (hbox_U p hp))
      have hcd_eq : ContDiffOn ℝ 1 (partialFst (Function.uncurry
          fun x t ↦ ∫ y in x..(l t), K x y * u y t))
          (Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0)) :=
        (hdiag.add hv2).congr fun r hr ↦ hv1.2 hr
      have hq_rect : q ∈ Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0) :=
        ⟨hpW.1, hpW.2, hq.2.2⟩
      have hnhd : (Ioo (a p hp) (b p hp) ×ˢ Ioo (c p hp) (d p hp)) ∈ 𝓝 q :=
        (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hpW
      have hinter : (⋃ r, W r) ∩ halfPlanePos ∩
          (Ioo (a p hp) (b p hp) ×ˢ Ioo (c p hp) (d p hp)) =
          Ioo (a p hp) (b p hp) ×ˢ (Ioo (c p hp) (d p hp) ∩ Set.Ici 0) := by
        ext ⟨x, t⟩
        simp only [Set.mem_inter_iff, Set.mem_prod, halfPlanePos, Set.mem_univ, true_and,
          Set.mem_iUnion]
        refine ⟨fun ⟨⟨_, ht⟩, hx, htc⟩ ↦ ⟨hx, htc, ht⟩, fun ⟨hx, htc, ht⟩ ↦ ⟨⟨⟨p, by
          simp [W, hp, hx, htc]⟩, ht⟩, hx, htc⟩⟩
      rw [← contDiffWithinAt_inter hnhd, hinter]
      exact hcd_eq q hq_rect
    · simp [W, hp] at hpW

theorem isMovingDomainReg_volterra_add {u K : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hu : IsMovingDomainReg u l) (hl : ContDiffOn ℝ 1 l (Set.Ici 0)) (hV : IsOpen V)
    (hKV : ∀ t ≥ 0, Icc 0 (l t) ×ˢ Icc 0 (l t) ⊆ V)
    (hK : ContDiffOn ℝ 2 (Function.uncurry K) V) :
    IsMovingDomainReg (fun x t ↦ u x t + ∫ y in x..(l t), K x y * u y t) l :=
  isMovingDomainReg_add hu (isMovingDomainReg_volterra hu hl hV hKV hK)

theorem isMovingDomainReg_volterra_sub {u K : ℝ → ℝ → ℝ} {l : ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hu : IsMovingDomainReg u l) (hl : ContDiffOn ℝ 1 l (Set.Ici 0)) (hV : IsOpen V)
    (hKV : ∀ t ≥ 0, Icc 0 (l t) ×ˢ Icc 0 (l t) ⊆ V)
    (hK : ContDiffOn ℝ 2 (Function.uncurry K) V) :
    IsMovingDomainReg (fun x t ↦ u x t - ∫ y in x..(l t), K x y * u y t) l :=
  isMovingDomainReg_sub hu (isMovingDomainReg_volterra hu hl hV hKV hK)

end MovingDomainCalculus

/-! ### 4. Assumptions, PDE-ODE Solution Predicates, and Spatial `H¹` Norm -/

section AssumptionsAndSolutions

/-- Assumption 1: bounded positive axon length `0 < l t ≤ l_bar`. -/
def HasBoundedAxonLength (l : ℝ → ℝ) (l_bar : ℝ) : Prop :=
  0 < l_bar ∧ ∀ t ≥ 0, 0 < l t ∧ l t ≤ l_bar

/-- Assumption 2: bounded axon growth speed `|l' t| ≤ v_bar`. -/
def HasBoundedGrowthSpeed (l l' : ℝ → ℝ) (v_bar : ℝ) : Prop :=
  0 < v_bar ∧ (∀ t ≥ 0, HasDerivWithinAt l (l' t) (Set.Ici 0) t) ∧ ∀ t ≥ 0, |l' t| ≤ v_bar

/-- Nonlinear coupled moving-boundary PDE-ODE plant (`\eqref{sys1}`–`\eqref{sys5}`). -/
def IsNonlinearPlantSol (p : AxonParams) (c : ℝ → ℝ → ℝ) (c_c l q_s : ℝ → ℝ) : Prop :=
  IsMovingDomainReg c l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv c p₀.1 p₀.2 =
      p.D * spaceDeriv2 c p₀.1 p₀.2 - p.a * spaceDeriv c p₀.1 p₀.2 - p.g * c p₀.1 p₀.2) ∧
    (∀ t ≥ 0, spaceDeriv c 0 t = -q_s t) ∧
    (∀ t ≥ 0, c (l t) t = c_c t) ∧
    (∀ t ≥ 0, HasDerivWithinAt c_c
      (((p.a - p.g * p.l_c) * c_c t - p.D * spaceDeriv c (l t) t -
        (p.r_g * c_c t + p.r_g_tilde * p.l_c) * (c_c t - p.c_inf)) / p.l_c)
      (Set.Ici 0) t) ∧
    (∀ t ≥ 0, HasDerivWithinAt l (p.r_g * (c_c t - p.c_inf)) (Set.Ici 0) t)

/-- Reference error PDE variable `u(x, t) = c(x, t) - c_eq(x)`. -/
def refErrorPDE (c : ℝ → ℝ → ℝ) (c_eq : ℝ → ℝ) (x t : ℝ) : ℝ :=
  c x t - c_eq x

/-- Reference error ODE state `X(t) = [c_c(t) - c_inf, l(t) - l_s]ᵀ`. -/
def refErrorState (p : AxonParams) (c_c l : ℝ → ℝ) (t : ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with
    | 0 => c_c t - p.c_inf
    | 1 => l t - p.l_s

/-- Reference error control input `U(t) = -(q_s(t) - q_s^*)`. -/
def refErrorInput (q_s : ℝ → ℝ) (q_s_star : ℝ) (t : ℝ) : ℝ :=
  -(q_s t - q_s_star)

/-- Linearized moving-boundary PDE-ODE reference error plant
(`\eqref{ulin-PDE}`–`\eqref{ulin-ODE}`). -/
def IsLinearizedPlantSol (p : AxonParams) (u : ℝ → ℝ → ℝ) (X : ℝ → Fin 2 → ℝ)
    (l U : ℝ → ℝ) : Prop :=
  IsMovingDomainReg u l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv u p₀.1 p₀.2 =
      p.D * spaceDeriv2 u p₀.1 p₀.2 - p.a * spaceDeriv u p₀.1 p₀.2 - p.g * u p₀.1 p₀.2) ∧
    (∀ t ≥ 0, spaceDeriv u 0 t = U t) ∧
    (∀ t ≥ 0, u (l t) t = dotProduct (plantH p) (X t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X (plantA p *ᵥ X t + spaceDeriv u (l t) t • plantB p)
      (Set.Ici 0) t)

/-- Luenberger-type PDE-ODE observer (`\eqref{obulin-PDE}`–`\eqref{obulin-ODE}`). -/
def IsObserverSol (p : AxonParams) (u_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ)
    (l U : ℝ → ℝ) (p₁ : ℝ → ℝ → ℝ) (l₁ l₂ : ℝ) (y₁ y₂ : ℝ → ℝ) : Prop :=
  IsMovingDomainReg u_hat l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv u_hat p₀.1 p₀.2 =
      p.D * spaceDeriv2 u_hat p₀.1 p₀.2 - p.a * spaceDeriv u_hat p₀.1 p₀.2 -
        p.g * u_hat p₀.1 p₀.2 + p₁ p₀.1 (l p₀.2) * (y₁ p₀.2 - spaceDeriv u_hat (l p₀.2) p₀.2)) ∧
    (∀ t ≥ 0, spaceDeriv u_hat 0 t = U t) ∧
    (∀ t ≥ 0, u_hat (l t) t = dotProduct (plantH p) (X_hat t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_hat (plantA p *ᵥ X_hat t + y₁ t • plantB p +
      (y₂ t - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂) (Set.Ici 0) t)

/-- Observer estimation error PDE-ODE system (`\eqref{error-PDE}`–`\eqref{error-ODE}` with exact
injection sign `-p₁(x, l t) \tilde{u}_x(l t, t)` from subtracting `u_hat_t` from `u_t`). -/
def IsObserverErrorSol (p : AxonParams) (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (l : ℝ → ℝ) (p₁ : ℝ → ℝ → ℝ) (l₁ l₂ : ℝ) : Prop :=
  IsMovingDomainReg u_tilde l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv u_tilde p₀.1 p₀.2 =
      p.D * spaceDeriv2 u_tilde p₀.1 p₀.2 - p.a * spaceDeriv u_tilde p₀.1 p₀.2 -
        p.g * u_tilde p₀.1 p₀.2 - p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) ∧
    (∀ t ≥ 0, spaceDeriv u_tilde 0 t = 0) ∧
    (∀ t ≥ 0, u_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t)

/-- Subtracting an observer solution receiving exact measurements `y₁ t = ∂_x u(l t, t)` and
`y₂ t = C X t` from the linearized plant solution yields an observer error solution. -/
theorem isObserverErrorSol_sub {p : AxonParams} {u u_hat : ℝ → ℝ → ℝ}
    {X X_hat : ℝ → Fin 2 → ℝ} {l U : ℝ → ℝ} {p₁ : ℝ → ℝ → ℝ} {l₁ l₂ : ℝ}
    (hu : IsLinearizedPlantSol p u X l U)
    (hu_hat : IsObserverSol p u_hat X_hat l U p₁ l₁ l₂
      (fun t ↦ spaceDeriv u (l t) t) (fun t ↦ dotProduct measC (X t)))
    (hl : ∀ t ≥ 0, 0 ≤ l t) :
    IsObserverErrorSol p (fun x t ↦ u x t - u_hat x t) (fun t ↦ X t - X_hat t) l p₁ l₁ l₂ := by
  rcases hu with ⟨⟨U₁, hU₁, hl₁, hu1, hux1⟩, hpde, hbc0, hbcL, hode⟩
  rcases hu_hat with ⟨⟨U₂, hU₂, hl₂, hu2, hux2⟩, hpde_h, hbc0_h, hbcL_h, hode_h⟩
  have hreg : IsMovingDomainReg (fun x t ↦ u x t - u_hat x t) l :=
    isMovingDomainReg_sub ⟨U₁, hU₁, hl₁, hu1, hux1⟩ ⟨U₂, hU₂, hl₂, hu2, hux2⟩
  have hsd : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv (fun y s ↦ u y s - u_hat y s) x t = spaceDeriv u x t - spaceDeriv u_hat x t := by
    intro x t hp
    have h1 := hasDerivAt_spaceDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivAt_spaceDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).deriv
  have hsd2 : ∀ x t, (x, t) ∈ movingDomain l →
      spaceDeriv2 (fun y s ↦ u y s - u_hat y s) x t =
        spaceDeriv2 u x t - spaceDeriv2 u_hat x t := by
    intro x t hp
    have hp1 : (x, t) ∈ U₁ ∩ halfPlanePos := ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have hp2 : (x, t) ∈ U₂ ∩ halfPlanePos := ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h1 := hasDerivAt_spaceDeriv2 hU₁ hux1 hp1
    have h2 := hasDerivAt_spaceDeriv2 hU₂ hux2 hp2
    have hnhd1 : {y : ℝ | (y, t) ∈ U₁} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₁.mem_nhds hp1.1)
    have hnhd2 : {y : ℝ | (y, t) ∈ U₂} ∈ 𝓝 x :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hU₂.mem_nhds hp2.1)
    have hev : (fun y ↦ spaceDeriv (fun z s ↦ u z s - u_hat z s) y t) =ᶠ[𝓝 x]
        fun y ↦ spaceDeriv u y t - spaceDeriv u_hat y t := by
      filter_upwards [hnhd1, hnhd2] with y hy1 hy2
      have hd1 := hasDerivAt_spaceDeriv hU₁ hu1 ⟨hy1, trivial, hp.1⟩
      have hd2 := hasDerivAt_spaceDeriv hU₂ hu2 ⟨hy2, trivial, hp.1⟩
      exact (hd1.sub hd2).deriv
    exact ((h1.sub h2).congr_of_eventuallyEq hev).deriv
  have htd : ∀ x t, (x, t) ∈ movingDomain l →
      timeDeriv (fun y s ↦ u y s - u_hat y s) x t = timeDeriv u x t - timeDeriv u_hat x t := by
    intro x t hp
    have h1 := hasDerivWithinAt_timeDeriv hU₁ hu1 ⟨hl₁ hp, movingDomain_subset_halfPlanePos l hp⟩
    have h2 := hasDerivWithinAt_timeDeriv hU₂ hu2 ⟨hl₂ hp, movingDomain_subset_halfPlanePos l hp⟩
    exact (h1.sub h2).derivWithin (uniqueDiffOn_Ici 0 t hp.1)
  refine ⟨hreg, ?_, ?_, ?_, ?_⟩
  · intro p₀ hp₀
    have hpL : (l p₀.2, p₀.2) ∈ movingDomain l := ⟨hp₀.1, hl p₀.2 hp₀.1, le_rfl⟩
    rw [htd p₀.1 p₀.2 hp₀, hsd p₀.1 p₀.2 hp₀, hsd2 p₀.1 p₀.2 hp₀, hsd (l p₀.2) p₀.2 hpL,
      hpde p₀ hp₀, hpde_h p₀ hp₀]
    ring
  · intro t ht
    have hp0 : (0, t) ∈ movingDomain l := ⟨ht, le_rfl, hl t ht⟩
    rw [hsd 0 t hp0, hbc0 t ht, hbc0_h t ht, sub_self]
  · intro t ht
    dsimp only
    rw [hbcL t ht, hbcL_h t ht]
    simp [dotProduct, mul_sub]
  · intro t ht
    have heq : plantA p *ᵥ X t + spaceDeriv u (l t) t • plantB p -
        (plantA p *ᵥ X_hat t + spaceDeriv u (l t) t • plantB p +
          (dotProduct measC (X t) - dotProduct measC (X_hat t)) • observerGainVec l₁ l₂) =
        observerErrorMat p l₁ l₂ *ᵥ (X t - X_hat t) := by
      ext i
      fin_cases i <;> simp [observerErrorMat, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct] <;>
        ring
    exact ((hode t ht).sub (hode_h t ht)).congr_deriv heq

/-- Observer target system (`\eqref{error-tar-PDE1}`–`\eqref{error-tar-ODE}`) with exact
moving-boundary reaction term `(D ∂₂ Q(x, l t) + (a - l' t) Q(x, l t)) w_tilde(l t, t)`. -/
def IsObserverTargetSol (p : AxonParams) (w_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ)
    (l l' : ℝ → ℝ) (Q : ℝ → ℝ → ℝ) (l₁ l₂ lam gamma₁ : ℝ) : Prop :=
  IsMovingDomainReg w_tilde l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv w_tilde p₀.1 p₀.2 =
      p.D * spaceDeriv2 w_tilde p₀.1 p₀.2 - p.a * spaceDeriv w_tilde p₀.1 p₀.2 -
        (p.g + lam) * w_tilde p₀.1 p₀.2 +
        (p.D * partialSnd (Function.uncurry Q) (p₀.1, l p₀.2) +
          (p.a - l' p₀.2) * Q p₀.1 (l p₀.2)) * w_tilde (l p₀.2) p₀.2) ∧
    (∀ t ≥ 0, spaceDeriv w_tilde 0 t = gamma₁ * w_tilde 0 t) ∧
    (∀ t ≥ 0, w_tilde (l t) t = dotProduct (plantH p) (X_tilde t)) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_tilde (observerErrorMat p l₁ l₂ *ᵥ X_tilde t) (Set.Ici 0) t)

/-- Controller target system (`\eqref{eqn:targetwhat-t}`–`\eqref{eqn:whbound2}` with the exact
observer-injection terms `- φ(x - l t) ⬝ (u_tilde_x(l t, t) • B)` and
`- φ(x - l t) ⬝ ((C ⬝ X_tilde t) • L)`). -/
def IsControllerTargetSol (p : AxonParams) (w_hat : ℝ → ℝ → ℝ) (X_hat : ℝ → Fin 2 → ℝ)
    (u_tilde : ℝ → ℝ → ℝ) (X_tilde : ℝ → Fin 2 → ℝ) (l l' : ℝ → ℝ) (k p₁ : ℝ → ℝ → ℝ)
    (φ : ℝ → Fin 2 → ℝ) (k₁ k₂ l₁ l₂ gamma₂ : ℝ) : Prop :=
  IsMovingDomainReg w_hat l ∧
    (∀ p₀ ∈ movingDomain l, timeDeriv w_hat p₀.1 p₀.2 =
      p.D * spaceDeriv2 w_hat p₀.1 p₀.2 - p.a * spaceDeriv w_hat p₀.1 p₀.2 -
        p.g * w_hat p₀.1 p₀.2 +
        l' p₀.2 * (dotProduct (deriv φ (p₀.1 - l p₀.2)) (X_hat p₀.2) -
          k p₀.1 (l p₀.2) * dotProduct (plantH p) (X_hat p₀.2)) +
        p₁ p₀.1 (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2 -
        (∫ y in p₀.1..(l p₀.2), k p₀.1 y * p₁ y (l p₀.2) * spaceDeriv u_tilde (l p₀.2) p₀.2) -
        dotProduct (φ (p₀.1 - l p₀.2)) (spaceDeriv u_tilde (l p₀.2) p₀.2 • plantB p) -
        dotProduct (φ (p₀.1 - l p₀.2)) ((dotProduct measC (X_tilde p₀.2)) •
          observerGainVec l₁ l₂)) ∧
    (∀ t ≥ 0, spaceDeriv w_hat 0 t = gamma₂ * w_hat 0 t) ∧
    (∀ t ≥ 0, w_hat (l t) t = 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt X_hat (closedLoopMat p k₁ k₂ *ᵥ X_hat t +
      spaceDeriv w_hat (l t) t • plantB p + spaceDeriv u_tilde (l t) t • plantB p +
      (dotProduct measC (X_tilde t)) • observerGainVec l₁ l₂) (Set.Ici 0) t)

/-- Squared spatial `H¹` norm `∫_0^L (f(x)² + f'(x)²) dx`. -/
noncomputable def spatialH1NormSq (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (f x ^ 2 + deriv f x ^ 2)

theorem spatialH1NormSq_def (f : ℝ → ℝ) (L : ℝ) :
    spatialH1NormSq f L = ∫ x in (0 : ℝ)..L, (f x ^ 2 + deriv f x ^ 2) := rfl

@[simp]
theorem spatialH1NormSq_zero (f : ℝ → ℝ) : spatialH1NormSq f 0 = 0 := by
  rw [spatialH1NormSq_def, intervalIntegral.integral_same]

theorem spatialH1NormSq_nonneg {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ spatialH1NormSq f L :=
  spatialH1NormSq_def f L ▸
    intervalIntegral.integral_nonneg hL fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Spatial `H¹` norm `√(∫_0^L (f(x)² + f'(x)²) dx)`. -/
noncomputable def spatialH1Norm (f : ℝ → ℝ) (L : ℝ) : ℝ :=
  Real.sqrt (spatialH1NormSq f L)

theorem spatialH1Norm_def (f : ℝ → ℝ) (L : ℝ) :
    spatialH1Norm f L = Real.sqrt (spatialH1NormSq f L) := rfl

@[simp]
theorem spatialH1Norm_zero (f : ℝ → ℝ) : spatialH1Norm f 0 = 0 := by
  rw [spatialH1Norm_def, spatialH1NormSq_zero, Real.sqrt_zero]

theorem spatialH1Norm_nonneg (f : ℝ → ℝ) (L : ℝ) : 0 ≤ spatialH1Norm f L :=
  spatialH1Norm_def f L ▸ Real.sqrt_nonneg _

end AssumptionsAndSolutions

end Papers.arxiv_2203_16733

end
