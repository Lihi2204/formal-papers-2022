module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoya Ozaki, Stefano Campagnola, and Ryu
   Funase, "Tube Stochastic Optimal Control for Nonlinear Constrained Trajectory Optimization
   Problems", arXiv:2202.12158 (v1), https://arxiv.org/abs/2202.12158 (DOI:
   https://doi.org/10.2514/1.G004363). Original paper copyright (c) 2020-2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double Integrator Benchmark: Dynamics, Controllability, Duty-Cycle Bounds, and Cost

This module formalizes the discrete-time one-dimensional double integrator benchmark from
Section 4 of Naoya Ozaki, Stefano Campagnola, and Ryu Funase, *Tube Stochastic Optimal Control for
Nonlinear Constrained Trajectory Optimization Problems* (`arXiv:2202.12158v1`):

1. **Discrete-time double integrator matrices and rollout**: the state transition matrix
   `doubleIntegA`, input matrix `doubleIntegB`, input vector `doubleIntegBVec`, one-step update
   `doubleIntegStep`, and rollout `doubleIntegRollout` (built on `Dynamics.stateRollout`),
   together with matrix multiplication/power/determinant identities, exact closed-form position and
   velocity rollout formulas `doubleIntegRollout_vel` and `doubleIntegRollout_pos`, the zero-noise
   bridge to `Matrix.controlTrajectory`, and Kalman controllability `isControllable_doubleInteg`.
2. **Concrete benchmark parameters, duty-cycle margin, fuel bounds, and reachability**: the
   parameter settings (`N = 39`, `Δt = 3 / 20`, `b = 1 / 4`, diagonal uncertainty covariance
   `doubleIntegCovR`, initial state `![-10, 0]`, target state `![0, 0]`, terminal weight `10000`),
   positive definiteness of `doubleIntegCovR`, controllability at the benchmark parameters, exact
   bounds `doubleIntegDutyCycleMargin_bounds` verifying the `81%` duty cycle (`3σ` margin),
   minimum-fuel lower bound `doubleInteg_fuel_lower_bound`, symmetric displacement bound
   `doubleInteg_displacement_bound_of_abs_le`, and an explicit feasible symmetric bang-coast-bang
   control sequence `exists_doubleInteg_feasible_bangCoastBang` within the `81%` duty cycle.
3. **Stage, terminal, and total cost functionals**: `doubleIntegStageCost`,
   `doubleIntegTerminalCost`, and `doubleIntegTotalCost`, with nonnegativity, zero-iff-target
   characterizations, and dot-product/quadratic-form identities.

## Main declarations

- `Papers.arxiv_2202_12158.doubleIntegA`, `Papers.arxiv_2202_12158.doubleIntegB`,
  `Papers.arxiv_2202_12158.doubleIntegBVec`, `Papers.arxiv_2202_12158.doubleIntegStep`,
  `Papers.arxiv_2202_12158.doubleIntegRollout`, `Papers.arxiv_2202_12158.doubleIntegA_mul`,
  `Papers.arxiv_2202_12158.doubleIntegA_pow`, `Papers.arxiv_2202_12158.doubleIntegA_det`,
  `Papers.arxiv_2202_12158.doubleIntegRollout_vel`,
  `Papers.arxiv_2202_12158.doubleIntegRollout_pos`,
  `Papers.arxiv_2202_12158.doubleIntegControllabilityMatrix`,
  `Papers.arxiv_2202_12158.doubleIntegControllabilityMatrix_det`,
  `Papers.arxiv_2202_12158.isControllable_doubleInteg`,
  `Papers.arxiv_2202_12158.isControllable_doubleInteg_iff`.
- `Papers.arxiv_2202_12158.doubleIntegHorizon`, `Papers.arxiv_2202_12158.doubleIntegDt`,
  `Papers.arxiv_2202_12158.doubleIntegAccel`, `Papers.arxiv_2202_12158.doubleIntegCovR`,
  `Papers.arxiv_2202_12158.doubleIntegInitState`,
  `Papers.arxiv_2202_12158.doubleIntegFinalState`,
  `Papers.arxiv_2202_12158.doubleIntegFinalWeight`,
  `Papers.arxiv_2202_12158.posDef_doubleIntegCovR`,
  `Papers.arxiv_2202_12158.isControllable_doubleInteg_table1`,
  `Papers.arxiv_2202_12158.doubleIntegDutyCycleMargin_bounds`,
  `Papers.arxiv_2202_12158.doubleInteg_fuel_lower_bound`,
  `Papers.arxiv_2202_12158.doubleInteg_displacement_bound_of_abs_le`,
  `Papers.arxiv_2202_12158.exists_doubleInteg_feasible_bangCoastBang`.
- `Papers.arxiv_2202_12158.doubleIntegStageCost`,
  `Papers.arxiv_2202_12158.doubleIntegTerminalCost`,
  `Papers.arxiv_2202_12158.doubleIntegTotalCost`,
  `Papers.arxiv_2202_12158.doubleIntegTerminalCost_nonneg`,
  `Papers.arxiv_2202_12158.doubleIntegTerminalCost_eq_zero_iff`,
  `Papers.arxiv_2202_12158.doubleIntegTerminalCost_eq_dotProduct`.

## Source correspondence

From `contents/4_num_example_double_integ.tex`
(`arXiv:2202.12158v1`):
- Section 4.1, Eq. (42): `doubleIntegA`, `doubleIntegB`,
  `doubleIntegBVec`, `doubleIntegStep`, `doubleIntegRollout`, `doubleIntegRollout_vel`,
  `doubleIntegRollout_pos`, `doubleIntegControllabilityMatrix`, `isControllable_doubleInteg`.
- Section 4.1, Eq. (43): `doubleIntegStageCost`, `doubleIntegTerminalCost`,
  `doubleIntegTotalCost`, and their nonnegativity, target-vanishing, and quadratic-form identities.
- Section 4.1–4.2, Table 1: `doubleIntegHorizon`,
  `doubleIntegDt`, `doubleIntegAccel`, `doubleIntegCovR`, `doubleIntegInitState`,
  `doubleIntegFinalState`, `doubleIntegFinalWeight`, `posDef_doubleIntegCovR`,
  `isControllable_doubleInteg_table1`, `doubleIntegDutyCycleMargin_bounds`,
  `doubleInteg_fuel_lower_bound`, `doubleInteg_displacement_bound_of_abs_le`,
  `exists_doubleInteg_feasible_bangCoastBang`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12158

open Matrix PaperLib

/-! ### Discrete-time double integrator matrices and rollout -/

section Dynamics

/-- State transition matrix
$A(\Delta t) = \begin{pmatrix} 1 & \Delta t \\ 0 & 1 \end{pmatrix}$ of the discrete-time
one-dimensional double integrator. -/
def doubleIntegA (Δt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then Δt else 0

/-- Defining entry formula for `Papers.arxiv_2202_12158.doubleIntegA`. -/
theorem doubleIntegA_def (Δt : ℝ) :
    doubleIntegA Δt =
      Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then Δt else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_12158.doubleIntegA`. -/
@[simp, grind =]
lemma doubleIntegA_apply (Δt : ℝ) (i j : Fin 2) :
    doubleIntegA Δt i j = if i = j then 1 else if i = 0 ∧ j = 1 then Δt else 0 := rfl

/-- Single-channel input matrix $B(b) = \begin{pmatrix} 0 \\ b \end{pmatrix}$ of the discrete-time
one-dimensional double integrator. -/
def doubleIntegB (b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then b else 0

/-- Defining entry formula for `Papers.arxiv_2202_12158.doubleIntegB`. -/
theorem doubleIntegB_def (b : ℝ) :
    doubleIntegB b = Matrix.of fun i _ ↦ if i = 1 then b else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_12158.doubleIntegB`. -/
@[simp, grind =]
lemma doubleIntegB_apply (b : ℝ) (i : Fin 2) (j : Fin 1) :
    doubleIntegB b i j = if i = 1 then b else 0 := rfl

/-- Input vector $(0, b)^\top \in \mathbb{R}^2$ of the discrete-time one-dimensional double
integrator. -/
def doubleIntegBVec (b : ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 1 then b else 0

/-- Defining coordinate formula for `Papers.arxiv_2202_12158.doubleIntegBVec`. -/
theorem doubleIntegBVec_def (b : ℝ) :
    doubleIntegBVec b = fun i ↦ if i = 1 then b else 0 := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2202_12158.doubleIntegBVec`. -/
@[simp, grind =]
lemma doubleIntegBVec_apply (b : ℝ) (i : Fin 2) :
    doubleIntegBVec b i = if i = 1 then b else 0 := rfl

/-- Vector-literal representation `doubleIntegBVec b = ![0, b]`. -/
theorem doubleIntegBVec_eq_cons (b : ℝ) : doubleIntegBVec b = ![0, b] := by
  ext i
  fin_cases i <;> simp

/-- Action of the $2 \times 1$ input matrix `doubleIntegB b` on a scalar control $u \in \mathbb{R}$
matches scalar multiplication of `doubleIntegBVec b`. -/
theorem doubleIntegB_mulVec_const (b u : ℝ) :
    doubleIntegB b *ᵥ (fun _ : Fin 1 ↦ u) = u • doubleIntegBVec b := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, mul_comm]

/-- One-step affine transition $x_{k+1} = A(\Delta t) x_k + u_k (0, b)^\top + w_k$ of the
discrete-time one-dimensional double integrator. -/
def doubleIntegStep (Δt b : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  doubleIntegA Δt *ᵥ x + u • doubleIntegBVec b + w

/-- Defining vector formula for `Papers.arxiv_2202_12158.doubleIntegStep`. -/
theorem doubleIntegStep_def (Δt b : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    doubleIntegStep Δt b x u w = doubleIntegA Δt *ᵥ x + u • doubleIntegBVec b + w := rfl

/-- Position coordinate of `Papers.arxiv_2202_12158.doubleIntegStep`:
$r_{k+1} = r_k + \Delta t \, v_k + w_{k, 0}$. -/
@[simp, grind =]
lemma doubleIntegStep_pos (Δt b : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    doubleIntegStep Δt b x u w 0 = x 0 + Δt * x 1 + w 0 := by
  simp [doubleIntegStep_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Velocity coordinate of `Papers.arxiv_2202_12158.doubleIntegStep`:
$v_{k+1} = v_k + b u_k + w_{k, 1}$. -/
@[simp, grind =]
lemma doubleIntegStep_vel (Δt b : ℝ) (x : Fin 2 → ℝ) (u : ℝ) (w : Fin 2 → ℝ) :
    doubleIntegStep Δt b x u w 1 = x 1 + b * u + w 1 := by
  simp [doubleIntegStep_def, Matrix.mulVec, dotProduct, mul_comm]

/-- Discrete-time state trajectory of the one-dimensional double integrator starting from `x₀` under
scalar control sequence `u` and additive disturbance sequence `w`, defined via
`Dynamics.stateRollout`. -/
def doubleIntegRollout (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ) :
    ℕ → Fin 2 → ℝ :=
  Dynamics.stateRollout (fun k x v ↦ doubleIntegStep Δt b x v (w k)) x₀ u

/-- Defining rollout characterization of `Papers.arxiv_2202_12158.doubleIntegRollout`. -/
theorem doubleIntegRollout_def (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ) :
    doubleIntegRollout Δt b x₀ u w =
      Dynamics.stateRollout (fun k x v ↦ doubleIntegStep Δt b x v (w k)) x₀ u := rfl

/-- At step `0`, `Papers.arxiv_2202_12158.doubleIntegRollout` equals the initial state `x₀`. -/
@[simp, grind =]
lemma doubleIntegRollout_zero (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ) :
    doubleIntegRollout Δt b x₀ u w 0 = x₀ := rfl

/-- One-step recursion for `Papers.arxiv_2202_12158.doubleIntegRollout`. -/
@[simp, grind =]
lemma doubleIntegRollout_succ (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ)
    (k : ℕ) :
    doubleIntegRollout Δt b x₀ u w (k + 1) =
      doubleIntegStep Δt b (doubleIntegRollout Δt b x₀ u w k) (u k) (w k) := rfl

/-- Under zero disturbance (`w = 0`), `doubleIntegRollout` agrees identically with the linear matrix
trajectory `Matrix.controlTrajectory (doubleIntegA Δt) (doubleIntegB b)`. -/
theorem doubleIntegRollout_zero_noise_eq_controlTrajectory (Δt b : ℝ) (x₀ : Fin 2 → ℝ)
    (u : ℕ → ℝ) :
    doubleIntegRollout Δt b x₀ u 0 =
      Matrix.controlTrajectory (doubleIntegA Δt) (doubleIntegB b) x₀ (fun k _ ↦ u k) := by
  have hstep :
      (fun (_ : ℕ) (x : Fin 2 → ℝ) (v : Fin 1 → ℝ) ↦
        doubleIntegA Δt *ᵥ x + doubleIntegB b *ᵥ v) =
      (fun _ x v ↦ doubleIntegStep Δt b x (v 0) 0) := by
    funext _ x v
    have hv : v = fun _ : Fin 1 ↦ v 0 := by ext j; fin_cases j; rfl
    rw [doubleIntegStep_def, add_zero, ← doubleIntegB_mulVec_const, ← hv]
  rw [← Dynamics.stateRollout_linear_eq_controlTrajectory, hstep]
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [doubleIntegRollout_succ, Dynamics.stateRollout_succ, ih, Pi.zero_apply]

/-- At zero time step, the transition matrix `doubleIntegA 0` is the $2 \times 2$ identity
matrix. -/
@[simp]
lemma doubleIntegA_zero : doubleIntegA 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Additive semigroup law for `doubleIntegA`:
$A(\Delta t_1) A(\Delta t_2) = A(\Delta t_1 + \Delta t_2)$. -/
theorem doubleIntegA_mul (Δt₁ Δt₂ : ℝ) :
    doubleIntegA Δt₁ * doubleIntegA Δt₂ = doubleIntegA (Δt₁ + Δt₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

/-- Closed-form power identity for `doubleIntegA`: $A(\Delta t)^n = A(n \Delta t)$ for every
$n \in \mathbb{N}$. -/
theorem doubleIntegA_pow (Δt : ℝ) (n : ℕ) :
    doubleIntegA Δt ^ n = doubleIntegA ((n : ℝ) * Δt) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, doubleIntegA_mul, Nat.cast_succ]
    congr 1
    ring

/-- The double integrator transition matrix `doubleIntegA Δt` is unimodular:
$\det A(\Delta t) = 1$. -/
theorem doubleIntegA_det (Δt : ℝ) : (doubleIntegA Δt).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- Closed-form velocity rollout at step $k$:
$v_k = x_0(1) + b \sum_{j=0}^{k-1} u_j + \sum_{j=0}^{k-1} w_j(1)$. -/
theorem doubleIntegRollout_vel (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ)
    (k : ℕ) :
    doubleIntegRollout Δt b x₀ u w k 1 =
      x₀ 1 + b * ∑ j ∈ Finset.range k, u j + ∑ j ∈ Finset.range k, w j 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [doubleIntegRollout_succ, doubleIntegStep_vel, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

/-- Closed-form position rollout at step $k$:
$r_k = x_0(0) + k \Delta t \, x_0(1) + b \Delta t \sum_{j=0}^{k-1} (k - 1 - j) u_j
+ \Delta t \sum_{j=0}^{k-1} (k - 1 - j) w_j(1) + \sum_{j=0}^{k-1} w_j(0)$. -/
theorem doubleIntegRollout_pos (Δt b : ℝ) (x₀ : Fin 2 → ℝ) (u : ℕ → ℝ) (w : ℕ → Fin 2 → ℝ)
    (k : ℕ) :
    doubleIntegRollout Δt b x₀ u w k 0 =
      x₀ 0 + (k : ℝ) * Δt * x₀ 1 +
        b * Δt * ∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) * u j +
        Δt * ∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) * w j 1 +
        ∑ j ∈ Finset.range k, w j 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [doubleIntegRollout_succ, doubleIntegStep_pos, ih, doubleIntegRollout_vel]
    have hshift : ∀ f : ℕ → ℝ,
        ∑ j ∈ Finset.range (k + 1), ((k + 1 - 1 - j : ℕ) : ℝ) * f j =
          (∑ j ∈ Finset.range k, ((k - 1 - j : ℕ) : ℝ) * f j) +
            ∑ j ∈ Finset.range k, f j := fun f ↦ by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero, zero_mul,
        add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hcast : ((k - j : ℕ) : ℝ) = ((k - 1 - j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show k - j = (k - 1 - j) + 1 by omega)
      rw [hcast]
      ring
    rw [hshift u, hshift (fun j ↦ w j 1), Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- The $2 \times 2$ Kalman controllability matrix $[B(b) \ \ A(\Delta t) B(b)]$ of the
discrete-time double integrator. -/
def doubleIntegControllabilityMatrix (Δt b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then doubleIntegB b i 0 else (doubleIntegA Δt * doubleIntegB b) i 0

/-- Defining column formula for `Papers.arxiv_2202_12158.doubleIntegControllabilityMatrix`. -/
theorem doubleIntegControllabilityMatrix_def (Δt b : ℝ) :
    doubleIntegControllabilityMatrix Δt b =
      Matrix.of fun i j ↦
        if j = 0 then doubleIntegB b i 0 else (doubleIntegA Δt * doubleIntegB b) i 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_12158.doubleIntegControllabilityMatrix`. -/
@[simp, grind =]
lemma doubleIntegControllabilityMatrix_apply (Δt b : ℝ) (i j : Fin 2) :
    doubleIntegControllabilityMatrix Δt b i j =
      if j = 0 then doubleIntegB b i 0 else (doubleIntegA Δt * doubleIntegB b) i 0 := rfl

/-- Determinant of the double integrator controllability matrix:
$\det [B(b) \ \ A(\Delta t) B(b)] = -\Delta t \, b^2$. -/
theorem doubleIntegControllabilityMatrix_det (Δt b : ℝ) :
    (doubleIntegControllabilityMatrix Δt b).det = -(Δt * b ^ 2) := by
  rw [Matrix.det_fin_two]
  simp [Matrix.mul_apply]
  ring

/-- The discrete-time double integrator `(doubleIntegA Δt, doubleIntegB b)` is controllable over
$\mathbb{R}$ whenever $\Delta t \ne 0$ and $b \ne 0$. -/
theorem isControllable_doubleInteg {Δt b : ℝ} (hΔt : Δt ≠ 0) (hb : b ≠ 0) :
    Matrix.IsControllable (doubleIntegA Δt) (doubleIntegB b) := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hv₀ :
      (doubleIntegA Δt ^ 0 * doubleIntegB b) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        Matrix.reachableSubmodule (doubleIntegA Δt) (doubleIntegB b) :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (doubleIntegA Δt) (doubleIntegB b) 0 _
  have hv₁ :
      (doubleIntegA Δt ^ 1 * doubleIntegB b) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ)) ∈
        Matrix.reachableSubmodule (doubleIntegA Δt) (doubleIntegB b) :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule (doubleIntegA Δt) (doubleIntegB b) 1 _
  have hcomb :
      (x 0 / (Δt * b)) •
          ((doubleIntegA Δt ^ 1 * doubleIntegB b) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) +
        ((x 1 - x 0 / Δt) / b) •
          ((doubleIntegA Δt ^ 0 * doubleIntegB b) *ᵥ (fun _ : Fin 1 ↦ (1 : ℝ))) = x := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one, pow_zero,
        Matrix.one_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, doubleIntegA_apply, doubleIntegB_apply]
      norm_num
      field_simp [hΔt, hb]
    · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_one, pow_zero,
        Matrix.one_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, doubleIntegA_apply, doubleIntegB_apply]
      norm_num
      field_simp [hΔt, hb]
      ring
  rw [← hcomb]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv₁) (Submodule.smul_mem _ _ hv₀)

/-- Exact controllability characterization for the discrete-time double integrator:
`(doubleIntegA Δt, doubleIntegB b)` is controllable over $\mathbb{R}$ if and only if
$\Delta t \ne 0$ and $b \ne 0$. -/
theorem isControllable_doubleInteg_iff {Δt b : ℝ} :
    Matrix.IsControllable (doubleIntegA Δt) (doubleIntegB b) ↔ Δt ≠ 0 ∧ b ≠ 0 := by
  refine ⟨fun hc ↦ ?_, fun ⟨hΔt, hb⟩ ↦ isControllable_doubleInteg hΔt hb⟩
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈
      Matrix.reachableSubmodule (doubleIntegA Δt) (doubleIntegB b) := by
    rw [Matrix.isControllable_iff.mp hc]
    trivial
  obtain ⟨N, u, hu⟩ := Matrix.mem_reachableSubmodule_iff_exists_control.mp hmem
  have htraj :
      doubleIntegRollout Δt b 0 (fun k ↦ u k 0) 0 N = ![1, 0] := by
    have hcongr : (fun k _ ↦ u k 0) = u := by
      funext k j; fin_cases j; rfl
    rw [doubleIntegRollout_zero_noise_eq_controlTrajectory, hcongr, hu]
  have hpos := congr_fun htraj 0
  rw [doubleIntegRollout_pos] at hpos
  simp only [Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add,
    Matrix.cons_val_zero] at hpos
  constructor
  · intro hΔt
    rw [hΔt, mul_zero, zero_mul] at hpos
    norm_num at hpos
  · intro hb
    rw [hb, zero_mul, zero_mul] at hpos
    norm_num at hpos

end Dynamics

/-! ### Benchmark parameter settings, duty-cycle margin, fuel bounds, and reachability -/

section BenchmarkParameters

/-- Stage horizon $N = 39$ of the double integrator benchmark. -/
def doubleIntegHorizon : ℕ := 39

/-- Defining value of `Papers.arxiv_2202_12158.doubleIntegHorizon`. -/
theorem doubleIntegHorizon_def : doubleIntegHorizon = 39 := rfl

/-- Evaluation of `Papers.arxiv_2202_12158.doubleIntegHorizon`. -/
@[simp, grind =]
lemma doubleIntegHorizon_eq : doubleIntegHorizon = 39 := rfl

/-- Time step $\Delta t = 0.15 = 3 / 20$ of the double integrator benchmark. -/
noncomputable def doubleIntegDt : ℝ := 3 / 20

/-- Defining value of `Papers.arxiv_2202_12158.doubleIntegDt`. -/
theorem doubleIntegDt_def : doubleIntegDt = 3 / 20 := rfl

/-- Evaluation of `Papers.arxiv_2202_12158.doubleIntegDt`. -/
@[simp, grind =]
lemma doubleIntegDt_eq : doubleIntegDt = 3 / 20 := rfl

/-- Acceleration magnitude $b = 0.25 = 1 / 4$ of the double integrator benchmark. -/
noncomputable def doubleIntegAccel : ℝ := 1 / 4

/-- Defining value of `Papers.arxiv_2202_12158.doubleIntegAccel`. -/
theorem doubleIntegAccel_def : doubleIntegAccel = 1 / 4 := rfl

/-- Evaluation of `Papers.arxiv_2202_12158.doubleIntegAccel`. -/
@[simp, grind =]
lemma doubleIntegAccel_eq : doubleIntegAccel = 1 / 4 := rfl

/-- Additive uncertainty covariance matrix
$\mathrm{R}_k = \mathrm{diag}(10^{-20}, 2.5 \times 10^{-4})$ of the double integrator
benchmark. -/
noncomputable def doubleIntegCovR : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(1 : ℝ) / 10 ^ 20, (25 : ℝ) / 100000]

/-- Defining diagonal matrix formula for `Papers.arxiv_2202_12158.doubleIntegCovR`. -/
theorem doubleIntegCovR_def :
    doubleIntegCovR = Matrix.diagonal ![(1 : ℝ) / 10 ^ 20, (25 : ℝ) / 100000] := rfl

/-- Entrywise evaluation of `Papers.arxiv_2202_12158.doubleIntegCovR`. -/
@[simp, grind =]
lemma doubleIntegCovR_apply (i j : Fin 2) :
    doubleIntegCovR i j =
      if i = j then (![(1 : ℝ) / 10 ^ 20, (25 : ℝ) / 100000] : Fin 2 → ℝ) i else 0 := rfl

/-- Nominal initial state $\bar{x}_0 = [-10, 0]^\top$ of the double integrator benchmark. -/
def doubleIntegInitState : Fin 2 → ℝ := ![-10, 0]

/-- Defining vector formula for `Papers.arxiv_2202_12158.doubleIntegInitState`. -/
theorem doubleIntegInitState_def : doubleIntegInitState = ![-10, 0] := rfl

/-- Initial position coordinate of `Papers.arxiv_2202_12158.doubleIntegInitState`. -/
@[simp, grind =]
lemma doubleIntegInitState_zero : doubleIntegInitState 0 = -10 := rfl

/-- Initial velocity coordinate of `Papers.arxiv_2202_12158.doubleIntegInitState`. -/
@[simp, grind =]
lemma doubleIntegInitState_one : doubleIntegInitState 1 = 0 := rfl

/-- Nominal target final state $\bar{x}_N = [0, 0]^\top$ of the double integrator benchmark. -/
def doubleIntegFinalState : Fin 2 → ℝ := ![0, 0]

/-- Defining vector formula for `Papers.arxiv_2202_12158.doubleIntegFinalState`. -/
theorem doubleIntegFinalState_def : doubleIntegFinalState = ![0, 0] := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2202_12158.doubleIntegFinalState`. -/
@[simp, grind =]
lemma doubleIntegFinalState_apply (i : Fin 2) : doubleIntegFinalState i = 0 := by
  fin_cases i <;> rfl

/-- Terminal penalty weight $c_f = 10^4$ of the double integrator benchmark. -/
def doubleIntegFinalWeight : ℝ := 10000

/-- Defining value of `Papers.arxiv_2202_12158.doubleIntegFinalWeight`. -/
theorem doubleIntegFinalWeight_def : doubleIntegFinalWeight = 10000 := rfl

/-- Evaluation of `Papers.arxiv_2202_12158.doubleIntegFinalWeight`. -/
@[simp, grind =]
lemma doubleIntegFinalWeight_eq : doubleIntegFinalWeight = 10000 := rfl

/-- The benchmark uncertainty covariance matrix `doubleIntegCovR` is positive definite. -/
theorem posDef_doubleIntegCovR : doubleIntegCovR.PosDef := by
  rw [doubleIntegCovR_def, Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num

/-- The double integrator system at the benchmark parameters (`Δt = 3 / 20`, `b = 1 / 4`) is
controllable over $\mathbb{R}$. -/
theorem isControllable_doubleInteg_table1 :
    Matrix.IsControllable (doubleIntegA doubleIntegDt) (doubleIntegB doubleIntegAccel) :=
  isControllable_doubleInteg (by rw [doubleIntegDt_def]; norm_num)
    (by rw [doubleIntegAccel_def]; norm_num)

/-- Exact verification of the `81%` duty-cycle margin needed to compensate the $3\sigma$ velocity
disturbance $\sigma_v = \sqrt{2.5 \times 10^{-4}}$ at acceleration $b = 1/4$:
$0.81 < 1 - 3 \sqrt{25 / 100000} / b < 0.811$. -/
theorem doubleIntegDutyCycleMargin_bounds :
    (81 : ℝ) / 100 < 1 - 3 * Real.sqrt ((25 : ℝ) / 100000) / doubleIntegAccel ∧
      1 - 3 * Real.sqrt ((25 : ℝ) / 100000) / doubleIntegAccel < (811 : ℝ) / 1000 := by
  rw [doubleIntegAccel_def]
  have hsq_lt : Real.sqrt ((25 : ℝ) / 100000) < 19 / 1200 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hlt_sq : (189 : ℝ) / 12000 < Real.sqrt ((25 : ℝ) / 100000) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Helper identity: the sum of centered linear weights
$\sum_{k=0}^{N-1} \left|\frac{N - 1}{2} - k\right|$ is bounded above by $N^2 / 4$. -/
private lemma sum_abs_half_sub_le (N : ℕ) :
    ∑ k ∈ Finset.range N, |((N : ℝ) - 1) / 2 - (k : ℝ)| ≤ (N : ℝ) ^ 2 / 4 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    match N with
    | 0 => simp
    | 1 => norm_num
    | N + 2 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid :
          ∑ k ∈ Finset.range N, |(((N + 2 : ℕ) : ℝ) - 1) / 2 - ((k + 1 : ℕ) : ℝ)| =
            ∑ k ∈ Finset.range N, |((N : ℝ) - 1) / 2 - (k : ℝ)| := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        push_cast
        ring
      have h0 : |(((N + 2 : ℕ) : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ)| = ((N : ℝ) + 1) / 2 := by
        have hnn : 0 ≤ ((N : ℝ) + 1) / 2 := by positivity
        rw [show (((N + 2 : ℕ) : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ) = ((N : ℝ) + 1) / 2 by
          push_cast; ring, abs_of_nonneg hnn]
      have hlast :
          |(((N + 2 : ℕ) : ℝ) - 1) / 2 - ((N + 1 : ℕ) : ℝ)| = ((N : ℝ) + 1) / 2 := by
        have hnn : 0 ≤ ((N : ℝ) + 1) / 2 := by positivity
        rw [show (((N + 2 : ℕ) : ℝ) - 1) / 2 - ((N + 1 : ℕ) : ℝ) = -(((N : ℝ) + 1) / 2) by
          push_cast; ring, abs_neg, abs_of_nonneg hnn]
      rw [hmid, h0, hlast]
      have hrec := ih N (by omega)
      push_cast
      linarith

/-- Helper identity shifting the reverse-time linear weights $(N - 1 - k)$ to the centered weights
$\frac{N - 1}{2} - k$ whenever $\sum_{k=0}^{N-1} u_k = 0$. -/
private lemma sum_rev_weight_eq_centered {N : ℕ} {u : ℕ → ℝ}
    (hsum : ∑ k ∈ Finset.range N, u k = 0) :
    ∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k =
      ∑ k ∈ Finset.range N, (((N : ℝ) - 1) / 2 - (k : ℝ)) * u k := by
  have hzero :
      ∑ k ∈ Finset.range N, (((N : ℝ) - 1) / 2) * u k = 0 := by
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hsub :
      (∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k) -
        ∑ k ∈ Finset.range N, (((N : ℝ) - 1) / 2) * u k =
        ∑ k ∈ Finset.range N, (((N : ℝ) - 1) / 2 - (k : ℝ)) * u k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hcast : ((N - 1 - k : ℕ) : ℝ) = (N : ℝ) - 1 - (k : ℝ) := by
      have hle : 1 + k ≤ N := by omega
      rw [Nat.sub_sub, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
      ring
    rw [hcast]
    ring
  linarith

/-- Minimum-fuel ($\ell_1$ control-effort) lower bound for zero-noise double integrator rest-to-rest
transfers from `![r₀, 0]` to `![0, 0]` in $N \ge 2$ steps:
$\frac{2 |r_0|}{b \, \Delta t \, (N - 1)} \le \sum_{k=0}^{N-1} |u_k|$. -/
theorem doubleInteg_fuel_lower_bound {N : ℕ} {Δt b r₀ : ℝ} {u : ℕ → ℝ}
    (hN : 2 ≤ N) (hΔt : 0 < Δt) (hb : 0 < b)
    (hreach : doubleIntegRollout Δt b ![r₀, 0] u 0 N = ![0, 0]) :
    2 * |r₀| / (b * Δt * ((N : ℝ) - 1)) ≤ ∑ k ∈ Finset.range N, |u k| := by
  have hvel := congr_fun hreach 1
  rw [doubleIntegRollout_vel] at hvel
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, Finset.sum_const_zero,
    zero_add, add_zero] at hvel
  have hsum : ∑ k ∈ Finset.range N, u k = 0 :=
    (mul_eq_zero.mp hvel).resolve_left hb.ne'
  have hpos := congr_fun hreach 0
  rw [doubleIntegRollout_pos] at hpos
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero, add_zero,
    Finset.sum_const_zero] at hpos
  have hr₀ : r₀ = -(b * Δt * ∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k) := by
    linarith
  have habs_sum :
      |∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k| ≤
        (((N : ℝ) - 1) / 2) * ∑ k ∈ Finset.range N, |u k| := by
    rw [sum_rev_weight_eq_centered hsum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkN : k < N := Finset.mem_range.mp hk
    have hk_le : (k : ℝ) ≤ (N : ℝ) - 1 := by
      have hcast : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (show k + 1 ≤ N from hkN)
      linarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith
  have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hden : 0 < b * Δt * ((N : ℝ) - 1) := by positivity
  rw [div_le_iff₀ hden]
  have habs_r₀ : |r₀| = b * Δt * |∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k| := by
    rw [hr₀, abs_neg, abs_mul, abs_of_pos (mul_pos hb hΔt)]
  rw [habs_r₀]
  have hmul := mul_le_mul_of_nonneg_left habs_sum (show 0 ≤ 2 * (b * Δt) by positivity)
  linarith

/-- Symmetric displacement bound under bounded zero-mean controls: if $|u_k| \le u_{\max}$ for all
$k < N$ and $\sum_{k=0}^{N-1} u_k = 0$, then
$\left|\sum_{k=0}^{N-1} (N - 1 - k) u_k\right| \le u_{\max} N^2 / 4$. -/
theorem doubleInteg_displacement_bound_of_abs_le {N : ℕ} {umax : ℝ} {u : ℕ → ℝ}
    (hbound : ∀ k < N, |u k| ≤ umax) (hsum : ∑ k ∈ Finset.range N, u k = 0) :
    |∑ k ∈ Finset.range N, ((N - 1 - k : ℕ) : ℝ) * u k| ≤ umax * ((N : ℝ) ^ 2 / 4) := by
  cases N with
  | zero => simp
  | succ N =>
    have humax : 0 ≤ umax := (abs_nonneg (u 0)).trans (hbound 0 (Nat.zero_lt_succ N))
    rw [sum_rev_weight_eq_centered hsum]
    calc
      |∑ k ∈ Finset.range (N + 1), ((((N + 1 : ℕ) : ℝ) - 1) / 2 - (k : ℝ)) * u k|
        ≤ ∑ k ∈ Finset.range (N + 1),
            |((((N + 1 : ℕ) : ℝ) - 1) / 2 - (k : ℝ)) * u k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (N + 1),
            |((((N + 1 : ℕ) : ℝ) - 1) / 2 - (k : ℝ))| * umax := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbound k (Finset.mem_range.mp hk)) (abs_nonneg _)
      _ = umax * ∑ k ∈ Finset.range (N + 1), |((((N + 1 : ℕ) : ℝ) - 1) / 2 - (k : ℝ))| := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ umax * (((N + 1 : ℕ) : ℝ) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left (sum_abs_half_sub_le (N + 1)) humax

/-- Reachability at the `81%` duty cycle for the Table 1 double integrator benchmark: there exists
an explicit symmetric bang-coast-bang control sequence `u` bounded by `|u k| ≤ 81 / 100` for all
`k < 39` that steers `![-10, 0]` to `![0, 0]` in `39` steps under zero noise. -/
theorem exists_doubleInteg_feasible_bangCoastBang :
    ∃ u : ℕ → ℝ,
      (∀ k < doubleIntegHorizon, |u k| ≤ 81 / 100) ∧
      (∀ k < doubleIntegHorizon, u (doubleIntegHorizon - 1 - k) = -u k) ∧
      doubleIntegRollout doubleIntegDt doubleIntegAccel doubleIntegInitState u 0
        doubleIntegHorizon = doubleIntegFinalState := by
  let u : ℕ → ℝ := fun k ↦
    if k < 15 then (20 : ℝ) / 27
    else if 24 ≤ k ∧ k < 39 then -((20 : ℝ) / 27)
    else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · intro k hk
    rw [doubleIntegHorizon_def] at hk
    dsimp only [u]
    split_ifs <;> norm_num
  · intro k hk
    rw [doubleIntegHorizon_def] at hk ⊢
    dsimp only [u]
    by_cases h1 : k < 15
    · have h2 : ¬ 39 - 1 - k < 15 := by omega
      have h3 : 24 ≤ 39 - 1 - k ∧ 39 - 1 - k < 39 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : 24 ≤ k ∧ k < 39
      · have h3 : 39 - 1 - k < 15 := by omega
        simp [h1, h2, h3]
      · have h3 : ¬ 39 - 1 - k < 15 := by omega
        have h4 : ¬ (24 ≤ 39 - 1 - k ∧ 39 - 1 - k < 39) := by omega
        simp [h1, h2, h3, h4]
  · have hsum_u : ∑ k ∈ Finset.range 39, u k = 0 := by
      rw [show (39 : ℕ) = 24 + 15 by rfl, Finset.sum_range_add,
        show (24 : ℕ) = 15 + 9 by rfl, Finset.sum_range_add]
      have h1 : ∑ k ∈ Finset.range 15, u k = ∑ _k ∈ Finset.range 15, ((20 : ℝ) / 27) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < 15 := Finset.mem_range.mp hk
        simp [u, hk']
      have h2 : ∑ k ∈ Finset.range 9, u (15 + k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k < 9 := Finset.mem_range.mp hk
        have ha : ¬ 15 + k < 15 := by omega
        have hb : ¬ (24 ≤ 15 + k ∧ 15 + k < 39) := by omega
        simp [u, ha, hb]
      have h3 : ∑ k ∈ Finset.range 15, u (24 + k) = ∑ _k ∈ Finset.range 15, (-((20 : ℝ) / 27)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < 15 := Finset.mem_range.mp hk
        have ha : ¬ 24 + k < 15 := by omega
        have hb : 24 ≤ 24 + k ∧ 24 + k < 39 := by omega
        simp [u, ha, hb]
      rw [h1, h2, h3]
      norm_num
    have hsum_pos : ∑ k ∈ Finset.range 39, ((39 - 1 - k : ℕ) : ℝ) * u k = 800 / 3 := by
      rw [show (39 : ℕ) = 24 + 15 by rfl, Finset.sum_range_add,
        show (24 : ℕ) = 15 + 9 by rfl, Finset.sum_range_add]
      have h2 : ∑ k ∈ Finset.range 9, ((39 - 1 - (15 + k) : ℕ) : ℝ) * u (15 + k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk' : k < 9 := Finset.mem_range.mp hk
        have ha : ¬ 15 + k < 15 := by omega
        have hb : ¬ (24 ≤ 15 + k ∧ 15 + k < 39) := by omega
        simp [u, ha, hb]
      rw [h2, add_zero, ← Finset.sum_add_distrib]
      have hpair :
          ∑ k ∈ Finset.range 15,
              (((39 - 1 - k : ℕ) : ℝ) * u k +
                ((39 - 1 - (24 + k) : ℕ) : ℝ) * u (24 + k)) =
            ∑ _k ∈ Finset.range 15, (24 : ℝ) * ((20 : ℝ) / 27) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' : k < 15 := Finset.mem_range.mp hk
        have ha : ¬ 24 + k < 15 := by omega
        have hb : 24 ≤ 24 + k ∧ 24 + k < 39 := by omega
        have hc1 : ((39 - 1 - k : ℕ) : ℝ) = (38 : ℝ) - (k : ℝ) := by
          rw [show 39 - 1 - k = 38 - k by omega, Nat.cast_sub (by omega)]
          norm_num
        have hc2 : ((39 - 1 - (24 + k) : ℕ) : ℝ) = (14 : ℝ) - (k : ℝ) := by
          rw [show 39 - 1 - (24 + k) = 14 - k by omega, Nat.cast_sub (by omega)]
          norm_num
        simp only [u, hk', ha, hb, and_self, ↓reduceIte]
        rw [hc1, hc2]
        ring
      rw [hpair]
      norm_num
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, doubleIntegRollout_pos, doubleIntegHorizon_def, doubleIntegDt_def,
        doubleIntegAccel_def, doubleIntegInitState_zero, doubleIntegInitState_one,
        doubleIntegFinalState_apply, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero]
      rw [hsum_pos]
      norm_num
    · simp only [Fin.mk_one, doubleIntegRollout_vel, doubleIntegHorizon_def, doubleIntegAccel_def,
        doubleIntegInitState_one, doubleIntegFinalState_apply, Pi.zero_apply,
        Finset.sum_const_zero, zero_add, add_zero]
      rw [hsum_u]
      norm_num

end BenchmarkParameters

/-! ### Stage, terminal, and total cost functionals -/

section ObjectiveFunctional

/-- Per-stage control-norm ($\Delta V$) cost $l(u) = |u|$ for the one-dimensional double
integrator. -/
def doubleIntegStageCost (u : ℝ) : ℝ := |u|

/-- Curried definitional formula for `Papers.arxiv_2202_12158.doubleIntegStageCost`. -/
theorem doubleIntegStageCost_def : doubleIntegStageCost = fun u ↦ |u| := rfl

/-- Pointwise evaluation of `Papers.arxiv_2202_12158.doubleIntegStageCost`. -/
@[simp, grind =]
lemma doubleIntegStageCost_apply (u : ℝ) : doubleIntegStageCost u = |u| := rfl

/-- Nonnegativity of `Papers.arxiv_2202_12158.doubleIntegStageCost`. -/
theorem doubleIntegStageCost_nonneg (u : ℝ) : 0 ≤ doubleIntegStageCost u :=
  abs_nonneg u

/-- `Papers.arxiv_2202_12158.doubleIntegStageCost` vanishes if and only if the control input is
zero. -/
theorem doubleIntegStageCost_eq_zero_iff (u : ℝ) : doubleIntegStageCost u = 0 ↔ u = 0 :=
  abs_eq_zero

/-- Terminal quadratic penalty $\varphi(c_f, \bar{x}_N, x) = c_f ((x_0 - \bar{x}_{N,0})^2 +
(x_1 - \bar{x}_{N,1})^2)$ penalizing final-state violation. -/
def doubleIntegTerminalCost (cf : ℝ) (xTarget x : Fin 2 → ℝ) : ℝ :=
  cf * ((x 0 - xTarget 0) ^ 2 + (x 1 - xTarget 1) ^ 2)

/-- Curried definitional formula for `Papers.arxiv_2202_12158.doubleIntegTerminalCost`. -/
theorem doubleIntegTerminalCost_def (cf : ℝ) (xTarget : Fin 2 → ℝ) :
    doubleIntegTerminalCost cf xTarget =
      fun x ↦ cf * ((x 0 - xTarget 0) ^ 2 + (x 1 - xTarget 1) ^ 2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2202_12158.doubleIntegTerminalCost`. -/
@[simp, grind =]
lemma doubleIntegTerminalCost_apply (cf : ℝ) (xTarget x : Fin 2 → ℝ) :
    doubleIntegTerminalCost cf xTarget x =
      cf * ((x 0 - xTarget 0) ^ 2 + (x 1 - xTarget 1) ^ 2) := rfl

/-- Dot-product quadratic form identity for `Papers.arxiv_2202_12158.doubleIntegTerminalCost`:
$\varphi(c_f, \bar{x}_N, x) = c_f (x - \bar{x}_N) \cdot (x - \bar{x}_N)$. -/
theorem doubleIntegTerminalCost_eq_dotProduct (cf : ℝ) (xTarget x : Fin 2 → ℝ) :
    doubleIntegTerminalCost cf xTarget x = cf * ((x - xTarget) ⬝ᵥ (x - xTarget)) := by
  simp [dotProduct, Fin.sum_univ_two, sq]

/-- Matrix quadratic form identity for `Papers.arxiv_2202_12158.doubleIntegTerminalCost`:
$\varphi(c_f, \bar{x}_N, x) = (x - \bar{x}_N)^\top (c_f I_2) (x - \bar{x}_N)$. -/
theorem doubleIntegTerminalCost_eq_quadratic (cf : ℝ) (xTarget x : Fin 2 → ℝ) :
    doubleIntegTerminalCost cf xTarget x =
      (x - xTarget) ⬝ᵥ ((cf • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (x - xTarget)) := by
  rw [doubleIntegTerminalCost_eq_dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Nonnegativity of `Papers.arxiv_2202_12158.doubleIntegTerminalCost` for nonnegative weight
`cf ≥ 0`. -/
theorem doubleIntegTerminalCost_nonneg {cf : ℝ} (hcf : 0 ≤ cf) (xTarget x : Fin 2 → ℝ) :
    0 ≤ doubleIntegTerminalCost cf xTarget x := by
  rw [doubleIntegTerminalCost_apply]
  positivity

/-- For positive weight `cf > 0`, `Papers.arxiv_2202_12158.doubleIntegTerminalCost` vanishes if
and only if the terminal state equals the target state `xTarget`. -/
theorem doubleIntegTerminalCost_eq_zero_iff {cf : ℝ} (hcf : 0 < cf) (xTarget x : Fin 2 → ℝ) :
    doubleIntegTerminalCost cf xTarget x = 0 ↔ x = xTarget := by
  rw [doubleIntegTerminalCost_apply, mul_eq_zero, or_iff_right hcf.ne']
  constructor
  · intro h
    have h0 : (x 0 - xTarget 0) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - xTarget 1)]
    have h1 : (x 1 - xTarget 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x 0 - xTarget 0)]
    ext i
    fin_cases i
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
  · rintro rfl
    simp

/-- Realization-level total objective functional
$J(u, x_N) = \sum_{k=0}^{N-1} |u_k| + c_f \|x_N - \bar{x}_N\|_2^2$ for the double integrator
optimal control problem. -/
def doubleIntegTotalCost (N : ℕ) (cf : ℝ) (xTarget : Fin 2 → ℝ) (u : ℕ → ℝ) (xN : Fin 2 → ℝ) :
    ℝ :=
  (∑ k ∈ Finset.range N, doubleIntegStageCost (u k)) + doubleIntegTerminalCost cf xTarget xN

/-- Defining sum-plus-terminal formula for `Papers.arxiv_2202_12158.doubleIntegTotalCost`. -/
theorem doubleIntegTotalCost_def (N : ℕ) (cf : ℝ) (xTarget : Fin 2 → ℝ) (u : ℕ → ℝ)
    (xN : Fin 2 → ℝ) :
    doubleIntegTotalCost N cf xTarget u xN =
      (∑ k ∈ Finset.range N, doubleIntegStageCost (u k)) +
        doubleIntegTerminalCost cf xTarget xN := rfl

/-- Pointwise evaluation of `Papers.arxiv_2202_12158.doubleIntegTotalCost`. -/
@[simp, grind =]
lemma doubleIntegTotalCost_apply (N : ℕ) (cf : ℝ) (xTarget : Fin 2 → ℝ) (u : ℕ → ℝ)
    (xN : Fin 2 → ℝ) :
    doubleIntegTotalCost N cf xTarget u xN =
      (∑ k ∈ Finset.range N, |u k|) +
        cf * ((xN 0 - xTarget 0) ^ 2 + (xN 1 - xTarget 1) ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2202_12158.doubleIntegTotalCost` for `cf ≥ 0`. -/
theorem doubleIntegTotalCost_nonneg {cf : ℝ} (hcf : 0 ≤ cf) (N : ℕ) (xTarget : Fin 2 → ℝ)
    (u : ℕ → ℝ) (xN : Fin 2 → ℝ) :
    0 ≤ doubleIntegTotalCost N cf xTarget u xN :=
  add_nonneg (Finset.sum_nonneg fun k _ ↦ abs_nonneg (u k))
    (doubleIntegTerminalCost_nonneg hcf xTarget xN)

/-- Along a trajectory meeting the target state `xN = xTarget`, `doubleIntegTotalCost` reduces to
the total $\Delta V$ fuel cost $\sum_{k=0}^{N-1} |u_k|$. -/
theorem doubleIntegTotalCost_of_eq_target (N : ℕ) (cf : ℝ) (xTarget : Fin 2 → ℝ) (u : ℕ → ℝ) :
    doubleIntegTotalCost N cf xTarget u xTarget = ∑ k ∈ Finset.range N, |u k| := by
  simp

end ObjectiveFunctional

end Papers.arxiv_2202_12158
