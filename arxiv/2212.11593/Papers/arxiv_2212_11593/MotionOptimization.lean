module

/- Source paper attribution (adapted work):
   Adapted from: Liqun Qi, "Motion, Unit Dual Quaternion and Motion Optimization",
   arXiv:2212.11593 (v1), https://arxiv.org/abs/2212.11593. Copyright (c) 2022 Liqun Qi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original author is implied.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2212_11593.MotionNorms
public import Papers.arxiv_2212_11593.UnitDualQuaternion

/-!
# Unconstrained Motion Optimization and Robotics Calibration Models

This module formalizes Section 3 (*Motion Optimization*, lines 276–355) of Liqun Qi,
*Motion, Unit Dual Quaternion and Motion Optimization* (`arXiv:2212.11593v1`), building on
`Papers.arxiv_2212_11593.MotionNorms` and `Papers.arxiv_2212_11593.UnitDualQuaternion`
inside `namespace Papers.arxiv_2212_11593` using standard Lean axioms:

1. **General unconstrained motion optimization**: least-squares objective
   `motionOptObjective σ z x = (1 / 2) * motionVecNorm σ (z x) ^ 2`, separable componentwise
   expansion, nonnegativity, exact zero-residual characterization, and global optimality on
   `Set.univ` at vanishing residuals.
2. **Shiu–Ahmad / Tsai–Lenz hand-eye calibration ($AX = XB$, $n = 1$)**: residual
   `handEyeResidual` and unconstrained six-dimensional objective `handEyeObjective`,
   specialization from `motionOptObjective`, zero-objective characterization up to `±1`, global
   optimality on `Set.univ` for exact solutions of $\hat a^{(i)} \hat q = \hat q \hat b^{(i)}$
   (including existence via `udqOp_surjective`), and a non-degenerate witness.
3. **Zhuang–Roth–Sudhakar robot-world / hand-eye calibration ($AX = YB$, $n = 2$)**: residual
   `robotWorldResidual` and twelve-dimensional objective `robotWorldObjective`, zero-objective
   characterization, global optimality for exact solutions of
   $\hat a^{(i)} \hat q = \hat p \hat b^{(i)}$, diagonal reduction to `handEyeObjective`, and a
   non-degenerate witness.
4. **Pose-graph SLAM on a directed graph $G = (V, E)$**: arc residual `slamArcResidual`, conjugate
   formula `slamArcResidual_coe_star`, pose reconstruction `udqOp_motionOp_poses`, decidability-free
   objective `slamObjective`, bridge to `motionOptObjective`, global optimality for consistent
   poses, and a concrete non-degenerate three-vertex pose-graph SLAM witness.

## Mathematical notes on Section 3 examples

* In `main.tex` line 301, the preprint writes
  $z_i = M(\hat a^{(i)} \hat q (\hat p \hat b^{(i)})^{-1})$ with $\hat p$ in place of $\hat q$;
  since Example 1 has $n = 1$ and Eq. (17) is $\hat a^{(i)} \hat q = \hat q \hat b^{(i)}$
  with $\hat q = \hat U(x)$, the residual is
  $z_i = M(\hat a^{(i)} \hat q (\hat q \hat b^{(i)})^{-1})$ (`handEyeResidual`).
* In `main.tex` line 343, $\hat p_i = \hat U(x^{(i)})$ for $x^{(i)} = M(\hat p_i)$ holds on the
  non-exceptional domain `stdUnit (p i) ≠ negOneUnitary` (`udqOp_motionOp_poses`).
-/

public section

namespace Papers.arxiv_2212_11593

open DualNumber
open scoped Quaternion RealInnerProductSpace

/-! ### 1. General unconstrained motion optimization -/

section GeneralMotionOptimization

/-- Unconstrained least-squares motion optimization objective
`(1 / 2) * motionVecNorm σ (z x) ^ 2` for a residual map `z : (Fin n → Motion) → (Fin m → Motion)`.
-/
@[nolint defsWithUnderscore]
noncomputable def motionOptObjective (σ : ℝ) {n m : ℕ}
    (z : (Fin n → Motion) → (Fin m → Motion)) (x : Fin n → Motion) : ℝ :=
  (1 / 2 : ℝ) * motionVecNorm σ (z x) ^ 2

/-- Definitional formula for `motionOptObjective`. -/
theorem motionOptObjective_def (σ : ℝ) {n m : ℕ}
    (z : (Fin n → Motion) → (Fin m → Motion)) (x : Fin n → Motion) :
    motionOptObjective σ z x = (1 / 2 : ℝ) * motionVecNorm σ (z x) ^ 2 := by
  rfl

/-- Separable componentwise expansion of `motionOptObjective` when `0 ≤ σ`. -/
theorem motionOptObjective_eq_sum {σ : ℝ} (hσ : 0 ≤ σ) {n m : ℕ}
    (z : (Fin n → Motion) → (Fin m → Motion)) (x : Fin n → Motion) :
    motionOptObjective σ z x =
      (1 / 2 : ℝ) * ∑ i : Fin m, (‖(z x i).1‖ ^ 2 + σ * ‖(z x i).2‖ ^ 2) := by
  rw [motionOptObjective_def, sq_motionVecNorm hσ]

/-- `motionOptObjective` is everywhere nonnegative. -/
theorem motionOptObjective_nonneg (σ : ℝ) {n m : ℕ}
    (z : (Fin n → Motion) → (Fin m → Motion)) (x : Fin n → Motion) :
    0 ≤ motionOptObjective σ z x := by
  rw [motionOptObjective_def]
  positivity

/-- For `0 < σ`, `motionOptObjective σ z x` vanishes if and only if `z x = 0`. -/
theorem motionOptObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {n m : ℕ}
    (z : (Fin n → Motion) → (Fin m → Motion)) (x : Fin n → Motion) :
    motionOptObjective σ z x = 0 ↔ z x = 0 := by
  rw [motionOptObjective_def, mul_eq_zero, sq_eq_zero_iff, motionVecNorm_eq_zero_iff hσ]
  norm_num

/-- Every zero `z x₀ = 0` of the residual map is a global minimizer of
`motionOptObjective σ z` on `Set.univ`. -/
theorem isMinOn_univ_motionOptObjective_of_eq_zero (σ : ℝ) {n m : ℕ}
    {z : (Fin n → Motion) → (Fin m → Motion)} {x₀ : Fin n → Motion} (hz : z x₀ = 0) :
    IsMinOn (motionOptObjective σ z) Set.univ x₀ := by
  intro x _
  have h0 : motionOptObjective σ z x₀ = 0 := by
    rw [motionOptObjective_def, hz, motionVecNorm_zero, sq, mul_zero, mul_zero]
  change motionOptObjective σ z x₀ ≤ motionOptObjective σ z x
  rw [h0]
  exact motionOptObjective_nonneg σ z x

/-- If `z` admits a zero `z x₁ = 0`, then every global minimizer of `motionOptObjective σ z` on
`Set.univ` attains objective value `0`. -/
theorem motionOptObjective_eq_zero_of_isMinOn_univ (σ : ℝ) {n m : ℕ}
    {z : (Fin n → Motion) → (Fin m → Motion)} (hsol : ∃ x₁ : Fin n → Motion, z x₁ = 0)
    {x : Fin n → Motion} (hx : IsMinOn (motionOptObjective σ z) Set.univ x) :
    motionOptObjective σ z x = 0 := by
  obtain ⟨x₁, hx₁⟩ := hsol
  have h0 : motionOptObjective σ z x₁ = 0 := by
    rw [motionOptObjective_def, hx₁, motionVecNorm_zero, sq, mul_zero, mul_zero]
  refine le_antisymm ?_ (motionOptObjective_nonneg σ z x)
  simpa [h0] using hx (Set.mem_univ x₁)

end GeneralMotionOptimization

/-! ### 2. Hand-eye calibration (`AX = XB`, `n = 1`) -/

section HandEyeCalibration

/-- Residual vector `i ↦ M(aᵢ * Û(x) * (Û(x) * bᵢ)⁻¹)` for the `AX = XB` hand-eye calibration
problem with experimental unit dual quaternion pairs `a, b : Fin m → unitary ℍ[ℝ[ε]]`. -/
@[nolint defsWithUnderscore]
noncomputable def handEyeResidual {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion)
    (i : Fin m) : Motion :=
  motionOp (a i * udqOp x * (udqOp x * b i)⁻¹)

/-- Definitional formula for `handEyeResidual`. -/
theorem handEyeResidual_def {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) (i : Fin m) :
    handEyeResidual a b x i = motionOp (a i * udqOp x * (udqOp x * b i)⁻¹) := by
  rfl

/-- Six-dimensional unconstrained motion optimization objective
`(1 / 2) * motionVecNorm σ (handEyeResidual a b x) ^ 2` for `AX = XB` hand-eye calibration. -/
@[nolint defsWithUnderscore]
noncomputable def handEyeObjective (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Motion) : ℝ :=
  (1 / 2 : ℝ) * motionVecNorm σ (handEyeResidual a b x) ^ 2

/-- Definitional formula for `handEyeObjective`. -/
theorem handEyeObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) :
    handEyeObjective σ a b x = (1 / 2 : ℝ) * motionVecNorm σ (handEyeResidual a b x) ^ 2 := by
  rfl

/-- Realization of `handEyeObjective` as the `n = 1` specialization of `motionOptObjective`. -/
theorem handEyeObjective_eq_motionOptObjective (σ : ℝ) {m : ℕ}
    (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) :
    handEyeObjective σ a b x =
      motionOptObjective σ (fun y : Fin 1 → Motion ↦ handEyeResidual a b (y 0)) (fun _ ↦ x) := by
  rfl

/-- `handEyeObjective` is everywhere nonnegative. -/
theorem handEyeObjective_nonneg (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) :
    0 ≤ handEyeObjective σ a b x := by
  rw [handEyeObjective_eq_motionOptObjective]
  exact motionOptObjective_nonneg σ (fun y : Fin 1 → Motion ↦ handEyeResidual a b (y 0))
    (fun _ ↦ x)

/-- For `0 < σ`, `handEyeObjective σ a b x` vanishes if and only if for every index `i`,
`a i * udqOp x` equals `udqOp x * b i` up to multiplication by `negOneUnitaryDual`. -/
theorem handEyeObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) :
    handEyeObjective σ a b x = 0 ↔
      ∀ i : Fin m,
        a i * udqOp x = udqOp x * b i ∨
          a i * udqOp x = negOneUnitaryDual * (udqOp x * b i) := by
  rw [handEyeObjective_eq_motionOptObjective, motionOptObjective_eq_zero_iff hσ, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, handEyeResidual_def, motionOp_eq_zero_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

/-- Any motion `x : Motion` whose unit dual quaternion `udqOp x` satisfies all hand-eye equations
`a i * udqOp x = udqOp x * b i` achieves objective value `0`. -/
theorem handEyeObjective_eq_zero_of_comm_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {x : Motion}
    (h : ∀ i : Fin m, a i * udqOp x = udqOp x * b i) :
    handEyeObjective σ a b x = 0 := by
  have hres : handEyeResidual a b x = 0 := by
    funext i
    rw [Pi.zero_apply, handEyeResidual_def, h i, mul_inv_cancel, motionOp_one]
  rw [handEyeObjective_def, hres, motionVecNorm_zero, sq, mul_zero, mul_zero]

/-- Any motion `x : Motion` satisfying `∀ i, a i * udqOp x = udqOp x * b i` is a global minimizer
of `handEyeObjective σ a b` on `Set.univ`. -/
theorem isMinOn_univ_handEyeObjective_of_comm_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {x : Motion}
    (h : ∀ i : Fin m, a i * udqOp x = udqOp x * b i) :
    IsMinOn (handEyeObjective σ a b) Set.univ x := by
  intro y _
  change handEyeObjective σ a b x ≤ handEyeObjective σ a b y
  rw [handEyeObjective_eq_zero_of_comm_eq σ h]
  exact handEyeObjective_nonneg σ a b y

/-- If `∀ i, a i * q = q * b i` admits a solution `q : unitary ℍ[ℝ[ε]]`, then every global
minimizer of `handEyeObjective σ a b` on `Set.univ` attains objective value `0`. -/
theorem handEyeObjective_eq_zero_of_isMinOn_univ (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]}
    (hsol : ∃ q : unitary ℍ[ℝ[ε]], ∀ i : Fin m, a i * q = q * b i)
    {x : Motion} (hx : IsMinOn (handEyeObjective σ a b) Set.univ x) :
    handEyeObjective σ a b x = 0 := by
  obtain ⟨q, hq⟩ := hsol
  obtain ⟨x₁, rfl⟩ := udqOp_surjective q
  have h0 : handEyeObjective σ a b x₁ = 0 := handEyeObjective_eq_zero_of_comm_eq σ hq
  refine le_antisymm ?_ (handEyeObjective_nonneg σ a b x)
  simpa [h0] using hx (Set.mem_univ x₁)

/-- For any non-exceptional unit dual quaternion `q : unitary ℍ[ℝ[ε]]` (`stdUnit q ≠ negOneUnitary`)
solving `∀ i, a i * q = q * b i`, its motion `motionOp q` is a global minimizer of
`handEyeObjective σ a b` on `Set.univ`. -/
theorem isMinOn_univ_handEyeObjective_motionOp (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {q : unitary ℍ[ℝ[ε]]}
    (hq : stdUnit q ≠ negOneUnitary) (h : ∀ i : Fin m, a i * q = q * b i) :
    IsMinOn (handEyeObjective σ a b) Set.univ (motionOp q) := by
  apply isMinOn_univ_handEyeObjective_of_comm_eq
  intro i
  rw [udqOp_motionOp hq]
  exact h i

/-- Existence of a global minimizer of `handEyeObjective σ a b` on `Set.univ` whenever any unit
dual quaternion `q : unitary ℍ[ℝ[ε]]` (without needing `stdUnit q ≠ negOneUnitary`) solves
`∀ i, a i * q = q * b i`, via global surjectivity `udqOp_surjective`. -/
theorem exists_isMinOn_univ_handEyeObjective_of_comm_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {q : unitary ℍ[ℝ[ε]]}
    (h : ∀ i : Fin m, a i * q = q * b i) :
    ∃ x : Motion, IsMinOn (handEyeObjective σ a b) Set.univ x := by
  obtain ⟨x, rfl⟩ := udqOp_surjective q
  exact ⟨x, isMinOn_univ_handEyeObjective_of_comm_eq σ h⟩

end HandEyeCalibration

/-! ### 3. Robot-world / hand-eye calibration (`AX = YB`, `n = 2`) -/

section RobotWorldCalibration

/-- Residual vector `i ↦ M(aᵢ * Û(x 0) * (Û(x 1) * bᵢ)⁻¹)` for the `AX = YB` robot-world and
hand-eye calibration problem with two-component motion vector `x : Fin 2 → Motion`. -/
@[nolint defsWithUnderscore]
noncomputable def robotWorldResidual {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Fin 2 → Motion) (i : Fin m) : Motion :=
  motionOp (a i * udqOp (x 0) * (udqOp (x 1) * b i)⁻¹)

/-- Definitional formula for `robotWorldResidual`. -/
theorem robotWorldResidual_def {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Fin 2 → Motion) (i : Fin m) :
    robotWorldResidual a b x i = motionOp (a i * udqOp (x 0) * (udqOp (x 1) * b i)⁻¹) := by
  rfl

/-- Twelve-dimensional unconstrained motion optimization objective
`motionOptObjective σ (robotWorldResidual a b) x` for `AX = YB` robot-world and hand-eye
calibration. -/
@[nolint defsWithUnderscore]
noncomputable def robotWorldObjective (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Fin 2 → Motion) : ℝ :=
  motionOptObjective σ (robotWorldResidual a b) x

/-- Definitional formula for `robotWorldObjective`. -/
theorem robotWorldObjective_def (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Fin 2 → Motion) :
    robotWorldObjective σ a b x = motionOptObjective σ (robotWorldResidual a b) x := by
  rfl

/-- `robotWorldObjective` is everywhere nonnegative. -/
theorem robotWorldObjective_nonneg (σ : ℝ) {m : ℕ} (a b : Fin m → unitary ℍ[ℝ[ε]])
    (x : Fin 2 → Motion) :
    0 ≤ robotWorldObjective σ a b x := by
  rw [robotWorldObjective_def]
  exact motionOptObjective_nonneg σ (robotWorldResidual a b) x

/-- For `0 < σ`, `robotWorldObjective σ a b x` vanishes if and only if for every `i`,
`a i * udqOp (x 0)` equals `udqOp (x 1) * b i` up to multiplication by `negOneUnitaryDual`. -/
theorem robotWorldObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {m : ℕ}
    (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Fin 2 → Motion) :
    robotWorldObjective σ a b x = 0 ↔
      ∀ i : Fin m,
        a i * udqOp (x 0) = udqOp (x 1) * b i ∨
          a i * udqOp (x 0) = negOneUnitaryDual * (udqOp (x 1) * b i) := by
  rw [robotWorldObjective_def, motionOptObjective_eq_zero_iff hσ, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, robotWorldResidual_def, motionOp_eq_zero_iff, mul_inv_eq_one,
    mul_inv_eq_iff_eq_mul]

/-- Any motion pair `x : Fin 2 → Motion` solving `∀ i, a i * udqOp (x 0) = udqOp (x 1) * b i`
achieves objective value `0`. -/
theorem robotWorldObjective_eq_zero_of_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {x : Fin 2 → Motion}
    (h : ∀ i : Fin m, a i * udqOp (x 0) = udqOp (x 1) * b i) :
    robotWorldObjective σ a b x = 0 := by
  have hres : robotWorldResidual a b x = 0 := by
    funext i
    rw [Pi.zero_apply, robotWorldResidual_def, h i, mul_inv_cancel, motionOp_one]
  rw [robotWorldObjective_def, motionOptObjective_def, hres, motionVecNorm_zero, sq, mul_zero,
    mul_zero]

/-- Any motion pair `x : Fin 2 → Motion` solving `∀ i, a i * udqOp (x 0) = udqOp (x 1) * b i` is a
global minimizer of `robotWorldObjective σ a b` on `Set.univ`. -/
theorem isMinOn_univ_robotWorldObjective_of_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {x : Fin 2 → Motion}
    (h : ∀ i : Fin m, a i * udqOp (x 0) = udqOp (x 1) * b i) :
    IsMinOn (robotWorldObjective σ a b) Set.univ x := by
  rw [show robotWorldObjective σ a b = motionOptObjective σ (robotWorldResidual a b) from
    funext (robotWorldObjective_def σ a b)]
  apply isMinOn_univ_motionOptObjective_of_eq_zero
  funext i
  rw [Pi.zero_apply, robotWorldResidual_def, h i, mul_inv_cancel, motionOp_one]

/-- If `∀ i, a i * p = q * b i` admits a solution `p, q : unitary ℍ[ℝ[ε]]`, then every global
minimizer of `robotWorldObjective σ a b` on `Set.univ` attains objective value `0`. -/
theorem robotWorldObjective_eq_zero_of_isMinOn_univ (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]}
    (hsol : ∃ p q : unitary ℍ[ℝ[ε]], ∀ i : Fin m, a i * p = q * b i)
    {x : Fin 2 → Motion} (hx : IsMinOn (robotWorldObjective σ a b) Set.univ x) :
    robotWorldObjective σ a b x = 0 := by
  obtain ⟨p, q, hpq⟩ := hsol
  obtain ⟨x₀, rfl⟩ := udqOp_surjective p
  obtain ⟨x₁, rfl⟩ := udqOp_surjective q
  have h0 : robotWorldObjective σ a b ![x₀, x₁] = 0 := by
    apply robotWorldObjective_eq_zero_of_eq
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using hpq
  refine le_antisymm ?_ (robotWorldObjective_nonneg σ a b x)
  simpa [h0] using hx (Set.mem_univ ![x₀, x₁])

/-- Existence of a global minimizer of `robotWorldObjective σ a b` on `Set.univ` whenever any unit
dual quaternions `p, q : unitary ℍ[ℝ[ε]]` solve `∀ i, a i * p = q * b i`, via
`udqOp_surjective`. -/
theorem exists_isMinOn_univ_robotWorldObjective_of_eq (σ : ℝ) {m : ℕ}
    {a b : Fin m → unitary ℍ[ℝ[ε]]} {p q : unitary ℍ[ℝ[ε]]}
    (h : ∀ i : Fin m, a i * p = q * b i) :
    ∃ x : Fin 2 → Motion, IsMinOn (robotWorldObjective σ a b) Set.univ x := by
  obtain ⟨x₀, rfl⟩ := udqOp_surjective p
  obtain ⟨x₁, rfl⟩ := udqOp_surjective q
  refine ⟨![x₀, x₁], isMinOn_univ_robotWorldObjective_of_eq σ ?_⟩
  simpa [Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Restricting `robotWorldObjective` to the diagonal `fun _ ↦ x` recovers
`handEyeObjective`. -/
theorem robotWorldObjective_const_eq_handEyeObjective (σ : ℝ) {m : ℕ}
    (a b : Fin m → unitary ℍ[ℝ[ε]]) (x : Motion) :
    robotWorldObjective σ a b (fun _ ↦ x) = handEyeObjective σ a b x := by
  rfl

end RobotWorldCalibration

/-! ### 4. Simultaneous localization and mapping (SLAM) on a directed graph -/

section PoseGraphSLAM

/-- Directed-arc pose residual `M((Û(xᵢ))⁻¹ * Û(xⱼ) * (qᵢⱼ)⁻¹)` for an arc `e : G.arcSet` of a
pose digraph `G : Digraph (Fin n)` with relative unit dual quaternion measurements `qRel`. -/
@[nolint defsWithUnderscore]
noncomputable def slamArcResidual {n : ℕ} {G : Digraph (Fin n)}
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) (e : G.arcSet) : Motion :=
  motionOp ((udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2) * (qRel e)⁻¹)

/-- Definitional formula for `slamArcResidual`. -/
theorem slamArcResidual_def {n : ℕ} {G : Digraph (Fin n)}
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) (e : G.arcSet) :
    slamArcResidual qRel x e =
      motionOp ((udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2) * (qRel e)⁻¹) := by
  rfl

/-- Coerced to `ℍ[ℝ[ε]]`, the relative-pose error unit dual quaternion inside `slamArcResidual`
equals `star (udqOp (x e.1.1) : ℍ[ℝ[ε]]) * (udqOp (x e.1.2) : ℍ[ℝ[ε]]) *
(((qRel e)⁻¹ : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]])`. -/
theorem slamArcResidual_coe_star {n : ℕ} {G : Digraph (Fin n)}
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) (e : G.arcSet) :
    (((udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2) * (qRel e)⁻¹ : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) =
      star (udqOp (x e.1.1) : ℍ[ℝ[ε]]) * (udqOp (x e.1.2) : ℍ[ℝ[ε]]) *
        (((qRel e)⁻¹ : unitary ℍ[ℝ[ε]]) : ℍ[ℝ[ε]]) := by
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, coe_inv_unitary_dualNumber]

/-- Pose reconstruction across all `n` vertices: if every vertex pose `p i : unitary ℍ[ℝ[ε]]` is
non-exceptional (`stdUnit (p i) ≠ negOneUnitary`), then the motion vector `fun i ↦ motionOp (p i)`
recovers `p` componentwise under `udqOp`. -/
theorem udqOp_motionOp_poses {n : ℕ} {p : Fin n → unitary ℍ[ℝ[ε]]}
    (hp : ∀ i : Fin n, stdUnit (p i) ≠ negOneUnitary) :
    ∀ i : Fin n, udqOp (motionOp (p i)) = p i :=
  fun i ↦ udqOp_motionOp (hp i)

/-- Unconstrained `6n`-dimensional SLAM motion optimization objective summing
`(1 / 2) * ∑ᶠ e : G.arcSet, motionNorm σ (slamArcResidual qRel x e) ^ 2` over all directed arcs
of `G : Digraph (Fin n)` without requiring decidability of `G.Adj`. -/
@[nolint defsWithUnderscore]
noncomputable def slamObjective (σ : ℝ) {n : ℕ} (G : Digraph (Fin n))
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) : ℝ :=
  (1 / 2 : ℝ) * ∑ᶠ e : G.arcSet, motionNorm σ (slamArcResidual qRel x e) ^ 2

/-- Definitional formula for `slamObjective`. -/
theorem slamObjective_def (σ : ℝ) {n : ℕ} (G : Digraph (Fin n))
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) :
    slamObjective σ G qRel x =
      (1 / 2 : ℝ) * ∑ᶠ e : G.arcSet, motionNorm σ (slamArcResidual qRel x e) ^ 2 := by
  rfl

/-- Finite-sum formula for `slamObjective` whenever `G.arcSet` carries a `Fintype` instance. -/
theorem slamObjective_eq_sum (σ : ℝ) {n : ℕ} (G : Digraph (Fin n)) [Fintype G.arcSet]
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) :
    slamObjective σ G qRel x =
      (1 / 2 : ℝ) * ∑ e : G.arcSet, motionNorm σ (slamArcResidual qRel x e) ^ 2 := by
  rw [slamObjective_def, finsum_eq_sum_of_fintype]

/-- Identification of `slamObjective` with `motionOptObjective` under any enumeration
`equiv : Fin m ≃ G.arcSet` of the directed arcs of `G`. -/
theorem slamObjective_eq_motionOptObjective (σ : ℝ) {n m : ℕ} (G : Digraph (Fin n))
    (equiv : Fin m ≃ G.arcSet) (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) :
    slamObjective σ G qRel x =
      motionOptObjective σ (fun y i ↦ slamArcResidual qRel y (equiv i)) x := by
  rw [slamObjective_def, motionOptObjective_def, sq_motionVecNorm_eq_sum,
    ← finsum_comp_equiv equiv, finsum_eq_sum_of_fintype]

/-- `slamObjective` is everywhere nonnegative. -/
theorem slamObjective_nonneg (σ : ℝ) {n : ℕ} (G : Digraph (Fin n))
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) :
    0 ≤ slamObjective σ G qRel x := by
  classical
  rw [slamObjective_eq_sum]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `0 < σ`, `slamObjective σ G qRel x` vanishes if and only if on every directed arc
`e : G.arcSet`, `(udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2)` equals `qRel e` up to multiplication by
`negOneUnitaryDual`. -/
theorem slamObjective_eq_zero_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (G : Digraph (Fin n))
    (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (x : Fin n → Motion) :
    slamObjective σ G qRel x = 0 ↔
      ∀ e : G.arcSet,
        (udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2) = qRel e ∨
          (udqOp (x e.1.1))⁻¹ * udqOp (x e.1.2) = negOneUnitaryDual * qRel e := by
  classical
  rw [slamObjective_eq_sum, mul_eq_zero]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · have he := (motionNorm_eq_zero_iff hσ _).mp (sq_eq_zero_iff.mp (h e (Finset.mem_univ e)))
    rwa [slamArcResidual_def, motionOp_eq_zero_iff, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
  · have he : slamArcResidual qRel x e = 0 := by
      rw [slamArcResidual_def, motionOp_eq_zero_iff, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact h e
    rw [he, motionNorm_zero, sq, mul_zero]

/-- Consistent non-exceptional ground-truth poses `p : Fin n → unitary ℍ[ℝ[ε]]` satisfying
`qRel e = (p e.1.1)⁻¹ * p e.1.2` yield zero SLAM objective at `fun i ↦ motionOp (p i)`. -/
theorem slamObjective_eq_zero_of_consistent_poses (σ : ℝ) {n : ℕ} {G : Digraph (Fin n)}
    {qRel : G.arcSet → unitary ℍ[ℝ[ε]]} {p : Fin n → unitary ℍ[ℝ[ε]]}
    (hp : ∀ i : Fin n, stdUnit (p i) ≠ negOneUnitary)
    (hRel : ∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2) :
    slamObjective σ G qRel (fun i ↦ motionOp (p i)) = 0 := by
  classical
  rw [slamObjective_eq_sum]
  have hsum : ∑ e : G.arcSet,
      motionNorm σ (slamArcResidual qRel (fun i ↦ motionOp (p i)) e) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hpose := udqOp_motionOp_poses hp
    rw [slamArcResidual_def, hpose e.1.1, hpose e.1.2, hRel e, mul_inv_cancel, motionOp_one,
      motionNorm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

/-- Consistent non-exceptional ground-truth poses `p : Fin n → unitary ℍ[ℝ[ε]]` induce a global
minimizer `fun i ↦ motionOp (p i)` of `slamObjective σ G qRel` on `Set.univ`. -/
theorem isMinOn_univ_slamObjective_of_consistent_poses (σ : ℝ) {n : ℕ} {G : Digraph (Fin n)}
    {qRel : G.arcSet → unitary ℍ[ℝ[ε]]} {p : Fin n → unitary ℍ[ℝ[ε]]}
    (hp : ∀ i : Fin n, stdUnit (p i) ≠ negOneUnitary)
    (hRel : ∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2) :
    IsMinOn (slamObjective σ G qRel) Set.univ (fun i ↦ motionOp (p i)) := by
  intro x _
  change slamObjective σ G qRel (fun i ↦ motionOp (p i)) ≤ slamObjective σ G qRel x
  rw [slamObjective_eq_zero_of_consistent_poses σ hp hRel]
  exact slamObjective_nonneg σ G qRel x

/-- If `G` and `qRel` admit consistent poses `p : Fin n → unitary ℍ[ℝ[ε]]` satisfying
`∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2`, then every global minimizer of
`slamObjective σ G qRel` on `Set.univ` attains objective value `0`. -/
theorem slamObjective_eq_zero_of_isMinOn_univ (σ : ℝ) {n : ℕ} {G : Digraph (Fin n)}
    {qRel : G.arcSet → unitary ℍ[ℝ[ε]]}
    (hsol : ∃ p : Fin n → unitary ℍ[ℝ[ε]], ∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2)
    {x : Fin n → Motion} (hx : IsMinOn (slamObjective σ G qRel) Set.univ x) :
    slamObjective σ G qRel x = 0 := by
  obtain ⟨p, hRel⟩ := hsol
  choose x₁ hx₁ using fun i ↦ udqOp_surjective (p i)
  have h0 : slamObjective σ G qRel x₁ = 0 := by
    classical
    rw [slamObjective_eq_sum]
    have hsum : ∑ e : G.arcSet, motionNorm σ (slamArcResidual qRel x₁ e) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [slamArcResidual_def, hx₁ e.1.1, hx₁ e.1.2, hRel e, mul_inv_cancel, motionOp_one,
        motionNorm_zero, sq, mul_zero]
    rw [hsum, mul_zero]
  refine le_antisymm ?_ (slamObjective_nonneg σ G qRel x)
  simpa [h0] using hx (Set.mem_univ x₁)

/-- Existence of a global minimizer of `slamObjective σ G qRel` on `Set.univ` whenever any
consistent poses `p : Fin n → unitary ℍ[ℝ[ε]]` satisfy `qRel e = (p e.1.1)⁻¹ * p e.1.2`, via
`udqOp_surjective`. -/
theorem exists_isMinOn_univ_slamObjective_of_consistent_poses (σ : ℝ) {n : ℕ}
    {G : Digraph (Fin n)} {qRel : G.arcSet → unitary ℍ[ℝ[ε]]}
    {p : Fin n → unitary ℍ[ℝ[ε]]}
    (hRel : ∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2) :
    ∃ x : Fin n → Motion, IsMinOn (slamObjective σ G qRel) Set.univ x := by
  choose x hx using fun i ↦ udqOp_surjective (p i)
  refine ⟨x, fun y _ ↦ ?_⟩
  change slamObjective σ G qRel x ≤ slamObjective σ G qRel y
  have h0 : slamObjective σ G qRel x = 0 := by
    classical
    rw [slamObjective_eq_sum]
    have hsum : ∑ e : G.arcSet, motionNorm σ (slamArcResidual qRel x e) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [slamArcResidual_def, hx e.1.1, hx e.1.2, hRel e, mul_inv_cancel, motionOp_one,
        motionNorm_zero, sq, mul_zero]
    rw [hsum, mul_zero]
  rw [h0]
  exact slamObjective_nonneg σ G qRel y

end PoseGraphSLAM

/-! ### 5. Concrete non-degenerate optimization witnesses -/

section OptimizationWitnesses

private lemma norm_sq_fin_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = |v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, sq_abs]
  ring

private lemma unit_basis_norm (a b c : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_fin_three]; simpa [sq_abs] using h
  nlinarith [norm_nonneg (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))]

private lemma stdUnit_udqOp_quarter_turn {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (t : EuclideanSpace ℝ (Fin 3)) :
    (stdUnit (udqOp ((Real.pi / 2) • e, t)) : ℍ[ℝ]) =
      Quaternion.mkVec (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4) • e) := by
  have hpi2 : (0 : ℝ) < Real.pi / 2 := by positivity
  have hr : (Real.pi / 2) • e ≠ 0 :=
    smul_ne_zero hpi2.ne' (by intro h0; rw [h0, norm_zero] at he; norm_num at he)
  have hnorm : ‖(Real.pi / 2) • e‖ = Real.pi / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hpi2.le, he, mul_one]
  have hu : ‖(Real.pi / 2) • e‖⁻¹ • ((Real.pi / 2) • e) = e := by
    rw [hnorm, smul_smul, inv_mul_cancel₀ hpi2.ne', one_smul]
  rw [stdUnit_udqOp, coe_uqOp, uqOpRaw_of_ne_zero hr, hu, hnorm,
    show (Real.pi / 2) / 2 = Real.pi / 4 by ring]

/-- Existential non-vacuity witness for `AX = XB` hand-eye calibration with `0 < σ`. -/
theorem exists_nondegenerate_handEye_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (a b : Fin 1 → unitary ℍ[ℝ[ε]]) (xStar : Motion),
      xStar.1 ≠ 0 ∧ xStar.2 ≠ 0 ∧
        handEyeObjective σ a b xStar = 0 ∧
        IsMinOn (handEyeObjective σ a b) Set.univ xStar ∧
        0 < handEyeObjective σ a b 0 := by
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let e₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  let xStar : Motion := screwMotionWitness
  let qStar : unitary ℍ[ℝ[ε]] := udqOp xStar
  let a : Fin 1 → unitary ℍ[ℝ[ε]] := fun _ ↦ udqOp ((Real.pi / 2) • e₁, 0)
  let b : Fin 1 → unitary ℍ[ℝ[ε]] := fun _ ↦ qStar⁻¹ * a 0 * qStar
  have he₁ : ‖e₁‖ = 1 := unit_basis_norm 1 0 0 (by norm_num)
  have he₃ : ‖e₃‖ = 1 := unit_basis_norm 0 0 1 (by norm_num)
  obtain ⟨hx1, hx2, _, _, _⟩ := screwMotionWitness_roundtrip
  have hcomm : ∀ i : Fin 1, a i * udqOp xStar = udqOp xStar * b i := by
    intro i; fin_cases i
    change a 0 * qStar = qStar * (qStar⁻¹ * a 0 * qStar)
    rw [← mul_assoc, mul_inv_cancel_left]
  refine ⟨a, b, xStar, hx1, hx2, handEyeObjective_eq_zero_of_comm_eq σ hcomm,
    isMinOn_univ_handEyeObjective_of_comm_eq σ hcomm, ?_⟩
  rcases eq_or_lt_of_le (handEyeObjective_nonneg σ a b 0) with h0 | hpos
  · exfalso
    have hzero := (handEyeObjective_eq_zero_iff hσ a b 0).mp h0.symm 0
    simp only [udqOp_zero, mul_one, one_mul] at hzero
    have hp1 : (stdUnit (a 0) : ℍ[ℝ]) =
        Quaternion.mkVec (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4) • e₁) :=
      stdUnit_udqOp_quarter_turn he₁ 0
    have hp2 : (stdUnit qStar : ℍ[ℝ]) =
        Quaternion.mkVec (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4) • e₃) := by
      dsimp only [qStar, xStar]
      rw [screwMotionWitness_def]
      exact stdUnit_udqOp_quarter_turn he₃ (WithLp.toLp 2 ![1, 2, 3])
    have hp1_re : (stdUnit (a 0) : ℍ[ℝ]).re = Real.cos (Real.pi / 4) := by
      rw [hp1, Quaternion.re_mkVec]
    have hp1_i : (stdUnit (a 0) : ℍ[ℝ]).imI = Real.sin (Real.pi / 4) := by
      rw [hp1, Quaternion.imI_mkVec]; simp [e₁]
    have hp1_j : (stdUnit (a 0) : ℍ[ℝ]).imJ = 0 := by
      rw [hp1, Quaternion.imJ_mkVec]; simp [e₁]
    have hp1_k : (stdUnit (a 0) : ℍ[ℝ]).imK = 0 := by
      rw [hp1, Quaternion.imK_mkVec]; simp [e₁]
    have hp2_re : (stdUnit qStar : ℍ[ℝ]).re = Real.cos (Real.pi / 4) := by
      rw [hp2, Quaternion.re_mkVec]
    have hp2_i : (stdUnit qStar : ℍ[ℝ]).imI = 0 := by
      rw [hp2, Quaternion.imI_mkVec]; simp [e₃]
    have hp2_j : (stdUnit qStar : ℍ[ℝ]).imJ = 0 := by
      rw [hp2, Quaternion.imJ_mkVec]; simp [e₃]
    have hp2_k : (stdUnit qStar : ℍ[ℝ]).imK = Real.sin (Real.pi / 4) := by
      rw [hp2, Quaternion.imK_mkVec]; simp [e₃]
    have hqb : qStar * b 0 = a 0 * qStar := by
      change qStar * (qStar⁻¹ * a 0 * qStar) = a 0 * qStar
      rw [← mul_assoc, mul_inv_cancel_left]
    have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
    have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    rcases hzero with h1 | hneg1
    · have hcomm_q : a 0 * qStar = qStar * a 0 := by rw [← hqb, ← h1]
      have hstd := congrArg (fun u : unitary ℍ[ℝ[ε]] ↦ (stdUnit u : ℍ[ℝ]).imJ) hcomm_q
      rw [stdUnit_mul, MulMemClass.coe_mul, stdUnit_mul, MulMemClass.coe_mul,
        Quaternion.imJ_mul, Quaternion.imJ_mul, hp1_re, hp1_i, hp1_j, hp1_k,
        hp2_re, hp2_i, hp2_j, hp2_k] at hstd
      nlinarith
    · have hcomm_neg : a 0 * qStar = negOneUnitaryDual * (qStar * a 0) := by
        have hb : b 0 = negOneUnitaryDual * a 0 := by
          have hmul := congrArg (negOneUnitaryDual * ·) hneg1
          have hnn : negOneUnitaryDual * negOneUnitaryDual = 1 := by
            apply Subtype.ext; simp [coe_negOneUnitaryDual]
          rw [← mul_assoc, hnn, one_mul] at hmul
          exact hmul.symm
        calc
          a 0 * qStar = qStar * b 0 := hqb.symm
          _ = qStar * (negOneUnitaryDual * a 0) := by rw [hb]
          _ = negOneUnitaryDual * (qStar * a 0) := by
                apply Subtype.ext; simp [coe_negOneUnitaryDual]
      have hstd := congrArg (fun u : unitary ℍ[ℝ[ε]] ↦ (stdUnit u : ℍ[ℝ]).imI) hcomm_neg
      rw [stdUnit_mul, MulMemClass.coe_mul, stdUnit_mul, MulMemClass.coe_mul,
        stdUnit_negOneUnitaryDual, coe_negOneUnitary, neg_one_mul, Quaternion.imI_neg,
        stdUnit_mul, MulMemClass.coe_mul,
        Quaternion.imI_mul, Quaternion.imI_mul, hp1_re, hp1_i, hp1_j, hp1_k,
        hp2_re, hp2_i, hp2_j, hp2_k] at hstd
      nlinarith
  · exact hpos

/-- Existential non-vacuity witness for `AX = YB` robot-world / hand-eye calibration with
`0 < σ`. -/
theorem exists_nondegenerate_robotWorld_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (a b : Fin 1 → unitary ℍ[ℝ[ε]]) (xStar : Fin 2 → Motion),
      (xStar 0).1 ≠ 0 ∧ (xStar 0).2 ≠ 0 ∧
        (xStar 1).1 ≠ 0 ∧ (xStar 1).2 ≠ 0 ∧
        xStar 0 ≠ xStar 1 ∧
        robotWorldObjective σ a b xStar = 0 ∧
        IsMinOn (robotWorldObjective σ a b) Set.univ xStar ∧
        0 < robotWorldObjective σ a b 0 := by
  let x₀ : Motion := screwMotionWitness
  let x₁ : Motion := ((Real.pi / 2) • WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 0, 0])
  let xStar : Fin 2 → Motion := ![x₀, x₁]
  let a : Fin 1 → unitary ℍ[ℝ[ε]] := fun _ ↦ 1
  let b : Fin 1 → unitary ℍ[ℝ[ε]] := fun _ ↦ (udqOp x₁)⁻¹ * udqOp x₀
  obtain ⟨hx₀1, hx₀2, hx₀mem, _, _⟩ := screwMotionWitness_roundtrip
  have he₁ : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    unit_basis_norm 1 0 0 (by norm_num)
  have he₃ : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 :=
    unit_basis_norm 0 0 1 (by norm_num)
  have hx₁1_norm : ‖x₁.1‖ = Real.pi / 2 := by
    change ‖(Real.pi / 2) • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₁, mul_one]
  have hx₁1 : x₁.1 ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hx₁1_norm; linarith [Real.pi_pos]
  have hx₁2 : x₁.2 ≠ 0 := by
    intro hz
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hz
    norm_num [x₁] at hc
  have hx₁mem : x₁.1 ∈ basicRotationSet := by
    rw [mem_basicRotationSet_iff_norm_lt, hx₁1_norm]; linarith [Real.pi_pos]
  have hne01 : x₀ ≠ x₁ := by
    intro heq
    have hc := congrArg (fun x : Motion ↦ x.2 1) heq
    dsimp only [x₀] at hc; rw [screwMotionWitness_def] at hc; norm_num [x₁] at hc
  have heq_rw : ∀ i : Fin 1, a i * udqOp (xStar 0) = udqOp (xStar 1) * b i := by
    intro i; fin_cases i
    simp only [xStar, Matrix.cons_val_zero, Matrix.cons_val_one, a, b, one_mul,
      mul_inv_cancel_left]
  refine ⟨a, b, xStar, hx₀1, hx₀2, hx₁1, hx₁2, hne01,
    robotWorldObjective_eq_zero_of_eq σ heq_rw,
    isMinOn_univ_robotWorldObjective_of_eq σ heq_rw, ?_⟩
  rcases eq_or_lt_of_le (robotWorldObjective_nonneg σ a b 0) with h0 | hpos
  · exfalso
    have hzero := (robotWorldObjective_eq_zero_iff hσ a b 0).mp h0.symm 0
    simp only [Pi.zero_apply, udqOp_zero, mul_one, one_mul, a, b] at hzero
    rcases hzero with h1 | hneg1
    · have hstd : stdUnit (udqOp x₀) = stdUnit (udqOp x₁) := by
        have h := congrArg stdUnit h1
        rw [stdUnit_one, stdUnit_mul, stdUnit_inv, eq_inv_mul_iff_mul_eq, mul_one] at h
        exact h.symm
      have hrot : x₀.1 = x₁.1 := by
        rw [← rotOp_uqOp hx₀mem, ← rotOp_uqOp hx₁mem, ← stdUnit_udqOp x₀, ← stdUnit_udqOp x₁, hstd]
      have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hrot
      dsimp only [x₀] at hc; rw [screwMotionWitness_def] at hc
      norm_num [x₁] at hc
      linarith [Real.pi_pos]
    · have hstd := congrArg (fun u : unitary ℍ[ℝ[ε]] ↦ (stdUnit u : ℍ[ℝ])) hneg1
      rw [stdUnit_one, OneMemClass.coe_one, stdUnit_mul, MulMemClass.coe_mul,
        stdUnit_negOneUnitaryDual, coe_negOneUnitary, stdUnit_mul, MulMemClass.coe_mul,
        stdUnit_inv, coe_inv_unitary] at hstd
      have hmul := congrArg ((stdUnit (udqOp x₁) : ℍ[ℝ]) * ·) hstd
      rw [mul_one, neg_one_mul, mul_neg, ← mul_assoc, Quaternion.self_mul_star,
        normSq_coe_unitary, Quaternion.coe_one, one_mul] at hmul
      have hre0 : ((stdUnit (udqOp x₀) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = Real.cos (Real.pi / 4) := by
        dsimp only [x₀]; rw [screwMotionWitness_def, stdUnit_udqOp_quarter_turn he₃,
          Quaternion.re_mkVec]
      have hre1 : ((stdUnit (udqOp x₁) : unitary ℍ[ℝ]) : ℍ[ℝ]).re = Real.cos (Real.pi / 4) := by
        dsimp only [x₁]; rw [stdUnit_udqOp_quarter_turn he₁, Quaternion.re_mkVec]
      have hre_eq := congrArg QuaternionAlgebra.re hmul
      rw [Quaternion.re_neg, hre0, hre1] at hre_eq
      have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
      linarith
  · exact hpos

/-- Oriented three-vertex pose digraph on `Fin 3` with directed arcs `(0, 1)`, `(0, 2)`, and
`(1, 2)`. -/
@[nolint defsWithUnderscore]
def slamWitnessDigraph : Digraph (Fin 3) where
  Adj i j := i < j

/-- Three-component ground-truth motion vector combining quarter-turn (`π / 2`) rotations around
the three coordinate axes with nonzero translations along those axes. -/
@[nolint defsWithUnderscore]
noncomputable def slamWitnessMotion : Fin 3 → Motion
  | 0 => ((Real.pi / 2) • WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![1, 0, 0])
  | 1 => ((Real.pi / 2) • WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 2, 0])
  | 2 => ((Real.pi / 2) • WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![0, 0, 3])

/-- Ground-truth unit dual quaternion poses `i ↦ udqOp (slamWitnessMotion i)` on `Fin 3`. -/
@[nolint defsWithUnderscore]
noncomputable def slamWitnessPoses (i : Fin 3) : unitary ℍ[ℝ[ε]] :=
  udqOp (slamWitnessMotion i)

/-- Exact relative unit dual quaternion edge measurements `(pᵢ)⁻¹ * pⱼ` across the directed arcs
of `slamWitnessDigraph`. -/
@[nolint defsWithUnderscore]
noncomputable def slamWitnessRel (e : slamWitnessDigraph.arcSet) : unitary ℍ[ℝ[ε]] :=
  (slamWitnessPoses e.1.1)⁻¹ * slamWitnessPoses e.1.2

private lemma slamWitnessMotion_fst_norm (i : Fin 3) :
    ‖(slamWitnessMotion i).1‖ = Real.pi / 2 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  fin_cases i
  · have he := unit_basis_norm 1 0 0 (by norm_num)
    change ‖(Real.pi / 2) • (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hpi2, he, mul_one]
  · have he := unit_basis_norm 0 1 0 (by norm_num)
    change ‖(Real.pi / 2) • (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hpi2, he, mul_one]
  · have he := unit_basis_norm 0 0 1 (by norm_num)
    change ‖(Real.pi / 2) • (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = Real.pi / 2
    rw [norm_smul, Real.norm_of_nonneg hpi2, he, mul_one]

private lemma slamWitnessMotion_mem_basicRotationSet (i : Fin 3) :
    (slamWitnessMotion i).1 ∈ basicRotationSet := by
  rw [mem_basicRotationSet_iff_norm_lt, slamWitnessMotion_fst_norm i]
  linarith [Real.pi_pos]

/-- Non-degeneracy and global-optimality verification for the three-vertex directed pose-graph SLAM
witness: for every `0 < σ`, `slamWitnessPoses` has pairwise distinct non-identity, non-exceptional
3D rotations and nonzero translations, `slamWitnessMotion` achieves the global minimum `0` of
`slamObjective σ slamWitnessDigraph slamWitnessRel` on `Set.univ`, and the idle motion vector `0`
has strictly positive SLAM objective. -/
theorem slamWitness_spec {σ : ℝ} (hσ : 0 < σ) :
    slamWitnessDigraph.IsOriented ∧
      Function.Injective (fun i ↦ stdUnit (slamWitnessPoses i)) ∧
      (∀ i : Fin 3, stdUnit (slamWitnessPoses i) ≠ 1) ∧
      (∀ i : Fin 3, stdUnit (slamWitnessPoses i) ≠ negOneUnitary) ∧
      (∀ i : Fin 3, transOp (slamWitnessPoses i) ≠ 0) ∧
      (∀ i : Fin 3, motionOp (slamWitnessPoses i) = slamWitnessMotion i) ∧
      slamObjective σ slamWitnessDigraph slamWitnessRel slamWitnessMotion = 0 ∧
      IsMinOn (slamObjective σ slamWitnessDigraph slamWitnessRel) Set.univ slamWitnessMotion ∧
      0 < slamObjective σ slamWitnessDigraph slamWitnessRel 0 := by
  have horient : slamWitnessDigraph.IsOriented := fun _ _ hij hji ↦ lt_asymm hij hji
  have hrot_recover : ∀ i : Fin 3, rotOp (stdUnit (slamWitnessPoses i)) = (slamWitnessMotion i).1 :=
    fun i ↦ by
      rw [slamWitnessPoses, stdUnit_udqOp, rotOp_uqOp (slamWitnessMotion_mem_basicRotationSet i)]
  have hinj : Function.Injective (fun i ↦ stdUnit (slamWitnessPoses i)) := by
    intro i j hij
    dsimp only at hij
    have hrot_eq : (slamWitnessMotion i).1 = (slamWitnessMotion j).1 := by
      rw [← hrot_recover i, ← hrot_recover j, hij]
    by_contra hne
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hrot_eq
    fin_cases i <;> fin_cases j <;>
      first | exact hne rfl | simp [slamWitnessMotion, Real.pi_ne_zero] at hi
  have hne_one : ∀ i : Fin 3, stdUnit (slamWitnessPoses i) ≠ 1 := by
    intro i h1
    have hn := slamWitnessMotion_fst_norm i
    rw [← hrot_recover i, h1, rotOp_one, norm_zero] at hn
    linarith [Real.pi_pos]
  have hne_negOne : ∀ i : Fin 3, stdUnit (slamWitnessPoses i) ≠ negOneUnitary := by
    intro i
    rw [slamWitnessPoses, stdUnit_udqOp]
    exact uqOp_ne_negOneUnitary_of_mem_basicRotationSet (slamWitnessMotion_mem_basicRotationSet i)
  have htrans_ne : ∀ i : Fin 3, transOp (slamWitnessPoses i) ≠ 0 := by
    intro i h0
    rw [slamWitnessPoses, transOp_udqOp] at h0
    fin_cases i
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0
      norm_num [slamWitnessMotion] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
      norm_num [slamWitnessMotion] at hc
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h0
      norm_num [slamWitnessMotion] at hc
  have hmotion_eq : ∀ i : Fin 3, motionOp (slamWitnessPoses i) = slamWitnessMotion i :=
    fun i ↦ motionOp_udqOp (slamWitnessMotion_mem_basicRotationSet i)
  have hfun_eq : (fun i ↦ motionOp (slamWitnessPoses i)) = slamWitnessMotion :=
    funext hmotion_eq
  have hobj_zero :
      slamObjective σ slamWitnessDigraph slamWitnessRel slamWitnessMotion = 0 := by
    rw [← hfun_eq]
    exact slamObjective_eq_zero_of_consistent_poses σ hne_negOne (fun _ ↦ rfl)
  have hmin :
      IsMinOn (slamObjective σ slamWitnessDigraph slamWitnessRel) Set.univ slamWitnessMotion := by
    rw [← hfun_eq]
    exact isMinOn_univ_slamObjective_of_consistent_poses σ hne_negOne (fun _ ↦ rfl)
  have hpos_idle : 0 < slamObjective σ slamWitnessDigraph slamWitnessRel 0 := by
    rcases eq_or_lt_of_le (slamObjective_nonneg σ slamWitnessDigraph slamWitnessRel 0) with
      hzero | hpos
    · exfalso
      have harc : ((0 : Fin 3), (1 : Fin 3)) ∈ slamWitnessDigraph.arcSet := by
        rw [Digraph.mem_arcSet_iff]
        change (0 : Fin 3) < 1
        decide
      have he :=
        (slamObjective_eq_zero_iff hσ slamWitnessDigraph slamWitnessRel 0).mp hzero.symm
          ⟨(0, 1), harc⟩
      simp only [Pi.zero_apply, udqOp_zero, inv_one, one_mul] at he
      rcases he with h1 | hneg1
      · have hstd := congrArg stdUnit h1.symm
        rw [slamWitnessRel, stdUnit_mul, stdUnit_inv, stdUnit_one, mul_eq_one_iff_inv_eq,
          inv_inv] at hstd
        exact Fin.zero_ne_one (hinj hstd)
      · have hcoe :
            (stdUnit (slamWitnessPoses 0) : ℍ[ℝ]) = -(stdUnit (slamWitnessPoses 1) : ℍ[ℝ]) := by
          have hstd := congrArg (fun u : unitary ℍ[ℝ[ε]] ↦ (stdUnit u : ℍ[ℝ])) hneg1
          rw [stdUnit_one, OneMemClass.coe_one, stdUnit_mul, MulMemClass.coe_mul,
            stdUnit_negOneUnitaryDual, coe_negOneUnitary, slamWitnessRel, stdUnit_mul,
            MulMemClass.coe_mul, stdUnit_inv, coe_inv_unitary] at hstd
          have hmul := congrArg ((stdUnit (slamWitnessPoses 0) : ℍ[ℝ]) * ·) hstd
          rwa [mul_one, neg_one_mul, mul_neg, ← mul_assoc, Quaternion.self_mul_star,
            normSq_coe_unitary, Quaternion.coe_one, one_mul] at hmul
        have hre0 : ((stdUnit (slamWitnessPoses 0) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
            Real.cos (Real.pi / 4) := by
          rw [slamWitnessPoses, slamWitnessMotion,
            stdUnit_udqOp_quarter_turn (unit_basis_norm 1 0 0 (by norm_num)),
            Quaternion.re_mkVec]
        have hre1 : ((stdUnit (slamWitnessPoses 1) : unitary ℍ[ℝ]) : ℍ[ℝ]).re =
            Real.cos (Real.pi / 4) := by
          rw [slamWitnessPoses, slamWitnessMotion,
            stdUnit_udqOp_quarter_turn (unit_basis_norm 0 1 0 (by norm_num)),
            Quaternion.re_mkVec]
        have hre_eq := congrArg QuaternionAlgebra.re hcoe
        rw [Quaternion.re_neg, hre0, hre1] at hre_eq
        have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
        linarith
    · exact hpos
  exact ⟨horient, hinj, hne_one, hne_negOne, htrans_ne, hmotion_eq, hobj_zero, hmin, hpos_idle⟩

/-- Existential non-vacuity witness for three-vertex pose-graph SLAM motion optimization with
`0 < σ`. -/
theorem exists_nondegenerate_slam_witness {σ : ℝ} (hσ : 0 < σ) :
    ∃ (G : Digraph (Fin 3)) (p : Fin 3 → unitary ℍ[ℝ[ε]])
      (qRel : G.arcSet → unitary ℍ[ℝ[ε]]) (xStar : Fin 3 → Motion),
      G.IsOriented ∧
        Function.Injective (fun i ↦ stdUnit (p i)) ∧
        (∀ i, stdUnit (p i) ≠ 1) ∧
        (∀ i, stdUnit (p i) ≠ negOneUnitary) ∧
        (∀ i, transOp (p i) ≠ 0) ∧
        (∀ e : G.arcSet, qRel e = (p e.1.1)⁻¹ * p e.1.2) ∧
        (∀ i, motionOp (p i) = xStar i) ∧
        slamObjective σ G qRel xStar = 0 ∧
        IsMinOn (slamObjective σ G qRel) Set.univ xStar ∧
        0 < slamObjective σ G qRel 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := slamWitness_spec hσ
  exact ⟨slamWitnessDigraph, slamWitnessPoses, slamWitnessRel, slamWitnessMotion,
    h1, h2, h3, h4, h5, fun _ ↦ rfl, h6, h7, h8, h9⟩

end OptimizationWitnesses

end Papers.arxiv_2212_11593
