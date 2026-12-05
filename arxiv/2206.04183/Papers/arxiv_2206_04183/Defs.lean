module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongmin Song, Xiaoran Zhang, Sascha
   Eisenträger, Ankit Ankit, "High-order implicit time integration scheme with controllable
   numerical dissipation based on mixed-order Padé expansions", arXiv:2206.04183,
   https://arxiv.org/abs/2206.04183, DOI: https://doi.org/10.1016/j.compstruc.2023.107071.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
public import PaperLib.NumericalAnalysis.Approximation.PadeStability
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core State-Space and Mixed-Order Padé Definitions

Foundational definitions inside `namespace Papers.arxiv_2206_04183` for the mixed-order Padé
time integration scheme applied to forced second-order structural dynamics systems
$\mathbf{M}\ddot{\mathbf{u}} + \mathbf{C}\dot{\mathbf{u}} + \mathbf{K}\mathbf{u} =
\mathbf{f}(t)$:

* **Dimensionless time and state-space transformation**: `dimensionlessTime`, `stateSpaceMatrix`,
  `undampedStateSpaceMatrix`, `stateSpaceForce`, `stateSpaceVector`, and
  `IsSecondOrderForcedODE`, together with block-determinant invertibility and vector action APIs.
* **Matrix mixed-order Padé operators**: `matrixMixedPadeNum` and `matrixMixedPadeDenom`, with
  explicit factorial series forms, convex combinations of diagonal and sub-diagonal Padé matrix
  polynomials, and commutation properties.
* **Coupled non-diagonal intended-domain witness**: mutually non-commuting symmetric positive
  definite `Fin 2` matrices `coupledMassTwo`, `coupledDampTwo`, and `coupledStiffTwo`, together
  with invertible state-space operator and positive/negative ODE solution benchmarks.

## Main declarations

* `dimensionlessTime`, `stateSpaceMatrix`, `undampedStateSpaceMatrix`, `stateSpaceForce`,
  `stateSpaceVector`, `IsSecondOrderForcedODE`.
* `det_stateSpaceMatrix`, `isUnit_stateSpaceMatrix`, `isUnit_stateSpaceMatrix_of_posDef`.
* `matrixMixedPadeNum`, `matrixMixedPadeDenom`, `matrixMixedPadeNum_eq_combo`,
  `matrixMixedPadeDenom_eq_combo`.
* `coupledMassTwo`, `coupledDampTwo`, `coupledStiffTwo`, `posDef_coupledMassTwo`,
  `posDef_coupledDampTwo`, `posDef_coupledStiffTwo`, `isUnit_stateSpaceMatrix_coupledTwo`,
  `exists_isSecondOrderForcedODE_coupledTwo`, `exists_not_isSecondOrderForcedODE_coupledTwo`.

## Source correspondence

`HighOrderTimeIntgNumDamping.tex` (`arXiv:2206.04183`):
* Section `\label{sec:Summary-time-stepping-schemes}` (`\label{eq: equation of motion}`, lines
  248–250): `IsSecondOrderForcedODE`.
* Section `\label{sec:Summary-time-stepping-schemes}` (`\label{eq:dimensionless time}`, lines
  270–272): `dimensionlessTime`.
* Section `\label{sec:Summary-time-stepping-schemes}` (`\label{eq:velocity in dimensionless
  time}`, lines 280–298): `stateSpaceVector`.
* Section `\label{sec:Summary-time-stepping-schemes}` (`\label{eq:matrix A}`, lines 305–310):
  `stateSpaceMatrix`.
* Section `\label{sec:Summary-time-stepping-schemes}` (`\label{eq:force vector}`, lines 312–317):
  `stateSpaceForce`.
* Section `\label{sec:Mixed-order-Pad=0000E9-expansion}` (`\label{eq:PQ_L/M}`, lines 378–417):
  `matrixMixedPadeNum`, `matrixMixedPadeDenom`,
  `matrixMixedPadeNum_eq_combo`, `matrixMixedPadeDenom_eq_combo`.
* Section `\label{subsec:Analysis-of-discrete-time}` (`\label{eq:Analysis-A}`, lines 601–606):
  `undampedStateSpaceMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Nat Matrix

namespace Papers.arxiv_2206_04183

/-! ### Dimensionless Time and Second-Order Structural Dynamics -/

section SecondOrderODE

/-- Dimensionless step time map $t(s) = t_0 + s \Delta t$ sending $s \in [0, 1]$ to the time
interval $[t_0, t_0 + \Delta t]$. -/
def dimensionlessTime (t0 dt s : ℝ) : ℝ := t0 + s * dt

theorem dimensionlessTime_def (t0 dt s : ℝ) : dimensionlessTime t0 dt s = t0 + s * dt := rfl

@[simp, grind =]
theorem dimensionlessTime_zero (t0 dt : ℝ) : dimensionlessTime t0 dt 0 = t0 := by
  simp [dimensionlessTime]

@[simp, grind =]
theorem dimensionlessTime_one (t0 dt : ℝ) : dimensionlessTime t0 dt 1 = t0 + dt := by
  simp [dimensionlessTime]

/-- Time derivative $\frac{d}{ds}(t_0 + s \Delta t) = \Delta t$ for `dimensionlessTime`. -/
theorem hasDerivAt_dimensionlessTime (t0 dt s : ℝ) :
    HasDerivAt (dimensionlessTime t0 dt) dt s := by
  have h : HasDerivAt (fun x : ℝ ↦ t0 + x * dt) dt s := by
    simpa only [one_mul, id_eq] using ((hasDerivAt_id s).mul_const dt).const_add t0
  exact h

/-- Classical second-order forced structural dynamics ODE solution predicate
$\mathbf{M} \ddot{\mathbf{u}}(t) + \mathbf{C} \dot{\mathbf{u}}(t) + \mathbf{K} \mathbf{u}(t) =
\mathbf{f}(t)$ on $\mathbb{R}$, pairing displacement `u` and velocity `v`. -/
def IsSecondOrderForcedODE {n : Type*} [Fintype n] (M C K : Matrix n n ℝ)
    (f : ℝ → n → ℝ) (u v : ℝ → n → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt u (v t) t ∧
    ∃ a : n → ℝ, HasDerivAt v a t ∧ M *ᵥ a + C *ᵥ v t + K *ᵥ u t = f t

theorem isSecondOrderForcedODE_def {n : Type*} [Fintype n] (M C K : Matrix n n ℝ)
    (f : ℝ → n → ℝ) (u v : ℝ → n → ℝ) :
    IsSecondOrderForcedODE M C K f u v =
      (∀ t : ℝ, HasDerivAt u (v t) t ∧
        ∃ a : n → ℝ, HasDerivAt v a t ∧ M *ᵥ a + C *ᵥ v t + K *ᵥ u t = f t) := rfl

@[simp, grind =]
theorem isSecondOrderForcedODE_iff {n : Type*} [Fintype n] (M C K : Matrix n n ℝ)
    (f : ℝ → n → ℝ) (u v : ℝ → n → ℝ) :
    IsSecondOrderForcedODE M C K f u v ↔
      ∀ t : ℝ, HasDerivAt u (v t) t ∧
        ∃ a : n → ℝ, HasDerivAt v a t ∧ M *ᵥ a + C *ᵥ v t + K *ᵥ u t = f t := Iff.rfl

/-- Every classical solution pair `(u, v)` of a second-order forced ODE has continuous
displacement trajectory `u`. -/
theorem IsSecondOrderForcedODE.continuous_disp {n : Type*} [Fintype n] {M C K : Matrix n n ℝ}
    {f u v : ℝ → n → ℝ} (h : IsSecondOrderForcedODE M C K f u v) : Continuous u :=
  Differentiable.continuous fun t ↦ (h t).1.differentiableAt

/-- Every classical solution pair `(u, v)` of a second-order forced ODE has continuous velocity
trajectory `v`. -/
theorem IsSecondOrderForcedODE.continuous_vel {n : Type*} [Fintype n] {M C K : Matrix n n ℝ}
    {f u v : ℝ → n → ℝ} (h : IsSecondOrderForcedODE M C K f u v) : Continuous v :=
  Differentiable.continuous fun t ↦ (h t).2.choose_spec.1.differentiableAt

/-- When the mass matrix `M` is invertible, any solution pair `(u, v)` satisfies
$\dot{\mathbf{v}}(t) = \mathbf{M}^{-1} (\mathbf{f}(t) - \mathbf{C}\mathbf{v}(t) -
\mathbf{K}\mathbf{u}(t))$. -/
theorem IsSecondOrderForcedODE.hasDerivAt_vel {n : Type*} [Fintype n] [DecidableEq n]
    {M C K : Matrix n n ℝ} (hM : IsUnit M) {f u v : ℝ → n → ℝ}
    (h : IsSecondOrderForcedODE M C K f u v) (t : ℝ) :
    HasDerivAt v (M⁻¹ *ᵥ (f t - C *ᵥ v t - K *ᵥ u t)) t := by
  obtain ⟨a, ha, heq⟩ := (h t).2
  have ha_eq : a = M⁻¹ *ᵥ (f t - C *ᵥ v t - K *ᵥ u t) := by
    have hMa : M *ᵥ a = f t - C *ᵥ v t - K *ᵥ u t := by
      rw [← heq]; abel
    have hinvm := congrArg (fun w ↦ M⁻¹ *ᵥ w) hMa
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM),
      Matrix.one_mulVec] at hinvm
  rwa [← ha_eq]

end SecondOrderODE

/-! ### State-Space Block Matrix, Force Vector, and State Vector -/

section StateSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- First-order state-space system matrix
$\mathbf{A} = \begin{bmatrix} -\Delta t\,\mathbf{M}^{-1}\mathbf{C} &
-\Delta t^2\,\mathbf{M}^{-1}\mathbf{K} \\ \mathbf{I} & \mathbf{0} \end{bmatrix}$
on `n ⊕ n`. -/
noncomputable def stateSpaceMatrix (M C K : Matrix n n ℝ) (dt : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks (-(dt • (M⁻¹ * C))) (-(dt ^ 2 • (M⁻¹ * K))) 1 0

theorem stateSpaceMatrix_def (M C K : Matrix n n ℝ) (dt : ℝ) :
    stateSpaceMatrix M C K dt =
      Matrix.fromBlocks (-(dt • (M⁻¹ * C))) (-(dt ^ 2 • (M⁻¹ * K))) 1 0 := rfl

@[simp, grind =]
theorem stateSpaceMatrix_apply_inl_inl (M C K : Matrix n n ℝ) (dt : ℝ) (i j : n) :
    stateSpaceMatrix M C K dt (Sum.inl i) (Sum.inl j) = -(dt • (M⁻¹ * C)) i j := rfl

@[simp, grind =]
theorem stateSpaceMatrix_apply_inl_inr (M C K : Matrix n n ℝ) (dt : ℝ) (i j : n) :
    stateSpaceMatrix M C K dt (Sum.inl i) (Sum.inr j) = -(dt ^ 2 • (M⁻¹ * K)) i j := rfl

@[simp, grind =]
theorem stateSpaceMatrix_apply_inr_inl (M C K : Matrix n n ℝ) (dt : ℝ) (i j : n) :
    stateSpaceMatrix M C K dt (Sum.inr i) (Sum.inl j) = (1 : Matrix n n ℝ) i j := rfl

@[simp, grind =]
theorem stateSpaceMatrix_apply_inr_inr (M C K : Matrix n n ℝ) (dt : ℝ) (i j : n) :
    stateSpaceMatrix M C K dt (Sum.inr i) (Sum.inr j) = 0 := rfl

/-- Action of `stateSpaceMatrix` on a block-partitioned state vector `Sum.elim v u`. -/
theorem stateSpaceMatrix_mulVec (M C K : Matrix n n ℝ) (dt : ℝ) (v u : n → ℝ) :
    stateSpaceMatrix M C K dt *ᵥ Sum.elim v u =
      Sum.elim (-(dt • (M⁻¹ *ᵥ (C *ᵥ v))) - (dt ^ 2) • (M⁻¹ *ᵥ (K *ᵥ u))) v := by
  rw [stateSpaceMatrix_def, Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]

/-- Undamped state-space matrix
$\mathbf{A}_0 = \begin{bmatrix} \mathbf{0} & -\Delta t^2\,\mathbf{M}^{-1}\mathbf{K} \\
\mathbf{I} & \mathbf{0} \end{bmatrix}$ on `n ⊕ n`. -/
noncomputable def undampedStateSpaceMatrix (M K : Matrix n n ℝ) (dt : ℝ) :
    Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  Matrix.fromBlocks 0 (-(dt ^ 2 • (M⁻¹ * K))) 1 0

theorem undampedStateSpaceMatrix_def (M K : Matrix n n ℝ) (dt : ℝ) :
    undampedStateSpaceMatrix M K dt = Matrix.fromBlocks 0 (-(dt ^ 2 • (M⁻¹ * K))) 1 0 := rfl

/-- `undampedStateSpaceMatrix M K dt` coincides with `stateSpaceMatrix M 0 K dt`. -/
@[simp, grind =]
theorem undampedStateSpaceMatrix_eq_stateSpaceMatrix_zero (M K : Matrix n n ℝ) (dt : ℝ) :
    undampedStateSpaceMatrix M K dt = stateSpaceMatrix M 0 K dt := by
  rw [undampedStateSpaceMatrix_def, stateSpaceMatrix_def, Matrix.mul_zero, smul_zero, neg_zero]

/-- Block determinant formula for `stateSpaceMatrix`:
$\det(\mathbf{A}) = \Delta t^{2 |n|} \det(\mathbf{M}^{-1}) \det(\mathbf{K})$. -/
theorem det_stateSpaceMatrix (M C K : Matrix n n ℝ) (dt : ℝ) :
    (stateSpaceMatrix M C K dt).det = dt ^ (2 * Fintype.card n) * M⁻¹.det * K.det := by
  rw [stateSpaceMatrix_def,
    Matrix.det_fromBlocks_of_commute_bottom (Commute.one_left (0 : Matrix n n ℝ)),
    Matrix.mul_zero, zero_sub, Matrix.neg_mul, Matrix.mul_one, neg_neg, Matrix.det_smul,
    Matrix.det_mul, ← pow_mul, mul_assoc]

/-- Invertibility of `stateSpaceMatrix M C K dt` whenever `M` and `K` are invertible and
`dt ≠ 0`. -/
theorem isUnit_stateSpaceMatrix {M C K : Matrix n n ℝ} (hM : IsUnit M) (hK : IsUnit K)
    {dt : ℝ} (hdt : dt ≠ 0) : IsUnit (stateSpaceMatrix M C K dt) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_stateSpaceMatrix, isUnit_iff_ne_zero]
  have hMdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hMinv : M⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero (isUnit_iff_ne_zero.mp hMdet)
  have hKdet : K.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det K).mp hK)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hdt) hMinv) hKdet

/-- Invertibility of `stateSpaceMatrix M C K dt` for positive definite mass and stiffness matrices
`M`, `K` and nonzero step size `dt ≠ 0`. -/
theorem isUnit_stateSpaceMatrix_of_posDef {M C K : Matrix n n ℝ} (hM : M.PosDef) (hK : K.PosDef)
    {dt : ℝ} (hdt : dt ≠ 0) : IsUnit (stateSpaceMatrix M C K dt) :=
  isUnit_stateSpaceMatrix hM.isUnit hK.isUnit hdt

/-- Non-homogeneous state-space forcing vector
$\mathbf{F} = \begin{Bmatrix} \Delta t^2\,\mathbf{M}^{-1}\mathbf{f} \\ \mathbf{0} \end{Bmatrix}$
on `n ⊕ n`. -/
noncomputable def stateSpaceForce (M : Matrix n n ℝ) (dt : ℝ) (f : n → ℝ) : n ⊕ n → ℝ :=
  Sum.elim ((dt ^ 2) • (M⁻¹ *ᵥ f)) 0

theorem stateSpaceForce_def (M : Matrix n n ℝ) (dt : ℝ) (f : n → ℝ) :
    stateSpaceForce M dt f = Sum.elim ((dt ^ 2) • (M⁻¹ *ᵥ f)) 0 := rfl

@[simp, grind =]
theorem stateSpaceForce_inl (M : Matrix n n ℝ) (dt : ℝ) (f : n → ℝ) (i : n) :
    stateSpaceForce M dt f (Sum.inl i) = (dt ^ 2) • (M⁻¹ *ᵥ f) i := rfl

@[simp, grind =]
theorem stateSpaceForce_inr (M : Matrix n n ℝ) (dt : ℝ) (f : n → ℝ) (i : n) :
    stateSpaceForce M dt f (Sum.inr i) = 0 := rfl

@[simp]
theorem stateSpaceForce_zero (M : Matrix n n ℝ) (dt : ℝ) : stateSpaceForce M dt 0 = 0 := by
  ext (i | i) <;> simp

/-- Additivity of `stateSpaceForce` in the external excitation vector `f`. -/
theorem stateSpaceForce_add (M : Matrix n n ℝ) (dt : ℝ) (f g : n → ℝ) :
    stateSpaceForce M dt (f + g) = stateSpaceForce M dt f + stateSpaceForce M dt g := by
  ext (i | i) <;> simp [Matrix.mulVec_add, mul_add]

/-- Real scalar homogeneity of `stateSpaceForce` in the external excitation vector `f`. -/
theorem stateSpaceForce_smul (M : Matrix n n ℝ) (dt c : ℝ) (f : n → ℝ) :
    stateSpaceForce M dt (c • f) = c • stateSpaceForce M dt f := by
  ext (i | i) <;> simp [Matrix.mulVec_smul, mul_left_comm]

/-- State-space vector $\mathbf{z} = \begin{Bmatrix} \Delta t\,\dot{\mathbf{u}} \\
\mathbf{u} \end{Bmatrix}$ on `n ⊕ n`. -/
def stateSpaceVector {m : Type*} (dt : ℝ) (uDot u : m → ℝ) : m ⊕ m → ℝ :=
  Sum.elim (dt • uDot) u

theorem stateSpaceVector_def {m : Type*} (dt : ℝ) (uDot u : m → ℝ) :
    stateSpaceVector dt uDot u = Sum.elim (dt • uDot) u := rfl

@[simp, grind =]
theorem stateSpaceVector_inl {m : Type*} (dt : ℝ) (uDot u : m → ℝ) (i : m) :
    stateSpaceVector dt uDot u (Sum.inl i) = dt * uDot i := rfl

@[simp, grind =]
theorem stateSpaceVector_inr {m : Type*} (dt : ℝ) (uDot u : m → ℝ) (i : m) :
    stateSpaceVector dt uDot u (Sum.inr i) = u i := rfl

@[simp]
theorem stateSpaceVector_zero {m : Type*} (dt : ℝ) :
    stateSpaceVector dt (0 : m → ℝ) 0 = 0 := by
  ext (i | i) <;> simp

/-- Componentwise additivity of `stateSpaceVector` in velocity and displacement pairs. -/
theorem stateSpaceVector_add {m : Type*} (dt : ℝ) (v₁ u₁ v₂ u₂ : m → ℝ) :
    stateSpaceVector dt (v₁ + v₂) (u₁ + u₂) =
      stateSpaceVector dt v₁ u₁ + stateSpaceVector dt v₂ u₂ := by
  ext (i | i) <;> simp [mul_add]

/-- Real scalar homogeneity of `stateSpaceVector` in velocity and displacement pairs. -/
theorem stateSpaceVector_smul {m : Type*} (dt c : ℝ) (v u : m → ℝ) :
    stateSpaceVector dt (c • v) (c • u) = c • stateSpaceVector dt v u := by
  ext (i | i) <;> simp [mul_left_comm]

end StateSpace

/-! ### Matrix Mixed-Order Padé Polynomials -/

section MatrixMixedPade

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Mixed-order Padé matrix numerator $\mathbf{P}(\mathbf{A}) = P_{L,M;\alpha}(\mathbf{A})$ on
`Matrix n n ℝ`. -/
noncomputable def matrixMixedPadeNum (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  aeval A (mixedPadeExpNum L M α)

/-- Mixed-order Padé matrix denominator $\mathbf{Q}(\mathbf{A}) = Q_{L,M;\alpha}(\mathbf{A})$
on `Matrix n n ℝ`. -/
noncomputable def matrixMixedPadeDenom (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  aeval A (mixedPadeExpDenom L M α)

theorem matrixMixedPadeNum_def (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeNum L M α A = aeval A (mixedPadeExpNum L M α) := rfl

theorem matrixMixedPadeDenom_def (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeDenom L M α A = aeval A (mixedPadeExpDenom L M α) := rfl

/-- Convex combination formula
$\mathbf{P}(\mathbf{A}) = \alpha \mathbf{P}_{M/M}(\mathbf{A}) + (1 - \alpha)
\mathbf{P}_{L/M}(\mathbf{A})$. -/
theorem matrixMixedPadeNum_eq_combo (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeNum L M α A =
      α • aeval A ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ)) +
        (1 - α) • aeval A ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeNum_def, mixedPadeExpNum_def, map_add, map_mul, map_mul, aeval_C, aeval_C,
    Algebra.smul_def, Algebra.smul_def]

/-- Convex combination formula
$\mathbf{Q}(\mathbf{A}) = \alpha \mathbf{Q}_{M/M}(\mathbf{A}) + (1 - \alpha)
\mathbf{Q}_{L/M}(\mathbf{A})$. -/
theorem matrixMixedPadeDenom_eq_combo (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeDenom L M α A =
      α • aeval A ((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ)) +
        (1 - α) • aeval A ((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_def, map_add, map_mul, map_mul, aeval_C, aeval_C,
    Algebra.smul_def, Algebra.smul_def]

/-- Explicit factorial matrix sum formula for $\mathbf{P}_{L/M}(\mathbf{A})$. -/
theorem scaledPadeExpNum_aeval_eq_sum (L M : ℕ) (A : Matrix n n ℝ) :
    aeval A ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ)) =
      ∑ i ∈ Finset.range (L + 1),
        (((M + L - i)! : ℝ) / ((i ! : ℝ) * ((L - i)! : ℝ))) • A ^ i := by
  have hlt : ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ)).natDegree < L + 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, natDegree_scaledPadeExpNum]
    omega
  rw [aeval_eq_sum_range' hlt]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiL : i ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, coeff_scaledPadeExpNum, ite_eq_left hiL]
  congr 1
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]

/-- Explicit factorial matrix sum formula for $\mathbf{Q}_{L/M}(\mathbf{A})$. -/
theorem scaledPadeExpDenom_aeval_eq_sum (L M : ℕ) (A : Matrix n n ℝ) :
    aeval A ((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)) =
      ((M ! : ℝ) / (L ! : ℝ)) • ∑ i ∈ Finset.range (M + 1),
        (((M + L - i)! : ℝ) / ((i ! : ℝ) * ((M - i)! : ℝ))) • (-A) ^ i := by
  have hlt : ((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)).natDegree < M + 1 := by
    rw [natDegree_map_eq_of_injective (algebraMap ℚ ℝ).injective, natDegree_scaledPadeExpDenom]
    omega
  rw [aeval_eq_sum_range' hlt, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_map, coeff_scaledPadeExpDenom, ite_eq_left hiM, ← neg_one_smul ℝ A, smul_pow,
    smul_smul, smul_smul]
  congr 1
  simp only [eq_ratCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_div,
    Rat.cast_natCast]
  ring

@[simp]
theorem matrixMixedPadeNum_one (L M : ℕ) (A : Matrix n n ℝ) :
    matrixMixedPadeNum L M 1 A = aeval A ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeNum_def, mixedPadeExpNum_one]

@[simp]
theorem matrixMixedPadeDenom_one (L M : ℕ) (A : Matrix n n ℝ) :
    matrixMixedPadeDenom L M 1 A = aeval A ((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_one]

@[simp]
theorem matrixMixedPadeNum_zero (L M : ℕ) (A : Matrix n n ℝ) :
    matrixMixedPadeNum L M 0 A = aeval A ((scaledPadeExpNum L M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeNum_def, mixedPadeExpNum_zero]

@[simp]
theorem matrixMixedPadeDenom_zero (L M : ℕ) (A : Matrix n n ℝ) :
    matrixMixedPadeDenom L M 0 A = aeval A ((scaledPadeExpDenom L M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_zero]

@[simp]
theorem matrixMixedPadeNum_diag (M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeNum M M α A = aeval A ((scaledPadeExpNum M M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeNum_def, mixedPadeExpNum_diag]

@[simp]
theorem matrixMixedPadeDenom_diag (M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    matrixMixedPadeDenom M M α A = aeval A ((scaledPadeExpDenom M M).map (algebraMap ℚ ℝ)) := by
  rw [matrixMixedPadeDenom_def, mixedPadeExpDenom_diag]

@[simp]
theorem matrixMixedPadeNum_apply_zero (L M : ℕ) (α : ℝ) :
    matrixMixedPadeNum L M α (0 : Matrix n n ℝ) =
      ((mixedPadeExpNum L M α).eval 0) • (1 : Matrix n n ℝ) := by
  rw [matrixMixedPadeNum_def, aeval_def, eval₂_at_zero, Algebra.algebraMap_eq_smul_one,
    ← coeff_zero_eq_eval_zero]

@[simp]
theorem matrixMixedPadeDenom_apply_zero (L M : ℕ) (α : ℝ) :
    matrixMixedPadeDenom L M α (0 : Matrix n n ℝ) =
      ((mixedPadeExpDenom L M α).eval 0) • (1 : Matrix n n ℝ) := by
  rw [matrixMixedPadeDenom_def, aeval_def, eval₂_at_zero, Algebra.algebraMap_eq_smul_one,
    ← coeff_zero_eq_eval_zero]

/-- Any two mixed-order Padé matrix polynomials evaluated at the same matrix `A` commute. -/
theorem commute_matrixMixedPadeNum_denom (L M : ℕ) (α : ℝ) (A : Matrix n n ℝ) :
    Commute (matrixMixedPadeNum L M α A) (matrixMixedPadeDenom L M α A) := by
  rw [matrixMixedPadeNum_def, matrixMixedPadeDenom_def]
  exact (Commute.all (mixedPadeExpNum L M α) (mixedPadeExpDenom L M α)).map (aeval A)

end MatrixMixedPade

/-! ### Coupled Non-Diagonal Structural Benchmarks on `Fin 2` -/

section CoupledWitnesses

/-- Coupled symmetric positive definite `2 × 2` mass matrix
$\begin{bmatrix} 2 & 1 \\ 1 & 3 \end{bmatrix}$. -/
def coupledMassTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 2 else 3) else 1

/-- Coupled symmetric positive definite `2 × 2` damping matrix
$\begin{bmatrix} 2 & 1 \\ 1 & 2 \end{bmatrix}$. -/
def coupledDampTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 else 1

/-- Coupled symmetric positive definite `2 × 2` stiffness matrix
$\begin{bmatrix} 5 & -1 \\ -1 & 2 \end{bmatrix}$. -/
def coupledStiffTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 0 then 5 else 2) else -1

private lemma posDef_fin2_symm {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : Mᵀ = M)
    (hquad : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (M *ᵥ x)) : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos hsym hquad

private lemma fin2_ne_zero_entry {x : Fin 2 → ℝ} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2])

/-- `coupledMassTwo` is strictly positive definite. -/
theorem posDef_coupledMassTwo : coupledMassTwo.PosDef := by
  refine posDef_fin2_symm (by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledMassTwo])
    fun x hx ↦ ?_
  have hval : star x ⬝ᵥ (coupledMassTwo *ᵥ x) =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 := by
    simp [coupledMassTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hval]
  rcases fin2_ne_zero_entry hx with _ | _ <;> positivity

/-- `coupledDampTwo` is strictly positive definite. -/
theorem posDef_coupledDampTwo : coupledDampTwo.PosDef := by
  refine posDef_fin2_symm (by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledDampTwo])
    fun x hx ↦ ?_
  have hval : star x ⬝ᵥ (coupledDampTwo *ᵥ x) =
      (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
    simp [coupledDampTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hval]
  rcases fin2_ne_zero_entry hx with _ | _ <;> positivity

/-- `coupledStiffTwo` is strictly positive definite. -/
theorem posDef_coupledStiffTwo : coupledStiffTwo.PosDef := by
  refine posDef_fin2_symm (by ext i j; fin_cases i <;> fin_cases j <;> simp [coupledStiffTwo])
    fun x hx ↦ ?_
  have hval : star x ⬝ᵥ (coupledStiffTwo *ᵥ x) =
      (x 0 - x 1) ^ 2 + 4 * x 0 ^ 2 + x 1 ^ 2 := by
    simp [coupledStiffTwo, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  rw [hval]
  rcases fin2_ne_zero_entry hx with _ | _ <;> positivity

/-- The coupled structural matrices `coupledMassTwo`, `coupledDampTwo`, and `coupledStiffTwo` do
not pairwise commute. -/
theorem not_commute_coupledMatricesTwo :
    ¬ Commute coupledMassTwo coupledDampTwo ∧
      ¬ Commute coupledMassTwo coupledStiffTwo ∧
      ¬ Commute coupledDampTwo coupledStiffTwo := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq
    simp [coupledMassTwo, coupledDampTwo, Matrix.mul_apply, Fin.sum_univ_two] at he
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq
    simp [coupledMassTwo, coupledStiffTwo, Matrix.mul_apply, Fin.sum_univ_two] at he
    norm_num at he
  · intro h
    have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h.eq
    simp [coupledDampTwo, coupledStiffTwo, Matrix.mul_apply, Fin.sum_univ_two] at he
    norm_num at he

/-- The state-space matrix of the coupled non-commuting 2-DOF system is invertible for every
nonzero step size `dt ≠ 0`. -/
theorem isUnit_stateSpaceMatrix_coupledTwo {dt : ℝ} (hdt : dt ≠ 0) :
    IsUnit (stateSpaceMatrix coupledMassTwo coupledDampTwo coupledStiffTwo dt) :=
  isUnit_stateSpaceMatrix_of_posDef posDef_coupledMassTwo posDef_coupledStiffTwo hdt

/-- Positive benchmark for `IsSecondOrderForcedODE` on the non-commuting SPD `Fin 2` system with
non-constant linear-in-time displacement trajectory. -/
theorem exists_isSecondOrderForcedODE_coupledTwo :
    ∃ (f u v : ℝ → Fin 2 → ℝ), u 1 ≠ u 0 ∧
      IsSecondOrderForcedODE coupledMassTwo coupledDampTwo coupledStiffTwo f u v := by
  let v₀ : Fin 2 → ℝ := fun _ ↦ 1
  let u : ℝ → Fin 2 → ℝ := fun t _ ↦ t
  let v : ℝ → Fin 2 → ℝ := fun _ ↦ v₀
  let f : ℝ → Fin 2 → ℝ := fun t ↦ coupledDampTwo *ᵥ v₀ + coupledStiffTwo *ᵥ u t
  refine ⟨f, u, v, fun h ↦ one_ne_zero (congr_fun h 0), fun t ↦ ?_⟩
  refine ⟨?_, 0, hasDerivAt_const t v₀, ?_⟩
  · rw [hasDerivAt_pi]
    intro _
    exact hasDerivAt_id' t
  · simp [f, v]

/-- Negative benchmark for `IsSecondOrderForcedODE` on the non-commuting SPD `Fin 2` system:
a continuous trajectory failing the forced equilibrium equation. -/
theorem exists_not_isSecondOrderForcedODE_coupledTwo :
    ∃ (f u v : ℝ → Fin 2 → ℝ), Continuous u ∧ Continuous v ∧
      ¬ IsSecondOrderForcedODE coupledMassTwo coupledDampTwo coupledStiffTwo f u v := by
  refine ⟨fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, continuous_const, continuous_const, fun h ↦ ?_⟩
  obtain ⟨_, a, ha, heq⟩ := h 0
  have ha0 : a = 0 := ha.unique (hasDerivAt_const (0 : ℝ) (0 : Fin 2 → ℝ))
  have h1 := congr_fun heq 0
  simp [ha0] at h1

end CoupledWitnesses

end Papers.arxiv_2206_04183
