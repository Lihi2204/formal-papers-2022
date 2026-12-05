module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Pradovera, "Adaptive approximation
   of nonlinear eigenproblems by minimal rational interpolation", arXiv:2209.13205,
   https://arxiv.org/abs/2209.13205, DOI: https://doi.org/10.1002/pamm.202200032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Keldysh

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Nonlinear Eigenproblems, Resolvents, and Repaired Keldysh Theory

This module formalizes Section 1 and Section 2.3 of Davide Pradovera, *Adaptive approximation of
nonlinear eigenproblems by minimal rational interpolation*
(`paper.tex`), built on `EuclideanSpace ℂ (Fin n)` (`L²` vector
norm), `Matrix (Fin n) (Fin n) ℂ`, and the local Keldysh principal-part theorem under standard
Lean axioms (`Matrix.exists_local_keldysh_principalPart`).

## Main declarations

- **Section 1 — Nonlinear eigenproblems and resolvents**:
  `NonlinearEigenproblem.IsEigenpair`, `NonlinearEigenproblem.IsEigenvalue`,
  `NonlinearEigenproblem.IsEigenpairIn`, `NonlinearEigenproblem.isEigenvalue_iff_det_eq_zero`,
  `NonlinearEigenproblem.IsEigenpair.smul`, `NonlinearEigenproblem.isEigenpair_iff_toEuclideanLin`,
  `NonlinearEigenproblem.resolventSol`, `NonlinearEigenproblem.mulVec_resolventSol`,
  `NonlinearEigenproblem.mulVec_eq_iff_eq_resolventSol`,
  `NonlinearEigenproblem.blockResolventSol`,
  `NonlinearEigenproblem.mul_eq_iff_eq_blockResolventSol`,
  `NonlinearEigenproblem.blockResolventSol_col`,
  `NonlinearEigenproblem.IsNonlinearEigenpair`, `NonlinearEigenproblem.IsNonlinearNonhomogSol`,
  `NonlinearEigenproblem.isNonlinearEigenpair_of_indep`,
  `NonlinearEigenproblem.isNonlinearNonhomogSol_of_indep`,
  `NonlinearEigenproblem.homogResidualNorm`,
  `NonlinearEigenproblem.homogResidualNorm_eq_zero_iff_of_ne_zero`.
- **Section 2.3 — Disproofs of literal Keldysh statement**:
  `NonlinearEigenproblem.jordanCounterexamplePencil`,
  `NonlinearEigenproblem.jordanCounterexampleRhs`,
  `NonlinearEigenproblem.analyticOnNhd_jordanCounterexamplePencil`,
  `NonlinearEigenproblem.isEigenvalue_jordanCounterexamplePencil_zero`,
  `NonlinearEigenproblem.isUnit_jordanCounterexamplePencil`,
  `NonlinearEigenproblem.not_keldysh_all_eigenvectors_jordanBlock_two`,
  `NonlinearEigenproblem.not_punctured_invertible_zero_pencil`.
- **Section 2.3 — Sharp repaired Keldysh theorems**:
  `NonlinearEigenproblem.keldysh_resolvent_isolated_eigenvalue`,
  `NonlinearEigenproblem.keldysh_resolvent_bounded_first_order`,
  `NonlinearEigenproblem.keldysh_resolvent_simple_det`.
- **Section 2.3 — Collinear eigenvector degeneracy (`sin(λ) w = 0`)**:
  `NonlinearEigenproblem.sinPencil`, `NonlinearEigenproblem.isEigenvalue_sinPencil_iff`,
  `NonlinearEigenproblem.infinite_eigenvalues_sinPencil`,
  `NonlinearEigenproblem.resolventSol_sinPencil`,
  `NonlinearEigenproblem.resolventSol_sinPencil_mem_span`,
  `NonlinearEigenproblem.sinPencil_two_satisfies_bounded_first_order`.

## Source correspondence

- `\label{sec:1}` and `\label{eq:ep}`: `NonlinearEigenproblem.IsEigenpair`,
  `NonlinearEigenproblem.IsEigenvalue`, `NonlinearEigenproblem.IsEigenpairIn`,
  `NonlinearEigenproblem.resolventSol`, `NonlinearEigenproblem.blockResolventSol`,
  `NonlinearEigenproblem.IsNonlinearEigenpair`, `NonlinearEigenproblem.IsNonlinearNonhomogSol`,
  `NonlinearEigenproblem.homogResidualNorm`.
- `\label{sec:22}`, and `\label{eq:keldysh}`:
  `NonlinearEigenproblem.not_keldysh_all_eigenvectors_jordanBlock_two`,
  `NonlinearEigenproblem.not_punctured_invertible_zero_pencil`,
  `NonlinearEigenproblem.keldysh_resolvent_simple_det`,
  `NonlinearEigenproblem.keldysh_resolvent_bounded_first_order`,
  `NonlinearEigenproblem.keldysh_resolvent_isolated_eigenvalue`,
  `NonlinearEigenproblem.sinPencil`, `NonlinearEigenproblem.isEigenvalue_sinPencil_iff`,
  `NonlinearEigenproblem.resolventSol_sinPencil_mem_span`.

## Formalization Notes

Literal `\label{th:keldysh}` omits punctured invertibility of $T(z)$
near $\lambda$ (refuted on $T \equiv 0$ by
`NonlinearEigenproblem.not_punctured_invertible_zero_pencil`) and asserts that every vector
$v_k$ ($1 \le k \le N$) in the principal part solves $T(\lambda) v_k = 0$ even when $N > 1$
(refuted on the entire $2 \times 2$ Jordan pencil $T(z) = z I_2 - J_2(0)$ with $v = e_2$ by
`NonlinearEigenproblem.not_keldysh_all_eigenvectors_jordanBlock_two`, where $T(z)^{-1} e_2 =
z^{-2} e_1 + z^{-1} e_2$ has first-order pole coefficient $e_2 \notin \ker T(0)$). Sharp repairs
are proved in `NonlinearEigenproblem.keldysh_resolvent_simple_det`,
`NonlinearEigenproblem.keldysh_resolvent_bounded_first_order`, and
`NonlinearEigenproblem.keldysh_resolvent_isolated_eigenvalue`.
-/

public noncomputable section

open Filter Metric Topology
open scoped Matrix

namespace Papers.arxiv_2209_13205

namespace NonlinearEigenproblem

/-! ### Nonlinear eigenproblems, resolvents, and eigenvector nonlinearities -/

section EigenproblemDefs

/-- An eigenpair $(\lambda, w) \in \mathbb{C} \times \mathbb{C}^n$ of a matrix-valued function
$T : \mathbb{C} \to M_n(\mathbb{C})$ consists of a nonzero vector $w \neq 0$ in
`EuclideanSpace ℂ (Fin n)` satisfying $T(\lambda) w = 0$. -/
def IsEigenpair {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) : Prop :=
  w ≠ 0 ∧ T lam *ᵥ w.ofLp = 0

/-- Definitional unfolding of `IsEigenpair`. -/
theorem isEigenpair_def {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) :
    IsEigenpair T lam w = (w ≠ 0 ∧ T lam *ᵥ w.ofLp = 0) := by
  rw [IsEigenpair.eq_def]

@[simp, grind =] theorem isEigenpair_iff {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    {w : EuclideanSpace ℂ (Fin n)} : IsEigenpair T lam w ↔ w ≠ 0 ∧ T lam *ᵥ w.ofLp = 0 := by
  rw [isEigenpair_def]

/-- The eigenvector component of an eigenpair is nonzero. -/
theorem IsEigenpair.ne_zero {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    {w : EuclideanSpace ℂ (Fin n)} (h : IsEigenpair T lam w) : w ≠ 0 :=
  (isEigenpair_iff.mp h).1

/-- The eigenvector component of an eigenpair lies in the kernel of $T(\lambda)$. -/
theorem IsEigenpair.mulVec_eq_zero {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    {w : EuclideanSpace ℂ (Fin n)} (h : IsEigenpair T lam w) : T lam *ᵥ w.ofLp = 0 :=
  (isEigenpair_iff.mp h).2

/-- Nonzero scalar multiples of an eigenvector remain eigenvectors for the same eigenvalue. -/
theorem IsEigenpair.smul {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam c : ℂ}
    {w : EuclideanSpace ℂ (Fin n)} (hc : c ≠ 0) (hw : IsEigenpair T lam w) :
    IsEigenpair T lam (c • w) :=
  isEigenpair_iff.mpr
    ⟨smul_ne_zero hc hw.ne_zero,
      by rw [WithLp.ofLp_smul, Matrix.mulVec_smul, hw.mulVec_eq_zero, smul_zero]⟩

/-- Characterization of `IsEigenpair` via the Euclidean linear operator
`Matrix.toEuclideanLin (T lam)`. -/
theorem isEigenpair_iff_toEuclideanLin {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    {w : EuclideanSpace ℂ (Fin n)} :
    IsEigenpair T lam w ↔ w ≠ 0 ∧ Matrix.toEuclideanLin (T lam) w = 0 := by
  rw [isEigenpair_iff]
  exact and_congr_right fun _ ↦ by rw [← (WithLp.ofLp_injective 2).eq_iff]; rfl

/-- A complex number $\lambda \in \mathbb{C}$ is an eigenvalue of $T : \mathbb{C} \to
M_n(\mathbb{C})$ if there exists a vector $w \in \mathbb{C}^n$ forming an eigenpair
$(\lambda, w)$. -/
def IsEigenvalue {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : Prop :=
  ∃ w, IsEigenpair T lam w

/-- Definitional unfolding of `IsEigenvalue`. -/
theorem isEigenvalue_def {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) :
    IsEigenvalue T lam = ∃ w, IsEigenpair T lam w := by
  rw [IsEigenvalue.eq_def]

theorem isEigenvalue_iff {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    IsEigenvalue T lam ↔ ∃ w, IsEigenpair T lam w := by
  rw [isEigenvalue_def]

/-- For every dimension $n \in \mathbb{N}$ (including $n = 0$), $\lambda$ is an eigenvalue of $T$
if and only if $\det T(\lambda) = 0$. -/
@[simp, grind =] theorem isEigenvalue_iff_det_eq_zero {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} :
    IsEigenvalue T lam ↔ (T lam).det = 0 := by
  rw [isEigenvalue_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  exact ⟨fun ⟨w, hw_ne, hw0⟩ ↦ ⟨w.ofLp, fun h ↦ hw_ne ((WithLp.ofLp_injective 2) h), hw0⟩,
    fun ⟨v, hv_ne, hv0⟩ ↦ ⟨WithLp.toLp 2 v, fun h ↦ hv_ne (congrArg WithLp.ofLp h), hv0⟩⟩

/-- An eigenpair $(\lambda, w)$ of $T$ restricted to a target region $Z \subseteq \mathbb{C}$. -/
def IsEigenpairIn {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (Z : Set ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) : Prop :=
  lam ∈ Z ∧ IsEigenpair T lam w

/-- Definitional unfolding of `IsEigenpairIn`. -/
theorem isEigenpairIn_def {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (Z : Set ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) :
    IsEigenpairIn T Z lam w = (lam ∈ Z ∧ IsEigenpair T lam w) := by
  rw [IsEigenpairIn.eq_def]

@[simp, grind =] theorem isEigenpairIn_iff {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {Z : Set ℂ}
    {lam : ℂ} {w : EuclideanSpace ℂ (Fin n)} :
    IsEigenpairIn T Z lam w ↔ lam ∈ Z ∧ IsEigenpair T lam w := by
  rw [isEigenpairIn_def]

/-- The vector-valued non-homogeneous resolvent map $u(z) = T(z)^{-1} v$ in
`EuclideanSpace ℂ (Fin n)` for a right-hand side vector $v \in \mathbb{C}^n$. -/
def resolventSol {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z : ℂ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 ((T z)⁻¹ *ᵥ v.ofLp)

/-- Definitional unfolding of `resolventSol`. -/
theorem resolventSol_def {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z : ℂ) :
    resolventSol T v z = WithLp.toLp 2 ((T z)⁻¹ *ᵥ v.ofLp) := by
  rw [resolventSol.eq_def]

@[simp, grind =] theorem ofLp_resolventSol {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (z : ℂ) :
    (resolventSol T v z).ofLp = (T z)⁻¹ *ᵥ v.ofLp := by
  rw [resolventSol_def]

@[simp] theorem resolventSol_zero {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    resolventSol T 0 z = 0 := by
  apply WithLp.ofLp_injective 2; simp [ofLp_resolventSol]

/-- When $T(z)$ is invertible, $u(z) = T(z)^{-1} v$ satisfies the non-homogeneous linear system
$T(z) u(z) = v$. -/
theorem mulVec_resolventSol {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (v : EuclideanSpace ℂ (Fin n)) {z : ℂ} (hz : IsUnit (T z)) :
    T z *ᵥ (resolventSol T v z).ofLp = v.ofLp := by
  rw [ofLp_resolventSol, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv (T z) ((Matrix.isUnit_iff_isUnit_det (T z)).mp hz), Matrix.one_mulVec]

/-- When $T(z)$ is invertible, $u = T(z)^{-1} v$ is the unique vector in
`EuclideanSpace ℂ (Fin n)` satisfying $T(z) u = v$. -/
theorem mulVec_eq_iff_eq_resolventSol {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {v : EuclideanSpace ℂ (Fin n)} {z : ℂ} (hz : IsUnit (T z))
    (u : EuclideanSpace ℂ (Fin n)) :
    T z *ᵥ u.ofLp = v.ofLp ↔ u = resolventSol T v z := by
  refine ⟨fun hu ↦ (WithLp.ofLp_injective 2) ?_, fun h ↦ h ▸ mulVec_resolventSol v hz⟩
  rw [ofLp_resolventSol, ← hu, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (T z) ((Matrix.isUnit_iff_isUnit_det (T z)).mp hz), Matrix.one_mulVec]

/-- Determinant-nonvanishing form of unique non-homogeneous solvability $T(z) u = v \iff
u = T(z)^{-1} v$. -/
theorem mulVec_eq_iff_eq_resolventSol_of_det_ne_zero {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {v : EuclideanSpace ℂ (Fin n)} {z : ℂ}
    (hdet : (T z).det ≠ 0) (u : EuclideanSpace ℂ (Fin n)) :
    T z *ᵥ u.ofLp = v.ofLp ↔ u = resolventSol T v z :=
  mulVec_eq_iff_eq_resolventSol
    ((Matrix.isUnit_iff_isUnit_det (T z)).mpr (isUnit_iff_ne_zero.mpr hdet)) u

/-- Matrix-valued block resolvent $U(z) = T(z)^{-1} V \in M_{n \times m}(\mathbb{C})$ for a
multiple right-hand side matrix $V \in M_{n \times m}(\mathbb{C})$. -/
def blockResolventSol {n m : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin m) ℂ) (z : ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  (T z)⁻¹ * V

/-- Definitional unfolding of `blockResolventSol`. -/
theorem blockResolventSol_def {n m : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin m) ℂ) (z : ℂ) : blockResolventSol T V z = (T z)⁻¹ * V := by
  rw [blockResolventSol.eq_def]

@[simp, grind =] theorem blockResolventSol_apply {n m : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin m) ℂ) (z : ℂ) (i : Fin n) (j : Fin m) :
    blockResolventSol T V z i j = ((T z)⁻¹ * V) i j := by
  rw [blockResolventSol_def]

/-- When $T(z)$ is invertible, $U = T(z)^{-1} V$ is the unique $n \times m$ matrix solving
$T(z) U = V$. -/
theorem mul_eq_iff_eq_blockResolventSol {n m : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {V U : Matrix (Fin n) (Fin m) ℂ} {z : ℂ} (hz : IsUnit (T z)) :
    T z * U = V ↔ U = blockResolventSol T V z := by
  have hdet : IsUnit (T z).det := (Matrix.isUnit_iff_isUnit_det (T z)).mp hz
  refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h, blockResolventSol_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv (T z) hdet,
      Matrix.one_mul]⟩
  rw [blockResolventSol_def, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul (T z) hdet,
    Matrix.one_mul]

/-- Each column $j$ of the matrix resolvent $U(z) = T(z)^{-1} V$ coincides with the vector
resolvent `resolventSol` applied to column $j$ of $V$. -/
theorem blockResolventSol_col {n m : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (V : Matrix (Fin n) (Fin m) ℂ) (z : ℂ) (j : Fin m) :
    (fun i ↦ blockResolventSol T V z i j) =
      (resolventSol T (WithLp.toLp 2 fun i ↦ V i j) z).ofLp := by
  ext i
  rw [blockResolventSol_apply, ofLp_resolventSol, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    WithLp.ofLp_toLp]

/-- An eigenpair $(\lambda, w)$ of a problem $T(\lambda, w) w = 0$ with eigenvector
nonlinearities, where $T : \mathbb{C} \times \mathbb{C}^n \to M_n(\mathbb{C})$. -/
def IsNonlinearEigenpair {n : ℕ}
    (T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (w : EuclideanSpace ℂ (Fin n)) : Prop :=
  w ≠ 0 ∧ T (lam, w) *ᵥ w.ofLp = 0

/-- Definitional unfolding of `IsNonlinearEigenpair`. -/
theorem isNonlinearEigenpair_def {n : ℕ}
    (T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ)
    (lam : ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    IsNonlinearEigenpair T lam w = (w ≠ 0 ∧ T (lam, w) *ᵥ w.ofLp = 0) := by
  rw [IsNonlinearEigenpair.eq_def]

@[simp, grind =] theorem isNonlinearEigenpair_iff {n : ℕ}
    {T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} {w : EuclideanSpace ℂ (Fin n)} :
    IsNonlinearEigenpair T lam w ↔ w ≠ 0 ∧ T (lam, w) *ᵥ w.ofLp = 0 := by
  rw [isNonlinearEigenpair_def]

/-- Pointwise solution relation $T(z, u(z)) u(z) = v$ for the non-homogeneous eigenvector-nonlinear
problem at $z \in \mathbb{C}$. -/
def IsNonlinearNonhomogSol {n : ℕ}
    (T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (u : ℂ → EuclideanSpace ℂ (Fin n)) (z : ℂ) : Prop :=
  T (z, u z) *ᵥ (u z).ofLp = v.ofLp

/-- Definitional unfolding of `IsNonlinearNonhomogSol`. -/
theorem isNonlinearNonhomogSol_def {n : ℕ}
    (T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (u : ℂ → EuclideanSpace ℂ (Fin n)) (z : ℂ) :
    IsNonlinearNonhomogSol T v u z = (T (z, u z) *ᵥ (u z).ofLp = v.ofLp) := by
  rw [IsNonlinearNonhomogSol.eq_def]

@[simp, grind =] theorem isNonlinearNonhomogSol_iff {n : ℕ}
    {T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ}
    {v : EuclideanSpace ℂ (Fin n)} {u : ℂ → EuclideanSpace ℂ (Fin n)} {z : ℂ} :
    IsNonlinearNonhomogSol T v u z ↔ T (z, u z) *ᵥ (u z).ofLp = v.ofLp := by
  rw [isNonlinearNonhomogSol_def]

/-- When $T(z, w) = T_0(z)$ is independent of the eigenvector argument, `IsNonlinearEigenpair`
reduces identically to `IsEigenpair`. -/
theorem isNonlinearEigenpair_of_indep {n : ℕ}
    {T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ}
    {T₀ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hT : ∀ z w, T (z, w) = T₀ z)
    (lam : ℂ) (w : EuclideanSpace ℂ (Fin n)) :
    IsNonlinearEigenpair T lam w ↔ IsEigenpair T₀ lam w := by simp [hT]

/-- When $T(z, w) = T_0(z)$ is independent of the eigenvector argument and $T_0(z)$ is invertible,
`IsNonlinearNonhomogSol` reduces uniquely to $u(z) = T_0(z)^{-1} v$. -/
theorem isNonlinearNonhomogSol_of_indep {n : ℕ}
    {T : ℂ × EuclideanSpace ℂ (Fin n) → Matrix (Fin n) (Fin n) ℂ}
    {T₀ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hT : ∀ z w, T (z, w) = T₀ z)
    {v : EuclideanSpace ℂ (Fin n)} {u : ℂ → EuclideanSpace ℂ (Fin n)} {z : ℂ}
    (hz : IsUnit (T₀ z)) :
    IsNonlinearNonhomogSol T v u z ↔ u z = resolventSol T₀ v z := by
  rw [isNonlinearNonhomogSol_iff, hT, mulVec_eq_iff_eq_resolventSol hz]

/-- Euclidean residual norm $\|T(\lambda) w\|_2$ of the homogeneous nonlinear eigenproblem. -/
def homogResidualNorm {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (T lam *ᵥ w.ofLp)‖

/-- Definitional unfolding of `homogResidualNorm`. -/
theorem homogResidualNorm_def {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) :
    homogResidualNorm T lam w = ‖WithLp.toLp 2 (T lam *ᵥ w.ofLp)‖ := by
  rw [homogResidualNorm.eq_def]

@[simp, grind =] theorem homogResidualNorm_zero_right {n : ℕ}
    (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) : homogResidualNorm T lam 0 = 0 := by
  simp [homogResidualNorm_def]

theorem homogResidualNorm_nonneg {n : ℕ} (T : ℂ → Matrix (Fin n) (Fin n) ℂ) (lam : ℂ)
    (w : EuclideanSpace ℂ (Fin n)) : 0 ≤ homogResidualNorm T lam w := norm_nonneg _

/-- For a nonzero vector $w \neq 0$, the homogeneous residual norm $\|T(\lambda) w\|_2$ vanishes if
and only if $(\lambda, w)$ is an exact eigenpair of $T$. -/
theorem homogResidualNorm_eq_zero_iff_of_ne_zero {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ} {w : EuclideanSpace ℂ (Fin n)} (hw : w ≠ 0) :
    homogResidualNorm T lam w = 0 ↔ IsEigenpair T lam w := by
  rw [homogResidualNorm_def, norm_eq_zero, ← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, isEigenpair_iff]
  exact ⟨fun h ↦ ⟨hw, h⟩, fun h ↦ h.2⟩

end EigenproblemDefs

/-! ### Disproofs of the literal Keldysh statement -/

section KeldyshCounterexamples

/-- The entire $2 \times 2$ Jordan pencil $T(z) = z I_2 - J_2(0)$, used to refute the claim that
every principal-part coefficient vector of $T(z)^{-1} v$ lies in $\ker T(\lambda)$. -/
def jordanCounterexamplePencil (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  z • 1 - Matrix.jordanBlock 0 2

/-- Definitional unfolding of `jordanCounterexamplePencil`. -/
theorem jordanCounterexamplePencil_def (z : ℂ) :
    jordanCounterexamplePencil z = z • 1 - Matrix.jordanBlock 0 2 := by
  rw [jordanCounterexamplePencil.eq_def]

@[simp, grind =] theorem jordanCounterexamplePencil_apply (z : ℂ) (i j : Fin 2) :
    jordanCounterexamplePencil z i j =
      z * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j - Matrix.jordanBlock 0 2 i j := by
  rw [jordanCounterexamplePencil_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

/-- The standard basis vector $e_2 = (0, 1)^\top \in \mathbb{C}^2$ serving as right-hand side for
the Jordan-block counterexample. -/
def jordanCounterexampleRhs : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1

/-- Definitional unfolding of `jordanCounterexampleRhs`. -/
theorem jordanCounterexampleRhs_def : jordanCounterexampleRhs = EuclideanSpace.single 1 1 := by
  rw [jordanCounterexampleRhs.eq_def]

@[simp, grind =] theorem ofLp_jordanCounterexampleRhs :
    jordanCounterexampleRhs.ofLp = Pi.single 1 1 := by
  rw [jordanCounterexampleRhs_def]; rfl

/-- Every matrix entry of `jordanCounterexamplePencil` is analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_jordanCounterexamplePencil (i j : Fin 2) :
    AnalyticOnNhd ℂ (fun z ↦ jordanCounterexamplePencil z i j) Set.univ := fun _ _ ↦ by
  simp_rw [jordanCounterexamplePencil_apply]
  exact (analyticAt_id.fun_mul analyticAt_const).sub analyticAt_const

/-- The standard basis vector $e_1 = (1, 0)^\top$ forms an eigenpair of
`jordanCounterexamplePencil` at $\lambda = 0$. -/
theorem isEigenpair_jordanCounterexamplePencil_zero :
    IsEigenpair jordanCounterexamplePencil 0 (EuclideanSpace.single 0 1) := by
  rw [isEigenpair_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [EuclideanSpace.single] at h0
  · ext i; fin_cases i <;>
    simp [jordanCounterexamplePencil_apply, Matrix.jordanBlock_apply, Matrix.mulVec,
      dotProduct, EuclideanSpace.single]

/-- Zero is an eigenvalue of `jordanCounterexamplePencil`. -/
theorem isEigenvalue_jordanCounterexamplePencil_zero :
    IsEigenvalue jordanCounterexamplePencil 0 :=
  ⟨EuclideanSpace.single 0 1, isEigenpair_jordanCounterexamplePencil_zero⟩

/-- For every nonzero $z \neq 0$, `jordanCounterexamplePencil z` is an invertible $2 \times 2$
matrix. -/
theorem isUnit_jordanCounterexamplePencil {z : ℂ} (hz : z ≠ 0) :
    IsUnit (jordanCounterexamplePencil z) := by
  rw [jordanCounterexamplePencil_def]
  exact IsUnit.of_mul_eq_one _ (Matrix.sub_jordanBlock_mul_jordanBlockResolvent hz 2)

/-- Every eigenvector $w$ of `jordanCounterexamplePencil` at $\lambda = 0$ has vanishing second
coordinate $w_1 = 0$. -/
theorem eq_zero_snd_of_isEigenpair_jordanCounterexamplePencil
    {w : EuclideanSpace ℂ (Fin 2)} (hw : IsEigenpair jordanCounterexamplePencil 0 w) :
    w.ofLp 1 = 0 := by
  have h0 := congrFun hw.2 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
  simpa [jordanCounterexamplePencil_apply, Matrix.jordanBlock_apply] using h0

/-- **Disproof of the literal all-eigenvectors Keldysh claim.** Although
`jordanCounterexamplePencil` is entire, $\lambda = 0$ is an eigenvalue, and $T(z)$ is invertible on
all of $\mathbb{C} \setminus \{0\}$, there is no neighborhood $Z$ of $0$, analytic remainder
$s : Z \to \mathbb{C}^2$, and finite expansion
$T(z)^{-1} e_2 = s(z) + \sum_{k=1}^N (z - 0)^{-k} \alpha_k v_k$ on $Z \setminus \{0\}$ in which
every vector $v_k$ is an eigenvector of $T(0)$. -/
theorem not_keldysh_all_eigenvectors_jordanBlock_two :
    ¬ ∃ (N : ℕ), 0 < N ∧
      ∃ (vVec : Fin N → EuclideanSpace ℂ (Fin 2)) (α : Fin N → ℂ)
        (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin 2)),
        IsOpen Z ∧ (0 : ℂ) ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (∀ k, IsEigenpair jordanCounterexamplePencil 0 (vVec k)) ∧
        ∀ z ∈ Z \ {0},
          resolventSol jordanCounterexamplePencil jordanCounterexampleRhs z =
            s z + ∑ k : Fin N, ((z - 0) ^ (k.1 + 1))⁻¹ • (α k • vVec k) := by
  rintro ⟨N, -, vVec, α, Z, s, hZ_open, h0Z, hs_ana, hv_eig, hexp⟩
  have hres_snd (z : ℂ) (hz : z ≠ 0) :
      (resolventSol jordanCounterexamplePencil jordanCounterexampleRhs z).ofLp 1 = z⁻¹ := by
    rw [ofLp_resolventSol, jordanCounterexamplePencil_def, Matrix.inv_sub_jordanBlock hz 2]
    simp [Matrix.jordanBlockResolvent_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hmul_one : ∀ z ∈ Z \ {(0 : ℂ)}, z * (s z).ofLp 1 = 1 := by
    intro z ⟨hzZ, hz0⟩
    have hz_ne : z ≠ 0 := Set.mem_singleton_iff.not.mp hz0
    have h1 := congrFun (congrArg WithLp.ofLp (hexp z ⟨hzZ, hz0⟩)) 1
    rw [hres_snd z hz_ne, WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply] at h1
    have hsum0 : (∑ k : Fin N, (((z - 0) ^ (k.1 + 1))⁻¹ • (α k • vVec k)).ofLp 1) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        simp [eq_zero_snd_of_isEigenpair_jordanCounterexamplePencil (hv_eig k)]
    rw [hsum0, add_zero] at h1
    rw [← h1, mul_inv_cancel₀ hz_ne]
  have hproj_cont : ContinuousAt (fun z : ℂ ↦ (s z).ofLp 1) 0 :=
    ((EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt).comp (hs_ana 0 h0Z).continuousAt
  have htend0 : Tendsto (fun z : ℂ ↦ z * (s z).ofLp 1) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq, zero_mul] using
      ((continuousAt_id (x := (0 : ℂ))).fun_mul hproj_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hev1 : (fun z : ℂ ↦ z * (s z).ofLp 1) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [nhdsWithin_le_nhds (hZ_open.mem_nhds h0Z), self_mem_nhdsWithin] with z hzZ hz0
    exact hmul_one z ⟨hzZ, hz0⟩
  exact zero_ne_one (tendsto_nhds_unique htend0 (tendsto_const_nhds.congr' hev1.symm))

/-- **Singular-pencil non-invertibility witness.** The identically zero $1 \times 1$ matrix
function $T \equiv 0$ is entire on $\mathbb{C}$ and admits $\lambda = 0$ as an eigenvalue, yet
$T(z)$ is non-invertible at every $z \in \mathbb{C}$, showing that punctured invertibility cannot
be omitted. -/
theorem not_punctured_invertible_zero_pencil :
    let T : ℂ → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 0
    (∀ i j, AnalyticOnNhd ℂ (fun z ↦ T z i j) Set.univ) ∧
    IsEigenvalue T 0 ∧ ∀ z : ℂ, ¬ IsUnit (T z) :=
  ⟨fun _ _ _ _ ↦ analyticAt_const, isEigenvalue_iff_det_eq_zero.mpr (by simp),
    fun _ ↦ not_isUnit_zero⟩

end KeldyshCounterexamples

/-! ### Sharp repaired Keldysh resolvent expansions -/

section RepairedKeldysh

private theorem analyticAt_matrix_det {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) :
    AnalyticAt ℂ (fun z ↦ (T z).det) lam := by
  simp_rw [Matrix.det_apply]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  simpa only [Units.smul_def, zsmul_eq_mul] using
    (analyticAt_const (v := ((Equiv.Perm.sign σ : ℤ) : ℂ))).fun_mul
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hT (σ i) i)

private theorem analyticAt_matrix_adjugate {n : ℕ} {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (a b : Fin n) :
    AnalyticAt ℂ (fun z ↦ (T z).adjugate a b) lam := by
  simp_rw [Matrix.adjugate_apply]
  refine analyticAt_matrix_det (T := fun z ↦ Matrix.updateRow (T z) b (Pi.single a 1)) fun i j ↦ ?_
  by_cases hi : i = b
  · subst hi; simpa only [Matrix.updateRow_self] using analyticAt_const
  · simpa only [Matrix.updateRow_ne hi] using hT i j

private theorem exists_open_analyticOnNhd_toLp {n : ℕ} {g : ℂ → Fin n → ℂ} {lam : ℂ}
    (hg : ∀ i : Fin n, AnalyticAt ℂ (fun z ↦ g z i) lam) :
    ∃ Z₁ : Set ℂ, IsOpen Z₁ ∧ lam ∈ Z₁ ∧
      AnalyticOnNhd ℂ (fun z ↦ WithLp.toLp 2 (g z)) Z₁ := by
  have hsum_eq : (fun z ↦ WithLp.toLp 2 (g z) : ℂ → EuclideanSpace ℂ (Fin n)) =
      fun z ↦ ∑ i : Fin n, g z i • EuclideanSpace.single i (1 : ℂ) := by
    ext z a; simp [WithLp.ofLp_sum, EuclideanSpace.single, Pi.single_apply]
  have hana : AnalyticAt ℂ (fun z ↦ WithLp.toLp 2 (g z) : ℂ → EuclideanSpace ℂ (Fin n)) lam := by
    rw [hsum_eq]
    exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ (hg i).smul analyticAt_const
  obtain ⟨Z₁, hZ₁_sub, hZ₁_open, hlamZ₁⟩ := _root_.mem_nhds_iff.mp hana.eventually_analyticAt
  exact ⟨Z₁, hZ₁_open, hlamZ₁, fun z hz ↦ hZ₁_sub hz⟩

private theorem tendsto_pow_mul_principal_sum {N : ℕ} {lam : ℂ}
    {f₀ : ℂ → ℂ} {fCoeff : Fin N → ℂ → ℂ} (k₀ : Fin N)
    (hf₀ : ContinuousAt f₀ lam) (hfCoeff : ∀ k, ContinuousAt (fCoeff k) lam)
    (hhigh : ∀ j : Fin N, k₀.1 < j.1 → ∀ z, fCoeff j z = 0) :
    Tendsto
      (fun z : ℂ ↦ (z - lam) ^ (k₀.1 + 1) *
        (f₀ z + ∑ k : Fin N, ((z - lam) ^ (k.1 + 1))⁻¹ * fCoeff k z))
      (𝓝[≠] lam) (𝓝 (fCoeff k₀ lam)) := by
  have hsub0 : Tendsto (fun z : ℂ ↦ z - lam) (𝓝[≠] lam) (𝓝 0) := by
    simpa [Pi.sub_def, sub_self] using
      ((continuousAt_id (x := lam)).sub (continuousAt_const (y := lam))).tendsto.mono_left
        nhdsWithin_le_nhds
  have hpow0 (d : ℕ) (hd : 1 ≤ d) :
      Tendsto (fun z : ℂ ↦ (z - lam) ^ d) (𝓝[≠] lam) (𝓝 0) := by
    simpa only [zero_pow (by omega : d ≠ 0)] using hsub0.pow d
  let term (k : Fin N) (z : ℂ) : ℂ :=
    if k = k₀ then fCoeff k₀ z
    else if k.1 < k₀.1 then (z - lam) ^ (k₀.1 - k.1) * fCoeff k z
    else 0
  have hev : (fun z : ℂ ↦ (z - lam) ^ (k₀.1 + 1) *
        (f₀ z + ∑ k : Fin N, ((z - lam) ^ (k.1 + 1))⁻¹ * fCoeff k z)) =ᶠ[𝓝[≠] lam]
      fun z ↦ (z - lam) ^ (k₀.1 + 1) * f₀ z + ∑ k : Fin N, term k z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ lam)
    have hne : z - lam ≠ 0 := sub_ne_zero.mpr hz
    rw [mul_add, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [term]; split_ifs with hk hlt
    · subst hk; rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]
    · rw [show k₀.1 + 1 = (k₀.1 - k.1) + (k.1 + 1) by omega, pow_add, mul_assoc,
        ← mul_assoc ((z - lam) ^ (k.1 + 1)), mul_inv_cancel₀ (pow_ne_zero _ hne), one_mul]
    · have hgt : k₀.1 < k.1 := lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h ↦ hk (Fin.ext h.symm))
      rw [hhigh k hgt z, mul_zero, mul_zero]
  have ht0 : Tendsto (fun z : ℂ ↦ (z - lam) ^ (k₀.1 + 1) * f₀ z) (𝓝[≠] lam) (𝓝 0) := by
    simpa only [zero_mul] using
      (hpow0 (k₀.1 + 1) (by omega)).mul (hf₀.tendsto.mono_left nhdsWithin_le_nhds)
  have htsum : Tendsto (fun z : ℂ ↦ ∑ k : Fin N, term k z) (𝓝[≠] lam) (𝓝 (fCoeff k₀ lam)) := by
    rw [show fCoeff k₀ lam = ∑ k : Fin N, (if k = k₀ then fCoeff k₀ lam else 0) by simp]
    refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
    by_cases hk : k = k₀
    · subst hk; simpa only [term, ↓reduceIte] using (hfCoeff k).tendsto.mono_left nhdsWithin_le_nhds
    · simp only [term, hk, ↓reduceIte]; split_ifs with hlt
      · simpa only [zero_mul] using
          (hpow0 (k₀.1 - k.1) (by omega)).mul ((hfCoeff k).tendsto.mono_left nhdsWithin_le_nhds)
      · exact tendsto_const_nhds
  simpa only [zero_add] using (ht0.add htsum).congr' hev.symm

/-- **Repaired Keldysh resolvent expansion for an isolated eigenvalue.** Let
$T : \mathbb{C} \to M_n(\mathbb{C})$ be entrywise analytic at an eigenvalue $\lambda \in \mathbb{C}$
such that $\det T(z)$ does not vanish identically on punctured neighborhoods of $\lambda$. Then for
every right-hand side $v \in \mathbb{C}^n$, there exist $N > 0$, principal-part vectors
$c_0, \dots, c_{N-1} \in \mathbb{C}^n$, an open neighborhood $Z$ of $\lambda$, and an analytic
function $s : Z \to \mathbb{C}^n$ such that $T(z)$ is invertible on $Z \setminus \{\lambda\}$,
$$T(z)^{-1} v = s(z) + \sum_{k=0}^{N-1} (z - \lambda)^{-(k+1)} c_k \quad
  \forall z \in Z \setminus \{\lambda\},$$
and every highest-order nonzero principal-part coefficient vector $c_k$ is a genuine eigenvector
solving $T(\lambda) c_k = 0$. -/
theorem keldysh_resolvent_isolated_eigenvalue {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam)
    (heig : IsEigenvalue T lam) (hdet : ∃ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0)
    (v : EuclideanSpace ℂ (Fin n)) :
    ∃ (N : ℕ), 0 < N ∧
      ∃ (c : Fin N → EuclideanSpace ℂ (Fin n))
        (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin n)),
        IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (∀ z ∈ Z \ {lam}, IsUnit (T z)) ∧
        (∀ z ∈ Z \ {lam},
          resolventSol T v z = s z + ∑ k : Fin N, ((z - lam) ^ (k.1 + 1))⁻¹ • c k) ∧
        ∀ k : Fin N, c k ≠ 0 → (∀ j : Fin N, k.1 < j.1 → c j = 0) →
          IsEigenpair T lam (c k) := by
  classical
  have hdet_an : AnalyticAt ℂ (fun z ↦ (T z).det) lam := analyticAt_matrix_det hT
  have hdet_ev : ∀ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0 :=
    hdet_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
      hdet ((hzero.filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ not_not.mpr h)
  have hdet0 : (T lam).det = 0 := isEigenvalue_iff_det_eq_zero.mp heig
  have hpp := Matrix.exists_local_keldysh_principalPart hT hdet
  dsimp only at hpp
  generalize hm_def : (analyticOrderAt (fun z ↦ (T z).det) lam).toNat = m at hpp
  obtain ⟨r, sb, e, U, W, H, _, hsb_sum, _, _, _, _, hH_ana, hinv_ev⟩ := hpp
  have hm_pos : 0 < m := by
    rw [← hm_def]
    cases hord : analyticOrderAt (fun z ↦ (T z).det) lam with
    | top =>
      obtain ⟨z, hz1, hz2⟩ :=
        (hdet_ev.and ((analyticOrderAt_eq_top.mp hord).filter_mono nhdsWithin_le_nhds)).exists
      exact (hz1 hz2).elim
    | coe d =>
      have hd_ne : d ≠ 0 := fun hd0 ↦ by
        rw [hd0, Nat.cast_zero] at hord
        exact (hdet_an.analyticOrderAt_eq_zero.mp hord) hdet0
      rw [ENat.toNat_natCast]; omega
  let JCoeff (k : Fin m) : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j ↦
      if (e.symm i).1 = (e.symm j).1 ∧ (e.symm i).2.1 ≤ (e.symm j).2.1 ∧
          (e.symm j).2.1 - (e.symm i).2.1 = k.1 then 1 else 0
  have hJRes_eq (z : ℂ) :
      Matrix.jordanMatrixResolvent (fun _ ↦ lam) sb e z =
        ∑ k : Fin m, ((z - lam) ^ (k.1 + 1))⁻¹ • JCoeff k := by
    ext i j; rw [Matrix.jordanMatrixResolvent_apply, Matrix.sum_apply]
    simp only [JCoeff, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    split_ifs with hblk
    · rw [Matrix.jordanBlockResolvent_apply]; simp only [Fin.val_cast]
      split_ifs with hle
      · have hd_lt : (e.symm j).2.1 - (e.symm i).2.1 < m := by
          have hj_lt : (e.symm j).2.1 < sb (e.symm j).1 := (e.symm j).2.2
          have hsb_le : sb (e.symm j).1 ≤ m :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)).trans hsb_sum.le
          omega
        let k₀ : Fin m := ⟨(e.symm j).2.1 - (e.symm i).2.1, hd_lt⟩
        rw [Finset.sum_eq_single k₀]
        · simp [k₀, hblk, hle]
        · intro k _ hk_ne
          simp [show (e.symm j).2.1 - (e.symm i).2.1 ≠ k.1 from fun h ↦ hk_ne (Fin.ext h.symm)]
        · exact fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim
      · exact (Finset.sum_eq_zero fun k _ ↦ by simp [hle]).symm
    · exact (Finset.sum_eq_zero fun k _ ↦ by simp [hblk]).symm
  let c (k : Fin m) : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 ((U * JCoeff k * Wᴴ) *ᵥ v.ofLp)
  have hg_ana (i : Fin n) : AnalyticAt ℂ (fun z ↦ (H z *ᵥ v.ofLp) i) lam := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (hH_ana i j).fun_mul analyticAt_const
  obtain ⟨Z₁, hZ₁_open, hlamZ₁, hs_ana₁⟩ := exists_open_analyticOnNhd_toLp hg_ana
  let s : ℂ → EuclideanSpace ℂ (Fin n) := fun z ↦ WithLp.toLp 2 (H z *ᵥ v.ofLp)
  obtain ⟨ε, hε_pos, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hdet_ev.and hinv_ev))
  let Z : Set ℂ := Z₁ ∩ ball lam ε
  have hZ_open : IsOpen Z := hZ₁_open.inter isOpen_ball
  have hlamZ : lam ∈ Z := ⟨hlamZ₁, mem_ball_self hε_pos⟩
  have hs_ana : AnalyticOnNhd ℂ s Z := hs_ana₁.mono Set.inter_subset_left
  have hZ_unit : ∀ z ∈ Z \ {lam}, IsUnit (T z) := fun z ⟨⟨_, hzB⟩, hz_ne⟩ ↦
    (Matrix.isUnit_iff_isUnit_det (T z)).mpr (isUnit_iff_ne_zero.mpr
      (hball (mem_ball.mp hzB) (Set.mem_singleton_iff.not.mp hz_ne)).1)
  have hexp : ∀ z ∈ Z \ {lam},
      resolventSol T v z = s z + ∑ k : Fin m, ((z - lam) ^ (k.1 + 1))⁻¹ • c k := by
    intro z ⟨⟨_, hzB⟩, hz_ne⟩
    have hzl : z ≠ lam := Set.mem_singleton_iff.not.mp hz_ne
    have hinv := (hball (mem_ball.mp hzB) hzl).2
    have hnot_rng : z ∉ Set.range (fun _ : Fin r ↦ lam) := fun ⟨_, hb⟩ ↦ hzl hb.symm
    rw [Matrix.inv_sub_jordanMatrix (fun _ ↦ lam) sb e hnot_rng, hJRes_eq z] at hinv
    apply WithLp.ofLp_injective 2
    rw [ofLp_resolventSol, hinv, Matrix.add_mulVec, add_comm, WithLp.ofLp_add, WithLp.ofLp_toLp,
      WithLp.ofLp_sum]
    congr 1; rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, WithLp.ofLp_smul, WithLp.ofLp_toLp]
  refine ⟨m, hm_pos, c, Z, s, hZ_open, hlamZ, hs_ana, hZ_unit, hexp, ?_⟩
  intro k₀ hk₀_ne hhigh
  rw [isEigenpair_iff]; refine ⟨hk₀_ne, ?_⟩; ext a
  have hf₀_cont : ContinuousAt (fun z : ℂ ↦ (T z *ᵥ (s z).ofLp) a) lam := by
    simp_rw [Matrix.mulVec, dotProduct]
    refine tendsto_finsetSum Finset.univ fun j _ ↦ (hT a j).continuousAt.mul ?_
    exact ((EuclideanSpace.proj j).continuous.continuousAt).comp (hs_ana lam hlamZ).continuousAt
  have hfCoeff_cont (k : Fin m) :
      ContinuousAt (fun z : ℂ ↦ (T z *ᵥ (c k).ofLp) a) lam := by
    simp_rw [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun j _ ↦ (hT a j).continuousAt.mul continuousAt_const
  have hlim_rhs := tendsto_pow_mul_principal_sum k₀ hf₀_cont hfCoeff_cont
    (fun j hj z ↦ by simp [hhigh j hj])
  have hlim_lhs : Tendsto (fun z : ℂ ↦ (z - lam) ^ (k₀.1 + 1) * v.ofLp a) (𝓝[≠] lam) (𝓝 0) := by
    have hsub0 : Tendsto (fun z : ℂ ↦ z - lam) (𝓝[≠] lam) (𝓝 0) := by
      simpa [Pi.sub_def, sub_self] using
        ((continuousAt_id (x := lam)).sub (continuousAt_const (y := lam))).tendsto.mono_left
          nhdsWithin_le_nhds
    simpa only [zero_pow (by omega : k₀.1 + 1 ≠ 0), zero_mul] using
      (hsub0.pow (k₀.1 + 1)).mul tendsto_const_nhds
  have hev_eq : (fun z : ℂ ↦ (z - lam) ^ (k₀.1 + 1) * v.ofLp a) =ᶠ[𝓝[≠] lam]
      fun z ↦ (z - lam) ^ (k₀.1 + 1) *
        ((T z *ᵥ (s z).ofLp) a +
          ∑ k : Fin m, ((z - lam) ^ (k.1 + 1))⁻¹ * (T z *ᵥ (c k).ofLp) a) := by
    filter_upwards [nhdsWithin_le_nhds (hZ_open.mem_nhds hlamZ), self_mem_nhdsWithin]
      with z hzZ hz_ne
    have hsol := mulVec_resolventSol v (hZ_unit z ⟨hzZ, hz_ne⟩)
    rw [hexp z ⟨hzZ, hz_ne⟩, WithLp.ofLp_add, Matrix.mulVec_add, WithLp.ofLp_sum,
      Matrix.mulVec_sum] at hsol
    have hsol_a := congrFun hsol a
    rw [Pi.add_apply, Finset.sum_apply] at hsol_a
    simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hsol_a
    rw [← hsol_a]
  exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev_eq)

/-- **Repaired Keldysh resolvent expansion under first-order resolvent growth (semisimple poles).**
If $T : \mathbb{C} \to M_n(\mathbb{C})$ is entrywise analytic at an eigenvalue $\lambda$,
$\det T(z)$ does not vanish identically near $\lambda$, and $(z - \lambda) T(z)^{-1}$ is entrywise
bounded on a punctured neighborhood of $\lambda$, then for every $v \in \mathbb{C}^n$ there exist
$N > 0$, genuine eigenvectors $v_k \in \mathbb{C}^n \setminus \{0\}$ solving $T(\lambda) v_k = 0$,
scalars $\alpha_k \in \mathbb{C}$, an open neighborhood $Z$ of $\lambda$, and an analytic function
$s : Z \to \mathbb{C}^n$ such that $T(z)$ is invertible on $Z \setminus \{\lambda\}$ and
$$T(z)^{-1} v = s(z) + \sum_{k=1}^N \frac{\alpha_k v_k}{(z - \lambda)^k} \quad
  \forall z \in Z \setminus \{\lambda\}.$$ -/
theorem keldysh_resolvent_bounded_first_order {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam) (heig : IsEigenvalue T lam)
    (hdet : ∃ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0)
    (hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] lam, ∀ i j, ‖(z - lam) * (T z)⁻¹ i j‖ ≤ C)
    (v : EuclideanSpace ℂ (Fin n)) :
    ∃ (N : ℕ), 0 < N ∧
      ∃ (vVec : Fin N → EuclideanSpace ℂ (Fin n)) (α : Fin N → ℂ)
        (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin n)),
        IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (∀ z ∈ Z \ {lam}, IsUnit (T z)) ∧
        (∀ k : Fin N, IsEigenpair T lam (vVec k)) ∧
        ∀ z ∈ Z \ {lam},
          resolventSol T v z =
            s z + ∑ k : Fin N, ((z - lam) ^ (k.1 + 1))⁻¹ • (α k • vVec k) := by
  classical
  obtain ⟨N₀, hN₀_pos, c, Z, s, hZ_open, hlamZ, hs_ana, hZ_unit, hexp, hc_eig⟩ :=
    keldysh_resolvent_isolated_eigenvalue hT heig hdet v
  obtain ⟨C, hC_ev⟩ := hbdd
  have hc_higher_zero : ∀ k : Fin N₀, 1 ≤ k.1 → c k = 0 := by
    intro k hk1; by_contra hk_ne
    let S : Finset (Fin N₀) := Finset.univ.filter fun j ↦ c j ≠ 0
    have hS_ne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩⟩
    let kMax : Fin N₀ := S.max' hS_ne
    have hkMax_ne : c kMax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
    have hk_le_max : k ≤ kMax :=
      Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk_ne⟩)
    have hkMax_ge : 1 ≤ kMax.1 := le_trans hk1 (Fin.le_def.mp hk_le_max)
    have hkMax_high : ∀ j : Fin N₀, kMax.1 < j.1 → c j = 0 := fun j hj ↦ by
      by_contra hj_ne
      have hj_le := Fin.le_def.mp
        (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
      omega
    apply hkMax_ne; apply WithLp.ofLp_injective 2; ext a
    have hf₀_cont : ContinuousAt (fun z : ℂ ↦ (s z).ofLp a) lam :=
      ((EuclideanSpace.proj a).continuous.continuousAt).comp (hs_ana lam hlamZ).continuousAt
    have hlim_rhs := tendsto_pow_mul_principal_sum kMax hf₀_cont (fun _ ↦ continuousAt_const)
      (fun j hj _ ↦ congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x.ofLp a) (hkMax_high j hj))
    let B : ℝ := ∑ j : Fin n, max C 0 * ‖v.ofLp j‖
    have hsub0 : Tendsto (fun z : ℂ ↦ ‖z - lam‖) (𝓝[≠] lam) (𝓝 0) := by
      simpa [Pi.sub_def, sub_self] using
        (((continuousAt_id (x := lam)).sub (continuousAt_const (y := lam))).norm).tendsto.mono_left
          nhdsWithin_le_nhds
    have hlim_lhs : Tendsto
        (fun z : ℂ ↦ (z - lam) ^ (kMax.1 + 1) * (resolventSol T v z).ofLp a)
        (𝓝[≠] lam) (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        (by simpa only [zero_pow (by omega : kMax.1 ≠ 0), zero_mul] using
          (hsub0.pow kMax.1).mul (tendsto_const_nhds (x := B)))
      filter_upwards [hC_ev] with z hzC
      rw [pow_succ, mul_assoc, norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) _)
      rw [ofLp_resolventSol, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [← mul_assoc, norm_mul]
      exact mul_le_mul (le_trans (hzC a j) (le_max_left C 0)) (le_refl _)
        (norm_nonneg _) (le_max_right C 0)
    have hev_eq : (fun z : ℂ ↦ (z - lam) ^ (kMax.1 + 1) * (resolventSol T v z).ofLp a) =ᶠ[𝓝[≠] lam]
        fun z ↦ (z - lam) ^ (kMax.1 + 1) *
          ((s z).ofLp a + ∑ j : Fin N₀, ((z - lam) ^ (j.1 + 1))⁻¹ * (c j).ofLp a) := by
      filter_upwards [nhdsWithin_le_nhds (hZ_open.mem_nhds hlamZ), self_mem_nhdsWithin]
        with z hzZ hz_ne
      have hexp_a := congrFun (congrArg WithLp.ofLp (hexp z ⟨hzZ, hz_ne⟩)) a
      rw [WithLp.ofLp_add, WithLp.ofLp_sum, Pi.add_apply, Finset.sum_apply] at hexp_a
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hexp_a
      rw [hexp_a]
    exact tendsto_nhds_unique hlim_rhs (hlim_lhs.congr' hev_eq)
  let k₀ : Fin N₀ := ⟨0, hN₀_pos⟩
  have hsum_single (z : ℂ) :
      ∑ j : Fin N₀, ((z - lam) ^ (j.1 + 1))⁻¹ • c j = ((z - lam) ^ 1)⁻¹ • c k₀ := by
    refine Finset.sum_eq_single k₀ (fun j _ hj_ne ↦ ?_)
      (fun hk₀ ↦ (hk₀ (Finset.mem_univ k₀)).elim)
    have hj1 : 1 ≤ j.1 := by have : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h); omega
    rw [hc_higher_zero j hj1, smul_zero]
  by_cases hc0 : c k₀ = 0
  · obtain ⟨w₀, hw₀⟩ := heig
    refine ⟨1, Nat.zero_lt_one, fun _ ↦ w₀, fun _ ↦ 0, Z, s, hZ_open, hlamZ, hs_ana,
      hZ_unit, fun _ ↦ hw₀, fun z hz ↦ by rw [hexp z hz, hsum_single z, hc0]; simp⟩
  · have hc0_eig : IsEigenpair T lam (c k₀) :=
      hc_eig k₀ hc0 (fun j hj ↦ hc_higher_zero j (by omega))
    refine ⟨1, Nat.zero_lt_one, fun _ ↦ c k₀, fun _ ↦ 1, Z, s, hZ_open, hlamZ, hs_ana,
      hZ_unit, fun _ ↦ hc0_eig, fun z hz ↦ by rw [hexp z hz, hsum_single z]; simp⟩

/-- **Repaired Keldysh resolvent expansion for an algebraically simple eigenvalue.** If
$T : \mathbb{C} \to M_n(\mathbb{C})$ is entrywise analytic at $\lambda \in \mathbb{C}$ and
$\mathrm{ord}_\lambda(\det T) = 1$, then for every $v \in \mathbb{C}^n$ there exist $N > 0$,
genuine eigenvectors $v_k \in \mathbb{C}^n \setminus \{0\}$ solving $T(\lambda) v_k = 0$, scalars
$\alpha_k \in \mathbb{C}$, an open neighborhood $Z$ of $\lambda$, and an analytic function
$s : Z \to \mathbb{C}^n$ such that $T(z)$ is invertible on $Z \setminus \{\lambda\}$ and
$$T(z)^{-1} v = s(z) + \sum_{k=1}^N \frac{\alpha_k v_k}{(z - \lambda)^k} \quad
  \forall z \in Z \setminus \{\lambda\}.$$ -/
theorem keldysh_resolvent_simple_det {n : ℕ}
    {T : ℂ → Matrix (Fin n) (Fin n) ℂ} {lam : ℂ}
    (hT : ∀ i j, AnalyticAt ℂ (fun z ↦ T z i j) lam)
    (hord : analyticOrderAt (fun z ↦ (T z).det) lam = 1)
    (v : EuclideanSpace ℂ (Fin n)) :
    ∃ (N : ℕ), 0 < N ∧
      ∃ (vVec : Fin N → EuclideanSpace ℂ (Fin n)) (α : Fin N → ℂ)
        (Z : Set ℂ) (s : ℂ → EuclideanSpace ℂ (Fin n)),
        IsOpen Z ∧ lam ∈ Z ∧ AnalyticOnNhd ℂ s Z ∧
        (∀ z ∈ Z \ {lam}, IsUnit (T z)) ∧
        (∀ k : Fin N, IsEigenpair T lam (vVec k)) ∧
        ∀ z ∈ Z \ {lam},
          resolventSol T v z =
            s z + ∑ k : Fin N, ((z - lam) ^ (k.1 + 1))⁻¹ • (α k • vVec k) := by
  have hdet_an : AnalyticAt ℂ (fun z ↦ (T z).det) lam := analyticAt_matrix_det hT
  have heig : IsEigenvalue T lam := isEigenvalue_iff_det_eq_zero.mpr <| by
    by_contra hne0
    exact one_ne_zero (hord.symm.trans (hdet_an.analyticOrderAt_eq_zero.mpr hne0))
  have hdet_ev : ∀ᶠ z in 𝓝[≠] lam, (T z).det ≠ 0 :=
    hdet_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun hzero ↦
      ENat.one_ne_top (hord.symm.trans (analyticOrderAt_eq_top.mpr hzero))
  obtain ⟨g, hg_ana, hg_ne, hfg⟩ :=
    (hdet_an.analyticOrderAt_eq_natCast (n := 1)).mp (by simpa using hord)
  have hbdd_ij (i j : Fin n) :
      ∀ᶠ z in 𝓝[≠] lam,
        ‖(z - lam) * (T z)⁻¹ i j‖ ≤ ‖(g lam)⁻¹ * (T lam).adjugate i j‖ + 1 := by
    have hcont : ContinuousAt (fun z : ℂ ↦ (g z)⁻¹ * (T z).adjugate i j) lam :=
      (hg_ana.continuousAt.inv₀ hg_ne).mul (analyticAt_matrix_adjugate hT i j).continuousAt
    have hnorm_lt : ∀ᶠ z in 𝓝 lam,
        ‖(g z)⁻¹ * (T z).adjugate i j‖ < ‖(g lam)⁻¹ * (T lam).adjugate i j‖ + 1 :=
      hcont.norm.tendsto.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hnorm_lt, self_mem_nhdsWithin]
      with z hfz hlt (hz : z ≠ lam)
    have hne : z - lam ≠ 0 := sub_ne_zero.mpr hz
    have hinv_eq : (T z)⁻¹ i j = (T z).det⁻¹ * (T z).adjugate i j := by
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hinv_eq, hfz, pow_one, smul_eq_mul, mul_inv, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
    exact le_of_lt hlt
  have hbdd : ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] lam, ∀ i j, ‖(z - lam) * (T z)⁻¹ i j‖ ≤ C := by
    refine ⟨∑ i : Fin n, ∑ j : Fin n, (‖(g lam)⁻¹ * (T lam).adjugate i j‖ + 1), ?_⟩
    have hall : ∀ᶠ z in 𝓝[≠] lam, ∀ i j : Fin n,
        ‖(z - lam) * (T z)⁻¹ i j‖ ≤ ‖(g lam)⁻¹ * (T lam).adjugate i j‖ + 1 := by
      simp_rw [Filter.eventually_all]; exact hbdd_ij
    filter_upwards [hall] with z hz i j
    have hterm_nn (a b : Fin n) : 0 ≤ ‖(g lam)⁻¹ * (T lam).adjugate a b‖ + 1 := by positivity
    exact (hz i j).trans ((Finset.single_le_sum (fun b _ ↦ hterm_nn i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hterm_nn a b)
        (Finset.mem_univ i)))
  exact keldysh_resolvent_bounded_first_order hT heig hdet_ev.frequently hbdd v

end RepairedKeldysh

/-! ### Collinear eigenvector degeneracy for $\sin(\lambda) I_n$ -/

section SinPencil

/-- The nonlinear scalar-multiple matrix function $T(z) = \sin(z) I_n$, all of whose eigenspaces at
$\lambda = k \pi$ coincide and produce collinear resolvent vectors along any single right-hand side
$v \in \mathbb{C}^n$. -/
def sinPencil (n : ℕ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ := Complex.sin z • 1

/-- Definitional unfolding of `sinPencil`. -/
theorem sinPencil_def (n : ℕ) (z : ℂ) : sinPencil n z = Complex.sin z • 1 := by
  rw [sinPencil.eq_def]

@[simp, grind =] theorem sinPencil_apply (n : ℕ) (z : ℂ) (i j : Fin n) :
    sinPencil n z i j = Complex.sin z * (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  rw [sinPencil_def, Matrix.smul_apply, smul_eq_mul]

/-- Every matrix entry of `sinPencil n` is entire on $\mathbb{C}$. -/
theorem analyticOnNhd_sinPencil (n : ℕ) (i j : Fin n) :
    AnalyticOnNhd ℂ (fun z ↦ sinPencil n z i j) Set.univ := fun z _ ↦ by
  simp_rw [sinPencil_apply]
  exact (Complex.differentiable_sin.analyticAt z).fun_mul analyticAt_const

/-- For $n > 0$, the eigenvalues of $T(z) = \sin(z) I_n$ are precisely the integer multiples
$k \pi$ ($k \in \mathbb{Z}$). -/
theorem isEigenvalue_sinPencil_iff {n : ℕ} (hn : 0 < n) (lam : ℂ) :
    IsEigenvalue (sinPencil n) lam ↔ ∃ k : ℤ, lam = k * Real.pi := by
  rw [isEigenvalue_iff_det_eq_zero, sinPencil_def, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, pow_eq_zero_iff hn.ne', Complex.sin_eq_zero_iff]

/-- For $n > 0$, `sinPencil n` possesses infinitely many eigenvalues in $\mathbb{C}$. -/
theorem infinite_eigenvalues_sinPencil {n : ℕ} (hn : 0 < n) :
    {lam : ℂ | IsEigenvalue (sinPencil n) lam}.Infinite := by
  have hinj : Function.Injective (fun k : ℤ ↦ (k : ℂ) * Real.pi) := fun k₁ k₂ h ↦
    Int.cast_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h)
  refine ((Set.infinite_range_iff hinj).mpr inferInstance).mono ?_
  rintro lam ⟨k, rfl⟩; exact (isEigenvalue_sinPencil_iff hn _).mpr ⟨k, rfl⟩

/-- At every regular point $z \in \mathbb{C}$ with $\sin(z) \neq 0$, the non-homogeneous resolvent
of `sinPencil n` at $v \in \mathbb{C}^n$ equals $\sin(z)^{-1} v$. -/
theorem resolventSol_sinPencil {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) {z : ℂ}
    (hz : Complex.sin z ≠ 0) :
    resolventSol (sinPencil n) v z = (Complex.sin z)⁻¹ • v := by
  have hinv : (sinPencil n z)⁻¹ = (Complex.sin z)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ) :=
    Matrix.inv_eq_right_inv <| by
      rw [sinPencil_def, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz, one_smul]
  apply WithLp.ofLp_injective 2
  rw [ofLp_resolventSol, hinv, Matrix.smul_mulVec, Matrix.one_mulVec, WithLp.ofLp_smul]

/-- For every right-hand side $v \in \mathbb{C}^n$ and every $z \in \mathbb{C}$ with
$\sin(z) \neq 0$, `resolventSol (sinPencil n) v z` lies in the one-dimensional subspace
$\mathbb{C} \cdot v$. -/
theorem resolventSol_sinPencil_mem_span {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) {z : ℂ}
    (hz : Complex.sin z ≠ 0) :
    resolventSol (sinPencil n) v z ∈ Submodule.span ℂ {v} := by
  rw [resolventSol_sinPencil v hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))

/-- Non-degenerate $2 \times 2$ nonlinear benchmark witness: at $\lambda = 0$, `sinPencil 2`
has determinant order $2 > 1$ (so `keldysh_resolvent_simple_det` does not apply) yet satisfies all
joint hypotheses of `keldysh_resolvent_bounded_first_order`. -/
theorem sinPencil_two_satisfies_bounded_first_order :
    (analyticOrderAt (fun z ↦ (sinPencil 2 z).det) 0 = 2) ∧
    (∀ i j : Fin 2, AnalyticAt ℂ (fun z ↦ sinPencil 2 z i j) 0) ∧
    IsEigenvalue (sinPencil 2) 0 ∧
    (∃ᶠ z in 𝓝[≠] (0 : ℂ), (sinPencil 2 z).det ≠ 0) ∧
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j : Fin 2, ‖(z - 0) * (sinPencil 2 z)⁻¹ i j‖ ≤ C := by
  have hsin_an : AnalyticAt ℂ Complex.sin 0 := Complex.differentiable_sin.analyticAt 0
  have hsin_ord : analyticOrderAt Complex.sin 0 = 1 := by
    rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, hsin_an.analyticOrderAt_eq_natCast]
    have hderiv : deriv Complex.sin 0 = 1 := by simp [Complex.cos_zero]
    cases hord : analyticOrderAt Complex.sin 0 with
    | top =>
      have h0 := analyticOrderAt_eq_top.mp hord
      have hd0 : deriv Complex.sin 0 = 0 := by rw [Filter.EventuallyEq.deriv_eq h0, deriv_const]
      exact (one_ne_zero (hderiv.symm.trans hd0)).elim
    | coe d =>
      obtain ⟨g, hg_an, hg_ne, hfg⟩ := (hsin_an.analyticOrderAt_eq_natCast (n := d)).mp hord
      have hd_pos : 0 < d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        exact (hsin_an.analyticOrderAt_eq_zero.mp (by simpa using hord)) Complex.sin_zero
      by_cases hd1 : d = 1
      · subst hd1; exact ⟨g, hg_an, hg_ne, hfg⟩
      · have hfg' : Complex.sin =ᶠ[𝓝 0] fun z : ℂ ↦ z ^ d * g z :=
          hfg.mono fun z hz ↦ by simpa [smul_eq_mul] using hz
        have h1 : HasDerivAt (fun z : ℂ ↦ z ^ d) 0 0 := by
          simpa [zero_pow (by omega : d - 1 ≠ 0)] using hasDerivAt_pow d (0 : ℂ)
        have hd_zero : HasDerivAt (fun z : ℂ ↦ z ^ d * g z) 0 0 := by
          simpa only [zero_pow (by omega : d ≠ 0), zero_mul, add_zero] using
            h1.fun_mul hg_an.differentiableAt.hasDerivAt
        exact (one_ne_zero (hderiv.symm.trans (hd_zero.congr_of_eventuallyEq hfg').deriv)).elim
  have hdet_eq : (fun z : ℂ ↦ (sinPencil 2 z).det) = Complex.sin ^ 2 := by
    ext z; simp [sinPencil_def]
  have hdet_ord : analyticOrderAt (fun z ↦ (sinPencil 2 z).det) 0 = 2 := by
    rw [hdet_eq, analyticOrderAt_pow hsin_an, hsin_ord]; simp
  have hsin_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin z ≠ 0 :=
    hsin_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦
      ENat.one_ne_top (hsin_ord.symm.trans (analyticOrderAt_eq_top.mpr h0))
  have hdet_ev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (sinPencil 2 z).det ≠ 0 :=
    hsin_ev.mono fun z hz ↦ by
      rw [sinPencil_def, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      exact pow_ne_zero 2 hz
  have hslope : Tendsto (fun z : ℂ ↦ z * (Complex.sin z)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun z : ℂ ↦ z⁻¹ * Complex.sin z) (𝓝[≠] 0) (𝓝 1) := by
      simpa [slope_def_field, Complex.sin_zero, Complex.cos_zero, div_eq_inv_mul] using
        (Complex.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [mul_inv, inv_inv, mul_comm] using h1.inv₀ one_ne_zero
  have hnorm_lt : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖z * (Complex.sin z)⁻¹‖ < 2 :=
    hslope.norm.eventually (Iio_mem_nhds (by norm_num))
  refine ⟨hdet_ord, fun i j ↦ analyticOnNhd_sinPencil 2 i j 0 trivial,
    (isEigenvalue_sinPencil_iff (by decide) 0).mpr ⟨0, by simp⟩, hdet_ev.frequently, 2, ?_⟩
  filter_upwards [hsin_ev, hnorm_lt] with z hz hlt i j
  have hinv : (sinPencil 2 z)⁻¹ = (Complex.sin z)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.inv_eq_right_inv <| by
      rw [sinPencil_def, smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz, one_smul]
  rw [sub_zero, hinv, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs
  · simpa only [mul_one] using le_of_lt hlt
  · simp

end SinPencil

end NonlinearEigenproblem

end Papers.arxiv_2209_13205
