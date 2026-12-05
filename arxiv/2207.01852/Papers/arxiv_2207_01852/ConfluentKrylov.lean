module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Niu, Hui Zhang, Youzhou Zhou,
   "Confluent Vandermonde with Arnoldi", arXiv:2207.01852, https://arxiv.org/abs/2207.01852v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Arnoldi
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.BiLanczos
public import PaperLib.NumericalAnalysis.Approximation.HermiteInterpolation
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Confluent Vandermonde Matrices and Confluent Krylov Block Operators

This module formalizes the algebraic and Krylov-subspace foundations of the confluent Vandermonde
with Arnoldi method under standard Lean axioms (`arXiv:2207.01852v1`):

1. **Block and Column Slicing (`confluentBlock`, `Matrix.firstCols`)**: extraction of the $r$-th
   $m$-row derivative block from $((\ell + 1) \times m)$-row Hermite matrices and compatibility with
   leading-column restriction `Matrix.firstCols`.
2. **Confluent Vandermonde Matrices and Hermite Evaluation (`vandermondeDerivMatrix`,
   `confluentVandermonde`, `polyCoeffVec`, `polyCoeffEquiv`, `confluentEvalVec`)**:
   falling-factorial monomial derivative blocks $V_{(r)}$, coincidence of $V_{(0)}$ with
   `Matrix.rectVandermonde` and `Matrix.vandermonde`, first- and second-order formulas ($V_{'}$,
   $V_{''}$), stacked confluent Vandermonde matrices $[V; V_{(1)}; \dots; V_{(\ell)}]$, entrywise
   bridge to `Matrix.confluentVandermonde` from
   `PaperLib.NumericalAnalysis.Approximation.HermiteInterpolation`, and exact Hermite evaluation
   on `Polynomial.degreeLE R n`.
3. **Confluent Krylov Block Operator $M_\ell(X)$ (`confluentKrylovOp`, `confluentInitVec`)**:
   iterated Leibniz differentiation of $X p(X)$, the Krylov column representation of
   $[V; V_{(1)}; \dots; V_{(\ell)}]$ (Theorem 1), closed-form entries of $M_\ell(X)^k$,
   specializations at $\ell = 0, 1, 2$, polynomial Krylov evaluation, column-space identification
   with `Module.End.krylovSubspace`, multiplicity divisibility over characteristic-zero fields,
   full column rank, and Euclidean Krylov dimension $n + 1$.

## Source correspondence

- `vand.tex` (`arXiv:2207.01852v1`), Section 1 (lines 66–138,
  196–228): Vandermonde and Hermite systems, confluent Krylov block operator $M_\ell(X)$, and
  Theorem 1.

## Formalization notes

None.
-/

public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2207_01852

/-! ### 1. Block and Column Slicing Helpers -/

/-- Extraction of the $r$-th $m$-row derivative block from a stacked $((\ell + 1) \times m)$-row
matrix. -/
def confluentBlock {ℓ m : ℕ} {J R : Type*} (M : Matrix (Fin (ℓ + 1) × Fin m) J R)
    (r : Fin (ℓ + 1)) : Matrix (Fin m) J R :=
  M.submatrix (fun i ↦ (r, i)) id

/-- Definitional expansion of `confluentBlock`. -/
theorem confluentBlock_def {ℓ m : ℕ} {J R : Type*} (M : Matrix (Fin (ℓ + 1) × Fin m) J R)
    (r : Fin (ℓ + 1)) : confluentBlock M r = M.submatrix (fun i ↦ (r, i)) id := by rfl

/-- Entrywise evaluation of `confluentBlock`. -/
@[simp, grind =] theorem confluentBlock_apply {ℓ m : ℕ} {J R : Type*}
    (M : Matrix (Fin (ℓ + 1) × Fin m) J R) (r : Fin (ℓ + 1)) (i : Fin m) (j : J) :
    confluentBlock M r i j = M (r, i) j := by rfl

/-- Two stacked $((\ell + 1) \times m)$-row matrices agree iff all $\ell + 1$ blocks agree. -/
theorem ext_confluentBlock {ℓ m : ℕ} {J R : Type*} {M₁ M₂ : Matrix (Fin (ℓ + 1) × Fin m) J R}
    (h : ∀ r : Fin (ℓ + 1), confluentBlock M₁ r = confluentBlock M₂ r) : M₁ = M₂ := by
  ext ⟨r, i⟩ j; exact congr_fun (congr_fun (h r) i) j

@[simp, grind =] theorem confluentBlock_zero {ℓ m : ℕ} {J R : Type*} [Zero R] (r : Fin (ℓ + 1)) :
    confluentBlock (0 : Matrix (Fin (ℓ + 1) × Fin m) J R) r = 0 := by ext; rfl

@[simp, grind =] theorem confluentBlock_add {ℓ m : ℕ} {J R : Type*} [Add R]
    (M₁ M₂ : Matrix (Fin (ℓ + 1) × Fin m) J R) (r : Fin (ℓ + 1)) :
    confluentBlock (M₁ + M₂) r = confluentBlock M₁ r + confluentBlock M₂ r := by ext; rfl

@[simp, grind =] theorem confluentBlock_sub {ℓ m : ℕ} {J R : Type*} [Sub R]
    (M₁ M₂ : Matrix (Fin (ℓ + 1) × Fin m) J R) (r : Fin (ℓ + 1)) :
    confluentBlock (M₁ - M₂) r = confluentBlock M₁ r - confluentBlock M₂ r := by ext; rfl

@[simp, grind =] theorem confluentBlock_smul {ℓ m : ℕ} {J S R : Type*} [SMul S R] (c : S)
    (M : Matrix (Fin (ℓ + 1) × Fin m) J R) (r : Fin (ℓ + 1)) :
    confluentBlock (c • M) r = c • confluentBlock M r := by ext; rfl

/-- Right matrix multiplication commutes with `confluentBlock` extraction. -/
@[simp, grind =] theorem confluentBlock_mul {ℓ m : ℕ} {J K R : Type*} [Fintype J] [Mul R]
    [AddCommMonoid R] (M : Matrix (Fin (ℓ + 1) × Fin m) J R) (N : Matrix J K R)
    (r : Fin (ℓ + 1)) : confluentBlock (M * N) r = confluentBlock M r * N := by
  ext i k; simp [Matrix.mul_apply]

/-- Matrix-vector multiplication on `confluentBlock M r` extracts block $r$ of `M *ᵥ v`. -/
@[simp, grind =] theorem confluentBlock_mulVec {ℓ m : ℕ} {J R : Type*} [Fintype J]
    [NonUnitalNonAssocSemiring R] (M : Matrix (Fin (ℓ + 1) × Fin m) J R) (v : J → R)
    (r : Fin (ℓ + 1)) (i : Fin m) : (confluentBlock M r *ᵥ v) i = (M *ᵥ v) (r, i) := by
  simp [Matrix.mulVec, dotProduct]

/-- Left matrix multiplication commutes with `Matrix.firstCols`. -/
theorem mul_firstCols {I J R : Type*} {n : ℕ} [Fintype J] [Mul R] [AddCommMonoid R]
    (A : Matrix I J R) (M : Matrix J (Fin (n + 1)) R) :
    A * M.firstCols = (A * M).firstCols := by
  ext i k; simp [Matrix.mul_apply]

/-- Extracting block $r$ commutes with `Matrix.firstCols`. -/
@[simp, grind =] theorem confluentBlock_firstCols {ℓ m n : ℕ} {R : Type*}
    (M : Matrix (Fin (ℓ + 1) × Fin m) (Fin (n + 1)) R) (r : Fin (ℓ + 1)) :
    confluentBlock M.firstCols r = (confluentBlock M r).firstCols := by
  ext i j; simp

/-! ### 2. Confluent Vandermonde Matrix and Hermite Polynomial Evaluation -/

section VandermondeSemiring
variable {R : Type*} [CommSemiring R]

/-- The $r$-th derivative Vandermonde block $V_{(r)} \in M_{m \times (n + 1)}(R)$ on grid
$x : \mathrm{Fin}\,m \to R$, with $(i, k)$-entry $\frac{d^r}{dX^r}(X^k)\big|_{X = x_i}$. -/
noncomputable def vandermondeDerivMatrix {m : ℕ} (x : Fin m → R) (n r : ℕ) :
    Matrix (Fin m) (Fin (n + 1)) R :=
  Matrix.of fun i k ↦ (Polynomial.derivative^[r] (Polynomial.X ^ (k : ℕ))).eval (x i)

/-- Definitional expansion of `vandermondeDerivMatrix`. -/
theorem vandermondeDerivMatrix_def {m : ℕ} (x : Fin m → R) (n r : ℕ) :
    vandermondeDerivMatrix x n r =
      Matrix.of fun (i : Fin m) (k : Fin (n + 1)) ↦
        (Polynomial.derivative^[r] (Polynomial.X ^ (k : ℕ))).eval (x i) := by rfl

/-- Entrywise evaluation of `vandermondeDerivMatrix`. -/
@[simp, grind =] theorem vandermondeDerivMatrix_apply {m : ℕ} (x : Fin m → R) (n r : ℕ)
    (i : Fin m) (k : Fin (n + 1)) :
    vandermondeDerivMatrix x n r i k =
      (Polynomial.derivative^[r] (Polynomial.X ^ (k : ℕ))).eval (x i) := by rfl

/-- Falling-factorial formula $(V_{(r)})_{i, k} = k^{\underline{r}} x_i^{k - r}$. -/
theorem vandermondeDerivMatrix_apply_eq_descFactorial {m : ℕ} (x : Fin m → R) (n r : ℕ)
    (i : Fin m) (k : Fin (n + 1)) :
    vandermondeDerivMatrix x n r i k =
      (Nat.descFactorial (k : ℕ) r : R) * x i ^ ((k : ℕ) - r) := by
  rw [vandermondeDerivMatrix_apply, Polynomial.iterate_derivative_X_pow_eq_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Columns $k < r$ of $V_{(r)}$ vanish identically. -/
theorem vandermondeDerivMatrix_apply_of_lt {m : ℕ} (x : Fin m → R) (n r : ℕ) (i : Fin m)
    {k : Fin (n + 1)} (hkr : (k : ℕ) < r) : vandermondeDerivMatrix x n r i k = 0 := by
  rw [vandermondeDerivMatrix_apply_eq_descFactorial, Nat.descFactorial_eq_zero_iff_lt.mpr hkr,
    Nat.cast_zero, zero_mul]

/-- Entrywise formula for $V_{(0)}$: $(V_{(0)})_{i, k} = x_i^k$. -/
@[grind =] theorem vandermondeDerivMatrix_zero_apply {m : ℕ} (x : Fin m → R) (n : ℕ)
    (i : Fin m) (k : Fin (n + 1)) : vandermondeDerivMatrix x n 0 i k = x i ^ (k : ℕ) := by
  simp [vandermondeDerivMatrix_apply]

/-- First-order derivative block $V_{(1)} = V_{'}$: $(V_{(1)})_{i, k} = k x_i^{k - 1}$. -/
theorem vandermondeDerivMatrix_one_apply {m : ℕ} (x : Fin m → R) (n : ℕ) (i : Fin m)
    (k : Fin (n + 1)) :
    vandermondeDerivMatrix x n 1 i k =
      if (k : ℕ) = 0 then 0 else (k : R) * x i ^ ((k : ℕ) - 1) := by
  rw [vandermondeDerivMatrix_apply_eq_descFactorial, Nat.descFactorial_one]
  split_ifs with hk <;> simp [hk]

@[grind =] theorem vandermondeDerivMatrix_one_apply_zero {m : ℕ} (x : Fin m → R) (n : ℕ)
    (i : Fin m) : vandermondeDerivMatrix x n 1 i 0 = 0 := by simp

@[grind =] theorem vandermondeDerivMatrix_one_apply_succ {m : ℕ} (x : Fin m → R) (n : ℕ)
    (i : Fin m) (s : Fin n) :
    vandermondeDerivMatrix x n 1 i s.succ = ((s : ℕ) + 1 : R) * x i ^ (s : ℕ) := by
  rw [vandermondeDerivMatrix_one_apply]; simp

/-- Second-order derivative block $V_{(2)} = V_{''}$: $(V_{(2)})_{i, k} = k(k - 1) x_i^{k - 2}$. -/
theorem vandermondeDerivMatrix_two_apply {m : ℕ} (x : Fin m → R) (n : ℕ) (i : Fin m)
    (k : Fin (n + 1)) :
    vandermondeDerivMatrix x n 2 i k =
      if (k : ℕ) < 2 then 0 else (((k : ℕ) * ((k : ℕ) - 1) : ℕ) : R) * x i ^ ((k : ℕ) - 2) := by
  rw [vandermondeDerivMatrix_apply_eq_descFactorial, Nat.descFactorial_succ, Nat.descFactorial_one,
    mul_comm ((k : ℕ) - 1) (k : ℕ)]
  split_ifs with hk
  · rcases (by omega : (k : ℕ) = 0 ∨ (k : ℕ) = 1) with h | h <;> simp [h]
  · rfl

/-- Stacked confluent Vandermonde matrix $[V; V_{(1)}; \dots; V_{(\ell)}] \in
M_{((\ell + 1) \times m) \times (n + 1)}(R)$. -/
noncomputable def confluentVandermonde {m : ℕ} (x : Fin m → R) (n ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × Fin m) (Fin (n + 1)) R :=
  Matrix.of fun p k ↦ vandermondeDerivMatrix x n (p.1 : ℕ) p.2 k

/-- Definitional expansion of `confluentVandermonde`. -/
theorem confluentVandermonde_def {m : ℕ} (x : Fin m → R) (n ℓ : ℕ) :
    confluentVandermonde x n ℓ =
      Matrix.of fun p k ↦ vandermondeDerivMatrix x n (p.1 : ℕ) p.2 k := by rfl

/-- Entrywise evaluation of `confluentVandermonde`. -/
@[simp, grind =] theorem confluentVandermonde_apply {m : ℕ} (x : Fin m → R) (n ℓ : ℕ)
    (p : Fin (ℓ + 1) × Fin m) (k : Fin (n + 1)) :
    confluentVandermonde x n ℓ p k = vandermondeDerivMatrix x n (p.1 : ℕ) p.2 k := by rfl

/-- Extracting block $r$ of `confluentVandermonde x n ℓ` yields `vandermondeDerivMatrix`. -/
@[simp, grind =] theorem confluentBlock_confluentVandermonde {m : ℕ} (x : Fin m → R) (n ℓ : ℕ)
    (r : Fin (ℓ + 1)) :
    confluentBlock (confluentVandermonde x n ℓ) r = vandermondeDerivMatrix x n (r : ℕ) := by
  ext i k; rfl

/-- Entrywise bridge between `confluentVandermonde` and `Matrix.confluentVandermonde` from
`PaperLib.NumericalAnalysis.Approximation.HermiteInterpolation`. -/
theorem confluentVandermonde_apply_eq_hermiteConfluentVandermonde {m ℓ : ℕ}
    (hm : 1 ≤ m * (ℓ + 1)) (x : Fin m → R) (r : Fin (ℓ + 1)) (i : Fin m)
    (k : Fin (m * (ℓ + 1) - 1 + 1)) :
    confluentVandermonde x (m * (ℓ + 1) - 1) ℓ (r, i) k =
      Matrix.confluentVandermonde (ℓ + 1) x ⟨k, by omega⟩ (finProdFinEquiv (i, r)) := by
  rw [confluentVandermonde_apply, vandermondeDerivMatrix_apply,
    Matrix.confluentVandermonde_finProdFinEquiv, Polynomial.iterDeriv_def]

/-- Monomial coefficient vector $(c_0, c_1, \dots, c_n) \in R^{n + 1}$ of $p \in R[X]$. -/
def polyCoeffVec (n : ℕ) (p : R[X]) : Fin (n + 1) → R := fun k ↦ p.coeff (k : ℕ)

/-- Definitional expansion of `polyCoeffVec`. -/
theorem polyCoeffVec_def (n : ℕ) (p : R[X]) :
    polyCoeffVec n p = fun (k : Fin (n + 1)) ↦ p.coeff (k : ℕ) := by rfl

/-- Entrywise evaluation of `polyCoeffVec`. -/
@[simp, grind =] theorem polyCoeffVec_apply (n : ℕ) (p : R[X]) (k : Fin (n + 1)) :
    polyCoeffVec n p k = p.coeff (k : ℕ) := by rfl

variable (R) in
/-- Canonical $R$-linear equivalence $(c_0, \dots, c_n) \mapsto \sum_{k=0}^n c_k X^k$ between
$\mathrm{Fin}\,(n + 1) \to R$ and `Polynomial.degreeLE R n`. -/
noncomputable def polyCoeffEquiv (n : ℕ) :
    (Fin (n + 1) → R) ≃ₗ[R] Polynomial.degreeLE R n :=
  (Polynomial.degreeLTEquiv R (n + 1)).symm.trans
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)

/-- Forward polynomial expansion of `polyCoeffEquiv`. -/
theorem coe_polyCoeffEquiv_apply {n : ℕ} (c : Fin (n + 1) → R) :
    (polyCoeffEquiv R n c : R[X]) =
      ∑ k : Fin (n + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) := by
  change (∑ k : Fin (n + 1), Polynomial.monomial (k : ℕ) (c k)) = _
  exact Finset.sum_congr rfl fun k _ ↦ Polynomial.C_mul_X_pow_eq_monomial.symm

/-- Inverse of `polyCoeffEquiv` agrees with `polyCoeffVec`. -/
@[simp, grind =] theorem polyCoeffEquiv_symm_apply {n : ℕ} (p : Polynomial.degreeLE R n) :
    (polyCoeffEquiv R n).symm p = polyCoeffVec n (p : R[X]) := by ext k; rfl

@[simp, grind =] theorem polyCoeffVec_polyCoeffEquiv {n : ℕ} (c : Fin (n + 1) → R) :
    polyCoeffVec n (polyCoeffEquiv R n c : R[X]) = c :=
  (polyCoeffEquiv R n).symm_apply_apply c

/-- Stacked Hermite evaluation vector $(p^{(r)}(x_i))_{r \le \ell, i < m} \in
R^{(\ell + 1) \times m}$ of $p \in R[X]$ on grid $x : \mathrm{Fin}\,m \to R$. -/
noncomputable def confluentEvalVec {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p : R[X]) :
    Fin (ℓ + 1) × Fin m → R :=
  fun q ↦ (Polynomial.derivative^[(q.1 : ℕ)] p).eval (x q.2)

/-- Definitional expansion of `confluentEvalVec`. -/
theorem confluentEvalVec_def {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p : R[X]) :
    confluentEvalVec x ℓ p = fun q ↦ (Polynomial.derivative^[(q.1 : ℕ)] p).eval (x q.2) := by rfl

/-- Entrywise evaluation of `confluentEvalVec`. -/
@[simp, grind =] theorem confluentEvalVec_apply {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p : R[X])
    (q : Fin (ℓ + 1) × Fin m) :
    confluentEvalVec x ℓ p q = (Polynomial.derivative^[(q.1 : ℕ)] p).eval (x q.2) := by rfl

@[simp, grind =] theorem confluentEvalVec_zero {m : ℕ} (x : Fin m → R) (ℓ : ℕ) :
    confluentEvalVec x ℓ (0 : R[X]) = 0 := by ext q; simp

@[simp, grind =] theorem confluentEvalVec_add {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p₁ p₂ : R[X]) :
    confluentEvalVec x ℓ (p₁ + p₂) = confluentEvalVec x ℓ p₁ + confluentEvalVec x ℓ p₂ := by
  ext q; simp [Polynomial.eval_add]

@[simp, grind =] theorem confluentEvalVec_C_mul {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (c : R)
    (p : R[X]) : confluentEvalVec x ℓ (Polynomial.C c * p) = c • confluentEvalVec x ℓ p := by
  ext q; simp [Polynomial.iterate_derivative_C_mul, smul_eq_mul]

/-- Multiplying `confluentVandermonde x n ℓ` by `polyCoeffVec n p` ($\deg(p) \le n$) evaluates all
derivatives $p^{(r)}(x_i)$ ($0 \le r \le \ell$). -/
theorem confluentVandermonde_mulVec_polyCoeffVec {m n : ℕ} (x : Fin m → R) (ℓ : ℕ) {p : R[X]}
    (hp : p ∈ Polynomial.degreeLE R n) :
    confluentVandermonde x n ℓ *ᵥ polyCoeffVec n p = confluentEvalVec x ℓ p := by
  have hp_sum : p = ∑ k : Fin (n + 1), Polynomial.C (p.coeff (k : ℕ)) * Polynomial.X ^ (k : ℕ) := by
    have h := congr_arg Subtype.val ((polyCoeffEquiv R n).apply_symm_apply ⟨p, hp⟩).symm
    rwa [polyCoeffEquiv_symm_apply, coe_polyCoeffEquiv_apply] at h
  ext ⟨r, i⟩
  simp only [Matrix.mulVec, dotProduct, confluentVandermonde_apply, vandermondeDerivMatrix_apply,
    polyCoeffVec_apply, confluentEvalVec_apply]
  conv_rhs => rw [hp_sum]
  rw [Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]

/-- Multiplying `confluentVandermonde x n ℓ` by $c \in R^{n + 1}$ evaluates `polyCoeffEquiv R n c`
and its derivatives up to order $\ell$. -/
theorem confluentVandermonde_mulVec_eq_confluentEvalVec {m n : ℕ} (x : Fin m → R) (ℓ : ℕ)
    (c : Fin (n + 1) → R) :
    confluentVandermonde x n ℓ *ᵥ c = confluentEvalVec x ℓ (polyCoeffEquiv R n c : R[X]) := by
  rw [← polyCoeffVec_polyCoeffEquiv c,
    confluentVandermonde_mulVec_polyCoeffVec x ℓ (polyCoeffEquiv R n c).2,
    polyCoeffVec_polyCoeffEquiv]

end VandermondeSemiring

section VandermondeRing
variable {R : Type*} [CommRing R]

/-- Over a commutative ring, $V_{(0)}$ coincides with `Matrix.rectVandermonde x 1 (n + 1)`. -/
theorem vandermondeDerivMatrix_zero {m : ℕ} (x : Fin m → R) (n : ℕ) :
    vandermondeDerivMatrix x n 0 = Matrix.rectVandermonde x 1 (n + 1) := by
  ext i k; simp [Matrix.rectVandermonde_apply]

/-- For square $x : \mathrm{Fin}\,(n + 1) \to R$ over a commutative ring, $V_{(0)}$ equals
`Matrix.vandermonde x`. -/
theorem vandermondeDerivMatrix_zero_eq_vandermonde {n : ℕ} (x : Fin (n + 1) → R) :
    vandermondeDerivMatrix x n 0 = Matrix.vandermonde x := by ext i k; simp

@[simp, grind =] theorem confluentEvalVec_sub {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p₁ p₂ : R[X]) :
    confluentEvalVec x ℓ (p₁ - p₂) = confluentEvalVec x ℓ p₁ - confluentEvalVec x ℓ p₂ := by
  ext q; simp [Polynomial.eval_sub]

end VandermondeRing

/-! ### 3. Confluent Krylov Block Operator $M_\ell(X)$ and Column-Space Structure -/

section KrylovOp
variable {R : Type*} [CommSemiring R]

/-- Confluent Krylov block operator $M_\ell(X) \in
M_{((\ell + 1) \times m) \times ((\ell + 1) \times m)}(R)$ on grid $x : \mathrm{Fin}\,m \to R$,
with diagonal blocks $\mathrm{diag}(x)$ and subdiagonal blocks $r I_m$ ($1 \le r \le \ell$). -/
def confluentKrylovOp {m : ℕ} (x : Fin m → R) (ℓ : ℕ) :
    Matrix (Fin (ℓ + 1) × Fin m) (Fin (ℓ + 1) × Fin m) R :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      if (p.1 : ℕ) = (q.1 : ℕ) then x p.2
      else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then (p.1 : R)
      else 0
    else 0

/-- Definitional expansion of `confluentKrylovOp`. -/
theorem confluentKrylovOp_def {m : ℕ} (x : Fin m → R) (ℓ : ℕ) :
    confluentKrylovOp x ℓ = Matrix.of fun p q ↦
      if p.2 = q.2 then
        if (p.1 : ℕ) = (q.1 : ℕ) then x p.2
        else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then (p.1 : R)
        else 0
      else 0 := by rfl

/-- Entrywise expansion of `confluentKrylovOp`. -/
theorem confluentKrylovOp_apply {m : ℕ} (x : Fin m → R) (ℓ : ℕ) (p q : Fin (ℓ + 1) × Fin m) :
    confluentKrylovOp x ℓ p q =
      if p.2 = q.2 then
        if (p.1 : ℕ) = (q.1 : ℕ) then x p.2
        else if (p.1 : ℕ) = (q.1 : ℕ) + 1 then (p.1 : R)
        else 0
      else 0 := by rfl

/-- Action of `confluentKrylovOp x ℓ` on block `0`: $(M_\ell(X) v)_{0, i} = x_i v_{0, i}$. -/
@[simp, grind =] theorem confluentKrylovOp_mulVec_zero {m : ℕ} (x : Fin m → R) (ℓ : ℕ)
    (v : Fin (ℓ + 1) × Fin m → R) (i : Fin m) :
    (confluentKrylovOp x ℓ *ᵥ v) (0, i) = x i * v (0, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, confluentKrylovOp_apply]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro t _ ht0
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (0 : ℕ) ≠ (t : ℕ) := fun h ↦ ht0 (Fin.ext h.symm)
    simp [hne]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Action of `confluentKrylovOp x ℓ` on block `s.succ`:
$(M_\ell(X) v)_{s + 1, i} = (s + 1) v_{s, i} + x_i v_{s + 1, i}$. -/
@[simp, grind =] theorem confluentKrylovOp_mulVec_succ {m : ℕ} (x : Fin m → R) (ℓ : ℕ)
    (v : Fin (ℓ + 1) × Fin m → R) (s : Fin ℓ) (i : Fin m) :
    (confluentKrylovOp x ℓ *ᵥ v) (s.succ, i) =
      ((s : ℕ) + 1 : R) * v (s.castSucc, i) + x i * v (s.succ, i) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, confluentKrylovOp_apply]
  have hcast_ne : s.castSucc ≠ s.succ := fun h ↦ by
    have hv := congr_arg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at hv; omega
  rw [Finset.sum_eq_add s.castSucc s.succ hcast_ne]
  · congr 1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  · rintro t - ⟨htc, hts⟩
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : (s : ℕ) + 1 ≠ (t : ℕ) := fun h ↦ hts (Fin.ext h.symm)
    have h2 : (s : ℕ) ≠ (t : ℕ) := fun h ↦ htc (Fin.ext h.symm)
    simp [h1, h2]
  · intro hc; exact absurd (Finset.mem_univ _) hc
  · intro hs; exact absurd (Finset.mem_univ _) hs

/-- Block-`0` extraction of `confluentKrylovOp x ℓ * M`. -/
@[grind =] theorem confluentBlock_confluentKrylovOp_mul_zero {m : ℕ} {J : Type*}
    (x : Fin m → R) (ℓ : ℕ) (M : Matrix (Fin (ℓ + 1) × Fin m) J R) :
    confluentBlock (confluentKrylovOp x ℓ * M) 0 = Matrix.diagonal x * confluentBlock M 0 := by
  ext i k
  change (confluentKrylovOp x ℓ *ᵥ fun p ↦ M p k) (0, i) = _
  rw [confluentKrylovOp_mulVec_zero, Matrix.diagonal_mul, confluentBlock_apply]

/-- Block-`s.succ` extraction of `confluentKrylovOp x ℓ * M`. -/
@[grind =] theorem confluentBlock_confluentKrylovOp_mul_succ {m : ℕ} {J : Type*}
    (x : Fin m → R) (ℓ : ℕ) (M : Matrix (Fin (ℓ + 1) × Fin m) J R) (s : Fin ℓ) :
    confluentBlock (confluentKrylovOp x ℓ * M) s.succ =
      ((s : ℕ) + 1 : R) • confluentBlock M s.castSucc +
        Matrix.diagonal x * confluentBlock M s.succ := by
  ext i k
  change (confluentKrylovOp x ℓ *ᵥ fun p ↦ M p k) (s.succ, i) = _
  rw [confluentKrylovOp_mulVec_succ, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    smul_eq_mul, confluentBlock_apply, confluentBlock_apply]

/-- Initial Krylov vector $(e; 0; \dots; 0) \in R^{(\ell + 1) \times m}$ with ones in block $0$
and zeros in higher derivative blocks. -/
def confluentInitVec (m ℓ : ℕ) : Fin (ℓ + 1) × Fin m → R :=
  fun p ↦ if (p.1 : ℕ) = 0 then 1 else 0

/-- Definitional expansion of `confluentInitVec`. -/
theorem confluentInitVec_def (m ℓ : ℕ) :
    confluentInitVec (R := R) m ℓ = fun p ↦ if (p.1 : ℕ) = 0 then 1 else 0 := by rfl

/-- Entrywise evaluation of `confluentInitVec`. -/
@[simp, grind =] theorem confluentInitVec_apply (m ℓ : ℕ) (p : Fin (ℓ + 1) × Fin m) :
    confluentInitVec (R := R) m ℓ p = if (p.1 : ℕ) = 0 then 1 else 0 := by rfl

/-- Evaluating the constant polynomial $1 \in R[X]$ and its derivatives gives `confluentInitVec`. -/
@[simp, grind =] theorem confluentEvalVec_one {m : ℕ} (x : Fin m → R) (ℓ : ℕ) :
    confluentEvalVec x ℓ (1 : R[X]) = confluentInitVec m ℓ := by
  ext ⟨r, i⟩; cases r using Fin.cases with
  | zero => simp
  | succ s => simp [Polynomial.iterate_derivative_one (Nat.succ_pos (s : ℕ))]

/-- Iterated Leibniz differentiation identity for multiplication by $X$:
$\frac{d^{r+1}}{dX^{r+1}}(X p) = (r + 1) \frac{d^r p}{dX^r} + X \frac{d^{r+1} p}{dX^{r+1}}$. -/
theorem iterate_derivative_succ_X_mul (r : ℕ) (p : R[X]) :
    Polynomial.derivative^[r + 1] (Polynomial.X * p) =
      (r + 1) • Polynomial.derivative^[r] p + Polynomial.X * Polynomial.derivative^[r + 1] p := by
  rw [mul_comm Polynomial.X p, Polynomial.iterate_derivative_mul_X (n := r + 1),
    Nat.add_sub_cancel, mul_comm _ Polynomial.X, add_comm]

/-- Intertwining relation: applying `confluentKrylovOp x ℓ` to `confluentEvalVec x ℓ p` evaluates
$X p(X)$ and its derivatives up to order $\ell$. -/
@[simp, grind =] theorem confluentKrylovOp_mulVec_confluentEvalVec {m : ℕ} (x : Fin m → R)
    (ℓ : ℕ) (p : R[X]) :
    confluentKrylovOp x ℓ *ᵥ confluentEvalVec x ℓ p =
      confluentEvalVec x ℓ (Polynomial.X * p) := by
  ext ⟨r, i⟩; cases r using Fin.cases with
  | zero => simp
  | succ s =>
    simp only [confluentKrylovOp_mulVec_succ, confluentEvalVec_apply, Fin.val_castSucc,
      Fin.val_succ, iterate_derivative_succ_X_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_one,
      Polynomial.eval_X]

/-- Iterates of `confluentKrylovOp x ℓ` on `confluentInitVec m ℓ` evaluate $X^k$ and its
derivatives up to order $\ell$. -/
theorem confluentKrylovOp_pow_mulVec_confluentInitVec {m : ℕ} (x : Fin m → R) (ℓ k : ℕ) :
    (confluentKrylovOp x ℓ ^ k) *ᵥ confluentInitVec m ℓ =
      confluentEvalVec x ℓ (Polynomial.X ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, confluentKrylovOp_mulVec_confluentEvalVec,
      ← pow_succ']

/-- The $(k + 1)$-th column ($k : \mathrm{Fin}\,(n + 1)$) of $[V; V_{(1)}; \dots; V_{(\ell)}]$
equals $M_\ell(X)^k (e; 0; \dots; 0)$. -/
theorem confluentVandermonde_col_eq_pow_mulVec {m n ℓ : ℕ} (x : Fin m → R) (k : Fin (n + 1)) :
    (fun p ↦ confluentVandermonde x n ℓ p k) =
      (confluentKrylovOp x ℓ ^ (k : ℕ)) *ᵥ confluentInitVec m ℓ := by
  rw [confluentKrylovOp_pow_mulVec_confluentInitVec]; rfl

/-- Entrywise Krylov column identity: the $(p, k)$-entry of $[V; V_{(1)}; \dots; V_{(\ell)}]$
equals $(M_\ell(X)^k (e; 0; \dots; 0))_p$. -/
theorem confluentVandermonde_apply_eq_pow_mulVec {m n ℓ : ℕ} (x : Fin m → R)
    (p : Fin (ℓ + 1) × Fin m) (k : Fin (n + 1)) :
    confluentVandermonde x n ℓ p k =
      ((confluentKrylovOp x ℓ ^ (k : ℕ)) *ᵥ confluentInitVec m ℓ) p :=
  congr_fun (confluentVandermonde_col_eq_pow_mulVec x k) p

/-- Closed-form entry formula for all matrix powers $M_\ell(X)^k$: the $((r, i), (s, j))$-entry is
$r^{\underline{r - s}} \binom{k}{r - s} x_i^{k - (r - s)}$ when $i = j$ and $s \le r$, and $0$
otherwise. -/
theorem confluentKrylovOp_pow_apply {m : ℕ} (x : Fin m → R) (ℓ k : ℕ) (r s : Fin (ℓ + 1))
    (i j : Fin m) :
    (confluentKrylovOp x ℓ ^ k) (r, i) (s, j) =
      if i = j ∧ (s : ℕ) ≤ (r : ℕ) then
        (Nat.descFactorial (r : ℕ) ((r : ℕ) - (s : ℕ)) *
          Nat.choose k ((r : ℕ) - (s : ℕ)) : R) * x i ^ (k - ((r : ℕ) - (s : ℕ)))
      else 0 := by
  induction k generalizing r with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rcases lt_trichotomy (s : ℕ) (r : ℕ) with hlt | heq | hgt
      · simp [show (r, i) ≠ (s, i) from fun h ↦ (Fin.ne_of_gt hlt) (Prod.mk.inj h).1, hlt.le,
          Nat.choose_eq_zero_of_lt (Nat.sub_pos_of_lt hlt)]
      · cases Fin.ext heq.symm; simp
      · simp [show (r, i) ≠ (s, i) from fun h ↦ (Fin.ne_of_lt hgt) (Prod.mk.inj h).1,
          Nat.not_le_of_gt hgt]
    · simp [show (r, i) ≠ (s, j) from fun h ↦ hij (Prod.mk.inj h).2, hij]
  | succ k ih =>
    have hcol : ∀ (M : Matrix (Fin (ℓ + 1) × Fin m) (Fin (ℓ + 1) × Fin m) R) p,
        M p (s, j) = (M *ᵥ Pi.single (s, j) 1) p := fun M p ↦ by simp [Matrix.mulVec_single]
    rw [hcol (confluentKrylovOp x ℓ ^ (k + 1)) (r, i), pow_succ', ← Matrix.mulVec_mulVec]
    cases r using Fin.cases with
    | zero =>
      rw [confluentKrylovOp_mulVec_zero, ← hcol (confluentKrylovOp x ℓ ^ k) (0, i), ih 0]
      split_ifs with h
      · rcases h with ⟨rfl, hs0⟩
        have hs_eq : s = 0 := Fin.ext (Nat.eq_zero_of_le_zero hs0)
        subst hs_eq; simp [pow_succ']
      · exact mul_zero _
    | succ t =>
      rw [confluentKrylovOp_mulVec_succ, ← hcol (confluentKrylovOp x ℓ ^ k) (t.castSucc, i),
        ← hcol (confluentKrylovOp x ℓ ^ k) (t.succ, i), ih t.castSucc, ih t.succ]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hij : i = j
      · subst hij; simp only [true_and]
        rcases lt_trichotomy (s : ℕ) ((t : ℕ) + 1) with hlt | heq | hgt
        · have hle_t : (s : ℕ) ≤ (t : ℕ) := Nat.lt_succ_iff.mp hlt
          simp only [hle_t, hlt.le, ↓reduceIte, Nat.succ_sub hle_t]
          set d := (t : ℕ) - (s : ℕ)
          have hpow : (k.choose (d + 1) : R) * (x i * x i ^ (k - (d + 1))) =
              (k.choose (d + 1) : R) * x i ^ (k - d) := by
            rcases lt_or_ge k (d + 1) with hkd | hdk
            · simp [Nat.choose_eq_zero_of_lt hkd]
            · rw [← pow_succ', show k - (d + 1) + 1 = k - d by omega]
          have hdesc : ((t : ℕ) + 1 : R) * ((t : ℕ).descFactorial d : R) =
              (((t : ℕ) + 1).descFactorial (d + 1) : R) := by
            rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul, Nat.succ_descFactorial_succ]
          rw [Nat.succ_sub_succ_eq_sub k d, Nat.choose_succ_succ k d]; push_cast
          calc
            ((t : ℕ) + 1 : R) * (((t : ℕ).descFactorial d : R) * (k.choose d : R) * x i ^ (k - d)) +
                x i * ((((t : ℕ) + 1).descFactorial (d + 1) : R) * (k.choose (d + 1) : R) *
                  x i ^ (k - (d + 1)))
              = (((t : ℕ) + 1 : R) * ((t : ℕ).descFactorial d : R)) * (k.choose d : R) *
                    x i ^ (k - d) + (((t : ℕ) + 1).descFactorial (d + 1) : R) *
                    ((k.choose (d + 1) : R) * (x i * x i ^ (k - (d + 1)))) := by ring
            _ = (((t : ℕ) + 1).descFactorial (d + 1) : R) *
                  ((k.choose d : R) + (k.choose (d + 1) : R)) * x i ^ (k - d) := by
                rw [hdesc, hpow]; ring
        · simp [heq, pow_succ']
        · simp [show ¬ (s : ℕ) ≤ (t : ℕ) by omega, Nat.not_le_of_gt hgt]
      · simp [hij]

/-- Order-`0` specialization: $M_0(X)$ reduces to the diagonal matrix $\mathrm{diag}(x)$. -/
theorem confluentKrylovOp_zero_apply {m : ℕ} (x : Fin m → R) (i j : Fin m) :
    confluentKrylovOp x 0 (0, i) (0, j) = Matrix.diagonal x i j := by
  simp [confluentKrylovOp_apply, Matrix.diagonal_apply]

/-- Order-`0` Krylov column identity: column $k$ of $V_{(0)}$ equals $\mathrm{diag}(x)^k e$. -/
theorem confluentVandermonde_zero_col_eq_pow_mulVec {m n : ℕ} (x : Fin m → R) (k : Fin (n + 1)) :
    (fun i ↦ vandermondeDerivMatrix x n 0 i k) = (Matrix.diagonal x ^ (k : ℕ)) *ᵥ fun _ ↦ 1 := by
  ext i; simp [Matrix.diagonal_pow, Matrix.mulVec_diagonal]

/-- Order-`1` Krylov column identity for the Hermite matrix $[V; V_{'}]$. -/
theorem confluentVandermonde_one_col_eq_pow_mulVec {m n : ℕ} (x : Fin m → R) (k : Fin (n + 1))
    (i : Fin m) :
    ((confluentKrylovOp x 1 ^ (k : ℕ)) *ᵥ confluentInitVec m 1) (0, i) = x i ^ (k : ℕ) ∧
      ((confluentKrylovOp x 1 ^ (k : ℕ)) *ᵥ confluentInitVec m 1) (1, i) =
        (k : R) * x i ^ ((k : ℕ) - 1) := by
  rw [← confluentVandermonde_col_eq_pow_mulVec (n := n)]
  refine ⟨by simp, ?_⟩
  change vandermondeDerivMatrix x n 1 i k = _
  rw [vandermondeDerivMatrix_apply_eq_descFactorial, Nat.descFactorial_one]

/-- Order-`2` Krylov column identity for $[V; V_{'}; V_{''}]$. -/
theorem confluentVandermonde_two_col_eq_pow_mulVec {m n : ℕ} (x : Fin m → R) (k : Fin (n + 1))
    (i : Fin m) :
    ((confluentKrylovOp x 2 ^ (k : ℕ)) *ᵥ confluentInitVec m 2) (2, i) =
      (((k : ℕ) * ((k : ℕ) - 1) : ℕ) : R) * x i ^ ((k : ℕ) - 2) := by
  rw [← confluentVandermonde_col_eq_pow_mulVec (n := n)]
  change vandermondeDerivMatrix x n 2 i k = _
  rw [vandermondeDerivMatrix_apply_eq_descFactorial, Nat.descFactorial_succ,
    Nat.descFactorial_one, mul_comm ((k : ℕ) - 1) (k : ℕ)]

/-- Polynomial Krylov evaluation identity: $p(M_\ell(X)) (e; 0; \dots; 0)$ evaluates $p$ and its
derivatives up to order $\ell$ on $x$. -/
@[simp, grind =] theorem aeval_confluentKrylovOp_mulVec_confluentInitVec {m : ℕ} (x : Fin m → R)
    (ℓ : ℕ) (p : R[X]) :
    (Polynomial.aeval (confluentKrylovOp x ℓ) p) *ᵥ confluentInitVec m ℓ =
      confluentEvalVec x ℓ p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_mulVec, hp, hq, confluentEvalVec_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, confluentKrylovOp_pow_mulVec_confluentInitVec,
      ← Polynomial.C_mul_X_pow_eq_monomial, confluentEvalVec_C_mul]

/-- The column space of `confluentVandermonde x n ℓ` equals the order-$(n + 1)$ Krylov subspace
generated by `confluentKrylovOp x ℓ` and `confluentInitVec m ℓ`. -/
theorem range_mulVecLin_confluentVandermonde_eq_krylovSubspace {m : ℕ} (x : Fin m → R)
    (n ℓ : ℕ) :
    LinearMap.range (confluentVandermonde x n ℓ).mulVecLin =
      Module.End.krylovSubspace (confluentKrylovOp x ℓ).mulVecLin
        (confluentInitVec m ℓ) (n + 1) := by
  have hpow : ∀ k : ℕ, ((confluentKrylovOp x ℓ).mulVecLin ^ k) (confluentInitVec m ℓ) =
      (confluentKrylovOp x ℓ ^ k) *ᵥ confluentInitVec m ℓ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']; change (confluentKrylovOp x ℓ) *ᵥ _ = _
      rw [ih, pow_succ', Matrix.mulVec_mulVec]
  rw [Matrix.range_mulVecLin, Module.End.krylovSubspace_def]
  congr 1; ext v
  simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, k.2, ?_⟩, fun ⟨j, hj, hv⟩ ↦ ⟨⟨j, hj⟩, ?_⟩⟩
  · rw [hpow, ← confluentVandermonde_col_eq_pow_mulVec (n := n)]; exact hk
  · rw [← hv, hpow]; exact confluentVandermonde_col_eq_pow_mulVec (n := n) x ⟨j, hj⟩

end KrylovOp

section KrylovRank
variable {K : Type*} [Field K] [CharZero K]

/-- Over a characteristic-zero field, if $p^{(r)}(a) = 0$ for every $0 \le r \le \ell$, then
$(X - a)^{\ell + 1} \mid p$. -/
theorem pow_X_sub_C_dvd_of_eval_iterate_derivative_eq_zero {p : K[X]} {a : K} {ℓ : ℕ}
    (h : ∀ r ≤ ℓ, (Polynomial.derivative^[r] p).eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ (ℓ + 1) ∣ p := by
  induction ℓ with
  | zero => rw [pow_one, Polynomial.dvd_iff_isRoot]; exact h 0 le_rfl
  | succ ℓ ih =>
    obtain ⟨q, rfl⟩ := ih fun r hr ↦ h r (Nat.le_succ_of_le hr)
    have htop := h (ℓ + 1) le_rfl
    have hsub_eq : Polynomial.X - Polynomial.C a = Polynomial.X + Polynomial.C (-a) := by
      rw [map_neg, sub_eq_add_neg]
    rw [hsub_eq, Polynomial.iterate_derivative_mul, Polynomial.eval_finsetSum] at htop
    rw [Finset.sum_eq_single 0] at htop
    · simp only [Nat.choose_zero_right, Nat.sub_zero, one_smul, Function.iterate_zero_apply,
        Polynomial.iterate_derivative_X_add_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero,
        nsmul_eq_mul, mul_one, Polynomial.eval_mul, Polynomial.eval_natCast] at htop
      have hfac_ne : ((ℓ + 1).factorial : K) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ + 1))
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp htop).resolve_left hfac_ne)
      exact ⟨r, by rw [hr]; ring⟩
    · intro k hk hk0
      have hk_le : k ≤ ℓ + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      rw [Polynomial.iterate_derivative_X_add_pow, show ℓ + 1 - (ℓ + 1 - k) = k by omega]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, zero_pow hk_pos.ne']
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos (ℓ + 1))) h0

/-- Full column rank criterion for `confluentVandermonde`: over a characteristic-zero field, if
$n + 1 \le (\ell + 1) \cdot |\{x_0, \dots, x_{m-1}\}|$, then `(confluentVandermonde x n ℓ).mulVec`
is injective. -/
theorem mulVec_confluentVandermonde_injective [DecidableEq K] {m n ℓ : ℕ} {x : Fin m → K}
    (hcard : n + 1 ≤ (ℓ + 1) * (Finset.univ.image x).card) :
    Function.Injective (confluentVandermonde x n ℓ).mulVec := by
  change Function.Injective (confluentVandermonde x n ℓ).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    confluentVandermonde_mulVec_eq_confluentEvalVec] at hc
  set p : K[X] := (polyCoeffEquiv K n c : K[X])
  set S : Finset K := Finset.univ.image x
  have hdvd_each : ∀ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (ℓ + 1) ∣ p := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, -, rfl⟩
    refine pow_X_sub_C_dvd_of_eval_iterate_derivative_eq_zero fun r hr ↦ ?_
    simpa [confluentEvalVec_apply] using congr_fun hc (⟨r, Nat.lt_succ_of_le hr⟩, i)
  have hdvd_prod : (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (ℓ + 1)) ∣ p :=
    Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦
        (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow)
      hdvd_each
  have hdeg_prod :
      (∏ a ∈ S, (Polynomial.X - Polynomial.C a) ^ (ℓ + 1)).natDegree = (ℓ + 1) * S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ ↦ (Polynomial.monic_X_sub_C a).pow (ℓ + 1)]
    simp [mul_comm]
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hle1 : (ℓ + 1) * S.card ≤ p.natDegree :=
      hdeg_prod ▸ Polynomial.natDegree_le_of_dvd hdvd_prod hp_ne
    have hle2 : p.natDegree ≤ n :=
      Polynomial.natDegree_le_iff_degree_le.mpr
        (Polynomial.mem_degreeLE.mp (polyCoeffEquiv K n c).2)
    omega
  rw [← polyCoeffVec_polyCoeffEquiv c]; ext k; simp [p, hp_zero]

/-- Specialization of `mulVec_confluentVandermonde_injective` to pairwise distinct nodes. -/
theorem mulVec_confluentVandermonde_injective_of_injective {m n ℓ : ℕ} {x : Fin m → K}
    (hx : Function.Injective x) (hm : n + 1 ≤ (ℓ + 1) * m) :
    Function.Injective (confluentVandermonde x n ℓ).mulVec := by
  classical
  refine mulVec_confluentVandermonde_injective ?_
  rwa [Finset.card_image_of_injective _ hx, Finset.card_fin]

end KrylovRank

section KrylovEuclidean
variable {𝕜 : Type*} [RCLike 𝕜]

/-- Euclidean column-space identification:
`LinearMap.range (confluentVandermonde x n ℓ).toEuclideanLin` equals the order-$(n + 1)$ Krylov
subspace on `EuclideanSpace 𝕜 (Fin (ℓ + 1) × Fin m)`. -/
theorem range_toEuclideanLin_confluentVandermonde_eq_krylovSubspace {m : ℕ} (x : Fin m → 𝕜)
    (n ℓ : ℕ) :
    LinearMap.range (confluentVandermonde x n ℓ).toEuclideanLin =
      Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
        (WithLp.toLp 2 (confluentInitVec m ℓ)) (n + 1) := by
  let e : (Fin (ℓ + 1) × Fin m → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (ℓ + 1) × Fin m) :=
    (WithLp.linearEquiv 2 𝕜 (Fin (ℓ + 1) × Fin m → 𝕜)).symm
  let eCol : (Fin (n + 1) → 𝕜) ≃ₗ[𝕜] EuclideanSpace 𝕜 (Fin (n + 1)) :=
    (WithLp.linearEquiv 2 𝕜 (Fin (n + 1) → 𝕜)).symm
  have hrange : LinearMap.range (confluentVandermonde x n ℓ).toEuclideanLin =
      (LinearMap.range (confluentVandermonde x n ℓ).mulVecLin).map e.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨_, ⟨eCol.symm u, rfl⟩, hu⟩, fun ⟨_, ⟨c, rfl⟩, hy⟩ ↦ ⟨eCol c, hy⟩⟩
  have hpow : ∀ j : ℕ, e (((confluentKrylovOp x ℓ).mulVecLin ^ j) (confluentInitVec m ℓ)) =
      ((confluentKrylovOp x ℓ).toEuclideanLin ^ j) (WithLp.toLp 2 (confluentInitVec m ℓ)) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', pow_succ']
      change e ((confluentKrylovOp x ℓ).mulVecLin _) = (confluentKrylovOp x ℓ).toEuclideanLin _
      rw [← ih]; rfl
  rw [hrange, range_mulVecLin_confluentVandermonde_eq_krylovSubspace,
    Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp,
    Module.End.krylovSubspace_def]
  congr 2; exact funext hpow

/-- Non-breakdown criterion for confluent Arnoldi: if $n + 1 \le (\ell + 1) \cdot
|\{x_0, \dots, x_{m-1}\}|$, then the order-$(n + 1)$ Euclidean Krylov subspace has full dimension
$n + 1$. -/
theorem finrank_krylovSubspace_confluentKrylovOp [DecidableEq 𝕜] {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hcard : n + 1 ≤ (ℓ + 1) * (Finset.univ.image x).card) :
    Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (WithLp.toLp 2 (confluentInitVec m ℓ)) (n + 1)) = n + 1 := by
  rw [← range_toEuclideanLin_confluentVandermonde_eq_krylovSubspace]
  have hinj : Function.Injective (confluentVandermonde x n ℓ).toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2 <|
      mulVec_confluentVandermonde_injective hcard (congr_arg (WithLp.ofLp (p := 2)) huv)
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]

/-- Specialization of `finrank_krylovSubspace_confluentKrylovOp` to pairwise distinct nodes. -/
theorem finrank_krylovSubspace_confluentKrylovOp_of_injective {m n ℓ : ℕ} {x : Fin m → 𝕜}
    (hx : Function.Injective x) (hm : n + 1 ≤ (ℓ + 1) * m) :
    Module.finrank 𝕜 (Module.End.krylovSubspace (confluentKrylovOp x ℓ).toEuclideanLin
      (WithLp.toLp 2 (confluentInitVec m ℓ)) (n + 1)) = n + 1 := by
  classical
  refine finrank_krylovSubspace_confluentKrylovOp ?_
  rwa [Finset.card_image_of_injective _ hx, Finset.card_fin]

end KrylovEuclidean

end Papers.arxiv_2207_01852
