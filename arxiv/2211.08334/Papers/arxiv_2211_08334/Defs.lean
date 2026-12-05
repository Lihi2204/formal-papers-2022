module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Sprung, "La matrice de logarithme
   en termes de chiffres $p$-adiques (The logarithm matrix in terms of $p$-adic digits)",
   arXiv:2211.08334, https://arxiv.org/abs/2211.08334. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Logarithm Matrix Definitions, Root Matrices, and Chromatic Digit Products

This module defines the algebraic building blocks of Florian Sprung's logarithm matrix
$\mathcal{Log}_{a_p}(1+T)$ and chromatic digit representation from `arXiv:2211.08334`:
- the Hecke polynomial $X^2 - a_p X + \varepsilon p$ and its root pair $(\alpha, \beta)$;
- the root matrix $R_n = \begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix}^{-c(p)-n}
  \begin{pmatrix} -1 & -1 \\ \beta & \alpha \end{pmatrix}$ with $c(2) = 3$ and $c(p) = 2$ for
  $p \ge 3$, together with its eigenvector diagonalization, compatibility $A R_{n+1} = R_n$, and
  explicit power formula;
- the finite-stage logarithm polynomial matrix $\mathcal{Log}_{a_p}^{(n)}(X)$ built from
  cyclotomic polynomials $\Phi_{p^k}(X)$ and its evaluation at $p^k$-th roots of unity;
- the chromatic digit matrices $Y_i \in \left\{\begin{pmatrix} a_p & 1 \\ -\varepsilon & 0
  \end{pmatrix}, \begin{pmatrix} 0 & 0 \\ -\varepsilon & 0 \end{pmatrix}\right\}$ and their
  run-length factorization along runs of zero $p$-adic digits.

## Main declarations

- `Papers.«arxiv-2211.08334».heckePoly`: the Hecke polynomial $X^2 - a_p X + \varepsilon p$.
- `Papers.«arxiv-2211.08334».IsHeckeRootPair`: relation $\alpha + \beta = a_p$ and
  $\alpha \beta = \varepsilon p$.
- `Papers.«arxiv-2211.08334».rootMatrix`: the root normalization matrix $R_n$.
- `Papers.«arxiv-2211.08334».logMatrixApprox`: the finite-stage logarithm matrix
  $\mathcal{Log}_{a_p}^{(n)}(X)$.
- `Papers.«arxiv-2211.08334».chromaticMatrix`: the digit-dependent matrix $Y_i$.
- `Papers.«arxiv-2211.08334».zeroRunLengths` and
  `Papers.«arxiv-2211.08334».runLengthMatrixProduct`: run-length encoding of zero digits and its
  matrix product.

## Source correspondence

- Section 1 (`arXiv:2211.08334`, p. 1–2): Hecke polynomial, chromatic digit matrices, and zero
  run-length product.
- Section 2 (`arXiv:2211.08334`, p. 2, `\label{logarithmmatrix}`): $\mathcal{Log}_{a_p}^{(n)}$,
  $R_n$, and evaluation of $\Phi_{p^i}$ at $p^k$-th roots of unity.
- Section 4 (`arXiv:2211.08334`, p. 3, `\label{Proposition}`): chromatic digit matrices $Y_i$.

## Formalization notes

- In Section 2 (`arXiv:2211.08334`, p. 2), the explicit formula for $R_n$ omits the sign factor
  $\varepsilon^{2+n}$ (respectively $\varepsilon^{3+n}$ for $p = 2$) when $\varepsilon = -1$;
  `rootMatrix_eq_explicit` includes the exact factor $(\varepsilon / p)^{c(p)+n}$ required for
  $A R_{n+1} = R_n$.
- In Section 1 (`arXiv:2211.08334`, p. 2), the bottom-left entry of $R_n$ for odd $p$ has a
  printed exponent typo $\beta^{n+\{3+n\}}$ for $\beta^{n+3}$.
-/

public section

open Polynomial Matrix

namespace Papers.arxiv_2211_08334

/-! ### Hecke polynomial and root pairs -/

section Hecke

variable {R : Type*} [CommRing R]

/-- The Hecke polynomial $X^2 - a_p X + \varepsilon p$ at a prime $p$ with trace $a_p$ and sign
$\varepsilon = \epsilon(p)$. -/
noncomputable def heckePoly (a_p ε : R) (p : ℕ) : Polynomial R :=
  X ^ 2 - C a_p * X + C (ε * (p : R))

/-- Unfolding lemma for `heckePoly`. -/
theorem heckePoly_def (a_p ε : R) (p : ℕ) :
    heckePoly a_p ε p = X ^ 2 - C a_p * X + C (ε * (p : R)) := by
  rfl

/-- `(α, β)` is a root pair of the Hecke polynomial $X^2 - a_p X + \varepsilon p$ when
$\alpha + \beta = a_p$ and $\alpha \beta = \varepsilon p$. -/
def IsHeckeRootPair (a_p ε : R) (p : ℕ) (α β : R) : Prop :=
  α + β = a_p ∧ α * β = ε * (p : R)

/-- Unfolding lemma for `IsHeckeRootPair`. -/
@[simp]
theorem isHeckeRootPair_iff {a_p ε α β : R} {p : ℕ} :
    IsHeckeRootPair a_p ε p α β ↔ α + β = a_p ∧ α * β = ε * (p : R) := by
  rfl

/-- Symmetry of a Hecke root pair. -/
theorem IsHeckeRootPair.symm {a_p ε α β : R} {p : ℕ} (h : IsHeckeRootPair a_p ε p α β) :
    IsHeckeRootPair a_p ε p β α :=
  ⟨add_comm α β ▸ h.1, mul_comm α β ▸ h.2⟩

/-- Over a commutative ring, `heckePoly` factors as $(X - \alpha)(X - \beta)$ for any Hecke
root pair $(\alpha, \beta)$. -/
theorem IsHeckeRootPair.heckePoly_eq {a_p ε α β : R} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) :
    heckePoly a_p ε p = (X - C α) * (X - C β) := by
  rw [heckePoly_def, ← h.1, ← h.2, map_add, map_mul]
  ring

/-- The first root $\alpha$ of a Hecke root pair is a root of `heckePoly`. -/
theorem IsHeckeRootPair.eval_heckePoly_fst {a_p ε α β : R} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) :
    (heckePoly a_p ε p).eval α = 0 := by
  rw [h.heckePoly_eq]
  simp

/-- The second root $\beta$ of a Hecke root pair is a root of `heckePoly`. -/
theorem IsHeckeRootPair.eval_heckePoly_snd {a_p ε α β : R} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) :
    (heckePoly a_p ε p).eval β = 0 :=
  h.symm.eval_heckePoly_fst

end Hecke

/-! ### Core $2 \times 2$ matrices and the root matrix $R_n$ -/

section Matrices

variable {R : Type*} [CommRing R]

/-- The exponent shift $c(p)$ in the definition of $R_n$: $c(2) = 3$ and $c(p) = 2$ for
$p \neq 2$. -/
def rootMatrixShift (p : ℕ) : ℕ :=
  if p = 2 then 3 else 2

/-- Unfolding lemma for `rootMatrixShift`. -/
theorem rootMatrixShift_def (p : ℕ) : rootMatrixShift p = if p = 2 then 3 else 2 := by
  rfl

/-- For $p = 2$, `rootMatrixShift 2 = 3`. -/
@[simp]
theorem rootMatrixShift_two : rootMatrixShift 2 = 3 := by
  rfl

/-- For $p \neq 2$, `rootMatrixShift p = 2`. -/
@[simp]
theorem rootMatrixShift_of_ne_two {p : ℕ} (hp : p ≠ 2) : rootMatrixShift p = 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- The Frobenius transition matrix
$\begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix}$. -/
def frobeniusStepMatrix (a_p ε : R) (p : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a_p
    | 0, 1 => 1
    | 1, 0 => -(ε * (p : R))
    | 1, 1 => 0

@[simp]
theorem frobeniusStepMatrix_apply_zero_zero (a_p ε : R) (p : ℕ) :
    frobeniusStepMatrix a_p ε p 0 0 = a_p := by rfl

@[simp]
theorem frobeniusStepMatrix_apply_zero_one (a_p ε : R) (p : ℕ) :
    frobeniusStepMatrix a_p ε p 0 1 = 1 := by rfl

@[simp]
theorem frobeniusStepMatrix_apply_one_zero (a_p ε : R) (p : ℕ) :
    frobeniusStepMatrix a_p ε p 1 0 = -(ε * (p : R)) := by rfl

@[simp]
theorem frobeniusStepMatrix_apply_one_one (a_p ε : R) (p : ℕ) :
    frobeniusStepMatrix a_p ε p 1 1 = 0 := by rfl

/-- The zero-digit matrix $Y = \begin{pmatrix} a_p & 1 \\ -\varepsilon & 0 \end{pmatrix}$. -/
def zeroDigitMatrix (a_p ε : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a_p
    | 0, 1 => 1
    | 1, 0 => -ε
    | 1, 1 => 0

@[simp]
theorem zeroDigitMatrix_apply_zero_zero (a_p ε : R) :
    zeroDigitMatrix a_p ε 0 0 = a_p := by rfl

@[simp]
theorem zeroDigitMatrix_apply_zero_one (a_p ε : R) :
    zeroDigitMatrix a_p ε 0 1 = 1 := by rfl

@[simp]
theorem zeroDigitMatrix_apply_one_zero (a_p ε : R) :
    zeroDigitMatrix a_p ε 1 0 = -ε := by rfl

@[simp]
theorem zeroDigitMatrix_apply_one_one (a_p ε : R) :
    zeroDigitMatrix a_p ε 1 1 = 0 := by rfl

/-- The nonzero-digit matrix $Z = \begin{pmatrix} 0 & 0 \\ -\varepsilon & 0 \end{pmatrix}$. -/
def nonzeroDigitMatrix (ε : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => -ε
    | 1, 1 => 0

@[simp]
theorem nonzeroDigitMatrix_apply_zero_zero (ε : R) :
    nonzeroDigitMatrix ε 0 0 = 0 := by rfl

@[simp]
theorem nonzeroDigitMatrix_apply_zero_one (ε : R) :
    nonzeroDigitMatrix ε 0 1 = 0 := by rfl

@[simp]
theorem nonzeroDigitMatrix_apply_one_zero (ε : R) :
    nonzeroDigitMatrix ε 1 0 = -ε := by rfl

@[simp]
theorem nonzeroDigitMatrix_apply_one_one (ε : R) :
    nonzeroDigitMatrix ε 1 1 = 0 := by rfl

/-- The projection matrix $\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ selecting the second
row of `zeroDigitMatrix`. -/
def upperZeroProj : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => 1

@[simp]
theorem upperZeroProj_apply_zero_zero : (upperZeroProj : Matrix (Fin 2) (Fin 2) R) 0 0 = 0 := by rfl

@[simp]
theorem upperZeroProj_apply_zero_one : (upperZeroProj : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := by rfl

@[simp]
theorem upperZeroProj_apply_one_zero : (upperZeroProj : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := by rfl

@[simp]
theorem upperZeroProj_apply_one_one : (upperZeroProj : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by rfl

/-- Multiplying `zeroDigitMatrix` on the left by `upperZeroProj` yields `nonzeroDigitMatrix`. -/
theorem upperZeroProj_mul_zeroDigitMatrix (a_p ε : R) :
    (upperZeroProj : Matrix (Fin 2) (Fin 2) R) * zeroDigitMatrix a_p ε =
      nonzeroDigitMatrix ε := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Two consecutive nonzero-digit matrices multiply to zero: $Z^2 = 0$. -/
theorem nonzeroDigitMatrix_sq (ε : R) :
    nonzeroDigitMatrix ε * nonzeroDigitMatrix ε = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The eigenvector matrix $\begin{pmatrix} -1 & -1 \\ \beta & \alpha \end{pmatrix}$. -/
def eigMatrix (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -1
    | 0, 1 => -1
    | 1, 0 => β
    | 1, 1 => α

@[simp]
theorem eigMatrix_apply_zero_zero (α β : R) : eigMatrix α β 0 0 = -1 := by rfl

@[simp]
theorem eigMatrix_apply_zero_one (α β : R) : eigMatrix α β 0 1 = -1 := by rfl

@[simp]
theorem eigMatrix_apply_one_zero (α β : R) : eigMatrix α β 1 0 = β := by rfl

@[simp]
theorem eigMatrix_apply_one_one (α β : R) : eigMatrix α β 1 1 = α := by rfl

/-- The diagonal matrix $\begin{pmatrix} \alpha & 0 \\ 0 & \beta \end{pmatrix}$. -/
def diagMatrix (α β : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => β

@[simp]
theorem diagMatrix_apply_zero_zero (α β : R) : diagMatrix α β 0 0 = α := by rfl

@[simp]
theorem diagMatrix_apply_zero_one (α β : R) : diagMatrix α β 0 1 = 0 := by rfl

@[simp]
theorem diagMatrix_apply_one_zero (α β : R) : diagMatrix α β 1 0 = 0 := by rfl

@[simp]
theorem diagMatrix_apply_one_one (α β : R) : diagMatrix α β 1 1 = β := by rfl

/-- The columns of `eigMatrix α β` are eigenvectors of `frobeniusStepMatrix a_p ε p` with
eigenvalues $\alpha$ and $\beta$. -/
theorem frobeniusStepMatrix_mul_eigMatrix {a_p ε α β : R} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) :
    frobeniusStepMatrix a_p ε p * eigMatrix α β = eigMatrix α β * diagMatrix α β := by
  obtain ⟨hsum, hprod⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hsum
  · linear_combination hsum
  · linear_combination -hprod
  · linear_combination -hprod

/-- Determinant of `frobeniusStepMatrix a_p ε p` is $\varepsilon p$. -/
theorem det_frobeniusStepMatrix (a_p ε : R) (p : ℕ) :
    (frobeniusStepMatrix a_p ε p).det = ε * (p : R) := by
  simp [Matrix.det_fin_two]

/-- Determinant of `eigMatrix α β` is $\beta - \alpha$. -/
theorem det_eigMatrix (α β : R) :
    (eigMatrix α β).det = β - α := by
  simp [Matrix.det_fin_two]
  ring

end Matrices

/-! ### Root matrix $R_n$ over a field -/

section RootMatrix

variable {K : Type*} [Field K]

/-- The root matrix $R_n = \begin{pmatrix} a_p & 1 \\ -\varepsilon p & 0 \end{pmatrix}^{-c(p)-n}
\begin{pmatrix} -1 & -1 \\ \beta & \alpha \end{pmatrix}$. -/
noncomputable def rootMatrix (a_p ε α β : K) (p n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  (frobeniusStepMatrix a_p ε p)⁻¹ ^ (rootMatrixShift p + n) * eigMatrix α β

/-- Unfolding lemma for `rootMatrix`. -/
theorem rootMatrix_def (a_p ε α β : K) (p n : ℕ) :
    rootMatrix a_p ε α β p n =
      (frobeniusStepMatrix a_p ε p)⁻¹ ^ (rootMatrixShift p + n) * eigMatrix α β := by
  rfl

/-- Invertibility of `frobeniusStepMatrix a_p ε p` over a field when $\varepsilon p \neq 0$. -/
theorem isUnit_frobeniusStepMatrix {a_p ε : K} {p : ℕ} (hεp : ε * (p : K) ≠ 0) :
    IsUnit (frobeniusStepMatrix a_p ε p) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_frobeniusStepMatrix]
  exact hεp.isUnit

/-- Left inverse property of `frobeniusStepMatrix a_p ε p`. -/
theorem frobeniusStepMatrix_mul_inv {a_p ε : K} {p : ℕ} (hεp : ε * (p : K) ≠ 0) :
    frobeniusStepMatrix a_p ε p * (frobeniusStepMatrix a_p ε p)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (det_frobeniusStepMatrix a_p ε p ▸ hεp.isUnit)

/-- Right inverse property of `frobeniusStepMatrix a_p ε p`. -/
theorem inv_mul_frobeniusStepMatrix {a_p ε : K} {p : ℕ} (hεp : ε * (p : K) ≠ 0) :
    (frobeniusStepMatrix a_p ε p)⁻¹ * frobeniusStepMatrix a_p ε p = 1 :=
  Matrix.nonsing_inv_mul _ (det_frobeniusStepMatrix a_p ε p ▸ hεp.isUnit)

/-- Compatibility of the root matrices under one Frobenius step: $A \cdot R_{n+1} = R_n$. -/
theorem frobeniusStepMatrix_mul_rootMatrix_succ {a_p ε : K} {p : ℕ} (α β : K) (n : ℕ)
    (hεp : ε * (p : K) ≠ 0) :
    frobeniusStepMatrix a_p ε p * rootMatrix a_p ε α β p (n + 1) =
      rootMatrix a_p ε α β p n := by
  rw [rootMatrix_def, rootMatrix_def, ← Nat.add_assoc, pow_succ', ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, frobeniusStepMatrix_mul_inv hεp, Matrix.one_mul]

/-- Eigenvector action of `(frobeniusStepMatrix a_p ε p)⁻¹` on `eigMatrix α β`. -/
theorem inv_frobeniusStepMatrix_mul_eigMatrix {a_p ε α β : K} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) (hεp : ε * (p : K) ≠ 0) :
    (frobeniusStepMatrix a_p ε p)⁻¹ * eigMatrix α β = eigMatrix α β * diagMatrix α⁻¹ β⁻¹ := by
  have hα : α ≠ 0 := by
    intro h0
    have := h.2
    rw [h0, zero_mul] at this
    exact hεp this.symm
  have hβ : β ≠ 0 := by
    intro h0
    have := h.2
    rw [h0, mul_zero] at this
    exact hεp this.symm
  have hdiag : diagMatrix α β * diagMatrix α⁻¹ β⁻¹ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagMatrix, Matrix.mul_apply, Fin.sum_univ_two, hα, hβ]
  calc (frobeniusStepMatrix a_p ε p)⁻¹ * eigMatrix α β
      = (frobeniusStepMatrix a_p ε p)⁻¹ * (eigMatrix α β * 1) := by rw [Matrix.mul_one]
    _ = (frobeniusStepMatrix a_p ε p)⁻¹ *
          (eigMatrix α β * (diagMatrix α β * diagMatrix α⁻¹ β⁻¹)) := by rw [hdiag]
    _ = (frobeniusStepMatrix a_p ε p)⁻¹ *
          ((eigMatrix α β * diagMatrix α β) * diagMatrix α⁻¹ β⁻¹) := by rw [Matrix.mul_assoc]
    _ = (frobeniusStepMatrix a_p ε p)⁻¹ *
          ((frobeniusStepMatrix a_p ε p * eigMatrix α β) * diagMatrix α⁻¹ β⁻¹) := by
        rw [frobeniusStepMatrix_mul_eigMatrix h]
    _ = ((frobeniusStepMatrix a_p ε p)⁻¹ * frobeniusStepMatrix a_p ε p) *
          (eigMatrix α β * diagMatrix α⁻¹ β⁻¹) := by simp [Matrix.mul_assoc]
    _ = eigMatrix α β * diagMatrix α⁻¹ β⁻¹ := by
        rw [inv_mul_frobeniusStepMatrix hεp, Matrix.one_mul]

/-- Iterated action of `(frobeniusStepMatrix a_p ε p)⁻¹ ^ k` on `eigMatrix α β`. -/
theorem inv_frobeniusStepMatrix_pow_mul_eigMatrix {a_p ε α β : K} {p : ℕ}
    (h : IsHeckeRootPair a_p ε p α β) (hεp : ε * (p : K) ≠ 0) (k : ℕ) :
    (frobeniusStepMatrix a_p ε p)⁻¹ ^ k * eigMatrix α β =
      eigMatrix α β * diagMatrix (α⁻¹ ^ k) (β⁻¹ ^ k) := by
  induction k with
  | zero =>
    have hone : diagMatrix (1 : K) 1 = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagMatrix]
    simp [hone]
  | succ k ih =>
    have hdiag_mul : diagMatrix α⁻¹ β⁻¹ * diagMatrix (α⁻¹ ^ k) (β⁻¹ ^ k) =
        diagMatrix (α⁻¹ ^ (k + 1)) (β⁻¹ ^ (k + 1)) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [diagMatrix, Matrix.mul_apply, Fin.sum_univ_two, pow_succ']
    rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc,
      inv_frobeniusStepMatrix_mul_eigMatrix h hεp, Matrix.mul_assoc, hdiag_mul]

/-- Explicit closed form of the root matrix $R_n$:
$$R_n = \frac{\varepsilon^{c(p)+n}}{p^{c(p)+n}}
\begin{pmatrix} -\beta^{c(p)+n} & -\alpha^{c(p)+n} \\
\beta^{c(p)+n+1} & \alpha^{c(p)+n+1} \end{pmatrix}.$$ -/
theorem rootMatrix_eq_explicit {a_p ε α β : K} {p : ℕ} (n : ℕ)
    (h : IsHeckeRootPair a_p ε p α β) (hε : ε ^ 2 = 1) (hp : (p : K) ≠ 0) :
    rootMatrix a_p ε α β p n =
      ((ε / (p : K)) ^ (rootMatrixShift p + n)) •
        (Matrix.of fun i j ↦ match i, j with
          | (0 : Fin 2), (0 : Fin 2) => -(β ^ (rootMatrixShift p + n))
          | (0 : Fin 2), (1 : Fin 2) => -(α ^ (rootMatrixShift p + n))
          | (1 : Fin 2), (0 : Fin 2) => β ^ (rootMatrixShift p + n + 1)
          | (1 : Fin 2), (1 : Fin 2) => α ^ (rootMatrixShift p + n + 1)) := by
  have hε0 : ε ≠ 0 := by
    intro h0
    rw [h0] at hε
    norm_num at hε
  have hεp : ε * (p : K) ≠ 0 := mul_ne_zero hε0 hp
  have hα : α ≠ 0 := by
    intro h0; have := h.2; rw [h0, zero_mul] at this; exact hεp this.symm
  have hβ : β ≠ 0 := by
    intro h0; have := h.2; rw [h0, mul_zero] at this; exact hεp this.symm
  have hα_inv : α⁻¹ = (ε / (p : K)) * β := by
    apply inv_eq_of_mul_eq_one_right
    calc α * ((ε / (p : K)) * β) = (α * β) * (ε / (p : K)) := by ring
      _ = (ε * (p : K)) * (ε / (p : K)) := by rw [h.2]
      _ = ε ^ 2 * ((p : K) / (p : K)) := by ring
      _ = 1 := by rw [hε, div_self hp, mul_one]
  have hβ_inv : β⁻¹ = (ε / (p : K)) * α := by
    apply inv_eq_of_mul_eq_one_right
    calc β * ((ε / (p : K)) * α) = (α * β) * (ε / (p : K)) := by ring
      _ = (ε * (p : K)) * (ε / (p : K)) := by rw [h.2]
      _ = ε ^ 2 * ((p : K) / (p : K)) := by ring
      _ = 1 := by rw [hε, div_self hp, mul_one]
  rw [rootMatrix_def, inv_frobeniusStepMatrix_pow_mul_eigMatrix h hεp]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, eigMatrix, diagMatrix, hα_inv, hβ_inv,
      mul_pow, pow_succ] <;>
    ring

/-- The root matrix $R_n$ is invertible over a field whenever $\alpha \neq \beta$ and
$\varepsilon p \neq 0$. -/
theorem isUnit_rootMatrix {a_p ε α β : K} {p : ℕ} (n : ℕ)
    (hεp : ε * (p : K) ≠ 0) (hαβ : α ≠ β) :
    IsUnit (rootMatrix a_p ε α β p n) := by
  rw [rootMatrix_def]
  have hinv : IsUnit (frobeniusStepMatrix a_p ε p)⁻¹ :=
    ⟨⟨(frobeniusStepMatrix a_p ε p)⁻¹, frobeniusStepMatrix a_p ε p,
      inv_mul_frobeniusStepMatrix hεp, frobeniusStepMatrix_mul_inv hεp⟩, rfl⟩
  refine IsUnit.mul (hinv.pow _) ?_
  rw [Matrix.isUnit_iff_isUnit_det, det_eigMatrix]
  exact (sub_ne_zero.mpr hαβ.symm).isUnit

end RootMatrix

/-! ### Cyclotomic factor matrices and finite-stage logarithm matrices -/

section CyclotomicFactors

variable {R : Type*} [CommRing R]

/-- The $k$-th cyclotomic factor matrix $\begin{pmatrix} a_p & 1 \\
-\varepsilon \Phi_{p^k}(X) & 0 \end{pmatrix}$ over $R[X]$. -/
noncomputable def cyclotomicStepMatrix (a_p ε : R) (p k : ℕ) : Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => C a_p
    | 0, 1 => 1
    | 1, 0 => -(C ε * Polynomial.cyclotomic (p ^ k) R)
    | 1, 1 => 0

@[simp]
theorem cyclotomicStepMatrix_apply_zero_zero (a_p ε : R) (p k : ℕ) :
    cyclotomicStepMatrix a_p ε p k 0 0 = C a_p := by rfl

@[simp]
theorem cyclotomicStepMatrix_apply_zero_one (a_p ε : R) (p k : ℕ) :
    cyclotomicStepMatrix a_p ε p k 0 1 = 1 := by rfl

@[simp]
theorem cyclotomicStepMatrix_apply_one_zero (a_p ε : R) (p k : ℕ) :
    cyclotomicStepMatrix a_p ε p k 1 0 = -(C ε * Polynomial.cyclotomic (p ^ k) R) := by rfl

@[simp]
theorem cyclotomicStepMatrix_apply_one_one (a_p ε : R) (p k : ℕ) :
    cyclotomicStepMatrix a_p ε p k 1 1 = 0 := by rfl

/-- Diagonal cyclotomic factor $\phi_k(X) = \begin{pmatrix} 1 & 0 \\
0 & \Phi_{p^k}(X) \end{pmatrix}$ over $R[X]$. -/
noncomputable def cyclotomicDiagMatrix (p k : ℕ) : Matrix (Fin 2) (Fin 2) R[X] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Polynomial.cyclotomic (p ^ k) R

@[simp]
theorem cyclotomicDiagMatrix_apply_zero_zero (p k : ℕ) :
    (cyclotomicDiagMatrix p k : Matrix (Fin 2) (Fin 2) R[X]) 0 0 = 1 := by rfl

@[simp]
theorem cyclotomicDiagMatrix_apply_zero_one (p k : ℕ) :
    (cyclotomicDiagMatrix p k : Matrix (Fin 2) (Fin 2) R[X]) 0 1 = 0 := by rfl

@[simp]
theorem cyclotomicDiagMatrix_apply_one_zero (p k : ℕ) :
    (cyclotomicDiagMatrix p k : Matrix (Fin 2) (Fin 2) R[X]) 1 0 = 0 := by rfl

@[simp]
theorem cyclotomicDiagMatrix_apply_one_one (p k : ℕ) :
    (cyclotomicDiagMatrix p k : Matrix (Fin 2) (Fin 2) R[X]) 1 1 =
      Polynomial.cyclotomic (p ^ k) R := by rfl

/-- Factorization $\phi_k(X) Y = \begin{pmatrix} a_p & 1 \\
-\varepsilon \Phi_{p^k}(X) & 0 \end{pmatrix}$. -/
theorem cyclotomicDiagMatrix_mul_zeroDigitMatrix (a_p ε : R) (p k : ℕ) :
    cyclotomicDiagMatrix p k * (zeroDigitMatrix a_p ε).map C =
      cyclotomicStepMatrix a_p ε p k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Evaluation of $\Phi_{p^m}(X)$ at any $p^k$-th root of unity $\zeta$ with $k < m$ equals
$p$. -/
theorem eval_cyclotomic_prime_pow_of_pow_eq_one {p : ℕ} [hp : Fact p.Prime] {ζ : R}
    {k m : ℕ} (hζ : ζ ^ (p ^ k) = 1) (hkm : k < m) :
    (Polynomial.cyclotomic (p ^ m) R).eval ζ = (p : R) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hkm
  have hpow : p ^ (k + r) = p ^ k * p ^ r := pow_add p k r
  have hexp : k + r + 1 = (k + r) + 1 := rfl
  rw [hexp, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, Polynomial.eval_finsetSum]
  simp [hpow, pow_mul, hζ]

/-- Evaluating `cyclotomicStepMatrix a_p ε p m` at a $p^k$-th root of unity $\zeta$ with
$k < m$ gives the constant Frobenius matrix `frobeniusStepMatrix a_p ε p`. -/
theorem eval_cyclotomicStepMatrix_of_pow_eq_one {p : ℕ} [Fact p.Prime] (a_p ε : R)
    {ζ : R} {k m : ℕ} (hζ : ζ ^ (p ^ k) = 1) (hkm : k < m) :
    (cyclotomicStepMatrix a_p ε p m).map (Polynomial.eval ζ) =
      frobeniusStepMatrix a_p ε p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eval_cyclotomic_prime_pow_of_pow_eq_one hζ hkm]

end CyclotomicFactors

section LogApprox

variable {K : Type*} [Field K]

/-- The $n$-th finite-stage logarithm polynomial matrix $\mathcal{Log}_{a_p}^{(n)}(X) =
\left(\prod_{i=0}^{n-1} \begin{pmatrix} a_p & 1 \\ -\varepsilon \Phi_{p^{i+1}}(X) & 0
\end{pmatrix}\right) R_n$. -/
noncomputable def logMatrixApprox (a_p ε α β : K) (p n : ℕ) : Matrix (Fin 2) (Fin 2) K[X] :=
  ((List.range n).map fun i ↦ cyclotomicStepMatrix a_p ε p (i + 1)).prod *
    (rootMatrix a_p ε α β p n).map C

/-- Unfolding lemma for `logMatrixApprox`. -/
theorem logMatrixApprox_def (a_p ε α β : K) (p n : ℕ) :
    logMatrixApprox a_p ε α β p n =
      ((List.range n).map fun i ↦ cyclotomicStepMatrix a_p ε p (i + 1)).prod *
        (rootMatrix a_p ε α β p n).map C := by
  rfl

/-- The $n$-th finite-stage logarithm polynomial matrix expanded in $T = X - 1$, i.e.,
$\mathcal{Log}_{a_p}^{(n)}(1 + T)$. -/
noncomputable def logMatrixApproxOneAdd (a_p ε α β : K) (p n : ℕ) : Matrix (Fin 2) (Fin 2) K[X] :=
  (logMatrixApprox a_p ε α β p n).map fun P ↦ P.comp (X + 1)

/-- Unfolding lemma for `logMatrixApproxOneAdd`. -/
theorem logMatrixApproxOneAdd_def (a_p ε α β : K) (p n : ℕ) :
    logMatrixApproxOneAdd a_p ε α β p n =
      (logMatrixApprox a_p ε α β p n).map fun P ↦ P.comp (X + 1) := by
  rfl

@[simp]
theorem logMatrixApproxOneAdd_apply (a_p ε α β : K) (p n : ℕ) (i j : Fin 2) :
    logMatrixApproxOneAdd a_p ε α β p n i j =
      (logMatrixApprox a_p ε α β p n i j).comp (X + 1) := by
  rfl

/-- At $n = 0$, `logMatrixApprox` is the constant matrix `rootMatrix a_p ε α β p 0`. -/
@[simp]
theorem logMatrixApprox_zero (a_p ε α β : K) (p : ℕ) :
    logMatrixApprox a_p ε α β p 0 = (rootMatrix a_p ε α β p 0).map C := by
  simp [logMatrixApprox_def]

/-- Recurrence relating `logMatrixApprox` at $n + 1$ and $n$:
$$\mathcal{Log}_{a_p}^{(n+1)}(X) = \left(\prod_{i=0}^{n-1} M_{i+1}(X)\right)
M_{n+1}(X) R_{n+1}.$$ -/
theorem logMatrixApprox_succ (a_p ε α β : K) (p n : ℕ) :
    logMatrixApprox a_p ε α β p (n + 1) =
      ((List.range n).map fun i ↦ cyclotomicStepMatrix a_p ε p (i + 1)).prod *
        cyclotomicStepMatrix a_p ε p (n + 1) * (rootMatrix a_p ε α β p (n + 1)).map C := by
  rw [logMatrixApprox_def, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Matrix.mul_assoc]

/-- Difference between consecutive finite-stage logarithm polynomial matrices:
$$\mathcal{Log}_{a_p}^{(n+1)}(X) - \mathcal{Log}_{a_p}^{(n)}(X) =
\left(\prod_{i=0}^{n-1} M_{i+1}(X)\right)
\bigl(M_{n+1}(X) - A\bigr) R_{n+1}.$$ -/
theorem logMatrixApprox_succ_sub (a_p ε α β : K) (p n : ℕ) (hεp : ε * (p : K) ≠ 0) :
    logMatrixApprox a_p ε α β p (n + 1) - logMatrixApprox a_p ε α β p n =
      ((List.range n).map fun i ↦ cyclotomicStepMatrix a_p ε p (i + 1)).prod *
        (cyclotomicStepMatrix a_p ε p (n + 1) - (frobeniusStepMatrix a_p ε p).map C) *
        (rootMatrix a_p ε α β p (n + 1)).map C := by
  have hcomp : ((frobeniusStepMatrix a_p ε p).map (C : K →+* K[X])) *
      (rootMatrix a_p ε α β p (n + 1)).map C = (rootMatrix a_p ε α β p n).map C := by
    have h := congrArg (Matrix.map · (C : K →+* K[X]))
      (frobeniusStepMatrix_mul_rootMatrix_succ (a_p := a_p) α β n hεp)
    simpa only [← RingHom.mapMatrix_apply, map_mul] using h
  rw [logMatrixApprox_succ, logMatrixApprox_def, ← hcomp, ← Matrix.mul_assoc,
    ← Matrix.sub_mul, ← Matrix.mul_sub]

/-- Stabilization of `logMatrixApprox` at a $p^k$-th root of unity $\zeta$: for all $n \ge k$,
$\mathcal{Log}_{a_p}^{(n)}(\zeta) = \mathcal{Log}_{a_p}^{(k)}(\zeta)$. -/
theorem eval_logMatrixApprox_of_pow_eq_one {p : ℕ} [Fact p.Prime] (a_p ε α β : K)
    {ζ : K} {k n : ℕ} (hζ : ζ ^ (p ^ k) = 1) (hkn : k ≤ n) (hεp : ε * (p : K) ≠ 0) :
    (logMatrixApprox a_p ε α β p n).map (Polynomial.eval ζ) =
      (logMatrixApprox a_p ε α β p k).map (Polynomial.eval ζ) := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    have heval_hom : (Polynomial.evalRingHom ζ).mapMatrix (logMatrixApprox a_p ε α β p (m + 1)) =
        (logMatrixApprox a_p ε α β p (m + 1)).map (Polynomial.eval ζ) := rfl
    rw [← heval_hom, logMatrixApprox_succ, map_mul, map_mul]
    have hstep : (Polynomial.evalRingHom ζ).mapMatrix (cyclotomicStepMatrix a_p ε p (m + 1)) =
        frobeniusStepMatrix a_p ε p :=
      eval_cyclotomicStepMatrix_of_pow_eq_one a_p ε hζ (Nat.lt_succ_of_le hkm)
    have hroot : (Polynomial.evalRingHom ζ).mapMatrix
        ((rootMatrix a_p ε α β p (m + 1)).map C) = rootMatrix a_p ε α β p (m + 1) := by
      ext i j; simp
    rw [hstep, hroot, Matrix.mul_assoc, frobeniusStepMatrix_mul_rootMatrix_succ α β m hεp]
    have hprev : (Polynomial.evalRingHom ζ).mapMatrix (logMatrixApprox a_p ε α β p m) =
        (logMatrixApprox a_p ε α β p m).map (Polynomial.eval ζ) := rfl
    have hprev_expand : (Polynomial.evalRingHom ζ).mapMatrix (logMatrixApprox a_p ε α β p m) =
        (Polynomial.evalRingHom ζ).mapMatrix
          ((List.range m).map fun i ↦ cyclotomicStepMatrix a_p ε p (i + 1)).prod *
          rootMatrix a_p ε α β p m := by
      rw [logMatrixApprox_def, map_mul]
      congr 1
      ext i j; simp
    rw [← hprev_expand, hprev, ih]

end LogApprox

/-! ### Chromatic digit matrices and run-length factorization -/

section ChromaticDigits

variable {R : Type*} [CommRing R]

/-- The chromatic matrix associated to a base-$p$ digit $d$: `zeroDigitMatrix a_p ε` when
$d = 0$, and `nonzeroDigitMatrix ε` when $d \neq 0$. -/
def chromaticMatrix (a_p ε : R) (d : ℕ) : Matrix (Fin 2) (Fin 2) R :=
  if d = 0 then zeroDigitMatrix a_p ε else nonzeroDigitMatrix ε

@[simp]
theorem chromaticMatrix_zero (a_p ε : R) :
    chromaticMatrix a_p ε 0 = zeroDigitMatrix a_p ε :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem chromaticMatrix_of_ne_zero (a_p ε : R) {d : ℕ} (hd : d ≠ 0) :
    chromaticMatrix a_p ε d = nonzeroDigitMatrix ε :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hd

/-- Run-length encoding of zero runs in a list of digits $(b_0, \dots, b_{n-1})$, producing
the nonempty list $[m_1, \dots, m_l]$ of lengths of maximal contiguous zero blocks separated
by nonzero digits. -/
def zeroRunLengths : List ℕ → List ℕ
  | [] => [0]
  | d :: ds =>
    if d = 0 then
      match zeroRunLengths ds with
      | [] => [1]
      | m :: ms => (m + 1) :: ms
    else
      0 :: zeroRunLengths ds

@[simp]
theorem zeroRunLengths_nil : zeroRunLengths [] = [0] := by rfl

@[simp]
theorem zeroRunLengths_cons_ne_zero {d : ℕ} (hd : d ≠ 0) (ds : List ℕ) :
    zeroRunLengths (d :: ds) = 0 :: zeroRunLengths ds := by
  simp [zeroRunLengths, hd]

/-- `zeroRunLengths` always returns a nonempty list. -/
theorem zeroRunLengths_ne_nil (digits : List ℕ) : zeroRunLengths digits ≠ [] := by
  induction digits with
  | nil => simp [zeroRunLengths]
  | cons d ds ih =>
    simp only [zeroRunLengths]
    split_ifs
    · cases h : zeroRunLengths ds with
      | nil => simp
      | cons m ms => simp
    · simp

/-- Matrix product $Y^{m_1} Z Y^{m_2} Z \cdots Z Y^{m_l}$ associated to a list of zero-run
lengths $[m_1, \dots, m_l]$. -/
def runLengthMatrixProduct (a_p ε : R) : List ℕ → Matrix (Fin 2) (Fin 2) R
  | [] => 1
  | [m] => zeroDigitMatrix a_p ε ^ m
  | m :: m' :: ms =>
    zeroDigitMatrix a_p ε ^ m * nonzeroDigitMatrix ε * runLengthMatrixProduct a_p ε (m' :: ms)

@[simp]
theorem runLengthMatrixProduct_nil (a_p ε : R) :
    runLengthMatrixProduct a_p ε [] = 1 := by rfl

@[simp]
theorem runLengthMatrixProduct_singleton (a_p ε : R) (m : ℕ) :
    runLengthMatrixProduct a_p ε [m] = zeroDigitMatrix a_p ε ^ m := by rfl

@[simp]
theorem runLengthMatrixProduct_cons_cons (a_p ε : R) (m m' : ℕ) (ms : List ℕ) :
    runLengthMatrixProduct a_p ε (m :: m' :: ms) =
      zeroDigitMatrix a_p ε ^ m * nonzeroDigitMatrix ε *
        runLengthMatrixProduct a_p ε (m' :: ms) := by rfl

/-- The product of chromatic matrices along a digit list equals the run-length matrix product
$Y^{m_1} Z Y^{m_2} Z \cdots Z Y^{m_l}$. -/
theorem prod_chromaticMatrix_eq_runLengthMatrixProduct (a_p ε : R) (digits : List ℕ) :
    (digits.map (chromaticMatrix a_p ε)).prod =
      runLengthMatrixProduct a_p ε (zeroRunLengths digits) := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.prod_cons, ih, zeroRunLengths]
    by_cases hd : d = 0
    · subst hd
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), chromaticMatrix_zero]
      cases h : zeroRunLengths ds with
      | nil => exact absurd h (zeroRunLengths_ne_nil ds)
      | cons m ms =>
        cases ms with
        | nil =>
          simp [pow_succ']
        | cons m' ms' =>
          simp [pow_succ', Matrix.mul_assoc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd), chromaticMatrix_of_ne_zero a_p ε hd]
      cases h : zeroRunLengths ds with
      | nil => exact absurd h (zeroRunLengths_ne_nil ds)
      | cons m ms =>
        simp

end ChromaticDigits

end Papers.arxiv_2211_08334

end
